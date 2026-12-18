/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.UniformNC
public import CslibFrontier.Computability.Complexity.Classes.LogSpace.GapL
import CslibFrontier.Computability.Circuit.Boolean.UniformNC.IntegerMatrixPowering
import CslibFrontier.Computability.Circuit.Encoding.LogSpace
import CslibFrontier.Computability.Complexity.Classes.LogSpace.Randomized.ConfigurationReader
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.ConfigurationGraph.Deterministic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.ConfigurationGraph.RadixRounds
import CslibFrontier.Tactic.Space
import Mathlib.Data.Nat.Size

/-!
# Borodin–Cook–Pippenger simulation `PL ⊆ L`-uniform `NC²`

Proves the unconditional parallel complexity upper bound **`PL ⊆ L`-uniform `NC²`** and its
Borodin–Cook–Pippenger deterministic space corollary **`PL ⊆ DSPACE((log₂ n)²)`** on native
fair-coin logarithmic-space Turing machines (`Cslib.Complexity.PL`, closed under complement via
`Cslib.Complexity.GapL` in `CslibFrontier.Computability.Complexity.Classes.LogSpace.GapL`)
and fan-in-2 De Morgan circuits (`Cslib.Circuits.Boolean.LogspaceUniformNC 2`)
[BorodinCookPippenger1983, Section 5], [AllenderOgihara1996, Proposition 3],
[Vollmer1999, Chapter 4].

## Proof overview

Given `A ∈ PL encBits`, complement closure (`Cslib.Complexity.compl_mem_PL`) and the polynomial
clock theorem (`Cslib.Complexity.exists_polyClock_of_mem_PL`) provide a native fair-coin logspace
machine `M` with polynomial clock `T = polyClock d n ≥ 2` such that
`w ∈ A ↔ 2 * M.acceptCoins w T ≤ 2 ^ T`.

1. **Fair-coin compact transition matrix (`coinCountWithSymbol`)**: Over the compact configuration
   box of size `V = vertexBound (radix D n) = poly(n)`, `coinCountWithSymbol`
   (`Turing.MultiTapePTM.ConfigurationGraph.coinCountWithSymbol`) has row sums at most `2`
   everywhere (`sum_edgeWithSymbol_le_one`), reads at most one input bit `queryIndex B u`, and
   satisfies `M.acceptCoins w T + ∑_{v : !bad v} (A ^ T)[start, v] = 2 ^ T`.
2. **Reduction to `IntMatPow.matPowCircuit`**: Realizing each of the two entry bits with
   `MatrixSquaring.inputQueryGate` and filtering rows by `!bad B n v`, `IntMatPow.matPowCircuit`
   decides `2 ^ (T - 1) ≤ ∑_{v : !bad v} (A ^ T)[start, v] ↔ 2 * M.acceptCoins w T ≤ 2 ^ T ↔ w ∈ A`
   in polynomial size and depth `O((log₂ n)²)`, with `L`-uniformity certified via
   `Circuit.LinearSpaceCode.computableInLogSpace`.

## Main results

* `Cslib.Circuits.Boolean.PL_subset_LUniformNC_two`: **`PL ⊆ L`-uniform `NC²`**.
* `Cslib.Circuits.Boolean.PL_subset_DSPACE_log2_sq`: **`PL ⊆ DSPACE((log₂ n)²)`** (via Borodin's
  simulation).

## References

* [A. Borodin, S. Cook, N. Pippenger, *Parallel Computation for Well-Endowed Rings and
  Space-Bounded Probabilistic Machines*, Inf. Control 58(1–3):113–136,
  1983][BorodinCookPippenger1983]
* [E. Allender, M. Ogihara, *Relationships among PL, #L, and the determinant*, RAIRO Theoretical
  Informatics and Applications 30(1):1–21, 1996][AllenderOgihara1996]
* [H. Vollmer, *Introduction to Circuit Complexity*, Chapter 4][Vollmer1999]
-/

public section

namespace Cslib.Circuits.Boolean

open Cslib.Circuits Cslib.Circuits.Circuit Cslib.Circuits.Boolean.IntMatPow
  Cslib.Circuits.Boolean.MatrixSquaring Cslib.Complexity
open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeTM.ComputableInSpaceWithOutput
  _root_.Turing.MultiTapeNTM.ConfigurationGraph _root_.Turing.MultiTapePTM.ConfigurationGraph
open scoped Matrix

/-! ### 1. Fair-coin compact transition matrix powering -/

section FairCoinMatrix

variable {k : ℕ} {State : Type} [Fintype State]

private theorem coinMat_pow_mulVec (M : MultiTapePTM k Bool State) (c : ℕ) {w : List Bool}
    (hs : M.toNTM.RunsInSpace w (c * (Nat.log2 w.length + 1)))
    (g : Fin (vertexBound (k := k) (radix (radixExponent State c) w.length)) → ℕ) :
    let B := radix (radixExponent State c) w.length
    let A : Matrix (Fin (vertexBound (k := k) B)) (Fin (vertexBound (k := k) B)) ℕ :=
      fun u z => coinCountWithSymbol M B w.length u.val z.val w[queryIndex (k := k) B u.val]?
    ∀ (t : ℕ) (v : FiniteCfg k Bool State)
      (hv : Relation.ReflTransGen M.toNTM.ViewStep (M.toNTM.initView w) v),
      ((A ^ t) *ᵥ g) ⟨vertexID B v, vertexID_lt (fits_of_runsInSpace c hs hv)⟩ =
        ∑ coins : Fin t → Bool,
          g ⟨vertexID B ((List.ofFn coins).foldl M.viewCoinStep v),
            vertexID_lt (fits_of_runsInSpace c hs
              (hv.trans (M.reflTransGen_viewStep_toNTM_iff.mpr ⟨List.ofFn coins, rfl⟩)))⟩ := by
  intro B A t
  induction t with
  | zero =>
    intro v hv
    simp
  | succ t ih =>
    intro v hv
    have hfv : Fits B (registers v) := fits_of_runsInSpace c hs hv
    let u : Fin (vertexBound (k := k) B) := ⟨vertexID B v, vertexID_lt hfv⟩
    let hv' (bit : Bool) := hv.tail (M.viewStep_toNTM_iff.mpr ⟨bit, rfl⟩)
    let u' (bit : Bool) : Fin (vertexBound (k := k) B) :=
      ⟨vertexID B (M.viewCoinStep v bit), vertexID_lt (fits_of_runsInSpace c hs (hv' bit))⟩
    have hedge (bit : Bool) (z : Fin (vertexBound (k := k) B)) :
        edgeWithSymbol (M.withCoin bit).toTM.toMultiTapeNTM B w.length u.val z.val
          w[queryIndex (k := k) B u.val]? = true ↔ z = u' bit := by
      have hce := edge_complete hfv (fits_of_runsInSpace c hs (hv' bit))
        ((M.viewStep_withCoin_iff bit).mpr rfl)
      rw [Edge, input_of_reachable hv] at hce
      exact ⟨fun hz => Fin.ext (edgeWithSymbol_target_unique (M.withCoin bit).toTM hz hce),
        fun hz => hz ▸ hce⟩
    have hbit (bit : Bool) :
        ∑ z : Fin (vertexBound (k := k) B),
          (edgeWithSymbol (M.withCoin bit).toTM.toMultiTapeNTM B w.length u.val z.val
            w[queryIndex (k := k) B u.val]?).toNat * ((A ^ t) *ᵥ g) z =
          ((A ^ t) *ᵥ g) (u' bit) := by
      rw [Finset.sum_eq_single (u' bit)]
      · rw [(hedge bit (u' bit)).mpr rfl]
        simp
      · intro z _ hne
        rw [Bool.eq_false_iff.mpr (mt (hedge bit z).mp hne)]
        simp
      · simp
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    change ∑ z : Fin (vertexBound (k := k) B), A u z * ((A ^ t) *ᵥ g) z = _
    have hsplit : ∑ z : Fin (vertexBound (k := k) B), A u z * ((A ^ t) *ᵥ g) z =
        ((A ^ t) *ᵥ g) (u' false) + ((A ^ t) *ᵥ g) (u' true) := by
      rw [← hbit false, ← hbit true, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun z _ => add_mul ..
    rw [hsplit, ih (M.viewCoinStep v false) (hv' false), ih (M.viewCoinStep v true) (hv' true),
      ← Fintype.sum_equiv (Fin.consEquiv fun _ : Fin (t + 1) => Bool)
        (fun p => g ⟨vertexID B ((p.1 :: List.ofFn p.2).foldl M.viewCoinStep v),
          vertexID_lt (fits_of_runsInSpace c hs
            (hv.trans (M.reflTransGen_viewStep_toNTM_iff.mpr ⟨p.1 :: List.ofFn p.2, rfl⟩)))⟩)
        _ (fun p => by simp only [Fin.consEquiv_apply, List.ofFn_cons]),
      Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
    rfl

private theorem acceptCoins_add_nonBad_sum_eq (M : MultiTapePTM k Bool State) (c : ℕ)
    {w : List Bool} {n t : ℕ} (hn : n = w.length)
    (hs : M.toNTM.RunsInSpace w (c * (Nat.log2 w.length + 1))) :
    let B := radix (radixExponent State c) n
    let A : Matrix (Fin (vertexBound (k := k) B)) (Fin (vertexBound (k := k) B)) ℕ :=
      fun u z => coinCountWithSymbol M B n u.val z.val w[queryIndex (k := k) B u.val]?
    M.acceptCoins w t +
      (∑ z : Fin (vertexBound (k := k) B),
        if !bad (k := k) (State := State) B n z.val then
          (A ^ t) ⟨startID M.toNTM B, startID_lt (card_succ_lt_radix c n)⟩ z
        else 0) = 2 ^ t := by
  classical
  subst hn
  intro B A
  let g : Fin (vertexBound (k := k) B) → ℕ :=
    fun z => if !bad (k := k) (State := State) B w.length z.val then 1 else 0
  have hpow := coinMat_pow_mulVec M c hs g t (M.toNTM.initView w) .refl
  have hstart : (⟨vertexID B (M.toNTM.initView w),
      vertexID_lt (fits_of_runsInSpace c hs .refl)⟩ : Fin (vertexBound (k := k) B)) =
      ⟨startID M.toNTM B, startID_lt (card_succ_lt_radix c w.length)⟩ :=
    Fin.ext (vertexID_init _ _ _)
  have hlhs : ((A ^ t) *ᵥ g) ⟨startID M.toNTM B, startID_lt (card_succ_lt_radix c w.length)⟩ =
      ∑ z : Fin (vertexBound (k := k) B),
        if !bad (k := k) (State := State) B w.length z.val then
          (A ^ t) ⟨startID M.toNTM B, startID_lt (card_succ_lt_radix c w.length)⟩ z
        else 0 := by
    simp only [Matrix.mulVec, dotProduct, g, mul_ite, mul_one, mul_zero]
  rw [← hlhs, ← hstart, hpow]
  have hsum_eq : (∑ coins : Fin t → Bool,
      g ⟨vertexID B ((List.ofFn coins).foldl M.viewCoinStep (M.toNTM.initView w)),
        vertexID_lt (fits_of_runsInSpace c hs
          (M.reflTransGen_viewStep_toNTM_iff.mpr ⟨List.ofFn coins, rfl⟩))⟩) =
      (Finset.univ.filter fun coins : Fin t → Bool =>
        ¬ ((M.stepCoins (List.ofFn coins) (M.toNTM.initCfg w)).Halted ∧
          (M.stepCoins (List.ofFn coins) (M.toNTM.initCfg w)).output = [true])).card := by
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    refine Finset.sum_congr rfl fun coins _ => ?_
    set v := (List.ofFn coins).foldl M.viewCoinStep (M.toNTM.initView w)
    have hv : Relation.ReflTransGen M.toNTM.ViewStep (M.toNTM.initView w) v :=
      M.reflTransGen_viewStep_toNTM_iff.mpr ⟨List.ofFn coins, rfl⟩
    have hbad := bad_vertexID (fits_of_runsInSpace c hs hv)
    rw [input_of_reachable hv] at hbad
    refine if_congr ?_ rfl rfl
    rw [M.stepCoins_accepts_iff_foldl_viewCoinStep, ← hbad]
    cases bad (k := k) (State := State) B w.length (vertexID B v) <;> decide
  rw [hsum_eq]
  simpa [MultiTapePTM.acceptCoins] using Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin t → Bool)))
    (p := fun coins : Fin t → Bool =>
      (M.stepCoins (List.ofFn coins) (M.toNTM.initCfg w)).Halted ∧
        (M.stepCoins (List.ofFn coins) (M.toNTM.initCfg w)).output = [true])

end FairCoinMatrix

/-! ### 2. `PL` uniform `NC²` circuit family -/

section PLCircuit

variable {k : ℕ} {State : Type} [Fintype State] (M : MultiTapePTM k Bool State) (c d : ℕ)

private noncomputable abbrev plRadix (State : Type) [Fintype State] (c n : ℕ) : ℕ :=
  radix (radixExponent State c) n

private noncomputable abbrev plVerts (k : ℕ) (State : Type) [Fintype State] (c n : ℕ) : ℕ :=
  vertexBound (k := k) (plRadix State c n)

private def entryBit (cnt bit : ℕ) : Bool :=
  if bit = 0 then decide (cnt % 2 = 1) else decide (cnt / 2 = 1)

private theorem entryBit_val {cnt : ℕ} (h : cnt ≤ 2) :
    (entryBit cnt 0).toNat + 2 * (entryBit cnt 1).toNat = cnt := by
  have hcases : cnt = 0 ∨ cnt = 1 ∨ cnt = 2 := by omega
  rcases hcases with rfl | rfl | rfl <;> decide

/-- Depth-1 De Morgan gate computing bit `bit ∈ {0, 1}` of entry `(u, v)` of the fair-coin compact
transition matrix, querying at most the single input wire `queryIndex B u`. -/
private noncomputable def plBaseBitGate (n u v bit : ℕ) : Op × List ℕ :=
  let B := plRadix State c n
  inputQueryGate n (queryIndex (k := k) B u)
    (entryBit (coinCountWithSymbol M B n u v (some false)) bit)
    (entryBit (coinCountWithSymbol M B n u v (some true)) bit)
    (entryBit (coinCountWithSymbol M B n u v none) bit)

private theorem baseBitGateWf_plBaseBitGate (n : ℕ) :
    BaseBitGateWf n (plVerts k State c n) (plBaseBitGate M c n) :=
  fun _ _ _ _ _ _ => inputQueryGate_wf ..

private theorem eval_plBaseBitGate {n : ℕ} (x : BitString n) (u v : ℕ) :
    (baseGateEval x (plBaseBitGate M c n u v 0)).toNat +
        2 * (baseGateEval x (plBaseBitGate M c n u v 1)).toNat =
      coinCountWithSymbol M (plRadix State c n) n u v
        (List.ofFn x)[queryIndex (k := k) (plRadix State c n) u]? := by
  simp only [plBaseBitGate, baseGateEval_inputQueryGate]
  cases (List.ofFn x)[queryIndex (k := k) (plRadix State c n) u]? with
  | none => exact entryBit_val (coinCountWithSymbol_le_two ..)
  | some b => cases b <;> exact entryBit_val (coinCountWithSymbol_le_two ..)

/-- Target row filter for `IntMatPow.matPowCircuit`: select all non-accepting compact vertices. -/
private noncomputable def plAcceptRow (k : ℕ) (State : Type) [Fintype State] (c n v : ℕ) : Bool :=
  !bad (k := k) (State := State) (plRadix State c n) n v

/-- The `PL` integer matrix-powering De Morgan circuit family on inputs of length `n`. -/
private noncomputable def plCircuit (n : ℕ) : Circuit signature n 1 :=
  matPowCircuit n (plVerts k State c n) (polyClock d n) (plBaseBitGate M c n)
    (plAcceptRow k State c n) (startID M.toNTM (plRadix State c n))
    (startID_lt (card_succ_lt_radix c n)) (baseBitGateWf_plBaseBitGate M c n)

private theorem polyClock_pos (d n : ℕ) : 1 ≤ polyClock d n := by
  have h1 : 1 ≤ (2 * (n + 1)) ^ d := Nat.one_le_pow d _ (by omega)
  dsimp only [polyClock]
  omega

private theorem eval_plCircuit_eq_true_iff {n : ℕ} (x : BitString n)
    (hs : M.toNTM.RunsInSpace (List.ofFn x) (c * (Nat.log2 (List.ofFn x).length + 1))) :
    (plCircuit M c d n).eval interpretation x 0 = true ↔
      2 * M.acceptCoins (List.ofFn x) (polyClock d n) ≤ 2 ^ polyClock d n := by
  set B := plRadix State c n
  set A : Matrix (Fin (vertexBound (k := k) B)) (Fin (vertexBound (k := k) B)) ℕ :=
    fun u v => coinCountWithSymbol M B n u.val v.val (List.ofFn x)[queryIndex (k := k) B u.val]?
  have hrow : ∀ u : Fin (plVerts k State c n), ∑ v : Fin (plVerts k State c n),
      ((baseGateEval x (plBaseBitGate M c n u.val v.val 0)).toNat +
        2 * (baseGateEval x (plBaseBitGate M c n u.val v.val 1)).toNat) ≤ 2 := by
    intro u
    simp_rw [eval_plBaseBitGate, coinCountWithSymbol, Finset.sum_add_distrib]
    exact Nat.add_le_add (sum_edgeWithSymbol_le_one (M.withCoin false).toTM ..)
      (sum_edgeWithSymbol_le_one (M.withCoin true).toTM ..)
  have hev := eval_matPowCircuit_eq_true_iff n (plVerts k State c n) (polyClock d n)
    (plBaseBitGate M c n) (plAcceptRow k State c n) (startID M.toNTM B) (polyClock_pos d n)
    (startID_lt (card_succ_lt_radix c n)) (baseBitGateWf_plBaseBitGate M c n) x hrow
  have hmat_eq : (Matrix.of fun u v : Fin (plVerts k State c n) =>
      (baseGateEval x (plBaseBitGate M c n u.val v.val 0)).toNat +
        2 * (baseGateEval x (plBaseBitGate M c n u.val v.val 1)).toNat) = A :=
    Matrix.ext fun u v => eval_plBaseBitGate M c x u.val v.val
  have hsum := acceptCoins_add_nonBad_sum_eq M c (t := polyClock d n)
    (List.length_ofFn (f := x)).symm hs
  dsimp only at hsum
  have hpow : 2 ^ polyClock d n = 2 * 2 ^ (polyClock d n - 1) := by
    have hpos := polyClock_pos d n
    conv_lhs => rw [show polyClock d n = (polyClock d n - 1) + 1 by omega, pow_succ']
  rw [plCircuit, hev, hmat_eq]
  change 2 ^ (polyClock d n - 1) ≤ (∑ v : Fin (vertexBound (k := k) B),
    if !bad (k := k) (State := State) B n v.val then
      (A ^ polyClock d n) ⟨startID M.toNTM B, startID_lt (card_succ_lt_radix c n)⟩ v
    else 0) ↔ _
  dsimp only [B, A, plRadix] at *
  omega

private theorem depth_plCircuit_le :
    ∃ K : ℕ, ∀ n : ℕ, (plCircuit M c d n).depth ≤ K * (Nat.log 2 n + 1) ^ 2 := by
  set E := radixExponent State c * Fintype.card (Register k)
  set P := 2 * (E + d) + 4
  refine ⟨(P + 1) * (14 * P + 8) + 2, fun n => ?_⟩
  set L := Nat.log 2 n + 1
  have hL : 1 ≤ L := Nat.succ_pos _
  have hn_lt : n < 2 ^ L := Nat.lt_pow_succ_log_self one_lt_two n
  have h2L : 2 ≤ 2 ^ L := Nat.pow_le_pow_right two_pos hL
  have h2L1 : 2 ^ (L + 1) = 2 * 2 ^ L := pow_succ' 2 L
  have hV_le : plVerts k State c n ≤ 2 ^ (E * (L + 1)) := by
    calc plVerts k State c n = (n + 2) ^ E := by
          simp only [plVerts, plRadix, vertexBound, radix, ← pow_mul, E]
      _ ≤ (2 ^ (L + 1)) ^ E := Nat.pow_le_pow_left (by omega) E
      _ = 2 ^ (E * (L + 1)) := by rw [← pow_mul, Nat.mul_comm]
  have hT_lt : polyClock d n + 1 < 2 ^ (d * (L + 1) + 2) := by
    have hpow : (2 * (n + 1)) ^ d ≤ 2 ^ (d * (L + 1)) := by
      rw [Nat.mul_comm d, pow_mul]
      exact Nat.pow_le_pow_left (by omega) d
    have hpos : 1 ≤ 2 ^ (d * (L + 1)) := Nat.one_le_two_pow
    have h4 : 2 ^ (d * (L + 1) + 2) = 4 * 2 ^ (d * (L + 1)) := by ring
    dsimp only [polyClock]
    omega
  have hPL : (E + d) * (L + 1) + 2 ≤ P * L := by
    have h1 : E + d + 2 ≤ (E + d + 4) * L :=
      (by omega : E + d + 2 ≤ (E + d + 4) * 1).trans (Nat.mul_le_mul_left _ hL)
    have h2 : (E + d) * (L + 1) + 2 = (E + d) * L + (E + d + 2) := by ring
    have h3 : P * L = (E + d) * L + (E + d + 4) * L := by
      dsimp only [P]
      ring
    omega
  have hszVW : Nat.size (plVerts k State c n * (polyClock d n + 1)) ≤ P * L := by
    refine (Nat.size_le.mpr ?_).trans hPL
    calc plVerts k State c n * (polyClock d n + 1)
        ≤ 2 ^ (E * (L + 1)) * (polyClock d n + 1) := Nat.mul_le_mul_right _ hV_le
      _ < 2 ^ (E * (L + 1)) * 2 ^ (d * (L + 1) + 2) :=
          Nat.mul_lt_mul_of_pos_left hT_lt (Nat.two_pow_pos _)
      _ = 2 ^ ((E + d) * (L + 1) + 2) := by
          rw [← pow_add, show E * (L + 1) + (d * (L + 1) + 2) = (E + d) * (L + 1) + 2 by ring]
  have hszW : Nat.size (polyClock d n + 1) ≤ P * L :=
    (Nat.size_le_size (Nat.le_mul_of_pos_left _ (pow_pos (radix_pos _ n) _))).trans hszVW
  have hszT : Nat.size (polyClock d n) ≤ P * L :=
    (Nat.size_le_size (Nat.le_succ _)).trans hszW
  have hmul : (Nat.size (polyClock d n) + 1) *
      (12 * Nat.size (plVerts k State c n * (polyClock d n + 1)) +
        2 * Nat.size (polyClock d n + 1) + 8) ≤ (P + 1) * (14 * P + 8) * L ^ 2 := by
    have h1 : (P + 1) * L = P * L + L := by ring
    have h2 : (14 * P + 8) * L = 14 * (P * L) + 8 * L := by ring
    calc _ ≤ (P + 1) * L * ((14 * P + 8) * L) := Nat.mul_le_mul (by omega) (by omega)
      _ = (P + 1) * (14 * P + 8) * L ^ 2 := by ring
  have h1L : 1 ≤ L ^ 2 := Nat.one_le_pow 2 L hL
  have hfinal : ((P + 1) * (14 * P + 8) + 2) * L ^ 2 =
      (P + 1) * (14 * P + 8) * L ^ 2 + 2 * L ^ 2 := by ring
  exact (depth_matPowCircuit_le ..).trans (by omega)

private theorem plBaseBitGate_inSpace {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {n u v bit : α → ℕ}
    (hn : ComputableInSpaceWithOutput n encIn encNat Bs)
      (hu : ComputableInSpaceWithOutput u encIn encNat Bs)
    (hv : ComputableInSpaceWithOutput v encIn encNat Bs)
      (hbit : ComputableInSpaceWithOutput bit encIn encNat Bs) :
    ComputableInSpaceWithOutput (fun x => plBaseBitGate M c (n x) (u x) (v x) (bit x))
      encIn encGate Bs := by
  have hB := radix_budget (radixExponent State c) hn
  have hq := queryIndex_budget (k := k) hB hu
  have he (sym : Option Bool) :
      ComputableInSpaceWithOutput (fun x => entryBit
        (coinCountWithSymbol M (plRadix State c (n x)) (n x) (u x) (v x) sym) (bit x))
        encIn encBool Bs := by
    have := coinCountWithSymbol_budget M hB hn hu hv
      (budget_const (encB := encSilentOption encBool) sym)
    space [entryBit, plRadix]
  exact inputQueryGate_inSpace hn hq (he (some false)) (he (some true)) (he none)

private theorem linearSpaceCode_plCircuit :
    LinearSpaceCode (plCircuit M c d) encNat encOp := by
  have hn : ComputableInSpaceWithOutput (fun p : ℕ × ℕ => p.1) (encProd encNat encNat) encNat
      fun p => (encProd encNat encNat p).length := fst _ _
  have hi : ComputableInSpaceWithOutput (fun p : ℕ × ℕ => p.2) (encProd encNat encNat) encNat
      fun p => (encProd encNat encNat p).length := snd _ _
  have hB := radix_budget (radixExponent State c) hn
  have hV := vertexBound_budget (k := k) hB
  have hT :
    ComputableInSpaceWithOutput (fun p : ℕ × ℕ => polyClock d p.1) (encProd encNat encNat) encNat
      fun p => (encProd encNat encNat p).length := by
    space [polyClock]
  have hnumG := totalGates_inSpace hV hT
  have houtW := outWire_inSpace hn hV hT
  have hgate := IntMatPow.gateCode_inSpace
    (baseBitGate := plBaseBitGate M c) (acceptRow := plAcceptRow k State c)
    hn hV hT (startID_budget M.toNTM hB) hi
    (plBaseBitGate_inSpace M c hn (by space) (by space) (by space))
    (fun hj => budget_boolNot (bad_budget (k := k) (State := State) hB hn hj))
  have hn1 : ComputableInSpaceWithOutput (fun n : ℕ => n) encNat encNat fun n =>
    (encNat n).length :=
    of_inO ComputableInDegree.id'.inO_one
  have hs := totalGates_inSpace
    (vertexBound_budget (k := k) (radix_budget (radixExponent State c) hn1))
    (by space [polyClock] :
      ComputableInSpaceWithOutput (polyClock d) encNat encNat fun n => (encNat n).length)
  refine ⟨hn1, budget_const 1,
    ⟨fun n => totalGates (plVerts k State c n) (polyClock d n), hs,
      fun n _ => (size_matPowCircuit ..).symm⟩,
    ⟨fun p => if p.2 < totalGates (plVerts k State c p.1) (polyClock d p.1) then
        some (gateCode p.1 (plVerts k State c p.1) (polyClock d p.1) (plBaseBitGate M c p.1)
          (plAcceptRow k State c p.1) (startID M.toNTM (plRadix State c p.1)) p.2)
      else none,
      (budget_ite (budget_natLt hi hnumG) (budget_optionSome hgate) (budget_const none)).of_enc_eq
        fun _ => by simp only [decide_eq_true_eq],
      fun n _ i => by
        rw [plCircuit, code_matPowCircuit, List.getElem?_map]
        by_cases hlt : i < totalGates (plVerts k State c n) (polyClock d n)
        · simp only [hlt, ↓reduceIte, List.getElem?_range hlt, Option.map_some]
        · have hnone : (List.range (totalGates (plVerts k State c n) (polyClock d n)))[i]? = none :=
            List.getElem?_eq_none (by
              rw [List.length_range]
              omega)
          simp only [hlt, ↓reduceIte, hnone, Option.map_none]⟩,
    ⟨fun p => if p.2 = 0 then outWire p.1 (plVerts k State c p.1) (polyClock d p.1) else 0,
      (budget_ite (budget_natEq hi (budget_const 0)) houtW (budget_const 0)).of_enc_eq
        fun _ => by simp only [decide_eq_true_eq],
      fun n _ i => by
        rw [plCircuit, code_matPowCircuit]
        rcases i with _ | i <;> simp⟩⟩

private theorem computableInLogSpace_plCircuit :
    ComputableInLogSpace (fun n => (⟨n, plCircuit M c d n⟩ : Σ n, Circuit signature n 1))
      encUnary (encCircuit 1) := by
  have hV : PolynomiallyBounded (plVerts k State c) := by
    change PolynomiallyBounded fun n =>
      ((n + 2) ^ radixExponent State c) ^ Fintype.card (Register k)
    fun_prop
  have hT : PolynomiallyBounded (polyClock d) := by
    change PolynomiallyBounded fun n => 2 * (2 * (n + 1)) ^ d
    fun_prop
  have hdom : PolynomiallyBounded fun n =>
      200 * (plVerts k State c n) ^ 3 * (polyClock d n + 1) ^ 3 := by fun_prop
  exact LinearSpaceCode.computableInLogSpace (linearSpaceCode_plCircuit M c d)
    (hdom.mono_of_le fun n => by
      rw [plCircuit, size_matPowCircuit]
      exact totalGates_le (pow_pos (radix_pos _ n) _))

end PLCircuit

/-! ### 3. Main theorems: `PL ⊆ L`-uniform `NC²` and `PL ⊆ DSPACE((log₂ n)²)` -/

/-- **Unbounded-error probabilistic logspace lies in `L`-uniform `NC²`: `PL ⊆ L`-uniform `NC²`**
[BorodinCookPippenger1983, Section 5], [AllenderOgihara1996, Proposition 3],
[Vollmer1999, Chapter 4]. -/
theorem PL_subset_LUniformNC_two : PL encBits ⊆ LogspaceUniformNC 2 := by
  intro A hA
  classical
  let L : Language Bool := A
  obtain ⟨k, State, _, M, c, d, hlog, hiff⟩ := exists_polyClock_of_mem_PL (compl_mem_PL hA)
  let := Fintype.ofFinite State
  obtain ⟨K, hK⟩ := depth_plCircuit_le M c d
  refine ⟨plCircuit M c d, computableInLogSpace_plCircuit M c d, K, fun n => ⟨fun x => ?_, hK n⟩⟩
  funext j
  fin_cases j
  change (plCircuit M c d n).eval interpretation x 0 = L.slice n x
  rw [Bool.eq_iff_iff,
    eval_plCircuit_eq_true_iff M c d x (by simpa using hlog.runsInSpace (List.ofFn x)),
    Language.slice_eq_true_iff]
  have h := hiff (List.ofFn x)
  simp only [Set.mem_compl_iff, encBits_apply, List.length_ofFn] at h
  rw [← not_lt, ← h, not_not]
  rfl

/-- **`PL ⊆ DSPACE((log₂ n)²)`** (Borodin–Cook–Pippenger deterministic space simulation
[BorodinCookPippenger1983, Section 5]). -/
theorem PL_subset_DSPACE_log2_sq : PL encBits ⊆ DSPACE encBits fun n => Nat.log2 n ^ 2 :=
  PL_subset_LUniformNC_two.trans (LogspaceUniformNC_subset_DSPACE_log2_pow (by omega))

end Cslib.Circuits.Boolean
