/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.LogSpace.Randomized.SC.Machine
public import CslibFrontier.Computability.Complexity.Classes.LogSpace.Randomized.SC.SimultaneousBridges
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Bit
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.NatPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Unary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.Space
import Mathlib.Tactic.Ring

/-!
# Simultaneous `ComputableInOWithOutput` and `ComputableInSpaceWithOutput` certificates for
`nisanQM`

Establishes the resource certificates for every component of the flat deterministic `QueryMachine`
`nisanQM M` defined in `SC.Machine`:
1. **Scalar transition**: `scalarNext M` runs in workspace `O(|encScalarIn q|)` and hence, via
   `computableInSpace_exists_inO_two_pow`, in simultaneous `2 ^ O(|sc|)` time and `O(|sc|)` space.
2. **Seed-list coin fold**: `coinBit` folds `toeplitzHashNat` over `hs` via
`ComputableInOWithOutput.foldl`
   in time exponential only in the `O(log m)` scalar/seed bound `coinArgsBound` and space linear
   in `|encList encNat hs| + |encCoinArgs a| + b`.
3. **Initialization & encoding-length bounds**: `mkNisanStart` runs in `O(log₂ |enc a|)` space
   (`nisanStart_inSpace`), and every `ValidState` has `O(log |w|)`-bit scalars, `O(log |w|)`-bit
   coin arguments, and `O((log |w|)²)`-bit full state (`validState_lengths_le`).
4. **Query-machine component bundle**: `nisanQM_components_inO` packages simultaneous
   `ComputableInOWithOutput` certificates for `query`, `next`, `halted`, and `finish` into
   `NisanQMComponentsInO`.

## Main definitions

* `Cslib.Complexity.NisanSC.NisanQMComponentsInO`: bundled simultaneous time-space certificates for
  all four components of `nisanQM M`.

## Main results

* `Cslib.Complexity.NisanSC.nisanStart_inSpace`: `O(log₂ |enc a|)`-space initialization of
  `mkNisanStart`.
* `Cslib.Complexity.NisanSC.validState_lengths_le`: uniform `ValidStateLengths` encoding bounds on
  visited states.
* `Cslib.Complexity.NisanSC.nisanQM_components_inO`: simultaneous `ComputableInOWithOutput`
  certificates for
  all components of `nisanQM M`.

## Implementation notes

Intermediate parameter and encoding-length bundles (`ValidParamsBounds`,
`ValidScalarsCommonLengths`, `NisanStateReadLengths`) are `private` `Prop`-valued structures with
named fields so proofs avoid multi-way conjunction destructuring and repeated parameter formulas
are factored through `nisanVertexExp`, `nisanLevelSlope`, `nisanBlockSlope`, and `nisanParamScale`.
-/

public section

namespace Cslib.Complexity.NisanSC

open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeNTM.ConfigurationGraph
open Cslib.Probability

/-- Bundled simultaneous `ComputableInOWithOutput` certificates for all four components (`query`,
`next`,
`halted`, `finish`) of `nisanQM M` with shared exponential constant `K`. -/
structure NisanQMComponentsInO {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM k Bool State) (K : ℕ) : Prop where
  /-- Simultaneous time-space certificate for `(nisanQM M).query`. -/
  query_inO :
    ComputableInOWithOutput (nisanQM M).query encNisanState encNat
      (fun s => (encNisanState s).length +
        ((encNisanScalars s.sc).length + 2) * 2 ^ (K * (encNisanScalars s.sc).length))
      (fun s => (encNisanState s).length)
  /-- Simultaneous time-space certificate for `(nisanQM M).next`. -/
  next_inO :
    ComputableInOWithOutput (nisanQM M).next (QueryMachine.encStateRead encNisanState) encNisanState
      (fun p =>
        (p.1.hs.length + 1) *
          ((encNisanState p.1).length + (p.1.coinBound + 2) * 2 ^ (K * p.1.coinBound)) +
        ((encNisanScalars p.1.sc).length + 8) *
          2 ^ (K * ((encNisanScalars p.1.sc).length + 6)))
      (fun p => (encNisanState p.1).length + p.1.sc.p.b)
  /-- Simultaneous time-space certificate for `(nisanQM M).halted`. -/
  halted_inO :
    ComputableInOWithOutput (nisanQM M).halted encNisanState encBool
      (fun s => (encNisanState s).length) (fun s => (encNisanState s).length)
  /-- Simultaneous time-space certificate for `(nisanQM M).finish`. -/
  finish_inO :
    ComputableInOWithOutput (nisanQM M).finish encNisanState encBits
      (fun s => ((encNisanState s).length + 1) ^ 2) (fun s => (encNisanState s).length)

/-! ### 1. Linear slope inequalities for `dLvl` and `b` -/

theorem dLvl_le_mul_log2_succ (d n : ℕ) :
    d * (Nat.log2 n + 2) + 1 ≤ nisanLevelSlope d * (Nat.log2 n + 1) := by
  dsimp only [nisanLevelSlope]
  calc d * (Nat.log2 n + 2) + 1
      ≤ d * (2 * (Nat.log2 n + 1)) + (Nat.log2 n + 1) :=
        Nat.add_le_add (Nat.mul_le_mul_left d (by omega)) (Nat.succ_pos _)
    _ = (2 * d + 1) * (Nat.log2 n + 1) := by ring

theorem b_le_Cb_mul_log2_succ (E_N d n : ℕ) :
    2 * (2 * (E_N * (Nat.log2 n + 2)) + (d * (Nat.log2 n + 2) + 1) + 3) ≤
      (8 * E_N + 4 * d + 10) * (Nat.log2 n + 1) := by
  have h1 : E_N * (Nat.log2 n + 2) ≤ 2 * E_N * (Nat.log2 n + 1) := by
    calc E_N * (Nat.log2 n + 2) ≤ E_N * (2 * (Nat.log2 n + 1)) := Nat.mul_le_mul_left E_N (by omega)
      _ = 2 * E_N * (Nat.log2 n + 1) := by ring
  have h2 := dLvl_le_mul_log2_succ d n
  dsimp only [nisanLevelSlope] at h2
  have hpos : 1 ≤ Nat.log2 n + 1 := Nat.succ_pos _
  calc 2 * (2 * (E_N * (Nat.log2 n + 2)) + (d * (Nat.log2 n + 2) + 1) + 3)
      ≤ 2 * (2 * (2 * E_N * (Nat.log2 n + 1)) + (2 * d + 1) * (Nat.log2 n + 1) +
          4 * (Nat.log2 n + 1)) := by omega
    _ = (8 * E_N + 4 * d + 10) * (Nat.log2 n + 1) := by ring

/-! ### 2. `scalarNext` and `coinBit` resource certificates -/

section MachineCertificates

attribute [local fun_prop] ComputableInSpaceWithOutput.budget_natLe
attribute [local fun_prop] MultiTapePTM.ConfigurationGraph.coinSuccID_budget
attribute [local fun_prop] bad_budget radix_budget vertexBound_budget startID_budget
  queryIndex_budget

@[local fun_prop]
private theorem NisanScalars.fresh_budget {α : Type} {enc : α ↪ List Bool} {S : α → ℕ}
    {p : α → NisanParams} {lvl twoPowLvl hCand phase cur : α → ℕ}
    (hp : ComputableInSpaceWithOutput p enc encNisanParams S)
    (hlvl : ComputableInSpaceWithOutput lvl enc encNat S)
    (h2 : ComputableInSpaceWithOutput twoPowLvl enc encNat S)
    (hhC : ComputableInSpaceWithOutput hCand enc encNat S)
    (hph : ComputableInSpaceWithOutput phase enc encNat S)
    (hcur : ComputableInSpaceWithOutput cur enc encNat S) :
    ComputableInSpaceWithOutput (fun a => NisanScalars.fresh (p a) (lvl a) (twoPowLvl a) (hCand a)
      (phase a) (cur a)) enc encNisanScalars S := by
  space [NisanScalars.fresh]

@[local fun_prop]
private theorem walkLenOf_budget {α : Type} {enc : α ↪ List Bool} {S : α → ℕ}
    {sc : α → NisanScalars} (hsc : ComputableInSpaceWithOutput sc enc encNisanScalars S) :
    ComputableInSpaceWithOutput (fun a => walkLenOf (sc a)) enc encNat S := by
  space [walkLenOf]

@[local fun_prop]
private theorem startVertexOf_budget {α : Type} {enc : α ↪ List Bool} {S : α → ℕ}
    {sc : α → NisanScalars} (hsc : ComputableInSpaceWithOutput sc enc encNisanScalars S) :
    ComputableInSpaceWithOutput (fun a => startVertexOf (sc a)) enc encNat S := by
  space [startVertexOf]

@[local fun_prop]
private theorem walkHitOf_budget {α : Type} {enc : α ↪ List Bool} {S : α → ℕ}
    {k : ℕ} {State : Type} [Fintype State]
    {sc : α → NisanScalars} (hsc : ComputableInSpaceWithOutput sc enc encNisanScalars S) :
    ComputableInSpaceWithOutput (fun a => walkHitOf k (State := State) (sc a)) enc encBool S := by
  space [walkHitOf]

/-- The entire scalar transition `scalarNext M` runs in linear workspace `O(|encScalarIn q|)`
and hence (by `computableInSpace_exists_inO_two_pow`) in simultaneous `2 ^ O(|sc|)` time and
`O(|sc|)` space. -/
private theorem scalarNext_inSpace {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM k Bool State) :
    ComputableInSpaceWithOutput (scalarNext M) encScalarIn (encProd encNisanScalars encBool)
      (fun q => (encScalarIn q).length) := by
  open ComputableInSpaceWithOutput in
  unfold scalarNext
  dsimp only
  refine budget_iteProp (by space) (by space)
    (budget_iteProp (by space)
      (budget_iteProp (by space) (by space) (by space))
      (budget_iteProp (by space) (by space)
        (budget_iteProp (by space)
          (budget_iteProp (by space) (by space) (by space))
          (budget_iteProp (by space)
            (budget_iteProp (by space) (by space)
              (budget_iteProp (by space) (by space)
                (budget_iteProp (by space)
                  (budget_iteProp (by space) (by space) (by space))
                  (by space))))
            (by space)))))

/-- Arguments of one `foldl` step inside `coinBit`: `(b, r, rem, y)`. -/
private structure FoldCoinState where
  b : ℕ
  r : ℕ
  rem : ℕ
  y : ℕ

private enc_structure encFoldCoinState : FoldCoinState where
  b : encNat, r : encNat, rem : encNat, y : encNat

private def foldCoinStep (p : FoldCoinState × ℕ) : FoldCoinState :=
  ⟨p.1.b, p.1.r, p.1.rem - 1,
    if p.1.r.testBit (p.1.rem - 1) then toeplitzHashNat p.1.b p.2 0 p.1.y else p.1.y⟩

private theorem foldCoinStep_inSpace :
    ComputableInSpaceWithOutput foldCoinStep (encProd encFoldCoinState encNat) encFoldCoinState
      (fun p => (encProd encFoldCoinState encNat p).length) := by
  space [foldCoinStep]

private theorem coinBit_init_inSpace :
    ComputableInSpaceWithOutput
      (fun a : CoinArgs =>
        (⟨a.b, a.r, a.lvl,
          if a.phase = 2 then
            if a.r.testBit a.lvl then toeplitzHashNat a.b a.hCand 0 a.x else a.x
          else a.x⟩ : FoldCoinState))
      encCoinArgs encFoldCoinState (fun a => (encCoinArgs a).length) := by
  space

private theorem foldl_foldCoinStep_eq (hs : List ℕ) (s : FoldCoinState) :
    hs.foldl (fun st h => foldCoinStep (st, h)) s =
      ⟨s.b, s.r, (seedFold s.b s.r hs s.rem s.y).1, (seedFold s.b s.r hs s.rem s.y).2⟩ := by
  induction hs generalizing s with
  | nil => rfl
  | cons h hs ih =>
    simp only [List.foldl_cons, foldCoinStep, seedFold]
    exact ih _

private def coinBitInit (p : List ℕ × CoinArgs) : FoldCoinState :=
  ⟨p.2.b, p.2.r, p.2.lvl,
    if p.2.phase = 2 then
      if p.2.r.testBit p.2.lvl then toeplitzHashNat p.2.b p.2.hCand 0 p.2.x else p.2.x
    else p.2.x⟩

private theorem foldCoinStep_take_len (p : List ℕ × CoinArgs) (i : ℕ) :
    (encFoldCoinState ((p.1.take i).foldl (fun st h => foldCoinStep (st, h))
      (coinBitInit p))).length ≤ 8 * ((encCoinArgs p.2).length + p.2.b + 1) := by
  -- Track field invariants (`b`, `r`, `rem ≤ lvl`, and `|encNat y| ≤ |encNat x| + b`) by induction.
  have hy_bound : ∀ j,
      let st := (p.1.take j).foldl (fun st h => foldCoinStep (st, h)) (coinBitInit p)
      st.b = p.2.b ∧ st.r = p.2.r ∧ st.rem ≤ p.2.lvl ∧
      (encNat st.y).length ≤ (encNat p.2.x).length + p.2.b := by
    intro j
    induction j with
    | zero =>
      rw [List.take_zero, List.foldl_nil]
      refine ⟨rfl, rfl, le_rfl, ?_⟩
      dsimp only [coinBitInit]
      split_ifs
      · exact (length_encNat_le_of_lt_two_pow (toeplitzHashNat_lt ..)).trans (Nat.le_add_left _ _)
      · exact Nat.le_add_right _ _
      · exact Nat.le_add_right _ _
    | succ j ih =>
      by_cases hj : j < p.1.length
      · rw [List.take_succ_eq_append_getElem hj, List.foldl_append, List.foldl_cons, List.foldl_nil]
        obtain ⟨hb, hr, hrem, hy⟩ := ih
        refine ⟨hb, hr, (Nat.sub_le _ 1).trans hrem, ?_⟩
        rw [foldCoinStep]
        dsimp only
        split_ifs
        · rw [hb]
          exact (length_encNat_le_of_lt_two_pow (toeplitzHashNat_lt ..)).trans (Nat.le_add_left _ _)
        · exact hy
      · rw [List.take_of_length_le (by omega : p.1.length ≤ j + 1)]
        rw [List.take_of_length_le (by omega : p.1.length ≤ j)] at ih
        exact ih
  obtain ⟨hb, hr, hrem, hy⟩ := hy_bound i
  have hremL := length_encNat_mono hrem
  have hbL := encCoinArgs_b_length_le p.2
  have hrL := encCoinArgs_r_length_le p.2
  have hlvlL := encCoinArgs_lvl_length_le p.2
  have hxL := encCoinArgs_x_length_le p.2
  enc_len [encFoldCoinState_apply, encFoldCoinStateFields, hb, hr]

private theorem mul_add_two_pow_le {a M E : ℕ} (ha : 1 ≤ a) :
    (a * M + 2) * 2 ^ E ≤ a * ((M + 2) * 2 ^ E) := by
  have h : a * M + 2 ≤ a * (M + 2) := by
    rw [Nat.mul_add]
    omega
  calc _ ≤ (a * (M + 2)) * 2 ^ E := Nat.mul_le_mul_right _ h
    _ = a * ((M + 2) * 2 ^ E) := by ring

/-- Combined exponential constant `20 * (K0 + K1 + Kb + 1)` for `coinBit_exists_inO`. -/
private def coinBitExpConst (K0 K1 Kb : ℕ) : ℕ :=
  20 * (K0 + K1 + Kb + 1)

private theorem coinBit_time_bound (p : List ℕ × CoinArgs) (K0 K1 Kb : ℕ) :
    (encProd (encList encNat) encCoinArgs p).length +
      ((encProd (encList encNat) encCoinArgs p).length +
        ((encCoinArgs p.2).length + 2) * 2 ^ (K0 * (encCoinArgs p.2).length)) +
      (p.1.length + 1) *
        ((18 * coinArgsBound p.1 p.2 + 2) * 2 ^ (coinBitExpConst K0 K1 Kb * coinArgsBound p.1 p.2) +
          8 * ((encCoinArgs p.2).length + p.2.b + 1) + (encList encNat p.1).length) +
      ((encFoldCoinState (p.1.foldl (fun st h => foldCoinStep (st, h)) (coinBitInit p))).length +
          2) *
        2 ^ (Kb *
          (encFoldCoinState
            (p.1.foldl (fun st h => foldCoinStep (st, h)) (coinBitInit p))).length) ≤
      100 * ((p.1.length + 1) * ((encProd (encList encNat) encCoinArgs p).length +
        (coinArgsBound p.1 p.2 + 2) *
          2 ^ (coinBitExpConst K0 K1 Kb * coinArgsBound p.1 p.2)) + 1) := by
  set encP := encProd (encList encNat) encCoinArgs
  set K := coinBitExpConst K0 K1 Kb
  set Mfn := coinArgsBound p.1 p.2
  set finSt := p.1.foldl (fun st h => foldCoinStep (st, h)) (coinBitInit p)
  -- Bound the initialization and final bit-extraction costs against `(Mfn + 2) * 2 ^ (K * Mfn)`.
  have hfin_len : (encFoldCoinState finSt).length ≤ 8 * ((encCoinArgs p.2).length + p.2.b + 1) := by
    simpa only [List.take_length] using foldCoinStep_take_len p p.1.length
  have hM_ge : (encCoinArgs p.2).length + p.2.b + 1 ≤ Mfn := by
    dsimp only [Mfn, coinArgsBound]
    omega
  have hK0 : K0 ≤ K := by
    dsimp only [K, coinBitExpConst]
    omega
  have h0_le : ((encCoinArgs p.2).length + 2) * 2 ^ (K0 * (encCoinArgs p.2).length) ≤
      (Mfn + 2) * 2 ^ (K * Mfn) :=
    Nat.mul_le_mul (by omega)
      (Nat.pow_le_pow_right two_pos (Nat.mul_le_mul hK0 (by omega)))
  have hb_le : ((encFoldCoinState finSt).length + 2) * 2 ^ (Kb * (encFoldCoinState finSt).length) ≤
      (8 * Mfn + 2) * 2 ^ (K * Mfn) := by
    refine Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right two_pos ?_)
    have hKb : Kb * 8 ≤ K := by
      dsimp only [K, coinBitExpConst]
      omega
    calc Kb * _ ≤ Kb * (8 * Mfn) := Nat.mul_le_mul_left Kb (by omega)
      _ = (Kb * 8) * Mfn := (Nat.mul_assoc ..).symm
      _ ≤ K * Mfn := Nat.mul_le_mul_right _ hKb
  -- Bound the fold-loop cost across `p.1.length + 1` rounds and sum all contributions.
  have hlen_p1 : (encList encNat p.1).length ≤ (encP p).length := by enc_len [encP]
  have h8m : 8 * ((encCoinArgs p.2).length + p.2.b + 1) ≤ 8 * ((Mfn + 2) * 2 ^ (K * Mfn)) :=
    Nat.mul_le_mul_left 8 ((by omega : _ ≤ Mfn + 2).trans (Nat.le_mul_of_pos_right _
      Nat.one_le_two_pow))
  have h18m := mul_add_two_pow_le (a := 18) (M := Mfn) (E := K * Mfn) (by decide)
  have h8b := mul_add_two_pow_le (a := 8) (M := Mfn) (E := K * Mfn) (by decide)
  have hprod_le : (Mfn + 2) * 2 ^ (K * Mfn) ≤
      (p.1.length + 1) * ((encP p).length + (Mfn + 2) * 2 ^ (K * Mfn)) :=
    (Nat.le_add_left _ _).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  have hlen_le : (encP p).length ≤
      (p.1.length + 1) * ((encP p).length + (Mfn + 2) * 2 ^ (K * Mfn)) :=
    (Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  have hround_le : (p.1.length + 1) * ((18 * Mfn + 2) * 2 ^ (K * Mfn) +
      8 * ((encCoinArgs p.2).length + p.2.b + 1) + (encList encNat p.1).length) ≤
      27 * ((p.1.length + 1) * ((encP p).length + (Mfn + 2) * 2 ^ (K * Mfn))) := by
    calc _ ≤ (p.1.length + 1) * (26 * ((Mfn + 2) * 2 ^ (K * Mfn)) + (encP p).length) :=
          Nat.mul_le_mul_left _ (by omega)
      _ ≤ (p.1.length + 1) * (27 * ((encP p).length + (Mfn + 2) * 2 ^ (K * Mfn))) :=
          Nat.mul_le_mul_left _ (by omega)
      _ = 27 * ((p.1.length + 1) * ((encP p).length + (Mfn + 2) * 2 ^ (K * Mfn))) := by ring
  omega

/-- `coinBit` via `ComputableInOWithOutput.foldl` over `hs`: time is exponential only in the
`O(log m)`
scalar/seed size `coinArgsBound` (hence `poly(m)`), and workspace is linear in
`|encList encNat hs| + |encCoinArgs a| + b` (hence `O(log² m)`). -/
private theorem coinBit_exists_inO :
    ∃ K : ℕ, ComputableInOWithOutput (fun p : List ℕ × CoinArgs => coinBit p.1 p.2)
      (encProd (encList encNat) encCoinArgs) encBool
      (fun p =>
        (p.1.length + 1) * ((encProd (encList encNat) encCoinArgs p).length +
          (coinArgsBound p.1 p.2 + 2) * 2 ^ (K * coinArgsBound p.1 p.2)))
      (fun p => (encProd (encList encNat) encCoinArgs p).length + p.2.b) := by
  -- Upgrade the init, fold-step, and bit-extraction space certificates via configuration counting.
  obtain ⟨K1, hstepO⟩ := computableInSpace_exists_inO_two_pow foldCoinStep_inSpace
  obtain ⟨K0, hinitO⟩ := computableInSpace_exists_inO_two_pow coinBit_init_inSpace
  have hbit_sp :
    ComputableInSpaceWithOutput (fun s : FoldCoinState => s.y.testBit 0) encFoldCoinState encBool
      (fun s => (encFoldCoinState s).length) := by space
  obtain ⟨Kb, hbitO⟩ := computableInSpace_exists_inO_two_pow hbit_sp
  let encP := encProd (encList encNat) encCoinArgs
  let K := coinBitExpConst K0 K1 Kb
  have hpair_len (p : List ℕ × CoinArgs) (i : ℕ) (hi : i < p.1.length) :
      (encProd encFoldCoinState encNat
        ((p.1.take i).foldl (fun st h => foldCoinStep (st, h)) (coinBitInit p), p.1[i])).length ≤
        18 * coinArgsBound p.1 p.2 := by
    have h1 := foldCoinStep_take_len p i
    have h2 : (encNat p.1[i]).length ≤ listMax (fun h => (encNat h).length) p.1 :=
      le_listMax (f := fun h => (encNat h).length) (List.getElem_mem hi)
    enc_len [coinArgsBound]
  -- Apply `ComputableInOWithOutput.foldl` over the seed list `p.1`, then compose with bit-0
  -- extraction.
  have hfold := ComputableInOWithOutput.foldl (encA := encNat) (encL := encList encNat)
    (step := fun st h => foldCoinStep (st, h))
    (ComputableInOWithOutput.fst (encList encNat) encCoinArgs)
    (hinitO.comp (ComputableInOWithOutput.snd (encList encNat) encCoinArgs)) hstepO
    (R := fun p => (18 * coinArgsBound p.1 p.2 + 2) * 2 ^ (K * coinArgsBound p.1 p.2))
    (Q := fun p => 18 * coinArgsBound p.1 p.2)
    (B := fun p => 8 * ((encCoinArgs p.2).length + p.2.b + 1))
    (fun p i hi => by
      have hpl := hpair_len p i hi
      dsimp only [coinBitInit] at hpl
      dsimp only [Function.comp_apply]
      refine Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right two_pos ?_)
      have hK1 : K1 * 18 ≤ K := by
        dsimp only [K, coinBitExpConst]
        omega
      calc K1 * _ ≤ K1 * (18 * coinArgsBound p.1 p.2) := Nat.mul_le_mul_left K1 hpl
        _ = (K1 * 18) * coinArgsBound p.1 p.2 := (Nat.mul_assoc ..).symm
        _ ≤ K * coinArgsBound p.1 p.2 := Nat.mul_le_mul_right _ hK1)
    (fun p i hi => by
      dsimp only [Function.comp_apply]
      exact hpair_len p i hi)
    (fun p i _ => by
      dsimp only [Function.comp_apply]
      exact foldCoinStep_take_len p i)
  refine ⟨K, ((hbitO.comp hfold).of_enc_eq fun p => ?_).mono 100
    (fun p => coinBit_time_bound p K0 K1 Kb) (fun p => ?_)⟩
  · dsimp only [Function.comp_apply, coinBit]
    rw [foldl_foldCoinStep_eq]
  · dsimp only [Function.comp_apply]
    have hfin_len := by simpa only [List.take_length] using foldCoinStep_take_len p p.1.length
    have hmax_le : listMax (fun h => (encNat h).length) p.1 ≤ (encList encNat p.1).length :=
      listMax_le fun h hh => length_le_encList_of_mem encNat hh
    have hlen_p1 : (encList encNat p.1).length ≤ (encP p).length := by enc_len [encP]
    have hlen_p2 : (encCoinArgs p.2).length ≤ (encP p).length := by enc_len [encP]
    dsimp only [coinArgsBound, encP, coinBitInit] at hlen_p1 hlen_p2 hfin_len hmax_le ⊢
    omega

/-! ### 3. Initialization and encoding-length certificates -/

/-- `mkNisanStart` is computable in `O(log₂ |enc a|)` space, and hence in simultaneous
`poly(|enc a|)` time and `O(log₂ |enc a|)` space. -/
theorem nisanStart_inSpace {α : Type} {enc : α ↪ List Bool}
    {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM k Bool State) (D d : ℕ) :
    ComputableInSpaceWithOutput (fun a : α => mkNisanStart k M D d (enc a).length) enc encNisanState
      (fun a => Nat.log2 (enc a).length) := by
  open ComputableInSpaceWithOutput in
  let S (a : α) : ℕ := Nat.log2 (enc a).length
  let dLvlFn (a : α) : ℕ := d * (S a + 2) + 1
  let logNFn (a : α) : ℕ := D * Fintype.card (Register k) * (S a + 2)
  let bFn (a : α) : ℕ := 2 * (2 * logNFn a + dLvlFn a + 3)
  -- Compute input length `m` and `⌊log₂ m⌋` in logarithmic space.
  have hm : ComputableInSpaceWithOutput (fun a : α => (enc a).length) enc encNat S :=
    ((ComputableInLogSpace.unaryToBinary ComputableInLogSpace.bitsLength).inSpace_of_length_log
      ⟨1, fun w => by
        simpa only [one_mul, encBits_apply] using length_encNat_le_log2 (le_refl w.length)⟩
    ).of_encIn_eq enc fun a => (encBits_apply (enc a)).symm
  have hℓ : ComputableInSpaceWithOutput S enc encNat S :=
    ((ComputableInLogSpace.unaryToBinary
      (ComputableInLogSpace.unaryLog2 ComputableInLogSpace.bitsLength)).inSpace_of_length_log
      ⟨1, fun w => by
        simpa only [one_mul, encBits_apply] using
          length_encNat_le_log2 (Nat.log2_le_self w.length)⟩
    ).of_encIn_eq enc fun a => (encBits_apply (enc a)).symm
  have hdLvl : ComputableInSpaceWithOutput dLvlFn enc encNat S := by space
  have hb : ComputableInSpaceWithOutput bFn enc encNat S := by space
  -- Compute `2 ^ e` in `O(S)` space whenever `e ≤ C * (S + 1)`.
  have h2pow_lin (e : α → ℕ) (he : ComputableInSpaceWithOutput e enc encNat S)
      (C : ℕ) (hC : ∀ a, e a ≤ C * (S a + 1)) :
      ComputableInSpaceWithOutput (fun a => 2 ^ e a) enc encNat S :=
    budget_natPow_variable (budget_const 2) he
      ⟨4 * C + 4, fun a => by
        have h2len : (encNat 2).length = 2 := rfl
        have hlen := length_encNat_le_self (e a)
        have hea : e a ≤ C * (S a + 1) := hC a
        have hmul : (e a + 1) * 2 ≤ 2 * (C * (S a + 1)) + 2 := by omega
        have h1 : 1 ≤ S a + 1 := Nat.succ_pos _
        have h4 : (4 * C + 4) * (S a + 1) = 4 * (C * (S a + 1)) + 4 * (S a + 1) := by ring
        dsimp only [S] at hea hmul h1 h4 ⊢
        rw [h2len, h4]
        omega⟩
  have h2d := h2pow_lin dLvlFn hdLvl (nisanLevelSlope d) fun a =>
    dLvl_le_mul_log2_succ d (enc a).length
  let Cb : ℕ := nisanBlockSlope k D d
  have hb_le (a : α) : bFn a ≤ Cb * (S a + 1) := b_le_Cb_mul_log2_succ _ d (enc a).length
  have h2b := h2pow_lin bFn hb Cb hb_le
  have h22b := h2pow_lin (fun a => 2 * bFn a) (by space) (2 * Cb)
    fun a => (Nat.mul_le_mul_left 2 (hb_le a)).trans_eq (by ring)
  have h23b := h2pow_lin (fun a => 3 * bFn a - 1) (by space) (3 * Cb)
    fun a => (Nat.sub_le _ 1).trans ((Nat.mul_le_mul_left 3 (hb_le a)).trans_eq (by ring))
  have hp :
      ComputableInSpaceWithOutput
        (fun a => mkNisanParams k M D d (enc a).length) enc encNisanParams S :=
    (encNisanParams_mk_budget hm (by space) (by space) (by space) hdLvl h2d hb h2b h22b
      h23b).of_enc_eq fun _ => rfl
  space [mkNisanStart]

private theorem length_encNisanParams_le (P : NisanParams) :
    (encNisanParams P).length ≤
      2 * ((encNat P.m).length + (encNat P.B).length + (encNat P.N).length + (encNat P.u0).length +
        (encNat P.dLvl).length + (encNat P.twoPowDLvl).length + (encNat P.b).length +
        (encNat P.twoPowB).length + (encNat P.twoPow2B).length +
        (encNat P.twoPow3B1).length) + 10 := by
  enc_len [encNisanParams_apply, encNisanParamsFields]

private theorem length_encNisanScalars_le (sc : NisanScalars) :
    (encNisanScalars sc).length ≤
      2 * ((encNisanParams sc.p).length + (encNat sc.lvl).length + (encNat sc.twoPowLvl).length +
        (encNat sc.hCand).length + (encNat sc.q1).length + (encNat sc.q3).length +
        (encNat sc.q2).length + (encNat sc.totalErr).length + (encNat sc.sumProd).length +
        (encNat sc.cnt1).length + (encNat sc.phase).length + (encNat sc.x).length +
        (encNat sc.accCnt).length + (encNat sc.r).length + (encNat sc.cur).length) + 16 := by
  enc_len [encNisanScalars_apply, encNisanScalarsFields]

private theorem length_encNat_two_pow_le {e C : ℕ} (h : e ≤ C) :
    (encNat (2 ^ e)).length ≤ C + 1 :=
  length_encNat_le_of_lt_two_pow ((Nat.pow_le_pow_right two_pos h).trans_lt
    (Nat.pow_lt_pow_right one_lt_two (Nat.lt_succ_self _)))

section StateLengths

variable {k : ℕ} {State : Type} [Fintype State] (M : MultiTapePTM k Bool State)

/-- Per-field encoding-length bounds for `pOf M D d w`. -/
private structure ValidParamsBounds (D d : ℕ) (w : List Bool) : Prop where
  N_len_le : (encNat (pOf M D d w).N).length ≤ nisanVertexExp k D * (Nat.log2 w.length + 2) + 1
  dLvl_le : (pOf M D d w).dLvl ≤ nisanLevelSlope d * (Nat.log2 w.length + 1)
  twoPowDLvl_len_le :
    (encNat (pOf M D d w).twoPowDLvl).length ≤ nisanLevelSlope d * (Nat.log2 w.length + 1) + 1
  b_le : (pOf M D d w).b ≤ nisanBlockSlope k D d * (Nat.log2 w.length + 1)
  twoPowB_len_le :
    (encNat (pOf M D d w).twoPowB).length ≤ nisanBlockSlope k D d * (Nat.log2 w.length + 1) + 1
  twoPow2B_len_le :
    (encNat (pOf M D d w).twoPow2B).length ≤
      2 * nisanBlockSlope k D d * (Nat.log2 w.length + 1) + 1
  twoPow3B1_len_le :
    (encNat (pOf M D d w).twoPow3B1).length ≤
      3 * nisanBlockSlope k D d * (Nat.log2 w.length + 1) + 1
  params_len_le :
    (encNisanParams (pOf M D d w)).length ≤ 30 * (nisanParamScale k D d * (Nat.log2 w.length + 1))

/-- Shared encoding-length bounds for the five scalar fields appearing in both `encNisanScalars`
and `encCoinArgs`. -/
private structure ValidScalarsCommonLengths (D d : ℕ) (w : List Bool) (s : NisanState) : Prop where
  lvl_len_le : (encNat s.sc.lvl).length ≤ nisanLevelSlope d * (Nat.log2 w.length + 1)
  hCand_len_le :
    (encNat s.sc.hCand).length ≤ 3 * nisanBlockSlope k D d * (Nat.log2 w.length + 1) + 1
  phase_len_le : (encNat s.sc.phase).length ≤ 4
  x_len_le : (encNat s.sc.x).length ≤ nisanBlockSlope k D d * (Nat.log2 w.length + 1) + 1
  r_len_le : (encNat s.sc.r).length ≤ nisanLevelSlope d * (Nat.log2 w.length + 1) + 3

/-- Per-field encoding length bounds for `pOf M D d w`. -/
private theorem validParams_lengths_le (D d : ℕ) (w : List Bool)
    (hu0_lt : (pOf M D d w).u0 < (pOf M D d w).N) :
    ValidParamsBounds M D d w := by
  set ℓ := Nat.log2 w.length
  let P := pOf M D d w
  set E_N := nisanVertexExp k D
  set C_b := nisanBlockSlope k D d
  set C_d := nisanLevelSlope d
  set K0 := nisanParamScale k D d
  -- Bound `(w.length + 2) ^ e` bit lengths using `w.length + 2 ≤ 2 ^ (ℓ + 2)`.
  have hm2_le : w.length + 2 ≤ 2 ^ (ℓ + 2) := by
    have : w.length < 2 ^ (ℓ + 1) := Nat.lt_log2_self
    rw [pow_succ]
    omega
  have hpow_len (e : ℕ) : (encNat ((w.length + 2) ^ e)).length ≤ e * (ℓ + 2) + 1 :=
    length_encNat_le_of_lt_two_pow <|
      calc (w.length + 2) ^ e ≤ (2 ^ (ℓ + 2)) ^ e := Nat.pow_le_pow_left hm2_le e
        _ = 2 ^ (e * (ℓ + 2)) := by rw [← pow_mul, mul_comm]
        _ < 2 ^ (e * (ℓ + 2) + 1) := Nat.pow_lt_pow_right one_lt_two (Nat.lt_succ_self _)
  have hm_len : (encNat P.m).length ≤ ℓ + 1 :=
    (pOf_m M D d w).symm ▸ length_encNat_le_log2 (le_refl w.length)
  have hB_len : (encNat P.B).length ≤ D * (ℓ + 2) + 1 :=
    ((pOf_B M D d w).trans rfl).symm ▸ hpow_len D
  have hN_len : (encNat P.N).length ≤ E_N * (ℓ + 2) + 1 :=
    ((pOf_N M D d w).trans (vertexBound_eq_pow (k := k) D w.length)).symm ▸ hpow_len E_N
  have hu0_len : (encNat P.u0).length ≤ E_N * (ℓ + 2) + 1 :=
    (length_encNat_mono hu0_lt.le).trans hN_len
  -- Bound the level/block exponents and their cached powers of two.
  have hdLvl_le : P.dLvl ≤ C_d * (ℓ + 1) :=
    (pOf_dLvl M D d w).symm ▸ dLvl_le_mul_log2_succ d w.length
  have hdLvl_len : (encNat P.dLvl).length ≤ C_d * (ℓ + 1) :=
    (length_encNat_le_self _).trans hdLvl_le
  have h2d_len : (encNat P.twoPowDLvl).length ≤ C_d * (ℓ + 1) + 1 :=
    (pOf_twoPowDLvl M D d w).symm ▸ length_encNat_two_pow_le hdLvl_le
  have hb_le : P.b ≤ C_b * (ℓ + 1) :=
    (pOf_b M D d w).symm ▸ b_le_Cb_mul_log2_succ E_N d w.length
  have hb_len : (encNat P.b).length ≤ C_b * (ℓ + 1) := (length_encNat_le_self _).trans hb_le
  have h2b_len : (encNat P.twoPowB).length ≤ C_b * (ℓ + 1) + 1 :=
    (pOf_twoPowB M D d w).symm ▸ length_encNat_two_pow_le hb_le
  have h22b_len : (encNat P.twoPow2B).length ≤ 2 * C_b * (ℓ + 1) + 1 :=
    (pOf_twoPow2B M D d w).symm ▸
      length_encNat_two_pow_le ((Nat.mul_le_mul_left 2 hb_le).trans_eq (Nat.mul_assoc ..).symm)
  have h23b_len : (encNat P.twoPow3B1).length ≤ 3 * C_b * (ℓ + 1) + 1 :=
    (pOf_twoPow3B1 M D d w).symm ▸ length_encNat_two_pow_le
      ((Nat.sub_le _ 1).trans ((Nat.mul_le_mul_left 3 hb_le).trans_eq (Nat.mul_assoc ..).symm))
  refine ⟨hN_len, hdLvl_le, h2d_len, hb_le, h2b_len, h22b_len, h23b_len, ?_⟩
  -- Sum all ten field lengths against `30 * (K0 * (ℓ + 1))`.
  have hD_le : D * (ℓ + 2) ≤ 2 * (D * (ℓ + 1)) :=
    (Nat.mul_le_mul_left D (show ℓ + 2 ≤ 2 * (ℓ + 1) by omega)).trans_eq (by ring)
  have hEN_le : E_N * (ℓ + 2) ≤ 2 * (E_N * (ℓ + 1)) :=
    (Nat.mul_le_mul_left E_N (show ℓ + 2 ≤ 2 * (ℓ + 1) by omega)).trans_eq (by ring)
  have hK0_expand : K0 * (ℓ + 1) = E_N * (ℓ + 1) + D * (ℓ + 1) + C_b * (ℓ + 1) +
      C_d * (ℓ + 1) + 10 * (ℓ + 1) := by
    dsimp only [K0, nisanParamScale, E_N, C_b, C_d]
    ring
  have hle := length_encNisanParams_le P
  have h2Cb : 2 * C_b * (ℓ + 1) = 2 * (C_b * (ℓ + 1)) := by ring
  have h3Cb : 3 * C_b * (ℓ + 1) = 3 * (C_b * (ℓ + 1)) := by ring
  dsimp only [P] at hm_len hB_len hN_len hu0_len hdLvl_len h2d_len
  dsimp only [P] at hb_len h2b_len h22b_len h23b_len hle ⊢
  change (encNisanParams (pOf M D d w)).length ≤ 30 * (K0 * (ℓ + 1))
  omega

private theorem validScalars_common_field_lengths (D d : ℕ) (w : List Bool) (s : NisanState)
    (hvs : ValidState M D d w s) (hu0_lt : (pOf M D d w).u0 < (pOf M D d w).N) :
    ValidScalarsCommonLengths (k := k) D d w s := by
  have hp := validParams_lengths_le M D d w hu0_lt
  refine ⟨(length_encNat_mono hvs.lvl_le).trans ((length_encNat_le_self _).trans hp.dLvl_le),
    (length_encNat_mono hvs.hCand_le).trans hp.twoPow3B1_len_le,
    (length_encNat_le_self _).trans hvs.phase_le,
    (length_encNat_mono hvs.x_le).trans hp.twoPowB_len_le, ?_⟩
  have h1 := (length_encNat_mono hvs.r_le).trans (length_encNat_mul_le 2 _)
  have h2len : (encNat 2).length = 2 := rfl
  have h2d := hp.twoPowDLvl_len_le
  omega

/-- Encoding length bound on `s.sc` under `ValidState`. -/
private theorem validScalars_enc_length_le (D d : ℕ) (w : List Bool) (s : NisanState)
    (hvs : ValidState M D d w s) (hu0_lt : (pOf M D d w).u0 < (pOf M D d w).N) :
    (encNisanScalars s.sc).length ≤ 2000 * nisanParamScale k D d * (Nat.log2 w.length + 1) := by
  set ℓ := Nat.log2 w.length
  set E_N := nisanVertexExp k D
  set C_b := nisanBlockSlope k D d
  set C_d := nisanLevelSlope d
  set K0 := nisanParamScale k D d
  have hp := validParams_lengths_le M D d w hu0_lt
  have hcm := validScalars_common_field_lengths M D d w s hvs hu0_lt
  have hN_len : (encNat (pOf M D d w).N).length ≤ E_N * (ℓ + 2) + 1 := hp.N_len_le
  have h2d_len : (encNat (pOf M D d w).twoPowDLvl).length ≤ C_d * (ℓ + 1) + 1 :=
    hp.twoPowDLvl_len_le
  have h2b_len : (encNat (pOf M D d w).twoPowB).length ≤ C_b * (ℓ + 1) + 1 := hp.twoPowB_len_le
  have h22b_len : (encNat (pOf M D d w).twoPow2B).length ≤ 2 * C_b * (ℓ + 1) + 1 :=
    hp.twoPow2B_len_le
  have hP_len : (encNisanParams (pOf M D d w)).length ≤ 30 * (K0 * (ℓ + 1)) := hp.params_len_le
  have hlvl_len : (encNat s.sc.lvl).length ≤ C_d * (ℓ + 1) := hcm.lvl_len_le
  have hhC_len : (encNat s.sc.hCand).length ≤ 3 * C_b * (ℓ + 1) + 1 := hcm.hCand_len_le
  have hph_len : (encNat s.sc.phase).length ≤ 4 := hcm.phase_len_le
  have hx_len : (encNat s.sc.x).length ≤ C_b * (ℓ + 1) + 1 := hcm.x_len_le
  have hr_len : (encNat s.sc.r).length ≤ C_d * (ℓ + 1) + 3 := hcm.r_len_le
  -- Bound the remaining scalar fields (`twoPowLvl`, indices, accumulators) from `ValidState`.
  have h2lvl_len : (encNat s.sc.twoPowLvl).length ≤ C_d * (ℓ + 1) + 1 := by
    have hle : s.sc.twoPowLvl ≤ (pOf M D d w).twoPowDLvl := by
      rw [hvs.twoPowLvl_eq, pOf_twoPowDLvl]
      exact Nat.pow_le_pow_right two_pos hvs.lvl_le
    exact (length_encNat_mono hle).trans h2d_len
  have hq1_len := (length_encNat_mono hvs.q1_lt.le).trans hN_len
  have hq3_len := (length_encNat_mono hvs.q3_lt.le).trans hN_len
  have hq2_len := (length_encNat_mono hvs.q2_lt.le).trans hN_len
  have hcur_len := (length_encNat_mono hvs.cur_lt.le).trans hN_len
  have hsp_len : (encNat s.sc.sumProd).length ≤ E_N * (ℓ + 2) + 2 * C_b * (ℓ + 1) + 2 := by
    have h1 := length_encNat_mono hvs.sumProd_le
    have h2 := length_encNat_mul_le (pOf M D d w).N (pOf M D d w).twoPow2B
    omega
  have herr_len : (encNat s.sc.totalErr).length ≤ 3 * E_N * (ℓ + 2) + 2 * C_b * (ℓ + 1) + 6 := by
    have h1 := length_encNat_mono hvs.totalErr_le
    have h2 := length_encNat_mul_le ((pOf M D d w).N ^ 2 * ((pOf M D d w).N + 1))
      (pOf M D d w).twoPow2B
    have h3 := length_encNat_mul_le ((pOf M D d w).N ^ 2) ((pOf M D d w).N + 1)
    have h4 : (encNat ((pOf M D d w).N ^ 2)).length ≤ 2 * (encNat (pOf M D d w).N).length := by
      rw [sq]
      have := length_encNat_mul_le (pOf M D d w).N (pOf M D d w).N
      omega
    have h5 : (encNat ((pOf M D d w).N + 1)).length ≤ (encNat (pOf M D d w).N).length + 2 := by
      have := length_encNat_add_le_add (pOf M D d w).N 1
      have h1len : (encNat 1).length = 1 := rfl
      omega
    have h3EN : 3 * (E_N * (ℓ + 2)) = 3 * E_N * (ℓ + 2) := by ring
    omega
  -- Sum all fifteen scalar field lengths against `2000 * K0 * (ℓ + 1)`.
  have hc1_len := (length_encNat_mono hvs.cnt1_le).trans h2b_len
  have hacc_len := (length_encNat_mono hvs.accCnt_le).trans h2b_len
  have hEN_le : E_N * (ℓ + 2) ≤ 2 * (E_N * (ℓ + 1)) :=
    (Nat.mul_le_mul_left E_N (show ℓ + 2 ≤ 2 * (ℓ + 1) by omega)).trans_eq (by ring)
  have h3EN_le : 3 * E_N * (ℓ + 2) ≤ 6 * (E_N * (ℓ + 1)) :=
    (Nat.mul_le_mul_left (3 * E_N) (show ℓ + 2 ≤ 2 * (ℓ + 1) by omega)).trans_eq (by ring)
  have h2Cb : 2 * C_b * (ℓ + 1) = 2 * (C_b * (ℓ + 1)) := by ring
  have h3Cb : 3 * C_b * (ℓ + 1) = 3 * (C_b * (ℓ + 1)) := by ring
  have hK0_expand : K0 * (ℓ + 1) = E_N * (ℓ + 1) + D * (ℓ + 1) + C_b * (ℓ + 1) +
      C_d * (ℓ + 1) + 10 * (ℓ + 1) := by
    dsimp only [K0, nisanParamScale, E_N, C_b, C_d]
    ring
  have hP_s : (encNisanParams s.sc.p).length ≤ 30 * (K0 * (ℓ + 1)) := hvs.p_eq ▸ hP_len
  have hsc_le := length_encNisanScalars_le s.sc
  rw [Nat.mul_assoc]
  omega

/-- Encoding length bound on the coin-argument bundle `s.coinBound` under `ValidState`. -/
private theorem validScalars_coin_length_le (D d : ℕ) (w : List Bool) (s : NisanState)
    (hvs : ValidState M D d w s) (hu0_lt : (pOf M D d w).u0 < (pOf M D d w).N) :
    s.coinBound ≤ 2000 * nisanParamScale k D d * (Nat.log2 w.length + 1) := by
  set ℓ := Nat.log2 w.length
  set E_N := nisanVertexExp k D
  set C_b := nisanBlockSlope k D d
  set C_d := nisanLevelSlope d
  set K0 := nisanParamScale k D d
  have hp := validParams_lengths_le M D d w hu0_lt
  have hcm := validScalars_common_field_lengths M D d w s hvs hu0_lt
  have h23b_len : (encNat (pOf M D d w).twoPow3B1).length ≤ 3 * C_b * (ℓ + 1) + 1 :=
    hp.twoPow3B1_len_le
  have hb_le : (pOf M D d w).b ≤ C_b * (ℓ + 1) := hp.b_le
  have hlvl_len : (encNat s.sc.lvl).length ≤ C_d * (ℓ + 1) := hcm.lvl_len_le
  have hhC_len : (encNat s.sc.hCand).length ≤ 3 * C_b * (ℓ + 1) + 1 := hcm.hCand_len_le
  have hph_len : (encNat s.sc.phase).length ≤ 4 := hcm.phase_len_le
  have hx_len : (encNat s.sc.x).length ≤ C_b * (ℓ + 1) + 1 := hcm.x_len_le
  have hr_len : (encNat s.sc.r).length ≤ C_d * (ℓ + 1) + 3 := hcm.r_len_le
  have hmax_hs : listMax (fun h => (encNat h).length) s.hs ≤ 3 * C_b * (ℓ + 1) + 1 :=
    listMax_le fun h hh => (length_encNat_mono (hvs.hs_lt h hh).le).trans h23b_len
  have hb_len : (encNat (pOf M D d w).b).length ≤ C_b * (ℓ + 1) :=
    (length_encNat_le_self _).trans hb_le
  have h3Cb : 3 * C_b * (ℓ + 1) = 3 * (C_b * (ℓ + 1)) := by ring
  have hK0_expand : K0 * (ℓ + 1) = E_N * (ℓ + 1) + D * (ℓ + 1) + C_b * (ℓ + 1) +
      C_d * (ℓ + 1) + 10 * (ℓ + 1) := by
    dsimp only [K0, nisanParamScale, E_N, C_b, C_d]
    ring
  dsimp only [NisanState.coinBound, coinArgsBound, NisanState.coinArgs]
  rw [hvs.p_eq, Nat.mul_assoc]
  enc_len [encCoinArgs_apply, encCoinArgsFields]

/-- Size bounds on `encNisanScalars`, `encNisanState`, and `s.coinBound` under `ValidState`. -/
theorem validState_lengths_le (D d : ℕ) :
    ∃ C_sc C_st : ℕ, ∀ (w : List Bool) (s : NisanState),
      ValidState M D d w s → (pOf M D d w).u0 < (pOf M D d w).N →
      ValidStateLengths C_sc C_st w s := by
  let E_N := nisanVertexExp k D
  let C_b := nisanBlockSlope k D d
  let C_d := nisanLevelSlope d
  let K0 := nisanParamScale k D d
  refine ⟨2000 * K0, 20000 * (C_d + 1) * K0, fun w s hvs hu0_lt => ?_⟩
  have hsc_len := validScalars_enc_length_le M D d w s hvs hu0_lt
  have hcoin_len := validScalars_coin_length_le M D d w s hvs hu0_lt
  have hp := validParams_lengths_le M D d w hu0_lt
  set ℓ := Nat.log2 w.length
  refine ⟨hsc_len, ?_, hcoin_len⟩
  -- Bound `encList encNat s.hs` by `O(log² |w|)` using `s.hs.length ≤ dLvl = O(log |w|)`.
  have hhs_len : (encList encNat s.hs).length ≤ C_d * (ℓ + 1) * (6 * C_b * (ℓ + 1) + 3) := by
    have h1 := length_encList_le encNat s.hs (b := 3 * C_b * (ℓ + 1) + 1)
      (fun h hh => (length_encNat_mono (hvs.hs_lt h hh).le).trans hp.twoPow3B1_len_le)
    have hlen_hs : s.hs.length ≤ C_d * (ℓ + 1) := by
      rw [← hvs.lvl_eq]
      exact hvs.lvl_le.trans hp.dLvl_le
    calc (encList encNat s.hs).length ≤ s.hs.length * (2 * (3 * C_b * (ℓ + 1) + 1) + 1) := h1
      _ ≤ C_d * (ℓ + 1) * (6 * C_b * (ℓ + 1) + 3) :=
        Nat.mul_le_mul hlen_hs (le_of_eq (by ring))
  -- Combine seed-list and scalar lengths into `20000 * (C_d + 1) * K0 * (ℓ + 1) ^ 2`.
  simp only [encNisanState_apply, encNisanStateFields, length_encProd]
  have h1 : ℓ + 1 ≤ (ℓ + 1) ^ 2 := Nat.le_self_pow two_ne_zero _
  have hK0_expand : K0 * (ℓ + 1) = E_N * (ℓ + 1) + D * (ℓ + 1) + C_b * (ℓ + 1) +
      C_d * (ℓ + 1) + 10 * (ℓ + 1) := by
    dsimp only [K0, nisanParamScale, E_N, C_b, C_d]
    ring
  have h2 : C_d * (ℓ + 1) * (6 * C_b * (ℓ + 1) + 3) ≤ 9 * ((C_d + 1) * K0 * (ℓ + 1) ^ 2) := by
    have h6 : 6 * C_b * (ℓ + 1) + 3 ≤ 9 * (K0 * (ℓ + 1)) := by
      rw [Nat.mul_assoc 6 C_b (ℓ + 1)]
      omega
    calc C_d * (ℓ + 1) * (6 * C_b * (ℓ + 1) + 3)
        ≤ (C_d + 1) * (ℓ + 1) * (9 * (K0 * (ℓ + 1))) :=
          Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.le_succ _)) h6
      _ = 9 * ((C_d + 1) * K0 * (ℓ + 1) ^ 2) := by ring
  have h3 : 2000 * K0 * (ℓ + 1) ≤ 2000 * ((C_d + 1) * K0 * (ℓ + 1) ^ 2) := by
    calc 2000 * K0 * (ℓ + 1) ≤ 2000 * K0 * (ℓ + 1) ^ 2 := Nat.mul_le_mul_left _ h1
      _ = 1 * (2000 * K0 * (ℓ + 1) ^ 2) := (one_mul _).symm
      _ ≤ (C_d + 1) * (2000 * K0 * (ℓ + 1) ^ 2) := Nat.mul_le_mul_right _ (Nat.succ_pos C_d)
      _ = 2000 * ((C_d + 1) * K0 * (ℓ + 1) ^ 2) := by ring
  have hK0_pos : 0 < K0 := by
    dsimp only [K0, nisanParamScale]
    omega
  have h4 : 1 ≤ (C_d + 1) * K0 * (ℓ + 1) ^ 2 :=
    Nat.mul_pos (Nat.mul_pos (Nat.succ_pos C_d) hK0_pos) (Nat.pow_pos (Nat.succ_pos ℓ))
  have hsc_len' : (encNisanScalars s.sc).length ≤ 2000 * K0 * (ℓ + 1) := hsc_len
  change 2 * (encList encNat s.hs).length + 1 + (encNisanScalars s.sc).length ≤
    20000 * (C_d + 1) * K0 * (ℓ + 1) ^ 2
  rw [Nat.mul_assoc 20000 (C_d + 1) K0, Nat.mul_assoc 20000 ((C_d + 1) * K0)]
  omega

end StateLengths

/-! ### 4. `nisanQM` component `ComputableInOWithOutput` certificates -/

/-- Intermediate encoding-length bounds for `(nisanQM M).next` on `p : NisanState × Option Bool`. -/
private structure NisanStateReadLengths (p : NisanState × Option Bool) : Prop where
  stateRead_le :
    (QueryMachine.encStateRead encNisanState p).length ≤ 2 * (encNisanState p.1).length + 3
  hs_le : (encList encNat p.1.hs).length ≤ (encNisanState p.1).length
  scalars_le : (encNisanScalars p.1.sc).length ≤ (encNisanState p.1).length
  coinPair_le :
    (encProd (encList encNat) encCoinArgs (p.1.hs, p.1.coinArgs)).length ≤
      15 * (encNisanState p.1).length + 17
  scalarIn_le :
    (encScalarIn ⟨p.1.sc, p.2, coinBit p.1.hs p.1.coinArgs⟩).length ≤
      2 * (encNisanScalars p.1.sc).length + 7
  consPair_le :
    (encProd encNat (encList encNat) (p.1.sc.hCand, p.1.hs)).length ≤
      3 * (encNisanState p.1).length + 1

private theorem nisanStateRead_aux_lengths_le (p : NisanState × Option Bool) :
    NisanStateReadLengths p := by
  have hopt : (encOption encBool p.2).length ≤ 2 := by cases p.2 <;> simp
  have hp_len : (QueryMachine.encStateRead encNisanState p).length ≤
      2 * (encNisanState p.1).length + 3 := by
    enc_len [QueryMachine.encStateRead]
  have hhs_le := encNisanState_hs_length_le p.1
  have hsc_le := encNisanState_sc_length_le p.1
  have hca_le : (encCoinArgs p.1.coinArgs).length ≤ 12 * (encNisanScalars p.1.sc).length + 16 := by
    have h1 := encNisanParams_b_length_le p.1.sc.p |>.trans (encNisanScalars_p_length_le p.1.sc)
    have h2 := encNisanScalars_lvl_length_le p.1.sc
    have h3 := encNisanScalars_hCand_length_le p.1.sc
    have h4 := encNisanScalars_phase_length_le p.1.sc
    have h5 := encNisanScalars_x_length_le p.1.sc
    have h6 := encNisanScalars_r_length_le p.1.sc
    enc_len [NisanState.coinArgs, encCoinArgs_apply, encCoinArgsFields]
  have hcp_le : (encProd (encList encNat) encCoinArgs (p.1.hs, p.1.coinArgs)).length ≤
      15 * (encNisanState p.1).length + 17 := by
    enc_len
  have hscal_len : (encScalarIn ⟨p.1.sc, p.2, coinBit p.1.hs p.1.coinArgs⟩).length ≤
      2 * (encNisanScalars p.1.sc).length + 7 := by
    enc_len [encScalarIn_apply, encScalarInFields]
  have hcons_le : (encProd encNat (encList encNat) (p.1.sc.hCand, p.1.hs)).length ≤
      3 * (encNisanState p.1).length + 1 := by
    have hh := (encNisanScalars_hCand_length_le p.1.sc).trans hsc_le
    enc_len
  exact ⟨hp_len, hhs_le, hsc_le, hcp_le, hscal_len, hcons_le⟩

private theorem nisanQM_next_exp_bounds (p : NisanState × Option Bool) {Kc Ks K : ℕ}
    (hKc : Kc ≤ K) (hKs : 2 * Ks ≤ K) :
    (((encScalarIn ⟨p.1.sc, p.2, coinBit p.1.hs p.1.coinArgs⟩).length + 2) *
        2 ^ (Ks * (encScalarIn ⟨p.1.sc, p.2, coinBit p.1.hs p.1.coinArgs⟩).length) ≤
      2 * (((encNisanScalars p.1.sc).length + 8) *
        2 ^ (K * ((encNisanScalars p.1.sc).length + 6)))) ∧
    ((p.1.hs.length + 1) *
        ((encProd (encList encNat) encCoinArgs (p.1.hs, p.1.coinArgs)).length +
          (p.1.coinBound + 2) * 2 ^ (Kc * p.1.coinBound)) ≤
      15 * ((p.1.hs.length + 1) *
        ((encNisanState p.1).length + (p.1.coinBound + 2) * 2 ^ (K * p.1.coinBound)))) := by
  have haux := nisanStateRead_aux_lengths_le p
  have hcp_le := haux.coinPair_le
  have hscal_in_len := haux.scalarIn_le
  set Mcoin := p.1.coinBound
  set scalIn := encScalarIn ⟨p.1.sc, p.2, coinBit p.1.hs p.1.coinArgs⟩
  constructor
  · have h2 : Ks * scalIn.length ≤ K * ((encNisanScalars p.1.sc).length + 6) := by
      calc _ ≤ Ks * (2 * ((encNisanScalars p.1.sc).length + 6)) :=
            Nat.mul_le_mul_left Ks (by omega)
        _ = (2 * Ks) * ((encNisanScalars p.1.sc).length + 6) := by ring
        _ ≤ K * ((encNisanScalars p.1.sc).length + 6) := Nat.mul_le_mul_right _ hKs
    calc _ ≤ (2 * ((encNisanScalars p.1.sc).length + 8)) *
          2 ^ (K * ((encNisanScalars p.1.sc).length + 6)) :=
          Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right two_pos h2)
      _ = _ := by ring
  · have hpow : (Mcoin + 2) * 2 ^ (Kc * Mcoin) ≤ (Mcoin + 2) * 2 ^ (K * Mcoin) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_right _ hKc))
    have h6 : 6 ≤ Mcoin + 2 := by
      dsimp only [Mcoin, NisanState.coinBound, coinArgsBound]
      omega
    have h17 : 17 ≤ 3 * ((Mcoin + 2) * 2 ^ (K * Mcoin)) := by
      have : 6 ≤ (Mcoin + 2) * 2 ^ (K * Mcoin) :=
        h6.trans (Nat.le_mul_of_pos_right _ Nat.one_le_two_pow)
      omega
    calc _ ≤ (p.1.hs.length + 1) *
          (15 * (encNisanState p.1).length + 4 * ((Mcoin + 2) * 2 ^ (K * Mcoin))) :=
          Nat.mul_le_mul_left _ (by omega)
      _ ≤ (p.1.hs.length + 1) *
          (15 * ((encNisanState p.1).length + (Mcoin + 2) * 2 ^ (K * Mcoin))) :=
          Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring

section ComponentCertificates

variable {k : ℕ} {State : Type} [Fintype State] (M : MultiTapePTM k Bool State)

private theorem nisanQM_finish_inO :
    ComputableInOWithOutput (nisanQM M).finish encNisanState encBits
      (fun s => ((encNisanState s).length + 1) ^ 2) (fun s => (encNisanState s).length) := by
  have hsc := encNisanState_sc_inO
  have h2b := encNisanParams_twoPowB_inO.comp_linear (encNisanScalars_p_inO.comp_linear hsc)
  have hacc := encNisanScalars_accCnt_inO.comp_linear hsc
  have hadd := ComputableInOWithOutput.natAdd.comp (hacc.prod hacc)
  have hlt :=
    (ComputableInOWithOutput.of_linear ComputableInDegree.natLt).comp_linear (h2b.prod hadd)
  refine (hlt.of_enc_eq fun _ => rfl).mono 24 (fun s => ?_) (fun s => ?_)
  · have ha : (encNat s.sc.accCnt).length ≤ (encNisanState s).length :=
      (encNisanScalars_accCnt_length_le s.sc).trans (encNisanState_sc_length_le s)
    have hpair : (encProd encNat encNat (s.sc.accCnt, s.sc.accCnt)).length ≤
        3 * (encNisanState s).length + 1 := by enc_len
    have hsq : ((encProd encNat encNat (s.sc.accCnt, s.sc.accCnt)).length + 1) ^ 2 ≤
        16 * ((encNisanState s).length + 1) ^ 2 := by
      calc _ ≤ (4 * ((encNisanState s).length + 1)) ^ 2 := Nat.pow_le_pow_left (by omega) 2
        _ = 16 * ((encNisanState s).length + 1) ^ 2 := by ring
    have hlin : (encNisanState s).length + 1 ≤ ((encNisanState s).length + 1) ^ 2 :=
      Nat.le_self_pow two_ne_zero _
    dsimp only [Function.comp_apply]
    omega
  · have ha : (encNat s.sc.accCnt).length ≤ (encNisanState s).length :=
      (encNisanScalars_accCnt_length_le s.sc).trans (encNisanState_sc_length_le s)
    enc_len [Function.comp_apply]

private theorem nisanQM_next_inO :
    ∃ K : ℕ,
      ComputableInOWithOutput (nisanQM M).next
        (QueryMachine.encStateRead encNisanState) encNisanState
        (fun p =>
          (p.1.hs.length + 1) *
            ((encNisanState p.1).length + (p.1.coinBound + 2) * 2 ^ (K * p.1.coinBound)) +
          ((encNisanScalars p.1.sc).length + 8) *
            2 ^ (K * ((encNisanScalars p.1.sc).length + 6)))
        (fun p => (encNisanState p.1).length + p.1.sc.p.b) := by
  -- Assemble `(nisanQM M).next` from `coinBit`, `scalarNext M`, and conditional `List.cons`.
  obtain ⟨Kc, hcoinO⟩ := coinBit_exists_inO
  obtain ⟨Ks, hscalO⟩ := computableInSpace_exists_inO_two_pow (scalarNext_inSpace M)
  let K := max Kc (2 * Ks + 1)
  let encP := QueryMachine.encStateRead encNisanState
  have hsP : ComputableInOWithOutput (fun p : NisanState × Option Bool => p.1) encP encNisanState
      (fun p => (encP p).length) (fun p => (encP p).length) :=
    ComputableInOWithOutput.fst encNisanState (encOption encBool)
  have hsymP :
    ComputableInOWithOutput (fun p : NisanState × Option Bool => p.2) encP (encOption encBool)
      (fun p => (encP p).length) (fun p => (encP p).length) :=
    ComputableInOWithOutput.snd encNisanState (encOption encBool)
  have hhsP := encNisanState_hs_inO.comp_linear hsP
  have hscP := encNisanState_sc_inO.comp_linear hsP
  have hpP := encNisanScalars_p_inO.comp_linear hscP
  have hcoinArgsP : ComputableInOWithOutput (fun p : NisanState × Option Bool => p.1.coinArgs)
      encP encCoinArgs (fun p => (encP p).length) (fun p => (encP p).length) :=
    (encCoinArgs_mk_inO (encNisanParams_b_inO.comp_linear hpP)
      (encNisanScalars_lvl_inO.comp_linear hscP) (encNisanScalars_hCand_inO.comp_linear hscP)
      (encNisanScalars_phase_inO.comp_linear hscP) (encNisanScalars_x_inO.comp_linear hscP)
      (encNisanScalars_r_inO.comp_linear hscP)).mono 10 (fun _ => by omega) (fun _ => by omega)
  have hresP := hscalO.comp (encScalarIn_mk_inO hscP hsymP (hcoinO.comp (hhsP.prod hcoinArgsP)))
  have hconsO : ComputableInOWithOutput (fun q : ℕ × List ℕ => q.1 :: q.2)
      (encProd encNat (encList encNat)) (encList encNat)
      (fun q => (encProd encNat (encList encNat) q).length)
      (fun q => (encProd encNat (encList encNat) q).length) :=
        ComputableInOWithOutput.of_eq fun _ => rfl
  have hnextRaw := encNisanState_mk_inO
    (hresP.snd'.ite (hconsO.comp_linear ((encNisanScalars_hCand_inO.comp_linear hscP).prod hhsP))
      hhsP) hresP.fst'
  -- Bound the combined time and workspace envelopes using `nisanQM_next_exp_bounds`.
  refine ⟨K, hnextRaw.mono 120 (fun p => ?_) (fun p => ?_)⟩
  · dsimp only [Function.comp_apply, encP]
    have haux := nisanStateRead_aux_lengths_le p
    have hp_len := haux.stateRead_le
    have hsc_le := haux.scalars_le
    have hcp_le := haux.coinPair_le
    have hscal_in_len := haux.scalarIn_le
    have hcons_le := haux.consPair_le
    obtain ⟨hscal_t, hcoin_t⟩ := nisanQM_next_exp_bounds p (Kc := Kc) (Ks := Ks) (K := K)
      (le_max_left Kc _) ((Nat.le_succ (2 * Ks)).trans (le_max_right Kc _))
    have hst_le_rhs : (encNisanState p.1).length ≤ (p.1.hs.length + 1) *
        ((encNisanState p.1).length + (p.1.coinBound + 2) * 2 ^ (K * p.1.coinBound)) :=
      (Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    dsimp only [NisanState.coinBound] at hcoin_t hst_le_rhs ⊢
    split_ifs <;> omega
  · dsimp only [Function.comp_apply, encP]
    have haux := nisanStateRead_aux_lengths_le p
    have hp_len := haux.stateRead_le
    have hsc_le := haux.scalars_le
    have hcp_le := haux.coinPair_le
    have hscal_in_len := haux.scalarIn_le
    have hcons_le := haux.consPair_le
    have hcb : p.1.coinArgs.b = p.1.sc.p.b := rfl
    split_ifs <;> omega

/-- Bundled simultaneous `ComputableInOWithOutput` certificates for `query`, `next`, `halted`, and
`finish`
of `nisanQM M`. -/
theorem nisanQM_components_inO : ∃ K : ℕ, NisanQMComponentsInO M K := by
  have hq_sp :
    ComputableInSpaceWithOutput (fun sc : NisanScalars => queryIndex (k := k) sc.p.B sc.cur)
      encNisanScalars encNat (fun sc => (encNisanScalars sc).length) := by
    space
  obtain ⟨Kq, hqO_sc⟩ := computableInSpace_exists_inO_two_pow hq_sp
  have hqO : ComputableInOWithOutput (nisanQM M).query encNisanState encNat
      (fun s => (encNisanState s).length +
        ((encNisanScalars s.sc).length + 2) * 2 ^ (Kq * (encNisanScalars s.sc).length))
      (fun s => (encNisanState s).length) :=
    (hqO_sc.comp encNisanState_sc_inO).mono 2 (fun _ => by omega) fun s => by
      have := encNisanState_sc_length_le s
      omega
  obtain ⟨Kn, hnextO⟩ := nisanQM_next_inO M
  have hhaltO : ComputableInOWithOutput (nisanQM M).halted encNisanState encBool
      (fun s => (encNisanState s).length) (fun s => (encNisanState s).length) :=
    ((ComputableInOWithOutput.of_linear ComputableInDegree.natLe).comp_linear
      ((ComputableInOWithOutput.const 4).prod
        (encNisanScalars_phase_inO.comp_linear encNisanState_sc_inO))).mono 4
      (fun _ => by omega) (fun _ => by omega)
  refine ⟨max Kq Kn,
    hqO.mono_le (fun s => Nat.add_le_add_left (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_right _ (le_max_left ..)))) _)
      (fun _ => le_rfl),
    hnextO.mono_le (fun p => Nat.add_le_add
      (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_right _ (le_max_right ..)))) _))
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right two_pos
        (Nat.mul_le_mul_right _ (le_max_right ..)))))
      (fun _ => le_rfl),
    hhaltO, nisanQM_finish_inO M⟩

end ComponentCertificates

end MachineCertificates

end Cslib.Complexity.NisanSC
