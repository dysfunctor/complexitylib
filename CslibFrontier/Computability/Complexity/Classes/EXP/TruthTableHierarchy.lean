/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.EXP
public import CslibFrontier.Computability.Complexity.Classes.Sparse
public import CslibFrontier.Computability.Complexity.Reduction.Turing
import CslibFrontier.Computability.Complexity.Classes.Ladner.Basic
import CslibFrontier.Computability.Complexity.Classes.Ladner.PolyTime
import CslibFrontier.Computability.Complexity.Problems.BoundedHalting
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.PolyTime
import CslibFrontier.Foundations.Data.BitString.Enumeration
import CslibFrontier.Foundations.Data.BitString.List.LowBits
import CslibFrontier.Foundations.Data.List.LookupBEq
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.NatLog
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.Flatten

/-!
# Bounded truth-table non-sparseness and the completeness hierarchy on `E` and `EXP`

This module formalizes three foundational structural theorems on polynomial-time truth-table
reducibilities for deterministic exponential time (`E` and `EXP`):

1. **Collapse of `1`-truth-table hardness to many-one hardness**
   [Homer, Kurtz and Royer][HomerKurtzRoyer1993]: every problem that is `≤ᵖ_{1-tt}`-hard for `E`
   (or `EXP`) is already `≤ᵖₘ`-hard for `E` (and `EXP`). Consequently, `≤ᵖₘ`-completeness and
   `≤ᵖ_{1-tt}`-completeness coincide on `E` and `EXP`.
2. **Unconditional bounded truth-table non-sparseness** [Watanabe][Watanabe1987],
   [Buhrman and Homer][BuhrmanHomer1992]: there exists a single language `D ∈ E` that does not
   `≤ᵖ_{btt}`-reduce to *any* sparse problem (even an undecidable one). In particular, no sparse
   problem is `≤ᵖ_{btt}`-hard for `E` or `EXP`.
3. **Watanabe's strict completeness hierarchy on `E` and `EXP`** [Watanabe][Watanabe1987]:
   * For every `k : ℕ`, there is a language in `E` that is `≤ᵖ_{(k+1)-tt}`-complete for `E` and
     `EXP`, yet not `≤ᵖ_{k-tt}`-hard for `E` or `EXP` (giving
     `≤ᵖₘ = ≤ᵖ_{1-tt} ⊊ ≤ᵖ_{2-tt} ⊊ ≤ᵖ_{3-tt} ⊊ …`).
   * There is a language in `E` that is `≤ᵖ_{tt}`-complete for `E` and `EXP`, yet not
     `≤ᵖ_{btt}`-hard for `E` or `EXP`.
   * There is a language in `E` that is `≤ᵖ_T`-complete for `E` and `EXP`, yet not
     `≤ᵖ_{tt}`-hard for `E` or `EXP`.

## Main definitions

* `Cslib.Complexity.PolyTimeKTruthTableHard`, `Cslib.Complexity.PolyTimeKTruthTableComplete`:
  hardness and completeness under polynomial-time `k`-truth-table reductions.
* `Cslib.Complexity.PolyTimeBTTHard`:
  hardness under polynomial-time bounded truth-table reductions.
* `Cslib.Complexity.PolyTimeTruthTableHard`, `Cslib.Complexity.PolyTimeTruthTableComplete`:
  hardness and completeness under polynomial-time truth-table reductions.

## Main results

* `Cslib.Complexity.PolyTimeKTruthTableHard.polyTimeHard_of_E`,
  `Cslib.Complexity.PolyTimeKTruthTableHard.polyTimeHard_of_EXP`:
  Homer–Kurtz–Royer (1993) collapse of `1`-truth-table hardness to many-one hardness.
* `Cslib.Complexity.exists_mem_E_forall_sparse_not_polyTimeBTTReducible`,
  `Cslib.Complexity.PolyTimeBTTHard.not_mem_SPARSE_of_E`,
  `Cslib.Complexity.PolyTimeBTTHard.not_mem_SPARSE_of_EXP`:
  unconditional `≤ᵖ_{btt}` non-sparseness of `E` and `EXP`.
* `Cslib.Complexity.exists_mem_E_kTruthTableComplete_not_prev`,
  `Cslib.Complexity.exists_mem_E_truthTableComplete_not_bttHard`,
  `Cslib.Complexity.exists_mem_E_turingComplete_not_truthTableHard`:
  Watanabe (1987) strict completeness hierarchy on `E` and `EXP`.

## References

* [H. Buhrman, S. Homer, *Superpolynomial Circuits, Almost Sparse Oracles and the Exponential
  Hierarchy*][BuhrmanHomer1992]
* [S. Homer, S. A. Kurtz, J. S. Royer, *On 1-truth-table-hard languages*][HomerKurtzRoyer1993]
* [O. Watanabe, *A comparison of polynomial time completeness notions*][Watanabe1987]
-/

open Turing Turing.MultiTapeTM Turing.MultiTapeTM.Universal
open Cslib.BitString

public section

namespace Cslib.Complexity

/-! ### Truth-table hardness and completeness definitions -/

/-- `B` is hard for `C` under polynomial-time `k`-truth-table reductions. -/
@[expose] def PolyTimeKTruthTableHard (k : ℕ)
    (C : ∀ {α : Type}, (α ↪ List Bool) → Set (Set α))
    {β : Type} (encB : β ↪ List Bool) (B : Set β) : Prop :=
  HardUnder (fun enc => PolyTimeKTruthTableReducible k enc encB) @C B

/-- `B` is complete for `C` under polynomial-time `k`-truth-table reductions. -/
@[expose] def PolyTimeKTruthTableComplete (k : ℕ)
    (C : ∀ {α : Type}, (α ↪ List Bool) → Set (Set α))
    {β : Type} (encB : β ↪ List Bool) (B : Set β) : Prop :=
  CompleteUnder (fun enc => PolyTimeKTruthTableReducible k enc encB) @C encB B

/-- `B` is hard for `C` under polynomial-time bounded truth-table reductions. -/
@[expose] def PolyTimeBTTHard
    (C : ∀ {α : Type}, (α ↪ List Bool) → Set (Set α))
    {β : Type} (encB : β ↪ List Bool) (B : Set β) : Prop :=
  HardUnder (fun enc => PolyTimeBTTReducible enc encB) @C B

/-- `B` is hard for `C` under polynomial-time truth-table reductions. -/
@[expose] def PolyTimeTruthTableHard
    (C : ∀ {α : Type}, (α ↪ List Bool) → Set (Set α))
    {β : Type} (encB : β ↪ List Bool) (B : Set β) : Prop :=
  HardUnder (fun enc => PolyTimeTruthTableReducible enc encB) @C B

/-- `B` is complete for `C` under polynomial-time truth-table reductions. -/
@[expose] def PolyTimeTruthTableComplete
    (C : ∀ {α : Type}, (α ↪ List Bool) → Set (Set α))
    {β : Type} (encB : β ↪ List Bool) (B : Set β) : Prop :=
  CompleteUnder (fun enc => PolyTimeTruthTableReducible enc encB) @C encB B

/-! ### Shared universal-simulation helpers -/

/-- Extract a machine description and a monotone polynomial time bound `c * (n + 1) ^ e` from a
`ComputableInPolyTime` proof. -/
private theorem exists_desc_of_computableInPolyTime {α β : Type}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {f : α → β}
    (hf : ComputableInPolyTime f encA encB) :
    ∃ (d : Desc) (c e : ℕ),
      ∀ (a : α) (T : ℕ), c * ((encA a).length + 1) ^ e ≤ T →
        universal (d, (encA a).map eBit, T) = ((encB (f a)).map eBit, true) := by
  obtain ⟨t, _, ht, _, _, State, _, tm, htm⟩ := hf
  obtain ⟨c, e, hce⟩ := polynomiallyBounded_iff_le.mp ht
  have := Fintype.ofFinite State
  let eS : State ↪ ℕ := (Fintype.equivFin State).toEmbedding.trans Fin.valEmbedding
  refine ⟨desc eS eBit tm, c, e, fun a T hT => ?_⟩
  have htT : t (encA a).length ≤ T := (hce (encA a).length).trans hT
  have hspec := (htm a).runFrom_of_le le_rfl
  have hout : (tm.runFrom (tm.initCfg (encA a)) (t (encA a).length)).output = encB (f a) :=
    hspec.2
  have hhalt : (tm.runFrom (tm.initCfg (encA a)) (t (encA a).length)).Halted := hspec.1
  rw [universal_desc, MultiTapeTM.runFrom_eq_of_halt tm _ htT hhalt, hout]
  simp only [Cfg.Halted] at hhalt
  rw [hhalt]
  rfl

/-- Decoding a list of `eBit`-encoded bits via `(· != 0)` recovers the original bit string. -/
private theorem map_ne_zero_map_eBit (w : List Bool) :
    (w.map eBit).map (· != 0) = w := by
  induction w with
  | nil => rfl
  | cons b ws ih =>
    rw [List.map_cons, List.map_cons, ih]
    cases b <;> rfl

/-- Checking `out = [eBit true]` on `[eBit b]` recovers `b`. -/
private theorem decide_eBit_eq_true (b : Bool) :
    decide ([eBit b] = [eBit true]) = b := by
  cases b <;> decide

/-! ### Section 1: Homer–Kurtz–Royer (1993) collapse at 1 query -/

/-- Decider for the Homer–Kurtz–Royer diagonal-translation language on `(w, N)`.
A canonical word has the form
`frame (eDesc d_r) ++ frame (eDesc d_d) ++ frame pad ++ b`.
If `d_r` halts with `0` queries or `d_d` produces a constant combiner on `w`, the decider flips
that constant output (making a `1`-tt reduction impossible); otherwise it returns
`b ∈ BoundedHalting` for the identity combiner and `b ∉ BoundedHalting` for the negation combiner,
so that in both non-constant cases the single query maps `BoundedHalting` many-one into the
target. -/
private noncomputable def hkrTest (p : List Bool × ℕ) : Bool :=
  let w := p.1
  let N := p.2
  let d_r := decodeDesc (undelimit w)
  let r1 := dropDelimited w
  let d_d := decodeDesc (undelimit r1)
  let b := dropDelimited (dropDelimited r1)
  let inB := decide (BoundedComputation.cappedRun (b, N) = ([eBit true], true))
  let out_r := universal (d_r, w.map eBit, N)
  let out_0 := universal (d_d, (encProd encBits encBits (w, [])).map eBit, N)
  let out_f := universal (d_d, (encProd encBits encBits (w, [false])).map eBit, N)
  let out_t := universal (d_d, (encProd encBits encBits (w, [true])).map eBit, N)
  if out_r.2 && decide (out_r.1.length = 0) && out_0.2 then
    !decide (out_0.1 = [eBit true])
  else if out_r.2 && decide (out_r.1.length = 1) && out_f.2 && out_t.2 then
    let c0 := decide (out_f.1 = [eBit true])
    let c1 := decide (out_t.1 = [eBit true])
    if c0 == c1 then !c0
    else if c0 then !inB
    else inB
  else false

private theorem computableInPolyTime_hkrTest :
    ComputableInPolyTime hkrTest (encProd encBits encUnary) encBool := by
  polytime [hkrTest]

/-- The Homer–Kurtz–Royer language `L_hkr ∈ E encBits`. -/
private noncomputable def hkrLang : Set (List Bool) :=
  {w | hkrTest (w, 2 ^ w.length) = true}

private theorem hkrLang_mem_E : hkrLang ∈ E encBits :=
  setOf_mem_E_of_computableInPolyTime_pad computableInPolyTime_hkrTest

/-- Pointwise decoding for `hkrLang`: once `d_r`, `d_d`, and `cappedRun` finish within `2 ^ |w|`,
the `1`-truth-table equivalence on `w` forces `b ∈ BoundedHalting ↔ q (w, 0) ∈ A`. -/
private theorem hkr_oneTT_eval_iff {β : Type} {A : Set β}
    {r : List Bool → ℕ} {q : List Bool × ℕ → β} {d : List Bool × List Bool → Bool}
    {d_r d_d : Desc} {w b : List Bool}
    (hr1 : r w ≤ 1)
    (hdec_r : decodeDesc (undelimit w) = d_r)
    (hdec_d : decodeDesc (undelimit (dropDelimited w)) = d_d)
    (hdec_b : dropDelimited (dropDelimited (dropDelimited w)) = b)
    (hr_sim : universal (d_r, w.map eBit, 2 ^ w.length) = ((encUnary (r w)).map eBit, true))
    (hd_sim : ∀ u : List Bool, u.length ≤ 1 →
      universal (d_d, (encProd encBits encBits (w, u)).map eBit, 2 ^ w.length) =
        ([eBit (d (w, u))], true))
    (hcap : BoundedComputation.cappedRun (b, 2 ^ w.length) = BoundedComputation.run b)
    (hmem : hkrTest (w, 2 ^ w.length) = true ↔
      d (w, truthTableAnswers (q ⁻¹' A) r w) = true) :
    b ∈ BoundedHalting ↔ q (w, 0) ∈ A := by
  have hr_cases : r w = 0 ∨ r w = 1 := by omega
  rcases hr_cases with hr0 | hr1_eq
  · have hans : truthTableAnswers (q ⁻¹' A) r w = [] := by
      rw [List.eq_nil_iff_length_eq_zero, length_truthTableAnswers, hr0]
    have hd_sim0 := hd_sim [] (by simp)
    rw [hans] at hmem
    have htest : hkrTest (w, 2 ^ w.length) = !d (w, []) := by
      simp only [hkrTest, hdec_r, hdec_d, hr_sim, hd_sim0, List.length_map, encUnary_apply,
        List.length_replicate, hr0, decide_true, Bool.and_true, ↓reduceIte, decide_eBit_eq_true]
    rw [htest] at hmem
    cases hd0 : d (w, []) <;> simp [hd0] at hmem
  · classical
    have hd_simf := hd_sim [false] (by simp)
    have hd_simt := hd_sim [true] (by simp)
    have hans : truthTableAnswers (q ⁻¹' A) r w = [decide (q (w, 0) ∈ A)] := by
      rw [truthTableAnswers_eq_map_range, hr1_eq]; rfl
    rw [hans] at hmem
    have htest : hkrTest (w, 2 ^ w.length) =
        let c0 := d (w, [false])
        let c1 := d (w, [true])
        if c0 == c1 then !c0
        else if c0 then !decide (BoundedComputation.run b = ([eBit true], true))
        else decide (BoundedComputation.run b = ([eBit true], true)) := by
      simp only [hkrTest, hdec_r, hdec_d, hdec_b, hcap, hr_sim, hd_simf, hd_simt, List.length_map,
        encUnary_apply, List.length_replicate, hr1_eq, Nat.one_ne_zero, decide_false, decide_true,
        Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.and_true,
        decide_eBit_eq_true]
    rw [htest] at hmem
    dsimp only at hmem
    rw [BoundedHalting.mem_iff]
    cases hc0 : d (w, [false]) <;> cases hc1 : d (w, [true]) <;>
      cases hqA : decide (q (w, 0) ∈ A) <;>
      simp_all [decide_eq_true_eq, decide_eq_false_iff_not]

/-- **Core Homer–Kurtz–Royer (1993) reduction:** if `hkrLang` reduces to `A` via a `1`-truth-table
reduction, then `BoundedHalting` many-one reduces to `A`. -/
private theorem polyTimeReducible_boundedHalting_of_oneTT {β : Type} {encB : β ↪ List Bool}
    {A : Set β} (hred : PolyTimeKTruthTableReducible 1 encBits encB hkrLang A) :
    PolyTimeReducible encBits encB BoundedHalting A := by
  obtain ⟨r, q, d, ⟨hr, hq, hd, hr1⟩, hiff⟩ := hred
  obtain ⟨d_r, cr, er, hrun_r⟩ := exists_desc_of_computableInPolyTime hr
  obtain ⟨d_d, cd, ed, hrun_d⟩ := exists_desc_of_computableInPolyTime hd
  have hpoly : PolynomiallyBounded (fun n =>
      max (cr * (n + 1) ^ er) (cd * (2 * n + 2 + 1) ^ ed)) := by fun_prop
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp hpoly.eventually_lt_two_pow
  let pref : List Bool :=
    delimit (eDesc d_r) ++ (delimit (eDesc d_d) ++ delimit (List.replicate M false))
  let wrap : List Bool → List Bool := fun b => pref ++ b
  have hwrap_len (b : List Bool) : M ≤ (wrap b).length ∧ b.length ≤ (wrap b).length := by
    enc_len [wrap, pref]
  have hwrap_poly : ComputableInPolyTime wrap encBits encBits :=
    ComputableInPolyTime.bitsAppend (.const pref) .id'
  refine ⟨fun b => q (wrap b, 0), hq.comp (hwrap_poly.prod (.const 0)), fun b => ?_⟩
  set w := wrap b
  have hTM : max (cr * (w.length + 1) ^ er) (cd * (2 * w.length + 2 + 1) ^ ed) ≤ 2 ^ w.length :=
    (hM w.length (hwrap_len b).1).le
  refine hkr_oneTT_eval_iff (d_r := d_r) (d_d := d_d) (hr1 w)
    (by simp only [wrap, pref, List.append_assoc, decodeDesc_undelimit_delimit_append])
    (by simp only [wrap, pref, List.append_assoc, dropDelimited_delimit_append,
          decodeDesc_undelimit_delimit_append])
    (by simp only [wrap, pref, List.append_assoc, dropDelimited_delimit_append])
    (hrun_r w (2 ^ w.length) (le_trans (le_max_left _ _) hTM))
    (fun u hu => by
      have hlen : (encProd encBits encBits (w, u)).length ≤ 2 * w.length + 2 := by enc_len
      exact hrun_d (w, u) (2 ^ w.length)
        ((Nat.mul_le_mul_left cd (Nat.pow_le_pow_left (by omega) ed)).trans
          ((le_max_right _ _).trans hTM)))
    (BoundedComputation.cappedRun_eq_run b (2 ^ w.length)
      ((BoundedComputation.binaryValue_clockOf_lt b).le.trans
        (Nat.pow_le_pow_right (by norm_num) (hwrap_len b).2)))
    (hiff w)

/-- **Homer–Kurtz–Royer (1993) for `E`** [Homer, Kurtz and Royer][HomerKurtzRoyer1993]: every
problem that is `≤ᵖ_{1-tt}`-hard for `E` is `≤ᵖₘ`-hard for `E`. -/
theorem PolyTimeKTruthTableHard.polyTimeHard_of_E {β : Type} {encB : β ↪ List Bool} {A : Set β}
    (hA : PolyTimeKTruthTableHard 1 @E encB A) : PolyTimeHard @E encB A :=
  BoundedHalting.polyTimeHard_E.trans
    (polyTimeReducible_boundedHalting_of_oneTT (hA encBits hkrLang hkrLang_mem_E))

/-- **Homer–Kurtz–Royer (1993) for `EXP`** [Homer, Kurtz and Royer][HomerKurtzRoyer1993]: every
problem that is `≤ᵖ_{1-tt}`-hard for `EXP` is `≤ᵖₘ`-hard for `EXP`. -/
theorem PolyTimeKTruthTableHard.polyTimeHard_of_EXP {β : Type} {encB : β ↪ List Bool} {A : Set β}
    (hA : PolyTimeKTruthTableHard 1 @EXP encB A) : PolyTimeHard @EXP encB A :=
  BoundedHalting.polyTimeHard_EXP.trans
    (polyTimeReducible_boundedHalting_of_oneTT (hA encBits hkrLang (E_subset_EXP hkrLang_mem_E)))

/-! ### Section 2: Buhrman–Homer (1992) / Watanabe (1987) `≤ᵖ_{btt}` non-sparseness -/

/-- One instance inside a bucket of the greedy-sunflower `≤ᵖ_{btt}` diagonalization: an index
`id` into the enumerated length-`L` block together with its list of `(query, fixedAnswer)` pairs. -/
private structure BTTEntry where
  id : ℕ
  pairs : List (List Bool × Option Bool)

private enc_structure encBTTEntry : BTTEntry where
  id : encUnary,
  pairs : (encList (encProd encBits (encOption encBool)))

/-- Parameters carried across the `k + 1` bucket-splitting rounds. -/
private structure BTTParam where
  decDesc : Desc
  budget : ℕ
  sparseBound : ℕ
  words : List (List Bool)

private enc_structure encBTTParam : BTTParam where
  decDesc : eDesc,
  budget : encUnary,
  sparseBound : encUnary,
  words : (encList encBits)

/-- State of the iterative bucket-splitting procedure: active buckets and committed `(id, bit)`
diagonal assignments. -/
private structure BTTState where
  buckets : List (List BTTEntry)
  assigned : List (ℕ × Bool)

private enc_structure encBTTState : BTTState where
  buckets : (encList (encList encBTTEntry)),
  assigned : (encList (encProd encUnary encBool))

/-- The unfixed queries remaining in a `BTTEntry`. -/
private def freeQueries (e : BTTEntry) : List (List Bool) :=
  (e.pairs.filter fun p => !p.2.isSome).map Prod.fst

@[fun_prop]
private theorem computableInPolyTime_freeQueries :
    ComputableInPolyTime freeQueries encBTTEntry (encList encBits) := by
  unfold freeQueries
  fun_prop

/-- Fix every currently unfixed occurrence of query `z` in `e` to Boolean value `b`. -/
private def restrictEntry (z : List Bool) (b : Bool) (e : BTTEntry) : BTTEntry :=
  { id := e.id
    pairs := e.pairs.map fun p => if p.1 == z && !p.2.isSome then (p.1, some b) else p }

@[fun_prop]
private theorem computableInPolyTime_restrictEntry :
    ComputableInPolyTime (fun p : (List Bool × Bool) × BTTEntry =>
      restrictEntry p.1.1 p.1.2 p.2)
      (encProd (encProd encBits encBool) encBTTEntry) encBTTEntry := by
  unfold restrictEntry
  fun_prop

/-- Evaluate the combiner `par.decDesc` on `e`'s word with every remaining unfixed query answered
`false`. -/
private noncomputable def evalZero (par : BTTParam) (e : BTTEntry) : Bool :=
  let w := par.words.getD e.id []
  let ans := e.pairs.map fun p => p.2.getD false
  let out := universal (par.decDesc, (encProd encBits encBits (w, ans)).map eBit, par.budget)
  decide (out.1 = [eBit true])

@[fun_prop]
private theorem computableInPolyTime_evalZero :
    ComputableInPolyTime (fun p : BTTParam × BTTEntry => evalZero p.1 p.2)
      (encProd encBTTParam encBTTEntry) encBool := by
  have hpair : ComputableInPolyTime
      (fun p : BTTParam × BTTEntry =>
        encProd encBits encBits
          (p.1.words.getD p.2.id [], p.2.pairs.map fun q => q.2.getD false))
      (encProd encBTTParam encBTTEntry) encBits := by
    have hans : ComputableInPolyTime
        (fun p : BTTParam × BTTEntry => p.2.pairs.map fun q => q.2.getD false)
        (encProd encBTTParam encBTTEntry) encBits :=
      ComputableInPolyTime.mapToBitsWithInput (by fun_prop) (by fun_prop)
    exact ComputableInPolyTime.bitsAppend (ComputableInPolyTime.delimit.comp (by fun_prop)) hans
  unfold evalZero
  fun_prop

/-- Single fold step of `greedyDisjoint`. -/
private def greedyDisjointStep (s : ℕ) (acc : List BTTEntry) (e : BTTEntry) : List BTTEntry :=
  if acc.length < s + 1 &&
     acc.all (fun e' => (freeQueries e).all fun z => decide (z ∉ freeQueries e')) then
    acc ++ [e]
  else acc

/-- Greedily extract up to `s + 1` entries from `B` with pairwise disjoint `freeQueries`. -/
private def greedyDisjoint (s : ℕ) (B : List BTTEntry) : List BTTEntry :=
  B.foldl (greedyDisjointStep s) []

@[fun_prop]
private theorem computableInPolyTime_greedyDisjoint :
    ComputableInPolyTime (fun p : ℕ × List BTTEntry => greedyDisjoint p.1 p.2)
      (encProd encUnary (encList encBTTEntry)) (encList encBTTEntry) := by
  have hstep : ComputableInPolyTime
      (fun p : (ℕ × List BTTEntry) × BTTEntry => greedyDisjointStep p.1.1 p.1.2 p.2)
      (encProd (encProd encUnary (encList encBTTEntry)) encBTTEntry) (encList encBTTEntry) := by
    have hall : ComputableInPolyTime
        (fun q : ((ℕ × List BTTEntry) × BTTEntry) × BTTEntry =>
          (freeQueries q.1.2).all fun z => decide (z ∉ freeQueries q.2))
        (encProd (encProd (encProd encUnary (encList encBTTEntry)) encBTTEntry) encBTTEntry)
        encBool :=
      ComputableInPolyTime.allWithInput (by fun_prop) (by fun_prop)
    have houter : ComputableInPolyTime
        (fun p : (ℕ × List BTTEntry) × BTTEntry =>
          p.1.2.all (fun e' => (freeQueries p.2).all fun z => decide (z ∉ freeQueries e')))
        (encProd (encProd encUnary (encList encBTTEntry)) encBTTEntry) encBool :=
      ComputableInPolyTime.allWithInput (by fun_prop) hall
    unfold greedyDisjointStep
    fun_prop
  exact (ComputableInPolyTime.foldlWith_spec
    (encIn := encProd encUnary (encList encBTTEntry))
    (encA := encBTTEntry) (encL := encList encBTTEntry) (encB := encList encBTTEntry)
    (encP := encUnary) (par := Prod.fst) (list := Prod.snd) (init := fun _ => [])
    (step := greedyDisjointStep)
    (by fun_prop) (by fun_prop) (.const []) hstep
    (fun _ consumed acc => List.Sublist acc consumed)
    (fun _ => List.nil_sublist _)
    (fun _ consumed acc e _ hsub => by
      dsimp only [greedyDisjointStep]
      split_ifs
      · exact hsub.append (List.Sublist.refl [e])
      · exact hsub.trans (List.sublist_append_left consumed [e]))
    (size := fun p => (encList encBTTEntry p.2).length)
    (ComputableInPolyTime.snd encUnary (encList encBTTEntry)).polyBounded_length
    (fun p consumed acc hpref hsub =>
      length_encList_sublist encBTTEntry (hsub.trans hpref.sublist))).1

/-- Pick a query `z ∈ H` maximizing the number of entries in `B` containing `z` in `freeQueries`. -/
private def pickBestQuery (B : List BTTEntry) (H : List (List Bool)) : List Bool :=
  H.foldl (fun best z =>
    if (B.filter fun e => decide (best ∈ freeQueries e)).length <
       (B.filter fun e => decide (z ∈ freeQueries e)).length then z else best)
    (H.headD [])

@[fun_prop]
private theorem computableInPolyTime_pickBestQuery :
    ComputableInPolyTime (fun p : List BTTEntry × List (List Bool) => pickBestQuery p.1 p.2)
      (encProd (encList encBTTEntry) (encList encBits)) encBits := by
  have hcnt : ComputableInPolyTime
      (fun q : List BTTEntry × List Bool =>
        (q.1.filter fun e => decide (q.2 ∈ freeQueries e)).length)
      (encProd (encList encBTTEntry) encBits) encUnary := by
    have hfilt : ComputableInPolyTime
        (fun q : List BTTEntry × List Bool => q.1.filter fun e => decide (q.2 ∈ freeQueries e))
        (encProd (encList encBTTEntry) encBits) (encList encBTTEntry) := by fun_prop
    fun_prop
  have hstep : ComputableInPolyTime
      (fun p : (List BTTEntry × List Bool) × List Bool =>
        if (p.1.1.filter fun e => decide (p.1.2 ∈ freeQueries e)).length <
           (p.1.1.filter fun e => decide (p.2 ∈ freeQueries e)).length then p.2 else p.1.2)
      (encProd (encProd (encList encBTTEntry) encBits) encBits) encBits := by
    have h1 := hcnt.comp (by fun_prop : ComputableInPolyTime
      (fun p : (List BTTEntry × List Bool) × List Bool => (p.1.1, p.1.2))
      (encProd (encProd (encList encBTTEntry) encBits) encBits)
      (encProd (encList encBTTEntry) encBits))
    have h2 := hcnt.comp (by fun_prop : ComputableInPolyTime
      (fun p : (List BTTEntry × List Bool) × List Bool => (p.1.1, p.2))
      (encProd (encProd (encList encBTTEntry) encBits) encBits)
      (encProd (encList encBTTEntry) encBits))
    fun_prop
  exact (ComputableInPolyTime.foldlWith_spec
    (encIn := encProd (encList encBTTEntry) (encList encBits))
    (encA := encBits) (encL := encList encBits) (encB := encBits)
    (encP := encList encBTTEntry)
    (par := Prod.fst) (list := Prod.snd) (init := fun p => p.2.headD [])
    (step := fun B best z =>
      if (B.filter fun e => decide (best ∈ freeQueries e)).length <
         (B.filter fun e => decide (z ∈ freeQueries e)).length then z else best)
    (by fun_prop) (by fun_prop) (by fun_prop) hstep
    (fun p _ best => best = [] ∨ best ∈ p.2)
    (fun p => by cases p.2 with | nil => exact .inl rfl | cons h t => exact .inr (by simp))
    (fun p consumed best z hpref hinv => by
      split_ifs
      · exact .inr (hpref.sublist.subset (by simp))
      · exact hinv)
    (size := fun p => (encList encBits p.2).length)
    (ComputableInPolyTime.snd (encList encBTTEntry) (encList encBits)).polyBounded_length
    (fun p _ best _ hinv => by
      rcases hinv with rfl | hmem
      · simp
      · exact SizedListEncoding.length_elem_le (encA := encBits) (encL := encList encBits)
          p.2 best hmem)).1

/-- Splitting branch of `stepBucket`: pick the hottest query `z` in `M.flatMap freeQueries`,
filter to entries containing `z`, and split into two restricted halves. -/
private def stepBucketSplit (s : ℕ) (B : List BTTEntry) : List (List BTTEntry) :=
  let H := (greedyDisjoint s B).flatMap freeQueries
  let z := pickBestQuery B H
  let Bstar := B.filter fun e => decide (z ∈ freeQueries e)
  let m := Bstar.length / 2
  let B0 := (Bstar.take m).map (restrictEntry z false)
  let B1 := (Bstar.drop m).map (restrictEntry z true)
  [B0, B1].filter fun b => !b.isEmpty

@[fun_prop]
private theorem computableInPolyTime_stepBucketSplit :
    ComputableInPolyTime (fun p : ℕ × List BTTEntry => stepBucketSplit p.1 p.2)
      (encProd encUnary (encList encBTTEntry)) (encList (encList encBTTEntry)) := by
  have hz : ComputableInPolyTime
      (fun p : ℕ × List BTTEntry =>
        pickBestQuery p.2 ((greedyDisjoint p.1 p.2).flatMap freeQueries))
      (encProd encUnary (encList encBTTEntry)) encBits := by polytime
  have hBstar : ComputableInPolyTime
      (fun p : ℕ × List BTTEntry =>
        p.2.filter fun e =>
          decide (pickBestQuery p.2 ((greedyDisjoint p.1 p.2).flatMap freeQueries) ∈
            freeQueries e))
      (encProd encUnary (encList encBTTEntry)) (encList encBTTEntry) := by
    refine ComputableInPolyTime.filterWithInput (by polytime) ?_
    have hz' := hz.comp (by polytime : ComputableInPolyTime Prod.fst
      (encProd (encProd encUnary (encList encBTTEntry)) encBTTEntry)
      (encProd encUnary (encList encBTTEntry)))
    polytime
  have hhalf (useDrop bit : Bool) : ComputableInPolyTime
      (fun p : ℕ × List BTTEntry =>
        let z := pickBestQuery p.2 ((greedyDisjoint p.1 p.2).flatMap freeQueries)
        let Bstar := p.2.filter fun e => decide (z ∈ freeQueries e)
        (if useDrop then Bstar.drop (Bstar.length / 2) else Bstar.take (Bstar.length / 2)).map
          (restrictEntry z bit))
      (encProd encUnary (encList encBTTEntry)) (encList encBTTEntry) := by
    have hm : ComputableInPolyTime
        (fun p : ℕ × List BTTEntry =>
          (p.2.filter fun e =>
            decide (pickBestQuery p.2 ((greedyDisjoint p.1 p.2).flatMap freeQueries) ∈
              freeQueries e)).length / 2)
        (encProd encUnary (encList encBTTEntry)) encUnary :=
      (ComputableInPolyTime.unary_div_const 2).comp
        ((ComputableInPolyTime.length encBTTEntry).comp hBstar)
    have hslice : ComputableInPolyTime
        (fun p : ℕ × List BTTEntry =>
          let Bstar := p.2.filter fun e =>
            decide (pickBestQuery p.2 ((greedyDisjoint p.1 p.2).flatMap freeQueries) ∈
              freeQueries e)
          if useDrop then Bstar.drop (Bstar.length / 2) else Bstar.take (Bstar.length / 2))
        (encProd encUnary (encList encBTTEntry)) (encList encBTTEntry) := by
      cases useDrop
      · simpa only [Bool.false_eq_true, ↓reduceIte] using
          ComputableInPolyTime.listTakeWithInput hBstar hm
      · simpa only [↓reduceIte] using
          ComputableInPolyTime.listDropWithInput hBstar hm
    refine ComputableInPolyTime.mapWithInput hslice ?_
    have hz' := hz.comp (by polytime : ComputableInPolyTime Prod.fst
      (encProd (encProd encUnary (encList encBTTEntry)) encBTTEntry)
      (encProd encUnary (encList encBTTEntry)))
    exact computableInPolyTime_restrictEntry.comp ((hz'.prod (.const bit)).prod (by polytime))
  have hB0 := hhalf false false
  have hB1 := hhalf true true
  unfold stepBucketSplit
  dsimp only
  have hpairB : ComputableInPolyTime
      (fun p : ℕ × List BTTEntry =>
        let z := pickBestQuery p.2 ((greedyDisjoint p.1 p.2).flatMap freeQueries)
        let Bstar := p.2.filter fun e => decide (z ∈ freeQueries e)
        [(Bstar.take (Bstar.length / 2)).map (restrictEntry z false),
         (Bstar.drop (Bstar.length / 2)).map (restrictEntry z true)])
      (encProd encUnary (encList encBTTEntry)) (encList (encList encBTTEntry)) := by polytime
  exact (ComputableInPolyTime.filter (by polytime)).comp hpairB

/-- One splitting/diagonalization step on a single bucket `B`. -/
private noncomputable def stepBucket (par : BTTParam) (B : List BTTEntry) :
    List (List BTTEntry) × List (ℕ × Bool) :=
  if B.isEmpty then ([], [])
  else
    match B.find? fun e => (freeQueries e).isEmpty with
    | some e => ([], [(e.id, !evalZero par e)])
    | none =>
      let M := greedyDisjoint par.sparseBound B
      if par.sparseBound + 1 ≤ M.length then
        ([], M.map fun e => (e.id, !evalZero par e))
      else
        (stepBucketSplit par.sparseBound B, [])

private theorem computableInPolyTime_stepBucket :
    ComputableInPolyTime (fun p : BTTParam × List BTTEntry => stepBucket p.1 p.2)
      (encProd encBTTParam (encList encBTTEntry))
      (encProd (encList (encList encBTTEntry)) (encList (encProd encUnary encBool))) := by
  have hbody : ComputableInPolyTime
      (fun p : BTTParam × List BTTEntry =>
        if p.2.isEmpty then ([], [])
        else (p.2.find? fun e => (freeQueries e).isEmpty).elim
          (if p.1.sparseBound + 1 ≤ (greedyDisjoint p.1.sparseBound p.2).length then
            ([], (greedyDisjoint p.1.sparseBound p.2).map fun e => (e.id, !evalZero p.1 e))
           else (stepBucketSplit p.1.sparseBound p.2, []))
          (fun e => ([], [(e.id, !evalZero p.1 e)])))
      (encProd encBTTParam (encList encBTTEntry))
      (encProd (encList (encList encBTTEntry)) (encList (encProd encUnary encBool))) := by polytime
  convert hbody using 1
  funext ⟨par, B⟩
  unfold stepBucket
  cases hB : B.isEmpty
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases B.find? fun e => (freeQueries e).isEmpty <;> rfl
  · simp only [↓reduceIte]

/-- One global round of the bucket-splitting diagonalization. -/
private noncomputable def diagStep (par : BTTParam) (st : BTTState) : BTTState :=
  let outs := st.buckets.map (stepBucket par)
  { buckets := outs.flatMap Prod.fst
    assigned := st.assigned ++ outs.flatMap Prod.snd }

private theorem computableInPolyTime_diagStep :
    ComputableInPolyTime (fun p : BTTParam × BTTState => diagStep p.1 p.2)
      (encProd encBTTParam encBTTState) encBTTState := by
  have hsb := computableInPolyTime_stepBucket
  have houts : ComputableInPolyTime
      (fun p : BTTParam × BTTState => p.2.buckets.map (stepBucket p.1))
      (encProd encBTTParam encBTTState)
      (encList (encProd (encList (encList encBTTEntry)) (encList (encProd encUnary encBool)))) :=
    ComputableInPolyTime.mapWith hsb (by fun_prop) (by fun_prop)
  unfold diagStep
  fun_prop

/-- Size bound predicate for a single `BTTEntry`. -/
private def EntryBounded (k N : ℕ) (e : BTTEntry) : Prop :=
  e.id ≤ N ∧ e.pairs.length ≤ k ∧ ∀ p ∈ e.pairs, p.1.length ≤ N

/-- Size bound predicate preserved across every round of `diagStep`. -/
private def StateBounded (k N : ℕ) (st : BTTState) : Prop :=
  (st.buckets.map List.length).sum + st.assigned.length ≤ N ∧
  (∀ B ∈ st.buckets, B ≠ []) ∧
  (∀ B ∈ st.buckets, ∀ e ∈ B, EntryBounded k N e) ∧
  (∀ p ∈ st.assigned, p.1 ≤ N)

private theorem length_encBTTEntry_le {k N : ℕ} {e : BTTEntry} (h : EntryBounded k N e) :
    (encBTTEntry e).length ≤ 2 * N + 1 + k * (4 * N + 16) := by
  obtain ⟨hid, hlen, hq⟩ := h
  have hsum : (encList (encProd encBits (encOption encBool)) e.pairs).length ≤
      e.pairs.length * (4 * N + 16) := by
    rw [length_encList]
    have hbound : ∀ x ∈ e.pairs,
        2 * (encProd encBits (encOption encBool) x).length + 1 ≤ 4 * N + 16 := by
      intro x hx
      have hxN := hq x hx
      simp only [length_encProd, encBits_apply]
      have hopt : (encOption encBool x.2).length ≤ 3 := by
        cases x.2 with
        | none => simp [encOption]
        | some b => cases b <;> simp [encOption]
      omega
    exact (List.sum_le_sum fun x hx => hbound x hx).trans (by simp)
  have hmul : e.pairs.length * (4 * N + 16) ≤ k * (4 * N + 16) :=
    Nat.mul_le_mul_right _ hlen
  enc_len [encBTTEntry_apply, encBTTEntryFields]

private theorem length_encBTTState_le {k N : ℕ} {st : BTTState} (h : StateBounded k N st) :
    (encBTTState st).length ≤
      2 * (N * (2 * (N * (2 * (2 * N + 1 + k * (4 * N + 16)) + 1)) + 1)) + 1 +
      N * (2 * (2 * N + 3) + 1) := by
  obtain ⟨htot, hne, hent, hass⟩ := h
  have hblen : st.buckets.length ≤ (st.buckets.map List.length).sum := by
    have h1 : st.buckets.length = (st.buckets.map fun _ => 1).sum := by simp
    rw [h1]
    refine List.sum_le_sum fun B hB => ?_
    exact Nat.pos_of_ne_zero (List.length_pos_of_ne_nil (hne B hB)).ne'
  have hbleN : st.buckets.length ≤ N := hblen.trans (by omega)
  have haleN : st.assigned.length ≤ N := by omega
  set E := 2 * N + 1 + k * (4 * N + 16)
  have hbuckets : (encList (encList encBTTEntry) st.buckets).length ≤
      N * (2 * (N * (2 * E + 1)) + 1) := by
    rw [length_encList]
    have hBbound : ∀ B ∈ st.buckets,
        2 * (encList encBTTEntry B).length + 1 ≤ 2 * (N * (2 * E + 1)) + 1 := by
      intro B hB
      have hBL : B.length ≤ N :=
        (List.le_sum_of_mem (List.mem_map.mpr ⟨B, hB, rfl⟩)).trans (by omega)
      rw [length_encList]
      have hinner : (B.map fun e => 2 * (encBTTEntry e).length + 1).sum ≤
          B.length * (2 * E + 1) := by
        have hitem : ∀ e ∈ B, 2 * (encBTTEntry e).length + 1 ≤ 2 * E + 1 := fun e he => by
          have := length_encBTTEntry_le (hent B hB e he); omega
        exact (List.sum_le_sum hitem).trans (by simp)
      have := Nat.mul_le_mul_right (2 * E + 1) hBL
      omega
    exact (List.sum_le_sum hBbound).trans (by
      simp only [List.map_const', List.sum_replicate, smul_eq_mul]
      exact Nat.mul_le_mul_right _ hbleN)
  have hassigned : (encList (encProd encUnary encBool) st.assigned).length ≤
      N * (2 * (2 * N + 3) + 1) := by
    rw [length_encList]
    have hpbound : ∀ p ∈ st.assigned,
        2 * (encProd encUnary encBool p).length + 1 ≤ 2 * (2 * N + 3) + 1 := by
      intro p hp
      have hpN := hass p hp
      enc_len
    exact (List.sum_le_sum hpbound).trans (by
      simp only [List.map_const', List.sum_replicate, smul_eq_mul]
      exact Nat.mul_le_mul_right _ haleN)
  enc_len [encBTTState_apply, encBTTStateFields]

private theorem greedyDisjoint_sublist (s : ℕ) (B : List BTTEntry) :
    List.Sublist (greedyDisjoint s B) B := by
  have hgen : ∀ (L acc : List BTTEntry),
      List.Sublist (L.foldl (greedyDisjointStep s) acc) (acc ++ L) := by
    intro L
    induction L with
    | nil => intro acc; simp
    | cons e L ih =>
      intro acc
      simp only [List.foldl_cons]
      have hstep : List.Sublist (greedyDisjointStep s acc e) (acc ++ [e]) := by
        dsimp only [greedyDisjointStep]
        split_ifs
        · exact List.Sublist.refl _
        · exact List.sublist_append_left acc [e]
      exact (ih (greedyDisjointStep s acc e)).trans (by
        simpa only [List.append_assoc, List.singleton_append] using
          hstep.append (List.Sublist.refl L))
  simpa only [greedyDisjoint, List.nil_append] using hgen B []

private theorem entryBounded_restrictEntry {k N : ℕ} {z : List Bool} {b : Bool} {e : BTTEntry}
    (h : EntryBounded k N e) : EntryBounded k N (restrictEntry z b e) := by
  refine ⟨h.1, by simp [restrictEntry, h.2.1], ?_⟩
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  split_ifs <;> exact h.2.2 q hq

private theorem stepBucketSplit_size_props {k N : ℕ} (s : ℕ) (B : List BTTEntry)
    (hB : ∀ e ∈ B, EntryBounded k N e) :
    ((stepBucketSplit s B).map List.length).sum ≤ B.length ∧
    (∀ B' ∈ stepBucketSplit s B, B' ≠ []) ∧
    (∀ B' ∈ stepBucketSplit s B, ∀ e ∈ B', EntryBounded k N e) := by
  unfold stepBucketSplit
  dsimp only
  set z := pickBestQuery B ((greedyDisjoint s B).flatMap freeQueries)
  set Bstar := B.filter fun e => decide (z ∈ freeQueries e)
  set m := Bstar.length / 2
  set B0 := (Bstar.take m).map (restrictEntry z false)
  set B1 := (Bstar.drop m).map (restrictEntry z true)
  have hlen_sum : (([B0, B1].filter fun b => !b.isEmpty).map List.length).sum ≤ B.length := by
    have h1 : (([B0, B1].filter fun b => !b.isEmpty).map List.length).sum ≤
        ([B0, B1].map List.length).sum :=
      (List.filter_sublist.map List.length).sum_le_sum (fun _ _ => Nat.zero_le _)
    have h2 : ([B0, B1].map List.length).sum = Bstar.length := by
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, B0, B1,
        List.length_map, List.length_take, List.length_drop]
      omega
    exact h1.trans (h2.le.trans (List.length_filter_le _ _))
  refine ⟨hlen_sum, fun B' hB' => by simpa using (List.mem_filter.mp hB').2, fun B' hB' e he => ?_⟩
  rcases (by simpa using (List.mem_filter.mp hB').1 : B' = B0 ∨ B' = B1) with rfl | rfl
  · obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
    exact entryBounded_restrictEntry (hB e₀ (List.mem_of_mem_filter (List.mem_of_mem_take he₀)))
  · obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
    exact entryBounded_restrictEntry (hB e₀ (List.mem_of_mem_filter (List.mem_of_mem_drop he₀)))

private theorem stepBucket_size_props {k N : ℕ} (par : BTTParam) (B : List BTTEntry)
    (hB : ∀ e ∈ B, EntryBounded k N e) :
    ((stepBucket par B).1.map List.length).sum + (stepBucket par B).2.length ≤ B.length ∧
    (∀ B' ∈ (stepBucket par B).1, B' ≠ []) ∧
    (∀ B' ∈ (stepBucket par B).1, ∀ e ∈ B', EntryBounded k N e) ∧
    (∀ p ∈ (stepBucket par B).2, p.1 ≤ N) := by
  unfold stepBucket
  split_ifs with hEmpty
  · simp
  · cases hfind : B.find? fun e => (freeQueries e).isEmpty with
    | some e =>
      have heB : e ∈ B := List.mem_of_find?_eq_some hfind
      have hpos : 1 ≤ B.length := List.length_pos_of_mem heB
      exact ⟨by simpa using hpos, by simp, by simp, by
        intro p hp; simp only [List.mem_singleton] at hp; subst hp; exact (hB e heB).1⟩
    | none =>
      dsimp only
      split_ifs with hMlen
      · have hsub := greedyDisjoint_sublist par.sparseBound B
        refine ⟨by simpa using hsub.length_le, by simp, by simp, ?_⟩
        intro p hp
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp
        exact (hB e (hsub.subset he)).1
      · obtain ⟨hlen, hne, hent⟩ := stepBucketSplit_size_props par.sparseBound B hB
        exact ⟨by simpa using hlen, hne, hent, by simp⟩

private theorem diagStep_preserves_stateBounded {k N : ℕ} (par : BTTParam) {st : BTTState}
    (h : StateBounded k N st) : StateBounded k N (diagStep par st) := by
  obtain ⟨htot, _, hent, hass⟩ := h
  have hsum : ∀ (bs : List (List BTTEntry)),
      (∀ B ∈ bs, ∀ e ∈ B, EntryBounded k N e) →
      (((bs.map (stepBucket par)).flatMap Prod.fst).map List.length).sum +
        ((bs.map (stepBucket par)).flatMap Prod.snd).length ≤
        (bs.map List.length).sum := by
    intro bs hbs
    induction bs with
    | nil => simp
    | cons B bs ih =>
      simp only [List.map_cons, List.flatMap_cons, List.map_append, List.sum_append,
        List.length_append, List.sum_cons]
      have h1 := (stepBucket_size_props par B (fun e he => hbs B (by simp) e he)).1
      have h2 := ih (fun B' hB' => hbs B' (by simp [hB']))
      omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [diagStep, List.length_append]
    have := hsum st.buckets hent
    omega
  · intro B' hB'
    simp only [diagStep, List.mem_flatMap, List.mem_map] at hB'
    obtain ⟨_, ⟨B, hB, rfl⟩, hB''⟩ := hB'
    exact (stepBucket_size_props par B (hent B hB)).2.1 B' hB''
  · intro B' hB' e he
    simp only [diagStep, List.mem_flatMap, List.mem_map] at hB'
    obtain ⟨_, ⟨B, hB, rfl⟩, hB''⟩ := hB'
    exact (stepBucket_size_props par B (hent B hB)).2.2.1 B' hB'' e he
  · intro p hp
    simp only [diagStep, List.mem_append, List.mem_flatMap, List.mem_map] at hp
    rcases hp with hp | ⟨_, ⟨B, hB, rfl⟩, hp⟩
    · exact hass p hp
    · exact (stepBucket_size_props par B (hent B hB)).2.2.2 p hp

/-- Threshold bucket size guaranteeing a diagonalizing witness against any oracle with at most `s`
members among queried strings, when every entry has at most `fuel` unfixed queries. -/
private def bttThresh : ℕ → ℕ → ℕ
  | 0, _ => 1
  | r + 1, s => 2 * (r + 1) * s * bttThresh r s

private theorem bttThresh_pos {r s : ℕ} (hs : 1 ≤ s) : 1 ≤ bttThresh r s := by
  induction r with
  | zero => exact le_rfl
  | succ r ih =>
    simp only [bttThresh]
    have h1 : 1 ≤ 2 * (r + 1) * s := by nlinarith
    exact Nat.mul_pos h1 ih

private theorem bttThresh_le_pow (r s : ℕ) : bttThresh r s ≤ (2 * (r + 1) * s) ^ r := by
  induction r with
  | zero => simp [bttThresh]
  | succ r ih =>
    calc bttThresh (r + 1) s
        = 2 * (r + 1) * s * bttThresh r s := rfl
      _ ≤ 2 * (r + 1) * s * (2 * (r + 1) * s) ^ r := Nat.mul_le_mul_left _ ih
      _ = (2 * (r + 1) * s) ^ (r + 1) := by rw [pow_succ']
      _ ≤ (2 * (r + 2) * s) ^ (r + 1) := Nat.pow_le_pow_left (by nlinarith) (r + 1)

private theorem greedyDisjointStep_props (s : ℕ) (acc : List BTTEntry) (e : BTTEntry)
    (hpw : acc.Pairwise (fun e₁ e₂ => ∀ z ∈ freeQueries e₁, z ∉ freeQueries e₂))
    (hlen : acc.length ≤ s + 1) :
    List.Sublist acc (greedyDisjointStep s acc e) ∧
    (greedyDisjointStep s acc e).Pairwise
      (fun e₁ e₂ => ∀ z ∈ freeQueries e₁, z ∉ freeQueries e₂) ∧
    (greedyDisjointStep s acc e).length ≤ s + 1 := by
  dsimp only [greedyDisjointStep]
  split_ifs with hc
  · simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
    refine ⟨List.sublist_append_left acc [e], ?_, by simp; omega⟩
    refine List.pairwise_append.mpr ⟨hpw, List.pairwise_singleton _ _, ?_⟩
    intro e₁ he₁ e₂ he₂ z hz₁ hz₂
    simp only [List.mem_singleton] at he₂
    subst he₂
    exact hc.2 e₁ he₁ z hz₂ hz₁
  · exact ⟨List.Sublist.refl acc, hpw, hlen⟩

/-- `greedyDisjoint` properties: pairwise disjoint `freeQueries` and maximality when `< s + 1`. -/
private theorem greedyDisjoint_props (s : ℕ) (B : List BTTEntry) :
    (greedyDisjoint s B).Pairwise (fun e₁ e₂ =>
      ∀ z ∈ freeQueries e₁, z ∉ freeQueries e₂) ∧
    (greedyDisjoint s B).length ≤ s + 1 ∧
    ((greedyDisjoint s B).length < s + 1 →
      ∀ e ∈ B, freeQueries e ≠ [] →
        ∃ z ∈ (greedyDisjoint s B).flatMap freeQueries, z ∈ freeQueries e) := by
  have hinv : ∀ (L acc : List BTTEntry),
      acc.Pairwise (fun e₁ e₂ => ∀ z ∈ freeQueries e₁, z ∉ freeQueries e₂) →
      acc.length ≤ s + 1 →
      (L.foldl (greedyDisjointStep s) acc).Pairwise
        (fun e₁ e₂ => ∀ z ∈ freeQueries e₁, z ∉ freeQueries e₂) ∧
      (L.foldl (greedyDisjointStep s) acc).length ≤ s + 1 ∧
      List.Sublist acc (L.foldl (greedyDisjointStep s) acc) ∧
      ((L.foldl (greedyDisjointStep s) acc).length < s + 1 →
        ∀ e ∈ L, freeQueries e ≠ [] →
          ∃ z ∈ (L.foldl (greedyDisjointStep s) acc).flatMap freeQueries, z ∈ freeQueries e) := by
    intro L
    induction L with
    | nil =>
      intro acc hpw hlen
      exact ⟨hpw, hlen, List.Sublist.refl _, fun _ _ he => by simp at he⟩
    | cons e L ih =>
      intro acc hpw hlen
      simp only [List.foldl_cons]
      obtain ⟨hstep_sub, hstep_pw, hstep_len⟩ := greedyDisjointStep_props s acc e hpw hlen
      obtain ⟨hpw', hlen', hsub', hmax'⟩ := ih (greedyDisjointStep s acc e) hstep_pw hstep_len
      refine ⟨hpw', hlen', hstep_sub.trans hsub', fun hlt e' he' hne => ?_⟩
      simp only [List.mem_cons] at he'
      rcases he' with rfl | heL
      · have hacc_lt : acc.length < s + 1 :=
          Nat.lt_of_le_of_lt (hstep_sub.trans hsub').length_le hlt
        by_cases hall : acc.all (fun a => (freeQueries e').all fun z => decide (z ∉ freeQueries a))
        · have he_in : e' ∈ greedyDisjointStep s acc e' := by
            simp only [greedyDisjointStep, decide_eq_true hacc_lt, hall, Bool.and_self, ↓reduceIte,
              List.mem_append, List.mem_singleton, or_true]
          obtain ⟨z, hz⟩ := List.exists_mem_of_ne_nil (freeQueries e') hne
          exact ⟨z, List.mem_flatMap.mpr ⟨e', hsub'.subset he_in, hz⟩, hz⟩
        · have hnot : ¬ ∀ a ∈ acc, ∀ z ∈ freeQueries e', z ∉ freeQueries a := fun h =>
            hall (List.all_eq_true.mpr fun a ha =>
              List.all_eq_true.mpr fun z hz => decide_eq_true (h a ha z hz))
          push Not at hnot
          obtain ⟨a, ha, z, hze, hza⟩ := hnot
          exact ⟨z, List.mem_flatMap.mpr ⟨a, (hstep_sub.trans hsub').subset ha, hza⟩, hze⟩
      · exact hmax' hlt e' heL hne
  obtain ⟨hpw, hlen, _, hmax⟩ := hinv B [] List.Pairwise.nil (Nat.zero_le _)
  exact ⟨hpw, hlen, hmax⟩

/-- `pickBestQuery` returns a member of `H` maximizing hit count in `B`. -/
private theorem pickBestQuery_spec (B : List BTTEntry) {H : List (List Bool)} (hH : H ≠ []) :
    pickBestQuery B H ∈ H ∧
    ∀ z ∈ H, (B.filter fun e => decide (z ∈ freeQueries e)).length ≤
      (B.filter fun e => decide (pickBestQuery B H ∈ freeQueries e)).length := by
  let cnt : List Bool → ℕ := fun z => (B.filter fun e => decide (z ∈ freeQueries e)).length
  let step : List Bool → List Bool → List Bool := fun best z =>
    if cnt best < cnt z then z else best
  have hfold : ∀ (L : List (List Bool)) (init : List Bool),
      (L.foldl step init = init ∨ L.foldl step init ∈ L) ∧
      cnt init ≤ cnt (L.foldl step init) ∧
      ∀ z ∈ L, cnt z ≤ cnt (L.foldl step init) := by
    intro L
    induction L with
    | nil => intro init; exact ⟨.inl rfl, le_rfl, fun _ h => by simp at h⟩
    | cons h t ih =>
      intro init
      simp only [List.foldl_cons]
      obtain ⟨hmem, hge1, hge2⟩ := ih (step init h)
      have h1 : cnt init ≤ cnt (step init h) := by
        dsimp only [step]; split_ifs with hc <;> omega
      have h2 : cnt h ≤ cnt (step init h) := by
        dsimp only [step]; split_ifs with hc <;> omega
      refine ⟨?_, h1.trans hge1, fun z hz => ?_⟩
      · rcases hmem with heq | ht
        · rw [heq]
          dsimp only [step]
          split_ifs
          · exact .inr (by simp)
          · exact .inl rfl
        · exact .inr (by simp [ht])
      · simp only [List.mem_cons] at hz
        rcases hz with rfl | hzt
        · exact h2.trans hge1
        · exact hge2 z hzt
  obtain ⟨hmem, _, hmax⟩ := hfold H (H.headD [])
  have hhead : H.headD [] ∈ H := by
    cases H with
    | nil => exact absurd rfl hH
    | cons a t => simp
  refine ⟨?_, hmax⟩
  change H.foldl step (H.headD []) ∈ H
  rcases hmem with heq | hin
  · rw [heq]; exact hhead
  · exact hin

/-- Pigeonhole on hit counts: if every `e ∈ B` hits some `z ∈ H`, then the best `z* ∈ H` hits at
least `|B| / |H|` entries (in multiplicative form: `|B| ≤ |H| * count z*`). -/
private theorem length_le_mul_best_hits (B : List BTTEntry) {H : List (List Bool)} (hH : H ≠ [])
    (hcover : ∀ e ∈ B, ∃ z ∈ H, z ∈ freeQueries e) :
    B.length ≤
      H.length * (B.filter fun e => decide (pickBestQuery B H ∈ freeQueries e)).length := by
  have hsum : B.length ≤ (H.map fun z =>
      (B.filter fun e => decide (z ∈ freeQueries e)).length).sum := by
    clear hH
    induction B with
    | nil => simp
    | cons e B ih =>
      have ⟨z₀, hz₀H, hz₀e⟩ := hcover e (by simp)
      have hih := ih (fun e' he' => hcover e' (by simp [he']))
      have hstep : (H.map fun z =>
            ((e :: B).filter fun e' => decide (z ∈ freeQueries e')).length).sum =
          (H.map fun z =>
            (B.filter fun e' => decide (z ∈ freeQueries e')).length).sum +
          (H.map fun z => if z ∈ freeQueries e then 1 else 0).sum := by
        clear hcover hih ih hz₀H hz₀e
        induction H with
        | nil => simp
        | cons z H' ihH =>
          rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, List.map_cons,
            List.sum_cons, ihH, List.filter_cons]
          by_cases hz : z ∈ freeQueries e
          · simp only [hz, decide_true, ↓reduceIte, List.length_cons]
            omega
          · simp only [hz, decide_false, Bool.false_eq_true, ↓reduceIte]
            omega
      have hpos : 1 ≤ (H.map fun z => if z ∈ freeQueries e then 1 else 0).sum :=
        List.le_sum_of_mem (xs := H.map fun z => if z ∈ freeQueries e then 1 else 0)
          (List.mem_map.mpr ⟨z₀, hz₀H, by simp only [hz₀e, ↓reduceIte]⟩)
      simp only [List.length_cons, hstep]
      omega
  have hmax := (pickBestQuery_spec B hH).2
  have hle : (H.map fun z => (B.filter fun e => decide (z ∈ freeQueries e)).length).sum ≤
      H.length * (B.filter fun e => decide (pickBestQuery B H ∈ freeQueries e)).length := by
    exact (List.sum_le_sum fun z hz => hmax z hz).trans (by simp)
  exact hsum.trans hle

/-- Agreement of an entry's already-fixed queries with oracle `S`, plus query length bound `≤ N`. -/
private def AgreesWith (S : Set (List Bool)) (N : ℕ) (e : BTTEntry) : Prop :=
  (∀ p ∈ e.pairs, ∀ c, p.2 = some c → (c = true ↔ p.1 ∈ S)) ∧
  (∀ p ∈ e.pairs, p.1.length ≤ N)

private theorem filter_restrictPairs_length_le (z : List Bool) (b : Bool)
    (ps : List (List Bool × Option Bool)) :
    ((ps.map fun p => if p.1 == z && !p.2.isSome then (p.1, some b) else p).filter
      fun p => !p.2.isSome).length ≤ (ps.filter fun p => !p.2.isSome).length := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨p1, p2⟩ := p
    simp only [List.map_cons, List.filter_cons]
    cases p2 with
    | none =>
      by_cases h1 : p1 = z
      · simp only [h1, beq_self_eq_true, Option.isSome_none, Bool.not_false, Bool.and_self,
          ↓reduceIte, Option.isSome_some, Bool.not_true, Bool.false_eq_true, List.length_cons]
        omega
      · simp only [beq_eq_false_iff_ne.mpr h1, Option.isSome_none, Bool.not_false,
          Bool.false_and, Bool.false_eq_true, ↓reduceIte, List.length_cons]
        omega
    | some v =>
      simp only [Option.isSome_some, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      exact ih

/-- `restrictEntry z b` strictly decreases `freeQueries.length` when `z ∈ freeQueries e`. -/
private theorem freeQueries_restrictEntry_lt {z : List Bool} {b : Bool} {e : BTTEntry}
    (hz : z ∈ freeQueries e) :
    (freeQueries (restrictEntry z b e)).length < (freeQueries e).length := by
  simp only [freeQueries, restrictEntry, List.length_map]
  have hz' : ∃ p ∈ e.pairs, p.2 = none ∧ p.1 = z := by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hz
    have hnone : p.2 = none := by
      have h2 := (List.mem_filter.mp hp).2
      cases hp2 : p.2 <;> simp [hp2] at h2 ⊢
    exact ⟨p, (List.mem_filter.mp hp).1, hnone, rfl⟩
  clear hz
  obtain ⟨eid, pairs⟩ := e
  dsimp only at hz' ⊢
  induction pairs with
  | nil => obtain ⟨_, h, _, _⟩ := hz'; simp at h
  | cons p ps ih =>
    obtain ⟨q, hq, hqn, hqz⟩ := hz'
    simp only [List.mem_cons] at hq
    rcases hq with rfl | hqps
    · obtain ⟨q1, q2⟩ := q
      dsimp only at hqn hqz
      subst hqz; subst hqn
      simp only [List.map_cons, List.filter_cons, beq_self_eq_true, Option.isSome_none,
        Bool.not_false, Bool.and_self, ↓reduceIte, Option.isSome_some, Bool.not_true,
        Bool.false_eq_true, List.length_cons]
      exact Nat.lt_succ_of_le (filter_restrictPairs_length_le q1 b ps)
    · have hlt := ih ⟨q, hqps, hqn, hqz⟩
      obtain ⟨p1, p2⟩ := p
      cases p2 with
      | none =>
        by_cases h1 : p1 = z
        · simp only [List.map_cons, List.filter_cons, h1, beq_self_eq_true, Option.isSome_none,
            Bool.not_false, Bool.and_self, ↓reduceIte, Option.isSome_some, Bool.not_true,
            Bool.false_eq_true, List.length_cons]
          omega
        · simp only [List.map_cons, List.filter_cons, beq_eq_false_iff_ne.mpr h1,
            Option.isSome_none, Bool.not_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
            List.length_cons]
          omega
      | some v =>
        simp only [List.map_cons, List.filter_cons, Option.isSome_some, Bool.not_true,
          Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        exact hlt

private theorem agreesWith_restrictEntry {S : Set (List Bool)} {N : ℕ} {z : List Bool} {b : Bool}
    {e : BTTEntry} (he : AgreesWith S N e) (hb : b = true ↔ z ∈ S) :
    AgreesWith S N (restrictEntry z b e) := by
  refine ⟨?_, ?_⟩
  · intro p hp c hc
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    by_cases hcond : (q.1 == z && !q.2.isSome) = true
    · simp only [hcond, ↓reduceIte] at hc ⊢
      have hqz : q.1 = z := beq_iff_eq.mp ((Bool.and_eq_true _ _).mp hcond).1
      have hbc : b = c := Option.some_injective _ hc
      simpa only [hqz, ← hbc] using hb
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hc ⊢
      exact he.1 q hq c hc
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    split_ifs <;> exact he.2 q hq

/-- If `e` agrees with `S` on fixed entries and none of `freeQueries e` lies in `S`, then
filling every `none` with `false` yields exact semantic membership in `S`. -/
private theorem map_getD_eq_decide_mem {S : Set (List Bool)} [DecidablePred (· ∈ S)] {N : ℕ}
    {e : BTTEntry} (he : AgreesWith S N e) (hfree : ∀ z ∈ freeQueries e, z ∉ S) :
    (e.pairs.map fun p => p.2.getD false) = e.pairs.map fun p => decide (p.1 ∈ S) := by
  refine List.map_congr_left fun p hp => ?_
  cases h2 : p.2 with
  | none =>
    have hnot : p.1 ∉ S :=
      hfree p.1 (List.mem_map.mpr ⟨p, List.mem_filter.mpr ⟨hp, by simp [h2]⟩, rfl⟩)
    simp [hnot]
  | some c =>
    simp only [Option.getD_some]
    exact (Bool.eq_iff_iff.mpr ((he.1 p hp c h2).trans decide_eq_true_iff.symm))

/-- A pair `(id, val)` kills oracle `S` when `id` is a valid index into `words` and `val` is the
negation of the true combiner output on `words[id]` against oracle `S`. -/
private def KillsOracle (S : Set (List Bool)) (par : BTTParam)
    (Qmax : ℕ) (initQueries : ℕ → List (List Bool)) (p : ℕ × Bool) : Prop :=
  ∃ e : BTTEntry, e.id = p.1 ∧ e.pairs.map Prod.fst = initQueries p.1 ∧
    AgreesWith S Qmax e ∧ (∀ z ∈ freeQueries e, z ∉ S) ∧
    p.2 = !evalZero par e

/-- Bucket invariant for the inductive correctness proof of `diagStep`. -/
private def GoodBucket (S : Set (List Bool)) (par : BTTParam) (Qmax : ℕ)
    (initQueries : ℕ → List (List Bool)) (fuel : ℕ) (B : List BTTEntry) : Prop :=
  bttThresh fuel par.sparseBound ≤ B.length ∧
  (∀ e ∈ B, e.pairs.map Prod.fst = initQueries e.id ∧ AgreesWith S Qmax e ∧
    (freeQueries e).length ≤ fuel)

/-- State invariant: either an entry killing `S` is committed, or an active bucket is good. -/
private def HasWitness (S : Set (List Bool)) (par : BTTParam) (Qmax : ℕ)
    (initQueries : ℕ → List (List Bool)) (fuel : ℕ) (st : BTTState) : Prop :=
  (∃ p ∈ st.assigned, KillsOracle S par Qmax initQueries p) ∨
  (∃ B ∈ st.buckets, GoodBucket S par Qmax initQueries fuel B)

/-- Pigeonhole on pairwise-disjoint lists: if `M` has at least `s + 1` entries with pairwise
disjoint `freeQueries` of length `≤ N` and `{z ∈ S | z.length ≤ N}` has cardinality at most `s`,
then some `e ∈ M` has no element of `freeQueries e` in `S`. -/
private theorem exists_disjoint_from_sparse {S : Set (List Bool)} {N s : ℕ}
    (hS : ∀ (T : Finset (List Bool)), (∀ z ∈ T, z ∈ S ∧ z.length ≤ N) → T.card ≤ s)
    {M : List BTTEntry}
    (hpw : M.Pairwise fun e₁ e₂ => ∀ z ∈ freeQueries e₁, z ∉ freeQueries e₂)
    (hlen : s + 1 ≤ M.length)
    (hbd : ∀ e ∈ M, ∀ z ∈ freeQueries e, z.length ≤ N) :
    ∃ e ∈ M, ∀ z ∈ freeQueries e, z ∉ S := by
  by_contra h
  push Not at h
  have hpick : ∀ i : Fin M.length, ∃ z ∈ freeQueries M[i.val], z ∈ S :=
    fun i => h M[i.val] (List.getElem_mem i.isLt)
  choose f hf_mem hfS using hpick
  have hinj : Function.Injective f := by
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact List.pairwise_iff_getElem.mp hpw i.val j.val i.isLt j.isLt hlt (f i) (hf_mem i)
        (hij ▸ hf_mem j)
    · exact List.pairwise_iff_getElem.mp hpw j.val i.val j.isLt i.isLt hgt (f j) (hf_mem j)
        (hij.symm ▸ hf_mem i)
  let T : Finset (List Bool) := Finset.univ.image f
  have hTcard : T.card = M.length := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
  have hTle := hS T (fun z hz => by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hz
    exact ⟨hfS i, hbd M[i.val] (List.getElem_mem i.isLt) (f i) (hf_mem i)⟩)
  omega

private theorem goodBucket_map_restrictEntry {S : Set (List Bool)}
    {par : BTTParam} {Qmax : ℕ} {initQueries : ℕ → List (List Bool)} {fuel : ℕ}
    {B L : List BTTEntry} {z : List Bool} {b : Bool}
    (hBgood : ∀ e ∈ B, e.pairs.map Prod.fst = initQueries e.id ∧ AgreesWith S Qmax e ∧
      (freeQueries e).length ≤ fuel + 1)
    (hb : b = true ↔ z ∈ S)
    (hL : ∀ e ∈ L, e ∈ B.filter fun e => decide (z ∈ freeQueries e))
    (hLlen : bttThresh fuel par.sparseBound ≤ L.length) :
    GoodBucket S par Qmax initQueries fuel (L.map (restrictEntry z b)) := by
  refine ⟨by simpa using hLlen, fun e he => ?_⟩
  obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
  have he₀star := hL e₀ he₀
  have he₀B : e₀ ∈ B := (List.mem_filter.mp he₀star).1
  have hz_free : z ∈ freeQueries e₀ := of_decide_eq_true (List.mem_filter.mp he₀star).2
  have hfst : (restrictEntry z b e₀).pairs.map Prod.fst = e₀.pairs.map Prod.fst := by
    simp only [restrictEntry, List.map_map]
    refine List.map_congr_left fun p _ => ?_
    simp only [Function.comp_apply]
    split_ifs <;> rfl
  have hlt := freeQueries_restrictEntry_lt (b := b) hz_free
  obtain ⟨hfst0, hagree0, hle0⟩ := hBgood e₀ he₀B
  exact ⟨hfst.trans hfst0, agreesWith_restrictEntry hagree0 hb, by omega⟩

/-- Splitting branch of `diagStep`: when no entry has empty `freeQueries` and `greedyDisjoint`
finds fewer than `s + 1` disjoint entries, one of the two restricted halves in `stepBucketSplit`
is a `GoodBucket` with decremented fuel. -/
private theorem stepBucketSplit_preserves_good {S : Set (List Bool)}
    {par : BTTParam} {Qmax : ℕ} {initQueries : ℕ → List (List Bool)} {fuel : ℕ}
    {B : List BTTEntry} (hs : 1 ≤ par.sparseBound)
    (hBlen : bttThresh (fuel + 1) par.sparseBound ≤ B.length)
    (hBgood : ∀ e ∈ B, e.pairs.map Prod.fst = initQueries e.id ∧ AgreesWith S Qmax e ∧
      (freeQueries e).length ≤ fuel + 1)
    (hne_free : ∀ e ∈ B, freeQueries e ≠ [])
    (hMlt : (greedyDisjoint par.sparseBound B).length < par.sparseBound + 1) :
    ∃ B' ∈ stepBucketSplit par.sparseBound B, GoodBucket S par Qmax initQueries fuel B' := by
  set M := greedyDisjoint par.sparseBound B
  have hMsub := greedyDisjoint_sublist par.sparseBound B
  have hcover : ∀ e ∈ B, ∃ z ∈ M.flatMap freeQueries, z ∈ freeQueries e := fun e heB =>
    (greedyDisjoint_props par.sparseBound B).2.2 hMlt e heB (hne_free e heB)
  set H := M.flatMap freeQueries
  have hBne : B ≠ [] := List.ne_nil_of_length_pos ((bttThresh_pos hs).trans hBlen)
  have hHne : H ≠ [] := by
    obtain ⟨e₀, he₀⟩ := List.exists_mem_of_ne_nil B hBne
    obtain ⟨z, hzH, _⟩ := hcover e₀ he₀
    exact List.ne_nil_of_mem hzH
  have hHlen : H.length ≤ (fuel + 1) * par.sparseBound := by
    have h1 : H.length ≤ M.length * (fuel + 1) := by
      rw [List.length_flatMap]
      exact (List.sum_le_sum fun e heM => (hBgood e (hMsub.subset heM)).2.2).trans (by
        simp only [List.map_const', List.sum_replicate, smul_eq_mul]
        exact le_rfl)
    have h2 : M.length ≤ par.sparseBound := by omega
    nlinarith
  set z := pickBestQuery B H
  set Bstar := B.filter fun e => decide (z ∈ freeQueries e)
  have hBstar_len : 2 * bttThresh fuel par.sparseBound ≤ Bstar.length := by
    have h1 : 2 * (fuel + 1) * par.sparseBound * bttThresh fuel par.sparseBound ≤
        ((fuel + 1) * par.sparseBound) * Bstar.length :=
      hBlen.trans ((length_le_mul_best_hits B hHne hcover).trans (Nat.mul_le_mul_right _ hHlen))
    have h2 : ((fuel + 1) * par.sparseBound) * (2 * bttThresh fuel par.sparseBound) ≤
        ((fuel + 1) * par.sparseBound) * Bstar.length := by
      simpa only [show ((fuel + 1) * par.sparseBound) * (2 * bttThresh fuel par.sparseBound) =
        2 * (fuel + 1) * par.sparseBound * bttThresh fuel par.sparseBound by ring] using h1
    exact Nat.le_of_mul_le_mul_left h2 (Nat.mul_pos (Nat.succ_pos _) hs)
  set m := Bstar.length / 2
  have hhalf (b : Bool) (L : List BTTEntry)
      (hLmem : L.map (restrictEntry z b) ∈
        [(Bstar.take m).map (restrictEntry z false), (Bstar.drop m).map (restrictEntry z true)])
      (hb : b = true ↔ z ∈ S) (hL : ∀ e ∈ L, e ∈ Bstar)
      (hLlen : bttThresh fuel par.sparseBound ≤ L.length) :
      ∃ B' ∈ stepBucketSplit par.sparseBound B, GoodBucket S par Qmax initQueries fuel B' := by
    have hne : (L.map (restrictEntry z b)).isEmpty = false :=
      List.isEmpty_eq_false_iff.mpr
        (List.ne_nil_of_length_pos (by rw [List.length_map]; exact (bttThresh_pos hs).trans hLlen))
    exact ⟨L.map (restrictEntry z b),
      List.mem_filter.mpr ⟨hLmem, by rw [hne]; rfl⟩,
      goodBucket_map_restrictEntry hBgood hb hL hLlen⟩
  by_cases hzS : z ∈ S
  · exact hhalf true (Bstar.drop m) (by simp) (by simp [hzS])
      (fun _ h => List.mem_of_mem_drop h) (by rw [List.length_drop]; omega)
  · exact hhalf false (Bstar.take m) (by simp) (by simp [hzS])
      (fun _ h => List.mem_of_mem_take h) (by rw [List.length_take]; omega)

/-- One step of `diagStep` decrements `fuel` while preserving `HasWitness`. -/
private theorem diagStep_preserves_witness {S : Set (List Bool)}
    {par : BTTParam} {Qmax : ℕ} {initQueries : ℕ → List (List Bool)} {fuel : ℕ} {st : BTTState}
    (hs : 1 ≤ par.sparseBound)
    (hS : ∀ (T : Finset (List Bool)), (∀ z ∈ T, z ∈ S ∧ z.length ≤ Qmax) →
      T.card ≤ par.sparseBound)
    (hw : HasWitness S par Qmax initQueries (fuel + 1) st) :
    HasWitness S par Qmax initQueries fuel (diagStep par st) := by
  rcases hw with ⟨p, hp, hkill⟩ | ⟨B, hB, hBlen, hBgood⟩
  · exact .inl ⟨p, by simp [diagStep, hp], hkill⟩
  · have hBempty : B.isEmpty = false :=
      List.isEmpty_eq_false_iff.mpr (List.ne_nil_of_length_pos ((bttThresh_pos hs).trans hBlen))
    cases hfind : B.find? fun e => (freeQueries e).isEmpty with
    | some e =>
      have heB : e ∈ B := List.mem_of_find?_eq_some hfind
      have hfe : freeQueries e = [] := by simpa using List.find?_some hfind
      obtain ⟨hfst, hagree, _⟩ := hBgood e heB
      refine .inl ⟨(e.id, !evalZero par e), ?_, e, rfl, hfst, hagree, by simp [hfe], rfl⟩
      simp only [diagStep, List.mem_append, List.mem_flatMap, List.mem_map]
      exact .inr ⟨stepBucket par B, ⟨B, hB, rfl⟩, by simp [stepBucket, hBempty, hfind]⟩
    | none =>
      have hne_free : ∀ e ∈ B, freeQueries e ≠ [] := fun e heB hnil => by
        have := List.find?_eq_none.mp hfind e heB
        simp [hnil] at this
      set M := greedyDisjoint par.sparseBound B
      have hMsub := greedyDisjoint_sublist par.sparseBound B
      by_cases hMbig : par.sparseBound + 1 ≤ M.length
      · obtain ⟨e, heM, hefree⟩ := exists_disjoint_from_sparse hS
          (greedyDisjoint_props par.sparseBound B).1 hMbig (fun e heM z hz => by
            obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hz
            exact (hBgood e (hMsub.subset heM)).2.1.2 p (List.mem_filter.mp hp).1)
        obtain ⟨hfst, hagree, _⟩ := hBgood e (hMsub.subset heM)
        refine .inl ⟨(e.id, !evalZero par e), ?_, e, rfl, hfst, hagree, hefree, rfl⟩
        simp only [diagStep, List.mem_append, List.mem_flatMap, List.mem_map]
        refine .inr ⟨stepBucket par B, ⟨B, hB, rfl⟩, ?_⟩
        simp only [stepBucket, hBempty, Bool.false_eq_true, ↓reduceIte, hfind]
        have hMbig' : par.sparseBound + 1 ≤ (greedyDisjoint par.sparseBound B).length := hMbig
        simp only [hMbig', ↓reduceIte]
        exact List.mem_map.mpr ⟨e, heM, rfl⟩
      · obtain ⟨B', hB'mem, hB'good⟩ :=
          stepBucketSplit_preserves_good hs hBlen hBgood hne_free (Nat.lt_of_not_le hMbig)
        refine .inr ⟨B', ?_, hB'good⟩
        simp only [diagStep, List.mem_flatMap, List.mem_map]
        exact ⟨stepBucket par B, ⟨B, hB, rfl⟩, by
          simpa [stepBucket, hBempty, hfind, hMbig, M] using hB'mem⟩

/-- At `fuel = 0`, one final `diagStep` commits a killing assignment into `assigned`. -/
private theorem diagStep_zero_kills {S : Set (List Bool)}
    {par : BTTParam} {Qmax : ℕ} {initQueries : ℕ → List (List Bool)} {st : BTTState}
    (hw : HasWitness S par Qmax initQueries 0 st) :
    ∃ p ∈ (diagStep par st).assigned, KillsOracle S par Qmax initQueries p := by
  rcases hw with ⟨p, hp, hkill⟩ | ⟨B, hB, hBlen, hBgood⟩
  · exact ⟨p, by simp [diagStep, hp], hkill⟩
  · have hBne : B ≠ [] := List.ne_nil_of_length_pos (by
      have h1 : 1 ≤ B.length := by simpa only [bttThresh] using hBlen
      omega)
    have hBempty : B.isEmpty = false := by simp [hBne]
    obtain ⟨e₀, he₀⟩ := List.exists_mem_of_ne_nil B hBne
    have hfe₀ : (freeQueries e₀).isEmpty = true :=
      List.isEmpty_iff.mpr (List.eq_nil_of_length_eq_zero
        (Nat.eq_zero_of_le_zero (hBgood e₀ he₀).2.2))
    have hsome : (B.find? fun e => (freeQueries e).isEmpty).isSome = true :=
      List.find?_isSome.mpr ⟨e₀, he₀, hfe₀⟩
    obtain ⟨e, hfind⟩ := Option.isSome_iff_exists.mp hsome
    have heB : e ∈ B := List.mem_of_find?_eq_some hfind
    have hfe : freeQueries e = [] := by simpa using List.find?_some hfind
    refine ⟨(e.id, !evalZero par e), ?_, e, rfl, (hBgood e heB).1, (hBgood e heB).2.1,
      by simp [hfe], rfl⟩
    simp only [diagStep, List.mem_append, List.mem_flatMap, List.mem_map]
    refine .inr ⟨stepBucket par B, ⟨B, hB, rfl⟩, ?_⟩
    simp [stepBucket, hBempty, hfind]

/-- All `id`s across active buckets and committed assignments are pairwise distinct. -/
private def AllIdsNodup (st : BTTState) : Prop :=
  (st.buckets.flatMap (List.map BTTEntry.id) ++ st.assigned.map Prod.fst).Nodup

private theorem stepBucket_ids_sublist (par : BTTParam) (B : List BTTEntry) :
    List.Sublist
      ((stepBucket par B).1.flatMap (List.map BTTEntry.id) ++ (stepBucket par B).2.map Prod.fst)
      (B.map BTTEntry.id) := by
  unfold stepBucket
  split_ifs with hEmpty
  · simp
  · cases hfind : B.find? fun e => (freeQueries e).isEmpty with
    | some e =>
      simpa using List.singleton_sublist.mpr
        (List.mem_map.mpr ⟨e, List.mem_of_find?_eq_some hfind, rfl⟩)
    | none =>
      dsimp only
      split_ifs with hMlen
      · simp only [List.flatMap_nil, List.nil_append, List.map_map]
        exact (greedyDisjoint_sublist par.sparseBound B).map BTTEntry.id
      · simp only [List.map_nil, List.append_nil, stepBucketSplit]
        refine (List.filter_sublist.map (List.map BTTEntry.id)).flatten.trans ?_
        have heq : ∀ (z : List Bool) (L : List BTTEntry),
            (List.map (List.map BTTEntry.id)
              [(L.take (L.length / 2)).map (restrictEntry z false),
               (L.drop (L.length / 2)).map (restrictEntry z true)]).flatten =
              L.map BTTEntry.id := fun z L => by
          simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
            List.append_nil, List.map_map, Function.comp_def, restrictEntry, ← List.map_append,
            List.take_append_drop]
        rw [heq]
        exact List.filter_sublist.map BTTEntry.id

private theorem diagStep_preserves_nodup (par : BTTParam) {st : BTTState}
    (h : AllIdsNodup st) : AllIdsNodup (diagStep par st) := by
  have hperm : ∀ (bs : List (List BTTEntry)),
      ∃ L : List ℕ, L.Perm
        (((bs.map (stepBucket par)).flatMap Prod.fst).flatMap (List.map BTTEntry.id) ++
          ((bs.map (stepBucket par)).flatMap Prod.snd).map Prod.fst) ∧
        List.Sublist L (bs.flatMap (List.map BTTEntry.id)) := by
    intro bs
    induction bs with
    | nil => exact ⟨[], by simp, List.Sublist.refl _⟩
    | cons B bs ih =>
      obtain ⟨L, hLP, hLS⟩ := ih
      refine ⟨((stepBucket par B).1.flatMap (List.map BTTEntry.id) ++
        (stepBucket par B).2.map Prod.fst) ++ L, ?_, ?_⟩
      · simp only [List.map_cons, List.flatMap_cons, List.flatMap_append, List.map_append]
        refine (List.Perm.append_left _ hLP).trans ?_
        simp only [List.append_assoc]
        exact List.Perm.append_left _ (List.perm_append_comm_assoc _ _ _)
      · exact (stepBucket_ids_sublist par B).append hLS
  obtain ⟨L, hLP, hLS⟩ := hperm st.buckets
  have hnodup : (L ++ st.assigned.map Prod.fst).Nodup :=
    h.sublist (hLS.append (List.Sublist.refl _))
  have hfinal : (L ++ st.assigned.map Prod.fst).Perm
      ((diagStep par st).buckets.flatMap (List.map BTTEntry.id) ++
        (diagStep par st).assigned.map Prod.fst) := by
    simp only [diagStep, List.map_append]
    refine (List.Perm.append_right _ hLP).trans ?_
    simp only [List.append_assoc]
    exact List.Perm.append_left _ List.perm_append_comm
  exact hfinal.nodup_iff.mp hnodup

/-- Payload length capped so `2 ^ L_eff ≤ N`. -/
private def bttPayloadLen (p : List Bool × ℕ) : ℕ :=
  let x := dropDelimited (dropDelimited (dropDelimited (dropDelimited p.1)))
  if Ladner.capPow 2 x.length (p.2 + 1) ≤ p.2 then x.length else 0

private theorem computableInPolyTime_bttPayloadLen :
    ComputableInPolyTime bttPayloadLen (encProd encBits encUnary) encUnary := by
  have hx : ComputableInPolyTime
      (fun p : List Bool × ℕ =>
        (dropDelimited (dropDelimited (dropDelimited (dropDelimited p.1)))).length)
      (encProd encBits encUnary) encUnary := by fun_prop
  have hcap : ComputableInPolyTime
      (fun p : List Bool × ℕ =>
        Ladner.capPow 2
          (dropDelimited (dropDelimited (dropDelimited (dropDelimited p.1)))).length (p.2 + 1))
      (encProd encBits encUnary) encUnary :=
    Ladner.computableInPolyTime_capPow (.const 2) hx (by fun_prop)
  have hcond : ComputableInPolyTime
      (fun p : List Bool × ℕ =>
        decide (Ladner.capPow 2
          (dropDelimited (dropDelimited (dropDelimited (dropDelimited p.1)))).length
          (p.2 + 1) ≤ p.2))
      (encProd encBits encUnary) encBool :=
    ComputableInPolyTime.unary_le.comp (hcap.prod (ComputableInPolyTime.snd encBits encUnary))
  have h := hcond.ite hx (.const 0)
  convert h using 1
  funext p
  simp only [bttPayloadLen, decide_eq_true_eq]

private theorem two_pow_bttPayloadLen_le (p : List Bool × ℕ) : 2 ^ bttPayloadLen p ≤ p.2 + 1 := by
  unfold bttPayloadLen
  dsimp only
  split_ifs with hc
  · simp only [Ladner.capPow] at hc; omega
  · simp

@[fun_prop]
private theorem computableInPolyTime_bttEnumList :
    ComputableInPolyTime (fun p => enumList (bttPayloadLen p))
      (encProd encBits encUnary) (encList encBits) :=
  ComputableInPolyTime.bitsEnumList_of_polyBounded computableInPolyTime_bttPayloadLen
    (PolyBounded.of_forall_le 1 1 fun p => by
      have h := two_pow_bttPayloadLen_le p
      enc_len [one_mul, pow_one])

/-- Enumerated length-`L_eff` block of words sharing `w`'s decoded prefix. -/
private def bttWords (p : List Bool × ℕ) : List (List Bool) :=
  let x := dropDelimited (dropDelimited (dropDelimited (dropDelimited p.1)))
  let pref := p.1.take (p.1.length - x.length)
  (enumList (bttPayloadLen p)).map fun u => pref ++ u

@[fun_prop]
private theorem computableInPolyTime_bttWords :
    ComputableInPolyTime bttWords (encProd encBits encUnary) (encList encBits) := by
  have hpref : ComputableInPolyTime
      (fun p : List Bool × ℕ =>
        p.1.take (p.1.length -
          (dropDelimited (dropDelimited (dropDelimited (dropDelimited p.1)))).length))
      (encProd encBits encUnary) encBits := by polytime
  exact ComputableInPolyTime.mapWithInput computableInPolyTime_bttEnumList
    (ComputableInPolyTime.bitsAppend (hpref.comp (by polytime)) (by polytime))

/-- Decoded `BTTParam` for `(w, N)`. -/
private noncomputable def bttParamOf (p : List Bool × ℕ) : BTTParam :=
  let w := p.1
  let N := p.2
  let k := (undelimit w).length
  let d_d := decodeDesc (undelimit (dropDelimited (dropDelimited (dropDelimited w))))
  let s := max 1 (Ladner.capPow 2 (bttPayloadLen p / (2 * (k + 1))) N)
  { decDesc := d_d, budget := N, sparseBound := s, words := bttWords p }

private theorem computableInPolyTime_bttParamOf :
    ComputableInPolyTime bttParamOf (encProd encBits encUnary) encBTTParam := by
  have hdiv : ComputableInPolyTime
      (fun p : List Bool × ℕ => bttPayloadLen p / (2 * ((undelimit p.1).length + 1)))
      (encProd encBits encUnary) encUnary :=
    ComputableInPolyTime.unary_div' computableInPolyTime_bttPayloadLen (by polytime)
  have hs : ComputableInPolyTime
      (fun p : List Bool × ℕ =>
        max 1 (Ladner.capPow 2 (bttPayloadLen p / (2 * ((undelimit p.1).length + 1))) p.2))
      (encProd encBits encUnary) encUnary :=
    ComputableInPolyTime.unary_max' (.const 1)
      (Ladner.computableInPolyTime_capPow (.const 2) hdiv (by polytime))
  exact encBTTParam_mk_polyTime (by polytime) (by polytime) hs computableInPolyTime_bttWords

/-- Initial entry for index `idx` inside `bttWords p`. -/
private noncomputable def bttInitEntry (p : List Bool × ℕ) (idx : ℕ) : BTTEntry :=
  let w := p.1
  let N := p.2
  let k := (undelimit w).length
  let d_r := decodeDesc (undelimit (dropDelimited w))
  let d_q := decodeDesc (undelimit (dropDelimited (dropDelimited w)))
  let wi := (bttWords p).getD idx []
  let ri := min (universal (d_r, wi.map eBit, N)).1.length k
  let qs := (List.range ri).map fun j =>
    let out_q := universal (d_q, (encProd encBits encUnary (wi, j)).map eBit, N)
    (((out_q.1.map (· != 0)).take N), (none : Option Bool))
  { id := idx, pairs := qs }

/-- Private input record `(word, budget, idx)` for `computableInPolyTime_bttInitEntry`, eliminating
nested `.1.1.1` / `.1.1.2` projection chains inside the query-generation loop. -/
private structure BTTInitIn where
  /-- Encoded diagonalization word `w`. -/
  word : List Bool
  /-- Unary step/time budget `N`. -/
  budget : ℕ
  /-- Entry index within the current `bttWords` block. -/
  idx : ℕ

/-- Private flattened right-nested `encProd` encoding of `BTTInitIn` (`word` via `encBits`,
`budget` in unary `encUnary`, `idx` in unary `encUnary`); purely private helper layout (no public
encoded words change). -/
private enc_structure encBTTInitIn : BTTInitIn where
  word : encBits,
  budget : encUnary,
  idx : encUnary

private theorem computableInPolyTime_bttInitEntry :
    ComputableInPolyTime (fun q : BTTInitIn => bttInitEntry (q.word, q.budget) q.idx)
      encBTTInitIn encBTTEntry := by
  have hwi : ComputableInPolyTime (fun q : BTTInitIn => (bttWords (q.word, q.budget)).getD q.idx [])
      encBTTInitIn encBits := by
    simpa only [List.getD_eq_getElem?_getD] using
      (by polytime : ComputableInPolyTime
        (fun q : BTTInitIn => (bttWords (q.word, q.budget))[q.idx]?.getD [])
        encBTTInitIn encBits)
  have hri : ComputableInPolyTime
      (fun q : BTTInitIn =>
        min (universal (decodeDesc (undelimit (dropDelimited q.word)),
          ((bttWords (q.word, q.budget)).getD q.idx []).map eBit, q.budget)).1.length
          (undelimit q.word).length)
      encBTTInitIn encUnary :=
    ComputableInPolyTime.unary_min' (by polytime) (by polytime)
  have hqs : ComputableInPolyTime
      (fun q : BTTInitIn =>
        let ri := min (universal (decodeDesc (undelimit (dropDelimited q.word)),
          ((bttWords (q.word, q.budget)).getD q.idx []).map eBit, q.budget)).1.length
          (undelimit q.word).length
        (List.range ri).map fun j =>
          let out_q := universal (decodeDesc (undelimit (dropDelimited (dropDelimited q.word))),
            (encProd encBits encUnary ((bttWords (q.word, q.budget)).getD q.idx [], j)).map eBit,
            q.budget)
          (((out_q.1.map (· != 0)).take q.budget), (none : Option Bool)))
      encBTTInitIn
      (encList (encProd encBits (encOption encBool))) := by
    refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hri) ?_
    have hwi' := hwi.comp (by polytime : ComputableInPolyTime Prod.fst
      (encProd encBTTInitIn encUnary) encBTTInitIn)
    have hpair : ComputableInPolyTime
        (fun r : BTTInitIn × ℕ =>
          encProd encBits encUnary ((bttWords (r.1.word, r.1.budget)).getD r.1.idx [], r.2))
        (encProd encBTTInitIn encUnary) encBits :=
      ComputableInPolyTime.bitsAppend (ComputableInPolyTime.delimit.comp hwi')
        ((ComputableInPolyTime.bitsReplicate true).comp (by polytime))
    have hqword : ComputableInPolyTime
        (fun r : BTTInitIn × ℕ =>
          ((universal (decodeDesc (undelimit (dropDelimited (dropDelimited r.1.word))),
            (encProd encBits encUnary
              ((bttWords (r.1.word, r.1.budget)).getD r.1.idx [], r.2)).map eBit,
            r.1.budget)).1.map (· != 0)).take r.1.budget)
        (encProd encBTTInitIn encUnary) encBits := by polytime
    exact hqword.prod (.const (none : Option Bool))
  exact encBTTEntry_mk_polyTime (by polytime) hqs

/-- Initial `BTTState` for `(w, N)`. -/
private noncomputable def bttInitState (p : List Bool × ℕ) : BTTState :=
  let initBucket := (List.range (bttWords p).length).map (bttInitEntry p)
  { buckets := if initBucket.isEmpty then [] else [initBucket], assigned := [] }

private theorem computableInPolyTime_bttInitState :
    ComputableInPolyTime bttInitState (encProd encBits encUnary) encBTTState := by
  have := computableInPolyTime_bttWords
  have _ : ComputableInPolyTime (fun q : (List Bool × ℕ) × ℕ => bttInitEntry q.1 q.2)
      (encProd (encProd encBits encUnary) encUnary) encBTTEntry :=
    computableInPolyTime_bttInitEntry.comp
      (by polytime : ComputableInPolyTime
        (fun q : (List Bool × ℕ) × ℕ => (⟨q.1.1, q.1.2, q.2⟩ : BTTInitIn))
        (encProd (encProd encBits encUnary) encUnary) encBTTInitIn)
  polytime [bttInitState]

/-- Run `diagStep` for `k + 1` rounds on the `enumList L_eff` block decoded from `(w, N)`. -/
private noncomputable def bttDiagRun (p : List Bool × ℕ) : List (ℕ × Bool) :=
  ((diagStep (bttParamOf p))^[((undelimit p.1).length + 1)] (bttInitState p)).assigned

/-- Decider for the Buhrman–Homer / Watanabe `E` language defeating every `≤ᵖ_{btt}` reduction to
every sparse oracle. -/
private noncomputable def bttDiagTest (p : List Bool × ℕ) : Bool :=
  let x := dropDelimited (dropDelimited (dropDelimited (dropDelimited p.1)))
  let idx := (enumList (bttPayloadLen p)).idxOf x
  ((bttDiagRun p).find? fun a => decide (a.1 = idx)).elim false Prod.snd

private theorem computableInPolyTime_bttDiagRun :
    ComputableInPolyTime bttDiagRun (encProd encBits encUnary)
      (encList (encProd encUnary encBool)) := by
  let polyB : ℕ → ℕ := fun n =>
    let M := n + 1
    2 * (M * (2 * (M * (2 * (2 * M + 1 + M * (4 * M + 16)) + 1)) + 1)) + 1 +
      M * (2 * (2 * M + 3) + 1)
  have hpolyB : PolynomiallyBounded polyB := by dsimp [polyB]; fun_prop
  have hiter := ComputableInPolyTime.iterateWith
    (encIn := encProd encBits encUnary) (encState := encBTTState) (encPar := encBTTParam)
    (par := bttParamOf) (count := fun p => (undelimit p.1).length + 1) (init := bttInitState)
    (step := diagStep)
    computableInPolyTime_bttParamOf (by fun_prop) computableInPolyTime_bttInitState
    computableInPolyTime_diagStep
    (bound := fun p => polyB (encProd encBits encUnary p).length)
    (PolyBounded.of_polynomiallyBounded _ hpolyB)
    (fun p i _ => by
      set M := (encProd encBits encUnary p).length + 1
      have hpM : p.1.length + p.2 + 1 ≤ M := by enc_len [M]
      have hkM : (undelimit p.1).length ≤ M := by have := length_undelimit_le p.1; omega
      have hNM : p.2 ≤ M := by omega
      have h2L : (bttWords p).length ≤ M := by
        simp only [bttWords, List.length_map, length_enumList]
        have := two_pow_bttPayloadLen_le p; omega
      have hinit_sb : StateBounded M M (bttInitState p) := by
        refine ⟨?_, ?_, ?_, by simp [bttInitState]⟩
        · dsimp only [bttInitState]
          split_ifs <;> simp [h2L]
        · intro B hB
          dsimp only [bttInitState] at hB
          split_ifs at hB with hE
          · simp at hB
          · simp only [List.mem_singleton] at hB
            subst hB
            exact List.isEmpty_eq_false_iff.mp (Bool.eq_false_iff.mpr hE)
        · intro B hB e he
          dsimp only [bttInitState] at hB
          split_ifs at hB with hE
          · simp at hB
          · simp only [List.mem_singleton] at hB
            subst hB
            obtain ⟨idx, hidx, rfl⟩ := List.mem_map.mp he
            have hidx_lt : idx < (bttWords p).length := List.mem_range.mp hidx
            refine ⟨by dsimp only [bttInitEntry]; omega, ?_, ?_⟩
            · simp only [bttInitEntry, List.length_map, List.length_range]
              exact (min_le_right _ _).trans hkM
            · intro q hq
              obtain ⟨j, _, rfl⟩ := List.mem_map.mp hq
              exact (List.length_take_le _ _).trans hNM
      have hind : ∀ j, StateBounded M M ((diagStep (bttParamOf p))^[j] (bttInitState p)) := by
        intro j
        induction j with
        | zero => exact hinit_sb
        | succ j ih =>
          rw [Function.iterate_succ_apply']
          exact diagStep_preserves_stateBounded _ ih
      exact length_encBTTState_le (hind i))
  exact encBTTState_assigned_polyTime hiter

private theorem computableInPolyTime_bttDiagTest :
    ComputableInPolyTime bttDiagTest (encProd encBits encUnary) encBool := by
  have hx : ComputableInPolyTime
      (fun p : List Bool × ℕ => dropDelimited (dropDelimited (dropDelimited (dropDelimited p.1))))
      (encProd encBits encUnary) encBits := by polytime
  have hidx : ComputableInPolyTime
      (fun p : List Bool × ℕ =>
        (enumList (bttPayloadLen p)).idxOf
          (dropDelimited (dropDelimited (dropDelimited (dropDelimited p.1)))))
      (encProd encBits encUnary) encUnary := by
    have hlaw : ∀ (a b : List Bool),
        @BEq.beq _ List.instBEq a b = @BEq.beq _ instBEqOfDecidableEq a b := fun a b => by
      rw [Bool.eq_iff_iff, @beq_iff_eq _ List.instBEq _, @beq_iff_eq _ instBEqOfDecidableEq _]
    convert ComputableInPolyTime.idxOfWithInput computableInPolyTime_bttEnumList hx using 1
    funext p
    simp only [List.idxOf, List.findIdx]
    congr 1
    funext a
    exact hlaw a _
  have _ := computableInPolyTime_bttDiagRun
  have _ := hidx.comp
    (ComputableInPolyTime.fst (encProd encBits encUnary) (encProd encUnary encBool))
  polytime [bttDiagTest]

/-- The Buhrman–Homer / Watanabe diagonal language in `E encBits`. -/
private noncomputable def bttDiagLang : Set (List Bool) :=
  {w | bttDiagTest (w, 2 ^ w.length) = true}

private theorem bttDiagLang_mem_E : bttDiagLang ∈ E encBits :=
  setOf_mem_E_of_computableInPolyTime_pad computableInPolyTime_bttDiagTest

private theorem bttThresh_le_two_pow_of_le {k L : ℕ}
    (hL : 2 * ((2 * (k + 1)) ^ k + 1) ≤ L) :
    bttThresh k (2 ^ (L / (2 * (k + 1)))) ≤ 2 ^ L := by
  have h1 := bttThresh_le_pow k (2 ^ (L / (2 * (k + 1))))
  rw [mul_pow, ← pow_mul] at h1
  have hexp1 : (2 * (k + 1)) ^ k < 2 ^ ((2 * (k + 1)) ^ k) := Nat.lt_two_pow_self
  have hexp2 : (L / (2 * (k + 1))) * k ≤ L / 2 := by
    have hmul : 2 * (k + 1) * (L / (2 * (k + 1))) ≤ L := Nat.mul_div_le L (2 * (k + 1))
    have : 2 * ((L / (2 * (k + 1))) * k) ≤ L := by
      calc 2 * ((L / (2 * (k + 1))) * k)
          = (2 * k) * (L / (2 * (k + 1))) := by ring
        _ ≤ (2 * (k + 1)) * (L / (2 * (k + 1))) := Nat.mul_le_mul_right _ (by omega)
        _ ≤ L := hmul
    omega
  exact h1.trans (by nat_log)

private theorem diagStep_iterate_ids_subset (par : BTTParam) (initSt : BTTState) (m : ℕ)
    (h0 : (initSt.buckets.flatMap (List.map BTTEntry.id) ++ initSt.assigned.map Prod.fst) ⊆
      List.range m) (j : ℕ) :
    (((diagStep par)^[j] initSt).buckets.flatMap (List.map BTTEntry.id) ++
      ((diagStep par)^[j] initSt).assigned.map Prod.fst) ⊆ List.range m := by
  induction j with
  | zero => exact h0
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    intro a ha
    simp only [diagStep, List.mem_append, List.mem_flatMap, List.mem_map] at ha
    rcases ha with ⟨B', ⟨_, ⟨B, hB, rfl⟩, hB'⟩, e', he', rfl⟩ | ⟨p, hp, rfl⟩
    · have hmem : e'.id ∈ (stepBucket par B).1.flatMap (List.map BTTEntry.id) ++
          (stepBucket par B).2.map Prod.fst :=
        List.mem_append_left _ (List.mem_flatMap.mpr ⟨B', hB', List.mem_map.mpr ⟨e', he', rfl⟩⟩)
      exact ih (List.mem_append_left _
        (List.mem_flatMap.mpr ⟨B, hB, (stepBucket_ids_sublist par B).subset hmem⟩))
    · rcases hp with hp | ⟨_, ⟨B, hB, rfl⟩, hp⟩
      · exact ih (List.mem_append_right _ (List.mem_map.mpr ⟨p, hp, rfl⟩))
      · have hmem : p.1 ∈ (stepBucket par B).1.flatMap (List.map BTTEntry.id) ++
            (stepBucket par B).2.map Prod.fst :=
          List.mem_append_right _ (List.mem_map.mpr ⟨p, hp, rfl⟩)
        exact ih (List.mem_append_left _
          (List.mem_flatMap.mpr ⟨B, hB, (stepBucket_ids_sublist par B).subset hmem⟩))

private theorem bttInit_goodBucket {S : Set (List Bool)} {k Qmax N : ℕ} {d_r d_q : Desc}
    {r : List Bool → ℕ} {q : List Bool × ℕ → List Bool} {par : BTTParam}
    {words : List (List Bool)} (hrk : ∀ w, r w ≤ k) (hQmax_le_N : Qmax ≤ N)
    (hthresh : bttThresh k par.sparseBound ≤ words.length)
    (hrun_r_wi : ∀ idx < words.length,
      universal (d_r, (words.getD idx []).map eBit, N) =
        ((encUnary (r (words.getD idx []))).map eBit, true))
    (hrun_q_wi : ∀ idx < words.length, ∀ j ≤ k,
      universal (d_q, (encProd encBits encUnary (words.getD idx [], j)).map eBit, N) =
        ((q (words.getD idx [], j)).map eBit, true) ∧ (q (words.getD idx [], j)).length ≤ Qmax) :
    GoodBucket S par Qmax
      (fun idx => (List.range (r (words.getD idx []))).map fun j => q (words.getD idx [], j))
      k ((List.range words.length).map fun idx =>
        let wi := words.getD idx []
        let ri := min (universal (d_r, wi.map eBit, N)).1.length k
        { id := idx
          pairs := (List.range ri).map fun j =>
            (((universal (d_q, (encProd encBits encUnary (wi, j)).map eBit, N)).1.map
              (· != 0)).take N, (none : Option Bool)) }) := by
  refine ⟨by simpa using hthresh, fun e he => ?_⟩
  obtain ⟨idx, hidx, rfl⟩ := List.mem_map.mp he
  have hidx_lt : idx < words.length := List.mem_range.mp hidx
  have hr_eq : min (universal (d_r, (words.getD idx []).map eBit, N)).1.length k =
      r (words.getD idx []) := by
    rw [hrun_r_wi idx hidx_lt]
    simp only [List.length_map, encUnary_apply, List.length_replicate]
    exact min_eq_left (hrk _)
  have hpair_eq (j : ℕ) (hj : j < r (words.getD idx [])) :
      (((universal (d_q, (encProd encBits encUnary (words.getD idx [], j)).map eBit, N)).1.map
        (· != 0)).take N) = q (words.getD idx [], j) := by
    obtain ⟨hsim, hql⟩ := hrun_q_wi idx hidx_lt j (hj.le.trans (hrk _))
    rw [hsim, map_ne_zero_map_eBit, List.take_of_length_le (hql.trans hQmax_le_N)]
  refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
  · simp only [hr_eq, List.map_map]
    refine List.map_congr_left fun j hj => ?_
    simpa only [Function.comp_apply] using hpair_eq j (List.mem_range.mp hj)
  · intro p hp c hc
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hp
    simp at hc
  · intro p hp
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
    rw [hr_eq] at hj
    have hjl := List.mem_range.mp hj
    dsimp only
    rw [hpair_eq j hjl]
    exact (hrun_q_wi idx hidx_lt j (hjl.le.trans (hrk _))).2
  · simp only [freeQueries, hr_eq, List.length_map]
    exact (List.length_filter_le _ _).trans (by simp [hrk])

private theorem bttDiag_decode_prefix (k : ℕ) (d_r d_q d_d : Desc) (x : List Bool) :
    let pref := delimit (encUnary k) ++
      (delimit (eDesc d_r) ++ (delimit (eDesc d_q) ++ delimit (eDesc d_d)))
    (undelimit (pref ++ x)).length = k ∧
    decodeDesc (undelimit (dropDelimited (pref ++ x))) = d_r ∧
    decodeDesc (undelimit (dropDelimited (dropDelimited (pref ++ x)))) = d_q ∧
    decodeDesc (undelimit (dropDelimited (dropDelimited (dropDelimited (pref ++ x))))) = d_d ∧
    dropDelimited (dropDelimited (dropDelimited (dropDelimited (pref ++ x)))) = x ∧
    (pref ++ x).take ((pref ++ x).length - x.length) = pref := by
  intro pref
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [pref, List.append_assoc, undelimit_delimit_append, encUnary_apply,
      List.length_replicate]
  · simp only [pref, List.append_assoc, dropDelimited_delimit_append,
      decodeDesc_undelimit_delimit_append]
  · simp only [pref, List.append_assoc, dropDelimited_delimit_append,
      decodeDesc_undelimit_delimit_append]
  · simp only [pref, List.append_assoc, dropDelimited_delimit_append,
      decodeDesc_undelimit_delimit_append]
  · simp only [pref, List.append_assoc, dropDelimited_delimit_append]
  · simp only [List.length_append, Nat.add_sub_cancel]
    exact List.take_left' rfl

private theorem bttDiagTest_eq_of_killed {S : Set (List Bool)} {k L Qmax : ℕ}
    {d_r d_q d_d : Desc} {r : List Bool → ℕ} {q : List Bool × ℕ → List Bool}
    {d : List Bool × List Bool → Bool} {e : BTTEntry} {idx : ℕ} {val : Bool} :
    let pref := delimit (encUnary k) ++
      (delimit (eDesc d_r) ++ (delimit (eDesc d_q) ++ delimit (eDesc d_d)))
    let words := (enumList L).map fun u => pref ++ u
    let N := 2 ^ (pref.length + L)
    let par : BTTParam :=
      { decDesc := d_d, budget := N,
        sparseBound := max 1 (Ladner.capPow 2 (L / (2 * (k + 1))) N), words := words }
    let initBucket : List BTTEntry := (List.range words.length).map fun i =>
      let wi := words.getD i []
      let ri := min (universal (d_r, wi.map eBit, N)).1.length k
      { id := i
        pairs := (List.range ri).map fun j =>
          (((universal (d_q, (encProd encBits encUnary (wi, j)).map eBit, N)).1.map
            (· != 0)).take N, (none : Option Bool)) }
    let initSt : BTTState :=
      { buckets := if initBucket.isEmpty then [] else [initBucket], assigned := [] }
    ∀ (hidx_lt : idx < words.length),
      (idx, val) ∈ ((diagStep par)^[k + 1] initSt).assigned →
      (((diagStep par)^[k + 1] initSt).assigned.map Prod.fst).Nodup →
      e.id = idx →
      e.pairs.map Prod.fst =
        ((List.range (r (words.getD idx []))).map fun j => q (words.getD idx [], j)) →
      AgreesWith S Qmax e → (∀ z ∈ freeQueries e, z ∉ S) →
      (let w := pref ++ (enumList L)[idx]'(by simpa [words] using hidx_lt)
       universal (d_d, (encProd encBits encBits
         (w, truthTableAnswers (q ⁻¹' S) r w)).map eBit, N) =
         ([eBit (d (w, truthTableAnswers (q ⁻¹' S) r w))], true)) →
      let w := pref ++ (enumList L)[idx]'(by simpa [words] using hidx_lt)
      bttDiagTest (w, 2 ^ w.length) = val ∧
        evalZero par e = d (w, truthTableAnswers (q ⁻¹' S) r w) := by
  classical
  intro pref words N par initBucket initSt hidx_lt hmem_final hnodup_final he_id he_fst he_agree
    he_free hd_sim
  have hidx_xs : idx < (enumList L).length := by simpa [words] using hidx_lt
  set x := (enumList L)[idx]
  set w := pref ++ x
  have hx_len : x.length = L := mem_enumList.mp (List.getElem_mem hidx_xs)
  have hw_len : w.length = pref.length + L := by simp [w, hx_len]
  have hw_eq : words.getD idx [] = w := by
    rw [List.getD_eq_getElem _ _ hidx_lt]; simp [words, w, x]
  obtain ⟨hdec_k, hdec_dr, hdec_dq, hdec_dd, hdec_x, hdec_pref⟩ :=
    bttDiag_decode_prefix k d_r d_q d_d x
  change (undelimit w).length = k at hdec_k
  change decodeDesc (undelimit (dropDelimited w)) = d_r at hdec_dr
  change decodeDesc (undelimit (dropDelimited (dropDelimited w))) = d_q at hdec_dq
  change decodeDesc (undelimit (dropDelimited (dropDelimited (dropDelimited w)))) = d_d at hdec_dd
  change dropDelimited (dropDelimited (dropDelimited (dropDelimited w))) = x at hdec_x
  change w.take (w.length - x.length) = pref at hdec_pref
  have hplen_eq : bttPayloadLen (w, 2 ^ w.length) = L := by
    have hcap : Ladner.capPow 2 L (N + 1) ≤ N :=
      (min_le_left _ _).trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_left L pref.length))
    simp only [bttPayloadLen, hdec_x, hw_len, hx_len, show 2 ^ (pref.length + L) = N from rfl,
      hcap, ↓reduceIte]
  have hwords_eq : bttWords (w, 2 ^ w.length) = words := by
    simp only [bttWords, hdec_x, hdec_pref, hplen_eq, words]
  have hpar_eq : bttParamOf (w, 2 ^ w.length) = par := by
    unfold bttParamOf
    dsimp only
    rw [hdec_k, hdec_dd, hplen_eq, hwords_eq, hw_len]
  have hinit_eq : bttInitState (w, 2 ^ w.length) = initSt := by
    have hbucket_eq : (List.range (bttWords (w, 2 ^ w.length)).length).map
        (bttInitEntry (w, 2 ^ w.length)) = initBucket := by
      rw [hwords_eq]
      refine List.map_congr_left fun i _ => ?_
      unfold bttInitEntry
      dsimp only
      rw [hdec_k, hdec_dr, hdec_dq, hwords_eq, hw_len]
    simp only [bttInitState, hbucket_eq, initSt]
  have hidxOf_x : (enumList L).idxOf x = idx :=
    (List.Nodup.getElem_inj_iff (BitString.nodup_enumList L)).mp
      (List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (List.getElem_mem hidx_xs)))
  have hfind_val : ((bttDiagRun (w, 2 ^ w.length)).find? fun a => decide (a.1 = idx)) =
      some (idx, val) := by
    rw [show bttDiagRun (w, 2 ^ w.length) = ((diagStep par)^[k + 1] initSt).assigned by
      simp only [bttDiagRun, hdec_k, hpar_eq, hinit_eq]]
    exact List.find?_eq_some_of_nodup_map hnodup_final hmem_final
  have hans_eq : (e.pairs.map fun p => p.2.getD false) = truthTableAnswers (q ⁻¹' S) r w := by
    rw [map_getD_eq_decide_mem he_agree he_free, truthTableAnswers_eq_map_range]
    rw [show (e.pairs.map fun p => decide (p.1 ∈ S)) =
      (e.pairs.map Prod.fst).map (fun z => decide (z ∈ S)) by rw [List.map_map]; rfl, he_fst]
    simp only [hw_eq, List.map_map]; rfl
  exact ⟨by simp only [bttDiagTest, hdec_x, hplen_eq, hidxOf_x, hfind_val]; rfl,
    by simp only [evalZero, par, he_id, hw_eq, hans_eq, hd_sim, decide_eBit_eq_true]⟩

private theorem diagStep_iterate_witness {S : Set (List Bool)} {par : BTTParam} {Qmax k : ℕ}
    {initQueries : ℕ → List (List Bool)} {initSt : BTTState}
    (hs : 1 ≤ par.sparseBound)
    (hS : ∀ (T : Finset (List Bool)), (∀ z ∈ T, z ∈ S ∧ z.length ≤ Qmax) →
      T.card ≤ par.sparseBound)
    (h0 : HasWitness S par Qmax initQueries k initSt) :
    ∀ j ≤ k, HasWitness S par Qmax initQueries (k - j) ((diagStep par)^[j] initSt) := fun j hj => by
  induction j with
  | zero => simpa using h0
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    have hprev := ih (by omega)
    rw [show k - j = (k - (j + 1)) + 1 by omega] at hprev
    exact diagStep_preserves_witness hs hS hprev

private theorem diagStep_iterate_nodup_assigned (par : BTTParam) {initSt : BTTState}
    (h0 : AllIdsNodup initSt) (j : ℕ) :
    (((diagStep par)^[j] initSt).assigned.map Prod.fst).Nodup := by
  have hall : ∀ m, AllIdsNodup ((diagStep par)^[m] initSt) := fun m => by
    induction m with
    | zero => exact h0
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact diagStep_preserves_nodup par ih
  exact (List.nodup_append.mp (hall j)).2.1

private theorem bttDiag_run_contradiction {S : Set (List Bool)} {k L Qmax s : ℕ}
    {d_r d_q d_d : Desc} {r : List Bool → ℕ} {q : List Bool × ℕ → List Bool}
    {d : List Bool × List Bool → Bool} :
    let pref := delimit (encUnary k) ++
      (delimit (eDesc d_r) ++ (delimit (eDesc d_q) ++ delimit (eDesc d_d)))
    let N := 2 ^ (pref.length + L)
    (∀ w, r w ≤ k) → 1 ≤ s → Qmax ≤ N →
    s = max 1 (Ladner.capPow 2 (L / (2 * (k + 1))) N) →
    bttThresh k s ≤ 2 ^ L →
    (∀ (T : Finset (List Bool)), (∀ z ∈ T, z ∈ S ∧ z.length ≤ Qmax) → T.card ≤ s) →
    (∀ w : List Bool, w.length = pref.length + L →
      universal (d_r, w.map eBit, N) = ((encUnary (r w)).map eBit, true)) →
    (∀ w : List Bool, w.length = pref.length + L → ∀ j ≤ k,
      universal (d_q, (encProd encBits encUnary (w, j)).map eBit, N) =
        ((q (w, j)).map eBit, true) ∧ (q (w, j)).length ≤ Qmax) →
    (∀ w : List Bool, w.length = pref.length + L → ∀ ans : List Bool, ans.length ≤ k →
      universal (d_d, (encProd encBits encBits (w, ans)).map eBit, N) =
        ([eBit (d (w, ans))], true)) →
    (∀ w, w ∈ bttDiagLang ↔ d (w, truthTableAnswers (q ⁻¹' S) r w) = true) →
    False := by
  classical
  intro pref N hrk hs_pos hQmax_le_N hs_eq hthresh hS_bound hrun_r_n hrun_q_n hrun_d_n hiff
  let words := (enumList L).map fun u => pref ++ u
  let par : BTTParam :=
    { decDesc := d_d, budget := N,
      sparseBound := max 1 (Ladner.capPow 2 (L / (2 * (k + 1))) N), words := words }
  let initBucket : List BTTEntry := (List.range words.length).map fun i =>
    let wi := words.getD i []
    let ri := min (universal (d_r, wi.map eBit, N)).1.length k
    { id := i
      pairs := (List.range ri).map fun j =>
        (((universal (d_q, (encProd encBits encUnary (wi, j)).map eBit, N)).1.map
          (· != 0)).take N, (none : Option Bool)) }
  let initSt : BTTState :=
    { buckets := if initBucket.isEmpty then [] else [initBucket], assigned := [] }
  have hwi_len (idx : ℕ) (hidx : idx < words.length) :
      (words.getD idx []).length = pref.length + L := by
    rw [List.getD_eq_getElem _ _ hidx]
    obtain ⟨u, hu, heq⟩ := List.mem_map.mp (List.getElem_mem hidx)
    rw [← heq, List.length_append, mem_enumList.mp hu]
  have hinit_ne : initBucket.isEmpty = false := List.isEmpty_eq_false_iff.mpr
    (List.ne_nil_of_length_pos (by simp [initBucket, words]))
  have hinit_good := bttInit_goodBucket (S := S) (par := par) hrk hQmax_le_N
    (by simpa [words, par, ← hs_eq] using hthresh)
    (fun idx hidx => hrun_r_n _ (hwi_len idx hidx))
    (fun idx hidx j hj => hrun_q_n _ (hwi_len idx hidx) j hj)
  have hiter_witness := diagStep_iterate_witness (initSt := initSt)
    (by simpa [par, ← hs_eq] using hs_pos) (by simpa [par, ← hs_eq] using hS_bound)
    (.inr ⟨initBucket, by simp [initSt, hinit_ne], hinit_good⟩) k le_rfl
  obtain ⟨⟨idx, val⟩, hmem_final, e, he_id, he_fst, he_agree, he_free, hval⟩ :=
    diagStep_zero_kills (by rw [Nat.sub_self] at hiter_witness; exact hiter_witness)
  rw [← Function.iterate_succ_apply' (diagStep par) k initSt] at hmem_final
  have hids0 : initBucket.map BTTEntry.id = List.range words.length := by
    simp [initBucket, List.map_map, Function.comp_def]
  have hnodup_final := diagStep_iterate_nodup_assigned par (initSt := initSt)
    (by simp [AllIdsNodup, initSt, hinit_ne, hids0, List.nodup_range]) (k + 1)
  have hidx_lt : idx < words.length := List.mem_range.mp
    (diagStep_iterate_ids_subset par initSt words.length
      (fun a ha => by simpa [initSt, hinit_ne, hids0] using ha) (k + 1)
      (List.mem_append_right _ (List.mem_map.mpr ⟨(idx, val), hmem_final, rfl⟩)))
  set w := pref ++ (enumList L)[idx]'(by simpa [words] using hidx_lt)
  have hw_len : w.length = pref.length + L := by
    simp [w, mem_enumList.mp (List.getElem_mem (by simpa [words] using hidx_lt))]
  have hd_sim := hrun_d_n w hw_len (truthTableAnswers (q ⁻¹' S) r w) (by
    rw [length_truthTableAnswers]; exact hrk w)
  obtain ⟨hdiag_val, heval⟩ :=
    bttDiagTest_eq_of_killed hidx_lt hmem_final hnodup_final he_id he_fst he_agree he_free hd_sim
  dsimp only at hval
  change bttDiagTest (w, 2 ^ w.length) = val at hdiag_val
  change evalZero par e = d (w, truthTableAnswers (q ⁻¹' S) r w) at heval
  have hcontra := hiff w
  change bttDiagTest (w, 2 ^ w.length) = true ↔ _ at hcontra
  rw [hdiag_val, hval, heval] at hcontra
  cases hdval : d (w, truthTableAnswers (q ⁻¹' S) r w) <;> simp [hdval] at hcontra

private theorem sparse_card_le_two_pow_div {S : Set (List Bool)}
    {cS dS cq dq L0 qdiv k L M2 : ℕ}
    (hScard : ∀ n (T : Finset (List Bool)),
      (∀ z ∈ T, z ∈ S ∧ (encBits z).length ≤ n) → T.card ≤ cS * (n + 1) ^ dS)
    (hM2 : ∀ m, M2 ≤ m →
      cS * (cq * (2 * (L0 + qdiv * m + qdiv) + 1 + k + 1) ^ dq + 1) ^ dS < 2 ^ m)
    (hqpos : 0 < qdiv) (hLM2 : qdiv * M2 ≤ L)
    (T : Finset (List Bool))
    (hT : ∀ z ∈ T, z ∈ S ∧ z.length ≤ cq * (2 * (L0 + L) + 1 + k + 1) ^ dq) :
    T.card ≤ 2 ^ (L / qdiv) := by
  have hL_M2 : M2 ≤ L / qdiv := (Nat.le_div_iff_mul_le hqpos).mpr (by rw [mul_comm]; exact hLM2)
  have hLle : L ≤ qdiv * (L / qdiv) + qdiv := by
    have := Nat.div_add_mod L qdiv
    have := Nat.mod_lt L hqpos
    omega
  have h2 : cS * (cq * (2 * (L0 + L) + 1 + k + 1) ^ dq + 1) ^ dS ≤
      cS * (cq * (2 * (L0 + qdiv * (L / qdiv) + qdiv) + 1 + k + 1) ^ dq + 1) ^ dS :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)) 1) _)
  exact (hScard _ T (fun z hz => by simpa [encBits_apply] using hT z hz)).trans
    (h2.trans (hM2 (L / qdiv) hL_M2).le)

/-- Every sparse bitstring set fails to be a `≤ᵖ_{btt}` target for `bttDiagLang`. -/
private theorem not_polyTimeBTTReducible_bttDiagLang_of_sparse {S : Set (List Bool)}
    (hS : S ∈ SPARSE encBits) : ¬ PolyTimeBTTReducible encBits encBits bttDiagLang S := by
  classical
  rintro ⟨k, r, q, d, ⟨hr, hq, hd, hrk⟩, hiff⟩
  obtain ⟨d_r, cr, er, hrun_r⟩ := exists_desc_of_computableInPolyTime hr
  obtain ⟨d_q, cq_t, eq_t, hrun_q⟩ := exists_desc_of_computableInPolyTime hq
  obtain ⟨d_d, cd, ed, hrun_d⟩ := exists_desc_of_computableInPolyTime hd
  obtain ⟨cS, dS, hScard⟩ := exists_card_le_of_mem_SPARSE hS
  obtain ⟨cq, dq, hqlen⟩ := hq.polyBounded_length.exists_le
  let pref : List Bool :=
    delimit (encUnary k) ++ (delimit (eDesc d_r) ++ (delimit (eDesc d_q) ++ delimit (eDesc d_d)))
  let L0 := pref.length
  let qdiv := 2 * (k + 1)
  have hpoly_time : PolynomiallyBounded (fun n =>
      max (cr * (n + 1) ^ er)
        (max (cq_t * (2 * n + 1 + k + 1) ^ eq_t)
          (max (cd * (2 * n + 1 + k + 1) ^ ed) (cq * (2 * n + 1 + k + 1) ^ dq)))) := by fun_prop
  obtain ⟨M1, hM1⟩ := Filter.eventually_atTop.mp hpoly_time.eventually_lt_two_pow
  have hpoly_sparse : PolynomiallyBounded (fun m =>
      cS * (cq * (2 * (L0 + qdiv * m + qdiv) + 1 + k + 1) ^ dq + 1) ^ dS) := by fun_prop
  obtain ⟨M2, hM2⟩ := Filter.eventually_atTop.mp hpoly_sparse.eventually_lt_two_pow
  let L := max M1 (max (qdiv * M2) (2 * ((2 * (k + 1)) ^ k + 1)))
  let n := L0 + L
  let N := 2 ^ n
  let s := max 1 (Ladner.capPow 2 (L / qdiv) N)
  have hs_eq : s = 2 ^ (L / qdiv) := by
    have hleN : 2 ^ (L / qdiv) ≤ N :=
      Nat.pow_le_pow_right (by norm_num) ((Nat.div_le_self L qdiv).trans (Nat.le_add_left L L0))
    simp only [s, Ladner.capPow, min_eq_left hleN, max_eq_right (Nat.one_le_two_pow)]
  let Qmax := cq * (2 * n + 1 + k + 1) ^ dq
  have hTM_n : max (cr * (n + 1) ^ er) (max (cq_t * (2 * n + 1 + k + 1) ^ eq_t)
      (max (cd * (2 * n + 1 + k + 1) ^ ed) Qmax)) ≤ N :=
    (hM1 n ((le_max_left _ _).trans (Nat.le_add_left L L0))).le
  refine bttDiag_run_contradiction (S := S) (L := L) (Qmax := Qmax) (s := s)
    (d_r := d_r) (d_q := d_q) (d_d := d_d) hrk (by omega)
    ((le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))).trans hTM_n)
    rfl (hs_eq ▸ bttThresh_le_two_pow_of_le ((le_max_right _ _).trans (le_max_right _ _)))
    (fun T hT => hs_eq ▸ sparse_card_le_two_pow_div hScard hM2 (by omega)
      ((le_max_left _ _).trans (le_max_right _ _)) T hT)
    (fun w hw => hrun_r w N (by
      simp only [encBits_apply, hw]; exact (le_max_left _ _).trans hTM_n))
    (fun w hw j hj => by
      have hw' : w.length = n := hw
      have hplen : (encProd encBits encUnary (w, j)).length ≤ 2 * n + 1 + k := by enc_len [hw']
      exact ⟨hrun_q (w, j) N ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)).trans
        ((le_max_left _ _).trans ((le_max_right _ _).trans hTM_n))),
        (hqlen (w, j)).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))⟩)
    (fun w hw ans hans => by
      have hw' : w.length = n := hw
      have hlen : (encProd encBits encBits (w, ans)).length ≤ 2 * n + 1 + k := by enc_len [hw']
      exact hrun_d (w, ans) N ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)).trans
        ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hTM_n)))))
    hiff

/-- **Buhrman–Homer (1992) / Watanabe (1987) unconditional `≤ᵖ_{btt}` non-sparseness of `E`**
[Watanabe][Watanabe1987], [Buhrman and Homer][BuhrmanHomer1992]: there exists a single language
`D ∈ E encBits` that does not `≤ᵖ_{btt}`-reduce to any sparse problem (decidable or undecidable),
under any encoding. -/
theorem exists_mem_E_forall_sparse_not_polyTimeBTTReducible :
    ∃ D ∈ E encBits, ∀ {β : Type} (encB : β ↪ List Bool) (S : Set β),
      S ∈ SPARSE encB → ¬ PolyTimeBTTReducible encBits encB D S := by
  refine ⟨bttDiagLang, bttDiagLang_mem_E, fun {β} encB S hS hred => ?_⟩
  have hSbits : encB '' S ∈ SPARSE encBits := image_mem_SPARSE_encBits_iff.mpr hS
  obtain ⟨k, r, q, d, ⟨hr, hq, hd, hrk⟩, hiff⟩ := hred
  refine not_polyTimeBTTReducible_bttDiagLang_of_sparse hSbits
    ⟨k, r, fun p => encB (q p), d, ⟨hr, hq.encoding_comp, hd, hrk⟩, fun w => ?_⟩
  have heq : (fun p => encB (q p)) ⁻¹' (encB '' S) = q ⁻¹' S := by
    ext p
    exact encB.injective.mem_set_image
  rw [heq]
  exact hiff w

/-- **No sparse problem is `≤ᵖ_{btt}`-hard for `E`** [Watanabe][Watanabe1987],
[Buhrman and Homer][BuhrmanHomer1992]. -/
theorem PolyTimeBTTHard.not_mem_SPARSE_of_E {β : Type} {encB : β ↪ List Bool} {S : Set β}
    (hS : PolyTimeBTTHard @E encB S) : S ∉ SPARSE encB := by
  obtain ⟨D, hDE, hnot⟩ := exists_mem_E_forall_sparse_not_polyTimeBTTReducible
  exact fun hSp => hnot encB S hSp (hS encBits D hDE)

/-- **No sparse problem is `≤ᵖ_{btt}`-hard for `EXP`** [Watanabe][Watanabe1987],
[Buhrman and Homer][BuhrmanHomer1992]. -/
theorem PolyTimeBTTHard.not_mem_SPARSE_of_EXP {β : Type} {encB : β ↪ List Bool} {S : Set β}
    (hS : PolyTimeBTTHard @EXP encB S) : S ∉ SPARSE encB := by
  obtain ⟨D, hDE, hnot⟩ := exists_mem_E_forall_sparse_not_polyTimeBTTReducible
  exact fun hSp => hnot encB S hSp (hS encBits D (E_subset_EXP hDE))

/-! ### Section 3: Watanabe (1987) strict completeness hierarchy on `E` and `EXP` -/

/-- Super-exponential tower separating diagonal witness lengths: `tower 0 = 4`,
`tower (e + 1) = 2 ^ tower e`. -/
private def tower : ℕ → ℕ
  | 0 => 4
  | e + 1 => 2 ^ tower e

private theorem four_le_tower (e : ℕ) : 4 ≤ tower e := by
  induction e with
  | zero => exact le_rfl
  | succ e ih =>
    simp only [tower]
    have h4 : 4 ≤ 2 ^ 4 := by decide
    exact h4.trans (Nat.pow_le_pow_right (by norm_num) ih)

private theorem tower_lt_succ (e : ℕ) : tower e < tower (e + 1) := by
  simp only [tower]
  exact Nat.lt_two_pow_self

private theorem tower_strictMono : StrictMono tower :=
  strictMono_nat_of_lt_succ tower_lt_succ

private theorem le_tower (e : ℕ) : e ≤ tower e := by
  induction e with
  | zero => simp [tower]
  | succ e ih =>
    have hlt := tower_lt_succ e
    omega

/-- One step computing the largest tower level strictly below `n`. -/
private def towerPredStep (n : ℕ) (st : ℕ × ℕ) : ℕ × ℕ :=
  let nxt := Ladner.capPow 2 st.1 (n + 1)
  if nxt < n then (nxt, st.2 + 1) else st

/-- Compute `(tower e, e)` for the unique `e` with `tower e < n ≤ tower (e + 1)` (for `n > 4`). -/
private def towerPredState (n : ℕ) : ℕ × ℕ :=
  (towerPredStep n)^[n] (4, 0)

private def towerPred (n : ℕ) : ℕ := (towerPredState n).2
private def towerVal (n : ℕ) : ℕ := (towerPredState n).1

private theorem computableInPolyTime_towerPredState :
    ComputableInPolyTime towerPredState encUnary (encProd encUnary encUnary) := by
  have hstep : ComputableInPolyTime (fun p : ℕ × (ℕ × ℕ) => towerPredStep p.1 p.2)
      (encProd encUnary (encProd encUnary encUnary)) (encProd encUnary encUnary) := by
    unfold towerPredStep
    fun_prop
  refine ComputableInPolyTime.iterateWith
    (encIn := encUnary) (encState := encProd encUnary encUnary) (encPar := encUnary)
    (par := id) (count := id) (init := fun _ => (4, 0)) (step := towerPredStep)
    .id' .id' (.const (4, 0)) hstep
    (bound := fun n => 3 * n + 10)
    (PolyBounded.of_forall_le 10 1 fun n => by enc_len [pow_one])
    (fun n i hi => ?_)
  have hinv : ∀ j, ((towerPredStep n)^[j] (4, 0)).1 ≤ max 4 n ∧
      ((towerPredStep n)^[j] (4, 0)).2 ≤ j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      dsimp only [towerPredStep]
      split_ifs with hc
      · exact ⟨by omega, by omega⟩
      · exact ⟨ih.1, by omega⟩
  have h := hinv i
  enc_len [id_eq] at h hi ⊢

@[fun_prop]
private theorem computableInPolyTime_towerPred :
    ComputableInPolyTime towerPred encUnary encUnary :=
  computableInPolyTime_towerPredState.snd'

@[fun_prop]
private theorem computableInPolyTime_towerVal :
    ComputableInPolyTime towerVal encUnary encUnary :=
  computableInPolyTime_towerPredState.fst'

private theorem towerPredState_eq {e n : ℕ} (hlo : tower e < n) (hhi : n ≤ tower (e + 1)) :
    towerPredState n = (tower e, e) := by
  have hstep_to : ∀ j ≤ e, (towerPredStep n)^[j] (4, 0) = (tower j, j) := by
    intro j hj
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply', ih (by omega)]
      have hlt : 2 ^ tower j < n :=
        (tower_strictMono.monotone (by omega : j + 1 ≤ e)).trans_lt hlo
      have hcap : Ladner.capPow 2 (tower j) (n + 1) = tower (j + 1) := by
        simp only [Ladner.capPow, tower]
        exact min_eq_left (by omega)
      simp [towerPredStep, hcap, tower, hlt]
  have hfix : towerPredStep n (tower e, e) = (tower e, e) := by
    have hcap : ¬ Ladner.capPow 2 (tower e) (n + 1) < n := by
      simp only [Ladner.capPow]
      change ¬ min (tower (e + 1)) (n + 1) < n
      omega
    simp [towerPredStep, hcap]
  have hfix_iter : ∀ m, (towerPredStep n)^[m] (tower e, e) = (tower e, e) := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply', ih, hfix]
  have hen : e ≤ n := (le_tower e).trans hlo.le
  have hadd : (towerPredStep n)^[n] (4, 0) = (towerPredStep n)^[(n - e) + e] (4, 0) := by
    congr 1; omega
  rw [towerPredState, hadd, Function.iterate_add_apply, hstep_to e le_rfl, hfix_iter]

private theorem towerPred_eq {e n : ℕ} (hlo : tower e < n) (hhi : n ≤ tower (e + 1)) :
    towerPred n = e := by
  simp [towerPred, towerPredState_eq hlo hhi]

private theorem towerVal_eq {e n : ℕ} (hlo : tower e < n) (hhi : n ≤ tower (e + 1)) :
    towerVal n = tower e := by
  simp [towerVal, towerPredState_eq hlo hhi]

private theorem towerPred_succ_tower (e : ℕ) :
    towerPred (tower e + 1) = e ∧ towerVal (tower e + 1) = tower e := by
  have h4 := four_le_tower e
  have hlt := tower_lt_succ e
  exact ⟨towerPred_eq (Nat.lt_succ_self _) (by omega), towerVal_eq (Nat.lt_succ_self _) (by omega)⟩

private theorem exists_tower_bracket {n : ℕ} (hn : 4 < n) :
    ∃ e, tower e < n ∧ n ≤ tower (e + 1) := by
  have hex : ∃ k, n ≤ tower k := ⟨n, le_tower n⟩
  let k := Nat.find hex
  have hk : n ≤ tower k := Nat.find_spec hex
  cases hk0 : k with
  | zero =>
    rw [hk0, tower] at hk
    omega
  | succ e =>
    refine ⟨e, ?_, hk0 ▸ hk⟩
    have hlt : e < k := by omega
    have hnot := Nat.find_min hex hlt
    omega

private theorem towerVal_lt_of_four_lt {n : ℕ} (hn : 4 < n) :
    towerVal n = tower (towerPred n) ∧ towerVal n < n ∧ n ≤ tower (towerPred n + 1) := by
  obtain ⟨e, hlo, hhi⟩ := exists_tower_bracket hn
  rw [towerPred_eq hlo hhi, towerVal_eq hlo hhi]
  exact ⟨rfl, hlo, hhi⟩

private theorem capPow_towerVal_eq_of_two_pow_le {m N : ℕ} (hm : 4 < m) (hN : 2 ^ m ≤ N) :
    Ladner.capPow 2 (towerVal m) N = 2 ^ towerVal m := by
  have h1 : 2 ^ towerVal m ≤ 2 ^ m :=
    Nat.pow_le_pow_right (by norm_num) (towerVal_lt_of_four_lt hm).2.1.le
  simp only [Ladner.capPow, min_eq_left (h1.trans hN)]

/-- The canonical diagonal witness word at index `e` and length `L`: `Ladner.word e` padded on the
right with `false` bits to length `L`. -/
private def diagWord (e L : ℕ) : List Bool :=
  Ladner.word e ++ List.replicate (L - (Ladner.word e).length) false

@[fun_prop]
private theorem computableInPolyTime_diagWord :
    ComputableInPolyTime (fun p : ℕ × ℕ => diagWord p.1 p.2)
      (encProd encUnary encUnary) encBits := by
  have hw : ComputableInPolyTime (fun p : ℕ × ℕ => Ladner.word p.1)
      (encProd encUnary encUnary) encBits :=
    Ladner.computableInPolyTime_word.comp (ComputableInPolyTime.fst encUnary encUnary)
  have hpad : ComputableInPolyTime (fun p : ℕ × ℕ => p.2 - (Ladner.word p.1).length)
      (encProd encUnary encUnary) encUnary :=
    ComputableInPolyTime.unary_sub' (ComputableInPolyTime.snd encUnary encUnary)
      (ComputableInPolyTime.length_bits.comp hw)
  exact ComputableInPolyTime.bitsAppend hw
    ((ComputableInPolyTime.bitsReplicate false).comp hpad)

private theorem computableInPolyTime_diagGuard :
    ComputableInPolyTime
      (fun p : List Bool × ℕ =>
        decide (towerVal (p.1.length + 1) = p.1.length) &&
          (p.1 == diagWord (towerPred (p.1.length + 1)) (towerVal (p.1.length + 1))))
      (encProd encBits encUnary) encBool := by polytime

private theorem sim_tt_decider_bound {d_d : Desc} {d : List Bool × List Bool → Bool}
    {cd ed L B : ℕ} {w ans : List Bool}
    (hw_len : w.length = L) (hans_len : ans.length ≤ B)
    (hrun_d : ∀ (a : List Bool × List Bool) (T : ℕ),
      cd * ((encProd encBits encBits a).length + 1) ^ ed ≤ T →
        universal (d_d, (encProd encBits encBits a).map eBit, T) = ([eBit (d a)], true))
    (htd : cd * (2 * L + 1 + B + 1) ^ ed ≤ 2 ^ L) :
    universal (d_d, (encProd encBits encBits (w, ans)).map eBit, 2 ^ L) =
      ([eBit (d (w, ans))], true) := by
  have hlen : (encProd encBits encBits (w, ans)).length ≤ 2 * L + 1 + B := by enc_len [hw_len]
  exact hrun_d (w, ans) (2 ^ L)
    ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)).trans htd)

private theorem sim_tt_query_bound {d_q : Desc} {q : List Bool × ℕ → List Bool}
    {cq_t eq_t cql dql L B : ℕ} {w : List Bool}
    (hw_len : w.length = L)
    (hrun_q : ∀ (a : List Bool × ℕ) (T : ℕ),
      cq_t * ((encProd encBits encUnary a).length + 1) ^ eq_t ≤ T →
        universal (d_q, (encProd encBits encUnary a).map eBit, T) = ((q a).map eBit, true))
    (hqlen : ∀ a : List Bool × ℕ,
      (q a).length ≤ cql * ((encProd encBits encUnary a).length + 1) ^ dql)
    (htq : cq_t * (2 * L + 1 + B + 1) ^ eq_t ≤ 2 ^ L)
    (hql : cql * (2 * L + 1 + B + 1) ^ dql ≤ 2 ^ L)
    {j : ℕ} (hj : j ≤ B) :
    universal (d_q, (encProd encBits encUnary (w, j)).map eBit, 2 ^ L) =
        ((q (w, j)).map eBit, true) ∧
      (q (w, j)).length ≤ 2 ^ L := by
  have hplen : (encProd encBits encUnary (w, j)).length ≤ 2 * L + 1 + B := by enc_len [hw_len]
  exact ⟨hrun_q (w, j) (2 ^ L)
      ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)).trans htq),
    (hqlen (w, j)).trans ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)).trans hql)⟩

private theorem length_diagWord_tower (e : ℕ) : (diagWord e (tower e)).length = tower e := by
  have h1 : (Ladner.word e).length ≤ e := Nat.lt_succ_iff.mp (Ladner.length_word_lt e)
  have h2 : e ≤ tower e := le_tower e
  simp only [diagWord, List.length_append, List.length_replicate]
  omega

/-- Every triple of machine descriptions `(d_r, d_q, d_d)` appears at arbitrarily large indices `e`
in `diagWord e (tower e)`. -/
private theorem exists_diag_index (d_r d_q d_d : Desc) (B : ℕ) :
    ∃ e, B ≤ e ∧
      decodeDesc (undelimit (diagWord e (tower e))) = d_r ∧
      decodeDesc (undelimit (dropDelimited (diagWord e (tower e)))) = d_q ∧
      decodeDesc (undelimit (dropDelimited (dropDelimited (diagWord e (tower e))))) = d_d := by
  let u : List Bool :=
    delimit (eDesc d_r) ++ (delimit (eDesc d_q) ++ (delimit (eDesc d_d) ++ List.replicate B false))
  let e := Ladner.index u
  have hBe : B ≤ e := by
    have h1 := Ladner.two_pow_length_word_le e
    rw [Ladner.word_index] at h1
    have hlen : B ≤ u.length := by
      simp only [u, List.length_append, List.length_replicate]; omega
    have h2 : B < 2 ^ u.length :=
      Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by norm_num) hlen)
    omega
  refine ⟨e, hBe, ?_, ?_, ?_⟩ <;>
    simp only [diagWord, e, Ladner.word_index, u, List.append_assoc,
      dropDelimited_delimit_append, decodeDesc_undelimit_delimit_append]

/-! #### Unified slot construction for `≤ᵖ_{k-tt} ⊊ ≤ᵖ_{(k+1)-tt}` and `≤ᵖ_{btt} ⊊ ≤ᵖ_{tt}` -/

/-- Slot `i` associated with instance `x`. -/
private def slotWord (i : ℕ) (x : List Bool) : List Bool :=
  delimit (encUnary i) ++ x

private theorem slotWord_inj {i₁ i₂ : ℕ} {x₁ x₂ : List Bool}
    (h : slotWord i₁ x₁ = slotWord i₂ x₂) : i₁ = i₂ ∧ x₁ = x₂ := by
  obtain ⟨hf, hx⟩ := delimit_append_inj h
  exact ⟨encUnary.injective hf, hx⟩

/-- Simulate `queryCap` queries of the `q`-machine decoded from `w` with step/length budget `N`. -/
private noncomputable def slotSimQueries (count : ℕ) (w : List Bool) (N : ℕ) : List (List Bool) :=
  let d_q := decodeDesc (undelimit (dropDelimited w))
  (List.range count).map fun j =>
    ((universal (d_q, (encProd encBits encUnary (w, j)).map eBit, N)).1.map (· != 0)).take N

@[fun_prop]
private theorem computableInPolyTime_slotSimQueries :
    ComputableInPolyTime (fun p : (ℕ × List Bool) × ℕ => slotSimQueries p.1.1 p.1.2 p.2)
      (encProd (encProd encUnary encBits) encUnary) (encList encBits) := by
  unfold slotSimQueries
  refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp (by polytime)) ?_
  have hpair : ComputableInPolyTime
      (fun q : ((ℕ × List Bool) × ℕ) × ℕ => encProd encBits encUnary (q.1.1.2, q.2))
      (encProd (encProd (encProd encUnary encBits) encUnary) encUnary) encBits :=
    ComputableInPolyTime.bitsAppend (ComputableInPolyTime.delimit.comp (by polytime))
      ((ComputableInPolyTime.bitsReplicate true).comp (by polytime))
  polytime

/-- Choose the first slot `i ≤ slotCap x.length` avoided by the simulated queries of the diagonal
witness at level `towerPred x.length`. -/
private noncomputable def slotPick (slotCap queryCap : ℕ → ℕ) (x : List Bool) (N : ℕ) : ℕ :=
  if x.length ≤ 4 then 0
  else
    let e := towerPred x.length
    let Le := towerVal x.length
    let we := diagWord e Le
    let Ne := Ladner.capPow 2 Le N
    let Qs := slotSimQueries (queryCap Le) we Ne
    ((List.range (slotCap x.length + 1)).find? fun i => decide (slotWord i x ∉ Qs)).getD 0

private theorem computableInPolyTime_slotPick {slotCap queryCap : ℕ → ℕ}
    (hslot : ComputableInPolyTime slotCap encUnary encUnary)
    (hqcap : ComputableInPolyTime queryCap encUnary encUnary) :
    ComputableInPolyTime (fun p : List Bool × ℕ => slotPick slotCap queryCap p.1 p.2)
      (encProd encBits encUnary) encUnary := by
  have hQs : ComputableInPolyTime
      (fun p : List Bool × ℕ =>
        slotSimQueries (queryCap (towerVal p.1.length))
          (diagWord (towerPred p.1.length) (towerVal p.1.length))
          (Ladner.capPow 2 (towerVal p.1.length) p.2))
      (encProd encBits encUnary) (encList encBits) :=
    computableInPolyTime_slotSimQueries.comp
      (((hqcap.comp (by polytime)).prod (by polytime)).prod
        (Ladner.computableInPolyTime_capPow (.const 2) (by polytime) (by polytime)))
  have hsw : ComputableInPolyTime (fun q : (List Bool × ℕ) × ℕ => slotWord q.2 q.1.1)
      (encProd (encProd encBits encUnary) encUnary) encBits := by
    unfold slotWord
    exact ComputableInPolyTime.bitsAppend
      (ComputableInPolyTime.delimit.comp
        ((ComputableInPolyTime.bitsReplicate true).comp (by polytime)))
      (by polytime)
  have _ := hQs.comp (ComputableInPolyTime.fst (encProd encBits encUnary) encUnary)
  polytime [slotPick]

/-- Pigeonhole: whenever `queryCap (towerVal x.length) ≤ slotCap x.length` and `x.length > 4`,
`slotPick` returns an index `i* ≤ slotCap x.length` whose slot word avoids `Qs`. -/
private theorem slotPick_spec {slotCap queryCap : ℕ → ℕ}
    (hle : ∀ m > 4, queryCap (towerVal m) ≤ slotCap m)
    {x : List Bool} {N : ℕ} :
    slotPick slotCap queryCap x N ≤ slotCap x.length ∧
    (4 < x.length →
      slotWord (slotPick slotCap queryCap x N) x ∉
        slotSimQueries (queryCap (towerVal x.length))
          (diagWord (towerPred x.length) (towerVal x.length))
          (Ladner.capPow 2 (towerVal x.length) N)) := by
  by_cases hx : x.length ≤ 4
  · simp [slotPick, hx]
  · have hx4 : 4 < x.length := by omega
    set Le := towerVal x.length
    set Qs := slotSimQueries (queryCap Le) (diagWord (towerPred x.length) Le) (Ladner.capPow 2 Le N)
    have hQlen : Qs.length = queryCap (towerVal x.length) := by simp [Qs, slotSimQueries, Le]
    have hex : ∃ i ∈ List.range (slotCap x.length + 1), decide (slotWord i x ∉ Qs) = true := by
      by_contra hall
      push Not at hall
      have hmem : ∀ i ∈ Finset.range (slotCap x.length + 1), slotWord i x ∈ Qs.toFinset := by
        intro i hi
        have h1 := hall i (List.mem_range.mpr (Finset.mem_range.mp hi))
        refine List.mem_toFinset.mpr ?_
        by_contra hnot
        exact h1 (decide_eq_true hnot)
      have hinj : Set.InjOn (fun i => slotWord i x) (Finset.range (slotCap x.length + 1) : Set ℕ) :=
        fun a _ b _ h => (slotWord_inj h).1
      have hcard : slotCap x.length + 1 ≤ Qs.toFinset.card := by
        calc slotCap x.length + 1
            = (Finset.range (slotCap x.length + 1)).card := (Finset.card_range _).symm
          _ = ((Finset.range (slotCap x.length + 1)).image fun i => slotWord i x).card :=
              (Finset.card_image_of_injOn hinj).symm
          _ ≤ Qs.toFinset.card := Finset.card_le_card fun z hz => by
              obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
              exact hmem i hi
      have hle' := hle x.length hx4
      have hcard_le : Qs.toFinset.card ≤ Qs.length := List.toFinset_card_le Qs
      omega
    have hsome : ((List.range (slotCap x.length + 1)).find?
        fun i => decide (slotWord i x ∉ Qs)).isSome = true := List.find?_isSome.mpr hex
    obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp hsome
    have hi_mem : i < slotCap x.length + 1 := List.mem_range.mp (List.mem_of_find?_eq_some hi)
    have hi_not : slotWord i x ∉ Qs :=
      of_decide_eq_true (List.find?_some (p := fun i => decide (slotWord i x ∉ Qs)) hi)
    simp only [slotPick, hx, ↓reduceIte, Le, Qs, hi, Option.getD_some]
    exact ⟨by omega, fun _ => hi_not⟩

/-- `slotPick` stabilizes once `2 ^ x.length ≤ N`. -/
private theorem slotPick_eq_of_two_pow_le {slotCap queryCap : ℕ → ℕ} {x : List Bool} {N : ℕ}
    (hN : 2 ^ x.length ≤ N) :
    slotPick slotCap queryCap x N = slotPick slotCap queryCap x (2 ^ x.length) := by
  by_cases hx : x.length ≤ 4
  · simp [slotPick, hx]
  · simp only [slotPick, hx, ↓reduceIte,
      capPow_towerVal_eq_of_two_pow_le (by omega : 4 < x.length) hN,
      capPow_towerVal_eq_of_two_pow_le (by omega : 4 < x.length) le_rfl]

/-- Decider for the slot target language `slotLang slotCap queryCap`. -/
private noncomputable def slotLangTest (slotCap queryCap : ℕ → ℕ) (p : List Bool × ℕ) : Bool :=
  let i := (undelimit p.1).length
  let x := dropDelimited p.1
  (p.1 == slotWord i x) &&
    decide (i ≤ slotCap x.length) &&
    decide (i = slotPick slotCap queryCap x p.2) &&
    decide (BoundedComputation.cappedRun (x, p.2) = ([eBit true], true))

private theorem computableInPolyTime_slotLangTest {slotCap queryCap : ℕ → ℕ}
    (hslot : ComputableInPolyTime slotCap encUnary encUnary)
    (hqcap : ComputableInPolyTime queryCap encUnary encUnary) :
    ComputableInPolyTime (slotLangTest slotCap queryCap) (encProd encBits encUnary) encBool := by
  have hi : ComputableInPolyTime (fun p : List Bool × ℕ => (undelimit p.1).length)
      (encProd encBits encUnary) encUnary := by polytime
  have hpick : ComputableInPolyTime
      (fun p : List Bool × ℕ => slotPick slotCap queryCap (dropDelimited p.1) p.2)
      (encProd encBits encUnary) encUnary :=
    (computableInPolyTime_slotPick hslot hqcap).comp
      (by polytime : ComputableInPolyTime (fun p : List Bool × ℕ => (dropDelimited p.1, p.2))
        (encProd encBits encUnary) (encProd encBits encUnary))
  have hsc : ComputableInPolyTime (fun p : List Bool × ℕ => slotCap (dropDelimited p.1).length)
      (encProd encBits encUnary) encUnary := hslot.comp (by polytime)
  have hsw : ComputableInPolyTime
      (fun p : List Bool × ℕ => slotWord (undelimit p.1).length (dropDelimited p.1))
      (encProd encBits encUnary) encBits :=
    ComputableInPolyTime.bitsAppend
      (ComputableInPolyTime.delimit.comp
        ((ComputableInPolyTime.bitsReplicate true).comp hi))
      (by polytime)
  have h1 := ComputableInPolyTime.beq (ComputableInPolyTime.fst encBits encUnary) hsw
  have h2 := ComputableInPolyTime.unary_le.comp (hi.prod hsc)
  have h3 := ComputableInPolyTime.decide_eq' hi hpick
  have h4 := ComputableInPolyTime.decide_eq'
    (BoundedComputation.computableInPolyTime_cappedRun.comp
      (by polytime : ComputableInPolyTime (fun p : List Bool × ℕ => (dropDelimited p.1, p.2))
        (encProd encBits encUnary) (encProd encBits encUnary)))
    (.const ([eBit true], true))
  exact ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' h1 h2) h3) h4

private noncomputable def slotLang (slotCap queryCap : ℕ → ℕ) : Set (List Bool) :=
  {y | slotLangTest slotCap queryCap (y, 2 ^ y.length) = true}

private theorem slotLang_mem_E {slotCap queryCap : ℕ → ℕ}
    (hslot : ComputableInPolyTime slotCap encUnary encUnary)
    (hqcap : ComputableInPolyTime queryCap encUnary encUnary) :
    slotLang slotCap queryCap ∈ E encBits :=
  setOf_mem_E_of_computableInPolyTime_pad (computableInPolyTime_slotLangTest hslot hqcap)

/-- Exact characterization of `slotLangTest` whenever `2 ^ x.length ≤ N` (including both
`N = 2 ^ (slotWord i x).length` and short queries inside `slotDiagTest`). -/
private theorem slotLangTest_slotWord_iff {slotCap queryCap : ℕ → ℕ} {i : ℕ} {x : List Bool} {N : ℕ}
    (hN : 2 ^ x.length ≤ N) :
    slotLangTest slotCap queryCap (slotWord i x, N) = true ↔
      i ≤ slotCap x.length ∧ i = slotPick slotCap queryCap x (2 ^ x.length) ∧
        x ∈ BoundedHalting := by
  have huf : (undelimit (slotWord i x)).length = i := by
    simp [slotWord, undelimit_delimit_append]
  have hdf : dropDelimited (slotWord i x) = x := by
    simp [slotWord, dropDelimited_delimit_append]
  have hcap : BoundedComputation.cappedRun (x, N) = BoundedComputation.run x :=
    BoundedComputation.cappedRun_eq_run x N
      ((BoundedComputation.binaryValue_clockOf_lt x).le.trans hN)
  simp only [slotLangTest, huf, hdf, beq_self_eq_true, Bool.true_and, Bool.and_eq_true,
    decide_eq_true_eq, slotPick_eq_of_two_pow_le hN, hcap, BoundedHalting.mem_iff, and_assoc]

private theorem slotWord_mem_slotLang_iff {slotCap queryCap : ℕ → ℕ} {i : ℕ} {x : List Bool} :
    slotWord i x ∈ slotLang slotCap queryCap ↔
      i ≤ slotCap x.length ∧ i = slotPick slotCap queryCap x (2 ^ x.length) ∧
        x ∈ BoundedHalting := by
  have hlen : x.length ≤ (slotWord i x).length := by
    simp [slotWord]
  exact slotLangTest_slotWord_iff (Nat.pow_le_pow_right (by norm_num) hlen)

/-- Answer a single simulated query `y` inside `slotDiagTest`. -/
private noncomputable def slotDiagAnswer (slotCap queryCap : ℕ → ℕ)
    (w : List Bool) (N : ℕ) (y : List Bool) : Bool :=
  let i := (undelimit y).length
  let x := dropDelimited y
  if (y == slotWord i x) && decide (x.length ≤ w.length) then
    slotLangTest slotCap queryCap (y, N)
  else false

private theorem computableInPolyTime_slotDiagAnswer {slotCap queryCap : ℕ → ℕ}
    (hslot : ComputableInPolyTime slotCap encUnary encUnary)
    (hqcap : ComputableInPolyTime queryCap encUnary encUnary) :
    ComputableInPolyTime
      (fun q : (List Bool × ℕ) × List Bool => slotDiagAnswer slotCap queryCap q.1.1 q.1.2 q.2)
      (encProd (encProd encBits encUnary) encBits) encBool := by
  have hlt := computableInPolyTime_slotLangTest hslot hqcap
  have hsw : ComputableInPolyTime
      (fun q : (List Bool × ℕ) × List Bool =>
        slotWord (undelimit q.2).length (dropDelimited q.2))
      (encProd (encProd encBits encUnary) encBits) encBits :=
    ComputableInPolyTime.bitsAppend
      (ComputableInPolyTime.delimit.comp
        ((ComputableInPolyTime.bitsReplicate true).comp (by polytime)))
      (by polytime)
  unfold slotDiagAnswer
  polytime

/-- Decider for the companion diagonal language `slotDiagLang slotCap queryCap ∈ E encBits`. -/
private noncomputable def slotDiagTest (slotCap queryCap : ℕ → ℕ) (p : List Bool × ℕ) : Bool :=
  let w := p.1
  let N := p.2
  let e := towerPred (w.length + 1)
  let L := towerVal (w.length + 1)
  if decide (L = w.length) && (w == diagWord e L) then
    let d_r := decodeDesc (undelimit w)
    let d_d := decodeDesc (undelimit (dropDelimited (dropDelimited w)))
    let out_r := universal (d_r, w.map eBit, N)
    let rval := min out_r.1.length (queryCap L)
    let Qs := slotSimQueries rval w N
    let ans := Qs.map (slotDiagAnswer slotCap queryCap w N)
    !decide ((universal (d_d, (encProd encBits encBits (w, ans)).map eBit, N)).1 = [eBit true])
  else false

private theorem computableInPolyTime_slotDiagTest {slotCap queryCap : ℕ → ℕ}
    (hslot : ComputableInPolyTime slotCap encUnary encUnary)
    (hqcap : ComputableInPolyTime queryCap encUnary encUnary) :
    ComputableInPolyTime (slotDiagTest slotCap queryCap) (encProd encBits encUnary) encBool := by
  have hrval : ComputableInPolyTime
      (fun p : List Bool × ℕ =>
        min (universal (decodeDesc (undelimit p.1), p.1.map eBit, p.2)).1.length
          (queryCap (towerVal (p.1.length + 1))))
      (encProd encBits encUnary) encUnary :=
    ComputableInPolyTime.unary_min' (by polytime) (hqcap.comp (by polytime))
  have hQs : ComputableInPolyTime
      (fun p : List Bool × ℕ =>
        slotSimQueries (min (universal (decodeDesc (undelimit p.1), p.1.map eBit, p.2)).1.length
          (queryCap (towerVal (p.1.length + 1)))) p.1 p.2)
      (encProd encBits encUnary) (encList encBits) :=
    computableInPolyTime_slotSimQueries.comp ((hrval.prod (by polytime)).prod (by polytime))
  have hans : ComputableInPolyTime
      (fun p : List Bool × ℕ =>
        (slotSimQueries (min (universal (decodeDesc (undelimit p.1), p.1.map eBit, p.2)).1.length
          (queryCap (towerVal (p.1.length + 1)))) p.1 p.2).map
            (slotDiagAnswer slotCap queryCap p.1 p.2))
      (encProd encBits encUnary) encBits :=
    ComputableInPolyTime.mapToBitsWithInput hQs (computableInPolyTime_slotDiagAnswer hslot hqcap)
  have hpair : ComputableInPolyTime
      (fun p : List Bool × ℕ =>
        let ans := (slotSimQueries
          (min (universal (decodeDesc (undelimit p.1), p.1.map eBit, p.2)).1.length
            (queryCap (towerVal (p.1.length + 1)))) p.1 p.2).map
              (slotDiagAnswer slotCap queryCap p.1 p.2)
        encProd encBits encBits (p.1, ans))
      (encProd encBits encUnary) encBits :=
    ComputableInPolyTime.bitsAppend (ComputableInPolyTime.delimit.comp (by polytime)) hans
  have hbody : ComputableInPolyTime
      (fun p : List Bool × ℕ =>
        let d_d := decodeDesc (undelimit (dropDelimited (dropDelimited p.1)))
        let ans := (slotSimQueries
          (min (universal (decodeDesc (undelimit p.1), p.1.map eBit, p.2)).1.length
            (queryCap (towerVal (p.1.length + 1)))) p.1 p.2).map
              (slotDiagAnswer slotCap queryCap p.1 p.2)
        !decide ((universal (d_d, (encProd encBits encBits (p.1, ans)).map eBit, p.2)).1 =
          [eBit true]))
      (encProd encBits encUnary) encBool := by polytime
  exact computableInPolyTime_diagGuard.ite hbody (.const false)

private noncomputable def slotDiagLang (slotCap queryCap : ℕ → ℕ) : Set (List Bool) :=
  {w | slotDiagTest slotCap queryCap (w, 2 ^ w.length) = true}

private theorem slotDiagLang_mem_E {slotCap queryCap : ℕ → ℕ}
    (hslot : ComputableInPolyTime slotCap encUnary encUnary)
    (hqcap : ComputableInPolyTime queryCap encUnary encUnary) :
    slotDiagLang slotCap queryCap ∈ E encBits :=
  setOf_mem_E_of_computableInPolyTime_pad (computableInPolyTime_slotDiagTest hslot hqcap)

private theorem slotDiagAnswer_eq_decide_mem {slotCap queryCap : ℕ → ℕ}
    [DecidablePred (· ∈ slotLang slotCap queryCap)]
    (hle : ∀ m > 4, queryCap (towerVal m) ≤ slotCap m)
    {e : ℕ} {q : List Bool × ℕ → List Bool} {r : List Bool → ℕ} :
    let L := tower e
    let w := diagWord e L
    r w ≤ queryCap L →
    slotSimQueries (queryCap L) w (2 ^ L) = (List.range (queryCap L)).map (fun j => q (w, j)) →
    ∀ {j : ℕ}, j < r w → (q (w, j)).length ≤ 2 ^ L →
      slotDiagAnswer slotCap queryCap w (2 ^ L) (q (w, j)) =
        decide (q (w, j) ∈ slotLang slotCap queryCap) := by
  intro L w hrw_le hQs_full j hj hylen
  unfold slotDiagAnswer
  dsimp only
  have hw_len : w.length = L := length_diagWord_tower e
  rw [hw_len]
  set y := q (w, j)
  set i := (undelimit y).length
  set x := dropDelimited y
  by_cases hfmt : y = slotWord i x
  · by_cases hxle : x.length ≤ L
    · rw [hfmt]
      simp only [beq_self_eq_true, hxle, decide_true, Bool.and_self, ↓reduceIte]
      rw [Bool.eq_iff_iff, slotLangTest_slotWord_iff (Nat.pow_le_pow_right (by norm_num) hxle),
        decide_eq_true_eq, slotWord_mem_slotLang_iff]
    · have hxgt : L < x.length := by omega
      have hxhi : x.length ≤ tower (e + 1) :=
        (show x.length ≤ y.length by rw [hfmt]; simp [slotWord]).trans hylen
      have hnot_in : y ∉ slotLang slotCap queryCap := by
        rw [hfmt, slotWord_mem_slotLang_iff]
        rintro ⟨_, hi_eq, _⟩
        have hpick := (slotPick_spec hle (x := x) (N := 2 ^ x.length)).2
          ((four_le_tower e).trans_lt hxgt)
        rw [← hi_eq, ← hfmt, towerPred_eq hxgt hxhi, towerVal_eq hxgt hxhi] at hpick
        have hle2 : 2 ^ L ≤ 2 ^ x.length := Nat.pow_le_pow_right (by norm_num) hxgt.le
        have hcap : Ladner.capPow 2 L (2 ^ x.length) = 2 ^ L := by
          simp only [Ladner.capPow, min_eq_left hle2]
        rw [hcap, hQs_full] at hpick
        exact hpick (List.mem_map.mpr ⟨j, List.mem_range.mpr (hj.trans_le hrw_le), rfl⟩)
      simp [hxle, hnot_in]
  · have hnot_in : y ∉ slotLang slotCap queryCap := fun hy => by
      have htest : slotLangTest slotCap queryCap (y, 2 ^ y.length) = true := hy
      simp only [slotLangTest, Bool.and_eq_true, beq_iff_eq] at htest
      exact hfmt htest.1.1.1
    simp [beq_eq_false_iff_ne.mpr hfmt, hnot_in]

private theorem slotSimQueries_eq_map_range {d_q : Desc} {q : List Bool × ℕ → List Bool}
    {w : List Bool} {m N : ℕ}
    (hdec_q : decodeDesc (undelimit (dropDelimited w)) = d_q)
    (hsim : ∀ j < m,
      universal (d_q, (encProd encBits encUnary (w, j)).map eBit, N) = ((q (w, j)).map eBit, true) ∧
        (q (w, j)).length ≤ N) :
    slotSimQueries m w N = (List.range m).map fun j => q (w, j) := by
  simp only [slotSimQueries, hdec_q]
  refine List.map_congr_left fun j hj => ?_
  obtain ⟨hs, hql⟩ := hsim j (List.mem_range.mp hj)
  rw [hs, map_ne_zero_map_eBit, List.take_of_length_le hql]

/-- **Core slot diagonalization:** no truth-table reduction `(r, q, d)` from `slotDiagLang` to
`slotLang` can have `r w ≤ queryCap w.length` on all sufficiently long inputs `w`. -/
private theorem not_slotDiag_reducible {slotCap queryCap : ℕ → ℕ}
    (hqcap : ComputableInPolyTime queryCap encUnary encUnary)
    (hle : ∀ m > 4, queryCap (towerVal m) ≤ slotCap m)
    {r : List Bool → ℕ} {q : List Bool × ℕ → List Bool} {d : List Bool × List Bool → Bool}
    (hr : ComputableInPolyTime r encBits encUnary)
    (hq : ComputableInPolyTime q (encProd encBits encUnary) encBits)
    (hd : ComputableInPolyTime d (encProd encBits encBits) encBool)
    {B0 : ℕ} (hrcap : ∀ w, B0 ≤ w.length → r w ≤ queryCap w.length)
    (hiff : ∀ w, w ∈ slotDiagLang slotCap queryCap ↔
      d (w, truthTableAnswers (q ⁻¹' slotLang slotCap queryCap) r w) = true) :
    False := by
  classical
  obtain ⟨d_r, cr, er, hrun_r⟩ := exists_desc_of_computableInPolyTime hr
  obtain ⟨d_q, cq_t, eq_t, hrun_q⟩ := exists_desc_of_computableInPolyTime hq
  obtain ⟨d_d, cd, ed, hrun_d⟩ := exists_desc_of_computableInPolyTime hd
  obtain ⟨cqc, dqc, hqcap_bd⟩ := hqcap.polyBounded_length.exists_le
  obtain ⟨cql, dql, hqlen⟩ := hq.polyBounded_length.exists_le
  have hqc_le (n : ℕ) : queryCap n ≤ cqc * (n + 1) ^ dqc := by
    simpa only [encUnary_apply, List.length_replicate] using hqcap_bd n
  let P (n : ℕ) : ℕ :=
    max (cr * (n + 1) ^ er)
      (max (cq_t * (2 * n + 1 + cqc * (n + 1) ^ dqc + 1) ^ eq_t)
        (max (cd * (2 * n + 1 + cqc * (n + 1) ^ dqc + 1) ^ ed)
          (cql * (2 * n + 1 + cqc * (n + 1) ^ dqc + 1) ^ dql)))
  have hP : PolynomiallyBounded P := by dsimp [P]; fun_prop
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp hP.eventually_lt_two_pow
  obtain ⟨e, heB, hdec_r, hdec_q, hdec_d⟩ := exists_diag_index d_r d_q d_d (max M B0)
  set L := tower e
  set w := diagWord e L
  have hw_len : w.length = L := length_diagWord_tower e
  have hPM : P L ≤ 2 ^ L := (hM L ((le_max_left M B0).trans (heB.trans (le_tower e)))).le
  have hrw_le : r w ≤ queryCap L := by
    simpa only [hw_len] using hrcap w (hw_len ▸ (le_max_right M B0).trans (heB.trans (le_tower e)))
  have hsim_r : universal (d_r, w.map eBit, 2 ^ L) = ((encUnary (r w)).map eBit, true) :=
    hrun_r w (2 ^ L) (by simp only [encBits_apply, hw_len]; exact (le_max_left _ _).trans hPM)
  have hsim_q (j : ℕ) (hj : j < queryCap L) :=
    sim_tt_query_bound (q := q) hw_len hrun_q hqlen
      ((le_max_left _ _).trans ((le_max_right _ _).trans hPM))
      ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hPM)))
      (hj.le.trans (hqc_le L))
  have hQs_of {m : ℕ} (hm : m ≤ queryCap L) :=
    slotSimQueries_eq_map_range hdec_q (fun j hj => hsim_q j (hj.trans_le hm))
  have hans_eq :
      (slotSimQueries (r w) w (2 ^ L)).map (slotDiagAnswer slotCap queryCap w (2 ^ L)) =
        truthTableAnswers (q ⁻¹' slotLang slotCap queryCap) r w := by
    rw [hQs_of hrw_le, List.map_map, truthTableAnswers_eq_map_range]
    refine List.map_congr_left fun j hj => ?_
    have hj' := List.mem_range.mp hj
    simpa only [Function.comp_apply, Set.mem_preimage] using
      slotDiagAnswer_eq_decide_mem hle hrw_le (hQs_of le_rfl) hj' (hsim_q j (hj'.trans_le hrw_le)).2
  have hsim_d := sim_tt_decider_bound (d := d)
    (ans := truthTableAnswers (q ⁻¹' slotLang slotCap queryCap) r w) hw_len
    (by rw [length_truthTableAnswers]; exact hrw_le.trans (hqc_le L)) hrun_d
    ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hPM)))
  have hrmin : min (universal (d_r, w.map eBit, 2 ^ L)).1.length (queryCap L) = r w := by
    rw [hsim_r]; simp only [List.length_map, encUnary_apply, List.length_replicate]
    exact min_eq_left hrw_le
  have htp1 : towerPred (L + 1) = e := (towerPred_succ_tower e).1
  have htp2 : towerVal (L + 1) = L := (towerPred_succ_tower e).2
  have hdiag : slotDiagTest slotCap queryCap (w, 2 ^ w.length) =
      !d (w, truthTableAnswers (q ⁻¹' slotLang slotCap queryCap) r w) := by
    have hdw_eq : (w == diagWord e L) = true := beq_iff_eq.mpr rfl
    simp only [slotDiagTest, hw_len, htp1, htp2, decide_true, hdw_eq, Bool.and_self, ↓reduceIte,
      hdec_r, hdec_d, hrmin, hans_eq, hsim_d, decide_eBit_eq_true]
  have hcontra := hiff w
  change slotDiagTest slotCap queryCap (w, 2 ^ w.length) = true ↔ _ at hcontra
  rw [hdiag] at hcontra
  cases hdval : d (w, truthTableAnswers (q ⁻¹' slotLang slotCap queryCap) r w) <;>
    simp [hdval] at hcontra

/-- Disjunctive reduction equivalence from `BoundedHalting` to `slotLang slotCap queryCap`. -/
private theorem boundedHalting_iff_slotLang_any {slotCap queryCap : ℕ → ℕ}
    (hle : ∀ m > 4, queryCap (towerVal m) ≤ slotCap m) (x : List Bool) :
    x ∈ BoundedHalting ↔
      (truthTableAnswers ((fun p : List Bool × ℕ => slotWord p.2 p.1) ⁻¹'
        slotLang slotCap queryCap) (fun w => slotCap w.length + 1) x).any id = true := by
  classical
  rw [truthTableAnswers_eq_map_range]
  simp only [List.any_eq_true, List.mem_map, List.mem_range, id_eq, Set.mem_preimage]
  constructor
  · intro hx
    have hpick := (slotPick_spec hle (x := x) (N := 2 ^ x.length)).1
    refine ⟨true, ⟨slotPick slotCap queryCap x (2 ^ x.length), by omega, ?_⟩, rfl⟩
    exact decide_eq_true (slotWord_mem_slotLang_iff.mpr ⟨hpick, rfl, hx⟩)
  · rintro ⟨b, ⟨i, -, hb⟩, rfl⟩
    exact (slotWord_mem_slotLang_iff.mp (of_decide_eq_true hb)).2.2

private theorem computableInPolyTime_slotWord :
    ComputableInPolyTime (fun p : List Bool × ℕ => slotWord p.2 p.1)
      (encProd encBits encUnary) encBits := by
  unfold slotWord
  exact ComputableInPolyTime.bitsAppend
    (ComputableInPolyTime.delimit.comp
      ((ComputableInPolyTime.bitsReplicate true).comp (ComputableInPolyTime.snd encBits encUnary)))
    (ComputableInPolyTime.fst encBits encUnary)

/-- **Watanabe (1987) strict `k`-truth-table completeness hierarchy on `E` and `EXP`**
[Watanabe][Watanabe1987]: for every `k : ℕ`, there exists a language `A ∈ E` that is
`≤ᵖ_{(k+1)-tt}`-complete for both `E` and `EXP`, yet is not `≤ᵖ_{k-tt}`-hard for `E` or `EXP`.
Combined with Homer–Kurtz–Royer (1993), this yields the strict chain
`≤ᵖₘ = ≤ᵖ_{1-tt} ⊊ ≤ᵖ_{2-tt} ⊊ ≤ᵖ_{3-tt} ⊊ …` for completeness on `E` and `EXP`. -/
theorem exists_mem_E_kTruthTableComplete_not_prev (k : ℕ) :
    ∃ A : Set (List Bool),
      PolyTimeKTruthTableComplete (k + 1) @E encBits A ∧
      PolyTimeKTruthTableComplete (k + 1) @EXP encBits A ∧
      ¬ PolyTimeKTruthTableHard k @E encBits A ∧
      ¬ PolyTimeKTruthTableHard k @EXP encBits A := by
  let slotCap : ℕ → ℕ := fun _ => k
  let queryCap : ℕ → ℕ := fun _ => k
  have hslot : ComputableInPolyTime slotCap encUnary encUnary := .const k
  have hqcap : ComputableInPolyTime queryCap encUnary encUnary := .const k
  have hle : ∀ m > 4, queryCap (towerVal m) ≤ slotCap m := fun _ _ => le_rfl
  let A := slotLang slotCap queryCap
  have hAE : A ∈ E encBits := slotLang_mem_E hslot hqcap
  have hBH_red : PolyTimeKTruthTableReducible (k + 1) encBits encBits BoundedHalting A :=
    ⟨fun w => slotCap w.length + 1, fun p => slotWord p.2 p.1, fun p => p.2.any id,
      ⟨.const (k + 1), computableInPolyTime_slotWord,
        ComputableInPolyTime.bitsAnyWithInput (by fun_prop) (by fun_prop), fun _ => le_rfl⟩,
      boundedHalting_iff_slotLang_any hle⟩
  have hhard_E : PolyTimeKTruthTableHard (k + 1) @E encBits A := fun _ enc L hL => by
    simpa only [one_mul] using
      (BoundedHalting.polyTimeHard_E enc L hL).polyTimeKTruthTableReducible_one.trans hBH_red
  have hhard_EXP : PolyTimeKTruthTableHard (k + 1) @EXP encBits A := fun _ enc L hL => by
    simpa only [one_mul] using
      (BoundedHalting.polyTimeHard_EXP enc L hL).polyTimeKTruthTableReducible_one.trans hBH_red
  have hnot_E : ¬ PolyTimeKTruthTableHard k @E encBits A := by
    intro hhard
    obtain ⟨r, q, d, ⟨hr, hq, hd, hrk⟩, hiff⟩ :=
      hhard encBits (slotDiagLang slotCap queryCap) (slotDiagLang_mem_E hslot hqcap)
    exact not_slotDiag_reducible hqcap hle hr hq hd (B0 := 0) (fun w _ => hrk w) hiff
  have hnot_EXP : ¬ PolyTimeKTruthTableHard k @EXP encBits A :=
    fun hhard => hnot_E fun _ enc L hL => hhard enc L (E_subset_EXP hL)
  exact ⟨A, ⟨hAE, hhard_E⟩, ⟨E_subset_EXP hAE, hhard_EXP⟩, hnot_E, hnot_EXP⟩

/-- **Watanabe (1987) separation of `≤ᵖ_{tt}`-completeness from `≤ᵖ_{btt}`-hardness on `E` and
`EXP`** [Watanabe][Watanabe1987]: there exists a language `A ∈ E` that is `≤ᵖ_{tt}`-complete for
both `E` and `EXP`, yet is not `≤ᵖ_{btt}`-hard for `E` or `EXP`. -/
theorem exists_mem_E_truthTableComplete_not_bttHard :
    ∃ A : Set (List Bool),
      PolyTimeTruthTableComplete @E encBits A ∧
      PolyTimeTruthTableComplete @EXP encBits A ∧
      ¬ PolyTimeBTTHard @E encBits A ∧
      ¬ PolyTimeBTTHard @EXP encBits A := by
  let slotCap : ℕ → ℕ := id
  let queryCap : ℕ → ℕ := id
  have hslot : ComputableInPolyTime slotCap encUnary encUnary := .id'
  have hqcap : ComputableInPolyTime queryCap encUnary encUnary := .id'
  have hle : ∀ m > 4, queryCap (towerVal m) ≤ slotCap m :=
    fun m hm => (towerVal_lt_of_four_lt hm).2.1.le
  let A := slotLang slotCap queryCap
  have hAE : A ∈ E encBits := slotLang_mem_E hslot hqcap
  have hBH_red : PolyTimeTruthTableReducible encBits encBits BoundedHalting A :=
    ⟨fun w => slotCap w.length + 1, fun p => slotWord p.2 p.1, fun p => p.2.any id,
      ⟨by fun_prop, computableInPolyTime_slotWord,
        ComputableInPolyTime.bitsAnyWithInput (by fun_prop) (by fun_prop)⟩,
      boundedHalting_iff_slotLang_any hle⟩
  have hhard_E : PolyTimeTruthTableHard @E encBits A := fun _ enc L hL =>
    (BoundedHalting.polyTimeHard_E enc L hL).polyTimeTruthTableReducible.trans hBH_red
  have hhard_EXP : PolyTimeTruthTableHard @EXP encBits A := fun _ enc L hL =>
    (BoundedHalting.polyTimeHard_EXP enc L hL).polyTimeTruthTableReducible.trans hBH_red
  have hnot_E : ¬ PolyTimeBTTHard @E encBits A := by
    intro hhard
    obtain ⟨k, r, q, d, ⟨hr, hq, hd, hrk⟩, hiff⟩ :=
      hhard encBits (slotDiagLang slotCap queryCap) (slotDiagLang_mem_E hslot hqcap)
    exact not_slotDiag_reducible hqcap hle hr hq hd (B0 := k)
      (fun w hw => (hrk w).trans hw) hiff
  have hnot_EXP : ¬ PolyTimeBTTHard @EXP encBits A :=
    fun hhard => hnot_E fun _ enc L hL => hhard enc L (E_subset_EXP hL)
  exact ⟨A, ⟨hAE, hhard_E⟩, ⟨E_subset_EXP hAE, hhard_EXP⟩, hnot_E, hnot_EXP⟩

/-! #### Adaptive Turing vs. nonadaptive truth-table separation (`≤ᵖ_{tt} ⊊ ≤ᵖ_T`) -/

/-- Address-bit query word `false :: frame (encUnary j) ++ x` revealing bit `j` of `u*(x)`. -/
private def prefWord (j : ℕ) (x : List Bool) : List Bool :=
  false :: (delimit (encUnary j) ++ x)

/-- Leaf query word `true :: u ++ x` storing `x ∈ BoundedHalting` at the hidden leaf `u*(x)`. -/
private def leafWord (u x : List Bool) : List Bool :=
  true :: (u ++ x)

private theorem leafWord_inj {u₁ u₂ x₁ x₂ : List Bool} (hu₁ : u₁.length = x₁.length)
    (hu₂ : u₂.length = x₂.length) (h : leafWord u₁ x₁ = leafWord u₂ x₂) :
    u₁ = u₂ ∧ x₁ = x₂ := by
  have htail : u₁ ++ x₁ = u₂ ++ x₂ := List.cons.inj h |>.2
  have hlen : u₁.length = u₂.length := by
    have := congrArg List.length htail
    simp only [List.length_append] at this
    omega
  exact List.append_inj htail hlen

/-- Simulate the nonadaptive query batch `(d_r, d_q)` decoded from `w` with step/count/length
budget `N`. -/
private noncomputable def turingSimBatch (w : List Bool) (N : ℕ) : List (List Bool) :=
  let d_r := decodeDesc (undelimit w)
  let rval := min (universal (d_r, w.map eBit, N)).1.length N
  slotSimQueries rval w N

@[fun_prop]
private theorem computableInPolyTime_turingSimBatch :
    ComputableInPolyTime (fun p : List Bool × ℕ => turingSimBatch p.1 p.2)
      (encProd encBits encUnary) (encList encBits) := by
  have hrval : ComputableInPolyTime
      (fun p : List Bool × ℕ =>
        min (universal (decodeDesc (undelimit p.1), p.1.map eBit, p.2)).1.length p.2)
      (encProd encBits encUnary) encUnary :=
    ComputableInPolyTime.unary_min' (by polytime) (by polytime)
  exact computableInPolyTime_slotSimQueries.comp ((hrval.prod (by polytime)).prod (by polytime))

/-- Pick the first `x.length`-bit address `u = lowBits x.length p` (`p ≤ Qs.length`) whose leaf
word `leafWord u x` is absent from `Qs`. -/
private def turingPickFromQs (Qs : List (List Bool)) (x : List Bool) : List Bool :=
  let pstar := ((List.range (Qs.length + 1)).find? fun p =>
    decide (leafWord (lowBits x.length p) x ∉ Qs)).getD 0
  lowBits x.length pstar

@[fun_prop]
private theorem computableInPolyTime_turingPickFromQs :
    ComputableInPolyTime (fun p : List (List Bool) × List Bool => turingPickFromQs p.1 p.2)
      (encProd (encList encBits) encBits) encBits := by
  have hlow : ComputableInPolyTime
      (fun q : (List (List Bool) × List Bool) × ℕ => lowBits q.1.2.length q.2)
      (encProd (encProd (encList encBits) encBits) encUnary) encBits :=
    ComputableInPolyTime.bitsLow (by fun_prop)
      (ComputableInPolyTime.unary_to_binary.comp (by fun_prop))
  have hleaf : ComputableInPolyTime
      (fun q : (List (List Bool) × List Bool) × ℕ => leafWord (lowBits q.1.2.length q.2) q.1.2)
      (encProd (encProd (encList encBits) encBits) encUnary) encBits := by
    unfold leafWord
    exact ComputableInPolyTime.bitsCons (.const true)
      (ComputableInPolyTime.bitsAppend hlow (by fun_prop))
  have hpstar : ComputableInPolyTime
      (fun p : List (List Bool) × List Bool =>
        ((List.range (p.1.length + 1)).find? fun idx =>
          decide (leafWord (lowBits p.2.length idx) p.2 ∉ p.1)).getD 0)
      (encProd (encList encBits) encBits) encUnary := by polytime
  exact ComputableInPolyTime.bitsLow (by fun_prop)
    (ComputableInPolyTime.unary_to_binary.comp hpstar)

private theorem length_turingPickFromQs (Qs : List (List Bool)) (x : List Bool) :
    (turingPickFromQs Qs x).length = x.length := by
  simp [turingPickFromQs, length_lowBits]

/-- Pigeonhole on `lowBits`: whenever `Qs.length + 1 ≤ 2 ^ x.length`, `turingPickFromQs Qs x`
gives a length-`x.length` address whose leaf word avoids `Qs`. -/
private theorem leafWord_turingPickFromQs_notMem {Qs : List (List Bool)} {x : List Bool}
    (hQs : Qs.length + 1 ≤ 2 ^ x.length) :
    leafWord (turingPickFromQs Qs x) x ∉ Qs := by
  have hex : ∃ p ∈ List.range (Qs.length + 1),
      decide (leafWord (lowBits x.length p) x ∉ Qs) = true := by
    by_contra hall
    push Not at hall
    have hmem : ∀ p ∈ Finset.range (Qs.length + 1),
        leafWord (lowBits x.length p) x ∈ Qs.toFinset := by
      intro p hp
      have h1 := hall p (List.mem_range.mpr (Finset.mem_range.mp hp))
      refine List.mem_toFinset.mpr ?_
      by_contra hnot
      exact h1 (decide_eq_true hnot)
    have hinj : Set.InjOn (fun p => leafWord (lowBits x.length p) x)
        (Finset.range (Qs.length + 1) : Set ℕ) := by
      intro a ha b hb h
      have ha' : a < 2 ^ x.length := (Finset.mem_range.mp ha).trans_le hQs
      have hb' : b < 2 ^ x.length := (Finset.mem_range.mp hb).trans_le hQs
      have hu := (leafWord_inj (length_lowBits x.length a) (length_lowBits x.length b) h).1
      exact lowBits_injective_of_lt ha' hb' hu
    have hcard : Qs.length + 1 ≤ Qs.toFinset.card := by
      calc Qs.length + 1
          = (Finset.range (Qs.length + 1)).card := (Finset.card_range _).symm
        _ = ((Finset.range (Qs.length + 1)).image
              fun p => leafWord (lowBits x.length p) x).card :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ Qs.toFinset.card := Finset.card_le_card fun z hz => by
            obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hz
            exact hmem p hp
    have hle := List.toFinset_card_le Qs
    omega
  have hsome : ((List.range (Qs.length + 1)).find? fun p =>
      decide (leafWord (lowBits x.length p) x ∉ Qs)).isSome = true := List.find?_isSome.mpr hex
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp hsome
  simp only [turingPickFromQs, hp, Option.getD_some]
  exact of_decide_eq_true
    (List.find?_some (p := fun p => decide (leafWord (lowBits x.length p) x ∉ Qs)) hp)

/-- Hidden address `u*(x)` of length `x.length` computed from `(x, N)`. -/
private noncomputable def turingPick (x : List Bool) (N : ℕ) : List Bool :=
  if x.length ≤ 4 then List.replicate x.length false
  else
    let e := towerPred x.length
    let Le := towerVal x.length
    let we := diagWord e Le
    let Ne := Ladner.capPow 2 Le N
    turingPickFromQs (turingSimBatch we Ne) x

@[fun_prop]
private theorem computableInPolyTime_turingPick :
    ComputableInPolyTime (fun p : List Bool × ℕ => turingPick p.1 p.2)
      (encProd encBits encUnary) encBits := by
  have hthen : ComputableInPolyTime (fun p : List Bool × ℕ => List.replicate p.1.length false)
      (encProd encBits encUnary) encBits :=
    (ComputableInPolyTime.bitsReplicate false).comp (by polytime)
  have helse : ComputableInPolyTime
      (fun p : List Bool × ℕ =>
        turingPickFromQs
          (turingSimBatch (diagWord (towerPred p.1.length) (towerVal p.1.length))
            (Ladner.capPow 2 (towerVal p.1.length) p.2))
          p.1)
      (encProd encBits encUnary) encBits := by polytime
  simpa only [turingPick, decide_eq_true_eq] using
    (by polytime : ComputableInPolyTime (fun p : List Bool × ℕ => decide (p.1.length ≤ 4))
      (encProd encBits encUnary) encBool).ite hthen helse

private theorem length_turingPick (x : List Bool) (N : ℕ) : (turingPick x N).length = x.length := by
  unfold turingPick
  split_ifs
  · simp
  · exact length_turingPickFromQs _ x

private theorem turingPick_eq_of_two_pow_le {x : List Bool} {N : ℕ} (hN : 2 ^ x.length ≤ N) :
    turingPick x N = turingPick x (2 ^ x.length) := by
  by_cases hx : x.length ≤ 4
  · simp [turingPick, hx]
  · simp only [turingPick, hx, ↓reduceIte,
      capPow_towerVal_eq_of_two_pow_le (by omega : 4 < x.length) hN,
      capPow_towerVal_eq_of_two_pow_le (by omega : 4 < x.length) le_rfl]

/-- `false :: rest` branch of `turingLangTest`. -/
private noncomputable def turingLangTestFalse (rest : List Bool) (N : ℕ) : Bool :=
  let j := (undelimit rest).length
  let x := dropDelimited rest
  if (rest == delimit (encUnary j) ++ x) && decide (j < x.length) then
    (turingPick x N).getD j false
  else false

/-- `true :: rest` branch of `turingLangTest`. -/
private noncomputable def turingLangTestTrue (rest : List Bool) (N : ℕ) : Bool :=
  if rest.length % 2 == 0 then
    let m := rest.length / 2
    let u := rest.take m
    let x := rest.drop m
    (u == turingPick x N) &&
      decide (BoundedComputation.cappedRun (x, N) = ([eBit true], true))
  else false

/-- Decider for the adaptive-complete target language `turingLang ∈ E encBits`. -/
private noncomputable def turingLangTest (p : List Bool × ℕ) : Bool :=
  match p.1 with
  | [] => false
  | false :: rest => turingLangTestFalse rest p.2
  | true :: rest => turingLangTestTrue rest p.2

@[fun_prop]
private theorem computableInPolyTime_turingLangTestFalse :
    ComputableInPolyTime (fun p : List Bool × ℕ => turingLangTestFalse p.1 p.2)
      (encProd encBits encUnary) encBool := by
  have hfmt : ComputableInPolyTime
      (fun p : List Bool × ℕ => delimit (encUnary (undelimit p.1).length) ++ dropDelimited p.1)
      (encProd encBits encUnary) encBits :=
    ComputableInPolyTime.bitsAppend
      (ComputableInPolyTime.delimit.comp
        ((ComputableInPolyTime.bitsReplicate true).comp (by polytime)))
      (by polytime)
  have hbit : ComputableInPolyTime
      (fun p : List Bool × ℕ =>
        (turingPick (dropDelimited p.1) p.2).getD (undelimit p.1).length false)
      (encProd encBits encUnary) encBool := by
    simpa only [List.getD_eq_getElem?_getD] using
      (by polytime : ComputableInPolyTime
        (fun p : List Bool × ℕ =>
          (turingPick (dropDelimited p.1) p.2)[(undelimit p.1).length]?.getD false)
        (encProd encBits encUnary) encBool)
  unfold turingLangTestFalse
  polytime

@[fun_prop]
private theorem computableInPolyTime_turingLangTestTrue :
    ComputableInPolyTime (fun p : List Bool × ℕ => turingLangTestTrue p.1 p.2)
      (encProd encBits encUnary) encBool := by
  have hm : ComputableInPolyTime (fun p : List Bool × ℕ => p.1.length / 2)
      (encProd encBits encUnary) encUnary :=
    (ComputableInPolyTime.unary_div_const 2).comp (by polytime)
  have hu : ComputableInPolyTime (fun p : List Bool × ℕ => p.1.take (p.1.length / 2))
      (encProd encBits encUnary) encBits :=
    ComputableInPolyTime.bitsTakeWithInput (by polytime) hm
  have hx : ComputableInPolyTime (fun p : List Bool × ℕ => p.1.drop (p.1.length / 2))
      (encProd encBits encUnary) encBits :=
    ComputableInPolyTime.bitsDropWithInput (by polytime) hm
  have hmod : ComputableInPolyTime (fun p : List Bool × ℕ => p.1.length % 2)
      (encProd encBits encUnary) encUnary :=
    ComputableInPolyTime.unary_mod' (by polytime) (.const 2)
  have hcond := ComputableInPolyTime.unary_beq hmod (.const 0)
  have hbody : ComputableInPolyTime
      (fun p : List Bool × ℕ =>
        (p.1.take (p.1.length / 2) == turingPick (p.1.drop (p.1.length / 2)) p.2) &&
          decide (BoundedComputation.cappedRun (p.1.drop (p.1.length / 2), p.2) =
            ([eBit true], true)))
      (encProd encBits encUnary) encBool := by polytime
  exact hcond.ite hbody (.const false)

@[fun_prop]
private theorem computableInPolyTime_turingLangTest :
    ComputableInPolyTime turingLangTest (encProd encBits encUnary) encBool := by
  have hfull : ComputableInPolyTime
      (fun p : List Bool × ℕ =>
        if p.1.isEmpty then false
        else if p.1.headD false then turingLangTestTrue p.1.tail p.2
        else turingLangTestFalse p.1.tail p.2)
      (encProd encBits encUnary) encBool := by polytime
  convert hfull using 1
  funext ⟨y, N⟩
  cases y with
  | nil => rfl
  | cons b rest => cases b <;> rfl

private noncomputable def turingLang : Set (List Bool) :=
  {y | turingLangTest (y, 2 ^ y.length) = true}

private theorem turingLang_mem_E : turingLang ∈ E encBits :=
  setOf_mem_E_of_computableInPolyTime_pad computableInPolyTime_turingLangTest

private theorem turingLangTest_prefWord_iff {j : ℕ} {x : List Bool} {N : ℕ}
    (hj : j < x.length) (hN : 2 ^ x.length ≤ N) :
    turingLangTest (prefWord j x, N) = true ↔
      (turingPick x (2 ^ x.length)).getD j false = true := by
  have huf : (undelimit (delimit (encUnary j) ++ x)).length = j := by
    simp [undelimit_delimit_append]
  have hdf : dropDelimited (delimit (encUnary j) ++ x) = x := by
    simp [dropDelimited_delimit_append]
  simp only [turingLangTest, turingLangTestFalse, prefWord, huf, hdf, beq_self_eq_true, hj,
    decide_true, Bool.and_self, ↓reduceIte, turingPick_eq_of_two_pow_le hN]

private theorem prefWord_mem_turingLang_iff {j : ℕ} {x : List Bool} (hj : j < x.length) :
    prefWord j x ∈ turingLang ↔ (turingPick x (2 ^ x.length)).getD j false = true := by
  have hlen : x.length ≤ (prefWord j x).length := by simp [prefWord]; omega
  exact turingLangTest_prefWord_iff hj (Nat.pow_le_pow_right (by norm_num) hlen)

private theorem turingLangTest_leafWord_iff {u x : List Bool} {N : ℕ}
    (hu : u.length = x.length) (hN : 2 ^ x.length ≤ N) :
    turingLangTest (leafWord u x, N) = true ↔
      u = turingPick x (2 ^ x.length) ∧ x ∈ BoundedHalting := by
  have hlen : (u ++ x).length = 2 * x.length := by simp [hu]; omega
  have hmod : (u ++ x).length % 2 = 0 := by omega
  have hdiv : (u ++ x).length / 2 = x.length := by omega
  have htake : (u ++ x).take x.length = u := by rw [← hu]; exact List.take_left' rfl
  have hdrop : (u ++ x).drop x.length = x := by rw [← hu]; exact List.drop_left' rfl
  have hcap : BoundedComputation.cappedRun (x, N) = BoundedComputation.run x :=
    BoundedComputation.cappedRun_eq_run x N
      ((BoundedComputation.binaryValue_clockOf_lt x).le.trans hN)
  simp only [turingLangTest, turingLangTestTrue, leafWord, hmod, beq_self_eq_true, ↓reduceIte,
    hdiv, htake, hdrop, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    turingPick_eq_of_two_pow_le hN, hcap, BoundedHalting.mem_iff]

private theorem leafWord_mem_turingLang_iff {u x : List Bool} (hu : u.length = x.length) :
    leafWord u x ∈ turingLang ↔ u = turingPick x (2 ^ x.length) ∧ x ∈ BoundedHalting := by
  have hlen : x.length ≤ (leafWord u x).length := by simp [leafWord]; omega
  exact turingLangTest_leafWord_iff hu (Nat.pow_le_pow_right (by norm_num) hlen)

/-- **Two-round adaptive Turing reduction `BoundedHalting ≤ᵖ_T turingLang`:**
Round 1 queries `[prefWord 0 x, …, prefWord (|x| - 1) x]` to recover the hidden address `u*(x)`;
Round 2 queries `leafWord u*(x) x` to decide `x ∈ BoundedHalting`. -/
private theorem boundedHalting_polyTimeTuringReducible_turingLang :
    PolyTimeTuringReducible encBits encBits BoundedHalting turingLang := by
  classical
  rw [polyTimeTuringReducible_bits_iff_mem_PWithOracle]
  have hbatch : ComputableInPolyTime
      (fun x : List Bool => (List.range x.length).map fun j => prefWord j x)
      encBits (encList encBits) := by
    refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp (by fun_prop)) ?_
    unfold prefWord
    exact ComputableInPolyTime.bitsCons (.const false)
      (ComputableInPolyTime.bitsAppend
        (ComputableInPolyTime.delimit.comp
          ((ComputableInPolyTime.bitsReplicate true).comp (by fun_prop)))
        (by fun_prop))
  have hround1 : ComputableInPolyTimeWithOracle turingLang
      (fun x : List Bool => ((List.range x.length).map fun j => prefWord j x).map
        fun w => decide (w ∈ turingLang))
      encBits encBits :=
    (computableInPolyTimeWithOracle_map_mem turingLang).preprocess hbatch
  have hleaf_poly : ComputableInPolyTime (fun p : List Bool × List Bool => leafWord p.2 p.1)
      (encProd encBits encBits) encBits := by
    unfold leafWord
    exact ComputableInPolyTime.bitsCons (.const true)
      (ComputableInPolyTime.bitsAppend (by fun_prop) (by fun_prop))
  have hround2 : ComputableInPolyTimeWithOracle turingLang
      (fun p : List Bool × List Bool => decide (leafWord p.2 p.1 ∈ turingLang))
      (encProd encBits encBits) encBool :=
    (computableInPolyTimeWithOracle_mem turingLang).preprocess hleaf_poly
  obtain ⟨prog1, hprog1, hprog1_eq⟩ := hround1
  obtain ⟨prog2, hprog2, hprog2_eq⟩ := hround2
  have hcomp : ComputableInPolyTimeWithOracle turingLang
      (fun x : List Bool =>
        let u := ((List.range x.length).map fun j => prefWord j x).map
          fun w => decide (w ∈ turingLang)
        decide (leafWord u x ∈ turingLang))
      encBits encBool := by
    refine ⟨fun x => do let u ← prog1 x; prog2 (x, u), hprog1.bind_with hprog2, fun x => ?_⟩
    · simp only [OracleComp.interpret_bind, hprog1_eq, hprog2_eq]
      rfl
  refine ⟨_, hcomp, fun x => ?_⟩
  have hu_eq : (((List.range x.length).map fun j => prefWord j x).map
      fun w => decide (w ∈ turingLang)) = turingPick x (2 ^ x.length) := by
    rw [List.map_map]
    refine List.ext_getElem (by simp [length_turingPick]) fun j hj1 hj2 => ?_
    simp only [List.length_map, List.length_range] at hj1
    simp only [List.getElem_map, List.getElem_range, Function.comp_apply]
    have hbit : decide (prefWord j x ∈ turingLang) =
        (turingPick x (2 ^ x.length)).getD j false :=
      Bool.eq_iff_iff.mpr ((decide_eq_true_iff).trans (prefWord_mem_turingLang_iff hj1))
    rw [hbit, List.getD_eq_getElem _ _ hj2]
  dsimp only
  rw [hu_eq, decide_eq_true_iff, leafWord_mem_turingLang_iff (length_turingPick x _)]
  simp

/-- `false :: rest` branch of `turingDiagAnswer`. -/
private noncomputable def turingDiagAnswerFalse (w : List Bool) (N : ℕ) (Qs : List (List Bool))
    (y : List Bool) : Bool :=
  let rest := y.tail
  let j := (undelimit rest).length
  let x := dropDelimited rest
  if (rest == delimit (encUnary j) ++ x) && decide (j < x.length) then
    if x.length ≤ w.length then turingLangTest (y, N)
    else (turingPickFromQs Qs x).getD j false
  else false

/-- `true :: rest` branch of `turingDiagAnswer`. -/
private noncomputable def turingDiagAnswerTrue (w : List Bool) (N : ℕ) (y : List Bool) : Bool :=
  let rest := y.tail
  if rest.length % 2 == 0 then
    let m := rest.length / 2
    let x := rest.drop m
    if x.length ≤ w.length then turingLangTest (y, N) else false
  else false

/-- Answer one query `y` inside `turingDiagTest` given `(w, N)` and the simulated batch `Qs`. -/
private noncomputable def turingDiagAnswer (w : List Bool) (N : ℕ) (Qs : List (List Bool))
    (y : List Bool) : Bool :=
  if y.isEmpty then false
  else if y.headD false then turingDiagAnswerTrue w N y
  else turingDiagAnswerFalse w N Qs y

/-- Private input record `(word, budget, batch, query)` shared by `turingDiagAnswerFalse`,
`turingDiagAnswerTrue`, and `turingDiagAnswer`. -/
private structure TuringDiagAnswerIn where
  /-- Encoded diagonalization word `w`. -/
  word : List Bool
  /-- Unary step/time budget `N`. -/
  budget : ℕ
  /-- Simulated query batch `Qs`. -/
  batch : List (List Bool)
  /-- Individual query `y` being answered. -/
  query : List Bool

/-- Private flattened right-nested `encProd` encoding of `TuringDiagAnswerIn` (`word` via `encBits`,
`budget` in unary `encUnary`, `batch` via `encList encBits`, `query` via `encBits`); purely private
helper layout (no public encoded words change). -/
private enc_structure encTuringDiagAnswerIn : TuringDiagAnswerIn where
  word : encBits,
  budget : encUnary,
  batch : (encList encBits),
  query : encBits

@[fun_prop]
private theorem computableInPolyTime_turingDiagAnswerFalse :
    ComputableInPolyTime
      (fun q : TuringDiagAnswerIn =>
        turingDiagAnswerFalse q.word q.budget q.batch q.query)
      encTuringDiagAnswerIn encBool := by
  have hfmt : ComputableInPolyTime
      (fun q : TuringDiagAnswerIn =>
        delimit (encUnary (undelimit q.query.tail).length) ++ dropDelimited q.query.tail)
      encTuringDiagAnswerIn encBits :=
    ComputableInPolyTime.bitsAppend
      (ComputableInPolyTime.delimit.comp
        ((ComputableInPolyTime.bitsReplicate true).comp (by polytime)))
      (by polytime)
  have hbit : ComputableInPolyTime
      (fun q : TuringDiagAnswerIn =>
        (turingPickFromQs q.batch (dropDelimited q.query.tail)).getD
          (undelimit q.query.tail).length false)
      encTuringDiagAnswerIn encBool := by
    simpa only [List.getD_eq_getElem?_getD] using
      (by polytime : ComputableInPolyTime
        (fun q : TuringDiagAnswerIn =>
          (turingPickFromQs q.batch (dropDelimited q.query.tail))[(undelimit
            q.query.tail).length]?.getD false)
        encTuringDiagAnswerIn encBool)
  have hinner : ComputableInPolyTime
      (fun q : TuringDiagAnswerIn =>
        if (dropDelimited q.query.tail).length ≤ q.word.length then
          turingLangTest (q.query, q.budget)
        else (turingPickFromQs q.batch (dropDelimited q.query.tail)).getD
          (undelimit q.query.tail).length false)
      encTuringDiagAnswerIn encBool := by polytime
  unfold turingDiagAnswerFalse
  polytime

@[fun_prop]
private theorem computableInPolyTime_turingDiagAnswerTrue :
    ComputableInPolyTime
      (fun q : TuringDiagAnswerIn => turingDiagAnswerTrue q.word q.budget q.query)
      encTuringDiagAnswerIn encBool := by
  have hm : ComputableInPolyTime
      (fun q : TuringDiagAnswerIn => q.query.tail.length / 2)
      encTuringDiagAnswerIn encUnary :=
    (ComputableInPolyTime.unary_div_const 2).comp (by polytime)
  have hx : ComputableInPolyTime
      (fun q : TuringDiagAnswerIn => q.query.tail.drop (q.query.tail.length / 2))
      encTuringDiagAnswerIn encBits :=
    ComputableInPolyTime.bitsDropWithInput (by polytime) hm
  have hmod : ComputableInPolyTime
      (fun q : TuringDiagAnswerIn => q.query.tail.length % 2)
      encTuringDiagAnswerIn encUnary :=
    ComputableInPolyTime.unary_mod' (by polytime) (.const 2)
  have hcond := ComputableInPolyTime.unary_beq hmod (.const 0)
  have hinner : ComputableInPolyTime
      (fun q : TuringDiagAnswerIn =>
        if (q.query.tail.drop (q.query.tail.length / 2)).length ≤ q.word.length then
          turingLangTest (q.query, q.budget)
        else false) encTuringDiagAnswerIn encBool := by polytime
  exact hcond.ite hinner (.const false)

private theorem computableInPolyTime_turingDiagAnswer :
    ComputableInPolyTime
      (fun q : TuringDiagAnswerIn =>
        turingDiagAnswer q.word q.budget q.batch q.query)
      encTuringDiagAnswerIn encBool := by
  unfold turingDiagAnswer
  polytime

/-- Decider for the diagonal language `turingDiagLang ∈ E encBits` defeating every `≤ᵖ_{tt}`
reduction to `turingLang`. -/
private noncomputable def turingDiagTest (p : List Bool × ℕ) : Bool :=
  let w := p.1
  let N := p.2
  let e := towerPred (w.length + 1)
  let L := towerVal (w.length + 1)
  if decide (L = w.length) && (w == diagWord e L) then
    let d_d := decodeDesc (undelimit (dropDelimited (dropDelimited w)))
    let Qs := turingSimBatch w N
    let ans := Qs.map (turingDiagAnswer w N Qs)
    !decide ((universal (d_d, (encProd encBits encBits (w, ans)).map eBit, N)).1 = [eBit true])
  else false

private theorem computableInPolyTime_turingDiagTest :
    ComputableInPolyTime turingDiagTest (encProd encBits encUnary) encBool := by
  have hans : ComputableInPolyTime
      (fun p : List Bool × ℕ =>
        (turingSimBatch p.1 p.2).map (turingDiagAnswer p.1 p.2 (turingSimBatch p.1 p.2)))
      (encProd encBits encUnary) encBits :=
    ComputableInPolyTime.mapToBitsWithInput computableInPolyTime_turingSimBatch
      (computableInPolyTime_turingDiagAnswer.comp
        (by polytime : ComputableInPolyTime
          (fun q : (List Bool × ℕ) × List Bool =>
            (⟨q.1.1, q.1.2, turingSimBatch q.1.1 q.1.2, q.2⟩ : TuringDiagAnswerIn))
          (encProd (encProd encBits encUnary) encBits) encTuringDiagAnswerIn))
  have hpair : ComputableInPolyTime
      (fun p : List Bool × ℕ =>
        encProd encBits encBits
          (p.1, (turingSimBatch p.1 p.2).map (turingDiagAnswer p.1 p.2 (turingSimBatch p.1 p.2))))
      (encProd encBits encUnary) encBits :=
    ComputableInPolyTime.bitsAppend (ComputableInPolyTime.delimit.comp (by polytime)) hans
  have hbody : ComputableInPolyTime
      (fun p : List Bool × ℕ =>
        let d_d := decodeDesc (undelimit (dropDelimited (dropDelimited p.1)))
        let Qs := turingSimBatch p.1 p.2
        !decide ((universal (d_d,
          (encProd encBits encBits (p.1, Qs.map (turingDiagAnswer p.1 p.2 Qs))).map eBit,
          p.2)).1 = [eBit true]))
      (encProd encBits encUnary) encBool := by polytime
  exact computableInPolyTime_diagGuard.ite hbody (.const false)

private noncomputable def turingDiagLang : Set (List Bool) :=
  {w | turingDiagTest (w, 2 ^ w.length) = true}

private theorem turingDiagLang_mem_E : turingDiagLang ∈ E encBits :=
  setOf_mem_E_of_computableInPolyTime_pad computableInPolyTime_turingDiagTest

private theorem turingPick_eq_turingPickFromQs_of_tower_bracket {e : ℕ} {x : List Bool}
    (hxgt : tower e < x.length) (hxhi : x.length ≤ tower (e + 1)) :
    turingPick x (2 ^ x.length) =
      turingPickFromQs (turingSimBatch (diagWord e (tower e)) (2 ^ tower e)) x := by
  have hx4 : ¬ x.length ≤ 4 := by
    have := four_le_tower e
    omega
  have hle : 2 ^ tower e ≤ 2 ^ x.length := Nat.pow_le_pow_right (by norm_num) hxgt.le
  have hcap : Ladner.capPow 2 (tower e) (2 ^ x.length) = 2 ^ tower e := by
    simp only [Ladner.capPow, min_eq_left hle]
  simp only [turingPick, hx4, ↓reduceIte, towerPred_eq hxgt hxhi, towerVal_eq hxgt hxhi, hcap]

private theorem turingDiagAnswer_pref_eq [DecidablePred (· ∈ turingLang)]
    {e : ℕ} {rest : List Bool}
    (hylen : (false :: rest).length ≤ 2 ^ tower e) :
    turingDiagAnswer (diagWord e (tower e)) (2 ^ tower e)
        (turingSimBatch (diagWord e (tower e)) (2 ^ tower e)) (false :: rest) =
      decide (false :: rest ∈ turingLang) := by
  set L := tower e
  set w := diagWord e L
  have hw_len : w.length = L := length_diagWord_tower e
  change turingDiagAnswerFalse w (2 ^ L) (turingSimBatch w (2 ^ L)) (false :: rest) = _
  unfold turingDiagAnswerFalse
  dsimp only [List.tail_cons]
  rw [hw_len]
  set idx := (undelimit rest).length
  set x := dropDelimited rest
  by_cases hcond : ((rest == delimit (encUnary idx) ++ x) && decide (idx < x.length)) = true
  · have hfmt : rest = delimit (encUnary idx) ++ x :=
      beq_iff_eq.mp ((Bool.and_eq_true _ _).mp hcond).1
    have hidx : idx < x.length := of_decide_eq_true ((Bool.and_eq_true _ _).mp hcond).2
    have hy_eq : false :: rest = prefWord idx x := by simp [prefWord, hfmt]
    simp only [hcond, ↓reduceIte]
    by_cases hxle : x.length ≤ L
    · simp only [hxle, ↓reduceIte, hy_eq]
      rw [Bool.eq_iff_iff,
        turingLangTest_prefWord_iff hidx (Nat.pow_le_pow_right (by norm_num) hxle),
        decide_eq_true_eq, prefWord_mem_turingLang_iff hidx]
    · simp only [hxle, ↓reduceIte, hy_eq]
      have hxhi : x.length ≤ tower (e + 1) :=
        (show x.length ≤ (prefWord idx x).length by simp [prefWord]; omega).trans
          (hy_eq ▸ hylen)
      rw [Bool.eq_iff_iff, decide_eq_true_eq, prefWord_mem_turingLang_iff hidx,
        turingPick_eq_turingPickFromQs_of_tower_bracket (by omega) hxhi]
  · have hcf : ((rest == delimit (encUnary idx) ++ x) && decide (idx < x.length)) = false :=
      Bool.eq_false_iff.mpr hcond
    have hnot : false :: rest ∉ turingLang := by
      intro h
      change turingLangTestFalse rest (2 ^ (false :: rest).length) = true at h
      simp only [turingLangTestFalse] at h
      change (if ((rest == delimit (encUnary idx) ++ x) &&
          decide (idx < x.length)) = true then _ else false) = true at h
      rw [hcf] at h
      exact Bool.false_ne_true h
    simp only [hcf, Bool.false_eq_true, ↓reduceIte, decide_eq_false hnot]

private theorem turingDiagAnswer_leaf_eq [DecidablePred (· ∈ turingLang)]
    {e : ℕ} {rest : List Bool}
    (hylen : (true :: rest).length ≤ 2 ^ tower e)
    (hmemQ : true :: rest ∈ turingSimBatch (diagWord e (tower e)) (2 ^ tower e))
    (hQlen : (turingSimBatch (diagWord e (tower e)) (2 ^ tower e)).length ≤ 2 ^ tower e) :
    turingDiagAnswer (diagWord e (tower e)) (2 ^ tower e)
        (turingSimBatch (diagWord e (tower e)) (2 ^ tower e)) (true :: rest) =
      decide (true :: rest ∈ turingLang) := by
  set L := tower e
  set w := diagWord e L
  have hw_len : w.length = L := length_diagWord_tower e
  change turingDiagAnswerTrue w (2 ^ L) (true :: rest) = _
  unfold turingDiagAnswerTrue
  dsimp only [List.tail_cons]
  rw [hw_len]
  by_cases hmod : (rest.length % 2 == 0) = true
  · simp only [hmod, ↓reduceIte]
    set m := rest.length / 2
    set u := rest.take m
    set x := rest.drop m
    have hmod0 : rest.length % 2 = 0 := beq_iff_eq.mp hmod
    have hu_len : u.length = m := by simp only [u, List.length_take]; omega
    have hx_len : x.length = m := by simp only [x, List.length_drop]; omega
    have hux_len : u.length = x.length := hu_len.trans hx_len.symm
    have hy_eq : true :: rest = leafWord u x := by simp [leafWord, u, x]
    by_cases hxle : x.length ≤ L
    · simp only [hxle, ↓reduceIte, hy_eq]
      rw [Bool.eq_iff_iff,
        turingLangTest_leafWord_iff hux_len (Nat.pow_le_pow_right (by norm_num) hxle),
        decide_eq_true_eq, leafWord_mem_turingLang_iff hux_len]
    · simp only [hxle, ↓reduceIte, hy_eq]
      have hxgt : L < x.length := by omega
      have hxhi : x.length ≤ tower (e + 1) :=
        (show x.length ≤ (leafWord u x).length by simp [leafWord]; omega).trans
          (hy_eq ▸ hylen)
      have hQs_bd : (turingSimBatch w (2 ^ L)).length + 1 ≤ 2 ^ x.length := by
        have h2L : 2 ^ L + 1 ≤ 2 ^ (L + 1) := by
          rw [pow_succ]
          have hpos : 1 ≤ 2 ^ L := Nat.one_le_two_pow
          omega
        exact (Nat.add_le_add_right hQlen 1).trans
          (h2L.trans (Nat.pow_le_pow_right (by norm_num) hxgt))
      have hnot_in : leafWord u x ∉ turingLang := by
        rw [leafWord_mem_turingLang_iff hux_len,
          turingPick_eq_turingPickFromQs_of_tower_bracket hxgt hxhi]
        rintro ⟨hu_eq, _⟩
        exact leafWord_turingPickFromQs_notMem hQs_bd (hu_eq ▸ hy_eq ▸ hmemQ)
      rw [decide_eq_false hnot_in]
  · have hmf : (rest.length % 2 == 0) = false := Bool.eq_false_iff.mpr hmod
    have hnot : true :: rest ∉ turingLang := by
      intro h
      change turingLangTestTrue rest (2 ^ (true :: rest).length) = true at h
      simp only [turingLangTestTrue, hmf] at h
      exact Bool.false_ne_true h
    simp only [hmf, Bool.false_eq_true, ↓reduceIte, decide_eq_false hnot]

private theorem turingDiagAnswer_eq_decide_mem [DecidablePred (· ∈ turingLang)]
    {e : ℕ} {y : List Bool}
    (hylen : y.length ≤ 2 ^ tower e)
    (hmemQ : y ∈ turingSimBatch (diagWord e (tower e)) (2 ^ tower e))
    (hQlen : (turingSimBatch (diagWord e (tower e)) (2 ^ tower e)).length ≤ 2 ^ tower e) :
    turingDiagAnswer (diagWord e (tower e)) (2 ^ tower e)
        (turingSimBatch (diagWord e (tower e)) (2 ^ tower e)) y =
      decide (y ∈ turingLang) := by
  cases y with
  | nil =>
    have hnot : ([] : List Bool) ∉ turingLang := fun h => by
      change turingLangTest ([], 2 ^ 0) = true at h
      simp [turingLangTest] at h
    simp [turingDiagAnswer, hnot]
  | cons b rest =>
    cases b
    · exact turingDiagAnswer_pref_eq hylen
    · exact turingDiagAnswer_leaf_eq hylen hmemQ hQlen

private theorem turingDiag_answers_eq {e : ℕ} {d_r d_q : Desc}
    {r : List Bool → ℕ} {q : List Bool × ℕ → List Bool} :
    let L := tower e
    let w := diagWord e L
    decodeDesc (undelimit w) = d_r →
    decodeDesc (undelimit (dropDelimited w)) = d_q →
    r w ≤ 2 ^ L →
    universal (d_r, w.map eBit, 2 ^ L) = ((encUnary (r w)).map eBit, true) →
    (∀ j < r w, universal (d_q, (encProd encBits encUnary (w, j)).map eBit, 2 ^ L) =
      ((q (w, j)).map eBit, true) ∧ (q (w, j)).length ≤ 2 ^ L) →
    (turingSimBatch w (2 ^ L)).map (turingDiagAnswer w (2 ^ L) (turingSimBatch w (2 ^ L))) =
      truthTableAnswers (q ⁻¹' turingLang) r w := by
  classical
  intro L w hdec_r hdec_q hrw_le hsim_r hsim_q
  have hQs_eq : turingSimBatch w (2 ^ L) = (List.range (r w)).map fun j => q (w, j) := by
    have hmin : min (universal (d_r, w.map eBit, 2 ^ L)).1.length (2 ^ L) = r w := by
      rw [hsim_r]
      simp only [List.length_map, encUnary_apply, List.length_replicate]
      exact min_eq_left hrw_le
    simp only [turingSimBatch, hdec_r, hmin]
    exact slotSimQueries_eq_map_range hdec_q hsim_q
  conv_lhs => arg 2; rw [hQs_eq]
  rw [List.map_map, truthTableAnswers_eq_map_range]
  refine List.map_congr_left fun j hj => ?_
  have hj' := List.mem_range.mp hj
  simpa only [Function.comp_apply, Set.mem_preimage] using
    turingDiagAnswer_eq_decide_mem (hsim_q j hj').2
      (hQs_eq ▸ List.mem_map.mpr ⟨j, hj, rfl⟩)
      (by rw [show turingSimBatch (diagWord e (tower e)) (2 ^ tower e) = turingSimBatch w (2 ^ L)
        from rfl, hQs_eq]; simpa using hrw_le)

private theorem not_polyTimeTruthTableReducible_turingDiagLang_turingLang :
    ¬ PolyTimeTruthTableReducible encBits encBits turingDiagLang turingLang := by
  classical
  rintro ⟨r, q, d, ⟨hr, hq, hd⟩, hiff⟩
  obtain ⟨d_r, cr, er, hrun_r⟩ := exists_desc_of_computableInPolyTime hr
  obtain ⟨d_q, cq_t, eq_t, hrun_q⟩ := exists_desc_of_computableInPolyTime hq
  obtain ⟨d_d, cd, ed, hrun_d⟩ := exists_desc_of_computableInPolyTime hd
  obtain ⟨crl, drl, hrlen⟩ := hr.polyBounded_length.exists_le
  obtain ⟨cql, dql, hqlen⟩ := hq.polyBounded_length.exists_le
  have hr_bd (w : List Bool) : r w ≤ crl * (w.length + 1) ^ drl := by
    simpa only [encUnary_apply, List.length_replicate, encBits_apply] using hrlen w
  let P (n : ℕ) : ℕ :=
    max (crl * (n + 1) ^ drl)
      (max (cr * (n + 1) ^ er)
        (max (cq_t * (2 * n + 1 + crl * (n + 1) ^ drl + 1) ^ eq_t)
          (max (cd * (2 * n + 1 + crl * (n + 1) ^ drl + 1) ^ ed)
            (cql * (2 * n + 1 + crl * (n + 1) ^ drl + 1) ^ dql))))
  have hP : PolynomiallyBounded P := by dsimp [P]; fun_prop
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp hP.eventually_lt_two_pow
  obtain ⟨e, heM, hdec_r, hdec_q, hdec_d⟩ := exists_diag_index d_r d_q d_d M
  set L := tower e
  set w := diagWord e L
  have hw_len : w.length = L := length_diagWord_tower e
  have hPM : P L ≤ 2 ^ L := (hM L (heM.trans (le_tower e))).le
  have hans_eq :
      (turingSimBatch w (2 ^ L)).map (turingDiagAnswer w (2 ^ L) (turingSimBatch w (2 ^ L))) =
        truthTableAnswers (q ⁻¹' turingLang) r w :=
    turingDiag_answers_eq (e := e) (r := r) (q := q) hdec_r hdec_q
      ((hw_len ▸ hr_bd w).trans ((le_max_left _ _).trans hPM))
      (hrun_r w (2 ^ L) (by
        simp only [encBits_apply, hw_len]
        exact (le_max_left _ _).trans ((le_max_right _ _).trans hPM)))
      (fun j hj => sim_tt_query_bound (q := q) hw_len hrun_q hqlen
        ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hPM)))
        ((le_max_right _ _).trans ((le_max_right _ _).trans
          ((le_max_right _ _).trans ((le_max_right _ _).trans hPM))))
        (hj.le.trans (hw_len ▸ hr_bd w)))
  have hsim_d := sim_tt_decider_bound (d := d) (ans := truthTableAnswers (q ⁻¹' turingLang) r w)
    hw_len (by rw [length_truthTableAnswers]; exact hw_len ▸ hr_bd w) hrun_d
    ((le_max_left _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans hPM))))
  have htp1 : towerPred (L + 1) = e := (towerPred_succ_tower e).1
  have htp2 : towerVal (L + 1) = L := (towerPred_succ_tower e).2
  have hdiag : turingDiagTest (w, 2 ^ w.length) =
      !d (w, truthTableAnswers (q ⁻¹' turingLang) r w) := by
    have hdw_eq : (w == diagWord e L) = true := beq_iff_eq.mpr rfl
    simp only [turingDiagTest, hw_len, htp1, htp2, decide_true, hdw_eq, Bool.and_self, ↓reduceIte,
      hdec_d, hans_eq, hsim_d, decide_eBit_eq_true]
  have hcontra := hiff w
  change turingDiagTest (w, 2 ^ w.length) = true ↔ _ at hcontra
  rw [hdiag] at hcontra
  cases hdval : d (w, truthTableAnswers (q ⁻¹' turingLang) r w) <;> simp [hdval] at hcontra

/-- **Watanabe (1987) separation of `≤ᵖ_T`-completeness from `≤ᵖ_{tt}`-hardness on `E` and `EXP`**
[Watanabe][Watanabe1987]: there exists a language `A ∈ E` that is `≤ᵖ_T`-complete for both `E` and
`EXP`, yet is not `≤ᵖ_{tt}`-hard for `E` or `EXP`. -/
theorem exists_mem_E_turingComplete_not_truthTableHard :
    ∃ A : Set (List Bool),
      PolyTimeTuringComplete @E encBits A ∧
      PolyTimeTuringComplete @EXP encBits A ∧
      ¬ PolyTimeTruthTableHard @E encBits A ∧
      ¬ PolyTimeTruthTableHard @EXP encBits A := by
  have hhard_E : PolyTimeTuringHard @E encBits turingLang :=
    BoundedHalting.polyTimeHard_E.polyTimeTuringHard_of_turing
      boundedHalting_polyTimeTuringReducible_turingLang
  have hhard_EXP : PolyTimeTuringHard @EXP encBits turingLang :=
    BoundedHalting.polyTimeHard_EXP.polyTimeTuringHard_of_turing
      boundedHalting_polyTimeTuringReducible_turingLang
  have hnot_E : ¬ PolyTimeTruthTableHard @E encBits turingLang :=
    fun hhard => not_polyTimeTruthTableReducible_turingDiagLang_turingLang
      (hhard encBits turingDiagLang turingDiagLang_mem_E)
  have hnot_EXP : ¬ PolyTimeTruthTableHard @EXP encBits turingLang :=
    fun hhard => hnot_E fun _ enc L hL => hhard enc L (E_subset_EXP hL)
  exact ⟨turingLang, ⟨turingLang_mem_E, hhard_E⟩, ⟨E_subset_EXP turingLang_mem_E, hhard_EXP⟩,
    hnot_E, hnot_EXP⟩

end Cslib.Complexity
