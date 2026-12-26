/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.Program.GroupThreshold
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.WithCallsDigits.Term

/-!
# The retention test of a group

A group keeps a candidate (`RetentionInputDigits.retains`) if the candidate has a representative
and the prefix of the half entry size at its representative exceeds the prefix of the cutoff of
the group, both through the place `retentionPlace (b + 2) 6 ηBits d` for the slack `d` of the
group. This file names that bit (`encodedKeep`) and computes it from the representative test, the
entry size procedure of the candidate (`entrySize_digitProc`) and the cutoff procedure
(`CutoffExprAt retentionCutoffExpr`).

`keepBody` asks the representative test and answers `0` without a representative. Otherwise it
puts the place of the comparison, a primitive of the budget and the group, into the place register,
compares the two operands there (`cmpBody`) and restores the place register. The comparison does
not ask the operands at the place of the request, so the place register is saved in a local
register for the time of the call.

## Main definitions

* `encodedKeep`: the retention bit of a candidate of a group.
* `KeepAt`: the specification at one group.
* `halfSizeExpr`: the half of a stream, the leaf of the compiled half entry size.
* `keepBody`: the retention test.

## Main results

* `encodedKeep_eq`: the retention bit is the representative test and the comparison of the half
  entry size with the cutoff.
* `keepBody_testProc`: the retention test answers the representative test and the comparison.
* `keep_keepAt`: the retention test meets `KeepAt`.
-/

public section

namespace Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment

open Cslib.SignedDigitStream Cslib.RowCompression NormalizedMoments
open Cslib.LogSpaceDerandomization.FourthRootHierarchyParams
open Turing.CounterProgram Turing.CounterProgram.WithCalls Turing.CounterProgram.WithCalls.Digits

attribute [-simp] List.getD_eq_getElem?_getD
attribute [local simp] List.getD_cons_succ List.getD_cons_zero

/-! ### The retention bit of a group -/

section Task

variable {P : ℕ} [NeZero P] (read : DescriptorRead concreteParams.m) (p : EstimatorParams)
  (N ζBits ηBits c margin : ℕ) (τ : RowTask P concreteParams) (M : ℕ) (σ : Environment P 3)
  (x : ZMod P)

/-- **The retention bit** of the candidate `c'` of the group `j` (`ClampedRowDigits.keep` of the
encoded row and increment, with the capacities of `concreteParams.K` and the clamp exponent
`c + 4 + margin`). -/
@[expose] noncomputable def encodedKeep (j c' : ℕ) : Bool :=
  (encodedGroupDigits read p N ζBits ηBits c margin τ M σ x j).keep
    (encodedCandidateRow read p N τ M σ x) concreteParams.K (c + 4 + margin) ηBits M
    (encodedIncrement read p N ζBits c margin τ M σ x) j c'

open Classical in
/-- The retention bit is the representative test and the comparison of the half entry size of the
input entry (`encodedCandidateEntry`) with the cutoff over the threshold inputs
(`encodedCutoffOperand`). -/
theorem encodedKeep_eq (j c' : ℕ) :
    encodedKeep read p N ζBits ηBits c margin τ M σ x j c' =
      (decide (IsRep (encodedCand read p N ζBits ηBits c margin τ M σ x j) c') &&
        decide (0 < cmpPrefix (fun t => (halfSizeDigits
          (encodedCandidateEntry read p N ζBits ηBits c margin τ M σ x j c') t).val)
          (fun t => (retentionCutoffExpr.digits
            (encodedCutoffOperand read p N ζBits ηBits c margin τ M σ x j) t).val)
          (retentionPlace (c + 4 + margin + 2) 6 ηBits (dyadicSlack (groups M) j)))) := by
  unfold encodedKeep ClampedRowDigits.keep RetentionInputDigits.retains retentionDecision
    encodedCandidateEntry
  dsimp only
  rw [representatives_eq]
  by_cases h : IsRep (encodedCand read p N ζBits ηBits c margin τ M σ x j) c'
  · obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 h.1
    simp only [h, ↓reduceIte, hy, Option.isSome_some, Option.elim_some, decide_true,
      Bool.true_and]
    rfl
  · simp [h]

end Task

/-! ### The retention test -/

/-- The half of a stream: the half entry size is this expression over the entry size. -/
@[expose] def halfSizeExpr : NumExpr Unit := .add 0 1 (.leaf ()) (.const 0 1)

/-- The half size expression over the entry size is the half entry size. -/
private theorem halfSizeExpr_digits (e : Fin 2 → ℕ → Dig) :
    halfSizeExpr.digits (fun _ => entrySizeExpr.digits e) = halfSizeDigits e := by
  simp only [halfSizeExpr, halfSizeDigits, NumExpr.digits]

/-- **The retention test**: ask the test procedure `rt`; if it answers `1`, set the place register
`pl` to the primitive `kp` of the global registers `ib` and `ig`, ask the comparison `cm` there,
restore the place register, and answer whether the comparison is positive. -/
@[expose] def keepBody (pl ib ig kp rt cm : ℕ) : Stmt :=
  .seq (.call 0 rt []) <| .ite (.reg 0) (.const 1) .skip <|
  .seq (.load 1 pl) <| .seq (.load 2 ib) <| .seq (.load 3 ig) <|
  .seq (.prim 4 kp [.reg 2, .reg 3]) <| .seq (.store pl (.reg 4)) <|
  .seq (.call 5 cm []) <| .seq (.store pl (.reg 1)) <|
  .ite (.reg 5) (.const 14) (.assign 0 (.const 0)) (.assign 0 (.const 1))

section Body

variable {Q : WithCalls} {w : List Bool} {W G : ℕ}

/-- **The retention test** answers the test `rep` of `rt` and, where it holds, whether the prefix
of `x` exceeds the prefix of `y` through the place `K` that the primitive `kp` gives
(`cmpBody` over `d₁` and `d₂`). -/
theorem keepBody_testProc {p ib ig kp rt cm d₁ d₂ pl J J' D b n nr L s : ℕ}
    {Ok : List ℕ → Prop} {T rep : List ℕ → Bool} {x y : List ℕ → ℕ → ℤ} {K : List ℕ → ℕ}
    (hp : Q.body p = keepBody pl ib ig kp rt cm) (hrt : TestProc Q w W G pl rt Ok rep J nr)
    (hcm : Q.body cm = cmpBody pl d₁ d₂) (hd₁ : DigitProc Q w W G pl d₁ Ok x J' D b)
    (hd₂ : DigitProc Q w W G pl d₂ Ok y J' D b)
    (hxy : ∀ g, Ok g → rep g → IsSignedStream (x g) ∧ IsSignedStream (y g))
    (hkp : ∀ g, Ok g → rep g → (Q.prim kp).f ([g.getD ib 0, g.getD ig 0], w) = K g)
    (hK : ∀ g, Ok g → rep g → K g + 1 ≤ J')
    (hT : ∀ g, Ok g → T g = (rep g && decide (0 < cmpPrefix (x g) (y g) (K g))))
    (hg : ∀ g, Ok g → Small L s g) (hib : ib ≠ pl) (hig : ig ≠ pl) (hpl : pl < L)
    (hJ : J < 2 ^ s) (hD : 2 ≤ D) (hM : J' + 1024 ≤ 2 ^ s) (hW : 12 * (2 * s + 1) ≤ W)
    (hG : L * (2 * s + 1) ≤ G) (hnr : nr + 1 ≤ n)
    (hn : 5 * (2 * s + 1) + 1 + (D * J' + (b + D + 24)) ≤ n) :
    TestProc Q w W G pl p Ok T J n := by
  intro g hOk t ht _ rfl
  rw [hp]
  have s0 : Small L s (write g pl t) := (hg g hOk).write hpl (by omega)
  have hF : ∀ g' r, Small L s g' → Small 6 s r → Fits W G (g', r) :=
    fun _ _ h₁ h₂ => fits_of_small (by omega) (h₁.width_le.trans hG) h₂
  have hS : ∀ r, Small 6 s r → Fits W G (write g pl t, r) := fun r => hF _ r s0
  obtain ⟨⟨_, r₁⟩, hr₁, rfl, hv₁⟩ := hrt g hOk t ht _ rfl
  dsimp only at hv₁
  have hv : r₁.getD 0 0 < 2 ^ s := hv₁ ▸ by split_ifs <;> omega
  have hc₁ := Runs.call (P := Q) (w := w) (i := 0) (p := rt) (args := []) (r := []) (n := n)
    (hS [] ⟨by simp, by simp⟩) hr₁ (hS _ ((show Small 6 s [] from ⟨by simp, by simp⟩).write
      (by norm_num) hv)) (show 0 + 1 + nr ≤ n by omega)
  rw [hv₁, show ∀ v : ℕ, write ([] : List ℕ) 0 v = [v] from fun v => by simp [write]] at hc₁
  cases hrep : rep g
  · exact ⟨_, .seq hc₁ (.ite_lt (by simp [hrep]) (.skip hc₁.fits_end)), rfl,
      by simp [hT g hOk, hrep]⟩
  simp only [hrep, ↓reduceIte] at hc₁
  obtain ⟨hc₀, hc₁₃⟩ := cmpPrefix_mem_Icc (x g) (y g) (K g)
  set a := (cmpPrefix (x g) (y g) (K g) + 13).toNat
  have hac : (a : ℤ) = cmpPrefix (x g) (y g) (K g) + 13 := Int.toNat_of_nonneg (by omega)
  have hb : t < 2 ^ s ∧ K g < 2 ^ s ∧ a < 2 ^ s ∧ g.getD ib 0 < 2 ^ s ∧ g.getD ig 0 < 2 ^ s :=
    ⟨by omega, by linarith [hK g hOk hrep], by omega, (hg g hOk).getD_lt ib, (hg g hOk).getD_lt ig⟩
  have sK : Small L s (write g pl (K g)) := (hg g hOk).write hpl hb.2.1
  obtain ⟨⟨_, r₂⟩, hr₂, rfl, hv₂⟩ := (cmpBody_runs hcm hd₁ hd₂ hD hM hW hOk (hxy g hOk hrep).1
    (hxy g hOk hrep).2 (hK g hOk hrep)).mono (n' := D * J' + (b + D + 24))
      (by linarith [Nat.mul_le_mul_left D (Nat.le_of_succ_le (hK g hOk hrep))]) _ rfl
  dsimp only at hv₂
  have sr : Small 6 s [1, t, g.getD ib 0, g.getD ig 0, K g] := ⟨Nat.le_succ 5, by bound_entries⟩
  have sr₆ : Small 6 s [1, t, g.getD ib 0, g.getD ig 0, K g, a] := ⟨le_rfl, by bound_entries⟩
  set r := [1, t, g.getD ib 0, g.getD ig 0, K g]
  set r₆ := [1, t, g.getD ib 0, g.getD ig 0, K g, a]
  have hc₂ := Runs.call (P := Q) (w := w) (i := 5) (p := cm) (args := []) (r := r) (n := n)
    (hF _ _ sK sr) hr₂ (by simpa [hv₂, r, r₆, write] using hF _ _ sK sr₆)
    (by linarith [(show Small 5 s r from ⟨le_rfl, sr.2⟩).width_le])
  rw [hv₂, show write r 5 a = r₆ by simp [r, r₆, write]] at hc₂
  refine ⟨(write g pl t, write r₆ 0 (if T g then 1 else 0)), .seq hc₁ (.ite_ge (by simp) ?_), rfl,
    by simp [getD_write_self]⟩
  refine .seq (runs_load_eq (r' := [1, t]) (hS _ ⟨by simp, by bound_entries⟩)
    (hS _ ⟨by simp, by bound_entries⟩) (by simp [write, getD_write_self])) ?_
  refine .seq (runs_load_eq (r' := [1, t, g.getD ib 0]) (hS _ ⟨by simp, by bound_entries⟩)
    (hS _ ⟨by simp, by bound_entries⟩) (by simp [write, getD_write_ne hib])) ?_
  refine .seq (runs_load_eq (r' := [1, t, g.getD ib 0, g.getD ig 0])
    (hS _ ⟨by simp, by bound_entries⟩) (hS _ ⟨by simp, by bound_entries⟩)
    (by simp [write, getD_write_ne hig])) ?_
  have ep : write [1, t, g.getD ib 0, g.getD ig 0] 4 ((Q.prim kp).f
      ([Expr.reg 2, .reg 3].map (·.eval [1, t, g.getD ib 0, g.getD ig 0]), w)) = r := by
    simp [r, write, hkp g hOk hrep]
  have hpr : Q.Runs w W G (.prim 4 kp [.reg 2, .reg 3])
      (write g pl t, [1, t, g.getD ib 0, g.getD ig 0]) n (write g pl t, r) :=
    ep ▸ Runs.prim (hS _ ⟨by simp, by bound_entries⟩) (ep ▸ hS _ sr)
  refine .seq hpr (.seq (runs_store_eq (hS _ sr) (hF _ _ sK sr) (by simp [r, write_write])) ?_)
  refine .seq hc₂ (.seq (runs_store_eq (hF _ _ sK sr₆) (hS _ sr₆) (by simp [r₆, write_write])) ?_)
  rw [hT g hOk, hrep, Bool.true_and]
  by_cases h14 : a < 14
  · rw [decide_eq_false (by omega)]
    exact .ite_lt (by simpa [r₆] using h14)
      (runs_assign_eq (hS _ sr₆) (hS _ (sr₆.write (v := 0) (by norm_num) (by omega))) (by simp))
  · rw [decide_eq_true (by omega)]
    exact .ite_ge (by simpa [r₆] using h14)
      (runs_assign_eq (hS _ sr₆) (hS _ (sr₆.write (v := 1) (by norm_num) (by omega))) (by simp))

end Body

/-! ### Specifications -/

section Specs

variable (P : ℕ) [Fact P.Prime] (read : DescriptorRead concreteParams.m) (p : EstimatorParams)
  (N ζBits ηBits c margin M : ℕ) (Q : WithCalls) (w : List Bool) (W G pl d : ℕ)
  (Ok : List ℕ → Prop) (Y : RowCallIdx) (A : RowArgIdx) (E : GroupArgIdx) (J α β c₀ : ℕ)

/-- **The retention test of a group.** At the budget `M` and the scheduled group `j`, the test
procedure `d` answers the retention bit of the candidate in the index register (`encodedKeep`);
false on a call that stores an invalid frame. -/
@[expose] def KeepAt (j : ℕ) : Prop :=
  TestProc Q w W G pl d (E.At A Ok M j) (fun g => RowCallData.taskRead P
    (A.call concreteParams.m Y g) (fun τ M' σ => encodedKeep read p N ζBits ηBits c margin τ M' σ
      (Y.curAt g : ZMod P) j (g.getD E.index 0)) false) J (groupNeed α β c₀ M j)

variable {P read p N ζBits ηBits c margin M Q w W G pl d Ok Y A E J α β c₀}

open Classical in
/-- **The retention test of a group** meets `KeepAt`: `keepBody` over the representative test
`rt` of the candidate in the index register, and the comparison `cm` of the half entry size
(`halfSizeExpr` compiled over the entry size procedure `op`, as `entrySize_digitProc` gives it)
with the cutoff procedure `cu` (`CutoffExprAt retentionCutoffExpr`), through the retention place
that the primitive `kp` gives on the budget `M` and the group `j` (`hkp`). -/
theorem keep_keepAt {ix : List ℕ → ℕ} {op cu rt cm kp J' J'' D bo nr L s c₁ j : ℕ}
    (hd : Q.body d = keepBody pl A.budget E.group kp rt cm)
    (hrt : TestProc Q w W G pl rt (E.At A Ok M j) (fun g =>
      decide (IsRep (candRead P read p N ζBits ηBits c margin Y A j g) (g.getD E.index 0))) J nr)
    (hcm : Q.body cm = cmpBody pl (ix []) cu) (hc : Compiled Q pl ix (fun _ => op) [] halfSizeExpr)
    (hop : DigitProc Q w W G pl op (E.At A Ok M j) (fun g t => (entrySizeExpr.digits
      (candEntryRead P read p N ζBits ηBits c margin Y A j g (g.getD E.index 0)) t).val) J'' D bo)
    (hcu : CutoffExprAt P read p N ζBits ηBits c margin M Q w W G pl cu Ok Y A E J' D α β c₁
      retentionCutoffExpr j)
    (hkp : (Q.prim kp).f ([M, j], w) =
      retentionPlace (c + 4 + margin + 2) 6 ηBits (dyadicSlack (groups M) j))
    (hK : retentionPlace (c + 4 + margin + 2) 6 ηBits (dyadicSlack (groups M) j) + 1 ≤ J')
    (hg : ∀ g, E.At A Ok M j g → Small L s g) (hbp : A.budget ≠ pl) (hgp : E.group ≠ pl)
    (hpl : pl < L) (hJ : J < 2 ^ s) (hD : 2 ≤ D) (hM : J' + 10 + 1024 ≤ 2 ^ s)
    (hW : 12 * (2 * s + 1) ≤ W) (hG : L * (2 * s + 1) ≤ G) (hJ' : J' + 10 ≤ J'')
    (hnr : nr + 1 ≤ groupNeed α β c₀ M j)
    (hneed : 5 * (2 * s + 1) + 1 + (D * J' + (max (bo + exprCost D halfSizeExpr)
      (groupNeed α β c₁ M j) + D + 24)) ≤ groupNeed α β c₀ M j) :
    KeepAt P read p N ζBits ηBits c margin M Q w W G pl d Ok Y A E J α β c₀ j := by
  obtain ⟨hp, hq, hl₀, hl₁⟩ := hc
  have hGt : ∀ g, E.At A Ok M j g → ∀ t ≤ J' + 10 + 0, width (write g pl t) ≤ G :=
    fun g hA t ht => ((hg g hA).write hpl (by omega)).width_le.trans hG
  have hhalf : DigitProc Q w W G pl (ix []) (E.At A Ok M j) (fun g t => (halfSizeExpr.digits
      (fun _ => entrySizeExpr.digits (candEntryRead P read p N ζBits ηBits c margin Y A j g
        (g.getD E.index 0))) t).val) J' D (bo + exprCost D halfSizeExpr) :=
    (digitProc_add (x := fun g _ => entrySizeExpr.digits (candEntryRead P read p N ζBits ηBits c
        margin Y A j g (g.getD E.index 0))) (a := .leaf ()) (c := .const 0 1) (J' := J') le_rfl hp
      hq ((show ix [0] = op from hl₀) ▸ hop.le (by omega))
      (digitProc_const (b := bo) hl₁ zero_le_one one_pos hGt hM hW)
      (fun g _ => abs_streamVal_entrySize_le j g (g.getD E.index 0))
      (fun g _ => NumExpr.abs_streamVal_digits_le (e := .const 0 1) ⟨zero_le_one, one_pos⟩)
      hD hM hW).mono (by simp [exprCost, halfSizeExpr])
  refine keepBody_testProc hd hrt hcm (hhalf.mono (le_max_left _ _)) (hcu.mono (le_max_right _ _))
    (fun _ _ _ => ⟨isSignedStream_val _, isSignedStream_val _⟩)
    (fun g hA _ => by rw [hA.2.1, hA.2.2.1, hkp]) (fun _ _ _ => hK) (fun g hA => ?_)
    (fun g hA => hg g hA) hbp hgp hpl hJ (by omega) (by omega) hW hG hnr hneed
  have hclock : (A.call concreteParams.m Y g).clock = M := hA.2.1
  by_cases hv : (A.call concreteParams.m Y g).task.frame.source ≠
      (A.call concreteParams.m Y g).task.frame.terminal ∧
      (A.call concreteParams.m Y g).task.frame.a ≤ (A.call concreteParams.m Y g).task.frame.t
  · delta candEntryRead
    simp only [RowCallData.taskRead, candRead, dite_eq_left hv, hclock,
      cutoffInputRead_eq_of_valid hA.2.1 hv, halfSizeExpr_digits]
    exact encodedKeep_eq ..
  · simp [RowCallData.taskRead, candRead, hv, IsRep]

end Specs

end Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
