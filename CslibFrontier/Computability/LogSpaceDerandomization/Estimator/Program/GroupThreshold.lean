/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.Program.GroupCand
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.WithCallsDigits.Line
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.WithCallsDigits.PrimSet
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.WithCallsDigits.Rank
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.WithCallsDigits.Term
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength

/-!
# The threshold and the cutoff of a group

The retention test of a group compares the entry sizes of its candidates with a cutoff, and the
updated default of the group is read off a threshold. Both are expressions over three threshold
inputs (`encodedCutoffOperand`, `RetentionInputDigits.cutoffOperand`): the old default (the default
after the previous group, delayed by one place, `encodedCutoffOperand_oldDefault`), a floor digit,
and the zero-padded rank of the entry sizes of the input entries at the representatives
(`encodedCutoffOperand_rank`). This file computes them as digit procedures of a group.

Each input is a leaf procedure. The old default delays the default procedure asked at the previous
group (`prevDefaultBody`, `cutoffOldDefault_digitProc`). The floor is a single digit at a place in
a register (`cutoffFloor_digitProc`). The rank runs the rank procedure over the entry size of the
candidate entry procedure (`entrySize_digitProc`, `cutoffRank_digitProc`). A procedure of the
expression (`cutoffExpr_cutoffExprAt`) compiles it over the three leaves inside a frame that
puts the place of the floor digit, the capacity and the number of candidates of the group into
scratch registers.

The frame saves the registers, sets them by primitives, asks a procedure, and restores them
(`withPrimsBody`). The leaves are asked again within the same row (the rank asks the candidate
entries, whose old entries ask the updated entries and so the threshold of the previous group),
so a frame that only sets and later clears its registers would overwrite the values of an
enclosing frame.

## Main definitions

* `encodedCutoffOperand`: the threshold inputs of a group.
* `prevDefaultBody`: the default of the previous group, zero at the first group.
* `cutoffInputRead`: the threshold inputs read at the row call of the global registers.
* `CutoffExprAt`: the specification of a procedure of an expression over the threshold inputs,
  for the threshold and the cutoff.
* `ScratchReg`: a global register that the requests leave free.

## Main results

* `encodedCutoffOperand_oldDefault`, `encodedCutoffOperand_rank`: the old default and the rank.
* `prevDefaultBody_digitProc`: the default of the previous group as a digit procedure.
* `entrySize_digitProc`, `cutoffRank_digitProc`, `cutoffOldDefault_digitProc`,
  `cutoffFloor_digitProc`: the leaves.
* `abs_cutoffInputRead_le`: the threshold inputs are in `[-1, 1]`.
* `cutoffExpr_cutoffExprAt`: a procedure of an expression meets `CutoffExprAt`.
-/

public section

namespace Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment

open Cslib.SignedDigitStream Cslib.RowCompression NormalizedMoments PositionDescent
open Cslib.LogSpaceDerandomization.FourthRootHierarchyParams
open Turing.CounterProgram Turing.CounterProgram.WithCalls Turing.CounterProgram.WithCalls.Digits

attribute [-simp] List.getD_eq_getElem?_getD
attribute [local simp] List.getD_cons_succ List.getD_cons_zero

/-- The entry size of zero digits is zero. -/
private theorem digits_entrySizeExpr_zero :
    entrySizeExpr.digits (fun _ _ => zeroDig) = fun _ => zeroDig := by
  have hp : ∀ K, intPrefix (fun _ => (0 : ℤ)) K = 0 := fun K => by simp [intPrefix]
  have hn : negDig zeroDig = zeroDig := by decide
  have hm : ofApprox (maxApprox (fun _ => (0 : ℤ)) fun _ => 0) = fun _ => zeroDig := by
    funext t
    cases t <;> simp [ofApprox, maxApprox, hp, diffDigit, toDig, zeroDig]
  have h0 : (fun _ : ℕ => (zeroDig.val : ℤ)) = fun _ => 0 := rfl
  simp only [entrySizeExpr, NumExpr.digits, hn, h0, hm]

/-- The floor digit is in `[-1, 1]`: it is a single bit. -/
private theorem abs_streamVal_retentionFloorDigit_le (b ηBits d : ℕ) :
    |streamVal fun t => (retentionFloorDigit b ηBits d t).val| ≤ 1 := by
  simp only [retentionFloorDigit, streamVal_unitBitDigit]
  rw [abs_of_pos (by positivity)]
  exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))

/-! ### The threshold inputs of a group -/

section Task

variable {P : ℕ} [NeZero P] (read : DescriptorRead concreteParams.m) (p : EstimatorParams)
  (N ζBits ηBits c margin : ℕ) (τ : RowTask P concreteParams) (M : ℕ) (σ : Environment P 3)
  (x : ZMod P)

/-- **The threshold inputs** of the group `j` (`RetentionInputDigits.cutoffOperand`): the old
default, the floor and the zero-padded rank of the entry sizes at the representatives. The
threshold of the group is `retentionThresholdExpr` over them, and its cutoff
`retentionCutoffExpr`. -/
@[expose] noncomputable def encodedCutoffOperand (j : ℕ) : RetentionCutoffInput → ℕ → Dig :=
  ((encodedGroupDigits read p N ζBits ηBits c margin τ M σ x j).input concreteParams.K M j
    (encodedIncrement read p N ζBits c margin τ M σ x j)).cutoffOperand
    (retentionFloorDigit (c + 4 + margin) ηBits (dyadicSlack (groups M) j))
    ((encodedGroupDigits read p N ζBits ηBits c margin τ M σ x j).representatives
      (encodedCandidateRow read p N τ M σ x) concreteParams.K M j)
    (compatibleCapacity concreteParams.K (groups M) j)
    ((encodedCandidateRow read p N τ M σ x).count
      (compatibleCapacity concreteParams.K (groups M)) j)

/-- The old default of the group `j` is zero at the first group and the default after the
previous group, delayed by one place, otherwise. -/
theorem encodedCutoffOperand_oldDefault (j : ℕ) :
    encodedCutoffOperand read p N ζBits ηBits c margin τ M σ x j .oldDefault =
      if j = 0 then fun _ => zeroDig
      else delayDigits 1 (encodedDefault read p N ζBits ηBits c margin τ M σ x (j - 1)) := by
  rcases j with _ | j
  · rfl
  · simp [encodedCutoffOperand, RetentionInputDigits.cutoffOperand, ClampedRowDigits.input,
      RetentionInputDigits.ofClamped, encodedDefault_eq]

/-- The rank of the group `j` is the zero-padded rank of the entry sizes of the input entries of
its candidates (`encodedCandidateEntry`), zero without a representative. -/
theorem encodedCutoffOperand_rank (j : ℕ) :
    encodedCutoffOperand read p N ζBits ηBits c margin τ M σ x j .rank =
      rankDigits (compatibleCapacity concreteParams.K (groups M) j)
        (CandidateRow.oldLen (compatibleCapacity concreteParams.K (groups M)) j +
          descCount concreteParams.m p.walk N (dyadicSlack (groups M) j))
        fun i => entrySizeExpr.digits
          (encodedCandidateEntry read p N ζBits ηBits c margin τ M σ x j i) := by
  rw [encodedCutoffOperand, RetentionInputDigits.cutoffOperand, CandidateRow.count_eq]
  refine congrArg (rankDigits _ _) (funext fun i => ?_)
  rw [RetentionInputDigits.rankOperand]
  unfold encodedCandidateEntry
  generalize (encodedGroupDigits read p N ζBits ηBits c margin τ M σ x j).representatives
    (encodedCandidateRow read p N τ M σ x) concreteParams.K M j i = o
  cases o with
  | none => exact digits_entrySizeExpr_zero.symm
  | some y => rfl

/-- The threshold inputs are in `[-1, 1]`: the old default is zero or a default digit of the
clamped row, delayed; the floor is a single digit; and the rank is a zero-padded rank of entry
sizes in `[0, 1]`. -/
private theorem abs_streamVal_encodedCutoffOperand_le (j : ℕ) (i : RetentionCutoffInput) :
    |streamVal fun t =>
      (encodedCutoffOperand read p N ζBits ηBits c margin τ M σ x j i t).val| ≤ 1 := by
  cases i
  · rw [encodedCutoffOperand_oldDefault]
    split_ifs
    · simp [streamVal, zeroDig]
    rw [streamVal_delayDigits, abs_mul, abs_of_nonneg (by positivity), encodedDefault_eq]
    exact (mul_le_mul (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num)))
      (ClampedRowDigits.abs_streamVal_iterate_lookup_le _ _ _ _ _ _ (j - 1 + 1) 0 0 0)
      (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  · exact abs_streamVal_retentionFloorDigit_le ..
  · have he : ∀ i ν, |streamVal fun t =>
        (encodedCandidateEntry read p N ζBits ηBits c margin τ M σ x j i ν t).val| ≤ 1 :=
      fun i ν => by
        rw [encodedCandidateEntry_eq]
        exact NumExpr.abs_streamVal_digits_add_le _ 0 1 _ _
    have hvx : ∀ a, |streamVal fun t => (entrySizeExpr.digits
        (encodedCandidateEntry read p N ζBits ηBits c margin τ M σ x j a) t).val| ≤ 1 := fun a =>
      NumExpr.abs_streamVal_digits_le ⟨⟨he a 0, he a 0⟩, he a 1, he a 1⟩
    rw [encodedCutoffOperand_rank, streamVal_rankDigits _ _ _ fun a _ =>
      (le_abs_self _).trans (hvx a), abs_of_nonneg Finset.kthLargest_nonneg]
    exact Finset.kthLargest_le zero_le_one fun a _ => (le_abs_self _).trans (hvx a)

end Task

/-! ### The default of the previous group -/

/-- **The default of the previous group**: the zero digit at the first group (global register
`ig` holds `0`), and otherwise the digit of procedure `df` at the previous group
(`prevGroupCall`). -/
@[expose] def prevDefaultBody (ig df : ℕ) : Stmt :=
  .seq (.load 2 ig) (.ite (.reg 2) (.const 1) (.assign 0 (.const 6)) (prevGroupCall ig df))

section Body

variable {Q : WithCalls} {w : List Bool} {W G : ℕ}

/-- **The default of the previous group** answers zero at the first group and otherwise the
digits `x` of `df` at the previous group, if the global registers have at most `L` entries below
`2 ^ s`. -/
theorem prevDefaultBody_digitProc {p ig df pl J D b L s : ℕ} {Ok Od : List ℕ → Prop}
    {x : List ℕ → ℕ → Dig} (hp : Q.body p = prevDefaultBody ig df)
    (hdf : DigitProc Q w W G pl df Od (fun g t => (x g t).val) J D b)
    (hOd : ∀ g, Ok g → 0 < g.getD ig 0 → Od (write g ig (g.getD ig 0 - 1)))
    (hg : ∀ g, Ok g → Small L s g) (hig : ig ≠ pl) (hpl : pl < L)
    (hJ : J < 2 ^ s) (hs : 16 ≤ 2 ^ s) (hW : 7 * (2 * s + 1) ≤ W) (hG : L * (2 * s + 1) ≤ G) :
    DigitProc Q w W G pl p Ok (fun g t => if g.getD ig 0 = 0 then 0
      else (x (write g ig (g.getD ig 0 - 1)) t).val) J D (b + 7 * (2 * s + 1) + 1) := by
  intro g hOk t ht _ rfl
  rw [hp]
  have hgs := hg g hOk
  set j := g.getD ig 0 with hjdef
  have s0 : Small L s (write g pl t) := hgs.write hpl (by omega)
  have hj : j < 2 ^ s := hgs.getD_lt ig
  have hF : ∀ r, Small 7 s r → Fits W G (write g pl t, r) :=
    fun r hr => ⟨s0.width_le.trans hG, hr.width_le.trans hW⟩
  have r1 : Small 7 s [0, 0, j] := ⟨by simp, by simp [hj]⟩
  have hl : Q.Runs w W G (.load 2 ig) (write g pl t, []) (D * t + (b + 7 * (2 * s + 1) + 1))
      (write g pl t, [0, 0, j]) :=
    runs_load_eq (hF [] ⟨by simp, by simp⟩) (hF _ r1) (by rw [getD_write_ne hig]; rfl)
  rcases Nat.eq_zero_or_pos j with h0 | h0
  · refine ⟨_, .seq hl (.ite_lt (by simp [h0]) (runs_assign_eq (r' := [6, 0, j]) (hF _ r1)
      (hF _ ⟨by simp, by simp [hj]; omega⟩) rfl)), rfl, ?_⟩
    simp [← hjdef, h0, Digits.code]
  · have hil : ig < g.length := lt_of_not_ge fun h' => by
      simp [hjdef, List.getD_eq_getElem?_getD, List.getElem?_eq_none h'] at h0
    have hr := prevGroupCall_runs hdf (hOd g hOk h0) ht rfl (lt_max_of_lt_left hil) hgs hpl hig
      (by omega) hs r1 rfl (by omega) hG (n := D * t + (b + 7 * (2 * s + 1) + 1)) (by omega)
    refine ⟨_, .seq hl (.ite_ge (by simp; omega) hr), rfl, ?_⟩
    simp [← hjdef, h0.ne', getD_write_self]

end Body

/-! ### Specifications -/

section Specs

variable (P : ℕ) [Fact P.Prime] (read : DescriptorRead concreteParams.m) (p : EstimatorParams)
  (N ζBits ηBits c margin M : ℕ) (Q : WithCalls) (w : List Bool) (W G pl d : ℕ)
  (Ok : List ℕ → Prop) (Y : RowCallIdx) (A : RowArgIdx) (E : GroupArgIdx) (J D α β c₀ : ℕ)

/-- The threshold inputs of the group `j` read at the global registers `g`: the old default and
the rank on the row call (`encodedCutoffOperand`; zero on a call that stores an invalid frame),
and the floor of the group at the budget `M`, which reads no task. So the floor is not gated by
the validity of the stored frame, unlike the default (`DefaultAt`): on an invalid frame the
threshold is the floor rather than zero. -/
@[expose] noncomputable def cutoffInputRead (j : ℕ) (g : List ℕ) :
    RetentionCutoffInput → ℕ → Dig
  | .floor => retentionFloorDigit (c + 4 + margin) ηBits (dyadicSlack (groups M) j)
  | i => RowCallData.taskRead P (A.call concreteParams.m Y g) (fun τ M' σ =>
      encodedCutoffOperand read p N ζBits ηBits c margin τ M' σ (Y.curAt g : ZMod P) j i)
      fun _ => zeroDig

/-- **A threshold procedure of a group.** At the budget `M` and the scheduled group `j`, the
procedure `d` answers the digits of the expression `e` over the threshold inputs
(`cutoffInputRead`): the threshold for `e = retentionThresholdExpr`, and the cutoff of the
retention test for `e = retentionCutoffExpr`. -/
@[expose] def CutoffExprAt (e : NumExpr RetentionCutoffInput) (j : ℕ) : Prop :=
  DigitProc Q w W G pl d (E.At A Ok M j)
    (fun g t => (e.digits (cutoffInputRead P read p N ζBits ηBits c margin M Y A j g) t).val) J D
    (groupNeed α β c₀ M j)

/-- The global register `r` is **scratch** for the requests `Ok` with values below `2 ^ s`: the
row call and the cursor do not read it, and writing a value below `2 ^ s` to it keeps a
request. -/
@[expose] def ScratchReg (s r : ℕ) : Prop :=
  r ∉ Y.cur :: A.regs Y ∧ ∀ g, Ok g → ∀ v < 2 ^ s, Ok (write g r v)

variable {P read p N ζBits ηBits c margin M Q w W G pl d Ok Y A E J D α β c₀}

omit [Fact P.Prime] in
/-- Writing a scratch register other than the group register keeps the requests of a group. -/
theorem ScratchReg.at_write {s r v j : ℕ} {g : List ℕ} (hr : ScratchReg Ok Y A s r)
    (hrg : r ≠ E.group) (hA : E.At A Ok M j g) (hv : v < 2 ^ s) :
    E.At A Ok M j (write g r v) := by
  have hb : A.budget ≠ r := fun h => hr.1 (by simp [h, RowArgIdx.regs])
  exact ⟨hr.2 g hA.1 v hv, by rw [getD_write_ne hb]; exact hA.2.1,
    by rw [getD_write_ne hrg.symm]; exact hA.2.2.1, hA.2.2.2⟩

/-- The row call and the cursor do not read a register outside them. -/
private theorem call_write {r v : ℕ} {g : List ℕ} (hr : r ∉ Y.cur :: A.regs Y) :
    A.call concreteParams.m Y (write g r v) = A.call concreteParams.m Y g ∧
      Y.curAt (write g r v) = Y.curAt g :=
  ⟨RowArgIdx.call_congr fun _ hr' => getD_write_ne fun h => hr (h ▸ List.mem_cons_of_mem _ hr'),
    getD_write_ne fun h => hr (h ▸ List.mem_cons_self ..)⟩

/-- The candidate entries do not read a register outside the row call and the cursor. -/
theorem candEntryRead_write {r v j : ℕ} {g : List ℕ} (hr : r ∉ Y.cur :: A.regs Y) :
    candEntryRead P read p N ζBits ηBits c margin Y A j (write g r v) =
      candEntryRead P read p N ζBits ηBits c margin Y A j g := by
  unfold candEntryRead
  rw [(call_write hr).1, (call_write hr).2]

/-- The entry sizes of the candidate entries are in `[-1, 1]`. -/
theorem abs_streamVal_entrySize_le (j : ℕ) (g : List ℕ) (a : ℕ) :
    |streamVal fun t => (entrySizeExpr.digits
      (candEntryRead P read p N ζBits ηBits c margin Y A j g a) t).val| ≤ 1 :=
  NumExpr.abs_streamVal_digits_le (entrySizeExpr_valid fun _ => abs_streamVal_candEntryRead_le ..)

/-- The threshold inputs do not read a register outside the row call and the cursor. -/
theorem cutoffInputRead_write {r v j : ℕ} {g : List ℕ} (hr : r ∉ Y.cur :: A.regs Y) :
    cutoffInputRead P read p N ζBits ηBits c margin M Y A j (write g r v) =
      cutoffInputRead P read p N ζBits ηBits c margin M Y A j g := by
  funext i
  cases i <;> simp only [cutoffInputRead, (call_write hr).1, (call_write hr).2]

/-- On a row call that stores a valid frame, the threshold inputs are those of the task of the
call (`encodedCutoffOperand`). -/
theorem cutoffInputRead_eq_of_valid {j : ℕ} {g : List ℕ} (hM : g.getD A.budget 0 = M)
    (hv : (A.call concreteParams.m Y g).task.frame.source ≠
        (A.call concreteParams.m Y g).task.frame.terminal ∧
      (A.call concreteParams.m Y g).task.frame.a ≤ (A.call concreteParams.m Y g).task.frame.t) :
    cutoffInputRead P read p N ζBits ηBits c margin M Y A j g =
      encodedCutoffOperand read p N ζBits ηBits c margin
        ((A.call concreteParams.m Y g).task.toTask hv.1 hv.2) M
        (toEnv P (A.call concreteParams.m Y g).environment) (Y.curAt g : ZMod P) j := by
  have hclock : (A.call concreteParams.m Y g).clock = M := hM
  funext i
  cases i <;> simp only [cutoffInputRead, RowCallData.taskRead, dite_eq_left hv, hclock]
  rfl

/-- The rank input is the rank of the entry sizes of the candidate entries read on the row call,
also on a call that stores an invalid frame, where both are zero. -/
private theorem cutoffInputRead_rank {j : ℕ} {g : List ℕ} (hM : g.getD A.budget 0 = M) :
    cutoffInputRead P read p N ζBits ηBits c margin M Y A j g .rank =
      rankDigits (compatibleCapacity concreteParams.K (groups M) j)
        (CandidateRow.oldLen (compatibleCapacity concreteParams.K (groups M)) j +
          descCount concreteParams.m p.walk N (dyadicSlack (groups M) j))
        fun i =>
          entrySizeExpr.digits (candEntryRead P read p N ζBits ηBits c margin Y A j g i) := by
  have hclock : (A.call concreteParams.m Y g).clock = M := hM
  unfold cutoffInputRead candEntryRead RowCallData.taskRead
  by_cases hv : (A.call concreteParams.m Y g).task.frame.source ≠
      (A.call concreteParams.m Y g).task.frame.terminal ∧
      (A.call concreteParams.m Y g).task.frame.a ≤ (A.call concreteParams.m Y g).task.frame.t
  · simp only [dite_eq_left hv]
    rw [encodedCutoffOperand_rank, hclock]
  · simp only [dite_eq_right hv, digits_entrySizeExpr_zero, rankDigits_zero]

/-- **The entry size of a candidate** as a digit procedure: the compiled `entrySizeExpr` over the
candidate entry procedure `ce` (`CandEntryAt`) asked with the signal register set to `0` and to
`1` (`withPrimsBody`, with the primitives `k 0`, `k 1`) answers the entry size of the input
entry of the candidate in the index register. The frame asks the primitives on the budget `M` and
the group `j` of the request, where `k ν` gives `ν` (`hk`). The row call and the cursor do not
read the signal register, writing `0` or `1` to it keeps a request of the group, and it is below
the length of the requests of the group. -/
theorem entrySize_digitProc {ix : List ℕ → ℕ} {lf k : Fin 2 → ℕ} {ce J' B L s c₁ j : ℕ}
    (hc : Compiled Q pl ix lf [] entrySizeExpr)
    (hlf : ∀ ν, Q.body (lf ν) = withPrimsBody [(E.signal, k ν)] A.budget E.group ce)
    (hk : ∀ ν, (Q.prim (k ν)).f ([M, j], w) = ν)
    (hce : CandEntryAt P read p N ζBits ηBits c margin M Q w W G pl ce Ok Y A E J D α β c₁ j)
    (hsig : E.signal ∉ Y.cur :: A.regs Y)
    (hsw : ∀ g, E.At A Ok M j g → ∀ ν : Fin 2, E.At A Ok M j (write g E.signal ν))
    (hsi : E.signal ≠ E.index) (hg : ∀ g, E.At A Ok M j g → Small L s g)
    (hsl : ∀ g, E.At A Ok M j g → E.signal < g.length)
    (hsp : E.signal ≠ pl) (hbp : A.budget ≠ pl) (hgp : E.group ≠ pl) (hpl : pl < L)
    (hJ : J < 2 ^ s) (hs : 16 ≤ 2 ^ s)
    (hW : 4 * (2 * s + 1) ≤ W) (hG : L * (2 * s + 1) ≤ G) (hD : 8 ≤ D)
    (hWB : 16 * (2 * B + 1) ≤ W) (hB : J / 4 + 24 ≤ B) (hJ' : J' + 10 ≤ J) :
    DigitProc Q w W G pl (ix []) (E.At A Ok M j)
      (fun g t => (entrySizeExpr.digits (candEntryRead P read p N ζBits ηBits c margin Y A j g
        (g.getD E.index 0)) t).val) J' D
      (groupNeed α β c₁ M j + 4 * (2 * s + 1) + 1 + exprCost D entrySizeExpr) := by
  have hleaf : ∀ ν : Fin 2, True → DigitProc Q w W G pl (lf ν) (E.At A Ok M j)
      (fun g t => (candEntryRead P read p N ζBits ηBits c margin Y A j g (g.getD E.index 0) ν
        t).val) J D (groupNeed α β c₁ M j + 4 * (2 * s + 1) + 1) := by
    rintro ν -
    have hν : (ν : ℕ) < 2 ^ s := lt_of_lt_of_le ν.isLt (by omega)
    refine (withPrimsBody_digitProc (hlf ν) hce
      (fun g hA => by simpa [writes, hA.2.1, hA.2.2.1, hk] using hsw g hA ν)
      (fun g hA => ⟨hg g hA, by simpa [hA.2.1, hA.2.2.1, hk] using ⟨hsl g hA, hν⟩⟩)
      (by simpa using hsp) hbp hgp hpl hJ hs (by simpa using hW) hG).congr fun g hA => ?_
    funext t
    have hsν : E.signalAt (write g E.signal ν) = ν := by
      simp only [GroupArgIdx.signalAt, getD_write_self]
      fin_cases ν <;> rfl
    simp only [List.map_cons, List.map_nil, writes, hA.2.1, hA.2.2.1, hk, candEntryRead,
      (call_write hsig).1, (call_write hsig).2, getD_write_ne hsi.symm, hsν]
  refine Compiled.digitProc hleaf hD
    (fun g hA t ht => ((hg g hA).write hpl (by omega)).width_le.trans hG) hWB hB
    entrySizeExpr [] J' ⟨⟨trivial, trivial⟩, trivial, trivial⟩ hc
    (fun g _ => entrySizeExpr_valid fun _ => abs_streamVal_candEntryRead_le ..)
    (by simpa [exprNeed, entrySizeExpr] using hJ')

/-- **The rank input of a group** as a digit procedure: the rank procedure (`rankBody`) over the
entry size procedure `op` (`entrySize_digitProc`), with the candidate in the index register and
the second index in `ib`, answers the rank input of the threshold (`cutoffInputRead`) at the
requests of the group whose registers `rk` and `rn` hold the capacity of the group and the number
of its candidates. The two index registers are scratch for the requests and below the length of
the requests of the group. -/
theorem cutoffRank_digitProc {d op cm sw ps ib rk rn J' b L s j : ℕ}
    (hd : Q.body d = rankBody pl E.index ib rk rn cm ps) (hcm : Q.body cm = cmpBody pl op sw)
    (hsw : Q.body sw = swapBody E.index ib op) (hps : Q.body ps = posBody pl op)
    (hop : DigitProc Q w W G pl op (E.At A Ok M j) (fun g t => (entrySizeExpr.digits
      (candEntryRead P read p N ζBits ηBits c margin Y A j g (g.getD E.index 0)) t).val) J D b)
    (hix : ScratchReg Ok Y A s E.index) (hib : ScratchReg Ok Y A s ib) (hig : E.index ≠ E.group)
    (hbg : ib ≠ E.group) (hab : E.index ≠ ib) (hg : ∀ g, Ok g → Small L s g)
    (hil : ∀ g, E.At A Ok M j g → E.index < g.length ∧ ib < g.length)
    (hia : E.index ≠ pl) (hibp : ib ≠ pl) (hrk : rk ≠ pl) (hrn : rn ≠ pl) (hpl : pl < L)
    (hD : 2 ≤ D) (hM : J + 1024 ≤ 2 ^ s) (hW : 16 * (2 * s + 1) ≤ W) (hG : L * (2 * s + 1) ≤ G)
    (hJ : J' + 5 ≤ J) :
    DigitProc Q w W G pl d (fun g => E.At A Ok M j g ∧
        g.getD rk 0 = compatibleCapacity concreteParams.K (groups M) j ∧
        g.getD rn 0 = CandidateRow.oldLen (compatibleCapacity concreteParams.K (groups M)) j +
          descCount concreteParams.m p.walk N (dyadicSlack (groups M) j))
      (fun g t => (cutoffInputRead P read p N ζBits ηBits c margin M Y A j g .rank t).val) J' D
      (b + 5 * D + 19 * (2 * s + 1) + 49) := by
  have hvx : ∀ g, E.At A Ok M j g → ∀ a, |streamVal fun t => (entrySizeExpr.digits
      (candEntryRead P read p N ζBits ηBits c margin Y A j g a) t).val| ≤ 1 := fun g _ a =>
    abs_streamVal_entrySize_le j g a
  refine (rankBody_digitProc (x := fun g a t => (entrySizeExpr.digits
      (candEntryRead P read p N ζBits ηBits c margin Y A j g a) t).val) hcm hsw hop
    (fun g h a ha a' ha' => ⟨hib.at_write hbg (hix.at_write hig h.1
      (by have := (hg g h.1.1).getD_lt rn; omega)) (by have := (hg g h.1.1).getD_lt rn; omega),
      ?_⟩)
    (fun _ _ _ _ => isSignedStream_val _)
    (fun g h => ⟨(hil g h.1).1, (hil g h.1).2, hg g h.1.1⟩) hia hibp hab hpl
    hD hM hW hG hps hd (fun g h => by rw [h.2.1]; unfold compatibleCapacity; positivity)
    (fun g h a _ => (le_abs_self _).trans (hvx g h.1 a)) hrk hrn hJ).congr fun g h => ?_
  · simp only [candEntryRead_write hib.1, candEntryRead_write hix.1, getD_write_ne hab,
      getD_write_self]
  · funext t
    rw [cutoffInputRead_rank h.1.2.1, h.2.1, h.2.2, rankDigits, ofApprox]
    refine (toDig_val (diffDigit_isSignedStream ?_ (zeroPaddedRankApprox_isScaledApprox _ _
      fun i _ => isSignedStream_val _) t)).symm
    rw [abs_of_nonneg Finset.kthLargest_nonneg]
    exact Finset.kthLargest_le zero_le_one fun i _ => (le_abs_self _).trans (hvx g h.1 i)

/-- **The old default of a group** as a digit procedure: the delay by one place (`delayBody`) of
the default of the previous group (`prevDefaultBody` over the default procedure `df`,
`DefaultAt`) answers the old default input of the threshold (`cutoffInputRead`). At the first
group it asks no default procedure, so its budget there holds no need of a group. The group
register is scratch for the requests. -/
theorem cutoffOldDefault_digitProc {d pd df L s j : ℕ} (hd : Q.body d = delayBody pl pd 1)
    (hpd : Q.body pd = prevDefaultBody E.group df)
    (hdf : 0 < j →
      DefaultAt P read p N ζBits ηBits c margin M Q w W G pl df Ok Y A E J D α β c₀ (j - 1))
    (hgr : ScratchReg Ok Y A s E.group) (hg : ∀ g, Ok g → Small L s g)
    (hgp : E.group ≠ pl) (hpl : pl < L) (hM : J + 1024 ≤ 2 ^ s) (hW : 12 * (2 * s + 1) ≤ W)
    (hG : L * (2 * s + 1) ≤ G) :
    DigitProc Q w W G pl d (E.At A Ok M j)
      (fun g t => (cutoffInputRead P read p N ζBits ηBits c margin M Y A j g .oldDefault t).val)
      J D ((if j = 0 then 0 else groupNeed α β c₀ M (j - 1)) + 7 * (2 * s + 1) + 3) := by
  have hb : A.budget ≠ E.group := fun h => hgr.1 (by simp [h, RowArgIdx.regs])
  have hOd : ∀ g, E.At A Ok M j g → 0 < g.getD E.group 0 →
      0 < j ∧ E.At A Ok M (j - 1) (write g E.group (g.getD E.group 0 - 1)) := fun g hA hj => by
    have hjs := (hg g hA.1).getD_lt E.group
    rw [hA.2.2.1] at hj hjs ⊢
    exact ⟨hj, hgr.2 g hA.1 _ (by omega), by rw [getD_write_ne hb]; exact hA.2.1,
      getD_write_self .., by have := hA.2.2.2; omega⟩
  have h := delayBody_digitProc hd (prevDefaultBody_digitProc
    (Od := fun g => 0 < j ∧ E.At A Ok M (j - 1) g)
    (b := if j = 0 then 0 else groupNeed α β c₀ M (j - 1)) hpd (fun g h t ht => by
      simp only [Nat.pos_iff_ne_zero.1 h.1, ↓reduceIte]
      exact hdf h.1 g h.2 t ht) hOd (fun g hA => hg g hA.1)
    hgp hpl (by omega) (by omega) (by omega) hG) (fun _ _ => ?_) hM hW
  · refine (h.mono (by omega)).congr fun g hA => ?_
    funext t
    have hclock : (A.call concreteParams.m Y g).clock = M := hA.2.1
    simp only [hA.2.2.1, (call_write hgr.1).1, (call_write hgr.1).2]
    unfold cutoffInputRead RowCallData.taskRead
    by_cases hv : (A.call concreteParams.m Y g).task.frame.source ≠
        (A.call concreteParams.m Y g).task.frame.terminal ∧
        (A.call concreteParams.m Y g).task.frame.a ≤ (A.call concreteParams.m Y g).task.frame.t
    · simp only [dite_eq_left hv]
      rw [encodedCutoffOperand_oldDefault, hclock]
      rcases j with _ | j
      · simp [delayDigit, zeroDig]
      · rcases t with _ | t
        · simp [delayDigit, delayDigits, zeroDig]
        · simp [delayDigit, delayDigits]
    · simp [dite_eq_right hv, delayDigit, zeroDig]
  · intro t
    dsimp only
    split_ifs
    · exact isSignedStream_val (fun _ => zeroDig) t
    · exact isSignedStream_val _ t

/-- **The floor of a group** as a digit procedure: the digit `1` at the place in the register
`pr` (`unitVarBody`), with the register `rk` as its flag, answers the floor input of the threshold
(`cutoffInputRead`) at the requests of the group whose register `pr` holds the place of the floor
digit and whose register `rk` holds the capacity of the group, which is positive. -/
theorem cutoffFloor_digitProc {d pr rk b L s j : ℕ} (hd : Q.body d = unitVarBody pl rk pr)
    (hg : ∀ g, Ok g → Small L s g) (hpr : pr ≠ pl) (hrk : rk ≠ pl) (hpl : pl < L)
    (hJ : J < 2 ^ s) (hs : 8 ≤ 2 ^ s) (hW : 2 * (2 * s + 1) ≤ W) (hG : L * (2 * s + 1) ≤ G) :
    DigitProc Q w W G pl d (fun g => E.At A Ok M j g ∧ g.getD pr 0 =
        ηBits + 10 * dyadicSlack (groups M) j +
          retentionInputExp (c + 4 + margin) (dyadicSlack (groups M) j) ∧
        g.getD rk 0 = compatibleCapacity concreteParams.K (groups M) j)
      (fun g t => (cutoffInputRead P read p N ζBits ηBits c margin M Y A j g .floor t).val) J D
      b := by
  have hn : compatibleCapacity concreteParams.K (groups M) j ≠ 0 := by
    unfold compatibleCapacity
    positivity
  refine (unitVarBody_digitProc (V := 2 ^ s - 1) hd ⟨hrk.symm, hpr.symm⟩
    (fun g h => ⟨by have := (hg g h.1.1).getD_lt rk; omega,
      by have := (hg g h.1.1).getD_lt pr; omega⟩) (by omega) (by omega)
    (fun g h t ht => ((hg g h.1.1).write hpl (by omega)).width_le.trans hG) ?_).congr
    fun g h => ?_
  · have := Turing.MultiTapeTM.length_encNat_le_of_lt_two_pow (show 2 ^ s - 1 < 2 ^ s by omega)
    omega
  · funext t
    simp only [unitVarX, h.2.1, h.2.2, cutoffInputRead, retentionFloorDigit, unitBitDigit,
      ne_eq, hn, not_false_eq_true, true_and]
    split_ifs <;> rfl

/-- **The threshold inputs are in `[-1, 1]`**: the old default is zero or a default digit of the
clamped row, delayed; the floor is a single digit; and the rank is a zero-padded rank of entry
sizes in `[0, 1]`. A call that stores an invalid frame reads zero. -/
theorem abs_cutoffInputRead_le (j : ℕ) (g : List ℕ) (i : RetentionCutoffInput) :
    |streamVal fun t =>
      (cutoffInputRead P read p N ζBits ηBits c margin M Y A j g i t).val| ≤ 1 := by
  have hz : |streamVal fun _ : ℕ => (zeroDig.val : ℤ)| ≤ 1 := by simp [streamVal, zeroDig]
  cases i
  · unfold cutoffInputRead RowCallData.taskRead
    split_ifs
    · exact abs_streamVal_encodedCutoffOperand_le ..
    · exact hz
  · exact abs_streamVal_retentionFloorDigit_le ..
  · unfold cutoffInputRead RowCallData.taskRead
    split_ifs
    · exact abs_streamVal_encodedCutoffOperand_le ..
    · exact hz

/-- **A digit procedure in a three-register frame.** Inside a frame (`withPrimsBody`) that sets the
registers `pr`, `rk` and `rn` to `a₁`, `a₂` and `a₃` by the primitives `kp`, `kn`, `kc` on the
budget `M` and the group `j`, the procedure `q` answers the digits `x` of the request, if `x` does
not read the three registers (`hx`). The three registers are scratch for the requests and below
their length. -/
theorem framed_digitProc {x : List ℕ → ℕ → Dig} {q kp kn kc pr rk rn a₁ a₂ a₃ b L s j : ℕ}
    (hd : Q.body d = withPrimsBody [(pr, kp), (rk, kn), (rn, kc)] A.budget E.group q)
    (hkp : (Q.prim kp).f ([M, j], w) = a₁) (hkn : (Q.prim kn).f ([M, j], w) = a₂)
    (hkc : (Q.prim kc).f ([M, j], w) = a₃)
    (hq : DigitProc Q w W G pl q (fun g => E.At A Ok M j g ∧ g.getD pr 0 = a₁ ∧
      g.getD rk 0 = a₂ ∧ g.getD rn 0 = a₃) (fun g t => (x g t).val) J D b)
    (hx : ∀ g, E.At A Ok M j g → x (writes g [(pr, a₁), (rk, a₂), (rn, a₃)]) = x g)
    (hpr : ScratchReg Ok Y A s pr) (hrk : ScratchReg Ok Y A s rk) (hrn : ScratchReg Ok Y A s rn)
    (hreg : pr ≠ rk ∧ pr ≠ rn ∧ rk ≠ rn) (hgr : pr ≠ E.group ∧ rk ≠ E.group ∧ rn ≠ E.group)
    (hpl : pr ≠ pl ∧ rk ≠ pl ∧ rn ≠ pl ∧ A.budget ≠ pl ∧ E.group ≠ pl ∧ pl < L)
    (hg : ∀ g, Ok g → Small L s g)
    (hlen : ∀ g, E.At A Ok M j g → pr < g.length ∧ rk < g.length ∧ rn < g.length)
    (hv : a₁ < 2 ^ s ∧ a₂ < 2 ^ s ∧ a₃ < 2 ^ s) (hJ : J < 2 ^ s) (hs : 16 ≤ 2 ^ s)
    (hW : 6 * (2 * s + 1) ≤ W) (hG : L * (2 * s + 1) ≤ G) :
    DigitProc Q w W G pl d (E.At A Ok M j) (fun g t => (x g t).val) J D
      (b + 6 * (2 * s + 1) + 1) := by
  obtain ⟨hpr', hrk', hrn', hbp, hgp, hpl⟩ := hpl
  have hk : ∀ g, E.At A Ok M j g → [(pr, kp), (rk, kn), (rn, kc)].map (fun q =>
      (q.1, (Q.prim q.2).f ([g.getD A.budget 0, g.getD E.group 0], w))) =
        [(pr, a₁), (rk, a₂), (rn, a₃)] :=
    fun g h => by simp [hkp, hkn, hkc, h.2.1, h.2.2.1]
  have hrpl : ∀ q ∈ [(pr, kp), (rk, kn), (rn, kc)], q.1 ≠ pl := by simp [hpr', hrk', hrn']
  refine (withPrimsBody_digitProc hd hq (fun g h => ?_) (fun g h => ?_) hrpl hbp hgp hpl
    hJ hs hW hG).congr fun g h => ?_
  · rw [hk g h]
    simp only [writes]
    refine ⟨hrn.at_write hgr.2.2 (hrk.at_write hgr.2.1 (hpr.at_write hgr.1 h hv.1) hv.2.1) hv.2.2,
      ?_, ?_, getD_write_self ..⟩
    · rw [getD_write_ne hreg.2.1, getD_write_ne hreg.1, getD_write_self]
    · rw [getD_write_ne hreg.2.2, getD_write_self]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, hkp, hkn,
      hkc, h.2.1, h.2.2.1]
    exact ⟨hg g h.1, ⟨(hlen g h).1, hv.1⟩, ⟨(hlen g h).2.1, hv.2.1⟩, (hlen g h).2.2, hv.2.2⟩
  rw [hk g h, hx g h]

/-- **A threshold procedure meets its specification** (`CutoffExprAt`) at the group `j`: the
expression `e`, compiled with the root `ix []` over the old default procedure `lf .oldDefault`
(`cutoffOldDefault_digitProc`), the floor digit `lf .floor` (`cutoffFloor_digitProc`) and the rank
procedure `lf .rank` (`cutoffRank_digitProc`), asked inside a frame (`withPrimsBody`,
`framed_digitProc`) that sets the place `pr` of the floor digit, the capacity `rk` and the number
`rn` of candidates of the group by the primitives `kp`, `kn`, `kc`, asked on the budget `M` and the
group `j` of the request (`hkp`, `hkn`, `hkc`). The three registers are scratch for the requests and
below the length of the requests of the group. The threshold inputs are in `[-1, 1]`
(`abs_cutoffInputRead_le`), and `e` is valid on such inputs (`hev`). The need of the group pays the
leaves, the expression and the frame (`hneed`). -/
theorem cutoffExpr_cutoffExprAt {e : NumExpr RetentionCutoffInput} {ix : List ℕ → ℕ}
    {lf : RetentionCutoffInput → ℕ} {kp kn kc pr rk rn J' b B L s j : ℕ}
    (hd : Q.body d = withPrimsBody [(pr, kp), (rk, kn), (rn, kc)] A.budget E.group (ix []))
    (hkp : (Q.prim kp).f ([M, j], w) = ηBits + 10 * dyadicSlack (groups M) j +
      retentionInputExp (c + 4 + margin) (dyadicSlack (groups M) j))
    (hkn : (Q.prim kn).f ([M, j], w) = compatibleCapacity concreteParams.K (groups M) j)
    (hkc : (Q.prim kc).f ([M, j], w) =
      CandidateRow.oldLen (compatibleCapacity concreteParams.K (groups M)) j +
        descCount concreteParams.m p.walk N (dyadicSlack (groups M) j))
    (hc : Compiled Q pl ix lf [] e) (he : e.Plain fun _ => True)
    (hev : ∀ a : RetentionCutoffInput → ℝ, (∀ i, |a i| ≤ 1) → e.Valid a)
    (hold : DigitProc Q w W G pl (lf .oldDefault) (E.At A Ok M j) (fun g t =>
      (cutoffInputRead P read p N ζBits ηBits c margin M Y A j g .oldDefault t).val) J D b)
    (hfl : DigitProc Q w W G pl (lf .floor) (fun g => E.At A Ok M j g ∧ g.getD pr 0 =
        ηBits + 10 * dyadicSlack (groups M) j +
          retentionInputExp (c + 4 + margin) (dyadicSlack (groups M) j) ∧
        g.getD rk 0 = compatibleCapacity concreteParams.K (groups M) j)
      (fun g t => (cutoffInputRead P read p N ζBits ηBits c margin M Y A j g .floor t).val) J D b)
    (hrank : DigitProc Q w W G pl (lf .rank) (fun g => E.At A Ok M j g ∧
        g.getD rk 0 = compatibleCapacity concreteParams.K (groups M) j ∧
        g.getD rn 0 = CandidateRow.oldLen (compatibleCapacity concreteParams.K (groups M)) j +
          descCount concreteParams.m p.walk N (dyadicSlack (groups M) j))
      (fun g t => (cutoffInputRead P read p N ζBits ηBits c margin M Y A j g .rank t).val) J D b)
    (hpr : ScratchReg Ok Y A s pr) (hrk : ScratchReg Ok Y A s rk) (hrn : ScratchReg Ok Y A s rn)
    (hreg : pr ≠ rk ∧ pr ≠ rn ∧ rk ≠ rn) (hgr : pr ≠ E.group ∧ rk ≠ E.group ∧ rn ≠ E.group)
    (hpl : pr ≠ pl ∧ rk ≠ pl ∧ rn ≠ pl ∧ A.budget ≠ pl ∧ E.group ≠ pl ∧ pl < L)
    (hg : ∀ g, Ok g → Small L s g)
    (hlen : ∀ g, E.At A Ok M j g → pr < g.length ∧ rk < g.length ∧ rn < g.length)
    (hv : ηBits + 10 * dyadicSlack (groups M) j +
        retentionInputExp (c + 4 + margin) (dyadicSlack (groups M) j) < 2 ^ s ∧
      compatibleCapacity concreteParams.K (groups M) j < 2 ^ s ∧
      CandidateRow.oldLen (compatibleCapacity concreteParams.K (groups M)) j +
        descCount concreteParams.m p.walk N (dyadicSlack (groups M) j) < 2 ^ s)
    (hJ : J < 2 ^ s) (hs : 16 ≤ 2 ^ s) (hW : 6 * (2 * s + 1) ≤ W) (hG : L * (2 * s + 1) ≤ G)
    (hD : 8 ≤ D) (hWB : 16 * (2 * B + 1) ≤ W) (hB : J / 4 + 24 ≤ B) (hJ' : J' + exprNeed e ≤ J)
    (hneed : b + exprCost D e + 6 * (2 * s + 1) + 1 ≤ groupNeed α β c₀ M j) :
    CutoffExprAt P read p N ζBits ηBits c margin M Q w W G pl d Ok Y A E J' D α β c₀ e j := by
  have hleaf : ∀ i, True → DigitProc Q w W G pl (lf i) (fun g => E.At A Ok M j g ∧
      g.getD pr 0 = ηBits + 10 * dyadicSlack (groups M) j +
        retentionInputExp (c + 4 + margin) (dyadicSlack (groups M) j) ∧
      g.getD rk 0 = compatibleCapacity concreteParams.K (groups M) j ∧
      g.getD rn 0 = CandidateRow.oldLen (compatibleCapacity concreteParams.K (groups M)) j +
        descCount concreteParams.m p.walk N (dyadicSlack (groups M) j)) (fun g t =>
        (cutoffInputRead P read p N ζBits ηBits c margin M Y A j g i t).val) J D b := by
    rintro (_ | _ | _) -
    · exact hold.of_imp fun g h => h.1
    · exact hfl.of_imp fun g h => ⟨h.1, h.2.1, h.2.2.1⟩
    · exact hrank.of_imp fun g h => ⟨h.1, h.2.2⟩
  have hroot := Compiled.digitProc (x := fun g i =>
      cutoffInputRead P read p N ζBits ηBits c margin M Y A j g i) hleaf hD
    (fun g h t ht => ((hg g h.1.1).write hpl.2.2.2.2.2 (by omega)).width_le.trans hG) hWB hB
    e [] J' he hc (fun g _ => hev _ (abs_cutoffInputRead_le j g)) hJ'
  exact (framed_digitProc hd hkp hkn hkc hroot (fun g _ => by
    simp only [writes, cutoffInputRead_write hrn.1, cutoffInputRead_write hrk.1,
      cutoffInputRead_write hpr.1]) hpr hrk hrn hreg hgr hpl hg hlen hv (by omega) hs hW
    hG).mono hneed

end Specs

end Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
