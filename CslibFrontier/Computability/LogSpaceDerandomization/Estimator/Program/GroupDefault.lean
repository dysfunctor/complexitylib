/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.Program.GroupThreshold

/-!
# The default of a group

After a group, the default of the clamped row is the default expression `defaultQuarterExpr` over
the old default, the threshold of the group and the zero-padded rank of the first coordinates of
the candidate entries, shifted and clipped by `3 * d + 3` places for the slack `d` of the group
(`RetentionInputDigits.clampedDefaultDigits`, `encodedDefault_eq_shiftClip`). This file computes
it as a digit procedure of a group that meets `DefaultAt`.

The shift depends on the group, so the procedure shifts by a register (`clipVarBody`). A frame
(`withPrimsBody`) sets that register by a primitive of the budget and the group, together with the
two registers of the rank: the rank index `concreteParams.K` and the number of candidates of the
group.

`DefaultAt` reads zero on a call that stores an invalid frame, whereas the threshold reads the
floor there (`cutoffInputRead`). So the procedure meets `DefaultAt` for requests whose row call
stores a valid frame.

## Main results

* `encodedDefault_eq_shiftClip`: the default after a group as the shifted and clipped default
  expression.
* `default_defaultAt_of_valid`: the default procedure meets `DefaultAt` on valid frames.
-/

public section

namespace Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment

open Cslib.SignedDigitStream Cslib.RowCompression NormalizedMoments
open Cslib.LogSpaceDerandomization.FourthRootHierarchyParams
open Turing.CounterProgram Turing.CounterProgram.WithCalls Turing.CounterProgram.WithCalls.Digits

attribute [-simp] List.getD_eq_getElem?_getD

/-! ### The default after a group -/

section Task

variable {P : ℕ} [NeZero P] (read : DescriptorRead concreteParams.m) (p : EstimatorParams)
  (N ζBits ηBits c margin : ℕ) (τ : RowTask P concreteParams) (M : ℕ) (σ : Environment P 3)
  (x : ZMod P)

/-- **The inputs of the default expression** of the group `j`: the old default and the threshold
of the group (`encodedCutoffOperand`), and the zero-padded rank of the first coordinates of the
input entries of its candidates (`encodedCandidateEntry`). -/
@[expose] noncomputable def encodedDefaultOperand (j : ℕ) : DefaultDigitInput → ℕ → Dig
  | .oldDefault => encodedCutoffOperand read p N ζBits ηBits c margin τ M σ x j .oldDefault
  | .threshold => retentionThresholdExpr.digits
      (encodedCutoffOperand read p N ζBits ηBits c margin τ M σ x j)
  | .firstRank => rankDigits concreteParams.K
      (CandidateRow.oldLen (compatibleCapacity concreteParams.K (groups M)) j +
        descCount concreteParams.m p.walk N (dyadicSlack (groups M) j))
      fun i => encodedCandidateEntry read p N ζBits ηBits c margin τ M σ x j i 0

/-- The inputs of the default expression of the group `j` are the default operands
(`RetentionInputDigits.defaultOperand`) of the input digits of the group. -/
theorem defaultOperand_eq_encodedDefaultOperand (j : ℕ) :
    ((encodedGroupDigits read p N ζBits ηBits c margin τ M σ x j).input concreteParams.K M j
      (encodedIncrement read p N ζBits c margin τ M σ x j)).defaultOperand
      (retentionFloorDigit (c + 4 + margin) ηBits (dyadicSlack (groups M) j))
      ((encodedGroupDigits read p N ζBits ηBits c margin τ M σ x j).representatives
        (encodedCandidateRow read p N τ M σ x) concreteParams.K M j)
      (compatibleCapacity concreteParams.K (groups M) j) concreteParams.K
      ((encodedCandidateRow read p N τ M σ x).count
        (compatibleCapacity concreteParams.K (groups M)) j) =
      encodedDefaultOperand read p N ζBits ηBits c margin τ M σ x j := by
  funext i
  cases i
  · rfl
  · rfl
  · rw [RetentionInputDigits.defaultOperand, CandidateRow.count_eq, encodedDefaultOperand]
    refine congrArg (rankDigits _ _) (funext fun i => funext fun t => ?_)
    unfold RetentionInputDigits.firstRankOperand encodedCandidateEntry
    cases (encodedGroupDigits read p N ζBits ηBits c margin τ M σ x j).representatives
      (encodedCandidateRow read p N τ M σ x) concreteParams.K M j i <;> rfl

/-- **The default after the group `j`** is the default expression over its inputs
(`encodedDefaultOperand`), shifted and clipped by `3 * d + 3` places for the slack `d` of the
group. -/
theorem encodedDefault_eq_shiftClip (j : ℕ) :
    encodedDefault read p N ζBits ηBits c margin τ M σ x j =
      shiftClipDigit (3 * dyadicSlack (groups M) j + 3)
        (defaultQuarterExpr.digits (encodedDefaultOperand read p N ζBits ηBits c margin τ M σ x j))
    := by
  rw [encodedDefault_eq, ← defaultOperand_eq_encodedDefaultOperand]
  exact ClampedRowDigits.iterate_succ_defaultDigit ..

end Task

/-! ### The default procedure -/

section Specs

variable (P : ℕ) [Fact P.Prime] (read : DescriptorRead concreteParams.m) (p : EstimatorParams)
  (N ζBits ηBits c margin M : ℕ) (Y : RowCallIdx) (A : RowArgIdx)

/-- The inputs of the default expression of the group `j` read at the global registers `g`
(`encodedDefaultOperand` on the row call; on a call that stores an invalid frame the threshold is
the floor and the other inputs are zero). -/
@[expose] noncomputable def defaultInputRead (j : ℕ) (g : List ℕ) : DefaultDigitInput → ℕ → Dig
  | .oldDefault => cutoffInputRead P read p N ζBits ηBits c margin M Y A j g .oldDefault
  | .threshold => retentionThresholdExpr.digits
      (cutoffInputRead P read p N ζBits ηBits c margin M Y A j g)
  | .firstRank => rankDigits concreteParams.K
      (CandidateRow.oldLen (compatibleCapacity concreteParams.K (groups M)) j +
        descCount concreteParams.m p.walk N (dyadicSlack (groups M) j))
      fun i => candEntryRead P read p N ζBits ηBits c margin Y A j g i 0

variable {P read p N ζBits ηBits c margin M Y A}
variable {Q : WithCalls} {w : List Bool} {W G pl d : ℕ} {Ok : List ℕ → Prop} {E : GroupArgIdx}
  {J D α β c₀ : ℕ}

/-- The inputs of the default expression are in `[-1, 1]`. -/
theorem abs_defaultInputRead_le (j : ℕ) (g : List ℕ) (i : DefaultDigitInput) :
    |streamVal fun t =>
      (defaultInputRead P read p N ζBits ηBits c margin M Y A j g i t).val| ≤ 1 := by
  have h := abs_cutoffInputRead_le (P := P) (read := read) (p := p) (N := N) (ζBits := ζBits)
    (ηBits := ηBits) (c := c) (margin := margin) (M := M) (Y := Y) (A := A) j g
  cases i
  · exact h _
  · exact NumExpr.abs_streamVal_digits_le ⟨h _, h _, h _⟩
  · have he : ∀ a, |streamVal fun t =>
        (candEntryRead P read p N ζBits ηBits c margin Y A j g a 0 t).val| ≤ 1 := fun a =>
      abs_streamVal_candEntryRead_le ..
    rw [defaultInputRead, streamVal_rankDigits _ _ _ fun a _ => (le_abs_self _).trans (he a),
      abs_of_nonneg Finset.kthLargest_nonneg]
    exact Finset.kthLargest_le zero_le_one fun a _ => (le_abs_self _).trans (he a)

/-- The inputs of the default expression do not read a register outside the row call and the
cursor. -/
theorem defaultInputRead_write {r v j : ℕ} {g : List ℕ} (hr : r ∉ Y.cur :: A.regs Y) :
    defaultInputRead P read p N ζBits ηBits c margin M Y A j (write g r v) =
      defaultInputRead P read p N ζBits ηBits c margin M Y A j g := by
  funext i
  cases i <;> simp only [defaultInputRead, cutoffInputRead_write hr, candEntryRead_write hr]

/-- On a row call that stores a valid frame, the inputs of the default expression are those of the
task of the call (`encodedDefaultOperand`). -/
theorem defaultInputRead_eq_of_valid {j : ℕ} {g : List ℕ} (hM : g.getD A.budget 0 = M)
    (hv : (A.call concreteParams.m Y g).task.frame.source ≠
        (A.call concreteParams.m Y g).task.frame.terminal ∧
      (A.call concreteParams.m Y g).task.frame.a ≤ (A.call concreteParams.m Y g).task.frame.t) :
    defaultInputRead P read p N ζBits ηBits c margin M Y A j g =
      encodedDefaultOperand read p N ζBits ηBits c margin
        ((A.call concreteParams.m Y g).task.toTask hv.1 hv.2) M
        (toEnv P (A.call concreteParams.m Y g).environment) (Y.curAt g : ZMod P) j := by
  have hclock : (A.call concreteParams.m Y g).clock = M := hM
  funext i
  cases i <;> simp only [defaultInputRead, encodedDefaultOperand, cutoffInputRead_eq_of_valid hM hv,
    candEntryRead, RowCallData.taskRead, dite_eq_left hv, hclock]

/-- On a row call that stores a valid frame, the default after the group `j` is the shifted and
clipped default expression over the inputs read at the global registers. -/
private theorem taskRead_encodedDefault {j : ℕ} {g : List ℕ} (hM : g.getD A.budget 0 = M)
    (hv : (A.call concreteParams.m Y g).task.frame.source ≠
        (A.call concreteParams.m Y g).task.frame.terminal ∧
      (A.call concreteParams.m Y g).task.frame.a ≤ (A.call concreteParams.m Y g).task.frame.t) :
    RowCallData.taskRead P (A.call concreteParams.m Y g) (fun τ M' σ =>
      encodedDefault read p N ζBits ηBits c margin τ M' σ (Y.curAt g : ZMod P) j)
        (fun _ => zeroDig) = shiftClipDigit (3 * dyadicSlack (groups M) j + 3)
          (defaultQuarterExpr.digits
            (defaultInputRead P read p N ζBits ηBits c margin M Y A j g)) := by
  have hclock : (A.call concreteParams.m Y g).clock = M := hM
  simp only [RowCallData.taskRead, dite_eq_left hv, hclock, encodedDefault_eq_shiftClip,
    defaultInputRead_eq_of_valid hM hv]

/-- **A shifted and clipped expression in a frame.** Inside a frame (`withPrimsBody`) that sets
the shift `gv` to `v` and the registers `rk` and `rn` to `concreteParams.K` and `n` (by the
primitives `kv`, `kk`, `kc` on the budget `M` and the group `j`), the procedure `cl` shifts and
clips by `gv` (`clipVarBody`) the expression `e` compiled with the root `ix []` over leaves that
answer the inputs `inp` at the registers of the frame (`framed_digitProc`). The inputs do not read
the three registers (`hinp`). The three registers are scratch for the requests and below their
length; the shift fits a register because the leaves answer beyond it (`hJ`, `hs`). -/
theorem framedClip_digitProc {ι : Type} {e : NumExpr ι} {inp : List ℕ → ι → ℕ → Dig}
    {ix : List ℕ → ℕ} {lf : ι → ℕ} {cl kv kk kc gv rk rn v n J' b B L s j : ℕ}
    (hd : Q.body d = withPrimsBody [(gv, kv), (rk, kk), (rn, kc)] A.budget E.group cl)
    (hcl : Q.body cl = clipVarBody pl (ix []) gv) (hkv : (Q.prim kv).f ([M, j], w) = v)
    (hkk : (Q.prim kk).f ([M, j], w) = concreteParams.K) (hkc : (Q.prim kc).f ([M, j], w) = n)
    (hc : Compiled Q pl ix lf [] e) (he : e.Plain fun _ => True)
    (hleaf : ∀ i, DigitProc Q w W G pl (lf i) (fun g => E.At A Ok M j g ∧ g.getD gv 0 = v ∧
      g.getD rk 0 = concreteParams.K ∧ g.getD rn 0 = n) (fun g t => (inp g i t).val) J' D b)
    (hev : ∀ g, E.At A Ok M j g → e.Valid fun i => streamVal fun t => (inp g i t).val)
    (hinp : ∀ g, E.At A Ok M j g →
      inp (writes g [(gv, v), (rk, concreteParams.K), (rn, n)]) = inp g)
    (hgv : ScratchReg Ok Y A s gv) (hrk : ScratchReg Ok Y A s rk) (hrn : ScratchReg Ok Y A s rn)
    (hreg : gv ≠ rk ∧ gv ≠ rn ∧ rk ≠ rn) (hgr : gv ≠ E.group ∧ rk ≠ E.group ∧ rn ≠ E.group)
    (hpl : gv ≠ pl ∧ rk ≠ pl ∧ rn ≠ pl ∧ A.budget ≠ pl ∧ E.group ≠ pl ∧ pl < L)
    (hg : ∀ g, Ok g → Small L s g)
    (hlen : ∀ g, E.At A Ok M j g → gv < g.length ∧ rk < g.length ∧ rn < g.length)
    (hv : concreteParams.K < 2 ^ s ∧ n < 2 ^ s)
    (hs : J' + 1024 ≤ 2 ^ s) (hW : 12 * (2 * s + 1) ≤ W) (hG : L * (2 * s + 1) ≤ G)
    (hD : 8 ≤ D) (hWB : 16 * (2 * B + 1) ≤ W) (hB : J' / 4 + 24 ≤ B)
    (hJ : J + v + 5 + exprNeed e ≤ J') :
    DigitProc Q w W G pl d (E.At A Ok M j) (fun g t => (shiftClipDigit v (e.digits (inp g)) t).val)
      J D (b + exprCost D e + (v + 5) * D + 127 + 6 * (2 * s + 1) + 1) := by
  have hroot := Compiled.digitProc (fun i (_ : True) => hleaf i) hD
    (fun g h t ht => ((hg g h.1.1).write hpl.2.2.2.2.2 (by omega)).width_le.trans hG) hWB hB
    e [] (J + v + 5) he hc (fun g h => hev g h.1) hJ
  have hclip := clipVarBody_digitProc (V := v) (M := s) hcl hroot
    (fun _ _ => isSignedStream_val _) hpl.1 (fun g h => h.2.1.le) (by omega) (by omega) hW le_rfl
  refine framed_digitProc hd hkv hkk hkc (hclip.congr fun g h => funext fun t => ?_)
    (fun g h => by simp only [hinp g h]) hgv hrk hrn hreg hgr hpl hg hlen
    ⟨by omega, hv⟩ (by omega) (by omega) (by omega) hG
  rw [h.2.1]
  exact (toDig_val (diffDigit_isSignedStream (abs_shiftClipVal_le_one _ _)
    (shiftClipApprox_isScaledApprox _ (isSignedStream_val _)) t)).symm

/-- **The default procedure of a group meets `DefaultAt` on valid frames** at the group `j`, given
its three leaves: inside a frame (`withPrimsBody`) that sets the shift `gv` to `3 * d + 3` for the
slack `d` of the group, and the registers `rk` and `rn` of the rank to `concreteParams.K` and the
number of candidates of the group (by the primitives `kv`, `kk`, `kc` on the budget `M` and the
group `j`), the procedure `cl` shifts and clips by `gv` (`clipVarBody`) the expression
`defaultQuarterExpr` compiled with the root `ix []` over three leaves (`framedClip_digitProc`): the
old default (`cutoffOldDefault_digitProc`), a threshold procedure (`CutoffExprAt
retentionThresholdExpr`) and the rank of the first coordinates of the candidate entries. The row
call of every request stores a valid frame (`hvalid`). The three registers are scratch for the
requests and below their length. The leaves answer at `J'`, which leaves room for the shift and the
expression (`hJ`), and the need of the group pays the leaves, the expression, the clip and the frame
(`hneed`). -/
theorem default_defaultAt_of_valid {ix : List ℕ → ℕ} {lf : DefaultDigitInput → ℕ}
    {cl kv kk kc gv rk rn J' b B L s c₁ j : ℕ}
    (hd : Q.body d = withPrimsBody [(gv, kv), (rk, kk), (rn, kc)] A.budget E.group cl)
    (hcl : Q.body cl = clipVarBody pl (ix []) gv)
    (hkv : (Q.prim kv).f ([M, j], w) = 3 * dyadicSlack (groups M) j + 3)
    (hkk : (Q.prim kk).f ([M, j], w) = concreteParams.K)
    (hkc : (Q.prim kc).f ([M, j], w) =
      CandidateRow.oldLen (compatibleCapacity concreteParams.K (groups M)) j +
        descCount concreteParams.m p.walk N (dyadicSlack (groups M) j))
    (hc : Compiled Q pl ix lf [] defaultQuarterExpr)
    (hold : DigitProc Q w W G pl (lf .oldDefault) (E.At A Ok M j) (fun g t =>
      (cutoffInputRead P read p N ζBits ηBits c margin M Y A j g .oldDefault t).val) J' D b)
    (hth : CutoffExprAt P read p N ζBits ηBits c margin M Q w W G pl (lf .threshold) Ok Y A E J'
      D α β c₁ retentionThresholdExpr j)
    (hfr : DigitProc Q w W G pl (lf .firstRank) (fun g => E.At A Ok M j g ∧
        g.getD rk 0 = concreteParams.K ∧
        g.getD rn 0 = CandidateRow.oldLen (compatibleCapacity concreteParams.K (groups M)) j +
          descCount concreteParams.m p.walk N (dyadicSlack (groups M) j))
      (fun g t => (rankDigits concreteParams.K
        (CandidateRow.oldLen (compatibleCapacity concreteParams.K (groups M)) j +
          descCount concreteParams.m p.walk N (dyadicSlack (groups M) j))
        (fun i => candEntryRead P read p N ζBits ηBits c margin Y A j g i 0) t).val) J' D b)
    (hvalid : ∀ g, E.At A Ok M j g → (A.call concreteParams.m Y g).task.frame.source ≠
        (A.call concreteParams.m Y g).task.frame.terminal ∧
      (A.call concreteParams.m Y g).task.frame.a ≤ (A.call concreteParams.m Y g).task.frame.t)
    (hgv : ScratchReg Ok Y A s gv) (hrk : ScratchReg Ok Y A s rk) (hrn : ScratchReg Ok Y A s rn)
    (hreg : gv ≠ rk ∧ gv ≠ rn ∧ rk ≠ rn) (hgr : gv ≠ E.group ∧ rk ≠ E.group ∧ rn ≠ E.group)
    (hpl : gv ≠ pl ∧ rk ≠ pl ∧ rn ≠ pl ∧ A.budget ≠ pl ∧ E.group ≠ pl ∧ pl < L)
    (hg : ∀ g, Ok g → Small L s g)
    (hlen : ∀ g, E.At A Ok M j g → gv < g.length ∧ rk < g.length ∧ rn < g.length)
    (hv : concreteParams.K < 2 ^ s ∧
      CandidateRow.oldLen (compatibleCapacity concreteParams.K (groups M)) j +
        descCount concreteParams.m p.walk N (dyadicSlack (groups M) j) < 2 ^ s)
    (hs : J' + 1024 ≤ 2 ^ s) (hW : 12 * (2 * s + 1) ≤ W) (hG : L * (2 * s + 1) ≤ G)
    (hD : 8 ≤ D) (hWB : 16 * (2 * B + 1) ≤ W) (hB : J' / 4 + 24 ≤ B)
    (hJ : J + (3 * dyadicSlack (groups M) j + 3) + 5 + exprNeed defaultQuarterExpr ≤ J')
    (hb : groupNeed α β c₁ M j ≤ b)
    (hneed : b + exprCost D defaultQuarterExpr + (3 * dyadicSlack (groups M) j + 3 + 5) * D + 127 +
      6 * (2 * s + 1) + 1 ≤ groupNeed α β c₀ M j) :
    DefaultAt P read p N ζBits ηBits c margin M Q w W G pl d Ok Y A E J D α β c₀ j := by
  refine ((framedClip_digitProc (inp := defaultInputRead P read p N ζBits ηBits c margin M Y A j)
    hd hcl hkv hkk hkc hc
    (by simp [defaultQuarterExpr, NumExpr.Plain]) (fun i => ?_)
    (fun g _ => defaultQuarterExpr_valid _ (abs_defaultInputRead_le j g))
    (fun g _ => by simp only [writes, defaultInputRead_write hrn.1, defaultInputRead_write hrk.1,
      defaultInputRead_write hgv.1])
    hgv hrk hrn hreg hgr hpl hg hlen hv hs hW hG hD hWB hB hJ).mono hneed).congr fun g h => ?_
  · cases i
    · exact hold.of_imp fun g h => h.1
    · exact (hth.mono hb).of_imp fun g h => h.1
    · exact hfr.of_imp fun g h => ⟨h.1, h.2.2⟩
  · funext t
    rw [taskRead_encodedDefault h.2.1 (hvalid g h)]

end Specs

end Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
