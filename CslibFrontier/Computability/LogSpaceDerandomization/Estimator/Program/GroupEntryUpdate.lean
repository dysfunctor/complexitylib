/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.Program.GroupDefault

/-!
# The entry update of a candidate of a group

After a group, the coordinate `ν` of the entry at the representative of a candidate is the entry
update expression `entryUpdateExpr` over four inputs, shifted and clipped by `3 * d + 7` places
for the slack `d` of the group (`RetentionInputDigits.clampedEntryDigits`). The inputs are:
- the half entry size of the input entry of the candidate;
- the threshold of the group;
- the coordinate `ν` of the input entry;
- the unclamped next default for `ν = 0`, and zero for `ν = 1`.

This file names that update at a candidate (`encodedEntryUpdate`,
`coordinate_eq_encodedEntryUpdate`) and computes it as a digit procedure of a group
(`EntryUpdateAt`). As for the default (`default_defaultAt_of_valid`), a frame sets the shift and
the two registers of the rank, and the procedure shifts and clips by a register (`clipVarBody`,
`framedClip_digitProc`). It meets the specification for requests whose row call stores a valid
frame.

## Main definitions

* `encodedEntryOperand`, `encodedEntryUpdate`: the inputs of the entry update of a candidate, and
  the update.
* `EntryUpdateAt`: the specification at one group, for the candidate in the index register.

## Main results

* `coordinate_eq_encodedEntryUpdate`: the coordinate after a group at the representative of a
  candidate is its entry update.
* `entryUpdate_entryUpdateAt`: the entry update procedure meets `EntryUpdateAt`.
-/

public section

namespace Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment

open Cslib.SignedDigitStream Cslib.RowCompression NormalizedMoments
open Cslib.LogSpaceDerandomization.FourthRootHierarchyParams
open Turing.CounterProgram Turing.CounterProgram.WithCalls Turing.CounterProgram.WithCalls.Digits

attribute [-simp] List.getD_eq_getElem?_getD

/-! ### The entry update of a candidate -/

section Task

variable {P : ℕ} [NeZero P] (read : DescriptorRead concreteParams.m) (p : EstimatorParams)
  (N ζBits ηBits c margin : ℕ) (τ : RowTask P concreteParams) (M : ℕ) (σ : Environment P 3)
  (x : ZMod P)

/-- **The inputs of the entry update** of the coordinate `ν` at the candidate `c'` of the group
`j` (`entryUpdateInputs`): its input entry (`encodedCandidateEntry`), the threshold of the group
(`encodedCutoffOperand`), and the unclamped next default (`encodedDefaultOperand`). -/
@[expose] noncomputable def encodedEntryOperand (j c' : ℕ) (ν : Fin 2) :
    EntryUpdateInput → ℕ → Dig :=
  entryUpdateInputs (encodedCandidateEntry read p N ζBits ηBits c margin τ M σ x j c')
    (retentionThresholdExpr.digits (encodedCutoffOperand read p N ζBits ηBits c margin τ M σ x j))
    (defaultQuarterExpr.digits (encodedDefaultOperand read p N ζBits ηBits c margin τ M σ x j)) ν

/-- **The entry update** of the coordinate `ν` at the candidate `c'` of the group `j`: the entry
update expression over its inputs, shifted and clipped by `3 * d + 7` places for the slack `d` of
the group. It is total: for a candidate without a representative the input entry is zero, and the
update is the contribution of the next default alone, nonzero at `ν = 0` because the threshold,
and with it the default, has a positive floor (see the example below). Only candidates with a
representative are coordinates of the next row (`coordinate_eq_encodedEntryUpdate`). -/
@[expose] noncomputable def encodedEntryUpdate (j c' : ℕ) (ν : Fin 2) : ℕ → Dig :=
  shiftClipDigit (3 * dyadicSlack (groups M) j + 7)
    (entryUpdateExpr.digits (encodedEntryOperand read p N ζBits ηBits c margin τ M σ x j c' ν))

/-- **The coordinate after a group is the entry update**: at the representative `y` of the
candidate `c'` of the group `j`, the coordinate `ν` after the group is the entry update of `c'`. -/
theorem coordinate_eq_encodedEntryUpdate {j c' : ℕ} {y : ZMod P}
    (hy : (encodedGroupDigits read p N ζBits ηBits c margin τ M σ x j).representatives
      (encodedCandidateRow read p N τ M σ x) concreteParams.K M j c' = some y) (ν : Fin 2) :
    (encodedGroupDigits read p N ζBits ηBits c margin τ M σ x (j + 1)).coordinate y ν =
      encodedEntryUpdate read p N ζBits ηBits c margin τ M σ x j c' ν := by
  have he : ∀ ν', encodedCandidateEntry read p N ζBits ηBits c margin τ M σ x j c' ν' =
      ((encodedGroupDigits read p N ζBits ηBits c margin τ M σ x j).input concreteParams.K M j
        (encodedIncrement read p N ζBits c margin τ M σ x j)).entry y ν' := fun ν' => by
    rw [encodedCandidateEntry, hy, Option.elim_some]
  have hop : ((encodedGroupDigits read p N ζBits ηBits c margin τ M σ x j).input
      concreteParams.K M j (encodedIncrement read p N ζBits c margin τ M σ x j)).entryUpdateOperand
      (retentionFloorDigit (c + 4 + margin) ηBits (dyadicSlack (groups M) j))
      ((encodedGroupDigits read p N ζBits ηBits c margin τ M σ x j).representatives
        (encodedCandidateRow read p N τ M σ x) concreteParams.K M j)
      (compatibleCapacity concreteParams.K (groups M) j) concreteParams.K
      ((encodedCandidateRow read p N τ M σ x).count
        (compatibleCapacity concreteParams.K (groups M)) j)
      (((encodedGroupDigits read p N ζBits ηBits c margin τ M σ x j).input concreteParams.K M j
        (encodedIncrement read p N ζBits c margin τ M σ x j)).entry y) ν =
      encodedEntryOperand read p N ζBits ηBits c margin τ M σ x j c' ν := by
    rw [RetentionInputDigits.entryUpdateOperand, encodedEntryOperand,
      RetentionInputDigits.defaultQuarterDigits, defaultOperand_eq_encodedDefaultOperand,
      show encodedCandidateEntry read p N ζBits ηBits c margin τ M σ x j c' = _ from funext he]
    rfl
  rw [encodedEntryUpdate, ← hop, encodedGroupDigits, ClampedRowDigits.iterate_succ_coordinate,
    RetentionInputDigits.clampedEntryDigits, RetentionInputDigits.entryUpdateDigits,
    encodedGroupDigits]

/-- **Without a representative** the entry update is the default contribution alone: with zero half
entry size and coordinate and a nonnegative threshold, the update expression is a sixteenth of
the next default. -/
example (a : EntryUpdateInput → ℝ) (hs : a .halfSize = 0) (hc : a .coordinate = 0)
    (ht : 0 ≤ a .threshold) : entryUpdateExpr.eval a = a .quarterDefault / 16 := by
  have h0 : max (-(1 / 2 * a .threshold)) 0 = (0 : ℝ) := max_eq_right (by linarith)
  norm_num [entryUpdateExpr, NumExpr.eval, hs, hc, h0, max_eq_left (min_le_right _ (0 : ℝ))]
  ring

end Task

/-! ### The entry update procedure -/

section Specs

variable (P : ℕ) [Fact P.Prime] (read : DescriptorRead concreteParams.m) (p : EstimatorParams)
  (N ζBits ηBits c margin M : ℕ) (Q : WithCalls) (w : List Bool) (W G pl d : ℕ)
  (Ok : List ℕ → Prop) (Y : RowCallIdx) (A : RowArgIdx) (E : GroupArgIdx) (J D α β c₀ : ℕ)

/-- **The entry update procedure of a group.** At the budget `M` and the scheduled group `j`, the
procedure `d` answers the entry update (`encodedEntryUpdate`) of the coordinate in the signal
register at the candidate in the index register; zero on a call that stores an invalid frame. For
a candidate without a representative it answers the default contribution of
`encodedEntryUpdate`, not zero; the selection of the updated entries asks it only at retained
candidates, which have a representative. -/
@[expose] def EntryUpdateAt (j : ℕ) : Prop :=
  DigitProc Q w W G pl d (E.At A Ok M j)
    (fun g t => (RowCallData.taskRead P (A.call concreteParams.m Y g) (fun τ M' σ =>
      encodedEntryUpdate read p N ζBits ηBits c margin τ M' σ (Y.curAt g : ZMod P) j
        (g.getD E.index 0) (E.signalAt g)) fun _ => zeroDig) t |>.val) J D (groupNeed α β c₀ M j)

/-- The inputs of the entry update of the group `j` read at the global registers `g`, for the
candidate in the index register and the coordinate in the signal register. -/
private noncomputable def entryInputRead (j : ℕ) (g : List ℕ) : EntryUpdateInput → ℕ → Dig :=
  entryUpdateInputs (candEntryRead P read p N ζBits ηBits c margin Y A j g (g.getD E.index 0))
    (retentionThresholdExpr.digits (cutoffInputRead P read p N ζBits ηBits c margin M Y A j g))
    (defaultQuarterExpr.digits (defaultInputRead P read p N ζBits ηBits c margin M Y A j g))
    (E.signalAt g)

variable {P read p N ζBits ηBits c margin M Q w W G pl d Ok Y A E J D α β c₀}

/-- The inputs of the entry update are in `[-1, 1]`. -/
private theorem abs_entryInputRead_le (j : ℕ) (g : List ℕ) (i : EntryUpdateInput) :
    |streamVal fun t =>
      (entryInputRead P read p N ζBits ηBits c margin M Y A E j g i t).val| ≤ 1 := by
  have he := fun ν => abs_streamVal_candEntryRead_le (P := P) (read := read) (p := p) (N := N)
    (ζBits := ζBits) (ηBits := ηBits) (c := c) (margin := margin) (Y := Y) (A := A) j g
    (g.getD E.index 0) ν
  have h := abs_cutoffInputRead_le (P := P) (read := read) (p := p) (N := N) (ζBits := ζBits)
    (ηBits := ηBits) (c := c) (margin := margin) (M := M) (Y := Y) (A := A) j g
  cases i
  · exact NumExpr.abs_streamVal_digits_le (NumExpr.valid_halfAdd
      (entrySizeExpr_valid he) (by simp [NumExpr.Valid]))
  · exact NumExpr.abs_streamVal_digits_le ⟨h _, h _, h _⟩
  · exact he _
  · simp only [entryInputRead, entryUpdateInputs]
    split_ifs
    · exact NumExpr.abs_streamVal_digits_le
        (defaultQuarterExpr_valid _ (abs_defaultInputRead_le j g))
    · simp [streamVal, zeroDig]

/-- On a row call that stores a valid frame, the entry update of the group `j` at the candidate
in the index register is the shifted and clipped entry update expression over the inputs read at
the global registers. -/
private theorem taskRead_encodedEntryUpdate {j : ℕ} {g : List ℕ} (hM : g.getD A.budget 0 = M)
    (hv : (A.call concreteParams.m Y g).task.frame.source ≠
        (A.call concreteParams.m Y g).task.frame.terminal ∧
      (A.call concreteParams.m Y g).task.frame.a ≤ (A.call concreteParams.m Y g).task.frame.t) :
    RowCallData.taskRead P (A.call concreteParams.m Y g) (fun τ M' σ =>
      encodedEntryUpdate read p N ζBits ηBits c margin τ M' σ (Y.curAt g : ZMod P) j
        (g.getD E.index 0) (E.signalAt g)) (fun _ => zeroDig) =
      shiftClipDigit (3 * dyadicSlack (groups M) j + 7)
        (entryUpdateExpr.digits (entryInputRead P read p N ζBits ηBits c margin M Y A E j g)) := by
  have hclock : (A.call concreteParams.m Y g).clock = M := hM
  simp only [RowCallData.taskRead, dite_eq_left hv, hclock, encodedEntryUpdate, encodedEntryOperand,
    entryInputRead, cutoffInputRead_eq_of_valid hM hv, defaultInputRead_eq_of_valid hM hv]
  delta candEntryRead
  simp only [RowCallData.taskRead, dite_eq_left hv, hclock]

/-- The inputs of the entry update do not read a register outside the row call, the cursor, the
index and the signal. -/
private theorem entryInputRead_write {r v j : ℕ} {g : List ℕ} (hr : r ∉ Y.cur :: A.regs Y)
    (hi : E.index ≠ r) (hs : E.signal ≠ r) :
    entryInputRead P read p N ζBits ηBits c margin M Y A E j (write g r v) =
      entryInputRead P read p N ζBits ηBits c margin M Y A E j g := by
  have hsig : E.signalAt (write g r v) = E.signalAt g := by
    simp only [GroupArgIdx.signalAt, getD_write_ne hs]
  simp only [entryInputRead, cutoffInputRead_write hr, candEntryRead_write hr,
    defaultInputRead_write hr, getD_write_ne hi, hsig]

/-- **The entry update procedure of a group meets `EntryUpdateAt`** at the group `j`: inside a
frame that sets the shift `gv` to `3 * d + 7` for the slack `d` of the group, and the registers
`rk` and `rn` of the rank to `concreteParams.K` and the number of candidates of the group, the
procedure `cl` shifts and clips by `gv` the expression `entryUpdateExpr` compiled with the root
`ix []` over four leaves (`framedClip_digitProc`): the half entry size of the candidate entry, a
threshold procedure (`CutoffExprAt retentionThresholdExpr`), the candidate entry procedure
(`CandEntryAt`), and the unclamped next default for the signal `0` (zero for the signal `1`). The
row call of every request stores a valid frame (`hvalid`). The three registers are scratch for the
requests, below their length, and other than the index and signal registers. The leaves answer at
`J'`, which leaves room for the shift and the expression (`hJ`), and the need of the group pays the
leaves, the expression, the clip and the frame (`hneed`). -/
theorem entryUpdate_entryUpdateAt {ix : List ℕ → ℕ} {lf : EntryUpdateInput → ℕ}
    {cl kv kk kc gv rk rn J' b B L s c₁ c₂ j : ℕ}
    (hd : Q.body d = withPrimsBody [(gv, kv), (rk, kk), (rn, kc)] A.budget E.group cl)
    (hcl : Q.body cl = clipVarBody pl (ix []) gv)
    (hkv : (Q.prim kv).f ([M, j], w) = 3 * dyadicSlack (groups M) j + 7)
    (hkk : (Q.prim kk).f ([M, j], w) = concreteParams.K)
    (hkc : (Q.prim kc).f ([M, j], w) =
      CandidateRow.oldLen (compatibleCapacity concreteParams.K (groups M)) j +
        descCount concreteParams.m p.walk N (dyadicSlack (groups M) j))
    (hc : Compiled Q pl ix lf [] entryUpdateExpr)
    (hhalf : DigitProc Q w W G pl (lf .halfSize) (E.At A Ok M j) (fun g t => (halfSizeDigits
      (candEntryRead P read p N ζBits ηBits c margin Y A j g (g.getD E.index 0)) t).val) J' D b)
    (hth : CutoffExprAt P read p N ζBits ηBits c margin M Q w W G pl (lf .threshold) Ok Y A E J'
      D α β c₁ retentionThresholdExpr j)
    (hce : CandEntryAt P read p N ζBits ηBits c margin M Q w W G pl (lf .coordinate) Ok Y A E J'
      D α β c₂ j)
    (hqd : DigitProc Q w W G pl (lf .quarterDefault) (fun g => E.At A Ok M j g ∧
        g.getD rk 0 = concreteParams.K ∧
        g.getD rn 0 = CandidateRow.oldLen (compatibleCapacity concreteParams.K (groups M)) j +
          descCount concreteParams.m p.walk N (dyadicSlack (groups M) j))
      (fun g t => ((if E.signalAt g = 0 then defaultQuarterExpr.digits
        (defaultInputRead P read p N ζBits ηBits c margin M Y A j g) else fun _ => zeroDig) t).val)
      J' D b)
    (hvalid : ∀ g, E.At A Ok M j g → (A.call concreteParams.m Y g).task.frame.source ≠
        (A.call concreteParams.m Y g).task.frame.terminal ∧
      (A.call concreteParams.m Y g).task.frame.a ≤ (A.call concreteParams.m Y g).task.frame.t)
    (hgv : ScratchReg Ok Y A s gv) (hrk : ScratchReg Ok Y A s rk) (hrn : ScratchReg Ok Y A s rn)
    (hreg : gv ≠ rk ∧ gv ≠ rn ∧ rk ≠ rn) (hgr : gv ≠ E.group ∧ rk ≠ E.group ∧ rn ≠ E.group)
    (hix : E.index ≠ gv ∧ E.index ≠ rk ∧ E.index ≠ rn)
    (hsg : E.signal ≠ gv ∧ E.signal ≠ rk ∧ E.signal ≠ rn)
    (hpl : gv ≠ pl ∧ rk ≠ pl ∧ rn ≠ pl ∧ A.budget ≠ pl ∧ E.group ≠ pl ∧ pl < L)
    (hg : ∀ g, Ok g → Small L s g)
    (hlen : ∀ g, E.At A Ok M j g → gv < g.length ∧ rk < g.length ∧ rn < g.length)
    (hv : concreteParams.K < 2 ^ s ∧
      CandidateRow.oldLen (compatibleCapacity concreteParams.K (groups M)) j +
        descCount concreteParams.m p.walk N (dyadicSlack (groups M) j) < 2 ^ s)
    (hs : J' + 1024 ≤ 2 ^ s) (hW : 12 * (2 * s + 1) ≤ W) (hG : L * (2 * s + 1) ≤ G)
    (hD : 8 ≤ D) (hWB : 16 * (2 * B + 1) ≤ W) (hB : J' / 4 + 24 ≤ B)
    (hJ : J + (3 * dyadicSlack (groups M) j + 7) + 5 + exprNeed entryUpdateExpr ≤ J')
    (hb : groupNeed α β c₁ M j ≤ b ∧ groupNeed α β c₂ M j ≤ b)
    (hneed : b + exprCost D entryUpdateExpr + (3 * dyadicSlack (groups M) j + 7 + 5) * D + 127 +
      6 * (2 * s + 1) + 1 ≤ groupNeed α β c₀ M j) :
    EntryUpdateAt P read p N ζBits ηBits c margin M Q w W G pl d Ok Y A E J D α β c₀ j := by
  refine ((framedClip_digitProc
    (inp := entryInputRead P read p N ζBits ηBits c margin M Y A E j) hd hcl hkv hkk hkc hc
    (by simp [entryUpdateExpr, NumExpr.Plain]) (fun i => ?_)
    (fun g _ => entryUpdateExpr_valid _ (abs_entryInputRead_le j g))
    (fun g _ => by simp only [writes, entryInputRead_write hrn.1 hix.2.2 hsg.2.2,
      entryInputRead_write hrk.1 hix.2.1 hsg.2.1, entryInputRead_write hgv.1 hix.1 hsg.1])
    hgv hrk hrn hreg hgr hpl hg hlen hv hs hW hG hD hWB hB hJ).mono hneed).congr fun g h => ?_
  · cases i
    · exact hhalf.of_imp fun g h => h.1
    · exact (hth.mono hb.1).of_imp fun g h => h.1
    · exact (hce.mono hb.2).of_imp fun g h => h.1
    · exact hqd.of_imp fun g h => ⟨h.1, h.2.2⟩
  · funext t
    rw [taskRead_encodedEntryUpdate h.2.1 (hvalid g h)]

end Specs

end Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
