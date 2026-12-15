/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeJobColumnGuess
import all CslibFrontier.Computability.WordRAM.Trace.NativeJobPrefix
import all CslibFrontier.Computability.WordRAM.Randomized.GuessFrame.PackedWords

/-! # Weighted public jobs after a checked copied column input -/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.NativeJobColumnGuess

open WordRAM WordRAM.GuessFrame WordRAM.RegisterTrace WordRAM.RegisterTrace.BinaryChoice
open Cslib.Probability CartierRow NativeBoundary
open NativeColumnGuess (Raw RawValid words choicesEquiv)

/-- Public address of the job-bearing continuation, after the guess and validation. -/
def entryAt (q pc : ℕ) : ℕ := pc + (code q).size + 1

private def columnAt {q : ℕ} (pc : ℕ) (tail : List (Jobs.Instruction .exact (61 + q))) :
    List (Jobs.Instruction .exact (61 + q)) :=
  ((code q).assemble pc).map Jobs.Instruction.native ++
    (.native (.branch (.eq (accept q) (zero q)) (entryAt q pc + tail.length)) ::
      (tail ++ [.native (.halt (accept q))]))

/-- The absolute-address column code can follow an existing native prologue. -/
def dispatchAfter {q : ℕ} (front tail : List (Jobs.Instruction .exact (61 + q))) :
    List (Jobs.Instruction .exact (61 + q)) := front ++ columnAt front.length tail

/-- The caller-supplied prologue starts at the beginning of the program. -/
theorem dispatchAfter_contains_front {q : ℕ}
    (front tail : List (Jobs.Instruction .exact (61 + q))) :
    Cslib.Program.Contains (dispatchAfter front tail) 0 front :=
  ⟨[], columnAt front.length tail, rfl, rfl⟩

/-- The guess and its conditional jump place the continuation at `entryAt`. -/
theorem dispatchAfter_contains_tail {q : ℕ}
    (front tail : List (Jobs.Instruction .exact (61 + q))) :
    Cslib.Program.Contains (dispatchAfter front tail) (entryAt q front.length) tail := by
  refine ⟨front ++ ((code q).assemble front.length).map Jobs.Instruction.native ++
    [.native (.branch (.eq (accept q) (zero q)) (entryAt q front.length + tail.length))],
    [.native (.halt (accept q))], ?_, ?_⟩
  · simp only [dispatchAfter, columnAt, List.append_assoc, List.cons_append, List.nil_append]
  · simp [entryAt, Nat.add_assoc]

/-- Public address of the job-bearing continuation when no prologue is needed. -/
abbrev entry (q : ℕ) : ℕ := entryAt q 0

/-- The standalone column branches to a rejecting halt on an invalid guess and
otherwise executes the supplied public job instructions. -/
def dispatch {q : ℕ} (tail : List (Jobs.Instruction .exact (61 + q))) :
    List (Jobs.Instruction .exact (61 + q)) := dispatchAfter [] tail

private theorem dispatch_branch {q : ℕ} (front tail : List (Jobs.Instruction .exact (61 + q))) :
    (dispatchAfter front tail)[front.length + (code q).size]? =
      some (.native (.branch (.eq (accept q) (zero q))
        (entryAt q front.length + tail.length))) := by
  rw [dispatchAfter, columnAt, List.getElem?_append_right (Nat.le_add_right ..),
    Nat.add_sub_cancel_left,
    List.getElem?_append_right (by simp)]
  simp

private theorem dispatch_reject {q : ℕ} (front tail : List (Jobs.Instruction .exact (61 + q))) :
    (dispatchAfter front tail)[entryAt q front.length + tail.length]? =
      some (.native (.halt (accept q))) := by
  have h : front.length ≤ entryAt q front.length + tail.length := by
    unfold entryAt
    omega
  rw [dispatchAfter, columnAt, List.getElem?_append_right h]
  have he : entryAt q front.length + tail.length - front.length = (code q).size + 1 + tail.length :=
    by unfold entryAt; omega
  rw [he, List.getElem?_append_right
    (by
      simp only [List.length_map, Code.length_assemble]
      omega)]
  simp only [List.length_map, Code.length_assemble]
  rw [show (code q).size + 1 + tail.length - (code q).size = tail.length + 1 by omega,
    List.getElem?_cons_succ, List.getElem?_append_right le_rfl, Nat.sub_self]
  rfl

private theorem dispatch_on_valid {q w T : ℕ}
    (front tail : List (Jobs.Instruction .exact (61 + q))) (x : Data (61 + q))
    (hOne : x.regs (accept q) = 1) (hZero : x.regs (zero q) = 0) :
    nativeJobs w (dispatchAfter front tail) (T + 1) (.running ⟨front.length + (code q).size, x⟩) =
      nativeJobs w (dispatchAfter front tail) T (.running ⟨entryAt q front.length, x⟩) := by
  have hi := dispatch_branch front tail
  have he : (Jobs.erase (dispatchAfter front tail))[front.length + (code q).size]? =
      some (.branch (.eq (accept q) (zero q)) (entryAt q front.length + tail.length)) := by
    simp only [Jobs.getElem?_erase, hi, Option.map_some, Jobs.Instruction.erase_native]
  apply nativeJobs_native_pure hi
  rw [stepRand_branch (s := ⟨front.length + (code q).size, x⟩) he]
  have hc : ¬(Cond.eq (accept q) (zero q)).Holds x := by
    change ¬x.regs (accept q) = x.regs (zero q)
    rw [hOne, hZero]
    decide
  rw [ite_eq_right hc, entryAt]

private theorem dispatch_on_invalid {q w T : ℕ}
    (front tail : List (Jobs.Instruction .exact (61 + q))) (x : Data (61 + q))
    (hOut : x.regs (accept q) = 0) (hZero : x.regs (zero q) = 0) :
    nativeJobs w (dispatchAfter front tail) (T + 2) (.running ⟨front.length + (code q).size, x⟩) =
      pure (some ⟨.halt 0, []⟩) := by
  have hi := dispatch_branch front tail
  have he : (Jobs.erase (dispatchAfter front tail))[front.length + (code q).size]? =
      some (.branch (.eq (accept q) (zero q)) (entryAt q front.length + tail.length)) := by
    simp only [Jobs.getElem?_erase, hi, Option.map_some, Jobs.Instruction.erase_native]
  have hb : stepRand w (Jobs.erase (dispatchAfter front tail))
      (.running ⟨front.length + (code q).size, x⟩) =
        pure (.running ⟨entryAt q front.length + tail.length, x⟩) := by
    rw [stepRand_branch (s := ⟨front.length + (code q).size, x⟩) he]
    have hc : (Cond.eq (accept q) (zero q)).Holds x := hOut.trans hZero.symm
    rw [ite_eq_left hc]
  have hh := dispatch_reject front tail
  have hj : (Jobs.erase (dispatchAfter front tail))[entryAt q front.length + tail.length]? =
      some (.halt (accept q)) := by
    simp only [Jobs.getElem?_erase, hh, Option.map_some, Jobs.Instruction.erase_native]
  have hs : stepRand w (Jobs.erase (dispatchAfter front tail))
      (.running ⟨entryAt q front.length + tail.length, x⟩) = pure (.halted 0 x) := by
    rw [stepRand_halt (s := ⟨entryAt q front.length + tail.length, x⟩) hj]
    change pure (RandCfg.halted (x.regs (accept q)) x) = _
    rw [hOut]
  change nativeJobs w (dispatchAfter front tail) ((T + 1) + 1) _ = _
  rw [nativeJobs_native_pure hi hb, nativeJobs_native_pure hh hs, nativeJobs_halted_empty]

section Count

variable {ι M : Type*} [Fintype ι] [DecidableEq ι] [AddCommMonoid M] {w h b H L : ℕ}

private noncomputable def contribution (param : ι ≃ Fin h) (hH : 2 * H < 2 ^ w)
    (hb : b ≤ 2 ^ w) (hL : L < 2 ^ w)
    (weight : Index ι (Fin b) H → (ι → Fin (L + 1)) → M) (raw : Raw w h) : M :=
  if hr : RawValid b H L raw then
    let pair := choicesEquiv param hH hb hL ⟨raw, hr⟩
    weight pair.1 (fun j => pair.2.val (param j))
  else 0

private theorem sum_contribution {ι M : Type*} [Fintype ι] [DecidableEq ι] [AddCommMonoid M]
    {w h b H L : ℕ} (param : ι ≃ Fin h) (hH : 2 * H < 2 ^ w)
    (hb : b ≤ 2 ^ w) (hL : L < 2 ^ w)
    (weight : Index ι (Fin b) H → (ι → Fin (L + 1)) → M) :
    (∑ raw, contribution param hH hb hL weight raw) =
      ∑ pair : Index ι (Fin b) H × {m : Fin h → Fin (L + 1) // InDegree m},
        weight pair.1 (fun j => pair.2.val (param j)) := by
  classical
  let f := contribution param hH hb hL weight
  have h : ∑ raw, f raw = ∑ raw ∈ Finset.univ.filter (RawValid b H L), f raw := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro raw _
    by_cases hr : RawValid b H L raw <;> simp [hr, f, contribution]
  change (∑ raw, f raw) = _
  rw [h, Finset.sum_subtype _ (fun _ => Finset.mem_filter_univ _)]
  apply Fintype.sum_equiv (choicesEquiv param hH hb hL)
  intro raw
  simp only [f, contribution, dite_eq_left raw.property]

end Count

section Dispatch

variable {ι M : Type*} [Fintype ι] [DecidableEq ι] [AddCommMonoid M]
  {r w dw h b H L q : ℕ}

/-- Exact weighted contribution of the supplied suffix on every physical accepted input.
The suffix may issue private jobs and use every register in the preserved high bank. -/
@[expose] def SuffixWeight (D : Stored r dw) (param : ι ≃ Fin h) (target : Index ι (Fin b) H)
    (src base dest : ℕ) (x : Data q)
    (front tail : List (Jobs.Instruction .exact (61 + q))) (U cap : ℕ)
    (privateWeight : List (List Bool) → M)
    (weight : Index ι (Fin b) H → (ι → Fin (L + 1)) → M)
    (hH : 2 * H < 2 ^ w) (hb : b ≤ 2 ^ w) (hL : L < 2 ^ w) : Prop :=
  ∀ (raw : Raw w h) (good : RawValid b H L raw) (y : Data (61 + q)) fuel,
    let chosen := choicesEquiv param hH hb hL ⟨raw, good⟩
    let m := fun j => chosen.2.val (param j)
    Prepared D param target chosen.1 m (NativeColumnGuessCopy.layout D h src base dest)
      (PackedWords.install x.mem base raw) y.mem →
    (∀ j : Fin q, y.regs (Fin.natAdd 61 j) = x.regs j) →
    U ≤ fuel →
    ((OracleComp.interpret (spec := unifSpec) answers
      (nativeJobs w (dispatchAfter front tail) fuel (.running ⟨entryAt q front.length, y⟩))).map
        (fun o => o.elim 0 (fun z => (z.accepted cap).elim 0 privateWeight))).sum =
      weight chosen.1 m

/-- The job-bearing branch in a larger controller has the exact weighted sum after the prologue. -/
theorem native_job_column_count {reserved clock U cap : ℕ}
    (D : Stored r dw) (param : ι ≃ Fin h) (target : Index ι (Fin b) H)
    (src base dest : ℕ) (x : Data q)
    (front tail : List (Jobs.Instruction .exact (61 + q)))
    (privateWeight : List (List Bool) → M)
    (weight : Index ι (Fin b) H → (ι → Fin (L + 1)) → M)
    (hH : 2 * H < 2 ^ w) (hb : b ≤ 2 ^ w) (hL : L < 2 ^ w)
    (valid : (NativeColumnGuessCopy.layout D h src base dest).Valid w reserved)
    (hMem : ∀ j, Fits w (x.mem j))
    (hOld : src + D.serialize.length + (h + 2) ≤ base)
    (hDesc : ∀ j < (description D param target).length,
      x.mem (src + j) = (description D param target)[j]?.getD 0)
    (hClock : PackedWords.ticks w (words h) +
      NativeColumnGuessCopy.ticks h (NativeColumnGuessCopy.layout D h src base dest) + U + 2 ≤
        clock)
    (hTail : SuffixWeight D param target src base dest x front tail U cap privateWeight
      weight hH hb hL) :
    let start := initial w h b H L base (NativeColumnGuessCopy.layout D h src base dest) x
    ((OracleComp.interpret (spec := unifSpec) answers
      (nativeJobs w (dispatchAfter front tail) clock (.running ⟨front.length, start⟩))).map
        (fun o => o.elim 0 (fun z => (z.accepted cap).elim 0 privateWeight))).sum =
      ∑ pair : Index ι (Fin b) H × {m : Fin h → Fin (L + 1) // InDegree m},
        weight pair.1 (fun j => pair.2.val (param j)) := by
  classical
  intro start
  let program := dispatchAfter front tail
  let observe := fun z : JobPath (61 + q) => (z.accepted cap).elim 0 privateWeight
  obtain ⟨draw, state, hExec, hDepth, hLaw, hState⟩ :=
    exact_prefix D param target src base dest x hH hb hL valid hMem hOld hDesc
  have hContains : Cslib.Program.Contains program front.length (((code q).assemble front.length).map
      Jobs.Instruction.native) :=
    ⟨front, .native (.branch (.eq (accept q) (zero q)) (entryAt q front.length + tail.length)) ::
      (tail ++ [.native (.halt (accept q))]),
      by simp only [program, dispatchAfter, columnAt, List.append_assoc], rfl⟩
  have hCard : Fintype.card (Raw w h) = 2 ^ (w * words h) := by
    simp only [Raw, Fintype.card_fun, Fintype.card_fin, BitString, Fintype.card_bool, pow_mul]
  have hBudget : PackedWords.ticks w (words h) +
      NativeColumnGuessCopy.ticks h (NativeColumnGuessCopy.layout D h src base dest) ≤ clock := by
    omega
  refine (nativeJobs_sum_uniform_prefix state hExec hContains
    (fun raw _ => (hState raw).1.trans hBudget) hDepth hLaw hCard observe
    (contribution param hH hb hL weight) ?_).trans (sum_contribution param hH hb hL weight)
  intro raw _
  obtain ⟨hTime, hVerdict, hZero, hRegs, hPrepared⟩ := hState raw
  let left := (state raw).2
  let y := (state raw).1
  have hLeft : left ≤ PackedWords.ticks w (words h) +
      NativeColumnGuessCopy.ticks h (NativeColumnGuessCopy.layout D h src base dest) := hTime
  by_cases good : RawValid b H L raw
  · have hOne : y.regs (accept q) = 1 := by
      simpa only [y, good, decide_true, Bool.toNat_true] using hVerdict
    have hRemain : clock - left = (clock - left - 1) + 1 := by omega
    change ((OracleComp.interpret (spec := unifSpec) answers
      (nativeJobs w program (clock - left) (.running ⟨front.length + (code q).size, y⟩))).map
        (fun o => o.elim 0 observe)).sum = _
    rw [hRemain, dispatch_on_valid front tail y hOne hZero, contribution, dite_eq_left good]
    exact hTail raw good y _ (hPrepared good) hRegs (by omega)
  · have hOut : y.regs (accept q) = 0 := by
      simpa only [y, good, decide_false, Bool.toNat_false] using hVerdict
    have hRemain : clock - left = (clock - left - 2) + 2 := by omega
    change ((OracleComp.interpret (spec := unifSpec) answers
      (nativeJobs w program (clock - left) (.running ⟨front.length + (code q).size, y⟩))).map
        (fun o => o.elim 0 observe)).sum = _
    rw [hRemain, dispatch_on_invalid front tail y hOut hZero, contribution, dite_eq_right good,
      OracleComp.interpret_pure]
    change (0 : M) + 0 = 0
    exact add_zero _

/-- With no preceding prologue, the packed column count is the actual binary certificate sum. -/
theorem completed_job_column_count {reserved clock U cap : ℕ}
    (D : Stored r dw) (param : ι ≃ Fin h) (target : Index ι (Fin b) H)
    (src base dest : ℕ) (x : Data q)
    (tail : List (Jobs.Instruction .exact (61 + q)))
    (privateWeight : List (List Bool) → M)
    (weight : Index ι (Fin b) H → (ι → Fin (L + 1)) → M)
    (hH : 2 * H < 2 ^ w) (hb : b ≤ 2 ^ w) (hL : L < 2 ^ w)
    (valid : (NativeColumnGuessCopy.layout D h src base dest).Valid w reserved)
    (hx : x.Bounded w)
    (hOld : src + D.serialize.length + (h + 2) ≤ base)
    (hDesc : ∀ j < (description D param target).length,
      x.mem (src + j) = (description D param target)[j]?.getD 0) :
    let P := NativeColumnGuessCopy.layout D h src base dest
    let start := initial w h b H L base P x
    let program := dispatch tail
    let observe := fun z : JobPath (61 + q) => (z.accepted cap).elim 0 privateWeight
    PackedWords.ticks w (words h) + NativeColumnGuessCopy.ticks h P + U + 2 ≤ clock →
    SuffixWeight D param target src base dest x [] tail U cap privateWeight weight hH hb hL →
    (∑ slots : Fin clock → Slot w,
      (verifyJobs w program clock slots ⟨0, start.regs⟩ start.mem).elim 0 observe) =
      ∑ pair : Index ι (Fin b) H × {m : Fin h → Fin (L + 1) // InDegree m},
        weight pair.1 (fun j => pair.2.val (param j)) := by
  intro P start program observe hClock hTail
  rw [sum_verifyJobs _ _ _ _ _ (initial_bounded D target src base dest x hx hH hb hL valid)]
  exact native_job_column_count D param target src base dest x [] tail privateWeight weight
    hH hb hL valid hx.2 hOld hDesc hClock hTail

end Dispatch

end Cslib.Circuits.Arithmetic.ParseTable.NativeJobColumnGuess
