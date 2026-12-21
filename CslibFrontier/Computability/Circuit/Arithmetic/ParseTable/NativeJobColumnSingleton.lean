/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.ArrayCompare
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeJobColumnDispatch
import all CslibFrontier.Computability.WordRAM.Trace.BinaryChoice
import all CslibFrontier.Computability.WordRAM.Trace.NativeJobMass
import all CslibFrontier.Computability.WordRAM.Trace.NativeJobPrefix
import all CslibFrontier.Computability.WordRAM.Trace.JobIssuance
import CslibFrontier.Computability.WordRAM.RegisterFrame

/-! # A single fair dispatch between the boundary singleton and the native job branch -/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.NativeJobColumnSingleton

open WordRAM WordRAM.GuessFrame WordRAM.RegisterTrace WordRAM.RegisterTrace.BinaryChoice
open Cslib.Probability CartierRow NativeBoundary NativeJobColumnGuess
open NativeColumnGuess (words)

private abbrev compareBank (q : ℕ) : Fin 8 → Fin (61 + (q + 9)) :=
  Fin.natAdd 61 ∘ Fin.natAdd q ∘ Fin.castAdd 1

private abbrev flag (q : ℕ) : Fin (61 + (q + 9)) :=
  Fin.natAdd 61 (Fin.natAdd q (8 : Fin 9))

private abbrev one (q : ℕ) : Fin (61 + (q + 9)) := compareBank q 4

private abbrev verdict (q : ℕ) : Fin (61 + (q + 9)) :=
  compareBank q ArrayCompare.verdict

private theorem separate (q : ℕ) (j : Fin 8) : compareBank q j ≠ flag q := by
  intro h
  have he : 61 + (q + j.val) = 61 + (q + 8) := congrArg Fin.val h
  omega

private def singletonCode (q : ℕ) : Code .exact (61 + (q + 9)) :=
  ArrayCompare.code.rename (compareBank q)

/-- The physical input retains the caller registers and adds the original comparison
registers and one initialized dispatch register. -/
@[expose] def caller {q : ℕ} (h targetBase seedBase : ℕ) (x : Data q) : Data (q + 9) :=
  let seed := ArrayCompare.initial targetBase seedBase (h + 2) x.mem
  ⟨Fin.append x.regs (Fin.append seed.regs (fun _ : Fin 1 => 1)), x.mem⟩

/-- The native prologue ends at the start of the weighted branch. The fair bit jumps
there on one. Zero falls through the read-only comparison and its terminating halt. -/
def prologue (q : ℕ) : List (Jobs.Instruction .exact (61 + (q + 9))) :=
  [.native (.rand (flag q) (one q)),
    .native (.branch (.eq (flag q) (one q)) (2 + (singletonCode q).size + 1))] ++
  ((singletonCode q).assemble 2).map Jobs.Instruction.native ++ [.native (.halt (verdict q))]

/-- The continuation jumps use the final program's address space. -/
def program {q : ℕ} (tail : List (Jobs.Instruction .exact (61 + (q + 9)))) :
    List (Jobs.Instruction .exact (61 + (q + 9))) := dispatchAfter (prologue q) tail

private theorem prologue_length (q : ℕ) :
    (prologue q).length = 2 + (singletonCode q).size + 1 := by
  simp only [prologue, List.length_append, List.length_cons, List.length_nil, List.length_map,
    Code.length_assemble]

private theorem read_seed {q w h b H L base targetBase seedBase : ℕ}
    (P : DescriptionCopy.Append.Layout) (x : Data q) :
    (initial w h b H L base P (caller h targetBase seedBase x)).comap (compareBank q) =
      ArrayCompare.initial targetBase seedBase (h + 2) x.mem :=
  Data.ext (funext fun _ => by
    simp only [initial, caller, Data.comap_regs, compareBank, Function.comp_apply,
      Fin.append_right, Fin.append_left]) rfl

private theorem read_flag {q w h b H L base targetBase seedBase : ℕ}
    (P : DescriptionCopy.Append.Layout) (x : Data q) :
    (initial w h b H L base P (caller h targetBase seedBase x)).regs (flag q) = 1 := by
  simp only [initial, caller, flag, Fin.append_right]
  rfl

/-- Adding the singleton comparison and its flag preserves the register bound. -/
theorem caller_bounded {w q h targetBase seedBase : ℕ} (x : Data q)
    (hx : x.Bounded w) (hTarget : Fits w (targetBase + (h + 2)))
    (hSeed : Fits w (seedBase + (h + 2))) : (caller h targetBase seedBase x).Bounded w := by
  have hone : Fits w 1 := hTarget.of_le (by omega)
  have hcmp := ArrayCompare.initial_bounded (base := targetBase) (advice := seedBase)
    (length := h + 2) (by fits) (by fits) (by fits) hone hx.2
  exact ⟨Fin.addCases (m := q) (n := 9)
    (fun i => by simpa only [caller, Fin.append_left] using hx.1 i)
    (Fin.addCases (m := 8) (n := 1)
      (fun j => by simpa only [caller, Fin.append_right, Fin.append_left] using hcmp.1 j)
      fun _ => by simpa only [caller, Fin.append_right] using hone), hx.2⟩

private theorem erase_native {q : ℕ} {p : List (Jobs.Instruction .exact q)} {pc : ℕ}
    {ins : Instr .exact q} (h : p[pc]? = some (.native ins)) :
    (Jobs.erase p)[pc]? = some ins := by
  simp only [Jobs.getElem?_erase, h, Option.map_some, Jobs.Instruction.erase_native]

private theorem fetch_halt {q : ℕ} (tail : List (Jobs.Instruction .exact (61 + (q + 9)))) :
    (program tail)[2 + (singletonCode q).size]? = some (.native (.halt (verdict q))) := by
  have h := (dispatchAfter_contains_front (prologue q) tail).append_right.head
  simpa only [program, List.length_append, List.length_map, Code.length_assemble,
    List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd] using h

private theorem run_dispatch {q w T : ℕ}
    (tail : List (Jobs.Instruction .exact (61 + (q + 9)))) (x : Data (61 + (q + 9)))
    (hOne : x.regs (one q) = 1) (hFlag : x.regs (flag q) = 1) (hFit : Fits w 1) :
    nativeJobs w (program tail) (T + 2) (.running ⟨0, x⟩) = (do
      let b ← ProbComp.unifFin 1
      if b.val = 0 then nativeJobs w (program tail) T (.running ⟨2, x.set (flag q) 0⟩)
      else nativeJobs w (program tail) T (.running ⟨(prologue q).length, x⟩)) := by
  have hfront := (dispatchAfter_contains_front (prologue q) tail).append_left.append_left
  have hr : (program tail)[0]? = some (.native (.rand (flag q) (one q))) := hfront.head
  have hb : (program tail)[1]? =
      some (.native (.branch (.eq (flag q) (one q)) (prologue q).length)) :=
    prologue_length q ▸ hfront.cons_tail.head
  have hRand : stepRand w (Jobs.erase (program tail)) (.running ⟨0, x⟩) =
      (ProbComp.unifFin 1 >>= fun b => pure (.running ⟨1, x.set (flag q) b.val⟩)) := by
    rw [stepRand_rand_of_fits (s := ⟨0, x⟩) (erase_native hr) (hOne.symm ▸ hFit), hOne]
  rw [show T + 2 = (T + 1) + 1 from rfl, nativeJobs_native_bind hr, hRand]
  simp only [bind_assoc, pure_bind]
  refine congrArg (ProbComp.unifFin 1 >>= ·) (funext fun b => ?_)
  have hB : nativeJobs w (program tail) (T + 1) (.running ⟨1, x.set (flag q) b.val⟩) =
      nativeJobs w (program tail) T (.running ⟨if b.val = 1 then (prologue q).length else 2,
        x.set (flag q) b.val⟩) := by
    refine nativeJobs_native_pure hb ?_
    rw [stepRand_branch (s := ⟨1, x.set (flag q) b.val⟩) (erase_native hb)]
    simp only [Cond.Holds, Data.set, Function.update_self, Function.update_of_ne (separate q 4),
      hOne]
  rw [hB]
  fin_cases b
  · rfl
  · simp only [↓reduceIte, Nat.one_ne_zero]
    rw [← hFlag, Data.set_eq_self]

section Compare

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {w q h b H L base : ℕ}

private theorem run_singleton {T : ℕ} (param : ι ≃ Fin h) (target seed : Index ι (Fin b) H)
    (P : DescriptionCopy.Append.Layout) (targetBase seedBase : ℕ) (x : Data q)
    (tail : List (Jobs.Instruction .exact (61 + (q + 9))))
    (hTargetFit : Fits w (targetBase + (h + 2))) (hSeedFit : Fits w (seedBase + (h + 2)))
    (hTarget : ∀ j : Fin (h + 2), x.mem (targetBase + j.val) =
      indexWords param (Equiv.refl _) target j)
    (hSeed : ∀ j : Fin (h + 2), x.mem (seedBase + j.val) =
      indexWords param (Equiv.refl _) seed j)
    (hClock : 10 * (h + 2) + 3 ≤ T) :
    let start := initial w h b H L base P (caller h targetBase seedBase x)
    nativeJobs w (program tail) T (.running ⟨2, start.set (flag q) 0⟩) =
      pure (some ⟨.halt (decide (target = seed)).toNat, []⟩) := by
  intro start
  obtain ⟨result, ⟨time, ht, hExec⟩, _, hb, hRows⟩ :=
    ArrayCompare.exec targetBase seedBase (h + 2) x.mem hTargetFit hSeedFit
  have hVerdict := hRows.trans (indexWords_rows_eq_iff param (Equiv.refl _) hTarget hSeed)
  have hCompare : (start.set (flag q) 0).comap (compareBank q) =
      ArrayCompare.initial targetBase seedBase (h + 2) x.mem := by
    rw [← read_seed (w := w) (b := b) (H := H) (L := L) (base := base) P x]
    exact Data.ext (funext fun j => Function.update_of_ne (separate q j) 0 start.regs) rfl
  have hinj : Function.Injective (compareBank q) :=
    (Fin.natAdd_injective (q + 9) 61).comp
      ((Fin.natAdd_injective 9 q).comp (Fin.castAdd_injective 8 1))
  have hr := ((hCompare.symm ▸ hExec).rename hinj).execRand
  let y := result.extend (compareBank q) (start.set (flag q) 0)
  have hcode : Program.Contains (program tail) 2 (((singletonCode q).assemble 2).map .native) := by
    simpa only [program, List.length_cons, List.length_nil, Nat.zero_add] using
      (dispatchAfter_contains_front (prologue q) tail).append_left.append_right
  rw [Jobs.nativeJobs_assemble_prefix (T := T) hr hcode (fun z hz => by
      obtain rfl := OracleComp.eq_of_mem_supportWith_pure hz
      omega), pure_bind]
  have hh := fetch_halt tail
  change nativeJobs w (program tail) (T - time) (.running ⟨2 + (singletonCode q).size, y⟩) = _
  rw [show T - time = (T - time - 1) + 1 by omega,
    nativeJobs_native_pure hh (stepRand_halt (s := ⟨2 + (singletonCode q).size, y⟩)
      (erase_native hh)), nativeJobs_halted_empty]
  have hv : y.regs (verdict q) = (decide (target = seed)).toNat := by
    rw [Data.extend_regs_of_eq hinj result _ _ _ rfl]
    by_cases h : target = seed
    · simpa only [h, decide_true, Bool.toNat_true] using hVerdict.mpr h
    · have := mt hVerdict.mp h
      simp only [h, decide_false, Bool.toNat_false]
      omega
  rw [hv]

end Compare

section Count

variable {ι M : Type*} [Fintype ι] [DecidableEq ι] [AddCommMonoid M]
  {w q h b H L r dw : ℕ}

/-- The completed public certificate sum uses the same short clock for both branches.
The singleton contributes the empty job's weight exactly when the original boxed rows
agree. The other branch contributes one weight for each valid decoded pair. -/
theorem completed_job_column_with_singleton {reserved clock U cap : ℕ}
    (D : Stored r dw) (param : ι ≃ Fin h) (target seed : Index ι (Fin b) H)
    (src base dest targetBase seedBase : ℕ) (x : Data q)
    (tail : List (Jobs.Instruction .exact (61 + (q + 9))))
    (privateWeight : List (List Bool) → M)
    (weight : Index ι (Fin b) H → (ι → Fin (L + 1)) → M)
    (hH : 2 * H < 2 ^ w) (hb : b ≤ 2 ^ w) (hL : L < 2 ^ w)
    (valid : (NativeColumnGuessCopy.layout D h src base dest).Valid w reserved)
    (hx : x.Bounded w)
    (hOld : src + D.serialize.length + (h + 2) ≤ base)
    (hDesc : ∀ j < (description D param target).length,
      x.mem (src + j) = (description D param target)[j]?.getD 0)
    (hTargetFit : Fits w (targetBase + (h + 2))) (hSeedFit : Fits w (seedBase + (h + 2)))
    (hTarget : ∀ j : Fin (h + 2), x.mem (targetBase + j.val) =
      indexWords param (Equiv.refl _) target j)
    (hSeed : ∀ j : Fin (h + 2), x.mem (seedBase + j.val) =
      indexWords param (Equiv.refl _) seed j) :
    let P := NativeColumnGuessCopy.layout D h src base dest
    let high := caller h targetBase seedBase x
    let start := initial w h b H L base P high
    let observe := fun z : JobPath (61 + (q + 9)) => (z.accepted cap).elim 0 privateWeight
    max (10 * (h + 2) + 3) (PackedWords.ticks w (words h) +
        NativeColumnGuessCopy.ticks h P + U + 2) + 2 ≤ clock →
    SuffixWeight D param target src base dest high (prologue q) tail U cap
      privateWeight weight hH hb hL →
    (∑ slots : Fin clock → Slot w,
      (verifyJobs w (program tail) clock slots ⟨0, start.regs⟩ start.mem).elim 0 observe) =
      (if target = seed then privateWeight [] else 0) +
        ∑ pair : Index ι (Fin b) H × {m : Fin h → Fin (L + 1) // InDegree m},
          weight pair.1 (fun j => pair.2.val (param j)) := by
  classical
  intro P high start observe hClock hTail
  have hBound : high.Bounded w := caller_bounded x hx hTargetFit hSeedFit
  rw [sum_verifyJobs _ _ _ _ _
    (initial_bounded D target src base dest high hBound hH hb hL valid)]
  have hOne : start.regs (one q) = 1 :=
    congrArg (·.regs 4) (read_seed (w := w) (b := b) (H := H) (L := L) (base := base) P x)
  have hSingleton := run_singleton (w := w) (b := b) (H := H) (L := L) (base := base)
    (T := clock - 2) param target seed P targetBase seedBase x tail hTargetFit hSeedFit
    hTarget hSeed (by omega)
  have hCount := native_job_column_count (clock := clock - 2) D param target src base dest high
    (prologue q) tail privateWeight weight hH hb hL valid hBound.2 hOld hDesc
    (by dsimp only [P] at hClock; omega) hTail
  have hSteps := run_dispatch (T := clock - 2) tail start hOne (read_flag P x)
    (hTargetFit.of_le (by omega))
  rw [show clock - 2 + 2 = clock by omega] at hSteps
  rw [show ({ pc := 0, regs := start.regs } : Registers _).attach start.mem = ⟨0, start⟩ from rfl,
    hSteps]
  simp only [OracleComp.interpret_bind, ProbComp.unifFin, OracleComp.interpret_query, answers_one,
    List.bind_eq_flatMap, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_append,
    List.sum_append, Fin.val_zero, ↓reduceIte, Fin.val_one, Nat.one_ne_zero]
  rw [hSingleton, OracleComp.interpret_pure]
  dsimp only [program, observe, start, P]
  rw [hCount]
  congr 1
  by_cases hEq : target = seed
  · have hd : Jobs.decode cap [] = some [] := Jobs.decode_encode cap [] (by simp)
    simp [hEq, JobPath.accepted, hd]
  · simp [hEq, JobPath.accepted]

end Count

end Cslib.Circuits.Arithmetic.ParseTable.NativeJobColumnSingleton
