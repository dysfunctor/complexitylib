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
      ArrayCompare.initial targetBase seedBase (h + 2) x.mem := by
  apply Data.ext
  · funext j
    simp only [initial, caller, Data.comap_regs, compareBank, Function.comp_apply,
      Fin.append_right, Fin.append_left]
  · rfl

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
  have hcmp : (ArrayCompare.initial targetBase seedBase (h + 2) x.mem).Bounded w :=
    ArrayCompare.initial_bounded (by fits) (by fits) (by fits) hone hx.2
  refine ⟨fun j => ?_, hx.2⟩
  refine Fin.addCases (motive := fun j => Fits w ((caller h targetBase seedBase x).regs j))
    ?_ ?_ j
  · intro i
    simpa only [caller, Fin.append_left] using hx.1 i
  · intro i
    refine Fin.addCases (m := 8) (n := 1) (motive := fun i =>
      Fits w ((caller h targetBase seedBase x).regs (Fin.natAdd q i))) ?_ ?_ i
    · intro j
      simpa only [caller, Fin.append_right, Fin.append_left] using hcmp.1 j
    · intro j
      simpa only [caller, Fin.append_right] using hone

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
      some (.native (.branch (.eq (flag q) (one q)) (prologue q).length)) := by
    rw [prologue_length]
    exact hfront.cons_tail.head
  have hr' : (Jobs.erase (program tail))[0]? = some (.rand (flag q) (one q)) :=
    by simp only [Jobs.getElem?_erase, hr, Option.map_some, Jobs.Instruction.erase_native]
  have hb' : (Jobs.erase (program tail))[1]? =
      some (.branch (.eq (flag q) (one q)) (prologue q).length) :=
    by simp only [Jobs.getElem?_erase, hb, Option.map_some, Jobs.Instruction.erase_native]
  have hRand : stepRand w (Jobs.erase (program tail)) (.running ⟨0, x⟩) = (do
      let b ← ProbComp.unifFin 1
      pure (.running ⟨1, x.set (flag q) b.val⟩)) := by
    rw [stepRand_rand_of_fits (s := ⟨0, x⟩) hr' (hOne.symm ▸ hFit)]
    change (do
      let b ← ProbComp.unifFin (x.regs (one q))
      pure (RandCfg.running ⟨1, x.set (flag q) b.val⟩)) = _
    generalize h : x.regs (one q) = range
    rw [h.symm.trans hOne]
  change nativeJobs w (program tail) ((T + 1) + 1) _ = _
  rw [nativeJobs_native_bind hr, hRand]
  simp only [bind_assoc, pure_bind]
  apply congrArg (fun f => ProbComp.unifFin 1 >>= f)
  funext b
  have hTest : (Cond.eq (flag q) (one q)).Holds (x.set (flag q) b.val) ↔ b.val = 1 := by
    change Function.update x.regs (flag q) b.val (flag q) =
      Function.update x.regs (flag q) b.val (one q) ↔ b.val = 1
    rw [Function.update_self, Function.update_of_ne (separate q 4), hOne]
  have hB : nativeJobs w (program tail) (T + 1)
      (.running ⟨1, x.set (flag q) b.val⟩) =
      nativeJobs w (program tail) T
        (.running ⟨if b.val = 1 then (prologue q).length else 2, x.set (flag q) b.val⟩) := by
    apply nativeJobs_native_pure hb
    rw [stepRand_branch (s := ⟨1, x.set (flag q) b.val⟩) hb']
    by_cases h : b.val = 1
    · rw [ite_eq_left (hTest.mpr h), ite_eq_left h]
    · rw [ite_eq_right (mt hTest.mp h), ite_eq_right h]
  rw [hB]
  have hbLt := b.isLt
  by_cases h0 : b.val = 0
  · have hn : b.val ≠ 1 := by omega
    rw [ite_eq_right hn, ite_eq_left h0, h0]
  · have h1 : b.val = 1 := by omega
    rw [ite_eq_left h1, ite_eq_right h0, h1, ← hFlag, Data.set_eq_self]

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
  let input := start.set (flag q) 0
  have hCompare : input.comap (compareBank q) =
      ArrayCompare.initial targetBase seedBase (h + 2) x.mem := by
    have hs : input.comap (compareBank q) = start.comap (compareBank q) := by
      apply Data.ext
      · funext j
        exact Function.update_of_ne (separate q j) 0 start.regs
      · rfl
    exact hs.trans (read_seed P x)
  have hinj : Function.Injective (compareBank q) :=
    (Fin.natAdd_injective (q + 9) 61).comp
      ((Fin.natAdd_injective 9 q).comp (Fin.castAdd_injective 8 1))
  have hr : Exec w (singletonCode q) input (result.extend (compareBank q) input) time :=
    (hCompare.symm ▸ hExec).rename hinj
  let y := result.extend (compareBank q) input
  have hContains : Cslib.Program.Contains (program tail) 2
      (((singletonCode q).assemble 2).map Jobs.Instruction.native) := by
    exact (dispatchAfter_contains_front (prologue q) tail).append_left.append_right
  have hRun := nativeJobs_assemble_prefix (T := T) hr.execRand hContains (fun z hz => by
    obtain rfl := OracleComp.eq_of_mem_supportWith_pure hz
    omega)
  rw [hRun, pure_bind]
  change nativeJobs w (program tail) (T - time)
    (.running ⟨2 + (singletonCode q).size, y⟩) = _
  have hRemaining : T - time = (T - time - 1) + 1 := by omega
  have hh := fetch_halt tail
  have he : (Jobs.erase (program tail))[2 + (singletonCode q).size]? = some (.halt (verdict q)) :=
    by simp only [Jobs.getElem?_erase, hh, Option.map_some, Jobs.Instruction.erase_native]
  have hn : stepRand w (Jobs.erase (program tail))
      (.running ⟨2 + (singletonCode q).size, y⟩) = pure (.halted (y.regs (verdict q)) y) := by
    rw [stepRand_halt (s := ⟨2 + (singletonCode q).size, y⟩) he]
  rw [hRemaining, nativeJobs_native_pure hh hn, nativeJobs_halted_empty]
  have hy : y.regs (verdict q) = result.regs ArrayCompare.verdict :=
    Data.extend_regs_of_eq hinj result input _ _ rfl
  have hv : y.regs (verdict q) = (decide (target = seed)).toNat := by
    by_cases h : target = seed
    · simpa only [hy, h, decide_true, Bool.toNat_true] using hVerdict.mpr h
    · have hh : result.regs ArrayCompare.verdict ≠ 1 := mt hVerdict.mp h
      simp only [hy, h, decide_false, Bool.toNat_false]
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
  have hInit : start.Bounded w := initial_bounded D target src base dest high hBound hH hb hL valid
  rw [sum_verifyJobs _ _ _ _ _ hInit]
  have hOne : start.regs (one q) = 1 :=
    congrArg (fun d : Data 8 => d.regs 4) (read_seed (w := w) (b := b) (H := H) (L := L)
      (base := base) (h := h) (targetBase := targetBase) (seedBase := seedBase) P x)
  have hFlag : start.regs (flag q) = 1 := read_flag P x
  have hFit : Fits w 1 := hTargetFit.of_le (by omega)
  have hclockSingle : 10 * (h + 2) + 3 ≤ clock - 2 := by omega
  have hclockJobs : PackedWords.ticks w (words h) + NativeColumnGuessCopy.ticks h P + U + 2 ≤
      clock - 2 := by omega
  have hSingleton := run_singleton (w := w) (b := b) (H := H) (L := L) (base := base)
    param target seed P targetBase seedBase x tail hTargetFit hSeedFit hTarget hSeed hclockSingle
  have hCount := native_job_column_count D param target src base dest high (prologue q) tail
    privateWeight weight hH hb hL valid hBound.2 hOld hDesc hclockJobs hTail
  have hSteps := run_dispatch (T := clock - 2) tail start hOne hFlag hFit
  have hc : clock - 2 + 2 = clock := by omega
  rw [hc] at hSteps
  change ((OracleComp.interpret (spec := unifSpec) answers
    (nativeJobs w (program tail) clock (.running ⟨0, start⟩))).map
      (fun o => o.elim 0 observe)).sum = _
  rw [hSteps]
  simp only [OracleComp.interpret_bind, ProbComp.unifFin, OracleComp.interpret_query, answers_one,
    List.bind_eq_flatMap, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_append,
    List.sum_append]
  change ((OracleComp.interpret (spec := unifSpec) answers
      (nativeJobs w (program tail) (clock - 2) (.running ⟨2, start.set (flag q) 0⟩))).map
        (fun o => o.elim 0 observe)).sum +
      ((OracleComp.interpret (spec := unifSpec) answers
        (nativeJobs w (program tail) (clock - 2) (.running ⟨(prologue q).length, start⟩))).map
          (fun o => o.elim 0 observe)).sum = _
  rw [hSingleton, OracleComp.interpret_pure]
  have hContribution : ((OracleComp.interpret (spec := unifSpec) answers
      (nativeJobs w (program tail) (clock - 2) (.running ⟨(prologue q).length, start⟩))).map
        (fun o => o.elim 0 observe)).sum = _ := hCount
  rw [hContribution]
  congr 1
  by_cases hEq : target = seed
  · rw [ite_eq_left hEq]
    change ((observe ⟨.halt (decide (target = seed)).toNat, []⟩) + 0) = _
    rw [decide_eq_true hEq]
    have hDecode : Jobs.decode cap [] = some [] := Jobs.decode_encode cap [] (by simp)
    simp only [Bool.toNat_true, observe, JobPath.accepted, hDecode, Option.elim_some, add_zero]
  · rw [ite_eq_right hEq]
    change ((observe ⟨.halt (decide (target = seed)).toNat, []⟩) + 0) = _
    simp only [hEq, decide_false, Bool.toNat_false, observe, JobPath.accepted, Option.elim_none,
      add_zero]

end Count

end Cslib.Circuits.Arithmetic.ParseTable.NativeJobColumnSingleton
