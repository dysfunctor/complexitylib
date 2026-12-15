/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.CompressorRawLocalJob
public import CslibFrontier.Computability.WordRAM.Turing.Overhead
public import CslibFrontier.Computability.WordRAM.NativeDegree
public import CslibFrontier.Computability.WordRAM.Realization.Program
import Cslib.Foundations.Data.Fin.Tuple
import CslibFrontier.Computability.WordRAM.RestrictCode
import CslibFrontier.Computability.WordRAM.Turing.ExactOverhead
-- Kernel checking reads the instruction bodies of the nested native routines.
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.CompressorExponentCheck
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.SelectorHeaderCheck
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.CompressorLocalEntries
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.CompressorMapAdmission
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.CompressorRawLocalJob
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.CompressorScalarKey
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.CompressorScalarRows
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.CompressorScalarScatter
import all CslibFrontier.Computability.WordRAM.StridedColumn
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.PayloadWidthCheck
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.RecordLeafProcessor
import all CslibFrontier.Computability.WordRAM.ArrayCompare
import all CslibFrontier.Computability.WordRAM.RecordTally
import all CslibFrontier.Computability.WordRAM.PackedFieldScan
import all CslibFrontier.Computability.WordRAM.PackedFieldStream
import all CslibFrontier.Computability.WordRAM.RadixFieldScan
import all CslibFrontier.Computability.WordRAM.ReadOnlyTests
import all CslibFrontier.Computability.WordRAM.SelectedFieldScatter
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.SelectorAdmission
import all CslibFrontier.Computability.WordRAM.Structured

/-!
# Fixed processor for the physical six-party local job

A fixed prefix loads the admitted job's register image from the first words of
the ordinary RAM input. The main program uses only exact addition, subtraction
and multiplication, so it admits the explicit cubic multitape simulation.
-/

public section

namespace Cslib.WordRAM

/-- Load the first `k` input words into the low register bank and run the private processor.
The two additional registers serve as the memory frontier and the input cursor. -/
theorem ExecWithin.with_inputPrefix {k w T : ℕ} {p : Code .exact k} {x y : Data k}
    (run : ExecWithin w p x y T) (words : List ℕ) (fits : InputFits w words)
    (length : k ≤ words.length) (room : Fits w (words.length + 1))
    (regs : ∀ i, x.regs i = words.getD i.val 0)
    (memory : x.mem = (Data.init words : Data k).mem) :
    ∃ out, ExecWithin w (.seq
      (Realization.inputPrefix (Fin.natAdd k (0 : Fin 2)) (Fin.natAdd k 1) (Fin.castAdd 2))
      (p.rename (Fin.castAdd 2))) (Data.init words) out (2 * k + 5 + T) ∧
      out.comap (Fin.castAdd 2) = y := by
  have inj := Fin.castAdd_injective k 2
  obtain ⟨z, load, _, mem, loaded, _⟩ := Realization.inputPrefix_exec
    (Fin.natAdd k (0 : Fin 2)) (Fin.natAdd k 1) (Fin.castAdd 2) words inj
    ((Fin.natAdd_injective ..).ne (by decide))
    (fun i => Fin.castAdd_ne_natAdd i 1) (fun i => Fin.castAdd_ne_natAdd i 0)
    length room fits
  have view : z.comap (Fin.castAdd 2) = x := Data.ext
    (funext fun i => (loaded i).trans (regs i).symm)
    ((congrArg Cslib.DataStructure.Memory.State.mem mem).trans memory.symm)
  exact ⟨_, load.seq ((view.symm ▸ run).rename inj), Data.comap_extend inj y z⟩

end Cslib.WordRAM

namespace Cslib.Circuits.Frontier.SixPartyLayout.NativeRawLocalJob

open Cslib.WordRAM Turing.MultiTapeTM

private abbrev bank : Fin 377 → Fin 379 := Fin.castAdd 2
private abbrev frontier : Fin 379 := 377
private abbrev pointer : Fin 379 := 378

private def registerLoads : Code .exact 379 := Realization.inputPrefix frontier pointer bank

private def wordCode : Code .exact 379 := .seq registerLoads (code.rename bank)

private theorem wordCode_allowed :
    wordCode.UsesOnly (B := .exact) (· ∈ [StandardOp.bin .add, .bin .sub, .bin .mul]) := by
  decide +kernel

/-- The fixed arithmetic processor reads its own argument prefix and returns the local verdict. -/
def processor : WordRAM.Program Basis.exactAddSubMul 379 :=
  (wordCode.restrict wordCode_allowed).program (bank verdict)

/-- Charge the fixed argument prefix and final halt in addition to the raw local job. -/
theorem processor_exec {w T : ℕ} (words : List ℕ) (x y : Data 377)
    (hWords : InputFits w words) (hLength : 377 ≤ words.length)
    (hEnd : Fits w (words.length + 1))
    (hRegs : ∀ i : Fin 377, x.regs i = words.getD i.val 0)
    (hMem : x.mem = (Data.init words : Data 377).mem)
    (hRun : ExecWithin w code x y T) :
    ∃ t ≤ T + 760, Executes w processor ⟨0, Data.init words⟩ (y.regs verdict) t := by
  obtain ⟨out, both, view⟩ := hRun.with_inputPrefix words hWords hLength hEnd hRegs hMem
  have hOut : out.regs (bank verdict) = y.regs verdict := congrFun (congrArg Data.regs view) verdict
  obtain ⟨j, hj, exec⟩ := (ExecWithin.restrict_iff wordCode_allowed).mpr both
  exact ⟨j + 1, by omega, hOut ▸ exec.executes (bank verdict)⟩

/-- A fixed multitape machine simulates the fixed exact-arithmetic processor with
cubic dependence on its memory image and word length per native instruction. -/
theorem processor_multitape {α : Type} {encIn : α ↪ List Bool}
    {f width steps Tw Sw Te Se Ts Ss : α → ℕ} {words : α → List ℕ}
    (hWidth : ComputableInO width encIn encUnary Tw Sw)
    (hWords : ComputableInO words encIn (encList encNat) Te Se)
    (hSteps : ComputableInO steps encIn encNat Ts Ss)
    (hFits : ∀ a, InputFits (width a) (words a))
    (hRun : ∀ a, ∃ t ≤ steps a, Executes (width a) processor (.init (words a)) (f a) t) :
    ComputableInO f encIn encNat
      (fun a => (encIn a).length + Tw a + Te a + Ts a + (steps a + 1) *
        (((words a).length + steps a + 1) * (width a + 1)) ^ 3)
      (fun a => (encIn a).length + Sw a + Se a + Ss a +
        (((words a).length + steps a + 1) * (width a + 1)) ^ 3) := by
  have h : processor.ComputesInTime (fun _ => words) (fun a _ => steps a)
      (fun a n => n = width a) f := by
    intro a n hn _
    subst n
    obtain ⟨t, ht, he⟩ := hRun a
    exact ⟨t, he, ht⟩
  exact h.computableInO_of_width Basis.exactAddSubMul.cubicPrimitives_hasDegree
    hWidth (fun _ => rfl) hFits hWords hSteps (fun _ => le_rfl)

/-- Admission preparation up to degree eighteen and private RAM dimensions at most
quadratic are enough for the prescribed private clock after a fixed threshold. -/
theorem privateClock_bound {C n cells w steps setup : ℕ}
    (hn : 1 ≤ n) (hC : 56 * C ≤ n)
    (hCells : cells ≤ n ^ 2) (hSteps : steps ≤ n ^ 2)
    (hWidth : w + 1 ≤ n) (hSetup : setup ≤ n ^ 18) :
    C * (setup + (steps + 1) * (((cells + steps + 1) * (w + 1)) ^ 3) + 1) ≤ n ^ 20 := by
  have hOne : 1 ≤ n ^ 2 := Nat.one_le_pow _ _ (by omega)
  have hSides : cells + steps + 1 ≤ 3 * n ^ 2 := by omega
  have hR : (cells + steps + 1) * (w + 1) ≤ 3 * n ^ 3 := by
    calc
      _ ≤ (3 * n ^ 2) * n := Nat.mul_le_mul hSides hWidth
      _ = _ := by ring
  have hCost : (steps + 1) * (((cells + steps + 1) * (w + 1)) ^ 3) ≤
      54 * n ^ 11 := by
    calc
      _ ≤ (2 * n ^ 2) * (3 * n ^ 3) ^ 3 :=
        Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left hR _)
      _ = _ := by ring
  have hPower : n ^ 11 ≤ n ^ 18 := Nat.pow_le_pow_right (by omega) (by decide)
  have hOne' : 1 ≤ n ^ 18 := Nat.one_le_pow _ _ (by omega)
  have hTotal : setup + (steps + 1) * (((cells + steps + 1) * (w + 1)) ^ 3) + 1 ≤
      56 * n ^ 18 := by omega
  calc
    _ ≤ C * (56 * n ^ 18) := Nat.mul_le_mul_left _ hTotal
    _ = (56 * C) * n ^ 18 := by ring
    _ ≤ n * n ^ 18 := Nat.mul_le_mul_right _ hC
    _ = n ^ 19 := by ring
    _ ≤ n ^ 20 := Nat.pow_le_pow_right (by omega) (by decide)

-- The same cubic time bound applies to the arithmetic and the exact instruction sets.
private theorem pad_privateClock {α : Type} {enc : α ↪ List Bool} {f space : α → ℕ}
    (width steps cells setup : α → ℕ)
    (sim : ComputableInO f enc encNat
      (fun a => setup a + (steps a + 1) * (((cells a + steps a + 1) * (width a + 1)) ^ 3))
      space) :
    ∃ (threshold k : ℕ) (Q : Type) (_ : Finite Q) (tm : Turing.MultiTapeTM k Bool Q),
      1 ≤ threshold ∧ ∀ a n, threshold ≤ n → cells a ≤ n ^ 2 → steps a ≤ n ^ 2 →
        width a + 1 ≤ n → setup a ≤ n ^ 18 →
        let last := tm.runFrom (tm.initCfg (enc a)) (n ^ 20)
        last.Halted ∧ last.output = encNat (f a) := by
  obtain ⟨C, ⟨k, Q, hf, tm, ht⟩, _⟩ := sim
  refine ⟨56 * C + 1, k, Q, hf, tm, by omega, ?_⟩
  intro a n hn hcells hsteps hwidth hsetup
  have clock := privateClock_bound (C := C) (by omega : 1 ≤ n) (by omega)
    hcells hsteps hwidth hsetup
  obtain ⟨path, head, halt, out, length, _⟩ := computesInTimeAndSpace_iff_exists_runPath.mp (ht a)
  have done : tm.runFrom (tm.initCfg (enc a)) path.length = path.last := by
    rw [← head, runPath_last_eq_runFrom]
  have stop : (tm.runFrom (tm.initCfg (enc a)) path.length).Halted := done ▸ halt
  rw [runFrom_eq_of_halt tm _ (length.trans clock) stop, done]
  exact ⟨halt, out⟩

/-- The one fixed binary multitape machine halts within the private clock on every
prepared input beyond a common size threshold. Input preparation is charged within
the stated resource profile. -/
theorem exists_multitape_privateClock {α : Type} {encIn : α ↪ List Bool}
    {f width steps Tw Sw Te Se Ts Ss : α → ℕ} {words : α → List ℕ}
    (ambient : α → ℕ)
    (hWidth : ComputableInO width encIn encUnary Tw Sw)
    (hWords : ComputableInO words encIn (encList encNat) Te Se)
    (hSteps : ComputableInO steps encIn encNat Ts Ss)
    (hFits : ∀ a, InputFits (width a) (words a))
    (hRun : ∀ a, ∃ t ≤ steps a, Executes (width a) processor (.init (words a)) (f a) t)
    (hProfile : ∀ a, 1 ≤ ambient a → (words a).length ≤ ambient a ^ 2 ∧
      steps a ≤ ambient a ^ 2 ∧ width a + 1 ≤ ambient a ∧
        (encIn a).length + Tw a + Te a + Ts a ≤ ambient a ^ 18) :
    ∃ (threshold k : ℕ) (Q : Type) (_ : Finite Q) (tm : Turing.MultiTapeTM k Bool Q),
      ∀ a, threshold ≤ ambient a →
        (tm.runFrom (tm.initCfg (encIn a)) (ambient a ^ 20)).Halted ∧
        (tm.runFrom (tm.initCfg (encIn a)) (ambient a ^ 20)).output = encNat (f a) := by
  obtain ⟨threshold, k, Q, hf, tm, pos, run⟩ :=
    pad_privateClock width steps (fun a => (words a).length)
      (fun a => (encIn a).length + Tw a + Te a + Ts a)
      (processor_multitape hWidth hWords hSteps hFits hRun)
  refine ⟨threshold, k, Q, hf, tm, fun a ha => ?_⟩
  obtain ⟨hc, ht, hw, hs⟩ := hProfile a (pos.trans ha)
  exact run a (ambient a) ha hc ht hw hs

/-- Simulate an exact private processor whose request contains a unary width, a binary time
allowance, and a frame. The frame may already be a word list, or need decoding at cost `cost`. -/
theorem exists_framed_privateClock {r : ℕ} (program : WordRAM.Program .exact r)
    {Frame : Type} (encFrame : Frame ↪ List Bool) (words : Frame → List ℕ) (cost : Frame → ℕ)
    (prepare : ∀ {A : Type} {enc : A ↪ List Bool} {frame : A → Frame} {size : A → ℕ},
      ComputableInO frame enc encFrame size size →
        ComputableInO (fun a => words (frame a)) enc (encList encNat)
          (fun a => size a + cost (frame a)) (fun a => size a + cost (frame a))) :
    let request := encProd encUnary (encProd encNat encFrame)
    ∃ (n₀ tapes : ℕ) (Q : Type) (_ : Finite Q) (tm : Turing.MultiTapeTM tapes Bool Q),
      ∀ n w T f value, n₀ ≤ n → InputFits w (words f) →
        (∃ t ≤ T, Executes w program (.init (words f)) value t) →
        (words f).length ≤ n ^ 2 → T ≤ n ^ 2 → w + 1 ≤ n →
        4 * (request (w, T, f)).length + cost f ≤ n ^ 18 →
        let last := tm.runFrom (tm.initCfg (request (w, T, f))) (n ^ 20)
        last.Halted ∧ last.output = encNat value := by
  classical
  intro request
  let Admitted : ℕ × ℕ × Frame → Prop := fun (w, T, f) =>
    InputFits w (words f) ∧ ∃ value, ∃ t ≤ T, Executes w program (.init (words f)) value t
  let A := {p // Admitted p}
  let enc : A ↪ List Bool := (Function.Embedding.subtype Admitted).trans request
  let width := fun a : A => let (w, _, _) := a.val; w
  let steps := fun a : A => let (_, T, _) := a.val; T
  let frame := fun a : A => let (_, _, f) := a.val; f
  let ws := fun a : A => words (frame a)
  let size := fun a : A => (enc a).length
  have good (a : A) : InputFits (width a) (ws a) ∧
      ∃ v, ∃ t ≤ steps a, Executes (width a) program (.init (ws a)) v t := a.property
  let output := fun a : A => Classical.choose (good a).2
  have res (a : A) := Classical.choose_spec (good a).2
  have view : ComputableInDegree (fun a : A => a.val) enc request 1 1 :=
    ComputableInDegree.of_eq fun _ => rfl
  have vwidth : Turing.MultiTapeTM.ComputableInO width enc encUnary size size :=
    ((ComputableInDegree.fst _ _).comp view).inO_one
  have tail := (ComputableInDegree.snd encUnary (encProd encNat encFrame)).comp view
  have vsteps : Turing.MultiTapeTM.ComputableInO steps enc encNat size size := tail.fst'.inO_one
  have vframe : Turing.MultiTapeTM.ComputableInO frame enc encFrame size size :=
    tail.snd'.inO_one
  have vwords := prepare vframe
  have sim := WordRAM.Program.computableInO_of_executes_exact program res vwidth
    (fun a => (good a).1) vwords vsteps
  obtain ⟨threshold, k, Q, hf, tm, _, run⟩ := pad_privateClock width steps
    (fun a => (ws a).length)
    (fun a => size a + size a + (size a + cost (frame a)) + size a) sim
  refine ⟨threshold, k, Q, hf, tm, ?_⟩
  intro n w T f value hn hfits hrun hc ht hw hsetup
  let a : A := ⟨(w, T, f), hfits, value, hrun⟩
  have same : output a = value := by
    obtain ⟨_, _, first⟩ := res a
    obtain ⟨_, _, other⟩ := hrun
    exact (first.unique other).1
  have bound : size a + size a + (size a + cost f) + size a ≤ n ^ 18 := by
    change 4 * size a + cost f ≤ n ^ 18 at hsetup
    omega
  rw [← same]
  exact run a n hn hc ht hw bound

end Cslib.Circuits.Frontier.SixPartyLayout.NativeRawLocalJob

end
