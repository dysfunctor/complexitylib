/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.NativePayload
public import CslibFrontier.Computability.WordRAM.Trace.ContinuationOutput
public import CslibFrontier.Computability.WordRAM.Trace.NormalizedComposition
import all CslibFrontier.Computability.WordRAM.Trace.NativePayload
import all CslibFrontier.Computability.WordRAM.Trace.EventOutput
import all CslibFrontier.Computability.WordRAM.Trace.ContinuationOutput
import all CslibFrontier.Computability.WordRAM.Trace.DescriptorRelocation

/-!
# Native live-probe feed and memory verdict on the physical clock output
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.EventOutput.NativeProbe

open Circuits Circuits.Boolean
open PairSweep
open PairSweep.DescriptorRelocation (Layout Separated)

/-- The physical clock prefix followed by the native probe gather and memory verdict. -/
def memoryVerdict {n checks t w : ℕ}
    (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w)))
    (out : Circuit signature n (checks + t * outputWidth w)) : Circuit signature n 1 :=
  (Probe.adviceTraceCheck (w + 1) w t advice).comp (probeProjection checks t w out)

/-- Projecting the live probes retains every gate of the original clock output circuit. -/
theorem probeProjection_gates {n checks t w : ℕ}
    (out : Circuit signature n (checks + t * outputWidth w)) :
    (probeProjection checks t w out).code.1 = out.code.1 := by
  unfold probeProjection
  rw [Circuit.code_comp, Circuit.code_wiring]
  simp [Circuit.compCode]

/-- The same gate frontier continues from both the clock and its live-probe projection. -/
theorem probeProjection_size {n checks t w : ℕ}
    (out : Circuit signature n (checks + t * outputWidth w)) :
    (probeProjection checks t w out).size = out.size := by
  rw [← Program.length_code (probeProjection checks t w out).program,
    ← Program.length_code out.program]
  exact congrArg List.length (probeProjection_gates out)

private abbrev gather : Fin 12 ↪ Fin 46 := Fin.castAddEmb 34
private abbrev continuation : Fin 34 ↪ Fin 46 := Fin.natAddEmb 12

/-- Gather the live probes and emit the memory checker's exact relocated suffix and verdict. -/
def code : Code .exact 46 :=
  .seq (RectangularWireGather.code.rename gather)
    (DescriptorRelocation.continuationCode.rename continuation)

/-- Stage the immutable clock output tape and the local memory checker template. -/
def initial (checks t w src verdict : ℕ) (L : DescriptorRelocation.Layout)
    (m : ℕ → ℕ) : Data 46 :=
  ⟨Fin.append (RectangularWireGather.initial (probeLayout checks t w src L.feed) m).regs
    (DescriptorRelocation.continuationInitial L verdict 1 m).regs, m⟩

/-- The fixed outer code computes the actual memory verdict, using the original clock as its
prefix and the emitted advice-memory checker as its local template. -/
theorem code_exec {n checks t w : ℕ} (W src verdict : ℕ)
    (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w)))
    (out : Circuit signature n (checks + t * outputWidth w))
    (L : DescriptorRelocation.Layout) (mem : ℕ → ℕ)
    (hClock : ∀ i : Fin (checks + t * outputWidth w), mem (src + i.val) = (out.outputs i).toNat)
    (hRoom : RectangularWireGather.Separated (probeLayout checks t w src L.feed))
    (hSourceFit : Fits W (RectangularWireGather.sourceEnd (probeLayout checks t w src L.feed)))
    (hInput : L.inputs = t * probeWidth w)
    (hTemplate : DescriptionImage (Probe.adviceTraceCheck (w + 1) w t advice)
      L.sourceRows L.sourceOps mem)
    (hGates : L.gates = (Probe.adviceTraceCheck (w + 1) w t advice).size)
    (hFrontier : L.frontier = n + out.size)
    (hRowTemplate : L.sourceRows +
      (graphDescription (Probe.adviceTraceCheck (w + 1) w t advice).code).1.length + 1 ≤ verdict)
    (hOpTemplate : L.sourceOps + L.gates ≤ L.feed)
    (hVerdict : verdict + 1 ≤ L.feed) (hSep : Separated L)
    (hAddr : Fits W (L.targetOps + L.gates))
    (hLocal : Fits W (t * probeWidth w + L.gates))
    (hGlobal : Fits W (n + out.size + L.gates)) :
    let C := memoryVerdict advice out
    ∃ y, ExecWithin W code (initial checks t w src verdict L mem) y
      (11 * (t * probeWidth w) + 33 * L.gates + 17) ∧
      (∀ (i : Fin L.gates) (j : Fin 3), y.mem (L.targetRows + 3 * i.val + j.val) =
        (graphDescription C.code).1[3 * (out.size + i.val) + j.val]?.getD 0) ∧
      (∀ i : Fin L.gates, y.mem (L.targetOps + i.val) =
        (graphDescription C.code).2[out.size + i.val]?.getD 0) ∧
      y.mem verdict = (C.outputs 0).toNat ∧
      ∀ a, (a < L.feed ∨ L.feed + L.inputs ≤ a) → a ≠ verdict →
        (a < L.targetRows ∨ L.targetRows + 3 * L.gates ≤ a) →
        (a < L.targetOps ∨ L.targetOps + L.gates ≤ a) → y.mem a = mem a := by
  intro C
  let before := probeProjection checks t w out
  let block := Probe.adviceTraceCheck (w + 1) w t advice
  let start := initial checks t w src verdict L mem
  have hRows := hSep.feed
  have hOps := hSep.targets
  have hDstFit : Fits W (L.feed + t * probeWidth w) := hAddr.of_le (by omega)
  obtain ⟨u, hu, huFeed, huFrame⟩ := probe_exec W checks t w src L.feed out mem hClock hRoom
    hSourceFit hDstFit
  change L.sourceRows + (graphDescription block.code).1.length + 1 ≤ verdict at hRowTemplate
  change L.gates = block.size at hGates
  have hImage : DescriptionImage block L.sourceRows L.sourceOps u.mem := by
    constructor
    · intro j hj
      exact (huFrame _ (.inl (by omega))).trans (hTemplate.rows _ hj)
    · intro j hj
      have hJ : j < L.gates := hj.trans_le hGates.ge
      exact (huFrame _ (.inl (by omega))).trans (hTemplate.opcodes _ hj)
  have hSize : before.size = out.size := probeProjection_size out
  obtain ⟨v, hv, hvRows, hvOps, hvOut, hvFrame⟩ :=
    DescriptorRelocation.continuation_exec W verdict before block L u.mem hImage hInput hGates
      (by rwa [hSize]) huFeed hRowTemplate hVerdict hSep hAddr
      (by rw [← hGates]; exact hLocal) (by rw [← hGates, hSize]; exact hGlobal)
  let z := u.extend gather start
  let y := v.extend continuation z
  have hUView : start.comap gather =
      RectangularWireGather.initial (probeLayout checks t w src L.feed) mem := by
    ext j
    · exact Fin.append_left _ _ _
    · rfl
  have hURun : ExecWithin W (RectangularWireGather.code.rename gather) start z
      (11 * (t * probeWidth w) + 2) :=
    ExecWithin.rename gather.injective (by rw [hUView]; exact hu.within)
  have hVView : z.comap continuation =
      DescriptorRelocation.continuationInitial L verdict 1 u.mem := by
    ext j
    · have hNot : ¬ ∃ i : Fin 12, gather i = continuation j := by
        rintro ⟨i, hi⟩
        have he := congrArg Fin.val hi
        change i.val = 12 + j.val at he
        omega
      exact (Function.extend_apply' _ _ _ hNot).trans (Fin.append_right _ _ _)
    · rfl
  have hVRun : ExecWithin W (DescriptorRelocation.continuationCode.rename continuation) z y
      (33 * block.size + 15) :=
    ExecWithin.rename continuation.injective (by rw [hVView]; exact hv)
  refine ⟨y, (hURun.seq hVRun).mono (by rw [hGates]; omega), ?_, ?_, ?_, ?_⟩
  · intro i j
    let p : Fin block.size := ⟨i.val, i.isLt.trans_le hGates.le⟩
    change v.mem _ = (graphDescription (block.comp before).code).1[_]?.getD 0
    simpa only [p, hSize] using hvRows p j
  · intro i
    let p : Fin block.size := ⟨i.val, i.isLt.trans_le hGates.le⟩
    change v.mem _ = (graphDescription (block.comp before).code).2[_]?.getD 0
    simpa only [p, hSize] using hvOps p
  · exact hvOut 0
  · intro a hFeed hOut hRows hOps
    exact (hvFrame a (by omega) hRows hOps).trans
      (huFrame a (by rwa [hInput] at hFeed))

private theorem wire_input {n m : ℕ} (c : Circuit signature n m) (i : Fin m) :
    Circuit.compCodeWire n c.code i.val = (c.outputs i).toNat := by
  have hL : c.code.2.length = m := by simp [Circuit.code]
  unfold Circuit.compCodeWire
  rw [ite_eq_left (by rw [hL]; exact i.isLt)]
  change (List.ofFn fun j : Fin m => (c.outputs j).toNat).getD i.val 0 = _
  rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left i.isLt, Option.getD_some]

private theorem wire_gate {n m : ℕ} (c : Circuit signature n m) (i : ℕ) (h : m ≤ i) :
    Circuit.compCodeWire n c.code i = n + c.size + (i - m) := by
  have hL : c.code.2.length = m := by simp [Circuit.code]
  have hS : c.code.1.length = c.size := Program.length_code c.program
  simp only [Circuit.compCodeWire, hL, hS, ite_eq_right (Nat.not_lt_of_ge h)]

private theorem wiring_assoc_code {n m o r : ℕ} (upstream : Circuit signature n m)
    (projection : Fin o → Fin m) (suffix : Circuit signature o r) :
    ((suffix.comp (Circuit.wiring signature projection)).comp upstream).code =
      (suffix.comp ((Circuit.wiring signature projection).comp upstream)).code := by
  let W := Circuit.wiring signature projection
  let P := W.comp upstream
  have hW : W.code.1 = [] := by rw [Circuit.code_wiring]
  have hSize : W.size = 0 := by simp only [W, Circuit.size_wiring]
  have hP : P.code.1 = upstream.code.1 := by
    rw [Circuit.code_comp]
    simp [Circuit.compCode, hW]
  have hpSize : P.size = upstream.size := by
    rw [← Program.length_code P.program, ← Program.length_code upstream.program]
    exact congrArg List.length hP
  have hWire (i : ℕ) : Circuit.compCodeWire n upstream.code
        (Circuit.compCodeWire m W.code i) = Circuit.compCodeWire n P.code i := by
    by_cases hi : i < o
    · let j : Fin o := ⟨i, hi⟩
      change Circuit.compCodeWire n upstream.code
          (Circuit.compCodeWire m W.code j.val) = Circuit.compCodeWire n P.code j.val
      rw [wire_input W j, wire_input P j]
      change Circuit.compCodeWire n upstream.code (projection j).val = (P.outputs j).toNat
      rw [show (P.outputs j).toNat = (upstream.outputs (projection j)).toNat by
        simp only [P, W, Circuit.outputs_comp, Circuit.outputs_wiring, Function.comp_apply,
          Program.appendedWire_input]
        exact Wire.toNat_castAdd _ _]
      exact wire_input upstream (projection j)
    · rw [wire_gate W i (Nat.le_of_not_gt hi), wire_gate P i (Nat.le_of_not_gt hi), hSize,
        Nat.add_zero, wire_gate upstream _ (Nat.le_add_right _ _), hpSize, Nat.add_sub_cancel_left]
  change ((suffix.comp W).comp upstream).code = (suffix.comp P).code
  simp only [Circuit.code_comp, Circuit.compCode, hW, List.nil_append, hP, List.map_map,
    Function.comp_def, hWire]

private theorem sharedInputs_code {n m r : ℕ} (upstream : Circuit signature n m)
    (suffix : Circuit signature m r) :
    (((Circuit.id signature m).append suffix).comp upstream).code =
      ((suffix.comp upstream).code.1, upstream.code.2 ++ (suffix.comp upstream).code.2) := by
  have hs : Circuit.shiftCodeWire m 0 = id := by
    funext i
    by_cases h : i < m <;> simp [Circuit.shiftCodeWire, h]
  have hi : (Circuit.id signature m).code.2 = List.ofFn (fun i : Fin m => i.val) := by
    rfl
  have hh : (Circuit.id signature m).code.1 = [] := rfl
  have hOld : (List.ofFn (fun i : Fin m => i.val)).map
      (Circuit.compCodeWire n upstream.code) = upstream.code.2 := by
    rw [List.map_ofFn]
    exact congrArg List.ofFn (funext fun i => wire_input upstream i)
  rw [Circuit.code_comp ((Circuit.id signature m).append suffix) upstream, Circuit.code_append,
    Circuit.code_comp suffix upstream]
  have hEta : (fun g : Boolean.Op × List ℕ => (g.1, g.2)) = id := by
    funext g
    cases g
    rfl
  simp only [Circuit.compCode, Circuit.appendCode, hh, hi, List.length_nil, hs, List.map_id,
    List.nil_append, List.map_append, hOld, hEta]

/-- The actual physical memory check has the generated verdict's gates, and keeps all
original clock wires before the added verdict. -/
theorem checkMemory_code {n checks t w : ℕ} (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w)))
    (out : Circuit signature n (checks + t * outputWidth w)) :
    (checkMemory advice out).code =
      ((memoryVerdict advice out).code.1, out.code.2 ++ (memoryVerdict advice out).code.2) := by
  simp only [checkMemory, sharedInputs_code, wiring_assoc_code, memoryVerdict, probeProjection]

/-- The generated verdict suffix uses exactly the normalized gate words of the physical check. -/
theorem checkMemory_gate_words {n checks t w : ℕ}
    (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w)))
    (out : Circuit signature n (checks + t * outputWidth w)) :
    let v := memoryVerdict advice out
    let c := checkMemory advice out
    (∀ i < 3 * v.size, (graphDescription v.code).1[i]? = (graphDescription c.code).1[i]?) ∧
      (graphDescription v.code).2 = (graphDescription c.code).2 := by
  intro v c
  exact description_gate_prefix v c (congrArg Prod.fst (checkMemory_code advice out)).symm

private theorem output_word {n m : ℕ} (c : Circuit signature n m) (i : Fin m) :
    c.code.2[i.val]? = some (c.outputs i).toNat := by
  change (List.ofFn fun j : Fin m => (c.outputs j).toNat)[i.val]? = _
  rw [List.getElem?_ofFn, dite_eq_left i.isLt]

/-- A circuit whose output tape appends one verdict preserves the original output wire numbers. -/
theorem retainedOutput_wires {n m : ℕ} (out : Circuit signature n m) (v : Circuit signature n 1)
    (c : Circuit signature n (m + 1)) (hCode : c.code.2 = out.code.2 ++ v.code.2) :
    (∀ i : Fin m, (c.outputs (Fin.castAdd 1 i)).toNat = (out.outputs i).toNat) ∧
      (c.outputs (Fin.last m)).toNat = (v.outputs 0).toNat := by
  have hLen : out.code.2.length = m := by simp [Circuit.code]
  constructor
  · intro i
    have hi := output_word c (Fin.castAdd 1 i)
    change c.code.2[i.val]? = some (c.outputs (Fin.castAdd 1 i)).toNat at hi
    rw [hCode, List.getElem?_append_left (i.isLt.trans_le hLen.ge), output_word out i] at hi
    exact (Option.some.inj hi).symm
  · have hi := output_word c (Fin.last m)
    change c.code.2[m]? = some (c.outputs (Fin.last m)).toNat at hi
    rw [hCode, List.getElem?_append_right hLen.le, hLen, Nat.sub_self] at hi
    have hVerdict : v.code.2[0]? = some (v.outputs 0).toNat := output_word v 0
    rw [hVerdict] at hi
    exact (Option.some.inj hi).symm

/-- The clock keeps its designated wire numbers, followed by exactly the native verdict wire. -/
theorem checkMemory_output_wires {n checks t w : ℕ}
    (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w)))
    (out : Circuit signature n (checks + t * outputWidth w)) :
    (∀ i : Fin (checks + t * outputWidth w),
      ((checkMemory advice out).outputs (Fin.castAdd 1 i)).toNat = (out.outputs i).toNat) ∧
    ((checkMemory advice out).outputs (Fin.last (checks + t * outputWidth w))).toNat =
      ((memoryVerdict advice out).outputs 0).toNat := by
  exact retainedOutput_wires out (memoryVerdict advice out) (checkMemory advice out)
    (congrArg Prod.snd (checkMemory_code advice out))

/-- The normalized gate tapes and retained output references describe any clock with an appended
verdict. -/
theorem description_retainedOutputs {n m : ℕ} (out : Circuit signature n m)
    (v : Circuit signature n 1) (c : Circuit signature n (m + 1)) (rows ops : ℕ) (mem : ℕ → ℕ)
    (hCodeRaw : c.code = (v.code.1, out.code.2 ++ v.code.2))
    (hRows : ∀ j < 3 * v.size, mem (rows + j) = (graphDescription v.code).1[j]?.getD 0)
    (hOps : ∀ j < v.size, mem (ops + j) = (graphDescription v.code).2[j]?.getD 0)
    (hClock : ∀ (i : Fin m) (j : Fin 3), mem (rows + 3 * (v.size + i.val) + j.val) =
      (![1, (out.outputs i).toNat, 0] : Fin 3 → ℕ) j)
    (hVerdict : ∀ j : Fin 3, mem (rows + 3 * (v.size + m) + j.val) =
      (![1, (v.outputs 0).toNat, 0] : Fin 3 → ℕ) j) :
    DescriptionImage c rows ops mem := by
  have hCode : c.code.1 = v.code.1 := congrArg (fun c => c.1) hCodeRaw
  have hSize : c.size = v.size := by
    exact (Circuit.length_code_fst c).symm.trans
      ((congrArg List.length hCode).trans (Circuit.length_code_fst v))
  obtain ⟨hGRows, hGOps⟩ := description_gate_prefix v c hCode.symm
  obtain ⟨hHead, hLast⟩ := retainedOutput_wires out v c (congrArg Prod.snd hCodeRaw)
  constructor
  · intro j hj
    change j < (graphDescription c.code).1.length at hj
    rw [(graphDescription_lengths c).1, hSize] at hj
    by_cases hg : j < 3 * v.size
    · exact (hRows j hg).trans (congrArg (fun p : Option ℕ => p.getD 0) (hGRows j hg))
    · let i : Fin (m + 1) := ⟨(j - 3 * v.size) / 3, by omega⟩
      let k : Fin 3 := ⟨(j - 3 * v.size) % 3, Nat.mod_lt _ (by decide)⟩
      have hAddr : j = 3 * (v.size + i.val) + k.val := by dsimp only [i, k]; omega
      have hIndex : j = 3 * (c.size + i.val) + k.val := by omega
      have hOutput : (graphDescription c.code).1[j]?.getD 0 =
          (![1, (c.outputs i).toNat, 0] : Fin 3 → ℕ) k :=
        (congrArg (fun j => (graphDescription c.code).1[j]?.getD 0) hIndex).trans
          (PairSweep.DescriptorRelocation.BatcherLayer.normalizedOutput c i k)
      have hPadding : mem (rows + j) = (![1, (c.outputs i).toNat, 0] : Fin 3 → ℕ) k := by
        rw [hAddr]
        by_cases hi : i.val < m
        · let l : Fin m := ⟨i.val, hi⟩
          have he : i = Fin.castAdd 1 l := Fin.ext rfl
          rw [he, hHead l]
          change mem (rows + (3 * (v.size + l.val) + k.val)) = _
          rw [← Nat.add_assoc]
          exact hClock l k
        · have hiMax : i.val = m := by have := i.isLt; omega
          have he : i = Fin.last m := Fin.ext hiMax
          rw [he, hLast]
          change mem (rows + (3 * (v.size + m) + k.val)) = _
          rw [← Nat.add_assoc]
          exact hVerdict k
      exact hPadding.trans hOutput.symm
  · intro j hj
    change j < c.size at hj
    rw [hSize] at hj
    exact (hOps j hj).trans (congrArg (fun xs : List ℕ => xs[j]?.getD 0) hGOps)

/-- The native gate tapes, padded original clock outputs, and one added output row form the
complete normalized descriptor of the clock with its memory verdict. -/
theorem description_from_wires {n checks t w : ℕ}
    (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w)))
    (out : Circuit signature n (checks + t * outputWidth w)) (rows ops : ℕ) (mem : ℕ → ℕ)
    (hRows : let v := memoryVerdict advice out
      ∀ j < 3 * v.size, mem (rows + j) = (graphDescription v.code).1[j]?.getD 0)
    (hOps : let v := memoryVerdict advice out
      ∀ j < v.size, mem (ops + j) = (graphDescription v.code).2[j]?.getD 0)
    (hClock : let v := memoryVerdict advice out
      ∀ (i : Fin (checks + t * outputWidth w)) (j : Fin 3),
        mem (rows + 3 * (v.size + i.val) + j.val) =
          (![1, (out.outputs i).toNat, 0] : Fin 3 → ℕ) j)
    (hVerdict : let v := memoryVerdict advice out
      ∀ j : Fin 3, mem (rows + 3 * (v.size + (checks + t * outputWidth w)) + j.val) =
        (![1, (v.outputs 0).toNat, 0] : Fin 3 → ℕ) j) :
    DescriptionImage (checkMemory advice out) rows ops mem := by
  exact description_retainedOutputs out (memoryVerdict advice out) (checkMemory advice out) rows ops
    mem (checkMemory_code advice out) hRows hOps hClock hVerdict

end Cslib.WordRAM.RegisterTrace.Compiler.EventOutput.NativeProbe
