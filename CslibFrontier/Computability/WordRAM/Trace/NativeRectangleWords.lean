/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.PreparedPublicRectangle
public import CslibFrontier.Computability.WordRAM.Trace.PhysicalCheckerPorts
import all CslibFrontier.Computability.WordRAM.Trace.PackedVertex
import all CslibFrontier.Computability.WordRAM.Trace.CheckerSlots
import all CslibFrontier.Computability.WordRAM.Trace.GraphPinTags
import all CslibFrontier.Computability.WordRAM.Trace.PackedAddress
import all CslibFrontier.Computability.WordRAM.Trace.PackedCheckerGraph
import all CslibFrontier.Computability.WordRAM.Trace.PackedPinRecord
import all CslibFrontier.Computability.WordRAM.Trace.PackedPinSweep
import all CslibFrontier.Computability.WordRAM.Trace.PreparedGraphCheckers
import all CslibFrontier.Computability.WordRAM.Trace.PreparedNativeGraph

/-! # Exact signed checker words in the emitted public rectangle -/

public section

namespace Cslib.WordRAM.Probe.NativeTraceCheck

open Circuits Circuits.Boolean Turing.MultiTapeTM Turing.MultiTapeTM.Universal
open RegisterTrace.Compiler.PairSweep
open RegisterTrace.Jobs RegisterTrace.Jobs.CheckerPins
open scoped Nat

private theorem flatMap_record_get (vs : List VertexCheck) (k f : ℕ)
    (hk : k < vs.length) (hf : f < 12) :
    (vs.flatMap VertexCheck.word)[12 * k + f]? = vs[k].word[f]? := by
  induction k generalizing vs with
  | zero =>
    cases vs with
    | nil => simp at hk
    | cons v vs =>
      simpa only [Nat.mul_zero, Nat.zero_add, List.flatMap_cons, List.getElem_cons_zero] using
        (List.getElem?_append_left (l₁ := v.word) (l₂ := vs.flatMap VertexCheck.word)
          (i := f) (by simpa [VertexCheck.word] using hf))
  | succ k ih =>
    cases vs with
    | nil => simp at hk
    | cons v vs =>
      have hv : v.word.length = 12 := by simp [VertexCheck.word]
      simp only [List.flatMap_cons, List.getElem_cons_succ]
      rw [List.getElem?_append_right (by omega), show 12 * (k + 1) + f - v.word.length =
        12 * k + f by omega]
      exact ih vs (by simpa only [List.length_cons, Nat.succ_lt_succ_iff] using hk)

private theorem emptyWord_get (checker : Desc) (width j : ℕ)
    (hj : (delimit (eDesc checker)).length ≤ j) :
    ((vertexWord checker width [])[j]?.getD false) = false := by
  simp only [vertexWord, List.flatMap_nil, List.append_nil]
  rw [List.getElem?_append_right hj, ← List.replicate_succ, List.getElem?_replicate]
  split <;> rfl

private theorem word_get (checker : Desc) (width : ℕ) (vs : List VertexCheck) (j : ℕ) :
    ((vertexWord checker width vs)[j]?.getD false) =
      if h : (delimit (eDesc checker)).length ≤ j ∧
          (j - (delimit (eDesc checker)).length) / 12 < vs.length then
        vs[(j - (delimit (eDesc checker)).length) / 12].word[
          (j - (delimit (eDesc checker)).length) % 12]?.getD false
      else (vertexWord checker width [])[j]?.getD false := by
  let h := (delimit (eDesc checker)).length
  have hlen : (vs.flatMap VertexCheck.word).length = 12 * vs.length := by
    induction vs with
    | nil => rfl
    | cons v vs ih =>
      simp only [List.flatMap_cons, List.length_append, VertexCheck.word, List.length_cons,
        List.length_ofFn, ih, Nat.mul_succ]
      omega
  by_cases hj : j < h
  · rw [dite_eq_right (by omega)]
    unfold vertexWord
    rw [List.getElem?_append_left (by rw [List.length_append]; omega),
      List.getElem?_append_left hj, List.getElem?_append_left (by rw [List.length_append]; omega),
      List.getElem?_append_left hj]
  · have hle : h ≤ j := by omega
    have hf := Nat.mod_lt (j - h) (by decide : 0 < 12)
    have hdiv : j - h = 12 * ((j - h) / 12) + (j - h) % 12 :=
      (Nat.div_add_mod _ _).symm
    by_cases hk : (j - h) / 12 < vs.length
    · rw [dite_eq_left ⟨hle, hk⟩]
      unfold vertexWord
      rw [List.getElem?_append_left (by rw [List.length_append, hlen]; omega),
        List.getElem?_append_right hle]
      conv_lhs => rw [hdiv]
      rw [flatMap_record_get _ _ _ hk hf]
    · rw [dite_eq_right (by omega), emptyWord_get checker width j hle]
      unfold vertexWord
      rw [List.getElem?_append_right (by rw [List.length_append, hlen]; omega),
        ← List.replicate_succ, List.getElem?_replicate]
      split <;> rfl

private theorem record_get (k : Kind) (f : ℕ) (hf : f < 12) :
    (((VertexCheck.ofTable (vertexTable k.test) (fun _ => false)).word)[f]?.getD false) =
      if h : f < 9 then
        if f = 0 then true else vertexTable k.test ⟨f - 1, by omega⟩
      else false := by
  cases f with
  | zero => rfl
  | succ f =>
    have hf' : f < 11 := by omega
    rw [VertexCheck.word, List.getElem?_cons_succ, List.getElem?_ofFn, dite_eq_left hf',
      Option.getD_some]
    by_cases ht : f < 8
    · rw [dite_eq_left (by omega), ite_eq_right (by omega)]
      exact Fin.append_left _ _ (⟨f, ht⟩ : Fin 8)
    · rw [dite_eq_right (by omega)]
      let i : Fin 3 := ⟨f - 8, by omega⟩
      have he : Fin.natAdd 8 i = (⟨f, hf'⟩ : Fin 11) := Fin.ext (by dsimp [i]; omega)
      rw [← he]
      exact Fin.append_right _ _ i

/-- The public writer installs exactly the canonical signed checker words, with every
raw incidence initialized to zero. -/
theorem WrittenRectangle.checkerWord {n o : ℕ} {C : Circuit signature n o}
    {checker processor : Desc} {src width R : ℕ} {hn : 24 ≤ width}
    {hh : 2 * ((delimit (eDesc checker)).length + 1) ≤ width}
    {description result : ℕ → ℕ} (hw : WrittenRectangle C checker processor src width R hn hh
      description result) :
    let L := rectangle C checker processor src width R
    let N := nativeLayout C L.circuitBase
    let records := checkerRecords C N.opcodes N.tags
    ∀ (p : Fin L.checkerCount) (j : Fin width),
      result (L.checkerBase + p.val * width + j.val) =
        (((((checkerWords checker width records).map
          (List.map (Sum.elim id (fun _ => false))))[p.val]?).bind
          (fun word => word[j.val]?)).getD false).toNat := by
  intro L N records p j
  let head := (delimit (eDesc checker)).length
  let cap := width / 24
  let S := TagTape.sweepLayout C N.opcodes N.tags N.pins width head
  let vs := labelledChecks records (fun _ => false)
  let batch := (vs.drop (cap * p.val)).take cap
  let a := L.checkerBase + p.val * width + j.val
  have hc : 0 < cap := by dsimp [cap]; omega
  have hlen : vs.length = S.count := by
    simp only [vs, labelledChecks, List.length_map, records, checkerRecords, List.length_ofFn]
    rfl
  have hp : p.val < vs.length ⌈/⌉ cap := by rw [hlen]; exact p.isLt
  have hb : p.val < (vertexBatches width vs).length := by
    rw [vertexBatches_length]
    exact hp
  have hbatch : (vertexBatches width vs)[p.val] = batch :=
    splitReplicate_get cap _ p.val hp vs
  change result a = _
  rw [checkerWords_eval, List.getElem?_map, List.getElem?_eq_getElem hb, hbatch]
  simp only [Option.map_some, Option.bind_some]
  rw [word_get]
  let k := (j.val - head) / 12
  let f := (j.val - head) % 12
  have hf : f < 12 := Nat.mod_lt _ (by decide)
  have hj : j.val - head = 12 * k + f := (Nat.div_add_mod _ _).symm
  have identify (v : Fin S.count) (t : ℕ) (ht : t < 12)
      (he : a = pinAddress N.pins width head v.val t) :
      head ≤ j.val ∧ k < batch.length ∧ v.val = cap * p.val + k ∧ t = f := by
    let cell := PackedAddress.address width head v.val t
    have hslot : cell.2 < width := PackedAddress.address_slot_lt _ _ _ _ hn hh ht
    have hmul : (cell.1 * width + cell.2) / width = cell.1 := by
      rw [Nat.mul_comm, Nat.mul_add_div (by omega : 0 < width),
        Nat.div_eq_of_lt hslot, Nat.add_zero]
    have hrow : (p.val * width + j.val) / width = p.val := by
      rw [Nat.mul_comm, Nat.mul_add_div (by omega : 0 < width),
        Nat.div_eq_of_lt j.isLt, Nat.add_zero]
    have he' : p.val * width + j.val = cell.1 * width + cell.2 := by
      change N.pins + p.val * width + j.val = N.pins + cell.1 * width + cell.2 at he
      omega
    have hr : p.val = v.val / cap := by
      rw [he', hmul] at hrow
      exact hrow.symm
    have hs : j.val = head + 12 * (v.val % cap) + t := by
      change p.val * width + j.val =
        (v.val / cap) * width + (head + 12 * (v.val % cap) + t) at he'
      rw [hr] at he'
      omega
    have hv : cap * (v.val / cap) + v.val % cap = v.val := Nat.div_add_mod _ _
    have hf' : t = f := by omega
    have hk' : k = v.val % cap := by omega
    have hvr : v.val = cap * p.val + k := by rw [hr, hk']; exact hv.symm
    have hlt : k < batch.length := by
      have hmod := Nat.mod_lt v.val hc
      have hvc := v.isLt
      simp only [batch, List.length_take, List.length_drop, Nat.lt_min, hlen]
      omega
    exact ⟨by omega, hlt, hvr, hf'⟩
  have outside (h : ¬ (head ≤ j.val ∧ k < batch.length ∧ f < 9)) :
      ∀ u : Fin S.count,
        a < pinAddress N.pins width head u.val 0 ∨
          pinAddress N.pins width head u.val 0 + 9 ≤ a := by
    intro u
    by_contra! hu
    let t := a - pinAddress N.pins width head u.val 0
    have ht : t < 9 := by omega
    have he : a = pinAddress N.pins width head u.val t := by
      rw [pinAddress_add]
      omega
    obtain ⟨hh', hk', _, hf'⟩ := identify u t (by omega) he
    exact h ⟨hh', hk', hf' ▸ ht⟩
  by_cases hactive : head ≤ j.val ∧ k < batch.length
  · rw [dite_eq_left hactive]
    have hk : k < cap := (Nat.lt_min.mp (show k < min cap (vs.length - cap * p.val) by
      simpa only [batch, List.length_take, List.length_drop] using hactive.2)).1
    let v : Fin S.count := ⟨cap * p.val + k, by
      have h := hactive.2
      simp only [batch, List.length_take, List.length_drop, Nat.lt_min, hlen] at h
      omega⟩
    have hvr : v.val / cap = p.val := by
      simp only [v, Nat.mul_add_div hc, Nat.div_eq_of_lt hk, Nat.add_zero]
    have hvs : v.val % cap = k := by
      change (cap * p.val + k) % cap = k
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hk]
    have ha : a = pinAddress N.pins width head v.val f := by
      change N.pins + p.val * width + j.val =
        N.pins + (v.val / cap) * width + (head + 12 * (v.val % cap) + f)
      rw [hvr, hvs]
      omega
    have hcheck : batch[k]'hactive.2 =
        VertexCheck.ofTable (vertexTable (TagTape.circuitKind C N.opcodes N.tags v).test)
          (fun _ => false) := by
      simp only [batch, List.getElem_take, List.getElem_drop, vs, labelledChecks,
        List.getElem_map, records, checkerRecords, List.getElem_ofFn, v, Function.comp_def]
      rfl
    rw [hcheck, record_get _ _ hf]
    by_cases ht : f < 9
    · rw [dite_eq_left ht]
      have hpin := hw.pins v
      change result (pinAddress N.pins width head v.val 0) = 1 ∧
        ∀ q : Fin 8, result (pinAddress N.pins width head v.val (1 + q.val)) =
          (vertexTable (TagTape.circuitKind C N.opcodes N.tags v).test q).toNat at hpin
      by_cases hz : f = 0
      · simpa only [ha, hz, ite_true, Bool.toNat_true] using hpin.1
      · simpa only [ha, ite_eq_right hz, show 1 + (f - 1) = f by omega] using
          hpin.2 (⟨f - 1, by omega⟩ : Fin 8)
    · rw [dite_eq_right ht]
      have ho := hw.padding p j (outside (fun h => ht h.2.2))
      exact ho.trans (congrArg Bool.toNat (emptyWord_get checker width j.val hactive.1))
  · rw [dite_eq_right hactive]
    exact hw.padding p j (outside (fun h => hactive ⟨h.1, h.2.1⟩))

end Cslib.WordRAM.Probe.NativeTraceCheck

end
