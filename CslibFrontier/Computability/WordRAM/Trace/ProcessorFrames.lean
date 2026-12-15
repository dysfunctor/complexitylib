/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.ProcessorPinBaseline
public import CslibFrontier.Computability.WordRAM.Trace.ChunkProcessor
public import CslibFrontier.Computability.WordRAM.Trace.PackedVertex
import all CslibFrontier.Computability.WordRAM.Trace.ChunkProcessor
import all CslibFrontier.Computability.WordRAM.Trace.PackedVertex
import all CslibFrontier.Computability.WordRAM.Trace.ProcessorPinBaseline
import Mathlib.Data.List.OfFn

/-!
# Native exact checker and private processor frame initialization

The pinned prefix source and the native rectangle loop give all input words
for empty checker records and private chunks with blank payloads. Every
literal private tag, terminator and padding bit matches the processor template.
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Jobs.PinBaseline

open Turing.MultiTapeTM Turing.MultiTapeTM.Universal

/-- A literal prefix already written at the source address by the descriptor writer. -/
def PrefixImage (xs : List Bool) (src : ℕ) (m : ℕ → ℕ) : Prop :=
  ∀ i : Fin xs.length, m (src + i.val) = xs[i.val].toNat

/-- Empty checker baselines have the signed checker description and zero in all later slots.
The literal gate sweep fills only the occupied records afterwards. -/
def checkerLayout (program : Desc) (width count src dst : ℕ) : Layout :=
  ⟨src, (delimit (eDesc program)).length, dst, width, count, 0⟩

/-- The private rectangle has the signed chunk header, its raw payload pairs, and padding. -/
def privateLayout (program : Desc) (width count src dst : ℕ) : Layout :=
  ⟨src, (processorSlotPrefix program width).length, dst, width, count, width / 8⟩

/-- The baseline supplies the exact pinned header and zero padding for a checker with no live
records yet. -/
theorem checkerLayout_field (program : Desc) (width count src dst : ℕ) (m : ℕ → ℕ)
    (hi : PrefixImage (delimit (eDesc program)) src m)
    (j : Fin width) :
    let L := checkerLayout program width count src dst
    L.field m j.val = ((vertexWord program width [])[j.val]?.getD false).toNat := by
  let pre := delimit (eDesc program)
  change (if j.val < pre.length then m (src + j.val)
    else if j.val < pre.length + 2 * 0 then 1 - (j.val - pre.length) % 2 else 0) = _
  have hword : vertexWord program width [] =
      pre ++ false :: List.replicate (width - (pre.length + 1)) false := by
    simp only [vertexWord, List.flatMap_nil, List.append_nil, pre]
  rw [hword]
  by_cases hj : j.val < pre.length
  · rw [ite_eq_left hj, List.getElem?_append_left hj, List.getElem?_eq_getElem hj]
    exact hi ⟨j.val, hj⟩
  · rw [ite_eq_right hj, Nat.mul_zero, Nat.add_zero, ite_eq_right hj,
      List.getElem?_append_right (by omega)]
    cases h : j.val - pre.length with
    | zero => rfl
    | succ p =>
      rw [List.getElem?_cons_succ, List.getElem?_replicate]
      split <;> rfl

private theorem doubled_zeros_get (cnt j : ℕ) (h : j < 2 * cnt) :
    (doubled (List.replicate cnt false))[j]? = some (decide (j % 2 = 0)) := by
  induction cnt generalizing j with
  | zero => simp at h
  | succ cnt ih =>
    cases j with
    | zero => rfl
    | succ j =>
      cases j with
      | zero => rfl
      | succ j =>
        have hj : j < 2 * cnt := by omega
        have hm : (j + 1 + 1) % 2 = j % 2 := by omega
        change ([true, false] ++ doubled (List.replicate cnt false))[j + 1 + 1]? =
          some (decide ((j + 1 + 1) % 2 = 0))
        simp only [List.cons_append, List.nil_append, List.getElem?_cons_succ, hm, ih j hj]

private theorem doubled_zeros_length (cnt : ℕ) :
    (doubled (List.replicate cnt false)).length = 2 * cnt := by
  induction cnt with
  | zero => rfl
  | succ cnt ih =>
    change ([true, false] ++ doubled (List.replicate cnt false)).length = _
    simp only [List.length_append, List.length_cons, List.length_nil, ih]
    omega

private theorem residue_toNat (j : ℕ) : 1 - j % 2 = (decide (j % 2 = 0)).toNat := by
  have hm := Nat.mod_lt j (by decide : 0 < 2)
  by_cases h : j % 2 = 0
  · simp [h]
  · have h' : j % 2 = 1 := by omega
    simp [h']

/-- The initialized private baseline is exactly its pinned processor template with all raw
chunk inputs set to zero. This fixes the header, tags, delimiter and padding fields. -/
theorem privateLayout_field (program : Desc) (width count src dst : ℕ) (m : ℕ → ℕ)
    (hi : PrefixImage (processorSlotPrefix program width) src m)
    (j : Fin width) :
    let L := privateLayout program width count src dst
    let word := (processorSlots program width).map (Sum.elim id (fun _ => false))
    L.field m j.val = (word[j.val]?.getD false).toNat := by
  let pre := processorSlotPrefix program width
  let data := doubled (List.replicate (width / 8) false)
  let L := privateLayout program width count src dst
  have hword :
      (processorSlots program width).map (Sum.elim id (fun _ => false)) =
        (pre ++ data) ++ false :: List.replicate (width - ((pre ++ data).length + 1)) false := by
    rw [processorSlots_eval, List.ofFn_const, processorWord, chunk_bits_append]
    have hh : delimit (eDesc program) ++
        delimit (eChunkInput (processorChunkInput width []) ++ List.replicate (width / 8) false) =
        (pre ++ data) ++ [false] := by
      simp only [pre, data, processorSlotPrefix, delimit_eq_doubled, doubled_append,
        List.append_assoc]
    rw [hh]
    simp only [List.length_append, List.length_singleton, List.append_assoc]
    rfl
  have hd : data.length = 2 * (width / 8) := doubled_zeros_length _
  change (if j.val < pre.length then m (src + j.val)
    else if j.val < pre.length + 2 * (width / 8)
      then 1 - (j.val - pre.length) % 2 else 0) = _
  rw [hword]
  by_cases hp : j.val < pre.length
  · rw [ite_eq_left hp, List.getElem?_append_left (by simp only [List.length_append]; omega),
      List.getElem?_append_left hp, List.getElem?_eq_getElem hp]
    exact hi ⟨j.val, hp⟩
  · rw [ite_eq_right hp]
    by_cases hb : j.val < pre.length + 2 * (width / 8)
    · rw [ite_eq_left hb,
        List.getElem?_append_left (by simp only [List.length_append, hd]; exact hb),
        List.getElem?_append_right (by omega), doubled_zeros_get _ _ (by omega)]
      exact residue_toNat _
    · rw [ite_eq_right hb,
        List.getElem?_append_right (by simp only [List.length_append, hd]; omega)]
      cases h : j.val - (pre ++ data).length with
      | zero => rfl
      | succ p =>
      rw [List.getElem?_cons_succ, List.getElem?_replicate]
      split <;> rfl

/-- The bounded native loop writes the exact signed checker header and false padding in
every row while preserving the source and all cells outside the rectangle. -/
theorem checkerLayout_exec (w : ℕ) (program : Desc) (width count src dst : ℕ) (m : ℕ → ℕ)
    (hw : 0 < width) (h2 : Fits w 2) (hi : PrefixImage (delimit (eDesc program)) src m)
    (hsep : src + (delimit (eDesc program)).length ≤ dst)
    (hf : Fits w (dst + count * width)) :
    let L := checkerLayout program width count src dst
    ∃ y, ExecWithin w code (initial L m) y (13 * (count * width) + 2) ∧
      (∀ (p : Fin count) (j : Fin width), y.mem (dst + p.val * width + j.val) =
        ((vertexWord program width [])[j.val]?.getD false).toNat) ∧
      ∀ a, a < dst ∨ dst + count * width ≤ a → y.mem a = m a := by
  obtain ⟨y, hy, hrows, hframe⟩ :=
    code_rows w (checkerLayout program width count src dst) m hw h2 hsep hf
  exact ⟨y, hy, fun p j => (hrows p j).trans (checkerLayout_field program width count src dst m
    hi j), hframe⟩

/-- The same bounded native loop writes the exact private input template with blank payloads
in every row. The later link assignments fill only the reserved payload positions. -/
theorem privateLayout_exec (w : ℕ) (program : Desc) (width count src dst : ℕ) (m : ℕ → ℕ)
    (hw : 0 < width) (h2 : Fits w 2) (hi : PrefixImage (processorSlotPrefix program width) src m)
    (hsep : src + (processorSlotPrefix program width).length ≤ dst)
    (hf : Fits w (dst + count * width)) :
    let L := privateLayout program width count src dst
    let word := (processorSlots program width).map (Sum.elim id (fun _ => false))
    ∃ y, ExecWithin w code (initial L m) y (13 * (count * width) + 2) ∧
      (∀ (p : Fin count) (j : Fin width),
        y.mem (dst + p.val * width + j.val) = (word[j.val]?.getD false).toNat) ∧
      ∀ a, a < dst ∨ dst + count * width ≤ a → y.mem a = m a := by
  obtain ⟨y, hy, hrows, hframe⟩ :=
    code_rows w (privateLayout program width count src dst) m hw h2 hsep hf
  exact ⟨y, hy, fun p j => (hrows p j).trans (privateLayout_field program width count src dst m
    hi j), hframe⟩

end Cslib.WordRAM.RegisterTrace.Jobs.PinBaseline
