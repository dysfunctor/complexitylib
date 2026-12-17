/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.StreamWriter
public import CslibFrontier.Computability.WordRAM.Trace.JobChunks
import CslibFrontier.Computability.WordRAM.SymbolicExec
import all CslibFrontier.Computability.WordRAM.Trace.StreamWriter
import all CslibFrontier.Computability.WordRAM.Trace.JobChunks

/-!
# A complete job record from the native stream handlers

A job's begin, payload and end actions invoke the three native word-RAM routines.
Their net memory effect writes exactly the semantic live tag, big-endian header and
payload, even though the actual length is filled in after the payload.

* `recordCode_exec`: exact ticks for the handlers of a supplied job.
* `recordData_mem`: the complete consecutive record in its chosen chunk.
* `recordData_cursors`: the next stream position and the current chunk limit.
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Jobs.Writer

open Reg Algorithms.Lean.Huffman

private theorem putBits_empty (a : ℕ) (m : ℕ → ℕ) : putBits a [] m = m := by
  funext i
  by_cases h : i < a <;> simp [putBits_apply, h]

private theorem putBits_single (a : ℕ) (b : Bool) (m : ℕ → ℕ) :
    putBits a [b] m = Function.update m a b.toNat := by
  simpa only [List.nil_append, List.length_nil, Nat.add_zero, putBits_empty] using
    putBits_snoc a [] b m

private theorem putBits_append (a : ℕ) (u v : List Bool) (m : ℕ → ℕ) :
    putBits a (u ++ v) m = putBits (a + u.length) v (putBits a u m) := by
  funext i
  by_cases hi : i < a
  · have hu : i < a + u.length := by omega
    simp [putBits_apply, hi, hu]
  · by_cases hu : i < a + u.length
    · have hleft : i - a < u.length := by omega
      simp [putBits_apply, hi, hu, List.getElem?_append_left hleft]
    · have hright : u.length ≤ i - a := by omega
      have he : i - a - u.length = i - (a + u.length) := by omega
      simp [putBits_apply, hi, hu, List.getElem?_append_right hright,
        List.getElem?_eq_none hright, he]

private theorem putBits_comm (a b : ℕ) (u v : List Bool) (m : ℕ → ℕ)
    (hab : a + u.length ≤ b) :
    putBits a u (putBits b v m) = putBits b v (putBits a u m) := by
  funext i
  by_cases hi : i < b
  · simp [putBits_apply, hi]
  · have ha : ¬ i < a := by omega
    have hlen : u.length ≤ i - a := by omega
    simp [putBits_apply, hi, ha, List.getElem?_eq_none hlen]

private def payloadData : List Bool → Data 12 → Data 12
  | [], x => x
  | b :: bs, x => payloadData bs (appendData (x.set payload b.toNat))

private theorem payloadData_reg (bits : List Bool) (x : Data 12) (r : Reg)
    (hc : r ≠ cursor) (hl : r ≠ len) (hp : r ≠ payload) :
    (payloadData bits x).regs r = x.regs r := by
  induction bits generalizing x with
  | nil => rfl
  | cons _ _ ih =>
    rw [payloadData, ih]
    simp [appendData, Function.update_of_ne, hc, hl, hp]

private theorem payloadData_fields (bits : List Bool) (x : Data 12) :
    (payloadData bits x).mem = putBits (x.regs cursor) bits x.mem ∧
    (payloadData bits x).regs cursor = x.regs cursor + bits.length ∧
    (payloadData bits x).regs len = x.regs len + bits.length := by
  induction bits generalizing x with
  | nil => simp [payloadData, putBits_empty]
  | cons b bs ih =>
    let y := appendData (x.set payload b.toNat)
    have ⟨hm, hc, hl⟩ := ih y
    have hy : y.mem = Function.update x.mem (x.regs cursor) b.toNat ∧
        y.regs cursor = x.regs cursor + 1 ∧ y.regs len = x.regs len + 1 := by
      wram_simp [y, appendData]
    obtain ⟨hmem, hcursor, hlen⟩ := hy
    change (payloadData bs y).mem = _ ∧ (payloadData bs y).regs cursor = _ ∧
      (payloadData bs y).regs len = _
    rw [hm, hc, hl, hmem, hcursor, hlen]
    simp only [List.length_cons]
    have he := putBits_append (x.regs cursor) [b] bs x.mem
    have h1 : putBits (x.regs cursor) (b :: bs) x.mem =
        putBits (x.regs cursor + 1) bs (Function.update x.mem (x.regs cursor) b.toNat) := by
      simpa only [List.singleton_append, List.length_singleton, putBits_single] using he
    exact ⟨h1.symm, by omega, by omega⟩

private theorem beginData_fixed (x : Data 12) (reg : Reg) (hs : reg ≠ scratch)
    (hc : reg ≠ cursor) (hl : reg ≠ limit) (hh : reg ≠ header) (hn : reg ≠ len) :
    (beginData x).regs reg = x.regs reg := by
  by_cases h : x.regs limit < x.regs cursor + x.regs largest <;>
    simp [beginData, h, Function.update_of_ne, hs, hc, hl, hh, hn]

/-- The data obtained from the native record handlers. -/
def recordData (bits : List Bool) (x : Data 12) : Data 12 :=
  closeData (payloadData bits (beginData x))

private theorem payloadBegin_width (bits : List Bool) (x : Data 12) :
    (payloadData bits (beginData x)).regs width = x.regs width := by
  rw [payloadData_reg, beginData_fixed] <;> decide

private theorem payloadBegin_header (bits : List Bool) (x : Data 12) :
    (payloadData bits (beginData x)).regs header = beginAddress x + 1 := by
  have h := payloadData_reg bits (beginData x) header (by decide) (by decide) (by decide)
  exact h.trans (beginData_fields x).2.1

/-- The native writes amount to installing one literal record at its chosen start cell,
leaving all other memory untouched. -/
theorem recordData_mem (bits : List Bool) (x : Data 12) :
    (recordData bits x).mem = putBits (beginAddress x) (records (x.regs width) [bits]) x.mem := by
  let a := beginAddress x
  let h := bitsOfNat (x.regs width) bits.length
  have hw : h.length = x.regs width := length_bitsOfNat _ _
  obtain ⟨hb, _, hcur, hlen, _⟩ := beginData_fields x
  obtain ⟨hm, _, hl⟩ := payloadData_fields bits (beginData x)
  unfold recordData
  rw [closeData_mem, hm, payloadBegin_header, payloadBegin_width, hl, hlen, Nat.zero_add,
    hcur, hb]
  change putBits (a + 1) h (putBits (a + 1 + x.regs width) bits (Function.update x.mem a 1)) = _
  rw [putBits_comm _ _ _ _ _ (by rw [hw]), ← hw]
  rw [← putBits_append]
  have hb₀ := putBits_single a true x.mem
  change putBits a [true] x.mem = Function.update x.mem a 1 at hb₀
  rw [← hb₀, show a + 1 = a + ([true] : List Bool).length from rfl, ← putBits_append]
  simp [records, h, a]

/-- After one record the cursor is immediately after its payload, and the chunk limit
changes exactly when the allocator opened the next chunk. -/
theorem recordData_cursors (bits : List Bool) (x : Data 12) :
    (recordData bits x).regs cursor = beginAddress x + 1 + x.regs width + bits.length ∧
    (recordData bits x).regs limit = if x.regs limit < x.regs cursor + x.regs largest then
      x.regs limit + x.regs chunk else x.regs limit := by
  obtain ⟨_, _, hcur, _, hlim⟩ := beginData_fields x
  have hcur' := (payloadData_fields bits (beginData x)).2.1
  have hlim' := payloadData_reg bits (beginData x) limit (by decide) (by decide) (by decide)
  exact ⟨(closeData_reg _ cursor (by decide) (by decide) (by decide)).trans
      (hcur'.trans (by rw [hcur])),
    (closeData_reg _ limit (by decide) (by decide) (by decide)).trans (hlim'.trans hlim)⟩

end Cslib.WordRAM.RegisterTrace.Jobs.Writer
