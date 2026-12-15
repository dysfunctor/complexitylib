/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.StreamRecord
public import CslibFrontier.Computability.WordRAM.Trace.StreamReadback
import all CslibFrontier.Computability.WordRAM.Trace.StreamReadback
import all CslibFrontier.Computability.WordRAM.Trace.StreamRecord
import all CslibFrontier.Computability.WordRAM.Trace.StreamWriter
import all CslibFrontier.Computability.WordRAM.Trace.JobChunks
import all CslibFrontier.Computability.WordRAM.Trace.JobIssuance

/-!
# Native writer memory agrees with the public job stream

For a supplied sequence of issued jobs, the native handlers charge a fixed amount per payload
and header bit. Chunk selection uses the largest allowed job record. The native program leaves
the same padded bits that the public stream reader expects. It relies on zero initial memory
in the separate output region.

* `streamTicks_le`: a linear upper bound in the number of charged commands.
* `streamData_reserved`: the exact memory image of the written and reserved chunks.
* `streamCode_readback`: executing the supplied handlers leaves each reserved readback bit
  at its assigned physical address.
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Jobs.Writer

open Reg

private theorem record_param (bits : List Bool) (x : Data 12) {i : Reg}
    (hi : i = chunk ∨ i = width ∨ i = largest ∨ i = one) :
    (recordData bits x).regs i = x.regs i := by
  rcases hi with rfl | rfl | rfl | rfl <;>
    rw [recordData, closeData_reg, payloadData_reg, beginData_fixed] <;> decide

private theorem record_cursor_limit (bits : List Bool) (x : Data 12)
    (hj : 1 + x.regs width + bits.length ≤ x.regs largest)
    (hc : x.regs largest ≤ x.regs chunk) :
    (recordData bits x).regs cursor ≤ (recordData bits x).regs limit ∧
    (recordData bits x).regs limit ≤ x.regs limit + x.regs chunk := by
  obtain ⟨hcur, hlim⟩ := recordData_cursors bits x
  rw [hcur, hlim, beginAddress]
  split <;> omega

/-- Execute the individual native handlers for the given sequence of complete jobs. -/
def streamCode : List (List Bool) → Code .exact 12
  | [] => .op (.copy one one)
  | j :: js => .seq (recordCode j) (streamCode js)

/-- The resulting physical state after all the native handlers. -/
def streamData : List (List Bool) → Data 12 → Data 12
  | [], x => x
  | j :: js, x => streamData js (recordData j x)

/-- Handler clock including the final no-op for an empty suffix. -/
def streamTicks (h : ℕ) : List (List Bool) → ℕ
  | [] => 1
  | j :: js => (4 * j.length + 6 * h + 13) + streamTicks h js

/-- The total native writer clock is linear in the charged command count at fixed header width. -/
theorem streamTicks_le (h : ℕ) (js : List (List Bool)) :
    streamTicks h js ≤ (6 * h + 13) * (encode js).length + 1 := by
  induction js with
  | nil => simp [streamTicks, encode]
  | cons j js ih =>
    rw [streamTicks, encode]
    simp only [List.length_cons, List.length_append, List.length_map,
      Nat.mul_add, Nat.mul_succ] at *
    have hbits : 4 * j.length ≤ (6 * h + 13) * j.length :=
      Nat.mul_le_mul_right _ (by omega)
    omega

/-- Native exact-basis execution of the entire sequence. The address bound permits a chunk
change at every job, which suffices to certify all intermediate register results. -/
theorem streamCode_exec (w : ℕ) (js : List (List Bool)) (x : Data 12) (hw : w ≠ 0)
    (hcursor : x.regs cursor ≤ x.regs limit)
    (hj : ∀ j ∈ js, 1 + x.regs width + j.length ≤ x.regs largest)
    (hchunk : x.regs largest ≤ x.regs chunk)
    (hfit : Fits w (x.regs limit + (js.length + 1) * x.regs chunk))
    (hone : x.regs one = 1) :
    Exec w (streamCode js) x (streamData js x) (streamTicks (x.regs width) js) := by
  induction js generalizing x with
  | nil => exact Exec.copy_self
  | cons j js ih =>
    let y := recordData j x
    have hw' : y.regs width = x.regs width := record_param j x (.inr (.inl rfl))
    have hm' : y.regs largest = x.regs largest := record_param j x (.inr (.inr (.inl rfl)))
    have hc' : y.regs chunk = x.regs chunk := record_param j x (.inl rfl)
    have ho : y.regs one = 1 := (record_param j x (.inr (.inr (.inr rfl)))).trans hone
    have hhead := hj j (by simp)
    obtain ⟨hcur, hlim⟩ := record_cursor_limit j x hhead hchunk
    have hmul : x.regs chunk ≤ ((j :: js).length + 1) * x.regs chunk :=
      Nat.le_mul_of_pos_left _ (by omega)
    have ha := hfit.of_le (Nat.add_le_add_left hmul (x.regs limit))
    have ht : Fits w (y.regs limit + (js.length + 1) * y.regs chunk) := by
      apply hfit.of_le
      simp only [hc', List.length_cons, Nat.add_mul, Nat.one_mul]
      change y.regs limit ≤ x.regs limit + x.regs chunk at hlim
      omega
    have htail := ih y hcur (by
      rw [hw', hm']
      exact fun b hb => hj b (List.mem_cons_of_mem _ hb))
      (by rw [hm', hc']; exact hchunk) ht ho
    have hr := recordCode_exec w j x hw hcursor hhead hchunk ha hone
    rw [hw'] at htail
    exact hr.seq htail

private theorem putBits_after (base a : ℕ) (bits : List Bool) (m : ℕ → ℕ)
    (h : base + bits.length ≤ a) : putBits base bits m a = m a := by
  have hn : ¬ a < base := by omega
  have hl : bits.length ≤ a - base := by omega
  simp [putBits_apply, hn, List.getElem?_eq_none hl]

private theorem putBits_zeros (base count : ℕ) (m : ℕ → ℕ) (h : ∀ a, base ≤ a → m a = 0) :
    putBits base (List.replicate count false) m = m := by
  funext a
  by_cases ha : a < base
  · simp [putBits_apply, ha]
  · by_cases hi : a - base < count
    · have hlen : a - base < (List.replicate count false).length := by simpa using hi
      simp [putBits_apply, ha, h a (by omega), List.getElem?_eq_getElem hlen]
    · exact putBits_after base a _ m (by simp only [List.length_replicate]; omega)

private theorem putBits_pad (w J base : ℕ) (cur : List (List Bool)) (m : ℕ → ℕ)
    (hzero : ∀ a, base ≤ a → m a = 0) :
    putBits base (chunkBits w J cur) m = putBits base (records w cur) m := by
  rw [chunkBits, putBits_append]
  apply putBits_zeros
  intro a ha
  rw [putBits_after _ _ _ _ ha]
  exact hzero a (by omega)

private theorem recordLength (w : ℕ) (j : List Bool) :
    (records w [j]).length = 1 + w + j.length := singleton_length w j

private theorem streamData_mem_from (js cur : List (List Bool)) (base : ℕ) (x : Data 12)
    (m : ℕ → ℕ) (hzero : ∀ a, base ≤ a → m a = 0)
    (hstart : x.regs cursor = base + (records (x.regs width) cur).length)
    (hend : x.regs limit = base + x.regs chunk)
    (hcur : (records (x.regs width) cur).length ≤ x.regs chunk)
    (hchunk : x.regs largest ≤ x.regs chunk)
    (hj : ∀ j ∈ js, 1 + x.regs width + j.length ≤ x.regs largest)
    (hmem : x.mem = putBits base (records (x.regs width) cur) m) :
    (streamData js x).mem = putBits base
      ((group (x.regs width) (x.regs chunk) (x.regs largest) cur js).flatMap
        (chunkBits (x.regs width) (x.regs chunk))) m := by
  induction js generalizing base x cur m with
  | nil =>
    simpa only [streamData, group, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      putBits_pad _ _ _ _ _ hzero] using hmem
  | cons j js ih =>
    let y := recordData j x
    have hw : y.regs width = x.regs width := record_param j x (.inr (.inl rfl))
    have ha : y.regs largest = x.regs largest := record_param j x (.inr (.inr (.inl rfl)))
    have hc : y.regs chunk = x.regs chunk := record_param j x (.inl rfl)
    have hhead := hj j (by simp)
    have htail : ∀ j ∈ js, 1 + y.regs width + j.length ≤ y.regs largest := by
      rw [hw, ha]
      exact fun b hb => hj b (List.mem_cons_of_mem _ hb)
    have hchunk' : y.regs largest ≤ y.regs chunk := by simpa only [ha, hc] using hchunk
    obtain ⟨hycur, hylim⟩ := recordData_cursors j x
    have hym := recordData_mem j x
    change y.mem = _ at hym
    change y.regs cursor = _ at hycur
    change y.regs limit = _ at hylim
    by_cases hstay : (records (x.regs width) cur).length + x.regs largest ≤ x.regs chunk
    · have hno : ¬ x.regs limit < x.regs cursor + x.regs largest := by omega
      have hya : beginAddress x = base + (records (x.regs width) cur).length := by
        rw [beginAddress, ite_eq_right hno, hstart]
      have hhend : y.regs limit = base + y.regs chunk := by
        rw [hylim, ite_eq_right hno, hend, hc]
      have hhcur : (records (y.regs width) (cur ++ [j])).length ≤ y.regs chunk := by
        rw [hw, hc, records_append, List.length_append, recordLength]
        omega
      have hhstart : y.regs cursor = base + (records (y.regs width) (cur ++ [j])).length := by
        rw [hycur, hya, hw, records_append, List.length_append, recordLength]
        omega
      have hhmem : y.mem = putBits base (records (y.regs width) (cur ++ [j])) m := by
        rw [hym, hw, hya, hmem, records_append, putBits_append]
      have hh := ih (cur ++ [j]) base y m hzero hhstart hhend hhcur hchunk' htail hhmem
      simpa only [streamData, group, hstay, ite_true, hw, hc, ha] using hh
    · have hnew : x.regs limit < x.regs cursor + x.regs largest := by omega
      have hya : beginAddress x = base + x.regs chunk := by
        rw [beginAddress, ite_eq_left hnew, hend]
      let nextBase := base + x.regs chunk
      let done := putBits base (chunkBits (x.regs width) (x.regs chunk) cur) m
      have hpad : done = x.mem := by
        rw [hmem]
        exact putBits_pad _ _ _ _ _ hzero
      have hdone : ∀ a, nextBase ≤ a → done a = 0 := by
        intro a h
        have hlen := chunkBits_length (x.regs width) (x.regs chunk) cur hcur
        have hspan : base + (chunkBits (x.regs width) (x.regs chunk) cur).length ≤ a := by
          rw [hlen]
          exact h
        rw [show done a = putBits base (chunkBits (x.regs width) (x.regs chunk) cur) m a from rfl,
          putBits_after _ _ _ _ hspan]
        exact hzero a (by omega)
      have hhend : y.regs limit = nextBase + y.regs chunk := by
        rw [hylim, ite_eq_left hnew, hend, hc]
      have hhcur : (records (y.regs width) [j]).length ≤ y.regs chunk := by
        rw [hw, hc, recordLength]
        omega
      have hhstart : y.regs cursor = nextBase + (records (y.regs width) [j]).length := by
        rw [hycur, hya, hw, recordLength]
        dsimp only [nextBase]
        omega
      have hhmem : y.mem = putBits nextBase (records (y.regs width) [j]) done := by
        rw [hym, hw, hya, hpad]
      have hh := ih [j] nextBase y done hdone hhstart hhend hhcur hchunk' htail hhmem
      have hlen := chunkBits_length (x.regs width) (x.regs chunk) cur hcur
      rw [streamData, group, ite_eq_right hstay, List.flatMap_cons, putBits_append, hlen]
      simpa only [hw, hc, ha] using hh

/-- Supply the public chunk dimensions and first output address to the writer bank. -/
def initialWriter (n base : ℕ) (m : ℕ → ℕ) : Data 12 :=
  ⟨![base, base + n / 8, n / 8, 1 + headerWidth n + n.sqrt, headerWidth n, 0,
    0, 0, 0, 1, 0, 0], m⟩

/-- The native online allocation produces the same consecutive padded chunks as the
public reservation, using previously zero memory for each skipped cell. -/
theorem streamData_mem (n base : ℕ) (hn : 4096 ≤ n) (js : List (List Bool))
    (hj : ∀ j ∈ js, j.length ≤ n.sqrt) (m : ℕ → ℕ) (hzero : ∀ a, base ≤ a → m a = 0) :
    (streamData js (initialWriter n base m)).mem = putBits base (stream n js).flatten m := by
  have hh := maxRecord_half n hn
  have hs := streamData_mem_from js [] base (initialWriter n base m) m hzero
    (by simp [initialWriter, cursor, records]) rfl
    (by simp [initialWriter, chunk, records]) (by
      change 1 + headerWidth n + n.sqrt ≤ n / 8
      omega)
    (by
      intro j hj'
      change 1 + headerWidth n + j.length ≤ 1 + headerWidth n + n.sqrt
      have := hj j hj'
      omega)
    (by simp only [initialWriter, records, putBits_empty])
  have hw : (initialWriter n base m).regs width = headerWidth n := rfl
  have hc : (initialWriter n base m).regs chunk = n / 8 := rfl
  have hb : (initialWriter n base m).regs largest = 1 + headerWidth n + n.sqrt := rfl
  simpa only [stream, chunks, List.flatMap_def, hw, hc, hb] using hs

private theorem flatten_zeros (k width : ℕ) :
    (List.replicate k (List.replicate width false)).flatten = List.replicate (k * width) false := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.flatten_cons, ih, ← List.replicate_add, Nat.succ_mul,
      Nat.add_comm]

/-- Zero-filled spare processors require no writes, so the same native memory image gives
the entire reserved stream. -/
theorem streamData_reserved (w n t base : ℕ) (hn : 4096 ≤ n) (js : List (List Bool))
    (hj : ∀ j ∈ js, j.length ≤ n.sqrt) (m : ℕ → ℕ) (hzero : ∀ a, base ≤ a → m a = 0) :
    (streamData js (initialWriter n base m)).mem =
      putBits base (reservedStream w n t js).flatten m := by
  rw [streamData_mem n base hn js hj m hzero, reservedStream, List.flatten_append,
    flatten_zeros, putBits_append]
  symm
  apply putBits_zeros
  intro a ha
  rw [putBits_after _ _ _ _ ha]
  exact hzero a (by omega)

/-- Executing the native handlers of an accepted job stream leaves the exact readback bits
at consecutive physical addresses, within a linear budget in the number of charged commands. -/
theorem streamCode_readback (w n t base : ℕ) (hn : 4096 ≤ n) (hw : w ≠ 0)
    (js : List (List Bool)) (hj : ∀ j ∈ js, j.length ≤ n.sqrt)
    (hcost : (encode js).length ≤ t) (hfit : Fits w (base + (js.length + 2) * (n / 8)))
    (m : ℕ → ℕ) (hzero : ∀ a, base ≤ a → m a = 0) :
    ∃ y : Data 12, ExecWithin w (streamCode js) (initialWriter n base m) y
      ((6 * headerWidth n + 13) * t + 1) ∧
      ∀ i : Fin (processorCount w n t * (n / 8)), y.mem (base + i.val) =
        (writer w n t js i).toNat := by
  let x := initialWriter n base m
  have hchunk := maxRecord_half n hn
  have he := streamCode_exec w js x hw
    (show base ≤ base + n / 8 by omega)
    (fun j hj' => by
      change 1 + headerWidth n + j.length ≤ 1 + headerWidth n + n.sqrt
      have := hj j hj'
      omega)
    (show 1 + headerWidth n + n.sqrt ≤ n / 8 by omega)
    (by
      change Fits w (base + n / 8 + (js.length + 1) * (n / 8))
      simpa only [show js.length + 2 = 1 + (js.length + 1) by omega, Nat.add_mul,
        Nat.one_mul, Nat.add_assoc] using hfit)
    rfl
  change Exec w (streamCode js) x (streamData js x) (streamTicks (headerWidth n) js) at he
  have hb := (streamTicks_le (headerWidth n) js).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ hcost) 1)
  refine ⟨streamData js x, he.within.mono hb, fun i => ?_⟩
  rw [show x = initialWriter n base m from rfl, streamData_reserved w n t base hn js hj m hzero]
  have ht : ¬ base + i.val < base := by omega
  have hm : m (base + i.val) = 0 := hzero _ (by omega)
  simp only [putBits_apply, ht, ite_false, Nat.add_sub_cancel_left, writer, hm]
  cases (reservedStream w n t js).flatten[i.val]? <;> rfl

end Cslib.WordRAM.RegisterTrace.Jobs.Writer
