/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.JobChunks
public import CslibFrontier.Computability.WordRAM.Trace.AdviceRecords

/-!
# Final reads of the fixed public job stream

In the separate stream address space, the public trace writes its output bits in
order and finally reads every reserved cell. A fixed Boolean circuit on the two
bit vectors evaluates the memory check with those actual read and write probes.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, Section 14,
  wiring the smaller clock][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Jobs

open Circuits Circuits.Boolean Probe BitonicSort BitString

/-- One ordered pass of reads or writes through the separate public stream address space. -/
def streamPass (write : Bool) (base : ℕ) {n : ℕ} (xs : BitString n) : List Probe :=
  List.ofFn fun i => if write then .write (base + i) (xs i).toNat else .read (base + i) (xs i).toNat

private theorem pass_nil (write : Bool) (base : ℕ) (xs : BitString 0) :
    streamPass write base xs = [] := rfl

private theorem pass_succ (write : Bool) (base n : ℕ) (xs : BitString (n + 1)) :
    streamPass write base xs =
      (if write then .write base (xs 0).toNat else .read base (xs 0).toNat) ::
        streamPass write (base + 1) (Fin.tail xs) := by
  rw [streamPass, List.ofFn_succ]
  simp only [Fin.val_zero, Nat.add_zero, streamPass]
  congr 2
  funext i
  simp [Fin.tail, Nat.add_left_comm, Nat.add_comm]

open Circuits.Frontier

/-- Split a flat stream into exactly the public number of consecutive fixed-width inputs. -/
def blocks (width : ℕ) : ℕ → List Bool → List (List Bool)
  | 0, _ => []
  | k + 1, bs => bs.take width :: blocks width k (bs.drop width)

private theorem blocks_flatten (width : ℕ) (bs : List (List Bool))
    (h : ∀ b ∈ bs, b.length = width) : blocks width bs.length bs.flatten = bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    have hw := h b (by simp)
    simp [blocks, List.take_left' hw, List.drop_left' hw, ih fun x hx => h x (by simp [hx])]

/-- The public stream writer's bit at a fixed network input position. -/
def writer (w n ticks : ℕ) (js : List (List Bool)) :
    BitString (processorCount w n ticks * (n / 8)) :=
  fun i => ((reservedStream w n ticks js).flatten[i.val]?).getD false

/-- Reading fixed bit blocks from the writer recovers its correctly sized reserved stream. -/
theorem writer_blocks (w n ticks : ℕ) (js : List (List Bool))
    (hs : (reservedStream w n ticks js).length = processorCount w n ticks)
    (hw : ∀ bs ∈ reservedStream w n ticks js, bs.length = n / 8) :
    blocks (n / 8) (processorCount w n ticks) (List.ofFn (writer w n ticks js)) =
      reservedStream w n ticks js := by
  let bs := reservedStream w n ticks js
  have he (xs : List (List Bool)) (hc : ∀ b ∈ xs, b.length = n / 8) :
      xs.flatten.length = xs.length * (n / 8) := by
    induction xs with
    | nil => simp
    | cons b xs ih =>
      simp [hc b (by simp), ih fun x hx => hc x (by simp [hx]), Nat.succ_mul, Nat.add_comm]
  have hlen : bs.flatten.length = processorCount w n ticks * (n / 8) := (he _ hw).trans (by rw [hs])
  have hbits : List.ofFn (writer w n ticks js) = bs.flatten := by
    apply List.ext_getElem (by simpa only [List.length_ofFn] using hlen.symm)
    intro i hi hj
    simp only [List.getElem_ofFn, writer, List.getElem?_eq_getElem hj, Option.getD_some, bs]
  rw [hbits, ← hs]
  exact blocks_flatten _ _ hw

open Turing Turing.SignedReplay Turing.SignedReplay.PrivateBatch

end Cslib.WordRAM.RegisterTrace.Jobs
