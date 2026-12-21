/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.PhysicalBucketDescriptor
public import CslibFrontier.Computability.WordRAM.Trace.ButterflyBucketReady
import all CslibFrontier.Computability.WordRAM.Trace.ButterflyRelayScan
import all CslibFrontier.Computability.WordRAM.Trace.ButterflyPhysicalClock
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.PhysicalBucketDescriptor

/-!
# Physical memory of a private cursor-zero bucket

The shared private cut assembler places the four network words and both
literal sections at the native bucket addresses. Word zero retains the
ordinary input length convention.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 14][OpenAI2026HamiltonianPermanent]
-/

public section

open Cslib.BitString.TapeField

namespace Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.NativeWeightedBucket

open Layers Clock
open Cslib.Circuits.Frontier.SixPartyLayout.NativeMotifInput

/-- The standard input word prefix precedes the first outgoing port. -/
abbrev inputBase : ℕ := 1936 + 1

/-- Number of physical bits in each port. -/
abbrev inputPortSize (h low r k w : ℕ) : ℕ :=
  portSize h low (Clock.tickWidth r k w + Clock.memoryWidth h low w)

/-- The fixed row begins after the four incident words. -/
abbrev inputFixed (h low r k w : ℕ) : ℕ := inputBase + 4 * inputPortSize h low r k w

/-- The clipped values begin after the fixed row and its zero slot. -/
abbrev inputClip (h low r k w : ℕ) : ℕ := inputFixed h low r k w + ((r + 2) * k + (w + 1))

/-- Exact input words emitted by the reusable raw assembler for this bucket. -/
noncomputable def inputWords {h low r k w : ℕ} (head : Fin 1936 → ℕ)
    (v : Position h) (arcs : List (Arc h)) (covers : ∀ i, packetArc v i ∈ arcs)
    (start : PublicWiring.Row r k) (slice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w)))
    (bits : Arc h → Port h low r k w → Bool) : List ℕ :=
  frameWords (rawFrame (List.ofFn head)
      (packetRefs (ports := inputPortSize h low r k w) v arcs covers) (publicTape start slice),
    List.ofFn (arcTape arcs bits))

private theorem read_segment {n : ℕ} (before after : List ℕ) (f : Fin n → ℕ) (i : Fin n) :
    (Data.init (before ++ List.ofFn f ++ after) : Data 1936).mem
      (before.length + 1 + i.val) = f i := by
  have hi : i.val < (List.ofFn f).length := by rw [List.length_ofFn]; exact i.isLt
  rw [show before.length + 1 + i.val = (before.length + i.val) + 1 by omega,
    Data.init_mem_succ, List.getD_eq_getElem?_getD, List.append_assoc,
    List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    List.getElem?_append_left hi, List.getElem?_eq_getElem hi, List.getElem_ofFn]
  rfl

private noncomputable def portWords {h low r k w : ℕ} (v : Position h)
    (bits : Arc h → Port h low r k w → Bool) (i : Fin 4) : List ℕ :=
  List.ofFn (fun j : Fin (inputPortSize h low r k w) =>
    (bits (packetArc v i) (portIndex.symm j)).toNat)

private theorem portWords_length {h low r k w : ℕ} (v : Position h)
    (bits : Arc h → Port h low r k w → Bool) (i : Fin 4) :
    (portWords v bits i).length = inputPortSize h low r k w := List.length_ofFn

private def fixedWords {r k w : ℕ} (start : PublicWiring.Row r k) : List ℕ :=
  List.ofFn (fun j => (BucketLiterals.fixedWord w start j).toNat)

private def clipWords {w : ℕ} (slice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w))) : List ℕ :=
  List.ofFn (fun z : Fin (slice.length * w) =>
    let (i, j) := finProdFinEquiv.symm z
    (BitString.highBits w (slice[i]).2.val j).toNat)

private theorem inputWords_eq {h low r k w : ℕ} (head : Fin 1936 → ℕ)
    (v : Position h) (arcs : List (Arc h)) (covers : ∀ i, packetArc v i ∈ arcs)
    (start : PublicWiring.Row r k) (slice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w)))
    (bits : Arc h → Port h low r k w → Bool) :
    inputWords head v arcs covers start slice bits =
      List.ofFn head ++ portWords v bits 0 ++ portWords v bits 1 ++ portWords v bits 2 ++
        portWords v bits 3 ++ fixedWords (w := w) start ++ clipWords slice := by
  rw [inputWords, rawFrame_words]
  let D := packetRefs (ports := inputPortSize h low r k w) (fixedSize := (r + 2) * k + (w + 1))
    (clipSize := slice.length * w) v arcs covers
  let pub := publicTape start slice
  let guess := arcTape arcs bits
  have port (i : Fin 4) : List.ofFn (fun j => (FieldRef.read pub guess (D.port i) j).toNat) =
      portWords v bits i := by
    apply congrArg List.ofFn
    funext j
    have h := packetRef_port v arcs covers pub bits i (portIndex.symm j)
    rw [Equiv.apply_symm_apply] at h
    exact congrArg Bool.toNat h
  have fixed : List.ofFn (fun j => (FieldRef.read pub guess D.fixed j).toNat) =
      fixedWords (w := w) start := by
    rw [packetRef_fixed v arcs covers start slice guess, fixedWords]
  have clip : List.ofFn (fun j => (FieldRef.read pub guess D.clipped j).toNat) =
      clipWords slice := by
    apply congrArg List.ofFn
    funext z
    obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective z
    have h := packetRef_clipped v arcs covers start slice guess i j
    simpa only [clipWords, Equiv.symm_apply_apply] using congrArg Bool.toNat h
  change List.ofFn head ++ packetWords D pub guess = _
  simp only [packetWords, port, fixed, clip, List.append_assoc]

/-- The emitted list ends at the end of the actual clipped literal range. -/
theorem inputWords_length {h low r k w : ℕ} (head : Fin 1936 → ℕ)
    (v : Position h) (arcs : List (Arc h)) (covers : ∀ i, packetArc v i ∈ arcs)
    (start : PublicWiring.Row r k) (slice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w)))
    (bits : Arc h → Port h low r k w → Bool) :
    (inputWords head v arcs covers start slice bits).length + 1 =
      inputClip h low r k w + slice.length * w := by
  rw [inputWords_eq]
  simp only [List.length_append, List.length_ofFn, portWords_length, fixedWords, clipWords]
  dsimp only [inputClip, inputFixed, inputBase]
  omega

/-- Each actual port bit is present at its physical scan address. -/
theorem inputWords_port {h low r k w : ℕ} (head : Fin 1936 → ℕ)
    (v : Position h) (arcs : List (Arc h)) (covers : ∀ i, packetArc v i ∈ arcs)
    (start : PublicWiring.Row r k) (slice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w)))
    (bits : Arc h → Port h low r k w → Bool) (i : Fin 4) (s : Port h low r k w) :
    (Data.init (inputWords head v arcs covers start slice bits) : Data 1936).mem
      (inputBase + i.val * inputPortSize h low r k w + SlotDirection.ordinal s) =
      (bits (packetArc v i) s).toNat := by
  rw [inputWords_eq, ← portIndex_val s]
  let header := List.ofFn head
  let block := portWords v bits
  let tail := fixedWords (w := w) start ++ clipWords slice
  let j := portIndex s
  have read (p a : List ℕ) (b : Fin 4)
      (addr : inputBase + b.val * inputPortSize h low r k w = p.length + 1 := by
        simp only [header, block, List.length_append, List.length_ofFn, portWords_length, inputBase]
        omega) :
      (Data.init (p ++ block b ++ a) : Data 1936).mem
        (inputBase + b.val * inputPortSize h low r k w + j.val) =
        (bits (packetArc v b) s).toNat := by
    rw [addr]
    simpa only [block, portWords, j, Equiv.symm_apply_apply] using
      (read_segment p a (fun z => (bits (packetArc v b) (portIndex.symm z)).toNat) j)
  fin_cases i
  · simpa only [header, block, tail, j, List.append_assoc] using!
      read header (block 1 ++ block 2 ++ block 3 ++ tail) 0
  · simpa only [header, block, tail, j, List.append_assoc] using!
      read (header ++ block 0) (block 2 ++ block 3 ++ tail) 1
  · simpa only [header, block, tail, j, List.append_assoc] using!
      read (header ++ block 0 ++ block 1) (block 3 ++ tail) 2
  · simpa only [header, block, tail, j, List.append_assoc] using!
      read (header ++ block 0 ++ block 1 ++ block 2) tail 3

/-- The fixed area is the actual public start word. -/
theorem inputWords_fixed {h low r k w : ℕ} (head : Fin 1936 → ℕ)
    (v : Position h) (arcs : List (Arc h)) (covers : ∀ i, packetArc v i ∈ arcs)
    (start : PublicWiring.Row r k) (slice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w)))
    (bits : Arc h → Port h low r k w → Bool) (j : Fin ((r + 2) * k + (w + 1))) :
    (Data.init (inputWords head v arcs covers start slice bits) : Data 1936).mem
      (inputFixed h low r k w + j.val) = (BucketLiterals.fixedWord w start j).toNat := by
  let before := List.ofFn head ++ portWords v bits 0 ++ portWords v bits 1 ++ portWords v bits 2 ++
    portWords v bits 3
  have hBefore : before.length + 1 = inputFixed h low r k w := by
    simp only [before, List.length_append, List.length_ofFn, portWords_length]
    dsimp only [inputFixed, inputBase]
    omega
  rw [inputWords_eq, ← hBefore]
  exact read_segment before (clipWords slice)
    (fun j => (BucketLiterals.fixedWord w start j).toNat) j

/-- The clipped area has the issued advice values in physical high-bit-first order. -/
theorem inputWords_clipped {h low r k w : ℕ} (head : Fin 1936 → ℕ)
    (v : Position h) (arcs : List (Arc h)) (covers : ∀ i, packetArc v i ∈ arcs)
    (start : PublicWiring.Row r k) (slice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w)))
    (bits : Arc h → Port h low r k w → Bool) (i : Fin slice.length) (j : Fin w) :
    (Data.init (inputWords head v arcs covers start slice bits) : Data 1936).mem
      (inputClip h low r k w + i.val * w + j.val) =
        (BitString.highBits w (slice[i]).2.val j).toNat := by
  let before := List.ofFn head ++ portWords v bits 0 ++ portWords v bits 1 ++ portWords v bits 2 ++
    portWords v bits 3 ++ fixedWords (w := w) start
  have hBefore : before.length + 1 = inputClip h low r k w := by
    simp only [before, List.length_append, List.length_ofFn, portWords_length, fixedWords]
    dsimp only [inputClip, inputFixed, inputBase]
    omega
  have hIndex : (finProdFinEquiv (i, j)).val = i.val * w + j.val := by
    simp only [finProdFinEquiv_apply_val]
    ac_rfl
  rw [inputWords_eq, ← hBefore, Nat.add_assoc, ← hIndex]
  have read := read_segment before []
    (fun z : Fin (slice.length * w) =>
      let (a, b) := finProdFinEquiv.symm z
      (BitString.highBits w (slice[a]).2.val b).toNat) (finProdFinEquiv (i, j))
  simpa only [List.append_nil, clipWords, Equiv.symm_apply_apply] using read

end Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.NativeWeightedBucket
