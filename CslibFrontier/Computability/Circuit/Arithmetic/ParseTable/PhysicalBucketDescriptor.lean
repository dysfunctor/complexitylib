/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.CompressorMotifFrame
public import CslibFrontier.Computability.WordRAM.Trace.ButterflyNativeWeightedBucket

/-!
# Physical tape references of the private bucket descriptor

The supplied ordered job arc records give one word per named arc. Cursor and
lane specify the four incident record keys. The fixed and clipped literal
sections follow one another on the local exterior tape. The common raw-cut
assembler places all six fields in the native bucket packet.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 14][OpenAI2026HamiltonianPermanent]
-/

public section

open Cslib.BitString.TapeField

namespace Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.NativeWeightedBucket

open Layers Clock Turing.MultiTapeTM
open Cslib.Circuits.Frontier.SixPartyLayout.NativeMotifInput

/-- The common bit count of each complete physical port word. -/
abbrev portSize (h low width : ℕ) := (SlotDirection.cells h low + h) * width

/-- Enumerate all slots by their physical bit addresses. -/
noncomputable def portIndex {h low width : ℕ} :
    Neighbors.Slot h low width ((h + low) * (h + low)) ≃ Fin (portSize h low width) :=
  Equiv.ofBijective (Classical.choose (SlotDirection.ordinal_bijective h low width))
    (Classical.choose_spec (SlotDirection.ordinal_bijective h low width)).2

/-- The enumeration has the address used by the physical relay scan. -/
theorem portIndex_val {h low width : ℕ}
    (s : Neighbors.Slot h low width ((h + low) * (h + low))) :
    (portIndex s).val = SlotDirection.ordinal s :=
  (Classical.choose_spec (SlotDirection.ordinal_bijective h low width)).1 s

/-- The physical outgoing pair and incoming pair use the network's actual arc keys. -/
@[expose] def packetArc {h : ℕ} (v : Position h) : Fin 4 → Arc h :=
  ![(v, false), (v, true), incoming v false, incoming v true]

/-- Store each available arc word once, with its bits in physical slot order. -/
noncomputable def arcTape {h low width : ℕ} (arcs : List (Arc h))
    (bits : Arc h → Neighbors.Slot h low width ((h + low) * (h + low)) → Bool) :
    BitString (arcs.length * portSize h low width) :=
  BitString.blocksEquiv.symm (fun i j => bits arcs[i] (portIndex.symm j))

private def arcRef {h exterior d : ℕ} (arcs : List (Arc h)) (a : Arc h) (ha : a ∈ arcs) :
    FieldRef exterior (arcs.length * d) d :=
  .hidden ⟨arcs.idxOf a * d, by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ (List.idxOf_lt_length_of_mem ha)⟩

private theorem read_arcRef {h low width exterior : ℕ} (arcs : List (Arc h)) (a : Arc h)
    (ha : a ∈ arcs) (pub : BitString exterior)
    (bits : Arc h → Neighbors.Slot h low width ((h + low) * (h + low)) → Bool)
    (s : Neighbors.Slot h low width ((h + low) * (h + low))) :
    FieldRef.read pub (arcTape arcs bits) (arcRef arcs a ha) (portIndex s) = bits a s := by
  let i : Fin arcs.length := ⟨arcs.idxOf a, List.idxOf_lt_length_of_mem ha⟩
  simp only [arcRef, FieldRef.read]
  rw [BitString.sliceBits_apply_of_lt _ _ ((Nat.add_lt_add_left (portIndex s).isLt _).trans_le
    ((Nat.succ_mul i.val _).symm ▸ Nat.mul_le_mul_right _ i.isLt))]
  rw [show (⟨arcs.idxOf a * portSize h low width + (portIndex s).val, _⟩ :
      Fin (arcs.length * portSize h low width)) = finProdFinEquiv (i, portIndex s) from
    Fin.ext (by simp [finProdFinEquiv, i, Nat.mul_comm, Nat.add_comm])]
  rw [arcTape, BitString.blocksEquiv_symm_apply, Equiv.symm_apply_apply, portIndex.symm_apply_apply]
  exact congrArg (bits · s) (List.getElem_idxOf i.isLt)

/-- These six fields are the packet's four ports, fixed row and clipped advice bits. -/
structure PacketRefs (ports fixedSize clipSize exterior hidden : ℕ) where
  /-- Outgoing false/true, followed by incoming false/true. -/
  port : Fin 4 → FieldRef exterior hidden ports
  /-- The public initial row and its zero slot. -/
  fixed : FieldRef exterior hidden fixedSize
  /-- Literal values of exactly the words issued to this bucket. -/
  clipped : FieldRef exterior hidden clipSize

/-- The local public tape is the fixed prefix followed by the emitted clipped values. -/
noncomputable def publicTape {r k w : ℕ} (start : RowAdjacency.Row r k)
    (slice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w))) :
    BitString (((r + 2) * k + (w + 1)) + slice.length * w) :=
  Fin.append (BucketLiterals.fixedWord w start)
    (BitString.blocksEquiv.symm (fun i => BitString.highBits w (slice[i]).2.val))

/-- Compute each field reference from the recorded arc order and the two public extents.
The premise only requires the actual incident arc keys to occur in the job's tape. -/
def packetRefs {h ports fixedSize clipSize : ℕ} (v : Position h) (arcs : List (Arc h))
    (covers : ∀ i, packetArc v i ∈ arcs) :
    PacketRefs ports fixedSize clipSize (fixedSize + clipSize) (arcs.length * ports) where
  port i := arcRef arcs (packetArc v i) (covers i)
  fixed := .exterior ⟨0, by omega⟩
  clipped := .exterior ⟨fixedSize, le_rfl⟩

/-- The four references select literal bits of the named graph arcs. -/
theorem packetRef_port {h low width fixedSize clipSize : ℕ} (v : Position h)
    (arcs : List (Arc h)) (covers : ∀ i, packetArc v i ∈ arcs)
    (pub : BitString (fixedSize + clipSize))
    (bits : Arc h → Neighbors.Slot h low width ((h + low) * (h + low)) → Bool)
    (i : Fin 4) (s : Neighbors.Slot h low width ((h + low) * (h + low))) :
    FieldRef.read pub (arcTape arcs bits) ((packetRefs v arcs covers).port i) (portIndex s) =
      bits (packetArc v i) s :=
  read_arcRef arcs (packetArc v i) (covers i) pub bits s

/-- The fixed reference reads precisely the public start word. -/
theorem packetRef_fixed {h ports r k w : ℕ} (v : Position h) (arcs : List (Arc h))
    (covers : ∀ i, packetArc v i ∈ arcs) (start : RowAdjacency.Row r k)
    (slice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w))) (guess : BitString (arcs.length * ports)) :
    FieldRef.read (publicTape start slice) guess (packetRefs v arcs covers).fixed =
      BucketLiterals.fixedWord w start := by
  funext j
  simp only [packetRefs, FieldRef.read]
  rw [BitString.sliceBits_apply_of_lt _ _ (by omega)]
  rw [show (⟨0 + j.val, _⟩ : Fin (((r + 2) * k + (w + 1)) + slice.length * w)) =
    Fin.castAdd (slice.length * w) j from Fin.ext (Nat.zero_add _)]
  exact Fin.append_left ..

/-- The clipped reference reads the high-bit-first value words actually issued for this lane. -/
theorem packetRef_clipped {h ports r k w : ℕ} (v : Position h) (arcs : List (Arc h))
    (covers : ∀ i, packetArc v i ∈ arcs) (start : RowAdjacency.Row r k)
    (slice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w))) (guess : BitString (arcs.length * ports))
    (i : Fin slice.length) (j : Fin w) :
    FieldRef.read (publicTape start slice) guess (packetRefs v arcs covers).clipped
      (finProdFinEquiv (i, j)) = BitString.highBits w (slice[i]).2.val j := by
  simp only [packetRefs, FieldRef.read]
  rw [BitString.sliceBits_apply_of_lt _ _ (Nat.add_lt_add_left (finProdFinEquiv (i, j)).isLt _)]
  change publicTape start slice (Fin.natAdd ((r + 2) * k + (w + 1)) (finProdFinEquiv (i, j))) = _
  rw [publicTape, Fin.append_right, BitString.blocksEquiv_symm_apply, Equiv.symm_apply_apply]

private def cut {ports f c ext hid : ℕ} (D : PacketRefs ports f c ext hid) (i : Fin 9) :
    RawCut :=
  if h : i.val < 4 then (D.port ⟨i.val, h⟩).rawCut 0
  else if i.val = 4 then D.fixed.rawCut 0
  else if i.val = 5 then D.clipped.rawCut 0
  else ⟨false, 0, 0, 0⟩

/-- Assemble the bucket with the same compact binary cut format used by private motif jobs. -/
def rawFrame {ports f c ext hid : ℕ} (head : List ℕ) (D : PacketRefs ports f c ext hid)
    (pub : BitString ext) : RawFrame :=
  ⟨head, cut D, 0, [], List.ofFn pub⟩

/-- Literal expansion of the six cut references, after the initial register prefix. -/
def packetWords {ports f c ext hid : ℕ} (D : PacketRefs ports f c ext hid)
    (pub : BitString ext) (guess : BitString hid) : List ℕ :=
  let words := fun i => List.ofFn (fun j => (FieldRef.read pub guess (D.port i) j).toNat)
  words 0 ++ words 1 ++ words 2 ++ words 3 ++
    List.ofFn (fun j => (FieldRef.read pub guess D.fixed j).toNat) ++
    List.ofFn (fun j => (FieldRef.read pub guess D.clipped j).toNat)

private theorem cut_words {ports f c ext hid : ℕ} (head suffix : List ℕ)
    (D : PacketRefs ports f c ext hid) (pub : BitString ext) (guess : BitString hid) :
    frameFields ({ rawFrame head D pub with claim := suffix }, List.ofFn guess) (List.finRange 9) =
      packetWords D pub guess := by
  simp only [frameFields, List.finRange_succ, List.finRange_zero, List.map_cons, List.map_nil,
    List.flatMap_cons, List.flatMap_nil, RawFrame.cutInput, rawFrame, cut, readCutInput,
    Fin.val_zero, Fin.val_succ, Nat.reduceAdd, Nat.reduceLT, ↓reduceDIte, Nat.reduceEqDiff,
    ↓reduceIte, readCut_rawCut, List.replicate_zero, List.append_nil, List.map_ofFn,
    List.append_assoc, packetWords, Function.comp_def]
  simp only [readCut, List.take_zero, List.replicate_zero, List.append_nil, List.map_nil]
  rfl

/-- Adding literal metadata after the six fields retains their exact packed word order. -/
theorem rawFrame_words_suffix {ports f c ext hid : ℕ} (head suffix : List ℕ)
    (D : PacketRefs ports f c ext hid) (pub : BitString ext) (guess : BitString hid) :
    frameWords ({ rawFrame head D pub with claim := suffix }, List.ofFn guess) =
      head ++ packetWords D pub guess ++ suffix := by
  rw [frameWords, cut_words head suffix]
  simp only [rawFrame, List.replicate_zero, List.append_nil]

/-- The shared raw-cut assembler writes the exact physical packet after the header words. -/
theorem rawFrame_words {ports f c ext hid : ℕ} (head : List ℕ) (D : PacketRefs ports f c ext hid)
    (pub : BitString ext) (guess : BitString hid) :
    frameWords (rawFrame head D pub, List.ofFn guess) = head ++ packetWords D pub guess := by
  simpa only [rawFrame, List.append_nil] using rawFrame_words_suffix head [] D pub guess

private theorem fieldRef_endpoint {ext hid size : ℕ} (ref : FieldRef ext hid size) :
    (ref.rawCut 0).start + (ref.rawCut 0).length + (ref.rawCut 0).padding ≤ ext + hid := by
  cases ref with
  | exterior s | hidden s =>
    have := s.endpoint
    change s.start + size + 0 ≤ ext + hid
    omega

private theorem cut_endpoint {ports f c ext hid : ℕ} (D : PacketRefs ports f c ext hid)
    (i : Fin 9) : (cut D i).start + (cut D i).length + (cut D i).padding ≤ ext + hid := by
  unfold cut
  split_ifs
  · exact fieldRef_endpoint (D.port _)
  · exact fieldRef_endpoint D.fixed
  · exact fieldRef_endpoint D.clipped
  · exact Nat.zero_le _

private theorem cut_fits {ports f c ext hid cap : ℕ} (D : PacketRefs ports f c ext hid)
    (h : ext + hid ≤ cap) (i : Fin 9) :
    Fits cap (cut D i).start ∧ Fits cap (cut D i).length ∧ Fits cap (cut D i).padding := by
  have hCap : Fits cap cap := Nat.lt_two_pow_self
  have hi := (cut_endpoint D i).trans h
  exact ⟨hCap.of_le (by omega), hCap.of_le (by omega), hCap.of_le (by omega)⟩

/-- Bound the actual two-tape frame by its literal tape lengths and header and
claim word counts. A cut cursor needs at most the combined tape length in bits. -/
theorem rawFrame_encoding_length_le {ports f c ext hid m : ℕ} (head suffix : List ℕ)
    (D : PacketRefs ports f c ext hid) (pub : BitString ext) (guess : BitString hid)
    (hHead : InputFits m head) (hSuffix : InputFits m suffix) :
    let cap := m + ext + hid
    (framedInput ({ rawFrame head D pub with claim := suffix }, List.ofFn guess)).length ≤
      2 * ext + hid + 2 * ((head.length + suffix.length) * (4 * cap + 2)) +
        364 * cap + 405 := by
  intro cap
  let F := { rawFrame head D pub with claim := suffix }
  have hm : m ≤ cap := by dsimp only [cap]; omega
  have hDesc := RawFrame.encoding_length F (fun n hn => (hHead.2 n hn).mono hm)
    (fun n hn => (hSuffix.2 n hn).mono hm) (Nat.two_pow_pos _) (cut_fits D (by omega))
  simp only [framedInput, F, rawFrame, length_encProd, encBits_apply, List.length_ofFn] at hDesc ⊢
  omega

/-- The actual packet cut expansion has linear cost in its encoded descriptor and guess.
Every cut endpoint is already bounded by the length of its input tape. -/
theorem rawFrame_cost_le {ports f c ext hid : ℕ} (head suffix : List ℕ)
    (D : PacketRefs ports f c ext hid) (pub : BitString ext) (guess : BitString hid) :
    let F := { rawFrame head D pub with claim := suffix }
    frameCost (F, List.ofFn guess) ≤ 120 * ((framedInput (F, List.ofFn guess)).length + 1) := by
  intro F
  have hCost := frameCost_le F (List.ofFn guess) (cut_fits D le_rfl) (cut_endpoint D)
  have hExterior := RawFrame.encoding_exterior_length_le F
  simp only [framedInput, F, rawFrame, length_encProd, encBits_apply, List.length_ofFn,
    Nat.add_zero] at hCost hExterior ⊢
  omega

end Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.NativeWeightedBucket
