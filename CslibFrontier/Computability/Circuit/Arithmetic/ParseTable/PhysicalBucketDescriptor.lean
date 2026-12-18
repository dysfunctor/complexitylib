/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.CompressorMotifFrame
public import CslibFrontier.Computability.WordRAM.Trace.ButterflyNativeWeightedBucket
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.CompressorMotifFrame
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.CompressorMotifSlice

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
  have hArc : arcs[i] = a := List.getElem_idxOf i.isLt
  have block := congrFun (BitString.blocksEquiv.apply_symm_apply
    (fun i j => bits arcs[i] (portIndex.symm j))) i
  have hRead := congrFun block (portIndex s)
  rw [portIndex.symm_apply_apply, hArc] at hRead
  simp only [arcRef, FieldRef.read]
  rw [BitString.sliceBits_apply_of_lt _ _ ((Nat.add_lt_add_left (portIndex s).isLt _).trans_le
    (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ i.isLt))]
  rw [show (⟨arcs.idxOf a * portSize h low width + (portIndex s).val, _⟩ :
      Fin (arcs.length * portSize h low width)) = finProdFinEquiv (i, portIndex s) from
    Fin.ext (by simp only [finProdFinEquiv_apply_val, i]; ac_rfl)]
  exact hRead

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

private theorem cut_words {ports f c ext hid : ℕ} (head : List ℕ) (D : PacketRefs ports f c ext hid)
    (pub : BitString ext) (guess : BitString hid) :
    let a := (rawFrame head D pub, List.ofFn guess)
    frameFields a (List.finRange 9) = packetWords D pub guess := by
  intro a
  have raw (i : Fin 9) : RawFrame.cutInput a i = (cut D i, (List.ofFn pub, List.ofFn guess)) := rfl
  have h0 : cut D 0 = (D.port 0).rawCut 0 := rfl
  have h1 : cut D 1 = (D.port 1).rawCut 0 := rfl
  have h2 : cut D 2 = (D.port 2).rawCut 0 := rfl
  have h3 : cut D 3 = (D.port 3).rawCut 0 := rfl
  have h4 : cut D 4 = D.fixed.rawCut 0 := rfl
  have h5 : cut D 5 = D.clipped.rawCut 0 := rfl
  have h6 : (readCut (cut D 6) (List.ofFn pub) (List.ofFn guess)).map Bool.toNat = [] := rfl
  have h7 : (readCut (cut D 7) (List.ofFn pub) (List.ofFn guess)).map Bool.toNat = [] := rfl
  have h8 : (readCut (cut D 8) (List.ofFn pub) (List.ofFn guess)).map Bool.toNat = [] := rfl
  change (readCutInput (RawFrame.cutInput a 0)).map Bool.toNat ++
    ((readCutInput (RawFrame.cutInput a 1)).map Bool.toNat ++
    ((readCutInput (RawFrame.cutInput a 2)).map Bool.toNat ++
    ((readCutInput (RawFrame.cutInput a 3)).map Bool.toNat ++
    ((readCutInput (RawFrame.cutInput a 4)).map Bool.toNat ++
    ((readCutInput (RawFrame.cutInput a 5)).map Bool.toNat ++
    ((readCutInput (RawFrame.cutInput a 6)).map Bool.toNat ++
    ((readCutInput (RawFrame.cutInput a 7)).map Bool.toNat ++
    ((readCutInput (RawFrame.cutInput a 8)).map Bool.toNat ++ [])))))))) = _
  simp only [raw, readCutInput, h0, h1, h2, h3, h4, h5, h6, h7, h8, readCut_rawCut,
    List.replicate_zero, List.append_nil, List.map_ofFn, List.append_assoc,
    packetWords, Function.comp_def]

/-- The shared raw-cut assembler writes the exact physical packet after the header words. -/
theorem rawFrame_words {ports f c ext hid : ℕ} (head : List ℕ) (D : PacketRefs ports f c ext hid)
    (pub : BitString ext) (guess : BitString hid) :
    frameWords (rawFrame head D pub, List.ofFn guess) = head ++ packetWords D pub guess := by
  rw [frameWords, cut_words]
  simp only [rawFrame, List.replicate_zero, List.append_nil]

/-- Adding literal metadata after the six fields retains their exact packed word order. -/
theorem rawFrame_words_suffix {ports f c ext hid : ℕ} (head suffix : List ℕ)
    (D : PacketRefs ports f c ext hid) (pub : BitString ext) (guess : BitString hid) :
    frameWords ({ rawFrame head D pub with claim := suffix }, List.ofFn guess) =
      head ++ packetWords D pub guess ++ suffix := by
  have fields : frameFields ({ rawFrame head D pub with claim := suffix }, List.ofFn guess)
      (List.finRange 9) = frameFields (rawFrame head D pub, List.ofFn guess) (List.finRange 9) := by
    rfl
  rw [frameWords, fields, cut_words]
  simp only [rawFrame, List.replicate_zero, List.append_nil]

private theorem fieldRef_endpoint {ext hid size : ℕ} (ref : FieldRef ext hid size) :
    (ref.rawCut 0).start + (ref.rawCut 0).length + (ref.rawCut 0).padding ≤ ext + hid := by
  cases ref with
  | exterior s =>
    have hs := s.endpoint
    change s.start + size + 0 ≤ ext + hid
    omega
  | hidden s =>
    have hs := s.endpoint
    change s.start + size + 0 ≤ ext + hid
    omega

private theorem cut_endpoint {ports f c ext hid : ℕ} (D : PacketRefs ports f c ext hid)
    (i : Fin 9) : (cut D i).start + (cut D i).length + (cut D i).padding ≤ ext + hid := by
  simp only [cut]
  split
  · exact fieldRef_endpoint (D.port _)
  · split
    · exact fieldRef_endpoint D.fixed
    · split
      · exact fieldRef_endpoint D.clipped
      · exact Nat.zero_le _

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
  have hHead' : InputFits cap F.head :=
    ⟨hHead.1.mono hm, fun n hn => (hHead.2 n hn).mono hm⟩
  have hSuffix' : InputFits cap F.claim :=
    ⟨hSuffix.1.mono hm, fun n hn => (hSuffix.2 n hn).mono hm⟩
  have hCap : Fits cap cap := Nat.lt_two_pow_self
  have hFields (i : Fin 9) :
      Fits cap (F.cuts i).start ∧ Fits cap (F.cuts i).length ∧ Fits cap (F.cuts i).padding := by
    have hi : (F.cuts i).start + (F.cuts i).length + (F.cuts i).padding ≤ ext + hid :=
      cut_endpoint D i
    have hTape : ext + hid ≤ cap := by dsimp only [cap]; omega
    have h := hi.trans hTape
    exact ⟨hCap.of_le (by omega), hCap.of_le (by omega), hCap.of_le (by omega)⟩
  have hDesc := RawFrame.encoding_length F hHead' hSuffix'
    (show Fits cap F.scratch from Nat.two_pow_pos _) hFields
  change (RawFrame.encoding F).length ≤
    (List.ofFn pub).length + (head.length + suffix.length) * (4 * cap + 2) +
      (182 * cap + 202) at hDesc
  change (encProd RawFrame.encoding encBits (F, List.ofFn guess)).length ≤ _
  simp only [length_encProd, encBits_apply, List.length_ofFn] at *
  omega

/-- The actual packet cut expansion has linear cost in its encoded descriptor and guess.
Every cut endpoint is already bounded by the length of its input tape. -/
theorem rawFrame_cost_le {ports f c ext hid : ℕ} (head suffix : List ℕ)
    (D : PacketRefs ports f c ext hid) (pub : BitString ext) (guess : BitString hid) :
    let F := { rawFrame head D pub with claim := suffix }
    frameCost (F, List.ofFn guess) ≤ 120 * ((framedInput (F, List.ofFn guess)).length + 1) := by
  intro F
  let cap := ext + hid
  have hEndpoint (i : Fin 9) :
      (F.cuts i).start + (F.cuts i).length + (F.cuts i).padding ≤ cap := cut_endpoint D i
  have hCap : Fits cap cap := Nat.lt_two_pow_self
  have hFields (i : Fin 9) :
      Fits cap (F.cuts i).start ∧ Fits cap (F.cuts i).length ∧ Fits cap (F.cuts i).padding := by
    have hi := hEndpoint i
    exact ⟨hCap.of_le (by omega), hCap.of_le (by omega), hCap.of_le (by omega)⟩
  have hCost := frameCost_le F (List.ofFn guess) hFields hEndpoint
  have hExterior : ext ≤ (RawFrame.encoding F).length := by
    change ext ≤ (frameRepEncoding F.rep).length
    simp only [RawFrame.rep, length_encProd, encBits_apply, F, rawFrame, List.length_ofFn]
    omega
  have hLen : cap ≤ (framedInput (F, List.ofFn guess)).length := by
    change cap ≤ (encProd RawFrame.encoding encBits (F, List.ofFn guess)).length
    simp only [length_encProd, encBits_apply, List.length_ofFn, cap]
    omega
  have hCost' : frameCost (F, List.ofFn guess) ≤
      (framedInput (F, List.ofFn guess)).length + 9 * (10 * cap + 12 + 2 * ext + hid + cap) := by
    simpa only [F, rawFrame, List.length_ofFn, Nat.add_zero] using hCost
  dsimp only [cap] at hLen hCost'
  omega

end Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.NativeWeightedBucket
