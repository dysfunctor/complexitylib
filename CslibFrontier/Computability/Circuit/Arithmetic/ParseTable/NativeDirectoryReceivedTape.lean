/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeReceivedAssignment
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LocalRecipeShrinkWord
public import CslibFrontier.Foundations.Data.BitString.Binary

/-!
# A packed received tape with a public width directory

The packed received tape `NativeChildSiteTape.tape M` places the word of an arc after the words
of all arcs with a smaller arc number, so the offset of an arc is a prefix sum over the widths of
the whole summand network, which a local job cannot compute. The directory tape adds a guessed
`q`-bit width word for every arc. The offsets are the prefix sums of the guessed widths, a
public check `PubOK` bounds their total by the tape length and zeroes the tail, and every job
checks the guessed widths of the arcs leaving its position against the widths it decodes. Only
the true widths survive, and the clean directory tapes are in bijection with the terminal
assignments, through the M6 received assignment of the packed part.

The received list of a position has one block per oriented half-wire, departures then arrivals:
the directory word of the arc, then its slice of the packed tape.

## Main definitions

* `DirectoryTape.Rec`: a width word per arc and a packed tape.
* `DirectoryTape.width`, `DirectoryTape.start`, `DirectoryTape.total`: the guessed widths, the
  offsets and their total.
* `DirectoryTape.PubOK`: the public check. `DirectoryTape.Clean`: the guessed widths are the true
  widths, and the public check holds.
* `DirectoryTape.recvList`: the received list of a position. `DirectoryTape.cleanList`: the
  received list of a position at a clean tape, as a function of the arc words.
* `DirectoryTape.parseBlocks`: the native parse of a received list into its blocks.

## Main results

* `DirectoryTape.recvSlices_of_clean`, `DirectoryTape.recvList_of_clean`: at a clean tape, the
  slices are `levelRec` of the received assignment.
* `DirectoryTape.clean_bijective`: clean tapes are the terminal assignments.
* `DirectoryTape.clean_of_sources`: cleanliness is checked
  at the sources.
* `DirectoryTape.parseBlocks_recvList`, `DirectoryTape.lsbValue_parseBlocks_departure`: a job
  reads the guessed widths of its departures.
* `DirectoryTape.parseBlocks_cleanList`, `DirectoryTape.flatten_parseBlocks_cleanList`: on a clean
  list, a job reads the true widths and the received bits `levelRec`.
* `DirectoryTape.length_recvList_le`: the received list has at most `2d·(q + 2^q)` bits.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane

namespace DirectoryTape

open Finset SixPartyLayout Cslib.BitString

variable {n d r q Rc : ℕ}

/-! ### The tape, its widths and offsets -/

/-- **A directory received tape**: a `q`-bit width word for every arc, then a packed tape. -/
abbrev Rec (n d r q Rc : ℕ) : Type := (Arc n d r → BitString q) × BitString Rc

/-- The guessed width of an arc: the value of its directory word, least significant bit first. -/
def width (rec : Rec n d r q Rc) (e : Arc n d r) : ℕ :=
  lsbValue (List.ofFn (rec.1 e))

/-- The guessed widths in arc-number order. -/
def lengths (rec : Rec n d r q Rc) (i : Fin (n * d * 2 ^ r)) : ℕ :=
  width rec ((ShrinkVertexStep.arcNumber n d r).symm i)

/-- The guessed start of the slice of an arc: the guessed widths of the arcs before it. -/
def start (rec : Rec n d r q Rc) (e : Arc n d r) : ℕ :=
  Packing.offset (lengths rec) id (ShrinkVertexStep.arcNumber n d r e)

/-- The sum of the guessed widths. -/
def total (rec : Rec n d r q Rc) : ℕ :=
  ∑ e, width rec e

/-- **The public check**: the guessed widths fit in the packed tape, and the tail is zero. -/
def PubOK (rec : Rec n d r q Rc) : Prop :=
  total rec ≤ Rc ∧ ∀ i : Fin Rc, total rec ≤ i.val → rec.2 i = false

instance (rec : Rec n d r q Rc) : Decidable (PubOK rec) := by
  unfold PubOK
  infer_instance

/-- **A clean tape**: the guessed widths are the widths `w`, and the public check holds. -/
def Clean (w : Arc n d r → ℕ) (rec : Rec n d r q Rc) : Prop :=
  (∀ e, width rec e = w e) ∧ PubOK rec

/-- The slice of an arc read from the packed tape at its guessed offset and width. -/
def slice (rec : Rec n d r q Rc) (e : Arc n d r) : List Bool :=
  ((List.ofFn rec.2).drop (start rec e)).take (width rec e)

/-- The block of an arc: its directory word, then its slice. -/
def block (rec : Rec n d r q Rc) (e : Arc n d r) : List Bool :=
  List.ofFn (rec.1 e) ++ slice rec e

/-- **The received list of a position**: one block per oriented half-wire, departures then
arrivals. -/
def recvList (L : Level n d r) (x : NumberedPosition n r) (rec : Rec n d r q Rc) : List Bool :=
  (List.ofFn fun i : Fin (d + d) => block rec (L.halfArc x (finSumFinEquiv.symm i))).flatten

/-- The slices of the received list of a position, without the directory words. -/
def recvSlices (L : Level n d r) (x : NumberedPosition n r) (rec : Rec n d r q Rc) :
    List Bool :=
  (List.ofFn fun i : Fin (d + d) => slice rec (L.halfArc x (finSumFinEquiv.symm i))).flatten

/-- The `q`-bit word of a number, least significant bit first. -/
def dirWord (q k : ℕ) : BitString q :=
  fun i => k.testBit i

/-- **The received list at a clean tape**, as a function of the arc words: the directory word
of the width, then the word, for every oriented half-wire. -/
def cleanList (q : ℕ) (L : Level n d r) (w : Arc n d r → ℕ) (x : NumberedPosition n r)
    (words : (e : Arc n d r) → BitString (w e)) : List Bool :=
  (List.ofFn fun i : Fin (d + d) => List.ofFn (dirWord q (w (L.halfArc x (finSumFinEquiv.symm i))))
    ++ List.ofFn (words (L.halfArc x (finSumFinEquiv.symm i)))).flatten

/-! ### Widths and directory words -/

theorem width_eq_equivFin (rec : Rec n d r q Rc) (e : Arc n d r) :
    width rec e = equivFin q (rec.1 e) :=
  lsbValue_ofFn _

theorem width_lt (rec : Rec n d r q Rc) (e : Arc n d r) : width rec e < 2 ^ q := by
  rw [width_eq_equivFin]
  exact Fin.isLt _

/-- A directory word is the word of its width. -/
theorem dirWord_width (rec : Rec n d r q Rc) (e : Arc n d r) :
    dirWord q (width rec e) = rec.1 e := by
  funext i
  rw [dirWord, width_eq_equivFin, testBit_equivFin]

theorem dirWord_eq_symm {k : ℕ} (hk : k < 2 ^ q) :
    dirWord q k = (equivFin q).symm ⟨k, hk⟩ := by
  funext i
  rw [dirWord, equivFin_symm_apply]

/-- The value of the word of a number below `2 ^ q` is the number. -/
theorem lsbValue_dirWord {k : ℕ} (hk : k < 2 ^ q) : lsbValue (List.ofFn (dirWord q k)) = k := by
  rw [lsbValue_ofFn, dirWord_eq_symm hk, Equiv.apply_symm_apply]

theorem lengths_arcNumber (rec : Rec n d r q Rc) (e : Arc n d r) :
    lengths rec (ShrinkVertexStep.arcNumber n d r e) = width rec e := by
  rw [lengths, Equiv.symm_apply_apply]

theorem total_eq_sum_lengths (rec : Rec n d r q Rc) : total rec = ∑ i, lengths rec i :=
  (Equiv.sum_comp (ShrinkVertexStep.arcNumber n d r).symm (width rec)).symm

/-- The slice of an arc ends within the total of the guessed widths. -/
theorem start_add_width_le_total (rec : Rec n d r q Rc) (e : Arc n d r) :
    start rec e + width rec e ≤ total rec := by
  have h := Packing.offset_add_le_sum (lengths rec) id (ShrinkVertexStep.arcNumber n d r e)
  rwa [lengths_arcNumber, ← total_eq_sum_lengths] at h

theorem start_add_width_le (rec : Rec n d r q Rc) (pub : PubOK rec) (e : Arc n d r) :
    start rec e + width rec e ≤ Rc :=
  (start_add_width_le_total rec e).trans pub.1

/-- Under the public check, the slice of an arc has its guessed width. -/
theorem length_slice (rec : Rec n d r q Rc) (pub : PubOK rec) (e : Arc n d r) :
    (slice rec e).length = width rec e := by
  have := start_add_width_le rec pub e
  simp only [slice, List.length_take, List.length_drop, List.length_ofFn]
  omega

theorem length_slice_le (rec : Rec n d r q Rc) (e : Arc n d r) :
    (slice rec e).length ≤ width rec e := by
  simp only [slice, List.length_take]
  exact Nat.min_le_left _ _

/-! ### The slices at a clean tape -/

section Packed

open Cslib.Circuits.Arithmetic.ParseTable NativeHistoryLiteralWindow

variable {K : Type} {L : Level n d r} (M : L.Network K)

/-- At a clean tape, the guessed start of an arc is the start of its packed slice. -/
theorem slice_start_eq {rec : Rec n d r q Rc} (clean : Clean M.width rec) (e : Arc n d r) :
    ((ShrinkVertexStep.NativeChildSiteTape.tape M).slice e).start = start rec e := by
  rw [NativeMotifInput.FieldTape.slice_start, start]
  congr 1
  funext i
  exact (clean.1 _).symm

/-- **The slice of an arc at a clean tape is its received word.** -/
theorem slice_of_clean (fits : (ShrinkVertexStep.NativeChildSiteTape.tape M).extent ≤ Rc)
    {rec : Rec n d r q Rc} (clean : Clean M.width rec) (e : Arc n d r) :
    slice rec e = List.ofFn (receivedAssignment M fits rec.2 e) := by
  have hread := (ShrinkVertexStep.NativeChildSiteTape.tape M).read_slice
    (receivedAssignment M fits rec.2) e
  rw [pack_receivedAssignment] at hread
  have hlen := length_slice rec clean.2 e
  rw [clean.1 e] at hlen
  refine List.ext_getElem (by rw [hlen, List.length_ofFn]) fun i hi hi' => ?_
  rw [List.getElem_ofFn]
  refine Eq.trans ?_ (congrFun hread _)
  simp only [slice, List.getElem_take, List.getElem_drop, List.getElem_ofFn,
    NativeMotifInput.Slice.read]
  exact congrArg rec.2 (Fin.ext (by simp [slice_start_eq M clean e]))

/-- **The slices of a position at a clean tape** are the received bits `levelRec` of the
received assignment. -/
theorem recvSlices_of_clean (fits : (ShrinkVertexStep.NativeChildSiteTape.tape M).extent ≤ Rc)
    {rec : Rec n d r q Rc} (clean : Clean M.width rec) (x : NumberedPosition n r) :
    recvSlices L x rec = levelRec L x (receivedAssignment M fits rec.2) := by
  simp only [recvSlices, levelRec, slice_of_clean M fits clean]

/-- **The received list of a position at a clean tape** is the clean list of the received
assignment. -/
theorem recvList_of_clean (fits : (ShrinkVertexStep.NativeChildSiteTape.tape M).extent ≤ Rc)
    {rec : Rec n d r q Rc} (clean : Clean M.width rec) (x : NumberedPosition n r) :
    recvList L x rec = cleanList q L M.width x (receivedAssignment M fits rec.2) := by
  simp only [recvList, cleanList, block, slice_of_clean M fits clean, ← clean.1,
    dirWord_width]

/-- If the guessed widths are the true widths, they total the extent of the packed tape. -/
theorem total_of_widths {rec : Rec n d r q Rc} (widths : ∀ e, width rec e = M.width e) :
    total rec = (ShrinkVertexStep.NativeChildSiteTape.tape M).extent := by
  rw [total_eq_sum_lengths]
  exact Finset.sum_congr rfl fun i _ => widths _

/-- **Clean tapes are the terminal assignments.** If every width is below `2 ^ q` and the packed
tape fits, the received assignment of the packed part is a bijection from the clean tapes. -/
theorem clean_bijective (hq : ∀ e, M.width e < 2 ^ q)
    (fits : (ShrinkVertexStep.NativeChildSiteTape.tape M).extent ≤ Rc) :
    Function.Bijective fun rec : {rec : Rec n d r q Rc // Clean M.width rec} =>
      receivedAssignment M fits rec.val.2 := by
  have tail (rec : Rec n d r q Rc) (clean : Clean M.width rec) (i : Fin Rc)
      (hi : (ShrinkVertexStep.NativeChildSiteTape.tape M).extent ≤ i.val) : rec.2 i = false :=
    clean.2.2 i (by rwa [total_of_widths M clean.1])
  have onto := receivedAssignment_bijective M fits
  refine ⟨fun a b same => ?_, fun bits => ?_⟩
  · have h2 : a.val.2 = b.val.2 := congrArg Subtype.val
      (onto.1 (a₁ := ⟨a.val.2, tail a.val a.property⟩) (a₂ := ⟨b.val.2, tail b.val b.property⟩)
        same)
    have h1 : a.val.1 = b.val.1 := funext fun e => by
      rw [← dirWord_width a.val, ← dirWord_width b.val, a.property.1, b.property.1]
    exact Subtype.ext (Prod.ext h1 h2)
  · obtain ⟨⟨word, hword⟩, hbits⟩ := onto.2 bits
    let dir : Arc n d r → BitString q := fun e => dirWord q (M.width e)
    have hwidth (e : Arc n d r) : width (dir, word) e = M.width e :=
      lsbValue_dirWord (hq e)
    have htotal : total ((dir, word) : Rec n d r q Rc) =
        (ShrinkVertexStep.NativeChildSiteTape.tape M).extent :=
      total_of_widths (rec := (dir, word)) M hwidth
    exact ⟨⟨(dir, word), hwidth, htotal ▸ fits, fun i hi => hword i (htotal ▸ hi)⟩, hbits⟩

end Packed

/-! ### Cleanliness is checked at the sources -/

/-- **Cleanliness from the sources**: a tape passing the public check, whose guessed widths of
the departures of every position are the widths `w`, is clean. -/
theorem clean_of_sources {w : Arc n d r → ℕ} {rec : Rec n d r q Rc} (pub : PubOK rec)
    (sources : ∀ (x : NumberedPosition n r) (k : Fin d),
      width rec ((x.1, k), x.2) = w ((x.1, k), x.2)) :
    Clean w rec :=
  ⟨fun ⟨⟨x, k⟩, g⟩ => sources (x, g) k, pub⟩

/-! ### The native parse of a received list -/

/-- **The native parse of a received list** into `k` blocks: a `q`-bit directory word, then as
many bits as its value. -/
def parseBlocks (q : ℕ) : ℕ → List Bool → List (List Bool × List Bool)
  | 0, _ => []
  | k + 1, l => (l.take q, (l.drop q).take (lsbValue (l.take q))) ::
      parseBlocks q k ((l.drop q).drop (lsbValue (l.take q)))

/-- Parsing a concatenation of well-formed blocks recovers the blocks. -/
theorem parseBlocks_flatten (bs : List (List Bool × List Bool))
    (hbs : ∀ b ∈ bs, b.1.length = q ∧ b.2.length = lsbValue b.1) (tail : List Bool) :
    parseBlocks q bs.length ((bs.map fun b => b.1 ++ b.2).flatten ++ tail) = bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    obtain ⟨h1, h2⟩ := hbs b List.mem_cons_self
    have rest := ih fun c hc => hbs c (List.mem_cons_of_mem b hc)
    simp only [List.length_cons, List.map_cons, List.flatten_cons, List.append_assoc,
      parseBlocks]
    rw [List.take_left' h1, List.drop_left' h1, ← h2, List.take_left' rfl, List.drop_left' rfl,
      rest]

private theorem parseBlocks_ofFn {k : ℕ} (header : Fin k → BitString q)
    (payload : Fin k → List Bool)
    (size : ∀ i, (payload i).length = lsbValue (List.ofFn (header i))) :
    parseBlocks q k (List.ofFn fun i => List.ofFn (header i) ++ payload i).flatten =
      List.ofFn fun i => (List.ofFn (header i), payload i) := by
  have h := parseBlocks_flatten (q := q) (List.ofFn fun i => (List.ofFn (header i), payload i))
    (by
      intro b hb
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hb
      exact ⟨List.length_ofFn, size i⟩) []
  rw [List.length_ofFn, List.append_nil, List.map_ofFn] at h
  exact h

private theorem getD_departure {α : Type} (f : Fin (d + d) → α) (k : Fin d) (fallback : α) :
    (List.ofFn f).getD k.val fallback = f (Fin.castAdd d k) := by
  have hk : k.val < (List.ofFn f).length := by rw [List.length_ofFn]; omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some, List.getElem_ofFn]
  rfl

/-- **A job parses its received list into its blocks**, under the public check. -/
theorem parseBlocks_recvList (L : Level n d r) (x : NumberedPosition n r) (rec : Rec n d r q Rc)
    (pub : PubOK rec) :
    parseBlocks q (d + d) (recvList L x rec) =
      List.ofFn fun i : Fin (d + d) => (List.ofFn (rec.1 (L.halfArc x (finSumFinEquiv.symm i))),
        slice rec (L.halfArc x (finSumFinEquiv.symm i))) := by
  exact parseBlocks_ofFn (k := d + d)
    (fun i => rec.1 (L.halfArc x (finSumFinEquiv.symm i)))
    (fun i => slice rec (L.halfArc x (finSumFinEquiv.symm i)))
    (fun _ => length_slice rec pub _)

/-- **A job reads the guessed width of each departure** from the first `d` parsed blocks. -/
theorem lsbValue_parseBlocks_departure (L : Level n d r) (x : NumberedPosition n r)
    (rec : Rec n d r q Rc) (pub : PubOK rec) (k : Fin d) :
    lsbValue ((parseBlocks q (d + d) (recvList L x rec)).getD k.val ([], [])).1 =
      width rec ((x.1, k), x.2) := by
  rw [parseBlocks_recvList L x rec pub, getD_departure, finSumFinEquiv_symm_apply_castAdd]
  rfl

/-- **A job parses a clean list into its blocks**, when every width is below `2 ^ q`. -/
theorem parseBlocks_cleanList (L : Level n d r) {w : Arc n d r → ℕ} (hq : ∀ e, w e < 2 ^ q)
    (x : NumberedPosition n r) (words : (e : Arc n d r) → BitString (w e)) :
    parseBlocks q (d + d) (cleanList q L w x words) =
      List.ofFn fun i : Fin (d + d) =>
        (List.ofFn (dirWord q (w (L.halfArc x (finSumFinEquiv.symm i)))),
          List.ofFn (words (L.halfArc x (finSumFinEquiv.symm i)))) := by
  exact parseBlocks_ofFn (k := d + d)
    (fun i => dirWord q (w (L.halfArc x (finSumFinEquiv.symm i))))
    (fun i => List.ofFn (words (L.halfArc x (finSumFinEquiv.symm i))))
    (fun _ => List.length_ofFn.trans (lsbValue_dirWord (hq _)).symm)

/-- Each departure header parsed from a clean list gives the actual arc width. -/
theorem lsbValue_parseBlocks_cleanList (L : Level n d r) {w : Arc n d r → ℕ}
    (hq : ∀ e, w e < 2 ^ q) (x : NumberedPosition n r)
    (words : (e : Arc n d r) → BitString (w e)) (k : Fin d) :
    lsbValue ((parseBlocks q (d + d) (cleanList q L w x words)).getD k.val ([], [])).1 =
      w ((x.1, k), x.2) := by
  rw [parseBlocks_cleanList L hq x words, getD_departure, finSumFinEquiv_symm_apply_castAdd]
  exact lsbValue_dirWord (hq _)

/-- The words of the parsed blocks of a clean list are the received bits `levelRec`. -/
theorem flatten_parseBlocks_cleanList (L : Level n d r) {w : Arc n d r → ℕ}
    (hq : ∀ e, w e < 2 ^ q) (x : NumberedPosition n r)
    (words : (e : Arc n d r) → BitString (w e)) :
    ((parseBlocks q (d + d) (cleanList q L w x words)).map Prod.snd).flatten =
      levelRec L x words := by
  rw [parseBlocks_cleanList L hq, List.map_ofFn]
  rfl

/-! ### The size of a received list -/

theorem length_block_le (rec : Rec n d r q Rc) (e : Arc n d r) :
    (block rec e).length ≤ q + 2 ^ q := by
  have := length_slice_le rec e
  have := width_lt rec e
  simp only [block, List.length_append, List.length_ofFn]
  omega

/-- **The size of a received list**: at most `q + 2 ^ q` bits per oriented half-wire. -/
theorem length_recvList_le (L : Level n d r) (x : NumberedPosition n r) (rec : Rec n d r q Rc) :
    (recvList L x rec).length ≤ (d + d) * (q + 2 ^ q) := by
  rw [recvList, List.length_flatten, List.map_ofFn, List.sum_ofFn]
  calc
    _ ≤ ∑ _ : Fin (d + d), (q + 2 ^ q) :=
      Finset.sum_le_sum fun i _ => length_block_le rec _
    _ = _ := by simp

end DirectoryTape

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane
