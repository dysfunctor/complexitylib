/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.JobChunks
import CslibFrontier.Foundations.Data.BitString.List.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCountedIteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OLoops
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Lists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.BitString.Cut
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Streaming
import CslibFrontier.Tactic.Degree
import all CslibFrontier.Algorithms.Lean.Huffman.Kraft
import all CslibFrontier.Computability.WordRAM.Trace.JobChunks

/-!
# Native parsing of private job chunks

The parser maintains a cursor over the raw chunk and a framed list of completed jobs.
Each length header is decoded with an accumulator saturated at one above the payload
limit. Each parsed record takes at least as many encoded bits out of the cursor as it
adds to the framed jobs, so the encoded cursor does not grow during the parse.

## Main definitions

* `ChunkInput`: raw bits with the record parameters.
* `processorChunkInput`: the parameters for the private input limit and public chunk size.

## Main results

* `readChunk_degree`: a native deterministic parser for the exact `readChunk`
  function, in quartic time and with linear encoded output.
* `exists_readChunk_machine`: a fixed parser for reservation chunks with physical
  time and workspace at most `C * n ^ 4`.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, Section 14,
  wiring the smaller clock][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Jobs

open Algorithms.Lean.Huffman Turing Turing.MultiTapeTM

private structure ChunkCursor where
  rest : List Bool
  jobs : List (List Bool)

private def boundedHeader (cap : ℕ) (word : List Bool) : ℕ :=
  BitString.boundedBinaryValue (cap + 1) word

private theorem boundedHeader_eq (cap : ℕ) (word : List Bool) :
    boundedHeader cap word = min (cap + 1) (natOfBits word) := by
  unfold boundedHeader
  rw [BitString.boundedBinaryValue_eq]
  congr 1

private def cursorNext (w cap : ℕ) (c : ChunkCursor) : Option ChunkCursor :=
  if c.rest.headD false then
    let rest := c.rest.tail
    let len := boundedHeader cap (rest.take w)
    let data := rest.drop w
    if w ≤ rest.length ∧ len ≤ cap ∧ len ≤ data.length then
      some ⟨data.drop len, c.jobs ++ [data.take len]⟩
    else none
  else some c

private def parserStep (w cap : ℕ) (o : Option ChunkCursor) : Option ChunkCursor :=
  o.bind (cursorNext w cap)

private def parserFinish (o : Option ChunkCursor) : Option (List (List Bool)) :=
  o.bind fun c => if c.rest.all (!·) then some c.jobs else none

private theorem cursorNext_true (w cap : ℕ) (rest : List Bool) (jobs : List (List Bool)) :
    cursorNext w cap ⟨true :: rest, jobs⟩ =
      let len := natOfBits (rest.take w)
      let data := rest.drop w
      if w ≤ rest.length ∧ len ≤ cap ∧ len ≤ data.length then
        some ⟨data.drop len, jobs ++ [data.take len]⟩
      else none := by
  simp only [cursorNext, List.headD_cons, List.tail_cons, ite_true, boundedHeader_eq]
  by_cases hcap : natOfBits (rest.take w) ≤ cap
  · have hc : natOfBits (rest.take w) ≤ cap + 1 := hcap.trans (Nat.le_succ _)
    simp [Nat.min_eq_right hc, hcap]
  · have hc : cap + 1 ≤ natOfBits (rest.take w) := by omega
    simp [Nat.min_eq_left hc, hcap]

private theorem parserFinish_iterate (w cap fuel : ℕ) (rest : List Bool)
    (jobs : List (List Bool)) :
    parserFinish ((parserStep w cap)^[fuel] (some ⟨rest, jobs⟩)) =
      (readChunk w cap fuel rest).map (jobs ++ ·) := by
  induction fuel generalizing rest jobs with
  | zero =>
    rcases rest with _ | ⟨_ | _, rest⟩
    · simp [parserFinish, readChunk]
    · simp only [Function.iterate_zero_apply, parserFinish, Option.bind_some, List.all_cons,
        Bool.not_false, Bool.true_and, readChunk]
      split_ifs <;> simp
    · simp [parserFinish, readChunk]
  | succ fuel ih =>
    rw [Function.iterate_succ_apply]
    rcases rest with _ | ⟨_ | _, rest⟩
    · rw [show parserStep w cap (some ⟨[], jobs⟩) = some ⟨[], jobs⟩ from rfl, ih]
      simp [readChunk]
    · have hstep : parserStep w cap (some ⟨false :: rest, jobs⟩) =
          some ⟨false :: rest, jobs⟩ := rfl
      rw [hstep, ih]
      simp [readChunk]
    · simp only [parserStep, Option.bind_some, cursorNext_true, readChunk]
      split
      · rw [ih]
        cases readChunk w cap fuel ((rest.drop w).drop (natOfBits (rest.take w))) <;>
          simp [List.append_assoc]
      · have hn (i : ℕ) : (parserStep w cap)^[i] none = none := by
          induction i with
          | zero => rfl
          | succ i hi => rw [Function.iterate_succ_apply', hi]; rfl
        rw [hn]
        rfl

private abbrev SatArgs := (ℕ × ℕ) × Bool

private abbrev eSatArgs : SatArgs ↪ List Bool :=
  encProd (encProd encUnary encUnary) encBool

private theorem satStep_degree :
    ComputableInDegree (fun p : SatArgs => min p.1.1 (2 * p.1.2 + p.2.toNat))
      eSatArgs encUnary 2 1 := by
  have hp := ComputableInDegree.fst (encProd encUnary encUnary) encBool
  have hc := (ComputableInDegree.fst encUnary encUnary).comp hp
  have hn := (ComputableInDegree.snd encUnary encUnary).comp hp
  have hb := (ComputableInDegree.of_finite (encIn := encBool) (encMid := encUnary) Bool.toNat).comp
    (ComputableInDegree.snd (encProd encUnary encUnary) encBool)
  have h1 := ComputableInDegree.unary_sub.comp (hc.prod hn)
  have h2 := ComputableInDegree.unary_sub.comp (h1.prod hn)
  have h3 := ComputableInDegree.unary_sub.comp (h2.prod hb)
  refine ((ComputableInDegree.unary_sub.comp (hc.prod h3)).mono
    (by decide) (by decide)).of_enc_eq fun p => ?_
  apply congrArg encUnary
  simp only [Function.comp_apply]
  omega

private abbrev HeaderArgs := ℕ × List Bool
private abbrev eHeaderArgs : HeaderArgs ↪ List Bool := encProd encUnary encBits

private theorem boundedBinaryValue_degree :
    ComputableInDegree (fun p : HeaderArgs => BitString.boundedBinaryValue p.1 p.2)
      eHeaderArgs encUnary 3 1 := by
  let size (p : HeaderArgs) := (eHeaderArgs p).length
  let R (p : HeaderArgs) := (8 * (size p + 1)) ^ 2
  have hcap (p : HeaderArgs) (i : ℕ) :
      ((p.2.take i).foldl (fun a b => min p.1 (2 * a + b.toNat)) 0) ≤ p.1 :=
    BitString.boundedBinaryValue_le p.1 (p.2.take i)
  have hround (p : HeaderArgs) (i : ℕ) (hi : i < p.2.length) :
      ((eSatArgs ((p.1, (p.2.take i).foldl (fun a b => min p.1 (2 * a + b.toNat)) 0),
        p.2[i])).length + 1) ^ 2 ≤ R p := by
    have hh := hcap p i
    apply Nat.pow_le_pow_left _ 2
    simp only [size, eHeaderArgs, eSatArgs, length_encProd, encBool_apply, encBits_apply,
      encUnary_apply, List.length_replicate, List.length_singleton]
    omega
  have hf := ComputableInO.foldlWith (par := Prod.fst) (list := Prod.snd) (init := fun _ => 0)
    (step := fun c a b => min c (2 * a + b.toNat))
    (ComputableInO.fst encUnary encBits) (ComputableInO.snd encUnary encBits)
    (ComputableInO.const (encMid := encUnary) 0) satStep_degree.inO
    (R := R) (Q := R) (B := Prod.fst) hround hround
    (fun p i _ => by simpa only [encUnary_apply, List.length_replicate] using hcap p i)
  have hR : DegreeBounded size R 2 := ⟨8 ^ 2, fun p => by simp [R, Nat.mul_pow]⟩
  have hX : DegreeBounded size Prod.fst 1 :=
    DegreeBounded.self.mono fun p => by simp [size, eHeaderArgs]; omega
  have hW : DegreeBounded size (fun p => p.2.length) 1 :=
    DegreeBounded.self.mono fun p => by simp [size, eHeaderArgs]
  have hS : DegreeBounded size (fun p => size p + size p + size p) 1 :=
    (DegreeBounded.self.add DegreeBounded.self).add DegreeBounded.self
  have ha := (hR.add (hX.mono_deg (by decide))).add
    ((hX.mono_deg (by decide)).add (hW.mono_deg (by decide)))
  have hb := (hS.mono_deg (show 1 ≤ 3 by decide)).add ((hW.add_const 1).mul ha)
  have hc := (hS.mono_deg (show 1 ≤ 2 by decide)).add ha
  have h := hf.computableInDegree (by
    simpa only [size, encUnary_apply, encBits_apply, List.length_replicate, Nat.add_assoc] using hb)
    (by simpa only [size, encUnary_apply, encBits_apply, List.length_replicate, Nat.add_assoc]
      using hc) (show 2 ≤ 3 by decide)
  refine ⟨h.1, 1, fun p => ?_⟩
  have hp := BitString.boundedBinaryValue_le p.1 p.2
  simp only [encUnary_apply, List.length_replicate, pow_one, Nat.one_mul]
  simp only [eHeaderArgs, length_encProd, encUnary_apply, encBits_apply, List.length_replicate]
  omega

private theorem boundedHeader_degree :
    ComputableInDegree (fun p : HeaderArgs => boundedHeader p.1 p.2) eHeaderArgs encUnary 3 1 := by
  have hu := ComputableInDegree.unary_succ.comp (ComputableInDegree.fst encUnary encBits)
  exact (boundedBinaryValue_degree.comp (hu.prod (ComputableInDegree.snd encUnary encBits))).mono

private enc_structure eChunkCursor : ChunkCursor where
  rest : encBits, jobs : (encList encBits)

private structure CursorArgs where
  width : ℕ
  cap : ℕ
  current : ChunkCursor

private enc_structure eCursorArgs : CursorArgs where
  width : encUnary, cap : encUnary, current : eChunkCursor

private theorem wordLength_degree :
    ComputableInDegree (fun v : List Bool => v.length) encBits encUnary 1 1 :=
  ComputableInO.lengthUnary.computableInDegree DegreeBounded.self DegreeBounded.self le_rfl

private theorem unaryLe_degree :
    ComputableInDegree (fun p : ℕ × ℕ => decide (p.1 ≤ p.2))
      (encProd encUnary encUnary) encBool 2 1 :=
  ComputableInO.unaryLe.computableInDegree
    ⟨1, fun _ => by simp⟩ (DegreeBounded.self.add_const 1) (by decide)

private theorem cursorNext_degree :
    ComputableInDegree (fun p : CursorArgs => cursorNext p.width p.cap p.current)
      eCursorArgs (encOption eChunkCursor) 3 1 := by
  have hw : ComputableInDegree CursorArgs.width eCursorArgs encUnary 1 1 := by degree
  have hc : ComputableInDegree CursorArgs.cap eCursorArgs encUnary 1 1 := by degree
  have hcur : ComputableInDegree CursorArgs.current eCursorArgs eChunkCursor 1 1 := by degree
  have hb : ComputableInDegree (fun p : CursorArgs => p.current.rest) eCursorArgs encBits 1 1 :=
    by degree
  have hj : ComputableInDegree (fun p : CursorArgs => p.current.jobs) eCursorArgs
      (encList encBits) 1 1 := by degree
  have hhead := (ComputableInDegree.headD (enc₁ := encBool) (enc := encBits) false).comp hb
  have hrest := (ComputableInDegree.tail (enc₁ := encBool) (enc := encBits)).comp hb
  have hheader := ComputableInDegree.bitsTake.comp (hrest.prod hw)
  have hdata := ComputableInDegree.bitsDrop.comp (hrest.prod hw)
  have hlen := boundedHeader_degree.comp (hc.prod hheader)
  have hcut := ComputableInDegree.bitsTake.comp (hdata.prod hlen)
  have htail := ComputableInDegree.bitsDrop.comp (hdata.prod hlen)
  have hkept := (ComputableInDegree.snoc encBits).comp (hj.prod hcut)
  have hcandidate : ComputableInDegree (fun p : CursorArgs =>
      let len := boundedHeader p.cap (p.current.rest.tail.take p.width)
      let data := p.current.rest.tail.drop p.width
      ⟨data.drop len, p.current.jobs ++ [data.take len]⟩)
      eCursorArgs eChunkCursor 3 1 :=
    ((htail.prod hkept).of_enc_eq fun _ => rfl).mono (by decide) (by decide)
  have hwide := unaryLe_degree.comp (hw.prod (wordLength_degree.comp hrest))
  have hshort := unaryLe_degree.comp (hlen.prod hc)
  have hfit := unaryLe_degree.comp (hlen.prod (wordLength_degree.comp hdata))
  have hcombine := ComputableInDegree.of_finite
    (encIn := encProd encBool (encProd encBool encBool)) (encMid := encBool)
    (fun p : Bool × Bool × Bool => p.1 && p.2.1 && p.2.2)
  have ht := hcombine.comp (hwide.prod (hshort.prod hfit))
  have hsome : ComputableInDegree some eChunkCursor (encOption eChunkCursor) 1 1 :=
    ComputableInDegree.optionSome
  have hbad := ComputableInDegree.const (encIn := eCursorArgs) (encMid := encOption eChunkCursor)
    none
  have hp := ComputableInDegree.ite_le ht (hsome.comp hcandidate) hbad
    (d := 3) (e := 1) (by decide) (by decide)
  refine (ComputableInDegree.ite_le hhead hp (hsome.comp hcur) (by decide) (by decide)).of_enc_eq
    fun p => ?_
  simp only [cursorNext, Function.comp_apply, Bool.and_eq_true, decide_eq_true_eq, and_assoc]

private theorem cursor_encoding_nonincreasing (w cap : ℕ) (z : Option ChunkCursor) :
    ((encOption eChunkCursor) (parserStep w cap z)).length ≤
      ((encOption eChunkCursor) z).length := by
  rcases z with _ | ⟨(_ | ⟨_ | _, rest⟩), jobs⟩
  · rfl
  · rfl
  · rfl
  · let len := boundedHeader cap (rest.take w)
    let data := rest.drop w
    have he : parserStep w cap (some ⟨true :: rest, jobs⟩) =
        if w ≤ rest.length ∧ len ≤ cap ∧ len ≤ data.length
          then some ⟨data.drop len, jobs ++ [data.take len]⟩ else none := rfl
    rw [he]
    by_cases hfit : w ≤ rest.length ∧ len ≤ cap ∧ len ≤ data.length
    · rw [ite_eq_left hfit]
      simp only [encOption_some, List.length_cons, eChunkCursor_apply, length_encProd,
        encBits_apply, encList_append, encList_cons, encList_nil, List.append_nil,
        List.length_append, length_delimit,
        List.length_drop, List.length_take]
      have hpay := hfit.2.2
      rw [Nat.min_eq_left hpay]
      have hn : data.length ≤ rest.length := by
        simpa only [data, List.length_drop] using Nat.sub_le rest.length w
      omega
    · simp only [ite_eq_right hfit, encOption_none, List.length_nil, Nat.zero_le]

private structure ChunkWork where
  width : ℕ
  cap : ℕ
  cursor : Option ChunkCursor

private instance : Inhabited ChunkWork := ⟨⟨0, 0, none⟩⟩

private enc_structure eChunkWork : ChunkWork where
  width : encUnary, cap : encUnary, cursor : (encOption eChunkCursor)

private def advanceWork (p : ChunkWork) : ChunkWork :=
  { p with cursor := parserStep p.width p.cap p.cursor }

private def workCursorArgs (p : ChunkWork) : CursorArgs :=
  ⟨p.width, p.cap, p.cursor.getD ⟨[], []⟩⟩

private theorem advanceWork_degree :
    ComputableInDegree advanceWork eChunkWork eChunkWork 3 1 := by
  have hw : ComputableInDegree ChunkWork.width eChunkWork encUnary 1 1 := by degree
  have hc : ComputableInDegree ChunkWork.cap eChunkWork encUnary 1 1 := by degree
  have ho : ComputableInDegree ChunkWork.cursor eChunkWork (encOption eChunkCursor) 1 1 :=
    by degree
  have hh := (ComputableInDegree.isSome eChunkCursor).comp ho
  have ha : ComputableInDegree workCursorArgs eChunkWork eCursorArgs 1 1 :=
    by degree [workCursorArgs]
  have hn := cursorNext_degree.comp ha
  have hfail := ComputableInDegree.const (encIn := eChunkWork)
    (encMid := encOption eChunkCursor) none
  have hq := ComputableInDegree.ite_le hh hn hfail (d := 3) (e := 1) (by decide) (by decide)
  refine (((hw.prod (hc.prod hq)).mono (by decide) (by decide)).of_enc_eq fun p => ?_)
  cases p with
  | mk w cap o => cases o <;> rfl

private theorem advanceWork_length (p : ChunkWork) :
    (eChunkWork (advanceWork p)).length ≤ (eChunkWork p).length := by
  have h := cursor_encoding_nonincreasing p.width p.cap p.cursor
  simp only [advanceWork, eChunkWork_apply, length_encProd] at *
  omega

private theorem iterateWork_length (p : ChunkWork) (f : ℕ) :
    (eChunkWork (advanceWork^[f] p)).length ≤ (eChunkWork p).length := by
  induction f with
  | zero => rfl
  | succ f ih =>
    rw [Function.iterate_succ_apply']
    exact (advanceWork_length _).trans ih

private theorem iterateWork_cursor (w cap : ℕ) (z : Option ChunkCursor) (i : ℕ) :
    advanceWork^[i] ⟨w, cap, z⟩ = ⟨w, cap, (parserStep w cap)^[i] z⟩ := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]; rfl

private theorem fold_zero_word (start : Bool) (bits : List Bool) :
    bits.foldl (fun b u => b && !u) start = (start && bits.all (!·)) := by
  induction bits generalizing start with
  | nil => simp
  | cons b bits ih => simp [ih, Bool.and_assoc]

private theorem zeroWord_degree :
    ComputableInDegree (fun bits : List Bool => bits.all (!·)) encBits encBool 1 0 := by
  have h := (ComputableInO.foldl_bits_finite encBool (fun b u => b && !u) true).computableInDegree
    (DegreeBounded.self : DegreeBounded List.length List.length 1)
    (DegreeBounded.const (d := 0) 0) (by decide)
  refine h.of_enc_eq fun bits => ?_
  rw [fold_zero_word, Bool.true_and]

private theorem parserFinish_degree :
    ComputableInDegree parserFinish (encOption eChunkCursor) (encOption (encList encBits)) 1 1 := by
  have hget := ComputableInDegree.optionGetD eChunkCursor ⟨[], []⟩
  have hb : ComputableInDegree ChunkCursor.rest eChunkCursor encBits 1 1 := by degree
  have hj : ComputableInDegree ChunkCursor.jobs eChunkCursor (encList encBits) 1 1 := by degree
  have hdata := (zeroWord_degree.comp hb).comp hget
  have hsome : ComputableInDegree some (encList encBits) (encOption (encList encBits)) 1 1 :=
    ComputableInDegree.optionSome
  have hkeep := hsome.comp (hj.comp hget)
  have habort := ComputableInDegree.const (encIn := encOption eChunkCursor)
    (encMid := encOption (encList encBits)) none
  have hs := ComputableInDegree.ite_le hdata hkeep habort (d := 1) (e := 1)
    (by decide) (by decide)
  refine (ComputableInDegree.ite_le (ComputableInDegree.isSome eChunkCursor)
    hs habort (by decide) (by decide)).of_enc_eq fun p => ?_
  cases p <;> rfl

/-- The raw chunk, with its header width, job limit, and parsing fuel pinned by the public
size parameters. -/
structure ChunkInput where
  /-- Number of bits in a record length header. -/
  width : ℕ
  /-- Maximum accepted payload length. -/
  cap : ℕ
  /-- Maximum number of job records. -/
  fuel : ℕ
  /-- The fixed-size padded chunk bits. -/
  bits : List Bool

/-- Unary header width, unary payload cap, and unary record limit followed by the raw chunk. -/
enc_structure eChunkInput : ChunkInput where
  width : encUnary, cap : encUnary, fuel : encUnary, bits : encBits

/-- A tagged framed list of decoded job bit strings. -/
abbrev eDecodedChunk : Option (List (List Bool)) ↪ List Bool := encOption (encList encBits)

private def initWork (a : ChunkInput) : ChunkWork :=
  ⟨a.width, a.cap, some ⟨a.bits, []⟩⟩

private theorem initWork_degree : ComputableInDegree initWork eChunkInput eChunkWork 1 1 := by
  have hbit : ComputableInDegree ChunkInput.bits eChunkInput encBits 1 1 := by degree
  have hn := ComputableInDegree.const (encIn := eChunkInput) (encMid := encList encBits) []
  have hcursor : ComputableInDegree (fun a : ChunkInput => ChunkCursor.mk a.bits [])
      eChunkInput eChunkCursor 1 1 := (hbit.prod hn).of_enc_eq fun _ => rfl
  have ho : ComputableInDegree some eChunkCursor (encOption eChunkCursor) 1 1 :=
    ComputableInDegree.optionSome
  have hw : ComputableInDegree ChunkInput.width eChunkInput encUnary 1 1 := by degree
  have hc : ComputableInDegree ChunkInput.cap eChunkInput encUnary 1 1 := by degree
  exact (hw.prod (hc.prod (ho.comp hcursor))).of_enc_eq fun _ => rfl

private def runWork (a : ChunkInput) : ChunkWork :=
  advanceWork^[a.fuel] (initWork a)

private theorem runWork_degree : ComputableInDegree runWork eChunkInput eChunkWork 4 1 := by
  let size (a : ChunkInput) := (eChunkInput a).length
  let B (a : ChunkInput) := 2 * (size a + 1)
  let R (a : ChunkInput) := (3 * (size a + 1)) ^ 3
  have hf : ComputableInDegree ChunkInput.fuel eChunkInput encUnary 1 1 := by degree
  have hcount := ComputableInO.unaryToNat.comp hf.inO_one
  have hbound (a : ChunkInput) (i : ℕ) :
      (eChunkWork (advanceWork^[i] (initWork a))).length ≤ B a :=
    (iterateWork_length (initWork a) i).trans (by
      simp only [B, size, initWork, eChunkInput_apply, eChunkWork_apply, encOption_some,
        List.length_cons, eChunkCursor_apply, length_encProd, encUnary_apply,
        List.length_replicate, encBits_apply, encList_nil, List.length_nil]
      omega)
  have hround (a : ChunkInput) (i : ℕ) :
      ((eChunkWork (advanceWork^[i] (initWork a))).length + 1) ^ 3 ≤ R a := by
    apply Nat.pow_le_pow_left _ 3
    have hh := hbound a i
    dsimp only [B] at hh
    omega
  have h := ComputableInO.iterate hcount initWork_degree.inO_one advanceWork_degree.inO
    (B := B) (R := R) (Q := R)
    (fun a i _ => hround a i) (fun a i _ => hround a i) (fun a i _ => hbound a i)
  have hu (a : ChunkInput) : a.fuel ≤ size a := by
    simp only [size, eChunkInput_apply, length_encProd, encUnary_apply, List.length_replicate,
      encBits_apply]
    omega
  have hD : DegreeBounded size ChunkInput.fuel 1 := DegreeBounded.self.mono hu
  have hN : DegreeBounded size (fun a => (encNat a.fuel).length) 1 :=
    hD.mono fun a => by
      simpa [encNat_apply, Nat.size_eq_bits_len] using
        Nat.size_le.mpr (Nat.lt_two_pow_self (n := a.fuel))
  have hB : DegreeBounded size B 1 := ⟨2, fun a => by simp [B]⟩
  have hR : DegreeBounded size R 3 := ⟨3 ^ 3, fun a => by simp [R, Nat.mul_pow]⟩
  have htime := ((DegreeBounded.self.add hD).add DegreeBounded.self)
  have hsize := hB.mono_deg (show 1 ≤ 3 by decide)
  have hsquare := (hN.add_const 1).mul (hN.add_const 1) |>.mono_deg (show 2 ≤ 3 by decide)
  have hstep := (hR.add hsize).add hsquare
  have hT := (htime.mono_deg (show 1 ≤ 4 by decide)).add ((hD.add_const 1).mul hstep)
  have hS := (((htime.mono_deg (show 1 ≤ 3 by decide)).add hR).add hsize).add
    (hN.mono_deg (show 1 ≤ 3 by decide))
  have hcert := h.computableInDegree (by simpa only [size, pow_two, Function.comp_apply] using hT)
    (by simpa only [size, Function.comp_apply] using hS) (show 3 ≤ 4 by decide)
  refine ⟨hcert.1, 2, fun a => ?_⟩
  simpa only [B, size, pow_one, runWork] using hbound a a.fuel

/-- A deterministic native multitape machine parses the raw private chunk exactly. It uses
quartic time in the explicit encoded input length and produces a linearly bounded output. -/
theorem readChunk_degree :
    ComputableInDegree (fun a : ChunkInput => readChunk a.width a.cap a.fuel a.bits)
      eChunkInput eDecodedChunk 4 1 := by
  have hout : ComputableInDegree ChunkWork.cursor eChunkWork (encOption eChunkCursor) 1 1 :=
    by degree
  refine ((parserFinish_degree.comp (hout.comp runWork_degree)).mono
    (by decide) (by decide)).of_enc_eq fun a => ?_
  change eDecodedChunk (readChunk a.width a.cap a.fuel a.bits) =
    eDecodedChunk (parserFinish (runWork a).cursor)
  congr 1
  simp only [runWork, initWork, iterateWork_cursor, parserFinish_iterate, List.nil_append]
  change _ = Option.map id _
  simp only [Option.map_id, id_eq]

/-- The physical chunk with the size parameters of the public reservation. -/
def processorChunkInput (n : ℕ) (bits : List Bool) : ChunkInput :=
  ⟨headerWidth n, n.sqrt, n / 8, bits⟩

private theorem processorChunkInput_length_le (n : ℕ) (hn : 4096 ≤ n) (bits : List Bool)
    (hb : bits.length = n / 8) : (eChunkInput (processorChunkInput n bits)).length + 1 ≤ n := by
  have h := maxRecord_half n hn
  simp only [processorChunkInput, eChunkInput_apply, length_encProd, encUnary_apply,
    List.length_replicate, encBits_apply, hb]
  omega

/-- The native parser takes physical time and space at most `C * n ^ 4` on a chunk of
the public reservation. Its output explicitly distinguishes malformed chunks. -/
theorem exists_readChunk_machine :
    ∃ (C k : ℕ) (Q : Type) (_ : Finite Q) (tm : MultiTapeTM k Bool Q),
      ∀ (n : ℕ), 4096 ≤ n → ∀ (bits : List Bool), bits.length = n / 8 →
        tm.ComputesInTimeAndSpace (eChunkInput (processorChunkInput n bits))
          (eDecodedChunk (readChunk (headerWidth n) n.sqrt (n / 8) bits))
          (C * n ^ 4) (C * n ^ 4) := by
  obtain ⟨⟨T, S, ⟨ct, ht⟩, ⟨cs, hs⟩, k, Q, _, tm, hm⟩, _⟩ := readChunk_degree
  refine ⟨ct + cs, k, Q, inferInstance, tm, fun n hn bits hb => ?_⟩
  let chunk := processorChunkInput n bits
  have hpow := Nat.pow_le_pow_left (processorChunkInput_length_le n hn bits hb) 4
  obtain ⟨ho, hT, hS⟩ := hm chunk
  exact ⟨ho, hT.mono ((ht chunk).trans (Nat.mul_le_mul (Nat.le_add_right _ _) hpow)),
    hS.mono ((hs chunk).trans (Nat.mul_le_mul (Nat.le_add_left _ _) hpow))⟩

end Cslib.WordRAM.RegisterTrace.Jobs
