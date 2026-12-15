/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.RawEntryCall
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.RawGraphEntry
public import CslibFrontier.Computability.WordRAM.OfTuring.OutputFrame
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatPower

/-!
# Public binary input for the torus-entry source frame

The public caller supplies fixed-length little-endian bit vectors for the
coordinates and guesses. The compiled exact WordRAM transducer writes the
ordinary raw-entry encoding as a sequence of words in its scratch space.
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable

open FiniteField.Laurent

open CartierRow Turing.MultiTapeTM ComputableInPolyTime

/-- The common data for a shifted support test and the public fixed-width words for one axis. -/
structure PublicTorusAxis where
  /-- Frobenius power. -/
  power : ℕ
  /-- Width of the support box. -/
  width : ℕ
  /-- Order of the auxiliary unit group. -/
  unitOrder : ℕ
  /-- Common shift in the stored source and target coordinates. -/
  offset : ℕ
  /-- Source coordinate in little-endian bits. -/
  source : List Bool
  /-- Target coordinate in little-endian bits. -/
  target : List Bool
  /-- Monomial coordinate in little-endian bits. -/
  monomial : List Bool
  /-- One fixed-width public bit word per guessed prime residue. -/
  point : List (List Bool)

/-- This encoding retains every supplied bit, including leading zeros. -/
enc_structure encPublicTorusAxis : PublicTorusAxis where
  power : encNat,
  width : encNat,
  unitOrder : encNat,
  offset : encNat,
  source : encBits,
  target : encBits,
  monomial : encBits,
  point : (encList encBits)

/-- The raw support check and residue words for one axis. -/
@[expose] def PublicTorusAxis.raw (a : PublicTorusAxis) : RawTorusAxis :=
  (⟨a.power, a.width, a.unitOrder, ofBits a.source, ofBits a.target, a.offset,
      ofBits a.monomial⟩, a.point.map ofBits)

/-- Public words and shared advice for the raw entry call. -/
structure PublicTorusEntry where
  /-- Prime modulus. -/
  modulus : ℕ
  /-- Number of power digits supplied to the arithmetic code per axis. -/
  digits : ℕ
  /-- The coordinates and guesses in the circuit's axis order. -/
  axes : List PublicTorusAxis
  /-- The prime coordinates of one in the auxiliary basis. -/
  one : List ℕ
  /-- Runtime source basis coordinates. -/
  sourceRows : List (List ℕ)
  /-- Runtime target projection rows. -/
  targetRows : List (List ℕ)
  /-- Source basis index as a fixed-width word. -/
  source : List Bool
  /-- Target basis index as a fixed-width word. -/
  target : List Bool
  /-- Bounded compiled prime-field circuit. -/
  code : List (ArithOp ℕ × List ℕ) × List ℕ
  /-- A fixed-width public comparison guess. -/
  guess : List Bool

/-- Framed advice and fixed-width public words as the transducer input. -/
enc_structure encPublicTorusEntry : PublicTorusEntry where
  modulus : encNat,
  digits : encUnary,
  axes : (encList encPublicTorusAxis),
  one : (encList encNat),
  sourceRows : (encList (encList encNat)),
  targetRows : (encList (encList encNat)),
  source : encBits,
  target : encBits,
  code : (Circuit.encCode (ArithOp.encoding encNat)),
  guess : encBits

/-- The source frame expected by the existing checker uses ordinary binary
naturals, while this builder's input retains every fixed-width public bit. -/
@[expose] def PublicTorusEntry.raw (a : PublicTorusEntry) : RawTorusEntry :=
  ⟨a.modulus, a.digits, a.axes.map PublicTorusAxis.raw, a.one, a.sourceRows, a.targetRows,
    ofBits a.source, ofBits a.target, a.code, ofBits a.guess⟩

private theorem computableInPolyTime_publicTorusAxis :
    ComputableInPolyTime PublicTorusAxis.raw encPublicTorusAxis encRawTorusAxis := by
  have h := id' (encIn := encPublicTorusAxis)
  have hrow := encEntryCoordinateQuery_mk_polyTime
    (encPublicTorusAxis_power_polyTime h) (encPublicTorusAxis_width_polyTime h)
    (encPublicTorusAxis_unitOrder_polyTime h)
    (bitsToNat.comp (encPublicTorusAxis_source_polyTime h))
    (bitsToNat.comp (encPublicTorusAxis_target_polyTime h))
    (encPublicTorusAxis_offset_polyTime h)
    (bitsToNat.comp (encPublicTorusAxis_monomial_polyTime h))
  exact hrow.prod ((map bitsToNat).comp (encPublicTorusAxis_point_polyTime h))

/-- The complete raw frame is assembled in polynomial bit time. -/
theorem computableInPolyTime_publicTorusEntry :
    ComputableInPolyTime PublicTorusEntry.raw encPublicTorusEntry encRawTorusEntry := by
  have h := id' (encIn := encPublicTorusEntry)
  exact encRawTorusEntry_mk_polyTime
    (encPublicTorusEntry_modulus_polyTime h) (encPublicTorusEntry_digits_polyTime h)
    ((map computableInPolyTime_publicTorusAxis).comp (encPublicTorusEntry_axes_polyTime h))
    (encPublicTorusEntry_one_polyTime h) (encPublicTorusEntry_sourceRows_polyTime h)
    (encPublicTorusEntry_targetRows_polyTime h)
    (bitsToNat.comp (encPublicTorusEntry_source_polyTime h))
    (bitsToNat.comp (encPublicTorusEntry_target_polyTime h))
    (encPublicTorusEntry_code_polyTime h)
    (bitsToNat.comp (encPublicTorusEntry_guess_polyTime h))

open Cslib.WordRAM in
/-- The public decoding routine writes the actual contiguous raw-entry source
frame, ready for the exact entry call. Its scratch, destination and instruction
bounds are polynomial in the length of the public input frame. -/
theorem exists_publicTorusEntry_sourceFrame :
    ∃ (r : ℕ) (code : Code .exact (r + 2 + 9)) (T L : ℕ → ℕ),
      PolynomiallyBounded T ∧ PolynomiallyBounded L ∧ (∀ n, n < L n) ∧
      ∀ (a : PublicTorusEntry) (w : ℕ) (x : Data (r + 2 + 9)),
        let n := (encPublicTorusEntry a).length
        let input := (encPublicTorusEntry a).map Bool.toNat
        let output := encRawTorusEntry a.raw
        let b := x.regs (OutputFrame.tapeBank r ExactMemoryWindow.base)
        let d := x.regs (OutputFrame.exportBank r OutputFrame.dst)
        Fits w (b + L n) → Fits w (d + output.length) →
        (d + output.length < b ∨ b + L n ≤ d) →
        (∀ j < L n, x.mem (b + j) = (Data.init input : Data r).mem j) →
        ∃ y, ExecWithin w code x y (T n) ∧
          (∀ j ≤ output.length, y.mem (d + j) =
            (Data.init (output.map Bool.toNat) : Data 9).mem j) ∧
          ∀ j, (j < b ∨ b + L n ≤ j) → (j < d ∨ d + output.length < j) → y.mem j = x.mem j :=
  computableInPolyTime_publicTorusEntry.exists_exactWordRAM_outputFrame

open Cslib.BitString

variable {k ι : Type*} [Field k] [Finite k] [Fintype ι] [DecidableEq ι] {p a b : ℕ}
  [Fact p.Prime] [CharP k p] [Algebra (ZMod p) k]

/-- The fixed-width representation of one shifted support row and its torus digits. -/
@[expose] def publicTorusAxisOfBits (row : EntryCoordinateQuery) (I M : ℕ)
    (point : List (List Bool)) : PublicTorusAxis :=
  ⟨row.power, row.width, row.unitOrder, row.offset, lowBits I row.source,
    lowBits I row.target, lowBits M row.monomial, point⟩

/-- Fill the public frame with fixed-width rows and the literal torus and comparison bits. -/
@[expose] noncomputable def publicTorusEntryOfGuesses {c : ℕ} (e : Option ι ≃ Fin c)
    (B : Module.Basis (Fin a) (ZMod p) k) (u S H W coordWidth monomialWidth : ℕ)
    (V : Module.Basis (Fin b) (ZMod p) (EvaluationField k p ((p ^ u - 1) * S)))
    (i j : Index ι (Fin a) H) (μ : Option ι → ℕ)
    (words : Option ι → Fin b → BitString (Nat.clog 2 p))
    (code : List (ArithOp ℕ × List ℕ) × List ℕ) (guess : BitString (Nat.clog 2 p)) :
    PublicTorusEntry :=
  let raw := rawTorusEntryOfGuesses e B u S H W V i j μ words code guess
  let N := Nat.card (EvaluationField k p ((p ^ u - 1) * S))ˣ
  { modulus := raw.modulus
    digits := raw.digits
    one := raw.one
    sourceRows := raw.sourceRows
    targetRows := raw.targetRows
    source := lowBits (Nat.clog 2 a) i.2.val
    target := lowBits (Nat.clog 2 a) j.2.val
    code := code
    guess := List.ofFn guess
    axes := List.ofFn fun l =>
      let row := entryCoordinateOfIndices (p ^ u) S N H i j μ (e.symm l)
      publicTorusAxisOfBits row coordWidth monomialWidth
        (List.ofFn fun r : Fin b => List.ofFn (words (e.symm l) r)) }

/-- The public frame charges fixed-width index and exponent words, the auxiliary coordinate
vectors, both rectangular basis tables, and the serialized arithmetic circuit. -/
theorem length_publicTorusEntryOfGuesses_le {c : ℕ} (e : Option ι ≃ Fin c)
    (B : Module.Basis (Fin a) (ZMod p) k) (u S H W I M Q : ℕ)
    (V : Module.Basis (Fin b) (ZMod p) (EvaluationField k p ((p ^ u - 1) * S)))
    (i j : Index ι (Fin a) H) (μ : Option ι → ℕ)
    (words : Option ι → Fin b → BitString (Nat.clog 2 p))
    (code : List (ArithOp ℕ × List ℕ) × List ℕ) (guess : BitString (Nat.clog 2 p))
    (hQ : ∀ l, (encEntryCoordinateQuery (entryCoordinateOfIndices (p ^ u) S
      (Nat.card (EvaluationField k p ((p ^ u - 1) * S))ˣ) H i j μ l)).length ≤ Q) :
    let P := Nat.clog 2 p
    let C := b * (2 * P + 1)
    let A := c * (2 * (Q + 4 * I + 2 * M + C + 1) + 1)
    (encPublicTorusEntry
      (publicTorusEntryOfGuesses e B u S H W I M V i j μ words code guess)).length ≤
      11 + 3 * P + 2 * W + 2 * A + 2 * C + 4 * (a * (2 * C + 1)) + 4 * Nat.clog 2 a +
        2 * (Circuit.encCode (ArithOp.encoding encNat) code).length := by
  intro P C A
  let input := publicTorusEntryOfGuesses e B u S H W I M V i j μ words code guess
  have hmod (x : ZMod p) : x.val < 2 ^ P :=
    (ZMod.val_lt x).trans_le (Nat.le_pow_clog Nat.one_lt_two p)
  have hRow (f : Fin b → ZMod p) : (encList encNat (List.ofFn fun d => (f d).val)).length ≤ C := by
    simpa only [List.length_ofFn] using length_encList_le encNat (List.ofFn fun d => (f d).val)
      (b := P) (fun x hx => by
        obtain ⟨d, rfl⟩ := List.mem_ofFn.mp hx
        exact length_encNat_le_of_lt_two_pow (hmod (f d)))
  have hp : (encNat input.modulus).length ≤ P + 1 :=
    length_encNat_le_of_le_two_pow (Nat.le_pow_clog Nat.one_lt_two p)
  have hW : (encUnary input.digits).length = W := by
    change (encUnary W).length = W
    simp [encUnary_apply]
  have hi : (encBits input.source).length = Nat.clog 2 a := by
    simp [input, publicTorusEntryOfGuesses, encBits, lowBits]
  have hj : (encBits input.target).length = Nat.clog 2 a := by
    simp [input, publicTorusEntryOfGuesses, encBits, lowBits]
  have hg : (encBits input.guess).length = P := List.length_ofFn
  have hCoords (z : EvaluationField k p ((p ^ u - 1) * S)) :
      (encList encNat (torusCoordinates V z)).length ≤ C := by
    simpa only [torusCoordinates] using hRow (V.equivFun z)
  have hOne : (encList encNat input.one).length ≤ C := hCoords _
  have hSrc : (encList (encList encNat) input.sourceRows).length ≤ a * (2 * C + 1) := by
    have hn : input.sourceRows.length = a := List.length_ofFn
    rw [← hn]
    apply length_encList_le
    intro row hrow
    obtain ⟨l, rfl⟩ := List.mem_ofFn.mp hrow
    exact hCoords _
  have hDst : (encList (encList encNat) input.targetRows).length ≤ a * (2 * C + 1) := by
    have hn : input.targetRows.length = a := List.length_ofFn
    rw [← hn]
    apply length_encList_le
    intro row hrow
    obtain ⟨l, rfl⟩ := List.mem_ofFn.mp hrow
    exact hRow _
  have hAx : (encList encPublicTorusAxis input.axes).length ≤ A := by
    have hn : input.axes.length = c := List.length_ofFn
    change _ ≤ c * (2 * (Q + 4 * I + 2 * M + C + 1) + 1)
    rw [← hn]
    apply length_encList_le
    intro x hx
    obtain ⟨l, rfl⟩ := List.mem_ofFn.mp hx
    have hq := hQ (e.symm l)
    simp only [encEntryCoordinateQuery_apply, encEntryCoordinateQueryFields, length_encProd] at hq
    let point := List.ofFn fun d : Fin b => List.ofFn (words (e.symm l) d)
    have hpoint : (encList encBits point).length ≤ C := by
      simpa only [point, List.length_ofFn] using length_encList_le encBits point (b := P)
        (fun y hy => by
          obtain ⟨d, rfl⟩ := List.mem_ofFn.mp hy
          exact List.length_ofFn.le)
    change (encList encBits (List.ofFn fun d : Fin b => List.ofFn (words (e.symm l) d))).length ≤ C
      at hpoint
    have hBits (x : List Bool) : (encBits x).length = x.length := rfl
    simp only [publicTorusAxisOfBits, encPublicTorusAxis_apply, encPublicTorusAxisFields,
      length_encProd, hBits, length_lowBits]
    omega
  change (encPublicTorusEntry input).length ≤ _
  simp only [encPublicTorusEntry_apply, encPublicTorusEntryFields, length_encProd]
  have hcode : input.code = code := rfl
  rw [hcode]
  omega

private theorem storedCoordinate_le {H : ℕ} (I : Index ι (Fin a) H) (l : Option ι) :
    (I.1.val l + (l.elim H fun _ => 0 : ℕ)).toNat ≤ 2 * H := by
  have h := (mem_testBox.mp I.1.property).2.2 l
  cases l <;> simp only [Option.elim_none, Option.elim_some, Int.natCast_zero] <;> omega

/-- The native transducer decodes the literal public words to the same raw
entry used in the signed-column mismatch. -/
theorem publicTorusEntryOfGuesses_raw {c H : ℕ} (e : Option ι ≃ Fin c)
    (B : Module.Basis (Fin a) (ZMod p) k) (u S W I M : ℕ)
    (V : Module.Basis (Fin b) (ZMod p) (EvaluationField k p ((p ^ u - 1) * S)))
    (i j : Index ι (Fin a) H) (μ : Option ι → ℕ)
    (words : Option ι → Fin b → BitString (Nat.clog 2 p))
    (code : List (ArithOp ℕ × List ℕ) × List ℕ) (guess : BitString (Nat.clog 2 p))
    (hI : 2 * H < 2 ^ I) (hM : ∀ l, μ l < 2 ^ M) :
    (publicTorusEntryOfGuesses e B u S H W I M V i j μ words code guess).raw =
      rawTorusEntryOfGuesses e B u S H W V i j μ words code guess := by
  have hi : i.2.val < 2 ^ Nat.clog 2 a :=
    i.2.isLt.trans_le (Nat.le_pow_clog Nat.one_lt_two a)
  have hj : j.2.val < 2 ^ Nat.clog 2 a :=
    j.2.isLt.trans_le (Nat.le_pow_clog Nat.one_lt_two a)
  have hs (l : Option ι) :
      (entryCoordinateOfIndices (p ^ u) S (Nat.card (EvaluationField k p ((p ^ u - 1) * S))ˣ)
        H i j μ l).source < 2 ^ I := (storedCoordinate_le i l).trans_lt hI
  have ht (l : Option ι) :
      (entryCoordinateOfIndices (p ^ u) S (Nat.card (EvaluationField k p ((p ^ u - 1) * S))ˣ)
        H i j μ l).target < 2 ^ I := (storedCoordinate_le j l).trans_lt hI
  simp only [publicTorusEntryOfGuesses, PublicTorusEntry.raw, ofBits_lowBits hi, ofBits_lowBits hj,
    ofBits_ofFn, rawTorusEntryOfGuesses, rawTorusEntryOfIndices, List.map_ofFn]
  congr 1
  apply congrArg List.ofFn
  funext l
  simp only [Function.comp_apply, PublicTorusAxis.raw, publicTorusAxisOfBits,
    ofBits_lowBits (hs (e.symm l)), ofBits_lowBits (ht (e.symm l)), List.map_ofFn]
  have hMl : (entryCoordinateOfIndices (p ^ u) S
      (Nat.card (EvaluationField k p ((p ^ u - 1) * S))ˣ) H i j μ (e.symm l)).monomial <
        2 ^ M := hM (e.symm l)
  rw [ofBits_lowBits hMl]
  simp only [Function.comp_def, ofBits_ofFn]

end Cslib.Circuits.Arithmetic.ParseTable

end
