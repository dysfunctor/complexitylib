/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PolyTime.BinaryField
public import CslibFrontier.Computability.Complexity.HardnessEncoding.Program
public import CslibFrontier.Computability.Complexity.AffineDisperser.PolyTime
public import CslibFrontier.Computability.Complexity.Classes.BPP.Derandomization.Generator
public import CslibFrontier.Computability.Complexity.Classes.EXP
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString.Dot
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.PolyTime

/-!
# The worst-case-to-average-case encoding is computable in exponential time

The program `Cslib.HardnessEncoding.encodedProgram` is certified in the polynomial-time calculus of
multi-tape machines, on padded inputs: with the length parameter `min |y| ⌊log₂ p⌋` for a
unary padding `p`, every loop of the program runs over at most `p ^ O(1)` elements, and the
decider of `L`, computable in time `2 ^ O(n)`, is called on words of length at most `⌊log₂ p⌋`
(`Cslib.HardnessEncoding.computableInPolyTime_paddedProgram`). With the padding
`p = 2 ^ |y|` the program runs in time `2 ^ O(|y|)`, so the encoded language of a language in `E`
is in `E` (`Cslib.HardnessEncoding.encodedLanguage_mem_E`, by
`Cslib.Complexity.setOf_mem_E_of_computableInPolyTime_pad`).

## Main definitions

* `Cslib.HardnessEncoding.paddedProgram`: the program with the length parameter read from a
  padding.

## Main results

* `Cslib.HardnessEncoding.computableInPolyTime_paddedProgram`: the padded program is
  polynomial-time.
* `Cslib.HardnessEncoding.encodedLanguage_mem_E`: **the encoding of a language in `E` is in `E`**.

## References

* [M. Sudan, L. Trevisan, S. Vadhan, *Pseudorandom generators without the XOR lemma*]
  [SudanTrevisanVadhan2001]
* [R. Impagliazzo, A. Wigderson, *P = BPP if E requires exponential circuits: Derandomizing the
  XOR lemma*][ImpagliazzoWigderson1997]
-/

@[expose] public section

open Cslib.BinaryField

namespace Cslib.HardnessEncoding

open Turing.MultiTapeTM ComputableInPolyTime Cslib.AffineDisperser

/-! ### Field arithmetic -/

/-- Inverses in coordinates, as a composition rule. -/
@[fun_prop]
theorem computableInPolyTime_fieldInv' {α : Type} {input : α ↪ List Bool}
    {tab : α → List (List (List Bool))} {w : α → ℕ} {y : α → List Bool}
    (htab : ComputableInPolyTime tab input encTable)
    (hw : ComputableInPolyTime w input encUnary)
    (hy : ComputableInPolyTime y input encBits) :
    ComputableInPolyTime (fun x => fieldInv (tab x) (w x) (y x)) input encBits := by
  unfold fieldInv
  fun_prop

/-- The parameters of a Lagrange numerator fold: field table, width, node, and evaluation point. -/
private structure LagrangePar where
  /-- Binary-field multiplication table. -/
  table : List (List (List Bool))
  /-- Coordinate bit-width `w` (unary). -/
  width : ℕ
  /-- Interpolation node `a`. -/
  node : List Bool
  /-- Evaluation point `t`. -/
  pt : List Bool

/-- Purely private right-nested `encProd` layout of `LagrangePar`:
`(table, (width, (node, pt)))` encoded with `encTable`, `encUnary`, `encBits`, `encBits`. -/
private enc_structure encLagrangePar : LagrangePar where
  table : encTable, width : encUnary, node : encBits, pt : encBits

/-- Input of `lagrangeNum`: field table, width, interpolation domain `E`, node, and point. -/
private structure LagrangeIn where
  /-- Binary-field multiplication table. -/
  table : List (List (List Bool))
  /-- Coordinate bit-width `w` (unary). -/
  width : ℕ
  /-- Interpolation domain `E`. -/
  nodes : List (List Bool)
  /-- Interpolation node `a`. -/
  node : List Bool
  /-- Evaluation point `t`. -/
  pt : List Bool

/-- Purely private right-nested `encProd` layout of `LagrangeIn`:
`(table, (width, (nodes, (node, pt))))` encoded with `encTable`, `encUnary`, `encList encBits`,
`encBits`, `encBits`. -/
private enc_structure encLagrangeIn : LagrangeIn where
  table : encTable, width : encUnary, nodes : (encList encBits), node : encBits, pt : encBits

/-- One step of the Lagrange numerator. -/
private def lagrangeStep (par : LagrangePar) (acc a' : List Bool) : List Bool :=
  if a' = par.node then acc
  else fieldMul par.table acc (Cslib.BitString.listXor par.width [par.pt, a'])

/-- **The Lagrange numerator is polynomial-time**, uniformly in the table, the width, the nodes,
the node and the point: a fold over the nodes whose states are field elements. -/
private theorem computableInPolyTime_lagrangeNum : ComputableInPolyTime
    (fun p : LagrangeIn => lagrangeNum p.table p.width p.nodes p.node p.pt)
    encLagrangeIn encBits := by
  have hlen : ComputableInPolyTime (fun p : LagrangeIn => p.table.length)
      encLagrangeIn encUnary := by polytime
  unfold lagrangeNum
  exact foldlWith_of_bounded_growth (encA := encBits) (encL := encList encBits)
    (encIn := encLagrangeIn) (encP := encLagrangePar)
    (par := fun p : LagrangeIn => (⟨p.table, p.width, p.node, p.pt⟩ : LagrangePar))
    (list := fun p => p.nodes) (init := fun _ => [true]) (step := lagrangeStep)
    (by polytime) (by polytime) (by polytime) (by polytime [lagrangeStep])
    (growth := fun p => p.table.length) hlen.polyBounded fun p state value _ => by
      simp only [lagrangeStep]
      split_ifs
      · simp
      · simp

/-- The Lagrange numerator, as a composition rule. -/
@[fun_prop]
theorem computableInPolyTime_lagrangeNum' {α : Type} {input : α ↪ List Bool}
    {tab : α → List (List (List Bool))} {w : α → ℕ} {E : α → List (List Bool)}
    {a t : α → List Bool}
    (htab : ComputableInPolyTime tab input encTable)
    (hw : ComputableInPolyTime w input encUnary)
    (hE : ComputableInPolyTime E input (encList encBits))
    (ha : ComputableInPolyTime a input encBits)
    (ht : ComputableInPolyTime t input encBits) :
    ComputableInPolyTime (fun x => lagrangeNum (tab x) (w x) (E x) (a x) (t x)) input
      encBits := by
  simpa only [Function.comp_def] using
    computableInPolyTime_lagrangeNum.comp (encLagrangeIn_mk_polyTime htab hw hE ha ht)

/-- A Lagrange basis polynomial at a point, as a composition rule. -/
@[fun_prop]
theorem computableInPolyTime_lagrangeVal' {α : Type} {input : α ↪ List Bool}
    {tab : α → List (List (List Bool))} {w : α → ℕ} {E : α → List (List Bool)}
    {a t : α → List Bool}
    (htab : ComputableInPolyTime tab input encTable)
    (hw : ComputableInPolyTime w input encUnary)
    (hE : ComputableInPolyTime E input (encList encBits))
    (ha : ComputableInPolyTime a input encBits)
    (ht : ComputableInPolyTime t input encBits) :
    ComputableInPolyTime (fun x => lagrangeVal (tab x) (w x) (E x) (a x) (t x)) input
      encBits := by
  unfold lagrangeVal
  fun_prop

/-- Interpolation at one point is polynomial-time in the supplied multiplication table,
unary coordinate width, sample pairs and evaluation point. -/
@[fun_prop]
theorem computableInPolyTime_interpolateVal {α : Type} {input : α ↪ List Bool}
    {tab : α → List (List (List Bool))} {w : α → ℕ}
    {samples : α → List (List Bool × List Bool)} {t : α → List Bool}
    (htab : ComputableInPolyTime tab input encTable) (hw : ComputableInPolyTime w input encUnary)
    (hs : ComputableInPolyTime samples input (encList (encProd encBits encBits)))
    (ht : ComputableInPolyTime t input encBits) :
    ComputableInPolyTime (fun x => interpolateVal (tab x) (w x) (samples x) (t x))
      input encBits := by
  polytime [interpolateVal]

/-- The input of a term: field parameters, block dimensions, evaluation points, and word. -/
private structure TermIn where
  /-- Binary-field multiplication table. -/
  table : List (List (List Bool))
  /-- Coordinate bit-width `w` (unary). -/
  width : ℕ
  /-- Block length `b` (unary). -/
  blockLen : ℕ
  /-- Number of blocks `M` (unary). -/
  numBlocks : ℕ
  /-- Interpolation domain `E`. -/
  nodes : List (List Bool)
  /-- Coordinates `xs` of the evaluation point. -/
  coords : List (List Bool)
  /-- Accepted input word `z`. -/
  word : List Bool

/-- Purely private right-nested `encProd` layout of `TermIn`:
`(table, (width, (blockLen, (numBlocks, (nodes, (coords, word))))))` encoded with `encTable`,
`encUnary`, `encUnary`, `encUnary`, `encList encBits`, `encList encBits`, `encBits`. -/
private enc_structure encTermIn : TermIn where
  table : encTable, width : encUnary, blockLen : encUnary, numBlocks : encUnary,
  nodes : (encList encBits), coords : (encList encBits), word : encBits

/-- **A term of the extension is polynomial-time**: a fold over the `M` blocks whose states are
field elements. -/
private theorem computableInPolyTime_termVal : ComputableInPolyTime
    (fun p : TermIn =>
      termVal p.table p.width p.blockLen p.numBlocks p.nodes p.coords p.word)
    encTermIn encBits := by
  have hlen : ComputableInPolyTime (fun p : TermIn => p.table.length)
      encTermIn encUnary := by
    polytime
  unfold termVal
  exact foldlWithInput_of_bounded_growth (encIn := encTermIn) (encA := encUnary)
    (encL := encList encUnary) (encB := encBits)
    (list := fun p => List.range p.numBlocks) (init := fun _ => [true])
    (step := fun p acc i => fieldMul p.table acc
      (lagrangeVal p.table p.width p.nodes
        (BitString.listBlock p.blockLen p.word i) (p.coords.getD i [])))
    (by polytime) ⟨by polytime, by polytime [BitString.listBlock], inferInstance, inferInstance⟩
    (growth := fun p => p.table.length)
    ⟨hlen.polyBounded, fun p state value _ => by simp⟩

/-- A term of the extension, as a composition rule. -/
@[fun_prop]
theorem computableInPolyTime_termVal' {α : Type} {input : α ↪ List Bool}
    {tab : α → List (List (List Bool))} {w b M : α → ℕ} {E xs : α → List (List Bool)}
    {z : α → List Bool}
    (htab : ComputableInPolyTime tab input encTable)
    (hw : ComputableInPolyTime w input encUnary)
    (hb : ComputableInPolyTime b input encUnary)
    (hM : ComputableInPolyTime M input encUnary)
    (hE : ComputableInPolyTime E input (encList encBits))
    (hxs : ComputableInPolyTime xs input (encList encBits))
    (hz : ComputableInPolyTime z input encBits) :
    ComputableInPolyTime (fun x => termVal (tab x) (w x) (b x) (M x) (E x) (xs x) (z x))
      input encBits := by
  simpa only [Function.comp_def] using
    computableInPolyTime_termVal.comp (encTermIn_mk_polyTime htab hw hb hM hE hxs hz)

/-- **The low-degree extension at a point is polynomial-time**, as a composition rule. -/
@[fun_prop]
theorem computableInPolyTime_ldeVal' {α : Type} {input : α ↪ List Bool}
    {tab : α → List (List (List Bool))} {w b M : α → ℕ} {E pts xs : α → List (List Bool)}
    (htab : ComputableInPolyTime tab input encTable)
    (hw : ComputableInPolyTime w input encUnary)
    (hb : ComputableInPolyTime b input encUnary)
    (hM : ComputableInPolyTime M input encUnary)
    (hE : ComputableInPolyTime E input (encList encBits))
    (hpts : ComputableInPolyTime pts input (encList encBits))
    (hxs : ComputableInPolyTime xs input (encList encBits)) :
    ComputableInPolyTime (fun x => ldeVal (tab x) (w x) (b x) (M x) (E x) (pts x) (xs x))
      input encBits := by
  unfold ldeVal
  fun_prop

/-! ### The padded program -/

/-- The length parameter read from a unary padding `p`: `min |y| ⌊log₂ p⌋`. -/
def padLength (x : List Bool × ℕ) : ℕ := min x.1.length (Nat.log 2 x.2)

/-- **The padded program**: the encoding program with the length parameter read from the
padding. -/
def paddedProgram (M : ℕ) (gL : List Bool → Bool) (x : List Bool × ℕ) : Bool :=
  encodedProgram M gL x.1 (padLength x)

/-- The padding bounds `2 ^ ℓ` for the length parameter `ℓ`. -/
@[growth_poly]
private theorem two_pow_padLength_le (x : List Bool × ℕ) : 2 ^ padLength x ≤ x.2 + 1 := by
  rcases Nat.eq_zero_or_pos x.2 with h | h
  · simp [padLength, h]
  · calc 2 ^ padLength x ≤ 2 ^ Nat.log 2 x.2 :=
          Nat.pow_le_pow_right (by norm_num) (min_le_right _ _)
      _ ≤ x.2 := Nat.pow_log_le_self 2 h.ne'
      _ ≤ x.2 + 1 := Nat.le_succ _

/-- The length parameter is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_padLength :
    ComputableInPolyTime padLength (encProd encBits encUnary) encUnary := by
  unfold padLength
  simp only [Nat.min_def]
  polytime

/-- **The encoding program from an explicit list of accepted points is polynomial-time** when
`2 ^ (4 b + 1)` is polynomially bounded in the input length. -/
theorem computableInPolyTime_encodedProgramFromPts {γ : Type} {encIn : γ ↪ List Bool} (M : ℕ)
    {pts : γ → List (List Bool)} {y : γ → List Bool} {b : γ → ℕ}
    (hpts : ComputableInPolyTime pts encIn (encList encBits))
    (hy : ComputableInPolyTime y encIn encBits)
    (hb : ComputableInPolyTime b encIn encUnary)
    (hpow4 : PolyBounded (fun x => (encIn x).length) fun x => 2 ^ (4 * b x + 1)) :
    ComputableInPolyTime (fun x => encodedProgramFromPts M (pts x) (y x) (b x)) encIn encBool := by
  have hpow_b : PolyBounded (fun x => (encIn x).length) fun x => 2 ^ b x :=
    hpow4.mono fun x => Nat.pow_le_pow_right two_pos (by omega)
  have hE : ComputableInPolyTime (fun x => BitString.enumList (b x)) encIn (encList encBits) :=
    bitsEnumList_of_polyBounded hb hpow_b
  obtain ⟨C4, d4, hC4⟩ := hpow4.exists_le
  have h24b_bound : ComputableInPolyTime (fun x => C4 * ((encIn x).length + 1) ^ d4)
      encIn encUnary := by
    have := encoding_length encIn
    polytime
  have hpow : ComputableInPolyTime (fun x => 2 ^ (4 * b x + 1)) encIn encUnary :=
    binary_to_unary_bounded (by polytime) h24b_bound hC4
  have := computableInPolyTime_bits_unary
  have := computableInPolyTime_leastIrreducibleCode
  have := computableInPolyTime_powerMulTable
  polytime [encodedProgramFromPts, fieldTable, modulusBits]

/-- **The padded program is polynomial-time**, for any function `gL` on bit words computable in
time `2 ^ O(n)`: every loop runs over at most `p ^ O(1)` elements for the padding `p`, the modulus
is found among `2 ^ (w + 1) ≤ 2 p + 2` codes, and `gL` is called on words of length at most
`⌊log₂ p⌋`. -/
theorem computableInPolyTime_paddedProgram (M : ℕ) {gL : List Bool → Bool} {k : ℕ}
    (hgL : ComputableInOWithOutput gL encBits encBool (fun y => 2 ^ (k * y.length))
      fun y => 2 ^ (k * y.length)) :
    ComputableInPolyTime (paddedProgram M gL) (encProd encBits encUnary) encBool := by
  have hb : ComputableInPolyTime (fun x => blockLength M (padLength x))
      (encProd encBits encUnary) encUnary := by
    unfold blockLength
    fun_prop
  have hbℓ : ∀ x, blockLength M (padLength x) ≤ padLength x := fun x => Nat.div_le_self _ _
  have hMbℓ : ∀ x, M * blockLength M (padLength x) ≤ padLength x := fun x => by
    have := encodedLength_le M (padLength x)
    nlinarith
  have h4bℓ : ∀ x, 4 * blockLength M (padLength x) ≤ padLength x := fun x => by
    have := encodedLength_le M (padLength x)
    nlinarith
  have hMb : ComputableInPolyTime (fun x => M * blockLength M (padLength x))
      (encProd encBits encUnary) encUnary := by
    fun_prop
  have hEn : ComputableInPolyTime
      (fun x => BitString.enumList (M * blockLength M (padLength x)))
      (encProd encBits encUnary) (encList encBits) :=
    bitsEnumList_of_polyBounded hMb (by growth_poly)
  have htest := ComputableInOWithOutput.computableInPolyTime_take
    (fun _ _ h => Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_left k h)) hgL
    hMb (by growth_poly)
  have hpts : ComputableInPolyTime
      (fun x => (BitString.enumList (M * blockLength M (padLength x))).filter
        fun z => gL (z.take (M * blockLength M (padLength x))))
      (encProd encBits encUnary) (encList encBits) := by polytime
  have hpow4 : PolyBounded (fun x : List Bool × ℕ => (encProd encBits encUnary x).length)
      (fun x => 2 ^ (4 * blockLength M (padLength x) + 1)) := by
    growth_poly
  exact computableInPolyTime_encodedProgramFromPts M hpts (fst encBits encUnary) hb hpow4

end Cslib.HardnessEncoding

namespace Cslib.HardnessEncoding

open Turing.MultiTapeTM Cslib.Complexity

/-- **The encoding of a language in `E` is in `E`**: the encoded language of `L`, whose slice at
length `N` encodes the slice of `L` at length `M ⌊N / (4 (M + 1))⌋` over the explicit binary field,
is decided in time `2 ^ O(N)` by running the padded program with the padding `2 ^ N`. -/
theorem encodedLanguage_mem_E {L : Language Bool} (hL : (L : Set (List Bool)) ∈ E encBits)
    (M : ℕ) : (encodedLanguage L M : Set (List Bool)) ∈ E encBits := by
  obtain ⟨k, hk⟩ := mem_E_iff.1 hL
  obtain ⟨gL, hgL, hgLO⟩ := exists_computableInO_of_mem_DTIME hk
  have h := setOf_mem_E_of_computableInPolyTime_pad
    (computableInPolyTime_paddedProgram M hgLO)
  have hset : (encodedLanguage L M : Set (List Bool)) =
      {y | paddedProgram M gL (y, 2 ^ y.length) = true} := by
    ext y
    change y ∈ encodedLanguage L M ↔ paddedProgram M gL (y, 2 ^ y.length) = true
    rw [paddedProgram, padLength]
    simp only [Nat.log_pow one_lt_two, min_self]
    rw [encodedProgram_eq (L := L) hgL]
    rfl
  rw [hset]
  exact h

end Cslib.HardnessEncoding
