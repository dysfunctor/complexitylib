/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.ColumnResources
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.RawGraphEntry

/-!
# A signed column with executable raw entry guesses

One code word is fixed before the wiring is chosen. The public verifier can read
unrestricted binary torus and threshold guesses and reject malformed coordinates.
This realizes the entry factors in the Section 19 column of [OpenAI2026HamiltonianPermanent].
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable

open FiniteField.Laurent

open CartierRow MvPolynomial Turing.MultiTapeTM.Universal.Signed

/-- Binary advice length for the projected torus field circuit, including its outputs. -/
@[expose] noncomputable def graphTorusCodeBound (k : Type*) [Field k]
    (p : ℕ) [Fact p.Prime] [CharP k p]
    (u S n s h c b : ℕ) : ℕ :=
  let E := EvaluationField k p ((p ^ u - 1) * S)
  let W := Nat.clog 2 (Nat.card E)
  let m := n * 2
  let A := 2 + m + n * ((s + 1) * (2 * m + 3 * n * (s + 1) ^ 2)) + (3 * h + 12)
  let T := 6 + h * (A + 1) + (binaryPowerCircuit (1 : E) (p ^ u - 1)).size + (h + 1) * (4 * W + 4)
  let G := T * (b * (1 + 4 * b ^ 2))
  let X := Nat.clog 2 ((c * (W + 1) + 1) * b + G + 1)
  let P := Nat.clog 2 p + 2
  2 * (G * (2 * (2 * P + 1 + 2 * (2 * X + 1)) + 1)) + 1 + b * (2 * X + 1)

/-- The signed mismatch for compressed graph advice holds for the raw bit paths of the
native entry test. Its common code and auxiliary field apply to every wiring and every
entry in the same column. -/
theorem exists_raw_binary_column_of_graph_rows {k A Q : Type} [Field k] [Finite k]
    {p : ℕ} [Fact p.Prime] [CharP k p] [Algebra (ZMod p) k] [Fintype A] [Fintype Q]
    {n s h b c : ℕ} [Fintype (DegreeIndex (n * 2) n)]
    (B : Module.Basis (Fin b) (ZMod p) k) (eParam : Param (n * 2) s n ≃ Fin h)
    (axes : Option (Param (n * 2) s n) ≃ Fin c) (chart : Option (Param (n * 2) s n))
    (r : Param (n * 2) s n → GraphCutAdvice (Param (n * 2) s n) k)
    (v : Param (n * 2) s n → k) (D : ℕ) (hgrid : Nat.card k ≤ p * max D 1)
    (hcol : HasSignedBinaryColumn.{0, 0} Q B eParam (Equiv.refl _)
      (fun i => (r i).equation chart i (v i)) (2 * n)) :
    let g := fun i => (r i).equation chart i (v i)
    let S := ∑ i, (g i).totalDegree
    let L := Fintype.card Q * (2 * n - 1)
    let H := 4 * (L + S + 2)
    let J := Index (Param (n * 2) s n) (Fin b) H
    let w := Nat.clog 2 (max (2 * H + 1) b)
    let K := Nat.clog 2 p + Nat.clog 2 (max D 1)
    let V := K + (h + 1) * Nat.clog 2 (2 * n + 1) + Nat.clog 2 (max 1 ((h + 2) * H + S))
    ∃ (u b' : ℕ) (B' : Module.Basis (Fin b') (ZMod p) (EvaluationField k p ((p ^ u - 1) * S)))
      (code : List (ArithOp ℕ × List ℕ) × List ℕ),
      let E := EvaluationField k p ((p ^ u - 1) * S)
      let W := Nat.clog 2 (Nat.card E)
      (Circuit.encCode (ArithOp.encoding Turing.MultiTapeTM.encNat) code).length ≤
        graphTorusCodeBound k p u S n s h c b' ∧
      p ^ u ≤ 2 ^ V ∧ b' ≤ K + V + Nat.clog 2 (S + 1) ∧
      (∀ (i j : J) μ z guess,
        (rawTorusEntryOfIndices axes B u S H W B' i j μ z code guess).accepts =
          decide (guess < polynomialEntryThreshold B u S H g (fun l => (μ l : ℤ)) i j z)) ∧
      ∃ (H₀ : J) (hH : 2 * H < 2 ^ w) (hb : b ≤ 2 ^ w) (hL : L < 2 ^ w),
        ∀ word : J → A → Q → Fin n → Bool, ∃ j : J,
          (signedContraction (word j) : ZMod p) ≠
            (Nat.card (BinaryProcessorColumn eParam (Equiv.refl _) w hH hb hL word
              (fun m i j => {x : (Option (Param (n * 2) s n) → Fin b' →
                BitString (Nat.clog 2 p)) × BitString (Nat.clog 2 p) //
                (rawTorusEntryOfGuesses axes B u S H W B' i j
                  (fun l => l.elim 0 (fun z => (m z).val)) x.1 code x.2).accepts = true}) H₀ j) :
              ZMod p) := by
  classical
  intro g S L H J w K V
  obtain ⟨u, b', B', hu, _, hb', _, H₀, hH, hb, hL, hd⟩ :=
    exists_binary_local_column_of_grid (A := A) B eParam (Equiv.refl _) g D (2 * n) hgrid hcol
  let E := EvaluationField k p ((p ^ u - 1) * S)
  let W := Nat.clog 2 (Nat.card E)
  have hW : Nat.card Eˣ < 2 ^ W := by
    rw [Nat.card_units]
    exact (Nat.sub_lt (Finite.card_pos (α := E)) (by decide)).trans_le
      (Nat.le_pow_clog Nat.one_lt_two _)
  obtain ⟨M, hM, code, hcode, hc⟩ :=
    exists_raw_graph_torus_entry_code axes B u S H W r chart v B' hW
  have heParam : Fintype.card (Param (n * 2) s n) = h :=
    (Fintype.card_congr eParam).trans (Fintype.card_fin h)
  simp only [heParam] at hM
  refine ⟨u, b', B', code, ?_, hu, hb', hc, H₀, hH, hb, hL, fun word => ?_⟩
  · apply hcode.trans
    dsimp [graphTorusCodeBound]
    gcongr
  obtain ⟨j, hj⟩ := hd word
  refine ⟨j, ?_⟩
  let := Classical.decEq {bits : Fin (h + 2) → BitString w //
    ValidIndexWords h b H (fun t => (BitString.equivFin w (bits t)).val)}
  let μ (m : Param (n * 2) s n → Fin (L + 1)) (t : Option (Param (n * 2) s n)) :=
    t.elim 0 fun z => (m z).val
  have he (m : Param (n * 2) s n → Fin (L + 1)) :
      (fun t => (μ m t : ℤ)) = ambientExponent m := by
    funext t
    exact intCast_indexExponent m t
  have hc' := card_guessedColumnChoices_congr_entries
    (indexBitsEquiv eParam (Equiv.refl _) w hH hb) (exponentBitsEquiv L w hL)
    (fun i m => ↥(wiringRecords s (word i) (codedExponent m)))
    (fun m i j => rawTorusEntryChoicesEquiv axes B u S H W B' g i j (μ m)
      code (hc i j (μ m))) H₀ j
  simp only [he] at hc'
  exact fun h => hj (h.trans (congrArg (fun t : ℕ => (t : ZMod p)) hc'))

end Cslib.Circuits.Arithmetic.ParseTable
