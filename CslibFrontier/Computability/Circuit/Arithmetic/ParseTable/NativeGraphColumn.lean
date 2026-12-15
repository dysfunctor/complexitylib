/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeEntryFactor

/-!
# The fixed native entry factor of the graph column

The common raw field circuit is compiled before choosing any row, destination,
or monomial. For a caller that has installed the boxed indices and monomial
in the packed interval, the completed public slot traces are the entry factor
of the signed graph column.
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable

open FiniteField.Laurent

open Cslib.BitString Cslib.WordRAM CartierRow Turing.MultiTapeTM Turing.MultiTapeTM.Universal.Signed

/-- The boxed words supplied by a caller of the packed native entry routine. -/
@[expose] def TorusEntryAddresses.Ready {c I M A r : ℕ} (addr : TorusEntryAddresses c I M A)
    (axis : Fin c → PublicTorusAxis) (fixed : PublicTorusEntry) (b k : ℕ) (x : Data r) : Prop :=
  ∃ read : ℕ → Bool, addr.Reads axis fixed read ∧
    ∀ z, GuessFrame.Pin.read z ∈ (addr.layout axis b k).nativePins fixed torusReadOrDraw →
      x.mem z = (read z).toNat

/-- Compressed graph rows give one clocked native program for every entry in the
Section 19 column. Replacing each raw entry guess by its completed public slot
trace preserves the signed discrepancy and charges the explicitly bounded advice. -/
theorem exists_completed_native_column_of_graph_rows :
    ∃ overhead C d : ℕ,
      ∀ {k A Q : Type} [Field k] [Finite k] {p : ℕ} [Fact p.Prime]
        [CharP k p] [Algebra (ZMod p) k] [Fintype A] [Fintype Q]
        {n s h b c : ℕ} [Fintype (DegreeIndex (n * 2) n)]
        (B : Module.Basis (Fin b) (ZMod p) k) (eParam : Param (n * 2) s n ≃ Fin h)
        (axes : Option (Param (n * 2) s n) ≃ Fin c) (chart : Option (Param (n * 2) s n))
        (rows : Param (n * 2) s n → GraphCutAdvice (Param (n * 2) s n) k)
        (v : Param (n * 2) s n → k) (D base : ℕ),
        Nat.card k ≤ p * max D 1 →
        let g := fun i => (rows i).equation chart i (v i)
        HasSignedBinaryColumn.{0, 0} Q B eParam (Equiv.refl _) g (2 * n) →
        let S := ∑ i, (g i).totalDegree
        let L := Fintype.card Q * (2 * n - 1)
        let H := 4 * (L + S + 2)
        let J := Index (Param (n * 2) s n) (Fin b) H
        let w := Nat.clog 2 (max (2 * H + 1) b)
        let K := Nat.clog 2 p + Nat.clog 2 (max D 1)
        let V := K + (h + 1) * Nat.clog 2 (2 * n + 1) + Nat.clog 2 (max 1 ((h + 2) * H + S))
        let μ (m : Param (n * 2) s n → Fin (L + 1)) (l : Option (Param (n * 2) s n)) :=
          l.elim 0 (fun z => (m z).val)
        let addr := TorusEntryAddresses.packed c w w (Nat.clog 2 b) base
        let start := base + 2 * Nat.clog 2 b + c * (2 * w + w)
        ∃ (u b' : ℕ) (B' : Module.Basis (Fin b') (ZMod p) (EvaluationField k p ((p ^ u - 1) * S)))
          (code : List (ArithOp ℕ × List ℕ) × List ℕ),
          let q := p ^ u
          let E := EvaluationField k p ((q - 1) * S)
          let W := Nat.clog 2 (Nat.card E)
          let box := 13 * (Nat.clog 2 (q + (q - 1) * S + Nat.card Eˣ + 2 * H + L) + 1) + 6
          let codeBound := graphTorusCodeBound k p u S n s h c b'
          let frameBound := torusEntryFrameBound p b b' c W w w box codeBound
          q ≤ 2 ^ V ∧ b' ≤ K + V + Nat.clog 2 (S + 1) ∧
          (Circuit.encCode (ArithOp.encoding encNat) code).length ≤ codeBound ∧
          ∃ (H₀ : J) (hH : 2 * H < 2 ^ w) (hb : b ≤ 2 ^ w) (hL : L < 2 ^ w)
            (r : ℕ) (program : WordRAM.Program .exact r) (clock span : ℕ),
            program.length ≤ overhead + 4 * frameBound ∧ clock ≤ C * (frameBound + 1) ^ d ∧
            span ≤ C * (frameBound + 1) ^ d ∧
            ∀ (wordSize t : ℕ) (state : (Param (n * 2) s n → Fin (L + 1)) → J → J → Data r),
              Fits wordSize (start + span) → clock ≤ t →
              (∀ m i j, (state m i j).Bounded wordSize ∧
                addr.Ready (torusEntryAxis (k := k) (p := p) axes u S H w w i j (μ m))
                  (publicTorusEntryOfGuesses axes B u S H W w w B' i j (μ m)
                    (fun _ _ _ => false) code (fun _ => false)) b' (Nat.clog 2 p) (state m i j)) →
              (∀ m i j, Nat.card (CompletedEntryChoice wordSize t program (state m i j)) =
                Nat.card (BinaryPolynomialEntryChoices B u S H B' g (fun l => (μ m l : ℤ)) i j)) ∧
              ∀ word : J → A → Q → Fin n → Bool, ∃ j : J,
                (signedContraction (word j) : ZMod p) ≠
                  (Nat.card (BinaryProcessorColumn eParam (Equiv.refl _) w hH hb hL word
                    (fun m i j => CompletedEntryChoice wordSize t program (state m i j)) H₀ j) :
                      ZMod p) := by
  obtain ⟨overhead, C, d, hFixed⟩ := exists_fixed_completed_torusEntry
  refine ⟨overhead, C, d, ?_⟩
  intro k A Q _ _ p _ _ _ _ _ n s h b c _ B eParam axes chart rows v D base hgrid g hcol
    S L H J w K V μ addr start
  obtain ⟨u, b', B', code, hcode, hu, hb', hCompare, H₀, hH, hb, hL, hDiff⟩ :=
    exists_raw_binary_column_of_graph_rows (A := A) B eParam axes chart rows v D hgrid hcol
  let q := p ^ u
  let E := EvaluationField k p ((q - 1) * S)
  let W := Nat.clog 2 (Nat.card E)
  let box := 13 * (Nat.clog 2 (q + (q - 1) * S + Nat.card Eˣ + 2 * H + L) + 1) + 6
  let codeBound := graphTorusCodeBound k p u S n s h c b'
  let frameBound := torusEntryFrameBound p b b' c W w w box codeBound
  let actualBound := torusEntryFrameBound p b b' c W w w box
    (Circuit.encCode (ArithOp.encoding encNat) code).length
  have hFrame : actualBound ≤ frameBound := by
    change _ ≤ torusEntryFrameBound p b b' c W w w box codeBound
    have hc : (Circuit.encCode (ArithOp.encoding encNat) code).length ≤ codeBound := hcode
    simp only [actualBound, torusEntryFrameBound]
    omega
  obtain ⟨r, program, clock, span, hProg, hClock, hSpan, hCount⟩ :=
    hFixed axes B u S H W w w L base B' g H₀ code hH hL hCompare
  have hTime : C * (actualBound + 1) ^ d ≤ C * (frameBound + 1) ^ d :=
    Nat.mul_le_mul_left C (Nat.pow_le_pow_left (Nat.succ_le_succ hFrame) d)
  have hProg' : program.length ≤ overhead + 4 * frameBound := by
    have hp : program.length ≤ overhead + 4 * actualBound := hProg
    omega
  refine ⟨u, b', B', code, hu, hb', hcode, H₀, hH, hb, hL, r, program, clock, span,
    hProg', hClock.trans hTime, hSpan.trans hTime, ?_⟩
  intro wordSize t state hFit hT hState
  have hLocal (m : Param (n * 2) s n → Fin (L + 1)) (i j : J) :
      Nat.card (CompletedEntryChoice wordSize t program (state m i j)) =
        Nat.card (BinaryPolynomialEntryChoices B u S H B' g (fun l => (μ m l : ℤ)) i j) := by
    have hμ (l) : μ m l ≤ L := by
      cases l with
      | none => exact Nat.zero_le _
      | some z => exact Nat.le_of_lt_succ (m z).isLt
    obtain ⟨hx, read, hRead, hMem⟩ := hState m i j
    exact hCount i j (μ m) read wordSize t (state m i j) hμ hRead hx hFit hT hMem
  refine ⟨hLocal, ?_⟩
  intro word
  obtain ⟨j, hj⟩ := hDiff word
  refine ⟨j, ?_⟩
  classical
  let := Classical.decEq {bits : Fin (h + 2) → BitString w //
    ValidIndexWords h b H (fun t => (BitString.equivFin w (bits t)).val)}
  let Raw (m : Param (n * 2) s n → Fin (L + 1)) (i j : J) :=
    {bits : (Option (Param (n * 2) s n) → Fin b' → BitString (Nat.clog 2 p)) ×
      BitString (Nat.clog 2 p) //
      (rawTorusEntryOfGuesses axes B u S H W B' i j (μ m) bits.1 code bits.2).accepts = true}
  have hEquiv (m) (i j : J) :
      Raw m i j ≃ CompletedEntryChoice wordSize t program (state m i j) := by
    let : Fintype (Raw m i j) := Fintype.ofFinite _
    apply Fintype.equivOfCardEq
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hLocal m i j]
    exact Nat.card_congr (rawTorusEntryChoicesEquiv axes B u S H W B' g i j (μ m)
      code (hCompare i j (μ m)))
  have he := card_guessedColumnChoices_congr_entries
    (indexBitsEquiv eParam (Equiv.refl _) w hH hb) (exponentBitsEquiv L w hL)
    (fun i m => ↥(wiringRecords s (word i) (codedExponent m))) hEquiv H₀ j
  intro h
  exact hj (h.trans (congrArg (fun count : ℕ => (count : ZMod p)) he).symm)

end Cslib.Circuits.Arithmetic.ParseTable

end
