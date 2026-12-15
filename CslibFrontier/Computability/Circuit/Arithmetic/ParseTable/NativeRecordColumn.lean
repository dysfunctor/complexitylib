/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeRecordPath
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeGraphColumn

/-!
# Completed native witnesses for both graph-column factors

The Section 19 column branches on a guessed row and exponent. Its coefficient witness
is a linker assignment and a completed execution of the native coefficient machine.
Its entry witness is a completed execution of the finite-field entry machine. Counting
these pairs of witnesses preserves the signed discrepancy supplied by the graph rows.
The coefficient width and clock hypotheses are uniform over the boxed exponents.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Sections 16 and 19][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.RecordWords.NativeVerifier

open FiniteField.Laurent
open Cslib.WordRAM Cslib.WordRAM.RegisterTrace.BinaryChoice

/-- A completed accepting coefficient branch is a linker assignment and one public slot
at every clock tick of the 105-register random coefficient program. -/
abbrev CompletedChoices {A : Type*} {s n p : ℕ} (w clock : ℕ)
    (words : A → Fin p → Fin n → Bool) (ν : Param (n * 2) s n →₀ ℕ) :=
  Σ a : A, CompletedEntryChoice w clock program (start (w := w) (k := 2 * n - 1) (words a) ν)

private theorem traceCount_true {s n p w k : ℕ} (clock : ℕ) (words : Fin p → Fin n → Bool)
    (ν : Param (n * 2) s n →₀ ℕ) :
    traceCount (w := w) (k := k) words ν clock true =
      completedEntryCount w clock program (start (w := w) (k := k) words ν) := by
  unfold traceCount completedEntryCount
  apply Finset.sum_congr rfl
  intro slot _
  cases replay w program clock slot (.running ⟨0, start (w := w) (k := k) words ν⟩) with
  | none => rfl
  | some y => cases y <;> simp [RandCfg.accepts, entryAccepted]

/-- Literal completed traces and the earlier typed coefficient witnesses have equal cardinality. -/
theorem card_completedChoices {A : Type*} [Fintype A] {w s n p : ℕ}
    (word : A → Fin p → Fin n → Bool) (ν : Param (n * 2) s n →₀ ℕ)
    (hm : n * 2 ≤ 2 ^ w) (hw : 1 < 2 ^ w) (hn : Fits w n) (hs : Fits w s)
    (hp : Fits w p) (hc : Fits w (space s n (2 * n - 1) p))
    (hstride : Fits w (6 * ((2 * n - 1) + 1)))
    (hq : ∀ a, Fits w (ν a)) (clock : ℕ) (ht : pathTicks w s n (2 * n - 1) p ≤ clock) :
    Nat.card (CompletedChoices w clock word ν) = (wiringRecords s word ν).card := by
  have h := coeff_eq_sum_completed word ν hm hw hn hs hp hc hstride hq clock ht
  rw [wiringPolynomial, coeff_contraction_eq_card_records] at h
  simp only [traceCount_true, ← card_completedEntryChoice, ← Nat.cast_sum] at h
  rw [CompletedChoices, Nat.card_sigma]
  exact_mod_cast h.symm

end Cslib.Circuits.Arithmetic.ParseTable.RecordWords.NativeVerifier

namespace Cslib.Circuits.Arithmetic.ParseTable
open CartierRow WordRAM RecordWords.NativeVerifier
section

variable {A β : Type*} [Fintype A] {n s h b Bmax processors : ℕ}
local notation "I" => Index (Param (n * 2) s n) β Bmax
local notation "L" => Fintype.card (Fin processors) * (2 * n - 1)

/-- The Section 19 guessed column with the coefficient branch implemented by the fixed
public-trace evaluator. The caller supplies the Cartier entry branch independently. -/
noncomputable abbrev NativeProcessorColumn (e : Param (n * 2) s n ≃ Fin h)
    (basisIndex : β ≃ Fin b) (bits : ℕ) (hH : 2 * Bmax < 2 ^ bits) (hb : b ≤ 2 ^ bits)
    (hL : L < 2 ^ bits) (w clock : ℕ) (word : I → A → Fin processors → Fin n → Bool)
    (E : (Param (n * 2) s n → Fin (L + 1)) → I → I → Type*) (H₀ H : I) :=
  letI := Classical.decEq {z : Fin (h + 2) → BitString bits // ValidIndexWords h b Bmax
    (fun j => (BitString.equivFin bits (z j)).val)}
  GuessedColumnChoices InDegree (indexBitsEquiv e basisIndex bits hH hb)
    (exponentBitsEquiv L bits hL) (fun i m => CompletedChoices w clock (word i) (codedExponent m))
    E H₀ H

/-- Substitution of completed coefficient traces preserves every binary column count. This
also applies when each Cartier entry witness is itself a completed native execution. -/
theorem card_nativeProcessorColumn (e : Param (n * 2) s n ≃ Fin h) (basisIndex : β ≃ Fin b)
    (bits : ℕ) (hH : 2 * Bmax < 2 ^ bits) (hb : b ≤ 2 ^ bits) (hL : L < 2 ^ bits)
    (w clock : ℕ) (hm : n * 2 ≤ 2 ^ w) (hw : 1 < 2 ^ w) (hn : Fits w n) (hs : Fits w s)
    (hp : Fits w processors) (hcap : Fits w (space s n (2 * n - 1) processors))
    (hstride : Fits w (6 * ((2 * n - 1) + 1))) (hdegree : Fits w L)
    (ht : pathTicks w s n (2 * n - 1) processors ≤ clock)
    (word : I → A → Fin processors → Fin n → Bool)
    (E : (Param (n * 2) s n → Fin (L + 1)) → I → I → Type*) (H₀ H : I) :
    Nat.card (NativeProcessorColumn e basisIndex bits hH hb hL w clock word E H₀ H) =
      Nat.card (BinaryProcessorColumn e basisIndex bits hH hb hL word E H₀ H) := by
  classical
  have eq (i : I) (m : Param (n * 2) s n → Fin (L + 1)) :
      CompletedChoices w clock (word i) (codedExponent m) ≃
        ↥(wiringRecords s (word i) (codedExponent m)) := by
    letI : Fintype (CompletedChoices w clock (word i) (codedExponent m)) := Fintype.ofFinite _
    apply Fintype.equivOfCardEq
    rw [← Nat.card_eq_fintype_card, Fintype.card_coe]
    exact card_completedChoices _ _ hm hw hn hs hp hcap hstride
      (fun a => by
        rw [codedExponent_apply]
        exact hdegree.of_le (Nat.le_of_lt_succ (m a).isLt)) clock ht
  apply Nat.card_congr
  apply Equiv.sumCongr (Equiv.refl _)
  apply Equiv.sigmaCongrRight
  intro row
  apply Equiv.sigmaCongrRight
  intro exp
  exact Equiv.prodCongr (eq _ _) (Equiv.refl _)

end

open Cslib.BitString Turing.MultiTapeTM Turing.MultiTapeTM.Universal.Signed FiniteField.Laurent

/-- The graph-row discrepancy holds with actual completed slot witnesses on both factors:
a generated raw coefficient parse and a native finite-field entry. The entry program and
its explicit advice bounds are common to all rows. -/
theorem exists_completed_factors_of_graph_rows :
    ∃ overhead C d : ℕ,
      ∀ {k A : Type} {processors : ℕ} [Field k] [Finite k] {p : ℕ} [Fact p.Prime]
        [CharP k p] [Algebra (ZMod p) k] [Fintype A]
        {n s h b c : ℕ} [Fintype (DegreeIndex (n * 2) n)]
        (B : Module.Basis (Fin b) (ZMod p) k) (eParam : Param (n * 2) s n ≃ Fin h)
        (axes : Option (Param (n * 2) s n) ≃ Fin c) (chart : Option (Param (n * 2) s n))
        (rows : Param (n * 2) s n → GraphCutAdvice (Param (n * 2) s n) k)
        (v : Param (n * 2) s n → k) (D base : ℕ),
        Nat.card k ≤ p * max D 1 →
        let g := fun i => (rows i).equation chart i (v i)
        HasSignedBinaryColumn.{0, 0} (Fin processors) B eParam (Equiv.refl _) g (2 * n) →
        let S := ∑ i, (g i).totalDegree
        let L := Fintype.card (Fin processors) * (2 * n - 1)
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
            ∀ (wordSize t : ℕ)
              (state : (Param (n * 2) s n → Fin (L + 1)) → J → J → Data r),
              Fits wordSize (start + span) → clock ≤ t →
              (∀ m i j, (state m i j).Bounded wordSize ∧
                addr.Ready (torusEntryAxis (k := k) (p := p) axes u S H w w i j (μ m))
                  (publicTorusEntryOfGuesses axes B u S H W w w B' i j (μ m)
                    (fun _ _ _ => false) code (fun _ => false)) b' (Nat.clog 2 p) (state m i j)) →
              n * 2 ≤ 2 ^ wordSize → 1 < 2 ^ wordSize →
              Fits wordSize n → Fits wordSize s →
              Fits wordSize processors → Fits wordSize (space s n (2 * n - 1) processors) →
              Fits wordSize (6 * (2 * n - 1 + 1)) → Fits wordSize L →
              pathTicks wordSize s n (2 * n - 1) processors ≤ t →
              ∀ word : J → A → Fin processors → Fin n → Bool, ∃ j : J,
                (signedContraction (word j) : ZMod p) ≠
                  (Nat.card (NativeProcessorColumn eParam (Equiv.refl _) w hH hb hL wordSize t word
                    (fun m i j => CompletedEntryChoice wordSize t program (state m i j)) H₀ j) :
                      ZMod p) := by
  obtain ⟨overhead, C, d, column⟩ := exists_completed_native_column_of_graph_rows
  refine ⟨overhead, C, d, ?_⟩
  intro k A processors _ _ p _ _ _ _ n s h b c _ B eParam axes chart rows v D base
    hgrid g hcol S L H J w K V μ addr start
  obtain ⟨u, b', B', code, hu, hb', hcode, H₀, hH, hb, hL, r, program, clock, span,
    hprog, hclock, hspan, run⟩ := column (A := A) B eParam axes chart rows v D base hgrid hcol
  refine ⟨u, b', B', code, hu, hb', hcode, H₀, hH, hb, hL, r, program, clock, span,
    hprog, hclock, hspan, ?_⟩
  intro wordSize t state hfit ht hready hm hw hn hs hp hcap hstride hdeg htime word
  obtain ⟨j, hj⟩ := (run wordSize t state hfit ht hready).2 word
  refine ⟨j, ?_⟩
  rw [card_nativeProcessorColumn _ _ _ hH hb hL _ _ hm hw hn hs hp hcap hstride hdeg htime]
  exact hj

end Cslib.Circuits.Arithmetic.ParseTable
