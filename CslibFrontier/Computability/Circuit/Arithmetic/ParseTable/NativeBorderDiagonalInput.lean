/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeDiagonalInput
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.RecordAddresses
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeDiagonalInput
import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeLinkedClock
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure

/-! # Literal diagonal verifier inputs at the border dimensions -/

public noncomputable section

namespace Cslib.Circuits.Arithmetic.ParseTable.NativeBoundary

open FiniteField.Laurent

open WordRAM WordRAM.RegisterTrace WordRAM.RegisterTrace.Compiler Jobs
open CartierRow RecordWords RecordWords.NativeLinked Filter Real
open Turing.MultiTapeTM Turing.MultiTapeTM.Universal.Signed

attribute [local instance] degreeIndexFintype

/-- Count the fixed verifier, normalized headers, public dimensions, both box indices,
and the actual cut and arithmetic data. Extra typed verifier words use their own budget. -/
def diagonalVerifierBudget (length : ℕ) (extra : ℕ → ℕ) (M : ℕ) : ℕ :=
  5 * length + 15 + 2 * columnParameterBudget M + columnAdviceBudget M + extra M

theorem polynomiallyBounded_diagonalVerifierBudget (length : ℕ) {extra : ℕ → ℕ}
    (hExtra : PolynomiallyBounded extra) :
    PolynomiallyBounded (diagonalVerifierBudget length extra) := by
  unfold diagonalVerifierBudget
  fun_prop

/-- The verifier's stored instruction list, public size fields, extra words,
distinguished index, and effective graph advice. The generated initial advice writes
are outside the description that they install. -/
def diagonalStore {r v h a H : ℕ} {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F]
    {p₀ : ℕ} [Fact p₀.Prime] [Algebra (ZMod p₀) F] (n R s L : ℕ)
    (program : List (Instruction .exact r))
    (words : List (Fin (2 ^ v))) (param : ι ≃ Fin h) (seed : Index ι (Fin a) H)
    (B : Module.Basis (Fin a) (ZMod p₀) F) (e : GraphEvaluatorAdvice ι F) : Stored r v :=
  let seedWords := List.ofFn (indexWords param (Equiv.refl _) seed)
  let fixed := [n, R, s, v, H, a, L, words.length] ++ (words.map Fin.val ++ seedWords)
  (⟨program, [], fixed⟩ : Stored r v).appendColumnAdvice B e

/-- The diagonal description stores its words, seed and graph advice after an eight-word
header following the program. -/
theorem diagonalStore_split {r v h a H : ℕ} {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F]
    {p₀ : ℕ} [Fact p₀.Prime] [Algebra (ZMod p₀) F] (n R s L : ℕ)
    (program : List (Instruction .exact r))
    (words : List (Fin (2 ^ v))) (param : ι ≃ Fin h) (seed : Index ι (Fin a) H)
    (B : Module.Basis (Fin a) (ZMod p₀) F) (e : GraphEvaluatorAdvice ι F) :
    ∃ front : List ℕ, front.length = 3 + 4 * program.length + 8 ∧
      (diagonalStore n R s L program words param seed B e).serialize =
        front ++ (words.map Fin.val ++
          (List.ofFn (indexWords param (Equiv.refl _) seed) ++ graphColumnAdviceWords B e)) := by
  obtain ⟨front, size, split⟩ :=
    (diagonalStore n R s L program words param seed B e).serialize_split
  refine ⟨front ++ [n, R, s, v, H, a, L, words.length], ?_, ?_⟩
  · rw [List.length_append, size]
    rfl
  · rw [split]
    simp only [diagonalStore, Stored.appendColumnAdvice, List.append_assoc]

private theorem diagonalStore_inputs
    {r v h a H M n R s L : ℕ} {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F]
    {p₀ : ℕ} [Fact p₀.Prime] [Algebra (ZMod p₀) F]
    (program : List (Instruction .exact r)) (extra : ℕ → ℕ) (words : List (Fin (2 ^ v)))
    (param : ι ≃ Fin h) (seed : Index ι (Fin a) H)
    (B : Module.Basis (Fin a) (ZMod p₀) F) (e : GraphEvaluatorAdvice ι F)
    (hWords : words.length ≤ extra M) (hParam : h ≤ columnParameterBudget M)
    (hGraph : (graphColumnAdviceWords B e).length ≤ columnAdviceBudget M)
    (hBudget : 10 * diagonalVerifierBudget program.length extra M ≤ R)
    (hSizes : ∀ x ∈ [n, R, s, v, H, a, L], Fits v x)
    (hOp : Fits v (fixedVerifierOperandBound program)) (hSmall : 5 ≤ v)
    (hH : 2 * H < 2 ^ v) (hA : a ≤ 2 ^ v) :
    let store := diagonalStore n R s L program words param seed B e
    store.program.length + store.advice.length + store.fixed.length ≤
      diagonalVerifierBudget program.length extra M ∧
    ∀ target : Index ι (Fin a) H,
      let input := description store param target
      ∃ advice : List (Fin (2 ^ (v + 1)) × Fin (2 ^ v)),
        advice.length = input.length ∧
        program.length + advice.length ≤ diagonalVerifierBudget program.length extra M ∧
        10 * advice.length ≤ R ∧
        (∀ i ∈ advice, Fits v i.1.val) ∧
        (∀ x ∈ input, Fits v x) ∧
        advice.map (·.1.val) = List.range advice.length ∧
        advice.map (·.2.val) = input ∧
        Probe.adviceMemory advice = fun i => input[i]?.getD 0 := by
  intro store
  let budget := diagonalVerifierBudget program.length extra M
  let seedWords := List.ofFn (indexWords param (Equiv.refl _) seed)
  let fixed := [n, R, s, v, H, a, L, words.length] ++ (words.map Fin.val ++ seedWords)
  have hFixedLength : store.fixed.length = 8 + words.length + (h + 2) +
      (graphColumnAdviceWords B e).length := by
    change (fixed ++ graphColumnAdviceWords B e).length = _
    simp only [fixed, seedWords, List.length_append, List.length_cons, List.length_nil,
      List.length_map, List.length_ofFn]
    omega
  have hStoreLen : store.serialize.length = 3 + 4 * program.length + store.fixed.length := by
    rw [store.serialize_length]
    change 3 + 4 * program.length + 2 * 0 + store.fixed.length = _
    simp only [Nat.mul_zero, Nat.add_zero]
  have hCharge : program.length + (store.serialize.length + (h + 2)) ≤ budget := by
    unfold budget diagonalVerifierBudget
    omega
  have hRfit : Fits v R := hSizes R (by simp)
  have hStoreFit : Fits v store.serialize.length := hRfit.of_le (by omega)
  have hOne : Fits v 1 :=
    (by decide : 1 < 2 ^ 5).trans_le (Nat.pow_le_pow_right (by decide) hSmall)
  have hf : ∀ x ∈ store.fixed, Fits v x := by
    change ∀ x ∈ fixed ++ graphColumnAdviceWords B e, Fits v x
    rw [List.forall_mem_append]
    refine ⟨?_, graphColumnAdviceWords_fits B e (hRfit.of_le (by omega)) hOne⟩
    simp only [fixed, seedWords, List.forall_mem_append, List.forall_mem_map,
      List.forall_mem_ofFn_iff]
    refine ⟨?_, fun i _ => i.isLt, indexWords_fits param (Equiv.refl _) seed v hH hA⟩
    have hWordsFit : Fits v words.length := hRfit.of_le (by omega)
    exact List.forall_mem_append.mpr ⟨hSizes, List.forall_mem_singleton.mpr hWordsFit⟩
  refine ⟨?_, ?_⟩
  · change program.length + 0 + store.fixed.length ≤ budget
    omega
  · intro target input
    have hInputLength : input.length = store.serialize.length + (h + 2) := by
      simp only [input, description, List.length_append, List.length_ofFn]
    have hLen : Fits v (0 + input.length) := hRfit.of_le (by omega)
    have hIn : ∀ x ∈ input, Fits v x := by
      apply Stored.description_fits store param target hStoreFit hSmall hOp _ hf hH hA
      change ∀ x ∈ ([] : List (Fin (2 ^ (v + 1)) × Fin (2 ^ v))), Fits v x.1.val
      simp
    let advice := contiguousAdvice v 0 input hLen hIn
    have haLen : advice.length = input.length := contiguousAdvice_length ..
    refine ⟨advice, haLen, by omega, by omega, ?_, hIn, ?_, ?_, ?_⟩
    · exact contiguousAdvice_addresses v 0 input hLen hIn
    · rw [haLen]
      apply List.ext_getElem <;> simp [advice, contiguousAdvice]
    · unfold advice contiguousAdvice
      rw [List.map_ofFn]
      exact List.ofFn_get input
    · exact (contiguousAdvice_memory v 0 input hLen hIn).trans (by simp)

/-- The signed disagreement at a specified seed of the actual column. -/
abbrev diagonalSeedDisagreement {q : ℕ} [Fact q.Prime] {k : Type} [Field k] [Finite k] [CharP k q]
    [Algebra (ZMod q) k] {n s h a R : ℕ}
    (B : Module.Basis (Fin a) (ZMod q) k) (param : Param (n * 2) s n ≃ Fin h)
    (g : Param (n * 2) s n → MvPolynomial (Option (Param (n * 2) s n)) k) (u : ℕ)
    (seed : Index (Param (n * 2) s n) (Fin a)
      (4 * (Fintype.card (Fin R) * (2 * n - 1) + (∑ i, (g i).totalDegree) + 2))) : Prop :=
  let S := ∑ i, (g i).totalDegree
  let G := polynomialAmbient (∏ i, g i)
  let L := Fintype.card (Fin R) * (2 * n - 1)
  let H := 4 * (L + S + 2)
  let J := Index (Param (n * 2) s n) (Fin a) H
  let w := Nat.clog 2 (max (2 * H + 1) a)
  ∃ (hH : 2 * H < 2 ^ w) (ha : a ≤ 2 ^ w) (hL : L < 2 ^ w),
    ∀ {A : J → Type} [∀ i, Fintype (A i)]
      (word : (i : J) → A i → Fin R → Fin n → Bool), ∃ j : J,
      (signedContraction (word j) : ZMod q) ≠
        (Nat.card (BinaryProcessorColumn param (Equiv.refl _) w hH ha hL word
          (fun m => MatrixEntryChoices B u S H G (ambientExponent m)) seed j) : ZMod q)

/-- The signed column at the actual reservation (R) supplies the distinguished
seed in the normalized fixed input. The verifier is fixed before the input length.
The prime may be chosen afterwards, subject to the common bit budget. The graph's
chronological advice writes initialize the public description from zero. The bounds
and the order of the writes refer to the same graph advice and seed. -/
theorem eventually_border_diagonalVerifier_inputs {σ ρ : ℝ} (hσ : 0 < σ) (hσρ : σ < ρ)
    (hρ : ρ ≤ 1)
    {r : ℕ} (program : List (Instruction .exact r)) (extra : ℕ → ℕ)
    (hExtra : PolynomiallyBounded extra) :
    ∀ᶠ n : ℕ in atTop,
      let R : ℕ := 2 ^ ⌈(n : ℝ) ^ ρ⌉₊
      let V := ⌈20 * logb 2 ((n : ℝ) * R)⌉₊
      let s := ⌊(2 : ℝ) ^ ((n : ℝ) ^ σ)⌋₊
      let M := s + n + V
      let h := counterSpan (n * 2) s n
      let param := counterIndex (n * 2) s n
      4096 ≤ n ∧ r ≤ V ∧ 40 ≤ V ∧
      (∀ pc : ℕ, let f := fields program[pc]?
        Fits V f.a ∧ Fits V f.b ∧ Fits V f.c) ∧
      (∀ {p₀ : ℕ} [Fact p₀.Prime], Nat.clog 2 p₀ ≤ columnPrimeBits M →
      HasEffectiveGraphColumn.{0} (Fin R) param p₀ →
      let F := graphAdviceField p₀ (n * 2) s n
      let B := Module.finBasis (ZMod p₀) F
      let a := Module.finrank (ZMod p₀) F
      ∃ e : GraphEvaluatorAdvice (Param (n * 2) s n) F,
        let g := e.equations
        let S := ∑ i, (g i).totalDegree
        let L := Fintype.card (Fin R) * (2 * n - 1)
        let H := 4 * (L + S + 2)
        ∃ (u : ℕ) (seed : Index (Param (n * 2) s n) (Fin a) H),
          p₀ ^ u ≤ Nat.card F * max 1 ((2 * n + 1) ^ (h + 1) * ((h + 2) * H + S)) ∧
          diagonalSeedDisagreement B param g u seed ∧
          S ≤ h * (2 * n) ∧ Nat.card F ≤ p₀ * max (graphAdviceFieldBudget (n * 2) s n) 1 ∧
          a ≤ columnGridWidth M ∧
          (graphColumnAdviceWords B e).length ≤ columnAdviceBudget M ∧
          2 * H < 2 ^ V ∧ a ≤ 2 ^ V ∧ L < 2 ^ V ∧
          ∀ words : List (Fin (2 ^ V)), words.length ≤ extra M →
            let store := diagonalStore n R s L program words param seed B e
            store.program.length + store.advice.length + store.fixed.length ≤
              diagonalVerifierBudget program.length extra M ∧
            ∀ target : Index (Param (n * 2) s n) (Fin a) H,
              let input := description store param target
              ∃ advice : List (Fin (2 ^ (V + 1)) × Fin (2 ^ V)),
                advice.length = input.length ∧
                program.length + advice.length ≤ diagonalVerifierBudget program.length extra M ∧
                10 * advice.length ≤ R ∧
                (∀ i ∈ advice, Fits V i.1.val) ∧
                (∀ x ∈ input, Fits V x) ∧
                advice.map (·.1.val) = List.range advice.length ∧
                advice.map (·.2.val) = input ∧
                Probe.adviceMemory advice = fun i => input[i]?.getD 0) := by
  let budget := diagonalVerifierBudget program.length extra
  let space (m : ℕ) :=
    m + (columnParameterBudget m * (2 * m) + columnGridWidth m) + budget m
  let threshold := 4096 + 2 ^ r + fixedVerifierOperandBound program
  have hBudget : PolynomiallyBounded budget :=
    polynomiallyBounded_diagonalVerifierBudget program.length hExtra
  have hSpace : PolynomiallyBounded space := by
    unfold space
    fun_prop
  filter_upwards [eventually_border_resource_le hσ hσρ
    (polynomiallyBounded_border_wordWidth hρ) hSpace 10,
    eventually_ge_atTop threshold] with n hResource hnThreshold
  let R : ℕ := 2 ^ ⌈(n : ℝ) ^ ρ⌉₊
  let V := ⌈20 * logb 2 ((n : ℝ) * R)⌉₊
  let s := ⌊(2 : ℝ) ^ ((n : ℝ) ^ σ)⌋₊
  let M := s + n + V
  let X := n * R
  let param := counterIndex (n * 2) s n
  let h := counterSpan (n * 2) s n
  let V' := ⌈20 * logb 2 ((n : ℝ) * (2 : ℝ) ^ ⌈(n : ℝ) ^ ρ⌉₊)⌉₊
  have hV' : V' = V := by
    unfold V' V R
    push_cast
    rfl
  change 10 * space (s + n + V') ≤ R at hResource
  rw [hV'] at hResource
  change 10 * space M ≤ R at hResource
  have hn : 4096 ≤ n := (Nat.le_add_right ..).trans ((Nat.le_add_right ..).trans hnThreshold)
  have hnM : n ≤ M := by dsimp only [M]; omega
  have hsM : s ≤ M := by dsimp only [M]; omega
  have hRM : M ≤ R := by unfold space at hResource; omega
  have hnX : n ≤ X := Nat.le_mul_of_pos_right n (by dsimp only [R]; positivity)
  have hRX : R ≤ X := Nat.le_mul_of_pos_left R (by omega)
  have hX := hn.trans hnX
  obtain ⟨hWord, _, _, hBits⟩ := NativeVerifier.border_word_estimates hX
  have hXL := Nat.le_self_pow (by decide : 2 ≠ 0) (n * R)
  have hRoom : Fits V (32 * X) := hBits.of_le (by omega)
  have hXfit : Fits V X := hRoom.of_le (by omega)
  have hRfit : Fits V R := hXfit.of_le hRX
  have hOp : Fits V (fixedVerifierOperandBound program) :=
    hXfit.of_le ((Nat.le_add_left ..).trans (hnThreshold.trans hnX))
  have hFields := fixedVerifier_fields_fit program hOp
  have hr : r ≤ V := by
    have hi : 2 ^ r ≤ n := (Nat.le_add_left ..).trans ((Nat.le_add_right ..).trans hnThreshold)
    exact (Nat.pow_le_pow_iff_right Nat.one_lt_two).mp (hXfit.of_le (hi.trans hnX)).le
  refine ⟨hn, hr, hWord, hFields, ?_⟩
  intro p₀ _ hprime eff
  obtain ⟨e, he, hDegree, hGrid, hDim, hAdvice⟩ :=
    eff.exists_signedColumnAdvice (by omega) hnM hsM
      ((Nat.clog_le_iff_le_pow Nat.one_lt_two).mp hprime)
  let F := graphAdviceField p₀ (n * 2) s n
  let B := Module.finBasis (ZMod p₀) F
  let a := Module.finrank (ZMod p₀) F
  let g := e.equations
  let S := ∑ i, (g i).totalDegree
  let L := Fintype.card (Fin R) * (2 * n - 1)
  let H := 4 * (L + S + 2)
  have hParam : h ≤ columnParameterBudget M := by
    have hCard := (Fintype.card_congr param).trans (Fintype.card_fin h)
    exact hCard ▸ card_signedColumnParam_le hnM hsM
  have hS : S ≤ R := by
    change S ≤ h * (2 * n) at hDegree
    have h := Nat.mul_le_mul hParam (Nat.mul_le_mul_left 2 hnM)
    unfold space at hResource
    omega
  have ha : a ≤ R := by
    change a ≤ columnGridWidth M at hDim
    unfold space at hResource
    omega
  have hL : L ≤ 2 * X := by
    unfold L X
    rw [Fintype.card_fin]
    calc
      _ ≤ R * (2 * n) := Nat.mul_le_mul_left R (Nat.sub_le _ _)
      _ = _ := by ring
  have hH : 2 * H ≤ 32 * X := by unfold H; omega
  have hHfit := hRoom.of_le hH
  have haFit := hRfit.of_le ha
  have hLfit : Fits V L := hRoom.of_le (by omega)
  obtain ⟨u, hu, seed, hH₀, ha₀, hL₀, hDisagree⟩ := he
  refine ⟨e, u, seed, hu, ⟨hH₀, ha₀, hL₀, hDisagree⟩, hDegree, hGrid, hDim, hAdvice,
    hHfit, haFit.le, hLfit, ?_⟩
  intro words hwords
  have hAll : 10 * budget M ≤ R := by unfold space at hResource; omega
  have hSizes : ∀ x ∈ [n, R, s, V, H, a, L], Fits V x := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hXfit.of_le hnX
    · exact hRfit
    · exact hRfit.of_le (hsM.trans hRM)
    · exact hRfit.of_le (show V ≤ R from (show V ≤ M by dsimp only [M]; omega).trans hRM)
    · exact hRoom.of_le (by omega)
    · exact haFit
    · exact hLfit
  have hSmall : 5 ≤ V := (by decide : 5 ≤ 40).trans hWord
  exact diagonalStore_inputs (v := V) program extra words param seed B e hwords hParam hAdvice hAll
    hSizes hOp hSmall hHfit haFit.le

/-- Compile the entry test at a prescribed Frobenius exponent. This keeps the exponent
and graph of the diagonal seed while supplying the dimension and code bounds used to budget
the Cartier stage. The same circuit handles every row, target, exponent vector and guess. -/
theorem exists_diagonal_entry_code {F : Type} [Field F] [Finite F]
    {p : ℕ} [Fact p.Prime] [CharP F p] [Algebra (ZMod p) F] {n s h a D u S H : ℕ}
    (param : Param (n * 2) s n ≃ Fin h) (B : Module.Basis (Fin a) (ZMod p) F)
    (e : GraphEvaluatorAdvice (Param (n * 2) s n) F)
    (hgrid : Nat.card F ≤ p * max D 1)
    (hu : p ^ u ≤ Nat.card F * max 1 ((2 * n + 1) ^ (h + 1) * ((h + 2) * H + S))) :
    let K := Nat.clog 2 p + Nat.clog 2 (max D 1)
    let V := K + (h + 1) * Nat.clog 2 (2 * n + 1) + Nat.clog 2 (max 1 ((h + 2) * H + S))
    let E := EvaluationField F p ((p ^ u - 1) * S)
    let W := Nat.clog 2 (Nat.card E)
    let g := e.equations
    ∃ (axes : Option (Param (n * 2) s n) ≃ Fin (h + 1))
      (b : ℕ) (V' : Module.Basis (Fin b) (ZMod p) E)
      (code : List (ArithOp ℕ × List ℕ) × List ℕ),
      p ^ u ≤ 2 ^ V ∧ b ≤ K + V + Nat.clog 2 (S + 1) ∧
      W ≤ K + V + Nat.clog 2 (S + 1) ∧
      (Circuit.encCode (ArithOp.encoding Turing.MultiTapeTM.encNat) code).length ≤
        graphTorusCodeBound F p u S n s h (h + 1) b ∧
      ∀ (i j : Index (Param (n * 2) s n) (Fin a) H) μ z guess,
        (rawTorusEntryOfIndices axes B u S H W V' i j μ z code guess).accepts =
          decide (guess < polynomialEntryThreshold B u S H g (fun l => (μ l : ℤ)) i j z) := by
  intro K V E W g
  obtain ⟨_, hV, hC, _⟩ := column_grid_power_widths D h (2 * n) H S u hgrid hu
  let : Module.Finite (ZMod p) E := Module.Finite.of_finite
  let b := Module.finrank (ZMod p) E
  let V' := Module.finBasis (ZMod p) E
  have he : Nat.card E = p ^ b := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod p),
      Nat.card_eq_fintype_card (α := ZMod p), ZMod.card]
  have hb : b ≤ K + V + Nat.clog 2 (S + 1) := (Nat.pow_le_pow_iff_right Nat.one_lt_two).mp <|
    (Nat.pow_le_pow_left (Fact.out : p.Prime).two_le b).trans (he ▸ hC)
  have hW : Nat.card Eˣ < 2 ^ W := by
    rw [Nat.card_units]
    exact (Nat.sub_lt (Finite.card_pos (α := E)) (by decide)).trans_le
      (Nat.le_pow_clog Nat.one_lt_two _)
  let axes := (Equiv.optionCongr param).trans (finSuccEquiv h).symm
  obtain ⟨M, hM, code, hcode, hc⟩ :=
    exists_raw_graph_torus_entry_code axes B u S H W e.rows e.chart e.displacement V' hW
  have hcard := (Fintype.card_congr param).trans (Fintype.card_fin h)
  simp only [hcard] at hM
  refine ⟨axes, b, V', code, hV, hb, (Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr hC,
    hcode.trans ?_, hc⟩
  dsimp [graphTorusCodeBound]
  gcongr

end Cslib.Circuits.Arithmetic.ParseTable.NativeBoundary
