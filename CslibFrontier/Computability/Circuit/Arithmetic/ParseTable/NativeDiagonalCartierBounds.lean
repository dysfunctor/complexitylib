/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.EntryWordRAM
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.RawColumn
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.SignedColumnResources
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.TorusEntryCount
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.EntryPipeline
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.TorusEntryInput
import CslibFrontier.Computability.Circuit.Arithmetic.Power
import CslibFrontier.Foundations.Data.Nat.Clog

/-! # A common polynomial budget for the diagonal Cartier computation -/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob

open Cslib.ForMathlib.FiniteField.Laurent

open CartierRow

private theorem clog_two_le_add_of_le_mul_pow {x c k : ℕ} (hx : x ≤ c * 2 ^ k) :
    Nat.clog 2 x ≤ c + k := by
  apply (Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr
  rw [pow_add]
  exact hx.trans (Nat.mul_le_mul_right (2 ^ k) (Nat.lt_two_pow_self (n := c)).le)

/-- The exact entry input, scratch allocation and time have a common polynomial bound. -/
@[expose] def DiagonalEntryRoom {p₀ : ℕ} [Fact p₀.Prime]
    {F_e : Type} [Field F_e] [Finite F_e] [CharP F_e p₀]
    [Algebra (ZMod p₀) F_e] {n sz h a H u S b_e : ℕ}
    (T_entry sd se U_c : ℕ → ℕ) (W_e I_e M_e budget : ℕ)
    (B_e : Module.Basis (Fin a) (ZMod p₀) F_e)
    (axes : Option (Param (n * 2) sz n) ≃ Fin (h + 1))
    (V_e : Module.Basis (Fin b_e) (ZMod p₀) (EvaluationField F_e p₀ ((p₀ ^ u - 1) * S)))
    (seed : Index (Param (n * 2) sz n) (Fin a) H)
    (circuit : List (ArithOp ℕ × List ℕ) × List ℕ) : Prop :=
  ∀ bitBase : ℕ,
    let bitLen := TorusEntryInput.span (h + 1) I_e M_e (Nat.clog 2 a)
    let addr := TorusEntryAddresses.packed (h + 1) I_e M_e (Nat.clog 2 a) bitBase
    let axis := torusEntryAxis (k := F_e) (p := p₀) axes u S H I_e M_e seed seed (fun _ => 0)
    let fixed := publicTorusEntryOfGuesses axes B_e u S H W_e I_e M_e V_e seed seed
      (fun _ => 0) (fun _ _ _ => false) circuit (fun _ => false)
    let nGuess := ((addr.layout axis b_e (Nat.clog 2 p₀)).nativePins fixed
      torusReadOrDraw).length
    let res := entryReservation nGuess (sd nGuess) (U_c nGuess) (se (U_c nGuess))
    let entryT := 17 * bitLen + 14 + (14 * nGuess + 17 + (3 + T_entry nGuess))
    I_e ≤ budget ∧ M_e ≤ budget ∧ a ≤ budget ∧ b_e ≤ budget ∧ W_e ≤ budget ∧
      bitLen ≤ budget ∧ nGuess ≤ budget ∧ res ≤ budget ∧ entryT ≤ budget

/-- Every entry circuit with the stated size and encoding bounds fits the allocation
`limit` at input order `n`, circuit size `s` and word width `wc`. -/
@[expose] def CartierBudget (T_entry sd se U_c : ℕ → ℕ) (n s wc limit : ℕ) : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {R h a u S b_e : ℕ}
    {F_e : Type} [Field F_e] [Finite F_e] [CharP F_e p] [Algebra (ZMod p) F_e]
    (B_e : Module.Basis (Fin a) (ZMod p) F_e)
    (axes : Option (Param (n * 2) s n) ≃ Fin (h + 1))
    (V_e : Module.Basis (Fin b_e) (ZMod p) (EvaluationField F_e p ((p ^ u - 1) * S)))
    (seed : Index (Param (n * 2) s n) (Fin a) (4 * (R * (2 * n - 1) + S + 2)))
    (circuit : List (ArithOp ℕ × List ℕ) × List ℕ),
    let M := s + n + wc
    let D := graphDisplacementFieldBudget (n * 2) s n
    let colL := R * (2 * n - 1)
    let H := 4 * (colL + S + 2)
    let I_e := Nat.clog 2 (2 * H + 1)
    let M_e := Nat.clog 2 (colL + 1)
    let W_e := Nat.clog 2 (Nat.card (EvaluationField F_e p ((p ^ u - 1) * S)))
    let K_col := Nat.clog 2 p + Nat.clog 2 (max D 1)
    let V_col := K_col + (h + 1) * Nat.clog 2 (2 * n + 1) +
      Nat.clog 2 (max 1 ((h + 2) * H + S))
    1 ≤ n →
    h = Fintype.card (Param (n * 2) s n) →
    R * (2 * n) ≤ 2 ^ wc →
    S ≤ h * (2 * n) →
    Nat.clog 2 p ≤ columnPrimeBits M →
    a ≤ columnGridWidth M →
    p ^ u ≤ 2 ^ V_col →
    b_e ≤ K_col + V_col + Nat.clog 2 (S + 1) →
    W_e ≤ K_col + V_col + Nat.clog 2 (S + 1) →
    (Circuit.encCode (ArithOp.encoding Turing.MultiTapeTM.encNat) circuit).length ≤
      graphTorusCodeBound F_e p u S n s h (h + 1) b_e →
    DiagonalEntryRoom T_entry sd se U_c W_e I_e M_e limit B_e axes V_e seed circuit

/-- Single `PolynomiallyBounded` budget covering every Cartier frame length, scratch reservation,
and clock cost at `M = s + n + wc`. -/
theorem exists_cartier_poly_budget
    (T_entry sd se U_c : ℕ → ℕ)
    (hT : PolynomiallyBounded T_entry) (hsd : PolynomiallyBounded sd)
    (hse : PolynomiallyBounded se) (hU : PolynomiallyBounded U_c) :
    ∃ budget : ℕ → ℕ, PolynomiallyBounded budget ∧
      ∀ {n s wc limit : ℕ}, budget (s + n + wc) ≤ limit →
        CartierBudget T_entry sd se U_c n s wc limit := by
  -- Bound the entire reservation, including the nested evaluator workspace,
  -- before replacing the actual input length by its public ceiling.
  obtain ⟨c, d, hbound⟩ := exists_timeSpace_bound hT
    (S := fun n => entryReservation n (sd n) (U_c n) (se (U_c n))) (by
      unfold entryReservation
      fun_prop)
  let hB (M : ℕ) := columnParameterBudget M
  let aB (M : ℕ) := columnGridWidth M
  let SB (M : ℕ) := hB M * (2 * M)
  let IB (M : ℕ) := 8 * (SB M + 3) + M
  let VB (M : ℕ) := (1 + aB M) + (hB M + 1) * (2 * M + 1) +
    ((hB M + 2) * (4 * (SB M + 3)) + SB M + 1 + M)
  let bB (M : ℕ) := (1 + aB M) + VB M + (SB M + 1)
  let codeB (M : ℕ) :=
    let m := 2 * M
    let A := 2 + m + M * ((M + 1) * (2 * m + 3 * M * (M + 1) ^ 2)) + (3 * hB M + 12)
    let T_g := 6 + hB M * (A + 1) + (2 * VB M + 2) + (hB M + 1) * (4 * bB M + 4)
    let G := T_g * (bB M * (1 + 4 * bB M ^ 2))
    let X := ((hB M + 1) * (bB M + 1) + 1) * bB M + G + 1
    let P := columnPrimeBits M + 2
    2 * (G * (2 * (2 * P + 1 + 2 * (2 * X + 1)) + 1)) + 1 + bB M * (2 * X + 1)
  let boxWidth (M : ℕ) := max (VB M) (max (bB M) (max (IB M) M))
  let boxB (M : ℕ) := 13 * ((SB M + 4) + boxWidth M + 1) + 6
  let bitB (M : ℕ) := 2 * aB M + (hB M + 1) * (2 * IB M + M)
  let nGB (M : ℕ) :=
    let C := bB M * (2 * columnPrimeBits M + 1)
    let A := (hB M + 1) * (2 * (boxB M + 4 * IB M + 2 * M + C + 1) + 1)
    11 + 3 * columnPrimeBits M + 2 * bB M + 2 * A + 2 * C + 4 * (aB M * (2 * C + 1)) +
      4 * aB M + 2 * codeB M
  let cost (M : ℕ) := c * (nGB M + 1) ^ d
  let entB (M : ℕ) := 17 * bitB M + 14 + (14 * nGB M + 17 + (3 + cost M))
  let budget (M : ℕ) := max (IB M) <| max M <| max (aB M) <| max (bB M) <|
    max (bitB M) <| max (nGB M) <| max (cost M) (entB M)
  have hhB : PolynomiallyBounded hB := polynomiallyBounded_columnParameterBudget
  have haB : PolynomiallyBounded aB := polynomiallyBounded_columnGridWidth
  have hSB : PolynomiallyBounded SB := by dsimp only [SB]; fun_prop
  have hIB : PolynomiallyBounded IB := by dsimp only [IB]; fun_prop
  have hVB : PolynomiallyBounded VB := by dsimp only [VB]; fun_prop
  have hbB : PolynomiallyBounded bB := by dsimp only [bB]; fun_prop
  have hcodeB : PolynomiallyBounded codeB := by dsimp only [codeB]; fun_prop
  have hboxB : PolynomiallyBounded boxB := by dsimp only [boxB, boxWidth]; fun_prop
  have hbitB : PolynomiallyBounded bitB := by dsimp only [bitB]; fun_prop
  have hnGB : PolynomiallyBounded nGB := by dsimp only [nGB]; fun_prop
  have hcost : PolynomiallyBounded cost := by dsimp only [cost]; fun_prop
  have hentB : PolynomiallyBounded entB := by dsimp only [entB]; fun_prop
  refine ⟨budget, by dsimp only [budget]; fun_prop, ?_⟩
  · intro n s wc limit hlimit p _ R h a u S b_e F_e _ _ _ _ B_e axes V_e seed circuit
      M D colL H I_e M_e W_e K_col V_col hn hh hRwc hS hp ha hu hb hwE hCode
      bitBase bitLen addr axis fixed nGuess res entryT
    have hnM : n ≤ M := (Nat.le_add_left ..).trans (Nat.le_add_right ..)
    have hsM : s ≤ M := (Nat.le_add_right ..).trans (Nat.le_add_right ..)
    have hwcM : wc ≤ M := Nat.le_add_left ..
    have hh_le : h ≤ hB M := by rw [hh]; exact card_signedColumnParam_le hnM hsM
    have hS_le : S ≤ SB M := hS.trans (Nat.mul_le_mul hh_le (Nat.mul_le_mul_left _ hnM))
    have hColL_lt : colL + 1 ≤ 2 ^ wc := by
      by_cases hR : R = 0
      · simpa only [colL, hR, zero_mul, zero_add] using (Nat.one_le_two_pow (n := wc))
      exact (Nat.mul_lt_mul_of_pos_left (by omega : 2 * n - 1 < 2 * n)
        (Nat.pos_of_ne_zero hR)).trans_le hRwc
    have hMeM : M_e ≤ M := (Nat.clog_le_of_le_pow hColL_lt).trans hwcM
    have hS_pow := hS_le.trans (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos wc))
    have hH_le : H + 1 ≤ 4 * (SB M + 3) * 2 ^ wc := by
      dsimp only [H]
      rw [Nat.mul_assoc, Nat.add_mul]
      omega
    have h2H1_le : 2 * H + 1 ≤ 8 * (SB M + 3) * 2 ^ wc := by
      rw [Nat.mul_assoc] at hH_le ⊢
      omega
    have hIe_le : I_e ≤ IB M :=
      (clog_two_le_add_of_le_mul_pow h2H1_le).trans (Nat.add_le_add_left hwcM _)
    have hK_le : K_col ≤ 1 + aB M := by
      have h2 := clog_graphDisplacementFieldBudget_le (n * 2) s n
      have hg := signedColumn_gridBits_le hnM hsM
      dsimp only [K_col, D, aB]; omega
    have hClog2n : Nat.clog 2 (2 * n + 1) ≤ 2 * M + 1 :=
      (Nat.clog_le_self 2 _).trans (Nat.succ_le_succ (Nat.mul_le_mul_left 2 hnM))
    have hArgV : max 1 ((h + 2) * H + S) ≤
        ((hB M + 2) * (4 * (SB M + 3)) + SB M + 1) * 2 ^ wc := by
      have hmul := Nat.mul_le_mul (Nat.add_le_add_right hh_le 2) (Nat.le_of_succ_le hH_le)
      refine max_le (Nat.mul_pos (Nat.succ_pos _) (Nat.two_pow_pos _)) ?_
      refine (Nat.add_le_add hmul hS_pow).trans ?_
      rw [← Nat.mul_assoc, ← Nat.add_mul]
      exact Nat.mul_le_mul_right _ (Nat.le_succ _)
    have hClogV : Nat.clog 2 (max 1 ((h + 2) * H + S)) ≤
        (hB M + 2) * (4 * (SB M + 3)) + SB M + 1 + M :=
      (clog_two_le_add_of_le_mul_pow hArgV).trans (Nat.add_le_add_left hwcM _)
    have hV_le : V_col ≤ VB M :=
      Nat.add_le_add (Nat.add_le_add hK_le (Nat.mul_le_mul (Nat.succ_le_succ hh_le) hClog2n))
        hClogV
    have hpow : p ^ u ≤ 2 ^ VB M := hu.trans (Nat.pow_le_pow_right (by decide) hV_le)
    have hClogS : Nat.clog 2 (S + 1) ≤ SB M + 1 :=
      (Nat.clog_le_self 2 _).trans (Nat.succ_le_succ hS_le)
    have hwidth := Nat.add_le_add (Nat.add_le_add hK_le hV_le) hClogS
    have hb_le : b_e ≤ bB M := hb.trans hwidth
    have hWe_le : W_e ≤ bB M := hwE.trans hwidth
    have hClogA : Nat.clog 2 a ≤ aB M :=
      (Nat.clog_le_self 2 _).trans ha
    have hBit_le : bitLen ≤ bitB M := by
      dsimp only [bitLen, TorusEntryInput.span, bitB]
      gcongr
    -- Bound `graphTorusCodeBound` by `codeB M`
    have hPowCirc :
        (binaryPowerCircuit (1 : EvaluationField F_e p ((p ^ u - 1) * S)) (p ^ u - 1)).size ≤
          2 * VB M + 2 := by
      by_cases h0 : p ^ u - 1 = 0
      · rw [h0, size_binaryPowerCircuit]; simp
      · have hpos : 0 < p ^ u - 1 := Nat.pos_of_ne_zero h0
        have h1 := size_binaryPowerCircuit_le (1 : EvaluationField F_e p ((p ^ u - 1) * S)) hpos
        have h2 : Nat.log2 (p ^ u - 1) < VB M := (Nat.log2_lt h0).mpr
          ((Nat.sub_lt (pow_pos (Fact.out : p.Prime).pos u) (by decide)).trans_le hpow)
        exact h1.trans ((Nat.mul_le_mul_left 2 h2.le).trans (Nat.le_add_right ..))
    have hCode_le : (Circuit.encCode (ArithOp.encoding Turing.MultiTapeTM.encNat) circuit).length ≤
        codeB M := by
      refine hCode.trans ?_
      dsimp only [graphTorusCodeBound, codeB]
      have h2n : n * 2 ≤ 2 * M := (Nat.mul_comm ..).trans_le (Nat.mul_le_mul_left _ hnM)
      -- The code budget replaces each logarithmic address width by its argument.
      gcongr <;> apply (Nat.clog_le_self 2 _).trans <;> gcongr
    -- Bound `nGuess` via `torusEntryFrameBound`
    have hBoxArg : p ^ u + (p ^ u - 1) * S +
        Nat.card (EvaluationField F_e p ((p ^ u - 1) * S))ˣ + 2 * H + colL ≤
        (SB M + 4) * 2 ^ boxWidth M := by
      set E_exp := boxWidth M with hE
      have bounds := hE.ge
      simp only [boxWidth, max_le_iff] at bounds
      obtain ⟨hV, hW, hI, hM⟩ := bounds
      have h1 : p ^ u ≤ 2 ^ E_exp := hpow.trans (Nat.pow_le_pow_right (by decide) hV)
      have h2 : (p ^ u - 1) * S ≤ SB M * 2 ^ E_exp := by
        rw [Nat.mul_comm]
        exact Nat.mul_le_mul hS_le ((Nat.sub_le _ _).trans h1)
      have h3 : Nat.card (EvaluationField F_e p ((p ^ u - 1) * S))ˣ ≤ 2 ^ E_exp := by
        rw [Nat.card_units]
        exact (Nat.sub_le _ _).trans ((Nat.clog_le_iff_le_pow Nat.one_lt_two).mp
          (hWe_le.trans hW))
      have h4 : 2 * H + 1 ≤ 2 ^ E_exp :=
        (Nat.clog_le_iff_le_pow Nat.one_lt_two).mp (hIe_le.trans hI)
      have h5 : colL + 1 ≤ 2 ^ E_exp :=
        (Nat.clog_le_iff_le_pow Nat.one_lt_two).mp (hMeM.trans hM)
      rw [Nat.add_mul]
      omega
    have hBox_le :
        13 * (Nat.clog 2 (p ^ u + (p ^ u - 1) * S +
          Nat.card (EvaluationField F_e p ((p ^ u - 1) * S))ˣ + 2 * H + colL) + 1) + 6 ≤
          boxB M := by
      have hc := clog_two_le_add_of_le_mul_pow hBoxArg
      exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.succ_le_succ hc)) _
    have hNG_le : nGuess ≤ nGB M := by
      have h1 : nGuess = (encPublicTorusEntry fixed).length :=
        addr.nativePins_length_eq axes B_e u S H W_e V_e seed seed (fun _ => 0) circuit
          (fun _ _ _ => false) (fun _ => false)
      rw [h1]
      have h2 := length_publicTorusEntryOfGuesses_le axes B_e u S H W_e I_e M_e (boxB M) V_e
        seed seed (fun _ => 0) (fun _ _ _ => false) circuit (fun _ => false) (fun l =>
          (length_entryCoordinateOfIndices_le (p ^ u) S
            (Nat.card (EvaluationField F_e p ((p ^ u - 1) * S))ˣ) H colL seed seed
            (fun _ => 0) l (Nat.zero_le _)).trans hBox_le)
      refine h2.trans ?_
      dsimp only [nGB]
      gcongr
    obtain ⟨hTime, hRes⟩ := hbound hNG_le
    have hEnt_le : entryT ≤ entB M := by
      dsimp only [entryT, entB]
      gcongr
    change budget M ≤ limit at hlimit
    simp only [budget, max_le_iff] at hlimit
    obtain ⟨hi, hm, ha', hb', hbit, hng, hres, hent⟩ := hlimit
    exact ⟨hIe_le.trans hi, hMeM.trans hm, ha.trans ha', hb_le.trans hb', hWe_le.trans hb',
      hBit_le.trans hbit, hNG_le.trans hng, hRes.trans hres, hEnt_le.trans hent⟩

end Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob

end
