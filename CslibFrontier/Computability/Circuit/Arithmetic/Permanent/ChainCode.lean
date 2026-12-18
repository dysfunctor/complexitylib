/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.Permanent.LaplaceCheck
public import CslibFrontier.Computability.Complexity.Classes.NP
public import CslibFrontier.Computability.Complexity.Classes.Oracle.Counting
public import CslibFrontier.Computability.Complexity.Problems.Permanent.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Circuit.Arithmetic.Encoding.Check
import CslibFrontier.Computability.Complexity.Classes.NP.Closure
import CslibFrontier.Computability.Complexity.Classes.NP.Image
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryTestBit
import CslibFrontier.Foundations.Data.Matrix.Permanent
import CslibFrontier.Tactic.PolyTime

/-!
# Shared raw circuit-chain operations for verifying the 0/1 permanent

Both the division-free integer PIT permanent verification
(`CslibFrontier.Computability.Circuit.Arithmetic.Permanent.Verification`) and the unrestricted
`VP ℤ` modular PIT permanent verification
(`CslibFrontier.Computability.Circuit.Arithmetic.KabanetsImpagliazzo.Unrestricted`) verify a
chain of candidate integer permanent circuits `C 0, …, C m` using raw Laplace check codes and then
extract a bit of `ZeroOnePermanent A` via modular evaluation (`intModularOutputs`) on the
row-major 0/1 table inputs of `A`.

This module factors the common raw chain validation, Laplace query construction, row-major 0/1
matrix evaluation modulo any `p ≥ 2 ^ (m * m + 1)`, polynomial-time computability proofs, and
the `(BoolTable × ℕ)` decoder / `coNP` complement helper so neither verification path duplicates
raw-code plumbing (reusing `intCodeDecoder` from
`CslibFrontier.Computability.Circuit.Arithmetic.IntPIT` and `zeroOnePermanent_lt_two_pow` from
`CslibFrontier.Computability.Complexity.Problems.Permanent.Basic`).

All results are original library infrastructure; no cited theorem is formalized here.

## Main definitions

* `Cslib.Circuits.Arithmetic.ChainCode.chainCircuit`,
  `Cslib.Circuits.Arithmetic.ChainCode.chainValid`,
  `Cslib.Circuits.Arithmetic.ChainCode.validatedChainCircuit`: decoding and validating a raw
  chain of candidate permanent circuits `0, …, m`.
* `Cslib.Circuits.Arithmetic.ChainCode.laplaceQuery`: bundled Laplace check circuit at index `k`
  (with a fixed constant-zero fallback when raw decoding fails).
* `Cslib.Circuits.Arithmetic.ChainCode.chainBit`: extracted bit `i` of the modularly evaluated top
  circuit.
* `Cslib.Circuits.Arithmetic.ChainCode.decoderBoolTableNat`: canonical polynomial-time decoder
  for `(BoolTable × ℕ)` inputs.

## Main results

* `Cslib.Circuits.Arithmetic.ChainCode.laplaceQuery_eq_laplaceCheck`: on a valid chain, every
  `laplaceQuery` equals the typed `laplaceCheck` circuit.
* `Cslib.Circuits.Arithmetic.ChainCode.chainBit_eq_testBit_of_map_eq`: `chainBit p` equals
  `(ZeroOnePermanent A).testBit i` under modular agreement with the generic permanent for any
  `p ≥ 2 ^ (m * m + 1)`.
* `Cslib.Circuits.Arithmetic.ChainCode.computableInPolyTime_chainValid`,
  `Cslib.Circuits.Arithmetic.ChainCode.computableInPolyTime_laplaceQuery`,
  `Cslib.Circuits.Arithmetic.ChainCode.computableInPolyTime_chainBit`,
  `Cslib.Circuits.Arithmetic.ChainCode.computableInPolyTime_tableMod`: uniform polynomial-time
  computability of the shared chain verifier steps.
* `Cslib.Circuits.Arithmetic.ChainCode.bitGraph_zeroOnePermanent_mem_coNP_of_false_mem_NP`: `coNP`
  membership of `bitGraph encBoolTable ZeroOnePermanent` from a `false`-bit `NP` verifier.
-/

public section

namespace Cslib.Circuits.Arithmetic.ChainCode

open Cslib.Complexity MvPolynomial Turing.MultiTapeTM ComputableInPolyTime

/-! ### Row-major 0/1 inputs and modular permanent recovery -/

/-- The integer point of a Boolean table `A` with `m` rows: coordinate `(i, j)`, in the row-major
order of the generic `m × m` matrix, is the entry `(i, j)` of the 0/1 matrix of `A`. -/
private def tablePoint (A : List (List Bool)) (p : Fin (A.length * A.length)) : ℤ :=
  (boolTableMatrix A (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2 : ℕ)

/-- The generic permanent evaluated at the point of a Boolean table is its 0/1 permanent. -/
private theorem eval_tablePoint_permanent (A : List (List Bool)) :
    MvPolynomial.eval (tablePoint A) (genericMatrix ℤ A.length).permanent =
      (ZeroOnePermanent A : ℤ) := by
  rw [RingHom.map_permanent, ZeroOnePermanent, ← Nat.coe_castRingHom,
    (Nat.castRingHom ℤ).map_permanent]
  congr 1
  ext i j
  simp [genericMatrix, tablePoint]

/-- Flattened row-major `0`/`1` modular input list of length `A.length * A.length` for `A`. -/
private def tableInputs (A : List (List Bool)) : List ℕ :=
  (List.range (A.length * A.length)).map fun p =>
    ((A.getD (p / A.length) []).getD (p % A.length) false).toNat

/-- The entries of a table are the residues of its integer point, for every modulus above `1`. -/
private theorem tableInputs_eq_ofFn (A : List (List Bool)) {M : ℕ} (hM : 1 < M) :
    tableInputs A = List.ofFn fun p => ((tablePoint A p : ℤ) : ZMod M).val := by
  refine List.ext_getElem (by simp [tableInputs]) fun p h₁ _ => ?_
  have hp : p < A.length * A.length := by simpa [tableInputs] using h₁
  have hdiv : p / A.length < A.length := Nat.div_lt_of_lt_mul hp
  have hval (b : Bool) : ((b.toNat : ℤ) : ZMod M).val = b.toNat := by
    rw [Int.cast_natCast, ZMod.val_natCast_of_lt ((Bool.toNat_le b).trans_lt hM)]
  simp only [tableInputs, List.getElem_map, List.getElem_range, List.getElem_ofFn, tablePoint,
    boolTableMatrix_apply, finProdFinEquiv_symm_apply, Fin.coe_divNat, Fin.coe_modNat, hval,
    Fin.getElem_fin]
  simp [List.getD, hdiv]

/-- Evaluating `C.code` modulo `p ≥ 2 ^ (A.length * A.length + 1)` on `tableInputs A` recovers
`[ZeroOnePermanent A]` whenever `C` matches the generic permanent polynomial modulo `p`. -/
private theorem intModularOutputs_tableInputs_eq_of_map_eq (A : List (List Bool))
    (C : Circuit (arithSignature ℤ) (A.length * A.length) 1) {p : ℕ}
    (hp : 2 ^ (A.length * A.length + 1) ≤ p)
    (hC : MvPolynomial.map (Int.castRingHom (ZMod p)) (C.polynomial 0) =
      MvPolynomial.map (Int.castRingHom (ZMod p)) (genericMatrix ℤ A.length).permanent) :
    intModularOutputs p (tableInputs A) C.code = [ZeroOnePermanent A] := by
  have hM : 1 < p := (Nat.one_lt_two_pow (Nat.succ_ne_zero _)).trans_le hp
  have : NeZero p := ⟨by omega⟩
  have hmap : MvPolynomial.eval (fun i => ((tablePoint A i : ℤ) : ZMod p))
      (MvPolynomial.map (Int.castRingHom (ZMod p)) (genericMatrix ℤ A.length).permanent) =
      ((MvPolynomial.eval (tablePoint A) (genericMatrix ℤ A.length).permanent : ℤ) : ZMod p) :=
    (MvPolynomial.map_eval (Int.castRingHom (ZMod p)) (tablePoint A) _).symm
  rw [tableInputs_eq_ofFn A hM, intModularOutputs_code, List.ofFn_succ, List.ofFn_zero,
    intCast_eval_eq_eval_map, hC, hmap, eval_tablePoint_permanent, Int.cast_natCast,
    ZMod.val_natCast_of_lt ((zeroOnePermanent_lt_two_pow A).trans_le hp)]

/-! ### Raw permanent chains and Laplace queries -/

/-- Decodes entry `k` of `codes` as an integer arithmetic circuit on `k * k` inputs. -/
@[expose] def chainCircuit (codes : List IntArithCode) (k : ℕ) :
    Option (Circuit (arithSignature ℤ) (k * k) 1) :=
  Circuit.ofCode (σ := arithSignature ℤ) (k * k) 1 (codes.getD k ([], []))

/-- Boolean check that every index `0, …, m` of `codes` decodes to a valid `k * k`-input integer
arithmetic circuit. -/
def chainValid (m : ℕ) (codes : List IntArithCode) : Bool :=
  (List.range (m + 1)).all fun k => (chainCircuit codes k).isSome

/-- `chainValid m codes = true` iff every index `k < m + 1` decodes successfully. -/
theorem chainValid_eq_true_iff {m : ℕ} {codes : List IntArithCode} :
    chainValid m codes = true ↔ ∀ k < m + 1, (chainCircuit codes k).isSome = true := by
  simp [chainValid, List.all_eq_true]

/-- Extracts the typed `k`-th circuit of a validated chain `codes`. -/
def validatedChainCircuit {m : ℕ} (codes : List IntArithCode)
    (hvalid : chainValid m codes = true) (k : Fin (m + 1)) :
    Circuit (arithSignature ℤ) (k.val * k.val) 1 :=
  (chainCircuit codes k.val).get ((chainValid_eq_true_iff.mp hvalid) k.val k.isLt)

/-- Each `validatedChainCircuit` entry has `.code = codes.getD k.val ([], [])`. -/
private theorem code_validatedChainCircuit {m : ℕ} {codes : List IntArithCode}
    (hvalid : chainValid m codes = true) (k : Fin (m + 1)) :
    (validatedChainCircuit codes hvalid k).code = codes.getD k.val ([], []) :=
  Circuit.code_of_ofCode_eq_some (Option.get_mem _)

/-- `chainCircuit` returns `some` of the `validatedChainCircuit` entry. -/
theorem chainCircuit_eq_some_validated {m : ℕ} {codes : List IntArithCode}
    (hvalid : chainValid m codes = true) (k : Fin (m + 1)) :
    chainCircuit codes k.val = some (validatedChainCircuit codes hvalid k) := by
  simp [validatedChainCircuit]

/-- Raw code of the `k`-th Laplace check circuit built from a list of raw candidate codes. -/
private def laplaceQueryCode (codes : List IntArithCode) (k : ℕ) : IntArithCode :=
  if k = 0 then laplaceBaseCode 0 (codes.getD 0 ([], []))
  else laplaceStepCode (k - 1) (codes.getD (k - 1) ([], [])) (codes.getD k ([], []))

/-- Default constant-zero circuit returned when `laplaceQuery` fails to decode. -/
private def fallbackZeroCircuit : Circuit (arithSignature ℤ) 0 1 :=
  Circuit.oneGate (ArithOp.const 0) fun i => Fin.elim0 i

/-- Bundles the decoded `k`-th Laplace check circuit, falling back to a fixed constant-zero circuit
if raw decoding fails. -/
def laplaceQuery (codes : List IntArithCode) (k : ℕ) :
    Σ n, Circuit (arithSignature ℤ) n 1 :=
  match Circuit.ofCode (σ := arithSignature ℤ) (k * k) 1 (laplaceQueryCode codes k) with
  | some c => ⟨k * k, c⟩
  | none => ⟨0, fallbackZeroCircuit⟩

/-- Binary encoding equation for `laplaceQuery` at any `(codes, k)`. -/
private theorem encIntArithCircuit_laplaceQuery (codes : List IntArithCode) (k : ℕ) :
    encIntArithCircuit 1 (laplaceQuery codes k) =
      encProd encUnary encIntArithCode
        (if (Circuit.ofCode (σ := arithSignature ℤ) (k * k) 1 (laplaceQueryCode codes k)).isSome
          then (k * k, laplaceQueryCode codes k)
          else (0, fallbackZeroCircuit.code)) := by
  rw [laplaceQuery]
  cases h : Circuit.ofCode (σ := arithSignature ℤ) (k * k) 1 (laplaceQueryCode codes k) with
  | none => rfl
  | some c => simp [Circuit.encCircuit_apply, encIntArithCode, Circuit.code_of_ofCode_eq_some h]

/-- On a validated chain `codes`, `laplaceQuery codes k` equals `laplaceCheck` applied to
`validatedChainCircuit codes hvalid`. -/
theorem laplaceQuery_eq_laplaceCheck {m : ℕ} {codes : List IntArithCode}
    (hvalid : chainValid m codes = true) (k : Fin (m + 1)) :
    laplaceQuery codes k.val =
      ⟨k.val * k.val, laplaceCheck (validatedChainCircuit codes hvalid) k⟩ := by
  let C := validatedChainCircuit codes hvalid
  have hcode : (laplaceCheck C k).code = laplaceQueryCode codes k.val := by
    rcases k with ⟨_ | j, hk⟩
    · have hk0 : (⟨0, hk⟩ : Fin (m + 1)) = 0 := rfl
      rw [hk0, laplaceCheck_zero, code_laplaceBaseCircuit]
      dsimp only [C]
      rw [code_validatedChainCircuit hvalid]
      simp [laplaceQueryCode]
    · have hk' : (⟨j + 1, hk⟩ : Fin (m + 1)) = (⟨j, by omega⟩ : Fin m).succ := rfl
      rw [hk', laplaceCheck_succ, code_laplaceStepCircuit]
      dsimp only [C]
      rw [code_validatedChainCircuit hvalid, code_validatedChainCircuit hvalid]
      simp [laplaceQueryCode]
  have hof : Circuit.ofCode (σ := arithSignature ℤ) (k.val * k.val) 1
      (laplaceQueryCode codes k.val) = some (laplaceCheck C k) := by
    rw [← hcode, Circuit.ofCode_code]
  simp [laplaceQuery, hof, C]

/-! ### Bit extraction from the top candidate circuit -/

/-- Extracts bit `x.2` from evaluating the `x.1.length`-th candidate code modulo `p` at the
flattened row-major `0`/`1` entries of `x.1`. -/
def chainBit (p : ℕ) (x : List (List Bool) × ℕ) (codes : List IntArithCode) : Bool :=
  ((intModularOutputs p (tableInputs x.1) (codes.getD x.1.length ([], []))).headD 0).testBit x.2

/-- When `chainCircuit codes x.1.length = some C` and `C` agrees modulo `p ≥ 2 ^ (m * m + 1)`
with `(genericMatrix ℤ m).permanent`, `chainBit p x codes` equals `(ZeroOnePermanent x.1).testBit
x.2`. -/
theorem chainBit_eq_testBit_of_map_eq (p : ℕ) (x : List (List Bool) × ℕ)
    (codes : List IntArithCode) (C : Circuit (arithSignature ℤ) (x.1.length * x.1.length) 1)
    (hC : chainCircuit codes x.1.length = some C)
    (hp : 2 ^ (x.1.length * x.1.length + 1) ≤ p)
    (hmap : MvPolynomial.map (Int.castRingHom (ZMod p)) (C.polynomial 0) =
      MvPolynomial.map (Int.castRingHom (ZMod p)) (genericMatrix ℤ x.1.length).permanent) :
    chainBit p x codes = (ZeroOnePermanent x.1).testBit x.2 := by
  have hcode : codes.getD x.1.length ([], []) = C.code := (Circuit.code_of_ofCode_eq_some hC).symm
  rw [chainBit, hcode, intModularOutputs_tableInputs_eq_of_map_eq x.1 C hp hmap, List.headD_cons]

/-! ### Polynomial-time computability of the shared raw chain routines -/

section PolyTime

variable {γ : Type} {encγ : γ ↪ List Bool}

private theorem computableInPolyTime_tableEntry {A : γ → List (List Bool)} {i : γ → ℕ}
    (hA : ComputableInPolyTime A encγ encBoolTable)
    (hi : ComputableInPolyTime i encγ encUnary) :
    ComputableInPolyTime
      (fun a => ((A a).getD (i a / (A a).length) [] |>.getD (i a % (A a).length) false).toNat)
      encγ encNat := by
  have hlen : ComputableInPolyTime (fun a => (A a).length) encγ encUnary := by polytime
  have _ : ComputableInPolyTime (fun a => i a / (A a).length) encγ encUnary :=
    ComputableInPolyTime.unary_div.comp (ComputableInPolyTime.pair hi hlen)
  have _ : ComputableInPolyTime (fun a => i a % (A a).length) encγ encUnary :=
    ComputableInPolyTime.unary_mod.comp (ComputableInPolyTime.pair hi hlen)
  polytime

/-- `tableInputs` is computable in polynomial time. -/
private theorem computableInPolyTime_tableInputs {A : γ → List (List Bool)}
    (hA : ComputableInPolyTime A encγ encBoolTable) :
    ComputableInPolyTime (fun a => tableInputs (A a)) encγ (encList encNat) := by
  have _ : ComputableInPolyTime
      (fun x : γ × ℕ =>
        ((A x.1).getD (x.2 / (A x.1).length) [] |>.getD (x.2 % (A x.1).length) false).toNat)
      (encProd encγ encUnary) encNat :=
    computableInPolyTime_tableEntry (by polytime) (ComputableInPolyTime.snd encγ encUnary)
  polytime [tableInputs]

/-- `chainValid` is computable in polynomial time. -/
theorem computableInPolyTime_chainValid {m : γ → ℕ} {codes : γ → List IntArithCode}
    (hm : ComputableInPolyTime m encγ encUnary)
    (hc : ComputableInPolyTime codes encγ (encList encIntArithCode)) :
    ComputableInPolyTime (fun a => chainValid (m a) (codes a)) encγ encBool := by
  have _ : ComputableInPolyTime
      (fun x : γ × ℕ => (chainCircuit (codes x.1) x.2).isSome)
      (encProd encγ encUnary) encBool :=
    computableInPolyTime_isSome_ofCode (eF := encIntBin)
      (n := fun x : γ × ℕ => x.2 * x.2) (m := fun _ => 1)
      (code := fun x : γ × ℕ => (codes x.1).getD x.2 ([], []))
      (by polytime) (by polytime) (by polytime)
  polytime [chainValid]

/-- `laplaceQuery` is computable in polynomial time under `encIntArithCircuit 1`. -/
theorem computableInPolyTime_laplaceQuery {k : γ → ℕ} {codes : γ → List IntArithCode}
    (hk : ComputableInPolyTime k encγ encUnary)
    (hc : ComputableInPolyTime codes encγ (encList encIntArithCode)) :
    ComputableInPolyTime (fun a => laplaceQuery (codes a) (k a))
      encγ (encIntArithCircuit 1) := by
  have hpred : ComputableInPolyTime (fun a => k a - 1) encγ encUnary := by polytime
  have hzero : ComputableInPolyTime (fun _ : γ => (0 : ℕ)) encγ encUnary := const 0
  have hbase := computableInPolyTime_laplaceBaseCode (const 0)
    (listGetDWithInput hc hzero ([], []))
  have hstep := computableInPolyTime_laplaceStepCode hpred
    (listGetDWithInput hc hpred ([], [])) (listGetDWithInput hc hk ([], []))
  have hcode : ComputableInPolyTime (fun a => laplaceQueryCode (codes a) (k a))
      encγ encIntArithCode := by polytime [laplaceQueryCode]
  have hok := computableInPolyTime_isSome_ofCode (unary_mul' hk hk) (const 1) hcode
  refine (?_ : ComputableInPolyTime _ encγ (encProd encUnary encIntArithCode)).of_enc_eq
    fun a => encIntArithCircuit_laplaceQuery (codes a) (k a)
  exact hok.ite (by polytime) (const (0, fallbackZeroCircuit.code))

/-- `chainBit` is computable in polynomial time when `p` is computable in binary. -/
theorem computableInPolyTime_chainBit {p : γ → ℕ} {x : γ → List (List Bool) × ℕ}
    {codes : γ → List IntArithCode}
    (hp : ComputableInPolyTime p encγ encNat)
    (hx : ComputableInPolyTime x encγ (encProd encBoolTable encNat))
    (hc : ComputableInPolyTime codes encγ (encList encIntArithCode)) :
    ComputableInPolyTime (fun a => chainBit (p a) (x a) (codes a)) encγ encBool := by
  have htin : ComputableInPolyTime (fun a => tableInputs (x a).1) encγ (encList encNat) :=
    computableInPolyTime_tableInputs (A := fun a => (x a).1) (by polytime)
  have hidx : ComputableInPolyTime (fun a => (x a).1.length) encγ encUnary := by polytime
  have hout : ComputableInPolyTime
      (fun a => intModularOutputs (p a) (tableInputs (x a).1)
        ((codes a).getD (x a).1.length ([], [])))
      encγ (encList encNat) :=
    computableInPolyTime_intModularOutputs.comp
      (hp.prod (htin.prod (listGetDWithInput hc hidx ([], []))))
  exact binary_testBit_binary (listHeadDWithInput hout (const 0)) (by polytime)

/-- `2 ^ ((A a).length * (A a).length + 1)` is computable in polynomial time in binary. -/
theorem computableInPolyTime_tableMod {A : γ → List (List Bool)}
    (hA : ComputableInPolyTime A encγ encBoolTable) :
    ComputableInPolyTime (fun a => 2 ^ ((A a).length * (A a).length + 1)) encγ encNat :=
  binary_pow' (const 2) (by polytime)

end PolyTime

/-! ### Decoder and `coNP` complement helper -/

/-- Canonical polynomial-time decoder for `encProd encBoolTable encNat`. -/
abbrev decoderBoolTableNat : Decoder (encProd encBoolTable encNat) :=
  (Decoder.list (Decoder.list Decoder.bool)).pair Decoder.nat

/-- If the `false`-bit set of `ZeroOnePermanent` lies in `NP (encProd encBoolTable encNat)`, then
`bitGraph encBoolTable ZeroOnePermanent ∈ coNP encBits`. -/
theorem bitGraph_zeroOnePermanent_mem_coNP_of_false_mem_NP
    (hfalse :
      {x : List (List Bool) × ℕ | (ZeroOnePermanent x.1).testBit x.2 = false} ∈
        NP (encProd encBoolTable encNat)) :
    bitGraph encBoolTable ZeroOnePermanent ∈ coNP encBits := by
  have hzero := mem_NP_image decoderBoolTableNat hfalse
  have hrange : (encProd encBoolTable encNat '' Set.univ)ᶜ ∈ NP encBits :=
    P_subset_NP (compl_mem_P (mem_P_image decoderBoolTableNat univ_mem_P))
  rw [mem_coNP]
  convert union_mem_NP hzero hrange using 1
  ext w
  simp only [Set.mem_compl_iff, bitGraph, Set.mem_union, Set.mem_image, Set.mem_ofPred_eq,
    Set.mem_univ, true_and, not_exists, not_and]
  constructor
  · intro hw
    by_cases hex : ∃ x, encProd encBoolTable encNat x = w
    · obtain ⟨x, rfl⟩ := hex
      exact Or.inl ⟨x, Bool.eq_false_iff.mpr fun h => hw x h rfl, rfl⟩
    · exact Or.inr fun x hx => hex ⟨x, hx⟩
  · rintro (⟨x, hx, rfl⟩ | hw) y hy hyw
    · obtain rfl := (encProd encBoolTable encNat).injective hyw
      exact Bool.false_ne_true (hx.symm.trans hy)
    · exact hw y hyw

/-! ### Internal boundary checks -/

-- Row-major ordering on an asymmetric 2 × 2 Boolean table (distinguishing rows from columns).
private example : tableInputs [[true, false], [true, true]] = [1, 0, 1, 1] := by decide

-- Concrete 2 × 2 permanent circuit `x₀ * x₃ + x₁ * x₂` on `[[true, true], [true, true]]`
-- (permanent = 2): bit 1 is `true`, bit 0 is `false`, and `chainValid` rejects an empty list.
private example :
    let perm2Code : IntArithCode :=
      ([(.mul, [0, 3]), (.mul, [1, 2]), (.add, [4, 5])], [6])
    let codes := [([(.const 1, [])], [0]), ([], [0]), perm2Code]
    chainValid 2 codes = true ∧ chainValid 2 [] = false ∧
      chainBit 32 ([[true, true], [true, true]], 1) codes = true ∧
      chainBit 32 ([[true, true], [true, true]], 0) codes = false := by
  decide

end Cslib.Circuits.Arithmetic.ChainCode
