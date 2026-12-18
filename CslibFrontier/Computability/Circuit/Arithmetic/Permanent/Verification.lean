/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.Determinant
public import CslibFrontier.Computability.Circuit.Arithmetic.IntBitSize
public import CslibFrontier.Computability.Circuit.Arithmetic.IntPIT
public import CslibFrontier.Computability.Complexity.Classes.InfinitelyOften
public import CslibFrontier.Computability.Complexity.Classes.NP
public import CslibFrontier.Computability.Complexity.Classes.Oracle.Counting
public import CslibFrontier.Computability.Complexity.Problems.Permanent.Basic
import CslibFrontier.Computability.Circuit.Arithmetic.Permanent.ChainCode
import CslibFrontier.Computability.Complexity.Classes.NP.Closure
import CslibFrontier.Computability.Complexity.Classes.NP.Image
import CslibFrontier.Computability.Complexity.Classes.NP.Projection
import CslibFrontier.Computability.Complexity.Classes.NP.TruthTable
import CslibFrontier.Computability.Complexity.Classes.Oracle.Lowness
import CslibFrontier.Computability.Complexity.Classes.Time.Subexp
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Rpow
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# Verifying the permanent with guessed arithmetic circuits

When integer polynomial identity testing (`Cslib.Circuits.Arithmetic.IntPIT`) is easy and the
generic permanent family (`Cslib.Circuits.Arithmetic.permFamily ℤ`) has small integer arithmetic
circuits, every bit of `Cslib.Complexity.ZeroOnePermanent` can be certified nondeterministically:

1. Guess raw codes for candidate integer arithmetic circuits `C 0, …, C m`, where `m = A.length` is
   the dimension of the Boolean table `A`, and validate that each `C k` is a well-formed circuit on
   `k * k` inputs with one output.
2. Compile the `m + 1` Laplace-expansion identity checks (`laplaceBaseCode`, `laplaceStepCode`) and
   verify via a conjunctive truth-table reduction to `IntPIT` that every check vanishes; by
   `forall_laplaceCheck_mem_IntPIT_iff`, this holds if and only if every `C k` computes
   `(genericMatrix ℤ k).permanent`.
3. Evaluate `C m` on the 0/1 entries of `A` modulo `2 ^ (m * m + 1)` using `intModularOutputs`.
   Because `ZeroOnePermanent A ≤ m! ≤ m ^ m < 2 ^ (m * m + 1)`, the single modular evaluation
   recovers `ZeroOnePermanent A` exactly and checks bit `i` against `true` or `false`.

Because the same positive `IntPIT` certificates validate both `1`-bits and `0`-bits (and
non-canonical bitstrings outside the encoding image are recognized in polynomial time), this gives
three regimes (callers starting from rational `PIT` obtain the `IntPIT` hypothesis via
`polyTimeReducible_IntPIT_PIT`):

* **Polynomial regime:** under `IntPIT ∈ NP` and `HasPolyBitSizeIntCircuits`, the bit graph
  `bitGraph encBoolTable ZeroOnePermanent` lies in `NP encBits ∩ coNP encBits`
  (`bitGraph_zeroOnePermanent_mem_NP`, `bitGraph_zeroOnePermanent_mem_coNP`), and oracle lowness
  (`PWithOracle_subset_NP_inter_coNP`) places `P` with the permanent bit-graph oracle inside
  `NP ∩ coNP` (`PWithOracle_bitGraph_zeroOnePermanent_subset`).
* **Subexponential `IntPIT` regime:** under `IntPIT ∈ NSUBEXP` and `HasPolyBitSizeIntCircuits`,
  both `bitGraph encBoolTable ZeroOnePermanent` and its complement lie in `NSUBEXP encBits`
  (`bitGraph_zeroOnePermanent_mem_NSUBEXP_of_IntPIT_mem_NSUBEXP`,
  `compl_bitGraph_zeroOnePermanent_mem_NSUBEXP_of_IntPIT_mem_NSUBEXP`).
* **Subexponential permanent-circuit regime:** under `IntPIT ∈ NP` and
  `HasSubexpBitSizeIntCircuits`, both `bitGraph encBoolTable ZeroOnePermanent` and its complement
  lie in `NSUBEXP encBits`
  (`bitGraph_zeroOnePermanent_mem_NSUBEXP_of_hasSubexpBitSizeIntCircuits`,
  `compl_bitGraph_zeroOnePermanent_mem_NSUBEXP_of_hasSubexpBitSizeIntCircuits`).

This is the permanent-verification step in the self-reducibility argument of
[Kabanets and Impagliazzo][KabanetsImpagliazzo2004] (#891, #16468); the full lower-bound theorem
is tracked in #16469.

## Main results

* `Cslib.Circuits.Arithmetic.bitGraph_zeroOnePermanent_mem_NP`: under `IntPIT ∈ NP` and polynomial
  bit-size integer circuits for the permanent, `bitGraph encBoolTable ZeroOnePermanent ∈ NP`.
* `Cslib.Circuits.Arithmetic.bitGraph_zeroOnePermanent_mem_coNP`: under the same hypotheses,
  `bitGraph encBoolTable ZeroOnePermanent ∈ coNP`.
* `Cslib.Circuits.Arithmetic.PWithOracle_bitGraph_zeroOnePermanent_subset`: under the same
  hypotheses, `P` with oracle `bitGraph encBoolTable ZeroOnePermanent` lies in `NP ∩ coNP` for
  every instance encoding.
* `Cslib.Circuits.Arithmetic.bitGraph_zeroOnePermanent_mem_NSUBEXP_of_IntPIT_mem_NSUBEXP` and
  `Cslib.Circuits.Arithmetic.compl_bitGraph_zeroOnePermanent_mem_NSUBEXP_of_IntPIT_mem_NSUBEXP`:
  under `IntPIT ∈ NSUBEXP` and polynomial bit-size permanent circuits, the permanent bit graph and
  its complement lie in `NSUBEXP`.
* `Cslib.Circuits.Arithmetic.bitGraph_zeroOnePermanent_mem_NSUBEXP_of_hasSubexpBitSizeIntCircuits`
  and `compl_bitGraph_zeroOnePermanent_mem_NSUBEXP_of_hasSubexpBitSizeIntCircuits`: under
  `IntPIT ∈ NP` and subexponential bit-size permanent circuits, the permanent bit graph and its
  complement lie in `NSUBEXP`.

## References

* [V. Kabanets, R. Impagliazzo, *Derandomizing polynomial identity tests means proving circuit
  lower bounds*][KabanetsImpagliazzo2004]
-/

public section

namespace Cslib.Circuits.Arithmetic

open MvPolynomial Turing.MultiTapeTM Cslib.Complexity ChainCode

/-! ### Laplace-check equivalence on raw code chains -/

/-- **Soundness and completeness of the Laplace check on raw codes.** When the first `m + 1`
candidates of a list of raw codes are circuits, their `m + 1` integer identity tests all lie in
`IntPIT` if and only if every candidate `k ≤ m` computes the generic `k × k` permanent. -/
private theorem forall_laplaceQuery_mem_IntPIT_iff
    {codes : List IntArithCode} {m : ℕ} (hvalid : chainValid m codes = true) :
    (∀ k < m + 1, laplaceQuery codes k ∈ IntPIT) ↔
      ∀ k ≤ m, ∀ C, chainCircuit codes k = some C →
        C.polynomial 0 = (genericMatrix ℤ k).permanent := by
  let chain : (k : Fin (m + 1)) → Circuit (arithSignature ℤ) (k * k) 1 :=
    validatedChainCircuit codes hvalid
  have hquery (k : Fin (m + 1)) :
      laplaceQuery codes k = ⟨k * k, laplaceCheck chain k⟩ :=
    laplaceQuery_eq_laplaceCheck hvalid k
  calc (∀ k < m + 1, laplaceQuery codes k ∈ IntPIT)
      ↔ ∀ k : Fin (m + 1),
          (⟨k * k, laplaceCheck chain k⟩ : Σ n, Circuit (arithSignature ℤ) n 1) ∈ IntPIT := by
        refine ⟨fun h k => hquery k ▸ h k k.isLt, fun h k hk => ?_⟩
        simpa only [hquery ⟨k, hk⟩] using h ⟨k, hk⟩
    _ ↔ ∀ k : Fin (m + 1), (chain k).polynomial 0 = (genericMatrix ℤ k).permanent :=
        forall_laplaceCheck_mem_IntPIT_iff chain
    _ ↔ ∀ k ≤ m, ∀ C, chainCircuit codes k = some C →
          C.polynomial 0 = (genericMatrix ℤ k).permanent := by
        refine ⟨fun h k hk C hC => ?_, fun h k => h k (Nat.lt_succ_iff.mp k.isLt) _ ?_⟩
        · obtain rfl := Option.some.inj
            (hC.symm.trans (chainCircuit_eq_some_validated hvalid ⟨k, Nat.lt_succ_of_le hk⟩))
          exact h ⟨k, Nat.lt_succ_of_le hk⟩
        · exact chainCircuit_eq_some_validated hvalid k

/-! ### The verification lemma -/

section Verification

open ComputableInPolyTime

/-- The pairs of an instance `(A, i)` and a list of raw codes that certify bit `i` of the 0/1
permanent of `A` to be `b`: the first `A.length + 1` codes are circuits, the last of them
evaluates on `A` to a number with bit `i` equal to `b`, and all identity tests of the Laplace
check hold. -/
private def certified (b : Bool) :
    Set ((List (List Bool) × ℕ) × List IntArithCode) :=
  {y | (ChainCode.chainValid y.1.1.length y.2 &&
    (ChainCode.chainBit (2 ^ (y.1.1.length * y.1.1.length + 1)) y.1 y.2 == b)) = true ∧
    y ∈ {y | ∀ k < y.1.1.length + 1, ChainCode.laplaceQuery y.2 k ∈ IntPIT}}

private theorem certified_ctt :
    PolyTimeCTTReducible (encProd (encProd encBoolTable encNat) (encList encIntArithCode))
      (encIntArithCircuit 1)
      {y | ∀ k < y.1.1.length + 1, ChainCode.laplaceQuery y.2 k ∈ IntPIT} IntPIT :=
  ⟨fun y => y.1.1.length + 1, fun q => ChainCode.laplaceQuery q.1.2 q.2,
    ⟨by polytime, ChainCode.computableInPolyTime_laplaceQuery (by polytime) (by polytime)⟩,
    fun _ => Iff.rfl⟩

private theorem computableInPolyTime_certifiedGuard (b : Bool) :
    ComputableInPolyTime
      (fun y : (List (List Bool) × ℕ) × List IntArithCode =>
        ChainCode.chainValid y.1.1.length y.2 &&
          (ChainCode.chainBit (2 ^ (y.1.1.length * y.1.1.length + 1)) y.1 y.2 == b))
      (encProd (encProd encBoolTable encNat) (encList encIntArithCode)) encBool :=
  bool_and' (ChainCode.computableInPolyTime_chainValid (by polytime) (by polytime))
    (beq (ChainCode.computableInPolyTime_chainBit
      (ChainCode.computableInPolyTime_tableMod (by polytime)) (by polytime) (by polytime))
      (const b))

private theorem certified_mem_NP (hPIT : IntPIT ∈ NP (encIntArithCircuit 1)) (b : Bool) :
    certified b ∈ NP (encProd (encProd encBoolTable encNat) (encList encIntArithCode)) :=
  mem_NP_of_guard (computableInPolyTime_certifiedGuard b) (certified_ctt.mem_NP hPIT)
    fun _ => Iff.rfl

private theorem certified_mem_NSUBEXP (hPIT : IntPIT ∈ NSUBEXP (encIntArithCircuit 1))
    (b : Bool) :
    certified b ∈ NSUBEXP (encProd (encProd encBoolTable encNat) (encList encIntArithCode)) :=
  mem_NSUBEXP_of_guard (computableInPolyTime_certifiedGuard b) (certified_ctt.mem_NSUBEXP hPIT)
    fun _ => Iff.rfl

private theorem certified_sound {b : Bool} {x : List (List Bool) × ℕ}
    {codes : List IntArithCode} (h : (x, codes) ∈ certified b) :
    (ZeroOnePermanent x.1).testBit x.2 = b := by
  obtain ⟨hcheck, htest⟩ := h
  rw [Bool.and_eq_true, beq_iff_eq] at hcheck
  have hvalid := hcheck.1
  obtain ⟨C, hC⟩ := Option.isSome_iff_exists.mp
    (ChainCode.chainValid_eq_true_iff.mp hvalid x.1.length (Nat.lt_succ_self _))
  have hpoly := (forall_laplaceQuery_mem_IntPIT_iff hvalid).mp htest _ le_rfl C hC
  exact (ChainCode.chainBit_eq_testBit_of_map_eq (2 ^ (x.1.length * x.1.length + 1))
    x codes C hC le_rfl (congrArg _ hpoly)).symm.trans hcheck.2

private theorem certified_complete {b : Bool}
    {c : ∀ k, Circuit (arithSignature ℤ) (k * k) 1}
    (hc : ∀ k, (c k).polynomial 0 = (genericMatrix ℤ k).permanent)
    {x : List (List Bool) × ℕ} (hx : (ZeroOnePermanent x.1).testBit x.2 = b) :
    (x, (List.range (x.1.length + 1)).map fun k => (c k).code) ∈ certified b := by
  let codes := (List.range (x.1.length + 1)).map fun k => (c k).code
  have hcodes (k : ℕ) (hk : k ≤ x.1.length) : ChainCode.chainCircuit codes k = some (c k) := by
    rw [ChainCode.chainCircuit, List.getD_eq_getElem _ _ (by
        simpa [codes] using Nat.lt_succ_of_le hk), List.getElem_map, List.getElem_range]
    exact Circuit.ofCode_code (c k)
  have hvalid : ChainCode.chainValid x.1.length codes = true :=
    ChainCode.chainValid_eq_true_iff.mpr fun k hk => by rw [hcodes k (Nat.lt_succ_iff.mp hk)]; rfl
  refine ⟨?_, ?_⟩
  · rw [hvalid, Bool.true_and, beq_iff_eq,
      ChainCode.chainBit_eq_testBit_of_map_eq _ x codes (c x.1.length) (hcodes _ le_rfl) le_rfl
        (congrArg _ (hc x.1.length))]
    exact hx
  · exact (forall_laplaceQuery_mem_IntPIT_iff hvalid).mpr fun j hj C hC => by
      obtain rfl := Option.some.inj (hC.symm.trans (hcodes j hj))
      exact hc j

private theorem length_encList_chainCodes_le {c : ∀ k, Circuit (arithSignature ℤ) (k * k) 1}
    {B d : ℕ} (hB : ∀ k, (encIntArithCircuit 1 ⟨k * k, c k⟩).length ≤ B * (k + 1) ^ d)
    (x : List (List Bool) × ℕ) :
    (encList encIntArithCode ((List.range (x.1.length + 1)).map fun k => (c k).code)).length ≤
      ((Polynomial.X + 1) * (2 * (Polynomial.C B * (Polynomial.X + 1) ^ d) + 1)).eval
        (encProd encBoolTable encNat x).length := by
  have hlen : x.1.length ≤ (encProd encBoolTable encNat x).length :=
    (length_le_length_encList (encList encBool) x.1).trans (by enc_len [encBoolTable])
  have helem : ∀ e ∈ (List.range (x.1.length + 1)).map fun k => (c k).code,
      (encIntArithCode e).length ≤ B * (x.1.length + 1) ^ d := by
    intro e he
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp he
    have hk' : k ≤ x.1.length := Nat.lt_succ_iff.mp (List.mem_range.mp hk)
    have h1 : (encIntArithCode (c k).code).length ≤
        (encIntArithCircuit 1 ⟨k * k, c k⟩).length := by
      enc_len [Circuit.encCircuit_apply]
    exact (h1.trans (hB k)).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
  refine (length_encList_le_mul encIntArithCode (n := x.1.length + 1) (by simp) helem).trans ?_
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat]
  gcongr

private theorem setOf_testBit_eq_exists_certified
    {c : ∀ k, Circuit (arithSignature ℤ) (k * k) 1} {B d : ℕ}
    (hB : ∀ k, (encIntArithCircuit 1 ⟨k * k, c k⟩).length ≤ B * (k + 1) ^ d)
    (hc : ∀ k, (c k).polynomial 0 = (genericMatrix ℤ k).permanent) (b : Bool) :
    {x : List (List Bool) × ℕ | (ZeroOnePermanent x.1).testBit x.2 = b} =
      {x | ∃ codes, (encList encIntArithCode codes).length ≤
        ((Polynomial.X + 1) * (2 * (Polynomial.C B * (Polynomial.X + 1) ^ d) + 1)).eval
          (encProd encBoolTable encNat x).length ∧ (x, codes) ∈ certified b} :=
  Set.ext fun x =>
    ⟨fun hx => ⟨_, length_encList_chainCodes_le hB x, certified_complete hc hx⟩,
      fun ⟨_, _, hcert⟩ => certified_sound hcert⟩

private theorem setOf_zeroOnePermanent_testBit_eq_mem_NP
    (hPIT : IntPIT ∈ NP (encIntArithCircuit 1))
    (hperm : (permFamily ℤ).HasPolyBitSizeIntCircuits) (b : Bool) :
    {x : List (List Bool) × ℕ | (ZeroOnePermanent x.1).testBit x.2 = b} ∈
      NP (encProd encBoolTable encNat) := by
  obtain ⟨c, hbound, hc⟩ := hperm
  obtain ⟨B, d, hB⟩ := polynomiallyBounded_iff_le.mp hbound
  rw [setOf_testBit_eq_exists_certified hB hc b]
  exact mem_NP_setOf_exists_mem (Decoder.list intCodeDecoder) (certified_mem_NP hPIT b) _

/-- **Permanent verification, `NP` side.** If integer identity testing is in `NP` and the generic
permanent has integer circuits of polynomial bit size, then the bit graph of the 0/1 permanent
lies in `NP`. -/
theorem bitGraph_zeroOnePermanent_mem_NP (hPIT : IntPIT ∈ NP (encIntArithCircuit 1))
    (hperm : (permFamily ℤ).HasPolyBitSizeIntCircuits) :
    bitGraph encBoolTable ZeroOnePermanent ∈ NP encBits :=
  mem_NP_image decoderBoolTableNat
    (setOf_zeroOnePermanent_testBit_eq_mem_NP hPIT hperm true)

/-- **Permanent verification, `coNP` side.** Under the same hypotheses the bit graph of the 0/1
permanent lies in `coNP`: a word outside it either is not the encoding of an instance, or encodes
an instance whose requested bit is certified to be `0`. -/
theorem bitGraph_zeroOnePermanent_mem_coNP (hPIT : IntPIT ∈ NP (encIntArithCircuit 1))
    (hperm : (permFamily ℤ).HasPolyBitSizeIntCircuits) :
    bitGraph encBoolTable ZeroOnePermanent ∈ coNP encBits :=
  bitGraph_zeroOnePermanent_mem_coNP_of_false_mem_NP
    (setOf_zeroOnePermanent_testBit_eq_mem_NP hPIT hperm false)

/-- **Oracle collapse for the 0/1 permanent (polynomial regime).** If integer identity testing is
in `NP` and the generic permanent has integer circuits of polynomial bit size, then every problem
decided in polynomial time with the bits of the 0/1 permanent as an oracle lies in `NP ∩ coNP`. -/
theorem PWithOracle_bitGraph_zeroOnePermanent_subset (hPIT : IntPIT ∈ NP (encIntArithCircuit 1))
    (hperm : (permFamily ℤ).HasPolyBitSizeIntCircuits) {α : Type} (enc : α ↪ List Bool) :
    PWithOracle (bitGraph encBoolTable ZeroOnePermanent) enc ⊆ NP enc ∩ coNP enc :=
  PWithOracle_subset_NP_inter_coNP (bitGraph_zeroOnePermanent_mem_NP hPIT hperm)
    (bitGraph_zeroOnePermanent_mem_coNP hPIT hperm)

/-! ### Subexponential verification regimes -/

private theorem setOf_zeroOnePermanent_testBit_eq_mem_NSUBEXP_of_IntPIT_mem_NSUBEXP
    (hPIT : IntPIT ∈ NSUBEXP (encIntArithCircuit 1))
    (hperm : (permFamily ℤ).HasPolyBitSizeIntCircuits) (b : Bool) :
    {x : List (List Bool) × ℕ | (ZeroOnePermanent x.1).testBit x.2 = b} ∈
      NSUBEXP (encProd encBoolTable encNat) := by
  obtain ⟨c, hbound, hc⟩ := hperm
  obtain ⟨B, d, hB⟩ := polynomiallyBounded_iff_le.mp hbound
  rw [setOf_testBit_eq_exists_certified hB hc b]
  exact mem_NSUBEXP_setOf_exists_mem (Decoder.list intCodeDecoder) (certified_mem_NSUBEXP hPIT b) _

/-- **Permanent verification, subexponential `IntPIT` regime (positive side).** If integer identity
testing is in `NSUBEXP` and the generic permanent has integer circuits of polynomial bit size, then
the bit graph of the 0/1 permanent lies in `NSUBEXP`. -/
theorem bitGraph_zeroOnePermanent_mem_NSUBEXP_of_IntPIT_mem_NSUBEXP
    (hPIT : IntPIT ∈ NSUBEXP (encIntArithCircuit 1))
    (hperm : (permFamily ℤ).HasPolyBitSizeIntCircuits) :
    bitGraph encBoolTable ZeroOnePermanent ∈ NSUBEXP encBits :=
  mem_NSUBEXP_image decoderBoolTableNat
    (setOf_zeroOnePermanent_testBit_eq_mem_NSUBEXP_of_IntPIT_mem_NSUBEXP hPIT hperm true)

/-- **Permanent verification, subexponential `IntPIT` regime (complement side).** Under the same
hypotheses, the complement of the bit graph of the 0/1 permanent lies in `NSUBEXP`. -/
theorem compl_bitGraph_zeroOnePermanent_mem_NSUBEXP_of_IntPIT_mem_NSUBEXP
    (hPIT : IntPIT ∈ NSUBEXP (encIntArithCircuit 1))
    (hperm : (permFamily ℤ).HasPolyBitSizeIntCircuits) :
    (bitGraph encBoolTable ZeroOnePermanent)ᶜ ∈ NSUBEXP encBits := by
  refine compl_image_mem_NSUBEXP decoderBoolTableNat ?_
  convert setOf_zeroOnePermanent_testBit_eq_mem_NSUBEXP_of_IntPIT_mem_NSUBEXP hPIT hperm false
    using 1
  ext x
  simp

private theorem setOf_zeroOnePermanent_testBit_eq_mem_NSUBEXP_of_hasSubexp
    (hPIT : IntPIT ∈ NP (encIntArithCircuit 1))
    (hperm : (permFamily ℤ).HasSubexpBitSizeIntCircuits) (b : Bool) :
    {x : List (List Bool) × ℕ | (ZeroOnePermanent x.1).testBit x.2 = b} ∈
      NSUBEXP (encProd encBoolTable encNat) := by
  obtain ⟨c, hsubexp, hc⟩ := hperm
  refine mem_NSUBEXP_of_NP_subexp_witness (Decoder.list intCodeDecoder) (certified_mem_NP hPIT b)
    (fun _ _ => certified_sound) fun δ hδ => ?_
  obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp (hsubexp (δ / 2) (half_pos hδ))
  let B₀ : ℕ := (Finset.range K₀).sup fun k => (encIntArithCircuit 1 ⟨k * k, c k⟩).length
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp
    (((show PolynomiallyBounded fun n => 2 * B₀ + n + 1 by
        fun_prop).eventually_le_two_pow_ceil_rpow (half_pos hδ)).and
      (eventually_mul_ceil_rpow_add_le_ceil_rpow (half_lt_self hδ) hδ 2 2))
  refine ⟨N₀, fun x hx hbig => ⟨(List.range (x.1.length + 1)).map fun k => (c k).code,
    certified_complete hc hx, ?_⟩⟩
  set n := (encProd encBoolTable encNat x).length
  obtain ⟨hdom, hexp⟩ := hN₀ n hbig
  have hlen : x.1.length ≤ n :=
    (length_le_length_encList (encList encBool) x.1).trans
      (by dsimp only [n]; enc_len [encBoolTable])
  have helem : ∀ e ∈ (List.range (x.1.length + 1)).map fun k => (c k).code,
      (encIntArithCode e).length ≤ B₀ + 2 ^ ⌈(n : ℝ) ^ (δ / 2)⌉₊ := by
    intro e he
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp he
    have hk' : k ≤ n := (Nat.lt_succ_iff.mp (List.mem_range.mp hk)).trans hlen
    have h1 : (encIntArithCode (c k).code).length ≤
        (encIntArithCircuit 1 ⟨(permFamily ℤ).vars k, c k⟩).length := by
      enc_len [Circuit.encCircuit_apply]
    by_cases hkl : K₀ ≤ k
    · have hmono : ⌈(k : ℝ) ^ (δ / 2)⌉₊ ≤ ⌈(n : ℝ) ^ (δ / 2)⌉₊ :=
        Nat.ceil_mono (Real.rpow_le_rpow k.cast_nonneg (by exact_mod_cast hk') (half_pos hδ).le)
      exact (h1.trans ((hK₀ k hkl).trans (Nat.pow_le_pow_right two_pos hmono))).trans
        (Nat.le_add_left _ _)
    · have hleB : (encIntArithCircuit 1 ⟨(permFamily ℤ).vars k, c k⟩).length ≤ B₀ :=
        Finset.le_sup (f := fun k => (encIntArithCircuit 1 ⟨k * k, c k⟩).length)
          (Finset.mem_range.mpr (by omega))
      exact (h1.trans hleB).trans (Nat.le_add_right _ _)
  have hlist := length_encList_le_mul encIntArithCode (n := x.1.length + 1) (by simp) helem
  set E := ⌈(n : ℝ) ^ (δ / 2)⌉₊
  change 2 * B₀ + n + 1 ≤ 2 ^ E at hdom
  have hbound : (n + 1) * (2 * (B₀ + 2 ^ E) + 1) ≤ 2 ^ (2 * E + 2) := by
    have hnE : n + 1 ≤ 2 ^ E := by omega
    have hBE : 2 * B₀ + 1 ≤ 2 ^ E := by omega
    have hmul := Nat.mul_le_mul hnE (show 2 * (B₀ + 2 ^ E) + 1 ≤ 3 * 2 ^ E by omega)
    calc (n + 1) * (2 * (B₀ + 2 ^ E) + 1) ≤ 2 ^ E * (3 * 2 ^ E) := hmul
      _ ≤ 4 * (2 ^ E * 2 ^ E) := by nlinarith
      _ = 2 ^ (2 * E + 2) := by rw [← pow_add, pow_add]; ring
  exact hlist.trans ((Nat.mul_le_mul_right _ (by omega)).trans
    (hbound.trans (Nat.pow_le_pow_right two_pos hexp)))

/-- **Permanent verification, subexponential-circuit regime (positive side).** If integer identity
testing is in `NP` and the generic permanent has integer circuits of subexponential bit size, then
the bit graph of the 0/1 permanent lies in `NSUBEXP`. -/
theorem bitGraph_zeroOnePermanent_mem_NSUBEXP_of_hasSubexpBitSizeIntCircuits
    (hPIT : IntPIT ∈ NP (encIntArithCircuit 1))
    (hperm : (permFamily ℤ).HasSubexpBitSizeIntCircuits) :
    bitGraph encBoolTable ZeroOnePermanent ∈ NSUBEXP encBits :=
  mem_NSUBEXP_image decoderBoolTableNat
    (setOf_zeroOnePermanent_testBit_eq_mem_NSUBEXP_of_hasSubexp hPIT hperm true)

/-- **Permanent verification, subexponential-circuit regime (complement side).** Under the same
hypotheses, the complement of the bit graph of the 0/1 permanent lies in `NSUBEXP`. -/
theorem compl_bitGraph_zeroOnePermanent_mem_NSUBEXP_of_hasSubexpBitSizeIntCircuits
    (hPIT : IntPIT ∈ NP (encIntArithCircuit 1))
    (hperm : (permFamily ℤ).HasSubexpBitSizeIntCircuits) :
    (bitGraph encBoolTable ZeroOnePermanent)ᶜ ∈ NSUBEXP encBits := by
  refine compl_image_mem_NSUBEXP decoderBoolTableNat ?_
  convert setOf_zeroOnePermanent_testBit_eq_mem_NSUBEXP_of_hasSubexp hPIT hperm false using 1
  ext x
  simp

end Verification

end Cslib.Circuits.Arithmetic
