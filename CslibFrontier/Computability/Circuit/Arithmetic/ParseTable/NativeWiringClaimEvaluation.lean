/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.PhysicalCoefficient
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.PhysicalButterflyWidthNetwork
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.PreparedGlobalMonomial
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinarySelectionDecoder
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.CompressorClaims
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.PhysicalCoefficient

/-!
# Reduced diagram coefficients at the checked contraction

The original diagram coefficient reduces to the value of the actual padded butterfly
processed by the checked contraction. The same selected sum can therefore use the
terminal scalar bank over its fixed coefficient field.
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.RecordWords.NativeLinked

open Cslib.WordRAM Cslib.WordRAM.RegisterTrace BinaryChoice
open Cslib.WordRAM.RegisterTrace.Compiler LinkerWords Butterfly Butterfly.Clock
open Cslib.Circuits.Frontier.ShrinkPacking BinaryLane
open Cslib.Probability

/-- The coefficient's actual larger-clock source for the checked padded contraction. -/
noncomputable def coefficientClock {w s n p links high low degree : ℕ} {R : Type}
    [CommSemiring R] (D : Diagram p n links) (ν : Param (n * 2) s n →₀ ℕ)
    (hh : 2 ≤ high) (hd : 2 ≤ degree) (clock : ℕ)
    (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w)))
    (cap : advice.length + clock ≤ 2 ^ (high + low))
    (cmp : RowAdjacency.Family) (control : PublicControl.Family) (alu : ExactArithmetic.Family) :
    (paddedButterflyLevel hh degree).Network R :=
  let x := start w s n (2 * n - 1) p links 0 (diagramInput w (2 * n - 1) D ν)
  let row := PublicBuses.initialRow (RowAdjacency.busWidth 115 w 0 clock)
    (⟨0, x.regs⟩ : Registers 115)
  paddedButterflyPhysicalNetwork hh hd (Clock.literals high low clock advice)
    (Clock.length_literals advice cap) cmp control alu (Memory.ordinary program) row
    (fun a => (BucketTerminal.haltOne a : R))

/-- The coefficient clock is the padded butterfly network of the fixed coefficient verifier
started on the initial row of the diagram image. -/
theorem coefficientClock_eq_paddedButterfly {w s n p links high low degree : ℕ} {R : Type}
    [CommSemiring R] (D : Diagram p n links) (ν : Param (n * 2) s n →₀ ℕ)
    (hh : 2 ≤ high) (hd : 2 ≤ degree) (clock : ℕ)
    (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w)))
    (cap : advice.length + clock ≤ 2 ^ (high + low))
    (cmp : RowAdjacency.Family) (control : PublicControl.Family) (alu : ExactArithmetic.Family) :
    coefficientClock (R := R) D ν hh hd clock advice cap cmp control alu =
      paddedButterflyPhysicalNetwork hh hd (Clock.literals high low clock advice)
        (Clock.length_literals advice cap) cmp control alu (Memory.ordinary program)
        (PublicBuses.initialRow (RowAdjacency.busWidth 115 w 0 clock)
          (⟨0, (start w s n (2 * n - 1) p links 0 (diagramInput w (2 * n - 1) D ν)).regs⟩ :
            Registers 115))
        (fun a => (BucketTerminal.haltOne a : R)) := by
  rfl

private theorem terminal_cast {R : Type} [CommSemiring R] (a : Result 115) :
    (BucketTerminal.haltOne a : R) = (accepted a : R) := by
  cases a <;> rfl

/-- The original integer diagram coefficient, reduced in the coefficient ring, is the
same padded butterfly contraction with the original advice and terminal predicate. -/
theorem coeff_cast_eq_coefficientClock {w s n p links high low degree : ℕ} {R : Type}
    [CommRing R] (D : Diagram p n links) (ν : Param (n * 2) s n →₀ ℕ)
    (hn : 0 < n) (hh : 2 ≤ high) (hd : 2 ≤ degree) (hop : Fits w operandBound)
    (hf : Fits w (NativeVerifier.space s n (2 * n - 1) p + p * (2 * n - 1) + p +
      6 * ((2 * n - 1) + 1) + s + 2 * n + 2)) (hq : ∀ a, Fits w (ν a))
    (clock : ℕ) (ht : pathTicks w s n (2 * n - 1) p links ≤ clock)
    (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w))) (ha : ∀ e ∈ advice, e.1.val < 2 ^ w)
    (cap : advice.length + clock ≤ 2 ^ (high + low))
    (hm : Probe.adviceMemory advice =
      (start w s n (2 * n - 1) p links 0 (diagramInput w (2 * n - 1) D ν)).mem)
    (cmp : RowAdjacency.Family) (control : PublicControl.Family) (alu : ExactArithmetic.Family) :
    ((wiringPolynomial s (word D)).coeff ν : R) =
      (coefficientClock D ν hh hd clock advice cap cmp control alu).value := by
  let x := start w s n (2 * n - 1) p links 0 (diagramInput w (2 * n - 1) D ν)
  let regs : Registers 115 := ⟨0, x.regs⟩
  let emit := Classical.choice EventOutput.exists_family
  let addr := Classical.choice PublicWiring.exists_address
  let sel := Classical.choice PublicWiring.exists_select
  have hhigh : 0 < high := (by decide : 0 < 2).trans_le hh
  have hb := diagram_start_bounded D ν hn hf hq
  have num := Clock.contraction_paths hhigh emit addr sel
    (Classical.choice RowAdjacency.exists_family) (Classical.choice PublicControl.exists_family)
    (Classical.choice ExactArithmetic.exists_family) w (Memory.ordinary program)
    (operands_fit hop) clock regs hb.1 advice ha cap accepted
  have red := Clock.contraction_paths hhigh emit addr sel cmp control alu w _ (operands_fit hop)
    clock regs hb.1 advice ha cap (fun a => (BucketTerminal.haltOne a : R))
  rw [coeff_eq_fixedNetwork D ν hn hhigh hop hf hq clock ht advice ha cap hm,
    Int.cast_natCast, coefficientClock, paddedButterflyPhysicalNetwork_value, fixedNetwork]
  dsimp only at num red ⊢
  rw [num, red, Nat.cast_list_sum, List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a _
  cases a with
  | none => simp
  | some cfg => exact (terminal_cast cfg.result).symm


end Cslib.Circuits.Arithmetic.ParseTable.RecordWords.NativeLinked

namespace Cslib.Circuits.Frontier.ShrinkPacking.WidthNetwork

open Cslib.Circuits.Arithmetic.ParseTable CompressorClaims

variable {V E R : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [CommSemiring R]
  {src dst : E → V} (N : WidthNetwork src dst R) {k digits : ℕ}
  {Witness : V → Type} [∀ v, Finite (Witness v)]

/-- The checked terminal network evaluated at its scalar bank by the public claims and
the independent private multiplicities. The outer sum uses its actual shared edge words. -/
noncomputable def claimValue (scalar : Fin k → R)
    (test : ((e : E) → BitString (N.width e)) →
      (v : V) → Witness v → Option (Claim k digits)) :
    R :=
  ∑ bits : (e : E) → BitString (N.width e),
    ∑ claims : V → Claim k digits, (∏ v, (multiplicity (test bits v) (claims v) : R)) *
      ∏ i, scalar i ^ totals claims i

/-- A local weighted check lifts to the global public-claim contraction on the same edge words. -/
theorem value_eq_claimValue (scalar : Fin k → R)
    (test : ((e : E) → BitString (N.width e)) →
      (v : V) → Witness v → Option (Claim k digits))
    (localValue : ∀ bits v, N.tensor v bits = ∑ claim : Claim k digits,
      (multiplicity (test bits v) claim : R) * ∏ i, scalar i ^ (claim i).val) :
    N.value = N.claimValue scalar test := by
  classical
  let (v : V) : Fintype (Witness v) := Fintype.ofFinite _
  rw [value_eq_evaluate, evaluate, claimValue]
  apply Finset.sum_congr rfl
  intro bits _
  have each (v : V) : N.tensor v bits = ∑ witness,
      (test bits v witness).elim 0 (fun claim => ∏ i, scalar i ^ (claim i).val) :=
    (localValue bits v).trans (sum_by_claim (test bits v)
      (fun claim => ∏ i, scalar i ^ (claim i).val)).symm
  simp_rw [each]
  exact product_eq_claim_sum scalar (test bits)

end Cslib.Circuits.Frontier.ShrinkPacking.WidthNetwork

namespace Cslib.Circuits.Arithmetic.ParseTable.RecordWords.NativeLinked

open Cslib.WordRAM Cslib.WordRAM.RegisterTrace
open Cslib.WordRAM.RegisterTrace.Compiler LinkerWords Butterfly Butterfly.Clock
open Cslib.Circuits.Frontier.ShrinkPacking
open CompressorClaims

/-- The reduced original wiring-polynomial coefficient is the sum of the evaluated
public claim formulas at the terminal networks selected by the checked charged tapes.
The contraction premise is the original weighted splitting identity. The local premise
identifies each checked terminal tensor with its private witnesses at the actual scalar bank. -/
theorem coeff_cast_eq_selectedClaimValues {w s n p links high low degree k digits : ℕ}
    {R Tape I : Type} [CommRing R] [Fintype Tape] [Fintype I]
    {V E : I → Type} [∀ a, Fintype (V a)] [∀ a, Fintype (E a)]
    [∀ a, DecidableEq (V a)] [∀ a, DecidableEq (E a)]
    {src dst : (a : I) → E a → V a} (terminal : (a : I) → WidthNetwork (src a) (dst a) R)
    {Witness : (a : I) → V a → Type} [∀ a v, Finite (Witness a v)]
    (decoder : SelectionDecoder Tape I) (scalar : Fin k → R)
    (test : (a : I) → ((e : E a) → BitString ((terminal a).width e)) →
      (v : V a) → Witness a v → Option (Claim k digits))
    (D : Diagram p n links) (ν : Param (n * 2) s n →₀ ℕ)
    (hn : 0 < n) (hh : 2 ≤ high) (hd : 2 ≤ degree) (hop : Fits w operandBound)
    (hf : Fits w (NativeVerifier.space s n (2 * n - 1) p + p * (2 * n - 1) + p +
      6 * ((2 * n - 1) + 1) + s + 2 * n + 2)) (hq : ∀ a, Fits w (ν a))
    (clock : ℕ) (ht : pathTicks w s n (2 * n - 1) p links ≤ clock)
    (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w))) (ha : ∀ e ∈ advice, e.1.val < 2 ^ w)
    (cap : advice.length + clock ≤ 2 ^ (high + low))
    (hm : Probe.adviceMemory advice =
      (start w s n (2 * n - 1) p links 0 (diagramInput w (2 * n - 1) D ν)).mem)
    (cmp : RowAdjacency.Family) (control : PublicControl.Family) (alu : ExactArithmetic.Family)
    (split : (coefficientClock D ν hh hd clock advice cap cmp control alu).value =
      ∑ a, (terminal a).value)
    (localValue : ∀ a bits v, (terminal a).tensor v bits = ∑ claim : Claim k digits,
      (multiplicity (test a bits v) claim : R) * ∏ i, scalar i ^ (claim i).val) :
    ((wiringPolynomial s (word D)).coeff ν : R) =
      ∑ tape, (decoder.read tape).elim 0 (fun a => (terminal a).claimValue scalar (test a)) := by
  rw [coeff_cast_eq_coefficientClock D ν hn hh hd hop hf hq clock ht advice ha cap hm cmp
    control alu, split, decoder.sum_read]
  apply Finset.sum_congr rfl
  intro tape _
  cases decoder.read tape with
  | none => rfl
  | some a => exact (terminal a).value_eq_claimValue scalar (test a) (localValue a)

end Cslib.Circuits.Arithmetic.ParseTable.RecordWords.NativeLinked
