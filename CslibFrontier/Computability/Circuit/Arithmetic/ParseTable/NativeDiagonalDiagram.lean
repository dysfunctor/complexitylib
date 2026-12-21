/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.ButterflyCapacity
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeFreeDiagramWindow
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.SignedBoundaryColumn
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.SignedColumnResources
import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeRecordClock
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure

/-!
# One verifier diagram for the diagonal argument

The public program and the private checker are fixed before the input size. The physical
rectangle then supplies a common index type `BitString (R * n)` for every target. Its
coefficient parser has the same initial registers for every source and query of the given
dimensions. Only its input memory depends on those choices.
-/

public section

open Cslib.WordRAM.RegisterTrace.Compiler.Butterfly (laneBits capacity_laneBits)

namespace Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob

open Cslib.WordRAM Cslib.WordRAM.RegisterTrace
open Cslib.WordRAM.RegisterTrace.Compiler Cslib.WordRAM.RegisterTrace.Compiler.PublicCount
open Cslib.WordRAM.RegisterTrace.Compiler.PairSweep
open Cslib.WordRAM.RegisterTrace.Compiler.LinkerWords
open Cslib.WordRAM.RegisterTrace.Compiler.PublicWiring
open Cslib.WordRAM.RegisterTrace.Jobs
open Cslib.WordRAM.Probe.NativeTraceCheck
open RecordWords RecordWords.NativeLinked Filter

/-- The advice-dependent part of the total gate-window cost can be absorbed after the
polynomial description budget has been chosen. The same exponents work for every fixed
overhead constant. -/
theorem eventually_window_advice_le {b σ ρ : ℝ} (hb : b < 1) (hσ : 0 < σ) (hσρ : σ < ρ)
    {w desc : ℕ → ℕ} (hw : PolynomiallyBounded w) (hd : PolynomiallyBounded desc) (C : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      let R : ℕ := 2 ^ ⌈(n : ℝ) ^ ρ⌉₊
      let M := ⌊(2 : ℝ) ^ ((n : ℝ) ^ σ)⌋₊ + n + w n
      ∀ L ≤ desc M, C * (w n + 1) ^ 4 * ((6 * n + 144) * L) ≤
        ⌊(R : ℝ) * (n : ℝ) ^ (1 - b)⌋₊ / 16 := by
  let p (M : ℕ) := C * (M + 1) ^ 4 * ((6 * M + 144) * desc M)
  have hp : PolynomiallyBounded p := by unfold p; fun_prop
  filter_upwards [eventually_border_resource_le hσ hσρ hw hp 16,
    eventually_copy_le_short_clock hb 1] with n hr hs
  intro R M L hL
  have hwM : w n ≤ M := by unfold M; omega
  have hnM : n ≤ M := by unfold M; omega
  have h : C * (w n + 1) ^ 4 * ((6 * n + 144) * L) ≤ p M := by unfold p; gcongr
  have hR : 16 * p M ≤ R := hr
  have hh := hs R
  omega

/-- The large clock pays for the parser and leaves at least half the lane capacity
for the literal input. The lower bound on `n` absorbs the fixed 21 ticks even when
the parameter budget vanishes. -/
theorem diagonal_parser_capacity {n R wc M U : ℕ} (low : ℕ) {b : ℝ}
    (hn : 4096 ≤ n) (hR : 1 ≤ R) (hc : columnParameterBudget M ≤ R)
    (hw : ((84 * wc + 419 : ℕ) : ℝ) ≤ (n : ℝ) ^ b)
    (hu : (R : ℝ) * (n : ℝ) ^ (1 + b) ≤ (U : ℝ))
    (hbits : (n * R) ^ 4 ≤ 2 ^ wc) :
    R * n * (84 * wc + 418) + 14 * columnParameterBudget M + 21 ≤ U ∧
    R * (2 * n - 1) * 6 + R * n + columnParameterBudget M + U ≤
      2 ^ (laneBits (2 * U) low + low) ∧
    R * (2 * n) ≤ 2 ^ wc := by
  have hsmall := Nat.mul_le_mul_left R hn
  have hfixed : 14 * columnParameterBudget M + 21 ≤ R * n := by omega
  have htime : R * n * (84 * wc + 419) ≤ U := by
    apply (Nat.cast_le (α := ℝ)).mp
    rw [Nat.cast_mul, Nat.cast_mul]
    rw [Real.rpow_add (by positivity : (0 : ℝ) < n), Real.rpow_one, ← mul_assoc] at hu
    exact (mul_le_mul_of_nonneg_left hw (by positivity)).trans hu
  have heq : R * n * (84 * wc + 419) = R * n * (84 * wc + 418) + R * n := by ring
  refine ⟨?_, ?_, ?_⟩
  · rw [Nat.add_assoc]
    exact (Nat.add_le_add_left hfixed _).trans (heq.ge.trans htime)
  · have h14 : R * n * 14 ≤ U :=
      (Nat.mul_le_mul_left _ (by omega : 14 ≤ 84 * wc + 419)).trans htime
    have h2n : R * (2 * n - 1) ≤ 2 * (R * n) :=
      (Nat.mul_le_mul_left R (Nat.sub_le _ _)).trans_eq (by ring)
    exact le_trans (by omega) (capacity_laneBits (2 * U) low).1
  · have hx : 2 ≤ n * R := (by omega : 2 ≤ n).trans (Nat.le_mul_of_pos_right n hR)
    calc
      R * (2 * n) = 2 * (n * R) := by ring
      _ ≤ (n * R) ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ hx
      _ ≤ (n * R) ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
      _ ≤ _ := hbits

/-- The parser charges one linker pass for the genuine links and all free exterior sites. -/
private theorem free_pathTicks_le {R n links free : ℕ} (F : FreeDiagram R n links free)
    (w s : ℕ) (hn : 0 < n) :
    pathTicks w s n (2 * n - 1) R (links + free) ≤
      R * n * (84 * w + 418) + 14 * counterSpan (n * 2) s n + 21 := by
  have h := NativeVerifier.pathTicks_parse_le w s n R hn
  have hl := F.links_add_free_le
  unfold pathTicks LinkerWords.ticks
  rw [show R * n * (84 * w + 418) = R * n * (84 * w + 398) + 20 * (R * n) by ring]
  omega

/-- The length of the linker pass computed from the empty advice slice. It is available
before the static table containing the initial register row is serialized. -/
@[expose] def diagonalLinkCount
    (emit : EventOutput.Family) (addr : AddressFamily) (sel : SelectFamily)
    (cmp : RowAdjacency.Family) (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    {r : ℕ} (w n t : ℕ) (p : List (Instruction .exact r)) (pc : ℕ)
    (dst : Fin 23) (adviceLen : ℕ) : ℕ :=
  let D := augmentedDagSlice emit addr sel cmp family alu w n t p pc dst adviceLen 0 [] []
  2 * (D.cache.arity D.root + D.cache.outputCount D.root) +
    processorCount (w + 1) n t * (n / 8) + augFreeSiteCount r (w + 1) n t pc (D.cache.size D.root)

/-- Every advice list of a given length gives the same starting row for the coefficient
parser, including its link counter. This permits storing that row in the advice itself. -/
theorem diagonal_start_regs
    (emit : EventOutput.Family) (addr : AddressFamily) (sel : SelectFamily)
    (cmp : RowAdjacency.Family) (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    {r : ℕ} (w n t : ℕ) (p : List (Instruction .exact r)) (s : Registers r)
    (advice : List (Fin (2 ^ ((w + 1) + 1)) × Fin (2 ^ (w + 1))))
    (dst : Fin 23) (h : WriterFits r (w + 1) n t)
    (wc sz R base len : ℕ) (hlen : advice.length = len) (mem : ℕ → ℕ) :
    let C := augmentedGraphCircuit emit addr sel cmp family alu w n t p s advice dst h
    let links := 2 * (consumerLayout C base).count + processorCount (w + 1) n t * (n / 8)
    let free := augFreeSiteCount r (w + 1) n t s.pc C.size
    (start wc sz n (2 * n - 1) R (links + free) 0 mem).regs =
      (start wc sz n (2 * n - 1) R
        (diagonalLinkCount emit addr sel cmp family alu w n t p s.pc dst len) 0
        (fun _ => 0)).regs := by
  intro C links free
  obtain ⟨hsize, _, hcount⟩ := augEmptyDag_cache_eq emit addr sel cmp family alu w n t p s
    advice dst h
  have heq : diagonalLinkCount emit addr sel cmp family alu w n t p s.pc dst len =
      links + free := by
    rw [← hlen]
    unfold diagonalLinkCount
    dsimp only
    rw [hsize, hcount]
    rfl
  rw [heq, ← start_replace_mem (mem := fun _ => 0)]

/-- Uniform capacities for every monomial query of the given diagram. The three numeric
bounds are the parser, workspace and literal-tape bounds in the diagonal reservation. -/
theorem diagonal_freeDiagram_fits {n R links free sz wc U high low : ℕ}
    (F : FreeDiagram R n links free) (hn : 0 < n)
    (hparser : R * n * (84 * wc + 418) + 14 * columnParameterBudget (sz + n + wc) + 21 ≤ U)
    (hspace : Fits wc (NativeVerifier.space sz n (2 * n - 1) R + R * (2 * n - 1) + R +
      6 * ((2 * n - 1) + 1) + sz + 2 * n + 2))
    (hcap : R * (2 * n - 1) * 6 + R * n + columnParameterBudget (sz + n + wc) + U ≤
      2 ^ (high + low)) :
    4 * (links + free) ≤ R * (2 * n - 1) * 6 ∧
    pathTicks wc sz n (2 * n - 1) R (links + free) ≤ U ∧
    ∃ hlen : (NativeVerifier.packedLayout sz n (2 * n - 1) R).leaves ≤ 2 ^ wc,
      ∀ {L : ℕ}, L ≤ R * (2 * n - 1) → ∀ m : Param (n * 2) sz n → Fin (L + 1),
        let ν := codedExponent m
        (∀ a, Fits wc (ν a)) ∧
        ∃ hb : ∀ a, Fits wc (freeDiagramInput (2 * n - 1) F ν a),
          (literalAdvice _ hlen (freeDiagramInput (2 * n - 1) F ν) (fun a _ => hb a)).length + U ≤
            2 ^ (high + low) := by
  have hspan : counterSpan (n * 2) sz n ≤ columnParameterBudget (sz + n + wc) := by
    rw [counterSpan_eq_card]
    exact card_signedColumnParam_le (by omega) (by omega)
  have hlen := (adviceLength_bounds wc sz n (2 * n - 1) R (links + free)).1
  refine ⟨F.endpoint_tape_le, (free_pathTicks_le F wc sz hn).trans (by omega),
    (hspace.of_le (hlen.trans (by omega))).le, ?_⟩
  intro L hL m ν
  have hq : ∀ a, Fits wc (ν a) := by
    intro a
    dsimp only [ν]
    rw [codedExponent_apply]
    exact hspace.of_le ((Nat.le_of_lt_succ (m a).isLt).trans (by omega))
  refine ⟨hq, freeDiagramInput_fits wc _ F ν (hspace.of_le (by omega))
    (hspace.of_le (by omega)) (hspace.of_le (by omega)) (hspace.of_le (by omega)) hq, ?_⟩
  simp only [literalAdvice, List.length_ofFn, NativeVerifier.packedLayout]
  omega

end Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob
