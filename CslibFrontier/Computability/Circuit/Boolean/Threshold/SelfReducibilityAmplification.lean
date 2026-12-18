/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.ACC0.Basic
public import CslibFrontier.Computability.Circuit.Boolean.DepthClasses
public import CslibFrontier.Computability.Circuit.Boolean.Multiplicity
public import CslibFrontier.Computability.Circuit.Boolean.Oracle.LocalCircuit
public import CslibFrontier.Computability.Circuit.FanIn
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Computability.Circuit.Boolean.ACC0.Simulation
import CslibFrontier.Computability.Circuit.Boolean.BarringtonClass
import CslibFrontier.Computability.Circuit.Boolean.Simps
import CslibFrontier.Computability.Circuit.Boolean.TCSubsetNC
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.IntervalCases

/-!
# Amplifying lower bounds by means of self-reducibility

Allender and Koucký show that for problems admitting linear-size *strong downward self-reductions*—
bounded-depth circuits that compute the `n`-bit slice using oracle gates for slices of length at
most `n ^ ε`—membership in a constant-depth circuit class such as `TC⁰` or `ACC⁰` forces circuits
of size `O(n ^ (1 + ε'))` for *every* `ε' > 0` [AllenderKoucky2010, Section 4, Theorem 16, p. 18].
By contraposition, a single lower bound of `Ω(n ^ (1 + ε'))` with an exponent `ε' > 0` independent
of the circuit depth amplifies immediately to a superpolynomial lower bound and separates the
circuit classes [AllenderKoucky2010, Section 4, Corollary 17, p. 18]. Because strong downward
self-reducibility fails for random Boolean functions, such a two-step separation strategy is not
blocked by the Razborov–Rudich natural proofs barrier [AllenderKoucky2010].

This module formalizes:

1. **Wire count and polynomial-wire constant-depth classes (`Circuit.totalFanIn`,
   `ConstDepthWires`, `TC0Wires`).** Following
   [AllenderKoucky2010, Section 2.1, ECCC TR08-038 Revision 2, pp. 4–5], `Circuit.totalFanIn` (in
   `CslibFrontier/Computability/Circuit/FanIn.lean`) sums the arities (multi-graph incoming wires)
   of all gates in `C`. In `AC⁰` and `AC⁰[q]`, reducing repeated wires keeps gate count and depth
   while bounding wires polynomially (`AC0_eq_constDepthWires`, `AC0Mod_eq_constDepthWires`). For
   threshold and majority circuits, `TC0Wires` agrees between the majority and unweighted-threshold
   bases (`TC0Wires_eq_constDepthWires_threshold`) and satisfies
   `AC0 ⊂ ACC0 ⊆ TC0Wires ⊆ TC0 ⊆ NC 1` [AllenderKoucky2010].
2. **Pure and threshold downward self-reducibility and amplification (`PureDownwardSelfReducible`,
   `StronglyDownwardSelfReducible`, `Threshold.OracleOp`, `Threshold.DownwardSelfReducible`).**
   Iterating a single `O(n ^ (1 / 2))`-query pure self-reduction of adaptivity at most `2` yields
   `StronglyDownwardSelfReducible A id` with depth `O(1 / ε)`
   (`StronglyDownwardSelfReducible.of_sqrt_step`, after [AllenderKoucky2010]). Inlining a
   polynomial-size constant-depth family into the `n ^ ε` self-reduction proves Allender–Koucký's
   amplification theorem [AllenderKoucky2010, Theorem 16, p. 18] both for wire count and gate count
   (`StronglyDownwardSelfReducible.exists_constDepthWires_le`,
   `StronglyDownwardSelfReducible.exists_constDepth_size_le`), as well as for threshold-oracle
   self-reductions (`Threshold.exists_totalFanIn_le_of_downwardSelfReducible`,
   `Threshold.exists_size_le_of_downwardSelfReducible`), together with their contrapositive lower
   bound amplifications against `TC0`, `TC0Wires`, and `ACC0`
   [AllenderKoucky2010, Corollary 17, p. 18].
3. **Unconditional explicit self-reducible families and `TC⁰ ⊂ NC¹` / `ACC⁰ ⊂ NC¹` bridges.**
   Every binary-encoded identity word problem `groupWordLanguage enc` over a group with an
   injective `k`-bit encoding lies in `NC 1` and satisfies
   `StronglyDownwardSelfReducible (groupWordLanguage enc) id` (`groupWordLanguage_mem_NC_one`,
   `stronglyDownwardSelfReducible_groupWordLanguage`, after
   [AllenderKoucky2010, Proposition 7, ECCC TR08-038 Revision 2, p. 11], using the language itself
   as oracle in place of a multi-bit product oracle). Instantiating at `Multiplicative (ZMod 2)`
   proves strong downward self-reducibility of `parity` (`stronglyDownwardSelfReducible_parity`,
   [AllenderKoucky2010]) and compresses `parity`'s threshold-circuit wire count unconditionally from
   `O(n ^ 2)` to `O(n ^ (1 + ε))` for every `ε > 0` (`Threshold.exists_parity_totalFanIn_rpow_le`).
   Instantiating at `Equiv.Perm (Fin 5)` gives the `S₅` word language `s5WordLanguage`
   [AllenderKoucky2010, Section 2.2, ECCC TR08-038 Revision 2, p. 7], complete for `NC 1` via
   Barrington's theorem [Barrington1989], yielding Allender–Koucký's separation implications
   [AllenderKoucky2010, Corollary 17(1), p. 18]: a depth-independent `Ω(n ^ (1 + ε))` lower bound
   on `s5WordLanguage` implies `TC0 ⊂ NC 1` (gate count) and `TC0Wires ⊂ NC 1` (wire count), and a
   per-modulus depth-independent `Ω(n ^ (1 + ε))` wire lower bound for every `q ≥ 2` implies
   `ACC0 ⊂ NC 1`.

**Model note.** All circuit classes (`AC0`, `ACC0`, `TC0`, `TC0Wires`, `NC 1`) and self-reductions
here are nonuniform, matching the nonuniform case of
[AllenderKoucky2010, Section 2.1, ECCC TR08-038 Revision 2, pp. 4–5]. Note that `TC0` in
`CslibFrontier/Computability/Circuit/Boolean/TC0.lean` bounds only gate count (`ConstDepth`) and
permits unbounded gate fan-in and wire multiplicity (`LT⁰`), whereas `TC0Wires` enforces polynomial
wire count (`Circuit.totalFanIn`), matching Allender–Koucký's wire-count measure for `TC⁰`; both
satisfy `TC0Wires ⊆ TC0 ⊆ NC 1` via `TC0_subset_NC_one`. In `groupWordLanguage enc`, invalid
`k`-bit blocks are decoded to `1 : G`, trailing `|w| % k` bits are ignored, and inputs with
`|w| < k` (or any input when `k = 0`) have empty block product `1` (hence are accepted).

**Relation to other word-problem formalizations.**
`Cslib.Complexity.wordProblemS5`
(`CslibFrontier/Computability/Complexity/Problems/WordProblem.lean`) encodes `S₅` elements as
`25`-bit `5 × 5` permutation matrices, prepends a target permutation `(m, m₁, …, mₙ)` for
`m = m₁ ⋯ mₙ`, and rejects malformed words;
`CslibFrontier/Computability/Circuit/Boolean/Oracle/WordProblem.lean` proves downward
self-reducibility of monoid and `S₅` word problems using an auxiliary multi-bit product oracle
(`productBits`). By contrast, `groupWordLanguage enc` here is parametric over an arbitrary group
`G` and injective `k`-bit encoding `enc : G ↪ BitString k` (instantiated uniformly for both
`parity` at `k = 1` and `s5WordLanguage` at the `15`-bit encoding `encPermFive`), tests identity
products `g₁ ⋯ gₘ = 1` with total padding semantics at every length `n`, and establishes *pure*
strong downward self-reducibility using the language itself as oracle.

## Main definitions

* `Cslib.Circuits.Boolean.ConstDepthWires`, `Cslib.Circuits.Boolean.TC0Wires`: constant-depth
  circuits with polynomially bounded gate and wire counts.
* `Cslib.Circuits.Boolean.PureDownwardSelfReducible`,
  `Cslib.Circuits.Boolean.StronglyDownwardSelfReducible`: pure and strong downward self-reducibility
  [AllenderKoucky2010, Section 3, Definitions 4–5, p. 10].
* `Cslib.Circuits.Boolean.Threshold.OracleOp`,
  `Cslib.Circuits.Boolean.Threshold.oracleSignature`,
  `Cslib.Circuits.Boolean.Threshold.oracleInterpretation`,
  `Cslib.Circuits.Boolean.Threshold.DownwardSelfReducible`: threshold-circuit downward
  self-reducibility [AllenderKoucky2010].
* `Cslib.Circuits.Boolean.groupWordLanguage`, `Cslib.Circuits.Boolean.encPermFive`,
  `Cslib.Circuits.Boolean.s5WordLanguage`: binary-encoded finite-group word languages and the `S₅`
  word language.

## Main results

* `Cslib.Circuits.Boolean.AC0_eq_constDepthWires`,
  `Cslib.Circuits.Boolean.AC0Mod_eq_constDepthWires`,
  `Cslib.Circuits.Boolean.TC0Wires_eq_constDepthWires_threshold`,
  `Cslib.Circuits.Boolean.ACC0_subset_TC0Wires`,
  `Cslib.Circuits.Boolean.TC0Wires_subset_NC_one`: wire-bounded class characterizations and
  inclusions [AllenderKoucky2010].
* `Cslib.Circuits.Boolean.StronglyDownwardSelfReducible.of_sqrt_step`: iterating an `O(√n)`-query
  pure self-reduction of adaptivity at most `2` gives strong downward self-reducibility of depth
  `O(1 / ε)` and linear gate/wire count.
* `Cslib.Circuits.Boolean.StronglyDownwardSelfReducible.exists_constDepthWires_le`,
  `Cslib.Circuits.Boolean.StronglyDownwardSelfReducible.exists_constDepth_size_le`:
  Allender–Koucký upper-bound compression to `O(s n · n ^ ε)` wires and gates
  [AllenderKoucky2010, Theorem 16, p. 18].
* `Cslib.Circuits.Boolean.Threshold.exists_totalFanIn_le_of_downwardSelfReducible`,
  `Cslib.Circuits.Boolean.Threshold.exists_size_le_of_downwardSelfReducible`: amplification for
  bounded-depth threshold downward self-reductions.
* `Cslib.Circuits.Boolean.notMem_TC0_of_size_lower_bound`,
  `Cslib.Circuits.Boolean.notMem_TC0Wires_of_totalFanIn_lower_bound`,
  `Cslib.Circuits.Boolean.notMem_ACC0_of_totalFanIn_lower_bound`: contrapositive lower-bound
  amplification from `Ω(n ^ (1 + ε))` to class non-membership
  [AllenderKoucky2010, Corollary 17, p. 18].
* `Cslib.Circuits.Boolean.groupWordLanguage_mem_NC_one`,
  `Cslib.Circuits.Boolean.stronglyDownwardSelfReducible_groupWordLanguage`: finite-group word
  problems lie in `NC 1` and are strongly downward self-reducible (after
  [AllenderKoucky2010, Proposition 7, ECCC TR08-038 Revision 2, p. 11]).
* `Cslib.Circuits.Boolean.stronglyDownwardSelfReducible_parity`,
  `Cslib.Circuits.Boolean.parity_mem_TC0Wires`,
  `Cslib.Circuits.Boolean.Threshold.exists_parity_totalFanIn_rpow_le`: unconditional strong downward
  self-reducibility and `O(n ^ (1 + ε))` threshold wire bound for `parity` [AllenderKoucky2010].
* `Cslib.Circuits.Boolean.s5WordLanguage_mem_NC_one`,
  `Cslib.Circuits.Boolean.s5WordLanguage_notMem_AC0`,
  `Cslib.Circuits.Boolean.stronglyDownwardSelfReducible_s5WordLanguage`,
  `Cslib.Circuits.Boolean.TC0_ssubset_NC_one_of_s5WordLanguage_size_lower_bound`,
  `Cslib.Circuits.Boolean.TC0Wires_ssubset_NC_one_of_s5WordLanguage_totalFanIn_lower_bound`,
  `Cslib.Circuits.Boolean.ACC0_ssubset_NC_one_of_s5WordLanguage_totalFanIn_lower_bound`:
  Allender–Koucký separation bridges [AllenderKoucky2010, Corollary 17(1), p. 18] strictly
  separating `TC⁰` (gate- and wire-bounded) and `ACC⁰` from `NC¹` from depth-independent
  `Ω(n ^ (1 + ε))` lower bounds on `s5WordLanguage`.

## References

* [E. Allender, M. Koucký, *Amplifying Lower Bounds by Means of Self-Reducibility*]
  [AllenderKoucky2010]
* [D. A. M. Barrington, *Bounded-width polynomial-size branching programs recognize exactly those
  languages in NC¹*][Barrington1989]
-/

public section

namespace Cslib.Circuits.Boolean

open Filter Finset Cslib.BranchingPrograms

/-! ### Wire-bounded constant-depth circuit classes -/

/-- **Wire-bounded constant-depth class**
[AllenderKoucky2010, Section 2.1, ECCC TR08-038 Revision 2, pp. 4–5]: languages decided at every
input length by circuits over `I` of constant depth and polynomially bounded gate and wire counts.
-/
@[expose] def ConstDepthWires {σ : Signature} (I : Interpretation σ Bool) : Set (Language Bool) :=
  {L | ∃ (d : ℕ) (s : ℕ → ℕ), PolynomiallyBounded s ∧ ∀ n,
    ∃ C : Circuit σ n 1, C.Computes I (single (L.slice n)) ∧
      C.depth ≤ d ∧ C.size ≤ s n ∧ C.totalFanIn ≤ s n}

/-- Every language in `ConstDepthWires I` belongs to `ConstDepth I`. -/
theorem ConstDepthWires.subset_constDepth {σ : Signature} {I : Interpretation σ Bool} :
    ConstDepthWires I ⊆ ConstDepth I :=
  fun _ ⟨d, s, hs, hC⟩ => ConstDepth.mem_iff.2
    ⟨d, s, hs, fun n => let ⟨C, hc, hd, hsz, _⟩ := hC n; ⟨C, hc, hd, hsz⟩⟩

/-- A meaning-preserving map of signatures embeds wire-bounded constant-depth classes. -/
theorem ConstDepthWires.mono {σ τ : Signature} (φ : σ.Hom τ)
    {I : Interpretation σ Bool} {J : Interpretation τ Bool} [φ.Preserves I J] :
    ConstDepthWires I ⊆ ConstDepthWires J := by
  rintro L ⟨d, s, hs, hC⟩
  refine ⟨d, s, hs, fun n => ?_⟩
  obtain ⟨C, hc, hd, hsz, hw⟩ := hC n
  exact ⟨C.mapOp φ, hc.mapOp, C.depth_mapOp.trans_le hd,
    C.size_mapOp.trans_le hsz, (C.totalFanIn_mapOp φ).trans_le hw⟩

/-- **Nonuniform `TC⁰` with polynomial wire count**
[AllenderKoucky2010, Section 2.1, ECCC TR08-038 Revision 2, pp. 4–5]: constant-depth majority
circuits of polynomially bounded gate and wire count. -/
@[expose] def TC0Wires : Set (Language Bool) :=
  ConstDepthWires (Unbounded.extInterpretation majority)

/-- `TC0Wires ⊆ TC0`. -/
theorem TC0Wires_subset_TC0 : TC0Wires ⊆ TC0 :=
  ConstDepthWires.subset_constDepth

/-- `AC⁰` equals wire-bounded `AC⁰`: deduplicating each gate's inputs keeps depth and gate count
while bounding wire count by `C.size * (n + C.size)`. -/
theorem AC0_eq_constDepthWires : AC0 = ConstDepthWires Unbounded.interpretation := by
  refine Set.Subset.antisymm (fun L hL => ?_) ConstDepthWires.subset_constDepth
  obtain ⟨d, s, hs, hC⟩ := ConstDepth.mem_iff.1 hL
  refine ⟨d, fun n => s n + s n * (n + s n), by fun_prop, fun n => ?_⟩
  obtain ⟨C, hc, hd, hsz⟩ := hC n
  refine ⟨Unbounded.dedup C, fun x => (congrFun (Unbounded.eval_dedup C) x).trans (hc x),
    (Unbounded.depth_dedup_le C).trans hd, ?_, ?_⟩
  · rw [Unbounded.size_dedup]
    beta_reduce
    omega
  · have hw : (Unbounded.dedup C).totalFanIn ≤ C.size * (n + C.size) := by
      rw [Circuit.totalFanIn, Program.cost_eq_sum]
      calc ∑ k : Fin (Unbounded.dedup C).size,
            Unbounded.signature.Arity (((Unbounded.dedup C).program.lines k).op)
          ≤ ∑ _k : Fin (Unbounded.dedup C).size, (n + C.size) :=
            sum_le_sum fun k _ => Unbounded.arity_lines_dedup_le C k
        _ = C.size * (n + C.size) := by
            rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, Unbounded.size_dedup]
    have hmul : C.size * (n + C.size) ≤ s n * (n + s n) :=
      Nat.mul_le_mul hsz (Nat.add_le_add_left hsz n)
    beta_reduce
    omega

/-- Simulating `Unbounded.multCircuit` for a symmetric gate family `f` (realized via `G` on input
count and Hamming weight) by constant-depth circuits with polynomially bounded gate and wire counts
places `ConstDepth (Unbounded.extInterpretation f)` inside `ConstDepthWires J`. -/
theorem ConstDepthWires.of_multSimulation {τ : Signature} {J : Interpretation τ Bool}
    {f : ∀ m, BooleanFunction m} {G : ℕ → ℕ → Bool}
    (hf : ∀ m x, f m x = G m (BitString.weight x))
    (impl : ∀ op : Unbounded.MultOp, Circuit τ (Unbounded.multSignature.Arity op) 1)
    (himpl : ∀ op, (impl op).Computes J (single (Unbounded.multInterpretation G op)))
    {D : ℕ} {S : ℕ → ℕ} (hS : Monotone S) (hS_poly : PolynomiallyBounded S)
    (hD : ∀ op, (impl op).depth ≤ D)
    (hsz : ∀ op, (impl op).size ≤ S (Unbounded.multSignature.Arity op))
    (hw : ∀ op, (impl op).totalFanIn ≤ S (Unbounded.multSignature.Arity op)) :
    ConstDepth (Unbounded.extInterpretation f) ⊆ ConstDepthWires J := by
  rintro L hL
  obtain ⟨d, s, hs, hC⟩ := ConstDepth.mem_iff.1 hL
  refine ⟨D * d, fun n => s n * S (n + s n), by fun_prop, fun n => ?_⟩
  obtain ⟨C, hc, hd, hszC⟩ := hC n
  have hsum : ∀ (cost : ∀ {k}, Circuit τ k 1 → ℕ),
      (∀ op, cost (impl op) ≤ S (Unbounded.multSignature.Arity op)) →
      (Unbounded.multCircuit C).program.cost (fun op => cost (impl op)) ≤
        C.size * S (n + C.size) := fun cost hcost => by
    rw [Program.cost_eq_sum]
    refine (Finset.sum_le_card_nsmul _ _ (S (n + C.size))
      fun (k : Fin (Unbounded.multCircuit C).size) _ =>
        (hcost _).trans (hS (Unbounded.arity_lines_multCircuit_le C k))).trans_eq ?_
    rw [card_univ, Fintype.card_fin, smul_eq_mul, Unbounded.size_multCircuit]
  have hmul : C.size * S (n + C.size) ≤ s n * S (n + s n) :=
    Nat.mul_le_mul hszC (hS (Nat.add_le_add_left hszC n))
  refine ⟨(Unbounded.multCircuit C).simulate impl, fun x => ?_, ?_,
    (Circuit.size_simulate _ _ ▸ hsum (·.size) hsz).trans hmul,
    (Circuit.totalFanIn_simulate _ _ ▸ hsum (·.totalFanIn) hw).trans hmul⟩
  · have he := Circuit.eval_simulate (Unbounded.multCircuit C) impl himpl
    have hm := Unbounded.eval_multCircuit hf C
    exact (congrFun he x).trans ((congrFun hm x).trans (hc x))
  · exact (Circuit.depth_simulate_le _ _).trans
      (((Unbounded.multCircuit C).depthWith_le_mul_depth fun _ => hD _).trans
        (Nat.mul_le_mul_left D ((Unbounded.depth_multCircuit_le C).trans hd)))

/-- Replacing a `MultOp` gate by one `MOD_q` gate with wire multiplicities reduced mod `q`. -/
private def modReduceOp (q : ℕ) : (op : Unbounded.MultOp) →
    Circuit Unbounded.extSignature (Unbounded.multSignature.Arity op) 1
  | .ac op => Circuit.oneGate (σ := Unbounded.extSignature) (.ac op) id
  | .gate _ mult => Circuit.oneGate (σ := Unbounded.extSignature) (.gate _)
      (Unbounded.expandIndex fun i => Unbounded.modMult q (mult i))

/-- `AC⁰[q]` equals wire-bounded `AC⁰[q]`: reducing each wire's multiplicity modulo `q` preserves
gate count and depth while bounding wire count by `C.size * max q 1 * (n + C.size)`. -/
theorem AC0Mod_eq_constDepthWires (q : ℕ) :
    AC0Mod q = ConstDepthWires (Unbounded.extInterpretation (modGate q)) := by
  refine Set.Subset.antisymm ?_ ConstDepthWires.subset_constDepth
  refine ConstDepthWires.of_multSimulation (Unbounded.modGate_eq_modCount q) (modReduceOp q) ?_
    (D := 1) (S := fun a => max q 1 * a + 1)
    (fun _ _ h => by dsimp only; gcongr) (by fun_prop) ?_ ?_ ?_
  · intro op x
    funext o
    rw [Subsingleton.elim o 0]
    cases op with
    | ac _ => rfl
    | gate N mult =>
      simp only [modReduceOp, single_apply, Unbounded.multInterpretation_gate, Unbounded.modCount]
      change decide (BitString.weight (x ∘ Unbounded.expandIndex _) % q ≠ 0) = _
      rw [Unbounded.weight_comp_expandIndex, decide_eq_decide]
      exact Unbounded.multWeight_modMult_mod_ne_zero_iff q mult x
  · intro op
    cases op <;> exact (Circuit.depth_oneGate _ _).le
  · intro op
    cases op <;> simp only [modReduceOp, Circuit.size_oneGate] <;> exact Nat.le_add_left 1 _
  · intro op
    cases op with
    | ac op =>
      have hw : (modReduceOp q (.ac op)).totalFanIn = op.arity :=
        Circuit.cost_program_oneGate (σ := Unbounded.extSignature) (.ac op) id _
      rw [hw]
      exact (Nat.le_mul_of_pos_left _ (lt_of_lt_of_le zero_lt_one (le_max_right q 1))).trans
        (Nat.le_succ _)
    | gate N mult =>
      have hw : (modReduceOp q (.gate N mult)).totalFanIn =
          ∑ i : Fin N, Unbounded.modMult q (mult i) :=
        Circuit.cost_program_oneGate (σ := Unbounded.extSignature) (.gate _) _ _
      rw [hw]
      exact ((Finset.sum_le_card_nsmul _ _ (max q 1) fun _ _ => Unbounded.modMult_le q _).trans_eq
        (by rw [card_univ, Fintype.card_fin, smul_eq_mul, mul_comm])).trans (Nat.le_succ _)

/-- A constant circuit over any basis extending `Unbounded.signature` has zero wires. -/
private theorem totalFanIn_constCircuit {τ : Signature} (φ : Unbounded.signature.Hom τ) {n : ℕ}
    (b : Bool) : (Unbounded.constCircuit (n := n) φ b).totalFanIn = 0 := by
  cases b <;>
    rw [Unbounded.constCircuit, Circuit.totalFanIn_mapOp, Circuit.totalFanIn,
      Circuit.cost_program_oneGate]

private theorem totalFanIn_padCircuit {τ : Signature} (φ : Unbounded.signature.Hom τ)
    (n a : ℕ) : (padCircuit φ n a).totalFanIn = 0 := by
  dsimp only [padCircuit, Circuit.totalFanIn]
  rw [Circuit.cost_program_append, Circuit.cost_program_comp, Circuit.cost_program_append,
    Circuit.cost_program_wiring]
  change 0 + ((Unbounded.constCircuit φ true (n := n)).totalFanIn +
    (Unbounded.constCircuit φ false (n := n)).totalFanIn + 0) = 0
  rw [totalFanIn_constCircuit, totalFanIn_constCircuit]

private theorem totalFanIn_thresholdCircuitOfMajority {τ : Signature}
    (φ : Unbounded.signature.Hom τ) {n : ℕ} (M : Circuit τ (n + (n + 2)) 1) (k : ℕ) :
    (thresholdCircuitOfMajority φ M k).totalFanIn = M.totalFanIn := by
  dsimp only [thresholdCircuitOfMajority, Circuit.totalFanIn]
  rw [Circuit.cost_program_comp]
  change (padCircuit φ n (n + 1 - k)).totalFanIn + M.totalFanIn = M.totalFanIn
  rw [totalFanIn_padCircuit, zero_add]

private theorem totalFanIn_exactlyCircuitOfMajority {τ : Signature}
    (φ : Unbounded.signature.Hom τ) {n : ℕ} (M : Circuit τ (n + (n + 2)) 1) (k : ℕ) :
    (exactlyCircuitOfMajority φ M k).totalFanIn = 2 * M.totalFanIn + 3 := by
  dsimp only [exactlyCircuitOfMajority, Unbounded.binCircuit, Unbounded.notCircuit,
    Circuit.totalFanIn]
  rw [Circuit.cost_program_comp, Circuit.cost_program_append, Circuit.cost_program_comp]
  have hnot : ((Circuit.oneGate (σ := Unbounded.signature) .not fun _ => (0 : Fin 1)).mapOp
      φ).totalFanIn = 1 := by
    rw [Circuit.totalFanIn_mapOp, Circuit.totalFanIn,
      Circuit.cost_program_oneGate (σ := Unbounded.signature)]
  have hand : ((Circuit.oneGate (σ := Unbounded.signature) (.and 2)
      fun a => Fin.cast rfl a).mapOp φ).totalFanIn = 2 := by
    rw [Circuit.totalFanIn_mapOp, Circuit.totalFanIn,
      Circuit.cost_program_oneGate (σ := Unbounded.signature)]
  change (thresholdCircuitOfMajority φ M k).totalFanIn +
      ((thresholdCircuitOfMajority φ M (k + 1)).totalFanIn +
        ((Circuit.oneGate (σ := Unbounded.signature) .not fun _ => (0 : Fin 1)).mapOp
          φ).totalFanIn) +
      ((Circuit.oneGate (σ := Unbounded.signature) (.and 2)
        fun a => Fin.cast rfl a).mapOp φ).totalFanIn = 2 * M.totalFanIn + 3
  rw [totalFanIn_thresholdCircuitOfMajority, totalFanIn_thresholdCircuitOfMajority, hnot, hand]
  omega

private theorem totalFanIn_modCircuitOfMajority_le {τ : Signature}
    (φ : Unbounded.signature.Hom τ) {n : ℕ} (q : ℕ) (M : Circuit τ (n + (n + 2)) 1) :
    (modCircuitOfMajority φ q M).totalFanIn ≤ (n + 1) * (2 * M.totalFanIn + 4) := by
  dsimp only [modCircuitOfMajority, Circuit.totalFanIn]
  rw [Circuit.cost_program_comp, Circuit.cost_program_pi]
  have hor : ((Circuit.oneGate (Unbounded.Op.or (n + 1) : Unbounded.signature.Op) id).mapOp
      φ).totalFanIn = n + 1 := by
    rw [Circuit.totalFanIn_mapOp, Circuit.totalFanIn,
      Circuit.cost_program_oneGate (σ := Unbounded.signature)]
  have hsum : (∑ k : Fin (n + 1), (if k.val % q ≠ 0 then exactlyCircuitOfMajority φ M k.val
      else Unbounded.constCircuit φ false).totalFanIn) ≤ (n + 1) * (2 * M.totalFanIn + 3) := by
    refine (Finset.sum_le_card_nsmul _ _ (2 * M.totalFanIn + 3) fun k _ => ?_).trans_eq
      (by rw [card_univ, Fintype.card_fin, smul_eq_mul])
    split_ifs
    · exact (totalFanIn_exactlyCircuitOfMajority φ M k.val).le
    · rw [totalFanIn_constCircuit]
      exact Nat.zero_le _
  change (∑ k : Fin (n + 1), (if k.val % q ≠ 0 then exactlyCircuitOfMajority φ M k.val
      else Unbounded.constCircuit φ false).totalFanIn) +
      ((Circuit.oneGate (Unbounded.Op.or (n + 1) : Unbounded.signature.Op) id).mapOp
        φ).totalFanIn ≤ (n + 1) * (2 * M.totalFanIn + 4)
  rw [hor]
  linarith

private theorem totalFanIn_modMultCircuit_le (q : ℕ) (op : Unbounded.MultOp) :
    (Unbounded.modMultCircuit q op).totalFanIn ≤
      9 * (max q 1 * Unbounded.multSignature.Arity op + 1) ^ 2 := by
  cases op with
  | ac op =>
    have hw : (Unbounded.modMultCircuit q (.ac op)).totalFanIn = op.arity :=
      Circuit.cost_program_oneGate (σ := Unbounded.extSignature) (.ac op) id _
    rw [hw]
    have hq1 : 1 ≤ max q 1 := le_max_right q 1
    have hle : op.arity ≤ max q 1 * op.arity := Nat.le_mul_of_pos_left _ hq1
    change op.arity ≤ 9 * (max q 1 * op.arity + 1) ^ 2
    nlinarith
  | gate N mult =>
    dsimp only [Unbounded.modMultCircuit, Circuit.totalFanIn]
    rw [Circuit.cost_program_comp, Circuit.cost_program_wiring, zero_add]
    set K := ∑ i : Fin N, Unbounded.modMult q (mult i)
    have hK : K ≤ max q 1 * N := by
      simpa [K, mul_comm] using Finset.sum_le_card_nsmul (univ : Finset (Fin N))
        (fun i => Unbounded.modMult q (mult i)) (max q 1) fun _ _ => Unbounded.modMult_le q _
    have hM : (Circuit.oneGate (σ := Unbounded.extSignature) (.gate (K + (K + 2))) id).totalFanIn =
        2 * K + 2 := by
      rw [Circuit.totalFanIn, Circuit.cost_program_oneGate]
      change K + (K + 2) = 2 * K + 2
      omega
    have hle := totalFanIn_modCircuitOfMajority_le Unbounded.toExt q
      (Circuit.oneGate (σ := Unbounded.extSignature) (.gate (K + (K + 2))) id)
    rw [hM] at hle
    exact hle.trans (by nlinarith)

/-- Linear bound on a simulated circuit's cost (size or wire count) in terms of the original
circuit's size and wire count. -/
private theorem cost_simulate_linear_le {σ τ : Signature} {n m : ℕ} (c : Circuit σ n m)
    (impl : ∀ op : σ.Op, Circuit τ (σ.Arity op) 1) (f : ∀ {k}, Circuit τ k 1 → ℕ)
    (a b : ℕ) (hf : ∀ op, f (impl op) ≤ a + b * σ.Arity op) :
    c.program.cost (fun op => f (impl op)) ≤ a * c.size + b * c.totalFanIn := by
  rw [Program.cost_eq_sum]
  calc ∑ k : Fin c.size, f (impl (c.program.lines k).op)
      ≤ ∑ k : Fin c.size, (a + b * σ.Arity (c.program.lines k).op) :=
        sum_le_sum fun k _ => hf _
    _ = a * c.size + b * c.totalFanIn := by
        rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul,
          mul_comm c.size, ← mul_sum, Circuit.totalFanIn, Program.cost_eq_sum]

/-- **`TC0Wires` equals wire-bounded threshold circuits**: majority gates are threshold gates of
the same arity, and `Th^m_j` is simulated in depth `2`, `3` gates, and `2 m + 2` wires. -/
theorem TC0Wires_eq_constDepthWires_threshold :
    TC0Wires = ConstDepthWires Threshold.interpretation := by
  refine Set.Subset.antisymm (ConstDepthWires.mono Threshold.ofMajority) ?_
  rintro L ⟨d, s, hs, hC⟩
  refine ⟨2 * d, fun n => 3 * s n + 2 * s n, by fun_prop, fun n => ?_⟩
  obtain ⟨C, hc, hd, hsz, hw⟩ := hC n
  let D := C.simulate Threshold.majorityCircuit
  refine ⟨D, fun x => (congrFun (C.eval_simulate _ Threshold.computes_majorityCircuit) x).trans
    (hc x), ?_, ?_, ?_⟩
  · exact (C.depth_simulate_le _).trans
      ((C.depthWith_le_mul_depth fun _ => Threshold.depth_majorityCircuit_le _).trans
        (Nat.mul_le_mul_left 2 hd))
  · have h1 : D.size ≤ 3 * C.size :=
      (C.size_simulate _).trans_le (C.program.cost_le_mul Threshold.size_majorityCircuit_le)
    beta_reduce
    omega
  · have h1 : D.totalFanIn ≤ 2 * C.size + 2 * C.totalFanIn := by
      rw [Circuit.totalFanIn_simulate]
      exact cost_simulate_linear_le C Threshold.majorityCircuit (·.totalFanIn) 2 2
        fun op => (Threshold.totalFanIn_majorityCircuit_le op).trans
          (by change 2 * op.arity + 2 ≤ 2 + 2 * op.arity; omega)
    beta_reduce
    omega

/-- **`ACC⁰ ⊆ TC0Wires`** [AllenderKoucky2010]: simulating each multiplicity-reduced `MOD_q` gate
via `Unbounded.modMultCircuit` keeps both gate count and wire count polynomial. -/
theorem ACC0_subset_TC0Wires : ACC0 ⊆ TC0Wires := by
  refine Set.iUnion₂_subset fun q _ =>
    ConstDepthWires.of_multSimulation (Unbounded.modGate_eq_modCount q)
      (Unbounded.modMultCircuit q)
    (Unbounded.computes_modMultCircuit q)
    (D := 5) (S := fun a => 9 * (max q 1 * a + 1) ^ 2)
    (fun _ _ h => by dsimp only; gcongr) (by fun_prop)
    (Unbounded.depth_modMultCircuit_le q)
    (fun op => (Unbounded.size_modMultCircuit_le q op).trans (by
      rw [mul_assoc]
      generalize max q 1 * Unbounded.multSignature.Arity op = x
      nlinarith))
    (totalFanIn_modMultCircuit_le q)

/-- **`TC0Wires ⊆ NC¹`** [AllenderKoucky2010]: follows directly from `TC0Wires ⊆ TC0` and
`TC0 ⊆ NC 1` (`TC0_subset_NC_one`). -/
theorem TC0Wires_subset_NC_one : TC0Wires ⊆ NC 1 :=
  TC0Wires_subset_TC0.trans TC0_subset_NC_one

/-! ### Pure and strong downward self-reducibility -/

/-- **Pure downward self-reducibility**
[AllenderKoucky2010, Section 2.1, ECCC TR08-038 Revision 2, pp. 4–5]: eventually at every input
length `n`, `m n < n` and `A.slice n` is computed by a De Morgan oracle circuit
`C : Circuit oracleSignature n 1` querying `A` on inputs of length at most `m n`, with depth at
most `d`, at most `s n` gates, and at most `s n` wires. -/
@[expose] def PureDownwardSelfReducible (A : Language Bool) (m s : ℕ → ℕ) (d : ℕ) : Prop :=
  ∀ᶠ n in atTop, m n < n ∧ ∃ C : Circuit oracleSignature n 1,
    C.Computes (oracleInterpretation A) (single (A.slice n)) ∧
    C.depth ≤ d ∧ C.size ≤ s n ∧ C.totalFanIn ≤ s n ∧ C.QueryArityAtMost (m n)

/-- **Strong downward self-reducibility** with size envelope `s`
[AllenderKoucky2010, Section 3, Definitions 4–5, p. 10]: there exist `ε₀ > 0` and `a : ℕ` such that
for every `ε` with `0 < ε ≤ ε₀`, some constant `c : ℕ` yields a pure downward self-reduction of `A`
to query length `⌊(n : ℝ) ^ ε⌋₊` of depth at most `⌈(a : ℝ) / ε⌉₊` and gate and wire counts at most
`c * s n`. -/
@[expose] def StronglyDownwardSelfReducible (A : Language Bool) (s : ℕ → ℕ) : Prop :=
  ∃ (ε₀ : ℝ) (a : ℕ), 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
    ∃ c : ℕ, PureDownwardSelfReducible A (fun n => ⌊(n : ℝ) ^ ε⌋₊) (fun n => c * s n) ⌈(a : ℝ) / ε⌉₊

/-- Subadditivity of weighted wire depths in the operation cost. -/
private theorem wireDepthsWith_add_le {σ : Signature} {n g : ℕ} (p : Program σ n g)
    (c₁ c₂ : σ.Op → ℕ) (w : Wire n g) :
    p.wireDepthsWith (fun op => c₁ op + c₂ op) w ≤
      p.wireDepthsWith c₁ w + p.wireDepthsWith c₂ w := by
  induction p with
  | empty => cases w with
    | input _ => exact le_rfl
    | gate j => exact j.elim0
  | gate q line ih =>
    refine Wire.lastCases ?_ (fun w => ?_) w
    · simp only [Program.wireDepthsWith_gateWire, Program.depthsWith_gate_last,
        Line.depthWith_eq_sup]
      have hsup : (univ.sup fun a => q.wireDepthsWith (fun op => c₁ op + c₂ op) (line.wires a)) ≤
          (univ.sup fun a => q.wireDepthsWith c₁ (line.wires a)) +
            (univ.sup fun a => q.wireDepthsWith c₂ (line.wires a)) :=
        Finset.sup_le fun a ha => (ih (line.wires a)).trans
          (Nat.add_le_add
            (Finset.le_sup (f := fun b => q.wireDepthsWith c₁ (line.wires b)) ha)
            (Finset.le_sup (f := fun b => q.wireDepthsWith c₂ (line.wires b)) ha))
      omega
    · simp only [Program.wireDepthsWith_gate_castSucc]
      exact ih w

/-- Subadditivity of `Circuit.depthWith` in the operation cost. -/
private theorem depthWith_add_le {σ : Signature} {n m : ℕ} (c : Circuit σ n m)
    (c₁ c₂ : σ.Op → ℕ) :
    c.depthWith (fun op => c₁ op + c₂ op) ≤ c.depthWith c₁ + c.depthWith c₂ :=
  (c.depthWith_le_iff _).2 fun j =>
    (wireDepthsWith_add_le c.program c₁ c₂ (c.outputs j)).trans
      (Nat.add_le_add (c.wireDepthsWith_outputs_le_depthWith c₁ j)
        (c.wireDepthsWith_outputs_le_depthWith c₂ j))

/-- Scaling `Circuit.depthWith` by a constant factor. -/
private theorem depthWith_const_mul_le {σ : Signature} {n m : ℕ} (c : Circuit σ n m)
    (k : ℕ) (cost : σ.Op → ℕ) :
    c.depthWith (fun op => k * cost op) ≤ k * c.depthWith cost := by
  have hw : ∀ {g : ℕ} (p : Program σ n g) (w : Wire n g),
      p.wireDepthsWith (fun op => k * cost op) w ≤ k * p.wireDepthsWith cost w := by
    intro g p
    induction p with
    | empty =>
      intro w
      cases w with
      | input _ => simp only [Program.wireDepthsWith_input, mul_zero, le_rfl]
      | gate j => exact j.elim0
    | gate q line ih =>
      intro w
      refine Wire.lastCases ?_ (fun w => ?_) w
      · simp only [Program.wireDepthsWith_gateWire, Program.depthsWith_gate_last,
          Line.depthWith_eq_sup, mul_add]
        refine Nat.add_le_add ?_ le_rfl
        refine Finset.sup_le fun a ha => (ih (line.wires a)).trans (Nat.mul_le_mul_left k ?_)
        exact Finset.le_sup (f := fun b => q.wireDepthsWith cost (line.wires b)) ha
      · simp only [Program.wireDepthsWith_gate_castSucc]
        exact ih w
  exact (c.depthWith_le_iff _).2 fun j => (hw c.program (c.outputs j)).trans
    (Nat.mul_le_mul_left k (c.wireDepthsWith_outputs_le_depthWith cost j))

/-- Query-arity bound preserved when replacing each oracle gate by an oracle circuit. -/
private theorem queryArityAtMost_simulate {n m ℓ : ℕ} (c : Circuit oracleSignature n m)
    (impl : ∀ op : OracleOp, Circuit oracleSignature op.arity 1)
    (h : ∀ k : Fin c.size, (impl (c.program.lines k).op).QueryArityAtMost ℓ) :
    (c.simulate impl).QueryArityAtMost ℓ := by
  have hprog : ∀ {g : ℕ} (p : Program oracleSignature n g)
      (hp : ∀ k : Fin g, (impl (p.lines k).op).QueryArityAtMost ℓ),
      (p.simulateProgram impl).QueryArityAtMost ℓ := by
    intro g p
    induction p with
    | empty =>
      intro _
      trivial
    | @gate g q line ih =>
      intro hp
      refine (ih fun k => ?_).append ?_
      · have hk := hp k.castSucc
        rw [Program.lines_gate_castSucc, Line.mapWires_op] at hk
        exact hk
      · have hl := hp (Fin.last g)
        rw [Program.lines_gate_last, Line.mapWires_op] at hl
        exact hl
  exact hprog c.program h

/-- Depth bound when simulating an oracle circuit by keeping base gates of depth `≤ 1` and
replacing each oracle gate by a circuit of depth at most `K`. -/
private theorem depth_simulate_oracle_le {n m K : ℕ} (C : Circuit oracleSignature n m)
    (impl : ∀ op : OracleOp, Circuit oracleSignature op.arity 1)
    (hbase : ∀ op : Boolean.Op, (impl (.base op)).depth ≤ 1)
    (hquery : ∀ q : ℕ, (impl (.query q)).depth ≤ K) :
    (C.simulate impl).depth ≤ C.depth + K * C.depthWith OracleOp.queryWeight := by
  have hop : ∀ op : OracleOp,
      (impl op).depth ≤ (1 : OracleOp → ℕ) op + K * op.queryWeight := fun op => by
    cases op with
    | base op =>
      simpa only [Pi.one_apply, OracleOp.queryWeight_base, mul_zero, add_zero] using hbase op
    | query q =>
      simp only [Pi.one_apply, OracleOp.queryWeight_query, mul_one]
      exact (hquery q).trans (Nat.le_add_left _ 1)
  have hmono : C.depthWith (fun op : OracleOp => (impl op).depth) ≤
      C.depthWith (fun op : OracleOp => (1 : OracleOp → ℕ) op + K * op.queryWeight) :=
    (C.depthWith_le_iff _).2 fun o =>
      (Program.wireDepthsWith_mono hop C.program (C.outputs o)).trans
        (C.wireDepthsWith_outputs_le_depthWith _ o)
  calc (C.simulate impl).depth
      ≤ C.depthWith (fun op : OracleOp => (impl op).depth) := C.depth_simulate_le impl
    _ ≤ C.depthWith (fun op : OracleOp => (1 : OracleOp → ℕ) op + K * op.queryWeight) := hmono
    _ ≤ C.depthWith 1 + C.depthWith (fun op : OracleOp => K * op.queryWeight) :=
        depthWith_add_le C 1 _
    _ ≤ C.depth + K * C.depthWith OracleOp.queryWeight :=
        Nat.add_le_add (Circuit.depthWith_one C).le (depthWith_const_mul_le C K _)

/-- One composition step in the iterated square-root self-reduction: inlining `subC` into a
square-root oracle circuit `C` halves the query exponent, roughly doubles the depth, and keeps
linear gate and wire count. -/
private theorem sqrt_step_compose {A : Language Bool} {a₀ a₁ C₀ D₀ c_r r n : ℕ}
    (ha₁_pos : 1 ≤ a₁) (ha₀ : a₀ ≤ a₁) (hn1 : 1 ≤ n)
    {C : Circuit oracleSignature n 1}
    (hc : C.Computes (oracleInterpretation A) (single (A.slice n)))
    (hd : C.depth ≤ D₀) (hadapt : C.depthWith OracleOp.queryWeight ≤ 2)
    (hsz : C.size ≤ C₀ * n) (hw : C.totalFanIn ≤ C₀ * n)
    (hq : C.QueryArityAtMost (a₀ * Nat.sqrt n))
    (subC : ∀ q, Circuit oracleSignature q 1)
    (hsub_c : ∀ q, (subC q).Computes (oracleInterpretation A) (single (A.slice q)))
    (hsub_d : ∀ q, (subC q).depth ≤ (2 ^ (r + 1) - 1) * D₀)
    (hsub_sz : ∀ q, (subC q).size ≤ c_r * max q 1)
    (hsub_w : ∀ q, (subC q).totalFanIn ≤ c_r * max q 1)
    (hsub_q : ∀ q ℓ : ℕ, (a₁ : ℝ) ^ (2 - (1 / 2 : ℝ) ^ r) *
      (q : ℝ) ^ ((1 / 2 : ℝ) ^ (r + 1)) ≤ ℓ → (subC q).QueryArityAtMost ℓ) :
    ∃ D : Circuit oracleSignature n 1,
      D.Computes (oracleInterpretation A) (single (A.slice n)) ∧
      D.depth ≤ (2 ^ (r + 2) - 1) * D₀ ∧
      D.size ≤ C₀ * (2 * c_r + 2) * max n 1 ∧
      D.totalFanIn ≤ C₀ * (2 * c_r + 2) * max n 1 ∧
      (∀ ℓ : ℕ, (a₁ : ℝ) ^ (2 - (1 / 2 : ℝ) ^ (r + 1)) *
        (n : ℝ) ^ ((1 / 2 : ℝ) ^ (r + 2)) ≤ ℓ → D.QueryArityAtMost ℓ) := by
  let impl : ∀ op : OracleOp, Circuit oracleSignature op.arity 1
    | .base op => Circuit.oneGate (σ := oracleSignature) (.base op) id
    | .query q => subC q
  have hmax : max n 1 = n := max_eq_left hn1
  refine ⟨C.simulate impl, fun x => ?_, ?_, ?_, ?_, fun ℓ hℓ => ?_⟩
  · have he := C.eval_simulate (I := oracleInterpretation A) (J := oracleInterpretation A)
      impl fun op => by
        cases op with
        | base _ =>
          intro y
          funext o
          rw [Subsingleton.elim o 0]
          rfl
        | query q => exact hsub_c q
    exact (congrFun he x).trans (hc x)
  · have h1 := depth_simulate_oracle_le C impl (fun _ => (Circuit.depth_oneGate _ _).le) hsub_d
    have h2pow : 1 ≤ 2 ^ (r + 1) := Nat.one_le_two_pow
    calc (C.simulate impl).depth
        ≤ D₀ + (2 ^ (r + 1) - 1) * D₀ * 2 :=
          h1.trans (Nat.add_le_add hd (Nat.mul_le_mul_left _ hadapt))
      _ = (1 + 2 * (2 ^ (r + 1) - 1)) * D₀ := by ring
      _ = (2 ^ (r + 2) - 1) * D₀ := by
          congr 1
          rw [pow_succ 2 (r + 1)]
          omega
  · rw [hmax, Circuit.size_simulate]
    have hlin := cost_simulate_linear_le C impl (·.size) (c_r + 1) c_r fun op => by
      cases op with
      | base _ =>
        simp only [impl, Circuit.size_oneGate]
        omega
      | query q =>
        rcases q.eq_zero_or_pos with rfl | hqpos
        · exact (hsub_sz 0).trans (by simp only [max_eq_right zero_le_one, mul_one]; omega)
        · exact (hsub_sz q).trans
            (by rw [max_eq_left hqpos]; exact Nat.le_add_left (c_r * q) (c_r + 1))
    have hstep := Nat.add_le_add (Nat.mul_le_mul_left (c_r + 1) hsz) (Nat.mul_le_mul_left c_r hw)
    exact hlin.trans (hstep.trans (by ring_nf; omega))
  · rw [hmax, Circuit.totalFanIn_simulate]
    have hlin := cost_simulate_linear_le C impl (·.totalFanIn) c_r (c_r + 1) fun op => by
      cases op with
      | base op =>
        have hw1 : (impl (.base op)).totalFanIn = signature.Arity op :=
          Circuit.cost_program_oneGate (σ := oracleSignature) (.base op) id _
        rw [hw1]
        change signature.Arity op ≤ c_r + (c_r + 1) * signature.Arity op
        nlinarith
      | query q =>
        rcases q.eq_zero_or_pos with rfl | hqpos
        · exact (hsub_w 0).trans (by simp only [max_eq_right zero_le_one, mul_one]; omega)
        · have := hsub_w q
          rw [max_eq_left hqpos] at this
          change (subC q).totalFanIn ≤ c_r + (c_r + 1) * q
          nlinarith
    have hstep := Nat.add_le_add (Nat.mul_le_mul_left c_r hsz) (Nat.mul_le_mul_left (c_r + 1) hw)
    exact hlin.trans (hstep.trans (by ring_nf; omega))
  · refine queryArityAtMost_simulate C impl fun k => ?_
    have hqk := Program.queryArityAtMost_iff.1 hq k
    generalize (C.program.lines k).op = op at hqk
    cases op with
    | base _ =>
      simp only [impl, Circuit.queryArityAtMost_oneGate, OracleOp.queryArity_base, Nat.zero_le]
    | query q =>
      simp only [OracleOp.queryArity_query] at hqk
      refine hsub_q q ℓ (le_trans ?_ hℓ)
      have hq_le : (q : ℝ) ≤ (a₁ : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) := by
        rw [← Real.sqrt_eq_rpow]
        have h1 : (Nat.sqrt n : ℝ) ≤ Real.sqrt n :=
          Real.le_sqrt_of_sq_le (by rw [sq]; exact_mod_cast Nat.sqrt_le n)
        exact (Nat.cast_le.2 hqk).trans (by
          rw [Nat.cast_mul]
          exact mul_le_mul (Nat.cast_le.2 ha₀) h1 (Nat.cast_nonneg _) (by positivity))
      have hexp_eq : 2 - (1 / 2 : ℝ) ^ r + (1 / 2 : ℝ) ^ (r + 1) = 2 - (1 / 2 : ℝ) ^ (r + 1) := by
        rw [pow_succ]
        ring
      calc (a₁ : ℝ) ^ (2 - (1 / 2 : ℝ) ^ r) * (q : ℝ) ^ ((1 / 2 : ℝ) ^ (r + 1))
          ≤ (a₁ : ℝ) ^ (2 - (1 / 2 : ℝ) ^ r) *
              ((a₁ : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ)) ^ ((1 / 2 : ℝ) ^ (r + 1)) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (Nat.cast_nonneg q) hq_le (by positivity)) (by positivity)
        _ = (a₁ : ℝ) ^ (2 - (1 / 2 : ℝ) ^ (r + 1)) * (n : ℝ) ^ ((1 / 2 : ℝ) ^ (r + 2)) := by
            rw [Real.mul_rpow (by positivity) (by positivity),
              ← Real.rpow_mul (Nat.cast_nonneg n), ← pow_succ' (1 / 2 : ℝ) (r + 1),
              ← mul_assoc, ← Real.rpow_add (Nat.cast_pos.2 ha₁_pos), hexp_eq]

/-- Iterating a square-root oracle self-reduction of adaptivity at most `2` `r` times shrinks query
lengths to `a₁ ^ (2 - 2 ^ (-r)) · n ^ (2 ^ (-(r + 1)))` while keeping linear gate and wire count
and depth at most `(2 ^ (r + 1) - 1) · D₀`. -/
private theorem sqrt_step_iter {A : Language Bool} {a₀ c₀ d₀ N₀ : ℕ}
    (hN₀ : ∀ n ≥ N₀, ∃ C : Circuit oracleSignature n 1,
      C.Computes (oracleInterpretation A) (single (A.slice n)) ∧
      C.depth ≤ d₀ ∧ C.depthWith OracleOp.queryWeight ≤ 2 ∧
      C.size ≤ c₀ * n ∧ C.totalFanIn ≤ c₀ * n ∧ C.QueryArityAtMost (a₀ * Nat.sqrt n)) :
    let a₁ := max a₀ 1
    ∃ D₀ : ℕ, 1 ≤ D₀ ∧ ∀ r : ℕ, ∃ c_r : ℕ, ∀ n : ℕ, ∃ C : Circuit oracleSignature n 1,
      C.Computes (oracleInterpretation A) (single (A.slice n)) ∧
      C.depth ≤ (2 ^ (r + 1) - 1) * D₀ ∧
      C.size ≤ c_r * max n 1 ∧
      C.totalFanIn ≤ c_r * max n 1 ∧
      (∀ ℓ : ℕ, (a₁ : ℝ) ^ (2 - (1 / 2 : ℝ) ^ r) *
        (n : ℝ) ^ ((1 / 2 : ℝ) ^ (r + 1)) ≤ ℓ → C.QueryArityAtMost ℓ) := by
  let a₁ := max a₀ 1
  let d₁ := max d₀ 1
  let N₁ := max N₀ 1
  choose baseD hbaseD_comp _ using fun q =>
    exists_computes_size_eq_complexity (I := interpretation) (f := single (A.slice q))
  let baseOracle (q : ℕ) : Circuit oracleSignature q 1 := (baseD q).mapOp toOracle
  let Bsz : ℕ := (Finset.range N₁).sup fun q => 2 * (baseOracle q).size + 1
  let Bdp : ℕ := (Finset.range N₁).sup fun q => (baseOracle q).depth
  let D₀ := max d₁ Bdp
  let C₀ := max c₀ Bsz + 1
  have hD₀_pos : 1 ≤ D₀ := (le_max_right d₀ 1).trans (le_max_left d₁ Bdp)
  have hsmall : ∀ {n K c' : ℕ}, ¬ N₁ ≤ n → 1 ≤ K → C₀ ≤ c' * max n 1 →
      ∃ C : Circuit oracleSignature n 1,
        C.Computes (oracleInterpretation A) (single (A.slice n)) ∧
        C.depth ≤ K * D₀ ∧ C.size ≤ c' * max n 1 ∧ C.totalFanIn ≤ c' * max n 1 ∧
        ∀ ℓ : ℕ, C.QueryArityAtMost ℓ := by
    intro n K c' hn hK hc'
    have hmem : n ∈ Finset.range N₁ := mem_range.2 (not_le.1 hn)
    have hBsz : 2 * (baseOracle n).size + 1 ≤ C₀ :=
      (le_sup (f := fun q => 2 * (baseOracle q).size + 1) hmem).trans
        ((le_max_right c₀ Bsz).trans (Nat.le_succ _))
    have hBdp : (baseOracle n).depth ≤ D₀ :=
      (le_sup (f := fun q => (baseOracle q).depth) hmem).trans (le_max_right d₁ Bdp)
    have hw_le : (baseOracle n).totalFanIn ≤ 2 * (baseOracle n).size := by
      rw [Circuit.totalFanIn_mapOp, Circuit.totalFanIn]
      exact (baseD n).program.cost_le_mul Boolean.arity_le_two
    exact ⟨baseOracle n, (hbaseD_comp n).mapOp, hBdp.trans (Nat.le_mul_of_pos_left D₀ hK),
      by omega, by omega, fun _ => Circuit.queryArityAtMost_mapOp_toOracle (baseD n)⟩
  refine ⟨D₀, hD₀_pos, fun r => ?_⟩
  induction r with
  | zero =>
    refine ⟨C₀, fun n => ?_⟩
    by_cases hn : N₁ ≤ n
    · obtain ⟨C, hc, hd, -, hsz, hw, hq⟩ := hN₀ n ((le_max_left N₀ 1).trans hn)
      have hn1 : max n 1 = n := max_eq_left ((le_max_right N₀ 1).trans hn)
      have hc₀ : c₀ ≤ C₀ := (le_max_left c₀ Bsz).trans (Nat.le_succ _)
      refine ⟨C, hc, ?_, ?_, ?_, fun ℓ hℓ => hq.mono ?_⟩
      · simpa only [zero_add, pow_one, show 2 - 1 = 1 by decide, one_mul] using
          hd.trans ((le_max_left d₀ 1).trans (le_max_left d₁ Bdp))
      · rw [hn1]
        exact hsz.trans (Nat.mul_le_mul_right n hc₀)
      · rw [hn1]
        exact hw.trans (Nat.mul_le_mul_right n hc₀)
      · have hsq : (a₀ * Nat.sqrt n : ℝ) ≤
            (a₁ : ℝ) ^ (2 - (1 / 2 : ℝ) ^ 0) * (n : ℝ) ^ ((1 / 2 : ℝ) ^ 1) := by
          rw [pow_zero, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, pow_one,
            ← Real.sqrt_eq_rpow]
          have h1 : (Nat.sqrt n : ℝ) ≤ Real.sqrt n :=
            Real.le_sqrt_of_sq_le (by rw [sq]; exact_mod_cast Nat.sqrt_le n)
          exact mul_le_mul (Nat.cast_le.2 (le_max_left a₀ 1)) h1 (Nat.cast_nonneg _) (by positivity)
        exact_mod_cast hsq.trans hℓ
    · obtain ⟨C, hc, hd, hsz, hw, hq⟩ := hsmall hn le_rfl
        (Nat.le_mul_of_pos_right C₀ (lt_of_lt_of_le zero_lt_one (le_max_right n 1)))
      exact ⟨C, hc, hd, hsz, hw, fun ℓ _ => hq ℓ⟩
  | succ r ih =>
    obtain ⟨c_r, hcr⟩ := ih
    choose subC hsub_c hsub_d hsub_sz hsub_w hsub_q using hcr
    refine ⟨C₀ * (2 * c_r + 2), fun n => ?_⟩
    by_cases hn : N₁ ≤ n
    · obtain ⟨C, hc, hd, hadapt, hsz, hw, hq⟩ := hN₀ n ((le_max_left N₀ 1).trans hn)
      have hc₀ : c₀ ≤ C₀ := (le_max_left c₀ Bsz).trans (Nat.le_succ _)
      exact sqrt_step_compose (le_max_right a₀ 1) (le_max_left a₀ 1) ((le_max_right N₀ 1).trans hn)
        hc (hd.trans ((le_max_left d₀ 1).trans (le_max_left d₁ Bdp))) hadapt
        (hsz.trans (Nat.mul_le_mul_right n hc₀)) (hw.trans (Nat.mul_le_mul_right n hc₀)) hq
        subC hsub_c hsub_d hsub_sz hsub_w hsub_q
    · have h1pow : 1 ≤ 2 ^ (r + 2) - 1 := by
        have : 4 ≤ 2 ^ (r + 2) := by
          rw [pow_add]
          exact Nat.le_mul_of_pos_left 4 (Nat.two_pow_pos r)
        omega
      have hC₀_le : C₀ ≤ C₀ * (2 * c_r + 2) * max n 1 :=
        (Nat.le_mul_of_pos_right C₀ (by omega)).trans
          (Nat.le_mul_of_pos_right _ (lt_of_lt_of_le zero_lt_one (le_max_right n 1)))
      obtain ⟨C, hc, hd, hsz, hw, hq⟩ := hsmall hn h1pow hC₀_le
      exact ⟨C, hc, hd, hsz, hw, fun ℓ _ => hq ℓ⟩

/-- **Iterating a square-root pure self-reduction** (after [AllenderKoucky2010]): if a single pure
downward self-reduction of depth at most `d₀`, oracle adaptivity at most `2`, linear gate and wire
count `c₀ n`, and query length at most `a₀ √n` holds at all large lengths, composing it `r` times
gives `StronglyDownwardSelfReducible A id` with depth `O(1 / ε)` and linear gate and wire count for
every `0 < ε ≤ 1 / 2`. -/
theorem StronglyDownwardSelfReducible.of_sqrt_step {A : Language Bool} {a₀ c₀ d₀ : ℕ}
    (hstep : ∀ᶠ n in atTop, ∃ C : Circuit oracleSignature n 1,
      C.Computes (oracleInterpretation A) (single (A.slice n)) ∧
      C.depth ≤ d₀ ∧ C.depthWith OracleOp.queryWeight ≤ 2 ∧
      C.size ≤ c₀ * n ∧ C.totalFanIn ≤ c₀ * n ∧ C.QueryArityAtMost (a₀ * Nat.sqrt n)) :
    StronglyDownwardSelfReducible A id := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hstep
  obtain ⟨D₀, _, hiter⟩ := sqrt_step_iter hN₀
  let a₁ := max a₀ 1
  have ha₁_pos : 1 ≤ a₁ := le_max_right a₀ 1
  refine ⟨1 / 2, 4 * D₀, by norm_num, fun ε hε hε_half => ?_⟩
  let M := ⌈1 / ε⌉₊
  have hM_ge : 2 ≤ M := by
    have : (2 : ℝ) ≤ 1 / ε := by
      rw [le_div_iff₀ hε]
      linarith
    exact_mod_cast this.trans (Nat.le_ceil _)
  let r := Nat.log 2 M
  have hr_lo : (1 / 2 : ℝ) ^ (r + 1) < ε := by
    have hlt : M < 2 ^ (r + 1) := Nat.lt_pow_succ_log_self one_lt_two M
    have hinv : 1 / ε < (2 : ℝ) ^ (r + 1) :=
      (Nat.le_ceil (1 / ε)).trans_lt (by exact_mod_cast hlt)
    rw [one_div_pow, div_lt_iff₀ (by positivity)]
    have := (div_lt_iff₀ hε).1 hinv
    linarith
  have hr_hi : ((2 ^ (r + 1) - 1) * D₀ : ℕ) ≤ ⌈((4 * D₀ : ℕ) : ℝ) / ε⌉₊ := by
    have hle : 2 ^ r ≤ M := Nat.pow_log_le_self 2 (by omega)
    have hM_le : (M : ℝ) ≤ 1 / ε + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have h1_le : (1 : ℝ) ≤ 1 / ε := by
      rw [le_div_iff₀ hε]
      linarith
    have h2r : (2 : ℝ) ^ (r + 1) ≤ 4 / ε := by
      calc (2 : ℝ) ^ (r + 1) = 2 * (2 : ℝ) ^ r := by rw [pow_succ']
        _ ≤ 2 * (1 / ε + 1) := by cast_linarith
        _ ≤ 4 * (1 / ε) := by linarith
        _ = 4 / ε := by ring
    have hprod : (((2 ^ (r + 1) - 1) * D₀ : ℕ) : ℝ) ≤ ((4 * D₀ : ℕ) : ℝ) / ε := by
      have hsub : ((2 ^ (r + 1) - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (r + 1) := by
        exact_mod_cast Nat.sub_le (2 ^ (r + 1)) 1
      calc (((2 ^ (r + 1) - 1) * D₀ : ℕ) : ℝ)
          = ((2 ^ (r + 1) - 1 : ℕ) : ℝ) * D₀ := Nat.cast_mul _ _
        _ ≤ (4 / ε) * D₀ := mul_le_mul_of_nonneg_right (hsub.trans h2r) (Nat.cast_nonneg D₀)
        _ = ((4 * D₀ : ℕ) : ℝ) / ε := by
            push_cast
            ring
    exact_mod_cast hprod.trans (Nat.le_ceil _)
  obtain ⟨c_r, hcr⟩ := hiter r
  refine ⟨c_r, ?_⟩
  have hδ : 0 < ε - (1 / 2 : ℝ) ^ (r + 1) := sub_pos.2 hr_lo
  have htend1 := (tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop
  have htend2 := (tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 2, htend1.eventually_ge_atTop (2 * (a₁ : ℝ) ^ 2),
    htend2.eventually_ge_atTop 2] with n hn2 hgrow hge2
  refine ⟨?_, ?_⟩
  · have hn_gt1 : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
    have hlt : (n : ℝ) ^ ε < (n : ℝ) ^ (1 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt hn_gt1 (by linarith)
    rw [Real.rpow_one] at hlt
    exact_mod_cast (Nat.floor_le (by positivity)).trans_lt hlt
  · obtain ⟨C, hc, hd, hsz, hw, hq⟩ := hcr n
    have hn1 : max n 1 = n := max_eq_left (by omega)
    have hsz' : C.size ≤ c_r * n := by rwa [hn1] at hsz
    have hw' : C.totalFanIn ≤ c_r * n := by rwa [hn1] at hw
    refine ⟨C, hc, hd.trans hr_hi, hsz', hw', hq (⌊(n : ℝ) ^ ε⌋₊) ?_⟩
    have ha_le : (a₁ : ℝ) ^ (2 - (1 / 2 : ℝ) ^ r) ≤ (a₁ : ℝ) ^ 2 := by
      rw [← Real.rpow_natCast (a₁ : ℝ) 2]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast ha₁_pos)
        (by linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ r by positivity])
    have hsplit : (n : ℝ) ^ ε =
        (n : ℝ) ^ (ε - (1 / 2 : ℝ) ^ (r + 1)) * (n : ℝ) ^ ((1 / 2 : ℝ) ^ (r + 1)) := by
      rw [← Real.rpow_add (by positivity : (0 : ℝ) < n)]
      ring_nf
    have hhalf : (a₁ : ℝ) ^ (2 - (1 / 2 : ℝ) ^ r) * (n : ℝ) ^ ((1 / 2 : ℝ) ^ (r + 1)) ≤
        (n : ℝ) ^ ε / 2 := by
      have hpos : (0 : ℝ) ≤ (n : ℝ) ^ ((1 / 2 : ℝ) ^ (r + 1)) := by positivity
      have h1 : (a₁ : ℝ) ^ (2 - (1 / 2 : ℝ) ^ r) * (n : ℝ) ^ ((1 / 2 : ℝ) ^ (r + 1)) ≤
          (a₁ : ℝ) ^ 2 * (n : ℝ) ^ ((1 / 2 : ℝ) ^ (r + 1)) :=
        mul_le_mul_of_nonneg_right ha_le hpos
      rw [hsplit, le_div_iff₀ (by norm_num)]
      change 2 * (a₁ : ℝ) ^ 2 ≤ (n : ℝ) ^ (ε - (1 / 2 : ℝ) ^ (r + 1)) at hgrow
      nlinarith
    have hfloor : (n : ℝ) ^ ε - 1 ≤ (⌊(n : ℝ) ^ ε⌋₊ : ℝ) := (Nat.sub_one_lt_floor _).le
    change (2 : ℝ) ≤ (n : ℝ) ^ ε at hge2
    linarith

/-! ### Amplifying constant-depth upper and lower bounds -/

private theorem polyBound_rpow_le {pA : ℕ → ℕ} {aA kA q n : ℕ} {δ γ : ℝ}
    (hkA : ∀ m, pA m ≤ aA * (m + 1) ^ kA) (hn1 : 1 ≤ n) (hδ_pos : 0 < δ)
    (hδk : δ * (max kA 1 : ℕ) ≤ γ) (hq : q ≤ ⌊(n : ℝ) ^ δ⌋₊) :
    (pA q : ℝ) ≤ (max 1 (aA * 2 ^ max kA 1) : ℕ) * (n : ℝ) ^ γ := by
  let k := max kA 1
  let B := max 1 (aA * 2 ^ k)
  have h1 : pA q ≤ aA * (q + 1) ^ k :=
    (hkA q).trans (Nat.mul_le_mul_left aA (Nat.pow_le_pow_right (Nat.succ_pos q)
      (le_max_left kA 1)))
  have hq_r : (q : ℝ) ≤ (n : ℝ) ^ δ :=
    (Nat.cast_le.2 hq).trans (Nat.floor_le (by positivity))
  have h1_le : (1 : ℝ) ≤ (n : ℝ) ^ δ :=
    Real.one_le_rpow (by exact_mod_cast hn1) hδ_pos.le
  calc (pA q : ℝ)
      ≤ (aA : ℝ) * ((q : ℝ) + 1) ^ k := by exact_mod_cast h1
    _ ≤ (aA : ℝ) * (2 * (n : ℝ) ^ δ) ^ k :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) k)
          (Nat.cast_nonneg aA)
    _ = ((aA * 2 ^ k : ℕ) : ℝ) * ((n : ℝ) ^ δ) ^ (k : ℝ) := by
        rw [mul_pow, Real.rpow_natCast, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_assoc]
    _ ≤ (B : ℝ) * (n : ℝ) ^ (δ * k) := by
        rw [← Real.rpow_mul (Nat.cast_nonneg n)]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (le_max_right 1 _)) (by positivity)
    _ ≤ (B : ℝ) * (n : ℝ) ^ γ :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) hδk) (Nat.cast_nonneg B)

private theorem StronglyDownwardSelfReducible.exists_constDepth_of_bounds {τ : Signature}
    {I : Interpretation τ Bool} (φ : Boolean.signature.Hom τ)
    [φ.Preserves Boolean.interpretation I] {A : Language Bool} {s : ℕ → ℕ}
    (hsr : StronglyDownwardSelfReducible A s) (dA : ℕ) (pA : ℕ → ℕ) (hpA : PolynomiallyBounded pA)
    (CA : ∀ n, Circuit τ n 1)
    (hCA_c : ∀ n, (CA n).Computes I (single (A.slice n)))
    (hCA_d : ∀ n, (CA n).depth ≤ dA)
    (hCA_sz : ∀ n, (CA n).size ≤ pA n)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ d c : ℕ, ∀ᶠ n in atTop, ∃ D : Circuit τ n 1,
      D.Computes I (single (A.slice n)) ∧ D.depth ≤ d ∧
      (D.size : ℝ) ≤ c * s n * (n : ℝ) ^ ε ∧
      ((∀ q, (CA q).totalFanIn ≤ pA q) → (D.totalFanIn : ℝ) ≤ c * s n * (n : ℝ) ^ ε) := by
  obtain ⟨ε₀, a, hε₀, hred⟩ := hsr
  obtain ⟨aA, kA, hkA⟩ := polynomiallyBounded_iff_le.1 hpA
  let k := max kA 1
  let δ := min ε₀ (ε / k)
  have hδ_pos : 0 < δ := lt_min hε₀ (div_pos hε (by positivity))
  obtain ⟨cR, hR⟩ := hred δ hδ_pos (min_le_left _ _)
  let impl : ∀ op : OracleOp, Circuit τ op.arity 1
    | .base op => (Circuit.oneGate (σ := Boolean.signature) op id).mapOp φ
    | .query q => CA q
  let B := max 1 (aA * 2 ^ k)
  refine ⟨max dA 1 * ⌈(a : ℝ) / δ⌉₊, 2 * cR * B, ?_⟩
  filter_upwards [hR, eventually_ge_atTop 1] with n ⟨_, C, hCc, hCd, hCsz, _, hCq⟩ hn1
  let D := C.simulate impl
  have hDc : D.Computes I (single (A.slice n)) := fun x => by
    have he := C.eval_simulate (I := oracleInterpretation A) impl fun op => by
      cases op with
      | base op =>
        intro y
        funext o
        rw [Subsingleton.elim o 0]
        dsimp only [impl]
        rw [Circuit.eval_mapOp (I := Boolean.interpretation) (J := I)]
        simp only [Circuit.eval_oneGate, oracleInterpretation_base, id_eq, single_apply]
      | query q => exact hCA_c q
    exact (congrFun he x).trans (hCc x)
  have hDd : D.depth ≤ max dA 1 * ⌈(a : ℝ) / δ⌉₊ := by
    refine (C.depth_simulate_le impl).trans ?_
    refine (C.depthWith_le_mul_depth fun i => ?_).trans (Nat.mul_le_mul_left _ hCd)
    cases (C.program.lines i).op with
    | base op =>
      simp only [impl, Circuit.depth_mapOp, Circuit.depth_oneGate]
      exact le_max_right dA 1
    | query q => exact (hCA_d q).trans (le_max_left dA 1)
  have hδk : δ * (k : ℕ) ≤ ε :=
    (le_div_iff₀ (by positivity : (0 : ℝ) < k)).1 (min_le_right _ _)
  have h1_bound : (1 : ℝ) ≤ (B : ℝ) * (n : ℝ) ^ ε := by
    have hB1 : 1 ≤ B := le_max_left 1 (aA * 2 ^ k)
    have hn_r : (1 : ℝ) ≤ (n : ℝ) ^ ε := Real.one_le_rpow (by exact_mod_cast hn1) hε.le
    cast_nlinarith
  have hq_lines := Program.queryArityAtMost_iff.1 hCq
  have hsum_bound : ∀ (cost : ∀ {m}, Circuit τ m 1 → ℕ)
      (hbase : ∀ op : Boolean.Op, (cost (impl (.base op)) : ℝ) ≤ 2 * ((B : ℝ) * (n : ℝ) ^ ε))
      (hquery : ∀ q ≤ ⌊(n : ℝ) ^ δ⌋₊, (cost (CA q) : ℝ) ≤ 2 * ((B : ℝ) * (n : ℝ) ^ ε)),
      (∑ i : Fin C.size, (cost (impl (C.program.lines i).op) : ℝ)) ≤
        (2 * cR * B : ℕ) * (s n : ℝ) * (n : ℝ) ^ ε := by
    intro cost hbase hquery
    calc (∑ i : Fin C.size, (cost (impl (C.program.lines i).op) : ℝ))
        ≤ ∑ _i : Fin C.size, 2 * ((B : ℝ) * (n : ℝ) ^ ε) := sum_le_sum fun i _ => by
          have hi := hq_lines i
          generalize (C.program.lines i).op = op at hi
          cases op with
          | base op => exact hbase op
          | query q => exact hquery q hi
      _ = (C.size : ℝ) * (2 * ((B : ℝ) * (n : ℝ) ^ ε)) := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ((cR * s n : ℕ) : ℝ) * (2 * ((B : ℝ) * (n : ℝ) ^ ε)) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.2 hCsz) (by positivity)
      _ = (2 * cR * B : ℕ) * (s n : ℝ) * (n : ℝ) ^ ε := by
          push_cast
          ring
  have hDsz : (D.size : ℝ) ≤ (2 * cR * B : ℕ) * (s n : ℝ) * (n : ℝ) ^ ε := by
    rw [Circuit.size_simulate, Program.cost_eq_sum, Nat.cast_sum]
    refine hsum_bound (fun c => c.size) (fun op => ?_) (fun q hq => ?_)
    · simp only [impl, Circuit.size_mapOp, Circuit.size_oneGate, Nat.cast_one]
      linarith
    · exact ((Nat.cast_le.2 (hCA_sz q)).trans
        (polyBound_rpow_le hkA hn1 hδ_pos hδk hq)).trans (by linarith)
  refine ⟨D, hDc, hDd, hDsz, fun hCA_w => ?_⟩
  rw [Circuit.totalFanIn_simulate, Program.cost_eq_sum, Nat.cast_sum]
  refine hsum_bound (fun c => c.totalFanIn) (fun op => ?_) (fun q hq => ?_)
  · have hw1 : (impl (.base op)).totalFanIn = Boolean.signature.Arity op := by
      dsimp only [impl]
      rw [Circuit.totalFanIn_mapOp, Circuit.totalFanIn, Circuit.cost_program_oneGate]
    rw [hw1]
    have har := Boolean.arity_le_two op
    cast_linarith
  · exact ((Nat.cast_le.2 (hCA_w q)).trans
      (polyBound_rpow_le hkA hn1 hδ_pos hδk hq)).trans (by linarith)

/-- **Allender–Koucký upper-bound compression (wire and gate form)**
[AllenderKoucky2010, Section 4, Theorem 16, p. 18]: over any Boolean basis `I` extending
`Boolean.interpretation`, if `A` is strongly downward self-reducible with size envelope `s` and
`A ∈ ConstDepthWires I`, then for every `ε > 0` there exist constants `d` and `c` such that
eventually `A.slice n` is computed by a depth-`d` circuit with at most `c * s n * n ^ ε` gates and
at most `c * s n * n ^ ε` wires. -/
theorem StronglyDownwardSelfReducible.exists_constDepthWires_le {τ : Signature}
    {I : Interpretation τ Bool} (φ : Boolean.signature.Hom τ)
    [φ.Preserves Boolean.interpretation I] {A : Language Bool} {s : ℕ → ℕ}
    (hsr : StronglyDownwardSelfReducible A s) (hA : A ∈ ConstDepthWires I)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ d c : ℕ, ∀ᶠ n in atTop, ∃ D : Circuit τ n 1,
      D.Computes I (single (A.slice n)) ∧ D.depth ≤ d ∧
      (D.size : ℝ) ≤ c * s n * (n : ℝ) ^ ε ∧
      (D.totalFanIn : ℝ) ≤ c * s n * (n : ℝ) ^ ε := by
  obtain ⟨dA, pA, hpA, hCA⟩ := hA
  choose CA hCA_c hCA_d hCA_sz hCA_w using hCA
  obtain ⟨d, c, hev⟩ := hsr.exists_constDepth_of_bounds φ dA pA hpA CA hCA_c hCA_d hCA_sz hε
  exact ⟨d, c, hev.mono fun _ ⟨D, hc, hd, hsz, hw⟩ => ⟨D, hc, hd, hsz, hw hCA_w⟩⟩

/-- **Allender–Koucký upper-bound compression (gate-size form)**
[AllenderKoucky2010, Section 4, Theorem 16, p. 18]: over any Boolean basis `I` extending
`Boolean.interpretation` (including canonical `TC0` and `ConstDepth Threshold.interpretation`), if
`A` is strongly downward self-reducible with size envelope `s` and `A ∈ ConstDepth I`, then for
every `ε > 0` there exist `d` and `c` such that eventually `A.slice n` has depth-`d` circuits with
at most `c * s n * n ^ ε` gates. -/
theorem StronglyDownwardSelfReducible.exists_constDepth_size_le {τ : Signature}
    {I : Interpretation τ Bool} (φ : Boolean.signature.Hom τ)
    [φ.Preserves Boolean.interpretation I] {A : Language Bool} {s : ℕ → ℕ}
    (hsr : StronglyDownwardSelfReducible A s) (hA : A ∈ ConstDepth I)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ d c : ℕ, ∀ᶠ n in atTop, ∃ D : Circuit τ n 1,
      D.Computes I (single (A.slice n)) ∧ D.depth ≤ d ∧
      (D.size : ℝ) ≤ c * s n * (n : ℝ) ^ ε := by
  obtain ⟨dA, pA, hpA, hCA⟩ := ConstDepth.mem_iff.1 hA
  choose CA hCA_c hCA_d hCA_sz using hCA
  obtain ⟨d, c, hev⟩ := hsr.exists_constDepth_of_bounds φ dA pA hpA CA hCA_c hCA_d hCA_sz hε
  exact ⟨d, c, hev.mono fun _ ⟨D, hc, hd, hsz, _⟩ => ⟨D, hc, hd, hsz⟩⟩

private theorem contradiction_of_rpow_upper_lower {A : Language Bool} {τ : Signature}
    {I : Interpretation τ Bool} {ε : ℝ} (cost : ∀ {n}, Circuit τ n 1 → ℕ)
    {d c : ℕ} (hev : ∀ᶠ n in atTop, ∃ D : Circuit τ n 1,
      D.Computes I (single (A.slice n)) ∧ D.depth ≤ d ∧
      (cost D : ℝ) ≤ c * (id n : ℝ) * (n : ℝ) ^ ε)
    (hlb : ∃ᶠ n in atTop, ∀ D : Circuit τ n 1,
      D.Computes I (single (A.slice n)) → D.depth ≤ d →
        (c : ℝ) * (n : ℝ) ^ (1 + ε) < cost D) : False := by
  obtain ⟨n, ⟨hn1, D, hDc, hDd, hDcst⟩, hgt⟩ :=
    (((eventually_ge_atTop 1).and hev).and_frequently hlb).exists
  have hlt := hgt D hDc hDd
  have hrpow : (c : ℝ) * (n : ℝ) * (n : ℝ) ^ ε = (c : ℝ) * (n : ℝ) ^ (1 + ε) := by
    rw [Real.rpow_add (Nat.cast_pos.2 hn1), Real.rpow_one, mul_assoc]
  dsimp only [id] at hDcst
  linarith

/-- Embedding the De Morgan basis into the threshold basis. -/
private def deMorganToThreshold : Boolean.signature.Hom Threshold.signature :=
  Threshold.ofUnbounded.comp Unbounded.deMorganToUnbounded

private instance : deMorganToThreshold.Preserves Boolean.interpretation Threshold.interpretation :=
  Signature.Hom.Preserves.comp (J := Unbounded.interpretation) inferInstance inferInstance

/-- **Contrapositive lower-bound amplification against `TC⁰` (gate form)**
[AllenderKoucky2010, Section 4, Corollary 17, p. 18]: if `A` is strongly downward self-reducible
with linear size and requires more than `c * n ^ (1 + ε)` gates in depth-`d` threshold circuits
infinitely often for a single `ε > 0` independent of `d` and `c`, then `A ∉ TC0`. Note that `TC0`
(`ConstDepth`) bounds gate count while allowing unbounded fan-in and wire multiplicity (`LT⁰`); see
`notMem_TC0Wires_of_totalFanIn_lower_bound` for polynomial wires. -/
theorem notMem_TC0_of_size_lower_bound {A : Language Bool}
    (hsr : StronglyDownwardSelfReducible A id) {ε : ℝ} (hε : 0 < ε)
    (hlb : ∀ d c : ℕ, ∃ᶠ n in atTop, ∀ D : Circuit Threshold.signature n 1,
      D.Computes Threshold.interpretation (single (A.slice n)) → D.depth ≤ d →
        (c : ℝ) * (n : ℝ) ^ (1 + ε) < D.size) :
    A ∉ TC0 := by
  intro hA
  rw [TC0_eq_constDepth_threshold] at hA
  obtain ⟨d, c, hev⟩ := hsr.exists_constDepth_size_le deMorganToThreshold hA hε
  exact contradiction_of_rpow_upper_lower (fun D => D.size) hev (hlb d c)

/-- **Contrapositive lower-bound amplification against `TC0Wires` (wire form)**
[AllenderKoucky2010, Section 4, Corollary 17, p. 18]: if `A` is strongly downward self-reducible
with linear size and requires more than `c * n ^ (1 + ε)` wires in depth-`d` threshold circuits
infinitely often for a single `ε > 0` independent of `d` and `c`, then `A ∉ TC0Wires`. -/
theorem notMem_TC0Wires_of_totalFanIn_lower_bound {A : Language Bool}
    (hsr : StronglyDownwardSelfReducible A id) {ε : ℝ} (hε : 0 < ε)
    (hlb : ∀ d c : ℕ, ∃ᶠ n in atTop, ∀ D : Circuit Threshold.signature n 1,
      D.Computes Threshold.interpretation (single (A.slice n)) → D.depth ≤ d →
        (c : ℝ) * (n : ℝ) ^ (1 + ε) < D.totalFanIn) :
    A ∉ TC0Wires := by
  intro hA
  rw [TC0Wires_eq_constDepthWires_threshold] at hA
  obtain ⟨d, c, hev⟩ := hsr.exists_constDepthWires_le deMorganToThreshold hA hε
  exact contradiction_of_rpow_upper_lower (fun D => D.totalFanIn)
    (hev.mono fun _ ⟨D, hc, hd, _, hw⟩ => ⟨D, hc, hd, hw⟩) (hlb d c)

/-- **Contrapositive lower-bound amplification against `ACC⁰` (wire form)**
[AllenderKoucky2010, Section 4, Corollary 17, p. 18]: if `A` is strongly downward self-reducible
with linear size and, for every modulus `q ≥ 2`, there is `ε > 0` (independent of `d` and `c`) such
that `A` requires more than `c * n ^ (1 + ε)` wires in depth-`d` `AC⁰[q]` circuits infinitely
often, then `A ∉ ACC0`. -/
theorem notMem_ACC0_of_totalFanIn_lower_bound {A : Language Bool}
    (hsr : StronglyDownwardSelfReducible A id)
    (hlb : ∀ q ≥ 2, ∃ ε : ℝ, 0 < ε ∧ ∀ d c : ℕ, ∃ᶠ n in atTop,
      ∀ D : Circuit Unbounded.extSignature n 1,
        D.Computes (Unbounded.extInterpretation (modGate q)) (single (A.slice n)) →
          D.depth ≤ d → (c : ℝ) * (n : ℝ) ^ (1 + ε) < D.totalFanIn) :
    A ∉ ACC0 := by
  intro hA
  obtain ⟨q, hq, hAq⟩ := mem_ACC0_iff.1 hA
  obtain ⟨ε, hε, hlbq⟩ := hlb q hq
  rw [AC0Mod_eq_constDepthWires q] at hAq
  have : (Unbounded.toExt.comp Unbounded.deMorganToUnbounded).Preserves
      Boolean.interpretation (Unbounded.extInterpretation (modGate q)) :=
    Signature.Hom.Preserves.comp (J := Unbounded.interpretation) inferInstance inferInstance
  obtain ⟨d, c, hev⟩ :=
    hsr.exists_constDepthWires_le (Unbounded.toExt.comp Unbounded.deMorganToUnbounded) hAq hε
  exact contradiction_of_rpow_upper_lower (fun D => D.totalFanIn)
    (hev.mono fun _ ⟨D, hc, hd, _, hw⟩ => ⟨D, hc, hd, hw⟩) (hlbq d c)

/-! ### Threshold-oracle downward self-reducibility -/

namespace Threshold

/-- Operations of a threshold oracle circuit [AllenderKoucky2010]: unweighted threshold and negation
gates (`Threshold.Op`) together with oracle gates of every arity. -/
inductive OracleOp where
  /-- A threshold or negation gate. -/
  | base (op : Threshold.Op)
  /-- An oracle gate of arity `q`. -/
  | query (q : ℕ)

/-- Arity of a threshold-oracle operation. -/
abbrev OracleOp.arity : OracleOp → ℕ
  | .base op => op.arity
  | .query q => q

/-- Arity of an oracle gate, and `0` on base threshold gates. -/
@[expose] def OracleOp.queryArity : OracleOp → ℕ
  | .base _ => 0
  | .query q => q

/-- The threshold basis augmented with oracle gates of every arity. -/
abbrev oracleSignature : Signature :=
  ⟨OracleOp, OracleOp.arity⟩

/-- Interpretation of threshold-oracle circuits with oracle language `A`. -/
@[expose] noncomputable def oracleInterpretation (A : Language Bool) :
    Interpretation oracleSignature Bool
  | .base op, x => Threshold.interpretation op x
  | .query q, x => A.slice q x

/-- **Threshold strong downward self-reducibility** [AllenderKoucky2010]: there is `ε₀ > 0` such
that for every `0 < ε ≤ ε₀`, some depth `d` and constant `c` give, eventually at every length `n`,
a depth-`d` threshold-oracle circuit for `A.slice n` with at most `c * n ^ (1 + ε)` gates and wires,
each oracle gate having arity at most `⌊(n : ℝ) ^ ε⌋₊` (allowing `O(n ^ (1 + ε))`-wire reductions
such as `MAJ` in [AllenderKoucky2010]). Every language satisfying
`StronglyDownwardSelfReducible A id` satisfies `Threshold.DownwardSelfReducible A`
(`of_stronglyDownwardSelfReducible`). -/
@[expose] def DownwardSelfReducible (A : Language Bool) : Prop :=
  ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
    ∃ d c : ℕ, ∀ᶠ n in atTop, ∃ C : Circuit oracleSignature n 1,
      C.Computes (oracleInterpretation A) (single (A.slice n)) ∧
      C.depth ≤ d ∧
      (C.size : ℝ) ≤ c * (n : ℝ) ^ (1 + ε) ∧
      (C.totalFanIn : ℝ) ≤ c * (n : ℝ) ^ (1 + ε) ∧
      ∀ i : Fin C.size, (C.program.lines i).op.queryArity ≤ ⌊(n : ℝ) ^ ε⌋₊

/-- Embedding pure De Morgan oracle circuits into threshold oracle circuits. -/
private def ofPureOracle : Boolean.oracleSignature.Hom oracleSignature where
  toFun
    | .base op => .base (deMorganToThreshold op)
    | .query q => .query q
  arity_eq op := by rcases op with ((_ | _) | _ | _ | _) | q <;> rfl

/-- Pure strong downward self-reducibility with linear size implies threshold downward
self-reducibility. -/
theorem DownwardSelfReducible.of_stronglyDownwardSelfReducible {A : Language Bool}
    (h : StronglyDownwardSelfReducible A id) : DownwardSelfReducible A := by
  obtain ⟨ε₀, a, hε₀, hred⟩ := h
  refine ⟨ε₀, hε₀, fun ε hε hε_le => ?_⟩
  obtain ⟨c, hc⟩ := hred ε hε hε_le
  have : ofPureOracle.Preserves (Boolean.oracleInterpretation A) (oracleInterpretation A) :=
    ⟨fun op x => by
      cases op with
      | base op =>
        exact Signature.Hom.Preserves.interpret_eq (φ := deMorganToThreshold)
          (I := Boolean.interpretation) (J := Threshold.interpretation) op x
      | query q => rfl⟩
  refine ⟨⌈(a : ℝ) / ε⌉₊, c, ?_⟩
  filter_upwards [hc, eventually_ge_atTop 1] with n ⟨_, C, hCc, hCd, hCsz, hCw, hCq⟩ hn1
  let D := C.mapOp ofPureOracle
  have hrpow : (n : ℝ) ≤ (n : ℝ) ^ (1 + ε) := by
    conv_lhs => rw [← Real.rpow_one (n : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) (by linarith)
  have hmap_lines : ∀ {g : ℕ} (p : Program Boolean.oracleSignature n g) (i : Fin g),
      ((p.mapOp ofPureOracle).lines i).op.queryArity = (p.lines i).op.queryArity := by
    intro g p
    induction p with
    | empty =>
      intro i
      exact i.elim0
    | gate q line ih =>
      intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · rw [Program.mapOp_gate, Program.lines_gate_last, Program.lines_gate_last,
          Line.mapWires_op, Line.mapWires_op, Line.mapOp_op]
        cases line.op <;> rfl
      · rw [Program.mapOp_gate, Program.lines_gate_castSucc, Program.lines_gate_castSucc,
          Line.mapWires_op, Line.mapWires_op]
        exact ih j
  refine ⟨D, hCc.mapOp, C.depth_mapOp.trans_le hCd, ?_, ?_, fun i => ?_⟩
  · calc (D.size : ℝ) = C.size := by rw [C.size_mapOp]
      _ ≤ (c : ℝ) * n := by exact_mod_cast hCsz
      _ ≤ (c : ℝ) * (n : ℝ) ^ (1 + ε) := mul_le_mul_of_nonneg_left hrpow (Nat.cast_nonneg c)
  · calc (D.totalFanIn : ℝ) = C.totalFanIn := by rw [C.totalFanIn_mapOp]
      _ ≤ (c : ℝ) * n := by exact_mod_cast hCw
      _ ≤ (c : ℝ) * (n : ℝ) ^ (1 + ε) := mul_le_mul_of_nonneg_left hrpow (Nat.cast_nonneg c)
  · exact (hmap_lines C.program ⟨i.val, i.isLt⟩).trans_le
      (Program.queryArityAtMost_iff.1 hCq ⟨i.val, i.isLt⟩)

private theorem exists_of_downwardSelfReducible_bounds {A : Language Bool}
    (hsr : DownwardSelfReducible A) (dA : ℕ) (pA : ℕ → ℕ) (hpA : PolynomiallyBounded pA)
    (CA : ∀ n, Circuit Threshold.signature n 1)
    (hCA_c : ∀ n, (CA n).Computes Threshold.interpretation (single (A.slice n)))
    (hCA_d : ∀ n, (CA n).depth ≤ dA)
    (hCA_sz : ∀ n, (CA n).size ≤ pA n)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ d c : ℕ, ∀ᶠ n in atTop, ∃ D : Circuit Threshold.signature n 1,
      D.Computes Threshold.interpretation (single (A.slice n)) ∧ D.depth ≤ d ∧
      (D.size : ℝ) ≤ c * (n : ℝ) ^ (1 + ε) ∧
      ((∀ q, (CA q).totalFanIn ≤ pA q) → (D.totalFanIn : ℝ) ≤ c * (n : ℝ) ^ (1 + ε)) := by
  obtain ⟨ε₀, hε₀, hred⟩ := hsr
  obtain ⟨aA, kA, hkA⟩ := polynomiallyBounded_iff_le.1 hpA
  let k := max kA 1
  let δ := min ε₀ (ε / (k + 1))
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hδ_pos : 0 < δ := lt_min hε₀ (div_pos hε hk1_pos)
  obtain ⟨dR, cR, hR⟩ := hred δ hδ_pos (min_le_left _ _)
  let impl : ∀ op : OracleOp, Circuit Threshold.signature op.arity 1
    | .base op => Circuit.oneGate (σ := Threshold.signature) op id
    | .query q => CA q
  let B := max 1 (aA * 2 ^ k)
  refine ⟨max dA 1 * dR, 2 * cR * B, ?_⟩
  filter_upwards [hR, eventually_ge_atTop 1] with n ⟨C, hCc, hCd, hCsz, hCw, hCq⟩ hn1
  let D := C.simulate impl
  have hDc : D.Computes Threshold.interpretation (single (A.slice n)) := fun x => by
    have he := C.eval_simulate (I := oracleInterpretation A) (J := Threshold.interpretation)
      impl fun op => by
        cases op with
        | base _ =>
          intro y
          funext o
          rw [Subsingleton.elim o 0]
          rfl
        | query q => exact hCA_c q
    exact (congrFun he x).trans (hCc x)
  have hDd : D.depth ≤ max dA 1 * dR := by
    refine (C.depth_simulate_le impl).trans ?_
    refine (C.depthWith_le_mul_depth fun i => ?_).trans (Nat.mul_le_mul_left _ hCd)
    cases (C.program.lines i).op with
    | base _ =>
      simp only [impl, Circuit.depth_oneGate]
      exact le_max_right dA 1
    | query q => exact (hCA_d q).trans (le_max_left dA 1)
  have hδ_le_mul : δ * ((k : ℝ) + 1) ≤ ε := (le_div_iff₀ hk1_pos).1 (min_le_right _ _)
  have hprod : (n : ℝ) ^ (1 + δ) * (n : ℝ) ^ (δ * k) ≤ (n : ℝ) ^ (1 + ε) := by
    rw [← Real.rpow_add (Nat.cast_pos.2 hn1)]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) (by linarith)
  have hBn_ge : (1 : ℝ) ≤ (B : ℝ) * (n : ℝ) ^ (δ * k) := by
    have hB1 : 1 ≤ B := le_max_left 1 (aA * 2 ^ k)
    have hn_r : (1 : ℝ) ≤ (n : ℝ) ^ (δ * k) :=
      Real.one_le_rpow (by exact_mod_cast hn1) (by positivity)
    cast_nlinarith
  have hDsz : (D.size : ℝ) ≤ (2 * cR * B : ℕ) * (n : ℝ) ^ (1 + ε) := by
    rw [Circuit.size_simulate, Program.cost_eq_sum, Nat.cast_sum]
    calc (∑ i : Fin C.size, ((impl (C.program.lines i).op).size : ℝ))
        ≤ ∑ _i : Fin C.size, (B : ℝ) * (n : ℝ) ^ (δ * k) := sum_le_sum fun i _ => by
          have hi := hCq i
          generalize (C.program.lines i).op = op at hi
          cases op with
          | base _ =>
            simp only [impl, Circuit.size_oneGate, Nat.cast_one]
            exact hBn_ge
          | query q =>
            exact (Nat.cast_le.2 (hCA_sz q)).trans
              (polyBound_rpow_le hkA hn1 hδ_pos le_rfl hi)
      _ = (C.size : ℝ) * ((B : ℝ) * (n : ℝ) ^ (δ * k)) := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ((cR : ℝ) * (n : ℝ) ^ (1 + δ)) * ((B : ℝ) * (n : ℝ) ^ (δ * k)) :=
          mul_le_mul_of_nonneg_right hCsz (by positivity)
      _ = (cR * B : ℝ) * ((n : ℝ) ^ (1 + δ) * (n : ℝ) ^ (δ * k)) := by ring
      _ ≤ (cR * B : ℝ) * (n : ℝ) ^ (1 + ε) :=
          mul_le_mul_of_nonneg_left hprod (by positivity)
      _ ≤ (2 * cR * B : ℕ) * (n : ℝ) ^ (1 + ε) := by
          have : (0 : ℝ) ≤ (cR : ℝ) * (B : ℝ) * (n : ℝ) ^ (1 + ε) := by positivity
          cast_linarith
  refine ⟨D, hDc, hDd, hDsz, fun hCA_w => ?_⟩
  rw [Circuit.totalFanIn_simulate, Program.cost_eq_sum, Nat.cast_sum]
  calc (∑ i : Fin C.size, ((impl (C.program.lines i).op).totalFanIn : ℝ))
      ≤ ∑ i : Fin C.size,
          (((C.program.lines i).op.arity : ℝ) + 1) * ((B : ℝ) * (n : ℝ) ^ (δ * k)) :=
        sum_le_sum fun i _ => by
          have hi := hCq i
          generalize (C.program.lines i).op = op at hi
          cases op with
          | base op =>
            have hw1 : (impl (.base op)).totalFanIn = op.arity :=
              Circuit.cost_program_oneGate (σ := Threshold.signature) op id _
            rw [hw1]
            have h1 : (op.arity : ℝ) ≤ (op.arity : ℝ) + 1 := by linarith
            exact h1.trans (le_mul_of_one_le_right (by positivity) hBn_ge)
          | query q =>
            have hqw := (Nat.cast_le.2 (hCA_w q)).trans
              (polyBound_rpow_le hkA hn1 hδ_pos le_rfl hi)
            exact hqw.trans (le_mul_of_one_le_left (by positivity)
              (by simp only [OracleOp.arity]; linarith))
    _ = ((C.totalFanIn : ℝ) + (C.size : ℝ)) * ((B : ℝ) * (n : ℝ) ^ (δ * k)) := by
        rw [← sum_mul, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
          mul_one, Circuit.totalFanIn, Program.cost_eq_sum, Nat.cast_sum]
    _ ≤ ((cR : ℝ) * (n : ℝ) ^ (1 + δ) + (cR : ℝ) * (n : ℝ) ^ (1 + δ)) *
          ((B : ℝ) * (n : ℝ) ^ (δ * k)) :=
        mul_le_mul_of_nonneg_right (add_le_add hCw hCsz) (by positivity)
    _ = (2 * cR * B : ℕ) * ((n : ℝ) ^ (1 + δ) * (n : ℝ) ^ (δ * k)) := by
        push_cast
        ring
    _ ≤ (2 * cR * B : ℕ) * (n : ℝ) ^ (1 + ε) :=
        mul_le_mul_of_nonneg_left hprod (by positivity)

/-- **Threshold self-reducibility amplification (wire and gate form)**
[AllenderKoucky2010, Section 4, Theorem 16, p. 18]: if `A` admits a threshold downward
self-reduction and `A ∈ TC0Wires`, then for every `ε > 0` there exist constants `d` and `c` such
that eventually `A.slice n` is computed by a depth-`d` threshold circuit with at most
`c * n ^ (1 + ε)` gates and at most `c * n ^ (1 + ε)` wires. -/
theorem exists_totalFanIn_le_of_downwardSelfReducible {A : Language Bool}
    (hsr : DownwardSelfReducible A) (hA : A ∈ TC0Wires) {ε : ℝ} (hε : 0 < ε) :
    ∃ d c : ℕ, ∀ᶠ n in atTop, ∃ D : Circuit Threshold.signature n 1,
      D.Computes Threshold.interpretation (single (A.slice n)) ∧ D.depth ≤ d ∧
      (D.size : ℝ) ≤ c * (n : ℝ) ^ (1 + ε) ∧
      (D.totalFanIn : ℝ) ≤ c * (n : ℝ) ^ (1 + ε) := by
  rw [TC0Wires_eq_constDepthWires_threshold] at hA
  obtain ⟨dA, pA, hpA, hCA⟩ := hA
  choose CA hCA_c hCA_d hCA_sz hCA_w using hCA
  obtain ⟨d, c, hev⟩ :=
    exists_of_downwardSelfReducible_bounds hsr dA pA hpA CA hCA_c hCA_d hCA_sz hε
  exact ⟨d, c, hev.mono fun _ ⟨D, hc, hd, hsz, hw⟩ => ⟨D, hc, hd, hsz, hw hCA_w⟩⟩

/-- **Threshold self-reducibility amplification (gate form for `TC0`)**
[AllenderKoucky2010, Section 4, Theorem 16, p. 18]: if `A` admits a threshold downward
self-reduction and `A ∈ TC0`, then for every `ε > 0` there exist constants `d` and `c` such that
eventually `A.slice n` is computed by a depth-`d` threshold circuit with at most `c * n ^ (1 + ε)`
gates. Note that `TC0` bounds gate count with unbounded fan-in and wire multiplicity (`LT⁰`); see
`exists_totalFanIn_le_of_downwardSelfReducible` for polynomial wires (`TC0Wires`). -/
theorem exists_size_le_of_downwardSelfReducible {A : Language Bool}
    (hsr : DownwardSelfReducible A) (hA : A ∈ TC0) {ε : ℝ} (hε : 0 < ε) :
    ∃ d c : ℕ, ∀ᶠ n in atTop, ∃ D : Circuit Threshold.signature n 1,
      D.Computes Threshold.interpretation (single (A.slice n)) ∧ D.depth ≤ d ∧
      (D.size : ℝ) ≤ c * (n : ℝ) ^ (1 + ε) := by
  rw [TC0_eq_constDepth_threshold] at hA
  obtain ⟨dA, pA, hpA, hCA⟩ := ConstDepth.mem_iff.1 hA
  choose CA hCA_c hCA_d hCA_sz using hCA
  obtain ⟨d, c, hev⟩ :=
    exists_of_downwardSelfReducible_bounds hsr dA pA hpA CA hCA_c hCA_d hCA_sz hε
  exact ⟨d, c, hev.mono fun _ ⟨D, hc, hd, hsz, _⟩ => ⟨D, hc, hd, hsz⟩⟩

end Threshold

/-! ### Finite-group word languages -/

/-- Decode a `k`-bit block along `enc : G ↪ BitString k`, mapping words outside `Set.range enc` to
the identity `1 : G`. -/
@[expose] noncomputable def decodeGroupBlock {G : Type*} [Group G] {k : ℕ}
    (enc : G ↪ BitString k) : BitString k → G :=
  Function.extend enc id 1

/-- Decoding `enc g` recovers `g`. -/
@[simp] theorem decodeGroupBlock_enc {G : Type*} [Group G] {k : ℕ}
    (enc : G ↪ BitString k) (g : G) : decodeGroupBlock enc (enc g) = g :=
  enc.injective.extend_apply id 1 g

/-- Product of the `n / k` full `k`-bit blocks of an `n`-bit string `x` in `G`. -/
private noncomputable def groupWordProd {G : Type*} [Group G] {k n : ℕ}
    (enc : G ↪ BitString k) (x : BitString n) : G :=
  (List.ofFn fun i : Fin (n / k) => decodeGroupBlock enc fun j : Fin k =>
    x ⟨i.val * k + j.val, by
      have hi : (i.val + 1) * k ≤ (n / k) * k := Nat.mul_le_mul_right k i.isLt
      have hdiv : (n / k) * k ≤ n := Nat.mul_comm k (n / k) ▸ Nat.mul_div_le n k
      have hj := j.isLt
      nlinarith⟩).prod

/-- **Binary-encoded identity word language** over a group `G` (after
[AllenderKoucky2010, Section 2.2, ECCC TR08-038 Revision 2, p. 7; Proposition 7, p. 11]): a word
`w` belongs to `groupWordLanguage enc` when the product of its `|w| / k` consecutive `k`-bit blocks
equals `1 : G`. Boundary behavior: invalid `k`-bit blocks outside `Set.range enc` are mapped to `1`
via `decodeGroupBlock`, trailing `|w| % k` bits are ignored, and any word with `|w| < k` (or any
word when `k = 0`) has empty block product `1` (so is a member). Over a group, checking
`g₁ ⋯ gₘ = t` reduces to prepending `enc t⁻¹`. -/
noncomputable def groupWordLanguage {G : Type*} [Group G] {k : ℕ}
    (enc : G ↪ BitString k) : Language Bool :=
  Language.ofSlices fun _ x =>
    open scoped Classical in decide (groupWordProd enc x = 1)

/-- Membership of an `n`-bit slice input in `groupWordLanguage enc`. -/
theorem slice_groupWordLanguage_eq_true_iff {G : Type*} [Group G] {k n : ℕ}
    (enc : G ↪ BitString k) (x : BitString n) :
    (groupWordLanguage enc).slice n x = true ↔
      (List.ofFn fun i : Fin (n / k) => decodeGroupBlock enc fun j : Fin k =>
        x ⟨i.val * k + j.val, by
          have hi : (i.val + 1) * k ≤ (n / k) * k := Nat.mul_le_mul_right k i.isLt
          have hdiv : (n / k) * k ≤ n := Nat.mul_comm k (n / k) ▸ Nat.mul_div_le n k
          nlinarith [j.isLt]⟩).prod = 1 := by
  rw [groupWordLanguage, Language.slice_ofSlices]
  exact @decide_eq_true_iff _ (Classical.propDecidable _)

/-- Block index recovery from a flat block-offset position `(i * k + j) / k = i`. -/
theorem block_div {k : ℕ} (hk : 0 < k) (i : ℕ) (j : Fin k) :
    (i * k + j.val) / k = i := by
  rw [mul_comm, Nat.mul_add_div hk, Nat.div_eq_of_lt j.isLt, add_zero]

/-- Intra-block offset recovery from a flat block-offset position `(i * k + j) % k = j`. -/
theorem block_mod {k : ℕ} (i : ℕ) (j : Fin k) :
    (i * k + j.val) % k = j.val := by
  rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]

/-- Padding a list of `m ≤ M` elements with `1`s leaves its monoid product unchanged. -/
theorem prod_ofFn_pad_ones {G : Type*} [Monoid G] {M m : ℕ} (hm : m ≤ M)
    (f : ∀ i < m, G) :
    (List.ofFn fun i : Fin M => if hi : i.val < m then f i.val hi else 1).prod =
      (List.ofFn fun i : Fin m => f i.val i.isLt).prod := by
  have hlist : (List.ofFn fun i : Fin M => if hi : i.val < m then f i.val hi else 1) =
      (List.ofFn fun i : Fin m => f i.val i.isLt) ++ List.replicate (M - m) 1 :=
    List.ext_getElem
      (by simp only [List.length_ofFn, List.length_append, List.length_replicate]; omega)
      fun i h₁ h₂ => by
        rw [List.getElem_ofFn]
        by_cases hi : i < m
        · rw [dite_eq_left hi,
            List.getElem_append_left (by simpa only [List.length_ofFn] using hi),
            List.getElem_ofFn]
        · rw [dite_eq_right hi,
            List.getElem_append_right (by simpa only [List.length_ofFn] using not_lt.1 hi),
            List.getElem_replicate]
  rw [hlist, List.prod_append, List.prod_replicate, one_pow, mul_one]

/-- Product of `R` row products of width `B` equals the flat `R * B` product. -/
theorem prod_ofFn_prod_ofFn {G : Type*} [Monoid G] {R B : ℕ} (g : ℕ → G) :
    (List.ofFn fun r : Fin R => (List.ofFn fun c : Fin B => g (r.val * B + c.val)).prod).prod =
      (List.ofFn fun i : Fin (R * B) => g i.val).prod := by
  induction R generalizing g with
  | zero => simp only [zero_mul, List.ofFn_zero, List.prod_nil]
  | succ R ih =>
    rw [List.ofFn_succ, List.prod_cons, Fin.val_zero, zero_mul]
    simp only [zero_add, Fin.val_succ]
    have hshift : (fun r : Fin R => (List.ofFn fun c : Fin B => g ((r.val + 1) * B + c.val)).prod) =
        fun r : Fin R => (List.ofFn fun c : Fin B => g (B + (r.val * B + c.val))).prod :=
      funext fun r => congrArg List.prod (congrArg List.ofFn (funext fun c =>
        congrArg g (by ring)))
    rw [hshift, ih (fun t => g (B + t)), ← List.prod_append]
    congr 1
    refine List.ext_getElem
      (by simp only [List.length_append, List.length_ofFn]; rw [Nat.add_one_mul]; omega)
      fun idx h₁ h₂ => by
        by_cases hlt : idx < B
        · rw [List.getElem_append_left (by simpa only [List.length_ofFn] using hlt),
            List.getElem_ofFn, List.getElem_ofFn]
        · have hge : B ≤ idx := not_lt.1 hlt
          rw [List.getElem_append_right (by simpa only [List.length_ofFn] using hge),
            List.getElem_ofFn, List.getElem_ofFn]
          simp only [List.length_ofFn, Nat.add_sub_cancel' hge]

/-- Balanced binary tree circuit multiplying `2 ^ h` `k`-bit blocks via `mulStep`. -/
private def blockTreeCircuit {k : ℕ} (mulStep : Circuit signature (k + k) k)
    (pad : BitString k) : (h : ℕ) → Circuit signature (2 ^ h * k) k
  | 0 =>
    let oneConst : Circuit signature (2 ^ 0 * k) k :=
      Circuit.pi fun t : Fin k => Circuit.oneGate (Op.const (pad t)) Fin.elim0
    mulStep.comp
      ((Circuit.wiring signature fun j : Fin k => ⟨j.val, by rw [pow_zero, one_mul]; exact j.isLt⟩)
        |>.append oneConst)
  | h + 1 =>
    let left := (blockTreeCircuit mulStep pad h).comp
      (Circuit.wiring signature fun i : Fin (2 ^ h * k) =>
        ⟨i.val, by have := i.isLt; rw [pow_succ]; nlinarith⟩)
    let right := (blockTreeCircuit mulStep pad h).comp
      (Circuit.wiring signature fun i : Fin (2 ^ h * k) =>
        ⟨2 ^ h * k + i.val, by have := i.isLt; rw [pow_succ]; nlinarith⟩)
    mulStep.comp (left.append right)

private theorem eval_blockTreeCircuit {G : Type*} [Group G] {k : ℕ} (enc : G ↪ BitString k)
    (mulStep : Circuit signature (k + k) k)
    (hmul : ∀ y₁ y₂ : BitString k, mulStep.eval interpretation (Fin.append y₁ y₂) =
      enc (decodeGroupBlock enc y₁ * decodeGroupBlock enc y₂))
    (h : ℕ) (z : BitString (2 ^ h * k)) :
    (blockTreeCircuit mulStep (enc 1) h).eval interpretation z =
      enc ((List.ofFn fun i : Fin (2 ^ h) => decodeGroupBlock enc fun j : Fin k =>
        z ⟨i.val * k + j.val, by
          have : (i.val + 1) * k ≤ 2 ^ h * k := Nat.mul_le_mul_right k i.isLt
          nlinarith [j.isLt]⟩).prod) := by
  induction h with
  | zero =>
    dsimp only [blockTreeCircuit]
    rw [Circuit.eval_comp, Circuit.eval_append, Circuit.eval_wiring]
    have hone : (Circuit.pi fun t : Fin k =>
        Circuit.oneGate (σ := signature) (n := 2 ^ 0 * k) (Op.const (enc 1 t)) Fin.elim0).eval
        interpretation z = enc 1 := funext fun t => by
      simp only [Circuit.eval_pi]
      rfl
    rw [hone, hmul, decodeGroupBlock_enc, mul_one]
    congr 1
    have hlist : (List.ofFn fun i : Fin (2 ^ 0) => decodeGroupBlock enc fun j : Fin k =>
        z ⟨i.val * k + j.val, by
          have : (i.val + 1) * k ≤ 2 ^ 0 * k := Nat.mul_le_mul_right k i.isLt
          nlinarith [j.isLt]⟩) =
        [decodeGroupBlock enc fun j : Fin k =>
          z ⟨j.val, by rw [pow_zero, one_mul]; exact j.isLt⟩] := by
      change List.ofFn (fun i : Fin 1 => _) = [_]
      rw [List.ofFn_succ, List.ofFn_zero]
      simp only [Fin.val_zero, zero_mul, zero_add]
    rw [hlist, List.prod_singleton]
    rfl
  | succ h ih =>
    have h2len : ∀ i < 2 ^ h * k, i < 2 ^ (h + 1) * k ∧ 2 ^ h * k + i < 2 ^ (h + 1) * k :=
      fun i hi => by
        have h2 : 2 ^ (h + 1) * k = 2 ^ h * k + 2 ^ h * k := by
          rw [pow_succ]
          ring
        exact ⟨by omega, by omega⟩
    let zL : BitString (2 ^ h * k) := fun i => z ⟨i.val, (h2len i.val i.isLt).1⟩
    let zR : BitString (2 ^ h * k) := fun i => z ⟨2 ^ h * k + i.val, (h2len i.val i.isLt).2⟩
    have hev : (blockTreeCircuit mulStep (enc 1) (h + 1)).eval interpretation z =
        mulStep.eval interpretation (Fin.append
          ((blockTreeCircuit mulStep (enc 1) h).eval interpretation zL)
          ((blockTreeCircuit mulStep (enc 1) h).eval interpretation zR)) := by
      dsimp only [blockTreeCircuit]
      rw [Circuit.eval_comp, Circuit.eval_append, Circuit.eval_comp, Circuit.eval_comp,
        Circuit.eval_wiring, Circuit.eval_wiring]
      rfl
    rw [hev, ih zL, ih zR, hmul, decodeGroupBlock_enc, decodeGroupBlock_enc, ← List.prod_append]
    let listOf {m : ℕ} (w : BitString (m * k)) : List G :=
      List.ofFn fun i : Fin m => decodeGroupBlock enc fun j : Fin k =>
        w ⟨i.val * k + j.val, by
          have := Nat.mul_le_mul_right k i.isLt
          nlinarith [j.isLt]⟩
    change enc (listOf zL ++ listOf zR).prod = enc (listOf z).prod
    congr 2
    refine List.ext_getElem
      (by simp only [listOf, List.length_append, List.length_ofFn, pow_succ]; ring)
      fun i h₁ h₂ => by
        have hlenL : (listOf zL).length = 2 ^ h := List.length_ofFn
        by_cases hi : i < 2 ^ h
        · rw [List.getElem_append_left (hlenL.symm ▸ hi)]
          simp only [listOf, List.getElem_ofFn]
          rfl
        · have hge : 2 ^ h ≤ i := not_lt.1 hi
          rw [List.getElem_append_right (hlenL.symm ▸ hge)]
          simp only [listOf, List.getElem_ofFn, hlenL]
          congr 1
          funext j
          have hmul_sub : 2 ^ h * k + (i - 2 ^ h) * k = i * k := by
            rw [← Nat.add_mul, Nat.add_sub_cancel' hge]
          exact congrArg z (Fin.ext (by dsimp only; omega))

private theorem depth_blockTreeCircuit_le {k : ℕ} (mulStep : Circuit signature (k + k) k)
    (pad : BitString k) (h : ℕ) :
    (blockTreeCircuit mulStep pad h).depth ≤ (h + 2) * max mulStep.depth 1 := by
  induction h with
  | zero => circuit_bound [blockTreeCircuit]
  | succ h ih => circuit_bound [blockTreeCircuit]

private theorem size_blockTreeCircuit_le {k : ℕ} (mulStep : Circuit signature (k + k) k)
    (pad : BitString k) (h : ℕ) :
    (blockTreeCircuit mulStep pad h).size ≤ (2 ^ (h + 1) - 1) * (mulStep.size + k) := by
  induction h with
  | zero =>
    simp only [blockTreeCircuit, circuit_simps, sum_const, card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one, zero_add, show 2 ^ 1 - 1 = 1 by decide, one_mul]
    omega
  | succ h ih =>
    simp only [blockTreeCircuit, circuit_simps, zero_add]
    have hpow : 2 * (2 ^ (h + 1) - 1) + 1 = 2 ^ (h + 2) - 1 := by
      have h1 : 1 ≤ 2 ^ (h + 1) := Nat.one_le_two_pow
      rw [pow_succ' 2 (h + 1)]
      omega
    calc (blockTreeCircuit mulStep pad h).size +
          (blockTreeCircuit mulStep pad h).size + mulStep.size
        ≤ 2 * ((2 ^ (h + 1) - 1) * (mulStep.size + k)) + (mulStep.size + k) := by omega
      _ = (2 * (2 ^ (h + 1) - 1) + 1) * (mulStep.size + k) := by ring
      _ = (2 ^ (h + 2) - 1) * (mulStep.size + k) := by rw [hpow]

/-- Depth-`1` circuit padding the `n / k` full `k`-bit blocks of an `n`-bit string to `M` blocks
with copies of `pad`. -/
private def padBlocksCircuit {k : ℕ} (hk : 1 ≤ k) (pad : BitString k) (n M : ℕ) :
    Circuit signature n (M * k) :=
  Circuit.pi fun idx : Fin (M * k) =>
    if hlt : idx.val / k < n / k then
      Circuit.wiring signature fun _ => ⟨(idx.val / k) * k + idx.val % k, by
        have h1 : (idx.val / k + 1) * k ≤ (n / k) * k := Nat.mul_le_mul_right k hlt
        have hdiv : (n / k) * k ≤ n := Nat.mul_comm k (n / k) ▸ Nat.mul_div_le n k
        have h2 := Nat.mod_lt idx.val hk
        nlinarith⟩
    else
      Circuit.oneGate (Op.const (pad ⟨idx.val % k, Nat.mod_lt idx.val hk⟩)) Fin.elim0

private theorem eval_padBlocksCircuit {G : Type*} [Group G] {k : ℕ} (hk : 1 ≤ k)
    (enc : G ↪ BitString k) (n M : ℕ) (x : BitString n) (i : Fin M) :
    (decodeGroupBlock enc fun j : Fin k =>
      (padBlocksCircuit hk (enc 1) n M).eval interpretation x ⟨i.val * k + j.val, by
        have : (i.val + 1) * k ≤ M * k := Nat.mul_le_mul_right k i.isLt
        nlinarith [j.isLt]⟩) =
    if hi : i.val < n / k then
      decodeGroupBlock enc fun j : Fin k => x ⟨i.val * k + j.val, by
        have h1 : (i.val + 1) * k ≤ (n / k) * k := Nat.mul_le_mul_right k hi
        have hdiv : (n / k) * k ≤ n := Nat.mul_comm k (n / k) ▸ Nat.mul_div_le n k
        nlinarith [j.isLt]⟩
    else 1 := by
  split_ifs with hi
  · congr 1
    funext j
    simp only [padBlocksCircuit, Circuit.eval_pi, block_div hk, block_mod, dite_eq_left hi,
      Circuit.eval_wiring]
    exact congrArg x (Fin.ext rfl)
  · have henc : (fun j : Fin k => (padBlocksCircuit hk (enc 1) n M).eval interpretation x
        ⟨i.val * k + j.val, by
          have : (i.val + 1) * k ≤ M * k := Nat.mul_le_mul_right k i.isLt
          nlinarith [j.isLt]⟩) = enc 1 := funext fun j => by
      simp only [padBlocksCircuit, Circuit.eval_pi, block_div hk, block_mod, dite_eq_right hi,
        Circuit.eval_oneGate, interpretation]
    rw [henc, decodeGroupBlock_enc]

private theorem depth_padBlocksCircuit_le {k : ℕ} (hk : 1 ≤ k) (pad : BitString k) (n M : ℕ) :
    (padBlocksCircuit hk pad n M).depth ≤ 1 := by
  circuit_bound [padBlocksCircuit]

private theorem size_padBlocksCircuit_le {k : ℕ} (hk : 1 ≤ k) (pad : BitString k) (n M : ℕ) :
    (padBlocksCircuit hk pad n M).size ≤ M * k := by
  rw [padBlocksCircuit, Circuit.size_pi]
  refine (sum_le_sum (g := fun _ => 1) fun _ _ => ?_).trans_eq
    (by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one])
  split_ifs
  · rw [Circuit.size_wiring]
    exact zero_le_one
  · exact (Circuit.size_oneGate _ _).le

/-- Every binary-encoded identity word language over a group (automatically finite since `G` embeds
into `BitString k`) lies in `NC 1`, via a balanced binary tree of constant-size `k`-bit group
multiplication circuits of logarithmic depth and linear size. -/
theorem groupWordLanguage_mem_NC_one {G : Type*} [Group G] {k : ℕ}
    (enc : G ↪ BitString k) : groupWordLanguage enc ∈ NC 1 := by
  classical
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ⟨1, fun _ => 1, by fun_prop, fun n =>
      ⟨Circuit.oneGate (Op.const true) Fin.elim0, fun x => funext fun o => ?_,
        (Circuit.depth_oneGate _ _).le.trans (by simp only [one_mul, pow_one]; omega),
        (Circuit.size_oneGate _ _).le⟩⟩
    rw [Subsingleton.elim o 0, Circuit.eval_oneGate, interpretation, single_apply]
    symm
    rw [slice_groupWordLanguage_eq_true_iff]
    simp only [Nat.div_zero, List.ofFn_zero, List.prod_nil]
  let mulBit (t : Fin k) : BooleanFunction (k + k) := fun z =>
    enc (decodeGroupBlock enc (fun j => z (Fin.castAdd k j)) *
      decodeGroupBlock enc (fun j => z (Fin.natAdd k j))) t
  choose mulC hmulC_comp _ using fun t : Fin k =>
    exists_computes_size_eq_complexity (I := interpretation) (f := single (mulBit t))
  let mulStep : Circuit signature (k + k) k := Circuit.pi mulC
  have hmul : ∀ y₁ y₂ : BitString k,
      mulStep.eval interpretation (Fin.append y₁ y₂) =
        enc (decodeGroupBlock enc y₁ * decodeGroupBlock enc y₂) := fun y₁ y₂ => funext fun t => by
    simp only [mulStep, Circuit.eval_pi]
    rw [congrFun (hmulC_comp t (Fin.append y₁ y₂)) 0, single_apply]
    simp only [mulBit, Fin.append_left, Fin.append_right]
  let dMul := max mulStep.depth 1
  let sMul := mulStep.size
  choose eq1C heq1C_comp _ using
    exists_computes_size_eq_complexity (I := interpretation)
      (f := single fun y : BitString k => decide (y = enc 1))
  refine PolylogDepth.mem_iff.2 ⟨3 * dMul + eq1C.depth + 2, fun n =>
      6 * (n + 1) * (sMul + k + 1) + eq1C.size + 1, by fun_prop, fun n => ?_⟩
  let m := n / k
  rcases m.eq_zero_or_pos with hm0 | hm_pos
  · refine ⟨Circuit.oneGate (Op.const true) Fin.elim0, fun x => funext fun o => ?_,
      (Circuit.depth_oneGate _ _).le.trans (by
        change 1 ≤ (3 * dMul + eq1C.depth + 2) * (Nat.log 2 n + 1) ^ 1
        rw [pow_one]
        nlinarith [Nat.zero_le (Nat.log 2 n)]),
      by simp only [Circuit.size_oneGate]; omega⟩
    rw [Subsingleton.elim o 0, Circuit.eval_oneGate, interpretation, single_apply]
    symm
    rw [slice_groupWordLanguage_eq_true_iff]
    simp only [show n / k = 0 from hm0, List.ofFn_zero, List.prod_nil]
  · let h := Nat.clog 2 m
    have hm_le : m ≤ 2 ^ h := Nat.le_pow_clog one_lt_two m
    let padIn := padBlocksCircuit hk (enc 1) n (2 ^ h)
    let fullC : Circuit signature n 1 :=
      eq1C.comp ((blockTreeCircuit mulStep (enc 1) h).comp padIn)
    refine ⟨fullC, fun x => funext fun o => ?_, ?_, ?_⟩
    · rw [Subsingleton.elim o 0]
      dsimp only [fullC]
      rw [Circuit.eval_comp, Circuit.eval_comp, eval_blockTreeCircuit enc mulStep hmul,
        congrFun (heq1C_comp _) 0, single_apply, single_apply, Bool.eq_iff_iff, decide_eq_true_iff,
        enc.apply_eq_iff_eq, slice_groupWordLanguage_eq_true_iff]
      dsimp only [padIn]
      simp only [eval_padBlocksCircuit hk enc n (2 ^ h) x]
      rw [prod_ofFn_pad_ones (f := fun i hi => decodeGroupBlock enc fun j : Fin k =>
        x ⟨i * k + j.val, by
          have h1 : (i + 1) * k ≤ (n / k) * k := Nat.mul_le_mul_right k hi
          have hdiv : (n / k) * k ≤ n := Nat.mul_comm k (n / k) ▸ Nat.mul_div_le n k
          nlinarith [j.isLt]⟩) hm_le]
    · have hpad_d : padIn.depth ≤ 1 := depth_padBlocksCircuit_le hk (enc 1) n (2 ^ h)
      have hh_le : h ≤ Nat.log 2 n + 1 :=
        (Nat.clog_le_iff_le_pow one_lt_two).2
          ((Nat.div_le_self n k).trans (Nat.lt_pow_succ_log_self one_lt_two n).le)
      have hd3 : (blockTreeCircuit mulStep (enc 1) h).depth ≤ (h + 2) * dMul :=
        depth_blockTreeCircuit_le mulStep (enc 1) h
      have hmul_d : (h + 2) * dMul ≤ 3 * dMul * (Nat.log 2 n + 1) := by nlinarith
      have heq_d : eq1C.depth ≤ eq1C.depth * (Nat.log 2 n + 1) :=
        Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
      have hsum : (3 * dMul + eq1C.depth + 2) * (Nat.log 2 n + 1) ^ 1 =
          3 * dMul * (Nat.log 2 n + 1) + eq1C.depth * (Nat.log 2 n + 1) +
            2 * (Nat.log 2 n + 1) := by
        ring
      rw [hsum]
      circuit_bound [fullC]
    · have h2h : 2 ^ h ≤ 2 * n := by
        rcases eq_or_ne h 0 with hh0 | hh_ne
        · rw [hh0, pow_zero]
          have : 1 ≤ n := lt_of_lt_of_le hm_pos (Nat.div_le_self n k)
          omega
        · have hlt : 2 ^ (h - 1) < m := (Nat.lt_clog_iff_pow_lt one_lt_two).1 (by omega)
          have hmn : m ≤ n := Nat.div_le_self n k
          have : 2 ^ h = 2 * 2 ^ (h - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
          omega
      have ht_sz : (blockTreeCircuit mulStep (enc 1) h).size ≤ 4 * n * (sMul + k) :=
        calc (blockTreeCircuit mulStep (enc 1) h).size
            ≤ 2 ^ (h + 1) * (sMul + k) :=
              (size_blockTreeCircuit_le _ _ h).trans (Nat.mul_le_mul_right _ (Nat.sub_le _ 1))
          _ = 2 * 2 ^ h * (sMul + k) := by rw [pow_succ' 2 h]
          _ ≤ 4 * n * (sMul + k) := Nat.mul_le_mul_right _ (by omega)
      have hp_sz : padIn.size ≤ 2 * n * k :=
        (size_padBlocksCircuit_le hk (enc 1) n (2 ^ h)).trans (Nat.mul_le_mul_right k h2h)
      dsimp only [fullC]
      rw [Circuit.size_comp, Circuit.size_comp]
      nlinarith

/-- Disjunction circuit over `oracleSignature` on `r` inputs: depth `≤ r + 1`, size `r + 1`,
wire count `2 * r`, and zero oracle gates. -/
private def orAllOracle : (r : ℕ) → Circuit oracleSignature r 1
  | 0 => Circuit.oneGate (σ := oracleSignature) (.base (.const false)) Fin.elim0
  | r + 1 =>
    let tail := (orAllOracle r).comp
      (Circuit.wiring oracleSignature fun i : Fin r => i.succ)
    (Circuit.oneGate (σ := oracleSignature) (.base .or) id).comp
      ((Circuit.wiring oracleSignature fun _ : Fin 1 => 0).append tail)

private theorem eval_orAllOracle {A : Language Bool} (r : ℕ) (y : BitString r) :
    (orAllOracle r).eval (oracleInterpretation A) y 0 = decide (∃ i : Fin r, y i = true) := by
  induction r with
  | zero =>
    simp only [orAllOracle, Circuit.eval_oneGate, oracleInterpretation_base, interpretation]
    exact (decide_eq_false fun ⟨i, _⟩ => i.elim0).symm
  | succ r ih =>
    simp only [orAllOracle, circuit_simps, oracleInterpretation_base, interpretation]
    change (y 0 || (orAllOracle r).eval (oracleInterpretation A) (fun i => y i.succ) 0) = _
    rw [ih, Bool.eq_iff_iff, Bool.or_eq_true, decide_eq_true_iff, decide_eq_true_iff,
      Fin.exists_fin_succ]

private theorem size_orAllOracle (r : ℕ) : (orAllOracle r).size = r + 1 := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [orAllOracle, circuit_simps, ih]
    omega

private theorem totalFanIn_orAllOracle (r : ℕ) : (orAllOracle r).totalFanIn = 2 * r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    dsimp only [orAllOracle, Circuit.totalFanIn]
    rw [Circuit.cost_program_comp, Circuit.cost_program_append, Circuit.cost_program_comp,
      Circuit.cost_program_wiring, Circuit.cost_program_wiring, Circuit.cost_program_oneGate]
    change 0 + (0 + (orAllOracle r).totalFanIn) + 2 = 2 * (r + 1)
    omega

private theorem depth_orAllOracle_le (r : ℕ) : (orAllOracle r).depth ≤ r + 1 := by
  induction r with
  | zero => simp only [orAllOracle, Circuit.depth_oneGate, le_rfl]
  | succ r ih => circuit_bound [orAllOracle]

private theorem queryWeight_orAllOracle (r : ℕ) :
    (orAllOracle r).depthWith OracleOp.queryWeight = 0 := by
  induction r with
  | zero => exact Circuit.depthWith_oneGate _ _ _
  | succ r ih =>
    exact Nat.eq_zero_of_le_zero (by circuit_bound [orAllOracle, OracleOp.queryWeight_base])

private theorem queryArityAtMost_orAllOracle (r ℓ : ℕ) :
    (orAllOracle r).QueryArityAtMost ℓ := by
  induction r with
  | zero => exact (Circuit.queryArityAtMost_oneGate _ _ _).2 (Nat.zero_le ℓ)
  | succ r ih =>
    exact ((Circuit.queryArityAtMost_oneGate _ _ _).2 (Nat.zero_le ℓ)).comp
      (Circuit.QueryArityAtMost.append trivial (ih.comp trivial))

/-! #### One-step `O(√n)` self-reduction circuit for finite-group word languages -/

section GroupSqrtStep

variable {G : Type*} [Group G] {k : ℕ} (hk : 1 ≤ k) (enc : G ↪ BitString k)
  {cG : ℕ} (eG : Fin cG ≃ G) (n B : ℕ)

/-- Wire index of constant `false` or `true` in `groupSqrtWithConsts n`. -/
private def groupSqrtConstWire (n : ℕ) (b : Bool) : Fin (n + (1 + 1)) :=
  if b then Fin.natAdd n (Fin.natAdd 1 0) else Fin.natAdd n (Fin.castAdd 1 0)

/-- Appends constant `false` and `true` wires to the `n` inputs. -/
private def groupSqrtWithConsts (n : ℕ) : Circuit oracleSignature n (n + (1 + 1)) :=
  (Circuit.wiring oracleSignature id).append
    ((Circuit.oneGate (σ := oracleSignature) (.base (.const false)) Fin.elim0).append
      (Circuit.oneGate (σ := oracleSignature) (.base (.const true)) Fin.elim0))

/-- Input wiring for the oracle query testing whether block `r` multiplies to `eG idx`. -/
private def groupSqrtBlockQueryArgs (r : Fin B) (idx : Fin cG) (p : Fin ((B + 1) * k)) :
    Fin (n + (1 + 1)) :=
  if p.val / k = 0 then
    groupSqrtConstWire n (enc (eG idx)⁻¹ ⟨p.val % k, Nat.mod_lt p.val hk⟩)
  else
    let pos := r.val * B + (p.val / k - 1)
    if hpos : pos < n / k then
      Fin.castAdd (1 + 1) ⟨pos * k + p.val % k, by
        have h1 : (pos + 1) * k ≤ (n / k) * k := Nat.mul_le_mul_right k hpos
        have hdiv : (n / k) * k ≤ n := Nat.mul_comm k (n / k) ▸ Nat.mul_div_le n k
        have h2 := Nat.mod_lt p.val hk
        nlinarith⟩
    else
      groupSqrtConstWire n (enc 1 ⟨p.val % k, Nat.mod_lt p.val hk⟩)

/-- Parallel layer of `B * cG` oracle gates testing `blockProd x r = eG idx`. -/
private def groupSqrtAllInd : Circuit oracleSignature (n + (1 + 1)) (B * cG) :=
  Circuit.pi fun p : Fin (B * cG) =>
    let rc := finProdFinEquiv.symm p
    Circuit.oneGate (σ := oracleSignature) (.query ((B + 1) * k))
      (groupSqrtBlockQueryArgs hk enc eG n B rc.1 rc.2)

/-- Reconstruct bit `t` of the unique group element whose indicator is `true`. -/
private def groupSqrtDecodeBit (t : Fin k) : Circuit oracleSignature cG 1 :=
  let L : List (Fin cG) := (List.finRange cG).filter fun idx => enc (eG idx) t
  (orAllOracle L.length).comp
    (Circuit.wiring oracleSignature fun i : Fin L.length => L[i.val]'i.isLt)

/-- Parallel layer decoding the `B * cG` block indicators into `B` `k`-bit block encodings. -/
private def groupSqrtAllCodes : Circuit oracleSignature (B * cG) (B * k) :=
  Circuit.pi fun p : Fin (B * k) =>
    let r : Fin B := ⟨p.val / k, Nat.div_lt_of_lt_mul (by linarith [p.isLt, mul_comm B k])⟩
    let t : Fin k := ⟨p.val % k, Nat.mod_lt p.val hk⟩
    (groupSqrtDecodeBit enc eG t).comp
      (Circuit.wiring oracleSignature fun idx : Fin cG => finProdFinEquiv (r, idx))

/-- One-step `O(√n)` pure oracle self-reduction circuit for `groupWordLanguage enc`. -/
private def groupSqrtStep : Circuit oracleSignature n 1 :=
  (((Circuit.oneGate (σ := oracleSignature) (.query (B * k)) id).comp
    (groupSqrtAllCodes hk enc eG B)).comp
    (groupSqrtAllInd hk enc eG n B)).comp
    (groupSqrtWithConsts n)

private noncomputable def groupSqrtElemAt (x : BitString n) (pos : ℕ) : G :=
  if hpos : pos < n / k then
    decodeGroupBlock enc fun j : Fin k => x ⟨pos * k + j.val, by
      have h1 : (pos + 1) * k ≤ (n / k) * k := Nat.mul_le_mul_right k hpos
      have hdiv : (n / k) * k ≤ n := Nat.mul_comm k (n / k) ▸ Nat.mul_div_le n k
      nlinarith [j.isLt]⟩
  else 1

private noncomputable def groupSqrtBlockProd (x : BitString n) (r : Fin B) : G :=
  (List.ofFn fun col : Fin B => groupSqrtElemAt enc n x (r.val * B + col.val)).prod

private theorem eval_groupSqrtWithConsts_in {A : Language Bool} (x : BitString n) (i : Fin n) :
    (groupSqrtWithConsts n).eval (oracleInterpretation A) x (Fin.castAdd (1 + 1) i) = x i := by
  dsimp only [groupSqrtWithConsts]
  rw [Circuit.eval_append, Fin.append_left, Circuit.eval_wiring]
  rfl

private theorem eval_groupSqrtWithConsts_const {A : Language Bool} (x : BitString n) (b : Bool) :
    (groupSqrtWithConsts n).eval (oracleInterpretation A) x (groupSqrtConstWire n b) = b := by
  dsimp only [groupSqrtWithConsts, groupSqrtConstWire]
  cases b <;>
    simp only [Bool.false_eq_true, ↓reduceIte, Circuit.eval_append, Fin.append_right,
      Fin.append_left, Circuit.eval_oneGate, oracleInterpretation_base, interpretation]

private theorem eval_groupSqrtAllInd [DecidableEq G] (x : BitString n) (r : Fin B)
    (idx : Fin cG) :
    (groupSqrtAllInd hk enc eG n B).eval (oracleInterpretation (groupWordLanguage enc))
      ((groupSqrtWithConsts n).eval (oracleInterpretation (groupWordLanguage enc)) x)
      (finProdFinEquiv (r, idx)) =
      decide (groupSqrtBlockProd enc n B x r = eG idx) := by
  let A := groupWordLanguage enc
  let wc := (groupSqrtWithConsts n).eval (oracleInterpretation A) x
  have hev : (groupSqrtAllInd hk enc eG n B).eval (oracleInterpretation A) wc
      (finProdFinEquiv (r, idx)) = A.slice ((B + 1) * k)
        (fun p => wc (groupSqrtBlockQueryArgs hk enc eG n B r idx p)) := by
    rw [groupSqrtAllInd, Circuit.eval_pi]
    dsimp only
    rw [Equiv.symm_apply_apply]
    rfl
  rw [hev, Bool.eq_iff_iff, slice_groupWordLanguage_eq_true_iff, decide_eq_true_iff]
  have hdiv_len : ((B + 1) * k) / k = B + 1 := Nat.mul_div_cancel _ hk
  let lhsFn (i : Fin (((B + 1) * k) / k)) : G :=
    decodeGroupBlock enc fun j : Fin k =>
      wc (groupSqrtBlockQueryArgs hk enc eG n B r idx ⟨i.val * k + j.val, by
        have h1 : (i.val + 1) * k ≤ (((B + 1) * k) / k) * k := Nat.mul_le_mul_right k i.isLt
        have h2 : (((B + 1) * k) / k) * k ≤ (B + 1) * k := Nat.mul_comm k _ ▸ Nat.mul_div_le _ _
        nlinarith [j.isLt]⟩)
  have hblocks : List.ofFn lhsFn =
      (eG idx)⁻¹ :: List.ofFn fun col : Fin B => groupSqrtElemAt enc n x (r.val * B + col.val) :=
    List.ext_getElem (by rw [List.length_ofFn, List.length_cons, List.length_ofFn, hdiv_len])
      fun i h₁ h₂ => by
        rw [List.getElem_ofFn]
        dsimp only [lhsFn]
        rcases i with _ | col
        · rw [List.getElem_cons_zero]
          have henc : (fun j : Fin k =>
              wc (groupSqrtBlockQueryArgs hk enc eG n B r idx ⟨0 * k + j.val,
                lt_of_lt_of_le (by simpa only [zero_mul, zero_add] using j.isLt)
                  (Nat.le_mul_of_pos_left k (Nat.succ_pos B))⟩)) = enc (eG idx)⁻¹ :=
            funext fun j => by
              dsimp only [wc, groupSqrtBlockQueryArgs]
              rw [ite_eq_left (block_div hk 0 j), eval_groupSqrtWithConsts_const]
              exact congrArg (enc (eG idx)⁻¹) (Fin.ext (block_mod 0 j))
          rw [henc, decodeGroupBlock_enc]
        · rw [List.getElem_cons_succ, List.getElem_ofFn]
          have hc_lt : col < B := by
            rw [List.length_cons, List.length_ofFn] at h₂
            omega
          have hne : ∀ j : Fin k, ((col + 1) * k + j.val) / k ≠ 0 := fun j => by
            rw [block_div hk]
            omega
          have hsub : ∀ j : Fin k, ((col + 1) * k + j.val) / k - 1 = col := fun j => by
            rw [block_div hk]
            omega
          dsimp only [groupSqrtElemAt]
          by_cases hpos : r.val * B + col < n / k
          · rw [dite_eq_left hpos]
            congr 1
            funext j
            dsimp only [wc, groupSqrtBlockQueryArgs]
            rw [ite_eq_right (hne j), dite_eq_left (by rwa [hsub j]), eval_groupSqrtWithConsts_in]
            exact congrArg x (Fin.ext (by simp only [hsub j, block_mod]))
          · rw [dite_eq_right hpos]
            have henc : (fun j : Fin k =>
                wc (groupSqrtBlockQueryArgs hk enc eG n B r idx ⟨(col + 1) * k + j.val, by
                  have : (col + 2) * k ≤ (B + 1) * k := Nat.mul_le_mul_right k (by omega)
                  nlinarith [j.isLt]⟩)) = enc 1 := funext fun j => by
              dsimp only [wc, groupSqrtBlockQueryArgs]
              rw [ite_eq_right (hne j), dite_eq_right (by rwa [hsub j]),
                eval_groupSqrtWithConsts_const]
              exact congrArg (enc 1) (Fin.ext (block_mod (col + 1) j))
            rw [henc, decodeGroupBlock_enc]
  change (List.ofFn lhsFn).prod = 1 ↔ _
  rw [hblocks, List.prod_cons, inv_mul_eq_one, eq_comm]
  rfl

private theorem eval_groupSqrtAllCodes (x : BitString n) (r : Fin B) (j : Fin k) :
    (groupSqrtAllCodes hk enc eG B).eval (oracleInterpretation (groupWordLanguage enc))
      ((groupSqrtAllInd hk enc eG n B).eval (oracleInterpretation (groupWordLanguage enc))
        ((groupSqrtWithConsts n).eval (oracleInterpretation (groupWordLanguage enc)) x))
      ⟨r.val * k + j.val, by
        have : (r.val + 1) * k ≤ B * k := Nat.mul_le_mul_right k r.isLt
        nlinarith [j.isLt]⟩ = enc (groupSqrtBlockProd enc n B x r) j := by
  classical
  have hr_eq : (⟨(r.val * k + j.val) / k, Nat.div_lt_of_lt_mul (by
      have := r.isLt
      nlinarith [j.isLt])⟩ : Fin B) = r := Fin.ext (block_div hk r.val j)
  have hj_eq : (⟨(r.val * k + j.val) % k, Nat.mod_lt _ hk⟩ : Fin k) = j :=
    Fin.ext (block_mod r.val j)
  rw [groupSqrtAllCodes, Circuit.eval_pi]
  dsimp only
  rw [hr_eq, hj_eq, Circuit.eval_comp, Circuit.eval_wiring]
  dsimp only [groupSqrtDecodeBit]
  rw [Circuit.eval_comp, Circuit.eval_wiring, eval_orAllOracle, Bool.eq_iff_iff, decide_eq_true_iff]
  let L : List (Fin cG) := (List.finRange cG).filter fun idx => enc (eG idx) j
  constructor
  · rintro ⟨i, hi⟩
    have hcell := eval_groupSqrtAllInd hk enc eG n B x r (L[i.val]'i.isLt)
    have hi' : groupSqrtBlockProd enc n B x r = eG (L[i.val]'i.isLt) :=
      decide_eq_true_iff.1 (hcell.symm.trans hi)
    exact hi' ▸ (List.mem_filter.1 (List.getElem_mem i.isLt)).2
  · intro hbit
    let idx₀ := eG.symm (groupSqrtBlockProd enc n B x r)
    have hmem : idx₀ ∈ L := List.mem_filter.2 ⟨List.mem_finRange idx₀, by
      simpa only [idx₀, Equiv.apply_symm_apply] using hbit⟩
    obtain ⟨i, hi_lt, hi_eq⟩ := List.getElem_of_mem hmem
    refine ⟨⟨i, hi_lt⟩, (eval_groupSqrtAllInd hk enc eG n B x r (L[i]'hi_lt)).trans ?_⟩
    rw [hi_eq, decide_eq_true_iff]
    simp only [idx₀, Equiv.apply_symm_apply]

private theorem eval_groupSqrtStep (hsq : n / k ≤ B * B) :
    (groupSqrtStep hk enc eG n B).Computes (oracleInterpretation (groupWordLanguage enc))
      (single ((groupWordLanguage enc).slice n)) := by
  intro x
  funext o
  rw [Subsingleton.elim o 0]
  let A := groupWordLanguage enc
  let y : BitString (B * k) :=
    (groupSqrtAllCodes hk enc eG B).eval (oracleInterpretation A)
      ((groupSqrtAllInd hk enc eG n B).eval (oracleInterpretation A)
        ((groupSqrtWithConsts n).eval (oracleInterpretation A) x))
  have hev : (groupSqrtStep hk enc eG n B).eval (oracleInterpretation A) x 0 =
      A.slice (B * k) y := by
    dsimp only [groupSqrtStep, y]
    rw [Circuit.eval_comp, Circuit.eval_comp, Circuit.eval_comp]
    rfl
  rw [hev, single_apply, Bool.eq_iff_iff, slice_groupWordLanguage_eq_true_iff,
    slice_groupWordLanguage_eq_true_iff]
  have hdiv : (B * k) / k = B := Nat.mul_div_cancel _ hk
  have htop_list : (List.ofFn fun i : Fin ((B * k) / k) => decodeGroupBlock enc fun j : Fin k =>
      y ⟨i.val * k + j.val, by
        have h1 : (i.val + 1) * k ≤ ((B * k) / k) * k := Nat.mul_le_mul_right k i.isLt
        have h2 : ((B * k) / k) * k ≤ B * k := Nat.mul_comm k _ ▸ Nat.mul_div_le _ _
        nlinarith [j.isLt]⟩) =
      List.ofFn fun r : Fin B => groupSqrtBlockProd enc n B x r :=
    List.ext_getElem (by rw [List.length_ofFn, List.length_ofFn, hdiv]) fun r h₁ h₂ => by
      rw [List.getElem_ofFn, List.getElem_ofFn]
      have hr_lt : r < B := by simpa only [List.length_ofFn] using h₂
      have henc : (fun j : Fin k => y ⟨r * k + j.val, by
          have : (r + 1) * k ≤ B * k := Nat.mul_le_mul_right k hr_lt
          nlinarith [j.isLt]⟩) = enc (groupSqrtBlockProd enc n B x ⟨r, hr_lt⟩) :=
        funext fun j => eval_groupSqrtAllCodes hk enc eG n B x ⟨r, hr_lt⟩ j
      rw [henc, decodeGroupBlock_enc]
  rw [htop_list]
  dsimp only [groupSqrtBlockProd]
  rw [prod_ofFn_prod_ofFn (groupSqrtElemAt enc n x)]
  dsimp only [groupSqrtElemAt]
  rw [prod_ofFn_pad_ones (f := fun i hi => decodeGroupBlock enc fun j : Fin k =>
    x ⟨i * k + j.val, by
      have h1 : (i + 1) * k ≤ (n / k) * k := Nat.mul_le_mul_right k hi
      have hdiv : (n / k) * k ≤ n := Nat.mul_comm k (n / k) ▸ Nat.mul_div_le n k
      nlinarith [j.isLt]⟩) hsq]

private theorem depth_groupSqrtStep_le :
    (groupSqrtStep hk enc eG n B).depth ≤ cG + 5 := by
  have hcodes : ∀ j : Fin k, (groupSqrtDecodeBit enc eG j).depth ≤ cG + 1 := fun j => by
    have := depth_orAllOracle_le ((List.finRange cG).filter fun idx => enc (eG idx) j).length
    have := (List.length_filter_le (fun idx : Fin cG => enc (eG idx) j)
      (List.finRange cG)).trans_eq List.length_finRange
    circuit_bound [groupSqrtDecodeBit]
  circuit_bound [groupSqrtStep, groupSqrtWithConsts, groupSqrtAllInd, groupSqrtAllCodes]

private theorem adaptivity_groupSqrtStep_le :
    (groupSqrtStep hk enc eG n B).depthWith OracleOp.queryWeight ≤ 2 := by
  circuit_bound [groupSqrtStep, groupSqrtWithConsts, groupSqrtAllInd, groupSqrtAllCodes,
    groupSqrtDecodeBit, OracleOp.queryWeight_base, OracleOp.queryWeight_query,
    queryWeight_orAllOracle]

private theorem size_groupSqrtStep_le :
    (groupSqrtStep hk enc eG n B).size ≤ 3 + B * cG + B * k * (cG + 1) := by
  have hind_sz : (groupSqrtAllInd hk enc eG n B).size = B * cG := by
    rw [groupSqrtAllInd, Circuit.size_pi]
    simp only [Circuit.size_oneGate, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  have hcodes_sz : (groupSqrtAllCodes hk enc eG B).size ≤ B * k * (cG + 1) := by
    rw [groupSqrtAllCodes, Circuit.size_pi]
    refine (sum_le_sum (g := fun _ => cG + 1) fun _ _ => ?_).trans_eq
      (by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul])
    simp only [groupSqrtDecodeBit, Circuit.size_comp, Circuit.size_wiring, size_orAllOracle,
      zero_add]
    exact Nat.add_le_add_right ((List.length_filter_le _ _).trans_eq List.length_finRange) 1
  dsimp only [groupSqrtStep]
  rw [Circuit.size_comp, Circuit.size_comp, Circuit.size_comp, hind_sz]
  change 2 + (B * cG + ((groupSqrtAllCodes hk enc eG B).size + 1)) ≤ _
  omega

private theorem totalFanIn_groupSqrtStep_le :
    (groupSqrtStep hk enc eG n B).totalFanIn ≤
      B * cG * ((B + 1) * k) + B * k * (2 * cG) + B * k := by
  have hind_w : (groupSqrtAllInd hk enc eG n B).totalFanIn = B * cG * ((B + 1) * k) := by
    dsimp only [groupSqrtAllInd, Circuit.totalFanIn]
    rw [Circuit.cost_program_pi]
    have h1 : ∀ p : Fin (B * cG),
        (Circuit.oneGate (σ := oracleSignature) (.query ((B + 1) * k))
          (groupSqrtBlockQueryArgs hk enc eG n B (finProdFinEquiv.symm p).1
            (finProdFinEquiv.symm p).2)).program.cost oracleSignature.Arity = (B + 1) * k :=
      fun _ => Circuit.cost_program_oneGate (σ := oracleSignature) (.query ((B + 1) * k)) _ _
    rw [sum_congr rfl fun p _ => h1 p, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  have hcodes_w : (groupSqrtAllCodes hk enc eG B).totalFanIn ≤ B * k * (2 * cG) := by
    dsimp only [groupSqrtAllCodes, Circuit.totalFanIn]
    rw [Circuit.cost_program_pi]
    refine (sum_le_sum (g := fun _ => 2 * cG) fun _ _ => ?_).trans_eq
      (by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul])
    dsimp only [groupSqrtDecodeBit]
    rw [Circuit.cost_program_comp, Circuit.cost_program_comp, Circuit.cost_program_wiring,
      Circuit.cost_program_wiring, zero_add, zero_add]
    change (orAllOracle _).totalFanIn ≤ 2 * cG
    rw [totalFanIn_orAllOracle]
    exact Nat.mul_le_mul_left 2 ((List.length_filter_le _ _).trans_eq List.length_finRange)
  have htop_w : (Circuit.oneGate (σ := oracleSignature) (n := B * k) (.query (B * k))
      id).totalFanIn = B * k :=
    Circuit.cost_program_oneGate (σ := oracleSignature) (.query (B * k)) id _
  dsimp only [groupSqrtStep, Circuit.totalFanIn]
  rw [Circuit.cost_program_comp, Circuit.cost_program_comp, Circuit.cost_program_comp]
  change (groupSqrtWithConsts n).totalFanIn + ((groupSqrtAllInd hk enc eG n B).totalFanIn +
    ((groupSqrtAllCodes hk enc eG B).totalFanIn +
      (Circuit.oneGate (σ := oracleSignature) (n := B * k) (.query (B * k)) id).totalFanIn)) ≤ _
  have hw_w : (groupSqrtWithConsts n).totalFanIn = 0 := rfl
  rw [hw_w, hind_w, htop_w]
  omega

private theorem queryArityAtMost_groupSqrtStep {ℓ : ℕ} (hB1 : (B + 1) * k ≤ ℓ) :
    (groupSqrtStep hk enc eG n B).QueryArityAtMost ℓ := by
  refine (((Circuit.queryArityAtMost_oneGate _ _ _).2
    ((Nat.mul_le_mul_right k (Nat.le_succ B)).trans hB1)).comp ?_).comp ?_ |>.comp ?_
  · exact Circuit.QueryArityAtMost.pi _ fun _ =>
      ((queryArityAtMost_orAllOracle _ _).comp (Circuit.queryArityAtMost_wiring _ _)).comp
        (Circuit.queryArityAtMost_wiring _ _)
  · exact Circuit.QueryArityAtMost.pi _ fun _ => (Circuit.queryArityAtMost_oneGate _ _ _).2 hB1
  · exact Circuit.QueryArityAtMost.append (Circuit.queryArityAtMost_wiring _ _)
      (Circuit.QueryArityAtMost.append
        ((Circuit.queryArityAtMost_oneGate _ _ _).2 (Nat.zero_le _))
        ((Circuit.queryArityAtMost_oneGate _ _ _).2 (Nat.zero_le _)))

end GroupSqrtStep

/-- **Strong downward self-reducibility of finite-group word languages** (after
[AllenderKoucky2010, Proposition 7, ECCC TR08-038 Revision 2, p. 11]): for every group `G` and
injective `k`-bit block encoding `enc : G ↪ BitString k`, `groupWordLanguage enc` is strongly
downward self-reducible (using `groupWordLanguage enc` itself as oracle) with linear gate and wire
count and depth `O(1 / ε)`. -/
theorem stronglyDownwardSelfReducible_groupWordLanguage {G : Type*} [Group G] {k : ℕ}
    (enc : G ↪ BitString k) :
    StronglyDownwardSelfReducible (groupWordLanguage enc) id := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine StronglyDownwardSelfReducible.of_sqrt_step (a₀ := 0) (c₀ := 1) (d₀ := 1) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    refine ⟨Circuit.oneGate (σ := oracleSignature) (.base (.const true)) Fin.elim0,
      fun x => funext fun o => ?_, (Circuit.depth_oneGate _ _).le,
      by simp only [Circuit.depthWith_oneGate, OracleOp.queryWeight_base, zero_le],
      by simp only [Circuit.size_oneGate, one_mul, hn],
      by change 0 ≤ 1 * n; omega,
      (Circuit.queryArityAtMost_oneGate _ _ _).2 (Nat.zero_le _)⟩
    rw [Subsingleton.elim o 0, Circuit.eval_oneGate, oracleInterpretation_base, interpretation,
      single_apply]
    symm
    rw [slice_groupWordLanguage_eq_true_iff]
    simp only [Nat.div_zero, List.ofFn_zero, List.prod_nil]
  have : DecidableEq G := fun a b => decidable_of_iff (enc a = enc b) (enc.apply_eq_iff_eq ..)
  have : Fintype G := Fintype.ofInjective enc enc.injective
  let eG : Fin (Fintype.card G) ≃ G := (Fintype.equivFin G).symm
  let cG := Fintype.card G
  refine StronglyDownwardSelfReducible.of_sqrt_step
    (a₀ := 3 * k) (c₀ := (6 * cG + 4) * k) (d₀ := cG + 5) ?_
  filter_upwards [eventually_ge_atTop (4 * k)] with n hn
  let m := n / k
  have hmk_le_n : m * k ≤ n := Nat.mul_comm k m ▸ Nat.mul_div_le n k
  have hm_ge4 : 4 ≤ m := (Nat.le_div_iff_mul_le hk).2 (by linarith)
  let B := Nat.sqrt (m - 1) + 1
  have hB_ge2 : 2 ≤ B := by
    have : 1 ≤ Nat.sqrt (m - 1) := Nat.sqrt_pos.2 (by omega)
    omega
  have hm_le_sq : m ≤ B * B := by
    have hlt : m - 1 < B * B := Nat.lt_succ_sqrt (m - 1)
    omega
  have hBB_le : B * (B + 1) ≤ 4 * m := by
    let s := Nat.sqrt (m - 1)
    have hsq : s * s ≤ m - 1 := Nat.sqrt_le (m - 1)
    have hs1 : 1 ≤ s := Nat.sqrt_pos.2 (by omega)
    have hm1 : m - 1 + 1 = m := Nat.sub_add_cancel (by omega)
    change (s + 1) * (s + 2) ≤ 4 * m
    nlinarith
  have hB_le_m : B ≤ m := by nlinarith [Nat.mul_le_mul_left B hB_ge2]
  have hBkn : B * k ≤ n := (Nat.mul_le_mul_right k hB_le_m).trans hmk_le_n
  have hBn : B ≤ n := hB_le_m.trans (Nat.div_le_self n k)
  have hBBkn : B * (B + 1) * k ≤ 4 * n := by
    calc B * (B + 1) * k ≤ 4 * m * k := Nat.mul_le_mul_right k hBB_le
      _ = 4 * (m * k) := by ring
      _ ≤ 4 * n := Nat.mul_le_mul_left 4 hmk_le_n
  have hB1_le : (B + 1) * k ≤ 3 * k * Nat.sqrt n := by
    have hsqrt_ge2 : 2 ≤ Nat.sqrt n := Nat.le_sqrt.2 (by linarith)
    have hsqrt_m : Nat.sqrt (m - 1) ≤ Nat.sqrt n :=
      Nat.sqrt_le_sqrt ((Nat.sub_le m 1).trans (Nat.div_le_self n k))
    calc (B + 1) * k ≤ (3 * Nat.sqrt n) * k := Nat.mul_le_mul_right k (by dsimp only [B]; omega)
      _ = 3 * k * Nat.sqrt n := by ring
  refine ⟨groupSqrtStep hk enc eG n B, eval_groupSqrtStep hk enc eG n B hm_le_sq,
    depth_groupSqrtStep_le hk enc eG n B, adaptivity_groupSqrtStep_le hk enc eG n B, ?_, ?_,
    queryArityAtMost_groupSqrtStep hk enc eG n B hB1_le⟩
  · have h1 : B * cG ≤ cG * n := by
      rw [mul_comm]
      exact Nat.mul_le_mul_left cG hBn
    have h2 : B * k * (cG + 1) ≤ (cG + 1) * n := by
      rw [mul_comm]
      exact Nat.mul_le_mul_left (cG + 1) hBkn
    have hle := size_groupSqrtStep_le hk enc eG n B
    change (groupSqrtStep hk enc eG n B).size ≤ 3 + B * cG + B * k * (cG + 1) at hle
    have hk_n : n ≤ k * n := Nat.le_mul_of_pos_left n hk
    nlinarith
  · have h1 : B * cG * ((B + 1) * k) ≤ 4 * cG * n := by
      calc B * cG * ((B + 1) * k) = cG * (B * (B + 1) * k) := by ring
        _ ≤ cG * (4 * n) := Nat.mul_le_mul_left cG hBBkn
        _ = 4 * cG * n := by ring
    have h2 : B * k * (2 * cG) ≤ 2 * cG * n := by
      rw [mul_comm (B * k)]
      exact Nat.mul_le_mul_left (2 * cG) hBkn
    have hle := totalFanIn_groupSqrtStep_le hk enc eG n B
    change (groupSqrtStep hk enc eG n B).totalFanIn ≤
      B * cG * ((B + 1) * k) + B * k * (2 * cG) + B * k at hle
    have hk_n : n ≤ k * n := Nat.le_mul_of_pos_left n hk
    nlinarith

/-! ### Unconditional witness 1: `parity` and near-linear threshold wires -/

/-- Gate-level oracle negation: keep base gates unchanged and negate each oracle query output. -/
private def complOracleImpl : ∀ op : OracleOp, Circuit oracleSignature op.arity 1
  | .base op => Circuit.oneGate (σ := oracleSignature) (.base op) id
  | .query q =>
    (Circuit.oneGate (σ := oracleSignature) (.base .not) id).comp
      (Circuit.oneGate (σ := oracleSignature) (.query q) id)

/-- Negate every oracle gate and the single output wire of an oracle circuit. -/
private def complOracleCircuit {n : ℕ} (C : Circuit oracleSignature n 1) :
    Circuit oracleSignature n 1 :=
  (Circuit.oneGate (σ := oracleSignature) (.base .not) id).comp (C.simulate complOracleImpl)

private theorem complOracleCircuit_spec {A : Language Bool} {n ℓ : ℕ}
    (C : Circuit oracleSignature n 1)
    (hCc : C.Computes (oracleInterpretation A) (single (A.slice n)))
    (hCq : C.QueryArityAtMost ℓ) :
    (complOracleCircuit C).Computes (oracleInterpretation Aᶜ) (single (Aᶜ.slice n)) ∧
    (complOracleCircuit C).depth ≤ 2 * C.depth + 1 ∧
    (complOracleCircuit C).size ≤ 2 * C.size + 1 ∧
    (complOracleCircuit C).totalFanIn ≤ C.size + C.totalFanIn + 1 ∧
    (complOracleCircuit C).QueryArityAtMost ℓ := by
  refine ⟨fun x => funext fun o => ?_, ?_, ?_, ?_, ?_⟩
  · rw [Subsingleton.elim o 0]
    dsimp only [complOracleCircuit]
    rw [Circuit.eval_comp, Circuit.eval_oneGate]
    have he := C.eval_simulate (I := oracleInterpretation A) (J := oracleInterpretation Aᶜ)
      complOracleImpl fun op => by
        cases op with
        | base _ => exact fun y => funext fun o' => by rw [Subsingleton.elim o' 0]; rfl
        | query q =>
          exact fun y => funext fun o' => by
            rw [Subsingleton.elim o' 0]
            simp only [complOracleImpl, Circuit.eval_comp, Circuit.eval_oneGate,
              oracleInterpretation_base, oracleInterpretation_query, interpretation, id_eq,
              Language.slice_compl, Bool.not_not, single_apply]
    simp only [oracleInterpretation_base, interpretation, id_eq, congrFun he x, hCc x,
      single_apply, Language.slice_compl]
  · have hsim_d : (C.simulate complOracleImpl).depth ≤ 2 * C.depth :=
      (C.depth_simulate_le complOracleImpl).trans (C.depthWith_le_mul_depth fun i => by
        cases (C.program.lines i).op with
        | base _ =>
          simp only [complOracleImpl, Circuit.depth_oneGate]
          decide
        | query _ =>
          dsimp only [complOracleImpl]
          circuit_bound)
    circuit_bound [complOracleCircuit]
  · dsimp only [complOracleCircuit]
    rw [Circuit.size_comp, Circuit.size_oneGate, Circuit.size_simulate]
    have hle : C.program.cost (fun op => (complOracleImpl op).size) ≤ 2 * C.size :=
      C.program.cost_le_mul fun op => by
        cases op <;> simp only [complOracleImpl, circuit_simps] <;> decide
    omega
  · dsimp only [complOracleCircuit, Circuit.totalFanIn]
    rw [Circuit.cost_program_comp, Circuit.cost_program_oneGate, Circuit.cost_program_simulate]
    have hlin : C.program.cost (fun op => (complOracleImpl op).totalFanIn) ≤
        C.size + C.totalFanIn := by
      simpa only [one_mul] using
        cost_simulate_linear_le C complOracleImpl (·.totalFanIn) 1 1 fun op => by
          cases op with
          | base _ =>
            rw [complOracleImpl, Circuit.totalFanIn, Circuit.cost_program_oneGate]
            omega
          | query q =>
            dsimp only [complOracleImpl, Circuit.totalFanIn]
            rw [Circuit.cost_program_comp, Circuit.cost_program_oneGate,
              Circuit.cost_program_oneGate]
            change q + 1 ≤ 1 + 1 * q
            omega
    change C.program.cost (fun op => (complOracleImpl op).totalFanIn) + 1 ≤
      C.size + C.totalFanIn + 1
    omega
  · refine Circuit.QueryArityAtMost.comp
      ((Circuit.queryArityAtMost_oneGate _ _ _).2 (Nat.zero_le _))
      (queryArityAtMost_simulate C complOracleImpl fun i => ?_)
    have hi := Program.queryArityAtMost_iff.1 hCq i
    generalize (C.program.lines i).op = op at hi
    cases op with
    | base _ => exact (Circuit.queryArityAtMost_oneGate _ _ _).2 (Nat.zero_le _)
    | query q =>
      exact Program.QueryArityAtMost.append
        ((Circuit.queryArityAtMost_oneGate _ _ _).2 hi)
        ((Circuit.queryArityAtMost_oneGate _ _ _).2 (Nat.zero_le _))

/-- Complement preserves `StronglyDownwardSelfReducible`: negate the single output wire at the top
and negate each oracle query's output wire. -/
private theorem StronglyDownwardSelfReducible.compl {A : Language Bool} {s : ℕ → ℕ}
    (hs : ∀ᶠ n in atTop, 1 ≤ s n) (h : StronglyDownwardSelfReducible A s) :
    StronglyDownwardSelfReducible Aᶜ s := by
  obtain ⟨ε₀, a, hε₀, hred⟩ := h
  refine ⟨ε₀, 2 * a + 3, hε₀, fun ε hε hε_le => ?_⟩
  obtain ⟨c, hc⟩ := hred ε hε hε_le
  refine ⟨2 * c + 2, ?_⟩
  filter_upwards [hc, hs, eventually_ge_atTop 2] with n ⟨hmn, C, hCc, hCd, hCsz, hCw, hCq⟩ hsn hn2
  have hε_lt1 : ε < 1 := by
    by_contra hge1
    have hr : (n : ℝ) ≤ (n : ℝ) ^ ε := by
      conv_lhs => rw [← Real.rpow_one (n : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ n by omega))
        (not_lt.1 hge1)
    have : n ≤ ⌊(n : ℝ) ^ ε⌋₊ := Nat.le_floor hr
    omega
  have hceil : (2 * ⌈(a : ℝ) / ε⌉₊ + 1 : ℝ) ≤ ((2 * a + 3 : ℕ) : ℝ) / ε := by
    have hc1 : (⌈(a : ℝ) / ε⌉₊ : ℝ) ≤ (a : ℝ) / ε + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have h1e : (1 : ℝ) ≤ 1 / ε := by
      rw [le_div_iff₀ hε]
      linarith
    calc (2 * ⌈(a : ℝ) / ε⌉₊ + 1 : ℝ) ≤ 2 * ((a : ℝ) / ε + 1) + 1 := by cast_linarith
      _ = (2 * a : ℝ) / ε + 3 * 1 := by ring
      _ ≤ (2 * a : ℝ) / ε + 3 * (1 / ε) := by linarith
      _ = ((2 * a + 3 : ℕ) : ℝ) / ε := by
          push_cast
          ring
  obtain ⟨hDc, hDd, hDsz, hDw, hDq⟩ := complOracleCircuit_spec C hCc hCq
  exact ⟨hmn, complOracleCircuit C, hDc,
    (hDd.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hCd) 1)).trans
      (by exact_mod_cast hceil.trans (Nat.le_ceil _)),
    by nlinarith, by nlinarith, hDq⟩

/-- Canonical `1`-bit encoding of `Multiplicative (ZMod 2)` mapping `0 ↦ false`, `1 ↦ true`. -/
def encZModTwo : Multiplicative (ZMod 2) ↪ BitString 1 :=
  ⟨fun g _ => decide (Multiplicative.toAdd g = 1), fun g₁ g₂ h => by
    have h0 : decide (Multiplicative.toAdd g₁ = 1) = decide (Multiplicative.toAdd g₂ = 1) :=
      congrFun h 0
    apply Multiplicative.toAdd.injective
    generalize Multiplicative.toAdd g₁ = a at h0
    generalize Multiplicative.toAdd g₂ = b at h0
    revert a b
    decide⟩

/-- On `n`-bit inputs, `groupWordLanguage encZModTwo` is the negation of `parity n`. -/
theorem slice_groupWordLanguage_encZModTwo (n : ℕ) (x : BitString n) :
    (groupWordLanguage encZModTwo).slice n x = !parity n x := by
  have htoAdd_prod : ∀ L : List (Multiplicative (ZMod 2)),
      Multiplicative.toAdd L.prod = (L.map Multiplicative.toAdd).sum := fun L => by
    induction L with
    | nil => rfl
    | cons a L ih => rw [List.prod_cons, List.map_cons, List.sum_cons, toAdd_mul, ih]
  rw [Bool.eq_iff_iff, slice_groupWordLanguage_eq_true_iff, Bool.not_eq_true',
    parity_eq_decide_weight, decide_eq_false_iff_not]
  have hdec : ∀ b : Bool, Multiplicative.toAdd (decodeGroupBlock encZModTwo fun _ => b) =
      (b.toNat : ZMod 2) := fun b => by
    cases b
    · have h0 := congrArg Multiplicative.toAdd (decodeGroupBlock_enc encZModTwo (.ofAdd 0))
      have he0 : encZModTwo (.ofAdd 0) = fun _ => false :=
        funext fun _ => decide_eq_false (by decide)
      rw [he0, toAdd_ofAdd] at h0
      exact h0
    · have h1 := congrArg Multiplicative.toAdd (decodeGroupBlock_enc encZModTwo (.ofAdd 1))
      have he1 : encZModTwo (.ofAdd 1) = fun _ => true := funext fun _ => decide_eq_true rfl
      rw [he1, toAdd_ofAdd] at h1
      exact h1
  have hsum : Multiplicative.toAdd
      ((List.ofFn fun i : Fin (n / 1) => decodeGroupBlock encZModTwo fun j : Fin 1 =>
        x ⟨i.val * 1 + j.val, by omega⟩).prod) = (BitString.weight x : ZMod 2) := by
    rw [htoAdd_prod, List.map_ofFn, List.sum_ofFn, BitString.weight_eq_sum_toNat, Nat.cast_sum]
    have hd1 : n / 1 = n := Nat.div_one _
    refine Finset.sum_bij
      (fun (i : Fin (n / 1)) _ => (⟨i.val, i.isLt.trans_eq hd1⟩ : Fin n))
      (fun _ _ => mem_univ _)
      (fun i₁ _ i₂ _ h => Fin.ext (congrArg (Fin.val : Fin n → ℕ) h))
      (fun (j : Fin n) _ =>
        ⟨(⟨j.val, j.isLt.trans_eq hd1.symm⟩ : Fin (n / 1)), mem_univ _, Fin.ext rfl⟩)
      fun i _ => ?_
    dsimp only [Function.comp_apply]
    have hfn : (fun j : Fin 1 => x ⟨i.val * 1 + j.val, by omega⟩) =
        fun _ => x ⟨i.val, i.isLt.trans_eq hd1⟩ := funext fun j => by
      rw [Subsingleton.elim j 0]
      congr 1
      ext
      simp
    rw [hfn, hdec]
  rw [← Multiplicative.toAdd.apply_eq_iff_eq, toAdd_one, hsum, ZMod.natCast_eq_zero_iff,
    Nat.dvd_iff_mod_eq_zero]
  omega

/-- **Strong downward self-reducibility of `parity`** [AllenderKoucky2010]: instantiated from
`Multiplicative (ZMod 2)` with 1-bit block encoding, whose identity word language is the complement
of `Language.ofSlices parity`. -/
theorem stronglyDownwardSelfReducible_parity :
    StronglyDownwardSelfReducible (Language.ofSlices parity) id := by
  have hcompl : (groupWordLanguage encZModTwo)ᶜ = Language.ofSlices parity := by
    ext w
    let x : BitString w.length := fun i => w[i.val]'i.isLt
    have hox : List.ofFn x = w := List.ofFn_getElem
    have hlhs : (w ∈ (groupWordLanguage encZModTwo)ᶜ) ↔
        (groupWordLanguage encZModTwo).slice w.length x = false := by
      rw [← Bool.not_eq_true, Language.slice_eq_true_iff, hox]
      rfl
    have hrhs : (w ∈ Language.ofSlices parity) ↔ parity w.length x = true := by
      have h1 := Language.slice_eq_true_iff (L := Language.ofSlices parity) (x := x)
      rw [Language.slice_ofSlices, hox] at h1
      exact h1.symm
    rw [hlhs, hrhs, slice_groupWordLanguage_encZModTwo]
    cases parity w.length x <;> decide
  rw [← hcompl]
  exact (stronglyDownwardSelfReducible_groupWordLanguage encZModTwo).compl (eventually_ge_atTop 1)

/-- **Parity is in `TC0Wires`**: `Threshold.parityCircuit n` has depth `3`, `O(n)` gates, and
`O(n ^ 2)` wires. -/
theorem parity_mem_TC0Wires : Language.ofSlices parity ∈ TC0Wires :=
  ACC0_subset_TC0Wires parity_mem_ACC0

/-- **Unconditional wire compression for parity in `TC⁰`** (instantiating
[AllenderKoucky2010, Theorem 16, p. 18]): for every `ε > 0`, there exist constants `d` and `c` such
that for every `n ≥ 1`, `parity n` is computed by a depth-`d` threshold circuit with at most
`c * n ^ (1 + ε)` gates and at most `c * n ^ (1 + ε)` wires, compressing the `Θ(n ^ 2)` wire count
of `Threshold.parityCircuit` to `O(n ^ (1 + ε))`. -/
theorem Threshold.exists_parity_totalFanIn_rpow_le {ε : ℝ} (hε : 0 < ε) :
    ∃ d c : ℕ, ∀ n : ℕ, 1 ≤ n → ∃ D : Circuit Threshold.signature n 1,
      D.Computes Threshold.interpretation (single (parity n)) ∧ D.depth ≤ d ∧
      (D.size : ℝ) ≤ c * (n : ℝ) ^ (1 + ε) ∧
      (D.totalFanIn : ℝ) ≤ c * (n : ℝ) ^ (1 + ε) := by
  have hmem : Language.ofSlices parity ∈ ConstDepthWires Threshold.interpretation :=
    TC0Wires_eq_constDepthWires_threshold ▸ parity_mem_TC0Wires
  obtain ⟨d₀, c₀, hev⟩ := stronglyDownwardSelfReducible_parity.exists_constDepthWires_le
    deMorganToThreshold hmem hε
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  let B : ℕ := (Finset.range N).sup fun k =>
    max (Threshold.parityCircuit k).size (Threshold.parityCircuit k).totalFanIn
  refine ⟨max d₀ 3, max c₀ B, fun n hn1 => ?_⟩
  by_cases hn : N ≤ n
  · obtain ⟨D, hDc, hDd, hDsz, hDw⟩ := hN n hn
    rw [Language.slice_ofSlices] at hDc
    dsimp only [id] at hDsz hDw
    have hrpow : (c₀ : ℝ) * (n : ℝ) * (n : ℝ) ^ ε ≤ (max c₀ B : ℕ) * (n : ℝ) ^ (1 + ε) := by
      rw [Real.rpow_add (Nat.cast_pos.2 hn1), Real.rpow_one, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (le_max_left c₀ B)) (Nat.cast_nonneg n))
        (by positivity)
    exact ⟨D, hDc, hDd.trans (le_max_left d₀ 3), hDsz.trans hrpow, hDw.trans hrpow⟩
  · have hmemN : n ∈ Finset.range N := mem_range.2 (not_le.1 hn)
    have hB : max (Threshold.parityCircuit n).size (Threshold.parityCircuit n).totalFanIn ≤
        max c₀ B :=
      (le_sup (f := fun k =>
        max (Threshold.parityCircuit k).size (Threshold.parityCircuit k).totalFanIn) hmemN).trans
        (le_max_right c₀ B)
    have h1r : (1 : ℝ) ≤ (n : ℝ) ^ (1 + ε) :=
      Real.one_le_rpow (by exact_mod_cast hn1) (by linarith)
    have hbound : ∀ m : ℕ, m ≤ max c₀ B → (m : ℝ) ≤ (max c₀ B : ℕ) * (n : ℝ) ^ (1 + ε) :=
      fun m hm =>
        calc (m : ℝ)
            ≤ ((max c₀ B : ℕ) : ℝ) * 1 := by
              rw [mul_one]
              exact_mod_cast hm
          _ ≤ ((max c₀ B : ℕ) : ℝ) * (n : ℝ) ^ (1 + ε) :=
              mul_le_mul_of_nonneg_left h1r (Nat.cast_nonneg _)
    exact ⟨Threshold.parityCircuit n, Threshold.computes_parityCircuit,
      Threshold.depth_parityCircuit_le.trans (le_max_right d₀ 3),
      hbound _ ((le_max_left _ _).trans hB), hbound _ ((le_max_right _ _).trans hB)⟩

/-! ### Unconditional witness 2: `s5WordLanguage` and class-separation bridges -/

/-- Explicit fixed-width binary encoding of permutations `σ : Equiv.Perm (Fin 5)` into `15` bits:
five 3-bit blocks giving the binary digits `(σ i).val.testBit j` for `i : Fin 5`, `j : Fin 3`. -/
@[expose] def encPermFive : Equiv.Perm (Fin 5) ↪ BitString 15 where
  toFun σ idx := (σ ⟨idx.val / 3, by omega⟩).val.testBit (idx.val % 3)
  inj' σ₁ σ₂ h := by
    ext i
    have hbit : ∀ j : Fin 3, (σ₁ i).val.testBit j.val = (σ₂ i).val.testBit j.val := fun j => by
      have hp := congrFun h ⟨i.val * 3 + j.val, by omega⟩
      simpa only [block_div (by decide : 0 < 3), block_mod] using hp
    have hb0 := hbit ⟨0, by decide⟩
    have hb1 := hbit ⟨1, by decide⟩
    have hb2 := hbit ⟨2, by decide⟩
    revert hb0 hb1 hb2
    have h1 := (σ₁ i).isLt
    have h2 := (σ₂ i).isLt
    generalize (σ₁ i).val = a at h1
    generalize (σ₂ i).val = b at h2
    interval_cases a <;> interval_cases b <;> decide

/-- **The `S₅` identity word language** (after
[AllenderKoucky2010, Section 2.2, ECCC TR08-038 Revision 2, p. 7; Proposition 7, p. 11]): `15`-bit
block-encoded sequences of permutations in `Equiv.Perm (Fin 5)` whose product is the identity
permutation. -/
@[expose] noncomputable def s5WordLanguage : Language Bool :=
  groupWordLanguage encPermFive

/-- **`s5WordLanguage ∈ NC¹`**
[Barrington1989; AllenderKoucky2010, Section 2.2, ECCC TR08-038 Revision 2, p. 7]. -/
theorem s5WordLanguage_mem_NC_one : s5WordLanguage ∈ NC 1 :=
  groupWordLanguage_mem_NC_one encPermFive

/-- **`s5WordLanguage` is strongly downward self-reducible** with linear gate and wire count and
depth `O(1 / ε)` (after [AllenderKoucky2010, Proposition 7, ECCC TR08-038 Revision 2, p. 11]). -/
theorem stronglyDownwardSelfReducible_s5WordLanguage :
    StronglyDownwardSelfReducible s5WordLanguage id :=
  stronglyDownwardSelfReducible_groupWordLanguage encPermFive

/-- A single-variable Boolean function `h : Bool → Bool` applied to input wire `v : Fin n`,
realized over any basis extending `Unbounded.signature` in depth `≤ 1` and size `≤ 1`. -/
private def projBitCircuit {τ : Signature} (φ : Unbounded.signature.Hom τ) {n : ℕ}
    (v : Fin n) (t e : Bool) : Circuit τ n 1 :=
  match t, e with
  | false, false => Unbounded.constCircuit φ false
  | true, true => Unbounded.constCircuit φ true
  | true, false => Circuit.wiring τ fun _ => v
  | false, true => Unbounded.notCircuit φ (Circuit.wiring τ fun _ => v)

private theorem eval_projBitCircuit {τ : Signature} {I : Interpretation τ Bool}
    (φ : Unbounded.signature.Hom τ) [φ.Preserves Unbounded.interpretation I] {n : ℕ}
    (v : Fin n) (t e : Bool) (x : BitString n) :
    (projBitCircuit φ v t e).eval I x 0 = if x v then t else e := by
  cases t <;> cases e <;> dsimp only [projBitCircuit]
  · simp only [Unbounded.eval_constCircuit, ite_self]
  · rw [Unbounded.eval_notCircuit, Circuit.eval_wiring]
    simp only [Function.comp_apply]
    cases x v <;> rfl
  · rw [Circuit.eval_wiring]
    simp only [Function.comp_apply]
    cases x v <;> rfl
  · simp only [Unbounded.eval_constCircuit, ite_self]

/-- Depth-`1`, linear-size projection reducing a width-`5` permutation program `P` that `σ`-computes
`f` (with `σ ≠ 1`) to a `(P.toList.length + 1) * 15`-bit slice of `s5WordLanguage`. -/
private theorem exists_barrington_projection {τ : Signature} {I : Interpretation τ Bool}
    (φ : Unbounded.signature.Hom τ) [φ.Preserves Unbounded.interpretation I] {n : ℕ}
    {σ : Equiv.Perm (Fin 5)} (hσ : σ ≠ 1) {f : BooleanFunction n}
    (P : MonoidProgram (Fin n) Bool (Equiv.Perm (Fin 5))) (hP : P.Computes σ f) :
    ∃ red : Circuit τ n ((P.toList.length + 1) * 15),
      (∀ x, s5WordLanguage.slice ((P.toList.length + 1) * 15) (red.eval I x) = f x) ∧
      red.depth ≤ 1 ∧ red.size ≤ (P.toList.length + 1) * 15 := by
  let ℓ := P.toList.length
  let M := (ℓ + 1) * 15
  let redBit (idx : Fin M) : Circuit τ n 1 :=
    let blk := idx.val / 15
    let bit : Fin 15 := ⟨idx.val % 15, Nat.mod_lt idx.val (by decide)⟩
    if h0 : blk = 0 then
      Unbounded.constCircuit φ (encPermFive σ⁻¹ bit)
    else
      let inst := P.toList[blk - 1]'(by
        have : blk < ℓ + 1 := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact idx.isLt)
        omega)
      projBitCircuit φ inst.var (encPermFive (inst.select true) bit)
        (encPermFive (inst.select false) bit)
  let red : Circuit τ n M := Circuit.pi redBit
  refine ⟨red, fun x => ?_, ?_, ?_⟩
  · rw [Bool.eq_iff_iff, s5WordLanguage, slice_groupWordLanguage_eq_true_iff]
    have hdiv : M / 15 = ℓ + 1 := Nat.mul_div_cancel _ (by decide)
    have hlist : (List.ofFn fun i : Fin (M / 15) => decodeGroupBlock encPermFive fun t : Fin 15 =>
        red.eval I x ⟨i.val * 15 + t.val, by
          have h1 : (i.val + 1) * 15 ≤ (M / 15) * 15 := Nat.mul_le_mul_right 15 i.isLt
          have h2 : (M / 15) * 15 ≤ M := Nat.mul_comm 15 _ ▸ Nat.mul_div_le _ _
          nlinarith [t.isLt]⟩) =
        σ⁻¹ :: P.toList.map (·.eval x) :=
      List.ext_getElem
        (by simp only [List.length_ofFn, List.length_cons, List.length_map, hdiv]; rfl)
        fun i h₁ h₂ => by
          rw [List.getElem_ofFn]
          rcases i with _ | j
          · rw [List.getElem_cons_zero]
            have henc : (fun t : Fin 15 => red.eval I x
                ⟨0 * 15 + t.val, by dsimp only [M]; linarith [t.isLt]⟩) =
                encPermFive σ⁻¹ := funext fun t => by
              simp only [red, Circuit.eval_pi, redBit, block_div (by decide : 0 < 15), block_mod,
                ↓reduceDIte, Unbounded.eval_constCircuit]
            rw [henc, decodeGroupBlock_enc]
          · rw [List.getElem_cons_succ, List.getElem_map]
            have hj_lt : j < ℓ := by
              simp only [List.length_cons, List.length_map] at h₂
              omega
            have henc : (fun t : Fin 15 => red.eval I x
                ⟨(j + 1) * 15 + t.val, by
                  have : (j + 2) * 15 ≤ (ℓ + 1) * 15 := Nat.mul_le_mul_right 15 (by omega)
                  dsimp only [M]
                  linarith [t.isLt]⟩) =
                encPermFive (P.toList[j].eval x) := funext fun t => by
              simp only [red, Circuit.eval_pi, redBit, block_div (by decide : 0 < 15), block_mod,
                Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel, eval_projBitCircuit,
                Instruction.eval]
              cases x P.toList[j].var <;> rfl
            rw [henc, decodeGroupBlock_enc]
    rw [hlist, List.prod_cons, ← MonoidProgram.eval_eq_prod, hP x]
    have hσ_inv : σ⁻¹ ≠ 1 := inv_ne_one.2 hσ
    cases f x
    · simp only [Bool.false_eq_true, ↓reduceIte, mul_one, hσ_inv]
    · simp only [↓reduceIte, inv_mul_cancel]
  · have hcc : ∀ b : Bool, (Unbounded.constCircuit (n := n) φ b).depth ≤ 1 :=
      Unbounded.depth_constCircuit_le (φ := φ)
    have hnc : ∀ C : Circuit τ n 1, (Unbounded.notCircuit φ C).depth ≤ C.depth + 1 :=
      Unbounded.depth_notCircuit_le (φ := φ)
    have hproj : ∀ v a b, (projBitCircuit (n := n) φ v a b).depth ≤ 1 := fun v a b => by
      cases a <;> cases b <;> circuit_bound [projBitCircuit]
    circuit_bound [red, redBit]
  · rw [Circuit.size_pi]
    refine (sum_le_sum (g := fun _ => 1) fun idx _ => ?_).trans_eq
      (by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one])
    dsimp only [redBit]
    split_ifs
    · exact (Unbounded.size_constCircuit _).le
    · dsimp only [projBitCircuit]
      split <;> simp only [Unbounded.size_constCircuit, Circuit.size_wiring,
        Unbounded.size_notCircuit, le_rfl, zero_le_one]

/-- **Barrington `NC⁰`-projection hardness of `s5WordLanguage` (gate form)**: if `s5WordLanguage`
belongs to `ConstDepth I` for any basis extending `Unbounded.interpretation`, then
`NC 1 ⊆ ConstDepth I`. -/
theorem NC_one_subset_constDepth_of_s5WordLanguage_mem {τ : Signature}
    {I : Interpretation τ Bool} (φ : Unbounded.signature.Hom τ)
    [φ.Preserves Unbounded.interpretation I] (hS5 : s5WordLanguage ∈ ConstDepth I) :
    NC 1 ⊆ ConstDepth I := by
  obtain ⟨dS, pS, hpS, hCS⟩ := ConstDepth.mem_iff.1 hS5
  choose CS hCS_c hCS_d hCS_sz using hCS
  let σ : Equiv.Perm (Fin 5) := ([0, 1, 2, 3, 4] : List (Fin 5)).formPerm
  have hσ : Equiv.Perm.IsFiveCycle σ := Equiv.Perm.isFiveCycle_formPerm (by decide) rfl
  obtain ⟨aP, kP, hkP⟩ := polynomiallyBounded_iff_le.1 hpS
  intro L hL
  obtain ⟨sB, hsB, hB⟩ := exists_monoidProgram_computes_of_mem_NC_one hL
  refine ConstDepth.mem_iff.2 ⟨dS + 1,
    fun n => 15 * (sB n + 1) + aP * (15 * (sB n + 1) + 1) ^ kP + 1, by fun_prop, fun n => ?_⟩
  rcases n with _ | n
  · refine ⟨Unbounded.constCircuit φ (L.slice 0 Fin.elim0), fun x => funext fun o => ?_,
      (Unbounded.depth_constCircuit_le _).trans (by omega),
      (Unbounded.size_constCircuit _).le.trans (by beta_reduce; omega)⟩
    rw [Subsingleton.elim o 0, Unbounded.eval_constCircuit, single_apply,
      Subsingleton.elim x Fin.elim0]
  · have : NeZero (n + 1) := ⟨Nat.succ_ne_zero n⟩
    obtain ⟨P, hPlen, hPcomp⟩ := hB (n + 1) σ hσ
    obtain ⟨red, hred_eval, hred_d, hred_sz⟩ :=
      exists_barrington_projection (I := I) φ hσ.ne_one P hPcomp
    let M := (P.toList.length + 1) * 15
    have hM_le : M ≤ 15 * (sB (n + 1) + 1) := by
      dsimp only [M]
      linarith
    have hpM : pS M ≤ aP * (15 * (sB (n + 1) + 1) + 1) ^ kP :=
      (hkP M).trans (Nat.mul_le_mul_left aP (Nat.pow_le_pow_left (by omega) kP))
    refine ⟨(CS M).comp red, fun x => funext fun o => ?_,
      (Circuit.depth_comp_le _ _).trans (by linarith [hCS_d M]), ?_⟩
    · rw [Subsingleton.elim o 0, Circuit.eval_comp, congrFun (hCS_c M _) 0, single_apply,
        single_apply, hred_eval]
    · rw [Circuit.size_comp]
      have := (hCS_sz M).trans hpM
      beta_reduce
      linarith

/-- **Unconditional non-membership `s5WordLanguage ∉ AC⁰`**: `parity ∈ NC 1 \ AC0` reduces to
`s5WordLanguage` via Barrington's theorem. -/
theorem s5WordLanguage_notMem_AC0 : s5WordLanguage ∉ AC0 :=
  fun h => parity_notMem_AC0
    (NC_one_subset_constDepth_of_s5WordLanguage_mem (Signature.Hom.id _) h
      (ACC0_subset_NC_one parity_mem_ACC0))

/-- **Allender–Koucký separation bridge for gate-bounded `TC⁰` vs. `NC¹`**
[AllenderKoucky2010, Section 4, Corollary 17(1), p. 18]: if there is a single constant `ε > 0`
(independent of `d`) such that for every depth `d` and constant `c`, infinitely many input lengths
`n` require more than `c * n ^ (1 + ε)` gates in depth-`d` threshold circuits computing
`s5WordLanguage`, then `TC0 ⊂ NC 1`.

Note that `TC0` in `CslibFrontier/Computability/Circuit/Boolean/TC0.lean` bounds only gate count
(`ConstDepth`) and permits unbounded gate fan-in and wire multiplicity (`LT⁰`), whereas `TC0Wires`
enforces polynomial wire count (`Circuit.totalFanIn`, matching Allender–Koucký's wire-count measure
for `TC⁰`); both inclusions in `NC 1` are established via `TC0_subset_NC_one`. See
`TC0Wires_ssubset_NC_one_of_s5WordLanguage_totalFanIn_lower_bound` for the wire-bounded variant
`TC0Wires ⊂ NC 1`. -/
theorem TC0_ssubset_NC_one_of_s5WordLanguage_size_lower_bound {ε : ℝ} (hε : 0 < ε)
    (hlb : ∀ d c : ℕ, ∃ᶠ n in atTop, ∀ D : Circuit Threshold.signature n 1,
      D.Computes Threshold.interpretation (single (s5WordLanguage.slice n)) → D.depth ≤ d →
        (c : ℝ) * (n : ℝ) ^ (1 + ε) < D.size) :
    TC0 ⊂ NC 1 :=
  (Set.ssubset_iff_of_subset TC0_subset_NC_one).2 ⟨s5WordLanguage, s5WordLanguage_mem_NC_one,
    notMem_TC0_of_size_lower_bound stronglyDownwardSelfReducible_s5WordLanguage hε hlb⟩

/-- **Allender–Koucký separation bridge for wire-bounded `TC⁰` vs. `NC¹`**
[AllenderKoucky2010, Section 4, Corollary 17(1), p. 18]: if there is a single constant `ε > 0`
(independent of `d`) such that for every depth `d` and constant `c`, infinitely many input lengths
`n` require more than `c * n ^ (1 + ε)` wires in depth-`d` threshold circuits computing
`s5WordLanguage`, then `TC0Wires ⊂ NC 1`. -/
theorem TC0Wires_ssubset_NC_one_of_s5WordLanguage_totalFanIn_lower_bound {ε : ℝ} (hε : 0 < ε)
    (hlb : ∀ d c : ℕ, ∃ᶠ n in atTop, ∀ D : Circuit Threshold.signature n 1,
      D.Computes Threshold.interpretation (single (s5WordLanguage.slice n)) → D.depth ≤ d →
        (c : ℝ) * (n : ℝ) ^ (1 + ε) < D.totalFanIn) :
    TC0Wires ⊂ NC 1 :=
  (Set.ssubset_iff_of_subset TC0Wires_subset_NC_one).2 ⟨s5WordLanguage, s5WordLanguage_mem_NC_one,
    notMem_TC0Wires_of_totalFanIn_lower_bound stronglyDownwardSelfReducible_s5WordLanguage hε hlb⟩

/-- **Allender–Koucký separation bridge for `ACC⁰` vs. `NC¹`**
[AllenderKoucky2010, Section 4, Corollary 17(1), p. 18]: if for every modulus `q ≥ 2` there is a
constant `ε > 0` (independent of `d` and `c`) such that for every depth `d` and constant `c`,
infinitely many input lengths `n` require more than `c * n ^ (1 + ε)` wires in depth-`d` `AC⁰[q]`
circuits computing `s5WordLanguage`, then `ACC0 ⊂ NC 1`. -/
theorem ACC0_ssubset_NC_one_of_s5WordLanguage_totalFanIn_lower_bound
    (hlb : ∀ q ≥ 2, ∃ ε : ℝ, 0 < ε ∧ ∀ d c : ℕ, ∃ᶠ n in atTop,
      ∀ D : Circuit Unbounded.extSignature n 1,
        D.Computes (Unbounded.extInterpretation (modGate q)) (single (s5WordLanguage.slice n)) →
          D.depth ≤ d → (c : ℝ) * (n : ℝ) ^ (1 + ε) < D.totalFanIn) :
    ACC0 ⊂ NC 1 :=
  (Set.ssubset_iff_of_subset ACC0_subset_NC_one).2 ⟨s5WordLanguage, s5WordLanguage_mem_NC_one,
    notMem_ACC0_of_totalFanIn_lower_bound stronglyDownwardSelfReducible_s5WordLanguage hlb⟩

end Cslib.Circuits.Boolean
