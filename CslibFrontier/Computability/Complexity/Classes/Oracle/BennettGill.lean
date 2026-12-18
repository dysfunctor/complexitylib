/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.Oracle
public import CslibFrontier.Computability.Complexity.Classes.Oracle.CoNP
public import Cslib.Probability.PMF
public import Mathlib.Probability.ProductMeasure
import CslibFrontier.Computability.Complexity.Classes.Oracle.ClockedMachine
import CslibFrontier.Computability.Complexity.Classes.Oracle.Closure
import CslibFrontier.Computability.Complexity.Classes.Oracle.Deterministic
import CslibFrontier.Computability.Complexity.Classes.Oracle.QueryBit
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Foundations.Data.BitString.List
import CslibFrontier.Foundations.Data.BitString.ShortWords
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.NatLog
import CslibFrontier.Tactic.PolyTime
import Mathlib.Algebra.MonoidAlgebra.Cardinal
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Random oracle separations `P^R ⊂ NP^R` and `NP^R ≠ co-NP^R`

This module formalizes [Bennett and Gill][BennettGill1981], Theorem 1: relative to a uniformly
random oracle `R ⊆ {0, 1}*` (sampled by flipping an independent fair coin for each binary word),
`P^R ⊂ NP^R` (`Cslib.Complexity.ae_PWithOracle_ssubset_NPWithOracle`) and `NP^R ≠ co-NP^R`
(`Cslib.Complexity.ae_NPWithOracle_ne_coNPWithOracle`) hold with probability `1`. One language
witnesses both: it lies in `NP^R`, and almost surely it lies neither in `P^R` nor in `co-NP^R`.

The witness and the measure argument differ from the paper's. There the witness is the range of a
length-preserving function of the oracle, and a zero-one lemma turns errors of constant probability
into probability `1`. Here the witness takes seeds of length `n` to words of length `3 * n`, and the
probability that a candidate is right at length `3 * n` itself tends to `0`. The change of oracle is
the paper's: one block is overwritten, so that a word becomes a value while a run that does not look
at that block is unchanged.

We work over the canonical infinite product space `OracleSpace := List Bool → Bool` equipped with
the Kolmogorov product measure `randomOracleMeasure := Measure.infinitePi (fun _ =>
(PMF.uniformOfFintype Bool).toMeasure)` and the oracle map `oracleOf ω := {w | ω w = true}`.

1. **Length-tripling range language (`Cslib.Complexity.bennettGillLanguage`):**
   a word `z` belongs to `bennettGillLanguage A` when `|z| = 3 * n` for some `n` and there exists a
   seed `y` of length `n` whose `3 * n` bit-queries `bennettGillQuery y i` (`i < 3 * n`)
   in `A` spell out `z`. By `delimit_append_inj` and `encNat.injective`, distinct pairs `(y, i)`
   submit pairwise distinct oracle queries (`Cslib.Complexity.bennettGillQuery_injective`), and
   checking `y := w.take (|z| / 3)` via `QueryBit.readBitsProgram` places
   `bennettGillLanguage A` in `NPWithOracle A encBits` for every oracle `A`
   (`Cslib.Complexity.bennettGillLanguage_mem_NPWithOracle`).
2. **Block resampling bound:** for a fixed candidate machine and `n`, both the `bennettGillQuery`
   words (`|q| ≤ 5 * n + 2`) and all queries of the candidate lie inside a finite set
   `I = BitString.shortWords M`, and `Measure.infinitePi_map_restrict` turns events about those
   words into uniform counting on `I → Bool`. The candidate verifies the complement of the language
   (a `co-NP^R` candidate). Let `G` be the partial oracles on which it is right on every
   `z ∈ {0, 1}^{3n}`, and `T` its number of requests. For `f ∈ G`, overwriting the block of a seed
   `y` with `z` can only stay in `G` if `z` is already a value of `f` or one fixed run of the
   candidate on `z` requests a word of that block: if `z` is not a value, take a run with an
   accepted certificate, which would stay accepted although `z` has become a value. So at most
   `2 ^ (2 * n) + 2 ^ (3 * n) * T` pairs `(y, z)` stay in `G`, and Cauchy–Schwarz bounds the
   fraction of `G` by `1 / 2 ^ (2 * n) + T / 2 ^ n`, which tends to `0` along `n = 2 * k`.
3. **Almost-sure separation:** each candidate's global correctness event is null, and there are
   countably many candidates (finite-control machines, clocks and certificate polynomials). So the
   language is almost surely outside `co-NP^R`, hence outside `P^R`, which lies inside `co-NP^R`.

## Main definitions

* `Cslib.Complexity.OracleSpace`: the infinite product space `List Bool → Bool` of Boolean truth
  tables on binary words.
* `Cslib.Complexity.randomOracleMeasure`: the fair-coin product probability measure on
  `OracleSpace`.
* `Cslib.Complexity.oracleOf`: the oracle language `{w | ω w = true}` induced by `ω : OracleSpace`.
* `Cslib.Complexity.bennettGillQuery`, `Cslib.Complexity.bennettGillLanguage`: a length-tripling
  variant of Bennett and Gill's range language relative to an oracle.

## Main results

* `Cslib.Complexity.bennettGillQuery_injective`: distinct `(y, i)` pairs produce distinct oracle
  queries.
* `Cslib.Complexity.bennettGillLanguage_mem_NPWithOracle`: `bennettGillLanguage A ∈ NP^A` for every
  oracle `A`.
* `Cslib.Complexity.ae_bennettGillLanguage_notMem_PWithOracle`: almost surely,
  `bennettGillLanguage (oracleOf ω) ∉ P^(oracleOf ω)`.
* `Cslib.Complexity.ae_bennettGillLanguage_notMem_coNPWithOracle`: almost surely,
  `bennettGillLanguage (oracleOf ω) ∉ co-NP^(oracleOf ω)`.
* `Cslib.Complexity.ae_PWithOracle_ssubset_NPWithOracle`: almost surely under
  `randomOracleMeasure`, `P^(oracleOf ω) ⊂ NP^(oracleOf ω)`.
* `Cslib.Complexity.ae_NPWithOracle_ne_coNPWithOracle`: almost surely under `randomOracleMeasure`,
  `NP^(oracleOf ω) ≠ co-NP^(oracleOf ω)`.

## References

* [C. H. Bennett, J. Gill, *Relative to a Random Oracle A, P^A ≠ NP^A ≠ co-NP^A with Probability
  1*][BennettGill1981]
-/

public section

namespace Cslib.Complexity

open scoped ENNReal MeasureTheory
open Finset _root_.Turing _root_.Turing.MultiTapeTM Probability

/-! ### The random oracle probability space -/

/-- Truth-table sample space of all oracle languages on binary words. -/
abbrev OracleSpace : Type := List Bool → Bool

/-- Fair-coin infinite product probability measure on `OracleSpace`. -/
@[expose]
noncomputable def randomOracleMeasure : MeasureTheory.Measure OracleSpace :=
  MeasureTheory.Measure.infinitePi (fun _ : List Bool => (PMF.uniformOfFintype Bool).toMeasure)

instance instIsProbabilityMeasureRandomOracleMeasure :
    MeasureTheory.IsProbabilityMeasure randomOracleMeasure := by
  unfold randomOracleMeasure
  infer_instance

/-- The oracle language `{w | ω w = true}` associated to a sample `ω : OracleSpace`. -/
@[expose]
def oracleOf (ω : OracleSpace) : Set (List Bool) :=
  {w | ω w = true}

@[simp]
theorem mem_oracleOf {ω : OracleSpace} {w : List Bool} :
    w ∈ oracleOf ω ↔ ω w = true :=
  Iff.rfl

instance instDecidableMemOracleOf (ω : OracleSpace) (w : List Bool) :
    Decidable (w ∈ oracleOf ω) :=
  inferInstanceAs (Decidable (ω w = true))

theorem decide_mem_oracleOf (ω : OracleSpace) (w : List Bool) :
    decide (w ∈ oracleOf ω) = ω w := by
  simp only [mem_oracleOf, Bool.decide_coe]

/-! ### The length-tripling range language -/

/-- Query word asking for bit `i` of the image of seed `y` in `bennettGillLanguage`. -/
@[expose]
def bennettGillQuery (y : List Bool) (i : ℕ) : List Bool :=
  true :: delimit y ++ encNat i

/-- Distinct `(y, i)` pairs map to distinct oracle query words. -/
theorem bennettGillQuery_injective :
    Function.Injective (fun p : List Bool × ℕ => bennettGillQuery p.1 p.2) := by
  rintro ⟨y₁, i₁⟩ ⟨y₂, i₂⟩ h
  simp only [bennettGillQuery, List.cons_append, List.cons.injEq, true_and] at h
  obtain ⟨hy, hi⟩ := delimit_append_inj h
  exact Prod.ext hy (encNat.injective hi)

private theorem length_bennettGillQuery_le {y : List Bool} {n i : ℕ} (hy : y.length = n)
    (hi : i < 3 * n) : (bennettGillQuery y i).length ≤ 5 * n + 2 := by
  have hisz : (encNat i).length ≤ i := Nat.size_eq_bits_len i ▸ Nat.size_le_self i
  enc_len [bennettGillQuery, hy]

open Classical in
/-- **Length-tripling range language**, a variant of the range language of
[Bennett and Gill][BennettGill1981]: `z ∈ bennettGillLanguage A` when `|z| = 3 * n` for some `n` and
some seed `y` of length `n` satisfies `z[i] = decide (bennettGillQuery y i ∈ A)` for all
`i < |z|`. -/
@[expose]
noncomputable def bennettGillLanguage (A : Set (List Bool)) : Set (List Bool) :=
  {z | ∃ n, z.length = 3 * n ∧ ∃ y : List Bool, y.length = n ∧
    ∀ (i : ℕ) (hi : i < z.length), z[i] = decide (bennettGillQuery y i ∈ A)}

private def bennettGillVerifierReq (zw : List Bool × List Bool) (i : ℕ) : List Bool :=
  bennettGillQuery (zw.2.take (zw.1.length / 3)) i

private def bennettGillVerifierProg (zw : List Bool × List Bool) : WordQueryComp Unit Bool :=
  (fun bits => decide (zw.1.length = 3 * (zw.1.length / 3)) && decide (zw.1 = bits)) <$>
    readBitsProgram bennettGillVerifierReq (fun zw => zw.1.length) zw

private theorem isOraclePPTOn_bennettGillVerifierProg :
    IsOraclePPTOn (encProd encBits encBits) encBool
      (fun zw => OracleComp.interpret ProbOracleComp.query (bennettGillVerifierProg zw)) := by
  let inEnc := encProd encBits encBits
  have hcount : ComputableInPolyTime (fun zw : List Bool × List Bool => zw.1.length)
      inEnc encUnary :=
    (ComputableInPolyTime.encoding_length encBits).comp (.fst encBits encBits)
  have hseed : ComputableInPolyTime
      (fun zw : List Bool × List Bool => zw.2.take (zw.1.length / 3)) inEnc encBits :=
    ComputableInPolyTime.bitsTakeWithInput (by polytime) (by polytime)
  have hreq : ComputableInPolyTime
      (fun p : (List Bool × List Bool) × ℕ => bennettGillVerifierReq p.1 p.2)
      (encProd inEnc encUnary) encBits := by
    have hfr : ComputableInPolyTime
        (fun p : (List Bool × List Bool) × ℕ => delimit (p.1.2.take (p.1.1.length / 3)))
        (encProd inEnc encUnary) encBits := by
      polytime
    have hi : ComputableInPolyTime
        (fun p : (List Bool × List Bool) × ℕ => encNat p.2)
        (encProd inEnc encUnary) encBits :=
      (ComputableInPolyTime.of_eq (encIn := encNat) (encOut := encBits) (f := encNat)
        fun _ => rfl).comp (by polytime)
    exact ComputableInPolyTime.bitsAppend
      (ComputableInPolyTime.bitsAppend (.const [true]) hfr) hi
  simp only [bennettGillVerifierProg, OracleComp.interpret_map]
  exact (isOraclePPTOn_readBitsProgram hreq hcount).map_with (by polytime)

open Classical in
/-- **`bennettGillLanguage A ∈ NP^A` for every oracle `A`**: a certificate of length `|z|` supplies
a seed `y` in its first `|z| / 3` bits, verified by `|z|` bit-queries via `readBitsProgram`. -/
theorem bennettGillLanguage_mem_NPWithOracle (A : Set (List Bool)) :
    bennettGillLanguage A ∈ NPWithOracle A encBits := by
  let inEnc := encProd encBits encBits
  let seedOf (zw : List Bool × List Bool) : List Bool := zw.2.take (zw.1.length / 3)
  let V (zw : List Bool × List Bool) : Bool :=
    OracleComp.interpret (m := Id) (languageOracle A) (bennettGillVerifierProg zw)
  have hV_comp : ComputableInPolyTimeWithOracle A V inEnc encBool :=
    ⟨bennettGillVerifierProg, isOraclePPTOn_bennettGillVerifierProg.isOraclePolyTimeOn,
      fun _ => rfl⟩
  have hV_eq (zw : List Bool × List Bool) :
      V zw = (decide (zw.1.length = 3 * (zw.1.length / 3)) &&
        decide (zw.1 = List.ofFn fun i : Fin zw.1.length =>
          decide (bennettGillQuery (seedOf zw) i.val ∈ A))) := by
    simp only [V, bennettGillVerifierProg, OracleComp.interpret_map, interpret_readBitsProgram,
      bennettGillVerifierReq, seedOf]
    rfl
  refine mem_NPWithOracle.2 ⟨Polynomial.X, V, hV_comp,
    mem_iff_exists_certificate_of_padding (fun z w hwl hVz => ?_)
    fun z hz => ?_⟩
  · -- Soundness
    simp only [Polynomial.eval_X, encBits_apply] at hwl
    rw [hV_eq, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hVz
    obtain ⟨hdiv, hz_eq⟩ := hVz
    let n := z.length / 3
    have hy_len : (seedOf (z, w)).length = n := by
      simp only [seedOf, List.length_take]
      omega
    refine ⟨n, hdiv, seedOf (z, w), hy_len, fun i hi => ?_⟩
    have hget := congrArg (fun l : List Bool => l[i]?) hz_eq
    have hi' : i < (List.ofFn fun i : Fin z.length =>
        decide (bennettGillQuery (seedOf (z, w)) i.val ∈ A)).length := by
      simpa only [List.length_ofFn] using hi
    rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi', List.getElem_ofFn,
      Option.some.injEq] at hget
    exact hget
  · -- Completeness
    obtain ⟨n, hzn, y, hyn, hbits⟩ := hz
    simp only [Polynomial.eval_X, encBits_apply]
    refine ⟨y, by omega, fun k => ?_⟩
    have hn_div : z.length / 3 = n := by omega
    have hseed_eq : seedOf (z, y ++ List.replicate k false) = y := by
      simp only [seedOf, hn_div]
      exact List.take_left' hyn
    rw [hV_eq, hseed_eq, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
    dsimp only
    refine ⟨by omega, List.ext_getElem (by simp only [List.length_ofFn]) fun i hi1 _ => ?_⟩
    simp only [List.getElem_ofFn]
    exact hbits i hi1

/-! ### Finite-cylinder uniform counting and Cauchy–Schwarz block resampling -/

namespace BennettGillBound

/-- Uniform cylinder measure formula: for any finite word set `I` and `S : Finset (I → Bool)`,
`randomOracleMeasure (I.restrict ⁻¹' S) = S.card * (2 ^ I.card)⁻¹`. -/
private theorem randomOracleMeasure_preimage_restrict (I : Finset (List Bool))
    (S : Finset (I → Bool)) :
    randomOracleMeasure (I.restrict ⁻¹' (↑S : Set (I → Bool))) =
      (S.card : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ I.card)⁻¹ := by
  let μBool := (PMF.uniformOfFintype Bool).toMeasure
  let μI := MeasureTheory.Measure.pi (fun _ : I => μBool)
  have hsingle_meas (f : I → Bool) : MeasurableSet ({f} : Set (I → Bool)) := by
    have heq : ({f} : Set (I → Bool)) = Set.univ.pi (fun i => {f i}) := by
      ext g
      simp only [Set.mem_singleton_iff, Set.mem_pi, Set.mem_univ, forall_const, funext_iff]
    rw [heq]
    exact MeasurableSet.univ_pi fun _ => trivial
  have hS_eq : (↑S : Set (I → Bool)) = ⋃ f ∈ S, ({f} : Set (I → Bool)) := by
    ext g
    simp only [Finset.mem_coe, Set.mem_iUnion, Set.mem_singleton_iff, exists_prop, exists_eq_right']
  have hS_meas : MeasurableSet (↑S : Set (I → Bool)) := by
    rw [hS_eq]
    exact MeasurableSet.biUnion S.countable_toSet fun f _ => hsingle_meas f
  have hmap : randomOracleMeasure (I.restrict ⁻¹' (↑S : Set (I → Bool))) =
      μI (↑S : Set (I → Bool)) := by
    rw [← MeasureTheory.Measure.map_apply (Finset.measurable_restrict I) hS_meas]
    unfold randomOracleMeasure
    rw [MeasureTheory.Measure.infinitePi_map_restrict]
  rw [hmap, hS_eq, MeasureTheory.measure_biUnion_finset
    (fun f _ g _ hfg => Set.disjoint_singleton.mpr hfg) (fun f _ => hsingle_meas f)]
  have hμBool (b : Bool) : μBool {b} = (2 : ℝ≥0∞)⁻¹ := by
    change (PMF.uniformOfFintype Bool).toMeasure {b} = (2 : ℝ≥0∞)⁻¹
    rw [PMF.toMeasure_apply_singleton _ b trivial, PMF.uniformOfFintype_apply,
      Fintype.card_bool, Nat.cast_two]
  have hμI_single (f : I → Bool) : μI {f} = ((2 : ℝ≥0∞) ^ I.card)⁻¹ := by
    rw [MeasureTheory.Measure.pi_singleton]
    simp only [hμBool, prod_const, card_univ, Fintype.card_coe, ENNReal.inv_pow]
  simp only [hμI_single, sum_const, nsmul_eq_mul]

/-- Finite partial oracle induced by `f : I → Bool` on a finite set of words `I`. -/
private def oracleFin {I : Finset (List Bool)} (f : I → Bool) : Set (List Bool) :=
  {w | ∃ hw : w ∈ I, f ⟨w, hw⟩ = true}

/-- Query word of `(y, j)` as an element of `BitString.shortWords M` when `5 * n + 2 ≤ M`. -/
private def bgQSub {n M : ℕ} (hM : 5 * n + 2 ≤ M) (y : BitString n) (j : Fin (3 * n)) :
    BitString.shortWords M :=
  ⟨bennettGillQuery (List.ofFn y) j.val,
    BitString.mem_shortWords.mpr ((length_bennettGillQuery_le List.length_ofFn j.isLt).trans hM)⟩

private theorem bgQSub_injective {n M : ℕ} (hM : 5 * n + 2 ≤ M) :
    Function.Injective (fun p : BitString n × Fin (3 * n) => bgQSub hM p.1 p.2) := by
  rintro ⟨y₁, j₁⟩ ⟨y₂, j₂⟩ h
  have hinj := @bennettGillQuery_injective (List.ofFn y₁, j₁.val) (List.ofFn y₂, j₂.val)
    (congrArg Subtype.val h)
  obtain ⟨hy, hj⟩ := Prod.mk.inj hinj
  exact Prod.ext (List.ofFn_injective hy) (Fin.ext hj)

private theorem bgQSub_injective_snd {n M : ℕ} (hM : 5 * n + 2 ≤ M) (y : BitString n) :
    Function.Injective (bgQSub hM y) := fun _ _ h =>
  (Prod.mk.inj (bgQSub_injective hM h)).2

/-- Read the `3 * n`-bit output block of seed `y` from a partial oracle `f`. -/
private def bgValOf {n M : ℕ} (hM : 5 * n + 2 ≤ M) (f : BitString.shortWords M → Bool)
    (y : BitString n) : BitString (3 * n) :=
  fun j => f (bgQSub hM y j)

/-- Overwrite the `3 * n` query positions of seed `y` with `z` using `Function.extend`. -/
private noncomputable def bgSetBlock {n M : ℕ} (hM : 5 * n + 2 ≤ M) (y : BitString n)
    (z : BitString (3 * n)) (f : BitString.shortWords M → Bool) :
    BitString.shortWords M → Bool :=
  Function.extend (bgQSub hM y) z f

private theorem bgValOf_setBlock {n M : ℕ} (hM : 5 * n + 2 ≤ M) (y : BitString n)
    (z : BitString (3 * n)) (f : BitString.shortWords M → Bool) :
    bgValOf hM (bgSetBlock hM y z f) y = z :=
  funext fun j => (bgQSub_injective_snd hM y).extend_apply z f j

private theorem bgSetBlock_idem {n M : ℕ} (hM : 5 * n + 2 ≤ M) (y : BitString n)
    (z₁ z₂ : BitString (3 * n)) (f : BitString.shortWords M → Bool) :
    bgSetBlock hM y z₁ (bgSetBlock hM y z₂ f) = bgSetBlock hM y z₁ f := by
  funext w
  by_cases hw : ∃ j, bgQSub hM y j = w
  · obtain ⟨j, rfl⟩ := hw
    simp only [bgSetBlock, (bgQSub_injective_snd hM y).extend_apply]
  · simp only [bgSetBlock, Function.extend_apply' _ _ _ hw]

private theorem bgSetBlock_valOf {n M : ℕ} (hM : 5 * n + 2 ≤ M) (y : BitString n)
    (f : BitString.shortWords M → Bool) :
    bgSetBlock hM y (bgValOf hM f y) f = f := by
  funext w
  by_cases hw : ∃ j, bgQSub hM y j = w
  · obtain ⟨j, rfl⟩ := hw
    simp only [bgSetBlock, (bgQSub_injective_snd hM y).extend_apply, bgValOf]
  · simp only [bgSetBlock, Function.extend_apply' _ _ _ hw]

/-- Involutive block-resampling equivalence `(g, z) ↔ (bgSetBlock y z g, bgValOf g y)`. -/
private noncomputable def bgSwapBlock {n M : ℕ} (hM : 5 * n + 2 ≤ M) (y : BitString n) :
    ((BitString.shortWords M → Bool) × BitString (3 * n)) ≃
      ((BitString.shortWords M → Bool) × BitString (3 * n)) :=
  Function.Involutive.toPerm (fun gz => (bgSetBlock hM y gz.2 gz.1, bgValOf hM gz.1 y))
    fun gz => Prod.ext (by dsimp only; rw [bgSetBlock_idem, bgSetBlock_valOf])
      (bgValOf_setBlock hM y gz.2 gz.1)

private theorem bgSwapBlock_apply {n M : ℕ} (hM : 5 * n + 2 ≤ M) (y : BitString n)
    (gz : (BitString.shortWords M → Bool) × BitString (3 * n)) :
    bgSwapBlock hM y gz = (bgSetBlock hM y gz.2 gz.1, bgValOf hM gz.1 y) := rfl

private theorem mem_bennettGillLanguage_oracleFin_iff {n M : ℕ} (hM : 5 * n + 2 ≤ M)
    (f : BitString.shortWords M → Bool) (u : BitString (3 * n)) :
    List.ofFn u ∈ bennettGillLanguage (oracleFin f) ↔ ∃ y : BitString n, bgValOf hM f y = u := by
  simp only [bennettGillLanguage, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨n', hn', yL, hyL, hbits⟩
    have hnn : n' = n := by rw [List.length_ofFn] at hn'; omega
    rw [hnn] at hyL
    let y := BitString.ofList n yL
    have hyw : List.ofFn y = yL := BitString.ofFn_ofList hyL
    refine ⟨y, funext fun j => ?_⟩
    have hb := hbits j.val (by simp only [List.length_ofFn]; exact j.isLt)
    rw [List.getElem_ofFn, ← hyw] at hb
    refine (Bool.eq_iff_iff.mpr ?_).trans hb.symm
    rw [@decide_eq_true_eq _ (Classical.propDecidable _)]
    exact ⟨fun hf => ⟨(bgQSub hM y j).property, hf⟩, fun ⟨_, hf⟩ => hf⟩
  · rintro ⟨y, rfl⟩
    refine ⟨n, List.length_ofFn, List.ofFn y, List.length_ofFn, fun i hi => ?_⟩
    let j : Fin (3 * n) := ⟨i, by simpa only [List.length_ofFn] using hi⟩
    rw [List.getElem_ofFn]
    refine Bool.eq_iff_iff.mpr ?_
    rw [@decide_eq_true_eq _ (Classical.propDecidable _)]
    exact ⟨fun hf => ⟨(bgQSub hM y j).property, hf⟩, fun ⟨_, hf⟩ => hf⟩

/-- A run that requests no word of block `y` is unchanged when that block is overwritten. -/
private theorem interpret_oracleFin_setBlock {β : Type} {n M : ℕ} (hM : 5 * n + 2 ≤ M)
    (y : BitString n) (z : BitString (3 * n)) (f : BitString.shortWords M → Bool)
    (program : WordQueryComp Unit β)
    (h : ¬∃ j, (bgQSub hM y j).val ∈
      (OracleComp.queriesWith (languageOracle (oracleFin f)) program).map Prod.snd) :
    OracleComp.interpret (m := Id) (languageOracle (oracleFin (bgSetBlock hM y z f))) program =
      OracleComp.interpret (m := Id) (languageOracle (oracleFin f)) program := by
  refine (interpret_languageOracle_congr program fun q hq => ?_).1
  simp only [oracleFin, Set.mem_ofPred_eq]
  refine exists_congr fun hw => ?_
  have hnot : ¬∃ j : Fin (3 * n), bgQSub hM y j = ⟨q.2, hw⟩ := by
    rintro ⟨j, hj⟩
    exact h ⟨j, (congrArg Subtype.val hj).symm ▸ List.mem_map_of_mem hq⟩
  simp only [bgSetBlock, Function.extend_apply' _ _ _ hnot]

/-- At most `T` of the blocks meet a list of at most `T` words, as the blocks are disjoint. -/
private theorem card_filter_exists_mem_le {n M T : ℕ} (hM : 5 * n + 2 ≤ M)
    {words : List (List Bool)} (hwords : words.length ≤ T) :
    (univ.filter fun y : BitString n =>
      ∃ j : Fin (3 * n), (bgQSub hM y j).val ∈ words).card ≤ T := by
  let hitY := univ.filter fun y : BitString n => ∃ j : Fin (3 * n), (bgQSub hM y j).val ∈ words
  let pickW (y : BitString n) : List Bool :=
    if hy : y ∈ hitY then (bgQSub hM y (mem_filter.mp hy).2.choose).val else []
  have hsub : hitY.image pickW ⊆ words.toFinset := by
    intro w hw
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hw
    simp only [pickW, hy, ↓reduceDIte]
    exact List.mem_toFinset.mpr (mem_filter.mp hy).2.choose_spec
  have hinj : Set.InjOn pickW hitY := fun y₁ hy₁ y₂ hy₂ heq => by
    have hy₁' : y₁ ∈ hitY := Finset.mem_coe.mp hy₁
    have hy₂' : y₂ ∈ hitY := Finset.mem_coe.mp hy₂
    simp only [pickW, hy₁', hy₂', ↓reduceDIte] at heq
    exact (Prod.mk.inj (bgQSub_injective hM (Subtype.ext heq))).1
  calc hitY.card = (hitY.image pickW).card := (card_image_of_injOn hinj).symm
    _ ≤ words.toFinset.card := card_le_card hsub
    _ ≤ words.length := List.toFinset_card_le _
    _ ≤ T := hwords

/-- Let `f` be a partial oracle, `G` a set of partial oracles, and `Q z` a list of at most `T`
words for each `z`. Suppose that overwriting block `y` of `f` with `z` lands in `G` only if `z` is
already the value of a block of `f` or block `y` meets `Q z`. Then at most
`2 ^ (2 * n) + 2 ^ (3 * n) * T` pairs `(y, z)` land in `G`. -/
private theorem sum_card_setBlock_le {n M T : ℕ} (hM : 5 * n + 2 ≤ M)
    (f : BitString.shortWords M → Bool) (G : Finset (BitString.shortWords M → Bool))
    (Q : BitString (3 * n) → List (List Bool)) (hQ : ∀ z, (Q z).length ≤ T)
    (hG : ∀ y z, bgSetBlock hM y z f ∈ G →
      (∃ y', bgValOf hM f y' = z) ∨ ∃ j, (bgQSub hM y j).val ∈ Q z) :
    (∑ y : BitString n, (univ.filter fun z : BitString (3 * n) => bgSetBlock hM y z f ∈ G).card) ≤
      2 ^ (2 * n) + 2 ^ (3 * n) * T := by
  let pairs : Finset (BitString n × BitString (3 * n)) :=
    univ.filter fun yz => bgSetBlock hM yz.1 yz.2 f ∈ G
  have hpairs : (∑ y : BitString n,
      (univ.filter fun z : BitString (3 * n) => bgSetBlock hM y z f ∈ G).card) = pairs.card := by
    simp only [pairs, card_filter, Fintype.sum_prod_type]
  let ranged : Finset (BitString n × BitString (3 * n)) := univ ×ˢ univ.image (bgValOf hM f)
  let hit : Finset (BitString n × BitString (3 * n)) :=
    univ.filter fun yz => ∃ j : Fin (3 * n), (bgQSub hM yz.1 j).val ∈ Q yz.2
  have hsub : pairs ⊆ ranged ∪ hit := by
    intro ⟨y, z⟩ hyz
    rcases hG y z (mem_filter.mp hyz).2 with ⟨y', hy'⟩ | hmeets
    · exact mem_union_left _ (mem_product.mpr ⟨mem_univ y, mem_image.mpr ⟨y', mem_univ _, hy'⟩⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, hmeets⟩)
  have hranged : ranged.card ≤ 2 ^ (2 * n) := by
    have himg : (univ.image (bgValOf hM f)).card ≤ 2 ^ n :=
      card_image_le.trans_eq (by simp only [card_univ, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_bool])
    rw [card_product, two_mul, pow_add]
    exact Nat.mul_le_mul (by simp only [card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_bool, le_refl]) himg
  have hhit : hit.card ≤ 2 ^ (3 * n) * T := by
    have hsum : hit.card = ∑ z : BitString (3 * n), (univ.filter fun y : BitString n =>
        ∃ j : Fin (3 * n), (bgQSub hM y j).val ∈ Q z).card := by
      simp only [hit, card_filter]
      exact Fintype.sum_prod_type_right _
    rw [hsum]
    refine (sum_le_sum fun z _ => card_filter_exists_mem_le hM (hQ z)).trans_eq ?_
    simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
      smul_eq_mul]
  rw [hpairs]
  exact (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add hranged hhit))

/-- Resampling block `y` preserves the uniform distribution: the first moment of the number of
values `z` that put a partial oracle into `G`. -/
private theorem sum_card_filter_setBlock {n M : ℕ} (hM : 5 * n + 2 ≤ M)
    (G : Finset (BitString.shortWords M → Bool)) (y : BitString n) :
    (∑ g, (univ.filter fun z : BitString (3 * n) => bgSetBlock hM y z g ∈ G).card) =
      G.card * 2 ^ (3 * n) := by
  have hsum : (∑ g, (univ.filter fun z : BitString (3 * n) => bgSetBlock hM y z g ∈ G).card) =
      ∑ gz : (BitString.shortWords M → Bool) × BitString (3 * n),
        if bgSetBlock hM y gz.2 gz.1 ∈ G then 1 else 0 := by
    simp only [card_filter, Fintype.sum_prod_type]
  rw [hsum, Fintype.sum_equiv (bgSwapBlock hM y)
    (fun gz => if bgSetBlock hM y gz.2 gz.1 ∈ G then 1 else 0)
    (fun fw => if fw.1 ∈ G then 1 else 0) (fun _ => rfl), Fintype.sum_prod_type_right]
  simp only [sum_boole, Nat.cast_id, filter_mem_eq_inter, univ_inter, sum_const, card_univ,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, smul_eq_mul]
  ring

/-- The second moment of the number of values `z` of block `y` that put a partial oracle into
`G`. -/
private theorem sum_sq_card_filter_setBlock {n M : ℕ} (hM : 5 * n + 2 ≤ M)
    (G : Finset (BitString.shortWords M → Bool)) (y : BitString n) :
    (∑ g, (univ.filter fun z : BitString (3 * n) => bgSetBlock hM y z g ∈ G).card ^ 2) =
      2 ^ (3 * n) *
        ∑ f ∈ G, (univ.filter fun z : BitString (3 * n) => bgSetBlock hM y z f ∈ G).card := by
  have hlhs : (∑ g, (univ.filter fun z : BitString (3 * n) => bgSetBlock hM y z g ∈ G).card ^ 2) =
      ∑ p : ((BitString.shortWords M → Bool) × BitString (3 * n)) × BitString (3 * n),
        if bgSetBlock hM y p.1.2 p.1.1 ∈ G ∧ bgSetBlock hM y p.2 p.1.1 ∈ G then 1 else 0 := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Fintype.sum_congr _ _ fun g => ?_
    simp only [card_filter, sq, sum_mul, mul_sum]
    refine Fintype.sum_congr _ _ fun z₁ => Fintype.sum_congr _ _ fun z₂ => ?_
    by_cases h1 : bgSetBlock hM y z₁ g ∈ G <;>
      by_cases h2 : bgSetBlock hM y z₂ g ∈ G <;> simp [h1, h2]
  rw [hlhs, Fintype.sum_equiv ((bgSwapBlock hM y).prodCongr (Equiv.refl _))
    (fun p => if bgSetBlock hM y p.1.2 p.1.1 ∈ G ∧ bgSetBlock hM y p.2 p.1.1 ∈ G then 1 else 0)
    (fun p => if p.1.1 ∈ G ∧ bgSetBlock hM y p.2 p.1.1 ∈ G then 1 else 0)
    (fun ⟨⟨g, z₁⟩, z₂⟩ => by
      simp only [Equiv.prodCongr_apply, Prod.map_apply, bgSwapBlock_apply, Equiv.refl_apply,
        bgSetBlock_idem])]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  have hinner (f : BitString.shortWords M → Bool) :
      (∑ _w : BitString (3 * n), ∑ z₂ : BitString (3 * n),
        if f ∈ G ∧ bgSetBlock hM y z₂ f ∈ G then 1 else 0) =
      2 ^ (3 * n) * if f ∈ G then
        (univ.filter fun z : BitString (3 * n) => bgSetBlock hM y z f ∈ G).card else 0 := by
    by_cases hf : f ∈ G
    · simp only [hf, true_and, ↓reduceIte, ← card_filter, sum_const, card_univ,
        Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, smul_eq_mul]
    · simp only [hf, false_and, ↓reduceIte, sum_const_zero, mul_zero]
  simp only [hinner, ← mul_sum, sum_ite_mem, univ_inter]

/-- **Block resampling bound** (Cauchy–Schwarz): if for every `f ∈ G` at most `B` pairs `(y, z)`
keep `f` in `G` after overwriting block `y` with `z`, then
`|G| * 2 ^ (4 * n) ≤ 2 ^ |I| * B`, where `I` is the set of words of at most `M` symbols. -/
private theorem card_mul_two_pow_le {n M B : ℕ} (hM : 5 * n + 2 ≤ M)
    (G : Finset (BitString.shortWords M → Bool))
    (hG : ∀ f ∈ G, (∑ y : BitString n,
      (univ.filter fun z : BitString (3 * n) => bgSetBlock hM y z f ∈ G).card) ≤ B) :
    G.card * 2 ^ (4 * n) ≤ 2 ^ (BitString.shortWords M).card * B := by
  rcases G.card.eq_zero_or_pos with hG0 | hGpos
  · rw [hG0, Nat.zero_mul]
    exact Nat.zero_le _
  let countZ (g : BitString.shortWords M → Bool) (y : BitString n) : ℕ :=
    (univ.filter fun z : BitString (3 * n) => bgSetBlock hM y z g ∈ G).card
  have hdom : (univ : Finset ((BitString.shortWords M → Bool) × BitString n)).card =
      2 ^ (BitString.shortWords M).card * 2 ^ n := by
    simp only [card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_coe,
      Fintype.card_bool, Fintype.card_fin]
  have hfirst : (∑ gy : (BitString.shortWords M → Bool) × BitString n, countZ gy.1 gy.2) =
      G.card * 2 ^ (4 * n) := by
    rw [Fintype.sum_prod_type_right]
    simp only [countZ, sum_card_filter_setBlock, sum_const, card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_bool, smul_eq_mul]
    rw [show 4 * n = n + 3 * n by omega, Nat.pow_add]
    ring
  have hsecond : (∑ gy : (BitString.shortWords M → Bool) × BitString n,
      countZ gy.1 gy.2 ^ 2) ≤ 2 ^ (3 * n) * (G.card * B) := by
    rw [Fintype.sum_prod_type_right]
    simp only [countZ, sum_sq_card_filter_setBlock, ← mul_sum]
    rw [sum_comm]
    exact Nat.mul_le_mul_left _ ((sum_le_sum hG).trans_eq (by rw [sum_const, smul_eq_mul]))
  have hcs : (∑ gy : (BitString.shortWords M → Bool) × BitString n, countZ gy.1 gy.2) ^ 2 ≤
      (univ : Finset ((BitString.shortWords M → Bool) × BitString n)).card *
        ∑ gy : (BitString.shortWords M → Bool) × BitString n, countZ gy.1 gy.2 ^ 2 := by
    have h := _root_.sq_sum_le_card_mul_sum_sq
      (s := (univ : Finset ((BitString.shortWords M → Bool) × BitString n)))
      (f := fun gy => (countZ gy.1 gy.2 : ℤ))
    exact_mod_cast h
  rw [hfirst, hdom] at hcs
  have hrew : (2 ^ (BitString.shortWords M).card * 2 ^ n) * (2 ^ (3 * n) * (G.card * B)) =
      (G.card * 2 ^ (4 * n)) * (2 ^ (BitString.shortWords M).card * B) := by
    rw [show 4 * n = n + 3 * n by omega, Nat.pow_add 2 n]
    ring
  have hcomb := hcs.trans ((Nat.mul_le_mul_left _ hsecond).trans_eq hrew)
  rw [sq] at hcomb
  exact Nat.le_of_mul_le_mul_left hcomb (Nat.mul_pos hGpos (Nat.two_pow_pos (4 * n)))

/-- The counting bound at `n = 2 * k` with fewer than `2 ^ k` requests: at most a `2 / 2 ^ k`
fraction of the partial oracles. -/
private theorem mul_two_pow_le_of_lt {c N k t : ℕ} (ht : t < 2 ^ k)
    (h : c * 2 ^ (4 * (2 * k)) ≤ 2 ^ N * (2 ^ (2 * (2 * k)) + 2 ^ (3 * (2 * k)) * t)) :
    c * 2 ^ k ≤ 2 * 2 ^ N := by
  have hrhs : 2 ^ (2 * (2 * k)) + 2 ^ (3 * (2 * k)) * t ≤ 2 * 2 ^ (7 * k) := by nat_log
  refine Nat.le_of_mul_le_mul_right (c := 2 ^ (7 * k)) ?_ (Nat.two_pow_pos (7 * k))
  calc c * 2 ^ k * 2 ^ (7 * k) = c * 2 ^ (4 * (2 * k)) := by
        rw [mul_assoc, ← Nat.pow_add, show k + 7 * k = 4 * (2 * k) by omega]
    _ ≤ 2 ^ N * (2 ^ (2 * (2 * k)) + 2 ^ (3 * (2 * k)) * t) := h
    _ ≤ 2 ^ N * (2 * 2 ^ (7 * k)) := Nat.mul_le_mul_left _ hrhs
    _ = 2 * 2 ^ N * 2 ^ (7 * k) := by ring

/-- An event of oracles is null if for every `n ≥ 1` it lies in a finite cylinder obeying the
block resampling bound for a number `T n` of requests, where `T (2 * k)` is polynomially bounded
in `k`. -/
private theorem measure_eq_zero_of_forall_card_le {E : Set OracleSpace} {T : ℕ → ℕ}
    (hT : PolynomiallyBounded fun k => T (2 * k))
    (h : ∀ n ≥ 1, ∃ M, ∃ G : Finset (BitString.shortWords M → Bool),
      E ⊆ (BitString.shortWords M).restrict ⁻¹' ↑G ∧
        G.card * 2 ^ (4 * n) ≤
          2 ^ (BitString.shortWords M).card * (2 ^ (2 * n) + 2 ^ (3 * n) * T n)) :
    randomOracleMeasure E = 0 := by
  obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp hT.eventually_lt_two_pow
  have hle_two (k : ℕ) (hk : max K₀ 1 ≤ k) :
      randomOracleMeasure E * (2 : ℝ≥0∞) ^ k ≤ 2 := by
    obtain ⟨M, G, hsub, hcard⟩ := h (2 * k) (by omega)
    have hmeas := randomOracleMeasure_preimage_restrict (BitString.shortWords M) G
    generalize BitString.shortWords M = I at G hsub hcard hmeas
    have hcard_k : G.card * 2 ^ k ≤ 2 * 2 ^ I.card :=
      mul_two_pow_le_of_lt (hK₀ k (by omega)) hcard
    have hmeas_le : randomOracleMeasure E ≤ (G.card : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ I.card)⁻¹ :=
      (MeasureTheory.measure_mono hsub).trans_eq hmeas
    have hpow_ne_zero : (2 : ℝ≥0∞) ^ I.card ≠ 0 := by positivity
    have hpow_ne_top : (2 : ℝ≥0∞) ^ I.card ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
    calc randomOracleMeasure E * (2 : ℝ≥0∞) ^ k
        ≤ (G.card : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ I.card)⁻¹ * (2 : ℝ≥0∞) ^ k :=
          mul_le_mul_of_nonneg_right hmeas_le zero_le
      _ = ((G.card * 2 ^ k : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ I.card)⁻¹ := by
          push_cast
          ring
      _ ≤ ((2 * 2 ^ I.card : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ I.card)⁻¹ :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard_k) zero_le
      _ = 2 * ((2 : ℝ≥0∞) ^ I.card * ((2 : ℝ≥0∞) ^ I.card)⁻¹) := by
          push_cast
          ring
      _ = 2 := by rw [ENNReal.mul_inv_cancel hpow_ne_zero hpow_ne_top, mul_one]
  by_contra hne0
  have hpos_real : 0 < (randomOracleMeasure E).toReal := by
    ennreal_to_real using pos_iff_ne_zero.mpr hne0
  obtain ⟨k₁, hk₁⟩ := exists_nat_gt (2 / (randomOracleMeasure E).toReal)
  let k := max (max K₀ 1) k₁
  have hk_real := hle_two k (le_max_left _ _)
  ennreal_to_real at hk_real
  have hk_gt : 2 / (randomOracleMeasure E).toReal < (2 : ℝ) ^ k := by
    have hk_ge : k₁ ≤ k := le_max_right _ _
    have hlt_pow : k < 2 ^ k := Nat.lt_two_pow_self
    cast_linarith
  have hmul_gt : 2 < (randomOracleMeasure E).toReal * (2 : ℝ) ^ k :=
    (div_lt_iff₀' hpos_real).mp hk_gt
  linarith

/-! ### Restricting a random oracle to the short words -/

/-- A run whose requests have at most `M` symbols cannot tell `ω` from its restriction to the
words of at most `M` symbols. -/
private theorem interpret_oracleFin_restrict {β : Type} {M : ℕ} (ω : OracleSpace)
    (program : WordQueryComp Unit β)
    (h : ∀ q ∈ OracleComp.queriesWith (languageOracle (oracleOf ω)) program, q.2.length ≤ M) :
    OracleComp.interpret (m := Id)
        (languageOracle (oracleFin ((BitString.shortWords M).restrict ω))) program =
      OracleComp.interpret (m := Id) (languageOracle (oracleOf ω)) program := by
  refine (interpret_languageOracle_congr program fun q hq => ?_).1
  have hqI : q.2 ∈ BitString.shortWords M := BitString.mem_shortWords.mpr (h q hq)
  simp only [oracleFin, oracleOf, Set.mem_ofPred_eq, hqI, exists_true_left]
  exact Iff.rfl

open Classical in
/-- On words of length `3 * n`, `bennettGillLanguage` only reads words of at most `5 * n + 2`
symbols. -/
private theorem mem_bennettGillLanguage_oracleFin_restrict_iff {n M : ℕ} (hM : 5 * n + 2 ≤ M)
    (ω : OracleSpace) (u : BitString (3 * n)) :
    List.ofFn u ∈ bennettGillLanguage (oracleFin ((BitString.shortWords M).restrict ω)) ↔
      List.ofFn u ∈ bennettGillLanguage (oracleOf ω) := by
  simp only [bennettGillLanguage, Set.mem_ofPred_eq]
  refine exists_congr fun n' => and_congr_right fun hn' => exists_congr fun y =>
    and_congr_right fun hy => forall_congr' fun i => forall_congr' fun hi => ?_
  have hi3n : i < 3 * n' := by simpa only [hn'] using hi
  have hnn : n' = n := by rw [List.length_ofFn] at hn'; omega
  rw [hnn] at hy hi3n
  have hqI : bennettGillQuery y i ∈ BitString.shortWords M :=
    BitString.mem_shortWords.mpr ((length_bennettGillQuery_le hy hi3n).trans hM)
  have hdec_eq :
      @decide (bennettGillQuery y i ∈ oracleFin ((BitString.shortWords M).restrict ω))
          (Classical.propDecidable _) =
        @decide (bennettGillQuery y i ∈ oracleOf ω) (Classical.propDecidable _) := by
    refine Bool.eq_iff_iff.mpr ?_
    rw [@decide_eq_true_eq _ (Classical.propDecidable _),
      @decide_eq_true_eq _ (Classical.propDecidable _)]
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨hqI, h⟩⟩
  exact Iff.of_eq (congrArg ((List.ofFn u)[i] = ·) hdec_eq)

/-! ### Verifier candidates -/

/-- Some certificate of length `p |z|` makes `cand` accept the pair of `z` and the certificate. -/
private def Accepts (cand : ClockedOracleMachine) (p : Polynomial ℕ) (O : Set (List Bool))
    (z : List Bool) : Prop :=
  ∃ w : List Bool, w.length = p.eval z.length ∧
    OracleComp.interpret (m := Id) (languageOracle O)
      (cand.accept (encProd encBits encBits (z, w))) = true

/-- The number of requests allowed to a verifier candidate on a `3 * n`-bit instance. -/
private def verifierClock (cand : ClockedOracleMachine) (p : Polynomial ℕ) (n : ℕ) : ℕ :=
  cand.clock (6 * n + 1 + p.eval (3 * n))

private theorem length_encProd_ofFn {n : ℕ} (u : BitString (3 * n)) (w : List Bool) :
    (encProd encBits encBits (List.ofFn u, w)).length = 6 * n + 1 + w.length := by
  simp
  omega

open Classical in
/-- Partial oracles on which `cand`, with certificates of length `p`, verifies the complement of
`bennettGillLanguage` on all `3 * n`-bit inputs. -/
private noncomputable def coFin (cand : ClockedOracleMachine) (p : Polynomial ℕ) (n : ℕ) :
    Finset ((BitString.shortWords (max (5 * n + 2) (verifierClock cand p n))) → Bool) :=
  univ.filter fun f =>
    ∀ u : BitString (3 * n),
      Accepts cand p (oracleFin f) (List.ofFn u) ↔
        List.ofFn u ∉ bennettGillLanguage (oracleFin f)

/-- The block resampling bound for `coFin cand p n`: for `f` in it, overwriting block `y` with `z`
stays in it only if `z` is already a value of `f` or a fixed accepting run on `z` requests a word
of block `y`. -/
private theorem card_coFin_bound (cand : ClockedOracleMachine) (p : Polynomial ℕ) (n : ℕ) :
    (coFin cand p n).card * 2 ^ (4 * n) ≤
      2 ^ (BitString.shortWords (max (5 * n + 2) (verifierClock cand p n))).card *
        (2 ^ (2 * n) + 2 ^ (3 * n) * verifierClock cand p n) := by
  classical
  have hM : 5 * n + 2 ≤ max (5 * n + 2) (verifierClock cand p n) := le_max_left _ _
  refine card_mul_two_pow_le hM _ fun f hf => ?_
  let run (z : BitString (3 * n)) (w : List Bool) :=
    cand.accept (encProd encBits encBits (List.ofFn z, w))
  -- one certificate for each `z`: an accepted one if there is any
  have hcert (z : BitString (3 * n)) : ∃ w : List Bool, w.length = p.eval (3 * n) ∧
      (Accepts cand p (oracleFin f) (List.ofFn z) →
        OracleComp.interpret (m := Id) (languageOracle (oracleFin f)) (run z w) = true) := by
    by_cases h : Accepts cand p (oracleFin f) (List.ofFn z)
    · obtain ⟨w, hw, hacc⟩ := h
      exact ⟨w, by rwa [List.length_ofFn] at hw, fun _ => hacc⟩
    · exact ⟨List.replicate (p.eval (3 * n)) false, List.length_replicate, fun h' => absurd h' h⟩
  choose cert hlen haccept using hcert
  refine sum_card_setBlock_le hM f _ (fun z => (OracleComp.queriesWith
    (languageOracle (oracleFin f)) (run z (cert z))).map Prod.snd)
    (fun z => by
      simp only [run, List.length_map, ClockedOracleMachine.queriesWith_accept]
      refine (cand.length_queriesWith_run_le _ _).trans_eq ?_
      rw [length_encProd_ofFn, hlen, verifierClock]) fun y z hyz => ?_
  by_cases hz : ∃ y', bgValOf hM f y' = z
  · exact .inl hz
  refine .inr (by_contra fun hmiss => ?_)
  have hf_acc : Accepts cand p (oracleFin f) (List.ofFn z) :=
    ((mem_filter.mp hf).2 z).mpr (mt (mem_bennettGillLanguage_oracleFin_iff hM f z).mp hz)
  have hz_in : List.ofFn z ∈ bennettGillLanguage (oracleFin (bgSetBlock hM y z f)) :=
    (mem_bennettGillLanguage_oracleFin_iff hM _ _).mpr ⟨y, bgValOf_setBlock hM y z f⟩
  refine ((mem_filter.mp hyz).2 z).mp ⟨cert z, ?_, ?_⟩ hz_in
  · rw [List.length_ofFn, hlen]
  · exact (interpret_oracleFin_setBlock hM y z f _ hmiss).trans (haccept z hf_acc)

/-- Correct verification of the complement on all lengths `3 * n` (`n ≥ 1`) implies membership in
the finite cylinder event `coFin cand p n`. -/
private theorem coAgreeAll_subset_coFin (cand : ClockedOracleMachine) (p : Polynomial ℕ) {n : ℕ}
    (hn1 : 1 ≤ n) :
    {ω : OracleSpace | ∀ m ≥ 1, ∀ u : BitString (3 * m),
      Accepts cand p (oracleOf ω) (List.ofFn u) ↔
        List.ofFn u ∉ bennettGillLanguage (oracleOf ω)} ⊆
      (BitString.shortWords (max (5 * n + 2) (verifierClock cand p n))).restrict ⁻¹'
        (↑(coFin cand p n) : Set _) := by
  intro ω hω
  simp only [Set.mem_preimage, Finset.mem_coe, coFin, mem_filter, mem_univ, true_and]
  intro u
  rw [mem_bennettGillLanguage_oracleFin_restrict_iff (le_max_left _ _), ← hω n hn1 u]
  refine exists_congr fun w => and_congr_right fun hw => ?_
  rw [interpret_oracleFin_restrict ω _ fun q hq => ?_]
  refine le_trans ?_ (le_max_right _ _)
  refine (cand.length_le_of_mem_queriesWith_run _ _ q
    (by simpa only [ClockedOracleMachine.queriesWith_accept] using hq)).trans_eq ?_
  rw [length_encProd_ofFn, hw, List.length_ofFn, verifierClock]

/-- Each verifier candidate verifies the complement of `bennettGillLanguage (oracleOf ω)` on all
lengths `3 * n` for at most a null set of random oracles `ω`. -/
private theorem measure_coAgreeAll_eq_zero (i : ClockedOracleMachine × Polynomial ℕ) :
    randomOracleMeasure {ω : OracleSpace | ∀ n ≥ 1, ∀ u : BitString (3 * n),
      Accepts i.1 i.2 (oracleOf ω) (List.ofFn u) ↔
        List.ofFn u ∉ bennettGillLanguage (oracleOf ω)} = 0 :=
  measure_eq_zero_of_forall_card_le (T := verifierClock i.1 i.2)
    (by unfold verifierClock; fun_prop) fun n hn =>
    ⟨_, coFin i.1 i.2 n, coAgreeAll_subset_coFin i.1 i.2 hn, card_coFin_bound i.1 i.2 n⟩

end BennettGillBound

open BennettGillBound in
/-- **Bennett–Gill `coNP` lower bound** [BennettGill1981]: almost surely under
`randomOracleMeasure`, `bennettGillLanguage (oracleOf ω)` does not belong to `coNP` relative to
`oracleOf ω`. -/
theorem ae_bennettGillLanguage_notMem_coNPWithOracle :
    ∀ᵐ ω ∂randomOracleMeasure,
      bennettGillLanguage (oracleOf ω) ∉ coNPWithOracle (oracleOf ω) encBits := by
  rw [MeasureTheory.ae_iff]
  refine MeasureTheory.measure_mono_null (fun ω hω => ?_)
    (MeasureTheory.measure_iUnion_null measure_coAgreeAll_eq_zero)
  simp only [Set.mem_ofPred_eq, not_not, mem_coNPWithOracle] at hω
  obtain ⟨p, V, hVc, hV⟩ := mem_NPWithOracle.1 hω
  obtain ⟨cand, hcand⟩ := ClockedOracleMachine.exists_interpret_accept_eq hVc
  refine Set.mem_iUnion.mpr ⟨(cand, p), fun n _ u => ?_⟩
  have hspec := hV (List.ofFn u)
  simp only [Set.mem_compl_iff, encBits_apply] at hspec
  refine Iff.trans (exists_congr fun w => and_congr_right fun _ => ?_) hspec.symm
  rw [hcand (List.ofFn u, w)]

/-- **Bennett–Gill lower bound** [BennettGill1981]: almost surely under `randomOracleMeasure`,
`bennettGillLanguage (oracleOf ω)` does not belong to `P` relative to `oracleOf ω`, as `P` lies
inside `coNP` relative to every oracle. -/
theorem ae_bennettGillLanguage_notMem_PWithOracle :
    ∀ᵐ ω ∂randomOracleMeasure,
      bennettGillLanguage (oracleOf ω) ∉ PWithOracle (oracleOf ω) encBits := by
  filter_upwards [ae_bennettGillLanguage_notMem_coNPWithOracle] with ω hnot hP
  exact hnot (PWithOracle_subset_coNPWithOracle (oracleOf ω) encBits hP)

/-- **The `P^R ⊂ NP^R` half of Bennett–Gill, Theorem 1** [BennettGill1981]: relative to a uniformly
random oracle `ω`, `P^(oracleOf ω) ⊂ NP^(oracleOf ω)` almost surely. -/
theorem ae_PWithOracle_ssubset_NPWithOracle :
    ∀ᵐ ω ∂randomOracleMeasure,
      PWithOracle (oracleOf ω) encBits ⊂ NPWithOracle (oracleOf ω) encBits := by
  filter_upwards [ae_bennettGillLanguage_notMem_PWithOracle] with ω hnotP
  refine Set.ssubset_iff_subset_ne.mpr ⟨PWithOracle_subset_NPWithOracle (oracleOf ω) encBits, ?_⟩
  intro heq
  exact hnotP (heq ▸ bennettGillLanguage_mem_NPWithOracle (oracleOf ω))

/-- **The `NP^R ≠ coNP^R` half of Bennett–Gill, Theorem 1** [BennettGill1981]: relative to a
uniformly random oracle `ω`, `NP^(oracleOf ω) ≠ coNP^(oracleOf ω)` almost surely. -/
theorem ae_NPWithOracle_ne_coNPWithOracle :
    ∀ᵐ ω ∂randomOracleMeasure,
      NPWithOracle (oracleOf ω) encBits ≠ coNPWithOracle (oracleOf ω) encBits := by
  filter_upwards [ae_bennettGillLanguage_notMem_coNPWithOracle] with ω hnot heq
  exact hnot (heq ▸ bennettGillLanguage_mem_NPWithOracle (oracleOf ω))

end Cslib.Complexity
