/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.EXP
public import CslibFrontier.Computability.Complexity.Classes.Immune.PolyTimeCore
public import CslibFrontier.Computability.Complexity.Classes.NP
public import CslibFrontier.Computability.Complexity.Classes.Space
public import CslibFrontier.Computability.Complexity.Classes.Sparse
public import CslibFrontier.Computability.Complexity.Classes.Tally
public import CslibFrontier.Computability.Complexity.Problems.SAT
public import CslibFrontier.Computability.Complexity.Problems.ThreeSAT
public import CslibFrontier.Computability.Complexity.Problems.TQBF
public import CslibFrontier.Computability.Complexity.Reduction.Isomorphism.Paddable
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Clocked
import CslibFrontier.Computability.Complexity.Classes.EXP.Decidable
import CslibFrontier.Computability.Complexity.Classes.EXP.Padding
import CslibFrontier.Computability.Complexity.Classes.Immune.Construction
import CslibFrontier.Computability.Complexity.Classes.Immune.RecursiveCore
import CslibFrontier.Computability.Complexity.Classes.Ladner.Stages
import CslibFrontier.Computability.Complexity.Classes.P.Countable
import CslibFrontier.Computability.Complexity.Classes.P.Finite
import CslibFrontier.Computability.Complexity.Classes.Space.TQBF
import CslibFrontier.Computability.Complexity.CookLevin.Completeness
import CslibFrontier.Computability.Complexity.Problems.SAT.Paddable
import CslibFrontier.Computability.Complexity.Problems.TQBF.Paddable
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.CourseOfValues
import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.UnboundedSearch
import CslibFrontier.Foundations.Data.BitString.ShortWords
import CslibFrontier.Foundations.Data.List.Finset
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# Core density, almost polynomial time (`APT`), and maximal cores

This module provides an independent native formulation of core density, almost polynomial time
(`APT`), `P`-printable and tally sets, paddability, and maximal complexity cores in the library's
binary `MultiTapeTM` / arbitrary-encoding (`enc : α ↪ List Bool`) model, inspired by themes from
[Orponen and Schöning][OrponenSchoening1986] (with `APT` classically due to Meyer and Paterson).

Material formal-setting differences from classical paper accounts:

* `Cslib.Complexity.APT`, `Cslib.Complexity.notMem_APT_iff_exists_notMem_SPARSE_isPolyTimeCore`,
  `Cslib.Complexity.Paddable.mem_P_of_mem_APT`, and `Cslib.Complexity.IsMaximalCore` are stated
  over arbitrary injective binary encodings `enc : α ↪ List Bool` (using binary multi-tape
  Turing machines with finite state sets), while `Cslib.Complexity.IsPPrintable` and
  `Cslib.Complexity.DenseCore` are specialized to bit strings (`encBits`) with unary lengths and
  stage indices (`encUnary`).
* `Cslib.Complexity.Paddable.not_isMaximalCore_P` explicitly requires a total polynomial-time
  `Decoder enc` (as used by `Cslib.Complexity.Paddable.polyTimeIsomorphic`).
* `Cslib.Complexity.IsMaximalCore` is formulated class-generically over any `C : Set (Set α)`, and
  `Cslib.Complexity.DenseCore.selected` obtains an `E`-decidable non-sparse `P`-complexity core
  by delayed diagonalization over clocked `P` requirements rather than
  mirroring a specific paper construction.

Primary-source theorem numbers, page locators, and exact correspondence with
[OrponenSchoening1986] have not yet been verified against the original text, and no source
coverage is claimed.

## Main definitions

* `Cslib.Complexity.APT`: problems decidable by a multi-tape Turing machine that halts within a
  polynomial time bound on all but a sparse set of instances.
* `Cslib.Complexity.IsPPrintable`: bit-string sets whose members up to length `n` can be printed
  in time polynomial in `n`.
* `Cslib.Complexity.DenseCore.selected`: delayed-diagonalization `E`-decidable non-sparse
  polynomial complexity core for decidable bit-string problems outside `APT`.
* `Cslib.Complexity.IsMaximalCore`: a complexity core that covers every other complexity core up
  to a finite set.

## Main results

* `Cslib.Complexity.mem_APT_iff_exists_mem_P_compl_mem_SPARSE`,
  `Cslib.Complexity.mem_APT_iff_exists_coSparse_P`, `Cslib.Complexity.compl_mem_APT`: structural
  characterizations and complement closure of `APT`.
* `Cslib.Complexity.IsPPrintable.mem_P`, `Cslib.Complexity.IsPPrintable.mem_SPARSE`,
  `Cslib.Complexity.IsPPrintable.mem_APT_of_subset`, `Cslib.Complexity.mem_APT_of_mem_TALLY`,
  `Cslib.Complexity.exists_mem_APT_notMem_P`: every decidable tally set is in `APT`, and
  `P ⊊ APT` is witnessed unconditionally in `EXP ∩ TALLY`.
* `Cslib.Complexity.notMem_APT_iff_exists_notMem_SPARSE_isPolyTimeCore`,
  `Cslib.Complexity.mem_APT_iff_forall_isPolyTimeCore_mem_SPARSE`: **core-density equivalence** —
  a decidable problem lies outside `APT` iff it has a non-sparse polynomial complexity core.
* `Cslib.Complexity.exists_mem_E_notMem_SPARSE_isComplexityCore_P_of_notMem_APT`: for decidable
  bit-string problems outside `APT`, there is an `E`-decidable non-sparse `P`-complexity core.
* `Cslib.Complexity.Paddable.not_isImmune_P`, `Cslib.Complexity.Paddable.mem_P_of_mem_APT`,
  `Cslib.Complexity.Paddable.exists_notMem_SPARSE_isPolyTimeCore`: paddable problems outside `P`
  lie outside `APT` and have non-sparse polynomial complexity cores (instantiated for `SAT`,
  `ThreeSAT`, and `TQBF`).
* `Cslib.Complexity.isMaximalCore_P_iff_exists_union_compl`,
  `Cslib.Complexity.Paddable.not_isMaximalCore_P`: characterization of maximal `P`-cores, and
  non-existence of maximal `P`-cores for paddable problems outside `P` (with a decoder, including
  `SAT`).

## References

* [N. Lynch, *On reducibility to complex or sparse sets*][Lynch1975]
* [P. Orponen, U. Schöning, *The density and complexity of polynomial cores for intractable
  sets*][OrponenSchoening1986]
-/

public section

open Turing Turing.MultiTapeTM Turing.MultiTapeTM.Universal Cslib.Logic.PL

namespace Cslib.Complexity

/-! ### Almost Polynomial Time (`APT`) -/

section APT

variable {α : Type} {enc : α ↪ List Bool} {A X S T : Set α}

/-- **Almost polynomial time (`APT`)**: problems decidable by a binary multi-tape Turing machine
with finitely many states that halts within a polynomially bounded number of steps on all but a
sparse set of instances. -/
def APT (enc : α ↪ List Bool) : Set (Set α) :=
  {A | ∃ (k : ℕ) (State : Type) (_ : Finite State) (tm : MultiTapeTM k Bool State),
    (∀ a, tm.Computes (enc a) [indicator A a]) ∧
    ∃ p : ℕ → ℕ, PolynomiallyBounded p ∧
      {x | ¬ (tm.runFrom (tm.initCfg (enc x)) (p (enc x).length)).Halted} ∈ SPARSE enc}

theorem mem_APT : A ∈ APT enc ↔
    ∃ (k : ℕ) (State : Type) (_ : Finite State) (tm : MultiTapeTM k Bool State),
      (∀ a, tm.Computes (enc a) [indicator A a]) ∧
      ∃ p : ℕ → ℕ, PolynomiallyBounded p ∧
        {x | ¬ (tm.runFrom (tm.initCfg (enc x)) (p (enc x).length)).Halted} ∈ SPARSE enc :=
  Iff.rfl

/-- **Every problem in `APT` is decidable.** -/
theorem isDecidable_of_mem_APT (hA : A ∈ APT enc) : IsDecidable A enc := by
  obtain ⟨k, State, _, tm, htm, -⟩ := hA
  exact isDecidable_iff_isComputable_indicator.mpr (isComputable_iff.mpr ⟨k, State, ‹_›, tm, htm⟩)

/-- **Every problem in `P` is in `APT`**: its polynomial-time decider has an empty slow set. -/
theorem P_subset_APT : P enc ⊆ APT enc := by
  intro A hA
  obtain ⟨t, _, ht, -, k, State, _, tm, htm⟩ := mem_P_iff_exists_decidableInTimeAndSpace.mp hA
  refine ⟨k, State, ‹_›, tm, fun a => (htm a).1, t, ht, ?_⟩
  exact mem_SPARSE_of_subset (fun x hx => hx ((htm x).runFrom_of_le le_rfl).1)
    Set.finite_empty.mem_SPARSE

private theorem exists_mem_P_compl_mem_SPARSE_of_mem_APT (hA : A ∈ APT enc) :
    ∃ B₁ B₀ : Set α, B₁ ∈ P enc ∧ B₀ ∈ P enc ∧ B₁ ⊆ A ∧ B₀ ⊆ Aᶜ ∧
      (B₁ ∪ B₀)ᶜ ∈ SPARSE enc := by
  classical
  obtain ⟨k, State, _, tm, htm, p, hp, hS⟩ := hA
  have := Fintype.ofFinite State
  let eS : State ↪ ℕ := (Fintype.equivFin State).toEmbedding.trans Fin.valEmbedding
  obtain ⟨c, d, hcd⟩ := polynomiallyBounded_iff_le.mp hp
  let B : Bool → Set α := fun b =>
    {a | runBool (desc eS eBit tm) (enc a) (c * ((enc a).length + 1) ^ d) = some b}
  have hBP (b : Bool) : B b ∈ P enc := by
    have he : ComputableInPolyTime (fun a : α => enc a) enc encBits := .of_eq fun _ => rfl
    exact ⟨fun a => decide (runBool (desc eS eBit tm) (enc a) (c * ((enc a).length + 1) ^ d) =
      some b), by fun_prop, fun _ => by simp [B]⟩
  have hBind {b : Bool} {a : α} (ha : a ∈ B b) : indicator A a = b := by
    have hu := runBool_eq_some_iff.mp ha
    rw [universal_desc, Prod.mk.injEq] at hu
    rw [(htm a).output_eq_of_halted (Option.isNone_iff_eq_none.mp hu.2), List.map_singleton,
      List.singleton_inj] at hu
    exact eBit.injective hu.1
  refine ⟨B true, B false, hBP true, hBP false,
    fun a ha => by simpa [indicator] using hBind ha,
    fun a ha => by simpa [indicator] using hBind ha, mem_SPARSE_of_subset ?_ hS⟩
  intro x hx hhaltp
  have hhalt : (tm.runFrom (tm.initCfg (enc x)) (c * ((enc x).length + 1) ^ d)).Halted :=
    runFrom_eq_of_halt tm _ (hcd _) hhaltp ▸ hhaltp
  have hmem : x ∈ B (indicator A x) := runBool_eq_some_iff.mpr <| by
    simpa only [universal_desc, (htm x).output_eq_of_halted hhalt,
      List.map_singleton, Prod.mk.injEq, true_and] using Option.isNone_iff_eq_none.mpr hhalt
  cases hb : indicator A x
  · exact hx (.inr (hb ▸ hmem))
  · exact hx (.inl (hb ▸ hmem))

private theorem mem_APT_of_exists_mem_P_compl_mem_SPARSE (hA : IsDecidable A enc)
    {B₁ B₀ : Set α} (hB₁ : B₁ ∈ P enc) (hB₀ : B₀ ∈ P enc) (h1 : B₁ ⊆ A) (h0 : B₀ ⊆ Aᶜ)
    (hS : (B₁ ∪ B₀)ᶜ ∈ SPARSE enc) : A ∈ APT enc := by
  obtain ⟨c₁, hc₁, hc₁B⟩ := mem_P.mp hB₁
  obtain ⟨c₀, hc₀, hc₀B⟩ := mem_P.mp hB₀
  have hcD : ComputableInPolyTime (fun x => c₁ x || c₀ x) enc encBool := by fun_prop
  obtain ⟨TD, _, hTD, -, hDO⟩ := hcD.exists_computableInO
  obtain ⟨T₁, _, hT₁, -, h1O⟩ := hc₁.exists_computableInO
  obtain ⟨tA, sA, hAc⟩ := hA
  have hAO : ComputableInOWithOutput (indicator A) enc encBool tA (fun a => tA a + sA a) :=
    .of_bounds hAc 1 (fun _ => by omega) (fun _ => by omega) fun a =>
      le_trans (hAc.length_le a) (by omega)
  have hite := hDO.ite h1O hAO
  have heq : (fun x => if (c₁ x || c₀ x) = true then c₁ x else indicator A x) = indicator A := by
    funext x
    split_ifs with h
    · rcases Bool.or_eq_true_iff.mp h with hx₁ | hx₀
      · rw [hx₁, (indicator_eq_true_iff.mpr (h1 ((hc₁B x).mpr hx₁))).symm]
      · have hxA : x ∉ A := h0 ((hc₀B x).mpr hx₀)
        have hx₁ : c₁ x = false := Bool.eq_false_iff.mpr fun ht => hxA (h1 ((hc₁B x).mpr ht))
        rw [hx₁, (indicator_eq_false_iff.mpr hxA).symm]
    · rfl
  rw [heq] at hite
  obtain ⟨k, ⟨k', State, _, tm, htm⟩, -⟩ := hite
  obtain ⟨a₁, d₁, hle₁⟩ := hTD.exists_le
  obtain ⟨a₂, d₂, hle₂⟩ := hT₁.exists_le
  have hp : PolynomiallyBounded fun n =>
      k * (a₁ * (n + 1) ^ d₁ + a₂ * (n + 1) ^ d₂ + n + 1) := by fun_prop
  refine ⟨k', State, ‹_›, tm, fun a => (htm a).1, _, hp, mem_SPARSE_of_subset ?_ hS⟩
  intro x hnot hx
  have hcond : (c₁ x || c₀ x) = true := by
    rcases hx with hx₁ | hx₀
    · simp [(hc₁B x).mp hx₁]
    · simp [(hc₀B x).mp hx₀]
  refine hnot ((htm x).runFrom_of_le ?_).1
  simp only [hcond, ↓reduceIte]
  have := hle₁ x
  have := hle₂ x
  exact Nat.mul_le_mul_left k (by omega)

/-- **Structural characterization of `APT`**: a problem is in `APT` iff it is decidable and
there exist polynomial-time subsets `B₁ ⊆ A` and `B₀ ⊆ Aᶜ` whose union is co-sparse. -/
theorem mem_APT_iff_exists_mem_P_compl_mem_SPARSE :
    A ∈ APT enc ↔ IsDecidable A enc ∧ ∃ B₁ B₀ : Set α, B₁ ∈ P enc ∧ B₀ ∈ P enc ∧
      B₁ ⊆ A ∧ B₀ ⊆ Aᶜ ∧ (B₁ ∪ B₀)ᶜ ∈ SPARSE enc :=
  ⟨fun h => ⟨isDecidable_of_mem_APT h, exists_mem_P_compl_mem_SPARSE_of_mem_APT h⟩,
    fun ⟨hA, _, _, hB₁, hB₀, h1, h0, hS⟩ =>
      mem_APT_of_exists_mem_P_compl_mem_SPARSE hA hB₁ hB₀ h1 h0 hS⟩

/-- **Co-sparse `P`-mask characterization of `APT`**: a problem is in `APT` iff it is decidable
and agrees with a problem in `P` on a co-sparse domain `D ∈ P`. -/
theorem mem_APT_iff_exists_coSparse_P :
    A ∈ APT enc ↔ IsDecidable A enc ∧ ∃ D ∈ P enc, Dᶜ ∈ SPARSE enc ∧ A ∩ D ∈ P enc := by
  rw [mem_APT_iff_exists_mem_P_compl_mem_SPARSE]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨B₁, B₀, hB₁, hB₀, h1, h0, hS⟩
    refine ⟨B₁ ∪ B₀, union_mem_P hB₁ hB₀, hS, ?_⟩
    have heq : A ∩ (B₁ ∪ B₀) = B₁ := by
      ext x
      constructor
      · rintro ⟨hxA, hx₁ | hx₀⟩
        · exact hx₁
        · exact absurd hxA (h0 hx₀)
      · exact fun hx₁ => ⟨h1 hx₁, .inl hx₁⟩
    rwa [heq]
  · rintro ⟨D, hD, hDc, hAD⟩
    refine ⟨A ∩ D, D \ (A ∩ D), hAD, diff_mem_P hD hAD, Set.inter_subset_left,
      fun x ⟨hxD, hxn⟩ hxA => hxn ⟨hxA, hxD⟩, ?_⟩
    have heq : (A ∩ D) ∪ (D \ (A ∩ D)) = D := Set.union_sdiff_cancel Set.inter_subset_right
    rwa [heq]

/-- **`APT` is closed under complement.** -/
theorem compl_mem_APT (hA : A ∈ APT enc) : Aᶜ ∈ APT enc := by
  obtain ⟨hdec, B₁, B₀, hB₁, hB₀, h1, h0, hS⟩ :=
    mem_APT_iff_exists_mem_P_compl_mem_SPARSE.mp hA
  refine mem_APT_iff_exists_mem_P_compl_mem_SPARSE.mpr ⟨hdec.compl, B₀, B₁, hB₀, hB₁, h0,
    by rwa [compl_compl], by rwa [Set.union_comm]⟩

/-- **Every polynomial complexity core of a problem in `APT` is sparse.** -/
theorem IsPolyTimeCore.mem_SPARSE_of_mem_APT (h : IsPolyTimeCore enc A X) (hA : A ∈ APT enc) :
    X ∈ SPARSE enc := by
  obtain ⟨k, State, _, tm, htm, p, hp, hS⟩ := hA
  have hfin : {x ∈ X | (tm.runFrom (tm.initCfg (enc x)) (p (enc x).length)).Halted}.Finite :=
    isPolyTimeCore_iff.mp h k State tm htm p hp
  refine mem_SPARSE_of_subset ?_ (union_mem_SPARSE hfin.mem_SPARSE hS)
  intro x hx
  by_cases hh : (tm.runFrom (tm.initCfg (enc x)) (p (enc x).length)).Halted
  · exact .inl ⟨hx, hh⟩
  · exact .inr hh

end APT

/-! ### `P`-printable sets, tally sets, and `P ⊊ APT` -/

section PPrintable

/-- A bit-string language `S` is **`P`-printable** when there is a polynomial-time function
`g : ℕ → List (List Bool)` (with `n` in unary) listing exactly the members of `S` of length at
most `n`. -/
def IsPPrintable (S : Set (List Bool)) : Prop :=
  ∃ g : ℕ → List (List Bool), ComputableInPolyTime g encUnary (encList encBits) ∧
    ∀ n w, w ∈ g n ↔ w ∈ S ∧ w.length ≤ n

theorem isPPrintable_iff {S : Set (List Bool)} :
    IsPPrintable S ↔
      ∃ g : ℕ → List (List Bool), ComputableInPolyTime g encUnary (encList encBits) ∧
        ∀ n w, w ∈ g n ↔ w ∈ S ∧ w.length ≤ n :=
  Iff.rfl

/-- **Every `P`-printable set is in `P`.** -/
theorem IsPPrintable.mem_P {S : Set (List Bool)} (hS : IsPPrintable S) : S ∈ P encBits := by
  obtain ⟨g, hg, hspec⟩ := hS
  refine ⟨fun w => decide (w ∈ g w.length), ?_, fun w => by simp [hspec]⟩
  have hgw : ComputableInPolyTime (fun w : List Bool => g w.length) encBits (encList encBits) :=
    hg.comp (by fun_prop)
  fun_prop

/-- **Every `P`-printable set is sparse.** -/
theorem IsPPrintable.mem_SPARSE {S : Set (List Bool)} (hS : IsPPrintable S) :
    S ∈ SPARSE encBits := by
  obtain ⟨g, hg, hspec⟩ := hS
  obtain ⟨p, hp, hlen⟩ := hg.polyBounded_length
  refine ⟨p, hp, fun n => ?_⟩
  have hsub : {w ∈ S | (encBits w).length ≤ n} ⊆ ((g n).toFinset : Set (List Bool)) := by
    intro w ⟨hwS, hwn⟩
    exact Finset.mem_coe.mpr (List.mem_toFinset.mpr ((hspec n w).mpr ⟨hwS, hwn⟩))
  calc {w ∈ S | (encBits w).length ≤ n}.encard
      ≤ (((g n).toFinset : Finset (List Bool)) : Set (List Bool)).encard :=
        Set.encard_le_encard hsub
    _ = ((g n).toFinset.card : ℕ∞) := Set.encard_coe_eq_coe_finsetCard _
    _ ≤ ((p n : ℕ) : ℕ∞) := Nat.cast_le.mpr <|
        (List.toFinset_card_le _).trans <| (length_le_length_encList encBits (g n)).trans <| by
          simpa [encUnary_apply] using hlen n

/-- **Every decidable subset of a `P`-printable set lies in `APT`.** -/
theorem IsPPrintable.mem_APT_of_subset {A S : Set (List Bool)} (hA : IsDecidable A encBits)
    (hS : IsPPrintable S) (hAS : A ⊆ S) : A ∈ APT encBits := by
  refine mem_APT_iff_exists_mem_P_compl_mem_SPARSE.mpr
    ⟨hA, ∅, Sᶜ, empty_mem_P, compl_mem_P hS.mem_P, Set.empty_subset A,
      Set.compl_subset_compl.mpr hAS, ?_⟩
  simpa only [Set.empty_union, compl_compl] using hS.mem_SPARSE

/-- **The language of all-`true` words is `P`-printable.** -/
theorem isPPrintable_allTrue : IsPPrintable {w : List Bool | ∀ b ∈ w, b = true} := by
  refine ⟨fun n => (List.range (n + 1)).map fun k => List.replicate k true, by fun_prop,
    fun n w => ?_⟩
  simp only [List.mem_map, List.mem_range, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨k, hk, rfl⟩
    exact ⟨fun b hb => List.eq_of_mem_replicate hb, by simp; omega⟩
  · rintro ⟨hall, hlen⟩
    exact ⟨w.length, by omega, (List.eq_replicate_iff.mpr ⟨rfl, hall⟩).symm⟩

/-- **Every decidable tally language lies in `APT`.** -/
theorem mem_APT_of_mem_TALLY {A : Set (List Bool)} (hA : IsDecidable A encBits)
    (hT : A ∈ TALLY) : A ∈ APT encBits :=
  isPPrintable_allTrue.mem_APT_of_subset hA hT

/-- **Strict separation `P ⊊ APT`**: there is a tally language in `EXP ∩ APT \ P` (hence a
decidable problem outside `P` all of whose polynomial complexity cores are sparse). -/
theorem exists_mem_APT_notMem_P :
    ∃ A : Set (List Bool), A ∈ EXP encBits ∧ A ∈ TALLY ∧ A ∈ APT encBits ∧ A ∉ P encBits := by
  open Ladner in
  let A : Set (List Bool) :=
    {w | (∀ b ∈ w, b = true) ∧
      runIndexed w.length w (clock w.length w.length) ≠ ([eBit true], true)}
  have hT : A ∈ TALLY := fun _ hw => hw.1
  have hEXP : A ∈ EXP encBits := by
    let Ψ : List Bool × ℕ → Bool := fun p =>
      p.1.all id &&
        !decide (runIndexed p.1.length p.1 (capPow (2 * p.1.length + 2) p.1.length (p.2 + 1)) =
          ([eBit true], true))
    have hΨ : ComputableInPolyTime Ψ (encProd encBits encUnary) encBool := by
      unfold Ψ; fun_prop
    have hL : ComputableInPolyTime (fun w : List Bool => (w.length + 2) * w.length)
        encBits encUnary := by fun_prop
    have hmem := setOf_mem_EXP_of_computableInPolyTime_pad hΨ hL
    have heq : A = {w | Ψ (w, 2 ^ ((w.length + 2) * w.length)) = true} := by
      ext w
      have hclk : clock w.length w.length ≤ 2 ^ ((w.length + 2) * w.length) := by
        calc clock w.length w.length
            = (2 * w.length + 2) ^ w.length := rfl
          _ ≤ (2 ^ (w.length + 2)) ^ w.length :=
              Nat.pow_le_pow_left (by
                rw [pow_succ, pow_succ]
                have := Nat.lt_two_pow_self (n := w.length)
                have := Nat.one_le_two_pow (n := w.length)
                omega) _
          _ = 2 ^ ((w.length + 2) * w.length) := (pow_mul 2 _ _).symm
      have hcap : capPow (2 * w.length + 2) w.length (2 ^ ((w.length + 2) * w.length) + 1) =
          clock w.length w.length :=
        Nat.min_eq_left (Nat.le_succ_of_le hclk)
      simp only [A, Ψ, Set.mem_ofPred_eq, hcap, Bool.and_eq_true, List.all_eq_true, id_eq,
        Bool.not_eq_true', decide_eq_false_iff_not]
    rwa [heq]
  have hAPT : A ∈ APT encBits := mem_APT_of_mem_TALLY (isDecidable_of_mem_EXP hEXP) hT
  refine ⟨A, hEXP, hT, hAPT, fun hP => ?_⟩
  obtain ⟨f, hf, e, -, hrun⟩ := Ladner.exists_index_of_mem_P hP 0
  let w : List Bool := List.replicate e true
  have hw_len : w.length = e := List.length_replicate
  have hall : ∀ b ∈ w, b = true := fun b hb => List.eq_of_mem_replicate hb
  have hspec := hf w
  have hsim := hrun w
  rw [hw_len] at hsim
  by_cases hmem : w ∈ A
  · have hft : f w = true := hspec.mp hmem
    rw [hft] at hsim
    exact hmem.2 (by rwa [hw_len])
  · have hff : f w = false := Bool.eq_false_iff.mpr fun ht => hmem (hspec.mpr ht)
    rw [hff] at hsim
    refine hmem ⟨hall, ?_⟩
    rw [hw_len, hsim]
    intro hEq
    have := eBit.injective (List.singleton_injective (Prod.mk.inj hEq).1)
    exact Bool.noConfusion this

end PPrintable

/-! ### Core density theorem (arbitrary encodings) -/

section CoreDensityGeneral

variable {α : Type} {enc : α ↪ List Bool} {A : Set α}

private theorem finite_setOf_length_le (S : Set α) (m : ℕ) :
    {a ∈ S | (enc a).length ≤ m}.Finite :=
  ((BitString.shortWords m).finite_toSet.preimage enc.injective.injOn).subset
    fun _ ha => Finset.mem_coe.mpr (BitString.mem_shortWords.mpr ha.2)

private theorem exists_exhaustion_P {α : Type} (enc : α ↪ List Bool) (A : Set α) :
    ∃ U₁ U₀ : ℕ → Set α,
      (∀ n, U₁ n ∈ P enc ∧ U₁ n ⊆ A) ∧
      (∀ n, U₀ n ∈ P enc ∧ U₀ n ⊆ Aᶜ) ∧
      (∀ B ∈ P enc, (B ⊆ A ∨ B ⊆ Aᶜ) → ∃ k, ∀ n > k, B ⊆ U₁ n ∪ U₀ n) := by
  classical
  obtain ⟨e, he⟩ := (countable_P enc).exists_eq_range ⟨∅, empty_mem_P⟩
  let g₁ : ℕ → Set α := fun i => if e i ⊆ A then e i else ∅
  let g₀ : ℕ → Set α := fun i => if e i ⊆ Aᶜ then e i else ∅
  let U₁ : ℕ → Set α := fun n => (Finset.range n).sup g₁
  let U₀ : ℕ → Set α := fun n => (Finset.range n).sup g₀
  have hU₁ (n : ℕ) : U₁ n ∈ P enc :=
    Finset.sup_mem (P enc) empty_mem_P (fun _ h1 _ h2 => union_mem_P h1 h2) _ _ fun i _ => by
      by_cases hsub : e i ⊆ A <;> simp [g₁, hsub, empty_mem_P, he ▸ Set.mem_range_self i]
  have hU₀ (n : ℕ) : U₀ n ∈ P enc :=
    Finset.sup_mem (P enc) empty_mem_P (fun _ h1 _ h2 => union_mem_P h1 h2) _ _ fun i _ => by
      by_cases hsub : e i ⊆ Aᶜ <;> simp [g₀, hsub, empty_mem_P, he ▸ Set.mem_range_self i]
  refine ⟨U₁, U₀, fun n => ⟨hU₁ n, Finset.sup_le fun i _ => by
        by_cases h : e i ⊆ A <;> simp [g₁, h]⟩,
    fun n => ⟨hU₀ n, Finset.sup_le fun i _ => by
        by_cases h : e i ⊆ Aᶜ <;> simp [g₀, h]⟩,
    fun B hB hBA => ?_⟩
  obtain ⟨k, rfl⟩ := he ▸ hB
  refine ⟨k, fun n hn x hx => ?_⟩
  rcases hBA with hsub | hsub
  · exact .inl (Finset.le_sup (f := g₁) (Finset.mem_range.mpr hn) (by simpa [g₁, hsub] using hx))
  · exact .inr (Finset.le_sup (f := g₀) (Finset.mem_range.mpr hn) (by simpa [g₀, hsub] using hx))

/-- **Core density (class-level, general encoding)**: if no pair of polynomial-time subsets
`B₁ ⊆ A` and `B₀ ⊆ Aᶜ` has co-sparse union, then `A` has a non-sparse complexity core for `P`. -/
theorem exists_notMem_SPARSE_isComplexityCore_P
    (h : ∀ B₁ B₀ : Set α, B₁ ∈ P enc → B₀ ∈ P enc → B₁ ⊆ A → B₀ ⊆ Aᶜ →
      (B₁ ∪ B₀)ᶜ ∉ SPARSE enc) :
    ∃ X : Set α, X ∉ SPARSE enc ∧ IsComplexityCore (P enc) A X := by
  classical
  obtain ⟨U₁, U₀, hU₁, hU₀, hcov⟩ := exists_exhaustion_P enc A
  have hstep (n : ℕ) : ∃ m : ℕ, ∃ F : Finset α, (F : Set α) ⊆ (U₁ n ∪ U₀ n)ᶜ ∧
      (∀ x ∈ F, (enc x).length ≤ m) ∧ n * (m + 1) ^ n < F.card := by
    have hns := h (U₁ n) (U₀ n) (hU₁ n).1 (hU₀ n).1 (hU₁ n).2 (hU₀ n).2
    have hnot : ¬ ∀ m, {a ∈ (U₁ n ∪ U₀ n)ᶜ | (enc a).length ≤ m}.encard ≤
        ((n * (m + 1) ^ n : ℕ) : ℕ∞) := fun hall =>
      hns ⟨fun m => n * (m + 1) ^ n, by fun_prop, hall⟩
    push Not at hnot
    obtain ⟨m, hm⟩ := hnot
    have hfin := finite_setOf_length_le (enc := enc) (U₁ n ∪ U₀ n)ᶜ m
    refine ⟨m, hfin.toFinset, fun x hx => (hfin.mem_toFinset.mp hx).1,
      fun x hx => (hfin.mem_toFinset.mp hx).2, ?_⟩
    rw [← hfin.coe_toFinset, Set.encard_coe_eq_coe_finsetCard] at hm
    exact Nat.cast_lt.mp hm
  choose m F hFsub hFlen hFcard using hstep
  refine ⟨⋃ n, (F n : Set α), ?_, ?_⟩
  · intro hsp
    obtain ⟨c, d, hcd⟩ := exists_card_le_of_mem_SPARSE hsp
    let n := max c d
    have hle := hcd (m n) (F n) fun x hx => ⟨Set.mem_iUnion.mpr ⟨n, hx⟩, hFlen n x hx⟩
    have hmono : c * (m n + 1) ^ d ≤ n * (m n + 1) ^ n :=
      Nat.mul_le_mul (le_max_left c d) (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right c d))
    exact absurd (hle.trans hmono) (not_le.mpr (hFcard n))
  · refine isComplexityCore_iff.mpr fun B hB hBA => ?_
    obtain ⟨k, hk⟩ := hcov B hB hBA
    refine ((Finset.range (k + 1)).finite_toSet.biUnion fun i _ => (F i).finite_toSet).subset ?_
    rintro x ⟨hxB, hxU⟩
    obtain ⟨n, hxn⟩ := Set.mem_iUnion.mp hxU
    refine Set.mem_biUnion (Finset.mem_range.mpr ?_) hxn
    by_contra hkn
    exact hFsub n hxn (hk n (not_lt.mp hkn) hxB)

/-- **Core density theorem** (independent native formulation): a decidable problem lies outside
`APT` exactly when it has a non-sparse polynomial complexity core. -/
theorem notMem_APT_iff_exists_notMem_SPARSE_isPolyTimeCore (hA : IsDecidable A enc) :
    A ∉ APT enc ↔ ∃ X : Set α, X ∉ SPARSE enc ∧ IsPolyTimeCore enc A X := by
  constructor
  · intro hnot
    obtain ⟨X, hXns, hcore⟩ := exists_notMem_SPARSE_isComplexityCore_P fun B₁ B₀ h1 h0 s1 s0 hS =>
      hnot (mem_APT_iff_exists_mem_P_compl_mem_SPARSE.mpr ⟨hA, B₁, B₀, h1, h0, s1, s0, hS⟩)
    exact ⟨X, hXns, hcore.isPolyTimeCore⟩
  · rintro ⟨X, hXns, hcore⟩ hAPT
    exact hXns (hcore.mem_SPARSE_of_mem_APT hAPT)

/-- **Dual core-density characterization of `APT`**: a decidable problem lies in `APT` iff every
one of its polynomial complexity cores is sparse. -/
theorem mem_APT_iff_forall_isPolyTimeCore_mem_SPARSE (hA : IsDecidable A enc) :
    A ∈ APT enc ↔ ∀ X : Set α, IsPolyTimeCore enc A X → X ∈ SPARSE enc := by
  rw [← not_iff_not, notMem_APT_iff_exists_notMem_SPARSE_isPolyTimeCore hA]
  push Not
  exact ⟨fun ⟨X, h1, h2⟩ => ⟨X, h2, h1⟩, fun ⟨X, h1, h2⟩ => ⟨X, h2, h1⟩⟩

end CoreDensityGeneral

/-! ### `E`-decidable non-sparse cores via delayed diagonalization -/

namespace DenseCore

open Ladner
open RecursiveCore (requirement requirement_mem_P exists_requirement_eq memReq memReq_iff
  computableInPolyTime_memReq)
open Cslib.ForMathlib.List (courseOfValues courseOfValues_eq length_courseOfValues)

private def reqTarget (A : Set (List Bool)) (q : ℕ) : Prop :=
  if q % 2 = 1 then requirement (q / 2) ⊆ A else requirement (q / 2) ⊆ Aᶜ

private def refuted (d : Desc) (q n : ℕ) : Bool :=
  (List.range n).any fun m =>
    memReq (q / 2) n (word m) && decide (runBool d (word m) n = some (!decide (q % 2 = 1)))

private def achieved (T : List Bool) (r : ℕ) : Bool :=
  (List.range T.length).any fun m =>
    decide (r * capPow (m + 1) r (T.length + 1) <
      (List.range T.length).countP fun j => T.getD j false && decide ((word j).length ≤ m))

private def level (T : List Bool) : ℕ :=
  ((List.range T.length).find? fun r => !achieved T r).getD T.length

private def stageBit (d : Desc) (T : List Bool) : Bool :=
  (List.range (level T)).all fun q =>
    refuted d q T.length || !memReq (q / 2) T.length (word T.length)

private def table (d : Desc) (n : ℕ) : List Bool := courseOfValues (stageBit d) n

private def selects (d : Desc) (n : ℕ) : Bool := stageBit d (table d n)

/-- **The `E`-decidable dense core**: all bit strings selected by their stage. -/
def selected (d : Desc) : Set (List Bool) := {w | selects d (index w) = true}

private theorem computableInPolyTime_refuted (d : Desc) :
    ComputableInPolyTime (fun p : ℕ × ℕ => refuted d p.1 p.2)
      (encProd encUnary encUnary) encBool := by
  have h2 := computableInPolyTime_memReq
  fun_prop [refuted]

private theorem computableInPolyTime_achieved :
    ComputableInPolyTime (fun p : List Bool × ℕ => achieved p.1 p.2)
      (encProd encBits encUnary) encBool := by
  fun_prop [achieved]

private theorem computableInPolyTime_level :
    ComputableInPolyTime level encBits encUnary := by
  have h := computableInPolyTime_achieved
  fun_prop [level]

private theorem computableInPolyTime_stageBit (d : Desc) :
    ComputableInPolyTime (stageBit d) encBits encBool := by
  have h1 := computableInPolyTime_level
  have h2 := computableInPolyTime_refuted d
  have h3 := computableInPolyTime_memReq
  fun_prop [stageBit]

private theorem computableInPolyTime_table (d : Desc) :
    ComputableInPolyTime (table d) encUnary encBits :=
  .bitsCourseOfValues (computableInPolyTime_stageBit d)

private theorem computableInPolyTime_selects (d : Desc) :
    ComputableInPolyTime (selects d) encUnary encBool := by
  have h1 := computableInPolyTime_stageBit d
  have h2 := computableInPolyTime_table d
  fun_prop [selects]

/-- **The dense core lies in `E`.** -/
theorem selected_mem_E (d : Desc) : selected d ∈ E encBits :=
  setOf_index_mem_E_of_computableInPolyTime (computableInPolyTime_selects d)

section Correctness

variable {d : Desc} {A : Set (List Bool)}

private theorem table_eq (n : ℕ) : table d n = (List.range n).map (selects d) :=
  courseOfValues_eq (stageBit d) n

private theorem length_table (n : ℕ) : (table d n).length = n :=
  length_courseOfValues (stageBit d) n

private theorem countSelected_eq (n m : ℕ) :
    ((List.range n).countP fun j => (table d n).getD j false && decide ((word j).length ≤ m)) =
      ((List.range n).filter fun j => selects d j && decide ((word j).length ≤ m)).length := by
  rw [List.countP_eq_length_filter]
  congr 1
  refine List.filter_congr fun j hj => ?_
  rw [table_eq, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range (List.mem_range.mp hj)]
  rfl

private theorem achieved_table_iff (n r : ℕ) :
    achieved (table d n) r = true ↔ ∃ m < n,
      r * (m + 1) ^ r <
        ((List.range n).filter fun j => selects d j && decide ((word j).length ≤ m)).length := by
  simp only [achieved, length_table, countSelected_eq, List.any_eq_true, List.mem_range,
    decide_eq_true_eq, capPow]
  refine exists_congr fun m => and_congr_right fun _ => ?_
  set cnt := ((List.range n).filter fun j => selects d j && decide ((word j).length ≤ m)).length
  have hcnt : cnt ≤ n := (List.length_filter_le _ _).trans (by simp)
  by_cases hpow : (m + 1) ^ r ≤ n + 1
  · rw [Nat.min_eq_left hpow]
  · rw [Nat.min_eq_right (le_of_not_ge hpow)]
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · simp
    · constructor <;> intro hlt
      · exact absurd hlt (not_lt.mpr (hcnt.trans ((Nat.le_succ n).trans
          (Nat.le_mul_of_pos_left _ hr))))
      · exact absurd hlt (not_lt.mpr (hcnt.trans ((Nat.le_succ n).trans
          ((le_of_not_ge hpow).trans (Nat.le_mul_of_pos_left _ hr)))))

private theorem level_le_of_not_achieved {T : List Bool} {R : ℕ} (hR : achieved T R = false) :
    level T ≤ R := by
  unfold level
  cases hf : (List.range T.length).find? (fun r => !achieved T r) with
  | none =>
    exact le_of_not_gt fun hlt => by
      simpa [hR] using List.find?_eq_none.mp hf R (List.mem_range.mpr hlt)
  | some r =>
    exact le_of_not_gt fun hlt => by
      simpa [hR] using (List.find?_range_eq_some.mp hf).2.2 R hlt

private theorem level_ge_of_forall_achieved {T : List Bool} {K : ℕ} (hK : K ≤ T.length)
    (hall : ∀ r < K, achieved T r = true) : K ≤ level T := by
  unfold level
  cases hf : (List.range T.length).find? (fun r => !achieved T r) with
  | none => simpa only [Option.getD_none] using hK
  | some r =>
    simp only [Option.getD_some]
    by_contra hlt
    have hsat := List.find?_some hf
    simp [hall r (not_le.mp hlt)] at hsat

private theorem exists_level_le_of_mem_SPARSE (hsp : selected d ∈ SPARSE encBits) :
    ∃ R : ℕ, ∀ n : ℕ, level (table d n) ≤ R := by
  obtain ⟨c, d₀, hcd⟩ := exists_card_le_of_mem_SPARSE hsp
  refine ⟨max c d₀, fun n => level_le_of_not_achieved ?_⟩
  rw [Bool.eq_false_iff, Ne, achieved_table_iff]
  rintro ⟨m, -, hlt⟩
  set L := (List.range n).filter fun j => selects d j && decide ((word j).length ≤ m)
  have hsub : ∀ w ∈ (L.map word).toFinset, w ∈ selected d ∧ (encBits w).length ≤ m := by
    intro w hw
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hw)
    obtain ⟨-, hs, hl⟩ := by simpa only [L, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq]
      using hj
    exact ⟨by simpa [selected] using hs, hl⟩
  have hcard : (L.map word).toFinset.card = L.length := by
    rw [List.toFinset_card_of_nodup ((List.nodup_range.filter _).map word_injective),
      List.length_map]
  have hle := hcard ▸ hcd m _ hsub
  have hmono : c * (m + 1) ^ d₀ ≤ max c d₀ * (m + 1) ^ max c d₀ :=
    Nat.mul_le_mul (le_max_left c d₀)
      (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right c d₀))
  omega

private theorem exists_ge_level_of_notMem_SPARSE (hns : selected d ∉ SPARSE encBits) (K : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, K ≤ level (table d n) := by
  classical
  have hach (r : ℕ) : ∃ N_r : ℕ, ∀ n ≥ N_r, achieved (table d n) r = true := by
    have hnot : ¬ ∀ m, {w ∈ selected d | (encBits w).length ≤ m}.encard ≤
        ((r * (m + 1) ^ r : ℕ) : ℕ∞) := fun hall =>
      hns ⟨fun m => r * (m + 1) ^ r, by fun_prop, hall⟩
    push Not at hnot
    obtain ⟨m, hm⟩ := hnot
    have hfin := finite_setOf_length_le (enc := encBits) (selected d) m
    rw [← hfin.coe_toFinset, Set.encard_coe_eq_coe_finsetCard] at hm
    have hcard : r * (m + 1) ^ r < hfin.toFinset.card := Nat.cast_lt.mp hm
    let I : Finset ℕ := hfin.toFinset.image index
    have hIcard : I.card = hfin.toFinset.card :=
      Finset.card_image_of_injective _ (Function.LeftInverse.injective word_index)
    refine ⟨max (m + 1) (I.sup (· + 1)), fun n hn => (achieved_table_iff n r).mpr ⟨m, ?_, ?_⟩⟩
    · exact Nat.lt_of_succ_le ((le_max_left _ _).trans hn)
    · have hsub : I.card ≤ ((List.range n).filter fun j =>
          selects d j && decide ((word j).length ≤ m)).length :=
        Finset.card_le_length_of_subset fun j hj => by
          obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hj
          obtain ⟨hws, hwl⟩ := hfin.mem_toFinset.mp hw
          have hjlt : index w < n :=
            Nat.lt_of_succ_le ((Finset.le_sup (f := (· + 1)) hj).trans
              ((le_max_right _ _).trans hn))
          simp only [List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
            word_index]
          exact ⟨hjlt, hws, hwl⟩
      omega
  choose N_r hNr using hach
  refine ⟨max K ((Finset.range K).sup N_r), fun n hn =>
    level_ge_of_forall_achieved (by rw [length_table]; exact (le_max_left _ _).trans hn)
      fun r hr => hNr r n ((Finset.le_sup (f := N_r) (Finset.mem_range.mpr hr)).trans
        ((le_max_right _ _).trans hn))⟩

private theorem selects_eq_true_iff {n : ℕ} : selects d n = true ↔
    ∀ q < level (table d n),
      refuted d q n = true ∨ memReq (q / 2) n (word n) = false := by
  simp only [selects, stageBit, length_table, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true']

private theorem isDecidable_of_runBool
    (hc : ∀ w, ∃ T, ∀ t, T ≤ t → runBool d w t = some (indicator A w)) :
    IsDecidable A encBits := by
  classical
  refine isDecidable_iff_isComputable_indicator.mpr
    (isComputable_of_first_unboundedSearch (g := fun w t => runBool d w t) (by fun_prop)
      fun w => ?_)
  obtain ⟨T, hT⟩ := hc w
  have hex : ∃ t, (runBool d w t).isSome := ⟨T, by simp [hT T le_rfl]⟩
  refine ⟨Nat.find hex, fun s hs => Option.not_isSome_iff_eq_none.mp (Nat.find_min hex hs), ?_⟩
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (Nat.find_spec hex)
  have hbind : b = indicator A w :=
    Option.some.inj ((runBool_mono (le_max_left _ T) hb).symm.trans
      (hT (max _ T) (le_max_right _ T)))
  simpa [hbind] using hb

private theorem not_reqTarget_of_refuted
    (hc : ∀ w, ∃ T, ∀ t, T ≤ t → runBool d w t = some (indicator A w)) {q n : ℕ}
    (h : refuted d q n = true) : ¬ reqTarget A q := by
  intro ht
  obtain ⟨m, -, hm⟩ := List.any_eq_true.mp h
  obtain ⟨hm₁, hm₂⟩ := Bool.and_eq_true_iff.mp hm
  have hwm : word m ∈ requirement (q / 2) := (memReq_iff.mp hm₁).2
  have hdec : (!decide (q % 2 = 1)) = indicator A (word m) := by
    obtain ⟨T, hT⟩ := hc (word m)
    exact Option.some.inj
      ((runBool_mono (le_max_left n T) (of_decide_eq_true hm₂)).symm.trans
        (hT (max n T) (le_max_right n T)))
  unfold reqTarget at ht
  by_cases hmod : q % 2 = 1
  · simp only [hmod, ↓reduceIte] at ht
    simp only [hmod, decide_true, Bool.not_true] at hdec
    exact indicator_eq_false_iff.mp hdec.symm (ht hwm)
  · simp only [hmod, ↓reduceIte] at ht
    simp only [hmod, decide_false, Bool.not_false] at hdec
    exact ht hwm (indicator_eq_true_iff.mp hdec.symm)

private theorem exists_refuted
    (hc : ∀ w, ∃ T, ∀ t, T ≤ t → runBool d w t = some (indicator A w)) {q : ℕ}
    (h : ¬ reqTarget A q) : ∃ N, ∀ n ≥ N, refuted d q n = true := by
  have hex : ∃ w ∈ requirement (q / 2), indicator A w = !decide (q % 2 = 1) := by
    unfold reqTarget at h
    split_ifs at h with hmod
    · obtain ⟨w, hw, hwA⟩ := Set.not_subset.mp h
      exact ⟨w, hw, by simp [hmod, indicator_eq_false_iff.mpr hwA]⟩
    · obtain ⟨w, hw, hwAc⟩ := Set.not_subset.mp h
      exact ⟨w, hw, by simp [hmod, indicator_eq_true_iff.mpr (not_not.mp hwAc)]⟩
  obtain ⟨w, hwB, hind⟩ := hex
  obtain ⟨T, hT⟩ := hc w
  refine ⟨T + index w + 1 + clock (q / 2) w.length, fun n hn => List.any_eq_true.mpr
    ⟨index w, List.mem_range.mpr (by omega), ?_⟩⟩
  rw [Bool.and_eq_true, word_index, memReq_iff]
  refine ⟨⟨by omega, hwB⟩, decide_eq_true ?_⟩
  simpa only [word_index, hind] using hT n (by omega)

/-- **When `A ∉ APT`, the delayed-diagonalization core is not sparse.** -/
theorem notMem_SPARSE_selected
    (hc : ∀ w, ∃ T, ∀ t, T ≤ t → runBool d w t = some (indicator A w))
    (hA : A ∉ APT encBits) : selected d ∉ SPARSE encBits := by
  classical
  intro hsp
  obtain ⟨R, hR⟩ := exists_level_le_of_mem_SPARSE hsp
  choose! Nr hNr using fun q (hq : ¬ reqTarget A q) => exists_refuted hc hq
  let N := (Finset.range R).sup Nr
  let B : Bool → Set (List Bool) := fun b =>
    ((Finset.range R).filter fun q => decide (q % 2 = 1) = b ∧ reqTarget A q).sup
      (requirement <| · / 2)
  have hBP (b : Bool) : B b ∈ P encBits :=
    Finset.sup_mem (P encBits) empty_mem_P (fun _ h1 _ h2 => union_mem_P h1 h2) _ _
      fun q _ => requirement_mem_P (q / 2)
  have hBsub (b : Bool) : B b ⊆ if b then A else Aᶜ := Finset.sup_le fun q hq => by
    obtain ⟨-, rfl, ht⟩ := Finset.mem_filter.mp hq
    by_cases hmod : q % 2 = 1 <;> simpa [reqTarget, hmod] using ht
  have hcover : (B true ∪ B false)ᶜ ⊆ selected d ∪ word '' {m | m < N} := fun w hw => by
    by_cases hlt : index w < N
    · exact .inr ⟨index w, hlt, word_index w⟩
    refine .inl (selects_eq_true_iff.mpr fun q hq => ?_)
    have hqR : q < R := hq.trans_le (hR (index w))
    by_cases ht : reqTarget A q
    · right
      rw [word_index, Bool.eq_false_iff, Ne, memReq_iff]
      rintro ⟨-, hwm⟩
      have hm : w ∈ B (decide (q % 2 = 1)) :=
        Finset.le_sup (f := (requirement <| · / 2))
          (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hqR, rfl, ht⟩) hwm
      cases hb : decide (q % 2 = 1)
      · exact hw (.inr (hb ▸ hm))
      · exact hw (.inl (hb ▸ hm))
    · exact .inl (hNr q ht (index w)
        ((Finset.le_sup (f := Nr) (Finset.mem_range.mpr hqR)).trans (not_lt.mp hlt)))
  exact hA (mem_APT_iff_exists_mem_P_compl_mem_SPARSE.mpr
    ⟨isDecidable_of_runBool hc, B true, B false, hBP true, hBP false, hBsub true, hBsub false,
      mem_SPARSE_of_subset hcover
        (union_mem_SPARSE hsp ((Set.finite_lt_nat N).image word).mem_SPARSE)⟩)

/-- **When `A ∉ APT`, the delayed-diagonalization set is a complexity core of `A` for `P`.** -/
theorem isComplexityCore_selected
    (hc : ∀ w, ∃ T, ∀ t, T ≤ t → runBool d w t = some (indicator A w))
    (hA : A ∉ APT encBits) : IsComplexityCore (P encBits) A (selected d) := by
  classical
  have hns := notMem_SPARSE_selected hc hA
  refine isComplexityCore_iff.mpr fun B hB hBA => ?_
  obtain ⟨e, -, rfl⟩ := exists_requirement_eq hB 0
  let q := if requirement e ⊆ A then 2 * e + 1 else 2 * e
  have hq_div : q / 2 = e := by dsimp only [q]; split_ifs <;> omega
  have hqt : reqTarget A q := by
    by_cases h1 : requirement e ⊆ A
    · have hqeq : q = 2 * e + 1 := by simp [q, h1]
      have hmod : q % 2 = 1 := by omega
      simpa [reqTarget, hmod, hq_div] using h1
    · have hqeq : q = 2 * e := by simp [q, h1]
      have hmod : q % 2 ≠ 1 := by omega
      simpa [reqTarget, hmod, hq_div] using hBA.resolve_left h1
  obtain ⟨N, hN⟩ := exists_ge_level_of_notMem_SPARSE hns (q + 1)
  have hclk : PolynomiallyBounded (clock e) := by unfold clock; fun_prop
  obtain ⟨L, hL⟩ := Filter.eventually_atTop.mp hclk.eventually_lt_two_pow
  refine ((List.finite_length_lt Bool L).union ((Set.finite_lt_nat N).image word)).subset
    fun w ⟨hwB, hwS⟩ => ?_
  by_contra hw
  simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_image, not_or, not_lt, not_exists,
    not_and] at hw
  have hNi : N ≤ index w := not_lt.mp fun h => hw.2 (index w) h (word_index w)
  have hq : q < level (table d (index w)) := Nat.lt_of_succ_le (hN (index w) hNi)
  rcases selects_eq_true_iff.mp hwS q hq with href | hmem
  · exact not_reqTarget_of_refuted hc href hqt
  · have hlt := hL w.length hw.1
    have hidx := word_index w ▸ two_pow_length_word_le (index w)
    rw [hq_div, word_index, Bool.eq_false_iff, Ne, memReq_iff] at hmem
    exact hmem ⟨by omega, hwB⟩

end Correctness

end DenseCore

/-- **`E`-decidable dense core**: every decidable bit-string problem outside `APT` has an
`E`-decidable non-sparse `P`-complexity core (which is in particular a polynomial complexity core
via `IsComplexityCore.isPolyTimeCore`). -/
theorem exists_mem_E_notMem_SPARSE_isComplexityCore_P_of_notMem_APT {A : Set (List Bool)}
    (hdec : IsDecidable A encBits) (hA : A ∉ APT encBits) :
    ∃ X ∈ E encBits, X ∉ SPARSE encBits ∧ IsComplexityCore (P encBits) A X := by
  obtain ⟨d, -, hc⟩ := (isDecidable_iff_isComputable_indicator.mp hdec).exists_runBool
  exact ⟨DenseCore.selected d, DenseCore.selected_mem_E d,
    DenseCore.notMem_SPARSE_selected hc hA,
    DenseCore.isComplexityCore_selected hc hA⟩

/-! ### Paddability, `APT`, and `TQBF` -/

section Paddability

variable {α : Type} {encA : α ↪ List Bool} {A : Set α}

/-- **A nonempty paddable problem has an infinite subset in `P`.** -/
theorem Paddable.exists_infinite_subset_mem_P (hA : Paddable encA A) (hne : A.Nonempty) :
    ∃ B ∈ P encA, B.Infinite ∧ B ⊆ A := by
  obtain ⟨pad, unpad, hpad, hunpad, hdec, hmem⟩ := hA
  obtain ⟨a₀, ha₀⟩ := hne
  let B : Set α := {x | pad a₀ (unpad x) = x}
  have hBP : B ∈ P encA := by
    have he : ComputableInPolyTime (fun x : α => encA x) encA encBits := .of_eq fun _ => rfl
    refine ⟨fun x => decide (encA (pad a₀ (unpad x)) = encA x), by polytime, fun x => ?_⟩
    simp [B, encA.injective.eq_iff]
  have hBinf : B.Infinite :=
    Set.infinite_of_injective_forall_mem (f := pad a₀)
      (fun y₁ y₂ h => by rw [← hdec a₀ y₁, h, hdec a₀ y₂])
      fun y => by simp [B, hdec]
  have hBsub : B ⊆ A := fun x hx => by
    rw [← hx, hmem]
    exact ha₀
  exact ⟨B, hBP, hBinf, hBsub⟩

/-- **A paddable problem is not `P`-immune.** -/
theorem Paddable.not_isImmune_P (hA : Paddable encA A) :
    ¬ IsImmune (P encA) A := by
  intro himm
  obtain ⟨B, hBP, hBinf, hBsub⟩ := hA.exists_infinite_subset_mem_P himm.infinite.nonempty
  exact hBinf ((isImmune_iff.mp himm).2 B hBP hBsub)

private theorem exists_pad_mem_union_of_mem_SPARSE
    {pad : α → List Bool → α} {unpad : α → List Bool}
    (hpad : ComputableInPolyTime (fun p : α × List Bool => pad p.1 p.2)
      (encProd encA encBits) encA)
    (hdec : ∀ a y, unpad (pad a y) = y) {S : Set α} (hS : Sᶜ ∈ SPARSE encA) :
    ∃ c₁ d₁ c₂ d₂ N₀ : ℕ, ∀ a : α, N₀ ≤ (encA a).length →
      ∃ j < c₂ * (c₁ * (3 * (encA a).length + 2) ^ d₁ + 1) ^ d₂ + 1,
        pad a (encNat j) ∈ S := by
  classical
  obtain ⟨c₁, d₁, hlen⟩ := hpad.polyBounded_length.exists_le
  obtain ⟨c₂, d₂, hcard⟩ := exists_card_le_of_mem_SPARSE hS
  let L : ℕ → ℕ := fun n => c₁ * (3 * n + 2) ^ d₁
  let M : ℕ → ℕ := fun n => c₂ * (L n + 1) ^ d₂ + 1
  have hMpoly : PolynomiallyBounded M := by unfold M L; fun_prop
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hMpoly.eventually_lt_two_pow
  refine ⟨c₁, d₁, c₂, d₂, N₀, fun a haN => ?_⟩
  set n := (encA a).length
  by_contra hnone
  push Not at hnone
  let F : Finset α := (Finset.range (M n)).image fun j => pad a (encNat j)
  have hinj : Function.Injective fun j : ℕ => pad a (encNat j) := fun j₁ j₂ h => by
    dsimp only at h
    exact encNat.injective (by rw [← hdec a (encNat j₁), h, hdec a (encNat j₂)])
  have hFcard : F.card = M n := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
  have hFsub : ∀ x ∈ F, x ∈ Sᶜ ∧ (encA x).length ≤ L n := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
    have hjlt : j < M n := Finset.mem_range.mp hj
    have hnatlen : (encNat j).length ≤ n := by
      rw [encNat_apply, Nat.size_eq_bits_len]
      exact Nat.size_le.mpr (hjlt.trans (hN₀ n haN))
    have hplen : (encProd encA encBits (a, encNat j)).length + 1 ≤ 3 * n + 2 := by enc_len
    exact ⟨hnone j hjlt, (hlen (a, encNat j)).trans
      (Nat.mul_le_mul_left c₁ (Nat.pow_le_pow_left hplen d₁))⟩
  have hle := hcard (L n) F hFsub
  dsimp only [M] at hFcard
  omega

private theorem Paddable.mem_P_of_exists_mem_P_compl_mem_SPARSE (hA : Paddable encA A)
    {B₁ B₀ : Set α} (hB₁ : B₁ ∈ P encA) (h1 : B₁ ⊆ A) (h0 : B₀ ⊆ Aᶜ)
    (hS : (B₁ ∪ B₀)ᶜ ∈ SPARSE encA) : A ∈ P encA := by
  obtain ⟨pad, unpad, hpad, -, hdec, hmem⟩ := hA
  obtain ⟨f₁, hf₁, hf₁B⟩ := mem_P.mp hB₁
  obtain ⟨c₁, d₁, c₂, d₂, N₀, hex⟩ :=
    exists_pad_mem_union_of_mem_SPARSE (encA := encA) hpad hdec hS
  let M : ℕ → ℕ := fun n => c₂ * (c₁ * (3 * n + 2) ^ d₁ + 1) ^ d₂ + 1
  let A' : Set α :=
    {a | (List.range (M (encA a).length)).any (fun j => f₁ (pad a (encNat j))) = true}
  have hA'P : A' ∈ P encA := by
    have he : ComputableInPolyTime (fun j : ℕ => encNat j) encNat encBits := .of_eq fun _ => rfl
    have hMcomp : ComputableInPolyTime (fun a : α => M (encA a).length) encA encUnary := by
      unfold M; polytime
    have hstep : ComputableInPolyTime
        (fun p : α × ℕ => f₁ (pad p.1 (encNat p.2))) (encProd encA encUnary) encBool := by
      polytime
    exact ⟨fun a => (List.range (M (encA a).length)).any fun j => f₁ (pad a (encNat j)),
      by polytime, fun _ => Iff.rfl⟩
  have hagree (a : α) (haN : N₀ ≤ (encA a).length) : a ∈ A ↔ a ∈ A' := by
    simp only [A', Set.mem_ofPred_eq, List.any_eq_true, List.mem_range]
    constructor
    · intro haA
      obtain ⟨j, hj, hmemB⟩ := hex a haN
      rcases hmemB with hB1 | hB0
      · exact ⟨j, hj, (hf₁B _).mp hB1⟩
      · exact absurd ((hmem a (encNat j)).mpr haA) (h0 hB0)
    · rintro ⟨j, -, hjf⟩
      exact (hmem a (encNat j)).mp (h1 ((hf₁B _).mpr hjf))
  have hfin : {a : α | (encA a).length < N₀}.Finite :=
    (finite_setOf_length_le (enc := encA) Set.univ N₀).subset fun _ ha => ⟨trivial, ha.le⟩
  have hdiff1 : (A \ A').Finite := hfin.subset fun a ⟨ha1, ha2⟩ =>
    lt_of_not_ge fun hge => ha2 ((hagree a hge).mp ha1)
  have hdiff2 : (A' \ A).Finite := hfin.subset fun a ⟨ha1, ha2⟩ =>
    lt_of_not_ge fun hge => ha2 ((hagree a hge).mpr ha1)
  have heq : A = (A' \ (A' \ A)) ∪ (A \ A') := by
    ext a; by_cases h1 : a ∈ A <;> by_cases h2 : a ∈ A' <;> simp [h1, h2]
  rw [heq]
  exact union_mem_P (diff_mem_P hA'P hdiff2.mem_P) hdiff1.mem_P

/-- **Paddable sets in `APT` are already in `P`.** -/
theorem Paddable.mem_P_of_mem_APT (hA : Paddable encA A) (hAPT : A ∈ APT encA) : A ∈ P encA := by
  obtain ⟨-, B₁, B₀, hB₁, -, h1, h0, hS⟩ := mem_APT_iff_exists_mem_P_compl_mem_SPARSE.mp hAPT
  exact hA.mem_P_of_exists_mem_P_compl_mem_SPARSE hB₁ h1 h0 hS

/-- **Every paddable problem outside `P` has a non-sparse polynomial complexity core.** -/
theorem Paddable.exists_notMem_SPARSE_isPolyTimeCore (hA : Paddable encA A) (hnotP : A ∉ P encA) :
    ∃ X : Set α, X ∉ SPARSE encA ∧ IsPolyTimeCore encA A X := by
  obtain ⟨X, hns, hcore⟩ := exists_notMem_SPARSE_isComplexityCore_P fun B₁ B₀ h1 _ s1 s0 hS =>
    hnotP (hA.mem_P_of_exists_mem_P_compl_mem_SPARSE h1 s1 s0 hS)
  exact ⟨X, hns, hcore.isPolyTimeCore⟩

/-- **Under `P ≠ NP`, `SAT` has a non-sparse polynomial complexity core.** -/
theorem SAT.exists_notMem_SPARSE_isPolyTimeCore_of_P_ne_NP (hne : P encBits ≠ NP encBits) :
    ∃ X : Set (CNF ℕ), X ∉ SPARSE encCNF ∧ IsPolyTimeCore encCNF SAT X :=
  SAT_paddable.exists_notMem_SPARSE_isPolyTimeCore fun hSAT =>
    hne (P_subset_NP.antisymm fun B hB => (CookLevin.SAT_npComplete.2 encBits B hB).mem_P hSAT)

/-- **Under `P ≠ NP`, `ThreeSAT` has a non-sparse polynomial complexity core.** -/
theorem ThreeSAT.exists_notMem_SPARSE_isPolyTimeCore_of_P_ne_NP (hne : P encBits ≠ NP encBits) :
    ∃ X : Set (CNF ℕ), X ∉ SPARSE encCNF ∧ IsPolyTimeCore encCNF ThreeSAT X :=
  ThreeSAT_paddable.exists_notMem_SPARSE_isPolyTimeCore fun h3SAT =>
    hne (P_subset_NP.antisymm fun B hB => (ThreeSAT_npComplete.2 encBits B hB).mem_P h3SAT)

/-- **Under `P ≠ PSPACE`, `TQBF` has a non-sparse polynomial complexity core.** -/
theorem TQBF.exists_notMem_SPARSE_isPolyTimeCore_of_P_ne_PSPACE
    (hne : P encBits ≠ PSPACE encBits) :
    ∃ X : Set (QBF ℕ), X ∉ SPARSE encQBF ∧ IsPolyTimeCore encQBF TQBF X :=
  TQBF_paddable.exists_notMem_SPARSE_isPolyTimeCore fun hT =>
    hne (P_subset_PSPACE.antisymm fun B hB => (TQBF_pspaceHard encBits B hB).mem_P hT)

end Paddability

/-! ### Maximal complexity cores -/

section MaximalCores

section PolyMaximalCores

variable {α : Type*} {C : Set (Set α)} {A X : Set α}

/-- `X` is a **maximal complexity core** of `A` for `C` when `X` is a complexity core of `A` for
`C` and every complexity core `Y` of `A` for `C` is covered by `X` up to a finite set. -/
def IsMaximalCore (C : Set (Set α)) (A X : Set α) : Prop :=
  IsComplexityCore C A X ∧ ∀ Y : Set α, IsComplexityCore C A Y → (Y \ X).Finite

theorem isMaximalCore_iff :
    IsMaximalCore C A X ↔ IsComplexityCore C A X ∧ ∀ Y, IsComplexityCore C A Y → (Y \ X).Finite :=
  Iff.rfl

/-- For a `C`-bi-immune problem, `Set.univ` is a maximal `C`-core. -/
theorem IsBiImmune.isMaximalCore_univ (h : IsBiImmune C A) : IsMaximalCore C A Set.univ :=
  ⟨(isBiImmune_iff_isComplexityCore_univ.mp h).2.2,
    fun _ _ => by simpa only [Set.sdiff_univ] using Set.finite_empty⟩

end PolyMaximalCores

variable {α : Type} {enc : α ↪ List Bool} {A X : Set α}

/-- For a problem in `P`, every finite set (in particular `∅`) is a maximal `P`-core. -/
theorem isMaximalCore_P_iff_of_mem_P (hA : A ∈ P enc) :
    IsMaximalCore (P enc) A X ↔ X.Finite := by
  refine ⟨fun h => h.1.finite_of_mem hA (compl_mem_P hA), fun hX =>
    ⟨isComplexityCore_of_finite hX, fun Y hY =>
      (hY.finite_of_mem hA (compl_mem_P hA)).subset Set.sdiff_subset⟩⟩

/-- **Characterization of maximal `P`-cores**: `X` is a maximal complexity core of `A` for `P` iff
`X` is a `P`-core of `A` and its complement is covered by polynomial-time subsets `B₁ ⊆ A` and
`B₀ ⊆ Aᶜ`. -/
theorem isMaximalCore_P_iff_exists_union_compl :
    IsMaximalCore (P enc) A X ↔ IsComplexityCore (P enc) A X ∧
      ∃ B₁ B₀ : Set α, B₁ ∈ P enc ∧ B₀ ∈ P enc ∧ B₁ ⊆ A ∧ B₀ ⊆ Aᶜ ∧ Xᶜ ⊆ B₁ ∪ B₀ := by
  classical
  constructor
  · rintro ⟨hcore, hmax⟩
    refine ⟨hcore, ?_⟩
    by_contra hnone
    push Not at hnone
    have hinf : ∀ B₁ B₀ : Set α, B₁ ∈ P enc → B₀ ∈ P enc → B₁ ⊆ A → B₀ ⊆ Aᶜ →
        (Xᶜ \ (B₁ ∪ B₀)).Infinite := fun B₁ B₀ h1 h0 s1 s0 hfin => by
      have hF₁ : ((Xᶜ \ (B₁ ∪ B₀)) ∩ A).Finite := hfin.subset Set.inter_subset_left
      have hF₀ : ((Xᶜ \ (B₁ ∪ B₀)) ∩ Aᶜ).Finite := hfin.subset Set.inter_subset_left
      refine hnone (B₁ ∪ ((Xᶜ \ (B₁ ∪ B₀)) ∩ A)) (B₀ ∪ ((Xᶜ \ (B₁ ∪ B₀)) ∩ Aᶜ))
        (union_mem_P h1 hF₁.mem_P) (union_mem_P h0 hF₀.mem_P)
        (Set.union_subset s1 Set.inter_subset_right)
        (Set.union_subset s0 Set.inter_subset_right) fun x hx => ?_
      by_cases hB : x ∈ B₁ ∪ B₀
      · exact hB.elim (fun h => .inl (.inl h)) (fun h => .inr (.inl h))
      · by_cases hxA : x ∈ A
        · exact .inl (.inr ⟨⟨hx, hB⟩, hxA⟩)
        · exact .inr (.inr ⟨⟨hx, hB⟩, hxA⟩)
    obtain ⟨U₁, U₀, hU₁, hU₀, hcov⟩ := exists_exhaustion_P enc A
    choose x hx using fun n =>
      (hinf (U₁ n) (U₀ n) (hU₁ n).1 (hU₀ n).1 (hU₁ n).2 (hU₀ n).2).nonempty
    have hYcore : IsComplexityCore (P enc) A (Set.range x) := by
      refine isComplexityCore_iff.mpr fun B hB hBA => ?_
      obtain ⟨k, hk⟩ := hcov B hB hBA
      refine ((Finset.range (k + 1)).finite_toSet.image x).subset fun _ ⟨hxB, n, hn⟩ =>
        ⟨n, Finset.mem_range.mpr (by_contra fun hkn =>
          (hx n).2 (hk n (not_lt.mp hkn) (hn ▸ hxB))), hn⟩
    have hYinf : (Set.range x).Infinite := fun hfin' => by
      obtain ⟨k₁, hk₁⟩ := hcov _ (hfin'.subset Set.inter_subset_left).mem_P
        (.inl Set.inter_subset_right)
      obtain ⟨k₀, hk₀⟩ := hcov _ (hfin'.subset Set.inter_subset_left).mem_P
        (.inr Set.inter_subset_right)
      let n := max k₁ k₀ + 1
      by_cases hxA : x n ∈ A
      · exact (hx n).2 (hk₁ n (by omega) ⟨Set.mem_range_self n, hxA⟩)
      · exact (hx n).2 (hk₀ n (by omega) ⟨Set.mem_range_self n, hxA⟩)
    have hYdiff : Set.range x \ X = Set.range x :=
      Set.ext fun y => ⟨fun h => h.1, fun hy => ⟨hy, fun hyX => by
        obtain ⟨n, rfl⟩ := hy
        exact (hx n).1 hyX⟩⟩
    exact hYinf (hYdiff ▸ hmax (Set.range x) hYcore)
  · rintro ⟨hcore, B₁, B₀, hB₁, hB₀, h1, h0, hcov⟩
    refine ⟨hcore, fun Y hY =>
      ((isComplexityCore_iff.mp hY B₁ hB₁ (.inl h1)).union
        (isComplexityCore_iff.mp hY B₀ hB₀ (.inr h0))).subset ?_⟩
    rintro y ⟨hyY, hyX⟩
    exact (hcov hyX).elim (fun h => .inl ⟨h, hyY⟩) (fun h => .inr ⟨h, hyY⟩)

private theorem paddable_prod_univ (encA : α ↪ List Bool) (A : Set α) :
    Paddable (encProd encA encBits) (A ×ˢ (Set.univ : Set (List Bool))) := by
  refine ⟨fun p y => (p.1, delimit p.2 ++ y), fun p => dropDelimited p.2, by polytime, by polytime,
    fun p y => by simp [dropDelimited_delimit_append], fun p y => by simp⟩

private theorem exists_cylinder_ray_hit {e : α ≃ α × List Bool}
    (he : ComputableInPolyTime e enc (encProd enc encBits))
    (heA : ∀ z, z ∈ A ↔ e z ∈ A ×ˢ (Set.univ : Set (List Bool)))
    {B₁ B₀ : Set α} (hcore : IsComplexityCore (P enc) A X) (hcov : Xᶜ ⊆ B₁ ∪ B₀)
    (N : ℕ) (a : α) : ∃ k : ℕ, e.symm (a, List.replicate (N + k) false) ∈ B₁ ∪ B₀ := by
  let ray : Set α := {z | (e z).1 = a ∧ ∀ b ∈ (e z).2, b = false}
  have hrayP : ray ∈ P enc := by
    have he' : ComputableInPolyTime (fun z : α => enc z) enc encBits := .of_eq fun _ => rfl
    refine ⟨fun z => decide (enc (e z).1 = enc a) && (e z).2.all fun b => !b,
      by polytime, fun z => ?_⟩
    simp [ray, enc.injective.eq_iff]
  have hray_side : ray ⊆ A ∨ ray ⊆ Aᶜ := by
    by_cases ha : a ∈ A
    · exact .inl fun z hz => (heA z).mpr ⟨hz.1 ▸ ha, trivial⟩
    · exact .inr fun z hz => mt (heA z).mp (by simp [hz.1, ha])
  have hrayX : (ray ∩ X).Finite := isComplexityCore_iff.mp hcore ray hrayP hray_side
  by_contra hnone
  push Not at hnone
  refine (Set.infinite_range_of_injective (f := fun k => e.symm (a, List.replicate (N + k) false))
    fun k₁ k₂ h => by
      have := congrArg (fun p : α × List Bool => p.2.length) (e.symm.injective h)
      simp at this; omega) (hrayX.subset ?_)
  rintro _ ⟨k, rfl⟩
  refine ⟨⟨by simp, fun b hb => ?_⟩, ?_⟩
  · simp only [Equiv.apply_symm_apply] at hb
    exact List.eq_of_mem_replicate hb
  · by_contra hx
    exact hnone k (hcov hx)

/-- **Paddable problems outside `P` (over a decodable encoding) have no maximal `P`-core.** -/
theorem Paddable.not_isMaximalCore_P (hA : Paddable enc A) (DA : Decoder enc) (hnotP : A ∉ P enc)
    (X : Set α) : ¬ IsMaximalCore (P enc) A X := by
  intro hmax
  obtain ⟨hcore, B₁, B₀, hB₁, hB₀, h1, h0, hcov⟩ :=
    isMaximalCore_P_iff_exists_union_compl.mp hmax
  obtain ⟨e, ⟨he, hsymm⟩, heA⟩ :=
    hA.polyTimeIsomorphic (paddable_prod_univ enc A) DA (DA.pair .bits)
      ⟨fun a => (a, []), by polytime, fun a => by simp⟩
      ⟨Prod.fst, by polytime, fun p => by simp⟩
  let step : α → α := fun z => e.symm ((e z).1, false :: (e z).2)
  have hstep : ComputableInPolyTime step enc enc := by unfold step; polytime
  have hstep_mem (z : α) : step z ∈ A ↔ z ∈ A := by
    rw [heA, Equiv.apply_symm_apply, Set.mem_prod]
    simpa [Set.mem_prod] using (heA z).symm
  have hE₁ : (step ⁻¹' B₁) ∈ P enc :=
    PolyTimeReducible.mem_P ⟨step, hstep, fun _ => Iff.rfl⟩ hB₁
  have hE₀ : (step ⁻¹' B₀) ∈ P enc :=
    PolyTimeReducible.mem_P ⟨step, hstep, fun _ => Iff.rfl⟩ hB₀
  have hF : ((step ⁻¹' B₁ ∪ step ⁻¹' B₀) ∩ X).Finite := by
    rw [Set.union_inter_distrib_right]
    exact (isComplexityCore_iff.mp hcore _ hE₁ (.inl fun z hz => (hstep_mem z).mp (h1 hz))).union
      (isComplexityCore_iff.mp hcore _ hE₀ (.inr fun z hz => mt (hstep_mem z).mpr (h0 hz)))
  let N : ℕ := hF.toFinset.sup (fun z => (e z).2.length) + 1
  have hback : ∀ z : α, N ≤ (e z).2.length → step z ∈ B₁ ∪ B₀ → z ∈ B₁ ∪ B₀ := by
    intro z hz hsz
    by_contra hzn
    have hzX : z ∈ X := by by_contra hzx; exact hzn (hcov hzx)
    have hle := Finset.le_sup (f := fun z => (e z).2.length) (hF.mem_toFinset.mpr ⟨hsz, hzX⟩)
    omega
  have hhit (a : α) : e.symm (a, List.replicate N false) ∈ B₁ ∪ B₀ := by
    obtain ⟨k, hk⟩ := exists_cylinder_ray_hit he heA hcore hcov N a
    induction k with
    | zero => simpa using hk
    | succ k ih =>
      refine ih (hback _ (by simp) ?_)
      have hrep : step (e.symm (a, List.replicate (N + k) false)) =
          e.symm (a, List.replicate (N + (k + 1)) false) := by
        simp only [step, Equiv.apply_symm_apply, Nat.add_succ, List.replicate_succ]
      rwa [hrep]
  refine hnotP ?_
  have hf : ComputableInPolyTime (fun a : α => e.symm (a, List.replicate N false)) enc enc :=
    hsymm.comp (ComputableInPolyTime.id'.prod (ComputableInPolyTime.const _))
  refine PolyTimeReducible.mem_P ⟨_, hf, fun a => ?_⟩ hB₁
  have hm : e.symm (a, List.replicate N false) ∈ A ↔ a ∈ A := by
    rw [heA, Equiv.apply_symm_apply]; simp
  exact ⟨fun ha => (hhit a).resolve_right fun hB0 => h0 hB0 (hm.mpr ha),
    fun hB1 => hm.mp (h1 hB1)⟩

/-- **Under `P ≠ NP`, `SAT` has no maximal `P`-core.** -/
theorem SAT.not_exists_isMaximalCore_of_P_ne_NP (hne : P encBits ≠ NP encBits) :
    ¬ ∃ X : Set (CNF ℕ), IsMaximalCore (P encCNF) SAT X := by
  rintro ⟨X, hX⟩
  exact SAT_paddable.not_isMaximalCore_P cnfDecoder
    (fun hSAT => hne (P_subset_NP.antisymm fun B hB =>
      (CookLevin.SAT_npComplete.2 encBits B hB).mem_P hSAT)) X hX

end MaximalCores

private example :
    (∅ : Set (List Bool)) ∈ APT encBits ∧
    (Set.univ : Set (List Bool)) ∈ APT encBits ∧
    IsMaximalCore (P encBits) (∅ : Set (List Bool)) ∅ ∧
    IsMaximalCore (P encBits) BiImmune.language Set.univ ∧
    ¬ IsImmune (P encQBF) TQBF :=
  ⟨P_subset_APT empty_mem_P, P_subset_APT univ_mem_P,
    (isMaximalCore_P_iff_of_mem_P empty_mem_P).mpr Set.finite_empty,
    BiImmune.isBiImmune_language.isMaximalCore_univ, TQBF_paddable.not_isImmune_P⟩

end Cslib.Complexity
