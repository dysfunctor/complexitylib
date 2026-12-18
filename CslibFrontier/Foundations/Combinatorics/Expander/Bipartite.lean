/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import Mathlib.Basic.Real.Basic
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Data.Fintype.BigOperators

/-!
# Vertex expansion of bipartite graphs

A bipartite graph between left vertices `ι` and right vertices `κ` is a decidable relation
`G : ι → κ → Prop`, with the neighbourhoods `Finset.bipartiteAbove` / `Finset.bipartiteBelow` and
the double-counting lemmas of Mathlib. A set `S` of left vertices has *neighbours* `N(S)`
(`Cslib.Bipartite.neighbors`) and *unique neighbours* `U(S)`
(`Cslib.Bipartite.uniqueNeighbors`), the right vertices adjacent to exactly one vertex of `S`
[GuruswamiRudraSudan2025, Definitions 11.2.1 and 11.3.3]. The graph is a *vertex expander* for
sets of size at most `k` with factor `α` (`Cslib.Bipartite.IsVertexExpander`) when every such `S`
has `α |S| ≤ |N(S)|`; this is the `(n, m, c, γ, α)` bipartite expander of
[GuruswamiRudraSudan2025, Definition 11.2.2] with `k = γ n`, except that we only require left
degrees *at most* `c` (`Cslib.Bipartite.IsLeftBounded`) rather than exactly `c`.

The *unique-neighbour lemma* (`Cslib.Bipartite.IsVertexExpander.le_card_uniqueNeighbors`): if left
degrees are at most `c`, then `(2 α - c) |S| ≤ |U(S)|` for `|S| ≤ k`. For a lossless expander
`α = c (1 - ε)` this is `|U(S)| ≥ c (1 - 2 ε) |S|` [GuruswamiRudraSudan2025, Lemma 11.3.4]
[GuruswamiSharma2010, Lemma 3]. It drives the distance and decoding analysis of expander codes
[SipserSpielman1996] in `CslibFrontier.Foundations.Data.Code.ExpanderCode`.

## Main definitions

* `Cslib.Bipartite.neighbors`, `Cslib.Bipartite.uniqueNeighbors`: neighbours and unique neighbours.
* `Cslib.Bipartite.IsLeftBounded`, `Cslib.Bipartite.IsBiregular`: degree conditions.
* `Cslib.Bipartite.IsVertexExpander`: vertex expansion of small left sets.
* `Cslib.Bipartite.badMaps`: degree-`deg` bipartite maps sending some `s`-subset of `Fin L` into
  some `t`-subset of `Fin R`.

## Main results

* `Cslib.Bipartite.two_mul_card_neighbors_le`: `2 |N(S)| ≤ |U(S)| + c |S|`.
* `Cslib.Bipartite.IsVertexExpander.le_card_uniqueNeighbors`: the unique-neighbour lemma.
* `Cslib.Bipartite.IsBiregular.card_mul_eq`: `n c = m d` for a `(c, d)`-biregular graph.
* `Cslib.Bipartite.card_badMaps_le`: union bound `#(badMaps L R deg s t) ≤ L.choose s * R.choose t *
  (t ^ (deg * s) * R ^ (deg * (L - s)))` for probabilistic existence of bipartite expanders and
  concentrators.

## References

* [V. Guruswami, A. Rudra, M. Sudan, *Essential Coding Theory*][GuruswamiRudraSudan2025], §11.2–11.3
* [V. Guruswami, A. Sharma, *Expander codes and their decoding*][GuruswamiSharma2010]
* [M. Sipser, D. A. Spielman, *Expander codes*][SipserSpielman1996]
-/

@[expose] public section

namespace Cslib.Bipartite

open Finset

variable {ι κ : Type*} [Fintype κ] (G : ι → κ → Prop) [∀ i j, Decidable (G i j)]

/-- The neighbours `N(S)` of a set `S` of left vertices: the right vertices adjacent to some vertex
of `S`. -/
def neighbors (S : Finset ι) : Finset κ :=
  {j | ∃ i ∈ S, G i j}

/-- The unique neighbours `U(S)` of a set `S` of left vertices: the right vertices adjacent to
exactly one vertex of `S` [GuruswamiRudraSudan2025, Definition 11.3.3]. -/
def uniqueNeighbors (S : Finset ι) : Finset κ :=
  {j | #(S.bipartiteBelow G j) = 1}

/-- Every left vertex has at most `c` neighbours. -/
def IsLeftBounded (c : ℕ) : Prop :=
  ∀ i, #(univ.bipartiteAbove G i) ≤ c

/-- The graph is `(c, d)`-biregular: every left vertex has exactly `c` neighbours and every right
vertex exactly `d`. -/
def IsBiregular [Fintype ι] (c d : ℕ) : Prop :=
  (∀ i, #(univ.bipartiteAbove G i) = c) ∧ ∀ j, #(univ.bipartiteBelow G j) = d

/-- **Vertex expansion** [GuruswamiRudraSudan2025, Definition 11.2.2]: every set `S` of at most `k`
left vertices has at least `α |S|` neighbours. -/
def IsVertexExpander (k : ℕ) (α : ℝ) : Prop :=
  ∀ S : Finset ι, #S ≤ k → α * #S ≤ #(neighbors G S)

variable {G}

@[simp] theorem mem_neighbors {S : Finset ι} {j : κ} : j ∈ neighbors G S ↔ ∃ i ∈ S, G i j := by
  simp [neighbors]

theorem mem_uniqueNeighbors {S : Finset ι} {j : κ} :
    j ∈ uniqueNeighbors G S ↔ #(S.bipartiteBelow G j) = 1 := by
  simp [uniqueNeighbors]

/-- A right vertex is a unique neighbour of `S` exactly when it is adjacent to a unique vertex of
`S`. -/
theorem mem_uniqueNeighbors_iff {S : Finset ι} {j : κ} :
    j ∈ uniqueNeighbors G S ↔ ∃ i ∈ S, G i j ∧ ∀ i' ∈ S, G i' j → i' = i := by
  rw [mem_uniqueNeighbors, card_eq_one]
  constructor
  · rintro ⟨i, hi⟩
    have hmem : i ∈ S.bipartiteBelow G j := hi ▸ mem_singleton_self i
    rw [mem_bipartiteBelow] at hmem
    refine ⟨i, hmem.1, hmem.2, fun i' hi' hij => ?_⟩
    have : i' ∈ S.bipartiteBelow G j := (mem_bipartiteBelow G).2 ⟨hi', hij⟩
    rwa [hi, mem_singleton] at this
  · rintro ⟨i, hi, hij, huniq⟩
    refine ⟨i, eq_singleton_iff_unique_mem.2
      ⟨(mem_bipartiteBelow G).2 ⟨hi, hij⟩, fun i' hi' => ?_⟩⟩
    rw [mem_bipartiteBelow] at hi'
    exact huniq i' hi'.1 hi'.2

/-- A unique neighbour of `S'` whose unique neighbour lies in a subset `S ⊆ S'` is a unique
neighbour of `S`. -/
theorem mem_uniqueNeighbors_of_subset {S S' : Finset ι} {i : ι} {j : κ} (hS : S ⊆ S')
    (hi : i ∈ S) (hij : G i j) (huniq : ∀ i' ∈ S', G i' j → i' = i) :
    j ∈ uniqueNeighbors G S :=
  mem_uniqueNeighbors_iff.2 ⟨i, hi, hij, fun i' hi' => huniq i' (hS hi')⟩

/-- The unique neighbours of a union lie in the union of the unique neighbours. -/
theorem uniqueNeighbors_union_subset [DecidableEq ι] [DecidableEq κ] (S₁ S₂ : Finset ι) :
    uniqueNeighbors G (S₁ ∪ S₂) ⊆ uniqueNeighbors G S₁ ∪ uniqueNeighbors G S₂ := by
  intro j hj
  obtain ⟨i, hi, hij, huniq⟩ := mem_uniqueNeighbors_iff.1 hj
  rcases mem_union.1 hi with hi | hi
  · exact mem_union_left _ (mem_uniqueNeighbors_of_subset subset_union_left hi hij huniq)
  · exact mem_union_right _ (mem_uniqueNeighbors_of_subset subset_union_right hi hij huniq)

@[simp] theorem neighbors_empty : neighbors G (∅ : Finset ι) = ∅ := by
  ext j
  simp

@[simp] theorem uniqueNeighbors_empty : uniqueNeighbors G (∅ : Finset ι) = ∅ := by
  ext j
  simp [mem_uniqueNeighbors_iff]

/-- Unique neighbours are neighbours. -/
theorem uniqueNeighbors_subset_neighbors (S : Finset ι) : uniqueNeighbors G S ⊆ neighbors G S := by
  intro j hj
  obtain ⟨i, hi⟩ := card_eq_one.1 (mem_uniqueNeighbors.1 hj)
  have : i ∈ S.bipartiteBelow G j := hi ▸ mem_singleton_self i
  rw [mem_bipartiteBelow] at this
  exact mem_neighbors.2 ⟨i, this⟩

/-- A `(c, d)`-biregular graph has left degrees at most `c`. -/
theorem IsBiregular.isLeftBounded [Fintype ι] {c d : ℕ} (hG : IsBiregular G c d) :
    IsLeftBounded G c :=
  fun i => (hG.1 i).le

/-- If left degrees are at most `c`, a set `S` has at most `c |S|` neighbours. -/
theorem card_neighbors_le {c : ℕ} (hG : IsLeftBounded G c) (S : Finset ι) :
    #(neighbors G S) ≤ c * #S := by
  classical
  have : neighbors G S ⊆ S.biUnion fun i => univ.bipartiteAbove G i := by
    intro j hj
    obtain ⟨i, hi, hij⟩ := mem_neighbors.1 hj
    exact mem_biUnion.2 ⟨i, hi, (mem_bipartiteAbove G).2 ⟨mem_univ _, hij⟩⟩
  exact (card_le_card this).trans <| by
    simpa only [mul_comm] using card_biUnion_le_card_mul S _ c fun i _ => hG i

/-- The edges leaving `S`, counted at their right endpoints in `N(S)`: at most `c |S|`. -/
theorem sum_card_bipartiteBelow_neighbors_le {c : ℕ} (hG : IsLeftBounded G c) (S : Finset ι) :
    ∑ j ∈ neighbors G S, #(S.bipartiteBelow G j) ≤ c * #S := by
  rw [← sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow, mul_comm, ← smul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun i hi => (card_le_card fun j hj => ?_).trans (hG i)
  rw [mem_bipartiteAbove] at hj ⊢
  exact ⟨mem_univ _, hj.2⟩

/-- Double counting the edges between `S` and `N(S)`: a neighbour that is not unique receives at
least two edges, so `2 |N(S)| ≤ |U(S)| + c |S|`. -/
theorem two_mul_card_neighbors_le {c : ℕ} (hG : IsLeftBounded G c) (S : Finset ι) :
    2 * #(neighbors G S) ≤ #(uniqueNeighbors G S) + c * #S := by
  have hU : #(uniqueNeighbors G S) =
      ∑ j ∈ neighbors G S, if #(S.bipartiteBelow G j) = 1 then 1 else 0 := by
    rw [sum_boole, Nat.cast_id]
    congr 1
    ext j
    rw [mem_filter, mem_uniqueNeighbors]
    exact ⟨fun h => ⟨uniqueNeighbors_subset_neighbors (G := G) S (mem_uniqueNeighbors.2 h), h⟩,
      fun h => h.2⟩
  have hle : ∀ j ∈ neighbors G S,
      2 ≤ #(S.bipartiteBelow G j) + if #(S.bipartiteBelow G j) = 1 then 1 else 0 := by
    intro j hj
    obtain ⟨i, hi, hij⟩ := mem_neighbors.1 hj
    have hpos : 0 < #(S.bipartiteBelow G j) :=
      card_pos.2 ⟨i, (mem_bipartiteBelow G).2 ⟨hi, hij⟩⟩
    split_ifs with hu <;> omega
  calc 2 * #(neighbors G S) = ∑ j ∈ neighbors G S, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ j ∈ neighbors G S,
        (#(S.bipartiteBelow G j) + if #(S.bipartiteBelow G j) = 1 then 1 else 0) :=
      sum_le_sum hle
    _ = ∑ j ∈ neighbors G S, #(S.bipartiteBelow G j) + #(uniqueNeighbors G S) := by
      rw [sum_add_distrib, hU]
    _ ≤ #(uniqueNeighbors G S) + c * #S := by
      have := sum_card_bipartiteBelow_neighbors_le hG S
      omega

/-- **The unique-neighbour lemma** [GuruswamiRudraSudan2025, Lemma 11.3.4]
[GuruswamiSharma2010, Lemma 3]. If left degrees are at most `c` and sets of at most `k` left
vertices expand by `α`, then every such set `S` has at least `(2 α - c) |S|` unique neighbours.
With `α = c (1 - ε)` this is the source's `|U(S)| ≥ c (1 - 2 ε) |S|`; the source assumes
`c`-left-regularity, which we weaken to left degrees at most `c`. -/
theorem IsVertexExpander.le_card_uniqueNeighbors {c k : ℕ} {α : ℝ} (hG : IsLeftBounded G c)
    (hE : IsVertexExpander G k α) {S : Finset ι} (hS : #S ≤ k) :
    (2 * α - c) * #S ≤ #(uniqueNeighbors G S) := by
  have h1 := hE S hS
  cast_nlinarith [two_mul_card_neighbors_le hG S]

/-- A `(c, d)`-biregular graph with `n` left and `m` right vertices has `n c = m d` edges. -/
theorem IsBiregular.card_mul_eq [Fintype ι] {c d : ℕ} (hG : IsBiregular G c d) :
    Fintype.card ι * c = Fintype.card κ * d :=
  card_mul_eq_card_mul G (fun i _ => hG.1 i) fun j _ => hG.2 j

end Cslib.Bipartite

end

public section

namespace Cslib.Bipartite

open Finset

private noncomputable def mapsInto (L R deg : ℕ) (S : Finset (Fin L)) (T : Finset (Fin R)) :
    Finset (Fin L → Fin deg → Fin R) :=
  open Classical in
  univ.filter fun f => ∀ u ∈ S, ∀ j : Fin deg, f u j ∈ T

private theorem card_mapsInto {L R deg : ℕ} (S : Finset (Fin L)) (T : Finset (Fin R)) :
    #(mapsInto L R deg S T) = #T ^ (deg * #S) * R ^ (deg * (L - #S)) := by
  classical
  let eqv : { f // f ∈ mapsInto L R deg S T } ≃
      ((∀ _ : { u // u ∈ S }, Fin deg → { v // v ∈ T }) ×
        (∀ _ : { u // u ∉ S }, Fin deg → Fin R)) :=
    { toFun := fun ⟨f, hf⟩ =>
        (fun u j => ⟨f u.val j, (mem_filter.1 hf).2 u.val u.property j⟩,
          fun u j => f u.val j)
      invFun := fun p =>
        ⟨fun u j => if h : u ∈ S then (p.1 ⟨u, h⟩ j).val else p.2 ⟨u, h⟩ j,
          mem_filter.2 ⟨mem_univ _, fun u hu j => by
            simp only [hu, ↓reduceDIte]
            exact (p.1 ⟨u, hu⟩ j).property⟩⟩
      left_inv := fun ⟨f, _⟩ => by
        ext u j
        by_cases hu : u ∈ S <;> simp [hu]
      right_inv := fun ⟨p₁, p₂⟩ => by
        ext u j <;> simp [u.property] }
  have hcard := Fintype.card_congr eqv
  rw [Fintype.card_coe (mapsInto L R deg S T)] at hcard
  rw [hcard, Fintype.card_prod]
  simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_subtype]
  have hflt {n : ℕ} (A : Finset (Fin n)) : (univ.filter fun u : Fin n => u ∈ A) = A := by
    ext u
    simp only [mem_filter, mem_univ, true_and]
  have hcompl : #(univ.filter fun u : Fin L => u ∉ S) = L - #S := by
    have := card_filter_add_card_filter_not (s := univ) (p := fun u : Fin L => u ∈ S)
    simp only [card_univ, Fintype.card_fin, hflt S] at this
    omega
  rw [hcompl, hflt S, hflt T, ← pow_mul, ← pow_mul]

/-- The set of degree-`deg` bipartite maps `Fin L → Fin deg → Fin R` sending every neighbour of
some `s`-element subset of `Fin L` into some `t`-element subset of `Fin R`. -/
noncomputable def badMaps (L R deg s t : ℕ) : Finset (Fin L → Fin deg → Fin R) :=
  open Classical in
  (univ.powersetCard s ×ˢ univ.powersetCard t).biUnion fun p => mapsInto L R deg p.1 p.2

theorem mem_badMaps {L R deg s t : ℕ} {f : Fin L → Fin deg → Fin R} :
    f ∈ badMaps L R deg s t ↔
      ∃ S : Finset (Fin L), #S = s ∧ ∃ T : Finset (Fin R), #T = t ∧
        ∀ u ∈ S, ∀ j : Fin deg, f u j ∈ T := by
  classical
  simp only [badMaps, mapsInto, mem_biUnion, mem_product, mem_powersetCard, subset_univ,
    true_and, mem_filter, mem_univ, Prod.exists]
  exact ⟨fun ⟨S, T, ⟨hS, hT⟩, hf⟩ => ⟨S, hS, T, hT, hf⟩,
    fun ⟨S, hS, T, hT, hf⟩ => ⟨S, T, ⟨hS, hT⟩, hf⟩⟩

/-- Union bound on the number of degree-`deg` bipartite maps collapsing some `s`-subset of `Fin L`
into some `t`-subset of `Fin R`. -/
theorem card_badMaps_le (L R deg s t : ℕ) :
    #(badMaps L R deg s t) ≤ L.choose s * R.choose t * (t ^ (deg * s) * R ^ (deg * (L - s))) := by
  classical
  calc #(badMaps L R deg s t)
      ≤ ∑ p ∈ univ.powersetCard s ×ˢ univ.powersetCard t, #(mapsInto L R deg p.1 p.2) :=
        card_biUnion_le
    _ = ∑ _p ∈ univ.powersetCard s ×ˢ univ.powersetCard t,
          t ^ (deg * s) * R ^ (deg * (L - s)) := by
        refine sum_congr rfl fun p hp => ?_
        obtain ⟨hp1, hp2⟩ := mem_product.1 hp
        rw [card_mapsInto p.1 p.2, (mem_powersetCard.1 hp1).2, (mem_powersetCard.1 hp2).2]
    _ = #(univ.powersetCard s ×ˢ univ.powersetCard t) * (t ^ (deg * s) * R ^ (deg * (L - s))) := by
        rw [sum_const, smul_eq_mul]
    _ = L.choose s * R.choose t * (t ^ (deg * s) * R ^ (deg * (L - s))) := by
        rw [card_product, card_powersetCard, card_powersetCard, card_univ, card_univ,
          Fintype.card_fin, Fintype.card_fin]

/-- If the union bound on maps taking some `s`-set into a `t`-set beats the sample
space size, some degree-`deg` map takes every set of size at least `s` to more than
`t` neighbours. -/
theorem exists_bipartite_expander (L R deg s t : ℕ) (ht : t < R)
    (hineq : Nat.choose L s * Nat.choose R t * t ^ (deg * s) < R ^ (deg * s)) :
    ∃ f : Fin L → Fin deg → Fin R,
      ∀ S : Finset (Fin L), s ≤ S.card →
        t < (S.biUnion fun x => Finset.univ.image (f x)).card := by
  classical
  by_cases hs : s ≤ L
  case neg => exact ⟨fun _ _ => ⟨t, ht⟩, fun S hS => False.elim
      (hs (hS.trans (by simpa using card_le_univ S)))⟩
  let Ω := Fin L → Fin deg → Fin R
  have hRpos : 0 < R := by omega
  have hallBad_card :
      (badMaps L R deg s t).card < (Finset.univ : Finset Ω).card := by
    have h1 := card_badMaps_le L R deg s t
    have h2 : L.choose s * R.choose t * (t ^ (deg * s) * R ^ (deg * (L - s))) <
        R ^ (deg * s) * R ^ (deg * (L - s)) := by
      rw [← mul_assoc]
      exact Nat.mul_lt_mul_of_pos_right hineq (pow_pos hRpos _)
    have h3 : R ^ (deg * s) * R ^ (deg * (L - s)) = (Finset.univ : Finset Ω).card := by
      have hcardΩ : (Finset.univ : Finset Ω).card = R ^ (deg * L) := by simp [Ω, ← pow_mul]
      rw [hcardΩ, ← pow_add, ← mul_add, show s + (L - s) = L by omega]
    exact h1.trans_lt (h2.trans_eq h3)
  obtain ⟨f, _, hf_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hallBad_card
  refine ⟨f, fun S hSc => ?_⟩
  by_contra hlt
  obtain ⟨S', hS'sub, hS'card⟩ := Finset.exists_subset_card_eq hSc
  have hle_S' : (S'.biUnion fun x => Finset.univ.image (f x)).card ≤ t :=
    (Finset.card_le_card (Finset.biUnion_subset_biUnion_of_subset_left _ hS'sub)).trans (by omega)
  obtain ⟨T, hTsub, hTcard⟩ :=
    Finset.exists_superset_card_eq hle_S' (by simp [Fintype.card_fin]; omega)
  exact hf_not (mem_badMaps.2 ⟨S', hS'card, T, hTcard, fun x hx b =>
    hTsub (Finset.mem_biUnion.2 ⟨x, hx, Finset.mem_image.2 ⟨b, Finset.mem_univ _, rfl⟩⟩)⟩)

end Cslib.Bipartite
