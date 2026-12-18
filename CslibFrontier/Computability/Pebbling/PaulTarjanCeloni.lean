/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Pebbling.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import CslibFrontier.Computability.Pebbling.Map
import CslibFrontier.Foundations.Combinatorics.Expander.Bipartite
import CslibFrontier.Foundations.Data.Nat.BigOperators
import CslibFrontier.Foundations.Data.Nat.Factorial
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Paul–Tarjan–Celoni tight `Ω(N / log₂ N)` black-pebbling lower bound

For every `k ≥ 8`, this module constructs a finite bounded-in-degree directed acyclic graph
`ptcSinkDAG k` on `N_k` vertices (`2 ^ (k + 8) ≤ N_k < 488 * k * 2 ^ k`) with maximum in-degree
at most `2` whose distinguished target vertex `ptcSink k` has no-sliding black pebbling price at
least `2 ^ (k - 8) > N_k / (124928 * log₂ N_k)` ([PaulTarjanCeloni1977]). Together with the
matching Hopcroft–Paul–Valiant upper bound `blackPebblingPrice G w ≤ 28 * N / log₂ N`
(`Cslib.Pebbling.blackPebblingPrice_hopcroftPaulValiant_fanInTwo`, [HopcroftPaulValiant1977]), this
establishes tightness of the `Θ(N / log₂ N)` black-pebbling bound for bounded-in-degree DAGs.

The construction builds:
1. **Self-contained linear-size in-degree-`≤ 2` superconcentrators (`≤ 108 * m` vertices):**
   probabilistic `(m, ⌊3 * m / 4⌋)`-concentrators of out-degree `12` ([Pinsker1973]) combined
   with Valiant's recursive superconcentrator construction ([Valiant1976]) and explicit binary
   fan-in trees (`1`-based heap binarization). All superconcentrator and binarization helpers are
   kept `private` to this module.
2. **Recursive Paul–Tarjan–Celoni DAG family `H(k)` and distinguished-target `ptcSinkDAG k`:**
   a base family `H(8)` (`65,536` vertices, with `256` inputs and `256` outputs), followed
   recursively by two disjoint copies of `H(k - 1)` connected via an intermediate Valiant
   superconcentrator `SC₁₂` from the outputs of the first copy to the inputs of the second,
   with degree-`16` bipartite `(m, 2m)`-expander fan-in trees (`E_in,1`, `E_in,2`) on the
   inputs and degree-`8` bipartite `(2m, m)`-expander fan-in trees (`E_out,1`, `E_out,2`) on
   the outputs, and capped for `k ≥ 8` by a `2 ^ k - 1`-vertex binary target tree (`ptcSinkDAG k`,
   giving `ptcSize 8 = 65791`).
3. **Zero-escape-clause interval-placement induction:**
   using this module's parameter choice `(14/256, 3/256, 42/256, 1/256)` (implementing the
   inductive method of [PaulTarjanCeloni1977]; cf. the textbook exposition in [Savage1998]), every
   trace on `H(k)` starting with `≤ 3 * 2 ^ (k - 8)` pebbles and placing `≥ 14 * 2 ^ (k - 8)`
   outputs admits a subinterval continuously holding `≥ 2 ^ (k - 8)` pebbles while placing
   `≥ 42 * 2 ^ (k - 8)` inputs (with the base concentration bound holding up to
   `6 * 2 ^ (k - 8)` initial pebbles).

## Scope

* All pebbling bounds use Nordström's no-sliding `BlackStep` model (`Cslib.Pebbling.BlackStep`,
  [Nordstrom2015Survey]). Under the sliding convention of [Savage1998], prices differ by at most
  `1`, so the asymptotic `Ω(N / log₂ N)` bound transfers immediately.
* `ptcSinkDAG k` proves the `Ω(N / log₂ N)` black pebbling lower bound along the infinite family
  of sizes `N_k = ptcSize k` (`k ≥ 8`) at the distinguished target vertex `ptcSink k` (root of the
  binary tree capping `H(k)`'s `2 ^ k` outputs), without padding with isolated vertices to every
  integer `n` or asserting uniqueness of sinks in `ptcSinkDAG k`.
* `ptcSinkDAG k` bounds maximum in-degree `≤ 2` without bounding out-degree to `2` (matching
  [Nordstrom2015Survey] and `HopcroftPaulValiant.lean`, whereas [Savage1998] §10.7 p. 482 defines
  `G(n, d)` with both in-degree and out-degree bounded).
* The superconcentrator layer is **non-explicit** (probabilistic concentrator choice from
  [Pinsker1973]) and all superconcentrator/binarization helpers are kept strictly `private` here to
  avoid overlapping any standalone explicit superconcentrator library work; `ptcSize 8 = 65791`
  is exact and independent of the choice of superconcentrators.

## Main definitions

* `Cslib.Pebbling.ptcSize`: vertex count of `ptcSinkDAG k` (`1` for `k < 8`;
  `(ptcData (k - 8)).nV + (2 ^ k - 1)` for `k ≥ 8`).
* `Cslib.Pebbling.ptcSinkDAG`: finite acyclic directed graph on `Fin (ptcSize k)` of in-degree
  at most `2`.
* `Cslib.Pebbling.ptcSink`: distinguished target vertex of `ptcSinkDAG k`.

## Main results

* `Cslib.Pebbling.ptcSize_eq_one_of_lt`, `Cslib.Pebbling.ptcSize_eight_eq`,
  `Cslib.Pebbling.two_pow_add_eight_le_ptcSize`, `Cslib.Pebbling.ptcSize_lt`: exact boundary
  values and `Θ(k · 2 ^ k)` size bounds for `ptcSize k`.
* `Cslib.Pebbling.wellFounded_ptcSinkDAG`, `Cslib.Pebbling.ncard_pred_ptcSinkDAG_le_two`:
  acyclicity and maximum in-degree `≤ 2` of `ptcSinkDAG k`.
* `Cslib.Pebbling.ptcSink_blackPebblingPrice_ge`: `2 ^ (k - 8) ≤ blackPebblingPrice (ptcSinkDAG k)
  (ptcSink k)` for `k ≥ 8`.
* `Cslib.Pebbling.ptcSink_blackPebblingPrice_gt`:
  `(ptcSize k : ℝ) / (124928 * Real.logb 2 (ptcSize k)) < blackPebblingPrice (ptcSinkDAG k)
  (ptcSink k)` for `k ≥ 8`.
* `Cslib.Pebbling.exists_ptcSink_blackPebblingPrice_gt`: arbitrarily large bounded-in-degree DAGs
  witnessing the `Ω(N / log₂ N)` black pebbling lower bound.

## References

* [J. Hopcroft, W. Paul, L. Valiant, *On time versus space*][HopcroftPaulValiant1977].
* [J. Nordström, *New wine into old wineskins*][Nordstrom2015Survey], Definition 1.1,
  Proposition 2.5, and Section 7 (p. 51: remark on Paul–Tarjan–Celoni, Definition 7.2, and
  Proposition 7.3; p. 52: Figure 15).
* [W. J. Paul, R. E. Tarjan, J. R. Celoni,
  *Space bounds for a game on graphs*][PaulTarjanCeloni1977].
* [M. S. Pinsker, *On the complexity of a concentrator*][Pinsker1973].
* [J. E. Savage, *Models of Computation: Exploring the Power of Computing*][Savage1998],
  Section 10.7 (p. 482) and Section 10.8 (Definition 10.8.1, Lemma 10.8.1, Lemma 10.8.3, and
  Theorem 10.8.1, pp. 484–488).
* [L. G. Valiant, *Graph-theoretic properties in computational complexity*][Valiant1976].
-/

public section

namespace Cslib.Pebbling

/-! ### 1. General binary fan-in tree binarization and avoiding paths -/

private inductive AvoidingPath {V : Type*} (G : Digraph V) (U : Finset V) : V → V → Prop where
  | here {u : V} (hu : u ∉ U) : AvoidingPath G U u u
  | step {u v w : V} (hu : u ∉ U) (huv : G.Adj u v) (hp : AvoidingPath G U v w) :
      AvoidingPath G U u w

private theorem AvoidingPath.trans {V : Type*} {G : Digraph V} {U : Finset V} {u v w : V}
    (h1 : AvoidingPath G U u v) (h2 : AvoidingPath G U v w) : AvoidingPath G U u w := by
  induction h1 with
  | here _ => exact h2
  | step hu huv _ ih => exact .step hu huv (ih h2)

private theorem AvoidingPath.source_notMem {V : Type*} {G : Digraph V} {U : Finset V}
    {u v : V} (hp : AvoidingPath G U u v) : u ∉ U := by
  cases hp <;> assumption

private theorem AvoidingPath.target_notMem {V : Type*} {G : Digraph V} {U : Finset V}
    {u v : V} (hp : AvoidingPath G U u v) : v ∉ U := by
  induction hp with
  | here hu => exact hu
  | step _ _ _ ih => exact ih

private theorem AvoidingPath.map {V W : Type*} {G : Digraph V} {H : Digraph W}
    {U : Finset V} {U' : Finset W} (f : V → W)
    (hAdj : ∀ a b, G.Adj a b → H.Adj (f a) (f b))
    (hU : ∀ a, f a ∈ U' → a ∈ U) {u v : V} (hp : AvoidingPath G U u v) :
    AvoidingPath H U' (f u) (f v) := by
  induction hp with
  | here hu => exact .here fun hmem => hu (hU _ hmem)
  | step hu huv _ ih => exact .step (fun hmem => hu (hU _ hmem)) (hAdj _ _ huv) ih

/-- `1`-based heap child inside an `n`-leaf complete binary fan-in tree (`Fin (n - 1)` internal
nodes indexed `1 .. n - 1` via `h.1 + 1`, and `Fin n` leaves). -/
private def fanInChild (n : ℕ) (h : Fin (n - 1)) (b : Bool) : Fin (n - 1) ⊕ Fin n :=
  if hc : 2 * (h.val + 1) + (if b then 1 else 0) < n then
    .inl ⟨2 * (h.val + 1) + (if b then 1 else 0) - 1, by omega⟩
  else
    .inr ⟨2 * (h.val + 1) + (if b then 1 else 0) - n, by
      have := h.isLt
      split_ifs <;> omega⟩

private theorem fanInChild_inl_lt {n : ℕ} {h h' : Fin (n - 1)} {b : Bool}
    (heq : fanInChild n h b = .inl h') : h.val < h'.val := by
  dsimp only [fanInChild] at heq
  by_cases hc : 2 * (h.val + 1) + (if b then 1 else 0) < n
  · simp only [hc, ↓reduceDIte, Sum.inl.injEq] at heq
    rw [← heq]
    dsimp only
    omega
  · simp only [hc, ↓reduceDIte, reduceCtorEq] at heq

private theorem fanInChild_parent {n c : ℕ} (hc1 : 2 ≤ c) (hc2 : c < 2 * n) :
    let p : Fin (n - 1) := ⟨c / 2 - 1, by omega⟩
    let b : Bool := decide (c % 2 = 1)
    fanInChild n p b =
      if hc : c < n then .inl ⟨c - 1, by omega⟩ else .inr ⟨c - n, by omega⟩ := by
  intro p b
  dsimp only [fanInChild]
  have hval : 2 * (p.val + 1) + (if b then 1 else 0) = c := by
    dsimp only [p, b]
    cases Nat.mod_two_eq_zero_or_one c with
    | inl h0 => simp [h0]; omega
    | inr h1 => simp [h1]; omega
  simp only [hval]

private theorem fanInAvoiding_aux {V : Type*} {G : Digraph V} {U : Finset V}
    {n : ℕ} (hn : 2 ≤ n) (embedIn : Fin (n - 1) → V) (embedLeaf : Fin n → V)
    (hstep : ∀ h : Fin (n - 1), ∀ b : Bool,
      G.Adj (match fanInChild n h b with | .inl h' => embedIn h' | .inr l => embedLeaf l)
        (embedIn h))
    (hU : ∀ h : Fin (n - 1), embedIn h ∉ U)
    (c : ℕ) (hc1 : 1 ≤ c) (hc2 : c < 2 * n)
    (hleaf : ∀ hnot : ¬ c < n, embedLeaf ⟨c - n, by omega⟩ ∉ U) :
    AvoidingPath G U
      (if hc : c < n then embedIn ⟨c - 1, by omega⟩ else embedLeaf ⟨c - n, by omega⟩)
      (embedIn ⟨0, by omega⟩) := by
  induction c using Nat.strong_induction_on with
  | ind c ih =>
    by_cases h1 : c = 1
    · subst h1
      have hlt : 1 < n := by omega
      simp only [hlt, ↓reduceDIte]
      exact .here (hU _)
    · have hc2' : 2 ≤ c := by omega
      have hpc : c / 2 < c := Nat.div_lt_self (by omega) (by decide)
      have hp_lt : c / 2 < n := by omega
      have ihp := ih (c / 2) hpc (by omega) (by omega) (fun hnot => absurd hp_lt hnot)
      simp only [hp_lt, ↓reduceDIte] at ihp
      let p : Fin (n - 1) := ⟨c / 2 - 1, by omega⟩
      let b : Bool := decide (c % 2 = 1)
      have hpar := fanInChild_parent (n := n) hc2' hc2
      have hadj := hstep p b
      rw [hpar] at hadj
      split_ifs with hc
      · simp only [hc, ↓reduceDIte] at hadj ⊢
        exact .step (hU _) hadj ihp
      · simp only [hc, ↓reduceDIte] at hadj ⊢
        exact .step (hleaf hc) hadj ihp

private theorem fanInAvoiding {V : Type*} {G : Digraph V} {U : Finset V}
    {n : ℕ} (hn : 2 ≤ n) (embedIn : Fin (n - 1) → V) (embedLeaf : Fin n → V)
    (hstep : ∀ h : Fin (n - 1), ∀ b : Bool,
      G.Adj (match fanInChild n h b with | .inl h' => embedIn h' | .inr l => embedLeaf l)
        (embedIn h))
    (hU : ∀ h : Fin (n - 1), embedIn h ∉ U)
    (l : Fin n) (hlU : embedLeaf l ∉ U) :
    AvoidingPath G U (embedLeaf l) (embedIn ⟨0, by omega⟩) := by
  have haux := fanInAvoiding_aux hn embedIn embedLeaf hstep hU (n + l.val)
    (by omega) (by have := l.isLt; omega) fun _ => by
      simpa only [Nat.add_sub_cancel_left, Fin.eta] using hlU
  have hnot : ¬ n + l.val < n := by omega
  simp only [hnot, ↓reduceDIte] at haux
  simpa only [Nat.add_sub_cancel_left, Fin.eta] using haux

private lemma acc_fanIn {V : Type*} (adj : V → V → Prop) (n : ℕ)
    (node : Fin (n - 1) → V) (leaf : Fin n → V)
    (hstep : ∀ u h, adj u (node h) →
      ∃ bit : Bool, u = match fanInChild n h bit with | .inl h' => node h' | .inr b' => leaf b')
    (hleaf : ∀ b, Acc adj (leaf b)) :
    ∀ k (h : Fin (n - 1)), n - 1 - h.val ≤ k → Acc adj (node h)
  | 0, h, hk => Acc.intro _ fun u hu => by
      rcases hstep u h hu with ⟨bit, rfl⟩
      cases hfc : fanInChild n h bit with
      | inl h' =>
        have hlt := fanInChild_inl_lt hfc
        have hh' := h'.isLt
        omega
      | inr b' => exact hleaf b'
  | k + 1, h, hk => Acc.intro _ fun u hu => by
      rcases hstep u h hu with ⟨bit, rfl⟩
      cases hfc : fanInChild n h bit with
      | inl h' =>
        have hlt := fanInChild_inl_lt hfc
        exact acc_fanIn adj n node leaf hstep hleaf k h' (by omega)
      | inr b' => exact hleaf b'

private theorem ncard_subset_pair_le {V : Type*} {s : Set V} {a b : V}
    (h : s ⊆ {a, b}) : s.ncard ≤ 2 := by
  have hfin : ({a, b} : Set V).Finite := Set.Finite.insert a (Set.finite_singleton b)
  exact (Set.ncard_le_ncard h hfin).trans
    ((Set.ncard_insert_le a {b}).trans (by rw [Set.ncard_singleton]))

private lemma ncard_fanInChild_eq_le_two {V : Type*} {deg : ℕ} (h : Fin (deg - 1))
    (f : Fin (deg - 1) ⊕ Fin deg → V) (P : V → Prop)
    (hsub : ∀ u, P u → ∃ bit : Bool, u = f (fanInChild deg h bit)) :
    {u | P u}.ncard ≤ 2 :=
  ncard_subset_pair_le (a := f (fanInChild deg h false)) (b := f (fanInChild deg h true))
    fun u hu => by
      rcases hsub u hu with ⟨bit, rfl⟩
      cases bit <;> [exact Or.inl rfl; exact Or.inr rfl]

private lemma ncard_equiv_preimage_le {V W : Type*} (e : V ≃ W) (r : V → V → Prop)
    (v : W) {k : ℕ} (h : {u | r u (e.symm v)}.ncard ≤ k) :
    {u | r (e.symm u) (e.symm v)}.ncard ≤ k := by
  have himg : {u | r (e.symm u) (e.symm v)} = e '' {u' | r u' (e.symm v)} := by
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_image]
    exact ⟨fun hu => ⟨e.symm u, hu, e.apply_symm_apply u⟩,
      fun ⟨u', hu', heq⟩ => heq ▸ by simpa only [e.symm_apply_apply] using hu'⟩
  rwa [himg, Set.ncard_image_of_injective _ e.injective]

private theorem card_filter_exists_le {α γ : Type*} {β : α → Type*}
    (S : Finset α) (U : Finset γ) (f : ∀ a, β a → γ)
    [DecidablePred fun a => ∃ b, f a b ∈ U]
    (hf : ∀ a₁ a₂ b₁ b₂, f a₁ b₁ = f a₂ b₂ → a₁ = a₂) :
    (S.filter fun a => ∃ b, f a b ∈ U).card ≤ U.card := by
  let T := S.filter fun a => ∃ b, f a b ∈ U
  classical
  let g : T → γ := fun a => f a.val (Classical.choose (Finset.mem_filter.1 a.property).2)
  have hinj : Function.Injective g := fun _ _ h => Subtype.ext (hf _ _ _ _ h)
  have hsub : Finset.univ.image g ⊆ U := by
    intro y hy
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.1 hy
    exact Classical.choose_spec (Finset.mem_filter.1 a.property).2
  calc T.card = Fintype.card T := (Fintype.card_coe _).symm
    _ = (Finset.univ.image g).card := (Finset.card_image_of_injective _ hinj).symm
    _ ≤ U.card := Finset.card_le_card hsub

/-! ### 2. Pinsker `(m, ⌊3 * m / 4⌋)`-concentrators and Valiant superconcentrators -/

private theorem choose_pred_mul_pow_le {r s : ℕ} (hs : 1 ≤ s) (hsr : s ≤ r) :
    r.choose (s - 1) * s ^ s ≤ (3 * r) ^ s := by
  refine Nat.le_of_mul_le_mul_right ?_ (Nat.factorial_pos (s - 1))
  have hs_fac : s.factorial = s * (s - 1).factorial := by
    conv_lhs => rw [← Nat.sub_add_cancel hs, Nat.factorial_succ, Nat.sub_add_cancel hs]
  have hr_pow : r ^ (s - 1) * r = r ^ s := by rw [← pow_succ, Nat.sub_add_cancel hs]
  calc (r.choose (s - 1) * s ^ s) * (s - 1).factorial
      = ((s - 1).factorial * r.choose (s - 1)) * s ^ s := by ring
    _ = r.descFactorial (s - 1) * s ^ s := by rw [← Nat.descFactorial_eq_factorial_mul_choose]
    _ ≤ r ^ (s - 1) * (3 ^ s * s.factorial) :=
        Nat.mul_le_mul (Nat.descFactorial_le_pow _ _) (Nat.pow_self_le_three_pow_mul_factorial s)
    _ = r ^ (s - 1) * s * 3 ^ s * (s - 1).factorial := by rw [hs_fac]; ring
    _ ≤ r ^ (s - 1) * r * 3 ^ s * (s - 1).factorial := by gcongr
    _ = (3 * r) ^ s * (s - 1).factorial := by rw [hr_pow, mul_pow]; ring

private def pinskerPolyCheck (m : ℕ) : Bool :=
  let r := 3 * m / 4
  (List.range (m / 2 + 1)).all fun s =>
    decide (s = 0 ∨ 36 * m * r * (s - 1) ^ 12 ≤ r ^ 12 * s ^ 2)

private theorem pinskerPolyCheck_small :
    (List.range 90).all (fun m => decide (m < 4) || pinskerPolyCheck m) = true := by
  decide

private theorem pinsker_poly_ineq {m s : ℕ} (hm : 4 ≤ m) (hs1 : 1 ≤ s) (hsm : 2 * s ≤ m) :
    let r := 3 * m / 4
    36 * m * r * (s - 1) ^ 12 ≤ r ^ 12 * s ^ 2 := by
  intro r
  by_cases hm90 : m < 90
  · have hmem := List.all_eq_true.1 pinskerPolyCheck_small m (List.mem_range.2 hm90)
    have h4 : decide (m < 4) = false := decide_eq_false (by omega)
    rw [h4, Bool.false_or, pinskerPolyCheck] at hmem
    have hs_mem : s ∈ List.range (m / 2 + 1) := List.mem_range.2 (by omega)
    rcases of_decide_eq_true (List.all_eq_true.1 hmem s hs_mem) with h0 | hok
    · omega
    · exact hok
  · have hm_ge : 90 ≤ m := by omega
    have hr_ge : 89 * m ≤ 120 * r := by
      have hdiv : 3 * m - 3 ≤ 4 * r := by dsimp only [r]; omega
      omega
    have hs_le : 89 * s ≤ 60 * r := by omega
    have hconst : 36 * 120 * 60 ^ 10 ≤ 89 ^ 11 := by decide
    have hpow89 : 0 < 89 ^ 11 := by decide
    have hcore : 36 * m * s ^ 10 ≤ r ^ 11 := by
      have hmul : (36 * m * s ^ 10) * 89 ^ 11 ≤ r ^ 11 * 89 ^ 11 := by
        calc (36 * m * s ^ 10) * 89 ^ 11
            = 36 * (89 * m) * (89 * s) ^ 10 := by rw [mul_pow]; ring
          _ ≤ 36 * (120 * r) * (60 * r) ^ 10 := by gcongr
          _ = (36 * 120 * 60 ^ 10) * r ^ 11 := by rw [mul_pow]; ring
          _ ≤ 89 ^ 11 * r ^ 11 := Nat.mul_le_mul_right _ hconst
          _ = r ^ 11 * 89 ^ 11 := by ring
      exact Nat.le_of_mul_le_mul_right hmul hpow89
    calc 36 * m * r * (s - 1) ^ 12
        ≤ 36 * m * r * s ^ 12 := by gcongr; omega
      _ = (36 * m * s ^ 10) * (r * s ^ 2) := by ring
      _ ≤ r ^ 11 * (r * s ^ 2) := Nat.mul_le_mul_right _ hcore
      _ = r ^ 12 * s ^ 2 := by ring

private theorem pinsker_term_le {m s : ℕ} (hm : 4 ≤ m) (hs1 : 1 ≤ s) (hsm : 2 * s ≤ m) :
    let r := 3 * m / 4
    4 ^ s * (m.choose s * r.choose (s - 1) * (s - 1) ^ (12 * s)) ≤ r ^ (12 * s) := by
  intro r
  have hsr : s ≤ r := by dsimp only [r]; omega
  have h1 := Nat.choose_mul_pow_le_three_mul_pow m s
  have h2 := choose_pred_mul_pow_le hs1 hsr
  have hpoly := pinsker_poly_ineq hm hs1 hsm
  have hs2pos : 0 < s ^ (2 * s) := pow_pos (by omega) (2 * s)
  have hmul :
      (4 ^ s * (m.choose s * r.choose (s - 1) * (s - 1) ^ (12 * s))) * s ^ (2 * s) ≤
        r ^ (12 * s) * s ^ (2 * s) := by
    calc (4 ^ s * (m.choose s * r.choose (s - 1) * (s - 1) ^ (12 * s))) * s ^ (2 * s)
        = 4 ^ s * (m.choose s * s ^ s) * (r.choose (s - 1) * s ^ s) *
            (s - 1) ^ (12 * s) := by
          rw [show 2 * s = s + s by omega, pow_add]; ring
      _ ≤ 4 ^ s * (3 * m) ^ s * (3 * r) ^ s * (s - 1) ^ (12 * s) := by gcongr
      _ = (36 * m * r * (s - 1) ^ 12) ^ s := by
          have h12 : ((s - 1) ^ 12) ^ s = (s - 1) ^ (12 * s) := by rw [← pow_mul, mul_comm]
          have h36 : (4 * (3 * m) * (3 * r) * (s - 1) ^ 12) ^ s =
              (36 * m * r * (s - 1) ^ 12) ^ s := by
            congr 1; ring
          rw [← h36, ← h12]
          simp only [mul_pow]
      _ ≤ (r ^ 12 * s ^ 2) ^ s := pow_le_pow_left₀ (Nat.zero_le _) hpoly s
      _ = r ^ (12 * s) * s ^ (2 * s) := by rw [mul_pow, ← pow_mul, ← pow_mul]
  exact Nat.le_of_mul_le_mul_right hmul hs2pos

private theorem exists_pinsker_concentrator {m : ℕ} (hm : 4 ≤ m) :
    ∃ h : Fin m → Fin 12 → Fin (3 * m / 4),
      ∀ S : Finset (Fin m), S.card ≤ m / 2 →
        ∃ g : {x // x ∈ S} → Fin (3 * m / 4),
          Function.Injective g ∧ ∀ x, ∃ t : Fin 12, h x.val t = g x := by
  classical
  let r := 3 * m / 4
  let Ω := Fin m → Fin 12 → Fin r
  let allBad : Finset Ω :=
    (Finset.Ico 1 (m / 2 + 1)).biUnion fun s => Cslib.Bipartite.badMaps m r 12 s (s - 1)
  have hM_pos : 0 < r ^ (12 * m) := pow_pos (by
    dsimp only [r]
    omega) (12 * m)
  have hterm : ∀ s ∈ Finset.Ico 1 (m / 2 + 1),
      4 ^ s * (Cslib.Bipartite.badMaps m r 12 s (s - 1)).card ≤ r ^ (12 * m) := fun s hs => by
    have hs1 : 1 ≤ s := (Finset.mem_Ico.1 hs).1
    have hsm : 2 * s ≤ m := by
      have := (Finset.mem_Ico.1 hs).2
      omega
    have ht := pinsker_term_le hm hs1 hsm
    dsimp only at ht
    calc 4 ^ s * (Cslib.Bipartite.badMaps m r 12 s (s - 1)).card
        ≤ 4 ^ s * (m.choose s * r.choose (s - 1) * ((s - 1) ^ (12 * s) * r ^ (12 * (m - s)))) :=
          Nat.mul_le_mul_left _ (Cslib.Bipartite.card_badMaps_le m r 12 s (s - 1))
      _ = (4 ^ s * (m.choose s * r.choose (s - 1) * (s - 1) ^ (12 * s))) *
            r ^ (12 * (m - s)) := by ring
      _ ≤ r ^ (12 * s) * r ^ (12 * (m - s)) := Nat.mul_le_mul_right _ ht
      _ = r ^ (12 * m) := by
        rw [← pow_add]
        congr 1
        omega
  have hallBad_lt : allBad.card < (Finset.univ : Finset Ω).card := by
    have hcard_univ : (Finset.univ : Finset Ω).card = r ^ (12 * m) := by
      simp only [Ω, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ← pow_mul]
    rw [hcard_univ]
    exact Finset.card_biUnion_le.trans_lt
      (Nat.sum_Ico_lt_of_four_pow_mul_le (m / 2) _ hM_pos _ hterm)
  obtain ⟨h, _, hh_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hallBad_lt
  refine ⟨h, fun S hS => ?_⟩
  let nbr : Finset (Fin m) → Finset (Fin r) := fun A =>
    A.biUnion fun u => Finset.univ.image (h u)
  have hHall : ∀ A ⊆ S, A.card ≤ (nbr A).card := fun A hAS => by
    by_cases hAe : A.card = 0
    · simp [hAe]
    · have hA1 : 1 ≤ A.card := Nat.one_le_iff_ne_zero.2 hAe
      have hAm : A.card ≤ m / 2 := (Finset.card_le_card hAS).trans hS
      by_contra hlt
      obtain ⟨T, hsubT, hcardT⟩ :=
        Finset.exists_superset_card_eq (by omega : (nbr A).card ≤ A.card - 1) (by
          rw [Fintype.card_fin]
          dsimp only [r]
          omega)
      have hh_badS : h ∈ Cslib.Bipartite.badMaps m r 12 A.card (A.card - 1) :=
        Cslib.Bipartite.mem_badMaps.2 ⟨A, rfl, T, hcardT, fun u hu t =>
          hsubT (Finset.mem_biUnion.2 ⟨u, hu, Finset.mem_image_of_mem _ (Finset.mem_univ t)⟩)⟩
      exact hh_not (Finset.mem_biUnion.2 ⟨A.card, Finset.mem_Ico.2 ⟨hA1, by omega⟩, hh_badS⟩)
  have hHall' : ∀ A : Finset ↥S,
      A.card ≤ (A.biUnion fun x => Finset.univ.image (h x.val)).card := fun A => by
    have hcard : (A.image Subtype.val).card = A.card :=
      Finset.card_image_of_injective _ Subtype.val_injective
    have hsub : A.image Subtype.val ⊆ S := fun u hu => by
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.1 hu
      exact x.property
    have hbi : A.biUnion (fun x : ↥S => Finset.univ.image (h x.val)) =
        nbr (A.image Subtype.val) := by
      ext y
      simp [nbr]
    rw [hbi, ← hcard]
    exact hHall (A.image Subtype.val) hsub
  obtain ⟨g, hginj, hgmem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_existsInjective'
      (fun x : ↥S => Finset.univ.image (h x.val))).1 hHall'
  refine ⟨g, hginj, fun x => ?_⟩
  obtain ⟨t, _, ht⟩ := Finset.mem_image.1 (hgmem x)
  exact ⟨t, ht⟩

/-! ### 3. Valiant recursive binarized superconcentrators (`C_SC = 108`) -/

private theorem ncard_pred_le_of_filter_le {V : Type*} [Fintype V] {p : V → Prop}
    [DecidablePred p] {k : ℕ} (h : (Finset.univ.filter p).card ≤ k) :
    {u | p u}.ncard ≤ k := by
  have hset : (Finset.univ.filter p : Set V) = {u | p u} := by ext u; simp
  rw [← hset, Set.ncard_coe_finset]
  exact h

private structure SCData (m : ℕ) where
  nV : ℕ
  hm2 : 2 * m ≤ nV
  nV_le : nV ≤ 108 * m
  adj : Fin nV → Fin nV → Prop
  wf : WellFounded adj
  indeg_le : ∀ v, {u | adj u v}.ncard ≤ 2
  in_src : ∀ i : Fin m, ∀ u, ¬ adj u ⟨i.val, by omega⟩
  sc_prop : ∀ (U : Finset (Fin nV)) (X Y : Finset (Fin m)),
    U.card < X.card → X.card ≤ Y.card →
    ∃ x ∈ X, ∃ y ∈ Y,
      AvoidingPath ⟨adj⟩ U ⟨x.val, by have := x.isLt; omega⟩ ⟨m + y.val, by have := y.isLt; omega⟩

private def finTripleEquiv (a b c : ℕ) : Fin a ⊕ Fin b ⊕ Fin c ≃ Fin (a + b + c) :=
  ((Equiv.sumAssoc (Fin a) (Fin b) (Fin c)).symm.trans
    (Equiv.sumCongr finSumFinEquiv (Equiv.refl _))).trans finSumFinEquiv

/-- Base bipartite `K_{m, m}` binarized superconcentrator for `1 ≤ m < 8`. -/
private inductive SCBaseV (m : ℕ) : Type
  | inV (i : Fin m)
  | tree (b : Fin m) (h : Fin (m - 1))
  | outV (b : Fin m)
  deriving DecidableEq

private def scBaseEquiv (m : ℕ) :
    SCBaseV m ≃ Fin (m + m + m * (m - 1)) :=
  let e1 : SCBaseV m ≃ Fin m ⊕ Fin m ⊕ (Fin m × Fin (m - 1)) :=
    { toFun
        | .inV i => .inl i
        | .outV b => .inr (.inl b)
        | .tree b h => .inr (.inr (b, h))
      invFun
        | .inl i => .inV i
        | .inr (.inl b) => .outV b
        | .inr (.inr (b, h)) => .tree b h
      left_inv := fun x => by cases x <;> rfl
      right_inv := fun x => by rcases x with _ | _ | ⟨_, _⟩ <;> rfl }
  e1.trans ((Equiv.sumCongr (Equiv.refl _) (Equiv.sumCongr (Equiv.refl _) finProdFinEquiv)).trans
    (finTripleEquiv m m (m * (m - 1))))

private instance (m : ℕ) : Fintype (SCBaseV m) :=
  Fintype.ofEquiv _ (scBaseEquiv m).symm

private def scBaseAdj (m : ℕ) : SCBaseV m → SCBaseV m → Prop
  | _, .inV _ => False
  | u, .tree b h => ∃ bit : Bool, u = match fanInChild m h bit with
      | .inl h' => .tree b h'
      | .inr l => .inV l
  | u, .outV b =>
      if hm : 2 ≤ m then u = .tree b ⟨0, by omega⟩
      else ∃ l : Fin m, u = .inV l

private def scBaseRank (m : ℕ) : SCBaseV m → ℕ
  | .inV _ => 0
  | .tree _ h => m - h.val
  | .outV _ => m + 1

private theorem wf_scBaseAdj (m : ℕ) : WellFounded (scBaseAdj m) := by
  refine Subrelation.wf (r := InvImage (· < ·) (scBaseRank m)) (fun {u v} huv => ?_)
    (InvImage.wf (scBaseRank m) Nat.lt_wfRel.wf)
  cases v with
  | inV _ => exact False.elim huv
  | tree b h =>
    rcases huv with ⟨bit, rfl⟩
    dsimp only [InvImage, fanInChild]
    by_cases hc : 2 * (h.val + 1) + (if bit then 1 else 0) < m
    · simp only [hc, ↓reduceDIte, scBaseRank]
      have h2 := h.isLt
      omega
    · simp only [hc, ↓reduceDIte, scBaseRank]
      have h2 := h.isLt
      omega
  | outV b =>
    by_cases hm : 2 ≤ m
    · simp only [scBaseAdj, hm, ↓reduceDIte] at huv
      subst huv
      dsimp only [InvImage, scBaseRank]
      omega
    · simp only [scBaseAdj, hm, ↓reduceDIte] at huv
      rcases huv with ⟨l, rfl⟩
      dsimp only [InvImage, scBaseRank]
      omega

private theorem AvoidingPath.map_equiv {V W : Type*} [DecidableEq V] {r : V → V → Prop}
    (e : V ≃ W) {U : Finset W} {u v : V}
    (hp : AvoidingPath ⟨r⟩ (U.image e.symm) u v) :
    AvoidingPath ⟨fun a b => r (e.symm a) (e.symm b)⟩ U (e u) (e v) :=
  AvoidingPath.map e (H := ⟨fun a b => r (e.symm a) (e.symm b)⟩) (U := U.image e.symm) (U' := U)
    (fun _ _ hab => by simpa only [Equiv.symm_apply_apply] using hab)
    (fun a ha => Finset.mem_image.2 ⟨e a, ha, e.symm_apply_apply a⟩) hp

private theorem card_le_filter_not_mem_add {α β : Type*} [DecidableEq β]
    (S : Finset α) (U : Finset β) (f : α → β) (hf : Function.Injective f) :
    S.card ≤ (S.filter fun x => f x ∉ U).card + U.card := by
  have hsplit := Finset.card_filter_add_card_filter_not (s := S) (p := fun x => f x ∈ U)
  have hinj : (S.filter fun x => f x ∈ U).card ≤ U.card :=
    Finset.card_le_card_of_injOn f (fun _ hx => (Finset.mem_filter.1 hx).2)
      fun _ _ _ _ h => hf h
  calc S.card = (S.filter fun x => f x ∉ U).card + (S.filter fun x => f x ∈ U).card := by
        rw [Nat.add_comm, hsplit]
    _ ≤ (S.filter fun x => f x ∉ U).card + U.card := Nat.add_le_add_left hinj _

private theorem scBase_indeg_le (m : ℕ) (v : Fin (m + m + m * (m - 1))) :
    {u | scBaseAdj m ((scBaseEquiv m).symm u) ((scBaseEquiv m).symm v)}.ncard ≤ 2 := by
  classical
  let e := scBaseEquiv m
  refine ncard_pred_le_of_filter_le ?_
  have hcard : (Finset.univ.filter fun u => scBaseAdj m (e.symm u) (e.symm v)).card =
      (Finset.univ.filter fun u : SCBaseV m => scBaseAdj m u (e.symm v)).card := by
    refine Finset.card_bij (fun u _ => e.symm u)
      (fun u hu => Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hu).2⟩)
      (fun _ _ _ _ h => e.symm.injective h)
      (fun u hu => ⟨e u, Finset.mem_filter.2 ⟨Finset.mem_univ _, by
        simpa using (Finset.mem_filter.1 hu).2⟩, by simp⟩)
  rw [hcard]
  cases e.symm v with
  | inV i =>
    have hempty : (Finset.univ.filter fun u : SCBaseV m => scBaseAdj m u (.inV i)) = ∅ :=
      Finset.eq_empty_iff_forall_notMem.2 fun u hu => (Finset.mem_filter.1 hu).2
    simp [hempty]
  | tree b h =>
    let c0 : SCBaseV m :=
      match fanInChild m h false with | .inl h' => .tree b h' | .inr l => .inV l
    let c1 : SCBaseV m :=
      match fanInChild m h true with | .inl h' => .tree b h' | .inr l => .inV l
    have hsub : (Finset.univ.filter fun u => scBaseAdj m u (.tree b h)) ⊆ {c0, c1} := by
      intro u hu
      rcases (Finset.mem_filter.1 hu).2 with ⟨bit, rfl⟩
      cases bit <;> simp [c0, c1]
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
  | outV b =>
    by_cases hm : 2 ≤ m
    · have hsub : (Finset.univ.filter fun u => scBaseAdj m u (.outV b)) ⊆
          {.tree b ⟨0, by omega⟩} := by
        intro u hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, scBaseAdj, hm, ↓reduceDIte] at hu
        subst hu
        simp
      exact (Finset.card_le_card hsub).trans (by simp)
    · have hsub : (Finset.univ.filter fun u => scBaseAdj m u (.outV b)) ⊆
          {.inV ⟨0, b.pos⟩} := by
        intro u hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, scBaseAdj, hm, ↓reduceDIte] at hu
        rcases hu with ⟨l, rfl⟩
        have hl0 : l = ⟨0, b.pos⟩ := Fin.ext (by have := l.isLt; omega)
        simp [hl0]
      exact (Finset.card_le_card hsub).trans (by simp)

private theorem scBase_exists_clean_out {m : ℕ} (U' : Finset (SCBaseV m)) (Y : Finset (Fin m))
    (hUY : U'.card < Y.card) :
    ∃ y ∈ Y, .outV y ∉ U' ∧ ∀ h, .tree y h ∉ U' := by
  classical
  let f : Fin m → Option (Fin (m - 1)) → SCBaseV m
    | b, none => .outV b
    | b, some h => .tree b h
  have hbad := card_filter_exists_le Y U' f fun b₁ b₂ o₁ o₂ h => by
    cases o₁ <;> cases o₂ <;> cases h <;> rfl
  by_contra hnone
  push Not at hnone
  have hsub : Y ⊆ Y.filter fun b => ∃ o, f b o ∈ U' := fun y hy => by
    refine Finset.mem_filter.2 ⟨hy, ?_⟩
    by_cases ho : .outV y ∈ U'
    · exact ⟨none, ho⟩
    · obtain ⟨h, hh⟩ := hnone y hy ho
      exact ⟨some h, hh⟩
  have := (Finset.card_le_card hsub).trans hbad
  omega

private theorem scBase_sc_prop {m : ℕ} (U : Finset (Fin (m + m + m * (m - 1))))
    (X Y : Finset (Fin m)) (hUX : U.card < X.card) (hXY : X.card ≤ Y.card) :
    ∃ x ∈ X, ∃ y ∈ Y,
      AvoidingPath ⟨fun u v => scBaseAdj m ((scBaseEquiv m).symm u) ((scBaseEquiv m).symm v)⟩ U
        ⟨x.val, by omega⟩ ⟨m + y.val, by omega⟩ := by
  let e := scBaseEquiv m
  let U' : Finset (SCBaseV m) := U.image e.symm
  have hU'_card : U'.card ≤ U.card := Finset.card_image_le
  have hX_le := card_le_filter_not_mem_add X U' SCBaseV.inV fun _ _ h => by cases h; rfl
  have hX_pos : 0 < (X.filter fun x => .inV x ∉ U').card := by omega
  obtain ⟨x, hxF⟩ := Finset.card_pos.1 hX_pos
  obtain ⟨hxX, hxU⟩ := Finset.mem_filter.1 hxF
  obtain ⟨y, hyY, hyOut, hyTree⟩ := scBase_exists_clean_out U' Y (by omega)
  have hpath : AvoidingPath ⟨scBaseAdj m⟩ U' (.inV x) (.outV y) := by
    by_cases hm2 : 2 ≤ m
    · have htr := fanInAvoiding (G := ⟨scBaseAdj m⟩) hm2
        (fun h => .tree y h) (fun l => .inV l) (fun h bit => ⟨bit, rfl⟩) hyTree x hxU
      have hlast : AvoidingPath ⟨scBaseAdj m⟩ U' (.tree y ⟨0, by omega⟩) (.outV y) :=
        .step (hyTree _) (by simp [scBaseAdj, hm2]) (.here hyOut)
      exact htr.trans hlast
    · exact .step hxU (by simp [scBaseAdj, hm2]) (.here hyOut)
  refine ⟨x, hxX, y, hyY, ?_⟩
  have hmapped := AvoidingPath.map_equiv e hpath
  have h1 : e (.inV x) = ⟨x.val, by omega⟩ := rfl
  have h2 : e (.outV y) = ⟨m + y.val, by omega⟩ := rfl
  simpa only [h1, h2] using hmapped

private def scBase (m : ℕ) (hm1 : 1 ≤ m) (hm8 : m < 8) : SCData m :=
  let e := scBaseEquiv m
  let nV := m + m + m * (m - 1)
  have he_in : ∀ i : Fin m, e.symm ⟨i.val, by omega⟩ = .inV i := fun i => by
    apply e.injective
    simp only [Equiv.apply_symm_apply]
    rfl
  { nV := nV
    hm2 := by dsimp only [nV]; omega
    nV_le := by
      dsimp only [nV]
      have h7 : m - 1 ≤ 7 := by omega
      nlinarith
    adj := fun u v => scBaseAdj m (e.symm u) (e.symm v)
    wf := InvImage.wf e.symm (wf_scBaseAdj m)
    indeg_le := scBase_indeg_le m
    in_src := fun i u hadj => by
      rw [he_in i] at hadj
      exact hadj
    sc_prop := scBase_sc_prop }

private def leftDeg {m r : ℕ} (hL : Fin m → Fin 12 → Fin r) (j : Fin r) : ℕ :=
  Fintype.card {p : Fin m × Fin 12 // hL p.1 p.2 = j}

private theorem sum_leftDeg {m r : ℕ} (hL : Fin m → Fin 12 → Fin r) :
    ∑ j : Fin r, leftDeg hL j = 12 * m := by
  let eqv : ((j : Fin r) × {p : Fin m × Fin 12 // hL p.1 p.2 = j}) ≃ Fin m × Fin 12 :=
    { toFun := fun ⟨_, p, _⟩ => p
      invFun := fun p => ⟨hL p.1 p.2, p, rfl⟩
      left_inv := fun ⟨j, p, hp⟩ => by subst hp; rfl
      right_inv := fun _ => rfl }
  have hc := Fintype.card_congr eqv
  rw [Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hc
  simpa only [leftDeg, mul_comm] using hc

private inductive SCStepV (m r nMid : ℕ) (deg : Fin r → ℕ) : Type
  | inV (i : Fin m)
  | outV (b : Fin m)
  | leftTree (p : (j : Fin r) × Fin (deg j - 1))
  | mid (v : Fin nMid)
  | rightTree (b : Fin m) (h : Fin 11)
  deriving DecidableEq

private noncomputable def scStepEquiv (m r nMid : ℕ) (deg : Fin r → ℕ) :
    SCStepV m r nMid deg ≃
      Fin (m + m + ((∑ j : Fin r, (deg j - 1)) + nMid + m * 11)) :=
  let L := (j : Fin r) × Fin (deg j - 1)
  let eL : L ≃ Fin (Fintype.card L) := Fintype.equivFin L
  have hcardL : Fintype.card L = ∑ j : Fin r, (deg j - 1) := by
    simp [L, Fintype.card_sigma, Fintype.card_fin]
  let e1 : SCStepV m r nMid deg ≃
      Fin m ⊕ Fin m ⊕ (Fin (∑ j : Fin r, (deg j - 1)) ⊕ Fin nMid ⊕ Fin (m * 11)) :=
    { toFun
        | .inV i => .inl i
        | .outV b => .inr (.inl b)
        | .leftTree p => .inr (.inr (.inl ((eL.trans (Equiv.cast (congrArg Fin hcardL))) p)))
        | .mid v => .inr (.inr (.inr (.inl v)))
        | .rightTree b h => .inr (.inr (.inr (.inr (finProdFinEquiv (b, h)))))
      invFun
        | .inl i => .inV i
        | .inr (.inl b) => .outV b
        | .inr (.inr (.inl p)) =>
            .leftTree ((eL.trans (Equiv.cast (congrArg Fin hcardL))).symm p)
        | .inr (.inr (.inr (.inl v))) => .mid v
        | .inr (.inr (.inr (.inr bh))) =>
            .rightTree (finProdFinEquiv.symm bh).1 (finProdFinEquiv.symm bh).2
      left_inv := fun x => by
        cases x with
        | inV _ => rfl
        | outV _ => rfl
        | leftTree p => exact congrArg SCStepV.leftTree (Equiv.symm_apply_apply _ p)
        | mid _ => rfl
        | rightTree b h => simp
      right_inv := fun x => by
        rcases x with i | b | p | v | bh
        · rfl
        · rfl
        · exact congrArg (Sum.inr ∘ Sum.inr ∘ Sum.inl) (Equiv.apply_symm_apply _ p)
        · rfl
        · exact congrArg (Sum.inr ∘ Sum.inr ∘ Sum.inr ∘ Sum.inr)
            (finProdFinEquiv.apply_symm_apply bh) }
  e1.trans ((Equiv.sumCongr (Equiv.refl _) (Equiv.sumCongr (Equiv.refl _)
    (finTripleEquiv _ nMid (m * 11)))).trans (finTripleEquiv m m _))

private noncomputable instance (m r nMid : ℕ) (deg : Fin r → ℕ) :
    Fintype (SCStepV m r nMid deg) :=
  Fintype.ofEquiv _ (scStepEquiv m r nMid deg).symm

private noncomputable def scStepLeftSrc {m r : ℕ} (hL : Fin m → Fin 12 → Fin r)
    (j : Fin r) (l : Fin (leftDeg hL j)) : Fin m :=
  ((Fintype.equivFin {p : Fin m × Fin 12 // hL p.1 p.2 = j}).symm l).val.1

private noncomputable def scStepAdj {m : ℕ} (sub : SCData (3 * m / 4))
    (hL hR : Fin m → Fin 12 → Fin (3 * m / 4)) :
    SCStepV m (3 * m / 4) sub.nV (leftDeg hL) →
      SCStepV m (3 * m / 4) sub.nV (leftDeg hL) → Prop
  | _, .inV _ => False
  | u, .leftTree ⟨j, h⟩ =>
      ∃ bit : Bool, u = match fanInChild (leftDeg hL j) h bit with
        | .inl h' => .leftTree ⟨j, h'⟩
        | .inr l => .inV (scStepLeftSrc hL j l)
  | u, .mid w =>
      (∃ u' : Fin sub.nV, u = .mid u' ∧ sub.adj u' w) ∨
      (∃ hw : w.val < 3 * m / 4,
        let j : Fin (3 * m / 4) := ⟨w.val, hw⟩
        if hd : 2 ≤ leftDeg hL j then u = .leftTree ⟨j, ⟨0, by omega⟩⟩
        else if hd1 : leftDeg hL j = 1 then u = .inV (scStepLeftSrc hL j ⟨0, by omega⟩)
        else False)
  | u, .rightTree b h =>
      ∃ bit : Bool, u = match fanInChild 12 h bit with
        | .inl h' => .rightTree b h'
        | .inr t =>
            .mid ⟨3 * m / 4 + (hR b t).val, by have := (hR b t).isLt; have := sub.hm2; omega⟩
  | u, .outV b => u = .inV b ∨ u = .rightTree b ⟨0, by decide⟩

private def scStepKind {m r nMid : ℕ} {deg : Fin r → ℕ} : SCStepV m r nMid deg → Fin 5
  | .inV _ => 0
  | .outV _ => 1
  | .leftTree _ => 2
  | .mid _ => 3
  | .rightTree _ _ => 4

private theorem scStep_partition_card {m r nMid : ℕ} {deg : Fin r → ℕ}
    (U' : Finset (SCStepV m r nMid deg)) :
    (U'.filter fun v => scStepKind v = 0).card +
    (U'.filter fun v => scStepKind v = 1).card +
    (U'.filter fun v => scStepKind v = 2).card +
    (U'.filter fun v => scStepKind v = 3).card +
    (U'.filter fun v => scStepKind v = 4).card = U'.card := by
  have h := Finset.card_eq_sum_card_fiberwise (f := scStepKind) (s := U')
    (t := Finset.univ) fun _ _ => Finset.mem_univ _
  rw [Fin.sum_univ_five] at h
  exact h.symm

private theorem acc_scStepAdj_left {m : ℕ} (sub : SCData (3 * m / 4))
    (hL hR : Fin m → Fin 12 → Fin (3 * m / 4)) (j : Fin (3 * m / 4))
    (h : Fin (leftDeg hL j - 1)) :
    Acc (scStepAdj sub hL hR) (.leftTree ⟨j, h⟩) :=
  acc_fanIn (scStepAdj sub hL hR) (leftDeg hL j) (fun h' => .leftTree ⟨j, h'⟩)
    (fun l => .inV (scStepLeftSrc hL j l))
    (fun _ h' ⟨bit, hbit⟩ => ⟨bit, hbit.trans (by cases fanInChild (leftDeg hL j) h' bit <;> rfl)⟩)
    (fun _ => ⟨_, fun _ h' => False.elim h'⟩) (leftDeg hL j - 1 - h.val) h le_rfl

private theorem acc_scStepAdj_mid {m : ℕ} (sub : SCData (3 * m / 4))
    (hL hR : Fin m → Fin 12 → Fin (3 * m / 4)) (w : Fin sub.nV) :
    Acc (scStepAdj sub hL hR) (.mid w) := by
  induction w using sub.wf.induction with
  | _ w ih =>
    refine ⟨_, fun u hu => ?_⟩
    rcases hu with ⟨u', rfl, hu'⟩ | ⟨hw, hu'⟩
    · exact ih u' hu'
    · dsimp only at hu'
      split_ifs at hu' with hd hd1
      · subst hu'
        exact acc_scStepAdj_left sub hL hR ⟨w.val, hw⟩ ⟨0, by omega⟩
      · subst hu'
        exact ⟨_, fun _ h' => False.elim h'⟩

private theorem acc_scStepAdj_right {m : ℕ} (sub : SCData (3 * m / 4))
    (hL hR : Fin m → Fin 12 → Fin (3 * m / 4)) (b : Fin m) (h : Fin 11) :
    Acc (scStepAdj sub hL hR) (.rightTree b h) :=
  acc_fanIn (scStepAdj sub hL hR) 12 (fun h' => .rightTree b h')
    (fun t => .mid ⟨3 * m / 4 + (hR b t).val, by have := (hR b t).isLt; have := sub.hm2; omega⟩)
    (fun _ h' ⟨bit, hbit⟩ => ⟨bit, hbit.trans (by cases fanInChild 12 h' bit <;> rfl)⟩)
    (fun _ => acc_scStepAdj_mid sub hL hR _) (11 - h.val) h le_rfl

private theorem wf_scStepAdj {m : ℕ} (sub : SCData (3 * m / 4))
    (hL hR : Fin m → Fin 12 → Fin (3 * m / 4)) :
    WellFounded (scStepAdj sub hL hR) := by
  refine ⟨fun v => ?_⟩
  cases v with
  | inV _ => exact ⟨_, fun _ h => False.elim h⟩
  | leftTree p => exact acc_scStepAdj_left sub hL hR p.1 p.2
  | mid w => exact acc_scStepAdj_mid sub hL hR w
  | rightTree b h => exact acc_scStepAdj_right sub hL hR b h
  | outV b =>
    refine ⟨_, fun u hu => ?_⟩
    rcases hu with rfl | rfl
    · exact ⟨_, fun _ h => False.elim h⟩
    · exact acc_scStepAdj_right sub hL hR b ⟨0, by decide⟩

private theorem indeg_scStepAdj_mid {m : ℕ} (sub : SCData (3 * m / 4))
    (hL hR : Fin m → Fin 12 → Fin (3 * m / 4)) (w : Fin sub.nV) :
    {u | scStepAdj sub hL hR u (.mid w)}.ncard ≤ 2 := by
  let r := 3 * m / 4
  by_cases hw : w.val < r
  · let j : Fin r := ⟨w.val, hw⟩
    have hw_eq : (⟨j.val, by have := sub.hm2; omega⟩ : Fin sub.nV) = w := Fin.ext rfl
    have hsrc : ∀ u', ¬ sub.adj u' w := fun u' h => by
      rw [← hw_eq] at h
      exact sub.in_src j u' h
    by_cases hd : 2 ≤ leftDeg hL j
    · refine ncard_subset_pair_le (a := .leftTree ⟨j, ⟨0, by omega⟩⟩)
        (b := .leftTree ⟨j, ⟨0, by omega⟩⟩) fun u hu => ?_
      rcases hu with ⟨u', _, h⟩ | ⟨hw', h⟩
      · exact absurd h (hsrc u')
      · have hdj : 2 ≤ leftDeg hL ⟨w.val, hw'⟩ := hd
        simp only [hdj, ↓reduceDIte] at h
        exact Or.inl h
    · by_cases hd1 : leftDeg hL j = 1
      · refine ncard_subset_pair_le (a := .inV (scStepLeftSrc hL j ⟨0, by omega⟩))
          (b := .inV (scStepLeftSrc hL j ⟨0, by omega⟩)) fun u hu => ?_
        rcases hu with ⟨u', _, h⟩ | ⟨hw', h⟩
        · exact absurd h (hsrc u')
        · have hdj2 : ¬ 2 ≤ 1 := by decide
          have hdj1 : leftDeg hL ⟨w.val, hw'⟩ = 1 := hd1
          simp only [hdj1, hdj2, ↓reduceDIte] at h
          exact Or.inl h
      · have hempty : ({u | scStepAdj sub hL hR u (.mid w)} :
            Set (SCStepV m r sub.nV (leftDeg hL))) = ∅ := by
          ext u
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          rintro (⟨u', _, h⟩ | ⟨hw', h⟩)
          · exact hsrc u' h
          · have hdj : ¬ 2 ≤ leftDeg hL ⟨w.val, hw'⟩ := hd
            have hdj1 : leftDeg hL ⟨w.val, hw'⟩ ≠ 1 := hd1
            simp only [hdj, hdj1, ↓reduceDIte] at h
        rw [hempty, Set.ncard_empty]
        exact Nat.zero_le _
  · have hsub : ({u | scStepAdj sub hL hR u (.mid w)} :
        Set (SCStepV m r sub.nV (leftDeg hL))) ⊆
        SCStepV.mid '' {u' | sub.adj u' w} := by
      intro u hu
      rcases hu with ⟨u', rfl, hu'⟩ | ⟨hw', _⟩
      · exact ⟨u', hu', rfl⟩
      · exact absurd hw' hw
    have hfin : (SCStepV.mid '' {u' : Fin sub.nV | sub.adj u' w} :
        Set (SCStepV m r sub.nV (leftDeg hL))).Finite :=
      Set.Finite.image _ (Set.toFinite _)
    refine (Set.ncard_le_ncard hsub hfin).trans ?_
    rw [Set.ncard_image_of_injective _ (fun _ _ h => by cases h; rfl)]
    exact sub.indeg_le w

private theorem indeg_scStepAdj {m : ℕ} (sub : SCData (3 * m / 4))
    (hL hR : Fin m → Fin 12 → Fin (3 * m / 4))
    (v : Fin (m + m + ((∑ j : Fin (3 * m / 4), (leftDeg hL j - 1)) + sub.nV + m * 11))) :
    let e := scStepEquiv m (3 * m / 4) sub.nV (leftDeg hL)
    {u | scStepAdj sub hL hR (e.symm u) (e.symm v)}.ncard ≤ 2 := by
  intro e
  let r := 3 * m / 4
  let V := SCStepV m r sub.nV (leftDeg hL)
  refine ncard_equiv_preimage_le e (scStepAdj sub hL hR) v ?_
  cases e.symm v with
  | inV i =>
    have hempty : ({u | scStepAdj sub hL hR u (.inV i)} : Set V) = ∅ := by
      ext u; simp only [scStepAdj, Set.mem_ofPred_eq, Set.mem_empty_iff_false]
    rw [hempty, Set.ncard_empty]
    exact Nat.zero_le _
  | leftTree p =>
    rcases p with ⟨j, h⟩
    refine ncard_fanInChild_eq_le_two h
      (Sum.elim (fun h' => .leftTree ⟨j, h'⟩) fun l => .inV (scStepLeftSrc hL j l)) _
      fun _ ⟨bit, hbit⟩ => ⟨bit, hbit.trans (by cases fanInChild (leftDeg hL j) h bit <;> rfl)⟩
  | mid w => exact indeg_scStepAdj_mid sub hL hR w
  | rightTree b h =>
    refine ncard_fanInChild_eq_le_two (deg := 12) h
      (Sum.elim (.rightTree b) fun t : Fin 12 =>
        (.mid ⟨r + (hR b t).val, by have := (hR b t).isLt; have := sub.hm2; omega⟩ : V)) _
      fun _ ⟨bit, hbit⟩ => ⟨bit, hbit.trans (by cases fanInChild 12 h bit <;> rfl)⟩
  | outV b =>
    refine ncard_subset_pair_le (a := .inV b) (b := .rightTree b ⟨0, by decide⟩) fun _ hu => hu

private theorem scStep_leftAvoidingPath {m : ℕ} (sub : SCData (3 * m / 4))
    (hL hR : Fin m → Fin 12 → Fin (3 * m / 4))
    (U' : Finset (SCStepV m (3 * m / 4) sub.nV (leftDeg hL)))
    {a : Fin m} {tL : Fin 12} {j0 : Fin (3 * m / 4)} (hj0 : hL a tL = j0)
    (ha_notU : .inV a ∉ U')
    (htreeL : ∀ h : Fin (leftDeg hL j0 - 1), .leftTree ⟨j0, h⟩ ∉ U')
    (hmid0 : .mid ⟨j0.val, by have := j0.isLt; have := sub.hm2; omega⟩ ∉ U') :
    AvoidingPath ⟨scStepAdj sub hL hR⟩ U' (.inV a)
      (.mid ⟨j0.val, by have := j0.isLt; have := sub.hm2; omega⟩) := by
  let idx : {p : Fin m × Fin 12 // hL p.1 p.2 = j0} := ⟨(a, tL), hj0⟩
  let l : Fin (leftDeg hL j0) := Fintype.equivFin _ idx
  have hl_src : scStepLeftSrc hL j0 l = a := by
    dsimp only [scStepLeftSrc, l]
    rw [Equiv.symm_apply_apply]
  have hdeg_pos : 1 ≤ leftDeg hL j0 := Nat.lt_of_le_of_lt (Nat.zero_le _) l.isLt
  by_cases hd2 : 2 ≤ leftDeg hL j0
  · have hp1 := fanInAvoiding (G := ⟨scStepAdj sub hL hR⟩) hd2
      (fun h => .leftTree ⟨j0, h⟩) (fun k => .inV (scStepLeftSrc hL j0 k))
      (fun h bit => by
        dsimp only [scStepAdj]
        refine ⟨bit, ?_⟩
        cases fanInChild (leftDeg hL j0) h bit <;> rfl)
      htreeL l (hl_src.symm ▸ ha_notU)
    rw [hl_src] at hp1
    have hadj_last : scStepAdj sub hL hR (.leftTree ⟨j0, ⟨0, by omega⟩⟩)
        (.mid ⟨j0.val, by have := j0.isLt; have := sub.hm2; omega⟩) := by
      refine Or.inr ⟨j0.isLt, ?_⟩
      change (if hd : 2 ≤ leftDeg hL j0 then _ else _)
      simp only [hd2, ↓reduceDIte]
    exact hp1.trans (.step (htreeL _) hadj_last (.here hmid0))
  · have hd1 : leftDeg hL j0 = 1 := by omega
    have hl0 : l = ⟨0, by omega⟩ := Fin.ext (by have := l.isLt; omega)
    have hadj_one : scStepAdj sub hL hR (.inV a)
        (.mid ⟨j0.val, by have := j0.isLt; have := sub.hm2; omega⟩) := by
      refine Or.inr ⟨j0.isLt, ?_⟩
      change (if hd : 2 ≤ leftDeg hL j0 then _ else if hd1' : leftDeg hL j0 = 1 then _ else _)
      have hd2' : ¬ 2 ≤ 1 := by decide
      simp only [hd1, Fin.eta, ↓reduceDIte, hd2']
      exact congrArg SCStepV.inV (hl_src.symm.trans (congrArg (scStepLeftSrc hL j0) hl0))
    exact .step ha_notU hadj_one (.here hmid0)

private theorem scStep_rightAvoidingPath {m : ℕ} (sub : SCData (3 * m / 4))
    (hL hR : Fin m → Fin 12 → Fin (3 * m / 4))
    (U' : Finset (SCStepV m (3 * m / 4) sub.nV (leftDeg hL)))
    {b : Fin m} {tR : Fin 12} {j1 : Fin (3 * m / 4)} (hj1 : hR b tR = j1)
    (hb_notU : .outV b ∉ U')
    (htreeR : ∀ h : Fin 11, .rightTree b h ∉ U')
    (hmid1 : .mid ⟨3 * m / 4 + j1.val, by have := j1.isLt; have := sub.hm2; omega⟩ ∉ U') :
    AvoidingPath ⟨scStepAdj sub hL hR⟩ U'
      (.mid ⟨3 * m / 4 + j1.val, by have := j1.isLt; have := sub.hm2; omega⟩) (.outV b) := by
  let r := 3 * m / 4
  have hpR := fanInAvoiding (G := ⟨scStepAdj sub hL hR⟩) (by decide : 2 ≤ 12)
    (fun h => .rightTree b h)
    (fun t => .mid ⟨r + (hR b t).val, by have := (hR b t).isLt; have := sub.hm2; omega⟩)
    (fun h bit => by
      dsimp only [scStepAdj]
      refine ⟨bit, ?_⟩
      cases fanInChild 12 h bit <;> rfl) htreeR tR
    (by simpa only [hj1] using hmid1)
  have hpR' : AvoidingPath ⟨scStepAdj sub hL hR⟩ U'
      (.mid ⟨r + j1.val, by have := j1.isLt; have := sub.hm2; omega⟩)
      (.rightTree b ⟨0, by decide⟩) := by
    simpa only [hj1] using hpR
  exact hpR'.trans (.step (htreeR _) (by dsimp only [scStepAdj]; exact Or.inr rfl) (.here hb_notU))

private theorem scStep_lift_midPath {m : ℕ} (sub : SCData (3 * m / 4))
    (hL hR : Fin m → Fin 12 → Fin (3 * m / 4))
    (U' : Finset (SCStepV m (3 * m / 4) sub.nV (leftDeg hL)))
    {U_mid : Finset (Fin sub.nV)} (hU_mid : ∀ w, .mid w ∈ U' → w ∈ U_mid)
    {j0 j1 : Fin (3 * m / 4)}
    (hmidPath : AvoidingPath ⟨sub.adj⟩ U_mid
      ⟨j0.val, by have := j0.isLt; have := sub.hm2; omega⟩
      ⟨3 * m / 4 + j1.val, by have := j1.isLt; have := sub.hm2; omega⟩)
    {a b : Fin m} {tL tR : Fin 12} (hj0 : hL a tL = j0) (hj1 : hR b tR = j1)
    (ha_notU : .inV a ∉ U') (hb_notU : .outV b ∉ U')
    (htreeL : ∀ h : Fin (leftDeg hL j0 - 1), .leftTree ⟨j0, h⟩ ∉ U')
    (htreeR : ∀ h : Fin 11, .rightTree b h ∉ U') :
    AvoidingPath ⟨scStepAdj sub hL hR⟩ U' (.inV a) (.outV b) := by
  have hmidPath' : AvoidingPath ⟨scStepAdj sub hL hR⟩ U'
      (.mid ⟨j0.val, by have := j0.isLt; have := sub.hm2; omega⟩)
      (.mid ⟨3 * m / 4 + j1.val, by have := j1.isLt; have := sub.hm2; omega⟩) :=
    AvoidingPath.map SCStepV.mid (H := ⟨scStepAdj sub hL hR⟩) (U := U_mid) (U' := U')
      (fun u _ hab => Or.inl ⟨u, rfl, hab⟩) hU_mid hmidPath
  have hleft := scStep_leftAvoidingPath sub hL hR U' hj0 ha_notU htreeL hmidPath'.source_notMem
  have hright := scStep_rightAvoidingPath sub hL hR U' hj1 hb_notU htreeR hmidPath'.target_notMem
  exact (hleft.trans hmidPath').trans hright

private theorem scStep_sc_prop_routed {m : ℕ} (sub : SCData (3 * m / 4))
    {hL hR : Fin m → Fin 12 → Fin (3 * m / 4)}
    (hhL : ∀ S : Finset (Fin m), S.card ≤ m / 2 →
      ∃ g : {x // x ∈ S} → Fin (3 * m / 4), Function.Injective g ∧ ∀ x, ∃ t, hL x.val t = g x)
    (hhR : ∀ S : Finset (Fin m), S.card ≤ m / 2 →
      ∃ g : {x // x ∈ S} → Fin (3 * m / 4), Function.Injective g ∧ ∀ x, ∃ t, hR x.val t = g x)
    {U' U_L U_midV U_R : Finset (SCStepV m (3 * m / 4) sub.nV (leftDeg hL))}
    (hU_L : ∀ j h, .leftTree ⟨j, h⟩ ∈ U' → .leftTree ⟨j, h⟩ ∈ U_L)
    (hU_midV : ∀ w, .mid w ∈ U' → .mid w ∈ U_midV)
    (hU_R : ∀ b h, .rightTree b h ∈ U' → .rightTree b h ∈ U_R)
    {X₁ Y₁ : Finset (Fin m)} (hdisj : Disjoint X₁ Y₁)
    (hX₁_clean : ∀ x ∈ X₁, .inV x ∉ U') (hY₁_clean : ∀ y ∈ Y₁, .outV y ∉ U')
    (hs_gt : U_L.card + U_midV.card + U_R.card < min X₁.card Y₁.card) :
    ∃ x ∈ X₁, ∃ y ∈ Y₁, AvoidingPath ⟨scStepAdj sub hL hR⟩ U' (.inV x) (.outV y) := by
  classical
  let r := 3 * m / 4
  have hsum_XY : X₁.card + Y₁.card ≤ m := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin m)
  obtain ⟨A, hAX, hAcard⟩ := Finset.exists_subset_card_eq (min_le_left X₁.card Y₁.card)
  obtain ⟨B, hBY, hBcard⟩ := Finset.exists_subset_card_eq (min_le_right X₁.card Y₁.card)
  obtain ⟨gL, hgL_inj, hgL_mem⟩ := hhL A (by omega)
  obtain ⟨gR, hgR_inj, hgR_mem⟩ := hhR B (by omega)
  let A' : Finset (Fin r) := Finset.univ.image gL
  have hA'_card : A'.card = min X₁.card Y₁.card := by
    rw [Finset.card_image_of_injective _ hgL_inj, Finset.card_univ, Fintype.card_coe, hAcard]
  let badL : Finset (Fin r) := A'.filter fun j => ∃ h, .leftTree ⟨j, h⟩ ∈ U_L
  have hbadL_card : badL.card ≤ U_L.card :=
    card_filter_exists_le A' U_L (fun j h => .leftTree ⟨j, h⟩) fun _ _ _ _ h => by cases h; rfl
  let badB : Finset (Fin m) := B.filter fun b => ∃ h, .rightTree b h ∈ U_R
  have hbadB_card : badB.card ≤ U_R.card :=
    card_filter_exists_le B U_R (fun b h => .rightTree b h) fun _ _ _ _ h => by cases h; rfl
  let Agood := A' \ badL
  let Bgood := B \ badB
  let B' : Finset (Fin r) :=
    Finset.univ.image fun b : {x // x ∈ Bgood} => gR ⟨b.val, (Finset.mem_sdiff.1 b.property).1⟩
  have hB'_card : B'.card = Bgood.card := by
    refine (Finset.card_image_of_injective (s := Finset.univ)
      (f := fun b : {x // x ∈ Bgood} => gR ⟨b.val, (Finset.mem_sdiff.1 b.property).1⟩)
      fun _ _ h => Subtype.ext (congrArg (Subtype.val : ↥B → Fin m) (hgR_inj h))).trans ?_
    simp
  let U_mid : Finset (Fin sub.nV) := Finset.univ.filter fun w => .mid w ∈ U_midV
  have hU_mid_card : U_mid.card ≤ U_midV.card :=
    Finset.card_le_card_of_injOn (fun w => .mid w) (fun _ hw => (Finset.mem_filter.1 hw).2)
      fun _ _ _ _ h => by cases h; rfl
  have hs'_gt : U_mid.card < min Agood.card B'.card := by
    have hAg : Agood.card + badL.card = A'.card :=
      Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ A')
    have hBg : Bgood.card + badB.card = B.card :=
      Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ B)
    refine lt_min (Nat.lt_of_add_lt_add_right (n := badL.card) ?_)
      (hB'_card ▸ Nat.lt_of_add_lt_add_right (n := badB.card) ?_)
    · exact ((Nat.add_le_add hU_mid_card hbadL_card).trans
        ((Nat.add_comm _ _).le.trans (Nat.le_add_right _ _))).trans_lt
        (hs_gt.trans_eq (hA'_card.symm.trans hAg.symm))
    · exact ((Nat.add_le_add hU_mid_card hbadB_card).trans
        (Nat.add_le_add_right (Nat.le_add_left _ _) _)).trans_lt
        (hs_gt.trans_eq (hBcard.symm.trans hBg.symm))
  obtain ⟨A'', hAA'', hA''card⟩ := Finset.exists_subset_card_eq (min_le_left Agood.card B'.card)
  obtain ⟨B'', hBB'', hB''card⟩ := Finset.exists_subset_card_eq (min_le_right Agood.card B'.card)
  obtain ⟨j0, hj0, j1, hj1, hmidPath⟩ :=
    sub.sc_prop U_mid A'' B'' (hA''card.symm ▸ hs'_gt) (le_of_eq (hA''card.trans hB''card.symm))
  obtain ⟨aSub, _, hj0_eq⟩ := Finset.mem_image.1 (Finset.mem_sdiff.1 (hAA'' hj0)).1
  obtain ⟨tL, htL⟩ := hgL_mem aSub
  obtain ⟨bSub, _, hj1_eq⟩ := Finset.mem_image.1 (hBB'' hj1)
  have hb_B : bSub.val ∈ B := (Finset.mem_sdiff.1 bSub.property).1
  obtain ⟨tR, htR⟩ := hgR_mem ⟨bSub.val, hb_B⟩
  exact ⟨aSub.val, hAX aSub.property, bSub.val, hBY hb_B, scStep_lift_midPath sub hL hR U'
    (fun _ hw => Finset.mem_filter.2 ⟨Finset.mem_univ _, hU_midV _ hw⟩)
    hmidPath (htL.trans hj0_eq) (htR.trans hj1_eq)
    (hX₁_clean aSub.val (hAX aSub.property)) (hY₁_clean bSub.val (hBY hb_B))
    (fun h hm => (Finset.mem_sdiff.1 (hAA'' hj0)).2
      (Finset.mem_filter.2 ⟨(Finset.mem_sdiff.1 (hAA'' hj0)).1, h, hU_L _ _ hm⟩))
    (fun h hm => (Finset.mem_sdiff.1 bSub.property).2
      (Finset.mem_filter.2 ⟨hb_B, h, hU_R _ _ hm⟩))⟩

private theorem scStep_sc_prop {m : ℕ} (sub : SCData (3 * m / 4))
    {hL hR : Fin m → Fin 12 → Fin (3 * m / 4)}
    (hhL : ∀ S : Finset (Fin m), S.card ≤ m / 2 →
      ∃ g : {x // x ∈ S} → Fin (3 * m / 4), Function.Injective g ∧ ∀ x, ∃ t, hL x.val t = g x)
    (hhR : ∀ S : Finset (Fin m), S.card ≤ m / 2 →
      ∃ g : {x // x ∈ S} → Fin (3 * m / 4), Function.Injective g ∧ ∀ x, ∃ t, hR x.val t = g x)
    (U : Finset (Fin (m + m + ((∑ j : Fin (3 * m / 4), (leftDeg hL j - 1)) + sub.nV + m * 11))))
    (X Y : Finset (Fin m)) (hUX : U.card < X.card) (hXY : X.card ≤ Y.card) :
    let e := scStepEquiv m (3 * m / 4) sub.nV (leftDeg hL)
    ∃ x ∈ X, ∃ y ∈ Y,
      AvoidingPath ⟨fun u v => scStepAdj sub hL hR (e.symm u) (e.symm v)⟩ U
        ⟨x.val, by omega⟩ ⟨m + y.val, by omega⟩ := by
  intro e
  let U' := U.image e.symm
  have hU'_card : U'.card ≤ U.card := Finset.card_image_le
  have hU_sum := scStep_partition_card U'
  let U_in := U'.filter fun v => scStepKind v = 0
  let U_out := U'.filter fun v => scStepKind v = 1
  let X₁ := X.filter fun x => .inV x ∉ U'
  let Y₁ := Y.filter fun y => .outV y ∉ U'
  have hX₁_eq : X₁ = X.filter fun x => .inV x ∉ U_in := by
    ext x; simp only [X₁, U_in, Finset.mem_filter]; simp [scStepKind]
  have hY₁_eq : Y₁ = Y.filter fun y => .outV y ∉ U_out := by
    ext y; simp only [Y₁, U_out, Finset.mem_filter]; simp [scStepKind]
  have hX₁_card : X.card ≤ X₁.card + (U'.filter fun v => scStepKind v = 0).card :=
    hX₁_eq ▸ card_le_filter_not_mem_add X U_in .inV fun _ _ h => by cases h; rfl
  have hY₁_card : Y.card ≤ Y₁.card + (U'.filter fun v => scStepKind v = 1).card :=
    hY₁_eq ▸ card_le_filter_not_mem_add Y U_out .outV fun _ _ h => by cases h; rfl
  have hraw : ∃ x ∈ X, ∃ y ∈ Y, AvoidingPath ⟨scStepAdj sub hL hR⟩ U' (.inV x) (.outV y) := by
    by_cases hhit : ∃ i, i ∈ X₁ ∧ i ∈ Y₁
    · obtain ⟨i, hiX, hiY⟩ := hhit
      exact ⟨i, (Finset.mem_filter.1 hiX).1, i, (Finset.mem_filter.1 hiY).1,
        .step (Finset.mem_filter.1 hiX).2 (show scStepAdj sub hL hR (.inV i) (.outV i) from
          Or.inl rfl) (.here (Finset.mem_filter.1 hiY).2)⟩
    · have hdisj : Disjoint X₁ Y₁ := Finset.disjoint_left.2 fun i hx hy => hhit ⟨i, hx, hy⟩
      obtain ⟨x, hx, y, hy, hp⟩ := scStep_sc_prop_routed sub hhL hhR
        (U' := U') (U_L := U'.filter fun v => scStepKind v = 2)
        (U_midV := U'.filter fun v => scStepKind v = 3)
        (U_R := U'.filter fun v => scStepKind v = 4)
        (fun _ _ h => Finset.mem_filter.2 ⟨h, rfl⟩)
        (fun _ h => Finset.mem_filter.2 ⟨h, rfl⟩)
        (fun _ _ h => Finset.mem_filter.2 ⟨h, rfl⟩)
        hdisj (fun _ h => (Finset.mem_filter.1 h).2) (fun _ h => (Finset.mem_filter.1 h).2)
        (by omega)
      exact ⟨x, (Finset.mem_filter.1 hx).1, y, (Finset.mem_filter.1 hy).1, hp⟩
  obtain ⟨x, hxX, y, hyY, hpath⟩ := hraw
  have hmapped := AvoidingPath.map_equiv e hpath
  have h1 : e (.inV x) = ⟨x.val, by omega⟩ := rfl
  have h2 : e (.outV y) = ⟨m + y.val, by omega⟩ := rfl
  rw [h1, h2] at hmapped
  exact ⟨x, hxX, y, hyY, hmapped⟩

private noncomputable def scStep {m : ℕ} (hm8 : 8 ≤ m) (sub : SCData (3 * m / 4)) :
    SCData m :=
  let r := 3 * m / 4
  have hr4 : 4 ≤ m := by omega
  let exL := exists_pinsker_concentrator hr4
  let hL := Classical.choose exL
  let exR := exists_pinsker_concentrator hr4
  let hR := Classical.choose exR
  let deg : Fin r → ℕ := leftDeg hL
  let e := scStepEquiv m r sub.nV deg
  let nV := m + m + ((∑ j : Fin r, (deg j - 1)) + sub.nV + m * 11)
  have he_in : ∀ i : Fin m, e.symm ⟨i.val, by omega⟩ = .inV i := fun i => by
    apply e.injective; simp only [Equiv.apply_symm_apply]; rfl
  { nV := nV
    hm2 := by dsimp only [nV]; omega
    nV_le := by
      have hsum : ∑ j : Fin r, (deg j - 1) ≤ 12 * m := by
        calc ∑ j : Fin r, (deg j - 1) ≤ ∑ j : Fin r, deg j :=
              Finset.sum_le_sum fun j _ => Nat.sub_le _ _
          _ = 12 * m := sum_leftDeg hL
      have hsub := sub.nV_le
      dsimp only [nV, r] at *
      omega
    adj := fun u v => scStepAdj sub hL hR (e.symm u) (e.symm v)
    wf := InvImage.wf e.symm (wf_scStepAdj sub hL hR)
    indeg_le := indeg_scStepAdj sub hL hR
    in_src := fun i u hadj => by
      rw [he_in i] at hadj
      exact hadj
    sc_prop := scStep_sc_prop sub (Classical.choose_spec exL) (Classical.choose_spec exR) }

private noncomputable def valiantSCData (m : ℕ) (hm : 1 ≤ m) : SCData m :=
  if hm8 : m < 8 then scBase m hm hm8
  else scStep (by omega) (valiantSCData (3 * m / 4) (by omega))
termination_by m

/-! ### 4. Bipartite expanders and pebbling-trace interval machinery -/

private lemma choose_pred_le_choose {n k : ℕ} (hk : 1 ≤ k) (h2k : 2 * k ≤ n + 1) :
    Nat.choose n (k - 1) ≤ Nat.choose n k := by
  have hrec := Nat.choose_succ_right_eq n (k - 1)
  have hsucc : k - 1 + 1 = k := by omega
  rw [hsucc] at hrec
  have hle : k * Nat.choose n (k - 1) ≤ k * Nat.choose n k := by
    calc k * Nat.choose n (k - 1)
        ≤ (n - (k - 1)) * Nat.choose n (k - 1) :=
          Nat.mul_le_mul_right _ (by omega)
      _ = Nat.choose n (k - 1) * (n - (k - 1)) := Nat.mul_comm _ _
      _ = Nat.choose n k * k := hrec.symm
      _ = k * Nat.choose n k := Nat.mul_comm _ _
  exact Nat.le_of_mul_le_mul_left hle (by omega)

private lemma bipartite_expander_ineq {L0 R0 deg s0 t0 p : ℕ}
    (hp : 1 ≤ p) (hs0 : 1 ≤ s0) (ht0 : 1 ≤ t0) (htR : 2 * t0 ≤ R0)
    (hbase : (3 * L0) ^ s0 * (3 * R0) ^ t0 * t0 ^ (deg * s0) <
      s0 ^ s0 * t0 ^ t0 * R0 ^ (deg * s0)) :
    Nat.choose (L0 * p) (s0 * p) * Nat.choose (R0 * p) (t0 * p - 1) *
        (t0 * p - 1) ^ (deg * (s0 * p)) <
      (R0 * p) ^ (deg * (s0 * p)) := by
  set s := s0 * p
  set t := t0 * p
  have hs_pos : 0 < s := Nat.mul_pos hs0 hp
  have ht_pos : 0 < t := Nat.mul_pos ht0 hp
  have h1 : Nat.choose (L0 * p) s * s ^ s ≤ (3 * (L0 * p)) ^ s :=
    Nat.choose_mul_pow_le_three_mul_pow _ _
  have h2 : Nat.choose (R0 * p) (t - 1) ≤ Nat.choose (R0 * p) t :=
    choose_pred_le_choose ht_pos (by change 2 * (t0 * p) ≤ R0 * p + 1; nlinarith)
  have h3 : Nat.choose (R0 * p) t * t ^ t ≤ (3 * (R0 * p)) ^ t :=
    Nat.choose_mul_pow_le_three_mul_pow _ _
  have h4 : (t - 1) ^ (deg * s) ≤ t ^ (deg * s) := Nat.pow_le_pow_left (by omega) _
  have hLHS : Nat.choose (L0 * p) s * Nat.choose (R0 * p) (t - 1) * (t - 1) ^ (deg * s) *
      (s ^ s * t ^ t) ≤
      ((3 * L0) ^ s0 * (3 * R0) ^ t0 * t0 ^ (deg * s0)) ^ p *
        (p ^ s * p ^ t * p ^ (deg * s)) := by
    calc Nat.choose (L0 * p) s * Nat.choose (R0 * p) (t - 1) * (t - 1) ^ (deg * s) *
          (s ^ s * t ^ t)
        ≤ (Nat.choose (L0 * p) s * s ^ s) * (Nat.choose (R0 * p) t * t ^ t) * t ^ (deg * s) := by
          have h23 : Nat.choose (R0 * p) (t - 1) * t ^ t ≤ Nat.choose (R0 * p) t * t ^ t :=
            Nat.mul_le_mul_right _ h2
          calc _ = (Nat.choose (L0 * p) s * s ^ s) *
                (Nat.choose (R0 * p) (t - 1) * t ^ t) * (t - 1) ^ (deg * s) := by ring
            _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left _ h23) h4
      _ ≤ (3 * (L0 * p)) ^ s * (3 * (R0 * p)) ^ t * t ^ (deg * s) :=
          Nat.mul_le_mul (Nat.mul_le_mul h1 h3) le_rfl
      _ = ((3 * L0) ^ s0 * (3 * R0) ^ t0 * t0 ^ (deg * s0)) ^ p *
            (p ^ s * p ^ t * p ^ (deg * s)) := by
          simp only [s, t]
          rw [show 3 * (L0 * p) = (3 * L0) * p by ring,
              show 3 * (R0 * p) = (3 * R0) * p by ring,
              mul_pow, mul_pow, mul_pow]
          simp only [Nat.mul_assoc]
          ring
  have hpow_lt : ((3 * L0) ^ s0 * (3 * R0) ^ t0 * t0 ^ (deg * s0)) ^ p <
      (s0 ^ s0 * t0 ^ t0 * R0 ^ (deg * s0)) ^ p :=
    Nat.pow_lt_pow_left hbase (by omega)
  have hRHS : (s0 ^ s0 * t0 ^ t0 * R0 ^ (deg * s0)) ^ p * (p ^ s * p ^ t * p ^ (deg * s)) =
      (R0 * p) ^ (deg * s) * (s ^ s * t ^ t) := by
    simp only [s, t]
    rw [mul_pow, mul_pow, mul_pow]
    simp only [Nat.mul_assoc]
    ring
  have hpos_p : 0 < p ^ s * p ^ t * p ^ (deg * s) := by positivity
  have hstrict := Nat.mul_lt_mul_of_pos_right hpow_lt hpos_p
  have hfin : Nat.choose (L0 * p) s * Nat.choose (R0 * p) (t - 1) * (t - 1) ^ (deg * s) *
      (s ^ s * t ^ t) < (R0 * p) ^ (deg * s) * (s ^ s * t ^ t) :=
    lt_of_le_of_lt hLHS (hRHS ▸ hstrict)
  exact Nat.lt_of_mul_lt_mul_right hfin

private lemma exists_in_expander_base (b2 b3 b5 : ℕ)
    (hb2 : b2 = 2) (hb3 : b3 = 3) (hb5 : b5 = 5) :
    (b3 * b2 ^ 8) ^ 20 * (b3 * b2 ^ 9) ^ 96 * (b3 * b2 ^ 5) ^ (16 * 20) <
      (b5 * b2 ^ 2) ^ 20 * (b3 * b2 ^ 5) ^ 96 * (b2 ^ 9) ^ (16 * 20) := by
  have hb5pos : 1 ≤ b5 ^ 20 := by rw [hb5]; exact Nat.one_le_pow _ _ (by decide)
  have hbpos : 0 < b3 ^ 96 * b2 ^ 2624 := by rw [hb3, hb2]; positivity
  have hb2pos : 0 < b2 := by omega
  have hb2_gt1 : 1 < b2 := by omega
  have h3 : b3 ^ 340 < b2 ^ 544 := by
    have h243 : b3 ^ 5 < b2 ^ 8 := by rw [hb3, hb2]; decide
    calc b3 ^ 340 = (b3 ^ 5) ^ 68 := by ring
      _ < (b2 ^ 8) ^ 68 := Nat.pow_lt_pow_left h243 (by omega)
      _ = b2 ^ 544 := by ring
  have hpow : b3 ^ 340 < b2 ^ 776 := by
    have h232 : 1 < b2 ^ 232 := calc
      (1 : ℕ) < b2 := hb2_gt1
      _ = b2 ^ 1 := (pow_one _).symm
      _ ≤ b2 ^ 232 := Nat.pow_le_pow_right hb2pos (by decide)
    calc b3 ^ 340 < b2 ^ 544 := h3
      _ = b2 ^ 544 * 1 := by ring
      _ < b2 ^ 544 * b2 ^ 232 := Nat.mul_lt_mul_of_pos_left h232 (pow_pos hb2pos _)
      _ = b2 ^ 776 := by ring
  calc (b3 * b2 ^ 8) ^ 20 * (b3 * b2 ^ 9) ^ 96 * (b3 * b2 ^ 5) ^ (16 * 20)
      = b3 ^ 340 * (b3 ^ 96 * b2 ^ 2624) := by ring
    _ < b2 ^ 776 * (b3 ^ 96 * b2 ^ 2624) := Nat.mul_lt_mul_of_pos_right hpow hbpos
    _ = b3 ^ 96 * b2 ^ 3400 * 1 := by ring
    _ ≤ b3 ^ 96 * b2 ^ 3400 * b5 ^ 20 := Nat.mul_le_mul_left _ hb5pos
    _ = (b5 * b2 ^ 2) ^ 20 * (b3 * b2 ^ 5) ^ 96 * (b2 ^ 9) ^ (16 * 20) := by ring

private lemma exists_in_expander (d : ℕ) :
    ∃ f : Fin (256 * 2 ^ d) → Fin 16 → Fin (512 * 2 ^ d),
      ∀ S : Finset (Fin (256 * 2 ^ d)), 20 * 2 ^ d ≤ S.card →
        96 * 2 ^ d ≤ (S.biUnion fun x => Finset.univ.image (f x)).card := by
  have hp : 1 ≤ 2 ^ d := Nat.one_le_two_pow
  have hbase : (3 * 256) ^ 20 * (3 * 512) ^ 96 * 96 ^ (16 * 20) <
      20 ^ 20 * 96 ^ 96 * 512 ^ (16 * 20) := by
    simpa only [show (256 : ℕ) = 2 ^ 8 by decide, show (512 : ℕ) = 2 ^ 9 by decide,
      show (96 : ℕ) = 3 * 2 ^ 5 by decide, show (20 : ℕ) = 5 * 2 ^ 2 by decide] using
      exists_in_expander_base 2 3 5 rfl rfl rfl
  have hineq := bipartite_expander_ineq hp (by decide) (by decide) (by decide) hbase
  obtain ⟨f, hf⟩ := Cslib.Bipartite.exists_bipartite_expander (256 * 2 ^ d)
    (512 * 2 ^ d) 16 (20 * 2 ^ d) (96 * 2 ^ d - 1) (by omega) hineq
  refine ⟨f, fun S hS => ?_⟩
  have := hf S hS
  omega

private lemma exists_out_expander_base (b2 b3 b13 : ℕ)
    (hb2 : b2 = 2) (hb13 : b13 = 13)
    (hpow : b3 ^ 34 * b13 ^ 38 < b2 ^ 218) :
    (b3 * b2 ^ 9) ^ 8 * (b3 * b2 ^ 8) ^ 26 * (b13 * b2) ^ (8 * 8) <
      (b2 ^ 3) ^ 8 * (b13 * b2) ^ 26 * (b2 ^ 8) ^ (8 * 8) := by
  have hbpos : 0 < b13 ^ 26 * b2 ^ 344 := by rw [hb2, hb13]; positivity
  calc (b3 * b2 ^ 9) ^ 8 * (b3 * b2 ^ 8) ^ 26 * (b13 * b2) ^ (8 * 8)
      = (b3 ^ 34 * b13 ^ 38) * (b13 ^ 26 * b2 ^ 344) := by ring
    _ < b2 ^ 218 * (b13 ^ 26 * b2 ^ 344) := Nat.mul_lt_mul_of_pos_right hpow hbpos
    _ = (b2 ^ 3) ^ 8 * (b13 * b2) ^ 26 * (b2 ^ 8) ^ (8 * 8) := by ring

private lemma exists_out_expander (d : ℕ) :
    ∃ f : Fin (512 * 2 ^ d) → Fin 8 → Fin (256 * 2 ^ d),
      ∀ S : Finset (Fin (512 * 2 ^ d)), 8 * 2 ^ d ≤ S.card →
        26 * 2 ^ d ≤ (S.biUnion fun x => Finset.univ.image (f x)).card := by
  have hp : 1 ≤ 2 ^ d := Nat.one_le_two_pow
  have hbase : (3 * 512) ^ 8 * (3 * 256) ^ 26 * 26 ^ (8 * 8) <
      8 ^ 8 * 26 ^ 26 * 256 ^ (8 * 8) := by
    have h3 : 3 ^ 34 < 2 ^ 57 := by
      have h27 : 3 ^ 3 < 2 ^ 5 := by decide
      calc 3 ^ 34 = 3 * (3 ^ 3) ^ 11 := by ring
        _ ≤ 4 * (3 ^ 3) ^ 11 := Nat.mul_le_mul_right _ (by omega)
        _ < 4 * (2 ^ 5) ^ 11 := Nat.mul_lt_mul_of_pos_left
            (Nat.pow_lt_pow_left h27 (by omega)) (by decide)
        _ = 2 ^ 57 := by rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul, ← pow_add]
    have h13 : 13 ^ 38 < 2 ^ 152 := by
      have hlt : 13 < 2 ^ 4 := by decide
      calc 13 ^ 38 < (2 ^ 4) ^ 38 := Nat.pow_lt_pow_left hlt (by omega)
        _ = 2 ^ 152 := by rw [← pow_mul]
    have hmul : 3 ^ 34 * 13 ^ 38 < 2 ^ 218 := by
      calc 3 ^ 34 * 13 ^ 38 < 2 ^ 57 * 13 ^ 38 := Nat.mul_lt_mul_of_pos_right h3 (by positivity)
        _ < 2 ^ 57 * 2 ^ 152 := Nat.mul_lt_mul_of_pos_left h13 (by positivity)
        _ = 2 ^ 209 := by rw [← pow_add]
        _ < 2 ^ 218 := Nat.pow_lt_pow_right (by decide) (by omega)
    simpa only [show (256 : ℕ) = 2 ^ 8 by decide, show (512 : ℕ) = 2 ^ 9 by decide,
      show (26 : ℕ) = 13 * 2 by decide, show (8 : ℕ) = 2 ^ 3 by decide] using
      exists_out_expander_base 2 3 13 rfl rfl hmul
  have hineq := bipartite_expander_ineq hp (by decide) (by decide) (by decide) hbase
  obtain ⟨f, hf⟩ := Cslib.Bipartite.exists_bipartite_expander (512 * 2 ^ d)
    (256 * 2 ^ d) 8 (8 * 2 ^ d) (26 * 2 ^ d - 1) (by omega) hineq
  refine ⟨f, fun S hS => ?_⟩
  have := hf S hS
  omega

private structure PebblingTrace {V : Type*} [DecidableEq V] (G : Digraph V) where
  len : ℕ
  cfg : ℕ → Finset V
  move : ℕ → Option (Move V)
  step_spec : ∀ t < len, match move t with
    | none => cfg (t + 1) = cfg t
    | some m => BlackStep G (cfg t) m (cfg (t + 1))

private lemma PebblingTrace.ofMTr {V : Type*} [DecidableEq V]
    {G : Digraph V} {s : ℕ} {c0 c_end : Finset V} {ms : List (Move V)}
    (hc0 : c0.card ≤ s) (h : (blackPebbleGame G s).MTr c0 ms c_end) :
    ∃ tr : PebblingTrace G, tr.len = ms.length ∧ tr.cfg 0 = c0 ∧ tr.cfg tr.len = c_end ∧
      ∀ t ≤ tr.len, (tr.cfg t).card ≤ s := by
  induction h with
  | @refl c =>
    refine ⟨⟨0, fun _ => c, fun _ => none, fun _ h0 => absurd h0 (by omega)⟩,
      rfl, rfl, rfl, fun t ht => ?_⟩
    dsimp only at ht
    obtain rfl : t = 0 := by omega
    exact hc0
  | @stepL c1 m c2 ms' c3 htr _ ih =>
    obtain ⟨hstep, hc2⟩ := htr
    obtain ⟨tr, hlen, h0, hend, hcard⟩ := ih hc2
    refine ⟨⟨tr.len + 1,
      fun t => match t with | 0 => c1 | t + 1 => tr.cfg t,
      fun t => match t with | 0 => some m | t + 1 => tr.move t,
      fun t ht => ?_⟩, ?_, rfl, ?_, fun t ht => ?_⟩
    · rcases t with _ | t
      · simpa only [h0] using hstep
      · exact tr.step_spec t (by omega)
    · simp [hlen]
    · exact hend
    · rcases t with _ | t
      · exact hc0
      · dsimp only at ht
        exact hcard t (by omega)

private def IsPlaced {V : Type*} [DecidableEq V] {G : Digraph V}
    (tr : PebblingTrace G) (a b : ℕ) (v : V) : Prop :=
  ∃ t, a ≤ t ∧ t < b ∧ tr.move t = some (.place v)

private lemma isPlaced_mono {V : Type*} [DecidableEq V] {G : Digraph V}
    (tr : PebblingTrace G) {a' a b b' : ℕ} {v : V}
    (ha : a' ≤ a) (hb : b ≤ b') (hv : IsPlaced tr a b v) : IsPlaced tr a' b' v := by
  obtain ⟨t, ht1, ht2, hm⟩ := hv
  exact ⟨t, by omega, by omega, hm⟩

private lemma isPlaced_split {V : Type*} [DecidableEq V] {G : Digraph V}
    (tr : PebblingTrace G) {a m b : ℕ} {v : V} (hv : IsPlaced tr a b v) :
    IsPlaced tr a m v ∨ IsPlaced tr m b v := by
  obtain ⟨t, ht1, ht2, hm⟩ := hv
  by_cases htm : t < m
  · exact Or.inl ⟨t, ht1, htm, hm⟩
  · exact Or.inr ⟨t, by omega, ht2, hm⟩

private noncomputable def placedSet {V : Type*} [DecidableEq V] {G : Digraph V}
    (tr : PebblingTrace G) (a b : ℕ) {L : ℕ} (f : Fin L → V) : Finset (Fin L) :=
  open Classical in Finset.univ.filter fun i : Fin L => IsPlaced tr a b (f i)

private lemma mem_placedSet {V : Type*} [DecidableEq V] {G : Digraph V}
    (tr : PebblingTrace G) (a b : ℕ) {L : ℕ} (f : Fin L → V) (i : Fin L) :
    i ∈ placedSet tr a b f ↔ IsPlaced tr a b (f i) := by
  classical simp [placedSet]

private lemma placedSet_self {V : Type*} [DecidableEq V] {G : Digraph V}
    (tr : PebblingTrace G) (a : ℕ) {L : ℕ} (f : Fin L → V) :
    placedSet tr a a f = ∅ := by
  ext i; rw [mem_placedSet]
  simp only [Finset.notMem_empty, iff_false]
  rintro ⟨t, ht1, ht2, _⟩; omega

private lemma placedSet_card_mono {V : Type*} [DecidableEq V] {G : Digraph V}
    (tr : PebblingTrace G) {a' a b b' : ℕ} {L : ℕ} (f : Fin L → V)
    (ha : a' ≤ a) (hb : b ≤ b') :
    (placedSet tr a b f).card ≤ (placedSet tr a' b' f).card := by
  refine Finset.card_le_card fun i hi => ?_
  rw [mem_placedSet] at hi ⊢
  exact isPlaced_mono tr ha hb hi

private lemma placedSet_card_split {V : Type*} [DecidableEq V] {G : Digraph V}
    (tr : PebblingTrace G) (a m b : ℕ) {L : ℕ} (f : Fin L → V) :
    (placedSet tr a b f).card ≤ (placedSet tr a m f).card + (placedSet tr m b f).card := by
  calc (placedSet tr a b f).card
      ≤ (placedSet tr a m f ∪ placedSet tr m b f).card := Finset.card_le_card fun i hi => by
          rw [Finset.mem_union, mem_placedSet, mem_placedSet]
          rw [mem_placedSet] at hi
          exact isPlaced_split tr hi
    _ ≤ (placedSet tr a m f).card + (placedSet tr m b f).card := Finset.card_union_le _ _

private lemma mem_cfg_or_isPlaced {V : Type*} [DecidableEq V] {G : Digraph V}
    (tr : PebblingTrace G) {v : V} :
    ∀ k a, a + k ≤ tr.len → v ∈ tr.cfg (a + k) → v ∈ tr.cfg a ∨ IsPlaced tr a (a + k) v
  | 0, a, _, hv => Or.inl hv
  | k + 1, a, hlen, hv => by
    have hstep := tr.step_spec (a + k) (by omega)
    rw [show a + (k + 1) = a + k + 1 by omega] at hv ⊢
    cases hm : tr.move (a + k) with
    | none =>
      rw [hm] at hstep
      rw [hstep] at hv
      rcases mem_cfg_or_isPlaced tr k a (by omega) hv with h0 | hp
      · exact Or.inl h0
      · exact Or.inr (isPlaced_mono tr le_rfl (by omega) hp)
    | some mv =>
      rw [hm] at hstep
      cases mv with
      | place w =>
        generalize hcfg : tr.cfg (a + k + 1) = c' at hv hstep
        cases hstep with
        | place =>
          rcases Finset.mem_insert.1 hv with rfl | hv_prev
          · exact Or.inr ⟨a + k, by omega, by omega, hm⟩
          · rcases mem_cfg_or_isPlaced tr k a (by omega) hv_prev with h0 | hp
            · exact Or.inl h0
            · exact Or.inr (isPlaced_mono tr le_rfl (by omega) hp)
      | remove w =>
        generalize hcfg : tr.cfg (a + k + 1) = c' at hv hstep
        cases hstep with
        | remove =>
          have hv_prev : v ∈ tr.cfg (a + k) := (Finset.mem_erase.1 hv).2
          rcases mem_cfg_or_isPlaced tr k a (by omega) hv_prev with h0 | hp
          · exact Or.inl h0
          · exact Or.inr (isPlaced_mono tr le_rfl (by omega) hp)

private lemma mem_cfg_or_isPlaced_le {V : Type*} [DecidableEq V] {G : Digraph V}
    (tr : PebblingTrace G) {v : V} {a b : ℕ}
    (hab : a ≤ b) (hblen : b ≤ tr.len) (hv : v ∈ tr.cfg b) :
    v ∈ tr.cfg a ∨ IsPlaced tr a b v := by
  have hb : b = a + (b - a) := by omega
  rw [hb] at hv ⊢
  exact mem_cfg_or_isPlaced tr (b - a) a (by omega) hv

private lemma exists_first_lt {f : ℕ → ℕ} {a b K : ℕ} (_hab : a ≤ b)
    (hex : ∃ t, a ≤ t ∧ t ≤ b ∧ f t < K) :
    ∃ t_first, a ≤ t_first ∧ t_first ≤ b ∧ f t_first < K ∧
      ∀ t, a ≤ t → t < t_first → K ≤ f t := by
  let S := (Finset.Icc a b).filter fun t => f t < K
  have hne : S.Nonempty := by
    obtain ⟨t, ht1, ht2, hft⟩ := hex
    exact ⟨t, Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨ht1, ht2⟩, hft⟩⟩
  have hmem := Finset.mem_filter.1 (Finset.min'_mem S hne)
  have hIcc := Finset.mem_Icc.1 hmem.1
  refine ⟨S.min' hne, hIcc.1, hIcc.2, hmem.2, fun t ht1 ht2 => ?_⟩
  by_contra hlt
  have htS : t ∈ S := Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨ht1, by omega⟩, by omega⟩
  exact absurd (Finset.min'_le S t htS) (by omega)

private lemma exists_last_lt {f : ℕ → ℕ} {a b K : ℕ} (hab : a ≤ b) (ha : f a < K) :
    ∃ t_last, a ≤ t_last ∧ t_last ≤ b ∧ f t_last < K ∧
      ∀ t, t_last < t → t ≤ b → K ≤ f t := by
  let S := (Finset.Icc a b).filter fun t => f t < K
  have hne : S.Nonempty := ⟨a, Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨le_rfl, hab⟩, ha⟩⟩
  have hmem := Finset.mem_filter.1 (Finset.max'_mem S hne)
  have hIcc := Finset.mem_Icc.1 hmem.1
  refine ⟨S.max' hne, hIcc.1, hIcc.2, hmem.2, fun t ht1 ht2 => ?_⟩
  by_contra hlt
  have htS : t ∈ S := Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨by omega, ht2⟩, by omega⟩
  exact absurd (Finset.le_max' S t htS) (by omega)

private lemma placedSet_pred_eq_of_card_drop {V : Type*} [DecidableEq V] {G : Digraph V}
    (tr : PebblingTrace G) (S : Finset V) {a t K : ℕ}
    (hat : a < t) (htlen : t ≤ tr.len)
    (hprev : K ≤ (tr.cfg (t - 1) ∩ S).card) (hcurr : (tr.cfg t ∩ S).card < K)
    {L : ℕ} (f : Fin L → V) :
    placedSet tr a t f = placedSet tr a (t - 1) f := by
  have hlt : (tr.cfg t ∩ S).card < (tr.cfg (t - 1) ∩ S).card := by omega
  have hstep := tr.step_spec (t - 1) (by omega)
  rw [show t - 1 + 1 = t by omega] at hstep
  have hnot_place : ∀ v, tr.move (t - 1) ≠ some (.place v) := by
    intro v hm
    rw [hm] at hstep
    generalize hcfg : tr.cfg t = c' at hlt hstep
    cases hstep with
    | place =>
      have hsub : tr.cfg (t - 1) ∩ S ⊆ insert v (tr.cfg (t - 1)) ∩ S := fun x hx =>
        Finset.mem_inter.2 ⟨Finset.mem_insert_of_mem (Finset.mem_inter.1 hx).1,
          (Finset.mem_inter.1 hx).2⟩
      have hcard := Finset.card_le_card hsub
      omega
  ext i
  rw [mem_placedSet, mem_placedSet]
  constructor
  · rintro ⟨s, hs1, hs2, hms⟩
    refine ⟨s, hs1, ?_, hms⟩
    by_cases hseq : s = t - 1
    · exact absurd (hseq ▸ hms) (hnot_place (f i))
    · omega
  · rintro ⟨s, hs1, hs2, hms⟩
    exact ⟨s, hs1, by omega, hms⟩

private lemma avoidingPath_isPlaced {V : Type*} [DecidableEq V] {G : Digraph V}
    (tr : PebblingTrace G) {a b : ℕ} (hblen : b ≤ tr.len)
    {u v : V} (hp : AvoidingPath G (tr.cfg a) u v) (hv : IsPlaced tr a b v) :
    IsPlaced tr a b u := by
  induction hp with
  | here _ => exact hv
  | @step x y z hx hxy _ ih =>
    obtain ⟨t, ht1, ht2, hmv⟩ := ih hv
    have hstep := tr.step_spec t (by omega)
    rw [hmv] at hstep
    generalize hcfg : tr.cfg (t + 1) = c' at hstep
    cases hstep with
    | place hpre =>
      have hx_cfg : x ∈ tr.cfg t := hpre x hxy
      rcases mem_cfg_or_isPlaced_le tr ht1 (by omega) hx_cfg with h0 | hp_x
      · exact absurd h0 hx
      · exact isPlaced_mono tr le_rfl (by omega) hp_x

private lemma sc_isPlaced_lower {V : Type*} [DecidableEq V] {G : Digraph V}
    (tr : PebblingTrace G) {a b m : ℕ} (hblen : b ≤ tr.len)
    (sc : SCData m) (f : Fin sc.nV → V) (hf_inj : Function.Injective f)
    (hf_adj : ∀ u v, sc.adj u v → G.Adj (f u) (f v)) :
    (placedSet tr a b fun y : Fin m => f ⟨m + y.val,
        by have := y.isLt; have := sc.hm2; omega⟩).card -
        (tr.cfg a ∩ Finset.univ.image f).card ≤
      (placedSet tr a b fun x : Fin m => f ⟨x.val,
          by have := x.isLt; have := sc.hm2; omega⟩).card := by
  classical
  let outF : Fin m → V := fun y => f ⟨m + y.val, by have := y.isLt; have := sc.hm2; omega⟩
  let inF : Fin m → V := fun x => f ⟨x.val, by have := x.isLt; have := sc.hm2; omega⟩
  let Y := placedSet tr a b outF
  let P := placedSet tr a b inF
  let U_sc : Finset (Fin sc.nV) := Finset.univ.filter fun u => f u ∈ tr.cfg a
  have hU_card : U_sc.card ≤ (tr.cfg a ∩ Finset.univ.image f).card := by
    refine Finset.card_le_card_of_injOn f (fun u hu => ?_) (fun u1 _ u2 _ h => hf_inj h)
    exact Finset.mem_inter.2
      ⟨(Finset.mem_filter.1 hu).2, Finset.mem_image.2 ⟨u, Finset.mem_univ _, rfl⟩⟩
  have hle : Y.card ≤ P.card + U_sc.card := by
    by_contra hlt
    have hPU : P.card + U_sc.card < Y.card := by omega
    let X : Finset (Fin m) := Finset.univ \ P
    have hX_card : X.card = m - P.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ P), Finset.card_univ, Fintype.card_fin]
    have hY_le_m : Y.card ≤ m := by simpa [Fintype.card_fin] using Finset.card_le_univ Y
    have hUX : U_sc.card < X.card := by omega
    have hXY : ∃ X' ⊆ X, U_sc.card < X'.card ∧ X'.card ≤ Y.card := by
      by_cases hle : X.card ≤ Y.card
      · exact ⟨X, Finset.Subset.rfl, hUX, hle⟩
      · obtain ⟨X', hX'sub, hX'card⟩ := Finset.exists_subset_card_eq (by omega : Y.card ≤ X.card)
        exact ⟨X', hX'sub, by omega, hX'card.le⟩
    obtain ⟨X', hX'sub, hUX', hX'Y⟩ := hXY
    obtain ⟨x, hxX', y, hyY, hpath⟩ := sc.sc_prop U_sc X' Y hUX' hX'Y
    have hpathG : AvoidingPath G (tr.cfg a) (inF x) (outF y) :=
      AvoidingPath.map (G := ⟨sc.adj⟩) (H := G) f hf_adj
        (fun u hu => Finset.mem_filter.2 ⟨Finset.mem_univ _, hu⟩) hpath
    have hy_placed : IsPlaced tr a b (outF y) := (mem_placedSet tr a b outF y).1 hyY
    have hx_placed := avoidingPath_isPlaced tr hblen hpathG hy_placed
    have hx_in_P : x ∈ P := (mem_placedSet tr a b inF x).2 hx_placed
    have hx_not_P : x ∉ P := (Finset.mem_sdiff.1 (hX'sub hxX')).2
    exact absurd hx_in_P hx_not_P
  exact Nat.sub_le_iff_le_add.2 (le_trans hle (Nat.add_le_add_left hU_card _))

private lemma finset_card_sub_le_of_sdiff_le {α : Type*} [DecidableEq α]
    {S P : Finset α} {k : ℕ} (hdiff : (S \ P).card ≤ k) :
    S.card - k ≤ P.card := by
  have hcard : S.card ≤ P.card + (S \ P).card := by
    calc S.card ≤ (P ∪ (S \ P)).card := Finset.card_le_card fun x hx => by
          by_cases hxP : x ∈ P
          · exact Finset.mem_union_left _ hxP
          · exact Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨hx, hxP⟩)
      _ ≤ P.card + (S \ P).card := Finset.card_union_le _ _
  exact Nat.sub_le_iff_le_add.2 (le_trans hcard (Nat.add_le_add_left hdiff _))

private lemma placedSet_pred_of_placed {V : Type*} [DecidableEq V] {G : Digraph V}
    (tr : PebblingTrace G) {a b L : ℕ} (hblen : b ≤ tr.len)
    (pred target : Fin L → V) (hpred_inj : Function.Injective pred)
    (hadj : ∀ i, G.Adj (pred i) (target i)) :
    (placedSet tr a b target).card - (tr.cfg a ∩ Finset.univ.image pred).card ≤
      (placedSet tr a b pred).card := by
  let S := placedSet tr a b target
  let P := placedSet tr a b pred
  have hdiff : (S \ P).card ≤ (tr.cfg a ∩ Finset.univ.image pred).card := by
    refine Finset.card_le_card_of_injOn pred (fun i hi => ?_) (fun i1 _ i2 _ h => hpred_inj h)
    obtain ⟨hiS, hiP⟩ := Finset.mem_sdiff.1 hi
    obtain ⟨t, ht1, ht2, hmv⟩ := (mem_placedSet tr a b target i).1 hiS
    have hstep := tr.step_spec t (by omega)
    rw [hmv] at hstep
    generalize hcfg : tr.cfg (t + 1) = c' at hstep
    cases hstep with
    | place hpre =>
      have hcfg_t := hpre (pred i) (hadj i)
      rcases mem_cfg_or_isPlaced_le tr ht1 (by omega) hcfg_t with h0 | hp
      · exact Finset.mem_inter.2 ⟨h0, Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩⟩
      · exact absurd ((mem_placedSet tr a b pred i).2 (isPlaced_mono tr le_rfl (by omega) hp)) hiP
  exact finset_card_sub_le_of_sdiff_le hdiff

private lemma bipartite_fanIn_target_placed {V : Type*} [DecidableEq V] {G : Digraph V}
    (tr : PebblingTrace G) {a b L R deg : ℕ} (hblen : b ≤ tr.len)
    (hdeg : 2 ≤ deg) (nbr : Fin L → Fin deg → Fin R)
    (target : Fin L → V) (embedLeaf : Fin R → V) (embedInt : Fin L → Fin (deg - 1) → V)
    (h_leaf_inj : Function.Injective embedLeaf)
    (h_int_inj : Function.Injective (fun p : Fin L × Fin (deg - 1) => embedInt p.1 p.2))
    (h_tgt : ∀ x, G.Adj (embedInt x ⟨0, by omega⟩) (target x))
    (hstep : ∀ x h bit, G.Adj (match fanInChild deg h bit with
      | .inl h' => embedInt x h'
      | .inr b' => embedLeaf (nbr x b')) (embedInt x h)) :
    ∃ S' ⊆ placedSet tr a b (fun x => embedInt x ⟨0, by omega⟩),
      (placedSet tr a b target).card -
        (tr.cfg a ∩ Finset.univ.image
          (fun p : Fin L × Fin (deg - 1) => embedInt p.1 p.2)).card ≤ S'.card ∧
      (S'.biUnion fun x => Finset.univ.image (nbr x)).card -
          (tr.cfg a ∩ Finset.univ.image embedLeaf).card ≤
        (placedSet tr a b embedLeaf).card := by
  classical
  let T := placedSet tr a b target
  let S' := T.filter fun x => ∀ h : Fin (deg - 1), embedInt x h ∉ tr.cfg a
  have hS'_sub : S' ⊆ placedSet tr a b (fun x => embedInt x ⟨0, by omega⟩) := by
    intro x hx
    have hxT : x ∈ T := (Finset.mem_filter.1 hx).1
    have hx_notU : ∀ h, embedInt x h ∉ tr.cfg a := (Finset.mem_filter.1 hx).2
    obtain ⟨t, ht1, ht2, hmv⟩ := (mem_placedSet tr a b target x).1 hxT
    have hstep_t := tr.step_spec t (by omega)
    rw [hmv] at hstep_t
    generalize hcfg : tr.cfg (t + 1) = c' at hstep_t
    cases hstep_t with
    | place hpre =>
      have hcfg_t := hpre _ (h_tgt x)
      rcases mem_cfg_or_isPlaced_le tr ht1 (by omega) hcfg_t with h0 | hp
      · exact absurd h0 (hx_notU ⟨0, by omega⟩)
      · exact (mem_placedSet tr a b _ x).2 (isPlaced_mono tr le_rfl (by omega) hp)
  refine ⟨S', hS'_sub, ?_, ?_⟩
  · have hdiff_le : (T \ S').card ≤ (tr.cfg a ∩ Finset.univ.image
        (fun p : Fin L × Fin (deg - 1) => embedInt p.1 p.2)).card := by
      let U := tr.cfg a ∩ Finset.univ.image (fun p : Fin L × Fin (deg - 1) => embedInt p.1 p.2)
      have hsub : T \ S' ⊆ T.filter fun x => ∃ h : Fin (deg - 1), embedInt x h ∈ U := by
        intro x hx
        obtain ⟨hxT, hxnot⟩ := Finset.mem_sdiff.1 hx
        simp only [S', Finset.mem_filter, not_and, not_forall, not_not] at hxnot
        obtain ⟨h, hh⟩ := hxnot hxT
        exact Finset.mem_filter.2 ⟨hxT, h, Finset.mem_inter.2
          ⟨hh, Finset.mem_image.2 ⟨(x, h), Finset.mem_univ _, rfl⟩⟩⟩
      exact (Finset.card_le_card hsub).trans
        (card_filter_exists_le T U embedInt fun x₁ x₂ h₁ h₂ heq =>
          congrArg Prod.fst (h_int_inj (a₁ := (x₁, h₁)) (a₂ := (x₂, h₂)) heq))
    exact finset_card_sub_le_of_sdiff_le hdiff_le
  · let N := S'.biUnion fun x => Finset.univ.image (nbr x)
    let P := placedSet tr a b embedLeaf
    have hdiff_le : (N \ P).card ≤ (tr.cfg a ∩ Finset.univ.image embedLeaf).card := by
      refine Finset.card_le_card_of_injOn embedLeaf (fun r hr => ?_)
        (fun r1 _ r2 _ h => h_leaf_inj h)
      obtain ⟨hrN, hrP⟩ := Finset.mem_sdiff.1 hr
      obtain ⟨x, hxS', hrx⟩ := Finset.mem_biUnion.1 hrN
      obtain ⟨b0, _, hb0⟩ := Finset.mem_image.1 hrx
      have hx_notU : ∀ h, embedInt x h ∉ tr.cfg a := (Finset.mem_filter.1 hxS').2
      by_cases hmem : embedLeaf r ∈ tr.cfg a
      · exact Finset.mem_inter.2 ⟨hmem, Finset.mem_image.2 ⟨r, Finset.mem_univ _, rfl⟩⟩
      · have hleaf_notU : embedLeaf (nbr x b0) ∉ tr.cfg a := hb0 ▸ hmem
        have hpath := fanInAvoiding hdeg (embedInt x) (fun b => embedLeaf (nbr x b))
          (hstep x) hx_notU b0 hleaf_notU
        rw [hb0] at hpath
        have hx_pl : IsPlaced tr a b (embedInt x ⟨0, by omega⟩) :=
          (mem_placedSet tr a b _ x).1 (hS'_sub hxS')
        have hr_placed := avoidingPath_isPlaced tr hblen hpath hx_pl
        exact absurd ((mem_placedSet tr a b embedLeaf r).2 hr_placed) hrP
    exact finset_card_sub_le_of_sdiff_le hdiff_le

private lemma placedSet_succ_card_le_one {V : Type*} [DecidableEq V] {G : Digraph V}
    (tr : PebblingTrace G) (a : ℕ) {L : ℕ} (f : Fin L → V) (hf : Function.Injective f) :
    (placedSet tr a (a + 1) f).card ≤ 1 := by
  refine Finset.card_le_one.2 fun i hi j hj => ?_
  obtain ⟨t1, ht1a, ht1b, hm1⟩ := (mem_placedSet tr a (a + 1) f i).1 hi
  obtain ⟨t2, ht2a, ht2b, hm2⟩ := (mem_placedSet tr a (a + 1) f j).1 hj
  have ht1 : t1 = a := by omega
  have ht2 : t2 = a := by omega
  rw [ht1] at hm1
  rw [ht2] at hm2
  rw [hm1] at hm2
  injection hm2 with hmv
  injection hmv with hfv
  exact hf hfv

private noncomputable def restrictMove {V W : Type*} (embed : W → V) :
    Option (Move V) → Option (Move W)
  | none => none
  | some (.place v) => Function.extend embed (fun w => some (.place w)) (fun _ => none) v
  | some (.remove v) => Function.extend embed (fun w => some (.remove w)) (fun _ => none) v

private lemma PebblingTrace.restrict_step_spec {V W : Type*} [DecidableEq V] [DecidableEq W]
    [Fintype W] {G : Digraph V} {H : Digraph W} (tr : PebblingTrace G)
    (embed : W → V) (hinj : Function.Injective embed)
    (hadj : ∀ u v, H.Adj u v → G.Adj (embed u) (embed v)) (t : ℕ) (ht : t < tr.len) :
    let cfg : ℕ → Finset W := fun s => Finset.univ.filter fun u => embed u ∈ tr.cfg s
    match restrictMove embed (tr.move t) with
    | none => cfg (t + 1) = cfg t
    | some mv => BlackStep H (cfg t) mv (cfg (t + 1)) := by
  have hs := tr.step_spec t ht
  cases hm : tr.move t with
  | none =>
    rw [hm] at hs
    dsimp only [restrictMove]
    rw [hs]
  | some mv =>
    rw [hm] at hs
    cases mv with
    | place v =>
      dsimp only [restrictMove]
      generalize hc' : tr.cfg (t + 1) = c' at hs
      cases hs with
      | place hpre =>
        by_cases hv : ∃ w, embed w = v
        · obtain ⟨w, rfl⟩ := hv
          rw [hinj.extend_apply]
          have hnext : (Finset.univ.filter fun u => embed u ∈ insert (embed w) (tr.cfg t)) =
              insert w (Finset.univ.filter fun u => embed u ∈ tr.cfg t) := by
            ext u
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              hinj.eq_iff]
          rw [hnext]
          exact BlackStep.place fun u hu =>
            Finset.mem_filter.2 ⟨Finset.mem_univ _, hpre (embed u) (hadj u w hu)⟩
        · rw [Function.extend_apply' _ _ _ hv]
          ext u
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            or_iff_right (fun heq => hv ⟨u, heq⟩)]
    | remove v =>
      dsimp only [restrictMove]
      generalize hc' : tr.cfg (t + 1) = c' at hs
      cases hs with
      | remove =>
        by_cases hv : ∃ w, embed w = v
        · obtain ⟨w, rfl⟩ := hv
          rw [hinj.extend_apply]
          have hnext : (Finset.univ.filter fun u => embed u ∈ (tr.cfg t).erase (embed w)) =
              (Finset.univ.filter fun u => embed u ∈ tr.cfg t).erase w := by
            ext u
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
              hinj.ne_iff]
          rw [hnext]
          exact BlackStep.remove
        · rw [Function.extend_apply' _ _ _ hv]
          ext u
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
          exact ⟨fun h => h.2, fun h => ⟨fun heq => hv ⟨u, heq⟩, h⟩⟩

private noncomputable def PebblingTrace.restrict {V W : Type*} [DecidableEq V] [DecidableEq W]
    [Fintype W] {G : Digraph V} {H : Digraph W} (tr : PebblingTrace G)
    (embed : W → V) (hinj : Function.Injective embed)
    (hadj : ∀ u v, H.Adj u v → G.Adj (embed u) (embed v)) : PebblingTrace H where
  len := tr.len
  cfg t := Finset.univ.filter fun u => embed u ∈ tr.cfg t
  move t := restrictMove embed (tr.move t)
  step_spec t ht := PebblingTrace.restrict_step_spec tr embed hinj hadj t ht

private lemma PebblingTrace.restrict_cfg_card {V W : Type*} [DecidableEq V] [DecidableEq W]
    [Fintype W] {G : Digraph V} {H : Digraph W} (tr : PebblingTrace G)
    (embed : W → V) (hinj : Function.Injective embed)
    (hadj : ∀ u v, H.Adj u v → G.Adj (embed u) (embed v)) (t : ℕ) :
    ((tr.restrict embed hinj hadj).cfg t).card = (tr.cfg t ∩ Finset.univ.image embed).card := by
  refine Finset.card_bij (fun u _ => embed u) (fun u hu => ?_) (fun _ _ _ _ h => hinj h)
    (fun v hv => ?_)
  · exact Finset.mem_inter.2
      ⟨(Finset.mem_filter.1 hu).2, Finset.mem_image.2 ⟨u, Finset.mem_univ _, rfl⟩⟩
  · obtain ⟨hcfg, himg⟩ := Finset.mem_inter.1 hv
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.1 himg
    exact ⟨u, Finset.mem_filter.2 ⟨Finset.mem_univ _, hcfg⟩, rfl⟩

private lemma PebblingTrace.restrict_placedSet {V W : Type*} [DecidableEq V] [DecidableEq W]
    [Fintype W] {G : Digraph V} {H : Digraph W} (tr : PebblingTrace G)
    (embed : W → V) (hinj : Function.Injective embed)
    (hadj : ∀ u v, H.Adj u v → G.Adj (embed u) (embed v))
    (a b : ℕ) {L : ℕ} (f : Fin L → W) :
    placedSet (tr.restrict embed hinj hadj) a b f = placedSet tr a b (embed ∘ f) := by
  ext i
  rw [mem_placedSet, mem_placedSet]
  refine exists_congr fun t => and_congr_right fun _ => and_congr_right fun _ => ?_
  dsimp only [PebblingTrace.restrict, Function.comp_def]
  cases tr.move t with
  | none => simp [restrictMove]
  | some mv =>
    cases mv with
    | place v =>
      dsimp only [restrictMove]
      by_cases hv : ∃ w, embed w = v
      · obtain ⟨w, rfl⟩ := hv
        rw [hinj.extend_apply]
        simp only [Option.some.injEq, Move.place.injEq, hinj.eq_iff]
      · rw [Function.extend_apply' _ _ _ hv]
        simp only [Option.some.injEq, Move.place.injEq, reduceCtorEq, false_iff]
        intro h
        exact hv ⟨f i, h.symm⟩
    | remove v =>
      dsimp only [restrictMove]
      by_cases hv : ∃ w, embed w = v
      · obtain ⟨w, rfl⟩ := hv
        rw [hinj.extend_apply]
        simp
      · rw [Function.extend_apply' _ _ _ hv]
        simp

/-! ### 5. Recursive Paul–Tarjan–Celoni DAG family `PTCData` and interval induction -/

private structure PTCData (d : ℕ) where
  nV : ℕ
  nV_ge : 2 ^ (d + 8) ≤ nV
  nV_le : nV ≤ (256 + 488 * d) * 2 ^ (d + 8)
  adj : Fin nV → Fin nV → Prop
  wf : WellFounded adj
  indeg_le : ∀ v, {u | adj u v}.ncard ≤ 2
  inV : Fin (256 * 2 ^ d) → Fin nV
  outV : Fin (256 * 2 ^ d) → Fin nV
  inV_inj : Function.Injective inV
  outV_inj : Function.Injective outV
  in_src : ∀ i u, ¬ adj u (inV i)
  conc_prop : ∀ (tr : PebblingTrace ⟨adj⟩) {a b : ℕ},
    a ≤ b → b ≤ tr.len →
    (tr.cfg a).card ≤ 6 * 2 ^ d →
    14 * 2 ^ d ≤ (placedSet tr a b outV).card →
    42 * 2 ^ d ≤ (placedSet tr a b inV).card
  interval_prop : ∀ (tr : PebblingTrace ⟨adj⟩) {a b : ℕ},
    a ≤ b → b ≤ tr.len →
    (tr.cfg a).card ≤ 3 * 2 ^ d →
    14 * 2 ^ d ≤ (placedSet tr a b outV).card →
    ∃ t₁ t₂, a ≤ t₁ ∧ t₁ < t₂ ∧ t₂ ≤ b ∧
      (∀ t, t₁ < t → t ≤ t₂ → 2 ^ d ≤ (tr.cfg t).card) ∧
      42 * 2 ^ d ≤ (placedSet tr t₁ t₂ inV).card

private inductive PTCZeroV : Type
  | inV (i : Fin 256)
  | tree (b : Fin 256) (h : Fin 255)
  deriving DecidableEq

private def ptcZeroEquiv : PTCZeroV ≃ Fin 65536 :=
  let e1 : PTCZeroV ≃ Fin 256 ⊕ (Fin 256 × Fin 255) :=
    { toFun
        | .inV i => .inl i
        | .tree b h => .inr (b, h)
      invFun
        | .inl i => .inV i
        | .inr bh => .tree bh.1 bh.2
      left_inv := fun x => by cases x <;> rfl
      right_inv := fun x => by rcases x with _ | ⟨_, _⟩ <;> rfl }
  e1.trans ((Equiv.sumCongr (Equiv.refl _) finProdFinEquiv).trans finSumFinEquiv)

private def ptcZeroAdj : PTCZeroV → PTCZeroV → Prop
  | _, .inV _ => False
  | u, .tree b h => ∃ bit : Bool, u = match fanInChild 256 h bit with
      | .inl h' => .tree b h'
      | .inr i => .inV i

private lemma wf_ptcZeroAdj : WellFounded ptcZeroAdj := by
  let rank : PTCZeroV → ℕ
    | .inV _ => 0
    | .tree _ h => 256 - h.val
  refine Subrelation.wf (r := InvImage (· < ·) rank) (fun {u v} huv => ?_)
    (InvImage.wf rank Nat.lt_wfRel.wf)
  cases v with
  | inV _ => exact False.elim huv
  | tree b h =>
    rcases huv with ⟨bit, rfl⟩
    dsimp only [InvImage, fanInChild]
    by_cases hc : 2 * (h.val + 1) + (if bit then 1 else 0) < 256
    · simp only [hc, ↓reduceDIte, rank]; omega
    · simp only [hc, ↓reduceDIte, rank]; omega

private lemma exists_last_lt_of_ex {f : ℕ → ℕ} {a b K : ℕ}
    (hex : ∃ t, a ≤ t ∧ t ≤ b ∧ f t < K) :
    ∃ t_last, a ≤ t_last ∧ t_last ≤ b ∧ f t_last < K ∧
      ∀ t, t_last < t → t ≤ b → K ≤ f t := by
  obtain ⟨t0, ht0a, ht0b, ht0⟩ := hex
  obtain ⟨tl, h1, h2, h3, h4⟩ := exists_last_lt ht0b ht0
  exact ⟨tl, by omega, h2, h3, h4⟩

private def ptcZeroMappedAdj (u v : Fin 65536) : Prop :=
  ptcZeroAdj (ptcZeroEquiv.symm u) (ptcZeroEquiv.symm v)

private def ptcZeroIn (i : Fin 256) : Fin 65536 := ptcZeroEquiv (.inV i)

private def ptcZeroOut (b : Fin 256) : Fin 65536 := ptcZeroEquiv (.tree b ⟨0, by decide⟩)

private theorem ptcZeroIn_inj : Function.Injective ptcZeroIn := fun _ _ h => by
  have h' := ptcZeroEquiv.injective h; cases h'; rfl

private theorem ptcZeroOut_inj : Function.Injective ptcZeroOut := fun _ _ h => by
  have h' := ptcZeroEquiv.injective h; cases h'; rfl

private theorem ptcZero_indeg_le (v : Fin 65536) :
    {u | ptcZeroMappedAdj u v}.ncard ≤ 2 := by
  let e := ptcZeroEquiv
  cases hv : e.symm v with
  | inV i =>
    have hemp : ({u | ptcZeroMappedAdj u v} : Set (Fin 65536)) = ∅ := by
      ext u; simp [ptcZeroMappedAdj, e, hv, ptcZeroAdj]
    rw [hemp, Set.ncard_empty]
    omega
  | tree b h =>
    let c0 := e (match fanInChild 256 h false with | .inl h' => .tree b h' | .inr i => .inV i)
    let c1 := e (match fanInChild 256 h true with | .inl h' => .tree b h' | .inr i => .inV i)
    refine ncard_subset_pair_le (a := c0) (b := c1) fun u hu => ?_
    dsimp only [Set.mem_ofPred_eq, ptcZeroMappedAdj] at hu
    change ptcZeroAdj (e.symm u) (e.symm v) at hu
    rw [hv] at hu
    rcases hu with ⟨bit, hu_eq⟩
    rw [← e.apply_symm_apply u, hu_eq]
    cases bit
    · exact Or.inl rfl
    · exact Or.inr rfl

private theorem ptcZero_single_placed (tr : PebblingTrace ⟨ptcZeroMappedAdj⟩) {a b0 : ℕ}
    (hb0 : b0 ≤ tr.len) (hcfg : (tr.cfg a).card ≤ 6) (y : Fin 256)
    (hy_notU : ∀ h, ptcZeroEquiv (.tree y h) ∉ tr.cfg a) (hy_pl : IsPlaced tr a b0 (ptcZeroOut y)) :
    42 ≤ (placedSet tr a b0 ptcZeroIn).card := by
  let miss : Finset (Fin 256) := Finset.univ.filter fun i => ptcZeroIn i ∈ tr.cfg a
  have hmiss_le : miss.card ≤ 6 := by
    have h1 : miss.card ≤ (tr.cfg a).card :=
      Finset.card_le_card_of_injOn ptcZeroIn (fun _ hi => (Finset.mem_filter.1 hi).2)
        fun _ _ _ _ h => ptcZeroIn_inj h
    omega
  have hsub : Finset.univ \ miss ⊆ placedSet tr a b0 ptcZeroIn := by
    intro i hi
    have hi_not : ptcZeroIn i ∉ tr.cfg a := fun hm =>
      (Finset.mem_sdiff.1 hi).2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hm⟩)
    have hpath := fanInAvoiding (G := ⟨ptcZeroMappedAdj⟩) (by decide : 2 ≤ 256)
      (fun h => ptcZeroEquiv (.tree y h)) ptcZeroIn
      (fun h bit => by
        have h0 : ptcZeroMappedAdj
            (ptcZeroEquiv (match fanInChild 256 h bit with
              | .inl h' => .tree y h' | .inr l => .inV l))
            (ptcZeroEquiv (.tree y h)) := by
          simpa only [ptcZeroMappedAdj, Equiv.symm_apply_apply] using
            (show ptcZeroAdj _ (.tree y h) from ⟨bit, rfl⟩)
        cases hfc : fanInChild 256 h bit <;> simpa only [hfc, ptcZeroIn] using h0)
      hy_notU i hi_not
    exact (mem_placedSet tr a b0 ptcZeroIn i).2 (avoidingPath_isPlaced tr hb0 hpath hy_pl)
  have hdiff : (Finset.univ \ miss : Finset (Fin 256)).card = 256 - miss.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
  calc 42 ≤ 256 - 6 := by decide
    _ ≤ 256 - miss.card := Nat.sub_le_sub_left hmiss_le 256
    _ = (Finset.univ \ miss : Finset (Fin 256)).card := hdiff.symm
    _ ≤ (placedSet tr a b0 ptcZeroIn).card := Finset.card_le_card hsub

private theorem ptcZero_exists_clean_tree (c : Finset (Fin 65536)) (S : Finset (Fin 256))
    (hlt : c.card < S.card) :
    ∃ y ∈ S, ∀ h : Fin 255, ptcZeroEquiv (.tree y h) ∉ c := by
  classical
  have hbad := card_filter_exists_le S c (fun y (h : Fin 255) => ptcZeroEquiv (.tree y h))
    fun _ _ _ _ h => by have h' := ptcZeroEquiv.injective h; injection h'
  by_contra hnone
  push Not at hnone
  have hsub : S ⊆ S.filter fun y => ∃ h : Fin 255, ptcZeroEquiv (.tree y h) ∈ c :=
    fun y hy => Finset.mem_filter.2 ⟨hy, hnone y hy⟩
  have := (Finset.card_le_card hsub).trans hbad
  omega

private theorem ptcZero_interval_prop (tr : PebblingTrace ⟨ptcZeroMappedAdj⟩) {a b : ℕ}
    (_hab : a ≤ b) (hblen : b ≤ tr.len) (hcfg : (tr.cfg a).card ≤ 3 * 2 ^ 0)
    (hout : 14 * 2 ^ 0 ≤ (placedSet tr a b ptcZeroOut).card) :
    ∃ t₁ t₂, a ≤ t₁ ∧ t₁ < t₂ ∧ t₂ ≤ b ∧
      (∀ t, t₁ < t → t ≤ t₂ → 2 ^ 0 ≤ (tr.cfg t).card) ∧
      42 * 2 ^ 0 ≤ (placedSet tr t₁ t₂ ptcZeroIn).card := by
  obtain ⟨y, hyS, hy_clean⟩ := ptcZero_exists_clean_tree (tr.cfg a)
    (placedSet tr a b ptcZeroOut) (by omega)
  obtain ⟨ty, hty1, hty2, hmv⟩ := (mem_placedSet tr a b ptcZeroOut y).1 hyS
  have hty_pos : 1 ≤ (tr.cfg (ty + 1)).card := by
    have hstep := tr.step_spec ty (by omega)
    rw [hmv] at hstep
    generalize hc' : tr.cfg (ty + 1) = c' at hstep
    cases hstep with
    | place => exact Finset.card_pos.2 ⟨ptcZeroOut y, Finset.mem_insert_self _ _⟩
  have ht1_ex : ∃ t1, a ≤ t1 ∧ t1 ≤ ty ∧ (tr.cfg t1).card ≤ 3 ∧
      (∀ h, ptcZeroEquiv (.tree y h) ∉ tr.cfg t1) ∧
      (∀ t, t1 < t → t ≤ ty → 1 ≤ (tr.cfg t).card) := by
    by_cases hlow : ∃ t, a ≤ t ∧ t ≤ ty ∧ (tr.cfg t).card < 1
    · obtain ⟨t1, ht1a, ht1b, ht1c, ht1ge⟩ := exists_last_lt_of_ex hlow
      have hemp : tr.cfg t1 = ∅ := Finset.card_eq_zero.1 (by omega)
      exact ⟨t1, ht1a, ht1b, by omega, fun h => by simp [hemp], ht1ge⟩
    · push Not at hlow
      exact ⟨a, le_rfl, hty1, by omega, hy_clean, fun t _ htb => hlow t (by omega) htb⟩
  obtain ⟨t1, ht1a, ht1y, ht1c, hy_t1, ht1_ge⟩ := ht1_ex
  have ht2_ex : ∃ t2, ty + 1 ≤ t2 ∧ t2 ≤ b ∧
      ∀ t, ty + 1 ≤ t → t ≤ t2 → 1 ≤ (tr.cfg t).card := by
    by_cases hdrop : ∃ t, ty + 1 ≤ t ∧ t ≤ b ∧ (tr.cfg t).card < 1
    · obtain ⟨td, hda, hdb, hdc, hdge⟩ := exists_first_lt (by omega : ty + 1 ≤ b) hdrop
      have hne : td ≠ ty + 1 := fun h => by subst h; omega
      exact ⟨td - 1, by omega, by omega, fun t h1 h2 => hdge t h1 (by omega)⟩
    · push Not at hdrop
      exact ⟨b, by omega, le_rfl, fun t h1 h2 => hdrop t h1 h2⟩
  obtain ⟨t2, ht2y, ht2b, ht2_ge⟩ := ht2_ex
  refine ⟨t1, t2, ht1a, by omega, ht2b, fun t ht1t htt2 => ?_, ?_⟩
  · by_cases hle : t ≤ ty
    · exact ht1_ge t ht1t hle
    · exact ht2_ge t (by omega) htt2
  · have hpl := ptcZero_single_placed tr (b0 := t2) (by omega) (by omega) y hy_t1
      ⟨ty, ht1y, by omega, hmv⟩
    simpa using hpl

private noncomputable def ptcDataZero : PTCData 0 :=
  { nV := 65536
    nV_ge := by decide
    nV_le := by decide
    adj := ptcZeroMappedAdj
    wf := Subrelation.wf (fun h => h) (InvImage.wf ptcZeroEquiv.symm wf_ptcZeroAdj)
    indeg_le := ptcZero_indeg_le
    inV := ptcZeroIn
    outV := ptcZeroOut
    inV_inj := ptcZeroIn_inj
    outV_inj := ptcZeroOut_inj
    in_src := fun i u hadj => by
      dsimp only [ptcZeroMappedAdj, ptcZeroIn] at hadj
      rw [ptcZeroEquiv.symm_apply_apply] at hadj
      exact hadj
    conc_prop := fun tr {a b} _ hblen hcfg hout => by
      obtain ⟨y, hyS, hy_clean⟩ := ptcZero_exists_clean_tree (tr.cfg a)
        (placedSet tr a b ptcZeroOut) (by omega)
      exact ptcZero_single_placed tr hblen hcfg y hy_clean
        ((mem_placedSet tr a b ptcZeroOut y).1 hyS)
    interval_prop := ptcZero_interval_prop }

private def ptcStepSize (m nSub nSC : ℕ) : ℕ :=
  2 * m + m * 15 + m * 15 + nSub + nSC + nSub + 2 * m * 7 + 2 * m * 7 + 2 * m

private inductive PTCStepV (m nSub nSC : ℕ) : Type
  | inV (i : Fin (2 * m))
  | eIn1 (i : Fin m) (h : Fin 15)
  | eIn2 (i : Fin m) (h : Fin 15)
  | g1 (v : Fin nSub)
  | sc (v : Fin nSC)
  | g2 (v : Fin nSub)
  | eOut1 (j : Fin (2 * m)) (h : Fin 7)
  | eOut2 (j : Fin (2 * m)) (h : Fin 7)
  | outV (j : Fin (2 * m))
  deriving DecidableEq

private def ptcStepEquiv (m nSub nSC : ℕ) :
    PTCStepV m nSub nSC ≃ Fin (ptcStepSize m nSub nSC) :=
  let e1 : PTCStepV m nSub nSC ≃
      ((((((((Fin (2 * m) ⊕ (Fin m × Fin 15)) ⊕ (Fin m × Fin 15)) ⊕ Fin nSub) ⊕
        Fin nSC) ⊕ Fin nSub) ⊕ (Fin (2 * m) × Fin 7)) ⊕ (Fin (2 * m) × Fin 7)) ⊕
        Fin (2 * m)) :=
    { toFun
        | .inV i => .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl i)))))))
        | .eIn1 i h => .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr (i, h))))))))
        | .eIn2 i h => .inl (.inl (.inl (.inl (.inl (.inl (.inr (i, h)))))))
        | .g1 v => .inl (.inl (.inl (.inl (.inl (.inr v)))))
        | .sc v => .inl (.inl (.inl (.inl (.inr v))))
        | .g2 v => .inl (.inl (.inl (.inr v)))
        | .eOut1 j h => .inl (.inl (.inr (j, h)))
        | .eOut2 j h => .inl (.inr (j, h))
        | .outV j => .inr j
      invFun
        | .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl i))))))) => .inV i
        | .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr p))))))) => .eIn1 p.1 p.2
        | .inl (.inl (.inl (.inl (.inl (.inl (.inr p)))))) => .eIn2 p.1 p.2
        | .inl (.inl (.inl (.inl (.inl (.inr v))))) => .g1 v
        | .inl (.inl (.inl (.inl (.inr v)))) => .sc v
        | .inl (.inl (.inl (.inr v))) => .g2 v
        | .inl (.inl (.inr p)) => .eOut1 p.1 p.2
        | .inl (.inr p) => .eOut2 p.1 p.2
        | .inr j => .outV j
      left_inv := fun x => by cases x <;> rfl
      right_inv := fun x => by
        rcases x with (((((((_ | ⟨_, _⟩) | ⟨_, _⟩) | _) | _) | _) | ⟨_, _⟩) | ⟨_, _⟩) | _ <;> rfl }
  let eProd :=
    Equiv.sumCongr
      (Equiv.sumCongr
        (Equiv.sumCongr
          (Equiv.sumCongr
            (Equiv.sumCongr
              (Equiv.sumCongr
                (Equiv.sumCongr
                  (Equiv.sumCongr (Equiv.refl _) finProdFinEquiv)
                  finProdFinEquiv)
                (Equiv.refl _))
              (Equiv.refl _))
            (Equiv.refl _))
          finProdFinEquiv)
        finProdFinEquiv)
      (Equiv.refl _)
  let s1 := finSumFinEquiv (m := 2 * m) (n := m * 15)
  let s2 := (Equiv.sumCongr s1 (Equiv.refl _)).trans (finSumFinEquiv (n := m * 15))
  let s3 := (Equiv.sumCongr s2 (Equiv.refl _)).trans (finSumFinEquiv (n := nSub))
  let s4 := (Equiv.sumCongr s3 (Equiv.refl _)).trans (finSumFinEquiv (n := nSC))
  let s5 := (Equiv.sumCongr s4 (Equiv.refl _)).trans (finSumFinEquiv (n := nSub))
  let s6 := (Equiv.sumCongr s5 (Equiv.refl _)).trans (finSumFinEquiv (n := 2 * m * 7))
  let s7 := (Equiv.sumCongr s6 (Equiv.refl _)).trans (finSumFinEquiv (n := 2 * m * 7))
  let s8 := (Equiv.sumCongr s7 (Equiv.refl _)).trans (finSumFinEquiv (n := 2 * m))
  (e1.trans eProd).trans s8

private instance (m nSub nSC : ℕ) : Fintype (PTCStepV m nSub nSC) :=
  Fintype.ofEquiv _ (ptcStepEquiv m nSub nSC).symm

private def ptcStepAdj {d : ℕ} (sub : PTCData d) (sc12 : SCData (256 * 2 ^ d))
    (fIn : Fin (256 * 2 ^ d) → Fin 16 → Fin (2 * (256 * 2 ^ d)))
    (fOut : Fin (2 * (256 * 2 ^ d)) → Fin 8 → Fin (256 * 2 ^ d)) :
    PTCStepV (256 * 2 ^ d) sub.nV sc12.nV →
      PTCStepV (256 * 2 ^ d) sub.nV sc12.nV → Prop
  | _, .inV _ => False
  | u, .eIn1 i h => ∃ bit : Bool, u = match fanInChild 16 h bit with
      | .inl h' => .eIn1 i h'
      | .inr b' => .inV (fIn i b')
  | u, .eIn2 i h => ∃ bit : Bool, u = match fanInChild 16 h bit with
      | .inl h' => .eIn2 i h'
      | .inr b' => .inV (fIn i b')
  | u, .g1 v => (∃ u', u = .g1 u' ∧ sub.adj u' v) ∨
      (∃ i : Fin (256 * 2 ^ d), v = sub.inV i ∧ u = .eIn1 i ⟨0, by decide⟩)
  | u, .sc v => (∃ u', u = .sc u' ∧ sc12.adj u' v) ∨
      (∃ i : Fin (256 * 2 ^ d),
        v = ⟨i.val, by have := i.isLt; have := sc12.hm2; omega⟩ ∧ u = .g1 (sub.outV i))
  | u, .g2 v => (∃ u', u = .g2 u' ∧ sub.adj u' v) ∨
      (∃ i : Fin (256 * 2 ^ d), v = sub.inV i ∧
        (u = .eIn2 i ⟨0, by decide⟩ ∨
          u = .sc ⟨256 * 2 ^ d + i.val, by have := i.isLt; have := sc12.hm2; omega⟩))
  | u, .eOut1 j h => ∃ bit : Bool, u = match fanInChild 8 h bit with
      | .inl h' => .eOut1 j h'
      | .inr b' => .g1 (sub.outV (fOut j b'))
  | u, .eOut2 j h => ∃ bit : Bool, u = match fanInChild 8 h bit with
      | .inl h' => .eOut2 j h'
      | .inr b' => .g2 (sub.outV (fOut j b'))
  | u, .outV j => u = .eOut1 j ⟨0, by decide⟩ ∨ u = .eOut2 j ⟨0, by decide⟩

private lemma wf_ptcStepAdj {d : ℕ} (sub : PTCData d) (sc12 : SCData (256 * 2 ^ d))
    (fIn : Fin (256 * 2 ^ d) → Fin 16 → Fin (2 * (256 * 2 ^ d)))
    (fOut : Fin (2 * (256 * 2 ^ d)) → Fin 8 → Fin (256 * 2 ^ d)) :
    WellFounded (ptcStepAdj sub sc12 fIn fOut) := by
  let adj := ptcStepAdj sub sc12 fIn fOut
  have h_inV : ∀ i, Acc adj (.inV i) := fun i => Acc.intro _ fun _ h => False.elim h
  have h_eIn : ∀ (flag : Bool) i (h : Fin 15),
      Acc adj (if flag then .eIn1 i h else .eIn2 i h) := fun flag i h =>
    acc_fanIn adj 16 (fun h' => if flag then .eIn1 i h' else .eIn2 i h')
      (fun b => .inV (fIn i b))
      (fun _ _ hu => by
        cases flag <;> dsimp only [adj, ptcStepAdj] at hu <;> rcases hu with ⟨bit, rfl⟩ <;>
          exact ⟨bit, by cases fanInChild 16 _ bit <;> rfl⟩)
      (fun b => h_inV (fIn i b)) 15 h (by omega)
  have h_g1 : ∀ v, Acc adj (.g1 v) := fun v => by
    induction v using sub.wf.induction with
    | h v ih =>
      exact Acc.intro _ fun u hu => by
        rcases hu with ⟨u', rfl, hu'⟩ | ⟨i, rfl, rfl⟩
        · exact ih u' hu'
        · exact h_eIn true i _
  have h_sc : ∀ v, Acc adj (.sc v) := fun v => by
    induction v using sc12.wf.induction with
    | h v ih =>
      exact Acc.intro _ fun u hu => by
        rcases hu with ⟨u', rfl, hu'⟩ | ⟨i, _, rfl⟩
        · exact ih u' hu'
        · exact h_g1 _
  have h_g2 : ∀ v, Acc adj (.g2 v) := fun v => by
    induction v using sub.wf.induction with
    | h v ih =>
      exact Acc.intro _ fun u hu => by
        rcases hu with ⟨u', rfl, hu'⟩ | ⟨i, rfl, rfl | rfl⟩
        · exact ih u' hu'
        · exact h_eIn false i _
        · exact h_sc _
  have h_eOut : ∀ (flag : Bool) j (h : Fin 7),
      Acc adj (if flag then .eOut1 j h else .eOut2 j h) := fun flag j h =>
    acc_fanIn adj 8 (fun h' => if flag then .eOut1 j h' else .eOut2 j h')
      (fun b => if flag then .g1 (sub.outV (fOut j b)) else .g2 (sub.outV (fOut j b)))
      (fun _ _ hu => by
        cases flag <;> dsimp only [adj, ptcStepAdj] at hu <;> rcases hu with ⟨bit, rfl⟩ <;>
          exact ⟨bit, by cases fanInChild 8 _ bit <;> rfl⟩)
      (fun b => by cases flag <;> [exact h_g2 _; exact h_g1 _]) 7 h (by omega)
  have h_outV : ∀ j, Acc adj (.outV j) := fun j =>
    Acc.intro _ fun u hu => by
      rcases hu with rfl | rfl
      · exact h_eOut true j _
      · exact h_eOut false j _
  exact ⟨fun v => by
    cases v with
    | inV i => exact h_inV i
    | eIn1 i h => exact h_eIn true i h
    | eIn2 i h => exact h_eIn false i h
    | g1 v => exact h_g1 v
    | sc v => exact h_sc v
    | g2 v => exact h_g2 v
    | eOut1 j h => exact h_eOut true j h
    | eOut2 j h => exact h_eOut false j h
    | outV j => exact h_outV j⟩

private lemma ncard_image_subset_le {V W : Type*} [Finite W]
    (f : W → V) (hf : Function.Injective f) (S : Set V) (T : Set W)
    (hsub : S ⊆ f '' T) {k : ℕ} (hk : T.ncard ≤ k) : S.ncard ≤ k := by
  have hfin : (f '' T).Finite := Set.Finite.image f (Set.toFinite T)
  refine (Set.ncard_le_ncard hsub hfin).trans ?_
  rwa [Set.ncard_image_of_injective _ hf]

private lemma ncard_step_noninput_le {V W I : Type*} [Finite W]
    (f : W → V) (hf : Function.Injective f) (adjW : W → W → Prop)
    (v : W) (inPred : I → W → Prop) (P : I → V → Prop) (hv : ¬ ∃ i, inPred i v)
    (hind : {u' | adjW u' v}.ncard ≤ 2) :
    {u | (∃ u', u = f u' ∧ adjW u' v) ∨ ∃ i, inPred i v ∧ P i u}.ncard ≤ 2 :=
  ncard_image_subset_le f hf _ {u' | adjW u' v}
    (fun _ hu => by
      rcases hu with ⟨u', rfl, hu'⟩ | ⟨i, hi, _⟩
      · exact ⟨u', hu', rfl⟩
      · exact absurd ⟨i, hi⟩ hv)
    hind

private lemma indeg_ptcStepAdj {d : ℕ} (sub : PTCData d) (sc12 : SCData (256 * 2 ^ d))
    (fIn : Fin (256 * 2 ^ d) → Fin 16 → Fin (2 * (256 * 2 ^ d)))
    (fOut : Fin (2 * (256 * 2 ^ d)) → Fin 8 → Fin (256 * 2 ^ d))
    (v : PTCStepV (256 * 2 ^ d) sub.nV sc12.nV) :
    {u | ptcStepAdj sub sc12 fIn fOut u v}.ncard ≤ 2 := by
  let V := PTCStepV (256 * 2 ^ d) sub.nV sc12.nV
  cases v with
  | inV i =>
    have hemp : ({u | ptcStepAdj sub sc12 fIn fOut u (.inV i)} : Set V) = ∅ := by
      ext u
      simp [ptcStepAdj]
    rw [hemp, Set.ncard_empty]
    exact Nat.zero_le _
  | eIn1 i h =>
    refine ncard_fanInChild_eq_le_two h
      (Sum.elim (.eIn1 i) fun b' => .inV (fIn i b')) _
      fun _ ⟨bit, hbit⟩ => ⟨bit, hbit.trans (by cases fanInChild 16 h bit <;> rfl)⟩
  | eIn2 i h =>
    refine ncard_fanInChild_eq_le_two h
      (Sum.elim (.eIn2 i) fun b' => .inV (fIn i b')) _
      fun _ ⟨bit, hbit⟩ => ⟨bit, hbit.trans (by cases fanInChild 16 h bit <;> rfl)⟩
  | g1 v =>
    by_cases hv : ∃ i, v = sub.inV i
    · obtain ⟨i, rfl⟩ := hv
      refine ncard_subset_pair_le (a := .eIn1 i ⟨0, by decide⟩) (b := .eIn1 i ⟨0, by decide⟩)
        fun u hu => ?_
      rcases hu with ⟨u', rfl, hu'⟩ | ⟨j, hj, rfl⟩
      · exact absurd hu' (sub.in_src i u')
      · obtain rfl := sub.inV_inj hj
        exact Or.inl rfl
    · exact ncard_step_noninput_le PTCStepV.g1 (fun _ _ h => PTCStepV.g1.inj h)
        sub.adj v (fun i w => w = sub.inV i) (fun i u => u = .eIn1 i ⟨0, by decide⟩) hv
        (sub.indeg_le v)
  | sc v =>
    by_cases hv : ∃ i : Fin (256 * 2 ^ d),
        v = ⟨i.val, by linarith [i.isLt, sc12.hm2]⟩
    · obtain ⟨i, rfl⟩ := hv
      refine ncard_subset_pair_le (a := .g1 (sub.outV i)) (b := .g1 (sub.outV i)) fun u hu => ?_
      rcases hu with ⟨u', rfl, hu'⟩ | ⟨j, hj, rfl⟩
      · exact absurd hu' (sc12.in_src i u')
      · have hij : i = j := Fin.ext (congrArg (Fin.val : Fin sc12.nV → ℕ) hj)
        subst hij
        exact Or.inl rfl
    · exact ncard_step_noninput_le PTCStepV.sc (fun _ _ h => PTCStepV.sc.inj h)
        sc12.adj v (fun (i : Fin (256 * 2 ^ d)) w =>
          w = ⟨i.val, by linarith [i.isLt, sc12.hm2]⟩)
        (fun i u => u = .g1 (sub.outV i)) hv (sc12.indeg_le v)
  | g2 v =>
    by_cases hv : ∃ i, v = sub.inV i
    · obtain ⟨i, rfl⟩ := hv
      refine ncard_subset_pair_le (a := .eIn2 i ⟨0, by decide⟩)
        (b := .sc ⟨256 * 2 ^ d + i.val, by linarith [i.isLt, sc12.hm2]⟩) fun u hu => ?_
      rcases hu with ⟨u', rfl, hu'⟩ | ⟨j, hj, hju⟩
      · exact absurd hu' (sub.in_src i u')
      · obtain rfl := sub.inV_inj hj
        exact hju
    · exact ncard_step_noninput_le PTCStepV.g2 (fun _ _ h => PTCStepV.g2.inj h)
        sub.adj v (fun i w => w = sub.inV i)
        (fun i u => u = .eIn2 i ⟨0, by decide⟩ ∨
          u = .sc ⟨256 * 2 ^ d + i.val, by linarith [i.isLt, sc12.hm2]⟩) hv
        (sub.indeg_le v)
  | eOut1 j h =>
    refine ncard_fanInChild_eq_le_two h
      (Sum.elim (.eOut1 j) fun b' => .g1 (sub.outV (fOut j b'))) _
      fun _ ⟨bit, hbit⟩ => ⟨bit, hbit.trans (by cases fanInChild 8 h bit <;> rfl)⟩
  | eOut2 j h =>
    refine ncard_fanInChild_eq_le_two h
      (Sum.elim (.eOut2 j) fun b' => .g2 (sub.outV (fOut j b'))) _
      fun _ ⟨bit, hbit⟩ => ⟨bit, hbit.trans (by cases fanInChild 8 h bit <;> rfl)⟩
  | outV j =>
    refine ncard_subset_pair_le (a := .eOut1 j ⟨0, by decide⟩) (b := .eOut2 j ⟨0, by decide⟩)
      fun u hu => hu

private def ptcMappedAdj {d : ℕ} (sub : PTCData d) (sc12 : SCData (256 * 2 ^ d))
    (fIn : Fin (256 * 2 ^ d) → Fin 16 → Fin (2 * (256 * 2 ^ d)))
    (fOut : Fin (2 * (256 * 2 ^ d)) → Fin 8 → Fin (256 * 2 ^ d))
    {nV : ℕ} (e : PTCStepV (256 * 2 ^ d) sub.nV sc12.nV ≃ Fin nV)
    (u v : Fin nV) : Prop :=
  ptcStepAdj sub sc12 fIn fOut (e.symm u) (e.symm v)

private lemma ptcMappedAdj_of_step {d nV : ℕ} {sub : PTCData d} {sc12 : SCData (256 * 2 ^ d)}
    {fIn : Fin (256 * 2 ^ d) → Fin 16 → Fin (2 * (256 * 2 ^ d))}
    {fOut : Fin (2 * (256 * 2 ^ d)) → Fin 8 → Fin (256 * 2 ^ d)}
    {e : PTCStepV (256 * 2 ^ d) sub.nV sc12.nV ≃ Fin nV}
    {u v : PTCStepV (256 * 2 ^ d) sub.nV sc12.nV}
    (h : ptcStepAdj sub sc12 fIn fOut u v) :
    ptcMappedAdj sub sc12 fIn fOut e (e u) (e v) := by
  dsimp only [ptcMappedAdj]
  rwa [e.symm_apply_apply, e.symm_apply_apply]

private lemma card_inter_add_card_inter_le_of_disjoint {α : Type*} [DecidableEq α]
    (A S₁ S₂ : Finset α) (hdisj : Disjoint S₁ S₂) :
    (A ∩ S₁).card + (A ∩ S₂).card ≤ A.card := by
  have hdisj' : Disjoint (A ∩ S₁) (A ∩ S₂) :=
    hdisj.mono Finset.inter_subset_right Finset.inter_subset_right
  rw [← Finset.card_union_of_disjoint hdisj']
  exact Finset.card_le_card (Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left)

private lemma placedSet_card_cast {nV m₁ m₂ : ℕ} {G : Digraph (Fin nV)}
    (h : m₁ = m₂) (tr : PebblingTrace G) (a b : ℕ) (f : Fin m₁ → Fin nV) :
    (placedSet tr a b fun i : Fin m₂ => f (Fin.cast h.symm i)).card =
      (placedSet tr a b f).card := by
  refine Finset.card_bij (fun i _ => Fin.cast h.symm i) ?_ ?_ ?_
  · intro i hi
    rw [mem_placedSet] at hi ⊢
    exact hi
  · intro i1 _ i2 _ heq
    exact Fin.ext (congrArg (Fin.val : Fin m₁ → ℕ) heq)
  · intro j hj
    refine ⟨Fin.cast h j, ?_, Fin.ext rfl⟩
    rw [mem_placedSet] at hj ⊢
    exact hj

private def ptcStepSub {m nSub nSC : ℕ} : Bool → Fin nSub → PTCStepV m nSub nSC
  | true, v => .g1 v
  | false, v => .g2 v

private def ptcStepEOut {m nSub nSC : ℕ} :
    Bool → Fin (2 * m) → Fin (8 - 1) → PTCStepV m nSub nSC
  | true, j, h => .eOut1 j h
  | false, j, h => .eOut2 j h

private def ptcStepEIn {m nSub nSC : ℕ} :
    Bool → Fin m → Fin (16 - 1) → PTCStepV m nSub nSC
  | true, i, h => .eIn1 i h
  | false, i, h => .eIn2 i h

private def ptcStepSidePred {m nSub nSC : ℕ} (side : Bool) : PTCStepV m nSub nSC → Bool
  | .eOut1 _ _ | .g1 _ | .eIn1 _ _ => side
  | .eOut2 _ _ | .g2 _ | .eIn2 _ _ => !side
  | _ => false

private lemma ptcStepSub_inj {m nSub nSC : ℕ} (side : Bool) :
    Function.Injective (ptcStepSub (m := m) (nSub := nSub) (nSC := nSC) side) := by
  cases side
  · exact fun _ _ h => PTCStepV.g2.inj h
  · exact fun _ _ h => PTCStepV.g1.inj h

private lemma ptcStepEOut_inj {m nSub nSC : ℕ} (side : Bool) :
    Function.Injective (fun p : Fin (2 * m) × Fin (8 - 1) =>
      ptcStepEOut (m := m) (nSub := nSub) (nSC := nSC) side p.1 p.2) := by
  cases side <;> intro ⟨j1, h1⟩ ⟨j2, h2⟩ h <;> injection h with hj hh <;> exact Prod.ext hj hh

private lemma ptcStepEIn_inj {m nSub nSC : ℕ} (side : Bool) :
    Function.Injective (fun p : Fin m × Fin (16 - 1) =>
      ptcStepEIn (m := m) (nSub := nSub) (nSC := nSC) side p.1 p.2) := by
  cases side <;> intro ⟨i1, h1⟩ ⟨i2, h2⟩ h <;> injection h with hi hh <;> exact Prod.ext hi hh

private lemma ptcStepSub_adj {d nV : ℕ} {sub : PTCData d} {sc12 : SCData (256 * 2 ^ d)}
    {fIn : Fin (256 * 2 ^ d) → Fin 16 → Fin (2 * (256 * 2 ^ d))}
    {fOut : Fin (2 * (256 * 2 ^ d)) → Fin 8 → Fin (256 * 2 ^ d)}
    {e : PTCStepV (256 * 2 ^ d) sub.nV sc12.nV ≃ Fin nV} (side : Bool)
    {u v : Fin sub.nV} (h : sub.adj u v) :
    ptcMappedAdj sub sc12 fIn fOut e (e (ptcStepSub side u)) (e (ptcStepSub side v)) := by
  cases side <;> exact ptcMappedAdj_of_step (Or.inl ⟨u, rfl, h⟩)

private lemma ptcSub_conc {d nV : ℕ} (sub : PTCData d) {G : Digraph (Fin nV)}
    (tr : PebblingTrace G) {a0 b0 : ℕ} (hab : a0 ≤ b0) (hb0 : b0 ≤ tr.len)
    (eSub : Fin sub.nV → Fin nV) (heSub_inj : Function.Injective eSub)
    (heSub_adj : ∀ u v, sub.adj u v → G.Adj (eSub u) (eSub v))
    (hcfg : (tr.cfg a0 ∩ Finset.univ.image eSub).card ≤ 6 * 2 ^ d)
    (hout : 14 * 2 ^ d ≤ (placedSet tr a0 b0 fun j => eSub (sub.outV j)).card) :
    42 * 2 ^ d ≤ (placedSet tr a0 b0 fun i => eSub (sub.inV i)).card := by
  let subTr := tr.restrict (H := ⟨sub.adj⟩) eSub heSub_inj heSub_adj
  have hcfg0 : (subTr.cfg a0).card ≤ 6 * 2 ^ d := by
    rwa [PebblingTrace.restrict_cfg_card]
  have hout0 : 14 * 2 ^ d ≤ (placedSet subTr a0 b0 sub.outV).card := by
    rwa [PebblingTrace.restrict_placedSet]
  have hconc := sub.conc_prop subTr hab hb0 hcfg0 hout0
  rwa [PebblingTrace.restrict_placedSet] at hconc

private lemma ptcSub_interval {d nV : ℕ} (sub : PTCData d) {G : Digraph (Fin nV)}
    (tr : PebblingTrace G) {a0 b0 : ℕ} (hab : a0 ≤ b0) (hb0 : b0 ≤ tr.len)
    (eSub : Fin sub.nV → Fin nV) (heSub_inj : Function.Injective eSub)
    (heSub_adj : ∀ u v, sub.adj u v → G.Adj (eSub u) (eSub v))
    (hcfg : (tr.cfg a0 ∩ Finset.univ.image eSub).card ≤ 3 * 2 ^ d)
    (hout : 14 * 2 ^ d ≤ (placedSet tr a0 b0 fun j => eSub (sub.outV j)).card) :
    ∃ w1 w2, a0 ≤ w1 ∧ w1 < w2 ∧ w2 ≤ b0 ∧
      (∀ t, w1 < t → t ≤ w2 → 2 ^ d ≤ (tr.cfg t ∩ Finset.univ.image eSub).card) ∧
      42 * 2 ^ d ≤ (placedSet tr w1 w2 fun i => eSub (sub.inV i)).card := by
  let subTr := tr.restrict (H := ⟨sub.adj⟩) eSub heSub_inj heSub_adj
  have hcfg0 : (subTr.cfg a0).card ≤ 3 * 2 ^ d := by
    rwa [PebblingTrace.restrict_cfg_card]
  have hout0 : 14 * 2 ^ d ≤ (placedSet subTr a0 b0 sub.outV).card := by
    rwa [PebblingTrace.restrict_placedSet]
  obtain ⟨w1, w2, hw1, hw12, hw2, hcard_sub, hin_sub⟩ :=
    sub.interval_prop subTr hab hb0 hcfg0 hout0
  refine ⟨w1, w2, hw1, hw12, hw2, fun t ht1 ht2 => ?_, ?_⟩
  · simpa only [subTr, PebblingTrace.restrict_cfg_card] using hcard_sub t ht1 ht2
  · simpa only [subTr, PebblingTrace.restrict_placedSet, Function.comp_def] using hin_sub

private lemma expander_fanIn_placed {V : Type*} [DecidableEq V] {G : Digraph V}
    (tr : PebblingTrace G) {a b L R deg k1 k2 c1 c2 : ℕ} (hb : b ≤ tr.len) (hdeg : 2 ≤ deg)
    (f : Fin L → Fin deg → Fin R)
    (hf : ∀ S : Finset (Fin L), k1 ≤ S.card →
      k2 ≤ (S.biUnion fun x => Finset.univ.image (f x)).card)
    (eL : Fin L → V) (eR : Fin R → V) (eTree : Fin L → Fin (deg - 1) → V)
    (heR : Function.Injective eR)
    (heTree : Function.Injective fun p : Fin L × Fin (deg - 1) => eTree p.1 p.2)
    (htgt : ∀ l, G.Adj (eTree l ⟨0, by omega⟩) (eL l))
    (htree : ∀ l h bit, G.Adj (match fanInChild deg h bit with
      | .inl h' => eTree l h'
      | .inr b' => eR (f l b')) (eTree l h))
    (hL : k1 + (tr.cfg a ∩ Finset.univ.image
      fun p : Fin L × Fin (deg - 1) => eTree p.1 p.2).card ≤ (placedSet tr a b eL).card)
    (hR : (tr.cfg a ∩ Finset.univ.image eR).card ≤ c2) (hc : c1 + c2 ≤ k2) :
    c1 ≤ (placedSet tr a b eR).card := by
  obtain ⟨S', _, hS'_card, hN_card⟩ :=
    bipartite_fanIn_target_placed tr (a := a) hb hdeg f eL eR eTree heR heTree htgt htree
  have h2 := hf S' (by omega)
  omega

private lemma ptcStep_eOut_placed {d nV : ℕ} (sub : PTCData d) (sc12 : SCData (256 * 2 ^ d))
    (fIn : Fin (256 * 2 ^ d) → Fin 16 → Fin (2 * (256 * 2 ^ d)))
    (fOut : Fin (2 * (256 * 2 ^ d)) → Fin 8 → Fin (256 * 2 ^ d))
    (hfOut : ∀ S : Finset (Fin (2 * (256 * 2 ^ d))), 8 * 2 ^ d ≤ S.card →
      26 * 2 ^ d ≤ (S.biUnion fun x => Finset.univ.image (fOut x)).card)
    (e : PTCStepV (256 * 2 ^ d) sub.nV sc12.nV ≃ Fin nV)
    (side : Bool) (tr : PebblingTrace ⟨ptcMappedAdj sub sc12 fIn fOut e⟩)
    (a0 : ℕ) {b0 : ℕ} (hb0 : b0 ≤ tr.len)
    (hout : 8 * 2 ^ d + (tr.cfg a0 ∩ Finset.univ.image
      (fun p : Fin (2 * (256 * 2 ^ d)) × Fin (8 - 1) => e (ptcStepEOut side p.1 p.2))).card ≤
        (placedSet tr a0 b0 fun j => e (.outV j)).card)
    (hcfg : (tr.cfg a0 ∩ Finset.univ.image fun v => e (ptcStepSub side (sub.outV v))).card ≤
        6 * 2 ^ d) :
    20 * 2 ^ d ≤ (placedSet tr a0 b0 fun v => e (ptcStepSub side (sub.outV v))).card :=
  expander_fanIn_placed tr hb0 (by decide) fOut hfOut
    (fun j => e (.outV j)) (fun v => e (ptcStepSub side (sub.outV v)))
    (fun j h => e (ptcStepEOut side j h))
    ((e.injective.comp (ptcStepSub_inj side)).comp sub.outV_inj)
    (e.injective.comp (ptcStepEOut_inj side))
    (fun j => by cases side <;> [exact ptcMappedAdj_of_step (Or.inr rfl);
      exact ptcMappedAdj_of_step (Or.inl rfl)])
    (fun j h bit => by
      cases side <;> cases hfc : fanInChild 8 h bit <;>
        exact ptcMappedAdj_of_step ⟨bit, by simp only [hfc]; rfl⟩)
    hout hcfg (by omega)

private lemma ptcStep_eIn_placed {d nV : ℕ} (sub : PTCData d) (sc12 : SCData (256 * 2 ^ d))
    (fIn : Fin (256 * 2 ^ d) → Fin 16 → Fin (2 * (256 * 2 ^ d)))
    (fOut : Fin (2 * (256 * 2 ^ d)) → Fin 8 → Fin (256 * 2 ^ d))
    (hfIn : ∀ S : Finset (Fin (256 * 2 ^ d)), 20 * 2 ^ d ≤ S.card →
      96 * 2 ^ d ≤ (S.biUnion fun x => Finset.univ.image (fIn x)).card)
    (e : PTCStepV (256 * 2 ^ d) sub.nV sc12.nV ≃ Fin nV)
    (side : Bool) (tr : PebblingTrace ⟨ptcMappedAdj sub sc12 fIn fOut e⟩)
    (a0 : ℕ) {b0 : ℕ} (hb0 : b0 ≤ tr.len)
    (hin : 20 * 2 ^ d + (tr.cfg a0 ∩ Finset.univ.image
      (fun p : Fin (256 * 2 ^ d) × Fin (16 - 1) => e (ptcStepEIn side p.1 p.2))).card ≤
        (placedSet tr a0 b0 fun i => e (ptcStepSub side (sub.inV i))).card)
    (hcfg : (tr.cfg a0 ∩ Finset.univ.image fun i => e (.inV i)).card ≤ 12 * 2 ^ d) :
    84 * 2 ^ d ≤ (placedSet tr a0 b0 fun i => e (.inV i)).card :=
  expander_fanIn_placed tr hb0 (by decide) fIn hfIn
    (fun i => e (ptcStepSub side (sub.inV i))) (fun i => e (.inV i))
    (fun i h => e (ptcStepEIn side i h))
    (e.injective.comp fun _ _ h => PTCStepV.inV.inj h)
    (e.injective.comp (ptcStepEIn_inj side))
    (fun i => by cases side <;> [exact ptcMappedAdj_of_step (Or.inr ⟨i, rfl, Or.inl rfl⟩);
      exact ptcMappedAdj_of_step (Or.inr ⟨i, rfl, rfl⟩)])
    (fun i h bit => by
      cases side <;> (cases hfc : fanInChild 16 h bit <;>
        [exact ptcMappedAdj_of_step ⟨bit, by simp only [hfc, ptcStepEIn]⟩;
          exact ptcMappedAdj_of_step ⟨bit, by simp only [hfc]⟩]))
    hin hcfg (by omega)

private lemma ptcStep_eIn_placed_of_low_cfg {d nV : ℕ} (sub : PTCData d)
    (sc12 : SCData (256 * 2 ^ d))
    (fIn : Fin (256 * 2 ^ d) → Fin 16 → Fin (2 * (256 * 2 ^ d)))
    (fOut : Fin (2 * (256 * 2 ^ d)) → Fin 8 → Fin (256 * 2 ^ d))
    (hfIn : ∀ S : Finset (Fin (256 * 2 ^ d)), 20 * 2 ^ d ≤ S.card →
      96 * 2 ^ d ≤ (S.biUnion fun x => Finset.univ.image (fIn x)).card)
    (e : PTCStepV (256 * 2 ^ d) sub.nV sc12.nV ≃ Fin nV)
    (side : Bool) (tr : PebblingTrace ⟨ptcMappedAdj sub sc12 fIn fOut e⟩)
    {a0 b0 : ℕ} (hb0 : b0 ≤ tr.len) (hcfg : (tr.cfg a0).card < 2 * 2 ^ d)
    (hpl : 22 * 2 ^ d ≤ (placedSet tr a0 b0 fun i => e (ptcStepSub side (sub.inV i))).card) :
    84 * 2 ^ d ≤ (placedSet tr a0 b0 fun i => e (.inV i)).card := by
  have hle : ∀ S : Finset (Fin nV), (tr.cfg a0 ∩ S).card ≤ 2 * 2 ^ d := fun S =>
    le_trans (Finset.card_le_card Finset.inter_subset_left) (by omega)
  exact ptcStep_eIn_placed sub sc12 fIn fOut hfIn e side tr a0 hb0
    (by
      have := hle (Finset.univ.image
        fun p : Fin (256 * 2 ^ d) × Fin (16 - 1) => e (ptcStepEIn side p.1 p.2))
      omega)
    (by have := hle (Finset.univ.image fun i => e (.inV i)); omega)

private lemma ptcStep_branch_conc_side {d nV : ℕ} (sub : PTCData d) (sc12 : SCData (256 * 2 ^ d))
    (fIn : Fin (256 * 2 ^ d) → Fin 16 → Fin (2 * (256 * 2 ^ d)))
    (fOut : Fin (2 * (256 * 2 ^ d)) → Fin 8 → Fin (256 * 2 ^ d))
    (hfIn : ∀ S : Finset (Fin (256 * 2 ^ d)), 20 * 2 ^ d ≤ S.card →
      96 * 2 ^ d ≤ (S.biUnion fun x => Finset.univ.image (fIn x)).card)
    (hfOut : ∀ S : Finset (Fin (2 * (256 * 2 ^ d))), 8 * 2 ^ d ≤ S.card →
      26 * 2 ^ d ≤ (S.biUnion fun x => Finset.univ.image (fOut x)).card)
    (e : PTCStepV (256 * 2 ^ d) sub.nV sc12.nV ≃ Fin nV) (side : Bool)
    (tr : PebblingTrace ⟨ptcMappedAdj sub sc12 fIn fOut e⟩) {a0 b0 B : ℕ}
    (hab : a0 ≤ b0) (hb0 : b0 ≤ tr.len) (hB : B ≤ 6 * 2 ^ d)
    (hS : (tr.cfg a0 ∩ Finset.univ.filter fun u => ptcStepSidePred side (e.symm u) = true).card ≤ B)
    (hc_in : (tr.cfg a0 ∩ Finset.univ.image fun i => e (.inV i)).card ≤ 12 * 2 ^ d)
    (hout : 8 * 2 ^ d + B ≤ (placedSet tr a0 b0 fun j => e (.outV j)).card) :
    84 * 2 ^ d ≤ (placedSet tr a0 b0 fun i => e (.inV i)).card := by
  have hsub : ∀ {T : Type} [Fintype T] (g : T → PTCStepV (256 * 2 ^ d) sub.nV sc12.nV),
      (∀ x, ptcStepSidePred side (g x) = true) →
      (tr.cfg a0 ∩ Finset.univ.image fun x => e (g x)).card ≤ B := by
    intro T _ g hg
    refine le_trans (Finset.card_le_card (Finset.inter_subset_inter_left fun u hu => ?_)) hS
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.1 hu
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    rw [e.symm_apply_apply]
    exact hg x
  have hc_eOut := hsub (fun p : Fin (2 * (256 * 2 ^ d)) × Fin (8 - 1) =>
    ptcStepEOut side p.1 p.2) (fun _ => by cases side <;> rfl)
  have hc_sub := hsub (ptcStepSub side) (fun _ => by cases side <;> rfl)
  have hc_subOut := hsub (fun v => ptcStepSub side (sub.outV v)) (fun _ => by cases side <;> rfl)
  have hc_eIn := hsub (fun p : Fin (256 * 2 ^ d) × Fin (16 - 1) =>
    ptcStepEIn side p.1 p.2) (fun _ => by cases side <;> rfl)
  have hgo_pl := ptcStep_eOut_placed sub sc12 fIn fOut hfOut e side tr a0 hb0 (by omega) (by omega)
  have hgi_pl := ptcSub_conc sub tr hab hb0 (fun v => e (ptcStepSub side v))
    (e.injective.comp (ptcStepSub_inj side)) (fun _ _ h => ptcStepSub_adj side h)
    (by omega) (by omega)
  exact ptcStep_eIn_placed sub sc12 fIn fOut hfIn e side tr a0 hb0 (by omega) hc_in

private lemma ptcStep_branch_conc {d nV : ℕ} (sub : PTCData d) (sc12 : SCData (256 * 2 ^ d))
    (fIn : Fin (256 * 2 ^ d) → Fin 16 → Fin (2 * (256 * 2 ^ d)))
    (fOut : Fin (2 * (256 * 2 ^ d)) → Fin 8 → Fin (256 * 2 ^ d))
    (hfIn : ∀ S : Finset (Fin (256 * 2 ^ d)), 20 * 2 ^ d ≤ S.card →
      96 * 2 ^ d ≤ (S.biUnion fun x => Finset.univ.image (fIn x)).card)
    (hfOut : ∀ S : Finset (Fin (2 * (256 * 2 ^ d))), 8 * 2 ^ d ≤ S.card →
      26 * 2 ^ d ≤ (S.biUnion fun x => Finset.univ.image (fOut x)).card)
    (e : PTCStepV (256 * 2 ^ d) sub.nV sc12.nV ≃ Fin nV)
    (tr : PebblingTrace ⟨ptcMappedAdj sub sc12 fIn fOut e⟩) {a0 b0 B : ℕ}
    (hab : a0 ≤ b0) (hb0 : b0 ≤ tr.len) (hB : B ≤ 6 * 2 ^ d)
    (hcard : (tr.cfg a0).card ≤ 2 * B)
    (hout : 8 * 2 ^ d + B ≤ (placedSet tr a0 b0 fun j => e (.outV j)).card) :
    84 * 2 ^ d ≤ (placedSet tr a0 b0 fun i => e (.inV i)).card := by
  let S1 : Finset (Fin nV) := Finset.univ.filter fun u => ptcStepSidePred true (e.symm u) = true
  let S2 : Finset (Fin nV) := Finset.univ.filter fun u => ptcStepSidePred false (e.symm u) = true
  have hS_disj : Disjoint S1 S2 := Finset.disjoint_left.2 fun u h1 h2 => by
    have h1' := (Finset.mem_filter.1 h1).2
    have h2' := (Finset.mem_filter.1 h2).2
    cases h : e.symm u <;> simp [ptcStepSidePred, h] at h1' h2'
  have hsum := card_inter_add_card_inter_le_of_disjoint (tr.cfg a0) S1 S2 hS_disj
  have hc_in : (tr.cfg a0 ∩ Finset.univ.image fun i => e (.inV i)).card ≤ 12 * 2 ^ d :=
    le_trans (Finset.card_le_card Finset.inter_subset_left) (by omega)
  by_cases h12 : (tr.cfg a0 ∩ S1).card ≤ (tr.cfg a0 ∩ S2).card
  · exact ptcStep_branch_conc_side sub sc12 fIn fOut hfIn hfOut e true tr hab hb0 hB
      (by dsimp only [S1] at hsum h12; omega) hc_in hout
  · exact ptcStep_branch_conc_side sub sc12 fIn fOut hfIn hfOut e false tr hab hb0 hB
      (by dsimp only [S2] at hsum h12; omega) hc_in hout

private lemma ptcStep_interval_drop_right {d nV : ℕ} (sub : PTCData d) (sc12 : SCData (256 * 2 ^ d))
    (fIn : Fin (256 * 2 ^ d) → Fin 16 → Fin (2 * (256 * 2 ^ d)))
    (fOut : Fin (2 * (256 * 2 ^ d)) → Fin 8 → Fin (256 * 2 ^ d))
    (hfIn : ∀ S : Finset (Fin (256 * 2 ^ d)), 20 * 2 ^ d ≤ S.card →
      96 * 2 ^ d ≤ (S.biUnion fun x => Finset.univ.image (fIn x)).card)
    (e : PTCStepV (256 * 2 ^ d) sub.nV sc12.nV ≃ Fin nV)
    (tr : PebblingTrace ⟨ptcMappedAdj sub sc12 fIn fOut e⟩) {v1 v2 t_f : ℕ}
    (hv1_tf : v1 < t_f) (htf_v2 : t_f ≤ v2) (hv2_len : v2 ≤ tr.len)
    (htf_c : (tr.cfg t_f).card < 2 * 2 ^ d)
    (hv_card : ∀ t, v1 < t → t ≤ v2 →
      2 ^ d ≤ (tr.cfg t ∩ Finset.univ.image fun v => e (ptcStepSub false v)).card)
    (htf_right : 20 * 2 ^ d ≤
      (placedSet tr t_f v2 fun i => e (ptcStepSub false (sub.inV i))).card) :
    ∃ t₁ t₂, t_f ≤ t₁ ∧ t₁ < t₂ ∧ t₂ ≤ v2 ∧
      (∀ t, t₁ < t → t ≤ t₂ → 2 * 2 ^ d ≤ (tr.cfg t).card) ∧
      84 * 2 ^ d ≤ (placedSet tr t₁ t₂ fun i => e (.inV i)).card := by
  have hcfg_tf_le : ∀ S : Finset (Fin nV), (tr.cfg t_f ∩ S).card ≤ 2 * 2 ^ d := fun S =>
    le_trans (Finset.card_le_card Finset.inter_subset_left) (by omega)
  let e_sc : Fin sc12.nV → Fin nV := fun v => e (.sc v)
  let e_sc_out : Fin (256 * 2 ^ d) → Fin nV := fun y =>
    e_sc ⟨256 * 2 ^ d + y.val, by linarith [y.isLt, sc12.hm2]⟩
  let e_sc_in : Fin (256 * 2 ^ d) → Fin nV := fun x =>
    e_sc ⟨x.val, by linarith [x.isLt, sc12.hm2]⟩
  have he_sc_inj : Function.Injective e_sc := e.injective.comp fun _ _ h => PTCStepV.sc.inj h
  have he_sc_adj : ∀ u v, sc12.adj u v → ptcMappedAdj sub sc12 fIn fOut e (e_sc u) (e_sc v) :=
    fun u v huv => ptcMappedAdj_of_step (Or.inl ⟨u, rfl, huv⟩)
  have he_sc_out_inj : Function.Injective e_sc_out := fun y1 y2 h => by
    have h' := congrArg Fin.val (he_sc_inj h)
    dsimp only at h'
    exact Fin.ext (by omega)
  have hsc_out_pl : 18 * 2 ^ d ≤ (placedSet tr t_f v2 e_sc_out).card := by
    have hpl := placedSet_pred_of_placed tr (a := t_f) (b := v2) hv2_len e_sc_out
      (fun i => e (ptcStepSub false (sub.inV i))) he_sc_out_inj
      (fun i => ptcMappedAdj_of_step (Or.inr ⟨i, rfl, Or.inr rfl⟩))
    have hc := hcfg_tf_le (Finset.univ.image e_sc_out)
    omega
  have hsc_in_pl : 16 * 2 ^ d ≤ (placedSet tr t_f v2 e_sc_in).card := by
    have hpl := sc_isPlaced_lower tr hv2_len sc12 e_sc he_sc_inj he_sc_adj (a := t_f) (b := v2)
    have hc := hcfg_tf_le (Finset.univ.image e_sc)
    dsimp only [e_sc_out, e_sc_in] at hsc_out_pl ⊢
    omega
  have hg1o_pl : 14 * 2 ^ d ≤
      (placedSet tr t_f v2 fun j => e (ptcStepSub true (sub.outV j))).card := by
    have hpl := placedSet_pred_of_placed tr (a := t_f) (b := v2) hv2_len
      (fun j => e (ptcStepSub true (sub.outV j))) e_sc_in
      ((e.injective.comp (ptcStepSub_inj true)).comp sub.outV_inj)
      (fun j => ptcMappedAdj_of_step (Or.inr ⟨j, rfl, rfl⟩))
    have hc := hcfg_tf_le (Finset.univ.image fun j => e (ptcStepSub true (sub.outV j)))
    omega
  obtain ⟨w1, w2, hw1_lo, hw12, hw2_hi, hw_card, hg1i_pl⟩ :=
    ptcSub_interval sub tr htf_v2 hv2_len (fun v => e (ptcStepSub true v))
      (e.injective.comp (ptcStepSub_inj true)) (fun _ _ h => ptcStepSub_adj true h)
      (by have := hcfg_tf_le (Finset.univ.image fun v => e (ptcStepSub true v)); omega) hg1o_pl
  obtain ⟨t_low', htl'_lo, htl'_hi, htl'_c, htl'_ge⟩ :=
    exists_last_lt (f := fun t => (tr.cfg t).card) hw1_lo htf_c
  refine ⟨t_low', w2, htl'_lo, by omega, hw2_hi, fun t ht1 ht2 => ?_,
    ptcStep_eIn_placed_of_low_cfg sub sc12 fIn fOut hfIn e true tr (by omega) htl'_c
      (le_trans (by omega) (le_trans hg1i_pl (placedSet_card_mono tr _ htl'_hi le_rfl)))⟩
  by_cases htw1 : t ≤ w1
  · exact htl'_ge t ht1 htw1
  · have hg1c := hw_card t (by omega) ht2
    have hg2c := hv_card t (by omega) (by omega)
    have hd12_sub : Disjoint (Finset.univ.image fun v => e (ptcStepSub true v))
        (Finset.univ.image fun v => e (ptcStepSub false v)) :=
      Finset.disjoint_left.2 fun u hu1 hu2 => by
        obtain ⟨v1', _, rfl⟩ := Finset.mem_image.1 hu1
        obtain ⟨v2', _, heq⟩ := Finset.mem_image.1 hu2
        cases e.injective heq
    have hle := card_inter_add_card_inter_le_of_disjoint (tr.cfg t) _ _ hd12_sub
    omega

private lemma placedSet_pred_ge_of_first_drop {V : Type*} [DecidableEq V]
    {G : Digraph V} (tr : PebblingTrace G) {a t0 K M L : ℕ} (f : Fin L → V)
    (hf : Function.Injective f) (ht0a : a + 1 ≤ t0) (ht0len : t0 ≤ tr.len)
    (ht0c : (tr.cfg t0).card < K) (ht0ge : ∀ t, a + 1 ≤ t → t < t0 → K ≤ (tr.cfg t).card)
    (hM : 2 ≤ M) (hpl : M ≤ (placedSet tr a t0 f).card) :
    a + 1 < t0 ∧ M ≤ (placedSet tr a (t0 - 1) f).card := by
  have hgt : a + 1 < t0 := by
    by_contra hle
    have heq : t0 = a + 1 := by omega
    have hc1 := placedSet_succ_card_le_one tr a f hf
    rw [← heq] at hc1
    omega
  have hpeq := placedSet_pred_eq_of_card_drop tr (tr.cfg (t0 - 1)) (K := K) (by omega : a < t0)
    ht0len (by rw [Finset.inter_self]; exact ht0ge (t0 - 1) (by omega) (by omega))
    (lt_of_le_of_lt (Finset.card_le_card Finset.inter_subset_left) ht0c) f
  exact ⟨hgt, hpeq ▸ hpl⟩

private lemma ptcStep_interval_of_drop {d nV : ℕ} (sub : PTCData d) (sc12 : SCData (256 * 2 ^ d))
    (fIn : Fin (256 * 2 ^ d) → Fin 16 → Fin (2 * (256 * 2 ^ d)))
    (fOut : Fin (2 * (256 * 2 ^ d)) → Fin 8 → Fin (256 * 2 ^ d))
    (hfIn : ∀ S : Finset (Fin (256 * 2 ^ d)), 20 * 2 ^ d ≤ S.card →
      96 * 2 ^ d ≤ (S.biUnion fun x => Finset.univ.image (fIn x)).card)
    (hfOut : ∀ S : Finset (Fin (2 * (256 * 2 ^ d))), 8 * 2 ^ d ≤ S.card →
      26 * 2 ^ d ≤ (S.biUnion fun x => Finset.univ.image (fOut x)).card)
    (e : PTCStepV (256 * 2 ^ d) sub.nV sc12.nV ≃ Fin nV)
    (tr : PebblingTrace ⟨ptcMappedAdj sub sc12 fIn fOut e⟩) {a b : ℕ}
    (hlt_ab : a < b) (hblen : b ≤ tr.len) (hcfg : (tr.cfg a).card ≤ 6 * 2 ^ d)
    (hout : 28 * 2 ^ d ≤ (placedSet tr a b fun j => e (.outV j)).card)
    (hdrop : ∃ t, a + 1 ≤ t ∧ t ≤ b ∧ (tr.cfg t).card < 2 * 2 ^ d) :
    ∃ t₁ t₂, a ≤ t₁ ∧ t₁ < t₂ ∧ t₂ ≤ b ∧
      (∀ t, t₁ < t → t ≤ t₂ → 2 * 2 ^ d ≤ (tr.cfg t).card) ∧
      84 * 2 ^ d ≤ (placedSet tr t₁ t₂ fun i => e (.inV i)).card := by
  have hp_pos : 1 ≤ 2 ^ d := Nat.one_le_two_pow
  obtain ⟨t0, ht0a, ht0b, ht0c, ht0ge⟩ := exists_first_lt (by omega : a + 1 ≤ b) hdrop
  by_cases hleft : 14 * 2 ^ d ≤ (placedSet tr a t0 fun j => e (.outV j)).card
  · obtain ⟨ht0_gt, hleft'⟩ := placedSet_pred_ge_of_first_drop tr (fun j => e (.outV j))
      (e.injective.comp fun _ _ h => PTCStepV.outV.inj h) ht0a (by omega) ht0c ht0ge
      (by omega) hleft
    exact ⟨a, t0 - 1, le_rfl, by omega, by omega, fun t ht1 ht2 => ht0ge t (by omega) (by omega),
      ptcStep_branch_conc sub sc12 fIn fOut hfIn hfOut e tr (by omega) (by omega) (B := 3 * 2 ^ d)
        (by omega) (by omega) (by omega)⟩
  · have hsplit := placedSet_card_split tr a t0 b fun j => e (.outV j)
    have hcfg_t0_le : ∀ S : Finset (Fin nV), (tr.cfg t0 ∩ S).card ≤ 2 * 2 ^ d := fun S =>
      le_trans (Finset.card_le_card Finset.inter_subset_left) (by omega)
    have hg2o_pl := ptcStep_eOut_placed sub sc12 fIn fOut hfOut e false tr t0 hblen
      (by
        have := hcfg_t0_le (Finset.univ.image
          fun p : Fin (2 * (256 * 2 ^ d)) × Fin (8 - 1) => e (ptcStepEOut false p.1 p.2))
        omega)
      (by have := hcfg_t0_le (Finset.univ.image fun v => e (ptcStepSub false (sub.outV v))); omega)
    obtain ⟨v1, v2, hv1_lo, hv12, hv2_hi, hv_card, hg2i_pl⟩ :=
      ptcSub_interval sub tr ht0b hblen (fun v => e (ptcStepSub false v))
        (e.injective.comp (ptcStepSub_inj false)) (fun _ _ h => ptcStepSub_adj false h)
        (by have := hcfg_t0_le (Finset.univ.image fun v => e (ptcStepSub false v)); omega)
        (by omega)
    obtain ⟨t_low, htl_lo, htl_hi, htl_c, htl_ge⟩ :=
      exists_last_lt (f := fun t => (tr.cfg t).card) hv1_lo ht0c
    by_cases hv_drop : ∃ t, v1 + 1 ≤ t ∧ t ≤ v2 ∧ (tr.cfg t).card < 2 * 2 ^ d
    · obtain ⟨t_f, htf_lo, htf_hi, htf_c, htf_ge⟩ :=
        exists_first_lt (by omega : v1 + 1 ≤ v2) hv_drop
      by_cases htf_right : 20 * 2 ^ d ≤
          (placedSet tr t_f v2 fun i => e (ptcStepSub false (sub.inV i))).card
      · obtain ⟨t₁, t₂, ht1, ht12, ht2, hhold, hin⟩ :=
          ptcStep_interval_drop_right sub sc12 fIn fOut hfIn e tr (by omega) htf_hi
            (by omega) htf_c hv_card htf_right
        exact ⟨t₁, t₂, by omega, ht12, by omega, hhold, hin⟩
      · have hsplit2 := placedSet_card_split tr v1 t_f v2 fun i => e (ptcStepSub false (sub.inV i))
        obtain ⟨htf_gt, htf_left⟩ := placedSet_pred_ge_of_first_drop tr
          (fun i => e (ptcStepSub false (sub.inV i)))
          ((e.injective.comp (ptcStepSub_inj false)).comp sub.inV_inj) htf_lo (by omega)
          htf_c htf_ge (by omega) (by omega : 22 * 2 ^ d ≤ _)
        refine ⟨t_low, t_f - 1, by omega, by omega, by omega, fun t ht1 ht2 => ?_,
          ptcStep_eIn_placed_of_low_cfg sub sc12 fIn fOut hfIn e false tr (by omega) htl_c
            (le_trans htf_left (placedSet_card_mono tr _ htl_hi le_rfl))⟩
        by_cases htv1 : t ≤ v1
        · exact htl_ge t ht1 htv1
        · exact htf_ge t (by omega) (by omega)
    · push Not at hv_drop
      refine ⟨t_low, v2, by omega, by omega, hv2_hi, fun t ht1 ht2 => ?_,
        ptcStep_eIn_placed_of_low_cfg sub sc12 fIn fOut hfIn e false tr (by omega) htl_c
          (le_trans (by omega) (le_trans hg2i_pl (placedSet_card_mono tr _ htl_hi le_rfl)))⟩
      by_cases htv1 : t ≤ v1
      · exact htl_ge t ht1 htv1
      · exact hv_drop t (by omega) ht2

private lemma ptcStep_props {d : ℕ} (sub : PTCData d) (sc12 : SCData (256 * 2 ^ d))
    (fIn : Fin (256 * 2 ^ d) → Fin 16 → Fin (2 * (256 * 2 ^ d)))
    (fOut : Fin (2 * (256 * 2 ^ d)) → Fin 8 → Fin (256 * 2 ^ d))
    (hfIn : ∀ S : Finset (Fin (256 * 2 ^ d)), 20 * 2 ^ d ≤ S.card →
      96 * 2 ^ d ≤ (S.biUnion fun x => Finset.univ.image (fIn x)).card)
    (hfOut : ∀ S : Finset (Fin (2 * (256 * 2 ^ d))), 8 * 2 ^ d ≤ S.card →
      26 * 2 ^ d ≤ (S.biUnion fun x => Finset.univ.image (fOut x)).card)
    {nV : ℕ} (e : PTCStepV (256 * 2 ^ d) sub.nV sc12.nV ≃ Fin nV) :
    have hm_eq : 2 * (256 * 2 ^ d) = 256 * 2 ^ (d + 1) := by rw [pow_succ]; ring
    let adj := ptcMappedAdj sub sc12 fIn fOut e
    let inF : Fin (256 * 2 ^ (d + 1)) → Fin nV := fun i => e (.inV (Fin.cast hm_eq.symm i))
    let outF : Fin (256 * 2 ^ (d + 1)) → Fin nV := fun j => e (.outV (Fin.cast hm_eq.symm j))
    (∀ (tr : PebblingTrace ⟨adj⟩) {a b : ℕ}, a ≤ b → b ≤ tr.len →
      (tr.cfg a).card ≤ 6 * 2 ^ (d + 1) → 14 * 2 ^ (d + 1) ≤ (placedSet tr a b outF).card →
      42 * 2 ^ (d + 1) ≤ (placedSet tr a b inF).card) ∧
    (∀ (tr : PebblingTrace ⟨adj⟩) {a b : ℕ}, a ≤ b → b ≤ tr.len →
      (tr.cfg a).card ≤ 3 * 2 ^ (d + 1) → 14 * 2 ^ (d + 1) ≤ (placedSet tr a b outF).card →
      ∃ t₁ t₂, a ≤ t₁ ∧ t₁ < t₂ ∧ t₂ ≤ b ∧
        (∀ t, t₁ < t → t ≤ t₂ → 2 ^ (d + 1) ≤ (tr.cfg t).card) ∧
        42 * 2 ^ (d + 1) ≤ (placedSet tr t₁ t₂ inF).card) := by
  intro hm_eq adj inF outF
  have h2pow : 2 ^ (d + 1) = 2 * 2 ^ d := by
    rw [pow_succ]
    ring
  constructor
  · intro tr a b hab hblen hcfg hout
    rw [placedSet_card_cast hm_eq tr a b fun j => e (.outV j)] at hout
    rw [placedSet_card_cast hm_eq tr a b fun i => e (.inV i)]
    have hres := ptcStep_branch_conc sub sc12 fIn fOut hfIn hfOut e tr hab hblen (B := 6 * 2 ^ d)
      le_rfl (by omega) (by omega)
    omega
  · intro tr a b hab hblen hcfg hout
    rw [placedSet_card_cast hm_eq tr a b fun j => e (.outV j)] at hout
    have hp_pos : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    have hlt_ab : a < b := by
      by_contra hle
      have heq : a = b := by omega
      subst heq
      rw [placedSet_self, Finset.card_empty] at hout
      omega
    by_cases hdrop : ∃ t, a + 1 ≤ t ∧ t ≤ b ∧ (tr.cfg t).card < 2 * 2 ^ d
    · obtain ⟨t₁, t₂, ht1, ht12, ht2, hhold, hin⟩ :=
        ptcStep_interval_of_drop sub sc12 fIn fOut hfIn hfOut e tr hlt_ab hblen
          (by omega) (by omega) hdrop
      refine ⟨t₁, t₂, ht1, ht12, ht2, fun t h1 h2 => by have := hhold t h1 h2; omega, ?_⟩
      rw [placedSet_card_cast hm_eq tr t₁ t₂ fun i => e (.inV i)]
      omega
    · push Not at hdrop
      refine ⟨a, b, le_rfl, hlt_ab, le_rfl,
        fun t ht1 ht2 => by have := hdrop t (by omega) ht2; omega, ?_⟩
      rw [placedSet_card_cast hm_eq tr a b fun i => e (.inV i)]
      have hres := ptcStep_branch_conc sub sc12 fIn fOut hfIn hfOut e tr hab hblen (B := 3 * 2 ^ d)
        (by omega) (by omega) (by omega)
      omega

private theorem ptcStep_cast_in_expander {d : ℕ}
    {fIn0 : Fin (256 * 2 ^ d) → Fin 16 → Fin (512 * 2 ^ d)}
    (hfIn0 : ∀ S : Finset (Fin (256 * 2 ^ d)), 20 * 2 ^ d ≤ S.card →
      96 * 2 ^ d ≤ (S.biUnion fun x => Finset.univ.image (fIn0 x)).card)
    (h512 : 512 * 2 ^ d = 2 * (256 * 2 ^ d)) (S : Finset (Fin (256 * 2 ^ d)))
    (hS : 20 * 2 ^ d ≤ S.card) :
    96 * 2 ^ d ≤ (S.biUnion fun x => Finset.univ.image fun b => Fin.cast h512 (fIn0 x b)).card := by
  have hbi : (S.biUnion fun x => Finset.univ.image fun b => Fin.cast h512 (fIn0 x b)) =
      (S.biUnion fun x => Finset.univ.image (fIn0 x)).image (Fin.cast h512) := by
    ext y; simp
  rw [hbi, Finset.card_image_of_injective _
    (show Function.Injective (Fin.cast h512) from
      fun _ _ h => Fin.ext (by have := congrArg Fin.val h; exact this))]
  exact hfIn0 S hS

private theorem ptcStep_cast_out_expander {d : ℕ}
    {fOut0 : Fin (512 * 2 ^ d) → Fin 8 → Fin (256 * 2 ^ d)}
    (hfOut0 : ∀ S : Finset (Fin (512 * 2 ^ d)), 8 * 2 ^ d ≤ S.card →
      26 * 2 ^ d ≤ (S.biUnion fun x => Finset.univ.image (fOut0 x)).card)
    (h512 : 512 * 2 ^ d = 2 * (256 * 2 ^ d)) (S : Finset (Fin (2 * (256 * 2 ^ d))))
    (hS : 8 * 2 ^ d ≤ S.card) :
    26 * 2 ^ d ≤ (S.biUnion fun x => Finset.univ.image (fOut0 (Fin.cast h512.symm x))).card := by
  let S0 := S.image (Fin.cast h512.symm)
  have hS0 : 8 * 2 ^ d ≤ S0.card := by
    rw [Finset.card_image_of_injective _
      (show Function.Injective (Fin.cast h512.symm) from
        fun _ _ h => Fin.ext (by have := congrArg Fin.val h; exact this))]
    exact hS
  have hbi : (S.biUnion fun x => Finset.univ.image (fOut0 (Fin.cast h512.symm x))) =
      S0.biUnion fun x => Finset.univ.image (fOut0 x) := by
    ext y; simp [S0]
  rw [hbi]
  exact hfOut0 S0 hS0

private theorem ptcStep_nV_bounds {d : ℕ} (sub : PTCData d) (sc12 : SCData (256 * 2 ^ d)) :
    2 ^ (d + 1 + 8) ≤ ptcStepSize (256 * 2 ^ d) sub.nV sc12.nV ∧
    ptcStepSize (256 * 2 ^ d) sub.nV sc12.nV ≤ (256 + 488 * (d + 1)) * 2 ^ (d + 1 + 8) := by
  let m := 256 * 2 ^ d
  have hsub_ge := sub.nV_ge
  have hsub_le := sub.nV_le
  have hsc : sc12.nV ≤ 108 * m := sc12.nV_le
  have hm_pow : m = 2 ^ (d + 8) := by
    dsimp only [m]
    rw [show (256 : ℕ) = 2 ^ 8 by decide, ← pow_add, add_comm]
  have hpow : 2 ^ (d + 1 + 8) = 2 * 2 ^ (d + 8) := by
    rw [show d + 1 + 8 = (d + 8) + 1 by omega, pow_succ]
    ring
  have hstep_sum : ptcStepSize m sub.nV sc12.nV = 62 * m + 2 * sub.nV + sc12.nV := by
    dsimp only [ptcStepSize]
    ring
  refine ⟨by rw [hstep_sum, hpow]; omega, ?_⟩
  rw [hstep_sum, hpow]
  nlinarith

private theorem ptcStep_mapped_indeg_le {d : ℕ} (sub : PTCData d) (sc12 : SCData (256 * 2 ^ d))
    (fIn : Fin (256 * 2 ^ d) → Fin 16 → Fin (2 * (256 * 2 ^ d)))
    (fOut : Fin (2 * (256 * 2 ^ d)) → Fin 8 → Fin (256 * 2 ^ d))
    (e : PTCStepV (256 * 2 ^ d) sub.nV sc12.nV ≃
      Fin (ptcStepSize (256 * 2 ^ d) sub.nV sc12.nV))
    (v : Fin (ptcStepSize (256 * 2 ^ d) sub.nV sc12.nV)) :
    {u | ptcMappedAdj sub sc12 fIn fOut e u v}.ncard ≤ 2 :=
  ncard_equiv_preimage_le e (ptcStepAdj sub sc12 fIn fOut) v
    (indeg_ptcStepAdj sub sc12 fIn fOut (e.symm v))

private noncomputable def ptcDataStep (d : ℕ) (sub : PTCData d) : PTCData (d + 1) :=
  let m := 256 * 2 ^ d
  have hm_pos : 1 ≤ m := by have := @Nat.one_le_two_pow d; omega
  let sc12 := valiantSCData m hm_pos
  let fIn0 := (exists_in_expander d).choose
  let fOut0 := (exists_out_expander d).choose
  have h512 : 512 * 2 ^ d = 2 * m := by dsimp only [m]; ring
  have hm_eq : 2 * m = 256 * 2 ^ (d + 1) := by dsimp only [m]; rw [pow_succ]; ring
  let fIn : Fin m → Fin 16 → Fin (2 * m) := fun i b => Fin.cast h512 (fIn0 i b)
  let fOut : Fin (2 * m) → Fin 8 → Fin m := fun j b => fOut0 (Fin.cast h512.symm j) b
  let e := ptcStepEquiv m sub.nV sc12.nV
  have hbounds := ptcStep_nV_bounds sub sc12
  have hprops := ptcStep_props sub sc12 fIn fOut
    (ptcStep_cast_in_expander (exists_in_expander d).choose_spec h512)
    (ptcStep_cast_out_expander (exists_out_expander d).choose_spec h512) e
  { nV := ptcStepSize m sub.nV sc12.nV
    nV_ge := hbounds.1
    nV_le := hbounds.2
    adj := ptcMappedAdj sub sc12 fIn fOut e
    wf := Subrelation.wf (fun h => h) (InvImage.wf e.symm (wf_ptcStepAdj sub sc12 fIn fOut))
    indeg_le := ptcStep_mapped_indeg_le sub sc12 fIn fOut e
    inV := fun i => e (.inV (Fin.cast hm_eq.symm i))
    outV := fun j => e (.outV (Fin.cast hm_eq.symm j))
    inV_inj := fun _ _ h => by
      have h' := e.injective h
      injection h' with h''
      exact Fin.ext (congrArg (Fin.val : Fin (2 * m) → ℕ) h'')
    outV_inj := fun _ _ h => by
      have h' := e.injective h
      injection h' with h''
      exact Fin.ext (congrArg (Fin.val : Fin (2 * m) → ℕ) h'')
    in_src := fun i u hadj => by
      dsimp only [ptcMappedAdj] at hadj
      rw [e.symm_apply_apply] at hadj
      exact hadj
    conc_prop := hprops.1
    interval_prop := hprops.2 }

private noncomputable def ptcData : (d : ℕ) → PTCData d
  | 0 => ptcDataZero
  | d + 1 => ptcDataStep d (ptcData d)

/-! ### 6. Distinguished-target Paul–Tarjan–Celoni DAGs and asymptotic lower bound -/

private lemma ptcData_nV_ge_two_pow : ∀ d : ℕ, 2 ^ (d + 16) ≤ (ptcData d).nV
  | 0 => by
    have h0 : (ptcData 0).nV = 65536 := rfl
    rw [h0]
    norm_num
  | d + 1 => by
    have ih := ptcData_nV_ge_two_pow d
    have hstep : 2 * (ptcData d).nV ≤ (ptcData (d + 1)).nV := by
      change 2 * (ptcData d).nV ≤ ptcStepSize (256 * 2 ^ d) (ptcData d).nV _
      dsimp only [ptcStepSize]
      omega
    have hpow : 2 ^ (d + 1 + 16) = 2 * 2 ^ (d + 16) := by
      rw [show d + 1 + 16 = (d + 16) + 1 by omega, pow_succ]
      ring
    omega

private lemma two_pow_eq_256_mul {k : ℕ} (hk : 8 ≤ k) : 2 ^ k = 256 * 2 ^ (k - 8) := by
  calc 2 ^ k = 2 ^ (8 + (k - 8)) := by congr 1; omega
    _ = 2 ^ 8 * 2 ^ (k - 8) := Nat.pow_add _ _ _
    _ = 256 * 2 ^ (k - 8) := by norm_num

/-- Number of vertices in `ptcSinkDAG k`. For `k ≥ 8`, this combines `(ptcData (k - 8)).nV`
recursive DAG vertices with `2 ^ k - 1` binary sink-tree vertices; for `k < 8`, it is `1`. -/
noncomputable def ptcSize (k : ℕ) : ℕ :=
  if k < 8 then 1 else (ptcData (k - 8)).nV + (2 ^ k - 1)

private lemma ptcSize_pos (k : ℕ) : 0 < ptcSize k := by
  dsimp only [ptcSize]
  split_ifs with hk
  · exact Nat.one_pos
  · have hge := (ptcData (k - 8)).nV_ge
    have hpow : 0 < 2 ^ (k - 8 + 8) := by positivity
    omega

/-- For `k < 8`, `ptcSize k` is the trivial `1`-vertex size. -/
theorem ptcSize_eq_one_of_lt {k : ℕ} (hk : k < 8) : ptcSize k = 1 := by
  simp only [ptcSize, hk, ↓reduceIte]

/-- At the base level `k = 8`, `ptcSize 8 = 65791` (`65536` DAG vertices plus `255` sink-tree
vertices). -/
theorem ptcSize_eight_eq : ptcSize 8 = 65791 := by
  have h0 : (ptcData (8 - 8)).nV = 65536 := rfl
  simp only [ptcSize, show ¬ 8 < 8 by decide, ↓reduceIte, h0]
  norm_num

/-- Lower bound `2 ^ (k + 8) ≤ ptcSize k` for `k ≥ 8`. -/
theorem two_pow_add_eight_le_ptcSize {k : ℕ} (hk : 8 ≤ k) : 2 ^ (k + 8) ≤ ptcSize k := by
  have hnot : ¬ k < 8 := by omega
  simp only [ptcSize, hnot, ↓reduceIte]
  have hge := ptcData_nV_ge_two_pow (k - 8)
  rw [show k - 8 + 16 = k + 8 by omega] at hge
  omega

private theorem ptcSize_le {k : ℕ} (hk : 8 ≤ k) :
    ptcSize k ≤ (256 + 488 * (k - 8)) * 2 ^ k + (2 ^ k - 1) := by
  have hnot : ¬ k < 8 := by omega
  simp only [ptcSize, hnot, ↓reduceIte]
  have hle := (ptcData (k - 8)).nV_le
  rw [show k - 8 + 8 = k by omega] at hle
  omega

/-- Strict linear-logarithmic vertex upper bound `ptcSize k < 488 * k * 2 ^ k` for `k ≥ 8`. -/
theorem ptcSize_lt {k : ℕ} (hk : 8 ≤ k) : ptcSize k < 488 * k * 2 ^ k := by
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have h2 : 256 + 488 * (k - 8) + 1 ≤ 488 * k := by omega
  have h3 : (256 + 488 * (k - 8)) * 2 ^ k + (2 ^ k - 1) <
      (256 + 488 * (k - 8) + 1) * 2 ^ k := by
    have hring : (256 + 488 * (k - 8) + 1) * 2 ^ k =
        (256 + 488 * (k - 8)) * 2 ^ k + 2 ^ k := by
      ring
    omega
  calc ptcSize k ≤ (256 + 488 * (k - 8)) * 2 ^ k + (2 ^ k - 1) := ptcSize_le hk
    _ < (256 + 488 * (k - 8) + 1) * 2 ^ k := h3
    _ ≤ 488 * k * 2 ^ k := Nat.mul_le_mul_right _ h2

private noncomputable def ptcSinkEquiv (k : ℕ) (hk : 8 ≤ k) :
    Fin (ptcData (k - 8)).nV ⊕ Fin (2 ^ k - 1) ≃ Fin (ptcSize k) :=
  let hsz : (ptcData (k - 8)).nV + (2 ^ k - 1) = ptcSize k := by
    simp only [ptcSize, show ¬ k < 8 by omega, ↓reduceIte]
  finSumFinEquiv.trans (finCongr hsz)

private noncomputable def ptcSinkChild {k : ℕ} (hk : 8 ≤ k)
    (h : Fin (2 ^ k - 1)) (bit : Bool) :
    Fin (ptcData (k - 8)).nV ⊕ Fin (2 ^ k - 1) :=
  match fanInChild (2 ^ k) h bit with
  | .inl h' => .inr h'
  | .inr l => .inl ((ptcData (k - 8)).outV (Fin.cast (two_pow_eq_256_mul hk) l))

private noncomputable def ptcSinkSumAdj (k : ℕ) (hk : 8 ≤ k) :
    Fin (ptcData (k - 8)).nV ⊕ Fin (2 ^ k - 1) →
      Fin (ptcData (k - 8)).nV ⊕ Fin (2 ^ k - 1) → Prop
  | u, .inr h => ∃ bit : Bool, u = ptcSinkChild hk h bit
  | .inl u, .inl v => (ptcData (k - 8)).adj u v
  | .inr _, .inl _ => False

private lemma wf_ptcSinkSumAdj (k : ℕ) (hk : 8 ≤ k) : WellFounded (ptcSinkSumAdj k hk) := by
  let D := ptcData (k - 8)
  have h_inl : ∀ x : Fin D.nV, Acc (ptcSinkSumAdj k hk) (.inl x) := by
    intro x
    induction x using D.wf.induction with
    | h x ih =>
      refine ⟨_, fun y hy => ?_⟩
      cases y with
      | inl u => exact ih u hy
      | inr h' => cases hy
  have h_inr : ∀ h : Fin (2 ^ k - 1), Acc (ptcSinkSumAdj k hk) (.inr h) := fun h =>
    acc_fanIn (ptcSinkSumAdj k hk) (2 ^ k) Sum.inr
      (fun l => .inl (D.outV (Fin.cast (two_pow_eq_256_mul hk) l)))
      (fun u h ⟨bit, hbit⟩ => ⟨bit, hbit.trans (by
        dsimp only [ptcSinkChild]
        cases fanInChild (2 ^ k) h bit <;> rfl)⟩)
      (fun l => h_inl _) (2 ^ k - 1 - h.val) h le_rfl
  exact ⟨fun | .inl x => h_inl x | .inr h => h_inr h⟩

private lemma indeg_ptcSinkSumAdj (k : ℕ) (hk : 8 ≤ k) :
    ∀ v, {u | ptcSinkSumAdj k hk u v}.ncard ≤ 2 := by
  let D := ptcData (k - 8)
  intro v
  cases v with
  | inl v =>
    have himg : {u | ptcSinkSumAdj k hk u (.inl v)} = Sum.inl '' {u' | D.adj u' v} := by
      ext u
      cases u with
      | inl u' =>
        simp only [Set.mem_ofPred_eq, Set.mem_image, Sum.inl.injEq, exists_eq_right]
        rfl
      | inr h' =>
        simp only [Set.mem_ofPred_eq, Set.mem_image, reduceCtorEq, and_false, exists_false,
          iff_false]
        intro hc
        cases hc
    rw [himg, Set.ncard_image_of_injective _ Sum.inl_injective]
    exact D.indeg_le v
  | inr h =>
    refine ncard_subset_pair_le (a := ptcSinkChild hk h true) (b := ptcSinkChild hk h false)
      fun u ⟨bit, hbit⟩ => by cases bit <;> [exact Or.inr hbit; exact Or.inl hbit]

/-- Distinguished-target Paul–Tarjan–Celoni DAG `ptcSinkDAG k` on `Fin (ptcSize k)`.
For `k ≥ 8`, it caps `(ptcData (k - 8)).adj` with a binary target tree over its `2 ^ k` outputs;
for `k < 8`, it is the edgeless `1`-vertex graph. -/
noncomputable def ptcSinkDAG (k : ℕ) : Digraph (Fin (ptcSize k)) where
  Adj u v :=
    if hk : 8 ≤ k then
      ptcSinkSumAdj k hk ((ptcSinkEquiv k hk).symm u) ((ptcSinkEquiv k hk).symm v)
    else
      False

/-- Distinguished target vertex of `ptcSinkDAG k` (root `0` of the target tree when `8 ≤ k`). -/
noncomputable def ptcSink (k : ℕ) : Fin (ptcSize k) :=
  if hk : 8 ≤ k then
    ptcSinkEquiv k hk (.inr ⟨0, by
      have : 256 ≤ 2 ^ k := by
        calc 256 = 2 ^ 8 := by norm_num
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
      omega⟩)
  else
    ⟨0, ptcSize_pos k⟩

private noncomputable def ptcSinkRelIso (k : ℕ) (hk : 8 ≤ k) :
    (⟨ptcSinkSumAdj k hk⟩ : Digraph _).Adj ≃r (ptcSinkDAG k).Adj where
  toEquiv := ptcSinkEquiv k hk
  map_rel_iff' := by
    intro a b
    simp only [ptcSinkDAG, hk, ↓reduceDIte, Equiv.symm_apply_apply]

/-- `ptcSinkDAG k` is acyclic (well-founded) for all `k`. -/
theorem wellFounded_ptcSinkDAG (k : ℕ) : WellFounded (ptcSinkDAG k).Adj := by
  by_cases hk : 8 ≤ k
  · exact Subrelation.wf
      (fun h => by dsimp only [InvImage]; simpa only [ptcSinkDAG, hk, ↓reduceDIte] using h)
      (InvImage.wf (ptcSinkEquiv k hk).symm (wf_ptcSinkSumAdj k hk))
  · exact ⟨fun v => ⟨v, fun u h => by simp only [ptcSinkDAG, hk, ↓reduceDIte] at h⟩⟩

/-- Every vertex in `ptcSinkDAG k` has in-degree at most `2`. -/
theorem ncard_pred_ptcSinkDAG_le_two (k : ℕ) (v : Fin (ptcSize k)) :
    {u | (ptcSinkDAG k).Adj u v}.ncard ≤ 2 := by
  by_cases hk : 8 ≤ k
  · simpa only [ptcSinkDAG, hk, ↓reduceDIte] using
      ncard_equiv_preimage_le (ptcSinkEquiv k hk) (ptcSinkSumAdj k hk) v
        (indeg_ptcSinkSumAdj k hk ((ptcSinkEquiv k hk).symm v))
  · have hemp : {u | (ptcSinkDAG k).Adj u v} = ∅ := by
      ext u
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, ptcSinkDAG, hk, ↓reduceDIte]
    rw [hemp, Set.ncard_empty]
    exact Nat.zero_le _

private lemma ptcSink_blackPebbling_ge_of_blackPebblable {k s : ℕ} (hk : 8 ≤ k)
    (hpb : BlackPebblable (ptcSinkDAG k) s (ptcSink k)) : 2 ^ (k - 8) ≤ s := by
  by_contra hlt
  have hs : s < 2 ^ (k - 8) := by omega
  let d := k - 8
  let D := ptcData d
  have h256 : 2 ^ k = 256 * 2 ^ d := two_pow_eq_256_mul hk
  have hk_ge2 : 2 ≤ 2 ^ k := by
    calc 2 ≤ 2 ^ 8 := by decide
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
  let iso := ptcSinkRelIso k hk
  let sinkSum : Fin D.nV ⊕ Fin (2 ^ k - 1) := .inr ⟨0, by omega⟩
  have hsink_eq : iso sinkSum = ptcSink k := by
    simp only [iso, ptcSinkRelIso, RelIso.coe_fn_mk, ptcSink, hk, ↓reduceDIte, sinkSum, d, D]
  rw [← hsink_eq, blackPebblable_relIso_iff iso] at hpb
  rcases hpb with ⟨ms, c_end, hmTr, hmem⟩
  obtain ⟨tr, hlen, hcfg0, hcfg_end, hcard⟩ :=
    PebblingTrace.ofMTr (by simp only [Finset.card_empty, Nat.zero_le]) hmTr
  have hmem_end : sinkSum ∈ tr.cfg tr.len := hcfg_end ▸ hmem
  have hsink_pl : IsPlaced tr 0 tr.len sinkSum := by
    rcases mem_cfg_or_isPlaced_le tr (Nat.zero_le _) le_rfl hmem_end with h0 | hp
    · rw [hcfg0] at h0; cases h0
    · exact hp
  have h_all_out : placedSet tr 0 tr.len (fun i => .inl (D.outV i)) = Finset.univ := by
    rw [Finset.eq_univ_iff_forall]
    intro i
    rw [mem_placedSet]
    let l : Fin (2 ^ k) := Fin.cast h256.symm i
    have hpath : AvoidingPath ⟨ptcSinkSumAdj k hk⟩ (tr.cfg 0)
        (.inl (D.outV (Fin.cast h256 l))) sinkSum :=
      fanInAvoiding (G := ⟨ptcSinkSumAdj k hk⟩) hk_ge2 Sum.inr
        (fun l' => .inl (D.outV (Fin.cast h256 l')))
        (fun h b => ⟨b, by
          dsimp only [ptcSinkChild, D, d]
          cases fanInChild (2 ^ k) h b <;> rfl⟩)
        (fun h' => by simp [hcfg0]) l (by simp [hcfg0])
    have hcast : Fin.cast h256 l = i := Fin.ext rfl
    rw [hcast] at hpath
    exact avoidingPath_isPlaced tr le_rfl hpath hsink_pl
  have hadj_inl : ∀ u v, D.adj u v → ptcSinkSumAdj k hk (.inl u) (.inl v) := fun _ _ huv => huv
  let subTr := tr.restrict (H := ⟨D.adj⟩) Sum.inl Sum.inl_injective hadj_inl
  have hsl_cfg0 : (subTr.cfg 0).card ≤ 3 * 2 ^ d := by
    have h0 := PebblingTrace.restrict_cfg_card (H := ⟨D.adj⟩) tr Sum.inl Sum.inl_injective
      hadj_inl 0
    change (subTr.cfg 0).card = _ at h0
    rw [h0, hcfg0]
    simp
  have hsl_out : 14 * 2 ^ d ≤ (placedSet subTr 0 subTr.len D.outV).card := by
    have hpl := PebblingTrace.restrict_placedSet (H := ⟨D.adj⟩) tr Sum.inl Sum.inl_injective
      hadj_inl 0 tr.len D.outV
    change placedSet subTr 0 subTr.len D.outV = placedSet tr 0 tr.len (fun i => .inl (D.outV i))
      at hpl
    rw [hpl, h_all_out, Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨t1, t2, _, ht12, ht2, hhold, _⟩ :=
    D.interval_prop subTr (Nat.zero_le _) le_rfl hsl_cfg0 hsl_out
  have hge_t2 := hhold t2 ht12 le_rfl
  have ht2_eq := PebblingTrace.restrict_cfg_card (H := ⟨D.adj⟩) tr Sum.inl Sum.inl_injective
    hadj_inl t2
  change (subTr.cfg t2).card = _ at ht2_eq
  rw [ht2_eq] at hge_t2
  have hle_t2 : (tr.cfg t2 ∩ Finset.univ.image Sum.inl).card ≤ (tr.cfg t2).card :=
    Finset.card_le_card Finset.inter_subset_left
  have hcard_t2 := hcard t2 ht2
  dsimp only [d] at hge_t2
  omega

/-- No-sliding black pebbling price of `ptcSinkDAG k` at `ptcSink k` is at least `2 ^ (k - 8)`
for `k ≥ 8` ([PaulTarjanCeloni1977]). -/
theorem ptcSink_blackPebblingPrice_ge {k : ℕ} (hk : 8 ≤ k) :
    2 ^ (k - 8) ≤ blackPebblingPrice (ptcSinkDAG k) (ptcSink k) :=
  le_blackPebblingPrice_iff.2 fun _ h => by
    exact_mod_cast ptcSink_blackPebbling_ge_of_blackPebblable hk h

/-- Asymptotic `Ω(N / log₂ N)` black pebbling lower bound with explicit constant `1 / 124928`
for `k ≥ 8` ([PaulTarjanCeloni1977]). -/
theorem ptcSink_blackPebblingPrice_gt {k : ℕ} (hk : 8 ≤ k) :
    (ptcSize k : ℝ) / (124928 * Real.logb 2 (ptcSize k)) <
      ((blackPebblingPrice (ptcSinkDAG k) (ptcSink k)).toNat : ℝ) := by
  have hN_ge_pow : 2 ^ (k + 8) ≤ ptcSize k := two_pow_add_eight_le_ptcSize hk
  have hN_pos : (0 : ℝ) < (ptcSize k : ℝ) := by exact_mod_cast ptcSize_pos k
  have hlog_ge : (k : ℝ) + 8 ≤ Real.logb 2 (ptcSize k : ℝ) := by
    rw [show (k : ℝ) + 8 = ((k + 8 : ℕ) : ℝ) by push_cast; ring]
    rw [Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) hN_pos, Real.rpow_natCast]
    exact_mod_cast hN_ge_pow
  have hlog_pos : 0 < Real.logb 2 (ptcSize k : ℝ) := by
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hden_pos : 0 < 124928 * Real.logb 2 (ptcSize k : ℝ) := by positivity
  have hN_lt : (ptcSize k : ℝ) < 488 * (k : ℝ) * (2 : ℝ) ^ k := by
    exact_mod_cast ptcSize_lt hk
  have h256 : (2 : ℝ) ^ k = 256 * (2 : ℝ) ^ (k - 8) := by
    exact_mod_cast two_pow_eq_256_mul hk
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (k - 8) := by positivity
  have hfrac : (ptcSize k : ℝ) / (124928 * Real.logb 2 (ptcSize k : ℝ)) <
      (2 : ℝ) ^ (k - 8) := by
    rw [div_lt_iff₀ hden_pos]
    calc (ptcSize k : ℝ) < 488 * (k : ℝ) * (2 : ℝ) ^ k := hN_lt
      _ = 124928 * (k : ℝ) * (2 : ℝ) ^ (k - 8) := by rw [h256]; ring
      _ < 124928 * Real.logb 2 (ptcSize k : ℝ) * (2 : ℝ) ^ (k - 8) := by nlinarith
      _ = (2 : ℝ) ^ (k - 8) * (124928 * Real.logb 2 (ptcSize k : ℝ)) := by ring
  have hne : blackPebblingPrice (ptcSinkDAG k) (ptcSink k) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top _)
      (blackPebblingPrice_le_fintypeCard (wellFounded_ptcSinkDAG k) (ptcSink k))
  have hge_nat : 2 ^ (k - 8) ≤ (blackPebblingPrice (ptcSinkDAG k) (ptcSink k)).toNat := by
    have hge := ptcSink_blackPebblingPrice_ge hk
    rw [← ENat.natCast_toNat hne] at hge
    exact_mod_cast hge
  have hprice : (2 : ℝ) ^ (k - 8) ≤
      ((blackPebblingPrice (ptcSinkDAG k) (ptcSink k)).toNat : ℝ) := by
    exact_mod_cast hge_nat
  exact lt_of_lt_of_le hfrac hprice

/-- Arbitrarily large bounded-in-degree DAGs (`in-degree ≤ 2`) with a distinguished target vertex
witnessing the `Ω(N / log₂ N)` black pebbling lower bound ([PaulTarjanCeloni1977]). -/
theorem exists_ptcSink_blackPebblingPrice_gt (n₀ : ℕ) :
    ∃ (N : ℕ) (G : Digraph (Fin N)) (w : Fin N),
      n₀ ≤ N ∧ 2 ≤ N ∧ WellFounded G.Adj ∧ (∀ v, {u | G.Adj u v}.ncard ≤ 2) ∧
        (N : ℝ) / (124928 * Real.logb 2 N) < ((blackPebblingPrice G w).toNat : ℝ) := by
  let k := max 8 n₀
  have hk8 : 8 ≤ k := le_max_left 8 n₀
  have hkn : n₀ ≤ k := le_max_right 8 n₀
  have hk_pow : k + 8 < 2 ^ (k + 8) := Nat.lt_two_pow_self
  have hN_ge_pow := two_pow_add_eight_le_ptcSize hk8
  have h2_pow : 2 ≤ 2 ^ (k + 8) := by
    calc 2 ≤ 2 ^ 1 := by decide
      _ ≤ 2 ^ (k + 8) := Nat.pow_le_pow_right (by decide) (by omega)
  exact ⟨ptcSize k, ptcSinkDAG k, ptcSink k, by omega, by omega,
    wellFounded_ptcSinkDAG k, ncard_pred_ptcSinkDAG_le_two k,
    ptcSink_blackPebblingPrice_gt hk8⟩

end Cslib.Pebbling
