/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Init
import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Routing two flows with movable defects

A board provides nested large connected regions after small vertex deletions.
The two layers agree on the exposed switches. The lemma `two_repairs` balances
either layer exactly while preserving all inspected stars of both layers.
The theorem `impossible` shows they cannot be balanced simultaneously,
even without a restriction on the support of the flows.
-/

namespace Cslib.Logic.PL.CoupledFlow

open Finset

/-- Among 2k switches the large-modulus condition fixes the exact weight. -/
private theorem incompatible {k q t : ℕ} (hq : k < q) (ht : t ≤ 2 * k)
    (h : t % q = k) : t % 2 ≠ (k + 1) % 2 := by
  by_cases hs : t < q
  · rw [Nat.mod_eq_of_lt hs] at h
    omega
  · rw [Nat.mod_eq_sub_mod (by omega : q ≤ t), Nat.mod_eq_of_lt (by omega : t - q < q)] at h
    omega

/-- Any pins on at most k switch positions allow the two completions separately.
The set P records ones and Z records zeros. -/
private theorem completions {k q : ℕ} (hk : 0 < k) (hq : k < q)
    (P Z : Finset (Fin (2 * k))) (hd : Disjoint P Z) (hc : #(P ∪ Z) ≤ k) :
    (∃ S, P ⊆ S ∧ Disjoint S Z ∧ #S % q = k) ∧
    (∃ S, P ⊆ S ∧ Disjoint S Z ∧ #S % 2 = (k + 1) % 2) := by
  rw [card_union_of_disjoint hd] at hc
  have space : #(univ \ Z) = 2 * k - #Z := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
  have extend (t : ℕ) (h₁ : #P ≤ t) (h₂ : t ≤ 2 * k - #Z) :
      ∃ S, P ⊆ S ∧ Disjoint S Z ∧ #S = t := by
    have hs : P ⊆ univ \ Z := fun _ h => mem_sdiff.mpr
      ⟨mem_univ _, fun hz => disjoint_left.mp hd h hz⟩
    obtain ⟨S, hP, hZ, he⟩ := exists_subsuperset_card_eq hs h₁ (space.symm ▸ h₂)
    exact ⟨S, hP, disjoint_left.mpr fun _ h => (mem_sdiff.mp (hZ h)).2, he⟩
  obtain ⟨S, hP, hZ, he⟩ := extend k (by omega) (by omega)
  refine ⟨⟨S, hP, hZ, he.symm ▸ Nat.mod_eq_of_lt hq⟩, ?_⟩
  obtain ⟨T, hT, hT', hsize⟩ := extend (if #P < k then k - 1 else k + 1)
    (by split <;> omega) (by split <;> omega)
  exact ⟨T, hT, hT', by split at hsize <;> omega⟩

/-- A graph with nested connected regions after deletions.
The Prop-valued condition is the edge-invariant formulation of connectivity. -/
public structure Board where
  /-- Number of vertices. -/
  size : ℕ
  /-- Strict deletion budget. -/
  cap : ℕ
  /-- The original graph is covered by the budget. -/
  pos : 0 < cap
  /-- Directed edges. -/
  edge : Fin size → Fin size → Prop
  /-- Intact region after a set of deletions. -/
  core : Finset (Fin size) → Finset (Fin size)
  /-- Before any deletion all vertices are intact. -/
  full : core ∅ = univ
  /-- Deleted vertices are excluded. -/
  away : ∀ S i, i ∈ core S → i ∉ S
  /-- More deletions can only shrink the region. -/
  mono : ∀ S T, S ⊆ T → core T ⊆ core S
  /-- Three intact regions have a common vertex. -/
  big : ∀ S, #S < cap → 2 * size < 3 * #(core S)
  /-- Any property propagated along edges in both directions is constant on the region. -/
  conn : ∀ S, #S < cap → ∀ P : Fin size → Prop,
    (∀ i j, i ∈ core S → j ∈ core S → edge i j → P i → P j) →
    (∀ i j, i ∈ core S → j ∈ core S → edge i j → P j → P i) →
    ∀ x y, x ∈ core S → y ∈ core S → P x → P y

/-- Vertices of the board. -/
public abbrev V (L : Board) := Fin L.size
variable {L : Board}

/-- A function preserved along the edges of an intact region is constant on it. -/
public theorem constant {A : Type*} {S : Finset (V L)} (hs : #S < L.cap) (f : V L → A)
    (edge : ∀ x y, x ∈ L.core S → y ∈ L.core S → L.edge x y → f x = f y)
    {x y : V L} (hx : x ∈ L.core S) (hy : y ∈ L.core S) : f x = f y :=
  L.conn S hs (fun i => f x = f i)
    (fun i j hi hj e h => h.trans (edge i j hi hj e))
    (fun i j hi hj e h => h.trans (edge i j hi hj e).symm) x y hx hy rfl

/-- Matrix representation of directed labels, with nonedges zero on valid flows. -/
public abbrev Flow (L : Board) (A : Type*) := V L → V L → A

variable {L : Board} {A : Type*} [AddCommGroup A]

/-- Charge supported on one vertex. -/
public abbrev pt (i : V L) (z : A) : V L → A := Pi.single i z

/-- Sum of outgoing labels minus incoming labels at a vertex. -/
@[expose] public def div (f : Flow L A) (v : V L) := ∑ u, (f v u - f u v)

public theorem sum_div (f : Flow L A) : ∑ v, div f v = 0 := by
  simp only [div, sum_sub_distrib]
  exact sub_eq_zero.mpr sum_comm

/-- Nonedges carry zero labels. -/
@[expose] public def Valid (f : Flow L A) := ∀ i j, ¬ L.edge i j → f i j = 0

/-- The imbalance is realizable using only edges internal to the intact region. -/
@[expose] public def Routed (S : Finset (V L)) (b : V L → A) : Prop :=
  ∃ f : Flow L A, (∀ i j, ¬ (i ∈ L.core S ∧ j ∈ L.core S ∧ L.edge i j) → f i j = 0) ∧ div f = b

variable {S : Finset (V L)} {b c : V L → A}

public theorem div_add (f g : Flow L A) : div (f + g) = div f + div g := by
  funext v
  simp only [div, Pi.add_apply, add_sub_add_comm, sum_add_distrib]

private theorem Routed.zero : Routed S (0 : V L → A) :=
  ⟨0, fun _ _ _ => rfl, by ext v; simp [div]⟩

private theorem Routed.add (hb : Routed S b) (hc : Routed S c) : Routed S (b + c) := by
  obtain ⟨f, hf, rfl⟩ := hb
  obtain ⟨g, hg, rfl⟩ := hc
  exact ⟨f + g, fun i j h => by simp [hf i j h, hg i j h], div_add _ _⟩

private theorem Routed.edge {i j : V L} (hi : i ∈ L.core S) (hj : j ∈ L.core S)
    (e : L.edge i j) (z : A) : Routed S (pt i z - pt j z) := by
  refine ⟨Pi.single i (pt j z), ?_, ?_⟩
  · intro a b h
    by_cases h₁ : a = i
    · subst a
      have h₂ : b ≠ j := fun he => h (he.symm ▸ And.intro hi ⟨hj, e⟩)
      simp [pt, h₂]
    · simp [pt, h₁]
  · funext v
    simp [div, sum_sub_distrib, pt, Pi.single_apply, ite_apply, sum_ite_irrel]

public theorem transfer (hs : #S < L.cap) {i j : V L} (hi : i ∈ L.core S) (hj : j ∈ L.core S)
    (z : A) : Routed S (pt i z - pt j z) := by
  let P (u : V L) := Routed S (pt u z - pt j z)
  have he (u v) (hu : u ∈ L.core S) (hv : v ∈ L.core S) (e : L.edge u v) : P u = P v := by
    have forward := Routed.edge hu hv e z
    have back := Routed.edge hu hv e (-z)
    unfold pt at back
    rw [Pi.single_neg, Pi.single_neg, neg_sub_neg] at back
    apply propext
    constructor
    · intro h
      simpa only [P, sub_add_sub_cancel] using back.add h
    · intro h
      simpa only [P, sub_add_sub_cancel] using forward.add h
  have h : P j := by simpa [P] using (Routed.zero (S := S) (A := A))
  exact Eq.mp (constant hs P he hj hi) h

/-- Move the total imbalance to the specified vertex. -/
@[expose] public def defect (b : V L → A) (g : V L) := b - pt g (∑ v, b v)

/-- All residual charge can be routed to any one intact vertex. -/
public theorem route (hs : #S < L.cap) (hb : ∀ i, i ∉ L.core S → b i = 0)
    {g : V L} (hg : g ∈ L.core S) : Routed S (defect b g) := by
  have aux (T : Finset (V L)) : Routed S (∑ i ∈ T, (pt i (b i) - pt g (b i))) := by
    induction T using Finset.induction_on with
    | empty => rw [sum_empty]; exact Routed.zero
    | @insert i T hi ih =>
      rw [sum_insert hi]
      refine Routed.add ?_ ih
      by_cases h : i ∈ L.core S
      · exact transfer hs h hg (b i)
      · unfold pt
        rw [hb i h, Pi.single_zero, Pi.single_zero, sub_zero]
        exact Routed.zero
  have he : defect b g = ∑ i, (pt i (b i) - pt g (b i)) := by
    funext v
    simp [defect, sum_sub_distrib, pt, Pi.single_apply, sum_ite_irrel]
  exact he.symm ▸ aux univ

/-- Preserve all edges except those strictly inside the connected region. -/
@[expose] public def Fixed (S : Finset (V L)) (f g : Flow L A) : Prop :=
  ∀ i j, (i ∉ L.core S ∨ j ∉ L.core S) → g i j = f i j

/-- A valid flow satisfying all demands except possibly at one intact vertex. -/
@[expose] public def Near (S : Finset (V L)) (b : V L → A) (f : Flow L A) : Prop :=
  Valid f ∧ ∃ g ∈ L.core S, div f = defect b g

public theorem repair (hs : #S < L.cap) {f : Flow L A} (hf : Near S b f)
    (hc : ∀ i, i ∉ L.core S → c i = b i) {g : V L} (hg : g ∈ L.core S) :
    ∃ h, Valid h ∧ Fixed S f h ∧ div h = defect c g := by
  obtain ⟨hv, r, hr, he⟩ := hf
  have hd (i) (hi : i ∉ L.core S) : (c - div f) i = 0 := by
    have hne : i ≠ r := fun e => hi (e.symm ▸ hr)
    simp [hc i hi, he, defect, pt, hne]
  obtain ⟨d, hz, hdiv⟩ := route hs hd hg
  refine ⟨f + d, ?_, ?_, ?_⟩
  · intro i j h
    simp [hv i j h, hz i j (fun a => h a.2.2)]
  · intro i j h
    have hh := hz i j (fun a => h.elim (· a.1) (· a.2.1))
    simp [hh]
  · rw [div_add, hdiv]
    simp only [defect, Pi.sub_apply, sum_sub_distrib, sum_div, sub_zero, ← add_sub_assoc,
      add_sub_cancel_left]

public theorem start (b : V L → A) : ∃ f, Near ∅ b f := by
  have hs := L.big ∅ (by simpa using L.pos)
  rw [L.full, card_univ, Fintype.card_fin] at hs
  let g : V L := ⟨0, by omega⟩
  have hg : g ∈ L.core ∅ := by simp [L.full]
  obtain ⟨f, hf, he⟩ := route (by simpa using L.pos)
    (b := b) (by simp [L.full]) hg
  exact ⟨f, fun i j h => hf i j (fun a => h a.2.2), g, hg, he⟩

end Cslib.Logic.PL.CoupledFlow

namespace Cslib.Logic.PL.CoupledFlow

open Finset

/-- One of the twice k shared binary switches. -/
public abbrev Switch (k : ℕ) := Fin (2 * k)
/-- Indices of the switches set to one. -/
public abbrev Setting (k : ℕ) := Finset (Switch k)

variable {L : Board} {k : ℕ} (p : Switch k → V L) (sink : V L)

/-- Unit charges from active switches, with the target subtracted at the sink. -/
@[expose] public def charge (r t : ℕ) (s : Setting k) (v : V L) : ZMod r :=
  (∑ i, if i ∈ s then pt (p i) 1 v else 0) - pt sink (t : ZMod r) v

private theorem charge_sum (r t : ℕ) (s : Setting k) :
    ∑ v, charge p sink r t s v = (#s : ZMod r) - t := by
  simp only [charge, sum_sub_distrib]
  rw [sum_comm]
  simp [pt, Pi.single_apply, sum_ite_irrel]

private theorem balance_iff {r t : ℕ} {s : Setting k} :
    (∑ v, charge p sink r t s v) = 0 ↔ #s % r = t % r := by
  rw [charge_sum, sub_eq_zero, ZMod.natCast_eq_natCast_iff]
  rfl

/-- Unsatisfiability before compilation. This even holds on the complete graph. -/
public theorem impossible {q : ℕ} (hq : k < q) (s : Setting k)
    (x : Flow L (ZMod 2)) (y : Flow L (ZMod q))
    (hx : div x = charge p sink 2 (k + 1) s) (hy : div y = charge p sink q k s) : False := by
  have he : #s % q = k % q :=
    (balance_iff p sink).mp (by rw [← hy, sum_div])
  rw [Nat.mod_eq_of_lt hq] at he
  exact incompatible hq (by simpa [Switch] using card_le_univ s) he
    ((balance_iff p sink).mp (by rw [← hx, sum_div]))

/-- Switches whose positions lie outside the intact region. -/
@[expose] public def exposed (S : Finset (V L)) := univ.filter fun i => p i ∉ L.core S

/-- The two settings coincide on the listed switches. -/
@[expose] public def Agree (E s t : Setting k) := ∀ i ∈ E, i ∈ s ↔ i ∈ t

private theorem preserve {E s t : Setting k} {S : Finset (V L)} (he : exposed p S ⊆ E)
    (h : Agree E s t) (r a : ℕ) (v : V L) (hv : v ∉ L.core S) :
    charge p sink r a t v = charge p sink r a s v := by
  simp only [charge]
  congr 1
  apply sum_congr rfl
  intro i _
  by_cases e : v = p i
  · subst v
    simp only [h i (he (mem_filter.mpr ⟨mem_univ _, hv⟩))]
  · simp [pt, e]

private theorem two_settings {q : ℕ} (hk : k > 0) (hq : k < q)
    (s E : Setting k) (hc : #E ≤ k) :
    (∃ t, Agree E s t ∧ #t % q = k) ∧ (∃ t, Agree E s t ∧ #t % 2 = (k + 1) % 2) := by
  have hd : Disjoint (E ∩ s) (E \ s) :=
    disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h').2 (mem_inter.mp h).2
  have hb : (E ∩ s) ∪ (E \ s) ⊆ E :=
    union_subset inter_subset_left sdiff_subset
  have ha (t : Setting k) (h₁ : E ∩ s ⊆ t) (h₂ : Disjoint t (E \ s)) : Agree E s t := by
    intro i hi
    exact ⟨fun h => h₁ (mem_inter.mpr ⟨hi, h⟩),
      fun h => Classical.byContradiction fun hn => disjoint_left.mp h₂ h (mem_sdiff.mpr ⟨hi, hn⟩)⟩
  obtain ⟨⟨t, h₁, h₂, ht⟩, ⟨u, h₃, h₄, hu⟩⟩ :=
    completions hk hq _ _ hd ((card_le_card hb).trans hc)
  exact ⟨⟨t, ha t h₁ h₂, ht⟩, u, ha u h₃ h₄, hu⟩

/-- The order of quantifiers permits moving the defect after the new owners are chosen. -/
@[expose] public def Flexible (S : Finset (V L)) {r : ℕ} (a : ℕ) (f : Flow L (ZMod r))
    (t : Setting k) :=
  ∀ g ∈ L.core S, ∃ h, Valid h ∧ Fixed S f h ∧ div h = defect (charge p sink r a t) g

/-- A solution with prescribed boundary values and no remaining defect. -/
@[expose] public def Exact (S : Finset (V L)) {r : ℕ} (a : ℕ) (f : Flow L (ZMod r))
    (t : Setting k) :=
  ∃ h, Valid h ∧ Fixed S f h ∧ div h = charge p sink r a t

private theorem exact_of_flexible {S : Finset (V L)} {r a : ℕ} {f : Flow L (ZMod r)} {t : Setting k}
    (h : Flexible p sink S a f t) (hne : (L.core S).Nonempty) (ht : #t % r = a % r) :
    Exact p sink S a f t := by
  obtain ⟨g, hg⟩ := hne
  obtain ⟨x, hx, hf, he⟩ := h g hg
  exact ⟨x, hx, hf, by simpa [defect, (balance_iff p sink).mpr ht, pt] using he⟩

public theorem two_repairs {q : ℕ} (hk : k > 0) (hq : k < q) (S T : Finset (V L))
    (hc : #S < L.cap ∧ #T < L.cap) (hb : #(exposed p S ∪ exposed p T) ≤ k)
    {s : Setting k} {x : Flow L (ZMod 2)} {y : Flow L (ZMod q)}
    (hx : Near S (charge p sink 2 (k + 1) s) x) (hy : Near T (charge p sink q k s) y) :
    (∃ t, Agree (exposed p S ∪ exposed p T) s t ∧
        Flexible p sink S (k + 1) x t ∧ Exact p sink T k y t) ∧
    (∃ t, Agree (exposed p S ∪ exposed p T) s t ∧
        Exact p sink S (k + 1) x t ∧ Flexible p sink T k y t) := by
  obtain ⟨⟨t, ht, hq'⟩, ⟨u, hu, h₂⟩⟩ := two_settings hk hq s _ hb
  have fx (a) (ha : Agree (exposed p S ∪ exposed p T) s a) :
      Flexible p sink S (k + 1) x a := fun _ hg =>
    repair (by omega) hx (preserve p sink subset_union_left ha _ _) hg
  have fy (a) (ha : Agree (exposed p S ∪ exposed p T) s a) :
      Flexible p sink T k y a := fun _ hg =>
    repair (by omega) hy (preserve p sink subset_union_right ha _ _) hg
  have nx : (L.core S).Nonempty := hx.2.imp fun _ h => h.1
  have ny : (L.core T).Nonempty := hy.2.imp fun _ h => h.1
  exact ⟨⟨t, ht, fx t ht, exact_of_flexible p sink (fy t ht) ny
    (hq'.trans (Nat.mod_eq_of_lt hq).symm)⟩,
    u, hu, exact_of_flexible p sink (fx u hu) nx h₂, fy u hu⟩

end Cslib.Logic.PL.CoupledFlow

namespace Cslib.Logic.PL.CoupledFlow

open Finset

variable {L : Board} {D : ℕ} {S : Finset (V L)} {A : Type*} [AddCommGroup A]

/-- The board fits the pins and two extra sets of D owners with strict triple overlap. -/
@[expose] public def Room (S : Finset (V L)) (D : ℕ) :=
  #S + 2 * D < L.cap

end Cslib.Logic.PL.CoupledFlow

namespace Cslib.Logic.PL.CoupledFlow

open Finset

variable {L : Board} {D k q : ℕ}

/-- Spending the extra star budget on a union leaves an intact region. -/
public theorem Room.union {S U : Finset (V L)} (h : Room S D) (hu : #U ≤ 2 * D) :
    Room (S ∪ U) 0 := by
  have le := (card_union_le S U).trans (Nat.add_le_add_left hu #S)
  simp only [Room, mul_zero, add_zero]
  exact le.trans_lt h

public theorem intact_nonempty {S : Finset (V L)} (h : Room S D) : (L.core S).Nonempty := by
  have he := Nat.le_add_right #S (2 * D)
  have := L.big _ (he.trans_lt h)
  rw [← card_pos]
  omega

variable {A : Type*} [AddCommGroup A] {f : Flow L A} {b : V L → A}

public theorem Near.weaken {S T : Finset (V L)} (h : Near T b f) (hs : S ⊆ T) : Near S b f := by
  obtain ⟨hv, g, hg, hd⟩ := h
  exact ⟨hv, g, L.mono _ _ hs hg, hd⟩

public theorem near_exact {S : Finset (V L)} (h : Room S D) (hv : Valid f) (hd : div f = b) :
    Near S b f := by
  obtain ⟨g, hg⟩ := intact_nonempty h
  have hz : ∑ i, b i = 0 := by rw [← hd, sum_div]
  exact ⟨hv, g, hg, by simpa [defect, hz, pt] using hd⟩

end Cslib.Logic.PL.CoupledFlow
