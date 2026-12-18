/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.Algebraic.CoupledFlow.Conditioning
public import CslibFrontier.Logics.Propositional.Algebraic.CoupledFlow.Signals
import CslibFrontier.Logics.Propositional.Algebraic.CoupledFlow.Calculus
import CslibFrontier.Logics.Propositional.Algebraic.CoupledFlow.Moments

/-!
# A coupled-flow barrier for exact cover by distinct triples

Use two incompatible modular totals. Every supported partial assignment leaves
enough switches free for either repair. In characteristic two use the odd
alphabet for the layer retaining a defect. Otherwise use the binary alphabet.
The two matrices of local counts are positive. Their coprime denominators
yield a signed integral solution by Bézout. The support invariant is stable
under any number of rounds of local exclusions.

## Main results

* `board_barrier` proves survival and joint support from a local interpretation
  on a board meeting the stated size and deletion conditions.
-/

namespace Cslib.Logic.PL.CoupledFlow

open Finset

/-- Normalized integral moments from integer numerators of two scaled solutions.
The linear map can comprise all lifted constraints at once. -/
private theorem signed_lift {V W : Type*} [AddCommGroup V] [AddCommGroup W]
    (A : V →+ W) {b : W}
    {q r s : ℕ} (hq : Odd q) {x y : V}
    (hx : A x = ((2 ^ r : ℕ) : ℤ) • b) (hy : A y = ((q ^ s : ℕ) : ℤ) • b) :
    ∃ z, A z = b := by
  have hc := (Nat.coprime_two_left.mpr hq).pow r s
  have he := Nat.gcd_eq_gcd_ab (2 ^ r) (q ^ s)
  rw [hc.gcd_eq_one, Nat.cast_one, mul_comm, mul_comm (↑(q ^ s : ℕ) : ℤ)] at he
  refine ⟨Nat.gcdA (2 ^ r) (q ^ s) • x + Nat.gcdB (2 ^ r) (q ^ s) • y, ?_⟩
  rw [map_add, map_zsmul, map_zsmul, hx, hy, smul_smul, smul_smul, ← add_smul, ← he, one_smul]

end Cslib.Logic.PL.CoupledFlow

namespace Cslib.Logic.PL.CoupledFlow

open Finset

variable {I W : Type*} [AddCommGroup W]

/-- Lift without introducing nonzero entries where both numerators vanish. -/
private theorem supported_lift (B : (I → ℤ) →+ W) {b : W} {q r s : ℕ} (hq : Odd q)
    {x y : I → ℤ} (hx : B x = ((2 ^ r : ℕ) : ℤ) • b)
    (hy : B y = ((q ^ s : ℕ) : ℤ) • b) :
    ∃ z, B z = b ∧ ∀ i, z i ≠ 0 → x i ≠ 0 ∨ y i ≠ 0 := by
  let J := {i // x i = 0 ∧ y i = 0}
  let proj : (I → ℤ) →+ (J → ℤ) :=
    { toFun := fun f j => f j.val, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have px : proj x = 0 := funext fun j => j.property.1
  have py : proj y = 0 := funext fun j => j.property.2
  obtain ⟨z, hz⟩ := signed_lift (B.prod proj) (b := (b, 0)) (r := r) (s := s)
    hq (x := x) (y := y) (by simp [hx, px]) (by simp [hy, py])
  refine ⟨z, congrArg Prod.fst hz, ?_⟩
  intro i hi
  by_contra! h
  exact hi (congrFun (show proj z = 0 from congrArg Prod.snd hz) ⟨i, h⟩)

variable [Fintype I]

/-- The unnormalized sum is PSD. Its positive scalar normalization has the same support. -/
private theorem positive_sum {J : Type*} [Fintype J] (M : J → I → I → ℤ)
    (h : ∀ a, Positive (M a)) : Positive (fun i j => ∑ a, M a i j) := by
  intro c
  simp only [Int.cast_sum, mul_sum]
  simp_rw [show ∀ i, ∑ j, ∑ a, c i * c j * (M a i j : ℝ) =
    ∑ a, ∑ j, c i * c j * (M a i j : ℝ) from fun i => sum_comm]
  rw [sum_comm]
  exact sum_nonneg fun a _ => h a c

end Cslib.Logic.PL.CoupledFlow

namespace Cslib.Logic.PL.CoupledFlow

open Finset

variable {I J : Type} {L : Board} {k q d r : ℕ}

open scoped Classical in
private noncomputable def owners (o : I → V L) (a : Pattern I d) := a.vars.image o

private theorem owner_le (o : I → V L) (a : Pattern I d) : #(owners o a) ≤ d :=
  card_image_le.trans a.small

open scoped Classical in
private theorem own_sub {o : I → V L} {a : Pattern I d} {U : Finset I} (h : a.vars ⊆ U) :
    owners o a ⊆ U.image o := image_subset_image h

variable [Fintype I]

open scoped Classical in
private structure Model (L : Board) (r : ℕ) (H : I → Finset J) (F : Set (Pattern I d))
    (a : Pattern I d) where
  S : Finset (V L)
  b : V L → ZMod r
  z : Flow L (ZMod r)
  owner : I → V L
  bits : Flow L (ZMod r) → I → Bool
  room : Room S (2 * d)
  near : Near S b z
  local_eq : ∀ i x y, (∀ u v, u = owner i ∨ v = owner i → x u v = y u v) → bits x i = bits y i
  pinned : ∀ x, OnPins S (x - z) → matchesOn a (bits x)
  correct : ∀ U : Finset I, #U ≤ 2 * d → ∀ x, Near (S ∪ U.image owner) b x →
    OnPins S (x - z) → Allowed H F a U (bits x)

variable {p : Switch k → V L} {sink : V L} {H : I → Finset J}
    (E : Encoding (view p sink q) H)

private def Works (p : Switch k → V L) (sink : V L) (S : Finset (V L)) (w : State L k q) :=
  Near S (charge p sink 2 (k + 1) w.s) w.x ∧ Near S (charge p sink q k w.s) w.y

open scoped Classical in
private def Safe (a : Pattern I d) :=
  ∃ w, Works p sink (owners E.owner a) w ∧ matchesOn a (E.bits w)

private theorem safe_empty : Safe E (empty I d) := by
  obtain ⟨x, hx⟩ := start (charge p sink 2 (k + 1) ∅)
  obtain ⟨y, hy⟩ := start (charge p sink q k ∅)
  exact ⟨⟨∅, x, y⟩, by simpa [Works, owners, empty] using And.intro hx hy,
    by simp [matchesOn, empty]⟩

private theorem near_at {A : Type} [AddCommGroup A] {S : Finset (V L)} {b : V L → A} {x}
    (h : Near S b x) {v} (hv : v ∈ S) : div x v = b v := by
  obtain ⟨_, g, hg, he⟩ := h
  have hn : v ≠ g := fun e => L.away _ _ hg (e ▸ hv)
  simp [he, defect, pt, hn]

private theorem allowed_of_works {S : Finset (V L)} {F : Set (Pattern I d)}
    (hs : ∀ c ∈ F, ¬ Safe E c) {a : Pattern I d} {w : State L k q}
    (ha : matchesOn a (E.bits w)) (U : Finset I) (hw : Works p sink (S ∪ U.image E.owner) w) :
    Allowed H F a U (E.bits w) := by
  refine ⟨ha, ?_, ?_⟩
  · intro l hl hu
    apply E.correct l hl w
    intro i hi
    have mem := mem_union_right S (mem_image_of_mem E.owner (hu hi))
    exact ⟨hw.1.1, hw.2.1, near_at hw.1 mem, near_at hw.2 mem⟩
  · intro c hc hu hmatch
    have sub : owners E.owner c ⊆ S ∪ U.image E.owner :=
      (own_sub hu).trans subset_union_right
    exact hs c hc ⟨w, ⟨hw.1.weaken sub, hw.2.weaken sub⟩, hmatch⟩

private theorem mask_eq {v : V L} {x y : Flow L (ZMod r)}
    (h : ∀ i j, i = v ∨ j = v → x i j = y i j) : mask v x = mask v y := by
  funext i j
  unfold mask
  split
  · exact h i j (by assumption)
  · rfl

private theorem pins_kept {a : Pattern I d} {w w' : State L k q} (ha : matchesOn a (E.bits w))
    (hs : Agree (exposed p (owners E.owner a) ∪ exposed p (owners E.owner a)) w.s w'.s)
    (hx : OnPins (owners E.owner a) (w'.x - w.x))
    (hy : OnPins (owners E.owner a) (w'.y - w.y)) : matchesOn a (E.bits w') := by
  intro i hi
  have h : E.owner i ∈ owners E.owner a := mem_image_of_mem _ hi
  refine Eq.trans (E.local_eq i w' w ?_) (ha i hi)
  simp only [view, State.mk.injEq]
  refine ⟨?_, mask_eq ?_, mask_eq ?_⟩
  · ext j
    by_cases e : p j = E.owner i
    · have he : j ∈ exposed p (owners E.owner a) :=
        mem_filter.mpr ⟨mem_univ _, fun hc => L.away _ _ hc (e.symm ▸ h)⟩
      simp [e, hs j (mem_union_left _ he)]
    · simp [e]
  · intro u v hu
    exact (onPins_iff _ _ _).mp hx u v
      (hu.imp (fun e => by rw [e]; exact h) (fun e => by rw [e]; exact h))
  · intro u v hu
    exact (onPins_iff _ _ _).mp hy u v
      (hu.imp (fun e => by rw [e]; exact h) (fun e => by rw [e]; exact h))

private theorem on_trans {S : Finset (V L)} {x y z : Flow L (ZMod r)}
    (h : OnPins S (z - y)) (f : Fixed S x y) : OnPins S (z - x) := by
  rw [onPins_iff] at h ⊢
  exact fun i j he => (h i j he).trans ((onPins_iff _ _ _).mp (same_pins f) i j he)

open scoped Classical in
private theorem conditioned_models (hk : 0 < k) (hq : k < q)
    (hl : 5 * d < L.cap) (hp : ∀ S : Finset (V L), #S ≤ d → #(exposed p S) ≤ k)
    {F : Set (Pattern I d)} (hf : ∀ c ∈ F, ¬ Safe E c) {a : Pattern I d} (ha : Safe E a) :
    Nonempty (Model L 2 H F a) ∧ Nonempty (Model L q H F a) := by
  obtain ⟨w, hw, hw'⟩ := ha
  let S := owners E.owner a
  have hs : #S ≤ d := owner_le _ _
  have rm : Room S (2 * d) := by
    unfold Room
    omega
  obtain ⟨⟨t, at', ft, yt⟩, ⟨u, au, xu, fu⟩⟩ :=
    two_repairs p sink hk hq S S (by constructor <;> omega)
      (by simpa only [union_self] using hp S hs) hw.1 hw.2
  have room {U : Finset I} (hu : #U ≤ 2 * d) :=
    rm.union (U := U.image E.owner) ((card_image_le.trans hu).trans (by omega))
  obtain ⟨g, hg⟩ := intact_nonempty rm
  constructor
  · obtain ⟨y, vy, fy, dy⟩ := yt
    obtain ⟨z, vz, fz, dz⟩ := ft g hg
    have keep (x) (hx : OnPins S (x - z)) : matchesOn a (E.bits ⟨t, x, y⟩) :=
      pins_kept E hw' at' (on_trans hx fz) (same_pins fy)
    refine ⟨⟨S, _, z, E.owner, fun x => E.bits ⟨t, x, y⟩, rm, ⟨vz, g, hg, dz⟩, ?_, keep, ?_⟩⟩
    · intro i x x' he
      exact E.local_eq i _ _ (by simp only [view, mask_eq he])
    · intro U hu x hx hpin
      exact allowed_of_works E hf (keep x hpin) U
        ⟨hx, near_exact (room hu) vy dy⟩
  · obtain ⟨x, vx, fx, dx⟩ := xu
    obtain ⟨z, vz, fz, dz⟩ := fu g hg
    have keep (y) (hy : OnPins S (y - z)) : matchesOn a (E.bits ⟨u, x, y⟩) :=
      pins_kept E hw' au (same_pins fx) (on_trans hy fz)
    refine ⟨⟨S, _, z, E.owner, fun y => E.bits ⟨u, x, y⟩, rm, ⟨vz, g, hg, dz⟩, ?_, keep, ?_⟩⟩
    · intro i y y' he
      exact E.local_eq i _ _ (by simp only [view, mask_eq he])
    · intro U hu y hy hpin
      exact allowed_of_works E hf (keep y hpin) U
        ⟨near_exact (room hu) vx dx, hy⟩

end Cslib.Logic.PL.CoupledFlow

namespace Cslib.Logic.PL.CoupledFlow

open Finset MvPolynomial

variable {I J : Type} [Fintype I] {L : Board} {d r : ℕ} {K : Type} [Field K]
variable {H : I → Finset J} {F : Set (Pattern I d)} {a : Pattern I d}

variable (M : Model L r H F a)

private theorem agree_bits {U : Finset I} {x y : Flow L (ZMod r)}
    (h : ∀ i j, i ∈ U.image M.owner ∨ j ∈ U.image M.owner → x i j = y i j)
    (i) (hi : i ∈ U) : M.bits x i = M.bits y i := by
  refine M.local_eq i x y fun u v he => h u v ?_
  have h' := mem_image_of_mem M.owner hi
  rcases he with e | e
  · exact .inl (e.symm ▸ h')
  · exact .inr (e.symm ▸ h')

private theorem match_dep (c : Pattern I d) :
    Depends (owners M.owner c) (indicator fun x => matchesOn c (M.bits x)) := by
  intro x y he
  have e : matchesOn c (M.bits x) ↔ matchesOn c (M.bits y) := by
    unfold matchesOn
    exact forall_congr' fun i => forall_congr' fun hi => by rw [agree_bits M he i hi]
  classical
  simp [indicator, e]

open scoped Classical in
private theorem pc_model [NeZero r] (hr : (r : K) ≠ 0) (ps : List (MvPolynomial I K))
    (h : ∀ p ∈ ps, Input H F a p) :
    Nonempty (Model L r H F a) → ¬ PC.RefutableInDegree ps (2 * d) := by
  rintro ⟨N⟩ ref
  let u := fun i x => fieldBit K (N.bits x i)
  have loc (v) : Depends {N.owner v} (u v) := by
    intro x y hxy
    exact congrArg (fieldBit K) (N.local_eq v x y (fun i j e => hxy i j (by simpa using e)))
  apply over_field hr N.room N.near u N.owner loc ps _ ref
  intro p hp
  obtain ⟨U, hu, dep, ok⟩ := h p hp
  have ht := (card_image_le (s := U) (f := N.owner)).trans hu
  obtain ⟨g, hg⟩ := intact_nonempty (N.room.union (U := U.image N.owner) (by omega))
  refine ⟨U.image N.owner, ht, fun x y eq => dep _ _ (agree_bits N eq), g, hg, ?_⟩
  intro x vx dx pinx
  exact ok _ (N.correct U hu x ⟨vx, g, hg, dx⟩ pinx)

end Cslib.Logic.PL.CoupledFlow

namespace Cslib.Logic.PL.CoupledFlow

open Finset

variable {I J : Type} [Fintype I] {L : Board} {d r : ℕ} [NeZero r]
variable {H : I → Finset J} {F : Set (Pattern I d)} {a : Pattern I d}

private def power (L : Board) := Fintype.card (V L) * Fintype.card (V L)

open scoped Classical in
private theorem moment_model (M : Model L r H F a) :
    ∃ G, Gram H F a (r ^ power L) G := by
  let T (i : Pattern I d) := owners M.owner i
  let e (i : Pattern I d) x := matchesOn i (M.bits x)
  let f (i) := Event M.S M.z (e i)
  have ht (i) : #(T i) ≤ d := owner_le _ _
  obtain ⟨x, hx⟩ := corrected_pairs M.room M.near T
    (fun i => Nat.mul_le_mul_left 2 (ht i))
  have small (i j) : #(T i ∪ T j) ≤ 2 * d :=
    (card_union_le _ _).trans (by have := ht i; have := ht j; omega)
  have hp : Positive (Counts f x) := counts_positive M.room f x (fun i j =>
    ⟨_, small i j, event_local (match_dep M i) subset_union_left,
      event_local (match_dep M j) subset_union_right, (hx i j).2⟩)
  obtain ⟨c, _, hc⟩ := denominator M.S r
  let g (u : Pair I d) := Counts f x u.1 u.2
  refine ⟨c • g, pow_pos (NeZero.pos _) _, ?_, ?_, ?_⟩
  · intro t
    have nonneg := mul_nonneg (Nat.cast_nonneg (α := ℝ) c) (hp t)
    simp only [mul_sum] at nonneg
    simp only [Pi.smul_apply, nsmul_eq_mul, Int.cast_mul, Int.cast_natCast, g]
    convert nonneg using 1
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => mul_left_comm _ _ _
  · intro u
    rw [Pi.smul_apply, nsmul_eq_mul]
    exact mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  · intro l
    let V' (u : Pair I d) := T u.1 ∪ T u.2
    let E (u : Pair I d) (y) := both u (M.bits y)
    have V_eq (u : Pair I d) : V' u = (scope u).image M.owner := by
      simp only [V', T, owners, scope, image_union]
    have dep (u : Pair I d) : Depends (V' u) (indicator (E u)) := by
      rw [V_eq]
      intro y z h
      have agree (i : Pattern I d) (hi : i.vars ⊆ scope u) : e i y ↔ e i z :=
        forall_congr' fun j => forall_congr' fun hj => by
          rw [agree_bits M h j (hi hj)]
      have eq : E u y ↔ E u z :=
        and_congr (agree u.1 subset_union_left) (agree u.2 subset_union_right)
      simp [indicator, eq]
    have law : LocalLaw M.S (2 * d) M.b M.z V' E l.lhs l.rhs := by
      obtain ⟨U, hu, hd, ok⟩ := l.valid
      refine ⟨U.image M.owner, card_image_le.trans hu, ?_, ?_⟩
      · intro m n h
        exact hd m n (fun i hi => h i (by rw [V_eq]; exact image_subset_image hi))
      · intro y hy pin
        exact ok _ (M.correct U hu y hy pin)
    have eq : g = fun u => hits (Event M.S M.z (E u)) (x u.1 u.2) := by
      funext u
      unfold g Counts hits
      congr 2
      apply filter_congr
      intro y _
      change ((_ ∧ _) ∧ (_ ∧ _)) ↔ (_ ∧ _ ∧ _)
      tauto
    rw [eq, map_nsmul, linear_lift M.room M.near V' (fun u => small u.1 u.2) E dep
      (fun u => x u.1 u.2) (fun u => (hx u.1 u.2).2) _ _ law, smul_smul, hc]
    rfl

end Cslib.Logic.PL.CoupledFlow

namespace Cslib.Logic.PL.CoupledFlow

open Finset

variable {I J : Type} [Fintype I] {d n : ℕ} {H : I → Finset J}
    {F : Set (Pattern I d)} {a : Pattern I d} {g : Pair I d → ℤ}

open scoped Classical in
private theorem combine {q s : ℕ} (odd : Odd q) {x y : Pair I d → ℤ}
    (hx : Solves H F a (2 ^ s) x) (hy : Solves H F a (q ^ s) y) :
    ∃ z, Solves H F a 1 z ∧ ∀ i, z i ≠ 0 → x i ≠ 0 ∨ y i ≠ 0 := by
  let A := AddMonoidHom.pi (fun l : Law H F a => l.lhs)
  let b := fun l : Law H F a => l.rhs
  obtain ⟨z, hz, supp⟩ := supported_lift A (b := b) (x := x) (y := y) (r := s) (s := s) odd
    (by funext l; rw [Pi.smul_apply, natCast_zsmul]; exact hx l)
    (by funext l; rw [Pi.smul_apply, natCast_zsmul]; exact hy l)
  exact ⟨z, fun l => (congrFun hz l).trans (one_smul ℕ _).symm, supp⟩

end Cslib.Logic.PL.CoupledFlow

namespace Cslib.Logic.PL.CoupledFlow

open Finset MvPolynomial

variable {I J : Type} [Fintype I] {L : Board} {d r q k : ℕ} {H : I → Finset J}
    {F : Set (Pattern I d)} {a : Pattern I d}

open scoped Classical in
private theorem joint_of_witnesses {P : Pattern I d → Prop} (hn : P (empty I d))
    {q s : ℕ} (odd : Odd q)
    (data : ∀ a, P a → (∃ x, Gram H {i | ¬ P i} a (2 ^ s) x) ∧
      ∃ y, Gram H {i | ¬ P i} a (q ^ s) y) :
    ∃ n G, Gram H {i | ¬ P i} (empty I d) n G ∧
      ∀ a, a ∉ {i | ¬ P i} → ∃ z, Solves H {i | ¬ P i} a 1 z ∧
        ∀ i, z (i, i) ≠ 0 → 0 < G (a, i) := by
  let bad := {i | ¬ P i}
  choose X hx using fun a : Subtype P => (data a a.property).1
  choose Y hy using fun a : Subtype P => (data a a.property).2
  let ix := Subtype P × Bool
  let M (t : ix) := if t.2 then Y t.1 else X t.1
  let N (t : ix) := if t.2 then q ^ s else 2 ^ s
  have hm (t : ix) : Gram H bad t.1.val (N t) (M t) := by
    rcases t with ⟨i, _ | _⟩
    · exact hx i
    · exact hy i
  let G (u : Pair I d) := ∑ t : ix, M t u
  have pos (t : ix) (u) (h : M t u ≠ 0) : 0 < G u :=
    sum_pos' (fun i _ => (hm i).2.2.1 u)
      ⟨t, mem_univ _, lt_of_le_of_ne ((hm t).2.2.1 u) h.symm⟩
  have hg : Gram H bad (empty I d) (∑ t, N t) G := by
    refine ⟨sum_pos' (fun _ _ => Nat.zero_le _)
      ⟨(⟨_, hn⟩, false), mem_univ _, (hm _).1⟩, ?_, ?_, ?_⟩
    · exact positive_sum (fun t i j => M t (i, j)) (fun t => (hm t).2.1)
    · exact fun u => sum_nonneg fun t _ => (hm t).2.2.1 u
    · intro l
      have he : G = ∑ t, M t := by funext u; rw [Finset.sum_apply]
      rw [he, map_sum, sum_smul]
      exact sum_congr rfl fun t _ => ((hm t).2.2.2.forget (Set.Subset.rfl (s := bad))) l
  refine ⟨_, G, hg, fun a ha => ?_⟩
  let i : Subtype P := ⟨a, Classical.byContradiction ha⟩
  obtain ⟨z, hz, hz'⟩ := combine odd (hx i).2.2.2 (hy i).2.2.2
  refine ⟨z, hz, fun j hj => ?_⟩
  have ne : z (a, j) ≠ 0 := (hz.anchor j) ▸ hj
  exact (hz' _ ne).elim (pos (i, false) _) (pos (i, true) _)

private theorem passes (odd : Odd q) (bin : Nonempty (Model L 2 H F a))
    (other : Nonempty (Model L q H F a)) : ¬ Reject H F a := by
  have : NeZero q := ⟨by obtain ⟨t, ht⟩ := odd; omega⟩
  intro reject
  cases reject with
  | pc K ps laws refute =>
    by_cases h : (2 : K) = 0
    · have hq : (q : K) ≠ 0 := by
        obtain ⟨t, ht⟩ := odd
        rw [ht]
        simp [h]
      exact pc_model hq ps laws other refute
    · exact pc_model (by simpa using h) ps laws bin refute
  | positive failure => exact failure ⟨_, moment_model bin.some⟩
  | integer failure =>
    obtain ⟨x, hx⟩ := moment_model bin.some
    obtain ⟨y, hy⟩ := moment_model other.some
    obtain ⟨z, hz, _⟩ := combine odd hx.2.2.2 hy.2.2.2
    exact failure ⟨z, hz⟩

/-- The extra conditioning test is obtained by protecting patterns at twice
the requested width. At least half the switches lie in the intact region. -/
public theorem board_barrier {d : ℕ} {L : Board}
    (hn : L.size = 96 * d) (hc : 10 * d < L.cap)
    {I J : Type} [Fintype I] (H : I → Finset J)
    (p : Switch (48 * d) → V L) (hp : Function.Injective p) (sink : V L)
    (E : Encoding (view p sink (48 * d + 1)) H) :
    SurvivesConditioning H d ∧ Joint H d := by
  have hk : 0 < 48 * d := by
    have := sink.isLt
    omega
  have hq : 48 * d < 48 * d + 1 := by omega
  have hl : 5 * (2 * d) < L.cap := by omega
  have ho : Odd (48 * d + 1) := ⟨24 * d, by omega⟩
  have he (S : Finset (V L)) (hs : #S ≤ 2 * d) : #(exposed p S) ≤ 48 * d := by
    have le : #(exposed p S) ≤ #(univ \ L.core S) := by
      exact card_le_card_of_injOn p
        (fun i hi => mem_sdiff.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩) hp.injOn
    rw [card_sdiff_of_subset (subset_univ _), card_univ] at le
    have h := L.big S (by omega)
    simp only [Fintype.card_fin, hn] at le h
    omega
  let bad := {i : Pattern I (2 * d) | ¬ Safe E i}
  have models (a : Pattern I (2 * d)) (ha : Safe E a) :=
    conditioned_models E hk hq hl he (F := bad) (fun _ h => h) ha
  have data (a : Pattern I (2 * d)) (ha : Safe E a) :=
    And.intro (moment_model (models a ha).1.some) (moment_model (models a ha).2.some)
  obtain ⟨n, G, hg, signed⟩ :=
    joint_of_witnesses (s := power L) (safe_empty E) ho data
  apply survives_conditioning hg signed
  intro a ha
  obtain ⟨b, u⟩ := models a (Classical.byContradiction ha)
  exact passes ho b u

end Cslib.Logic.PL.CoupledFlow
