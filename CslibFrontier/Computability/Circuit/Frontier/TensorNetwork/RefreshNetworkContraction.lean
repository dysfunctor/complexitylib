/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.RefreshRawIndex
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.RefreshNetworkFields
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.CompressorFieldBounds
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.RefreshPortTemplate

/-!
# Local contractions on the restored ports

Multiply the selected port-table coefficient by the full original tensor at each
position, and sum the old exterior half-wires inside that position. Contracting
the resulting variable-width network over the external and expander slots
implements the specified grouped port-table expansion.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.PortRefresh.BundlePlan

open Finset PartyTensor RotationMap ShrinkPacking SixPartyLayout Compressor

variable {X D K : Type} [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D] [Field K]
  {n pad d₀ B s C : ℕ} {rate : ℚ} (P : BundlePlan X n) {G : RotationMap (Fin n) D}

variable (tensor : (X × Fin n) →
  ((a : (X × Fin n) × Fin n) → BitString (P.width a.1 a.2)) → K)

private def ties (out : P.OutFields) (inc : P.InFields) : K :=
  ∏ e, ∏ j, tie (R := K) (out e ((P.arrival e).symm j)) (inc e j)

private def oldProduct (h : P.OutFields × P.InFields) : K :=
  ∏ v, P.oldCoefficient tensor v (P.halfAssignments h v)

omit [DecidableEq X] in
private theorem ties_diag (out : P.OutFields) (inc : P.InFields) :
    P.ties (K := K) out inc = if P.arriving out = inc then 1 else 0 := by
  classical
  by_cases he : P.arriving out = inc
  · subst inc
    simp [ties, arriving, tie]
  · rw [ite_eq_right he]
    have ⟨e, j, hj⟩ : ∃ e j, P.arriving out e j ≠ inc e j := by
      by_contra! same
      exact he (funext fun e => funext (same e))
    exact prod_eq_zero (mem_univ e) (prod_eq_zero (mem_univ j) (ite_eq_right hj))

private theorem oldValue
    (locality : ∀ v a b,
      (∀ e, oldSite e = v ∨ oldTarget P.base P.arrival e = v → a e = b e) →
        tensor v a = tensor v b) :
    (WidthNetwork.mk (src := oldSite) (dst := oldTarget P.base P.arrival)
      (fun e => P.width e.1 e.2) tensor locality).value =
      ∑ h : P.OutFields × P.InFields, P.oldProduct tensor h * P.ties (K := K) h.1 h.2 := by
  classical
  rw [WidthNetwork.value_eq_evaluate, WidthNetwork.evaluate, Fintype.sum_prod_type]
  let e : ((a : (X × Fin n) × Fin n) → BitString (P.width a.1 a.2)) ≃ P.OutFields :=
    ⟨fun b e j => b (e, j), fun b e => b e.1 e.2, fun _ => rfl, fun _ => rfl⟩
  refine Fintype.sum_equiv e _ _ fun b => ?_
  simp only [P.ties_diag, mul_ite, mul_one, mul_zero, Fintype.sum_ite_eq]
  exact prod_congr rfl fun v _ => (P.oldCoefficient_shared tensor locality v (e b)).symm

private def localTable {base : RefreshTie (Fin n) → ℕ} (S : RefreshTable G base K)
    (i₀ : D) {u : ℕ} (old : RefreshTie (Fin n) → ℕ)
    (payload : Fin n × D → ℕ)
    (v : Fin n) (y : WireEnds tieSrc tieDst old v)
    (bits : (a : G.PortArcs v) → BitString (u * s + payload a.val)) : K :=
  G.portMap (u := u) (s := s) i₀ S.width payload
    (fun i k j => S.entry k j (demandSlice (u := u) tieSrc tieDst old base
      (Function.update (fun _ _ _ _ => false) v y) i j)) v bits

omit [DecidableEq D] in
private theorem localTable_eq {base : RefreshTie (Fin n) → ℕ} (S : RefreshTable G base K)
    (i₀ : D) {u : ℕ} (old : RefreshTie (Fin n) → ℕ)
    (payload : Fin n × D → ℕ)
    (y : (v : Fin n) → WireEnds tieSrc tieDst old v) (v : Fin n)
    (bits : (a : G.PortArcs v) → BitString (u * s + payload a.val)) :
    localTable (u := u) S i₀ old payload v (y v) bits =
      G.portMap (u := u) (s := s) i₀ S.width payload
        (fun i k j => S.entry k j (demandSlice (u := u) tieSrc tieDst old base y i j)) v bits := by
  unfold localTable portMap
  dsimp only
  split
  · rfl
  · refine prod_congr rfl fun i _ => ?_
    congr 1
    funext a j
    simp only [demandSlice, Function.update_self]

variable (S : (z : RefreshTie (Fin n) → Fin (B + 1)) →
  RefreshTable G (fun a => s * (z a).val) K)
variable (z : X → RefreshTie (Fin n) → Fin (B + 1))

private abbrev copies (B s : ℕ) (x : X) := WireEnergyGrid.copies (univ.sup (P.blockWidth x)) B s

private abbrev Terms (d₀ B s : ℕ) (rate : ℚ) (C : ℕ) :=
  (x : X) → Admitted (D := D) (P.blockWidth x) d₀ rate C (P.copies B s x) s (S (z x)).bound

/-- The shared expander field belongs to its source block and labeled port arc. -/
def internalArc (x : X) (a : Fin n × D) : (X × Fin n) × Slot D pad :=
  ((x, a.1), .inr (.inl a.2))

omit [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D] [Field K] in
private theorem internal_incident (v : X × Fin n) (a : G.PortArcs v.2) :
    (internalArc (pad := pad) v.1 a.val).1 = v ∨
      (PortRefresh.route P.base G (finRotate n) pad (internalArc v.1 a.val)).1 = v :=
  a.property.imp (congrArg (v.1, ·)) (congrArg (v.1, ·))

/-- The local tables and their exact expander widths in one selected refresh term. -/
structure PortTerm where
  /-- Width of every expander arc at each block. -/
  width : X → Fin n × D → ℕ
  /-- The grouped table at one port, with only its demand and incident expander fields. -/
  entry : (v : X × Fin n) → WireEnds tieSrc tieDst (P.blockWidth v.1) v.2 →
    ((a : G.PortArcs v.2) → BitString (width v.1 a.val)) → K
  /-- The actual fixed job template of each region. -/
  template : ∀ x, G.PortTemplate (P.blockWidth x) (width x) K
  /-- Evaluating the selected template coordinates gives the installed coefficient. -/
  entry_eq : ∀ v ext z, entry v ext z =
    (template v.1).parameters.value ((template v.1).select v.2 ext z)

variable {P} in
/-- Reads from the restored graph, restricted to the bundles and expander arcs of this port. -/
structure PortArguments (t : P.PortTerm (G := G) (K := K)) (v : X × Fin n) where
  /-- Bundle leaving this position. -/
  out : BitString (∑ j, P.width v j)
  /-- Bundle arriving at this position. -/
  inc : BitString (∑ j, P.width (P.base.symm v) j)
  /-- Incident expander fields of the grouped map. -/
  internal : (a : G.PortArcs v.2) → BitString (t.width v.1 a.val)

namespace PortTerm

variable {P} (t : P.PortTerm (G := G) (K := K))

/-- The fixed scalar table at this actual selected port. -/
def parameters (v : X × Fin n) : LocalMapParameters K := (t.template v.1).parameters

/-- Decode the exact selected parameters of the region's installed template. -/
def select (v : X × Fin n) (ext : WireEnds tieSrc tieDst (P.blockWidth v.1) v.2)
    (bits : (a : G.PortArcs v.2) → BitString (t.width v.1 a.val)) :
    Option (Fin (t.parameters v).copies → (t.parameters v).Parameter) :=
  (t.template v.1).select v.2 ext bits

/-- Read the exact physical slots of the restored port. -/
def arguments (v : X × Fin n)
    (b : (e : (X × Fin n) × Slot D pad) → BitString (P.slotWidth t.width e)) :
    PortArguments t v :=
  ⟨b (v, .inl ()), b (P.base.symm v, .inl ()), fun a => b (internalArc v.1 a.val)⟩

/-- The actual grouped map value for one choice of the independent old half-wires. -/
def mapFactor (v : X × Fin n) (h : P.Half v) (a : PortArguments t v) : K :=
  t.entry v (P.localEnds v h a.out a.inc) a.internal

/-- Evaluate one port using a callback for its single original tensor. -/
def evaluateWith (v : X × Fin n) (a : PortArguments t v) (old : P.Half v → K) : K :=
  ∑ h, old h * t.mapFactor v h a

/-- Install this selected term, multiplying its grouped map with the entire old tensor. -/
def network (tensor : (X × Fin n) →
    ((a : (X × Fin n) × Fin n) → BitString (P.width a.1 a.2)) → K) :
    WidthNetwork Prod.fst (Prod.fst ∘ PortRefresh.route P.base G (finRotate n) pad) K where
  width := P.slotWidth t.width
  tensor v b := t.evaluateWith v (t.arguments v b) (P.oldCoefficient tensor v)
  local_eq := by
    intro v b b' h
    unfold arguments
    rw [h (v, .inl ()) (.inl rfl), h (P.base.symm v, .inl ()) (.inr (P.base.apply_symm_apply v)),
      show (fun a : G.PortArcs v.2 => b (internalArc v.1 a.val)) = _ from
        funext fun a => h _ (P.internal_incident v a)]

omit [DecidableEq X] in
/-- Use the incoming network whose physical widths specify this bundle plan. -/
noncomputable def networkFrom (N : WidthNetwork oldSite (oldTarget P.base P.arrival) K)
    (hwidth : N.width = fun e => P.width e.1 e.2) :
    WidthNetwork Prod.fst (Prod.fst ∘ PortRefresh.route P.base G (finRotate n) pad) K :=
  letI := Classical.decEq X
  t.network fun v b => N.tensor v (hwidth.symm ▸ b)

end PortTerm

namespace PortTerm

variable {P} (term : P.PortTerm (G := G) (K := K))

/-- The admitted numeric indices and the shape of this very term's port template. -/
structure IndexedPayload (d₀ B s : ℕ) (rate : ℚ) (C : ℕ) where
  indices (x : X) : Admitted (D := D) (P.blockWidth x) d₀ rate C
    (WireEnergyGrid.copies (univ.sup (P.blockWidth x)) B s) s (term.template x).table.bound
  copies_eq (x : X) :
    WireEnergyGrid.copies (univ.sup (P.blockWidth x)) B s = (term.template x).copies
  header_eq (x : X) : s = (term.template x).headerWidth
  payload_eq (x : X) (e : Fin n × D) : ((indices x).val e).val = (term.template x).payload e

/-- The selected term uses the fixed anchor and the exact numerical descriptor of the
fixed table at each old region's direction. -/
structure FollowsGrid (t : P.PortTerm (G := G) (K := K)) (i₀ : D)
    (S : (z : RefreshTie (Fin n) → Fin (B + 1)) →
      RefreshTable G (fun a => s * (z a).val) K)
    (direction : X → RefreshTie (Fin n) → Fin (B + 1)) : Prop where
  /-- The selected template has the fixed outgoing anchor. -/
  anchor (x : X) : (t.template x).anchor = i₀
  /-- The selected constant-width copy is the grid's powered direction. -/
  base (x : X) : (t.template x).base = fun a => s * (direction x a).val
  /-- The selected term exposes the number of rows in that fixed table. -/
  count (x : X) : (t.template x).table.count = (S (direction x)).count
  /-- The widest supplied field belongs to the same fixed table. -/
  bound (x : X) : (t.template x).table.bound = (S (direction x)).bound
  /-- The selected table has the exact widths and scalars of the public grid table. -/
  table_eq (x : X) : HEq (t.template x).table (S (direction x))

end PortTerm

private def chosenTerm (i₀ : D)
    (fits : ∀ x a, P.blockWidth x a ≤ ∑ _ : Fin (P.copies B s x), s * (z x a).val)
    (t : P.Terms S z d₀ B s rate C) : P.PortTerm (G := G) (K := K) where
  width x := (t x).arcWidth
  entry v := localTable (u := P.copies B s v.1) (s := s)
    (S (z v.1)) i₀ (P.blockWidth v.1) (fun a => ((t v.1).val a).val) v.2
  template x :=
    ⟨inferInstance, i₀, s, P.copies B s x, _, S (z x), fits x,
      fun a => ((t x).val a).val, fun _ => rfl⟩
  entry_eq v ext bits := by
    unfold localTable LocalMapParameters.value PortTemplate.parameters PortTemplate.select
    exact (S (z v.1)).portMap_eq_evalEntry (u := P.copies B s v.1)
      (s := s) i₀ (P.blockWidth v.1) _ _ _ _

private def child (tensor : (X × Fin n) →
    ((a : (X × Fin n) × Fin n) → BitString (P.width a.1 a.2)) → K)
    (i₀ : D) (fits : ∀ x a, P.blockWidth x a ≤ ∑ _ : Fin (P.copies B s x), s * (z x a).val)
    (t : P.Terms S z d₀ B s rate C) :
    WidthNetwork Prod.fst (Prod.fst ∘ PortRefresh.route P.base G (finRotate n) pad) K :=
  (P.chosenTerm S z i₀ fits t).network tensor

private theorem sum_ports {H U : Type} [Fintype H] [Fintype U]
    {J : X → Type} [∀ x, Fintype (J x)]
    (f : H → K) (g : H → U → (x : X) → Fin n → J x → K) :
    (∑ a : U × ((x : X) → J x), ∑ h, f h * ∏ v : X × Fin n, g h a.1 v.1 v.2 (a.2 v.1)) =
      ∑ h, f h * ∑ b, ∏ x, ∑ y, ∏ j, g h b x j y := by
  classical
  rw [sum_comm]
  refine sum_congr rfl fun h _ => ?_
  rw [← mul_sum, Fintype.sum_prod_type]
  refine congrArg (f h * ·) (sum_congr rfl fun b _ => ?_)
  simp only [Fintype.prod_prod_type]
  exact (Fintype.prod_sum (fun x y => ∏ j, g h b x j y)).symm

private theorem child_value (i₀ : D)
    (fits : ∀ x a, P.blockWidth x a ≤ ∑ _ : Fin (P.copies B s x), s * (z x a).val)
    (t : P.Terms S z d₀ B s rate C) (pad : ℕ) :
    (P.child (pad := pad) S z tensor i₀ fits t).value =
      ∑ h : P.OutFields × P.InFields, P.oldProduct tensor h *
        ∑ b : P.Bundles, ∏ x, (S (z x)).grouped i₀ (P.blockWidth x) (P.copies B s x) s
          (P.blockEnds h.1 h.2 b x) (fun e => ((t x).val e).val) := by
  classical
  let u := P.copies B s
  let w (x : X) := (t x).arcWidth
  let internal := (x : X) → (e : Fin n × D) → BitString (w x e)
  let term (h : P.OutFields × P.InFields) (b : P.Bundles) (v : X × Fin n)
      (y : (e : Fin n × D) → BitString (w v.1 e)) :=
    G.portMap (u := u v.1) (s := s) i₀ (S (z v.1)).width (fun a => ((t v.1).val a).val)
      (fun i k j => (S (z v.1)).entry k j
        (demandSlice (u := u v.1) tieSrc tieDst (P.blockWidth v.1) _
          (P.blockEnds h.1 h.2 b v.1) i j)) v.2 (fun a => y a.val)
  let assignment := (e : (X × Fin n) × Slot D pad) → BitString (P.slotWidth w e)
  let split : assignment ≃ P.Bundles × internal := P.physicalAssignments w
  let g (a : P.Bundles × internal) := ∑ h : P.OutFields × P.InFields,
    P.oldProduct tensor h * ∏ v, term h a.1 v (a.2 v.1)
  have same (bits : assignment) :
      (∏ v, ∑ h : P.Half v, P.oldCoefficient tensor v h *
        localTable (u := u v.1) (s := s) (S (z v.1)) i₀ (P.blockWidth v.1)
          (fun a => ((t v.1).val a).val) v.2
          (P.localEnds v h (bits (v, .inl ())) (bits (P.base.symm v, .inl ())))
          (fun a => bits (internalArc v.1 a.val))) = g (split bits) := by
    refine (Fintype.prod_sum _).trans (Fintype.sum_equiv P.halfAssignments.symm _ _ fun h => ?_)
    have hal := P.halfAssignments.apply_symm_apply h
    change (∏ v, P.oldCoefficient tensor v (h v) * _) =
      (∏ v, P.oldCoefficient tensor v (P.halfAssignments (P.halfAssignments.symm h) v)) * ∏ v, _
    rw [hal, ← prod_mul_distrib]
    refine prod_congr rfl fun v _ => congrArg (P.oldCoefficient tensor v (h v) * ·) ?_
    have ends := P.localEnds_eq (P.halfAssignments.symm h).1 (P.halfAssignments.symm h).2
      (split bits).1 v
    rw [hal] at ends
    exact (congrArg (localTable (u := u v.1) (s := s) (S (z v.1)) i₀ (P.blockWidth v.1)
      (fun a => ((t v.1).val a).val) v.2 · _) ends).trans (localTable_eq ..)
  exact (WidthNetwork.value_eq_evaluate _).trans
    ((sum_congr rfl fun bits _ => same bits).trans
      ((split.sum_comp g).trans
        (sum_ports (J := fun x => (e : Fin n × D) → BitString (w x e))
          (P.oldProduct tensor) (fun h (b : P.Bundles) x j y => term h b (x, j) y))))

private theorem sum_children (i₀ : D)
    (fits : ∀ x a, P.blockWidth x a ≤ ∑ _ : Fin (P.copies B s x), s * (z x a).val)
    (expansion : ∀ out inc,
      P.ties (K := K) out inc =
        ∑ t : P.Terms S z d₀ B s rate C, ∑ b : P.Bundles, ∏ x,
          (S (z x)).grouped i₀ (P.blockWidth x) (P.copies B s x) s
            (P.blockEnds out inc b x) (fun e => ((t x).val e).val))
    (locality : ∀ v a b,
      (∀ e, oldSite e = v ∨ oldTarget P.base P.arrival e = v → a e = b e) →
        tensor v a = tensor v b) :
    (WidthNetwork.mk (src := oldSite) (dst := oldTarget P.base P.arrival)
      (fun e => P.width e.1 e.2) tensor locality).value =
      ∑ t : P.Terms S z d₀ B s rate C,
        (P.child (pad := pad) S z tensor i₀ fits t).value := by
  classical
  rw [P.oldValue tensor locality]
  trans ∑ h : P.OutFields × P.InFields, ∑ t : P.Terms S z d₀ B s rate C,
      P.oldProduct tensor h * ∑ b : P.Bundles, ∏ x, (S (z x)).grouped i₀ (P.blockWidth x)
        (P.copies B s x) s (P.blockEnds h.1 h.2 b x) (fun e => ((t x).val e).val)
  · exact sum_congr rfl fun h _ => by rw [← mul_sum, expansion]
  · rw [sum_comm]
    exact sum_congr rfl fun t _ => (P.child_value tensor S z i₀ fits t pad).symm

omit [DecidableEq X] in
/-- The raw index and selected port terms depend only on the bundle plan. Installing
these terms on any network with the plan's widths gives the full refresh expansion. -/
theorem refresh_networks_widthOnly (i₀ : D)
    (expand : RefreshExpands G i₀ d₀ B s S rate C)
    (hn : 0 < n) (hf : 1 + Fintype.card D ≤ d₀) :
    let pad := d₀ - (1 + Fintype.card D)
    ∃ (m : ℕ) (idx : P.RawIndex S d₀ rate C (Fin m))
      (term : Fin m → P.PortTerm (G := G) (K := K)),
      0 < m ∧
      (∀ k, (term k).FollowsGrid i₀ S idx.direction ∧
        ∃ data : (term k).IndexedPayload d₀ B s rate C,
          ∀ x e, ((data.indices x).val e).val = ((idx.rows k) x).val e) ∧
      ∀ (N : WidthNetwork oldSite (oldTarget P.base P.arrival) K)
        (hwidth : N.width = fun e => P.width e.1 e.2),
        N.value = ∑ k, ((term k).networkFrom (pad := pad) N hwidth).value ∧
        (∀ k, Nonempty (KernelWidthHistory N.width
          ((term k).networkFrom (pad := pad) N hwidth).width (kernelFactor S))) ∧
        (∀ k, ((term k).networkFrom (pad := pad) N hwidth).energy ≤
          (d₀ + 2 * (rate : ℝ)) * N.energy + C * (Fintype.card (X × Fin n) : ℝ) ^ 2) ∧
        (∀ W, (∀ e, N.width e ≤ W) → ∀ k e, ((term k).networkFrom (pad := pad) N hwidth).width e ≤
          (W + 1) * max n (s + univ.sup (fun y => (S y).bound))) := by
  classical
  let pad := d₀ - (1 + Fintype.card D)
  obtain ⟨z, dirs, fits, expansion, _⟩ := expand X P
  let T := P.Terms S z d₀ B s rate C
  let index := Fintype.equivFin T
  let idx : P.RawIndex S d₀ rate C (Fin (Fintype.card T)) :=
    ⟨z, dirs, index.symm.trans (Equiv.piCongrRight fun x => admittedRawEquiv ..)⟩
  refine ⟨Fintype.card T, idx, fun k => P.chosenTerm S z i₀ fits (index.symm k), ?_, ?_, ?_⟩
  · refine Fintype.card_pos_iff.mpr (by_contra fun h => ?_)
    rw [not_nonempty_iff] at h
    have identity := expansion (fun _ _ _ => false) (fun _ _ _ => false)
    rw [Fintype.sum_eq_zero _ fun t => (h.false t).elim] at identity
    simp [tie] at identity
  · exact fun k =>
      ⟨⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => HEq.rfl⟩,
        ⟨index.symm k, fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  rintro ⟨w, tensor, locality⟩ hwidth
  change w = _ at hwidth
  subst w
  let make (t : T) := P.child (pad := pad) S z tensor i₀ fits t
  have same (k : Fin (Fintype.card T)) :
      (P.chosenTerm S z i₀ fits (index.symm k)).networkFrom (pad := pad)
        ⟨_, tensor, locality⟩ rfl = make (index.symm k) := rfl
  simp only [same]
  exact ⟨(P.sum_children (pad := pad) tensor S z i₀ fits expansion locality).trans
    (Fintype.sum_equiv index _ _ fun t =>
      congrArg (fun k => (make k).value) (index.symm_apply_apply t).symm),
    fun k => ⟨P.kernelWidths S z (index.symm k) hn i₀ pad⟩,
    fun k => by
      simpa only [make, pad, child, PortTerm.network, chosenTerm, WidthNetwork.energy,
        Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Fintype.sum_prod_type] using
        P.physical_energy hf rate C (fun x => (index.symm k x).arcWidth)
          (fun x => (index.symm k x).property),
    fun W hW k e => P.slotWidth_le S (fun a j => hW (a, j)) z (index.symm k) e⟩


end Cslib.Circuits.Frontier.PortRefresh.BundlePlan
