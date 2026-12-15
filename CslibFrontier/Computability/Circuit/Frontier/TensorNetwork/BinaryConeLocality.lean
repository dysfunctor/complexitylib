/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryIteratedNetworks

/-!
# The cone of a final vertex is fixed by the layout bits

A history of the weighted iteration chooses, at each shrinking level, a layout bit. All other
data of a placement history are propositions or are computed from the levels. So two placement
histories from the same input level with the same layout bits are equal, and so are their
terminal levels and their placement maps.

The cone of a terminal vertex is the fiber of the placement map over it: the original positions
that it owns. Hence the cone depends only on the layout bits, which are a short public datum
(one bit per shrinking level).

The layout bit of a shrinking level is the cheaper of two layouts for the widths of all motifs
of that level, so it is a global function of the guesses of that level.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane

open Geometry PortRefresh SixPartyLayout

/-- A level is determined by its physical route. -/
theorem Level.eq_of_route {n degree bits : ℕ} {A B : Level n degree bits}
    (h : A.route = B.route) : A = B := by
  obtain ⟨baseA, loopA, shiftA⟩ := A
  obtain ⟨baseB, loopB, shiftB⟩ := B
  have at_zero (a : Fin n × Fin degree) := congrArg (fun f => f (a, 0)) h
  simp only [Level.route, Equiv.prodShear_apply, Equiv.coe_addRight, zero_add,
    Prod.mk.injEq] at at_zero
  have hb : baseA = baseB := Equiv.ext fun a => (at_zero a).1
  have hs : shiftA = shiftB := funext fun a => (at_zero a).2
  subst hb hs
  rfl

namespace ShrinkVertexStep

variable {n j r out : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}

/-- **One shrinking step is fixed by its layout bit.** Two steps from the same level with
the same layout reach the same level and are equal. -/
theorem eq_of_layout {B₁ B₂ : Level (n * 2 ^ tagBits (2 ^ j)) out r}
    (s₁ : ShrinkVertexStep A B₁) (s₂ : ShrinkVertexStep A B₂) (h : s₁.layout = s₂.layout) :
    B₁ = B₂ ∧ HEq s₁ s₂ := by
  obtain ⟨g₁, c₁, cm₁, ir₁, l₁, or₁⟩ := s₁
  obtain ⟨g₂, c₂, cm₂, ir₂, l₂, or₂⟩ := s₂
  subst c₁ c₂
  change l₁ = l₂ at h
  subst h
  have route : B₁.route = B₂.route := by
    let k := tagBits (2 ^ j)
    let := (A.shrinkGeometry).compactIdentifierOrder supplyNumbers l₁ out (Nat.two_pow_pos j)
    let ids := ((packedNumbers n k).prodCongr (Equiv.refl (Fin out))).prodCongr
      (Equiv.refl (BitString r))
    refine Equiv.ext fun x => ?_
    obtain ⟨dart, rfl⟩ := ids.surjective x
    exact (or₁ dart).trans (or₂ dart).symm
  have same := Level.eq_of_route route
  subst same
  exact ⟨rfl, HEq.rfl⟩

end ShrinkVertexStep

namespace ShrinkVertexHistory

variable {port suffix : ℕ}

/-- The layout bits of the shrinking levels, in order. -/
def layouts {js : List ℕ} {n : ℕ} {A : Level n (2 ^ js.headD port) (laneBits port suffix js)}
    {B : Level (beforeRefresh js n) (2 ^ port) (port + suffix)} :
    ShrinkVertexHistory port suffix js A B → List Bool
  | .nil _ => []
  | .cons step rest => step.layout :: layouts rest

/-- **A shrinking history is fixed by its layout bits.** -/
theorem eq_of_layouts {js : List ℕ} {n : ℕ}
    {A : Level n (2 ^ js.headD port) (laneBits port suffix js)}
    {B₁ B₂ : Level (beforeRefresh js n) (2 ^ port) (port + suffix)}
    (h₁ : ShrinkVertexHistory port suffix js A B₁) (h₂ : ShrinkVertexHistory port suffix js A B₂)
    (h : h₁.layouts = h₂.layouts) : B₁ = B₂ ∧ HEq h₁ h₂ := by
  induction h₁ with
  | nil A =>
    cases h₂
    exact ⟨rfl, HEq.rfl⟩
  | cons step rest ih =>
    cases h₂ with
    | cons step' rest' =>
      simp only [layouts, List.cons.injEq] at h
      obtain ⟨same, steps⟩ := step.eq_of_layout step' h.1
      subst same
      cases eq_of_heq steps
      obtain ⟨last, tails⟩ := ih rest' h.2
      subst last
      cases eq_of_heq tails
      exact ⟨rfl, HEq.rfl⟩

end ShrinkVertexHistory

namespace ShrinkVertexHistory

variable {port suffix : ℕ}

/-- **The layout bit of a shrinking level is global.** In a history matched by a guess tape,
the layout of the first level is the cheaper layout for the widths of the selected payloads of
all motifs of that level. -/
theorem layout_eq_cheaperLayout {K : Type} [Field K] (S : ShrinkGrid K) {j : ℕ} {js : List ℕ}
    {n : ℕ} {A : Level n (2 ^ j) (shrinkBits j (laneBits port suffix js))}
    {B : Level (n * 2 ^ tagBits (2 ^ j)) (2 ^ js.headD port) (laneBits port suffix js)}
    {C : Level (beforeRefresh js (n * 2 ^ tagBits (2 ^ j))) (2 ^ port) (port + suffix)}
    (step : ShrinkVertexStep A B) (rest : ShrinkVertexHistory port suffix js B C)
    {N : A.Network K} {M : C.Network K} {tape : PayloadTape (guessRows port suffix (j :: js) n)}
    (h : MatchesGuessTape S (.cons step rest) N M tape) :
    ∃ (term : step.geometry.PackedTerm (step.inputNetwork N) step.layout (2 ^ js.headD port)
        (cyclicTag (tagNumbers (tagBits (2 ^ j)))))
      (data : S.SelectedGridTerm (step.inputNetwork N) term),
      step.layout = cheaperLayout (fun m => (data.choice m).width) := by
  obtain ⟨term, _, layout, data, _, _⟩ := h
  exact ⟨term, data, layout.trans (congrArg cheaperLayout (funext data.width_eq))⟩

end ShrinkVertexHistory

namespace BlockVertexHistory

variable {D : Type} {port d₀ pad suffix n : ℕ}
  {ports : RotationMap (Fin (2 ^ port)) D} {hn : 2 ≤ 2 ^ port}
  {nl : ∀ v i, ports.neighbor v i ≠ v} {slots : Slot D pad ≃ Fin d₀} {js : List ℕ}
  {A : Level n (2 ^ js.headD port) (laneBits port suffix js)}

/-- The layout bits of the shrinking levels of a block. -/
def layouts {F : Level (beforeRefresh js n * 2 ^ port) d₀ suffix}
    (history : BlockVertexHistory ports hn nl slots js A F) : List Bool :=
  history.shrinking.layouts

/-- **A block is fixed by its layout bits.** The refresh is a function of the level reached by
shrinking. -/
theorem eq_of_layouts {F₁ F₂ : Level (beforeRefresh js n * 2 ^ port) d₀ suffix}
    (b₁ : BlockVertexHistory ports hn nl slots js A F₁)
    (b₂ : BlockVertexHistory ports hn nl slots js A F₂) (h : b₁.layouts = b₂.layouts) :
    F₁ = F₂ ∧ HEq b₁ b₂ := by
  obtain ⟨m₁, s₁, r₁⟩ := b₁
  obtain ⟨m₂, s₂, r₂⟩ := b₂
  obtain ⟨same, shrinks⟩ := ShrinkVertexHistory.eq_of_layouts s₁ s₂ h
  subst same
  cases eq_of_heq shrinks
  subst r₁ r₂
  exact ⟨rfl, HEq.rfl⟩

end BlockVertexHistory

namespace BlockTables

variable {K D : Type} [Field K] [Fintype D] [DecidableEq D] {B : BlockTables K D}

namespace VertexIteration

/-- The layout bits of every shrinking level of every block, block by block. -/
def layouts {r t n : ℕ} {L : Level n B.degree (B.inputLanes r t)}
    {F : Level (B.outputBases t n) B.degree r} :
    VertexIteration B r t L F → List (List Bool)
  | .nil _ => []
  | .cons block rest => block.layouts :: layouts rest

omit [Field K] [DecidableEq D] in
/-- **A placement history is fixed by its layout bits.** Two placement histories from the
same level with the same layout bits reach the same terminal level and are equal. -/
theorem eq_of_layouts {r t n : ℕ} {L : Level n B.degree (B.inputLanes r t)}
    {F₁ F₂ : Level (B.outputBases t n) B.degree r}
    (h₁ : VertexIteration B r t L F₁) (h₂ : VertexIteration B r t L F₂)
    (h : h₁.layouts = h₂.layouts) : F₁ = F₂ ∧ HEq h₁ h₂ := by
  induction h₁ with
  | nil L =>
    cases h₂
    exact ⟨rfl, HEq.rfl⟩
  | cons block rest ih =>
    cases h₂ with
    | cons block' rest' =>
      simp only [layouts, List.cons.injEq] at h
      obtain ⟨same, blocks⟩ := BlockVertexHistory.eq_of_layouts block block' h.1
      subst same
      cases eq_of_heq blocks
      obtain ⟨last, tails⟩ := ih rest' h.2
      subst last
      cases eq_of_heq tails
      exact ⟨rfl, HEq.rfl⟩

/-- The cone of a terminal vertex: the original positions that it owns. -/
abbrev cone {r t n : ℕ} {L : Level n B.degree (B.inputLanes r t)}
    {F : Level (B.outputBases t n) B.degree r} (history : VertexIteration B r t L F)
    (v : Fin (B.outputBases t n) × BitString r) : Type :=
  {u : Fin n × BitString (B.inputLanes r t) // history.place u = v}

omit [Field K] [DecidableEq D] in
/-- **The placement map depends only on the layout bits.** -/
theorem place_eq_of_layouts {r t n : ℕ} {L : Level n B.degree (B.inputLanes r t)}
    {F₁ F₂ : Level (B.outputBases t n) B.degree r}
    (h₁ : VertexIteration B r t L F₁) (h₂ : VertexIteration B r t L F₂)
    (h : h₁.layouts = h₂.layouts) : h₁.place = h₂.place := by
  obtain ⟨same, histories⟩ := eq_of_layouts h₁ h₂ h
  subst same
  cases eq_of_heq histories
  rfl

omit [Field K] [DecidableEq D] in
/-- **The cone of every terminal vertex depends only on the layout bits.** Two placement
histories with the same layout bits have the same cones. -/
theorem cone_eq_of_layouts {r t n : ℕ} {L : Level n B.degree (B.inputLanes r t)}
    {F₁ F₂ : Level (B.outputBases t n) B.degree r}
    (h₁ : VertexIteration B r t L F₁) (h₂ : VertexIteration B r t L F₂)
    (h : h₁.layouts = h₂.layouts) (v : Fin (B.outputBases t n) × BitString r) :
    h₁.cone v = h₂.cone v := by
  rw [cone, cone, place_eq_of_layouts h₁ h₂ h]

end VertexIteration

end BlockTables

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane

namespace Cslib.Circuits.Frontier.ShrinkPacking.Geometry

open SixPartyLayout

variable {X T L : Type} {d : ℕ} [AddGroup T] {G : Geometry X T L d}
    [Fintype X] [Fintype T] [Fintype L] [DecidableEq X] [DecidableEq T] [DecidableEq L]
    {R : Type} [CommSemiring R]

/-- **One shrinking level, locality of the packed tensor.** At fixed widths and layout, the
packed tensor at a position reads the old tensors only at the positions it owns, and the party
maps only at the motif sites placed at it. -/
theorem packedTensor_eq_of_local (O : G.BundleOrder) (w : Dart X T L d → ℕ) (hd : 0 < d)
    {first : Bool} {out : ℕ} (width : G.Motif → Supply → ℕ)
    (pos : ∀ e : Shared first, 0 < keptCount d out first e) (next : Equiv.Perm T)
    (original original' : (u : OldPosition X T L d) → G.OldArgs w u → R)
    (F F' : (m : G.Motif) → (p : Party) → BitString (targetWidth (O.demandAt w m) p) →
      SourceFields (width m) p → R) (v : Position X T L)
    (z : (a : G.IncidentSlots (first := first) (out := out) next v) →
      BitString (G.paddedWidth width a.val))
    (owners : ∀ u, G.relocate first u = v → original u = original' u)
    (maps : ∀ m p, G.roleSite first m (site first p) = v → F m p = F' m p) :
    packedTensor O w hd width pos next original F v z =
      packedTensor O w hd width pos next original' F' v z := by
  classical
  refine (G.packedTensor_eq_localMaps width pos next v z O w hd original F).trans
    (Eq.trans ?_ (G.packedTensor_eq_localMaps width pos next v z O w hd original' F').symm)
  unfold contractLocalFactors
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun y _ => congrArg₂ (· * ·)
    (Finset.prod_congr rfl fun u _ => ?_) (Finset.prod_congr rfl fun m _ => ?_)
  · exact congrFun (owners u.val u.property) (a u)
  · beta_reduce
    unfold partyMaps
    rw [maps m.motif m.party m.roleSite_eq]

end Cslib.Circuits.Frontier.ShrinkPacking.Geometry

namespace Cslib.Circuits.Frontier.ShrinkPacking.ShrinkGrid

open Geometry SixPartyLayout

variable {K : Type} [Field K] (S : ShrinkGrid K)

/-- Grid entries agree when their directions agree and their payloads and inputs agree up to
the induced transport. -/
theorem partyEntry_congr {old : Demand → ℕ} {u : ℕ} {z z' : Demand → Fin (S.resolution + 1)}
    (hz : z = z')
    (fits : ∀ p, targetWidth old p ≤ ∑ _ : Fin u, targetWidth (fun e => S.power * (z e).val) p)
    (fits' : ∀ p, targetWidth old p ≤ ∑ _ : Fin u, targetWidth (fun e => S.power * (z' e).val) p)
    (c : AdmittedPayload old S.rate S.allowance u S.power (S.shape z).bound)
    (c' : AdmittedPayload old S.rate S.allowance u S.power (S.shape z').bound) (hc : HEq c c')
    (p : Party) (x : BitString (targetWidth old p)) (input : SourceFields c.width p)
    (input' : SourceFields c'.width p) (hin : HEq input input') :
    S.partyEntry old z fits c.val p x input = S.partyEntry old z' fits' c'.val p x input' := by
  subst hz
  cases hc
  cases hin
  rfl

variable {X T L : Type} [AddGroup T] {d : ℕ} {G : Geometry X T L d}
    [Fintype X] [Fintype T] [Fintype L] [DecidableEq X] [DecidableEq T] [DecidableEq L]

/-- **One shrinking level, locality in the guesses.** Take two selected grid terms of one
layout, on input networks with the same widths, with the same bundle order and the same
payload widths. Suppose the input tensors agree at the old positions owned by a position, and
the selected payloads agree at the motifs with a party site at that position. Then the packed
tensors at that position agree. -/
theorem SelectedGridTerm.tensor_heq_of_local {N N' : G.InputNetwork K} {first : Bool}
    {out : ℕ} {next : Equiv.Perm T} {term : G.PackedTerm N first out next}
    {term' : G.PackedTerm N' first out next}
    (data : S.SelectedGridTerm N term) (data' : S.SelectedGridTerm N' term')
    (hw : N.width = N'.width) (horder : term.order = term'.order)
    (hwidth : term.width = term'.width) (v : Position X T L)
    (owners : ∀ u, G.relocate first u = v → HEq (N.tensor u) (N'.tensor u))
    (choices : ∀ m p, G.roleSite first m (site first p) = v →
      HEq (data.choice m) (data'.choice m)) :
    HEq (term.network.tensor v) (term'.network.tensor v) := by
  obtain ⟨w, tn, ln⟩ := N
  obtain ⟨w', tn', ln'⟩ := N'
  change w = w' at hw
  subst hw
  obtain ⟨o, dp, wd, kp, en⟩ := term
  obtain ⟨o', dp', wd', kp', en'⟩ := term'
  change o = o' at horder
  change wd = wd' at hwidth
  subst horder hwidth
  refine heq_of_eq (funext fun a => ?_)
  refine packedTensor_eq_of_local o w dp wd kp next _ _ en en' v _ (fun u hu => ?_)
    (fun m p hm => ?_)
  · funext args
    exact congrFun (eq_of_heq (owners u hu)) _
  · funext x supply
    have hdir : data.direction m = data'.direction m := funext fun e =>
      Fin.ext ((data.direction_eq m e).trans (data'.direction_eq m e).symm)
    refine (data.entry_eq m p x supply).trans (Eq.trans ?_ (data'.entry_eq m p x supply).symm)
    exact S.partyEntry_congr hdir _ _ _ _ (choices m p hm) p x _ _
      ((cast_heq _ _).trans (cast_heq _ _).symm)

end Cslib.Circuits.Frontier.ShrinkPacking.ShrinkGrid

namespace Cslib.Circuits.Frontier.PortRefresh.BundlePlan

open Finset PartyTensor RotationMap ShrinkPacking

variable {X D K : Type} [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D] [Field K]
  {n pad : ℕ} {P : BundlePlan X n} {G : RotationMap (Fin n) D}

omit [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D] [Field K] in
/-- Template values agree when the templates and the expander arguments agree up to the
transport of the announced widths. -/
theorem templateValue_congr [CommSemiring K] {old : RefreshTie (Fin n) → ℕ}
    {a a' : Fin n × D → ℕ} (ha : a = a') {T : G.PortTemplate old a K}
    {T' : G.PortTemplate old a' K} (hT : HEq T T') (p : Fin n)
    {ext ext' : WireEnds tieSrc tieDst old p} (he : ext = ext')
    {z : (e : G.PortArcs p) → BitString (a e.val)}
    {z' : (e : G.PortArcs p) → BitString (a' e.val)} (hz : HEq z z') :
    T.parameters.value (T.select p ext z) = T'.parameters.value (T'.select p ext' z') := by
  subst ha he
  cases hT
  cases hz
  rfl

omit [Fintype X] [Fintype D] [DecidableEq D] in
/-- **One refresh, locality.** The restored tensor at a port reads the selected term only
through the template and expander widths of its own region, the old network only through the
old coefficient of its own port, and the assignment only on its incident slots. Widths of other
regions may differ. -/
theorem PortTerm.network_tensor_eq_of_local (t t' : P.PortTerm (G := G) (K := K))
    (tensor tensor' : (X × Fin n) →
      ((a : (X × Fin n) × Fin n) → BitString (P.width a.1 a.2)) → K)
    (v : X × Fin n) (hwidth : t.width v.1 = t'.width v.1)
    (htemplate : HEq (t.template v.1) (t'.template v.1))
    (hold : P.oldCoefficient tensor v = P.oldCoefficient tensor' v)
    (b : (e : (X × Fin n) × Slot D pad) → BitString ((t.network (pad := pad) tensor).width e))
    (b' : (e : (X × Fin n) × Slot D pad) → BitString ((t'.network (pad := pad) tensor').width e))
    (hb : ∀ e, e.1 = v ∨ (PortRefresh.route P.base G (finRotate n) pad e).1 = v →
      HEq (b e) (b' e)) :
    (t.network tensor).tensor v b = (t'.network tensor').tensor v b' := by
  obtain ⟨x, j⟩ := v
  change t.evaluateWith (x, j) (t.arguments (x, j) b) (P.oldCoefficient tensor (x, j)) =
    t'.evaluateWith (x, j) (t'.arguments (x, j) b') (P.oldCoefficient tensor' (x, j))
  rw [← hold]
  refine sum_congr rfl fun h _ => congrArg _ ?_
  have hout : b ((x, j), .inl ()) = b' ((x, j), .inl ()) := eq_of_heq (hb _ (Or.inl rfl))
  have hinc : b (P.base.symm (x, j), .inl ()) = b' (P.base.symm (x, j), .inl ()) :=
    eq_of_heq (hb _ (Or.inr (P.base.apply_symm_apply (x, j))))
  refine (t.entry_eq _ _ _).trans (Eq.trans ?_ (t'.entry_eq _ _ _).symm)
  refine templateValue_congr hwidth htemplate j (congrArg₂ (P.localEnds (x, j) h) hout hinc) ?_
  refine Function.hfunext rfl fun a a' same => ?_
  cases same
  exact hb _ (a.property.imp (congrArg (x, ·)) (congrArg (x, ·)))

end Cslib.Circuits.Frontier.PortRefresh.BundlePlan
