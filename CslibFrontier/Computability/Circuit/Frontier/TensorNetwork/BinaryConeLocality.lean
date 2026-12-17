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

end VertexIteration

end BlockTables

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane

namespace Cslib.Circuits.Frontier.ShrinkPacking.Geometry

open SixPartyLayout

variable {X T L : Type} {d : ℕ} [AddGroup T] {G : Geometry X T L d}
    [Fintype X] [Fintype T] [Fintype L] [DecidableEq X] [DecidableEq T] [DecidableEq L]
    {R : Type} [CommSemiring R]

end Cslib.Circuits.Frontier.ShrinkPacking.Geometry

namespace Cslib.Circuits.Frontier.ShrinkPacking.ShrinkGrid

open Geometry SixPartyLayout

variable {K : Type} [Field K] (S : ShrinkGrid K)

variable {X T L : Type} [AddGroup T] {d : ℕ} {G : Geometry X T L d}
    [Fintype X] [Fintype T] [Fintype L] [DecidableEq X] [DecidableEq T] [DecidableEq L]

end Cslib.Circuits.Frontier.ShrinkPacking.ShrinkGrid

namespace Cslib.Circuits.Frontier.PortRefresh.BundlePlan

open Finset PartyTensor RotationMap ShrinkPacking

variable {X D K : Type} [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D] [Field K]
  {n pad : ℕ} {P : BundlePlan X n} {G : RotationMap (Fin n) D}

end Cslib.Circuits.Frontier.PortRefresh.BundlePlan
