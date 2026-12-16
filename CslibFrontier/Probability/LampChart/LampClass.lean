/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.CAT0.LampCertificate
public import CslibFrontier.Probability.MarkovChain.PortObstruction

/-!
# The Hadamard class of the lamp construction

Section 7 of [OpenAI2026HamiltonianPermanent] builds the lamp certificate in a fixed nonempty
class of Hadamard spaces without ports, closed under positive rescaling, closed convex subsets,
pointed ultralimits and finite `ℓ²` products; Theorem 6.1 supplies such a class. This file
bundles that class as `Cslib.Probability.LampChart.LampClass`, on top of
`Cslib.CAT0.ProductClass`, and records its nonempty members as
`Cslib.Probability.LampChart.Member`.

Ports are stated through `RotationMap.HasPorts` over the family of nonempty members, which is
the form in which the lamp placements of Lemma 7.3
(`Cslib.Probability.MarkovChain.Lamp.exists_lampPlacement`) take the absence of ports. They take
the class's rescaling and product closure in the form of `LampClass.scale` and `LampClass.prod`:
a rescaled copy, and the binary `ℓ²` product, of members embed isometrically into members. The
members carry instances `CompleteCAT0Space` and `Nonempty`, and a `LampClass` has a nonempty
member as an instance.

## Main definitions

* `Cslib.Probability.LampChart.Member`: a nonempty space in a class of Hadamard spaces.
* `Cslib.Probability.LampChart.LampClass`: the class of Hadamard spaces of Section 7.

## Main results

* `Cslib.Probability.LampChart.LampClass.scale`: positive rescalings of members are members.
* `Cslib.Probability.LampChart.LampClass.prod`: binary `ℓ²` products of members embed
  isometrically into members.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, Section 7
  ][OpenAI2026HamiltonianPermanent], at source revision
  `3344da59991ed94f9ba711217b29c1d760badfa6`.
-/

public section

namespace Cslib.Probability.LampChart

/-- A member of a class of Hadamard spaces: a nonempty space in it. -/
structure Member (M : CAT0.HadamardClass) where
  /-- The space. -/
  Y : Type
  [inst : MetricSpace Y]
  /-- The space belongs to the class. -/
  mem : M.Mem Y
  /-- The space is nonempty. -/
  ne : Nonempty Y

attribute [instance] Member.inst

instance (M : CAT0.HadamardClass) (i : Member M) : CompleteCAT0Space i.Y := M.cat0 i.Y i.mem

instance (M : CAT0.HadamardClass) (i : Member M) : Nonempty i.Y := i.ne

/-- **The class of [OpenAI2026HamiltonianPermanent, Section 7]**: Hadamard spaces closed under
positive rescaling, closed convex subsets, pointed ultralimits and finite `ℓ²` products, with a
nonempty member and without ports. -/
structure LampClass extends CAT0.ProductClass where
  /-- The class has a nonempty member. -/
  nonempty : Nonempty (Member toHadamardClass)
  /-- The nonempty members of the class have no ports. -/
  noPorts : ¬RotationMap.HasPorts fun i : Member toHadamardClass => i.Y

attribute [instance] LampClass.nonempty

namespace LampClass

variable (M : LampClass)

/-- The members of the class can be rescaled. -/
theorem scale (i : Member M.toHadamardClass) (c : ℝ) (hc : 0 < c) :
    ∃ j : Member M.toHadamardClass, ∃ e : i.Y → j.Y, ∀ a b, dist (e a) (e b) = c * dist a b := by
  have : Fact (0 < c) := ⟨hc⟩
  exact ⟨⟨CAT0.Rescaled c i.Y, M.rescale i.Y c i.mem, ⟨CAT0.Rescaled.of i.ne.some⟩⟩,
    CAT0.Rescaled.of, fun a b => CAT0.Rescaled.dist_of a b⟩

/-- The two factors of a binary product. -/
private def binY (i j : Member M.toHadamardClass) : Bool → Type := fun b => Bool.rec j.Y i.Y b

private instance binInst (i j : Member M.toHadamardClass) (b : Bool) :
    MetricSpace (binY M i j b) :=
  Bool.rec (motive := fun b => MetricSpace (binY M i j b)) j.inst i.inst b

private theorem binY_mem (i j : Member M.toHadamardClass) (b : Bool) : M.Mem (binY M i j b) := by
  cases b
  · exact j.mem
  · exact i.mem

/-- The binary `ℓ²` product of two members is (a copy of) a member. -/
theorem prod (i j : Member M.toHadamardClass) :
    ∃ k : Member M.toHadamardClass, ∃ e : i.Y × j.Y → k.Y,
      ∀ p q, dist (e p) (e q) ^ 2 = dist p.1 q.1 ^ 2 + dist p.2 q.2 ^ 2 := by
  let e : i.Y × j.Y → PiLp 2 (binY M i j) := fun p =>
    WithLp.toLp 2 fun b => Bool.rec (motive := fun b => binY M i j b) p.2 p.1 b
  refine ⟨⟨PiLp 2 (binY M i j), M.pi Bool (binY M i j) (binY_mem M i j),
    ⟨e (i.ne.some, j.ne.some)⟩⟩, e, fun p q => ?_⟩
  rw [PiLp.dist_sq_eq_sum, Fintype.sum_bool]
  rfl

end LampClass

end Cslib.Probability.LampChart
