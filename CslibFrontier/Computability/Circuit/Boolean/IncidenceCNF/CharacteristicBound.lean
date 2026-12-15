/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.MultilinearSpecialization
public import CslibFrontier.Computability.Circuit.Arithmetic.SignedHamiltonianTransfer
import CslibFrontier.Computability.Circuit.Arithmetic.HamiltonianCycle.LowerBound
public import CslibFrontier.Computability.Circuit.Arithmetic.DegreeComponentBorder
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import CslibFrontier.Computability.Circuit.Boolean.IncidenceCNF.FieldNoPorts

/-!
# Uniformity of the incidence-CNF bound within a characteristic

For a single infinite algebraically closed field, a Hamiltonian-cycle bound in its wire-ports
case suffices. Its no-ports case supplies the dictionary bound. Specializing exact circuits then
gives the same exponent and threshold over every field of the given characteristic.
-/

public section

namespace Cslib.Circuits.IncidenceCNF

open Filter

universe u

/-- On `n` vertices and `N = n + n.choose 2` bits, every syntactically multilinear circuit
over `F` computing the multilinear extension of the incidence CNF has at least
`2 ^ (N ^ δ)` gates. -/
@[expose] def SMLBoundAt (F : Type*) [Field F] (δ : ℝ) (n : ℕ) : Prop :=
  ∀ A : Circuit (arithSignature F) (n + n.choose 2) 1,
    A.IsSyntacticallyMultilinear → A.ComputesMultilinear (fn n) →
      (2 : ℝ) ^ (((n + n.choose 2 : ℕ) : ℝ) ^ δ) ≤ A.size

/-- A single threshold for the incidence-CNF gate bound works over every field of
characteristic `p`. -/
@[expose] def UniformSMLBound (p : ℕ) (δ : ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ (F : Type*) [Field F] [CharP F p], SMLBoundAt F δ n

/-- Specializing circuit constants to an algebraically closed field `K` preserves gate count.
Thus a lower bound over `K` works with the same exponent and threshold throughout its
characteristic. -/
theorem SMLBound.uniform {K : Type} [Field K] [IsAlgClosed K] {δ : ℝ}
    (h : SMLBound K δ) (p : ℕ) [CharP K p] : UniformSMLBound p δ := by
  refine h.mono fun n hn F _ _ A hA hf => ?_
  obtain ⟨φ, hcompute⟩ := A.exists_specialization_of_computesMultilinear K p hf
  exact hn (A.mapOp (ArithOp.map φ)) (hA.map_constants φ) hcompute

/-- Restrict the uniform bound to a particular field. -/
theorem UniformSMLBound.specialize {p : ℕ} {δ : ℝ} (h : UniformSMLBound.{u} p δ)
    (F : Type u) [Field F] [CharP F p] : SMLBound F δ :=
  h.mono fun _ hn => hn F

/-- Assuming the ports implication over one infinite algebraically closed field `K`,
the qualitative incidence-CNF lower bound holds uniformly over fields of its characteristic.
In positive characteristic one can take the algebraic closure of the prime field. -/
theorem exists_uniform_rpow_le_size_of_portsHCBound (K : Type) [Field K] [IsAlgClosed K]
    [Infinite K] (p : ℕ) [CharP K p] (hports : PartyTensor.HasPorts K → PortsHCBound K) :
    ∃ δ > 0, UniformSMLBound p δ := by
  obtain ⟨δ, hδ, hK⟩ := exists_rpow_le_size_of_bounds K K
    ((em (PartyTensor.HasPorts K)).imp hports (noPortsDictionaryBound_of_not_hasPorts K))
  exact ⟨δ, hδ, SMLBound.uniform hK p⟩

open Arithmetic Turing.MultiTapeTM.Universal

/-- Excluding approximation at the diagonal size over one algebraically closed field
suffices. Project the exact Hamiltonian-cycle circuit to the signed polynomial. Passing
this projected circuit to its degree component costs no further gates. -/
theorem exists_uniform_rpow_le_size_of_diagonal (K : Type) [Field K] [IsAlgClosed K]
    [Infinite K] (p : ℕ) [CharP K p]
    (diag : PartyTensor.HasPorts K → ∃ σ : ℝ, 0 < σ ∧ ∀ᶠ n : ℕ in atTop,
      ¬ ApproximatedWithinDegree (MvPolynomial.map (Int.castRingHom K) (Signed.polynomial n)) n
        ⌊(2 : ℝ) ^ ((n : ℝ) ^ σ)⌋₊) :
    ∃ δ > 0, UniformSMLBound p δ := by
  refine exists_uniform_rpow_le_size_of_portsHCBound K p fun hp => ?_
  obtain ⟨σ, hσ, hard⟩ := diag hp
  obtain ⟨q, hq, project⟩ := Signed.exists_eventual_hc_projection
  refine exists_exact_hc_bound_of_projected_family
    (fun n => MvPolynomial.map (Int.castRingHom K) (Signed.polynomial n))
    hq (fun n m h => project n m h K) hσ ?_
  refine hard.mono fun n hn s hs => le_of_not_gt fun hlt => ?_
  exact hn ((hs.mono (Nat.le_floor hlt.le)).approximatedWithin.atDegree n)

end Cslib.Circuits.IncidenceCNF
