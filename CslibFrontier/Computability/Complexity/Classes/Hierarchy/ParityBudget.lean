/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Constructible
public import CslibFrontier.Computability.Complexity.Classes.Hierarchy.ShortDesc
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Decode
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Bound
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.NatPolynomial
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolynomialPadding
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import CslibFrontier.Tactic.PolyTime

/-!
# Preparing the parity diagonal's two unary clocks

Compute the clock and the envelope length in binary, divide in binary, and convert only
the two quotients to unary. Polynomial work on the binary values is linear in their unary
magnitudes, so scaling the budgets costs linear time in the input and the original clock.
-/

namespace Cslib.Complexity.Diagonal

open Encoding (encProd undelimit)
open Turing.MultiTapeTM Turing.MultiTapeTM.Universal

/-- Prepare the certificate length and simulation fuel in unary from the diagonal input.
The encoding places the framed certificate length before the simulation fuel. -/
public theorem computableInO_parityBudgets {g overhead : ℕ → ℕ} (hg : TimeConstructible g)
    (ho : ComputableInPolyTime overhead encNat encNat) :
    ComputableInOWithOutput (fun x : List Bool =>
      let envelope := (undelimit x).length
      let budget := g x.length / (overhead envelope + 1)
      (budget / (envelope + 1), budget)) encBits (encProd encUnary encUnary)
      (fun x => x.length + g x.length) (fun x => x.length + g x.length) := by
  let scale (p : ℕ × ℕ) := p.2 / (overhead p.1 + 1)
  have heBound (x : List Bool) : x.length + (undelimit x).length ≤ 2 * (x.length + 1) := by
    have := length_undelimit_le x
    omega
  have he : ComputableInOWithOutput (fun x : List Bool => (undelimit x).length)
      encBits encNat List.length List.length :=
    (ComputableInOWithOutput.lengthNat.comp ComputableInOWithOutput.undelimit).mono 2 heBound
      heBound
  have hscale : ComputableInPolyTime scale (encProd encNat encNat) encNat := by polytime [scale]
  have hcert : ComputableInPolyTime (fun p : ℕ × ℕ => scale p / (p.1 + 1))
      (encProd encNat encNat) encNat := by fun_prop
  let source := he.prod hg.computableInO
  have hsc := ComputableInOWithOutput.natToUnary.comp (hscale.natPair_inO.comp source)
  have hce := ComputableInOWithOutput.natToUnary.comp (hcert.natPair_inO.comp source)
  apply (hce.prod hsc).mono 6 <;> intro x
  all_goals
    dsimp only [scale, Function.comp_apply]
    have he := length_undelimit_le x
    have hj := Nat.div_le_self (g x.length) (overhead (undelimit x).length + 1)
    have hl := Nat.div_le_self (g x.length / (overhead (undelimit x).length + 1))
      ((undelimit x).length + 1)
    omega

/-- Choose a binary-polynomial overhead in the envelope length that absorbs the
decoded verifier's cost per round. Each positive divided fuel budget pays for the
affine simulation clock within twice the original budget. -/
public theorem exists_paritySimulationOverhead {bound : ℕ → ℕ} (hb : PolynomiallyBounded bound) :
    ∃ overhead : ℕ → ℕ, ComputableInPolyTime overhead encNat encNat ∧
      ∀ (envelope : List Bool) (budget : ℕ),
        let fuel := budget / (overhead envelope.length + 1)
        0 < fuel →
        (fuel + 1) * bound (descLen (decodeDesc (undelimit envelope))) ≤ 2 * budget := by
  obtain ⟨c, p, hb⟩ := polynomiallyBounded_iff_le.mp hb
  obtain ⟨_, e, _, k, hdecode⟩ := exists_computableInDegree_decodeDesc
  let overhead (n : ℕ) := c * (k * (n + 1) ^ e + 1) ^ p
  refine ⟨overhead, ComputableInPolyTime.binary_mul' (.const c)
    (ComputableInPolyTime.binary_pow' (by polytime) (.const p)), ?_⟩
  intro envelope budget fuel hpos
  have hd : descLen (decodeDesc (undelimit envelope)) ≤ k * (envelope.length + 1) ^ e := by
    refine (hdecode (undelimit envelope)).trans ?_
    exact Nat.mul_le_mul_left k (Nat.pow_le_pow_left
      (Nat.add_le_add_right (length_undelimit_le envelope) 1) e)
  have hc : bound (descLen (decodeDesc (undelimit envelope))) ≤ overhead envelope.length :=
    (hb _).trans (Nat.mul_le_mul_left c (Nat.pow_le_pow_left (Nat.add_le_add_right hd 1) p))
  calc
    (fuel + 1) * bound (descLen (decodeDesc (undelimit envelope)))
        ≤ (2 * fuel) * (overhead envelope.length + 1) :=
      Nat.mul_le_mul (by omega) (hc.trans (Nat.le_succ _))
    _ = 2 * (fuel * (overhead envelope.length + 1)) := Nat.mul_assoc ..
    _ ≤ 2 * budget := Nat.mul_le_mul_left 2 (Nat.div_mul_le_self ..)

/-- A polynomial-time computation on the short description in a diagonal envelope
costs linear time and space in the original input. For an envelope failing the
shortness test, the computation receives the empty description. -/
public theorem computableInO_shortEnvelope {β : Type} {enc : β ↪ List Bool}
    {f : List Bool → β} (hf : ComputableInPolyTime f encBits enc) :
    ComputableInOWithOutput (fun x : List Bool =>
      let envelope := undelimit x
      f (if shortDesc envelope then undelimit envelope else []))
      encBits enc List.length List.length := by
  let code (x : List Bool) :=
    if shortDesc (undelimit x) then undelimit (undelimit x) else []
  have hcut := computableInO_shortDesc.ite ComputableInOWithOutput.undelimit
    (ComputableInOWithOutput.constZero ([] : List Bool))
  have hcode : ComputableInOWithOutput code encBits encBits List.length List.length := by
    refine (hcut.comp ComputableInOWithOutput.undelimit).mono 3 ?_ ?_ <;> intro x
    all_goals
      have hl := length_undelimit_le x
      have he : (encBits (undelimit x)).length ≤ x.length := hl
      split <;> omega
  have small (x : List Bool) : 2 ^ (code x).length ≤ x.length + 1 := by
    unfold code
    split
    · rename_i h
      have hs : 2 ^ (undelimit (undelimit x)).length ≤ (undelimit x).length :=
        of_decide_eq_true h
      exact hs.trans ((length_undelimit_le x).trans (Nat.le_succ _))
    · simp
  obtain ⟨d, e, hf⟩ := hf.exists_degree
  obtain ⟨A, hA⟩ := PolynomiallyBounded.exists_le_mul_two_pow (p := fun n => (n + 1) ^ d)
    (by fun_prop)
  have bound (x : List Bool) : x.length + ((code x).length + 1) ^ d ≤
      (A + 1) * (x.length + 1) := by
    have hh := (hA (code x).length).trans (Nat.mul_le_mul_left A (small x))
    rw [Nat.add_mul, Nat.one_mul]
    omega
  exact (hf.inO.comp hcode).mono (A + 1) bound bound

end Cslib.Complexity.Diagonal
