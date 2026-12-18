/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Streaming
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Bounds
import CslibFrontier.Tactic.EncLen

/-!
# Streaming bit folds with polynomial-time transitions

A uniform bound on the encoded state at every prefix gives a multi-tape running time linear
in the stream length times a fixed polynomial in the state bound.
-/

public section

namespace Turing.MultiTapeTM

/-- **Streaming with a polynomial-time step.** If a step on a state and one bit is polynomial-time,
and `D p` bounds every state reached while streaming `p.2` from `p.1`, the stream runs within time
`(|p.2| + 1) (D p + 1)^d` for a fixed `d`: the input is never copied, so a round costs a power of
the state only. -/
theorem ComputableInOWithOutput.foldl_bits_pair_of_polyTime {σ : Type} {enc : σ ↪ List Bool}
    {step : σ → Bool → σ}
    (hstep : ComputableInPolyTime (fun p : σ × Bool => step p.1 p.2) (encProd enc encBool) enc)
    (D : σ × List Bool → ℕ)
    (hD : ∀ p : σ × List Bool, ∀ i ≤ p.2.length,
      (enc ((p.2.take i).foldl step p.1)).length ≤ D p) :
    ∃ d,
      ComputableInOWithOutput (fun p : σ × List Bool => p.2.foldl step p.1)
      (encProd enc encBits) enc
      (fun p => (p.2.length + 1) * (D p + 1) ^ d) (fun p => (D p + 1) ^ d) := by
  obtain ⟨d, e, ⟨⟨t, s, ⟨ct, ht⟩, ⟨cs, hs⟩, hf⟩, -⟩⟩ := hstep.exists_degree
  have hin (p : σ × List Bool) (i : ℕ) (hi : i < p.2.length) :
      (encProd enc encBool ((p.2.take i).foldl step p.1, p.2[i])).length + 1 ≤ 3 * (D p + 1) := by
    have := hD p i hi.le
    enc_len
  obtain ⟨c, hc⟩ := hf.foldl_bits_pair_stream_sum
    (R := fun p _ => ct * (3 * (D p + 1)) ^ d + 2 * D p + 1)
    (Q := fun p => cs * (3 * (D p + 1)) ^ d) (B := D)
    (fun p i hi => by
      have h1 : t ((p.2.take i).foldl step p.1, p.2[i]) ≤
          ct * ((encProd enc encBool ((p.2.take i).foldl step p.1, p.2[i])).length + 1) ^ d :=
        ht _
      have h2 : ct * ((encProd enc encBool ((p.2.take i).foldl step p.1, p.2[i])).length + 1) ^ d
          ≤ ct * (3 * (D p + 1)) ^ d :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hin p i hi) d)
      have h3 := hD p i hi.le
      have h4 := hD p (i + 1) hi
      omega)
    (fun p i hi => (hs _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hin p i hi) d)))
    (fun p i hi => hD p i hi)
  set k := c * ((ct + cs + 2) * 3 ^ (d + 1)) + 1 with hk
  have hbig : ∀ p : σ × List Bool, 3 * (D p + 1) ≤ (3 * (D p + 1)) ^ (d + 1) ∧
      (3 * (D p + 1)) ^ d ≤ (3 * (D p + 1)) ^ (d + 1) ∧
      (3 * (D p + 1)) ^ (d + 1) = 3 ^ (d + 1) * (D p + 1) ^ (d + 1) := fun p =>
    ⟨Nat.le_self_pow (by omega) _, Nat.pow_le_pow_right (by omega) (by omega), mul_pow _ _ _⟩
  refine ⟨d + 1, ComputableInOWithOutput.of_bounds hc k (fun p => ?_) (fun p => ?_) (fun p => ?_)⟩
  · simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
    obtain ⟨hZ, hZ', hZe⟩ := hbig p
    set Z := (3 * (D p + 1)) ^ (d + 1)
    set L := p.2.length
    have hW : (ct + cs + 2) * Z = ct * Z + cs * Z + 2 * Z := by ring
    have h1 := Nat.mul_le_mul_left ct hZ'
    have hR : ct * (3 * (D p + 1)) ^ d + 2 * D p + 1 ≤ (ct + cs + 2) * Z := by omega
    have hL := Nat.mul_le_mul_left L hR
    calc c * (L * (ct * (3 * (D p + 1)) ^ d + 2 * D p + 1) + D p + 1)
        ≤ c * (L * ((ct + cs + 2) * Z) + (ct + cs + 2) * Z) := by
          apply Nat.mul_le_mul_left
          omega
      _ = c * ((ct + cs + 2) * 3 ^ (d + 1)) * ((L + 1) * (D p + 1) ^ (d + 1)) := by
          rw [hZe]; ring
      _ ≤ k * ((L + 1) * (D p + 1) ^ (d + 1) + 1) :=
          Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _)
  · obtain ⟨hZ, hZ', hZe⟩ := hbig p
    set Z := (3 * (D p + 1)) ^ (d + 1)
    have hW : (ct + cs + 2) * Z = ct * Z + cs * Z + 2 * Z := by ring
    have h1 := Nat.mul_le_mul_left cs hZ'
    calc c * (cs * (3 * (D p + 1)) ^ d + D p + 1)
        ≤ c * ((ct + cs + 2) * Z) := by
          apply Nat.mul_le_mul_left
          omega
      _ = c * ((ct + cs + 2) * 3 ^ (d + 1)) * (D p + 1) ^ (d + 1) := by rw [hZe]; ring
      _ ≤ k * ((D p + 1) ^ (d + 1) + 1) := Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _)
  · have h := hD p p.2.length le_rfl
    rw [List.take_length] at h
    have hX : D p + 1 ≤ (D p + 1) ^ (d + 1) := Nat.le_self_pow (by omega) _
    have h1 : 1 ≤ k := by omega
    calc (enc (p.2.foldl step p.1)).length ≤ 1 * ((D p + 1) ^ (d + 1) + 1) := by omega
      _ ≤ k * ((D p + 1) ^ (d + 1) + 1) := Nat.mul_le_mul_right _ h1

end Turing.MultiTapeTM
