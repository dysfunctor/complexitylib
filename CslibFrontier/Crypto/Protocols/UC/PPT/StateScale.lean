/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.PPT.CounterCodec
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Search
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Tactic.PolyTime

/-!
# Amortized encoding of a pair of machine states

Let the first word have length `a` and the second length `b`. Use a scale at least
`a` and large enough to represent `b` in a fixed number of digits. Increasing `b`
by a degree-`d` polynomial in the scale costs only an additive increase of the scale
when we use `d + 1` digits. Padding makes the length bound independent of digit values.

## Main definitions

* `scale` accounts for the caller's full state and a root of the callee's state length.
* `Packing.Valid` states the length bound and left inverse for one callee word.
* `Packing.pack` and `Packing.unpack` act on the pair encoding in `WordCodec.prod`.

## Main results

* `scale_le` bounds the change in scale after one activation.
* `Packing.of_fits` gives a uniform packing for the finite family of corruption sets.
* `Packing.unpack_pack` and `Packing.length_pack` give the round trip and exact length.
-/

public noncomputable section
namespace Cslib.Crypto.Protocols.UC.CounterCodec
open Turing.MultiTapeTM

/-- The caller's state is stored literally. The callee's counter words use radix
one greater than this scale. -/
@[expose] def scale (d a b : ℕ) := max a (Nat.findGreatest (fun r => r ^ (d + 1) ≤ b) b)

/-- A scale reserves room for the uncompressed caller state. -/
theorem left_le_scale (d a b : ℕ) : a ≤ scale d a b := le_max_left ..

/-- At this scale the callee state meets the strict length threshold in `Fits`. -/
theorem right_lt_pow (d a b : ℕ) : b < (scale d a b + 1) ^ (d + 1) := by
  by_contra! h
  have ht := Nat.le_findGreatest (P := fun r => r ^ (d + 1) ≤ b)
    ((Nat.le_self_pow (Nat.succ_ne_zero d) _).trans h) h
  exact (Nat.not_succ_le_self _) (ht.trans (le_max_right ..))

/-- Per-activation growth of the scale. -/
theorem scale_le {d a b a' b' g h : ℕ} (ha : a' ≤ a + g)
    (hb : b' ≤ b + (scale d a b + 1) ^ d * h) :
    scale d a' b' ≤ scale d a b + (1 + g + h) := by
  let t := scale d a b + 1
  have ha0 := left_le_scale d a b
  apply max_le
  · omega
  have hr : (Nat.findGreatest (fun r => r ^ (d + 1) ≤ b') b') ^ (d + 1) ≤ b' :=
    Nat.findGreatest_spec (P := fun r => r ^ (d + 1) ≤ b') (Nat.zero_le b')
      (by simp)
  apply (Nat.pow_le_pow_iff_left (Nat.succ_ne_zero d)).mp
  refine hr.trans (hb.trans ?_)
  calc
    b + t ^ d * h ≤ t ^ (d + 1) + t ^ d * h :=
      Nat.add_le_add_right (right_lt_pow d a b).le _
    _ = t ^ d * (t + h) := by rw [pow_succ, ← Nat.mul_add]
    _ ≤ _ := by
      rw [pow_succ]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (by omega)

/-- For fixed degree, bounded search computes the scale on unary inputs. -/
theorem scale_ppt (d : ℕ) : ComputableInPolyTime (fun x : ℕ × ℕ => scale d x.1 x.2)
    (encProd encUnary encUnary) encUnary := by
  polytime [scale]

variable {n : ℕ}

/-- A reversible word transformation with a uniform polynomial-time implementation.
Only the left inverse on valid state words is needed. -/
structure Packing (n d : ℕ) where
  /-- Polynomial factor in the packed length bound. -/
  width : Polynomial ℕ
  /-- Encode the callee state at a given scale and corruption set. -/
  put : Finset (Fin n) → ℕ × List Bool → List Bool
  /-- Recover the callee state at the same scale and corruption set. -/
  get : Finset (Fin n) → ℕ × List Bool → List Bool
  /-- Encoding takes polynomial time for each corruption set. -/
  put_ppt : ∀ C, ComputableInPolyTime (put C) (encProd encUnary encBits) encBits
  /-- Decoding also runs in polynomial time on malformed inputs. -/
  get_ppt : ∀ C, ComputableInPolyTime (get C) (encProd encUnary encBits) encBits

variable {d : ℕ}

namespace Packing

variable (p : Packing n d)

/-- The callee word round trips and its packed length grows linearly in the scale. -/
@[expose] def Valid (k : ℕ) (C : Finset (Fin n)) (b : List Bool) : Prop :=
  ∀ t, b.length < (t + 1) ^ (d + 1) →
    p.get C (t, p.put C (t, b)) = b ∧
    (p.put C (t, b)).length ≤ p.width.eval k * (t + 1)

/-- Choose one polynomial width for the finitely many corruption branches. -/
theorem of_fits {S : ℕ → Finset (Fin n) → Type} {c : ∀ k C, WordCodec (S k C)}
    (h : ∀ C, Fits (fun k => c k C)) (d : ℕ) :
    ∃ p : Packing n d, ∀ k C s, p.Valid k C ((c k C).enc s) := by
  choose r put get hp hg hr using fun C => h C (d + 1)
  refine ⟨⟨∑ C, r C, put, get, hp, hg⟩, fun k C s t ht => ?_⟩
  obtain ⟨ha, hb⟩ := hr C k s t ht
  refine ⟨ha, hb.trans (Nat.mul_le_mul_right _ ?_)⟩
  rw [Polynomial.eval_finsetSum]
  exact Finset.single_le_sum (f := fun C => (r C).eval k) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ C)

/-- Store the scale, caller word and packed callee word, padding to the target length. -/
@[expose] def pack (k : ℕ) (C : Finset (Fin n)) (w : List Bool) : List Bool :=
  let a := undelimit w
  let b := dropDelimited w
  let t := scale d a.length b.length
  let data := encProd encBits encBits (a, p.put C (t, b))
  encProd encBits encBits (encUnary t, encProd encBits encBits (data, List.replicate
    (2 * ((3 + p.width.eval k) * (t + 1) - data.length)) false))

/-- Read the stored scale and recover the pair of state words. -/
@[expose] def unpack (C : Finset (Fin n)) (w : List Bool) : List Bool :=
  let t := (undelimit w).length
  let data := undelimit (dropDelimited w)
  encProd encBits encBits (undelimit data, p.get C (t, dropDelimited data))

/-- Recover both words from a valid packed state. -/
theorem unpack_pack {k : ℕ} {C : Finset (Fin n)} (a b : List Bool) (hb : p.Valid k C b) :
    p.unpack C (p.pack k C (encProd encBits encBits (a, b))) = encProd encBits encBits (a, b) := by
  simp only [unpack, pack, undelimit_encProd_encBits, dropDelimited_encProd_encBits,
    encUnary_apply, List.length_replicate,
    (hb _ (right_lt_pow d a.length b.length)).1]

/-- Padding makes the final length depend only on the scale and security parameter. -/
theorem length_pack {k : ℕ} {C : Finset (Fin n)} (a b : List Bool) (hb : p.Valid k C b) :
    (p.pack k C (encProd encBits encBits (a, b))).length =
      (8 + 2 * p.width.eval k) * (scale d a.length b.length + 1) := by
  have ha := left_le_scale d a.length b.length
  have h := (hb _ (right_lt_pow d a.length b.length)).2
  simp only [pack, undelimit_encProd_encBits, dropDelimited_encProd_encBits,
    length_encProd, encBits_apply, encUnary_apply, List.length_replicate]
  rw [Nat.add_mul 3, Nat.add_mul 8, Nat.mul_assoc]
  omega

open ComputableInPolyTime in
/-- Compute the packed state uniformly over the security parameter and corrupted set. -/
theorem pack_ppt :
    ComputableInPolyTime (fun x : PPTParam n × List Bool =>
      p.pack x.1.secParam x.1.corrupted x.2) (encProd (encPPTParam n) encBits) encBits := by
  have hc : ComputableInPolyTime (fun x : PPTParam n × List Bool => x.1.corrupted)
      (encProd (encPPTParam n) encBits) (encFinite _) := by polytime
  refine finite_cases (branch := fun C x => p.pack x.1.secParam C x.2) hc (fun C => ?_)
  have hs := scale_ppt d
  polytime [pack]

open ComputableInPolyTime in
/-- Read the scale from the input word and decode the two state components. -/
theorem unpack_ppt :
    ComputableInPolyTime (fun x : PPTParam n × List Bool =>
      p.unpack x.1.corrupted x.2) (encProd (encPPTParam n) encBits) encBits := by
  have hc : ComputableInPolyTime (fun x : PPTParam n × List Bool => x.1.corrupted)
      (encProd (encPPTParam n) encBits) (encFinite _) := by polytime
  refine finite_cases (branch := fun C x => p.unpack C x.2) hc (fun C => ?_)
  polytime [unpack]

end Packing
end Cslib.Crypto.Protocols.UC.CounterCodec
