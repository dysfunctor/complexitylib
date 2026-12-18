/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.PPT.WordCodec
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections

/-!
# Encoding a bounded number of unary counters

For a scale `t`, a counter below `(t + 1) ^ d` fits in `d` unary digits of radix
`t + 1`. The degree is fixed by the caller's clock. Decoding an arbitrary word
still costs polynomial time because the radix is supplied in unary.

## Main definitions

* `CounterCodec.Fits` requires a polynomial-time change of representation for every fixed
  degree. Only valid state encodings below the corresponding length threshold must round trip.

## Main results

* `CounterCodec.Fits.bounded` and `CounterCodec.Fits.counter` cover polynomial-width payloads
  and individual unary counters.
* `CounterCodec.Fits.prod` combines two such encodings.
-/

public noncomputable section
namespace Cslib.Crypto.Protocols.UC

open Turing.MultiTapeTM

namespace CounterCodec

private def digits (t : ℕ) : ℕ → ℕ → List Bool
  | 0, _ => []
  | d + 1, x => encProd encBits encBits (encUnary (x % (t + 1)), digits t d (x / (t + 1)))

private def number (t : ℕ) : ℕ → List Bool → ℕ
  | 0, _ => 0
  | d + 1, w => (undelimit w).length + (t + 1) * number t d (dropDelimited w)

private theorem number_digits (t d x : ℕ) (h : x < (t + 1) ^ d) :
    number t d (digits t d x) = x := by
  induction d generalizing x with
  | zero => simp at h; simp [number, h]
  | succ d ih =>
    rw [pow_succ] at h
    simp only [number, digits, undelimit_encProd_encBits, encUnary_apply, List.length_replicate,
      dropDelimited_encProd_encBits,
      ih _ ((Nat.div_lt_iff_lt_mul (Nat.succ_pos t)).mpr h), Nat.mod_add_div]

private theorem digits_len (t d x : ℕ) : (digits t d x).length ≤ (3 * d) * (t + 1) := by
  induction d generalizing x with
  | zero => simp [digits]
  | succ d ih =>
    simp only [digits, length_encProd, encBits_apply, encUnary_apply, List.length_replicate,
      Nat.mul_add 3 d, Nat.add_mul]
    have := ih (x / (t + 1))
    have hm : x % (t + 1) < t + 1 := Nat.mod_lt x (Nat.succ_pos t)
    omega

open ComputableInPolyTime in
private theorem digits_ppt (d : ℕ) :
    ComputableInPolyTime (fun x : ℕ × ℕ => digits x.1 d x.2)
      (encProd encUnary encUnary) encBits := by
  induction d with
  | zero => exact const []
  | succ d ih =>
    simp only [digits]
    polytime

open ComputableInPolyTime in
private theorem number_ppt (d : ℕ) :
    ComputableInPolyTime (fun x : ℕ × List Bool => number x.1 d x.2)
      (encProd encUnary encBits) encUnary := by
  induction d with
  | zero => exact const 0
  | succ d ih =>
    simp only [number]
    polytime

/-- For every fixed degree `d`, a state word shorter than `(t + 1) ^ d` admits a
polynomial-time encoding of length at most `p(k) * (t + 1)`. The scale `t` is given
in unary. The inverse is required only on encodings of valid states. The polynomial
and both algorithms may depend on `d`. -/
@[expose] def Fits {S : ℕ → Type} (c : ∀ k, WordCodec (S k)) : Prop :=
  ∀ d : ℕ, ∃ (p : Polynomial ℕ) (put get : ℕ × List Bool → List Bool),
    ComputableInPolyTime put (encProd encUnary encBits) encBits ∧
    ComputableInPolyTime get (encProd encUnary encBits) encBits ∧
    ∀ k s t, ((c k).enc s).length < (t + 1) ^ d →
      get (t, put (t, (c k).enc s)) = (c k).enc s ∧
      (put (t, (c k).enc s)).length ≤ p.eval k * (t + 1)

variable {S T : ℕ → Type} {c : ∀ k, WordCodec (S k)} {e : ∀ k, WordCodec (T k)}

/-- Any polynomial-width state may be stored verbatim. -/
theorem Fits.bounded (p : Polynomial ℕ) (h : ∀ k s, ((c k).enc s).length ≤ p.eval k) :
    Fits c := by
  intro d
  refine ⟨p, Prod.snd, Prod.snd, ComputableInPolyTime.snd _ _, ComputableInPolyTime.snd _ _,
    fun k s t _ => ⟨rfl, (h k s).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos t))⟩⟩

/-- A unary counter, with no a priori bound on its value. -/
theorem Fits.counter (h : ∀ k s, ∃ i, (c k).enc s = encUnary i) :
    Fits c := by
  intro d
  refine ⟨Polynomial.C (3 * d), fun x => digits x.1 d x.2.length,
    fun x => encUnary (number x.1 d x.2), ?_, (number_ppt d).encoding_comp, ?_⟩
  · have hd := digits_ppt d
    polytime
  · intro k s t hi
    obtain ⟨i, h⟩ := h k s
    rw [h, encUnary_apply, List.length_replicate] at hi
    simp only [h, encUnary_apply, List.length_replicate, number_digits t d i hi, Polynomial.eval_C]
    exact ⟨trivial, digits_len t d i⟩

/-- Products use the same scale on both components. -/
theorem Fits.prod (hc : Fits c) (he : Fits e) :
    Fits (fun k => (c k).prod (e k)) := by
  intro d
  obtain ⟨p, u, v, hu, hv, hx⟩ := hc d
  obtain ⟨q, w, y, hw, hy, hz⟩ := he d
  let combine (a b : ℕ × List Bool → List Bool) (x : ℕ × List Bool) :=
    encProd encBits encBits (a (x.1, undelimit x.2), b (x.1, dropDelimited x.2))
  have hp (a b : ℕ × List Bool → List Bool)
      (ha : ComputableInPolyTime a (encProd encUnary encBits) encBits)
      (hb : ComputableInPolyTime b (encProd encUnary encBits) encBits) :
      ComputableInPolyTime (combine a b) (encProd encUnary encBits) encBits := by
    unfold combine
    polytime
  refine ⟨Polynomial.C 2 * p + 1 + q, combine u w, combine v y,
    hp _ _ hu hw, hp _ _ hv hy, ?_⟩
  rintro k ⟨a, b⟩ t
  change (encProd encBits encBits ((c k).enc a, (e k).enc b)).length < _ →
    combine v y (t, combine u w (t, encProd encBits encBits ((c k).enc a, (e k).enc b))) = _ ∧
    (combine u w (t, encProd encBits encBits ((c k).enc a, (e k).enc b))).length ≤ _
  simp only [length_encProd, encBits_apply]
  intro h
  obtain ⟨h1, h2⟩ := hx k a t (by omega)
  obtain ⟨h3, h4⟩ := hz k b t (by omega)
  simp only [combine, undelimit_encProd_encBits, dropDelimited_encProd_encBits,
    h1, h3, length_encProd, encBits_apply, Polynomial.eval_add,
    Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C]
  refine ⟨rfl, ?_⟩
  rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc]
  omega

end CounterCodec
end Cslib.Crypto.Protocols.UC
