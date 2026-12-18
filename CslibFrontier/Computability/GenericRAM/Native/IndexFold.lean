/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.GenericRAM.Native.Combinators
public import CslibFrontier.Computability.GenericRAM.Native.ExpTimePolySpace.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import Mathlib.Data.Nat.Size

/-!
# Streaming folds over binary indices

`IndexFold.run` calls a body at indices `0, …, n - 1`, retaining only its binary index and
accumulator. `List.range` occurs only in the correctness specification. The native certificate
uses the existing binary-counted iterator, not a unary clock or a materialized range.

This is an enumeration building block for the local-assignment and measurement loops of
[OpenAI2026ETH], Lemma 3.2 and Proposition 3.4 (pp. 22–26). It does not yet decode indices into
Boolean vectors or mixed-radix tuples. A callback may retain captured inputs in its accumulator;
its certificate must cover the full index/accumulator encoding. Arbitrary callbacks need not
have small outputs: the reachable-prefix size bound is an explicit hypothesis of the resource
bounds below (`computableInO`, `computableInO_snd_indexFold`,
`computableInO_snd_indexFold_polyOverhead`, `certificate_factorTimePolySpace`,
and `certificate_factorTimePolySpace_of_polyBounded`), paired with the workspace predicate
`HasPolySpace` and `exists_cert_of_polySpace` on `NativeCertificate`. No polynomial-time claim is
made for an exponentially long whole loop.
-/

@[expose] public section

namespace Cslib.GenericRAM.IndexFold

open Turing.MultiTapeTM

variable {β α : Type}

/-- Advance the binary index after applying the body to the old index and accumulator. -/
def step (body : ℕ × β → β) (p : ℕ × β) : ℕ × β :=
  (p.1 + 1, body p)

/-- A streaming prefix, including its next index. No list of visited indices is constructed. -/
def run (body : ℕ × β → β) (n : ℕ) (initial : β) : ℕ × β :=
  (step body)^[n] (0, initial)

/-- The empty prefix invokes no callback. -/
@[simp] theorem run_zero (body : ℕ × β → β) (initial : β) :
    run body 0 initial = (0, initial) := rfl

/-- A prefix is extended by exactly one callback at the current index. -/
theorem run_succ (body : ℕ × β → β) (n : ℕ) (initial : β) :
    run body (n + 1) initial = step body (run body n initial) := by
  exact Function.iterate_succ_apply' _ _ _

/-- Every prefix has the expected next index, including the final prefix. -/
@[simp] theorem run_index (body : ℕ × β → β) (n : ℕ) (initial : β) :
    (run body n initial).1 = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [run_succ, step, ih]

/-- The accumulator agrees with the ordered range fold. The list is specification-only. -/
theorem run_accumulator (body : ℕ × β → β) (n : ℕ) (initial : β) :
    (run body n initial).2 =
      (List.range n).foldl (fun acc i => body (i, acc)) initial := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hp : run body n initial =
        (n, (List.range n).foldl (fun acc i => body (i, acc)) initial) :=
      Prod.ext (run_index body n initial) ih
    simp only [run_succ, step, List.range_succ, List.foldl_append, List.foldl_cons,
      List.foldl_nil]
    rw [hp]

/-- The exact ordered state of every prefix. In particular, no index is skipped or repeated. -/
theorem run_eq (body : ℕ × β → β) (n : ℕ) (initial : β) :
    run body n initial =
      (n, (List.range n).foldl (fun acc i => body (i, acc)) initial) := by
  exact Prod.ext (run_index _ _ _) (run_accumulator _ _ _)

variable {encB : β ↪ List Bool}

/-- The binary index adds only its encoded length to the live accumulator. -/
theorem length_run (body : ℕ × β → β) (n : ℕ) (initial : β) :
    (encProd encNat encB (run body n initial)).length =
      2 * (encNat n).length + 1 + (encB (run body n initial).2).length := by
  rw [length_encProd, run_index]

/-- A common prefix accumulator bound gives a common full-state bound, without multiplying
workspace by the number of visited indices. -/
theorem length_run_le (body : ℕ × β → β) {n j B : ℕ} (initial : β)
    (hj : j ≤ n) (hB : (encB (run body j initial).2).length ≤ B) :
    (encProd encNat encB (run body j initial)).length ≤
      2 * (encNat n).length + 1 + B := by
  rw [length_run]
  have : (encNat j).length ≤ (encNat n).length := by
    simpa [Nat.size_eq_bits_len] using Nat.size_le_size hj
  omega

/-- The native round is constructed from the existing binary successor and the actual callback
certificate. Its input contains both the complete binary index and the complete accumulator. -/
def roundCertificate {body : ℕ × β → β}
    (cb : NativeCertificate body (encProd encNat encB) encB) :
    NativeCertificate (step body) (encProd encNat encB) (encProd encNat encB) where
  time p := (encProd encNat encB p).length + ((encNat p.1).length + 1) ^ 2 + cb.time p
  space p := (encProd encNat encB p).length + ((encNat p.1).length + 1) + cb.space p
  computes :=
    (ComputableInOWithOutput.natSucc.comp (ComputableInOWithOutput.fst encNat encB)).prod
    cb.computes

/-- A polynomial callback gives a polynomial round: advancing the binary index costs a polynomial
in its length. -/
theorem roundCertificate_isPolynomial {body : ℕ × β → β}
    (cb : NativeCertificate body (encProd encNat encB) encB) (hcb : cb.IsPolynomial) :
    (roundCertificate cb).IsPolynomial :=
  ⟨by growth_poly, by growth_poly⟩

/-- One fixed native machine streams a runtime binary number of indices. Its bound is the
existing iterator's trajectory-max bound; neither a finite state type nor a machine is selected
separately for each runtime `n`. -/
noncomputable def certificate {encIn : α ↪ List Bool} {count : α → ℕ}
    {initial : α → β} {body : ℕ × β → β}
    (cn : NativeCertificate count encIn encNat)
    (ci : NativeCertificate initial encIn encB)
    (cb : NativeCertificate body (encProd encNat encB) encB) :
    NativeCertificate (fun a => run body (count a) (initial a))
      encIn (encProd encNat encB) :=
  NativeCertificate.iterate cn ((NativeCertificate.const (em := encNat) 0).prod ci)
    (roundCertificate cb)

/-- Independent time/workspace bounds under explicit reachable-prefix callback and accumulator
bounds. The runtime count stays binary. These are charged native `O` bounds, not exact clocks.
`R`, `Q`, and `B` need not be polynomial; a polynomial live-state invariant can be supplied without
asserting that the entire exponentially long computation is polynomial-time. -/
theorem computableInO {encIn : α ↪ List Bool} {count : α → ℕ} {initial : α → β}
    {body : ℕ × β → β} (cn : NativeCertificate count encIn encNat)
    (ci : NativeCertificate initial encIn encB)
    (cb : NativeCertificate body (encProd encNat encB) encB)
    (R Q B : α → ℕ)
    (hR : ∀ a j, j ≤ count a → cb.time (run body j (initial a)) ≤ R a)
    (hQ : ∀ a j, j ≤ count a → cb.space (run body j (initial a)) ≤ Q a)
    (hB : ∀ a j, j ≤ count a → (encB (run body j (initial a)).2).length ≤ B a) :
    ComputableInOWithOutput (fun a => run body (count a) (initial a)) encIn (encProd encNat encB)
      (fun a => cn.time a + ((encIn a).length + ci.time a) +
        (count a + 1) *
          ((2 * (encNat (count a)).length + 1 + B a +
            ((encNat (count a)).length + 1) ^ 2 + R a) +
            (2 * (encNat (count a)).length + 1 + B a) +
            ((encNat (count a)).length + 1) ^ 2))
      (fun a => cn.space a + ((encIn a).length + ci.space a) +
        (2 * (encNat (count a)).length + 1 + B a +
          ((encNat (count a)).length + 1) + Q a) +
        (2 * (encNat (count a)).length + 1 + B a) +
        (encNat (count a)).length) := by
  rcases isEmpty_or_nonempty β with h | ⟨⟨b⟩⟩
  · exact (((NativeCertificate.const (em := encNat) 0).prod ci).computes.mono_le
      (fun _ => by simp only [NativeCertificate.prod_time, NativeCertificate.const_time]; omega)
      (fun _ => by simp only [NativeCertificate.prod_space, NativeCertificate.const_space]; omega)
      ).of_enc_eq fun a => isEmptyElim (initial a)
  let : Inhabited β := ⟨b⟩
  apply ComputableInOWithOutput.iterate cn.computes
    ((NativeCertificate.const (em := encNat) 0).prod ci).computes (roundCertificate cb).computes
  · intro a j hj
    change (encProd encNat encB (run body j (initial a))).length +
      ((encNat (run body j (initial a)).1).length + 1) ^ 2 +
      cb.time (run body j (initial a)) ≤ _
    rw [run_index]
    have hs := length_run_le body (initial a) hj (hB a j hj)
    have hn : (encNat j).length ≤ (encNat (count a)).length := by
      simpa [Nat.size_eq_bits_len] using Nat.size_le_size hj
    have hp := Nat.pow_le_pow_left (by omega :
      (encNat j).length + 1 ≤ (encNat (count a)).length + 1) 2
    have := hR a j hj
    omega
  · intro a j hj
    change (encProd encNat encB (run body j (initial a))).length +
      ((encNat (run body j (initial a)).1).length + 1) +
      cb.space (run body j (initial a)) ≤ _
    rw [run_index]
    have hs := length_run_le body (initial a) hj (hB a j hj)
    have hn : (encNat j).length ≤ (encNat (count a)).length := by
      simpa [Nat.size_eq_bits_len] using Nat.size_le_size hj
    have := hQ a j hj
    omega
  · intro a j hj
    exact length_run_le body (initial a) hj (hB a j hj)

end Cslib.GenericRAM.IndexFold
end

public section

namespace Cslib.GenericRAM.IndexFold

open Turing.MultiTapeTM

variable {α β : Type} {encB : β ↪ List Bool}

private theorem roundCertificate_factorTimePolySpace {body : ℕ × β → β}
    {cb : NativeCertificate body (encProd encNat encB) encB} {Kbody : ℕ × β → ℕ}
    (hcb : cb.FactorTimePolySpace Kbody) :
    (roundCertificate cb).FactorTimePolySpace (fun p => Kbody p + 1) := by
  obtain ⟨T, hT, ht⟩ := hcb.exists_time_polyBounded
  refine .of_polyBounded
    (T := fun p => (encProd encNat encB p).length + ((encNat p.1).length + 1) ^ 2 + T p)
    (by growth_poly) (by growth_poly [hcb.space_polyBounded]) fun p => ?_
  change (encProd encNat encB p).length + ((encNat p.1).length + 1) ^ 2 + cb.time p ≤ _
  have := ht p; nlinarith

/-- **Streaming `IndexFold` in factored time and polynomial space** for an arbitrary binary-computed
round count `count a`, yielding time factor `(count a + 1) * K a`. -/
theorem certificate_factorTimePolySpace {encIn : α ↪ List Bool}
    {count : α → ℕ} {initial : α → β} {body : ℕ × β → β}
    {cn : NativeCertificate count encIn encNat}
    {ci : NativeCertificate initial encIn encB}
    {cb : NativeCertificate body (encProd encNat encB) encB}
    {Kbody : ℕ × β → ℕ} {K B : α → ℕ}
    (hcn : cn.IsPolynomial) (hci : ci.IsPolynomial)
    (hcb : cb.FactorTimePolySpace Kbody)
    (hK : ∀ a, 1 ≤ K a)
    (hB : PolyBounded (fun a => (encIn a).length) B)
    (hKbody : ∀ a j, j ≤ count a → Kbody (run body j (initial a)) ≤ K a)
    (hb : ∀ a j, j ≤ count a → (encB (run body j (initial a)).2).length ≤ B a) :
    (certificate cn ci cb).FactorTimePolySpace (fun a => (count a + 1) * K a) := by
  let Bfull a := 2 * (encNat (count a)).length + 1 + B a
  have hBfull : PolyBounded (fun a => (encIn a).length) Bfull := by growth_poly
  have hci' := NativeCertificate.prod_isPolynomial
    (NativeCertificate.const (em := encNat) 0) ci (NativeCertificate.const_isPolynomial 0) hci
  refine (NativeCertificate.FactorTimePolySpace.iterate cn _ (roundCertificate cb) hcn hci'
    (roundCertificate_factorTimePolySpace hcb) (K := fun a => 2 * K a)
    (fun a => by have := hK a; omega) hBfull
    (fun a j hj => by
      change Kbody (run body j (initial a)) + 1 ≤ 2 * K a
      have := hKbody a j hj; have := hK a; omega)
    (fun a j hj => length_run_le body (initial a) hj (hb a j hj))).mono_const 2 fun a => ?_
  ring_nf; exact le_rfl

/-- **Streaming `IndexFold` with polynomially bounded `count`**: absorbs `count a + 1` into the
polynomial overhead, retaining the per-step factor `K`. -/
theorem certificate_factorTimePolySpace_of_polyBounded {encIn : α ↪ List Bool}
    {count : α → ℕ} {initial : α → β} {body : ℕ × β → β}
    {cn : NativeCertificate count encIn encNat}
    {ci : NativeCertificate initial encIn encB}
    {cb : NativeCertificate body (encProd encNat encB) encB}
    {Kbody : ℕ × β → ℕ} {K B : α → ℕ}
    (hcn : cn.IsPolynomial) (hci : ci.IsPolynomial)
    (hcb : cb.FactorTimePolySpace Kbody)
    (hcount : PolyBounded (fun a => (encIn a).length) count)
    (hK : ∀ a, 1 ≤ K a)
    (hB : PolyBounded (fun a => (encIn a).length) B)
    (hKbody : ∀ a j, j ≤ count a → Kbody (run body j (initial a)) ≤ K a)
    (hb : ∀ a j, j ≤ count a → (encB (run body j (initial a)).2).length ≤ B a) :
    (certificate cn ci cb).FactorTimePolySpace K :=
  (certificate_factorTimePolySpace hcn hci hcb hK hB hKbody hb).absorb_polyBounded
    (hcount.add (.const 1))

end Cslib.GenericRAM.IndexFold

namespace Cslib.GenericRAM

open Turing.MultiTapeTM

/-- A native certificate `c` has polynomially bounded workspace in the encoded input length. -/
@[expose] def HasPolySpace {α β : Type} {ei : α ↪ List Bool} {eo : β ↪ List Bool}
    {f : α → β} (c : NativeCertificate f ei eo) : Prop :=
  PolyBounded (fun a => (ei a).length) c.space

/-- Convert a plain `ComputableInPolySpace` proof into a `NativeCertificate` with `HasPolySpace`. -/
theorem exists_cert_of_polySpace {α β : Type} {ei : α ↪ List Bool} {eo : β ↪ List Bool}
    {f : α → β} (h : ComputableInPolySpace f ei eo) :
    ∃ c : NativeCertificate f ei eo, HasPolySpace c := by
  obtain ⟨t, s, hs, hc, hl⟩ := h
  exact ⟨⟨t, fun a => s (ei a).length, 1,
    hc.mono (fun _ => by omega) (fun _ => by dsimp only; omega),
    fun a => (hl a).trans (by dsimp only; omega)⟩,
    .of_polynomiallyBounded (fun a => (ei a).length) hs⟩

/-- Composing two native certificates with polynomial workspace preserves polynomial workspace. -/
theorem hasPolySpace_comp {α β γ : Type} {ei : α ↪ List Bool} {em : β ↪ List Bool}
    {eo : γ ↪ List Bool} {f : α → β} {g : β → γ} {d : NativeCertificate g em eo}
    {c : NativeCertificate f ei em} (hd : HasPolySpace d) (hc : HasPolySpace c) :
    HasPolySpace (d.comp c) :=
  hc.add (hd.comp (NativeCertificate.polyBounded_length_of_space hc))

/-- Pairing two native certificates with polynomial workspace preserves polynomial workspace. -/
theorem hasPolySpace_prod {α β γ : Type} {ei : α ↪ List Bool} {em : β ↪ List Bool}
    {eo : γ ↪ List Bool} {f : α → β} {g : α → γ} {c : NativeCertificate f ei em}
    {d : NativeCertificate g ei eo} (hc : HasPolySpace c) (hd : HasPolySpace d) :
    HasPolySpace (c.prod d) := hc.add hd

/-- Extract an explicit `ComputableInOWithOutput` time `O((count + 1) * (R + P))` and
polynomial-space `O(P)`
bound for the accumulator component `(IndexFold.run body (count x) (initial x)).2`, given
polynomial `count` and `initial`, a polynomial-space callback `cb`, a polynomial prefix-length
bound `B`, and a per-step time bound `R + P_cb`. -/
theorem computableInO_snd_indexFold {ι β : Type} {encIn : ι ↪ List Bool}
    {encB : β ↪ List Bool} {count : ι → ℕ} {initial : ι → β} {body : ℕ × β → β}
    (cn : NativeCertificate count encIn encNat) (ci : NativeCertificate initial encIn encB)
    (cb : NativeCertificate body (encProd encNat encB) encB)
    (hcn : cn.IsPolynomial) (hci : ci.IsPolynomial) (hcb : HasPolySpace cb)
    {B : ι → ℕ} (hB_pb : PolyBounded (fun x => (encIn x).length) B)
    (hB : ∀ x j, j ≤ count x → (encB (IndexFold.run body j (initial x)).2).length ≤ B x)
    (R P_cb : ι → ℕ) (hP_cb : PolyBounded (fun x => (encIn x).length) P_cb)
    (hR : ∀ x j, j ≤ count x →
      (encProd encNat encB (IndexFold.run body j (initial x))).length ≤
        2 * (encNat (count x)).length + 1 + B x →
      cb.time (IndexFold.run body j (initial x)) ≤ R x + P_cb x) :
    ∃ P : ι → ℕ, PolyBounded (fun x => (encIn x).length) P ∧
      ComputableInOWithOutput (fun x => (IndexFold.run body (count x) (initial x)).2) encIn encB
        (fun x => (count x + 1) * (R x + P x)) P := by
  let S_st : ι → ℕ := fun x => 2 * (encNat (count x)).length + 1 + B x
  obtain ⟨cs, ds, hcs⟩ := hcb.exists_le
  let Q : ι → ℕ := fun x => cs * (S_st x + 1) ^ ds
  have hloop := IndexFold.computableInO cn ci cb (fun x => R x + P_cb x) Q B
    (fun x j hj => hR x j hj (IndexFold.length_run_le body (initial x) hj (hB x j hj)))
    (fun x j hj => (hcs _).trans (Nat.mul_le_mul_left cs (Nat.pow_le_pow_left
      (Nat.add_le_add_right (IndexFold.length_run_le body (initial x) hj (hB x j hj)) 1) ds))) hB
  let cLoop : NativeCertificate (fun x => IndexFold.run body (count x) (initial x))
      encIn (encProd encNat encB) := ⟨_, _, hloop⟩
  let P : ι → ℕ := fun x => cn.time x + cn.space x + (encIn x).length + ci.time x + ci.space x +
    2 * S_st x + 2 * (1 * ((encNat (count x)).length + 1) ^ 2) + P_cb x + Q x +
    2 * (encNat (count x)).length + 1
  refine ⟨P, by growth_poly, cLoop.snd.computes.mono_le (fun x => ?_) (fun x => ?_)⟩
  · refine (Nat.add_le_add (Nat.le_mul_of_pos_left _ (Nat.succ_pos (count x))) le_rfl).trans ?_
    rw [← Nat.mul_add]
    exact Nat.mul_le_mul_left (count x + 1) (by dsimp only [S_st, P]; omega)
  · dsimp only [NativeCertificate.snd_space, cLoop, S_st, P]; omega

/-- Variant of `computableInO_snd_indexFold` when the callback time is bounded by an external
per-step cost `R x` plus a polynomial overhead `c * (|state| + 1) ^ d` in the encoded loop state. -/
theorem computableInO_snd_indexFold_polyOverhead {ι β : Type} {encIn : ι ↪ List Bool}
    {encB : β ↪ List Bool} {count : ι → ℕ} {initial : ι → β} {body : ℕ × β → β}
    (cn : NativeCertificate count encIn encNat) (ci : NativeCertificate initial encIn encB)
    (cb : NativeCertificate body (encProd encNat encB) encB)
    (hcn : cn.IsPolynomial) (hci : ci.IsPolynomial) (hcb : HasPolySpace cb)
    {B : ι → ℕ} (hB_pb : PolyBounded (fun x => (encIn x).length) B)
    (hB : ∀ x j, j ≤ count x → (encB (IndexFold.run body j (initial x)).2).length ≤ B x)
    (R : ι → ℕ) (c d : ℕ)
    (hR : ∀ x j, j ≤ count x →
      cb.time (IndexFold.run body j (initial x)) ≤
        R x + c * ((encProd encNat encB (IndexFold.run body j (initial x))).length + 1) ^ d) :
    ∃ P : ι → ℕ, PolyBounded (fun x => (encIn x).length) P ∧
      ComputableInOWithOutput (fun x => (IndexFold.run body (count x) (initial x)).2) encIn encB
        (fun x => (count x + 1) * (R x + P x)) P := by
  let S_st : ι → ℕ := fun x => 2 * (encNat (count x)).length + 1 + B x
  exact computableInO_snd_indexFold cn ci cb hcn hci hcb hB_pb hB R
    (fun x => c * (S_st x + 1) ^ d) (by growth_poly) fun x j hj hst_len =>
      (hR x j hj).trans (Nat.add_le_add_left
        (Nat.mul_le_mul_left c (Nat.pow_le_pow_left (Nat.add_le_add_right hst_len 1) d)) _)

end Cslib.GenericRAM
end
