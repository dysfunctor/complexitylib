/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.PPoly
public import CslibFrontier.Computability.Complexity.Classes.EXP
import CslibFrontier.Computability.Circuit.Boolean.Substitution
import CslibFrontier.Computability.Complexity.Classes.Time.Verifier
import CslibFrontier.Computability.Complexity.Problems.NEXPBoundedAcceptance
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length

/-!
# A uniform circuit exponent for `NE` from `NEXP ⊆ P/poly`

If `NEXP ⊆ P/poly`, one exponent `c₀` bounds the circuit size of every language in
`NE = ⋃ₖ NTIME (2 ^ (k n))`, with a constant depending on the language: the size of the slice at
length `n` is at most `C * (n + 1) ^ c₀`. This is the uniformity step of the easy-witness lemma
[Impagliazzo, Kabanets and Wigderson, 2002][ImpagliazzoKabanetsWigderson2002]: the exponent
comes from a single universal language, not from the language at hand.

The universal language consists of the words `pre ++ w`, where `pre` encodes a machine description
`m`, a unary constant `C` and a unary factor `k`, and `w` is an input. Such a word is in the
language when `⟨m, w, 2 ^ (k |w| + |w| + C)⟩` is an instance of
`Cslib.Complexity.NEXPBoundedAcceptance`, so the language is in `NEXP`. A language
`L ∈ NTIME (2 ^ (k n))` is decided in this sense by one description and one constant, so its slices
are slices of the universal language with the prefix fixed to constants, which costs two gates
(`Cslib.Circuits.Boolean.complexity_slice_le_of_prefix_of_le`).

## Main results

* `Cslib.Complexity.EasyWitness.exists_uniform_size_NE_of_NEXP_subset_PPoly`: the uniform
  exponent for `NE`.

## References

* [R. Impagliazzo, V. Kabanets, A. Wigderson, *In search of an easy witness: exponential time
  vs. probabilistic polynomial time*][ImpagliazzoKabanetsWigderson2002]
-/

open Turing Turing.MultiTapeTM Turing.MultiTapeTM.Universal Cslib.Circuits Cslib.Circuits.Boolean

public section

namespace Cslib.Complexity.EasyWitness

open NEXPBoundedAcceptanceInstance

/-- **Preimages of `NEXPBoundedAcceptance` under polynomial-time maps are in `NEXP`.** The
certificate of `g a ∈ NEXPBoundedAcceptance` is guessed in a framed word of length
`2 * (g a).steps + 1` and checked by `NEXPBoundedAcceptance.verifier`, as in
`NEXPBoundedAcceptance.mem_NE`; the polynomial-time map only changes the exponent. -/
private theorem preimage_mem_NEXP {α : Type} {enc : α ↪ List Bool}
    {g : α → NEXPBoundedAcceptanceInstance}
    (hg : ComputableInPolyTime g enc encNEXPBoundedAcceptanceInstance) :
    g ⁻¹' NEXPBoundedAcceptance ∈ NEXP enc := by
  obtain ⟨cP, dP, hlen⟩ := hg.polyBounded_length.exists_le
  have hcert : ComputableInPolyTime (fun a => 2 * (g a).steps + 1) enc encNat := by
    have := encNEXPBoundedAcceptanceInstance_steps_polyTime hg
    fun_prop
  obtain ⟨dC, _, hcert_deg⟩ := hcert.exists_degree
  have hℓ := ComputableInOWithOutput.comp ComputableInOWithOutput.natToUnary hcert_deg.inO
  have hVp : ComputableInPolyTime
      (fun q : α × List Bool => NEXPBoundedAcceptance.verifier (g q.1, q.2))
      (encProd enc encBits) encBool :=
    NEXPBoundedAcceptance.computableInPolyTime_verifier.comp ((hg.comp (.fst _ _)).prod (.snd _ _))
  obtain ⟨dV, _, hV_deg⟩ := hVp.exists_degree
  have hV := hV_deg.inO
  let k := dC + dV + 1
  let Q : ℕ → ℕ := fun n => n + cP * (n + 1) ^ dP
  have hset : g ⁻¹' NEXPBoundedAcceptance =
      {a | ∃ w : List Bool, w.length = 2 * (g a).steps + 1 ∧
        NEXPBoundedAcceptance.verifier (g a, w) = true} :=
    Set.ext fun a => NEXPBoundedAcceptance.mem_iff_exists_verifier (g a)
  have hNT : g ⁻¹' NEXPBoundedAcceptance ∈ NTIME enc (fun n => 2 ^ (k * Q n)) := by
    rw [hset]
    refine setOf_exists_mem_NTIME (t := fun n => 2 ^ (k * Q n)) hℓ hV (C := 5 + 4 ^ dV)
      fun a w hw => ?_
    have hw' : w.length = 2 * (g a).steps + 1 := hw
    set n := (enc a).length
    have hQn : n ≤ Q n := Nat.le_add_right _ _
    have hQm : (encNEXPBoundedAcceptanceInstance (g a)).length ≤ Q n :=
      (hlen a).trans (Nat.le_add_left _ _)
    have hsteps : (g a).steps < 2 ^ Q n :=
      (NEXPBoundedAcceptance.steps_lt_two_pow_length (g a)).trans_le
        (Nat.pow_le_pow_right (by omega) hQm)
    have hn1 : n < 2 ^ Q n := Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by omega) hQn)
    have hk1 : 2 ^ Q n ≤ 2 ^ (k * Q n) :=
      Nat.pow_le_pow_right (by omega) (by dsimp [k]; nlinarith)
    have hdC : (n + 1) ^ dC ≤ 2 ^ (k * Q n) := by
      calc (n + 1) ^ dC
        _ ≤ (2 ^ Q n) ^ dC := Nat.pow_le_pow_left hn1 dC
        _ = 2 ^ (Q n * dC) := (Nat.pow_mul 2 (Q n) dC).symm
        _ ≤ 2 ^ (k * Q n) := Nat.pow_le_pow_right (by omega) (by dsimp [k]; nlinarith)
    have hpair_le : (encProd enc encBits (a, w)).length + 1 ≤ 4 * 2 ^ Q n := by enc_len [hw']
    have hdV : ((encProd enc encBits (a, w)).length + 1) ^ dV ≤ 4 ^ dV * 2 ^ (k * Q n) := by
      calc ((encProd enc encBits (a, w)).length + 1) ^ dV
        _ ≤ (4 * 2 ^ Q n) ^ dV := Nat.pow_le_pow_left hpair_le dV
        _ = 4 ^ dV * (2 ^ Q n) ^ dV := Nat.mul_pow 4 (2 ^ Q n) dV
        _ = 4 ^ dV * 2 ^ (Q n * dV) := by rw [← Nat.pow_mul]
        _ ≤ 4 ^ dV * 2 ^ (k * Q n) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by dsimp [k]; nlinarith))
    change n + ((n + 1) ^ dC + (2 * (g a).steps + 1)) +
      ((encProd enc encBits (a, w)).length + 1) ^ dV ≤
      (5 + 4 ^ dV) * 2 ^ (k * Q n) + (5 + 4 ^ dV)
    calc n + ((n + 1) ^ dC + (2 * (g a).steps + 1)) +
        ((encProd enc encBits (a, w)).length + 1) ^ dV
      _ ≤ 2 ^ (k * Q n) + (2 ^ (k * Q n) + 2 * 2 ^ (k * Q n)) + 4 ^ dV * 2 ^ (k * Q n) :=
        Nat.add_le_add (by omega) hdV
      _ = (4 + 4 ^ dV) * 2 ^ (k * Q n) := by ring
      _ ≤ (5 + 4 ^ dV) * 2 ^ (k * Q n) := Nat.mul_le_mul_right _ (by omega)
      _ ≤ (5 + 4 ^ dV) * 2 ^ (k * Q n) + (5 + 4 ^ dV) := Nat.le_add_right _ _
  exact NTIME_two_pow_subset_NEXP (h := fun n => k * Q n) (by fun_prop) hNT

/-! ### The universal language -/

/-- The encoding of the parameters and inputs of `univ`: a machine description, a unary constant
`C` and a unary exponent factor `k` (framed), followed by the input bits. The parameters form the
prefix of a word of `univ`. -/
private abbrev encUniv : ((Desc × ℕ) × ℕ) × List Bool ↪ List Bool :=
  encProd (encProd (encProd eDesc encUnary) encUnary) encBits

/-- Total decoder for `encUniv`. -/
private def univDecoder : Decoder encUniv :=
  Decoder.pair (Decoder.pair (Decoder.pair descDecoder .unary) .unary) .bits

/-- The instance of `NEXPBoundedAcceptance` read off a word: the word decodes to a machine
description `m`, a constant `C`, a factor `k` and an input `w`, giving
`⟨m, w, 2 ^ (k |w| + |w| + C)⟩`. -/
private def univInstance (z : List Bool) : NEXPBoundedAcceptanceInstance :=
  match univDecoder.decode z with
  | (((m, C), k), w) => ⟨m, w, 2 ^ (k * w.length + w.length + C)⟩

/-- **The universal language.** A word `pre ++ w`, with `pre` the framed encoding of a machine
description `m`, a unary constant `C` and a unary factor `k`, is in `univ` when the machine `m` has
an accepting certificate on `w` within `2 ^ (k |w| + |w| + C)` steps (`NEXPBoundedAcceptance`).
Words that do not have this form are decoded arbitrarily. -/
private def univ : Set (List Bool) := univInstance ⁻¹' NEXPBoundedAcceptance

/-- The instance read off an encoded triple is the expected one. -/
private theorem univInstance_enc (m : Desc) (C k : ℕ) (w : List Bool) :
    univInstance (encUniv (((m, C), k), w)) = ⟨m, w, 2 ^ (k * w.length + w.length + C)⟩ := by
  simp only [univInstance, univDecoder.decode_enc]

/-- Reading an instance off a word is computable in polynomial time. -/
private theorem computableInPolyTime_univInstance :
    ComputableInPolyTime univInstance encBits encNEXPBoundedAcceptanceInstance := by
  have hq : ComputableInPolyTime univDecoder.decode encBits encUniv :=
    univDecoder.computableInPolyTime
  have hm : ComputableInPolyTime (fun z => (univDecoder.decode z).1.1.1) encBits eDesc := by
    polytime
  have hw : ComputableInPolyTime (fun z => (univDecoder.decode z).2) encBits encBits := by
    polytime
  have hexp : ComputableInPolyTime (fun z => (univDecoder.decode z).1.2 *
      (univDecoder.decode z).2.length + (univDecoder.decode z).2.length +
        (univDecoder.decode z).1.1.2) encBits encUnary := by
    polytime
  exact encNEXPBoundedAcceptanceInstance_mk_polyTime hm hw
    (ComputableInPolyTime.binary_two_pow.comp hexp)

/-- **The universal language is in `NEXP`.** -/
private theorem univ_mem_NEXP : univ ∈ NEXP encBits :=
  preimage_mem_NEXP computableInPolyTime_univInstance

/-- A language in `NTIME (2 ^ (k n))` is the universal language with a fixed prefix: there is a
word `pre` such that `x ∈ L` exactly when `pre ++ x ∈ univ`. -/
private theorem exists_prefix_of_mem_NTIME {L : Set (List Bool)} {k : ℕ}
    (hL : L ∈ NTIME encBits (fun n => 2 ^ (k * n))) :
    ∃ pre : List Bool, ∀ x, x ∈ L ↔ pre ++ x ∈ univ := by
  obtain ⟨m, C, h⟩ :=
    NEXPBoundedAcceptance.exists_instance_of_mem_NTIME (p := fun n => k * n) hL
  refine ⟨encUniv (((m, C), k), []), fun x => ?_⟩
  have hz : encUniv (((m, C), k), []) ++ x = encUniv (((m, C), k), x) := by
    simp [encUniv]
  rw [hz, univ, Set.mem_preimage, univInstance_enc]
  exact h x

/-! ### The uniform exponent -/

/-- **A uniform circuit exponent for `NE`.** If `NEXP ⊆ P/poly`, one exponent `c₀` bounds the
circuit size of every language in `NE = ⋃ₖ NTIME (2 ^ (k n))`, with a constant depending on the
language: hardwire the prefix of the language into the circuits of the universal language. -/
theorem exists_uniform_size_NE_of_NEXP_subset_PPoly
    (hN : ∀ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits → L ∈ PPoly) :
    ∃ c₀ : ℕ, ∀ L : Language Bool, (L : Set (List Bool)) ∈ NE encBits →
      ∃ C : ℕ, ∀ n, complexity interpretation (single (L.slice n)) ≤ C * (n + 1) ^ c₀ := by
  obtain ⟨c, hc⟩ := mem_PPoly_iff_exists_mem_SIZE.mp (hN univ univ_mem_NEXP)
  refine ⟨c, fun L hL => ?_⟩
  obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hL
  obtain ⟨pre, hpre⟩ := exists_prefix_of_mem_NTIME hk
  refine ⟨c * (pre.length + 1) ^ c + 2, fun n => ?_⟩
  have h := complexity_slice_le_of_prefix_of_le (L := L) (M := univ) (n := n)
    (a := pre.length + 1) (K := 1) pre (fun x _ => hpre x) hc (by rw [pow_one]; nlinarith)
  rwa [one_mul] at h

end Cslib.Complexity.EasyWitness
