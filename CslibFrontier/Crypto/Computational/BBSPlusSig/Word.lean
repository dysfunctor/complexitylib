/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.DiffieHellman
public import CslibFrontier.Crypto.Computational.DiffieHellman.SampleNonzeroExp
public import CslibFrontier.Crypto.Computational.MsgVector
public import CslibFrontier.Crypto.Computational.Pairing.Decodable
public import CslibFrontier.Crypto.Computational.BBSPlusSig
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Partial
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Gcd
import CslibFrontier.Computability.Probabilistic.Vector
import CslibFrontier.Crypto.Computational.DiscreteLog.WordArithmetic
import CslibFrontier.Crypto.Game.CloseTo.UniformNat
import CslibFrontier.Languages.Probabilistic.UniformNat.Support
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.RealizePPT

/-!
# Word-Level BBS+ Vector Signatures and Strict PPT Certificates

This module wraps the algebraic BBS+ signature scheme in
`CslibFrontier.Crypto.Computational.BBSPlusSig` at the bit-string word level over pairing group
families (`DecodablePairingGroupFamily` for key generation and signing, and
`BiDecodablePairingGroupFamily` for verification):

* Group elements in `P.G₀.Carrier d` carry canonical bit-string encodings `P.decode₀` and
  polynomial-time membership tests `P.isElem₀`, while public keys include non-identity `G₀`
  bases `(g₀, h₀, h₁, ..., h_r)` validated via `P.isElem₀` and `!= P.G₀.encode d 0` together with
  a non-identity element `x • g₁` in `P.G₁.Carrier d` validated via `P.isElem₁ (d, xWord)` and
  `xWord != P.G₁.encode d 0`.
* `bbsVectorKeyGen`, `bbsVectorSign`, and `bbsVectorVerify` operate on canonical `encList encNat`
  message vectors encoding `Fin r → ZMod q`. Key generation draws all `r + 3` exponents
  `(g₀, h₀, x, h₁, ..., h_r)` from `{1, ..., q - 1}` via `P.G₀.sampleNonzeroExp`. Signing rejects
  zero or out-of-range secret keys and identity or non-subgroup bases, draws nonzero blinding
  `s ∈ {1, ..., q - 1}` via `P.G₀.sampleNonzeroExp`, and draws the denominator `t = x + e` via
  `bbsSampleSignDenom` (`t ∈ {2, ..., q - 1}` for every odd prime `q > 2`, avoiding both `e = -x`
  and the passive key-leaking exponent `e = 1 - x` without clamping collisions).
* Strict-PPT and plain polynomial-time certificates (`isPPTOn_bbsSampleSignDenom`,
  `isPPTOn_bbsVectorKeyGen`, `isPPTOn_bbsVectorSign`, `computableInPolyTime_bbsVectorVerify`) are
  proved alongside verification characterization (`bbsVectorVerify_encode_iff`) and completeness
  (`bbsVectorVerify_sign`).

## Scope

* `bbsVectorVerify` enforces non-identity on all public-key generator bases `(g₀, h₀, h)` and the
  issuer key `pk`, while accepting any canonical `aWord` (`P.isElem₀ (d, aWord)`) satisfying the
  pairing equation. Under non-identity bases `h₀ ≠ 0`, `msgCommit params s m = 0` still occurs on
  the unique scalar `s = -dlog_{h₀}(g₀ + ∑ i, m i • h i)`, so allowing `A = 0` when
  `msgCommit = 0` preserves unconditional completeness (`bbsVectorVerify_sign`) across all
  `(m, s)` and preserves special-soundness extraction (`bbsCredTwoTranscriptUnforgeFixed_mass_le`)
  under additive credential blinding `blindedA = A + r₂ • h₀`.

## Main definitions

* `Cslib.Crypto.BBSPlusSig.toBBSParams`: pairing adapter to `Params`.
* `Cslib.Crypto.BBSPlusSig.bbsSampleSignDenom`: collision-free signing denominator sampler
  drawing from `{2, ..., q - 1}` for every odd prime `q > 2` (and `1` for `q = 2`).
* `Cslib.Crypto.BBSPlusSig.GroupTripleWord`, `Cslib.Crypto.BBSPlusSig.PKPayloadWord`,
  `Cslib.Crypto.BBSPlusSig.SKPayloadWord`, `Cslib.Crypto.BBSPlusSig.SigPayloadWord`: word-level
  parameter-triple, key, and signature records with framing encodings (`encGroupTripleWord`,
  `encPKPayloadWord`, `encSKPayloadWord`, `encSigPayloadWord`).
* `Cslib.Crypto.BBSPlusSig.bbsVectorKeyGen`, `Cslib.Crypto.BBSPlusSig.bbsVectorSign`,
  `Cslib.Crypto.BBSPlusSig.bbsVectorVerify`: word-level BBS+ algorithms.

## Main results

* `Cslib.Crypto.BBSPlusSig.isPPTOn_bbsSampleSignDenom`,
  `Cslib.Crypto.BBSPlusSig.isPPTOn_bbsVectorKeyGen`,
  `Cslib.Crypto.BBSPlusSig.isPPTOn_bbsVectorSign`,
  `Cslib.Crypto.BBSPlusSig.computableInPolyTime_bbsVectorVerify`: efficiency certificates.
* `Cslib.Crypto.BBSPlusSig.bbsSampleSignDenom_mem_support`,
  `Cslib.Crypto.BBSPlusSig.closeTo_uniform_bbsSampleSignDenom`,
  `Cslib.Crypto.BBSPlusSig.bbsVectorKeyGen_eval_eq`,
  `Cslib.Crypto.BBSPlusSig.bbsVectorKeyGen_mem_support`,
  `Cslib.Crypto.BBSPlusSig.bbsVectorSign_eval_eq`,
  `Cslib.Crypto.BBSPlusSig.bbsVectorSign_eq_pure_nil_of_invalid`,
  `Cslib.Crypto.BBSPlusSig.bbsVectorSign_mem_support`: probabilistic law and support
  characterizations.
* `Cslib.Crypto.BBSPlusSig.bbsVectorVerify_encode_iff`,
  `Cslib.Crypto.BBSPlusSig.bbsVectorVerify_xWord_valid`,
  `Cslib.Crypto.BBSPlusSig.bbsVectorVerify_bases_valid`,
  `Cslib.Crypto.BBSPlusSig.bbsVectorVerify_unpack`,
  `Cslib.Crypto.BBSPlusSig.bbsVectorVerify_sign`: verification equivalence, public-key validation,
  and completeness.
-/

public section

namespace Cslib.Crypto.BBSPlusSig

open Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal Cslib.Probability.PMF

/-! ### Pairing adapter and signing denominator sampler -/

/-- View a `PairingGroupFamily` at parameters `d` with `G₀` generators `(g₀, h₀, h)` as
`BBSPlusSig.Params`. -/
@[expose] def toBBSParams (P : PairingGroupFamily) (d : P.G₀.Desc) (r : ℕ)
    (g₀ h₀ : P.G₀.Carrier d) (h : Fin r → P.G₀.Carrier d) :
    Params (P.G₀.Carrier d) (P.G₁.Carrier d) (P.GT.Carrier d) (P.G₀.order d) r where
  g₀ := g₀
  h₀ := h₀
  h := h
  g₂ := P.G₁.generator d
  pair := P.pair d

/-- Sample a nonzero denominator `t` for BBS+ signing `(x + e) ≡ t (mod q)`:
for every odd prime `q > 2`, draws `t ∈ {2, ..., q - 1}` via `ProbComp.sampleModNat` modulo
`q - 2` so both `x + e ≡ 0 (mod q)` (`e = -x`) and `x + e ≡ 1 (mod q)` (`e = 1 - x`, where
`A = msgCommit`) are excluded without clamping collisions; for `q = 2`, returns `1`. -/
@[expose] noncomputable def bbsSampleSignDenom (P : PairingGroupFamily) (n : ℕ) (d : P.G₀.Desc) :
    ProbComp ℕ :=
  let q := P.G₀.order d
  (fun r => if q == 2 then 1 else r + 2) <$>
    ProbComp.sampleModNat (n + (encNat q).length) (if q == 2 then 1 else q - 2)

/-- Uniform strict-PPT certificate for `bbsSampleSignDenom` whenever `n` and `d` are computable
in polynomial time. -/
@[program_certificate]
theorem isPPTOn_bbsSampleSignDenom (P : PairingGroupFamily) {γ : Type} {encIn : γ ↪ List Bool}
    {n : γ → ℕ} {d : γ → P.G₀.Desc}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hd : ComputableInPolyTime d encIn P.G₀.encDesc) :
    IsPPTOn encIn encNat (fun a => bbsSampleSignDenom P (n a) (d a)) := by
  have hord := P.G₀.computableInPolyTime_order.comp hd
  have hwidth := hn.unary_add' ((ComputableInPolyTime.encoding_length encNat).comp hord)
  have hq2 := hord.beq (ComputableInPolyTime.const 2)
  have hmod := ComputableInPolyTime.ite_decide hq2 (ComputableInPolyTime.const 1)
    (ComputableInPolyTime.binary_sub' hord (ComputableInPolyTime.const 2))
  have hpost : ComputableInPolyTime
      (fun p : γ × ℕ => if P.G₀.order (d p.1) == 2 then 1 else p.2 + 2)
      (encProd encIn encNat) encNat :=
    ComputableInPolyTime.ite_decide (hq2.comp (ComputableInPolyTime.fst encIn encNat))
      (ComputableInPolyTime.const 1)
      (ComputableInPolyTime.binary_add' (ComputableInPolyTime.snd encIn encNat)
        (ComputableInPolyTime.const 2))
  exact ((isPPTOn_sampleModNat hwidth hmod).bind_with
    (second := fun a r => pure (if (P.G₀.order (d a) == 2) = true then 1 else r + 2))
    hpost.isPPTOn).congr fun a => by
      simp [bbsSampleSignDenom]

/-- Every output `t` of `bbsSampleSignDenom P n d` satisfies `1 ≤ t < P.G₀.order d`, and
`2 ≤ t` whenever `2 < P.G₀.order d`. -/
theorem bbsSampleSignDenom_mem_support (P : PairingGroupFamily) (n : ℕ) (d : P.G₀.Desc)
    {t : ℕ} (ht : t ∈ (ProbComp.eval (bbsSampleSignDenom P n d)).support) :
    1 ≤ t ∧ t < P.G₀.order d ∧ (2 < P.G₀.order d → 2 ≤ t) := by
  have hq2 : 2 ≤ P.G₀.order d := (P.G₀.prime_order d).two_le
  simp only [bbsSampleSignDenom, ProbComp.eval_map, PMF.mem_support_map_iff] at ht
  rcases ht with ⟨r, hr, rfl⟩
  by_cases h2 : P.G₀.order d = 2
  · simp [h2]
  · have hbeq : (P.G₀.order d == 2) = false := beq_false_of_ne h2
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hr ⊢
    have hlt : r < P.G₀.order d - 2 := ProbComp.lt_of_mem_support_sampleModNat (by omega) hr
    exact ⟨by omega, by omega, fun _ => by omega⟩

/-- Every output `t` of `bbsSampleSignDenom P n d` casts to a nonzero element of
`ZMod (P.G₀.order d)`. -/
theorem bbsSampleSignDenom_natCast_ne_zero (P : PairingGroupFamily) (n : ℕ) (d : P.G₀.Desc)
    {t : ℕ} (ht : t ∈ (ProbComp.eval (bbsSampleSignDenom P n d)).support) :
    (t : ZMod (P.G₀.order d)) ≠ 0 := fun h0 => by
  have : NeZero (P.G₀.order d) := ⟨(P.G₀.prime_order d).ne_zero⟩
  obtain ⟨ht1, htLt, -⟩ := bbsSampleSignDenom_mem_support P n d ht
  have hv := congrArg ZMod.val h0
  rw [ZMod.val_natCast_of_lt htLt, ZMod.val_zero] at hv
  omega

private theorem zmodSubTwo_mem {q : ℕ} (hq : 2 < q) :
    letI : NeZero q := ⟨by omega⟩
    letI : NeZero (q - 2) := ⟨Nat.sub_ne_zero_of_lt hq⟩
    ∀ a : ZMod (q - 2),
      ((a.val + 2 : ℕ) : ZMod q) ∈ (Finset.univ.filter fun z : ZMod q => z ≠ 0 ∧ z ≠ 1) := by
  have : NeZero (q - 2) := ⟨Nat.sub_ne_zero_of_lt hq⟩
  have : NeZero q := ⟨by omega⟩
  have : Fact (1 < q) := ⟨by omega⟩
  intro a
  have hval : (((a.val + 2 : ℕ) : ZMod q)).val = a.val + 2 :=
    ZMod.val_natCast_of_lt (Nat.add_lt_of_lt_sub (ZMod.val_lt a))
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    fun h => absurd (hval.symm.trans ((congrArg ZMod.val h).trans ZMod.val_zero)) (by omega),
    fun h => absurd (hval.symm.trans ((congrArg ZMod.val h).trans (ZMod.val_one q))) (by omega)⟩

private theorem zmodSubTwo_leftInv {q : ℕ} (hq : 2 < q) :
    letI : NeZero (q - 2) := ⟨Nat.sub_ne_zero_of_lt hq⟩
    ∀ a : ZMod (q - 2), (((((a.val + 2 : ℕ) : ZMod q).val - 2 : ℕ) : ZMod (q - 2))) = a := by
  have : NeZero (q - 2) := ⟨Nat.sub_ne_zero_of_lt hq⟩
  intro a
  simp only [ZMod.val_natCast_of_lt (Nat.add_lt_of_lt_sub (ZMod.val_lt a)),
    Nat.add_sub_cancel, ZMod.natCast_zmod_val]

private theorem zmodSubTwo_rightInv {q : ℕ} (hq : 2 < q) :
    letI : NeZero q := ⟨by omega⟩
    letI : NeZero (q - 2) := ⟨Nat.sub_ne_zero_of_lt hq⟩
    ∀ z : {z : ZMod q // z ∈ (Finset.univ.filter fun z : ZMod q => z ≠ 0 ∧ z ≠ 1)},
      (⟨(((((z.val.val - 2 : ℕ) : ZMod (q - 2))).val + 2 : ℕ) : ZMod q),
        zmodSubTwo_mem hq _⟩ :
        {z : ZMod q // z ∈ (Finset.univ.filter fun z : ZMod q => z ≠ 0 ∧ z ≠ 1)}) = z := by
  have : NeZero (q - 2) := ⟨Nat.sub_ne_zero_of_lt hq⟩
  have : NeZero q := ⟨by omega⟩
  intro z
  obtain ⟨hz0, hz1⟩ := (Finset.mem_filter.mp z.property).2
  have hv0 : z.val.val ≠ 0 := fun h => hz0 ((ZMod.val_eq_zero z.val).mp h)
  have hv1 : z.val.val ≠ 1 := fun h => hz1 (by rw [← ZMod.natCast_zmod_val z.val, h, Nat.cast_one])
  have := ZMod.val_lt z.val
  exact Subtype.ext (by simp only [ZMod.val_natCast_of_lt (by omega : z.val.val - 2 < q - 2),
    Nat.sub_add_cancel (by omega : 2 ≤ z.val.val), ZMod.natCast_zmod_val])

private def zmodSubTwoEquiv {q : ℕ} (hq : 2 < q) :
    letI : NeZero q := ⟨by omega⟩
    letI : NeZero (q - 2) := ⟨Nat.sub_ne_zero_of_lt hq⟩
    ZMod (q - 2) ≃ {z : ZMod q // z ∈ (Finset.univ.filter fun z : ZMod q => z ≠ 0 ∧ z ≠ 1)} :=
  letI : NeZero q := ⟨by omega⟩
  letI : NeZero (q - 2) := ⟨Nat.sub_ne_zero_of_lt hq⟩
  { toFun := fun a => ⟨((a.val + 2 : ℕ) : ZMod q), zmodSubTwo_mem hq a⟩
    invFun := fun z => (((z.val.val - 2 : ℕ) : ZMod (q - 2)))
    left_inv := zmodSubTwo_leftInv hq
    right_inv := zmodSubTwo_rightInv hq }

private theorem closeTo_uniform_zmodSubTwoFinset {q : ℕ} [NeZero q] (hgt : 2 < q)
    {S : Finset (ZMod q)} (hS : S.Nonempty) (hcardS : S.card = q - 2) :
    CloseTo (PMF.uniformOfFintype (ZMod q)) (PMF.uniformOfFinset S hS)
      (((2 / (q : ℝ≥0) : ℝ≥0) : ℝ≥0∞)) := by
  refine CloseTo.of_one_sub_mul_le fun b => ?_
  rw [PMF.uniformOfFinset_apply, PMF.uniformOfFintype_apply, ZMod.card, hcardS]
  split_ifs with hb
  · have hq0 : (q : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hqm0 : ((q - 2 : ℕ) : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsub : 1 - (2 : ℝ≥0) / q = ((q - 2 : ℕ) : ℝ≥0) / q := tsub_eq_of_eq_add
      (by rw [← add_div, show ((q - 2 : ℕ) : ℝ≥0) + 2 = q by
        exact_mod_cast Nat.sub_add_cancel hgt.le, div_self hq0])
    rw [← ENNReal.coe_one, ← ENNReal.coe_sub, ← ENNReal.coe_natCast (q - 2), ← ENNReal.coe_inv hqm0,
      ← ENNReal.coe_mul, hsub, div_eq_mul_inv, mul_right_comm, mul_inv_cancel₀ hqm0, one_mul,
      ENNReal.coe_inv hq0, ENNReal.coe_natCast]
  · simp

/-- Statistical closeness of `bbsSampleSignDenom` (cast to `ZMod q`) to `PMF.uniformOfFintype`:
at most `1 / 2 ^ n` modular-sampling bias plus `2 / q` from excluding `{0, 1}` for odd prime
`q > 2` (and trivially `≤ 1 ≤ 1 / 2 ^ n + 2 / 2` at `q = 2`). -/
theorem closeTo_uniform_bbsSampleSignDenom (P : PairingGroupFamily) (n : ℕ) (d : P.G₀.Desc) :
    CloseTo (PMF.uniformOfFintype (ZMod (P.G₀.order d)))
      ((ProbComp.eval (bbsSampleSignDenom P n d)).map
        (Nat.cast : ℕ → ZMod (P.G₀.order d)))
      (1 / 2 ^ n + 2 / (P.G₀.order d : ℝ≥0) : ℝ≥0) := by
  have hprime : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  let q := P.G₀.order d
  have hq2 : 2 ≤ q := hprime.elim.two_le
  by_cases h2 : q = 2
  · intro E
    have hle1 : (PMF.uniformOfFintype (ZMod q)).toOuterMeasure E ≤ 1 := by
      rw [PMF.toOuterMeasure_apply]
      exact (tsum_le_tsum fun a => Set.indicator_le_self E _ a).trans_eq (PMF.tsum_coe _)
    have h1 : (1 : ℝ≥0) ≤ 1 / 2 ^ n + 2 / (q : ℝ≥0) := by simp [show q = 2 from h2]
    exact hle1.trans (le_add_of_le_right (by exact_mod_cast h1))
  · have hgt : 2 < q := by omega
    have : NeZero (q - 2) := ⟨Nat.sub_ne_zero_of_lt hgt⟩
    let S : Finset (ZMod q) := Finset.univ.filter fun z : ZMod q => z ≠ 0 ∧ z ≠ 1
    let e := zmodSubTwoEquiv hgt
    have hcardS : S.card = q - 2 := by rw [← Fintype.card_coe S, ← Fintype.card_congr e, ZMod.card]
    have hS : S.Nonempty := ⟨(e 0).val, (e 0).property⟩
    have hbase := (closeTo_uniform_sampleModNat (n + (encNat q).length) (q - 2)).map
      (Subtype.val ∘ e)
    rw [← PMF.map_comp, Probability.PMF.uniformOfFintype_map_equiv e,
      Probability.PMF.uniformOfFintype_finset_map_val] at hbase
    have hmap : ((ProbComp.eval (ProbComp.sampleModNat (n + (encNat q).length) (q - 2))).map
        (Nat.cast : ℕ → ZMod (q - 2))).map (Subtype.val ∘ e) =
        (ProbComp.eval (bbsSampleSignDenom P n d)).map (Nat.cast : ℕ → ZMod q) := by
      rw [PMF.map_comp, bbsSampleSignDenom, ProbComp.eval_map, PMF.map_comp]
      simp only [show P.G₀.order d = q from rfl, beq_false_of_ne h2, Bool.false_eq_true,
        ↓reduceIte, ← PMF.bind_pure_comp]
      refine PMF.bind_congr_on_support _ _ _ fun r hr => ?_
      simp only [ProbComp.sampleModNat, ProbComp.eval_map, PMF.mem_support_map_iff] at hr
      rcases hr with ⟨raw, _, rfl⟩
      simp only [Function.comp_apply, e, zmodSubTwoEquiv, Equiv.coe_fn_mk,
        ZMod.val_natCast_of_lt (Nat.mod_lt raw (by omega : 0 < q - 2))]
    rw [hmap] at hbase
    have hbound : (((q - 2 : ℕ) : ℝ≥0∞) / 2 ^ (n + (encNat q).length)) ≤
        ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
      have h2le : q ≤ 2 ^ (encNat q).length := by
        simpa only [encNat_apply, ← Nat.size_eq_bits_len] using (Nat.lt_size_self q).le
      simpa only [ENNReal.coe_div (pow_ne_zero _ two_ne_zero), ENNReal.coe_natCast,
        ENNReal.coe_pow, ENNReal.coe_ofNat] using ENNReal.coe_le_coe.mpr
        (show (((q - 2 : ℕ) : ℝ≥0) / 2 ^ (n + (encNat q).length)) ≤ 1 / 2 ^ n by
          rw [Nat.add_comm n, pow_add, ← div_div]
          exact div_le_div_of_nonneg_right
            ((div_le_one (by positivity)).mpr (by exact_mod_cast (Nat.sub_le q 2).trans h2le))
            (by positivity))
    rw [ENNReal.coe_add, add_comm]
    exact (closeTo_uniform_zmodSubTwoFinset hgt hS hcardS).trans (hbase.mono hbound)

/-! ### Canonical word encodings and partial decoders -/

/-- Encoded `G₀` parameter triple `(g₀Word, h₀Word, hWords)` for BBS+ keys. -/
structure GroupTripleWord where
  /-- Encoded primary generator `g₀ ∈ G₀`. -/
  g₀Word : List Bool
  /-- Encoded blinding base `h₀ ∈ G₀`. -/
  h₀Word : List Bool
  /-- Encoded list of message bases `[h₁, …, h_r]` in `G₀`. -/
  hWords : List (List Bool)
  deriving DecidableEq

/-- Bit-string encoding of `GroupTripleWord`: `g₀Word` and `h₀Word` are self-delimitingly framed
via `encProd`, followed unframed by `hWords : List (List Bool)` (`encList encBits`). -/
enc_structure encGroupTripleWord : GroupTripleWord where
  g₀Word : encBits, h₀Word : encBits, hWords : (encList encBits)

/-- Word-level BBS+ public-key payload pairing `triple : GroupTripleWord` with `xWord = x • g₁`. -/
structure PKPayloadWord where
  /-- Encoded `G₀` parameter triple `(g₀, h₀, h)`. -/
  triple : GroupTripleWord
  /-- Encoded public key element `x • g₁` in `G₁`. -/
  xWord : List Bool
  deriving DecidableEq

/-- Bit-string encoding of `PKPayloadWord`: `triple` is framed via `encProd`, followed unframed by
`xWord` (`encBits`). -/
enc_structure encPKPayloadWord : PKPayloadWord where
  triple : encGroupTripleWord, xWord : encBits

/-- Word-level BBS+ secret-key payload pairing `triple : GroupTripleWord` with `xNat`. -/
structure SKPayloadWord where
  /-- Encoded `G₀` parameter triple `(g₀, h₀, h)`. -/
  triple : GroupTripleWord
  /-- Secret exponent `x` in `ℕ` (canonical keys satisfy `xNat < q`). -/
  xNat : ℕ
  deriving DecidableEq

/-- Bit-string encoding of `SKPayloadWord`: `triple` is framed via `encProd`, followed unframed by
`xNat` (`encNat`). -/
enc_structure encSKPayloadWord : SKPayloadWord where
  triple : encGroupTripleWord, xNat : encNat

/-- Word-level BBS+ signature payload `(aWord, eNat, sNat)`. -/
structure SigPayloadWord where
  /-- Encoded signature group element `A ∈ G₀`. -/
  aWord : List Bool
  /-- Exponent scalar `e` in `ℕ` (canonical signatures satisfy `eNat < q`). -/
  eNat : ℕ
  /-- Randomization scalar `s` in `ℕ` (canonical signatures satisfy `sNat < q`). -/
  sNat : ℕ
  deriving DecidableEq

/-- Bit-string encoding of `SigPayloadWord`: `aWord` and `eNat` are self-delimitingly framed via
`encProd`, followed unframed by `sNat` (`encNat`). -/
enc_structure encSigPayloadWord : SigPayloadWord where
  aWord : encBits, eNat : encNat, sNat : encNat

@[local fun_prop]
private theorem computableInPolyTime_partialDecoder_decode {α β : Type}
    {encIn : α ↪ List Bool} {enc : β ↪ List Bool} (D : PartialDecoder enc) {w : α → List Bool}
    (hw : ComputableInPolyTime w encIn encBits) :
    ComputableInPolyTime (fun x => D.decode (w x)) encIn (encSilentOption enc) :=
  D.computable.comp hw

private def partialDecoderOfStruct {F S : Type} {encF : F ↪ List Bool} {encS : S ↪ List Bool}
    (raw : PartialDecoder encF) (toS : F → S) (ofS : S → F)
    (hleft : ∀ x, ofS (toS x) = x) (hright : ∀ s, toS (ofS s) = s)
    (henc : ∀ s, encS s = encF (ofS s)) : PartialDecoder encS where
  decode w := (raw.decode w).map toS
  decode_eq_some_iff w s := by
    rw [Option.map_eq_some_iff]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [henc, hleft]
      exact (raw.decode_eq_some_iff w x).mp hx
    · intro h
      exact ⟨ofS s, (raw.decode_eq_some_iff w (ofS s)).mpr (henc s ▸ h), hright s⟩
  computable := raw.computable.of_enc_eq fun w => by
    cases h : raw.decode w with
    | none => rfl
    | some x => simp [encSilentOption_some, henc, hleft]

private def groupTripleDecoder : PartialDecoder encGroupTripleWord :=
  partialDecoderOfStruct
    (PartialDecoder.pair (PartialDecoder.ofDecoder Decoder.bits)
      (PartialDecoder.pair (PartialDecoder.ofDecoder Decoder.bits)
        (PartialDecoder.list (PartialDecoder.ofDecoder Decoder.bits))))
    (fun (g₀W, h₀W, hWs) => ⟨g₀W, h₀W, hWs⟩) (fun t => (t.g₀Word, t.h₀Word, t.hWords))
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

/-- Partial decoder for BBS+ public-key payload words. -/
def pkPayloadDecoder : PartialDecoder encPKPayloadWord :=
  partialDecoderOfStruct
    (PartialDecoder.pair groupTripleDecoder (PartialDecoder.ofDecoder Decoder.bits))
    (fun (triple, xW) => ⟨triple, xW⟩) (fun p => (p.triple, p.xWord))
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

private def skPayloadDecoder : PartialDecoder encSKPayloadWord :=
  partialDecoderOfStruct
    (PartialDecoder.pair groupTripleDecoder (PartialDecoder.ofDecoder Decoder.nat))
    (fun (triple, xN) => ⟨triple, xN⟩) (fun p => (p.triple, p.xNat))
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

/-- Canonical strict partial decoder for BBS+ signature payloads `(aWord, eNat, sNat)`. -/
def sigPayloadDecoder : PartialDecoder encSigPayloadWord :=
  partialDecoderOfStruct
    (PartialDecoder.pair (PartialDecoder.ofDecoder Decoder.bits)
      (PartialDecoder.pair (PartialDecoder.ofDecoder Decoder.nat)
        (PartialDecoder.ofDecoder Decoder.nat)))
    (fun (aW, eN, sN) => ⟨aW, eN, sN⟩) (fun s => (s.aWord, s.eNat, s.sNat))
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

/-! ### Bounded `G₀` linear combination helper -/

private theorem addScaledList_msgCommit (P : PairingGroupFamily) (d : P.G₀.Desc) (r : ℕ)
    (g₀ h₀ : P.G₀.Carrier d) (h : Fin r → P.G₀.Carrier d)
    (s : ZMod (P.G₀.order d)) (m : Fin r → ZMod (P.G₀.order d)) :
    P.G₀.addScaledList d (r + 1) (P.G₀.encode d g₀)
        (s.val :: List.ofFn fun i => (m i).val)
        (P.G₀.encode d h₀ :: List.ofFn fun i => P.G₀.encode d (h i)) =
      P.G₀.encode d (msgCommit (toBBSParams P d r g₀ h₀ h) s m) := by
  have hstep :
      P.G₀.add (d, P.G₀.encode d g₀, P.G₀.smul (d, s.val, P.G₀.encode d h₀)) =
        P.G₀.encode d (g₀ + s • h₀) := by
    rw [P.G₀.smul_encode, ZMod.natCast_zmod_val, P.G₀.add_encode]
  simp only [PrimeOrderGroupFamily.addScaledList, List.headD_cons, List.tail_cons, hstep]
  exact P.G₀.addScaledList_ofFn d r (g₀ + s • h₀) m h

/-! ### Word-level BBS+ key generation, signing, and verification -/

/-- Map scalar exponents `cs` into encoded `P.G₀` elements `c • g₀`. -/
private def mkG₀WordsFromList (P : PairingGroupFamily) (d : P.G₀.Desc) (cs : List ℕ) :
    List (List Bool) :=
  cs.map fun c => P.G₀.smul (d, c, P.G₀.encode d (P.G₀.generator d))

@[local fun_prop]
private theorem computableInPolyTime_mkG₀WordsFromList (P : PairingGroupFamily)
    {α : Type} {enc : α ↪ List Bool} {d : α → P.G₀.Desc} {cs : α → List ℕ}
    (hd : ComputableInPolyTime d enc P.G₀.encDesc)
    (hcs : ComputableInPolyTime cs enc (encList encNat)) :
    ComputableInPolyTime (fun x => mkG₀WordsFromList P (d x) (cs x)) enc (encList encBits) := by
  realize_ppt [mkG₀WordsFromList]

/-- Deterministic postprocessing turning sampled nonzero key-generation exponents `zs` into
`(pkWord, skWord)`. -/
private def bbsKeyGenFinish (P : PairingGroupFamily) (d : P.G₀.Desc)
    (zs : List ℕ) : List Bool × List Bool :=
  let q := P.G₀.order d
  let g₀Gen := P.G₀.encode d (P.G₀.generator d)
  let a₀ := zs.headD 0
  let b₀ := zs.tail.headD 0
  let x := zs.tail.tail.headD 0
  let cs := zs.tail.tail.tail
  let triple : GroupTripleWord :=
    ⟨P.G₀.smul (d, a₀, g₀Gen), P.G₀.smul (d, b₀, g₀Gen), mkG₀WordsFromList P d cs⟩
  let xWord := P.G₁.smul (d, x, P.G₁.encode d (P.G₁.generator d))
  (encPKPayloadWord ⟨triple, xWord⟩, encSKPayloadWord ⟨triple, x % q⟩)

/-- Sample non-identity BBS+ public parameters `(g₀, h₀, h)` in `P.G₀` and nonzero secret key `x`
(`pk = x • g₁`) via `P.G₀.sampleNonzeroExp`, then encode `(pkWord, skWord)`. -/
noncomputable def bbsVectorKeyGen (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    (r n : ℕ) : ProbComp (List Bool × List Bool) :=
  (fun zs : Fin (r + 3) → ℕ => bbsKeyGenFinish P.toPairingGroupFamily d (List.ofFn zs)) <$>
    OracleComp.replicateFin (r + 3) (P.G₀.sampleNonzeroExp n d)

private theorem computableInPolyTime_bbsKeyGenFinish (P : PairingGroupFamily)
    {α : Type} {enc : α ↪ List Bool} {d : α → P.G₀.Desc} {zs : α → List ℕ}
    (hd : ComputableInPolyTime d enc P.G₀.encDesc)
    (hzs : ComputableInPolyTime zs enc (encList encNat)) :
    ComputableInPolyTime (fun x => bbsKeyGenFinish P (d x) (zs x))
      enc (encProd encBits encBits) := by
  realize_ppt [bbsKeyGenFinish]

private theorem bbsKeyGenFinish_ofFn (P : PairingGroupFamily) (d : P.G₀.Desc) (r : ℕ)
    (zs : Fin (r + 3) → ℕ) :
    bbsKeyGenFinish P d (List.ofFn zs) =
      let q := P.G₀.order d
      let x : ZMod q := (zs 2 : ZMod q)
      let triple : GroupTripleWord :=
        ⟨P.G₀.encode d ((zs 0 : ZMod q) • P.G₀.generator d),
         P.G₀.encode d ((zs 1 : ZMod q) • P.G₀.generator d),
         List.ofFn fun i : Fin r =>
           P.G₀.encode d ((zs ⟨i.val + 3, by omega⟩ : ZMod q) • P.G₀.generator d)⟩
      (encPKPayloadWord ⟨triple, P.G₁.encode d (x • P.G₁.generator d)⟩,
        encSKPayloadWord ⟨triple, x.val⟩) := by
  have : NeZero (P.G₀.order d) := ⟨(P.G₀.prime_order d).ne_zero⟩
  have h0 : (List.ofFn zs).headD 0 = zs 0 := by rw [List.ofFn_succ]; rfl
  have ht1 : (List.ofFn zs).tail = List.ofFn fun i : Fin (r + 2) => zs i.succ := by
    rw [List.ofFn_succ, List.tail_cons]
  have h1 : (List.ofFn zs).tail.headD 0 = zs 1 := by
    rw [ht1, List.ofFn_succ]; rfl
  have ht2 : (List.ofFn zs).tail.tail = List.ofFn fun i : Fin (r + 1) => zs i.succ.succ := by
    rw [ht1, List.ofFn_succ, List.tail_cons]
  have h2 : (List.ofFn zs).tail.tail.headD 0 = zs 2 := by
    rw [ht2, List.ofFn_succ]; rfl
  have ht3 : (List.ofFn zs).tail.tail.tail =
      List.ofFn fun i : Fin r => zs ⟨i.val + 3, by omega⟩ := by
    rw [ht2, List.ofFn_succ, List.tail_cons]
    congr 1
  have hxMod : zs 2 % P.G₀.order d = (zs 2 : ZMod (P.G₀.order d)).val :=
    (ZMod.val_natCast (n := P.G₀.order d) (zs 2)).symm
  simp only [bbsKeyGenFinish, mkG₀WordsFromList, h0, h1, h2, ht3, List.map_ofFn,
    P.G₀.smul_encode, P.G₁.smul_encode, hxMod, Function.comp_def]

/-- Exact law characterization of `bbsVectorKeyGen` in terms of `r + 3` nonzero exponent
samples in `{1, ..., P.G₀.order d - 1}`. -/
theorem bbsVectorKeyGen_eval_eq (P : DecodablePairingGroupFamily) (d : P.G₀.Desc) (r n : ℕ) :
    ProbComp.eval (bbsVectorKeyGen P d r n) =
      (Probability.PMF.piFin
        (fun _ : Fin (r + 3) => ProbComp.eval (P.G₀.sampleNonzeroExp n d))).map
        fun zs =>
          let q := P.G₀.order d
          let x : ZMod q := (zs 2 : ZMod q)
          let triple : GroupTripleWord :=
            ⟨P.G₀.encode d ((zs 0 : ZMod q) • P.G₀.generator d),
             P.G₀.encode d ((zs 1 : ZMod q) • P.G₀.generator d),
             List.ofFn fun i : Fin r =>
               P.G₀.encode d ((zs ⟨i.val + 3, by omega⟩ : ZMod q) • P.G₀.generator d)⟩
          (encPKPayloadWord ⟨triple, P.G₁.encode d (x • P.G₁.generator d)⟩,
           encSKPayloadWord ⟨triple, x.val⟩) := by
  simp only [bbsVectorKeyGen, ProbComp.eval_map, OracleComp.replicateFin_eq_pi,
    ProbComp.eval_pi_eq_piFin]
  exact congrArg (fun fn => (Probability.PMF.piFin _).map fn)
    (funext fun zs => bbsKeyGenFinish_ofFn P.toPairingGroupFamily d r zs)

/-- Every key pair `(pkWord, skWord)` in the support of `bbsVectorKeyGen` encodes non-identity
`G₀` bases `(g₀, h₀, h)` and a nonzero secret scalar `x ≠ 0` (`pk = x • g₁ ≠ 0`). -/
theorem bbsVectorKeyGen_mem_support (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    (r n : ℕ) {pkWord skWord : List Bool}
    (hkeys : (pkWord, skWord) ∈ (ProbComp.eval (bbsVectorKeyGen P d r n)).support) :
    ∃ (g₀ h₀ : P.G₀.Carrier d) (h : Fin r → P.G₀.Carrier d) (x : ZMod (P.G₀.order d)),
      g₀ ≠ 0 ∧ h₀ ≠ 0 ∧ (∀ i, h i ≠ 0) ∧ x ≠ 0 ∧
      pkWord = encPKPayloadWord ⟨⟨P.G₀.encode d g₀, P.G₀.encode d h₀,
        List.ofFn fun i => P.G₀.encode d (h i)⟩,
        P.G₁.encode d (x • P.G₁.generator d)⟩ ∧
      skWord = encSKPayloadWord ⟨⟨P.G₀.encode d g₀, P.G₀.encode d h₀,
        List.ofFn fun i => P.G₀.encode d (h i)⟩, x.val⟩ := by
  rw [bbsVectorKeyGen_eval_eq, PMF.mem_support_map_iff] at hkeys
  rcases hkeys with ⟨zs, hzs, hpair⟩
  rw [PMF.mem_support_piFin_iff] at hzs
  have hnz : ∀ k : Fin (r + 3), (zs k : ZMod (P.G₀.order d)) ≠ 0 := fun k =>
    P.G₀.natCast_ne_zero_of_mem_sampleNonzeroExp n d (hzs k)
  have hsmul : ∀ {c : ZMod (P.G₀.order d)}, c ≠ 0 → c • P.G₀.generator d ≠ 0 :=
    fun hc h0 => hc (P.G₀.smul_generator_injective d (by simpa only [zero_smul] using h0))
  rcases Prod.mk.inj hpair with ⟨hpk, hsk⟩
  exact ⟨_, _, _, _, hsmul (hnz 0), hsmul (hnz 1),
    fun i => hsmul (hnz ⟨i.val + 3, by omega⟩), hnz 2, hpk.symm, hsk.symm⟩

private theorem isPPTOn_bbsKeyGenTuple (P : PairingGroupFamily) (r : ℕ) :
    IsPPTOn (encProd encUnary P.G₀.encDesc) (encFinFn (r + 3) encNat)
      (fun p : ℕ × P.G₀.Desc => OracleComp.replicateFin (r + 3) (P.G₀.sampleNonzeroExp p.1 p.2)) :=
  IsPPTOn.replicateFin (P.G₀.isPPTOn_sampleNonzeroExp
    (ComputableInPolyTime.fst encUnary P.G₀.encDesc)
    (ComputableInPolyTime.snd encUnary P.G₀.encDesc)) (r + 3)

private theorem computableInPolyTime_bbsKeyGenWrap (P : PairingGroupFamily) (r : ℕ) :
    ComputableInPolyTime
      (fun pair : (ℕ × P.G₀.Desc) × (Fin (r + 3) → ℕ) =>
        bbsKeyGenFinish P pair.1.2 (List.ofFn pair.2))
      (encProd (encProd encUnary P.G₀.encDesc) (encFinFn (r + 3) encNat))
      (encProd encBits encBits) := by
  have hl : ComputableInPolyTime
      (fun pair : (ℕ × P.G₀.Desc) × (Fin (r + 3) → ℕ) => List.ofFn pair.2)
      (encProd (encProd encUnary P.G₀.encDesc) (encFinFn (r + 3) encNat)) (encList encNat) :=
    (ComputableInPolyTime.snd (encProd encUnary P.G₀.encDesc)
      (encFinFn (r + 3) encNat)).of_enc_eq fun _ => rfl
  have hd : ComputableInPolyTime
      (fun pair : (ℕ × P.G₀.Desc) × (Fin (r + 3) → ℕ) => pair.1.2)
      (encProd (encProd encUnary P.G₀.encDesc) (encFinFn (r + 3) encNat)) P.G₀.encDesc := by
    polytime
  exact computableInPolyTime_bbsKeyGenFinish P hd hl

private theorem isPPTOn_bbsKeyGenAux (P : PairingGroupFamily) (r : ℕ) :
    IsPPTOn (encProd encUnary P.G₀.encDesc) (encProd encBits encBits)
      (fun p : ℕ × P.G₀.Desc =>
        (fun zs : Fin (r + 3) → ℕ => bbsKeyGenFinish P p.2 (List.ofFn zs)) <$>
          OracleComp.replicateFin (r + 3) (P.G₀.sampleNonzeroExp p.1 p.2)) := by
  have hcomp : IsPPTOn (encProd encUnary P.G₀.encDesc) (encProd encBits encBits) fun p => do
      let zs ← OracleComp.replicateFin (r + 3) (P.G₀.sampleNonzeroExp p.1 p.2)
      return bbsKeyGenFinish P p.2 (List.ofFn zs) :=
    (isPPTOn_bbsKeyGenTuple P r).bind_with (computableInPolyTime_bbsKeyGenWrap P r).isPPTOn
  exact hcomp.congr fun p => by simp [bind_pure_comp]

/-- Uniform strict-PPT certificate for `bbsVectorKeyGen` at each fixed message-vector arity `r`
(the polynomial time bound may depend on `r`). -/
@[program_certificate] theorem isPPTOn_bbsVectorKeyGen (P : DecodablePairingGroupFamily)
    (r : ℕ) :
    IsPPTOn (encProd encUnary P.G₀.encDesc) (encProd encBits encBits)
      (fun p : ℕ × P.G₀.Desc => bbsVectorKeyGen P p.2 r p.1) :=
  isPPTOn_bbsKeyGenAux P.toPairingGroupFamily r

/-- Word-level BBS+ signing on canonical `r`-message vectors. Validates canonical non-identity
`G₀` bases `(g₀Word, h₀Word, hWords)`, canonical nonzero secret key `0 < xNat < q`, and canonical
`< q` message scalars (returning `[]` on malformed inputs). Samples `tNat` via
`bbsSampleSignDenom` (`tNat ∈ {2, ..., q - 1}` for every odd prime `q > 2`, avoiding both `e = -x`
and `e = 1 - x` without clamping collisions) and nonzero blinding `sNat ∈ {1, ..., q - 1}` via
`P.G₀.sampleNonzeroExp`. -/
noncomputable def bbsVectorSign (P : DecodablePairingGroupFamily) (n : ℕ)
    (d : P.G₀.Desc) (r : ℕ) (skWord msgWord : List Bool) : ProbComp (List Bool) := do
  match skPayloadDecoder.decode skWord, natListDecoder.decode msgWord with
  | some ⟨⟨g₀Word, h₀Word, hWords⟩, xNat⟩, some mNats =>
    let q := P.G₀.order d
    let zero₀ := P.G₀.encode d 0
    if P.isElem₀ (d, g₀Word) && (g₀Word != zero₀) &&
        P.isElem₀ (d, h₀Word) && (h₀Word != zero₀) &&
        (hWords.length == r) &&
        hWords.all (fun w => P.isElem₀ (d, w) && (w != zero₀)) &&
        (0 < xNat) && (xNat < q) &&
        (mNats.length == r) && mNats.all (· < q) then
      let tNat ← bbsSampleSignDenom P.toPairingGroupFamily n d
      let sNat ← P.G₀.sampleNonzeroExp n d
      let eNat := (tNat + (q - xNat)) % q
      let commitWord := P.G₀.addScaledList d (r + 1) g₀Word (sNat :: mNats) (h₀Word :: hWords)
      let invExp := BinaryGcd.modInv (tNat % q) q
      let aWord := P.G₀.smul (d, invExp, commitWord)
      return encSigPayloadWord ⟨aWord, eNat, sNat⟩
    else
      return []
  | _, _ => return []

/-- Uniform strict-PPT certificate for `bbsVectorSign` at each fixed message-vector arity `r`
(the polynomial time bound may depend on `r`). -/
@[program_certificate] theorem isPPTOn_bbsVectorSign (P : DecodablePairingGroupFamily) (r : ℕ) :
    IsPPTOn (encProd encUnary (encProd P.G₀.encDesc (encProd encBits encBits))) encBits
      (fun p : ℕ × P.G₀.Desc × List Bool × List Bool =>
        bbsVectorSign P p.1 p.2.1 r p.2.2.1 p.2.2.2) := by
  realize_ppt [bbsVectorSign, bne]

/-- Deterministic word-level BBS+ verification on canonical `r`-message vectors over a
`BiDecodablePairingGroupFamily`. Validates canonical non-identity `G₀` membership for the
public-key generator bases `(g₀Word, h₀Word, hWords)`, canonical `G₀` membership for `aWord`,
canonical non-identity `G₁` membership (`P.isElem₁ (d, xWord) && (xWord != P.G₁.encode d 0)`) for
the issuer public key `xWord`, and canonical scalar bounds `< q`. -/
def bbsVectorVerify (P : BiDecodablePairingGroupFamily) (d : P.G₀.Desc) (r : ℕ)
    (pkWord msgWord sigWord : List Bool) : Bool :=
  match pkPayloadDecoder.decode pkWord, natListDecoder.decode msgWord,
      sigPayloadDecoder.decode sigWord with
  | some ⟨⟨g₀Word, h₀Word, hWords⟩, xWord⟩, some mNats, some ⟨aWord, eNat, sNat⟩ =>
    let q := P.G₀.order d
    let zero₀ := P.G₀.encode d 0
    if P.isElem₀ (d, g₀Word) && (g₀Word != zero₀) &&
        P.isElem₀ (d, h₀Word) && (h₀Word != zero₀) &&
        (hWords.length == r) &&
        hWords.all (fun w => P.isElem₀ (d, w) && (w != zero₀)) &&
        P.isElem₁ (d, xWord) && (xWord != P.G₁.encode d 0) &&
        (mNats.length == r) && mNats.all (· < q) &&
        P.isElem₀ (d, aWord) && (eNat < q) && (sNat < q) then
      let commitWord := P.G₀.addScaledList d (r + 1) g₀Word (sNat :: mNats) (h₀Word :: hWords)
      let g₁Word := P.G₁.encode d (P.G₁.generator d)
      let rhsPK := P.G₁.add (d, xWord, P.G₁.smul (d, eNat, g₁Word))
      P.pairEncoded (d, aWord, rhsPK) == P.pairEncoded (d, commitWord, g₁Word)
    else false
  | _, _, _ => false

/-- Polynomial-time certificate for `bbsVectorVerify` at each fixed message-vector arity `r`
(the polynomial time bound may depend on `r`). -/
@[program_certificate] theorem computableInPolyTime_bbsVectorVerify
    (P : BiDecodablePairingGroupFamily) (r : ℕ) :
    ComputableInPolyTime
      (fun p : P.G₀.Desc × List Bool × List Bool × List Bool =>
        bbsVectorVerify P p.1 r p.2.1 p.2.2.1 p.2.2.2)
      (encProd P.G₀.encDesc (encProd encBits (encProd encBits encBits))) encBool := by
  realize_ppt [bbsVectorVerify, bne]

/-! ### Completeness and verification equivalence -/

/-- Word-level verification on canonically encoded public key, `r`-message vector, and signature
agrees with non-identity generator bases `(g₀ ≠ 0, h₀ ≠ 0, ∀ i, h i ≠ 0)`, non-identity `pk ≠ 0`,
and algebraic `BBSPlusSig.Verify`. -/
theorem bbsVectorVerify_encode_iff (P : BiDecodablePairingGroupFamily) (d : P.G₀.Desc) (r : ℕ)
    (g₀ h₀ : P.G₀.Carrier d) (h : Fin r → P.G₀.Carrier d) (pk : P.G₁.Carrier d)
    (m : Fin r → ZMod (P.G₀.order d)) (sig : Sig (P.G₀.Carrier d) (P.G₀.order d)) :
    let pkWord := encPKPayloadWord ⟨⟨P.G₀.encode d g₀, P.G₀.encode d h₀,
      List.ofFn fun i => P.G₀.encode d (h i)⟩, P.G₁.encode d pk⟩
    let sigWord := encSigPayloadWord ⟨P.G₀.encode d sig.A, sig.e.val, sig.s.val⟩
    bbsVectorVerify P d r pkWord (encodeMsgVector m) sigWord = true ↔
      g₀ ≠ 0 ∧ h₀ ≠ 0 ∧ (∀ i, h i ≠ 0) ∧ pk ≠ 0 ∧
        Verify (toBBSParams P.toPairingGroupFamily d r g₀ h₀ h) pk m sig := by
  have hprime : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  intro pkWord sigWord
  have hpkDec : pkPayloadDecoder.decode pkWord =
      some ⟨⟨P.G₀.encode d g₀, P.G₀.encode d h₀, List.ofFn fun i => P.G₀.encode d (h i)⟩,
        P.G₁.encode d pk⟩ := pkPayloadDecoder.decode_enc _
  have hmDec : natListDecoder.decode (encodeMsgVector m) =
      some (List.ofFn fun i => (m i).val) := natListDecoder.decode_enc _
  have hsigDec : sigPayloadDecoder.decode sigWord =
      some ⟨P.G₀.encode d sig.A, sig.e.val, sig.s.val⟩ := sigPayloadDecoder.decode_enc _
  have hallM := list_ofFn_zmodVal_all_lt m
  have his₀ : ∀ u : P.G₀.Carrier d, P.isElem₀ (d, P.G₀.encode d u) = true :=
    P.toDecodableG₀.isElem_encode d
  have hallH :
      ((List.ofFn fun i : Fin r => P.G₀.encode d (h i)).all
        (fun w => P.isElem₀ (d, w) && (w != P.G₀.encode d 0))) = decide (∀ i, h i ≠ 0) :=
    P.toDecodableG₀.list_ofFn_isNonzeroElem_all d h
  have his₁ : P.isElem₁ (d, P.G₁.encode d pk) = true := P.G₁Dec.isElem_encode d pk
  have hcomm := addScaledList_msgCommit P.toPairingGroupFamily d r g₀ h₀ h sig.s m
  have hrhs : P.G₁.add (d, P.G₁.encode d pk,
      P.G₁.smul (d, sig.e.val, P.G₁.encode d (P.G₁.generator d))) =
      P.G₁.encode d (pk + sig.e • P.G₁.generator d) := by
    rw [P.G₁.smul_encode, ZMod.natCast_zmod_val, P.G₁.add_encode]
  dsimp only [bbsVectorVerify]
  rw [hpkDec, hmDec, hsigDec]
  dsimp only
  simp only [his₀, P.G₀.bne_encode_zero, hallH, List.length_ofFn,
    beq_self_eq_true, his₁, P.G₁.toFamily.bne_encode_zero, hallM, ZMod.val_lt, decide_true,
    Bool.and_true, Bool.true_and, ite_eq_iff, Bool.false_eq_true, and_false, or_false,
    Bool.and_eq_true, decide_eq_true_eq, hcomm, hrhs, P.pairEncoded_encode, beq_iff_eq,
    (P.GT.encode_injective d).eq_iff]
  tauto

private theorem bbsVectorVerify_decode_guards (P : BiDecodablePairingGroupFamily) (d : P.G₀.Desc)
    (r : ℕ) {pkWord msgWord sigWord : List Bool}
    (hver : bbsVectorVerify P d r pkWord msgWord sigWord = true) :
    ∃ pk : PKPayloadWord,
      pkWord = encPKPayloadWord pk ∧
        P.isElem₀ (d, pk.triple.g₀Word) = true ∧ pk.triple.g₀Word ≠ P.G₀.encode d 0 ∧
        P.isElem₀ (d, pk.triple.h₀Word) = true ∧ pk.triple.h₀Word ≠ P.G₀.encode d 0 ∧
        pk.triple.hWords.length = r ∧
        (∀ w ∈ pk.triple.hWords, P.isElem₀ (d, w) = true ∧ w ≠ P.G₀.encode d 0) ∧
        P.isElem₁ (d, pk.xWord) = true ∧ pk.xWord ≠ P.G₁.encode d 0 := by
  dsimp only [bbsVectorVerify] at hver
  cases hpk : pkPayloadDecoder.decode pkWord with
  | none => simp [hpk] at hver
  | some pk =>
    cases hm : natListDecoder.decode msgWord with
    | none => simp [hpk, hm] at hver
    | some mNats =>
      cases hsig : sigPayloadDecoder.decode sigWord with
      | none => simp [hpk, hm, hsig] at hver
      | some sigVal =>
        rcases pk with ⟨⟨g₀W, h₀W, hWs⟩, xW⟩
        simp only [hpk, hm, hsig] at hver
        split_ifs at hver with hok
        simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, List.all_eq_true] at hok
        rcases hok.1.1.1.1.1 with
          ⟨⟨⟨⟨⟨⟨⟨hg₀E, hg₀Ne⟩, hh₀E⟩, hh₀Ne⟩, hhLen⟩, hhAll⟩, hxE⟩, hxNe⟩
        exact ⟨⟨⟨g₀W, h₀W, hWs⟩, xW⟩,
          ((pkPayloadDecoder.decode_eq_some_iff pkWord _).mp hpk).symm,
          hg₀E, hg₀Ne, hh₀E, hh₀Ne, hhLen, hhAll, hxE, hxNe⟩

/-- Any accepting `bbsVectorVerify` call validates that `pkWord` decodes to a `PKPayloadWord` whose
`G₁` public-key word `pk.xWord` is a canonical non-identity group encoding
(`P.isElem₁ (d, pk.xWord) = true` and `pk.xWord = P.G₁.encode d pk₁` with `pk₁ ≠ 0`). -/
theorem bbsVectorVerify_xWord_valid (P : BiDecodablePairingGroupFamily) (d : P.G₀.Desc) (r : ℕ)
    (pkWord msgWord sigWord : List Bool)
    (hver : bbsVectorVerify P d r pkWord msgWord sigWord = true) :
    ∃ (pk : PKPayloadWord) (pk₁ : P.G₁.Carrier d),
      pkWord = encPKPayloadWord pk ∧
        pk.xWord = P.G₁.encode d pk₁ ∧
        P.isElem₁ (d, pk.xWord) = true ∧
        pk₁ ≠ 0 := by
  obtain ⟨pk, hpkEq, -, -, -, -, -, -, his₁, hne₁⟩ :=
    bbsVectorVerify_decode_guards P d r hver
  cases hdec : P.decode₁ d pk.xWord with
  | none =>
    simp [BiDecodablePairingGroupFamily.isElem₁, DecodablePrimeOrderGroupFamily.isElem,
      BiDecodablePairingGroupFamily.G₁Dec, hdec] at his₁
  | some pk₁ =>
    have hxW : pk.xWord = P.G₁.encode d pk₁ := P.encode₁_eq_of_decode₁_eq_some hdec
    exact ⟨pk, pk₁, hpkEq, hxW, his₁,
      fun h0 => hne₁ (hxW.trans (congrArg (P.G₁.encode d) h0))⟩

private theorem decode₀_ne_zero_of_isElem₀ (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    {w : List Bool} (helem : P.isElem₀ (d, w) = true) (hne : w ≠ P.G₀.encode d 0) :
    ∃ u : P.G₀.Carrier d, w = P.G₀.encode d u ∧ u ≠ 0 := by
  cases hdec : P.decode₀ d w with
  | none =>
    simp [DecodablePairingGroupFamily.isElem₀, DecodablePrimeOrderGroupFamily.isElem,
      DecodablePairingGroupFamily.toDecodableG₀, hdec] at helem
  | some u =>
    have hw : w = P.G₀.encode d u := P.encode_eq_of_decode₀_eq_some hdec
    exact ⟨u, hw, fun h0 => hne (hw.trans (congrArg (P.G₀.encode d) h0))⟩

/-- Any accepting `bbsVectorVerify` call validates that `pkWord` decodes to a `PKPayloadWord` whose
`G₀` generator bases `(g₀Word, h₀Word, hWords)` are canonical non-identity group encodings of
length `r`. -/
theorem bbsVectorVerify_bases_valid (P : BiDecodablePairingGroupFamily) (d : P.G₀.Desc) (r : ℕ)
    (pkWord msgWord sigWord : List Bool)
    (hver : bbsVectorVerify P d r pkWord msgWord sigWord = true) :
    ∃ (pk : PKPayloadWord) (g₀ h₀ : P.G₀.Carrier d) (h : Fin r → P.G₀.Carrier d),
      pkWord = encPKPayloadWord pk ∧
        pk.triple = ⟨P.G₀.encode d g₀, P.G₀.encode d h₀,
          List.ofFn fun i => P.G₀.encode d (h i)⟩ ∧
        g₀ ≠ 0 ∧ h₀ ≠ 0 ∧ ∀ i, h i ≠ 0 := by
  obtain ⟨⟨⟨g₀W, h₀W, hWs⟩, xW⟩, hpkEq, hg₀E, hg₀Ne, hh₀E, hh₀Ne, hhLen, hhAll, -, -⟩ :=
    bbsVectorVerify_decode_guards P d r hver
  dsimp only at hg₀E hg₀Ne hh₀E hh₀Ne hhLen hhAll
  obtain ⟨g₀, hg₀W, hg₀0⟩ :=
    decode₀_ne_zero_of_isElem₀ P.toDecodablePairingGroupFamily d hg₀E hg₀Ne
  obtain ⟨h₀, hh₀W, hh₀0⟩ :=
    decode₀_ne_zero_of_isElem₀ P.toDecodablePairingGroupFamily d hh₀E hh₀Ne
  let h : Fin r → P.G₀.Carrier d :=
    fun i => (P.decode₀ d (hWs[i.val]'(by omega))).getD 0
  have hhItem : ∀ i : Fin r,
      hWs[i.val]'(by omega) = P.G₀.encode d (h i) ∧ h i ≠ 0 := fun i => by
    have hw := hhAll _ (List.getElem_mem (by omega : i.val < hWs.length))
    obtain ⟨u, huW, hu0⟩ :=
      decode₀_ne_zero_of_isElem₀ P.toDecodablePairingGroupFamily d hw.1 hw.2
    have hhi : h i = u := by simp only [h, huW, P.decode₀_encode, Option.getD_some]
    rw [hhi]
    exact ⟨huW, hu0⟩
  have hhW : hWs = List.ofFn fun i : Fin r => P.G₀.encode d (h i) :=
    List.ext_getElem (by simp [hhLen]) fun i hi1 _ => by
      simpa only [List.getElem_ofFn] using (hhItem ⟨i, by omega⟩).1
  exact ⟨⟨⟨g₀W, h₀W, hWs⟩, xW⟩, g₀, h₀, h, hpkEq,
    by simp only [hg₀W, hh₀W, hhW], hg₀0, hh₀0, fun i => (hhItem i).2⟩

/-- Extract decoded message vector, group element, non-identity bases and public-key witnesses, and
scalars from a valid word-level verification check. -/
theorem bbsVectorVerify_unpack (P : BiDecodablePairingGroupFamily) (d : P.G₀.Desc) (r : ℕ)
    (g₀ h₀ : P.G₀.Carrier d) (h : Fin r → P.G₀.Carrier d) (pk₁ : P.G₁.Carrier d)
    (msgWord sigWord : List Bool)
    (hver : bbsVectorVerify P d r
      (encPKPayloadWord ⟨⟨P.G₀.encode d g₀, P.G₀.encode d h₀,
        List.ofFn fun i => P.G₀.encode d (h i)⟩, P.G₁.encode d pk₁⟩)
      msgWord sigWord = true) :
    ∃ (m : Fin r → ZMod (P.G₀.order d)) (a : P.G₀.Carrier d) (e s : ZMod (P.G₀.order d)),
      msgWord = encodeMsgVector m ∧
        sigWord = encSigPayloadWord ⟨P.G₀.encode d a, e.val, s.val⟩ ∧
        g₀ ≠ 0 ∧ h₀ ≠ 0 ∧ (∀ i, h i ≠ 0) ∧ pk₁ ≠ 0 ∧
        Verify (toBBSParams P.toPairingGroupFamily d r g₀ h₀ h) pk₁ m ⟨a, e, s⟩ := by
  have hprime : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  let q := P.G₀.order d
  have hver0 := hver
  dsimp only [bbsVectorVerify] at hver0
  rw [pkPayloadDecoder.decode_enc] at hver0
  cases hm : natListDecoder.decode msgWord with
  | none => simp [hm] at hver0
  | some mNats =>
    cases hsig : sigPayloadDecoder.decode sigWord with
    | none => simp [hm, hsig] at hver0
    | some sigVal =>
      rcases sigVal with ⟨aWord, eNat, sNat⟩
      simp only [hm, hsig] at hver0
      split_ifs at hver0 with hok
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at hok
      have hmLen : mNats.length = r := hok.1.1.1.1.2
      have hmLt : ∀ v ∈ mNats, v < q := hok.1.1.1.2
      have haElem : P.isElem₀ (d, aWord) = true := hok.1.1.2
      have heLt : eNat < q := hok.1.2
      have hsLt : sNat < q := hok.2
      cases hdec : P.decode₀ d aWord with
      | none =>
        simp [DecodablePairingGroupFamily.isElem₀, DecodablePrimeOrderGroupFamily.isElem,
          DecodablePairingGroupFamily.toDecodableG₀, hdec] at haElem
      | some a =>
        have haW : aWord = P.G₀.encode d a := P.encode_eq_of_decode₀_eq_some hdec
        let m : Fin r → ZMod q := fun i => (mNats.getD i.val 0 : ZMod q)
        have hmList : mNats = List.ofFn fun i : Fin r => (m i).val :=
          List.ext_getElem (by simp [hmLen]) fun i hi1 _ => by
            have hiLt := hmLt mNats[i] (List.getElem_mem hi1)
            simp [m, ZMod.val_natCast, Nat.mod_eq_of_lt hiLt, List.getD_eq_getElem?_getD, hi1]
        have hmEnc : msgWord = encodeMsgVector m := by
          rw [((natListDecoder.decode_eq_some_iff msgWord mNats).mp hm).symm, hmList]
          rfl
        let e : ZMod q := (eNat : ZMod q)
        let s : ZMod q := (sNat : ZMod q)
        have heVal : e.val = eNat := by simp [e, ZMod.val_natCast, Nat.mod_eq_of_lt heLt]
        have hsVal : s.val = sNat := by simp [s, ZMod.val_natCast, Nat.mod_eq_of_lt hsLt]
        have hsigEnc : sigWord = encSigPayloadWord ⟨P.G₀.encode d a, e.val, s.val⟩ := by
          rw [← haW, heVal, hsVal]
          exact ((sigPayloadDecoder.decode_eq_some_iff sigWord _).mp hsig).symm
        rw [hmEnc, hsigEnc] at hver
        exact ⟨m, a, e, s, hmEnc, hsigEnc,
          (bbsVectorVerify_encode_iff P d r g₀ h₀ h pk₁ m ⟨a, e, s⟩).mp hver⟩

private theorem bbsVectorSign_word_cast_eq (P : DecodablePairingGroupFamily)
    (d : P.G₀.Desc) (r : ℕ) (g₀ h₀ : P.G₀.Carrier d) (h : Fin r → P.G₀.Carrier d)
    (x : ZMod (P.G₀.order d)) (m : Fin r → ZMod (P.G₀.order d)) {tNat sNat : ℕ}
    (ht1 : 1 ≤ tNat) (htLt : tNat < P.G₀.order d) (hsLt : sNat < P.G₀.order d) :
    let q := P.G₀.order d
    let params := toBBSParams P.toPairingGroupFamily d r g₀ h₀ h
    let eNat := (tNat + (q - x.val)) % q
    let e : ZMod q := (tNat : ZMod q) - x
    encSigPayloadWord ⟨P.G₀.smul (d, BinaryGcd.modInv (tNat % q) q,
      P.G₀.addScaledList d (r + 1) (P.G₀.encode d g₀) (sNat :: List.ofFn fun i => (m i).val)
        (P.G₀.encode d h₀ :: List.ofFn fun i => P.G₀.encode d (h i))), eNat, sNat⟩ =
      encSigPayloadWord ⟨P.G₀.encode d (signVal params x m e (sNat : ZMod q)).A,
        e.val, ((sNat : ZMod q)).val⟩ := by
  have hprime : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  intro q params eNat e
  have hqPos : 0 < q := hprime.elim.pos
  have heCast : (eNat : ZMod q) = e := by
    dsimp only [eNat, e]
    rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_sub (ZMod.val_lt x).le, ZMod.natCast_self,
      zero_sub, ZMod.natCast_zmod_val, sub_eq_add_neg]
  have heVal : eNat = e.val := by
    rw [← heCast, ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.mod_lt _ hqPos)]
  have hxeEq : x + e = (tNat : ZMod q) := add_sub_cancel _ _
  have hinv : ((BinaryGcd.modInv (tNat % q) q : ℕ) : ZMod q) = (x + e)⁻¹ := by
    rw [Nat.mod_eq_of_lt htLt,
      BinaryGcd.natCast_modInv_eq_inv_of_prime hprime.out (by omega) htLt, hxeEq]
  have hsVal : sNat = ((sNat : ZMod q)).val := (ZMod.val_natCast_of_lt hsLt).symm
  have hcomm : P.G₀.addScaledList d (r + 1) (P.G₀.encode d g₀)
      (sNat :: List.ofFn fun i => (m i).val)
      (P.G₀.encode d h₀ :: List.ofFn fun i => P.G₀.encode d (h i)) =
      P.G₀.encode d (msgCommit params (sNat : ZMod q) m) := by
    simpa only [← hsVal] using
      addScaledList_msgCommit P.toPairingGroupFamily d r g₀ h₀ h (sNat : ZMod q) m
  rw [hcomm, P.G₀.smul_encode, hinv, heVal]
  dsimp only [signVal]
  rw [← hsVal]

/-- Exact probabilistic law characterization of `bbsVectorSign` on valid non-identity secret keys
and encoded `r`-message vectors. -/
theorem bbsVectorSign_eval_eq (P : DecodablePairingGroupFamily) (n : ℕ)
    (d : P.G₀.Desc) (r : ℕ) (g₀ h₀ : P.G₀.Carrier d) (h : Fin r → P.G₀.Carrier d)
    (x : ZMod (P.G₀.order d)) (hg₀ : g₀ ≠ 0) (hh₀ : h₀ ≠ 0) (hh : ∀ i, h i ≠ 0)
    (hx : x ≠ 0) (m : Fin r → ZMod (P.G₀.order d)) :
    let q := P.G₀.order d
    let params := toBBSParams P.toPairingGroupFamily d r g₀ h₀ h
    let skWord := encSKPayloadWord ⟨⟨P.G₀.encode d g₀, P.G₀.encode d h₀,
      List.ofFn fun i => P.G₀.encode d (h i)⟩, x.val⟩
    ProbComp.eval (bbsVectorSign P n d r skWord (encodeMsgVector m)) =
      ((ProbComp.eval (bbsSampleSignDenom P.toPairingGroupFamily n d)).map
          (Nat.cast : ℕ → ZMod q)).bind fun t =>
        (ProbComp.eval (P.G₀.sampleNonzeroExp n d)).map fun sNat : ℕ =>
          let e := t - x
          encSigPayloadWord ⟨P.G₀.encode d (signVal params x m e (sNat : ZMod q)).A,
            e.val, ((sNat : ZMod q)).val⟩ := by
  have hprime : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  have : NeZero (P.G₀.order d) := ⟨hprime.elim.ne_zero⟩
  intro q params skWord
  have hxPos : 0 < x.val := Nat.pos_of_ne_zero fun h0 => hx ((ZMod.val_eq_zero x).mp h0)
  have his₀ : ∀ u : P.G₀.Carrier d, P.isElem₀ (d, P.G₀.encode d u) = true :=
    P.toDecodableG₀.isElem_encode d
  have hallH :
      ((List.ofFn fun i : Fin r => P.G₀.encode d (h i)).all
        (fun w => P.isElem₀ (d, w) && (w != P.G₀.encode d 0))) = decide (∀ i, h i ≠ 0) :=
    P.toDecodableG₀.list_ofFn_isNonzeroElem_all d h
  have hmDec : natListDecoder.decode (encodeMsgVector m) =
      some (List.ofFn fun i => (m i).val) := natListDecoder.decode_enc _
  dsimp only [bbsVectorSign]
  rw [skPayloadDecoder.decode_enc, hmDec]
  dsimp only
  simp only [his₀, P.G₀.bne_encode_zero, hallH, decide_eq_true hg₀,
    decide_eq_true hh₀, decide_eq_true hh, List.length_ofFn, beq_self_eq_true, hxPos,
    ZMod.val_lt x, decide_true, list_ofFn_zmodVal_all_lt m, Bool.and_self, ↓reduceIte,
    ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_map, Function.comp_def]
  refine PMF.bind_congr_on_support _ _ _ fun tNat ht => ?_
  obtain ⟨ht1, htLt, -⟩ := bbsSampleSignDenom_mem_support P.toPairingGroupFamily n d ht
  refine PMF.bind_congr_on_support _ _ _ fun sNat hs => ?_
  obtain ⟨-, hsLt⟩ := P.G₀.mem_support_sampleNonzeroExp n d hs
  exact congrArg PMF.pure (bbsVectorSign_word_cast_eq P d r g₀ h₀ h x m ht1 htLt hsLt)

/-- `bbsVectorSign` rejects any secret-key payload with `xNat = 0`, `xNat ≥ q`, or an identity
`G₀` base (`g₀Word = encode 0`, `h₀Word = encode 0`, or `encode 0 ∈ hWords`), returning `pure []`.
-/
theorem bbsVectorSign_eq_pure_nil_of_invalid (P : DecodablePairingGroupFamily) (n : ℕ)
    (d : P.G₀.Desc) (r : ℕ) (sk : SKPayloadWord) (msgWord : List Bool)
    (hbad : sk.xNat = 0 ∨ P.G₀.order d ≤ sk.xNat ∨
      sk.triple.g₀Word = P.G₀.encode d 0 ∨ sk.triple.h₀Word = P.G₀.encode d 0 ∨
      P.G₀.encode d 0 ∈ sk.triple.hWords) :
    bbsVectorSign P n d r (encSKPayloadWord sk) msgWord = pure [] := by
  rcases sk with ⟨⟨g₀W, h₀W, hWs⟩, xNat⟩
  dsimp only [bbsVectorSign]
  rw [skPayloadDecoder.decode_enc]
  cases natListDecoder.decode msgWord with
  | none => rfl
  | some mNats =>
    dsimp only at hbad ⊢
    have hfalse : (P.isElem₀ (d, g₀W) && (g₀W != P.G₀.encode d 0) &&
        P.isElem₀ (d, h₀W) && (h₀W != P.G₀.encode d 0) &&
        (hWs.length == r) && hWs.all (fun w => P.isElem₀ (d, w) && (w != P.G₀.encode d 0)) &&
        decide (0 < xNat) && decide (xNat < P.G₀.order d) &&
        (mNats.length == r) && mNats.all (· < P.G₀.order d)) = false := by
      refine Bool.eq_false_iff.mpr fun hok => ?_
      simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, List.all_eq_true] at hok
      rcases hbad with rfl | hxGe | hg0 | hh0 | hmem0
      · exact Nat.lt_irrefl 0 hok.1.1.1.2
      · exact Nat.not_lt_of_ge hxGe hok.1.1.2
      · exact hok.1.1.1.1.1.1.1.1.2 hg0
      · exact hok.1.1.1.1.1.1.2 hh0
      · exact (hok.1.1.1.1.2 _ hmem0).2 rfl
    rw [hfalse]
    rfl

/-- Support characterization for `bbsVectorSign` on valid non-identity secret keys: every emitted
signature encodes `signVal params x m e s` with `x + e ≠ 0`, nonzero blinding `s ≠ 0`, and (for
every odd prime `q > 2`) `x + e ≠ 1` (`e ≠ 1 - x`). -/
theorem bbsVectorSign_mem_support (P : DecodablePairingGroupFamily) (n : ℕ)
    (d : P.G₀.Desc) (r : ℕ) (g₀ h₀ : P.G₀.Carrier d) (h : Fin r → P.G₀.Carrier d)
    (x : ZMod (P.G₀.order d)) (hg₀ : g₀ ≠ 0) (hh₀ : h₀ ≠ 0) (hh : ∀ i, h i ≠ 0)
    (hx : x ≠ 0) (m : Fin r → ZMod (P.G₀.order d)) {sigWord : List Bool}
    (hsig : sigWord ∈ (ProbComp.eval (bbsVectorSign P n d r
      (encSKPayloadWord ⟨⟨P.G₀.encode d g₀, P.G₀.encode d h₀,
        List.ofFn fun i => P.G₀.encode d (h i)⟩, x.val⟩)
      (encodeMsgVector m))).support) :
    ∃ e s : ZMod (P.G₀.order d),
      x + e ≠ 0 ∧ s ≠ 0 ∧ (2 < P.G₀.order d → x + e ≠ 1) ∧
      sigWord = encSigPayloadWord
        ⟨P.G₀.encode d (signVal (toBBSParams P.toPairingGroupFamily d r g₀ h₀ h) x m e s).A,
          e.val, s.val⟩ := by
  have hprime : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  let q := P.G₀.order d
  rw [bbsVectorSign_eval_eq P n d r g₀ h₀ h x hg₀ hh₀ hh hx m] at hsig
  simp only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hsig
  rcases hsig with ⟨_, ⟨tNat, ht, rfl⟩, sNat, hs, rfl⟩
  obtain ⟨_, htLt, ht2⟩ := bbsSampleSignDenom_mem_support P.toPairingGroupFamily n d ht
  have hsNe : (sNat : ZMod q) ≠ 0 := P.G₀.natCast_ne_zero_of_mem_sampleNonzeroExp n d hs
  have hxeEq : x + ((tNat : ZMod q) - x) = (tNat : ZMod q) := add_sub_cancel _ _
  have htNe0 : (tNat : ZMod q) ≠ 0 :=
    bbsSampleSignDenom_natCast_ne_zero P.toPairingGroupFamily n d ht
  have htNe1 : 2 < q → (tNat : ZMod q) ≠ 1 := fun hgt h1 => by
    have hv := congrArg ZMod.val h1
    rw [ZMod.val_natCast_of_lt htLt, ZMod.val_one] at hv
    have := ht2 hgt
    omega
  exact ⟨(tNat : ZMod q) - x, (sNat : ZMod q), by rwa [hxeEq], hsNe,
    fun hgt => by rw [hxeEq]; exact htNe1 hgt, rfl⟩

/-- Completeness of word-level BBS+ signatures: every signature in the support of `bbsVectorSign`
for a key pair in the support of `bbsVectorKeyGen` passes `bbsVectorVerify`. -/
theorem bbsVectorVerify_sign (P : BiDecodablePairingGroupFamily) (n : ℕ) (d : P.G₀.Desc) (r : ℕ)
    {pkWord skWord : List Bool}
    (hkeys : (pkWord, skWord) ∈
      (ProbComp.eval (bbsVectorKeyGen P.toDecodablePairingGroupFamily d r n)).support)
    (m : Fin r → ZMod (P.G₀.order d)) {sigWord : List Bool}
    (hsig : sigWord ∈
      (ProbComp.eval (bbsVectorSign P.toDecodablePairingGroupFamily n d r skWord
        (encodeMsgVector m))).support) :
    bbsVectorVerify P d r pkWord (encodeMsgVector m) sigWord = true := by
  have hprime : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  obtain ⟨g₀, h₀, h, x, hg₀, hh₀, hh, hx, rfl, rfl⟩ :=
    bbsVectorKeyGen_mem_support P.toDecodablePairingGroupFamily d r n hkeys
  have hpk0 : x • P.G₁.generator d ≠ 0 := fun h0 =>
    hx (P.G₁.toFamily.smul_generator_injective d (by simpa only [zero_smul] using h0))
  obtain ⟨e, s, hxe, -, -, rfl⟩ :=
    bbsVectorSign_mem_support P.toDecodablePairingGroupFamily n d r g₀ h₀ h x hg₀ hh₀ hh hx m hsig
  exact (bbsVectorVerify_encode_iff P d r g₀ h₀ h (x • P.G₁.generator d) m
    (signVal (toBBSParams P.toPairingGroupFamily d r g₀ h₀ h) x m e s)).mpr
    ⟨hg₀, hh₀, hh, hpk0,
      verify_signVal (toBBSParams P.toPairingGroupFamily d r g₀ h₀ h) x m e s hxe⟩

section ConcreteChecks

-- Positive witness: every key pair in `bbsVectorKeyGen` support has non-identity `G₀` bases and
-- nonzero secret key, and every signature in `bbsVectorSign` support verifies, carries nonzero
-- blinding `s ≠ 0`, and (for odd prime order `2 < q`) avoids `e = 1 - x` (`A ≠ msgCommit`
-- whenever `msgCommit ≠ 0`).
private example (P : BiDecodablePairingGroupFamily) (n : ℕ) (d : P.G₀.Desc) (r : ℕ)
    (hgt : 2 < P.G₀.order d) {pkWord skWord : List Bool}
    (hkeys : (pkWord, skWord) ∈
      (ProbComp.eval (bbsVectorKeyGen P.toDecodablePairingGroupFamily d r n)).support)
    (m : Fin r → ZMod (P.G₀.order d)) {sigWord : List Bool}
    (hsig : sigWord ∈
      (ProbComp.eval (bbsVectorSign P.toDecodablePairingGroupFamily n d r skWord
        (encodeMsgVector m))).support) :
    bbsVectorVerify P d r pkWord (encodeMsgVector m) sigWord = true ∧
      (∃ (pk : PKPayloadWord) (g₀ h₀ : P.G₀.Carrier d) (h : Fin r → P.G₀.Carrier d),
        pkWord = encPKPayloadWord pk ∧
          pk.triple = ⟨P.G₀.encode d g₀, P.G₀.encode d h₀,
            List.ofFn fun i => P.G₀.encode d (h i)⟩ ∧
          g₀ ≠ 0 ∧ h₀ ≠ 0 ∧ ∀ i, h i ≠ 0) ∧
      ∀ aWord eNat sNat,
        sigWord = encSigPayloadWord ⟨aWord, eNat, sNat⟩ →
        sNat ≠ 0 ∧
          ((eNat : ZMod (P.G₀.order d)) +
            (((skPayloadDecoder.decode skWord).elim 0 SKPayloadWord.xNat : ℕ) :
              ZMod (P.G₀.order d))) ≠ 1 := by
  have hv := bbsVectorVerify_sign P n d r hkeys m hsig
  refine ⟨hv, bbsVectorVerify_bases_valid P d r pkWord (encodeMsgVector m) sigWord hv, ?_⟩
  obtain ⟨g₀, h₀, h, x, hg₀, hh₀, hh, hx, -, rfl⟩ :=
    bbsVectorKeyGen_mem_support P.toDecodablePairingGroupFamily d r n hkeys
  obtain ⟨e, s, -, hs0, hne1, hsigEq⟩ :=
    bbsVectorSign_mem_support P.toDecodablePairingGroupFamily n d r g₀ h₀ h x hg₀ hh₀ hh hx m hsig
  intro aWord eNat sNat hEq
  rcases SigPayloadWord.mk.inj (encSigPayloadWord.injective (hEq.symm.trans hsigEq)) with
    ⟨-, rfl, rfl⟩
  rw [skPayloadDecoder.decode_enc]
  simp only [Option.elim_some, ZMod.natCast_zmod_val]
  exact ⟨fun h0 => hs0 ((ZMod.val_eq_zero s).mp h0), by rw [add_comm]; exact hne1 hgt⟩

-- Negative/boundary witnesses (refuting zero-base forgeries, key-leaking exponent clamping, and
-- zero-key/zero-base signing):
-- (1) zero-base triples never lie in `bbsVectorKeyGen` support and are unconditionally rejected
--     by `bbsVectorVerify`;
-- (2) `bbsVectorSign` returns `pure []` on `xNat = 0`, `xNat ≥ q`, or any zero base, and for
--     `2 < q` never emits `eNat = (1 - x).val` or `sNat = 0`.
private example (P : BiDecodablePairingGroupFamily) (n : ℕ) (d : P.G₀.Desc) (r : ℕ)
    (hgt : 2 < P.G₀.order d) (g₀ h₀ : P.G₀.Carrier d) (h : Fin r → P.G₀.Carrier d)
    (pk : P.G₁.Carrier d) (m : Fin r → ZMod (P.G₀.order d))
    (sig : Sig (P.G₀.Carrier d) (P.G₀.order d)) (skWord msgWord : List Bool)
    (x : ZMod (P.G₀.order d)) (hx : x ≠ 0) (aWord : List Bool) (sNat : ℕ) :
    let zero₀ := P.G₀.encode d 0
    let zeroTriple : GroupTripleWord := ⟨zero₀, zero₀, List.replicate r zero₀⟩
    let pkZeroG₀ := encPKPayloadWord ⟨⟨zero₀, P.G₀.encode d h₀,
      List.ofFn fun i => P.G₀.encode d (h i)⟩, P.G₁.encode d pk⟩
    let pkZeroH₀ := encPKPayloadWord ⟨⟨P.G₀.encode d g₀, zero₀,
      List.ofFn fun i => P.G₀.encode d (h i)⟩, P.G₁.encode d pk⟩
    let validTriple : GroupTripleWord :=
      ⟨P.G₀.encode d g₀, P.G₀.encode d h₀, List.ofFn fun i => P.G₀.encode d (h i)⟩
    let sigWord := encSigPayloadWord ⟨P.G₀.encode d sig.A, sig.e.val, sig.s.val⟩
    (encPKPayloadWord ⟨zeroTriple, P.G₁.encode d pk⟩, skWord) ∉
        (ProbComp.eval (bbsVectorKeyGen P.toDecodablePairingGroupFamily d r n)).support ∧
      bbsVectorVerify P d r pkZeroG₀ (encodeMsgVector m) sigWord = false ∧
      bbsVectorVerify P d r pkZeroH₀ (encodeMsgVector m) sigWord = false ∧
      (∀ i : Fin r, h i = 0 →
        bbsVectorVerify P d r (encPKPayloadWord ⟨validTriple, P.G₁.encode d pk⟩)
          (encodeMsgVector m) sigWord = false) ∧
      bbsVectorSign P.toDecodablePairingGroupFamily n d r
        (encSKPayloadWord ⟨validTriple, 0⟩) msgWord = pure [] ∧
      bbsVectorSign P.toDecodablePairingGroupFamily n d r
        (encSKPayloadWord ⟨zeroTriple, x.val⟩) msgWord = pure [] ∧
      (g₀ ≠ 0 → h₀ ≠ 0 → (∀ i, h i ≠ 0) →
        encSigPayloadWord ⟨aWord, (1 - x).val, sNat⟩ ∉
          (ProbComp.eval (bbsVectorSign P.toDecodablePairingGroupFamily n d r
            (encSKPayloadWord ⟨validTriple, x.val⟩) (encodeMsgVector m))).support) := by
  have : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  intro zero₀ zeroTriple pkZeroG₀ pkZeroH₀ validTriple sigWord
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hmem
    obtain ⟨g₀', _, _, _, hg₀', _, _, _, hpkEq, _⟩ :=
      bbsVectorKeyGen_mem_support P.toDecodablePairingGroupFamily d r n hmem
    have hEq := (GroupTripleWord.mk.inj (PKPayloadWord.mk.inj
      (encPKPayloadWord.injective hpkEq)).1).1
    exact hg₀' (P.G₀.encode_injective d hEq.symm)
  · exact Bool.eq_false_iff.mpr fun ht =>
      ((bbsVectorVerify_encode_iff P d r 0 h₀ h pk m sig).mp ht).1 rfl
  · exact Bool.eq_false_iff.mpr fun ht =>
      ((bbsVectorVerify_encode_iff P d r g₀ 0 h pk m sig).mp ht).2.1 rfl
  · intro i hi
    exact Bool.eq_false_iff.mpr fun ht =>
      ((bbsVectorVerify_encode_iff P d r g₀ h₀ h pk m sig).mp ht).2.2.1 i hi
  · exact bbsVectorSign_eq_pure_nil_of_invalid P.toDecodablePairingGroupFamily n d r _ msgWord
      (Or.inl rfl)
  · exact bbsVectorSign_eq_pure_nil_of_invalid P.toDecodablePairingGroupFamily n d r _ msgWord
      (Or.inr (Or.inr (Or.inl rfl)))
  · intro hg₀ hh₀ hh hmem
    obtain ⟨e, _, _, _, hne1, hEq⟩ := bbsVectorSign_mem_support P.toDecodablePairingGroupFamily
      n d r g₀ h₀ h x hg₀ hh₀ hh hx m hmem
    have heVal := (SigPayloadWord.mk.inj (encSigPayloadWord.injective hEq)).2.1
    have heEq : 1 - x = e := ZMod.val_injective (P.G₀.order d) heVal
    exact hne1 hgt (by rw [← heEq, add_sub_cancel])

end ConcreteChecks

end Cslib.Crypto.BBSPlusSig
