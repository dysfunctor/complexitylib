/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.ProxySignature.ForkPass
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.RealExpect
import CslibFrontier.Probability.PMF.SupportTsum
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.Uniform.DyadicSum
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Algebra.Order.Chebyshev

/-!
# Warrant-Based Proxy Signature Security under Discrete Logarithm in the ROM

This module proves asymptotic single-honest-proxy malicious-proxy warrant EUF-CMA security
(`Cslib.Crypto.PrimeOrderGroupFamily.DiscreteLog.warrantEufCma_proxyNativeROMScheme`)
for the word-level Kim–Park–Won (ICICS 1997) Schnorr proxy signature scheme
(`Cslib.Crypto.DecodablePrimeOrderGroupFamily.proxyWarrantNativeROMScheme`) in the random oracle
model under the discrete logarithm assumption (`Cslib.Crypto.PrimeOrderGroupFamily.DiscreteLog`) for
fixed honestly generated `(pkO, pkP)` and deterministic group setups `PMF.pure (description n)`.

## Reduction architecture

Building on the typed random-oracle bridge `typedProxyWarrantEufCmaGame_le_sampled` and the
poly-time replay wrapper `proxyForkPass` from `ProxySignature.ForkPass`, a winning forgery reveals
valid random-oracle query indices `iW` (for `H_w(w, pkP, K)`) and `iM` (for `H_m(w, K, msg, R)`).
The reduction partitions winning executions by query order:

1. **Zero `H_m` challenge (`E₀`):** `eM = 0` at some answer slot, bounded by `Q / 2 ^ m`.
2. **`H_m` before `H_w` (`E₁`):** `iM < iW` and `eM ≠ 0`. Guessing `gM = iM` and applying one-step
   forking (`OracleComp.le_add_sqrt_fork`) at `iW` fixes `(w, K, msg, R, eM)` while obtaining
   distinct `cW₁ ≠ cW₂`, yielding `xO = (s₁ - s₂) / (eM * (cW₁ - cW₂))`.
3. **`H_w` before `H_m` (`E₂`):** `iW < iM`. Guessing `gW = iW`, isolating the post-`gW` oracle
   via `patchHandler`, and combining inner query-index forking (`OracleComp.le_add_sqrt_fork`) with
   outer challenge rewinding (`Probability.Rewinding.le_inv_add_sqrt_twice`) at `t₁ ≠ t₂` yields
   two extracted proxy secrets `z₁, z₂` sharing `(w, K)` (`OracleComp.take_runWithAnswers`), from
   which `xO = (z₁ - z₂) / (cW₁ - cW₂)` is recovered.

## Main definitions

* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.proxyForkingAdversary`: the certified strict-PPT
  two-order forking discrete-log adversary.

## Main results

* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.isPPTOn_proxyForkingAdversary`: strict-PPT
  certificate for `proxyForkingAdversary`.
* `DecodablePrimeOrderGroupFamily.succProbability_wordProxyWarrantEufCmaGame_of_closeTo`:
  conditional saved-coin helper at fixed `(n, d)` and replay parameters.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.succProbability_wordProxyWarrantEufCmaGame_le`:
  concrete quantitative EUF-CMA advantage bound in terms of `discreteLogGame` and `2 ^ (-m)`.
* `Cslib.Crypto.PrimeOrderGroupFamily.DiscreteLog.warrantEufCma_proxyNativeROMScheme`:
  asymptotic EUF-CMA security under `PrimeOrderGroupFamily.DiscreteLog`.

## Scope

This covers single-honest-proxy existential unforgeability under chosen-message attacks
(`ProxyWarrantEUFCMA`) for fixed honestly generated `(pkO, pkP)` against an adversary holding the
proxy signer's secret key `xP` in the random oracle model (without rogue-key/multi-proxy `pkP`
choice, and for deterministic `PMF.pure (description n)` setups), following
Mambo–Usuda–Okamoto (ACM CCS 1996), Kim–Park–Won (ICICS 1997), and
Boldyreva–Palacio–Warinschi (ACM CCS 2003 / J. Cryptology 2012); see [PointchevalStern2000],
[BellareNeven2006], and [Schnorr1991] for the forking-lemma techniques. Non-repudiation / proxy
protection for the original signer (`not_proxyProtected_kpw97`) is disproved in
`ProxySignature.Scheme`.

## References

* [BellareNeven2006]
* [PointchevalStern2000]
* [Schnorr1991]
-/

public section

namespace Cslib.Crypto

open scoped NNReal ENNReal
open Cslib.Crypto.ProxySignature Cslib.Crypto.PrimeOrderGroupFamily Cslib.Probability
open Cslib.Crypto.Protocols.ROMSignature Turing.MultiTapeTM

namespace DecodablePrimeOrderGroupFamily

variable (F : DecodablePrimeOrderGroupFamily)

/-! ### Bit-string arithmetic and discrete-log extraction algebra -/

private theorem ofBits_listOfFn_injective {m : ℕ} :
    Function.Injective (fun c : BitString m => ofBits (List.ofFn c)) :=
  fun _ _ h => List.ofFn_injective (ofBits_injective_of_length_eq (by simp) h)

private theorem ofBits_listOfFn_lt {m : ℕ} (c : BitString m) :
    ofBits (List.ofFn c) < 2 ^ m := by
  simpa only [List.length_ofFn] using ofBits_lt_two_pow (List.ofFn c)

private theorem zmod_ofBits_ne {d : F.Desc} {m : ℕ} (hm : 2 ^ m ≤ F.order d)
    {a b : BitString m} (hab : a ≠ b) :
    (ofBits (List.ofFn a) : ZMod (F.order d)) ≠ ofBits (List.ofFn b) := by
  intro heq
  have ha : ofBits (List.ofFn a) < F.order d := (ofBits_listOfFn_lt a).trans_le hm
  have hb : ofBits (List.ofFn b) < F.order d := (ofBits_listOfFn_lt b).trans_le hm
  have hval := congrArg ZMod.val heq
  rw [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at hval
  exact hab (ofBits_listOfFn_injective hval)

private theorem ofBits_listOfFn_false (m : ℕ) :
    ofBits (List.ofFn (fun _ : Fin m => false)) = 0 := by
  induction m with
  | zero => simp [ofBits]
  | succ k ih =>
    rw [List.ofFn_succ, ofBits, List.foldr_cons, Nat.bit_false]
    exact Nat.mul_eq_zero.2 (Or.inr ih)

private theorem zmod_ofBits_ne_zero {d : F.Desc} {m : ℕ} (hm : 2 ^ m ≤ F.order d)
    {e : BitString m} (he : e ≠ fun _ => false) :
    (ofBits (List.ofFn e) : ZMod (F.order d)) ≠ 0 := by
  simpa only [ofBits_listOfFn_false m, Nat.cast_zero] using F.zmod_ofBits_ne hm he

private theorem extractNat_smul_eq (d : F.Desc) {c₁ c₂ s₁ s₂ : List Bool} {x : F.Carrier d}
    (hne : (ofBits c₁ : ZMod (F.order d)) ≠ ofBits c₂)
    (hdiff : ((ofBits s₁ : ZMod (F.order d)) - ofBits s₂) • F.generator d =
      ((ofBits c₁ : ZMod (F.order d)) - ofBits c₂) • x) :
    (ofBits (F.proxyExtractOriginalSk d c₁ s₁ c₂ s₂) : ZMod (F.order d)) • F.generator d = x := by
  have : Fact (Nat.Prime (F.order d)) := ⟨F.prime_order d⟩
  have hcast : ((ofBits (F.proxyExtractOriginalSk d c₁ s₁ c₂ s₂) : ℕ) : ZMod (F.order d)) =
      ((ofBits c₁ : ZMod (F.order d)) - ofBits c₂)⁻¹ *
        ((ofBits s₁ : ZMod (F.order d)) - ofBits s₂) := by
    simp only [proxyExtractOriginalSk, ofBits_bits]
    exact extractNat_cast hne
  rw [hcast, mul_smul, hdiff, ← mul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hne), one_smul]

private theorem extractE1_smul_eq (d : F.Desc) {m : ℕ} (hm : 2 ^ m ≤ F.order d)
    {uO uP : F.Carrier d} {w kWord rWord s₁ s₂ : List Bool}
    {cW₁ cW₂ eM : BitString m} (hcW : cW₁ ≠ cW₂) (heM : eM ≠ fun _ => false)
    (h₁ : F.proxyVerifyWord (d, F.encode d uO, F.encode d uP,
      ⟨w, kWord, rWord, s₁⟩, List.ofFn cW₁, List.ofFn eM) = true)
    (h₂ : F.proxyVerifyWord (d, F.encode d uO, F.encode d uP,
      ⟨w, kWord, rWord, s₂⟩, List.ofFn cW₂, List.ofFn eM) = true) :
    (ofBits (F.proxyExtractOriginalSk d
      (ofBits (List.ofFn eM) * ofBits (List.ofFn cW₁)).bits s₁
      (ofBits (List.ofFn eM) * ofBits (List.ofFn cW₂)).bits s₂) :
      ZMod (F.order d)) • F.generator d = uO := by
  rcases (F.proxyVerifyWord_encode d uO uP _ _ _).1 h₁ with ⟨K₁, R₁, hK₁, hR₁, hs₁⟩
  rcases (F.proxyVerifyWord_encode d uO uP _ _ _).1 h₂ with ⟨K₂, R₂, hK₂, hR₂, hs₂⟩
  have hK : K₁ = K₂ := F.encode_injective d (hK₁.symm.trans hK₂)
  have hR : R₁ = R₂ := F.encode_injective d (hR₁.symm.trans hR₂)
  subst hK; subst hR
  have heZ : (ofBits (List.ofFn eM) : ZMod (F.order d)) ≠ 0 := F.zmod_ofBits_ne_zero hm heM
  have hne : ((ofBits (List.ofFn eM) * ofBits (List.ofFn cW₁) : ℕ) : ZMod (F.order d)) ≠
      ((ofBits (List.ofFn eM) * ofBits (List.ofFn cW₂) : ℕ) : ZMod (F.order d)) := by
    simpa only [Nat.cast_mul] using fun h => F.zmod_ofBits_ne hm hcW (mul_left_cancel₀ heZ h)
  refine F.extractNat_smul_eq d (by simpa only [ofBits_bits] using hne) ?_
  rw [sub_smul, hs₁, hs₂]
  simp only [ofBits_bits, Nat.cast_mul, smul_add, sub_smul, mul_smul]
  abel

private theorem extractInner_smul_eq (d : F.Desc) {m : ℕ} (hm : 2 ^ m ≤ F.order d)
    {uO uP : F.Carrier d} {w kWord rWord s₁ s₂ : List Bool}
    {cW eM₁ eM₂ : BitString m} (heM : eM₁ ≠ eM₂)
    (h₁ : F.proxyVerifyWord (d, F.encode d uO, F.encode d uP,
      ⟨w, kWord, rWord, s₁⟩, List.ofFn cW, List.ofFn eM₁) = true)
    (h₂ : F.proxyVerifyWord (d, F.encode d uO, F.encode d uP,
      ⟨w, kWord, rWord, s₂⟩, List.ofFn cW, List.ofFn eM₂) = true) :
    ∃ K : F.Carrier d, F.encode d K = kWord ∧
      (ofBits (F.proxyExtractOriginalSk d (List.ofFn eM₁) s₁ (List.ofFn eM₂) s₂) :
        ZMod (F.order d)) • F.generator d =
        K + (ofBits (List.ofFn cW) : ZMod (F.order d)) • uO + uP := by
  rcases (F.proxyVerifyWord_encode d uO uP _ _ _).1 h₁ with ⟨K₁, R₁, hK₁, hR₁, hs₁⟩
  rcases (F.proxyVerifyWord_encode d uO uP _ _ _).1 h₂ with ⟨K₂, R₂, hK₂, hR₂, hs₂⟩
  have hK : K₁ = K₂ := F.encode_injective d (hK₁.symm.trans hK₂)
  have hR : R₁ = R₂ := F.encode_injective d (hR₁.symm.trans hR₂)
  subst hK; subst hR
  refine ⟨K₁, hK₁.symm, F.extractNat_smul_eq d (F.zmod_ofBits_ne hm heM) ?_⟩
  rw [sub_smul, hs₁, hs₂, sub_smul]; abel

private theorem extractE2_smul_eq (d : F.Desc) {m : ℕ} (hm : 2 ^ m ≤ F.order d)
    {K uO uP : F.Carrier d} {z₁ z₂ : List Bool} {cW₁ cW₂ : BitString m} (hcW : cW₁ ≠ cW₂)
    (h₁ : (ofBits z₁ : ZMod (F.order d)) • F.generator d =
      K + (ofBits (List.ofFn cW₁) : ZMod (F.order d)) • uO + uP)
    (h₂ : (ofBits z₂ : ZMod (F.order d)) • F.generator d =
      K + (ofBits (List.ofFn cW₂) : ZMod (F.order d)) • uO + uP) :
    (ofBits (F.proxyExtractOriginalSk d (List.ofFn cW₁) z₁ (List.ofFn cW₂) z₂) :
      ZMod (F.order d)) • F.generator d = uO := by
  refine F.extractNat_smul_eq d (F.zmod_ofBits_ne hm hcW) ?_
  rw [sub_smul, h₁, h₂, sub_smul]; abel

/-! ### Answer-tape patching and `patchHandler` for two-order rewinding -/

private def patchAnswers {H : Type} {q : ℕ} (gW : Fin q) (pre : Fin q → H) (t : H)
    (r : Fin q → H) : Fin q → H :=
  fun i => if i.val < gW.val then pre i
    else if i.val = gW.val then t else r ⟨i.val - (gW.val + 1), by omega⟩

private def shiftFinEquiv {H : Type} {q : ℕ} (gW : Fin q) :
    (Fin q → H) ≃ (Fin q → H) where
  toFun r i := r (i - ⟨(gW.val + 1) % q, Nat.mod_lt _ (Fin.pos gW)⟩)
  invFun r i := r (i + ⟨(gW.val + 1) % q, Nat.mod_lt _ (Fin.pos gW)⟩)
  left_inv r := by
    cases q with
    | zero => exact gW.elim0
    | succ q' => exact funext fun i => congrArg r (add_sub_cancel_right i _)
  right_inv r := by
    cases q with
    | zero => exact gW.elim0
    | succ q' => exact funext fun i => congrArg r (sub_add_cancel i _)

private theorem shiftFinEquiv_apply_of_lt {H : Type} {q : ℕ} (gW i : Fin q) (hi : gW.val < i.val)
    (r : Fin q → H) :
    shiftFinEquiv gW r i = r ⟨i.val - (gW.val + 1), by omega⟩ := by
  have hlt : gW.val + 1 < q := by omega
  have hsub : (i - ⟨(gW.val + 1) % q, Nat.mod_lt _ (Fin.pos gW)⟩).val =
      i.val - (gW.val + 1) := by
    have hle : (⟨(gW.val + 1) % q, Nat.mod_lt _ (Fin.pos gW)⟩ : Fin q).val ≤ i.val := by
      simp only [Nat.mod_eq_of_lt hlt]; omega
    rw [Fin.coe_sub_iff_le.2 hle]
    simp [Nat.mod_eq_of_lt hlt]
  exact congrArg r (Fin.ext hsub)

private def pairPatchEquiv {H : Type} {q : ℕ} (gW : Fin q) :
    ((Fin q → H) × H × (Fin q → H)) ≃ ((Fin q → H) × H × (Fin q → H)) where
  toFun x :=
    (fun i => if i.val < gW.val then x.1 i else if i.val = gW.val then x.2.1 else x.2.2 i,
     x.2.2 gW, fun i => if i.val < gW.val then x.2.2 i else x.1 i)
  invFun y := (fun i => if i.val < gW.val then y.1 i else y.2.2 i, y.1 gW,
    fun i => if i = gW then y.2.1 else if i.val < gW.val then y.2.2 i else y.1 i)
  left_inv x := by
    rcases x with ⟨pre, t, r⟩
    refine Prod.ext (funext fun i => ?_) (Prod.ext ?_ (funext fun i => ?_))
    · by_cases h1 : i.val < gW.val <;> simp [h1]
    · simp
    · by_cases h1 : i = gW
      · subst h1; simp
      · have hne : i.val ≠ gW.val := fun h => h1 (Fin.ext h)
        by_cases h2 : i.val < gW.val <;> simp [h1, h2, hne]
  right_inv y := by
    rcases y with ⟨h, t', rem⟩
    refine Prod.ext (funext fun i => ?_) (Prod.ext ?_ (funext fun i => ?_))
    · by_cases h1 : i.val < gW.val
      · have hne : i ≠ gW := fun heq => by rw [heq] at h1; exact Nat.lt_irrefl _ h1
        simp [h1]
      · by_cases h2 : i.val = gW.val
        · have heq : i = gW := Fin.ext h2
          subst heq; simp
        · have hne : i ≠ gW := fun heq => h2 (congrArg Fin.val heq)
          simp [h1, h2, hne]
    · simp
    · by_cases h1 : i.val < gW.val
      · have hne : i ≠ gW := fun heq => by rw [heq] at h1; exact Nat.lt_irrefl _ h1
        simp [h1, hne]
      · simp [h1]

private theorem uniform_patchAnswers_bind {H : Type} [Fintype H] [Nonempty H] {q : ℕ}
    (gW : Fin q) {β : Type} (f : (Fin q → H) → PMF β) :
    (PMF.uniformOfFintype (Fin q → H)).bind f =
      (PMF.uniformOfFintype (Fin q → H)).bind fun pre =>
        (PMF.uniformOfFintype H).bind fun t =>
          (PMF.uniformOfFintype (Fin q → H)).bind fun r =>
            f (patchAnswers gW pre t r) := by
  let e : ((Fin q → H) × H × (Fin q → H)) ≃ ((Fin q → H) × H × (Fin q → H)) :=
    (Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr (Equiv.refl _) (shiftFinEquiv gW))).trans
      (pairPatchEquiv gW)
  calc (PMF.uniformOfFintype (Fin q → H)).bind f
      = (PMF.map Prod.fst (PMF.map e
          (PMF.uniformOfFintype ((Fin q → H) × H × (Fin q → H))))).bind f := by
          rw [PMF.uniformOfFintype_map_equiv e, PMF.uniformOfFintype_prod_map_fst]
    _ = ((PMF.uniformOfFintype ((Fin q → H) × H × (Fin q → H))).map fun x => (e x).1).bind f := by
          rw [PMF.map_comp]; rfl
    _ = _ := by
          rw [← PMF.uniformOfFintype_prod, PMF.bind_map, PMF.bind_bind]
          refine congrArg _ (funext fun pre => ?_)
          rw [← PMF.uniformOfFintype_prod]
          simp only [pmf_norm, Function.comp_def]
          refine congrArg _ (funext fun t => congrArg _ (funext fun r => ?_))
          refine congrArg f (funext fun i => ?_)
          simp only [e, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_apply,
            Equiv.refl_apply, pairPatchEquiv, Equiv.coe_fn_mk, patchAnswers]
          split_ifs with h1 h2
          · rfl
          · rfl
          · exact shiftFinEquiv_apply_of_lt gW i (by omega) r

private def patchHandler {H : Type} (gW : ℕ) (pre : List H) (t default : H) :
    (q : List Bool) → StateT ℕ (OracleComp fun _ : List Bool => H) H
  | pt => fun idx =>
    if idx < gW then pure (pre.getD idx default, idx + 1)
    else if idx = gW then pure (t, idx + 1)
    else (fun c => (c, idx + 1)) <$> OracleComp.query pt

private def spliceTail {H : Type} (gW idx : ℕ) (pre : List H) (t : H) (rem : List H) : List H :=
  (if idx < gW then (pre.take gW).drop idx else []) ++ (if idx ≤ gW then [t] else []) ++ rem

private theorem spliceTail_cons_lt {H : Type} {gW idx : ℕ} (h : idx < gW) (pre : List H)
    (hgW : gW ≤ pre.length) (t default : H) (rem : List H) :
    spliceTail gW idx pre t rem = pre.getD idx default :: spliceTail gW (idx + 1) pre t rem := by
  have hlt : idx < (pre.take gW).length := by simp; omega
  have hget : (pre.take gW)[idx] = pre.getD idx default := by
    simp [List.getElem_take, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega : idx < pre.length)]
  have hdrop : (pre.take gW).drop idx = pre.getD idx default :: (pre.take gW).drop (idx + 1) := by
    rw [← hget, ← List.getElem_cons_drop hlt]
  have hle : idx ≤ gW := h.le
  by_cases hsucc : idx + 1 < gW
  · have hles : idx + 1 ≤ gW := hsucc.le
    simp [spliceTail, h, hle, hsucc, hles, hdrop]
  · have heq : idx + 1 = gW := by omega
    have hles : idx + 1 ≤ gW := heq.le
    have hdrop0 : (pre.take gW).drop (idx + 1) = [] := by
      rw [List.drop_eq_nil_iff]; simp; omega
    simp [spliceTail, h, hle, hsucc, hles, hdrop, hdrop0]

private theorem isQueryBounded_patch {H α : Type} (gW : ℕ) (pre : List H) (t default : H)
    {prog : OracleComp (fun _ : List Bool => H) α} {q : ℕ} (hq : prog.IsQueryBounded q) :
    ((OracleComp.interpret (patchHandler gW pre t default) prog).run 0).IsQueryBounded q := by
  have hhandler : ∀ (pt : List Bool) (idx : ℕ),
      (patchHandler gW pre t default pt idx).IsQueryBounded 1 := by
    intro pt idx
    dsimp only [patchHandler]
    split_ifs
    · exact OracleComp.IsCostBounded.pure _ 1
    · exact OracleComp.IsCostBounded.pure _ 1
    · exact (OracleComp.IsCostBounded.liftBind pt _ 0 fun _ => .pure _ 0).mono (by decide)
  exact (hq.run_interpret hhandler 0).mono (by simp)

private theorem spliceTail_gt {H : Type} {gW idx : ℕ} (hgt : gW < idx) (pre rem : List H)
    (t : H) : spliceTail gW idx pre t rem = rem := by
  unfold spliceTail
  simp only [Nat.not_lt_of_gt hgt, Nat.not_le_of_gt hgt, ↓reduceIte, List.nil_append]

private theorem runWithAnswers_patchHandler {H α : Type} (gW : ℕ) (pre : List H)
    (hgW : gW ≤ pre.length) (t default : H)
    {prog : OracleComp (fun _ : List Bool => H) α} {q : ℕ} (hq : prog.IsQueryBounded q) :
    ∀ (idx : ℕ) (rem : List H),
      (OracleComp.runWithAnswers default
        ((OracleComp.interpret (patchHandler gW pre t default) prog).run idx) rem).1.1 =
        (OracleComp.runWithAnswers default prog (spliceTail gW idx pre t rem)).1 ∧
      (OracleComp.runWithAnswers default
        ((OracleComp.interpret (patchHandler gW pre t default) prog).run idx) rem).2 =
        ((OracleComp.runWithAnswers default prog (spliceTail gW idx pre t rem)).2).drop
          (gW + 1 - idx) := by
  induction hq with
  | pure a n =>
    intro idx rem
    rw [OracleComp.interpret_pure, StateT.run_pure, OracleComp.runWithAnswers_pure,
      OracleComp.runWithAnswers_pure]
    exact ⟨rfl, by simp⟩
  | liftBind pt cont n _ ih =>
    intro idx rem
    rw [OracleComp.interpret_bind, OracleComp.interpret_query, StateT.run_bind,
      OracleComp.runWithAnswers_bind]
    by_cases h1 : idx < gW
    · have hst : StateT.run (patchHandler gW pre t default pt) idx =
          pure (pre.getD idx default, idx + 1) := by simp [StateT.run, patchHandler, h1]
      rw [hst, OracleComp.runWithAnswers_pure, List.length_nil, List.drop_zero]
      have hsp := spliceTail_cons_lt h1 pre hgW t default rem
      rcases ih (pre.getD idx default) (idx + 1) rem with ⟨hval, hqs⟩
      refine ⟨by simpa only [OracleComp.runWithAnswers_query_bind, hsp, List.headD_cons,
        List.tail_cons] using hval, ?_⟩
      simp only [OracleComp.runWithAnswers_query_bind, hsp, List.headD_cons, List.tail_cons,
        List.nil_append]
      rw [show gW + 1 - idx = (gW + 1 - (idx + 1)) + 1 by omega, List.drop_succ_cons]
      exact hqs
    · by_cases h2 : idx = gW
      · subst h2
        have hst : StateT.run (patchHandler idx pre t default pt) idx = pure (t, idx + 1) := by
          simp [StateT.run, patchHandler]
        rw [hst, OracleComp.runWithAnswers_pure, List.length_nil, List.drop_zero]
        have hsp : spliceTail idx idx pre t rem = t :: rem := by simp [spliceTail]
        rcases ih t (idx + 1) rem with ⟨hval, hqs⟩
        rw [spliceTail_gt (by omega) pre rem t] at hval hqs
        refine ⟨by simpa only [OracleComp.runWithAnswers_query_bind, hsp, List.headD_cons,
          List.tail_cons] using hval, ?_⟩
        simp only [OracleComp.runWithAnswers_query_bind, hsp, List.headD_cons, List.tail_cons,
          Nat.sub_self, List.nil_append] at hqs ⊢
        rw [show idx + 1 - idx = 1 by omega, List.drop_succ_cons, List.drop_zero]
        exact hqs
      · have hgt : gW < idx := by omega
        have hst : StateT.run (patchHandler gW pre t default pt) idx =
            (fun c => (c, idx + 1)) <$> OracleComp.query pt := by
          simp [StateT.run, patchHandler, h1, h2]
        rw [hst, OracleComp.runWithAnswers_map_query]
        have hsp := spliceTail_gt hgt pre rem t
        rcases ih (rem.headD default) (idx + 1) rem.tail with ⟨hval, hqs⟩
        rw [spliceTail_gt (by omega) pre rem.tail t] at hval hqs
        refine ⟨by simpa only [OracleComp.runWithAnswers_query_bind, hsp, List.length_singleton,
          ← List.drop_one] using hval, ?_⟩
        simp only [OracleComp.runWithAnswers_query_bind, hsp, show gW + 1 - idx = 0 by omega,
          show gW + 1 - (idx + 1) = 0 by omega, List.drop_zero, List.length_singleton,
          ← List.drop_one, List.cons_append, List.nil_append] at hqs ⊢
        exact congrArg (_ :: ·) hqs

private theorem runWithAnswers_eq_of_take {Query H α : Type} (default : H)
    {prog : OracleComp (fun _ : Query => H) α} {q : ℕ} (hq : prog.IsQueryBounded q) :
    ∀ {ans₁ ans₂ : List H}, ans₁.take q = ans₂.take q →
      OracleComp.runWithAnswers default prog ans₁ =
        OracleComp.runWithAnswers default prog ans₂ := by
  induction hq with
  | pure a n =>
    intro _ _ _; simp [OracleComp.runWithAnswers_pure]
  | liftBind pt cont n _ ih =>
    intro ans₁ ans₂ htake
    have h0 : ans₁.headD default = ans₂.headD default := by
      have hget : ans₁[0]? = ans₂[0]? := by
        have h1 : (ans₁.take (n + 1))[0]? = (ans₂.take (n + 1))[0]? := congrArg (·[0]?) htake
        simpa [List.getElem?_take] using h1
      simp only [List.headD_eq_head?_getD, List.head?_eq_getElem?, hget]
    have hdrop : ans₁.tail.take n = ans₂.tail.take n := by
      rw [← List.drop_one, ← List.drop_one]
      simpa only [List.take_drop, Nat.add_comm] using congrArg (List.drop 1) htake
    simp only [OracleComp.runWithAnswers_query_bind, h0]
    exact congrArg (fun r => (r.1, pt :: r.2)) (ih (ans₂.headD default) hdrop)

private theorem patchAnswers_take_eq {H : Type} {q : ℕ} (gW : Fin q) (pre : Fin q → H)
    (t : H) (r : Fin q → H) :
    ((List.ofFn pre).take gW.val ++ t :: List.ofFn r).take q =
      (List.ofFn (patchAnswers gW pre t r)).take q := by
  refine List.ext_getElem ?_ fun i h1 h2 => ?_
  · simp only [List.length_take, List.length_append, List.length_ofFn, List.length_cons,
      Nat.min_eq_left gW.isLt.le]
    omega
  · simp only [List.length_take, List.length_append, List.length_ofFn, List.length_cons,
      Nat.min_eq_left gW.isLt.le] at h1
    have hiq : i < q := (Nat.lt_min.1 h1).1
    simp only [List.getElem_take, List.getElem_ofFn, patchAnswers]
    by_cases hlt : i < gW.val
    · have ht : i < ((List.ofFn pre).take gW.val).length := by
        simp only [List.length_take, List.length_ofFn, Nat.min_eq_left gW.isLt.le]; exact hlt
      rw [List.getElem_append_left ht, List.getElem_take, List.getElem_ofFn]
      simp [hlt]
    · have hge : ((List.ofFn pre).take gW.val).length ≤ i := by
        simp only [List.length_take, List.length_ofFn, Nat.min_eq_left gW.isLt.le]
        exact Nat.le_of_not_lt hlt
      rw [List.getElem_append_right hge]
      have hpre : ((List.ofFn pre).take gW.val).length = gW.val := by
        simp only [List.length_take, List.length_ofFn, Nat.min_eq_left gW.isLt.le]
      by_cases heq : i = gW.val
      · simp [hpre, heq]
      · have hgt : gW.val < i := by omega
        have hidx : i - ((List.ofFn pre).take gW.val).length = (i - (gW.val + 1)) + 1 := by
          rw [hpre]; omega
        simp only [hidx, List.getElem_cons_succ, List.getElem_ofFn, hlt, ↓reduceIte, heq]

/-! ### Certified strict-PPT two-order forking reduction `proxyForkingAdversary` -/

private noncomputable def proxyForkPassWrap {k : ℕ} {Control : Type}
    (machine : Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
    (d : F.Desc) (n : ℕ) (keysWord tape : List Bool)
    (trs : List (List Bool × List Bool × List Bool)) (ans : List (List Bool)) :
    ProbComp ProxyForkOut :=
  F.proxyForkPass machine c e keyC keyD d ⟨n, keysWord, tape, ⟨trs, ans⟩⟩

private abbrev encTriple : (List Bool × List Bool × List Bool) ↪ List Bool :=
  encProd encBits (encProd encBits encBits)

private abbrev encE1In (F : DecodablePrimeOrderGroupFamily) :
    (ℕ × F.Desc × ℕ × List Bool × List Bool × List (List Bool × List Bool × List Bool)) ↪
      List Bool :=
  encProd encUnary (encProd F.encDesc (encProd encUnary
    (encProd encBits (encProd encBits (encList encTriple)))))

private noncomputable def proxyForkE1 {k : ℕ} {Control : Type}
    (machine : Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
    (m : ℕ) (d : F.Desc) (n : ℕ) (keysWord tape : List Bool)
    (trs : List (List Bool × List Bool × List Bool)) : ProbComp (List Bool) := do
  let q := savedCoinBudget c e keyC keyD n + 2
  let ans₁ ← OracleComp.replicate q (BitString.sampleList m)
  let out₁ ← F.proxyForkPassWrap machine c e keyC keyD d n keysWord tape trs ans₁
  let ans₁' ← OracleComp.replicate q (BitString.sampleList m)
  let jW := out₁.tagW - 1
  let out₂ ← F.proxyForkPassWrap machine c e keyC keyD d n keysWord tape trs
    (ans₁.take jW ++ ans₁'.drop jW)
  let n₁ := ofBits out₁.chalM * ofBits out₁.chalW
  let n₂ := ofBits out₂.chalM * ofBits out₂.chalW
  pure (F.proxyExtractOriginalSk d n₁.bits out₁.sigS n₂.bits out₂.sigS)

private theorem isPPTOn_proxyForkE1 {k : ℕ} {Control : Type} [Finite Control]
    (machine : Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ) :
    IsPPTOn (encE1In F) encBits
      (fun x => F.proxyForkE1 machine c e keyC keyD x.1 x.2.1 x.2.2.1
        x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2) := by
  have := @isPPTOn_sampleList
  have := computableInPolyTime_savedCoinBudget c e keyC keyD
  have := F.isPPTOn_proxyForkPass machine c e keyC keyD
  have := @encSchnorrForkBanks_mk_polyTime
  have := @encProxyForkPassInput_mk_polyTime
  realize_ppt [proxyForkE1, proxyForkPassWrap]

private noncomputable def proxyForkInnerBranch {k : ℕ} {Control : Type}
    (machine : Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
    (m : ℕ) (d : F.Desc) (n : ℕ) (keysWord tape : List Bool)
    (trs : List (List Bool × List Bool × List Bool)) (g : ℕ)
    (pre : List (List Bool)) (t : List Bool) : ProbComp (List Bool × List Bool) := do
  let q := savedCoinBudget c e keyC keyD n + 2
  let r ← OracleComp.replicate q (BitString.sampleList m)
  let r' ← OracleComp.replicate q (BitString.sampleList m)
  let ansA := pre.take g ++ t :: r.take (q - (g + 1))
  let outA ← F.proxyForkPassWrap machine c e keyC keyD d n keysWord tape trs ansA
  let j := outA.tagM - (g + 2)
  let ansB := pre.take g ++ t :: (r.take j ++ r'.drop j).take (q - (g + 1))
  let outB ← F.proxyForkPassWrap machine c e keyC keyD d n keysWord tape trs ansB
  pure (outA.chalW, F.proxyExtractOriginalSk d outA.chalM outA.sigS outB.chalM outB.sigS)

private theorem isPPTOn_proxyForkInnerBranch {k : ℕ} {Control : Type} [Finite Control]
    (machine : Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ) :
    IsPPTOn
      (encProd (encE1In F) (encProd encUnary (encProd (encList encBits) encBits)))
      (encProd encBits encBits)
      (fun x => F.proxyForkInnerBranch machine c e keyC keyD x.1.1 x.1.2.1 x.1.2.2.1
        x.1.2.2.2.1 x.1.2.2.2.2.1 x.1.2.2.2.2.2 x.2.1 x.2.2.1 x.2.2.2) := by
  have := @isPPTOn_sampleList
  have := computableInPolyTime_savedCoinBudget c e keyC keyD
  have := F.isPPTOn_proxyForkPass machine c e keyC keyD
  have := @encSchnorrForkBanks_mk_polyTime
  have := @encProxyForkPassInput_mk_polyTime
  realize_ppt [proxyForkInnerBranch, proxyForkPassWrap]

private noncomputable def proxyForkE2 {k : ℕ} {Control : Type}
    (machine : Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
    (m : ℕ) (d : F.Desc) (n : ℕ) (keysWord tape : List Bool)
    (trs : List (List Bool × List Bool × List Bool)) (g : ℕ) : ProbComp (List Bool) := do
  let q := savedCoinBudget c e keyC keyD n + 2
  let pre ← OracleComp.replicate q (BitString.sampleList m)
  let t₁ ← BitString.sampleList m
  let t₂ ← BitString.sampleList m
  let p₁ ← F.proxyForkInnerBranch machine c e keyC keyD m d n keysWord tape trs g pre t₁
  let p₂ ← F.proxyForkInnerBranch machine c e keyC keyD m d n keysWord tape trs g pre t₂
  pure (F.proxyExtractOriginalSk d p₁.1 p₁.2 p₂.1 p₂.2)

private theorem isPPTOn_proxyForkE2 {k : ℕ} {Control : Type} [Finite Control]
    (machine : Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ) :
    IsPPTOn (encProd (encE1In F) encUnary) encBits
      (fun x => F.proxyForkE2 machine c e keyC keyD x.1.1 x.1.2.1 x.1.2.2.1
        x.1.2.2.2.1 x.1.2.2.2.2.1 x.1.2.2.2.2.2 x.2) := by
  have := @isPPTOn_sampleList
  have := computableInPolyTime_savedCoinBudget c e keyC keyD
  have := F.isPPTOn_proxyForkInnerBranch machine c e keyC keyD
  realize_ppt [proxyForkE2]

/-- Strict-PPT two-order forking discrete-logarithm adversary built from a word-level proxy
signature forger `machine`. Samples a selector bit choosing between the 2-pass `iM < iW`
extractor (`proxyForkE1`) and the 4-pass `iW < iM` nested extractor (`proxyForkE2`). -/
noncomputable def proxyForkingAdversary {k : ℕ} {Control : Type}
    (machine : Turing.MultiTapePTM k Bool Control Bool)
    (c e keyC keyD : ℕ) (width : ℕ → ℕ)
    (n : ℕ) (input : F.Desc × List Bool) : ProbComp (List Bool) := do
  let d := input.1
  let pkO := input.2
  let m := width n
  let budget := savedCoinBudget c e keyC keyD n
  let q := budget + 2
  let modeBits ← BitString.sampleList 1
  let kp ← F.schnorrSigKeyGen n d
  let tape ← BitString.sampleList budget
  let trs ← OracleComp.replicate (2 * budget) (F.schnorrSimulatedTranscript n d pkO m)
  let g ← ProbComp.sampleDyadicIndex q
  let keysWord := encProxyWarrantKeys { pkO := pkO, pkP := kp.1, skP := kp.2 }
  if g < q then
    if modeBits.headD false then
      proxyForkE2 F machine c e keyC keyD m d n keysWord tape trs g
    else
      proxyForkE1 F machine c e keyC keyD m d n keysWord tape trs
  else
    pure []

/-- `proxyForkingAdversary` runs in strict probabilistic polynomial time when `width` is
computable in polynomial time. -/
theorem isPPTOn_proxyForkingAdversary {k : ℕ} {Control : Type} [Finite Control]
    (machine : Turing.MultiTapePTM k Bool Control Bool)
    (c e keyC keyD : ℕ) (width : ℕ → ℕ)
    (hwidth : ComputableInPolyTime width encUnary encUnary) :
    IsPPTOn (encProd encUnary (encProd F.encDesc encBits)) encBits
      (fun input => F.proxyForkingAdversary machine c e keyC keyD width input.1 input.2) := by
  have := @isPPTOn_sampleList
  have := @isPPTOn_sampleDyadicIndex
  have := F.isPPTOn_schnorrSigKeyGen
  have := computableInPolyTime_savedCoinBudget c e keyC keyD
  have := @encProxyWarrantKeys_mk_polyTime
  have := F.isPPTOn_proxyForkE1 machine c e keyC keyD
  have := F.isPPTOn_proxyForkE2 machine c e keyC keyD
  have htr : IsPPTOn (encProd encUnary (encProd F.encDesc encBits)) encTriple
      (fun input : ℕ × F.Desc × List Bool =>
        F.schnorrSimulatedTranscript input.1 input.2.1 input.2.2 (width input.1)) :=
    F.isPPTOn_schnorrSimulatedTranscript (by polytime) (by polytime) (by polytime) (by polytime)
  realize_ppt [proxyForkingAdversary]

/-! ### Quantitative query-order bounds (`E₀`, `E₁`, `E₂`) -/

private theorem tsum_sqrt_le {α : Type*} (μ : PMF α) {f : α → ℝ} {B : ℝ}
    (h0 : ∀ a, 0 ≤ f a) (hB : ∀ a, f a ≤ B) (hB0 : 0 ≤ B) :
    ∑' a, (μ a).toReal * √(f a) ≤ √(∑' a, (μ a).toReal * f a) := by
  have hm := Probability.PMF.summable_toReal μ
  rcases eq_or_lt_of_le hB0 with rfl | hpos
  · have hzero : ∀ a, f a = 0 := fun a => le_antisymm (hB a) (h0 a)
    simp [hzero]
  · let g : α → ℝ := fun a => √(f a / B)
    have hg0 : ∀ a, 0 ≤ g a := fun _ => Real.sqrt_nonneg _
    have hg1 : ∀ a, g a ≤ 1 := fun a => Real.sqrt_le_one.mpr (div_le_one_of_le₀ (hB a) hpos.le)
    have hsq := Probability.PMF.sq_tsum_le_tsum_sq μ hg0 hg1
    have hlhs : ∑' a, (μ a).toReal * g a = (√B)⁻¹ * ∑' a, (μ a).toReal * √(f a) := by
      have : (fun a => (μ a).toReal * g a) = fun a => (√B)⁻¹ * ((μ a).toReal * √(f a)) := by
        funext a; simp only [g]; rw [Real.sqrt_div (h0 a), div_eq_mul_inv]; ring
      rw [this, tsum_mul_left]
    have hrhs : ∑' a, (μ a).toReal * g a ^ 2 = B⁻¹ * ∑' a, (μ a).toReal * f a := by
      have : (fun a => (μ a).toReal * g a ^ 2) = fun a => B⁻¹ * ((μ a).toReal * f a) := by
        funext a; simp only [g]; rw [Real.sq_sqrt (div_nonneg (h0 a) hpos.le), div_eq_mul_inv]; ring
      rw [this, tsum_mul_left]
    rw [hlhs, hrhs, mul_pow, inv_pow, Real.sq_sqrt hpos.le] at hsq
    refine Real.le_sqrt_of_sq_le ?_
    have hle := mul_le_mul_of_nonneg_left hsq hpos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul, ← mul_assoc,
      mul_inv_cancel₀ hpos.ne', one_mul] at hle

private theorem fin_sum_sqrt_le {Q : ℕ} (f : Fin Q → ℝ) (hf : ∀ i, 0 ≤ f i) :
    ∑ i : Fin Q, √(f i) ≤ √((Q : ℝ) * ∑ i : Fin Q, f i) := by
  refine Real.le_sqrt_of_sq_le ?_
  calc (∑ i : Fin Q, √(f i)) ^ 2
      ≤ (Finset.univ : Finset (Fin Q)).card * ∑ i : Fin Q, (√(f i)) ^ 2 :=
        sq_sum_le_card_mul_sum_sq
    _ = (Q : ℝ) * ∑ i : Fin Q, f i := by
        simp only [Finset.card_fin]
        congr 1
        exact Finset.sum_congr rfl fun i _ => Real.sq_sqrt (hf i)

private theorem list_take_patchWords_eq {H : Type} {q : ℕ} (gW : Fin q) (pre r : List H)
    (hpre : pre.length = q) (hr : r.length = q) (t : H) :
    pre.take gW.val ++ t :: r.take (q - (gW.val + 1)) =
      (pre.take gW.val ++ t :: r).take q := by
  have h1 : (pre.take gW.val).length = gW.val := by
    simp [List.length_take, hpre, gW.isLt.le]
  have h2 : (r.take (q - (gW.val + 1))).length = q - (gW.val + 1) := by
    simp only [List.length_take, hr]; omega
  have hl : (pre.take gW.val ++ t :: r.take (q - (gW.val + 1))).length =
      ((pre.take gW.val ++ t :: r).take q).length := by
    simp only [h1, h2, List.length_append, List.length_cons, List.length_take, hr]
    omega
  refine List.ext_getElem hl fun i hi₁ hi₂ => ?_
  simp only [h1, h2, List.length_append, List.length_cons] at hi₁
  rw [List.getElem_take]
  by_cases hlt : i < gW.val
  · rw [List.getElem_append_left (by simp [h1, hlt]),
      List.getElem_append_left (by simp [h1, hlt])]
  · rw [List.getElem_append_right (by simp [h1]; omega),
      List.getElem_append_right (by simp [h1]; omega)]
    simp only [h1]
    by_cases heq : i = gW.val
    · subst heq; simp
    · simp only [show i - gW.val = (i - (gW.val + 1)) + 1 by omega,
        List.getElem_cons_succ, List.getElem_take]

private theorem patchWords_eq_listMap_ofFn {q m : ℕ} (gW : Fin q)
    (pre r : Fin q → BitString m) (t : BitString m) :
    ((List.ofFn pre).map List.ofFn).take gW.val ++
        List.ofFn t :: ((List.ofFn r).map List.ofFn).take (q - (gW.val + 1)) =
      ((List.ofFn (patchAnswers gW pre t r)).map List.ofFn).take q := by
  rw [← List.map_take, ← List.map_take, ← List.map_cons, ← List.map_append,
    list_take_patchWords_eq gW (List.ofFn pre) (List.ofFn r) (by simp) (by simp) t,
    patchAnswers_take_eq, List.map_take]

private noncomputable def proxyRes (d : F.Desc) {m : ℕ}
    (A : Forger (F.Carrier d × F.Carrier d × ZMod (F.order d))
      (List Bool) (List Bool) (List Bool) (BitString m))
    (keys : F.Carrier d × F.Carrier d × ZMod (F.order d)) (coins : A.Coins)
    (samples : List (List Bool × BitString m × List Bool)) {q : ℕ}
    (h : Fin q → BitString m) : ProxyOutcome m × List (List Bool) :=
  OracleComp.runWithAnswers (fun _ => false)
    (F.typedProxyProgram d m A keys coins samples) (List.ofFn h)

private def zeroQueryHit {q m : ℕ} (h : Fin q → BitString m) : Bool :=
  decide (∃ j : Fin q, h j = fun _ => false)

private noncomputable def order1HitAt (d : F.Desc) {m : ℕ}
    (A : Forger (F.Carrier d × F.Carrier d × ZMod (F.order d))
      (List Bool) (List Bool) (List Bool) (BitString m))
    (keys : F.Carrier d × F.Carrier d × ZMod (F.order d)) (coins : A.Coins)
    (samples : List (List Bool × BitString m × List Bool)) {q : ℕ} (gM : Fin q)
    (h : Fin q → BitString m) : Bool :=
  let out := (F.proxyRes d A keys coins samples h).1
  out.won && decide (out.posM = some gM.val) && decide (out.chalM ≠ fun _ => false) &&
    decide (∃ iW : ℕ, out.posW = some iW ∧ gM.val < iW)

private noncomputable def order2HitAt (d : F.Desc) {m : ℕ}
    (A : Forger (F.Carrier d × F.Carrier d × ZMod (F.order d))
      (List Bool) (List Bool) (List Bool) (BitString m))
    (keys : F.Carrier d × F.Carrier d × ZMod (F.order d)) (coins : A.Coins)
    (samples : List (List Bool × BitString m × List Bool)) {q : ℕ} (gW : Fin q)
    (h : Fin q → BitString m) : Bool :=
  let out := (F.proxyRes d A keys coins samples h).1
  out.won && decide (out.posW = some gW.val) &&
    decide (∃ iM : ℕ, out.posM = some iM ∧ gW.val < iM)

private theorem typedProxy_won_cases (d : F.Desc) {m : ℕ}
    (A : Forger (F.Carrier d × F.Carrier d × ZMod (F.order d))
      (List Bool) (List Bool) (List Bool) (BitString m))
    (keys : F.Carrier d × F.Carrier d × ZMod (F.order d)) (coins : A.Coins)
    (samples : List (List Bool × BitString m × List Bool)) {q : ℕ}
    (hq : (F.typedProxyProgram d m A keys coins samples).IsQueryBounded q)
    (h : Fin q → BitString m)
    (hwon : (F.proxyRes d A keys coins samples h).1.won = true) :
    zeroQueryHit h = true ∨
      (∃ gM : Fin q, F.order1HitAt d A keys coins samples gM h = true) ∨
      (∃ gW : Fin q, F.order2HitAt d A keys coins samples gW h = true) := by
  have hr : OracleComp.runWithAnswers (fun _ => false)
      (F.typedProxyProgram d m A keys coins samples) (List.ofFn h) =
      ((F.proxyRes d A keys coins samples h).1,
        (F.proxyRes d A keys coins samples h).2) := by
    rfl
  obtain ⟨iW, iM, hposW, hposM, hne, hiW, hiM, _, _, _, hchalM, _⟩ :=
    F.runWithAnswers_typedProxyProgram d (fun _ => false) A keys coins samples
      (List.ofFn h) hr hwon
  have hlen : (F.proxyRes d A keys coins samples h).2.length ≤ q :=
    hq.length_runWithAnswers_le (fun _ => false) (List.ofFn h)
  have hiWq : iW < q := by omega
  have hiMq : iM < q := by omega
  by_cases hcM0 : (F.proxyRes d A keys coins samples h).1.chalM = fun _ => false
  · refine Or.inl (decide_eq_true ⟨⟨iM, hiMq⟩, ?_⟩)
    have hget : (List.ofFn h).getD iM (fun _ => false) = h ⟨iM, hiMq⟩ := by
      simp [List.getD_eq_getElem?_getD, hiMq]
    rw [← hget, hchalM, hcM0]
  · refine Or.inr ?_
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact Or.inr ⟨⟨iW, hiWq⟩, by
        simp [order2HitAt, hwon, hposW, hposM, hlt]⟩
    · exact Or.inl ⟨⟨iM, hiMq⟩, by
        simp [order1HitAt, hwon, hposM, hcM0, hposW, hlt]⟩

private theorem prob_zeroQueryHit_le (q m : ℕ) :
    ((PMF.uniformOfFintype (Fin q → BitString m)).map (@zeroQueryHit q m) true).toReal ≤
      (q : ℝ) / 2 ^ m := by
  have hunion : ((PMF.uniformOfFintype (Fin q → BitString m)).map (@zeroQueryHit q m) true) ≤
      ∑ j : Fin q, (PMF.uniformOfFintype (Fin q → BitString m)).map
        (fun h => decide (h j = fun _ => false)) true := by
    refine Probability.PMF.map_true_le_sum _ Finset.univ fun h _ hz => ?_
    obtain ⟨j, hj⟩ := of_decide_eq_true hz
    exact ⟨j, Finset.mem_univ j, decide_eq_true hj⟩
  have hcoord (j : Fin q) :
      (PMF.uniformOfFintype (Fin q → BitString m)).map
        (fun h => decide (h j = fun _ => false)) true = ((2 ^ m : ℕ) : ℝ≥0∞)⁻¹ := by
    have hproj : PMF.map (fun h : Fin q → BitString m => h j)
        (PMF.uniformOfFintype (Fin q → BitString m)) =
        PMF.uniformOfFintype (BitString m) := by
      rw [← Probability.PMF.pi_uniformOfFintype, Probability.PMF.pi_map_eval]
    have hcomp : PMF.map (fun h => decide (h j = fun _ => false))
        (PMF.uniformOfFintype (Fin q → BitString m)) =
        PMF.map (fun b : BitString m => decide (b = fun _ => false))
          (PMF.uniformOfFintype (BitString m)) := by
      rw [← hproj, PMF.map_comp]; rfl
    rw [hcomp, PMF.map_apply, tsum_eq_single (fun _ => false) fun b hb => by simp [hb]]
    simp [PMF.uniformOfFintype_apply, Fintype.card_bool, Fintype.card_fin]
  have hsum : ((PMF.uniformOfFintype (Fin q → BitString m)).map (@zeroQueryHit q m) true) ≤
      ((q : ℕ) : ℝ≥0∞) * ((2 ^ m : ℕ) : ℝ≥0∞)⁻¹ := by
    refine hunion.trans_eq ?_
    simp [hcoord]
  ennreal_to_real at hsum
  simpa [div_eq_mul_inv] using hsum

private theorem prob_typedProxy_won_le (d : F.Desc) {m : ℕ}
    (A : Forger (F.Carrier d × F.Carrier d × ZMod (F.order d))
      (List Bool) (List Bool) (List Bool) (BitString m))
    (keys : F.Carrier d × F.Carrier d × ZMod (F.order d)) (coins : A.Coins)
    (samples : List (List Bool × BitString m × List Bool)) {q : ℕ}
    (hq : (F.typedProxyProgram d m A keys coins samples).IsQueryBounded q) :
    (((OracleComp.interpret OracleComp.countingUniform
        (F.typedProxyProgram d m A keys coins samples)).run 0).map
        (fun r => r.1.won) true).toReal ≤
      (q : ℝ) / 2 ^ m +
        ∑ gM : Fin q, ((PMF.uniformOfFintype (Fin q → BitString m)).map
          (F.order1HitAt d A keys coins samples gM) true).toReal +
        ∑ gW : Fin q, ((PMF.uniformOfFintype (Fin q → BitString m)).map
          (F.order2HitAt d A keys coins samples gW) true).toReal := by
  have heq : ((OracleComp.interpret OracleComp.countingUniform
        (F.typedProxyProgram d m A keys coins samples)).run 0).map (fun r => r.1.won) =
      (PMF.uniformOfFintype (Fin q → BitString m)).map
        fun h => (F.proxyRes d A keys coins samples h).1.won := by
    rw [OracleComp.run_interpret_countingUniform_eq (fun _ => false) _ hq 0, PMF.map_comp]
    rfl
  let u := PMF.uniformOfFintype (Fin q → BitString m)
  let o1 := fun h => decide (∃ gM : Fin q, F.order1HitAt d A keys coins samples gM h = true)
  let o2 := fun h => decide (∃ gW : Fin q, F.order2HitAt d A keys coins samples gW h = true)
  have hpart : (u.map fun h => (F.proxyRes d A keys coins samples h).1.won) true ≤
      (u.map (@zeroQueryHit q m) true) + (u.map o1 true) + (u.map o2 true) := by
    have h12 : (u.map fun h => (F.proxyRes d A keys coins samples h).1.won) true ≤
        (u.map (@zeroQueryHit q m) true) +
          (u.map (fun h => o1 h || o2 h) true) :=
      Probability.PMF.map_true_le_add u fun h _ hwon => by
        rcases F.typedProxy_won_cases d A keys coins samples hq h hwon with h0 | h1 | h2
        · exact Or.inl h0
        · exact Or.inr (by simp [o1, h1])
        · exact Or.inr (by simp [o2, h2])
    have h23 : (u.map (fun h => o1 h || o2 h) true) ≤ u.map o1 true + u.map o2 true :=
      Probability.PMF.map_true_le_add u fun h _ h12 => by simpa using h12
    exact (h12.trans (add_le_add le_rfl h23)).trans_eq (add_assoc _ _ _).symm
  have ho1 : u.map o1 true ≤ ∑ gM : Fin q, u.map (F.order1HitAt d A keys coins samples gM) true :=
    Probability.PMF.map_true_le_sum u Finset.univ fun h _ ho => by
      obtain ⟨gM, hg⟩ := of_decide_eq_true ho
      exact ⟨gM, Finset.mem_univ gM, hg⟩
  have ho2 : u.map o2 true ≤ ∑ gW : Fin q, u.map (F.order2HitAt d A keys coins samples gW) true :=
    Probability.PMF.map_true_le_sum u Finset.univ fun h _ ho => by
      obtain ⟨gW, hg⟩ := of_decide_eq_true ho
      exact ⟨gW, Finset.mem_univ gW, hg⟩
  have hle := hpart.trans (add_le_add (add_le_add le_rfl ho1) ho2)
  ennreal_to_real at hle
  rw [heq]
  linarith [prob_zeroQueryHit_le q m, hle]

private noncomputable def forkProgE1 (d : F.Desc) {m : ℕ}
    (A : Forger (F.Carrier d × F.Carrier d × ZMod (F.order d))
      (List Bool) (List Bool) (List Bool) (BitString m))
    (keys : F.Carrier d × F.Carrier d × ZMod (F.order d)) (coins : A.Coins)
    (samples : List (List Bool × BitString m × List Bool)) (gM : ℕ) :
    Unit → OracleComp (fun _ : List Bool => BitString m) (Option ℕ × ProxyOutcome m) :=
  fun _ => do
    let out ← F.typedProxyProgram d m A keys coins samples
    let pos := if out.won && decide (out.posM = some gM) &&
        decide (out.chalM ≠ fun _ => false) &&
        decide (∃ iW : ℕ, out.posW = some iW ∧ gM < iW)
      then out.posW else none
    return (pos, out)

private theorem isQueryBounded_forkProgE1 (d : F.Desc) {m : ℕ}
    (A : Forger (F.Carrier d × F.Carrier d × ZMod (F.order d))
      (List Bool) (List Bool) (List Bool) (BitString m))
    {Qs Qro : ℕ} (hA : A.CallBounded Qs Qro)
    (keys : F.Carrier d × F.Carrier d × ZMod (F.order d)) (coins : A.Coins)
    (samples : List (List Bool × BitString m × List Bool)) (gM : ℕ) :
    (F.forkProgE1 d A keys coins samples gM ()).IsQueryBounded (Qro + 2) := by
  have hb := F.isQueryBounded_typedProxyProgram d m A hA keys coins samples
  exact (OracleComp.IsCostBounded.bind hb fun _ => .pure _ 0).mono (by simp)

private noncomputable def proxyE1ExtractOf (d : F.Desc) {m k : ℕ} {Control : Type}
    (machine : Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD n : ℕ)
    (uO uP : F.Carrier d) (xP : ZMod (F.order d)) (coins : List Bool)
    (trs : List (List Bool × BitString m × List Bool))
    (ans₁ ans₁' : Fin (savedCoinBudget c e keyC keyD n + 2) → BitString m) : List Bool :=
  let B := savedCoinBudget c e keyC keyD n
  let Q := B + 2
  let A := F.proxyWarrantDecodedForger d
    (savedCoinForger machine (encBitString m) c e keyC keyD n)
  let out₁ := proxyForkOutWords Q
    (OracleComp.runWithAnswers (fun _ => false)
      (F.typedProxyProgram d m A (uO, uP, xP) coins trs) (List.ofFn ans₁))
  let out₂ := proxyForkOutWords Q
    (OracleComp.runWithAnswers (fun _ => false)
      (F.typedProxyProgram d m A (uO, uP, xP) coins trs)
      (((List.ofFn ans₁).take (out₁.tagW - 1)) ++
        ((List.ofFn ans₁').drop (out₁.tagW - 1))))
  F.proxyExtractOriginalSk d (ofBits out₁.chalM * ofBits out₁.chalW).bits out₁.sigS
    (ofBits out₂.chalM * ofBits out₂.chalW).bits out₂.sigS

private theorem eval_proxyForkE1_eq (d : F.Desc) {m k : ℕ} {Control : Type}
    (machine : Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD n : ℕ)
    (uO uP : F.Carrier d) (xP : ZMod (F.order d)) (coins : List Bool)
    (trs : List (List Bool × BitString m × List Bool))
    (htrs : savedCoinBudget c e keyC keyD n ≤ trs.length) :
    let keysWord := encProxyWarrantKeys
      ⟨F.encode d uO, F.encode d uP, F.toPrimeOrderGroupFamily.encScalar d xP⟩
    ProbComp.eval (F.proxyForkE1 machine c e keyC keyD m d n keysWord coins
        (trs.map transcriptWords)) =
      ((PMF.uniformOfFintype (Fin (savedCoinBudget c e keyC keyD n + 2) → BitString m)).bind
        fun ans₁ =>
        (PMF.uniformOfFintype (Fin (savedCoinBudget c e keyC keyD n + 2) → BitString m)).map
          fun ans₁' => F.proxyE1ExtractOf d machine c e keyC keyD n uO uP xP coins trs
            ans₁ ans₁') := by
  intro keysWord
  unfold proxyForkE1 proxyForkPassWrap proxyE1ExtractOf
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_replicate_sampleList,
    PMF.bind_map, Function.comp_def]
  refine congrArg _ (funext fun ans₁ => ?_)
  rw [F.eval_proxyForkPass machine c e keyC keyD n d uO uP xP coins trs htrs ans₁
    (fun _ => false), PMF.pure_bind]
  refine congrArg _ (funext fun ans₁' => ?_)
  let out₁ := proxyForkOutWords (savedCoinBudget c e keyC keyD n + 2)
    (OracleComp.runWithAnswers (fun _ => false) (F.typedProxyProgram d m
      (F.proxyWarrantDecodedForger d (savedCoinForger machine (encBitString m) c e keyC keyD n))
      (uO, uP, xP) coins trs) (List.ofFn ans₁))
  let jW := out₁.tagW - 1
  have hlen : ((List.ofFn ans₁).take jW ++ (List.ofFn ans₁').drop jW).length =
      savedCoinBudget c e keyC keyD n + 2 := by
    rw [List.length_append, List.length_take, List.length_drop, List.length_ofFn, List.length_ofFn]
    omega
  let merged : Fin (savedCoinBudget c e keyC keyD n + 2) → BitString m := fun i =>
    (((List.ofFn ans₁).take jW ++ (List.ofFn ans₁').drop jW).getD i.val (fun _ => false))
  have hm_eq : List.ofFn merged = (List.ofFn ans₁).take jW ++ (List.ofFn ans₁').drop jW := by
    refine List.ext_getElem (by rw [List.length_ofFn, hlen]) fun i hi₁ hi₂ => ?_
    simp only [merged, List.getElem_ofFn, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hi₂, Option.getD_some]
  have hw_eq : ((List.ofFn ans₁).map List.ofFn).take jW ++
      ((List.ofFn ans₁').map List.ofFn).drop jW = (List.ofFn merged).map List.ofFn := by
    rw [← List.map_take, ← List.map_drop, ← List.map_append, hm_eq]
  rw [hw_eq, F.eval_proxyForkPass machine c e keyC keyD n d uO uP xP coins trs htrs merged
    (fun _ => false), PMF.pure_bind, hm_eq]
  rfl

private theorem take_listOfFn_splice {H : Type} {q : ℕ} (j : Fin q) (h₁ h₂ : Fin q → H) :
    (List.ofFn h₁).take j.val = (List.ofFn (Probability.Forking.splice j h₁ h₂)).take j.val := by
  refine List.ext_getElem (by simp) fun i hi₁ _ => ?_
  simp only [List.length_take, List.length_ofFn, Nat.min_eq_left j.isLt.le] at hi₁
  simp [List.getElem_take, List.getElem_ofFn, Probability.Forking.splice, Fin.lt_def, hi₁]

private theorem forkProgE1_valid_spec (d : F.Desc) {m : ℕ}
    (A : Forger (F.Carrier d × F.Carrier d × ZMod (F.order d))
      (List Bool) (List Bool) (List Bool) (BitString m))
    (keys : F.Carrier d × F.Carrier d × ZMod (F.order d)) (coins : A.Coins)
    (samples : List (List Bool × BitString m × List Bool)) {q : ℕ} (gM : ℕ)
    (h : Fin q → BitString m) {j : Fin q}
    (hsome : (OracleComp.forkingAlgorithm (fun _ : Fin m => false) q
      (F.forkProgE1 d A keys coins samples gM) () h).1 = some j) :
    let r := OracleComp.runWithAnswers (fun _ => false)
      (F.typedProxyProgram d m A keys coins samples) (List.ofFn h)
    r.1.won = true ∧ r.1.posM = some gM ∧ r.1.chalM ≠ (fun _ => false) ∧
      r.1.posW = some j.val ∧ gM < j.val ∧ j.val < r.2.length := by
  simp only [OracleComp.forkingAlgorithm, forkProgE1, OracleComp.runWithAnswers_bind,
    OracleComp.runWithAnswers_pure, List.append_nil,
    OracleComp.forkNamedPosition, OracleComp.runWithAnswersOutput] at hsome
  obtain ⟨hp, hlen⟩ := OracleComp.validIndex_eq_some hsome
  split_ifs at hp with hc
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨hw, hm⟩, hcM⟩, ⟨iW, hW, hlt⟩⟩ := hc
    have heq : iW = j.val := Option.some.inj (hW.symm.trans hp)
    subst heq
    exact ⟨hw, hm, hcM, hW, hlt, hlen⟩

private theorem extractE1_of_runs (d : F.Desc) {m k : ℕ} {Control : Type}
    (machine : Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD n : ℕ)
    (hm : 2 ^ m ≤ F.order d) (xO xP : ZMod (F.order d)) (coins : List Bool)
    (trs : List (List Bool × BitString m × List Bool))
    (gM j : Fin (savedCoinBudget c e keyC keyD n + 2))
    (ans₁ ans₁' : Fin (savedCoinBudget c e keyC keyD n + 2) → BitString m)
    (hne : ans₁ j ≠ ans₁' j) :
    let uO := xO • F.generator d
    let uP := xP • F.generator d
    let A := F.proxyWarrantDecodedForger d
      (savedCoinForger machine (encBitString m) c e keyC keyD n)
    let run₁ := OracleComp.runWithAnswers (fun _ => false)
      (F.typedProxyProgram d m A (uO, uP, xP) coins trs) (List.ofFn ans₁)
    let run₂ := OracleComp.runWithAnswers (fun _ => false)
      (F.typedProxyProgram d m A (uO, uP, xP) coins trs)
      (List.ofFn (Probability.Forking.splice j ans₁ ans₁'))
    run₁.1.won = true → run₁.1.posM = some gM.val → run₁.1.chalM ≠ (fun _ => false) →
      run₁.1.posW = some j.val → gM.val < j.val → j.val < run₁.2.length →
      run₂.1.won = true → run₂.1.posM = some gM.val → run₂.1.posW = some j.val →
      (ofBits (F.proxyE1ExtractOf d machine c e keyC keyD n uO uP xP coins trs ans₁ ans₁') :
        ZMod (F.order d)) = xO := by
  intro uO uP A run₁ run₂ hw₁ hm₁ hcM₁ hW₁ hlt₁ hlen₁ hw₂ hm₂ hW₂
  let B := savedCoinBudget c e keyC keyD n
  obtain ⟨iW₁, iM₁, hW₁', hM₁', -, -, -, hqW₁, hqM₁, hcW₁, hcM₁', hv₁⟩ :=
    F.runWithAnswers_typedProxyProgram d (fun _ => false) A (uO, uP, xP) coins trs
      (List.ofFn ans₁) rfl hw₁
  obtain ⟨iW₂, iM₂, hW₂', hM₂', -, -, -, hqW₂, hqM₂, hcW₂, hcM₂', hv₂⟩ :=
    F.runWithAnswers_typedProxyProgram d (fun _ => false) A (uO, uP, xP) coins trs
      (List.ofFn (Probability.Forking.splice j ans₁ ans₁')) rfl hw₂
  obtain rfl : iW₁ = j.val := Option.some.inj (hW₁'.symm.trans hW₁)
  obtain rfl : iW₂ = j.val := Option.some.inj (hW₂'.symm.trans hW₂)
  obtain rfl : iM₁ = gM.val := Option.some.inj (hM₁'.symm.trans hm₁)
  obtain rfl : iM₂ = gM.val := Option.some.inj (hM₂'.symm.trans hm₂)
  have htake : run₁.2.take (j.val + 1) = run₂.2.take (j.val + 1) :=
    OracleComp.take_runWithAnswers (fun _ => false) _ (take_listOfFn_splice j ans₁ ans₁')
  have hqWeq : run₁.2[j.val]? = run₂.2[j.val]? := by
    simpa [List.getElem?_take] using congrArg (·[j.val]?) htake
  have hqMeq : run₁.2[gM.val]? = run₂.2[gM.val]? := by
    simpa [List.getElem?_take, Nat.lt_succ_of_lt hlt₁] using congrArg (·[gM.val]?) htake
  have hwK := proxyHwPoint.injective (Option.some.inj (hqW₁.symm.trans (hqWeq.trans hqW₂)))
  have hmR := proxyHmPoint.injective (Option.some.inj (hqM₁.symm.trans (hqMeq.trans hqM₂)))
  have hw_eq : run₁.1.warrant = run₂.1.warrant := (Prod.mk.inj hwK).1
  have hK_eq : run₁.1.commitK = run₂.1.commitK := (Prod.mk.inj (Prod.mk.inj hwK).2).2
  have hR_eq : run₁.1.sigR = run₂.1.sigR := (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj hmR).2).2).2
  have hcW1_eq : run₁.1.chalW = ans₁ j := by
    simp only [run₁, ← hcW₁, List.getD_eq_getElem?_getD, List.getElem?_ofFn, j.isLt, ↓reduceDIte,
      Option.getD_some, Fin.eta]
  have hcW2_eq : run₂.1.chalW = ans₁' j := by
    simp only [run₂, ← hcW₂, List.getD_eq_getElem?_getD, List.getElem?_ofFn, j.isLt, ↓reduceDIte,
      Option.getD_some, Probability.Forking.splice, Fin.eta, Fin.lt_def, Nat.lt_irrefl, ↓reduceIte]
  have hcMeq : run₁.1.chalM = run₂.1.chalM := by
    simp only [run₁, run₂, ← hcM₁', ← hcM₂', List.getD_eq_getElem?_getD, List.getElem?_ofFn,
      gM.isLt, ↓reduceDIte, Option.getD_some, Probability.Forking.splice, Fin.lt_def, hlt₁,
      ↓reduceIte]
  have htag : (proxyForkOutWords (B + 2) run₁).tagW - 1 = j.val := by
    simp only [B, proxyForkOutWords, hw₁, hW₁, ↓reduceIte, OracleComp.validIndex, forkIndexCode,
      Option.bind_some, j.isLt, hlen₁, and_self, ↓reduceDIte, Nat.add_sub_cancel]
  have hsp_eq : (List.ofFn ans₁).take ((proxyForkOutWords (B + 2) run₁).tagW - 1) ++
      (List.ofFn ans₁').drop ((proxyForkOutWords (B + 2) run₁).tagW - 1) =
      List.ofFn (Probability.Forking.splice j ans₁ ans₁') := by
    rw [htag, ← Probability.Forking.ofFn_splice]
  have hv₂' : F.proxyVerifyWord (d, F.encode d uO, F.encode d uP,
      ⟨run₁.1.warrant, run₁.1.commitK, run₁.1.sigR, run₂.1.sigS⟩,
      List.ofFn run₂.1.chalW, List.ofFn run₁.1.chalM) = true := by
    dsimp only [run₁, run₂] at hw_eq hK_eq hR_eq hcMeq ⊢
    rw [hw_eq, hK_eq, hR_eq, hcMeq]
    exact hv₂
  change (ofBits (F.proxyExtractOriginalSk d (ofBits (proxyForkOutWords (B + 2) run₁).chalM *
      ofBits (proxyForkOutWords (B + 2) run₁).chalW).bits (proxyForkOutWords (B + 2) run₁).sigS
    (ofBits (proxyForkOutWords (B + 2) (OracleComp.runWithAnswers (fun _ => false) _
      ((List.ofFn ans₁).take ((proxyForkOutWords (B + 2) run₁).tagW - 1) ++
        (List.ofFn ans₁').drop ((proxyForkOutWords (B + 2) run₁).tagW - 1)))).chalM *
      ofBits (proxyForkOutWords (B + 2) _).chalW).bits (proxyForkOutWords (B + 2) _).sigS) :
    ZMod (F.order d)) = xO
  rw [hsp_eq]
  simpa only [proxyForkOutWords, hcMeq] using F.smul_generator_injective d
    (F.extractE1_smul_eq d hm (hcW1_eq ▸ hcW2_eq ▸ hne) hcM₁ hv₁ hv₂')

private theorem extractE1_of_onTapes (d : F.Desc) {m k : ℕ} {Control : Type}
    (machine : Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD n : ℕ)
    (hm : 2 ^ m ≤ F.order d) (xO xP : ZMod (F.order d)) (coins : List Bool)
    (trs : List (List Bool × BitString m × List Bool))
    (gM : Fin (savedCoinBudget c e keyC keyD n + 2))
    (ans₁ ans₁' : Fin (savedCoinBudget c e keyC keyD n + 2) → BitString m) :
    let uO := xO • F.generator d
    let uP := xP • F.generator d
    let B := savedCoinBudget c e keyC keyD n
    let A := F.proxyWarrantDecodedForger d
      (savedCoinForger machine (encBitString m) c e keyC keyD n)
    let alg := OracleComp.forkingAlgorithm (fun _ : Fin m => false) (B + 2)
      (F.forkProgE1 d A (uO, uP, xP) coins trs gM.val)
    (Forking.onTapes alg () ans₁ ans₁').isSome = true →
      (OracleComp.runWithAnswers (fun _ => false)
        (F.typedProxyProgram d m A (uO, uP, xP) coins trs) (List.ofFn ans₁)).1.posM =
        some gM.val ∧
      (ofBits (F.proxyE1ExtractOf d machine c e keyC keyD n uO uP xP coins trs ans₁ ans₁') :
        ZMod (F.order d)) = xO := by
  intro uO uP B A alg hon
  rcases Option.isSome_iff_exists.mp hon with ⟨⟨j, r₁, r₂⟩, hpair⟩
  simp only [Forking.onTapes] at hpair
  cases hidx : (alg () ans₁).1 with
  | none => simp [hidx] at hpair
  | some j₀ =>
    rw [hidx] at hpair; dsimp only at hpair
    split_ifs at hpair with hcond
    · obtain ⟨hj, -, -⟩ := Prod.mk.inj (Option.some.inj hpair)
      subst hj
      obtain ⟨hw₁, hm₁, hcM₁, hW₁, hlt₁, hlen₁⟩ :=
        F.forkProgE1_valid_spec d A (uO, uP, xP) coins trs gM.val ans₁ hidx
      obtain ⟨hw₂, hm₂, -, hW₂, -, -⟩ := F.forkProgE1_valid_spec d A (uO, uP, xP) coins trs gM.val
        (Forking.splice j₀ ans₁ ans₁') hcond.1
      exact ⟨hm₁, F.extractE1_of_runs d machine c e keyC keyD n hm xO xP coins trs gM j₀
        ans₁ ans₁' hcond.2 hw₁ hm₁ hcM₁ hW₁ hlt₁ hlen₁ hw₂ hm₂ hW₂⟩

private theorem sum_onTapes_forkE1_le (d : F.Desc) {m k : ℕ} {Control : Type}
    (machine : Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD n : ℕ)
    (hm : 2 ^ m ≤ F.order d) (xO xP : ZMod (F.order d)) (coins : List Bool)
    (trs : List (List Bool × BitString m × List Bool))
    (ans₁ ans₁' : Fin (savedCoinBudget c e keyC keyD n + 2) → BitString m) :
    let uO := xO • F.generator d
    let uP := xP • F.generator d
    let B := savedCoinBudget c e keyC keyD n
    let A := F.proxyWarrantDecodedForger d
      (savedCoinForger machine (encBitString m) c e keyC keyD n)
    (∑ gM : Fin (B + 2), if (Forking.onTapes (OracleComp.forkingAlgorithm
        (fun _ : Fin m => false) (B + 2)
        (F.forkProgE1 d A (uO, uP, xP) coins trs gM.val)) () ans₁ ans₁').isSome
      then (1 : ℝ≥0∞) else 0) ≤
    if (ofBits (F.proxyE1ExtractOf d machine c e keyC keyD n uO uP xP coins trs ans₁ ans₁') :
      ZMod (F.order d)) = xO then 1 else 0 := by
  intro uO uP B A
  by_cases hex : ∃ gM : Fin (B + 2), (Forking.onTapes (OracleComp.forkingAlgorithm
      (fun _ : Fin m => false) (B + 2)
      (F.forkProgE1 d A (uO, uP, xP) coins trs gM.val)) () ans₁ ans₁').isSome = true
  · obtain ⟨gM₀, hg₀⟩ := hex
    obtain ⟨hpos₀, hext₀⟩ := F.extractE1_of_onTapes d machine c e keyC keyD n hm xO xP coins trs
      gM₀ ans₁ ans₁' hg₀
    have huniq : ∀ gM : Fin (B + 2), gM ≠ gM₀ →
        (Forking.onTapes (OracleComp.forkingAlgorithm (fun _ : Fin m => false) (B + 2)
          (F.forkProgE1 d A (uO, uP, xP) coins trs gM.val)) () ans₁ ans₁').isSome = false := by
      intro gM hne
      rw [Bool.eq_false_iff]; intro ht
      have hpos := (F.extractE1_of_onTapes d machine c e keyC keyD n hm xO xP coins trs
        gM ans₁ ans₁' ht).1
      exact hne (Fin.ext (Option.some.inj (hpos.symm.trans hpos₀)))
    have hext : (ofBits (F.proxyE1ExtractOf d machine c e keyC keyD n uO uP xP coins trs
        ans₁ ans₁') : ZMod (F.order d)) = xO := hext₀
    rw [Finset.sum_eq_single gM₀ (fun gM _ hg => by simp only [huniq gM hg, ↓reduceIte,
        Bool.false_eq_true]) (fun h => absurd (Finset.mem_univ gM₀) h)]
    simp only [hg₀, ↓reduceIte, hext, le_rfl]
  · simp only [not_exists, Bool.not_eq_true] at hex
    have hz : (∑ gM : Fin (B + 2), if (Forking.onTapes (OracleComp.forkingAlgorithm
        (fun _ : Fin m => false) (B + 2)
        (F.forkProgE1 d A (uO, uP, xP) coins trs gM.val)) () ans₁ ans₁').isSome
        then (1 : ℝ≥0∞) else 0) = 0 :=
      Finset.sum_eq_zero fun gM _ => by simp only [hex gM, Bool.false_eq_true, ↓reduceIte]
    rw [hz]; exact zero_le

private theorem prob_forkE1_sum_le (d : F.Desc) {m k : ℕ} {Control : Type}
    (machine : Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD n : ℕ)
    (hm : 2 ^ m ≤ F.order d) (xO xP : ZMod (F.order d)) (coins : List Bool)
    (trs : List (List Bool × BitString m × List Bool))
    (htrs : savedCoinBudget c e keyC keyD n ≤ trs.length) :
    let uO := xO • F.generator d
    let uP := xP • F.generator d
    let B := savedCoinBudget c e keyC keyD n
    let A := F.proxyWarrantDecodedForger d
      (savedCoinForger machine (encBitString m) c e keyC keyD n)
    let keysWord := encProxyWarrantKeys
      ⟨F.encode d uO, F.encode d uP, F.toPrimeOrderGroupFamily.encScalar d xP⟩
    ∑ gM : Fin (B + 2),
        ((Forking.fork (PMF.pure ()) (OracleComp.forkingAlgorithm (fun _ : Fin m => false)
          (B + 2) (F.forkProgE1 d A (uO, uP, xP) coins trs gM.val))).map
          Option.isSome true).toReal ≤
      ((ProbComp.eval (F.proxyForkE1 machine c e keyC keyD m d n keysWord coins
        (trs.map transcriptWords))).map
        (fun s => decide ((ofBits s : ZMod (F.order d)) = xO)) true).toReal := by
  intro uO uP B A keysWord
  have hf_eq (gM : Fin (B + 2)) :
      (Forking.fork (PMF.pure ()) (OracleComp.forkingAlgorithm (fun _ : Fin m => false)
        (B + 2) (F.forkProgE1 d A (uO, uP, xP) coins trs gM.val))).map Option.isSome true =
      ((PMF.uniformOfFintype (Fin (B + 2) → BitString m)).bind fun ans₁ =>
        (PMF.uniformOfFintype (Fin (B + 2) → BitString m)).map fun ans₁' =>
          (Forking.onTapes (OracleComp.forkingAlgorithm (fun _ : Fin m => false) (B + 2)
            (F.forkProgE1 d A (uO, uP, xP) coins trs gM.val)) () ans₁ ans₁').isSome) true := by
    simp only [Forking.fork, PMF.map_bind, PMF.pure_bind, PMF.monad_bind_eq_bind,
      PMF.monad_pure_eq_pure, PMF.pure_map]; rfl
  have hsum_enn : ∑ gM : Fin (B + 2),
      (Forking.fork (PMF.pure ()) (OracleComp.forkingAlgorithm (fun _ : Fin m => false)
        (B + 2) (F.forkProgE1 d A (uO, uP, xP) coins trs gM.val))).map Option.isSome true ≤
      (ProbComp.eval (F.proxyForkE1 machine c e keyC keyD m d n keysWord coins
        (trs.map transcriptWords))).map
        (fun s => decide ((ofBits s : ZMod (F.order d)) = xO)) true := by
    have hev := F.eval_proxyForkE1_eq d machine c e keyC keyD n uO uP xP coins trs htrs
    dsimp only at hev
    simp_rw [hf_eq]
    rw [hev]
    simp only [PMF.map_bind, PMF.map_comp, PMF.bind_apply, Probability.PMF.map_apply_true]
    rw [← Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
    simp_rw [← Finset.mul_sum]
    refine Probability.PMF.tsum_mul_mono_support _ fun ans₁ _ => ?_
    rw [← Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
    simp_rw [← Finset.mul_sum]
    refine Probability.PMF.tsum_mul_mono_support _ fun ans₁' _ => ?_
    dsimp only [Function.comp_def, B, A, uO, uP]
    simp only [decide_eq_true_eq]
    exact F.sum_onTapes_forkE1_le d machine c e keyC keyD n hm xO xP coins trs ans₁ ans₁'
  ennreal_to_real at hsum_enn
  exact hsum_enn

private theorem prob_order1Hit_single_le (d : F.Desc) {m : ℕ}
    (A : Forger (F.Carrier d × F.Carrier d × ZMod (F.order d))
      (List Bool) (List Bool) (List Bool) (BitString m))
    {B : ℕ} (hcall : A.CallBounded B B)
    (keys : F.Carrier d × F.Carrier d × ZMod (F.order d)) (coins : A.Coins)
    (trs : List (List Bool × BitString m × List Bool)) (gM : Fin (B + 2)) :
    ((PMF.uniformOfFintype (Fin (B + 2) → BitString m)).map
        (F.order1HitAt d A keys coins trs gM) true).toReal ≤
      ((B + 2 : ℕ) : ℝ) / 2 ^ m +
        √(((B + 2 : ℕ) : ℝ) * ((Forking.fork (PMF.pure ()) (OracleComp.forkingAlgorithm
          (fun _ : Fin m => false) (B + 2)
          (F.forkProgE1 d A keys coins trs gM.val))).map Option.isSome true).toReal) := by
  have hacc : (PMF.uniformOfFintype (Fin (B + 2) → BitString m)).map
        (F.order1HitAt d A keys coins trs gM) true ≤
      (PMF.pure ()).bind (fun _ => ((OracleComp.interpret OracleComp.countingUniform
        (F.forkProgE1 d A keys coins trs gM.val ())).run 0).bind fun run =>
        PMF.pure (OracleComp.validIndex (B + 2) run.2
          (OracleComp.forkNamedPosition run)).isSome) true + 0 := by
    simp only [add_zero, PMF.pure_bind, OracleComp.run_interpret_countingUniform_eq
      (fun _ => false) _ (F.isQueryBounded_forkProgE1 d A hcall keys coins trs gM.val) 0,
      PMF.bind_map, zero_add]
    refine Probability.PMF.map_true_mono _ fun h _ hord => ?_
    simp only [order1HitAt, Bool.and_eq_true, decide_eq_true_eq] at hord
    obtain ⟨⟨⟨hw, hm₁⟩, hcM⟩, ⟨iW, hW, hlt⟩⟩ := hord
    have hlen := (F.isQueryBounded_typedProxyProgram d m A hcall keys coins
      trs).length_runWithAnswers_le (fun _ => false) (List.ofFn h)
    obtain ⟨iW₀, _, hW₀, _, _, hiW₀, _⟩ := F.runWithAnswers_typedProxyProgram d (fun _ => false)
      A keys coins trs (List.ofFn h) rfl hw
    have hiWeq : iW₀ = iW := Option.some.inj (hW₀.symm.trans hW)
    subst hiWeq
    have hiWq : iW₀ < B + 2 := hiW₀.trans_le hlen
    dsimp only [proxyRes] at hw hm₁ hcM hW hlt
    dsimp only [Function.comp_def]
    simp only [forkProgE1, OracleComp.runWithAnswers_bind, OracleComp.runWithAnswers_pure,
      List.append_nil, OracleComp.forkNamedPosition, OracleComp.runWithAnswersOutput]
    split_ifs with hif
    · rw [hW]
      simp only [OracleComp.validIndex, Option.bind_some, hiWq, hiW₀, and_self, ↓reduceDIte,
        Option.isSome_some]
    · exfalso; apply hif
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨⟨hw, hm₁⟩, hcM⟩, ⟨iW₀, hW, hlt⟩⟩
  have hle := OracleComp.toReal_le_add_sqrt_fork_of_le (PMF.pure ())
    (F.forkProgE1 d A keys coins trs gM.val) (fun _ => false)
    (fun _ => F.isQueryBounded_forkProgE1 d A hcall keys coins trs gM.val)
    ENNReal.zero_ne_top hacc le_rfl (PMF.apply_ne_top _ _)
  simpa [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using hle

private theorem prob_order1Hit_sum_le (d : F.Desc) {m k : ℕ} {Control : Type}
    (machine : Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD n : ℕ)
    (hm : 2 ^ m ≤ F.order d) (xO xP : ZMod (F.order d)) (coins : List Bool)
    (trs : List (List Bool × BitString m × List Bool))
    (htrs : savedCoinBudget c e keyC keyD n ≤ trs.length) :
    let uO := xO • F.generator d
    let uP := xP • F.generator d
    let B := savedCoinBudget c e keyC keyD n
    let A := F.proxyWarrantDecodedForger d
      (savedCoinForger machine (encBitString m) c e keyC keyD n)
    let keysWord := encProxyWarrantKeys
      ⟨F.encode d uO, F.encode d uP, F.toPrimeOrderGroupFamily.encScalar d xP⟩
    ∑ gM : Fin (B + 2), ((PMF.uniformOfFintype (Fin (B + 2) → BitString m)).map
        (F.order1HitAt d A (uO, uP, xP) coins trs gM) true).toReal ≤
      ((B + 2 : ℕ) : ℝ) ^ 2 / 2 ^ m +
        ((B + 2 : ℕ) : ℝ) * √((ProbComp.eval (F.proxyForkE1 machine c e keyC keyD m d n
          keysWord coins (trs.map transcriptWords))).map
          (fun s => decide ((ofBits s : ZMod (F.order d)) = xO)) true).toReal := by
  intro uO uP B A keysWord
  have hcall := F.callBounded_proxyWarrantDecodedForger d
    (callBounded_savedCoinForger machine (encBitString m) c e keyC keyD n)
  let frk : Fin (B + 2) → ℝ := fun gM =>
    ((Forking.fork (PMF.pure ()) (OracleComp.forkingAlgorithm (fun _ : Fin m => false)
      (B + 2) (F.forkProgE1 d A (uO, uP, xP) coins trs gM.val))).map Option.isSome true).toReal
  have hsum : ∑ gM : Fin (B + 2), ((PMF.uniformOfFintype (Fin (B + 2) → BitString m)).map
        (F.order1HitAt d A (uO, uP, xP) coins trs gM) true).toReal ≤
      ∑ gM : Fin (B + 2), (((B + 2 : ℕ) : ℝ) / 2 ^ m + √(((B + 2 : ℕ) : ℝ) * frk gM)) :=
    Finset.sum_le_sum fun gM _ =>
      F.prob_order1Hit_single_le d A hcall (uO, uP, xP) coins trs gM
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hsum
  have hconst : ((B + 2 : ℕ) : ℝ) * (((B + 2 : ℕ) : ℝ) / 2 ^ m) =
      ((B + 2 : ℕ) : ℝ) ^ 2 / 2 ^ m := by ring
  have hsqrt : ∑ gM : Fin (B + 2), √(((B + 2 : ℕ) : ℝ) * frk gM) ≤
      ((B + 2 : ℕ) : ℝ) * √((ProbComp.eval (F.proxyForkE1 machine c e keyC keyD m d n
        keysWord coins (trs.map transcriptWords))).map
        (fun s => decide ((ofBits s : ZMod (F.order d)) = xO)) true).toReal := by
    calc ∑ gM : Fin (B + 2), √(((B + 2 : ℕ) : ℝ) * frk gM)
        = √((B + 2 : ℕ) : ℝ) * ∑ gM : Fin (B + 2), √(frk gM) := by
          simp only [Real.sqrt_mul (Nat.cast_nonneg _), ← Finset.mul_sum]
      _ ≤ √((B + 2 : ℕ) : ℝ) * √(((B + 2 : ℕ) : ℝ) * ∑ gM : Fin (B + 2), frk gM) :=
          mul_le_mul_of_nonneg_left (fin_sum_sqrt_le frk fun _ => ENNReal.toReal_nonneg)
            (Real.sqrt_nonneg _)
      _ ≤ √((B + 2 : ℕ) : ℝ) * √(((B + 2 : ℕ) : ℝ) * ((ProbComp.eval
            (F.proxyForkE1 machine c e keyC keyD m d n keysWord coins
              (trs.map transcriptWords))).map
            (fun s => decide ((ofBits s : ZMod (F.order d)) = xO)) true).toReal) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
            (F.prob_forkE1_sum_le d machine c e keyC keyD n hm xO xP coins trs htrs)
            (Nat.cast_nonneg _))) (Real.sqrt_nonneg _)
      _ = ((B + 2 : ℕ) : ℝ) * √((ProbComp.eval (F.proxyForkE1 machine c e keyC keyD m d n
            keysWord coins (trs.map transcriptWords))).map
            (fun s => decide ((ofBits s : ZMod (F.order d)) = xO)) true).toReal := by
          rw [Real.sqrt_mul (Nat.cast_nonneg _), ← mul_assoc,
            Real.mul_self_sqrt (Nat.cast_nonneg _)]
  linarith [hsum, hconst, hsqrt]

private noncomputable def forkProgE2Patch (d : F.Desc) {m : ℕ}
    (A : Forger (F.Carrier d × F.Carrier d × ZMod (F.order d))
      (List Bool) (List Bool) (List Bool) (BitString m))
    (keys : F.Carrier d × F.Carrier d × ZMod (F.order d)) (coins : A.Coins)
    (samples : List (List Bool × BitString m × List Bool)) (gW : ℕ)
    (pre : List (BitString m)) (t : BitString m) :
    Unit → OracleComp (fun _ : List Bool => BitString m) (Option ℕ × ProxyOutcome m) :=
  fun _ => do
    let (out, _) ← (OracleComp.interpret (patchHandler gW pre t (fun _ => false))
      (F.typedProxyProgram d m A keys coins samples)).run 0
    let pos := if out.won && decide (out.posW = some gW) &&
        decide (∃ iM : ℕ, out.posM = some iM ∧ gW < iM)
      then out.posM.map (fun iM => iM - (gW + 1)) else none
    return (pos, out)

private theorem isQueryBounded_forkProgE2Patch (d : F.Desc) {m : ℕ}
    (A : Forger (F.Carrier d × F.Carrier d × ZMod (F.order d))
      (List Bool) (List Bool) (List Bool) (BitString m))
    {Qs Qro : ℕ} (hA : A.CallBounded Qs Qro)
    (keys : F.Carrier d × F.Carrier d × ZMod (F.order d)) (coins : A.Coins)
    (samples : List (List Bool × BitString m × List Bool)) (gW : ℕ)
    (pre : List (BitString m)) (t : BitString m) :
    (F.forkProgE2Patch d A keys coins samples gW pre t ()).IsQueryBounded (Qro + 2) := by
  have hb := F.isQueryBounded_typedProxyProgram d m A hA keys coins samples
  exact (OracleComp.IsCostBounded.bind (isQueryBounded_patch gW pre t _ hb)
    fun _ => .pure _ 0).mono (by simp)

private theorem patchAnswers_spliceTail_take {H : Type} {q : ℕ} (gW : Fin q)
    (pre r : Fin q → H) (t : H) :
    (spliceTail gW.val 0 (List.ofFn pre) t (List.ofFn r)).take q =
      List.ofFn (patchAnswers gW pre t r) := by
  have hsp : spliceTail gW.val 0 (List.ofFn pre) t (List.ofFn r) =
      (List.ofFn pre).take gW.val ++ t :: List.ofFn r := by
    unfold spliceTail
    simp only [List.drop_zero, Nat.zero_le, ↓reduceIte, List.append_assoc, List.singleton_append]
    by_cases h0 : 0 < gW.val
    · simp only [h0, ↓reduceIte]
    · have hz : gW.val = 0 := by omega
      simp [hz]
  rw [hsp, patchAnswers_take_eq gW pre t r, List.take_of_length_le (by simp)]

private theorem runWithAnswers_forkProgE2Patch_inner (d : F.Desc) {m : ℕ}
    (A : Forger (F.Carrier d × F.Carrier d × ZMod (F.order d))
      (List Bool) (List Bool) (List Bool) (BitString m))
    {B : ℕ} (hcall : A.CallBounded B B)
    (keys : F.Carrier d × F.Carrier d × ZMod (F.order d)) (coins : A.Coins)
    (samples : List (List Bool × BitString m × List Bool)) (gW : Fin (B + 2))
    (pre r : Fin (B + 2) → BitString m) (t : BitString m) :
    let full := OracleComp.runWithAnswers (fun _ => false)
      (F.typedProxyProgram d m A keys coins samples)
      (List.ofFn (patchAnswers gW pre t r))
    let patched := OracleComp.runWithAnswers (fun _ => false)
      ((OracleComp.interpret (patchHandler gW.val (List.ofFn pre) t (fun _ => false))
        (F.typedProxyProgram d m A keys coins samples)).run 0)
      (List.ofFn r)
    patched.1.1 = full.1 ∧ patched.2 = full.2.drop (gW.val + 1) := by
  have hgW : gW.val ≤ (List.ofFn pre).length := by simp [gW.isLt.le]
  have hb := F.isQueryBounded_typedProxyProgram d m A hcall keys coins samples
  rcases runWithAnswers_patchHandler gW.val (List.ofFn pre) hgW t (fun _ => false) hb 0
      (List.ofFn r) with ⟨h1, h2⟩
  have htake : (spliceTail gW.val 0 (List.ofFn pre) t (List.ofFn r)).take (B + 2) =
      (List.ofFn (patchAnswers gW pre t r)).take (B + 2) := by
    rw [patchAnswers_spliceTail_take, List.take_of_length_le (by simp)]
  have heq := runWithAnswers_eq_of_take (fun _ => false) hb htake
  rw [heq] at h1 h2
  exact ⟨h1, by simpa only [Nat.sub_zero] using h2⟩

private theorem listOfFn_splice_general {H : Type} {q : ℕ} (j : ℕ) (r r' : Fin q → H) :
    (List.ofFn r).take j ++ (List.ofFn r').drop j =
      List.ofFn (fun i : Fin q => if i.val < j then r i else r' i) := by
  have hl : ((List.ofFn r).take j ++ (List.ofFn r').drop j).length =
      (List.ofFn (fun i : Fin q => if i.val < j then r i else r' i)).length := by
    simp only [List.length_append, List.length_take, List.length_drop, List.length_ofFn]; omega
  refine List.ext_getElem hl fun i hi₁ hi₂ => ?_
  simp only [List.length_ofFn] at hi₂
  simp only [List.getElem_ofFn]
  by_cases hlt : i < j
  · have hlt' : i < ((List.ofFn r).take j).length := by simp [hlt, hi₂]
    rw [List.getElem_append_left hlt', List.getElem_take, List.getElem_ofFn]
    simp only [hlt, ↓reduceIte]
  · have hge : ((List.ofFn r).take j).length ≤ i := by simp; omega
    rw [List.getElem_append_right hge, List.getElem_drop, List.getElem_ofFn,
      ite_eq_right_iff.mpr fun h => absurd h hlt]
    exact congrArg r' (Fin.ext (by simp only [List.length_take, List.length_ofFn]; omega))

private noncomputable def proxyE2InnerOf (d : F.Desc) {m k : ℕ} {Control : Type}
    (machine : Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD n : ℕ)
    (uO uP : F.Carrier d) (xP : ZMod (F.order d)) (coins : List Bool)
    (trs : List (List Bool × BitString m × List Bool))
    (gW : Fin (savedCoinBudget c e keyC keyD n + 2))
    (pre r r' : Fin (savedCoinBudget c e keyC keyD n + 2) → BitString m)
    (t : BitString m) : List Bool × List Bool :=
  let Q := savedCoinBudget c e keyC keyD n + 2
  let A := F.proxyWarrantDecodedForger d
    (savedCoinForger machine (encBitString m) c e keyC keyD n)
  let outA := proxyForkOutWords Q
    (OracleComp.runWithAnswers (fun _ => false)
      (F.typedProxyProgram d m A (uO, uP, xP) coins trs)
      (List.ofFn (patchAnswers gW pre t r)))
  let j := outA.tagM - (gW.val + 2)
  let outB := proxyForkOutWords Q
    (OracleComp.runWithAnswers (fun _ => false)
      (F.typedProxyProgram d m A (uO, uP, xP) coins trs)
      (List.ofFn (patchAnswers gW pre t (fun i : Fin Q => if i.val < j then r i else r' i))))
  (outA.chalW, F.proxyExtractOriginalSk d outA.chalM outA.sigS outB.chalM outB.sigS)

private theorem eval_proxyForkInnerBranch_eq {k : ℕ} {Control : Type}
    (machine : Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD n m : ℕ)
    (d : F.Desc) (uO uP : F.Carrier d) (xP : ZMod (F.order d)) (coins : List Bool)
    (trs : List (List Bool × BitString m × List Bool))
    (htrs : savedCoinBudget c e keyC keyD n ≤ trs.length)
    (gW : Fin (savedCoinBudget c e keyC keyD n + 2))
    (pre : Fin (savedCoinBudget c e keyC keyD n + 2) → BitString m) (t : BitString m) :
    let keysWord := encProxyWarrantKeys
      ⟨F.encode d uO, F.encode d uP, F.toPrimeOrderGroupFamily.encScalar d xP⟩
    ProbComp.eval (F.proxyForkInnerBranch machine c e keyC keyD m d n keysWord coins
        (trs.map transcriptWords) gW.val ((List.ofFn pre).map List.ofFn) (List.ofFn t)) =
      ((PMF.uniformOfFintype (Fin (savedCoinBudget c e keyC keyD n + 2) → BitString m)).bind
        fun r =>
        (PMF.uniformOfFintype (Fin (savedCoinBudget c e keyC keyD n + 2) → BitString m)).map
          fun r' => F.proxyE2InnerOf d machine c e keyC keyD n uO uP xP coins trs gW
            pre r r' t) := by
  intro keysWord
  unfold proxyForkInnerBranch proxyForkPassWrap proxyE2InnerOf
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_replicate_sampleList,
    PMF.bind_map, Function.comp_def]
  refine congrArg _ (funext fun r => ?_)
  refine congrArg _ (funext fun r' => ?_)
  have hA : ((List.ofFn pre).map List.ofFn).take gW.val ++ List.ofFn t ::
      ((List.ofFn r).map List.ofFn).take (savedCoinBudget c e keyC keyD n + 2 - (gW.val + 1)) =
      (List.ofFn (patchAnswers gW pre t r)).map List.ofFn := by
    rw [patchWords_eq_listMap_ofFn, List.take_of_length_le (by simp)]
  rw [hA, F.eval_proxyForkPass machine c e keyC keyD n d uO uP xP coins trs htrs
    (patchAnswers gW pre t r) (fun _ => false), PMF.pure_bind]
  set outA := proxyForkOutWords (savedCoinBudget c e keyC keyD n + 2)
    (OracleComp.runWithAnswers (fun _ => false) (F.typedProxyProgram d m
      (F.proxyWarrantDecodedForger d (savedCoinForger machine (encBitString m) c e keyC keyD n))
      (uO, uP, xP) coins trs) (List.ofFn (patchAnswers gW pre t r)))
  let j := outA.tagM - (gW.val + 2)
  let rSplice : Fin (savedCoinBudget c e keyC keyD n + 2) → BitString m :=
    fun i => if i.val < j then r i else r' i
  have hsp : ((List.ofFn r).map List.ofFn).take j ++ ((List.ofFn r').map List.ofFn).drop j =
      (List.ofFn rSplice).map List.ofFn := by
    rw [← List.map_take, ← List.map_drop, ← List.map_append, listOfFn_splice_general]
  have hB : ((List.ofFn pre).map List.ofFn).take gW.val ++ List.ofFn t ::
      (((List.ofFn r).map List.ofFn).take j ++ ((List.ofFn r').map List.ofFn).drop j).take
        (savedCoinBudget c e keyC keyD n + 2 - (gW.val + 1)) =
      (List.ofFn (patchAnswers gW pre t rSplice)).map List.ofFn := by
    rw [hsp, patchWords_eq_listMap_ofFn, List.take_of_length_le (by simp)]
  rw [hB, F.eval_proxyForkPass machine c e keyC keyD n d uO uP xP coins trs htrs
    (patchAnswers gW pre t rSplice) (fun _ => false), PMF.pure_bind]
  rfl

private theorem eval_proxyForkE2_eq {k : ℕ} {Control : Type}
    (machine : Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD n m : ℕ)
    (d : F.Desc) (uO uP : F.Carrier d) (xP : ZMod (F.order d)) (coins : List Bool)
    (trs : List (List Bool × BitString m × List Bool))
    (htrs : savedCoinBudget c e keyC keyD n ≤ trs.length)
    (gW : Fin (savedCoinBudget c e keyC keyD n + 2)) :
    let keysWord := encProxyWarrantKeys
      ⟨F.encode d uO, F.encode d uP, F.toPrimeOrderGroupFamily.encScalar d xP⟩
    ProbComp.eval (F.proxyForkE2 machine c e keyC keyD m d n keysWord coins
        (trs.map transcriptWords) gW.val) =
      ((PMF.uniformOfFintype (Fin (savedCoinBudget c e keyC keyD n + 2) → BitString m)).bind
        fun pre =>
        (PMF.uniformOfFintype (BitString m)).bind fun t₁ =>
        (PMF.uniformOfFintype (BitString m)).bind fun t₂ =>
        (PMF.uniformOfFintype (Fin (savedCoinBudget c e keyC keyD n + 2) → BitString m)).bind
          fun r₁ =>
        (PMF.uniformOfFintype (Fin (savedCoinBudget c e keyC keyD n + 2) → BitString m)).bind
          fun r₁' =>
        (PMF.uniformOfFintype (Fin (savedCoinBudget c e keyC keyD n + 2) → BitString m)).bind
          fun r₂ =>
        (PMF.uniformOfFintype (Fin (savedCoinBudget c e keyC keyD n + 2) → BitString m)).map
          fun r₂' =>
          let p₁ := F.proxyE2InnerOf d machine c e keyC keyD n uO uP xP coins trs gW pre r₁ r₁' t₁
          let p₂ := F.proxyE2InnerOf d machine c e keyC keyD n uO uP xP coins trs gW pre r₂ r₂' t₂
          F.proxyExtractOriginalSk d p₁.1 p₁.2 p₂.1 p₂.2) := by
  intro keysWord
  unfold proxyForkE2
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_replicate_sampleList,
    BitString.eval_sampleList, BitString.uniformList, PMF.bind_map, Function.comp_def]
  refine congrArg _ (funext fun pre => ?_)
  refine congrArg _ (funext fun t₁ => ?_)
  refine congrArg _ (funext fun t₂ => ?_)
  rw [F.eval_proxyForkInnerBranch_eq machine c e keyC keyD n m d uO uP xP coins trs htrs gW
      pre t₁,
    F.eval_proxyForkInnerBranch_eq machine c e keyC keyD n m d uO uP xP coins trs htrs gW
      pre t₂]
  simp only [pmf_norm, Function.comp_def]
  rfl

private theorem forkProgE2Patch_valid_spec (d : F.Desc) {m : ℕ}
    (A : Forger (F.Carrier d × F.Carrier d × ZMod (F.order d))
      (List Bool) (List Bool) (List Bool) (BitString m))
    {B : ℕ} (hcall : A.CallBounded B B)
    (keys : F.Carrier d × F.Carrier d × ZMod (F.order d)) (coins : A.Coins)
    (samples : List (List Bool × BitString m × List Bool))
    (gW j : Fin (B + 2)) (pre r₀ : Fin (B + 2) → BitString m) (t : BitString m)
    (hsome : (OracleComp.forkingAlgorithm (fun _ : Fin m => false) (B + 2)
      (F.forkProgE2Patch d A keys coins samples gW.val (List.ofFn pre) t) () r₀).1 = some j) :
    let full := OracleComp.runWithAnswers (fun _ => false)
      (F.typedProxyProgram d m A keys coins samples)
      (List.ofFn (patchAnswers gW pre t r₀))
    let iM := j.val + (gW.val + 1)
    full.1.won = true ∧ full.1.posW = some gW.val ∧ full.1.posM = some iM ∧
      gW.val < iM ∧ iM < full.2.length ∧ iM < B + 2 := by
  simp only [OracleComp.forkingAlgorithm, forkProgE2Patch, OracleComp.runWithAnswers_bind,
    OracleComp.runWithAnswers_pure, List.append_nil,
    OracleComp.forkNamedPosition, OracleComp.runWithAnswersOutput] at hsome
  obtain ⟨hp, hlen⟩ := OracleComp.validIndex_eq_some hsome
  rcases F.runWithAnswers_forkProgE2Patch_inner d A hcall keys coins samples gW pre r₀ t with
    ⟨hval, hqs⟩
  rw [hval] at hp
  rw [hqs] at hlen
  split_ifs at hp with hc
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨hw, hW⟩, ⟨iM, hM, hlt⟩⟩ := hc
    rw [hM, Option.map_some] at hp
    have heq : iM - (gW.val + 1) = j.val := Option.some.inj hp
    have hiM_eq : iM = j.val + (gW.val + 1) := by omega
    subst hiM_eq
    have hiM_lt : j.val + (gW.val + 1) < (OracleComp.runWithAnswers (fun _ => false)
        (F.typedProxyProgram d m A keys coins samples)
        (List.ofFn (patchAnswers gW pre t r₀))).2.length := by
      rw [List.length_drop] at hlen; omega
    have hbd := (F.isQueryBounded_typedProxyProgram d m A hcall keys coins
      samples).length_runWithAnswers_le (fun _ => false)
      (List.ofFn (patchAnswers gW pre t r₀))
    exact ⟨hw, hW, hM, by omega, hiM_lt, hiM_lt.trans_le hbd⟩

private theorem take_patchAnswers_eq_pre {H : Type} {q : ℕ} (gW : Fin q)
    (pre : Fin q → H) (t : H) (r : Fin q → H) :
    (List.ofFn (patchAnswers gW pre t r)).take gW.val = (List.ofFn pre).take gW.val := by
  refine List.ext_getElem (by simp) fun i hi₁ _ => ?_
  simp only [List.length_take, List.length_ofFn, Nat.min_eq_left gW.isLt.le] at hi₁
  simp [List.getElem_take, List.getElem_ofFn, patchAnswers, hi₁]

private theorem take_patchAnswers_splice_eq {H : Type} {q : ℕ} (gW j : Fin q)
    (pre r r' : Fin q → H) (t : H) {iM : ℕ} (hiM : iM ≤ j.val + (gW.val + 1))
    (hle : iM ≤ q) :
    (List.ofFn (patchAnswers gW pre t r)).take iM =
      (List.ofFn (patchAnswers gW pre t (Probability.Forking.splice j r r'))).take iM := by
  refine List.ext_getElem (by simp) fun i hi₁ _ => ?_
  simp only [List.length_take, List.length_ofFn, Nat.min_eq_left hle] at hi₁
  simp only [List.getElem_take, List.getElem_ofFn, patchAnswers]
  split_ifs with h1 h2
  · rfl
  · rfl
  · have hltj : i - (gW.val + 1) < j.val := by omega
    simp [Probability.Forking.splice, Fin.lt_def, hltj]

private theorem patchRuns_field_eqs (d : F.Desc) {m k : ℕ} {Control : Type}
    (machine : Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD n : ℕ)
    (uO uP : F.Carrier d) (xP : ZMod (F.order d)) (coins : List Bool)
    (trs : List (List Bool × BitString m × List Bool))
    (gW j : Fin (savedCoinBudget c e keyC keyD n + 2))
    (pre r r' : Fin (savedCoinBudget c e keyC keyD n + 2) → BitString m) (t : BitString m) :
    let B := savedCoinBudget c e keyC keyD n
    let A := F.proxyWarrantDecodedForger d
      (savedCoinForger machine (encBitString m) c e keyC keyD n)
    let fullA := OracleComp.runWithAnswers (fun _ => false)
      (F.typedProxyProgram d m A (uO, uP, xP) coins trs) (List.ofFn (patchAnswers gW pre t r))
    let fullB := OracleComp.runWithAnswers (fun _ => false)
      (F.typedProxyProgram d m A (uO, uP, xP) coins trs)
      (List.ofFn (patchAnswers gW pre t (Probability.Forking.splice j r r')))
    let iM := j.val + (gW.val + 1)
    fullA.1.won = true → fullA.1.posW = some gW.val → fullA.1.posM = some iM → iM < B + 2 →
      fullB.1.won = true → fullB.1.posW = some gW.val → fullB.1.posM = some iM →
      fullA.2[gW.val]? = some (proxyHwPoint (fullA.1.warrant, F.encode d uP, fullA.1.commitK)) ∧
      fullA.1.chalW = t ∧ fullA.1.chalM = r j ∧ fullB.1.chalM = r' j ∧
      F.proxyVerifyWord (d, F.encode d uO, F.encode d uP,
        ⟨fullA.1.warrant, fullA.1.commitK, fullA.1.sigR, fullA.1.sigS⟩,
        List.ofFn t, List.ofFn (r j)) = true ∧
      F.proxyVerifyWord (d, F.encode d uO, F.encode d uP,
        ⟨fullA.1.warrant, fullA.1.commitK, fullA.1.sigR, fullB.1.sigS⟩,
        List.ofFn t, List.ofFn (r' j)) = true := by
  intro B A fullA fullB iM hwA hWA hMA hiMq hwB hWB hMB
  obtain ⟨iWA, iMA, hWA', hMA', -, -, -, hqWA, hqMA, hcWA, hcMA, hvA⟩ :=
    F.runWithAnswers_typedProxyProgram d (fun _ => false) A (uO, uP, xP) coins trs
      (List.ofFn (patchAnswers gW pre t r)) rfl hwA
  obtain ⟨iWB, iMB, hWB', hMB', -, -, -, hqWB, hqMB, hcWB, hcMB, hvB⟩ :=
    F.runWithAnswers_typedProxyProgram d (fun _ => false) A (uO, uP, xP) coins trs
      (List.ofFn (patchAnswers gW pre t (Probability.Forking.splice j r r'))) rfl hwB
  obtain rfl : iWA = gW.val := Option.some.inj (hWA'.symm.trans hWA)
  obtain rfl : iWB = gW.val := Option.some.inj (hWB'.symm.trans hWB)
  obtain rfl : iMA = iM := Option.some.inj (hMA'.symm.trans hMA)
  obtain rfl : iMB = iM := Option.some.inj (hMB'.symm.trans hMB)
  have htake : fullA.2.take (iM + 1) = fullB.2.take (iM + 1) :=
    OracleComp.take_runWithAnswers (fun _ => false) _
      (take_patchAnswers_splice_eq gW j pre r r' t le_rfl hiMq.le)
  have hqWeq : fullA.2[gW.val]? = fullB.2[gW.val]? := by
    simpa [List.getElem?_take, show gW.val < iM + 1 by omega] using congrArg (·[gW.val]?) htake
  have hqMeq : fullA.2[iM]? = fullB.2[iM]? := by
    simpa [List.getElem?_take] using congrArg (·[iM]?) htake
  have hwK := proxyHwPoint.injective (Option.some.inj (hqWA.symm.trans (hqWeq.trans hqWB)))
  have hmR := proxyHmPoint.injective (Option.some.inj (hqMA.symm.trans (hqMeq.trans hqMB)))
  have hw_eq : fullA.1.warrant = fullB.1.warrant := (Prod.mk.inj hwK).1
  have hK_eq : fullA.1.commitK = fullB.1.commitK := (Prod.mk.inj (Prod.mk.inj hwK).2).2
  have hmR₂ := (Prod.mk.inj (Prod.mk.inj hmR).2).2
  have hR_eq : fullA.1.sigR = fullB.1.sigR := (Prod.mk.inj hmR₂).2
  have hcWA_eq : fullA.1.chalW = t := by
    dsimp only [fullA] at hcWA ⊢
    rw [← hcWA, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
    simp only [gW.isLt, ↓reduceDIte, Option.getD_some, patchAnswers, lt_irrefl, ↓reduceIte]
  have hcWB_eq : fullB.1.chalW = t := by
    dsimp only [fullB] at hcWB ⊢
    rw [← hcWB, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
    simp only [gW.isLt, ↓reduceDIte, Option.getD_some, patchAnswers, lt_irrefl, ↓reduceIte]
  have hcMA_eq : fullA.1.chalM = r j := by
    dsimp only [fullA] at hcMA ⊢
    rw [← hcMA, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
    simp only [patchAnswers]
    split_ifs <;> try omega
    exact congrArg r (Fin.ext (by simp [iM]))
  have hcMB_eq : fullB.1.chalM = r' j := by
    dsimp only [fullB] at hcMB ⊢
    rw [← hcMB, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
    simp only [patchAnswers]
    split_ifs <;> try omega
    have hfin : (⟨iM - (gW.val + 1), by omega⟩ : Fin (B + 2)) = j := Fin.ext (by simp [iM])
    rw [hfin]; simp [Probability.Forking.splice]
  refine ⟨hqWA, hcWA_eq, hcMA_eq, hcMB_eq, ?_, ?_⟩
  · dsimp only [fullA] at hcWA_eq hcMA_eq hvA ⊢
    rw [hcWA_eq, hcMA_eq] at hvA; exact hvA
  · dsimp only [fullA, fullB] at hw_eq hK_eq hR_eq hcWB_eq hcMB_eq hvB ⊢
    rw [hcWB_eq, hcMB_eq, ← hw_eq, ← hK_eq, ← hR_eq] at hvB; exact hvB

private theorem extractInner_of_patchRuns (d : F.Desc) {m k : ℕ} {Control : Type}
    (machine : Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD n : ℕ)
    (hm : 2 ^ m ≤ F.order d) (xO xP : ZMod (F.order d)) (coins : List Bool)
    (trs : List (List Bool × BitString m × List Bool))
    (gW j : Fin (savedCoinBudget c e keyC keyD n + 2))
    (pre r r' : Fin (savedCoinBudget c e keyC keyD n + 2) → BitString m)
    (t : BitString m) (hne : r j ≠ r' j) :
    let B := savedCoinBudget c e keyC keyD n
    let A := F.proxyWarrantDecodedForger d
      (savedCoinForger machine (encBitString m) c e keyC keyD n)
    let uO := xO • F.generator d
    let uP := xP • F.generator d
    let fullA := OracleComp.runWithAnswers (fun _ => false)
      (F.typedProxyProgram d m A (uO, uP, xP) coins trs) (List.ofFn (patchAnswers gW pre t r))
    let fullB := OracleComp.runWithAnswers (fun _ => false)
      (F.typedProxyProgram d m A (uO, uP, xP) coins trs)
      (List.ofFn (patchAnswers gW pre t (Probability.Forking.splice j r r')))
    let iM := j.val + (gW.val + 1)
    fullA.1.won = true → fullA.1.posW = some gW.val → fullA.1.posM = some iM →
      iM < fullA.2.length → iM < B + 2 →
      fullB.1.won = true → fullB.1.posW = some gW.val → fullB.1.posM = some iM →
      let p := F.proxyE2InnerOf d machine c e keyC keyD n uO uP xP coins trs gW pre r r' t
      p.1 = List.ofFn t ∧
        ∃ K : F.Carrier d,
          (OracleComp.runWithAnswers (fun _ => false)
            (F.typedProxyProgram d m A (uO, uP, xP) coins trs) (List.ofFn pre)).2[gW.val]? =
            some (proxyHwPoint (fullA.1.warrant, F.encode d uP, F.encode d K)) ∧
          (ofBits p.2 : ZMod (F.order d)) • F.generator d =
            K + (ofBits (List.ofFn t) : ZMod (F.order d)) • uO + uP := by
  intro B A uO uP fullA fullB iM hwA hWA hMA hlenA hiMq hwB hWB hMB
  obtain ⟨hqWA, hcWA_eq, hcMA_eq, hcMB_eq, hvA', hvB'⟩ := F.patchRuns_field_eqs d machine c e keyC
    keyD n uO uP xP coins trs gW j pre r r' t hwA hWA hMA hiMq hwB hWB hMB
  obtain ⟨K, hKenc, hZ⟩ := F.extractInner_smul_eq d hm hne hvA' hvB'
  have hpreTake := OracleComp.take_runWithAnswers (fun _ => false)
    (F.typedProxyProgram d m A (uO, uP, xP) coins trs) (take_patchAnswers_eq_pre gW pre t r)
  have hpreQ : (OracleComp.runWithAnswers (fun _ => false)
      (F.typedProxyProgram d m A (uO, uP, xP) coins trs) (List.ofFn pre)).2[gW.val]? =
      some (proxyHwPoint (fullA.1.warrant, F.encode d uP, F.encode d K)) := by
    have hqeq : fullA.2[gW.val]? = (OracleComp.runWithAnswers (fun _ => false)
        (F.typedProxyProgram d m A (uO, uP, xP) coins trs) (List.ofFn pre)).2[gW.val]? := by
      have hg := congrArg (·[gW.val]?) hpreTake
      simpa only [List.getElem?_take, Nat.lt_succ_self, ↓reduceIte] using hg
    rw [← hqeq, hqWA, hKenc]
  have htag : (proxyForkOutWords (B + 2) fullA).tagM - (gW.val + 2) = j.val := by
    dsimp only [proxyForkOutWords]
    simp only [hwA, ↓reduceIte, hMA, OracleComp.validIndex, Option.bind_some]
    dsimp only [B, iM, fullA] at hiMq hlenA ⊢
    simp only [hiMq, hlenA, and_self, ↓reduceDIte, forkIndexCode]
    omega
  have hsp_fun : (fun i : Fin (B + 2) =>
      if i.val < (proxyForkOutWords (B + 2) fullA).tagM - (gW.val + 2) then r i else r' i) =
      Probability.Forking.splice j r r' := by
    funext i; rw [htag]; rfl
  refine ⟨?_, K, hpreQ, ?_⟩
  · dsimp only [proxyE2InnerOf, proxyForkOutWords, B, A, uO, uP]
    rw [hcWA_eq]
  · dsimp only [proxyE2InnerOf, B, A, uO, uP]
    rw [hsp_fun]
    dsimp only [proxyForkOutWords]
    rw [hcMA_eq, hcMB_eq]
    exact hZ

private noncomputable def onTapesE2 (d : F.Desc) {m : ℕ}
    (A : Forger (F.Carrier d × F.Carrier d × ZMod (F.order d))
      (List Bool) (List Bool) (List Bool) (BitString m))
    (keys : F.Carrier d × F.Carrier d × ZMod (F.order d)) (coins : A.Coins)
    (samples : List (List Bool × BitString m × List Bool))
    {q : ℕ} (gW : Fin q) (pre : Fin q → BitString m) (t : BitString m)
    (r r' : Fin q → BitString m) :=
  Forking.onTapes (OracleComp.forkingAlgorithm (fun _ : Fin m => false) q
    (F.forkProgE2Patch d A keys coins samples gW.val (List.ofFn pre) t)) () r r'

private theorem extractInner_of_onTapesE2 (d : F.Desc) {m k : ℕ} {Control : Type}
    (machine : Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD n : ℕ)
    (hm : 2 ^ m ≤ F.order d) (xO xP : ZMod (F.order d)) (coins : List Bool)
    (trs : List (List Bool × BitString m × List Bool))
    (gW : Fin (savedCoinBudget c e keyC keyD n + 2))
    (pre r r' : Fin (savedCoinBudget c e keyC keyD n + 2) → BitString m)
    (t : BitString m) :
    let A := F.proxyWarrantDecodedForger d
      (savedCoinForger machine (encBitString m) c e keyC keyD n)
    let uO := xO • F.generator d
    let uP := xP • F.generator d
    (F.onTapesE2 d A (uO, uP, xP) coins trs gW pre t r r').isSome = true →
      let p := F.proxyE2InnerOf d machine c e keyC keyD n uO uP xP coins trs gW pre r r' t
      p.1 = List.ofFn t ∧
        ∃ K : F.Carrier d,
          (OracleComp.runWithAnswers (fun _ => false)
            (F.typedProxyProgram d m A (uO, uP, xP) coins trs) (List.ofFn pre)).2[gW.val]? =
            some (proxyHwPoint (
              (OracleComp.runWithAnswers (fun _ => false)
                (F.typedProxyProgram d m A (uO, uP, xP) coins trs)
                (List.ofFn (patchAnswers gW pre t r))).1.warrant,
              F.encode d uP, F.encode d K)) ∧
          (ofBits p.2 : ZMod (F.order d)) • F.generator d =
            K + (ofBits (List.ofFn t) : ZMod (F.order d)) • uO + uP := by
  intro A uO uP hon
  have hcall := F.callBounded_proxyWarrantDecodedForger d
    (callBounded_savedCoinForger machine (encBitString m) c e keyC keyD n)
  rcases Option.isSome_iff_exists.mp hon with ⟨⟨j, r₁, r₂⟩, hpair⟩
  simp only [onTapesE2, Forking.onTapes] at hpair
  dsimp only [A] at *
  cases hidx : (OracleComp.forkingAlgorithm (fun _ : Fin m => false)
      (savedCoinBudget c e keyC keyD n + 2)
      (F.forkProgE2Patch d (F.proxyWarrantDecodedForger d
        (savedCoinForger machine (encBitString m) c e keyC keyD n))
        (uO, uP, xP) coins trs gW.val (List.ofFn pre) t) () r).1 with
  | none => simp only [hidx] at hpair; contradiction
  | some j₀ =>
    rw [hidx] at hpair; dsimp only at hpair
    split_ifs at hpair with hcond
    · obtain ⟨hj, -, -⟩ := Prod.mk.inj (Option.some.inj hpair)
      subst hj
      obtain ⟨hwA, hWA, hMA, -, hlenA, hiMq⟩ := F.forkProgE2Patch_valid_spec d _ hcall
        (uO, uP, xP) coins trs gW j₀ pre r t hidx
      obtain ⟨hwB, hWB, hMB, -, -, -⟩ := F.forkProgE2Patch_valid_spec d _ hcall
        (uO, uP, xP) coins trs gW j₀ pre (Forking.splice j₀ r r') t hcond.1
      exact F.extractInner_of_patchRuns d machine c e keyC keyD n hm xO xP coins trs gW j₀
        pre r r' t hcond.2 hwA hWA hMA hlenA hiMq hwB hWB hMB

private theorem extractE2_of_twice (d : F.Desc) {m k : ℕ} {Control : Type}
    (machine : Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD n : ℕ)
    (hm : 2 ^ m ≤ F.order d) (xO xP : ZMod (F.order d)) (coins : List Bool)
    (trs : List (List Bool × BitString m × List Bool))
    (gW : Fin (savedCoinBudget c e keyC keyD n + 2))
    (pre r₁ r₁' r₂ r₂' : Fin (savedCoinBudget c e keyC keyD n + 2) → BitString m)
    (t₁ t₂ : BitString m) (hne : t₁ ≠ t₂) :
    let A := F.proxyWarrantDecodedForger d
      (savedCoinForger machine (encBitString m) c e keyC keyD n)
    let uO := xO • F.generator d
    let uP := xP • F.generator d
    (F.onTapesE2 d A (uO, uP, xP) coins trs gW pre t₁ r₁ r₁').isSome = true →
    (F.onTapesE2 d A (uO, uP, xP) coins trs gW pre t₂ r₂ r₂').isSome = true →
      let p₁ := F.proxyE2InnerOf d machine c e keyC keyD n uO uP xP coins trs gW pre r₁ r₁' t₁
      let p₂ := F.proxyE2InnerOf d machine c e keyC keyD n uO uP xP coins trs gW pre r₂ r₂' t₂
      (ofBits (F.proxyExtractOriginalSk d p₁.1 p₁.2 p₂.1 p₂.2) : ZMod (F.order d)) = xO := by
  intro A uO uP h1 h2
  obtain ⟨hp1, K₁, hq1, hZ1⟩ := F.extractInner_of_onTapesE2 d machine c e keyC keyD n hm xO xP
    coins trs gW pre r₁ r₁' t₁ h1
  obtain ⟨hp2, K₂, hq2, hZ2⟩ := F.extractInner_of_onTapesE2 d machine c e keyC keyD n hm xO xP
    coins trs gW pre r₂ r₂' t₂ h2
  have hw := proxyHwPoint.injective (Option.some.inj (hq1.symm.trans hq2))
  have hK : K₁ = K₂ := F.encode_injective d (Prod.mk.inj (Prod.mk.inj hw).2).2
  subst hK
  dsimp only
  rw [hp1, hp2]
  exact F.smul_generator_injective d (F.extractE2_smul_eq d hm hne hZ1 hZ2)

private theorem twiceE2_le_eval_proxyForkE2 (d : F.Desc) {m k : ℕ} {Control : Type}
    (machine : Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD n : ℕ)
    (hm : 2 ^ m ≤ F.order d) (xO xP : ZMod (F.order d)) (coins : List Bool)
    (trs : List (List Bool × BitString m × List Bool))
    (htrs : savedCoinBudget c e keyC keyD n ≤ trs.length)
    (gW : Fin (savedCoinBudget c e keyC keyD n + 2)) :
    let Q := savedCoinBudget c e keyC keyD n + 2
    let uO := xO • F.generator d
    let uP := xP • F.generator d
    let A := F.proxyWarrantDecodedForger d
      (savedCoinForger machine (encBitString m) c e keyC keyD n)
    let keysWord := encProxyWarrantKeys
      ⟨F.encode d uO, F.encode d uP, F.toPrimeOrderGroupFamily.encScalar d xP⟩
    let first := PMF.uniformOfFintype (Fin Q → BitString m)
    let challenge : (Fin Q → BitString m) → PMF (BitString m) :=
      fun _ => PMF.uniformOfFintype (BitString m)
    let answer : (Fin Q → BitString m) → BitString m →
        PMF ((Fin Q → BitString m) × (Fin Q → BitString m)) :=
      fun _ _ => (PMF.uniformOfFintype (Fin Q → BitString m)).bind fun r =>
        (PMF.uniformOfFintype (Fin Q → BitString m)).map fun r' => (r, r')
    let ok : (Fin Q → BitString m) → BitString m →
        ((Fin Q → BitString m) × (Fin Q → BitString m)) → Bool :=
      fun pre t rr' => (F.onTapesE2 d A (uO, uP, xP) coins trs gW pre t rr'.1 rr'.2).isSome
    (Rewinding.twice first challenge answer ok true).toReal ≤
      ((ProbComp.eval (F.proxyForkE2 machine c e keyC keyD m d n keysWord coins
        (trs.map transcriptWords) gW.val)).map
        (fun s => decide ((ofBits s : ZMod (F.order d)) = xO)) true).toReal := by
  intro Q uO uP A keysWord first challenge answer ok
  have hle : Rewinding.twice first challenge answer ok true ≤
      (ProbComp.eval (F.proxyForkE2 machine c e keyC keyD m d n keysWord coins
        (trs.map transcriptWords) gW.val)).map
        (fun s => decide ((ofBits s : ZMod (F.order d)) = xO)) true := by
    have hev := F.eval_proxyForkE2_eq machine c e keyC keyD n m d uO uP xP coins trs htrs gW
    dsimp only at hev
    rw [hev]
    simp only [Rewinding.twice, first, challenge, answer, pmf_norm, PMF.bind_apply,
      Probability.PMF.map_apply_true]
    refine Probability.PMF.tsum_mul_mono_support _ fun pre _ => ?_
    refine Probability.PMF.tsum_mul_mono_support _ fun t₁ _ => ?_
    refine Probability.PMF.tsum_mul_mono_support _ fun t₂ _ => ?_
    refine Probability.PMF.tsum_mul_mono_support _ fun r₁ _ => ?_
    refine Probability.PMF.tsum_mul_mono_support _ fun r₁' _ => ?_
    refine Probability.PMF.tsum_mul_mono_support _ fun r₂ _ => ?_
    refine Probability.PMF.tsum_mul_mono_support _ fun r₂' _ => ?_
    by_cases hc : (ok pre t₁ (r₁, r₁') && ok pre t₂ (r₂, r₂') && (t₁ != t₂)) = true
    · simp only [Bool.and_eq_true, bne_iff_ne] at hc
      obtain ⟨⟨h1, h2⟩, hne⟩ := hc
      have hext : (ofBits (F.proxyExtractOriginalSk d
          (F.proxyE2InnerOf d machine c e keyC keyD n uO uP xP coins trs gW pre r₁ r₁' t₁).1
          (F.proxyE2InnerOf d machine c e keyC keyD n uO uP xP coins trs gW pre r₁ r₁' t₁).2
          (F.proxyE2InnerOf d machine c e keyC keyD n uO uP xP coins trs gW pre r₂ r₂' t₂).1
          (F.proxyE2InnerOf d machine c e keyC keyD n uO uP xP coins trs gW pre r₂ r₂' t₂).2) :
          ZMod (F.order d)) = xO :=
        F.extractE2_of_twice d machine c e keyC keyD n hm xO xP coins trs gW
          pre r₁ r₁' r₂ r₂' t₁ t₂ hne h1 h2
      simp only [h1, h2, bne_iff_ne.mpr hne, Bool.and_self, PMF.pure_apply, ↓reduceIte,
        decide_eq_true_eq, hext, le_rfl]
    · have hf : (ok pre t₁ (r₁, r₁') && ok pre t₂ (r₂, r₂') && (t₁ != t₂)) = false :=
        Bool.eq_false_iff.mpr hc
      rw [hf]
      simp only [PMF.pure_apply, Bool.true_eq_false, ↓reduceIte, zero_le]
  exact ENNReal.toReal_mono (PMF.apply_ne_top _ _) hle

private theorem prob_order2HitAt_patch_le (d : F.Desc) {m : ℕ}
    (A : Forger (F.Carrier d × F.Carrier d × ZMod (F.order d))
      (List Bool) (List Bool) (List Bool) (BitString m))
    {B : ℕ} (hcall : A.CallBounded B B)
    (keys : F.Carrier d × F.Carrier d × ZMod (F.order d)) (coins : A.Coins)
    (trs : List (List Bool × BitString m × List Bool))
    (gW : Fin (B + 2)) (pre : Fin (B + 2) → BitString m) (t : BitString m) :
    ((PMF.uniformOfFintype (Fin (B + 2) → BitString m)).map
        (fun r => F.order2HitAt d A keys coins trs gW (patchAnswers gW pre t r)) true).toReal ≤
      ((B + 2 : ℕ) : ℝ) / 2 ^ m +
        √(((B + 2 : ℕ) : ℝ) * ((Forking.fork (PMF.pure ()) (OracleComp.forkingAlgorithm
          (fun _ : Fin m => false) (B + 2)
          (F.forkProgE2Patch d A keys coins trs gW.val (List.ofFn pre) t))).map
          Option.isSome true).toReal) := by
  have hacc : (PMF.uniformOfFintype (Fin (B + 2) → BitString m)).map
        (fun r => F.order2HitAt d A keys coins trs gW (patchAnswers gW pre t r)) true ≤
      (PMF.pure ()).bind (fun _ => ((OracleComp.interpret OracleComp.countingUniform
        (F.forkProgE2Patch d A keys coins trs gW.val (List.ofFn pre) t ())).run 0).bind
        fun run => PMF.pure (OracleComp.validIndex (B + 2) run.2
          (OracleComp.forkNamedPosition run)).isSome) true + 0 := by
    simp only [add_zero, PMF.pure_bind, OracleComp.run_interpret_countingUniform_eq
      (fun _ => false) _
      (F.isQueryBounded_forkProgE2Patch d A hcall keys coins trs gW.val (List.ofFn pre) t) 0,
      PMF.bind_map, zero_add]
    refine Probability.PMF.map_true_mono _ fun r _ hord => ?_
    simp only [order2HitAt, Bool.and_eq_true, decide_eq_true_eq] at hord
    obtain ⟨⟨hw, hW⟩, ⟨iM, hM, hlt⟩⟩ := hord
    have hbd := (F.isQueryBounded_typedProxyProgram d m A hcall keys coins
      trs).length_runWithAnswers_le (fun _ => false) (List.ofFn (patchAnswers gW pre t r))
    obtain ⟨_, iM₀, _, hM₀, -, -, hiM₀, _⟩ := F.runWithAnswers_typedProxyProgram d (fun _ => false)
      A keys coins trs (List.ofFn (patchAnswers gW pre t r)) rfl hw
    have hiMeq : iM₀ = iM := Option.some.inj (hM₀.symm.trans hM)
    subst hiMeq
    have hiMq : iM₀ < B + 2 := hiM₀.trans_le hbd
    dsimp only [proxyRes] at hw hW hM hlt
    dsimp only [Function.comp_def]
    simp only [forkProgE2Patch, OracleComp.runWithAnswers_bind, OracleComp.runWithAnswers_pure,
      List.append_nil, OracleComp.forkNamedPosition, OracleComp.runWithAnswersOutput]
    rcases F.runWithAnswers_forkProgE2Patch_inner d A hcall keys coins trs gW pre r t with
      ⟨hval, hqs⟩
    rw [hval, hqs]
    split_ifs with hif
    · rw [hM, Option.map_some]
      simp only [OracleComp.validIndex, Option.bind_some]
      have hcnd : iM₀ - (gW.val + 1) < B + 2 ∧
          iM₀ - (gW.val + 1) < ((OracleComp.runWithAnswers (fun _ => false)
            (F.typedProxyProgram d m A keys coins trs)
            (List.ofFn (patchAnswers gW pre t r))).2.drop (gW.val + 1)).length := by
        rw [List.length_drop]; constructor <;> omega
      simp only [hcnd, and_self, ↓reduceDIte]
      rfl
    · exfalso; apply hif
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨hw, hW⟩, ⟨iM₀, hM, hlt⟩⟩
  have hle := OracleComp.toReal_le_add_sqrt_fork_of_le (PMF.pure ())
    (F.forkProgE2Patch d A keys coins trs gW.val (List.ofFn pre) t) (fun _ => false)
    (fun _ => F.isQueryBounded_forkProgE2Patch d A hcall keys coins trs gW.val (List.ofFn pre) t)
    ENNReal.zero_ne_top hacc le_rfl (PMF.apply_ne_top _ _)
  simpa [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using hle

private theorem prob_order2HitAt_avg_le (d : F.Desc) {m k : ℕ} {Control : Type}
    (machine : Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD n : ℕ)
    (uO uP : F.Carrier d) (xP : ZMod (F.order d)) (coins : List Bool)
    (trs : List (List Bool × BitString m × List Bool))
    (gW : Fin (savedCoinBudget c e keyC keyD n + 2)) :
    let B := savedCoinBudget c e keyC keyD n
    let A := F.proxyWarrantDecodedForger d
      (savedCoinForger machine (encBitString m) c e keyC keyD n)
    let first := PMF.uniformOfFintype (Fin (B + 2) → BitString m)
    let challenge : (Fin (B + 2) → BitString m) → PMF (BitString m) :=
      fun _ => PMF.uniformOfFintype (BitString m)
    let answer : (Fin (B + 2) → BitString m) → BitString m →
        PMF ((Fin (B + 2) → BitString m) × (Fin (B + 2) → BitString m)) :=
      fun _ _ => (PMF.uniformOfFintype (Fin (B + 2) → BitString m)).bind fun r =>
        (PMF.uniformOfFintype (Fin (B + 2) → BitString m)).map fun r' => (r, r')
    let ok : (Fin (B + 2) → BitString m) → BitString m →
        ((Fin (B + 2) → BitString m) × (Fin (B + 2) → BitString m)) → Bool :=
      fun pre t rr' => (F.onTapesE2 d A (uO, uP, xP) coins trs gW pre t rr'.1 rr'.2).isSome
    ((PMF.uniformOfFintype (Fin (B + 2) → BitString m)).map
        (F.order2HitAt d A (uO, uP, xP) coins trs gW) true).toReal ≤
      ((B + 2 : ℕ) : ℝ) / 2 ^ m +
        √(((B + 2 : ℕ) : ℝ) * (Rewinding.once first challenge answer ok true).toReal) := by
  intro B A first challenge answer ok
  have hcall := F.callBounded_proxyWarrantDecodedForger d
    (callBounded_savedCoinForger machine (encBitString m) c e keyC keyD n)
  let μ := first.bind fun pre => (PMF.uniformOfFintype (BitString m)).map fun t => (pre, t)
  have hmap : (PMF.uniformOfFintype (Fin (B + 2) → BitString m)).map
      (F.order2HitAt d A (uO, uP, xP) coins trs gW) true =
      (μ.bind fun pt => (PMF.uniformOfFintype (Fin (B + 2) → BitString m)).map
        (fun r => F.order2HitAt d A (uO, uP, xP) coins trs gW
          (patchAnswers gW pt.1 pt.2 r))) true := by
    rw [PMF.map, uniform_patchAnswers_bind gW]
    simp only [μ, first, pmf_norm, Function.comp_def]
    rfl
  let frk : (Fin (B + 2) → BitString m) × BitString m → ℝ := fun pt =>
    ((Forking.fork (PMF.pure ()) (OracleComp.forkingAlgorithm (fun _ : Fin m => false)
      (B + 2) (F.forkProgE2Patch d A (uO, uP, xP) coins trs gW.val (List.ofFn pt.1) pt.2))).map
      Option.isSome true).toReal
  have havg : ((PMF.uniformOfFintype (Fin (B + 2) → BitString m)).map
      (F.order2HitAt d A (uO, uP, xP) coins trs gW) true).toReal ≤
      ((B + 2 : ℕ) : ℝ) / 2 ^ m +
        √(∑ pt, (μ pt).toReal * (((B + 2 : ℕ) : ℝ) * frk pt)) := by
    rw [hmap, Probability.PMF.bind_apply_toReal]
    have hpt : ∑ pt, (μ pt).toReal * ((PMF.uniformOfFintype (Fin (B + 2) → BitString m)).map
        (fun r => F.order2HitAt d A (uO, uP, xP) coins trs gW
          (patchAnswers gW pt.1 pt.2 r)) true).toReal ≤
        ∑ pt, (μ pt).toReal * (((B + 2 : ℕ) : ℝ) / 2 ^ m + √(((B + 2 : ℕ) : ℝ) * frk pt)) :=
      Finset.sum_le_sum fun pt _ => mul_le_mul_of_nonneg_left
        (F.prob_order2HitAt_patch_le d A hcall (uO, uP, xP) coins trs gW pt.1 pt.2)
        ENNReal.toReal_nonneg
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, Probability.PMF.sum_toReal,
      one_mul] at hpt
    have hsq := tsum_sqrt_le μ (f := fun pt => ((B + 2 : ℕ) : ℝ) * frk pt)
      (B := (B + 2 : ℕ)) (fun _ => mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg)
      (fun _ => mul_le_of_le_one_right (Nat.cast_nonneg _)
        (Probability.PMF.toReal_apply_le_one _ _)) (Nat.cast_nonneg _)
    simp only [tsum_fintype] at hsq
    linarith [hpt, hsq]
  have heq : μ.bind (fun pt => (Forking.fork (PMF.pure ()) (OracleComp.forkingAlgorithm
      (fun _ : Fin m => false) (B + 2)
      (F.forkProgE2Patch d A (uO, uP, xP) coins trs gW.val (List.ofFn pt.1) pt.2))).map
      Option.isSome) = Rewinding.once first challenge answer ok := by
    simp only [μ, Rewinding.once, first, challenge, answer, ok, onTapesE2, Forking.fork, pmf_norm]
    rfl
  have honce :
      ∑ pt, (μ pt).toReal * frk pt = (Rewinding.once first challenge answer ok true).toReal := by
    rw [← heq, Probability.PMF.bind_apply_toReal]
  have hlin : ∑ pt, (μ pt).toReal * (((B + 2 : ℕ) : ℝ) * frk pt) =
      ((B + 2 : ℕ) : ℝ) * ∑ pt, (μ pt).toReal * frk pt := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun pt _ => by ring
  rwa [hlin, honce] at havg

private theorem prob_order2HitAt_le (d : F.Desc) {m k : ℕ} {Control : Type}
    (machine : Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD n : ℕ)
    (hm : 2 ^ m ≤ F.order d) (xO xP : ZMod (F.order d)) (coins : List Bool)
    (trs : List (List Bool × BitString m × List Bool))
    (htrs : savedCoinBudget c e keyC keyD n ≤ trs.length)
    (gW : Fin (savedCoinBudget c e keyC keyD n + 2)) :
    let B := savedCoinBudget c e keyC keyD n
    let uO := xO • F.generator d
    let uP := xP • F.generator d
    let A := F.proxyWarrantDecodedForger d
      (savedCoinForger machine (encBitString m) c e keyC keyD n)
    let keysWord := encProxyWarrantKeys
      ⟨F.encode d uO, F.encode d uP, F.toPrimeOrderGroupFamily.encScalar d xP⟩
    ((PMF.uniformOfFintype (Fin (B + 2) → BitString m)).map
        (F.order2HitAt d A (uO, uP, xP) coins trs gW) true).toReal ≤
      ((B + 2 : ℕ) : ℝ) / 2 ^ m +
        √(((B + 2 : ℕ) : ℝ) / 2 ^ m +
          ((B + 2 : ℕ) : ℝ) * √((ProbComp.eval (F.proxyForkE2 machine c e keyC keyD m d n
            keysWord coins (trs.map transcriptWords) gW.val)).map
            (fun s => decide ((ofBits s : ZMod (F.order d)) = xO)) true).toReal) := by
  intro B uO uP A keysWord
  let first := PMF.uniformOfFintype (Fin (B + 2) → BitString m)
  let challenge : (Fin (B + 2) → BitString m) → PMF (BitString m) :=
    fun _ => PMF.uniformOfFintype (BitString m)
  let answer : (Fin (B + 2) → BitString m) → BitString m →
      PMF ((Fin (B + 2) → BitString m) × (Fin (B + 2) → BitString m)) :=
    fun _ _ => (PMF.uniformOfFintype (Fin (B + 2) → BitString m)).bind fun r =>
      (PMF.uniformOfFintype (Fin (B + 2) → BitString m)).map fun r' => (r, r')
  let ok : (Fin (B + 2) → BitString m) → BitString m →
      ((Fin (B + 2) → BitString m) × (Fin (B + 2) → BitString m)) → Bool :=
    fun pre t rr' => (F.onTapesE2 d A (uO, uP, xP) coins trs gW pre t rr'.1 rr'.2).isSome
  have havg := F.prob_order2HitAt_avg_le d machine c e keyC keyD n uO uP xP coins trs gW
  have hrew := Rewinding.le_inv_add_sqrt_twice first answer ok
  have htw := F.twiceE2_le_eval_proxyForkE2 d machine c e keyC keyD n hm xO xP coins trs htrs gW
  have hcard : (1 : ℝ) / (Fintype.card (BitString m) : ℝ) = 1 / 2 ^ m := by
    simp [Fintype.card_bool, Fintype.card_fin]
  rw [hcard] at hrew
  have hmul : ((B + 2 : ℕ) : ℝ) * (Rewinding.once first challenge answer ok true).toReal ≤
      ((B + 2 : ℕ) : ℝ) / 2 ^ m +
        ((B + 2 : ℕ) : ℝ) * √((ProbComp.eval (F.proxyForkE2 machine c e keyC keyD m d n
          keysWord coins (trs.map transcriptWords) gW.val)).map
          (fun s => decide ((ofBits s : ZMod (F.order d)) = xO)) true).toReal := by
    calc ((B + 2 : ℕ) : ℝ) * (Rewinding.once first challenge answer ok true).toReal
        ≤ ((B + 2 : ℕ) : ℝ) *
            (1 / 2 ^ m + √(Rewinding.twice first challenge answer ok true).toReal) :=
          mul_le_mul_of_nonneg_left hrew (Nat.cast_nonneg _)
      _ ≤ ((B + 2 : ℕ) : ℝ) * (1 / 2 ^ m + √((ProbComp.eval (F.proxyForkE2 machine c e keyC keyD
            m d n keysWord coins (trs.map transcriptWords) gW.val)).map
            (fun s => decide ((ofBits s : ZMod (F.order d)) = xO)) true).toReal) :=
          mul_le_mul_of_nonneg_left (add_le_add le_rfl (Real.sqrt_le_sqrt htw)) (Nat.cast_nonneg _)
      _ = ((B + 2 : ℕ) : ℝ) / 2 ^ m + ((B + 2 : ℕ) : ℝ) * √((ProbComp.eval (F.proxyForkE2
            machine c e keyC keyD m d n keysWord coins (trs.map transcriptWords) gW.val)).map
            (fun s => decide ((ofBits s : ZMod (F.order d)) = xO)) true).toReal := by ring
  exact havg.trans (add_le_add le_rfl (Real.sqrt_le_sqrt hmul))

private theorem prob_order2Hit_sum_le (d : F.Desc) {m k : ℕ} {Control : Type}
    (machine : Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD n : ℕ)
    (hm : 2 ^ m ≤ F.order d) (xO xP : ZMod (F.order d)) (coins : List Bool)
    (trs : List (List Bool × BitString m × List Bool))
    (htrs : savedCoinBudget c e keyC keyD n ≤ trs.length) :
    let uO := xO • F.generator d
    let uP := xP • F.generator d
    let B := savedCoinBudget c e keyC keyD n
    let A := F.proxyWarrantDecodedForger d
      (savedCoinForger machine (encBitString m) c e keyC keyD n)
    let keysWord := encProxyWarrantKeys
      ⟨F.encode d uO, F.encode d uP, F.toPrimeOrderGroupFamily.encScalar d xP⟩
    ∑ gW : Fin (B + 2), ((PMF.uniformOfFintype (Fin (B + 2) → BitString m)).map
        (F.order2HitAt d A (uO, uP, xP) coins trs gW) true).toReal ≤
      ((B + 2 : ℕ) : ℝ) ^ 2 / 2 ^ m +
        √(((B + 2 : ℕ) : ℝ) ^ 3 / 2 ^ m +
          ((B + 2 : ℕ) : ℝ) ^ 2 *
            √(((B + 2 : ℕ) : ℝ) * ∑ gW : Fin (B + 2),
              ((ProbComp.eval (F.proxyForkE2 machine c e keyC keyD m d n keysWord coins
                (trs.map transcriptWords) gW.val)).map
                (fun s => decide ((ofBits s : ZMod (F.order d)) = xO)) true).toReal)) := by
  intro uO uP B A keysWord
  let wE2 : Fin (B + 2) → ℝ := fun gW =>
    ((ProbComp.eval (F.proxyForkE2 machine c e keyC keyD m d n keysWord coins
      (trs.map transcriptWords) gW.val)).map
      (fun s => decide ((ofBits s : ZMod (F.order d)) = xO)) true).toReal
  let inner : Fin (B + 2) → ℝ := fun gW =>
    ((B + 2 : ℕ) : ℝ) / 2 ^ m + ((B + 2 : ℕ) : ℝ) * √(wE2 gW)
  have hsum : ∑ gW : Fin (B + 2), ((PMF.uniformOfFintype (Fin (B + 2) → BitString m)).map
        (F.order2HitAt d A (uO, uP, xP) coins trs gW) true).toReal ≤
      ∑ gW : Fin (B + 2), (((B + 2 : ℕ) : ℝ) / 2 ^ m + √(inner gW)) :=
    Finset.sum_le_sum fun gW _ =>
      F.prob_order2HitAt_le d machine c e keyC keyD n hm xO xP coins trs htrs gW
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hsum
  have hconst : ((B + 2 : ℕ) : ℝ) * (((B + 2 : ℕ) : ℝ) / 2 ^ m) =
      ((B + 2 : ℕ) : ℝ) ^ 2 / 2 ^ m := by ring
  have hinner : ∑ gW : Fin (B + 2), inner gW ≤
      ((B + 2 : ℕ) : ℝ) ^ 2 / 2 ^ m +
        ((B + 2 : ℕ) : ℝ) * √(((B + 2 : ℕ) : ℝ) * ∑ gW : Fin (B + 2), wE2 gW) := by
    simp only [inner, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
      ← Finset.mul_sum]
    have hsq := fin_sum_sqrt_le wE2 fun _ => ENNReal.toReal_nonneg
    have hmul := mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg (B + 2))
    linarith [hconst]
  have hsqrt : ∑ gW : Fin (B + 2), √(inner gW) ≤
      √(((B + 2 : ℕ) : ℝ) ^ 3 / 2 ^ m + ((B + 2 : ℕ) : ℝ) ^ 2 *
        √(((B + 2 : ℕ) : ℝ) * ∑ gW : Fin (B + 2), wE2 gW)) := by
    calc ∑ gW : Fin (B + 2), √(inner gW)
        ≤ √(((B + 2 : ℕ) : ℝ) * ∑ gW : Fin (B + 2), inner gW) :=
          fin_sum_sqrt_le inner fun _ => by positivity
      _ ≤ √(((B + 2 : ℕ) : ℝ) * (((B + 2 : ℕ) : ℝ) ^ 2 / 2 ^ m +
            ((B + 2 : ℕ) : ℝ) * √(((B + 2 : ℕ) : ℝ) * ∑ gW : Fin (B + 2), wE2 gW))) :=
          Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hinner (Nat.cast_nonneg _))
      _ = √(((B + 2 : ℕ) : ℝ) ^ 3 / 2 ^ m + ((B + 2 : ℕ) : ℝ) ^ 2 *
            √(((B + 2 : ℕ) : ℝ) * ∑ gW : Fin (B + 2), wE2 gW)) := by
          congr 1; ring
  linarith [hsum, hconst, hsqrt]

/-! ### Reduction to `discreteLogGame` and asymptotic `ProxyWarrantEUFCMA` security -/

private noncomputable def proxySampleLaw (d : F.Desc) (n m B : ℕ) :
    PMF (ZMod (F.order d) × ZMod (F.order d) × List Bool ×
      List (List Bool × BitString m × List Bool)) :=
  (PMF.uniformOfFintype (ZMod (F.order d))).bind fun xO =>
    (PMF.uniformOfFintype (ZMod (F.order d))).bind fun xP =>
      (BitString.uniformList B).bind fun coins =>
        ((PMF.iid (Protocols.SigmaProtocol.simulateConversation
          (PrimeOrderGroupFamily.schnorrSampledSimulate n d (m := m))
          (xO • F.generator d)) (2 * B)).map List.ofFn).map
          fun trs => (xO, xP, coins, trs)

private theorem mem_support_proxySampleLaw {d : F.Desc} {n m B : ℕ}
    {s : ZMod (F.order d) × ZMod (F.order d) × List Bool ×
      List (List Bool × BitString m × List Bool)}
    (hs : s ∈ (F.proxySampleLaw d n m B).support) :
    B ≤ s.2.2.2.length := by
  simp only [proxySampleLaw, PMF.support_bind, Set.mem_iUnion, exists_prop] at hs
  rcases hs with ⟨_, _, _, _, _, _, hmap⟩
  rw [PMF.support_map, Set.mem_image] at hmap
  rcases hmap with ⟨trs, htrs, rfl⟩
  rw [PMF.support_map, Set.mem_image] at htrs
  rcases htrs with ⟨f, _, rfl⟩
  simp only [List.length_ofFn]
  omega

private theorem eval_headD_sampleList_one :
    (ProbComp.eval (BitString.sampleList 1)).map (fun l => l.headD false) =
      PMF.uniformOfFintype Bool := by
  rw [BitString.eval_sampleList, BitString.uniformList, PMF.map_comp]
  have heq : ((fun l : List Bool => l.headD false) ∘ List.ofFn (n := 1)) =
      fun b : BitString 1 => b 0 := by
    funext b; simp [List.headD]
  rw [heq, ← Probability.PMF.pi_uniformOfFintype]
  exact Probability.PMF.pi_map_eval (fun _ => PMF.uniformOfFintype Bool) 0

private theorem uniformList_one_bind_headD {α : Type*} (f : Bool → PMF α) :
    (BitString.uniformList 1).bind (fun bits => f (bits.headD false)) =
      (PMF.uniformOfFintype Bool).bind f := by
  rw [← eval_headD_sampleList_one, PMF.bind_map, BitString.eval_sampleList]; rfl

private theorem sum_fin_dyadic_lt {Q : ℕ} (f : ℕ → ℝ) :
    (∑ g : Fin (Probability.dyadicSize Q), if g.val < Q then f g.val else 0) =
      ∑ i : Fin Q, f i.val := by
  by_cases hQ : Q = 0
  · subst hQ; simp
  · have hQpos : 0 < Q := Nat.pos_of_ne_zero hQ
    have hDne : (Probability.dyadicSize Q : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (lt_of_lt_of_le hQpos (Probability.lt_dyadicSize Q).le).ne'
    have h := Probability.mul_uniform_eq_padded_ite Q (Probability.dyadicSize Q)
      hQpos (Probability.lt_dyadicSize Q).le f
    rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hQ), mul_div_cancel₀ _ hDne] at h
    exact h.symm

private noncomputable def proxyForkKeyGame {k : ℕ} {Control : Type}
    (machine : Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
    (width : ℕ → ℕ) (n : ℕ) (d : F.Desc) (keyLaw : PMF (List Bool × List Bool)) : Game :=
  let m := width n
  let budget := savedCoinBudget c e keyC keyD n
  let q := budget + 2
  (PMF.uniformOfFintype (ZMod (F.order d))).bind fun xO =>
    (ProbComp.eval (BitString.sampleList 1)).bind fun modeBits =>
      keyLaw.bind fun kp =>
        (ProbComp.eval (BitString.sampleList budget)).bind fun tape =>
          (ProbComp.eval (OracleComp.replicate (2 * budget)
            (F.schnorrSimulatedTranscript n d (F.encode d (xO • F.generator d)) m))).bind
              fun trs =>
            (ProbComp.eval (ProbComp.sampleDyadicIndex q)).bind fun g =>
              let keysWord := encProxyWarrantKeys
                { pkO := F.encode d (xO • F.generator d), pkP := kp.1, skP := kp.2 }
              let prog := if g < q then
                  if modeBits.headD false then
                    F.proxyForkE2 machine c e keyC keyD m d n keysWord tape trs g
                  else
                    F.proxyForkE1 machine c e keyC keyD m d n keysWord tape trs
                else pure []
              (ProbComp.eval prog).map fun s => decide ((ofBits s : ZMod (F.order d)) = xO)

private theorem discreteLogGame_proxyForkingAdversary_eq {k : ℕ} {Control : Type}
    (machine : Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
    (width : ℕ → ℕ) (n : ℕ) (d : F.Desc) :
    F.discreteLogGame (fun _ => PMF.pure d)
        (F.proxyForkingAdversary machine c e keyC keyD width) n =
      F.proxyForkKeyGame machine c e keyC keyD width n d
        (ProbComp.eval (F.schnorrSigKeyGen n d)) := by
  simp only [PrimeOrderGroupFamily.discreteLogGame, proxyForkingAdversary, proxyForkKeyGame,
    ProbComp.eval_bind, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind,
    PMF.pure_bind]
  simp only [← PMF.bind_pure_comp]
  rfl

private theorem ideal_proxyForkKeyGame_le_discreteLogGame {k : ℕ} {Control : Type}
    (machine : Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
    (width : ℕ → ℕ) (n : ℕ) (d : F.Desc) :
    (Game.succProbability (F.proxyForkKeyGame machine c e keyC keyD width n d
      (F.toPrimeOrderGroupFamily.schnorrIdealKeyGen d)) : ℝ) ≤
      (Game.succProbability (F.discreteLogGame (fun _ => PMF.pure d)
        (F.proxyForkingAdversary machine c e keyC keyD width) n) : ℝ) + 1 / 2 ^ n := by
  have hclose : CloseTo
      (F.proxyForkKeyGame machine c e keyC keyD width n d
        (F.toPrimeOrderGroupFamily.schnorrIdealKeyGen d))
      (F.discreteLogGame (fun _ => PMF.pure d)
        (F.proxyForkingAdversary machine c e keyC keyD width) n)
      (1 / 2 ^ n : ℝ≥0) := by
    rw [F.discreteLogGame_proxyForkingAdversary_eq]
    unfold proxyForkKeyGame
    peel_binds
    exact (F.toPrimeOrderGroupFamily.closeTo_schnorrSigKeyGen n d).bind_left _
  have hbound := Game.coe_succProbability_le_add_of_advantage_le
    (NNReal.coe_le_coe.mpr (Game.closeTo_iff_advantage_le.mp hclose))
  simpa only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_pow, NNReal.coe_ofNat] using hbound

private theorem ideal_proxyForkKeyGame_eq_bind_sampleLaw {k : ℕ} {Control : Type}
    (machine : Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
    (width : ℕ → ℕ) (n : ℕ) (d : F.Desc) :
    let m := width n
    let B := savedCoinBudget c e keyC keyD n
    let Q := B + 2
    let D := Probability.dyadicSize Q
    F.proxyForkKeyGame machine c e keyC keyD width n d
        (F.toPrimeOrderGroupFamily.schnorrIdealKeyGen d) =
      (F.proxySampleLaw d n m B).bind fun (xO, xP, tape, trs) =>
        (PMF.uniformOfFintype Bool).bind fun mode =>
          (PMF.uniformOfFintype (Fin D)).bind fun g =>
            let keysWord := encProxyWarrantKeys
              { pkO := F.encode d (xO • F.generator d),
                pkP := F.encode d (xP • F.generator d),
                skP := F.toPrimeOrderGroupFamily.encScalar d xP }
            let prog := if g.val < Q then
                if mode then
                  F.proxyForkE2 machine c e keyC keyD m d n keysWord tape
                    (trs.map transcriptWords) g.val
                else
                  F.proxyForkE1 machine c e keyC keyD m d n keysWord tape
                    (trs.map transcriptWords)
              else pure []
            (ProbComp.eval prog).map fun s => decide ((ofBits s : ZMod (F.order d)) = xO) := by
  intro m B Q D
  unfold proxyForkKeyGame proxySampleLaw PrimeOrderGroupFamily.schnorrIdealKeyGen
  simp only [BitString.eval_sampleList, eval_replicate_schnorrSimulatedTranscript,
    ProbComp.eval_sampleDyadicIndex, pmf_norm, Function.comp_def]
  pmf_swap
  symm
  rw [← uniformList_one_bind_headD]

private theorem sum_fin_dyadic_ite_le {Q : ℕ} (f g : ℕ → ℝ)
    (hfg : ∀ k, k < Q → f k = g k) (hg0 : ∀ k, ¬k < Q → 0 ≤ g k) :
    ∑ i : Fin Q, f i.val ≤ ∑ j : Fin (Probability.dyadicSize Q), g j.val := by
  rw [← sum_fin_dyadic_lt f]
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases hj : j.val < Q
  · simp only [hj, ↓reduceIte, hfg j.val hj, le_rfl]
  · simp only [hj, ↓reduceIte]; exact hg0 j.val hj

private theorem ideal_fork_pt_le {k : ℕ} {Control : Type}
    (machine : Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD m n Q : ℕ)
    (d : F.Desc) (xO xP : ZMod (F.order d)) (tape : List Bool)
    (trs : List (List Bool × BitString m × List Bool)) :
    let D := Probability.dyadicSize Q
    let keysWord := encProxyWarrantKeys
      { pkO := F.encode d (xO • F.generator d),
        pkP := F.encode d (xP • F.generator d),
        skP := F.toPrimeOrderGroupFamily.encScalar d xP }
    let wE1 := (((ProbComp.eval (F.proxyForkE1 machine c e keyC keyD m d n keysWord
      tape (trs.map transcriptWords))).map
      (fun s => decide ((ofBits s : ZMod (F.order d)) = xO))) true).toReal
    let wE2 := fun gW : Fin Q => (((ProbComp.eval (F.proxyForkE2 machine c e keyC keyD m d n
      keysWord tape (trs.map transcriptWords) gW.val)).map
      (fun s => decide ((ofBits s : ZMod (F.order d)) = xO))) true).toReal
    (Q : ℝ) / (2 * D : ℝ) * wE1 + 1 / (2 * D : ℝ) * ∑ gW : Fin Q, wE2 gW ≤
      (((PMF.uniformOfFintype Bool).bind fun mode =>
        (PMF.uniformOfFintype (Fin D)).bind fun g =>
          (ProbComp.eval (if g.val < Q then
            if mode then
              F.proxyForkE2 machine c e keyC keyD m d n keysWord
                tape (trs.map transcriptWords) g.val
            else
              F.proxyForkE1 machine c e keyC keyD m d n keysWord
                tape (trs.map transcriptWords)
            else pure [])).map
            (fun s => decide ((ofBits s : ZMod (F.order d)) = xO))) true).toReal := by
  intro D keysWord wE1 wE2
  rw [Probability.PMF.bind_apply_toReal, Fintype.sum_bool]
  ennreal_to_real
  simp only [PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat,
    Probability.PMF.bind_apply_toReal, Fintype.card_fin, ← Finset.mul_sum, ↓reduceIte,
    Bool.false_eq_true]
  have hsumT : ∑ gW : Fin Q, wE2 gW ≤
      ∑ g : Fin D, (((ProbComp.eval (if g.val < Q then
        F.proxyForkE2 machine c e keyC keyD m d n keysWord
          tape (trs.map transcriptWords) g.val
        else pure [])).map
        (fun s => decide ((ofBits s : ZMod (F.order d)) = xO))) true).toReal :=
    sum_fin_dyadic_ite_le
      (fun k => (((ProbComp.eval (F.proxyForkE2 machine c e keyC keyD m d n keysWord
        tape (trs.map transcriptWords) k)).map
        (fun s => decide ((ofBits s : ZMod (F.order d)) = xO))) true).toReal)
      (fun k => (((ProbComp.eval (if k < Q then
        F.proxyForkE2 machine c e keyC keyD m d n keysWord
          tape (trs.map transcriptWords) k
        else pure [])).map
        (fun s => decide ((ofBits s : ZMod (F.order d)) = xO))) true).toReal)
      (fun k hk => by simp [hk]) fun _ _ => ENNReal.toReal_nonneg
  have hsumF : (Q : ℝ) * wE1 ≤
      ∑ g : Fin D, (((ProbComp.eval (if g.val < Q then
        F.proxyForkE1 machine c e keyC keyD m d n keysWord
          tape (trs.map transcriptWords)
        else pure [])).map
        (fun s => decide ((ofBits s : ZMod (F.order d)) = xO))) true).toReal := by
    have hconst : (Q : ℝ) * wE1 = ∑ _ : Fin Q, wE1 := by
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    rw [hconst]
    exact sum_fin_dyadic_ite_le (fun _ => wE1)
      (fun k => (((ProbComp.eval (if k < Q then
        F.proxyForkE1 machine c e keyC keyD m d n keysWord
          tape (trs.map transcriptWords)
        else pure [])).map
        (fun s => decide ((ofBits s : ZMod (F.order d)) = xO))) true).toReal)
      (fun k hk => by simp [wE1, hk]) fun _ _ => ENNReal.toReal_nonneg
  have hcomb := add_le_add
    (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hsumT (inv_nonneg.mpr (Nat.cast_nonneg D)))
      (by norm_num : (0 : ℝ) ≤ 2⁻¹))
    (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hsumF (inv_nonneg.mpr (Nat.cast_nonneg D)))
      (by norm_num : (0 : ℝ) ≤ 2⁻¹))
  rw [show (Q : ℝ) / (2 * D : ℝ) * wE1 + 1 / (2 * D : ℝ) * ∑ gW : Fin Q, wE2 gW =
      2⁻¹ * ((D : ℝ)⁻¹ * ∑ gW : Fin Q, wE2 gW) +
        2⁻¹ * ((D : ℝ)⁻¹ * ((Q : ℝ) * wE1)) by ring]
  exact hcomb.trans_eq (by simp [ENNReal.toReal_inv])

private theorem proxySampleLaw_ideal_lower_bounds {k : ℕ} {Control : Type}
    (machine : Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
    (width : ℕ → ℕ) (n : ℕ) (d : F.Desc) :
    let m := width n
    let B := savedCoinBudget c e keyC keyD n
    let Q := B + 2
    let wAdv := (Game.succProbability (F.proxyForkKeyGame machine c e keyC keyD width n d
      (F.toPrimeOrderGroupFamily.schnorrIdealKeyGen d)) : ℝ)
    let wE1 : ZMod (F.order d) × ZMod (F.order d) × List Bool ×
        List (List Bool × BitString m × List Bool) → ℝ :=
      fun (xO, xP, tape, trs) =>
        ((ProbComp.eval (F.proxyForkE1 machine c e keyC keyD m d n (encProxyWarrantKeys
          ⟨F.encode d (xO • F.generator d), F.encode d (xP • F.generator d),
            F.toPrimeOrderGroupFamily.encScalar d xP⟩)
          tape (trs.map transcriptWords))).map
          (fun s => decide ((ofBits s : ZMod (F.order d)) = xO)) true).toReal
    let wE2 : ZMod (F.order d) × ZMod (F.order d) × List Bool ×
        List (List Bool × BitString m × List Bool) → Fin Q → ℝ :=
      fun (xO, xP, tape, trs) gW =>
        ((ProbComp.eval (F.proxyForkE2 machine c e keyC keyD m d n (encProxyWarrantKeys
          ⟨F.encode d (xO • F.generator d), F.encode d (xP • F.generator d),
            F.toPrimeOrderGroupFamily.encScalar d xP⟩)
          tape (trs.map transcriptWords) gW.val)).map
          (fun s => decide ((ofBits s : ZMod (F.order d)) = xO)) true).toReal
    (∑' s, (F.proxySampleLaw d n m B s).toReal * wE1 s) ≤ 6 * wAdv ∧
      (∑' s, (F.proxySampleLaw d n m B s).toReal * ∑ gW : Fin Q, wE2 s gW) ≤
        6 * (Q : ℝ) * wAdv := by
  intro m B Q wAdv wE1 wE2
  let D := Probability.dyadicSize Q
  have hQpos : (0 : ℝ) < Q := by positivity
  have h2D_le : (2 * D : ℝ) ≤ 6 * Q := by
    have hd := Probability.dyadicSize_le Q
    exact_mod_cast (by dsimp only [Q, D] at hd ⊢; omega : 2 * D ≤ 6 * Q)
  let inner : ZMod (F.order d) × ZMod (F.order d) × List Bool ×
      List (List Bool × BitString m × List Bool) → ℝ :=
    fun (xO, xP, tape, trs) => (Q : ℝ) / (2 * D : ℝ) * wE1 (xO, xP, tape, trs) +
      (1 / (2 * D : ℝ)) * ∑ gW : Fin Q, wE2 (xO, xP, tape, trs) gW
  have hs1 := Probability.PMF.summable_toReal_mul_of_abs_le (F.proxySampleLaw d n m B) wE1 (C := 1)
    fun ⟨_, _, _, _⟩ _ => by
      rw [abs_of_nonneg ENNReal.toReal_nonneg]; exact Probability.PMF.toReal_apply_le_one _ _
  have hs2 := Probability.PMF.summable_toReal_mul_of_abs_le (F.proxySampleLaw d n m B)
    (fun s => ∑ gW : Fin Q, wE2 s gW) (C := Q) fun ⟨_, _, _, _⟩ _ => by
    rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)]
    exact (Finset.sum_le_sum fun gW _ =>
      Probability.PMF.toReal_apply_le_one _ true (α := Bool)).trans_eq (by simp)
  have hfun : (fun s => (F.proxySampleLaw d n m B s).toReal * inner s) =
      fun s => ((Q : ℝ) / (2 * D : ℝ)) * ((F.proxySampleLaw d n m B s).toReal * wE1 s) +
        (1 / (2 * D : ℝ)) * ((F.proxySampleLaw d n m B s).toReal * ∑ gW : Fin Q, wE2 s gW) := by
    funext s; simp only [inner]; ring
  have hid_le : (∑' s, (F.proxySampleLaw d n m B s).toReal * inner s) ≤ wAdv := by
    dsimp only [wAdv]
    rw [Game.coe_succProbability, F.ideal_proxyForkKeyGame_eq_bind_sampleLaw,
      Probability.PMF.bind_apply_toReal_tsum]
    refine Summable.tsum_le_tsum (fun ⟨xO, xP, tape, trs⟩ => mul_le_mul_of_nonneg_left
        (F.ideal_fork_pt_le machine c e keyC keyD m n Q d xO xP tape trs) ENNReal.toReal_nonneg)
      (hfun ▸ (hs1.mul_left _).add (hs2.mul_left _))
      (Probability.PMF.summable_toReal_mul_of_abs_le _ _ (C := 1) fun _ _ => by
        rw [abs_of_nonneg ENNReal.toReal_nonneg]; exact Probability.PMF.toReal_apply_le_one _ _)
  rw [hfun, (hs1.mul_left _).tsum_add (hs2.mul_left _), tsum_mul_left, tsum_mul_left] at hid_le
  have h10 : 0 ≤ ((Q : ℝ) / (2 * D : ℝ)) * ∑' s, (F.proxySampleLaw d n m B s).toReal * wE1 s :=
    mul_nonneg (by positivity) (tsum_nonneg fun _ => mul_nonneg ENNReal.toReal_nonneg
      ENNReal.toReal_nonneg)
  have h20 : 0 ≤ (1 / (2 * D : ℝ)) *
      ∑' s, (F.proxySampleLaw d n m B s).toReal * ∑ gW : Fin Q, wE2 s gW :=
    mul_nonneg (by positivity) (tsum_nonneg fun _ => mul_nonneg ENNReal.toReal_nonneg
      (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg))
  have hD0 : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Probability.dyadicSize_pos Q).ne'
  refine ⟨?_, ?_⟩
  · have hq : ((Q : ℝ) / (2 * D : ℝ)) *
        ∑' s, (F.proxySampleLaw d n m B s).toReal * wE1 s ≤ wAdv := by linarith
    have hmul : (Q : ℝ) * ∑' s, (F.proxySampleLaw d n m B s).toReal * wE1 s ≤
        (2 * D : ℝ) * wAdv :=
      (le_of_eq (by field_simp [hD0])).trans (mul_le_mul_of_nonneg_left hq (by positivity))
    exact le_of_mul_le_mul_left
      (hmul.trans ((mul_le_mul_of_nonneg_right h2D_le (by positivity : 0 ≤ wAdv)).trans_eq
        (by ring))) hQpos
  · have hq : (1 / (2 * D : ℝ)) *
        ∑' s, (F.proxySampleLaw d n m B s).toReal * ∑ gW : Fin Q, wE2 s gW ≤ wAdv := by linarith
    have hmul : ∑' s, (F.proxySampleLaw d n m B s).toReal * ∑ gW : Fin Q, wE2 s gW ≤
        (2 * D : ℝ) * wAdv :=
      (le_of_eq (by field_simp [hD0])).trans (mul_le_mul_of_nonneg_left hq (by positivity))
    exact hmul.trans (mul_le_mul_of_nonneg_right h2D_le (by positivity : 0 ≤ wAdv))

private theorem wonProb_proxySample_le {k : ℕ} {Control : Type}
    (machine : Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD n : ℕ)
    (d : F.Desc) {m : ℕ} (hm : 2 ^ m ≤ F.order d)
    {s : ZMod (F.order d) × ZMod (F.order d) × List Bool ×
      List (List Bool × BitString m × List Bool)}
    (hs : s ∈ (F.proxySampleLaw d n m (savedCoinBudget c e keyC keyD n)).support) :
    let (xO, xP, coins, trs) := s
    let B := savedCoinBudget c e keyC keyD n
    let A := F.proxyWarrantDecodedForger d
      (savedCoinForger machine (encBitString m) c e keyC keyD n)
    let keysWord := encProxyWarrantKeys
      ⟨F.encode d (xO • F.generator d), F.encode d (xP • F.generator d),
        F.toPrimeOrderGroupFamily.encScalar d xP⟩
    (((OracleComp.interpret OracleComp.countingUniform
        (F.typedProxyProgram d m A (xO • F.generator d, xP • F.generator d, xP) coins trs)).run
        0).map (fun r => r.1.won) true).toReal ≤
      ((B + 2 : ℕ) : ℝ) / 2 ^ m + 2 * ((B + 2 : ℕ) : ℝ) ^ 2 / 2 ^ m +
        ((B + 2 : ℕ) : ℝ) * √((ProbComp.eval (F.proxyForkE1 machine c e keyC keyD m d n
          keysWord coins (trs.map transcriptWords))).map
          (fun g => decide ((ofBits g : ZMod (F.order d)) = xO)) true).toReal +
        √(((B + 2 : ℕ) : ℝ) ^ 3 / 2 ^ m + ((B + 2 : ℕ) : ℝ) ^ 2 *
          √(((B + 2 : ℕ) : ℝ) * ∑ gW : Fin (B + 2),
            ((ProbComp.eval (F.proxyForkE2 machine c e keyC keyD m d n
              keysWord coins (trs.map transcriptWords) gW.val)).map
              (fun g => decide ((ofBits g : ZMod (F.order d)) = xO)) true).toReal)) := by
  rcases s with ⟨xO, xP, coins, trs⟩
  dsimp only
  have htrs := F.mem_support_proxySampleLaw hs
  have hcall := F.callBounded_proxyWarrantDecodedForger d
    (callBounded_savedCoinForger machine (encBitString m) c e keyC keyD n)
  have hqb := F.isQueryBounded_typedProxyProgram d m
    (F.proxyWarrantDecodedForger d (savedCoinForger machine (encBitString m) c e keyC keyD n))
    hcall (xO • F.generator d, xP • F.generator d, xP) coins trs
  have hwon := F.prob_typedProxy_won_le d
    (F.proxyWarrantDecodedForger d (savedCoinForger machine (encBitString m) c e keyC keyD n))
    (xO • F.generator d, xP • F.generator d, xP) coins trs hqb
  have he1 := F.prob_order1Hit_sum_le d machine c e keyC keyD n hm xO xP coins trs htrs
  have he2 := F.prob_order2Hit_sum_le d machine c e keyC keyD n hm xO xP coins trs htrs
  dsimp only at he1 he2
  have htwo : ((savedCoinBudget c e keyC keyD n + 2 : ℕ) : ℝ) ^ 2 / 2 ^ m +
      ((savedCoinBudget c e keyC keyD n + 2 : ℕ) : ℝ) ^ 2 / 2 ^ m =
      2 * ((savedCoinBudget c e keyC keyD n + 2 : ℕ) : ℝ) ^ 2 / 2 ^ m := by ring
  linarith [hwon, he1, he2, htwo]

private theorem proxy_e2_inner_le (Q m : ℕ) (x : ℝ) (hxQ : x ≤ Q) :
    (Q : ℝ) ^ 3 / 2 ^ m + (Q : ℝ) ^ 2 * √((Q : ℝ) * x) ≤ 2 * (Q : ℝ) ^ 3 := by
  have hpow : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
  have hdiv : (Q : ℝ) ^ 3 / 2 ^ m ≤ (Q : ℝ) ^ 3 := div_le_self (by positivity) hpow
  have hprod : (Q : ℝ) * x ≤ (Q : ℝ) ^ 2 := by
    calc (Q : ℝ) * x ≤ (Q : ℝ) * Q := mul_le_mul_of_nonneg_left hxQ (Nat.cast_nonneg _)
      _ = (Q : ℝ) ^ 2 := by ring
  have hsq : √((Q : ℝ) * x) ≤ Q :=
    (Real.sqrt_le_sqrt hprod).trans_eq (Real.sqrt_sq (Nat.cast_nonneg _))
  have hmul : (Q : ℝ) ^ 2 * √((Q : ℝ) * x) ≤ (Q : ℝ) ^ 3 := by
    calc (Q : ℝ) ^ 2 * √((Q : ℝ) * x) ≤ (Q : ℝ) ^ 2 * Q :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = (Q : ℝ) ^ 3 := by ring
  linarith

private theorem tsum_nested_sqrt_e2_le {α : Type*} (μ : PMF α) (Q : ℕ) {m : ℕ}
    (wE2 : α → Fin Q → ℝ) (h0 : ∀ s gW, 0 ≤ wE2 s gW) (h1 : ∀ s gW, wE2 s gW ≤ 1)
    {W : ℝ} (hW : (∑' s, (μ s).toReal * ∑ gW : Fin Q, wE2 s gW) ≤ W) :
    (∑' s, (μ s).toReal * √((Q : ℝ) ^ 3 / 2 ^ m +
        (Q : ℝ) ^ 2 * √((Q : ℝ) * ∑ gW : Fin Q, wE2 s gW))) ≤
      √((Q : ℝ) ^ 3 / 2 ^ m + (Q : ℝ) ^ 2 * √((Q : ℝ) * W)) := by
  have hsum_le (s : α) : ∑ gW : Fin Q, wE2 s gW ≤ Q :=
    (Finset.sum_le_sum (s := Finset.univ) fun gW _ => h1 s gW).trans_eq (by simp)
  have hmid0 (s : α) : 0 ≤ (Q : ℝ) * ∑ gW : Fin Q, wE2 s gW :=
    mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun gW _ => h0 s gW)
  have hmidB (s : α) : (Q : ℝ) * ∑ gW : Fin Q, wE2 s gW ≤ (Q : ℝ) ^ 2 := by
    calc (Q : ℝ) * ∑ gW : Fin Q, wE2 s gW ≤ (Q : ℝ) * Q :=
          mul_le_mul_of_nonneg_left (hsum_le s) (Nat.cast_nonneg _)
      _ = (Q : ℝ) ^ 2 := by ring
  have houter := tsum_sqrt_le μ
    (f := fun s => (Q : ℝ) ^ 3 / 2 ^ m + (Q : ℝ) ^ 2 * √((Q : ℝ) * ∑ gW : Fin Q, wE2 s gW))
    (B := 2 * (Q : ℝ) ^ 3) (fun _ => by positivity)
    (fun s => proxy_e2_inner_le Q m _ (hsum_le s)) (by positivity)
  have hinner := tsum_sqrt_le μ (f := fun s => (Q : ℝ) * ∑ gW : Fin Q, wE2 s gW)
    (B := (Q : ℝ) ^ 2) hmid0 hmidB (by positivity)
  have hs_a := (Probability.PMF.summable_toReal μ).mul_right ((Q : ℝ) ^ 3 / 2 ^ m)
  have hs_b := (Probability.PMF.summable_toReal_mul_of_abs_le μ
    (fun s => √((Q : ℝ) * ∑ gW : Fin Q, wE2 s gW)) (C := Q) fun s _ => by
      rw [abs_of_nonneg (Real.sqrt_nonneg _)]
      exact (Real.sqrt_le_sqrt (hmidB s)).trans_eq (Real.sqrt_sq (Nat.cast_nonneg _))).mul_left
    ((Q : ℝ) ^ 2)
  have hfun1 : (fun s => (μ s).toReal *
      ((Q : ℝ) ^ 3 / 2 ^ m + (Q : ℝ) ^ 2 * √((Q : ℝ) * ∑ gW : Fin Q, wE2 s gW))) =
      fun s => (μ s).toReal * ((Q : ℝ) ^ 3 / 2 ^ m) +
        (Q : ℝ) ^ 2 * ((μ s).toReal * √((Q : ℝ) * ∑ gW : Fin Q, wE2 s gW)) := by
    funext s; ring
  have hfun2 : (fun s => (μ s).toReal * ((Q : ℝ) * ∑ gW : Fin Q, wE2 s gW)) =
      fun s => (Q : ℝ) * ((μ s).toReal * ∑ gW : Fin Q, wE2 s gW) := by funext s; ring
  rw [hfun1, hs_a.tsum_add hs_b, tsum_mul_right, Probability.PMF.tsum_toReal, one_mul,
    tsum_mul_left] at houter
  rw [hfun2, tsum_mul_left] at hinner
  refine houter.trans (Real.sqrt_le_sqrt (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (hinner.trans (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hW (Nat.cast_nonneg _))))
    (by positivity))))

private theorem tsum_wonProb_proxySample_le {k : ℕ} {Control : Type}
    (n : ℕ) (d : F.Desc) (width : ℕ → ℕ) (hm : 2 ^ width n ≤ F.order d)
    (machine : Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ) :
    let m := width n
    let B := savedCoinBudget c e keyC keyD n
    let Q := B + 2
    let A := F.proxyWarrantDecodedForger d
      (savedCoinForger machine (encBitString m) c e keyC keyD n)
    let wAdv := (Game.succProbability (F.proxyForkKeyGame machine c e keyC keyD width n d
      (F.toPrimeOrderGroupFamily.schnorrIdealKeyGen d)) : ℝ)
    (∑' s, (F.proxySampleLaw d n m B s).toReal *
      (((OracleComp.interpret OracleComp.countingUniform (F.typedProxyProgram d m A
        (s.1 • F.generator d, s.2.1 • F.generator d, s.2.1)
        s.2.2.1 s.2.2.2)).run 0).map (fun r => r.1.won) true).toReal) ≤
      (Q : ℝ) / 2 ^ m + 2 * (Q : ℝ) ^ 2 / 2 ^ m + (Q : ℝ) * √(6 * wAdv) +
        √((Q : ℝ) ^ 3 / 2 ^ m + (Q : ℝ) ^ 2 * √(6 * (Q : ℝ) ^ 2 * wAdv)) := by
  intro m B Q A wAdv
  let μ := F.proxySampleLaw d n m B
  let mkK (xO xP : ZMod (F.order d)) := encProxyWarrantKeys
    ⟨F.encode d (xO • F.generator d), F.encode d (xP • F.generator d),
      F.toPrimeOrderGroupFamily.encScalar d xP⟩
  let wE1 (s : ZMod (F.order d) × ZMod (F.order d) × List Bool ×
      List (List Bool × BitString m × List Bool)) : ℝ :=
    ((ProbComp.eval (F.proxyForkE1 machine c e keyC keyD m d n (mkK s.1 s.2.1)
      s.2.2.1 (s.2.2.2.map transcriptWords))).map
      (fun g => decide ((ofBits g : ZMod (F.order d)) = s.1)) true).toReal
  let wE2 (s : ZMod (F.order d) × ZMod (F.order d) × List Bool ×
      List (List Bool × BitString m × List Bool)) (gW : Fin Q) : ℝ :=
    ((ProbComp.eval (F.proxyForkE2 machine c e keyC keyD m d n (mkK s.1 s.2.1)
      s.2.2.1 (s.2.2.2.map transcriptWords) gW.val)).map
      (fun g => decide ((ofBits g : ZMod (F.order d)) = s.1)) true).toReal
  let c0 : ℝ := (Q : ℝ) / 2 ^ m + 2 * (Q : ℝ) ^ 2 / 2 ^ m
  let f2 s := √((Q : ℝ) ^ 3 / 2 ^ m + (Q : ℝ) ^ 2 * √((Q : ℝ) * ∑ gW : Fin Q, wE2 s gW))
  let boundFn s := c0 + (Q : ℝ) * √(wE1 s) + f2 s
  have htop_le (s) : f2 s ≤ √(2 * (Q : ℝ) ^ 3) :=
    Real.sqrt_le_sqrt (proxy_e2_inner_le Q m _
      ((Finset.sum_le_sum fun gW _ =>
        Probability.PMF.toReal_apply_le_one _ true (α := Bool)).trans_eq (by simp)))
  have hs1 := (Probability.PMF.summable_toReal μ).mul_right c0
  have hs2 := (Probability.PMF.summable_toReal_mul_of_abs_le μ (fun s => √(wE1 s)) (C := 1)
    fun _ _ => by
      rw [abs_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_one.mpr (Probability.PMF.toReal_apply_le_one _ _)).mul_left (Q : ℝ)
  have hs3 := Probability.PMF.summable_toReal_mul_of_abs_le μ f2 (C := √(2 * (Q : ℝ) ^ 3))
    fun s _ => by rw [abs_of_nonneg (Real.sqrt_nonneg _)]; exact htop_le s
  have hfun : (fun s => (μ s).toReal * boundFn s) = fun s =>
      (μ s).toReal * c0 + (Q : ℝ) * ((μ s).toReal * √(wE1 s)) + (μ s).toReal * f2 s := by
    funext s; simp only [boundFn]; ring
  have hpt : _ ≤ ∑' s, (μ s).toReal * boundFn s :=
    Probability.PMF.tsum_toReal_mul_mono_support μ
      (Probability.PMF.summable_toReal_mul_of_abs_le μ _ (C := 1) fun _ _ => by
        rw [abs_of_nonneg ENNReal.toReal_nonneg]; exact Probability.PMF.toReal_apply_le_one _ _)
      (hfun ▸ (hs1.add hs2).add hs3)
      fun s hs => F.wonProb_proxySample_le machine c e keyC keyD n d hm hs
  have hlower := F.proxySampleLaw_ideal_lower_bounds machine c e keyC keyD width n d
  have he1_tsum : ∑' s, (μ s).toReal * √(wE1 s) ≤ √(6 * wAdv) :=
    (tsum_sqrt_le μ (f := wE1) (B := 1) (fun _ => ENNReal.toReal_nonneg)
      (fun _ => Probability.PMF.toReal_apply_le_one _ _) (by norm_num)).trans
      (Real.sqrt_le_sqrt hlower.1)
  have he2_tsum : ∑' s, (μ s).toReal * f2 s ≤
      √((Q : ℝ) ^ 3 / 2 ^ m + (Q : ℝ) ^ 2 * √(6 * (Q : ℝ) ^ 2 * wAdv)) :=
    (tsum_nested_sqrt_e2_le μ Q wE2 (fun _ _ => ENNReal.toReal_nonneg)
      (fun _ _ => Probability.PMF.toReal_apply_le_one _ _) hlower.2).trans_eq
      (by congr 4; dsimp only [Q, B, wAdv]; push_cast; ring)
  rw [hfun, (hs1.add hs2).tsum_add hs3, hs1.tsum_add hs2, tsum_mul_right,
    Probability.PMF.tsum_toReal, one_mul, tsum_mul_left] at hpt
  have he1_mul := mul_le_mul_of_nonneg_left he1_tsum (Nat.cast_nonneg Q)
  exact hpt.trans (by dsimp only [c0]; linarith [he1_mul, he2_tsum])

private theorem succProbability_typedProxy_ideal_le {k : ℕ} {Control : Type}
    (n : ℕ) (d : F.Desc) (width : ℕ → ℕ) (hm : 2 ^ width n ≤ F.order d)
    (machine : Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ) :
    let m := width n
    let B := savedCoinBudget c e keyC keyD n
    let A := F.proxyWarrantDecodedForger d
      (savedCoinForger machine (encBitString m) c e keyC keyD n)
    let wAdv := (Game.succProbability (F.proxyForkKeyGame machine c e keyC keyD width n d
      (F.toPrimeOrderGroupFamily.schnorrIdealKeyGen d)) : ℝ)
    (Game.succProbability (typedProxyWarrantEufCmaGame (F.proxyWarrantWordROMScheme d m) A) :
        ℝ) ≤
      (B * (2 * B) : ℝ) / F.order d + (2 * B : ℝ) / 2 ^ n +
        ((B + 2 : ℕ) : ℝ) / 2 ^ m + 2 * ((B + 2 : ℕ) : ℝ) ^ 2 / 2 ^ m +
        ((B + 2 : ℕ) : ℝ) * √(6 * wAdv) +
        √(((B + 2 : ℕ) : ℝ) ^ 3 / 2 ^ m +
          ((B + 2 : ℕ) : ℝ) ^ 2 * √(6 * ((B + 2 : ℕ) : ℝ) ^ 2 * wAdv)) := by
  intro m B A wAdv
  have hcall := F.callBounded_proxyWarrantDecodedForger d
    (callBounded_savedCoinForger machine (encBitString m) c e keyC keyD n)
  have hbase := F.typedProxyWarrantEufCmaGame_le_sampled n d A hcall
  have hlaw : ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun xO =>
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun xP =>
      A.coins.bind fun coins =>
      ((PMF.iid (Protocols.SigmaProtocol.simulateConversation
        (PrimeOrderGroupFamily.schnorrSampledSimulate n d (m := m))
        (xO • F.generator d)) (B + B)).map List.ofFn).bind fun trs =>
      ((OracleComp.interpret OracleComp.countingUniform (F.typedProxyProgram d m A
        (xO • F.generator d, xP • F.generator d, xP) coins trs)).run 0).map
        fun r => r.1.won) =
      (F.proxySampleLaw d n m B).bind fun s =>
        ((OracleComp.interpret OracleComp.countingUniform (F.typedProxyProgram d m A
          (s.1 • F.generator d, s.2.1 • F.generator d, s.2.1) s.2.2.1 s.2.2.2)).run 0).map
          fun r => r.1.won := by
    dsimp only [A]
    simp only [proxySampleLaw, proxyWarrantDecodedForger, savedCoinForger,
      pmf_norm, Function.comp_def]
    have h2B : B + B = 2 * B := (two_mul B).symm
    rw [h2B]
  rw [hlaw] at hbase
  have hqne : (F.order d : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (F.prime_order d).ne_zero
  ennreal_to_real at hbase
  rw [← Game.coe_succProbability, Probability.PMF.bind_apply_toReal_tsum] at hbase
  rw [← two_mul B] at hbase
  simp only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_pow, NNReal.coe_ofNat, mul_one_div,
    Nat.cast_mul, Nat.cast_ofNat, ← div_eq_mul_inv] at hbase
  rw [show (savedCoinBudget c e keyC keyD n : ℝ) = B from rfl] at hbase
  have htsum := F.tsum_wonProb_proxySample_le n d width hm machine c e keyC keyD
  linarith [hbase, htsum]

/-- Conditional saved-coin word-ROM EUF-CMA helper at a single security parameter `n`: transports
statistical closeness between `adv` and `savedCoinForger machine` to the two-order forking bound. -/
theorem succProbability_wordProxyWarrantEufCmaGame_of_closeTo
    (description : ℕ → F.Desc) (width : ℕ → ℕ)
    {k : ℕ} {Control : Type} (machine : Turing.MultiTapePTM k Bool Control Bool)
    (c e keyC keyD n : ℕ) (hn : 2 ^ width n ≤ F.order (description n))
    (adv : List Bool → FunctionOracleComp Bool (List Bool × List Bool))
    (hclose : CloseTo
      (wordProxyWarrantEufCmaGame (encBitString (width n))
        (F.proxyWarrantNativeROMScheme n (description n) (width n)) adv)
      (typedProxyWarrantEufCmaGame (F.proxyWarrantWordROMScheme (description n) (width n))
        (F.proxyWarrantDecodedForger (description n)
          (savedCoinForger machine (encBitString (width n)) c e keyC keyD n)))
      ((savedCoinBudget c e keyC keyD n + 2 : ℕ) * (1 / 2 ^ n : ℝ≥0))) :
    let d := description n
    let m := width n
    let B := savedCoinBudget c e keyC keyD n
    let Q := B + 2
    let wDL := (Game.succProbability (F.discreteLogGame
      (fun j => PMF.pure (description j))
      (F.proxyForkingAdversary machine c e keyC keyD width) n) : ℝ)
    (Game.succProbability (wordProxyWarrantEufCmaGame (encBitString m)
      (F.proxyWarrantNativeROMScheme n d m) adv) : ℝ) ≤
      (B * (2 * B) : ℝ) / F.order d + (3 * B + 2 : ℝ) / 2 ^ n +
        (Q : ℝ) / 2 ^ m + 2 * (Q : ℝ) ^ 2 / 2 ^ m +
        (Q : ℝ) * √(6 * (wDL + 1 / 2 ^ n)) +
        √((Q : ℝ) ^ 3 / 2 ^ m + (Q : ℝ) ^ 2 * √(6 * (Q : ℝ) ^ 2 * (wDL + 1 / 2 ^ n))) := by
  intro d m B Q wDL
  have hworld := Game.coe_succProbability_le_add_of_advantage_le
    (NNReal.coe_le_coe.mpr (Game.closeTo_iff_advantage_le.mp hclose))
  have hideal := F.succProbability_typedProxy_ideal_le n d width hn machine c e keyC keyD
  have hdl := F.ideal_proxyForkKeyGame_le_discreteLogGame machine c e keyC keyD width n d
  have hδ : ((((B + 2 : ℕ) : ℝ≥0) * (1 / 2 ^ n : ℝ≥0) : ℝ≥0) : ℝ) = ((B : ℝ) + 2) / 2 ^ n := by
    push_cast; ring
  have hsq1 : √(6 * (Game.succProbability (F.proxyForkKeyGame machine c e keyC keyD width n d
      (F.toPrimeOrderGroupFamily.schnorrIdealKeyGen d)) : ℝ)) ≤ √(6 * (wDL + 1 / 2 ^ n)) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hdl (by norm_num))
  have hsq2 : √((Q : ℝ) ^ 3 / 2 ^ m + (Q : ℝ) ^ 2 * √(6 * (Q : ℝ) ^ 2 *
        (Game.succProbability (F.proxyForkKeyGame machine c e keyC keyD width n d
          (F.toPrimeOrderGroupFamily.schnorrIdealKeyGen d)) : ℝ))) ≤
      √((Q : ℝ) ^ 3 / 2 ^ m + (Q : ℝ) ^ 2 * √(6 * (Q : ℝ) ^ 2 * (wDL + 1 / 2 ^ n))) :=
    Real.sqrt_le_sqrt (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hdl (by positivity))) (by positivity)))
  have hmul1 : (Q : ℝ) * √(6 * (Game.succProbability (F.proxyForkKeyGame machine c e keyC keyD
      width n d (F.toPrimeOrderGroupFamily.schnorrIdealKeyGen d)) : ℝ)) ≤
      (Q : ℝ) * √(6 * (wDL + 1 / 2 ^ n)) :=
    mul_le_mul_of_nonneg_left hsq1 (Nat.cast_nonneg Q)
  rw [hδ] at hworld
  have hpow : (2 * B : ℝ) / 2 ^ n + ((B : ℝ) + 2) / 2 ^ n = (3 * B + 2 : ℝ) / 2 ^ n := by ring
  linarith [hworld, hideal, hmul1, hsq2, hpow]

/-- **Concrete word-ROM EUF-CMA reduction bound** for `proxyWarrantNativeROMScheme`:
every uniform oracle-PPT word forger `program` has a concrete Turing-machine discrete-log
extractor `proxyForkingAdversary machine c e keyC keyD width` whose `discreteLogGame`
advantage `wDL` bounds `wordProxyWarrantEufCmaGame` success probability at every `n` where
`2 ^ width n ≤ F.order (description n)`. -/
theorem succProbability_wordProxyWarrantEufCmaGame_le
    (description : ℕ → F.Desc)
    (hdescription : PolynomiallyBounded fun n => (F.encDesc (description n)).length)
    (width : ℕ → ℕ)
    {program : ℕ → List Bool → FunctionOracleComp Bool (List Bool × List Bool)}
    (hprogram : IsOraclePPT (encProd encBits encBits) program) :
    ∃ (k : ℕ) (Control : Type) (_ : Finite Control)
      (machine : Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ),
      ∀ n, 2 ^ width n ≤ F.order (description n) →
        let d := description n
        let m := width n
        let B := savedCoinBudget c e keyC keyD n
        let Q := B + 2
        let wDL := (Game.succProbability (F.discreteLogGame
          (fun k => PMF.pure (description k))
          (F.proxyForkingAdversary machine c e keyC keyD width) n) : ℝ)
        (Game.succProbability (wordProxyWarrantEufCmaGame (encBitString m)
          (F.proxyWarrantNativeROMScheme n d m) (program n)) : ℝ) ≤
          (B * (2 * B) : ℝ) / F.order d + (3 * B + 2 : ℝ) / 2 ^ n +
            (Q : ℝ) / 2 ^ m + 2 * (Q : ℝ) ^ 2 / 2 ^ m +
            (Q : ℝ) * √(6 * (wDL + 1 / 2 ^ n)) +
            √((Q : ℝ) ^ 3 / 2 ^ m + (Q : ℝ) ^ 2 * √(6 * (Q : ℝ) ^ 2 * (wDL + 1 / 2 ^ n))) := by
  obtain ⟨k, Control, hfinite, machine, c, e, keyC, keyD, -, hgame⟩ :=
    F.exists_closeTo_wordProxyWarrantEufCmaGame description hdescription width hprogram
  exact ⟨k, Control, hfinite, machine, c, e, keyC, keyD, fun n hn =>
    F.succProbability_wordProxyWarrantEufCmaGame_of_closeTo description width machine c e keyC keyD
      n hn (program n) (hgame n).2⟩

end DecodablePrimeOrderGroupFamily

namespace PrimeOrderGroupFamily

open DecodablePrimeOrderGroupFamily

/-- **Schnorr-based warrant-certified proxy signatures are EUF-CMA secure against a single
malicious proxy signer in the random-oracle model under the discrete-logarithm assumption**
(Kim–Park–Won KPW97 warrant proxy signatures; Mambo–Usuda–Okamoto 1996;
Boldyreva–Palacio–Warinschi ACM CCS 2003 / J. Cryptology 2012; [PointchevalStern2000];
[BellareNeven2006]; [Schnorr1991]). Fix a deterministic group family `fun n => PMF.pure
(description n)` with polynomial-length descriptions and a poly-time challenge width `width`
satisfying `2 ^ width n ≤ F.order (description n)` and negligible `1 / 2 ^ width n`. Under
`F.DiscreteLog (fun n => PMF.pure (description n))`, `proxyWarrantNativeROMScheme` satisfies
`ProxyWarrantEUFCMA`: for fixed honestly generated `(pkO, pkP)`, every uniform oracle-PPT forger
holding `(pkO, pkP, skP)` (without rogue-key/multi-proxy `pkP` choice) with adaptive `Delegate`
and shared random-oracle access wins `wordProxyWarrantEufCmaGame` with negligible probability.

Proof summary: `succProbability_wordProxyWarrantEufCmaGame_le` builds the uniform PPT
two-fork discrete-logarithm extractor `proxyForkingAdversary`, whose negligible `discreteLogGame`
advantage propagates through the two-pass nested square-root bound via `negligible`. -/
theorem DiscreteLog.warrantEufCma_proxyNativeROMScheme
    {F : DecodablePrimeOrderGroupFamily} {description : ℕ → F.Desc}
    (hDL : F.DiscreteLog fun n => PMF.pure (description n))
    (hdescription : PolynomiallyBounded fun n => (F.encDesc (description n)).length)
    {width : ℕ → ℕ} (hwidth : ComputableInPolyTime width encUnary encUnary)
    (hwq : ∀ n, 2 ^ width n ≤ F.order (description n))
    (hchallenge : Negligible fun n => (1 / 2 ^ width n : ℝ≥0)) :
    F.ProxyWarrantEUFCMA description width := by
  intro program hprogram
  obtain ⟨k, Control, hfinite, machine, c, e, keyC, keyD, hbound0⟩ :=
    F.succProbability_wordProxyWarrantEufCmaGame_le description hdescription width hprogram
  have hadversary := F.isPPTOn_proxyForkingAdversary machine c e keyC keyD width hwidth
  have hbreak := hDL _ hadversary
  have hbudget := polynomiallyBounded_savedCoinBudget c e keyC keyD
  have hbound : ∀ n, (Game.advantage (wordProxyWarrantEufCmaGame (encBitString (width n))
      (F.proxyWarrantNativeROMScheme n (description n) (width n)) (program n))
      (PMF.pure false) : ℝ) ≤
      savedCoinBudget c e keyC keyD n * (2 * savedCoinBudget c e keyC keyD n) / 2 ^ width n +
        (3 * savedCoinBudget c e keyC keyD n + 2) / 2 ^ n +
        (savedCoinBudget c e keyC keyD n + 2) / 2 ^ width n +
        2 * (savedCoinBudget c e keyC keyD n + 2) ^ 2 / 2 ^ width n +
        (savedCoinBudget c e keyC keyD n + 2) * √(6 *
          (Game.succProbability (F.discreteLogGame (fun k => PMF.pure (description k))
            (F.proxyForkingAdversary machine c e keyC keyD width) n) + 1 / 2 ^ n)) +
        √((savedCoinBudget c e keyC keyD n + 2) ^ 3 / 2 ^ width n +
          (savedCoinBudget c e keyC keyD n + 2) ^ 2 * √(6 *
            (savedCoinBudget c e keyC keyD n + 2) ^ 2 *
            (Game.succProbability (F.discreteLogGame (fun k => PMF.pure (description k))
              (F.proxyForkingAdversary machine c e keyC keyD width) n) + 1 / 2 ^ n))) := by
    intro n
    rw [Game.advantage_pure_false]
    have hstep := hbound0 n (hwq n)
    have hq : (savedCoinBudget c e keyC keyD n *
        (2 * savedCoinBudget c e keyC keyD n) : ℝ) / F.order (description n) ≤
        savedCoinBudget c e keyC keyD n * (2 * savedCoinBudget c e keyC keyD n) / 2 ^ width n :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by exact_mod_cast hwq n)
    cast_linarith [hstep, hq]
  negligible using hbound

end PrimeOrderGroupFamily

end Cslib.Crypto
