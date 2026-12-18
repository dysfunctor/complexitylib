/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.BitPackedArrayProg.PageSlice
public import CslibFrontier.DataStructure.Dictionary.WordRAM.IntrusiveDListPool
public import CslibFrontier.DataStructure.Dictionary.WordRAM.KickTree.RouterGeom
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Tactic.Realize

/-!
# Width-Free `PoolInv` Free-Page Quota Checker (`vbaHasQuotaGenProg`)

This module defines the compact 7-word `VBAQuotaCtx` configuration (`word_enc_structure
vbaQuotaCtxWords`), the `O(q)` width-free `IntrusiveDListPool.PoolInv` free-list walker
(`vbaHasQuotaGenProg`), its frontier-bounded `RealizesBounded .exact` realization certificate
(`realizesBounded_vbaHasQuotaGen`), and its `Memory.FramedTriple` cost-bound and return-value
specification (`vbaHasQuotaGenProg_framedTriple`) over `BitPackedArray.readPageSliceGenProg`
([BenderFarachColtonKuszmaulKuszmaulLiu2022], `arXiv:2111.00602v2`, Sections 5.1–5.2).

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.VBAQuotaCtx`, `vbaQuotaCtxWords`: compact
  7-word context and explicit balanced register encoding.
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.VBAQuotaEnv`, `VBAQuotaPre`: word-size safety
  envelope and frontier precondition.
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.vbaGlobNext`: pure free-list link reader via
  `pageSliceWordOff`, `pageSliceBitOff`, and `readBitSlice`.
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.vbaHasQuotaGenProg`: width-free `O(q)`
  free-page quota checker.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.realizesBounded_vbaHasQuotaGen`: frontier-bounded
  `RealizesBounded .exact` (`¬ReadsWidth`) certificate for `vbaHasQuotaGenProg`.
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.vbaHasQuotaGenProg_framedTriple`: `O(q)`
  `Memory.FramedTriple` (`cost ≤ 3 * q + 4`, empty frame `∅`) specification under `PoolInv`.

## References

* [M. A. Bender, M. Farach-Colton, J. Kuszmaul, W. Kuszmaul, and M. Liu,
  *On the Optimal Time/Space Tradeoff for Hash Tables*][BenderFarachColtonKuszmaulKuszmaulLiu2022],
  STOC 2022, pp. 1284–1297 (`arXiv:2111.00602v2`).
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.KickTree

open Cslib.WordRAM
open Cslib.WordRAM.Realization
open scoped Cslib.WordRAM
open Cslib.DataStructure
open Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.KickTree
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.IntrusiveDListPool
open Finset

/-- Compact 7-word context for checking `IntrusiveDListPool.PoolInv` free-page quota in
`SlotMeta`. -/
structure VBAQuotaCtx where
  /-- Base word address of the kick-tree arena. -/
  base : ℕ
  /-- Machine word width `w`. -/
  w : ℕ
  /-- Scale exponent `ell` (`vbaPageBits ell = 2 ^ (3 * ell)`). -/
  ell : ℕ
  /-- Four-Russians parameter `b` (link width `64 * b ≤ w`). -/
  b : ℕ
  /-- Word offset `offMeta` of `SlotMeta` relative to `base`. -/
  offMeta : ℕ
  /-- Instance index `instIdx < 3`. -/
  instIdx : ℕ
  /-- Page capacity `maxPages` allocated to this instance. -/
  maxPages : ℕ
deriving Repr, DecidableEq

/-- Explicit 7-word balanced encoding of `VBAQuotaCtx`. -/
word_enc_structure vbaQuotaCtxWords : VBAQuotaCtx where
  base : wordWords,
  w : wordWords,
  ell : wordWords,
  b : wordWords,
  offMeta : wordWords,
  instIdx : wordWords,
  maxPages : wordWords

/-- Minimal `w`-bit safety envelope for `qc : VBAQuotaCtx`. -/
@[expose] def VBAQuotaEnv (w : ℕ) (qc : VBAQuotaCtx) : Prop :=
  qc.w = w ∧
    3 * qc.ell < w ∧
    64 * qc.b ≤ w ∧
    qc.instIdx < 3 ∧
    3 * qc.maxPages ≤ 2 ^ w ∧
    Fits w (qc.base + 32) ∧
    Fits w (qc.base + qc.offMeta +
      (((qc.instIdx + 1) * qc.maxPages) * vbaPageBits qc.ell) / w + 2)

/-- Combined `VBAQuotaEnv` and frontier safety precondition for `vbaHasQuotaGenProg`. -/
@[expose] def VBAQuotaPre (w : ℕ) (qc : VBAQuotaCtx) (s : Memory.State) : Prop :=
  VBAQuotaEnv w qc ∧
    qc.base + 32 ≤ s.frontier ∧
    qc.base + qc.offMeta +
      (((qc.instIdx + 1) * qc.maxPages) * vbaPageBits qc.ell) / w + 2 ≤ s.frontier

/-- Pure intrusive global free-page link stored at bit `0` of page `gOff` in `SlotMeta`. -/
abbrev vbaGlobNext (qc : VBAQuotaCtx) (mem : ℕ → ℕ) (gOff : ℕ) : ℕ :=
  let pageBits := vbaPageBits qc.ell
  let pageIdx := qc.instIdx * qc.maxPages + gOff
  readBitSlice (qc.base + qc.offMeta)
    (pageSliceWordOff qc.w pageBits pageIdx 0)
    (pageSliceBitOff qc.w pageBits pageIdx 0)
    (64 * qc.b) qc.w mem

private def vbaWalkStepGenProg : VBAQuotaCtx × (ℕ × ℕ) → Memory.Prog (ℕ × ℕ)
  | (qc, (cur, ok)) => do
    let _ ← Memory.read qc.base
    if ok = 0 then
      pure (cur, 0)
    else if cur = 0 then
      pure (0, 0)
    else
      let gOff ← pure (cur - 1)
      if gOff < qc.maxPages then
        let nxt ← readPageSliceGenProg
          ⟨qc.base + qc.offMeta, qc.w, 1 <<< (3 * qc.ell),
            qc.instIdx * qc.maxPages + gOff, 0, 64 * qc.b⟩
        pure (nxt, 1)
      else
        pure (0, 0)

private theorem one_le_memoryCost_vbaWalkStep (d : VBAQuotaCtx × (ℕ × ℕ)) (s : Memory.State) :
    1 ≤ memoryCost (vbaWalkStepGenProg d) s := by
  rcases d with ⟨qc, cur, ok⟩
  unfold vbaWalkStepGenProg
  rw [memoryCost_bind', show memoryCost (Memory.read qc.base) s = 1 from rfl]
  omega

private theorem six_le_of_fits_thirtyTwo {w base : ℕ} (h : Fits w (base + 32)) : 6 ≤ w := by
  by_contra hlt
  have hpow : 2 ^ w ≤ 2 ^ 5 := Nat.pow_le_pow_right two_pos (by omega)
  wram_omega

private theorem realizesBounded_vbaWalkStepGen :
    RealizesBounded .exact vbaWalkStepGenProg
      (appendWords vbaQuotaCtxWords (WordEncoding.encode (α := ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w d s => VBAQuotaPre w d.1 s) (fun _ _ => 0) := by
  unfold vbaWalkStepGenProg
  realize [realizesBounded_readPageSliceGen]
  all_goals (
    rcases d with ⟨qc, cur, ok⟩
    dsimp only at *
    obtain ⟨henv, _, haM⟩ := h
    obtain ⟨hEq, h3ell, h64b, hiI, h3mP, hfitH, hfitM⟩ := henv
    subst hEq
    have hw6 := six_le_of_fits_thirtyTwo hfitH
    have hw_pow := @Nat.lt_two_pow_self qc.w
    have h1_3ell : (1 <<< (3 * qc.ell)) = vbaPageBits qc.ell := Nat.one_shiftLeft _
    have hpg_pow : vbaPageBits qc.ell < 2 ^ qc.w := by
      unfold vbaPageBits
      exact Nat.pow_lt_pow_right Nat.one_lt_two h3ell
    have hi2 : qc.instIdx * qc.maxPages ≤ 2 * qc.maxPages :=
      Nat.mul_le_mul_right _ (by omega)
    have hzM := Nat.zero_le (((qc.instIdx + 1) * qc.maxPages * vbaPageBits qc.ell) / qc.w))
  all_goals try exact h1_3ell ▸ hpg_pow
  all_goals try exact (by omega)
  all_goals try wram_omega
  · have hwo := pageSliceWordOff_page_le (by omega : 0 < qc.w) (instIdx := qc.instIdx)
      ‹cur - 1 < qc.maxPages› (Nat.zero_le (vbaPageBits qc.ell))
    rw [h1_3ell]
    refine ⟨rfl, by omega, h64b, by wram_omega, ?_⟩
    dsimp only
    omega

private def vbaWalkIterGenProg :
    (VBAQuotaCtx × (ℕ × ℕ)) × ℕ → Memory.Prog (ℕ × ℕ)
  | ((qc, st), fuel) => iterate vbaWalkStepGenProg qc fuel st

private theorem realizesBounded_vbaWalkIterGen :
    RealizesBounded .exact vbaWalkIterGenProg
      ((((vbaQuotaCtxWords.prodMap (WordEncoding.encode (α := ℕ × ℕ))).trans
        (Fin.appendEquiv 7 2).toEmbedding).prodMap
        (Equiv.funUnique (Fin 1) ℕ).symm.toEmbedding).trans
          (Fin.appendEquiv (7 + 2) 1).toEmbedding)
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w d s =>
        let ((qc, st), fuel) := d
        iterationSafe vbaWalkStepGenProg (fun w' x s' => VBAQuotaPre w' x.1 s') w qc fuel st s)
      (fun _ _ => 0) :=
  RealizesBounded.iterate₀ vbaQuotaCtxWords (WordEncoding.encode (α := ℕ × ℕ))
    realizesBounded_vbaWalkStepGen one_le_memoryCost_vbaWalkStep

private theorem clientState_vbaWalkStep (d : VBAQuotaCtx × (ℕ × ℕ)) (s : Memory.State) :
    (Memory.spec 0).clientState s (vbaWalkStepGenProg d) = s := by
  rcases d with ⟨qc, cur, ok⟩
  unfold vbaWalkStepGenProg
  rw [StateTransitionSpec.clientState_bind,
    show (Memory.spec 0).clientState s (Memory.read qc.base) = s from rfl]
  simp only [pure_bind]
  by_cases hok : ok = 0
  · rw [ite_eq_left hok]
    rfl
  · rw [ite_eq_right hok]
    by_cases hcur : cur = 0
    · rw [ite_eq_left hcur]
      rfl
    · rw [ite_eq_right hcur]
      by_cases hg : cur - 1 < qc.maxPages
      · rw [ite_eq_left hg, StateTransitionSpec.clientState_bind, clientState_readPageSliceGenProg]
        rfl
      · rw [ite_eq_right hg]
        rfl

private theorem iterationSafe_vbaWalk {w : ℕ} {qc : VBAQuotaCtx} {s : Memory.State}
    (hpre : VBAQuotaPre w qc s) :
    ∀ (n : ℕ) (st : ℕ × ℕ),
      iterationSafe vbaWalkStepGenProg (fun w' x s' => VBAQuotaPre w' x.1 s') w qc n st s
  | 0, _ => trivial
  | n + 1, st => by
    refine ⟨hpre, ?_⟩
    rw [clientState_vbaWalkStep]
    exact iterationSafe_vbaWalk hpre n _

/-- Width-free `O(q)` Word-RAM subroutine checking whether `#active + q ≤ qc.maxPages` under
`IntrusiveDListPool.PoolInv qc.maxPages active hd bp (vbaGlobNext qc s.mem)` (`1` = safe,
`0` = insufficient global pages). -/
def vbaHasQuotaGenProg : VBAQuotaCtx × ℕ → Memory.Prog ℕ
  | (qc, q) => do
    if q ≤ qc.maxPages then
      let i2 ← pure (2 * qc.instIdx)
      let aHd ← pure (qc.base + 16 + i2)
      let aBp ← pure (aHd + 1)
      let hd ← Memory.read aHd
      let bp ← Memory.read aBp
      if bp ≤ qc.maxPages then
        let rem ← pure (qc.maxPages - bp)
        if q ≤ rem then
          pure 1
        else
          let need ← pure (q - rem)
          let c1 ← pure 1
          let out ← vbaWalkIterGenProg ((qc, (hd, c1)), need)
          pure out.2
      else
        pure 0
    else
      pure 0

/-- Frontier-bounded `RealizesBounded .exact` (`¬ReadsWidth`) certificate for `vbaHasQuotaGenProg`.
-/
theorem realizesBounded_vbaHasQuotaGen :
    RealizesBounded .exact vbaHasQuotaGenProg
      (appendWords vbaQuotaCtxWords wordWords) wordWords
      (fun w d s => VBAQuotaPre w d.1 s) (fun _ _ => 0) := by
  unfold vbaHasQuotaGenProg
  realize [realizesBounded_vbaWalkIterGen]
  all_goals (
    rcases d with ⟨qc, q⟩
    dsimp only at *
    have hpre := h
    obtain ⟨henv, haH, haM⟩ := h
    obtain ⟨hEq, h3ell, h64b, hiI, h3mP, hfitH, hfitM⟩ := henv
    subst hEq
    have hw6 := six_le_of_fits_thirtyTwo hfitH
    have hw_pow := @Nat.lt_two_pow_self qc.w)
  all_goals first
    | exact iterationSafe_vbaWalk hpre _ _
    | omega
    | wram_omega

private theorem vbaWalkStep_framedTriple {w : ℕ} {qc : VBAQuotaCtx} {s : Memory.State}
    (hpre : VBAQuotaPre w qc s) {cur ok : ℕ}
    (hcur : ok ≠ 0 → cur = 0 ∨ cur - 1 < qc.maxPages) :
    Memory.FramedTriple w s (vbaWalkStepGenProg (qc, (cur, ok))) 3 ∅ fun res s' =>
      s' = s ∧ res = if ok = 0 then (cur, 0) else if cur = 0 then (0, 0)
        else (vbaGlobNext qc s.mem (cur - 1), 1) := by
  obtain ⟨henv, haH, haM⟩ := hpre
  obtain ⟨hEq, _, _, _, _, hfitH, _⟩ := henv
  have hw6 := six_le_of_fits_thirtyTwo hfitH
  unfold vbaWalkStepGenProg
  simp only [pure_bind]
  by_cases hok0 : ok = 0
  · simp only [hok0, ↓reduceIte]
    framed_triple
  · by_cases hcur0 : cur = 0
    · simp only [hok0, hcur0, ↓reduceIte]
      framed_triple
    · have hg : cur - 1 < qc.maxPages := (hcur hok0).resolve_left hcur0
      have hwo := pageSliceWordOff_page_le (by omega : 0 < w) (instIdx := qc.instIdx) hg
        (Nat.zero_le (vbaPageBits qc.ell))
      have h1 : (1 <<< (3 * qc.ell)) = vbaPageBits qc.ell := Nat.one_shiftLeft _
      have hwo' : pageSliceWordOff w (1 <<< (3 * qc.ell))
          (qc.instIdx * qc.maxPages + (cur - 1)) 0 ≤
          (((qc.instIdx + 1) * qc.maxPages) * vbaPageBits qc.ell) / w := h1.symm ▸ hwo
      have hnxt : Memory.FramedTriple w s (readPageSliceGenProg
          ⟨qc.base + qc.offMeta, qc.w, 1 <<< (3 * qc.ell),
            qc.instIdx * qc.maxPages + (cur - 1), 0, 64 * qc.b⟩) 2 ∅
          fun res s' => s' = s ∧ res = vbaGlobNext qc s.mem (cur - 1) :=
        (framedTriple_readPageSliceGen hEq (by
          dsimp only
          omega)).mono le_rfl
          fun _ _ ⟨hs', hres⟩ => ⟨hs', by
            dsimp only at hres
            rw [h1, ← hEq] at hres
            exact hres⟩
      simp only [hok0, hcur0, hg, ↓reduceIte]
      framed_triple [hnxt]
      rw [clientState_readPageSliceGenProg, clientResult_readPageSliceGenProg, h1]
      exact ⟨rfl, rfl⟩

private theorem vbaWalkIter_framedTriple {w : ℕ} {qc : VBAQuotaCtx} {s : Memory.State}
    (hpre : VBAQuotaPre w qc s) {L : List ℕ} {hd : ℕ}
    (hL : ∀ x ∈ L, x < qc.maxPages) (hch : FreeChain (vbaGlobNext qc s.mem) L hd) (need : ℕ) :
    Memory.FramedTriple w s (iterate vbaWalkStepGenProg qc need (hd, 1)) (3 * need) ∅
      fun res s' => s' = s ∧
        res.2 = if walkFreeLinks (vbaGlobNext qc s.mem) need hd = true then 1 else 0 := by
  let nextFn := vbaGlobNext qc s.mem
  let inv (k : ℕ) (a : ℕ × ℕ) (t : Memory.State) : Prop :=
    t = s ∧
      ((a.2 = 1 ∧ ∃ L' : List ℕ, k + L'.length = L.length ∧
        (∀ x ∈ L', x < qc.maxPages) ∧ FreeChain nextFn L' a.1) ∨
       (a.2 = 0 ∧ L.length < k))
  refine (Memory.FramedTriple.iterate (safe := fun w' x s' => VBAQuotaPre w' x.1 s')
    inv ⟨rfl, Or.inl ⟨rfl, L, Nat.zero_add L.length, hL, hch⟩⟩ ?_ ?_).2
  · intro k hk a t ⟨ht, hinv⟩ _
    subst ht
    refine ⟨hpre, ?_⟩
    rcases hinv with ⟨ha2, L', hlen, hL', hch'⟩ | ⟨ha2, hlt⟩
    · have hcur : a.2 ≠ 0 → a.1 = 0 ∨ a.1 - 1 < qc.maxPages := fun _ => by
        cases L' with
        | nil => exact Or.inl hch'
        | cons x _ =>
          obtain ⟨hhd, _⟩ := hch'
          have := hL' x List.mem_cons_self
          exact Or.inr (by omega)
      refine (vbaWalkStep_framedTriple hpre hcur).mono le_rfl fun res s' ⟨hs', hres⟩ => ⟨hs', ?_⟩
      have ha2_ne : a.2 ≠ 0 := by omega
      cases L' with
      | nil =>
        have ha1 : a.1 = 0 := hch'
        simp only [ha2_ne, ha1, ↓reduceIte] at hres
        rw [hres]
        simp only [List.length_nil, Nat.add_zero] at hlen
        exact Or.inr ⟨rfl, by omega⟩
      | cons x xs =>
        obtain ⟨hhd, htl⟩ := hch'
        have ha1_ne : a.1 ≠ 0 := by omega
        simp only [ha2_ne, ha1_ne, ↓reduceIte] at hres
        rw [hres]
        simp only [List.length_cons] at hlen
        exact Or.inl ⟨rfl, xs, by omega,
          fun y hy => hL' y (List.mem_cons_of_mem x hy), by rwa [show a.1 - 1 = x by omega]⟩
    · have hcur : a.2 ≠ 0 → a.1 = 0 ∨ a.1 - 1 < qc.maxPages := fun h => absurd ha2 h
      refine (vbaWalkStep_framedTriple hpre hcur).mono le_rfl fun res s' ⟨hs', hres⟩ => ⟨hs', ?_⟩
      simp only [ha2, ↓reduceIte] at hres
      rw [hres]
      exact Or.inr ⟨rfl, by omega⟩
  · intro a t ⟨ht, hinv⟩ _
    refine ⟨ht, ?_⟩
    have hwf_iff := FreeChain.walkFreeLinks_iff_le_length (steps := need) hch
    rcases hinv with ⟨ha2, _, hlen, _, _⟩ | ⟨ha2, hlt⟩
    · have hle : need ≤ L.length := by omega
      simp only [ha2, hwf_iff.mpr hle, ↓reduceIte]
    · simp only [ha2, hwf_iff, show ¬(need ≤ L.length) by omega, ↓reduceIte]

/-- **`Memory.FramedTriple` specification of `vbaHasQuotaGenProg`**:
under `VBAQuotaPre w qc s` and `PoolInv qc.maxPages active hd bp (vbaGlobNext qc s.mem)`,
`vbaHasQuotaGenProg (qc, q)` preserves `s` with empty modification frame `∅`, uses at most
`3 * q + 4` memory charges, and returns `1` iff `#active + q ≤ qc.maxPages` (otherwise `0`). -/
theorem vbaHasQuotaGenProg_framedTriple {w : ℕ} {qc : VBAQuotaCtx} {active : Finset ℕ}
    {s : Memory.State} (hpre : VBAQuotaPre w qc s)
    (hpool : PoolInv qc.maxPages active
      (s.mem (qc.base + 16 + 2 * qc.instIdx))
      (s.mem (qc.base + 16 + 2 * qc.instIdx + 1))
      (vbaGlobNext qc s.mem))
    {q : ℕ} :
    Memory.FramedTriple w s (vbaHasQuotaGenProg (qc, q)) (3 * q + 4) ∅ fun res s' =>
      s' = s ∧ res = if #active + q ≤ qc.maxPages then 1 else 0 := by
  have hpool' := hpool
  obtain ⟨L, _, hL_in, _, hbp_le, hsum, hch⟩ := hpool
  by_cases hq : q ≤ qc.maxPages
  · have hpre' := hpre
    obtain ⟨henv, haH, _⟩ := hpre
    obtain ⟨_, _, _, hiI, _, hfitH, _⟩ := henv
    have hw6 := six_le_of_fits_thirtyTwo hfitH
    set aHd := qc.base + 16 + 2 * qc.instIdx
    set hd := s.mem aHd
    set bp := s.mem (aHd + 1)
    have hL : ∀ x ∈ L, x < qc.maxPages := fun x hx => (hL_in x hx).1.trans_le hbp_le
    have hbp' : s.mem (qc.base + 16 + 2 * qc.instIdx + 1) ≤ qc.maxPages := hbp_le
    unfold vbaHasQuotaGenProg
    simp only [pure_bind, hq, ↓reduceIte]
    by_cases hrem : q ≤ qc.maxPages - bp
    · have htrue : #active + q ≤ qc.maxPages := by omega
      have hrem' : q ≤ qc.maxPages - s.mem (qc.base + 16 + 2 * qc.instIdx + 1) := hrem
      framed_triple [eq_true hbp', eq_true hrem']
      refine ⟨rfl, ?_⟩
      simp only [htrue, ↓reduceIte]
    · have hrem' : ¬(q ≤ qc.maxPages - s.mem (qc.base + 16 + 2 * qc.instIdx + 1)) := hrem
      have hwalk : Memory.FramedTriple w s
          (vbaWalkIterGenProg
            ((qc, (s.mem (qc.base + 16 + 2 * qc.instIdx), 1)),
              q - (qc.maxPages - s.mem (qc.base + 16 + 2 * qc.instIdx + 1))))
          (3 * (q - (qc.maxPages - s.mem (qc.base + 16 + 2 * qc.instIdx + 1)))) ∅
          fun res s' =>
            s' = s ∧
              res.2 = if walkFreeLinks (vbaGlobNext qc s.mem) (q - (qc.maxPages - bp)) hd = true
                then 1 else 0 :=
        vbaWalkIter_framedTriple hpre' hL hch (q - (qc.maxPages - bp))
      obtain ⟨wres, t, -, -, hwt, -, ht_eq, hwres_eq⟩ := hwalk.exists_eq
      have hq_iff := hpool'.hasQuotaOf_iff (q := q)
      have hdec : decide (bp + q ≤ qc.maxPages) = false := decide_eq_false (by omega)
      rw [hdec, Bool.false_or] at hq_iff
      framed_triple [eq_true hbp', eq_false hrem', hwt]
      refine ⟨ht_eq, ?_⟩
      simp only [hwres_eq, hq_iff]
  · have hfalse : ¬(#active + q ≤ qc.maxPages) := by omega
    unfold vbaHasQuotaGenProg
    simp only [hq, hfalse, ↓reduceIte]
    exact Memory.FramedTriple.pure ⟨rfl, rfl⟩

private example :
    let qc : VBAQuotaCtx := ⟨0, 72, 2, 1, 32, 1, 4⟩
    let s : Memory.State :=
      ⟨fun a => if a = 18 then 3 else if a = 19 then 4 else if a = 37 then 2 <<< 24 else 0, 100⟩
    VBAQuotaPre 72 qc s ∧
      PoolInv qc.maxPages {0, 3} (s.mem 18) (s.mem 19) (vbaGlobNext qc s.mem) ∧
      Memory.FramedTriple 72 s (vbaHasQuotaGenProg (qc, 2)) 10 ∅
        (fun res s' => s' = s ∧ res = 1) ∧
      Memory.FramedTriple 72 s (vbaHasQuotaGenProg (qc, 3)) 13 ∅
        (fun res s' => s' = s ∧ res = 0) ∧
      Memory.FramedTriple 72 s (vbaHasQuotaGenProg (qc, 5)) 19 ∅
        (fun res s' => s' = s ∧ res = 0) := by
  intro qc s
  have hpre : VBAQuotaPre 72 qc s := by
    refine ⟨⟨rfl, by decide, by decide, by decide, ?_, ?_, ?_⟩, by decide, by decide⟩
    · exact (by decide : 3 * 4 ≤ 2 ^ 4).trans
        (Nat.pow_le_pow_right Nat.two_pos (by decide : 4 ≤ 72))
    · exact (by decide : 0 + 32 < 2 ^ 6).trans
        (Nat.pow_lt_pow_right Nat.one_lt_two (by decide : 6 < 72))
    · exact (by decide : 0 + 32 + (((1 + 1) * 4) * vbaPageBits 2) / 72 + 2 < 2 ^ 6).trans
        (Nat.pow_lt_pow_right Nat.one_lt_two (by decide : 6 < 72))
  have hnext2 : vbaGlobNext qc s.mem 2 = 2 := by
    dsimp only [vbaGlobNext, vbaPageBits, qc]
    rw [pageSliceWordOff_eq_div (by decide), pageSliceBitOff_eq_mod (by decide)]
    decide
  have hnext1 : vbaGlobNext qc s.mem 1 = 0 := by
    dsimp only [vbaGlobNext, vbaPageBits, qc]
    rw [pageSliceWordOff_eq_div (by decide), pageSliceBitOff_eq_mod (by decide)]
    decide
  have hpool : PoolInv qc.maxPages {0, 3} (s.mem 18) (s.mem 19) (vbaGlobNext qc s.mem) :=
    ⟨[2, 1], by decide, by decide, by decide, by decide, by decide, ⟨rfl, hnext2, hnext1⟩⟩
  have ht2 := vbaHasQuotaGenProg_framedTriple hpre hpool (q := 2)
  have ht3 := vbaHasQuotaGenProg_framedTriple hpre hpool (q := 3)
  have ht5 := vbaHasQuotaGenProg_framedTriple hpre hpool (q := 5)
  refine ⟨hpre, hpool, ht2.mono le_rfl fun _ _ h => ⟨h.1, h.2.trans (by decide)⟩,
    ht3.mono le_rfl fun _ _ h => ⟨h.1, h.2.trans (by decide)⟩,
    ht5.mono le_rfl fun _ _ h => ⟨h.1, h.2.trans (by decide)⟩⟩

end Cslib.DataStructure.Dictionary.WordRAM.KickTree
