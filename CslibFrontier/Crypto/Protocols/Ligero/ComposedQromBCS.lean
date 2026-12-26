/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.Ligero.ComposedIOPSound
public import CslibFrontier.Crypto.Quantum.QROM.BcsQrom
public import Mathlib.Algebra.Group.TransferInstance
import CslibFrontier.Foundations.Data.BitString.List
import CslibFrontier.Tactic.ENNRealToReal
import Mathlib.Tactic.NormNum.Prime

/-!
# Adaptive QROM soundness and knowledge soundness for composed Sumcheck + Ligero

Instantiates `Cslib.Crypto.QROM.bcs_qrom_soundness`,
`Cslib.Crypto.QROM.bcs_qrom_deterministic_rbr_knowledge_soundness`, and
`Cslib.Crypto.QROM.bcs_qrom_deterministic_rbr_knowledge_soundness_expanded` for
`composedSumcheckLigeroIOP` (advancing #643; after [CMS2019] and
[AmesHazayIshaiVenkitasubramaniam2017], locators not verified):

1. Equips `ComposedChal F m nLin nQuad n rRep t` with a scoped finite additive group structure
   `composedChalAddCommGroup` and symmetric Fourier oracle basis `composedChalQromRange` pulled back
   from `ZMod |ComposedChal|` via `QromRange.ofAddEquiv` and `Equiv.addEquiv`.
2. Converts `composedSumcheckLigeroIOP_rbr_escape_le` into the real-valued per-round challenge
   filter bound `composed_rbr_escape_le_real` using `composedEscapeReal`.
3. Instantiates adaptive QROM soundness (tight form) and straight-line online
   deterministic-extraction round-by-round QROM knowledge soundness (tight and expanded polynomial
   forms) for arbitrary injective symbol encoders (soundness) and left-invertible symbol codecs
   `(encSym, decSym)` (knowledge soundness), arbitrary honest blinding masks, and sub-normalized
   two-channel QROM adversaries (`‖A.init‖ ≤ 1`), discharging `K = μ + 1 + t`.

Inline private examples at the end of the file check non-vacuity (`0 < LHS ≤ RHS < 1`) over
`ZMod 1009` at `μ = 1, dSc = 1, m = 1, nLin = 1, nQuad = 0, w = 1, n = 14 ≤ 2 ^ 4, k = 2, e = 6,
rRep = 2, t = 16, σ = 28` with `Q_MT = Q_FS = 1`, together with satisfiability of `composedRel` on
the same layout.

## Scope

* **Channel schedule:** inherited from `TwoChannelQromAlg`, the adversary uses a fixed deterministic
  channel-interleaving schedule `sched : List Bool` between the Merkle and Fiat–Shamir oracles;
  query inputs within each channel are arbitrary superpositions and `(stmt, prf)` is fully adaptive
  (see `CslibFrontier.Crypto.Quantum.QROM.BcsQrom`).
* **Transported Fiat–Shamir oracle addition:** `composedChalAddCommGroup` is a scoped instance
  transported from `ZMod |ComposedChal|` along `Fintype.equivFin` (open scoped
  `Cslib.Crypto.Protocols.Ligero` to activate it). Simulating a different additive group or XOR
  oracle incurs a standard factor-of-2 overhead in `Q_FS` (#643).
* **Single-type challenge packing:** `ComposedChal` packs the Sumcheck field element, `rRep` Ligero
  batching triples, and `t` column indices into one type, so `|ComposedChal|` appears in the
  `2 * (μ + 3) / |Chal|` recording term (#643).
* **Extractor and knowledge-soundness hypothesis:** the knowledge-soundness bounds use the
  computable straight-line Round-0 decoder `composedIopExtract` and specialize
  `IOPDeterministicRoundByRoundKnowledgeSoundness`; general probabilistic and state-restoration
  knowledge soundness remain open in #6042 and #5293.
* **Finite oracle domains and constants:** `ι_MT` and `ι_FS` are finite domains fixed prior to the
  adversary with adversary-independent partial left-inverse encodings (`hmt_leaf`, `hmt_node`, and
  `hfs_inv` over all statements in `stmtSet` and all `σ`-bit roots). Constants are explicit
  compressed-oracle bounds in the style of [CMS2019]; exact theorem-number and constant
  correspondence is not verified (#643).

## Main definitions

* `Cslib.Crypto.Protocols.Ligero.composedChalZModEquiv`: bijection
  `ComposedChal F m nLin nQuad n rRep t ≃ ZMod |ComposedChal|`.
* `Cslib.Crypto.Protocols.Ligero.composedChalAddCommGroup`,
  `Cslib.Crypto.Protocols.Ligero.composedChalQromRange`: scoped additive group and symmetric
  Fourier `QromRange` on `ComposedChal`.
* `Cslib.Crypto.Protocols.Ligero.composedEscapeReal`: real-valued per-round RBR escape error
  matching `composedSumcheckLigeroIOP_rbr_escape_le`.

## Main results

* `Cslib.Crypto.Protocols.Ligero.composed_rbr_escape_le_real`: real-valued per-round challenge
  filter bound for `composedGoodStep`.
* `Cslib.Crypto.Protocols.Ligero.composedSumcheckLigeroIOP_bcs_qrom_soundness`: tight adaptive QROM
  soundness bound for `composedSumcheckLigeroIOP`.
* `composedSumcheckLigeroIOP_bcs_qrom_deterministic_rbr_knowledge_soundness`,
  `composedSumcheckLigeroIOP_bcs_qrom_deterministic_rbr_knowledge_soundness_expanded`:
  tight and expanded adaptive straight-line online deterministic-RBR QROM knowledge soundness bounds
  for `composedSumcheckLigeroIOP`.

## References

* [A. Chiesa, P. Manohar, N. Spooner, *Succinct Arguments in the Quantum Random Oracle
  Model*][CMS2019], TCC 2019 (locator not verified).
* [S. Ames, C. Hazay, Y. Ishai, M. Venkitasubramaniam, *Ligero: Lightweight Sublinear Arguments
  Without a Trusted Setup*][AmesHazayIshaiVenkitasubramaniam2017], CCS 2017 (locator not verified).
-/

public section

namespace Cslib.Crypto.Protocols.Ligero

open Finset Cslib Cslib.Code Cslib.Crypto Cslib.Crypto.Protocols.BCS Cslib.Probability.PMF
open Cslib.Quantum Cslib.Crypto.QROM Turing.MultiTapeTM
open scoped BigOperators ENNReal

/-! ### `AddCommGroup` and `QromRange` pullback onto `ComposedChal` -/

section ComposedChalQrom

/-- Bijection `ComposedChal F m nLin nQuad n rRep t ≃ ZMod |ComposedChal|` via
`Fintype.equivFin` and `ZMod.finEquiv`. -/
@[expose] noncomputable def composedChalZModEquiv (F : Type) [Fintype F] [Nonempty F]
    (m nLin nQuad n rRep t : ℕ) [NeZero n] :
    ComposedChal F m nLin nQuad n rRep t ≃
      ZMod (Fintype.card (ComposedChal F m nLin nQuad n rRep t)) :=
  haveI : NeZero (Fintype.card (ComposedChal F m nLin nQuad n rRep t)) :=
    ⟨Fintype.card_ne_zero⟩
  (Fintype.equivFin (ComposedChal F m nLin nQuad n rRep t)).trans
    (ZMod.finEquiv (Fintype.card (ComposedChal F m nLin nQuad n rRep t))).toEquiv

/-- Scoped additive commutative group structure on `ComposedChal` transported from
`ZMod |ComposedChal|`. -/
noncomputable scoped instance composedChalAddCommGroup
    (F : Type) [Fintype F] [Nonempty F] (m nLin nQuad n rRep t : ℕ) [NeZero n] :
    AddCommGroup (ComposedChal F m nLin nQuad n rRep t) :=
  Equiv.addCommGroup (composedChalZModEquiv F m nLin nQuad n rRep t)

/-- Symmetric orthonormal Fourier oracle basis `QromRange` for `ComposedChal`, pulled back from
`zModQromRange |ComposedChal|` along `composedChalZModEquiv`. -/
@[expose] noncomputable def composedChalQromRange (F : Type) [Fintype F] [Nonempty F]
    (m nLin nQuad n rRep t : ℕ) [NeZero n] :
    QromRange (ComposedChal F m nLin nQuad n rRep t) :=
  haveI : NeZero (Fintype.card (ComposedChal F m nLin nQuad n rRep t)) :=
    ⟨Fintype.card_ne_zero⟩
  QromRange.ofAddEquiv (composedChalZModEquiv F m nLin nQuad n rRep t).addEquiv
    (zModQromRange _)

end ComposedChalQrom

/-! ### Real-valued per-round escape bound -/

section Escape

/-- Real-valued per-round escape error for `composedSumcheckLigeroIOP`:
`max (dSc / |F|) (max ((n / |F|) ^ rRep) ((gMax / n) ^ t))`, where
`gMax = max (max (n - e - 1) (e + k - 1)) (johnsonThreshold n k - 1)`. -/
@[expose] noncomputable def composedEscapeReal (F : Type*) [Fintype F]
    (dSc n k rRep t e : ℕ) : ℝ :=
  max ((dSc : ℝ) / (Fintype.card F : ℝ))
    (max (((n : ℝ) / (Fintype.card F : ℝ)) ^ rRep)
      ((((max (max (n - e - 1) (e + k - 1))
        (johnsonThreshold n k - 1) : ℕ) : ℝ) / (n : ℝ)) ^ t))

/-- `composedEscapeReal` is non-negative. -/
theorem composedEscapeReal_nonneg (F : Type*) [Fintype F] (dSc n k rRep t e : ℕ) :
    0 ≤ composedEscapeReal F dSc n k rRep t e :=
  le_max_of_le_left (by positivity)

open Classical in
/-- Real-valued per-round challenge filter bound for `composedSumcheckLigeroIOP`, matching the
`hε` premise of `bcs_qrom_soundness` and `bcs_qrom_deterministic_rbr_knowledge_soundness`. -/
theorem composed_rbr_escape_le_real {F : Type} [Field F] [DecidableEq F] [Fintype F]
    {μ dSc m nLin nQuad w n k d rRep t e : ℕ} {α : Fin n → F}
    (hα : Function.Injective α) (hk : 1 ≤ k) (he : 2 * e + k ≤ n) (hSdeg : 2 * k - 1 ≤ n - e)
    (hnd : n ≤ 2 ^ d) (x : ComposedStmt F μ dSc m nLin nQuad w n k α)
    (pref : List (OracleTable d (ComposedOracleSym F dSc m n rRep) ×
      ComposedChal F m nLin nQuad n rRep t))
    (π : OracleTable d (ComposedOracleSym F dSc m n rRep))
    (hdom : composedDoomed hα he hnd x pref) :
    ((univ.filter fun c : ComposedChal F m nLin nQuad n rRep t =>
        ¬ composedGoodStep hα he hnd x pref π c).card : ℝ) ≤
      composedEscapeReal F dSc n k rRep t e *
        (Fintype.card (ComposedChal F m nLin nQuad n rRep t) : ℝ) := by
  have : NeZero n := ⟨by omega⟩
  have hesc := composedSumcheckLigeroIOP_rbr_escape_le hα hk he hSdeg hnd x pref π hdom
  rw [toOuterMeasure_uniformOfFintype] at hesc
  simp only [Set.mem_ofPred_eq] at hesc
  have hF0 : (Fintype.card F : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hn0 : (n : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have ht1 : (dSc : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞) ≠ ⊤ :=
    ENNReal.div_ne_top (ENNReal.natCast_ne_top _) hF0
  have ht2 : ((n : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞)) ^ rRep ≠ ⊤ :=
    ENNReal.pow_ne_top (ENNReal.div_ne_top (ENNReal.natCast_ne_top _) hF0)
  have ht3 : (((max (max (n - e - 1) (e + k - 1)) (johnsonThreshold n k - 1) : ℕ) : ℝ≥0∞) /
      (n : ℝ≥0∞)) ^ t ≠ ⊤ :=
    ENNReal.pow_ne_top (ENNReal.div_ne_top (ENNReal.natCast_ne_top _) hn0)
  have hmax23 : max (((n : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞)) ^ rRep)
      ((((max (max (n - e - 1) (e + k - 1)) (johnsonThreshold n k - 1) : ℕ) : ℝ≥0∞) /
        (n : ℝ≥0∞)) ^ t) ≠ ⊤ :=
    ne_of_lt (max_lt ht2.lt_top ht3.lt_top)
  have htop : max ((dSc : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞))
      (max (((n : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞)) ^ rRep)
        ((((max (max (n - e - 1) (e + k - 1)) (johnsonThreshold n k - 1) : ℕ) : ℝ≥0∞) /
          (n : ℝ≥0∞)) ^ t)) ≠ ⊤ :=
    ne_of_lt (max_lt ht1.lt_top hmax23.lt_top)
  ennreal_to_real at hesc
  rw [ENNReal.toReal_max ht1 hmax23, ENNReal.toReal_max ht2 ht3] at hesc
  ennreal_to_real at hesc
  have hcpos : (0 : ℝ) < Fintype.card (ComposedChal F m nLin nQuad n rRep t) :=
    Nat.cast_pos.mpr Fintype.card_pos
  exact (div_le_iff₀ hcpos).mp (by rwa [div_eq_mul_inv])

end Escape

/-! ### Adaptive QROM soundness and deterministic-RBR knowledge soundness -/

section ComposedQromMain

private noncomputable def composedSubIOP {F : Type} [Field F] [DecidableEq F]
    {μ dSc m nLin nQuad w n k d rRep t : ℕ} {α : Fin n → F} (hnd : n ≤ 2 ^ d)
    (masks : LigeroBlinding F n rRep)
    (stmtSet : Set (ComposedStmt F μ dSc m nLin nQuad w n k α)) :
    PublicCoinIOP (μ + 3) d {x // x ∈ stmtSet} (Fin m → Fin n → F)
      (ComposedOracleSym F dSc m n rRep) (ComposedChal F m nLin nQuad n rRep t) :=
  let iop := composedSumcheckLigeroIOP (μ := μ) (dSc := dSc) (m := m) (nLin := nLin)
    (nQuad := nQuad) (w := w) (k := k) (rRep := rRep) (t := t) α hnd masks
  { proveRound := fun j x => iop.proveRound j x.val
    queries := fun x => iop.queries x.val
    decide := fun x => iop.decide x.val }

private theorem composedSubIOP_rbr_ks {F : Type} [Field F] [DecidableEq F] [Fintype F]
    {μ dSc m nLin nQuad w n k d rRep t e : ℕ} {α : Fin n → F}
    (hα : Function.Injective α) (he : 2 * e + k ≤ n) (hnd : n ≤ 2 ^ d)
    (masks : LigeroBlinding F n rRep)
    (stmtSet : Set (ComposedStmt F μ dSc m nLin nQuad w n k α)) :
    IOPDeterministicRoundByRoundKnowledgeSoundness (composedSubIOP (t := t) hnd masks stmtSet)
      (fun x wit => composedRel x.val wit) (fun x => composedIopExtract hnd e x.val)
      (fun x => composedDoomed (t := t) hα he hnd x.val)
      (fun x => composedGoodStep (t := t) hα he hnd x.val) := by
  have hks := composedSumcheckLigeroIOP_rbr_knowledgeSoundness (μ := μ) (dSc := dSc) (m := m)
    (nLin := nLin) (nQuad := nQuad) (w := w) (t := t) hα he hnd masks
  exact ⟨fun x => hks.init_doomed x.val, fun x => hks.step_doomed x.val,
    fun x => hks.extract_of_doomed x.val⟩

private theorem bcsVerifyFixedLen_composedSubIOP {F : Type} [Field F] [DecidableEq F]
    {μ dSc m nLin nQuad w n k d rRep t σ : ℕ} {α : Fin n → F} (hnd : n ≤ 2 ^ d)
    (masks : LigeroBlinding F n rRep)
    (stmtSet : Set (ComposedStmt F μ dSc m nLin nQuad w n k α))
    (H : List Bool → List Bool → List Bool) (key : List Bool)
    (encSym : ComposedOracleSym F dSc m n rRep → List Bool)
    {ι_FS : Type*} (H₂ : ι_FS → ComposedChal F m nLin nQuad n rRep t)
    (fsEnc : BCSFSQuery (ComposedStmt F μ dSc m nLin nQuad w n k α)
      (ComposedChal F m nLin nQuad n rRep t) → ι_FS)
    (x : {x // x ∈ stmtSet}) (prf : BCSProof (μ + 3) (ComposedOracleSym F dSc m n rRep)) :
    bcsVerifyFixedLen (composedSubIOP (t := t) hnd masks stmtSet) H key σ encSym
        (chainedFS (H₂ ∘ fun q => fsEnc (q.1.val, q.2.1, q.2.2))) x prf =
      bcsVerifyFixedLen (composedSumcheckLigeroIOP (μ := μ) (dSc := dSc) (m := m) (nLin := nLin)
          (nQuad := nQuad) (w := w) (k := k) (rRep := rRep) (t := t) α hnd masks)
        H key σ encSym (chainedFS (H₂ ∘ fsEnc)) x.val prf :=
  rfl

private theorem bcsVerifyFromAcc_composedSubIOP {F : Type} [Field F] [DecidableEq F]
    {μ dSc m nLin nQuad w n k d rRep t σ K : ℕ} {α : Fin n → F} (hnd : n ≤ 2 ^ d)
    (masks : LigeroBlinding F n rRep)
    (stmtSet : Set (ComposedStmt F μ dSc m nLin nQuad w n k α))
    {ι_MT ι_FS W : Type*}
    (stmt : TwoAdvReg ι_MT (BitString σ) ι_FS (ComposedChal F m nLin nQuad n rRep t) W →
      {x // x ∈ stmtSet})
    (prf : TwoAdvReg ι_MT (BitString σ) ι_FS (ComposedChal F m nLin nQuad n rRep t) W →
      BCSProof (μ + 3) (ComposedOracleSym F dSc m n rRep))
    (a : TwoAdvReg ι_MT (BitString σ) ι_FS (ComposedChal F m nLin nQuad n rRep t) W)
    (chals : Fin (μ + 3) → ComposedChal F m nLin nQuad n rRep t)
    (mt : Fin (K * (d + 1)) → BitString σ) :
    bcsVerifyFromAcc (composedSubIOP (t := t) hnd masks stmtSet) stmt prf a chals mt =
      bcsVerifyFromAcc (composedSumcheckLigeroIOP (μ := μ) (dSc := dSc) (m := m) (nLin := nLin)
          (nQuad := nQuad) (w := w) (k := k) (rRep := rRep) (t := t) α hnd masks)
        (fun a => (stmt a).val) prf a chals mt :=
  rfl

private theorem bcsQromExtractorState_composedSubIOP {F : Type} [Field F] [DecidableEq F]
    [Fintype F] {μ dSc m nLin nQuad w n k d rRep t σ K : ℕ} [NeZero n] {α : Fin n → F}
    (hnd : n ≤ 2 ^ d) (masks : LigeroBlinding F n rRep)
    (stmtSet : Set (ComposedStmt F μ dSc m nLin nQuad w n k α))
    {ι_MT ι_FS W : Type*} [Fintype ι_MT] [DecidableEq ι_MT] [Fintype ι_FS] [DecidableEq ι_FS]
    [Fintype W] (x₁₀ : ι_MT) (x₂₀ : ι_FS) (w₀ : W)
    (encSym : ComposedOracleSym F dSc m n rRep → List Bool)
    (stmt : TwoAdvReg ι_MT (BitString σ) ι_FS (ComposedChal F m nLin nQuad n rRep t) W →
      {x // x ∈ stmtSet})
    (prf : TwoAdvReg ι_MT (BitString σ) ι_FS (ComposedChal F m nLin nQuad n rRep t) W →
      BCSProof (μ + 3) (ComposedOracleSym F dSc m n rRep))
    (mtEnc : List Bool → ι_MT)
    (fsEnc : BCSFSQuery (ComposedStmt F μ dSc m nLin nQuad w n k α)
      (ComposedChal F m nLin nQuad n rRep t) → ι_FS)
    (A : TwoChannelQromAlg ι_MT (BitString σ) ι_FS (ComposedChal F m nLin nQuad n rRep t) W) :
    bcsQromExtractorState (K := K) x₁₀ x₂₀ w₀ (composedSubIOP (t := t) hnd masks stmtSet) encSym
        stmt prf mtEnc (fun q => fsEnc (q.1.val, q.2.1, q.2.2)) A =
      bcsQromExtractorState (K := K) x₁₀ x₂₀ w₀
        (composedSumcheckLigeroIOP (μ := μ) (dSc := dSc) (m := m) (nLin := nLin)
          (nQuad := nQuad) (w := w) (k := k) (rRep := rRep) (t := t) α hnd masks)
        encSym (fun a => (stmt a).val) prf mtEnc fsEnc A := by
  dsimp only [bcsQromExtractorState]
  have haug := bcsVerifyAugment_congr_stmt (K := K) x₁₀ x₂₀ w₀
    (composedSubIOP (t := t) hnd masks stmtSet)
    (composedSumcheckLigeroIOP (μ := μ) (dSc := dSc) (m := m) (nLin := nLin)
      (nQuad := nQuad) (w := w) (k := k) (rRep := rRep) (t := t) α hnd masks)
    encSym stmt (fun a => (stmt a).val) prf mtEnc
    (fun q => fsEnc (q.1.val, q.2.1, q.2.2)) fsEnc (fun _ _ _ => rfl) (fun _ _ => rfl) A
  rw [haug]

open Classical in
private theorem composedSub_hfs_inv {r σ : ℕ} {Stmt Chal : Type} {ι_FS : Type*}
    {stmtSet : Set Stmt} (x₀ : {x // x ∈ stmtSet})
    (fsDecode : ι_FS → BCSFSQuery Stmt Chal) (fsEnc : BCSFSQuery Stmt Chal → ι_FS)
    (hfs_inv : ∀ x ∈ stmtSet, ∀ (roots : Fin r → List Bool) (j : Fin r) (chals : Fin r → Chal),
      (∀ i, (roots i).length = σ) →
      fsDecode (fsEnc (x, rootPrefix roots j, List.ofFn (prefixChallenges chals j))) =
        (x, rootPrefix roots j, List.ofFn (prefixChallenges chals j))) :
    ∀ (x : {x // x ∈ stmtSet}) (roots : Fin r → List Bool) (j : Fin r) (chals : Fin r → Chal),
      (∀ i, (roots i).length = σ) →
      (fun z => let q := fsDecode z
        (if h : q.1 ∈ stmtSet then ⟨q.1, h⟩ else x₀, q.2.1, q.2.2))
        (fsEnc (x.val, rootPrefix roots j, List.ofFn (prefixChallenges chals j))) =
        (x, rootPrefix roots j, List.ofFn (prefixChallenges chals j)) := by
  intro ⟨x, hx⟩ roots j chals hroots
  dsimp only
  rw [hfs_inv x hx roots j chals hroots, dite_eq_left hx]

open Classical in
/-- Explicit-constant adaptive QROM soundness bound (tight form) for the BCS compilation of
`composedSumcheckLigeroIOP`, after [CMS2019] (locator not verified). For any fixed statement
domain `stmtSet`, injective symbol encoder `encSym`, and two-channel QROM adversary `A`
(`‖A.init‖ ≤ 1`) with fixed deterministic channel schedule `A.sched`, discharges `K = μ + 1 + t`
and bounds the expected probability that `A` produces an accepting `bcsVerifyFixedLen` proof for an
unsatisfiable statement in `stmtSet`. -/
theorem composedSumcheckLigeroIOP_bcs_qrom_soundness
    {F : Type} [Field F] [DecidableEq F] [Fintype F]
    {μ dSc m nLin nQuad w n k d rRep t e σ : ℕ} [NeZero n] {α : Fin n → F}
    (hα : Function.Injective α) (hk : 1 ≤ k) (he : 2 * e + k ≤ n) (hSdeg : 2 * k - 1 ≤ n - e)
    (hnd : n ≤ 2 ^ d)
    (masks : LigeroBlinding F n rRep := zeroBlinding F n rRep)
    {encSym : ComposedOracleSym F dSc m n rRep → List Bool}
    (henc : Function.Injective encSym)
    {ι_MT ι_FS W : Type*} [Fintype ι_MT] [DecidableEq ι_MT] [Fintype ι_FS] [DecidableEq ι_FS]
    [Fintype W]
    (stmtSet : Set (ComposedStmt F μ dSc m nLin nQuad w n k α))
    (toBits : ι_MT → List Bool) (mtEnc : List Bool → ι_MT)
    (fsDecode : ι_FS → BCSFSQuery (ComposedStmt F μ dSc m nLin nQuad w n k α)
      (ComposedChal F m nLin nQuad n rRep t))
    (fsEnc : BCSFSQuery (ComposedStmt F μ dSc m nLin nQuad w n k α)
      (ComposedChal F m nLin nQuad n rRep t) → ι_FS)
    (hfs_inv : ∀ x ∈ stmtSet, ∀ (roots : Fin (μ + 3) → List Bool) (j : Fin (μ + 3))
      (chals : Fin (μ + 3) → ComposedChal F m nLin nQuad n rRep t),
      (∀ i, (roots i).length = σ) →
      fsDecode (fsEnc (x, rootPrefix roots j, List.ofFn (prefixChallenges chals j))) =
        (x, rootPrefix roots j, List.ofFn (prefixChallenges chals j)))
    (hmt_leaf : ∀ val : ComposedOracleSym F dSc m n rRep,
      toBits (mtEnc (encSym val)) = encSym val)
    (hmt_node : d ≠ 0 → ∀ l₁ l₂ : List Bool, l₁.length = σ → l₂.length = σ →
      toBits (mtEnc (encProd encBits encBits (l₁, l₂))) = encProd encBits encBits (l₁, l₂))
    (stmt : TwoAdvReg ι_MT (BitString σ) ι_FS (ComposedChal F m nLin nQuad n rRep t) W →
      {x // x ∈ stmtSet})
    (prf : TwoAdvReg ι_MT (BitString σ) ι_FS (ComposedChal F m nLin nQuad n rRep t) W →
      BCSProof (μ + 3) (ComposedOracleSym F dSc m n rRep))
    (A : TwoChannelQromAlg ι_MT (BitString σ) ι_FS (ComposedChal F m nLin nQuad n rRep t) W)
    (hinit : ‖A.init‖ ≤ 1) :
    let K : ℕ := μ + 1 + t
    let Q_MT' : ℝ := ((schedCountChan1 A.sched A.sched.length + K * (d + 1) : ℕ) : ℝ)
    let Q_FS' : ℝ := ((schedCountChan2 A.sched A.sched.length + (μ + 3) : ℕ) : ℝ)
    let ε := composedEscapeReal F dSc n k rRep t e
    let iop := composedSumcheckLigeroIOP (μ := μ) (dSc := dSc) (m := m) (nLin := nLin)
      (nQuad := nQuad) (w := w) (k := k) (rRep := rRep) (t := t) α hnd masks
    (𝔼 H : (ι_MT → BitString σ) × (ι_FS → ComposedChal F m nLin nQuad n rRep t),
      measureProb (A.runAt H.1 H.2 A.sched.length)
        (univ.filter fun a => (¬ ∃ wit, composedRel (stmt a).val wit) ∧
          bcsVerifyFixedLen iop (fun _ b => List.ofFn (H.1 (mtEnc b))) [] σ encSym
            (chainedFS (H.2 ∘ fsEnc)) (stmt a).val (prf a) = true)) ≤
      (Q_MT' * Real.sqrt (6 * (3 * Q_MT' + ((μ + 3 : ℕ) : ℝ) * Q_FS') / (2 : ℝ) ^ σ) +
        Q_FS' * Real.sqrt (6 * ε)) ^ 2 +
        2 * ((μ + 3 : ℕ) : ℝ) / (Fintype.card (ComposedChal F m nLin nQuad n rRep t) : ℝ) +
        2 * ((K * (d + 1) : ℕ) : ℝ) / (2 : ℝ) ^ σ := by
  by_cases hne : Nonempty (TwoAdvReg ι_MT (BitString σ) ι_FS
      (ComposedChal F m nLin nQuad n rRep t) W)
  · obtain ⟨a₀⟩ := hne
    have hb := bcs_qrom_soundness (K := μ + 1 + t) (composedChalQromRange F m nLin nQuad n rRep t)
      (composedSubIOP_rbr_ks hα he hnd masks stmtSet).toRoundByRoundSoundness
      (composedEscapeReal_nonneg F dSc n k rRep t e)
      (fun x _ pref π hdom => composed_rbr_escape_le_real hα hk he hSdeg hnd x.val pref π hdom.2)
      encSym (Function.extend encSym id fun _ => .syncSym) (henc.extend_apply id _) .syncSym
      toBits mtEnc
      (fun z => let q := fsDecode z
        (if h : q.1 ∈ stmtSet then ⟨q.1, h⟩ else stmt a₀, q.2.1, q.2.2))
      (fun q => fsEnc (q.1.val, q.2.1, q.2.2))
      (composedSub_hfs_inv (stmt a₀) fsDecode fsEnc hfs_inv) hmt_leaf hmt_node
      (fun x chals => (composedSumcheckLigeroIOP_queries_length α hnd masks x.val chals).le)
      stmt prf A hinit
    refine (le_of_eq ?_).trans hb
    exact Finset.expect_congr rfl fun _ _ =>
      congrArg (measureProb _) (Finset.ext fun _ => by
        simp only [mem_filter, Set.mem_ofPred_eq]
        rw [bcsVerifyFixedLen_composedSubIOP])
  · have := not_nonempty_iff.mp hne
    simp only [measureProb, Finset.univ_eq_empty, Finset.filter_empty, Finset.sum_empty,
      Finset.expect_const_zero]
    positivity

open Classical in
/-- Deterministic-extraction round-by-round specialization of adaptive straight-line online QROM
knowledge soundness (tight form) for the BCS compilation of `composedSumcheckLigeroIOP`, after
[CMS2019] (locator not verified; general probabilistic and state-restoration knowledge soundness
remain open in #6042 and #5293). Instantiates `bcs_qrom_deterministic_rbr_knowledge_soundness`
with the computable Round-0 decoder `composedIopExtract`, arbitrary left-invertible symbol codec
`(encSym, decSym)`, and `K = μ + 1 + t`. -/
theorem composedSumcheckLigeroIOP_bcs_qrom_deterministic_rbr_knowledge_soundness
    {F : Type} [Field F] [DecidableEq F] [Fintype F]
    {μ dSc m nLin nQuad w n k d rRep t e σ : ℕ} [NeZero n] {α : Fin n → F}
    (hα : Function.Injective α) (hk : 1 ≤ k) (he : 2 * e + k ≤ n) (hSdeg : 2 * k - 1 ≤ n - e)
    (hnd : n ≤ 2 ^ d)
    (masks : LigeroBlinding F n rRep := zeroBlinding F n rRep)
    {encSym : ComposedOracleSym F dSc m n rRep → List Bool}
    {decSym : List Bool → ComposedOracleSym F dSc m n rRep}
    (hdec : Function.LeftInverse decSym encSym)
    (defaultSym : ComposedOracleSym F dSc m n rRep)
    {ι_MT ι_FS W : Type*} [Fintype ι_MT] [DecidableEq ι_MT] [Fintype ι_FS] [DecidableEq ι_FS]
    [Fintype W] (x₁₀ : ι_MT) (x₂₀ : ι_FS) (w₀ : W)
    (stmtSet : Set (ComposedStmt F μ dSc m nLin nQuad w n k α))
    (toBits : ι_MT → List Bool) (mtEnc : List Bool → ι_MT)
    (fsDecode : ι_FS → BCSFSQuery (ComposedStmt F μ dSc m nLin nQuad w n k α)
      (ComposedChal F m nLin nQuad n rRep t))
    (fsEnc : BCSFSQuery (ComposedStmt F μ dSc m nLin nQuad w n k α)
      (ComposedChal F m nLin nQuad n rRep t) → ι_FS)
    (hfs_inv : ∀ x ∈ stmtSet, ∀ (roots : Fin (μ + 3) → List Bool) (j : Fin (μ + 3))
      (chals : Fin (μ + 3) → ComposedChal F m nLin nQuad n rRep t),
      (∀ i, (roots i).length = σ) →
      fsDecode (fsEnc (x, rootPrefix roots j, List.ofFn (prefixChallenges chals j))) =
        (x, rootPrefix roots j, List.ofFn (prefixChallenges chals j)))
    (hmt_leaf : ∀ val : ComposedOracleSym F dSc m n rRep,
      toBits (mtEnc (encSym val)) = encSym val)
    (hmt_node : d ≠ 0 → ∀ l₁ l₂ : List Bool, l₁.length = σ → l₂.length = σ →
      toBits (mtEnc (encProd encBits encBits (l₁, l₂))) = encProd encBits encBits (l₁, l₂))
    (stmt : TwoAdvReg ι_MT (BitString σ) ι_FS (ComposedChal F m nLin nQuad n rRep t) W →
      {x // x ∈ stmtSet})
    (prf : TwoAdvReg ι_MT (BitString σ) ι_FS (ComposedChal F m nLin nQuad n rRep t) W →
      BCSProof (μ + 3) (ComposedOracleSym F dSc m n rRep))
    (A : TwoChannelQromAlg ι_MT (BitString σ) ι_FS (ComposedChal F m nLin nQuad n rRep t) W)
    (hinit : ‖A.init‖ ≤ 1) :
    let K : ℕ := μ + 1 + t
    let iop := composedSumcheckLigeroIOP (μ := μ) (dSc := dSc) (m := m) (nLin := nLin)
      (nQuad := nQuad) (w := w) (k := k) (rRep := rRep) (t := t) α hnd masks
    let stmtVal := fun a => (stmt a).val
    let ψ_ext := bcsQromExtractorState (K := K) x₁₀ x₂₀ w₀ iop encSym stmtVal prf mtEnc fsEnc A
    let Q_MT' : ℝ := ((schedCountChan1 A.sched A.sched.length + K * (d + 1) : ℕ) : ℝ)
    let Q_FS' : ℝ := ((schedCountChan2 A.sched A.sched.length + (μ + 3) : ℕ) : ℝ)
    let ε := composedEscapeReal F dSc n k rRep t e
    (∀ (P : TwoAdvReg ι_MT (BitString σ) ι_FS (ComposedChal F m nLin nQuad n rRep t) W → Prop)
        [DecidablePred P],
      measureProb ψ_ext (univ.filter fun p => P (bcsAugOrig p.1)) =
        𝔼 H : (ι_MT → BitString σ) × (ι_FS → ComposedChal F m nLin nQuad n rRep t),
          measureProb (A.runAt H.1 H.2 A.sched.length) (univ.filter P)) ∧
    measureProb ψ_ext
      (univ.filter fun p =>
        bcsVerifyFromAcc iop stmtVal prf (bcsAugOrig p.1) (bcsAugChals p.1) (bcsAugMt p.1) =
          true) =
      (𝔼 H : (ι_MT → BitString σ) × (ι_FS → ComposedChal F m nLin nQuad n rRep t),
        measureProb (A.runAt H.1 H.2 A.sched.length)
          (univ.filter fun a =>
            bcsVerifyFixedLen iop (fun _ b => List.ofFn (H.1 (mtEnc b))) [] σ encSym
              (chainedFS (H.2 ∘ fsEnc)) (stmtVal a) (prf a) = true)) ∧
    measureProb ψ_ext
      (univ.filter fun ⟨eReg, D_MT, _⟩ =>
        bcsVerifyFromAcc iop stmtVal prf (bcsAugOrig eReg) (bcsAugChals eReg) (bcsAugMt eReg) =
            true ∧
          ¬ composedRel (stmtVal (bcsAugOrig eReg))
            (composedIopExtract hnd e (stmtVal (bcsAugOrig eReg))
              (bcsExtractOracles decSym defaultSym (dbToTrace toBits D_MT) d
                (prf (bcsAugOrig eReg)).roots))) ≤
      (Q_MT' * Real.sqrt (6 * (3 * Q_MT' + ((μ + 3 : ℕ) : ℝ) * Q_FS') / (2 : ℝ) ^ σ) +
        Q_FS' * Real.sqrt (6 * ε)) ^ 2 +
        2 * ((μ + 3 : ℕ) : ℝ) / (Fintype.card (ComposedChal F m nLin nQuad n rRep t) : ℝ) +
        2 * ((K * (d + 1) : ℕ) : ℝ) / (2 : ℝ) ^ σ := by
  have h := bcs_qrom_deterministic_rbr_knowledge_soundness
    (composedChalQromRange F m nLin nQuad n rRep t) x₁₀ x₂₀ w₀
    (composedSubIOP_rbr_ks hα he hnd masks stmtSet)
    (fun x pref π hdom => composed_rbr_escape_le_real hα hk he hSdeg hnd x.val pref π hdom)
    encSym decSym hdec defaultSym toBits mtEnc
    (fun z => let q := fsDecode z
      (if h : q.1 ∈ stmtSet then ⟨q.1, h⟩ else stmt ((x₁₀, 0), (x₂₀, 0), w₀), q.2.1, q.2.2))
    (fun q => fsEnc (q.1.val, q.2.1, q.2.2))
    (composedSub_hfs_inv (stmt ((x₁₀, 0), (x₂₀, 0), w₀)) fsDecode fsEnc hfs_inv)
    hmt_leaf hmt_node
    (fun x chals => (composedSumcheckLigeroIOP_queries_length α hnd masks x.val chals).le)
    stmt prf A hinit
  obtain ⟨h1, h2, h3⟩ := h
  rw [bcsQromExtractorState_composedSubIOP] at h1 h2 h3
  refine ⟨h1, ?_, ?_⟩
  · refine Eq.trans ?_ (h2.trans ?_)
    · exact congrArg (measureProb _) (Finset.ext fun _ => by
        simp only [mem_filter]
        rw [bcsVerifyFromAcc_composedSubIOP])
    · exact Finset.expect_congr rfl fun _ _ =>
        congrArg (measureProb _) (Finset.ext fun _ => by
          simp only [mem_filter]
          rw [bcsVerifyFixedLen_composedSubIOP])
  · exact (le_of_eq (congrArg (measureProb _) (Finset.ext fun ⟨_, _, _⟩ => by
      simp only [mem_filter]
      rw [bcsVerifyFromAcc_composedSubIOP]))).trans h3

open Classical in
/-- Expanded polynomial form of
`composedSumcheckLigeroIOP_bcs_qrom_deterministic_rbr_knowledge_soundness`, after [CMS2019]
(locator not verified; general probabilistic and state-restoration knowledge soundness remain open
in #6042 and #5293):
`12 * Q_FS'² * ε + 12 * Q_MT'² * (3 * Q_MT' + (μ + 3) * Q_FS') / 2^σ + 2 * (μ + 3) / |Chal| +
 2 * q_V / 2^σ`. -/
theorem composedSumcheckLigeroIOP_bcs_qrom_deterministic_rbr_knowledge_soundness_expanded
    {F : Type} [Field F] [DecidableEq F] [Fintype F]
    {μ dSc m nLin nQuad w n k d rRep t e σ : ℕ} [NeZero n] {α : Fin n → F}
    (hα : Function.Injective α) (hk : 1 ≤ k) (he : 2 * e + k ≤ n) (hSdeg : 2 * k - 1 ≤ n - e)
    (hnd : n ≤ 2 ^ d)
    (masks : LigeroBlinding F n rRep := zeroBlinding F n rRep)
    {encSym : ComposedOracleSym F dSc m n rRep → List Bool}
    {decSym : List Bool → ComposedOracleSym F dSc m n rRep}
    (hdec : Function.LeftInverse decSym encSym)
    (defaultSym : ComposedOracleSym F dSc m n rRep)
    {ι_MT ι_FS W : Type*} [Fintype ι_MT] [DecidableEq ι_MT] [Fintype ι_FS] [DecidableEq ι_FS]
    [Fintype W] (x₁₀ : ι_MT) (x₂₀ : ι_FS) (w₀ : W)
    (stmtSet : Set (ComposedStmt F μ dSc m nLin nQuad w n k α))
    (toBits : ι_MT → List Bool) (mtEnc : List Bool → ι_MT)
    (fsDecode : ι_FS → BCSFSQuery (ComposedStmt F μ dSc m nLin nQuad w n k α)
      (ComposedChal F m nLin nQuad n rRep t))
    (fsEnc : BCSFSQuery (ComposedStmt F μ dSc m nLin nQuad w n k α)
      (ComposedChal F m nLin nQuad n rRep t) → ι_FS)
    (hfs_inv : ∀ x ∈ stmtSet, ∀ (roots : Fin (μ + 3) → List Bool) (j : Fin (μ + 3))
      (chals : Fin (μ + 3) → ComposedChal F m nLin nQuad n rRep t),
      (∀ i, (roots i).length = σ) →
      fsDecode (fsEnc (x, rootPrefix roots j, List.ofFn (prefixChallenges chals j))) =
        (x, rootPrefix roots j, List.ofFn (prefixChallenges chals j)))
    (hmt_leaf : ∀ val : ComposedOracleSym F dSc m n rRep,
      toBits (mtEnc (encSym val)) = encSym val)
    (hmt_node : d ≠ 0 → ∀ l₁ l₂ : List Bool, l₁.length = σ → l₂.length = σ →
      toBits (mtEnc (encProd encBits encBits (l₁, l₂))) = encProd encBits encBits (l₁, l₂))
    (stmt : TwoAdvReg ι_MT (BitString σ) ι_FS (ComposedChal F m nLin nQuad n rRep t) W →
      {x // x ∈ stmtSet})
    (prf : TwoAdvReg ι_MT (BitString σ) ι_FS (ComposedChal F m nLin nQuad n rRep t) W →
      BCSProof (μ + 3) (ComposedOracleSym F dSc m n rRep))
    (A : TwoChannelQromAlg ι_MT (BitString σ) ι_FS (ComposedChal F m nLin nQuad n rRep t) W)
    (hinit : ‖A.init‖ ≤ 1) :
    let K : ℕ := μ + 1 + t
    let iop := composedSumcheckLigeroIOP (μ := μ) (dSc := dSc) (m := m) (nLin := nLin)
      (nQuad := nQuad) (w := w) (k := k) (rRep := rRep) (t := t) α hnd masks
    let stmtVal := fun a => (stmt a).val
    let ψ_ext := bcsQromExtractorState (K := K) x₁₀ x₂₀ w₀ iop encSym stmtVal prf mtEnc fsEnc A
    let Q_MT' : ℝ := ((schedCountChan1 A.sched A.sched.length + K * (d + 1) : ℕ) : ℝ)
    let Q_FS' : ℝ := ((schedCountChan2 A.sched A.sched.length + (μ + 3) : ℕ) : ℝ)
    let ε := composedEscapeReal F dSc n k rRep t e
    (∀ (P : TwoAdvReg ι_MT (BitString σ) ι_FS (ComposedChal F m nLin nQuad n rRep t) W → Prop)
        [DecidablePred P],
      measureProb ψ_ext (univ.filter fun p => P (bcsAugOrig p.1)) =
        𝔼 H : (ι_MT → BitString σ) × (ι_FS → ComposedChal F m nLin nQuad n rRep t),
          measureProb (A.runAt H.1 H.2 A.sched.length) (univ.filter P)) ∧
    measureProb ψ_ext
      (univ.filter fun p =>
        bcsVerifyFromAcc iop stmtVal prf (bcsAugOrig p.1) (bcsAugChals p.1) (bcsAugMt p.1) =
          true) =
      (𝔼 H : (ι_MT → BitString σ) × (ι_FS → ComposedChal F m nLin nQuad n rRep t),
        measureProb (A.runAt H.1 H.2 A.sched.length)
          (univ.filter fun a =>
            bcsVerifyFixedLen iop (fun _ b => List.ofFn (H.1 (mtEnc b))) [] σ encSym
              (chainedFS (H.2 ∘ fsEnc)) (stmtVal a) (prf a) = true)) ∧
    measureProb ψ_ext
      (univ.filter fun ⟨eReg, D_MT, _⟩ =>
        bcsVerifyFromAcc iop stmtVal prf (bcsAugOrig eReg) (bcsAugChals eReg) (bcsAugMt eReg) =
            true ∧
          ¬ composedRel (stmtVal (bcsAugOrig eReg))
            (composedIopExtract hnd e (stmtVal (bcsAugOrig eReg))
              (bcsExtractOracles decSym defaultSym (dbToTrace toBits D_MT) d
                (prf (bcsAugOrig eReg)).roots))) ≤
      12 * Q_FS' ^ 2 * ε +
        12 * Q_MT' ^ 2 * (3 * Q_MT' + ((μ + 3 : ℕ) : ℝ) * Q_FS') / (2 : ℝ) ^ σ +
        2 * ((μ + 3 : ℕ) : ℝ) / (Fintype.card (ComposedChal F m nLin nQuad n rRep t) : ℝ) +
        2 * ((K * (d + 1) : ℕ) : ℝ) / (2 : ℝ) ^ σ := by
  obtain ⟨h1, h2, h3⟩ := composedSumcheckLigeroIOP_bcs_qrom_deterministic_rbr_knowledge_soundness
    hα hk he hSdeg hnd masks hdec defaultSym x₁₀ x₂₀ w₀ stmtSet toBits mtEnc fsDecode fsEnc
    hfs_inv hmt_leaf hmt_node stmt prf A hinit
  exact ⟨h1, h2, h3.trans <| by
    linarith [cms_sq_expand (σ := σ)
      (schedCountChan1 A.sched A.sched.length + (μ + 1 + t) * (d + 1))
      (schedCountChan2 A.sched A.sched.length + (μ + 3)) (μ + 3)
      (composedEscapeReal_nonneg F dSc n k rRep t e)]⟩

end ComposedQromMain

/-! ### Inline non-vacuity witnesses (`ZMod 1009`, `d = 4`, `Q_MT = Q_FS = 1`) -/

section NonVacuity

private theorem instFactPrime1009 : Fact (Nat.Prime 1009) := ⟨by norm_num⟩
attribute [local instance] instFactPrime1009

private abbrev QromWitSym : Type := ComposedOracleSym (ZMod 1009) 1 1 14 2
private abbrev QromWitChal : Type := ComposedChal (ZMod 1009) 1 1 0 14 2 16

private def qromWitEval : Fin 14 → ZMod 1009 := fun i => (i.val : ZMod 1009)

private theorem qromWitEval_inj : Function.Injective qromWitEval := by
  intro i j hij
  have hv : (i.val : ZMod 1009).val = (j.val : ZMod 1009).val := congrArg ZMod.val hij
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)] at hv
  exact Fin.ext hv

private noncomputable def qromWitStmt :
    ComposedStmt (ZMod 1009) 1 1 1 1 0 1 14 2 qromWitEval where
  scPoly _ := 0
  hScDeg _ _ _ := by simp only [MvPolynomial.degreeOf_zero, Nat.zero_le]
  claimedSum := 0
  baseRel _ := False
  derivedLigero _ _ :=
    { A := fun _ _ _ => 0, hA := fun _ _ => Submodule.zero_mem _, b := fun _ => 1,
      xRow := Fin.elim0, yRow := Fin.elim0, zRow := Fin.elim0,
      slotEval := fun _ => LinearMap.proj 0 }
  hBind _ _ _ := fun ⟨_, hlin, _⟩ => by
    have h0 := hlin 0
    simp only [LigeroFullStmt.verTarget, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, LinearMap.proj_apply, zero_mul] at h0
    exact absurd h0 (by decide)
  hComplete _ _ _ hFalse _ := hFalse.elim

private def qromWitZeroDigest : List Bool := List.ofFn (0 : BitString 28)

private def qromWitZeroResp : LigeroRespSym (ZMod 1009) 14 2 :=
  ⟨fun _ _ => 0, fun _ _ => 0, fun _ _ => 0⟩

private def qromWitZeroCol : LigeroColSym (ZMod 1009) 1 2 :=
  ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0⟩

private def qromWitOpeningSym : ℕ → QromWitSym
  | 0 => .scPolySym (fun _ => 0)
  | 1 => .respSym qromWitZeroResp
  | _ => .colSym qromWitZeroCol

private def qromWitPrf : BCSProof 4 QromWitSym where
  roots _ := qromWitZeroDigest
  openings := List.ofFn fun i : Fin 18 =>
    { leaf := qromWitOpeningSym i.val, path := List.replicate 4 qromWitZeroDigest }

private noncomputable def qromWitEncSym (s : QromWitSym) : List Bool :=
  List.replicate (Fintype.equivFin QromWitSym s).val true

private noncomputable def qromWitDecSym (bs : List Bool) : QromWitSym :=
  if h : bs.length < Fintype.card QromWitSym then (Fintype.equivFin QromWitSym).symm ⟨bs.length, h⟩
  else .syncSym

private theorem qromWitDecSym_leftInv : Function.LeftInverse qromWitDecSym qromWitEncSym :=
  fun s => by simp [qromWitEncSym, qromWitDecSym]

private abbrev QromWitMT : Type := QromWitSym ⊕ (BitString 28 × BitString 28)

private noncomputable def qromWitToBits : QromWitMT → List Bool
  | .inl s => qromWitEncSym s
  | .inr (x, y) => encProd encBits encBits (List.ofFn x, List.ofFn y)

private noncomputable def qromWitMtEnc : List Bool → QromWitMT :=
  Function.invFun qromWitToBits

private theorem qromWit_hmt_leaf (s : QromWitSym) :
    qromWitToBits (qromWitMtEnc (qromWitEncSym s)) = qromWitEncSym s :=
  Function.invFun_eq ⟨.inl s, rfl⟩

private theorem qromWit_hmt_node (_ : (4 : ℕ) ≠ 0) (l₁ l₂ : List Bool)
    (h1 : l₁.length = 28) (h2 : l₂.length = 28) :
    qromWitToBits (qromWitMtEnc (encProd encBits encBits (l₁, l₂))) =
      encProd encBits encBits (l₁, l₂) :=
  Function.invFun_eq ⟨.inr (BitString.ofList 28 l₁, BitString.ofList 28 l₂), by
    simp only [qromWitToBits, BitString.ofFn_ofList h1, BitString.ofFn_ofList h2]⟩

private noncomputable def qromWitSatStmt :
    ComposedStmt (ZMod 1009) 1 1 1 1 0 1 14 2 qromWitEval where
  scPoly _ := 0
  hScDeg _ _ _ := by simp only [MvPolynomial.degreeOf_zero, Nat.zero_le]
  claimedSum := 0
  baseRel _ := True
  derivedLigero _ claim :=
    { A := fun _ _ _ => 0, hA := fun _ _ => Submodule.zero_mem _, b := fun _ => claim,
      xRow := Fin.elim0, yRow := Fin.elim0, zRow := Fin.elim0,
      slotEval := fun _ => LinearMap.proj 0 }
  hBind _ _ _ := fun ⟨_, hlin, _⟩ => ⟨trivial, by
    simpa [LigeroFullStmt.verTarget] using hlin 0⟩
  hComplete _ hVrs _ _ _ := ⟨hVrs, fun _ => by simp [LigeroFullStmt.verTarget],
    fun q => Fin.elim0 q⟩

private noncomputable def qromWitStmtSet :
    Set (ComposedStmt (ZMod 1009) 1 1 1 1 0 1 14 2 qromWitEval) :=
  {qromWitStmt, qromWitSatStmt}

private noncomputable local instance : Fintype {x // x ∈ qromWitStmtSet} :=
  ((Set.finite_singleton qromWitSatStmt).insert qromWitStmt).fintype

private abbrev QromWitFS : Type :=
  Σ j : Fin 4, ({x // x ∈ qromWitStmtSet} × (Fin (j.val + 1) → BitString 28) ×
    (Fin j.val → QromWitChal))

private noncomputable def qromWitFsDecode :
    QromWitFS → BCSFSQuery (ComposedStmt (ZMod 1009) 1 1 1 1 0 1 14 2 qromWitEval) QromWitChal
  | ⟨_, x, rts, ch⟩ => (x.val, List.ofFn (fun i => List.ofFn (rts i)), List.ofFn ch)

private noncomputable def qromWitFsEnc :
    BCSFSQuery (ComposedStmt (ZMod 1009) 1 1 1 1 0 1 14 2 qromWitEval) QromWitChal → QromWitFS :=
  haveI : Nonempty QromWitFS := ⟨⟨0, ⟨qromWitStmt, Or.inl rfl⟩, fun _ => 0, Fin.elim0⟩⟩
  Function.invFun qromWitFsDecode

private theorem qromWit_hfs_inv
    (x : ComposedStmt (ZMod 1009) 1 1 1 1 0 1 14 2 qromWitEval) (hx : x ∈ qromWitStmtSet)
    (roots : Fin 4 → List Bool) (j : Fin 4) (chals : Fin 4 → QromWitChal)
    (hroots : ∀ i, (roots i).length = 28) :
    qromWitFsDecode (qromWitFsEnc (x, rootPrefix roots j,
        List.ofFn (prefixChallenges chals j))) =
      (x, rootPrefix roots j, List.ofFn (prefixChallenges chals j)) := by
  have : Nonempty QromWitFS := ⟨⟨0, ⟨qromWitStmt, Or.inl rfl⟩, fun _ => 0, Fin.elim0⟩⟩
  refine Function.invFun_eq ⟨⟨j, ⟨x, hx⟩,
    fun t => BitString.ofList 28 (roots ⟨t.val, Nat.lt_of_lt_of_le t.isLt j.isLt⟩),
    prefixChallenges chals j⟩, ?_⟩
  simp only [qromWitFsDecode, rootPrefix, BitString.ofFn_ofList (hroots _)]

private noncomputable local instance instDecEqQromWitMT : DecidableEq QromWitMT :=
  Classical.decEq _
private noncomputable local instance instDecEqQromWitFS : DecidableEq QromWitFS :=
  Classical.decEq _

private def qromWitZeroChal : QromWitChal :=
  ⟨0, fun _ => ⟨fun _ => 0, fun _ => 0, fun _ => 0⟩, fun _ => ⟨0, by decide⟩⟩

private noncomputable def qromWitFsInit : QromWitFS :=
  ⟨0, ⟨qromWitStmt, Or.inl rfl⟩, fun _ => 0, Fin.elim0⟩

private noncomputable def qromWitAlg :
    TwoChannelQromAlg QromWitMT (BitString 28) QromWitFS QromWitChal Unit where
  sched := [false, true]
  init := ket ((.inl .syncSym, 0), (qromWitFsInit, qromWitZeroChal), ())
  unitary _ := LinearIsometry.id

private theorem qromWitAlg_norm_init : ‖qromWitAlg.init‖ = 1 := norm_ket _

private theorem qromWit_hnd : 14 ≤ 2 ^ 4 := by decide

private theorem qromWit_bcsVerify_zero :
    bcsVerifyFixedLen (composedSumcheckLigeroIOP (μ := 1) (dSc := 1) (m := 1) (nLin := 1)
        (nQuad := 0) (w := 1) (k := 2) (rRep := 2) (t := 16) qromWitEval qromWit_hnd)
      (fun _ _ => List.ofFn (0 : BitString 28)) [] 28 qromWitEncSym
      (chainedFS ((fun _ : QromWitFS => qromWitZeroChal) ∘ qromWitFsEnc))
      qromWitStmt qromWitPrf = true := by
  have hch : bcsChallenge (chainedFS ((fun _ : QromWitFS => qromWitZeroChal) ∘ qromWitFsEnc))
      qromWitStmt qromWitPrf.roots = fun _ => qromWitZeroChal := rfl
  have hrtlen : (List.finRange 4).all (fun j => (qromWitPrf.roots j).length == 28) = true :=
    List.all_eq_true.mpr fun _ _ => beq_iff_eq.mpr List.length_ofFn
  dsimp only [bcsVerifyFixedLen, bcsVerify]
  rw [hrtlen, Bool.true_and, hch]
  simp only [Bool.and_eq_true, beq_iff_eq]
  refine ⟨⟨by
    rw [composedSumcheckLigeroIOP_queries_length]
    simp only [qromWitPrf, List.length_ofFn], ?_⟩, ?_⟩
  · rw [List.all_eq_true]
    intro p hp
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hp
    rw [List.getElem_zip]
    have hq0 : ∀ x ∈ (composedSumcheckLigeroIOP (μ := 1) (dSc := 1) (m := 1) (nLin := 1)
        (nQuad := 0) (w := 1) (k := 2) (rRep := 2) (t := 16) qromWitEval qromWit_hnd).queries
        qromWitStmt (fun _ => qromWitZeroChal), x.2.val = 0 := by
      intro x hx
      simp only [composedSumcheckLigeroIOP, qromWitZeroChal, List.mem_append, List.mem_singleton,
        List.mem_ofFn] at hx
      rcases hx with (⟨_, rfl⟩ | rfl) | ⟨_, rfl⟩ <;> rfl
    simp only [MerkleOpening.verify, qromWitPrf, List.getElem_ofFn, hq0 _ (List.getElem_mem _),
      merkleVerify_eq_true_iff, List.length_replicate, true_and]
    exact ⟨by decide, fun s hs => by rw [(List.mem_replicate.mp hs).2], rfl⟩
  · dsimp only [composedSumcheckLigeroIOP]
    have hmap_len : (List.map MerkleOpening.leaf qromWitPrf.openings).length = 1 + 1 + 16 := by
      simp [qromWitPrf]
    rw [dite_eq_left_of_eq_true (eq_true hmap_len)]
    have hpoly : Polynomial.ofFn 2 (fun _ : Fin 2 => (0 : ZMod 1009)) = 0 :=
      Polynomial.ofFn_zero 2
    have hleaf0 : (List.map MerkleOpening.leaf qromWitPrf.openings)[0]'(by omega) =
        .scPolySym (fun _ => 0) := by simp [qromWitPrf, qromWitOpeningSym]
    have hleaf1 : (List.map MerkleOpening.leaf qromWitPrf.openings)[1]'(by omega) =
        .respSym qromWitZeroResp := by simp [qromWitPrf, qromWitOpeningSym]
    have hleafCol (q : Fin 16) :
        (List.map MerkleOpening.leaf qromWitPrf.openings)[1 + 1 + q.val]'(by omega) =
          .colSym qromWitZeroCol := by
      simp only [List.getElem_map, qromWitPrf, List.getElem_ofFn, qromWitOpeningSym,
        show 1 + 1 + q.val = q.val + 2 by omega]
    have hsc : scTraceFold qromWitStmt.claimedSum
        (List.ofFn fun i : Fin 1 =>
          (scPolyOfSym ((List.map MerkleOpening.leaf qromWitPrf.openings)[i.val]),
            qromWitZeroChal.scChal)) = (true, 0) := by
      rw [List.ofFn_succ, List.ofFn_zero]
      simp [hleaf0, scPolyOfSym, scTraceFold, hpoly, qromWitStmt]
    rw [hsc]
    simp only [hleaf1, hleafCol, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
      decide_eq_true_eq]
    refine ⟨fun _ => ⟨Submodule.zero_mem _, Submodule.zero_mem _, Submodule.zero_mem _, ?_,
        fun _ => map_zero _⟩, fun _ _ => ?_⟩
    · simp [qromWitZeroResp, qromWitZeroChal, LigeroFullStmt.verTarget, qromWitStmt]
    · simp [qromWitZeroResp, qromWitZeroCol, qromWitZeroChal, qromWitStmt]

private theorem qromWit_rhs_lt_one :
    let K : ℕ := 1 + 1 + 16
    let Q_MT' : ℝ := ((1 + K * (4 + 1) : ℕ) : ℝ)
    let Q_FS' : ℝ := ((1 + (1 + 3) : ℕ) : ℝ)
    let ε := composedEscapeReal (ZMod 1009) 1 14 2 2 16 6
    12 * Q_FS' ^ 2 * ε +
      12 * Q_MT' ^ 2 * (3 * Q_MT' + ((1 + 3 : ℕ) : ℝ) * Q_FS') / (2 : ℝ) ^ (28 : ℕ) +
      2 * ((1 + 3 : ℕ) : ℝ) / (Fintype.card QromWitChal : ℝ) +
      2 * ((K * (4 + 1) : ℕ) : ℝ) / (2 : ℝ) ^ (28 : ℕ) < 1 := by
  have hj : johnsonThreshold 14 2 = 7 := by
    have h1 : johnsonThreshold 14 2 ≤ 7 := johnsonThreshold_le_iff.mpr (by decide)
    have h2 : ¬ johnsonThreshold 14 2 ≤ 6 := johnsonThreshold_le_iff.not.mpr (by decide)
    omega
  have hε : composedEscapeReal (ZMod 1009) 1 14 2 2 16 6 = (1 : ℝ) / 1009 := by
    dsimp only [composedEscapeReal]
    rw [ZMod.card 1009, hj]
    norm_num
  have hchal : (1009 : ℝ) ≤ Fintype.card QromWitChal := by
    have hinj : Function.Injective (fun z : ZMod 1009 =>
        ({ scChal := z, ligRep := qromWitZeroChal.ligRep,
           colQuery := qromWitZeroChal.colQuery } : QromWitChal)) :=
      fun _ _ h => congrArg ComposedChal.scChal h
    exact_mod_cast (ZMod.card 1009).symm.le.trans (Fintype.card_le_of_injective _ hinj)
  have hinv : 2 * ((1 + 3 : ℕ) : ℝ) / (Fintype.card QromWitChal : ℝ) ≤ 8 / 1009 := by
    rw [show 2 * ((1 + 3 : ℕ) : ℝ) = (8 : ℝ) by norm_num]
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hchal
  have hnum :
      12 * (((1 + (1 + 3) : ℕ) : ℝ)) ^ 2 * (1 / 1009 : ℝ) +
        12 * (((1 + (1 + 1 + 16) * (4 + 1) : ℕ) : ℝ)) ^ 2 *
          (3 * (((1 + (1 + 1 + 16) * (4 + 1) : ℕ) : ℝ)) +
            ((1 + 3 : ℕ) : ℝ) * (((1 + (1 + 3) : ℕ) : ℝ))) / (2 : ℝ) ^ (28 : ℕ) +
        (8 / 1009 : ℝ) +
        2 * (((1 + 1 + 16) * (4 + 1) : ℕ) : ℝ) / (2 : ℝ) ^ (28 : ℕ) < 1 := by
    norm_num
  dsimp only
  rw [hε]
  linarith

private theorem expect_univ_pos_of_pos {γ : Type*} {inst : Fintype γ} {f : γ → ℝ}
    (hnn : ∀ g, 0 ≤ f g) (g₀ : γ) (h0 : 0 < f g₀) :
    0 < (@Finset.univ γ inst).expect f :=
  Finset.expect_pos' (fun g _ => hnn g) ⟨g₀, @Finset.mem_univ γ inst g₀, h0⟩

-- Non-vacuity witness for `composedSumcheckLigeroIOP_bcs_qrom_soundness` (`ZMod 1009`, `d = 4`,
-- `Q_MT = Q_FS = 1`): `0 < LHS ≤ RHS < 1`.
open Classical in
private example :
    let K : ℕ := 1 + 1 + 16
    let iop := composedSumcheckLigeroIOP (μ := 1) (dSc := 1) (m := 1) (nLin := 1) (nQuad := 0)
      (w := 1) (k := 2) (rRep := 2) (t := 16) qromWitEval qromWit_hnd
    let lhs := 𝔼 H : (QromWitMT → BitString 28) × (QromWitFS → QromWitChal),
      measureProb (qromWitAlg.runAt H.1 H.2 qromWitAlg.sched.length)
        (univ.filter fun _ => (¬ ∃ wit, composedRel qromWitStmt wit) ∧
          bcsVerifyFixedLen iop (fun _ b => List.ofFn (H.1 (qromWitMtEnc b))) [] 28 qromWitEncSym
            (chainedFS (H.2 ∘ qromWitFsEnc)) qromWitStmt qromWitPrf = true)
    let Q_MT' : ℝ := ((1 + K * (4 + 1) : ℕ) : ℝ)
    let Q_FS' : ℝ := ((1 + (1 + 3) : ℕ) : ℝ)
    let ε := composedEscapeReal (ZMod 1009) 1 14 2 2 16 6
    let rhs :=
      (Q_MT' * Real.sqrt (6 * (3 * Q_MT' + ((1 + 3 : ℕ) : ℝ) * Q_FS') / (2 : ℝ) ^ (28 : ℕ)) +
        Q_FS' * Real.sqrt (6 * ε)) ^ 2 +
        2 * ((1 + 3 : ℕ) : ℝ) / (Fintype.card QromWitChal : ℝ) +
        2 * ((K * (4 + 1) : ℕ) : ℝ) / (2 : ℝ) ^ (28 : ℕ)
    0 < lhs ∧ lhs ≤ rhs ∧ rhs < 1 := by
  have hb := composedSumcheckLigeroIOP_bcs_qrom_soundness (e := 6) (σ := 28) qromWitEval_inj
    (by decide) (by decide) (by decide) qromWit_hnd (zeroBlinding _ 14 2)
    qromWitDecSym_leftInv.injective qromWitStmtSet qromWitToBits qromWitMtEnc
    qromWitFsDecode qromWitFsEnc qromWit_hfs_inv qromWit_hmt_leaf qromWit_hmt_node
    (fun _ => ⟨qromWitStmt, Or.inl rfl⟩) (fun _ => qromWitPrf)
    qromWitAlg qromWitAlg_norm_init.le
  intro K iop lhs Q_MT' Q_FS' ε rhs
  have hunsat : ¬ ∃ wit, composedRel qromWitStmt wit := fun ⟨_, _, _, hf⟩ => hf
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [lhs]
    refine expect_univ_pos_of_pos (fun _ => measureProb_nonneg _ _)
      (fun _ => 0, fun _ => qromWitZeroChal) ?_
    have huniv :
        (univ.filter fun _ : TwoAdvReg QromWitMT (BitString 28) QromWitFS QromWitChal Unit =>
          (¬ ∃ wit, composedRel qromWitStmt wit) ∧
            bcsVerifyFixedLen iop (fun _ _ => List.ofFn (0 : BitString 28)) [] 28 qromWitEncSym
              (chainedFS ((fun _ : QromWitFS => qromWitZeroChal) ∘ qromWitFsEnc))
              qromWitStmt qromWitPrf = true) = univ :=
      Finset.filter_true_of_mem fun _ _ => ⟨hunsat, qromWit_bcsVerify_zero⟩
    dsimp only
    rw [huniv, measureProb_univ, qromWitAlg.norm_runAt, qromWitAlg_norm_init, one_pow]
    exact zero_lt_one
  · dsimp only [lhs, rhs, Q_MT', Q_FS', ε, K, iop] at hb ⊢
    simp only [show schedCountChan1 qromWitAlg.sched qromWitAlg.sched.length = 1 from rfl,
      show schedCountChan2 qromWitAlg.sched qromWitAlg.sched.length = 1 from rfl] at hb
    refine (le_of_eq ?_).trans hb
    exact Finset.expect_congr (Finset.ext fun _ => by simp only [mem_univ]) fun _ _ =>
      congrArg (measureProb _) (Finset.ext fun _ => by simp only [mem_filter, mem_univ, true_and])
  · have hexp := cms_sq_expand (σ := 28) (1 + K * (4 + 1)) (1 + (1 + 3)) (1 + 3)
      (composedEscapeReal_nonneg (ZMod 1009) 1 14 2 2 16 6)
    have hlt : 12 * Q_FS' ^ 2 * ε +
        12 * Q_MT' ^ 2 * (3 * Q_MT' + ((1 + 3 : ℕ) : ℝ) * Q_FS') / (2 : ℝ) ^ (28 : ℕ) +
        2 * ((1 + 3 : ℕ) : ℝ) / (Fintype.card QromWitChal : ℝ) +
        2 * ((K * (4 + 1) : ℕ) : ℝ) / (2 : ℝ) ^ (28 : ℕ) < 1 := qromWit_rhs_lt_one
    dsimp only [rhs, Q_MT', Q_FS', ε] at hexp hlt ⊢
    linarith

@[instance_reducible]
private noncomputable def qromWitExtFintype :
    Fintype (TwoAdvReg QromWitMT (BitString 28) QromWitFS QromWitChal
        (BcsAugWork (1 + 3) 4 28 (1 + 1 + 16) QromWitMT QromWitFS QromWitChal Unit) ×
      (OracleDB QromWitMT (BitString 28) × OracleDB QromWitFS QromWitChal)) :=
  @instFintypeProd _ _
    (@instFintypeProd _ _ inferInstance (@instFintypeProd _ _ inferInstance
      (inferInstanceAs (Fintype (Unit ×
        TwoAdvReg QromWitMT (BitString 28) QromWitFS QromWitChal Unit ×
        (Fin (1 + 3) → QromWitChal) × (Fin ((1 + 1 + 16) * (4 + 1)) → BitString 28))))))
    (@instFintypeProd _ _ Pi.instFintype Pi.instFintype)

attribute [local instance] qromWitExtFintype

-- Non-vacuity witness for
-- `composedSumcheckLigeroIOP_bcs_qrom_deterministic_rbr_knowledge_soundness_expanded`
-- (`ZMod 1009`, `d = 4`, `Q_MT = Q_FS = 1`): satisfiability on the same layout, `0 < pAcc`, and
-- `0 < pFail ≤ rhs < 1`.
open Classical in
private example :
    let K : ℕ := 1 + 1 + 16
    let iop := composedSumcheckLigeroIOP (μ := 1) (dSc := 1) (m := 1) (nLin := 1) (nQuad := 0)
      (w := 1) (k := 2) (rRep := 2) (t := 16) qromWitEval qromWit_hnd
    let ψ_ext := bcsQromExtractorState (K := K) (Sum.inl .syncSym : QromWitMT)
      qromWitFsInit () iop qromWitEncSym (fun _ => qromWitStmt)
      (fun _ => qromWitPrf) qromWitMtEnc qromWitFsEnc qromWitAlg
    let pAcc := measureProb ψ_ext (univ.filter fun p =>
      bcsVerifyFromAcc iop (fun _ => qromWitStmt) (fun _ => qromWitPrf)
        (bcsAugOrig p.1) (bcsAugChals p.1) (bcsAugMt p.1) = true)
    let pFail := measureProb ψ_ext (univ.filter fun ⟨eReg, D_MT, _⟩ =>
      bcsVerifyFromAcc iop (fun _ => qromWitStmt) (fun _ => qromWitPrf)
          (bcsAugOrig eReg) (bcsAugChals eReg) (bcsAugMt eReg) = true ∧
        ¬ composedRel qromWitStmt
          (composedIopExtract qromWit_hnd 6 qromWitStmt
            (bcsExtractOracles qromWitDecSym .syncSym (dbToTrace qromWitToBits D_MT) 4
              qromWitPrf.roots)))
    let Q_MT' : ℝ := ((1 + K * (4 + 1) : ℕ) : ℝ)
    let Q_FS' : ℝ := ((1 + (1 + 3) : ℕ) : ℝ)
    let ε := composedEscapeReal (ZMod 1009) 1 14 2 2 16 6
    let rhs :=
      12 * Q_FS' ^ 2 * ε +
        12 * Q_MT' ^ 2 * (3 * Q_MT' + ((1 + 3 : ℕ) : ℝ) * Q_FS') / (2 : ℝ) ^ (28 : ℕ) +
        2 * ((1 + 3 : ℕ) : ℝ) / (Fintype.card QromWitChal : ℝ) +
        2 * ((K * (4 + 1) : ℕ) : ℝ) / (2 : ℝ) ^ (28 : ℕ)
    (∃ (x : ComposedStmt (ZMod 1009) 1 1 1 1 0 1 14 2 qromWitEval)
        (wit : Fin 1 → Fin 14 → ZMod 1009), composedRel x wit) ∧
      0 < pAcc ∧ 0 < pFail ∧ pFail ≤ rhs ∧ rhs < 1 := by
  obtain ⟨_, hacc_eq, hfail_le⟩ :=
    composedSumcheckLigeroIOP_bcs_qrom_deterministic_rbr_knowledge_soundness_expanded
      (e := 6) (σ := 28) qromWitEval_inj (by decide) (by decide) (by decide) qromWit_hnd
      (zeroBlinding _ 14 2) qromWitDecSym_leftInv .syncSym
      (Sum.inl .syncSym) qromWitFsInit () qromWitStmtSet qromWitToBits qromWitMtEnc
      qromWitFsDecode qromWitFsEnc qromWit_hfs_inv qromWit_hmt_leaf qromWit_hmt_node
      (fun _ => ⟨qromWitStmt, Or.inl rfl⟩) (fun _ => qromWitPrf)
      qromWitAlg qromWitAlg_norm_init.le
  intro K iop ψ_ext pAcc pFail Q_MT' Q_FS' ε rhs
  have hsat : ∃ (x : ComposedStmt (ZMod 1009) 1 1 1 1 0 1 14 2 qromWitEval)
      (wit : Fin 1 → Fin 14 → ZMod 1009), composedRel x wit :=
    ⟨qromWitSatStmt, 0, fun _ => Submodule.zero_mem _,
      by simp [qromWitSatStmt, Cslib.Interactive.Sumcheck.partialSum], trivial⟩
  have hreal_pos : 0 < 𝔼 H : (QromWitMT → BitString 28) × (QromWitFS → QromWitChal),
      measureProb (qromWitAlg.runAt H.1 H.2 qromWitAlg.sched.length)
        (univ.filter fun _ =>
          bcsVerifyFixedLen iop (fun _ b => List.ofFn (H.1 (qromWitMtEnc b))) [] 28 qromWitEncSym
            (chainedFS (H.2 ∘ qromWitFsEnc)) qromWitStmt qromWitPrf = true) := by
    refine expect_univ_pos_of_pos (fun _ => measureProb_nonneg _ _)
      (fun _ => 0, fun _ => qromWitZeroChal) ?_
    have huniv :
        (univ.filter fun _ : TwoAdvReg QromWitMT (BitString 28) QromWitFS QromWitChal Unit =>
          bcsVerifyFixedLen iop (fun _ _ => List.ofFn (0 : BitString 28)) [] 28 qromWitEncSym
            (chainedFS ((fun _ : QromWitFS => qromWitZeroChal) ∘ qromWitFsEnc))
            qromWitStmt qromWitPrf = true) = univ :=
      Finset.filter_true_of_mem fun _ _ => qromWit_bcsVerify_zero
    dsimp only
    rw [huniv, measureProb_univ, qromWitAlg.norm_runAt, qromWitAlg_norm_init, one_pow]
    exact zero_lt_one
  have hacc_pos : 0 < pAcc := lt_of_lt_of_eq hreal_pos (Eq.trans
    (Finset.expect_congr (Finset.ext fun _ => by simp only [mem_univ]) fun _ _ =>
      congrArg (measureProb _) (Finset.ext fun _ => by
        simp only [mem_filter, mem_univ, true_and, iop]))
    (hacc_eq.symm.trans (congrArg (measureProb _) (Finset.ext fun _ => by
      simp only [mem_filter, mem_univ, true_and, iop]))))
  have hfail_eq : pFail = pAcc := congrArg (measureProb ψ_ext) (Finset.ext fun ⟨_, _, _⟩ => by
    simp only [mem_filter, mem_univ, true_and]
    exact and_iff_left fun ⟨_, _, hf⟩ => hf)
  refine ⟨hsat, hacc_pos, hfail_eq ▸ hacc_pos, ?_, qromWit_rhs_lt_one⟩
  dsimp only [pFail, rhs] at hfail_le ⊢
  simp only [show schedCountChan1 qromWitAlg.sched qromWitAlg.sched.length = 1 from rfl,
    show schedCountChan2 qromWitAlg.sched qromWitAlg.sched.length = 1 from rfl] at hfail_le
  exact (le_of_eq (congrArg (measureProb _) (Finset.ext fun ⟨_, _, _⟩ => by
    simp only [mem_filter, mem_univ, true_and, iop]))).trans hfail_le

end NonVacuity

end Cslib.Crypto.Protocols.Ligero
