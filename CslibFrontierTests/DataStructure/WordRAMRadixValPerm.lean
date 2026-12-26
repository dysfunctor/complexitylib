/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Init
import CslibFrontier.DataStructure.Dictionary.WordRAM.RadixSortProg
import CslibFrontierTests.DataStructure.WordRAM.KickTreeTestSupport
import Mathlib.Tactic.FinCases

/-!
# Concrete Boundary, Stability, and Native Execution Tests for `RadixSortProg`

Exercises `RadixSortProg` across `len = 0` and `len = 1` boundaries (including `w = 1` for
`hasAdjDupProg`), `valBits = 0` sorting plus `hasAdjDupProg` (`0` and `1` results), stability on
duplicate keys, `sorted_perm_eq_orderEmbOfFin` recovery, and native `ExecWithin 64` witnesses for
`realizes_radixSortEvenProg` and `realizes_hasAdjDupProg`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.DataStructure.WordRAMRadixValPerm

open Cslib.WordRAM
open Cslib.WordRAM.Realization
open Cslib.DataStructure
open Cslib.DataStructure.Dictionary.WordRAM
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open CslibFrontierTests.DataStructure.WordRAM.KickTreeTestSupport

private theorem ico_disj {a b c d : ℕ} (h : b ≤ c ∨ d ≤ a) :
    Disjoint (Set.Ico a b) (Set.Ico c d) :=
  Set.disjoint_left.mpr fun _ hx hy => by
    simp only [Set.mem_Ico] at hx hy
    omega

private theorem mk_disj_five {A B C D E : Set ℕ}
    (h1 : Disjoint A B) (h2 : Disjoint A C) (h3 : Disjoint A D) (h4 : Disjoint A E)
    (h5 : Disjoint B C) (h6 : Disjoint B D) (h7 : Disjoint B E)
    (h8 : Disjoint C D) (h9 : Disjoint C E) (h10 : Disjoint D E) :
    List.Pairwise Disjoint [A, B, C, D, E] := by
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true, false_implies, implies_true]
  exact ⟨⟨h1, h2, h3, h4⟩, ⟨h5, h6, h7⟩, ⟨h8, h9⟩, h10⟩

private theorem ico_disj_opt {b a₁ a₂ c₁ c₂ : ℕ} (h : b = 0 ∨ a₂ ≤ c₁ ∨ c₂ ≤ a₁) :
    Disjoint (if 0 < b then Set.Ico a₁ a₂ else ∅) (Set.Ico c₁ c₂) := by
  split_ifs with hb
  · exact ico_disj (h.resolve_left (by omega))
  · simp

private theorem ico_disj_opt₂ {b a₁ a₂ c₁ c₂ : ℕ} (h : b = 0 ∨ a₂ ≤ c₁ ∨ c₂ ≤ a₁) :
    Disjoint (if 0 < b then Set.Ico a₁ a₂ else ∅)
      (if 0 < b then Set.Ico c₁ c₂ else ∅) := by
  split_ifs with hb
  · exact ico_disj (h.resolve_left (by omega))
  · simp

private theorem mk_radix_valid {e : RadixSortEnv} {s : Memory.State} (wK wV : ℕ)
    (hw : e.w = 64) (hkb : e.keyBits ≤ 64) (hvb : e.valBits ≤ 64)
    (hrb : e.radBits < 64) (hcb : e.cntBits ≤ 64) (hlen : e.len < 2 ^ e.cntBits)
    (hcw : e.cntWords = packedWords (2 ^ e.radBits) e.cntBits 64)
    (hwK : packedWords e.len e.keyBits 64 = wK)
    (hwV : packedWords e.len e.valBits 64 = wV)
    (h1 : e.keysBase + wK ≤ s.frontier) (h2 : e.tmpKeysBase + wK ≤ s.frontier)
    (h3 : 0 < e.valBits → e.valsBase + wV ≤ s.frontier)
    (h4 : 0 < e.valBits → e.tmpValsBase + wV ≤ s.frontier)
    (h5 : e.cntBase + e.cntWords ≤ s.frontier)
    (h12 : e.keysBase + wK ≤ e.tmpKeysBase ∨ e.tmpKeysBase + wK ≤ e.keysBase)
    (h13 : e.valBits = 0 ∨ e.keysBase + wK ≤ e.valsBase ∨ e.valsBase + wV ≤ e.keysBase)
    (h14 : e.valBits = 0 ∨ e.keysBase + wK ≤ e.tmpValsBase ∨ e.tmpValsBase + wV ≤ e.keysBase)
    (h15 : e.keysBase + wK ≤ e.cntBase ∨ e.cntBase + e.cntWords ≤ e.keysBase)
    (h23 : e.valBits = 0 ∨ e.tmpKeysBase + wK ≤ e.valsBase ∨ e.valsBase + wV ≤ e.tmpKeysBase)
    (h24 : e.valBits = 0 ∨
      e.tmpKeysBase + wK ≤ e.tmpValsBase ∨ e.tmpValsBase + wV ≤ e.tmpKeysBase)
    (h25 : e.tmpKeysBase + wK ≤ e.cntBase ∨ e.cntBase + e.cntWords ≤ e.tmpKeysBase)
    (h34 : e.valBits = 0 ∨ e.valsBase + wV ≤ e.tmpValsBase ∨ e.tmpValsBase + wV ≤ e.valsBase)
    (h35 : e.valBits = 0 ∨ e.valsBase + wV ≤ e.cntBase ∨ e.cntBase + e.cntWords ≤ e.valsBase)
    (h45 : e.valBits = 0 ∨
      e.tmpValsBase + wV ≤ e.cntBase ∨ e.cntBase + e.cntWords ≤ e.tmpValsBase) :
    RadixSortValid 64 e s := by
  refine ⟨hw, hkb, hvb, hrb, hcb, hlen, hcw, fun a ha => ?_, ?_⟩
  · simp only [RadixSortEnv.workReg, RadixSortEnv.keysReg, RadixSortEnv.tmpKeysReg,
      RadixSortEnv.valsReg, RadixSortEnv.tmpValsReg, RadixSortEnv.cntReg,
      RadixSortEnv.reg, hw, hwK, hwV, Set.mem_union, Set.mem_Ico] at ha
    rcases ha with (((ha | ha) | ha) | ha) | ha
    · omega
    · omega
    · split_ifs at ha with hv0
      · have := h3 hv0
        simp only [Set.mem_Ico] at ha
        omega
      · simp at ha
    · split_ifs at ha with hv0
      · have := h4 hv0
        simp only [Set.mem_Ico] at ha
        omega
      · simp at ha
    · omega
  · simp only [RadixSortEnv.keysReg, RadixSortEnv.tmpKeysReg, RadixSortEnv.valsReg,
      RadixSortEnv.tmpValsReg, RadixSortEnv.cntReg, RadixSortEnv.reg, hw, hwK, hwV]
    exact mk_disj_five (ico_disj h12)
      (ico_disj_opt (h13.imp id Or.symm)).symm
      (ico_disj_opt (h14.imp id Or.symm)).symm
      (ico_disj h15)
      (ico_disj_opt (h23.imp id Or.symm)).symm
      (ico_disj_opt (h24.imp id Or.symm)).symm
      (ico_disj h25) (ico_disj_opt₂ h34) (ico_disj_opt h35) (ico_disj_opt h45)

private theorem mk_radix_valid_seq3 {e : RadixSortEnv} {s : Memory.State}
    (hw : e.w = 64) (hkb : e.keyBits ≤ 64) (hvb : e.valBits ≤ 64)
    (hrb : e.radBits < 64) (hcb : e.cntBits ≤ 64) (hlen : e.len < 2 ^ e.cntBits)
    (hcw : e.cntWords = packedWords (2 ^ e.radBits) e.cntBits 64)
    (hwK : packedWords e.len e.keyBits 64 = 3) (hwV : packedWords e.len e.valBits 64 = 3)
    (h1 : e.keysBase + 3 ≤ e.valsBase) (h2 : e.valsBase + 3 ≤ e.tmpKeysBase)
    (h3 : e.tmpKeysBase + 3 ≤ e.tmpValsBase) (h4 : e.tmpValsBase + 3 ≤ e.cntBase)
    (h5 : e.cntBase + e.cntWords ≤ s.frontier) :
    RadixSortValid 64 e s :=
  mk_radix_valid 3 3 hw hkb hvb hrb hcb hlen hcw hwK hwV
    (by omega) (by omega) (fun _ => by omega) (fun _ => by omega) h5
    (Or.inl (by omega)) (Or.inr (Or.inl h1)) (Or.inr (Or.inl (by omega)))
    (Or.inl (by omega)) (Or.inr (Or.inr h2)) (Or.inr (Or.inl h3))
    (Or.inl (by omega)) (Or.inr (Or.inl (by omega))) (Or.inr (Or.inl (by omega)))
    (Or.inr (Or.inl h4))

/-! ## `RadixSortProg`: boundaries, `valBits = 0`, duplicates, stability, and native exec -/

/-- Boundary test (`len = 0` and `len = 1`) for `radixSortEvenProg` and `hasAdjDupProg`,
checking frame preservation at sentinel cell `0` and `dup = 0`. -/
theorem test_radix_len0_and_len1 :
    let e0 : RadixSortEnv := ⟨1, 0, 4, 0, 8, 3, 0, 4, 0, 2, 2, 64⟩
    let e1 : RadixSortEnv := ⟨1, 0, 4, 0, 8, 3, 1, 4, 0, 2, 2, 64⟩
    let k0 : KeyArrayEnv := ⟨1, 0, 4, 64⟩
    let k1 : KeyArrayEnv := ⟨1, 1, 4, 64⟩
    let m : ℕ → ℕ := fun a => if a = 0 then 777 else if a = 1 then 9 else 0
    let s₀ : Memory.State := ⟨m, 20⟩
    let t0 := (Memory.spec 0).clientState s₀ (radixSortEvenProg e0 1)
    let t1 := (Memory.spec 0).clientState s₀ (radixSortEvenProg e1 1)
    (Memory.spec 64).ValidHistory s₀ ((Memory.spec 64).clientHistory s₀ (radixSortEvenProg e0 1)) ∧
    t0.mem 0 = 777 ∧
    extractPairs 1 0 4 0 64 1 t1.mem = [(9, 0)] ∧ t1.mem 0 = 777 ∧
    (Memory.spec 0).clientResult s₀ (hasAdjDupProg k0) = 0 ∧
    (Memory.spec 0).clientResult s₀ (hasAdjDupProg k1) = 0 := by
  intro e0 e1 k0 k1 m s₀ t0 t1
  have hwf : Memory.WellFormed 64 s₀ := ⟨by decide, fun a => by
    dsimp only [s₀, m]
    split_ifs <;> decide⟩
  have hv0 : RadixSortValid 64 e0 s₀ :=
    mk_radix_valid 2 2 rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (fun h => absurd h (Nat.not_lt_zero _))
      (fun h => absurd h (Nat.not_lt_zero _)) (by decide) (by decide) (Or.inl rfl) (Or.inl rfl)
      (by decide) (Or.inl rfl) (Or.inl rfl) (by decide) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
  have hv1 : RadixSortValid 64 e1 s₀ :=
    mk_radix_valid 3 2 rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (fun h => absurd h (Nat.not_lt_zero _))
      (fun h => absurd h (Nat.not_lt_zero _)) (by decide) (by decide) (Or.inl rfl) (Or.inl rfl)
      (by decide) (Or.inl rfl) (Or.inl rfl) (by decide) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
  have hft0 := framedTriple_iff_realization.mp
    (radixSortEvenProg_framedTriple hwf hv0 (hp := 1) (by decide))
  have hft1 := framedTriple_iff_realization.mp
    (radixSortEvenProg_framedTriple hwf hv1 (hp := 1) (by decide))
  have hk0 := framedTriple_iff_realization.mp (hasAdjDupProg_framedTriple (e := k0) (s₀ := s₀)
    ⟨rfl, by decide, by decide, by decide, by decide⟩)
  have hk1 := framedTriple_iff_realization.mp (hasAdjDupProg_framedTriple (e := k1) (s₀ := s₀)
    ⟨rfl, by decide, by decide, by decide, by decide⟩)
  have h0_out : (0 : ℕ) ∉ e0.workReg := by
    simp [RadixSortEnv.workReg, RadixSortEnv.keysReg, RadixSortEnv.tmpKeysReg,
      RadixSortEnv.valsReg, RadixSortEnv.tmpValsReg, RadixSortEnv.cntReg, RadixSortEnv.reg, e0]
  have h1_out : (0 : ℕ) ∉ e1.workReg := by
    simp [RadixSortEnv.workReg, RadixSortEnv.keysReg, RadixSortEnv.tmpKeysReg,
      RadixSortEnv.valsReg, RadixSortEnv.tmpValsReg, RadixSortEnv.cntReg, RadixSortEnv.reg, e1]
  have hfr0 := hft0.2.2.1.mem_eq_of_not_mem (by decide) h0_out
  have hfr1 := hft1.2.2.1.mem_eq_of_not_mem (by decide) h1_out
  have hp1 : extractPairs 1 0 4 0 64 1 s₀.mem = [(9, 0)] := by decide
  have hout1 : extractPairs 1 0 4 0 64 1 t1.mem = [(9, 0)] := by
    rw [hft1.2.2.2.2.1, hp1]
    decide
  have hnd0 : ((List.range 0).map (readPacked 1 4 64 s₀.mem)).Pairwise (· ≤ ·) := by decide
  have hnd1 : ((List.range 1).map (readPacked 1 4 64 s₀.mem)).Pairwise (· ≤ ·) := by decide
  exact ⟨hft0.1, hfr0, hout1, hfr1, (hk0.2.2.2.2.2.2 hnd0).mpr (by decide),
    (hk1.2.2.2.2.2.2 hnd1).mpr (by decide)⟩

/-- Boundary test (`w = 1`, `len = 0` and `len = 1`) for `hasAdjDupProg`. -/
theorem test_hasAdjDup_w1 :
    let k0 : KeyArrayEnv := ⟨1, 0, 1, 1⟩
    let k1 : KeyArrayEnv := ⟨1, 1, 1, 1⟩
    let s₀ : Memory.State := ⟨fun a => if a = 1 then 1 else 0, 10⟩
    (Memory.spec 0).clientResult s₀ (hasAdjDupProg k0) = 0 ∧
    (Memory.spec 0).clientResult s₀ (hasAdjDupProg k1) = 0 := by
  intro k0 k1 s₀
  have h0 := framedTriple_iff_realization.mp (hasAdjDupProg_framedTriple (e := k0) (s₀ := s₀)
    ⟨rfl, by decide, by decide, by decide, by decide⟩)
  have h1 := framedTriple_iff_realization.mp (hasAdjDupProg_framedTriple (e := k1) (s₀ := s₀)
    ⟨rfl, by decide, by decide, by decide, by decide⟩)
  exact ⟨h0.2.2.2.2.2.1.mpr fun _ hj => by simp [k0] at hj,
    h1.2.2.2.2.2.1.mpr fun _ hj => by simp [k1] at hj⟩

private def pack4x4 (a b c d : ℕ) : ℕ :=
  a + b * 16 + c * 256 + d * 4096

/-- `valBits = 0` sorting of `[5, 2, 5, 1]` to `[1, 2, 5, 5]` followed by `hasAdjDupProg = 1`,
plus `hasAdjDupProg = 0` on distinct sorted keys `[1, 2, 5, 7]`. -/
theorem test_radix_valBits0_and_hasAdjDup :
    let e : RadixSortEnv := ⟨1, 0, 4, 0, 7, 3, 4, 4, 0, 2, 4, 64⟩
    let ka : KeyArrayEnv := ⟨1, 4, 4, 64⟩
    let kaDist : KeyArrayEnv := ⟨12, 4, 4, 64⟩
    let m : ℕ → ℕ := fun a =>
      if a = 0 then 777
      else if a = 1 then pack4x4 5 2 5 1
      else if a = 12 then pack4x4 1 2 5 7
      else 0
    let s₀ : Memory.State := ⟨m, 25⟩
    let s₁ := (Memory.spec 0).clientState s₀ (radixSortEvenProg e 1)
    extractPairs 1 0 4 0 64 4 s₁.mem = [(1, 0), (2, 0), (5, 0), (5, 0)] ∧
    s₁.mem 0 = 777 ∧
    (Memory.spec 0).clientResult s₁ (hasAdjDupProg ka) = 1 ∧
    (Memory.spec 0).clientResult s₀ (hasAdjDupProg kaDist) = 0 := by
  intro e ka kaDist m s₀ s₁
  have hwf : Memory.WellFormed 64 s₀ := ⟨by decide, fun a => by
    dsimp only [s₀, m, pack4x4]
    split_ifs <;> decide⟩
  have hv : RadixSortValid 64 e s₀ :=
    mk_radix_valid 3 2 rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (fun h => absurd h (Nat.not_lt_zero _))
      (fun h => absurd h (Nat.not_lt_zero _)) (by decide) (by decide) (Or.inl rfl) (Or.inl rfl)
      (by decide) (Or.inl rfl) (Or.inl rfl) (by decide) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
  have hft := framedTriple_iff_realization.mp
    (radixSortEvenProg_framedTriple hwf hv (hp := 1) (by decide))
  have h0_out : (0 : ℕ) ∉ e.workReg := by
    simp [RadixSortEnv.workReg, RadixSortEnv.keysReg, RadixSortEnv.tmpKeysReg,
      RadixSortEnv.valsReg, RadixSortEnv.tmpValsReg, RadixSortEnv.cntReg, RadixSortEnv.reg, e]
  have hout : extractPairs 1 0 4 0 64 4 s₁.mem = [(1, 0), (2, 0), (5, 0), (5, 0)] :=
    hft.2.2.2.2.1.trans (by decide)
  have hdup1 := framedTriple_iff_realization.mp
    (hasAdjDupProg_framedTriple (e := ka) (s₀ := s₁)
      ⟨rfl, by decide, by decide, by decide, hft.2.2.2.1.1.symm ▸ by decide⟩)
  have hdup0 := framedTriple_iff_realization.mp
    (hasAdjDupProg_framedTriple (e := kaDist) (s₀ := s₀)
      ⟨rfl, by decide, by decide, by decide, by decide⟩)
  have hks1 : (List.range 4).map (readPacked 1 4 64 s₁.mem) = [1, 2, 5, 5] := by
    simpa [extractPairs, List.map_map, Function.comp_def] using congrArg (List.map Prod.fst) hout
  have hres1 : (Memory.spec 0).clientResult s₁ (hasAdjDupProg ka) = 1 := by
    have hnot : ¬([1, 2, 5, 5] : List ℕ).Nodup := by decide
    have hpw : ([1, 2, 5, 5] : List ℕ).Pairwise (· ≤ ·) := by decide
    have := hdup1.2.2.2.2.2.2
    rw [hks1] at this
    have hle := hdup1.2.2.2.2.1
    have hne : (Memory.spec 0).clientResult s₁ (hasAdjDupProg ka) ≠ 0 := fun h0 =>
      hnot ((this hpw).mp h0)
    omega
  have hres0 : (Memory.spec 0).clientResult s₀ (hasAdjDupProg kaDist) = 0 := by
    have hnd : ([1, 2, 5, 7] : List ℕ).Nodup := by decide
    have hpw : ([1, 2, 5, 7] : List ℕ).Pairwise (· ≤ ·) := by decide
    have hks0 : (List.range 4).map (readPacked 12 4 64 s₀.mem) = [1, 2, 5, 7] := by decide
    have := hdup0.2.2.2.2.2.2
    rw [hks0] at this
    exact (this hpw).mpr hnd
  exact ⟨hout, hft.2.2.1.mem_eq_of_not_mem (by decide) h0_out, hres1, hres0⟩

/-- Stability test on duplicate keys `[(3, 10), (1, 20), (3, 30), (2, 40)]` and canonical
`sorted_perm_eq_orderEmbOfFin` recovery on distinct keys `[(3, 30), (1, 10), (2, 20)]`. -/
theorem test_radix_stability_and_orderEmbOfFin :
    let e : RadixSortEnv := ⟨1, 4, 7, 10, 13, 3, 4, 4, 8, 2, 4, 64⟩
    let m : ℕ → ℕ := fun a =>
      if a = 1 then pack4x4 3 1 3 2
      else if a = 4 then 10 + 20 * 256 + 30 * 65536 + 40 * 16777216
      else 0
    let s₀ : Memory.State := ⟨m, 25⟩
    let s₁ := (Memory.spec 0).clientState s₀ (radixSortEvenProg e 1)
    extractPairs 1 4 4 8 64 4 s₁.mem = [(1, 20), (2, 40), (3, 10), (3, 30)] ∧
    let S : Finset (Fin 8) := {⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩}
    let out := radixSortPasses 2 2 [(3, 30), (1, 10), (2, 20)]
    ∀ (hS : S.card = 3) (r : Fin 3),
      out[r.val]'(by
        rw [(radixSortPasses_perm_and_sorted _
          (fun _ h => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at h
            rcases h with rfl | rfl | rfl <;> decide)).1.length_eq]
        exact r.isLt) =
        ((S.orderEmbOfFin hS r).val, 10 * (S.orderEmbOfFin hS r).val) := by
  intro e m s₀ s₁
  have hwf : Memory.WellFormed 64 s₀ := ⟨by decide, fun a => by
    dsimp only [s₀, m, pack4x4]
    split_ifs <;> decide⟩
  have hv : RadixSortValid 64 e s₀ :=
    mk_radix_valid_seq3 rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hft := framedTriple_iff_realization.mp
    (radixSortEvenProg_framedTriple hwf hv (hp := 1) (by decide))
  refine ⟨hft.2.2.2.2.1.trans (by decide), ?_⟩
  intro S out hS r
  have hps := radixSortPasses_perm_and_sorted (rB := 2) (passes := 2)
    [(3, 30), (1, 10), (2, 20)] (fun _ h => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl <;> decide)
  have hmem : ∀ p ∈ [(3, 30), (1, 10), (2, 20)],
      ∃ x ∈ S, p.1 = x.val ∧ p.2 = 10 * x.val := fun p hp => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨⟨3, by decide⟩, by simp [S], rfl, rfl⟩
    · exact ⟨⟨1, by decide⟩, by simp [S], rfl, rfl⟩
    · exact ⟨⟨2, by decide⟩, by simp [S], rfl, rfl⟩
  exact sorted_perm_eq_orderEmbOfFin (f := fun x : Fin 8 => 10 * x.val) hS (by decide)
    (by decide) hmem hps.1 hps.2 r

private theorem native_radix_stage :
    let e : RadixSortEnv := ⟨2, 0, 5, 0, 8, 3, 4, 4, 0, 2, 4, 64⟩
    ∃ (r1 C1 : ℕ) (c1 : Code .exact r1) (x1 y1 : Data r1),
      ¬c1.ReadsWidth ∧
      ExecWithin 64 c1 x1 y1 (C1 * (memoryCost (radixSortEvenProg e 1) ⟨x1.mem, 20⟩ + 1)) ∧
      Memory.WellFormed 64 ⟨y1.mem, 20⟩ ∧
      y1.mem 0 = 777 ∧ y1.mem 2 ≠ x1.mem 2 ∧
      extractPairs 2 0 4 0 64 4 y1.mem = [(1, 0), (2, 0), (5, 0), (5, 0)] := by
  intro e
  obtain ⟨r1, C1, f1, _, _, c1, hnw1, hrun1⟩ := runNativeShared realizes_radixSortEvenProg
  let m : ℕ → ℕ := fun a => if a = 0 then 777 else if a = 2 then pack4x4 5 2 5 1 else 0
  have hwf : Memory.WellFormed 64 ⟨m, 20⟩ := ⟨by decide, fun a => by
    dsimp only [m, pack4x4]
    split_ifs <;> decide⟩
  have hv : RadixSortValid 64 e ⟨m, 20⟩ :=
    mk_radix_valid 3 2 rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (fun h => absurd h (Nat.not_lt_zero _))
      (fun h => absurd h (Nat.not_lt_zero _)) (by decide) (by decide) (Or.inl rfl) (Or.inl rfl)
      (by decide) (Or.inl rfl) (Or.inl rfl) (by decide) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
  have hft1 := framedTriple_iff_realization.mp
    (radixSortEvenProg_framedTriple hwf hv (hp := 1) (by decide))
  obtain ⟨x1, y1, _, _, hx1s, hex1, hy1s, _⟩ := hrun1 64 (e, 1) ⟨m, 20⟩
    (fun i => by fin_cases i <;> decide) hwf ⟨hv, by decide⟩ hft1.1
  have hx1m : x1.mem = m := congrArg Memory.State.mem hx1s
  have hy1_mem : y1.mem = ((Memory.spec 0).clientState ⟨m, 20⟩ (radixSortEvenProg e 1)).mem := by
    have := hy1s.trans (clientState_width _ _ _)
    exact congrArg Memory.State.mem this
  have hy1_sent : y1.mem 0 = 777 := hy1_mem ▸ hft1.2.2.1.mem_eq_of_not_mem (by decide) (by
    simp [RadixSortEnv.workReg, RadixSortEnv.keysReg, RadixSortEnv.tmpKeysReg,
      RadixSortEnv.valsReg, RadixSortEnv.tmpValsReg, RadixSortEnv.cntReg, RadixSortEnv.reg, e])
  have hval_out : extractPairs 2 0 4 0 64 4 y1.mem = [(1, 0), (2, 0), (5, 0), (5, 0)] :=
    hy1_mem ▸ hft1.2.2.2.2.1.trans (by decide)
  have hy1_ne : y1.mem 2 ≠ x1.mem 2 := fun heq => by
    have h0p : (extractPairs 2 0 4 0 64 4 y1.mem)[0]? =
        some (readPacked 2 4 64 y1.mem 0, readPacked 0 0 64 y1.mem 0) := rfl
    rw [hval_out] at h0p
    have hL : y1.mem 2 &&& 15 = 1 := by
      simpa [readPacked, readBitSlice, wordOffset, bitOffset] using
        (Prod.ext_iff.mp (Option.some.inj h0p.symm)).1
    have hR : m 2 &&& 15 = 5 := by decide
    rw [heq, hx1m] at hL
    omega
  have hy1_eq : (⟨y1.mem, 20⟩ : Memory.State) =
      (Memory.spec 0).clientState ⟨m, 20⟩ (radixSortEvenProg e 1) :=
    Memory.State.ext hy1_mem hft1.2.2.2.1.1.symm
  exact ⟨r1, C1, c1, x1, y1, hnw1, by simpa only [hx1m] using hex1,
    hy1_eq ▸ hft1.2.2.2.1.2, hy1_sent, hy1_ne, hval_out⟩

/-- Native compiled `ExecWithin 64` witness for `realizes_radixSortEvenProg` (rejecting `[.halt]`
via `y.mem 2 ≠ x.mem 2` and preserving sentinel `y.mem 0 = 777`) chained with
`realizes_hasAdjDupProg` on duplicate keys producing `WordEncoding.encode 1` (`y2 ≠ x2`). -/
theorem test_native_radix_and_hasAdjDup_execWithin :
    let e : RadixSortEnv := ⟨2, 0, 5, 0, 8, 3, 4, 4, 0, 2, 4, 64⟩
    let ka : KeyArrayEnv := ⟨2, 4, 4, 64⟩
    ∃ (r1 C1 : ℕ) (c1 : Code .exact r1) (x1 y1 : Data r1)
      (r2 C2 : ℕ) (o2 : Fin 1 → Fin r2) (c2 : Code .exact r2) (x2 y2 : Data r2),
      ¬c1.ReadsWidth ∧ ¬c2.ReadsWidth ∧
      ExecWithin 64 c1 x1 y1 (C1 * (memoryCost (radixSortEvenProg e 1) ⟨x1.mem, 20⟩ + 1)) ∧
      y1.mem 0 = 777 ∧ y1.mem 2 ≠ x1.mem 2 ∧ x2.mem = y1.mem ∧
      ExecWithin 64 c2 x2 y2 (C2 * (memoryCost (hasAdjDupProg ka) ⟨x2.mem, 20⟩ + 1)) ∧
      y2 ≠ x2 ∧ y2.regs (o2 0) = 1 := by
  intro e ka
  obtain ⟨r1, C1, c1, x1, y1, hnw1, hex1, hwf1, hy1_sent, hy1_ne, hval_out⟩ := native_radix_stage
  obtain ⟨r2, C2, f2, _, o2, c2, hnw2, hrun2⟩ := runNativeShared realizes_hasAdjDupProg
  have hka : KeyArrayValid 64 ka ⟨y1.mem, 20⟩ :=
    ⟨rfl, by decide, by decide, by decide, (by decide : 2 + packedWords 4 4 64 ≤ 20)⟩
  have hft2 := framedTriple_iff_realization.mp (hasAdjDupProg_framedTriple hka)
  obtain ⟨x2, y2, hx2, _, hx2s, hex2, _, hy2o⟩ := hrun2 64 ka ⟨y1.mem, 20⟩
    (fun i => by fin_cases i <;> decide) hwf1 hka hft2.1
  have hx2m : x2.mem = y1.mem := congrArg Memory.State.mem hx2s
  have hres1 : (Memory.spec 0).clientResult ⟨y1.mem, 20⟩ (hasAdjDupProg ka) = 1 := by
    have hks : (List.range 4).map (readPacked 2 4 64 y1.mem) = [1, 2, 5, 5] := by
      simpa [extractPairs, List.map_map, Function.comp_def] using
        congrArg (List.map Prod.fst) hval_out
    have hdup := hft2.2.2.2.2.2.2
    have hle := hft2.2.2.2.2.1
    change _ at hdup
    dsimp only [ka] at hdup
    rw [hks] at hdup
    have hne : (Memory.spec 0).clientResult ⟨y1.mem, 20⟩ (hasAdjDupProg ka) ≠ 0 :=
      fun h0 => (by decide : ¬([1, 2, 5, 5] : List ℕ).Nodup)
        ((hdup (by decide : ([1, 2, 5, 5] : List ℕ).Pairwise (· ≤ ·))).mp h0)
    omega
  have hy2o0 := hy2o 0
  change y2.regs (o2 0) = WordEncoding.encode
    ((Memory.spec 64).clientResult ⟨y1.mem, 20⟩ (hasAdjDupProg ka)) 0 at hy2o0
  rw [clientResult_width, hres1] at hy2o0
  have hy2_ne : y2 ≠ x2 := ne_of_reg_ne_init hx2 hy2o0
    (by decide) (by
      dsimp only
      decide) (fun j => by fin_cases j <;> decide)
  exact ⟨r1, C1, c1, x1, y1, r2, C2, o2, c2, x2, y2, hnw1, hnw2, hex1, hy1_sent, hy1_ne,
    hx2m, by simpa only [hx2m] using hex2, hy2_ne, hy2o0⟩

end CslibFrontierTests.DataStructure.WordRAMRadixValPerm
