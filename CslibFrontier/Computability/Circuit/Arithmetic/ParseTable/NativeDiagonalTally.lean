/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeDiagonalFixedVerifier

/-! # Static input interface and finite-field tally -/

@[expose] public section

namespace Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob

open Cslib.WordRAM LocalGuardTail

/-- Instructions are selected separately from the contents of the two variable
blocks. The scalar block may depend on its own address and the claim layout. -/
structure TallyData (s : ℕ) where
  eval : (Fin s → ℕ) → ℕ
  extra : ℕ
  q : ℕ
  oneCode : ℕ
  scalars : ℕ → ℕ → ℕ → List ℕ
  table : List ℕ

namespace TallyData

variable {s : ℕ}

/-- Replace only the tally fields, leaving all shared layout data unchanged. -/
def install (A : TallyData s) (inp : StaticRegionInput) : StaticRegionInput :=
  { inp with
    q := A.q
    oneCode := A.oneCode
    scalars := A.scalars inp.J inp.cABase inp.scanBase
    fieldTbl := A.table }

/-- A valid payload supplies a specification with the advertised evaluation and
time bound whenever it is placed in a sufficiently large static region. -/
def Valid (A : TallyData s) (branch : ∀ rA rC, TallyCode rA rC) (w : ℕ) : Prop :=
  ∀ (rA rC : ℕ) (inp : StaticRegionInput),
    let data := A.install inp
    let out := packStaticRegion data
    inp.Kcard = s →
    Fits w (inp.cABase + s * inp.J) →
    Fits w (inp.topPtr + out.rawWords.length) →
    ∃ spec : TallySpec (branch rA rC) w s inp.J out.tcfg,
      spec.eval = A.eval ∧ spec.extra = A.extra ∧
      ∀ mem, StaticRegionRead data mem → spec.Ready mem

variable {p : ℕ} {K : Type} [Field K] [Fintype K]

/-- The fixed-prime implementation stores the encoded field tables. -/
def field (enc : K ≃ Fin (Fintype.card K)) (φ : K → ZMod p)
    (a : Fin (Fintype.card K) → K) : TallyData (Fintype.card K) where
  eval t := (φ (∏ i, a i ^ t i)).val
  extra := 0
  q := Fintype.card K
  oneCode := (enc 1).val
  scalars _ _ _ := List.ofFn fun i => (enc (a i)).val
  table := CompressorFieldTally.tableWords enc φ

theorem field_valid (w : ℕ) (enc : K ≃ Fin (Fintype.card K)) (φ : K → ZMod p)
    (a : Fin (Fintype.card K) → K) (hφ : ∀ x, (φ x).val < Fintype.card K) :
    (field enc φ a).Valid fieldCode w := by
  intro rA rC inp data out hK hCA hEnd
  refine ⟨fieldSpec out.tcfg out.tallyCfg enc φ a hφ hK rfl rfl, rfl, rfl, ?_⟩
  intro mem h
  have hSc : data.scalars = List.ofFn fun i => (enc (a i)).val := rfl
  have hMul : out.tallyCfg.mulPtr =
      out.tallyCfg.powPtr + Fintype.card K * Fintype.card K := rfl
  have hPhi : out.tallyCfg.phiPtr =
      out.tallyCfg.powPtr + 2 * (Fintype.card K * Fintype.card K) := rfl
  have hP : Fits w (Fintype.card K + out.tallyCfg.phiPtr) :=
    hEnd.of_le (data.field_end (CompressorFieldTally.length_tableWords enc φ).ge)
  refine ⟨h.tallyStored, rfl, rfl, fun i => ?_, ?_, ?_, ?_, ?_, hP, hCA, ?_⟩
  · have hr := h.scalarsMem ⟨i.val, by rw [hSc, List.length_ofFn]; exact i.isLt⟩
    change mem (out.tallyCfg.scalarsPtr + i.val) = _
    exact hr.trans (by simp only [hSc, List.getElem_ofFn])
  · rw [hMul, hPhi]
    exact CompressorFieldTally.tablesAt_of_read enc φ mem out.tallyCfg.powPtr h.fieldTblMem
  · exact hEnd.of_le (le_trans (show inp.topPtr + 68 + 8 ≤ inp.topPtr + 95 by omega) h.hdrEnd)
  · apply hP.of_le
    omega
  · apply hP.of_le
    omega
  · have hs := h.scalarsEnd
    rw [hSc, List.length_ofFn] at hs
    exact hEnd.of_le hs

end TallyData

end Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob
