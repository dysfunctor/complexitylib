/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.WordRAM.FourRussians.AddressSpace.StateTransition
public import Mathlib.Data.Nat.BitIndices
import CslibFrontier.Computability.WordRAM.AddressSpace.LiftReadOnly
import CslibFrontier.Computability.WordRAM.AddressSpace.Resize
import CslibFrontier.Computability.WordRAM.FourRussians.AlgoCorollaries
import CslibFrontier.Tactic.Fits
import CslibFrontier.Tactic.UpdateSimp

/-!
# Friendly Four-Russians elimination and popcount stack on three-address-space word RAMs

Specializes deterministic and randomized three-address-space Four-Russians elimination
(`FourRussians.AddressSpace.StateTransition`) to two friendly-operation regimes, uniformly over
`rm : ResizeMode` (`.fixed` and `.full`) for any persistent `.state` cell width `stateWidth`
(requiring `w ≤ stateWidth` only when initialization fits):

1. **Log-width friendly (`Lc = 0`, `Lf = L`):** achieves `O((max M 1) ^ δ)` table space and
   initialization-build time whenever `L ≤ logWidth Cw M`, appending `[0, L, w]` to `C.initInput`
   (requiring `Fits C.initInput.width w`, plus `Fits w (C.initInput.frontier + 3)` when
   initialization fits) and preserving `¬ReadsWidth` on both `initCode` and `opCode`.
2. **Full-word friendly (`Lc = 0`, `Lf = w`):** under `FullWordFriendly`, loads `(0, w, w)` directly
   via `initFullWordParamsCode` (lifted port-free via `Code.ofCodeRegOnly`, valid even when
   `initFrontier = 0`), leaving `C.initInput` unchanged with no `Fits` bound on `C.initInput`, and
   preserving `¬ReadsWidth` on `opCode` (while `initCode` reads `w`).

In both regimes, each operation pays the 3-step header-loading prologue (`C'.charge s o =
K * C.charge s o + 3`). As a concrete end-to-end client, `popcountStack` compiles a 4-register
`.full` `DSCode` over `popcountFamily` implementing `popcountStackSpec` (running popcount sum in
`.state[0]`, stack elements in `.state[1 .. s.length]`, starting from `initFrontier = 0`) to plain
`Basis.standard` with `O((max M 1) ^ δ)` extra space and initialization time and `O(1)` worst-case
step cost. Inline private examples also exercise the mixed, log-width friendly, and full-word
randomized theorems on both `.fixed` and `.full` modes at concrete `Fits`-satisfying word widths.
All results are original library infrastructure.

## Main definitions

* `Cslib.DataStructure.WordRAM.FourRussians.AddressSpace.PopcountStackOp`,
  `Cslib.DataStructure.WordRAM.FourRussians.AddressSpace.PopcountStackOp.Result`,
  `Cslib.DataStructure.WordRAM.FourRussians.AddressSpace.popcountStackSpec`: specification for a
  bounded-word stack supporting `push`, `pop`, and `query` returning the total popcount.

## Main results

* `Cslib.DataStructure.WordRAM.FourRussians.AddressSpace.elimFriendly_space_stateTransition`,
  `Cslib.DataStructure.WordRAM.FourRussians.AddressSpace.elimFriendly_space_randStateTransition`:
  log-width friendly elimination for deterministic and randomized `StateTransitionImpl`.
* `Cslib.DataStructure.WordRAM.FourRussians.AddressSpace.elimFriendly_fullWord_stateTransition`,
  `Cslib.DataStructure.WordRAM.FourRussians.AddressSpace.elimFriendly_fullWord_randStateTransition`:
  full-word (`L = w`) friendly elimination for deterministic and randomized `StateTransitionImpl`.
* `Cslib.DataStructure.WordRAM.FourRussians.AddressSpace.popcountStack`: end-to-end `.full`
  `Basis.standard` realization of `popcountStackSpec`.

## Implementation notes

`loadFullWordParamsCode` (kept non-exposed), `loadFullWordParamsCode_loads`, and `exists_fw_ctx` are
exported so `FourRussians.AddressSpace.ObliviousReduce` shares the full-word parameter-loading
prefix and lowering context.
-/

public section

namespace Cslib.DataStructure.WordRAM.FourRussians.AddressSpace

open Cslib.WordRAM (BinOp Fits fits_zero fits_self logWidth ResizeMode AddressSpaceStore)
open Cslib.WordRAM.FourRussians hiding capMixedCode
open Cslib.WordRAM.AddressSpace
open Cslib.DataStructure (StateTransitionSpec)
open Cslib.DataStructure.WordRAM.AddressSpace
open scoped ENNReal

universe u v z

/-! ## Log-width and full-word friendly elimination -/

section Friendly

private theorem logWidth_eps_pos (Cw : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    0 < min δ 1 / (max Cw 1 : ℕ) :=
  div_pos (lt_min hδ zero_lt_one) (by positivity)

/-- **Log-width friendly deterministic three-address-space Four-Russians elimination** (`Lc = 0`,
`Lf = L`). Scopes `L ≤ logWidth Cw M` strictly to the `(extra L, build L)` bounds (independent of
`Fits`), guards `w ≤ stateWidth` and `Fits w (C.initInput.frontier + 3)` by
`Fits w (wrapInitPeak ...)`, appends `[0, L, w]` to `C.initInput`, and preserves `¬ReadsWidth` on
both `initCode` and `opCode`. -/
theorem elimFriendly_space_stateTransition (F : MixedOpFamily) {rm : ResizeMode} {r_ds : ℕ}
    (P : DSCode rm (F.toBasis .standard none none) r_ds) (Cw : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (rAux aMax wMin K C_bd : ℕ) (len extra build : ℕ → ℕ)
      (P' : DSCode rm .standard (r_ds + rAux)),
      (¬P.initCode.ReadsWidth → ¬P'.initCode.ReadsWidth) ∧
      (¬P.opCode.ReadsWidth → ¬P'.opCode.ReadsWidth) ∧
      (∀ L, len L ≤ extra L) ∧
      (∀ {L M : ℕ}, L ≤ logWidth Cw M →
        ((extra L : ℕ) : ℝ) ≤ (C_bd : ℝ) * (max M 1 : ℝ) ^ δ ∧
        ((build L : ℕ) : ℝ) ≤ (C_bd : ℝ) * (max M 1 : ℝ) ^ δ) ∧
      ∀ {D : StateTransitionSpec.{u, v, z}} {w stateWidth L : ℕ} {s₀ : D.State}
        (C : WordRAM.AddressSpace.StateTransitionImpl (capDSCode 0 L P) D w stateWidth s₀),
        (Fits w (wrapInitPeak rm (len L) (extra L) C.initFrontier C.initPeak) → w ≤ stateWidth) →
        max (aMax * L) wMin ≤ w →
        Fits C.initInput.width w →
        (Fits w (wrapInitPeak rm (len L) (extra L) C.initFrontier C.initPeak) →
          Fits w (C.initInput.frontier + 3)) →
        ∃ C' : WordRAM.AddressSpace.StateTransitionImpl P' D w stateWidth s₀,
          (∀ s, C'.spaceBound s = len L + C.spaceBound s) ∧
          (∀ s o, C'.peakSpaceBound s o = len L + C.peakSpaceBound s o) ∧
          C'.initFrontier = wrapInitFrontier rm (len L) C.initFrontier ∧
          C'.initPeak = wrapInitPeak rm (len L) (extra L) C.initFrontier C.initPeak ∧
          C'.initTime ≤ K * C.initTime + build L ∧
          C'.initPotential = K * C.initPotential ∧
          (∀ s o, C'.charge s o = K * C.charge s o + 3) ∧
          C'.outWidth = C.outWidth ∧
          C'.initInput = appendWords C.initInput [0, L, w] ∧
          C'.initOutLen = C.initOutLen ∧
          C'.encodeOp = C.encodeOp ∧ C'.outLen = C.outLen ∧ C'.decodeOp = C.decodeOp ∧
          ∀ st, C'.potential st = K * C.potential (dropBank (len L) st) :=
  let ⟨rAux, aMax, _, wMin, K, C₀, len, extra, build, P', hnw1, hnw2, hbd, helim⟩ :=
    elimMixed_stateTransition F P (logWidth_eps_pos Cw hδ)
  ⟨rAux, aMax, wMin, K, 3 * C₀, len 0, extra 0, build 0, P', hnw1, hnw2,
    fun L => (hbd 0 L).1, fun {L _} hL => by
      have h0 := (hbd 0 L).2
      simp only [Nat.mul_zero, pow_zero] at h0
      exact ⟨bound_of_logWidth hδ hL h0.1, bound_of_logWidth hδ hL h0.2⟩,
    fun C hsw haw hw_in hfit => helim C hsw haw (fits_zero _) hw_in hfit⟩

/-- **Log-width friendly randomized three-address-space Four-Russians elimination** (`Lc = 0`,
`Lf = L`). Scopes `L ≤ logWidth Cw M` strictly to the `(extra L, build L)` bounds (independent of
`Fits`), guards `w ≤ stateWidth` and `Fits w (C.initInput.frontier + 3)` by
`Fits w (wrapInitPeak ...)`, appends `[0, L, w]` to `C.initInput`, and preserves `Seed`, `seedLaw`,
`seedSlack`, `singleState`, and `¬ReadsWidth` on both `initCode` and `opCode`. -/
theorem elimFriendly_space_randStateTransition (F : MixedOpFamily) {rm : ResizeMode} {r_ds : ℕ}
    (P : DSCode rm (F.toBasis .standard none none) r_ds) (Cw : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (rAux aMax wMin K C_bd : ℕ) (len extra build : ℕ → ℕ)
      (P' : DSCode rm .standard (r_ds + rAux)),
      (¬P.initCode.ReadsWidth → ¬P'.initCode.ReadsWidth) ∧
      (¬P.opCode.ReadsWidth → ¬P'.opCode.ReadsWidth) ∧
      (∀ L, len L ≤ extra L) ∧
      (∀ {L M : ℕ}, L ≤ logWidth Cw M →
        ((extra L : ℕ) : ℝ) ≤ (C_bd : ℝ) * (max M 1 : ℝ) ^ δ ∧
        ((build L : ℕ) : ℝ) ≤ (C_bd : ℝ) * (max M 1 : ℝ) ^ δ) ∧
      ∀ {D : StateTransitionSpec.{u, v, z}} {w stateWidth L : ℕ} {s₀ : D.State}
        (C : Randomized.StateTransitionImpl (capDSCode 0 L P) D w stateWidth s₀),
        (Fits w (wrapInitPeak rm (len L) (extra L) C.initFrontier C.initPeak) → w ≤ stateWidth) →
        max (aMax * L) wMin ≤ w →
        Fits C.initInput.width w →
        (Fits w (wrapInitPeak rm (len L) (extra L) C.initFrontier C.initPeak) →
          Fits w (C.initInput.frontier + 3)) →
        ∃ C' : Randomized.StateTransitionImpl P' D w stateWidth s₀,
          C'.Seed = C.Seed ∧ HEq C'.seedLaw C.seedLaw ∧
          C'.seedSlack = C.seedSlack ∧ C'.singleState = C.singleState ∧
          (∀ s, C'.spaceBound s = len L + C.spaceBound s) ∧
          (∀ s o, C'.peakSpaceBound s o = len L + C.peakSpaceBound s o) ∧
          C'.initFrontier = wrapInitFrontier rm (len L) C.initFrontier ∧
          C'.initPeak = wrapInitPeak rm (len L) (extra L) C.initFrontier C.initPeak ∧
          C'.initTime ≤ (K : ℝ≥0∞) * C.initTime + (build L : ℝ≥0∞) ∧
          C'.initPotential = K * C.initPotential ∧
          (∀ s o, C'.charge s o = K * C.charge s o + 3) ∧
          C'.outWidth = C.outWidth ∧
          C'.initInput = appendWords C.initInput [0, L, w] ∧
          C'.initOutLen = C.initOutLen ∧
          C'.encodeOp = C.encodeOp ∧ C'.outLen = C.outLen ∧ C'.decodeOp = C.decodeOp ∧
          HEq C'.potential (fun θ st => K * C.potential θ (dropBank (len L) st)) :=
  let ⟨rAux, aMax, _, wMin, K, C₀, len, extra, build, P', hnw1, hnw2, hbd, helim⟩ :=
    elimMixed_randStateTransition F P (logWidth_eps_pos Cw hδ)
  ⟨rAux, aMax, wMin, K, 3 * C₀, len 0, extra 0, build 0, P', hnw1, hnw2,
    fun L => (hbd 0 L).1, fun {L _} hL => by
      have h0 := (hbd 0 L).2
      simp only [Nat.mul_zero, pow_zero] at h0
      exact ⟨bound_of_logWidth hδ hL h0.1, bound_of_logWidth hδ hL h0.2⟩,
    fun C hsw haw hw_in hfit => helim C hsw haw (fits_zero _) hw_in hfit⟩

/-- Register-only 3-step prefix loading `(0, w, w)` into `(subLcReg, subLfReg, subWReg)` by lifting
`initFullWordParamsCode` via `Code.ofCodeRegOnly`. -/
def loadFullWordParamsCode (rm : ResizeMode) (r_ds qTab mScr : ℕ) :
    Code (ThreeAddressSpaceSig (.readWrite rm)) .standard (r_ds + subAuxCount qTab mScr) :=
  Code.ofCodeRegOnly (initFullWordParamsCode r_ds qTab mScr)

/-- `loadFullWordParamsCode` satisfies `LoadsInitParams w 0 w 3` from any initial three-port store,
including when `.state` has frontier `0`. -/
theorem loadFullWordParamsCode_loads {rm : ResizeMode} {r_ds qTab mScr w : ℕ}
    (st : AddressSpaceStore ThreeAddressSpacePort) :
    LoadsInitParams w 0 w 3 (loadFullWordParamsCode rm r_ds qTab mScr) st := by
  obtain ⟨y₀, hy₀, _, hlc, hlf, hw, hp⟩ :=
    initFullWordParamsCode_execWithin (r_ds := r_ds) (qTab := qTab) (mScr := mScr) (w := w)
      ⟨fun _ => 0, fun _ => 0⟩
  have hregs (i : Fin (r_ds + subAuxCount qTab mScr)) : Fits w (y₀.regs i) := by
    by_cases h1 : i = subLcReg r_ds qTab mScr
    · exact h1 ▸ hlc.symm ▸ fits_zero w
    · by_cases h2 : i = subLfReg r_ds qTab mScr
      · exact h2 ▸ hlf.symm ▸ fits_self w
      · by_cases h3 : i = subWReg r_ds qTab mScr
        · exact h3 ▸ hw.symm ▸ fits_self w
        · exact (hp i h1 h2 h3).symm ▸ fits_zero w
  refine ⟨⟨y₀.regs, st⟩,
    CodeExecPeak.of_execBounded_zero
      (WordRAM.ExecBounded.of_execWithin_regOnly ⟨trivial, trivial, trivial⟩ hy₀),
    rfl, hregs, hlc, hlf, hw, fun i => ?_⟩
  exact hp _ (Fin.ne_of_val_ne (Nat.ne_of_lt i.isLt))
    (Fin.ne_of_val_ne (Nat.ne_of_lt (Nat.lt_add_right 1 i.isLt)))
    (Fin.ne_of_val_ne (Nat.ne_of_lt (Nat.lt_add_right 3 i.isLt)))

/-- Package `exists_fw_lower` with `wrap_overhead_bounds` for the 3-step `loadFullWordParamsCode`
prefix and empty `.input` suffix in resize mode `rm`. -/
theorem exists_fw_ctx (rm : ResizeMode) (F : MixedOpFamily)
    (hfull : ∀ j, FullWordFriendly (F.friendly j)) (Cw : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (qTab nScr K₀ w₀ : ℕ) (L : MixedSubLower F qTab nScr K₀ 1 w₀)
      (mScr C_bd wMin : ℕ) (_ : L.B.buildScr ≤ mScr) (_ : nScr ≤ mScr),
      (∀ w, 1 + tableLen rm L.B 0 w ≤ 1 + (hdrW qTab + L.B.extraWords 0 w)) ∧
      (∀ {w M : ℕ}, w ≤ logWidth Cw M →
        ((1 + (hdrW qTab + L.B.extraWords 0 w) : ℕ) : ℝ) ≤ (C_bd : ℝ) * (max M 1 : ℝ) ^ δ ∧
        ((wrapInitTime rm L.B mScr 3 0 0 w : ℕ) : ℝ) ≤ (C_bd : ℝ) * (max M 1 : ℝ) ^ δ) ∧
      ∀ {w : ℕ}, wMin ≤ w →
        max (1 * w) w₀ ≤ w ∧ L.B.w₀ ≤ w ∧ ∀ t, (L.B.prog t).length ≤ 2 ^ w := by
  obtain ⟨qTab, nScr, K₀, w₀, L, mScr, C₀, wMin, hmB, _, hmS, _, _, hbd, hpar⟩ :=
    exists_fw_lower F hfull Cw hδ 0
  refine ⟨qTab, nScr, K₀, w₀, L, mScr, 27 * C₀ + 21 * hdrW qTab + 60 + 3, wMin, hmB, hmS,
    fun _ => by cases rm <;> simp [tableLen, BankSpec.extraWords],
    fun hw => wrap_overhead_bounds L.B (Real.one_le_rpow (le_max_right _ _) hδ.le)
      (by simpa only [Nat.add_zero] using (hbd hw).2),
    fun {w} hwm => by
      obtain ⟨hw0, hw0B, hprog⟩ := hpar hwm
      exact ⟨max_le (Nat.one_mul w).le hw0, hw0B, hprog⟩⟩

/-- **Full-word (`L = w`) friendly deterministic three-address-space Four-Russians elimination**
under `FullWordFriendly`. Leaves `C.initInput` unchanged, guards `w ≤ stateWidth` by
`Fits w (wrapInitPeak ...)`, preserves `¬ReadsWidth` on `opCode` (`initCode` reads `w` via
`initFullWordParamsCode`), and scopes `w ≤ logWidth Cw M` strictly to the `(extra w, build w)`
bounds. -/
theorem elimFriendly_fullWord_stateTransition (F : MixedOpFamily)
    (hfull : ∀ j, FullWordFriendly (F.friendly j)) {rm : ResizeMode} {r_ds : ℕ}
    (P : DSCode rm (F.toBasis .standard none none) r_ds) (Cw : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (rAux wMin K C_bd : ℕ) (len extra build : ℕ → ℕ)
      (P' : DSCode rm .standard (r_ds + rAux)),
      (¬P.opCode.ReadsWidth → ¬P'.opCode.ReadsWidth) ∧
      (∀ w, len w ≤ extra w) ∧
      (∀ {w M : ℕ}, w ≤ logWidth Cw M →
        ((extra w : ℕ) : ℝ) ≤ (C_bd : ℝ) * (max M 1 : ℝ) ^ δ ∧
        ((build w : ℕ) : ℝ) ≤ (C_bd : ℝ) * (max M 1 : ℝ) ^ δ) ∧
      ∀ {D : StateTransitionSpec.{u, v, z}} {w stateWidth : ℕ} {s₀ : D.State}
        (C : WordRAM.AddressSpace.StateTransitionImpl (capDSCode 0 w P) D w stateWidth s₀),
        (Fits w (wrapInitPeak rm (len w) (extra w) C.initFrontier C.initPeak) → w ≤ stateWidth) →
        wMin ≤ w →
        ∃ C' : WordRAM.AddressSpace.StateTransitionImpl P' D w stateWidth s₀,
          (∀ s, C'.spaceBound s = len w + C.spaceBound s) ∧
          (∀ s o, C'.peakSpaceBound s o = len w + C.peakSpaceBound s o) ∧
          C'.initFrontier = wrapInitFrontier rm (len w) C.initFrontier ∧
          C'.initPeak = wrapInitPeak rm (len w) (extra w) C.initFrontier C.initPeak ∧
          C'.initTime ≤ K * C.initTime + build w ∧
          C'.initPotential = K * C.initPotential ∧
          (∀ s o, C'.charge s o = K * C.charge s o + 3) ∧
          C'.outWidth = C.outWidth ∧ C'.initInput = C.initInput ∧
          C'.initOutLen = C.initOutLen ∧
          C'.encodeOp = C.encodeOp ∧ C'.outLen = C.outLen ∧ C'.decodeOp = C.decodeOp ∧
          ∀ st, C'.potential st = K * C.potential (dropBank (len w) st) := by
  obtain ⟨qTab, nScr, K₀, _, L, mScr, C_bd, wMin, hmB, hmS, hlen, hbd, hpar⟩ :=
    exists_fw_ctx rm F hfull Cw hδ
  refine ⟨subAuxCount qTab mScr + 6, wMin, 3 * tableStepFactor qTab nScr K₀, C_bd,
    fun w => 1 + tableLen rm L.B 0 w, fun w => 1 + (hdrW qTab + L.B.extraWords 0 w),
    wrapInitTime rm L.B mScr 3 0 0,
    wrapDSCode L hmB hmS (loadFullWordParamsCode rm r_ds qTab mScr) 0 P,
    wrapDSCode_op_not_readsWidth L hmB hmS _ 0, hlen, hbd, fun C hsw hwm => ?_⟩
  obtain ⟨haw, hw0, hprog⟩ := hpar hwm
  exact ⟨DSSim.liftDet C
      (tableBankDSSim (inPad := []) L hmB hmS haw
        (fun _ h => nomatch h) (fun _ _ hf => hsw hf) (fun _ _ _ => hw0) (fun _ _ _ => hprog)
        (fun _ _ _ h => nomatch h) (fun _ _ _ => ⟨0, rfl, loadFullWordParamsCode_loads _⟩))
      (fun h => by cases rm <;> dsimp only [tableBankDSSim, wrapInitPeak] at h <;> fits)
      (fun _ _ _ _ _ h => ⟨h.of_le (Nat.le_add_left _ _), trivial⟩),
    fun _ => rfl, fun _ _ => rfl, rfl, rfl, le_rfl, rfl, fun _ _ => rfl,
    rfl, appendWords_nil C.initInput_bounded.2, rfl, rfl, rfl, rfl, fun _ => rfl⟩

/-- **Full-word (`L = w`) friendly randomized three-address-space Four-Russians elimination** under
`FullWordFriendly`. Leaves `C.initInput` unchanged, guards `w ≤ stateWidth` by
`Fits w (wrapInitPeak ...)`, preserves `Seed`, `seedLaw`, `seedSlack`, `singleState`, and
`¬ReadsWidth` on `opCode` (`initCode` reads `w` via `initFullWordParamsCode`), and scopes
`w ≤ logWidth Cw M` strictly to the `(extra w, build w)` bounds. -/
theorem elimFriendly_fullWord_randStateTransition (F : MixedOpFamily)
    (hfull : ∀ j, FullWordFriendly (F.friendly j)) {rm : ResizeMode} {r_ds : ℕ}
    (P : DSCode rm (F.toBasis .standard none none) r_ds) (Cw : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (rAux wMin K C_bd : ℕ) (len extra build : ℕ → ℕ)
      (P' : DSCode rm .standard (r_ds + rAux)),
      (¬P.opCode.ReadsWidth → ¬P'.opCode.ReadsWidth) ∧
      (∀ w, len w ≤ extra w) ∧
      (∀ {w M : ℕ}, w ≤ logWidth Cw M →
        ((extra w : ℕ) : ℝ) ≤ (C_bd : ℝ) * (max M 1 : ℝ) ^ δ ∧
        ((build w : ℕ) : ℝ) ≤ (C_bd : ℝ) * (max M 1 : ℝ) ^ δ) ∧
      ∀ {D : StateTransitionSpec.{u, v, z}} {w stateWidth : ℕ} {s₀ : D.State}
        (C : Randomized.StateTransitionImpl (capDSCode 0 w P) D w stateWidth s₀),
        (Fits w (wrapInitPeak rm (len w) (extra w) C.initFrontier C.initPeak) → w ≤ stateWidth) →
        wMin ≤ w →
        ∃ C' : Randomized.StateTransitionImpl P' D w stateWidth s₀,
          C'.Seed = C.Seed ∧ HEq C'.seedLaw C.seedLaw ∧
          C'.seedSlack = C.seedSlack ∧ C'.singleState = C.singleState ∧
          (∀ s, C'.spaceBound s = len w + C.spaceBound s) ∧
          (∀ s o, C'.peakSpaceBound s o = len w + C.peakSpaceBound s o) ∧
          C'.initFrontier = wrapInitFrontier rm (len w) C.initFrontier ∧
          C'.initPeak = wrapInitPeak rm (len w) (extra w) C.initFrontier C.initPeak ∧
          C'.initTime ≤ (K : ℝ≥0∞) * C.initTime + (build w : ℝ≥0∞) ∧
          C'.initPotential = K * C.initPotential ∧
          (∀ s o, C'.charge s o = K * C.charge s o + 3) ∧
          C'.outWidth = C.outWidth ∧ C'.initInput = C.initInput ∧
          C'.initOutLen = C.initOutLen ∧
          C'.encodeOp = C.encodeOp ∧ C'.outLen = C.outLen ∧ C'.decodeOp = C.decodeOp ∧
          HEq C'.potential (fun θ st => K * C.potential θ (dropBank (len w) st)) := by
  obtain ⟨qTab, nScr, K₀, _, L, mScr, C_bd, wMin, hmB, hmS, hlen, hbd, hpar⟩ :=
    exists_fw_ctx rm F hfull Cw hδ
  let K := 3 * tableStepFactor qTab nScr K₀
  refine ⟨subAuxCount qTab mScr + 6, wMin, K, C_bd,
    fun w => 1 + tableLen rm L.B 0 w, fun w => 1 + (hdrW qTab + L.B.extraWords 0 w),
    wrapInitTime rm L.B mScr 3 0 0,
    wrapDSCode L hmB hmS (loadFullWordParamsCode rm r_ds qTab mScr) 0 P,
    wrapDSCode_op_not_readsWidth L hmB hmS _ 0, hlen, hbd, fun C hsw hwm => ?_⟩
  obtain ⟨haw, hw0, hprog⟩ := hpar hwm
  exact ⟨DSSim.liftRand C
      (tableBankDSSim (inPad := []) L hmB hmS haw
        (fun _ h => nomatch h) (fun _ _ hf => hsw hf) (fun _ _ _ => hw0) (fun _ _ _ => hprog)
        (fun _ _ _ h => nomatch h) (fun _ _ _ => ⟨0, rfl, loadFullWordParamsCode_loads _⟩))
      (K : ℝ≥0∞) K (by simp [tableBankDSSim, K]) (by simp [tableBankDSSim, K])
      (fun h => by cases rm <;> dsimp only [tableBankDSSim, wrapInitPeak] at h <;> fits)
      (fun _ _ _ _ _ _ h _ => ⟨h.of_le (Nat.le_add_left _ _), fun _ _ => trivial⟩),
    rfl, HEq.rfl, rfl, rfl, fun _ => rfl, fun _ _ => rfl, rfl, rfl, le_rfl, rfl, fun _ _ => rfl,
    rfl, appendWords_nil C.initInput_bounded.2, rfl, rfl, rfl, rfl, HEq.rfl⟩

end Friendly

/-! ## End-to-end `popcountStack` witness -/

section PopcountStack

/-- Operations of the resizable popcount stack. -/
inductive PopcountStackOp : Type
  /-- Push `w`-bit word `v` onto the stack. -/
  | push (v : ℕ)
  /-- Pop the top word from the nonempty stack. -/
  | pop
  /-- Query the running sum of `v.bitIndices.length` across all elements on the stack. -/
  | query

/-- Result type of each `PopcountStackOp`. -/
abbrev PopcountStackOp.Result : PopcountStackOp → Type
  | .push _ => Unit
  | .pop => Unit
  | .query => ℕ

/-- Abstract specification of a resizable popcount stack of `w`-bit words, guarding both word fit
and running-popcount-sum fit `(s.length + 1) * w < 2 ^ w` on `.push`. -/
@[expose] def popcountStackSpec (w : ℕ) : StateTransitionSpec :=
  StateTransitionSpec.ofFn (Result := PopcountStackOp.Result)
    (fun (s : List ℕ) (o : PopcountStackOp) => match o with
      | .push v => (v :: s, ())
      | .pop => (s.tail, ())
      | .query => (s, (s.map fun v => v.bitIndices.length).sum))
    (fun s o => match o with
      | .push v => Fits w v ∧ Fits w ((s.length + 1) * w)
      | .pop => 1 ≤ s.length
      | .query => True)

private abbrev Port := ThreeAddressSpacePort
private abbrev Sig (rm : ResizeMode) := ThreeAddressSpaceSig (.readWrite rm)
private abbrev pState : Port := ThreeAddressSpacePort.state
private abbrev pIn : Port := ThreeAddressSpacePort.input
private abbrev pOut : Port := ThreeAddressSpacePort.output
private abbrev PopBasis (lc lf : Option ℕ) := popcountFamily.toBasis .standard lc lf
private abbrev popIdx : Fin (popcountFamily.qCompat + popcountFamily.qFriendly) :=
  ⟨0, Nat.zero_lt_one⟩

private abbrev ExecExact {rm : ResizeMode} {r Lc Lf : ℕ} (w : ℕ)
    (c : Code (Sig rm) (PopBasis (some Lc) (some Lf)) r) (x y : Data Port r) (T : ℕ) : Prop :=
  CodeExecPeak w c x (fun z pk => z = y ∧ ∀ p, pk p = (x.addressSpaces p).frontier) T

private theorem toHaltsPeak {rm : ResizeMode} {B : WordRAM.Basis} {r w T : ℕ}
    {c : Code (Sig rm) B r} {x y : Data Port r} {pkB : Port → ℕ}
    (h : CodeExecPeak w c x (fun z pk => z = y ∧ ∀ p, pk p ≤ pkB p) T) :
    HaltsPeak w c.program ⟨0, x⟩ (fun store pk => store = y.addressSpaces ∧ ∀ p, pk p ≤ pkB p)
      (T + 1) :=
  h.program_halts.mono (fun _ _ ⟨_, hs, hz, hp⟩ => ⟨hz ▸ hs.symm, hp⟩) le_rfl

@[local simp] private theorem callStore_state (st inp : WordRAM.AddressSpace) (ow ol : ℕ) :
    callStore st inp ow ol pState = st := rfl
@[local simp] private theorem callStore_input (st inp : WordRAM.AddressSpace) (ow ol : ℕ) :
    callStore st inp ow ol pIn = inp := rfl
@[local simp] private theorem callStore_output (st inp : WordRAM.AddressSpace) (ow ol : ℕ) :
    callStore st inp ow ol pOut = zeroAddressSpace ow ol := rfl

attribute [local simp] Data.set_addressSpaces

private theorem exec_load_eq {rm : ResizeMode} {r Lc Lf w : ℕ} {x : Data Port r}
    (d a : Fin r) (t : Port) (idx val : ℕ)
    (ha : x.regs a = idx) (hlt : idx < (x.addressSpaces t).frontier)
    (hm : (x.addressSpaces t).mem idx = val) (hv : Fits w val) :
    ExecExact (rm := rm) (Lc := Lc) (Lf := Lf) w (.op (.load d t a)) x (x.set d val) 1 := by
  simpa only [ha, hm] using
    CodeExecPeak.load (σ := Sig rm) (B := PopBasis (some Lc) (some Lf)) (x := x)
      (d := d) (a := a) (t := t) (ha.symm ▸ hlt) (by rwa [ha, hm])

private theorem exec_store_eq {rm : ResizeMode} {r Lc Lf w : ℕ} {x : Data Port r}
    (t : Port) (ht : (Sig rm t).canWrite = true) (a s : Fin r) (idx val : ℕ)
    (ha : x.regs a = idx) (hs : x.regs s = val) (hlt : idx < (x.addressSpaces t).frontier)
    (hv : Fits (x.addressSpaces t).width val) :
    ExecExact (rm := rm) (Lc := Lc) (Lf := Lf) w
      (.op (.store t ht a s)) x (x.write t idx val) 1 := by
  simpa only [ha, hs] using
    CodeExecPeak.store (σ := Sig rm) (B := PopBasis (some Lc) (some Lf)) (w := w) (x := x)
      (t := t) (ht := ht) (a := a) (s := s) (ha.symm ▸ hlt) (hs.symm ▸ hv)

private theorem exec_pop_inr {rm : ResizeMode} {r Lc Lf w k v : ℕ} {x : Data Port r}
    (d a b : Fin r) (hk : k ≤ Lf) (hkw : k ≤ w) (ha : x.regs a = k) (hb : x.regs b = v)
    (hv : v < 2 ^ k) :
    ExecExact (rm := rm) (Lc := Lc) (Lf := Lf) w
      (.op (.alu (.inr popIdx) d ![a, b])) x (x.set d v.bitIndices.length) 1 := by
  have hfit : Fits w v.bitIndices.length :=
    ((popcountBitOp_le k ⟨v, hv⟩).trans hkw).trans_lt (fits_self w)
  have hev := liftSingleOp_eval (σ := Sig rm) (t := pState) (ht := rfl) (L := 0) (x := x)
    (B := PopBasis (some Lc) (some Lf)) (o := .alu (.inr popIdx) d ![a, b])
    (fun h => nomatch h) (Nat.zero_le _) (fun h => nomatch h) (fun _ h => nomatch h) trivial
    (popcountFamily_op_eval (Lc := Lc) (Lf := Lf) (d := x.toWordRAMData pState)
      d a b hk ha hb hv hfit)
  rw [Data.embedWordRAM_set, Data.embedWordRAM_toWordRAMData] at hev
  exact .op hev ⟨rfl, fun _ => max_self _⟩

private theorem exec_pop_bin {rm : ResizeMode} {r Lc Lf w res : ℕ} {x : Data Port r}
    (f : BinOp) (d a b : Fin r) (hres : f.eval (x.regs a) (x.regs b) = res) (hfit : Fits w res) :
    ExecExact (rm := rm) (Lc := Lc) (Lf := Lf) w
      (.op (.alu (.inl (.bin f)) d ![a, b])) x (x.set d res) 1 := by
  refine .op ?_ ⟨rfl, fun _ => max_self _⟩
  change (some (f.eval (x.regs a) (x.regs b))).bind (x.put w d) = some (x.set d res)
  rw [hres, Option.bind_some]
  exact Data.put_eq_some.mpr ⟨hfit, rfl⟩

private def updateSumCode (f : BinOp) : Code (Sig .full) (PopBasis none none) 4 :=
  .seq (.op (.alu (.inl .width) 3 Fin.elim0)) <|
  .seq (.op (.alu (.inr popIdx) 1 ![3, 1])) <|
  .seq (.op (.alu (.inl (.bin f)) 2 ![2, 1])) <|
  .op (.store pState rfl 0 2)

private theorem updateSumCode_exec {w v sum res : ℕ} {x : Data Port 4} (f : BinOp)
    (h0 : x.regs 0 = 0) (h1 : x.regs 1 = v) (h2 : x.regs 2 = sum)
    (hwid : (x.addressSpaces pState).width = w) (hfr : 0 < (x.addressSpaces pState).frontier)
    (hv : Fits w v) (hres : f.eval sum v.bitIndices.length = res) (hfit : Fits w res) :
    ExecExact (rm := .full) (Lc := 0) (Lf := w) w (capMixedCode 0 w (updateSumCode f)) x
      ((((x.set 3 w).set 1 v.bitIndices.length).set 2 res).write pState 0 res) 4 := by
  have e1 : ExecExact (rm := .full) (Lc := 0) (Lf := w) w
      (.op (.alu (.inl .width) 3 Fin.elim0)) x (x.set 3 w) 1 :=
    .op (Data.put_eq_some.mpr ⟨fits_self w, rfl⟩) ⟨rfl, fun _ => max_self _⟩
  have e2 := exec_pop_inr (rm := .full) (Lc := 0) (Lf := w) (x := x.set 3 w) 1 3 1
    le_rfl le_rfl (by simp [Data.set]) (by simp [Data.set, h1]) hv
  have e3 := exec_pop_bin (rm := .full) (Lc := 0) (Lf := w) (w := w)
    (x := (x.set 3 w).set 1 v.bitIndices.length) f 2 2 1
    ((congrArg (f.eval · v.bitIndices.length) h2).trans hres) hfit
  have e4 := exec_store_eq (rm := .full) (Lc := 0) (Lf := w) (w := w)
    (x := ((x.set 3 w).set 1 v.bitIndices.length).set 2 res) pState rfl 0 2 0 res
    h0 rfl hfr (hwid.symm ▸ hfit)
  exact CodeExecPeak.seq_eq_same e1 (fun _ => le_rfl) <|
    CodeExecPeak.seq_eq_same e2 (fun _ => le_rfl) <|
    CodeExecPeak.seq_eq_same e3 (fun _ => le_rfl) e4

-- Register 0 stays 0 throughout; `.state[0]` holds the running popcount sum and
-- `.state[1 .. s.length]` holds `s.reverse`.
private def popcountStackRaw : DSCode .full (PopBasis none none) 4 where
  initCode := .op (.grow 0 pState rfl)
  opCode :=
    .seq (.op (.load 1 pIn 0)) <|
    .seq (.op (.load 2 pState 0)) <|
    .branch (.eq 1 0)
      (.seq (.op (.const 3 1)) <|
        .seq (.op (.load 1 pIn 3)) <|
        .seq (.op (.grow 3 pState rfl)) <|
        .seq (.op (.store pState rfl 3 1)) <|
        updateSumCode .add)
      (.seq (.op (.const 3 1)) <|
        .branch (.eq 1 3)
          (.seq (.op (.addressSpaceLen 1 pState)) <|
            .seq (.op (.alu (.inl (.bin .sub)) 1 ![1, 3])) <|
            .seq (.op (.load 1 pState 1)) <|
            .seq (.op (.shrink pState rfl)) <|
            updateSumCode .sub)
          (.op (.store pOut rfl 0 2)))

private structure PopStackRep (w : ℕ) (s : List ℕ) (st : WordRAM.AddressSpace) : Prop where
  bounded : st.Bounded
  width_eq : st.width = w
  frontier_eq : st.frontier = s.length + 1
  sum_eq : st.mem 0 = (s.map fun v => v.bitIndices.length).sum
  elem_eq : ∀ i (hi : i < s.length),
    st.mem (i + 1) = s.reverse[i]'(List.length_reverse.symm ▸ hi)
  elems_fit : ∀ a ∈ s, Fits w a

private abbrev popStackEncode (w : ℕ) : PopcountStackOp → WordRAM.AddressSpace
  | .push v => WordRAM.AddressSpace.ofList w [0, v]
  | .pop => WordRAM.AddressSpace.ofList w [1]
  | .query => WordRAM.AddressSpace.ofList w [2]

private abbrev popStackPeak (s : List ℕ) : PopcountStackOp → ℕ
  | .push _ => s.length + 2
  | .pop | .query => s.length + 1

private theorem PopStackRep.sum_fit {w : ℕ} {s : List ℕ} {st : WordRAM.AddressSpace}
    (hr : PopStackRep w s st) : Fits w (s.map fun v => v.bitIndices.length).sum :=
  hr.sum_eq ▸ hr.width_eq ▸ hr.bounded.1 0 (hr.frontier_eq ▸ Nat.succ_pos _)

private theorem popStack_prologue {w tag outL n : ℕ} {s : List ℕ} {st : WordRAM.AddressSpace}
    {tail : List ℕ} {c : Code (Sig .full) (PopBasis (some 0) (some w)) 4}
    {post : Data Port 4 → (Port → ℕ) → Prop}
    (hr : PopStackRep w s st) (htag : Fits w tag)
    (hcont :
      let x₀ : Data Port 4 := Data.init
        (callStore st (WordRAM.AddressSpace.ofList w (tag :: tail)) w outL)
      CodeExecPeak w c ((x₀.set 1 tag).set 2 (s.map fun v => v.bitIndices.length).sum) post n) :
    CodeExecPeak w (.seq (.op (.load 1 pIn 0)) (.seq (.op (.load 2 pState 0)) c))
      (Data.init (callStore st (WordRAM.AddressSpace.ofList w (tag :: tail)) w outL))
      post (1 + (1 + n)) := by
  let x₀ : Data Port 4 := Data.init
    (callStore st (WordRAM.AddressSpace.ofList w (tag :: tail)) w outL)
  have h0 : 0 < st.frontier := hr.frontier_eq ▸ Nat.succ_pos _
  exact CodeExecPeak.seq_eq_same
    (exec_load_eq (x := x₀) 1 0 pIn 0 tag rfl (Nat.succ_pos _) rfl htag) (fun _ => le_rfl) <|
    CodeExecPeak.seq_eq_same
      (exec_load_eq (x := x₀.set 1 tag) 2 0 pState 0 _ rfl h0 hr.sum_eq hr.sum_fit)
      (fun _ => le_rfl) hcont

private theorem popStack_push_exec {w v : ℕ} {s : List ℕ} {st : WordRAM.AddressSpace}
    (hr : PopStackRep w s st) (hv : Fits w v) (hsum_bd : Fits w ((s.length + 1) * w))
    (hpk : Fits w (s.length + 2)) :
    ∃ y : Data Port 4,
      CodeExecPeak w (capMixedCode 0 w popcountStackRaw.opCode)
        (Data.init (callStore st (popStackEncode w (.push v)) w 0))
        (fun z pk => z = y ∧ ∀ p, pk p ≤ threeAddressSpacePeak (s.length + 2) 2 0 p) 11 ∧
      PopStackRep w (v :: s) (y.addressSpaces pState) := by
  let sum := (s.map fun a => a.bitIndices.length).sum
  let sum' := sum + v.bitIndices.length
  have hsum' : Fits w sum' := by
    have hs := List.sum_le_length_nsmul (s.map fun a => a.bitIndices.length) w fun _ hx =>
      let ⟨a, ha, heq⟩ := List.mem_map.mp hx
      heq ▸ popcountBitOp_le w ⟨a, hr.elems_fit a ha⟩
    simp only [List.length_map, smul_eq_mul] at hs
    exact (Nat.add_le_add hs (popcountBitOp_le w ⟨v, hv⟩)).trans_lt
      (by simpa only [Fits, Nat.add_one_mul] using hsum_bd)
  let x₀ : Data Port 4 := Data.init (callStore st (WordRAM.AddressSpace.ofList w [0, v]) w 0)
  let x2 := (x₀.set 1 0).set 2 sum
  let x3 := x2.set 3 1
  let x4 := x3.set 1 v
  let st0 : WordRAM.AddressSpace :=
    ⟨st.width, st.frontier + 1, Function.update st.mem st.frontier 0⟩
  let x5 := (x4.setAddressSpace pState st0).set 3 st.frontier
  let x6 := x5.write pState st.frontier v
  let y := (((x6.set 3 w).set 1 v.bitIndices.length).set 2 sum').write pState 0 sum'
  have e_st := exec_store_eq (rm := .full) (Lc := 0) (Lf := w) (w := w) (x := x5)
    pState rfl 3 1 st.frontier v rfl rfl (by simp [x5, st0, Data.setAddressSpace])
    (by simpa [x5, st0, Data.setAddressSpace, hr.width_eq] using hv)
  have e_u := updateSumCode_exec (x := x6) (v := v) (sum := sum) (res := sum') .add
    rfl rfl rfl (by simp [x6, x5, st0, Data.setAddressSpace, hr.width_eq])
    (by simp [x6, x5, st0, Data.setAddressSpace]) hv rfl hsum'
  have hbody : CodeExecPeak w _ x2
      (fun z pk => z = y ∧ ∀ p, pk p ≤ threeAddressSpacePeak (s.length + 2) 2 0 p) 8 :=
    CodeExecPeak.seq_eq_same (CodeExecPeak.const (w := w) (x := x2) (d := 3) (by fits))
      (fun _ => le_rfl) <|
    CodeExecPeak.seq_eq_same (exec_load_eq (x := x3) 1 3 pIn 1 v rfl Nat.one_lt_two rfl hv)
      (fun _ => le_rfl) <|
    CodeExecPeak.grow_seq (d := 3) (t := pState) (ht := rfl)
      (show Fits w (st.frontier + 1) from hr.frontier_eq.symm ▸ hpk) <|
    CodeExecPeak.seq_eq_same e_st (fun p => (Data.write_frontier x5 pState st.frontier v p).ge) <|
    e_u.mono (fun _ _ ⟨hz, hp⟩ => ⟨hz, fun p => by
      rw [hp p]
      rcases p with ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ <;>
        simp [x6, x5, st0, x4, x3, x2, x₀, Data.setAddressSpace, Data.init,
          WordRAM.AddressSpace.ofList, zeroAddressSpace, threeAddressSpacePeak,
          hr.frontier_eq]⟩) le_rfl
  have hex : CodeExecPeak w (capMixedCode 0 w popcountStackRaw.opCode) x₀
      (fun z pk => z = y ∧ ∀ p, pk p ≤ threeAddressSpacePeak (s.length + 2) 2 0 p) 11 :=
    popStack_prologue hr (fits_zero w)
      (.branch_pos (show WordRAM.Cond.Holds (.eq 1 0) _ by
        simp [WordRAM.Cond.Holds, Data.set, Data.init]) hbody)
  obtain ⟨_, _, ⟨rfl, _⟩, hy_bd⟩ := (hex.post_bounded (Data.bounded_init w
    (bounded_callStore hr.bounded (by simp [hv])))).exists_post
  refine ⟨y, hex, hy_bd.2 pState, by simp [y, x6, x5, st0, Data.setAddressSpace, hr.width_eq],
    by simp [y, x6, x5, st0, Data.setAddressSpace, hr.frontier_eq],
    by simp [y, sum', sum, Nat.add_comm], fun i hi => ?_,
    fun a ha => (List.mem_cons.mp ha).elim (· ▸ hv) (hr.elems_fit a)⟩
  simp only [y, x6, x5, st0, Data.write_mem_self, Data.set_addressSpaces, Data.setAddressSpace,
    Function.update_self, Function.update_idem, hr.frontier_eq]
  rcases eq_or_ne i s.length with rfl | hne
  · update_simp
    simp
  · have hlt : i < s.length := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hi) hne
    update_simp
    rw [hr.elem_eq i hlt]
    simp [List.getElem_append_left, hlt]

private theorem popStack_pop_exec {w v : ℕ} {rest : List ℕ} {st : WordRAM.AddressSpace}
    (hr : PopStackRep w (v :: rest) st) (hpk : Fits w ((v :: rest).length + 1)) :
    ∃ y : Data Port 4,
      CodeExecPeak w (capMixedCode 0 w popcountStackRaw.opCode)
        (Data.init (callStore st (popStackEncode w .pop) w 0))
        (fun z pk => z = y ∧ ∀ p, pk p ≤ threeAddressSpacePeak ((v :: rest).length + 1) 1 0 p) 14 ∧
      PopStackRep w rest (y.addressSpaces pState) := by
  let sumR := (rest.map fun a => a.bitIndices.length).sum
  let sum := v.bitIndices.length + sumR
  have hfr : st.frontier = rest.length + 2 := hr.frontier_eq
  have hpk' : Fits w (rest.length + 2) := hpk
  have hv_mem : st.mem (rest.length + 1) = v :=
    (hr.elem_eq rest.length (Nat.lt_succ_self _)).trans (by simp)
  have hv : Fits w v := hr.elems_fit v List.mem_cons_self
  have hsum_fit : Fits w sum := hr.sum_fit
  have h1 : Fits w 1 := by fits
  let x₀ : Data Port 4 := Data.init (callStore st (WordRAM.AddressSpace.ofList w [1]) w 0)
  let x2 := (x₀.set 1 1).set 2 sum
  let x3 := x2.set 3 1
  let x4 := x3.set 1 (rest.length + 2)
  let x5 := x4.set 1 (rest.length + 1)
  let x6 := x5.set 1 v
  let st1 : WordRAM.AddressSpace :=
    ⟨st.width, rest.length + 1, Function.update st.mem (rest.length + 1) 0⟩
  let x7 := x6.setAddressSpace pState st1
  let y := (((x7.set 3 w).set 1 v.bitIndices.length).set 2 sumR).write pState 0 sumR
  have e_len : ExecExact (rm := .full) (Lc := 0) (Lf := w) w
      (.op (.addressSpaceLen 1 pState)) x3 x4 1 := by
    have h := CodeExecPeak.addressSpaceLen (σ := Sig .full) (B := PopBasis (some 0) (some w))
      (x := x3) (d := 1) (t := pState) (show Fits w st.frontier from hfr.symm ▸ hpk')
    rwa [show (x3.addressSpaces pState).frontier = rest.length + 2 from hfr] at h
  have e_sh : ExecExact (rm := .full) (Lc := 0) (Lf := w) w (.op (.shrink pState rfl)) x6 x7 1 := by
    have h := CodeExecPeak.shrink (σ := Sig .full) (B := PopBasis (some 0) (some w))
      (w := w) (x := x6) (t := pState) (hs := rfl) (show 1 ≤ st.frontier by omega)
    rwa [show (x6.addressSpaces pState).frontier = rest.length + 2 from hfr] at h
  have e_u := updateSumCode_exec (x := x7) (v := v) (sum := sum) (res := sumR) .sub
    rfl rfl rfl (by simp [x7, st1, Data.setAddressSpace, hr.width_eq])
    (by simp [x7, st1, Data.setAddressSpace]) hv (Nat.add_sub_cancel_left _ _) (by fits)
  have hex : CodeExecPeak w (capMixedCode 0 w popcountStackRaw.opCode) x₀
      (fun z pk => z = y ∧ ∀ p, pk p ≤ threeAddressSpacePeak ((v :: rest).length + 1) 1 0 p) 14 :=
    popStack_prologue hr h1 <| .branch_neg (by simp [WordRAM.Cond.Holds, Data.set, Data.init]) <|
    CodeExecPeak.seq_eq_same (CodeExecPeak.const (w := w) (x := x2) (d := 3) h1)
      (fun _ => le_rfl) <|
    .branch_pos (show WordRAM.Cond.Holds (.eq 1 3) _ by
      simp [x2, WordRAM.Cond.Holds, Data.set]) <|
    CodeExecPeak.seq_eq_same e_len (fun _ => le_rfl) <|
    CodeExecPeak.seq_eq_same (exec_pop_bin (w := w) (x := x4) .sub 1 1 3
      (res := rest.length + 1) rfl (by fits)) (fun _ => le_rfl) <|
    CodeExecPeak.seq_eq_same (exec_load_eq (x := x5) 1 1 pState (rest.length + 1) v
      rfl (show rest.length + 1 < st.frontier by omega) hv_mem hv) (fun _ => le_rfl) <|
    CodeExecPeak.seq_eq e_sh <| e_u.mono (fun _ _ ⟨hz, hp⟩ => ⟨hz, fun p => by
      rcases p with ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ <;>
        simp [hp, x7, st1, x6, x5, x4, x3, x2, x₀, Data.setAddressSpace, Data.init,
          WordRAM.AddressSpace.ofList, zeroAddressSpace, threeAddressSpacePeak, hfr]⟩) le_rfl
  obtain ⟨_, _, ⟨rfl, _⟩, hy_bd⟩ := (hex.post_bounded (Data.bounded_init w
    (bounded_callStore hr.bounded (by simp [h1])))).exists_post
  refine ⟨y, hex, hy_bd.2 pState, by simp [y, x7, st1, Data.setAddressSpace, hr.width_eq],
    by simp [y, x7, st1, Data.setAddressSpace], by simp [y, sumR], fun i hi => ?_,
    fun a ha => hr.elems_fit a (List.mem_cons_of_mem _ ha)⟩
  simp only [y, x7, st1, Data.write_mem_self, Data.set_addressSpaces, Data.setAddressSpace,
    Function.update_self]
  update_simp
  rw [hr.elem_eq i (Nat.lt_succ_of_lt hi)]
  simp [List.getElem_append_left, hi]

private theorem popStack_query_exec {w : ℕ} {s : List ℕ} {st : WordRAM.AddressSpace}
    (hw2 : 2 ≤ w) (hr : PopStackRep w s st) :
    ∃ y : Data Port 4,
      CodeExecPeak w (capMixedCode 0 w popcountStackRaw.opCode)
        (Data.init (callStore st (popStackEncode w .query) w 1))
        (fun z pk => z = y ∧ ∀ p, pk p ≤ threeAddressSpacePeak (s.length + 1) 1 1 p) 8 ∧
      (y.addressSpaces pOut).read? 0 = some (s.map fun v => v.bitIndices.length).sum ∧
      PopStackRep w s (y.addressSpaces pState) := by
  have h2 : Fits w 2 := Fits.mono (by decide : Fits 2 2) hw2
  let sum := (s.map fun v => v.bitIndices.length).sum
  let x₀ : Data Port 4 := Data.init (callStore st (WordRAM.AddressSpace.ofList w [2]) w 1)
  let x2 := (x₀.set 1 2).set 2 sum
  let x3 := x2.set 3 1
  refine ⟨x3.write pOut 0 sum,
    popStack_prologue hr h2 <|
      .branch_neg (by simp [WordRAM.Cond.Holds, Data.set, Data.init]) <|
      CodeExecPeak.seq_eq_same
        (CodeExecPeak.const (w := w) (x := x2) (d := 3) (v := 1) (by fits)) (fun _ => le_rfl) <|
      .branch_neg (by simp [x2, WordRAM.Cond.Holds, Data.set]) <|
      (exec_store_eq (rm := .full) (Lc := 0) (Lf := w) (w := w)
        (x := x3) pOut rfl 0 2 0 sum rfl rfl Nat.zero_lt_one hr.sum_fit).mono
        (fun _ _ ⟨hz, hp⟩ => ⟨hz, fun p => by
          rw [hp p]
          rcases p with ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ <;>
            simp [x3, x2, x₀, Data.init, WordRAM.AddressSpace.ofList, zeroAddressSpace,
              threeAddressSpacePeak, hr.frontier_eq]⟩) le_rfl,
    by simp [WordRAM.AddressSpace.read?, x3, x2, x₀, Data.init, zeroAddressSpace, sum],
    by rwa [Data.write_addressSpaces_ne _ (fun h : pState = pOut => nomatch h)]⟩

private theorem popStack_init_exec {w : ℕ} (hfit : Fits w 1) :
    ∃ fin : AddressSpaceStore Port,
      HaltsPeak w (capDSCode 0 w popcountStackRaw).initProg
        ⟨0, .init (callStore (zeroAddressSpace w 0) (WordRAM.AddressSpace.empty w) w 0)⟩
        (fun store pk => store = fin ∧
          ∀ p, pk p ≤ threeAddressSpacePeak 1 (WordRAM.AddressSpace.empty w).frontier 0 p)
        (1 + 1) ∧
      PopStackRep w [] (fin pState) ∧ (0 : ℕ) ≤ 0 := by
  let x₀ : Data Port 4 :=
    Data.init (callStore (zeroAddressSpace w 0) (WordRAM.AddressSpace.empty w) w 0)
  have e := CodeExecPeak.op_grow (σ := Sig .full) (B := PopBasis (some 0) (some w))
    (x := x₀) (d := 0) (t := pState) (ht := rfl) hfit
  refine ⟨_, toHaltsPeak (e.mono (fun _ _ ⟨hz, hp⟩ => ⟨hz, fun p => by
      rw [hp p, hz]
      rcases p with ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ <;>
        simp [x₀, Data.setAddressSpace, Data.init, zeroAddressSpace, WordRAM.AddressSpace.empty,
          threeAddressSpacePeak]⟩) le_rfl),
    ⟨⟨fun _ _ => by simp [x₀, Data.setAddressSpace, Data.init, zeroAddressSpace],
      fun _ _ => by simp [x₀, Data.setAddressSpace, Data.init, zeroAddressSpace]⟩,
      by simp [x₀, Data.setAddressSpace, Data.init, zeroAddressSpace],
      by simp [x₀, Data.setAddressSpace, Data.init, zeroAddressSpace],
      by simp [x₀, Data.setAddressSpace, Data.init, zeroAddressSpace],
      fun _ hi => absurd hi (Nat.not_lt_zero _), fun _ ha => nomatch ha⟩, le_rfl⟩

private def popcountStackRawImpl {w : ℕ} (hw2 : 2 ≤ w) :
    WordRAM.AddressSpace.StateTransitionImpl (capDSCode 0 w popcountStackRaw)
      (popcountStackSpec w) w w [] where
  spaceBound s := s.length + 1
  peakSpaceBound := popStackPeak
  initFrontier := 0
  initPeak := 1
  initTime := 1
  charge _ _ := 14
  rep := PopStackRep w
  initInput := WordRAM.AddressSpace.empty w
  encodeOp := popStackEncode w
  outLen o := match o with | .push _ | .pop => 0 | .query => 1
  decodeOp o out := match o with | .push _ | .pop => some () | .query => out.read? 0
  initInput_bounded := WordRAM.AddressSpace.bounded_empty w
  encodeOp_bounded o hv := by
    have h2 : Fits w 2 := Fits.mono (by decide : Fits 2 2) hw2
    cases o with
    | push v => simp [popStackEncode, hv.1]
    | pop => simp [popStackEncode, show Fits w 1 by fits]
    | query => simp [popStackEncode, h2]
  bounded h := ⟨h.bounded, h.width_eq⟩
  frontier_le h := h.frontier_eq.le
  init_exec := popStack_init_exec
  step_exec {s _} o hr hv hfit := match o with
    | .push v =>
      let ⟨y, ey, hr'⟩ := popStack_push_exec hr hv.1 hv.2 hfit
      ⟨y.addressSpaces, v :: s, (), 11, toHaltsPeak ey, rfl, rfl, hr', by decide⟩
    | .pop => match s, hr, hv, hfit with
      | [], _, hv, _ => absurd hv (Nat.not_succ_le_zero 0)
      | _ :: rest, hr, _, hfit =>
        let ⟨y, ey, hr'⟩ := popStack_pop_exec hr hfit
        ⟨y.addressSpaces, rest, (), 14, toHaltsPeak ey, rfl, rfl, hr', le_rfl⟩
    | .query =>
      let ⟨y, ey, hdec, hr'⟩ := popStack_query_exec hw2 hr
      let res : ℕ := ((s : List ℕ).map fun v => v.bitIndices.length).sum
      ⟨y.addressSpaces, s, res, 8, toHaltsPeak ey, by simp [popcountStackSpec, res],
        hdec, hr', by decide⟩

/-- Resizable three-address-space popcount stack over plain `Basis.standard` starting from an empty
`.state` (`initFrontier = 0`) and empty `.input`, with `O((max M 1) ^ δ)` extra space and
initialization time, `O(1)` worst-case step cost (`potential = 0`), and explicit `.input`/`.output`
encodings (`[0, v]` for `push v`, `[1]` for `pop`, `[2]` for `query`, and `out.read? 0` for query
output). -/
theorem popcountStack (Cw : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (r wMin K C_bd : ℕ) (len extra build : ℕ → ℕ)
      (P' : DSCode .full .standard r),
      (∀ w, len w ≤ extra w) ∧
      (∀ {w M : ℕ}, w ≤ logWidth Cw M →
        ((extra w : ℕ) : ℝ) ≤ (C_bd : ℝ) * (max M 1 : ℝ) ^ δ ∧
        ((build w : ℕ) : ℝ) ≤ (C_bd : ℝ) * (max M 1 : ℝ) ^ δ) ∧
      ∀ {w : ℕ}, wMin ≤ w →
        ∃ C' : WordRAM.AddressSpace.StateTransitionImpl P' (popcountStackSpec w) w w [],
          (∀ s, C'.spaceBound s = len w + s.length) ∧
          (∀ s o, C'.peakSpaceBound s o = len w + match o with
            | .push _ => s.length + 1 | .pop | .query => s.length) ∧
          C'.initFrontier = 0 ∧ C'.initPeak ≤ extra w ∧
          C'.initTime ≤ build w ∧ C'.initPotential = 0 ∧
          (∀ s o, C'.charge s o = K) ∧
          C'.outWidth = w ∧ C'.initInput = WordRAM.AddressSpace.empty w ∧ C'.initOutLen = 0 ∧
          C'.encodeOp = (fun o => match o with
            | .push v => WordRAM.AddressSpace.ofList w [0, v]
            | .pop => WordRAM.AddressSpace.ofList w [1]
            | .query => WordRAM.AddressSpace.ofList w [2]) ∧
          C'.outLen = (fun o => match o with | .push _ | .pop => 0 | .query => 1) ∧
          C'.decodeOp = (fun o out => match o with
            | .push _ | .pop => some () | .query => out.read? 0) ∧
          ∀ st, C'.potential st = 0 := by
  obtain ⟨rAux, wMin₀, K₀, C₀, len₀, extra₀, build₀, P', _, hlen₀, hbd₀, helim⟩ :=
    elimFriendly_fullWord_stateTransition popcountFamily
      (Fin.forall_fin_one.mpr popcountBitOp_fullWordFriendly) popcountStackRaw Cw hδ
  refine ⟨4 + rAux, max 2 wMin₀, K₀ * 14 + 3, C₀ + (K₀ + 1),
    fun w => len₀ w + 1, fun w => extra₀ w + 1, fun w => K₀ * 1 + build₀ w, P',
    fun w => Nat.add_le_add_right (hlen₀ w) 1, fun {w M} hw => ?_, fun {w} hwm => ?_⟩
  · obtain ⟨hex, hbt⟩ := hbd₀ hw
    have hX : (1 : ℝ) ≤ (max (M : ℝ) 1) ^ δ := Real.one_le_rpow (le_max_right _ _) hδ.le
    have hshift (a c : ℕ) (hc : c ≤ K₀ + 1)
        (ha : (a : ℝ) ≤ (C₀ : ℝ) * (max (M : ℝ) 1) ^ δ) :
        ((a + c : ℕ) : ℝ) ≤ ((C₀ + (K₀ + 1) : ℕ) : ℝ) * (max (M : ℝ) 1) ^ δ := by
      have hc' : (c : ℝ) ≤ ((K₀ + 1 : ℕ) : ℝ) * (max (M : ℝ) 1) ^ δ :=
        (Nat.cast_le.mpr hc).trans (le_mul_of_one_le_right (Nat.cast_nonneg _) hX)
      rw [Nat.cast_add, Nat.cast_add, add_mul]
      exact add_le_add ha hc'
    exact ⟨hshift _ 1 (Nat.le_add_left 1 _) hex,
      by simpa only [Nat.mul_one, Nat.add_comm] using hshift _ K₀ (Nat.le_succ _) hbt⟩
  · obtain ⟨C', hsp, hpk, hif, hipk, hit, hip, hch, how, hii, hiol, henc, hol, hdec, hpot⟩ :=
      helim (popcountStackRawImpl ((le_max_left 2 wMin₀).trans hwm)) (fun _ => le_rfl)
        ((le_max_right 2 wMin₀).trans hwm)
    refine ⟨C', fun s => by
        rw [hsp s]
        dsimp [popcountStackRawImpl]
        omega,
      fun s o => by
        rw [hpk s o]
        cases o <;> dsimp [popcountStackRawImpl, popStackPeak] <;> omega,
      hif, by
        rw [hipk]
        have := hlen₀ w
        dsimp [wrapInitPeak, popcountStackRawImpl]
        omega,
      hit, hip.trans (Nat.mul_zero K₀), hch, how, hii, hiol,
      henc.trans (funext fun o => by cases o <;> rfl), hol, hdec,
      fun st => (hpot st).trans (Nat.mul_zero K₀)⟩

end PopcountStack

/-! ## Non-vacuity examples -/

section NonVacuity

private abbrev popCellSpec (L : ℕ) : StateTransitionSpec :=
  StateTransitionSpec.ofFn (Result := fun _ : ℕ => ℕ)
    (fun (_ : ℕ) (v : ℕ) => (v.bitIndices.length, v.bitIndices.length))
    (fun _ v => v < 2 ^ L)

private def popCellRaw (rm : ResizeMode) : DSCode rm (PopBasis none none) 3 where
  initCode := .skip
  opCode :=
    .seq (.op (.load 1 pIn 0)) <|
    .seq (.op (.const 2 1)) <|
    .seq (.op (.load 2 pIn 2)) <|
    .seq (.op (.alu (.inr popIdx) 1 ![1, 2])) <|
    .seq (.op (.store pState rfl 0 1)) <|
    .op (.store pOut rfl 0 1)

private theorem popCellRaw_not_readsWidth (rm : ResizeMode) :
    ¬(popCellRaw rm).initCode.ReadsWidth ∧ ¬(popCellRaw rm).opCode.ReadsWidth := by
  simp [popCellRaw, PopBasis, Op.ReadsWidth, MixedOpFamily.toBasis, extendBitOps]

attribute [local simp] callStore_state callStore_input callStore_output Data.set_addressSpaces

private theorem popCell_step_exec {rm : ResizeMode} {w stateWidth Lc L v : ℕ}
    {st : WordRAM.AddressSpace} (hw1 : 1 ≤ w) (hsw : w ≤ stateWidth) (hLw : L ≤ w)
    (hbd : st.Bounded) (hwid : st.width = stateWidth) (hfr : st.frontier = 1) (hv : v < 2 ^ L) :
    ∃ y : Data Port 3,
      CodeExecPeak w (capMixedCode Lc L (popCellRaw rm).opCode)
        (Data.init (callStore st (WordRAM.AddressSpace.ofList w [L, v]) w 1))
        (fun z pk => z = y ∧ ∀ p, pk p ≤ threeAddressSpacePeak 1 2 1 p) 6 ∧
      (y.addressSpaces pOut).read? 0 = some v.bitIndices.length ∧
      (y.addressSpaces pState).Bounded ∧ (y.addressSpaces pState).width = stateWidth ∧
      (y.addressSpaces pState).frontier = 1 ∧
      (y.addressSpaces pState).mem 0 = v.bitIndices.length := by
  have h1 : Fits w 1 := WordRAM.fits_one (by omega)
  have hLf : Fits w L := (fits_self w).of_le hLw
  have hvf : Fits w v := Fits.mono hv hLw
  have hpf : Fits w v.bitIndices.length :=
    ((popcountBitOp_le L ⟨v, hv⟩).trans hLw).trans_lt (fits_self w)
  let x₀ : Data Port 3 := Data.init (callStore st (WordRAM.AddressSpace.ofList w [L, v]) w 1)
  let x1 := x₀.set 1 L
  let x2 := x1.set 2 1
  let x3 := x2.set 2 v
  let x4 := x3.set 1 v.bitIndices.length
  let x5 := x4.write pState 0 v.bitIndices.length
  let y := x5.write pOut 0 v.bitIndices.length
  have hex : CodeExecPeak w (capMixedCode Lc L (popCellRaw rm).opCode) x₀
      (fun z pk => z = y ∧ ∀ p, pk p ≤ threeAddressSpacePeak 1 2 1 p) 6 :=
    CodeExecPeak.seq_eq_same
      (exec_load_eq (x := x₀) 1 0 pIn 0 L rfl Nat.zero_lt_two rfl hLf) (fun _ => le_rfl) <|
    CodeExecPeak.seq_eq_same
      (CodeExecPeak.const (w := w) (x := x1) (d := 2) h1) (fun _ => le_rfl) <|
    CodeExecPeak.seq_eq_same
      (exec_load_eq (x := x2) 2 2 pIn 1 v rfl Nat.one_lt_two rfl hvf) (fun _ => le_rfl) <|
    CodeExecPeak.seq_eq_same
      (exec_pop_inr (x := x3) (k := L) (v := v) 1 1 2 le_rfl hLw rfl rfl hv) (fun _ => le_rfl) <|
    CodeExecPeak.seq_eq_same
      (exec_store_eq (x := x4) pState rfl 0 1 0 v.bitIndices.length rfl rfl
        (show 0 < st.frontier by omega) (hwid.symm ▸ hpf.mono hsw))
      (fun _ => by simp [x4]) <|
    (exec_store_eq (x := x5) pOut rfl 0 1 0 v.bitIndices.length rfl rfl
      (by simp [x5, x4, x3, x2, x1, x₀, Data.init, zeroAddressSpace])
      (by simpa [x5, x4, x3, x2, x1, x₀, Data.init, zeroAddressSpace] using hpf)).mono
      (fun _ _ ⟨hz, hp⟩ => ⟨hz, fun p => by
        rw [hp p]
        rcases p with ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ <;>
          simp [x5, x4, x3, x2, x1, x₀, Data.init, WordRAM.AddressSpace.ofList,
            zeroAddressSpace, threeAddressSpacePeak, hfr]⟩) le_rfl
  obtain ⟨_, _, ⟨rfl, _⟩, hy_bd⟩ := (hex.post_bounded (Data.bounded_init w
    (bounded_callStore hbd (by simp [hLf, hvf])))).exists_post
  exact ⟨y, hex,
    by simp [y, x5, x4, x3, x2, x1, x₀, WordRAM.AddressSpace.read?, Data.init, zeroAddressSpace],
    hy_bd.2 pState, by simp [y, x5, x4, x3, x2, x1, x₀, Data.init, hwid],
    by simp [y, x5, x4, x3, x2, x1, x₀, Data.init, hfr],
    by simp [y, x5, Data.write_addressSpaces_ne _ (fun h : pState = pOut => nomatch h)]⟩

private def popCellImpl (rm : ResizeMode) {w stateWidth Lc L : ℕ}
    (hw1 : 1 ≤ w) (hsw : w ≤ stateWidth) (hLw : L ≤ w) :
    WordRAM.AddressSpace.StateTransitionImpl (capDSCode Lc L (popCellRaw rm))
      (popCellSpec L) w stateWidth 0 where
  spaceBound _ := 1
  peakSpaceBound _ _ := 1
  initFrontier := 1
  initPeak := 1
  initTime := 0
  charge _ _ := 6
  rep s st := st.Bounded ∧ st.width = stateWidth ∧ st.frontier = 1 ∧ st.mem 0 = s
  initInput := WordRAM.AddressSpace.ofList w [1]
  encodeOp v := WordRAM.AddressSpace.ofList w [L, v]
  outLen _ := 1
  decodeOp _ out := out.read? 0
  initInput_bounded := by simp [WordRAM.fits_one (show w ≠ 0 by omega)]
  encodeOp_bounded v hv := by simp [(fits_self w).of_le hLw, Fits.mono hv hLw]
  bounded h := ⟨h.1, h.2.1⟩
  frontier_le h := h.2.2.1.le
  init_exec _ := ⟨_, .halt rfl ⟨rfl, fun p => by rcases p with ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ <;> rfl⟩,
    ⟨bounded_zeroAddressSpace stateWidth 1, rfl, rfl, rfl⟩, le_rfl⟩
  step_exec v hr hv _ :=
    let ⟨y, hex, hdec, hrep'⟩ := popCell_step_exec hw1 hsw hLw hr.1 hr.2.1 hr.2.2.1 hv
    ⟨y.addressSpaces, v.bitIndices.length, v.bitIndices.length, 6, toHaltsPeak hex, rfl, hdec,
      hrep', le_rfl⟩

-- `elimMixed_stateTransition` and `elimMixed_randStateTransition` on `.fixed` (`Lc = 1, Lf = 4`),
-- `w < stateWidth = w + 2`, nonempty `initInput`, `initFrontier = 1`, `¬ReadsWidth`, and live runs.
private example :
    ∃ (r₁ r₂ w₁ w₂ K₁ : ℕ) (P₁ : DSCode .fixed .standard (3 + r₁))
      (P₂ : DSCode .fixed .standard (3 + r₂))
      (C₁ : WordRAM.AddressSpace.StateTransitionImpl P₁ (popCellSpec 4) w₁ (w₁ + 2) 0)
      (C₂ : Randomized.StateTransitionImpl P₂ (popCellSpec 4) w₂ (w₂ + 2) 0),
      ¬P₁.initCode.ReadsWidth ∧ ¬P₁.opCode.ReadsWidth ∧
      ¬P₂.initCode.ReadsWidth ∧ ¬P₂.opCode.ReadsWidth ∧
      (∀ s o, C₁.charge s o = K₁ * 6 + 3) ∧
      (∃ fin₀ fin₁ n,
        HaltsPeak w₁ P₁.initProg ⟨0, .init C₁.initStore⟩
          (fun z pk => z = fin₀ ∧ ∀ p, pk p ≤ C₁.initPeakBound p) (C₁.initTime + 1) ∧
        HaltsPeak w₁ P₁.opProg ⟨0, .init (C₁.opStore 11 (fin₀ .state))⟩
          (fun z pk => z = fin₁ ∧ ∀ p, pk p ≤ C₁.opPeakBound 0 11 p) (n + 1) ∧
        (fin₁ .output).read? 0 = some 3) ∧
      ∃ ν₀ : PMF (C₂.Seed × AddressSpaceStore Port),
        Randomized.CodeExecStore w₂ P₂.initCode C₂.initStore C₂.initPeakBound
          C₂.initTime (ν₀.map Prod.snd) := by
  have hnw := popCellRaw_not_readsWidth .fixed
  obtain ⟨r₁, a₁, _, wm₁, K₁, _, len₁, ex₁, _, P₁, hi₁, ho₁, hbd₁, hel₁⟩ :=
    elimMixed_stateTransition popcountFamily (popCellRaw .fixed) (ε := 1 / 2) (by norm_num)
  obtain ⟨r₂, a₂, _, wm₂, _, _, len₂, ex₂, _, P₂, hi₂, ho₂, hbd₂, hel₂⟩ :=
    elimMixed_randStateTransition popcountFamily (popCellRaw .fixed) (ε := 1 / 2) (by norm_num)
  let w₁ := max (a₁ * 4) wm₁ + ex₁ 1 4 + 4
  let w₂ := max (a₂ * 4) wm₂ + ex₂ 1 4 + 4
  have hw₁ : Fits w₁ w₁ := fits_self w₁
  have hw₂ : Fits w₂ w₂ := fits_self w₂
  obtain ⟨C₁, _, hpk₁, _, hipk₁, _, _, hch₁, _, _, _, _, _, hdec₁, _⟩ :=
    hel₁ (popCellImpl .fixed (w := w₁) (stateWidth := w₁ + 2) (Lc := 1) (L := 4)
        (by omega) (by omega) (by omega))
      (fun _ => by omega) (by omega) (show Fits w₁ 1 by fits) hw₁
      (fun _ => show Fits w₁ 4 by fits)
  obtain ⟨C₂, _, _, _, _, _, _, _, hipk₂, _⟩ :=
    hel₂ (popCellImpl .fixed (w := w₂) (stateWidth := w₂ + 2) (Lc := 1) (L := 4)
        (by omega) (by omega) (by omega)).toRandomized
      (fun _ => by omega) (by omega) (show Fits w₂ 1 by fits) hw₂
      (fun _ => show Fits w₂ 4 by fits)
  have hle₁ := (hbd₁ 1 4).1
  have hle₂ := (hbd₂ 1 4).1
  have hfi₁ : Fits w₁ C₁.initPeak := by
    rw [hipk₁]
    change Fits w₁ (len₁ 1 4 + 1)
    fits
  have hfp₁ : Fits w₁ (C₁.peakSpaceBound 0 11) := by
    rw [hpk₁]
    change Fits w₁ (len₁ 1 4 + 1)
    fits
  have hfi₂ : Fits w₂ C₂.initPeak := by
    rw [hipk₂]
    change Fits w₂ (len₂ 1 4 + 1)
    fits
  obtain ⟨fin₀, ey₀, hr₀, _⟩ := C₁.init_exec hfi₁
  obtain ⟨fin₁, _, a, n, ey₁, hst, hd, _, _⟩ := C₁.step_exec 11 hr₀ (by decide : 11 < 2 ^ 4) hfp₁
  have ha : a = 3 := by
    have := congrArg Prod.snd hst
    exact this.trans (by decide : (11 : ℕ).bitIndices.length = 3)
  obtain ⟨ν₀, eν₀, _, _⟩ := C₂.init_exec hfi₂
  exact ⟨r₁, r₂, w₁, w₂, K₁, P₁, P₂, C₁, C₂, hi₁ hnw.1, ho₁ hnw.2, hi₂ hnw.1, ho₂ hnw.2, hch₁,
    ⟨fin₀, fin₁, n, ey₀, ey₁, by simpa [hdec₁, popCellImpl, ha] using hd⟩, ν₀, eν₀⟩

-- `elimFriendly_space_stateTransition` (`.full`, `initFrontier = 1`) and
-- `elimFriendly_space_randStateTransition` (`.fixed`) witnessing `L = 4 ≤ logWidth 1 16` bounds
-- and live runs.
private example :
    ∃ (r₁ r₂ w₁ w₂ Cbd₁ Cbd₂ e₁ b₁ e₂ b₂ : ℕ) (P₁ : DSCode .full .standard (3 + r₁))
      (P₂ : DSCode .fixed .standard (3 + r₂))
      (C₁ : WordRAM.AddressSpace.StateTransitionImpl P₁ (popCellSpec 4) w₁ w₁ 0)
      (C₂ : Randomized.StateTransitionImpl P₂ (popCellSpec 4) w₂ w₂ 0),
      ¬P₁.initCode.ReadsWidth ∧ ¬P₁.opCode.ReadsWidth ∧
      4 ≤ logWidth 1 16 ∧
      (e₁ : ℝ) ≤ (Cbd₁ : ℝ) * (max (16 : ℝ) 1) ^ (1 / 2 : ℝ) ∧
      (b₁ : ℝ) ≤ (Cbd₁ : ℝ) * (max (16 : ℝ) 1) ^ (1 / 2 : ℝ) ∧
      (e₂ : ℝ) ≤ (Cbd₂ : ℝ) * (max (16 : ℝ) 1) ^ (1 / 2 : ℝ) ∧
      (b₂ : ℝ) ≤ (Cbd₂ : ℝ) * (max (16 : ℝ) 1) ^ (1 / 2 : ℝ) ∧
      C₁.initPeak = 1 + e₁ ∧ C₁.initTime ≤ b₁ ∧
      C₂.initPeak ≤ 1 + e₂ ∧ C₂.initTime ≤ (b₂ : ℝ≥0∞) ∧
      (∃ fin₀, HaltsPeak w₁ P₁.initProg ⟨0, .init C₁.initStore⟩
        (fun z pk => z = fin₀ ∧ ∀ p, pk p ≤ C₁.initPeakBound p) (C₁.initTime + 1)) ∧
      ∃ (ν₀ : PMF (C₂.Seed × AddressSpaceStore Port))
        (ν_f : PMF (SeedCoupled.CoupledState C₂.Seed ℕ (AddressSpaceStore Port)))
        (T C_ops : ℝ≥0∞),
        Randomized.CodeExecStore w₂ P₂.initCode C₂.initStore C₂.initPeakBound
          C₂.initTime (ν₀.map Prod.snd) ∧
        C₂.ExecSteps [11] (ν₀.map (SeedCoupled.CoupledState.lift 0)) ν_f T C_ops := by
  have hnw := popCellRaw_not_readsWidth .full
  have h4 : 4 ≤ logWidth 1 16 := by decide
  obtain ⟨r₁, a₁, wm₁, _, Cbd₁, len₁, ex₁, bd₁, P₁, hi₁, ho₁, hlen₁, hlog₁, hel₁⟩ :=
    elimFriendly_space_stateTransition popcountFamily (popCellRaw .full) 1 (δ := 1 / 2)
      (by norm_num)
  obtain ⟨r₂, a₂, wm₂, _, Cbd₂, len₂, ex₂, bd₂, P₂, _, _, hlen₂, hlog₂, hel₂⟩ :=
    elimFriendly_space_randStateTransition popcountFamily (popCellRaw .fixed) 1 (δ := 1 / 2)
      (by norm_num)
  obtain ⟨he₁, hb₁⟩ := hlog₁ h4
  obtain ⟨he₂, hb₂⟩ := hlog₂ h4
  let w₁ := max (a₁ * 4) wm₁ + ex₁ 4 + 4
  let w₂ := max (a₂ * 4) wm₂ + ex₂ 4 + 4
  have hw₁ : Fits w₁ w₁ := fits_self w₁
  have hw₂ : Fits w₂ w₂ := fits_self w₂
  obtain ⟨C₁, _, _, _, hipk₁, hit₁, _⟩ :=
    hel₁ (popCellImpl .full (w := w₁) (Lc := 0) (L := 4) (by omega) le_rfl (by omega))
      (fun _ => le_rfl) (by omega) hw₁ (fun _ => show Fits w₁ 4 by fits)
  obtain ⟨C₂, _, _, _, _, _, hpk₂, _, hipk₂, hit₂, _⟩ :=
    hel₂ (popCellImpl .fixed (w := w₂) (Lc := 0) (L := 4)
        (by omega) le_rfl (by omega)).toRandomized
      (fun _ => le_rfl) (by omega) hw₂ (fun _ => show Fits w₂ 4 by fits)
  have hle₁ := hlen₁ 4
  have hle₂ := hlen₂ 4
  have hcp₁ : C₁.initPeak = 1 + ex₁ 4 := by
    rw [hipk₁]
    dsimp only [wrapInitPeak, popCellImpl]
    omega
  have hcp₂ : C₂.initPeak ≤ 1 + ex₂ 4 := by
    rw [hipk₂]
    dsimp only [wrapInitPeak, WordRAM.AddressSpace.StateTransitionImpl.toRandomized, popCellImpl]
    omega
  obtain ⟨fin₀, ey₀, _, _⟩ := C₁.init_exec (by fits)
  obtain ⟨ν₀, ν_f, T, C_ops, eν₀, _, hsteps, _, _, _⟩ := C₂.seq_expected_amortized [11]
    (by fits)
    ⟨(by decide : 11 < 2 ^ 4), fun _ _ _ => trivial⟩
    ⟨by
      rw [hpk₂]
      change Fits w₂ (len₂ 4 + 1)
      fits, fun _ _ _ => trivial⟩
  exact ⟨r₁, r₂, w₁, w₂, Cbd₁, Cbd₂, ex₁ 4, bd₁ 4, ex₂ 4, bd₂ 4, P₁, P₂, C₁, C₂,
    hi₁ hnw.1, ho₁ hnw.2, h4, by simpa using he₁, by simpa using hb₁,
    by simpa using he₂, by simpa using hb₂, hcp₁,
    by simpa [popCellImpl] using hit₁, hcp₂,
    by simpa [WordRAM.AddressSpace.StateTransitionImpl.toRandomized, popCellImpl] using hit₂,
    ⟨fin₀, ey₀⟩, ν₀, ν_f, T, C_ops, eν₀, hsteps⟩

-- `popcountStack` (`.full` det) executed on `[.push 11, .query, .pop, .query]` with `Fits`.
private example :
    ∃ (r w : ℕ) (P : DSCode .full .standard r)
      (C : WordRAM.AddressSpace.StateTransitionImpl P (popcountStackSpec w) w w [])
      (fin₀ : AddressSpaceStore Port) (tr : (popcountStackSpec w).Transcript)
      (st_f : WordRAM.AddressSpace) (t_ops : ℕ),
      HaltsPeak w P.initProg ⟨0, .init C.initStore⟩
        (fun z pk => z = fin₀ ∧ ∀ p, pk p ≤ C.initPeakBound p) (C.initTime + 1) ∧
      C.ExecSteps [] (fin₀ .state) [.push 11, .query, .pop, .query]
        tr [] st_f t_ops ∧
      tr.ops = [.push 11, .query, .pop, .query] := by
  obtain ⟨r, wm, _, Cbd, len, ex, _, P, hlen, hlog, hst⟩ :=
    popcountStack 1 (δ := 1 / 2) (by norm_num)
  obtain ⟨w, hw, hfit⟩ := exists_fits_sqrt (max 4 wm) 2 (fun h => (hlog h).1)
  obtain ⟨C, _, hpk, _, hipk, _⟩ := hst ((le_max_right 4 wm).trans hw)
  have h11 : Fits w 11 := Fits.mono (by decide : Fits 4 11) ((le_max_left 4 wm).trans hw)
  have hle := hlen w
  have hfp (s : List ℕ) (o : PopcountStackOp) (hs : s.length ≤ 1) :
      Fits w (C.peakSpaceBound s o) := by
    rw [hpk s o]
    cases o <;> dsimp only <;> fits
  obtain ⟨fin₀, tr, s_f, st_f, t_ops, ey₀, _, hsteps, hops, htr, _, _⟩ :=
    C.seq_amortized [.push 11, .query, .pop, .query] (by fits)
      ⟨⟨h11, by simpa using fits_self w⟩, fun _ _ h => by
        cases h
        exact ⟨trivial, fun _ _ h => by
          cases h
          exact ⟨Nat.le_refl 1, fun _ _ h => by
            cases h
            exact ⟨trivial, fun _ _ _ => trivial⟩⟩⟩⟩
      ⟨hfp [] _ (Nat.zero_le _), fun _ _ h => by
        cases h
        exact ⟨hfp [11] _ le_rfl, fun _ _ h => by
          cases h
          exact ⟨hfp [11] _ le_rfl, fun _ _ h => by
            cases h
            exact ⟨hfp [] _ (Nat.zero_le _), fun _ _ _ => trivial⟩⟩⟩⟩
  have hsf : s_f = [] := by
    have hrun := ((@StateTransitionSpec.validTranscript_iff_run (popcountStackSpec w) _
      (StateTransitionSpec.instHasStepFnOfFn _ _) [] tr s_f).mp htr).2.1
    rw [hops] at hrun
    exact hrun
  exact ⟨r, w, P, C, fin₀, tr, st_f, t_ops, ey₀, hsf ▸ hsteps, hops⟩

-- `elimFriendly_fullWord_randStateTransition` (`.full` rand) executed on `[.push 11, .query]`.
private example :
    ∃ (r w : ℕ) (P : DSCode .full .standard (4 + r))
      (C : Randomized.StateTransitionImpl P (popcountStackSpec w) w w [])
      (ν₀ : PMF (C.Seed × AddressSpaceStore Port))
      (ν_f : PMF (SeedCoupled.CoupledState C.Seed (List ℕ) (AddressSpaceStore Port)))
      (T C_ops : ℝ≥0∞),
      Randomized.CodeExecStore w P.initCode C.initStore C.initPeakBound
        C.initTime (ν₀.map Prod.snd) ∧
      C.ExecSteps [.push 11, .query] (ν₀.map (SeedCoupled.CoupledState.lift []))
        ν_f T C_ops := by
  obtain ⟨r, wm, _, Cbd, len, ex, _, P, _, hlen, hlog, hel⟩ :=
    elimFriendly_fullWord_randStateTransition popcountFamily
      (Fin.forall_fin_one.mpr popcountBitOp_fullWordFriendly) popcountStackRaw 1 (δ := 1 / 2)
      (by norm_num)
  obtain ⟨w, hw, hfit⟩ := exists_fits_sqrt (max 4 wm) 2 (fun h => (hlog h).1)
  obtain ⟨C, _, _, _, _, _, hpk, _, hipk, _⟩ :=
    hel (popcountStackRawImpl (w := w) (by omega)).toRandomized (fun _ => le_rfl)
      ((le_max_right 4 wm).trans hw)
  have h11 : Fits w 11 := Fits.mono (by decide : Fits 4 11) ((le_max_left 4 wm).trans hw)
  have hle := hlen w
  obtain ⟨ν₀, ν_f, T, C_ops, eν₀, _, hsteps, _, _, _⟩ :=
    C.seq_expected_amortized [.push 11, .query]
      (by
        rw [hipk]
        change Fits w (max (0 + ex w) (len w + 1))
        fits)
      ⟨⟨h11, by simpa using fits_self w⟩, fun _ _ h => by
        cases h
        exact ⟨trivial, fun _ _ _ => trivial⟩⟩
      ⟨(hpk [] (.push 11)).symm ▸ (show Fits w (len w + 2) by fits), fun _ _ h => by
        cases h
        exact ⟨(hpk [11] .query).symm ▸ (show Fits w (len w + 2) by fits),
          fun _ _ _ => trivial⟩⟩
  exact ⟨r, w, P, C, ν₀, ν_f, T, C_ops, eν₀, hsteps⟩

end NonVacuity

end Cslib.DataStructure.WordRAM.FourRussians.AddressSpace
