/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.CellProbe.OfWordRAM
public import CslibFrontier.DataStructure.CellProbe.StateTransition
public import CslibFrontier.DataStructure.Dictionary.PerfectHashing.WordRAM.Lookup
import CslibFrontier.DataStructure.Dictionary.PerfectHashing.WordRAM.Existence
import CslibFrontier.DataStructure.StateTransition.TotalCost

/-!
# `w`-Bit Static Cell-Probe Dictionary Bridge for Word-RAM FKS Perfect Hashing

This file lifts the concrete `w`-bit Word-RAM FKS table (`Table w₀`) and fixed `O(1)` lookup
program (`lookupCode`) through `Cslib.CellProbe.simExecWithin` to obtain a concrete **`w`-bit
static cell-probe dictionary** in Yao's static cell-probe model ([Yao1981], [Miltersen1999], §1.2;
[FredmanKomlosSzemeredi1984]):

* **Fixed table-independent query algorithm (`staticStep space w`):** Because
  `subroutineCode.input = fun _ => true` (`persCount subroutineCode.input = 0`), simulating
  `lookupCode` on `space` cells of width `w` produces a single deterministic query algorithm
  `Query → ProbeTree space w Bool` parameterized solely by `(space, w)` — independent of the
  stored key set `keys`, table `T`, and universe bit-width `w₀` — with `0` additive cell or probe
  overhead.
* **Concrete static `CellProbe.Scheme` and `CellProbe.StateTransitionImpl` (`staticScheme`,
  `staticImpl`):** For any secondary-injective `T : Table w₀` storing `keys` with
  `T.wordSize keys ≤ space` and `Fits w space`, packing `T.wordAt keys` into `space` cells of
  width `w` (`tableMem space T keys w`) pairs with `staticStep space w` to answer every `w`-bit
  membership query `Query.member x` in at most `lookupTime = 41` worst-case cell probes
  (`potential = 0`) without mutating cell memory (`staticStep_run`).
* **Unconditional linear-cell `O(1)`-probe static dictionary (`exists_static_cellProbe`):**
  Quantifying the fixed query algorithm `step : Query → ProbeTree (spaceBound n) w Bool` *before*
  the universe bit-width `w₀` and key list `keys` (`keys.length ≤ n`), every `keys` admits a
  preprocessed cell memory `init : Mem (spaceBound n) w` (`28 * n + 6` cells of width `w`) on which
  `⟨init, step⟩` answers any valid membership query sequence in at most `41` probes per query.

## Main definitions

* `Cslib.DataStructure.Dictionary.PerfectHashing.WordRAM.tableMem`: concrete `space`-cell `w`-bit
  memory encoding of a Word-RAM FKS table (zero-padded beyond `T.wordSize keys`).
* `Cslib.DataStructure.Dictionary.PerfectHashing.WordRAM.staticStep`: fixed deterministic `w`-bit
  cell-probe query algorithm on `space` cells (independent of `w₀`, `T`, and `keys`).
* `Cslib.DataStructure.Dictionary.PerfectHashing.WordRAM.staticScheme`,
  `staticImpl`: deterministic `w`-bit `CellProbe.Scheme` and `CellProbe.StateTransitionImpl`
  pairing `tableMem` with `staticStep` at `s₀ = keySet keys`.

## Main results

* `Cslib.DataStructure.Dictionary.PerfectHashing.WordRAM.staticStep_run`: exact membership,
  memory preservation, and worst-case `41`-probe bound for `staticStep space w` on `tableMem`.
* `Cslib.DataStructure.Dictionary.PerfectHashing.WordRAM.exists_static_cellProbe`: unconditional
  `w`-bit static cell-probe FKS dictionary in `28 * n + 6` cells and worst-case `41` probes per
  query with a single fixed query algorithm independent of the stored key set.

## References

* [M. L. Fredman, J. Komlós and E. Szemerédi, *Storing a Sparse Table with O(1) Worst Case Access
  Time*][FredmanKomlosSzemeredi1984]
* [P. B. Miltersen, *Cell Probe Complexity — a Survey*, §1.2][Miltersen1999]
* [A. C.-C. Yao, *Should Tables Be Sorted?*][Yao1981]
-/

public section

namespace Cslib.DataStructure.Dictionary.PerfectHashing.WordRAM

open Cslib.WordRAM Cslib.CellProbe

@[simp]
private theorem persCount_subroutineCode : persCount subroutineCode.input = 0 :=
  persCount_eq_zero_of_all_input fun _ => rfl

/-- Pack the concrete Word-RAM FKS table `T` for `keys` into `space` cells of `w` bits (cells at
index `≥ T.wordSize keys` are `0`, since `T.wordAt keys off = 0` outside the table). -/
@[expose]
def tableMem {w₀ : ℕ} (space : ℕ) (T : Table w₀) (keys : List (Fin (2 ^ w₀))) (w : ℕ) :
    Mem space w :=
  fun c => BitVec.ofFin (wordOfNat w (T.wordAt keys c.val))

/-- Fixed deterministic `w`-bit cell-probe query algorithm on `space` cells obtained by simulating
`lookupCode` via `CellProbe.OfWordRAM`. Depends only on `(space, w)`, never on `w₀`, `T`, or
`keys`. -/
noncomputable def staticStep (space w : ℕ) (q : Query) : ProbeTree space w Bool :=
  (simProgDetAuto (standardLayout subroutineCode.input 0 space w)
    (lookupCode.program Reg.regOut) (encode 0 q) (fun _ regs => decode q regs) false).padCells
    (by rw [persCount_subroutineCode, Nat.add_zero])

/-- **Concrete `w`-bit static cell-probe FKS dictionary scheme**: stores `T` for `keys` in `space`
cells of width `w` (`tableMem space T keys w`) and answers every membership query using the fixed,
table-independent query algorithm `staticStep space w`. -/
noncomputable def staticScheme {w₀ : ℕ} (space : ℕ) (T : Table w₀) (keys : List (Fin (2 ^ w₀)))
    (w : ℕ) : Scheme Query (fun _ => Bool) space w where
  init := tableMem space T keys w
  step := staticStep space w

/-- Exact membership, memory preservation, and worst-case `41`-probe bound for the fixed query
algorithm `staticStep space w` executed against `tableMem space T keys w` whenever
`T.wordSize keys ≤ space` and `Fits w space`. -/
theorem staticStep_run {w₀ w space : ℕ} {T : Table w₀} {keys : List (Fin (2 ^ w₀))}
    (hw₀ : 0 < w₀) (hw : 2 * w₀ ≤ w) (hsz : T.wordSize keys ≤ space) (hfit : Fits w space)
    (hT : T.SecondaryInjective keys) {key : ℕ} (hkey : Fits w key) :
    (staticStep space w (.member key)).run (tableMem space T keys w) =
        (decide (key ∈ keySet keys), tableMem space T keys w) ∧
      (staticStep space w (.member key)).probes (tableMem space T keys w) ≤ lookupTime := by
  have hle : space + persCount subroutineCode.input ≤ space := by
    rw [persCount_subroutineCode, Nat.add_zero]
  let mRaw : Mem (space + persCount subroutineCode.input) w :=
    fun c => BitVec.ofFin (wordOfNat w (T.wordAt keys c.val))
  have hpad : padMem mRaw = tableMem space T keys w := by
    funext c
    have hc : c.val < space + persCount subroutineCode.input := by
      rw [persCount_subroutineCode, Nat.add_zero]; exact c.isLt
    simp only [padMem, hc, ↓reduceDIte, mRaw, tableMem]
  let d := unpackData subroutineCode.input (encode 0 (.member key)) 0 space w mRaw
  have hfit_sz : Fits w (T.wordSize keys) := hfit.of_le hsz
  have hmem_at : ∀ off < space, d.mem off = T.wordAt keys off := by
    intro off hoff
    have hfit_w : Fits w (T.wordAt keys off) := T.wordAt_fits hw₀ hw hfit_sz off
    simp only [d, mRaw, unpackData, Nat.zero_add, Nat.zero_le, true_and, hoff, ↓reduceDIte,
      Nat.sub_zero, Fin.val_castAdd, BitVec.toNat_ofFin]
    exact wordOfNat_val_of_lt hfit_w
  have hstored : T.StoredAt keys 0 d.mem := fun off hoff => by
    simpa only [Nat.zero_add] using hmem_at off (lt_of_lt_of_le hoff hsz)
  obtain ⟨y, he, hmem, _, _, hout⟩ :=
    lookupCode_execWithin (key := key) hw₀ hw (by simpa only [Nat.zero_add] using hfit_sz) hT
      hstored (by simp [d, unpackData, subroutineCode, encode])
      (by simp [d, unpackData, subroutineCode, encode])
  have harg : ∀ i, subroutineCode.input i = true → Fits w (encode 0 (.member key) i) := by
    intro i _
    dsimp only [encode]
    split_ifs
    · exact fits_zero w
    · exact hkey
    · exact fits_zero w
  obtain ⟨hrun, hpr⟩ := simExecWithin lookupCode Reg.regOut (encode 0 (.member key))
    (decode (.member key)) false harg mRaw he
  have hpack : packMem subroutineCode.input 0 space w y = mRaw := by
    funext c
    have hc : c.val < space := lt_of_lt_of_le c.isLt hle
    simp only [packMem, hc, ↓reduceDIte, Nat.zero_add, hmem, hmem_at c.val hc, mRaw]
  have hdec : (decode (.member key) y.regs).getD false = decide (key ∈ keySet keys) := by
    dsimp only [decode]
    rw [hout]
    by_cases hk : key ∈ keySet keys <;> simp [hk]
  rw [← hpad, staticStep, ProbeTree.run_padCells, ProbeTree.probes_padCells, hrun, hpack, hdec]
  exact ⟨rfl, hpr.trans (by rw [persCount_subroutineCode, mul_zero, add_zero])⟩

/-- Certified `CellProbe.StateTransitionImpl` for `staticScheme space T keys w` at
`s₀ = keySet keys`, with `space` cells of width `w`, `potential = 0`, and worst-case
`lookupTime = 41` cell probes per query. -/
noncomputable def staticImpl {w₀ w space : ℕ} {T : Table w₀} {keys : List (Fin (2 ^ w₀))}
    (hw₀ : 0 < w₀) (hw : 2 * w₀ ≤ w) (hsz : T.wordSize keys ≤ space) (hfit : Fits w space)
    (hT : T.SecondaryInjective keys) :
    Cslib.DataStructure.CellProbe.StateTransitionImpl
      (staticMemberSpec w) (staticScheme space T keys w) (keySet keys) :=
  Cslib.DataStructure.CellProbe.StateTransitionImpl.ofFn
    (rep := fun s m => s = keySet keys ∧ m = tableMem space T keys w)
    (charge := fun _ _ => lookupTime)
    (init_rep := ⟨rfl, rfl⟩)
    (step_exec := fun s m q ⟨hs, hm⟩ hv => by
      subst hs hm
      cases q with
      | member key =>
        obtain ⟨hrun, hpr⟩ := staticStep_run hw₀ hw hsz hfit hT hv
        refine ⟨by simp only [staticScheme]; rw [hrun],
          ⟨rfl, by simp only [staticScheme]; rw [hrun]⟩,
          by simpa only [staticScheme, Nat.add_zero] using hpr⟩)

/-- **Unconditional `w`-bit static cell-probe FKS dictionary (`O(n)` cells, `O(1)` worst-case
probes)** ([Yao1981], [Miltersen1999], §1.2; [FredmanKomlosSzemeredi1984]):
for any `n` and word width `w` with `Fits w (spaceBound n)`, there exists a **single fixed** query
algorithm `step : Query → ProbeTree (spaceBound n) w Bool` (independent of `w₀` and of the stored
key set) such that for **every** universe bit-width `w₀` (`0 < w₀`, `2 * w₀ ≤ w`) and every key
list `keys : List (Fin (2 ^ w₀))` with `keys.length ≤ n`, there exists a preprocessed cell memory
`init : Mem (spaceBound n) w` (`28 * n + 6` cells of width `w`) on which `P := ⟨init, step⟩`
admits a certified `CellProbe.StateTransitionImpl` at `s₀ = keySet keys` with zero potential and
at most `41` worst-case cell probes per membership query. -/
theorem exists_static_cellProbe {n w : ℕ} (hfit : Fits w (spaceBound n)) :
    ∃ step : Query → ProbeTree (spaceBound n) w Bool,
      ∀ {w₀ : ℕ}, 0 < w₀ → 2 * w₀ ≤ w →
        ∀ (keys : List (Fin (2 ^ w₀))), keys.length ≤ n →
          ∃ init : Mem (spaceBound n) w,
            let P : Scheme Query (fun _ => Bool) (spaceBound n) w := ⟨init, step⟩
            ∃ C : Cslib.DataStructure.CellProbe.StateTransitionImpl
                (staticMemberSpec w) P (keySet keys),
              C.initPotential = 0 ∧
              (∀ m, C.potential m = 0) ∧
              (∀ s q, C.charge s q = lookupTime) ∧
              ∀ (ops : List Query), (staticMemberSpec w).ValidHistory (keySet keys) ops →
                (P.runSeq ops).1 = ((staticMemberSpec w).run (keySet keys) ops).2 ∧
                P.seqProbes ops ≤ ops.length * lookupTime := by
  refine ⟨staticStep (spaceBound n) w, fun hw₀ hw keys hlen => ?_⟩
  obtain ⟨T, hvalid, _, hsz⟩ := exists_valid_table hw₀ keys
  have hsz' : T.wordSize keys ≤ spaceBound n :=
    hsz.trans (by dsimp only [spaceBound]; omega)
  let C₀ := staticImpl hw₀ hw hsz' hfit hvalid.secondaryInjective
  refine ⟨tableMem (spaceBound n) T keys w, C₀, rfl, fun _ => rfl, fun _ _ => rfl, ?_⟩
  intro ops hv
  obtain ⟨htr, _, hpr⟩ := C₀.runSeq_ofFn ops hv
  refine ⟨htr, (Nat.le_of_add_right_le hpr).trans ?_⟩
  change 0 + (staticMemberSpec w).totalCost (fun _ _ => lookupTime) (keySet keys) ops ≤ _
  simpa only [Nat.zero_add, List.map_const', List.sum_replicate, smul_eq_mul] using
    (DataStructure.StateTransitionSpec.totalCost_le_sum_map
      (fun _ _ => lookupTime) (fun _ => lookupTime) fun _ _ _ => le_rfl
      : (staticMemberSpec w).totalCost (fun _ _ => lookupTime) (keySet keys) ops ≤ _)

end Cslib.DataStructure.Dictionary.PerfectHashing.WordRAM
