/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.MaxFlow.ChainCover
public import CslibFrontier.Algorithms.WordRAM.HopcroftKarp
import CslibFrontier.Foundations.Data.List.Counting
import CslibFrontier.Foundations.Data.List.Finset
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.InputArray
import CslibFrontier.Computability.WordRAM.SymbolicExec.ListLoop
import CslibFrontier.Foundations.Data.List.RowMajor

/-!
# Dilworth minimum chain cover and maximum antichain on the word RAM

This file implements and proves `O(n^{5/2})` machine-level running-time bounds on the
standard-basis word RAM (`Basis.standard`) for Fulkerson's reduction of Dilworth's minimum chain
cover and maximum antichain to Hopcroft–Karp maximum bipartite matching:

* Given an `n × n` strict poset comparability matrix (`PosetInstance`, specialized to finite
  partial orders via `PosetInstance.ofEnum`), `chainLabelsProgram` and `maxAntichainProgram`
  build exact CSR neighbour lists in `O(n²)` instructions (`matrixSetupCode true`), run
  Hopcroft–Karp in `O(n^{5/2})` instructions (`coreCode` / `core_exec`), and then either merge
  chain labels in `O(n²)` instructions (`chainLabels_eq_foldl_rowMate`) or scan the König
  uncovered antichain in `O(n)` instructions (`foldl_uncoveredStep`), matching `minChainCover`.

## Main definitions

* `Cslib.Algorithms.WordRAM.ChainCover.PosetInstance`,
  `Cslib.Algorithms.WordRAM.ChainCover.PosetInstance.ofEnum`,
  `Cslib.Algorithms.WordRAM.ChainCover.PosetInstance.encode`,
  `Cslib.Algorithms.WordRAM.ChainCover.PosetInstance.chainLabelsList`,
  `Cslib.Algorithms.WordRAM.ChainCover.PosetInstance.antichainList`,
  `Cslib.Algorithms.WordRAM.ChainCover.PosetInstance.wordBound`: poset comparability problem
  instance, row-major encoding, outputs, and word-width envelope.
* `Cslib.Algorithms.WordRAM.ChainCover.chainLabelsProgram`,
  `Cslib.Algorithms.WordRAM.ChainCover.maxAntichainProgram`: `O(n^{5/2})` word-RAM programs.
* `Cslib.Algorithms.WordRAM.ChainCover.chainCoverTime`: instruction bound.

## Main results

* `Cslib.Algorithms.WordRAM.ChainCover.executesList_chainLabels`,
  `Cslib.Algorithms.WordRAM.ChainCover.computesListInTime_chainLabels`,
  `Cslib.Algorithms.WordRAM.ChainCover.executesList_maxAntichain`,
  `Cslib.Algorithms.WordRAM.ChainCover.computesListInTime_maxAntichain`: `O(n^{5/2})` minimum
  chain cover and maximum antichain endpoints.

## References

* [D. R. Fulkerson, *Note on Dilworth's decomposition theorem for partially ordered
  sets*][Fulkerson1956]
* [J. E. Hopcroft and R. M. Karp, *An n^{5/2} Algorithm for Maximum Matchings in Bipartite
  Graphs*][HopcroftKarp1973]
* [A. Schrijver, *A Course in Combinatorial Optimization*][Schrijver2017], Section 7.3
-/

public section

namespace Cslib.Algorithms.WordRAM.ChainCover

open Cslib.WordRAM
open Cslib.Algorithms.Lean
open Cslib.Algorithms.Lean.MaxFlow
open Cslib.Algorithms.WordRAM.HopcroftKarp
open Cslib.Algorithms.WordRAM.HopcroftKarp.Reg

/-! ## Poset instances and encodings -/

/-- An `n`-element strict comparability relation `lt : Fin n × Fin n → Bool` for computing a
Dilworth minimum chain cover and maximum antichain on the word RAM. -/
structure PosetInstance where
  /-- Number of elements of the poset. -/
  n : ℕ
  /-- Strict comparability indicator `lt (i, j) = true` when element `i` is strictly below `j`. -/
  lt : Fin n × Fin n → Bool

namespace PosetInstance

/-- Construct a `PosetInstance` from an enumerated poset `e : Fin n ≃ α`. -/
@[expose] def ofEnum {α : Type*} {n : ℕ} [LT α] [DecidableLT α] (e : Fin n ≃ α) :
    PosetInstance where
  n := n
  lt := enumLtGraph e

/-- Underlying `n × n` dense bipartite instance on `inst.lt`. -/
@[expose] def toDense (inst : PosetInstance) : DenseInstance where
  m := inst.n
  r := inst.n
  graph := inst.lt

/-- Row-major word encoding `n :: matrixWords` (`1 + n * n` words). -/
@[expose] def encode (inst : PosetInstance) : List ℕ :=
  inst.n :: (List.finRange inst.n).flatMap fun u =>
    (List.finRange inst.n).map fun v => if inst.lt (u, v) then 1 else 0

/-- Chain label list `[c₀, …, c_{n - 1}]` computed by Fulkerson's reduction on `inst.lt`. -/
@[expose] def chainLabelsList (inst : PosetInstance) : List ℕ :=
  let hk := hopcroftKarpDense inst.lt
  let lab := chainLabels hk.matching (List.finRange inst.n ×ˢ List.finRange inst.n)
    (Vector.ofFn id)
  (List.finRange inst.n).map fun i => (vget lab i).val

/-- Sorted index list of the König uncovered antichain of `inst.lt`. -/
@[expose] def antichainList (inst : PosetInstance) : List ℕ :=
  let hk := hopcroftKarpDense inst.lt
  ((List.finRange inst.n).filter fun i => decide (i ∈ hk.cover.uncovered)).map Fin.val

/-- Sufficient word-value envelope for `O(n^{5/2})` chain cover and antichain computation. -/
@[expose] def wordBound (inst : PosetInstance) : ℕ :=
  2 * inst.n * inst.n + 16 * inst.n + 16

theorem chainLabelsList_ofEnum {α : Type*} {n : ℕ} [LT α] [DecidableLT α] (e : Fin n ≃ α) :
    (ofEnum e).chainLabelsList =
      (List.finRange n).map fun i => (vget (minChainCover e).labels i).val := rfl

theorem antichainList_ofEnum {α : Type*} {n : ℕ} [LT α] [DecidableLT α] (e : Fin n ≃ α) :
    (ofEnum e).antichainList =
      ((List.finRange n).filter fun i => decide (i ∈ (minChainCover e).antichain)).map Fin.val := by
  have hanti : (minChainCover e).antichain =
      (hopcroftKarpDense (enumLtGraph e)).cover.uncovered := by
    simp [minChainCover, foldl_uncoveredStep]
  dsimp only [antichainList, ofEnum]
  congr 1
  exact List.filter_congr fun _ _ => decide_eq_decide.mpr (by rw [hanti])

theorem length_antichainList_ofEnum {α : Type*} {n : ℕ} [LT α] [DecidableLT α] (e : Fin n ≃ α) :
    (ofEnum e).antichainList.length = (minChainCover e).antichain.card := by
  rw [antichainList_ofEnum, List.length_map]
  exact ((List.nodup_finRange n).filter _).length_eq_card_of_mem_iff fun i => by simp

theorem encode_length (inst : PosetInstance) :
    inst.encode.length = 1 + inst.n * inst.n := by
  rw [encode, List.length_cons,
    List.length_flatMap_of_forall_length_eq (k := inst.n) (fun _ _ => by simp),
    List.length_finRange, Nat.add_comm]

private theorem init_mem_n {reg : ℕ} (inst : PosetInstance) :
    (Data.init inst.encode : Data reg).mem 1 = inst.n := rfl

private theorem init_mem_entry {reg : ℕ} (inst : PosetInstance) (u v : Fin inst.n) :
    (Data.init inst.encode : Data reg).mem (2 + (u.val * inst.n + v.val)) =
      if inst.lt (u, v) then 1 else 0 := by
  change (Data.init ([inst.n] ++ (List.finRange inst.n).flatMap fun u' =>
    (List.finRange inst.n).map fun v' => if inst.lt (u', v') then 1 else 0) : Data reg).mem
      ([inst.n].length + 1 + (u.val * inst.n + v.val)) = _
  exact Data.init_mem_flatMap_finRange [inst.n] (fun u' v' => if inst.lt (u', v') then 1 else 0)
    u v

theorem inputFits_encode {w : ℕ} (inst : PosetInstance) (hw : Fits w inst.wordBound) :
    InputFits w inst.encode := by
  have hw' : Fits w (2 * (inst.n * inst.n) + 16 * inst.n + 16) := by
    simpa only [wordBound, Nat.mul_assoc] using hw
  rw [PosetInstance.encode, ← List.singleton_append]
  exact InputFits.flatMap_finRange [inst.n] (fun u v => if inst.lt (u, v) then 1 else 0)
    (by simp only [List.length_singleton]; fits)
    (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; fits)
    (fun _ _ => by split_ifs <;> fits)

end PosetInstance

/-! ## Scratch register aliases and Fulkerson core -/

private abbrev qHead : Fin 34 := ⟨22, by decide⟩
private abbrev qTail : Fin 34 := ⟨23, by decide⟩
private abbrev idx : Fin 34 := ⟨28, by decide⟩
private abbrev addr : Fin 34 := ⟨30, by decide⟩
private abbrev val : Fin 34 := ⟨31, by decide⟩
private abbrev val2 : Fin 34 := ⟨32, by decide⟩
private abbrev tmp : Fin 34 := ⟨33, by decide⟩

private def encodeOptFin {m : ℕ} : Option (Fin m) → ℕ
  | some u => u.val
  | none => m

private def posetCoreCode : Code .standard 34 :=
  .seq (matrixSetupCode true) coreCode

private def scatterRowMateBody : Code .standard 34 := ram[
  addr ← bColMateReg + idx; val ← *addr;
  if val < rm then [ addr ← bMLReg + val; *addr ← idx ] else [ tmp ← zero ];
  idx ← idx + one ]

private def scatterRowMateCode : Code .standard 34 :=
  .seq (Cslib.WordRAM.fillConst bMLReg rm rm one idx addr)
    (.seq (ram[ idx ← #0 ]) (.loop (.lt idx rm) scatterRowMateBody))

private def initLabelsBody : Code .standard 34 := ram[
  addr ← outBase + one; addr ← addr + idx; *addr ← idx;
  idx ← idx + one ]

private def initLabelsCode : Code .standard 34 :=
  .seq (ram[ addr ← outBase; *addr ← rm; idx ← #0 ])
    (.loop (.lt idx rm) initLabelsBody)

private def mergeInnerBody : Code .standard 34 := ram[
  addr ← outBase + one; addr ← addr + idx; tmp ← *addr;
  if tmp = val2 then [ *addr ← val ] else [ tmp ← zero ];
  idx ← idx + one ]

private def mergeBranchTrue : Code .standard 34 :=
  .seq (ram[ addr ← outBase + one; addr ← addr + qHead; val ← *addr;
             addr ← outBase + one; addr ← addr + qTail; val2 ← *addr;
             idx ← #0 ])
    (.loop (.lt idx rm) mergeInnerBody)

private def mergeOuterBody : Code .standard 34 :=
  .seq (ram[ addr ← bMLReg + qHead; qTail ← *addr ])
    (.seq (.branch (.lt qTail rm) mergeBranchTrue (ram[ tmp ← zero ]))
      (ram[ qHead ← qHead + one ]))

private def mergeLabelsCode : Code .standard 34 :=
  .seq (ram[ qHead ← #0 ]) (.loop (.lt qHead rm) mergeOuterBody)

private def chainLabelsTail : Code .standard 34 :=
  .seq scatterRowMateCode (.seq initLabelsCode mergeLabelsCode)

private def maxAntichainBody : Code .standard 34 := ram[
  addr ← bDistReg + idx; val ← *addr;
  if zero < val then [
    addr ← bColMateReg + idx; val2 ← *addr;
    if val2 < rm then [
      addr ← bDistReg + val2; tmp ← *addr
    ] else [
      tmp ← zero
    ];
    if tmp = zero then [
      addr ← outBase + one; addr ← addr + acc; *addr ← idx;
      acc ← acc + one
    ] else [ tmp ← zero ]
  ] else [ tmp ← zero ];
  idx ← idx + one ]

private def maxAntichainTail : Code .standard 34 :=
  .seq (ram[ acc ← #0; idx ← #0 ])
    (.seq (.loop (.lt idx rm) maxAntichainBody)
      (ram[ addr ← outBase; *addr ← acc ]))

/-- Standard-basis word-RAM program computing `inst.chainLabelsList` (`ExecutesList`) in
`O(n^{5/2})` instructions via Fulkerson's bipartite matching reduction. -/
def chainLabelsProgram : Program .standard 34 :=
  (posetCoreCode.seq chainLabelsTail).program outBase

/-- Standard-basis word-RAM program computing the König uncovered maximum antichain
`inst.antichainList` (`ExecutesList`) in `O(n^{5/2})` instructions. -/
def maxAntichainProgram : Program .standard 34 :=
  (posetCoreCode.seq maxAntichainTail).program outBase

/-- Instruction bound `O(n^{5/2})` for `chainLabelsProgram` and `maxAntichainProgram`. -/
@[expose] def chainCoverTime (n : ℕ) : ℕ :=
  (2 * Nat.sqrt n + 1) * (112 * n * n + 147 * n + 48) +
    19 * n * n + 48 * n + 62

private def rowMateOf {n : ℕ} (mate : Vector (Option (Fin n)) n) (i : Fin n) : Option (Fin n) :=
  (List.finRange n).find? fun j => decide (vget mate j = some i)

private theorem rowMateOf_eq_some_iff {n : ℕ} {G : Fin n × Fin n → Bool}
    {mate : Vector (Option (Fin n)) n} (hM : IsMatching G (mateMatching mate))
    (i j : Fin n) : rowMateOf mate i = some j ↔ (i, j) ∈ mateMatching mate := by
  unfold rowMateOf
  refine ⟨fun hf => ?_, fun hm => ?_⟩
  · exact mem_mateMatching.mpr (by simpa using List.find?_some hf)
  · have hvj : vget mate j = some i := mem_mateMatching.mp hm
    cases hf : ((List.finRange n).find? fun j' => decide (vget mate j' = some i)) with
    | none =>
      have hfalse := (List.find?_eq_none.mp hf) j (List.mem_finRange j)
      simp [hvj] at hfalse
    | some j₁ =>
      have hvj₁ : vget mate j₁ = some i := by simpa using List.find?_some hf
      exact congrArg some (hM.2.1 i j₁ j (mem_mateMatching.mpr hvj₁) hm)

private abbrev posetSparse (inst : PosetInstance) : SparseInstance :=
  { m := inst.n, r := inst.n, adj := exactBipAdj inst.lt }

private abbrev posetLoopRes (inst : PosetInstance) :=
  hkLoop (posetSparse inst).graph (posetSparse inst).adj (inst.n + 1) 0
    (Vector.replicate inst.n none)


private theorem exec_posetCoreCode {w : ℕ} (inst : PosetInstance) (hw : Fits w inst.wordBound) :
    ∃ y, ExecWithin w posetCoreCode (Data.init inst.encode) y
        ((2 * Nat.sqrt inst.n + 1) * (112 * inst.n * inst.n + 147 * inst.n + 48) +
          9 * inst.n * inst.n + 13 * inst.n + 39) ∧
      BaseRegs (posetSparse inst) (2 + inst.n * inst.n) y ∧
      (∀ v : Fin inst.n,
        y.mem ((2 + inst.n * inst.n) + inst.n + 1 + (posetSparse inst).numEdges + v.val) =
          encodeOptFin (vget (posetLoopRes inst).mate v)) ∧
      (∀ u : Fin inst.n,
        y.mem ((2 + inst.n * inst.n) + inst.n + 1 + (posetSparse inst).numEdges +
            inst.n + inst.n + u.val) =
          match vget (posetLoopRes inst).dist u with | none => 0 | some j => j + 1) := by
  have hw' : Fits w (2 * (inst.n * inst.n) + 16 * inst.n + 16) := by
    simpa only [PosetInstance.wordBound, Nat.mul_assoc] using hw
  have hfit_all : Fits w ((2 + inst.n * inst.n) + 7 * inst.n + 6 * inst.n +
      inst.n * inst.n + 8) := by fits
  obtain ⟨y₁, he_setup, _, hb₁, hcsr₁⟩ :=
    exec_matrixSetupCode (w := w) (m := inst.n) (r := inst.n) true (fun _ => rfl) inst.lt
      inst.encode (inst.inputFits_encode hw) inst.init_mem_n (fun h => by cases h)
      (fun u v => inst.init_mem_entry u v) (by simp only [↓reduceIte]; fits)
  have hE_le : (posetSparse inst).numEdges ≤ inst.n * inst.n := inst.toDense.numEdges_toSparse_le
  have hnu_le : (posetSparse inst).maxMatchingCard ≤ inst.n := by
    simpa using (posetSparse inst).maxMatchingCard_le_min
  have hsqrt_le : Nat.sqrt (posetSparse inst).maxMatchingCard ≤ Nat.sqrt inst.n :=
    Nat.sqrt_le_sqrt hnu_le
  have hfit_core : Fits w ((2 + inst.n * inst.n) + 7 * (posetSparse inst).m +
      5 * (posetSparse inst).r + (posetSparse inst).numEdges + 8) := by
    change Fits w ((2 + inst.n * inst.n) + 7 * inst.n + 5 * inst.n +
      (posetSparse inst).numEdges + 8)
    fits
  obtain ⟨y, he_core, hby, _, hmate_y, hdist_y, _⟩ :=
    core_exec (posetSparse inst) y₁ hb₁ hcsr₁ hfit_core
  have hcore_le : coreTime inst.n inst.n (posetSparse inst).numEdges
      (posetSparse inst).maxMatchingCard ≤
      (2 * Nat.sqrt inst.n + 1) *
        (112 * inst.n * inst.n + 147 * inst.n + 48) + 5 * inst.n + 6 := by
    unfold coreTime
    refine Nat.add_le_add_right (Nat.add_le_add_right ?_ _) _
    calc (2 * Nat.sqrt (posetSparse inst).maxMatchingCard + 1) *
          (100 * inst.n + 47 * inst.n + 112 * (posetSparse inst).numEdges + 48)
        ≤ (2 * Nat.sqrt inst.n + 1) *
            (100 * inst.n + 47 * inst.n + 112 * (posetSparse inst).numEdges + 48) :=
          Nat.mul_le_mul_right _ (by omega)
      _ ≤ (2 * Nat.sqrt inst.n + 1) *
            (112 * inst.n * inst.n + 147 * inst.n + 48) :=
          Nat.mul_le_mul_left _ (by nlinarith)
  refine ⟨y, (he_setup.seq he_core).mono ?_, hby,
    fun v => by
      have hv := hmate_y v
      cases h : vget (posetLoopRes inst).mate v <;> simpa [h, encodeOptFin] using hv,
    fun u => by
      have hu := hdist_y u
      cases h : vget (posetLoopRes inst).dist u <;> simpa [h] using hu⟩
  change 9 * inst.n * inst.n + 8 * inst.n + 33 +
      coreTime inst.n inst.n (posetSparse inst).numEdges
        (posetSparse inst).maxMatchingCard ≤ _
  omega

private theorem exec_scatterRowMateCode {w bOff : ℕ} (inst : PosetInstance)
    (mate : Vector (Option (Fin inst.n)) inst.n)
    (hM : IsMatching (posetSparse inst).graph (mateMatching mate))
    (x : Data 34) (hb : BaseRegs (posetSparse inst) bOff x)
    (hmate : ∀ v : Fin inst.n,
      x.mem (bOff + inst.n + 1 + (posetSparse inst).numEdges + v.val) =
        encodeOptFin (vget mate v))
    (hfit : Fits w (bOff + 7 * inst.n + 6 * inst.n + (posetSparse inst).numEdges + 8)) :
    ∃ y, ExecWithin w scatterRowMateCode x y (13 * inst.n + 9) ∧
      ∀ i : Fin inst.n,
        y.mem (bOff + inst.n + 1 + (posetSparse inst).numEdges + inst.n + i.val) =
          encodeOptFin (rowMateOf mate i) := by
  obtain ⟨bCol, hbCol⟩ : ∃ b, bOff + inst.n + 1 + (posetSparse inst).numEdges = b := ⟨_, rfl⟩
  simp only [hbCol] at hmate ⊢
  have hrmR : x.regs rm = inst.n := hb.hrm
  have hone : x.regs one = 1 := hb.hone
  have hzero : x.regs zero = 0 := hb.hzero
  have hcolR : x.regs bColMateReg = bCol := hbCol ▸ hb.hbColMate
  have hmlR : x.regs bMLReg = bCol + inst.n := hbCol ▸ hb.hbML
  -- Fill the row-mate block with the sentinel `n`.
  have hfill : ∃ y, ExecWithin w (Cslib.WordRAM.fillConst bMLReg rm rm one idx addr) x y
      (5 * inst.n + 3) ∧ y.mem = fill x.mem (bCol + inst.n) inst.n inst.n := by
    obtain ⟨y, he, -, -, hmem⟩ := Cslib.WordRAM.fillConst_exec (w := w)
      (base := bMLReg) (len := rm) (val := rm) (one := one) (idx := idx) (addr := addr)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) hone (by rw [hmlR, hrmR]; fits) (by rw [hrmR]; fits)
    exact ⟨y, hrmR ▸ he.within, by rw [hmem, hmlR, hrmR]⟩
  wram_exec * [scatterRowMateCode]
  wram_call hfill framed with v₁ m₁ rfl
  wram_exec *
  -- Scatter: the column `j` matched to the row `i` is stored at `bML + i`.
  wram_fold (fun rest z => z.regs idx + rest.length = inst.n ∧
      (∀ j i : Fin inst.n, j.val < z.regs idx → vget mate j = some i →
        z.mem (bCol + inst.n + i) = j) ∧
      (∀ i : Fin inst.n, (∀ j : Fin inst.n, j.val < z.regs idx → vget mate j ≠ some i) →
        z.mem (bCol + inst.n + i) = inst.n) ∧
      ∀ a < bCol + inst.n, z.mem a = x.mem a)
    over (List.replicate inst.n ()) cost (fun _ => 6)
  case init =>
    refine ⟨by simp, fun _ _ hj => absurd hj (by wram_simp), fun i _ => ?_, fun a ha => ?_⟩ <;>
      wram_simp
    exacts [fill_of_owns ⟨Nat.le_add_right _ _, Nat.add_lt_add_left i.isLt _⟩,
      fill_of_not_owns fun h => by simp only [Block.Owns] at h; omega]
  case exit => rintro v m ⟨hk, -⟩; rw [hrmR]; omega
  case step =>
    rintro _ as v m ⟨hk, hsome, hnone, hfr⟩
    have hlt : v idx < inst.n := by omega
    have hcm : m (bCol + v idx) = encodeOptFin (vget mate ⟨v idx, hlt⟩) := by
      rw [hfr _ (by omega)]
      exact hmate ⟨v idx, hlt⟩
    refine ⟨by rw [hrmR]; omega, ?_⟩
    cases hmj : vget mate ⟨v idx, hlt⟩ with
    | none =>
      rw [hmj, encodeOptFin] at hcm
      wram_exec * [scatterRowMateBody, hcolR, hrmR, hzero, hone, hcm]
      refine ⟨by wram_simp; omega, fun j i hj hm => ?_, fun i hall => ?_, fun a ha => ?_⟩
      · wram_simp at hj ⊢
        have hj' : j.val ≠ v idx := fun h => by
          rw [show j = ⟨v idx, hlt⟩ from Fin.ext h, hmj] at hm
          cases hm
        exact hsome j i (by omega) hm
      · wram_simp at hall ⊢
        exact hnone i fun j hj => hall j (by omega)
      · wram_simp
        exact hfr a ha
    | some i₀ =>
      rw [hmj, encodeOptFin] at hcm
      wram_exec * [scatterRowMateBody, hcolR, hmlR, hrmR, hone, hcm, i₀.isLt]
      refine ⟨by wram_simp; omega, fun j i hj hm => ?_, fun i hall => ?_,
        fun a ha => by wram_simp; exact hfr a ha⟩
      · wram_simp at hj
        by_cases hjj : j.val = v idx
        · obtain rfl : j = ⟨v idx, hlt⟩ := Fin.ext hjj
          obtain rfl : i = i₀ := Option.some_inj.mp (hm.symm.trans hmj)
          wram_simp
        · have hii : i.val ≠ i₀.val := fun h => hjj <| congrArg Fin.val <|
            hM.2.1 i j _ (mem_mateMatching.mpr hm) (mem_mateMatching.mpr (Fin.ext h ▸ hmj))
          wram_simp
          exact hsome j i (by omega) hm
      · wram_simp at hall
        have hii : i.val ≠ i₀.val := fun h => hall ⟨v idx, hlt⟩ (by simp) (Fin.ext h ▸ hmj)
        wram_simp
        exact hnone i fun j hj => hall j (by omega)
  case post =>
    rintro v m ⟨hk, hsome, hnone, -⟩
    refine ⟨by simp only [List.map_replicate, List.sum_replicate, smul_eq_mul]; omega, fun i => ?_⟩
    cases hrm_i : rowMateOf mate i with
    | some j =>
      exact hsome j i (by omega) (mem_mateMatching.mp ((rowMateOf_eq_some_iff hM i j).mp hrm_i))
    | none =>
      refine hnone i fun j _ hm => ?_
      have := (rowMateOf_eq_some_iff hM i j).mpr (mem_mateMatching.mpr hm)
      rw [hrm_i] at this
      cases this

/-- Hopcroft–Karp on the dense matrix `inst.lt` is Hopcroft–Karp on its exact CSR instance. -/
private theorem hopcroftKarpDense_lt (inst : PosetInstance) :
    hopcroftKarpDense inst.lt = hopcroftKarp (posetSparse inst).graph (posetSparse inst).adj := by
  change hopcroftKarpDense inst.lt = hopcroftKarp (posetSparse inst).graph (exactBipAdj inst.lt)
  rw [← hopcroftKarp_exactBipAdj inst.lt,
    show (posetSparse inst).graph = inst.lt from inst.toDense.toSparse_graph]

/-- Chain labels after merging along the matched pairs `(i, rowMate i)` of the first `k` rows. -/
private def mergedLabels {n : ℕ} (rowMate : Fin n → Option (Fin n)) (k : ℕ) :
    Vector (Fin n) n :=
  ((List.finRange n).take k).foldl
    (fun lab i => match rowMate i with | some j => mergeChains lab (i, j) | none => lab)
    (Vector.ofFn id)

private theorem mergedLabels_succ {n : ℕ} (rowMate : Fin n → Option (Fin n)) {k : ℕ}
    (hk : k < n) :
    mergedLabels rowMate (k + 1) = match rowMate ⟨k, hk⟩ with
      | some j => mergeChains (mergedLabels rowMate k) (⟨k, hk⟩, j)
      | none => mergedLabels rowMate k := by
  rw [mergedLabels, List.take_succ_finRange hk, List.foldl_append, List.foldl_cons,
    List.foldl_nil, ← mergedLabels]

/-- The inner loop of `mergeOuterBody` relabels as `new` every label `old` among the `n` labels
stored after `b`. -/
private theorem exec_mergeInner {w b n old new : ℕ} (x : Data 34) (hb : x.regs outBase = b)
    (hone : x.regs one = 1) (hzero : x.regs zero = 0) (hn : x.regs rm = n)
    (hidx : x.regs idx = 0) (hnew : x.regs val = new) (hold : x.regs val2 = old)
    (hfit : Fits w (b + 1 + n)) :
    ∃ y, ExecWithin w (.loop (.lt idx rm) mergeInnerBody) x y (n * 9 + 2) ∧
      ∀ a, y.mem a = if b + 1 ≤ a ∧ a < b + 1 + n ∧ x.mem a = old then new else x.mem a := by
  wram_fold (fun rest y => y.regs idx + rest.length = n ∧ ∀ a,
      y.mem a = if b + 1 ≤ a ∧ a < b + 1 + y.regs idx ∧ x.mem a = old then new else x.mem a)
    over (List.replicate n ()) cost (fun _ => 7)
  case init => exact ⟨by simp [hidx], fun a => (ite_eq_right (by omega)).symm⟩
  case exit => rintro v m ⟨hk, -⟩; rw [hn]; omega
  case step =>
    rintro _ as v m ⟨hk, hm⟩
    have hcur : m (b + 1 + v idx) = x.mem (b + 1 + v idx) := by
      rw [hm]; exact ite_eq_right (by omega)
    refine ⟨by rw [hn]; omega, ?_⟩
    wram_exec * [mergeInnerBody, hb, hone, hzero, hnew, hold, hcur]
    all_goals
      refine ⟨by wram_simp; omega, fun a => ?_⟩
      by_cases ha : a = b + 1 + v idx
      · subst ha; wram_simp [hcur]; split_ifs <;> omega
      · wram_simp [hm]; split_ifs <;> omega
  case post =>
    rintro v m ⟨hk, hm⟩
    exact ⟨by simp, fun a => by rw [hm, hk]⟩

/-- `initLabelsCode` stores the length `n` at `b`, followed by the identity labels
`0, …, n - 1`. -/
private theorem exec_initLabelsCode {w b n : ℕ} (x : Data 34) (hb : x.regs outBase = b)
    (hone : x.regs one = 1) (hn : x.regs rm = n) (hfit : Fits w (b + 1 + n)) :
    ∃ y, ExecWithin w initLabelsCode x y (n * 6 + 5) ∧ y.mem b = n ∧
      (∀ k < n, y.mem (b + 1 + k) = k) ∧ ∀ a < b, y.mem a = x.mem a := by
  wram_exec * [initLabelsCode, hb, hn]
  wram_fold (fun rest y => y.regs idx + rest.length = n ∧
      (∀ k < y.regs idx, y.mem (b + 1 + k) = k) ∧
      ∀ a, ¬(b + 1 ≤ a ∧ a < b + 1 + y.regs idx) → y.mem a = Function.update x.mem b n a)
    over (List.replicate n ()) cost (fun _ => 4)
  case init => exact ⟨by simp, fun _ hk => absurd hk (by wram_simp), fun a _ => by
    simp only [Data.write_mem, Data.set_mem]⟩
  case exit => rintro v m ⟨hk, -⟩; rw [hn]; omega
  case step =>
    rintro _ as v m ⟨hk, hpre, hfr⟩
    refine ⟨by rw [hn]; omega, ?_⟩
    wram_exec * [initLabelsBody, hb, hone]
    exact ⟨by wram_simp; omega, prefix_write_step (e := id) hpre hfr (by
      simp only [Data.write_mem, Data.set_mem, Data.havoc_mem, id])⟩
  case post =>
    rintro v m ⟨hk, hpre, hfr⟩
    refine ⟨by simp, by rw [hfr _ (by omega), Function.update_self], hk ▸ hpre,
      fun a ha => by rw [hfr _ (by omega), Function.update_of_ne (by omega)]⟩

private theorem exec_chainLabelsTail {w : ℕ} (inst : PosetInstance)
    (hw : Fits w inst.wordBound) (y : Data 34)
    (hby : BaseRegs (posetSparse inst) (2 + inst.n * inst.n) y)
    (hmate_y : ∀ v : Fin inst.n,
      y.mem ((2 + inst.n * inst.n) + inst.n + 1 + (posetSparse inst).numEdges + v.val) =
        encodeOptFin (vget (posetLoopRes inst).mate v)) :
    ∃ z, ExecWithin w chainLabelsTail y z (9 * inst.n * inst.n + 35 * inst.n + 17) ∧
      outputList z.mem (z.regs outBase) = inst.chainLabelsList ∧
      Fits w (z.regs outBase + inst.chainLabelsList.length) := by
  have hw' : Fits w (2 * (inst.n * inst.n) + 16 * inst.n + 16) := by
    simpa only [PosetInstance.wordBound, Nat.mul_assoc] using hw
  have hE_le : (posetSparse inst).numEdges ≤ inst.n * inst.n := inst.toDense.numEdges_toSparse_le
  have hfit_all : Fits w ((2 + inst.n * inst.n) + 7 * inst.n + 6 * inst.n +
      (posetSparse inst).numEdges + 8) := by fits
  have hM : IsMatching (posetSparse inst).graph (mateMatching (posetLoopRes inst).mate) := by
    have hc := (hopcroftKarp_correct (posetSparse inst).bipAdjValid_graph).1.1
    rwa [hopcroftKarp_matching_eq_mateMatching] at hc
  -- Name the row-mate and output blocks.
  obtain ⟨rowMate, hrowMate⟩ : ∃ f, f = rowMateOf (posetLoopRes inst).mate := ⟨_, rfl⟩
  obtain ⟨bML, hbML⟩ :
      ∃ b, (2 + inst.n * inst.n) + inst.n + 1 + (posetSparse inst).numEdges + inst.n = b :=
    ⟨_, rfl⟩
  obtain ⟨bOut, hbOut⟩ : ∃ b, (2 + inst.n * inst.n) + inst.n + 1 + (posetSparse inst).numEdges +
      4 * inst.n + 6 * inst.n + 6 = b := ⟨_, rfl⟩
  have hml_out : bML + inst.n ≤ bOut := by omega
  have hfit_out : Fits w (bOut + 1 + inst.n) := by fits
  have hrmR : y.regs rm = inst.n := hby.hrm
  have hone : y.regs one = 1 := hby.hone
  have hzero : y.regs zero = 0 := hby.hzero
  have hmlR : y.regs bMLReg = bML := hbML ▸ hby.hbML
  have houtR : y.regs outBase = bOut := hbOut ▸ hby.houtBase
  wram_exec * [chainLabelsTail]
  wram_call (exec_scatterRowMateCode inst (posetLoopRes inst).mate hM y hby hmate_y hfit_all)
    framed with v₁ m₁ hrow
  rw [hbML, ← hrowMate] at hrow
  wram_exec *
  wram_call (exec_initLabelsCode (b := bOut) (n := inst.n) _ ..) framed with v₂ m₂ ⟨hhd, hid, hfr⟩
  wram_exec * [mergeLabelsCode]
  -- Merge the chains along the matched pairs, one row at a time.
  wram_fold (fun rest z => z.regs qHead + rest.length = inst.n ∧ z.mem bOut = inst.n ∧
      (∀ i : Fin inst.n, z.mem (bML + i) = encodeOptFin (rowMate i)) ∧
      ∀ t : Fin inst.n, z.mem (bOut + 1 + t) = (vget (mergedLabels rowMate (z.regs qHead)) t).val)
    over (List.replicate inst.n ()) cost (fun _ => 9 * inst.n + 14)
  case init =>
    refine ⟨by simp, ?_, fun i => ?_, fun t => ?_⟩
    · wram_simp [hhd]
    · wram_simp [hfr (bML + i) (by omega), hrow]
    · wram_simp [hid t t.isLt]; simp [mergedLabels, vget]
  case exit => rintro v m ⟨hk, -⟩; rw [hrmR]; omega
  case step =>
    rintro _ as v m ⟨hk, hhd, hrowm, hlab⟩
    have hlt : v qHead < inst.n := by omega
    have hsucc := mergedLabels_succ rowMate hlt
    have hrd : m (bML + v qHead) = encodeOptFin (rowMate ⟨v qHead, hlt⟩) := hrowm ⟨_, hlt⟩
    refine ⟨by rw [hrmR]; omega, ?_⟩
    cases hr : rowMate ⟨v qHead, hlt⟩ with
    | none =>
      simp only [hr, encodeOptFin] at hrd hsucc
      wram_exec * [mergeOuterBody, hmlR, hrd, hrmR, hzero, hone]
      exact ⟨by wram_simp; omega, by wram_simp [hhd], fun i => by wram_simp [hrowm],
        fun t => by wram_simp [hsucc, hlab]⟩
    | some j =>
      simp only [hr, encodeOptFin] at hrd hsucc
      have hnew : m (bOut + 1 + v qHead) =
          (vget (mergedLabels rowMate (v qHead)) ⟨v qHead, hlt⟩).val := hlab ⟨_, hlt⟩
      have hold : m (bOut + 1 + j) = (vget (mergedLabels rowMate (v qHead)) j).val := hlab j
      wram_exec * [mergeOuterBody, mergeBranchTrue, hmlR, hrd, hrmR, houtR, hone, j.isLt,
        hnew, hold]
      wram_call (exec_mergeInner (b := bOut) (n := inst.n)
        (old := (vget (mergedLabels rowMate (v qHead)) j).val)
        (new := (vget (mergedLabels rowMate (v qHead)) ⟨v qHead, hlt⟩).val) _ ..)
        framed with v₂ m₂ hm₂
      wram_exec * [hone]
      refine ⟨by wram_simp; omega, ?_, fun i => ?_, fun t => ?_⟩
      · wram_simp [hm₂, hhd]
        exact ite_eq_right (by omega)
      · wram_simp [hm₂]
        rw [ite_eq_right (by omega), hrowm]
      · wram_simp [hm₂, hsucc, hlab t, vget_mergeChains, mergeLabel]
        simp [t.isLt, apply_ite Fin.val, Fin.val_inj]
  case post =>
    rintro v m ⟨hk, hhd, -, hlab⟩
    rw [hk] at hlab
    have hlab_full : mergedLabels rowMate inst.n =
        chainLabels (hopcroftKarpDense inst.lt).matching
          (List.finRange inst.n ×ˢ List.finRange inst.n) (Vector.ofFn id) := by
      rw [mergedLabels, List.take_of_length_le (by simp), hopcroftKarpDense_lt,
        hopcroftKarp_matching_eq_mateMatching,
        chainLabels_eq_foldl_rowMate _ (rowMateOf_eq_some_iff hM), hrowMate]
      rfl
    have hcl_len : inst.chainLabelsList.length = inst.n := by
      simp [PosetInstance.chainLabelsList]
    refine ⟨?_, ?_, ?_⟩
    · simp only [List.map_replicate, List.sum_replicate, smul_eq_mul]
      nlinarith
    · wram_simp [houtR]
      rw [outputList_eq_iff, hcl_len]
      refine ⟨hhd, fun i => ?_⟩
      have hi_lt : i.val < inst.n := i.isLt.trans_eq hcl_len
      change m (bOut + 1 + i.val) = inst.chainLabelsList[i.val]'i.isLt
      rw [hlab ⟨i.val, hi_lt⟩, hlab_full]
      simp [PosetInstance.chainLabelsList]
    · wram_simp [houtR, hcl_len]
      fits

private theorem exec_maxAntichainTail {w : ℕ} (inst : PosetInstance)
    (hw : Fits w inst.wordBound) (y : Data 34)
    (hby : BaseRegs (posetSparse inst) (2 + inst.n * inst.n) y)
    (hmate_y : ∀ v : Fin inst.n,
      y.mem ((2 + inst.n * inst.n) + inst.n + 1 + (posetSparse inst).numEdges + v.val) =
        encodeOptFin (vget (posetLoopRes inst).mate v))
    (hdist_y : ∀ u : Fin inst.n,
      y.mem ((2 + inst.n * inst.n) + inst.n + 1 + (posetSparse inst).numEdges +
          inst.n + inst.n + u.val) =
        match vget (posetLoopRes inst).dist u with
        | none => 0
        | some j => j + 1) :
    ∃ z, ExecWithin w maxAntichainTail y z (16 * inst.n + 6) ∧
      outputList z.mem (z.regs outBase) = inst.antichainList ∧
      Fits w (z.regs outBase + inst.antichainList.length) := by
  have hw' : Fits w (2 * (inst.n * inst.n) + 16 * inst.n + 16) := by
    simpa only [PosetInstance.wordBound, Nat.mul_assoc] using hw
  have hE_le : (posetSparse inst).numEdges ≤ inst.n * inst.n := inst.toDense.numEdges_toSparse_le
  have hfit_all : Fits w ((2 + inst.n * inst.n) + 7 * inst.n + 6 * inst.n +
      (posetSparse inst).numEdges + 8) := by fits
  let hk := hopcroftKarpDense inst.lt
  have huncov_iff : ∀ i : Fin inst.n,
      i ∈ hk.cover.uncovered ↔
        vget (posetLoopRes inst).dist i ≠ none ∧
          ∀ w₀ : Fin inst.n, vget (posetLoopRes inst).mate i = some w₀ →
            vget (posetLoopRes inst).dist w₀ = none := by
    intro i
    rw [mem_uncovered, show hk = _ from hopcroftKarpDense_lt inst]
    unfold hopcroftKarp posetLoopRes
    simp only [mem_foldl_hkCoverLeftStep, mem_foldl_hkCoverRightStep, Finset.notMem_empty,
      List.mem_finRange, true_and, false_or, not_exists, not_and, Classical.not_not]
  -- The antichain found among the first `t` elements.
  let ac (t : ℕ) : List ℕ :=
    (((List.finRange inst.n).take t).filter fun i => decide (i ∈ hk.cover.uncovered)).map Fin.val
  have hac_len : ∀ t : ℕ, (ac t).length ≤ t := fun t => by
    calc (ac t).length
      _ = (((List.finRange inst.n).take t).filter _).length := List.length_map _
      _ ≤ ((List.finRange inst.n).take t).length := List.length_filter_le _ _
      _ ≤ t := List.length_take_le _ _
  have hac_full : ac inst.n = inst.antichainList := by
    dsimp only [ac, PosetInstance.antichainList, hk]
    rw [List.take_of_length_le (by simp)]
  -- Name the column-mate and output blocks.
  obtain ⟨bCol, hbCol⟩ :
      ∃ b, (2 + inst.n * inst.n) + inst.n + 1 + (posetSparse inst).numEdges = b := ⟨_, rfl⟩
  obtain ⟨bOut, hbOut⟩ : ∃ b, bCol + 4 * inst.n + 6 * inst.n + 6 = b := ⟨_, rfl⟩
  simp only [hbCol] at hmate_y hdist_y
  have hrmR : y.regs rm = inst.n := hby.hrm
  have hone : y.regs one = 1 := hby.hone
  have hzero : y.regs zero = 0 := hby.hzero
  have hcolR : y.regs bColMateReg = bCol := hbCol ▸ hby.hbColMate
  have hdistR : y.regs bDistReg = bCol + inst.n + inst.n := hbCol ▸ hby.hbDist
  have houtR : y.regs outBase = bOut := hbOut ▸ hbCol ▸ hby.houtBase
  wram_exec * [maxAntichainTail]
  wram_fold (fun rest z => z.regs idx + rest.length = inst.n ∧
      z.regs acc = (ac (z.regs idx)).length ∧ Block.HoldsList (bOut + 1) (ac (z.regs idx)) z.mem ∧
      ∀ a < bOut, z.mem a = y.mem a)
    over (List.replicate inst.n ()) cost (fun _ => 14)
  case init => exact ⟨by simp, by simp [ac], by simpa [ac] using Block.holdsList_nil _ _,
    fun _ _ => rfl⟩
  case exit => rintro v m ⟨hk, -⟩; rw [hrmR]; omega
  case step =>
    rintro _ as v m ⟨hkk, hacc, hblk, hfr⟩
    have hlt : v idx < inst.n := by omega
    have hac_le := hac_len (v idx)
    have hac_succ : ac (v idx + 1) =
        if ⟨v idx, hlt⟩ ∈ hk.cover.uncovered then ac (v idx) ++ [v idx] else ac (v idx) := by
      dsimp only [ac]
      rw [List.take_succ_finRange hlt, List.filter_append, List.map_append]
      split_ifs with h <;> simp [h]
    -- The two outcomes of an iteration: append the element to the antichain, or skip it.
    have emit (hunc : ⟨v idx, hlt⟩ ∈ hk.cover.uncovered) (z : Data 34)
        (hidx : z.regs idx = v idx + 1) (hacc' : z.regs acc = (ac (v idx)).length + 1)
        (hmem : z.mem = Function.update m (bOut + 1 + (ac (v idx)).length) (v idx)) :
        z.regs idx + as.length = inst.n ∧ z.regs acc = (ac (z.regs idx)).length ∧
          Block.HoldsList (bOut + 1) (ac (z.regs idx)) z.mem ∧ ∀ a < bOut, z.mem a = y.mem a := by
      rw [hidx, hac_succ, ite_eq_left hunc, hmem]
      exact ⟨by omega, by simp [hacc'], hblk.append_one _,
        fun a ha => by rw [Function.update_of_ne (by omega), hfr a ha]⟩
    have skip (hunc : ⟨v idx, hlt⟩ ∉ hk.cover.uncovered) (z : Data 34)
        (hidx : z.regs idx = v idx + 1) (hacc' : z.regs acc = (ac (v idx)).length)
        (hmem : z.mem = m) :
        z.regs idx + as.length = inst.n ∧ z.regs acc = (ac (z.regs idx)).length ∧
          Block.HoldsList (bOut + 1) (ac (z.regs idx)) z.mem ∧ ∀ a < bOut, z.mem a = y.mem a := by
      rw [hidx, hac_succ, ite_eq_right hunc, hmem]
      exact ⟨by omega, hacc', hblk, hfr⟩
    have hdi : m (bCol + inst.n + inst.n + v idx) =
        match vget (posetLoopRes inst).dist ⟨v idx, hlt⟩ with | none => 0 | some j => j + 1 := by
      rw [hfr _ (by omega)]
      exact hdist_y ⟨v idx, hlt⟩
    have hmi : m (bCol + v idx) = encodeOptFin (vget (posetLoopRes inst).mate ⟨v idx, hlt⟩) := by
      rw [hfr _ (by omega)]
      exact hmate_y ⟨v idx, hlt⟩
    refine ⟨by rw [hrmR]; omega, ?_⟩
    cases hd_i : vget (posetLoopRes inst).dist ⟨v idx, hlt⟩ with
    | none =>
      rw [hd_i] at hdi
      have hnunc := fun h => ((huncov_iff ⟨v idx, hlt⟩).mp h).1 hd_i
      wram_exec * [maxAntichainBody, hdistR, hzero, hone, hdi]
      exact skip hnunc _ (by wram_simp) (by wram_simp [hacc]) (by wram_simp)
    | some j =>
      rw [hd_i] at hdi
      cases hm_i : vget (posetLoopRes inst).mate ⟨v idx, hlt⟩ with
      | none =>
        rw [hm_i, encodeOptFin] at hmi
        have hunc : ⟨v idx, hlt⟩ ∈ hk.cover.uncovered := (huncov_iff _).mpr
          ⟨by simp [hd_i], fun _ hw₀ => by rw [hm_i] at hw₀; cases hw₀⟩
        wram_exec * [maxAntichainBody, hdistR, hcolR, houtR, hrmR, hzero, hone, hacc, hdi, hmi]
        exact emit hunc _ (by wram_simp) (by wram_simp) (by wram_simp)
      | some w₀ =>
        rw [hm_i, encodeOptFin] at hmi
        have hdw₀ : m (bCol + inst.n + inst.n + w₀) =
            match vget (posetLoopRes inst).dist w₀ with | none => 0 | some j' => j' + 1 := by
          rw [hfr _ (by have : w₀.val < inst.n := w₀.isLt; omega)]
          exact hdist_y w₀
        cases hd_w : vget (posetLoopRes inst).dist w₀ with
        | none =>
          rw [hd_w] at hdw₀
          have hunc : ⟨v idx, hlt⟩ ∈ hk.cover.uncovered := (huncov_iff _).mpr
            ⟨by simp [hd_i], fun w' hw' => by rw [hm_i] at hw'; obtain ⟨rfl⟩ := hw'; exact hd_w⟩
          wram_exec * [maxAntichainBody, hdistR, hcolR, houtR, hrmR, hzero, hone, hacc, hdi, hmi,
            w₀.isLt, hdw₀]
          exact emit hunc _ (by wram_simp) (by wram_simp) (by wram_simp)
        | some j' =>
          rw [hd_w] at hdw₀
          have hnunc : ⟨v idx, hlt⟩ ∉ hk.cover.uncovered := fun h => by
            simpa [hd_w] using ((huncov_iff _).mp h).2 w₀ hm_i
          wram_exec * [maxAntichainBody, hdistR, hcolR, hrmR, hzero, hone, hdi, hmi, w₀.isLt,
            hdw₀]
          exact skip hnunc _ (by wram_simp) (by wram_simp [hacc]) (by wram_simp)
  case post =>
    rintro v m ⟨hkk, hacc, hblk, -⟩
    have hv : v idx = inst.n := by omega
    rw [hv, hac_full] at hacc hblk
    have hlen : inst.antichainList.length ≤ inst.n := hac_full ▸ hac_len inst.n
    wram_exec * [houtR, hacc]
    refine ⟨by simp only [List.map_replicate, List.sum_replicate, smul_eq_mul]; omega, ?_,
      by wram_simp [houtR]; fits⟩
    wram_simp [houtR]
    exact outputList_eq_iff.mpr
      ⟨by simp, hblk.frame fun a h _ => Function.update_of_ne (by omega) _ _⟩

/-- **`O(n^{5/2})` Word-RAM minimum chain cover labels (`ExecutesList`).** -/
theorem executesList_chainLabels {w : ℕ} (inst : PosetInstance) (hw : Fits w inst.wordBound) :
    ∃ steps, ExecutesList w chainLabelsProgram (.init inst.encode) inst.chainLabelsList steps ∧
      steps ≤ chainCoverTime inst.n := by
  obtain ⟨y, he_core, hby, hmate_y, _⟩ := exec_posetCoreCode inst hw
  obtain ⟨z, he_tail, hout, hfit⟩ := exec_chainLabelsTail inst hw y hby hmate_y
  obtain ⟨t, ht, hex⟩ := he_core.seq he_tail
  refine ⟨t + 1, hout ▸ hex.executesList outBase (by rwa [hout]), ?_⟩
  unfold chainCoverTime at *
  nlinarith

/-- **`Program.ComputesListInTime` form of `executesList_chainLabels`.** -/
theorem computesListInTime_chainLabels :
    chainLabelsProgram.ComputesListInTime (fun _ inst => inst.encode)
      (fun inst _ => chainCoverTime inst.n) (fun inst w => Fits w inst.wordBound)
      PosetInstance.chainLabelsList :=
  fun inst _ hw _ => executesList_chainLabels inst hw

/-- **`O(n^{5/2})` Word-RAM maximum antichain (`ExecutesList`).** -/
theorem executesList_maxAntichain {w : ℕ} (inst : PosetInstance) (hw : Fits w inst.wordBound) :
    ∃ steps, ExecutesList w maxAntichainProgram (.init inst.encode) inst.antichainList steps ∧
      steps ≤ chainCoverTime inst.n := by
  obtain ⟨y, he_core, hby, hmate_y, hdist_y⟩ := exec_posetCoreCode inst hw
  obtain ⟨z, he_tail, hout, hfit⟩ := exec_maxAntichainTail inst hw y hby hmate_y hdist_y
  obtain ⟨t, ht, hex⟩ := he_core.seq he_tail
  refine ⟨t + 1, hout ▸ hex.executesList outBase (by rwa [hout]), ?_⟩
  unfold chainCoverTime at *
  nlinarith

/-- **`Program.ComputesListInTime` form of `executesList_maxAntichain`.** -/
theorem computesListInTime_maxAntichain :
    maxAntichainProgram.ComputesListInTime (fun _ inst => inst.encode)
      (fun inst _ => chainCoverTime inst.n) (fun inst w => Fits w inst.wordBound)
      PosetInstance.antichainList :=
  fun inst _ hw _ => executesList_maxAntichain inst hw


end Cslib.Algorithms.WordRAM.ChainCover
