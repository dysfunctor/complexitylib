/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafMinimapReplace
import CslibFrontierTests.DataStructure.WordRAM.KickTreeTestSupport
import CslibFrontierTests.DataStructure.WordRAM.SubconstantLeafMinimap

/-!
# Native Word-RAM Tests for `LeafMinimapReplace`

Verifies stub-rejecting native Word-RAM execution (`¬ReadsWidth`) for `LeafMinimapReplace` toward
`#5349` ([LiLiangYuZhou2024]; [Patrascu2008]) via plain `public import` only, reusing the shared
`U' = 3, n' = 2, Q = 2, V = 7, w = 24` fixture from `SubconstantLeafMinimap`:
* `test_native_minimap_replace_shared_code`: hoists ONE compiled `c : Code .exact r`
  (`¬c.ReadsWidth`) for `minimapReplaceGenProg` and ONE compiled `cQ` for `minimapQueryGenProg`,
  exercising active replacement `0 → 2 ↦ (1, 4)` (`rOld = 0 < rNew = 1`, non-empty relocation of
  surviving key `1`) with post-replace native queries (`2 ↦ (1, 1, 4)`, `0 ↦ (0, 0, 0)`,
  `1 ↦ (1, 0, 5)`), zero-relocation boundary `0 → 0 ↦ (0, 6)`, absent-key `2` no-op,
  `y.mem ≠ x.mem`, `y ≠ x`, and sentinel `y.mem 120 = 42` preservation.
* `test_native_minimap_relocLoop_two_word_slot`: boundary `memBits = 2 * w = 32` native 3-op
  2-cycle slot swap (`op ∈ {0, 1, 2}`) on `minimapRelocLoopProg` at `w = 16`, verifying pinned
  pre- and post-swap 32-bit slots, `y.mem ≠ x.mem`, `y ≠ x`, and external sentinel `y.mem 20 = 42`.
-/

public section

namespace CslibFrontierTests.DataStructure.WordRAM.SubconstantLeafMinimapReplace

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Bitstream
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafSpillover
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafMinimap
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafMinimapReplace
open CslibFrontierTests.DataStructure.WordRAM.KickTreeTestSupport
open CslibFrontierTests.DataStructure.WordRAM.SubconstantLeafMinimap

private def writeFieldArr (base startBit width w : ℕ) (f : ℕ → ℕ) : ℕ → (ℕ → ℕ) → (ℕ → ℕ)
  | 0, mem => mem
  | k + 1, mem =>
    writeBitsAt base (startBit + k * width) width w (writeFieldArr base startBit width w f k mem)
      (f k)

private theorem readBitsAt_writeFieldArr_self {base startBit width w n i : ℕ} {f mem : ℕ → ℕ}
    (hw : 0 < w) (hf : ∀ j < n, f j < 2 ^ width) (hi : i < n) :
    readBitsAt base (startBit + i * width) width w (writeFieldArr base startBit width w f n mem) =
      f i := by
  induction n with
  | zero => omega
  | succ k ih =>
    dsimp only [writeFieldArr]
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt | rfl
    · have := Nat.succ_mul i width ▸ Nat.mul_le_mul_right width hlt
      rw [readBitsAt_writeBitsAt_of_disjoint hw (Or.inr (by omega))]
      exact ih (fun j hj => hf j (Nat.lt_succ_of_lt hj)) hlt
    · exact readBitsAt_writeBitsAt_self base _ width w _ (hf i hi)

private theorem readBitsAt_writeFieldArr_of_disjoint {base startBit width w n off k : ℕ}
    {f mem : ℕ → ℕ} (hw : 0 < w) (hd : off + k ≤ startBit ∨ startBit + n * width ≤ off) :
    readBitsAt base off k w (writeFieldArr base startBit width w f n mem) =
      readBitsAt base off k w mem := by
  induction n with
  | zero => rfl
  | succ m ih =>
    dsimp only [writeFieldArr]
    rw [Nat.succ_mul] at hd
    rw [readBitsAt_writeBitsAt_of_disjoint hw (by omega)]
    exact ih (by omega)

private theorem writeFieldArr_lt_two_pow {base startBit width w n : ℕ} {f mem : ℕ → ℕ}
    (hkw : width ≤ w) (hmem : ∀ a, mem a < 2 ^ w) (a : ℕ) :
    writeFieldArr base startBit width w f n mem a < 2 ^ w := by
  induction n generalizing a with
  | zero => exact hmem a
  | succ m ih => exact writeBitsAt_lt_two_pow hkw ih (f m) a

private theorem writeFieldArr_outside {base startBit width w n totalBits a : ℕ} {f mem : ℕ → ℕ}
    (hw : 0 < w) (hw0 : 0 < width) (hbd : startBit + n * width ≤ totalBits)
    (ha : ¬(base ≤ a ∧ a < base + packedWords totalBits 1 w)) :
    writeFieldArr base startBit width w f n mem a = mem a := by
  induction n with
  | zero => rfl
  | succ m ih =>
    dsimp only [writeFieldArr]
    rw [Nat.succ_mul] at hbd
    rw [writeBitsAt_outside hw (by omega : startBit + m * width < totalBits) _ _ ha]
    exact ih (by omega)

private abbrev testRepLayout : MinimapReplaceLayout := ⟨24, 8, 360, 792, 1224⟩
private abbrev testRepCtx : MinimapReplaceCtx := ⟨testMmCtx, testRepLayout⟩

private def pairIdxOf (a b : Fin 3) : Fin 3 :=
  if (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) then 0
  else if (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0) then 1 else 2

private noncomputable def expTransRow (row : ℕ) : Fin 3 × ℕ × ℕ :=
  let i : Fin 3 := ⟨(row / 6) % 3, Nat.mod_lt _ (by decide)⟩
  let surv := if (row / 3) % 2 = 0 then (pairOf i).2 else (pairOf i).1
  let xNew : Fin 3 := ⟨row % 3, Nat.mod_lt _ (by decide)⟩
  let i' := pairIdxOf surv xNew
  let rNew := if xNew = (pairOf i').1 then 0 else 1
  let oldSl := testSlot i surv
  let newSl := testSlot i' surv
  let numOps := if oldSl = newSl then 0 else 1
  (i', rNew + 5 * (testSlot i' xNew + 5 * numOps),
    if numOps = 1 then 4 * (oldSl + 2 * newSl) else 0)

private theorem expSub_lt (j : ℕ) : expSub j < 2 ^ 24 := by
  dsimp only [expSub]
  have := testSlot_lt ⟨(j / 3) % 3, Nat.mod_lt _ (by decide)⟩ ⟨j % 3, Nat.mod_lt _ (by decide)⟩
  split_ifs <;> omega

private theorem expTransRow_lt (row : ℕ) :
    (expTransRow row).1.val < 3 ∧ (expTransRow row).2.1 < 2 ^ 12 ∧
      (expTransRow row).2.2 < 2 ^ 10 := by
  dsimp only [expTransRow]
  set i : Fin 3 := ⟨(row / 6) % 3, Nat.mod_lt _ (by decide)⟩
  set surv := if (row / 3) % 2 = 0 then (pairOf i).2 else (pairOf i).1
  set xNew : Fin 3 := ⟨row % 3, Nat.mod_lt _ (by decide)⟩
  have h1 := testSlot_lt (pairIdxOf surv xNew) xNew
  have h2 := testSlot_lt i surv
  have h3 := testSlot_lt (pairIdxOf surv xNew) surv
  refine ⟨(pairIdxOf surv xNew).isLt, ?_, ?_⟩ <;> split_ifs <;> omega

private noncomputable def baseTabMem (a : ℕ) : ℕ :=
  if 8 ≤ a ∧ a < 11 then 4 ^ (a - 8)
  else if 11 ≤ a ∧ a < 20 then expSub (a - 11)
  else if 20 ≤ a ∧ a < 38 then (expTransRow (a - 20)).1.val
  else if 38 ≤ a ∧ a < 56 then (expTransRow (a - 38)).2.1
  else if a = 120 then 42 else 0

private theorem baseTabMem_lt (a : ℕ) : baseTabMem a < 2 ^ 24 := by
  dsimp only [baseTabMem]
  split_ifs
  · exact (Nat.pow_le_pow_right (by decide) (show a - 8 ≤ 2 by omega)).trans_lt (by decide)
  · exact expSub_lt (a - 11)
  · exact (expTransRow_lt (a - 20)).1.trans (by decide)
  · exact (expTransRow_lt (a - 38)).2.1.trans (by decide)
  · decide
  · decide

private noncomputable def testRepTabMem : ℕ → ℕ :=
  writeFieldArr 5 1224 18 24
    (fun idx => if idx % 4 = 0 then (expTransRow (idx / 4)).2.2 else 0) 72 baseTabMem

private theorem testRepTabMem_lt (a : ℕ) : testRepTabMem a < 2 ^ 24 :=
  writeFieldArr_lt_two_pow (by decide) baseTabMem_lt a

private theorem readTab24 {k : ℕ} (hk : k < 51) :
    readBitsAt 5 (k * 24) 24 24 testRepTabMem = baseTabMem (5 + k) := by
  dsimp only [testRepTabMem]
  rw [readBitsAt_writeFieldArr_of_disjoint (by decide) (Or.inl (by omega)),
    readBitsAt_aligned (by decide) le_rfl (baseTabMem_lt (5 + k))]

private theorem testRepTabMem_lookupRep :
    MinimapTablesRep testMmEnv (2 * 7) testScheme testRepTabMem :=
  lookupTables_rep_of_reads
    (fun r hr => by
      rw [show 72 + r * 24 = (3 + r) * 24 by omega, readTab24 (by omega)]
      dsimp only [baseTabMem]
      rw [ite_eq_left (by omega), show 5 + (3 + r) - 8 = r by omega])
    (fun j hj => by
      rw [show 144 + j * 24 = (6 + j) * 24 by omega, readTab24 (by omega)]
      dsimp only [baseTabMem]
      rw [ite_eq_right (by omega), ite_eq_left (by omega), show 5 + (6 + j) - 11 = j by omega])

private theorem testRepTabMem_trans_reads {row : ℕ} (hrow : row < 18) :
    readBitsAt 5 (360 + row * 24) 24 24 testRepTabMem = (expTransRow row).1.val ∧
    readBitsAt 5 (792 + row * 24) 24 24 testRepTabMem = (expTransRow row).2.1 ∧
    readBitsAt 5 (1224 + (row * 4 + 0) * 18) 18 24 testRepTabMem = (expTransRow row).2.2 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [show 360 + row * 24 = (15 + row) * 24 by omega, readTab24 (by omega)]
    dsimp only [baseTabMem]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
      show 5 + (15 + row) - 20 = row by omega]
  · rw [show 792 + row * 24 = (33 + row) * 24 by omega, readTab24 (by omega)]
    dsimp only [baseTabMem]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_left (by omega), show 5 + (33 + row) - 38 = row by omega]
  · dsimp only [testRepTabMem]
    rw [readBitsAt_writeFieldArr_self (by decide) (fun j _ => by
      have := (expTransRow_lt (j / 4)).2.2
      split_ifs <;> omega) (by omega),
      show (row * 4 + 0) % 4 = 0 by omega, ite_eq_left rfl, show (row * 4 + 0) / 4 = row by omega]

private theorem trans_row_set_eq (subIdx : Fin 3) (rOld : Fin 2) (xNew : Fin 3)
    (hxNew : xNew ∉ ((Cslib.BitString.subsetEquiv 3 2).symm subIdx).val.erase
      (((Cslib.BitString.subsetEquiv 3 2).symm subIdx).val.orderEmbOfFin
        ((Cslib.BitString.subsetEquiv 3 2).symm subIdx).property rOld)) :
    let S := (Cslib.BitString.subsetEquiv 3 2).symm subIdx
    let surv := if rOld.val = 0 then (pairOf subIdx).2 else (pairOf subIdx).1
    S.val.erase (S.val.orderEmbOfFin S.property rOld) = {surv} ∧
    insert xNew (S.val.erase (S.val.orderEmbOfFin S.property rOld)) =
      subSetOf (pairIdxOf surv xNew) := by
  intro S surv
  have hS_eq := subsetEquiv_three_two_symm subIdx
  have her : S.val.erase (S.val.orderEmbOfFin S.property rOld) = {surv} := by
    rw [orderEmbOfFin_eq S.property hS_eq rOld, hS_eq]
    dsimp only [surv]
    fin_cases subIdx <;> fin_cases rOld <;> decide
  have hx_ne : xNew ≠ surv := fun h => hxNew (her ▸ h ▸ Finset.mem_singleton_self _)
  refine ⟨her, ?_⟩
  rw [her]
  dsimp only [surv]
  revert hx_ne
  fin_cases subIdx <;> fin_cases rOld <;> fin_cases xNew <;> decide

private theorem metaVal_digits_eq (xNew i' : Fin 3) (s1 s2 : ℕ) :
    let v := (if xNew = (pairOf i').1 then 0 else 1) +
      5 * (testSlot i' xNew + 5 * if s1 = s2 then 0 else 1)
    v % 5 = (if xNew = (pairOf i').1 then 0 else 1) ∧
    (v / 5) % 5 = testSlot i' xNew ∧
    v / 25 = (if s1 = s2 then 0 else 1) := by
  have h1 := testSlot_lt i' xNew
  refine ⟨?_, ?_, ?_⟩ <;> split_ifs <;> omega

private theorem trans_row_reloc_ok (subIdx : Fin 3) (rOld : Fin 2) (xNew : Fin 3)
    (S : { T : Finset (Fin 3) // T.card = 2 })
    (hS' : (insert xNew (S.val.erase (S.val.orderEmbOfFin S.property rOld))).card = 2)
    (hS_eq : S.val = subSetOf subIdx)
    (hS'_eq : insert xNew (S.val.erase (S.val.orderEmbOfFin S.property rOld)) =
      subSetOf (pairIdxOf (if rOld.val = 0 then (pairOf subIdx).2 else (pairOf subIdx).1) xNew))
    (her : S.val.erase (S.val.orderEmbOfFin S.property rOld) =
      {if rOld.val = 0 then (pairOf subIdx).2 else (pairOf subIdx).1})
    (row : ℕ) (hread3 : readBitsAt 5 (1224 + (row * 4 + 0) * 18) 18 24 testRepTabMem =
      if (if testSlot subIdx (if rOld.val = 0 then (pairOf subIdx).2 else (pairOf subIdx).1) =
          testSlot (pairIdxOf (if rOld.val = 0 then (pairOf subIdx).2 else (pairOf subIdx).1) xNew)
            (if rOld.val = 0 then (pairOf subIdx).2 else (pairOf subIdx).1) then 0 else 1) = 1
      then 4 * (testSlot subIdx (if rOld.val = 0 then (pairOf subIdx).2 else (pairOf subIdx).1) +
        2 * testSlot (pairIdxOf (if rOld.val = 0 then (pairOf subIdx).2 else (pairOf subIdx).1)
          xNew) (if rOld.val = 0 then (pairOf subIdx).2 else (pairOf subIdx).1)) else 0) :
    let surv := if rOld.val = 0 then (pairOf subIdx).2 else (pairOf subIdx).1
    let i' := pairIdxOf surv xNew
    let numOps := if testSlot subIdx surv = testSlot i' surv then 0 else 1
    (∀ t < numOps,
      (readBitsAt 5 (1224 + (row * 4 + t) * 18) 18 24 testRepTabMem / 4) / 2 < 2) ∧
    (∀ (slots₀ : ℕ → ℕ) (reg₀ : ℕ) (a : Fin 3)
      (ha_er : a ∈ S.val.erase (S.val.orderEmbOfFin S.property rOld)),
      (evalRelocOps 2 (fun t => readBitsAt 5 (1224 + (row * 4 + t) * 18) 18 24 testRepTabMem)
        numOps 0 (slots₀, reg₀)).1
        (DynamicMatching.matching testScheme
          (insert xNew (S.val.erase (S.val.orderEmbOfFin S.property rOld))) hS'.le
          ⟨a, Finset.mem_insert_of_mem ha_er⟩).val =
        slots₀ (DynamicMatching.matching testScheme S.val S.property.le
          ⟨a, Finset.mem_of_mem_erase ha_er⟩).val) := by
  intro surv i' numOps
  have h2 := testSlot_lt subIdx surv
  have h3 := testSlot_lt i' surv
  refine ⟨fun t ht => ?_, fun slots₀ reg₀ a ha_er => ?_⟩
  · by_cases heq : testSlot subIdx surv = testSlot i' surv
    · dsimp only [numOps] at ht
      rw [ite_eq_left heq] at ht
      omega
    · dsimp only [numOps] at ht
      rw [ite_eq_right heq] at ht
      obtain rfl : t = 0 := by omega
      dsimp only [surv, i'] at h2 h3 heq
      rw [hread3, ite_eq_right heq, ite_eq_left rfl]
      omega
  · obtain rfl : a = surv := Finset.mem_singleton.mp (her ▸ ha_er)
    rw [testSlot_eq _ hS'_eq (Finset.mem_insert_of_mem ha_er),
      testSlot_eq S.property.le hS_eq (Finset.mem_of_mem_erase ha_er)]
    by_cases heq : testSlot subIdx surv = testSlot i' surv
    · dsimp only [numOps]
      rw [ite_eq_left heq]
      exact congrArg slots₀ heq.symm
    · dsimp only [numOps, evalRelocOps]
      rw [ite_eq_right heq]
      dsimp only [evalRelocOps, decodeRelocOp]
      dsimp only [surv, i'] at heq
      rw [hread3, ite_eq_right heq, ite_eq_left rfl]
      dsimp only [evalRelocStep]
      rw [show 4 * (testSlot subIdx surv + 2 * testSlot i' surv) % 4 = 0 by omega,
        show 4 * (testSlot subIdx surv + 2 * testSlot i' surv) / 4 % 2 = testSlot subIdx surv by
          omega,
        show 4 * (testSlot subIdx surv + 2 * testSlot i' surv) / 4 / 2 = testSlot i' surv by omega,
        ite_eq_left rfl]
      dsimp only
      rw [Function.update_self]

private theorem testRepTabMem_trans_row (subIdx : Fin 3) (rOld : Fin 2) (xNew : Fin 3)
    (hxNew : xNew ∉ ((Cslib.BitString.subsetEquiv 3 2).symm subIdx).val.erase
      (((Cslib.BitString.subsetEquiv 3 2).symm subIdx).val.orderEmbOfFin
        ((Cslib.BitString.subsetEquiv 3 2).symm subIdx).property rOld)) :
    let S := (Cslib.BitString.subsetEquiv 3 2).symm subIdx
    let row := (subIdx.val * 2 + rOld.val) * 3 + xNew.val
    let S' : Finset (Fin 3) := insert xNew (S.val.erase (S.val.orderEmbOfFin S.property rOld))
    have hS' : S'.card = 2 := by
      rw [Finset.card_insert_of_notMem hxNew,
        Finset.card_erase_of_mem (S.val.orderEmbOfFin_mem S.property rOld), S.property]
    let metaVal := readBitsAt 5 (792 + row * 24) 24 24 testRepTabMem
    readBitsAt 5 (360 + row * 24) 24 24 testRepTabMem =
      (Cslib.BitString.subsetEquiv 3 2 ⟨S', hS'⟩).val ∧
    metaVal % 5 = ((S'.orderIsoOfFin hS').symm ⟨xNew, Finset.mem_insert_self _ _⟩).val ∧
    (metaVal / 5) % 5 = (DynamicMatching.matching testScheme S' hS'.le
      ⟨xNew, Finset.mem_insert_self _ _⟩).val ∧
    metaVal / 25 ≤ 4 ∧ metaVal / 25 ≤ 8 * DynamicMatching.rounds testScheme S.val + 12 ∧
    (∀ t < metaVal / 25,
      (readBitsAt 5 (1224 + (row * 4 + t) * 18) 18 24 testRepTabMem / 4) / 2 < 2) ∧
    (∀ (slots₀ : ℕ → ℕ) (reg₀ : ℕ) (a : Fin 3)
      (ha_er : a ∈ S.val.erase (S.val.orderEmbOfFin S.property rOld)),
      (evalRelocOps 2 (fun t => readBitsAt 5 (1224 + (row * 4 + t) * 18) 18 24 testRepTabMem)
        (metaVal / 25) 0 (slots₀, reg₀)).1
        (DynamicMatching.matching testScheme S' hS'.le ⟨a, Finset.mem_insert_of_mem ha_er⟩).val =
        slots₀ (DynamicMatching.matching testScheme S.val S.property.le
          ⟨a, Finset.mem_of_mem_erase ha_er⟩).val) := by
  intro S row S' hS' metaVal
  let surv := if rOld.val = 0 then (pairOf subIdx).2 else (pairOf subIdx).1
  let i' := pairIdxOf surv xNew
  obtain ⟨her, hS'_eq⟩ := trans_row_set_eq subIdx rOld xNew hxNew
  have hr_lt := rOld.isLt
  have hx_lt := xNew.isLt
  have hrow_lt : row < 18 := by
    have := subIdx.isLt
    omega
  obtain ⟨hread1, hread2, hread3⟩ := testRepTabMem_trans_reads hrow_lt
  have hexp : expTransRow row =
      (i', (if xNew = (pairOf i').1 then 0 else 1) + 5 * (testSlot i' xNew + 5 *
          if testSlot subIdx surv = testSlot i' surv then 0 else 1),
        if (if testSlot subIdx surv = testSlot i' surv then 0 else 1) = 1 then
          4 * (testSlot subIdx surv + 2 * testSlot i' surv) else 0) := by
    dsimp only [expTransRow, i', surv]
    rw [show (⟨(row / 6) % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) = subIdx from
        Fin.ext (by
          dsimp only [row]
          omega),
      show (row / 3) % 2 = rOld.val by
        dsimp only [row]
        omega,
      show (⟨row % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) = xNew from
        Fin.ext (by
          dsimp only [row]
          omega)]
  have hsub' : (Cslib.BitString.subsetEquiv 3 2 ⟨S', hS'⟩).val = i'.val := by
    rw [show (⟨S', hS'⟩ : { T : Finset (Fin 3) // T.card = 2 }) = ⟨subSetOf i', subSetOf_card i'⟩
      from Subtype.ext hS'_eq, subsetEquiv_subSetOf i']
  rw [hexp] at hread1 hread2 hread3
  dsimp only at hread1 hread2 hread3
  obtain ⟨hdig1, hdig2, hdig3⟩ := metaVal_digits_eq xNew i' (testSlot subIdx surv)
    (testSlot i' surv)
  have hm_eq : metaVal = _ := hread2
  obtain ⟨hrel1, hrel2⟩ := trans_row_reloc_ok subIdx rOld xNew S hS'
    (subsetEquiv_three_two_symm subIdx) hS'_eq her row hread3
  rw [hread1, hm_eq, hsub', pair_orderIso_symm _ hS'_eq (Finset.mem_insert_self xNew _),
    testSlot_eq _ hS'_eq (Finset.mem_insert_self xNew _), hdig1, hdig2, hdig3]
  refine ⟨rfl, rfl, rfl, by split_ifs <;> omega, by split_ifs <;> omega, hrel1, hrel2⟩

private theorem testRepTabMem_transRep :
    MinimapTransRep testMmEnv testRepLayout testScheme testRepTabMem where
  subBits_pos := by decide
  two_nLeaf_lt_slotBits := by decide
  subBits_le_w := by decide
  three_slotBits_le_w := by decide
  transSubOff_eq := by decide
  transMetaOff_eq := by decide
  relocOff_eq := by decide
  trans_eq subIdx rOld xNew hxNew := by
    simpa [testMmEnv, testRepLayout] using testRepTabMem_trans_row subIdx rOld xNew hxNew

private noncomputable def testRepMem0 : ℕ → ℕ := writeTestLeaf0 testRepTabMem
private noncomputable def testRepState0 : Memory.State := ⟨testRepMem0, 121⟩

private theorem testRepState0_wf : Memory.WellFormed 24 testRepState0 :=
  ⟨by decide, writeTestLeaf0_lt_two_pow testRepTabMem_lt⟩

private theorem testRepState0_tabRep :
    MinimapTablesRep testMmEnv (2 * 7) testScheme testRepMem0 :=
  writeTestLeaf0_tabRep testRepTabMem_lookupRep

private theorem testRepState0_transRep :
    MinimapTransRep testMmEnv testRepLayout testScheme testRepMem0 :=
  testRepTabMem_transRep.congr fun _ _ _ h _ =>
    readBitsAt_writeTestLeaf0_of_ge (by
      dsimp only [mmLookupEndOff, mmSubTabOff, testMmEnv] at h
      omega)

private theorem testRepState0_sentinel : testRepState0.mem 120 = 42 := by
  dsimp only [testRepState0, testRepMem0]
  rw [writeTestLeaf0_outside (totalBits := 2520) (by decide) (by decide)]
  dsimp only [testRepTabMem]
  rw [writeFieldArr_outside (totalBits := 2520) (by decide) (by decide) (by decide) (by decide)]
  decide

private theorem testRepState0_leafRep :
    LeafMinimapRep testMmEnv 2 (2 * 7) testScheme ⟨24, 48⟩ testEnc0 testRepMem0 :=
  writeTestLeaf0_leafRep testRepTabMem

private theorem testRepCtxValid :
    LeafCtxValid 24 2520 2 7 testMmCtx testScheme testEnc0 testRepState0 :=
  ⟨rfl, rfl, by decide, rfl, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, testRepState0_tabRep, testRepState0_leafRep⟩

private theorem replace_tables_congr {mem : ℕ → ℕ}
    (hbits : ∀ off wd,
      (off + wd ≤ 24 ∨ 48 ≤ off) → (off + wd ≤ 48 ∨ 52 ≤ off) →
      readBitsAt 5 off wd 24 mem = readBitsAt 5 off wd 24 testRepMem0) :
    MinimapTablesRep testMmEnv (2 * 7) testScheme mem ∧
    MinimapTransRep testMmEnv testRepLayout testScheme mem :=
  ⟨testRepState0_tabRep.congr fun off wd h1 _ =>
    hbits off wd
      (Or.inr (by
        dsimp only [testMmEnv] at h1 ⊢
        omega))
      (Or.inr (by
        dsimp only [testMmEnv] at h1 ⊢
        omega)),
   testRepState0_transRep.congr fun off wd _ h1 _ =>
    hbits off wd
      (Or.inr (by
        dsimp only [mmLookupEndOff, mmSubTabOff, testMmEnv] at h1 ⊢
        omega))
      (Or.inr (by
        dsimp only [mmLookupEndOff, mmSubTabOff, testMmEnv] at h1 ⊢
        omega))⟩

private theorem run_query_bank :
    ∃ (r C : ℕ) (frontier : Fin r)
      (src : Fin (WordEncoding.width (MinimapLeafCtx × ℕ)) → Fin r)
      (res : Fin (WordEncoding.width MinimapQueryResult) → Fin r) (c : Code .exact r),
      ¬c.ReadsWidth ∧
      (∀ i, res i ≠ frontier ∧ WordEncoding.width (MinimapLeafCtx × ℕ) ≤ (res i).val) ∧
      ∀ (w rInit : ℕ) (d : MinimapLeafCtx × ℕ) (s : Memory.State), Fits w rInit →
        (∀ i, Fits w (WordEncoding.encode d i)) → Memory.WellFormed w s →
        MinimapQueryPre w d s →
        (Memory.spec w).ValidHistory s
          ((Memory.spec w).clientHistory s (minimapQueryGenProg d)) →
        ∃ x y : Data r,
          x = mkTestDataWith frontier s.frontier rInit (WordEncoding.encode d) s.mem ∧
          x.regs ∘ src = WordEncoding.encode d ∧ memoryState frontier x = s ∧
          ExecWithin w c x y (C * (memoryCost (minimapQueryGenProg d) s + 1)) ∧
          memoryState frontier y = (Memory.spec w).clientState s (minimapQueryGenProg d) ∧
          ∀ i, y.regs (res i) =
            WordEncoding.encode ((Memory.spec w).clientResult s (minimapQueryGenProg d)) i := by
  let k := WordEncoding.width (MinimapLeafCtx × ℕ)
  let l := WordEncoding.width MinimapQueryResult
  obtain ⟨n, C, emit, hspec⟩ := realizes_minimapQueryGen
  let r := k + (l + n + 1) + 1
  let frontier : Fin r := ⟨k + (l + n + 1), by omega⟩
  let src : Fin k → Fin r := fun i => ⟨i.val, by omega⟩
  let tmp : Fin (l + n + 1) → Fin r := fun j => ⟨k + j.val, by omega⟩
  have hinj : Function.Injective tmp := fun j₁ j₂ heq => by
    have hv := congrArg Fin.val heq
    dsimp only [tmp] at hv
    exact Fin.ext (by omega)
  have hdisj : ∀ i j, src i ≠ tmp j := fun i j heq => by
    have hv := congrArg Fin.val heq
    dsimp only [src, tmp] at hv
    omega
  have htf : ∀ j, tmp j ≠ frontier := fun j heq => by
    have hv := congrArg Fin.val heq
    dsimp only [tmp, frontier] at hv
    omega
  have hsf : ∀ i, src i ≠ frontier := fun i heq => by
    have hv := congrArg Fin.val heq
    dsimp only [src, frontier] at hv
    omega
  obtain ⟨hnw, hrun⟩ := hspec frontier src tmp hinj hdisj htf hsf
  have hresk : ∀ i, k ≤ (tmp (Fin.castAdd (n + 1) i)).val := fun i => by
    dsimp only [tmp, k]
    omega
  have hkf : ¬frontier.val < k := by
    dsimp only [frontier, k]
    omega
  refine ⟨r, C, frontier, src, fun i => tmp (Fin.castAdd (n + 1) i), emit frontier src tmp, hnw,
    fun i => ⟨htf _, hresk i⟩, fun w rInit d s hri hfit hwf hsafe hhist => ?_⟩
  let x := mkTestDataWith frontier s.frontier rInit (WordEncoding.encode d) s.mem
  have hstate : memoryState frontier x = s := Memory.State.ext rfl (by
    dsimp only [memoryState, x, mkTestDataWith]
    rw [dite_eq_right hkf, ite_eq_left rfl])
  have hsrc : x.regs ∘ src = WordEncoding.encode d := funext fun i => by
    dsimp only [Function.comp_apply, x, mkTestDataWith, src]
    rw [dite_eq_left i.isLt]
  have hx : x.Bounded w := ⟨fun reg => by
    dsimp only [x, mkTestDataWith]
    split_ifs with hi hf
    · exact hfit ⟨reg.val, hi⟩
    · exact hwf.frontier_fits
    · exact hri, hwf.mem_fits⟩
  obtain ⟨y, hex, hm, hout, _⟩ := hrun w d x hx hsrc (hstate ▸ hsafe) (hstate ▸ hhist)
  rw [hstate] at hex hm hout
  exact ⟨x, y, rfl, hsrc, hstate, by simpa only [add_zero] using hex, hm, hout⟩

private theorem query_check_one {rQ CQ : ℕ} {fQ : Fin rQ}
    {srcQ : Fin (WordEncoding.width (MinimapLeafCtx × ℕ)) → Fin rQ}
    {resQ : Fin (WordEncoding.width MinimapQueryResult) → Fin rQ} {cQ : Code .exact rQ}
    (hdisj : ∀ i, resQ i ≠ fQ ∧ WordEncoding.width (MinimapLeafCtx × ℕ) ≤ (resQ i).val)
    (hrunQ : ∀ (w rInit : ℕ) (d : MinimapLeafCtx × ℕ) (s : Memory.State), Fits w rInit →
      (∀ i, Fits w (WordEncoding.encode d i)) → Memory.WellFormed w s →
      MinimapQueryPre w d s →
      (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (minimapQueryGenProg d)) →
      ∃ x y : Data rQ,
        x = mkTestDataWith fQ s.frontier rInit (WordEncoding.encode d) s.mem ∧
        x.regs ∘ srcQ = WordEncoding.encode d ∧ memoryState fQ x = s ∧
        ExecWithin w cQ x y (CQ * (memoryCost (minimapQueryGenProg d) s + 1)) ∧
        memoryState fQ y = (Memory.spec w).clientState s (minimapQueryGenProg d) ∧
        ∀ i, y.regs (resQ i) =
          WordEncoding.encode ((Memory.spec w).clientResult s (minimapQueryGenProg d)) i)
    {s : Memory.State} {enc : Minimap.FixedEncoded 3 2 (2 * 7)}
    (hctx : LeafCtxValid 24 2520 2 7 testMmCtx testScheme enc s)
    (hwf : Memory.WellFormed 24 s) (u : Fin 3) (rInit fExp qExp vExp : ℕ)
    (hr : Fits 24 rInit) (hfne : fExp ≠ rInit)
    (hexp : (match (Minimap.queryFin testScheme enc u).map finProdFinEquiv.symm with
      | none => MinimapQueryResult.mk 0 0 0
      | some (q, v) => MinimapQueryResult.mk 1 q.val v.val) =
      MinimapQueryResult.mk fExp qExp vExp) :
    ∃ xq yq : Data rQ, xq.regs ∘ srcQ = WordEncoding.encode (testMmCtx, u.val) ∧
      memoryState fQ xq = s ∧
      ExecWithin 24 cQ xq yq (CQ * (memoryCost (minimapQueryGenProg (testMmCtx, u.val)) s + 1)) ∧
      yq.regs (resQ 0) = fExp ∧ yq.regs (resQ 1) = qExp ∧ yq.regs (resQ 2) = vExp ∧ yq ≠ xq := by
  have hfitQ : ∀ i, Fits 24 (WordEncoding.encode (testMmCtx, u.val) i) := by
    fin_cases u <;> intro i <;> fin_cases i <;> decide
  have hftQ := minimapQuery_framedTriple hctx rfl rfl u
  obtain ⟨xq, yq, hinitQ, hsrcQ, hmsQ, hexQ, _, houtQ⟩ := hrunQ 24 rInit (testMmCtx, u.val) s
    hr hfitQ hwf ⟨2520, 2, testScheme, enc, hctx, rfl, rfl, u.isLt, by decide⟩
    hftQ.validHistory
  have hres : ∀ i : Fin (WordEncoding.width MinimapQueryResult), yq.regs (resQ i) =
      WordEncoding.encode (MinimapQueryResult.mk fExp qExp vExp) i := fun i => by
    have hp := hftQ.post.2
    rw [houtQ i]
    cases hm : (Minimap.queryFin testScheme enc u).map finProdFinEquiv.symm with
    | none =>
      rw [hm] at hp hexp
      exact congrArg (fun r => WordEncoding.encode r i) (hp ▸ hexp)
    | some qv =>
      rw [hm] at hp hexp
      exact congrArg (fun r => WordEncoding.encode r i) (hp ▸ hexp)
  refine ⟨xq, yq, hsrcQ, hmsQ, hexQ, hres 0, hres 1, hres 2, fun heq => ?_⟩
  have hx0 : xq.regs (resQ 0) = rInit := by
    rw [hinitQ]
    dsimp only [mkTestDataWith]
    rw [dite_eq_right (Nat.not_lt_of_ge (hdisj 0).2), ite_eq_right (hdisj 0).1]
  have hy0 := congrArg (fun d => d.regs (resQ 0)) heq
  rw [show yq.regs (resQ 0) = fExp from hres 0, hx0] at hy0
  exact hfne hy0

private theorem queryFin_eq_of_query {enc : Minimap.FixedEncoded 3 2 (2 * 7)} {u : Fin 3} {v : ℕ}
    (hv : v < 2 * 7) (h : Minimap.query testScheme enc u = some v) :
    Minimap.queryFin testScheme enc u = some ⟨v, hv⟩ := by
  cases hq : Minimap.queryFin testScheme enc u with
  | none => simp [Minimap.query, hq] at h
  | some w =>
    simp only [Minimap.query, hq, Option.map_some, Option.some.injEq] at h
    exact congrArg some (Fin.ext h)

private theorem testEnc0_query (u : Fin 3) :
    Minimap.query testScheme testEnc0 u = testDict0 u :=
  Minimap.query_encode le_rfl testScheme testDict0 testDict0_vb testDict0_card u

private theorem word120_not_in_frame :
    (120 : ℕ) ∉ Set.Ico 5 (5 + packedWords 2520 1 24) := fun h => by
  rw [Set.mem_Ico] at h
  unfold packedWords at h
  omega

private theorem run_replace_ok {r C : ℕ} {frontier : Fin r}
    {src : Fin (WordEncoding.width (MinimapReplaceCtx × (ℕ × LeafEntry))) → Fin r}
    {res : Fin (WordEncoding.width Unit) → Fin r} {c : Code .exact r}
    (hrun : ∀ (w : ℕ) (d : MinimapReplaceCtx × (ℕ × LeafEntry)) (s : Memory.State),
      (∀ i, Fits w (WordEncoding.encode d i)) → Memory.WellFormed w s → MinimapReplacePre w d s →
      (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (minimapReplaceGenProg d)) →
      ∃ x y : Data r, x = mkTestData frontier s.frontier (WordEncoding.encode d) s.mem ∧
        x.regs ∘ src = WordEncoding.encode d ∧ memoryState frontier x = s ∧
        ExecWithin w c x y (C * (memoryCost (minimapReplaceGenProg d) s + 1)) ∧
        memoryState frontier y = (Memory.spec w).clientState s (minimapReplaceGenProg d) ∧
        ∀ i, y.regs (res i) =
          WordEncoding.encode ((Memory.spec w).clientResult s (minimapReplaceGenProg d)) i)
    (xOld xNew : Fin 3) (hxOld : xOld ∈ Minimap.activeSet testEnc0)
    (hxNew : xNew ∉ (Minimap.activeSet testEnc0).erase xOld) (q : Fin 2) (v : Fin 7)
    (hfit : ∀ i,
      Fits 24 (WordEncoding.encode (testRepCtx, (xOld.val, LeafEntry.mk xNew.val q.val v.val)) i))
    (hne : testEnc0 ≠ Minimap.replace testScheme testEnc0 xOld xNew (q.val * 7 + v.val)
      (Nat.mul_comm q.val 7 ▸ Nat.mul_add_lt_mul_of_lt_of_lt q.isLt v.isLt) hxOld hxNew) :
    let hv := Nat.mul_comm q.val 7 ▸ Nat.mul_add_lt_mul_of_lt_of_lt q.isLt v.isLt
    let enc' := Minimap.replace testScheme testEnc0 xOld xNew (q.val * 7 + v.val) hv hxOld hxNew
    ∃ x y : Data r,
      x.regs ∘ src =
        WordEncoding.encode (testRepCtx, (xOld.val, LeafEntry.mk xNew.val q.val v.val)) ∧
      memoryState frontier x = testRepState0 ∧
      ExecWithin 24 c x y (C * (memoryCost
        (minimapReplaceGenProg (testRepCtx, (xOld.val, ⟨xNew.val, q.val, v.val⟩)))
        testRepState0 + 1)) ∧
      LeafMinimapRep testMmEnv 2 (2 * 7) testScheme ⟨24, 48⟩ enc' y.mem ∧
      MinimapTablesRep testMmEnv (2 * 7) testScheme y.mem ∧
      MinimapTransRep testMmEnv testRepLayout testScheme y.mem ∧
      LeafCtxValid 24 2520 2 7 testMmCtx testScheme enc' (memoryState frontier y) ∧
      Memory.WellFormed 24 (memoryState frontier y) ∧
      (memoryState frontier y).frontier = 121 ∧
      y.mem 120 = 42 ∧ y.mem ≠ x.mem ∧ y ≠ x := by
  intro hv enc'
  have hft := minimapReplace_framedTriple (ctx := testRepCtx) testRepCtxValid
    testRepState0_transRep (by decide) (Or.inl (by decide)) (Or.inl (by decide))
    testRepState0_wf xOld xNew hxOld hxNew q v
  have hpre : MinimapReplacePre 24
      (testRepCtx, (xOld.val, ⟨xNew.val, q.val, v.val⟩)) testRepState0 :=
    ⟨2520, 2, testScheme, testEnc0, testRepCtxValid, testRepState0_transRep, by decide,
      Or.inl (by decide), q.isLt, v.isLt, xOld.isLt, xNew.isLt, by decide, fun _ _ _ => hxNew⟩
  obtain ⟨x, y, _, hsrc, hms, hex, hm, _⟩ := hrun 24
    (testRepCtx, (xOld.val, ⟨xNew.val, q.val, v.val⟩)) testRepState0 hfit testRepState0_wf hpre
    hft.validHistory
  obtain ⟨hfr', hwf_t', hleaf', hbits'⟩ := hft.post
  have hmy : y.mem = ((Memory.spec 24).clientState testRepState0
      (minimapReplaceGenProg (testRepCtx, (xOld.val, ⟨xNew.val, q.val, v.val⟩)))).mem :=
    congrArg Memory.State.mem hm
  obtain ⟨htab', htr'⟩ := replace_tables_congr (fun off wd h1 h2 => hmy ▸ hbits' off wd h1 h2)
  have hwf' : Memory.WellFormed 24 (memoryState frontier y) := hm ▸ hwf_t'
  have hfr_y : (memoryState frontier y).frontier = 121 := by
    rw [hm, hfr']
    rfl
  have hctx' : LeafCtxValid 24 2520 2 7 testMmCtx testScheme enc' (memoryState frontier y) :=
    ⟨rfl, rfl, by decide, rfl, by decide, by decide, by decide, by decide, by decide, by decide,
      by
        rw [hm, hfr']
        decide,
      htab', show LeafMinimapRep testMmEnv 2 (2 * 7) testScheme ⟨24, 48⟩ enc' y.mem from
        hmy.symm ▸ hleaf'⟩
  have hmn : y.mem ≠ x.mem :=
    mem_ne_of_enc_ne
      ((show x.mem = testRepMem0 from congrArg Memory.State.mem hms).symm ▸ testRepState0_leafRep)
      (hmy.symm ▸ hleaf') hne
  exact ⟨x, y, hsrc, hms, hex, hmy.symm ▸ hleaf', htab', htr', hctx', hwf', hfr_y,
    (congrFun hmy 120).trans
      ((hft.modifies.2 120 (by decide) word120_not_in_frame).trans testRepState0_sentinel),
    hmn, fun heq => hmn (congrArg Data.mem heq)⟩

private theorem replace_active_case {r C rQ CQ : ℕ} {frontier : Fin r}
    {src : Fin (WordEncoding.width (MinimapReplaceCtx × (ℕ × LeafEntry))) → Fin r}
    {res : Fin (WordEncoding.width Unit) → Fin r} {c : Code .exact r} {fQ : Fin rQ}
    {srcQ : Fin (WordEncoding.width (MinimapLeafCtx × ℕ)) → Fin rQ}
    {resQ : Fin (WordEncoding.width MinimapQueryResult) → Fin rQ} {cQ : Code .exact rQ}
    (hdisjQ : ∀ i, resQ i ≠ fQ ∧ WordEncoding.width (MinimapLeafCtx × ℕ) ≤ (resQ i).val)
    (hrun : ∀ (w : ℕ) (d : MinimapReplaceCtx × (ℕ × LeafEntry)) (s : Memory.State),
      (∀ i, Fits w (WordEncoding.encode d i)) → Memory.WellFormed w s → MinimapReplacePre w d s →
      (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (minimapReplaceGenProg d)) →
      ∃ x y : Data r, x = mkTestData frontier s.frontier (WordEncoding.encode d) s.mem ∧
        x.regs ∘ src = WordEncoding.encode d ∧ memoryState frontier x = s ∧
        ExecWithin w c x y (C * (memoryCost (minimapReplaceGenProg d) s + 1)) ∧
        memoryState frontier y = (Memory.spec w).clientState s (minimapReplaceGenProg d) ∧
        ∀ i, y.regs (res i) =
          WordEncoding.encode ((Memory.spec w).clientResult s (minimapReplaceGenProg d)) i)
    (hrunQ : ∀ (w rInit : ℕ) (d : MinimapLeafCtx × ℕ) (s : Memory.State), Fits w rInit →
      (∀ i, Fits w (WordEncoding.encode d i)) → Memory.WellFormed w s → MinimapQueryPre w d s →
      (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (minimapQueryGenProg d)) →
      ∃ x y : Data rQ,
        x = mkTestDataWith fQ s.frontier rInit (WordEncoding.encode d) s.mem ∧
        x.regs ∘ srcQ = WordEncoding.encode d ∧ memoryState fQ x = s ∧
        ExecWithin w cQ x y (CQ * (memoryCost (minimapQueryGenProg d) s + 1)) ∧
        memoryState fQ y = (Memory.spec w).clientState s (minimapQueryGenProg d) ∧
        ∀ i, y.regs (resQ i) =
          WordEncoding.encode ((Memory.spec w).clientResult s (minimapQueryGenProg d)) i)
    (h0 : (0 : Fin 3) ∈ Minimap.activeSet testEnc0)
    (h2_er0 : (2 : Fin 3) ∉ (Minimap.activeSet testEnc0).erase 0) :
    let enc₁ := Minimap.replace testScheme testEnc0 0 2 11 (by decide) h0 h2_er0
    ∃ x y : Data r, x.regs ∘ src = WordEncoding.encode (testRepCtx, (0, LeafEntry.mk 2 1 4)) ∧
      memoryState frontier x = testRepState0 ∧
      ExecWithin 24 c x y
        (C * (memoryCost (minimapReplaceGenProg (testRepCtx, (0, ⟨2, 1, 4⟩))) testRepState0 + 1)) ∧
      LeafMinimapRep testMmEnv 2 (2 * 7) testScheme ⟨24, 48⟩ enc₁ y.mem ∧
      MinimapTablesRep testMmEnv (2 * 7) testScheme y.mem ∧
      MinimapTransRep testMmEnv testRepLayout testScheme y.mem ∧
      y.mem 120 = 42 ∧ y.mem ≠ x.mem ∧ y ≠ x ∧
      (∃ xq yq : Data rQ, xq.regs ∘ srcQ = WordEncoding.encode (testMmCtx, 2) ∧
        memoryState fQ xq = memoryState frontier y ∧
        ExecWithin 24 cQ xq yq
          (CQ * (memoryCost (minimapQueryGenProg (testMmCtx, 2)) (memoryState frontier y) + 1)) ∧
        yq.regs (resQ 0) = 1 ∧ yq.regs (resQ 1) = 1 ∧ yq.regs (resQ 2) = 4 ∧ yq ≠ xq) ∧
      (∃ xq yq : Data rQ, xq.regs ∘ srcQ = WordEncoding.encode (testMmCtx, 0) ∧
        memoryState fQ xq = memoryState frontier y ∧
        ExecWithin 24 cQ xq yq
          (CQ * (memoryCost (minimapQueryGenProg (testMmCtx, 0)) (memoryState frontier y) + 1)) ∧
        yq.regs (resQ 0) = 0 ∧ yq.regs (resQ 1) = 0 ∧ yq.regs (resQ 2) = 0 ∧ yq ≠ xq) ∧
      (∃ xq yq : Data rQ, xq.regs ∘ srcQ = WordEncoding.encode (testMmCtx, 1) ∧
        memoryState fQ xq = memoryState frontier y ∧
        ExecWithin 24 cQ xq yq
          (CQ * (memoryCost (minimapQueryGenProg (testMmCtx, 1)) (memoryState frontier y) + 1)) ∧
        yq.regs (resQ 0) = 1 ∧ yq.regs (resQ 1) = 0 ∧ yq.regs (resQ 2) = 5 ∧ yq ≠ xq) := by
  intro enc₁
  have hq2 : Minimap.query testScheme enc₁ 2 = some 11 := by
    dsimp only [enc₁]
    rw [Minimap.query_replace]
    simp
  have hq0 : Minimap.query testScheme enc₁ 0 = none := by
    dsimp only [enc₁]
    rw [Minimap.query_replace]
    simp
  have hq1 : Minimap.query testScheme enc₁ 1 = some 5 := by
    dsimp only [enc₁]
    rw [Minimap.query_replace, Function.update_of_ne (by decide),
      Function.update_of_ne (by decide), testEnc0_query 1]
    rfl
  have hne₁ : testEnc0 ≠ enc₁ := fun h => by
    have := congrArg (fun e => Minimap.query testScheme e 2) h
    rw [testEnc0_query 2, hq2] at this
    cases this
  obtain ⟨x, y, hsrc, hms, hex, hleaf₁, htab₁, htr₁, hctx₁, hwf₁, _, hsent₁, hmn₁, hne_xy⟩ :=
    run_replace_ok hrun ⟨0, by decide⟩ ⟨2, by decide⟩ h0 h2_er0 ⟨1, by decide⟩ ⟨4, by decide⟩
      (fun i => by fin_cases i <;> decide) hne₁
  refine ⟨x, y, hsrc, hms, hex, hleaf₁, htab₁, htr₁, hsent₁, hmn₁, hne_xy, ?_, ?_, ?_⟩
  · exact query_check_one hdisjQ hrunQ hctx₁ hwf₁ 2 0 1 1 4 (by decide) (by decide)
      (by
        change (match (Minimap.queryFin testScheme enc₁ 2).map finProdFinEquiv.symm with
          | none => MinimapQueryResult.mk 0 0 0
          | some (q, v) => MinimapQueryResult.mk 1 q.val v.val) = _
        rw [queryFin_eq_of_query (by decide) hq2, Option.map_some,
          show finProdFinEquiv.symm (⟨11, by decide⟩ : Fin (2 * 7)) =
              (⟨1, by decide⟩, ⟨4, by decide⟩) by
            apply finProdFinEquiv.injective
            rw [Equiv.apply_symm_apply]
            decide])
  · have hnone : Minimap.queryFin testScheme enc₁ 0 = none := by
      cases hq : Minimap.queryFin testScheme enc₁ 0 with
      | none => rfl
      | some w => simp [Minimap.query, hq] at hq0
    exact query_check_one hdisjQ hrunQ hctx₁ hwf₁ 0 1 0 0 0 (by decide) (by decide)
      (by
        change (match (Minimap.queryFin testScheme enc₁ 0).map finProdFinEquiv.symm with
          | none => MinimapQueryResult.mk 0 0 0
          | some (q, v) => MinimapQueryResult.mk 1 q.val v.val) = _
        rw [hnone]
        rfl)
  · exact query_check_one hdisjQ hrunQ hctx₁ hwf₁ 1 0 1 0 5 (by decide) (by decide)
      (by
        change (match (Minimap.queryFin testScheme enc₁ 1).map finProdFinEquiv.symm with
          | none => MinimapQueryResult.mk 0 0 0
          | some (q, v) => MinimapQueryResult.mk 1 q.val v.val) = _
        rw [queryFin_eq_of_query (by decide) hq1, Option.map_some,
          show finProdFinEquiv.symm (⟨5, by decide⟩ : Fin (2 * 7)) =
              (⟨0, by decide⟩, ⟨5, by decide⟩) by
            apply finProdFinEquiv.injective
            rw [Equiv.apply_symm_apply]
            decide])

/-- Shared-code native `ExecWithin 24` (`¬ReadsWidth`) for `minimapReplaceGenProg` and post-replace
`minimapQueryGenProg` at `U' = 3, n' = 2, Q = 2, V = 7`, exercising active replacement
`0 → 2 ↦ (1, 4)` (`rOld = 0 < rNew = 1` with slot relocation of surviving key `1`),
zero-relocation boundary `0 → 0 ↦ (0, 6)`, and absent-key `2` no-op. -/
theorem test_native_minimap_replace_shared_code :
    ∃ (ctx : MinimapReplaceCtx) (s₀ : Memory.State)
      (scheme : DynamicMatching.Scheme ctx.leaf.env.uLeaf ctx.leaf.env.nLeaf)
      (enc₀ enc₁ enc₂ : Minimap.FixedEncoded ctx.leaf.env.uLeaf ctx.leaf.env.nLeaf (2 * 7))
      (r C rQ CQ : ℕ) (frontier : Fin r) (src : Fin 25 → Fin r) (c : Code .exact r)
      (fQ : Fin rQ) (srcQ : Fin 17 → Fin rQ) (resQ : Fin 3 → Fin rQ) (cQ : Code .exact rQ),
      ctx.leaf.env.uLeaf = 3 ∧ ctx.leaf.env.nLeaf = 2 ∧ ¬c.ReadsWidth ∧ ¬cQ.ReadsWidth ∧
      LeafMinimapRep ctx.leaf.env 2 (2 * 7) scheme ctx.leaf.loc enc₀ s₀.mem ∧ s₀.mem 120 = 42 ∧
      (∃ x y : Data r, x.regs ∘ src = WordEncoding.encode (ctx, (0, LeafEntry.mk 2 1 4)) ∧
        memoryState frontier x = s₀ ∧
        ExecWithin 24 c x y
          (C * (memoryCost (minimapReplaceGenProg (ctx, (0, ⟨2, 1, 4⟩))) s₀ + 1)) ∧
        LeafMinimapRep ctx.leaf.env 2 (2 * 7) scheme ctx.leaf.loc enc₁ y.mem ∧
        MinimapTablesRep ctx.leaf.env (2 * 7) scheme y.mem ∧
        MinimapTransRep ctx.leaf.env ctx.layout scheme y.mem ∧
        y.mem 120 = 42 ∧ y.mem ≠ x.mem ∧ y ≠ x ∧
        (∃ xq yq : Data rQ, xq.regs ∘ srcQ = WordEncoding.encode (ctx.leaf, 2) ∧
          memoryState fQ xq = memoryState frontier y ∧
          ExecWithin 24 cQ xq yq
            (CQ * (memoryCost (minimapQueryGenProg (ctx.leaf, 2)) (memoryState frontier y) + 1)) ∧
          yq.regs (resQ 0) = 1 ∧ yq.regs (resQ 1) = 1 ∧ yq.regs (resQ 2) = 4 ∧ yq ≠ xq) ∧
        (∃ xq yq : Data rQ, xq.regs ∘ srcQ = WordEncoding.encode (ctx.leaf, 0) ∧
          memoryState fQ xq = memoryState frontier y ∧
          ExecWithin 24 cQ xq yq
            (CQ * (memoryCost (minimapQueryGenProg (ctx.leaf, 0)) (memoryState frontier y) + 1)) ∧
          yq.regs (resQ 0) = 0 ∧ yq.regs (resQ 1) = 0 ∧ yq.regs (resQ 2) = 0 ∧ yq ≠ xq) ∧
        (∃ xq yq : Data rQ, xq.regs ∘ srcQ = WordEncoding.encode (ctx.leaf, 1) ∧
          memoryState fQ xq = memoryState frontier y ∧
          ExecWithin 24 cQ xq yq
            (CQ * (memoryCost (minimapQueryGenProg (ctx.leaf, 1)) (memoryState frontier y) + 1)) ∧
          yq.regs (resQ 0) = 1 ∧ yq.regs (resQ 1) = 0 ∧ yq.regs (resQ 2) = 5 ∧ yq ≠ xq)) ∧
      (∃ x y : Data r, x.regs ∘ src = WordEncoding.encode (ctx, (0, LeafEntry.mk 0 0 6)) ∧
        memoryState frontier x = s₀ ∧
        ExecWithin 24 c x y
          (C * (memoryCost (minimapReplaceGenProg (ctx, (0, ⟨0, 0, 6⟩))) s₀ + 1)) ∧
        LeafMinimapRep ctx.leaf.env 2 (2 * 7) scheme ctx.leaf.loc enc₂ y.mem ∧
        MinimapTablesRep ctx.leaf.env (2 * 7) scheme y.mem ∧
        MinimapTransRep ctx.leaf.env ctx.layout scheme y.mem ∧
        y.mem 120 = 42 ∧ y.mem ≠ x.mem ∧ y ≠ x) ∧
      (∃ x y : Data r, x.regs ∘ src = WordEncoding.encode (ctx, (2, LeafEntry.mk 2 0 6)) ∧
        memoryState frontier x = s₀ ∧
        ExecWithin 24 c x y
          (C * (memoryCost (minimapReplaceGenProg (ctx, (2, ⟨2, 0, 6⟩))) s₀ + 1)) ∧
        memoryState frontier y = s₀ ∧ y.mem 120 = 42) := by
  have hact : Minimap.activeSet testEnc0 = subSetOf 2 := by
    rw [testEnc0, Minimap.activeSet_encode]
    exact testDict0_dom
  have h0_mem : (0 : Fin 3) ∈ Minimap.activeSet testEnc0 := by
    rw [hact]
    decide
  have h2_er0 : (2 : Fin 3) ∉ (Minimap.activeSet testEnc0).erase 0 := by
    rw [hact]
    decide
  have h0_er0 : (0 : Fin 3) ∉ (Minimap.activeSet testEnc0).erase 0 := by
    rw [hact]
    decide
  have h2_nm : (2 : Fin 3) ∉ Minimap.activeSet testEnc0 := by
    rw [hact]
    decide
  obtain ⟨r, C, frontier, src, res, c, hnw, hrun⟩ := runNativeShared realizes_minimapReplaceGen
  obtain ⟨rQ, CQ, fQ, srcQ, resQ, cQ, hnwQ, hdisjQ, hrunQ⟩ := run_query_bank
  have hne₂ : testEnc0 ≠ Minimap.replace testScheme testEnc0 0 0 6 (by decide) h0_mem h0_er0 :=
    fun h => by
      have hq := congrArg (fun e => Minimap.query testScheme e 0) h
      have hq_new : Minimap.query testScheme
          (Minimap.replace testScheme testEnc0 0 0 6 (by decide) h0_mem h0_er0) 0 = some 6 := by
        rw [Minimap.query_replace]
        simp
      rw [testEnc0_query 0, hq_new] at hq
      exact absurd hq (by decide)
  obtain ⟨x₂, y₂, hsrc₂, hms₂, hex₂, hleaf₂, htab₂, htr₂, _, _, _, hsent₂, hmn₂, hne₂_xy⟩ :=
    run_replace_ok hrun ⟨0, by decide⟩ ⟨0, by decide⟩ h0_mem h0_er0 ⟨0, by decide⟩ ⟨6, by decide⟩
      (fun i => by fin_cases i <;> decide) hne₂
  have hft_nm := minimapReplace_framedTriple_of_notMem (w := 24) (totalBits := 2520) (X := 2 * 7)
    (ctx := testRepCtx) (s := testRepState0) rfl (by decide) (by decide) (by decide)
    testRepState0_tabRep testEnc0.header testRepState0_leafRep.hdr_eq ⟨2, by decide⟩
    (Minimap.activeSet_eq_headerEquiv_symm testEnc0 ▸ h2_nm) ⟨2, 0, 6⟩
  have hpre_nm : MinimapReplacePre 24 (testRepCtx, (2, ⟨2, 0, 6⟩)) testRepState0 :=
    ⟨2520, 2, testScheme, testEnc0, testRepCtxValid, testRepState0_transRep, by decide,
      Or.inl (by decide), by decide, by decide, by decide, by decide, by decide,
      fun _ _ hm => absurd hm h2_nm⟩
  obtain ⟨xnm, ynm, _, hsrc_nm, hms_nm, hex_nm, hm_nm, _⟩ := hrun 24 (testRepCtx, (2, ⟨2, 0, 6⟩))
    testRepState0 (fun i => by fin_cases i <;> decide) testRepState0_wf hpre_nm hft_nm.validHistory
  exact ⟨testRepCtx, testRepState0, testScheme, testEnc0, _, _, r, C, rQ, CQ, frontier, src, c, fQ,
    srcQ, resQ, cQ, rfl, rfl, hnw, hnwQ, testRepState0_leafRep, testRepState0_sentinel,
    replace_active_case hdisjQ hrun hrunQ h0_mem h2_er0,
    ⟨x₂, y₂, hsrc₂, hms₂, hex₂, hleaf₂, htab₂, htr₂, hsent₂, hmn₂, hne₂_xy⟩,
    xnm, ynm, hsrc_nm, hms_nm, hex_nm, hm_nm.trans hft_nm.post,
    (congrArg (fun st => st.mem 120) (hm_nm.trans hft_nm.post)).trans testRepState0_sentinel⟩

private def swapCode : ℕ → ℕ | 0 => 1 | 1 => 4 | 2 => 10 | _ => 0

private def swapMem0 : ℕ → ℕ :=
  writeFieldArr 0 64 10 16 swapCode 3
    (writeLeafSlot 0 32 32 16
      (writeLeafSlot 0 0 32 16 (fun a => if a = 20 then 42 else 0) 12345 54321) 11111 22222)

private theorem swapState0_wf : Memory.WellFormed 16 ⟨swapMem0, 21⟩ :=
  ⟨by decide, writeFieldArr_lt_two_pow (by decide) (writeLeafSlot_lt_two_pow (by decide)
    (writeLeafSlot_lt_two_pow (by decide) fun x => by split_ifs <;> decide))⟩

private theorem swapSlot_read (b : ℕ) (hb : b < 2) :
    readLeafSlotVal 0 (b * 32) 32 16 swapMem0 =
      if b = 0 then 12345 + 54321 * 2 ^ 16 else 11111 + 22222 * 2 ^ 16 := by
  have hd : ∀ off k, b * 32 ≤ off → off + k ≤ b * 32 + 32 →
      readBitsAt 0 off k 16 swapMem0 = readBitsAt 0 off k 16
        (writeLeafSlot 0 32 32 16 (writeLeafSlot 0 0 32 16
          (fun a => if a = 20 then 42 else 0) 12345 54321) 11111 22222) :=
    fun off k _ _ => readBitsAt_writeFieldArr_of_disjoint (by decide) (Or.inl (by omega))
  dsimp only [readLeafSlotVal, readLeafSlot]
  rw [ite_eq_right (by decide), ite_eq_right (by decide), hd (b * 32) 16 (by omega) (by omega),
    hd (b * 32 + 16) 16 (by omega) (by omega)]
  rcases show b = 0 ∨ b = 1 by omega with rfl | rfl
  · rw [ite_eq_left rfl]
    change readLeafSlotVal 0 0 32 16 _ = _
    dsimp only [readLeafSlotVal]
    rw [readLeafSlot_writeLeafSlot_of_disjoint (by decide) (Or.inr (by decide)),
      readLeafSlot_writeLeafSlot_self (by decide) (by decide) (by decide)]
  · rw [ite_eq_right (by decide)]
    change readLeafSlotVal 0 32 32 16 _ = _
    dsimp only [readLeafSlotVal]
    rw [readLeafSlot_writeLeafSlot_self (by decide) (by decide) (by decide)]

private theorem swapMem0_sentinel : swapMem0 20 = 42 := by
  dsimp only [swapMem0]
  rw [writeFieldArr_outside (totalBits := 104) (by decide) (by decide) (by decide) (by decide)]
  dsimp only [writeLeafSlot]
  rw [ite_eq_right (by decide), ite_eq_right (by decide),
    writeBitsAt_outside (totalBits := 104) (by decide) (by decide) _ _ (by decide),
    writeBitsAt_outside (totalBits := 104) (by decide) (by decide) _ _ (by decide),
    ite_eq_right (by decide), ite_eq_right (by decide),
    writeBitsAt_outside (totalBits := 104) (by decide) (by decide) _ _ (by decide),
    writeBitsAt_outside (totalBits := 104) (by decide) (by decide) _ _ (by decide)]
  decide

private abbrev swapArgs : RelocArgs := ⟨16, 0, 2, 4, 64, 32, 0, 0⟩

/-- Boundary `memBits = 2 * w = 32` native `ExecWithin 16` (`¬ReadsWidth`) 3-op 2-cycle slot swap
(`op ∈ {0, 1, 2}`) on `minimapRelocLoopProg`. -/
theorem test_native_minimap_relocLoop_two_word_slot :
    ∃ (args : RelocArgs) (s₀ : Memory.State) (r C : ℕ) (frontier : Fin r)
      (src : Fin 12 → Fin r) (c : Code .exact r) (x y : Data r),
      args.memBits = 2 * 16 ∧ ¬c.ReadsWidth ∧
      readLeafSlotVal 0 0 32 16 s₀.mem = 12345 + 54321 * 2 ^ 16 ∧
      readLeafSlotVal 0 32 32 16 s₀.mem = 11111 + 22222 * 2 ^ 16 ∧ s₀.mem 20 = 42 ∧
      x.regs ∘ src = WordEncoding.encode ((args, RelocState.mk 0 0 0), 3) ∧
      memoryState frontier x = s₀ ∧
      ExecWithin 16 c x y
        (C * (memoryCost (minimapRelocLoopProg ((args, ⟨0, 0, 0⟩), 3)) s₀ + 1)) ∧
      readLeafSlotVal 0 0 32 16 y.mem = 11111 + 22222 * 2 ^ 16 ∧
      readLeafSlotVal 0 32 32 16 y.mem = 12345 + 54321 * 2 ^ 16 ∧
      y.mem 20 = 42 ∧ y.mem ≠ x.mem ∧ y ≠ x := by
  have hcode (t : ℕ) (ht : t < 3) :
      readBitsAt 0 (64 + (0 * (2 * 2) + t) * (2 + 2 * 4)) (2 + 2 * 4) 16 swapMem0 = swapCode t := by
    rw [show 0 * (2 * 2) + t = t by omega, show 2 + 2 * 4 = 10 by decide]
    exact readBitsAt_writeFieldArr_self (by decide) (fun j hj => by interval_cases j <;> decide) ht
  have hrv : RelocValid 16 104 3 swapArgs ⟨swapMem0, 21⟩ :=
    ⟨rfl, by decide, by decide, by decide, by decide, by decide, by decide, Or.inl (by decide),
      swapState0_wf, by decide, fun t ht => by
        dsimp only [swapArgs]
        rw [hcode t ht]
        interval_cases t <;> decide⟩
  have hft := minimapRelocLoop_framedTriple hrv
  obtain ⟨r, C, frontier, src, _, c, hnw, hrun⟩ := runNativeShared realizes_minimapRelocLoop
  obtain ⟨x, y, _, hsrc, hms, hex, hm, _⟩ := hrun 16 ((swapArgs, ⟨0, 0, 0⟩), 3) ⟨swapMem0, 21⟩
    (fun i => by fin_cases i <;> decide) swapState0_wf
    (iterationSafe_minimapRelocLoop hrv (by decide)) hft.validHistory
  have hmy : y.mem = ((Memory.spec 16).clientState ⟨swapMem0, 21⟩
      (minimapRelocLoopProg ((swapArgs, ⟨0, 0, 0⟩), 3))).mem := congrArg Memory.State.mem hm
  have hy_sl (b : ℕ) (hb : b < 2) : readLeafSlotVal 0 (0 + b * 32) 32 16 y.mem =
      (evalRelocOps 2 swapCode 3 0
        (fun i => readLeafSlotVal 0 (0 + i * 32) 32 16 swapMem0, 0)).1 b := by
    rw [(congrArg (fun m => readLeafSlotVal 0 (0 + b * 32) 32 16 m) hmy).trans
      (hft.post.2.2.2 b hb)]
    dsimp only [evalRelocOps]
    rw [hcode 0 (by decide), hcode 1 (by decide), hcode 2 (by decide)]
  have hev (f : ℕ → ℕ) : (evalRelocOps 2 swapCode 3 0 (f, 0)).1 0 = f 1 ∧
      (evalRelocOps 2 swapCode 3 0 (f, 0)).1 1 = f 0 := by
    dsimp only [evalRelocOps, decodeRelocOp, evalRelocStep, swapCode]
    simp [Function.update]
  have hs0 : readLeafSlotVal 0 0 32 16 swapMem0 = 12345 + 54321 * 2 ^ 16 :=
    swapSlot_read 0 (by decide)
  have hs1 : readLeafSlotVal 0 32 32 16 swapMem0 = 11111 + 22222 * 2 ^ 16 :=
    swapSlot_read 1 (by decide)
  have hy0 : readLeafSlotVal 0 0 32 16 y.mem = 11111 + 22222 * 2 ^ 16 := by
    simpa [hs1] using (hy_sl 0 (by decide)).trans (hev _).1
  have hy1 : readLeafSlotVal 0 32 32 16 y.mem = 12345 + 54321 * 2 ^ 16 := by
    simpa [hs0] using (hy_sl 1 (by decide)).trans (hev _).2
  have h20 : (20 : ℕ) ∉ Set.Ico 0 (0 + packedWords 104 1 16) := fun h => by
    rw [Set.mem_Ico] at h
    unfold packedWords at h
    omega
  have hmn : y.mem ≠ x.mem := fun heq => by
    have := heq.trans (congrArg Memory.State.mem hms)
    rw [this, hs0] at hy0
    omega
  exact ⟨swapArgs, ⟨swapMem0, 21⟩, r, C, frontier, src, c, x, y, rfl, hnw, hs0, hs1,
    swapMem0_sentinel, hsrc, hms, hex, hy0, hy1,
    (congrFun hmy 20).trans ((hft.modifies.2 20 (by decide) h20).trans swapMem0_sentinel), hmn,
    fun heq => hmn (congrArg Data.mem heq)⟩

end CslibFrontierTests.DataStructure.WordRAM.SubconstantLeafMinimapReplace

section Regression14569

open Cslib.WordRAM.Realization Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Bitstream
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafMinimapReplace

example :
    Realizes .exact minimapRelocStepProg WordEncoding.encode WordEncoding.encode
      MinimapRelocStepPre (fun _ _ => 0) :=
  realizes_minimapRelocStep

example {w totalBits numOps : ℕ} {a : RelocArgs} {st : RelocState} {s₀ t : Memory.State}
    (hr : RelocValid w totalBits numOps a s₀)
    (hidx_num : st.idx < numOps) (hfr_t : t.frontier = s₀.frontier) (hwf_t : Memory.WellFormed w t)
    (hlo_lt : st.regLo < 2 ^ min a.memBits w) (hhi_lt : st.regHi < 2 ^ (a.memBits - w))
    (hbits : ∀ off width,
      (off + width ≤ a.slotsBitOff ∨ a.slotsBitOff + a.nLeaf * a.memBits ≤ off) →
      readBitsAt a.streamBase off width w t.mem = readBitsAt a.streamBase off width w s₀.mem) :
    Memory.WellFormed w ((Memory.spec w).clientState t (minimapRelocStepProg (a, st))) :=
  (minimapRelocStep_framedTriple hr hidx_num hfr_t hwf_t hlo_lt hhi_lt hbits).post.2.2.2.2.1

example (a : RelocArgs) (st : RelocState) (s₀ : Memory.State) :
    memoryCost (minimapRelocStepProg (a, st)) s₀ ≥ 0 := by
  dsimp only [minimapRelocStepProg]
  exact Nat.zero_le _

end Regression14569

end
