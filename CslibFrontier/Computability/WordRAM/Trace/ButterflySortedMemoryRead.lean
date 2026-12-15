/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.ButterflySortedMemoryCheck
public import CslibFrontier.Computability.WordRAM.Trace.ButterflyChronologicalPrepare
import all CslibFrontier.Computability.WordRAM.Trace.ButterflyMemory
import all CslibFrontier.Computability.WordRAM.Trace.ButterflySortedMemoryCheck
import CslibFrontier.Computability.WordRAM.Trace.ButterflyChronologicalGeometry
import CslibFrontier.Computability.WordRAM.RegisterCopy
import CslibFrontier.Computability.WordRAM.RegisterFrame
import Mathlib.Tactic.FinCases

/-!
# Native readers of the sorted memory payload

The program reads the tag, address, observed value and initial value of the
current event, plus the address and value of the preceding payload. Each
field is read at its own width and memory stays unchanged.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 14][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.SortedMemoryRead

open Layers SortedMemoryCheck Chronological.Prepare

private def scanFields : Code .exact 48 :=
  pairCode PackedFieldScan.code <| pairCode PackedFieldScan.code <|
    pairCode PackedFieldScan.code <| pairCode PackedFieldScan.code <|
      pairCode PackedFieldScan.code PackedFieldScan.code

private def gathered (x : Fin 6 → Data 8) : Data 48 :=
  BucketLaunch.pair (x 0) <| BucketLaunch.pair (x 1) <| BucketLaunch.pair (x 2) <|
    BucketLaunch.pair (x 3) <| BucketLaunch.pair (x 4) (x 5)

private def scanInput (cur prev a w : ℕ) (mem : ℕ → ℕ) : Data 48 :=
  BucketLaunch.pair (PackedFieldScan.initial cur 1 mem) <|
    BucketLaunch.pair (PackedFieldScan.initial (cur + 1) a mem) <|
      BucketLaunch.pair (PackedFieldScan.initial (cur + 1 + a) w mem) <|
        BucketLaunch.pair (PackedFieldScan.initial (cur + 1 + a + w) w mem) <|
          BucketLaunch.pair (PackedFieldScan.initial (prev + 1) a mem)
            (PackedFieldScan.initial (prev + 1 + a) w mem)

private def outputs : Fin 6 → Fin 48 := ![5, 13, 21, 29, 37, 45]

private def decoded (a w : ℕ) (current previous : BitString (Memory.fields a w)) : Fin 6 → ℕ :=
  ![(current 0).toNat, SortedMemoryCheck.decode (Memory.addr a w current),
    SortedMemoryCheck.decode (Memory.value a w current),
    SortedMemoryCheck.decode (Memory.initial a w current),
    SortedMemoryCheck.decode (Memory.addr a w previous),
    SortedMemoryCheck.decode (Memory.value a w previous)]

private theorem address_image {a w base : ℕ} (mem : ℕ → ℕ) (row : BitString (Memory.fields a w))
    (image : ∀ j : Fin (Memory.fields a w), mem (base + j.val) = (row j).toNat) :
    ∀ j : Fin a, mem (base + 1 + j.val) = (Memory.addr a w row j).toNat := by
  intro j
  simpa only [Memory.addr, Fin.val_succ, Fin.val_castAdd, Nat.add_comm j.val 1, Nat.add_assoc]
    using image (Fin.succ (Fin.castAdd (w + w) j))

private theorem value_image {a w base : ℕ} (mem : ℕ → ℕ) (row : BitString (Memory.fields a w))
    (image : ∀ j : Fin (Memory.fields a w), mem (base + j.val) = (row j).toNat) :
    ∀ j : Fin w, mem (base + 1 + a + j.val) = (Memory.value a w row j).toNat := by
  intro j
  simpa only [Memory.value, Fin.val_succ, Fin.val_natAdd, Fin.val_castAdd, Nat.add_assoc,
    Nat.add_left_comm 1 a, Nat.add_comm 1 j.val] using
      image (Fin.succ (Fin.natAdd a (Fin.castAdd w j)))

private theorem initial_image {a w base : ℕ} (mem : ℕ → ℕ) (row : BitString (Memory.fields a w))
    (image : ∀ j : Fin (Memory.fields a w), mem (base + j.val) = (row j).toNat) :
    ∀ j : Fin w, mem (base + 1 + a + w + j.val) = (Memory.initial a w row j).toNat := by
  intro j
  simpa only [Memory.initial, Fin.val_succ, Fin.val_natAdd, Nat.add_assoc,
    Nat.add_left_comm 1 a, Nat.add_left_comm 1 w, Nat.add_comm 1 j.val] using
      image (Fin.succ (Fin.natAdd a (Fin.natAdd w j)))

private theorem decode_tag (b : Bool) :
    SortedMemoryCheck.decode (fun _ : Fin 1 => b) = b.toNat := by
  cases b <;> decide

private theorem gather_exec {m a w cur prev : ℕ} (current previous : BitString (Memory.fields a w))
    (mem : ℕ → ℕ) (hCur : Fits m (cur + Memory.fields a w))
    (hPrev : Fits m (prev + Memory.fields a w))
    (tagWidth : 1 ≤ m) (addrWidth : a ≤ m) (wordWidth : w ≤ m)
    (hCurrent : ∀ j : Fin (Memory.fields a w), mem (cur + j.val) = (current j).toNat)
    (hPrevious : ∀ j : Fin (Memory.fields a w), mem (prev + j.val) = (previous j).toNat) :
    ∃ y, ExecWithin m scanFields (scanInput cur prev a w mem) y (22 * a + 33 * w + 23) ∧
      y.mem = mem ∧ ∀ i, y.regs (outputs i) = decoded a w current previous i := by
  have hCur' : Fits m (cur + (a + (w + w) + 1)) := hCur
  have hPrev' : Fits m (prev + (a + (w + w) + 1)) := hPrev
  have hTag : ∀ j : Fin 1, mem (cur + j.val) = (current 0).toNat := by
    intro j
    have h : j.val = 0 := by omega
    rw [h]
    exact hCurrent 0
  obtain ⟨x₀, run₀, mem₀, val₀, _⟩ := PackedFieldScan.exec_encoded (length := 1) cur mem
    (fun _ => current 0) (hCur'.of_le (by omega)) tagWidth hTag
  obtain ⟨x₁, run₁, mem₁, val₁, _⟩ := PackedFieldScan.exec_encoded (cur + 1) mem
    (Memory.addr a w current) (hCur'.of_le (by omega)) addrWidth
      (address_image mem current hCurrent)
  obtain ⟨x₂, run₂, mem₂, val₂, _⟩ := PackedFieldScan.exec_encoded (cur + 1 + a) mem
    (Memory.value a w current) (hCur'.of_le (by omega)) wordWidth (value_image mem current hCurrent)
  obtain ⟨x₃, run₃, mem₃, val₃, _⟩ := PackedFieldScan.exec_encoded (cur + 1 + a + w) mem
    (Memory.initial a w current) (hCur'.of_le (by omega)) wordWidth
      (initial_image mem current hCurrent)
  obtain ⟨x₄, run₄, mem₄, val₄, _⟩ := PackedFieldScan.exec_encoded (prev + 1) mem
    (Memory.addr a w previous) (hPrev'.of_le (by omega)) addrWidth
      (address_image mem previous hPrevious)
  obtain ⟨x₅, run₅, mem₅, val₅, _⟩ := PackedFieldScan.exec_encoded (prev + 1 + a) mem
    (Memory.value a w previous) (hPrev'.of_le (by omega)) wordWidth
      (value_image mem previous hPrevious)
  let y := gathered ![x₀, x₁, x₂, x₃, x₄, x₅]
  have run₄₅ := pair_exec run₄ run₅ rfl mem₄ mem₅
  have run₃₅ := pair_exec run₃ run₄₅ rfl mem₃ mem₄
  have run₂₅ := pair_exec run₂ run₃₅ rfl mem₂ mem₃
  have run₁₅ := pair_exec run₁ run₂₅ rfl mem₁ mem₂
  have run := pair_exec run₀ run₁₅ rfl mem₀ mem₁
  exact ⟨y, run.mono (by omega), mem₀, fun j => by
    fin_cases j
    · exact val₀.trans (decode_tag _)
    · exact val₁
    · exact val₂
    · exact val₃
    · exact val₄
    · exact val₅⟩

private abbrev sourceBank : Fin 48 → Fin 58 := Fin.castAdd 10
private abbrev checkBank : Fin 10 → Fin 58 := Fin.natAdd 48
private def source (i : Fin 6) : Fin 58 := sourceBank (outputs i)
private def argument : Fin 6 → Fin 10 := ![0, 2, 3, 4, 5, 6]
private def destination (i : Fin 6) : Fin 58 := checkBank (argument i)

private def loadArgs : Code .exact 58 :=
  copyBank source destination (checkBank SortedMemoryCheck.verdict)

/-- Read both physical payloads and compare the active read's value. -/
def code : Code .exact 58 :=
  .seq (scanFields.rename sourceBank) <| .seq loadArgs (SortedMemoryCheck.code.rename checkBank)

/-- The only independent branch argument is whether a preceding row exists. -/
def initial (cur prev a w : ℕ) (hasPrevious : Bool) (mem : ℕ → ℕ) : Data 58 :=
  BucketLaunch.pair (scanInput cur prev a w mem)
    (SortedMemoryCheck.initial false hasPrevious 0 0 0 0 0 mem)

/-- Exact verdict of the memory row check. -/
abbrev verdict : Fin 58 := Fin.natAdd 48 SortedMemoryCheck.verdict

/-- Read the actual six field images and check the sorted-memory predicate. On the first
row, the unused predecessor input may point to the current row. -/
theorem exec {m a w cur prev : ℕ} (current previous : BitString (Memory.fields a w))
    (hasPrevious : Bool) (mem : ℕ → ℕ) (hCur : Fits m (cur + Memory.fields a w))
    (hPrev : Fits m (prev + Memory.fields a w)) (tagWidth : 1 ≤ m)
    (addrWidth : a ≤ m) (wordWidth : w ≤ m) (hOne : Fits m 1)
    (hCurrent : ∀ j : Fin (Memory.fields a w), mem (cur + j.val) = (current j).toNat)
    (hPrevious : ∀ j : Fin (Memory.fields a w), mem (prev + j.val) = (previous j).toNat) :
    ∃ y, ExecWithin m code (initial cur prev a w hasPrevious mem) y (22 * a + 33 * w + 39) ∧
      y.mem = mem ∧ y.regs verdict ≤ 1 ∧ (y.regs verdict = 1 ↔
        Memory.check a w current (if hasPrevious then some previous else none)) := by
  obtain ⟨x, hx, hxm, hRead⟩ := gather_exec current previous mem hCur hPrev tagWidth addrWidth
    wordWidth hCurrent hPrevious
  let a₀ := initial cur prev a w hasPrevious mem
  let b := x.extend sourceBank a₀
  have hReadInj : sourceBank.Injective := Fin.castAdd_injective _ _
  have hCheckInj : checkBank.Injective := Fin.natAdd_injective _ _
  have ha : a₀.comap sourceBank = scanInput cur prev a w mem := by
    apply Data.ext
    · funext j
      simp only [a₀, initial, BucketLaunch.pair, Data.comap_regs, Fin.addCases_left]
    · rfl
  have runB : ExecWithin m (scanFields.rename sourceBank) a₀ b (22 * a + 33 * w + 23) :=
    (ha.symm ▸ hx).rename hReadInj
  have sep (i : Fin 48) (j : Fin 10) : sourceBank i ≠ checkBank j := by
    intro he
    have h := congrArg Fin.val he
    change i.val = 48 + j.val at h
    have := i.isLt
    omega
  have hd : destination.Injective := by
    change ∀ (i j : Fin 6), destination i = destination j → i = j
    decide
  obtain ⟨c, hc, hcm, hTransfer, hFrame⟩ := copyBank_exec (B := .exact)
    source destination (checkBank SortedMemoryCheck.verdict) hd
    (fun i j => sep (outputs i) (argument j)) m b
  have ready : c.comap checkBank = payloadInitial a w current previous hasPrevious mem := by
    apply Data.ext
    · funext j
      by_cases hj : ∃ i : Fin 6, argument i = j
      · obtain ⟨i, rfl⟩ := hj
        change c.regs (destination i) = _
        rw [hTransfer, source, Data.extend_regs_of_eq hReadInj x a₀ _ _ rfl, hRead]
        fin_cases i <;> rfl
      · rw [Data.comap_regs, hFrame _ (fun i he => hj ⟨i, hCheckInj he⟩),
          Data.extend_regs_of_forall_ne x a₀ _ (fun i => sep i j)]
        simp only [a₀, initial, BucketLaunch.pair, Fin.addCases_right]
        fin_cases j <;> first | rfl | exact False.elim (hj ⟨0, rfl⟩) |
          exact False.elim (hj ⟨1, rfl⟩) | exact False.elim (hj ⟨2, rfl⟩) |
          exact False.elim (hj ⟨3, rfl⟩) | exact False.elim (hj ⟨4, rfl⟩) |
          exact False.elim (hj ⟨5, rfl⟩)
    · exact hcm.trans hxm
  obtain ⟨d, hdRun, hdm, hdb, hdv⟩ := payload_exec current previous hasPrevious mem hOne
  let y := d.extend checkBank c
  have runY : ExecWithin m (SortedMemoryCheck.code.rename checkBank) c y 9 :=
    (ready.symm ▸ hdRun).rename hCheckInj
  have hv : y.regs verdict = d.regs SortedMemoryCheck.verdict :=
    Data.extend_regs_of_eq hCheckInj d c _ _ rfl
  exact ⟨y, (runB.seq (hc.seq runY)).mono (by omega), hdm, hv ▸ hdb, hv ▸ hdv⟩

/-- The six reader ends and the preceding-row presence flag. -/
@[expose] def pointer : Fin 7 → Fin 58 := ![0, 8, 16, 24, 32, 40, 49]

/-- Compute the exclusive end of each bit field independently. -/
@[expose] def pointerValue (cur prev a w : ℕ) (hasPrevious : Bool) : Fin 7 → ℕ :=
  ![cur + 1, cur + 1 + a, cur + 1 + a + w, cur + 1 + a + w + w,
    prev + 1 + a, prev + 1 + a + w, hasPrevious.toNat]

/-- A reader template requires exactly the installed row-dependent pointers and flag. -/
theorem pointer_regs (cur prev a w : ℕ) (hasPrevious : Bool) (mem : ℕ → ℕ) (i : Fin 7) :
    (initial cur prev a w hasPrevious mem).regs (pointer i) =
      pointerValue cur prev a w hasPrevious i := by
  fin_cases i <;> rfl

private theorem field_set (old base n : ℕ) (mem : ℕ → ℕ) :
    (PackedFieldScan.initial old n mem).set 0 (base + n) = PackedFieldScan.initial base n mem := by
  apply Data.ext
  · funext i
    fin_cases i <;> rfl
  · rfl

private theorem flag_set (bit : Bool) (mem : ℕ → ℕ) :
    (SortedMemoryCheck.initial false false 0 0 0 0 0 mem).set 1 bit.toNat =
      SortedMemoryCheck.initial false bit 0 0 0 0 0 mem := by
  apply Data.ext
  · funext i
    fin_cases i <;> rfl
  · rfl

private theorem initial_updates (cur prev a w : ℕ) (hasPrevious : Bool) (mem : ℕ → ℕ) :
    (((((((initial 0 0 a w false mem).set (pointer 0) (cur + 1)).set
      (pointer 1) (cur + 1 + a)).set (pointer 2) (cur + 1 + a + w)).set
      (pointer 3) (cur + 1 + a + w + w)).set (pointer 4) (prev + 1 + a)).set
      (pointer 5) (prev + 1 + a + w)).set (pointer 6) hasPrevious.toNat =
      initial cur prev a w hasPrevious mem := by
  change (((((((initial 0 0 a w false mem).set
    (Fin.castAdd 10 (Fin.castAdd 40 (0 : Fin 8))) (cur + 1)).set
    (Fin.castAdd 10 (Fin.natAdd 8 (Fin.castAdd 32 (0 : Fin 8)))) (cur + 1 + a)).set
    (Fin.castAdd 10 (Fin.natAdd 8 (Fin.natAdd 8 (Fin.castAdd 24 (0 : Fin 8)))))
      (cur + 1 + a + w)).set
    (Fin.castAdd 10 (Fin.natAdd 8 (Fin.natAdd 8 (Fin.natAdd 8 (Fin.castAdd 16 (0 : Fin 8))))))
      (cur + 1 + a + w + w)).set
    (Fin.castAdd 10 (Fin.natAdd 8 (Fin.natAdd 8 (Fin.natAdd 8 (Fin.natAdd 8
      (Fin.castAdd 8 (0 : Fin 8))))))) (prev + 1 + a)).set
    (Fin.castAdd 10 (Fin.natAdd 8 (Fin.natAdd 8 (Fin.natAdd 8 (Fin.natAdd 8
      (Fin.natAdd 8 (0 : Fin 8))))))) (prev + 1 + a + w)).set (Fin.natAdd 48 (1 : Fin 10))
      hasPrevious.toNat = _
  simp only [initial, scanInput, BucketLaunch.pair_set_left, BucketLaunch.pair_set_right,
    field_set, flag_set]

/-- Other reader registers depend only on field widths. -/
theorem pointer_frame (cur prev a w : ℕ) (hasPrevious : Bool) (mem : ℕ → ℕ) (j : Fin 58)
    (hj : ∀ i, pointer i ≠ j) :
    (initial cur prev a w hasPrevious mem).regs j = (initial 0 0 a w false mem).regs j := by
  rw [← initial_updates]
  simp only [Data.set_regs, Function.update_of_ne (hj 0).symm, Function.update_of_ne (hj 1).symm,
    Function.update_of_ne (hj 2).symm, Function.update_of_ne (hj 3).symm,
    Function.update_of_ne (hj 4).symm, Function.update_of_ne (hj 5).symm,
    Function.update_of_ne (hj 6).symm]

/-- Preparing the physical readers retains their common input memory. -/
@[simp] theorem initial_mem (cur prev a w : ℕ) (hasPrevious : Bool) (mem : ℕ → ℕ) :
    (initial cur prev a w hasPrevious mem).mem = mem := by
  rw [initial]
  rfl

/-- Install the two live payload locations and the predecessor flag from caller registers. -/
def load {s : ℕ} (args : Fin 7 → Fin s) : Code .exact (s + 58) :=
  copyBank (Fin.castAdd 58 ∘ args) (Fin.natAdd s ∘ pointer) (Fin.natAdd s verdict)

/-- Loading the seven reader arguments takes eight ticks and frames the caller memory. -/
theorem load_exec {m s cur prev a w : ℕ} (args : Fin 7 → Fin s) (x : Data s)
    (hasPrevious : Bool) (H : ∀ i, x.regs (args i) = pointerValue cur prev a w hasPrevious i) :
    ∃ y, ExecWithin m (load args)
        (BucketLaunch.pair x (initial 0 0 a w false x.mem)) y 8 ∧
      y.mem = x.mem ∧ y.comap (Fin.natAdd s) = initial cur prev a w hasPrevious x.mem := by
  let x₀ := BucketLaunch.pair x (initial 0 0 a w false x.mem)
  let left : Fin s → Fin (s + 58) := Fin.castAdd 58
  let right : Fin 58 → Fin (s + 58) := Fin.natAdd s
  have inj : right.Injective := Fin.natAdd_injective _ _
  have hPtr : pointer.Injective := by
    change ∀ (i j : Fin 7), pointer i = pointer j → i = j
    decide
  have sep (i : Fin s) (j : Fin 58) : left i ≠ right j := by
    intro he
    have h := congrArg Fin.val he
    change i.val = s + j.val at h
    have := i.isLt
    omega
  obtain ⟨y, hy, hm, hv, hf⟩ := copyBank_exec (B := .exact) (left ∘ args) (right ∘ pointer)
    (right verdict) (inj.comp hPtr) (fun i j => sep (args i) (pointer j)) m x₀
  refine ⟨y, hy, hm, Data.ext ?_ hm⟩
  funext j
  by_cases h : ∃ i, pointer i = j
  · obtain ⟨i, rfl⟩ := h
    change y.regs ((right ∘ pointer) i) = _
    rw [hv, Function.comp_apply, pointer_regs]
    simpa only [x₀, left, BucketLaunch.pair, Fin.addCases_left] using H i
  · have hn (i : Fin 7) : pointer i ≠ j := fun he => h ⟨i, he⟩
    change y.regs (right j) = _
    rw [hf _ (fun i e => hn i (inj e))]
    simpa only [x₀, right, BucketLaunch.pair, Fin.addCases_right] using
      (pointer_frame cur prev a w hasPrevious x.mem j hn).symm

end Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.SortedMemoryRead
