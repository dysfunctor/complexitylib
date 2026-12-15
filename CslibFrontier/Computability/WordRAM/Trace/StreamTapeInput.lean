/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.StreamTape
public import CslibFrontier.Computability.WordRAM.Trace.StreamWriterBatch
import all CslibFrontier.Computability.WordRAM.Trace.StreamWriterBatch
import CslibFrontier.Computability.WordRAM.SymbolicExec
import all CslibFrontier.Computability.WordRAM.Trace.StreamDispatch
import all CslibFrontier.Computability.WordRAM.Trace.StreamWriter
import all CslibFrontier.Computability.WordRAM.Trace.StreamTape

/-!
# The native writer reads the original public command tape

The input command pairs occupy a range below the job stream. The writer protects that
range at every tick, including after an invalid command. Thus the tag and payload loads
at each physical iteration read exactly the corresponding originally emitted slot.

* `dispatchData_protected` and `tapeData_protected`: memory below the output base is preserved.
* `initialTape_next`: the initialized native loop reads the indexed literal command pair.
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Jobs.Writer

open DispatchReg

/-- The checked writer uses only addresses at or above the reserved stream base. -/
structure OutputFloor (base : ℕ) (x : Data 19) : Prop where
  /-- The next free or payload cell is in the output region. -/
  cursor : base ≤ x.regs (bank Reg.cursor)
  /-- Any new chunk begins in the output region. -/
  limit : base ≤ x.regs (bank Reg.limit)
  /-- A live record's header is in the output region. -/
  header : x.regs active = 1 → base ≤ x.regs (bank Reg.header)

private theorem core_set_outer (x : Data 19) (r : Fin 19) (v : ℕ) (hr : r ∉ Set.range bank) :
    (x.set r v).comap bank = x.comap bank := by
  ext i : 2
  · change Function.update x.regs r v (bank i) = x.regs (bank i)
    rw [Function.update_of_ne (show bank i ≠ r from fun h => hr ⟨i, h⟩)]
  · rfl

private theorem outside_bank {r : Fin 19} (hr : 12 ≤ r.val) : r ∉ Set.range bank := by
  rintro ⟨i, hi⟩
  have he : i.val = r.val := congrArg Fin.val hi
  omega

private theorem openData_core (x : Data 19) :
    (openData x).comap bank = beginData (x.comap bank) := by
  rw [openData, restore_eq, core_set_outer _ _ _ (outside_bank (by decide)),
    Data.comap_extend bank.injective]

private theorem bitData_core (x : Data 19) :
    (bitData x).comap bank = appendData (x.comap bank) := by
  rw [bitData, restore_eq, Data.comap_extend bank.injective]

private theorem endData_core (x : Data 19) :
    (endData x).comap bank = closeData (x.comap bank) := by
  rw [endData, restore_eq, core_set_outer _ _ _ (outside_bank (by decide)),
    Data.comap_extend bank.injective]

private theorem core_begin_lower (base : ℕ) (x : Data 19) (h : OutputFloor base x) :
    base ≤ beginAddress (x.comap bank) := by
  unfold beginAddress
  split
  · exact h.limit
  · exact h.cursor

private theorem open_protected (base : ℕ) (x : Data 19) (h : OutputFloor base x) :
    OutputFloor base (openData x) ∧ ∀ a < base, (openData x).mem a = x.mem a := by
  have hstart := core_begin_lower base x h
  obtain ⟨hm, hh, hc, _, hl⟩ := beginData_fields (x.comap bank)
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · change base ≤ ((openData x).comap bank).regs Reg.cursor
    rw [openData_core, hc]
    omega
  · change base ≤ ((openData x).comap bank).regs Reg.limit
    rw [openData_core, hl]
    split <;> have hlim := h.limit <;> change base ≤ (x.comap bank).regs Reg.limit at hlim <;> omega
  · intro _
    change base ≤ ((openData x).comap bank).regs Reg.header
    rw [openData_core, hh]
    omega
  · intro a ha
    change ((openData x).comap bank).mem a = x.mem a
    rw [openData_core, hm, Data.comap_mem, Function.update_of_ne (by omega :
      a ≠ beginAddress (x.comap bank))]

private theorem append_protected (base : ℕ) (x : Data 19) (h : OutputFloor base x) :
    OutputFloor base (bitData x) ∧ ∀ a < base, (bitData x).mem a = x.mem a := by
  obtain ⟨hm, hc, _⟩ := appendData_fields (x.comap bank)
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · change base ≤ ((bitData x).comap bank).regs Reg.cursor
    rw [bitData_core, hc]
    exact h.cursor.trans (Nat.le_succ _)
  · change base ≤ ((bitData x).comap bank).regs Reg.limit
    rw [bitData_core]
    simpa [appendData, Function.update_of_ne, show Reg.limit ≠ Reg.cursor by decide,
      show Reg.limit ≠ Reg.len by decide] using h.limit
  · intro ha
    have ha' : x.regs active = 1 := by
      rw [bitData, restore_outer _ _ (outside_bank (by decide))] at ha
      exact ha
    change base ≤ ((bitData x).comap bank).regs Reg.header
    rw [bitData_core]
    simpa [appendData, Function.update_of_ne, show Reg.header ≠ Reg.cursor by decide,
      show Reg.header ≠ Reg.len by decide] using h.header ha'
  · intro a ha
    change ((bitData x).comap bank).mem a = x.mem a
    have hne : a ≠ (x.comap bank).regs Reg.cursor := Nat.ne_of_lt (ha.trans_le h.cursor)
    rw [bitData_core, hm, Data.comap_mem, Function.update_of_ne hne]

private theorem close_protected (base : ℕ) (x : Data 19) (h : OutputFloor base x)
    (ha : x.regs active = 1) :
    OutputFloor base (endData x) ∧ ∀ a < base, (endData x).mem a = x.mem a := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · change base ≤ ((endData x).comap bank).regs Reg.cursor
    rw [endData_core, closeData_reg _ _ (by decide) (by decide) (by decide)]
    exact h.cursor
  · change base ≤ ((endData x).comap bank).regs Reg.limit
    rw [endData_core, closeData_reg _ _ (by decide) (by decide) (by decide)]
    exact h.limit
  · simp [endData]
  · intro a ha'
    have hheader : a < (x.comap bank).regs Reg.header := ha'.trans_le (h.header ha)
    change ((endData x).comap bank).mem a = x.mem a
    rw [endData_core, closeData_mem, putBits_apply, ite_eq_left hheader, Data.comap_mem]

private theorem reject_protected (base : ℕ) (x : Data 19) (h : OutputFloor base x) :
    OutputFloor base (x.set failed 1) ∧ ∀ a < base, (x.set failed 1).mem a = x.mem a := by
  refine ⟨⟨?_, ?_, ?_⟩, fun _ _ => rfl⟩
  · change base ≤ ((x.set failed 1).comap bank).regs Reg.cursor
    rw [core_set_outer _ _ _ (outside_bank (by decide))]
    exact h.cursor
  · change base ≤ ((x.set failed 1).comap bank).regs Reg.limit
    rw [core_set_outer _ _ _ (outside_bank (by decide))]
    exact h.limit
  · intro ha
    change base ≤ ((x.set failed 1).comap bank).regs Reg.header
    rw [core_set_outer _ _ _ (outside_bank (by decide))]
    apply h.header
    simpa [Function.update_of_ne (show active ≠ failed by decide)] using ha

/-- Every command, including a malformed one, preserves memory below the output base. -/
theorem dispatchData_protected (base : ℕ) (x : Data 19) (h : OutputFloor base x) :
    OutputFloor base (dispatchData x) ∧ ∀ a < base, (dispatchData x).mem a = x.mem a := by
  unfold dispatchData
  split
  · exact ⟨h, fun _ _ => rfl⟩
  · split
    · split
      · exact open_protected base x h
      · exact reject_protected base x h
    · split
      · split
        · exact append_protected base x h
        · exact reject_protected base x h
      · split
        · split
          · rename_i ha
            exact close_protected base x h ha
          · exact reject_protected base x h
        · exact reject_protected base x h

open TapeReg

private theorem feed_protected (base : ℕ) (x : Data 23) (h : OutputFloor base (x.comap tapeBank)) :
    OutputFloor base ((readPairData x).comap tapeBank) := by
  have hc := h.cursor
  have hl := h.limit
  have hh := h.header
  constructor
  · wram_simp [Data.comap_regs, readPairData]
    exact hc
  · wram_simp [Data.comap_regs, readPairData]
    exact hl
  · wram_simp [Data.comap_regs, readPairData]
    exact hh

/-- The fixed command tape loop preserves the whole input region while writing the output. -/
theorem tapeData_protected (k base : ℕ) (x : Data 23) (h : OutputFloor base (x.comap tapeBank)) :
    OutputFloor base ((tapeData k x).comap tapeBank) ∧
      ∀ a < base, (tapeData k x).mem a = x.mem a := by
  induction k generalizing x with
  | zero => exact ⟨h, fun _ _ => rfl⟩
  | succ k ih =>
    obtain ⟨hnext, hmem⟩ := dispatchData_protected base ((readPairData x).comap tapeBank)
      (feed_protected base x h)
    have hstep : OutputFloor base ((tapeStep x).comap tapeBank) := by rwa [tapeStep_handler]
    obtain ⟨hfin, hrest⟩ := ih (tapeStep x) hstep
    refine ⟨hfin, fun a ha => (hrest a ha).trans ?_⟩
    have he := congrArg (fun d : Data 19 => d.mem a) (tapeStep_handler x)
    exact he.trans (hmem a ha)

/-- When both input columns lie below the stream base, the words read at a tick are exactly
those of the original input tape, regardless of the preceding commands. -/
theorem readPairData_original (k base : ℕ) (x : Data 23)
    (h : OutputFloor base (x.comap tapeBank)) (hr : x.regs address + 2 * k + 1 < base) :
    let current := tapeData k x
    (readPairData current).regs (tapeBank mode) = x.mem (x.regs address + 2 * k) ∧
    (readPairData current).regs (tapeBank (bank Reg.payload)) =
      x.mem (x.regs address + 2 * k + 1) := by
  obtain ⟨_, hmem⟩ := tapeData_protected k base x h
  obtain ⟨ha, _⟩ := tapeData_counters k x
  obtain ⟨htag, hbit, _⟩ := readPairData_fields (tapeData k x)
  refine ⟨?_, ?_⟩
  · rw [htag, ha, hmem _ (by omega)]
  · rw [hbit, ha, hmem _ hr]

/-- The payload word in a tape pair, with zero in slots that carry no appended bit. -/
def commandPayload : Option Command → ℕ
  | some (.bit b) => b.toNat
  | _ => 0

/-- Consecutive tag and payload words for the emitted slots. -/
def commandTape : List (Option Command) → List ℕ
  | [] => []
  | c :: cs => commandTag c :: commandPayload c :: commandTape cs

/-- Each public slot provides exactly two words to the native writer. -/
theorem commandTape_length (commands : List (Option Command)) :
    (commandTape commands).length = 2 * commands.length := by
  induction commands with
  | nil => rfl
  | cons c cs ih => simp [commandTape, ih, Nat.mul_succ]

/-- The indexed pair in the literal command tape uses precisely that public slot. -/
theorem commandTape_pair (commands : List (Option Command)) (i : ℕ) (hi : i < commands.length) :
    (commandTape commands)[2 * i]? = some (commandTag commands[i]) ∧
    (commandTape commands)[2 * i + 1]? = some (commandPayload commands[i]) := by
  induction i generalizing commands with
  | zero =>
    cases commands with
    | nil => simp at hi
    | cons c cs => exact ⟨rfl, rfl⟩
  | succ i ih =>
    cases commands with
    | nil => simp at hi
    | cons c cs =>
      have hi' : i < cs.length := Nat.lt_of_succ_lt_succ hi
      simpa only [Nat.mul_succ, show ∀ a : ℕ, a + 2 + 1 = a + 1 + 1 + 1 from fun _ => rfl,
        commandTape, List.getElem?_cons_succ, List.getElem_cons_succ] using ih cs hi'

/-- Initialize the separate input tape cursor and the inactive, cleared stream writer. -/
def initialTape (n base input ticks : ℕ) (m : ℕ → ℕ) : Data 23 :=
  ⟨Fin.append (Fin.append (initialWriter n base m).regs ![0, 0, n.sqrt, 0, 0, 2, 3])
    ![input, ticks, 1, 0], m⟩

/-- The pinned writer state starts in its output region, with no pending header. -/
theorem initialTape_floor (n base input ticks : ℕ) (m : ℕ → ℕ) :
    OutputFloor base ((initialTape n base input ticks m).comap tapeBank) := by
  refine ⟨le_rfl, ?_, ?_⟩
  · change base ≤ base + n / 8
    omega
  · change 0 = 1 → base ≤ 0
    simp

/-- A native tape iteration loads exactly the typed command of the corresponding public slot
from the initial memory, provided the input lies below the stream's output base. -/
theorem initialTape_next (n base input : ℕ) (commands : List (Option Command)) (m : ℕ → ℕ)
    (hsep : input + 2 * commands.length ≤ base)
    (hmem : ∀ j < 2 * commands.length, m (input + j) = (commandTape commands)[j]?.getD 0)
    (i : ℕ) (hi : i < commands.length) :
    let x := initialTape n base input commands.length m
    let loaded := readPairData (tapeData i x)
    loaded.regs (tapeBank mode) = commandTag commands[i] ∧
      loaded.regs (tapeBank (bank Reg.payload)) = commandPayload commands[i] := by
  let x := initialTape n base input commands.length m
  have hs : x.regs address + 2 * i + 1 < base := by
    change input + 2 * i + 1 < base
    omega
  obtain ⟨hmode, hbit⟩ := readPairData_original i base x (initialTape_floor ..) hs
  have htag : x.mem (x.regs address + 2 * i) = commandTag commands[i] := by
    change m (input + 2 * i) = _
    rw [hmem _ (by omega), (commandTape_pair commands i hi).1]
    rfl
  have hpayload : x.mem (x.regs address + 2 * i + 1) = commandPayload commands[i] := by
    change m (input + 2 * i + 1) = _
    rw [Nat.add_assoc input, hmem _ (by omega), (commandTape_pair commands i hi).2]
    rfl
  exact ⟨hmode.trans htag, hbit.trans hpayload⟩

end Cslib.WordRAM.RegisterTrace.Jobs.Writer
