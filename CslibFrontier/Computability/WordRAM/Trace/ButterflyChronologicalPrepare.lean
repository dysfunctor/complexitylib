/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.ButterflyChronologicalHeader
public import CslibFrontier.Computability.WordRAM.Trace.ButterflyChronologicalOperand
public import CslibFrontier.Computability.WordRAM.Trace.ButterflyChronologicalDatapath
import all CslibFrontier.Computability.WordRAM.Trace.ButterflyChronologicalHeader
import all CslibFrontier.Computability.WordRAM.Trace.ButterflyChronologicalOperand
import all CslibFrontier.Computability.WordRAM.Trace.ButterflyChronologicalFetch
import all CslibFrontier.Computability.WordRAM.Trace.ButterflyChronologicalDatapath
import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.RegisterFrame
import Mathlib.Tactic.FinCases

/-!
# Prepare a chronological datapath from the physical port buffers

The private code reads the predecessor header, the three native operands, and
the current binary/load slot. It installs the resulting words into the live
registers of the chronological datapath without changing the physical packet.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 14][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Chronological.Prepare

open Layers Clock

/-- Sequence routines over separate register banks and common memory. -/
def pairCode {r s : ℕ} (p : Code .exact r) (q : Code .exact s) :
    Code .exact (r + s) :=
  .seq (p.rename (Fin.castAdd s)) (q.rename (Fin.natAdd r))

/-- Run on the left register bank of a pair while retaining the right bank. -/
theorem run_left {m r s T : ℕ} {p : Code .exact r} {x y : Data r}
    (q : Data s) (h : ExecWithin m p x y T) :
    ExecWithin m (p.rename (Fin.castAdd s))
      (BucketLaunch.pair x q) (BucketLaunch.pair y q) T := by
  have inj : (Fin.castAdd s : Fin r → Fin (r + s)).Injective := Fin.castAdd_injective _ _
  have ha : (BucketLaunch.pair x q).comap (Fin.castAdd s) = x :=
    Data.ext (funext fun _ => by simp [BucketLaunch.pair]) rfl
  have hb : y.extend (Fin.castAdd s) (BucketLaunch.pair x q) = BucketLaunch.pair y q :=
    Data.ext (funext <| Fin.addCases
      (fun i => by simpa [BucketLaunch.pair] using Data.extend_regs_of_eq inj y _ i _ rfl)
      (fun i => by
        rw [Data.extend_regs_of_forall_ne y _ _ (fun l => Fin.castAdd_ne_natAdd l i)]
        simp [BucketLaunch.pair])) rfl
  exact hb ▸ (ha.symm ▸ h).rename inj

/-- The paired read-only routines preserve the other bank across each call. -/
theorem pair_exec {m r s T U : ℕ} {p : Code .exact r} {q : Code .exact s}
    {a a' : Data r} {b b' : Data s}
    (ha : ExecWithin m p a a' T) (hb : ExecWithin m q b b' U)
    (hm : a.mem = b.mem) (hma : a'.mem = a.mem) (hmb : b'.mem = b.mem) :
    ExecWithin m (pairCode p q) (BucketLaunch.pair a b) (BucketLaunch.pair a' b') (T + U) := by
  have hr : (Fin.natAdd r : Fin s → Fin (r + s)).Injective := Fin.natAdd_injective _ _
  have next : (BucketLaunch.pair a' b).comap (Fin.natAdd r) = b :=
    Data.ext (funext fun _ => by simp [BucketLaunch.pair]) (hma.trans hm)
  have he : b'.extend (Fin.natAdd r) (BucketLaunch.pair a' b) = BucketLaunch.pair a' b' :=
    Data.ext (funext <| Fin.addCases
      (fun j => by
        rw [Data.extend_regs_of_forall_ne b' _ _ (fun l => (Fin.castAdd_ne_natAdd j l).symm)]
        simp [BucketLaunch.pair])
      (fun j => by simpa [BucketLaunch.pair] using Data.extend_regs_of_eq hr b' _ j _ rfl))
      (hmb.trans (hm.symm.trans hma.symm))
  exact he ▸ (run_left b ha).seq ((next.symm ▸ hb).rename hr)

private def gatherWith (lookup : Code .exact 7) : Code .exact 126 :=
  pairCode Header.code (pairCode (Operand.Fetched.codeWith lookup 0)
    (pairCode (Operand.Fetched.codeWith lookup 1)
      (pairCode (Operand.Fetched.codeWith lookup 2) Operand.Slot.code)))

private def gathered (header : Data 16) (a b c : Data 33) (slot : Data 11) : Data 126 :=
  BucketLaunch.pair header (BucketLaunch.pair a (BucketLaunch.pair b (BucketLaunch.pair c slot)))

private def gatherInput (r k w prev atSlot : ℕ) (mem : ℕ → ℕ) : Data 126 :=
  let operand := Operand.Fetched.initial prev r k w mem
  gathered (Header.initial prev k mem) operand operand operand (Operand.Slot.initial w atSlot mem)

private def gatherInputWith (dispatch : Fetch.Backend) (r k w prev atSlot : ℕ)
    (mem : ℕ → ℕ) : Data 126 :=
  let operand := Operand.Fetched.initialWith dispatch prev r k w mem
  gathered (Header.initial prev k mem) operand operand operand (Operand.Slot.initial w atSlot mem)

private def headerBank : Fin 16 → Fin 126 := Fin.castAdd 110
private def aBank : Fin 33 → Fin 126 := Fin.natAdd 16 ∘ Fin.castAdd 77
private def bBank : Fin 33 → Fin 126 := Fin.natAdd 49 ∘ Fin.castAdd 44
private def cBank : Fin 33 → Fin 126 := Fin.natAdd 82 ∘ Fin.castAdd 11
private def slotBank : Fin 11 → Fin 126 := Fin.natAdd 115

private def source : Fin 11 → Fin 126 :=
  ![aBank Operand.Fetched.opcode, aBank Operand.Fetched.index, bBank Operand.Fetched.index,
    cBank Operand.Fetched.index, aBank Operand.Fetched.value, bBank Operand.Fetched.value,
    cBank Operand.Fetched.value, slotBank Operand.Slot.bit, slotBank Operand.Slot.claim,
    headerBank Header.status, headerBank Header.value]

/-- The gather and installer use the chosen source of instruction records. -/
def codeWith (lookup : Code .exact 7) : Code .exact 177 :=
  .seq ((gatherWith lookup).rename (Fin.castAdd 51)) (Datapath.Install.code source)

/-- Initialize the two geometry registers of each serialized instruction reader. -/
def initialWith (dispatch : Fetch.Backend) (r k w prev atSlot : ℕ) (mem : ℕ → ℕ) : Data 177 :=
  BucketLaunch.pair (gatherInputWith dispatch r k w prev atSlot mem)
    (Datapath.Install.template w mem)

/-- Only the two physical addresses, register arity, and word widths are needed initially. -/
def initial (r k w prev atSlot : ℕ) (mem : ℕ → ℕ) : Data 177 :=
  BucketLaunch.pair (gatherInput r k w prev atSlot mem) (Datapath.Install.template w mem)

/-- Embedded dispatch uses the original prepared register layout. -/
theorem initialWith_embedded {q : ℕ} (p : List (Jobs.Instruction .exact q))
    (r k w prev atSlot : ℕ) (mem : ℕ → ℕ) :
    initialWith (Fetch.Backend.embedded p) r k w prev atSlot mem =
      initial r k w prev atSlot mem := by
  rw [initialWith, initial]
  rfl

/-- Reader registers whose initial values depend on the selected row addresses. -/
@[expose] def pointer : Fin 9 → Fin 177 := ![0, 8, 16, 31, 49, 64, 82, 97, 115]

/-- The three predecessor addresses and the exclusive end of the slot field. -/
@[expose] def pointerValue (k w prev atSlot : ℕ) : Fin 9 → ℕ :=
  ![prev + k, prev + k + k, prev + k + k, prev, prev + k + k, prev,
    prev + k + k, prev, atSlot + (w + 1)]

/-- The physical row-address coordinates are independent of the instruction lookup. -/
theorem pointer_regs_with (dispatch : Fetch.Backend) (r k w prev atSlot : ℕ) (mem : ℕ → ℕ)
    (i : Fin 9) :
    (initialWith dispatch r k w prev atSlot mem).regs (pointer i) =
      pointerValue k w prev atSlot i := by
  fin_cases i <;> rfl

private theorem pair_regs_eq {r s : ℕ} {a a' : Data r} {b b' : Data s} {i : Fin (r + s)}
    (hl : ∀ j, i = Fin.castAdd s j → a.regs j = a'.regs j)
    (hr : ∀ j, i = Fin.natAdd r j → b.regs j = b'.regs j) :
    (BucketLaunch.pair a b).regs i = (BucketLaunch.pair a' b').regs i := by
  induction i using Fin.addCases with
  | left j => simpa [BucketLaunch.pair] using hl j rfl
  | right j => simpa [BucketLaunch.pair] using hr j rfl

private theorem scan_frame (a b k : ℕ) (mem : ℕ → ℕ) (i : Fin 8) (hi : i ≠ 0) :
    (PackedFieldScan.initial a k mem).regs i = (PackedFieldScan.initial b k mem).regs i := by
  fin_cases i <;> first | rfl | exact False.elim (hi rfl)

private theorem step_ne {a b : ℕ} {f : Fin a → Fin b} {i : Fin b} {j : Fin a}
    (k : Fin a) (h : i = f j) (hne : i ≠ f k) : j ≠ k :=
  fun e => hne (h.trans (congrArg f e))

private theorem header_frame (a b k : ℕ) (mem : ℕ → ℕ) (i : Fin 16)
    (h₀ : i ≠ 0) (h₈ : i ≠ 8) :
    (Header.initial a k mem).regs i = (Header.initial b k mem).regs i :=
  pair_regs_eq (fun _ h => scan_frame a b k mem _ (step_ne 0 h h₀))
    (fun _ h => scan_frame (a + k) (b + k) k mem _ (step_ne 0 h h₈))

private theorem operand_frame (dispatch : Fetch.Backend) (a b r k w : ℕ) (mem : ℕ → ℕ) (i : Fin 33)
    (h₀ : i ≠ 0) (h₁₅ : i ≠ 15) :
    (Operand.Fetched.initialWith dispatch a r k w mem).regs i =
      (Operand.Fetched.initialWith dispatch b r k w mem).regs i :=
  pair_regs_eq
    (fun _ h => pair_regs_eq
      (fun _ h' => scan_frame (a + k) (b + k) k mem _ (step_ne 0 h' (step_ne 0 h h₀)))
      (fun _ _ => rfl))
    (fun j h => by
      have hj : j ≠ 0 := step_ne 0 h h₁₅
      fin_cases j <;> first | rfl | exact False.elim (hj rfl))

private theorem slot_frame (a b w : ℕ) (mem : ℕ → ℕ) (i : Fin 11) (h₀ : i ≠ 0) :
    (Operand.Slot.initial w a mem).regs i = (Operand.Slot.initial w b mem).regs i :=
  pair_regs_eq (fun _ h => scan_frame a b (w + 1) mem _ (step_ne 0 h h₀)) (fun _ _ => rfl)

/-- Address changes leave all other registers of the initialized datapath intact. -/
theorem initial_frame_with (dispatch : Fetch.Backend) (r k w a b s t : ℕ) (mem : ℕ → ℕ)
    (i : Fin 177) (away : ∀ j, pointer j ≠ i) :
    (initialWith dispatch r k w a s mem).regs i = (initialWith dispatch r k w b t mem).regs i :=
  pair_regs_eq (fun _ h =>
    pair_regs_eq
      (fun _ h' => header_frame a b k mem _
        (step_ne 0 h' (step_ne 0 h (away 0).symm))
        (step_ne 8 h' (step_ne 8 h (away 1).symm)))
      (fun _ h' => pair_regs_eq
        (fun _ h'' => operand_frame dispatch a b r k w mem _
          (step_ne 0 h'' (step_ne 0 h' (step_ne 16 h (away 2).symm)))
          (step_ne 15 h'' (step_ne 15 h' (step_ne 31 h (away 3).symm))))
        (fun _ h'' => pair_regs_eq
          (fun _ h₃ => operand_frame dispatch a b r k w mem _
            (step_ne 0 h₃ (step_ne 0 h'' (step_ne 33 h' (step_ne 49 h (away 4).symm))))
            (step_ne 15 h₃ (step_ne 15 h'' (step_ne 48 h' (step_ne 64 h (away 5).symm)))))
          (fun _ h₃ => pair_regs_eq
            (fun _ h₄ => operand_frame dispatch a b r k w mem _
              (step_ne 0 h₄ <| step_ne 0 h₃ <| step_ne 33 h'' <| step_ne 66 h' <|
                step_ne 82 h (away 6).symm)
              (step_ne 15 h₄ <| step_ne 15 h₃ <| step_ne 48 h'' <| step_ne 81 h' <|
                step_ne 97 h (away 7).symm))
            (fun _ h₄ => slot_frame s t w mem _
              (step_ne 0 h₄ <| step_ne 33 h₃ <| step_ne 66 h'' <| step_ne 99 h' <|
                step_ne 115 h (away 8).symm))))))
    (fun _ _ => rfl)

/-- The initialized reader bank retains the original memory. -/
@[simp] theorem initial_mem (r k w prev atSlot : ℕ) (mem : ℕ → ℕ) :
    (initial r k w prev atSlot mem).mem = mem := by
  rw [initial, gatherInput, gathered, Header.initial]
  rfl

/-- Initialization with serialized fetch retains all memory. -/
@[simp] theorem initial_mem_with (dispatch : Fetch.Backend) (r k w prev atSlot : ℕ)
    (mem : ℕ → ℕ) : (initialWith dispatch r k w prev atSlot mem).mem = mem := by
  rw [initialWith, gatherInputWith, gathered, Header.initial]
  rfl

/-- The actual physical predecessor and current slot determine every live input of the
installed datapath. The memory of the whole bucket is preserved. -/
theorem physical_exec_with {h low r k w base m : ℕ} (dispatch : Fetch.Backend)
    (p : List (Jobs.Instruction .exact r))
    (v : Position h) (o : Offset low) (fixedAt pre ticks : ℕ)
    (start : RowAdjacency.Row r k) (mem : ℕ → ℕ)
    (out inc : Bool → Clock.Port h low r k w → Bool) :
    let L := physical v low r k w base fixedAt pre ticks
    let P := RelayScan.physical v.1 low L.stride base
    let prev := L.previous o.val
    let atSlot := L.current o.val + (r + 2) * k
    let row := rowPart (predecessorTick v pre start out inc o)
    let pred : Registers r := ⟨(row .value).val, fun j => (row (.reg j)).val % 2 ^ w⟩
    let f := Action.boundedFields w (fields p[pred.pc]?)
    let slot := slotPart (terminalTick v out o)
    Fits m (r + 2) → Fits m (prev + (r + 2) * k) → Fits m (atSlot + (w + 1)) →
    k ≤ m → w + 1 ≤ m → Fits m (2 ^ w) →
    dispatch.Sound m p mem →
    (∀ b s, mem (P.outBase b + SlotDirection.ordinal s) = (out b s).toNat) →
    (∀ b s, mem (P.incBase b + SlotDirection.ordinal s) = (inc b s).toNat) →
    (∀ j : Fin ((r + 2) * k), mem (fixedAt + j.val) = (RowAdjacency.packedRow start j).toNat) →
    ∃ y, ExecWithin m (codeWith dispatch.program) (initialWith dispatch r k w prev atSlot mem) y
        (88 * k + 3 * dispatch.ticks + 11 * (w + 1) + 86) ∧ y.mem = mem ∧
      y.comap (Fin.natAdd 126) =
        Datapath.initial w (row .status).val (row .value).val f
          (PublicControl.register pred f.first) (PublicControl.register pred f.second)
          (PublicControl.register pred f.third) slot mem := by
  intro L P prev atSlot row pred f slot hR hPrev hSlot hk hw span sound ho hi hf
  let before := predecessorTick v pre start out inc o
  have hHeader := hPrev.of_le (show prev + k + k ≤ prev + (r + 2) * k by
    rw [Nat.add_assoc, ← Nat.two_mul]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right k (by omega : 2 ≤ r + 2)) _)
  obtain ⟨_, hp⟩ := fields_read (base := base) v fixedAt pre ticks start mem out inc ho hi hf o
  obtain ⟨d, hd, hdm, hds, hdv⟩ := Header.exec_row prev mem before hHeader hk hp
  obtain ⟨a, ha, ham, hav, hao, hai⟩ :=
    Operand.Fetched.exec_readback_with dispatch p 0 before mem hR hPrev hk span sound hp
  obtain ⟨b, hb, hbm, hbv, _, hbi⟩ :=
    Operand.Fetched.exec_readback_with dispatch p 1 before mem hR hPrev hk span sound hp
  obtain ⟨c, hc, hcm, hcv, _, hci⟩ :=
    Operand.Fetched.exec_readback_with dispatch p 2 before mem hR hPrev hk span sound hp
  obtain ⟨s, hs, hsm, hsb, hsv⟩ := Operand.Slot.physical_exec (base := base) v o
    fixedAt pre ticks mem out hSlot hw ho
  let g := gathered d a b c s
  have hGather : ExecWithin m (gatherWith dispatch.program)
      (gatherInputWith dispatch r k w prev atSlot mem) g
      (88 * k + 3 * dispatch.ticks + 11 * (w + 1) + 71) :=
    (pair_exec hd (pair_exec ha (pair_exec hb (pair_exec hc hs rfl hcm hsm) rfl hbm hcm)
      rfl ham hbm) rfl hdm ham).mono (by omega)
  have values (i : Fin 11) : g.regs (source i) = Datapath.Install.inputs (row .status).val
      (row .value).val f (PublicControl.register pred f.first)
      (PublicControl.register pred f.second) (PublicControl.register pred f.third) slot i := by
    fin_cases i <;>
      first | exact hao | exact hai | exact hbi | exact hci | exact hav | exact hbv
            | exact hcv | exact hsb | exact hsv | exact hds | exact hdv
  obtain ⟨y, hy, hyLeft, hyRight⟩ := Datapath.Install.exec (m := m) source g
    (row .status).val (row .value).val f (PublicControl.register pred f.first)
    (PublicControl.register pred f.second) (PublicControl.register pred f.third) slot values
  rw [show g.mem = mem from hdm] at hy
  exact ⟨y, ((run_left (Datapath.Install.template w mem) hGather).seq hy).mono (by omega),
    (congrArg Data.mem hyLeft).trans hdm, by simpa only [show g.mem = mem from hdm] using hyRight⟩

/-- Prepare and evaluate with instruction fetch supplied by the backend. -/
def evaluateWith (lookup : Code .exact 7) : Code .exact 177 :=
  .seq (codeWith lookup) (Datapath.code.rename (Fin.natAdd 126))

/-- The complete datapath reads the physical predecessor and slot and returns the actual
chronological action, arithmetic word, and overflow flag. -/
theorem evaluate_exec_with {h low r k w base m : ℕ} (dispatch : Fetch.Backend)
    (control : PublicControl.Family) (alu : ExactArithmetic.Family)
    (p : List (Jobs.Instruction .exact r)) (v : Position h) (o : Offset low)
    (fixedAt pre ticks : ℕ) (start : RowAdjacency.Row r k) (mem : ℕ → ℕ)
    (out inc : Bool → Clock.Port h low r k w → Bool) :
    let L := physical v low r k w base fixedAt pre ticks
    let P := RelayScan.physical v.1 low L.stride base
    let prev := L.previous o.val
    let atSlot := L.current o.val + (r + 2) * k
    let before := predecessorTick v pre start out inc o
    let now := terminalTick v out o
    let row := rowPart before
    let s : Registers r := ⟨(row .value).val, fun i => (row (.reg i)).val⟩
    let pred : Registers r := ⟨s.pc, fun i => s.regs i % 2 ^ w⟩
    let f := Action.boundedFields w (fields p[s.pc]?)
    let slot := slotPart now
    let z := RowAdjacency.clockSignals control alu w p (RowAdjacency.readRow row) slot
    Fits m (r + 2) → Fits m (prev + (r + 2) * k) → Fits m (atSlot + (w + 1)) →
    k ≤ m → w + 1 ≤ m → Fits m (Arithmetic.budget w) →
    dispatch.Sound m p mem →
    (∀ b s, mem (P.outBase b + SlotDirection.ordinal s) = (out b s).toNat) →
    (∀ b s, mem (P.incBase b + SlotDirection.ordinal s) = (inc b s).toNat) →
    (∀ j : Fin ((r + 2) * k), mem (fixedAt + j.val) = (RowAdjacency.packedRow start j).toNat) →
    ∃ y, ExecWithin m (evaluateWith dispatch.program) (initialWith dispatch r k w prev atSlot mem) y
        (88 * k + 3 * dispatch.ticks + 11 * (w + 1) + 149) ∧ y.mem = mem ∧
      let result := y.comap (Fin.natAdd 126)
      Datapath.action result = z.action ∧ result.regs Datapath.fault = z.fault.toNat ∧
      (z.current = if (row .status).val = 0 then s else ⟨0, fun _ => 0⟩) ∧
      (∀ i, z.arithmetic i = if (row .status).val = 0 then
        (if i.val = f.first then result.regs Datapath.value else pred.regs i) else 0) ∧
      result.regs Datapath.status = (row .status).val ∧
      result.regs Datapath.pcWord = (row .value).val ∧
        result.regs Datapath.destination = f.first := by
  intro L P prev atSlot before now row s pred f slot z hR hPrev hSlot hk hw wide sound ho hi hf
  have span : Fits m (2 ^ w) := wide.of_le (by unfold Arithmetic.budget; omega)
  obtain ⟨a, ha, ham, haReady⟩ :=
    physical_exec_with (base := base) dispatch p v o fixedAt pre ticks start mem out inc
      hR hPrev hSlot hk hw span sound ho hi hf
  obtain ⟨y, runB, ⟨hym, hPost⟩, _⟩ := ExecWithin.rename_post (Fin.natAdd_injective 51 126)
    (by rw [haReady]; exact Datapath.exec_tick control alu p before now mem wide)
  exact ⟨y, (ha.seq runB).mono (by omega), hym, hPost⟩

end Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Chronological.Prepare
