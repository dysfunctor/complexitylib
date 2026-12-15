/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeDecisionReadback
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeDecisionMemory
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeBlockLoop

/-!
# A fixed-register verdict on the charged binary input of the weighted iteration

The first loop unpacks the literal bits into the two private arrays. The second checks those
arrays against the same dependent family used in the contraction identity.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeDecidingGraph.Block

open WordRAM Geometry SixPartyLayout ShrinkVertexStep NativeBlock BlockTables SelectionDecoder

variable {K D : Type} [Field K] [Fintype D] [DecidableEq D] (T : BlockTables K D)
  (v : T.Valid) (e : D ≃ Fin (Fintype.card D)) {i t : Params}
  {shrink : (p j : ℕ) → (js : List ℕ) → Code .exact (size i t js)}

def chargedCode (shrink : (p j : ℕ) → (js : List ℕ) → Code .exact (size i t js)) :=
  NativeOrdered.followedBy (Loop.code NativeSplitGuess.code NativeSplitGuess.code)
    (DecisionLoop.code (linkedCode T e shrink) (lastCode T e shrink) (rowFlag T i t))

/-- The two physical destinations written by the bit packer. -/
def Outside (g gs raw rs addr : ℕ) : Prop :=
  (addr < g ∨ g + gs ≤ addr) ∧ (addr < raw ∨ raw + rs ≤ addr)

private theorem pack_bounded {cfg depth w : ℕ} (mem : ℕ → ℕ) (fit : ∀ a, Fits w (mem a))
    (stop : Fits w (cfg + 28 * depth)) (two : Fits w 2) :
    (Loop.initial (r := 28) cfg depth mem).Bounded w := by
  refine ⟨fun a => ?_, fit⟩
  change Fits w (Fin.append (fun _ : Fin 28 => 0) ![cfg, cfg + 28 * depth, 1] a)
  refine Fin.addCases (m := 28) (n := 3) (fun i => ?_) (fun i => ?_) a
  · rw [Fin.append_left]
    exact two.of_le (by decide)
  · rw [Fin.append_right]
    fin_cases i
    · exact stop.of_le (Nat.le_add_right ..)
    · exact stop
    · exact two.of_le (by decide : 1 ≤ 2)

variable (machine : ∀ js, Decides i t shrink js) {r depth n W : ℕ}
    {L : Level n T.degree (T.inputLanes r depth)} {N : L.Network K} {I : Type}
    {F : I → Level (T.outputBases depth n) T.degree r} {M : (k : I) → (F k).Network K}
    {paths : (k : I) → BlockTables.VertexIteration T r depth L (F k)}
    {decoder : SelectionDecoder (T.IterationTape r depth n) I}
    (decision : T.IterationDecision v r depth L N I F M paths decoder)
    (c : Cursor) (shapes w low raw base cfg src : ℕ)
    (tape : BitString (guessBitCharge T r depth n W))
    (mem : ℕ → ℕ) (fit : ∀ a, Fits w (mem a))
    (packing : (BitInput.rows T r depth n W src c.guesses raw).At cfg mem)
    (bits : ∀ i, mem (src + i.val) = (tape i).toNat) (two : Fits w 2)
    (width : stageBits T W + depth * growthBits T ≤ w)
    (cfgEnd : cfg + 28 * depth ≤ src) (srcEnd : src + guessBitCharge T r depth n W ≤ c.guesses)
    (gEnd : c.guesses + guessSize T r depth n ≤ raw) (room : Fits w (raw + indexSize T r depth n))
    (schedule : Schedule T i t w low r shapes mem depth n base c raw)
    (rowsEnd : base + rowSize T i t * depth ≤ c.guesses)
    (start : Starts T r shapes mem c depth L N)
    (tables : RootTables (Outside c.guesses (guessSize T r depth n) raw (indexSize T r depth n))
      c shapes n T.degree (T.inputLanes r depth) T.grid.resolution)

include machine decision fit packing bits two width cfgEnd srcEnd gEnd room schedule rowsEnd
  start tables

/-- Execute both native loops on every charged bit string. The physical output bit decides
the structured decoder on the corresponding candidate, including all rejecting cases. -/
theorem charged_exec_retained :
    let regs := (DecisionLoop.initial (r := rowSize T i t) base depth mem).regs
    let candidate := ((iterationBits v e r depth n W).symm tape).val
    ∃ z, ExecWithin w (chargedCode T e shrink)
        (NativeOrdered.banks (Loop.initial cfg depth mem) regs) z
        ((BitInput.cost T r depth n W + 61 * depth + 2) +
          (iterationClock T i t r shapes depth n c raw + (2 * rowSize T i t + 8) * depth + 2)) ∧
      z.regs (Fin.natAdd 31 (Loop.bank (rowFlag T i t))) = (decoder.read candidate).isSome.toNat ∧
      (∀ addr < low, Outside c.guesses (guessSize T r depth n) raw (indexSize T r depth n) addr →
        z.mem addr = mem addr) ∧
      ∀ idx, decoder.read candidate = some idx →
        IterationRetained T v r shapes z.mem (paths idx) N (M idx) c raw := by
  intro regs candidate
  obtain ⟨packed, unpack, gs, rs, frame⟩ := BitInput.exec v e tape mem packing bits two width
    cfgEnd srcEnd gEnd room
  have outside (a) (h : Outside c.guesses (guessSize T r depth n) raw (indexSize T r depth n) a) :
      packed.mem a = mem a := frame a h.1 h.2
  have source := starts_of_frame T start outside tables
  have rows := schedule_of_frame T schedule (mem' := packed.mem) (fun a _ hi =>
    frame a (.inl (hi.trans_le rowsEnd)) (.inl (by omega)))
  have read := read_stored T v e r shapes depth n c raw packed.mem candidate gs rs
  have capacity : Fits w (base + rowSize T i t * depth) := room.of_le (by omega)
  have small := pack_bounded mem fit (room.of_le (show cfg + 28 * depth ≤ _ by omega)) two
  obtain ⟨result, check, flag, kept, retained⟩ :=
    iteration_exec_retained T v e machine decision c shapes w low raw base packed.mem rows source
      (unpack.bounded small).2 capacity
  obtain ⟨z, run, readReg, sameMem⟩ :=
    NativeOrdered.followedBy_exec_right (regs := regs) unpack check
  rw [read] at flag retained
  refine ⟨z, run, (readReg _).trans flag, ?_, sameMem.symm ▸ retained⟩
  intro a ha h
  exact (congrFun sameMem a).trans ((kept a ha).trans (outside a h))

/-- The charged decision also supplies the verdict and memory frame without reading back rows. -/
theorem charged_exec :
    let regs := (DecisionLoop.initial (r := rowSize T i t) base depth mem).regs
    let candidate := ((iterationBits v e r depth n W).symm tape).val
    ∃ z, ExecWithin w (chargedCode T e shrink)
        (NativeOrdered.banks (Loop.initial cfg depth mem) regs) z
        ((BitInput.cost T r depth n W + 61 * depth + 2) +
          (iterationClock T i t r shapes depth n c raw + (2 * rowSize T i t + 8) * depth + 2)) ∧
      z.regs (Fin.natAdd 31 (Loop.bank (rowFlag T i t))) = (decoder.read candidate).isSome.toNat ∧
      ∀ addr < low, Outside c.guesses (guessSize T r depth n) raw (indexSize T r depth n) addr →
        z.mem addr = mem addr := by
  obtain ⟨z, run, flag, kept, _⟩ :=
    charged_exec_retained T v e machine decision c shapes w low raw base cfg src tape mem fit
      packing bits two width cfgEnd srcEnd gEnd room schedule rowsEnd start tables
  exact ⟨z, run, flag, kept⟩

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeDecidingGraph.Block
