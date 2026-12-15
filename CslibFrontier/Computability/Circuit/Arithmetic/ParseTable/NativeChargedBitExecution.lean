/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeChargedHistory
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeIterationBitInput
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeButterflyGeneratedIteration
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeButterflyAllocatedFrames
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeOrderedAssembly
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeBlockLoop
import Mathlib.Tactic.FinCases

/-!
# Run a selected native physical contraction from its charged literal bits

The fixed 31-register input packer and the generated contraction program share one memory.
The public packing rows prescribe all field widths and destinations.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ButterflyRoot

open WordRAM Geometry ShrinkVertexStep PlacementTable NativeBlock BlockTables

variable {K D : Type} [Field K] [Fintype D] [DecidableEq D]

/-- A literal bit string decoding to this summand drives the exact native contraction on its
original physical input. The clock charges both packing and the generated execution. -/
theorem GeneratedExecutesAnnotated.on_bits {T : BlockTables K D} {v : T.Valid}
    {requireGrid : Prop} (e : D ≃ Fin (Fintype.card D))
    {i t : Params} {extra unit : ℕ} {bound : FrameSeed.Fields → ℕ}
    {p : Code .exact ((23 + (9 + extra)) + (53 + (81 + (rowSize i t T + 3))))}
    {r k h : ℕ} {L : Level h T.degree (T.inputLanes r (k + 1))}
    {F : Level (T.outputBases (k + 1) h) T.degree r} {hist : VertexIteration T r (k + 1) L F}
    {N : L.Network K} {M : F.Network K} {port base src cfg w : ℕ} {I : Type}
    (decoder : SelectionDecoder (PrivateTapes T r (k + 1) h) I) {j : I}
    (run : ∀ mem, GeneratedExecutesAnnotated requireGrid v e i t extra unit bound p hist N M port
      base mem (some ((selectionTapeEquiv T v e r (k + 1) h).symm (decoder.write j))))
    (literal : BitString (guessBitCharge T r (k + 1) h port)) (mem : ℕ → ℕ) :
    let d := k + 1
    let a := FrameSeed.fields T i t base r d port
    let g := a.guesses
    let raw := g + guessSize T r d h
    let flat := selectionTapeEquiv T v e r d h (((iterationBits v e r d h port).symm literal).val)
    decoder.read flat = some j →
    (BitInput.rows T r d h port src g raw).At cfg mem →
    (∀ q, mem (src + q.val) = (literal q).toNat) →
    Fits w 2 → stageBits T port + d * growthBits T ≤ w → cfg + 28 * d ≤ src →
    src + guessBitCharge T r d h port ≤ g → Fits w (raw + indexSize T r d h) →
    Fits w (bound a) → (∀ u, Fits w (mem u)) →
    let args := NativeOrdered.banks (Loop.initial (r := 28) cfg d mem)
      (generatedInitial T i t extra base r d port mem).regs
    ∃ y xs rootMem, ExecWithin w
        (NativeOrdered.followedBy (Loop.code NativeSplitGuess.code NativeSplitGuess.code) p)
        args y (BitInput.cost T r d h port + 61 * d + 2 + (h * 2 ^ h) * unit) ∧
      Encodes v r hist N M xs ∧
      xs.map Stage.layoutArgs = rootLayouts T i t r d h port base a.shapes a.widths ∧
      (requireGrid → ∀ s ∈ xs, s.FollowsFixedGrid) ∧
      Images e xs rootMem y.mem ∧
      (rootInput T i t e r d h port base a.shapes a.widths xs).At base y.mem ∧
      NativeGridAdmission.Holds T.grid.resolution (fun z => (T.grid.shape z).bound)
        a.shapes y.mem := by
  intro d a g raw flat accepted rows bits two width cfgEnd srcEnd room cap small args
  obtain ⟨packed, scan, gs, rs, _⟩ := BitInput.exec v e literal mem rows bits two width
    cfgEnd srcEnd (le_refl _) room
  have equal : readPrivate T r d h g packed.mem = flat :=
    Prod.ext (funext fun q => gs q) (funext fun q => rs q)
  have read : decoder.read (readPrivate T r d h g packed.mem) = some j := equal ▸ accepted
  have rowFit : Fits w (cfg + 28 * d) := room.of_le (by dsimp only [raw] at *; omega)
  have argFit : (Loop.initial (r := 28) cfg d mem).Bounded w := by
    refine ⟨?_, small⟩
    refine Fin.addCases (fun q => ?_) (fun q => ?_)
    · simpa only [Loop.initial, Fin.append_left] using fits_zero w
    · fin_cases q
      · exact rowFit.of_le (Nat.le_add_right ..)
      · exact rowFit
      · exact two.of_le (by decide : 1 ≤ 2)
  obtain ⟨_, xs, final, rootMem, enc, layouts, annotation, body, image, keep, grid⟩ :=
    (run packed.mem).on_read e decoder read w cap (scan.bounded argFit).2
  have init : generatedInitial T i t extra base r d port packed.mem =
      ⟨(generatedInitial T i t extra base r d port mem).regs, packed.mem⟩ := by
    unfold generatedInitial
    rw [driverInitial_mem T i t base r d port mem packed.mem]
    rfl
  obtain ⟨y, full, same⟩ := NativeOrdered.followedBy_exec scan (init ▸ body)
  exact ⟨y, xs, rootMem, full, enc, layouts, annotation, same.symm ▸ image, same.symm ▸ keep,
    same.symm ▸ grid⟩

/-- A literal bit string decoding to this summand drives the exact native contraction on its
original physical input. The clock charges both packing and the generated execution. -/
theorem GeneratedExecutes.on_bits {T : BlockTables K D} {v : T.Valid} (e : D ≃ Fin (Fintype.card D))
    {i t : Params} {extra unit : ℕ} {bound : FrameSeed.Fields → ℕ}
    {p : Code .exact ((23 + (9 + extra)) + (53 + (81 + (rowSize i t T + 3))))}
    {r k h : ℕ} {L : Level h T.degree (T.inputLanes r (k + 1))}
    {F : Level (T.outputBases (k + 1) h) T.degree r} {hist : VertexIteration T r (k + 1) L F}
    {N : L.Network K} {M : F.Network K} {port base src cfg w : ℕ} {I : Type}
    (decoder : SelectionDecoder (PrivateTapes T r (k + 1) h) I) {j : I}
    (run : ∀ mem, GeneratedExecutes v e i t extra unit bound p hist N M port base mem
      (some ((selectionTapeEquiv T v e r (k + 1) h).symm (decoder.write j))))
    (literal : BitString (guessBitCharge T r (k + 1) h port)) (mem : ℕ → ℕ) :
    let d := k + 1
    let a := FrameSeed.fields T i t base r d port
    let g := a.guesses
    let raw := g + guessSize T r d h
    let flat := selectionTapeEquiv T v e r d h (((iterationBits v e r d h port).symm literal).val)
    decoder.read flat = some j →
    (BitInput.rows T r d h port src g raw).At cfg mem →
    (∀ q, mem (src + q.val) = (literal q).toNat) →
    Fits w 2 → stageBits T port + d * growthBits T ≤ w → cfg + 28 * d ≤ src →
    src + guessBitCharge T r d h port ≤ g → Fits w (raw + indexSize T r d h) →
    Fits w (bound a) → (∀ u, Fits w (mem u)) →
    let args := NativeOrdered.banks (Loop.initial (r := 28) cfg d mem)
      (generatedInitial T i t extra base r d port mem).regs
    ∃ y xs rootMem, ExecWithin w
        (NativeOrdered.followedBy (Loop.code NativeSplitGuess.code NativeSplitGuess.code) p)
        args y (BitInput.cost T r d h port + 61 * d + 2 + (h * 2 ^ h) * unit) ∧
      Encodes v r hist N M xs ∧
      xs.map Stage.layoutArgs = rootLayouts T i t r d h port base a.shapes a.widths ∧
      Images e xs rootMem y.mem ∧
      (rootInput T i t e r d h port base a.shapes a.widths xs).At base y.mem ∧
      NativeGridAdmission.Holds T.grid.resolution (fun z => (T.grid.shape z).bound)
        a.shapes y.mem := by
  intro d a g raw flat accepted rows bits two width cfgEnd srcEnd room cap small args
  obtain ⟨y, xs, rootMem, full, enc, layouts, _, image, keep, grid⟩ :=
    GeneratedExecutesAnnotated.on_bits e decoder (fun mem => (run mem).annotated) literal mem
      accepted rows bits two width cfgEnd srcEnd room cap small
  exact ⟨y, xs, rootMem, full, enc, layouts, image, keep, grid⟩

/-- Charge every input bit, field, public row load, and generated step at the physical root. -/
theorem packedClock_le (T : BlockTables K D) (v : T.Valid) (i t : Params)
    (suffix k port unit : ℕ) :
    let d := k + 1
    let h := T.inputLanes suffix d
    let V := h * 2 ^ h
    let bitFactor := 2 * (guessUnit T + indexUnit T) * (stageBits T port + growthBits T)
    BitInput.cost T suffix d h port + 61 * d + 2 + V * unit ≤
      V * (11 * bitFactor + 16 * (2 * selectionUnit T i t) + 67 + unit) := by
  intro d h V bitFactor
  have bits : guessBitCharge T suffix d h port ≤ V * bitFactor := by
    simpa only [V, bitFactor, Nat.mul_assoc] using guessBitCharge_le T v suffix d h port
  have positive : 0 < h := Nat.zero_lt_two.trans_le
    (T.inputLanes_two_le v suffix d (Nat.zero_lt_succ _))
  have volumePos : 1 ≤ V := Nat.mul_pos positive (Nat.two_pow_pos _)
  have full := inputEnd_le T v i t 0 suffix d h positive
  have words : guessSize T suffix d h + indexSize T suffix d h ≤ V * (2 * selectionUnit T i t) := by
    change 0 + rowSize i t T * d + guessSize T suffix d h + indexSize T suffix d h ≤
      0 + V * (2 * selectionUnit T i t) at full
    omega
  have depth : d ≤ V := depth_le_volume T v suffix k
  have total := Nat.add_le_add (Nat.mul_le_mul_left 11 bits) (Nat.mul_le_mul_left 16 words)
  have overhead := Nat.add_le_add (Nat.mul_le_mul_left 65 depth) (Nat.mul_le_mul_left 2 volumePos)
  calc
    _ = (11 * guessBitCharge T suffix d h port +
        16 * (guessSize T suffix d h + indexSize T suffix d h)) +
        (65 * d + 2 * 1) + V * unit := by unfold BitInput.cost; ring
    _ ≤ _ := Nat.add_le_add_right (Nat.add_le_add total overhead) _
    _ = _ := by ring

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ButterflyRoot
