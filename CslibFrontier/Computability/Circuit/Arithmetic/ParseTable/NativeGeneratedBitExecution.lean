/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeChargedBitExecution
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeBitPackingRows
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeButterflyGeneratedIteration
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeButterflyAllocatedFrames
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeOrderedAssembly
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeBlockLoop

/-!
# Drive an accepted physical contraction directly from literal bits and public dimensions
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ButterflyRoot

open WordRAM Geometry ShrinkVertexStep PlacementTable NativeBlock BlockTables

variable {K D : Type} [Field K] [Fintype D] [DecidableEq D]

/-- The 24-register front end generates the configuration in memory. The following programs
unpack the original literal bits and execute their selected contraction in that same memory. -/
theorem GeneratedExecutesAnnotated.on_generated_bits {T : BlockTables K D} {v : T.Valid}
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
    let ceiling := stageBits T port + d * growthBits T
    let volume := h * 2 ^ T.inputLanes r d
    let setup := PackingRows.initial (port + 1) (growthBits T) volume
      (2 ^ laneBits T.port 0 T.degrees) (guessUnit T) (indexUnit T) src g raw cfg T.fieldGrowth
      (divisor T.degrees) d mem
    decoder.read flat = some j →
    (∀ q, mem (src + q.val) = (literal q).toNat) →
    Fits w 2 → ceiling + 2 ≤ w → cfg + 28 * d ≤ src → src + guessBitCharge T r d h port ≤ g →
    Fits w (raw + indexSize T r d h) → Fits w (bound a) →
    setup.Bounded w →
    let args := NativeOrdered.banks setup (NativeOrdered.banks (Loop.initial (r := 28) cfg d mem)
      (generatedInitial T i t extra base r d port mem).regs).regs
    ∃ y xs rootMem, ExecWithin w (NativeOrdered.followedBy PackingRows.code
        (NativeOrdered.followedBy (Loop.code NativeSplitGuess.code NativeSplitGuess.code) p))
        args y ((5 * ceiling + 80) * d + 2 +
          (BitInput.cost T r d h port + 61 * d + 2 + (h * 2 ^ h) * unit)) ∧
      Encodes v r hist N M xs ∧
      xs.map Stage.layoutArgs = rootLayouts T i t r d h port base a.shapes a.widths ∧
      (requireGrid → ∀ s ∈ xs, s.FollowsFixedGrid) ∧
      Images e xs rootMem y.mem ∧
      (rootInput T i t e r d h port base a.shapes a.widths xs).At base y.mem ∧
      NativeGridAdmission.Holds T.grid.resolution (fun z => (T.grid.shape z).bound)
        a.shapes y.mem := by
  intro d a g raw flat ceiling volume setup accepted bits two width cfgEnd srcEnd room cap
    small args
  have endBound : Fits w raw := room.of_le (Nat.le_add_right ..)
  have gBound : Fits w g := endBound.of_le (Nat.le_add_right ..)
  have cfgRoom : Fits w (cfg + 28 * d) :=
    gBound.of_le (cfgEnd.trans ((Nat.le_add_right ..).trans srcEnd))
  have countRoom : Fits w d := cfgRoom.of_le (by omega)
  have wordFits : ceiling ≤ w := (Nat.le_add_right ..).trans width
  have seed := PackingRows.seed_fits (T := T) (W := port) (depth := d) width
  obtain ⟨rows, produce, config, frame⟩ := PackingRows.exec v mem (le_refl ceiling)
    ((show Fits w w from Nat.lt_two_pow_self).of_le wordFits) seed (small.1 3)
    (gBound.of_le srcEnd)
    endBound room cfgRoom countRoom
  have keep (q) : rows.mem (src + q.val) = (literal q).toNat :=
    (frame _ (.inr (by omega))).trans (bits q)
  obtain ⟨last, xs, rootMem, pack, enc, layouts, annotation, images, rooted, grid⟩ :=
    GeneratedExecutesAnnotated.on_bits e decoder run literal rows.mem accepted config keep
      two wordFits cfgEnd
      srcEnd room cap (produce.bounded small).2
  have init : generatedInitial T i t extra base r d port rows.mem =
      ⟨(generatedInitial T i t extra base r d port mem).regs, rows.mem⟩ := by
    unfold generatedInitial
    rw [driverInitial_mem T i t base r d port mem rows.mem]
    rfl
  rw [init] at pack
  obtain ⟨y, full, same⟩ := NativeOrdered.followedBy_exec produce pack
  exact ⟨y, xs, rootMem, full, enc, layouts, annotation, same.symm ▸ images, same.symm ▸ rooted,
    same.symm ▸ grid⟩

/-- The 24-register front end generates the configuration in memory. The following programs
unpack the original literal bits and execute their selected contraction in that same memory. -/
theorem GeneratedExecutes.on_generated_bits {T : BlockTables K D} {v : T.Valid}
    (e : D ≃ Fin (Fintype.card D))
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
    let ceiling := stageBits T port + d * growthBits T
    let volume := h * 2 ^ T.inputLanes r d
    let setup := PackingRows.initial (port + 1) (growthBits T) volume
      (2 ^ laneBits T.port 0 T.degrees) (guessUnit T) (indexUnit T) src g raw cfg T.fieldGrowth
      (divisor T.degrees) d mem
    decoder.read flat = some j →
    (∀ q, mem (src + q.val) = (literal q).toNat) →
    Fits w 2 → ceiling + 2 ≤ w → cfg + 28 * d ≤ src → src + guessBitCharge T r d h port ≤ g →
    Fits w (raw + indexSize T r d h) → Fits w (bound a) →
    setup.Bounded w →
    let args := NativeOrdered.banks setup (NativeOrdered.banks (Loop.initial (r := 28) cfg d mem)
      (generatedInitial T i t extra base r d port mem).regs).regs
    ∃ y xs rootMem, ExecWithin w (NativeOrdered.followedBy PackingRows.code
        (NativeOrdered.followedBy (Loop.code NativeSplitGuess.code NativeSplitGuess.code) p))
        args y ((5 * ceiling + 80) * d + 2 +
          (BitInput.cost T r d h port + 61 * d + 2 + (h * 2 ^ h) * unit)) ∧
      Encodes v r hist N M xs ∧
      xs.map Stage.layoutArgs = rootLayouts T i t r d h port base a.shapes a.widths ∧
      Images e xs rootMem y.mem ∧
      (rootInput T i t e r d h port base a.shapes a.widths xs).At base y.mem ∧
      NativeGridAdmission.Holds T.grid.resolution (fun z => (T.grid.shape z).bound)
        a.shapes y.mem := by
  intro d a g raw flat ceiling volume setup accepted bits two width cfgEnd srcEnd room cap
    small args
  obtain ⟨y, xs, rootMem, full, enc, layouts, _, images, rooted, grid⟩ :=
    GeneratedExecutesAnnotated.on_generated_bits e decoder (fun mem => (run mem).annotated)
      literal mem accepted bits two width cfgEnd srcEnd room cap small
  exact ⟨y, xs, rootMem, full, enc, layouts, images, rooted, grid⟩

/-- At the physical root, computing every packing row adds a linear-volume charge with
a coefficient depending only on the initial width and the fixed tables. -/
theorem generatedPackedClock_le (T : BlockTables K D) (v : T.Valid) (i t : Params)
    (suffix k port unit : ℕ) :
    let d := k + 1
    let h := T.inputLanes suffix d
    let V := h * 2 ^ h
    let b := stageBits T port
    let g := growthBits T
    let bitFactor := 2 * (guessUnit T + indexUnit T) * (b + g)
    (5 * (b + d * g) + 80) * d + 2 +
        (BitInput.cost T suffix d h port + 61 * d + 2 + V * unit) ≤
      V * ((5 * b + 82 + 5 * g) +
        (11 * bitFactor + 16 * (2 * selectionUnit T i t) + 67 + unit)) := by
  intro d h V b g bitFactor
  have lanes : d ≤ h := depth_le_inputLanes T v suffix k
  have depth : d ≤ V := depth_le_volume T v suffix k
  have square : d * d ≤ V := Nat.mul_le_mul lanes (lanes.trans Nat.lt_two_pow_self.le)
  have pos : 1 ≤ V := (Nat.zero_lt_succ k).trans_le depth
  have overhead : (5 * (b + d * g) + 80) * d + 2 ≤ V * (5 * b + 82 + 5 * g) := by
    calc
      _ = d * (5 * b + 80) + d * d * (5 * g) + 1 * 2 := by ring
      _ ≤ V * (5 * b + 80) + V * (5 * g) + V * 2 := Nat.add_le_add
        (Nat.add_le_add (Nat.mul_le_mul_right _ depth) (Nat.mul_le_mul_right _ square))
        (Nat.mul_le_mul_right _ pos)
      _ = _ := by ring
  exact (Nat.add_le_add overhead (packedClock_le T v i t suffix k port unit)).trans_eq
    (Nat.mul_add ..).symm

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ButterflyRoot
