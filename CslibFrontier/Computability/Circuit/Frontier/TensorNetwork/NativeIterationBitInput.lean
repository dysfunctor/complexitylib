/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeIterationGuessBits
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeSplitGuessFields
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeBlockLoop
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeSelectionDecoder
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeSplitGuessFields

/-!
# Unpack every charged binary guess into the full iteration's two input intervals

One register-loader loop visits the public argument rows, consumes exactly the prescribed
stage widths, and writes the two flat tapes in their original order.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock.BitInput

open WordRAM ShrinkVertexStep BlockTables SelectionDecoder

variable {K D : Type} [Field K] [Fintype D] [DecidableEq D] (T : BlockTables K D)

@[expose] def gCount (r n : ℕ) := guessRows T.port r
  ((T.degrees.headD T.port) :: T.degrees.tail) n * 8
@[expose] def iCount (r n : ℕ) := beforeRefresh T.degrees n * 2 ^ r * (2 ^ T.port * Fintype.card D)

/-- All 28 register words for each visit depend only on public dimensions and addresses. -/
@[expose] def rows (r : ℕ) : (k n W src g dest : ℕ) → InputWords
  | 0, _, _, _, _, _ => .empty
  | k + 1, n, W, src, g, dest =>
    let suffix := T.inputLanes r k
    let m := gCount T suffix n
    let z := iCount T suffix n
    let b := stageBits T W
    let args := NativeSplitGuess.initial src g dest m z b (fun _ => 0)
    (InputWords.mk 28 args.regs).append (rows r k (T.nextBases n) (T.fieldGrowth * (W + 1))
      (src + (m + z) * b) (g + m) (dest + z))

omit [Field K] [DecidableEq D] in
theorem rows_size (r k n W src g dest : ℕ) : (rows T r k n W src g dest).size = 28 * k := by
  induction k generalizing n W src g dest with
  | zero => rfl
  | succ k ih =>
    change 28 + (rows T r k _ _ _ _ _).size = _
    rw [ih, Nat.mul_succ, Nat.add_comm]

@[expose] def cost (r k n W : ℕ) := 11 * guessBitCharge T r k n W +
  16 * (guessSize T r k n + indexSize T r k n) + 4 * k

variable {T} (v : T.Valid) (e : D ≃ Fin (Fintype.card D))

private theorem chain {r k n W src g dest cfg w : ℕ}
    (candidate : {t : T.IterationTape r k n // TapeFits v e r k n W t}) (mem : ℕ → ℕ)
    (table : (rows T r k n W src g dest).At cfg mem)
    (bits : (InputWords.mk _ (fun i => (iterationBits v e r k n W candidate i).toNat)).At src mem)
    (two : Fits w 2) (width : stageBits T W + k * growthBits T ≤ w)
    (cfgEnd : cfg + 28 * k ≤ src) (srcEnd : src + guessBitCharge T r k n W ≤ g)
    (gEnd : g + guessSize T r k n ≤ dest) (room : Fits w (dest + indexSize T r k n)) :
    let out := selectionTapeEquiv T v e r k n candidate.val
    ∃ mem', Loop.Chain w NativeSplitGuess.code NativeSplitGuess.code cfg k (cost T r k n W)
        mem mem' ∧
      (InputWords.mk _ out.1).At g mem' ∧ (InputWords.mk _ out.2).At dest mem' ∧
      ∀ z, (z < g ∨ g + guessSize T r k n ≤ z) → (z < dest ∨ dest + indexSize T r k n ≤ z) →
        mem' z = mem z := by
  induction k generalizing n W src g dest cfg mem with
  | zero =>
    exact ⟨mem, .nil .., fun i => i.elim0, fun i => i.elim0, fun _ _ _ => rfl⟩
  | succ k ih =>
    let suffix := T.inputLanes r k
    let m := gCount T suffix n
    let z := iCount T suffix n
    let b := stageBits T W
    let n' := T.nextBases n
    let W' := T.fieldGrowth * (W + 1)
    let h := (m + z) * b
    let head := blockBits v e suffix n W ⟨candidate.val.1, candidate.property.1⟩
    let tail := iterationBits v e r k n' W' ⟨candidate.val.2, candidate.property.2⟩
    let word := visitOrder v e suffix n candidate.val.1
    let vals (i : Fin (m + z)) : Fin (2 ^ b) := ⟨word i, candidate.property.1 i⟩
    have valsAt : (bitFields (Equiv.refl (Fin (m + z))) b).symm head = vals :=
      (bitFields (Equiv.refl _) b).symm_apply_apply vals
    have bitsAt (i : Fin (h + guessBitCharge T r k n' W')) :
        mem (src + i.val) = (Fin.append head tail i).toNat := bits i
    change src + (h + guessBitCharge T r k n' W') ≤ g at srcEnd
    change g + (m + guessSize T r k n') ≤ dest at gEnd
    change Fits w (dest + (z + indexSize T r k n')) at room
    have destEnd : Fits w (dest + z) := room.of_le (by omega)
    have rg : g + m ≤ dest := by omega
    obtain ⟨a, headRun, gs, rs, frame⟩ :=
      NativeSplitGuess.exec (m := m) (n := z) src g dest head mem two (by omega)
        (by change src + h ≤ g; omega) rg destEnd (by
          intro i
          have read := bitsAt (Fin.castAdd _ i)
          exact read.trans (congrArg Bool.toNat (Fin.append_left head tail i)))
    rw [valsAt] at gs rs
    obtain ⟨registers, nextRows⟩ := InputWords.append_at table
    have init : (⟨fun i : Fin 28 => mem (cfg + i.val), mem⟩ : Data 28) =
        NativeSplitGuess.initial src g dest m z b mem :=
      Data.ext (funext fun i => registers i) rfl
    have headStep : ExecWithin w (if k = 0 then NativeSplitGuess.code else NativeSplitGuess.code)
        ⟨fun i : Fin 28 => mem (cfg + i.val), mem⟩ a ((m + z) * (11 * b + 16) + 4) := by
      rw [ite_self, init]
      exact headRun
    have cg : cfg + 28 + 28 * k ≤ src := by rw [Nat.mul_succ] at cfgEnd; omega
    have before (i : ℕ) (l : i < g) := frame i (.inl l) (.inl (by omega))
    have table' : (rows T r k n' W' (src + h) (g + m) (dest + z)).At (cfg + 28) a.mem := by
      intro i
      have hi := i.isLt.trans_eq (rows_size T ..)
      exact (before _ (by omega)).trans (nextRows i)
    have tailReads : (InputWords.mk _ (fun i => (tail i).toNat)).At (src + h) a.mem := by
      intro i
      have hi : i.val < guessBitCharge T r k n' W' := i.isLt
      have read := (bitsAt (Fin.natAdd h i)).trans
        (congrArg Bool.toNat (Fin.append_right head tail i))
      rw [Fin.val_natAdd, ← Nat.add_assoc] at read
      exact (before _ (by omega)).trans read
    have width' : stageBits T W' + k * growthBits T ≤ w := by
      have bound : stageBits T W' ≤ stageBits T W + growthBits T := stageBits_next T W
      rw [Nat.succ_mul] at width
      omega
    obtain ⟨final, rest, gLater, rLater, outside⟩ := ih (n := n') (W := W')
      (src := src + h) (g := g + m)
      (dest := dest + z) (cfg := cfg + 28)
      ⟨candidate.val.2, candidate.property.2⟩ a.mem table' tailReads width'
      (by omega) (by omega) (by omega) (by simpa only [Nat.add_assoc] using room)
    have clk : (m + z) * (11 * b + 16) + 4 + cost T r k n' W' = cost T r (k + 1) n W := by
      change _ = 11 * ((m + z) * b + guessBitCharge T r k n' W') +
        16 * ((m + guessSize T r k n') + (z + indexSize T r k n')) + 4 * (k + 1)
      unfold cost
      ring
    let countEq := congrArg (fun js => guessRows T.port suffix js n) (degrees_cons v)
    let hG : InputWords := ⟨m, matrixWords (finCongr countEq) (Equiv.refl (Fin 8))
      candidate.val.1.1⟩
    let hR : InputWords := ⟨z, rawIndexWords e (beforeRefresh T.degrees n) suffix T.port
      candidate.val.1.2⟩
    let next := selectionTapeEquiv T v e r k n' candidate.val.2
    let tG : InputWords := ⟨_, next.1⟩
    let tR : InputWords := ⟨_, next.2⟩
    refine ⟨final, clk ▸ Loop.Chain.cons headStep rest, ?_, ?_, ?_⟩
    · change (hG.append tG).At g final
      apply InputWords.append_of_at _ gLater
      intro i
      have hi : i.val < m := i.isLt
      have ord := (gs i).trans (Fin.append_left hG.get hR.get i)
      exact (outside _ (.inl (by omega)) (.inl (by omega))).trans ord
    · change (hR.append tR).At dest final
      apply InputWords.append_of_at _ rLater
      intro i
      have hi : i.val < z := i.isLt
      have ord := (rs i).trans (Fin.append_right hG.get hR.get i)
      exact (outside _ (.inr (by omega)) (.inl (by omega))).trans ord
    · intro l og or'
      change l < g ∨ g + (m + guessSize T r k n') ≤ l at og
      change l < dest ∨ dest + (z + indexSize T r k n') ≤ l at or'
      exact (outside l (by omega) (by omega)).trans (frame l (by omega) (by omega))

/-- One 31-register native program decodes any binary candidate using the public rows. -/
theorem exec {r k n W src g dest cfg w : ℕ} (tape : BitString (guessBitCharge T r k n W))
    (mem : ℕ → ℕ) (table : (rows T r k n W src g dest).At cfg mem)
    (bits : ∀ i, mem (src + i.val) = (tape i).toNat) (two : Fits w 2)
    (width : stageBits T W + k * growthBits T ≤ w) (cfgEnd : cfg + 28 * k ≤ src)
    (srcEnd : src + guessBitCharge T r k n W ≤ g) (gEnd : g + guessSize T r k n ≤ dest)
    (room : Fits w (dest + indexSize T r k n)) :
    let out := selectionTapeEquiv T v e r k n (((iterationBits v e r k n W).symm tape).val)
    ∃ y, ExecWithin w (Loop.code NativeSplitGuess.code NativeSplitGuess.code)
      (Loop.initial cfg k mem) y (cost T r k n W + 61 * k + 2) ∧
      (InputWords.mk _ out.1).At g y.mem ∧ (InputWords.mk _ out.2).At dest y.mem ∧
      ∀ z, (z < g ∨ g + guessSize T r k n ≤ z) → (z < dest ∨ dest + indexSize T r k n ≤ z) →
        y.mem z = mem z := by
  intro out
  let candidate := (iterationBits v e r k n W).symm tape
  have read (i) : mem (src + i.val) = (iterationBits v e r k n W candidate i).toNat := by
    rw [show iterationBits v e r k n W candidate = tape from
      (iterationBits v e r k n W).apply_symm_apply _]
    exact bits i
  obtain ⟨mem', check, gs, rs, outside⟩ := chain v e candidate mem table read two width
    cfgEnd srcEnd gEnd room
  have fit := room.of_le (show cfg + 28 * k ≤ dest + indexSize T r k n by omega)
  obtain ⟨y, run, eq⟩ := Loop.exec _ _ (by decide) check fit
  exact ⟨y, run, eq ▸ gs, eq ▸ rs, eq ▸ outside⟩

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock.BitInput
