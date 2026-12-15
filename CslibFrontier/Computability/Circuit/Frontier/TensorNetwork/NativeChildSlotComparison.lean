/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryShrinkSlotComparison
import CslibFrontier.Computability.WordRAM.ExactNotation
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-!
# Fixed native arithmetic for lane-zero child slot keys

Real rows replace the residual suffix of their CD source arc. Padding rows
replace the low suffix of their physical departure position. Both branches
write the same compact key used to number actual binary child slots.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.NativeChildSlotComparison

open WordRAM ShrinkVertexStep Geometry SixPartyLayout

private abbrev kind : Fin 16 := 0
private abbrev source : Fin 16 := 1
private abbrev endpoint : Fin 16 := 2
private abbrev supply : Fin 16 := 3
private abbrev index : Fin 16 := 4
private abbrev lanes : Fin 16 := 5
private abbrev span : Fin 16 := 6
private abbrev high : Fin 16 := 7
private abbrev darts : Fin 16 := 8
private abbrev degree : Fin 16 := 9
private abbrev paddingBase : Fin 16 := 10
private abbrev zero : Fin 16 := 11
private abbrev rest : Fin 16 := 12
private abbrev old : Fin 16 := 13
private abbrev delta : Fin 16 := 14

/-- Register containing the normalized key. -/
abbrev score : Fin 16 := 15

/-- Retained slots have kind zero; padding slots have kind one. -/
def code : Code .exact 16 := ram_exact[
  if kind = zero then [
    rest ← source % span; rest ← rest >>> high; rest ← rest % lanes;
    old ← rest <<< high; delta ← endpoint % lanes; rest ← rest ^^^ delta; rest ← rest <<< high;
    score ← source - old; score ← score + rest; old ← supply * darts; score ← old + score;
    score ← score * degree; score ← score + index
  ] else [
    rest ← source % lanes; delta ← endpoint % lanes; score ← source - rest;
    rest ← rest ^^^ delta; score ← score + rest; score ← score * degree;
    score ← paddingBase + score; score ← score + index
  ]]

/-- Interpret the first two physical row kinds with their shared arithmetic parameters. -/
@[expose] def initial (n j r out kindWord src goal column sub : ℕ) (mem : ℕ → ℕ) : Data 16 :=
  ⟨![kindWord, src, goal, column, sub, 2 ^ r, 2 ^ shrinkBits j r, residualStart j,
      arcCount n j r, out, (8 * arcCount n j r) * out, 0, 0, 0, 0, 0], mem⟩

/-- The comparison program can operate inside a larger register bank. -/
@[expose] def Ready (n j r out kindWord src goal column sub : ℕ) (x : Data 16) : Prop :=
  ∀ i : Fin 16, i.val < 12 →
    x.regs i = (initial n j r out kindWord src goal column sub x.mem).regs i

private theorem exec_real {w n j r out arc goal column sub : ℕ} (x : Data 16)
    (ready : Ready n j r out 0 arc goal column sub x)
    (hOut : 0 < out) (hSpan : Fits w (2 ^ shrinkBits j r)) (hArc : Fits w arc)
    (hKey : Fits w (realSlotWord n j r out arc goal column sub)) :
    ∃ y, ExecWithin w code x y 15 ∧ y.mem = x.mem ∧
      y.regs score = realSlotWord n j r out arc goal column sub := by
  let h := residualStart j
  let g := arc % 2 ^ shrinkBits j r
  let a := (g >>> h) % 2 ^ r
  let t := goal % 2 ^ r
  have ga := Nat.mod_lt arc (Nat.two_pow_pos (shrinkBits j r))
  have aa : a < 2 ^ r := Nat.mod_lt _ (Nat.two_pow_pos _)
  have ta : t < 2 ^ r := Nat.mod_lt _ (Nat.two_pow_pos _)
  have fs := hSpan.of_le ga.le
  have sh := fs.of_le (Nat.shiftRight_le g h)
  have pr : 2 ^ r ≤ 2 ^ shrinkBits j r :=
    Nat.pow_le_pow_right (by decide) (by unfold shrinkBits; omega)
  have rawFit (m : ℕ) (hm : m < 2 ^ r) := hSpan.of_le (hm.le.trans pr)
  have shiftFit (m : ℕ) (hm : m < 2 ^ r) : Fits w (m <<< h) := by
    apply hSpan.of_le
    have width : shrinkBits j r = r + h := by dsimp [shrinkBits, h, residualStart]; omega
    rw [Nat.shiftLeft_eq, width, pow_add 2 r h]
    exact Nat.mul_le_mul_right _ hm.le
  have xorBound := Nat.xor_lt_two_pow aa ta
  have oldLe : (a <<< h) ≤ arc := by
    rw [Nat.shiftLeft_eq]
    exact (Nat.mul_le_mul_right _ (Nat.mod_le (g >>> h) _)).trans
      (by rw [Nat.shiftRight_eq_div_pow]; exact (Nat.div_mul_le_self ..).trans (Nat.mod_le ..))
  have removed := hArc.of_le (Nat.sub_le arc (a <<< h))
  let moved := replaceResidual j r arc goal
  have movedEq : arc - (a <<< h) + ((a ^^^ t) <<< h) = moved := by
    simp only [moved, replaceResidual, h, a, t, g, window, Nat.shiftRight_eq_div_pow,
      Nat.shiftLeft_eq, Nat.mul_comm]
  let c := column * arcCount n j r
  have times : c + moved ≤ (c + moved) * out := Nat.le_mul_of_pos_right _ hOut
  have upper : Fits w ((c + moved) * out) := hKey.of_le (Nat.le_add_right ..)
  have joined := upper.of_le times
  have part := joined.of_le (Nat.le_add_right c moved)
  have smaller := joined.of_le (Nat.le_add_left moved c)
  unfold Ready at ready
  wram_exec (disch := first | decide | fits | omega) [code, ready, initial, Matrix.cons_val,
    kind, source, endpoint, supply, index, lanes, span, high, darts, degree, zero, fs, sh,
    rawFit _ aa, rawFit _ ta, rawFit _ xorBound, shiftFit _ aa, shiftFit _ xorBound, removed,
    movedEq, part, smaller, joined, upper, hKey, realSlotWord, h, g, a, t, c, moved]
  · exact ⟨rfl, rfl⟩
  · exact hKey

private theorem exec_padding {w n j r out src goal sub : ℕ} (x : Data 16)
    (ready : Ready n j r out 1 src goal 0 sub x)
    (hOut : 0 < out) (hLanes : Fits w (2 ^ r)) (hSrc : Fits w src)
    (hKey : Fits w (paddingSlotWord n j r out src goal sub)) :
    ∃ y, ExecWithin w code x y 15 ∧ y.mem = x.mem ∧
      y.regs score = paddingSlotWord n j r out src goal sub := by
  let a := src % 2 ^ r
  let t := goal % 2 ^ r
  let moved := src - a + (a ^^^ t)
  let base := 8 * arcCount n j r * out
  have aa : a < 2 ^ r := Nat.mod_lt _ (Nat.two_pow_pos _)
  have ta : t < 2 ^ r := Nat.mod_lt _ (Nat.two_pow_pos _)
  have aaFit := hLanes.of_le aa.le
  have taFit := hLanes.of_le ta.le
  have xorFit := hLanes.of_le (Nat.xor_lt_two_pow aa ta).le
  have removed := hSrc.of_le (Nat.sub_le src a)
  have joined : Fits w (base + moved * out) := hKey.of_le (Nat.le_add_right ..)
  have scaled := joined.of_le (Nat.le_add_left (moved * out) base)
  have deltaFit := scaled.of_le (Nat.le_mul_of_pos_right moved hOut)
  unfold Ready at ready
  wram_exec (disch := first | decide | fits | omega) [code, ready, initial, Matrix.cons_val,
    kind, source, endpoint, index, lanes, degree, paddingBase, zero, aaFit, taFit, xorFit,
    removed, deltaFit, scaled, joined, hKey, a, t, moved, base, paddingSlotWord]
  · exact ⟨rfl, rfl⟩
  · exact Nat.mod_le _ _
  · exact hKey

variable {n j r out : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
  {B : Level (n * 2 ^ tagBits (2 ^ j)) out r} (step : ShrinkVertexStep A B)

local notation "G" => ShrinkVertexStep.geometry step

/-- The actual retained scratch row uses the original descriptor dart ordinal. -/
theorem exec_retained {w : ℕ} (outgoing : Bool) (e : Supply) (a : (G).Motif)
    (i : Fin (keptCount (2 ^ j) out step.layout e)) (x : Data 16)
    (hOut : 0 < out) (hSpan : Fits w (2 ^ shrinkBits j r)) (hArc : Fits w (arcCount n j r))
    (hKey : Fits w (9 * arcCount n j r * out)) :
    let slot : (G).PaddedSlot step.layout out := .inl ⟨e, a, i⟩
    let src := relativeArcNumber n j r 0 a.val
    Ready n j r out 0 src (step.slotGroup outgoing slot) (supplyNumbers.symm e) i.val x →
    ∃ y, ExecWithin w code x y 15 ∧ y.mem = x.mem ∧
      y.regs score = (step.childSlotKey outgoing slot).val := by
  intro slot src ready
  have exactKey := step.childSlotKey_real outgoing e a i
  change (step.childSlotKey outgoing slot).val =
    realSlotWord n j r out src (step.slotGroup outgoing slot) (supplyNumbers.symm e) i.val
      at exactKey
  have keyFits := hKey.of_le ((step.childSlotKey outgoing slot).isLt.le.trans
    (compactCapacity_le n j r out))
  rw [exactKey]
  exact exec_real x ready hOut hSpan (hArc.of_le src.isLt.le) (exactKey ▸ keyFits)

/-- The actual padding scratch row uses its physical departure position. -/
theorem exec_pad {w : ℕ} (outgoing : Bool)
    (a : Position (Fin n) (Fin (tagBits (2 ^ j)) → ZMod 2) (BitString r))
    (i : Fin (out - physicalDegree (2 ^ j) out step.layout)) (x : Data 16)
    (hOut : 0 < out) (hLanes : Fits w (2 ^ r))
    (hPos : Fits w ((n * 2 ^ tagBits (2 ^ j)) * 2 ^ r))
    (hKey : Fits w (9 * arcCount n j r * out)) :
    let slot : (G).PaddedSlot step.layout out := .inr (a, i)
    let src := step.slotPositionNumber a
    Ready n j r out 1 src (step.slotGroup outgoing slot) 0 i.val x →
    ∃ y, ExecWithin w code x y 15 ∧ y.mem = x.mem ∧
      y.regs score = (step.childSlotKey outgoing slot).val := by
  intro slot src ready
  have exactKey := step.childSlotKey_padding outgoing a i
  change (step.childSlotKey outgoing slot).val =
    paddingSlotWord n j r out src (step.slotGroup outgoing slot) i.val at exactKey
  have keyFits := hKey.of_le ((step.childSlotKey outgoing slot).isLt.le.trans
    (compactCapacity_le n j r out))
  rw [exactKey]
  exact exec_padding x ready hOut hLanes (hPos.of_le src.isLt.le) (exactKey ▸ keyFits)

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.NativeChildSlotComparison
