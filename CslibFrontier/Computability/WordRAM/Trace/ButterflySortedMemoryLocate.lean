/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.ButterflySortedMemoryGeometry
public import CslibFrontier.Computability.WordRAM.Trace.ButterflySortedMemoryRead
import all CslibFrontier.Computability.WordRAM.Trace.ButterflyChronological
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Tactic.FinCases

/-!
# Native address calculation for adjacent sorted memory rows

The current offset selects the actual terminal and carry words. The address
routine skips the chronological prefix and sorting key and computes the
six field ends and predecessor-presence flag used by the native check.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 14][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.SortedMemoryLocate

open Layers Chronological.Prepare

private abbrev geo : Fin 13 → Fin 31 := Fin.castAdd 18
private abbrev off : Fin 31 := geo 0
private abbrev origin : Fin 31 := geo 1
private abbrev curRow : Fin 31 := geo Chronological.current
private abbrev prevRow : Fin 31 := geo Chronological.previous
private abbrev payloadSkip : Fin 31 := 13
private abbrev zero : Fin 31 := 20
private abbrev curBase : Fin 31 := 21
private abbrev prevBase : Fin 31 := 22
private abbrev flag : Fin 31 := 29
private abbrev idle : Fin 18 := 17

private def offsets : Fin 6 → Fin 31 := ![14, 15, 16, 17, 18, 19]
private def bases : Fin 6 → Fin 31 := ![curBase, curBase, curBase, curBase, prevBase, prevBase]
private def ends : Fin 6 → Fin 31 := ![23, 24, 25, 26, 27, 28]

/-- The six exclusive word ends and the predecessor flag handed to the native reader. -/
@[expose] def output : Fin 7 → Fin 31 := ![23, 24, 25, 26, 27, 28, 29]

private def span (w : ℕ) : Fin 6 → ℕ :=
  ![1, 1 + (w + 1), 1 + (w + 1) + w, 1 + (w + 1) + w + w, 1 + (w + 1), 1 + (w + 1) + w]

private def work (skip w : ℕ) (mem : ℕ → ℕ) : Data 18 :=
  ⟨![skip, span w 0, span w 1, span w 2, span w 3, span w 4, span w 5, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0], mem⟩

private def endWord (i : Fin 6) : Code .exact 31 :=
  .op (.exactBin .add (ends i) (bases i) (offsets i))

private def addresses : Code .exact 31 :=
  .seq (.op (.exactBin .add curBase curRow payloadSkip)) <|
    .seq (.op (.exactBin .add prevBase prevRow payloadSkip)) <|
      .seq (endWord 0) <| .seq (endWord 1) <| .seq (endWord 2) <|
        .seq (endWord 3) <| .seq (endWord 4) (endWord 5)

private def zeroFlag : Code .exact 31 := .op (.const flag 0)
private def oneFlag : Code .exact 31 := .op (.const flag 1)

private def presence : Code .exact 31 :=
  .branch (.eq origin zero) (.branch (.eq off zero) zeroFlag oneFlag) oneFlag

/-- A fixed routine finds the two sorted memory payloads and all of their field arguments. -/
def code : Code .exact 31 :=
  .seq (pairCode Chronological.code (.op (.copy idle idle))) (.seq addresses presence)

/-- Initialize the geometry of a single sorted offset and the fixed relative field ends. -/
def initial (L : Chronological.Layout) (o skip w : ℕ) (mem : ℕ → ℕ) : Data 31 :=
  BucketLaunch.pair (Chronological.initial L o mem) (work skip w mem)

private def endValue (cur prev w : ℕ) (i : Fin 6) : ℕ :=
  (if i.val < 4 then cur else prev) + span w i

private theorem addresses_exec {m cur prev skip w : ℕ} (x : Data 31)
    (hc : x.regs curRow = cur) (hp : x.regs prevRow = prev) (hs : x.regs payloadSkip = skip)
    (hWidths : ∀ i, x.regs (offsets i) = span w i)
    (curRoom : Fits m (cur + skip + Memory.fields (w + 1) w))
    (prevRoom : Fits m (prev + skip + Memory.fields (w + 1) w)) :
    ∃ y, ExecWithin m addresses x y 8 ∧ y.mem = x.mem ∧
      (∀ i, y.regs (ends i) = endValue (cur + skip) (prev + skip) w i) := by
  have hCur := curRoom.of_le (Nat.le_add_right ..)
  have hPrev := prevRoom.of_le (Nat.le_add_right ..)
  have hcRoom : Fits m (cur + skip + ((w + 1) + (w + w) + 1)) := curRoom
  have hpRoom : Fits m (prev + skip + ((w + 1) + (w + w) + 1)) := prevRoom
  have hSpan (i : Fin 6) : span w i ≤ (w + 1 + (w + w) + 1) := by
    fin_cases i <;> simp [span] <;> omega
  have hf (i : Fin 6) : Fits m (endValue (cur + skip) (prev + skip) w i) := by
    by_cases h : i.val < 4
    · rw [endValue, ite_eq_left h]
      exact hcRoom.of_le (Nat.add_le_add_left (hSpan i) _)
    · rw [endValue, ite_eq_right h]
      exact hpRoom.of_le (Nat.add_le_add_left (hSpan i) _)
  wram_exec [addresses, endWord, hc, hp, hs, hWidths, hCur, hPrev, bases, ends]
  case hfit => exact hf 0
  case hfit => exact hf 1
  case hfit => exact hf 2
  case hfit => exact hf 3
  case hfit => exact hf 4
  case hfit => exact hf 5
  wram_simp
  intro i
  fin_cases i <;> wram_simp [ends, endValue, hWidths] <;> rfl

private theorem presence_exec {m i lane : ℕ} (x : Data 31)
    (ho : x.regs off = i) (hl : x.regs origin = lane) (hz : x.regs zero = 0)
    (hOne : Fits m 1) :
    ExecWithin m presence x (x.set flag (decide (0 < lane ∨ 0 < i)).toNat) 4 := by
  wram_exec [presence, zeroFlag, oneFlag, ho, hl, hz, hOne] <;>
    simp_all [Nat.pos_iff_ne_zero]

/-- Runtime geometry checks one occupied offset and supplies all seven reader inputs. -/
theorem exec {m o skip w : ℕ} (L : Chronological.Layout) (mem : ℕ → ℕ)
    (active : L.first ≤ L.origin + o ∧ L.origin + o < L.stop)
    (hAbs : Fits m (L.origin + o)) (hOne : Fits m 1)
    (curRoom : Fits m (L.current o + skip + Memory.fields (w + 1) w))
    (prevRoom : Fits m (L.previous o + skip + Memory.fields (w + 1) w)) :
    ∃ y, ExecWithin m code (initial L o skip w mem) y 27 ∧ y.mem = mem ∧
      (∀ i, y.regs (output i) = SortedMemoryRead.pointerValue (L.current o + skip)
        (L.previous o + skip) (w + 1) w (decide (0 < L.origin ∨ 0 < o)) i) := by
  have hCur : Fits m (L.current o) := curRoom.of_le (by omega)
  obtain ⟨a, ha, ham, _, haActive, haSelected⟩ := Chronological.exec_from
    (Chronological.initial L o mem) (fun _ _ => rfl) hAbs hCur hOne
  obtain ⟨hc, hp⟩ := haSelected (haActive.mpr active)
  let x := BucketLaunch.pair a (work skip w mem)
  have runA : ExecWithin m (pairCode Chronological.code (.op (.copy idle idle)))
      (initial L o skip w mem) x 15 :=
    pair_exec ha (ExecWithin.copy_self (d := idle)) rfl ham rfl
  have hX (i : Fin 13) : x.regs (geo i) = a.regs i := by
    simp only [x, BucketLaunch.pair, Fin.addCases_left]
  have hWidth (i : Fin 6) : x.regs (offsets i) = span w i := by fin_cases i <;> rfl
  obtain ⟨b, hb, hbm, hbOut⟩ := addresses_exec (skip := skip) x
    ((hX _).trans hc) ((hX _).trans hp) rfl hWidth curRoom prevRoom
  have hOff : b.regs off = o :=
    (hb.regs_eq (by decide)).trans ((hX _).trans ((ha.regs_eq (by decide)).trans rfl))
  have hOrigin : b.regs origin = L.origin :=
    (hb.regs_eq (by decide)).trans ((hX _).trans ((ha.regs_eq (by decide)).trans rfl))
  have hZero : b.regs zero = 0 := (hb.regs_eq (by decide)).trans rfl
  let y := b.set flag (decide (0 < L.origin ∨ 0 < o)).toNat
  have hEnds (i : Fin 6) : y.regs (ends i) = endValue (L.current o + skip)
      (L.previous o + skip) w i := by
    have hne : ends i ≠ flag := by fin_cases i <;> decide
    exact (Function.update_of_ne hne _ _).trans (hbOut i)
  refine ⟨y, runA.seq (hb.seq (presence_exec b hOff hOrigin hZero hOne)),
    hbm.trans ham, fun i => ?_⟩
  refine Fin.lastCases (Data.set_regs_self _ _ _) (fun j => ?_) i
  have h := hEnds j
  fin_cases j <;>
    simpa [output, ends, endValue, span, SortedMemoryRead.pointerValue, Nat.add_assoc] using h

end Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.SortedMemoryLocate
