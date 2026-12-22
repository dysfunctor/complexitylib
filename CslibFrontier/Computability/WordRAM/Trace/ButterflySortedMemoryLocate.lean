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
  have hOff : a.regs 0 = o := (ha.regs_eq (by decide)).trans rfl
  have hOrigin : a.regs 1 = L.origin := (ha.regs_eq (by decide)).trans rfl
  have hcRoom : Fits m (L.current o + skip + ((w + 1) + (w + w) + 1)) := curRoom
  have hpRoom : Fits m (L.previous o + skip + ((w + 1) + (w + w) + 1)) := prevRoom
  refine WP.exists_execWithin (WP.seq (WP.of_execWithin runA ?_))
  wram_exec [addresses, endWord, presence, zeroFlag, oneFlag, hX, hc, hp, hOff, hOrigin, hWidth,
    show x.regs payloadSkip = skip from rfl, show x.regs zero = 0 from rfl, bases, ends, span,
    Matrix.cons_val, hOne, fits_zero m]
  all_goals
    refine ⟨ham, fun i => ?_⟩
    fin_cases i <;> wram_simp [output, ends, SortedMemoryRead.pointerValue, Matrix.cons_val] <;>
      simp_all [Nat.pos_iff_ne_zero, Nat.add_assoc]

end Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.SortedMemoryLocate
