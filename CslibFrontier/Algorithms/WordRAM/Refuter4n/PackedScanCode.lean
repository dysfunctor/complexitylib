/-
Copyright (c) 2026 Ryan Anderson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryan Anderson
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.Refuter4n.PackedOpsCode
public import CslibFrontier.Algorithms.WordRAM.Refuter4n.PackedStep
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.Nat.Bitwise.Projection
import Mathlib.Data.List.GetD
import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import CslibFrontier.Computability.WordRAM.SymbolicExec.Havoc

/-!
# Word-RAM code for the scans of the packed `4n - 9d` refuter

Standard-basis Word-RAM routines for scans over a range and for the searches built from them on the
memory image `Stored` of a packed state (the fresh equation name, the term searches of the
constraint deletion and the reader search), each with an execution theorem in the library's
Word-RAM cost model (`Cslib.WordRAM.ExecWithin`: every instruction is charged). This file continues
`PackedOpsCode` (issue `#4322`, Milestone 4); it claims no running time for a step or for the
refuter.

## Main definitions

* `Cslib.Algorithms.WordRAM.Refuter4n.Reg.scanIdx`: the index register of a scan (a register of
  the callee bank); a scan keeps the constant `1` in `Reg.wS`, the last hit plus one in `Reg.wQ`
  and the first hit in `Reg.wT`.
* `Cslib.Algorithms.WordRAM.Refuter4n.scanCode`, `freshEqnCode`: a scan over a range with a
  given test, and the fresh equation name `pFreshEqn` as a scan, fixed `Code .standard 32`.
* `Cslib.Algorithms.WordRAM.Refuter4n.bothBitsCode`, `otherBitCode`: the least common bit of two
  words and the least bit of a word other than a given name (the term searches of `pDeleteEqn`),
  fixed `Code .standard 32`.
* `Cslib.Algorithms.WordRAM.Refuter4n.gateReadsCode`: the live-gate reader test of one gate, shared
  by the reader search and the children search.
* `Cslib.Algorithms.WordRAM.Refuter4n.readerCode`: the reader search `pFindReader` on the memory
  image, a fixed `Code .standard 32`.

## Main results

* `Cslib.Algorithms.WordRAM.Refuter4n.exec_scanCode`: a scan leaves the first hit (`List.find?`)
  and the last hit plus one of its test within `N (T + 8) + 6` instructions, for a test of cost
  `T`.
* `Cslib.Algorithms.WordRAM.Refuter4n.exec_freshEqnCode`: `freshEqnCode` leaves `pFreshEqn N E P`
  within `13 E + 12` instructions.
* `Cslib.Algorithms.WordRAM.Refuter4n.exec_bothBitsCode`, `exec_otherBitCode`: the term searches
  leave their `List.find?` results within `13 N + 6` and `15 N + 6` instructions.
* `Cslib.Algorithms.WordRAM.Refuter4n.exec_gateReadsCode`: `gateReadsCode` leaves
  `(gates.testBit K && rowReads r p).toNat` within `18` instructions.
* `Cslib.Algorithms.WordRAM.Refuter4n.exec_readerCode`: `readerCode` leaves
  `(pFindReader N G P).getD N` within `28 N + 12` instructions.
-/

public section

namespace Cslib.Algorithms.WordRAM.Refuter4n

open Cslib.WordRAM
open Cslib.Algorithms.WordRAM.XORSATDense

namespace Reg

/-- The index of a scan (a register of the callee bank). -/
abbrev scanIdx : Fin 32 := 0

end Reg

open Reg (wT wQ wS)

/-! ### Scans over a range

`scanCode test` runs the test `test` for `K = 0, 1, …` below the bound in `Reg.passLen`; the test
leaves `p K` (as `0` or `1`) in `Reg.result`. The scan leaves the first `K` with `p K` (or the
bound if there is none, `List.find?`) in `Reg.wT`, and the last such `K` plus one (or `0`,
a `List.foldl`) in `Reg.wQ`. The searches of the packed step are scans. -/

private theorem foldl_range_succ (p : ℕ → Bool) (k : ℕ) :
    (List.range (k + 1)).foldl (fun a K => if p K then K + 1 else a) 0 =
      if p k then k + 1 else (List.range k).foldl (fun a K => if p K then K + 1 else a) 0 := by
  rw [List.range_succ, List.foldl_append]
  rfl

open Reg in
/-- The scan of the test `test` over `K < Reg.passLen` (`exec_scanCode`). -/
def scanCode (test : Code .standard 32) : Code .standard 32 :=
  .seq (ram[ scanIdx ← #0; wT ← passLen; wQ ← #0; wS ← #1 ])
    (.loop (.lt scanIdx passLen) (.seq test (ram[
      if result = wS then [
        if wT = passLen then [ wT ← scanIdx ] else [ wQ ← wQ ];
        wQ ← scanIdx + wS ] else [ wQ ← wQ ];
      scanIdx ← scanIdx + wS ])))

private theorem exec_scanTail {w N K F L : ℕ} (b : Bool) (z : Data 32)
    (hres : z.regs Reg.result = b.toNat) (hone : z.regs Reg.wS = 1)
    (hK : z.regs Reg.scanIdx = K) (hF : z.regs Reg.wT = F)
    (hL : z.regs Reg.wQ = L) (hN : z.regs Reg.passLen = N) (hfit : Fits w (K + 1)) :
    ∃ z', ExecWithin w (ram[
      if Reg.result = Reg.wS then [
        if Reg.wT = Reg.passLen then [ Reg.wT ← Reg.scanIdx ]
          else [ Reg.wQ ← Reg.wQ ];
        Reg.wQ ← Reg.scanIdx + Reg.wS ] else [ Reg.wQ ← Reg.wQ ];
      Reg.scanIdx ← Reg.scanIdx + Reg.wS ] : Code .standard 32) z z' 6 ∧
      z'.mem = z.mem ∧ z'.regs Reg.scanIdx = K + 1 ∧
      z'.regs Reg.wT = (if b && (F == N) then K else F) ∧
      z'.regs Reg.wQ = (if b then K + 1 else L) ∧
      ∀ i : Fin 32, (i ≠ Reg.scanIdx ∧ i ≠ Reg.wT ∧ i ≠ Reg.wQ) →
        z'.regs i = z.regs i := by
  cases b <;> by_cases hFN : F = N
  all_goals
    wram_exec * [hres, hone, hK, hF, hL, hN, hFN, Bool.toNat_false, Bool.toNat_true]
    exact ⟨rfl, by wram_simp, by wram_simp; simp [hFN, hF],
      by first | (wram_simp; done) | (wram_simp; simp),
      fun i ⟨h₁, h₂, h₃⟩ => by wram_simp⟩

/-- **A scan over a range.** Let the caller's state `x` hold the bound `N` in `Reg.passLen`, and
let `test` be a routine that, from any state with the memory of `x`, the registers from `14` on of
`x`, an index `K < N` in `Reg.scanIdx` and `1` in `Reg.wS`, leaves `(p K).toNat` in
`Reg.result` within `T` instructions, keeps the memory and keeps `Reg.scanIdx`, `Reg.wS`,
`Reg.wQ`, `Reg.wT` and every register from `14` on. At every width at which `N + 1`
fits, `scanCode test` leaves `((List.range N).find? p).getD N` in `Reg.wT` and
`(List.range N).foldl (fun a K => if p K then K + 1 else a) 0` in `Reg.wQ` within
`N (T + 8) + 6` instructions, keeping the memory and every register from `14` on. -/
theorem exec_scanCode {w N T : ℕ} (test : Code .standard 32) (p : ℕ → Bool) (x : Data 32)
    (hN : x.regs Reg.passLen = N) (hfit : Fits w (N + 1))
    (htest : ∀ z : Data 32, z.mem = x.mem → (∀ i : Fin 32, 14 ≤ i.val → z.regs i = x.regs i) →
      z.regs Reg.scanIdx < N → z.regs Reg.wS = 1 →
      ∃ z', ExecWithin w test z z' T ∧ z'.mem = z.mem ∧
        z'.regs Reg.result = (p (z.regs Reg.scanIdx)).toNat ∧
        ∀ i : Fin 32, (i = Reg.scanIdx ∨ i = Reg.wS ∨ i = Reg.wQ ∨
          i = Reg.wT ∨ 14 ≤ i.val) → z'.regs i = z.regs i) :
    ∃ y, ExecWithin w (scanCode test) x y (N * (T + 8) + 6) ∧ y.mem = x.mem ∧
      (∀ i : Fin 32, 14 ≤ i.val → y.regs i = x.regs i) ∧
      y.regs Reg.wT = ((List.range N).find? p).getD N ∧
      y.regs Reg.wQ = (List.range N).foldl (fun a K => if p K then K + 1 else a) 0 := by
  let Inv (z : Data 32) : Prop :=
    z.regs Reg.scanIdx ≤ N ∧ z.mem = x.mem ∧
      (∀ i : Fin 32, 14 ≤ i.val → z.regs i = x.regs i) ∧ z.regs Reg.wS = 1 ∧
      z.regs Reg.wT = ((List.range (z.regs Reg.scanIdx)).find? p).getD N ∧
      z.regs Reg.wQ =
        (List.range (z.regs Reg.scanIdx)).foldl (fun a K => if p K then K + 1 else a) 0
  wram_exec * [scanCode, hN]
  refine WP.loop_invariant (T := T + 6) Inv (fun z => N - z.regs Reg.scanIdx)
    ⟨by wram_simp [Nat.zero_le], rfl, fun i hi => by have := not_mem_lowRegs hi; wram_simp,
      by wram_simp, by wram_simp; rfl, by wram_simp; rfl⟩ ?_ ?_
  · intro v mem ⟨hle, hm, hr, ho, hF, hL⟩ hlt
    rw [Cond.holds_lt, hr Reg.passLen (by decide), hN] at hlt
    wram_call (htest _ hm hr hlt ho) with z₁ ⟨m₁, s₁, r₁⟩
    wram_call (exec_scanTail _ z₁ s₁ ((r₁ _ (by decide)).trans ho) (r₁ _ (by decide))
        ((r₁ _ (by decide)).trans hF) ((r₁ _ (by decide)).trans hL)
        ((r₁ _ (by decide)).trans ((hr _ (by decide)).trans hN)) (by fits))
      with z₂ ⟨m₂, k₂, F₂, L₂, r₂⟩
    refine ⟨by omega, ⟨by omega, by rw [m₂, m₁, hm], fun i hi => ?_, ?_, ?_, ?_⟩, by omega⟩
    · rw [r₂ i ⟨fun h => by subst h; exact absurd hi (by decide),
        fun h => by subst h; exact absurd hi (by decide),
        fun h => by subst h; exact absurd hi (by decide)⟩, r₁ i (.inr (.inr (.inr (.inr hi)))),
        hr i hi]
    · rw [r₂ _ ⟨by decide, by decide, by decide⟩, r₁ _ (by decide)]
      exact ho
    · rw [k₂, F₂, List.find?_range_succ_getD p hlt]
    · rw [k₂, L₂, foldl_range_succ]
  · intro v mem ⟨hle, hm, hr, _, hF, hL⟩ hstop
    rw [Cond.holds_lt, hr Reg.passLen (by decide), hN] at hstop
    have hK : _ = N := Nat.le_antisymm hle (Nat.not_lt.mp hstop)
    rw [hK] at hF hL
    exact ⟨by wram_simp [Nat.add_assoc, le_rfl], hm, hr, hF, hL⟩

/-! ### The fresh equation name -/

/-- Scratch registers of the tests. -/
private abbrev tA : Fin 32 := 1
private abbrev tV : Fin 32 := 2
private abbrev tS : Fin 32 := 3

open Reg in
/-- Test the alive flag (bit `N + 1`) of the equation word `Reg.scanIdx` of the table at
`Reg.passBase`. -/
private def aliveTest : Code .standard 32 := ram[
  tA ← passBase + scanIdx; tV ← *tA; tS ← argN + wS; tV ← tV >>> tS;
  result ← tV &&& wS ]

open Reg in
/-- `pFreshEqn` on the image: the equation table and its size, then the scan of the alive flags;
the fresh name is left in `Reg.wQ` (`exec_freshEqnCode`). -/
def freshEqnCode : Code .standard 32 :=
  .seq (ram[ wT ← argN + argN; wT ← wT + argN; wT ← base + wT; wQ ← #5;
    passBase ← wT + wQ; passLen ← numE ]) (scanCode aliveTest)

/-- **The fresh equation name on the memory image.** With the base address `b`, the name bound
`N` and the number `E` of equation words in `Reg.base`, `Reg.argN` and `Reg.numE`, for the image
of `P` at `b` with `E` word-sized equation words, `freshEqnCode` leaves `pFreshEqn N E P` in
`Reg.wQ` within `13 E + 12` instructions, at every width `w` at which `b + 5 + 3 N + E + 1`
fits. It keeps the memory and every register from `14` on except
`Reg.passBase` and `Reg.passLen`. -/
theorem exec_freshEqnCode {w b N E n : ℕ} {P : PackedState} (x : Data 32)
    (hb : x.regs Reg.base = b) (hN : x.regs Reg.argN = N) (hE : x.regs Reg.numE = E)
    (haddr : Fits w (b + 5 + 3 * N + E + 1)) (hI : Stored ⟨b, N, E, n⟩ P x.mem)
    (hel : P.eqnRows.length = E) (heq : ∀ e < E, Fits w (P.eqnRows.getD e 0)) :
    ∃ y, ExecWithin w freshEqnCode x y (13 * E + 12) ∧ y.mem = x.mem ∧
      y.regs Reg.wQ = pFreshEqn N E P ∧
      ∀ i : Fin 32, 14 ≤ i.val → i ≠ Reg.passBase → i ≠ Reg.passLen →
        y.regs i = x.regs i := by
  wram_exec * [freshEqnCode, hb, hN, hE]
  wram_call (exec_scanCode (T := 5) aliveTest (fun e => (P.eqnRows.getD e 0).testBit (N + 1))
      (N := E))
    with y₁ ⟨m₁, r₁, -, L₁⟩
  · refine ⟨by omega, by wram_simp [m₁], L₁, fun i hi h₁ h₂ => ?_⟩
    have := not_mem_lowRegs hi
    wram_simp [r₁ i hi]
  · intro z hm hr hlt ho
    have hp : z.regs Reg.passBase = b + (N + N + N) + 5 := (hr _ (by decide)).trans (by wram_simp)
    have hNz : z.regs Reg.argN = N := (hr _ (by decide)).trans (by wram_simp [hN])
    have hv : z.mem (b + (N + N + N) + 5 + z.regs Reg.scanIdx) =
        P.eqnRows.getD (z.regs Reg.scanIdx) 0 := by
      rw [hm]
      wram_simp
      rw [show b + (N + N + N) + 5 + z.regs Reg.scanIdx =
        b + 5 + 3 * N + z.regs Reg.scanIdx by omega]
      exact hI.eqnRow (e := z.regs Reg.scanIdx) (by omega)
    have hfv := heq _ hlt
    have hfN : Fits w (N + 1) := by fits
    wram_exec * [aliveTest, hp, hNz, hv, ho, Nat.shiftRight_and_one]
    exact ⟨rfl, by wram_simp, fun i hi => by
      rcases hi with rfl | rfl | rfl | rfl | hi
      all_goals try (have := not_mem_lowRegs hi)
      all_goals wram_simp⟩

/-! ### The term searches of the constraint deletion -/

open Reg in
/-- Bit `Reg.scanIdx` of both `Reg.argA` and `Reg.argD`. -/
private def bothBitsTest : Code .standard 32 := ram[
  tA ← argA >>> scanIdx; tA ← tA &&& wS; tV ← argD >>> scanIdx; tV ← tV &&& wS;
  result ← tA &&& tV ]

/-- The least name below `Reg.passLen` that is a bit of both `Reg.argA` and `Reg.argD`, into
`Reg.wT` (`exec_bothBitsCode`). -/
def bothBitsCode : Code .standard 32 := scanCode bothBitsTest

/-- **The least common bit.** With words `W` and `A` in `Reg.argA` and `Reg.argD` and the bound
`N` in `Reg.passLen`, `bothBitsCode` leaves `((List.range N).find? fun i => W.testBit i &&
A.testBit i).getD N` in `Reg.wT` within `13 N + 6` instructions, at every width at which
`W`, `A` and `N + 1` fit, keeping the memory and every register from `14` on. -/
theorem exec_bothBitsCode {w N W A : ℕ} (x : Data 32) (hW : x.regs Reg.argA = W)
    (hA : x.regs Reg.argD = A) (hN : x.regs Reg.passLen = N) (hfW : Fits w W) (hfA : Fits w A)
    (hfit : Fits w (N + 1)) :
    ∃ y, ExecWithin w bothBitsCode x y (13 * N + 6) ∧ y.mem = x.mem ∧
      (∀ i : Fin 32, 14 ≤ i.val → y.regs i = x.regs i) ∧
      y.regs Reg.wT = ((List.range N).find? fun i => W.testBit i && A.testBit i).getD N := by
  obtain ⟨y, hy, hm, hr, hF, -⟩ := exec_scanCode (T := 5) bothBitsTest
    (fun i => W.testBit i && A.testBit i) x hN hfit (fun z _ hr _ ho => by
      have hWz : z.regs Reg.argA = W := (hr _ (by decide)).trans hW
      have hAz : z.regs Reg.argD = A := (hr _ (by decide)).trans hA
      wram_exec * [bothBitsTest, hWz, hAz, ho, Nat.shiftRight_and_one, Bool.toNat_and_toNat]
      exact ⟨rfl, by wram_simp, fun i hi => by
        rcases hi with rfl | rfl | rfl | rfl | hi
        all_goals try (have := not_mem_lowRegs hi)
        all_goals wram_simp⟩)
  exact ⟨y, hy.mono (by omega), hm, hr, hF⟩

open Reg in
/-- Bit `Reg.scanIdx` of `Reg.argA`, when `Reg.scanIdx` is not `Reg.argB`. -/
private def otherBitTest : Code .standard 32 := ram[
  tA ← argA >>> scanIdx; tA ← tA &&& wS; tV ← #1;
  if scanIdx = argB then [ tV ← #0 ] else [ tV ← tV ];
  result ← tA &&& tV ]

/-- The least name below `Reg.passLen` other than `Reg.argB` that is a bit of `Reg.argA`, into
`Reg.wT` (`exec_otherBitCode`). -/
def otherBitCode : Code .standard 32 := scanCode otherBitTest

/-- **The least other bit.** With a word `W` in `Reg.argA`, a name `v` in `Reg.argB` and the bound
`N` in `Reg.passLen`, `otherBitCode` leaves `((List.range N).find? fun i => W.testBit i &&
i != v).getD N` in `Reg.wT` within `15 N + 6` instructions, at every width at which `W`
and `N + 1` fit, keeping the memory and every register from `14` on. -/
theorem exec_otherBitCode {w N W v : ℕ} (x : Data 32) (hW : x.regs Reg.argA = W)
    (hv : x.regs Reg.argB = v) (hN : x.regs Reg.passLen = N) (hfW : Fits w W)
    (hfit : Fits w (N + 1)) :
    ∃ y, ExecWithin w otherBitCode x y (15 * N + 6) ∧ y.mem = x.mem ∧
      (∀ i : Fin 32, 14 ≤ i.val → y.regs i = x.regs i) ∧
      y.regs Reg.wT = ((List.range N).find? fun i => W.testBit i && i != v).getD N := by
  obtain ⟨y, hy, hm, hr, hF, -⟩ := exec_scanCode (T := 7) otherBitTest
    (fun i => W.testBit i && i != v) x hN hfit (fun z _ hr _ ho => by
      have hWz : z.regs Reg.argA = W := (hr _ (by decide)).trans hW
      have hvz : z.regs Reg.argB = v := (hr _ (by decide)).trans hv
      have hand1 : ∀ a : Bool, a.toNat &&& 1 = a.toNat := fun a => by
        simpa using Bool.toNat_and_toNat a true
      unfold otherBitTest
      by_cases hK : z.regs Reg.scanIdx = v
      all_goals
        wram_exec * [hWz, hvz, ho, hK, Nat.shiftRight_and_one, hand1, Nat.and_zero]
        refine ⟨rfl, ?_, fun i hi => ?_⟩
        · wram_simp
          first
            | (rw [hK, bne_self_eq_false, Bool.and_false]; rfl)
            | rw [bne_iff_ne.mpr hK, Bool.and_true]
        · rcases hi with rfl | rfl | rfl | rfl | hi
          all_goals try (have := not_mem_lowRegs hi)
          all_goals wram_simp)
  exact ⟨y, hy.mono (by omega), hm, hr, hF⟩

/-! ### The reader search -/

/-- Scratch registers of the reader test. -/
private abbrev t₄ : Fin 32 := 4
private abbrev t₅ : Fin 32 := 5

open Reg in
/-- Whether the gate `Reg.scanIdx` is live (its bit of the gate mask in `Reg.argA`) and reads the
name `Reg.argB` (`rowReads` of its row in the gate table at `Reg.passBase`), into `Reg.result`
(`exec_gateReadsCode`). The reader search and the children search share it. -/
def gateReadsCode : Code .standard 32 := ram[
  tA ← argA >>> scanIdx; tA ← tA &&& wS;
  tV ← scanIdx + scanIdx; tV ← tV + scanIdx; tV ← passBase + tV; tV ← tV + wS; tS ← *tV;
  tV ← tV + wS; tV ← *tV;
  t₄ ← wS + wS; t₄ ← argB + t₄;
  t₅ ← #0; if tS = t₄ then [ t₅ ← #1 ] else [ if tV = t₄ then [ t₅ ← #1 ] else [ t₅ ← t₅ ] ];
  result ← tA &&& t₅ ]

/-- **The live-gate reader test.** For the gate `K` in `Reg.scanIdx`, a gate mask in `Reg.argA`,
a gate table at `G` in `Reg.passBase` with the row `r` of `K`, and a name `p` in `Reg.argB`,
`gateReadsCode` leaves `(gates.testBit K && rowReads r p).toNat` in `Reg.result` within `18`
instructions, at every width at which `G + 3 K + 2`, `p + 2` and the mask fit. It keeps the memory
and the registers `Reg.scanIdx`, `Reg.wS`, `Reg.wQ`, `Reg.wT` and every register from `14` on. -/
theorem exec_gateReadsCode {w G K p gates : ℕ} {r : GateRow} (z : Data 32)
    (hK : z.regs Reg.scanIdx = K) (ho : z.regs Reg.wS = 1) (hA : z.regs Reg.argA = gates)
    (hG : z.regs Reg.passBase = G) (hp : z.regs Reg.argB = p) (hrow : GateRowAt G K r z.mem)
    (hf : Fits w (G + 3 * K + 2)) (hfp : Fits w (p + 2)) (hgates : Fits w gates) :
    ∃ z', ExecWithin w gateReadsCode z z' 18 ∧ z'.mem = z.mem ∧
      z'.regs Reg.result = (gates.testBit K && rowReads r p).toNat ∧
      ∀ i : Fin 32, (i = Reg.scanIdx ∨ i = Reg.wS ∨ i = Reg.wQ ∨
        i = Reg.wT ∨ 14 ≤ i.val) → z'.regs i = z.regs i := by
  obtain ⟨-, hl, hr⟩ := hrow.words
  have hand1 : ∀ a : Bool, a.toNat &&& 1 = a.toNat := fun a => by
    simpa using Bool.toNat_and_toNat a true
  have ht : (gates.testBit K && rowReads r p) =
      (gates.testBit K && (decide (r.left = p + 2) || decide (r.right = p + 2))) := by
    simp only [rowReads]
  rw [ht]
  unfold gateReadsCode
  by_cases hL : r.left = p + 2 <;> by_cases hR : r.right = p + 2 <;>
    wram_exec * [hK, hA, hG, hp, ho, hl, hr, hL, hR, Nat.shiftRight_and_one, Bool.toNat_and_toNat,
      hand1, Nat.and_zero] <;>
    refine ⟨rfl, ?_, fun i hi => ?_⟩ <;>
    first
      | (rcases hi with rfl | rfl | rfl | rfl | hi
         all_goals try (have := not_mem_lowRegs hi)
         all_goals wram_simp)
      | (wram_simp; simp_all)

open Reg in
/-- Whether the gate `Reg.scanIdx` is a gate other than `Reg.argB` that reads `Reg.argB`: `0` for
the gate `Reg.argB` itself, the live-gate reader test otherwise. -/
private def readerTest : Code .standard 32 :=
  .branch (.eq scanIdx argB) (ram[ result ← #0 ]) gateReadsCode

open Reg in
/-- `pFindReader` on the image: the gate mask, the gate table, then the scan; the reader (or `N`)
is left in `Reg.wT` (`exec_readerCode`). -/
def readerCode : Code .standard 32 :=
  .seq (ram[ wT ← #2; wT ← base + wT; argA ← *wT; wQ ← #5; passBase ← base + wQ;
    passLen ← argN ]) (scanCode readerTest)

/-- **The reader search on the memory image.** With the base address `b`, the name bound `N` and
a gate name `G < N` in `Reg.base`, `Reg.argN` and `Reg.argB`, for the image of `P` at `b` with
`N` gate rows and a word-sized gate mask, `readerCode` leaves `(pFindReader N G P).getD N` in
`Reg.wT` within `28 N + 12` instructions, at every width `w ≥ N + 2` at which `b + 5 + 3 N`
fits. It keeps the memory and every register from `14` on except `Reg.argA`, `Reg.passBase` and
`Reg.passLen`. -/
theorem exec_readerCode {w b N E n G : ℕ} {P : PackedState} (x : Data 32)
    (hb : x.regs Reg.base = b) (hN : x.regs Reg.argN = N) (hG : x.regs Reg.argB = G)
    (hGN : G < N) (hw : N + 2 ≤ w) (haddr : Fits w (b + 5 + 3 * N))
    (hI : Stored ⟨b, N, E, n⟩ P x.mem) (hgl : P.gateRows.length = N) (hgates : Fits w P.gates) :
    ∃ y, ExecWithin w readerCode x y (28 * N + 12) ∧ y.mem = x.mem ∧
      y.regs Reg.wT = (pFindReader N G P).getD N ∧
      ∀ i : Fin 32, 14 ≤ i.val → i ≠ Reg.argA → i ≠ Reg.passBase → i ≠ Reg.passLen →
        y.regs i = x.regs i := by
  have hNw : Fits w (N + 1) := Nat.lt_of_lt_of_le Nat.lt_two_pow_self
    (Nat.pow_le_pow_right (by decide) (by omega))
  wram_exec * [readerCode, hb, hN, hI.gates]
  wram_call (exec_scanCode (T := 20) readerTest
      (fun K => P.gates.testBit K && (decide (K ≠ G) &&
        (decide ((P.gateRows.getD K ⟨0, 0, 0⟩).left = G + 2) ||
          decide ((P.gateRows.getD K ⟨0, 0, 0⟩).right = G + 2)))) (N := N)) [hNw]
    with y₁ ⟨m₁, r₁, F₁, -⟩
  · refine ⟨by omega, by wram_simp [m₁], F₁, fun i hi h₁ h₂ h₃ => ?_⟩
    have := not_mem_lowRegs hi
    wram_simp [r₁ i hi]
  · intro z hm hr hlt ho
    have hAz : z.regs Reg.argA = P.gates := (hr _ (by decide)).trans (by wram_simp)
    have hPz : z.regs Reg.passBase = b + 5 := (hr _ (by decide)).trans (by wram_simp)
    have hGz : z.regs Reg.argB = G := (hr _ (by decide)).trans (by wram_simp [hG])
    have hrow : GateRowAt (b + 5) (z.regs Reg.scanIdx)
        (P.gateRows.getD (z.regs Reg.scanIdx) ⟨0, 0, 0⟩) z.mem := by
      rw [hm]
      wram_simp
      exact hI.gateRow (by omega)
    unfold readerTest
    by_cases hKG : z.regs Reg.scanIdx = G
    · wram_exec * [hKG, hGz]
      exact ⟨rfl, by wram_simp [hKG]; simp, fun i hi => by
        rcases hi with rfl | rfl | rfl | rfl | hi
        all_goals try (have := not_mem_lowRegs hi)
        all_goals wram_simp⟩
    · wram_exec * [hKG, hGz]
      wram_call (exec_gateReadsCode (G := b + 5) (K := z.regs Reg.scanIdx) (p := G)
          (gates := P.gates) (r := P.gateRows.getD (z.regs Reg.scanIdx) ⟨0, 0, 0⟩))
          [hrow, hgates]
        with z' ⟨m, t, k⟩
      exact ⟨by omega, m, by rw [t]; simp [hKG, rowReads], k⟩

end Cslib.Algorithms.WordRAM.Refuter4n
