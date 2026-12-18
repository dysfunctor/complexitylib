/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.Deduplicate.Model
public import CslibFrontier.Computability.WordRAM.ListArray
import CslibFrontier.Computability.WordRAM.SymbolicExec.Havoc

/-!
# Native counting of one adjacent run

The counter tests the array bound before every read and stops at the first different word.
No sorting or counting oracle is used. The mathematical end index is a proof parameter and
does not occur in the code or a register.

## Main definitions

* `Count.body`, `Count.code`: the native run-counting loop.

## Main results

* `Count.exec`: every matching input position advances the cursor, with linear charged time.
-/

@[expose] public section

namespace Cslib.Algorithms.WordRAM.Deduplicate

open Cslib.WordRAM

/-- Input length. -/
abbrev len : Fin 16 := 0
/-- Sorted input array. -/
abbrev src : Fin 16 := 1
/-- Unique-key output array. -/
abbrev keys : Fin 16 := 2
/-- Multiplicity output array. -/
abbrev counts : Fin 16 := 3
/-- Input cursor. -/
abbrev idx : Fin 16 := 4
/-- Number of completed output runs. -/
abbrev out : Fin 16 := 5
/-- Current run key. -/
abbrev key : Fin 16 := 6
/-- Current run multiplicity. -/
abbrev count : Fin 16 := 7
/-- Loaded input word. -/
abbrev value : Fin 16 := 8
/-- Address temporary. -/
abbrev addr : Fin 16 := 9
/-- Constant one. -/
abbrev one : Fin 16 := 10
/-- Run-counting loop flag. -/
abbrev active : Fin 16 := 11

namespace Count

/-- Read the next word only if the cursor is in bounds; count it or end the run. -/
def body : Code .standard 16 := ram[
  if idx < len then [
    addr ← src + idx; value ← *addr;
    if value = key then [ count ← count + one; idx ← idx + one ]
      else [ active ← #0 ]
  ] else [ active ← #0 ] ]

/-- Count from the current cursor, starting with zero count and flag one. -/
def code : Code .standard 16 := .loop (.eq active one) body

/-- Count a maximal adjacent run in `8c+10` instructions, including the terminating test.
`stop` is a proof parameter: execution learns the boundary solely through charged comparisons
and loads. Every read word (`k` and, when `stop < n`, the terminating word `x.mem (s + stop)`),
the one-past-end address `s + n`, and the flag constant `1` must fit in `w` bits. The source
memory is unchanged. Empty runs are also admitted by this kernel. -/
theorem exec {w s n start stop k : ℕ} (x : Data 16)
    (hn : x.regs len = n) (hs : x.regs src = s) (hi : x.regs idx = start)
    (hk : x.regs key = k) (hc : x.regs count = 0)
    (ha : x.regs active = 1) (ho : x.regs one = 1)
    (hle : start ≤ stop) (hstop : stop ≤ n)
    (hmem : ∀ j, start ≤ j → j < stop → x.mem (s + j) = k)
    (hnext : stop < n → x.mem (s + stop) ≠ k)
    (hfit : Fits w (s + n)) (_hkfit : Fits w k)
    (_hnext_fit : stop < n → Fits w (x.mem (s + stop))) (_h1 : Fits w 1) :
    ∃ y, ExecWithin w code x y (8 * (stop - start) + 10) ∧
      y.regs idx = stop ∧ y.regs count = stop - start ∧ y.mem = x.mem := by
  unfold code
  wram_loop_invariant
    (fun y => start ≤ y.regs idx ∧ y.regs idx ≤ stop ∧ y.regs count = y.regs idx - start ∧
      y.regs active ≤ 1 ∧ (y.regs active = 0 → y.regs idx = stop) ∧ y.mem = x.mem)
    measure (fun y => stop - y.regs idx + y.regs active) cost 6 [hi, hc, ha, ho]
  · intro v m ⟨hlo, hhi, hyc, hya, hyend, hym⟩ hyflag
    by_cases hlt : v idx < stop
    · have hread : m (s + v idx) = k := hym ▸ hmem _ hlo hlt
      wram_exec * [body, hn, hs, hk, ho, hyflag, hyc, hread]
      wram_simp [hym]
      exact ⟨⟨by omega, by omega, by omega, by omega, by omega⟩, by omega⟩
    · have hend : v idx = stop := by omega
      by_cases hsn : stop < n
      · have hread : m (s + stop) ≠ k := hym ▸ hnext hsn
        wram_exec * [body, hn, hs, hk, ho, hyflag, hyc, hend, hread]
        wram_simp [hend, hyflag, hyc, hym, hle, le_rfl, implies_true]
      · wram_exec * [body, hn, hs, hk, ho, hyflag, hyc, hend]
        wram_simp [hend, hyflag, hyc, hym, hle, le_rfl, implies_true]
  · intro v m ⟨_, _, hyc, hya, hyend, hym⟩ hnot
    have hend : v idx = stop := hyend (by omega)
    exact ⟨by omega, hend, hend ▸ hyc, hym⟩

end Count
end Cslib.Algorithms.WordRAM.Deduplicate
