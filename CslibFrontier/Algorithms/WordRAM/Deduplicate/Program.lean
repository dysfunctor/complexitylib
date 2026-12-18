/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.Deduplicate.Count
import CslibFrontier.Computability.WordRAM.MemoryView
import CslibFrontier.Computability.WordRAM.SymbolicExec.Havoc

/-!
# Complete native adjacent deduplication and multiplicity arrays

The input is a sorted array. The program counts one maximal adjacent run, emits its key and
full count, and repeats. The output consists of two adjacent arrays, each with capacity equal
to the input length. All run tests, loads, stores, address calculations and control instructions
are charged. The total time is linear, including repeated keys and empty inputs.

## Main definitions

* `flush`: store one key/count pair and advance the output cursor.
* `body`: count and emit one complete run.
* `code`: the full adjacent deduplication program.

## Main results

* `exec`: full unique-key and multiplicity output with a linear native instruction bound.
-/

@[expose] public section

namespace Cslib.Algorithms.WordRAM.Deduplicate

open Cslib.WordRAM

/-- Store one key/count pair and advance the output cursor. -/
def flush : Code .standard 16 := ram[
  addr ← keys + out; *addr ← key;
  addr ← counts + out; *addr ← count; out ← out + one ]

/-- Count and emit the next maximal run. -/
def body : Code .standard 16 :=
  .seq (ram[ addr ← src + idx; key ← *addr; count ← #0; active ← #1 ])
    (.seq Count.code flush)

/-- Initialize the two cursors and count all adjacent runs. -/
def code : Code .standard 16 :=
  .seq (ram[ one ← #1; idx ← #0; out ← #0 ]) (.loop (.lt idx len) body)

/-- Emit each distinct key once and its full multiplicity in at most `29n+5` instructions.
The input precedes the two output blocks; no input cells or cells outside the output blocks
change. Counts are ordinary unsigned words bounded by `n`. Every input word, the output address
bound, and the constant `1` must fit in `w` bits. No restriction on key signs or canonical
encodings is needed: in particular canonical `Signed.encode` inputs are admitted. -/
theorem exec {w s base : ℕ} (xs : List ℕ) (x : Data 16)
    (hn : x.regs len = xs.length) (hs : x.regs src = s)
    (hk : x.regs keys = base) (hc : x.regs counts = base + xs.length)
    (hmem : Block.HoldsList s xs x.mem) (hsorted : xs.Pairwise (· ≤ ·))
    (hwords : ∀ v ∈ xs, Fits w v)
    (hbelow : s + xs.length ≤ base) (hfit : Fits w (base + 2 * xs.length))
    (h1 : Fits w 1) :
    ∃ y rs, ExecWithin w code x y (29 * xs.length + 5) ∧
      RunEncoding xs rs ∧ y.regs out = rs.length ∧
      Block.HoldsList base (rs.map Prod.fst) y.mem ∧
      Block.HoldsList (base + xs.length) (rs.map Prod.snd) y.mem ∧
      Block.HoldsList s xs y.mem ∧
      Modifies (Block.mk base (2 * xs.length)).footprint x.mem y.mem := by
  let n := xs.length
  let I (y : Data 16) : Prop :=
    y.regs idx ≤ n ∧ Block.HoldsList s xs y.mem ∧
    Modifies (Block.mk base (2 * n)).footprint x.mem y.mem ∧
    ∃ rs, RunEncoding (xs.take (y.regs idx)) rs ∧ y.regs out = rs.length ∧
      Block.HoldsList base (rs.map Prod.fst) y.mem ∧
      Block.HoldsList (base + n) (rs.map Prod.snd) y.mem ∧
      ∀ p ∈ rs, ∀ v ∈ xs.drop (y.regs idx), p.1 < v
  simp_rw [exists_and_left]
  wram_exec [code]
  wram_loop_potential I potential (fun y => 29 * (n - y.regs idx)) [hn]
  · exact ⟨Nat.zero_le n, hmem, Modifies.refl _ _, [], ⟨by simp, by simp, by simp [expand]⟩, rfl,
      Block.holdsList_nil _ _, Block.holdsList_nil _ _, by simp⟩
  · rintro v m ⟨hiy, hym, hyf, rs, hrs, hyout, hyrk, hyrc, hrlt⟩ hi
    have htail := hsorted.sublist (List.drop_sublist (v idx) xs)
    rw [List.drop_eq_getElem_cons hi] at htail
    obtain ⟨c, rest, hcp, heq, hrest⟩ := first_run xs[v idx] (xs.drop (v idx + 1)) htail
    have hdrop : xs.drop (v idx) = List.replicate c xs[v idx] ++ rest := by
      rw [List.drop_eq_getElem_cons hi, heq]
    have hlen := congrArg List.length hdrop
    simp only [List.length_drop, List.length_append, List.length_replicate] at hlen
    have hstop : v idx + c ≤ n := by omega
    have hdrop' : xs.drop (v idx + c) = rest := by
      rw [← List.drop_drop, hdrop]
      exact List.drop_left' (by simp)
    have htake : xs.take (v idx + c) = xs.take (v idx) ++ List.replicate c xs[v idx] := by
      rw [List.take_add, hdrop, List.take_left' (by simp)]
    have hrun (j : ℕ) (hlo : v idx ≤ j) (hhi : j < v idx + c) : m (s + j) = xs[v idx] := by
      rw [hym.get j (by omega)]
      have hh : (xs.drop (v idx))[j - v idx]'(by simp only [List.length_drop]; omega) =
          xs[v idx] := by
        simp [hdrop, show j - v idx < c from by omega]
      simpa only [List.getElem_drop, show v idx + (j - v idx) = j from by omega] using hh
    have hnext (hlt : v idx + c < n) : m (s + (v idx + c)) ≠ xs[v idx] := by
      rw [hym.get _ hlt]
      refine (hrest _ ?_).ne'
      rw [← hdrop', List.drop_eq_getElem_cons hlt]
      exact List.mem_cons_self
    have hrl : rs.length ≤ v idx := by
      simpa only [hrs.reconstruct, List.length_take_of_le hiy] using length_le_expand hrs.positive
    have hrs' : RunEncoding (xs.take (v idx + c)) (rs ++ [(xs[v idx], c)]) := by
      refine ⟨?_, ?_, ?_⟩
      · exact fun p hp => (List.mem_append.mp hp).elim (hrs.positive p)
          fun hp => (List.mem_singleton.mp hp) ▸ hcp
      · refine List.pairwise_append.mpr ⟨hrs.ordered, by simp, fun p hp q hq => ?_⟩
        rcases List.mem_singleton.mp hq with rfl
        exact hrlt p hp _ (List.drop_eq_getElem_cons hi ▸ List.mem_cons_self)
      · rw [expand_append, expand_singleton, hrs.reconstruct, htake]
    have hnext_fit (hlt : v idx + c < n) : Fits w (m (s + (v idx + c))) :=
      hym.get _ hlt ▸ hwords _ (List.getElem_mem hlt)
    unfold body flush
    wram_exec * [hs, hym.get _ hi]
    wram_call (Count.exec (stop := v idx + c) (k := xs[v idx]))
      [hn, hs, hrun, hnext, hwords _ (List.getElem_mem hi), hnext_fit, h1]
      with u ⟨hui, huc, hum⟩
    have hum' : u.mem = m := by wram_simp at hum; exact hum
    have huc' : u.regs count = c := by omega
    wram_exec * [hk, hc, hyout]
    wram_simp * [hum', List.length_append, List.length_singleton]
    have hzf : Modifies (Block.mk base (2 * n)).footprint m
        (Function.update (Function.update m (base + rs.length) xs[v idx])
          (base + n + rs.length) c) := by
      intro a hnot
      have ha : ¬(base ≤ a ∧ a < base + 2 * n) := by
        simpa only [Block.mem_footprint, Block.Owns] using hnot
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    refine ⟨⟨hstop, by ram_keep hym using hzf,
      fun a ha => (hzf a ha).trans (hyf a ha), rs ++ [(xs[v idx], c)], hrs',
      by simp, ?_, ?_, ?_⟩, by omega⟩
    · rw [List.map_append, List.map_cons, List.map_nil]
      have hkr := hyrk.append_one xs[v idx]
      rw [List.length_map] at hkr
      ram_keep hkr
    · rw [List.map_append, List.map_cons, List.map_nil]
      have hcr : Block.HoldsList (base + n) (rs.map Prod.snd)
          (Function.update m (base + rs.length) xs[v idx]) := by ram_keep hyrc
      simpa only [List.length_map] using hcr.append_one c
    · intro p hp v' hv
      rw [hdrop'] at hv
      rcases List.mem_append.mp hp with hp | hp
      · exact hrlt p hp v' (hdrop ▸ List.mem_append_right _ hv)
      · exact (List.mem_singleton.mp hp) ▸ hrest v' hv
  · rintro v m ⟨hiy, hym, hyf, rs, hrs, hyout, hyrk, hyrc, -⟩ hcond
    have hend : v idx = xs.length := by omega
    exact ⟨by omega, rs, by simpa only [hend, List.take_length] using hrs,
      hyout, hyrk, hyrc, hym, hyf⟩

end Cslib.Algorithms.WordRAM.Deduplicate
