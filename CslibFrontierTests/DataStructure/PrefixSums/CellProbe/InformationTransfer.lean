/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

import CslibFrontier.DataStructure.PrefixSums.CellProbe.InformationTransfer

/-!
# Tests for Cell-Probe Information Transfer and Pătraşcu–Demaine `Ω(log n)` Lower Bounds
-/

set_option linter.privateModule false

namespace CslibFrontierTests.DataStructure.PrefixSums.CellProbe.InformationTransfer

open Cslib.CellProbe Cslib.DataStructure Cslib.DataStructure.PrefixSums Cslib.Radix
open Cslib.DataStructure.PrefixSums.CellProbe

/-! ### Concrete direct-array cell-probe scheme & `StateTransitionImpl` witness -/

/-- Read and sum the first `k ≤ n` cells of `Mem n w` in `ZMod (2 ^ w)` using `k` probes. -/
private def sumFirstCells (n w : ℕ) : (k : ℕ) → k ≤ n → ProbeTree n w (ZMod (2 ^ w))
  | 0, _ => pure 0
  | k + 1, hk =>
    sumFirstCells n w k (Nat.le_of_succ_le hk) >>= fun acc =>
      (fun v : BitVec w => acc + (v.toNat : ZMod (2 ^ w))) <$> ProbeTree.read ⟨k, hk⟩

private theorem run_sumFirstCells {n w : ℕ} (m : Mem n w) {s : List (ZMod (2 ^ w))}
    (hlen : s.length = n) (hrep : ∀ i : Fin n, s.getD i.val 0 = ((m i).toNat : ZMod (2 ^ w))) :
    ∀ (k : ℕ) (hk : k ≤ n),
      (sumFirstCells n w k hk).run m = ((s.take k).sum, m) ∧
      (sumFirstCells n w k hk).probes m = k
  | 0, _ => by simp [sumFirstCells]
  | k + 1, hk => by
    obtain ⟨hrun, hpr⟩ := run_sumFirstCells m hlen hrep k (Nat.le_of_succ_le hk)
    have htake : (s.take (k + 1)).sum = (s.take k).sum + s.getD k 0 := by
      have hkl : k < s.length := by omega
      rw [List.take_add_one, List.getElem?_eq_getElem hkl, Option.toList_some, List.sum_append,
        List.sum_singleton, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkl,
        Option.getD_some]
    simp only [sumFirstCells, ProbeTree.run_bind, ProbeTree.probes_bind, hrun,
      ProbeTree.run_map, ProbeTree.probes_map, ProbeTree.run_read, ProbeTree.probes_read,
      hpr, htake, hrep ⟨k, hk⟩]
    exact ⟨trivial, trivial⟩

/-- Concrete `n`-cell `w`-bit direct-array scheme for `PrefixSums.spec (ZMod (2 ^ w))`:
`.add pos δ` reads and updates cell `pos` (`≤ 2` probes), and `.sum len` sums the first
`min len n` cells (`≤ n` probes). -/
private def directArrayScheme (n w : ℕ) :
    Cslib.CellProbe.Scheme (PrefixSums.Op (ZMod (2 ^ w)))
      (PrefixSums.Op.Result (ZMod (2 ^ w))) n w where
  init := zeroMem n w
  step
    | .add pos δ =>
      if h : pos < n then
        ProbeTree.read ⟨pos, h⟩ >>= fun cur =>
          let nextVal : ZMod (2 ^ w) := (cur.toNat : ZMod (2 ^ w)) + δ
          (fun _ => ()) <$> ProbeTree.write ⟨pos, h⟩ (BitVec.ofNat w nextVal.val)
      else
        pure ()
    | .sum len => sumFirstCells n w (min len n) (Nat.min_le_right len n)

/-- Certified zero-potential `StateTransitionImpl` of `PrefixSums.spec (ZMod (2 ^ w))` for
`directArrayScheme n w` (`tu = 2`, `tq = n`). -/
private def directArrayImpl (n w : ℕ) :
    Cslib.DataStructure.CellProbe.StateTransitionImpl
      (PrefixSums.spec (ZMod (2 ^ w))) (directArrayScheme n w) (List.replicate n 0) :=
  haveI : NeZero (2 ^ w) := ⟨Nat.pos_iff_ne_zero.mp (Nat.two_pow_pos w)⟩
  Cslib.DataStructure.CellProbe.StateTransitionImpl.ofFn
    (fun s m => s.length = n ∧ ∀ i : Fin n, s.getD i.val 0 = ((m i).toNat : ZMod (2 ^ w)))
    (fun _ o => match o with | .add _ _ => 2 | .sum _ => n)
    ⟨List.length_replicate, fun i => by
      simp [directArrayScheme, zeroMem, List.getD_eq_getElem?_getD, i.isLt]⟩
    (fun _ => 0) 0 le_rfl
    (fun s m o ⟨hlen, hrep⟩ _ => by
      cases o with
      | add pos δ =>
        dsimp only [directArrayScheme, PrefixSums.spec, StateTransitionSpec.stepFn,
          PrefixSums.step]
        split_ifs with hpos
        · simp only [ProbeTree.run_bind, ProbeTree.probes_bind, ProbeTree.run_read,
            ProbeTree.probes_read, ProbeTree.run_map, ProbeTree.probes_map,
            ProbeTree.run_write, ProbeTree.probes_write]
          refine ⟨trivial, ⟨by simp [hlen], fun i => ?_⟩, by omega⟩
          rw [PrefixSums.getD_addAt s δ (by omega) i.val]
          by_cases hi : i.val = pos
          · have hfin : i = ⟨pos, hpos⟩ := Fin.ext hi
            subst hfin
            simp only [↓reduceIte, Function.update_self, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (ZMod.val_lt _), ZMod.natCast_zmod_val, hrep ⟨pos, hpos⟩]
          · have hfin : i ≠ ⟨pos, hpos⟩ := fun h => hi (congrArg Fin.val h)
            simp only [hi, ↓reduceIte, Function.update_of_ne hfin, hrep i]
        · simp only [ProbeTree.run_pure, ProbeTree.probes_pure]
          rw [PrefixSums.addAt_of_length_le δ (by omega)]
          exact ⟨trivial, ⟨hlen, hrep⟩, by omega⟩
      | sum len =>
        dsimp only [directArrayScheme, PrefixSums.spec, StateTransitionSpec.stepFn,
          PrefixSums.step]
        obtain ⟨hrun, hpr⟩ := run_sumFirstCells m hlen hrep (min len n) (Nat.min_le_right len n)
        rw [hrun, hpr]
        have htake_eq : s.take (min len n) = s.take len := by
          by_cases hle : len ≤ n
          · rw [Nat.min_eq_left hle]
          · rw [Nat.min_eq_right (Nat.le_of_not_le hle), List.take_of_length_le (by omega),
              List.take_of_length_le (by omega)]
        exact ⟨congrArg List.sum htake_eq, ⟨hlen, hrep⟩, by omega⟩)

/-! ### Concrete witnesses -/

example : bitRev 3 0 = 0 := rfl
example : bitRev 3 1 = 4 := rfl
example : bitRev 3 2 = 2 := rfl
example : bitRev 3 3 = 6 := rfl
example : bitRev 3 5 = 5 := rfl
example : bitRev 3 6 = 3 := rfl
example : bitRev 3 7 = 7 := rfl

example (t : Fin 8) : bitRev 3 (bitRev 3 t.val) = t.val :=
  bitRev_involutive t.isLt

/-- Concrete instantiation of the deterministic `Ω(log n)` amortized bound at `S ≤ 2 ^ w` (`c = 1`)
for `n = 2 ^ 16`: any zero-initial-potential deterministic cell-probe implementation of
`PrefixSums.spec (ZMod (2 ^ 16))` satisfies `2 ≤ tu + tq`. -/
example {S tu tq : ℕ} (hS : S ≤ 2 ^ 16)
    {P : Cslib.CellProbe.Scheme (PrefixSums.Op (ZMod (2 ^ 16)))
      (PrefixSums.Op.Result (ZMod (2 ^ 16))) S 16}
    (C : Cslib.DataStructure.CellProbe.StateTransitionImpl (PrefixSums.spec (ZMod (2 ^ 16))) P
      (List.replicate (2 ^ 16) 0))
    (hinit : C.initPotential = 0)
    (htu : ∀ s pos δ, pos < 2 ^ 16 → C.charge s (.add pos δ) ≤ tu)
    (htq : ∀ s len, 1 ≤ len → len ≤ 2 ^ 16 → C.charge s (.sum len) ≤ tq) :
    2 ≤ tu + tq := by
  have h := log_le_mul_amortized_of_stateTransitionImpl (c := 1) (n := 2 ^ 16) (w := 16)
    (by omega) (by omega) (by simpa using hS) C hinit htu htq
  rw [Nat.log_pow (by norm_num)] at h
  omega

/-- Concrete instantiation of the Las Vegas randomized `Ω(log n)` amortized bound at `S ≤ 2 ^ w`
(`c = 1`) for `n = 2 ^ 16`: any zero-initial-potential Las Vegas randomized implementation of
`PrefixSums.spec (ZMod (2 ^ 16))` satisfies `2 ≤ tu + tq`. -/
example {S tu tq : ℕ} (hS : S ≤ 2 ^ 16)
    {P : Cslib.CellProbe.Randomized.Scheme (PrefixSums.Op (ZMod (2 ^ 16)))
      (PrefixSums.Op.Result (ZMod (2 ^ 16))) S 16}
    (C : Cslib.DataStructure.CellProbe.Randomized.StateTransitionImpl
      (PrefixSums.spec (ZMod (2 ^ 16))) P (List.replicate (2 ^ 16) 0))
    (hinit : C.initPotential = 0)
    (htu : ∀ s pos δ, pos < 2 ^ 16 → C.charge s (.add pos δ) ≤ tu)
    (htq : ∀ s len, 1 ≤ len → len ≤ 2 ^ 16 → C.charge s (.sum len) ≤ tq) :
    2 ≤ tu + tq := by
  have h := log_le_mul_amortized_of_randomized_stateTransitionImpl (c := 1) (n := 2 ^ 16) (w := 16)
    (by omega) (by omega) (by simpa using hS) C hinit htu htq
  rw [Nat.log_pow (by norm_num)] at h
  omega

/-- Unconditional hypothesis-free witness discharging all premises of
`log_le_mul_amortized_of_stateTransitionImpl` on `directArrayImpl (2 ^ 16) 16`. -/
example :
    ∃ (P : Cslib.CellProbe.Scheme (PrefixSums.Op (ZMod (2 ^ 16)))
        (PrefixSums.Op.Result (ZMod (2 ^ 16))) (2 ^ 16) 16)
      (C : Cslib.DataStructure.CellProbe.StateTransitionImpl
        (PrefixSums.spec (ZMod (2 ^ 16))) P (List.replicate (2 ^ 16) 0)),
      C.initPotential = 0 ∧ 16 ≤ 8 * (2 + 2 ^ 16) := by
  refine ⟨directArrayScheme (2 ^ 16) 16, directArrayImpl (2 ^ 16) 16, rfl, ?_⟩
  have h := log_le_mul_amortized_of_stateTransitionImpl (c := 1) (n := 2 ^ 16) (w := 16)
    (by omega) (by omega) (by norm_num) (directArrayImpl (2 ^ 16) 16) rfl
    (fun _ _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)
  rw [Nat.log_pow (by norm_num : 1 < 2)] at h
  exact h

/-- Unconditional hypothesis-free witness discharging all premises of
`log_le_mul_amortized_of_randomized_stateTransitionImpl` via
`(directArrayImpl (2 ^ 16) 16).toRandomized`. -/
example :
    ∃ (P : Cslib.CellProbe.Randomized.Scheme (PrefixSums.Op (ZMod (2 ^ 16)))
        (PrefixSums.Op.Result (ZMod (2 ^ 16))) (2 ^ 16) 16)
      (C : Cslib.DataStructure.CellProbe.Randomized.StateTransitionImpl
        (PrefixSums.spec (ZMod (2 ^ 16))) P (List.replicate (2 ^ 16) 0)),
      C.initPotential = 0 ∧ 16 ≤ 8 * (2 + 2 ^ 16) := by
  refine ⟨_, (directArrayImpl (2 ^ 16) 16).toRandomized, rfl, ?_⟩
  have h := log_le_mul_amortized_of_randomized_stateTransitionImpl (c := 1) (n := 2 ^ 16) (w := 16)
    (by omega) (by omega) (by norm_num) (directArrayImpl (2 ^ 16) 16).toRandomized rfl
    (fun _ _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)
  rw [Nat.log_pow (by norm_num : 1 < 2)] at h
  exact h

end CslibFrontierTests.DataStructure.PrefixSums.CellProbe.InformationTransfer
