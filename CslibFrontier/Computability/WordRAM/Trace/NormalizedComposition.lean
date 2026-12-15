/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.BatcherOutputs
import all CslibFrontier.Computability.WordRAM.Trace.GraphDescription

/-!
# Composing literal normalized circuit prefixes and suffixes
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.PairSweep

open Circuits Circuits.Boolean

private theorem gateWords_length (xs : List (Circuits.Boolean.Op × List ℕ)) :
    (xs.flatMap paddedGate).length = 3 * xs.length := by
  induction xs with
  | nil => rfl
  | cons a rest ih => simp [paddedGate, ih, Nat.mul_succ, Nat.add_comm]; omega

/-- Circuits with the same gates have identical normalized gate rows and opcodes. -/
theorem description_gate_prefix {n m k : ℕ} (c : Circuit signature n m)
    (d : Circuit signature n k) (heq : c.code.1 = d.code.1) :
    (∀ i < 3 * c.size, (graphDescription c.code).1[i]? = (graphDescription d.code).1[i]?) ∧
      (graphDescription c.code).2 = (graphDescription d.code).2 := by
  have hSize : c.code.1.length = c.size := Program.length_code c.program
  constructor
  · intro i hi
    have hd : i < (d.code.1.flatMap paddedGate).length := by
      rwa [← heq, gateWords_length, hSize]
    simp only [graphDescription, List.getElem?_append_left hd, heq]
  · simp only [graphDescription, heq]

/-- Composition retains the normalized before-circuit gate words at the same ordinal. -/
theorem description_comp_prefix {n m k : ℕ} (before : Circuit signature n m)
    (after : Circuit signature m k) :
    (∀ i < 3 * before.size,
      (graphDescription (after.comp before).code).1[i]? = (graphDescription before.code).1[i]?) ∧
    (∀ i < before.size,
      (graphDescription (after.comp before).code).2[i]? =
        (graphDescription before.code).2[i]?) := by
  rw [Circuit.code_comp]
  have hSize : before.code.1.length = before.size := Program.length_code before.program
  constructor
  · intro i hi
    have hc : i < (before.code.1.flatMap paddedGate).length := by rwa [gateWords_length, hSize]
    simp only [graphDescription, Circuit.compCode, List.flatMap_append, List.append_assoc,
      List.getElem?_append_left hc]
  · intro i hi
    have hc : i < (before.code.1.map fun g => g.1.toNat).length := by rwa [List.length_map, hSize]
    simp only [graphDescription, Circuit.compCode, List.map_append, List.getElem?_append_left hc]

/-- Prefix gates, relocated suffix gates, and one designated output form the exact normalized
description of a one-output composition. -/
theorem description_of_comp {n m : ℕ} (before : Circuit signature n m)
    (after : Circuit signature m 1) (rows ops : ℕ) (mem : ℕ → ℕ)
    (hPrefixRows : ∀ j < 3 * before.size,
      mem (rows + j) = (graphDescription before.code).1[j]?.getD 0)
    (hPrefixOps : ∀ j < before.size,
      mem (ops + j) = (graphDescription before.code).2[j]?.getD 0)
    (hSuffixRows : let c := after.comp before
      ∀ (i : Fin after.size) (j : Fin 3),
        mem (rows + 3 * before.size + 3 * i.val + j.val) =
          (graphDescription c.code).1[3 * (before.size + i.val) + j.val]?.getD 0)
    (hSuffixOps : ∀ i : Fin after.size, mem (ops + before.size + i.val) =
      (graphDescription (after.comp before).code).2[before.size + i.val]?.getD 0)
    (hOut : ∀ j : Fin 3, mem (rows + 3 * (before.size + after.size) + j.val) =
      (![1, ((after.comp before).outputs 0).toNat, 0] : Fin 3 → ℕ) j) :
    DescriptionImage (after.comp before) rows ops mem := by
  let c := after.comp before
  have hs : c.size = before.size + after.size := rfl
  obtain ⟨hRows, hOps⟩ := description_comp_prefix before after
  have hRowLength := (graphDescription_lengths c).1
  constructor
  · intro j hj
    by_cases hLow : j < 3 * before.size
    · rw [hPrefixRows j hLow, hRows j hLow]
    have hBound : j < 3 * (before.size + after.size + 1) := by
      rw [hRowLength, hs] at hj
      exact hj
    by_cases hGate : j < 3 * (before.size + after.size)
    · let u := (j - 3 * before.size) / 3
      let v := (j - 3 * before.size) % 3
      have hu : u < after.size := by omega
      have hv : v < 3 := Nat.mod_lt _ (by decide)
      have he : j = 3 * (before.size + u) + v := by omega
      simpa only [he, Nat.mul_add, Nat.add_assoc] using hSuffixRows ⟨u, hu⟩ ⟨v, hv⟩
    · let v := j - 3 * (before.size + after.size)
      have hv : v < 3 := by omega
      have he : j = 3 * (before.size + after.size) + v := by omega
      have hOutW := DescriptorRelocation.BatcherLayer.normalizedOutput c 0 ⟨v, hv⟩
      have hCode : 3 * (c.size + (0 : Fin 1).val) + v = j := by rw [hs]; omega
      rw [hCode] at hOutW
      have hm : mem (rows + j) = (![1, (c.outputs 0).toNat, 0] : Fin 3 → ℕ) ⟨v, hv⟩ := by
        rw [he, ← Nat.add_assoc]
        exact hOut ⟨v, hv⟩
      exact hm.trans hOutW.symm
  · intro j hj
    by_cases hLow : j < before.size
    · rw [hPrefixOps j hLow, hOps j hLow]
    let i := j - before.size
    have hi : i < after.size := by rw [hs] at hj; omega
    have he : j = before.size + i := by omega
    simpa only [he, Nat.add_assoc] using hSuffixOps ⟨i, hi⟩

end Cslib.WordRAM.RegisterTrace.Compiler.PairSweep
