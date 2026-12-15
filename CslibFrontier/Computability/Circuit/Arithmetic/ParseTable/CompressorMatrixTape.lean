/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.CompressorMatrixPowers
public import CslibFrontier.Computability.WordRAM.Trace.NativeBitMultiplicity
import Mathlib.Logic.Equiv.Fin.Basic

/-! # Word layout of the binary matrix tally -/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.CompressorMatrix

open Cslib.WordRAM.RegisterTrace.BinaryChoice
open Cslib.WordRAM Cslib.WordRAM.RegisterTrace.Jobs Cslib.Probability

variable {s b d width : ℕ}

/-- Row-major order, with the bit of a matrix entry varying fastest. -/
private def position :
    (((Fin s × Fin b) × Fin d) × Fin d) × Fin width ≃ Fin (s * b * d * d * width) :=
  (Equiv.prodCongr ((Equiv.prodCongr ((Equiv.prodCongr finProdFinEquiv
    (Equiv.refl _)).trans finProdFinEquiv) (Equiv.refl _)).trans finProdFinEquiv)
    (Equiv.refl _)).trans finProdFinEquiv

/-- First word of a matrix entry for scalar `i` and exponent bit `e`. -/
def entryOffset (width : ℕ) (i : Fin s) (e : Fin b) (u v : Fin d) : ℕ :=
  width * (v.val + d * (u.val + d * (e.val + b * i.val)))

/-- Address of the matrix for scalar `i` and exponent bit `k`. The scan uses `k = b`
for the cursor just past a row, which is the start of the next row. -/
@[expose] def matrixAddress (base d width b i k : ℕ) : ℕ :=
  base + (k + b * i) * (width * (d * d))

theorem entryAddress_eq (base width : ℕ) (i : Fin s) (e : Fin b) (u v : Fin d) :
    base + entryOffset width i e u v =
      matrixAddress base d width b i.val e.val + width * (v.val + d * u.val) := by
  unfold entryOffset matrixAddress
  ring

/-- A rectangular table with enough bits for every selected entry. The physical scan
only depends on these bounds, independently of how the matrices were obtained. -/
structure TableFits (rows : Fin s → List (Matrix (Fin d) (Fin d) ℕ)) (b width : ℕ) : Prop where
  length : ∀ i, (rows i).length = b
  pos : 0 < width
  entry : ∀ (i : Fin s) (e : Fin b) (u v : Fin d), Fits width ((rows i).getD e.val 0 u v)

variable (rows : Fin s → List (Matrix (Fin d) (Fin d) ℕ))

/-- The scalar rows use the same exponent capacity and entry width. -/
def tableWords (b width : ℕ) : List ℕ :=
  List.ofFn fun k : Fin (s * b * d * d * width) =>
    let ⟨⟨⟨⟨i, e⟩, u⟩, v⟩, j⟩ := position.symm k
    (((rows i).getD e.val 0 u v).testBit j.val).toNat

theorem length_tableWords : (tableWords rows b width).length = s * b * d * d * width :=
  List.length_ofFn

/-- Each scalar and exponent bit selects one matrix of the stride used by the scan. -/
theorem length_tableWords_stride :
    (tableWords rows b width).length = s * b * (width * (d * d)) := by
  rw [length_tableWords, Nat.mul_comm width]
  simp only [Nat.mul_assoc]

theorem le_one_of_mem_tableWords {x : ℕ} (hx : x ∈ tableWords rows b width) : x ≤ 1 := by
  rw [tableWords, List.mem_ofFn] at hx
  obtain ⟨k, rfl⟩ := hx
  exact Bool.toNat_le _

variable {mem : ℕ → ℕ} {base : ℕ}

theorem read_tableWords (hread : ∀ k, ∀ hk : k < (tableWords rows b width).length,
    mem (base + k) = (tableWords rows b width)[k])
    (i : Fin s) (e : Fin b) (u v : Fin d) (j : Fin width) :
    mem (base + entryOffset width i e u v + j.val) =
      (((rows i).getD e.val 0 u v).testBit j.val).toNat := by
  let k := position ((((i, e), u), v), j)
  have hr := hread k.val (by rw [length_tableWords]; exact k.isLt)
  rw [Nat.add_assoc, Nat.add_comm (entryOffset width i e u v)]
  simp only [tableWords, List.getElem_ofFn, k] at hr
  rw [Equiv.symm_apply_apply] at hr
  exact hr

theorem entryOffset_end_le (width : ℕ) (i : Fin s) (e : Fin b) (u v : Fin d) :
    entryOffset width i e u v + width ≤ s * b * d * d * width := by
  let a := finProdFinEquiv (finProdFinEquiv (finProdFinEquiv (i, e), u), v)
  have h := Nat.mul_le_mul_left width a.isLt
  rw [Nat.mul_succ, Nat.mul_comm width (s * b * d * d)] at h
  exact h

/-- The binary gate applied to the selected cell of the public matrix table
has exactly that entry's natural multiplicity. The gate only needs the bound on the
selected entry and the end address of its bits. -/
theorem entry_weight {r w pc entry : ℕ} {program : List (Instruction .exact r)}
    {ptr stop draw one zero : Fin r}
    (i : Fin s) (e : Fin b) (u v : Fin d)
    (hval : Fits width ((rows i).getD e.val 0 u v))
    (x : Data r) (fuel budget : ℕ) (f : Option (JobPath r) → ℤ) (a : ℤ)
    (h : Cslib.Program.Contains program pc (bitMultiplicityGate ptr stop draw one zero pc entry))
    (hu : x.regs one = 1) (hz : x.regs zero = 0)
    (hpd : ptr ≠ draw) (hsd : stop ≠ draw) (hsp : stop ≠ ptr)
    (hod : one ≠ draw) (hop : one ≠ ptr) (hzd : zero ≠ draw) (hzp : zero ≠ ptr)
    (hw : Fits w 1) (hf : Fits w (base + entryOffset width i e u v + width))
    (hptr : x.regs ptr = base + entryOffset width i e u v)
    (hstop : x.regs ptr + width = x.regs stop)
    (hread : ∀ k, ∀ hk : k < (tableWords rows b width).length,
      x.mem (base + k) = (tableWords rows b width)[k])
    (ht : budget + 6 * width + 2 ≤ fuel)
    (hr : f (some ⟨.halt 0, []⟩) = 0)
    (hn : ∀ (y : Data r) (t : ℕ), budget ≤ t → y.mem = x.mem →
      (∀ j, j ≠ ptr → j ≠ draw → y.regs j = x.regs j) →
      jobMass w program f t entry y = a) :
    jobMass w program f fuel pc x =
      ((rows i).getD e.val 0 u v : ℤ) * a := by
  refine bitMultiplicityGate_weight x _ width fuel budget f a h hu hz hpd hsd hsp hod hop hzd
    hzp hw ?_ hstop hval ?_ ht hr hn
  · rw [← hstop, hptr]
    exact hf
  · intro j hj
    rw [hptr]
    exact read_tableWords rows hread i e u v ⟨j, hj⟩

end Cslib.Circuits.Arithmetic.ParseTable.CompressorMatrix
