/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.DescriptorRelocation
public import CslibFrontier.Computability.Circuit.Boolean.Sorting
import CslibFrontier.Computability.WordRAM.RegisterFrame
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-!
# Native gather input indices for a Batcher compare pair
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.PairSweep.DescriptorRelocation.BatcherFeed

open Circuits Circuits.Boolean bitonicLayerCircuit

private abbrev ptr : Fin 5 := 0
private abbrev value : Fin 5 := 1
private abbrev remain : Fin 5 := 2
private abbrev zero : Fin 5 := 3
private abbrev one : Fin 5 := 4

private def step : Code .exact 5 :=
  .seq (.op (.store ptr value)) <|
  .seq (.op (.exactBin .add ptr ptr one)) <|
  .seq (.op (.exactBin .add value value one)) (.op (.exactBin .sub remain remain one))

private def rangeCode : Code .exact 5 := .loop (.lt zero remain) step

private def rangeInitial (base first count : ℕ) (mem : ℕ → ℕ) : Data 5 :=
  ⟨![base, first, count, 0, 1], mem⟩

private def next (x : Data 5) : Data 5 :=
  (((x.write (x.regs ptr) (x.regs value)).set ptr (x.regs ptr + 1)).set value
    (x.regs value + 1)).set remain (x.regs remain - 1)

private theorem step_exec (w : ℕ) (x : Data 5) (h1 : x.regs one = 1)
    (hp : Fits w (x.regs ptr + 1)) (hv : Fits w (x.regs value + 1))
    (hr : Fits w (x.regs remain - 1)) (ht : 1 ≤ x.regs remain) :
    Exec w step x (next x) 4 := by
  refine WP.Exact.exec ?_
  wram_exec [step, h1, hp, hv, hr, ht]
  rfl

private theorem range_exec (w count : ℕ) (x : Data 5)
    (h0 : x.regs zero = 0) (h1 : x.regs one = 1) (hc : x.regs remain = count)
    (hp : Fits w (x.regs ptr + count)) (hv : Fits w (x.regs value + count))
    (hr : Fits w count) :
    ∃ y, Exec w rangeCode x y (6 * count + 2) ∧
      (∀ i < count, y.mem (x.regs ptr + i) = x.regs value + i) ∧
      ∀ a, a < x.regs ptr ∨ x.regs ptr + count ≤ a → y.mem a = x.mem a := by
  induction count generalizing x with
  | zero =>
    refine ⟨x, ?_, fun _ h => (Nat.not_lt_zero _ h).elim, fun _ _ => rfl⟩
    exact .loop_exit (by simp [Cond.Holds, h0, hc])
  | succ count ih =>
    let z := next x
    have hz0 : z.regs zero = 0 := h0
    have hz1 : z.regs one = 1 := h1
    have hzp : z.regs ptr = x.regs ptr + 1 := rfl
    have hzv : z.regs value = x.regs value + 1 := rfl
    have hzr : z.regs remain = count := by
      change x.regs remain - 1 = count
      omega
    have hm : z.mem = Function.update x.mem (x.regs ptr) (x.regs value) := rfl
    obtain ⟨y, he, hvals, hmem⟩ := ih z hz0 hz1 hzr (hp.of_le (by rw [hzp]; omega))
      (hv.of_le (by rw [hzv]; omega)) (hr.of_le (by omega))
    have hn := step_exec w x h1 (hp.of_le (by omega)) (hv.of_le (by omega))
      (hr.of_le (by omega)) (by omega)
    have hguard : (Cond.lt zero remain).Holds x := by simp [Cond.Holds, h0, hc]
    refine ⟨y, ?_, ?_, ?_⟩
    · rw [show 6 * (count + 1) + 2 = 4 + (6 * count + 2) + 2 by omega]
      exact .loop_iter hguard hn he
    · intro i hi
      cases i with
      | zero =>
        rw [Nat.add_zero, Nat.add_zero, hmem _ (Or.inl (by rw [hzp]; omega)), hm,
          Function.update_self]
      | succ i =>
        simpa only [hzp, hzv, Nat.add_assoc, Nat.add_comm 1 i] using
          hvals i (Nat.lt_of_succ_lt_succ hi)
    · intro a ha
      have heq : a ≠ x.regs ptr := by rcases ha with h | h <;> omega
      rw [hmem a (by rw [hzp]; exact ha.imp (by omega) (by omega)), hm,
        Function.update_of_ne heq]

private abbrev lo : Fin 5 ↪ Fin 10 := Fin.castAddEmb 5
private abbrev hi : Fin 5 ↪ Fin 10 := Fin.natAddEmb 5

/-- Write the two consecutive input-index ranges for a Batcher compare pair. -/
def code : Code .exact 10 := .seq (rangeCode.rename lo) (rangeCode.rename hi)

/-- Initialize the two read-index ranges from their record indices and width. -/
def initial {n : ℕ} (p : Fin n) (r base : ℕ) (mem : ℕ → ℕ) : Data 10 :=
  ⟨Fin.append (rangeInitial base (p.val * r) r mem).regs
    (rangeInitial (base + r) ((n + p.val) * r) r mem).regs, mem⟩

private theorem pairInput_val {n r : ℕ} (p : Fin n) (i : Fin (r + r)) :
    (pairInput p i).val =
      if i.val < r then p.val * r + i.val else (n + p.val) * r + (i.val - r) := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [pairInput, Fin.addCases_left, Fin.val_castAdd, finProdFinEquiv_apply_val,
      ite_eq_left j.isLt, Nat.mul_comm, Nat.add_comm]
  · have hj : ¬ r + j.val < r := by omega
    simp only [pairInput, Fin.addCases_right, Fin.val_natAdd, finProdFinEquiv_apply_val,
      ite_eq_right hj, Nat.add_sub_cancel_left, Nat.mul_comm, Nat.add_comm]

/-- The native feed tape is precisely the physical pairInput projection of the existing
Batcher layer. Addresses and emitted numbers are bounded by the two complete ranges. -/
theorem code_exec {n : ℕ} (w r base : ℕ) (p : Fin n) (mem : ℕ → ℕ)
    (haddr : Fits w (base + (r + r))) (hinput : Fits w ((n + n) * r)) :
    ∃ y, Exec w code (initial p r base mem) y (12 * r + 4) ∧
      (∀ i : Fin (r + r), y.mem (base + i.val) = (pairInput p i).val) ∧
      ∀ a, a < base ∨ base + (r + r) ≤ a → y.mem a = mem a := by
  let x := initial p r base mem
  let a := rangeInitial base (p.val * r) r mem
  let b := rangeInitial (base + r) ((n + p.val) * r) r mem
  have hlow : x.comap lo = a := by
    ext i : 2
    · exact Fin.append_left a.regs b.regs i
    · rfl
  have hhigh : x.comap hi = b := by
    ext i : 2
    · exact Fin.append_right a.regs b.regs i
    · rfl
  have haddr₁ : Fits w (base + r) := haddr.of_le (by omega)
  have haddr₂ : Fits w (base + r + r) := by simpa only [Nat.add_assoc] using haddr
  have hbound₁ : Fits w (p.val * r + r) := hinput.of_le (by
    rw [← Nat.succ_mul]
    apply Nat.mul_le_mul_right
    have := p.isLt
    omega)
  have hbound₂ : Fits w ((n + p.val) * r + r) := hinput.of_le (by
    rw [← Nat.succ_mul]
    apply Nat.mul_le_mul_right
    have := p.isLt
    omega)
  have hr : Fits w r := haddr.of_le (by omega)
  obtain ⟨u, hu, huv, hum⟩ := range_exec w r a rfl rfl rfl haddr₁ hbound₁ hr
  let m := u.extend lo x
  have hm : m.comap hi = rangeInitial (base + r) ((n + p.val) * r) r u.mem := by
    ext j : 2
    · have hj : 5 ≤ (hi j).val := Nat.le_add_right _ _
      exact (Data.extend_castLE_regs_of_le (hrs := by decide) u x (hi j) hj).trans
        (congrArg (fun y : Data 5 => y.regs j) hhigh)
    · rfl
  obtain ⟨v, hv, hvv, hvm⟩ := range_exec w r
    (rangeInitial (base + r) ((n + p.val) * r) r u.mem) rfl rfl rfl haddr₂ hbound₂ hr
  let y := v.extend hi m
  have hu' : Exec w (rangeCode.rename lo) x m (6 * r + 2) :=
    Exec.rename lo.injective (by rw [hlow]; exact hu)
  have hv' : Exec w (rangeCode.rename hi) m y (6 * r + 2) :=
    Exec.rename hi.injective (by rw [hm]; exact hv)
  refine ⟨y, ?_, ?_, ?_⟩
  · rw [show 12 * r + 4 = (6 * r + 2) + (6 * r + 2) by omega]
    exact hu'.seq hv'
  · intro i
    rw [pairInput_val p i]
    by_cases h : i.val < r
    · rw [ite_eq_left h]
      change v.mem (base + i.val) = _
      have hh := hvm (base + i.val) (Or.inl (by change base + i.val < base + r; omega))
      exact hh.trans (huv i.val h)
    · rw [ite_eq_right h]
      change v.mem (base + i.val) = _
      have he : base + i.val = (base + r) + (i.val - r) := by omega
      rw [he]
      exact hvv (i.val - r) (by have := i.isLt; omega)
  · intro q hq
    change v.mem q = mem q
    exact (hvm q (hq.imp (by change _ → q < base + r; omega)
      (by change _ → base + r + r ≤ q; omega))).trans (hum q (hq.imp_right
        (by change _ → base + r ≤ q; omega)))

end Cslib.WordRAM.RegisterTrace.Compiler.PairSweep.DescriptorRelocation.BatcherFeed
