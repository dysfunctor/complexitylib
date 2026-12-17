/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.PublicGraphSize
public import Cslib.Foundations.Data.Polynomial.Monotone
import CslibFrontier.Foundations.Data.Nat.Log
import all CslibFrontier.Computability.WordRAM.Trace.JobChunks

/-!
# Live-row polynomial bounds and neutral padding for the packed public graph

The shared instruction and memory sorts use logarithmic depth. Together with
the replicated local circuitry this bounds the actual trace gate count and
the checker and private processor allocation by the live row count times a
fixed local polynomial. Unused processor words can be pinned to blank private
chunks, which each contribute one to the complete signed product.
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.PublicCount

open Circuits Circuits.Boolean Jobs PublicWiring OutputBuses PublicControl
open PublicClock PublicBuses RowAdjacency EventOutput
open Turing.MultiTapeTM Turing.MultiTapeTM.Universal Polynomial

/-- Aggregate local dimensions and the logarithmic depths of the two shared sorting blocks. -/
def sizeWidth (r w k t instructions advice : ℕ) : ℕ :=
  let f := pcBits instructions
  let fetchDepth := Nat.clog 2 (t + 2 ^ f)
  let memoryDepth := Nat.clog 2 (advice + t)
  64 * (r + w + k + f + fetchDepth + memoryDepth + (encNat instructions).length + 1)

/-- The checked graph has a number of gates linear in the total live row count times a
fixed polynomial of word, local register and logarithmic sorting dimensions. -/
theorem exists_publicSize_poly (emit : EventOutput.Family) (addr : AddressFamily)
    (sel : SelectFamily) (cmp : RowAdjacency.Family) (family : PublicControl.Family)
    (alu : ExactArithmetic.Family) :
    ∃ P : Polynomial ℕ, ∀ {r : ℕ} (w : ℕ) (p : List (Instruction .exact r)) (t : ℕ)
      (s : Registers r) (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w))),
      let k := busWidth r w s.pc t
      let rows := t + p.length + advice.length + 1
      (graphCircuit emit addr sel cmp family alu w p t s advice).size ≤
        rows * P.eval (sizeWidth r w k t p.length advice.length) := by
  obtain ⟨A, B, hAB⟩ := exists_graphCircuit_size_le emit addr sel cmp family alu
  refine ⟨C 137 + C 100 * X ^ 3 + C 16 * X + addr.bound + family.bound + alu.bound + X * A + B,
    fun {r} w p t s advice => ?_⟩
  let k := busWidth r w s.pc t
  let f := pcBits p.length
  let e := Nat.clog 2 (t + 2 ^ f)
  let d := Nat.clog 2 (advice.length + t)
  let rows := t + p.length + advice.length + 1
  let z := sizeWidth r w k t p.length advice.length
  have heq : z = 64 * (r + w + k + f + e + d + (encNat p.length).length + 1) := rfl
  have hrows : t ≤ rows := by dsimp only [rows]; omega
  have hpos : 1 ≤ rows := by dsimp only [rows]; omega
  have hfrows : t + 2 ^ f ≤ 2 * rows := by
    have h := (pc_table_bounds p.length).2
    change 2 ^ f ≤ 2 * (p.length + 1) at h
    dsimp only [rows]
    omega
  have hdrows : 2 ^ d ≤ 2 * rows := by
    by_cases h : advice.length + t = 0
    · simp only [d, h, Nat.clog_zero_right, pow_zero]
      omega
    · have h' := Nat.pow_clog_le_mul (by decide : 1 < 2) h
      change 2 ^ d ≤ 2 * (advice.length + t) at h'
      dsimp only [rows]
      omega
  have hfetch :
      t * 125 + 48 * (t + 2 ^ f) * (e + 1) ^ 2 * (f + (5 + (w + (w + w))) + 1) ≤
        rows * (125 + 96 * z ^ 3) := by
    have he : (e + 1) ^ 2 ≤ z ^ 2 := Nat.pow_le_pow_left (by omega) _
    have hf : f + (5 + (w + (w + w))) + 1 ≤ z := by omega
    calc
      _ ≤ rows * 125 + 48 * (2 * rows) * z ^ 2 * z :=
        Nat.add_le_add (Nat.mul_le_mul_right _ hrows)
          (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 48 hfrows) he) hf)
      _ = _ := by ring
  have hrow :
      t * (addr.bound.eval (2 * (encNat p.length).length + 1 + k) +
        family.bound.eval (2 * r + 1 + w) + alu.bound.eval (2 * r + 1 + w) +
        (2 + (r + 2) * A.eval (2 * r + 1 + k) + B.eval (2 * w + 1 + k))) ≤
        rows * (addr.bound.eval z + family.bound.eval z + alu.bound.eval z +
          (2 + z * A.eval z + B.eval z)) := by
    apply Nat.mul_le_mul hrows
    have hAddr := addr.bound.monotone_eval (a := 2 * (encNat p.length).length + 1 + k)
      (b := z) (by omega)
    have hFamily := family.bound.monotone_eval (a := 2 * r + 1 + w) (b := z) (by omega)
    have hAlu := alu.bound.monotone_eval (a := 2 * r + 1 + w) (b := z) (by omega)
    have hA := A.monotone_eval (a := 2 * r + 1 + k) (b := z) (by omega)
    have hB := B.monotone_eval (a := 2 * w + 1 + k) (b := z) (by omega)
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hAddr hFamily) hAlu)
      (Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul (by omega) hA) 2) hB)
  let M := (Probe.traceCheck d (w + 1) w).size
  have hmem : M ≤ rows * (4 * z ^ 3 + 16 * z + 8) := by
    have h := Probe.eight_mul_size_traceCheck_le d (w + 1) w
    dsimp only at h
    have hfac₁ : d ≤ z := by omega
    have hfac₂ : d + 1 ≤ z := by omega
    have hfac₃ : 6 * (w + 1 + d) + 6 * (w + 1 + d + (w + 1 + (w + w) + 1)) + 2 ≤ z :=
      by omega
    have hfac₄ : 12 * (w + 1 + w) + 10 ≤ z := by omega
    calc
      M ≤ 8 * M := by omega
      _ ≤ _ := h
      _ ≤ 2 * (z * z * (2 * rows) * z) + 8 * (2 * rows * z) + rows * 8 := by
        exact Nat.add_le_add
          (Nat.add_le_add
            (Nat.mul_le_mul_left 2 (Nat.mul_le_mul
              (Nat.mul_le_mul (Nat.mul_le_mul hfac₁ hfac₂) hdrows) hfac₃))
            (Nat.mul_le_mul_left 8 (Nat.mul_le_mul hdrows hfac₄)))
          (Nat.mul_le_mul_right 8 hpos)
      _ = _ := by ring
  have h := hAB w p t s advice
  change (graphCircuit emit addr sel cmp family alu w p t s advice).size ≤
    t * 125 + 48 * (t + 2 ^ f) * (e + 1) ^ 2 * (f + (5 + (w + (w + w))) + 1) +
      t * (addr.bound.eval (2 * (encNat p.length).length + 1 + k) +
        family.bound.eval (2 * r + 1 + w) + alu.bound.eval (2 * r + 1 + w) +
        (2 + (r + 2) * A.eval (2 * r + 1 + k) + B.eval (2 * w + 1 + k))) + M + 2 at h
  refine h.trans ((Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hfetch hrow) hmem)
    (Nat.mul_le_mul_right 2 hpos)).trans_eq ?_)
  change _ = rows * (C 137 + C 100 * X ^ 3 + C 16 * X + addr.bound + family.bound +
    alu.bound + X * A + B).eval z
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X]
  ring

end Cslib.WordRAM.RegisterTrace.Compiler.PublicCount
