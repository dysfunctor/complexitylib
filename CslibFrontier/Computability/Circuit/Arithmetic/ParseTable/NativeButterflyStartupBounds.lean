/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeAllocatedButterfly
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeSelectionSize
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeButterflyStartup
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeAllocatedShape
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeSelectionAllocator
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeOrderedAssembly

/-!
# Word capacity for physical butterfly startup

A single bound, linear in the number of root positions for fixed tables, covers the allocator,
the public input scalars, and every generated root register.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ButterflyRoot

open WordRAM Geometry ShrinkVertexStep PlacementTable NativeBlock BlockTables

variable {K D : Type} [Field K] [Fintype D] [DecidableEq D]

/-- The full input prefix, shape bounds and both dense root arrays occupy linear space. -/
theorem rootBase_le (T : BlockTables K D) (v : T.Valid) (i t : Params) (base suffix depth : ℕ) :
    let h := T.inputLanes suffix (depth + 1)
    let grid := (T.grid.resolution + 1) * (T.grid.resolution + 1)
    let shapes := inputEnd T i t base suffix (depth + 1) h
    rootBase h T.degree (shapes + grid) ≤
      base + (h * 2 ^ h) * (2 * selectionUnit T i t + grid + 2 * T.degree) := by
  intro h grid shapes
  have hp := Nat.zero_lt_two.trans_le (T.inputLanes_two_le v suffix (depth + 1) (by omega))
  have room := inputEnd_le T v i t base suffix (depth + 1) h hp
  have fixed := Nat.le_mul_of_pos_left grid (Nat.mul_pos hp (Nat.two_pow_pos h))
  calc
    _ ≤ ((base + (h * 2 ^ h) * (2 * selectionUnit T i t) + (h * 2 ^ h) * grid) +
        h * T.degree * 2 ^ h) + h * T.degree * 2 ^ h :=
      Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add room fixed) _) _
    _ = _ := by ring

/-- Largest literal in the fixed allocator and graph-parameter banks. -/
def fixedLiteral (T : BlockTables K D) (i t : Params) : ℕ :=
  max (Finset.univ.sup (Allocator.initial T i t 0 0 0 0 (fun _ => 0)).regs)
    (Finset.univ.sup (Startup.constants (T.degrees.headD T.port) 0))

/-- Word envelope including the last graph scratch address, fixed literals and the port width. -/
def startupBound (T : BlockTables K D) (i t : Params) (base h port : ℕ) : ℕ :=
  let grid := (T.grid.resolution + 1) * (T.grid.resolution + 1)
  let j := T.degrees.headD T.port
  base + (h * 2 ^ h) * (2 * selectionUnit T i t + grid + 7 * T.degree + 3) +
    (2 * T.degree + 1 + j) + 2 ^ tagBits T.degree + port + 2 + fixedLiteral T i t

omit [Field K] [DecidableEq D] in
/-- Startup needs one bit per lane, the binary length of the height, and a base/port term
independent of the height. -/
theorem startupBound_fits (T : BlockTables K D) (i t : Params) (base h port : ℕ) (pos : 0 < h) :
    Fits (h + (Nat.log 2 h + 1) + (Nat.log 2 (startupBound T i t base 1 port) + 1))
      (startupBound T i t base h port) := by
  let grid := (T.grid.resolution + 1) * (T.grid.resolution + 1)
  let slope := 2 * selectionUnit T i t + grid + 7 * T.degree + 3
  let offset := base + (2 * T.degree + 1 + T.degrees.headD T.port) + 2 ^ tagBits T.degree +
    port + 2 + fixedLiteral T i t
  have formula (n : ℕ) : startupBound T i t base n port = n * 2 ^ n * slope + offset := by
    simp only [startupBound, slope, grid, offset]
    ac_rfl
  let C := startupBound T i t base 1 port
  have sum : slope + offset ≤ C := by
    rw [show C = 1 * 2 ^ 1 * slope + offset from formula 1]
    omega
  have Vpos := Nat.mul_pos pos (Nat.two_pow_pos h)
  have le : startupBound T i t base h port ≤ h * 2 ^ h * C := by
    rw [formula]
    calc
      _ ≤ h * 2 ^ h * slope + h * 2 ^ h * offset :=
        Nat.add_le_add_left (Nat.le_mul_of_pos_left _ Vpos) _
      _ = _ := (Nat.mul_add ..).symm
      _ ≤ _ := Nat.mul_le_mul_left _ sum
  have hl := Nat.lt_pow_succ_log_self Nat.one_lt_two h
  have cl := Nat.lt_pow_succ_log_self Nat.one_lt_two C
  change _ < 2 ^ (h + (Nat.log 2 h + 1) + (Nat.log 2 C + 1))
  rw [pow_add, pow_add]
  apply le.trans_lt
  rw [Nat.mul_comm h]
  exact (Nat.mul_le_mul_right C (Nat.mul_le_mul_left _ hl.le)).trans_lt
    (Nat.mul_lt_mul_of_pos_left cl (Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _)))

theorem rootRegisterBound_le (T : BlockTables K D) (v : T.Valid) (i t : Params)
    (base suffix k port : ℕ) :
    let h := T.inputLanes suffix (k + 1)
    let j := T.degrees.headD T.port
    let shapes := inputEnd T i t base suffix (k + 1) h
    let wb := shapes + (T.grid.resolution + 1) * (T.grid.resolution + 1)
    Startup.registerBound h j port wb ≤ startupBound T i t base h port := by
  intro h j shapes wb
  let V := h * 2 ^ h
  let grid := (T.grid.resolution + 1) * (T.grid.resolution + 1)
  have root := rootBase_le T v i t base suffix k
  have hp := Nat.zero_lt_two.trans_le (T.inputLanes_two_le v suffix (k + 1) (by omega))
  have hV : h ≤ V := Nat.le_mul_of_pos_right h (Nat.two_pow_pos h)
  have lanes : 2 ^ h ≤ V := Nat.le_mul_of_pos_left _ hp
  have bd := Nat.mul_le_mul_right T.degree hV
  have extra : 5 * (h * T.degree) + h + h + 2 ^ h ≤ V * (5 * T.degree + 3) := by
    calc
      _ ≤ 5 * (V * T.degree) + V + V + V := by omega
      _ = _ := by ring
  have total := Nat.add_le_add root extra
  let fixed := 2 * T.degree + 1 + j + 2 ^ tagBits T.degree + port + 2
  change rootBase h T.degree wb + 5 * (h * T.degree) + h + h + 2 ^ h +
    (2 * T.degree + 1 + j) + 2 ^ tagBits T.degree + port + 2 ≤ _
  calc
    _ = (rootBase h T.degree wb + (5 * (h * T.degree) + h + h + 2 ^ h)) + fixed := by
      simp only [fixed, Nat.add_assoc]
    _ ≤ (base + V * (2 * selectionUnit T i t + grid + 2 * T.degree) +
      V * (5 * T.degree + 3)) + fixed := Nat.add_le_add_right total _
    _ ≤ startupBound T i t base h port := by
      unfold startupBound
      dsimp only [V, grid, fixed, j]
      rw [show 7 * T.degree = 2 * T.degree + 5 * T.degree by omega]
      simp only [Nat.mul_add, Nat.add_assoc]
      omega

private theorem bankBounds {w R S : ℕ} {x : Data R} {vals : Fin S → ℕ}
    (low : x.Bounded w) (high : ∀ a, Fits w (vals a)) :
    (NativeOrdered.banks x vals).Bounded w := by
  refine ⟨fun a => ?_, low.2⟩
  refine Fin.addCases (fun b => ?_) (fun b => ?_) a
  · simpa only [NativeOrdered.banks, Fin.append_left] using low.1 b
  · simpa only [NativeOrdered.banks, Fin.append_right] using high b

omit [Field K] [DecidableEq D] in
private theorem fixedAllocatorReg (T : BlockTables K D) (i t : Params) (base suffix depth : ℕ)
    (mem : ℕ → ℕ) (a : Fin 19) (h₁ : a ≠ 0) (h₂ : a ≠ 9) (h₃ : a ≠ 17) :
    (Allocator.initial T i t base suffix depth 0 mem).regs a =
      (Allocator.initial T i t 0 0 0 0 (fun _ => 0)).regs a := by
  simp only [Allocator.initial, Data.set, Function.update_of_ne h₃,
    Function.update_of_ne h₂, Function.update_of_ne h₁]

theorem startup_bounded (T : BlockTables K D) (v : T.Valid) (i t : Params)
    (base suffix k port : ℕ) (mem : ℕ → ℕ) {w : ℕ} :
    let depth := k + 1
    let h := T.inputLanes suffix depth
    Fits w (startupBound T i t base h port) → (∀ a, Fits w (mem a)) →
    (Startup.driverInitial T i t base suffix depth port mem).Bounded w := by
  intro depth h room fits
  let cap := startupBound T i t base h port
  have addrs : base ≤ cap := by
    dsimp only [cap, startupBound]
    generalize 2 ^ tagBits T.degree = tags
    omega
  have portLe : port ≤ cap := by
    dsimp only [cap, startupBound]
    generalize 2 ^ tagBits T.degree = tags
    omega
  have fixedLe : fixedLiteral T i t ≤ cap := by
    dsimp only [cap, startupBound]
    generalize 2 ^ tagBits T.degree = tags
    omega
  have hLe : h ≤ cap := by
    have hv := Nat.le_mul_of_pos_right h (Nat.two_pow_pos h)
    have u := Nat.le_mul_of_pos_right (h * 2 ^ h) (Nat.zero_lt_succ
      (2 * selectionUnit T i t + (T.grid.resolution + 1) * (T.grid.resolution + 1) +
        7 * T.degree + 2))
    apply hv.trans (u.trans ?_)
    change (h * 2 ^ h) * (2 * selectionUnit T i t +
      (T.grid.resolution + 1) * (T.grid.resolution + 1) + 7 * T.degree + 3) ≤ _
    dsimp only [cap, startupBound]
    generalize 2 ^ tagBits T.degree = tags
    omega
  have bits : 0 < laneBits T.port 0 T.degrees := by
    rw [degrees_cons v]
    simp only [laneBits]
    omega
  have height := T.inputLanes_eq suffix depth
  have depthLe := (Nat.le_mul_of_pos_right depth bits).trans
    ((Nat.le_add_right _ suffix).trans_eq height.symm)
  have suffixLe := (Nat.le_add_left suffix _).trans_eq height.symm
  have alloc : (Allocator.initial T i t base suffix depth 0 mem).Bounded w := by
    refine ⟨fun a => ?_, fits⟩
    by_cases atDepth : a = 0
    · subst a
      exact room.of_le (depthLe.trans hLe)
    by_cases atSuffix : a = 9
    · subst a
      exact room.of_le (suffixLe.trans hLe)
    by_cases atBase : a = 17
    · subst a
      exact room.of_le addrs
    rw [fixedAllocatorReg T i t base suffix depth mem a atDepth atSuffix atBase]
    have lit := Finset.le_sup (f := (Allocator.initial T i t 0 0 0 0 (fun _ => 0)).regs)
      (Finset.mem_univ a)
    have smaller : _ ≤ fixedLiteral T i t := lit.trans (Nat.le_max_left ..)
    exact room.of_le (smaller.trans fixedLe)
  have extras (a : Fin 8) : Fits w (Startup.constants (T.degrees.headD T.port) port a) := by
    have lit := Finset.le_sup (f := Startup.constants (T.degrees.headD T.port) 0)
      (Finset.mem_univ a)
    have smaller : _ ≤ fixedLiteral T i t := lit.trans (Nat.le_max_right ..)
    by_cases atPort : a = 7
    · subst a
      exact room.of_le portLe
    have eq : Startup.constants (T.degrees.headD T.port) port a =
        Startup.constants (T.degrees.headD T.port) 0 a := by
      simp only [Startup.constants, Function.update_of_ne atPort]
    rw [eq]
    exact room.of_le (smaller.trans fixedLe)
  have zero := room.of_le (Nat.zero_le _)
  exact bankBounds (bankBounds (bankBounds (bankBounds alloc (fun _ => zero)) extras)
    (fun _ => zero)) (fun _ => zero)

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ButterflyRoot
