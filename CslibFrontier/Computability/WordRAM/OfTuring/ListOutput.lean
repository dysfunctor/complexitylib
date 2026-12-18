/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.OfTuring
public import CslibFrontier.Computability.WordRAM.ListOutput
public import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds

import CslibFrontier.Computability.WordRAM.OfTuring.Space
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import CslibFrontier.Tactic.FinIndex
import CslibFrontier.Tactic.Fits
import CslibFrontier.Tactic.StrideOmega
import CslibFrontier.Tactic.WramOmega

/-!
# List-valued outputs for space-bounded Turing machine simulation on the word RAM

`Cslib.WordRAM.OfTuring.executes_simProgram_of_runsInSpace` in
`CslibFrontier.Computability.WordRAM.OfTuring.Space` simulates a space-bounded binary multi-tape
Turing machine over `Basis.additive`, but accumulates the output tape into a single register
`rVal`, requiring the output bit length to be strictly smaller than the word size `w`. When the
word size is logarithmic in the input length (`w = Θ(log n)`), any super-logarithmic output
(such as an `n`-bit integer) overflows a single register.

This module replaces the scalar output accumulator with a length-prefixed bit array written into
memory past all visited work-tape cells, keeping every operation inside `Basis.additive`:

* Given polynomial space parameters `(D, e)` with `s ≤ D * (n + 1) ^ e`, every work-tape cell
  visited during an `s`-space run has address strictly below
  `outBase k D e n = n + 1 + 2 * k * (D * (n + 1) ^ e + 1)`.
* A pure `Basis.additive` counting-loop routine computes `outBase k D e n` from `rEnd = n + 1`
  using only addition and `<`-comparisons (`ExecWithin.loop_count`), in
  `O(e * (n + 1) + D + k)` instructions.
* `simListProgram` reuses `Cslib.WordRAM.OfTuring.setupCode`,
  `Cslib.WordRAM.OfTuring.actionCodeWith`, and `Cslib.WordRAM.OfTuring.stepCodeWith`, streaming
  each emitted output bit into memory starting at `outBase k D e n + 1` and writing the final
  output length into `mem (outBase k D e n)` before halting with `outBase k D e n`.

## Main definitions

* `Cslib.WordRAM.OfTuring.listRegs`: register count `15 + 2 * k` of the list-output simulator.
* `Cslib.WordRAM.OfTuring.outBase`: memory base address for the length-prefixed output slice,
  strictly above all work-tape cells visited within space `D * (n + 1) ^ e`.
* `Cslib.WordRAM.OfTuring.setupCost`: upper bound on instructions for computing `outBase` and
  initializing the output pointer.
* `Cslib.WordRAM.OfTuring.simListProgram`: the list-output word-RAM simulator over
  `Basis.additive`.

## Main results

* `Cslib.WordRAM.OfTuring.executesList_simListProgram_of_runsInSpace`: simulates any halting
  `s`-space run (`s ≤ D * (n + 1) ^ e`) within `setupCost k D e n + simTime k m t + 2`
  instructions whenever words hold `outBase k D e n + output.length + m + 2`, returning the
  output bits as a length-prefixed array.
* `Cslib.WordRAM.computesListInTime_of_computableInTimeAndSpace`: lifts any multi-tape Turing
  machine with polynomial workspace and polynomial output length to a single fixed
  `Program .additive r` satisfying `Program.ComputesListInTime` at logarithmic word width with
  linear-in-input-length setup overhead `C * T a + C * |encIn a| + C`.
* `Cslib.WordRAM.computesListInTime_of_computableInO_polySpace`: lifts any `ComputableInOWithOutput`
  certificate with polynomial workspace to a single fixed `Program .additive r` satisfying
  `Program.ComputesListInTime` at logarithmic word width with linear-in-input-length setup
  overhead `C * T a + C * |encIn a| + C`.
-/

public section

namespace Cslib.WordRAM.OfTuring

open Turing

variable {k m : ℕ} {Q : Type}

/-! ## Layout and register bank -/

/-- The number of registers of the list-output simulator for a machine with `k` work tapes. -/
abbrev listRegs (k : ℕ) : ℕ := 15 + 2 * k

/-- Memory base address of the length-prefixed output array on an input of length `n`, strictly
above every work-tape cell within distance `D * (n + 1) ^ e` of the origin. -/
@[expose, wram_arith]
def outBase (k D e n : ℕ) : ℕ := n + 1 + 2 * k * (D * (n + 1) ^ e + 1)

/-- Upper bound on the setup instructions computing `outBase k D e n` and initializing the output
pointer. -/
@[expose, wram_arith]
def setupCost (k D e n : ℕ) : ℕ := e * (4 * (n + 1) + 5) + D + 2 * k + 6

private abbrev listEmb (k : ℕ) (i : Fin (regs k)) : Fin (listRegs k) :=
  ⟨i.val, by have hi := i.isLt; unfold regs listRegs at *; omega⟩

private abbrev rPowAcc : Fin (listRegs k) := ⟨12 + 2 * k, by unfold listRegs; omega⟩

private abbrev rPowNext : Fin (listRegs k) := ⟨13 + 2 * k, by unfold listRegs; omega⟩

private abbrev rPowCnt : Fin (listRegs k) := ⟨14 + 2 * k, by unfold listRegs; omega⟩

private abbrev listSkip : Code .additive (listRegs k) :=
  .op (.copy (listEmb k rZero) (listEmb k rZero))

private abbrev listAddC (d i j : Fin (listRegs k)) : Code .additive (listRegs k) :=
  .op (Op.addAdditive d i j)

private abbrev listSubC (d i j : Fin (listRegs k)) : Code .additive (listRegs k) :=
  .op (.alu ⟨.bin .sub, by decide⟩ d ![i, j])

private abbrev listConstC (d : Fin (listRegs k)) (v : ℕ) : Code .additive (listRegs k) :=
  .op (.const d v)

/-! ## Pure-additive computation of `outBase` -/

private def repeatAdd (dst src : Fin (listRegs k)) : ℕ → Code .additive (listRegs k)
  | 0 => listSkip
  | c + 1 => .seq (listAddC dst dst src) (repeatAdd dst src c)

private def mulEndStep (k : ℕ) : Code .additive (listRegs k) :=
  .seq (listConstC rPowNext 0) <|
  .seq (listConstC rPowCnt 0) <|
  .seq (.loop (.lt rPowCnt (listEmb k rEnd))
    (.seq (listAddC rPowNext rPowNext rPowAcc)
      (listAddC rPowCnt rPowCnt (listEmb k rOne))))
  (.op (.copy rPowAcc rPowNext))

private def powEndCode (k : ℕ) : ℕ → Code .additive (listRegs k)
  | 0 => listConstC rPowAcc 1
  | e + 1 => .seq (powEndCode k e) (mulEndStep k)

private def polyPowCode (k D e : ℕ) : Code .additive (listRegs k) :=
  if k = 0 then
    .op (.copy (listEmb k rVal) (listEmb k rEnd))
  else if D = 0 then
    .op (.copy (listEmb k rVal) (listEmb k rLim))
  else
    .seq (powEndCode k e) <|
    .seq (listConstC rPowNext 1) <|
    .seq (repeatAdd rPowNext rPowAcc D) <|
    .seq (.op (.copy (listEmb k rVal) (listEmb k rEnd)))
    (repeatAdd (listEmb k rVal) rPowNext (2 * k))

/-! ## List-output step and simulator -/

private def listOutCode : Option Bool → Code .additive (regs k)
  | none => skip
  | some b => .seq (addC rPow rPow rOne) (.op (.store rPow (if b then rOne else rZero)))

private def listActionCode (equiv : Q ≃ Fin m) (act : Action k Bool Q) : Code .additive (regs k) :=
  actionCodeWith listOutCode equiv act

private def listStepCode (δ : Q → Option Bool → (Fin k → Option Bool) → Action k Bool Q)
    (equiv : Q ≃ Fin m) : Code .additive (regs k) :=
  stepCodeWith (listActionCode equiv) δ equiv

private def simListCode (D e : ℕ) (δ : Q → Option Bool → (Fin k → Option Bool) → Action k Bool Q)
    (q₀ : Q) (equiv : Q ≃ Fin m) : Code .additive (listRegs k) :=
  .seq ((setupCode q₀ equiv).rename (listEmb k)) <|
  .seq (polyPowCode k D e) <|
  .seq (.op (.copy (listEmb k rPow) (listEmb k rVal))) <|
  .seq ((Code.loop (.lt rState rStates) (listStepCode δ equiv)).rename (listEmb k)) <|
  .seq (listSubC (listEmb k rTmp) (listEmb k rPow) (listEmb k rVal))
  (.op (.store (listEmb k rVal) (listEmb k rTmp)))

/-- The list-output simulator as a flat program over `Basis.additive`, halting with the base
address `outBase k D e n` of the length-prefixed output bit list. -/
def simListProgram (D e : ℕ) (δ : Q → Option Bool → (Fin k → Option Bool) → Action k Bool Q)
    (q₀ : Q) (equiv : Q ≃ Fin m) : Program .additive (listRegs k) :=
  (simListCode D e δ q₀ equiv).program (listEmb k rVal)

/-! ## Private helper lemmas for `polyPowCode` -/

private theorem listEmb_injective (k : ℕ) : Function.Injective (listEmb k) :=
  fun _ _ h => Fin.ext (congrArg (Fin.val (n := listRegs k)) h)

private theorem listEmb_ne_rPowAcc (i : Fin (regs k)) : listEmb k i ≠ rPowAcc := by
  have hi := i.isLt; unfold regs at hi
  exact Fin.ne_of_val_ne (by dsimp only [listEmb, rPowAcc]; omega)

private theorem listEmb_ne_rPowNext (i : Fin (regs k)) : listEmb k i ≠ rPowNext := by
  have hi := i.isLt; unfold regs at hi
  exact Fin.ne_of_val_ne (by dsimp only [listEmb, rPowNext]; omega)

private theorem listEmb_ne_rPowCnt (i : Fin (regs k)) : listEmb k i ≠ rPowCnt := by
  have hi := i.isLt; unfold regs at hi
  exact Fin.ne_of_val_ne (by dsimp only [listEmb, rPowCnt]; omega)

private theorem rPowAcc_ne_rPowNext : (rPowAcc (k := k)) ≠ rPowNext :=
  Fin.ne_of_val_ne (by dsimp only [rPowAcc, rPowNext]; omega)

private theorem repeatAdd_spec {w : ℕ} {dst src : Fin (listRegs k)} (hne : dst ≠ src) :
    ∀ (c : ℕ) {x : Data (listRegs k)},
      Fits w (x.regs dst + c * x.regs src) →
      ExecWithin w (repeatAdd dst src c) x (x.set dst (x.regs dst + c * x.regs src)) (c + 1)
  | 0, x, _ => by
    have hx : x.set dst (x.regs dst + 0 * x.regs src) = x := by
      simp only [Nat.zero_mul, Nat.add_zero, Data.set, Function.update_eq_self]
    rw [hx]
    exact ExecWithin.copy_self
  | c + 1, x, hfit => by
    have hstep : Fits w (x.regs dst + x.regs src) := by
      have : x.regs src ≤ (c + 1) * x.regs src := Nat.le_mul_of_pos_left _ (Nat.succ_pos c)
      fits
    have h1 : ExecWithin w (listAddC dst dst src) x (x.set dst (x.regs dst + x.regs src)) 1 :=
      ExecWithin.alu rfl hstep
    set x₁ := x.set dst (x.regs dst + x.regs src)
    have hval : x₁.regs dst + c * x₁.regs src = x.regs dst + (c + 1) * x.regs src := by
      have := hne.symm
      wram_simp [x₁, Nat.succ_mul]
      omega
    have h2 := repeatAdd_spec hne c (x := x₁) (hval ▸ hfit)
    have hset : x₁.set dst (x₁.regs dst + c * x₁.regs src) =
        x.set dst (x.regs dst + (c + 1) * x.regs src) := by
      rw [hval]
      ext j
      · simp only [x₁, Data.set_regs, Function.update_idem]
      · rfl
    exact (h1.seq (hset ▸ h2)).mono (by omega)

private structure MulLoopInv (M : ℕ) (x : Data (listRegs k)) (j : ℕ) (y : Data (listRegs k)) :
    Prop where
  next : y.regs rPowNext = j * M
  acc : y.regs rPowAcc = M
  regsEq : ∀ i : Fin (regs k), y.regs (listEmb k i) = x.regs (listEmb k i)
  memEq : y.mem = x.mem

private theorem mulEndStep_spec {w n M : ℕ} {x : Data (listRegs k)}
    (hone : x.regs (listEmb k rOne) = 1) (hend : x.regs (listEmb k rEnd) = n + 1)
    (hacc : x.regs rPowAcc = M) (hfit : Fits w (M * (n + 1))) (hfitN : Fits w (n + 1)) :
    ∃ y, ExecWithin w (mulEndStep k) x y (4 * (n + 1) + 5) ∧
      y.regs rPowAcc = M * (n + 1) ∧
      (∀ i : Fin (regs k), y.regs (listEmb k i) = x.regs (listEmb k i)) ∧
      y.mem = x.mem := by
  have hnc := listEmb_ne_rPowCnt (k := k)
  have hnn := listEmb_ne_rPowNext (k := k)
  have hna := listEmb_ne_rPowAcc (k := k)
  refine WP.exists_execWithin ?_
  wram_exec [mulEndStep, show Fits w 0 by fits]
  refine WP.name fun x₂ hx₂ => ?_
  obtain ⟨y₁, hloop, hPy₁, _⟩ := ExecWithin.loop_count (B := .additive) (w := w)
    (index := rPowCnt) (limit := listEmb k rEnd) (N := n + 1) (T := 2) (x := x₂)
    (body := .seq (listAddC rPowNext rPowNext rPowAcc)
      (listAddC rPowCnt rPowCnt (listEmb k rOne)))
    (MulLoopInv M x)
    (fun _ hy => (hy.regsEq rEnd).trans hend)
    (fun y hy hlt => by
      have hfit1 : Fits w (y.regs rPowCnt * M + M) := by
        fits [show y.regs rPowCnt * M + M ≤ M * (n + 1) by rw [Nat.mul_comm M]; stride_omega]
      refine WP.exists_execWithin ?_
      wram_exec [hy.next, hy.acc, (hy.regsEq rOne).trans hone, hfit1,
        show Fits w (y.regs rPowCnt + 1) by fits]
      exact ⟨⟨by wram_simp [Nat.succ_mul], by wram_simp [hy.acc],
        fun i => by wram_simp [hy.regsEq], hy.memEq⟩, by wram_simp⟩)
    (by rw [hx₂]; wram_simp)
    (by rw [hx₂]; exact ⟨by wram_simp [Nat.zero_mul], by wram_simp [hacc],
      fun i => by wram_simp, rfl⟩)
  refine WP.of_execWithin hloop ?_
  wram_exec [hPy₁.next]
  exact ⟨by wram_simp [Nat.mul_comm], fun i => by wram_simp [hPy₁.regsEq], hPy₁.memEq⟩

private theorem powEndCode_spec {w n : ℕ} :
    ∀ (e : ℕ) {x : Data (listRegs k)},
      x.regs (listEmb k rOne) = 1 → x.regs (listEmb k rEnd) = n + 1 →
      Fits w ((n + 1) ^ e) →
      ∃ y, ExecWithin w (powEndCode k e) x y (e * (4 * (n + 1) + 5) + 1) ∧
        y.regs rPowAcc = (n + 1) ^ e ∧
        (∀ i : Fin (regs k), y.regs (listEmb k i) = x.regs (listEmb k i)) ∧
        y.mem = x.mem
  | 0, x, _, _, hfit =>
    ⟨x.set rPowAcc 1, (ExecWithin.const (by simpa only [pow_zero] using hfit)).mono (by omega),
      by wram_simp [pow_zero],
      fun i => Data.set_regs_of_ne (listEmb_ne_rPowAcc i) 1, rfl⟩
  | e + 1, x, hone, hend, hfit => by
    have hle_e : (n + 1) ^ e ≤ (n + 1) ^ (e + 1) :=
      pow_succ (n + 1) e ▸ Nat.le_mul_of_pos_right _ (Nat.succ_pos n)
    have hle_n : n + 1 ≤ (n + 1) ^ (e + 1) :=
      pow_succ (n + 1) e ▸ Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ _ (Nat.succ_pos n))
    obtain ⟨y₁, h1, hacc₁, hreg₁, hmem₁⟩ := powEndCode_spec (w := w) e hone hend (by fits [hle_e])
    obtain ⟨y, h2, hacc₂, hreg₂, hmem₂⟩ := mulEndStep_spec
      (hone := (hreg₁ rOne).trans hone) (hend := (hreg₁ rEnd).trans hend) (hacc := hacc₁)
      (hfit := by rwa [← pow_succ]) (hfitN := by fits [hle_n])
    exact ⟨y, (h1.seq h2).mono (by rw [Nat.succ_mul e]; omega), by rw [hacc₂, ← pow_succ],
      fun i => (hreg₂ i).trans (hreg₁ i), hmem₂.trans hmem₁⟩

private theorem polyPowCode_spec {w D e n : ℕ} {x : Data (listRegs k)}
    (hone : x.regs (listEmb k rOne) = 1) (hend : x.regs (listEmb k rEnd) = n + 1)
    (hlim : x.regs (listEmb k rLim) = n + 1 + 2 * k)
    (hfit : Fits w (outBase k D e n)) :
    ∃ y, ExecWithin w (polyPowCode k D e) x y (e * (4 * (n + 1) + 5) + D + 2 * k + 5) ∧
      y.regs (listEmb k rVal) = outBase k D e n ∧
      (∀ i : Fin (regs k), i ≠ rVal → y.regs (listEmb k i) = x.regs (listEmb k i)) ∧
      y.mem = x.mem := by
  unfold polyPowCode
  split_ifs with hk hD
  · subst hk
    exact ⟨_, ExecWithin.copy.mono (by omega),
      by wram_simp [hend, outBase, Nat.zero_mul, Nat.add_zero],
      fun i hi => Data.set_regs_of_ne ((listEmb_injective 0).ne hi) _, rfl⟩
  · subst hD
    exact ⟨_, ExecWithin.copy.mono (by omega),
      by wram_simp [hlim, outBase, Nat.zero_mul, Nat.zero_add, Nat.mul_one],
      fun i hi => Data.set_regs_of_ne ((listEmb_injective k).ne hi) _, rfl⟩
  · have hD1_le : D * (n + 1) ^ e + 1 ≤ outBase k D e n := by
      unfold outBase
      stride_omega
    have hpow_le : (n + 1) ^ e ≤ D * (n + 1) ^ e := Nat.le_mul_of_pos_left _ (by omega)
    have hneN := listEmb_ne_rPowNext (k := k)
    have hinj := listEmb_injective k
    refine WP.exists_execWithin ?_
    wram_call (powEndCode_spec (w := w) e hone hend (by fits [hD1_le, hpow_le]))
      with y₁ ⟨hacc₁, hreg₁, hmem₁⟩
    wram_exec [show Fits w 1 by fits [hD1_le]]
    wram_call (repeatAdd_spec (rPowAcc_ne_rPowNext (k := k)).symm D) [hacc₁, hD1_le]
    wram_exec [hacc₁, hreg₁ rEnd, hend]
    wram_call (repeatAdd_spec (hneN rVal) (2 * k)) [hacc₁, Nat.add_comm 1, hfit]
    exact ⟨by omega, by wram_simp [hacc₁, outBase, Nat.add_comm 1],
      fun i hi => by wram_simp [hreg₁ i], hmem₁⟩

/-! ## Bounded-tape list-output simulation invariant -/

/-- The simulator state `x` represents configuration `c` with output slice rooted at address `v`,
keeping work-tape cells below `v` via `TapesRelOn inp.length (· < v)`. -/
private structure ListSim (equiv : Q ≃ Fin m) (v : ℕ) {inp : List Bool} (x : Data (regs k))
    (c : Cfg k Bool Q inp) : Prop where
  consts : Consts inp.length m x
  state : x.regs rState = stateCode equiv c.state
  head : x.regs rHead = c.inputPos
  outBaseReg : x.regs rVal = v
  outPtrReg : x.regs rPow = v + c.output.length
  tapes : TapesRelOn inp.length (· < v) x c.workTapes c.workTapePos
  input : ∀ j (h : j < inp.length), x.mem (j + 1) = inp[j].toNat
  output : Block.HoldsList (v + 1) (c.output.map Bool.toNat) x.mem

private theorem ListSim.set_scratch {equiv : Q ≃ Fin m} {v : ℕ} {inp : List Bool}
    {x : Data (regs k)} {c : Cfg k Bool Q inp} (h : ListSim equiv v x c)
    {d : Fin (regs k)} (hd : d = rTmp ∨ d = rCur) (u : ℕ) :
    ListSim equiv v (x.set d u) c := by
  rcases hd with rfl | rfl <;>
  exact { consts := h.consts.of_eq fun d _ _ _ h₁ h₂ _ _ => by wram_simp
          state := by wram_simp; exact h.state
          head := by wram_simp; exact h.head
          outBaseReg := by wram_simp; exact h.outBaseReg
          outPtrReg := by wram_simp; exact h.outPtrReg
          tapes := h.tapes.set (by simp) u
          input := h.input
          output := h.output }

/-! ## Private specs for the list-output step -/

private theorem listOutCode_spec {w n v : ℕ} {x : Data (regs k)} (hc : Consts n m x)
    {l : List Bool} (hptr : x.regs rPow = v + l.length)
    (hout : Block.HoldsList (v + 1) (l.map Bool.toNat) x.mem)
    (o : Option Bool) (hfit : Fits w (v + (l ++ o.toList).length)) :
    ∃ y, ExecWithin w (listOutCode o) x y 2 ∧
      y.regs rPow = v + (l ++ o.toList).length ∧
      Block.HoldsList (v + 1) ((l ++ o.toList).map Bool.toNat) y.mem ∧
      (∀ r, r ≠ rPow → y.regs r = x.regs r) ∧
      (∀ a, a < v → y.mem a = x.mem a) := by
  rcases o with _ | b
  · refine ⟨x, ExecWithin.copy_self.mono (by omega), ?_, ?_, fun _ _ => rfl, fun _ _ => rfl⟩
    · simpa only [Option.toList_none, List.append_nil] using hptr
    · simpa only [Option.toList_none, List.append_nil] using hout
  · simp only [Option.toList_some, List.length_append, List.length_singleton] at hfit ⊢
    have hfit' : Fits w (v + l.length + 1) := by fits
    have hval : x.regs (if b then rOne else rZero) = b.toNat := by
      cases b
      · exact hc.zero
      · exact hc.one
    have hne : (if b then rOne (k := k) else rZero) ≠ rPow := by
      cases b <;> fin_index
    refine WP.exists_execWithin ?_
    wram_exec [listOutCode, hptr, hc.one, hfit', hne, hval]
    refine ⟨by wram_simp [Nat.add_assoc], ?_, fun r hr => by wram_simp, fun a ha => by wram_simp⟩
    simpa only [Data.write_mem, Data.set_mem, List.map_append, List.map_singleton,
      List.length_map, Nat.add_right_comm v 1 l.length] using hout.append_one b.toNat

private theorem listActionCode_spec {w v : ℕ} {equiv : Q ≃ Fin m} (act : Action k Bool Q)
    {inp : List Bool} {c : Cfg k Bool Q inp} {x : Data (regs k)} (hx : ListSim equiv v x c)
    (hcur : ∀ i, tapeAddr k inp.length i (c.workTapePos i) < v)
    (hfit : ∀ i, Fits w (tapeAddr k inp.length i ((act.apply c).workTapePos i)))
    (hbound : inp.length + 2 * k + m + 2 < 2 ^ w)
    (hv : inp.length < v)
    (hout : Fits w (v + (act.apply c).output.length)) :
    ∃ y, ExecWithin w (listActionCode equiv act) x y (8 * k + 7) ∧
      ListSim equiv v y (act.apply c) := by
  obtain ⟨y, hy, hc, hst, hh, hT, hin, hval, hpow, hout_y⟩ :=
    actionCodeWith_spec (e := equiv) (guard := (· < v)) (outC := listOutCode)
      (outInv := fun z => z.regs rVal = v ∧ z.regs rPow = v + (act.apply c).output.length ∧
        Block.HoldsList (v + 1) ((act.apply c).output.map Bool.toNat) z.mem)
      act hx.tapes hx.consts hx.head hx.input hfit hbound
      (fun y₂ hc₂ hval₂ hpow₂ hmem₂ => by
        have hout₂ := hx.output.frame fun a ha _ =>
          hmem₂ a fun j => by have := hcur j; omega
        obtain ⟨y₃, h₃, hp₃, hout₃, hr₃, hm₃⟩ := listOutCode_spec (w := w) (v := v) hc₂
          (l := c.output) (hpow₂.trans hx.outPtrReg) hout₂ act.output hout
        refine ⟨y₃, h₃, fun r _ hp => hr₃ r hp,
          fun a ha => hm₃ a (by rcases ha with h | h <;> omega), ?_, ?_, ?_⟩
        · wram_simp
          rw [hr₃ rVal (by fin_index), hval₂]
          exact hx.outBaseReg
        · wram_simp
          exact hp₃
        · exact hout₃)
  exact ⟨y, hy, ⟨hc, hst, hh, hval, hpow, hT, hin, hout_y⟩⟩

private theorem listStepCode_spec {w v : ℕ} {equiv : Q ≃ Fin m}
    (δ : Q → Option Bool → (Fin k → Option Bool) → Action k Bool Q)
    {inp : List Bool} {c : Cfg k Bool Q inp} {q : Q} (hq : c.state = some q)
    {x : Data (regs k)} (hx : ListSim equiv v x c)
    (hcur : ∀ i, tapeAddr k inp.length i (c.workTapePos i) < v)
    (hfit : ∀ i, Fits w (tapeAddr k inp.length i
      (((δ q c.inputSymbol c.workTapeSymbols).apply c).workTapePos i)))
    (hbound : inp.length + 2 * k + m + 2 < 2 ^ w)
    (hv : inp.length < v)
    (hout : Fits w (v + ((δ q c.inputSymbol c.workTapeSymbols).apply c).output.length)) :
    ∃ y, ExecWithin w (listStepCode δ equiv) x y (stepCost k m) ∧
      ListSim equiv v y ((δ q c.inputSymbol c.workTapeSymbols).apply c) :=
  stepCodeWith_spec (actCode := listActionCode equiv) (inv := fun y => ListSim equiv v y c)
    (post := fun y => ListSim equiv v y ((δ q c.inputSymbol c.workTapeSymbols).apply c))
    δ hq hx (fun _ hy => hy.state) (fun _ hy => hy.head) (fun _ hy => hy.consts.zero)
    (fun _ hy => hy.consts.one) (fun _ hy => hy.consts.fin) (fun _ hy => hy.input)
    (fun _ hy i => by rw [hy.tapes.adr, hy.tapes.tape _ _ (hcur i)]; rfl)
    (fun _ u hy => hy.set_scratch (Or.inl rfl) u) (fun _ u hy => hy.set_scratch (Or.inr rfl) u)
    (by omega) (fun _ hy => listActionCode_spec _ hy hcur hfit hbound hv hout)

/-! ## Headline execution theorem -/

/-- **List-output simulation of space-bounded Turing machines.** If a binary multi-tape Turing
machine halts on `inp` within `t` steps and visits at most `s ≤ D * (inp.length + 1) ^ e` work
cells, then `simListProgram D e δ tm.q₀ equiv` simulates it over `Basis.additive` within
`setupCost k D e inp.length + simTime k m t + 2` instructions at every word size `w` with
`outBase k D e inp.length + output.length + m + 2 < 2 ^ w`, returning the output tape as a
length-prefixed bit list in memory. -/
theorem executesList_simListProgram_of_runsInSpace {tm : MultiTapeTM k Bool Q} {inp : List Bool}
    {δ : Q → Option Bool → (Fin k → Option Bool) → Action k Bool Q}
    (hδ : ∀ q a s, tm.tr q a s = δ q a s) (equiv : Q ≃ Fin m) {D e t s : ℕ}
    (ht : (tm.runFrom (tm.initCfg inp) t).state = none) (hs : tm.RunsInSpace inp s)
    (hsD : s ≤ D * (inp.length + 1) ^ e) {w : ℕ}
    (hw : outBase k D e inp.length + (tm.runFrom (tm.initCfg inp) t).output.length +
      m + 2 < 2 ^ w) :
    ∃ steps ≤ setupCost k D e inp.length + simTime k m t + 2,
      ExecutesList w (simListProgram D e δ tm.q₀ equiv) (.init (inp.map Bool.toNat))
        ((tm.runFrom (tm.initCfg inp) t).output.map Bool.toNat) steps := by
  obtain ⟨t₀, ht₀, hhalts⟩ := MultiTapeTM.exists_haltsAt ht
  set n := inp.length
  set v := outBase k D e n
  have hbound : n + 2 * k + m + 2 < 2 ^ w := by
    unfold v outBase at hw
    stride_omega
  have hcur : ∀ j ≤ t₀, ∀ i,
      tapeAddr k n i ((tm.runFrom (tm.initCfg inp) j).workTapePos i) < v :=
    fun j _ i =>
      tapeAddr_lt i ((MultiTapeTM.natAbs_workTapePos_runFrom_le_of_runsInSpace hs j i).trans hsD)
  have hout_fit : ∀ j ≤ t₀, Fits w (v + (tm.runFrom (tm.initCfg inp) j).output.length) :=
    fun j hj => by fits [length_output_runFrom_mono (tm := tm) (tm.initCfg inp) (hj.trans ht₀)]
  suffices WP w (simListCode D e δ tm.q₀ equiv) (Data.init (inp.map Bool.toNat)) fun y steps =>
      steps ≤ setupCost k D e n + simTime k m t + 1 ∧
      y.regs (listEmb k rVal) = v ∧
      outputList y.mem v = (tm.runFrom (tm.initCfg inp) t).output.map Bool.toNat by
    obtain ⟨y, _, ⟨steps, hsteps, hexec⟩, ht, hv, hout⟩ := this
    exact ⟨steps + 1, by omega, by
      simpa only [hv, hout, simListProgram, State.init] using hexec.executesList (listEmb k rVal)
        (by rw [hv, hout, List.length_map, hhalts.runFrom_eq ht₀]; exact hout_fit t₀ le_rfl)⟩
  wram_exec [simListCode]
  wram_call (setupCode_spec (e := equiv) (w := w) tm.q₀ inp hbound)
    renamed (listEmb_injective k) with x₁ ⟨hsim₁, _⟩
  wram_call (polyPowCode_spec (w := w) (k := k) (D := D) (e := e) (n := n)
      hsim₁.consts.one hsim₁.consts.fin hsim₁.consts.lim (by wram_omega [hw]))
    with x₂ ⟨hx₂_val, hx₂_other, hx₂_mem⟩
  wram_exec [hx₂_val]
  refine WP.name fun x₃ hx₃ => ?_
  have hx₃_emb : ∀ i : Fin (regs k), i ≠ rVal → i ≠ rPow →
      x₃.regs (listEmb k i) = x₁.regs (listEmb k i) :=
    fun i hiV hiP => hx₃ ▸ (Data.set_regs_of_ne ((listEmb_injective k).ne hiP) _).trans
      (hx₂_other i hiV)
  have hx₃_mem : x₃.mem = x₁.mem := by simp only [hx₃, Data.set_mem, hx₂_mem]
  have hx₃_sim : ListSim equiv v (x₃.comap (listEmb k)) (tm.initCfg inp) :=
    { consts := hsim₁.consts.of_eq fun d _ _ _ _ _ hiV hiP => hx₃_emb d hiV hiP
      state := (hx₃_emb rState (by fin_index) (by fin_index)).trans hsim₁.state
      head := (hx₃_emb rHead (by fin_index) (by fin_index)).trans hsim₁.head
      outBaseReg := by wram_simp [Data.comap, Function.comp_apply, hx₃, hx₂_val, v]
      outPtrReg := by wram_simp [Data.comap, Function.comp_apply, hx₃, v]; rfl
      tapes :=
        { sgn := fun i => (hx₃_emb (rSgn i) (by fin_index) (by fin_index)).trans (hsim₁.tapes.sgn i)
          adr := fun i => (hx₃_emb (rAdr i) (by fin_index) (by fin_index)).trans (hsim₁.tapes.adr i)
          tape := fun i z _ => hx₃_mem ▸ hsim₁.tapes.tape i z }
      input := fun j hj => hx₃_mem ▸ hsim₁.input j hj
      output := Block.holdsList_nil _ _ }
  wram_call (loop_spec_of_step (tm := tm) (inp := inp) (inv := ListSim equiv v)
      (step := listStepCode δ equiv) hδ equiv (fun _ _ hx => hx.state)
      (fun _ _ hx => hx.consts.states) (fun _ hj => hhalts.not_halted hj) hhalts.halted
      (fun j hjt q hq hstep _ hx =>
        listStepCode_spec δ hq hx (hcur j (by omega))
          (fun i => by fits [hstep ▸ hcur (j + 1) (by omega) i]) hbound (by wram_omega)
          (hstep ▸ hout_fit (j + 1) (by omega)))
      t₀ 0 (x₃.comap (listEmb k)) (Nat.zero_add t₀) hx₃_sim)
    renamed (listEmb_injective k) with x₄ ⟨hsim₄, _⟩
  have hx₄_val : x₄.regs (listEmb k rVal) = v := hsim₄.outBaseReg
  have hx₄_pow : x₄.regs (listEmb k rPow) = v + (tm.runFrom (tm.initCfg inp) t₀).output.length :=
    hsim₄.outPtrReg
  wram_exec [hx₄_val, hx₄_pow,
    show Fits w (v + (tm.runFrom (tm.initCfg inp) t₀).output.length - v) by
      fits [hout_fit t₀ le_rfl]]
  refine ⟨by unfold simTime; stride_omega, by wram_simp [hx₄_val], ?_⟩
  rw [hhalts.runFrom_eq ht₀]
  exact outputList_eq_iff.2 ⟨by wram_simp [List.length_map],
    hsim₄.output.frame fun a ha _ => by wram_simp [Data.comap]⟩

end Cslib.WordRAM.OfTuring

namespace Cslib.WordRAM

open Turing Turing.MultiTapeTM OfTuring

/-- **Space-bounded multi-tape Turing transducers on the word RAM.** If a multi-tape Turing
machine computes `f` within time `T a`, workspace `S a ≤ D * (|encIn a| + 1) ^ e`, and encoded
output length `(encOut (f a)).length ≤ D_out * (|encIn a| + 1) ^ e_out`, then one fixed program
over `Basis.additive`, run on `(encIn a).map Bool.toNat`, returns `(encOut (f a)).map Bool.toNat`
as a length-prefixed array within `C * T a + C * |encIn a| + C` instructions at every word size
`w ≥ logWidth k' |encIn a|`, for constants `C` and `k' > 0`. -/
theorem computesListInTime_of_computableInTimeAndSpace {α β : Type*} {f : α → β}
    {encIn : α ↪ List Bool} {encOut : β ↪ List Bool} {T S : α → ℕ}
    (hc : ComputableInTimeAndSpace f encIn encOut T S) {D e D_out e_out : ℕ}
    (hS : ∀ a, S a ≤ D * ((encIn a).length + 1) ^ e)
    (hOut : ∀ a, (encOut (f a)).length ≤ D_out * ((encIn a).length + 1) ^ e_out) :
    ∃ (C k' r : ℕ) (p : Program .additive r), 0 < k' ∧
      p.ComputesListInTime (fun _ a => (encIn a).map Bool.toNat)
        (fun a _ => C * T a + C * (encIn a).length + C)
        (fun a w => logWidth k' (encIn a).length ≤ w)
        (fun a => (encOut (f a)).map Bool.toNat) := by
  obtain ⟨K, Q, hfin, tm, htm⟩ := hc
  have := Fintype.ofFinite Q
  set M := Fintype.card Q
  set deg := max e e_out + 1
  set D' := 1 + 2 * K * D + 2 * K + D_out + M + 2
  set C := stepCost K M + 2 + 9 * e + D + 4 * K + 21
  refine ⟨C, D' + deg, listRegs K, simListProgram D e tm.tr tm.q₀ (Fintype.equivFin Q),
    by omega, fun a w hw _ => ?_⟩
  obtain ⟨hhalt, hout⟩ := (htm a).runFrom_of_le le_rfl
  set n := (encIn a).length
  have h1_le : 1 ≤ (n + 1) ^ deg := Nat.one_le_pow _ _ (Nat.succ_pos n)
  have hn_le : n + 1 ≤ (n + 1) ^ deg :=
    (pow_one (n + 1)).symm.le.trans (Nat.pow_le_pow_right (Nat.succ_pos n) (by omega))
  have he_le : (n + 1) ^ e ≤ (n + 1) ^ deg :=
    Nat.pow_le_pow_right (Nat.succ_pos n) (by omega)
  have heout_le : (n + 1) ^ e_out ≤ (n + 1) ^ deg :=
    Nat.pow_le_pow_right (Nat.succ_pos n) (by omega)
  have hpoly : outBase K D e n + (encOut (f a)).length + M + 2 ≤ D' * (n + 1) ^ deg := by
    have hmul_S : 2 * K * (D * (n + 1) ^ e) ≤ (2 * K * D) * (n + 1) ^ deg := by
      rw [← Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ he_le
    have hmul_out : (encOut (f a)).length ≤ D_out * (n + 1) ^ deg :=
      (hOut a).trans (Nat.mul_le_mul_left _ heout_le)
    have hmul_c : (2 * K + M + 2) * 1 ≤ (2 * K + M + 2) * (n + 1) ^ deg :=
      Nat.mul_le_mul_left _ h1_le
    unfold outBase
    simp only [D']
    nlinarith
  have hbound : outBase K D e n + (tm.runFrom (tm.initCfg (encIn a)) (T a)).output.length +
      M + 2 < 2 ^ w := by
    rw [hout]
    calc outBase K D e n + (encOut (f a)).length + M + 2
        ≤ D' * (n + 1) ^ deg := hpoly
      _ < 2 ^ logWidth (D' + deg) n := lt_two_pow_logWidth D' deg n
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw
  obtain ⟨steps, hsteps, hex⟩ := executesList_simListProgram_of_runsInSpace
    (fun _ _ _ => rfl) (Fintype.equivFin Q) hhalt (htm a).2.2 (hS a) hbound
  rw [hout] at hex
  refine ⟨steps, hex, hsteps.trans ?_⟩
  have hsetup : setupCost K D e n = (4 * e) * n + (9 * e + D + 2 * K + 6) := by
    unfold setupCost; ring
  have hstep_le : T a * (stepCost K M + 2) ≤ C * T a := by
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul_right _ (by simp only [C]; omega)
  have hlin_le : (4 * e) * n ≤ C * n :=
    Nat.mul_le_mul_right _ (by simp only [C]; omega)
  have hconst_le : 9 * e + D + 2 * K + 6 + (2 * K + 13) + 2 ≤ C := by
    simp only [C]; omega
  unfold simTime
  change setupCost K D e n + (2 * K + 13 + T a * (stepCost K M + 2)) + 2 ≤ C * T a + C * n + C
  omega

/-- **Space-bounded `ComputableInOWithOutput` transducers on the word RAM.** If `f` is computable in
`Turing.MultiTapeTM.ComputableInOWithOutput f encIn encOut T S` with polynomial space
`S a ≤ D * (|encIn a| + 1) ^ e`, then one fixed program over `Basis.additive`, run on
`(encIn a).map Bool.toNat`, returns `(encOut (f a)).map Bool.toNat` as a length-prefixed array
within `C * T a + C * |encIn a| + C` instructions at every word size `w ≥ logWidth k' |encIn a|`,
for constants `C` and `k' > 0`. -/
theorem computesListInTime_of_computableInO_polySpace {α β : Type*} {f : α → β}
    {encIn : α ↪ List Bool} {encOut : β ↪ List Bool} {T S : α → ℕ}
    (hc : Turing.MultiTapeTM.ComputableInOWithOutput f encIn encOut T S) {D e : ℕ}
    (hS : ∀ a, S a ≤ D * ((encIn a).length + 1) ^ e) :
    ∃ (C k' r : ℕ) (p : Program .additive r), 0 < k' ∧
      p.ComputesListInTime (fun _ a => (encIn a).map Bool.toNat)
        (fun a _ => C * T a + C * (encIn a).length + C)
        (fun a w => logWidth k' (encIn a).length ≤ w)
        (fun a => (encOut (f a)).map Bool.toNat) := by
  obtain ⟨c, hts, hout⟩ := hc
  have hbound_S : ∀ a, c * (S a + 1) ≤ (c * (D + 1)) * ((encIn a).length + 1) ^ e := by
    intro a
    have h1 : 1 ≤ ((encIn a).length + 1) ^ e := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have hSa := hS a
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left c (by rw [Nat.add_mul, Nat.one_mul]; omega)
  have hbound_out : ∀ a, (encOut (f a)).length ≤ (c * (D + 1)) * ((encIn a).length + 1) ^ e :=
    fun a => (hout a).trans (hbound_S a)
  obtain ⟨C₀, k', r, p, hk', hp⟩ :=
    computesListInTime_of_computableInTimeAndSpace hts hbound_S hbound_out
  refine ⟨C₀ * (c + 1), k', r, p, hk', hp.mono (fun a _ => ?_) (fun _ _ hw => hw)⟩
  have h1 : C₀ * (c * (T a + 1)) = (C₀ * c) * T a + C₀ * c := by ring
  have h2 : C₀ * (c + 1) * T a = (C₀ * c) * T a + C₀ * T a := by ring
  have h3 : C₀ * (c + 1) * (encIn a).length =
      C₀ * (encIn a).length + C₀ * c * (encIn a).length := by ring
  have h4 : C₀ * (c + 1) = C₀ * c + C₀ := by ring
  omega

end Cslib.WordRAM
