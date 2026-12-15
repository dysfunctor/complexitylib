/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.NativeClockJoin
import all CslibFrontier.Computability.WordRAM.Trace.NativeClockJoin
import all CslibFrontier.Computability.WordRAM.Trace.NativeClockAux
public import CslibFrontier.Computability.WordRAM.RegisterCopy

/-!
# Chronological auxiliary and join output tapes

A fixed native loop tabulates both clock output projections. Source wires are read directly
from the input tapes. Only the reserved destination span is updated.
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.PublicClock.NativeAux

open Circuits Circuits.Boolean

namespace OutputTape

private abbrev controls (k : ℕ) : Fin k ↪ Fin (k + k + 4) :=
  (Fin.castAddEmb k).trans (Fin.castAddEmb 4)

private abbrev query (k : ℕ) : Fin k ↪ Fin (k + k + 4) :=
  (Fin.natAddEmb k).trans (Fin.castAddEmb 4)

private abbrev target (k : ℕ) : Fin (k + k + 4) := Fin.natAdd (k + k) (0 : Fin 4)
private abbrev limit (k : ℕ) : Fin (k + k + 4) := Fin.natAdd (k + k) (1 : Fin 4)
private abbrev pointer (k : ℕ) : Fin (k + k + 4) := Fin.natAdd (k + k) (2 : Fin 4)
private abbrev one (k : ℕ) : Fin (k + k + 4) := Fin.natAdd (k + k) (3 : Fin 4)

private def storeResult {k : ℕ} (pin out : Fin k) : Code .exact (k + k + 4) :=
  .seq (.op (.exactBin .add (pointer k) (target k) (controls k pin))) <|
  .seq (.op (.store (pointer k) (query k out))) <|
  .op (.exactBin .add (controls k pin) (controls k pin) (one k))

private def step {k : ℕ} (scalar : Code .exact k) (pin out : Fin k) : Code .exact (k + k + 4) :=
  .seq (copyBank (controls k) (query k) (target k)) <|
  .seq (scalar.rename (query k)) (storeResult pin out)

/-- Run a read-only clock-wire lookup for each ordinal and store its returned wire. -/
def loop {k : ℕ} (scalar : Code .exact k) (pin out : Fin k) : Code .exact (k + k + 4) :=
  .loop (.lt (controls k pin) (limit k)) (step scalar pin out)

/-- The lookup parameters occupy the first bank and the second bank is working storage. -/
def initial {k : ℕ} (params : Fin k → ℕ) (pin : Fin k) (base count : ℕ)
    (mem : ℕ → ℕ) : Data (k + k + 4) :=
  ⟨Fin.append (Fin.append (Function.update params pin 0) (fun _ : Fin k => 0))
    ![base, count, 0, 1], mem⟩

private def State {k : ℕ} (x : Data (k + k + 4)) (params : Fin k → ℕ)
    (pin : Fin k) (base i count : ℕ) : Prop :=
  x.comap (controls k) = ⟨Function.update params pin i, x.mem⟩ ∧
    x.regs (target k) = base ∧ x.regs (limit k) = count ∧ x.regs (one k) = 1

private theorem initial_state {k : ℕ} (params : Fin k → ℕ) (pin : Fin k)
    (base count : ℕ) (mem : ℕ → ℕ) :
    State (initial params pin base count mem) params pin base 0 count := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext j
    · change Fin.append (Fin.append (Function.update params pin 0) (fun _ : Fin k => 0))
          ![base, count, 0, 1] (Fin.castAdd 4 (Fin.castAdd k j)) = _
      rw [Fin.append_left, Fin.append_left]
    · rfl
  · exact Fin.append_right _ _ _
  · exact Fin.append_right _ _ _
  · exact Fin.append_right _ _ _

private theorem query_controls_ne {k : ℕ} (i j : Fin k) : query k i ≠ controls k j :=
  (Fin.castAdd_injective (k + k) 4).ne (Fin.castAdd_ne_natAdd j i).symm

private theorem query_caller_ne {k : ℕ} (i : Fin k) (j : Fin 4) :
    query k i ≠ Fin.natAdd (k + k) j :=
  Fin.castAdd_ne_natAdd (Fin.natAdd k i) j

private theorem step_exec {k W ticks base count i : ℕ} {scalar : Code .exact k}
    {params : Fin k → ℕ} {pin out : Fin k} {value : ℕ}
    (x : Data (k + k + 4)) (hx : State x params pin base i count)
    (hScalar : ∃ y, ExecWithin W scalar ⟨Function.update params pin i, x.mem⟩ y ticks ∧
      y.mem = x.mem ∧ y.regs out = value)
    (hNext : Fits W (i + 1)) (hDst : Fits W (base + i)) :
    ∃ y, ExecWithin W (step scalar pin out) x y (k + ticks + 4) ∧
      State y params pin base (i + 1) count ∧
      y.mem = Function.update x.mem (base + i) value := by
  obtain ⟨hC, hBase, hLimit, hOne⟩ := hx
  obtain ⟨u, hu, huMem, huRegs, huFrame⟩ :=
    copyBank_exec (B := .exact) (controls k) (query k) (target k) (query k).injective
      (fun i j => (query_controls_ne j i).symm) W x
  have huQuery : u.comap (query k) = ⟨Function.update params pin i, x.mem⟩ := by
    rw [← hC]
    ext j
    · exact huRegs j
    · exact congrFun huMem j
  obtain ⟨v, hv, hvMem, hvOut⟩ := hScalar
  let z := v.extend (query k) u
  have hzExec : ExecWithin W (scalar.rename (query k)) u z ticks := by
    rw [← huQuery] at hv
    exact hv.rename (query k).injective
  have hzFrame (j : Fin (k + k + 4)) (hj : ∀ s, query k s ≠ j) :
      z.regs j = x.regs j := by
    change Function.extend (query k) v.regs u.regs j = x.regs j
    rw [Function.extend_apply' _ _ _ (not_exists.mpr hj), huFrame j hj]
  have hzCtrl (j : Fin k) : z.regs (controls k j) = Function.update params pin i j := by
    rw [hzFrame _ (fun s => query_controls_ne s j)]
    exact congrFun (congrArg Data.regs hC) j
  have hzBase : z.regs (target k) = base :=
    (hzFrame _ (fun s => query_caller_ne s 0)).trans hBase
  have hzLimit : z.regs (limit k) = count :=
    (hzFrame _ (fun s => query_caller_ne s 1)).trans hLimit
  have hzOne : z.regs (one k) = 1 :=
    (hzFrame _ (fun s => query_caller_ne s 3)).trans hOne
  have hzOut : z.regs (query k out) = value := by
    have hView : z.comap (query k) = v := Data.comap_extend (query k).injective _ _
    exact (congrFun (congrArg Data.regs hView) out).trans hvOut
  have hzPin : z.regs (controls k pin) = i := (hzCtrl pin).trans (Function.update_self _ _ _)
  obtain ⟨y, hy, hyState, hyMem⟩ : ∃ y, ExecWithin W (storeResult pin out) z y 3 ∧
      State y params pin base (i + 1) count ∧
      y.mem = Function.update x.mem (base + i) value := by
    wram_exec [storeResult, hzPin, hzBase, hzOut, hzOne, hNext, hDst]
    have hcNe (j : Fin k) : controls k j ≠ pointer k :=
      Fin.castAdd_ne_natAdd (Fin.castAdd k j) (2 : Fin 4)
    have hCaller (j : Fin 4) (h : j ≠ 2) :
        (Function.update (Function.update z.regs (pointer k) (base + i))
          (controls k pin) (i + 1)) (Fin.natAdd (k + k) j) =
            z.regs (Fin.natAdd (k + k) j) := by
      rw [Function.update_of_ne, Function.update_of_ne]
      · exact (Fin.natAdd_injective 4 (k + k)).ne h
      · exact (Fin.castAdd_ne_natAdd (Fin.castAdd k pin) j).symm
    refine ⟨⟨?_, (hCaller 0 (by decide)).trans hzBase,
      (hCaller 1 (by decide)).trans hzLimit, (hCaller 3 (by decide)).trans hzOne⟩, ?_⟩
    · ext j
      · change Function.update (Function.update z.regs (pointer k) (base + i))
            (controls k pin) (i + 1) (controls k j) = Function.update params pin (i + 1) j
        by_cases h : j = pin
        · subst j
          rw [Function.update_self, Function.update_self]
        · rw [Function.update_of_ne (fun e => h ((controls k).injective e)),
            Function.update_of_ne (hcNe j), hzCtrl, Function.update_of_ne h,
            Function.update_of_ne h]
      · rfl
    · exact congrArg (fun m => Function.update m (base + i) value) hvMem
  exact ⟨y, (hu.seq (hzExec.seq hy)).mono (by omega), hyState, hyMem⟩

private theorem suffix_exec {k W ticks base : ℕ} {scalar : Code .exact k}
    {params : Fin k → ℕ} {pin out : Fin k} (i remaining : ℕ) (x : Data (k + k + 4))
    (value : ℕ → ℕ) (source : (ℕ → ℕ) → Prop)
    (hx : State x params pin base i (i + remaining)) (hSource : source x.mem)
    (hScalar : ∀ m j, source m → j < i + remaining →
      ∃ y, ExecWithin W scalar ⟨Function.update params pin j, m⟩ y ticks ∧
        y.mem = m ∧ y.regs out = value j)
    (hPreserve : ∀ m j, source m → j < i + remaining →
      source (Function.update m (base + j) (value j)))
    (hFit : Fits W (base + (i + remaining))) :
    ∃ y, ExecWithin W (loop scalar pin out) x y ((k + ticks + 6) * remaining + 2) ∧
      (∀ j, i ≤ j → j < i + remaining → y.mem (base + j) = value j) ∧
      ∀ a, a < base + i ∨ base + (i + remaining) ≤ a → y.mem a = x.mem a := by
  induction remaining generalizing i x with
  | zero =>
    have hPin : x.regs (controls k pin) = i :=
      (congrFun (congrArg Data.regs hx.1) pin).trans (Function.update_self _ _ _)
    refine ⟨x, ExecWithin.loop_exit ?_, fun j hj h => ?_, fun _ _ => rfl⟩
    · simp only [Cond.Holds, hPin, hx.2.2.1, Nat.add_zero, lt_irrefl, not_false_eq_true]
    · omega
  | succ remaining ih =>
    have hPin : x.regs (controls k pin) = i :=
      (congrFun (congrArg Data.regs hx.1) pin).trans (Function.update_self _ _ _)
    have hGuard : (Cond.lt (controls k pin) (limit k)).Holds x := by
      simp only [Cond.Holds, hPin, hx.2.2.1]
      omega
    obtain ⟨z, hz, hzState, hzMem⟩ := step_exec x hx (hScalar x.mem i hSource (by omega))
      (hFit.of_le (by omega)) (hFit.of_le (by omega))
    have hzSource : source z.mem := by
      rw [hzMem]
      exact hPreserve x.mem i hSource (by omega)
    have hEnd : i + 1 + remaining = i + (remaining + 1) := by omega
    obtain ⟨y, hy, hImage, hFrame⟩ := ih (i + 1) z (hEnd ▸ hzState) hzSource
      (fun m j hm hj => hScalar m j hm (hEnd ▸ hj))
      (fun m j hm hj => hPreserve m j hm (hEnd ▸ hj)) (hEnd ▸ hFit)
    refine ⟨y, (ExecWithin.loop_iter hGuard hz hy).mono ?_, ?_, ?_⟩
    · rw [Nat.mul_succ]
      omega
    · intro j hLo hHi
      by_cases h : j = i
      · subst j
        rw [hFrame _ (Or.inl (by omega)), hzMem, Function.update_self]
      · exact hImage j (by omega) (by omega)
    · intro a ha
      have hOutside : a < base + (i + 1) ∨ base + (i + 1 + remaining) ≤ a :=
        ha.imp (by omega) (by omega)
      have hNe : a ≠ base + i := by rcases ha with h | h <;> omega
      rw [hFrame a hOutside, hzMem, Function.update_of_ne hNe]

/-- Materialize the exact clock output tape in linear time in its length. -/
theorem loop_exec {k W ticks : ℕ} (scalar : Code .exact k) (params : Fin k → ℕ) (pin out : Fin k)
    (base count : ℕ) (mem : ℕ → ℕ) (value : ℕ → ℕ) (source : (ℕ → ℕ) → Prop)
    (hSource : source mem)
    (hScalar : ∀ m j, source m → j < count →
      ∃ y, ExecWithin W scalar ⟨Function.update params pin j, m⟩ y ticks ∧
        y.mem = m ∧ y.regs out = value j)
    (hPreserve : ∀ m j, source m → j < count →
      source (Function.update m (base + j) (value j)))
    (hFit : Fits W (base + count)) :
    ∃ y, ExecWithin W (loop scalar pin out) (initial params pin base count mem) y
        ((k + ticks + 6) * count + 2) ∧
      (∀ j < count, y.mem (base + j) = value j) ∧
      ∀ a, a < base ∨ base + count ≤ a → y.mem a = mem a := by
  have hs : State (initial params pin base count mem) params pin base 0 (0 + count) := by
    simpa only [Nat.zero_add] using initial_state params pin base count mem
  simpa only [Nat.zero_add, Nat.add_zero, Nat.zero_le, true_implies, initial] using
    suffix_exec 0 count _ value source hs hSource
      (by simpa only [Nat.zero_add] using hScalar)
      (by simpa only [Nat.zero_add] using hPreserve) (by simpa only [Nat.zero_add] using hFit)

/-- Compute one scalar per in-range index, reading only memory outside the output tape. -/
theorem loop_exec_framed {k W ticks : ℕ} (scalar : Code .exact k) (params : Fin k → ℕ)
    (pin out : Fin k) (base count : ℕ) (mem : ℕ → ℕ) (value : Fin count → ℕ)
    (hScalar : ∀ (m : ℕ → ℕ) (i : Fin count),
      (∀ a, a < base ∨ base + count ≤ a → m a = mem a) →
      ∃ y, ExecWithin W scalar ⟨Function.update params pin i.val, m⟩ y ticks ∧
        y.mem = m ∧ y.regs out = value i)
    (hFit : Fits W (base + count)) :
    ∃ y, ExecWithin W (loop scalar pin out) (initial params pin base count mem) y
        ((k + ticks + 6) * count + 2) ∧
      (∀ i : Fin count, y.mem (base + i.val) = value i) ∧
      ∀ a, a < base ∨ base + count ≤ a → y.mem a = mem a := by
  let val j := if h : j < count then value ⟨j, h⟩ else 0
  let frame (m : ℕ → ℕ) := ∀ a, a < base ∨ base + count ≤ a → m a = mem a
  obtain ⟨y, run, data, kept⟩ := loop_exec (ticks := ticks) scalar params pin out
    base count mem val frame (fun _ _ => rfl) (by
      intro m j hm hj
      simpa only [val, dite_eq_left hj] using hScalar m ⟨j, hj⟩ hm) (by
      intro m j hm hj a ha
      rw [Function.update_of_ne (by omega : a ≠ base + j)]
      exact hm a ha) hFit
  exact ⟨y, run, fun i => (data _ i.isLt).trans (dite_eq_left i.isLt), kept⟩

/-- Repeatedly copying the second register fills the tape with its initial word. -/
theorem loop_fill_exec {w base count : ℕ} (mem : ℕ → ℕ) (word : ℕ)
    (room : Fits w (base + count)) :
    ∃ y, ExecWithin w (loop (.op (.copy 1 1) : Code .exact 2) 0 1)
        (initial ![0, word] 0 base count mem) y (9 * count + 2) ∧
      y.mem = WordRAM.fill mem base count word := by
  obtain ⟨y, run, write, frame⟩ := loop_exec_framed (ticks := 1)
    (.op (.copy 1 1) : Code .exact 2) ![0, word] 0 1 base count mem (fun _ => word)
    (fun _ _ _ => ⟨_, ExecWithin.copy_self, rfl, rfl⟩) room
  refine ⟨y, run, ?_⟩
  funext a
  by_cases inside : base ≤ a ∧ a < base + count
  · have addr : base + (a - base) = a := by omega
    exact (addr ▸ write ⟨a - base, by omega⟩).trans (WordRAM.fill_of_owns inside).symm
  · exact (frame a (by omega)).trans (WordRAM.fill_of_not_owns inside).symm

/-- Write a pair of words per row from source memory preceding the destination. -/
theorem loop_pairs_exec {k w ticks : ℕ} (scalar : Code .exact k) (params : Fin k → ℕ)
    (pin out : Fin k) (base count : ℕ) (mem : ℕ → ℕ) (value : Fin count → Bool → ℕ)
    (hScalar : ∀ (m : ℕ → ℕ) (i : Fin (count * 2)), (∀ a < base, m a = mem a) →
      ∃ y, ExecWithin w scalar ⟨Function.update params pin i.val, m⟩ y ticks ∧
        y.mem = m ∧ y.regs out = value ⟨i.val / 2, by omega⟩ (decide (i.val % 2 = 1)))
    (hFit : Fits w (base + count * 2)) :
    ∃ y, ExecWithin w (loop scalar pin out) (initial params pin base (count * 2) mem) y
        ((k + ticks + 6) * (count * 2) + 2) ∧
      (∀ (i : Fin count) (b : Bool), y.mem (base + (i.val * 2 + b.toNat)) = value i b) ∧
      ∀ a, a < base ∨ base + count * 2 ≤ a → y.mem a = mem a := by
  obtain ⟨y, run, cells, frame⟩ := loop_exec_framed (ticks := ticks) scalar params pin out
    base (count * 2) mem (fun i => value ⟨i.val / 2, by omega⟩ (decide (i.val % 2 = 1)))
    (fun m i hm => hScalar m i fun a ha => hm a (.inl ha)) hFit
  refine ⟨y, run, ?_, frame⟩
  intro i b
  have bitLt : b.toNat < 2 := by cases b <;> decide
  refine (cells ⟨i.val * 2 + b.toNat, by omega⟩).trans (congrArg₂ value ?_ ?_)
  · apply Fin.ext
    change (i.val * 2 + b.toNat) / 2 = i.val
    omega
  · change decide ((i.val * 2 + b.toNat) % 2 = 1) = b
    rw [show (i.val * 2 + b.toNat) % 2 = b.toNat by omega]
    cases b <;> rfl

end OutputTape

/-- Generate all zero-gate auxiliary references directly from the clock dimensions. -/
def auxTapeCode : Code .exact 22 := OutputTape.loop code pin output

/-- The auxiliary output tape requires only the chronological dimensions and its destination. -/
def auxTapeInitial (D S t base : ℕ) (mem : ℕ → ℕ) : Data 22 :=
  OutputTape.initial (initial D S t 0 mem).regs pin base (t * (D + (D + S))) mem

/-- The 22-register writer generates the exact compact auxiliary output tape. -/
theorem auxTapeCode_exec (W D S t base : ℕ) (mem : ℕ → ℕ)
    (hClock : Fits W (clockWidth D S t)) (hDst : Fits W (base + t * (D + (D + S)))) :
    ∃ y, ExecWithin W auxTapeCode (auxTapeInitial D S t base mem) y
        (23 * (t * (D + (D + S))) + 2) ∧
      (∀ i : Fin (t * (D + (D + S))),
        y.mem (base + i.val) = ((rowAux D S t).outputs i).toNat) ∧
      ∀ a, a < base ∨ base + t * (D + (D + S)) ≤ a → y.mem a = mem a := by
  refine OutputTape.loop_exec_framed (ticks := 8) code (initial D S t 0 mem).regs pin output
    base (t * (D + (D + S))) mem (fun i => ((rowAux D S t).outputs i).toNat) ?_ hDst
  intro m i _
  have hInit : (⟨Function.update (initial D S t 0 mem).regs pin i.val, m⟩ : Data 9) =
      initial D S t i.val m := by
    ext k
    · fin_cases k <;> rfl
    · rfl
  rw [hInit]
  exact code_exec W D S t i m hClock

/-- Copy the compact left and right outputs into chronological row order. -/
def joinTapeCode : Code .exact 24 := OutputTape.loop joinedCode pinJ joinedOutput

/-- Start from the output tape of the shared-input append. -/
def joinTapeInitial (a b t src dst : ℕ) (mem : ℕ → ℕ) : Data 24 :=
  OutputTape.initial (joinedInitial a b t src 0 mem).regs pinJ dst (t * (a + b)) mem

/-- The 24-register writer uses twenty-six instructions per joined wire and two for exit. -/
theorem joinTapeCode_exec {n a b t : ℕ} (W src dst : ℕ) (l : Circuit signature n (t * a))
    (r : Circuit signature n (t * b)) (mem : ℕ → ℕ)
    (hSrc : ∀ j : Fin (t * a + t * b), mem (src + j.val) = ((l.append r).outputs j).toNat)
    (hDisj : dst + t * (a + b) ≤ src ∨ src + (t * a + t * b) ≤ dst)
    (hSrcFit : Fits W (src + (t * a + t * b))) (hDstFit : Fits W (dst + t * (a + b))) :
    ∃ y, ExecWithin W joinTapeCode (joinTapeInitial a b t src dst mem) y
        (26 * (t * (a + b)) + 2) ∧
      (∀ i : Fin (t * (a + b)), y.mem (dst + i.val) = ((join l r).outputs i).toNat) ∧
      ∀ a', a' < dst ∨ dst + t * (a + b) ≤ a' → y.mem a' = mem a' := by
  refine OutputTape.loop_exec_framed (ticks := 10) joinedCode
    (joinedInitial a b t src 0 mem).regs pinJ joinedOutput dst (t * (a + b)) mem
    (fun i => ((join l r).outputs i).toNat) ?_ hDstFit
  intro m i hm
  have hInit : (⟨Function.update (joinedInitial a b t src 0 mem).regs pinJ i.val, m⟩ : Data 10) =
      joinedInitial a b t src i.val m := by
    ext k
    · fin_cases k <;> rfl
    · rfl
  rw [hInit]
  exact joinedCode_exec W src l r i m (fun j =>
    (hm _ (by rcases hDisj with h | h <;> omega)).trans (hSrc j)) hSrcFit

end Cslib.WordRAM.RegisterTrace.Compiler.PublicClock.NativeAux
