/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.ContinuationOutput
import all CslibFrontier.Computability.WordRAM.Trace.ContinuationOutput
import all CslibFrontier.Computability.WordRAM.Trace.GraphDescription
import CslibFrontier.Computability.WordRAM.RegisterFrame

/-!
# Normalize a contiguous tape of designated output wires
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.PairSweep.DescriptorRelocation.OutputPadding

private abbrev source : Fin 6 := 0
private abbrev target : Fin 6 := 1
private abbrev remain : Fin 6 := 2
private abbrev zero : Fin 6 := 3
private abbrev one : Fin 6 := 4
private abbrev word : Fin 6 := 5

private def bumpTarget : Code .exact 6 := .op (.exactBin .add target target one)

private def step : Code .exact 6 :=
  .seq (.op (.load word source)) <|
  .seq (.op (.store target one)) <|
  .seq bumpTarget <|
  .seq (.op (.store target word)) <|
  .seq bumpTarget <|
  .seq (.op (.store target zero)) <|
  .seq bumpTarget <|
  .seq (.op (.exactBin .add source source one)) (.op (.exactBin .sub remain remain one))

/-- Pack each designated wire into its normalized three-word unary row. -/
def code : Code .exact 6 := .loop (.lt zero remain) step

/-- Start on two disjoint input and output spans. -/
def initial (src dst count : ℕ) (mem : ℕ → ℕ) : Data 6 :=
  ⟨![src, dst, count, 0, 1, 0], mem⟩

private def emit (m : ℕ → ℕ) (a v : ℕ) : ℕ → ℕ :=
  Function.update (Function.update (Function.update m a 1) (a + 1) v) (a + 2) 0

private def next (x : Data 6) : Data 6 :=
  let v := x.mem (x.regs source)
  { (((x.set word v).set target (x.regs target + 3)).set source (x.regs source + 1)).set
      remain (x.regs remain - 1) with mem := emit x.mem (x.regs target) v }

private theorem step_exec (w : ℕ) (x : Data 6) (h0 : x.regs zero = 0)
    (h1 : x.regs one = 1) (hp : 1 ≤ x.regs remain)
    (ht : Fits w (x.regs target + 3)) (hs : Fits w (x.regs source + 1))
    (hc : Fits w (x.regs remain - 1)) :
    Exec w step x (next x) 9 := by
  have h₁ : Fits w (x.regs target + 1) := ht.of_le (by omega)
  have h₂ : Fits w (x.regs target + 1 + 1) := ht.of_le (by omega)
  have h₃ : Fits w (x.regs target + 1 + 1 + 1) := ht.of_le (by omega)
  refine WP.Exact.exec ?_
  wram_exec [step, bumpTarget, h0, h1, hp, h₁, h₂, h₃, hs, hc]
  simp [next, emit, Data.set, Data.write, Function.update_idem, Nat.add_assoc]

private theorem emit_read (m : ℕ → ℕ) (a v : ℕ) (j : Fin 3) :
    emit m a v (a + j.val) = (![1, v, 0] : Fin 3 → ℕ) j := by
  fin_cases j <;> simp [emit, Function.update]

private theorem emit_frame (m : ℕ → ℕ) (a v p : ℕ) (h : p < a ∨ a + 3 ≤ p) :
    emit m a v p = m p := by
  rw [emit, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
    Function.update_of_ne (by omega)]

private theorem loop_exec (w count : ℕ) (x : Data 6)
    (h0 : x.regs zero = 0) (h1 : x.regs one = 1) (hc : x.regs remain = count)
    (hs : x.regs source + count ≤ x.regs target)
    (ht : Fits w (x.regs target + 3 * count)) :
    ∃ y, Exec w code x y (11 * count + 2) ∧
      (∀ i < count, ∀ j : Fin 3, y.mem (x.regs target + 3 * i + j.val) =
        (![1, x.mem (x.regs source + i), 0] : Fin 3 → ℕ) j) ∧
      ∀ a, a < x.regs target ∨ x.regs target + 3 * count ≤ a → y.mem a = x.mem a := by
  induction count generalizing x with
  | zero =>
    have hcond : ¬ (Cond.lt zero remain).Holds x := by simp [Cond.Holds, h0, hc]
    exact ⟨x, Exec.loop_exit hcond, fun _ hh => (Nat.not_lt_zero _ hh).elim, fun _ _ => rfl⟩
  | succ count ih =>
    let z := next x
    have hsrc : z.regs source = x.regs source + 1 := rfl
    have hdst : z.regs target = x.regs target + 3 := rfl
    have hcnt : z.regs remain = count := by change x.regs remain - 1 = _; omega
    have hm : z.mem = emit x.mem (x.regs target) (x.mem (x.regs source)) := rfl
    obtain ⟨y, hy, hyRow, hyMem⟩ := ih z h0 h1 hcnt
      (by rw [hsrc, hdst]; omega) (ht.of_le (by rw [hdst]; omega))
    have hstep := step_exec w x h0 h1 (by omega) (ht.of_le (by omega))
      (ht.of_le (by omega)) (ht.of_le (by omega))
    have hcond : (Cond.lt zero remain).Holds x := by simp [Cond.Holds, h0, hc]
    refine ⟨y, ?_, ?_, ?_⟩
    · rw [show 11 * (count + 1) + 2 = 9 + (11 * count + 2) + 2 by omega]
      exact Exec.loop_iter hcond hstep hy
    · intro i hi j
      cases i with
      | zero =>
        have ha : x.regs target + j.val < z.regs target := by rw [hdst]; have := j.isLt; omega
        rw [Nat.mul_zero, Nat.add_zero, Nat.add_zero, hyMem _ (.inl ha), hm]
        exact emit_read _ _ _ j
      | succ i =>
        have hread : z.mem (z.regs source + i) = x.mem (x.regs source + (i + 1)) := by
          rw [hsrc, hm, emit_frame _ _ _ _ (.inl (by omega))]
          congr 1
          omega
        have hput : x.regs target + 3 * (i + 1) + j.val =
            z.regs target + 3 * i + j.val := by rw [hdst]; omega
        rw [hput, hyRow i (by omega) j, hread]
    · intro a ha
      have h' : a < z.regs target ∨ z.regs target + 3 * count ≤ a := by
        rw [hdst]
        exact ha.imp (by omega) (by omega)
      rw [hyMem a h', hm]
      exact emit_frame _ _ _ _ (ha.imp_right (by omega))

/-- The native pass reads the old wire tape, emits all exact unary rows, and frames memory. -/
theorem code_exec (w src dst count : ℕ) (mem : ℕ → ℕ)
    (hs : src + count ≤ dst) (ht : Fits w (dst + 3 * count)) :
    ∃ y, Exec w code (initial src dst count mem) y (11 * count + 2) ∧
      (∀ (i : Fin count) (j : Fin 3), y.mem (dst + 3 * i.val + j.val) =
        (![1, mem (src + i.val), 0] : Fin 3 → ℕ) j) ∧
      ∀ a, a < dst ∨ dst + 3 * count ≤ a → y.mem a = mem a := by
  obtain ⟨y, hy, hr, hm⟩ :=
    loop_exec w count (initial src dst count mem) rfl rfl rfl hs ht
  exact ⟨y, hy, fun i j => hr i.val i.isLt j, hm⟩

end Cslib.WordRAM.RegisterTrace.Compiler.PairSweep.DescriptorRelocation.OutputPadding

namespace Cslib.WordRAM.RegisterTrace.Compiler.PairSweep.DescriptorRelocation

open Circuits Circuits.Boolean

private abbrev composeBank : Fin 34 ↪ Fin 40 := Fin.castAddEmb 6
private abbrev padBank : Fin 6 ↪ Fin 40 := Fin.natAddEmb 34

/-- Continue the normalized program prefix and emit its new padded designated output rows. -/
def descriptionContinuationCode : Code .exact 40 :=
  .seq (continuationCode.rename composeBank) (OutputPadding.code.rename padBank)

/-- Place the new output rows just after the relocated gate suffix. -/
def descriptionContinuationInitial (L : Layout) (scratch count : ℕ)
    (mem : ℕ → ℕ) : Data 40 :=
  ⟨Fin.append (continuationInitial L scratch count mem).regs
    (OutputPadding.initial scratch (L.targetRows + 3 * L.gates) count mem).regs, mem⟩

private theorem padGateLength (gates : List (Circuits.Boolean.Op × List ℕ)) :
    (gates.flatMap paddedGate).length = 3 * gates.length := by
  induction gates with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.flatMap_cons, List.length_append, paddedGate, List.length_cons,
      List.length_nil, ih]
    omega

private theorem oldGateRow {n m o : ℕ} (before : Circuit signature n m)
    (block : Circuit signature m o) (j : ℕ) (hj : j < 3 * before.size) :
    (graphDescription (block.comp before).code).1[j]? = (graphDescription before.code).1[j]? := by
  have hs := Program.length_code before.program
  change before.code.1.length = before.size at hs
  have hl : j < (before.code.1.flatMap paddedGate).length := by rw [padGateLength, hs]; exact hj
  rw [Circuit.code_comp]
  simp only [graphDescription, Circuit.compCode, List.flatMap_append, List.append_assoc]
  rw [List.getElem?_append_left hl, List.getElem?_append_left hl]

private theorem oldGateOp {n m o : ℕ} (before : Circuit signature n m)
    (block : Circuit signature m o) (j : ℕ) (hj : j < before.size) :
    (graphDescription (block.comp before).code).2[j]? = (graphDescription before.code).2[j]? := by
  have hs := Program.length_code before.program
  change before.code.1.length = before.size at hs
  rw [Circuit.code_comp]
  simp only [graphDescription, Circuit.compCode, List.map_append]
  rw [List.getElem?_append_left (by simpa only [List.length_map, hs] using hj)]

/-- Given a normalized prefix, a local template, and the prefix's compact live output feed,
the fixed program writes the complete normalized description of the actual composition. -/
theorem descriptionContinuation_exec {n m o : ℕ} (w scratch rows ops : ℕ)
    (before : Circuit signature n m) (block : Circuit signature m o)
    (L : Layout) (mem : ℕ → ℕ)
    (hBefore : DescriptionImage before rows ops mem)
    (hBlock : DescriptionImage block L.sourceRows L.sourceOps mem)
    (hin : L.inputs = m) (hg : L.gates = block.size)
    (hf : L.frontier = n + before.size)
    (hFeed : ∀ j : Fin m, mem (L.feed + j.val) = (before.outputs j).toNat)
    (hRows : L.sourceRows + (graphDescription block.code).1.length + 1 ≤ scratch)
    (hScratch : scratch + o ≤ rows) (hDst : scratch + o ≤ L.feed)
    (hRowBase : L.targetRows = rows + 3 * before.size)
    (hOpBase : L.targetOps = ops + before.size)
    (hOutput : L.targetRows + 3 * (block.size + o) ≤ ops)
    (hSep : Separated L) (ha : Fits w (L.targetOps + L.gates))
    (hlocal : Fits w (m + block.size)) (hglobal : Fits w (n + before.size + block.size)) :
    let C := block.comp before
    ∃ y, ExecWithin w descriptionContinuationCode (descriptionContinuationInitial L scratch o mem)
          y (33 * block.size + 22 * o + 6) ∧
      DescriptionImage C rows ops y.mem ∧
      (∀ j : Fin o, y.mem (scratch + j.val) = (C.outputs j).toNat) ∧
      ∀ a, (a < scratch ∨ scratch + o ≤ a) →
        (a < L.targetRows ∨ L.targetRows + 3 * (block.size + o) ≤ a) →
        (a < L.targetOps ∨ L.targetOps + block.size ≤ a) → y.mem a = mem a := by
  intro C
  let out := L.targetRows + 3 * L.gates
  let x := descriptionContinuationInitial L scratch o mem
  have hOut : Fits w (out + 3 * o) := ha.of_le (by dsimp only [out]; omega)
  obtain ⟨u, hu, huRows, huOps, huOut, huMem⟩ :=
    continuation_exec w scratch before block L mem hBlock hin hg hf hFeed hRows hDst hSep ha
      hlocal hglobal
  obtain ⟨v, hv, hvOut, hvMem⟩ := OutputPadding.code_exec w scratch out o u.mem
    (by dsimp only [out]; omega) hOut
  let z := u.extend composeBank x
  let y := v.extend padBank z
  have hx : x.comap composeBank = continuationInitial L scratch o mem := by
    ext j : 2
    · exact Fin.append_left _ _ j
    · rfl
  have hz : z.comap padBank = OutputPadding.initial scratch out o u.mem := by
    ext j : 2
    · have hj : 34 ≤ (padBank j).val := Nat.le_add_right _ _
      exact (Data.extend_castLE_regs_of_le (hrs := by decide) u x _ hj).trans
        (Fin.append_right _ _ j)
    · rfl
  have hU : ExecWithin w (continuationCode.rename composeBank) x z
      (33 * block.size + 11 * o + 4) :=
    ExecWithin.rename composeBank.injective (by rw [hx]; exact hu)
  have hV : ExecWithin w (OutputPadding.code.rename padBank) z y (11 * o + 2) :=
    ExecWithin.rename padBank.injective (by rw [hz]; exact hv.within)
  refine ⟨y, (hU.seq hV).mono (by omega), ⟨?_, ?_⟩, ?_, ?_⟩
  · intro i hi
    change i < (graphDescription C.code).1.length at hi
    rw [(graphDescription_lengths C).1, Circuit.size_comp] at hi
    let q := i / 3
    let j : Fin 3 := ⟨i % 3, Nat.mod_lt _ (by decide)⟩
    have he : i = 3 * q + j.val := by dsimp only [q, j]; omega
    change v.mem (rows + i) = _
    by_cases hOld : i < 3 * before.size
    · rw [hvMem _ (.inl (by dsimp only [out]; omega)),
        huMem _ (.inr (by omega)) (.inl (by omega)) (.inl (by omega)),
        oldGateRow before block i hOld]
      exact hBefore.rows i (by rw [(graphDescription_lengths before).1]; omega)
    · by_cases hNew : q < before.size + block.size
      · have hq : before.size ≤ q := by omega
        let g : Fin block.size := ⟨q - before.size, by omega⟩
        have hslot : before.size + g.val = q := by dsimp only [g]; omega
        rw [he]
        have haddr : rows + (3 * q + j.val) = L.targetRows + 3 * g.val + j.val := by omega
        rw [haddr, hvMem _ (.inl (by dsimp only [out]; have := g.isLt; have := j.isLt; omega)),
          huRows g j, hslot]
      · let g : Fin o := ⟨q - (before.size + block.size), by omega⟩
        have hslot : C.size + g.val = q := by
          change before.size + block.size + g.val = _
          dsimp only [g]
          omega
        rw [he]
        have haddr : rows + (3 * q + j.val) = out + 3 * g.val + j.val := by
          change before.size + block.size + g.val = q at hslot
          dsimp only [out]
          omega
        rw [haddr, hvOut g j, huOut g, ← hslot, BatcherLayer.normalizedOutput]
  · intro i hi
    change i < C.size at hi
    change v.mem (ops + i) = _
    have hHi : out + 3 * o ≤ ops + i := by dsimp only [out]; omega
    rw [hvMem _ (.inr hHi)]
    by_cases hOld : i < before.size
    · rw [huMem _ (.inr (by omega)) (.inr (by omega)) (.inl (by omega)),
        oldGateOp before block i hOld]
      exact hBefore.opcodes i hOld
    · let g : Fin block.size := ⟨i - before.size, by
        change i < before.size + block.size at hi
        omega⟩
      have hi₁ : before.size + g.val = i := by dsimp only [g]; omega
      have he : ops + i = L.targetOps + g.val := by omega
      rw [he, huOps g, hi₁]
  · intro j
    exact (hvMem _ (.inl (by dsimp only [out]; have := j.isLt; omega))).trans (huOut j)
  · intro a hs hr ho
    have hv' : a < out ∨ out + 3 * o ≤ a := by
      dsimp only [out]
      exact hr.imp (by omega) (by omega)
    exact (hvMem _ hv').trans (huMem _ hs (hr.imp_right (by omega)) (ho.imp_right (by omega)))

end Cslib.WordRAM.RegisterTrace.Compiler.PairSweep.DescriptorRelocation
