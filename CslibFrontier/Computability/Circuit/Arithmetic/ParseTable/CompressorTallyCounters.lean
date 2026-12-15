/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.CompressorTallyPath
public import CslibFrontier.Computability.WordRAM.ScratchInput.BitFrame
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits
import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.FlatEndpoint
import CslibFrontier.Foundations.Data.BitString.List.Binary

/-!
# Compile a compressor tally directly from native counters

One word per compressor scalar stores its occurrence count. The program
writes the binary exponent frame from those words and the fixed scalars,
then runs the prime-field product and comparison without altering the counters.
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable

open Cslib.WordRAM Cslib.WordRAM.RegisterTrace.BinaryChoice
open Cslib.Probability Turing.MultiTapeTM

private def frameCounter (bits : List BitFrame.Source) : List BitFrame.Source :=
  bits.flatMap (fun b => [.literal true, b]) ++ [.literal false]

private theorem frameCounter_read (bits : List BitFrame.Source) (addr i : ℕ) :
    BitFrame.Source.bit addr i ∈ frameCounter bits ↔ BitFrame.Source.bit addr i ∈ bits := by
  simp [frameCounter, List.mem_flatMap]

private theorem frameCounter_readBits (mem : ℕ → ℕ) (bits : List BitFrame.Source) :
    (frameCounter bits).map (BitFrame.Source.value mem) =
      delimit (bits.map (BitFrame.Source.value mem)) := by
  simp [frameCounter, delimit, List.map_flatMap, List.flatMap_map, BitFrame.Source.value]

private theorem mapIdx_eq_ofFn {α β : Type*} (l : List α) (f : ℕ → α → β) :
    l.mapIdx f = List.ofFn fun i : Fin l.length => f (i : ℕ) (l.get i) := by
  induction l generalizing f with
  | nil => simp
  | cons _ _ IH => simp [IH, List.ofFn_succ]

/-- A precompiled sequence of literals and native bit reads builds the tally frame. -/
def compressorTallyCounterPlan (p : ℕ) (scalars : List ℕ) (base width : ℕ) :
    List BitFrame.Source :=
  frameCounter ((encNat p).map .literal) ++
    frameCounter ((scalars.mapIdx fun i s =>
      frameCounter (frameCounter ((encNat s).map .literal) ++
        (List.range width).map (BitFrame.Source.bit (base + i)))).flatten)

/-- One term for each word in the packed caller's scalar counter table. -/
@[expose] def compressorTallyTerms (scalars : List ℕ) (base width : ℕ) (mem : ℕ → ℕ) :
    List CompressorTallyTerm :=
  scalars.mapIdx fun i s => ⟨s, Cslib.BitString.lowBits width (mem (base + i))⟩

/-- The native bit-read plan produces the exact binary source required by the checker. -/
theorem compressorTallyCounterPlan_source (p : ℕ) (scalars : List ℕ) (base width : ℕ)
    (mem : ℕ → ℕ) :
    (compressorTallyCounterPlan p scalars base width).map (BitFrame.Source.value mem) =
      compressorTallySource p (compressorTallyTerms scalars base width mem) := by
  simp [compressorTallyCounterPlan, compressorTallyTerms, frameCounter_readBits,
    compressorTallySource, encCompressorTally_apply, encCompressorTallyFields,
    encCompressorTallyTerm_apply, encCompressorTallyTermFields, Cslib.Encoding.encProd_apply,
    Cslib.Encoding.encList, Cslib.Encoding.encBits, BitFrame.Source.value,
    Cslib.BitString.lowBits, List.map_flatten, List.map_map, mapIdx_eq_ofFn,
    Function.comp_def, List.flatMap_def, List.map_ofFn]

/-- The number of writes depends only on the modulus, scalar advice and the counter width. -/
theorem compressorTallyCounterPlan_length (p : ℕ) (scalars : List ℕ) (base width : ℕ) :
    (compressorTallyCounterPlan p scalars base width).length =
      2 * (encNat p).length + 1 +
        (2 * (scalars.map fun s => 2 * (2 * (encNat s).length + 1 + width) + 1).sum + 1) := by
  have he := congrArg List.length
    (compressorTallyCounterPlan_source p scalars base width (fun _ => 0))
  rw [List.length_map, compressorTallySource_length] at he
  rw [he]
  simp only [compressorTallyTerms, mapIdx_eq_ofFn, List.map_ofFn, Function.comp_def,
    Cslib.BitString.length_lowBits, List.get_eq_getElem]
  rw [List.ofFn_getElem_eq_map scalars (fun s => 2 * (2 * (encNat s).length + 1 + width) + 1)]

/-- The only reads in the frame plan are in the packed counter table and use the chosen width. -/
theorem compressorTallyCounterPlan_read {p base width a i : ℕ} {scalars : List ℕ}
    (h : BitFrame.Source.bit a i ∈ compressorTallyCounterPlan p scalars base width) :
    base ≤ a ∧ a < base + scalars.length ∧ i < width := by
  simp only [compressorTallyCounterPlan, List.mem_append, frameCounter_read, List.mem_map,
    List.mem_flatten, List.mem_mapIdx, reduceCtorEq, and_false, exists_false,
    false_or] at h
  obtain ⟨part, ⟨j, hj, rfl⟩, hpart⟩ := h
  simp only [frameCounter_read, List.mem_append, List.mem_map, List.mem_range, reduceCtorEq,
    and_false, exists_false, false_or, BitFrame.Source.bit.injEq] at hpart
  obtain ⟨i', hi', ha, he⟩ := hpart
  omega

/-- With enough exponent bits, the encoded tally is the product with the original counters. -/
theorem compressorTallyTerms_monomial (p : ℕ) (scalars : List ℕ) (base width : ℕ)
    (mem : ℕ → ℕ) (h : ∀ i : Fin scalars.length, mem (base + i.val) < 2 ^ width) :
    compressorMonomial p (compressorTallyTerms scalars base width mem) =
      (List.ofFn fun i : Fin scalars.length =>
        (scalars[i.val] : ZMod p) ^ mem (base + i.val)).prod := by
  simp only [compressorMonomial, compressorTallyTerms, mapIdx_eq_ofFn, List.map_ofFn]
  congr 1
  apply congrArg List.ofFn
  funext i
  simp only [Function.comp_apply, ofBits_lowBits (h i)]
  rfl

/-- The prime-field product from the original machine-word counter table. -/
@[expose] def compressorCounterMonomial (p : ℕ) (scalars : List ℕ) (base : ℕ)
    (mem : ℕ → ℕ) : ZMod p :=
  (List.ofFn fun i : Fin scalars.length => (scalars[i.val] : ZMod p) ^ mem (base + i.val)).prod

/-- A native counter call packs the framed exponent bits, computes the residue, and draws the
exact comparison word. The caller's counter table and memory outside the reserved interval
are preserved. -/
theorem exists_native_compressorCounter_path :
    ∃ (r : ℕ) (program : ℕ → List ℕ → ℕ → ℕ → Code .exact r) (out : Fin r) (T S : ℕ → ℕ)
        (overhead : ℕ),
      PolynomiallyBounded T ∧ PolynomiallyBounded S ∧
      (∀ p scalars base width,
        (program p scalars base width).size ≤
          12 * (compressorTallyCounterPlan p scalars base width).length +
            4 * Nat.clog 2 p + overhead) ∧
      ∀ (p : ℕ) [Fact p.Prime] (scalars : List ℕ) (base width w : ℕ) (x : Data r),
        let plan := compressorTallyCounterPlan p scalars base width
        let source := base + scalars.length
        let guessWidth := Nat.clog 2 p
        let n := plan.length + guessWidth
        let finish := source + plan.length + S n
        Fits w 2 → Fits w width → Fits w finish → x.Bounded w →
        (∀ i : Fin scalars.length, x.mem (base + i.val) < 2 ^ width) →
        ∃ law : PMF Bool,
          ExecRandLaw w (program p scalars base width) x
            (fun y => ∀ j, j < source ∨ finish ≤ j → y.mem j = x.mem j)
            (8 * plan.length + 1 + T n) guessWidth (fun y => decide (y.regs out = 1)) law ∧
          AtDepth guessWidth (codeComp w (program p scalars base width) x) ∧
          law true = ((compressorCounterMonomial p scalars base x.mem).val : ENNReal) /
            2 ^ guessWidth := by
  obtain ⟨r, call, out, T, S, hT, hS, _, hSize, hRun⟩ := exists_native_compressorTally_path
  let prepBank : Fin 4 → Fin (4 + r) := Fin.castAdd r
  let callBank : Fin r → Fin (4 + r) := Fin.natAdd 4
  let program (p : ℕ) (scalars : List ℕ) (base width : ℕ) :=
    let source := base + scalars.length
    let plan := compressorTallyCounterPlan p scalars base width
    ((BitFrame.program source plan).rename prepBank).seq
      ((call source plan.length (Nat.clog 2 p)).rename callBank)
  refine ⟨4 + r, program, callBank out, T, S, (call 0 0 0).size + 1, hT, hS, ?_, ?_⟩
  · intro p scalars base width
    let plan := compressorTallyCounterPlan p scalars base width
    let source := base + scalars.length
    have hP := BitFrame.program_size_le source plan
    have hC := hSize source plan.length (Nat.clog 2 p)
    change (((BitFrame.program source plan).rename prepBank).seq
      ((call source plan.length (Nat.clog 2 p)).rename callBank)).size ≤
        12 * plan.length + 4 * Nat.clog 2 p + ((call 0 0 0).size + 1)
    simp only [Code.seq, Program.Code.size, Code.size_rename]
    omega
  intro p _ scalars base width w x plan source guessWidth n finish _ hwidth hfit hx hcounter
  let terms := compressorTallyTerms scalars base width x.mem
  let frame := compressorTallySource p terms
  have hPlan : plan.map (BitFrame.Source.value x.mem) = frame :=
    compressorTallyCounterPlan_source p scalars base width x.mem
  have hLen : plan.length = frame.length := by
    simpa only [List.length_map] using congrArg List.length hPlan
  have hPrep : ∃ y,
      ExecWithin w (BitFrame.program source plan) (x.comap prepBank) y (8 * plan.length + 1) ∧
      y.mem = ScratchInput.installPrefix x.mem ((frame.map Bool.toNat).getD · 0) source
        plan.length := by
    obtain ⟨y, hy, hm⟩ := BitFrame.exec plan (x.comap prepBank)
      (hfit.of_le (Nat.le_add_right _ _)) (fun a i hi => by
        have haddr := compressorTallyCounterPlan_read hi
        exact ⟨haddr.2.1, hwidth.of_le haddr.2.2.le, hx.2 a⟩)
    refine ⟨y, hy, ?_⟩
    simpa only [Data.comap_mem, ← List.map_map, hPlan] using hm
  obtain ⟨y, hy, hym, _⟩ := ExecWithin.rename_post (Fin.castAdd_injective 4 r) hPrep
  have hmem : y.mem =
      ScratchInput.installPrefix x.mem ((frame.map Bool.toNat).getD · 0) source plan.length := hym
  have hWords (j : ℕ) (hj : j < frame.length) :
      (y.comap callBank).mem (source + j) = frame[j].toNat := by
    rw [Data.comap_mem, hmem, ScratchInput.installPrefix_read (hj.trans_eq hLen.symm)]
    have hj' : j < (frame.map Bool.toNat).length := by simpa only [List.length_map] using hj
    rw [← List.getElem_eq_getD (h := hj'), List.getElem_map]
  have hFit : Fits w (source + frame.length + S (frame.length + guessWidth)) := by
    rwa [← hLen]
  obtain ⟨law, hEval, hDepth, hTrue⟩ :=
    hRun p terms source w (y.comap callBank) hFit hWords
  have hTail := hEval.rename (Fin.natAdd_injective r 4)
  have hTail' : ExecRandLaw w ((call source plan.length guessWidth).rename callBank) y
      (fun z => ∀ j, j < source ∨ finish ≤ j → z.mem j = x.mem j)
      (T n) guessWidth (fun z => decide (z.regs (callBank out) = 1)) law := by
    rw [hLen]
    refine hTail.mono (fun z ⟨v, hv, hz⟩ => ?_) (by unfold n; rw [hLen]) le_rfl
    intro j hj
    have hj1 : j < source + frame.length ∨
        source + frame.length + S (frame.length + guessWidth) ≤ j := by
      rw [← hLen]
      exact hj.imp_left (fun hh => hh.trans_le (Nat.le_add_right _ _))
    rw [hz]
    change v.mem j = x.mem j
    have he : v.mem j = y.mem j := hv j hj1
    rw [he, hmem]
    exact ScratchInput.installPrefix_outside (hj.imp_right ((Nat.le_add_right _ _).trans ·))
  refine ⟨law, ExecRandLaw.seq_det hy hTail', ?_, ?_⟩
  · obtain ⟨m, hm, _, _, _⟩ := hEval
    obtain ⟨ticks, _, hPrepRun⟩ := hy
    have hNative := hm.rename (x := y) (Fin.natAdd_injective r 4)
    have hFull := hPrepRun.seqRand hNative
    rw [hm.codeComp_eq] at hDepth
    have hFullDepth := (hDepth.map (fun z => (z.1.extend callBank y, z.2))).map
      (fun z => (z.1, ticks + z.2))
    change AtDepth _ (codeComp w
      (((BitFrame.program source plan).rename prepBank).seq
        ((call source plan.length guessWidth).rename callBank)) x)
    rw [hLen, hFull.codeComp_eq]
    exact hFullDepth
  · rw [hTrue]
    have h := compressorTallyTerms_monomial p scalars base width x.mem hcounter
    simp only [terms, h, compressorCounterMonomial, guessWidth]

/-- Directly from packed native counters, the completed public slot count is the
representative of the compressor monomial. The deterministic packing pass costs at
most eight instructions per framed bit. -/
theorem exists_completed_compressorCounter_path :
    ∃ (r : ℕ) (program : ℕ → List ℕ → ℕ → ℕ → WordRAM.Program .exact r) (T S : ℕ → ℕ)
        (overhead : ℕ),
      PolynomiallyBounded T ∧ PolynomiallyBounded S ∧
      (∀ p scalars base width,
        (program p scalars base width).length ≤
          12 * (compressorTallyCounterPlan p scalars base width).length +
            4 * Nat.clog 2 p + overhead) ∧
      ∀ (p : ℕ) [Fact p.Prime] (scalars : List ℕ) (base width w t : ℕ) (x : Data r),
        let plan := compressorTallyCounterPlan p scalars base width
        let source := base + scalars.length
        let guessWidth := Nat.clog 2 p
        let n := plan.length + guessWidth
        let finish := source + plan.length + S n
        Fits w 2 → Fits w width → Fits w finish → x.Bounded w →
        8 * plan.length + 2 + T n ≤ t →
        (∀ i : Fin scalars.length, x.mem (base + i.val) < 2 ^ width) →
        Nat.card (CompletedEntryChoice w t (program p scalars base width) x) =
          (compressorCounterMonomial p scalars base x.mem).val := by
  obtain ⟨r, program, out, T, S, overhead, hT, hS, hSize, hRun⟩ :=
    exists_native_compressorCounter_path
  refine ⟨r, fun p scalars base width => (program p scalars base width).program out,
    T, S, overhead + 1, hT, hS, ?_, ?_⟩
  · intro p scalars base width
    simpa only [Code.length_program, Nat.add_assoc] using
      (Nat.add_le_add_right (hSize p scalars base width) 1)
  intro p _ scalars base width w t x plan source guessWidth n finish htwo hwidth hfit hx ht hcount
  obtain ⟨law, hLaw, hDepth, hTrue⟩ := hRun p scalars base width w x htwo hwidth hfit hx hcount
  have hBudget : 8 * plan.length + 1 + T n + 1 ≤ t := by omega
  have hCount := hLaw.program_count hDepth out hBudget entryAccepted (by intro y _; rfl) true
  rw [hTrue, ENNReal.div_mul_cancel (by simp) (by simp)] at hCount
  rw [card_completedEntryChoice, completedEntryCount_eq hx]
  exact_mod_cast hCount

end Cslib.Circuits.Arithmetic.ParseTable

end
