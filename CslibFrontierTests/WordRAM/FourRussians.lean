/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.WordRAM.FourRussians.Expand
import CslibFrontier.Computability.WordRAM.Realization.LoopFrame
import CslibFrontier.DataStructure.WordRAM.FourRussians.PackedTable
import CslibFrontier.Init

set_option linter.privateModule false
/-! ## WordRAMFourRussiansExpand -/

section WordRAMFourRussiansExpandSection

/-!
# Four-Russians `Expand` Regression & Concrete Execution Tests

Non-vacuous unit tests exercising `expandCode` macro expansion (`ExecBounded` with `y ≠ x`),
`clearRangeCode` / `clearScratchCode` register zeroing with live-register preservation,
`shiftAddr` / `memInsert` disjoint table insertion, and `ofProgramCode` execution.
-/


namespace CslibFrontierTests.WordRAMFourRussiansExpand

open Cslib.WordRAM
open Cslib.WordRAM.FourRussians

/-! ## `shiftAddr`, `memInsert`, and `clearScratchCode` -/

example : shiftAddr 4 8 3 = 3 ∧ shiftAddr 4 8 4 = 12 ∧ shiftAddr 4 8 7 = 15 := by decide

example :
    let tab : ℕ → ℕ := fun a => a + 100
    let mem : ℕ → ℕ := fun a => a + 1
    memInsert 4 8 tab mem 3 = 4 ∧ memInsert 4 8 tab mem 5 = 105 ∧
      memInsert 4 8 tab mem (shiftAddr 4 8 4) = 5 := by
  intro tab mem
  refine ⟨?_, ?_, ?_⟩
  · decide
  · simpa [tab] using memInsert_tab tab mem (base := 4) (len := 8) (a := 5) (by omega) (by omega)
  · simpa [mem] using memInsert_shiftAddr 4 8 tab mem 4

example :
    let x : Data 2 := ⟨![11, 22], fun _ => 0⟩
    let pre := embedData (Fin.append ![33] ![7, 9]) x
    let post := embedData (Fin.append ![33] (fun _ => 0)) x
    ExecWithin 8 (clearScratchCode (B := .standard) 2 1 2) pre post 2 ∧
      post.regs (Fin.castAdd 3 0) = 11 ∧ post.regs (Fin.natAdd 2 0) = 33 ∧
      post.regs (Fin.natAdd 2 1) = 0 ∧ pre ≠ post := by
  intro x pre post
  refine ⟨clearScratchCode_execWithin x ![33] ![7, 9], ?_, ?_, ?_, ?_⟩
  · dsimp only [post, embedData]
    decide
  · dsimp only [post, embedData]
    decide
  · dsimp only [post, embedData]
    decide
  · intro h
    have h3 := congrArg (fun d : Data (2 + (1 + 2)) => d.regs (Fin.natAdd 2 1)) h
    simp only [pre, post, embedData_regs_natAdd] at h3
    exact absurd h3 (by decide)

example (d : Data 4) :
    (∃ y, ExecBounded (B := .standard) 8 0 (clearRangeCode 1 2 (by decide)) d y 2 ∧
        y.regs 0 = d.regs 0 ∧ y.regs 1 = 0 ∧ y.regs 2 = 0 ∧ y.regs 3 = d.regs 3) ∧
      ¬(clearRangeCode (B := .standard) 1 2 (by decide) (N := 4)).ReadsWidth ∧
      IsRegOnlyCode (clearRangeCode (B := .standard) 1 2 (by decide) (N := 4)) := by
  obtain ⟨y, hy, _, hpres, hzero⟩ :=
    clearRangeCode_execBounded (B := .standard) (w := 8) (L := 0) 1 2 (by decide) d
  refine ⟨⟨y, hy, hpres 0 (Or.inl (by decide)), hzero 1 (by decide) (by decide),
    hzero 2 (by decide) (by decide), hpres 3 (Or.inr (by decide))⟩,
    clearRangeCode_not_readsWidth 1 2 (by decide), clearRangeCode_isRegOnly 1 2 (by decide)⟩

/-! ## Concrete `expandCode` Macro Expansion (`ExecBounded` with `y ≠ x`) -/

private abbrev add5Basis : Basis where
  Op := StandardOp ⊕ Fin 1
  Arity
    | .inl f => Basis.standard.Arity f
    | .inr _ => 1
  decEq := inferInstance
  ReadsWidth
    | .inl f => Basis.standard.ReadsWidth f
    | .inr _ => False
  decReadsWidth
    | .inl f => Basis.standard.decReadsWidth f
    | .inr _ => inferInstance
  interp w
    | .inl f, args => Basis.standard.interp w f args
    | .inr _, args => some (args 0 + 5)
  interp_mono_of_not_readsWidth
    | .inl f => fun hf {_ _} hw {_ _} h hv =>
      Basis.standard.interp_mono_of_not_readsWidth f hf hw h hv
    | .inr _ => fun _ {_ _} _ {_ _} h _ => h

private def compileAdd5Op : Op add5Basis 2 → Code .standard 3
  | .const d v => .op (.const (Fin.castAdd 1 d) v)
  | .copy d s => .op (.copy (Fin.castAdd 1 d) (Fin.castAdd 1 s))
  | .load d a => .op (.load (Fin.castAdd 1 d) (Fin.castAdd 1 a))
  | .store a s => .op (.store (Fin.castAdd 1 a) (Fin.castAdd 1 s))
  | .alu (.inl f) d args => .op (.alu f (Fin.castAdd 1 d) (Fin.castAdd 1 ∘ args))
  | .alu (.inr _) d args =>
    .seq (.op (.const (Fin.natAdd 2 (0 : Fin 1)) 5))
      (.op (Op.bin .add (Fin.castAdd 1 d) (Fin.castAdd 1 (args 0)) (Fin.natAdd 2 (0 : Fin 1))))

private theorem compileAdd5Op_execBounded (o : Op add5Basis 2) (x z : Data 2)
    (hb : o.BoundedAccess 0 x) (ho : o.eval 8 x = some z) :
    ExecBounded 8 0 (compileAdd5Op o) (embedData ![5] x) (embedData ![5] z) 2 := by
  let emb : Data 2 → Data 3 := embedData ![5]
  cases o with
  | const d v =>
    simp only [Op.eval_const, Data.put] at ho
    split_ifs at ho with hv
    obtain rfl := Option.some.inj ho
    rw [embedData_set]
    exact (ExecBounded.const hv).mono (by decide : 1 ≤ 2)
  | copy d s =>
    obtain rfl := Option.some.inj (by simpa [Op.eval] using ho)
    have hcopy := ExecBounded.copy (B := .standard) (w := 8) (L := 0) (x := emb x)
      (d := Fin.castAdd 1 d) (s := Fin.castAdd 1 s)
    rw [embedData_regs_castAdd, ← embedData_set] at hcopy
    exact hcopy.mono (by decide : 1 ≤ 2)
  | load _ _ | store _ _ => exact absurd hb (Nat.not_lt_zero _)
  | alu f d args =>
    cases f with
    | inl g =>
      simp only [Op.eval] at ho
      rcases Option.bind_eq_some_iff.mp ho with ⟨v, hv, hp⟩
      dsimp only [Data.put] at hp
      split_ifs at hp with hfit
      obtain rfl := Option.some.inj hp
      have hargs : (emb x).regs ∘ (Fin.castAdd 1 ∘ args) = x.regs ∘ args :=
        funext fun j => embedData_regs_castAdd ![5] x (args j)
      have ho' : (Op.alu (B := .standard) g (Fin.castAdd 1 d) (Fin.castAdd 1 ∘ args)).eval 8
          (emb x) = some (emb (x.set d v)) := by
        dsimp only [Op.eval, Basis.standard, Basis.interp, Bind.bind, Option.bind, Data.put]
        rw [hargs, hv]
        simp [hfit, emb, embedData_set]
      exact (ExecBounded.op (Op.BoundedAccess.of_isRegOnly (by simp [IsRegOnlyOp])) ho').mono
        (by decide : 1 ≤ 2)
    | inr _ =>
      dsimp only [Op.eval, Basis.interp, Bind.bind, Option.bind, Data.put] at ho
      split_ifs at ho with hfit
      obtain rfl := Option.some.inj ho
      have h1_eq : (emb x).set (Fin.natAdd 2 (0 : Fin 1)) 5 = emb x := by
        refine Data.ext (funext (Fin.addCases (m := 2) (n := 1) (fun a => ?_) (fun b => ?_))) rfl
        · have hne : Fin.castAdd 1 a ≠ Fin.natAdd 2 (0 : Fin 1) :=
            Fin.ne_of_lt (Nat.lt_of_lt_of_le a.isLt (by decide))
          rw [Data.set_regs, Function.update_of_ne hne]
        · obtain rfl : b = 0 := Subsingleton.elim b 0
          rw [Data.set_regs, Function.update_self]
          exact (embedData_regs_natAdd ![5] x 0).symm
      have h1 : ExecBounded (B := .standard) 8 0 (.op (.const (Fin.natAdd 2 (0 : Fin 1)) 5))
          (emb x) (emb x) 1 := by
        have hc : ExecBounded (B := .standard) 8 0 (.op (.const (Fin.natAdd 2 (0 : Fin 1)) 5))
            (emb x) ((emb x).set (Fin.natAdd 2 (0 : Fin 1)) 5) 1 := .const (by decide : Fits 8 5)
        rwa [h1_eq] at hc
      have h2_val : (emb x).regs (Fin.natAdd 2 (0 : Fin 1)) = 5 :=
        embedData_regs_natAdd ![5] x (0 : Fin 1)
      have ha0 : (emb x).regs (Fin.castAdd 1 (args 0)) = x.regs (args 0) :=
        embedData_regs_castAdd ![5] x (args 0)
      have hfit' : Fits 8 (BinOp.eval .add ((emb x).regs (Fin.castAdd 1 (args 0)))
          ((emb x).regs (Fin.natAdd 2 (0 : Fin 1)))) := by
        rw [BinOp.eval, ha0, h2_val]
        exact hfit
      have h2 : ExecBounded (B := .standard) 8 0
          (.op (Op.bin .add (Fin.castAdd 1 d) (Fin.castAdd 1 (args 0)) (Fin.natAdd 2 (0 : Fin 1))))
          (emb x) (emb (x.set d (x.regs (args 0) + 5))) 1 := by
        have hbin := ExecBounded.bin (w := 8) (L := 0) (f := .add) (d := Fin.castAdd 1 d)
          (i := Fin.castAdd 1 (args 0)) (j := Fin.natAdd 2 (0 : Fin 1)) (x := emb x) hfit'
        dsimp only [BinOp.eval] at hbin
        rw [ha0, h2_val] at hbin
        dsimp only [emb] at hbin ⊢
        rw [embedData_set]
        exact hbin
      exact h1.seq h2

private def add5SampleCode : Code add5Basis 2 :=
  .seq (.op (.const 0 7)) (.op (.alu (.inr 0) 1 ![0]))

example :
    let emb : Data 2 → Data 3 := embedData ![5]
    let x0 : Data 2 := ⟨![0, 0], fun _ => 0⟩
    let y := emb ((x0.set 0 7).set 1 12)
    ExecBounded 8 0 (expandCode compileAdd5Op (Fin.castAdd 1) add5SampleCode) (emb x0) y 4 ∧
      y ≠ emb x0 ∧ y.regs (Fin.castAdd 1 1) = 12 := by
  intro emb x0 y
  have h1 : ExecBounded (B := add5Basis) 8 0 (.op (.const 0 7)) x0 (x0.set 0 7) 1 :=
    .const (by decide : Fits 8 7)
  have h2 : ExecBounded (B := add5Basis) 8 0 (.op (.alu (.inr 0) 1 ![0]))
      (x0.set 0 7) ((x0.set 0 7).set 1 12) 1 := by
    refine .alu (B := add5Basis) (v := 12) ?_ (by decide)
    simp [add5Basis, Data.set]
  have hy := expandCode_execBounded (liftReg := Fin.castAdd 1) emb (K := 2) (by decide)
    (fun _ _ => by rw [Cond.holds_rename, comap_embedData])
    (fun o x z hb ho => compileAdd5Op_execBounded o x z hb ho) (h1.seq h2)
  refine ⟨hy, ?_, ?_⟩
  · intro heq
    have hreg1 := congrArg (fun d : Data 3 => d.regs (Fin.castAdd 1 1)) heq
    dsimp only [y, emb, embedData, Data.set, x0] at hreg1
    exact absurd hreg1 (by decide)
  · simp [y, emb, embedData, Data.set]

/-! ## Concrete `ofProgramCode` Execution & Width/PC Bounds -/

private def branchProg : Program .standard 2 :=
  [.op (.const 0 10), .branch (.lt 0 1) 3, .op (.const 1 20), .halt 1]

private def randProg : Program .standard 2 :=
  [.rand 0 1, .halt 0]

private def twoStepProg : Program .standard 1 :=
  [.op (.const 0 1), .halt 0]

example :
    let d0 : Data 2 := ⟨![0, 0], fun _ => 0⟩
    (∃ y, ExecWithin 8 (ofProgramCode branchProg) (embedData ![0, 0, 0] d0) y 56 ∧
        y.regs ⟨4, by decide⟩ = 20) ∧
      (∃ y, ExecBounded 1 2 (ofProgramCode twoStepProg)
          (embedData ![0, 0, 0] ⟨![0], fun _ => 0⟩) y 20 ∧
        y.regs ⟨3, by decide⟩ = 1) ∧
      ¬(ofProgramCode branchProg).ReadsWidth ∧ ¬(ofProgramCode randProg).ReadsWidth := by
  intro d0
  let d1 : Data 2 := d0.set 0 10
  let d2 : Data 2 := d1.set 1 20
  have h0 : Next 8 branchProg ⟨0, d0⟩ ⟨1, d1⟩ := by
    simp [Next, step, branchProg, Op.eval, Data.put, Fits, d0, d1]
  have h1 : Next 8 branchProg ⟨1, d1⟩ ⟨2, d1⟩ := by
    simp [Next, step, branchProg, Cond.Holds, Data.set, d0, d1]
  have h2 : Next 8 branchProg ⟨2, d1⟩ ⟨3, d2⟩ := by
    simp [Next, step, branchProg, Op.eval, Data.put, Fits, d1, d2]
  have h3 : step 8 branchProg ⟨3, d2⟩ = .halt 20 := by
    simp [step, branchProg, Data.set, d0, d1, d2]
  have hr : Runs 8 branchProg ⟨0, d0⟩ ⟨3, d2⟩ 3 :=
    .head _ _ _ _ h0 (.head _ _ _ _ h1 (.head _ _ _ _ h2 (.refl _)))
  have he : Executes 8 branchProg ⟨0, d0⟩ 20 4 := ⟨⟨3, d2⟩, 3, hr, h3, rfl⟩
  have hbd : d0.Bounded 8 := ⟨fun i => by fin_cases i <;> decide, fun _ => fits_zero 8⟩
  obtain ⟨y, hy, _, hreg, _⟩ := ofProgramCode_execBounded (w := 8) (w₀ := 8)
    (by decide) (by decide) le_rfl (by decide) hbd he
  have h2bd : (⟨![0], fun _ => 0⟩ : Data 1).Bounded 1 :=
    ⟨Fin.forall_fin_one.mpr (by decide), fun _ => fits_zero 1⟩
  have h2e : Executes 1 twoStepProg ⟨0, ⟨![0], fun _ => 0⟩⟩ 1 2 :=
    Executes.of_run (fuel := 2) (by
      simp [run, step, twoStepProg, Op.eval, Data.put, Data.set, Fits])
  obtain ⟨y2, hy2, _, hreg2, _⟩ := ofProgramCode_execBounded (w := 1) (w₀ := 1)
    (by decide) le_rfl le_rfl (by decide) h2bd h2e
  exact ⟨⟨y, hy.toExecWithin, hreg⟩, ⟨y2, hy2, hreg2⟩, ofProgramCode_not_readsWidth (by decide),
    ofProgramCode_not_readsWidth (by decide)⟩

end CslibFrontierTests.WordRAMFourRussiansExpand

end WordRAMFourRussiansExpandSection

/-! ## WordRAMFourRussiansTable -/

section WordRAMFourRussiansTableSection

/-!
# Four-Russians Packed Storage and Tabulatable Regression Tests

Tests `StorageBackend.bitPacked` lookup, write, word-straddling access at `w = 7`, the zero-bit
memory-admissibility boundary, and a genuine input-dependent DP `Tabulatable.ofStep` witness
(`dpPrefixTable`) whose step program reads prior entry `i - 1` from the partially initialized
table.
-/


namespace CslibFrontierTests.WordRAMFourRussiansTable

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.WordRAM.FourRussians
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray

private theorem bitPacked_write_read_straddling :
    let L : TableLayout := ⟨1, 8, 5, 7⟩
    let s : Memory.State := ⟨fun a => if a = 0 then 91 else if a = 9 then 42 else 0, 10⟩
    wordOffset 5 7 1 = 0 ∧ bitOffset 5 7 1 = 5 ∧ lowWidth 5 7 1 = 2 ∧ highWidth 5 7 1 = 3 ∧
    Memory.FramedTriple 7 s
      (do
        StorageBackend.bitPacked.writeProg ((L, 1), 19)
        StorageBackend.bitPacked.lookupProg (L, 1))
      6 (StorageBackend.bitPacked.region L)
      fun r t =>
        r = 19 ∧ t.frontier = 10 ∧
          t.mem 1 = 96 ∧ t.mem 2 = 4 ∧ t.mem 3 = 0 ∧
          t.mem 0 = 91 ∧ t.mem 9 = 42 ∧
          StorageBackend.bitPacked.read L t.mem 0 = 0 ∧
          StorageBackend.bitPacked.read L t.mem 2 = 0 := by
  intro L s
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  have hwf : Memory.WellFormed 7 s :=
    ⟨by decide, fun a => by dsimp only [Fits, s]; split_ifs <;> decide⟩
  have hok : L.Ok StorageBackend.bitPacked.toStorageOps s.frontier := by
    simp [StorageBackend.bitPacked_ok, L, s, packedWords]
  rw [← show StorageBackend.bitPacked.writeCost + StorageBackend.bitPacked.lookupCost = 6 by
    simp [StorageBackend.bitPacked_writeCost, StorageBackend.bitPacked_lookupCost]]
  refine Memory.FramedTriple.bind_same
    ((StorageBackend.bitPacked.triple_write (i := 1) (v := 19) hok (by decide) (by decide)
      hwf).mono le_rfl ?_)
  intro _ t₁ ⟨hfr₁, hwf₁, hmem₁⟩
  have hok₁ : L.Ok StorageBackend.bitPacked.toStorageOps t₁.frontier := hfr₁ ▸ hok
  refine ((StorageBackend.bitPacked.triple_lookup hok₁ (by decide)).frame_mono
    (Set.empty_subset _)).mono le_rfl fun r t₂ ⟨hr, ht₂⟩ => ?_
  subst ht₂
  rw [StorageBackend.bitPacked_write] at hmem₁
  refine ⟨?_, hfr₁, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hr, hmem₁, StorageBackend.bitPacked_read]
    decide
  · rw [hmem₁]
    decide
  · rw [hmem₁]
    decide
  · rw [hmem₁]
    decide
  · rw [hmem₁]
    exact writePacked_outside (N := 8) (by decide) s.mem (by decide) 19
      (by dsimp only [L]; omega)
  · rw [hmem₁]
    refine writePacked_outside (N := 8) (by decide) s.mem (by decide) 19 ?_
    change ¬(1 ≤ 9 ∧ 9 < 1 + packedWords 8 5 7)
    decide
  · rw [hmem₁, StorageBackend.bitPacked_read]
    decide
  · rw [hmem₁, StorageBackend.bitPacked_read]
    decide

private theorem zero_bit_layout_ok_exceeding_width :
    let L : TableLayout := ⟨0, 2 ^ 16, 0, 16⟩
    L.Ok StorageBackend.bitPacked.toStorageOps 2 ∧ ¬Fits 16 L.numEntries := by
  simp [StorageBackend.bitPacked_ok, packedWords, Fits]

private abbrev concreteLayout : TableLayout := ⟨0, 4, 3, 16⟩
private abbrev concreteMem : Memory.State := ⟨fun _ => 0, 10⟩

private theorem concreteMem_wf : Memory.WellFormed 16 concreteMem :=
  ⟨by decide, fun _ => by simp⟩

private def dpPrefixSum (i : ℕ) : ℕ :=
  (List.range (i + 1)).sum

private theorem dpPrefixSum_succ (n : ℕ) : dpPrefixSum (n + 1) = dpPrefixSum n + (n + 1) := by
  simp [dpPrefixSum, List.range_succ, Nat.add_assoc]

private theorem dpPrefixSum_lt_eight {i : ℕ} (hi : i < 4) : dpPrefixSum i < 8 := by
  rcases i with _ | _ | _ | _ | _
  all_goals first | decide | omega

private def dpPrefixStep (S : StorageBackend) : (Unit × TableLayout) × ℕ → Memory.Prog ℕ
  | ((_, L), i) =>
    if i = 0 then pure 0
    else do
      let prev ← S.lookupProg (L, i - 1)
      pure (prev + i)

private theorem dpPrefixStep_realizes (S : StorageBackend) :
    Tabulatable.StepRealizes S (WordEncoding.encode (α := Unit)) (fun _ => 4)
      (fun _ => dpPrefixSum)
      (fun _ L fr => L.Ok S.toStorageOps fr ∧ L.numEntries = 4 ∧ L.entryBits = 3)
      (dpPrefixStep S) := by
  unfold dpPrefixStep
  realize [S.realizes_lookup]
  all_goals (
    rcases d with ⟨⟨_, L⟩, i⟩
    dsimp only at *
    obtain ⟨rfl, ⟨hok, hnum, hbits⟩, hi, hpref⟩ := h
    have h8 : 8 ≤ 2 ^ L.wordWidth :=
      (by decide : 2 ^ 3 ≤ 2 ^ 3).trans (Nat.pow_le_pow_right two_pos (hbits ▸ hok.2.1))
    dsimp only [Fits] at *
    try rw [hnum]
    first
    | done
    | omega
    | (have hprev_lt : i - 1 < i := by omega
       have hprev_val : (Memory.spec 0).clientResult s (S.lookupProg (L, i - 1)) =
           dpPrefixSum (i - 1) := by
         have hres :=
           (framedTriple_iff_realization.mp (S.triple_lookup hok (hnum ▸ hprev_lt.trans hi))).2.2.2
         exact hres.1.trans (hpref (i - 1) hprev_lt)
       have hsum_lt : dpPrefixSum (i - 1) + i < 8 := by
         rcases i with _ | n
         · omega
         · rw [Nat.add_sub_cancel, ← dpPrefixSum_succ n]
           exact dpPrefixSum_lt_eight hi
       rw [hprev_val]
       omega))

private theorem dpPrefixStep_triple (S : StorageBackend) {L : TableLayout} {i : ℕ}
    {s : Memory.State} (hwf : Memory.WellFormed L.wordWidth s)
    (hv : L.Ok S.toStorageOps s.frontier ∧ L.numEntries = 4 ∧ L.entryBits = 3)
    (hi : i < 4) (hpref : ∀ j < i, S.read L s.mem j = dpPrefixSum j) :
    Memory.FramedTriple L.wordWidth s (dpPrefixStep S (((), L), i)) S.lookupCost (S.region L)
      fun v t => t.frontier = s.frontier ∧ Memory.WellFormed L.wordWidth t ∧
        v = dpPrefixSum i ∧ ∀ j < i, S.read L t.mem j = dpPrefixSum j := by
  by_cases hi0 : i = 0
  · subst hi0
    simp only [dpPrefixStep, ↓reduceIte]
    exact (Memory.FramedTriple.pure
      ⟨rfl, hwf, rfl, fun j hj => absurd hj (Nat.not_lt_zero _)⟩).mono
      (Nat.zero_le S.lookupCost) fun _ _ h => h
  · have hprev : i - 1 < i := by omega
    simp only [dpPrefixStep, hi0, ↓reduceIte]
    refine (Memory.FramedTriple.bind_same (c₂ := 0)
      (((S.triple_lookup hv.1 (hv.2.1 ▸ hprev.trans hi)).frame_mono
        (Set.empty_subset (S.region L))).mono le_rfl
        (fun prev t hpt => ?_))).mono (Nat.add_zero _).le fun _ _ h => h
    rcases hpt with ⟨hpr, rfl⟩
    rcases i with _ | n
    · exact absurd rfl hi0
    · exact Memory.FramedTriple.pure ⟨rfl, hwf, by
        rw [hpr, hpref (n + 1 - 1) hprev, Nat.add_sub_cancel, dpPrefixSum_succ], hpref⟩

private def dpPrefixTable (S : StorageBackend)
    (hwrite : ∀ x s, 1 ≤ memoryCost (S.writeProg x) s) :
    Tabulatable S (WordEncoding.encode (α := Unit)) (fun _ => 4) (fun _ => 3)
      (fun _ => 4 * (S.lookupCost + S.writeCost)) (fun _ => dpPrefixSum)
      (fun _ L fr => L.Ok S.toStorageOps fr ∧ L.numEntries = 4 ∧ L.entryBits = 3) :=
  Tabulatable.ofStep S (WordEncoding.encode (α := Unit)) (fun _ => 4) (fun _ => 3)
    (fun _ => S.lookupCost) (fun _ => dpPrefixSum)
    (fun _ L fr => L.Ok S.toStorageOps fr ∧ L.numEntries = 4 ∧ L.entryBits = 3)
    (fun h => h)
    (fun _ hi => dpPrefixSum_lt_eight hi)
    (dpPrefixStep S)
    hwrite
    (dpPrefixStep_realizes S)
    (fun hwf hv hi hpref => dpPrefixStep_triple S hwf hv hi hpref)

private theorem dpPrefixTable_lookup_spec (S : StorageBackend)
    (hwrite : ∀ x s, 1 ≤ memoryCost (S.writeProg x) s)
    (hok : concreteLayout.Ok S.toStorageOps concreteMem.frontier) :
    Memory.FramedTriple 16 concreteMem
      (do
        (dpPrefixTable S hwrite).initProg ((), concreteLayout)
        S.lookupProg (concreteLayout, 3))
      (4 * (S.lookupCost + S.writeCost) + S.lookupCost)
      (S.region concreteLayout)
      fun r t => r = 6 ∧ t.frontier = 10 := by
  refine Memory.FramedTriple.bind_same
    (((dpPrefixTable S hwrite).triple_init concreteMem_wf ⟨hok, rfl, rfl⟩).mono le_rfl ?_)
  intro _ t ⟨hfr, _, hrep⟩
  have hok' : concreteLayout.Ok S.toStorageOps t.frontier := hfr ▸ hok
  exact ((S.triple_lookup hok' (by decide)).frame_mono (Set.empty_subset _)).mono
    le_rfl fun r u ⟨hr, hu⟩ =>
      ⟨hr.trans ((hrep 3 (by decide)).trans (by decide : dpPrefixSum 3 = 6)), hu ▸ hfr⟩

example : Memory.FramedTriple 16 concreteMem
    (do
      (dpPrefixTable StorageBackend.bitPacked StorageBackend.bitPacked_one_le_writeMem).initProg
        ((), concreteLayout)
      StorageBackend.bitPacked.lookupProg (concreteLayout, 3))
    26 (StorageBackend.bitPacked.region concreteLayout)
    fun r t => r = 6 ∧ t.frontier = 10 := by
  have hok : concreteLayout.Ok StorageBackend.bitPacked.toStorageOps concreteMem.frontier := by
    simp [packedWords]
  simpa using dpPrefixTable_lookup_spec StorageBackend.bitPacked
    StorageBackend.bitPacked_one_le_writeMem hok

end CslibFrontierTests.WordRAMFourRussiansTable

end WordRAMFourRussiansTableSection
