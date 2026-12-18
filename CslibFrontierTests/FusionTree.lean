/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

-- upstream: local-only (tests)
-- Non-module: `simp`/`decide` unfolds internal `FusionTree` layout and tree definitions.

import CslibFrontier.Computability.WordRAM.Multiword
import CslibFrontier.Computability.WordRAM.PackedCount
import CslibFrontier.DataStructure.FusionTree.Capacity
import CslibFrontier.DataStructure.FusionTree.Correction
import CslibFrontier.DataStructure.FusionTree.Multiplier
import CslibFrontier.DataStructure.FusionTree.Tree
import CslibFrontier.DataStructure.FusionTree.WordRAM.Binary
import CslibFrontier.DataStructure.FusionTree.WordRAM.Boundary
import CslibFrontier.DataStructure.FusionTree.WordRAM.Compress
import CslibFrontier.DataStructure.FusionTree.WordRAM.LowerRank
import CslibFrontier.DataStructure.FusionTree.WordRAM.MSB
import CslibFrontier.DataStructure.FusionTree.WordRAM.Model
import CslibFrontier.DataStructure.FusionTree.WordRAM.Neighbors
import CslibFrontier.DataStructure.FusionTree.WordRAM.Packed
import CslibFrontier.DataStructure.FusionTree.WordRAM.Parameters
import CslibFrontier.DataStructure.FusionTree.WordRAM.ReadHeader
import CslibFrontier.DataStructure.FusionTree.WordRAM.Static
import CslibFrontier.DataStructure.FusionTree.XorCorrection

/-!
# Fusion tree tests

Consolidated executable WordRAM, sketch-compression, serialization, and static-query tests for
`CslibFrontier.DataStructure.FusionTree`.
-/

-- Nonvacuity of the fusion branch uses 512-bit physical words.
set_option exponentiation.threshold 512

open Cslib.BitString
open Cslib.DataStructure.FusionTree
open Cslib.WordRAM

namespace CslibFrontierTests.FusionTree

/-! ### 1. Sketching, rank correction, functional tree, and packed-count fragments -/

section Core

example : relevantBits 0 (fun i : Fin 0 => i.elim0) = ∅ ∧
    relevantBits 0 (fun _ : Fin 1 => 0) = ∅ ∧
    relevantBits 6 ![16, 17, 19, 27] = {0, 1, 3} := by decide

-- The original sketch gives the wrong query rank; correction returns the true rank.
example : sketchRank 4 ![0, 2, 12, 15] 5 = 1 ∧
    correctedRank 4 ![0, 2, 12, 15] 5 = 2 := by
  have hbits : relevantBits 4 ![0, 2, 12, 15] = {1, 3} := by decide
  have hsort : ({1, 3} : Finset ℕ).sort (· ≤ ·) = [1, 3] := by simp [Finset.sort_insert]
  constructor
  · simp only [sketchRank, hbits, sketch, hsort, upperRank, projectBits]
    decide
  · rw [correctedRank_eq_upperRank (by decide) (by decide) (by decide)]
    unfold upperRank
    decide

example : correctedRank 4 ![2, 12, 15] 0 = 0 ∧
    correctedRank 4 ![0, 2, 12, 15] 0 = 1 ∧
    correctedRank 4 ![0, 2, 12, 15] 12 = 3 ∧
    correctedRank 4 ![0, 2, 12, 15] 15 = 4 ∧
    correctedRank 0 (fun i : Fin 0 => i.elim0) 0 = 0 := by
  refine ⟨?_, ?_, ?_, ?_, by decide⟩ <;>
    rw [correctedRank_eq_upperRank (by decide) (by decide) (by decide)] <;>
    unfold upperRank <;> decide

example : Function.Injective (fun p : Fin 2 × Fin 2 => (![0, 3] p.1) + (![4, 8] p.2)) ∧
    approximateSketch 4 ![0, 3] ![4, 8] 9 = 129 ∧
    approximateSketch 4 ![0, 3] ![4, 8] 8 = 128 ∧
    approximateSketch 4 ![0, 3] ![4, 8] 1 = 1 := by decide

example : Tree.predecessor 5 (Tree.build 3 []) = none ∧
    Tree.predecessor 8 (Tree.build 3 [2, 4, 7, 9, 13]) = some 7 ∧
    Tree.predecessor 0 (Tree.build 2 [2, 4, 7, 9, 13]) = none ∧
    Tree.predecessor 13 (Tree.build 4 [2, 4, 7, 9, 13]) = some 13 := by
  simp [Tree.build, Tree.buildAux, Tree.join, Tree.chunks, Tree.predecessor,
    Tree.selectChild, Tree.minimum, Tree.keys, Tree.listPredecessor, Nat.clog, Nat.clog.go,
    List.splitLengths, List.take, List.drop, Option.or]

private def flags (i : ℕ) : Bool := decide (i = 0 ∨ i = 2)

private def countData : Data 5 :=
  ⟨![Cslib.BitString.packRadix 4 3 (fun i => (flags i).toNat),
      Cslib.BitString.packRadix 4 3 (fun _ => 1), 4 ^ 2, 4, 0], fun _ => 0⟩

example : (PackedCount.code.eval 12 0 countData).map
    (fun p => (p.1.regs 4, p.2)) = some (2, 3) ∧
    (Multiword.LimbUpdate.program.eval 3 0
      ⟨![1, 1, 1, 1, 2, 0, 0], fun _ => 0⟩).map
      (fun p => (p.1.regs 6, p.1.regs 3, p.2)) = some (1, 1, 5) := by decide

end Core

/-! ### 2. Layout parameters, serialization, and header reads -/

section Layout

open Cslib.DataStructure.FusionTree.WordRAM

private theorem sample_bound (i : Fin 2) : (![2, 9] i) < 2 ^ 512 := by
  have hsmall : (![2, 9] i) < 2 ^ 4 := by fin_cases i <;> decide
  exact hsmall.trans_le (Nat.pow_le_pow_right (n := 2) (i := 4) (j := 512)
    (by decide) (by decide))

private noncomputable def sample : NodeParameters 512 ![2, 9] :=
  NodeParameters.choose (by decide) (by decide) sample_bound (by decide) (by decide)

example (i : Fin 15) : Fits 512 (sample.words i) :=
  sample.words_fit (by decide) (by decide) sample_bound (by decide) (by decide) i

private def tree : Tree := .node 0 [.leaf [0], .leaf [7]]
private def zeroParameters : Parameters := fun _ _ => 0

example : Tree.Valid 2 tree ∧ span tree = 58 := by
  exact ⟨by simp [tree, Tree.Valid, Tree.keys], by simp [tree, span, headerWords]⟩

example : [50, 51, 52, 53].map (memory zeroParameters tree 32) = [0, 54, 7, 72] := by
  have h : Block.HoldsList 32 (encode zeroParameters 32 tree)
      (memory zeroParameters tree 32) := rep_memory zeroParameters tree 32
  have hread (i : Fin 4) : memory zeroParameters tree 32 (50 + i.val) = ![0, 54, 7, 72] i := by
    have hi := h.get (18 + i.val) (by fin_cases i <;> decide)
    fin_cases i <;>
      simpa [tree, encode, encodeForest, header, zeroParameters, List.ofFn_succ,
        headerWords, childTable, childAddress, span, Tree.minimum] using hi
  exact congrArg (fun f : Fin 4 → ℕ => [f 0, f 1, f 2, f 3]) (funext hread)

example : decode 3 (memory zeroParameters tree 32) 32 = tree :=
  decode_encode (by simp [tree, Tree.Valid, Tree.keys] : Tree.Valid 2 tree)
    (by simp [tree, Cslib.DataStructure.FusionTree.Tree.height]) zeroParameters 32

private def headerInput : Data 21 :=
  ⟨fun i => if i = 0 then 32 else 127, memory zeroParameters tree 32⟩

example : (ReadHeaderProgram.code.eval 7 0 headerInput).map
    (fun (y, t) => (y.regs 0, y.regs 1, y.regs 2, y.regs 3, y.regs 18, t)) =
      some (32, 1, 2, 0, 0, 54) := by decide

end Layout

/-! ### 3. WordRAM fragments (rank, boundary, compress, MSB, neighbors, binary fallback) -/

section RAM

open Cslib.DataStructure.FusionTree.WordRAM

private def sketches (i : ℕ) : ℕ := if i = 0 then 0 else 2

private def rankInput (q : ℕ) : Data 10 :=
  ⟨![q, packedNode 2 3 (fun i => 3 - sketches i), queryMultiplier 2 3,
    guardMask 2 3, 2, 2 ^ 6, 8, 3, 77, 99], fun a => a + 10⟩

private def lowerInput (q : ℕ) : Data 10 :=
  ⟨![q, packedNode 2 3 sketches, queryMultiplier 2 3, guardMask 2 3,
    2, 2 ^ 6, 8, 3, 77, 99], fun a => a + 10⟩

example :
    (RankProgram.code.eval 18 0 (rankInput 0)).map (fun (y, t) => (y.regs 9, t)) = some (1, 8) ∧
    (RankProgram.code.eval 18 0 (rankInput 2)).map (fun (y, t) => (y.regs 9, t)) = some (3, 8) ∧
    (RankProgram.code.eval 18 0 (rankInput 3)).map (fun (y, t) => (y.regs 9, t)) = some (3, 8) ∧
    (LowerRankProgram.code.eval 18 0 (lowerInput 0)).map (fun (y, t) => (y.regs 9, t)) =
      some (0, 8) ∧
    (LowerRankProgram.code.eval 18 0 (lowerInput 2)).map (fun (y, t) => (y.regs 9, t)) =
      some (1, 8) ∧
    (LowerRankProgram.code.eval 18 0 (lowerInput 3)).map (fun (y, t) => (y.regs 9, t)) =
      some (3, 8) ∧
    (BoundaryProgram.code.eval 4 0
      ⟨![15, 3, 91, 91, 91, 91, 91, 91, 91, 91], fun _ => 7⟩).map
      (fun (y, t) => (y.regs 7, y.regs 8, y.regs 9, t)) = some (7, 8, 1, 10) ∧
    (BoundaryProgram.code.eval 1 0
      ⟨![0, 0, 0, 0, 0, 0, 0, 0, 0, 0], fun _ => 0⟩).map
      (fun (y, t) => (y.regs 7, y.regs 8, y.regs 9, t)) = some (0, 1, 0, 10) := by decide

private def compressionInput (w q C M D : ℕ) : Data 21 :=
  ⟨fun i =>
    if i = 7 then M % Multiword.radix w
    else if i = 8 then M / Multiword.radix w % Multiword.radix w
    else if i = 9 then M / Multiword.radix w / Multiword.radix w % Multiword.radix w
    else if i = 16 then q
    else if i = 17 then C
    else if i = 18 then D
    else if i = 19 then w - 2 * (w / 2)
    else 2 ^ w - 1,
    fun a => (a + 1) % 2 ^ w⟩

private def neighborInput (q t : ℕ) : Data 17 :=
  ⟨![q, t, 3, 10, 2, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99],
    fun a => if a = 10 then 2 else if a = 12 then 6 else if a = 14 then 9 else 0⟩

private def binaryInput (q : ℕ) : Data 1024 :=
  ⟨fun i => if i = 0 then q else 0,
    fun a => if a = 18 then 2 else if a = 20 then 9 else 0⟩

example :
    (CompressProgram.code.eval 25 0
      (compressionInput 25 (2 ^ 25 - 1) 9 (2 ^ 25 + 2 ^ 32) 1025)).map
      (fun (y, t) => (y.regs 20, t, y.regs 16, y.mem 123)) =
        some (1025, 94, 2 ^ 25 - 1, 124) ∧
    (CompressProgram.code.eval 2 0 (compressionInput 2 3 3 7 1)).map
      (fun (y, t) => (y.regs 20, t)) = some (1, 94) ∧
    (MSB.widthMSB 0 0 = 0 ∧ MSB.widthMSB 1 1 = 0 ∧
      MSB.widthMSB 17 (2 ^ 16 + 1) = 16 ∧ MSB.widthMSB 7 65 = 6) ∧
    (NeighborProgram.code.eval 4 0 (neighborInput 0 0)).map
      (fun (y, t) => (y.regs 14, y.regs 15, y.regs 16, t)) = some (2, 2, 0, 18) ∧
    (NeighborProgram.code.eval 4 0 (neighborInput 7 1)).map
      (fun (y, t) => (y.regs 14, y.regs 15, y.regs 16, t)) = some (6, 1, 1, 17) ∧
    (NeighborProgram.code.eval 4 0 (neighborInput 15 3)).map
      (fun (y, t) => (y.regs 14, y.regs 15, y.regs 16, t)) = some (9, 6, 2, 18) ∧
    Cslib.DataStructure.FusionTree.xorCorrectedRank 4 ![0, 2, 12, 15] 5 = 2 ∧
    (Cslib.DataStructure.FusionTree.branching 511 = 2 ∧
      Cslib.DataStructure.FusionTree.branching 512 = 2) ∧
    (BinaryNodeProgram.code.eval 6 0 (binaryInput 1)).map
      (fun (y, t) => (y.regs 2, t)) = some (0, 8) ∧
    (BinaryNodeProgram.code.eval 6 0 (binaryInput 2)).map
      (fun (y, t) => (y.regs 2, t)) = some (1, 10) ∧
    (BinaryNodeProgram.code.eval 6 0 (binaryInput 9)).map
      (fun (y, t) => (y.regs 2, t)) = some (2, 11) := by
  refine ⟨by decide, by decide, ?_, by decide, by decide, by decide, ?_, by decide,
    by decide, by decide, by decide⟩
  · refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [MSB.widthMSB_eq_log2 (by decide)] <;> decide
  · rw [Cslib.DataStructure.FusionTree.xorCorrectedRank_eq_upperRank
      (by decide) (by decide) (by decide)]
    unfold Cslib.DataStructure.FusionTree.upperRank
    decide

-- Boundary witnesses: `parallelCompare_exec` at `n = 1` (`(b + 1) * n = w = 3`) and
-- `NeighborProgram.exec` at `n = 1` (where `(n - 1) * d = 0`, exercising `hd : Fits w d`).
example :
    let x : Data 5 :=
      ⟨![2, packedNode 2 1 (fun _ => 1), queryMultiplier 2 1, 0, 0], fun _ => 0⟩
    Exec 3 parallelCompareCode x (parallelCompareResult x 2 1 (fun _ => 1) 2) 2 ∧
      ∀ i, Fits 3 ((parallelCompareResult x 2 1 (fun _ => 1) 2).regs i) :=
  parallelCompare_exec (w := 3) (b := 2) (n := 1) (q := 2) (fun _ => 1) _
    (by decide) (fun _ _ => by decide) (by decide) (by decide) rfl rfl rfl

example :
    let x : Data 17 :=
      ⟨![5, 0, 1, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], fun a => if a = 4 then 9 else 0⟩
    ExecWithin 4 NeighborProgram.code x (NeighborProgram.result x 5 1 0 4 2) 18 ∧
      (NeighborProgram.result x 5 1 0 4 2).mem = x.mem ∧
      ∀ i, Fits 4 ((NeighborProgram.result x 5 1 0 4 2).regs i) :=
  NeighborProgram.exec (w := 4) (q := 5) (n := 1) (t := 0) (a := 4) (d := 2) _
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun _ hi => by rw [Nat.lt_one_iff.mp hi]; decide)
    rfl rfl rfl rfl rfl

end RAM

/-! ### 4. Complete static query executions -/

section Query

open Cslib.DataStructure.FusionTree.WordRAM
open Cslib.DataStructure.FusionTree.WordRAM.QueryProgram

private def smallInput (xs : List ℕ) (q : ℕ) : Data registers :=
  ⟨fun i => if i = query then q else if i = pointer then 32 else 0,
    memory (fun _ _ => 0) (Tree.build (branching 16) xs) 32⟩

private theorem built3 : Tree.build (branching 16) [3, 8, 15] =
    .node 3 [.node 3 [.leaf [3], .leaf [8]], .leaf [15]] := by
  rw [show branching 16 = 2 from by decide]
  simp [Tree.build, Tree.buildAux, Tree.join, Tree.chunks, Tree.keys,
    Nat.clog, Nat.clog.go, List.splitLengths, List.take, List.drop]

private theorem built4 : Tree.build (branching 16) [0, 3, 8, 15] =
    .node 0 [.node 0 [.leaf [0], .leaf [3]], .node 8 [.leaf [8], .leaf [15]]] := by
  rw [show branching 16 = 2 from by decide]
  simp [Tree.build, Tree.buildAux, Tree.join, Tree.chunks, Tree.keys,
    Nat.clog, Nat.clog.go, List.splitLengths, List.take, List.drop]

example :
    ((code 16).eval 16 5 (smallInput [] 0)).map (fun yn => answer yn.1) = some none ∧
    ((code 16).eval 16 5 (smallInput [0] 0)).map (fun yn => answer yn.1) = some (some 0) ∧
    ((code 16).eval 16 5 (smallInput [3] 2)).map (fun yn => answer yn.1) = some none ∧
    ((code 16).eval 16 5 (smallInput [3] 3)).map (fun yn => answer yn.1) = some (some 3) ∧
    ((code 16).eval 16 5 (smallInput [3, 8, 15] 0)).map (fun yn => answer yn.1) = some none ∧
    ((code 16).eval 16 5 (smallInput [0, 3, 8, 15] 0)).map (fun yn => answer yn.1) =
      some (some 0) := by
  refine ⟨by decide, by decide, by decide, by decide, ?_, ?_⟩
  · dsimp only [smallInput]; rw [built3]; decide
  · dsimp only [smallInput]; rw [built4]; decide

private theorem large_arena : ArenaFits 512 32 (Tree.build (branching 512) [0, 1, 2]) := by
  apply arenaFits_build_of_bound (two_le_branching 512)
  have hs : 32 + 126 * ([0, 1, 2] : List ℕ).length + 18 < 2 ^ 9 := by decide
  exact hs.trans (Nat.pow_lt_pow_right (a := 2) (m := 9) (n := 512)
    (by decide) (by decide))

private theorem large_keys : ∀ k ∈ ([0, 1, 2] : List ℕ), Fits 512 k := by
  intro k hk
  have hle : k ≤ 2 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hk; omega
  have hlt : k < 2 ^ 9 := by omega
  exact hlt.trans (Nat.pow_lt_pow_right (a := 2) (m := 9) (n := 512)
    (by decide) (by decide))

private def sampleSet : Finset ℕ := {15, 0, 8, 3}

example :
    ((initial 512 [0, 1, 2] 32 1).Bounded 512 ∧
      ∃ y k, k + 1 ≤ 3100000 * (Nat.log 512 3 + 1) ∧
        Executes 512 (program 512) ⟨0, initial 512 [0, 1, 2] 32 1⟩ (y.regs value) (k + 1) ∧
        answer y = some 1) ∧
    ((Static.initial 16 sampleSet 32 7).Bounded 16 ∧
      ∃ y k, k + 1 ≤ 3100000 * (Nat.log 16 sampleSet.card + 1) ∧
        Executes 16 (program 16) ⟨0, Static.initial 16 sampleSet 32 7⟩
          (y.regs value) (k + 1) ∧ answer y = some 3) := by
  refine ⟨?_, ?_⟩
  · have hq : Fits 512 1 := fits_one (by decide)
    obtain ⟨hb, _, y, k, htime, _, he, hy⟩ :=
      query_spec (by decide : 2 ≤ 512) (by decide) large_keys large_arena hq
    refine ⟨hb, y, k, htime, he, ?_⟩
    apply (answer_some_iff (by decide) hy).mpr
    simp
  · obtain ⟨hb, _, y, k, ht, _, he, hp, _, _⟩ :=
      Static.query_spec (w := 16) (base := 32) (q := 7) sampleSet
        (by decide) (by decide) (Static.arenaFits_of_bound sampleSet (by decide)) (by decide)
    refine ⟨hb, y, k, ht, he, hp.trans ?_⟩
    decide

end Query

end CslibFrontierTests.FusionTree
