/-
Copyright (c) 2026 Stefan Langerman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefan Langerman
-/

module
-- upstream: local-only (tests)

meta import CslibFrontier.Algorithms.WordRAM.MergeSort
meta import CslibFrontier.Algorithms.WordRAM.MergeSort.Local
import CslibFrontier.Algorithms.WordRAM.RadixSort
meta import CslibFrontier.Algorithms.WordRAM.RadixSort
meta import CslibFrontier.Computability.WordRAM.Structured.FastEval

set_option linter.hashCommand false
set_option linter.privateModule false
/-! ## WordRAMLocalMergeSort -/

section WordRAMLocalMergeSortSection

/-! # Executable checks for buffered merge sort with local addresses -/


namespace CslibFrontierTests.WordRAMLocalMergeSort

open Cslib Cslib.WordRAM Cslib.Algorithms.WordRAM.MergeSort

private meta def localResult (keys : List ℕ) : Option (List ℕ × ℕ) :=
  let n := keys.length
  let x := LocalRef.inputState keys
  let x := { x with values := fun a => if a.val < n then x.values a else 99 }
  (Program.Code.eval (Local.instructionSet LocalRef.model (3 * n) 8 11)
    n LocalRef.code x).map fun (x, steps) =>
      (LocalRef.permutation (n := n) x, steps)

private meta def indexedResult (keys : List ℕ) : Option (List ℕ × ℕ) :=
  let n := keys.length
  let x : Data 18 :=
    ⟨fun r => if r = Reg.len then n else if r = Reg.keyBase then 0
      else if r = Reg.permBase then n else if r = Reg.bufBase then 2 * n else 0,
     fun i => keys[i]?.getD 0⟩
  (mergeSortPerm.evalImpl (Nat.log2 (4 * n + 2) + 3) n x).map fun (y, steps) =>
    ((List.range n).map fun i => y.mem (n + i), steps)

private meta def duplicateKeys : List ℕ := [4, 1, 4, 0, 3, 2, 0]

#guard localResult [] == some ([], 6)
#guard localResult [42] == some ([0], 6)
#guard (localResult [1, 1]).map Prod.fst == some [0, 1]
#guard (localResult [1, 0]).map Prod.fst == some [1, 0]
#guard (localResult duplicateKeys).map Prod.fst == some [3, 6, 1, 5, 4, 0, 2]

private meta def agreesAndUsesFewerSteps (keys : List ℕ) : Bool :=
  match localResult keys, indexedResult keys with
  | some (localPerm, localCost), some (indexedPerm, indexedCost) =>
    localPerm == indexedPerm && localCost < indexedCost
  | _, _ => false

private meta def listsOver (alphabet : List ℕ) : ℕ → List (List ℕ)
  | 0 => [[]]
  | m + 1 => (listsOver alphabet m).flatMap fun xs => alphabet.map (· :: xs)

#guard (List.range 7).all fun n => (listsOver [0, 1, 2] n).all agreesAndUsesFewerSteps

private meta def mixed (n : ℕ) : List ℕ :=
  (List.range n).map fun i => ((i * 47 + 11) % 113) % 17

private meta def counts (keys : List ℕ) : Option (ℕ × ℕ) := do
  let (indexedPerm, indexedCost) ← indexedResult keys
  let (localPerm, localCost) ← localResult keys
  if indexedPerm == localPerm then some (indexedCost, localCost) else none

#guard counts [1, 0] == some (86, 11)
#guard counts [0, 1] == some (86, 12)
#guard counts (List.range 32) == some (4078, 3049)
#guard counts (List.range 32).reverse == some (4078, 3129)
#guard counts (mixed 128) == some (23574, 17210)

private meta def compiledRun
    (program : List (PointerMachine.Instr LocalRef.model (Local.layout 8 11))) :
    ℕ → PointerMachine.State LocalRef.model (Local.layout 8 11) →
      PointerMachine.State LocalRef.model (Local.layout 8 11)
  | 0, x => x
  | fuel + 1, x =>
    match PointerMachine.step program x with
    | none => x
    | some y => compiledRun program fuel y

private meta def checksCompiledResult (keys : List ℕ) (expectedBase : ℕ) : Bool :=
  match localResult keys with
    | none => false
    | some (expected, steps) =>
      let n := keys.length
      let c := Local.compile LocalRef.code
      let x := Local.encode (LocalRef.inputState keys)
      let y := compiledRun c.program steps x
      y.pc == c.size && y.heap.length == 3 * n &&
        (y.heap.take n).map (fun cell => cell.data 0) == keys &&
        (match y.ptr LocalRef.resultReg with
          | none => false
          | some base =>
            base == expectedBase &&
              ((y.heap.drop base).take n).map (fun cell => cell.data 0) == expected)

#guard checksCompiledResult duplicateKeys 14
#guard checksCompiledResult [3, 1, 2, 1] 4

private meta def runWordRAM (w : ℕ) (program : Array (Instr .standard 20)) :
    ℕ → ℕ → FastData 20 → ℕ → Option (FastData 20 × ℕ × ℕ)
  | 0, _, _, _ => none
  | fuel + 1, pc, x, steps =>
    match program[pc]? with
    | some (.op o) => do
      let y ← o.evalFast w x
      runWordRAM w program fuel (pc + 1) y (steps + 1)
    | some (.jump t) => runWordRAM w program fuel t x (steps + 1)
    | some (.branch c t) =>
      runWordRAM w program fuel (if c.holdsFast x then t else pc + 1) x (steps + 1)
    | some (.halt i) => some (x, x.reg i, steps + 1)
    | _ => none

private meta def directResult (keys : List ℕ) : Option (List ℕ × ℕ) := do
  let n := keys.length
  let w := Nat.log2 (max (5 * n + 2) (keys.foldl max 0)) + 2
  let input := LocalRef.wordRAMInput keys
  let (y, base, t) ← runWordRAM w LocalRef.wordRAMProgram.toArray (100 * (n + 1) ^ 2)
    input.pc (.ofData input.data) 0
  pure ((List.range n).map (fun i => y.read (base + 2 * i)), t)

#guard (List.range 7).all fun n =>
  (listsOver [0, 1, 2] n).all fun keys =>
    match directResult keys, indexedResult keys with
    | some (direct, t), some (indexed, u) => direct == indexed && t < u + 1
    | _, _ => false

#guard (directResult (mixed 128)).map Prod.snd == some 19865

end CslibFrontierTests.WordRAMLocalMergeSort

end WordRAMLocalMergeSortSection

/-! ## WordRAMRadixSort -/

namespace CslibFrontierTests.WordRAMRadixSort

open Cslib.WordRAM
open Cslib.Algorithms.WordRAM

private meta def observe (w fuel : ℕ) (xs : List ℕ) : Option (List ℕ × List ℕ × ℕ) :=
  (Code.eval w fuel RadixSort.inputCode (Data.init xs)).map fun (y, _) =>
    let m := y.regs Deduplicate.out
    ((List.range m).map (fun i => y.mem (1 + 2 * xs.length + i)),
      (List.range m).map (fun i => y.mem (1 + 3 * xs.length + i)), m)

-- Empty input still executes setup and exits both array scans safely.
/-- info: true -/
#guard_msgs in
#eval decide (observe 3 4 [] = some ([], [], 0))

-- The largest fitting four-bit canonical signed encoding occurs at the key boundary.
/-- info: true -/
#guard_msgs in
#eval decide (observe 4 5 [Signed.encode (-7)] = some ([15], [1], 1))

-- Zero is canonical; a repeated zero is one key with full multiplicity two.
/-- info: true -/
#guard_msgs in
#eval decide (observe 4 5 [0, 0] = some ([0], [2], 1))

-- Counts are full multiplicities, including values above three.
/-- info: true -/
#guard_msgs in
#eval decide (observe 5 6 (List.replicate 4 (Signed.encode (-1))) = some ([3], [4], 1))

-- Positive and negative input integers, repeated keys, and zero in unsigned encoding order.
/-- info: true -/
#guard_msgs in
#eval decide (observe 5 6 (([2, -1, 2, 0, -1] : List ℤ).map Signed.encode) =
  some ([0, 3, 4], [1, 2, 2], 3))

-- Encoding order deliberately differs from signed integer order.
/-- info: true -/
#guard_msgs in
#eval decide (observe 4 5 (([-2, 1, -1] : List ℤ).map Signed.encode) =
  some ([2, 3, 5], [1, 1, 1], 3))

-- Two physical bits cannot address this singleton's count output: layout fit matters.
/-- info: true -/
#guard_msgs in
#eval decide (observe 2 4 [2] = none)

-- Key overflow faults even when the singleton's four-buffer layout fits.
/-- info: true -/
#guard_msgs in
#eval decide (observe 4 5 [16] = none)

-- The assembled program is executed using the ordinary native initial state.
/-- info: true -/
#guard_msgs in
#eval decide ((run 4 RadixSort.program 500 (State.init [4, 3, 3])).map Prod.fst = some 2)

-- The array layout threshold includes zero and small input lengths.
example : RadixSort.layoutWidth 0 = 3 ∧ RadixSort.layoutWidth 2 = 6 := by decide +kernel

-- A bit bound of zero is meaningful exactly when all unsigned keys are zero.
example : RadixSort.passes 0 [0, 0] = [0, 0] ∧
    ¬([2, 0] : List ℕ).Pairwise (· ≤ ·) := by decide +kernel

-- One finite instruction list is used at every input length and word width.
example : RadixSort.program.length = 81 := by decide +kernel

/-- Direct witness for `Deduplicate.Count.exec` at width `w = 4`, exercising `Fits 4` on the run
key `3`, the terminating word `5`, and the flag constant `1`, while `16` fails `Fits 4` and `1`
fails `Fits 0`. -/
example :
    let x : Data 16 :=
      (((((((Data.init [3, 3, 5]).set Deduplicate.len 3).set Deduplicate.src 1).set
        Deduplicate.idx 0).set Deduplicate.key 3).set Deduplicate.count 0).set
        Deduplicate.active 1).set Deduplicate.one 1
    (∃ y, ExecWithin 4 Deduplicate.Count.code x y 26 ∧
      y.regs Deduplicate.idx = 2 ∧ y.regs Deduplicate.count = 2) ∧
    ¬Fits 4 16 ∧ ¬Fits 0 1 := by
  intro x
  obtain ⟨y, hy, hidx, hcnt, -⟩ :=
    Deduplicate.Count.exec (w := 4) (s := 1) (n := 3) (start := 0) (stop := 2) (k := 3) x
      rfl rfl rfl rfl rfl rfl rfl (by decide) (by decide)
      (fun j hlo hhi => by interval_cases j <;> rfl)
      (fun _ => by decide) (by decide) (by decide) (fun _ => by decide) (by decide)
  exact ⟨⟨y, hy, hidx, hcnt⟩, by decide, by decide⟩

/-- Direct witness for `Deduplicate.exec` at width `w = 4` on `[2, 2, 7]` with explicit
`∀ v ∈ xs, Fits 4 v` word bounds. -/
example :
    let xs : List ℕ := [2, 2, 7]
    let x : Data 16 :=
      ((((Data.init xs).set Deduplicate.len 3).set Deduplicate.src 1).set
        Deduplicate.keys 4).set Deduplicate.counts 7
    ∃ y rs, ExecWithin 4 Deduplicate.code x y 92 ∧
      Deduplicate.RunEncoding xs rs ∧ y.regs Deduplicate.out = rs.length ∧
      Block.HoldsList 4 (rs.map Prod.fst) y.mem := by
  intro xs x
  obtain ⟨y, rs, hy, hrs, hout, hkeys, -⟩ :=
    Deduplicate.exec (w := 4) (s := 1) (base := 4) xs x rfl rfl rfl rfl
      (fun i => by fin_cases i <;> rfl) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  exact ⟨y, rs, hy, hrs, hout, hkeys⟩

/-- Direct witness for `RadixSort.Scan.exec` at width `w = 4`, exercising `Fits 4` on bit index
`b = 1`, tag `t = 1`, and constant `2`, alongside the `w = 1` boundary `¬Fits 1 2`. -/
example :
    let xs : List ℕ := [3, 4, 7]
    let x : Data 16 :=
      ((((((((Data.init xs).set RadixSort.len 3).set RadixSort.src 1).set
        RadixSort.dst 4).set RadixSort.bit 1).set RadixSort.tag 1).set
        RadixSort.one 1).set RadixSort.two 2).set RadixSort.out 0
    (∃ y, ExecWithin 4 RadixSort.Scan.code x y 36 ∧
      Block.HoldsList 4 [3, 7] y.mem ∧ y.regs RadixSort.out = 2) ∧ ¬Fits 1 2 := by
  intro xs x
  obtain ⟨y, hy, hdst, -, hout, -⟩ :=
    RadixSort.Scan.exec (w := 4) (s := 1) (d := 4) (b := 1) (t := 1) xs [] x
      rfl rfl rfl rfl rfl rfl rfl rfl
      (fun i => by fin_cases i <;> rfl) (Block.holdsList_nil _ _) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  exact ⟨⟨y, hy, by simpa [xs, RadixSort.select, RadixSort.digit] using hdst,
    by simpa [xs, RadixSort.select, RadixSort.digit] using hout⟩, by decide⟩

end CslibFrontierTests.WordRAMRadixSort
