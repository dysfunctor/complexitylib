/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.CircuitDagChecker
public import CslibFrontier.Computability.WordRAM.Trace.AugmentedPublicGraph
import all CslibFrontier.Computability.WordRAM.Trace.PublicBuses
import all CslibFrontier.Computability.WordRAM.Trace.PublicWiring
import all CslibFrontier.Computability.WordRAM.Trace.PublicControl
import all CslibFrontier.Computability.WordRAM.Trace.PublicClock
import all CslibFrontier.Computability.WordRAM.Trace.OutputBuses
import all CslibFrontier.Computability.WordRAM.Trace.EventOutput
import all CslibFrontier.Computability.WordRAM.Trace.PublicGraph
import all CslibFrontier.Computability.WordRAM.Trace.AugmentedWriterGraph
import all CslibFrontier.Computability.WordRAM.Trace.AugmentedPublicGraph
import all CslibFrontier.Computability.WordRAM.Trace.CircuitDagWireClock
import all CslibFrontier.Computability.WordRAM.Trace.CircuitDagWireAdvice
import all CslibFrontier.Computability.WordRAM.Trace.CircuitDagChecker

/-!
# Full `Dag` reification of `augmentedGraphCircuit`

This module reifies the entire augmented public circuit `PublicCount.augmentedGraphCircuit` into
an `AugDag` of size `O(log N)` nodes (independent of the trace length `t` and advice length),
preserving `Dag.ChildrenEarlier`, `Dag.WiresBounded`, and `Dag.Realizes`
(input count and raw gate-code equality).

All per-clock leaf circuit codes and ROM field lists are packaged in the pure-data structure
`ClockLeaves`, and the advice memory checker is parameterized by an explicit slice
`(adviceLen, base, addrsSlice, valsSlice)`. Setting `base = 0` and the full advice lists yields
`augmentedDag`, whose root code equals `(PublicCount.augmentedGraphCircuit ...).code`; setting
any contiguous slice yields `augmentedDagSlice` with the exact same node layout, arities, and
cache, differing only at the single advice-substitution node `augmentedDagAdviceSubIdx`.

## Main definitions

* `DagWires.emitterPinsExpr`, `DagWires.advicePrefixSliceExpr`, `DagWires.adviceSubstSliceExpr`.
* `ClockLeaves`, `ClockLeaves.ofFamilies`.
* `augmentedDagSlice`, `augmentedDag`, `augmentedDagAdviceSubIdx`.

## Main results

* `augmentedDagSlice_valid`: `ChildrenEarlier` and `WiresBounded` hold for any advice slice.
* `augmentedDag_realizes`, `augmentedDag_rootCode`: `augmentedDag` realizes
  `PublicCount.augmentedGraphCircuit` with exact code equality.
* `augmentedDagSlice_full_eq`: the full slice recovers `augmentedDag`.
-/

@[expose] public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.DagWires

open Circuits Circuits.Boolean WireExpr OutputBuses EventOutput

/-- Arithmetic description of `EventOutput.emitterPins r w k`. -/
def emitterPinsExpr (r w k : ℕ) : WireExpr :=
  cond 0 k (shiftE (actionWidth r w)) idE

theorem nondeg_emitterPinsExpr (r w k : ℕ) : (emitterPinsExpr r w k).Nondeg := by
  simp [emitterPinsExpr, Nondeg]

theorem fanout_emitterPinsExpr (r w k : ℕ) :
    (emitterPinsExpr r w k).fanout = 2 := by
  simp [emitterPinsExpr, WireExpr.fanout]

private theorem eval_emitterPinsExpr (r w k : ℕ) (i : Fin (k + packetWidth w)) :
    (emitterPinsExpr r w k).eval i.val = (emitterPins r w k i).val := by
  rw [emitterPins_val, emitterPinsExpr]
  by_cases hi : i.val < k
  · rw [ite_eq_left hi, eval_cond_zero_of_lt hi, eval_affine]
    omega
  · have hle : k ≤ i.val := Nat.not_lt.mp hi
    rw [ite_eq_right hi, show i.val = k + (i.val - k) by omega, eval_cond_zero_add, eval_affine]
    omega

/-- Sliced version of `advicePrefixExpr`, reading advice entries from `[base, base + len)` while
keeping the total advice count `adviceLen` fixed. -/
def advicePrefixSliceExpr (a w Z adviceLen base : ℕ)
    (addrsSlice valsSlice : List ℕ) : SubstExpr :=
  let raw := (a + w) + 1
  .cond 0 ((Z + adviceLen) * raw)
    (.cond 0 (Z * raw) (.const false)
      (.cond raw 1 (.const true)
        (.cond raw a (.adv base addrsSlice (divE raw) (a - 1) (modE raw))
          (.adv base valsSlice (divE raw) (w - 1) (modE raw)))))
    (.inp idE)

/-- Sliced version of `adviceSubstExpr`. -/
def adviceSubstSliceExpr (a w adviceLen n base : ℕ)
    (addrsSlice valsSlice : List ℕ) : SubstExpr :=
  let d := Nat.clog 2 (adviceLen + n)
  .bind (recordExpr d a w)
    (advicePrefixSliceExpr a w (2 ^ d - (adviceLen + n)) adviceLen base addrsSlice valsSlice)

theorem nondeg_adviceSubstSliceExpr (a w adviceLen n base : ℕ)
    (addrsSlice valsSlice : List ℕ) :
    (adviceSubstSliceExpr a w adviceLen n base addrsSlice valsSlice).Nondeg := by
  simp [adviceSubstSliceExpr, recordExpr, advicePrefixSliceExpr, SubstExpr.Nondeg, Nondeg]

theorem adviceSubstSliceExpr_full {a w : ℕ} (n : ℕ)
    (advice : List (Fin (2 ^ a) × Fin (2 ^ w))) :
    adviceSubstSliceExpr a w advice.length n 0
        (advice.map (·.1.val)) (advice.map (·.2.val)) =
      adviceSubstExpr n advice := by
  simp [adviceSubstSliceExpr, advicePrefixSliceExpr, adviceSubstExpr, advicePrefixExpr]

private theorem advicePrefixSliceExpr_inl_lt (a w Z adviceLen n base : ℕ)
    (addrsSlice valsSlice : List ℕ) {j p : ℕ} (hj : j < (Z + adviceLen + n) * ((a + w) + 1))
    (he : (advicePrefixSliceExpr a w Z adviceLen base addrsSlice valsSlice).eval j = .inl p) :
    p < n * ((a + w) + 1) := by
  unfold advicePrefixSliceExpr at he
  dsimp only at he
  rw [SubstExpr.eval_cond] at he
  by_cases hlt : j < (Z + adviceLen) * ((a + w) + 1)
  · simp only [Nat.mod_zero, hlt, ↓reduceIte] at he
    rw [SubstExpr.eval_cond] at he
    by_cases hz : j < Z * ((a + w) + 1)
    · simp [hz] at he
    · simp only [Nat.mod_zero, hz, ↓reduceIte] at he
      rw [SubstExpr.eval_cond] at he
      split_ifs at he
      · cases he
      · rw [SubstExpr.eval_cond] at he
        split_ifs at he <;> cases he
  · simp only [Nat.mod_zero, hlt, ↓reduceIte, SubstExpr.eval_inp, eval_affine,
      Sum.inl.injEq] at he
    rw [Nat.add_mul] at hj
    omega

theorem adviceSubstSliceExpr_inl_lt (a w adviceLen n base : ℕ)
    (addrsSlice valsSlice : List ℕ) (o : ℕ)
    (ho : o < BitonicSort.arity (Nat.clog 2 (adviceLen + n)) *
      ((a + Nat.clog 2 (adviceLen + n)) + ((a + (w + w)) + 1)))
    (p : ℕ)
    (he : (adviceSubstSliceExpr a w adviceLen n base addrsSlice valsSlice).eval o = .inl p) :
    p < n * ((a + w) + 1) := by
  set d := Nat.clog 2 (adviceLen + n)
  set RW := (a + d) + ((a + (w + w)) + 1)
  set raw := (a + w) + 1
  unfold adviceSubstSliceExpr at he
  dsimp only at he
  rw [SubstExpr.eval_bind] at he
  rcases hr : (recordExpr d a w).eval o with q | b
  · rw [hr] at he
    have hq : q < 2 ^ d * raw := by
      have ho' : o < BitonicSort.arity d * RW := ho
      have hev := eval_recordExpr d a w ⟨o, ho'⟩
      rw [hr] at hev
      cases hsrc : Probe.recordSources d a w ⟨o, ho'⟩ with
      | inl x =>
        rw [hsrc, Sum.map_inl] at hev
        have hx := x.isLt
        injection hev with hxq
        rw [hxq]
        exact hx
      | inr b' =>
        rw [hsrc, Sum.map_inr] at hev
        cases hev
    have hpow : adviceLen + n ≤ 2 ^ d := Nat.le_pow_clog (by decide) _
    have hsum : (2 ^ d - (adviceLen + n)) + adviceLen + n = 2 ^ d := by omega
    rw [← hsum] at hq
    exact advicePrefixSliceExpr_inl_lt a w (2 ^ d - (adviceLen + n)) adviceLen n base
      addrsSlice valsSlice hq he
  · rw [hr] at he
    cases he

end Cslib.WordRAM.RegisterTrace.Compiler.DagWires

namespace Cslib.WordRAM.RegisterTrace.Compiler

open Circuits Circuits.Boolean Circuits.Boolean.WireExpr
open BinaryChoice Jobs Jobs.Writer PublicControl RowAdjacency
open PublicWiring PublicBuses OutputBuses PublicClock EventOutput PublicCount

/-- Raw Boolean gate code stored in leaf `DagNode`s. -/
abbrev RawCode := List (Circuits.Boolean.Op × List ℕ) × List ℕ

/-- Pure-data bundle holding the per-clock leaf circuit codes and ROM field lists. -/
structure ClockLeaves where
  /-- Leaf code for `addr.circuitry (p.length, k)`. -/
  addrCode : RawCode
  /-- Leaf code for `family.circuitry r w`. -/
  familyCode : RawCode
  /-- Leaf code for `alu.circuitry r w`. -/
  aluCode : RawCode
  /-- Leaf code for `OutputBuses.allInputs r w k`. -/
  allInputsCode : RawCode
  /-- Leaf code for `sel.circuitry (0, k)`. -/
  selCode : RawCode
  /-- Leaf code for `cmp.circuitry r k`. -/
  cmpCode : RawCode
  /-- Leaf code for `emit.circuitry w k`. -/
  emitCode : RawCode
  /-- Instruction count `p.length`. -/
  progLen : ℕ
  /-- Table of `2 ^ pcBits progLen` opcode values. -/
  opcodes : List ℕ
  /-- Table of `2 ^ pcBits progLen` first operands. -/
  argsA : List ℕ
  /-- Table of `2 ^ pcBits progLen` second operands. -/
  argsB : List ℕ
  /-- Table of `2 ^ pcBits progLen` third operands. -/
  argsC : List ℕ

/-- Populate `ClockLeaves` from concrete uniform circuit families and program `p`. -/
def ClockLeaves.ofFamilies (emit : EventOutput.Family) (addr : AddressFamily)
    (sel : SelectFamily) (cmp : RowAdjacency.Family) (family : PublicControl.Family)
    (alu : ExactArithmetic.Family) {r : ℕ} (w k : ℕ)
    (p : List (Instruction .exact r)) : ClockLeaves :=
  let sources := 2 ^ pcBits p.length
  { addrCode := (addr.circuitry (p.length, k)).code
    familyCode := (family.circuitry r w).code
    aluCode := (alu.circuitry r w).code
    allInputsCode := (OutputBuses.allInputs r w k).code
    selCode := (sel.circuitry (0, k)).code
    cmpCode := (cmp.circuitry r k).code
    emitCode := (emit.circuitry w k).code
    progLen := p.length
    opcodes := (List.range sources).map fun s => (fields p[s]?).opcode.val
    argsA := (List.range sources).map fun s => (fields p[s]?).a
    argsB := (List.range sources).map fun s => (fields p[s]?).b
    argsC := (List.range sources).map fun s => (fields p[s]?).c }

/-- Pure-data version of `compactLookupSubstExpr`. -/
def compactLookupSubstExprRaw (w ticks progLen : ℕ)
    (opcodes argsA argsB argsC : List ℕ) : SubstExpr :=
  let k := pcBits progLen
  let v := 5 + (w + (w + w))
  let R := k + 1 + v
  let sources := 2 ^ k
  let queryKey : SubstExpr :=
    if k = 0 then .const false else .inp (digits R (affine k 0) idE)
  let queryRow : SubstExpr :=
    .cond R k queryKey (.cond R 1 (.const true) (.const false))
  let sourceVal : SubstExpr :=
    .cond R 5 (.advLsb 0 opcodes (divE R) (modE R))
      (.cond R w (.advLsb 0 argsA (divE R) (modE R))
        (.cond R w (.advLsb 0 argsB (divE R) (modE R))
          (.advLsb 0 argsC (divE R) (modE R))))
  let sourceRow : SubstExpr :=
    .cond R k (.bitLsb (divE R) (modE R)) (.cond R 1 (.const false) sourceVal)
  let padRow : SubstExpr :=
    .cond R k (.const false) (.cond R 1 (.const true) (.const false))
  .cond 0 (ticks * R) queryRow (.cond 0 (sources * R) sourceRow padRow)

theorem nondeg_compactLookupSubstExprRaw (w ticks progLen : ℕ)
    (opcodes argsA argsB argsC : List ℕ) :
    (compactLookupSubstExprRaw w ticks progLen opcodes argsA argsB argsC).Nondeg := by
  unfold compactLookupSubstExprRaw
  dsimp only
  by_cases hk : pcBits progLen = 0
  · simp [hk, SubstExpr.Nondeg]
  · simp [hk, SubstExpr.Nondeg, WireExpr.Nondeg]; omega

theorem compactLookupSubstExprRaw_ofFamilies (emit : EventOutput.Family) (addr : AddressFamily)
    (sel : SelectFamily) (cmp : RowAdjacency.Family) (family : PublicControl.Family)
    (alu : ExactArithmetic.Family) {r : ℕ} (w k ticks : ℕ)
    (p : List (Instruction .exact r)) :
    let L := ClockLeaves.ofFamilies emit addr sel cmp family alu w k p
    compactLookupSubstExprRaw w ticks L.progLen L.opcodes L.argsA L.argsB L.argsC =
      compactLookupSubstExpr w ticks p := rfl

namespace DagState

/-! ### Per-component `DagState` builders -/

/-- Build `PublicBuses.shiftRows D S t` in 5 nodes. -/
def buildShiftRows (s : DagState) (D S t : ℕ) : DagState × ℕ :=
  let front := D + t * D
  let inp := front + t * S
  let (s, pre) := s.push (.wire front (t * D) idE)
  let (s, ca) := s.push (.wire inp front idE)
  let (s, left) := s.push (.comp inp pre ca)
  let (s, right) := s.push (.wire inp (t * S) (shiftE front))
  s.push (.append inp left right)

theorem buildShiftRows_spec {s : DagState} (hV : s.Valid) (D S t : ℕ) :
    let res := s.buildShiftRows D S t
    s.Extends res.1 ∧ res.1.Valid ∧ res.1.Has res.2 (PublicBuses.shiftRows D S t) ∧
      res.1.nodes.length = s.nodes.length + 5 := by
  dsimp only [buildShiftRows]
  set front := D + t * D
  set inp := front + t * S
  obtain ⟨e1, v1, hpre⟩ := push_with_extension <|
    push_wire_of_realizes hV idE
      (Circuit.wiring signature (PublicBuses.prefixPins D t))
      (Dag.realizes_prefixPins (push_getElem?_self s _))
  obtain ⟨e2, v2, hca⟩ := push_with_extension <|
    push_wire v1 idE (Fin.castAdd (t * S) : Fin front → Fin inp)
      (fun _ => by simp [eval_affine])
  obtain ⟨e3, v3, hleft⟩ := push_with_extension (push_comp v2 hca (e2.has v1.1 hpre))
  obtain ⟨e4, v4, hright⟩ := push_with_extension <|
    push_wire v3 (shiftE front)
      (Fin.natAdd front : Fin (t * S) → Fin inp) (fun i => by simp [eval_affine]; omega)
  obtain ⟨e5, v5, hres⟩ := push_with_extension (push_append v4 (e4.has v3.1 hleft) hright)
  refine ⟨e1.trans (e2.trans (e3.trans (e4.trans e5))), v5, hres, ?_⟩
  simp only [push_length]

/-- Build `PublicBuses.prepare r w k t h` in 12 nodes. -/
def buildPrepare (s : DagState) (r w k t : ℕ) : DagState × ℕ :=
  let rowW := (r + 2) * k
  let inp := t * rowW + t * (w + 1)
  let (s, rows) := s.push (.wire inp (t * rowW) idE)
  let (s, slots) := s.push (.wire inp (t * (w + 1)) (shiftE (t * rowW)))
  let (s, hp) := s.push (.wire rowW (2 * k) idE)
  let (s, hpRep) := s.push (.replicate rowW t hp)
  let (s, hs) := s.push (.comp inp hpRep rows)
  let (s, rp) := s.push (.wire rowW (r * w) (DagWires.regPinsExpr w k))
  let (s, rpRep) := s.push (.replicate rowW t rp)
  let (s, rs) := s.push (.comp inp rpRep rows)
  let (s, rsSlots) := s.push (.append inp rs slots)
  let (s, rpins) := s.push (.wire (t * (r * w) + t * (w + 1)) (t * (r * w + (w + 1)))
    (DagWires.rowPinsExpr (r * w) (w + 1) t))
  let (s, right) := s.push (.comp inp rpins rsSlots)
  s.push (.append inp hs right)

theorem buildPrepare_spec {s : DagState} (hV : s.Valid) (r w k t : ℕ) (h : w ≤ k) :
    let res := s.buildPrepare r w k t
    s.Extends res.1 ∧ res.1.Valid ∧ res.1.Has res.2 (PublicBuses.prepare r w k t h) ∧
      res.1.nodes.length = s.nodes.length + 12 := by
  dsimp only [buildPrepare]
  set rowW := (r + 2) * k
  set inp := t * rowW + t * (w + 1)
  obtain ⟨e1, v1, hrows⟩ := push_with_extension <|
    push_wire hV idE (Fin.castAdd (t * (w + 1)) : Fin (t * rowW) → Fin inp)
      (fun _ => by simp [eval_affine])
  obtain ⟨e2, v2, hslots⟩ := push_with_extension <|
    push_wire v1 (shiftE (t * rowW))
      (Fin.natAdd (t * rowW) : Fin (t * (w + 1)) → Fin inp) (fun i => by simp [eval_affine]; omega)
  obtain ⟨e3, v3, hhp⟩ := push_with_extension <|
    push_wire_of_realizes v2 idE
      (Circuit.wiring signature (PublicBuses.headerPins r k))
      (Dag.realizes_headerPins (push_getElem?_self _ _))
  obtain ⟨e4, v4, hhpRep⟩ := push_with_extension (push_replicate v3 t hhp)
  obtain ⟨e5, v5, hhs⟩ := push_with_extension <|
    push_comp v4 ((e2.trans (e3.trans e4)).has v1.1 hrows) hhpRep
  obtain ⟨e6, v6, hrp⟩ := push_with_extension <|
    push_wire_of_realizes v5 (DagWires.regPinsExpr w k)
      (Circuit.wiring signature (PublicBuses.regPins r w k h))
      (Dag.realizes_regPins h (push_getElem?_self _ _))
  obtain ⟨e7, v7, hrpRep⟩ := push_with_extension (push_replicate v6 t hrp)
  obtain ⟨e8, v8, hrs⟩ := push_with_extension <|
    push_comp v7
      ((e2.trans (e3.trans (e4.trans (e5.trans (e6.trans e7))))).has v1.1 hrows) hrpRep
  obtain ⟨e9, v9, hrsSlots⟩ := push_with_extension <|
    push_append v8 hrs
      ((e3.trans (e4.trans (e5.trans (e6.trans (e7.trans e8))))).has v2.1 hslots)
  obtain ⟨e10, v10, hrpins⟩ := push_with_extension <|
    push_wire_of_realizes v9 (DagWires.rowPinsExpr (r * w) (w + 1) t)
      (Circuit.wiring signature (rowPins (r * w) (w + 1) t))
      (Dag.realizes_rowPins (push_getElem?_self _ _))
  obtain ⟨e11, v11, hright⟩ := push_with_extension (push_comp v10 (e10.has v9.1 hrsSlots) hrpins)
  obtain ⟨e12, v12, hres⟩ := push_with_extension <|
    push_append v11
      ((e6.trans (e7.trans (e8.trans (e9.trans (e10.trans e11))))).has v5.1 hhs) hright
  refine ⟨e1.trans (e2.trans (e3.trans (e4.trans (e5.trans (e6.trans
    (e7.trans (e8.trans (e9.trans (e10.trans (e11.trans e12)))))))))), v12, hres, ?_⟩
  simp only [push_length]

/-- Build `instructionDecoder w` in 5 nodes. -/
def buildInstructionDecoder (s : DagState) (w : ℕ) : DagState × ℕ :=
  let argsW := w + (w + w)
  let inp := 5 + argsW
  let (s, mt) := s.push (.leaf 5 (mintermCircuit 5).code)
  let (s, ca) := s.push (.wire inp 5 idE)
  let (s, left) := s.push (.comp inp mt ca)
  let (s, right) := s.push (.wire inp argsW (shiftE 5))
  s.push (.append inp left right)

theorem buildInstructionDecoder_spec {s : DagState} (hV : s.Valid) (w : ℕ) :
    let res := s.buildInstructionDecoder w
    s.Extends res.1 ∧ res.1.Valid ∧ res.1.Has res.2 (instructionDecoder w) ∧
      res.1.nodes.length = s.nodes.length + 5 := by
  dsimp only [buildInstructionDecoder]
  set argsW := w + (w + w)
  set inp := 5 + argsW
  obtain ⟨e1, v1, hmt⟩ := push_with_extension (push_leaf hV (mintermCircuit 5))
  obtain ⟨e2, v2, hca⟩ := push_with_extension <|
    push_wire v1 idE (Fin.castAdd argsW : Fin 5 → Fin inp)
      (fun _ => by simp [eval_affine])
  obtain ⟨e3, v3, hleft⟩ := push_with_extension (push_comp v2 hca (e2.has v1.1 hmt))
  obtain ⟨e4, v4, hright⟩ := push_with_extension <|
    push_wire v3 (shiftE 5) (Fin.natAdd 5 : Fin argsW → Fin inp)
      (fun i => by simp [eval_affine]; omega)
  obtain ⟨e5, v5, hres⟩ := push_with_extension (push_append v4 (e4.has v3.1 hleft) hright)
  refine ⟨e1.trans (e2.trans (e3.trans (e4.trans e5))), v5, hres, ?_⟩
  simp only [push_length]

/-- Pure-data version of `buildCompactLookup`. -/
def buildCompactLookupRaw (s : DagState) (w ticks : ℕ) (L : ClockLeaves) : DagState × ℕ :=
  let k := pcBits L.progLen
  let v := 5 + (w + (w + w))
  let d := batchLookupCircuit.depth ticks k
  let (s, sub) := s.push (.subst (ticks * k) (BitonicSort.arity d * (k + 1 + v))
    (compactLookupSubstExprRaw w ticks L.progLen L.opcodes L.argsA L.argsB L.argsC))
  let (s, rt) := s.buildRouteValues k d v
  let (s, inner) := s.push (.comp (ticks * k) rt sub)
  let (s, outw) := s.push (.wire (BitonicSort.arity d * v) (ticks * v) idE)
  s.push (.comp (ticks * k) outw inner)

theorem buildCompactLookupRaw_ofFamilies {s : DagState} (emit : EventOutput.Family)
    (addr : AddressFamily) (sel : SelectFamily) (cmp : RowAdjacency.Family)
    (family : PublicControl.Family) (alu : ExactArithmetic.Family) {r : ℕ}
    (w k ticks : ℕ) (p : List (Instruction .exact r)) :
    s.buildCompactLookupRaw w ticks (ClockLeaves.ofFamilies emit addr sel cmp family alu w k p) =
      s.buildCompactLookup w ticks p := by
  unfold buildCompactLookupRaw buildCompactLookup
  rw [compactLookupSubstExprRaw_ofFamilies]
  rfl

/-- Build `fetch w t p` from `ClockLeaves`. -/
def buildFetchRaw (s : DagState) (w ticks : ℕ) (L : ClockLeaves) : DagState × ℕ :=
  let k := pcBits L.progLen
  let v := 5 + (w + (w + w))
  let (s, cl) := s.buildCompactLookupRaw w ticks L
  let (s, dec) := s.buildInstructionDecoder w
  let (s, rep) := s.push (.replicate v ticks dec)
  s.push (.comp (ticks * k) rep cl)

theorem buildFetchRaw_spec {s : DagState} (hV : s.Valid) (emit : EventOutput.Family)
    (addr : AddressFamily) (sel : SelectFamily) (cmp : RowAdjacency.Family)
    (family : PublicControl.Family) (alu : ExactArithmetic.Family) {r : ℕ}
    (w k ticks : ℕ) (p : List (Instruction .exact r)) :
    let res := s.buildFetchRaw w ticks (ClockLeaves.ofFamilies emit addr sel cmp family alu w k p)
    s.Extends res.1 ∧ res.1.Valid ∧ res.1.Has res.2 (fetch w ticks p) ∧
      res.1.nodes.length = s.nodes.length + 34 +
        68 * batchLookupCircuit.depth ticks (pcBits p.length) := by
  dsimp only [buildFetchRaw]
  rw [buildCompactLookupRaw_ofFamilies]
  obtain ⟨e1, v1, hcl, hlen1⟩ := buildCompactLookup_spec hV w ticks p
  obtain ⟨e2, v2, hdec, hlen2⟩ := buildInstructionDecoder_spec v1 w
  obtain ⟨e3, v3, hrep⟩ := push_with_extension (push_replicate v2 ticks hdec)
  obtain ⟨e4, v4, hres⟩ := push_with_extension (push_comp v3 ((e2.trans e3).has v1.1 hcl) hrep)
  refine ⟨e1.trans (e2.trans (e3.trans e4)), v4, hres, ?_⟩
  simp only [push_length] at hlen2 ⊢
  omega

/-- Build `PublicWiring.fetchRows addr w k t p` from `ClockLeaves`. -/
def buildFetchRowsRaw (s : DagState) (w k ticks : ℕ) (L : ClockLeaves) : DagState × ℕ :=
  let (s, ad) := s.push (.leaf (2 * k) L.addrCode)
  let (s, rep) := s.push (.replicate (2 * k) ticks ad)
  let (s, ft) := s.buildFetchRaw w ticks L
  s.push (.comp (ticks * (2 * k)) ft rep)

theorem buildFetchRowsRaw_spec {s : DagState} (hV : s.Valid) (emit : EventOutput.Family)
    (addr : AddressFamily) (sel : SelectFamily) (cmp : RowAdjacency.Family)
    (family : PublicControl.Family) (alu : ExactArithmetic.Family) {r : ℕ}
    (w k ticks : ℕ) (p : List (Instruction .exact r)) :
    let res := s.buildFetchRowsRaw w k ticks
      (ClockLeaves.ofFamilies emit addr sel cmp family alu w k p)
    s.Extends res.1 ∧ res.1.Valid ∧ res.1.Has res.2 (PublicWiring.fetchRows addr w k ticks p) ∧
      res.1.nodes.length = s.nodes.length + 37 +
        68 * batchLookupCircuit.depth ticks (pcBits p.length) := by
  dsimp only [buildFetchRowsRaw]
  set L := ClockLeaves.ofFamilies emit addr sel cmp family alu w k p
  obtain ⟨e1, v1, had⟩ := push_with_extension (push_leaf hV (addr.circuitry (p.length, k)))
  obtain ⟨e2, v2, hrep⟩ := push_with_extension (push_replicate v1 ticks had)
  obtain ⟨e3, v3, hft, hlen3⟩ := buildFetchRaw_spec v2 emit addr sel cmp family alu w k ticks p
  obtain ⟨e4, v4, hres⟩ := push_with_extension (push_comp v3 (e3.has v2.1 hrep) hft)
  refine ⟨e1.trans (e2.trans (e3.trans e4)), v4, hres, ?_⟩
  rw [push_length]
  dsimp only [L] at hlen3 ⊢
  dsimp only [ClockLeaves.ofFamilies] at hlen3 ⊢
  rw [hlen3, push_length, push_length]
  omega

/-- Build `PublicControl.joint family alu r w` in 5 nodes. -/
def buildJointRaw (s : DagState) (r w : ℕ) (L : ClockLeaves) : DagState × ℕ :=
  let inp := aluWidth w + (r * w + (w + 1))
  let aluIn := aluWidth w + r * w
  let (s, fam) := s.push (.leaf inp L.familyCode)
  let (s, aluN) := s.push (.leaf aluIn L.aluCode)
  let (s, pins) := s.push (.wire inp aluIn idE)
  let (s, right) := s.push (.comp inp aluN pins)
  s.push (.append inp fam right)

theorem buildJointRaw_spec {s : DagState} (hV : s.Valid) (emit : EventOutput.Family)
    (addr : AddressFamily) (sel : SelectFamily) (cmp : RowAdjacency.Family)
    (family : PublicControl.Family) (alu : ExactArithmetic.Family) {r : ℕ}
    (w k : ℕ) (p : List (Instruction .exact r)) :
    let res := s.buildJointRaw r w (ClockLeaves.ofFamilies emit addr sel cmp family alu w k p)
    s.Extends res.1 ∧ res.1.Valid ∧ res.1.Has res.2 (PublicControl.joint family alu r w) ∧
      res.1.nodes.length = s.nodes.length + 5 := by
  dsimp only [buildJointRaw]
  set L := ClockLeaves.ofFamilies emit addr sel cmp family alu w k p
  set inp := aluWidth w + (r * w + (w + 1))
  set aluIn := aluWidth w + r * w
  obtain ⟨e1, v1, hfam⟩ := push_with_extension (push_leaf hV (family.circuitry r w))
  obtain ⟨e2, v2, halu⟩ := push_with_extension (push_leaf v1 (alu.circuitry r w))
  obtain ⟨e3, v3, hpins⟩ := push_with_extension <|
    push_wire v2 idE (PublicControl.aluPins r w) (fun i => by
      refine Fin.addCases (fun a => ?_) (fun b => ?_) i <;>
        simp [PublicControl.aluPins, eval_affine])
  obtain ⟨e4, v4, hright⟩ := push_with_extension (push_comp v3 hpins (e3.has v2.1 halu))
  obtain ⟨e5, v5, hres⟩ := push_with_extension <|
    push_append v4 ((e2.trans (e3.trans e4)).has v1.1 hfam) hright
  refine ⟨e1.trans (e2.trans (e3.trans (e4.trans e5))), v5, hres, ?_⟩
  simp only [push_length]

/-- Build `afterFetch t rom c` in 8 nodes. -/
def buildAfterFetch (s : DagState) (a q n t rom c : ℕ) : DagState × ℕ :=
  let inp := t * a + t * n
  let (s, ca) := s.push (.wire inp (t * a) idE)
  let (s, left) := s.push (.comp inp rom ca)
  let (s, right) := s.push (.wire inp (t * n) (shiftE (t * a)))
  let (s, app) := s.push (.append inp left right)
  let (s, rp) := s.push (.wire (t * q + t * n) (t * (q + n)) (DagWires.rowPinsExpr q n t))
  let (s, mid) := s.push (.comp inp rp app)
  let (s, rep) := s.push (.replicate (q + n) t c)
  s.push (.comp inp rep mid)

theorem buildAfterFetch_spec {s : DagState} (hV : s.Valid) {a q n m t rom c : ℕ}
    {Crom : Circuit signature (t * a) (t * q)} {Cc : Circuit signature (q + n) m}
    (hrom : s.Has rom Crom) (hc : s.Has c Cc) :
    let res := s.buildAfterFetch a q n t rom c
    s.Extends res.1 ∧ res.1.Valid ∧ res.1.Has res.2 (afterFetch t Crom Cc) ∧
      res.1.nodes.length = s.nodes.length + 8 := by
  dsimp only [buildAfterFetch]
  set inp := t * a + t * n
  obtain ⟨e1, v1, hca⟩ := push_with_extension <|
    push_wire hV idE (Fin.castAdd (t * n) : Fin (t * a) → Fin inp)
      (fun _ => by simp [eval_affine])
  obtain ⟨e2, v2, hleft⟩ := push_with_extension (push_comp v1 hca (e1.has hV.1 hrom))
  obtain ⟨e3, v3, hright⟩ := push_with_extension <|
    push_wire v2 (shiftE (t * a))
      (Fin.natAdd (t * a) : Fin (t * n) → Fin inp) (fun i => by simp [eval_affine]; omega)
  obtain ⟨e4, v4, happ⟩ := push_with_extension (push_append v3 (e3.has v2.1 hleft) hright)
  obtain ⟨e5, v5, hrp⟩ := push_with_extension <|
    push_wire_of_realizes v4 (DagWires.rowPinsExpr q n t)
      (Circuit.wiring signature (rowPins q n t))
      (Dag.realizes_rowPins (push_getElem?_self _ _))
  obtain ⟨e6, v6, hmid⟩ := push_with_extension (push_comp v5 (e5.has v4.1 happ) hrp)
  obtain ⟨e7, v7, hrep⟩ := push_with_extension <|
    push_replicate v6 t
      ((e1.trans (e2.trans (e3.trans (e4.trans (e5.trans e6))))).has hV.1 hc)
  obtain ⟨e8, v8, hres⟩ := push_with_extension (push_comp v7 (e7.has v6.1 hmid) hrep)
  refine ⟨e1.trans (e2.trans (e3.trans (e4.trans (e5.trans (e6.trans (e7.trans e8)))))),
    v8, hres, ?_⟩
  simp only [push_length]

/-- Build `PublicBuses.actionClock addr family alu w k t h p` from `ClockLeaves`. -/
def buildActionClockRaw (s : DagState) (r w k t : ℕ) (L : ClockLeaves) : DagState × ℕ :=
  let rowW := (r + 2) * k
  let inp := (rowW + t * rowW) + t * (w + 1)
  let midIn := t * rowW + t * (w + 1)
  let (s, sh) := s.buildShiftRows rowW (w + 1) t
  let (s, pr) := s.buildPrepare r w k t
  let (s, fr) := s.buildFetchRowsRaw w k t L
  let (s, jt) := s.buildJointRaw r w L
  let (s, fa) := s.buildAfterFetch (2 * k) (aluWidth w) (r * w + (w + 1)) t fr jt
  let (s, fromR) := s.push (.comp midIn fa pr)
  s.push (.comp inp fromR sh)

theorem buildActionClockRaw_spec {s : DagState} (hV : s.Valid) (emit : EventOutput.Family)
    (addr : AddressFamily) (sel : SelectFamily) (cmp : RowAdjacency.Family)
    (family : PublicControl.Family) (alu : ExactArithmetic.Family) {r : ℕ}
    (w k t : ℕ) (h : w ≤ k) (p : List (Instruction .exact r)) :
    let res := s.buildActionClockRaw r w k t
      (ClockLeaves.ofFamilies emit addr sel cmp family alu w k p)
    s.Extends res.1 ∧ res.1.Valid ∧ res.1.Has res.2 (actionClock addr family alu w k t h p) ∧
      res.1.nodes.length = s.nodes.length + 69 +
        68 * batchLookupCircuit.depth t (pcBits p.length) := by
  dsimp only [buildActionClockRaw]
  set rowW := (r + 2) * k
  obtain ⟨e1, v1, hsh, hlen1⟩ := buildShiftRows_spec hV rowW (w + 1) t
  obtain ⟨e2, v2, hpr, hlen2⟩ := buildPrepare_spec v1 r w k t h
  obtain ⟨e3, v3, hfr, hlen3⟩ := buildFetchRowsRaw_spec v2 emit addr sel cmp family alu w k t p
  obtain ⟨e4, v4, hjt, hlen4⟩ := buildJointRaw_spec v3 emit addr sel cmp family alu w k p
  obtain ⟨e5, v5, hfa, hlen5⟩ := buildAfterFetch_spec v4 (e4.has v3.1 hfr) hjt
  obtain ⟨e6, v6, hfromR⟩ := push_with_extension <|
    push_comp v5 ((e3.trans (e4.trans e5)).has v2.1 hpr) hfa
  obtain ⟨e7, v7, hres⟩ := push_with_extension <|
    push_comp v6
      ((e2.trans (e3.trans (e4.trans (e5.trans e6)))).has v1.1 hsh) hfromR
  refine ⟨e1.trans (e2.trans (e3.trans (e4.trans (e5.trans (e6.trans e7))))), v7, hres, ?_⟩
  rw [push_length, push_length, hlen5, hlen4, hlen3, hlen2, hlen1]
  omega

/-- Build `PublicClock.join l r` in 3 nodes. -/
def buildJoin (s : DagState) (n t a b l r : ℕ) : DagState × ℕ :=
  let (s, app) := s.push (.append n l r)
  let (s, rp) := s.push (.wire (t * a + t * b) (t * (a + b)) (DagWires.rowPinsExpr a b t))
  s.push (.comp n rp app)

theorem buildJoin_spec {s : DagState} (hV : s.Valid) {n t a b l r : ℕ}
    {Cl : Circuit signature n (t * a)} {Cr : Circuit signature n (t * b)}
    (hl : s.Has l Cl) (hr : s.Has r Cr) :
    let res := s.buildJoin n t a b l r
    s.Extends res.1 ∧ res.1.Valid ∧ res.1.Has res.2 (PublicClock.join Cl Cr) ∧
      res.1.nodes.length = s.nodes.length + 3 := by
  dsimp only [buildJoin]
  obtain ⟨e1, v1, happ⟩ := push_with_extension (push_append hV hl hr)
  obtain ⟨e2, v2, hrp⟩ := push_with_extension <|
    push_wire_of_realizes v1 (DagWires.rowPinsExpr a b t)
      (Circuit.wiring signature (rowPins a b t))
      (Dag.realizes_rowPins (push_getElem?_self _ _))
  obtain ⟨e3, v3, hres⟩ := push_with_extension (push_comp v2 (e2.has v1.1 happ) hrp)
  refine ⟨e1.trans (e2.trans e3), v3, hres, ?_⟩
  simp only [push_length]

/-- Build `PublicClock.rowAux D S t` in 17 nodes. -/
def buildRowAux (s : DagState) (D S t : ℕ) : DagState × ℕ :=
  let inp := clockWidth D S t
  let (s, sh) := s.buildShiftRows D S t
  let (s, ca1) := s.push (.wire (t * D + t * S) (t * D) idE)
  let (s, prior) := s.push (.comp inp ca1 sh)
  let (s, na1) := s.push (.wire (D + t * D) (t * D) (shiftE D))
  let (s, ca2) := s.push (.wire inp (D + t * D) idE)
  let (s, next) := s.push (.comp inp na1 ca2)
  let (s, slots) := s.push (.wire inp (t * S) (shiftE (D + t * D)))
  let (s, ns) := s.buildJoin inp t D S next slots
  s.buildJoin inp t D (D + S) prior ns

theorem buildRowAux_spec {s : DagState} (hV : s.Valid) (D S t : ℕ) :
    let res := s.buildRowAux D S t
    s.Extends res.1 ∧ res.1.Valid ∧ res.1.Has res.2 (PublicClock.rowAux D S t) ∧
      res.1.nodes.length = s.nodes.length + 17 := by
  dsimp only [buildRowAux]
  set inp := clockWidth D S t
  obtain ⟨e1, v1, hsh, hlen1⟩ := buildShiftRows_spec hV D S t
  set s1 := (s.buildShiftRows D S t).1
  set sh := (s.buildShiftRows D S t).2
  obtain ⟨e2, v2, hca1⟩ := push_with_extension <|
    push_wire v1 idE (Fin.castAdd (t * S) : Fin (t * D) → Fin (t * D + t * S))
      (fun _ => by simp [eval_affine])
  set s2 := (s1.push (.wire (t * D + t * S) (t * D) idE)).1
  set ca1 := (s1.push (.wire (t * D + t * S) (t * D) idE)).2
  obtain ⟨e3, v3, hprior⟩ := push_with_extension (push_comp v2 (e2.has v1.1 hsh) hca1)
  set s3 := (s2.push (.comp inp ca1 sh)).1
  obtain ⟨e4, v4, hna1⟩ := push_with_extension <|
    push_wire v3 (shiftE D) (Fin.natAdd D : Fin (t * D) → Fin (D + t * D))
      (fun i => by simp [eval_affine]; omega)
  set s4 := (s3.push (.wire (D + t * D) (t * D) (shiftE D))).1
  set na1 := (s3.push (.wire (D + t * D) (t * D) (shiftE D))).2
  obtain ⟨e5, v5, hca2⟩ := push_with_extension <|
    push_wire v4 idE (Fin.castAdd (t * S) : Fin (D + t * D) → Fin inp)
      (fun _ => by simp [eval_affine])
  set s5 := (s4.push (.wire inp (D + t * D) idE)).1
  set ca2 := (s4.push (.wire inp (D + t * D) idE)).2
  obtain ⟨e6, v6, hnext⟩ := push_with_extension (push_comp v5 hca2 (e5.has v4.1 hna1))
  set s6 := (s5.push (.comp inp na1 ca2)).1
  set next := (s5.push (.comp inp na1 ca2)).2
  obtain ⟨e7, v7, hslots⟩ := push_with_extension <|
    push_wire v6 (shiftE (D + t * D))
      (Fin.natAdd (D + t * D) : Fin (t * S) → Fin inp) (fun i => by simp [eval_affine]; omega)
  set s7 := (s6.push (.wire inp (t * S) (shiftE (D + t * D)))).1
  set slots := (s6.push (.wire inp (t * S) (shiftE (D + t * D)))).2
  obtain ⟨e8, v8, hns, hlen8⟩ := buildJoin_spec v7 (e7.has v6.1 hnext) hslots
  set ns := (s7.buildJoin inp t D S next slots).2
  obtain ⟨e9, v9, hres, hlen9⟩ := buildJoin_spec v8
    ((e4.trans (e5.trans (e6.trans (e7.trans e8)))).has v3.1 hprior) hns
  refine ⟨e1.trans (e2.trans (e3.trans (e4.trans (e5.trans (e6.trans
    (e7.trans (e8.trans e9))))))), v9, hres, ?_⟩
  dsimp only [ns] at hlen9 ⊢
  rw [hlen9, hlen8]
  simp only [s7, s6, s5, s4, s3, s2, push_length]
  omega

/-- Build `OutputBuses.comparisonBank sel cmp r w k` in 6 nodes. -/
def buildComparisonBankRaw (s : DagState) (r w k : ℕ) (L : ClockLeaves) : DagState × ℕ :=
  let inp := actionWidth r w + (rowWidth r k + (rowWidth r k + (w + 1)))
  let (s, allN) := s.push (.leaf inp L.allInputsCode)
  let (s, selN) := s.push (.leaf (13 * k) L.selCode)
  let (s, cmpN) := s.push (.leaf (10 * k) L.cmpCode)
  let (s, compN) := s.push (.comp (13 * k) cmpN selN)
  let (s, repN) := s.push (.replicate (13 * k) (r + 2) compN)
  s.push (.comp inp repN allN)

theorem buildComparisonBankRaw_spec {s : DagState} (hV : s.Valid) (emit : EventOutput.Family)
    (addr : AddressFamily) (sel : SelectFamily) (cmp : RowAdjacency.Family)
    (family : PublicControl.Family) (alu : ExactArithmetic.Family) {r : ℕ}
    (w k : ℕ) (p : List (Instruction .exact r)) :
    let res := s.buildComparisonBankRaw r w k
      (ClockLeaves.ofFamilies emit addr sel cmp family alu w k p)
    s.Extends res.1 ∧ res.1.Valid ∧ res.1.Has res.2 (comparisonBank sel cmp r w k) ∧
      res.1.nodes.length = s.nodes.length + 6 := by
  dsimp only [buildComparisonBankRaw]
  set L := ClockLeaves.ofFamilies emit addr sel cmp family alu w k p
  set inp := actionWidth r w + (rowWidth r k + (rowWidth r k + (w + 1)))
  obtain ⟨e1, v1, hallN⟩ := push_with_extension (push_leaf hV (OutputBuses.allInputs r w k))
  obtain ⟨e2, v2, hselN⟩ := push_with_extension (push_leaf v1 (sel.circuitry (0, k)))
  obtain ⟨e3, v3, hcmpN⟩ := push_with_extension (push_leaf v2 (cmp.circuitry r k))
  obtain ⟨e4, v4, hcompN⟩ := push_with_extension (push_comp v3 (e3.has v2.1 hselN) hcmpN)
  obtain ⟨e5, v5, hrepN⟩ := push_with_extension (push_replicate v4 (r + 2) hcompN)
  obtain ⟨e6, v6, hres⟩ := push_with_extension <|
    push_comp v5 ((e2.trans (e3.trans (e4.trans e5))).has v1.1 hallN) hrepN
  refine ⟨e1.trans (e2.trans (e3.trans (e4.trans (e5.trans e6)))), v6, hres, ?_⟩
  simp only [push_length]

/-- Build `EventOutput.emitRow emit r w k` in 3 nodes. -/
def buildEmitRowRaw (s : DagState) (r w k : ℕ) (L : ClockLeaves) : DagState × ℕ :=
  let inp := actionWidth r w + (rowWidth r k + (rowWidth r k + (w + 1)))
  let (s, pins) := s.push (.wire inp (k + packetWidth w) (DagWires.emitterPinsExpr r w k))
  let (s, em) := s.push (.leaf (k + packetWidth w) L.emitCode)
  s.push (.comp inp em pins)

private theorem buildEmitRowRaw_spec {s : DagState} (hV : s.Valid) (emit : EventOutput.Family)
    (addr : AddressFamily) (sel : SelectFamily) (cmp : RowAdjacency.Family)
    (family : PublicControl.Family) (alu : ExactArithmetic.Family) {r : ℕ}
    (w k : ℕ) (p : List (Instruction .exact r)) :
    let res := s.buildEmitRowRaw r w k
      (ClockLeaves.ofFamilies emit addr sel cmp family alu w k p)
    s.Extends res.1 ∧ res.1.Valid ∧ res.1.Has res.2 (EventOutput.emitRow emit r w k) ∧
      res.1.nodes.length = s.nodes.length + 3 := by
  dsimp only [buildEmitRowRaw]
  set L := ClockLeaves.ofFamilies emit addr sel cmp family alu w k p
  set inp := actionWidth r w + (rowWidth r k + (rowWidth r k + (w + 1)))
  obtain ⟨e1, v1, hpins⟩ := push_with_extension <|
    push_wire hV (DagWires.emitterPinsExpr r w k)
      (EventOutput.emitterPins r w k) (DagWires.eval_emitterPinsExpr r w k)
  obtain ⟨e2, v2, hem⟩ := push_with_extension (push_leaf v1 (emit.circuitry w k))
  obtain ⟨e3, v3, hres⟩ := push_with_extension (push_comp v2 (e2.has v1.1 hpins) hem)
  refine ⟨e1.trans (e2.trans e3), v3, hres, ?_⟩
  simp only [push_length]

/-- Build `EventOutput.circuitry emit addr sel cmp family alu w k t h p` from `ClockLeaves`. -/
def buildEventCircuitryRaw (s : DagState) (r w k t : ℕ) (L : ClockLeaves) : DagState × ℕ :=
  let D := rowWidth r k
  let inp := clockWidth D (w + 1) t
  let auxW := D + (D + (w + 1))
  let rowIn := actionWidth r w + auxW
  let (s, act) := s.buildActionClockRaw r w k t L
  let (s, aux) := s.buildRowAux D (w + 1) t
  let (s, joined) := s.buildJoin inp t (actionWidth r w) auxW act aux
  let (s, cbank) := s.buildComparisonBankRaw r w k L
  let (s, bankRep) := s.push (.replicate rowIn t cbank)
  let (s, em) := s.buildEmitRowRaw r w k L
  let (s, emRep) := s.push (.replicate rowIn t em)
  let (s, both) := s.push (.append (t * rowIn) bankRep emRep)
  s.push (.comp inp both joined)

theorem buildEventCircuitryRaw_spec {s : DagState} (hV : s.Valid) (emit : EventOutput.Family)
    (addr : AddressFamily) (sel : SelectFamily) (cmp : RowAdjacency.Family)
    (family : PublicControl.Family) (alu : ExactArithmetic.Family) {r : ℕ}
    (w k t : ℕ) (h : w ≤ k) (p : List (Instruction .exact r)) :
    let res := s.buildEventCircuitryRaw r w k t
      (ClockLeaves.ofFamilies emit addr sel cmp family alu w k p)
    s.Extends res.1 ∧ res.1.Valid ∧
      res.1.Has res.2 (EventOutput.circuitry emit addr sel cmp family alu w k t h p) ∧
      res.1.nodes.length = s.nodes.length + 102 +
        68 * batchLookupCircuit.depth t (pcBits p.length) := by
  dsimp only [buildEventCircuitryRaw]
  set D := rowWidth r k
  obtain ⟨e1, v1, hact, hlen1⟩ :=
    buildActionClockRaw_spec hV emit addr sel cmp family alu w k t h p
  obtain ⟨e2, v2, haux, hlen2⟩ := buildRowAux_spec v1 D (w + 1) t
  obtain ⟨e3, v3, hjoined, hlen3⟩ := buildJoin_spec v2 (e2.has v1.1 hact) haux
  obtain ⟨e4, v4, hbank, hlen4⟩ :=
    buildComparisonBankRaw_spec v3 emit addr sel cmp family alu w k p
  obtain ⟨e5, v5, hbankRep⟩ := push_with_extension (push_replicate v4 t hbank)
  obtain ⟨e6, v6, hem, hlen6⟩ := buildEmitRowRaw_spec v5 emit addr sel cmp family alu w k p
  obtain ⟨e7, v7, hemRep⟩ := push_with_extension (push_replicate v6 t hem)
  obtain ⟨e8, v8, hboth⟩ := push_with_extension <|
    push_append v7 ((e6.trans e7).has v5.1 hbankRep) hemRep
  obtain ⟨e9, v9, hres⟩ := push_with_extension <|
    push_comp v8
      ((e4.trans (e5.trans (e6.trans (e7.trans e8)))).has v3.1 hjoined) hboth
  refine ⟨e1.trans (e2.trans (e3.trans (e4.trans (e5.trans (e6.trans
    (e7.trans (e8.trans e9))))))), v9, hres, ?_⟩
  rw [push_length, push_length, push_length, hlen6, push_length, hlen4, hlen3, hlen2, hlen1]
  omega

/-- Build a sliced `Probe.adviceTraceCheck a w n advice` using `adviceSubstSliceExpr`, returning
`((nextState, rootIdx), substIdx)`. -/
def buildAdviceTraceCheckSlice (s : DagState) (a w n adviceLen base : ℕ)
    (addrsSlice valsSlice : List ℕ) : (DagState × ℕ) × ℕ :=
  let d := Nat.clog 2 (adviceLen + n)
  let inp := n * ((a + w) + 1)
  let mid := BitonicSort.arity d * ((a + d) + ((a + (w + w)) + 1))
  let (s, sub) := s.push (.subst inp mid
    (DagWires.adviceSubstSliceExpr a w adviceLen n base addrsSlice valsSlice))
  let (s, tc) := s.buildTraceCheck d a w
  (s.push (.comp inp tc sub), sub)

theorem buildAdviceTraceCheckSlice_has {s : DagState} (hV : s.Valid) (a w n adviceLen base : ℕ)
    (addrsSlice valsSlice : List ℕ) :
    let res := s.buildAdviceTraceCheckSlice a w n adviceLen base addrsSlice valsSlice
    s.Extends res.1.1 ∧ res.1.1.Valid ∧
      (∃ C : Circuit signature (n * ((a + w) + 1)) 1, res.1.1.Has res.1.2 C) ∧
      res.2 = s.nodes.length ∧
      res.1.1.nodes.length = s.nodes.length + 13 + 39 * Nat.clog 2 (adviceLen + n) := by
  dsimp only [buildAdviceTraceCheckSlice]
  set d := Nat.clog 2 (adviceLen + n)
  set inp := n * ((a + w) + 1)
  set mid := BitonicSort.arity d * ((a + d) + ((a + (w + w)) + 1))
  set expr := DagWires.adviceSubstSliceExpr a w adviceLen n base addrsSlice valsSlice
  have hfn : ∀ o : Fin mid, ∃ f : Fin inp ⊕ Bool, expr.eval o.val = f.map Fin.val id := by
    intro o
    rcases he : expr.eval o.val with p | b
    · exact ⟨.inl ⟨p, DagWires.adviceSubstSliceExpr_inl_lt a w adviceLen n base
        addrsSlice valsSlice o.val o.isLt p he⟩, by simp⟩
    · exact ⟨.inr b, by simp⟩
  let fn : Fin mid → Fin inp ⊕ Bool := fun o => (hfn o).choose
  have hfeq : ∀ o : Fin mid, expr.eval o.val = (fn o).map Fin.val id :=
    fun o => (hfn o).choose_spec
  obtain ⟨e1, v1, hsub⟩ := push_with_extension (push_subst hV expr fn hfeq)
  obtain ⟨e2, v2, htc, hlen2⟩ := buildTraceCheck_spec v1 d a w
  obtain ⟨e3, v3, hres⟩ := push_with_extension (push_comp v2 (e2.has v1.1 hsub) htc)
  refine ⟨e1.trans (e2.trans e3), v3, ⟨_, hres⟩, rfl, ?_⟩
  simp only [push_length] at hlen2 ⊢
  omega

theorem buildAdviceTraceCheckSlice_full {s : DagState} {a w : ℕ} (n : ℕ)
    (advice : List (Fin (2 ^ a) × Fin (2 ^ w))) :
    (s.buildAdviceTraceCheckSlice a w n advice.length 0
        (advice.map (·.1.val)) (advice.map (·.2.val))).1 =
      s.buildAdviceTraceCheck n advice := by
  simp only [buildAdviceTraceCheckSlice, buildAdviceTraceCheck,
    DagWires.adviceSubstSliceExpr_full]

/-- Build `EventOutput.checkMemory` with a sliced advice table, returning
`((nextState, rootIdx), adviceSubIdx)`. -/
def buildCheckMemorySlice (s : DagState) (n checks t w adviceLen base : ℕ)
    (addrsSlice valsSlice : List ℕ) (out : ℕ) : (DagState × ℕ) × ℕ :=
  let outW := checks + t * outputWidth w
  let (s, idOut) := s.push (.wire outW outW idE)
  let (s, pins) := s.push (.wire outW (t * probeWidth w) (DagWires.probePinsExpr checks w))
  let ((s, atc), subIdx) :=
    s.buildAdviceTraceCheckSlice (w + 1) w t adviceLen base addrsSlice valsSlice
  let (s, chk) := s.push (.comp outW atc pins)
  let (s, app) := s.push (.append outW idOut chk)
  (s.push (.comp n app out), subIdx)

theorem buildCheckMemorySlice_has {s : DagState} (hV : s.Valid)
    {n checks t w adviceLen base out : ℕ}
    (addrsSlice valsSlice : List ℕ)
    {Cout : Circuit signature n (checks + t * outputWidth w)}
    (hout : s.Has out Cout) :
    let res := s.buildCheckMemorySlice n checks t w adviceLen base addrsSlice valsSlice out
    s.Extends res.1.1 ∧ res.1.1.Valid ∧
      (∃ C : Circuit signature n ((checks + t * outputWidth w) + 1), res.1.1.Has res.1.2 C) ∧
      res.2 = s.nodes.length + 2 ∧
      res.1.1.nodes.length = s.nodes.length + 18 + 39 * Nat.clog 2 (adviceLen + t) := by
  dsimp only [buildCheckMemorySlice]
  set outW := checks + t * outputWidth w
  obtain ⟨e1, v1, hidOut⟩ := push_with_extension (push_id hV outW)
  obtain ⟨e2, v2, hpins⟩ := push_with_extension <|
    push_wire_of_realizes v1 (DagWires.probePinsExpr checks w)
      (Circuit.wiring signature (EventOutput.probePins checks t w))
      (Dag.realizes_probePins (push_getElem?_self _ _))
  obtain ⟨e3, v3, ⟨Catc, hatc⟩, hsub, hlen3⟩ :=
    buildAdviceTraceCheckSlice_has v2 (w + 1) w t adviceLen base addrsSlice valsSlice
  obtain ⟨e4, v4, hchk⟩ := push_with_extension (push_comp v3 (e3.has v2.1 hpins) hatc)
  obtain ⟨e5, v5, happ⟩ := push_with_extension <|
    push_append v4 ((e2.trans (e3.trans e4)).has v1.1 hidOut) hchk
  obtain ⟨e6, v6, hres⟩ := push_with_extension <|
    push_comp v5
      ((e1.trans (e2.trans (e3.trans (e4.trans e5)))).has hV.1 hout) happ
  refine ⟨e1.trans (e2.trans (e3.trans (e4.trans (e5.trans e6)))), v6, ⟨_, hres⟩, ?_, ?_⟩
  · rw [hsub, push_length, push_length]
  · rw [push_length, push_length, push_length, hlen3, push_length, push_length]
    omega

theorem buildCheckMemorySlice_spec_full {s : DagState} (hV : s.Valid)
    {n checks t w out : ℕ}
    (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w)))
    {Cout : Circuit signature n (checks + t * outputWidth w)}
    (hout : s.Has out Cout) :
    let res := s.buildCheckMemorySlice n checks t w advice.length 0
      (advice.map (·.1.val)) (advice.map (·.2.val)) out
    s.Extends res.1.1 ∧ res.1.1.Valid ∧ res.1.1.Has res.1.2 (EventOutput.checkMemory advice Cout) ∧
      res.2 = s.nodes.length + 2 ∧
      res.1.1.nodes.length = s.nodes.length + 18 + 39 * Nat.clog 2 (advice.length + t) := by
  dsimp only [buildCheckMemorySlice]
  set outW := checks + t * outputWidth w
  obtain ⟨e1, v1, hidOut⟩ := push_with_extension (push_id hV outW)
  set s1 := (s.push (.wire outW outW idE)).1
  obtain ⟨e2, v2, hpins⟩ := push_with_extension <|
    push_wire_of_realizes v1 (DagWires.probePinsExpr checks w)
      (Circuit.wiring signature (EventOutput.probePins checks t w))
      (Dag.realizes_probePins (push_getElem?_self s1 _))
  set s2 := (s1.push (.wire outW (t * probeWidth w) (DagWires.probePinsExpr checks w))).1
  have hsubEq :
      (s2.buildAdviceTraceCheckSlice (w + 1) w t advice.length 0
        (advice.map (·.1.val)) (advice.map (·.2.val))).2 = s2.nodes.length := rfl
  have hfull := buildAdviceTraceCheckSlice_full (s := s2) t advice
  obtain ⟨e3, v3, hatc, hlen3⟩ := buildAdviceTraceCheck_spec v2 t advice
  rw [← hfull] at e3 v3 hatc hlen3
  obtain ⟨e4, v4, hchk⟩ := push_with_extension (push_comp v3 (e3.has v2.1 hpins) hatc)
  obtain ⟨e5, v5, happ⟩ := push_with_extension <|
    push_append v4 ((e2.trans (e3.trans e4)).has v1.1 hidOut) hchk
  obtain ⟨e6, v6, hres⟩ := push_with_extension <|
    push_comp v5
      ((e1.trans (e2.trans (e3.trans (e4.trans e5)))).has hV.1 hout) happ
  refine ⟨e1.trans (e2.trans (e3.trans (e4.trans (e5.trans e6)))), v6, hres, ?_, ?_⟩
  · rw [hsubEq, push_length, push_length]
  · rw [push_length, push_length, push_length, hlen3, push_length, push_length]
    omega

/-- Build `EventOutput.clockOutputs original writer` in 9 nodes. -/
def buildClockOutputs (s : DagState) (x y n orig writ : ℕ) : DagState × ℕ :=
  let (s, ca1) := s.push (.wire (x + y) x idE)
  let (s, left) := s.push (.comp (x + y) orig ca1)
  let (s, na1) := s.push (.wire (x + y) y (shiftE x))
  let (s, right) := s.push (.comp (x + y) writ na1)
  let (s, app1) := s.push (.append (x + y) left right)
  let (s, ca2) := s.push (.wire ((x + y) + n) (x + y) idE)
  let (s, mid) := s.push (.comp ((x + y) + n) app1 ca2)
  let (s, na2) := s.push (.wire ((x + y) + n) n (shiftE (x + y)))
  s.push (.append ((x + y) + n) mid na2)

private theorem buildClockOutputs_spec {s : DagState} (hV : s.Valid) {x y o v n orig writ : ℕ}
    {Corig : Circuit signature x o} {Cwrit : Circuit signature y v}
    (ho : s.Has orig Corig) (hw : s.Has writ Cwrit) :
    let res := s.buildClockOutputs x y n orig writ
    s.Extends res.1 ∧ res.1.Valid ∧
      res.1.Has res.2 (EventOutput.clockOutputs (n := n) Corig Cwrit) ∧
      res.1.nodes.length = s.nodes.length + 9 := by
  dsimp only [buildClockOutputs]
  obtain ⟨e1, v1, hca1⟩ := push_with_extension <|
    push_wire hV idE (Fin.castAdd y : Fin x → Fin (x + y))
      (fun _ => by simp [eval_affine])
  obtain ⟨e2, v2, hleft⟩ := push_with_extension (push_comp v1 hca1 (e1.has hV.1 ho))
  obtain ⟨e3, v3, hna1⟩ := push_with_extension <|
    push_wire v2 (shiftE x) (Fin.natAdd x : Fin y → Fin (x + y))
      (fun i => by simp [eval_affine]; omega)
  obtain ⟨e4, v4, hright⟩ := push_with_extension <|
    push_comp v3 hna1 ((e1.trans (e2.trans e3)).has hV.1 hw)
  obtain ⟨e5, v5, happ1⟩ := push_with_extension <|
    push_append v4 ((e3.trans e4).has v2.1 hleft) hright
  obtain ⟨e6, v6, hca2⟩ := push_with_extension <|
    push_wire v5 idE (Fin.castAdd n : Fin (x + y) → Fin ((x + y) + n))
      (fun _ => by simp [eval_affine])
  obtain ⟨e7, v7, hmid⟩ := push_with_extension (push_comp v6 hca2 (e6.has v5.1 happ1))
  obtain ⟨e8, v8, hna2⟩ := push_with_extension <|
    push_wire v7 (shiftE (x + y))
      (Fin.natAdd (x + y) : Fin n → Fin ((x + y) + n)) (fun i => by simp [eval_affine]; omega)
  obtain ⟨e9, v9, hres⟩ := push_with_extension (push_append v8 (e8.has v7.1 hmid) hna2)
  refine ⟨e1.trans (e2.trans (e3.trans (e4.trans (e5.trans (e6.trans
    (e7.trans (e8.trans e9))))))), v9, hres, ?_⟩
  simp only [push_length]

/-- Build the full augmented public circuit from pure-data leaf tables and an advice slice.
Returns `(dag, adviceSubIdx)`. -/
def buildAugmentedGraphRaw (origLeaves writerLeaves : ClockLeaves)
    (r w n t pc adviceLen base : ℕ) (addrsSlice valsSlice : List ℕ) : AugDag × ℕ :=
  let W := w + 1
  let kOrig := busWidth r W pc t
  let u := writerTicks W n t
  let kWriter := busWidth 40 W 0 u
  let x := clockWidth (rowWidth r kOrig) (W + 1) t
  let y := clockWidth (rowWidth 40 kWriter) (W + 1) u
  let o := t * ((r + 2) * 1) + t * outputWidth W + 1
  let c := u * ((40 + 2) * 1)
  let v := c + u * outputWidth W
  let nReads := StreamPipeline.bitCount W n t
  let outW := (o + v) + nReads
  let s := DagState.empty
  let (s, origClock) := s.buildEventCircuitryRaw r W kOrig t origLeaves
  let ((s, orig), subIdx) := s.buildCheckMemorySlice x (t * ((r + 2) * 1)) t W
    adviceLen base addrsSlice valsSlice origClock
  let (s, writ) := s.buildEventCircuitryRaw 40 W kWriter u writerLeaves
  let (s, clkOut) := s.buildClockOutputs x y nReads orig writ
  let (s, idOut) := s.push (.wire outW outW idE)
  let (s, wIn) := s.push (.wire outW (t * 3 + (u * probeWidth W + nReads))
    (DagWires.writerInputsExpr (t * 3) o c u w (DagWires.writerSourceExpr r W t)))
  let (s, wChk) := s.buildAugmentedWriterCheck (a := W + 1) (w := w) (t * 3) u nReads []
    (DagWires.writerSourceExpr r W t) (writerBase r W t)
  let (s, chk) := s.push (.comp outW wChk wIn)
  let (s, app) := s.push (.append outW idOut chk)
  let (s, root) := s.push (.comp ((x + y) + nReads) app clkOut)
  (s.toDag root, subIdx)

end DagState

/-- Sliced `AugDag` for `PublicCount.augmentedGraphCircuit`. -/
def augmentedDagSlice (emit : EventOutput.Family) (addr : AddressFamily)
    (sel : SelectFamily) (cmp : RowAdjacency.Family) (family : PublicControl.Family)
    (alu : ExactArithmetic.Family) {r : ℕ} (w n t : ℕ)
    (p : List (Instruction .exact r)) (pc : ℕ) (dst : Fin 23)
    (adviceLen base : ℕ) (addrsSlice valsSlice : List ℕ) : AugDag :=
  let W := w + 1
  let kOrig := busWidth r W pc t
  let u := writerTicks W n t
  let kWriter := busWidth 40 W 0 u
  (DagState.buildAugmentedGraphRaw
    (ClockLeaves.ofFamilies emit addr sel cmp family alu W kOrig p)
    (ClockLeaves.ofFamilies emit addr sel cmp family alu W kWriter (writerInstructions dst))
    r w n t pc adviceLen base addrsSlice valsSlice).1

/-- Index of the single advice-substitution node in `augmentedDagSlice` and `augmentedDag`. -/
def augmentedDagAdviceSubIdx {r : ℕ} (t : ℕ) (p : List (Instruction .exact r)) : ℕ :=
  104 + 68 * batchLookupCircuit.depth t (pcBits p.length)

/-- Full `AugDag` realizing `PublicCount.augmentedGraphCircuit`. -/
def augmentedDag (emit : EventOutput.Family) (addr : AddressFamily)
    (sel : SelectFamily) (cmp : RowAdjacency.Family) (family : PublicControl.Family)
    (alu : ExactArithmetic.Family) {r : ℕ} (w n t : ℕ)
    (p : List (Instruction .exact r)) (s : Registers r)
    (advice : List (Fin (2 ^ ((w + 1) + 1)) × Fin (2 ^ (w + 1))))
    (dst : Fin 23) : AugDag :=
  augmentedDagSlice emit addr sel cmp family alu w n t p s.pc dst
    advice.length 0 (advice.map (·.1.val)) (advice.map (·.2.val))

theorem augmentedDagSlice_full_eq (emit : EventOutput.Family) (addr : AddressFamily)
    (sel : SelectFamily) (cmp : RowAdjacency.Family) (family : PublicControl.Family)
    (alu : ExactArithmetic.Family) {r : ℕ} (w n t : ℕ)
    (p : List (Instruction .exact r)) (s : Registers r)
    (advice : List (Fin (2 ^ ((w + 1) + 1)) × Fin (2 ^ (w + 1))))
    (dst : Fin 23) :
    augmentedDagSlice emit addr sel cmp family alu w n t p s.pc dst
        advice.length 0 (advice.map (·.1.val)) (advice.map (·.2.val)) =
      augmentedDag emit addr sel cmp family alu w n t p s advice dst := rfl

/-- Every `augmentedDagSlice` is well-formed and has bounded wires for any advice slice. -/
theorem augmentedDagSlice_valid (emit : EventOutput.Family) (addr : AddressFamily)
    (sel : SelectFamily) (cmp : RowAdjacency.Family) (family : PublicControl.Family)
    (alu : ExactArithmetic.Family) {r : ℕ} (w n t : ℕ)
    (p : List (Instruction .exact r)) (pc : ℕ) (dst : Fin 23)
    (h : WriterFits r (w + 1) n t)
    (adviceLen base : ℕ) (addrsSlice valsSlice : List ℕ) :
    let D := augmentedDagSlice emit addr sel cmp family alu w n t p pc dst
      adviceLen base addrsSlice valsSlice
    D.ChildrenEarlier ∧ D.WiresBounded ∧ D.root < D.nodes.length ∧
      D.nodes.length = 253 +
        68 * batchLookupCircuit.depth t (pcBits p.length) +
        39 * Nat.clog 2 (adviceLen + t) +
        68 * batchLookupCircuit.depth (writerTicks (w + 1) n t)
          (pcBits (writerInstructions dst).length) +
        39 * Nat.clog 2 ((t * 3 + writerTicks (w + 1) n t) +
          StreamPipeline.bitCount (w + 1) n t) := by
  dsimp only [augmentedDagSlice, DagState.buildAugmentedGraphRaw]
  set W := w + 1
  set kOrig := busWidth r W pc t
  set u := writerTicks W n t
  set kWriter := busWidth 40 W 0 u
  set x := clockWidth (rowWidth r kOrig) (W + 1) t
  set y := clockWidth (rowWidth 40 kWriter) (W + 1) u
  set o := t * ((r + 2) * 1) + t * outputWidth W + 1
  set c := u * ((40 + 2) * 1)
  set v := c + u * outputWidth W
  set nReads := StreamPipeline.bitCount W n t
  set outW := (o + v) + nReads
  set origL := ClockLeaves.ofFamilies emit addr sel cmp family alu W kOrig p
  set writL :=
    ClockLeaves.ofFamilies emit addr sel cmp family alu W kWriter (writerInstructions dst)
  have h1 := DagState.buildEventCircuitryRaw_spec DagState.empty_valid emit addr sel cmp family alu
    W kOrig t (word_le_busWidth r W pc t) p
  rcases hr1 : DagState.empty.buildEventCircuitryRaw r W kOrig t origL with ⟨s1, origClock⟩
  dsimp only
  rw [show ClockLeaves.ofFamilies emit addr sel cmp family alu W kOrig p = origL from rfl,
    hr1] at h1
  obtain ⟨e1, v1, horigClock, hlen1⟩ := h1
  have h2 := DagState.buildCheckMemorySlice_has (adviceLen := adviceLen) (base := base)
    v1 addrsSlice valsSlice horigClock
  rcases hr2 : s1.buildCheckMemorySlice x (t * ((r + 2) * 1)) t W adviceLen base
      addrsSlice valsSlice origClock with ⟨⟨s2, orig⟩, subIdx⟩
  dsimp only
  change s1.Extends (s1.buildCheckMemorySlice x (t * ((r + 2) * 1)) t W adviceLen base
      addrsSlice valsSlice origClock).1.1 ∧ _ at h2
  rw [hr2] at h2
  obtain ⟨e2, v2, ⟨Corig, horig⟩, _, hlen2⟩ := h2
  have h3 := DagState.buildEventCircuitryRaw_spec v2 emit addr sel cmp family alu
    W kWriter u (word_le_busWidth 40 W 0 u) (writerInstructions dst)
  rcases hr3 : s2.buildEventCircuitryRaw 40 W kWriter u writL with ⟨s3, writ⟩
  dsimp only
  rw [show ClockLeaves.ofFamilies emit addr sel cmp family alu W kWriter
    (writerInstructions dst) = writL from rfl, hr3] at h3
  obtain ⟨e3, v3, hwrit, hlen3⟩ := h3
  have h4 := DagState.buildClockOutputs_spec (n := nReads) v3 (e3.has v2.1 horig) hwrit
  rcases hr4 : s3.buildClockOutputs x y nReads orig writ with ⟨s4, clkOut⟩
  dsimp only
  change s3.Extends (s3.buildClockOutputs x y nReads orig writ).1 ∧ _ at h4
  rw [hr4] at h4
  obtain ⟨e4, v4, hclkOut, hlen4⟩ := h4
  obtain ⟨e5, v5, hidOut⟩ := DagState.push_with_extension <|
    DagState.push_id v4 outW
  rcases hr5 : s4.push (.wire outW outW idE) with ⟨s5, idOut⟩
  dsimp only
  rw [hr5] at e5 v5 hidOut
  obtain ⟨e6, v6, hwIn⟩ := DagState.push_with_extension <|
    DagState.push_wire v5
      (DagWires.writerInputsExpr (t * 3) o c u w (DagWires.writerSourceExpr r W t))
      (EventOutput.writerInputs (t * 3) o c u w nReads (writerSourceIndex r W t))
      (DagWires.eval_writerInputsExpr (writerSourceIndex r W t)
        (DagWires.eval_writerSourceExpr r W t))
  rcases hr6 : s5.push (.wire outW (t * 3 + (u * probeWidth W + nReads))
    (DagWires.writerInputsExpr (t * 3) o c u w (DagWires.writerSourceExpr r W t))) with ⟨s6, wIn⟩
  dsimp only
  rw [hr6] at e6 v6 hwIn
  have hbase : Fits W (writerBase r W t) := h.of_le (Nat.le_add_right _ _)
  have h7 := DagState.buildAugmentedWriterCheck_spec (a := W + 1) (w := w) v6 (t * 3) u nReads
    ([] : List (Fin (2 ^ (W + 1)) × Fin (2 ^ (w + 1))))
    (writerSource r W t hbase) (DagWires.writerSourceExpr r W t)
    (fun j => DagWires.eval_writerSourceExpr r W t j)
    (writerReadAddress r W n t h) (writerBase r W t) (fun _ => rfl)
  rcases hr7 : s6.buildAugmentedWriterCheck (a := W + 1) (w := w) (t * 3) u nReads []
    (DagWires.writerSourceExpr r W t) (writerBase r W t) with ⟨s7, wChk⟩
  dsimp only
  rw [hr7] at h7
  obtain ⟨e7, v7, hwChk, hlen7⟩ := h7
  obtain ⟨e8, v8, hchk⟩ := DagState.push_with_extension <|
    DagState.push_comp v7 (e7.has v6.1 hwIn) hwChk
  obtain ⟨e9, v9, happ⟩ := DagState.push_with_extension <|
    DagState.push_append v8 ((e6.trans (e7.trans e8)).has v5.1 hidOut) hchk
  obtain ⟨v10, hroot⟩ := DagState.push_comp v9
    ((e5.trans (e6.trans (e7.trans (e8.trans e9)))).has v4.1 hclkOut) happ
  refine ⟨DagState.toDag_wf v10 _, DagState.toDag_wiresBounded v10 _, hroot.1, ?_⟩
  dsimp only [DagState.toDag]
  have step {a b : DagState} {x : AugNode} {i : ℕ} (hx : a.push x = (b, i)) :
      b.nodes.length = a.nodes.length + 1 := by
    simpa only [hx] using DagState.push_length a x
  rw [DagState.push_length, DagState.push_length, DagState.push_length, hlen7,
    step hr6, step hr5, hlen4, hlen3, hlen2, hlen1]
  simp only [DagState.empty, List.length_nil, Nat.zero_add]
  omega

/-- `augmentedDag` realizes `PublicCount.augmentedGraphCircuit` with exact gate-code equality. -/
theorem augmentedDag_realizes (emit : EventOutput.Family) (addr : AddressFamily)
    (sel : SelectFamily) (cmp : RowAdjacency.Family) (family : PublicControl.Family)
    (alu : ExactArithmetic.Family) {r : ℕ} (w n t : ℕ)
    (p : List (Instruction .exact r)) (s : Registers r)
    (advice : List (Fin (2 ^ ((w + 1) + 1)) × Fin (2 ^ (w + 1))))
    (dst : Fin 23) (h : WriterFits r (w + 1) n t) :
    let D := augmentedDag emit addr sel cmp family alu w n t p s advice dst
    D.Realizes D.root
      (augmentedGraphCircuit emit addr sel cmp family alu w n t p s advice dst h) := by
  dsimp only [augmentedDag, augmentedDagSlice, DagState.buildAugmentedGraphRaw]
  set addrs := advice.map (·.1.val)
  set vals := advice.map (·.2.val)
  set kOrig := busWidth r (w + 1) s.pc t
  set u := writerTicks (w + 1) n t
  set kWriter := busWidth 40 (w + 1) 0 u
  set x := clockWidth (rowWidth r kOrig) ((w + 1) + 1) t
  set y := clockWidth (rowWidth 40 kWriter) ((w + 1) + 1) u
  set o := t * ((r + 2) * 1) + t * outputWidth (w + 1) + 1
  set c := u * ((40 + 2) * 1)
  set v := c + u * outputWidth (w + 1)
  set nReads := StreamPipeline.bitCount (w + 1) n t
  set outW := (o + v) + nReads
  set origL := ClockLeaves.ofFamilies emit addr sel cmp family alu (w + 1) kOrig p
  set writL :=
    ClockLeaves.ofFamilies emit addr sel cmp family alu (w + 1) kWriter (writerInstructions dst)
  have h1 := DagState.buildEventCircuitryRaw_spec DagState.empty_valid emit addr sel cmp family alu
    (w + 1) kOrig t (word_le_busWidth r (w + 1) s.pc t) p
  rcases hr1 : DagState.empty.buildEventCircuitryRaw r (w + 1) kOrig t origL with ⟨s1, origClock⟩
  dsimp only
  rw [show ClockLeaves.ofFamilies emit addr sel cmp family alu (w + 1) kOrig p = origL from rfl,
    hr1] at h1
  obtain ⟨e1, v1, horigClock, _⟩ := h1
  have h2 := DagState.buildCheckMemorySlice_spec_full v1 advice horigClock
  rcases hr2 : s1.buildCheckMemorySlice x (t * ((r + 2) * 1)) t (w + 1) advice.length 0
      addrs vals origClock with ⟨⟨s2, orig⟩, subIdx⟩
  dsimp only
  change s1.Extends (s1.buildCheckMemorySlice x (t * ((r + 2) * 1)) t (w + 1) advice.length 0
      addrs vals origClock).1.1 ∧ _ at h2
  rw [hr2] at h2
  obtain ⟨e2, v2, horig, _, _⟩ := h2
  have h3 := DagState.buildEventCircuitryRaw_spec v2 emit addr sel cmp family alu
    (w + 1) kWriter u (word_le_busWidth 40 (w + 1) 0 u) (writerInstructions dst)
  rcases hr3 : s2.buildEventCircuitryRaw 40 (w + 1) kWriter u writL with ⟨s3, writ⟩
  dsimp only
  rw [show ClockLeaves.ofFamilies emit addr sel cmp family alu (w + 1) kWriter
    (writerInstructions dst) = writL from rfl, hr3] at h3
  obtain ⟨e3, v3, hwrit, _⟩ := h3
  have h4 := DagState.buildClockOutputs_spec (n := nReads) v3 (e3.has v2.1 horig) hwrit
  rcases hr4 : s3.buildClockOutputs x y nReads orig writ with ⟨s4, clkOut⟩
  dsimp only
  change s3.Extends (s3.buildClockOutputs x y nReads orig writ).1 ∧ _ at h4
  rw [hr4] at h4
  obtain ⟨e4, v4, hclkOut, _⟩ := h4
  obtain ⟨e5, v5, hidOut⟩ := DagState.push_with_extension <|
    DagState.push_id v4 outW
  rcases hr5 : s4.push (.wire outW outW idE) with ⟨s5, idOut⟩
  dsimp only
  rw [hr5] at e5 v5 hidOut
  obtain ⟨e6, v6, hwIn⟩ := DagState.push_with_extension <|
    DagState.push_wire v5
      (DagWires.writerInputsExpr (t * 3) o c u w (DagWires.writerSourceExpr r (w + 1) t))
      (EventOutput.writerInputs (t * 3) o c u w nReads (writerSourceIndex r (w + 1) t))
      (DagWires.eval_writerInputsExpr (writerSourceIndex r (w + 1) t)
        (DagWires.eval_writerSourceExpr r (w + 1) t))
  rcases hr6 : s5.push (.wire outW (t * 3 + (u * probeWidth (w + 1) + nReads))
    (DagWires.writerInputsExpr (t * 3) o c u w (DagWires.writerSourceExpr r (w + 1) t))) with
    ⟨s6, wIn⟩
  dsimp only
  rw [hr6] at e6 v6 hwIn
  have hbase : Fits (w + 1) (writerBase r (w + 1) t) := h.of_le (Nat.le_add_right _ _)
  have h7 := DagState.buildAugmentedWriterCheck_spec (a := (w + 1) + 1) (w := w) v6 (t * 3) u nReads
    ([] : List (Fin (2 ^ ((w + 1) + 1)) × Fin (2 ^ (w + 1))))
    (writerSource r (w + 1) t hbase) (DagWires.writerSourceExpr r (w + 1) t)
    (fun j => DagWires.eval_writerSourceExpr r (w + 1) t j)
    (writerReadAddress r (w + 1) n t h) (writerBase r (w + 1) t) (fun _ => rfl)
  rcases hr7 : s6.buildAugmentedWriterCheck (a := (w + 1) + 1) (w := w) (t * 3) u nReads []
    (DagWires.writerSourceExpr r (w + 1) t) (writerBase r (w + 1) t) with ⟨s7, wChk⟩
  dsimp only
  rw [hr7] at h7
  obtain ⟨e7, v7, hwChk, _⟩ := h7
  obtain ⟨e8, v8, hchk⟩ := DagState.push_with_extension <|
    DagState.push_comp v7 (e7.has v6.1 hwIn) hwChk
  obtain ⟨e9, v9, happ⟩ := DagState.push_with_extension <|
    DagState.push_append v8 ((e6.trans (e7.trans e8)).has v5.1 hidOut) hchk
  obtain ⟨_, hroot⟩ := DagState.push_comp v9
    ((e5.trans (e6.trans (e7.trans (e8.trans e9)))).has v4.1 hclkOut) happ
  dsimp only [augmentedGraphCircuit, EventOutput.attachWriter, graphCircuit, writerClock]
  exact DagState.toDag_realizes hroot _

/-- `augmentedDag`'s root code equals `(PublicCount.augmentedGraphCircuit ...).code`. -/
theorem augmentedDag_rootCode (emit : EventOutput.Family) (addr : AddressFamily)
    (sel : SelectFamily) (cmp : RowAdjacency.Family) (family : PublicControl.Family)
    (alu : ExactArithmetic.Family) {r : ℕ} (w n t : ℕ)
    (p : List (Instruction .exact r)) (s : Registers r)
    (advice : List (Fin (2 ^ ((w + 1) + 1)) × Fin (2 ^ (w + 1))))
    (dst : Fin 23) (h : WriterFits r (w + 1) n t) :
    let D := augmentedDag emit addr sel cmp family alu w n t p s advice dst
    D.code D.root =
      (augmentedGraphCircuit emit addr sel cmp family alu w n t p s advice dst h).code :=
  (augmentedDag_realizes emit addr sel cmp family alu w n t p s advice dst h).code

/-- The `adviceSubIdx` returned by `buildAugmentedGraphRaw` equals `augmentedDagAdviceSubIdx`. -/
theorem buildAugmentedGraphRaw_subIdx (emit : EventOutput.Family) (addr : AddressFamily)
    (sel : SelectFamily) (cmp : RowAdjacency.Family) (family : PublicControl.Family)
    (alu : ExactArithmetic.Family) {r : ℕ} (w n t : ℕ)
    (p : List (Instruction .exact r)) (pc : ℕ) (dst : Fin 23)
    (adviceLen base : ℕ) (addrsSlice valsSlice : List ℕ) :
    let W := w + 1
    let kOrig := busWidth r W pc t
    let u := writerTicks W n t
    let kWriter := busWidth 40 W 0 u
    (DagState.buildAugmentedGraphRaw
      (ClockLeaves.ofFamilies emit addr sel cmp family alu W kOrig p)
      (ClockLeaves.ofFamilies emit addr sel cmp family alu W kWriter (writerInstructions dst))
      r w n t pc adviceLen base addrsSlice valsSlice).2 =
      augmentedDagAdviceSubIdx t p := by
  dsimp only [DagState.buildAugmentedGraphRaw, DagState.buildCheckMemorySlice,
    DagState.buildAdviceTraceCheckSlice, augmentedDagAdviceSubIdx]
  have h1 := (DagState.buildEventCircuitryRaw_spec DagState.empty_valid emit addr sel cmp family alu
    (w + 1) (busWidth r (w + 1) pc t) t (word_le_busWidth r (w + 1) pc t) p).2.2.2
  simp only [DagState.push_index, DagState.push_length, DagState.empty, List.length_nil,
    Nat.zero_add] at h1 ⊢
  omega

end Cslib.WordRAM.RegisterTrace.Compiler
