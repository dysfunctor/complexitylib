/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeLocalEncPrimitives
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeLocalGuardColumn
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeLocalEncPrimitives
import all CslibFrontier.Computability.WordRAM.Trace.CircuitDagSliceLocality

/-!
# Pure mathematical bridges for local directory gather (`D3b`)

This module establishes the five pure bridges that let the fixed-before-`n` WordRAM gather program
(`D4`) construct every `SegmentIssuer.Stored` local job descriptor in `O(poly)` per vertex without
rebuilding DAGs or evaluating `BlockTables` permutations on the fly:

1. **Sort-trace binary descent (`sortTraceTable`, `findLeafForGate_eq_findLeafRec`,
   `findLeafForArg_eq_findLeafRec`, `augmentedDagSlice_sortTraceSymm`)**: both children of every
   `buildSortTraceAux` node share the same child pair `(sT, sF)`, so `findLeafForGate` and
   `findLeafForArg` reduce to `findLeafRec` on a `d - 1`-entry static table.
2. **Prefix-zero lane embeddings (`IsPrefixZeroEmbed`, `isPrefixZeroEmbed_iterationLaneEmbed`)**:
   every shrinking/refresh/block/iteration lane embedding prepends `m - r` zero bits before `s`,
   so `equivFin (g + f s)` and `lsbValue (laneXor seed (ofFn (f s)))` reduce to native XOR.
3. **Halo affine-XOR table (`bitShiftEntry`, `orbitHaloEntry`, `orbitHaloEntry_eq`)**:
   every `bitShift` (and `orbitEmbedding`) index evaluates for all `s : BitString r` as
   `staticBase + (xorRow ^^^ sVal) * stride`.
4. **Level half-arc XOR table (`levelArcEntry`, `arcNumber_halfArc_eq_xor`)**:
   every incident half-arc `L.halfArc (b, s) side` has arc number `arcBase + (xorMask ^^^ sVal)`.
5. **Wire-format decompositions (`delimit_eLocalJobStatic`, `eLocalJobLane_eq`,
   `eFreeWindowParamsBin_eq`, `contiguous_drop_take`)**: exact bit-level decompositions of
   `delimit (eLocalJobStatic (base, lane))`, `eLocalJobLane`, and `eFreeWindowParamsBin` into
   static prefixes plus primitive-encoded dynamic fields.
-/

@[expose] public section

namespace Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob

open Turing Turing.MultiTapeTM Universal
open Cslib.WordRAM Cslib.WordRAM.RegisterTrace Cslib.WordRAM.RegisterTrace.Compiler
open Cslib.WordRAM.RegisterTrace.Compiler.PublicCount
open Cslib.WordRAM.RegisterTrace.Jobs Cslib.WordRAM.RegisterTrace.Jobs.SegmentIssuer
open Cslib.WordRAM.RegisterTrace.Jobs.Writer
open Cslib.WordRAM.Probe.NativeTraceCheck
open Cslib.Circuits.Boolean Cslib.Circuits.Boolean.Dag Cslib.Circuits.Boolean.WireExpr
open Cslib.Circuits.Frontier.ShrinkPacking
open Cslib.Circuits.Frontier.ShrinkPacking.Geometry
open Cslib.Circuits.Frontier.ShrinkPacking.Recipe
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.BlockTables
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.RefreshNumbering
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock
open Cslib.Circuits.Arithmetic.ParseTable

/-! ### Part 1: Sort-trace binary descent tables (`FindLeafLoop`) -/

/-- Extract the linear `d - 1`-entry pair table `(f l, f r)` by following the left spine of a
symmetric `buildSortTraceAux` DAG node. -/
def sortTraceTable (D : AugDag) (f : ℕ → ℕ) : ℕ → ℕ → List (ℕ × ℕ)
  | 0, _ => []
  | 1, _ => []
  | d + 2, node =>
    match sortTraceChildren D node with
    | none => []
    | some (l, r) => (f l, f r) :: sortTraceTable D f (d + 1) l

/-- Structural symmetry of a `buildSortTraceAux` node: at every depth `≥ 2`, both children exist
and (when depth `≥ 3`) share the exact same `sortTraceChildren`. -/
def SortTraceSymm (D : AugDag) : ℕ → ℕ → Prop
  | 0, _ => True
  | 1, _ => True
  | d + 2, node =>
    ∃ l r, sortTraceChildren D node = some (l, r) ∧
      (d = 0 ∨ sortTraceChildren D l = sortTraceChildren D r) ∧
      SortTraceSymm D (d + 1) l ∧ SortTraceSymm D (d + 1) r

theorem sortTraceTable_eq_of_children_eq {D : AugDag} {f : ℕ → ℕ} :
    ∀ d {a b : ℕ}, (d ≤ 1 ∨ sortTraceChildren D a = sortTraceChildren D b) →
      sortTraceTable D f d a = sortTraceTable D f d b
  | 0, _, _, _ => rfl
  | 1, _, _, _ => rfl
  | d + 2, a, b, h => by
    have hch : sortTraceChildren D a = sortTraceChildren D b := by
      rcases h with hle | heq
      · omega
      · exact heq
    simp only [sortTraceTable, hch]

theorem sortTraceTable_length {D : AugDag} {f : ℕ → ℕ} :
    ∀ d {node : ℕ}, 1 ≤ d → SortTraceSymm D d node →
      (sortTraceTable D f d node).length = d - 1
  | 0, _, hd, _ => by omega
  | 1, _, _, _ => rfl
  | d + 2, node, _, hS => by
    obtain ⟨l, r, hch, _, hSl, _⟩ := hS
    simp only [sortTraceTable, hch, List.length_cons]
    rw [sortTraceTable_length (d + 1) (by omega) hSl]
    omega

theorem countSortLeaves_eq_findLeafRec {D : AugDag} {weight : ℕ → ℕ} :
    ∀ d {node : ℕ} (g : ℕ), 1 ≤ d → SortTraceSymm D d node →
      countSortLeaves (sortTraceChildren D) weight d node g =
        findLeafRec (sortTraceTable D weight d node) g
  | 0, _, _, hd, _ => by omega
  | 1, _, _, _, _ => rfl
  | d + 2, node, g, _, hS => by
    obtain ⟨l, r, hch, hlr, hSl, hSr⟩ := hS
    have hTblEq : sortTraceTable D weight (d + 1) l = sortTraceTable D weight (d + 1) r :=
      sortTraceTable_eq_of_children_eq (d + 1) (by
        rcases hlr with rfl | heq
        · left; omega
        · right; exact heq)
    have hLen : (sortTraceTable D weight (d + 1) l).length = d := by
      simpa using sortTraceTable_length (D := D) (f := weight) (d + 1) (by omega) hSl
    simp only [countSortLeaves, sortTraceTable, hch, findLeafRec, hLen]
    split
    · exact countSortLeaves_eq_findLeafRec (d + 1) g (by omega) hSl
    · split
      · rw [countSortLeaves_eq_findLeafRec (d + 1) (g - weight l) (by omega) hSr, hTblEq]
      · rfl

theorem findLeafForGate_eq_findLeafRec {D : AugDag} {K : DagCache} :
    ∀ d {node : ℕ} (g : ℕ), 1 ≤ d → SortTraceSymm D d node →
      findLeafForGate D K d node g = findLeafRec (sortTraceTable D K.size d node) g :=
  countSortLeaves_eq_findLeafRec

theorem findLeafForArg_eq_findLeafRec {D : AugDag} {K : DagCache} :
    ∀ d {node : ℕ} (k : ℕ), 1 ≤ d → SortTraceSymm D d node →
      findLeafForArg D K d node k = findLeafRec (sortTraceTable D K.arity d node) k :=
  countSortLeaves_eq_findLeafRec

/-- Every `buildSortTraceAux` call produces symmetric `(sT, sF)` sharing `sortTraceChildren`. -/
theorem buildSortTraceAux_symm {D : AugDag} {r cmpT cmpF : ℕ} :
    ∀ d (st : DagState),
      (DagState.buildSortTraceAux r cmpT cmpF d st).1.InDag D →
      let roots := sortTraceRoots (DagState.buildSortTraceAux r cmpT cmpF d st)
      SortTraceSymm D d roots.1 ∧ SortTraceSymm D d roots.2 ∧
        (d ≤ 1 ∨ sortTraceChildren D roots.1 = sortTraceChildren D roots.2)
  | 0, _, _ => ⟨trivial, trivial, Or.inl (by omega)⟩
  | 1, _, _ => ⟨trivial, trivial, Or.inl (by omega)⟩
  | d + 2, st, hIn => by
    obtain ⟨hPrev, hT, hF⟩ := buildSortTraceAux_chains hIn
    obtain ⟨hl, hr, heq⟩ := buildSortTraceAux_symm (d + 1) st hPrev
    have same := heq.imp_left (fun h => show d = 0 by omega)
    exact ⟨⟨_, _, hT.children, same, hl, hr⟩, ⟨_, _, hF.children, same, hl, hr⟩,
      Or.inr (hT.children.trans hF.children.symm)⟩

open PairSweep.DescriptorRelocation (comparator) in
/-- `buildTraceCheck` embeds a symmetric sort-trace root reachable via `sortTraceOfAtc`. -/
theorem buildTraceCheck_symm {D : AugDag} {s4 : DagState} {d W : ℕ}
    {s5 : DagState} {tcN subN atcN : ℕ} {inpA : ℕ}
    (hr5 : s4.buildTraceCheck d (W + 1) W = (s5, tcN))
    (hAtc : D.nodes[atcN]? = some (.comp inpA tcN subN))
    (hIn5 : s5.InDag D) :
    ∃ stN, sortTraceOfAtc D atcN = some stN ∧ SortTraceSymm D d stN := by
  set RW := ((W + 1) + d) + (((W + 1) + (W + W)) + 1)
  obtain ⟨st2, _, cmpT, cmpF, _, _, stN, _, _, _, _, _, _, ht3, hInSt3, -, -,
    hxTc, hxMid, -, hxSrt, -⟩ := buildTraceCheck_sort hr5 hIn5
  have hSym := buildSortTraceAux_symm (D := D) (r := RW) (cmpT := cmpT) (cmpF := cmpF) d st2
    (by rw [ht3]; exact hInSt3)
  rw [ht3] at hSym
  exact ⟨stN, by simp [sortTraceOfAtc, compChild?, hAtc, hxTc, hxMid, hxSrt], hSym.1⟩

/-- Every empty-slice `augmentedDagSlice` has a symmetric sort-trace root at `atc`. -/
theorem augmentedDagSlice_sortTraceSymm
    (emit : EventOutput.Family) (addr : PublicWiring.AddressFamily)
    (sel : PublicWiring.SelectFamily) (cmp : RowAdjacency.Family)
    (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    {r : ℕ} (w n t : ℕ) (p : List (Instruction .exact r)) (pc : ℕ) (dst : Fin 23)
    (_hfit : WriterFits r (w + 1) n t) (adviceLen : ℕ) :
    let D := augmentedDagSlice emit addr sel cmp family alu w n t p pc dst adviceLen 0 [] []
    let d := Nat.clog 2 (adviceLen + t)
    let atc := augmentedDagAdviceSubIdx t p + 12 + 39 * d
    ∃ st, sortTraceOfAtc D atc = some st ∧ SortTraceSymm D d st := by
  obtain ⟨_, _, _, hr5, hAtc, hIn5⟩ :=
    augmentedDagSlice_traceCheck emit addr sel cmp family alu w n t p pc dst _hfit
      adviceLen 0 [] []
  exact buildTraceCheck_symm hr5 hAtc hIn5

/-- Static `(d - 1)`-entry size table for `windowGateRange`. -/
def windowGateTable (emit : EventOutput.Family) (addr : PublicWiring.AddressFamily)
    (sel : PublicWiring.SelectFamily) (cmp : RowAdjacency.Family)
    (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    {r : ℕ} (w n t : ℕ) (p : List (Instruction .exact r)) (pc : ℕ) (dst : Fin 23)
    (adviceLen : ℕ) : List (ℕ × ℕ) :=
  let D0 := augmentedDagSlice emit addr sel cmp family alu w n t p pc dst adviceLen 0 [] []
  let d := Nat.clog 2 (adviceLen + t)
  let atc := augmentedDagAdviceSubIdx t p + 12 + 39 * d
  let st := (sortTraceOfAtc D0 atc).getD 0
  sortTraceTable D0 D0.cache.size d st

/-- Static `(d - 1)`-entry arity table for `windowLinkRange`. -/
def windowArgTable (emit : EventOutput.Family) (addr : PublicWiring.AddressFamily)
    (sel : PublicWiring.SelectFamily) (cmp : RowAdjacency.Family)
    (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    {r : ℕ} (w n t : ℕ) (p : List (Instruction .exact r)) (pc : ℕ) (dst : Fin 23)
    (adviceLen : ℕ) : List (ℕ × ℕ) :=
  let D0 := augmentedDagSlice emit addr sel cmp family alu w n t p pc dst adviceLen 0 [] []
  let d := Nat.clog 2 (adviceLen + t)
  let atc := augmentedDagAdviceSubIdx t p + 12 + 39 * d
  let st := (sortTraceOfAtc D0 atc).getD 0
  sortTraceTable D0 D0.cache.arity d st

theorem windowGateRange_eq_findLeafRec
    (emit : EventOutput.Family) (addr : PublicWiring.AddressFamily)
    (sel : PublicWiring.SelectFamily) (cmp : RowAdjacency.Family)
    (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    {r : ℕ} (w n t : ℕ) (p : List (Instruction .exact r)) (pc : ℕ) (dst : Fin 23)
    (checker : Desc) (ht : 2 ≤ t) (hfit : WriterFits r (w + 1) n t)
    (adviceLen R first count : ℕ) :
    let D0 := augmentedDagSlice emit addr sel cmp family alu w n t p pc dst adviceLen 0 [] []
    let d := Nat.clog 2 (adviceLen + t)
    let Z := 2 ^ d - (adviceLen + t)
    let gOff := D0.cache.size (augmentedDagAdviceSubIdx t p - 3) + 2
    let litBase := R * (2 * n - 1) * 6
    let headLen := (Cslib.Encoding.delimit (eDesc checker)).length
    let inputs := augInputCount r (w + 1) n t pc
    let gLo := vertBound litBase n headLen first - inputs
    let tbl := windowGateTable emit addr sel cmp family alu w n t p pc dst adviceLen
    let qLo := findLeafRec tbl (gLo - gOff + 1) - 1
    let qHi := findLeafRec tbl (gLo + (count + 1) - gOff)
    let base := min adviceLen (2 * qLo - Z)
    let hiRow := min adviceLen (2 * qHi - Z)
    tbl.length = d - 1 ∧
      windowGateRange emit addr sel cmp family alu w n t p pc dst checker adviceLen R first count =
        (base, hiRow - base) := by
  dsimp only
  have hd1 : 1 ≤ Nat.clog 2 (adviceLen + t) := by
    have : 1 < adviceLen + t := by omega
    exact Nat.clog_pos (by decide) this
  obtain ⟨st, hst, hsym⟩ :=
    augmentedDagSlice_sortTraceSymm emit addr sel cmp family alu w n t p pc dst hfit adviceLen
  refine ⟨?_, ?_⟩
  · dsimp only [windowGateTable]
    rw [hst, Option.getD_some]
    exact sortTraceTable_length _ hd1 hsym
  · dsimp only [windowGateRange, adviceGateSliceRange, adviceSliceRange, windowGateTable]
    rw [hst, Option.getD_some]
    rw [findLeafForGate_eq_findLeafRec _ _ hd1 hsym,
      findLeafForGate_eq_findLeafRec _ _ hd1 hsym]

theorem windowLinkRange_eq_findLeafRec
    (emit : EventOutput.Family) (addr : PublicWiring.AddressFamily)
    (sel : PublicWiring.SelectFamily) (cmp : RowAdjacency.Family)
    (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    {r : ℕ} (w n t : ℕ) (p : List (Instruction .exact r)) (pc : ℕ) (dst : Fin 23)
    (ht : 2 ≤ t) (hfit : WriterFits r (w + 1) n t)
    (adviceLen first count : ℕ) :
    let D0 := augmentedDagSlice emit addr sel cmp family alu w n t p pc dst adviceLen 0 [] []
    let d := Nat.clog 2 (adviceLen + t)
    let Z := 2 ^ d - (adviceLen + t)
    let kOff := D0.cache.arity (augmentedDagAdviceSubIdx t p - 3)
    let kLo := first / 8
    let kHi := (first + count + 7) / 8
    let tbl := windowArgTable emit addr sel cmp family alu w n t p pc dst adviceLen
    let qStart := findLeafRec tbl (kLo - kOff + 1) - 2
    let qEnd := findLeafRec tbl (kLo + (kHi - kLo) - kOff)
    let base := min adviceLen (2 * qStart - Z)
    let hiRow := min adviceLen (2 * qEnd - Z)
    tbl.length = d - 1 ∧
      windowLinkRange emit addr sel cmp family alu w n t p pc dst adviceLen first count =
        (base, hiRow - base) := by
  dsimp only
  have hd1 : 1 ≤ Nat.clog 2 (adviceLen + t) := by
    have : 1 < adviceLen + t := by omega
    exact Nat.clog_pos (by decide) this
  obtain ⟨st, hst, hsym⟩ :=
    augmentedDagSlice_sortTraceSymm emit addr sel cmp family alu w n t p pc dst hfit adviceLen
  refine ⟨?_, ?_⟩
  · dsimp only [windowArgTable]
    rw [hst, Option.getD_some]
    exact sortTraceTable_length _ hd1 hsym
  · dsimp only [windowLinkRange, adviceLinkSliceRange, adviceSliceRange, windowArgTable]
    rw [hst, Option.getD_some]
    rw [findLeafForArg_eq_findLeafRec _ _ hd1 hsym,
      findLeafForArg_eq_findLeafRec _ _ hd1 hsym]

/-! ### Part 2: Prefix-zero lane embeddings and native XOR arithmetic -/

/-- A lane embedding `f : BitString r → BitString m` simply prepends `m - r` false bits. -/
def IsPrefixZeroEmbed {r m : ℕ} (f : BitString r → BitString m) : Prop :=
  r ≤ m ∧ ∀ s : BitString r, List.ofFn (f s) = List.replicate (m - r) false ++ List.ofFn s

theorem isPrefixZeroEmbed_id (r : ℕ) : IsPrefixZeroEmbed (fun s : BitString r => s) :=
  ⟨le_rfl, fun s => by simp⟩

theorem isPrefixZeroEmbed_comp {r₁ r₂ r₃ : ℕ} {f : BitString r₁ → BitString r₂}
    {g : BitString r₂ → BitString r₃}
    (hf : IsPrefixZeroEmbed f) (hg : IsPrefixZeroEmbed g) :
    IsPrefixZeroEmbed (g ∘ f) := by
  refine ⟨hf.1.trans hg.1, fun s => ?_⟩
  simp only [Function.comp_apply, hg.2, hf.2, ← List.append_assoc, ← List.replicate_add]
  congr 2
  have h1 := hf.1; have h2 := hg.1; omega

theorem isPrefixZeroEmbed_finAppend_zero (p r : ℕ) :
    IsPrefixZeroEmbed
      (fun s : BitString r => (Fin.append (0 : BitString p) s : BitString (p + r))) := by
  refine ⟨Nat.le_add_left r p, fun s => ?_⟩
  rw [List.ofFn_fin_append, Nat.add_sub_cancel]
  congr 1
  refine List.ext_getElem (by simp) fun i hi _ => ?_
  simp only [List.getElem_ofFn, List.getElem_replicate]
  rfl

theorem isPrefixZeroEmbed_refreshLaneEmbed (p r : ℕ) :
    IsPrefixZeroEmbed (refreshLaneEmbed p r) :=
  isPrefixZeroEmbed_finAppend_zero p r

theorem isPrefixZeroEmbed_shrinkLaneEmbed (j r : ℕ) :
    IsPrefixZeroEmbed (shrinkLaneEmbed j r) := by
  have h1 := isPrefixZeroEmbed_finAppend_zero (tagBits (2 ^ j)) r
  have h2 := isPrefixZeroEmbed_finAppend_zero j (tagBits (2 ^ j) + r)
  have h3 := isPrefixZeroEmbed_finAppend_zero (2 * 2 ^ j + 1) (j + (tagBits (2 ^ j) + r))
  exact isPrefixZeroEmbed_comp (isPrefixZeroEmbed_comp h1 h2) h3

theorem isPrefixZeroEmbed_historyLaneEmbed (port suffix : ℕ) :
    ∀ js : List ℕ, IsPrefixZeroEmbed (historyLaneEmbed port suffix js)
  | [] => isPrefixZeroEmbed_id _
  | j :: js =>
    isPrefixZeroEmbed_comp (isPrefixZeroEmbed_historyLaneEmbed port suffix js)
      (isPrefixZeroEmbed_shrinkLaneEmbed j _)

theorem isPrefixZeroEmbed_blockLaneEmbed (port r : ℕ) (js : List ℕ) :
    IsPrefixZeroEmbed (BlockVertexHistory.blockLaneEmbed port r js) :=
  isPrefixZeroEmbed_comp (isPrefixZeroEmbed_refreshLaneEmbed port r)
    (isPrefixZeroEmbed_historyLaneEmbed port r js)

theorem isPrefixZeroEmbed_iterationLaneEmbed {K D : Type} [Field K] [Fintype D]
    (T : BlockTables K D) (r : ℕ) :
    ∀ depth : ℕ, IsPrefixZeroEmbed (T.iterationLaneEmbed r depth)
  | 0 => isPrefixZeroEmbed_id r
  | depth + 1 =>
    isPrefixZeroEmbed_comp (isPrefixZeroEmbed_iterationLaneEmbed T r depth)
      (isPrefixZeroEmbed_blockLaneEmbed T.port (T.inputLanes r depth) T.degrees)

/-- Splitting a natural `a` at bit position `p`, XORing with `b * 2 ^ p` only affects the high
part `a / 2 ^ p`. -/
theorem xor_mul_two_pow (a b p : ℕ) :
    a ^^^ (b * 2 ^ p) = a % 2 ^ p + ((a / 2 ^ p) ^^^ b) * 2 ^ p := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor, Nat.mul_comm b (2 ^ p), Nat.testBit_two_pow_mul]
  have hlt : a % 2 ^ p < 2 ^ p := Nat.mod_lt _ (Nat.two_pow_pos p)
  rw [Nat.mul_comm ((a / 2 ^ p) ^^^ b) (2 ^ p), Nat.add_comm,
    Nat.testBit_two_pow_mul_add _ hlt]
  by_cases hi : i < p
  · have hge : ¬ p ≤ i := by omega
    simp only [hge, decide_false, Bool.false_and, Bool.xor_false, hi, ↓reduceIte,
      Nat.testBit_mod_two_pow, decide_true, Bool.true_and]
  · have hge : p ≤ i := by omega
    simp only [hge, decide_true, Bool.true_and, hi, ↓reduceIte, Nat.testBit_xor,
      Nat.testBit_div_two_pow]
    congr 2
    omega

theorem equivFin_prefixZeroEmbed {r m : ℕ} {f : BitString r → BitString m}
    (hf : IsPrefixZeroEmbed f) (s : BitString r) :
    (BitString.equivFin m (f s)).val = (BitString.equivFin r s).val * 2 ^ (m - r) := by
  rw [← BitString.lsbValue_ofFn, hf.2 s, BitString.lsbValue_append, List.length_replicate,
    BitString.lsbValue_ofFn]
  have hrep : BitString.lsbValue (List.replicate (m - r) false) = 0 := by
    induction (m - r) with
    | zero => rfl
    | succ k ih => simp [List.replicate_succ, BitString.lsbValue, ih]
  rw [hrep, Nat.zero_add, Nat.mul_comm]

theorem equivFin_add_prefixZeroEmbed {r m : ℕ} {f : BitString r → BitString m}
    (hf : IsPrefixZeroEmbed f) (g : BitString m) (s : BitString r) :
    (BitString.equivFin m (g + f s)).val =
      (BitString.equivFin m g).val % 2 ^ (m - r) +
        ((BitString.equivFin m g).val / 2 ^ (m - r) ^^^ (BitString.equivFin r s).val) *
          2 ^ (m - r) := by
  rw [BitString.val_equivFin_add, equivFin_prefixZeroEmbed hf s, xor_mul_two_pow]

theorem lsbValue_laneXor_of_length {a b : List Bool} (h : a.length = b.length) :
    BitString.lsbValue (laneXor a b) = BitString.lsbValue a ^^^ BitString.lsbValue b := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => simp [laneXor, BitString.lsbValue]
    | cons _ _ => simp at h
  | cons x xs ih =>
    cases b with
    | nil => simp at h
    | cons y ys =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      simp only [laneXor, List.zipWith_cons_cons, BitString.lsbValue]
      rw [show List.zipWith xor xs ys = laneXor xs ys from rfl, ih h]
      apply Nat.eq_of_testBit_eq
      intro i
      cases i with
      | zero =>
        simp only [Nat.testBit_xor]
        cases x <;> cases y <;> simp
      | succ j =>
        have htb : ∀ (b : Bool) (m : ℕ),
            (b.toNat + 2 * m).testBit (j + 1) = m.testBit j := fun b m => by
          rw [Nat.testBit_succ]
          cases b
          · simp
          · have hdiv : (1 + 2 * m) / 2 = m := by omega
            simpa using congrArg (fun k => k.testBit j) hdiv
        simp only [Nat.testBit_xor, htb]

theorem lsbValue_laneXor_prefixZeroEmbed {r m : ℕ} {f : BitString r → BitString m}
    (hf : IsPrefixZeroEmbed f) {seed : List Bool} (hlen : seed.length = m) (s : BitString r) :
    BitString.lsbValue (laneXor seed (List.ofFn (f s))) =
      BitString.lsbValue seed ^^^ ((BitString.equivFin r s).val <<< (m - r)) := by
  rw [lsbValue_laneXor_of_length (by rw [List.length_ofFn, hlen]),
    BitString.lsbValue_ofFn, equivFin_prefixZeroEmbed hf s, Nat.shiftLeft_eq]

/-! ### Part 3: Affine-XOR formula for `bitShift` and `orbitEmbedding` -/

/-- Compute the 3-tuple `(staticBase, xorRow, stride)` for a `bundleShift` applied to an embedded
lane `f : BitString r → BitString m`. -/
def bundleShiftAffine {r m : ℕ} (n j : ℕ) (idx : Fin (bundleCount n j m)) :
    ℕ × ℕ × ℕ :=
  let p := m - r
  let gVal := idx.val % 2 ^ m
  let outer := idx.val / 2 ^ m
  (outer * 2 ^ m + gVal % 2 ^ p, gVal / 2 ^ p, 2 ^ p)

private theorem bundleShift_val_eq {r m : ℕ} {f : BitString r → BitString m}
    (hf : IsPrefixZeroEmbed f) (n j : ℕ) (idx : Fin (bundleCount n j m)) (s : BitString r) :
    let e := bundleShiftAffine (r := r) n j idx
    (bundleShift n j m (f s) idx).val = e.1 + (e.2.1 ^^^ (BitString.equivFin r s).val) * e.2.2 := by
  dsimp only [bundleShiftAffine]
  set b := (bundleNumber n j m).symm idx
  have hidx : idx = bundleNumber n j m b := (Equiv.apply_symm_apply _ _).symm
  have hval : idx.val =
      (((finProdFinEquiv.prodCongr (tagNumbers (tagBits (2 ^ j)))).trans finProdFinEquiv)
        ((b.1, b.2.1))).val * 2 ^ m + (BitString.equivFin m b.2.2).val := by
    rw [hidx]
    simp only [bundleNumber, Equiv.trans_apply, Equiv.prodAssoc_symm_apply,
      Equiv.prodCongr_apply, Prod.map_apply, finProdFinEquiv_apply_val]
    ring
  have hgLt : (BitString.equivFin m b.2.2).val < 2 ^ m := (BitString.equivFin m b.2.2).isLt
  have hgEq : idx.val % 2 ^ m = (BitString.equivFin m b.2.2).val := by
    rw [hval, Nat.mul_comm _ (2 ^ m), Nat.mul_add_mod, Nat.mod_eq_of_lt hgLt]
  have houtEq : idx.val / 2 ^ m =
      (((finProdFinEquiv.prodCongr (tagNumbers (tagBits (2 ^ j)))).trans finProdFinEquiv)
        ((b.1, b.2.1))).val := by
    rw [hval, Nat.mul_comm _ (2 ^ m), Nat.mul_add_div (Nat.two_pow_pos m),
      Nat.div_eq_of_lt hgLt, Nat.add_zero]
  have hsh : (bundleShift n j m (f s) idx).val =
      (((finProdFinEquiv.prodCongr (tagNumbers (tagBits (2 ^ j)))).trans finProdFinEquiv)
        ((b.1, b.2.1))).val * 2 ^ m + (BitString.equivFin m (b.2.2 + f s)).val := by
    change (bundleNumber n j m (shiftBundle (f s) b)).val = _
    simp only [shiftBundle, bundleNumber, Equiv.trans_apply, Equiv.prodAssoc_symm_apply,
      Equiv.prodCongr_apply, Prod.map_apply, finProdFinEquiv_apply_val]
    ring
  rw [hsh, equivFin_add_prefixZeroEmbed hf, ← hgEq, ← houtEq]
  omega

/-- Affine-XOR scaling helper: if `x(s) = a + (b ^^^ s) * st`, then `x(s) * k + c = (a * k + c) +
(b ^^^ s) * (st * k)`. -/
def scaleAffine (e : ℕ × ℕ × ℕ) (k c : ℕ) : ℕ × ℕ × ℕ :=
  let (offset, mask, stride) := e
  (offset * k + c, mask, stride * k)

/-- Affine-XOR offset helper: adding a constant `off` to `staticBase`. -/
def addAffine (off : ℕ) (e : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  (off + e.1, e.2)

private theorem quarter_two_pow_pos (j : ℕ) : 0 < 3 * quarter (2 ^ j) := by
  have h1 : 1 ≤ 2 ^ j := Nat.one_le_two_pow
  have h2 : 4 ≤ 2 ^ (2 * 2 ^ j + 1) :=
    le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) (by omega))
  have h3 : 4 ≤ 2 ^ (2 * 2 ^ j + 1) * 2 ^ j := by nlinarith
  unfold quarter
  omega

/-- Affine-XOR entry for `rowsPerm`. -/
def rowsPermAffine (r port suffix : ℕ) :
    (js : List ℕ) → (n : ℕ) → Fin (guessRows port suffix js n) → ℕ × ℕ × ℕ
  | [], _, i => (i.val, 0, 0)
  | j :: js, n, i =>
    let Q := 3 * quarter (2 ^ j)
    let lenL := bundleCount n j (laneBits port suffix js) * Q
    if h : i.val < lenL then
      let bIdx : Fin (bundleCount n j (laneBits port suffix js)) := ⟨i.val / Q, by
        have hQ : 0 < Q := quarter_two_pow_pos j
        exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩
      scaleAffine (bundleShiftAffine (r := r) n j bIdx) Q (i.val % Q)
    else
      addAffine lenL (rowsPermAffine r port suffix js (n * 2 ^ tagBits (2 ^ j))
        ⟨i.val - lenL, by
          have := i.isLt
          dsimp only [lenL, Q] at h ⊢
          simp only [guessRows] at this
          omega⟩)

private theorem rowsPerm_val_eq {r port suffix : ℕ} {f : BitString r → BitString (port + suffix)}
    (hf : IsPrefixZeroEmbed f) :
    ∀ (js : List ℕ) (n : ℕ) (i : Fin (guessRows port suffix js n)) (s : BitString r),
      let e := rowsPermAffine r port suffix js n i
      (rowsPerm port suffix js n (f s) i).val =
        e.1 + (e.2.1 ^^^ (BitString.equivFin r s).val) * e.2.2
  | [], _, i, _ => by simp [rowsPerm, rowsPermAffine]
  | j :: js, n, i, s => by
    dsimp only [rowsPermAffine]
    have hQ : 0 < 3 * quarter (2 ^ j) := quarter_two_pow_pos j
    split_ifs with h
    · set iL : Fin (bundleCount n j (laneBits port suffix js) * (3 * quarter (2 ^ j))) :=
        ⟨i.val, h⟩
      have hiEq : i = Fin.castAdd _ iL := Fin.ext rfl
      conv_lhs => rw [hiEq, rowsPerm_castAdd]
      dsimp only [Fin.val_castAdd, scaleAffine]
      have hrow : (rowShift n j (laneBits port suffix js) (3 * quarter (2 ^ j))
          (historyLaneEmbed port suffix js (f s)) iL).val =
          (bundleShift n j (laneBits port suffix js) (historyLaneEmbed port suffix js (f s))
            ⟨i.val / (3 * quarter (2 ^ j)),
              Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩).val * (3 * quarter (2 ^ j)) +
            i.val % (3 * quarter (2 ^ j)) := by
        simp only [rowShift, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_apply,
          Equiv.refl_apply, finProdFinEquiv_apply_val, finProdFinEquiv_symm_apply, Fin.divNat,
          Fin.modNat, iL]
        ring
      rw [hrow]
      have hEmb := isPrefixZeroEmbed_comp hf (isPrefixZeroEmbed_historyLaneEmbed port suffix js)
      have hb := bundleShift_val_eq hEmb n j
        ⟨i.val / (3 * quarter (2 ^ j)), Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩ s
      dsimp only [Function.comp_apply] at hb
      rw [hb]
      ring
    · set iR : Fin (guessRows port suffix js (n * 2 ^ tagBits (2 ^ j))) :=
        ⟨i.val - bundleCount n j (laneBits port suffix js) * (3 * quarter (2 ^ j)),
          by have := i.isLt; simp [guessRows] at this; omega⟩
      have hiEq : i = Fin.natAdd _ iR := Fin.ext (by dsimp [iR]; omega)
      conv_lhs => rw [hiEq, rowsPerm_natAdd]
      dsimp only [Fin.val_natAdd, addAffine]
      have ih := rowsPerm_val_eq hf js (n * 2 ^ tagBits (2 ^ j)) iR s
      dsimp only at ih
      rw [ih]
      omega

/-- Affine-XOR entry for `wordShift`. -/
def wordShiftAffine {K D : Type} [Field K] [Fintype D] [DecidableEq D]
    (T : BlockTables K D) (r rB n : ℕ) (i : Fin (headWords T rB n)) : ℕ × ℕ × ℕ :=
  let lenL := guessRows T.port rB T.degrees n * 8
  if h : i.val < lenL then
    let rowIdx : Fin (guessRows T.port rB T.degrees n) := ⟨i.val / 8, by omega⟩
    scaleAffine (rowsPermAffine r T.port rB T.degrees n rowIdx) 8 (i.val % 8)
  else
    let cols := 2 ^ T.port * Fintype.card D
    let rel := i.val - lenL
    let reg := rel / cols
    let col := rel % cols
    let gVal := reg % 2 ^ rB
    let base := reg / 2 ^ rB
    let p := rB - r
    addAffine lenL (scaleAffine (base * 2 ^ rB + gVal % 2 ^ p, gVal / 2 ^ p, 2 ^ p) cols col)

private theorem wordShift_val_eq {K D : Type} [Field K] [Fintype D] [DecidableEq D]
    {T : BlockTables K D} (v : T.Valid) (e : D ≃ Fin (Fintype.card D))
    {r rB : ℕ} {f : BitString r → BitString rB} (hf : IsPrefixZeroEmbed f)
    (n : ℕ) (i : Fin (headWords T rB n)) (s : BitString r) :
    let entry := wordShiftAffine T r rB n i
    (wordShift v e rB n (f s) i).val =
      entry.1 + (entry.2.1 ^^^ (BitString.equivFin r s).val) * entry.2.2 := by
  dsimp only [wordShiftAffine]
  set lenL := guessRows T.port rB T.degrees n * 8
  have hCounted : guessRows T.port rB T.degrees n =
      guessRows T.port rB (T.degrees.headD T.port :: T.degrees.tail) n :=
    congrArg (fun js => guessRows T.port rB js n) (degrees_cons v)
  split_ifs with h
  · have hL' : i.val < guessRows T.port rB (T.degrees.headD T.port :: T.degrees.tail) n * 8 := by
      rw [← hCounted]; exact h
    set iL : Fin (guessRows T.port rB (T.degrees.headD T.port :: T.degrees.tail) n * 8) :=
      ⟨i.val, hL'⟩
    have hiEq : i = Fin.castAdd _ iL := Fin.ext rfl
    conv_lhs => rw [hiEq]
    change (sumPerm _ _ (Fin.castAdd _ iL)).val = _
    erw [sumPerm_castAdd, Fin.val_castAdd]
    simp only [matrixPerm, Equiv.trans_apply, Equiv.symm_trans_apply, Equiv.prodCongr_apply,
      Equiv.prodCongr_symm, Equiv.refl_apply, Equiv.refl_symm, Prod.map_fst, Prod.map_snd,
      finProdFinEquiv_apply_val, finProdFinEquiv_symm_apply, finCongr_apply, finCongr_symm,
      Fin.val_cast, Fin.divNat, Fin.modNat, iL]
    have hEmb := isPrefixZeroEmbed_comp hf (isPrefixZeroEmbed_refreshLaneEmbed T.port rB)
    have hr := rowsPerm_val_eq hEmb T.degrees n ⟨i.val / 8, by omega⟩ s
    dsimp only at hr
    dsimp only [scaleAffine]
    change i.val % 8 + 8 * (rowsPerm T.port rB T.degrees n ((refreshLaneEmbed T.port rB ∘ f) s)
      ⟨i.val / 8, by omega⟩).val = _
    rw [hr]
    ring
  · set cols := 2 ^ T.port * Fintype.card D
    set rel := i.val - lenL
    set iR : Fin ((beforeRefresh T.degrees n * 2 ^ rB) * cols) :=
      ⟨rel, by
        have hi := i.isLt
        dsimp only [headWords, BitInput.gCount, BitInput.iCount, rel, lenL, cols] at hi ⊢
        omega⟩
    have hiEq : i = Fin.natAdd _ iR := Fin.ext (by
      dsimp only [iR, rel, lenL, BitInput.gCount, Fin.val_natAdd]
      rw [← hCounted]
      omega)
    conv_lhs => rw [hiEq]
    change (sumPerm _ _ (Fin.natAdd _ iR)).val = _
    erw [sumPerm_natAdd, Fin.val_natAdd]
    dsimp only [addAffine, scaleAffine]
    rw [BitInput.gCount, ← hCounted]
    have hMat :
        (matrixPerm
          (regionIndex (beforeRefresh T.degrees n) rB)
          (((Equiv.refl (Fin (2 ^ T.port))).prodCongr e).trans finProdFinEquiv)
          (lanePerm _ (f s)) (Equiv.refl _) iR).val =
        ((rel / cols) / 2 ^ rB * 2 ^ rB +
          ((rel / cols) % 2 ^ rB) % 2 ^ (rB - r) +
          (((rel / cols) % 2 ^ rB) / 2 ^ (rB - r) ^^^ (BitString.equivFin r s).val) *
            2 ^ (rB - r)) * cols + rel % cols := by
      simp only [matrixPerm, regionIndex, Equiv.trans_apply, Equiv.symm_trans_apply,
        Equiv.prodCongr_apply,
        Equiv.prodCongr_symm, Equiv.refl_apply, Equiv.refl_symm, Prod.map_fst, Prod.map_snd,
        lanePerm, Equiv.coe_fn_mk, shiftNum, finProdFinEquiv_apply_val, finProdFinEquiv_symm_apply,
        Equiv.apply_symm_apply, Fin.divNat, Fin.modNat, iR]
      set reg := rel / cols
      set g : BitString rB :=
        (BitString.equivFin rB).symm ⟨reg % 2 ^ rB, Nat.mod_lt _ (Nat.two_pow_pos _)⟩
      have hgVal : (BitString.equivFin rB g).val = reg % 2 ^ rB := by
        simp [g]
      have hadd := equivFin_add_prefixZeroEmbed hf g s
      rw [hgVal] at hadd
      rw [Nat.mod_add_div, hadd]
      dsimp only [cols, reg]
      ring
    rw [hMat]
    ring

/-- Explicit 3-word affine-XOR descriptor `(staticBase, xorRow, stride)` for `bitShift`. -/
noncomputable def bitShiftEntry {K D : Type} [Field K] [Fintype D] [DecidableEq D]
    (T : BlockTables K D) (r : ℕ) :
    (depth n W : ℕ) → Fin (guessBitCharge T r depth n W) → ℕ × ℕ × ℕ
  | 0, _, _, i => (i.val, 0, 0)
  | depth + 1, n, W, i =>
    let lenL := headWords T (T.inputLanes r depth) n * stageBits T W
    if h : i.val < lenL then
      let sb := stageBits T W
      let wIdx : Fin (headWords T (T.inputLanes r depth) n) := ⟨i.val / sb, by
        have hsb : 0 < sb := by
          by_contra hc
          have h0 : stageBits T W = 0 := by dsimp [sb] at hc; omega
          dsimp only [lenL] at h; rw [h0, Nat.mul_zero] at h; omega
        exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩
      scaleAffine (wordShiftAffine T r (T.inputLanes r depth) n wIdx) sb (i.val % sb)
    else
      addAffine lenL (bitShiftEntry T r depth (T.nextBases n) (T.fieldGrowth * (W + 1))
        ⟨i.val - lenL, by have := i.isLt; simp [guessBitCharge, lenL] at this ⊢; omega⟩)

/-- **`bitShift` is affine-XOR in the terminal lane `s`.** -/
theorem bitShift_val_eq_affine_xor {K D : Type} [Field K] [Fintype D] [DecidableEq D]
    {T : BlockTables K D} (v : T.Valid) (e : D ≃ Fin (Fintype.card D)) (r : ℕ) :
    ∀ (depth n W : ℕ) (i : Fin (guessBitCharge T r depth n W)) (s : BitString r),
      let (offset, mask, stride) := bitShiftEntry T r depth n W i
      (bitShift v e s depth n W i).val =
        offset + (mask ^^^ (BitString.equivFin r s).val) * stride
  | 0, _, _, i, _ => by simp [bitShift, bitShiftEntry]
  | depth + 1, n, W, i, s => by
    dsimp only [bitShiftEntry]
    split_ifs with h
    · set iL : Fin (headWords T (T.inputLanes r depth) n * stageBits T W) := ⟨i.val, h⟩
      have hiEq : i = Fin.castAdd _ iL := Fin.ext rfl
      conv_lhs => rw [hiEq]
      change (sumPerm _ _ (Fin.castAdd _ iL)).val = _
      rw [sumPerm_castAdd, Fin.val_castAdd]
      simp only [blockBitShift, Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.refl_apply,
        Prod.map_apply, finProdFinEquiv_apply_val, finProdFinEquiv_symm_apply, Fin.divNat,
        Fin.modNat, iL]
      have hsb : 0 < stageBits T W := by
        by_contra hc
        have h0 : stageBits T W = 0 := by omega
        rw [h0, Nat.mul_zero] at h; omega
      have hw := wordShift_val_eq v e (isPrefixZeroEmbed_iterationLaneEmbed T r depth) n
        ⟨i.val / stageBits T W, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩ s
      dsimp only at hw
      dsimp only [scaleAffine]
      rw [hw]
      ring
    · set iR : Fin (guessBitCharge T r depth (T.nextBases n) (T.fieldGrowth * (W + 1))) :=
        ⟨i.val - headWords T (T.inputLanes r depth) n * stageBits T W,
          by have := i.isLt; simp [guessBitCharge] at this; omega⟩
      have hiEq : i = Fin.natAdd _ iR := Fin.ext (by dsimp [iR]; omega)
      conv_lhs => rw [hiEq]
      change (sumPerm _ _ (Fin.natAdd _ iR)).val = _
      rw [sumPerm_natAdd, Fin.val_natAdd]
      dsimp only [addAffine]
      have ih :=
        bitShift_val_eq_affine_xor v e r depth (T.nextBases n) (T.fieldGrowth * (W + 1)) iR s
      dsimp only at ih
      rw [ih, ← Nat.add_assoc]

/-- Explicit 3-word halo table entry for `orbitEmbedding` at base `b` and halo index `i`. -/
noncomputable def orbitHaloEntry {K D : Type} [Field K] [Fintype D] [DecidableEq D]
    {T : BlockTables K D} (v : T.Valid) (e : D ≃ Fin (Fintype.card D))
    {r depth : ℕ} (hhigh : 2 ≤ T.inputLanes r depth) (Wd : ℕ)
    (b : Fin (T.outputBases depth (T.inputLanes r depth)))
    (i : Fin (unionLength v e (paddedButterflyLevel hhigh T.degree) Wd (b, 0))) : ℕ × ℕ × ℕ :=
  bitShiftEntry T r depth (T.inputLanes r depth) Wd
    (unionEmbedding v e (paddedButterflyLevel hhigh T.degree) Wd (b, 0) i)

theorem orbitHaloEntry_eq {K D : Type} [Field K] [Fintype D] [DecidableEq D]
    {T : BlockTables K D} (v : T.Valid) (e : D ≃ Fin (Fintype.card D))
    {r depth : ℕ} (hhigh : 2 ≤ T.inputLanes r depth) (Wd : ℕ)
    (b : Fin (T.outputBases depth (T.inputLanes r depth))) (s : BitString r)
    (i : Fin (unionLength v e (paddedButterflyLevel hhigh T.degree) Wd (b, 0))) :
    let entry := orbitHaloEntry v e hhigh Wd b i
    let (mask, stride) := entry.2
    (orbitEmbedding v e (paddedButterflyLevel hhigh T.degree) Wd (b, s) i).val =
      entry.1 + (mask ^^^ (BitString.equivFin r s).val) * stride :=
  bitShift_val_eq_affine_xor v e r depth (T.inputLanes r depth) Wd _ s

/-- All components of `orbitHaloEntry` are bounded by `G = guessBitCharge` and `2 ^ r`, so every
intermediate product fits whenever `G` and `2 ^ r` fit. -/
theorem orbitHaloEntry_bounds {K D : Type} [Field K] [Fintype D] [DecidableEq D]
    {T : BlockTables K D} (v : T.Valid) (e : D ≃ Fin (Fintype.card D))
    {r depth : ℕ} (hhigh : 2 ≤ T.inputLanes r depth) (Wd : ℕ)
    (b : Fin (T.outputBases depth (T.inputLanes r depth)))
    (i : Fin (unionLength v e (paddedButterflyLevel hhigh T.degree) Wd (b, 0))) :
    let G := guessBitCharge T r depth (T.inputLanes r depth) Wd
    let (offset, mask, stride) := orbitHaloEntry v e hhigh Wd b i
    offset < G ∧ mask < 2 ^ r ∧
      (∀ sVal < 2 ^ r, offset + (mask ^^^ sVal) * stride < G) := by
  dsimp only
  set G := guessBitCharge T r depth (T.inputLanes r depth) Wd
  set idx := unionEmbedding v e (paddedButterflyLevel hhigh T.degree) Wd (b, 0) i
  set entry := bitShiftEntry T r depth (T.inputLanes r depth) Wd idx
  have hAt : ∀ sVal (hs : sVal < 2 ^ r), entry.1 + (entry.2.1 ^^^ sVal) * entry.2.2 < G := by
    intro sVal hs
    set s := (BitString.equivFin r).symm ⟨sVal, hs⟩
    have hEq := bitShift_val_eq_affine_xor v e r depth (T.inputLanes r depth) Wd idx s
    have hsVal : (BitString.equivFin r s).val = sVal := by simp [s]
    dsimp only at hEq
    rw [hsVal] at hEq
    rw [← hEq]
    exact (bitShift v e s depth (T.inputLanes r depth) Wd idx).isLt
  have hBase : entry.1 < G := by
    have h0 := hAt 0 (Nat.two_pow_pos r)
    omega
  have mod_div_lt : ∀ {a m : ℕ}, r ≤ m → (a % 2 ^ m) / 2 ^ (m - r) < 2 ^ r := by
    intro a m hle
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← pow_add, Nat.add_sub_cancel' hle]
    exact Nat.mod_lt _ (Nat.two_pow_pos _)
  -- `entry.2.1 < 2 ^ r` follows by structural induction on `bitShiftEntry`
  have hXorLt : ∀ (d n W : ℕ) (j : Fin (guessBitCharge T r d n W)),
      (bitShiftEntry T r d n W j).2.1 < 2 ^ r := by
    intro d
    induction d with
    | zero => intro _ _ _; simp [bitShiftEntry]
    | succ d ih =>
      intro n W j
      dsimp only [bitShiftEntry]
      split_ifs with h
      · dsimp only [scaleAffine, wordShiftAffine]
        split_ifs with h2
        · -- `rowsPermAffine`
          have hRows : ∀ (js : List ℕ) (n' : ℕ)
              (k : Fin (guessRows T.port (T.inputLanes r d) js n')),
              (rowsPermAffine r T.port (T.inputLanes r d) js n' k).2.1 < 2 ^ r := by
            intro js
            induction js with
            | nil => intro _ _; simp [rowsPermAffine]
            | cons j0 js ihj =>
              intro n' k
              dsimp only [rowsPermAffine]
              split_ifs with h3
              · dsimp only [scaleAffine, bundleShiftAffine]
                have hEmb := isPrefixZeroEmbed_comp
                  (isPrefixZeroEmbed_iterationLaneEmbed T r d)
                  (isPrefixZeroEmbed_comp (isPrefixZeroEmbed_refreshLaneEmbed T.port _)
                    (isPrefixZeroEmbed_historyLaneEmbed T.port _ js))
                exact mod_div_lt hEmb.1
              · exact ihj _ _
          exact hRows T.degrees n _
        · dsimp only [addAffine, scaleAffine]
          exact mod_div_lt (isPrefixZeroEmbed_iterationLaneEmbed T r d).1
      · exact ih _ _ _
  exact ⟨hBase, hXorLt _ _ _ idx, hAt⟩

/-! ### Part 4: Level half-arc XOR table (`levelArcEntry`) -/

/-- Static 2-word entry `(arcBase, xorMask)` for half-arc `side` at base `b` of level `L`. -/
def levelArcEntry {outB deg r : ℕ} (L : Level outB deg r)
    (b : Fin outB) (side : Fin (deg + deg)) : ℕ × ℕ :=
  let e0 := L.halfArc (b, 0) (finSumFinEquiv.symm side)
  ((finProdFinEquiv e0.1).val * 2 ^ r, (BitString.equivFin r e0.2).val)

theorem arcNumber_halfArc_eq_xor {outB deg r : ℕ} (L : Level outB deg r)
    (b : Fin outB) (s : BitString r) (side : Fin (deg + deg)) :
    let entry := levelArcEntry L b side
    (arcNumber outB deg r (L.halfArc (b, s) (finSumFinEquiv.symm side))).val =
      entry.1 + (entry.2 ^^^ (BitString.equivFin r s).val) := by
  dsimp only [levelArcEntry]
  have hsh : (b, s) = shiftNum s (b, 0) := Prod.ext rfl (zero_add s).symm
  rw [hsh, L.halfArc_shiftNum]
  set e0 := L.halfArc (b, 0) (finSumFinEquiv.symm side)
  simp only [arcNumber, shiftNum, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_apply,
    finProdFinEquiv_apply_val, BitString.val_equivFin_add]
  ring

theorem levelArcEntry_bounds {outB deg r : ℕ} (L : Level outB deg r)
    (b : Fin outB) (side : Fin (deg + deg)) :
    let entry := levelArcEntry L b side
    entry.1 + 2 ^ r ≤ outB * deg * 2 ^ r ∧ entry.2 < 2 ^ r := by
  dsimp only [levelArcEntry]
  set e0 := L.halfArc (b, 0) (finSumFinEquiv.symm side)
  refine ⟨?_, (BitString.equivFin r e0.2).isLt⟩
  have hlt : (finProdFinEquiv e0.1).val + 1 ≤ outB * deg :=
    Nat.succ_le_of_lt (finProdFinEquiv e0.1).isLt
  have hmul := Nat.mul_le_mul_right (2 ^ r) hlt
  rw [Nat.add_mul, Nat.one_mul] at hmul
  exact hmul

/-! ### Part 5: Wire-format decompositions for `LocalJobStatic` and `FreeWindowParams` -/

theorem delimit_eLocalJobStatic (base : LocalJobBase) (lane : LocalJobLane) :
    Cslib.Encoding.delimit (eLocalJobStatic (base, lane)) =
      SegmentIssuer.tagged (Cslib.Encoding.delimit (eLocalJobBase base)) ++
        Cslib.Encoding.delimit (eLocalJobLane lane) := by
  simp only [eLocalJobStatic, encProd_apply, Cslib.Encoding.delimit, SegmentIssuer.tagged,
    List.flatMap_append, List.append_assoc]

/-- Static bit prefix of `eFreeWindowParamsBin` covering the 9 fields independent of the vertex
lane `s`: `w, n, t, pc, origStartRow, adviceLen, R, sz, wc`. -/
def freeWindowConstPrefix (w n t pc : ℕ) (origStartRow : List ℕ) (adviceLen R sz wc : ℕ) :
    List Bool :=
  Cslib.Encoding.delimit (encUnary w) ++
    Cslib.Encoding.delimit (encNat n) ++
    Cslib.Encoding.delimit (encNat t) ++
    Cslib.Encoding.delimit (encNat pc) ++
    Cslib.Encoding.delimit (encList encNat origStartRow) ++
    Cslib.Encoding.delimit (encNat adviceLen) ++
    Cslib.Encoding.delimit (encNat R) ++
    Cslib.Encoding.delimit (encNat sz) ++
    Cslib.Encoding.delimit (encUnary wc)

theorem eFreeWindowParamsBin_eq (win : FreeWindowParams) :
    eFreeWindowParamsBin win =
      freeWindowConstPrefix win.w win.n win.t win.pc win.origStartRow
          win.adviceLen win.R win.sz win.wc ++
        Cslib.Encoding.delimit (encNat win.first) ++
        Cslib.Encoding.delimit (encNat win.count) ++
        Cslib.Encoding.delimit (encNat win.baseL) ++
        Cslib.Encoding.delimit (encList encNat win.addrsL) ++
        Cslib.Encoding.delimit (encList encNat win.valsL) ++
        Cslib.Encoding.delimit (encNat win.baseG) ++
        Cslib.Encoding.delimit (encList encNat win.addrsG) ++
        Cslib.Encoding.delimit (encList encNat win.valsG) ++
        encList encNat win.querySlice := by
  cases win
  simp only [freeWindowConstPrefix, List.append_assoc]
  rfl

/-- Single `encOption eFreeWindowParamsBin` element delimited inside `encList`. -/
theorem delimit_encOption_none :
    Cslib.Encoding.delimit (encOption eFreeWindowParamsBin none) = [false] := rfl

theorem delimit_encOption_some (win : FreeWindowParams) :
    Cslib.Encoding.delimit (encOption eFreeWindowParamsBin (some win)) =
      [true, true] ++ Cslib.Encoding.delimit (eFreeWindowParamsBin win) := by
  simp [encOption_some, Cslib.Encoding.delimit]

theorem eLocalJobLane_eq (lane : LocalJobLane) :
    eLocalJobLane lane =
      Cslib.Encoding.delimit lane.shift ++
        (lane.windowParams.flatMap fun ow =>
          match ow with
          | none => [false]
          | some win => [true, true] ++ Cslib.Encoding.delimit (eFreeWindowParamsBin win)) := by
  cases lane with
  | mk sh wps =>
    change Cslib.Encoding.delimit sh ++ encList (encOption eFreeWindowParamsBin) wps = _
    congr 1
    induction wps with
    | nil => rfl
    | cons ow rest ih =>
      rw [encList_cons, List.flatMap_cons, ih]
      cases ow with
      | none => rfl
      | some win => simp

/-- For contiguous advice `(0, x₀), (1, x₁), ...`, dropping `base` and taking `len` from addresses
gives `List.range' base len` (when `base + len ≤ adviceLen`). -/
theorem drop_take_range_eq_range' {n base len : ℕ} (h : base + len ≤ n) :
    ((List.range n).drop base).take len = List.range' base len := by
  refine List.ext_getElem ?_ fun i hi1 hi2 => ?_
  · simp only [List.length_take, List.length_drop, List.length_range, List.length_range']
    omega
  · simp only [List.getElem_take, List.getElem_drop, List.getElem_range, List.getElem_range']
    omega

/-- For `delimit (List.ofFn (T.iterationLaneEmbed r depth s))`, the prefix is `m - r` copies of
`[true, false]` followed by the `r` bits of `sVal` each prefixed with `true`, then `[false]`. -/
theorem delimit_ofFn_prefixZeroEmbed {r m : ℕ} {f : BitString r → BitString m}
    (hf : IsPrefixZeroEmbed f) (s : BitString r) :
    Cslib.Encoding.delimit (List.ofFn (f s)) =
      ((List.replicate (m - r) false).flatMap fun b => [true, b]) ++
        ((List.ofFn s).flatMap fun b => [true, b]) ++ [false] := by
  rw [hf.2 s, Cslib.Encoding.delimit, List.flatMap_append, List.append_assoc]

end Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob
