/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.CircuitDagSubstPolyTime
public import CslibFrontier.Computability.WordRAM.Trace.CircuitDagSliceLocality
public import CslibFrontier.Computability.WordRAM.Trace.CircuitDagAugmentedDensity
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Computability.Circuit.Boolean.Sorting.LayerEncoding
import CslibFrontier.Computability.Circuit.Boolean.Comparison.KeyEncoding
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import all CslibFrontier.Computability.WordRAM.Trace.AugmentedPublicGraph
import all CslibFrontier.Computability.WordRAM.Trace.PublicSlotTape
import all CslibFrontier.Computability.WordRAM.Trace.JobChunks
import all CslibFrontier.Computability.WordRAM.Trace.BroadcastSourceCode
import all CslibFrontier.Computability.WordRAM.Trace.BatcherDescriptor
import all CslibFrontier.Computability.Circuit.Boolean.CircuitDag
import CslibFrontier.Tactic.EncLen

/-!
# Polynomial-time `AugDag` construction, cache, all-gates, and slice-range queries

This module proves polynomial-time computability of the entire `AugDag` construction and
preprocessing pipeline for `augmentedDagSlice`:

* Arithmetic helpers (`BitonicSort.arity`, `mergeTraceSize`, `sortTraceSize`,
  `busWidth`, `writerTicks`, `StreamPipeline.bitCount`, `writerBase`, `pcBits`,
  `batchLookupCircuit.depth`).
* Leaf builders: `ClockLeaves.ofFamilies` (for fixed circuit families and fixed program),
  `comparator` codes for prefix and matching-selector keys, and `compareSwapCircuit.switch`.
* All `DagState` builders culminating in `buildAugmentedGraphRaw_polyTime` and
  `augmentedDagSlice_polyTime`.
* Unconditional `dag_cache_polyTime` and `dag_allGates_polyTime` on `eAugDag`.
* `adviceGateSliceRange_polyTime`, `adviceLinkSliceRange_polyTime`, `augOutPreBound_polyTime`,
  and `augRemBound_polyTime`.
-/

@[expose] public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.DagPolyTime

open Circuits Circuits.Boolean Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open Cslib.WordRAM.RegisterTrace.Compiler
open Cslib.WordRAM.RegisterTrace.Compiler.PublicCount
open BitonicSort (arity arity_eq_two_pow mergeTraceSize sortTraceSize
  two_mul_mergeTraceSize four_mul_sortTraceSize)
open Jobs Jobs.Writer PublicControl RowAdjacency OutputBuses PublicBuses PublicWiring
open PublicClock EventOutput
open Cslib.WordRAM.RegisterTrace.Compiler.PairSweep.DescriptorRelocation (comparator)

/-! ### Section 1: Arithmetic and BitonicSort size helpers -/

theorem binary_log2_polyTime : ComputableInPolyTime Nat.log2 encNat encUnary := by
  refine binary_log_two.of_enc_eq fun n => ?_
  congr 1
  exact Nat.log2_eq_log_two

section ArithPolyTime

variable {γ : Type} {encIn : γ ↪ List Bool}

theorem arity_polyTime {d : γ → ℕ} (hd : ComputableInPolyTime d encIn encUnary) :
    ComputableInPolyTime (fun x => arity (d x)) encIn encNat := by
  refine (binary_two_pow.comp hd).of_enc_eq fun x => ?_
  congr 1; exact arity_eq_two_pow (d x)

theorem mergeTraceSize_polyTime {d : γ → ℕ} (hd : ComputableInPolyTime d encIn encUnary) :
    ComputableInPolyTime (fun x => mergeTraceSize (d x)) encIn encNat := by
  have h := binary_div' (binary_mul' (unary_to_binary.comp hd) (binary_two_pow.comp hd)) (const 2)
  refine h.of_enc_eq fun x => ?_
  congr 1
  dsimp only [Function.comp_apply]
  have hm := two_mul_mergeTraceSize (d x)
  omega

theorem sortTraceSize_polyTime {d : γ → ℕ} (hd : ComputableInPolyTime d encIn encUnary) :
    ComputableInPolyTime (fun x => sortTraceSize (d x)) encIn encNat := by
  have hdB := unary_to_binary.comp hd
  have h := binary_div'
    (binary_mul' (binary_mul' hdB (binary_add' hdB (const 1))) (binary_two_pow.comp hd)) (const 4)
  refine h.of_enc_eq fun x => ?_
  congr 1
  dsimp only [Function.comp_apply]
  have hs := four_mul_sortTraceSize (d x)
  omega

theorem busWidth_polyTime {r w pc t : γ → ℕ}
    (hr : ComputableInPolyTime r encIn encUnary)
    (hw : ComputableInPolyTime w encIn encUnary)
    (hpc : ComputableInPolyTime pc encIn encNat)
    (ht : ComputableInPolyTime t encIn encNat) :
    ComputableInPolyTime (fun x => busWidth (r x) (w x) (pc x) (t x)) encIn encUnary := by
  unfold busWidth
  have hpow := binary_two_pow.comp (unary_add' hw (const 1))
  have hsum := binary_add' (binary_add' (binary_add' (binary_add'
    (binary_add' (const 16) hpow) (unary_to_binary.comp hr)) (const 1)) hpc) ht
  exact unary_add' (binary_log2_polyTime.comp hsum) (const 1)

theorem writerTicks_polyTime {w n t : γ → ℕ}
    (hw : ComputableInPolyTime w encIn encNat)
    (hn : ComputableInPolyTime n encIn encNat)
    (ht : ComputableInPolyTime t encIn encNat) :
    ComputableInPolyTime (fun x => writerTicks (w x) (n x) (t x)) encIn encNat := by
  unfold writerTicks
  exact binary_add' (binary_add'
    (binary_mul' (binary_add' (binary_mul' (const 16) hw) (const 54)) ht)
    (binary_mul' (const 5) (binary_div' hn (const 8)))) (const 11)

theorem bitCount_polyTime {w n t : γ → ℕ}
    (hw : ComputableInPolyTime w encIn encNat)
    (hn : ComputableInPolyTime n encIn encNat)
    (ht : ComputableInPolyTime t encIn encNat) :
    ComputableInPolyTime (fun x => StreamPipeline.bitCount (w x) (n x) (t x)) encIn encNat := by
  unfold StreamPipeline.bitCount processorCount
  have hn8 := binary_div' hn (const 8)
  have hnum := binary_add' (binary_mul' (binary_mul' (const 2) (binary_add' hw (const 1))) ht) hn8
  exact binary_mul' (binary_div' hnum hn8) hn8

theorem writerBase_polyTime {r w t : γ → ℕ}
    (hr : ComputableInPolyTime r encIn encNat)
    (hw : ComputableInPolyTime w encIn encNat)
    (ht : ComputableInPolyTime t encIn encNat) :
    ComputableInPolyTime (fun x => writerBase (r x) (w x) (t x)) encIn encNat := by
  unfold writerBase writerInput commandSource outputWidth probeWidth
  have hpw := binary_add' (binary_add' (binary_add' hw (const 1)) hw) (const 1)
  have how := binary_add' hpw (const 3)
  have hcs := binary_add' (const 0)
    (binary_add' (binary_mul' ht (binary_mul' (binary_add' hr (const 2)) (const 1))) hpw)
  exact binary_add' (binary_add' hcs (binary_mul' ht how)) (binary_mul' (const 2) ht)

theorem pcBits_polyTime {len : γ → ℕ}
    (hlen : ComputableInPolyTime len encIn encUnary) :
    ComputableInPolyTime (fun x => pcBits (len x)) encIn encUnary := by
  unfold pcBits
  exact binary_clog_two.comp (unary_to_binary.comp (unary_add' hlen (const 1)))

theorem batchLookupDepth_polyTime {req k : γ → ℕ}
    (hreq : ComputableInPolyTime req encIn encNat)
    (hk : ComputableInPolyTime k encIn encUnary) :
    ComputableInPolyTime (fun x => batchLookupCircuit.depth (req x) (k x)) encIn encUnary := by
  unfold batchLookupCircuit.depth batchOrCircuit.depth
  exact binary_clog_two.comp (binary_add' hreq (binary_two_pow.comp hk))

end ArithPolyTime

/-! ### Section 2: `ClockLeaves.ofFamilies` and comparator/switch leaf codes -/

section LeafCodes

variable {γ : Type} {encIn : γ ↪ List Bool}

theorem clockLeaves_ofFamilies_polyTime (emit : EventOutput.Family) (addr : AddressFamily)
    (sel : SelectFamily) (cmp : RowAdjacency.Family) (family : PublicControl.Family)
    (alu : ExactArithmetic.Family) {r : ℕ} (p : List (Instruction .exact r))
    {w k : γ → ℕ}
    (hw : ComputableInPolyTime w encIn encUnary)
    (hk : ComputableInPolyTime k encIn encUnary) :
    ComputableInPolyTime
      (fun x => ClockLeaves.ofFamilies emit addr sel cmp family alu (w x) (k x) p)
      encIn eClockLeaves := by
  unfold ClockLeaves.ofFamilies
  have haddr := addr.uniform.comp ((const (encOut := encNat) p.length).prod hk)
  have hfam := family.uniform.comp ((const (encOut := encUnary) r).prod hw)
  have halu := alu.uniform.comp ((const (encOut := encUnary) r).prod hw)
  have hall := OutputBuses.allInputs_uniform (const (encOut := encUnary) r) hw hk
  have hsel := sel.uniform.comp ((const (encOut := encNat) 0).prod hk)
  have hcmp := cmp.uniform.comp ((const (encOut := encUnary) r).prod hk)
  have hemit := emit.uniform.comp (hw.prod hk)
  exact eClockLeaves_mk_polyTime haddr hfam halu hall hsel hcmp hemit
    (const (encOut := encUnary) p.length)
    (const (encOut := encList encNat) _)
    (const (encOut := encList encNat) _)
    (const (encOut := encList encNat) _)
    (const (encOut := encList encNat) _)

/-- Prefix-key comparator code `(comparator (Fin.castAdd p) up).code` in unary `(k, p)`. -/
theorem comparator_prefix_code_polyTime (up : Bool) {k p : γ → ℕ}
    (hk : ComputableInPolyTime k encIn encUnary)
    (hp : ComputableInPolyTime p encIn encUnary) :
    ComputableInPolyTime
      (fun x => (comparator (Fin.castAdd (p x) : Fin (k x) → Fin (k x + p x)) up).code)
      encIn encCode := by
  have hr := unary_add' hk hp
  have hd := unary_to_binary.comp (unary_add' hr hr)
  let ekey := Circuit.encWithFinUnary encIn k
  have hfst : ComputableInPolyTime (fun q : Σ x, Fin (k x) => q.1) ekey encIn :=
    Circuit.computableInPolyTime_withFinUnary_fst id'
  have hval : ComputableInPolyTime (fun q : Σ x, Fin (k x) => q.2.val) ekey encNat :=
    Circuit.computableInPolyTime_withFinUnary_val_binary id'
  have hwire := unary_to_binary.comp (hr.comp hfst)
  have hlex := lexLt_uniform (l := fun x => Fin.natAdd (k x + p x) ∘ Fin.castAdd (p x))
    (r := fun x => Fin.castAdd (k x + p x) ∘ Fin.castAdd (p x))
    hd hk (binary_add' hwire hval) hval
  exact bitonicSortTraceCircuit.pair_uniform up hr hlex

/-- Matching-selector comparator code used in `buildRouteValues`, in unary `(k, width)`. -/
theorem comparator_matching_code_polyTime (up : Bool) {k width : γ → ℕ}
    (hk : ComputableInPolyTime k encIn encUnary)
    (hw : ComputableInPolyTime width encIn encUnary) :
    ComputableInPolyTime
      (fun x => (comparator
        (routeValuesCircuit.matchingSelector (Fin.castSucc : Fin (k x) → Fin (k x + 1))
          (Fin.last (k x)) (width x)) up).code)
      encIn encCode := by
  have hk1 := unary_add' hk (const 1)
  have hr := unary_add' hk1 hw
  have hd := unary_to_binary.comp (unary_add' hr hr)
  let ekey := Circuit.encWithFinUnary encIn (fun x => k x + 1)
  have hfst : ComputableInPolyTime (fun q : Σ x, Fin (k x + 1) => q.1) ekey encIn :=
    Circuit.computableInPolyTime_withFinUnary_fst id'
  have hval : ComputableInPolyTime (fun q : Σ x, Fin (k x + 1) => q.2.val) ekey encNat :=
    Circuit.computableInPolyTime_withFinUnary_val_binary id'
  have hmsVal : ∀ (k' w' : ℕ) (j : Fin (k' + 1)),
      (routeValuesCircuit.matchingSelector (Fin.castSucc : Fin k' → Fin (k' + 1))
        (Fin.last k') w' j).val = j.val := by
    intro k' w' j
    refine Fin.lastCases ?_ (fun i => ?_) j <;>
      simp [routeValuesCircuit.matchingSelector]
  have hkey : ComputableInPolyTime
      (fun q : Σ x, Fin (k x + 1) =>
        (routeValuesCircuit.matchingSelector (Fin.castSucc : Fin (k q.1) → Fin (k q.1 + 1))
          (Fin.last (k q.1)) (width q.1) q.2).val) ekey encNat :=
    hval.of_enc_eq fun q => by congr 1; exact hmsVal (k q.1) (width q.1) q.2
  have hwire := unary_to_binary.comp (hr.comp hfst)
  have hlex := lexLt_uniform
    (l := fun x => Fin.natAdd (k x + 1 + width x) ∘
      routeValuesCircuit.matchingSelector (Fin.castSucc : Fin (k x) → Fin (k x + 1))
        (Fin.last (k x)) (width x))
    (r := fun x => Fin.castAdd (k x + 1 + width x) ∘
      routeValuesCircuit.matchingSelector (Fin.castSucc : Fin (k x) → Fin (k x + 1))
        (Fin.last (k x)) (width x))
    hd hk1 (binary_add' hwire hkey) hkey
  exact bitonicSortTraceCircuit.pair_uniform up hr hlex

theorem switch_code_polyTime {r : γ → ℕ} (hr : ComputableInPolyTime r encIn encUnary) :
    ComputableInPolyTime (fun x => (compareSwapCircuit.switch (r x)).code) encIn encCode :=
  bitonicSortTraceCircuit.switch_uniform hr

private theorem formula_const_true_code (m : ℕ) :
    (Formula.const (n := m) true).toCircuit.code = ([(.const true, [])], [m]) := by
  simp [Formula.const, Formula.toCircuit, Circuit.code_comp, Circuit.code_pi,
    Circuit.code_oneGate, Circuit.appendCodes, Circuit.compCode, Circuit.compCodeWire]

end LeafCodes

/-! ### Section 3: `DagState` encoding, node constructors, and `buildAugmentedGraphRaw` -/

/-- Compact encoding of `DagState` via its node list. -/
def eDagState : DagState ↪ List Bool :=
  ⟨fun s => encList eAugNode s.nodes, by
    rintro ⟨ns1⟩ ⟨ns2⟩ h
    congr 1
    exact (encList eAugNode).injective h⟩

section DagStatePrimitives

variable {γ : Type} {encIn : γ ↪ List Bool}

theorem dagState_nodes_polyTime {s : γ → DagState}
    (hs : ComputableInPolyTime s encIn eDagState) :
    ComputableInPolyTime (fun x => (s x).nodes) encIn (encList eAugNode) :=
  hs.of_enc_eq fun _ => rfl

theorem of_dagState_nodes_polyTime {s : γ → DagState}
    (hs : ComputableInPolyTime (fun x => (s x).nodes) encIn (encList eAugNode)) :
    ComputableInPolyTime s encIn eDagState :=
  hs.of_enc_eq fun _ => rfl

theorem dagState_push_polyTime {s : γ → DagState} {nd : γ → AugNode}
    (hs : ComputableInPolyTime s encIn eDagState)
    (hnd : ComputableInPolyTime nd encIn eAugNode) :
    ComputableInPolyTime (fun x => (s x).push (nd x)) encIn (encProd eDagState encUnary) := by
  have hns := dagState_nodes_polyTime hs
  have hlen : ComputableInPolyTime (fun x => (s x).nodes.length) encIn encUnary := by fun_prop
  have happ : ComputableInPolyTime (fun x => (⟨(s x).nodes ++ [nd x]⟩ : DagState))
      encIn eDagState :=
    of_dagState_nodes_polyTime (append' hns (cons' hnd (const [])))
  exact happ.prod hlen

theorem augNode_leaf_polyTime {n : γ → ℕ} {cd : γ → RawCode}
    (hn : ComputableInPolyTime n encIn encNat)
    (hcd : ComputableInPolyTime cd encIn encCode) :
    ComputableInPolyTime (fun x => (DagNode.leaf (n x) (cd x) : AugNode)) encIn eAugNode :=
  of_augNodeToData_polyTime (eAugNodeData_leaf_polyTime hn hcd)

theorem augNode_comp_polyTime {n d c : γ → ℕ}
    (hn : ComputableInPolyTime n encIn encNat)
    (hd : ComputableInPolyTime d encIn encUnary)
    (hc : ComputableInPolyTime c encIn encUnary) :
    ComputableInPolyTime (fun x => (DagNode.comp (n x) (d x) (c x) : AugNode)) encIn eAugNode :=
  of_augNodeToData_polyTime (eAugNodeData_comp_polyTime hn hd hc)

theorem augNode_append_polyTime {n c d : γ → ℕ}
    (hn : ComputableInPolyTime n encIn encNat)
    (hc : ComputableInPolyTime c encIn encUnary)
    (hd : ComputableInPolyTime d encIn encUnary) :
    ComputableInPolyTime (fun x => (DagNode.append (n x) (c x) (d x) : AugNode)) encIn eAugNode :=
  of_augNodeToData_polyTime (eAugNodeData_append_polyTime hn hc hd)

theorem augNode_replicate_polyTime {n k c : γ → ℕ}
    (hn : ComputableInPolyTime n encIn encNat)
    (hk : ComputableInPolyTime k encIn encNat)
    (hc : ComputableInPolyTime c encIn encUnary) :
    ComputableInPolyTime (fun x => (DagNode.replicate (n x) (k x) (c x) : AugNode))
      encIn eAugNode :=
  of_augNodeToData_polyTime (eAugNodeData_replicate_polyTime hn hk hc)

theorem augNode_parallel_polyTime {n p a b : γ → ℕ}
    (hn : ComputableInPolyTime n encIn encNat)
    (hp : ComputableInPolyTime p encIn encNat)
    (ha : ComputableInPolyTime a encIn encUnary)
    (hb : ComputableInPolyTime b encIn encUnary) :
    ComputableInPolyTime (fun x => (DagNode.parallel (n x) (p x) (a x) (b x) : AugNode))
      encIn eAugNode :=
  of_augNodeToData_polyTime (eAugNodeData_parallel_polyTime hn hp ha hb)

theorem augNode_wire_polyTime {n m : γ → ℕ} {f : γ → WireExpr}
    (hn : ComputableInPolyTime n encIn encNat)
    (hm : ComputableInPolyTime m encIn encNat)
    (hf : ComputableInPolyTime f encIn eWireExpr) :
    ComputableInPolyTime (fun x => (DagNode.wire (n x) (m x) (f x) : AugNode)) encIn eAugNode :=
  of_augNodeToData_polyTime (eAugNodeData_wire_polyTime hn hm hf)

theorem augNode_subst_polyTime {n m : γ → ℕ} {ρ : γ → SubstExpr}
    (hn : ComputableInPolyTime n encIn encNat)
    (hm : ComputableInPolyTime m encIn encNat)
    (hρ : ComputableInPolyTime ρ encIn eSubstExpr) :
    ComputableInPolyTime (fun x => (DagNode.subst (n x) (m x) (ρ x) : AugNode)) encIn eAugNode :=
  of_augNodeToData_polyTime (eAugNodeData_subst_polyTime hn hm hρ)

theorem augNode_pi_polyTime {n k : γ → ℕ} {fam : γ → AugFamily}
    (hn : ComputableInPolyTime n encIn encNat)
    (hk : ComputableInPolyTime k encIn encNat)
    (hfam : ComputableInPolyTime fam encIn eAugFamily) :
    ComputableInPolyTime (fun x => (DagNode.pi (n x) (k x) (fam x) : AugNode)) encIn eAugNode :=
  of_augNodeToData_polyTime (eAugNodeData_pi_polyTime hn hk hfam)

theorem augNode_balanced_polyTime {n op unit k : γ → ℕ} {fam : γ → AugFamily}
    (hn : ComputableInPolyTime n encIn encNat)
    (hop : ComputableInPolyTime op encIn encUnary)
    (hunit : ComputableInPolyTime unit encIn encUnary)
    (hk : ComputableInPolyTime k encIn encNat)
    (hfam : ComputableInPolyTime fam encIn eAugFamily) :
    ComputableInPolyTime (fun x => (DagNode.balanced (n x) (op x) (unit x) (k x) (fam x) : AugNode))
      encIn eAugNode :=
  of_augNodeToData_polyTime (eAugNodeData_balanced_polyTime hn hop hunit hk hfam)

theorem augNode_propagate_polyTime {count : γ → ℕ}
    (hc : ComputableInPolyTime count encIn encNat) :
    ComputableInPolyTime (fun x => (DagNode.propagate (count x) : AugNode)) encIn eAugNode :=
  of_augNodeToData_polyTime (eAugNodeData_propagate_polyTime hc)

theorem wireExpr_idE_polyTime :
    ComputableInPolyTime (fun _ : γ => WireExpr.idE) encIn eWireExpr :=
  const _

theorem wireExpr_shiftE_polyTime {c : γ → ℕ} (hc : ComputableInPolyTime c encIn encNat) :
    ComputableInPolyTime (fun x => WireExpr.shiftE (c x)) encIn eWireExpr :=
  wireExpr_affine_polyTime (const 1) hc

theorem wireExpr_divE_polyTime {R : γ → ℕ} (hR : ComputableInPolyTime R encIn encNat) :
    ComputableInPolyTime (fun x => WireExpr.divE (R x)) encIn eWireExpr :=
  wireExpr_digits_polyTime hR wireExpr_idE_polyTime (wireExpr_affine_polyTime (const 0) (const 0))

theorem wireExpr_modE_polyTime {R : γ → ℕ} (hR : ComputableInPolyTime R encIn encNat) :
    ComputableInPolyTime (fun x => WireExpr.modE (R x)) encIn eWireExpr :=
  wireExpr_digits_polyTime hR (wireExpr_affine_polyTime (const 0) (const 0)) wireExpr_idE_polyTime

end DagStatePrimitives

/-! #### Wire/Subst expressions used by `buildAugmentedGraphRaw` -/

section ConcreteExprs

variable {γ : Type} {encIn : γ ↪ List Bool}

private theorem gatherExpr_polyTime {n r : γ → ℕ}
    (hn : ComputableInPolyTime n encIn encNat) (hr : ComputableInPolyTime r encIn encNat) :
    ComputableInPolyTime (fun x => DagSort.gatherExpr (n x) (r x)) encIn eWireExpr := by
  unfold DagSort.gatherExpr
  have h2r := binary_add' hr hr
  exact wireExpr_cond_polyTime h2r hr
    (wireExpr_digits_polyTime h2r (wireExpr_affine_polyTime hr (const 0)) wireExpr_idE_polyTime)
    (wireExpr_digits_polyTime h2r (wireExpr_affine_polyTime hr (binary_mul' hn hr))
      wireExpr_idE_polyTime)

private theorem layerScatterExpr_polyTime {n r : γ → ℕ}
    (hn : ComputableInPolyTime n encIn encNat) (hr : ComputableInPolyTime r encIn encNat) :
    ComputableInPolyTime (fun x => DagSort.layerScatterExpr (n x) (r x)) encIn eWireExpr := by
  unfold DagSort.layerScatterExpr
  have h2rr := binary_add' (const 2) (binary_add' hr hr)
  exact wireExpr_cond_polyTime (const 0) (binary_mul' hn (const 2))
    (wireExpr_digits_polyTime (const 2) (wireExpr_affine_polyTime h2rr (const 0))
      wireExpr_idE_polyTime)
    (wireExpr_digits_polyTime hr
      (wireExpr_cond_polyTime (const 0) hn
        (wireExpr_affine_polyTime h2rr (const 2))
        (wireExpr_affine_polyTime h2rr (binary_add' (const 2) hr)))
      wireExpr_idE_polyTime)

private theorem collectExpr_polyTime {a b n r : γ → ℕ}
    (ha : ComputableInPolyTime a encIn encNat) (hb : ComputableInPolyTime b encIn encNat)
    (hn : ComputableInPolyTime n encIn encNat) (hr : ComputableInPolyTime r encIn encNat) :
    ComputableInPolyTime (fun x => DagSort.collectExpr (a x) (b x) (n x) (r x))
      encIn eWireExpr := by
  unfold DagSort.collectExpr
  have ha2 := binary_mul' ha (const 2)
  have hb2 := binary_mul' hb (const 2)
  have hnr := binary_mul' hn hr
  exact wireExpr_cond_polyTime (const 0) ha2 wireExpr_idE_polyTime
    (wireExpr_cond_polyTime (const 0) hb2 (wireExpr_shiftE_polyTime (binary_add' ha2 hnr))
      (wireExpr_cond_polyTime (const 0) hnr (wireExpr_shiftE_polyTime ha2)
        (wireExpr_shiftE_polyTime (binary_add' (binary_add' ha2 hnr) hb2))))

private theorem unlayerGatherExpr_polyTime {n r : γ → ℕ}
    (hn : ComputableInPolyTime n encIn encNat) (hr : ComputableInPolyTime r encIn encNat) :
    ComputableInPolyTime (fun x => DagSort.unlayerGatherExpr (n x) (r x)) encIn eWireExpr := by
  unfold DagSort.unlayerGatherExpr
  have h2rr := binary_add' (const 2) (binary_add' hr hr)
  have hn2 := binary_mul' hn (const 2)
  exact wireExpr_cond_polyTime h2rr (const 2)
    (wireExpr_digits_polyTime h2rr (wireExpr_affine_polyTime (const 2) (const 0))
      wireExpr_idE_polyTime)
    (wireExpr_cond_polyTime h2rr hr
      (wireExpr_digits_polyTime h2rr (wireExpr_affine_polyTime hr hn2) wireExpr_idE_polyTime)
      (wireExpr_digits_polyTime h2rr
        (wireExpr_affine_polyTime hr (binary_add' hn2 (binary_mul' hn hr))) wireExpr_idE_polyTime))

private theorem scatterExpr_polyTime {n r : γ → ℕ}
    (hn : ComputableInPolyTime n encIn encNat) (hr : ComputableInPolyTime r encIn encNat) :
    ComputableInPolyTime (fun x => DagSort.scatterExpr (n x) (r x)) encIn eWireExpr := by
  unfold DagSort.scatterExpr
  have h2r := binary_add' hr hr
  exact wireExpr_digits_polyTime hr
    (wireExpr_cond_polyTime (const 0) hn
      (wireExpr_affine_polyTime h2r (const 0)) (wireExpr_affine_polyTime h2r hr))
    wireExpr_idE_polyTime

private theorem selectExpr_polyTime {a t r α β : γ → ℕ}
    (ha : ComputableInPolyTime a encIn encNat) (ht : ComputableInPolyTime t encIn encNat)
    (hr : ComputableInPolyTime r encIn encNat) (hα : ComputableInPolyTime α encIn encNat)
    (hβ : ComputableInPolyTime β encIn encNat) :
    ComputableInPolyTime (fun x => DagSort.selectExpr (a x) (t x) (r x) (α x) (β x))
      encIn eWireExpr := by
  unfold DagSort.selectExpr
  exact wireExpr_cond_polyTime (const 0) (binary_mul' ha (const 2))
    (wireExpr_shiftE_polyTime (binary_mul' hα (const 2)))
    (wireExpr_shiftE_polyTime (binary_add' (binary_mul' ht (const 2)) (binary_mul' hβ hr)))

private def scansStep (par : ℕ × ℕ) (st : ℕ × WireExpr) : ℕ × WireExpr :=
  let rem := st.1
  let bit := par.2 - (rem + 1)
  (rem + 1, WireExpr.cond 0 (2 * par.1)
    (WireExpr.cond 0 par.1 (WireExpr.shiftE (bit * par.1)) (WireExpr.shiftE (par.2 * par.1)))
    st.2)

private theorem scansStep_iter (count width : ℕ) :
    ∀ k, (scansStep (count, width))^[k] (0, WireExpr.idE) = (k, scansWireExpr count width k)
  | 0 => rfl
  | k + 1 => by
    rw [Function.iterate_succ_apply', scansStep_iter count width k]
    rfl

private theorem length_eWireTok_le_aux (c1 c2 : ℕ) :
    (eWireTok (.affine 1 c1)).length ≤ c1.size + 10 ∧
    (eWireTok (.cond 0 c2 3)).length ≤ 2 * c2.size + 15 := by
  constructor
  · simp only [eWireTok_apply, eWireTok_toSum, encSum_inl, List.length_cons, length_encProd,
      length_encNat_eq_size]
    have h1 : (1 : ℕ).size = 1 := by decide
    omega
  · simp only [eWireTok_apply, eWireTok_toSum, encSum_inr, encSum_inl, List.length_cons,
      length_encProd, length_encNat_eq_size, encUnary_apply, List.length_replicate, Nat.size_zero]
    omega

private theorem scansWireExpr_polyTime {count width : γ → ℕ}
    (hc : ComputableInPolyTime count encIn encNat)
    (hw : ComputableInPolyTime width encIn encUnary) :
    ComputableInPolyTime (fun x => scansWireExpr (count x) (width x) (width x))
      encIn eWireExpr := by
  let encPar := encProd encNat encUnary
  let encSt := encProd encUnary eWireExpr
  have hstep : ComputableInPolyTime (fun q : (ℕ × ℕ) × (ℕ × WireExpr) => scansStep q.1 q.2)
      (encProd encPar encSt) encSt := by
    have hcP := (fst encNat encUnary).comp (fst encPar encSt)
    have hwP := (snd encNat encUnary).comp (fst encPar encSt)
    have hrem := (fst encUnary eWireExpr).comp (snd encPar encSt)
    have hacc := (snd encUnary eWireExpr).comp (snd encPar encSt)
    have hrem1 := unary_add' hrem (const 1)
    have hbit := unary_to_binary.comp (unary_sub' hwP hrem1)
    have hwB := unary_to_binary.comp hwP
    have hlo := wireExpr_cond_polyTime (const 0) hcP
      (wireExpr_shiftE_polyTime (binary_mul' hbit hcP))
      (wireExpr_shiftE_polyTime (binary_mul' hwB hcP))
    exact hrem1.prod (wireExpr_cond_polyTime (const 0) (binary_mul' (const 2) hcP) hlo hacc)
  have hinit : ComputableInPolyTime (fun _ : γ => ((0 : ℕ), WireExpr.idE)) encIn encSt :=
    (const (encOut := encUnary) 0).prod wireExpr_idE_polyTime
  have hiter := (iterateWith_spec (step := scansStep) (hc.prod hw) hw hinit hstep
    (fun x s st => st.1 = s ∧ (eWireExpr st.2).length ≤
      (eWireExpr WireExpr.idE).length + s * (20 * ((encNat (count x)).length + width x + 20)))
    (fun _ => ⟨rfl, by simp⟩)
    (fun x s st _ ⟨h1, h2⟩ => by
      dsimp only [scansStep]
      refine ⟨by omega, ?_⟩
      change (encList eWireTok _).length ≤ _
      simp only [wireToFlat, List.length_cons, List.length_append, List.length_nil,
        Cslib.Encoding.length_encList, List.map_cons, List.map_append, List.map_nil,
        List.sum_cons, List.sum_append, List.sum_nil, Nat.zero_add, Nat.reduceAdd]
      have hlen1 := (length_eWireTok_le_aux ((width x - (st.1 + 1)) * count x) (count x)).1
      have hlen2 := (length_eWireTok_le_aux (width x * count x) (2 * count x)).1
      have hlen4 := (length_eWireTok_le_aux 0 (2 * count x)).2
      have hcond1 : (eWireTok (.cond 0 (count x) 1)).length ≤ 2 * (count x).size + 15 := by
        enc_len [eWireTok_apply, eWireTok_toSum, length_encNat_eq_size, Nat.size_zero]
      have hsz1 : ((width x - (st.1 + 1)) * count x).size ≤ width x + (count x).size := by
        have hm := size_mul_le (width x - (st.1 + 1)) (count x)
        have hw1 : (width x - (st.1 + 1)).size ≤ width x :=
          le_trans (Nat.size_le.2 Nat.lt_two_pow_self) (Nat.sub_le _ _)
        omega
      have hsz2 : (width x * count x).size ≤ width x + (count x).size := by
        have hm := size_mul_le (width x) (count x)
        have hw1 : (width x).size ≤ width x := Nat.size_le.2 Nat.lt_two_pow_self
        omega
      have hsz3 : (2 * count x).size ≤ 2 + (count x).size := by
        have hm := size_mul_le 2 (count x)
        have h2s : (2 : ℕ).size = 2 := by decide
        omega
      have haccLen : (encList eWireTok (wireToFlat st.2)).length =
          2 * ((wireToFlat st.2).map fun a => (eWireTok a).length).sum +
            (wireToFlat st.2).length := by
        simp [Cslib.Encoding.length_encList]
      change (encList eWireTok (wireToFlat st.2)).length ≤ _ at h2
      rw [haccLen, length_encNat_eq_size] at h2
      have : (s + 1) * (20 * ((count x).size + width x + 20)) =
          s * (20 * ((count x).size + width x + 20)) +
            20 * ((count x).size + width x + 20) := by ring
      rw [length_encNat_eq_size]
      omega)
    (size := fun x =>
      2 * width x + ((eWireExpr WireExpr.idE).length +
        width x * (20 * ((encNat (count x)).length + width x + 20))) + 1)
    (by
      have hwPB := hw.polyBounded
      have hterm := (PolyBounded.const 20).mul
        ((hc.polyBounded_length.add hwPB).add (PolyBounded.const 20))
      exact (((PolyBounded.const 2).mul hwPB).add
        ((PolyBounded.const (eWireExpr WireExpr.idE).length).add (hwPB.mul hterm))).add
        (PolyBounded.const 1))
    (fun x s st hs ⟨h1, h2⟩ => by
      simp only [encSt, length_encProd, encUnary_apply, List.length_replicate]
      have hmul : s * (20 * ((encNat (count x)).length + width x + 20)) ≤
          width x * (20 * ((encNat (count x)).length + width x + 20)) :=
        Nat.mul_le_mul_right _ hs
      omega)).1
  have hres := (snd encUnary eWireExpr).comp hiter
  refine hres.of_enc_eq fun x => ?_
  congr 1
  simp only [Function.comp_apply, scansStep_iter]

private theorem broadcastOutputExpr_polyTime {count hdr width : γ → ℕ}
    (hc : ComputableInPolyTime count encIn encNat)
    (hhw : ComputableInPolyTime hdr encIn encNat)
    (hwidth : ComputableInPolyTime width encIn encNat) :
    ComputableInPolyTime (fun x => broadcastOutputExpr (count x) (hdr x) (width x))
      encIn eWireExpr := by
  have hR := binary_add' hhw hwidth
  have hnz := wireExpr_cond_polyTime hR hhw wireExpr_idE_polyTime
    (wireExpr_digits_polyTime hR
      (wireExpr_affine_polyTime (const 1) (binary_mul' hc hR))
      (wireExpr_affine_polyTime hc (const 0)))
  have h := (binary_beq' hc (const 0)).ite wireExpr_idE_polyTime hnz
  refine h.of_enc_eq fun x => ?_
  congr 1
  unfold broadcastOutputExpr
  by_cases hcx : count x = 0 <;> simp [hcx]

private theorem answerWiringExpr_polyTime {h width : γ → ℕ}
    (hh : ComputableInPolyTime h encIn encNat)
    (hw : ComputableInPolyTime width encIn encNat) :
    ComputableInPolyTime (fun x => answerWiringExpr (h x) (width x)) encIn eWireExpr := by
  have hnz := wireExpr_digits_polyTime hw
    (wireExpr_affine_polyTime (binary_add' hh hw) hh) wireExpr_idE_polyTime
  have hres := (binary_beq' hw (const 0)).ite wireExpr_idE_polyTime hnz
  refine hres.of_enc_eq fun x => ?_
  congr 1
  unfold answerWiringExpr
  by_cases hwx : width x = 0 <;> simp [hwx]

private theorem payloadPinExpr_polyTime {k r : γ → ℕ}
    (hk : ComputableInPolyTime k encIn encNat)
    (hr : ComputableInPolyTime r encIn encNat) :
    ComputableInPolyTime (fun x => payloadPinExpr (k x) (r x)) encIn eWireExpr := by
  have hnz := wireExpr_digits_polyTime hr
    (wireExpr_affine_polyTime (binary_add' hk hr) hk) wireExpr_idE_polyTime
  have hres := (binary_beq' hr (const 0)).ite wireExpr_idE_polyTime hnz
  refine hres.of_enc_eq fun x => ?_
  congr 1
  unfold payloadPinExpr
  by_cases hrx : r x = 0 <;> simp [hrx]

private theorem rowPinsExpr_polyTime {q n ticks : γ → ℕ}
    (hq : ComputableInPolyTime q encIn encNat)
    (hn : ComputableInPolyTime n encIn encNat)
    (ht : ComputableInPolyTime ticks encIn encNat) :
    ComputableInPolyTime (fun x => DagWires.rowPinsExpr (q x) (n x) (ticks x)) encIn eWireExpr := by
  unfold DagWires.rowPinsExpr
  have hqn := binary_add' hq hn
  exact wireExpr_cond_polyTime hqn hq
    (wireExpr_digits_polyTime hqn (wireExpr_affine_polyTime hq (const 0)) wireExpr_idE_polyTime)
    (wireExpr_digits_polyTime hqn (wireExpr_affine_polyTime hn (binary_mul' ht hq))
      wireExpr_idE_polyTime)

private theorem regPinsExpr_polyTime {w k : γ → ℕ}
    (hw : ComputableInPolyTime w encIn encNat)
    (hk : ComputableInPolyTime k encIn encNat) :
    ComputableInPolyTime (fun x => DagWires.regPinsExpr (w x) (k x)) encIn eWireExpr := by
  unfold DagWires.regPinsExpr
  exact wireExpr_digits_polyTime hw
    (wireExpr_affine_polyTime hk (binary_mul' (const 2) hk)) wireExpr_idE_polyTime

private theorem probePinsExpr_polyTime {checks w : γ → ℕ}
    (hc : ComputableInPolyTime checks encIn encNat)
    (hw : ComputableInPolyTime w encIn encNat) :
    ComputableInPolyTime (fun x => DagWires.probePinsExpr (checks x) (w x)) encIn eWireExpr := by
  unfold DagWires.probePinsExpr probeWidth outputWidth
  have hpw := binary_add' (binary_add' (binary_add' hw (const 1)) hw) (const 1)
  exact wireExpr_digits_polyTime hpw
    (wireExpr_affine_polyTime (binary_add' hpw (const 3)) hc) wireExpr_idE_polyTime

private theorem writerSourceExpr_polyTime {r w t : γ → ℕ}
    (hr : ComputableInPolyTime r encIn encNat)
    (hw : ComputableInPolyTime w encIn encNat)
    (ht : ComputableInPolyTime t encIn encNat) :
    ComputableInPolyTime (fun x => DagWires.writerSourceExpr (r x) (w x) (t x))
      encIn eWireExpr := by
  unfold DagWires.writerSourceExpr probeWidth outputWidth
  have hpw := binary_add' (binary_add' (binary_add' hw (const 1)) hw) (const 1)
  have hb := binary_add'
    (binary_mul' ht (binary_mul' (binary_add' hr (const 2)) (const 1))) hpw
  exact wireExpr_digits_polyTime (const 3)
    (wireExpr_affine_polyTime (binary_add' hpw (const 3)) hb) wireExpr_idE_polyTime

private theorem writerInputsExpr_polyTime {d o c u w : γ → ℕ} {src : γ → WireExpr}
    (hd : ComputableInPolyTime d encIn encNat)
    (ho : ComputableInPolyTime o encIn encNat)
    (hc : ComputableInPolyTime c encIn encNat)
    (hu : ComputableInPolyTime u encIn encNat)
    (hw : ComputableInPolyTime w encIn encNat)
    (hsrc : ComputableInPolyTime src encIn eWireExpr) :
    ComputableInPolyTime (fun x => DagWires.writerInputsExpr (d x) (o x) (c x) (u x) (w x) (src x))
      encIn eWireExpr := by
  unfold DagWires.writerInputsExpr probeWidth outputWidth
  have hw1 := binary_add' hw (const 1)
  have hpw := binary_add' (binary_add' (binary_add' hw1 (const 1)) hw1) (const 1)
  have how := binary_add' hpw (const 3)
  exact wireExpr_cond_polyTime (const 0) hd hsrc
    (wireExpr_cond_polyTime (const 0) (binary_mul' hu hpw)
      (wireExpr_digits_polyTime hpw (wireExpr_affine_polyTime how (binary_add' ho hc))
        wireExpr_idE_polyTime)
      (wireExpr_shiftE_polyTime (binary_add' ho (binary_add' hc (binary_mul' hu how)))))

private theorem emitterPinsExpr_polyTime {r w k : γ → ℕ}
    (hr : ComputableInPolyTime r encIn encNat)
    (hw : ComputableInPolyTime w encIn encNat)
    (hk : ComputableInPolyTime k encIn encNat) :
    ComputableInPolyTime (fun x => DagWires.emitterPinsExpr (r x) (w x) (k x)) encIn eWireExpr := by
  unfold DagWires.emitterPinsExpr actionWidth packetWidth
  have hw1 := binary_add' hw (const 1)
  have hpw := binary_add' (const 4) (binary_add' hw1 (binary_add' hw1 hw1))
  have haw := binary_add' hpw (binary_add' (binary_mul' hr hw) (const 1))
  exact wireExpr_cond_polyTime (const 0) hk (wireExpr_shiftE_polyTime haw) wireExpr_idE_polyTime

private theorem recordExpr_polyTime {d a w : γ → ℕ}
    (hd : ComputableInPolyTime d encIn encNat)
    (ha : ComputableInPolyTime a encIn encNat)
    (hw : ComputableInPolyTime w encIn encNat) :
    ComputableInPolyTime (fun x => DagWires.recordExpr (d x) (a x) (w x)) encIn eSubstExpr := by
  unfold DagWires.recordExpr
  have hRW := binary_add' (binary_add' ha hd)
    (binary_add' (binary_add' ha (binary_add' hw hw)) (const 1))
  have hraw := binary_add' (binary_add' ha hw) (const 1)
  have h1 := substExpr_inp_polyTime
    (wireExpr_digits_polyTime hRW (wireExpr_affine_polyTime hraw (const 1)) wireExpr_idE_polyTime)
  have h2 := substExpr_bit_polyTime (wireExpr_divE_polyTime hRW)
    (binary_sub' hd (const 1)) (wireExpr_modE_polyTime hRW)
  have h3 := substExpr_inp_polyTime
    (wireExpr_digits_polyTime hRW (wireExpr_affine_polyTime hraw (const 0))
      (wireExpr_affine_polyTime (const 0) (const 0)))
  have h5 := substExpr_inp_polyTime
    (wireExpr_digits_polyTime hRW (wireExpr_affine_polyTime hraw (binary_add' (const 1) ha))
      wireExpr_idE_polyTime)
  exact substExpr_cond_polyTime hRW ha h1
    (substExpr_cond_polyTime hRW hd h2
      (substExpr_cond_polyTime hRW (const 1) h3
        (substExpr_cond_polyTime hRW ha h1
          (substExpr_cond_polyTime hRW hw h5 (substExpr_const_polyTime (const false))))))

private theorem adviceSubstSliceExpr_polyTime {a w adviceLen n base : γ → ℕ}
    {addrs vals : γ → List ℕ}
    (ha : ComputableInPolyTime a encIn encNat)
    (hw : ComputableInPolyTime w encIn encNat)
    (hadv : ComputableInPolyTime adviceLen encIn encNat)
    (hn : ComputableInPolyTime n encIn encNat)
    (hbase : ComputableInPolyTime base encIn encNat)
    (haddrs : ComputableInPolyTime addrs encIn (encList encNat))
    (hvals : ComputableInPolyTime vals encIn (encList encNat)) :
    ComputableInPolyTime
      (fun x => DagWires.adviceSubstSliceExpr (a x) (w x) (adviceLen x) (n x) (base x)
        (addrs x) (vals x)) encIn eSubstExpr := by
  unfold DagWires.adviceSubstSliceExpr DagWires.advicePrefixSliceExpr
  have hdU := binary_clog_two.comp (binary_add' hadv hn)
  have hd := unary_to_binary.comp hdU
  have hZ := binary_sub' (binary_two_pow.comp hdU) (binary_add' hadv hn)
  have hraw := binary_add' (binary_add' ha hw) (const 1)
  have hdiv := wireExpr_divE_polyTime hraw
  have hmod := wireExpr_modE_polyTime hraw
  have hpref := substExpr_cond_polyTime (const 0) (binary_mul' (binary_add' hZ hadv) hraw)
    (substExpr_cond_polyTime (const 0) (binary_mul' hZ hraw)
      (substExpr_const_polyTime (const false))
      (substExpr_cond_polyTime hraw (const 1) (substExpr_const_polyTime (const true))
        (substExpr_cond_polyTime hraw ha
          (substExpr_adv_polyTime hbase haddrs hdiv (binary_sub' ha (const 1)) hmod)
          (substExpr_adv_polyTime hbase hvals hdiv (binary_sub' hw (const 1)) hmod))))
    (substExpr_inp_polyTime wireExpr_idE_polyTime)
  exact substExpr_bind_polyTime (recordExpr_polyTime hd ha hw) hpref

private theorem readTraceExpr_polyTime {a w u base : γ → ℕ}
    (ha : ComputableInPolyTime a encIn encNat)
    (hw : ComputableInPolyTime w encIn encNat)
    (hu : ComputableInPolyTime u encIn encNat)
    (hbase : ComputableInPolyTime base encIn encNat) :
    ComputableInPolyTime (fun x => DagWires.readTraceExpr (a x) (w x) (u x) (base x))
      encIn eSubstExpr := by
  unfold DagWires.readTraceExpr
  have hR := binary_add' (binary_add' ha (binary_add' hw (const 1))) (const 1)
  have huR := binary_mul' hu hR
  have h00 : ComputableInPolyTime (fun _ : γ => WireExpr.affine 0 0) encIn eWireExpr :=
    wireExpr_affine_polyTime (const 0) (const 0)
  exact substExpr_cond_polyTime (const 0) huR (substExpr_inp_polyTime wireExpr_idE_polyTime)
    (substExpr_cond_polyTime hR (const 1) (substExpr_const_polyTime (const false))
      (substExpr_cond_polyTime hR ha
        (substExpr_bit_polyTime
          (wireExpr_digits_polyTime hR (wireExpr_affine_polyTime (const 1) hbase) h00)
          (binary_sub' ha (const 1)) (wireExpr_modE_polyTime hR))
        (substExpr_cond_polyTime hR hw (substExpr_const_polyTime (const false))
          (substExpr_inp_polyTime
            (wireExpr_digits_polyTime hR (wireExpr_affine_polyTime (const 1) huR) h00)))))

private theorem commandExpr_polyTime {a w d u : γ → ℕ} {src : γ → WireExpr}
    (ha : ComputableInPolyTime a encIn encNat)
    (hw : ComputableInPolyTime w encIn encNat)
    (hd : ComputableInPolyTime d encIn encNat)
    (hu : ComputableInPolyTime u encIn encNat)
    (hsrc : ComputableInPolyTime src encIn eWireExpr) :
    ComputableInPolyTime (fun x => DagWires.commandExpr (a x) (w x) (d x) (u x) (src x))
      encIn eSubstExpr := by
  unfold DagWires.commandExpr
  have hR := binary_add' (binary_add' ha (binary_add' hw (const 1))) (const 1)
  have hdiv := wireExpr_divE_polyTime hR
  have hmod := wireExpr_modE_polyTime hR
  exact substExpr_cond_polyTime (const 0) (binary_mul' (binary_add' hd hu) hR)
    (substExpr_cond_polyTime (const 0) (binary_mul' hd hR)
      (substExpr_cond_polyTime hR (const 1) (substExpr_const_polyTime (const true))
        (substExpr_cond_polyTime hR ha
          (substExpr_bit_polyTime (wireExpr_comp_polyTime hsrc hdiv)
            (binary_sub' ha (const 1)) hmod)
          (substExpr_cond_polyTime hR hw (substExpr_const_polyTime (const false))
            (substExpr_inp_polyTime hdiv))))
      (substExpr_inp_polyTime (wireExpr_shiftE_polyTime hd)))
    (substExpr_inp_polyTime (wireExpr_shiftE_polyTime (binary_add' hd (binary_mul' hu hR))))

private theorem compactLookupSubstExprRaw_polyTime {w ticks progLen : γ → ℕ}
    {opcodes argsA argsB argsC : γ → List ℕ}
    (hw : ComputableInPolyTime w encIn encNat)
    (ht : ComputableInPolyTime ticks encIn encNat)
    (hpl : ComputableInPolyTime progLen encIn encUnary)
    (hop : ComputableInPolyTime opcodes encIn (encList encNat))
    (haA : ComputableInPolyTime argsA encIn (encList encNat))
    (haB : ComputableInPolyTime argsB encIn (encList encNat))
    (haC : ComputableInPolyTime argsC encIn (encList encNat)) :
    ComputableInPolyTime
      (fun x => compactLookupSubstExprRaw (w x) (ticks x) (progLen x)
        (opcodes x) (argsA x) (argsB x) (argsC x)) encIn eSubstExpr := by
  have hkU := pcBits_polyTime hpl
  have hk := unary_to_binary.comp hkU
  have hv := binary_add' (const 5) (binary_add' hw (binary_add' hw hw))
  have hR := binary_add' (binary_add' hk (const 1)) hv
  have hsrc := binary_two_pow.comp hkU
  have hdiv := wireExpr_divE_polyTime hR
  have hmod := wireExpr_modE_polyTime hR
  have hqk := (binary_beq' hk (const 0)).ite (substExpr_const_polyTime (const false))
    (substExpr_inp_polyTime (wireExpr_digits_polyTime hR
      (wireExpr_affine_polyTime hk (const 0)) wireExpr_idE_polyTime))
  have hqrow := substExpr_cond_polyTime hR hk hqk
    (substExpr_cond_polyTime hR (const 1) (substExpr_const_polyTime (const true))
      (substExpr_const_polyTime (const false)))
  have hsval := substExpr_cond_polyTime hR (const 5)
    (substExpr_advLsb_polyTime (const 0) hop hdiv hmod)
    (substExpr_cond_polyTime hR hw (substExpr_advLsb_polyTime (const 0) haA hdiv hmod)
      (substExpr_cond_polyTime hR hw (substExpr_advLsb_polyTime (const 0) haB hdiv hmod)
        (substExpr_advLsb_polyTime (const 0) haC hdiv hmod)))
  have hsrow := substExpr_cond_polyTime hR hk (substExpr_bitLsb_polyTime hdiv hmod)
    (substExpr_cond_polyTime hR (const 1) (substExpr_const_polyTime (const false)) hsval)
  have hprow := substExpr_cond_polyTime hR hk (substExpr_const_polyTime (const false))
    (substExpr_cond_polyTime hR (const 1) (substExpr_const_polyTime (const true))
      (substExpr_const_polyTime (const false)))
  have hres := substExpr_cond_polyTime (const 0) (binary_mul' ht hR) hqrow
    (substExpr_cond_polyTime (const 0) (binary_mul' hsrc hR) hsrow hprow)
  refine hres.of_enc_eq fun x => ?_
  congr 1
  unfold compactLookupSubstExprRaw
  by_cases hkz : pcBits (progLen x) = 0 <;> simp [hkz]

end ConcreteExprs

/-! #### Iterative `DagState` builders (`buildSortTraceAux`, `buildUnsortAux`, and callers) -/

private theorem length_encList_append_singleton {α : Type} (enc : α ↪ List Bool)
    (l : List α) (x : α) :
    (encList enc (l ++ [x])).length = (encList enc l).length + (2 * (enc x).length + 1) := by
  simp only [Cslib.Encoding.length_encList, List.map_append, List.map_singleton, List.sum_append,
    List.sum_singleton, List.length_append, List.length_singleton]
  omega

private theorem size_two_pow_le (d : ℕ) : (2 ^ d).size ≤ d + 1 := by
  refine Nat.size_le.mpr ?_
  exact Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self d)

private theorem length_eWireTok_affine_le (a b : ℕ) :
    (eWireTok (.affine a b)).length ≤ 2 * a.size + b.size + 4 := by
  enc_len [eWireTok_apply, eWireTok_toSum, length_encNat_eq_size]

private theorem length_eWireTok_digits_le (R hiSz : ℕ) :
    (eWireTok (.digits R hiSz)).length ≤ 2 * R.size + hiSz + 5 := by
  enc_len [eWireTok_apply, eWireTok_toSum, length_encNat_eq_size]

private theorem length_eWireTok_cond_le (R c loSz : ℕ) :
    (eWireTok (.cond R c loSz)).length ≤ 2 * R.size + 2 * c.size + loSz + 7 := by
  enc_len [eWireTok_apply, eWireTok_toSum, length_encNat_eq_size]

private theorem length_eAugNode_wire_le (n m : ℕ) (f : WireExpr) :
    (eAugNode (.wire n m f)).length ≤ 2 * n.size + 2 * m.size + (eWireExpr f).length + 12 := by
  simp only [eAugNode, Function.Embedding.coeFn_mk, augNodeToData, eAugNodeData_apply,
    eAugNodeData_toSum, encSum_inr, encSum_inl, List.length_cons, length_encProd,
    length_encNat_eq_size]
  omega

private theorem length_eAugNode_comp_le (n d c : ℕ) :
    (eAugNode (.comp n d c)).length ≤ 2 * n.size + 2 * d + c + 10 := by
  simp only [eAugNode, Function.Embedding.coeFn_mk, augNodeToData, eAugNodeData_apply,
    eAugNodeData_toSum, encSum_inr, encSum_inl, List.length_cons, length_encProd,
    length_encNat_eq_size, encUnary_apply, List.length_replicate]
  omega

private theorem length_eAugNode_append_le (n c d : ℕ) :
    (eAugNode (.append n c d)).length ≤ 2 * n.size + 2 * c + d + 10 := by
  simp only [eAugNode, Function.Embedding.coeFn_mk, augNodeToData, eAugNodeData_apply,
    eAugNodeData_toSum, encSum_inr, encSum_inl, List.length_cons, length_encProd,
    length_encNat_eq_size, encUnary_apply, List.length_replicate]
  omega

private theorem length_eAugNode_replicate_le (n k c : ℕ) :
    (eAugNode (.replicate n k c)).length ≤ 2 * n.size + 2 * k.size + c + 10 := by
  simp only [eAugNode, Function.Embedding.coeFn_mk, augNodeToData, eAugNodeData_apply,
    eAugNodeData_toSum, encSum_inr, encSum_inl, List.length_cons, length_encProd,
    length_encNat_eq_size, encUnary_apply, List.length_replicate]
  omega

private theorem length_eAugNode_parallel_le (n p a b : ℕ) :
    (eAugNode (.parallel n p a b)).length ≤ 2 * n.size + 2 * p.size + 2 * a + b + 12 := by
  simp only [eAugNode, Function.Embedding.coeFn_mk, augNodeToData, eAugNodeData_apply,
    eAugNodeData_toSum, encSum_inr, encSum_inl, List.length_cons, length_encProd,
    length_encNat_eq_size, encUnary_apply, List.length_replicate]
  omega

private theorem length_eWireExpr_le_of_toks (f : WireExpr) (B : ℕ)
    (h : ∀ t ∈ wireToFlat f, (eWireTok t).length ≤ B) :
    (eWireExpr f).length ≤ (wireToFlat f).length * (2 * B + 1) :=
  length_encList_le_of_forall eWireTok (wireToFlat f) B h

/-- In arithmetic wiring, every token is affine, a digit split or a conditional.
It suffices to bound the binary parameters and unary subtree lengths. -/
private theorem length_arithmeticWire_le (f : WireExpr) (B : ℕ)
    (h : ∀ t ∈ wireToFlat f, match t with
      | .affine a b => 2 * a.size + b.size + 4 ≤ B
      | .digits R hi => 2 * R.size + hi + 5 ≤ B
      | .cond R c lo => 2 * R.size + 2 * c.size + lo + 7 ≤ B
      | _ => False) :
    (eWireExpr f).length ≤ (wireToFlat f).length * (2 * B + 1) := by
  refine length_eWireExpr_le_of_toks f B fun t ht => ?_
  specialize h t ht
  cases t with
  | affine a b => exact (length_eWireTok_affine_le a b).trans h
  | digits R hi => exact (length_eWireTok_digits_le R hi).trans h
  | cond R c lo => exact (length_eWireTok_cond_le R c lo).trans h
  | comp | table => exact False.elim h

/-- General push bound: if `push` appends one node of length `≤ B`, list encoding grows by
`2 * B + 1`. -/
private theorem length_eDagState_push (s : DagState) (x : AugNode) :
    (eDagState (s.push x).1).length = (eDagState s).length + (2 * (eAugNode x).length + 1) :=
  length_encList_append_singleton eAugNode s.nodes x

private theorem size_arity_le (d : ℕ) : (arity d).size ≤ d + 1 := by
  rw [arity_eq_two_pow]; exact size_two_pow_le d

private theorem size_mergeTraceSize_le (d : ℕ) : (mergeTraceSize d).size ≤ 2 * d + 2 := by
  have hm := two_mul_mergeTraceSize d
  have hle : mergeTraceSize d ≤ d * 2 ^ d := by omega
  have h1 := (Nat.size_le_size hle).trans (size_mul_le d (2 ^ d))
  have h2 : d.size ≤ d := Nat.size_le.2 Nat.lt_two_pow_self
  have h3 := size_two_pow_le d
  omega

private theorem size_sortTraceSize_le (d : ℕ) : (sortTraceSize d).size ≤ 3 * d + 4 := by
  have hs := four_mul_sortTraceSize d
  have hle : sortTraceSize d ≤ d * (d + 1) * 2 ^ d := by omega
  have h1 := (Nat.size_le_size hle).trans (size_mul_le (d * (d + 1)) (2 ^ d))
  have h2 := size_mul_le d (d + 1)
  have hd1 : d.size ≤ d := Nat.size_le.2 Nat.lt_two_pow_self
  have hd2 : (d + 1).size ≤ d + 1 := Nat.size_le.2 Nat.lt_two_pow_self
  have h3 := size_two_pow_le d
  omega

-- Forward and inverse layers use the same row widths and scatter offsets.
private theorem layer_sizes (n r : ℕ) :
    let B := n.size + r.size + 4
    (r + r).size ≤ B ∧ (2 + r).size ≤ B ∧ (2 + (r + r)).size ≤ B ∧
    (n * 2).size ≤ B ∧ (n * r).size ≤ B ∧ ((n + n) * r).size ≤ B ∧
    (n * (r + r)).size ≤ B ∧ (n * (2 + (r + r))).size ≤ B ∧
    (n * 2 + n * r).size ≤ B ∧ (n * 2 + (n + n) * r).size ≤ B := by
  have h2 : (2 : ℕ).size = 2 := by decide
  have hrr := size_add_le_max r r
  have h2r := size_add_le_max 2 r
  have h2rr := size_add_le_max 2 (r + r)
  have hnn := size_add_le_max n n
  have hn2 := size_mul_le n 2
  have hnr := size_mul_le n r
  have hnnr := size_mul_le (n + n) r
  have hnrr := size_mul_le n (r + r)
  have hn2rr := size_mul_le n (2 + (r + r))
  have hleft := size_add_le_max (n * 2) (n * r)
  have hright := size_add_le_max (n * 2) ((n + n) * r)
  dsimp only
  omega

private theorem length_buildLayer_enc (s : DagState) (r n cmp : ℕ)
    (hcmp : cmp ≤ s.nodes.length) :
    (s.buildLayer r n cmp).1.nodes.length = s.nodes.length + 5 ∧
    (eDagState (s.buildLayer r n cmp).1).length ≤
      (eDagState s).length + 800 * (s.nodes.length + r.size + n.size + 20) := by
  unfold DagState.buildLayer
  dsimp only
  constructor
  · simp only [DagState.push_length]
  · repeat rw [length_eDagState_push]
    simp only [DagState.push_length, DagState.push_index]
    set B := s.nodes.length + r.size + n.size + 20
    have h1s : (1 : ℕ).size = 1 := by decide
    have h2s : (2 : ℕ).size = 2 := by decide
    obtain ⟨hrr, h2r, h2rr, hn2, hnr, hnnr, hnrr, hn2rr, hleft, hright⟩ := layer_sizes n r
    have hgE : (eWireExpr (DagSort.gatherExpr n r)).length ≤ 14 * (12 * B) := by
      refine (length_arithmeticWire_le (DagSort.gatherExpr n r) (5 * B) ?_).trans ?_ <;>
        simp [DagSort.gatherExpr, wireToFlat] <;> omega
    have hsE : (eWireExpr (DagSort.layerScatterExpr n r)).length ≤ 18 * (12 * B) := by
      refine (length_arithmeticWire_le (DagSort.layerScatterExpr n r) (5 * B) ?_).trans ?_ <;>
        simp [DagSort.layerScatterExpr, wireToFlat] <;> omega
    have hn1 := length_eAugNode_wire_le ((n + n) * r) (n * (r + r)) (DagSort.gatherExpr n r)
    have hn2' := length_eAugNode_replicate_le (r + r) n cmp
    have hn3 := length_eAugNode_comp_le ((n + n) * r) (s.nodes.length + 1) s.nodes.length
    have hn4 := length_eAugNode_wire_le (n * (2 + (r + r))) (n * 2 + (n + n) * r)
      (DagSort.layerScatterExpr n r)
    have hn5 := length_eAugNode_comp_le ((n + n) * r) (s.nodes.length + 1 + 1 + 1)
      (s.nodes.length + 1 + 1)
    omega

private theorem routing_sizes (a b n r : ℕ) :
    let B := a.size + b.size + n.size + r.size + 4
    (a * 2 + n * r).size ≤ B ∧ (b * 2 + n * r).size ≤ B ∧
    ((n + n) * r).size ≤ B ∧ ((a + b) * 2 + (n + n) * r).size ≤ B ∧
    (a + b).size ≤ a.size + b.size + 1 ∧ (a * 2).size ≤ B ∧
    ((a + b) * 2 + n * r).size ≤ B := by
  have h2 : (2 : ℕ).size = 2 := by decide
  have ha := size_mul_le a 2
  have hb := size_mul_le b 2
  have hab := size_add_le_max a b
  have hab2 := size_mul_le (a + b) 2
  have hnr := size_mul_le n r
  have hnn := size_add_le_max n n
  have hnnr := size_mul_le (n + n) r
  have hleft := size_add_le_max (a * 2) (n * r)
  have hright := size_add_le_max (b * 2) (n * r)
  have hchain := size_add_le_max ((a + b) * 2) (n * r)
  have hout := size_add_le_max ((a + b) * 2) ((n + n) * r)
  dsimp only
  omega

private theorem length_buildHalves_enc (s : DagState) (a b n r l rt : ℕ)
    (hl : l ≤ s.nodes.length) (hrt : rt ≤ s.nodes.length) :
    (s.buildHalves a b n r l rt).1.nodes.length = s.nodes.length + 3 ∧
    (eDagState (s.buildHalves a b n r l rt).1).length ≤
      (eDagState s).length + 400 * (s.nodes.length + a.size + b.size + n.size + r.size + 20) := by
  unfold DagState.buildHalves
  dsimp only
  constructor
  · simp only [DagState.push_length]
  · repeat rw [length_eDagState_push]
    simp only [DagState.push_length, DagState.push_index]
    set B := s.nodes.length + a.size + b.size + n.size + r.size + 20
    have h2s : (2 : ℕ).size = 2 := by decide
    have h1s : (1 : ℕ).size = 1 := by decide
    obtain ⟨hleft, hright, hnnr, hout, -⟩ := routing_sizes a b n r
    have ha2 := size_mul_le a 2
    have hb2 := size_mul_le b 2
    have hnr := size_mul_le n r
    have hin := size_add_le_max (a * 2 + n * r) (b * 2 + n * r)
    have hoff := size_add_le_max (a * 2 + n * r) (b * 2)
    have hcE : (eWireExpr (DagSort.collectExpr a b n r)).length ≤ 14 * (12 * B) := by
      refine (length_arithmeticWire_le (DagSort.collectExpr a b n r) (5 * B) ?_).trans ?_ <;>
        simp [DagSort.collectExpr, wireToFlat] <;> omega
    have hn1 := length_eAugNode_parallel_le (n * r) (n * r) l rt
    have hn2 := length_eAugNode_wire_le (a * 2 + n * r + (b * 2 + n * r))
      ((a + b) * 2 + (n + n) * r) (DagSort.collectExpr a b n r)
    have hn3 := length_eAugNode_comp_le ((n + n) * r) (s.nodes.length + 1) s.nodes.length
    omega

private theorem length_idWire_le : (eWireExpr WireExpr.idE).length ≤ 15 := by
  exact length_arithmeticWire_le WireExpr.idE 7 (by simp [wireToFlat])

private theorem length_buildChain_enc (s : DagState) (input a b n m r fst snd : ℕ)
    (hfst : fst ≤ s.nodes.length) (hsnd : snd ≤ s.nodes.length) :
    (s.buildChain input a b n m r fst snd).1.nodes.length = s.nodes.length + 5 ∧
    (eDagState (s.buildChain input a b n m r fst snd).1).length ≤
      (eDagState s).length + 200 *
        (s.nodes.length + input.size + a.size + b.size + n.size + m.size + r.size + 20) := by
  unfold DagState.buildChain
  dsimp only
  constructor
  · simp only [DagState.push_length]
  · repeat rw [length_eDagState_push]
    simp only [DagState.push_length, DagState.push_index]
    obtain ⟨-, hright, -, -, -, ha2, hout⟩ := routing_sizes a b m r
    have hidE := length_idWire_le
    have hnr := size_mul_le n r
    have hin := size_add_le_max (a * 2) (b * 2 + m * r)
    have hn1 := length_eAugNode_wire_le (a * 2) (a * 2) WireExpr.idE
    have hn2 := length_eAugNode_parallel_le (a * 2) (n * r) s.nodes.length snd
    have hn3 := length_eAugNode_comp_le input (s.nodes.length + 1) fst
    have hn4 := length_eAugNode_wire_le (a * 2 + (b * 2 + m * r)) ((a + b) * 2 + m * r) WireExpr.idE
    have hn5 := length_eAugNode_comp_le input (s.nodes.length + 1 + 1 + 1) (s.nodes.length + 1 + 1)
    omega

private theorem length_buildUnlayer_enc (s : DagState) (r n sw : ℕ)
    (hsw : sw ≤ s.nodes.length) :
    (s.buildUnlayer r n sw).1.nodes.length = s.nodes.length + 5 ∧
    (eDagState (s.buildUnlayer r n sw).1).length ≤
      (eDagState s).length + 800 * (s.nodes.length + r.size + n.size + 20) := by
  unfold DagState.buildUnlayer
  dsimp only
  constructor
  · simp only [DagState.push_length]
  · repeat rw [length_eDagState_push]
    simp only [DagState.push_length, DagState.push_index]
    set B := s.nodes.length + r.size + n.size + 20
    have h2s : (2 : ℕ).size = 2 := by decide
    have h1s : (1 : ℕ).size = 1 := by decide
    obtain ⟨hrr, h2r, h2rr, hn2, hnr, hnnr, hnrr, hn2rr, hleft, hright⟩ := layer_sizes n r
    have hugE : (eWireExpr (DagSort.unlayerGatherExpr n r)).length ≤ 22 * (12 * B) := by
      refine (length_arithmeticWire_le (DagSort.unlayerGatherExpr n r) (5 * B) ?_).trans ?_ <;>
        simp [DagSort.unlayerGatherExpr, wireToFlat] <;> omega
    have hscE : (eWireExpr (DagSort.scatterExpr n r)).length ≤ 10 * (12 * B) := by
      refine (length_arithmeticWire_le (DagSort.scatterExpr n r) (5 * B) ?_).trans ?_ <;>
        simp [DagSort.scatterExpr, wireToFlat] <;> omega
    have hn1 := length_eAugNode_wire_le (n * 2 + (n + n) * r) (n * (2 + (r + r)))
      (DagSort.unlayerGatherExpr n r)
    have hn2' := length_eAugNode_replicate_le (2 + (r + r)) n sw
    have hn3 := length_eAugNode_comp_le (n * 2 + (n + n) * r) (s.nodes.length + 1) s.nodes.length
    have hn4 := length_eAugNode_wire_le (n * (r + r)) ((n + n) * r) (DagSort.scatterExpr n r)
    have hn5 := length_eAugNode_comp_le (n * 2 + (n + n) * r) (s.nodes.length + 1 + 1 + 1)
      (s.nodes.length + 1 + 1)
    omega

private theorem length_eWireExpr_selectExpr_le (a t r α β : ℕ) :
    (eWireExpr (DagSort.selectExpr a t r α β)).length ≤
      24 * (a.size + t.size + r.size + α.size + β.size + 15) := by
  set B := a.size + t.size + r.size + α.size + β.size + 15
  have h1s : (1 : ℕ).size = 1 := by decide
  have h2s : (2 : ℕ).size = 2 := by decide
  have ha2 : (a * 2).size ≤ a.size + 2 := by have := size_mul_le a 2; omega
  have hα2 : (α * 2).size ≤ α.size + 2 := by have := size_mul_le α 2; omega
  have ht2 : (t * 2).size ≤ t.size + 2 := by have := size_mul_le t 2; omega
  have hβr : (β * r).size ≤ β.size + r.size := size_mul_le β r
  have hsum : (t * 2 + β * r).size ≤ B := by have := size_add_le_max (t * 2) (β * r); omega
  refine (length_arithmeticWire_le (DagSort.selectExpr a t r α β) (3 * B) ?_).trans ?_ <;>
    simp [DagSort.selectExpr, wireToFlat] <;> omega

private theorem length_buildUnhalves_enc (s : DagState) (a b n r l rt : ℕ)
    (hl : l ≤ s.nodes.length) (hrt : rt ≤ s.nodes.length) :
    (s.buildUnhalves a b n r l rt).1.nodes.length = s.nodes.length + 7 ∧
    (eDagState (s.buildUnhalves a b n r l rt).1).length ≤
      (eDagState s).length + 300 * (s.nodes.length + a.size + b.size + n.size + r.size + 20) := by
  unfold DagState.buildUnhalves
  dsimp only
  constructor
  · simp only [DagState.push_length]
  · repeat rw [length_eDagState_push]
    simp only [DagState.push_length, DagState.push_index]
    obtain ⟨hleft, hright, hnnr, hin, hab, -⟩ := routing_sizes a b n r
    have hidE := length_idWire_le
    have hnr := size_mul_le n r
    have hout := size_add_le_max (n * r) (n * r)
    have hs1 := length_eWireExpr_selectExpr_le a (a + b) r 0 0
    have hs2 := length_eWireExpr_selectExpr_le b (a + b) r a n
    have hn1 := length_eAugNode_wire_le ((a + b) * 2 + (n + n) * r) (a * 2 + n * r)
      (DagSort.selectExpr a (a + b) r 0 0)
    have hn2 := length_eAugNode_wire_le ((a + b) * 2 + (n + n) * r) (b * 2 + n * r)
      (DagSort.selectExpr b (a + b) r a n)
    have hn3 := length_eAugNode_comp_le ((a + b) * 2 + (n + n) * r) l s.nodes.length
    have hn4 := length_eAugNode_comp_le ((a + b) * 2 + (n + n) * r) rt (s.nodes.length + 1)
    have hn5 := length_eAugNode_append_le ((a + b) * 2 + (n + n) * r) (s.nodes.length + 1 + 1)
      (s.nodes.length + 1 + 1 + 1)
    have hn6 := length_eAugNode_wire_le (n * r + n * r) ((n + n) * r) WireExpr.idE
    have hn7 := length_eAugNode_comp_le ((a + b) * 2 + (n + n) * r)
      (s.nodes.length + 1 + 1 + 1 + 1 + 1) (s.nodes.length + 1 + 1 + 1 + 1)
    simp only [Nat.size_zero] at hs1
    omega

private theorem length_buildUnchain_enc (s : DagState) (a b n r fst snd : ℕ)
    (hfst : fst ≤ s.nodes.length) (hsnd : snd ≤ s.nodes.length) :
    (s.buildUnchain a b n r fst snd).1.nodes.length = s.nodes.length + 5 ∧
    (eDagState (s.buildUnchain a b n r fst snd).1).length ≤
      (eDagState s).length + 250 * (s.nodes.length + a.size + b.size + n.size + r.size + 20) := by
  unfold DagState.buildUnchain
  dsimp only
  constructor
  · simp only [DagState.push_length]
  · repeat rw [length_eDagState_push]
    simp only [DagState.push_length, DagState.push_index]
    obtain ⟨-, hright, -, -, hab, ha2, hin⟩ := routing_sizes a b n r
    have hidE := length_idWire_le
    have hs1 := length_eWireExpr_selectExpr_le b (a + b) r a 0
    have hn1 := length_eAugNode_wire_le ((a + b) * 2 + n * r) (a * 2) WireExpr.idE
    have hn2 := length_eAugNode_wire_le ((a + b) * 2 + n * r) (b * 2 + n * r)
      (DagSort.selectExpr b (a + b) r a 0)
    have hn3 := length_eAugNode_comp_le ((a + b) * 2 + n * r) snd (s.nodes.length + 1)
    have hn4 := length_eAugNode_append_le ((a + b) * 2 + n * r) s.nodes.length
      (s.nodes.length + 1 + 1)
    have hn5 := length_eAugNode_comp_le ((a + b) * 2 + n * r) fst (s.nodes.length + 1 + 1 + 1)
    simp only [Nat.size_zero] at hs1
    omega

section BuildersPolyTime

variable {γ : Type} {encIn : γ ↪ List Bool}

private theorem builderOutputs {α : Type} {enc : α ↪ List Bool}
    {build : γ → DagState × α}
    (run : ComputableInPolyTime build encIn (encProd eDagState enc)) :
    ComputableInPolyTime (fun x => (build x).1) encIn eDagState ∧
      ComputableInPolyTime (fun x => (build x).2) encIn enc :=
  ⟨fst' run, snd' run⟩

/-- The next builder needs both the extended state and the new node index. -/
private theorem pushNode {s : γ → DagState} {nd : γ → AugNode}
    (hs : ComputableInPolyTime s encIn eDagState)
    (hnd : ComputableInPolyTime nd encIn eAugNode) :
    ComputableInPolyTime (fun x => ((s x).push (nd x)).1) encIn eDagState ∧
      ComputableInPolyTime (fun x => ((s x).push (nd x)).2) encIn encUnary :=
  builderOutputs (dagState_push_polyTime hs hnd)

private theorem buildLayer_polyTime {s : γ → DagState} {r n cmp : γ → ℕ}
    (hs : ComputableInPolyTime s encIn eDagState)
    (hr : ComputableInPolyTime r encIn encNat)
    (hn : ComputableInPolyTime n encIn encNat)
    (hcmp : ComputableInPolyTime cmp encIn encUnary) :
    ComputableInPolyTime (fun x => (s x).buildLayer (r x) (n x) (cmp x))
      encIn (encProd eDagState encUnary) := by
  unfold DagState.buildLayer
  have h2n := binary_add' hn hn
  have h2r := binary_add' hr hr
  have hinp := binary_mul' h2n hr
  obtain ⟨hs1, hg⟩ := pushNode hs
    (augNode_wire_polyTime hinp (binary_mul' hn h2r) (gatherExpr_polyTime hn hr))
  obtain ⟨hs2, hrep⟩ := pushNode hs1 (augNode_replicate_polyTime h2r hn hcmp)
  obtain ⟨hs3, hinner⟩ := pushNode hs2 (augNode_comp_polyTime hinp hrep hg)
  obtain ⟨hs4, hw⟩ := pushNode hs3
    (augNode_wire_polyTime (binary_mul' hn (binary_add' (const 2) h2r))
      (binary_add' (binary_mul' hn (const 2)) hinp) (layerScatterExpr_polyTime hn hr))
  exact dagState_push_polyTime hs4 (augNode_comp_polyTime hinp hw hinner)

private theorem buildHalves_polyTime {s : γ → DagState} {a b n r l rt : γ → ℕ}
    (hs : ComputableInPolyTime s encIn eDagState)
    (ha : ComputableInPolyTime a encIn encNat)
    (hb : ComputableInPolyTime b encIn encNat)
    (hn : ComputableInPolyTime n encIn encNat)
    (hr : ComputableInPolyTime r encIn encNat)
    (hl : ComputableInPolyTime l encIn encUnary)
    (hrt : ComputableInPolyTime rt encIn encUnary) :
    ComputableInPolyTime (fun x => (s x).buildHalves (a x) (b x) (n x) (r x) (l x) (rt x))
      encIn (encProd eDagState encUnary) := by
  unfold DagState.buildHalves
  have hnr := binary_mul' hn hr
  obtain ⟨hs1, hpar⟩ := pushNode hs (augNode_parallel_polyTime hnr hnr hl hrt)
  obtain ⟨hs2, hw⟩ := pushNode hs1
    (augNode_wire_polyTime
      (binary_add' (binary_add' (binary_mul' ha (const 2)) hnr)
        (binary_add' (binary_mul' hb (const 2)) hnr))
      (binary_add' (binary_mul' (binary_add' ha hb) (const 2)) (binary_mul' (binary_add' hn hn) hr))
      (collectExpr_polyTime ha hb hn hr))
  exact dagState_push_polyTime hs2
    (augNode_comp_polyTime (binary_mul' (binary_add' hn hn) hr) hw hpar)

private theorem buildChain_polyTime {s : γ → DagState} {input a b n m r fstI sndI : γ → ℕ}
    (hs : ComputableInPolyTime s encIn eDagState)
    (hinp : ComputableInPolyTime input encIn encNat)
    (ha : ComputableInPolyTime a encIn encNat)
    (hb : ComputableInPolyTime b encIn encNat)
    (hn : ComputableInPolyTime n encIn encNat)
    (hm : ComputableInPolyTime m encIn encNat)
    (hr : ComputableInPolyTime r encIn encNat)
    (hfst : ComputableInPolyTime fstI encIn encUnary)
    (hsnd : ComputableInPolyTime sndI encIn encUnary) :
    ComputableInPolyTime
      (fun x => (s x).buildChain (input x) (a x) (b x) (n x) (m x) (r x) (fstI x) (sndI x))
      encIn (encProd eDagState encUnary) := by
  unfold DagState.buildChain
  have ha2 := binary_mul' ha (const 2)
  have hb2 := binary_mul' hb (const 2)
  obtain ⟨hs1, hidn⟩ := pushNode hs (augNode_wire_polyTime ha2 ha2 wireExpr_idE_polyTime)
  obtain ⟨hs2, hpar⟩ := pushNode hs1
    (augNode_parallel_polyTime ha2 (binary_mul' hn hr) hidn hsnd)
  obtain ⟨hs3, hinner⟩ := pushNode hs2 (augNode_comp_polyTime hinp hpar hfst)
  have hmr := binary_mul' hm hr
  obtain ⟨hs4, hw⟩ := pushNode hs3
    (augNode_wire_polyTime (binary_add' ha2 (binary_add' hb2 hmr))
      (binary_add' (binary_mul' (binary_add' ha hb) (const 2)) hmr) wireExpr_idE_polyTime)
  exact dagState_push_polyTime hs4 (augNode_comp_polyTime hinp hw hinner)

private def sortTraceAuxStep (par : ℕ × ℕ × ℕ)
    (st : ℕ × (DagState × ℕ × ℕ × ℕ × ℕ)) : ℕ × (DagState × ℕ × ℕ × ℕ × ℕ) :=
  let r := par.1
  let cmpT := par.2.1
  let cmpF := par.2.2
  let d := st.1
  let s := st.2.1
  let mT := st.2.2.1
  let mF := st.2.2.2.1
  let sT := st.2.2.2.2.1
  let sF := st.2.2.2.2.2
  let n := arity d
  let mt := mergeTraceSize d
  let stz := sortTraceSize d
  let (s, lT) := s.buildLayer r n cmpT
  let (s, lF) := s.buildLayer r n cmpF
  let (s, hmT) := s.buildHalves mt mt n r mT mT
  let (s, hmF) := s.buildHalves mt mt n r mF mF
  let (s, mT') := s.buildChain ((n + n) * r) n (mt + mt) (n + n) (n + n) r lT hmT
  let (s, mF') := s.buildChain ((n + n) * r) n (mt + mt) (n + n) (n + n) r lF hmF
  let (s, hs) := s.buildHalves stz stz n r sT sF
  let (s, sT') := s.buildChain ((n + n) * r) (stz + stz) (mergeTraceSize (d + 1))
    (n + n) (n + n) r hs mT'
  let (s, sF') := s.buildChain ((n + n) * r) (stz + stz) (mergeTraceSize (d + 1))
    (n + n) (n + n) r hs mF'
  (d + 1, (s, mT', mF', sT', sF'))

private theorem sortTraceAuxStep_iter (r cmpT cmpF : ℕ) (s : DagState) :
    ∀ d, (sortTraceAuxStep (r, cmpT, cmpF))^[d]
        (0, DagState.buildSortTraceAux r cmpT cmpF 0 s) =
      (d, DagState.buildSortTraceAux r cmpT cmpF d s)
  | 0 => rfl
  | d + 1 => by
    rw [Function.iterate_succ_apply', sortTraceAuxStep_iter r cmpT cmpF s d]
    dsimp only [DagState.buildSortTraceAux, sortTraceAuxStep]

private theorem buildSortTraceAux_polyTime {s : γ → DagState} {r cmpT cmpF d : γ → ℕ}
    (hs : ComputableInPolyTime s encIn eDagState)
    (hr : ComputableInPolyTime r encIn encNat)
    (hcT : ComputableInPolyTime cmpT encIn encUnary)
    (hcF : ComputableInPolyTime cmpF encIn encUnary)
    (hd : ComputableInPolyTime d encIn encUnary)
    (hcmpLe : ∀ x, cmpT x ≤ (s x).nodes.length ∧ cmpF x ≤ (s x).nodes.length) :
    ComputableInPolyTime
      (fun x => DagState.buildSortTraceAux (r x) (cmpT x) (cmpF x) (d x) (s x)) encIn
      (encProd eDagState (encProd encUnary (encProd encUnary (encProd encUnary encUnary)))) := by
  let encIdx4 := encProd encUnary (encProd encUnary (encProd encUnary encUnary))
  let encRes := encProd eDagState encIdx4
  let encPar := encProd encNat (encProd encUnary encUnary)
  let encSt := encProd encUnary encRes
  let encQ := encProd encPar encSt
  have hstep : ComputableInPolyTime
      (fun q : (ℕ × ℕ × ℕ) × (ℕ × (DagState × ℕ × ℕ × ℕ × ℕ)) => sortTraceAuxStep q.1 q.2)
      encQ encSt := by
    let encM1 := encProd encQ (encProd eDagState encIdx4)
    have hpart1 : ComputableInPolyTime
        (fun q : (ℕ × ℕ × ℕ) × (ℕ × (DagState × ℕ × ℕ × ℕ × ℕ)) =>
          let r := q.1.1; let cmpT := q.1.2.1; let cmpF := q.1.2.2
          let d := q.2.1
          let s := q.2.2.1; let mT := q.2.2.2.1; let mF := q.2.2.2.2.1
          let n := arity d; let mt := mergeTraceSize d
          let p1 := s.buildLayer r n cmpT
          let p2 := p1.1.buildLayer r n cmpF
          let p3 := p2.1.buildHalves mt mt n r mT mT
          let p4 := p3.1.buildHalves mt mt n r mF mF
          (q, (p4.1, p1.2, p2.2, p3.2, p4.2))) encQ encM1 := by
      poly_fields ⟨⟨hrP, hcTP, hcFP⟩, hdP, hsP, hmT, hmF, _⟩ from encProd encPar encSt
      have hn := arity_polyTime hdP
      have hmt := mergeTraceSize_polyTime hdP
      obtain ⟨hs1, hlT⟩ := builderOutputs <| buildLayer_polyTime hsP hrP hn hcTP
      obtain ⟨hs2, hlF⟩ := builderOutputs <| buildLayer_polyTime hs1 hrP hn hcFP
      obtain ⟨hs3, hhmT⟩ := builderOutputs <| buildHalves_polyTime hs2 hmt hmt hn hrP hmT hmT
      obtain ⟨hs4, hhmF⟩ := builderOutputs <| buildHalves_polyTime hs3 hmt hmt hn hrP hmF hmF
      exact id'.prod (hs4.prod (hlT.prod (hlF.prod (hhmT.prod hhmF))))
    let encM2 := encProd encQ (encProd eDagState (encProd encUnary (encProd encUnary encUnary)))
    have hpart2 : ComputableInPolyTime
        (fun p : ((ℕ × ℕ × ℕ) × (ℕ × (DagState × ℕ × ℕ × ℕ × ℕ))) ×
            (DagState × ℕ × ℕ × ℕ × ℕ) =>
          let q := p.1
          let r := q.1.1; let d := q.2.1
          let sT := q.2.2.2.2.2.1; let sF := q.2.2.2.2.2.2
          let s4 := p.2.1; let lT := p.2.2.1; let lF := p.2.2.2.1
          let hmT := p.2.2.2.2.1; let hmF := p.2.2.2.2.2
          let n := arity d; let mt := mergeTraceSize d; let stz := sortTraceSize d
          let p5 := s4.buildChain ((n + n) * r) n (mt + mt) (n + n) (n + n) r lT hmT
          let p6 := p5.1.buildChain ((n + n) * r) n (mt + mt) (n + n) (n + n) r lF hmF
          let p7 := p6.1.buildHalves stz stz n r sT sF
          (q, (p7.1, p5.2, p6.2, p7.2))) encM1 encM2 := by
      poly_fields ⟨hq, hs4, hlT, hlF, hhmT, hhmF⟩ from encM1
      poly_fields ⟨⟨hrP, _⟩, hdP, _, _, _, hsT, hsF⟩ := hq
      have hn := arity_polyTime hdP
      have hmt := mergeTraceSize_polyTime hdP
      have hstz := sortTraceSize_polyTime hdP
      have h2n := binary_add' hn hn
      have hinp := binary_mul' h2n hrP
      obtain ⟨hs5, hmT'⟩ := builderOutputs <|
        buildChain_polyTime hs4 hinp hn (binary_add' hmt hmt) h2n h2n hrP hlT hhmT
      obtain ⟨hs6, hmF'⟩ := builderOutputs <|
        buildChain_polyTime hs5 hinp hn (binary_add' hmt hmt) h2n h2n hrP hlF hhmF
      obtain ⟨hs7, hhs⟩ := builderOutputs <| buildHalves_polyTime hs6 hstz hstz hn hrP hsT hsF
      exact hq.prod (hs7.prod (hmT'.prod (hmF'.prod hhs)))
    have hpart3 : ComputableInPolyTime
        (fun p : ((ℕ × ℕ × ℕ) × (ℕ × (DagState × ℕ × ℕ × ℕ × ℕ))) ×
            (DagState × ℕ × ℕ × ℕ) =>
          let q := p.1
          let r := q.1.1; let d := q.2.1
          let s7 := p.2.1; let mT' := p.2.2.1; let mF' := p.2.2.2.1; let hs := p.2.2.2.2
          let n := arity d; let stz := sortTraceSize d
          let p8 := s7.buildChain ((n + n) * r) (stz + stz) (mergeTraceSize (d + 1))
            (n + n) (n + n) r hs mT'
          let p9 := p8.1.buildChain ((n + n) * r) (stz + stz) (mergeTraceSize (d + 1))
            (n + n) (n + n) r hs mF'
          (d + 1, (p9.1, mT', mF', p8.2, p9.2))) encM2 encSt := by
      poly_fields ⟨⟨⟨hrP, _⟩, hdP, _⟩, hs7, hmT', hmF', hhs⟩ from
        encProd encQ (encProd eDagState (encProd encUnary (encProd encUnary encUnary)))
      have hn := arity_polyTime hdP
      have hstz := sortTraceSize_polyTime hdP
      have hd1 := unary_add' hdP (const 1)
      have hmt1 := mergeTraceSize_polyTime hd1
      have h2n := binary_add' hn hn
      have hinp := binary_mul' h2n hrP
      obtain ⟨hs8, hsT'⟩ := builderOutputs <|
        buildChain_polyTime hs7 hinp (binary_add' hstz hstz) hmt1 h2n h2n hrP hhs hmT'
      obtain ⟨hs9, hsF'⟩ := builderOutputs <|
        buildChain_polyTime hs8 hinp (binary_add' hstz hstz) hmt1 h2n h2n hrP hhs hmF'
      exact hd1.prod (hs9.prod (hmT'.prod (hmF'.prod (hsT'.prod hsF'))))
    refine (hpart3.comp (hpart2.comp hpart1)).of_enc_eq fun q => ?_
    apply congrArg encSt
    rcases q with ⟨⟨r', cmpT', cmpF'⟩, ⟨d', ⟨s', mT, mF, sT, sF⟩⟩⟩
    dsimp only [Function.comp_apply, sortTraceAuxStep]
  have hinit0 : ComputableInPolyTime
      (fun x => DagState.buildSortTraceAux (r x) (cmpT x) (cmpF x) 0 (s x)) encIn encRes := by
    unfold DagState.buildSortTraceAux
    obtain ⟨hs0, hid⟩ := pushNode hs (augNode_wire_polyTime hr hr wireExpr_idE_polyTime)
    exact hs0.prod (hid.prod (hid.prod (hid.prod hid)))
  have hinit : ComputableInPolyTime
      (fun x => (0, DagState.buildSortTraceAux (r x) (cmpT x) (cmpF x) 0 (s x))) encIn encSt :=
    (const (encOut := encUnary) 0).prod hinit0
  have hiter := (iterateWith_spec (step := sortTraceAuxStep)
    (hr.prod (hcT.prod hcF)) hd hinit hstep
    (fun x k st =>
      let N0 := (s x).nodes.length + 1
      let B := N0 + 39 * (d x) + (r x).size + 50
      st.1 = k ∧ st.2.1.nodes.length = N0 + 39 * k ∧
      st.2.2.1 ≤ st.2.1.nodes.length ∧ st.2.2.2.1 ≤ st.2.1.nodes.length ∧
      st.2.2.2.2.1 ≤ st.2.1.nodes.length ∧ st.2.2.2.2.2 ≤ st.2.1.nodes.length ∧
      (eDagState st.2.1).length ≤
        (eDagState (DagState.buildSortTraceAux (r x) (cmpT x) (cmpF x) 0 (s x)).1).length +
          k * (40000 * B))
    (fun x => by
      refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, by simp⟩
      · simp only [DagState.buildSortTraceAux, DagState.push_length]
      all_goals
        simp only [DagState.buildSortTraceAux, DagState.push_length, DagState.push_index]
        exact Nat.le_succ _)
    (fun x k st hk hok => by
      obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hok
      dsimp only at h1 h2 h3 h4 h5 h6 h7 ⊢
      have hcLe := hcmpLe x
      dsimp only [sortTraceAuxStep]
      set s0 := st.2.1
      set n := arity st.1; set mt := mergeTraceSize st.1; set stz := sortTraceSize st.1
      set mt1 := mergeTraceSize (st.1 + 1)
      set B := (s x).nodes.length + 1 + 39 * d x + (r x).size + 50
      have hns : n.size ≤ d x + 1 := (size_arity_le st.1).trans (by omega)
      have hmts : mt.size ≤ 2 * d x + 2 := (size_mergeTraceSize_le st.1).trans (by omega)
      have hstzs : stz.size ≤ 3 * d x + 4 := (size_sortTraceSize_le st.1).trans (by omega)
      have hmt1s : mt1.size ≤ 2 * d x + 4 := (size_mergeTraceSize_le (st.1 + 1)).trans (by omega)
      have h2ns : (n + n).size ≤ d x + 2 := by have := size_add_le_max n n; omega
      have hinps : ((n + n) * r x).size ≤ d x + (r x).size + 2 := by
        have := size_mul_le (n + n) (r x); omega
      have h2mts : (mt + mt).size ≤ 2 * d x + 3 := by have := size_add_le_max mt mt; omega
      have h2stzs : (stz + stz).size ≤ 3 * d x + 5 := by have := size_add_le_max stz stz; omega
      have e1 := length_buildLayer_enc s0 (r x) n (cmpT x) (by omega)
      set s1 := (s0.buildLayer (r x) n (cmpT x)).1
      set lT := (s0.buildLayer (r x) n (cmpT x)).2
      have hlT : lT ≤ s1.nodes.length := by
        dsimp only [lT, s1, DagState.buildLayer]; simp [DagState.push_length, DagState.push_index]
      have e2 := length_buildLayer_enc s1 (r x) n (cmpF x) (by omega)
      set s2 := (s1.buildLayer (r x) n (cmpF x)).1
      set lF := (s1.buildLayer (r x) n (cmpF x)).2
      have hlF : lF ≤ s2.nodes.length := by
        dsimp only [lF, s2, DagState.buildLayer]; simp [DagState.push_length, DagState.push_index]
      have e3 := length_buildHalves_enc s2 mt mt n (r x) st.2.2.1 st.2.2.1 (by omega) (by omega)
      set s3 := (s2.buildHalves mt mt n (r x) st.2.2.1 st.2.2.1).1
      set hmT := (s2.buildHalves mt mt n (r x) st.2.2.1 st.2.2.1).2
      have hhmT : hmT ≤ s3.nodes.length := by
        dsimp only [hmT, s3, DagState.buildHalves]; simp [DagState.push_length, DagState.push_index]
      have e4 := length_buildHalves_enc s3 mt mt n (r x) st.2.2.2.1 st.2.2.2.1 (by omega) (by omega)
      set s4 := (s3.buildHalves mt mt n (r x) st.2.2.2.1 st.2.2.2.1).1
      set hmF := (s3.buildHalves mt mt n (r x) st.2.2.2.1 st.2.2.2.1).2
      have hhmF : hmF ≤ s4.nodes.length := by
        dsimp only [hmF, s4, DagState.buildHalves]; simp [DagState.push_length, DagState.push_index]
      have e5 := length_buildChain_enc s4 ((n + n) * r x) n (mt + mt) (n + n) (n + n) (r x) lT hmT
        (by omega) (by omega)
      set s5 := (s4.buildChain ((n + n) * r x) n (mt + mt) (n + n) (n + n) (r x) lT hmT).1
      set mT' := (s4.buildChain ((n + n) * r x) n (mt + mt) (n + n) (n + n) (r x) lT hmT).2
      have hmT' : mT' ≤ s5.nodes.length := by
        dsimp only [mT', s5, DagState.buildChain]; simp [DagState.push_length, DagState.push_index]
      have e6 := length_buildChain_enc s5 ((n + n) * r x) n (mt + mt) (n + n) (n + n) (r x) lF hmF
        (by omega) (by omega)
      set s6 := (s5.buildChain ((n + n) * r x) n (mt + mt) (n + n) (n + n) (r x) lF hmF).1
      set mF' := (s5.buildChain ((n + n) * r x) n (mt + mt) (n + n) (n + n) (r x) lF hmF).2
      have hmF' : mF' ≤ s6.nodes.length := by
        dsimp only [mF', s6, DagState.buildChain]; simp [DagState.push_length, DagState.push_index]
      have e7 := length_buildHalves_enc s6 stz stz n (r x) st.2.2.2.2.1 st.2.2.2.2.2
        (by omega) (by omega)
      set s7 := (s6.buildHalves stz stz n (r x) st.2.2.2.2.1 st.2.2.2.2.2).1
      set hsn := (s6.buildHalves stz stz n (r x) st.2.2.2.2.1 st.2.2.2.2.2).2
      have hhsn : hsn ≤ s7.nodes.length := by
        dsimp only [hsn, s7, DagState.buildHalves]; simp [DagState.push_length, DagState.push_index]
      have e8 := length_buildChain_enc s7 ((n + n) * r x) (stz + stz) mt1 (n + n) (n + n) (r x)
        hsn mT' (by omega) (by omega)
      set s8 := (s7.buildChain ((n + n) * r x) (stz + stz) mt1 (n + n) (n + n) (r x) hsn mT').1
      set sT' := (s7.buildChain ((n + n) * r x) (stz + stz) mt1 (n + n) (n + n) (r x) hsn mT').2
      have hsT' : sT' ≤ s8.nodes.length := by
        dsimp only [sT', s8, DagState.buildChain]; simp [DagState.push_length, DagState.push_index]
      have e9 := length_buildChain_enc s8 ((n + n) * r x) (stz + stz) mt1 (n + n) (n + n) (r x)
        hsn mF' (by omega) (by omega)
      set s9 := (s8.buildChain ((n + n) * r x) (stz + stz) mt1 (n + n) (n + n) (r x) hsn mF').1
      set sF' := (s8.buildChain ((n + n) * r x) (stz + stz) mt1 (n + n) (n + n) (r x) hsn mF').2
      have hsF' : sF' ≤ s9.nodes.length := by
        dsimp only [sF', s9, DagState.buildChain]; simp [DagState.push_length, DagState.push_index]
      refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, ?_⟩
      have hmul : (k + 1) * (40000 * B) = k * (40000 * B) + 40000 * B := by ring
      omega)
    (size := fun x =>
      let N := (eDagState (s x)).length + 1 + 39 * d x
      let B := N + (encNat (r x)).length + 50
      2 * d x + 2 *
        ((eDagState (DagState.buildSortTraceAux (r x) (cmpT x) (cmpF x) 0 (s x)).1).length
          + d x * (40000 * B)) + 16 * N + 20)
    (by
      have hdPB := hd.polyBounded
      have hN := (hs.polyBounded_length.add (PolyBounded.const 1)).add
        ((PolyBounded.const 39).mul hdPB)
      have hB := (hN.add hr.polyBounded_length).add (PolyBounded.const 50)
      have hinit1 := ((fst eDagState encIdx4).comp hinit0).polyBounded_length
      exact (((((PolyBounded.const 2).mul hdPB).add ((PolyBounded.const 2).mul
        (hinit1.add (hdPB.mul ((PolyBounded.const 40000).mul hB))))).add
        ((PolyBounded.const 16).mul hN)).add (PolyBounded.const 20)))
    (fun x k st hk hok => by
      obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hok
      dsimp only at h1 h2 h3 h4 h5 h6 h7 ⊢
      have hlen : (s x).nodes.length ≤ (eDagState (s x)).length :=
        list_length_le_encList eAugNode (s x).nodes
      have hmul : k * (40000 * ((s x).nodes.length + 1 + 39 * d x + (r x).size + 50)) ≤
          d x * (40000 *
            ((eDagState (s x)).length + 1 + 39 * d x + (encNat (r x)).length + 50)) := by
        rw [length_encNat_eq_size]
        exact Nat.mul_le_mul hk (Nat.mul_le_mul_left 40000 (by omega))
      enc_len [encSt, encRes, encIdx4])).1
  have hres := (snd encUnary encRes).comp hiter
  refine hres.of_enc_eq fun x => ?_
  congr 1
  simp only [Function.comp_apply, sortTraceAuxStep_iter]

private theorem buildSortTrace_polyTime {s : γ → DagState} {k r : γ → ℕ}
    {key : (x : γ) → Fin (k x) → Fin (r x)} {d : γ → ℕ}
    (hs : ComputableInPolyTime s encIn eDagState)
    (hr : ComputableInPolyTime r encIn encNat)
    (hcT : ComputableInPolyTime (fun x => (comparator (key x) true).code) encIn encCode)
    (hcF : ComputableInPolyTime (fun x => (comparator (key x) false).code) encIn encCode)
    (hd : ComputableInPolyTime d encIn encUnary) :
    ComputableInPolyTime (fun x => (s x).buildSortTrace (key x) (d x))
      encIn (encProd eDagState encUnary) := by
  unfold DagState.buildSortTrace
  have h2r := binary_add' hr hr
  obtain ⟨hs1, hcmpT⟩ := pushNode hs (augNode_leaf_polyTime h2r hcT)
  obtain ⟨hs2, hcmpF⟩ := pushNode hs1 (augNode_leaf_polyTime h2r hcF)
  have haux := buildSortTraceAux_polyTime hs2 hr hcmpT hcmpF hd (fun x => by
    simp [DagState.push_length, DagState.push_index]; omega)
  exact ((fst _ _).comp haux).prod
    ((fst _ _).comp ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp haux))))

private theorem buildBitonicSort_polyTime {s : γ → DagState} {k r : γ → ℕ}
    {key : (x : γ) → Fin (k x) → Fin (r x)} {d : γ → ℕ}
    (hs : ComputableInPolyTime s encIn eDagState)
    (hr : ComputableInPolyTime r encIn encNat)
    (hcT : ComputableInPolyTime (fun x => (comparator (key x) true).code) encIn encCode)
    (hcF : ComputableInPolyTime (fun x => (comparator (key x) false).code) encIn encCode)
    (hd : ComputableInPolyTime d encIn encUnary) :
    ComputableInPolyTime (fun x => (s x).buildBitonicSort (key x) (d x))
      encIn (encProd eDagState encUnary) := by
  unfold DagState.buildBitonicSort
  obtain ⟨hs1, hst⟩ := builderOutputs <| buildSortTrace_polyTime hs hr hcT hcF hd
  have hst2 := binary_mul' (sortTraceSize_polyTime hd) (const 2)
  have har := binary_mul' (arity_polyTime hd) hr
  obtain ⟨hs2, hw⟩ := pushNode hs1
    (augNode_wire_polyTime (binary_add' hst2 har) har (wireExpr_shiftE_polyTime hst2))
  exact dagState_push_polyTime hs2 (augNode_comp_polyTime har hw hst)

private theorem buildUnlayer_polyTime {s : γ → DagState} {r n sw : γ → ℕ}
    (hs : ComputableInPolyTime s encIn eDagState)
    (hr : ComputableInPolyTime r encIn encNat)
    (hn : ComputableInPolyTime n encIn encNat)
    (hsw : ComputableInPolyTime sw encIn encUnary) :
    ComputableInPolyTime (fun x => (s x).buildUnlayer (r x) (n x) (sw x))
      encIn (encProd eDagState encUnary) := by
  unfold DagState.buildUnlayer
  have h2r := binary_add' hr hr
  have h2rr := binary_add' (const 2) h2r
  have hnnr := binary_mul' (binary_add' hn hn) hr
  have hinp := binary_add' (binary_mul' hn (const 2)) hnnr
  obtain ⟨hs1, hg⟩ := pushNode hs
    (augNode_wire_polyTime hinp (binary_mul' hn h2rr) (unlayerGatherExpr_polyTime hn hr))
  obtain ⟨hs2, hrep⟩ := pushNode hs1 (augNode_replicate_polyTime h2rr hn hsw)
  obtain ⟨hs3, hinner⟩ := pushNode hs2 (augNode_comp_polyTime hinp hrep hg)
  obtain ⟨hs4, hw⟩ := pushNode hs3
    (augNode_wire_polyTime (binary_mul' hn h2r) hnnr (scatterExpr_polyTime hn hr))
  exact dagState_push_polyTime hs4 (augNode_comp_polyTime hinp hw hinner)

private theorem buildUnhalves_polyTime {s : γ → DagState} {a b n r l rt : γ → ℕ}
    (hs : ComputableInPolyTime s encIn eDagState)
    (ha : ComputableInPolyTime a encIn encNat)
    (hb : ComputableInPolyTime b encIn encNat)
    (hn : ComputableInPolyTime n encIn encNat)
    (hr : ComputableInPolyTime r encIn encNat)
    (hl : ComputableInPolyTime l encIn encUnary)
    (hrt : ComputableInPolyTime rt encIn encUnary) :
    ComputableInPolyTime (fun x => (s x).buildUnhalves (a x) (b x) (n x) (r x) (l x) (rt x))
      encIn (encProd eDagState encUnary) := by
  unfold DagState.buildUnhalves
  have hab := binary_add' ha hb
  have hnr := binary_mul' hn hr
  have hnnr := binary_mul' (binary_add' hn hn) hr
  have hinp := binary_add' (binary_mul' hab (const 2)) hnnr
  obtain ⟨hs1, hsl⟩ := pushNode hs
    (augNode_wire_polyTime hinp (binary_add' (binary_mul' ha (const 2)) hnr)
      (selectExpr_polyTime ha hab hr (const 0) (const 0)))
  obtain ⟨hs2, hsr⟩ := pushNode hs1
    (augNode_wire_polyTime hinp (binary_add' (binary_mul' hb (const 2)) hnr)
      (selectExpr_polyTime hb hab hr ha hn))
  obtain ⟨hs3, hlc⟩ := pushNode hs2 (augNode_comp_polyTime hinp hl hsl)
  obtain ⟨hs4, hrc⟩ := pushNode hs3 (augNode_comp_polyTime hinp hrt hsr)
  obtain ⟨hs5, happ⟩ := pushNode hs4 (augNode_append_polyTime hinp hlc hrc)
  obtain ⟨hs6, hw⟩ := pushNode hs5
    (augNode_wire_polyTime (binary_add' hnr hnr) hnnr wireExpr_idE_polyTime)
  exact dagState_push_polyTime hs6 (augNode_comp_polyTime hinp hw happ)

private theorem buildUnchain_polyTime {s : γ → DagState} {a b n r fstI sndI : γ → ℕ}
    (hs : ComputableInPolyTime s encIn eDagState)
    (ha : ComputableInPolyTime a encIn encNat)
    (hb : ComputableInPolyTime b encIn encNat)
    (hn : ComputableInPolyTime n encIn encNat)
    (hr : ComputableInPolyTime r encIn encNat)
    (hfst : ComputableInPolyTime fstI encIn encUnary)
    (hsnd : ComputableInPolyTime sndI encIn encUnary) :
    ComputableInPolyTime
      (fun x => (s x).buildUnchain (a x) (b x) (n x) (r x) (fstI x) (sndI x))
      encIn (encProd eDagState encUnary) := by
  unfold DagState.buildUnchain
  have hab := binary_add' ha hb
  have hnr := binary_mul' hn hr
  have hinp := binary_add' (binary_mul' hab (const 2)) hnr
  obtain ⟨hs1, hw⟩ := pushNode hs
    (augNode_wire_polyTime hinp (binary_mul' ha (const 2)) wireExpr_idE_polyTime)
  obtain ⟨hs2, hsel⟩ := pushNode hs1
    (augNode_wire_polyTime hinp (binary_add' (binary_mul' hb (const 2)) hnr)
      (selectExpr_polyTime hb hab hr ha (const 0)))
  obtain ⟨hs3, hsc⟩ := pushNode hs2 (augNode_comp_polyTime hinp hsnd hsel)
  obtain ⟨hs4, happ⟩ := pushNode hs3 (augNode_append_polyTime hinp hw hsc)
  exact dagState_push_polyTime hs4 (augNode_comp_polyTime hinp hfst happ)

private def unsortAuxStep (par : ℕ × ℕ) (st : ℕ × (DagState × ℕ × ℕ)) :
    ℕ × (DagState × ℕ × ℕ) :=
  let r := par.1
  let sw := par.2
  let d := st.1
  let s := st.2.1
  let um := st.2.2.1
  let us := st.2.2.2
  let n := arity d
  let mt := mergeTraceSize d
  let stz := sortTraceSize d
  let (s, ul) := s.buildUnlayer r n sw
  let (s, uhm) := s.buildUnhalves mt mt n r um um
  let (s, um') := s.buildUnchain n (mt + mt) (n + n) r ul uhm
  let (s, uhs) := s.buildUnhalves stz stz n r us us
  let (s, us') := s.buildUnchain (stz + stz) (mergeTraceSize (d + 1)) (n + n) r uhs um'
  (d + 1, (s, um', us'))

private theorem unsortAuxStep_iter (r sw : ℕ) (s : DagState) :
    ∀ d, (unsortAuxStep (r, sw))^[d] (0, DagState.buildUnsortAux r sw 0 s) =
      (d, DagState.buildUnsortAux r sw d s)
  | 0 => rfl
  | d + 1 => by
    rw [Function.iterate_succ_apply', unsortAuxStep_iter r sw s d]
    dsimp only [DagState.buildUnsortAux, unsortAuxStep]

private theorem buildUnsortAux_polyTime {s : γ → DagState} {r sw d : γ → ℕ}
    (hs : ComputableInPolyTime s encIn eDagState)
    (hr : ComputableInPolyTime r encIn encNat)
    (hsw : ComputableInPolyTime sw encIn encUnary)
    (hd : ComputableInPolyTime d encIn encUnary)
    (hswLe : ∀ x, sw x ≤ (s x).nodes.length) :
    ComputableInPolyTime (fun x => DagState.buildUnsortAux (r x) (sw x) (d x) (s x))
      encIn (encProd eDagState (encProd encUnary encUnary)) := by
  let encRes := encProd eDagState (encProd encUnary encUnary)
  let encPar := encProd encNat encUnary
  let encSt := encProd encUnary encRes
  let encQ := encProd encPar encSt
  have hstep : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × (ℕ × (DagState × ℕ × ℕ)) => unsortAuxStep q.1 q.2)
      encQ encSt := by
    let encM := encProd encQ (encProd eDagState (encProd encUnary encUnary))
    have hpart1 : ComputableInPolyTime
        (fun q : (ℕ × ℕ) × (ℕ × (DagState × ℕ × ℕ)) =>
          let r := q.1.1; let sw := q.1.2; let d := q.2.1
          let s := q.2.2.1; let um := q.2.2.2.1
          let n := arity d; let mt := mergeTraceSize d
          let p1 := s.buildUnlayer r n sw
          let p2 := p1.1.buildUnhalves mt mt n r um um
          (q, (p2.1, p1.2, p2.2))) encQ encM := by
      poly_fields ⟨⟨hrP, hswP⟩, hdP, hsP, hum, _⟩ from encProd encPar encSt
      have hn := arity_polyTime hdP
      have hmt := mergeTraceSize_polyTime hdP
      obtain ⟨hs1, hul⟩ := builderOutputs <| buildUnlayer_polyTime hsP hrP hn hswP
      obtain ⟨hs2, huhm⟩ := builderOutputs <| buildUnhalves_polyTime hs1 hmt hmt hn hrP hum hum
      exact id'.prod (hs2.prod (hul.prod huhm))
    have hpart2 : ComputableInPolyTime
        (fun p : ((ℕ × ℕ) × (ℕ × (DagState × ℕ × ℕ))) × (DagState × ℕ × ℕ) =>
          let q := p.1; let r := q.1.1; let d := q.2.1; let us := q.2.2.2.2
          let s2 := p.2.1; let ul := p.2.2.1; let uhm := p.2.2.2
          let n := arity d; let mt := mergeTraceSize d; let stz := sortTraceSize d
          let p3 := s2.buildUnchain n (mt + mt) (n + n) r ul uhm
          let p4 := p3.1.buildUnhalves stz stz n r us us
          let p5 := p4.1.buildUnchain (stz + stz) (mergeTraceSize (d + 1)) (n + n) r p4.2 p3.2
          (d + 1, (p5.1, p3.2, p5.2))) encM encSt := by
      poly_fields ⟨⟨⟨hrP, _⟩, hdP, _, _, hus⟩, hs2, hul, huhm⟩ from
        encProd encQ (encProd eDagState (encProd encUnary encUnary))
      have hn := arity_polyTime hdP
      have hmt := mergeTraceSize_polyTime hdP
      have hstz := sortTraceSize_polyTime hdP
      have hd1 := unary_add' hdP (const 1)
      have hmt1 := mergeTraceSize_polyTime hd1
      have h2n := binary_add' hn hn
      obtain ⟨hs3, hum'⟩ := builderOutputs <|
        buildUnchain_polyTime hs2 hn (binary_add' hmt hmt) h2n hrP hul huhm
      obtain ⟨hs4, huhs⟩ := builderOutputs <| buildUnhalves_polyTime hs3 hstz hstz hn hrP hus hus
      obtain ⟨hs5, hus'⟩ := builderOutputs <|
        buildUnchain_polyTime hs4 (binary_add' hstz hstz) hmt1 h2n hrP huhs hum'
      exact hd1.prod (hs5.prod (hum'.prod hus'))
    refine (hpart2.comp hpart1).of_enc_eq fun q => ?_
    apply congrArg encSt
    rcases q with ⟨⟨r', sw'⟩, ⟨d', ⟨s', um, us⟩⟩⟩
    dsimp only [Function.comp_apply, unsortAuxStep]
  have hinit0 : ComputableInPolyTime
      (fun x => DagState.buildUnsortAux (r x) (sw x) 0 (s x)) encIn encRes := by
    unfold DagState.buildUnsortAux
    obtain ⟨hs0, hid⟩ := pushNode hs (augNode_wire_polyTime hr hr wireExpr_idE_polyTime)
    exact hs0.prod (hid.prod hid)
  have hinit : ComputableInPolyTime
      (fun x => (0, DagState.buildUnsortAux (r x) (sw x) 0 (s x))) encIn encSt :=
    (const (encOut := encUnary) 0).prod hinit0
  have hiter := (iterateWith_spec (step := unsortAuxStep) (hr.prod hsw) hd hinit hstep
    (fun x k st =>
      let N0 := (s x).nodes.length + 1
      let B := N0 + 29 * d x + (r x).size + 50
      st.1 = k ∧ st.2.1.nodes.length = N0 + 29 * k ∧
      st.2.2.1 ≤ st.2.1.nodes.length ∧ st.2.2.2 ≤ st.2.1.nodes.length ∧
      (eDagState st.2.1).length ≤
        (eDagState (DagState.buildUnsortAux (r x) (sw x) 0 (s x)).1).length + k * (25000 * B))
    (fun x => by
      refine ⟨rfl, ?_, ?_, ?_, by simp⟩
      · simp only [DagState.buildUnsortAux, DagState.push_length]
      all_goals
        simp only [DagState.buildUnsortAux, DagState.push_length, DagState.push_index]
        exact Nat.le_succ _)
    (fun x k st hk hok => by
      obtain ⟨h1, h2, h3, h4, h5⟩ := hok
      dsimp only at h1 h2 h3 h4 h5 ⊢
      have hswL := hswLe x
      dsimp only [unsortAuxStep]
      set s0 := st.2.1
      set n := arity st.1; set mt := mergeTraceSize st.1; set stz := sortTraceSize st.1
      set mt1 := mergeTraceSize (st.1 + 1)
      set B := (s x).nodes.length + 1 + 29 * d x + (r x).size + 50
      have hns : n.size ≤ d x + 1 := (size_arity_le st.1).trans (by omega)
      have hmts : mt.size ≤ 2 * d x + 2 := (size_mergeTraceSize_le st.1).trans (by omega)
      have hstzs : stz.size ≤ 3 * d x + 4 := (size_sortTraceSize_le st.1).trans (by omega)
      have hmt1s : mt1.size ≤ 2 * d x + 4 := (size_mergeTraceSize_le (st.1 + 1)).trans (by omega)
      have h2ns : (n + n).size ≤ d x + 2 := by have := size_add_le_max n n; omega
      have h2mts : (mt + mt).size ≤ 2 * d x + 3 := by have := size_add_le_max mt mt; omega
      have h2stzs : (stz + stz).size ≤ 3 * d x + 5 := by have := size_add_le_max stz stz; omega
      have e1 := length_buildUnlayer_enc s0 (r x) n (sw x) (by omega)
      set s1 := (s0.buildUnlayer (r x) n (sw x)).1
      set ul := (s0.buildUnlayer (r x) n (sw x)).2
      have hul : ul ≤ s1.nodes.length := by
        dsimp only [ul, s1, DagState.buildUnlayer]; simp [DagState.push_length, DagState.push_index]
      have e2 := length_buildUnhalves_enc s1 mt mt n (r x) st.2.2.1 st.2.2.1 (by omega) (by omega)
      set s2 := (s1.buildUnhalves mt mt n (r x) st.2.2.1 st.2.2.1).1
      set uhm := (s1.buildUnhalves mt mt n (r x) st.2.2.1 st.2.2.1).2
      have huhm : uhm ≤ s2.nodes.length := by
        dsimp only [uhm, s2, DagState.buildUnhalves]
        simp [DagState.push_length, DagState.push_index]
      have e3 := length_buildUnchain_enc s2 n (mt + mt) (n + n) (r x) ul uhm (by omega) (by omega)
      set s3 := (s2.buildUnchain n (mt + mt) (n + n) (r x) ul uhm).1
      set um' := (s2.buildUnchain n (mt + mt) (n + n) (r x) ul uhm).2
      have hum' : um' ≤ s3.nodes.length := by
        dsimp only [um', s3, DagState.buildUnchain]
        simp [DagState.push_length, DagState.push_index]
      have e4 := length_buildUnhalves_enc s3 stz stz n (r x) st.2.2.2 st.2.2.2 (by omega) (by omega)
      set s4 := (s3.buildUnhalves stz stz n (r x) st.2.2.2 st.2.2.2).1
      set uhs := (s3.buildUnhalves stz stz n (r x) st.2.2.2 st.2.2.2).2
      have huhs : uhs ≤ s4.nodes.length := by
        dsimp only [uhs, s4, DagState.buildUnhalves]
        simp [DagState.push_length, DagState.push_index]
      have e5 := length_buildUnchain_enc s4 (stz + stz) mt1 (n + n) (r x) uhs um'
        (by omega) (by omega)
      set s5 := (s4.buildUnchain (stz + stz) mt1 (n + n) (r x) uhs um').1
      set us' := (s4.buildUnchain (stz + stz) mt1 (n + n) (r x) uhs um').2
      have hus' : us' ≤ s5.nodes.length := by
        dsimp only [us', s5, DagState.buildUnchain]
        simp [DagState.push_length, DagState.push_index]
      refine ⟨by omega, by omega, by omega, by omega, ?_⟩
      have hmul : (k + 1) * (25000 * B) = k * (25000 * B) + 25000 * B := by ring
      omega)
    (size := fun x =>
      let N := (eDagState (s x)).length + 1 + 29 * d x
      let B := N + (encNat (r x)).length + 50
      2 * d x + 2 * ((eDagState (DagState.buildUnsortAux (r x) (sw x) 0 (s x)).1).length +
        d x * (25000 * B)) + 6 * N + 20)
    (by
      have hdPB := hd.polyBounded
      have hN := (hs.polyBounded_length.add (PolyBounded.const 1)).add
        ((PolyBounded.const 29).mul hdPB)
      have hB := (hN.add hr.polyBounded_length).add (PolyBounded.const 50)
      have hinit1 := ((fst eDagState (encProd encUnary encUnary)).comp hinit0).polyBounded_length
      exact (((((PolyBounded.const 2).mul hdPB).add ((PolyBounded.const 2).mul
        (hinit1.add (hdPB.mul ((PolyBounded.const 25000).mul hB))))).add
        ((PolyBounded.const 6).mul hN)).add (PolyBounded.const 20)))
    (fun x k st hk hok => by
      obtain ⟨h1, h2, h3, h4, h5⟩ := hok
      dsimp only at h1 h2 h3 h4 h5 ⊢
      have hlen : (s x).nodes.length ≤ (eDagState (s x)).length :=
        list_length_le_encList eAugNode (s x).nodes
      have hmul : k * (25000 * ((s x).nodes.length + 1 + 29 * d x + (r x).size + 50)) ≤
          d x * (25000 *
            ((eDagState (s x)).length + 1 + 29 * d x + (encNat (r x)).length + 50)) := by
        rw [length_encNat_eq_size]
        exact Nat.mul_le_mul hk (Nat.mul_le_mul_left 25000 (by omega))
      enc_len [encSt, encRes])).1
  have hres := (snd encUnary encRes).comp hiter
  refine hres.of_enc_eq fun x => ?_
  congr 1
  simp only [Function.comp_apply, unsortAuxStep_iter]

private theorem buildUnsort_polyTime {s : γ → DagState} {width d : γ → ℕ}
    (hs : ComputableInPolyTime s encIn eDagState)
    (hw : ComputableInPolyTime width encIn encUnary)
    (hd : ComputableInPolyTime d encIn encUnary) :
    ComputableInPolyTime (fun x => (s x).buildUnsort (width x) (d x))
      encIn (encProd eDagState encUnary) := by
  unfold DagState.buildUnsort
  have hwB := unary_to_binary.comp hw
  obtain ⟨hs1, hsw⟩ := pushNode hs
    (augNode_leaf_polyTime (binary_add' (const 2) (binary_add' hwB hwB))
      (switch_code_polyTime hw))
  have haux := buildUnsortAux_polyTime hs1 hwB hsw hd (fun x => by
    simp [DagState.push_length, DagState.push_index])
  exact ((fst _ _).comp haux).prod ((snd _ _).comp ((snd _ _).comp haux))

private theorem buildBroadcast_polyTime {s : γ → DagState} {count k width : γ → ℕ}
    (hs : ComputableInPolyTime s encIn eDagState)
    (hc : ComputableInPolyTime count encIn encNat)
    (hk : ComputableInPolyTime k encIn encUnary)
    (hw : ComputableInPolyTime width encIn encUnary) :
    ComputableInPolyTime (fun x => (s x).buildBroadcast (count x) (k x) (width x))
      encIn (encProd eDagState encUnary) := by
  unfold DagState.buildBroadcast
  have hkB := unary_to_binary.comp hk
  have hwB := unary_to_binary.comp hw
  have hR := binary_add' (binary_add' hkB (const 1)) hwB
  have hinp := binary_mul' hc hR
  have hwc := binary_mul' hwB hc
  have h2c := binary_add' hc hc
  obtain ⟨hs1, hsrcs⟩ := pushNode hs
    (augNode_pi_polyTime hinp hwc (augFamily_broadcastSources_polyTime hc hk hw))
  obtain ⟨hs2, hlnks⟩ := pushNode hs1
    (augNode_pi_polyTime hinp hc (augFamily_broadcastLinks_polyTime hc hk hw))
  obtain ⟨hs3, happ1⟩ := pushNode hs2 (augNode_append_polyTime hinp hsrcs hlnks)
  obtain ⟨hs4, hprop⟩ := pushNode hs3 (augNode_propagate_polyTime hc)
  obtain ⟨hs5, hrep⟩ := pushNode hs4 (augNode_replicate_polyTime h2c hwB hprop)
  obtain ⟨hs6, hscw⟩ := pushNode hs5
    (augNode_wire_polyTime (binary_add' hwc hc) (binary_mul' hwB h2c)
      (scansWireExpr_polyTime hc hw))
  obtain ⟨hs7, hscans⟩ := pushNode hs6 (augNode_comp_polyTime (binary_add' hwc hc) hrep hscw)
  obtain ⟨hs8, hvals⟩ := pushNode hs7 (augNode_comp_polyTime hinp hscans happ1)
  obtain ⟨hs9, hidn⟩ := pushNode hs8 (augNode_wire_polyTime hinp hinp wireExpr_idE_polyTime)
  obtain ⟨hs10, happ2⟩ := pushNode hs9 (augNode_append_polyTime hinp hidn hvals)
  obtain ⟨hs11, houtw⟩ := pushNode hs10
    (augNode_wire_polyTime (binary_add' hinp hwc) hinp
      (broadcastOutputExpr_polyTime hc (binary_add' hkB (const 1)) hwB))
  exact dagState_push_polyTime hs11 (augNode_comp_polyTime hinp houtw happ2)

private theorem buildRouteValues_polyTime {s : γ → DagState} {k d width : γ → ℕ}
    (hs : ComputableInPolyTime s encIn eDagState)
    (hk : ComputableInPolyTime k encIn encUnary)
    (hd : ComputableInPolyTime d encIn encUnary)
    (hw : ComputableInPolyTime width encIn encUnary) :
    ComputableInPolyTime (fun x => (s x).buildRouteValues (k x) (d x) (width x))
      encIn (encProd eDagState encUnary) := by
  let encMid := encProd encIn (encProd eDagState (encProd encUnary encUnary))
  have hpart1 : ComputableInPolyTime
      (fun x =>
        let h := k x + 1; let n := arity (d x)
        let key := routeValuesCircuit.matchingSelector
          (Fin.castSucc : Fin (k x) → Fin h) (Fin.last (k x)) (width x)
        let p1 := (s x).buildSortTrace key (d x)
        let p2 := p1.1.buildBroadcast n (k x) (width x)
        let p3 := p2.1.push (.wire (n * (h + width x)) (n * width x)
          (answerWiringExpr h (width x)))
        let p4 := p3.1.push (.comp (n * (h + width x)) p3.2 p2.2)
        (x, (p4.1, p1.2, p4.2))) encIn encMid := by
    have hhU := unary_add' hk (const 1)
    have hh := unary_to_binary.comp hhU
    have hwB := unary_to_binary.comp hw
    have hhw := binary_add' hh hwB
    have hn := arity_polyTime hd
    have hnhw := binary_mul' hn hhw
    obtain ⟨hs1, hst⟩ := builderOutputs <| buildSortTrace_polyTime hs hhw
      (comparator_matching_code_polyTime true hk hw)
      (comparator_matching_code_polyTime false hk hw) hd
    obtain ⟨hs2, hbc⟩ := builderOutputs <| buildBroadcast_polyTime hs1 hn hk hw
    obtain ⟨hs3, haw⟩ := pushNode hs2
      (augNode_wire_polyTime hnhw (binary_mul' hn hwB) (answerWiringExpr_polyTime hh hwB))
    obtain ⟨hs4, hans⟩ := pushNode hs3 (augNode_comp_polyTime hnhw haw hbc)
    exact id'.prod (hs4.prod (hst.prod hans))
  have hpart2 : ComputableInPolyTime
      (fun q : γ × (DagState × ℕ × ℕ) =>
        let x := q.1; let s4 := q.2.1; let srt := q.2.2.1; let ans := q.2.2.2
        let h := k x + 1; let n := arity (d x); let tr := sortTraceSize (d x) * 2
        let p5 := s4.push (.wire tr tr WireExpr.idE)
        let p6 := p5.1.push (.parallel tr (n * (h + width x)) p5.2 ans)
        let p7 := p6.1.push (.comp (n * (h + width x)) p6.2 srt)
        let p8 := p7.1.buildUnsort (width x) (d x)
        p8.1.push (.comp (n * (h + width x)) p8.2 p7.2)) encMid (encProd eDagState encUnary) := by
    poly_fields ⟨hx, hs4, hst, hans⟩ from
      encProd encIn (encProd eDagState (encProd encUnary encUnary))
    have hk' := hk.comp hx; have hd' := hd.comp hx; have hw' := hw.comp hx
    have hh := unary_to_binary.comp (unary_add' hk' (const 1))
    have hwB := unary_to_binary.comp hw'
    have hn := arity_polyTime hd'
    have htr := binary_mul' (sortTraceSize_polyTime hd') (const 2)
    have hnhw := binary_mul' hn (binary_add' hh hwB)
    obtain ⟨hs5, hidn⟩ := pushNode hs4 (augNode_wire_polyTime htr htr wireExpr_idE_polyTime)
    obtain ⟨hs6, hpar⟩ := pushNode hs5 (augNode_parallel_polyTime htr hnhw hidn hans)
    obtain ⟨hs7, hmid⟩ := pushNode hs6 (augNode_comp_polyTime hnhw hpar hst)
    obtain ⟨hs8, hus⟩ := builderOutputs <| buildUnsort_polyTime hs7 hw' hd'
    exact dagState_push_polyTime hs8 (augNode_comp_polyTime hnhw hus hmid)
  refine (hpart2.comp hpart1).of_enc_eq fun x => ?_
  apply congrArg (encProd eDagState encUnary)
  dsimp only [Function.comp_apply, DagState.buildRouteValues]

private theorem buildShiftRows_polyTime {s : γ → DagState} {D S t : γ → ℕ}
    (hs : ComputableInPolyTime s encIn eDagState)
    (hD : ComputableInPolyTime D encIn encNat)
    (hS : ComputableInPolyTime S encIn encNat)
    (ht : ComputableInPolyTime t encIn encNat) :
    ComputableInPolyTime (fun x => (s x).buildShiftRows (D x) (S x) (t x))
      encIn (encProd eDagState encUnary) := by
  unfold DagState.buildShiftRows
  have htD := binary_mul' ht hD
  have htS := binary_mul' ht hS
  have hfront := binary_add' hD htD
  have hinp := binary_add' hfront htS
  obtain ⟨hs1, hpre⟩ := pushNode hs (augNode_wire_polyTime hfront htD wireExpr_idE_polyTime)
  obtain ⟨hs2, hca⟩ := pushNode hs1 (augNode_wire_polyTime hinp hfront wireExpr_idE_polyTime)
  obtain ⟨hs3, hleft⟩ := pushNode hs2 (augNode_comp_polyTime hinp hpre hca)
  obtain ⟨hs4, hright⟩ := pushNode hs3
    (augNode_wire_polyTime hinp htS (wireExpr_shiftE_polyTime hfront))
  exact dagState_push_polyTime hs4 (augNode_append_polyTime hinp hleft hright)

private theorem buildPrepare_polyTime {s : γ → DagState} {r w k t : γ → ℕ}
    (hs : ComputableInPolyTime s encIn eDagState)
    (hr : ComputableInPolyTime r encIn encNat)
    (hw : ComputableInPolyTime w encIn encNat)
    (hk : ComputableInPolyTime k encIn encNat)
    (ht : ComputableInPolyTime t encIn encNat) :
    ComputableInPolyTime (fun x => (s x).buildPrepare (r x) (w x) (k x) (t x))
      encIn (encProd eDagState encUnary) := by
  unfold DagState.buildPrepare
  have hrowW := binary_mul' (binary_add' hr (const 2)) hk
  have htRow := binary_mul' ht hrowW
  have hw1 := binary_add' hw (const 1)
  have htw1 := binary_mul' ht hw1
  have hinp := binary_add' htRow htw1
  have hrw := binary_mul' hr hw
  obtain ⟨hs1, hrows⟩ := pushNode hs (augNode_wire_polyTime hinp htRow wireExpr_idE_polyTime)
  obtain ⟨hs2, hslots⟩ := pushNode hs1
    (augNode_wire_polyTime hinp htw1 (wireExpr_shiftE_polyTime htRow))
  obtain ⟨hs3, hhp⟩ := pushNode hs2
    (augNode_wire_polyTime hrowW (binary_mul' (const 2) hk) wireExpr_idE_polyTime)
  obtain ⟨hs4, hhpRep⟩ := pushNode hs3 (augNode_replicate_polyTime hrowW ht hhp)
  obtain ⟨hs5, hhs⟩ := pushNode hs4 (augNode_comp_polyTime hinp hhpRep hrows)
  obtain ⟨hs6, hrp⟩ := pushNode hs5
    (augNode_wire_polyTime hrowW hrw (regPinsExpr_polyTime hw hk))
  obtain ⟨hs7, hrpRep⟩ := pushNode hs6 (augNode_replicate_polyTime hrowW ht hrp)
  obtain ⟨hs8, hrs⟩ := pushNode hs7 (augNode_comp_polyTime hinp hrpRep hrows)
  obtain ⟨hs9, hrsSlots⟩ := pushNode hs8 (augNode_append_polyTime hinp hrs hslots)
  obtain ⟨hs10, hrpins⟩ := pushNode hs9
    (augNode_wire_polyTime (binary_add' (binary_mul' ht hrw) htw1)
      (binary_mul' ht (binary_add' hrw hw1)) (rowPinsExpr_polyTime hrw hw1 ht))
  obtain ⟨hs11, hright⟩ := pushNode hs10 (augNode_comp_polyTime hinp hrpins hrsSlots)
  exact dagState_push_polyTime hs11 (augNode_append_polyTime hinp hhs hright)

private theorem buildInstructionDecoder_polyTime {s : γ → DagState} {w : γ → ℕ}
    (hs : ComputableInPolyTime s encIn eDagState)
    (hw : ComputableInPolyTime w encIn encNat) :
    ComputableInPolyTime (fun x => (s x).buildInstructionDecoder (w x))
      encIn (encProd eDagState encUnary) := by
  unfold DagState.buildInstructionDecoder
  have hargsW := binary_add' hw (binary_add' hw hw)
  have hinp := binary_add' (const 5) hargsW
  obtain ⟨hs1, hmt⟩ := pushNode hs
    (augNode_leaf_polyTime (const 5) (const (encOut := encCode) (mintermCircuit 5).code))
  obtain ⟨hs2, hca⟩ := pushNode hs1
    (augNode_wire_polyTime hinp (const 5) wireExpr_idE_polyTime)
  obtain ⟨hs3, hleft⟩ := pushNode hs2 (augNode_comp_polyTime hinp hmt hca)
  obtain ⟨hs4, hright⟩ := pushNode hs3
    (augNode_wire_polyTime hinp hargsW (wireExpr_shiftE_polyTime (const 5)))
  exact dagState_push_polyTime hs4 (augNode_append_polyTime hinp hleft hright)

private theorem buildCompactLookupRaw_polyTime {s : γ → DagState} {w ticks : γ → ℕ}
    {L : γ → ClockLeaves}
    (hs : ComputableInPolyTime s encIn eDagState)
    (hw : ComputableInPolyTime w encIn encUnary)
    (ht : ComputableInPolyTime ticks encIn encNat)
    (hL : ComputableInPolyTime L encIn eClockLeaves) :
    ComputableInPolyTime (fun x => (s x).buildCompactLookupRaw (w x) (ticks x) (L x))
      encIn (encProd eDagState encUnary) := by
  have hpl := eClockLeaves_progLen_polyTime hL
  have hop := eClockLeaves_opcodes_polyTime hL
  have haA := eClockLeaves_argsA_polyTime hL
  have haB := eClockLeaves_argsB_polyTime hL
  have haC := eClockLeaves_argsC_polyTime hL
  have hkU := pcBits_polyTime hpl
  have hk := unary_to_binary.comp hkU
  have hvU := unary_add' (const 5) (unary_add' hw (unary_add' hw hw))
  have hv := unary_to_binary.comp hvU
  have hwB := unary_to_binary.comp hw
  have hdU := batchLookupDepth_polyTime ht hkU
  have har := arity_polyTime hdU
  have htk := binary_mul' ht hk
  have hsubExpr := compactLookupSubstExprRaw_polyTime hwB ht hpl hop haA haB haC
  obtain ⟨hs1, hsub⟩ := pushNode hs
    (augNode_subst_polyTime htk (binary_mul' har (binary_add' (binary_add' hk (const 1)) hv))
      hsubExpr)
  obtain ⟨hs2, hrt⟩ := builderOutputs <| buildRouteValues_polyTime hs1 hkU hdU hvU
  obtain ⟨hs3, hinner⟩ := pushNode hs2 (augNode_comp_polyTime htk hrt hsub)
  obtain ⟨hs4, houtw⟩ := pushNode hs3
    (augNode_wire_polyTime (binary_mul' har hv) (binary_mul' ht hv) wireExpr_idE_polyTime)
  have hres := dagState_push_polyTime hs4 (augNode_comp_polyTime htk houtw hinner)
  refine hres.of_enc_eq fun x => ?_
  apply congrArg (encProd eDagState encUnary)
  dsimp only [Function.comp_apply, DagState.buildCompactLookupRaw]

private theorem buildFetchRaw_polyTime {s : γ → DagState} {w ticks : γ → ℕ} {L : γ → ClockLeaves}
    (hs : ComputableInPolyTime s encIn eDagState)
    (hw : ComputableInPolyTime w encIn encUnary)
    (ht : ComputableInPolyTime ticks encIn encNat)
    (hL : ComputableInPolyTime L encIn eClockLeaves) :
    ComputableInPolyTime (fun x => (s x).buildFetchRaw (w x) (ticks x) (L x))
      encIn (encProd eDagState encUnary) := by
  have hk := unary_to_binary.comp (pcBits_polyTime (eClockLeaves_progLen_polyTime hL))
  have hwB := unary_to_binary.comp hw
  have hv := binary_add' (const 5) (binary_add' hwB (binary_add' hwB hwB))
  obtain ⟨hs1, hcl⟩ := builderOutputs <| buildCompactLookupRaw_polyTime hs hw ht hL
  obtain ⟨hs2, hdec⟩ := builderOutputs <| buildInstructionDecoder_polyTime hs1 hwB
  obtain ⟨hs3, hrep⟩ := pushNode hs2 (augNode_replicate_polyTime hv ht hdec)
  have hres := dagState_push_polyTime hs3 (augNode_comp_polyTime (binary_mul' ht hk) hrep hcl)
  refine hres.of_enc_eq fun x => ?_
  apply congrArg (encProd eDagState encUnary)
  dsimp only [Function.comp_apply, DagState.buildFetchRaw]

private theorem buildFetchRowsRaw_polyTime {s : γ → DagState} {w k ticks : γ → ℕ}
    {L : γ → ClockLeaves}
    (hs : ComputableInPolyTime s encIn eDagState)
    (hw : ComputableInPolyTime w encIn encUnary)
    (hk : ComputableInPolyTime k encIn encNat)
    (ht : ComputableInPolyTime ticks encIn encNat)
    (hL : ComputableInPolyTime L encIn eClockLeaves) :
    ComputableInPolyTime (fun x => (s x).buildFetchRowsRaw (w x) (k x) (ticks x) (L x))
      encIn (encProd eDagState encUnary) := by
  have h2k := binary_mul' (const 2) hk
  obtain ⟨hs1, had⟩ := pushNode hs
    (augNode_leaf_polyTime h2k (eClockLeaves_addrCode_polyTime hL))
  obtain ⟨hs2, hrep⟩ := pushNode hs1 (augNode_replicate_polyTime h2k ht had)
  obtain ⟨hs3, hft⟩ := builderOutputs <| buildFetchRaw_polyTime hs2 hw ht hL
  have hres := dagState_push_polyTime hs3 (augNode_comp_polyTime (binary_mul' ht h2k) hft hrep)
  refine hres.of_enc_eq fun x => ?_
  apply congrArg (encProd eDagState encUnary)
  dsimp only [DagState.buildFetchRowsRaw]

private theorem buildJointRaw_polyTime {s : γ → DagState} {r w : γ → ℕ} {L : γ → ClockLeaves}
    (hs : ComputableInPolyTime s encIn eDagState)
    (hr : ComputableInPolyTime r encIn encNat)
    (hw : ComputableInPolyTime w encIn encNat)
    (hL : ComputableInPolyTime L encIn eClockLeaves) :
    ComputableInPolyTime (fun x => (s x).buildJointRaw (r x) (w x) (L x))
      encIn (encProd eDagState encUnary) := by
  unfold DagState.buildJointRaw aluWidth
  have haluW := binary_add' (const 32) (binary_add' hw (binary_add' hw hw))
  have hrw := binary_mul' hr hw
  have haluIn := binary_add' haluW hrw
  have hinp := binary_add' haluW (binary_add' hrw (binary_add' hw (const 1)))
  obtain ⟨hs1, hfam⟩ := pushNode hs
    (augNode_leaf_polyTime hinp (eClockLeaves_familyCode_polyTime hL))
  obtain ⟨hs2, haluN⟩ := pushNode hs1
    (augNode_leaf_polyTime haluIn (eClockLeaves_aluCode_polyTime hL))
  obtain ⟨hs3, hpins⟩ := pushNode hs2
    (augNode_wire_polyTime hinp haluIn wireExpr_idE_polyTime)
  obtain ⟨hs4, hright⟩ := pushNode hs3 (augNode_comp_polyTime hinp haluN hpins)
  exact dagState_push_polyTime hs4 (augNode_append_polyTime hinp hfam hright)

private theorem buildAfterFetch_polyTime {s : γ → DagState} {a q n t rom c : γ → ℕ}
    (hs : ComputableInPolyTime s encIn eDagState)
    (ha : ComputableInPolyTime a encIn encNat)
    (hq : ComputableInPolyTime q encIn encNat)
    (hn : ComputableInPolyTime n encIn encNat)
    (ht : ComputableInPolyTime t encIn encNat)
    (hrom : ComputableInPolyTime rom encIn encUnary)
    (hc : ComputableInPolyTime c encIn encUnary) :
    ComputableInPolyTime (fun x => (s x).buildAfterFetch (a x) (q x) (n x) (t x) (rom x) (c x))
      encIn (encProd eDagState encUnary) := by
  unfold DagState.buildAfterFetch
  have hta := binary_mul' ht ha
  have htn := binary_mul' ht hn
  have hinp := binary_add' hta htn
  have hqn := binary_add' hq hn
  obtain ⟨hs1, hca⟩ := pushNode hs (augNode_wire_polyTime hinp hta wireExpr_idE_polyTime)
  obtain ⟨hs2, hleft⟩ := pushNode hs1 (augNode_comp_polyTime hinp hrom hca)
  obtain ⟨hs3, hright⟩ := pushNode hs2
    (augNode_wire_polyTime hinp htn (wireExpr_shiftE_polyTime hta))
  obtain ⟨hs4, happ⟩ := pushNode hs3 (augNode_append_polyTime hinp hleft hright)
  obtain ⟨hs5, hrp⟩ := pushNode hs4
    (augNode_wire_polyTime (binary_add' (binary_mul' ht hq) htn) (binary_mul' ht hqn)
      (rowPinsExpr_polyTime hq hn ht))
  obtain ⟨hs6, hmid⟩ := pushNode hs5 (augNode_comp_polyTime hinp hrp happ)
  obtain ⟨hs7, hrep⟩ := pushNode hs6 (augNode_replicate_polyTime hqn ht hc)
  exact dagState_push_polyTime hs7 (augNode_comp_polyTime hinp hrep hmid)

private theorem buildActionClockRaw_polyTime {s : γ → DagState} {r w k t : γ → ℕ}
    {L : γ → ClockLeaves}
    (hs : ComputableInPolyTime s encIn eDagState)
    (hr : ComputableInPolyTime r encIn encNat)
    (hw : ComputableInPolyTime w encIn encUnary)
    (hk : ComputableInPolyTime k encIn encNat)
    (ht : ComputableInPolyTime t encIn encNat)
    (hL : ComputableInPolyTime L encIn eClockLeaves) :
    ComputableInPolyTime (fun x => (s x).buildActionClockRaw (r x) (w x) (k x) (t x) (L x))
      encIn (encProd eDagState encUnary) := by
  let encMid := encProd encIn (encProd eDagState (encProd encUnary (encProd encUnary encUnary)))
  have hpart1 : ComputableInPolyTime
      (fun x =>
        let rowW := (r x + 2) * k x
        let p1 := (s x).buildShiftRows rowW (w x + 1) (t x)
        let p2 := p1.1.buildPrepare (r x) (w x) (k x) (t x)
        let p3 := p2.1.buildFetchRowsRaw (w x) (k x) (t x) (L x)
        (x, (p3.1, p1.2, p2.2, p3.2))) encIn encMid := by
    have hwB := unary_to_binary.comp hw
    have hrowW := binary_mul' (binary_add' hr (const 2)) hk
    have hw1 := binary_add' hwB (const 1)
    obtain ⟨hs1, hsh⟩ := builderOutputs <| buildShiftRows_polyTime hs hrowW hw1 ht
    obtain ⟨hs2, hpr⟩ := builderOutputs <| buildPrepare_polyTime hs1 hr hwB hk ht
    obtain ⟨hs3, hfr⟩ := builderOutputs <| buildFetchRowsRaw_polyTime hs2 hw hk ht hL
    exact id'.prod (hs3.prod (hsh.prod (hpr.prod hfr)))
  have hpart2 : ComputableInPolyTime
      (fun q : γ × (DagState × ℕ × ℕ × ℕ) =>
        let x := q.1; let s3 := q.2.1; let sh := q.2.2.1
        let pr := q.2.2.2.1; let fr := q.2.2.2.2
        let rowW := (r x + 2) * k x
        let midIn := t x * rowW + t x * (w x + 1)
        let inp := (rowW + t x * rowW) + t x * (w x + 1)
        let p4 := s3.buildJointRaw (r x) (w x) (L x)
        let p5 := p4.1.buildAfterFetch (2 * k x) (aluWidth (w x))
          (r x * w x + (w x + 1)) (t x) fr p4.2
        let p6 := p5.1.push (.comp midIn p5.2 pr)
        p6.1.push (.comp inp p6.2 sh)) encMid (encProd eDagState encUnary) := by
    unfold aluWidth
    poly_fields ⟨hx, hs3, hsh, hpr, hfr⟩ from
      encProd encIn (encProd eDagState (encProd encUnary (encProd encUnary encUnary)))
    have hr' := hr.comp hx; have hw' := hw.comp hx; have hk' := hk.comp hx
    have ht' := ht.comp hx; have hL' := hL.comp hx
    have hwB := unary_to_binary.comp hw'
    have hrowW := binary_mul' (binary_add' hr' (const 2)) hk'
    have hw1 := binary_add' hwB (const 1)
    have htRow := binary_mul' ht' hrowW
    have htw1 := binary_mul' ht' hw1
    have hmidIn := binary_add' htRow htw1
    have hinp := binary_add' (binary_add' hrowW htRow) htw1
    obtain ⟨hs4, hjt⟩ := builderOutputs <| buildJointRaw_polyTime hs3 hr' hwB hL'
    have haluW := binary_add' (const 32) (binary_add' hwB (binary_add' hwB hwB))
    obtain ⟨hs5, hfa⟩ := builderOutputs <|
      buildAfterFetch_polyTime hs4 (binary_mul' (const 2) hk') haluW
        (binary_add' (binary_mul' hr' hwB) hw1) ht' hfr hjt
    obtain ⟨hs6, hfromR⟩ := pushNode hs5 (augNode_comp_polyTime hmidIn hfa hpr)
    exact dagState_push_polyTime hs6 (augNode_comp_polyTime hinp hfromR hsh)
  refine (hpart2.comp hpart1).of_enc_eq fun x => ?_
  apply congrArg (encProd eDagState encUnary)
  dsimp only [Function.comp_apply, DagState.buildActionClockRaw]

private theorem buildJoin_polyTime {s : γ → DagState} {n t a b l r : γ → ℕ}
    (hs : ComputableInPolyTime s encIn eDagState)
    (hn : ComputableInPolyTime n encIn encNat)
    (ht : ComputableInPolyTime t encIn encNat)
    (ha : ComputableInPolyTime a encIn encNat)
    (hb : ComputableInPolyTime b encIn encNat)
    (hl : ComputableInPolyTime l encIn encUnary)
    (hr : ComputableInPolyTime r encIn encUnary) :
    ComputableInPolyTime (fun x => (s x).buildJoin (n x) (t x) (a x) (b x) (l x) (r x))
      encIn (encProd eDagState encUnary) := by
  unfold DagState.buildJoin
  obtain ⟨hs1, happ⟩ := pushNode hs (augNode_append_polyTime hn hl hr)
  obtain ⟨hs2, hrp⟩ := pushNode hs1
    (augNode_wire_polyTime (binary_add' (binary_mul' ht ha) (binary_mul' ht hb))
      (binary_mul' ht (binary_add' ha hb)) (rowPinsExpr_polyTime ha hb ht))
  exact dagState_push_polyTime hs2 (augNode_comp_polyTime hn hrp happ)

private theorem buildRowAux_polyTime {s : γ → DagState} {D S t : γ → ℕ}
    (hs : ComputableInPolyTime s encIn eDagState)
    (hD : ComputableInPolyTime D encIn encNat)
    (hS : ComputableInPolyTime S encIn encNat)
    (ht : ComputableInPolyTime t encIn encNat) :
    ComputableInPolyTime (fun x => (s x).buildRowAux (D x) (S x) (t x))
      encIn (encProd eDagState encUnary) := by
  unfold DagState.buildRowAux clockWidth
  have htD := binary_mul' ht hD
  have htS := binary_mul' ht hS
  have hDtD := binary_add' hD htD
  have hinp := binary_add' hDtD htS
  obtain ⟨hs1, hsh⟩ := builderOutputs <| buildShiftRows_polyTime hs hD hS ht
  obtain ⟨hs2, hca1⟩ := pushNode hs1
    (augNode_wire_polyTime (binary_add' htD htS) htD wireExpr_idE_polyTime)
  obtain ⟨hs3, hprior⟩ := pushNode hs2 (augNode_comp_polyTime hinp hca1 hsh)
  obtain ⟨hs4, hna1⟩ := pushNode hs3
    (augNode_wire_polyTime hDtD htD (wireExpr_shiftE_polyTime hD))
  obtain ⟨hs5, hca2⟩ := pushNode hs4 (augNode_wire_polyTime hinp hDtD wireExpr_idE_polyTime)
  obtain ⟨hs6, hnext⟩ := pushNode hs5 (augNode_comp_polyTime hinp hna1 hca2)
  obtain ⟨hs7, hslots⟩ := pushNode hs6
    (augNode_wire_polyTime hinp htS (wireExpr_shiftE_polyTime hDtD))
  obtain ⟨hs8, hns⟩ := builderOutputs <| buildJoin_polyTime hs7 hinp ht hD hS hnext hslots
  exact buildJoin_polyTime hs8 hinp ht hD (binary_add' hD hS) hprior hns

private theorem buildComparisonBankRaw_polyTime {s : γ → DagState} {r w k : γ → ℕ}
    {L : γ → ClockLeaves}
    (hs : ComputableInPolyTime s encIn eDagState)
    (hr : ComputableInPolyTime r encIn encNat)
    (hw : ComputableInPolyTime w encIn encNat)
    (hk : ComputableInPolyTime k encIn encNat)
    (hL : ComputableInPolyTime L encIn eClockLeaves) :
    ComputableInPolyTime (fun x => (s x).buildComparisonBankRaw (r x) (w x) (k x) (L x))
      encIn (encProd eDagState encUnary) := by
  unfold DagState.buildComparisonBankRaw actionWidth packetWidth rowWidth
  have hw1 := binary_add' hw (const 1)
  have hpw := binary_add' (const 4) (binary_add' hw1 (binary_add' hw1 hw1))
  have haw := binary_add' hpw (binary_add' (binary_mul' hr hw) (const 1))
  have hD := binary_mul' (binary_add' hr (const 2)) hk
  have hinp := binary_add' haw (binary_add' hD (binary_add' hD hw1))
  have h13k := binary_mul' (const 13) hk
  have h10k := binary_mul' (const 10) hk
  obtain ⟨hs1, hallN⟩ := pushNode hs
    (augNode_leaf_polyTime hinp (eClockLeaves_allInputsCode_polyTime hL))
  obtain ⟨hs2, hselN⟩ := pushNode hs1
    (augNode_leaf_polyTime h13k (eClockLeaves_selCode_polyTime hL))
  obtain ⟨hs3, hcmpN⟩ := pushNode hs2
    (augNode_leaf_polyTime h10k (eClockLeaves_cmpCode_polyTime hL))
  obtain ⟨hs4, hcompN⟩ := pushNode hs3 (augNode_comp_polyTime h13k hcmpN hselN)
  obtain ⟨hs5, hrepN⟩ := pushNode hs4
    (augNode_replicate_polyTime h13k (binary_add' hr (const 2)) hcompN)
  exact dagState_push_polyTime hs5 (augNode_comp_polyTime hinp hrepN hallN)

private theorem buildEmitRowRaw_polyTime {s : γ → DagState} {r w k : γ → ℕ}
    {L : γ → ClockLeaves}
    (hs : ComputableInPolyTime s encIn eDagState)
    (hr : ComputableInPolyTime r encIn encNat)
    (hw : ComputableInPolyTime w encIn encNat)
    (hk : ComputableInPolyTime k encIn encNat)
    (hL : ComputableInPolyTime L encIn eClockLeaves) :
    ComputableInPolyTime (fun x => (s x).buildEmitRowRaw (r x) (w x) (k x) (L x))
      encIn (encProd eDagState encUnary) := by
  unfold DagState.buildEmitRowRaw actionWidth packetWidth rowWidth
  have hw1 := binary_add' hw (const 1)
  have hpw := binary_add' (const 4) (binary_add' hw1 (binary_add' hw1 hw1))
  have haw := binary_add' hpw (binary_add' (binary_mul' hr hw) (const 1))
  have hD := binary_mul' (binary_add' hr (const 2)) hk
  have hinp := binary_add' haw (binary_add' hD (binary_add' hD hw1))
  have hkpw := binary_add' hk hpw
  obtain ⟨hs1, hpins⟩ := pushNode hs
    (augNode_wire_polyTime hinp hkpw (emitterPinsExpr_polyTime hr hw hk))
  obtain ⟨hs2, hem⟩ := pushNode hs1
    (augNode_leaf_polyTime hkpw (eClockLeaves_emitCode_polyTime hL))
  exact dagState_push_polyTime hs2 (augNode_comp_polyTime hinp hem hpins)

private theorem buildEventCircuitryRaw_polyTime {s : γ → DagState} {r w k t : γ → ℕ}
    {L : γ → ClockLeaves}
    (hs : ComputableInPolyTime s encIn eDagState)
    (hr : ComputableInPolyTime r encIn encNat)
    (hw : ComputableInPolyTime w encIn encUnary)
    (hk : ComputableInPolyTime k encIn encNat)
    (ht : ComputableInPolyTime t encIn encNat)
    (hL : ComputableInPolyTime L encIn eClockLeaves) :
    ComputableInPolyTime (fun x => (s x).buildEventCircuitryRaw (r x) (w x) (k x) (t x) (L x))
      encIn (encProd eDagState encUnary) := by
  let encMid := encProd encIn (encProd eDagState encUnary)
  have hpart1 : ComputableInPolyTime
      (fun x =>
        let D := rowWidth (r x) (k x)
        let inp := clockWidth D (w x + 1) (t x)
        let auxW := D + (D + (w x + 1))
        let p1 := (s x).buildActionClockRaw (r x) (w x) (k x) (t x) (L x)
        let p2 := p1.1.buildRowAux D (w x + 1) (t x)
        let p3 := p2.1.buildJoin inp (t x) (actionWidth (r x) (w x)) auxW p1.2 p2.2
        (x, p3)) encIn encMid := by
    unfold rowWidth clockWidth actionWidth packetWidth
    have hwB := unary_to_binary.comp hw
    have hw1 := binary_add' hwB (const 1)
    have hpw := binary_add' (const 4) (binary_add' hw1 (binary_add' hw1 hw1))
    have haw := binary_add' hpw (binary_add' (binary_mul' hr hwB) (const 1))
    have hD := binary_mul' (binary_add' hr (const 2)) hk
    have hinp := binary_add' (binary_add' hD (binary_mul' ht hD)) (binary_mul' ht hw1)
    have hauxW := binary_add' hD (binary_add' hD hw1)
    obtain ⟨hs1, hact⟩ := builderOutputs <| buildActionClockRaw_polyTime hs hr hw hk ht hL
    obtain ⟨hs2, haux⟩ := builderOutputs <| buildRowAux_polyTime hs1 hD hw1 ht
    have h3 := buildJoin_polyTime hs2 hinp ht haw hauxW hact haux
    exact id'.prod h3
  have hpart2 : ComputableInPolyTime
      (fun q : γ × (DagState × ℕ) =>
        let x := q.1; let s3 := q.2.1; let joined := q.2.2
        let D := rowWidth (r x) (k x)
        let inp := clockWidth D (w x + 1) (t x)
        let rowIn := actionWidth (r x) (w x) + (D + (D + (w x + 1)))
        let p4 := s3.buildComparisonBankRaw (r x) (w x) (k x) (L x)
        let p5 := p4.1.push (.replicate rowIn (t x) p4.2)
        let p6 := p5.1.buildEmitRowRaw (r x) (w x) (k x) (L x)
        let p7 := p6.1.push (.replicate rowIn (t x) p6.2)
        let p8 := p7.1.push (.append (t x * rowIn) p5.2 p7.2)
        p8.1.push (.comp inp p8.2 joined)) encMid (encProd eDagState encUnary) := by
    unfold rowWidth clockWidth actionWidth packetWidth
    poly_fields ⟨hx, hs3, hjoined⟩ from encProd encIn (encProd eDagState encUnary)
    have hr' := hr.comp hx; have hw' := hw.comp hx; have hk' := hk.comp hx
    have ht' := ht.comp hx; have hL' := hL.comp hx
    have hwB := unary_to_binary.comp hw'
    have hw1 := binary_add' hwB (const 1)
    have hpw := binary_add' (const 4) (binary_add' hw1 (binary_add' hw1 hw1))
    have haw := binary_add' hpw (binary_add' (binary_mul' hr' hwB) (const 1))
    have hD := binary_mul' (binary_add' hr' (const 2)) hk'
    have hinp := binary_add' (binary_add' hD (binary_mul' ht' hD)) (binary_mul' ht' hw1)
    have hrowIn := binary_add' haw (binary_add' hD (binary_add' hD hw1))
    obtain ⟨hs4, hcbank⟩ := builderOutputs <| buildComparisonBankRaw_polyTime hs3 hr' hwB hk' hL'
    obtain ⟨hs5, hbankRep⟩ := pushNode hs4 (augNode_replicate_polyTime hrowIn ht' hcbank)
    obtain ⟨hs6, hem⟩ := builderOutputs <| buildEmitRowRaw_polyTime hs5 hr' hwB hk' hL'
    obtain ⟨hs7, hemRep⟩ := pushNode hs6 (augNode_replicate_polyTime hrowIn ht' hem)
    obtain ⟨hs8, hboth⟩ := pushNode hs7
      (augNode_append_polyTime (binary_mul' ht' hrowIn) hbankRep hemRep)
    exact dagState_push_polyTime hs8 (augNode_comp_polyTime hinp hboth hjoined)
  refine (hpart2.comp hpart1).of_enc_eq fun x => ?_
  apply congrArg (encProd eDagState encUnary)
  dsimp only [Function.comp_apply, DagState.buildEventCircuitryRaw]

private theorem buildTraceCheck_polyTime {s : γ → DagState} {d a w : γ → ℕ}
    (hs : ComputableInPolyTime s encIn eDagState)
    (hd : ComputableInPolyTime d encIn encUnary)
    (ha : ComputableInPolyTime a encIn encUnary)
    (hw : ComputableInPolyTime w encIn encUnary) :
    ComputableInPolyTime (fun x => (s x).buildTraceCheck (d x) (a x) (w x))
      encIn (encProd eDagState encUnary) := by
  unfold DagState.buildTraceCheck
  have hkU := unary_add' ha hd
  have hrU := unary_add' (unary_add' ha (unary_add' hw hw)) (const 1)
  have hkB := unary_to_binary.comp hkU
  have hrB := unary_to_binary.comp hrU
  have hkrB := binary_add' hkB hrB
  have h2d := binary_two_pow.comp hd
  have hinp := binary_mul' (arity_polyTime hd) hkrB
  have h2dr := binary_mul' h2d hrB
  obtain ⟨hs1, hsrt⟩ := builderOutputs <| buildBitonicSort_polyTime hs hkrB
    (comparator_prefix_code_polyTime true hkU hrU)
    (comparator_prefix_code_polyTime false hkU hrU) hd
  obtain ⟨hs2, hpin⟩ := pushNode hs1
    (augNode_wire_polyTime hinp h2dr (payloadPinExpr_polyTime hkB hrB))
  obtain ⟨hs3, hmid⟩ := pushNode hs2 (augNode_comp_polyTime hinp hpin hsrt)
  obtain ⟨hs4, hop⟩ := pushNode hs3
    (augNode_leaf_polyTime (const 2)
      (const (encOut := encCode) (Circuit.oneGate (σ := signature) .and id).code))
  have hunitCode : ComputableInPolyTime
      (fun x => (Formula.const (n := 2 ^ d x * ((a x + (w x + w x)) + 1)) true).toCircuit.code)
      encIn encCode := by
    have h := (const (encOut := encList encGate)
      [(Circuits.Boolean.Op.const true, ([] : List ℕ))]).prod (cons' h2dr (const []))
    exact h.of_enc_eq fun x => congrArg encCode (formula_const_true_code _).symm
  obtain ⟨hs5, hunit⟩ := pushNode hs4 (augNode_leaf_polyTime h2dr hunitCode)
  obtain ⟨hs6, hadj⟩ := pushNode hs5
    (augNode_balanced_polyTime h2dr hop hunit h2d (augFamily_adjacentRow_polyTime h2d ha hw))
  exact dagState_push_polyTime hs6 (augNode_comp_polyTime hinp hadj hmid)

private theorem buildAdviceTraceCheckSlice_polyTime {s : γ → DagState}
    {a w n adviceLen base : γ → ℕ} {addrs vals : γ → List ℕ}
    (hs : ComputableInPolyTime s encIn eDagState)
    (ha : ComputableInPolyTime a encIn encUnary)
    (hw : ComputableInPolyTime w encIn encUnary)
    (hn : ComputableInPolyTime n encIn encNat)
    (hadv : ComputableInPolyTime adviceLen encIn encNat)
    (hbase : ComputableInPolyTime base encIn encNat)
    (haddrs : ComputableInPolyTime addrs encIn (encList encNat))
    (hvals : ComputableInPolyTime vals encIn (encList encNat)) :
    ComputableInPolyTime
      (fun x => (s x).buildAdviceTraceCheckSlice (a x) (w x) (n x) (adviceLen x) (base x)
        (addrs x) (vals x))
      encIn (encProd (encProd eDagState encUnary) encUnary) := by
  unfold DagState.buildAdviceTraceCheckSlice
  have haB := unary_to_binary.comp ha
  have hwB := unary_to_binary.comp hw
  have hdU := binary_clog_two.comp (binary_add' hadv hn)
  have hdB := unary_to_binary.comp hdU
  have hinp := binary_mul' hn (binary_add' (binary_add' haB hwB) (const 1))
  have hmid := binary_mul' (arity_polyTime hdU)
    (binary_add' (binary_add' haB hdB) (binary_add' (binary_add' haB (binary_add' hwB hwB))
      (const 1)))
  obtain ⟨hs1, hsub⟩ := pushNode hs
    (augNode_subst_polyTime hinp hmid
      (adviceSubstSliceExpr_polyTime haB hwB hadv hn hbase haddrs hvals))
  obtain ⟨hs2, htc⟩ := builderOutputs <| buildTraceCheck_polyTime hs1 hdU ha hw
  exact (dagState_push_polyTime hs2 (augNode_comp_polyTime hinp htc hsub)).prod hsub

private theorem buildCheckMemorySlice_polyTime {s : γ → DagState}
    {n checks t w adviceLen base out : γ → ℕ} {addrs vals : γ → List ℕ}
    (hs : ComputableInPolyTime s encIn eDagState)
    (hn : ComputableInPolyTime n encIn encNat)
    (hch : ComputableInPolyTime checks encIn encNat)
    (ht : ComputableInPolyTime t encIn encNat)
    (hw : ComputableInPolyTime w encIn encUnary)
    (hadv : ComputableInPolyTime adviceLen encIn encNat)
    (hbase : ComputableInPolyTime base encIn encNat)
    (haddrs : ComputableInPolyTime addrs encIn (encList encNat))
    (hvals : ComputableInPolyTime vals encIn (encList encNat))
    (hout : ComputableInPolyTime out encIn encUnary) :
    ComputableInPolyTime
      (fun x => (s x).buildCheckMemorySlice (n x) (checks x) (t x) (w x)
        (adviceLen x) (base x) (addrs x) (vals x) (out x))
      encIn (encProd (encProd eDagState encUnary) encUnary) := by
  let encMid := encProd encIn (encProd eDagState
    (encProd encUnary (encProd encUnary (encProd encUnary encUnary))))
  have hpart1 : ComputableInPolyTime
      (fun x =>
        let pw := probeWidth (w x); let outW := checks x + t x * outputWidth (w x)
        let p1 := (s x).push (.wire outW outW WireExpr.idE)
        let p2 := p1.1.push (.wire outW (t x * pw) (DagWires.probePinsExpr (checks x) (w x)))
        let p3 := p2.1.buildAdviceTraceCheckSlice (w x + 1) (w x) (t x)
          (adviceLen x) (base x) (addrs x) (vals x)
        (x, (p3.1.1, p1.2, p2.2, p3.1.2, p3.2))) encIn encMid := by
    unfold outputWidth probeWidth
    have hwB := unary_to_binary.comp hw
    have hpw := binary_add' (binary_add' (binary_add' hwB (const 1)) hwB) (const 1)
    have how := binary_add' hpw (const 3)
    have houtW := binary_add' hch (binary_mul' ht how)
    obtain ⟨hs1, hidOut⟩ := pushNode hs (augNode_wire_polyTime houtW houtW wireExpr_idE_polyTime)
    obtain ⟨hs2, hpins⟩ := pushNode hs1
      (augNode_wire_polyTime houtW (binary_mul' ht hpw) (probePinsExpr_polyTime hch hwB))
    have h3 := buildAdviceTraceCheckSlice_polyTime hs2 (unary_add' hw (const 1)) hw ht hadv hbase
      haddrs hvals
    poly_fields ⟨⟨hs3, hatc⟩, hsubIdx⟩ := h3
    exact id'.prod (hs3.prod (hidOut.prod (hpins.prod (hatc.prod hsubIdx))))
  have hpart2 : ComputableInPolyTime
      (fun q : γ × (DagState × ℕ × ℕ × ℕ × ℕ) =>
        let x := q.1; let s3 := q.2.1; let idOut := q.2.2.1
        let pins := q.2.2.2.1; let atc := q.2.2.2.2.1; let subIdx := q.2.2.2.2.2
        let outW := checks x + t x * outputWidth (w x)
        let p4 := s3.push (.comp outW atc pins)
        let p5 := p4.1.push (.append outW idOut p4.2)
        (p5.1.push (.comp (n x) p5.2 (out x)), subIdx))
      encMid (encProd (encProd eDagState encUnary) encUnary) := by
    unfold outputWidth probeWidth
    poly_fields ⟨hx, hs3, hidOut, hpins, hatc, hsubIdx⟩ from
      encProd encIn
        (encProd eDagState (encProd encUnary (encProd encUnary (encProd encUnary encUnary))))
    have hwB := unary_to_binary.comp (hw.comp hx)
    have hpw := binary_add' (binary_add' (binary_add' hwB (const 1)) hwB) (const 1)
    have houtW := binary_add' (hch.comp hx) (binary_mul' (ht.comp hx) (binary_add' hpw (const 3)))
    obtain ⟨hs4, hchk⟩ := pushNode hs3 (augNode_comp_polyTime houtW hatc hpins)
    obtain ⟨hs5, happ⟩ := pushNode hs4 (augNode_append_polyTime houtW hidOut hchk)
    exact (dagState_push_polyTime hs5 (augNode_comp_polyTime (hn.comp hx) happ (hout.comp hx))).prod
      hsubIdx
  refine (hpart2.comp hpart1).of_enc_eq fun x => ?_
  apply congrArg (encProd (encProd eDagState encUnary) encUnary)
  dsimp only [Function.comp_apply, DagState.buildCheckMemorySlice]

private theorem buildClockOutputs_polyTime {s : γ → DagState} {x y n orig writ : γ → ℕ}
    (hs : ComputableInPolyTime s encIn eDagState)
    (hx : ComputableInPolyTime x encIn encNat)
    (hy : ComputableInPolyTime y encIn encNat)
    (hn : ComputableInPolyTime n encIn encNat)
    (horig : ComputableInPolyTime orig encIn encUnary)
    (hwrit : ComputableInPolyTime writ encIn encUnary) :
    ComputableInPolyTime (fun z => (s z).buildClockOutputs (x z) (y z) (n z) (orig z) (writ z))
      encIn (encProd eDagState encUnary) := by
  unfold DagState.buildClockOutputs
  have hxy := binary_add' hx hy
  have hxyn := binary_add' hxy hn
  obtain ⟨hs1, hca1⟩ := pushNode hs (augNode_wire_polyTime hxy hx wireExpr_idE_polyTime)
  obtain ⟨hs2, hleft⟩ := pushNode hs1 (augNode_comp_polyTime hxy horig hca1)
  obtain ⟨hs3, hna1⟩ := pushNode hs2
    (augNode_wire_polyTime hxy hy (wireExpr_shiftE_polyTime hx))
  obtain ⟨hs4, hright⟩ := pushNode hs3 (augNode_comp_polyTime hxy hwrit hna1)
  obtain ⟨hs5, happ1⟩ := pushNode hs4 (augNode_append_polyTime hxy hleft hright)
  obtain ⟨hs6, hca2⟩ := pushNode hs5 (augNode_wire_polyTime hxyn hxy wireExpr_idE_polyTime)
  obtain ⟨hs7, hmid⟩ := pushNode hs6 (augNode_comp_polyTime hxyn happ1 hca2)
  obtain ⟨hs8, hna2⟩ := pushNode hs7
    (augNode_wire_polyTime hxyn hn (wireExpr_shiftE_polyTime hxy))
  exact dagState_push_polyTime hs8 (augNode_append_polyTime hxyn hmid hna2)

private theorem buildAugmentedWriterCheckEmpty_polyTime {s : γ → DagState}
    {a w d u n base : γ → ℕ} {src : γ → WireExpr}
    (hs : ComputableInPolyTime s encIn eDagState)
    (ha : ComputableInPolyTime a encIn encUnary)
    (hw : ComputableInPolyTime w encIn encUnary)
    (hd : ComputableInPolyTime d encIn encNat)
    (hu : ComputableInPolyTime u encIn encNat)
    (hn : ComputableInPolyTime n encIn encNat)
    (hsrc : ComputableInPolyTime src encIn eWireExpr)
    (hbase : ComputableInPolyTime base encIn encNat) :
    ComputableInPolyTime
      (fun x => (s x).buildAugmentedWriterCheck (a := a x) (w := w x)
        (d x) (u x) (n x) [] (src x) (base x))
      encIn (encProd eDagState encUnary) := by
  have haB := unary_to_binary.comp ha
  have hwB := unary_to_binary.comp hw
  have hw1U := unary_add' hw (const 1)
  have hw1B := unary_to_binary.comp hw1U
  have hR := binary_add' (binary_add' haB hw1B) (const 1)
  have hinp := binary_add' hd (binary_add' (binary_mul' hu hR) hn)
  have hmid := binary_add' (binary_mul' (binary_add' hd hu) hR) hn
  obtain ⟨hs1, hsub1⟩ := pushNode hs
    (augNode_subst_polyTime hinp hmid (commandExpr_polyTime haB hwB hd hu hsrc))
  have hdu := binary_add' hd hu
  have hmid2 := binary_mul' (binary_add' hdu hn) hR
  obtain ⟨hs2, hsub2⟩ := pushNode hs1
    (augNode_subst_polyTime hmid hmid2 (readTraceExpr_polyTime haB hwB hdu hbase))
  have h3 := buildAdviceTraceCheckSlice_polyTime hs2 ha hw1U (binary_add' hdu hn)
    (const 0) (const 0) (const []) (const [])
  have hs3 := (fst _ _).comp ((fst _ _).comp h3); have hatc := (snd _ _).comp ((fst _ _).comp h3)
  obtain ⟨hs4, hrc⟩ := pushNode hs3 (augNode_comp_polyTime hmid hatc hsub2)
  have hres := dagState_push_polyTime hs4 (augNode_comp_polyTime hinp hrc hsub1)
  refine hres.of_enc_eq fun x => ?_
  apply congrArg (encProd eDagState encUnary)
  dsimp only [Function.comp_apply, DagState.buildAugmentedWriterCheck,
    DagState.buildAugmentedReadCheck]
  generalize (s x).push _ = p1; rcases p1 with ⟨s1, sub1⟩
  generalize s1.push _ = p2; rcases p2 with ⟨s2, sub2⟩
  have heq : (s2.buildAdviceTraceCheckSlice (a x) (w x + 1) (d x + u x + n x) 0 0 [] []).1 =
      s2.buildAdviceTraceCheck (a := a x) (w := w x + 1) (d x + u x + n x) [] := by
    simp only [DagState.buildAdviceTraceCheck, DagState.buildAdviceTraceCheckSlice,
      DagWires.adviceSubstSliceExpr, DagWires.advicePrefixSliceExpr, DagWires.adviceSubstExpr,
      DagWires.advicePrefixExpr, List.length_nil, List.map_nil]
  rw [heq]

theorem buildAugmentedGraphRaw_polyTime {origL writL : γ → ClockLeaves}
    {r w n t pc adviceLen base : γ → ℕ} {addrs vals : γ → List ℕ}
    (horig : ComputableInPolyTime origL encIn eClockLeaves)
    (hwrit : ComputableInPolyTime writL encIn eClockLeaves)
    (hr : ComputableInPolyTime r encIn encUnary)
    (hw : ComputableInPolyTime w encIn encUnary)
    (hn : ComputableInPolyTime n encIn encNat)
    (ht : ComputableInPolyTime t encIn encNat)
    (hpc : ComputableInPolyTime pc encIn encNat)
    (hadv : ComputableInPolyTime adviceLen encIn encNat)
    (hbase : ComputableInPolyTime base encIn encNat)
    (haddrs : ComputableInPolyTime addrs encIn (encList encNat))
    (hvals : ComputableInPolyTime vals encIn (encList encNat)) :
    ComputableInPolyTime
      (fun z => DagState.buildAugmentedGraphRaw (origL z) (writL z)
        (r z) (w z) (n z) (t z) (pc z) (adviceLen z) (base z) (addrs z) (vals z))
      encIn (encProd eAugDag encUnary) := by
  let encM1 := encProd encIn (encProd eDagState (encProd encUnary encUnary))
  have hpart1 : ComputableInPolyTime
      (fun z =>
        let W := w z + 1
        let kOrig := busWidth (r z) W (pc z) (t z)
        let x := clockWidth (rowWidth (r z) kOrig) (W + 1) (t z)
        let chkO := t z * ((r z + 2) * 1)
        let p1 := DagState.empty.buildEventCircuitryRaw (r z) W kOrig (t z) (origL z)
        let p2 := p1.1.buildCheckMemorySlice x chkO (t z) W (adviceLen z)
          (base z) (addrs z) (vals z) p1.2
        (z, (p2.1.1, p2.1.2, p2.2))) encIn encM1 := by
    unfold clockWidth rowWidth
    have hWU := unary_add' hw (const 1)
    have hWB := unary_to_binary.comp hWU
    have hrB := unary_to_binary.comp hr
    have hkOrig := unary_to_binary.comp (busWidth_polyTime hr hWU hpc ht)
    have hDorig := binary_mul' (binary_add' hrB (const 2)) hkOrig
    have hx := binary_add' (binary_add' hDorig (binary_mul' ht hDorig))
      (binary_mul' ht (binary_add' hWB (const 1)))
    have hchkO := binary_mul' ht (binary_mul' (binary_add' hrB (const 2)) (const 1))
    have h0 : ComputableInPolyTime (fun _ : γ => DagState.empty) encIn eDagState := const _
    obtain ⟨hs1, horigClock⟩ := builderOutputs <|
      buildEventCircuitryRaw_polyTime h0 hrB hWU hkOrig ht horig
    have h2 := buildCheckMemorySlice_polyTime hs1 hx hchkO ht hWU hadv hbase haddrs hvals horigClock
    poly_fields ⟨⟨hs2, horigN⟩, hsubIdx⟩ := h2
    refine (id'.prod (hs2.prod (horigN.prod hsubIdx))).of_enc_eq fun z => ?_
    apply congrArg encM1
    dsimp only [Function.comp_apply, id]
  let encM2 := encProd encIn (encProd eDagState (encProd encUnary encUnary))
  have hpart2 : ComputableInPolyTime
      (fun q : γ × (DagState × ℕ × ℕ) =>
        let z := q.1; let s2 := q.2.1; let origN := q.2.2.1; let subIdx := q.2.2.2
        let W := w z + 1
        let kOrig := busWidth (r z) W (pc z) (t z)
        let u := writerTicks W (n z) (t z)
        let kWriter := busWidth 40 W 0 u
        let x := clockWidth (rowWidth (r z) kOrig) (W + 1) (t z)
        let y := clockWidth (rowWidth 40 kWriter) (W + 1) u
        let nReads := StreamPipeline.bitCount W (n z) (t z)
        let p3 := s2.buildEventCircuitryRaw 40 W kWriter u (writL z)
        let p4 := p3.1.buildClockOutputs x y nReads origN p3.2
        (z, (p4.1, p4.2, subIdx))) encM1 encM2 := by
    unfold clockWidth rowWidth
    poly_fields ⟨hz, hs2, horigN, hsubIdx⟩ from
      encProd encIn (encProd eDagState (encProd encUnary encUnary))
    have hr' := hr.comp hz; have hw' := hw.comp hz; have hn' := hn.comp hz
    have ht' := ht.comp hz; have hpc' := hpc.comp hz; have hwrit' := hwrit.comp hz
    have hWU := unary_add' hw' (const 1)
    have hWB := unary_to_binary.comp hWU
    have hrB := unary_to_binary.comp hr'
    have hkOrig := unary_to_binary.comp (busWidth_polyTime hr' hWU hpc' ht')
    have hu := writerTicks_polyTime hWB hn' ht'
    have hkWriter := unary_to_binary.comp
      (busWidth_polyTime (const (encOut := encUnary) 40) hWU (const 0) hu)
    have hDorig := binary_mul' (binary_add' hrB (const 2)) hkOrig
    have hDwrit := binary_mul' (const 42) hkWriter
    have hW1 := binary_add' hWB (const 1)
    have hx := binary_add' (binary_add' hDorig (binary_mul' ht' hDorig)) (binary_mul' ht' hW1)
    have hy := binary_add' (binary_add' hDwrit (binary_mul' hu hDwrit)) (binary_mul' hu hW1)
    have hnReads := bitCount_polyTime hWB hn' ht'
    obtain ⟨hs3, hwritN⟩ := builderOutputs <|
      buildEventCircuitryRaw_polyTime hs2 (const 40) hWU hkWriter hu hwrit'
    obtain ⟨hs4, hclkOut⟩ := builderOutputs <|
      buildClockOutputs_polyTime hs3 hx hy hnReads horigN hwritN
    exact hz.prod (hs4.prod (hclkOut.prod hsubIdx))
  have hpart3 : ComputableInPolyTime
      (fun q : γ × (DagState × ℕ × ℕ) =>
        let z := q.1; let s4 := q.2.1; let clkOut := q.2.2.1; let subIdx := q.2.2.2
        let W := w z + 1
        let kOrig := busWidth (r z) W (pc z) (t z)
        let u := writerTicks W (n z) (t z)
        let kWriter := busWidth 40 W 0 u
        let x := clockWidth (rowWidth (r z) kOrig) (W + 1) (t z)
        let y := clockWidth (rowWidth 40 kWriter) (W + 1) u
        let chkO := t z * ((r z + 2) * 1)
        let o := chkO + t z * outputWidth W + 1
        let c := u * 42
        let v := c + u * outputWidth W
        let nReads := StreamPipeline.bitCount W (n z) (t z)
        let outW := o + v + nReads
        let p5 := s4.push (.wire outW outW WireExpr.idE)
        let p6 := p5.1.push (.wire outW
          (t z * 3 + (u * probeWidth W + nReads))
          (DagWires.writerInputsExpr (t z * 3) o c u (w z)
            (DagWires.writerSourceExpr (r z) W (t z))))
        let p7 := p6.1.buildAugmentedWriterCheck (a := W + 1) (w := w z) (t z * 3) u nReads
          [] (DagWires.writerSourceExpr (r z) W (t z)) (writerBase (r z) W (t z))
        let p8 := p7.1.push (.comp outW p7.2 p6.2)
        let p9 := p8.1.push (.append outW p5.2 p8.2)
        let p10 := p9.1.push (.comp (x + y + nReads) p9.2 clkOut)
        (⟨p10.1.nodes, p10.2⟩, subIdx)) encM2 (encProd eAugDag encUnary) := by
    unfold clockWidth rowWidth outputWidth probeWidth
    poly_fields ⟨hz, hs4, hclkOut, hsubIdx⟩ from
      encProd encIn (encProd eDagState (encProd encUnary encUnary))
    have hr' := hr.comp hz; have hw' := hw.comp hz; have hn' := hn.comp hz
    have ht' := ht.comp hz; have hpc' := hpc.comp hz
    have hWU := unary_add' hw' (const 1)
    have hWB := unary_to_binary.comp hWU
    have hrB := unary_to_binary.comp hr'
    have hkOrig := unary_to_binary.comp (busWidth_polyTime hr' hWU hpc' ht')
    have hu := writerTicks_polyTime hWB hn' ht'
    have hkWriter := unary_to_binary.comp
      (busWidth_polyTime (const (encOut := encUnary) 40) hWU (const 0) hu)
    have hDorig := binary_mul' (binary_add' hrB (const 2)) hkOrig
    have hDwrit := binary_mul' (const 42) hkWriter
    have hW1 := binary_add' hWB (const 1)
    have hx := binary_add' (binary_add' hDorig (binary_mul' ht' hDorig)) (binary_mul' ht' hW1)
    have hy := binary_add' (binary_add' hDwrit (binary_mul' hu hDwrit)) (binary_mul' hu hW1)
    have hpwW := binary_add' (binary_add' (binary_add' hWB (const 1)) hWB) (const 1)
    have howW := binary_add' hpwW (const 3)
    have hchkO := binary_mul' ht' (binary_mul' (binary_add' hrB (const 2)) (const 1))
    have ho := binary_add' (binary_add' hchkO (binary_mul' ht' howW)) (const 1)
    have hc := binary_mul' hu (const 42)
    have hv := binary_add' hc (binary_mul' hu howW)
    have hnReads := bitCount_polyTime hWB hn' ht'
    have houtW := binary_add' (binary_add' ho hv) hnReads
    obtain ⟨hs5, hidOut⟩ := pushNode hs4 (augNode_wire_polyTime houtW houtW wireExpr_idE_polyTime)
    have ht3 := binary_mul' ht' (const 3)
    have hwSrc := writerSourceExpr_polyTime hrB hWB ht'
    have hwB := unary_to_binary.comp hw'
    obtain ⟨hs6, hwIn⟩ := pushNode hs5
      (augNode_wire_polyTime houtW (binary_add' ht3 (binary_add' (binary_mul' hu hpwW) hnReads))
        (writerInputsExpr_polyTime ht3 ho hc hu hwB hwSrc))
    obtain ⟨hs7, hwChk⟩ := builderOutputs <|
      buildAugmentedWriterCheckEmpty_polyTime hs6 (unary_add' hWU (const 1)) hw' ht3 hu
        hnReads hwSrc (writerBase_polyTime hrB hWB ht')
    obtain ⟨hs8, hchk⟩ := pushNode hs7 (augNode_comp_polyTime houtW hwChk hwIn)
    obtain ⟨hs9, happ⟩ := pushNode hs8 (augNode_append_polyTime houtW hidOut hchk)
    obtain ⟨hs10, hroot⟩ := pushNode hs9
      (augNode_comp_polyTime (binary_add' (binary_add' hx hy) hnReads) happ hclkOut)
    exact (augDag_mk_polyTime (dagState_nodes_polyTime hs10) hroot).prod hsubIdx
  refine (hpart3.comp (hpart2.comp hpart1)).of_enc_eq fun z => ?_
  apply congrArg (encProd eAugDag encUnary)
  dsimp only [Function.comp_apply, DagState.buildAugmentedGraphRaw]
  generalize DagState.empty.buildEventCircuitryRaw _ _ _ _ _ = p1; rcases p1 with ⟨s1, origClock⟩
  generalize s1.buildCheckMemorySlice _ _ _ _ _ _ _ _ _ = p2; rcases p2 with ⟨⟨s2, origN⟩, subIdx⟩
  generalize s2.buildEventCircuitryRaw _ _ _ _ _ = p3; rcases p3 with ⟨s3, writN⟩
  generalize s3.buildClockOutputs _ _ _ _ _ = p4; rcases p4 with ⟨s4, clkOut⟩
  generalize s4.push _ = p5; rcases p5 with ⟨s5, idOut⟩
  generalize s5.push _ = p6; rcases p6 with ⟨s6, wIn⟩
  generalize s6.buildAugmentedWriterCheck _ _ _ _ _ _ = p7; rcases p7 with ⟨s7, wChk⟩
  generalize s7.push _ = p8; rcases p8 with ⟨s8, chk⟩
  generalize s8.push _ = p9; rcases p9 with ⟨s9, app⟩
  generalize s9.push _ = p10; rcases p10 with ⟨s10, root⟩
  rfl

private theorem augmentedClockLeaves_polyTime (emit : EventOutput.Family) (addr : AddressFamily)
    (sel : SelectFamily) (cmp : RowAdjacency.Family) (family : PublicControl.Family)
    (alu : ExactArithmetic.Family) {r : ℕ} (p : List (Instruction .exact r)) (dst : Fin 23)
    {w n t pc : γ → ℕ}
    (hw : ComputableInPolyTime w encIn encUnary)
    (hn : ComputableInPolyTime n encIn encNat)
    (ht : ComputableInPolyTime t encIn encNat)
    (hpc : ComputableInPolyTime pc encIn encNat) :
    ComputableInPolyTime (fun x => ClockLeaves.ofFamilies emit addr sel cmp family alu
      (w x + 1) (busWidth r (w x + 1) (pc x) (t x)) p) encIn eClockLeaves ∧
    ComputableInPolyTime (fun x => ClockLeaves.ofFamilies emit addr sel cmp family alu
      (w x + 1) (busWidth 40 (w x + 1) 0 (writerTicks (w x + 1) (n x) (t x)))
      (writerInstructions dst)) encIn eClockLeaves := by
  have hWU := unary_add' hw (const 1)
  have hkOrigU := busWidth_polyTime (const (encOut := encUnary) r) hWU hpc ht
  have hu := writerTicks_polyTime (unary_to_binary.comp hWU) hn ht
  have hkWriterU := busWidth_polyTime (const (encOut := encUnary) 40) hWU (const 0) hu
  exact ⟨clockLeaves_ofFamilies_polyTime emit addr sel cmp family alu p hWU hkOrigU,
    clockLeaves_ofFamilies_polyTime emit addr sel cmp family alu (writerInstructions dst)
      hWU hkWriterU⟩

theorem augmentedDagSlice_polyTime (emit : EventOutput.Family) (addr : AddressFamily)
    (sel : SelectFamily) (cmp : RowAdjacency.Family) (family : PublicControl.Family)
    (alu : ExactArithmetic.Family) {r : ℕ} (p : List (Instruction .exact r)) (dst : Fin 23)
    {w n t pc adviceLen base : γ → ℕ} {addrs vals : γ → List ℕ}
    (hw : ComputableInPolyTime w encIn encUnary)
    (hn : ComputableInPolyTime n encIn encNat)
    (ht : ComputableInPolyTime t encIn encNat)
    (hpc : ComputableInPolyTime pc encIn encNat)
    (hadv : ComputableInPolyTime adviceLen encIn encNat)
    (hbase : ComputableInPolyTime base encIn encNat)
    (haddrs : ComputableInPolyTime addrs encIn (encList encNat))
    (hvals : ComputableInPolyTime vals encIn (encList encNat)) :
    ComputableInPolyTime
      (fun z => augmentedDagSlice emit addr sel cmp family alu (w z) (n z) (t z) p (pc z) dst
        (adviceLen z) (base z) (addrs z) (vals z))
      encIn eAugDag := by
  unfold augmentedDagSlice
  obtain ⟨horig, hwrit⟩ :=
    augmentedClockLeaves_polyTime emit addr sel cmp family alu p dst hw hn ht hpc
  exact (fst eAugDag encUnary).comp
    (buildAugmentedGraphRaw_polyTime horig hwrit (const (encOut := encUnary) r) hw hn ht hpc hadv
      hbase haddrs hvals)

end BuildersPolyTime

/-! ### Section 4: `Dag.cache`, `Dag.allGates`, slice ranges, and `augRemBound` -/

private theorem broadcastLink_widths (count k width : ℕ) :
    let B := (eAugFamily (.broadcastLinks count k width)).length + 8
    (6 * k + 1).size ≤ B ∧ (10 * k).size ≤ B := by
  dsimp only [eAugFamily_apply, eAugFamily_toSum]
  simp only [encSum_inr, encSum_inl, List.length_cons, length_encProd,
    encUnary_apply, List.length_replicate]
  have := Nat.size_le_self k
  have := size_add_le_max (6 * k) 1
  have := size_mul_le 6 k
  have := size_mul_le 10 k
  have : (1 : ℕ).size = 1 := by decide
  have : (6 : ℕ).size = 3 := by decide
  have : (10 : ℕ).size = 4 := by decide
  omega

private theorem adjacentRow_widths (n a w : ℕ) :
    let B := (eAugFamily (.adjacentRow n a w)).length + 8
    (6 * w + 2).size ≤ B ∧ (10 * w + 2).size ≤ B ∧
      (12 * a + 12 * w + 9).size ≤ B ∧ (20 * a + 20 * w + 9).size ≤ B := by
  dsimp only [eAugFamily_apply, eAugFamily_toSum]
  simp only [encSum_inr, List.length_cons, length_encProd, encUnary_apply, List.length_replicate]
  have := Nat.size_le_self a
  have := Nat.size_le_self w
  have small (r : ℕ) (hr : r.size ≤ 4) : (r * w + 2).size ≤ w + 5 := by
    have := size_mul_le r w
    have : (2 : ℕ).size = 2 := by decide
    exact (size_add_le_max _ _).trans (by omega)
  have large (r : ℕ) (hr : r.size ≤ 5) : (r * a + r * w + 9).size ≤ a + w + 7 := by
    have := size_mul_le r a
    have := size_mul_le r w
    have := size_add_le_max (r * a) (r * w)
    have : (9 : ℕ).size = 4 := by decide
    exact (size_add_le_max _ _).trans (by omega)
  have := small 6 (by decide)
  have := small 10 (by decide)
  have := large 12 (by decide)
  have := large 20 (by decide)
  omega

private theorem size_augFamily_sums_le (fam : AugFamily) (k : ℕ) :
    (fam.sizeSum k).size ≤ k.size + (eAugFamily fam).length + 10 ∧
    (fam.outputSum k).size ≤ k.size + 1 ∧
    (fam.aritySum k).size ≤ k.size + (eAugFamily fam).length + 10 := by
  have h1s : (1 : ℕ).size = 1 := by decide
  have hk := Nat.size_le_size (Nat.sub_le k 1)
  have hzero := Nat.size_zero
  cases fam with
  | broadcastSources count kf width =>
    simp only [AugFamily.sizeSum, AugFamily.outputSum, AugFamily.aritySum]
    have h2s : (2 : ℕ).size = 2 := by decide
    have h3s : (3 : ℕ).size = 2 := by decide
    have := size_mul_le 2 k
    have := size_mul_le 3 k
    omega
  | broadcastLinks count kf width =>
    have := broadcastLink_widths count kf width
    have := size_add_le_max 1 ((k - 1) * (6 * kf + 1))
    have := size_mul_le (k - 1) (6 * kf + 1)
    have := size_mul_le (k - 1) (10 * kf)
    simp only [AugFamily.sizeSum, AugFamily.outputSum, AugFamily.aritySum]
    split_ifs <;> omega
  | adjacentRow n a w =>
    have := adjacentRow_widths n a w
    have := size_add_le_max (6 * w + 2) ((k - 1) * (12 * a + 12 * w + 9))
    have := size_add_le_max (10 * w + 2) ((k - 1) * (20 * a + 20 * w + 9))
    have := size_mul_le (k - 1) (12 * a + 12 * w + 9)
    have := size_mul_le (k - 1) (20 * a + 20 * w + 9)
    simp only [AugFamily.sizeSum, AugFamily.outputSum, AugFamily.aritySum]
    split_ifs <;> omega

/-- The binary width of a family prefix's gate count grows by at most the encoded family
length and a constant beyond the width of the prefix length. -/
theorem size_memberSizeSum_le (fam : AugFamily) (k : ℕ) :
    (DagCodeFamilySums.memberSizeSum fam k).size ≤ k.size + (eAugFamily fam).length + 10 :=
  (size_augFamily_sums_le fam k).1

private theorem size_memberCode_le (fam : AugFamily) (t : ℕ) :
    (fam.memberCode t).1.length.size ≤ (eAugFamily fam).length + 10 ∧
    (fam.memberCode t).2.length.size ≤ 2 ∧
    (dagArity (fam.memberCode t).1).size ≤ (eAugFamily fam).length + 10 := by
  have h1s : (1 : ℕ).size = 1 := by decide
  have h2s : (2 : ℕ).size = 2 := by decide
  have h3s : (3 : ℕ).size = 2 := by decide
  cases fam with
  | broadcastSources count kf width =>
    simp only [AugFamily.memberCode, PairSweep.DescriptorRelocation.BroadcastNative.sourcePair,
      dagArity, List.length_cons, List.length_nil, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, Nat.add_zero, Nat.reduceAdd]
    omega
  | broadcastLinks count kf width =>
    have := broadcastLink_widths count kf width
    simp only [AugFamily.memberCode]
    split_ifs
    · simp only [List.length_singleton, dagArity, List.map_singleton, List.length_nil,
        List.sum_singleton, Nat.size_zero]
      omega
    · simp only [AugFamily.length_equalityTail_gates, List.length_singleton,
        AugFamily.dagArity_equalityTail_gates]
      omega
  | adjacentRow n a w =>
    have := adjacentRow_widths n a w
    simp only [AugFamily.memberCode, AugFamily.length_row_gates, List.length_singleton,
      AugFamily.dagArity_row_gates]
    split_ifs <;> omega

/-- The node encoding stores child indices in unary and counts in binary. The sum of
the field lengths is a lower bound, independent of the constructor tag and delimiters. -/
theorem payload_le_length_eAugNode (node : AugNode) :
    (match node with
    | .leaf n cd => n.size + (encCode cd).length
    | .gen n fam t => n.size + (eAugFamily fam).length + t.size
    | .comp n d c => n.size + d + c
    | .append n c d => n.size + c + d
    | .replicate n k c => n.size + k.size + c
    | .parallel n p a b => n.size + p.size + a + b
    | .wire n m f => n.size + m.size + (eWireExpr f).length
    | .subst n m ρ => n.size + m.size + (eSubstExpr ρ).length
    | .pi n k fam => n.size + k.size + (eAugFamily fam).length
    | .balanced n op unit k fam => n.size + op + unit + k.size + (eAugFamily fam).length
    | .propagate count => count.size) ≤ (eAugNode node).length := by
  cases node <;>
    simp only [eAugNode, Function.Embedding.coeFn_mk, augNodeToData, eAugNodeData_apply,
      eAugNodeData_toSum, encSum_inr, encSum_inl, List.length_cons, length_encProd,
      length_encNat_eq_size, encUnary_apply, List.length_replicate] <;> omega

/-- Gate count, output count and arity are bounded by the explicit code length. -/
theorem dagArity_le_encCode (cd : RawCode) :
    cd.1.length ≤ (encCode cd).length ∧ cd.2.length ≤ (encCode cd).length ∧
    dagArity cd.1 ≤ (encCode cd).length := by
  have h1 : cd.1.length ≤ (encList encGate cd.1).length := list_length_le_encList encGate cd.1
  have h2 : cd.2.length ≤ (encList encNat cd.2).length := list_length_le_encList encNat cd.2
  have h3 : dagArity cd.1 ≤ (encList encGate cd.1).length := by
    unfold dagArity
    have hsum : (cd.1.map fun g => g.2.length).sum ≤
        (cd.1.map fun g => (encGate g).length).sum := by
      induction cd.1 with
      | nil => simp
      | cons g tl ih =>
        simp only [List.map_cons, List.sum_cons]
        have hg : g.2.length ≤ (encGate g).length := by
          have hl := list_length_le_encList encNat g.2
          enc_len
        omega
    exact hsum.trans (sum_length_le_length_encList encGate cd.1)
  have hlen : (encCode cd).length =
      2 * (encList encGate cd.1).length + 1 + (encList encNat cd.2).length :=
    length_encProd _ _ cd
  omega

private theorem stepFast_size_le (x : AugNode) (acc : List ℕ) (B : ℕ)
    (hacc : ∀ v ∈ acc, v.size ≤ B) :
    (x.sizeStepFast (fun j => acc.getD j 0)).size ≤ B + (eAugNode x).length + 15 ∧
    (x.outputsStepFast (fun j => acc.getD j 0)).size ≤ B + (eAugNode x).length + 15 ∧
    (x.aritySumStepFast (fun j => acc.getD j 0)).size ≤ B + (eAugNode x).length + 15 := by
  have hget : ∀ j, (acc.getD j 0).size ≤ B := fun j => by
    rw [List.getD_eq_getElem?_getD]
    cases h : acc[j]? with
    | none => simp
    | some v => exact hacc v (List.mem_of_getElem? h)
  have hfields := payload_le_length_eAugNode x
  have h2s : (2 : ℕ).size = 2 := by decide
  cases x <;> dsimp only at hfields <;>
    simp only [DagNode.sizeStepFast, DagNode.outputsStepFast, DagNode.aritySumStepFast,
      DagNode.sizeStep, DagNode.outputsStep, DagNode.aritySumStep, DagCodeFamily.member,
      DagCodeFamilySums.memberSizeSum, DagCodeFamilySums.memberOutputSum,
      DagCodeFamilySums.memberAritySum, Nat.size_zero]
  case' leaf n cd =>
    have hc := dagArity_le_encCode cd
    have hs1 := Nat.size_le_self cd.1.length
    have hs2 := Nat.size_le_self cd.2.length
    have hs3 := Nat.size_le_self (dagArity cd.1)
  case' gen n fam t => have hm := size_memberCode_le fam t
  case' comp n d c | append n c d | parallel n p c d =>
    have hc := hget c
    have hd := hget d
    have ha := size_add_le_max (acc.getD c 0) (acc.getD d 0)
  case' replicate n k c =>
    have hc := hget c
    have hm := size_mul_le k (acc.getD c 0)
  case' pi n k fam => have hsum := size_augFamily_sums_le fam k
  case balanced n op unit k fam =>
    have hsum := size_augFamily_sums_le fam k
    have hop := hget op
    have hunit := hget unit
    have hk1 := Nat.size_le_size (Nat.sub_le k 1)
    have hm1 := size_mul_le (k - 1) (acc.getD op 0)
    have hsize := size_add_le_max (fam.sizeSum k) ((k - 1) * acc.getD op 0)
    have harity := size_add_le_max (fam.aritySum k) ((k - 1) * acc.getD op 0)
    have hout : (fam.outputSum 1).size ≤ 2 := by simp [AugFamily.outputSum]
    refine ⟨?_, ?_, ?_⟩ <;> split_ifs <;> omega
  case' propagate count =>
    have h2 := size_mul_le 2 count
    have h4 := size_mul_le 4 count
    have hadd := size_add_le_max 1 (2 * count)
    have h1s : (1 : ℕ).size = 1 := by decide
    have h4s : (4 : ℕ).size = 3 := by decide
  all_goals omega

/-- `Dag.table` is the left fold that appends each node's step to the list built so far. -/
private theorem table_eq_foldl {α : Type} (D : AugDag) (step : AugNode → (ℕ → α) → α)
    (junk : α) :
    D.table step junk =
      D.nodes.foldl (fun acc x => acc ++ [step x fun j => acc.getD j junk]) [] := by
  have key : ∀ (l : List AugNode) (acc : Array α),
      (l.foldl (Dag.tableStep step junk) acc).toList =
        l.foldl (fun acc x => acc ++ [step x fun j => acc.getD j junk]) acc.toList := by
    intro l
    induction l with
    | nil => intro acc; rfl
    | cons x l ih =>
      intro acc
      rw [List.foldl_cons, List.foldl_cons, ih]
      simp [Dag.tableStep, List.getD_eq_getElem?_getD]
  exact key D.nodes #[]

private theorem dagTable_nat_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {D : γ → AugDag} (hD : ComputableInPolyTime D encIn eAugDag)
    (step : AugNode → (ℕ → ℕ) → ℕ)
    (hstep : ComputableInPolyTime
      (fun p : List ℕ × AugNode => step p.2 (fun j => p.1.getD j 0))
      (encProd (encList encNat) eAugNode) encNat)
    (hsize : ∀ (x : AugNode) (acc : List ℕ) (B : ℕ), (∀ v ∈ acc, v.size ≤ B) →
      (step x (fun j => acc.getD j 0)).size ≤ B + (eAugNode x).length + 15) :
    ComputableInPolyTime (fun z => (D z).table step 0) encIn (encList encNat) := by
  simp only [table_eq_foldl]
  have hns := augDag_nodes_polyTime hD
  have hfoldStep : ComputableInPolyTime
      (fun p : List ℕ × AugNode => p.1 ++ [step p.2 (fun j => p.1.getD j 0)])
      (encProd (encList encNat) eAugNode) (encList encNat) :=
    append' (fst (encList encNat) eAugNode) (cons' hstep (const []))
  exact (foldl_spec (step := fun acc x => acc ++ [step x fun j => acc.getD j 0])
    hns (const []) hfoldStep
    (fun z consumed acc =>
      acc.length = consumed.length ∧
      ∀ v ∈ acc, v.size ≤ consumed.length * ((encList eAugNode (D z).nodes).length + 15))
    (fun _ => ⟨rfl, by simp⟩)
    (fun z consumed acc x hpref ⟨h1, h2⟩ => by
      have hxmem : x ∈ (D z).nodes := hpref.subset (by simp)
      have hxlen : (eAugNode x).length ≤ (encList eAugNode (D z).nodes).length :=
        (List.le_sum_of_mem (List.mem_map.2 ⟨x, hxmem, rfl⟩)).trans
          (sum_length_le_length_encList eAugNode (D z).nodes)
      refine ⟨by simp [h1], fun v hv => ?_⟩
      simp only [List.length_append, List.length_singleton]
      have hmul : (consumed.length + 1) * ((encList eAugNode (D z).nodes).length + 15) =
          consumed.length * ((encList eAugNode (D z).nodes).length + 15) +
            ((encList eAugNode (D z).nodes).length + 15) := by ring
      rcases List.mem_append.1 hv with hv | hv
      · have := h2 v hv; omega
      · simp only [List.mem_singleton] at hv; subst hv
        have := hsize x acc (consumed.length * ((encList eAugNode (D z).nodes).length + 15)) h2
        omega)
    (size := fun z =>
      let L := (encList eAugNode (D z).nodes).length
      L * (2 * (L * (L + 15)) + 1))
    (by
      have hL := hns.polyBounded_length
      exact hL.mul (((PolyBounded.const 2).mul (hL.mul (hL.add (PolyBounded.const 15)))).add
        (PolyBounded.const 1)))
    (fun z consumed acc hpref ⟨h1, h2⟩ => by
      have hcl : consumed.length ≤ (D z).nodes.length := by
        obtain ⟨t, ht⟩ := hpref; rw [← ht, List.length_append]; omega
      have hdl := list_length_le_encList eAugNode (D z).nodes
      set L := (encList eAugNode (D z).nodes).length
      have hl := length_encList_le_of_forall encNat acc (L * (L + 15)) (fun v hv => by
        rw [length_encNat_eq_size]
        exact (h2 v hv).trans (Nat.mul_le_mul_right _ (hcl.trans hdl)))
      exact hl.trans (Nat.mul_le_mul_right _ (h1.symm ▸ hcl.trans hdl)))).1

theorem dag_cache_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {D : γ → AugDag} (hD : ComputableInPolyTime D encIn eAugDag) :
    ComputableInPolyTime (fun z => (D z).cache) encIn eDagCache := by
  let encL := encList encNat
  -- All three tables read the same coded payloads and child indices.
  have leaf := (snd encNat encCode).comp (snd encL (encProd encNat encCode))
  have gen := snd' (snd encL (encProd encNat (encProd eAugFamily encNat)))
  have member := augFamily_memberCode_polyTime (fst' gen) (snd' gen)
  let pair := encProd encNat (encProd encUnary encUnary)
  have children := snd' (snd encL pair)
  have first := listGetDWithInput (fst encL pair) (fst' children) 0
  have second := listGetDWithInput (fst encL pair) (snd' children) 0
  let rep := encProd encNat (encProd encNat encUnary)
  have copies := snd' (snd encL rep)
  have replicated := binary_mul' (fst' copies) (listGetDWithInput (fst encL rep) (snd' copies) 0)
  let parallel := encProd encNat (encProd encNat (encProd encUnary encUnary))
  have sides := snd' (snd' (snd encL parallel))
  have parallelSum := binary_add' (listGetDWithInput (fst encL parallel) (fst' sides) 0)
    (listGetDWithInput (fst encL parallel) (snd' sides) 0)
  have family := snd' (snd encL (encProd encNat (encProd encNat eAugFamily)))
  let bal := encProd encNat (encProd encUnary (encProd encUnary (encProd encNat eAugFamily)))
  poly_fields ⟨cache, _, opIndex, unitIndex, count, members⟩ from encProd encL bal
  have op := listGetDWithInput cache opIndex 0
  have unit := listGetDWithInput cache unitIndex 0
  have joins := binary_mul' (binary_sub' count (const 1)) op
  have node := (fst encL eAugNode).prod (augNodeToData_polyTime (snd encL eAugNode))
  have hsizeStep : ComputableInPolyTime
      (fun p : List ℕ × AugNode => p.2.sizeStepFast (fun j => p.1.getD j 0))
      (encProd encL eAugNode) encNat := by
    have hcases := (eAugNodeData_elim_polyTime
      (unary_to_binary.comp ((length_list encGate).comp (fst' leaf)))
      (unary_to_binary.comp ((length_list encGate).comp (fst' member)))
      (binary_add' second first)
      (binary_add' first second)
      replicated
      parallelSum
      (const (encOut := encNat) 0)
      (const (encOut := encNat) 2)
      (augFamily_sizeSum_polyTime (snd' family) (fst' family))
      ((binary_beq' count (const 0)).ite unit
        (binary_add' (augFamily_sizeSum_polyTime members count) joins))
      (by
        have hc := snd encL encNat
        exact binary_add' (const 1) (binary_mul' (const 2) hc))).comp node
    refine hcases.of_enc_eq fun p => ?_
    congr 1
    rcases p with ⟨acc, x⟩
    cases x with
    | balanced n op unit k fam =>
      simp only [Function.comp_apply, augNodeToData, eAugNodeData_elim, eAugNodeData_toSum,
        Sum.elim_inr, Sum.elim_inl, DagNode.sizeStepFast, DagCodeFamilySums.memberSizeSum,
        beq_iff_eq]
    | _ =>
      simp [augNodeToData, eAugNodeData_elim, eAugNodeData_toSum, DagNode.sizeStepFast,
        DagNode.sizeStep, DagCodeFamily.member, DagCodeFamilySums.memberSizeSum]
  have houtStep : ComputableInPolyTime
      (fun p : List ℕ × AugNode => p.2.outputsStepFast (fun j => p.1.getD j 0))
      (encProd encL eAugNode) encNat := by
    have hcases := (eAugNodeData_elim_polyTime
      (unary_to_binary.comp ((length_list encNat).comp (snd' leaf)))
      (unary_to_binary.comp ((length_list encNat).comp (snd' member)))
      first
      (binary_add' first second)
      replicated
      parallelSum
      ((fst encNat eWireExpr).comp ((snd encNat _).comp
        (snd encL (encProd encNat (encProd encNat eWireExpr)))))
      ((fst encNat eSubstExpr).comp ((snd encNat _).comp
        (snd encL (encProd encNat (encProd encNat eSubstExpr)))))
      (augFamily_outputSum_polyTime (snd' family) (fst' family))
      ((binary_beq' count (const 0)).ite unit
        ((binary_beq' count (const 1)).ite (augFamily_outputSum_polyTime members (const 1)) op))
      (snd encL encNat)).comp node
    refine hcases.of_enc_eq fun p => ?_
    congr 1
    rcases p with ⟨acc, x⟩
    cases x with
    | balanced n op unit k fam =>
      simp only [Function.comp_apply, augNodeToData, eAugNodeData_elim, eAugNodeData_toSum,
        Sum.elim_inr, Sum.elim_inl, DagNode.outputsStepFast, DagCodeFamilySums.memberOutputSum,
        beq_iff_eq]
    | _ =>
      simp [augNodeToData, eAugNodeData_elim, eAugNodeData_toSum, DagNode.outputsStepFast,
        DagNode.outputsStep, DagCodeFamily.member, DagCodeFamilySums.memberOutputSum]
  have harityStep : ComputableInPolyTime
      (fun p : List ℕ × AugNode => p.2.aritySumStepFast (fun j => p.1.getD j 0))
      (encProd encL eAugNode) encNat := by
    have hcases := (eAugNodeData_elim_polyTime
      (unary_to_binary.comp (dagArity_unary_polyTime (fst' leaf)))
      (unary_to_binary.comp (dagArity_unary_polyTime (fst' member)))
      (binary_add' second first)
      (binary_add' first second)
      replicated
      parallelSum
      (const (encOut := encNat) 0)
      (const (encOut := encNat) 0)
      (augFamily_aritySum_polyTime (snd' family) (fst' family))
      ((binary_beq' count (const 0)).ite unit
        (binary_add' (augFamily_aritySum_polyTime members count) joins))
      (by
        have hc := snd encL encNat
        exact binary_mul' (const 4) hc)).comp node
    refine hcases.of_enc_eq fun p => ?_
    congr 1
    rcases p with ⟨acc, x⟩
    cases x with
    | balanced n op unit k fam =>
      simp only [Function.comp_apply, augNodeToData, eAugNodeData_elim, eAugNodeData_toSum,
        Sum.elim_inr, Sum.elim_inl, DagNode.aritySumStepFast, DagCodeFamilySums.memberAritySum,
        beq_iff_eq]
    | _ =>
      simp [augNodeToData, eAugNodeData_elim, eAugNodeData_toSum, DagNode.aritySumStepFast,
        DagNode.aritySumStep, DagCodeFamily.member, DagCodeFamilySums.memberAritySum]
  exact eDagCache_mk_polyTime
    (dagTable_nat_polyTime hD DagNode.sizeStepFast hsizeStep fun x acc B h =>
      (stepFast_size_le x acc B h).1)
    (dagTable_nat_polyTime hD DagNode.outputsStepFast houtStep fun x acc B h =>
      (stepFast_size_le x acc B h).2.1)
    (dagTable_nat_polyTime hD DagNode.aritySumStepFast harityStep fun x acc B h =>
      (stepFast_size_le x acc B h).2.2)

/-- A polynomial-time Boolean node step gives a polynomial-time table.
Each node adds exactly one bit, so no growth estimate for the step is needed. -/
theorem dagTable_bool_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {D : γ → AugDag} (hD : ComputableInPolyTime D encIn eAugDag)
    (step : AugNode → (ℕ → Bool) → Bool)
    (hstep : ComputableInPolyTime
      (fun p : List Bool × AugNode => step p.2 (fun j => p.1.getD j false))
      (encProd (encList encBool) eAugNode) encBool) :
    ComputableInPolyTime (fun z => (D z).table step false) encIn (encList encBool) := by
  simp only [table_eq_foldl]
  let encL := encList encBool
  have hns := augDag_nodes_polyTime hD
  have hfoldStep : ComputableInPolyTime
      (fun p : List Bool × AugNode => p.1 ++ [step p.2 (fun j => p.1.getD j false)])
      (encProd encL eAugNode) encL :=
    append' (fst encL eAugNode) (cons' hstep (const []))
  exact (foldl_spec
    (step := fun (acc : List Bool) (x : AugNode) =>
      acc ++ [step x fun j => acc.getD j false])
    hns (const []) hfoldStep
    (fun _ consumed acc => acc.length = consumed.length)
    (fun _ => rfl)
    (fun _ consumed acc _ _ h => by simp [h])
    (size := fun z => 3 * (encList eAugNode (D z).nodes).length)
    ((PolyBounded.const 3).mul hns.polyBounded_length)
    (fun z consumed acc hpref hlen => by
      have hcl : consumed.length ≤ (D z).nodes.length := by
        obtain ⟨t, ht⟩ := hpref; rw [← ht, List.length_append]; omega
      have hdl := list_length_le_encList eAugNode (D z).nodes
      have hl := length_encList_le_of_forall encBool acc 1
        (fun b _ => by cases b <;> simp [encBool])
      dsimp only [encL]
      omega)).1

theorem dag_allGates_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {D : γ → AugDag} (hD : ComputableInPolyTime D encIn eAugDag) :
    ComputableInPolyTime (fun z => (D z).allGates) encIn (encList encBool) := by
  let encL := encList encBool
  have hstep : ComputableInPolyTime
      (fun p : List Bool × AugNode => p.2.allGatesStep (fun j => p.1.getD j false))
      (encProd encL eAugNode) encBool := by
    have hcases := (eAugNodeData_elim_polyTime
      (by
        let encLf := encProd encNat encCode
        have hn := (fst encNat encCode).comp (snd encL encLf)
        have hos := (snd (encList encGate) (encList encNat)).comp
          ((snd encNat encCode).comp (snd encL encLf))
        exact allWithInput (test := fun p w => decide (p.2.1 ≤ w)) hos
          (binary_le' (hn.comp (fst (encProd encL encLf) encNat)) (snd _ _)))
      (by
        let encG := encProd encNat (encProd eAugFamily encNat)
        have hn := (fst _ _).comp (snd encL encG)
        have hfam := (fst _ _).comp ((snd _ _).comp (snd encL encG))
        have ht := (snd _ _).comp ((snd _ _).comp (snd encL encG))
        have hos := (snd (encList encGate) (encList encNat)).comp
          (augFamily_memberCode_polyTime hfam ht)
        exact allWithInput (test := fun p w => decide (p.2.1 ≤ w)) hos
          (binary_le' (hn.comp (fst (encProd encL encG) encNat)) (snd _ _)))
      (by
        let encC := encProd encNat (encProd encUnary encUnary)
        have hacc := fst encL encC
        have hd := (fst _ _).comp ((snd _ _).comp (snd encL encC))
        have hc := (snd _ _).comp ((snd _ _).comp (snd encL encC))
        exact bool_or' (listGetDWithInput hacc hd false) (listGetDWithInput hacc hc false))
      (by
        let encA := encProd encNat (encProd encUnary encUnary)
        have hacc := fst encL encA
        have hc := (fst _ _).comp ((snd _ _).comp (snd encL encA))
        have hd := (snd _ _).comp ((snd _ _).comp (snd encL encA))
        exact bool_and' (listGetDWithInput hacc hc false) (listGetDWithInput hacc hd false))
      (by
        let encR := encProd encNat (encProd encNat encUnary)
        have hacc := fst encL encR
        have hc := (snd _ _).comp ((snd _ _).comp (snd encL encR))
        exact listGetDWithInput hacc hc false)
      (by
        let encP := encProd encNat (encProd encNat (encProd encUnary encUnary))
        have hacc := fst encL encP
        have ha := (fst _ _).comp ((snd _ _).comp ((snd _ _).comp (snd encL encP)))
        have hb := (snd _ _).comp ((snd _ _).comp ((snd _ _).comp (snd encL encP)))
        exact bool_and' (listGetDWithInput hacc ha false) (listGetDWithInput hacc hb false))
      (by
        let encW := encProd encNat (encProd encNat eWireExpr)
        have hm := (fst _ _).comp ((snd _ _).comp (snd encL encW))
        exact binary_beq' hm (const 0))
      (by
        let encS := encProd encNat (encProd encNat eSubstExpr)
        have hm := (fst _ _).comp ((snd _ _).comp (snd encL encS))
        exact binary_beq' hm (const 0))
      (by
        let encPi := encProd encNat (encProd encNat eAugFamily)
        have hn := (fst _ _).comp (snd encL encPi)
        have hfam := (snd _ _).comp ((snd _ _).comp (snd encL encPi))
        exact augFamily_outputsAllGates_polyTime (m := fun p => p.2.2.1) hfam hn)
      (by
        let encB := encProd encNat (encProd encUnary (encProd encUnary (encProd encNat eAugFamily)))
        have hacc := fst encL encB
        have hn := (fst _ _).comp (snd encL encB)
        have hpl := (snd _ _).comp (snd encL encB)
        have hop := (fst _ _).comp hpl
        have hunit := (fst _ _).comp ((snd _ _).comp hpl)
        have hk := (fst _ _).comp ((snd _ _).comp ((snd _ _).comp hpl))
        have hfam := (snd _ _).comp ((snd _ _).comp ((snd _ _).comp hpl))
        have hos0 := (snd (encList encGate) (encList encNat)).comp
          (augFamily_memberCode_polyTime hfam (const 0))
        have hall0 := allWithInput (test := fun p w => decide (p.2.1 ≤ w)) hos0
          (binary_le' (hn.comp (fst (encProd encL encB) encNat)) (snd _ _))
        exact (binary_beq' hk (const 0)).ite (listGetDWithInput hacc hunit false)
          ((binary_beq' hk (const 1)).ite hall0 (listGetDWithInput hacc hop false)))
      (const true)).comp
      ((fst encL eAugNode).prod (augNodeToData_polyTime (snd encL eAugNode)))
    refine hcases.of_enc_eq fun p => ?_
    congr 1
    rcases p with ⟨acc, x⟩
    cases x with
    | balanced n op unit k fam =>
      simp only [Function.comp_apply, augNodeToData, eAugNodeData_elim, eAugNodeData_toSum,
        Sum.elim_inr, Sum.elim_inl, DagNode.allGatesStep, DagCodeFamily.member, beq_iff_eq]
    | _ =>
      simp [augNodeToData, eAugNodeData_elim, eAugNodeData_toSum, DagNode.allGatesStep,
        DagCodeFamily.member]
  exact dagTable_bool_polyTime hD DagNode.allGatesStep hstep

/-! #### `adviceGateSliceRange`, `adviceLinkSliceRange`, `augOutPreBound`, `augRemBound` -/

private theorem bindIndex {γ α : Type} {encIn : γ ↪ List Bool} {enc : α ↪ List Bool}
    {index : γ → Option ℕ} {next : γ × ℕ → Option α}
    (hi : ComputableInPolyTime index encIn (encOption encUnary))
    (hn : ComputableInPolyTime next (encProd encIn encUnary) (encOption enc)) :
    ComputableInPolyTime (fun z => (index z).bind fun i => next (z, i)) encIn (encOption enc) := by
  refine (optionElimPair hi (const none) hn).of_enc_eq fun z => ?_
  cases index z <;> rfl

private theorem compChild_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {D : γ → AugDag} {i : γ → ℕ} {pick : ℕ × ℕ → ℕ}
    (hD : ComputableInPolyTime D encIn eAugDag)
    (hi : ComputableInPolyTime i encIn encUnary)
    (hpick : ComputableInPolyTime pick (encProd encUnary encUnary) encUnary) :
    ComputableInPolyTime (fun z => compChild? (D z) pick (i z)) encIn (encOption encUnary) := by
  have hns := augDag_nodes_polyTime hD
  have hget : ComputableInPolyTime (fun z => (D z).nodes[i z]?) encIn (encOption eAugNode) := by
    fun_prop
  have hcases := optionElimPair hget (const (encOut := encOption encUnary) none)
    ((eAugNodeData_elim_polyTime
      (const none) (const none)
      ((optionSome encUnary).comp (hpick.comp
        ((snd encNat _).comp (snd encIn (encProd encNat (encProd encUnary encUnary))))))
      (const none) (const none) (const none) (const none) (const none) (const none)
      (const none) (const none)).comp
      ((fst encIn eAugNode).prod (augNodeToData_polyTime (snd encIn eAugNode))))
  refine hcases.of_enc_eq fun z => ?_
  unfold compChild?
  cases (D z).nodes[i z]? with
  | none => rfl
  | some x => cases x <;> rfl

private theorem parallelChildren_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {D : γ → AugDag} {i : γ → ℕ}
    (hD : ComputableInPolyTime D encIn eAugDag)
    (hi : ComputableInPolyTime i encIn encUnary) :
    ComputableInPolyTime (fun z => parallelChildren? (D z) (i z))
      encIn (encOption (encProd encUnary encUnary)) := by
  have hns := augDag_nodes_polyTime hD
  have hget : ComputableInPolyTime (fun z => (D z).nodes[i z]?) encIn (encOption eAugNode) := by
    fun_prop
  have hcases := optionElimPair hget (const (encOut := encOption (encProd encUnary encUnary)) none)
    ((eAugNodeData_elim_polyTime
      (const none) (const none) (const none) (const none) (const none)
      ((optionSome (encProd encUnary encUnary)).comp ((snd encNat _).comp
        ((snd encNat _).comp
          (snd encIn (encProd encNat (encProd encNat (encProd encUnary encUnary)))))))
      (const none) (const none) (const none) (const none) (const none)).comp
      ((fst encIn eAugNode).prod (augNodeToData_polyTime (snd encIn eAugNode))))
  refine hcases.of_enc_eq fun z => ?_
  unfold parallelChildren?
  cases (D z).nodes[i z]? with
  | none => rfl
  | some x => cases x <;> rfl

private theorem sortTraceChildren_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {D : γ → AugDag} {node : γ → ℕ}
    (hD : ComputableInPolyTime D encIn eAugDag)
    (hnode : ComputableInPolyTime node encIn encUnary) :
    ComputableInPolyTime (fun z => sortTraceChildren (D z) (node z))
      encIn (encOption (encProd encUnary encUnary)) := by
  have h₁ := hD.comp (fst encIn encUnary)
  have h₂ := h₁.comp (fst _ encUnary)
  have h₃ := h₂.comp (fst _ encUnary)
  exact bindIndex (compChild_polyTime hD hnode (snd _ _))
    (bindIndex (compChild_polyTime h₁ (snd _ _) (snd _ _))
      (bindIndex (compChild_polyTime h₂ (snd _ _) (snd _ _))
        (parallelChildren_polyTime h₃ (snd _ _))))

private theorem sortTraceOfAtc_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {D : γ → AugDag} {atc : γ → ℕ}
    (hD : ComputableInPolyTime D encIn eAugDag)
    (hatc : ComputableInPolyTime atc encIn encUnary) :
    ComputableInPolyTime (fun z => sortTraceOfAtc (D z) (atc z)) encIn (encOption encUnary) := by
  have h₁ := hD.comp (fst encIn encUnary)
  have h₂ := h₁.comp (fst _ encUnary)
  have h₃ := h₂.comp (fst _ encUnary)
  exact bindIndex (compChild_polyTime hD hatc (fst _ _))
    (bindIndex (compChild_polyTime h₁ (snd _ _) (snd _ _))
      (bindIndex (compChild_polyTime h₂ (snd _ _) (snd _ _))
        (compChild_polyTime h₃ (snd _ _) (snd _ _))))

/-- Iterative step for `findLeafForGate` / `findLeafForArg` parameterized by `tbl`. -/
private def findLeafStep (par : AugDag × List ℕ) (st : (ℕ × ℕ) × (ℕ × ℕ)) :
    (ℕ × ℕ) × (ℕ × ℕ) :=
  let D := par.1
  let tbl := par.2
  let d := st.1.1
  let node := st.1.2
  let g := st.2.1
  let acc := st.2.2
  match d with
  | 0 => ((0, node), (g, acc))
  | 1 => ((0, node), (0, acc + if g = 0 then 0 else 1))
  | d' + 2 =>
    match sortTraceChildren D node with
    | none => ((0, node), (0, acc))
    | some (l, r) =>
      let sL := tbl.getD l 0
      let sR := tbl.getD r 0
      if g ≤ sL then ((d' + 1, l), (g, acc))
      else if g ≤ sL + sR then ((d' + 1, r), (g - sL, acc + 2 ^ d'))
      else ((0, node), (0, acc + 2 ^ (d' + 1)))

private theorem findLeafStep_fixed (par : AugDag × List ℕ) (node g acc : ℕ) :
    ∀ k, (findLeafStep par)^[k] ((0, node), (g, acc)) = ((0, node), (g, acc)) :=
  iterate_fixed _ rfl

private theorem countSortLeaves_eq_iter (D : AugDag) (tbl : List ℕ) :
    ∀ d node g acc,
      ((findLeafStep (D, tbl))^[d] ((d, node), (g, acc))).2.2 =
        acc + countSortLeaves (sortTraceChildren D) (fun i => tbl.getD i 0) d node g
  | 0, _, _, _ => by simp [countSortLeaves]
  | 1, node, g, acc => by simp [findLeafStep, countSortLeaves]
  | d + 2, node, g, acc => by
    rw [Function.iterate_succ_apply]
    simp only [findLeafStep, countSortLeaves]
    cases h : sortTraceChildren D node with
    | none => simp [findLeafStep_fixed]
    | some lr =>
      rcases lr with ⟨l, r⟩
      dsimp only
      by_cases h1 : g ≤ tbl.getD l 0
      · simp only [h1, ↓reduceIte]
        exact countSortLeaves_eq_iter D tbl (d + 1) l g acc
      · simp only [h1, ↓reduceIte]
        by_cases h2 : g ≤ tbl.getD l 0 + tbl.getD r 0
        · simp only [h2, ↓reduceIte]
          rw [countSortLeaves_eq_iter D tbl (d + 1) r (g - tbl.getD l 0) (acc + 2 ^ d)]
          omega
        · simp only [h2, ↓reduceIte, findLeafStep_fixed]

private theorem countSortLeaves_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {D : γ → AugDag} {tbl : γ → List ℕ} {d node g : γ → ℕ}
    (hD : ComputableInPolyTime D encIn eAugDag)
    (htbl : ComputableInPolyTime tbl encIn (encList encNat))
    (hd : ComputableInPolyTime d encIn encUnary)
    (hnode : ComputableInPolyTime node encIn encUnary)
    (hg : ComputableInPolyTime g encIn encNat) :
    ComputableInPolyTime (fun z => countSortLeaves (sortTraceChildren (D z))
      (fun i => (tbl z).getD i 0) (d z) (node z) (g z)) encIn encNat := by
  let encPar := encProd eAugDag (encList encNat)
  let encSt := encProd (encProd encUnary encUnary) (encProd encNat encNat)
  let encQ := encProd encPar encSt
  have hstep : ComputableInPolyTime
      (fun q : (AugDag × List ℕ) × ((ℕ × ℕ) × (ℕ × ℕ)) => findLeafStep q.1 q.2)
      encQ encSt := by
    have hDP := (fst _ _).comp (fst encPar encSt)
    have htblP := (snd _ _).comp (fst encPar encSt)
    have hdP := (fst _ _).comp ((fst _ _).comp (snd encPar encSt))
    have hnodeP := (snd _ _).comp ((fst _ _).comp (snd encPar encSt))
    have hgP := (fst _ _).comp ((snd _ _).comp (snd encPar encSt))
    have haccP := (snd _ _).comp ((snd _ _).comp (snd encPar encSt))
    have h0 := unary_le' hdP (const 0)
    have h1 := unary_le' hdP (const 1)
    have hcase1 : ComputableInPolyTime
        (fun q : (AugDag × List ℕ) × ((ℕ × ℕ) × (ℕ × ℕ)) =>
          ((0, q.2.1.2), (0, q.2.2.2 + if q.2.2.1 = 0 then 0 else 1))) encQ encSt := by
      have hb : ComputableInPolyTime
          (fun q : (AugDag × List ℕ) × ((ℕ × ℕ) × (ℕ × ℕ)) =>
            if q.2.2.1 = 0 then (0 : ℕ) else 1) encQ encNat :=
        ((binary_beq' hgP (const 0)).ite (const (encOut := encNat) 0) (const 1)).of_enc_eq fun q =>
          by congr 1; simp [beq_iff_eq]
      exact ((const (encOut := encUnary) 0).prod hnodeP).prod
        ((const (encOut := encNat) 0).prod (binary_add' haccP hb))
    have hch := sortTraceChildren_polyTime hDP hnodeP
    have hcase2 := optionElimPair hch
      (((const (encOut := encUnary) 0).prod hnodeP).prod
        ((const (encOut := encNat) 0).prod haccP)) (by
      let encC := encProd encQ (encProd encUnary encUnary)
      have hq := fst encQ (encProd encUnary encUnary)
      have hl := (fst encUnary encUnary).comp (snd encQ (encProd encUnary encUnary))
      have hr := (snd encUnary encUnary).comp (snd encQ (encProd encUnary encUnary))
      have hsL := listGetDWithInput (htblP.comp hq) hl 0
      have hsR := listGetDWithInput (htblP.comp hq) hr 0
      have hg' := hgP.comp hq
      have hacc' := haccP.comp hq
      have hd' := unary_sub' (hdP.comp hq) (const 2)
      have hd'1 := unary_add' hd' (const 1)
      exact ite_decide (binary_le' hg' hsL)
        ((hd'1.prod hl).prod (hg'.prod hacc'))
        (ite_decide (binary_le' hg' (binary_add' hsL hsR))
          ((hd'1.prod hr).prod
            ((binary_sub' hg' hsL).prod (binary_add' hacc' (binary_two_pow.comp hd'))))
          (((const (encOut := encUnary) 0).prod (hnodeP.comp hq)).prod
            ((const (encOut := encNat) 0).prod
              (binary_add' hacc' (binary_two_pow.comp hd'1))))))
    have h := ite_decide h0 (snd encPar encSt) (ite_decide h1 hcase1 hcase2)
    refine h.of_enc_eq fun q => ?_
    congr 1
    rcases q with ⟨⟨D, tbl⟩, ⟨⟨d', node'⟩, ⟨g', acc'⟩⟩⟩
    rcases d' with _ | _ | d''
    · rfl
    · simp only [findLeafStep, Function.comp_apply, show ¬ (1 : ℕ) ≤ 0 by decide, ↓reduceIte,
        le_refl]
    · simp only [findLeafStep, Function.comp_apply, show ¬ d'' + 2 ≤ 0 by omega,
        show ¬ d'' + 2 ≤ 1 by omega, ↓reduceIte]
      cases h : sortTraceChildren D node' with
      | none => rfl
      | some lr =>
        rcases lr with ⟨l, r⟩
        simp only [Option.elim_some]
        have hdsub : d'' + 2 - 2 = d'' := by omega
        rw [hdsub]
  have hinit : ComputableInPolyTime (fun z => ((d z, node z), (g z, 0))) encIn encSt :=
    (hd.prod hnode).prod (hg.prod (const 0))
  have hiter := (iterateWith_spec (step := findLeafStep) (hD.prod htbl) hd hinit hstep
    (fun z s st =>
      st.1.1 ≤ d z ∧ st.1.2 ≤ max (node z) (encList eAugNode (D z).nodes).length ∧
      st.2.1 ≤ g z ∧ st.2.2 ≤ s * 2 ^ d z)
    (fun _ => ⟨le_rfl, le_max_left _ _, le_rfl, by simp⟩)
    (fun z s st _ ⟨h1, h2, h3, h4⟩ => by
      rcases st with ⟨⟨d', node'⟩, ⟨g', acc'⟩⟩
      dsimp only at h1 h2 h3 h4 ⊢
      rcases d' with _ | _ | d''
      · dsimp only [findLeafStep]
        exact ⟨by omega, h2, h3, h4.trans (Nat.mul_le_mul_right _ (by omega))⟩
      · dsimp only [findLeafStep]
        refine ⟨Nat.zero_le _, h2, Nat.zero_le _, ?_⟩
        have h1pow : 1 ≤ 2 ^ d z := Nat.one_le_two_pow
        have : (s + 1) * 2 ^ d z = s * 2 ^ d z + 2 ^ d z := by ring
        split_ifs <;> omega
      · dsimp only [findLeafStep]
        cases hch : sortTraceChildren (D z) node' with
        | none =>
          exact ⟨Nat.zero_le _, h2, Nat.zero_le _, h4.trans (Nat.mul_le_mul_right _ (by omega))⟩
        | some lr =>
          rcases lr with ⟨l, r⟩
          have hlr : l ≤ (encList eAugNode (D z).nodes).length ∧
              r ≤ (encList eAugNode (D z).nodes).length := by
            obtain ⟨_, _, _, _, _, _, _, _, hp⟩ := sortTraceChildren_path hch
            have hfields := (payload_le_length_eAugNode _).trans
              (length_le_encList_of_mem eAugNode (List.mem_of_getElem? hp))
            dsimp only at hfields
            omega
          have hp1 : 2 ^ d'' ≤ 2 ^ d z := Nat.pow_le_pow_right (by decide) (by omega)
          have hp2 : 2 ^ (d'' + 1) ≤ 2 ^ d z := Nat.pow_le_pow_right (by decide) (by omega)
          have hmul : (s + 1) * 2 ^ d z = s * 2 ^ d z + 2 ^ d z := by ring
          dsimp only
          split_ifs
          · dsimp only
            exact ⟨by omega, le_trans hlr.1 (le_max_right _ _), h3,
              h4.trans (Nat.mul_le_mul_right _ (Nat.le_succ s))⟩
          · dsimp only
            exact ⟨by omega, le_trans hlr.2 (le_max_right _ _), le_trans (Nat.sub_le _ _) h3,
              by omega⟩
          · dsimp only; exact ⟨Nat.zero_le _, h2, Nat.zero_le _, by omega⟩)
    (size := fun z =>
      let N := node z + (encList eAugNode (D z).nodes).length
      2 * (2 * d z + N + 1) + (2 * (encNat (g z)).length + (2 * d z + 2) + 1) + 1)
    (by
      have hdPB := hd.polyBounded
      have hnodePB := hnode.polyBounded
      have hN := hnodePB.add (augDag_nodes_polyTime hD).polyBounded_length
      exact ((((PolyBounded.const 2).mul (((PolyBounded.const 2).mul hdPB).add hN |>.add
        (PolyBounded.const 1))).add (((PolyBounded.const 2).mul hg.polyBounded_length).add
        (((PolyBounded.const 2).mul hdPB).add (PolyBounded.const 2)) |>.add
        (PolyBounded.const 1))).add (PolyBounded.const 1)))
    (fun z s st hs ⟨h1, h2, h3, h4⟩ => by
      have hgs : st.2.1.size ≤ (g z).size := Nat.size_le_size h3
      have has : st.2.2.size ≤ 2 * d z + 2 := by
        have hle : st.2.2 ≤ d z * 2 ^ d z := h4.trans (Nat.mul_le_mul_right _ hs)
        have h1' := (Nat.size_le_size hle).trans (size_mul_le (d z) (2 ^ d z))
        have h2' : (d z).size ≤ d z := Nat.size_le.2 Nat.lt_two_pow_self
        have h3' := size_two_pow_le (d z)
        omega
      enc_len [encSt, length_encNat_eq_size])).1
  have hcount := (snd encNat encNat).comp
    ((snd (encProd encUnary encUnary) (encProd encNat encNat)).comp hiter)
  refine hcount.of_enc_eq fun z => ?_
  congr 1
  simpa using (countSortLeaves_eq_iter (D z) (tbl z) (d z) (node z) (g z) 0).symm

private theorem adviceSliceRange_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {D : γ → AugDag} {tbl : γ → List ℕ} {subIdx adviceLen t lo cnt off : γ → ℕ}
    (hD : ComputableInPolyTime D encIn eAugDag)
    (htbl : ComputableInPolyTime tbl encIn (encList encNat))
    (hsub : ComputableInPolyTime subIdx encIn encUnary)
    (hadv : ComputableInPolyTime adviceLen encIn encNat)
    (ht : ComputableInPolyTime t encIn encNat)
    (hlo : ComputableInPolyTime lo encIn encNat)
    (hcnt : ComputableInPolyTime cnt encIn encNat)
    (hoff : ComputableInPolyTime off encIn encNat) (back : ℕ) :
    ComputableInPolyTime (fun z => adviceSliceRange (D z)
      (countSortLeaves (sortTraceChildren (D z)) (fun i => (tbl z).getD i 0))
      (off z) back (subIdx z) (adviceLen z) (t z) (lo z) (cnt z))
      encIn (encProd encNat encNat) := by
  have hd := binary_clog_two.comp (binary_add' hadv ht)
  have hZ := binary_sub' (binary_two_pow.comp hd) (binary_add' hadv ht)
  have hatc := unary_add' (unary_add' hsub (const 12)) (unary_mul.comp ((const 39).prod hd))
  have hst := optionGetDWithInput (sortTraceOfAtc_polyTime hD hatc) (const (encOut := encUnary) 0)
  have hqLo := binary_sub' (countSortLeaves_polyTime hD htbl hd hst
    (binary_add' (binary_sub' hlo hoff) (const 1))) (const back)
  have hqHi := countSortLeaves_polyTime hD htbl hd hst (binary_sub' (binary_add' hlo hcnt) hoff)
  have hbase := binary_min' hadv (binary_sub' (binary_mul' (const 2) hqLo) hZ)
  have hhi := binary_min' hadv (binary_sub' (binary_mul' (const 2) hqHi) hZ)
  exact hbase.prod (binary_sub' hhi hbase)

theorem adviceGateSliceRange_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {D : γ → AugDag} {K : γ → DagCache} {subIdx adviceLen t gLo cnt : γ → ℕ}
    (hD : ComputableInPolyTime D encIn eAugDag)
    (hK : ComputableInPolyTime K encIn eDagCache)
    (hsub : ComputableInPolyTime subIdx encIn encUnary)
    (hadv : ComputableInPolyTime adviceLen encIn encNat)
    (ht : ComputableInPolyTime t encIn encNat)
    (hgLo : ComputableInPolyTime gLo encIn encNat)
    (hcnt : ComputableInPolyTime cnt encIn encNat) :
    ComputableInPolyTime
      (fun z => adviceGateSliceRange (D z) (K z) (subIdx z) (adviceLen z) (t z) (gLo z) (cnt z))
      encIn (encProd encNat encNat) := by
  have hsizes := eDagCache_sizes_polyTime hK
  exact adviceSliceRange_polyTime hD hsizes hsub hadv ht hgLo hcnt
    (binary_add' (listGetDWithInput hsizes (unary_sub' hsub (const 3)) 0) (const 2)) 1

theorem adviceLinkSliceRange_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {D : γ → AugDag} {K : γ → DagCache} {subIdx adviceLen t kLo cnt : γ → ℕ}
    (hD : ComputableInPolyTime D encIn eAugDag)
    (hK : ComputableInPolyTime K encIn eDagCache)
    (hsub : ComputableInPolyTime subIdx encIn encUnary)
    (hadv : ComputableInPolyTime adviceLen encIn encNat)
    (ht : ComputableInPolyTime t encIn encNat)
    (hkLo : ComputableInPolyTime kLo encIn encNat)
    (hcnt : ComputableInPolyTime cnt encIn encNat) :
    ComputableInPolyTime
      (fun z => adviceLinkSliceRange (D z) (K z) (subIdx z) (adviceLen z) (t z) (kLo z) (cnt z))
      encIn (encProd encNat encNat) := by
  have har := eDagCache_arities_polyTime hK
  exact adviceSliceRange_polyTime hD har hsub hadv ht hkLo hcnt
    (listGetDWithInput har (unary_sub' hsub (const 3)) 0) 2

private theorem rawCodeOutputs_length_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {cd : γ → RawCode} (hcd : ComputableInPolyTime cd encIn encCode) :
    ComputableInPolyTime (fun x => (cd x).2.length) encIn encUnary :=
  (length_list encNat).comp (snd' hcd)

private theorem actionClockOutPreBound_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {L : γ → ClockLeaves} {r w : γ → ℕ}
    (hL : ComputableInPolyTime L encIn eClockLeaves)
    (hr : ComputableInPolyTime r encIn encUnary)
    (hw : ComputableInPolyTime w encIn encUnary) :
    ComputableInPolyTime (fun x => actionClockOutPreBound (L x) (r x) (w x)) encIn encUnary := by
  unfold actionClockOutPreBound aluWidth
  have haddrCode := rawCodeOutputs_length_polyTime (eClockLeaves_addrCode_polyTime hL)
  have hfamilyCode := rawCodeOutputs_length_polyTime (eClockLeaves_familyCode_polyTime hL)
  have haluCode := rawCodeOutputs_length_polyTime (eClockLeaves_aluCode_polyTime hL)
  dsimp only
  fun_prop

private theorem actionClockArgPrevBound_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {L : γ → ClockLeaves} {r w t : γ → ℕ}
    (hL : ComputableInPolyTime L encIn eClockLeaves)
    (hr : ComputableInPolyTime r encIn encUnary)
    (hw : ComputableInPolyTime w encIn encUnary)
    (ht : ComputableInPolyTime t encIn encNat) :
    ComputableInPolyTime (fun x => actionClockArgPrevBound (L x) (r x) (w x) (t x))
      encIn encUnary := by
  unfold actionClockArgPrevBound aluWidth
  have hkp := pcBits_polyTime (eClockLeaves_progLen_polyTime hL)
  have hd := batchLookupDepth_polyTime ht hkp
  have haddrCode := rawCodeOutputs_length_polyTime (eClockLeaves_addrCode_polyTime hL)
  dsimp only
  fun_prop

private theorem eventCircuitryOutPreBound_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {L : γ → ClockLeaves} {r w k : γ → ℕ}
    (hL : ComputableInPolyTime L encIn eClockLeaves)
    (hr : ComputableInPolyTime r encIn encUnary)
    (hw : ComputableInPolyTime w encIn encUnary)
    (hk : ComputableInPolyTime k encIn encUnary) :
    ComputableInPolyTime (fun x => eventCircuitryOutPreBound (L x) (r x) (w x) (k x))
      encIn encUnary := by
  unfold eventCircuitryOutPreBound rowWidth actionWidth packetWidth
  have hBact := actionClockOutPreBound_polyTime hL hr hw
  have hallInputsCode := rawCodeOutputs_length_polyTime (eClockLeaves_allInputsCode_polyTime hL)
  have hselCode := rawCodeOutputs_length_polyTime (eClockLeaves_selCode_polyTime hL)
  have hcmpCode := rawCodeOutputs_length_polyTime (eClockLeaves_cmpCode_polyTime hL)
  have hemitCode := rawCodeOutputs_length_polyTime (eClockLeaves_emitCode_polyTime hL)
  dsimp only
  fun_prop

private theorem eventCircuitryArgPrevBound_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {L : γ → ClockLeaves} {r w k t : γ → ℕ}
    (hL : ComputableInPolyTime L encIn eClockLeaves)
    (hr : ComputableInPolyTime r encIn encUnary)
    (hw : ComputableInPolyTime w encIn encUnary)
    (hk : ComputableInPolyTime k encIn encUnary)
    (ht : ComputableInPolyTime t encIn encNat) :
    ComputableInPolyTime (fun x => eventCircuitryArgPrevBound (L x) (r x) (w x) (k x) (t x))
      encIn encUnary := by
  unfold eventCircuitryArgPrevBound rowWidth actionWidth packetWidth
  have hBact := actionClockOutPreBound_polyTime hL hr hw
  have hCact := actionClockArgPrevBound_polyTime hL hr hw ht
  have hallInputsCode := rawCodeOutputs_length_polyTime (eClockLeaves_allInputsCode_polyTime hL)
  have hselCode := rawCodeOutputs_length_polyTime (eClockLeaves_selCode_polyTime hL)
  dsimp only
  fun_prop

/-- Unary `augOutPreBound` (polynomial in `|ClockLeaves|, r, w, log t`). -/
theorem augOutPreBound_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {origL writL : γ → ClockLeaves} {r w n t pc : γ → ℕ}
    (horig : ComputableInPolyTime origL encIn eClockLeaves)
    (hwrit : ComputableInPolyTime writL encIn eClockLeaves)
    (hr : ComputableInPolyTime r encIn encUnary)
    (hw : ComputableInPolyTime w encIn encUnary)
    (hn : ComputableInPolyTime n encIn encNat)
    (ht : ComputableInPolyTime t encIn encNat)
    (hpc : ComputableInPolyTime pc encIn encNat) :
    ComputableInPolyTime
      (fun z => augOutPreBound (origL z) (writL z) (r z) (w z) (n z) (t z) (pc z))
      encIn encUnary := by
  unfold augOutPreBound
  have hW := unary_add' hw (const 1)
  have hkOrig := busWidth_polyTime hr hW hpc ht
  have hu := writerTicks_polyTime (unary_to_binary.comp hW) hn ht
  have hkWriter := busWidth_polyTime (const (encOut := encUnary) 40) hW (const 0) hu
  have hBo := unary_mul' (eventCircuitryOutPreBound_polyTime horig hr hW hkOrig) (const 2)
  have hBw := eventCircuitryOutPreBound_polyTime hwrit (const (encOut := encUnary) 40) hW hkWriter
  exact unary_mul' (unary_add' (unary_add' hBo hBw) (const 1)) (const 2)

/-- Unary `augRemBound` (polynomial in `|ClockLeaves|, r, w, log(adviceLen + t + n)`). -/
theorem augRemBound_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {origL writL : γ → ClockLeaves} {r w n t pc adviceLen : γ → ℕ}
    (horig : ComputableInPolyTime origL encIn eClockLeaves)
    (hwrit : ComputableInPolyTime writL encIn eClockLeaves)
    (hr : ComputableInPolyTime r encIn encUnary)
    (hw : ComputableInPolyTime w encIn encUnary)
    (hn : ComputableInPolyTime n encIn encNat)
    (ht : ComputableInPolyTime t encIn encNat)
    (hpc : ComputableInPolyTime pc encIn encNat)
    (hadv : ComputableInPolyTime adviceLen encIn encNat) :
    ComputableInPolyTime
      (fun z => augRemBound (origL z) (writL z) (r z) (w z) (n z) (t z) (pc z) (adviceLen z))
      encIn encUnary := by
  unfold augRemBound probeWidth
  have hW := unary_add' hw (const 1)
  have hWB := unary_to_binary.comp hW
  have hkOrig := busWidth_polyTime hr hW hpc ht
  have hu := writerTicks_polyTime hWB hn ht
  have hkWriter := busWidth_polyTime (const (encOut := encUnary) 40) hW (const 0) hu
  have hnReads := bitCount_polyTime hWB hn ht
  have hBorigClk := eventCircuitryOutPreBound_polyTime horig hr hW hkOrig
  have hCorigClk := eventCircuitryArgPrevBound_polyTime horig hr hW hkOrig ht
  have hdAdv := binary_clog_two.comp (binary_add' hadv ht)
  have hW1 := unary_add' hW (const 1)
  have hRWadv := unary_add' (unary_add' hW1 hdAdv)
    (unary_add' (unary_add' hW1 (unary_add' hW hW)) (const 1))
  have hCatc := unary_add' (unary_mul' (unary_mul' (const 4) hRWadv)
    (unary_add' (unary_mul' (const 49) hdAdv) (const 80))) (const 2)
  have hpw := unary_add' (unary_add' hW1 hW) (const 1)
  have hCappAdv := unary_add' (unary_mul' hpw hCatc) (const 4)
  have hBo := unary_mul' hBorigClk (const 2)
  have hCo := unary_add' (unary_add' (const 1) (unary_mul' hBorigClk hCappAdv)) hCorigClk
  have hBw := eventCircuitryOutPreBound_polyTime hwrit (const (encOut := encUnary) 40) hW hkWriter
  have hCw := eventCircuitryArgPrevBound_polyTime hwrit (const (encOut := encUnary) 40) hW
    hkWriter hu
  have hBclk := unary_add' (unary_add' hBo hBw) (const 1)
  have hCclk := unary_add' (unary_add' hCo hCw) (const 9)
  have hrawW := unary_add' (unary_add' hW1 hW) (const 1)
  have hdW := binary_clog_two.comp
    (binary_add' (binary_add' (binary_mul' ht (const 3)) hu) hnReads)
  have hRWw := unary_add' (unary_add' hW1 hdW)
    (unary_add' (unary_add' hW1 (unary_add' hW hW)) (const 1))
  have hCwChk := unary_add' (unary_mul' (unary_add' (const 2) hrawW)
    (unary_add' (unary_mul' (unary_add' (const 1) hrawW)
      (unary_add' (unary_mul' (unary_mul' (const 4) hRWw)
        (unary_add' (unary_mul' (const 49) hdW) (const 80))) (const 2)))
      (const 2))) (const 2)
  have hCappW := unary_add' (unary_mul' (unary_add' (const 4) hpw) hCwChk) (const 4)
  exact unary_add' (unary_add' (const 1) (unary_mul' hBclk hCappW)) hCclk

end Cslib.WordRAM.RegisterTrace.Compiler.DagPolyTime
