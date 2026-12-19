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
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import all CslibFrontier.Computability.WordRAM.Trace.AugmentedPublicGraph
import all CslibFrontier.Computability.WordRAM.Trace.PublicSlotTape
import all CslibFrontier.Computability.WordRAM.Trace.JobChunks
import all CslibFrontier.Computability.WordRAM.Trace.BroadcastSourceCode
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.EncLen

/-!
# Polynomial-time `AugDag` construction, cache, all-gates, and bound queries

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
* `augOutPreBound_polyTime` and `augRemBound_polyTime`.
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
open bitonicSortTraceCircuit (comparator)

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
  fun_prop

theorem bitCount_polyTime {w n t : γ → ℕ}
    (hw : ComputableInPolyTime w encIn encNat)
    (hn : ComputableInPolyTime n encIn encNat)
    (ht : ComputableInPolyTime t encIn encNat) :
    ComputableInPolyTime (fun x => StreamPipeline.bitCount (w x) (n x) (t x)) encIn encNat := by
  unfold StreamPipeline.bitCount processorCount
  fun_prop

theorem writerBase_polyTime {r w t : γ → ℕ}
    (hr : ComputableInPolyTime r encIn encNat)
    (hw : ComputableInPolyTime w encIn encNat)
    (ht : ComputableInPolyTime t encIn encNat) :
    ComputableInPolyTime (fun x => writerBase (r x) (w x) (t x)) encIn encNat := by
  unfold writerBase writerInput commandSource outputWidth probeWidth
  fun_prop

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
      encIn encCode :=
  bitonicSortTraceCircuit.comparator_uniform (key := fun x => Fin.castAdd (p x))
    up (unary_add' hk hp) hk (Circuit.computableInPolyTime_withFinUnary_val_binary id')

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
  refine bitonicSortTraceCircuit.comparator_uniform (key := fun x =>
    routeValuesCircuit.matchingSelector (Fin.castSucc : Fin (k x) → Fin (k x + 1))
      (Fin.last (k x)) (width x)) up (unary_add' hk1 hw) hk1 ?_
  let ekey := Circuit.encWithFinUnary encIn (fun x => k x + 1)
  refine (Circuit.computableInPolyTime_withFinUnary_val_binary
    (id' (encIn := ekey))).of_enc_eq fun ⟨x, j⟩ => ?_
  congr 1
  refine Fin.lastCases ?_ (fun i => ?_) j <;> simp [routeValuesCircuit.matchingSelector]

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

attribute [local fun_prop] wireExpr_idE_polyTime wireExpr_affine_polyTime wireExpr_digits_polyTime
  wireExpr_cond_polyTime wireExpr_comp_polyTime wireExpr_shiftE_polyTime
  wireExpr_divE_polyTime wireExpr_modE_polyTime substExpr_inp_polyTime
  substExpr_const_polyTime substExpr_bit_polyTime substExpr_adv_polyTime
  substExpr_bitLsb_polyTime substExpr_advLsb_polyTime substExpr_cond_polyTime
  substExpr_bind_polyTime pcBits_polyTime

section ConcreteExprs

variable {γ : Type} {encIn : γ ↪ List Bool}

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

-- One scan bit prepends two conditional tokens and two shifts. The accumulated
-- expression occurs once, so its length cancels from this growth estimate.
private theorem scansStep_growth (count width : ℕ) (st : ℕ × WireExpr) :
    (encProd encUnary eWireExpr (scansStep (count, width) st)).length ≤
      (encProd encUnary eWireExpr st).length + 20 * ((encNat count).length + width + 20) := by
  rcases st with ⟨k, acc⟩
  have hshift (j : ℕ) (hj : j ≤ width) : (j * count).size ≤ width + count.size :=
    (Nat.size_mul_le _ _).trans (Nat.add_le_add_right ((Nat.size_le_self _).trans hj) _)
  have hbit := hshift _ (Nat.sub_le width (k + 1))
  have hwidth := hshift width le_rfl
  have hdouble := Nat.size_mul_le 2 count
  have hone : (1 : ℕ).size = 1 := rfl
  have htwo : (2 : ℕ).size = 2 := rfl
  enc_len [scansStep, eWireExpr, Function.Embedding.coeFn_mk, WireExpr.shiftE, wireToFlat,
    encList_append, eWireTok_apply, eWireTok_toSum, length_encNat_eq_size, Nat.size_zero]

private theorem scansWireExpr_polyTime {count width : γ → ℕ}
    (hc : ComputableInPolyTime count encIn encNat)
    (hw : ComputableInPolyTime width encIn encUnary) :
    ComputableInPolyTime (fun x => scansWireExpr (count x) (width x) (width x))
      encIn eWireExpr := by
  let encPar := encProd encNat encUnary
  let encSt := encProd encUnary eWireExpr
  have hstep : ComputableInPolyTime (fun q : (ℕ × ℕ) × (ℕ × WireExpr) => scansStep q.1 q.2)
      (encProd encPar encSt) encSt := by
    unfold scansStep
    have hrem : ComputableInPolyTime (fun q : (ℕ × ℕ) × (ℕ × WireExpr) => q.2.1)
        (encProd encPar encSt) encUnary := (snd encPar encSt).fst'
    have hwP : ComputableInPolyTime (fun q : (ℕ × ℕ) × (ℕ × WireExpr) => q.1.2)
        (encProd encPar encSt) encUnary := (fst encPar encSt).snd'
    have hbit : ComputableInPolyTime (fun q : (ℕ × ℕ) × (ℕ × WireExpr) => q.1.2 - (q.2.1 + 1))
        (encProd encPar encSt) encNat :=
      unary_to_binary.comp (unary_sub' hwP (unary_add' hrem (const 1)))
    have hwB : ComputableInPolyTime (fun q : (ℕ × ℕ) × (ℕ × WireExpr) => q.1.2)
        (encProd encPar encSt) encNat := unary_to_binary.comp hwP
    fun_prop
  have hiter := iterateWith_of_bounded_growth (step := scansStep) (hc.prod hw) hw
    ((const (encOut := encUnary) 0).prod wireExpr_idE_polyTime) hstep (by growth_poly)
    (fun x => scansStep_growth (count x) (width x))
  exact ((snd encUnary eWireExpr).comp hiter).of_enc_eq fun x => by
    simp only [Function.comp_apply, scansStep_iter]

private theorem broadcastOutputExpr_polyTime {count hdr width : γ → ℕ}
    (hc : ComputableInPolyTime count encIn encNat)
    (hhw : ComputableInPolyTime hdr encIn encNat)
    (hwidth : ComputableInPolyTime width encIn encNat) :
    ComputableInPolyTime (fun x => broadcastOutputExpr (count x) (hdr x) (width x))
      encIn eWireExpr := by
  unfold broadcastOutputExpr
  refine ite_decide (decide_eq_binary_polyTime hc (const 0)) wireExpr_idE_polyTime ?_
  fun_prop

private theorem answerWiringExpr_polyTime {h width : γ → ℕ}
    (hh : ComputableInPolyTime h encIn encNat)
    (hw : ComputableInPolyTime width encIn encNat) :
    ComputableInPolyTime (fun x => answerWiringExpr (h x) (width x)) encIn eWireExpr := by
  unfold answerWiringExpr
  refine ite_decide (decide_eq_binary_polyTime hw (const 0)) wireExpr_idE_polyTime ?_
  fun_prop

private theorem rowPinsExpr_polyTime {q n ticks : γ → ℕ}
    (hq : ComputableInPolyTime q encIn encNat)
    (hn : ComputableInPolyTime n encIn encNat)
    (ht : ComputableInPolyTime ticks encIn encNat) :
    ComputableInPolyTime (fun x => DagWires.rowPinsExpr (q x) (n x) (ticks x)) encIn eWireExpr := by
  unfold DagWires.rowPinsExpr
  fun_prop

private theorem writerSourceExpr_polyTime {r w t : γ → ℕ}
    (hr : ComputableInPolyTime r encIn encNat)
    (hw : ComputableInPolyTime w encIn encNat)
    (ht : ComputableInPolyTime t encIn encNat) :
    ComputableInPolyTime (fun x => DagWires.writerSourceExpr (r x) (w x) (t x))
      encIn eWireExpr := by
  unfold DagWires.writerSourceExpr probeWidth outputWidth
  fun_prop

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
  fun_prop

@[local fun_prop]
private theorem recordExpr_polyTime {d a w : γ → ℕ}
    (hd : ComputableInPolyTime d encIn encNat)
    (ha : ComputableInPolyTime a encIn encNat)
    (hw : ComputableInPolyTime w encIn encNat) :
    ComputableInPolyTime (fun x => DagWires.recordExpr (d x) (a x) (w x)) encIn eSubstExpr := by
  unfold DagWires.recordExpr
  fun_prop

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
  fun_prop

private theorem readTraceExpr_polyTime {a w u base : γ → ℕ}
    (ha : ComputableInPolyTime a encIn encNat)
    (hw : ComputableInPolyTime w encIn encNat)
    (hu : ComputableInPolyTime u encIn encNat)
    (hbase : ComputableInPolyTime base encIn encNat) :
    ComputableInPolyTime (fun x => DagWires.readTraceExpr (a x) (w x) (u x) (base x))
      encIn eSubstExpr := by
  unfold DagWires.readTraceExpr
  fun_prop

private theorem commandExpr_polyTime {a w d u : γ → ℕ} {src : γ → WireExpr}
    (ha : ComputableInPolyTime a encIn encNat)
    (hw : ComputableInPolyTime w encIn encNat)
    (hd : ComputableInPolyTime d encIn encNat)
    (hu : ComputableInPolyTime u encIn encNat)
    (hsrc : ComputableInPolyTime src encIn eWireExpr) :
    ComputableInPolyTime (fun x => DagWires.commandExpr (a x) (w x) (d x) (u x) (src x))
      encIn eSubstExpr := by
  unfold DagWires.commandExpr
  fun_prop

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
  unfold compactLookupSubstExprRaw
  have hkU := pcBits_polyTime hpl
  have hk : ComputableInPolyTime (fun x => pcBits (progLen x)) encIn encNat :=
    unary_to_binary.comp hkU
  have hsrc : ComputableInPolyTime (fun x => 2 ^ pcBits (progLen x)) encIn encNat :=
    binary_two_pow.comp hkU
  have hR := binary_add' (binary_add' hk (const 1))
    (binary_add' (const 5) (binary_add' hw (binary_add' hw hw)))
  have hdiv := wireExpr_divE_polyTime hR
  have hmod := wireExpr_modE_polyTime hR
  have hF := substExpr_const_polyTime (encIn := encIn) (const false)
  have hT := substExpr_const_polyTime (encIn := encIn) (const true)
  have hqk := ite_decide (decide_eq_binary_polyTime hk (const 0)) hF
    (substExpr_inp_polyTime (wireExpr_digits_polyTime hR
      (wireExpr_affine_polyTime hk (const 0)) wireExpr_idE_polyTime))
  have hqRow := substExpr_cond_polyTime hR hk hqk (substExpr_cond_polyTime hR (const 1) hT hF)
  have hsVal := substExpr_cond_polyTime hR (const 5)
    (substExpr_advLsb_polyTime (const 0) hop hdiv hmod)
    (substExpr_cond_polyTime hR hw (substExpr_advLsb_polyTime (const 0) haA hdiv hmod)
      (substExpr_cond_polyTime hR hw (substExpr_advLsb_polyTime (const 0) haB hdiv hmod)
        (substExpr_advLsb_polyTime (const 0) haC hdiv hmod)))
  have hsRow := substExpr_cond_polyTime hR hk (substExpr_bitLsb_polyTime hdiv hmod)
    (substExpr_cond_polyTime hR (const 1) hF hsVal)
  have hpRow := substExpr_cond_polyTime hR hk hF (substExpr_cond_polyTime hR (const 1) hT hF)
  exact substExpr_cond_polyTime (const 0) (binary_mul' ht hR) hqRow
    (substExpr_cond_polyTime (const 0) (binary_mul' hsrc hR) hsRow hpRow)

end ConcreteExprs

/-! #### Iterative `DagState` builders (`buildSortTraceAux`, `buildUnsortAux`, and callers) -/

private theorem length_eWireTok_affine_le (a b : ℕ) :
    (eWireTok (.affine a b)).length ≤ 2 * a.size + b.size + 4 := by
  enc_len [eWireTok_apply, eWireTok_toSum, length_encNat_eq_size]

private theorem length_eWireTok_digits_le (R hiSz : ℕ) :
    (eWireTok (.digits R hiSz)).length ≤ 2 * R.size + hiSz + 5 := by
  enc_len [eWireTok_apply, eWireTok_toSum, length_encNat_eq_size]

private theorem length_eWireTok_cond_le (R c loSz : ℕ) :
    (eWireTok (.cond R c loSz)).length ≤ 2 * R.size + 2 * c.size + loSz + 7 := by
  enc_len [eWireTok_apply, eWireTok_toSum, length_encNat_eq_size]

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
    (eDagState (s.push x).1).length = (eDagState s).length + (2 * (eAugNode x).length + 1) := by
  change (encList eAugNode (s.nodes ++ [x])).length = (encList eAugNode s.nodes).length + _
  enc_len [encList_append]

private theorem size_mergeTraceSize_le (d : ℕ) : (mergeTraceSize d).size ≤ 2 * d + 2 := by
  have hm := two_mul_mergeTraceSize d
  have hle : mergeTraceSize d ≤ d * 2 ^ d := by omega
  have h1 := (Nat.size_le_size hle).trans (size_mul_le d (2 ^ d))
  have h2 : d.size ≤ d := Nat.size_le.2 Nat.lt_two_pow_self
  rw [Nat.size_pow] at h1
  omega

private theorem size_sortTraceSize_le (d : ℕ) : (sortTraceSize d).size ≤ 3 * d + 4 := by
  have hs := four_mul_sortTraceSize d
  have hle : sortTraceSize d ≤ d * (d + 1) * 2 ^ d := by omega
  have h1 := (Nat.size_le_size hle).trans (size_mul_le (d * (d + 1)) (2 ^ d))
  have h2 := size_mul_le d (d + 1)
  have hd1 : d.size ≤ d := Nat.size_le.2 Nat.lt_two_pow_self
  have hd2 : (d + 1).size ≤ d + 1 := Nat.size_le.2 Nat.lt_two_pow_self
  rw [Nat.size_pow] at h1
  omega

-- Each level uses the merge size both before and after the depth increment.
private theorem traceLevel_sizes (d : ℕ) :
    let n := arity d
    let mt := mergeTraceSize d
    let st := sortTraceSize d
    n.size = d + 1 ∧ mt.size ≤ 2 * d + 2 ∧ st.size ≤ 3 * d + 4 ∧
      (mergeTraceSize (d + 1)).size ≤ 2 * d + 4 ∧ (n + n).size ≤ d + 2 ∧
      (mt + mt).size ≤ 2 * d + 3 ∧ (st + st).size ≤ 3 * d + 5 := by
  have hn : (arity d).size = d + 1 := by rw [arity_eq_two_pow, Nat.size_pow]
  have hm := size_mergeTraceSize_le d
  have hs := size_sortTraceSize_le d
  have hm' := size_mergeTraceSize_le (d + 1)
  have h2n := size_add_le_max (arity d) (arity d)
  have h2m := size_add_le_max (mergeTraceSize d) (mergeTraceSize d)
  have h2s := size_add_le_max (sortTraceSize d) (sortTraceSize d)
  dsimp only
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
    let (next, root) := s.buildLayer r n cmp
    root < next.nodes.length ∧ next.nodes.length = s.nodes.length + 5 ∧
      (eDagState next).length ≤
        (eDagState s).length + 800 * (s.nodes.length + r.size + n.size + 20) := by
  dsimp only [DagState.buildLayer]
  refine ⟨DagState.push_lt _ _, by simp only [DagState.push_length], ?_⟩
  simp only [length_eDagState_push, DagState.push_length, DagState.push_index]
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
  enc_len [eAugNode, Function.Embedding.coeFn_mk, augNodeToData, eAugNodeData_apply,
    eAugNodeData_toSum, length_encNat_eq_size]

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
    let (next, root) := s.buildHalves a b n r l rt
    root < next.nodes.length ∧ next.nodes.length = s.nodes.length + 3 ∧
      (eDagState next).length ≤
        (eDagState s).length + 400 * (s.nodes.length + a.size + b.size + n.size + r.size + 20) := by
  dsimp only [DagState.buildHalves]
  refine ⟨DagState.push_lt _ _, by simp only [DagState.push_length], ?_⟩
  simp only [length_eDagState_push, DagState.push_length, DagState.push_index]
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
  enc_len [eAugNode, Function.Embedding.coeFn_mk, augNodeToData, eAugNodeData_apply,
    eAugNodeData_toSum, length_encNat_eq_size]

private theorem length_idWire_le : (eWireExpr WireExpr.idE).length ≤ 15 := by
  exact length_arithmeticWire_le WireExpr.idE 7 (by simp [wireToFlat])

private theorem length_buildChain_enc (s : DagState) (input a b n m r fst snd : ℕ)
    (hfst : fst ≤ s.nodes.length) (hsnd : snd ≤ s.nodes.length) :
    let (next, root) := s.buildChain input a b n m r fst snd
    root < next.nodes.length ∧ next.nodes.length = s.nodes.length + 5 ∧
      (eDagState next).length ≤
        (eDagState s).length + 200 *
          (s.nodes.length + input.size + a.size + b.size + n.size + m.size + r.size + 20) := by
  dsimp only [DagState.buildChain]
  refine ⟨DagState.push_lt _ _, by simp only [DagState.push_length], ?_⟩
  simp only [length_eDagState_push, DagState.push_length, DagState.push_index]
  obtain ⟨-, hright, -, -, -, ha2, hout⟩ := routing_sizes a b m r
  have hidE := length_idWire_le
  have hnr := size_mul_le n r
  have hin := size_add_le_max (a * 2) (b * 2 + m * r)
  enc_len [eAugNode, Function.Embedding.coeFn_mk, augNodeToData, eAugNodeData_apply,
    eAugNodeData_toSum, length_encNat_eq_size]

private theorem length_buildUnlayer_enc (s : DagState) (r n sw : ℕ)
    (hsw : sw ≤ s.nodes.length) :
    let (next, root) := s.buildUnlayer r n sw
    root < next.nodes.length ∧ next.nodes.length = s.nodes.length + 5 ∧
      (eDagState next).length ≤
        (eDagState s).length + 800 * (s.nodes.length + r.size + n.size + 20) := by
  dsimp only [DagState.buildUnlayer]
  refine ⟨DagState.push_lt _ _, by simp only [DagState.push_length], ?_⟩
  simp only [length_eDagState_push, DagState.push_length, DagState.push_index]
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
  enc_len [eAugNode, Function.Embedding.coeFn_mk, augNodeToData, eAugNodeData_apply,
    eAugNodeData_toSum, length_encNat_eq_size]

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
    let (next, root) := s.buildUnhalves a b n r l rt
    root < next.nodes.length ∧ next.nodes.length = s.nodes.length + 7 ∧
      (eDagState next).length ≤
        (eDagState s).length + 300 * (s.nodes.length + a.size + b.size + n.size + r.size + 20) := by
  dsimp only [DagState.buildUnhalves]
  refine ⟨DagState.push_lt _ _, by simp only [DagState.push_length], ?_⟩
  simp only [length_eDagState_push, DagState.push_length, DagState.push_index]
  obtain ⟨hleft, hright, hnnr, hin, hab, -⟩ := routing_sizes a b n r
  have hidE := length_idWire_le
  have hnr := size_mul_le n r
  have hout := size_add_le_max (n * r) (n * r)
  have hs1 := length_eWireExpr_selectExpr_le a (a + b) r 0 0
  have hs2 := length_eWireExpr_selectExpr_le b (a + b) r a n
  simp only [Nat.size_zero] at hs1
  enc_len [eAugNode, Function.Embedding.coeFn_mk, augNodeToData, eAugNodeData_apply,
    eAugNodeData_toSum, length_encNat_eq_size]

private theorem length_buildUnchain_enc (s : DagState) (a b n r fst snd : ℕ)
    (hfst : fst ≤ s.nodes.length) (hsnd : snd ≤ s.nodes.length) :
    let (next, root) := s.buildUnchain a b n r fst snd
    root < next.nodes.length ∧ next.nodes.length = s.nodes.length + 5 ∧
      (eDagState next).length ≤
        (eDagState s).length + 250 * (s.nodes.length + a.size + b.size + n.size + r.size + 20) := by
  dsimp only [DagState.buildUnchain]
  refine ⟨DagState.push_lt _ _, by simp only [DagState.push_length], ?_⟩
  simp only [length_eDagState_push, DagState.push_length, DagState.push_index]
  obtain ⟨-, hright, -, -, hab, ha2, hin⟩ := routing_sizes a b n r
  have hidE := length_idWire_le
  have hs1 := length_eWireExpr_selectExpr_le b (a + b) r a 0
  simp only [Nat.size_zero] at hs1
  enc_len [eAugNode, Function.Embedding.coeFn_mk, augNodeToData, eAugNodeData_apply,
    eAugNodeData_toSum, length_encNat_eq_size]

attribute [local fun_prop] arity_polyTime mergeTraceSize_polyTime sortTraceSize_polyTime
  batchLookupDepth_polyTime answerWiringExpr_polyTime compactLookupSubstExprRaw_polyTime

section BuildersPolyTime

variable {γ : Type} {encIn : γ ↪ List Bool}

attribute [local fun_prop] dagState_push_polyTime augNode_leaf_polyTime augNode_comp_polyTime
  augNode_append_polyTime augNode_replicate_polyTime augNode_parallel_polyTime augNode_wire_polyTime
  augNode_subst_polyTime augNode_pi_polyTime augNode_balanced_polyTime augNode_propagate_polyTime
  rowPinsExpr_polyTime adviceSubstSliceExpr_polyTime augFamily_adjacentRow_polyTime

@[local fun_prop]
private theorem buildLayer_polyTime {s : γ → DagState} {r n cmp : γ → ℕ}
    (hs : ComputableInPolyTime s encIn eDagState)
    (hr : ComputableInPolyTime r encIn encNat)
    (hn : ComputableInPolyTime n encIn encNat)
    (hcmp : ComputableInPolyTime cmp encIn encUnary) :
    ComputableInPolyTime (fun x => (s x).buildLayer (r x) (n x) (cmp x))
      encIn (encProd eDagState encUnary) := by
  unfold DagState.buildLayer DagSort.gatherExpr DagSort.layerScatterExpr
  fun_prop

@[local fun_prop]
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
  unfold DagState.buildHalves DagSort.collectExpr
  fun_prop

@[local fun_prop]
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
  fun_prop

-- Both bitonic builders append a fixed number of nodes per level. Keep their different
-- root tuples and encoding bounds, and charge each new level against the final depth.
private theorem iterateTraceLevels {π ι : Type} {encPar : π ↪ List Bool}
    {encRoots : ι ↪ List Bool} {s : γ → DagState} {r d : γ → ℕ} {par : γ → π}
    {init : γ → DagState × ι} {step : π → ℕ × DagState × ι → ℕ × DagState × ι}
    (hs : ComputableInPolyTime s encIn eDagState)
    (hr : ComputableInPolyTime r encIn encNat) (hd : ComputableInPolyTime d encIn encUnary)
    (hpar : ComputableInPolyTime par encIn encPar)
    (hinit : ComputableInPolyTime init encIn (encProd eDagState encRoots))
    (hstep : ComputableInPolyTime (fun q : π × (ℕ × DagState × ι) => step q.1 q.2)
      (encProd encPar (encProd encUnary (encProd eDagState encRoots)))
      (encProd encUnary (encProd eDagState encRoots)))
    (nodes rate weight : ℕ) (fits : ℕ → ι → Prop)
    (hroots : ∀ n roots, fits n roots → (encRoots roots).length ≤ weight * n + 18)
    (hbase : ∀ x, (init x).1.nodes.length = (s x).nodes.length + 1 ∧
      fits (init x).1.nodes.length (init x).2)
    (hlevel : ∀ x k (cur : DagState) roots, k < d x →
      cur.nodes.length = (s x).nodes.length + 1 + nodes * k → fits cur.nodes.length roots →
      let (j, next, indices) := step (par x) (k, cur, roots)
      j = k + 1 ∧ next.nodes.length = cur.nodes.length + nodes ∧ fits next.nodes.length indices ∧
      (eDagState next).length ≤ (eDagState cur).length +
        rate * ((s x).nodes.length + 1 + nodes * d x + (r x).size + 50)) :
    ComputableInPolyTime (fun x => ((step (par x))^[d x] (0, init x)).2)
      encIn (encProd eDagState encRoots) := by
  have hsize : PolyBounded (fun x => (encIn x).length) (fun x =>
      let N := (eDagState (s x)).length + 1 + nodes * d x
      let B := N + (encNat (r x)).length + 50
      2 * d x + 2 * ((eDagState (init x).1).length + d x * (rate * B)) + weight * N + 20) := by
    have := fst' hinit
    growth_poly
  refine snd' (iterateWith_spec (step := step) hpar hd ((const 0).prod hinit) hstep
    (fun x k st =>
      let (j, state, roots) := st
      let B := (s x).nodes.length + 1 + nodes * d x + (r x).size + 50
      j = k ∧ state.nodes.length = (s x).nodes.length + 1 + nodes * k ∧
      fits state.nodes.length roots ∧
      (eDagState state).length ≤ (eDagState (init x).1).length + k * (rate * B))
    ?_ ?_ hsize ?_).1
  · intro x
    simpa only [Nat.mul_zero, Nat.add_zero, Nat.zero_mul, le_refl, and_true, true_and]
      using hbase x
  · rintro x k ⟨j, cur, roots⟩ hk h
    obtain ⟨rfl, hlen, hfit, henc⟩ := h
    have hnext := hlevel x j cur roots hk hlen hfit
    generalize step (par x) (j, cur, roots) = result at hnext ⊢
    rcases result with ⟨k, next, indices⟩
    obtain ⟨rfl, hlen', hfit', henc'⟩ := hnext
    refine ⟨rfl, ?_, hfit', ?_⟩
    · rw [Nat.mul_succ, hlen', hlen, Nat.add_assoc]
    · rw [Nat.succ_mul j]
      omega
  · rintro x k ⟨j, cur, roots⟩ hk h
    obtain ⟨rfl, hlen, hfit, henc⟩ := h
    have hn : (s x).nodes.length ≤ (eDagState (s x)).length :=
      list_length_le_encList eAugNode (s x).nodes
    have hidx := hroots _ _ hfit
    have hcnt := Nat.mul_le_mul_left nodes hk
    have hw := Nat.mul_le_mul_left weight (show cur.nodes.length ≤
      (eDagState (s x)).length + 1 + nodes * d x by omega)
    have hb : j * (rate * ((s x).nodes.length + 1 + nodes * d x + (r x).size + 50)) ≤
        d x * (rate * ((eDagState (s x)).length + 1 + nodes * d x + (encNat (r x)).length + 50)) :=
      Nat.mul_le_mul hk (Nat.mul_le_mul_left _ (by rw [length_encNat_eq_size]; omega))
    enc_len

private def sortTraceAuxStep (par : ℕ × ℕ × ℕ)
    (st : ℕ × (DagState × ℕ × ℕ × ℕ × ℕ)) : ℕ × (DagState × ℕ × ℕ × ℕ × ℕ) :=
  let (r, cmpT, cmpF) := par
  let (d, s, mT, mF, sT, sF) := st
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
    poly_fields ⟨⟨hrP, hcTP, hcFP⟩, hdP, hsP, hmT, hmF, hsT, hsF⟩ from encProd encPar encSt
    have hn := arity_polyTime hdP
    have hmt := mergeTraceSize_polyTime hdP
    have hstz := sortTraceSize_polyTime hdP
    have hd1 := unary_add' hdP (const 1)
    have h2n := binary_add' hn hn
    have hinp := binary_mul' h2n hrP
    have h1 := buildLayer_polyTime hsP hrP hn hcTP
    have h2 := buildLayer_polyTime h1.fst' hrP hn hcFP
    have h3 := buildHalves_polyTime h2.fst' hmt hmt hn hrP hmT hmT
    have h4 := buildHalves_polyTime h3.fst' hmt hmt hn hrP hmF hmF
    have h5 := buildChain_polyTime h4.fst' hinp hn (binary_add' hmt hmt) h2n h2n hrP
      h1.snd' h3.snd'
    have h6 := buildChain_polyTime h5.fst' hinp hn (binary_add' hmt hmt) h2n h2n hrP
      h2.snd' h4.snd'
    have h7 := buildHalves_polyTime h6.fst' hstz hstz hn hrP hsT hsF
    have h8 := buildChain_polyTime h7.fst' hinp (binary_add' hstz hstz)
      (mergeTraceSize_polyTime hd1) h2n h2n hrP h7.snd' h5.snd'
    have h9 := buildChain_polyTime h8.fst' hinp (binary_add' hstz hstz)
      (mergeTraceSize_polyTime hd1) h2n h2n hrP h7.snd' h6.snd'
    dsimp only [sortTraceAuxStep]
    exact hd1.prod (h9.fst'.prod (h5.snd'.prod (h6.snd'.prod (h8.snd'.prod h9.snd'))))
  have hinit0 : ComputableInPolyTime
      (fun x => DagState.buildSortTraceAux (r x) (cmpT x) (cmpF x) 0 (s x)) encIn encRes := by
    unfold DagState.buildSortTraceAux
    have h := dagState_push_polyTime hs (augNode_wire_polyTime hr hr wireExpr_idE_polyTime)
    exact (fst' h).prod ((snd' h).prod ((snd' h).prod ((snd' h).prod (snd' h))))
  have hres := iterateTraceLevels (step := sortTraceAuxStep) hs hr hd (hr.prod (hcT.prod hcF))
    hinit0 hstep (nodes := 39) (rate := 40000) (weight := 16)
    (fun n ⟨mT, mF, sT, sF⟩ => mT ≤ n ∧ mF ≤ n ∧ sT ≤ n ∧ sF ≤ n)
    (by
      rintro n ⟨mT, mF, sT, sF⟩ h
      dsimp only at h
      enc_len [encIdx4])
    (fun x => by
      simp [DagState.buildSortTraceAux, DagState.push_length, DagState.push_index])
    (fun x depth s0 ⟨mT, mF, sT, sF⟩ hk hnodes hroots => by
      dsimp only [sortTraceAuxStep] at hroots ⊢
      have hcLe := hcmpLe x
      have sizes := traceLevel_sizes depth
      generalize arity depth = n, mergeTraceSize depth = mt, sortTraceSize depth = stz,
        mergeTraceSize (depth + 1) = mt1 at sizes ⊢
      have hinp := size_mul_le (n + n) (r x)
      have h1 := length_buildLayer_enc s0 (r x) n (cmpT x) (by omega)
      generalize (s0.buildLayer ..) = lT at h1 ⊢
      have h2 := length_buildLayer_enc lT.1 (r x) n (cmpF x) (by omega)
      generalize (lT.1.buildLayer ..) = lF at h2 ⊢
      have h3 := length_buildHalves_enc lF.1 mt mt n (r x) mT mT (by omega) (by omega)
      generalize (lF.1.buildHalves ..) = halfT at h3 ⊢
      have h4 := length_buildHalves_enc halfT.1 mt mt n (r x) mF mF (by omega) (by omega)
      generalize (halfT.1.buildHalves ..) = halfF at h4 ⊢
      have h5 := length_buildChain_enc halfF.1 ((n + n) * r x) n (mt + mt) (n + n) (n + n)
        (r x) lT.2 halfT.2 (by omega) (by omega)
      generalize (halfF.1.buildChain ..) = mergeT at h5 ⊢
      have h6 := length_buildChain_enc mergeT.1 ((n + n) * r x) n (mt + mt) (n + n) (n + n)
        (r x) lF.2 halfF.2 (by omega) (by omega)
      generalize (mergeT.1.buildChain ..) = mergeF at h6 ⊢
      have h7 := length_buildHalves_enc mergeF.1 stz stz n (r x) sT sF (by omega) (by omega)
      generalize (mergeF.1.buildHalves ..) = halves at h7 ⊢
      have h8 := length_buildChain_enc halves.1 ((n + n) * r x) (stz + stz) mt1 (n + n) (n + n)
        (r x) halves.2 mergeT.2 (by omega) (by omega)
      generalize (halves.1.buildChain ..) = sortT at h8 ⊢
      have h9 := length_buildChain_enc sortT.1 ((n + n) * r x) (stz + stz) mt1 (n + n) (n + n)
        (r x) halves.2 mergeF.2 (by omega) (by omega)
      generalize (sortT.1.buildChain ..) = sortF at h9 ⊢
      omega)
  refine hres.of_enc_eq fun x => ?_
  simp only [sortTraceAuxStep_iter, encIdx4]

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
  have h1 := dagState_push_polyTime hs (augNode_leaf_polyTime (binary_add' hr hr) hcT)
  have h2 := dagState_push_polyTime (fst' h1) (augNode_leaf_polyTime (binary_add' hr hr) hcF)
  have haux := buildSortTraceAux_polyTime (fst' h2) hr (snd' h1) (snd' h2) hd (fun x => by
    simp [DagState.push_length, DagState.push_index]; omega)
  fun_prop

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
  have hst := buildSortTrace_polyTime hs hr hcT hcF hd
  fun_prop

@[local fun_prop]
private theorem buildUnlayer_polyTime {s : γ → DagState} {r n sw : γ → ℕ}
    (hs : ComputableInPolyTime s encIn eDagState)
    (hr : ComputableInPolyTime r encIn encNat)
    (hn : ComputableInPolyTime n encIn encNat)
    (hsw : ComputableInPolyTime sw encIn encUnary) :
    ComputableInPolyTime (fun x => (s x).buildUnlayer (r x) (n x) (sw x))
      encIn (encProd eDagState encUnary) := by
  unfold DagState.buildUnlayer DagSort.unlayerGatherExpr DagSort.scatterExpr
  fun_prop

@[local fun_prop]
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
  unfold DagState.buildUnhalves DagSort.selectExpr
  fun_prop

@[local fun_prop]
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
  unfold DagState.buildUnchain DagSort.selectExpr
  fun_prop

private def unsortAuxStep (par : ℕ × ℕ) (st : ℕ × (DagState × ℕ × ℕ)) :
    ℕ × (DagState × ℕ × ℕ) :=
  let (r, sw) := par
  let (d, s, um, us) := st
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
    poly_fields ⟨⟨hrP, hswP⟩, hdP, hsP, hum, hus⟩ from encProd encPar encSt
    have hn := arity_polyTime hdP
    have hmt := mergeTraceSize_polyTime hdP
    have hstz := sortTraceSize_polyTime hdP
    have hd1 := unary_add' hdP (const 1)
    have h2n := binary_add' hn hn
    have h1 := buildUnlayer_polyTime hsP hrP hn hswP
    have h2 := buildUnhalves_polyTime h1.fst' hmt hmt hn hrP hum hum
    have h3 := buildUnchain_polyTime h2.fst' hn (binary_add' hmt hmt) h2n hrP h1.snd' h2.snd'
    have h4 := buildUnhalves_polyTime h3.fst' hstz hstz hn hrP hus hus
    have h5 := buildUnchain_polyTime h4.fst' (binary_add' hstz hstz)
      (mergeTraceSize_polyTime hd1) h2n hrP h4.snd' h3.snd'
    dsimp only [unsortAuxStep]
    exact hd1.prod (h5.fst'.prod (h3.snd'.prod h5.snd'))
  have hinit0 : ComputableInPolyTime
      (fun x => DagState.buildUnsortAux (r x) (sw x) 0 (s x)) encIn encRes := by
    unfold DagState.buildUnsortAux
    have h := dagState_push_polyTime hs (augNode_wire_polyTime hr hr wireExpr_idE_polyTime)
    exact (fst' h).prod ((snd' h).prod (snd' h))
  have hres := iterateTraceLevels (step := unsortAuxStep) hs hr hd (hr.prod hsw)
    hinit0 hstep (nodes := 29) (rate := 25000) (weight := 6)
    (fun n ⟨um, us⟩ => um ≤ n ∧ us ≤ n)
    (by
      rintro n ⟨um, us⟩ h
      dsimp only at h
      enc_len)
    (fun x => by
      simp [DagState.buildUnsortAux, DagState.push_length, DagState.push_index])
    (fun x depth s0 ⟨um, us⟩ hk hnodes hroots => by
      dsimp only [unsortAuxStep] at hroots ⊢
      have hswL := hswLe x
      have sizes := traceLevel_sizes depth
      generalize arity depth = n, mergeTraceSize depth = mt, sortTraceSize depth = stz,
        mergeTraceSize (depth + 1) = mt1 at sizes ⊢
      have h1 := length_buildUnlayer_enc s0 (r x) n (sw x) (by omega)
      generalize (s0.buildUnlayer ..) = layer at h1 ⊢
      have h2 := length_buildUnhalves_enc layer.1 mt mt n (r x) um um (by omega) (by omega)
      generalize (layer.1.buildUnhalves ..) = halves at h2 ⊢
      have h3 := length_buildUnchain_enc halves.1 n (mt + mt) (n + n) (r x) layer.2 halves.2
        (by omega) (by omega)
      generalize (halves.1.buildUnchain ..) = unmerge at h3 ⊢
      have h4 := length_buildUnhalves_enc unmerge.1 stz stz n (r x) us us (by omega) (by omega)
      generalize (unmerge.1.buildUnhalves ..) = both at h4 ⊢
      have h5 := length_buildUnchain_enc both.1 (stz + stz) mt1 (n + n) (r x) both.2 unmerge.2
        (by omega) (by omega)
      generalize (both.1.buildUnchain ..) = unsort at h5 ⊢
      omega)
  refine hres.of_enc_eq fun x => ?_
  simp only [unsortAuxStep_iter]

@[local fun_prop]
private theorem buildUnsort_polyTime {s : γ → DagState} {width d : γ → ℕ}
    (hs : ComputableInPolyTime s encIn eDagState)
    (hw : ComputableInPolyTime width encIn encUnary)
    (hd : ComputableInPolyTime d encIn encUnary) :
    ComputableInPolyTime (fun x => (s x).buildUnsort (width x) (d x))
      encIn (encProd eDagState encUnary) := by
  unfold DagState.buildUnsort
  have hwB := unary_to_binary.comp hw
  have h1 := dagState_push_polyTime hs
    (augNode_leaf_polyTime (binary_add' (const 2) (binary_add' hwB hwB)) (switch_code_polyTime hw))
  have haux := buildUnsortAux_polyTime (fst' h1) hwB (snd' h1) hd (fun x => by
    simp [DagState.push_length, DagState.push_index])
  exact (fst' haux).prod (snd' (snd' haux))

attribute [local fun_prop] augFamily_broadcastSources_polyTime augFamily_broadcastLinks_polyTime
  scansWireExpr_polyTime broadcastOutputExpr_polyTime

@[local fun_prop]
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
  fun_prop

@[local fun_prop]
private theorem buildRouteValues_polyTime {s : γ → DagState} {k d width : γ → ℕ}
    (hs : ComputableInPolyTime s encIn eDagState)
    (hk : ComputableInPolyTime k encIn encUnary)
    (hd : ComputableInPolyTime d encIn encUnary)
    (hw : ComputableInPolyTime width encIn encUnary) :
    ComputableInPolyTime (fun x => (s x).buildRouteValues (k x) (d x) (width x))
      encIn (encProd eDagState encUnary) := by
  dsimp only [DagState.buildRouteValues]
  have hh := unary_to_binary.comp (unary_add' hk (const 1))
  have hwB := unary_to_binary.comp hw
  have hhw := binary_add' hh hwB
  have hn := arity_polyTime hd
  have hnhw := binary_mul' hn hhw
  have htr := binary_mul' (sortTraceSize_polyTime hd) (const 2)
  have h1 := buildSortTrace_polyTime hs hhw (comparator_matching_code_polyTime true hk hw)
    (comparator_matching_code_polyTime false hk hw) hd
  have h2 := buildBroadcast_polyTime h1.fst' hn hk hw
  have h3 := dagState_push_polyTime h2.fst' (augNode_wire_polyTime hnhw (binary_mul' hn hwB)
    (answerWiringExpr_polyTime hh hwB))
  have h4 := dagState_push_polyTime h3.fst' (augNode_comp_polyTime hnhw h3.snd' h2.snd')
  have h5 := dagState_push_polyTime h4.fst' (augNode_wire_polyTime htr htr wireExpr_idE_polyTime)
  have h6 := dagState_push_polyTime h5.fst' (augNode_parallel_polyTime htr hnhw h5.snd' h4.snd')
  have h7 := dagState_push_polyTime h6.fst' (augNode_comp_polyTime hnhw h6.snd' h1.snd')
  have h8 := buildUnsort_polyTime h7.fst' hw hd
  exact dagState_push_polyTime h8.fst' (augNode_comp_polyTime hnhw h8.snd' h7.snd')

@[local fun_prop]
private theorem buildShiftRows_polyTime {s : γ → DagState} {D S t : γ → ℕ}
    (hs : ComputableInPolyTime s encIn eDagState)
    (hD : ComputableInPolyTime D encIn encNat)
    (hS : ComputableInPolyTime S encIn encNat)
    (ht : ComputableInPolyTime t encIn encNat) :
    ComputableInPolyTime (fun x => (s x).buildShiftRows (D x) (S x) (t x))
      encIn (encProd eDagState encUnary) := by
  unfold DagState.buildShiftRows
  fun_prop

@[local fun_prop]
private theorem buildPrepare_polyTime {s : γ → DagState} {r w k t : γ → ℕ}
    (hs : ComputableInPolyTime s encIn eDagState)
    (hr : ComputableInPolyTime r encIn encNat)
    (hw : ComputableInPolyTime w encIn encNat)
    (hk : ComputableInPolyTime k encIn encNat)
    (ht : ComputableInPolyTime t encIn encNat) :
    ComputableInPolyTime (fun x => (s x).buildPrepare (r x) (w x) (k x) (t x))
      encIn (encProd eDagState encUnary) := by
  unfold DagState.buildPrepare DagWires.regPinsExpr
  fun_prop

@[local fun_prop]
private theorem buildInstructionDecoder_polyTime {s : γ → DagState} {w : γ → ℕ}
    (hs : ComputableInPolyTime s encIn eDagState)
    (hw : ComputableInPolyTime w encIn encNat) :
    ComputableInPolyTime (fun x => (s x).buildInstructionDecoder (w x))
      encIn (encProd eDagState encUnary) := by
  unfold DagState.buildInstructionDecoder
  fun_prop

@[local fun_prop]
private theorem buildCompactLookupRaw_polyTime {s : γ → DagState} {w ticks : γ → ℕ}
    {L : γ → ClockLeaves}
    (hs : ComputableInPolyTime s encIn eDagState)
    (hw : ComputableInPolyTime w encIn encUnary)
    (ht : ComputableInPolyTime ticks encIn encNat)
    (hL : ComputableInPolyTime L encIn eClockLeaves) :
    ComputableInPolyTime (fun x => (s x).buildCompactLookupRaw (w x) (ticks x) (L x))
      encIn (encProd eDagState encUnary) := by
  unfold DagState.buildCompactLookupRaw
  have hpl := eClockLeaves_progLen_polyTime hL
  have hkU := pcBits_polyTime hpl
  have hk : ComputableInPolyTime (fun x => pcBits (L x).progLen) encIn encNat :=
    unary_to_binary.comp hkU
  have hwB : ComputableInPolyTime (fun x => w x) encIn encNat := unary_to_binary.comp hw
  have hvU := unary_add' (const 5) (unary_add' hw (unary_add' hw hw))
  have hv := unary_to_binary.comp hvU
  have hdU := batchLookupDepth_polyTime ht hkU
  have har := arity_polyTime hdU
  have htk := binary_mul' ht hk
  have h1 := dagState_push_polyTime hs (augNode_subst_polyTime htk
    (binary_mul' har (binary_add' (binary_add' hk (const 1)) hv))
    (compactLookupSubstExprRaw_polyTime hwB ht hpl (eClockLeaves_opcodes_polyTime hL)
      (eClockLeaves_argsA_polyTime hL) (eClockLeaves_argsB_polyTime hL)
      (eClockLeaves_argsC_polyTime hL)))
  have h2 := buildRouteValues_polyTime h1.fst' hkU hdU hvU
  have h3 := dagState_push_polyTime h2.fst' (augNode_comp_polyTime htk h2.snd' h1.snd')
  have h4 := dagState_push_polyTime h3.fst'
    (augNode_wire_polyTime (binary_mul' har hv) (binary_mul' ht hv) wireExpr_idE_polyTime)
  exact (dagState_push_polyTime h4.fst' (augNode_comp_polyTime htk h4.snd' h3.snd')).of_enc_eq
    fun _ => rfl

@[local fun_prop]
private theorem buildFetchRaw_polyTime {s : γ → DagState} {w ticks : γ → ℕ} {L : γ → ClockLeaves}
    (hs : ComputableInPolyTime s encIn eDagState)
    (hw : ComputableInPolyTime w encIn encUnary)
    (ht : ComputableInPolyTime ticks encIn encNat)
    (hL : ComputableInPolyTime L encIn eClockLeaves) :
    ComputableInPolyTime (fun x => (s x).buildFetchRaw (w x) (ticks x) (L x))
      encIn (encProd eDagState encUnary) := by
  dsimp only [DagState.buildFetchRaw]
  have hk : ComputableInPolyTime (fun x => pcBits (L x).progLen) encIn encNat :=
    unary_to_binary.comp (pcBits_polyTime (eClockLeaves_progLen_polyTime hL))
  have hwB : ComputableInPolyTime w encIn encNat := unary_to_binary.comp hw
  have h1 := buildCompactLookupRaw_polyTime hs hw ht hL
  have h2 := buildInstructionDecoder_polyTime h1.fst' hwB
  have h3 := dagState_push_polyTime h2.fst'
    (augNode_replicate_polyTime (binary_add' (const 5) (binary_add' hwB (binary_add' hwB hwB))) ht
      h2.snd')
  exact dagState_push_polyTime h3.fst'
    (augNode_comp_polyTime (binary_mul' ht hk) h3.snd' h1.snd')

@[local fun_prop]
private theorem buildFetchRowsRaw_polyTime {s : γ → DagState} {w k ticks : γ → ℕ}
    {L : γ → ClockLeaves}
    (hs : ComputableInPolyTime s encIn eDagState)
    (hw : ComputableInPolyTime w encIn encUnary)
    (hk : ComputableInPolyTime k encIn encNat)
    (ht : ComputableInPolyTime ticks encIn encNat)
    (hL : ComputableInPolyTime L encIn eClockLeaves) :
    ComputableInPolyTime (fun x => (s x).buildFetchRowsRaw (w x) (k x) (ticks x) (L x))
      encIn (encProd eDagState encUnary) := by
  unfold DagState.buildFetchRowsRaw
  have hwB := unary_to_binary.comp hw
  fun_prop

@[local fun_prop]
private theorem buildJointRaw_polyTime {s : γ → DagState} {r w : γ → ℕ} {L : γ → ClockLeaves}
    (hs : ComputableInPolyTime s encIn eDagState)
    (hr : ComputableInPolyTime r encIn encNat)
    (hw : ComputableInPolyTime w encIn encNat)
    (hL : ComputableInPolyTime L encIn eClockLeaves) :
    ComputableInPolyTime (fun x => (s x).buildJointRaw (r x) (w x) (L x))
      encIn (encProd eDagState encUnary) := by
  unfold DagState.buildJointRaw aluWidth
  fun_prop

@[local fun_prop]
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
  fun_prop

@[local fun_prop]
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
  dsimp only [DagState.buildActionClockRaw, aluWidth]
  have hwB : ComputableInPolyTime (fun x => w x) encIn encNat := unary_to_binary.comp hw
  have hrowW := binary_mul' (binary_add' hr (const 2)) hk
  have hw1 := binary_add' hwB (const 1)
  have hmidIn := binary_add' (binary_mul' ht hrowW) (binary_mul' ht hw1)
  have h1 := buildShiftRows_polyTime hs hrowW hw1 ht
  have h2 := buildPrepare_polyTime h1.fst' hr hwB hk ht
  have h3 := buildFetchRowsRaw_polyTime h2.fst' hw hk ht hL
  have h4 := buildJointRaw_polyTime h3.fst' hr hwB hL
  have h5 := buildAfterFetch_polyTime h4.fst' (binary_mul' (const 2) hk)
    (binary_add' (const 32) (binary_add' hwB (binary_add' hwB hwB)))
    (binary_add' (binary_mul' hr hwB) hw1) ht h3.snd' h4.snd'
  have h6 := dagState_push_polyTime h5.fst' (augNode_comp_polyTime hmidIn h5.snd' h2.snd')
  exact dagState_push_polyTime h6.fst'
    (augNode_comp_polyTime (binary_add' (binary_add' hrowW (binary_mul' ht hrowW))
      (binary_mul' ht hw1)) h6.snd' h1.snd')

@[local fun_prop]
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
  fun_prop

@[local fun_prop]
private theorem buildRowAux_polyTime {s : γ → DagState} {D S t : γ → ℕ}
    (hs : ComputableInPolyTime s encIn eDagState)
    (hD : ComputableInPolyTime D encIn encNat)
    (hS : ComputableInPolyTime S encIn encNat)
    (ht : ComputableInPolyTime t encIn encNat) :
    ComputableInPolyTime (fun x => (s x).buildRowAux (D x) (S x) (t x))
      encIn (encProd eDagState encUnary) := by
  unfold DagState.buildRowAux clockWidth
  fun_prop

@[local fun_prop]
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
  fun_prop

@[local fun_prop]
private theorem buildEmitRowRaw_polyTime {s : γ → DagState} {r w k : γ → ℕ}
    {L : γ → ClockLeaves}
    (hs : ComputableInPolyTime s encIn eDagState)
    (hr : ComputableInPolyTime r encIn encNat)
    (hw : ComputableInPolyTime w encIn encNat)
    (hk : ComputableInPolyTime k encIn encNat)
    (hL : ComputableInPolyTime L encIn eClockLeaves) :
    ComputableInPolyTime (fun x => (s x).buildEmitRowRaw (r x) (w x) (k x) (L x))
      encIn (encProd eDagState encUnary) := by
  unfold DagState.buildEmitRowRaw actionWidth packetWidth rowWidth DagWires.emitterPinsExpr
  fun_prop

@[local fun_prop]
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
  dsimp only [DagState.buildEventCircuitryRaw, rowWidth, clockWidth, actionWidth, packetWidth]
  have hwB : ComputableInPolyTime (fun x => w x) encIn encNat := unary_to_binary.comp hw
  have hw1 := binary_add' hwB (const 1)
  have haw := binary_add' (binary_add' (const 4) (binary_add' hw1 (binary_add' hw1 hw1)))
    (binary_add' (binary_mul' hr hwB) (const 1))
  have hD := binary_mul' (binary_add' hr (const 2)) hk
  have hinp := binary_add' (binary_add' hD (binary_mul' ht hD)) (binary_mul' ht hw1)
  have hauxW := binary_add' hD (binary_add' hD hw1)
  have hrowIn := binary_add' haw hauxW
  have h1 := buildActionClockRaw_polyTime hs hr hw hk ht hL
  have h2 := buildRowAux_polyTime h1.fst' hD hw1 ht
  have h3 := buildJoin_polyTime h2.fst' hinp ht haw hauxW h1.snd' h2.snd'
  have h4 := buildComparisonBankRaw_polyTime h3.fst' hr hwB hk hL
  have h5 := dagState_push_polyTime h4.fst' (augNode_replicate_polyTime hrowIn ht h4.snd')
  have h6 := buildEmitRowRaw_polyTime h5.fst' hr hwB hk hL
  have h7 := dagState_push_polyTime h6.fst' (augNode_replicate_polyTime hrowIn ht h6.snd')
  have h8 := dagState_push_polyTime h7.fst'
    (augNode_append_polyTime (binary_mul' ht hrowIn) h5.snd' h7.snd')
  exact dagState_push_polyTime h8.fst' (augNode_comp_polyTime hinp h8.snd' h3.snd')

@[local fun_prop]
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
  have h1 := buildBitonicSort_polyTime hs hkrB (comparator_prefix_code_polyTime true hkU hrU)
    (comparator_prefix_code_polyTime false hkU hrU) hd
  have h2 := dagState_push_polyTime h1.fst'
    (augNode_wire_polyTime hinp h2dr (answerWiringExpr_polyTime hkB hrB))
  have h3 := dagState_push_polyTime h2.fst' (augNode_comp_polyTime hinp h2.snd' h1.snd')
  have h4 := dagState_push_polyTime h3.fst'
    (augNode_leaf_polyTime (const 2)
      (const (encOut := encCode) (Circuit.oneGate (σ := signature) .and id).code))
  have hunitCode : ComputableInPolyTime
      (fun x => (Formula.const (n := 2 ^ d x * ((a x + (w x + w x)) + 1)) true).toCircuit.code)
      encIn encCode :=
    ((const (encOut := encList encGate) [(Circuits.Boolean.Op.const true, ([] : List ℕ))]).prod
      (cons' h2dr (const []))).of_enc_eq fun _ => congrArg encCode (formula_const_true_code _).symm
  have h5 := dagState_push_polyTime h4.fst' (augNode_leaf_polyTime h2dr hunitCode)
  have h6 := dagState_push_polyTime h5.fst'
    (augNode_balanced_polyTime h2dr h4.snd' h5.snd' h2d (augFamily_adjacentRow_polyTime h2d ha hw))
  exact dagState_push_polyTime h6.fst' (augNode_comp_polyTime hinp h6.snd' h3.snd')

@[local fun_prop]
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
  fun_prop

@[local fun_prop]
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
  unfold DagState.buildCheckMemorySlice DagWires.probePinsExpr outputWidth probeWidth
  fun_prop

@[local fun_prop]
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
  fun_prop

attribute [local fun_prop] writerSourceExpr_polyTime writerInputsExpr_polyTime
  commandExpr_polyTime readTraceExpr_polyTime busWidth_polyTime writerTicks_polyTime
  bitCount_polyTime writerBase_polyTime dagState_nodes_polyTime augDag_mk_polyTime

@[local fun_prop]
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
  have heq (st : DagState) (a' w' m : ℕ) :
      st.buildAdviceTraceCheck (a := a') (w := w') m [] =
        (st.buildAdviceTraceCheckSlice a' w' m 0 0 [] []).1 := by
    simp only [DagState.buildAdviceTraceCheck, DagState.buildAdviceTraceCheckSlice,
      DagWires.adviceSubstSliceExpr, DagWires.advicePrefixSliceExpr, DagWires.adviceSubstExpr,
      DagWires.advicePrefixExpr, List.length_nil, List.map_nil]
  unfold DagState.buildAugmentedWriterCheck DagState.buildAugmentedReadCheck
  simp only [heq]
  have haB : ComputableInPolyTime (fun x => a x) encIn encNat := unary_to_binary.comp ha
  have hwB : ComputableInPolyTime (fun x => w x) encIn encNat := unary_to_binary.comp hw
  fun_prop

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
  dsimp only [DagState.buildAugmentedGraphRaw, clockWidth, rowWidth, outputWidth, probeWidth,
    DagState.toDag]
  have hWU := unary_add' hw (const 1)
  have hWB : ComputableInPolyTime (fun z => w z + 1) encIn encNat := unary_to_binary.comp hWU
  have hrB : ComputableInPolyTime (fun z => r z) encIn encNat := unary_to_binary.comp hr
  have hwB : ComputableInPolyTime (fun z => w z) encIn encNat := unary_to_binary.comp hw
  have hkOrig : ComputableInPolyTime (fun z => busWidth (r z) (w z + 1) (pc z) (t z))
      encIn encNat := unary_to_binary.comp (busWidth_polyTime hr hWU hpc ht)
  have hu := writerTicks_polyTime hWB hn ht
  have hkWriter : ComputableInPolyTime
      (fun z => busWidth 40 (w z + 1) 0 (writerTicks (w z + 1) (n z) (t z))) encIn encNat :=
    unary_to_binary.comp (busWidth_polyTime (const (encOut := encUnary) 40) hWU (const 0) hu)
  have hDorig := binary_mul' (binary_add' hrB (const 2)) hkOrig
  have hDwrit := binary_mul' (binary_add' (const 40) (const 2)) hkWriter
  have hW1 := binary_add' hWB (const 1)
  have hx := binary_add' (binary_add' hDorig (binary_mul' ht hDorig)) (binary_mul' ht hW1)
  have hy := binary_add' (binary_add' hDwrit (binary_mul' hu hDwrit)) (binary_mul' hu hW1)
  have hpwW := binary_add' (binary_add' hW1 hWB) (const 1)
  have howW := binary_add' hpwW (const 3)
  have hchkO := binary_mul' ht (binary_mul' (binary_add' hrB (const 2)) (const 1))
  have ho := binary_add' (binary_add' hchkO (binary_mul' ht howW)) (const 1)
  have hc := binary_mul' hu (binary_mul' (binary_add' (const 40) (const 2)) (const 1))
  have hnReads := bitCount_polyTime hWB hn ht
  have houtW := binary_add' (binary_add' ho (binary_add' hc (binary_mul' hu howW))) hnReads
  have ht3 := binary_mul' ht (const 3)
  have hwSrc := writerSourceExpr_polyTime hrB hWB ht
  poly_fields ⟨hs1, horigClock⟩ :=
    buildEventCircuitryRaw_polyTime (const DagState.empty) hrB hWU hkOrig ht horig
  poly_fields ⟨⟨hs2, horigN⟩, hsubIdx⟩ :=
    buildCheckMemorySlice_polyTime hs1 hx hchkO ht hWU hadv hbase haddrs hvals horigClock
  poly_fields ⟨hs3, hwritN⟩ :=
    buildEventCircuitryRaw_polyTime hs2 (const 40) hWU hkWriter hu hwrit
  poly_fields ⟨hs4, hclkOut⟩ := buildClockOutputs_polyTime hs3 hx hy hnReads horigN hwritN
  poly_fields ⟨hs5, hidOut⟩ :=
    dagState_push_polyTime hs4 (augNode_wire_polyTime houtW houtW wireExpr_idE_polyTime)
  poly_fields ⟨hs6, hwIn⟩ := dagState_push_polyTime hs5
    (augNode_wire_polyTime houtW (binary_add' ht3 (binary_add' (binary_mul' hu hpwW) hnReads))
      (writerInputsExpr_polyTime ht3 ho hc hu hwB hwSrc))
  poly_fields ⟨hs7, hwChk⟩ := buildAugmentedWriterCheckEmpty_polyTime hs6
    (unary_add' hWU (const 1)) hw ht3 hu hnReads hwSrc (writerBase_polyTime hrB hWB ht)
  poly_fields ⟨hs8, hchk⟩ := dagState_push_polyTime hs7 (augNode_comp_polyTime houtW hwChk hwIn)
  poly_fields ⟨hs9, happ⟩ := dagState_push_polyTime hs8 (augNode_append_polyTime houtW hidOut hchk)
  poly_fields ⟨hs10, hroot⟩ := dagState_push_polyTime hs9
    (augNode_comp_polyTime (binary_add' (binary_add' hx hy) hnReads) happ hclkOut)
  exact ((augDag_mk_polyTime (dagState_nodes_polyTime hs10) hroot).prod hsubIdx).of_enc_eq fun _ =>
    by apply congrArg (encProd eAugDag encUnary); dsimp only [Function.comp_apply, id]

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
    · simp only [EqualBitsCode.length_gates, List.length_singleton,
        AugFamily.dagArity_equalBitsCode_gates]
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

private theorem dagTable_nat_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {D : γ → AugDag} (hD : ComputableInPolyTime D encIn eAugDag)
    (step : AugNode → (ℕ → ℕ) → ℕ)
    (hstep : ComputableInPolyTime
      (fun p : List ℕ × AugNode => step p.2 (fun j => p.1.getD j 0))
      (encProd (encList encNat) eAugNode) encNat)
    (hsize : ∀ (x : AugNode) (acc : List ℕ) (B : ℕ), (∀ v ∈ acc, v.size ≤ B) →
      (step x (fun j => acc.getD j 0)).size ≤ B + (eAugNode x).length + 15) :
    ComputableInPolyTime (fun z => (D z).table step 0) encIn (encList encNat) := by
  simp only [AugDag.table_eq_foldl, List.foldl_map]
  have hns := augDag_nodes_polyTime hD
  have hfoldStep : ComputableInPolyTime
      (fun p : List ℕ × AugNode => p.1 ++ [step p.2 (fun j => p.1.getD j 0)])
      (encProd (encList encNat) eAugNode) (encList encNat) :=
    append' (fst (encList encNat) eAugNode) (cons' hstep (const []))
  -- Each framed node contributes enough bits to pay for one step's additive growth.
  exact (foldl_spec (step := fun acc x => acc ++ [step x fun j => acc.getD j 0])
    hns (const []) hfoldStep
    (fun _ consumed acc => acc.length = consumed.length ∧
      ∀ v ∈ acc, v.size ≤ 15 * (encList eAugNode consumed).length)
    (fun _ => ⟨rfl, by simp⟩)
    (fun _ consumed acc x _ ⟨hlen, hacc⟩ => by
      refine ⟨by simp [hlen], fun v hv => ?_⟩
      rw [encList_append, List.length_append]
      rcases List.mem_append.mp hv with hv | hv
      · exact (hacc v hv).trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))
      · obtain rfl := List.mem_singleton.mp hv
        have := hsize x acc _ hacc
        enc_len)
    (size := fun z =>
      let L := (encList eAugNode (D z).nodes).length
      L * (2 * (15 * L) + 1))
    (by growth_poly)
    (fun z consumed acc hpref ⟨hlen, hacc⟩ => by
      have hpre : (encList eAugNode consumed).length ≤ (encList eAugNode (D z).nodes).length := by
        obtain ⟨tail, ht⟩ := hpref
        rw [← ht, encList_append, List.length_append]
        exact Nat.le_add_right _ _
      have hcount := hlen.le.trans ((list_length_le_encList eAugNode consumed).trans hpre)
      refine le_trans (length_encList_le_of_forall encNat acc _ ?_) (Nat.mul_le_mul_right _ hcount)
      intro v hv
      rw [length_encNat_eq_size]
      exact (hacc v hv).trans (Nat.mul_le_mul_left 15 hpre))).1

section CacheAndAllGates

attribute [local fun_prop]
  augFamily_memberCode_polyTime augFamily_sizeSum_polyTime augFamily_outputSum_polyTime
  augFamily_aritySum_polyTime augFamily_outputsAllGates_polyTime

@[local fun_prop]
private theorem list_getD_0_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {l : γ → List ℕ} {i : γ → ℕ}
    (hl : ComputableInPolyTime l encIn (encList encNat))
    (hi : ComputableInPolyTime i encIn encUnary) :
    ComputableInPolyTime (fun x => (l x).getD (i x) 0) encIn encNat :=
  listGetDWithInput hl hi 0

@[local fun_prop]
private theorem list_getD_bool_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {l : γ → List Bool} {i : γ → ℕ}
    (hl : ComputableInPolyTime l encIn (encList encBool))
    (hi : ComputableInPolyTime i encIn encUnary) :
    ComputableInPolyTime (fun x => (l x).getD (i x) false) encIn encBool :=
  listGetDWithInput hl hi false

@[local fun_prop]
private theorem code_gates_len_polyTime {γ : Type} {encIn : γ ↪ List Bool} {cd : γ → RawCode}
    (hcd : ComputableInPolyTime cd encIn encCode) :
    ComputableInPolyTime (fun x => (cd x).1.length) encIn encNat :=
  unary_to_binary.comp ((length_list encGate).comp (fst' hcd))

@[local fun_prop]
private theorem code_outs_len_polyTime {γ : Type} {encIn : γ ↪ List Bool} {cd : γ → RawCode}
    (hcd : ComputableInPolyTime cd encIn encCode) :
    ComputableInPolyTime (fun x => (cd x).2.length) encIn encNat :=
  unary_to_binary.comp ((length_list encNat).comp (snd' hcd))

@[local fun_prop]
private theorem code_arity_polyTime {γ : Type} {encIn : γ ↪ List Bool} {cd : γ → RawCode}
    (hcd : ComputableInPolyTime cd encIn encCode) :
    ComputableInPolyTime (fun x => dagArity (cd x).1) encIn encNat :=
  unary_to_binary.comp (dagArity_unary_polyTime (fst' hcd))

@[local fun_prop]
private theorem all_ge_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {n : γ → ℕ} {os : γ → List ℕ}
    (hn : ComputableInPolyTime n encIn encNat)
    (hos : ComputableInPolyTime os encIn (encList encNat)) :
    ComputableInPolyTime (fun x => (os x).all fun w => decide (n x ≤ w)) encIn encBool :=
  allWithInput (test := fun x w => decide (n x ≤ w)) hos
    (binary_le' (hn.comp (fst encIn encNat)) (snd encIn encNat))

theorem dag_cache_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {D : γ → AugDag} (hD : ComputableInPolyTime D encIn eAugDag) :
    ComputableInPolyTime (fun z => (D z).cache) encIn eDagCache := by
  have stepCases {f : List ℕ × AugNode → ℕ}
      (h : ComputableInPolyTime (fun p : List ℕ × AugNode =>
        DagNode.casesOn p.2
          (fun n cd => f (p.1, .leaf n cd)) (fun n fam t => f (p.1, .gen n fam t))
          (fun n d c => f (p.1, .comp n d c)) (fun n c d => f (p.1, .append n c d))
          (fun n k c => f (p.1, .replicate n k c)) (fun n a b c => f (p.1, .parallel n a b c))
          (fun n m e => f (p.1, .wire n m e)) (fun n m ρ => f (p.1, .subst n m ρ))
          (fun n k fam => f (p.1, .pi n k fam))
          (fun n op unit k fam => f (p.1, .balanced n op unit k fam))
          (fun cnt => f (p.1, .propagate cnt))) (encProd (encList encNat) eAugNode) encNat) :
      ComputableInPolyTime f (encProd (encList encNat) eAugNode) encNat :=
    h.of_enc_eq fun ⟨_, x⟩ => by cases x <;> rfl
  refine eDagCache_mk_polyTime
    (dagTable_nat_polyTime hD DagNode.sizeStepFast ?_ fun x acc B h =>
      (stepFast_size_le x acc B h).1)
    (dagTable_nat_polyTime hD DagNode.outputsStepFast ?_ fun x acc B h =>
      (stepFast_size_le x acc B h).2.1)
    (dagTable_nat_polyTime hD DagNode.aritySumStepFast ?_ fun x acc B h =>
      (stepFast_size_le x acc B h).2.2)
  all_goals
    refine stepCases ?_
    apply augNode_cases_polyTime (snd _ _)
    all_goals dsimp only [DagNode.sizeStepFast, DagNode.outputsStepFast, DagNode.aritySumStepFast,
      DagNode.sizeStep, DagNode.outputsStep, DagNode.aritySumStep, DagCodeFamily.member,
      DagCodeFamilySums.memberSizeSum, DagCodeFamilySums.memberOutputSum,
      DagCodeFamilySums.memberAritySum, AugFamily.instDagCodeFamily,
      AugFamily.instDagCodeFamilySums]
    all_goals repeat' (first | apply ite_decide | apply decide_eq_binary_polyTime)
    all_goals fun_prop

/-- A polynomial-time Boolean node step gives a polynomial-time table.
Each node adds exactly one bit, so no growth estimate for the step is needed. -/
theorem dagTable_bool_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {D : γ → AugDag} (hD : ComputableInPolyTime D encIn eAugDag)
    (step : AugNode → (ℕ → Bool) → Bool)
    (hstep : ComputableInPolyTime
      (fun p : List Bool × AugNode => step p.2 (fun j => p.1.getD j false))
      (encProd (encList encBool) eAugNode) encBool) :
    ComputableInPolyTime (fun z => (D z).table step false) encIn (encList encBool) := by
  simp only [AugDag.table_eq_foldl, List.foldl_map]
  exact foldl_of_bounded_growth (growth := 3)
    (step := fun acc x => acc ++ [step x fun j => acc.getD j false])
    (augDag_nodes_polyTime hD) (const [])
    (append' (fst (encList encBool) eAugNode) (cons' hstep (const [])))
    (fun acc x => by enc_len [encList_append])

theorem dag_allGates_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {D : γ → AugDag} (hD : ComputableInPolyTime D encIn eAugDag) :
    ComputableInPolyTime (fun z => (D z).allGates) encIn (encList encBool) := by
  refine dagTable_bool_polyTime hD DagNode.allGatesStep ?_
  unfold DagNode.allGatesStep DagCodeFamily.member
  unfold_matches
  apply augNode_cases_polyTime (snd _ _)
  all_goals try dsimp only [AugFamily.instDagCodeFamily]
  all_goals repeat' (first
    | apply ite_decide
    | apply decide_eq_binary_polyTime
    | apply bool_and'
    | apply bool_or')
  all_goals first
    | exact augFamily_outputsAllGates_polyTime (m := fun p => p.2.2.1) (by fun_prop) (by fun_prop)
    | fun_prop

end CacheAndAllGates

/-! #### `adviceGateSliceRange`, `adviceLinkSliceRange`, `augOutPreBound`, `augRemBound` -/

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
  have h1 := rawCodeOutputs_length_polyTime (eClockLeaves_addrCode_polyTime hL)
  have h2 := rawCodeOutputs_length_polyTime (eClockLeaves_familyCode_polyTime hL)
  have h3 := rawCodeOutputs_length_polyTime (eClockLeaves_aluCode_polyTime hL)
  dsimp only; fun_prop

private theorem actionClockArgPrevBound_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {L : γ → ClockLeaves} {r w t : γ → ℕ}
    (hL : ComputableInPolyTime L encIn eClockLeaves)
    (hr : ComputableInPolyTime r encIn encUnary)
    (hw : ComputableInPolyTime w encIn encUnary)
    (ht : ComputableInPolyTime t encIn encNat) :
    ComputableInPolyTime (fun x => actionClockArgPrevBound (L x) (r x) (w x) (t x))
      encIn encUnary := by
  unfold actionClockArgPrevBound aluWidth
  have h1 := batchLookupDepth_polyTime ht (pcBits_polyTime (eClockLeaves_progLen_polyTime hL))
  have h2 := rawCodeOutputs_length_polyTime (eClockLeaves_addrCode_polyTime hL)
  dsimp only; fun_prop

private theorem eventCircuitryOutPreBound_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {L : γ → ClockLeaves} {r w k : γ → ℕ}
    (hL : ComputableInPolyTime L encIn eClockLeaves)
    (hr : ComputableInPolyTime r encIn encUnary)
    (hw : ComputableInPolyTime w encIn encUnary)
    (hk : ComputableInPolyTime k encIn encUnary) :
    ComputableInPolyTime (fun x => eventCircuitryOutPreBound (L x) (r x) (w x) (k x))
      encIn encUnary := by
  unfold eventCircuitryOutPreBound rowWidth actionWidth packetWidth
  have h0 := actionClockOutPreBound_polyTime hL hr hw
  have h1 := rawCodeOutputs_length_polyTime (eClockLeaves_allInputsCode_polyTime hL)
  have h2 := rawCodeOutputs_length_polyTime (eClockLeaves_selCode_polyTime hL)
  have h3 := rawCodeOutputs_length_polyTime (eClockLeaves_cmpCode_polyTime hL)
  have h4 := rawCodeOutputs_length_polyTime (eClockLeaves_emitCode_polyTime hL)
  dsimp only; fun_prop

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
  have h0 := actionClockOutPreBound_polyTime hL hr hw
  have h1 := actionClockArgPrevBound_polyTime hL hr hw ht
  have h2 := rawCodeOutputs_length_polyTime (eClockLeaves_allInputsCode_polyTime hL)
  have h3 := rawCodeOutputs_length_polyTime (eClockLeaves_selCode_polyTime hL)
  dsimp only; fun_prop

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
  have hu := writerTicks_polyTime (unary_to_binary.comp hW) hn ht
  have h1 := eventCircuitryOutPreBound_polyTime horig hr hW (busWidth_polyTime hr hW hpc ht)
  have h2 := eventCircuitryOutPreBound_polyTime hwrit (const (encOut := encUnary) 40) hW
    (busWidth_polyTime (const (encOut := encUnary) 40) hW (const 0) hu)
  exact unary_mul' (unary_add' (unary_add' (unary_mul' h1 (const 2)) h2) (const 1)) (const 2)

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
  have hWB : ComputableInPolyTime (fun z => w z + 1) encIn encNat := unary_to_binary.comp hW
  have hu := writerTicks_polyTime hWB hn ht
  have hnReads := bitCount_polyTime hWB hn ht
  have hkOrig := busWidth_polyTime hr hW hpc ht
  have hkWriter := busWidth_polyTime (const (encOut := encUnary) 40) hW (const 0) hu
  have hdAdv : ComputableInPolyTime (fun z => Nat.clog 2 (adviceLen z + t z)) encIn encUnary :=
    binary_clog_two.comp (binary_add' hadv ht)
  have hdW : ComputableInPolyTime
      (fun z => Nat.clog 2 (t z * 3 + writerTicks (w z + 1) (n z) (t z) +
        StreamPipeline.bitCount (w z + 1) (n z) (t z))) encIn encUnary :=
    binary_clog_two.comp (binary_add' (binary_add' (binary_mul' ht (const 3)) hu) hnReads)
  have hBorig := eventCircuitryOutPreBound_polyTime horig hr hW hkOrig
  have hCorig := eventCircuitryArgPrevBound_polyTime horig hr hW hkOrig ht
  have hBw := eventCircuitryOutPreBound_polyTime hwrit (const (encOut := encUnary) 40) hW hkWriter
  have hCw := eventCircuitryArgPrevBound_polyTime hwrit
    (const (encOut := encUnary) 40) hW hkWriter hu
  have hW1 := unary_add' hW (const 1)
  have hpw := unary_add' (unary_add' hW1 hW) (const 1)
  have hCatc {f : γ → ℕ} (hf : ComputableInPolyTime f encIn encUnary) :
      ComputableInPolyTime (fun z =>
        4 * ((w z + 1 + 1 + f z) + ((w z + 1 + 1 + (w z + 1 + (w z + 1))) + 1)) *
          (49 * f z + 80) + 2) encIn encUnary :=
    unary_add' (unary_mul' (unary_mul' (const 4)
      (unary_add' (unary_add' hW1 hf) (unary_add' (unary_add' hW1 (unary_add' hW hW)) (const 1))))
      (unary_add' (unary_mul' (const 49) hf) (const 80))) (const 2)
  have hCo := unary_add' (unary_add' (const 1)
    (unary_mul' hBorig (unary_add' (unary_mul' hpw (hCatc hdAdv)) (const 4)))) hCorig
  have hCwChk := unary_add' (unary_mul' (unary_add' (const 2) hpw)
    (unary_add' (unary_mul' (unary_add' (const 1) hpw) (hCatc hdW)) (const 2))) (const 2)
  exact unary_add' (unary_add' (const 1)
    (unary_mul' (unary_add' (unary_add' (unary_mul' hBorig (const 2)) hBw) (const 1))
      (unary_add' (unary_mul' (unary_add' (const 4) hpw) hCwChk) (const 4))))
    (unary_add' (unary_add' hCo hCw) (const 9))

end Cslib.WordRAM.RegisterTrace.Compiler.DagPolyTime
