/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.RoutingValues
public import CslibFrontier.Computability.Circuit.Boolean.Encoding
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
import CslibFrontier.Computability.Circuit.Boolean.Broadcast.ScanUniform
import CslibFrontier.Computability.Circuit.Boolean.Comparison.KeyEncoding
import CslibFrontier.Computability.Circuit.Boolean.CodeTemplate
import CslibFrontier.Computability.Circuit.Boolean.ParallelCode
import CslibFrontier.Computability.Circuit.Boolean.Sorting.PolyTime
import CslibFrontier.Foundations.Data.Fin.Prod
import CslibFrontier.Tactic.PolyTime

/-!
# Uniform generation of the shared value router

Each row begins with a key and one tag bit, followed by its value. After sorting, adjacent
rows compare their keys once. Each value position uses those same links to pass the source
value to the destination rows. The inverse network restores the original row order.

## Main results

* `routeValuesCircuit.uniform` builds the exact router code from unary dimensions for the
  batched lookup construction.

## References

* [Schlesinger, *Boolean circuit mass production formalization*][Schlesinger2026MassProduction]
-/

public section

namespace Cslib.Circuits.Boolean.broadcastCircuit

open Turing.MultiTapeTM ComputableInPolyTime

private def rowKey {n k : ℕ} (w : ℕ) (j : Fin n) (b : Fin k) :
    Fin (n * (k + 1 + w)) := finProdFinEquiv (j, Fin.castAdd w b.castSucc)

private def rowTag {n : ℕ} (k w : ℕ) (j : Fin n) :
    Fin (n * (k + 1 + w)) := finProdFinEquiv (j, Fin.castAdd w (Fin.last k))

private def rowValue {n w : ℕ} (k : ℕ) (j : Fin n) (b : Fin w) :
    Fin (n * (k + 1 + w)) := finProdFinEquiv (j, Fin.natAdd (k + 1) b)

private theorem sources_uniform {α : Type} {enc : α ↪ List Bool} {n k w : α → ℕ}
    (hn : ComputableInPolyTime n enc encUnary) (hk : ComputableInPolyTime k enc encUnary)
    (hw : ComputableInPolyTime w enc encUnary) :
    ComputableInPolyTime (fun p => (sources (count := n p) (rowTag (k p) (w p))
      (rowValue (w := w p) (k p))).code) enc encCode := by
  unfold sources
  have hsrc : ComputableInPolyTime (fun p => n p * (k p + 1 + w p)) enc encUnary := by polytime
  apply Circuit.computableInPolyTime_code_pi (unary_to_binary.comp hsrc) (by polytime)
  apply computableInPolyTime_code_and_toCircuit (by polytime)
  · apply computableInPolyTime_code_not_toCircuit (by polytime)
    apply computableInPolyTime_code_input_toCircuit
    simp only [rowTag, finProdFinEquiv_apply_val, Fin.val_castAdd, Fin.val_last]
    exact unary_to_binary.comp (by polytime)
  · apply computableInPolyTime_code_input_toCircuit
    simp only [rowValue, finProdFinEquiv_apply_val, Fin.val_natAdd]
    exact unary_to_binary.comp (by polytime)

private theorem links_uniform {α : Type} {enc : α ↪ List Bool} {n k w : α → ℕ}
    (hn : ComputableInPolyTime n enc encUnary) (hk : ComputableInPolyTime k enc encUnary)
    (hw : ComputableInPolyTime w enc encUnary) :
    ComputableInPolyTime (fun p => (adjacentEqualityCircuit (rowKey (n := n p) (k := k p)
      (w p))).code) enc encCode := by
  let ei := Circuit.encWithFinUnary enc n
  let prev (q : Σ p, Fin (n p)) : Fin (n q.1) := ⟨q.2.val - 1, by omega⟩
  have eqs : ComputableInPolyTime (fun q : Σ p, Fin (n p) =>
      (Formula.equalBits (rowKey (w q.1) (prev q))
        (rowKey (k := k q.1) (w q.1) q.2)).toCircuit.code)
      ei encCode := by
    apply equalBits_uniform (by polytime) (by polytime)
    · simp only [rowKey, finProdFinEquiv_apply_val, Fin.val_castAdd, Fin.val_castSucc, prev]
      exact unary_to_binary.comp (by polytime)
    · simp only [rowKey, finProdFinEquiv_apply_val, Fin.val_castAdd, Fin.val_castSucc]
      exact unary_to_binary.comp (by polytime)
  unfold adjacentEqualityCircuit
  apply Circuit.computableInPolyTime_code_pi (by polytime) hn
  have heq := ite_decide (encA := ei) (condition := fun q : Σ p, Fin (n p) => 0 < q.2.val)
    (by polytime) eqs (computableInPolyTime_code_const_toCircuit
      (n := fun q => n q.1 * (k q.1 + 1 + w q.1)) false (by polytime))
  apply heq.of_enc_eq
  intro q
  split_ifs <;> rfl

private theorem out_val (n h w : ℕ) (i : Fin (n * (h + w))) : (outputWire n h w i).val =
    if i.val % (h + w) < h then i.val
    else n * (h + w) + (i.val / (h + w) + n * (i.val % (h + w) - h)) := by
  obtain ⟨⟨j, b⟩, rfl⟩ := finProdFinEquiv.surjective i
  rw [finProdFinEquiv_val_div, finProdFinEquiv_val_mod]
  refine Fin.addCases (fun lo => ?_) (fun hi => ?_) b <;>
    simp [outputWire, finProdFinEquiv_apply_val]

/-- Generate the entire broadcast stage used by batched lookup, including comparison of
neighboring keys, masking all source values, shared prefix scans and header restoration.
The header consists of the key followed by a single tag bit. -/
private theorem uniform {α : Type} {enc : α ↪ List Bool} {n k w : α → ℕ}
    (hn : ComputableInPolyTime n enc encUnary) (hk : ComputableInPolyTime k enc encUnary)
    (hw : ComputableInPolyTime w enc encUnary) :
    ComputableInPolyTime (fun p => (broadcastCircuit Fin.castSucc (Fin.last (k p))
      (n p) (w p)).code) enc encCode := by
  have hall : ComputableInPolyTime (fun p => n p * (k p + 1 + w p)) enc encUnary := by polytime
  have hnb := unary_to_binary.comp hall
  unfold broadcastCircuit values
  apply Circuit.computableInPolyTime_code_comp hnb
  · apply Circuit.computableInPolyTime_code_wiring hall
    simp only [out_val]
    exact unary_to_binary.comp (by polytime)
  · exact Circuit.computableInPolyTime_code_append hnb (Circuit.computableInPolyTime_code_id hall)
      (Circuit.computableInPolyTime_code_comp hnb (scans_uniform hn hw)
        (Circuit.computableInPolyTime_code_append hnb (sources_uniform hn hk hw)
          (links_uniform hn hk hw)))

end Cslib.Circuits.Boolean.broadcastCircuit

namespace Cslib.Circuits.Boolean.routeValuesCircuit

open Turing.MultiTapeTM ComputableInPolyTime

private theorem answer_uniform {α : Type} {enc : α ↪ List Bool} {n h w : α → ℕ}
    (hn : ComputableInPolyTime n enc encUnary) (hh : ComputableInPolyTime h enc encUnary)
    (hw : ComputableInPolyTime w enc encUnary) :
    ComputableInPolyTime (fun a => (answerWiring (n a) (h a) (w a)).code) enc encCode := by
  unfold answerWiring
  apply Circuit.computableInPolyTime_code_wiring (by polytime)
  simp only [finProdFinEquiv_apply_val, Fin.val_natAdd]
  exact unary_to_binary.comp (by polytime)

private theorem matchingSelector_val (k w : ℕ) (i : Fin (k + 1)) :
    (matchingSelector Fin.castSucc (Fin.last k) w i).val = i.val := by
  refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [matchingSelector]

/-- Generate the shared routing network from unary dimensions, including the traced sort,
the broadcast, and the inverse network on the values. Each header is a `k`-bit key
(`Fin.castSucc`) followed immediately by its tag (`Fin.last k`). -/
theorem uniform {α : Type} {enc : α ↪ List Bool} {d k w : α → ℕ}
    (hk : ComputableInPolyTime k enc encUnary)
    (hw : ComputableInPolyTime w enc encUnary)
    (hn : ComputableInPolyTime (fun a => BitonicSort.arity (d a)) enc encUnary) :
    ComputableInPolyTime (fun a => (routeValuesCircuit Fin.castSucc (Fin.last (k a)) (d a)
      (w a)).code) enc encCode := by
  have hr : ComputableInPolyTime
      (fun p => BitonicSort.arity (d p) * (k p + 1 + w p)) enc encNat := by polytime
  obtain ⟨hforward, hback⟩ := bitonicSortTraceCircuit.uniform_with_inverse
    (key := fun a => matchingSelector Fin.castSucc (Fin.last (k a)) (w a))
    hn (by polytime) (by polytime) hw (by simp only [matchingSelector_val]; polytime)
  have hsize := bitonicSortTraceCircuit.sortTraceSize_uniform hn
  unfold routeValuesCircuit
  apply Circuit.computableInPolyTime_code_comp hr hback
  apply Circuit.computableInPolyTime_code_comp hr _ hforward
  simp only [← parallelCode_code]
  exact computableInPolyTime_parallelCode (by polytime) hr
    (Circuit.computableInPolyTime_code_id (by polytime))
    (Circuit.computableInPolyTime_code_comp hr
      (answer_uniform hn (by polytime) hw) (broadcastCircuit.uniform hn hk hw))

end Cslib.Circuits.Boolean.routeValuesCircuit
