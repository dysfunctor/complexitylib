/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.CircuitDagBuilder
public import CslibFrontier.Computability.Circuit.Boolean.Sorting.LayerEncoding
public import CslibFrontier.Computability.Circuit.Boolean.CircuitDagSortTrace
public import CslibFrontier.Computability.Circuit.Boolean.Sorting.LayerWireExpr
public import CslibFrontier.Computability.Circuit.Boolean.BatchLookup
public import CslibFrontier.Computability.WordRAM.Trace.InstructionFetch
import all CslibFrontier.Computability.Circuit.Boolean.Broadcast
import all CslibFrontier.Computability.Circuit.Boolean.RoutingValues
import all CslibFrontier.Computability.Circuit.Boolean.BatchOr
import all CslibFrontier.Computability.Circuit.Boolean.BatchLookup
import all CslibFrontier.Computability.Circuit.Boolean.Sorting
import all CslibFrontier.Computability.WordRAM.Trace.InstructionFetch

/-!
# `Dag` builders for bitonic sorters, broadcast, routing, and compact ROM lookup

This module constructs shared-subcircuit `Dag` nodes for:

* `bitonicSortTraceCircuit` and `bitonicSortCircuit` (using `.parallel` for `halves`, `O(d)` nodes);
* `bitonicUnsortCircuit` (`O(d)` nodes);
* `broadcastCircuit Fin.castSucc (Fin.last k) count width` (`O(1)` nodes using `AugFamily`);
* `routeValuesCircuit Fin.castSucc (Fin.last k) d width` (`O(d)` nodes);
* `InstructionFetch.compactLookup w ticks p` (`O(d)` nodes using `SubstExpr.bitLsb` / `advLsb`).

Every builder preserves `DagState.Valid` (`WF ∧ WiresBounded`) and produces `DagState.Has`.
-/

@[expose] public section

namespace Cslib.WordRAM.RegisterTrace.Compiler

open Circuits Circuits.Boolean Jobs
open BitonicSort (arity mergeTraceSize sortTraceSize)
open bitonicSortTraceCircuit (comparator halves layer unlayer unhalves)
open WireExpr (idE shiftE affine digits cond divE modE)

/-! ### Parallel code identity for `bitonicSortTraceCircuit.halves` -/

/-- The raw code of `(left ∘ firstHalf).append (right ∘ secondHalf)` equals `(left.parallel right)`.
Using `.parallel` instead of `.append` keeps traced sorters free of `.append` nodes. -/
theorem code_halves_append_eq_parallel {a b n r : ℕ}
    (left : Circuit signature (n * r) (a * 2 + n * r))
    (right : Circuit signature (n * r) (b * 2 + n * r)) :
    ((left.comp (Circuit.wiring signature (bitonicMergeCircuit.firstHalf n r))).append
      (right.comp (Circuit.wiring signature (bitonicMergeCircuit.secondHalf n r)))).code =
      (left.parallel right).code := by
  have hL : (Circuit.wiring signature (bitonicMergeCircuit.firstHalf n r)).code =
      ([], List.range (n * r)) := by
    rw [Circuit.code_wiring_eq_map (g := id) (bitonicMergeCircuit.firstHalf_val n r), List.map_id]
  have hR : (Circuit.wiring signature (bitonicMergeCircuit.secondHalf n r)).code =
      ([], (List.range (n * r)).map (n * r + ·)) :=
    Circuit.code_wiring_eq_map (g := (n * r + ·)) (bitonicMergeCircuit.secondHalf_val n r)
  rw [Circuit.code_append, Circuit.code_comp, Circuit.code_comp, hL, hR, ← parallelCode_code]
  simp only [Circuit.appendCode, Circuit.compCode, parallelCode, List.nil_append,
    List.map_map, Function.comp_def, Nat.add_mul]

/-! ### Wire and substitution expressions for broadcast, routing, and compact ROM lookup -/

/-- Nested `cond 0 (2 * count)` wire expression for `broadcastCircuit.scans`'s input wiring.
Size and fanout are `O(width)` with zero `digits` nodes, so it is always `Nondeg`. -/
def scansWireExpr (count width : ℕ) : ℕ → WireExpr
  | 0 => idE
  | rem + 1 =>
    let bit := width - (rem + 1)
    cond 0 (2 * count)
      (cond 0 count (shiftE (bit * count)) (shiftE (width * count)))
      (scansWireExpr count width rem)

theorem nondeg_scansWireExpr (count width rem : ℕ) : (scansWireExpr count width rem).Nondeg := by
  induction rem with
  | zero => simp [scansWireExpr, WireExpr.Nondeg]
  | succ rem ih => simp [scansWireExpr, WireExpr.Nondeg, ih]

/-- Each remaining bit contributes two more branches to the scan. -/
theorem fanout_scansWireExpr (count width : ℕ) :
    ∀ rem, (scansWireExpr count width rem).fanout ≤ 2 * rem + 1
  | 0 => by simp [scansWireExpr, WireExpr.fanout]
  | rem + 1 => by
    simp only [scansWireExpr, WireExpr.fanout]
    have ih := fanout_scansWireExpr count width rem
    omega

theorem eval_scansWireExpr_aux (count width : ℕ) :
    ∀ rem ≤ width, ∀ bit off, bit < rem → off < 2 * count →
      (scansWireExpr count width rem).eval (bit * (2 * count) + off) =
        if off < count then (width - rem + bit) * count + off
        else width * count + (off - count)
  | 0, _, _, _, hbit, _ => absurd hbit (Nat.not_lt_zero _)
  | rem + 1, hle, 0, off, _, hoff => by
    simp only [scansWireExpr, Nat.zero_mul, Nat.zero_add, Nat.add_zero]
    rw [WireExpr.eval_cond_zero_of_lt hoff]
    by_cases hc : off < count
    · rw [ite_eq_left hc, WireExpr.eval_cond_zero_of_lt hc]; simp only [WireExpr.eval_affine]; omega
    · rw [ite_eq_right hc, show off = count + (off - count) by omega, WireExpr.eval_cond_zero_add]
      simp only [WireExpr.eval_affine]; omega
  | rem + 1, hle, bit + 1, off, hbit, hoff => by
    simp only [scansWireExpr]
    rw [show (bit + 1) * (2 * count) + off = 2 * count + (bit * (2 * count) + off) by ring,
      WireExpr.eval_cond_zero_add,
      eval_scansWireExpr_aux count width rem (by omega) bit off (by omega) hoff,
      show width - rem + bit = width - (rem + 1) + (bit + 1) by omega]

theorem eval_scansWireExpr (count width : ℕ) (i : Fin (width * (count + count))) :
    (scansWireExpr count width width).eval i.val =
      ((finProdFinEquiv.sumCongr (Equiv.refl _)).trans finSumFinEquiv
        ((fun p : Fin width × (Fin count ⊕ Fin count) =>
            p.2.elim (fun r => Sum.inl (p.1, r)) Sum.inr)
          ((((Equiv.refl _).prodCongr finSumFinEquiv).trans finProdFinEquiv).symm i))).val := by
  let e := ((Equiv.refl (Fin width)).prodCongr (finSumFinEquiv (m := count) (n := count))).trans
    finProdFinEquiv
  obtain ⟨⟨b, f⟩, rfl⟩ := e.surjective i
  rw [show (((Equiv.refl _).prodCongr finSumFinEquiv).trans finProdFinEquiv).symm (e (b, f)) =
      (b, f) from e.symm_apply_apply (b, f)]
  have step (off : ℕ) (hoff : off < 2 * count) :
      (scansWireExpr count width width).eval (off + (count + count) * b.val) =
        if off < count then b.val * count + off else width * count + (off - count) := by
    rw [show off + (count + count) * b.val = b.val * (2 * count) + off by ring,
      eval_scansWireExpr_aux count width width le_rfl b.val off b.isLt hoff,
      Nat.sub_self, Nat.zero_add]
  cases f with
  | inl r =>
    simp only [e, Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.refl_apply, Prod.map_apply,
      finProdFinEquiv_apply_val, finSumFinEquiv_apply_left, Fin.val_castAdd,
      Equiv.sumCongr_apply, Sum.map_inl, Sum.elim_inl, step r.val (by omega), ite_eq_left r.isLt]
    ring
  | inr r =>
    simp only [e, Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.refl_apply, Prod.map_apply,
      finProdFinEquiv_apply_val, finSumFinEquiv_apply_right, Fin.val_natAdd,
      Equiv.sumCongr_apply, Sum.map_inr, Sum.elim_inr, step (count + r.val) (by omega),
      ite_eq_right (by omega : ¬count + r.val < count), Nat.add_sub_cancel_left]

/-- Wire expression for `broadcastCircuit.outputWire`. -/
def broadcastOutputExpr (count headerWidth width : ℕ) : WireExpr :=
  if count = 0 then idE
  else
    let R := headerWidth + width
    cond R headerWidth idE (digits R (affine 1 (count * R)) (affine count 0))

theorem nondeg_broadcastOutputExpr (count headerWidth width : ℕ) :
    (broadcastOutputExpr count headerWidth width).Nondeg := by
  unfold broadcastOutputExpr
  split_ifs with hc
  · simp [WireExpr.Nondeg]
  · simp [WireExpr.Nondeg]; omega

theorem eval_broadcastOutputExpr (count headerWidth width : ℕ)
    (i : Fin (count * (headerWidth + width))) :
    (broadcastOutputExpr count headerWidth width).eval i.val =
      (broadcastCircuit.outputWire count headerWidth width i).val := by
  have hc : count ≠ 0 := by intro h; have := i.isLt; simp [h] at this
  obtain ⟨⟨r, b⟩, rfl⟩ := finProdFinEquiv.surjective i
  simp only [broadcastOutputExpr, ite_eq_right hc, broadcastCircuit.outputWire,
    Equiv.symm_apply_apply, finProdFinEquiv_apply_val]
  refine Fin.addCases (fun bit => ?_) (fun bit => ?_) b
  · simp [WireExpr.eval_cond_of_lt bit.isLt]
  · simp only [Fin.addCases_right, Fin.val_natAdd, finProdFinEquiv_apply_val]
    rw [WireExpr.eval_cond_add (by omega), WireExpr.eval_digits_add_mul (by omega)]
    simp only [WireExpr.eval_affine]
    ring

/-- Wire expression for `routeValuesCircuit.answerWiring`. -/
def answerWiringExpr (h width : ℕ) : WireExpr :=
  if width = 0 then idE else digits width (affine (h + width) h) idE

theorem nondeg_answerWiringExpr (h width : ℕ) : (answerWiringExpr h width).Nondeg := by
  unfold answerWiringExpr
  split_ifs with hw
  · simp [WireExpr.Nondeg]
  · simp [WireExpr.Nondeg]; omega

theorem eval_answerWiringExpr (n h width : ℕ) (i : Fin (n * width)) :
    (answerWiringExpr h width).eval i.val =
      (let jb := finProdFinEquiv.symm i; finProdFinEquiv (jb.1, Fin.natAdd h jb.2)).val := by
  have hw : width ≠ 0 := by intro h0; have := i.isLt; simp [h0] at this
  obtain ⟨⟨r, b⟩, rfl⟩ := finProdFinEquiv.surjective i
  simp only [answerWiringExpr, ite_eq_right hw, Equiv.symm_apply_apply,
    finProdFinEquiv_apply_val, Fin.val_natAdd]
  rw [WireExpr.eval_digits_add_mul b.isLt]
  simp only [WireExpr.eval_affine]
  ring

/-- Skipping the fixed-width header of each record preserves payload order. -/
theorem strictMono_answerWiringExpr (h width : ℕ) : StrictMono (answerWiringExpr h width).eval := by
  intro a b hab
  by_cases hw : width = 0
  · simpa only [answerWiringExpr, hw, ↓reduceIte, WireExpr.eval, one_mul, Nat.add_zero] using hab
  have hd : h * (a / width) ≤ h * (b / width) := Nat.mul_le_mul_left h (Nat.div_le_div_right hab.le)
  have ha := Nat.mod_add_div a width
  have hb := Nat.mod_add_div b width
  simp only [answerWiringExpr, ite_eq_right hw, WireExpr.eval, Nat.add_mul, one_mul]
  omega

/-- Substitution expression for `compactLookup w ticks p`.
Encodes the ROM of size `2 ^ pcBits p.length` in four word lists (`opcode`, `a`, `b`, `c`) via
`SubstExpr.bitLsb` and `SubstExpr.advLsb`. -/
def compactLookupSubstExpr {r : ℕ} (w ticks : ℕ) (p : List (Instruction .exact r)) : SubstExpr :=
  let k := pcBits p.length
  let v := 5 + (w + (w + w))
  let R := k + 1 + v
  let sources := 2 ^ k
  let opcodes := (List.range sources).map fun s => (fields p[s]?).opcode
  let as := (List.range sources).map fun s => (fields p[s]?).first
  let bs := (List.range sources).map fun s => (fields p[s]?).second
  let cs := (List.range sources).map fun s => (fields p[s]?).third
  let queryKey : SubstExpr :=
    if k = 0 then .const false else .inp (digits R (affine k 0) idE)
  let queryRow : SubstExpr :=
    .cond R k queryKey (.cond R 1 (.const true) (.const false))
  let sourceVal : SubstExpr :=
    .cond R 5 (.advLsb 0 opcodes (divE R) (modE R))
      (.cond R w (.advLsb 0 as (divE R) (modE R))
        (.cond R w (.advLsb 0 bs (divE R) (modE R))
          (.advLsb 0 cs (divE R) (modE R))))
  let sourceRow : SubstExpr :=
    .cond R k (.bitLsb (divE R) (modE R)) (.cond R 1 (.const false) sourceVal)
  let padRow : SubstExpr :=
    .cond R k (.const false) (.cond R 1 (.const true) (.const false))
  .cond 0 (ticks * R) queryRow (.cond 0 (sources * R) sourceRow padRow)

theorem eval_compactLookupSubstExpr {r : ℕ} (w ticks : ℕ) (p : List (Instruction .exact r))
    (i : Fin (arity (batchLookupCircuit.depth ticks (pcBits p.length)) *
      (pcBits p.length + 1 + (5 + (w + (w + w)))))) :
    (compactLookupSubstExpr w ticks p).eval i.val =
      (batchOrCircuit.substitution
        (fun s : Fin (2 ^ pcBits p.length) =>
          Sum.inr ∘ (BitString.equivFin _).symm s)
        (fun s => Sum.inr ∘
          (fun a (b : Fin (5 + (w + (w + w)))) =>
            instructionBit w (fields p[(BitString.equivFin _ a).val]?) b.val)
            ((BitString.equivFin _).symm s))
        (fun req b => Sum.inl (finProdFinEquiv (req, b)))
        (batchLookupCircuit.add_padding_eq_arity ticks (pcBits p.length))
        i).map Fin.val id := by
  have hpad := batchLookupCircuit.add_padding_eq_arity ticks (pcBits p.length)
  obtain ⟨⟨row, col⟩, rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨row', rfl⟩ := (finCongr hpad).surjective row
  simp only [batchOrCircuit.substitution, Equiv.symm_apply_apply, finProdFinEquiv_apply_val,
    finCongr_apply, Fin.val_cast, Fin.cast_cast, Fin.cast_refl, id_eq]
  unfold compactLookupSubstExpr
  dsimp only
  let k := pcBits p.length
  let v := 5 + (w + (w + w))
  let R := k + 1 + v
  have inside {count : ℕ} (j : Fin count) : col.val + R * j.val < count * R := by
    have h := Nat.mul_le_mul_right R (show j.val + 1 ≤ count from j.isLt)
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm j.val] at h
    omega
  have rowTemplate (key value : SubstExpr) (b : Bool) (j : ℕ)
      {α : Type} (kf : Fin k → α ⊕ Bool) (vf : Fin v → α ⊕ Bool) {g : α → ℕ}
      (c : Fin (k + 1 + v))
      (hk : ∀ kb : Fin k, key.eval (kb.val + R * j) = (kf kb).map g id)
      (hv : ∀ vb : Fin v, value.eval (vb.val + R * j) = (vf vb).map g id) :
      (SubstExpr.cond R k key (.cond R 1 (.const b) value)).eval (c.val + R * j) =
        (Fin.append (Fin.snoc kf (.inr b)) vf c).map g id := by
    refine Fin.addCases (fun hd => ?_) (fun vb => ?_) c
    · refine Fin.lastCases ?_ (fun kb => ?_) hd
      · simp only [Fin.val_castAdd, Fin.val_last, Fin.append_left, Fin.snoc_last, Sum.map_inr,
          id_eq]
        rw [show k + R * j = k + 0 + R * j from rfl, SubstExpr.eval_cond_add (by omega),
          SubstExpr.eval_cond_of_lt (by omega)]
        rfl
      · simp only [Fin.val_castAdd, Fin.val_castSucc, Fin.append_left, Fin.snoc_castSucc]
        rw [SubstExpr.eval_cond_of_lt kb.isLt, hk kb]
    · simp only [Fin.val_natAdd, Fin.append_right]
      rw [Nat.add_assoc k 1 vb.val, SubstExpr.eval_cond_add (by omega),
        SubstExpr.eval_cond_add (by omega), hv vb]
  refine Fin.addCases (fun req => ?_) (Fin.addCases (fun src => ?_) (fun pd => ?_)) row'
  · simp only [Fin.val_castAdd, batchOrCircuit.rows, Fin.append_left]
    rw [SubstExpr.eval_cond_zero_of_lt (inside req)]
    refine rowTemplate _ _ true req.val _ _ col (fun kb => ?_) (fun _ => rfl)
    simp only [Sum.map_inl, finProdFinEquiv_apply_val]
    rw [ite_eq_right (Nat.ne_of_gt (Nat.zero_lt_of_lt kb.isLt)), SubstExpr.eval_inp,
      WireExpr.eval_digits_add_mul (by omega : kb.val < R)]
    simp only [WireExpr.eval_affine, Sum.inl.injEq]
    ring
  · simp only [Fin.val_natAdd, Fin.val_castAdd, batchOrCircuit.rows, Fin.append_right,
      Fin.append_left]
    rw [show col.val + R * (ticks + src.val) = ticks * R + (col.val + R * src.val) by ring,
      SubstExpr.eval_cond_zero_add, SubstExpr.eval_cond_zero_of_lt (inside src)]
    refine rowTemplate _ _ false src.val _ _ col (fun kb => ?_) (fun vb => ?_)
    · simp only [Function.comp_apply, Sum.map_inr, id_eq, SubstExpr.eval_bitLsb]
      rw [WireExpr.eval_digits_add_mul (by omega), WireExpr.eval_digits_add_mul (by omega)]
      simp [BitString.equivFin_symm_apply]
    · simp only [Function.comp_apply, Equiv.apply_symm_apply, Sum.map_inr, id_eq]
      have field (f : ℕ → ℕ) {j : ℕ} (hj : j < R) :
          (SubstExpr.advLsb 0 ((List.range (2 ^ k)).map f) (divE R) (modE R)).eval
            (j + R * src.val) = .inr ((f src.val).testBit j) := by
        simp [SubstExpr.eval_advLsb, divE, modE, WireExpr.eval_digits_add_mul hj,
          List.getD_eq_getElem?_getD, show src.val < 2 ^ k from src.isLt]
      have step {m j : ℕ} {e₁ e₂ : SubstExpr} {b₁ b₂ : Bool}
          (h₁ : j < m → e₁.eval (j + R * src.val) = .inr b₁)
          (h₂ : ¬ j < m → e₂.eval (j - m + R * src.val) = .inr b₂) (hj : j < R) :
          (SubstExpr.cond R m e₁ e₂).eval (j + R * src.val) = .inr (if j < m then b₁ else b₂) := by
        by_cases hlt : j < m
        · rw [ite_eq_left hlt, SubstExpr.eval_cond_of_lt hlt, h₁ hlt]
        · rw [ite_eq_right hlt, show j + R * src.val = m + (j - m) + R * src.val by omega,
            SubstExpr.eval_cond_add (by omega), h₂ hlt]
      exact step (fun _ => field _ (by omega)) (fun _ =>
        step (fun _ => field _ (by omega)) (fun _ =>
          step (fun _ => field _ (by omega)) (fun _ => field _ (by omega)) (by omega))
          (by omega)) (by omega)
  · simp only [Fin.val_natAdd, batchOrCircuit.rows, Fin.append_right, Function.comp_apply,
      Sum.map_inr, id_eq]
    rw [show col.val + R * (ticks + (2 ^ k + pd.val)) =
          ticks * R + (2 ^ k * R + (col.val + R * pd.val)) by ring,
      SubstExpr.eval_cond_zero_add, SubstExpr.eval_cond_zero_add]
    refine (rowTemplate _ _ true pd.val (α := ℕ) (fun _ => .inr false) (fun _ => .inr false)
      (g := id) col (fun _ => rfl) (fun _ => rfl)).trans ?_
    dsimp only [k, v]
    exact Fin.addCases (Fin.lastCases (by simp) fun _ => by simp) (fun _ => by simp) col

/-! ### `DagState` builders for traced sorters, reversal, broadcast, routing, and compact lookup -/

namespace DagState

/-- `chain_ext [e₁, ..., eₙ]` composes the extensions `e₁`, ..., `eₙ` in order. -/
scoped syntax "chain_ext" "[" term,+ "]" : term
macro_rules
  | `(chain_ext [$e]) => `($e)
  | `(chain_ext [$e, $es,*]) => `(DagState.Extends.trans $e (chain_ext [$es,*]))

/-- `dag_push e v h := pf` names the extension, validity and node facts of a push. -/
scoped macro "dag_push " e:ident v:ident h:ident " := " pf:term : tactic =>
  `(tactic| obtain ⟨$e, $v, $h⟩ := push_with_extension ($pf))

/-- Build a traced comparison layer `layer key n ascending` given a node for its comparator. -/
def buildLayer (s : DagState) (r n cmp : ℕ) : DagState × ℕ :=
  let (s, g) := s.push (.wire ((n + n) * r) (n * (r + r)) (DagSort.gatherExpr n r))
  let (s, rep) := s.push (.replicate (r + r) n cmp)
  let (s, inner) := s.push (.comp ((n + n) * r) rep g)
  let (s, w) := s.push (.wire (n * (2 + (r + r))) (n * 2 + (n + n) * r)
    (DagSort.layerScatterExpr n r))
  s.push (.comp ((n + n) * r) w inner)

theorem buildLayer_spec {s : DagState} (hV : s.Valid) {k r : ℕ} (key : Fin k → Fin r)
    (n : ℕ) (ascending : Bool) {cmp : ℕ} (hcmp : s.Has cmp (comparator key ascending)) :
    let res := s.buildLayer r n cmp
    s.Extends res.1 ∧ res.1.Valid ∧ res.1.Has res.2 (layer key n ascending) ∧
      res.1.nodes.length = s.nodes.length + 5 := by
  dsimp only [buildLayer]
  dag_push e1 v1 hg := push_wire hV (DagSort.gatherExpr n r) _ (DagSort.eval_gatherExpr n r)
  dag_push e2 v2 hrep := push_replicate v1 n (e1.has hV.1 hcmp)
  dag_push e3 v3 hinner := push_comp v2 (e2.has v1.1 hg) hrep
  dag_push e4 v4 hw :=
    push_wire v3 (DagSort.layerScatterExpr n r) _ (DagSort.eval_layerScatterExpr n r)
  dag_push e5 v5 hres := push_comp v4 (e4.has v3.1 hinner) hw
  exact ⟨chain_ext [e1, e2, e3, e4, e5], v5, hres, by simp only [push_length]⟩

/-- Build `halves left right` using `.parallel` followed by `collectWiring`. -/
def buildHalves (s : DagState) (a b n r l rt : ℕ) : DagState × ℕ :=
  let (s, par) := s.push (.parallel (n * r) (n * r) l rt)
  let (s, w) := s.push (.wire (a * 2 + n * r + (b * 2 + n * r))
    ((a + b) * 2 + (n + n) * r) (DagSort.collectExpr a b n r))
  s.push (.comp ((n + n) * r) w par)

theorem buildHalves_spec {s : DagState} (hV : s.Valid) {a b n r l rt : ℕ}
    {left : Circuit signature (n * r) (a * 2 + n * r)}
    {right : Circuit signature (n * r) (b * 2 + n * r)}
    (hl : s.Has l left) (hr : s.Has rt right) :
    let res := s.buildHalves a b n r l rt
    s.Extends res.1 ∧ res.1.Valid ∧ res.1.Has res.2 (halves left right) ∧
      res.1.nodes.length = s.nodes.length + 3 := by
  dsimp only [buildHalves]
  dag_push e1 v1 hpar := push_parallel hV hl hr
  have hpar' :=
    hpar.congr_inputs (Nat.add_mul n n r).symm (code_halves_append_eq_parallel left right).symm
  dag_push e2 v2 hw := push_wire_of_realizes v1 (DagSort.collectExpr a b n r) _
    (Dag.realizes_collectWiring (push_getElem?_self _ _))
  dag_push e3 v3 hres := push_comp v2 (e2.has v1.1 hpar') hw
  exact ⟨chain_ext [e1, e2, e3], v3, hres, by simp only [push_length]⟩

/-- Build `chain first second` given nodes for `first` and `second`. -/
def buildChain (s : DagState) (input a b n m r fst snd : ℕ) : DagState × ℕ :=
  let (s, idn) := s.push (.wire (a * 2) (a * 2) idE)
  let (s, par) := s.push (.parallel (a * 2) (n * r) idn snd)
  let (s, inner) := s.push (.comp input par fst)
  let (s, w) := s.push (.wire (a * 2 + (b * 2 + m * r)) ((a + b) * 2 + m * r) idE)
  s.push (.comp input w inner)

theorem buildChain_spec {s : DagState} (hV : s.Valid) {input a b n m r fst snd : ℕ}
    {first : Circuit signature input (a * 2 + n * r)}
    {second : Circuit signature (n * r) (b * 2 + m * r)}
    (hf : s.Has fst first) (hs : s.Has snd second) :
    let res := s.buildChain input a b n m r fst snd
    s.Extends res.1 ∧ res.1.Valid ∧ res.1.Has res.2 (bitonicSortTraceCircuit.chain first second) ∧
      res.1.nodes.length = s.nodes.length + 5 := by
  dsimp only [buildChain]
  dag_push e1 v1 hid := push_id hV (a * 2)
  dag_push e2 v2 hpar := push_parallel v1 hid (e1.has hV.1 hs)
  dag_push e3 v3 hinner := push_comp v2 ((chain_ext [e1, e2]).has hV.1 hf) hpar
  dag_push e4 v4 hw :=
    push_wire_of_realizes v3 idE _ (Dag.realizes_chainWiring (push_getElem?_self _ _))
  dag_push e5 v5 hres := push_comp v4 (e4.has v3.1 hinner) hw
  exact ⟨chain_ext [e1, e2, e3, e4, e5], v5, hres, by simp only [push_length]⟩

/-- Recursive builder returning `(s', mergeT, mergeF, sortT, sortF)` for depth `d`. -/
def buildSortTraceAux (r cmpT cmpF : ℕ) : ℕ → DagState → DagState × ℕ × ℕ × ℕ × ℕ
  | 0, s =>
    let (s, id0) := s.push (.wire r r idE)
    (s, id0, id0, id0, id0)
  | d + 1, s =>
    let (s, mT, mF, sT, sF) := buildSortTraceAux r cmpT cmpF d s
    let n := arity d
    let mt := mergeTraceSize d
    let st := sortTraceSize d
    let (s, lT) := s.buildLayer r n cmpT
    let (s, lF) := s.buildLayer r n cmpF
    let (s, hmT) := s.buildHalves mt mt n r mT mT
    let (s, hmF) := s.buildHalves mt mt n r mF mF
    let (s, mT') := s.buildChain ((n + n) * r) n (mt + mt) (n + n) (n + n) r lT hmT
    let (s, mF') := s.buildChain ((n + n) * r) n (mt + mt) (n + n) (n + n) r lF hmF
    let (s, hs) := s.buildHalves st st n r sT sF
    let (s, sT') := s.buildChain ((n + n) * r) (st + st) (mergeTraceSize (d + 1))
      (n + n) (n + n) r hs mT'
    let (s, sF') := s.buildChain ((n + n) * r) (st + st) (mergeTraceSize (d + 1))
      (n + n) (n + n) r hs mF'
    (s, mT', mF', sT', sF')

theorem buildSortTraceAux_spec {k r : ℕ} (key : Fin k → Fin r) {cmpT cmpF : ℕ} :
    ∀ d (s : DagState), s.Valid →
      s.Has cmpT (comparator key true) →
      s.Has cmpF (comparator key false) →
      let (next, mergeT, mergeF, sortT, sortF) := buildSortTraceAux r cmpT cmpF d s
      s.Extends next ∧ next.Valid ∧
        next.Has mergeT (bitonicMergeTraceCircuit key d true) ∧
        next.Has mergeF (bitonicMergeTraceCircuit key d false) ∧
        next.Has sortT (bitonicSortTraceCircuit key d true) ∧
        next.Has sortF (bitonicSortTraceCircuit key d false) ∧
        next.nodes.length = s.nodes.length + 1 + 39 * d
  | 0, s, hV, _, _ => by
    dsimp only [buildSortTraceAux]
    dag_push e1 v1 hid := push_id hV r
    exact ⟨e1, v1,
      ⟨hid.1, by simp [hid.2.1, arity], Dag.realizes_mergeTrace_zero key true hid.2.2⟩,
      ⟨hid.1, by simp [hid.2.1, arity], Dag.realizes_mergeTrace_zero key false hid.2.2⟩,
      ⟨hid.1, by simp [hid.2.1, arity], Dag.realizes_sortTrace_zero key true hid.2.2⟩,
      ⟨hid.1, by simp [hid.2.1, arity], Dag.realizes_sortTrace_zero key false hid.2.2⟩,
      by simp [push_length]⟩
  | d + 1, s, hV, hcT, hcF => by
    dsimp only [buildSortTraceAux]
    obtain ⟨e0, v0, hmT, hmF, hsT, hsF, hlen0⟩ := buildSortTraceAux_spec key d s hV hcT hcF
    obtain ⟨e1, v1, hlT, hlen1⟩ := buildLayer_spec v0 key (arity d) true (e0.has hV.1 hcT)
    obtain ⟨e2, v2, hlF, hlen2⟩ :=
      buildLayer_spec v1 key (arity d) false ((chain_ext [e0, e1]).has hV.1 hcF)
    obtain ⟨e3, v3, hhmT, hlen3⟩ :=
      buildHalves_spec v2 ((chain_ext [e1, e2]).has v0.1 hmT) ((chain_ext [e1, e2]).has v0.1 hmT)
    obtain ⟨e4, v4, hhmF, hlen4⟩ := buildHalves_spec v3
      ((chain_ext [e1, e2, e3]).has v0.1 hmF) ((chain_ext [e1, e2, e3]).has v0.1 hmF)
    obtain ⟨e5, v5, hmT', hlen5⟩ :=
      buildChain_spec v4 ((chain_ext [e2, e3, e4]).has v1.1 hlT) (e4.has v3.1 hhmT)
    obtain ⟨e6, v6, hmF', hlen6⟩ :=
      buildChain_spec v5 ((chain_ext [e3, e4, e5]).has v2.1 hlF) (e5.has v4.1 hhmF)
    have e06 := chain_ext [e1, e2, e3, e4, e5, e6]
    obtain ⟨e7, v7, hhs, hlen7⟩ := buildHalves_spec v6 (e06.has v0.1 hsT) (e06.has v0.1 hsF)
    have hmT'c : Has _ _ (bitonicMergeTraceCircuit key (d + 1) true) :=
      (chain_ext [e6, e7]).has v5.1 hmT'
    obtain ⟨e8, v8, hsT', hlen8⟩ := buildChain_spec v7 hhs hmT'c
    have hmF'c : Has _ _ (bitonicMergeTraceCircuit key (d + 1) false) :=
      (chain_ext [e7, e8]).has v6.1 hmF'
    obtain ⟨e9, v9, hsF', hlen9⟩ := buildChain_spec v8 (e8.has v7.1 hhs) hmF'c
    refine ⟨chain_ext [e0, e06, e7, e8, e9], v9, (chain_ext [e6, e7, e8, e9]).has v5.1 hmT',
      (chain_ext [e7, e8, e9]).has v6.1 hmF', e9.has v8.1 hsT', hsF', ?_⟩
    dsimp only [arity] at *; omega

/-- Build `bitonicSortTraceCircuit key d true` in `O(d)` nodes. -/
def buildSortTrace (s : DagState) {k r : ℕ} (key : Fin k → Fin r) (d : ℕ) : DagState × ℕ :=
  let (s, cmpT) := s.push (.leaf (r + r) (comparator key true).code)
  let (s, cmpF) := s.push (.leaf (r + r) (comparator key false).code)
  let (s, _, _, sT, _) := buildSortTraceAux r cmpT cmpF d s
  (s, sT)

theorem buildSortTrace_spec {s : DagState} (hV : s.Valid) {k r : ℕ} (key : Fin k → Fin r)
    (d : ℕ) :
    let res := s.buildSortTrace key d
    s.Extends res.1 ∧ res.1.Valid ∧ res.1.Has res.2 (bitonicSortTraceCircuit key d true) ∧
      res.1.nodes.length = s.nodes.length + 3 + 39 * d := by
  dsimp only [buildSortTrace]
  dag_push e1 v1 hcT := push_leaf hV (comparator key true)
  dag_push e2 v2 hcF := push_leaf v1 (comparator key false)
  obtain ⟨e3, v3, _, _, hsT, _, hlen⟩ := buildSortTraceAux_spec key d _ v2 (e2.has v1.1 hcT) hcF
  exact ⟨chain_ext [e1, e2, e3], v3, hsT, by simp only [push_length] at hlen; omega⟩

/-- Build `bitonicSortCircuit key d true` (for `r ≠ 0`) by dropping the trace controls. -/
def buildBitonicSort (s : DagState) {k r : ℕ} (key : Fin k → Fin r) (d : ℕ) : DagState × ℕ :=
  let (s, st) := s.buildSortTrace key d
  let (s, w) := s.push (.wire (sortTraceSize d * 2 + arity d * r) (arity d * r)
    (shiftE (sortTraceSize d * 2)))
  s.push (.comp (arity d * r) w st)

theorem buildBitonicSort_spec {s : DagState} (hV : s.Valid) {k r : ℕ} (key : Fin k → Fin r)
    (hr : r ≠ 0) (d : ℕ) :
    let res := s.buildBitonicSort key d
    s.Extends res.1 ∧ res.1.Valid ∧ res.1.Has res.2 (bitonicSortCircuit key d true) ∧
      res.1.nodes.length = s.nodes.length + 5 + 39 * d := by
  dsimp only [buildBitonicSort]
  obtain ⟨e1, v1, hst, hlen1⟩ := buildSortTrace_spec hV key d
  dag_push e2 v2 hw := push_wire v1 (shiftE (sortTraceSize d * 2))
    (Fin.natAdd (sortTraceSize d * 2) : Fin (arity d * r) → Fin _) (fun _ => by simp [Nat.add_comm])
  dag_push e3 v3 hres := push_comp v2 (e2.has v1.1 hst) hw
  exact ⟨chain_ext [e1, e2, e3], v3, by simpa only [bitonicSortCircuit, ite_eq_right hr] using hres,
    by simp only [push_length]; omega⟩

/-- Build a reversed comparison layer `unlayer n r` given a switch leaf node. -/
def buildUnlayer (s : DagState) (r n sw : ℕ) : DagState × ℕ :=
  let (s, g) := s.push (.wire (n * 2 + (n + n) * r) (n * (2 + (r + r)))
    (DagSort.unlayerGatherExpr n r))
  let (s, rep) := s.push (.replicate (2 + (r + r)) n sw)
  let (s, inner) := s.push (.comp (n * 2 + (n + n) * r) rep g)
  let (s, w) := s.push (.wire (n * (r + r)) ((n + n) * r) (DagSort.scatterExpr n r))
  s.push (.comp (n * 2 + (n + n) * r) w inner)

theorem buildUnlayer_spec {s : DagState} (hV : s.Valid) (r n : ℕ) {sw : ℕ}
    (hsw : s.Has sw (compareSwapCircuit.switch r)) :
    let res := s.buildUnlayer r n sw
    s.Extends res.1 ∧ res.1.Valid ∧ res.1.Has res.2 (unlayer n r) ∧
      res.1.nodes.length = s.nodes.length + 5 := by
  dsimp only [buildUnlayer]
  dag_push e1 v1 hg :=
    push_wire hV (DagSort.unlayerGatherExpr n r) _ (DagSort.eval_unlayerGatherExpr n r)
  dag_push e2 v2 hrep := push_replicate v1 n (e1.has hV.1 hsw)
  dag_push e3 v3 hinner := push_comp v2 (e2.has v1.1 hg) hrep
  dag_push e4 v4 hw := push_wire v3 (DagSort.scatterExpr n r) _ (DagSort.eval_scatterExpr n r)
  dag_push e5 v5 hres := push_comp v4 (e4.has v3.1 hinner) hw
  exact ⟨chain_ext [e1, e2, e3, e4, e5], v5, hres, by simp only [push_length]⟩

/-- Build `unhalves left right` given nodes for `left` and `right`. -/
def buildUnhalves (s : DagState) (a b n r l rt : ℕ) : DagState × ℕ :=
  let inp := (a + b) * 2 + (n + n) * r
  let (s, sl) := s.push (.wire inp (a * 2 + n * r) (DagSort.selectExpr a (a + b) r 0 0))
  let (s, sr) := s.push (.wire inp (b * 2 + n * r) (DagSort.selectExpr b (a + b) r a n))
  let (s, lc) := s.push (.comp inp l sl)
  let (s, rc) := s.push (.comp inp rt sr)
  let (s, app) := s.push (.append inp lc rc)
  let (s, w) := s.push (.wire (n * r + n * r) ((n + n) * r) idE)
  s.push (.comp inp w app)

theorem buildUnhalves_spec {s : DagState} (hV : s.Valid) {a b n r l rt : ℕ}
    {left : Circuit signature (a * 2 + n * r) (n * r)}
    {right : Circuit signature (b * 2 + n * r) (n * r)}
    (hl : s.Has l left) (hr : s.Has rt right) :
    let res := s.buildUnhalves a b n r l rt
    s.Extends res.1 ∧ res.1.Valid ∧ res.1.Has res.2 (unhalves left right) ∧
      res.1.nodes.length = s.nodes.length + 7 := by
  dsimp only [buildUnhalves]
  dag_push e1 v1 hsl := push_wire_of_realizes hV (DagSort.selectExpr a (a + b) r 0 0) _
    (Dag.realizes_select (Fin.castAdd b) (Fin.castAdd n) (fun _ => by simp) (fun _ => by simp)
      (push_getElem?_self s _))
  dag_push e2 v2 hsr := push_wire_of_realizes v1 (DagSort.selectExpr b (a + b) r a n) _
    (Dag.realizes_select (Fin.natAdd a) (Fin.natAdd n) (fun _ => by simp) (fun _ => by simp)
      (push_getElem?_self _ _))
  dag_push e3 v3 hlc := push_comp v2 (e2.has v1.1 hsl) ((chain_ext [e1, e2]).has hV.1 hl)
  dag_push e4 v4 hrc := push_comp v3 (e3.has v2.1 hsr) ((chain_ext [e1, e2, e3]).has hV.1 hr)
  dag_push e5 v5 happ := push_append v4 (e4.has v3.1 hlc) hrc
  dag_push e6 v6 hw :=
    push_wire_of_realizes v5 idE _ (Dag.realizes_unhalvesWiring (push_getElem?_self _ _))
  dag_push e7 v7 hres := push_comp v6 (e6.has v5.1 happ) hw
  exact ⟨chain_ext [e1, e2, e3, e4, e5, e6, e7], v7, hres, by simp only [push_length]⟩

/-- Build `unchain first second` given nodes for `first` and `second`. -/
def buildUnchain (s : DagState) (a b n r fst snd : ℕ) : DagState × ℕ :=
  let inp := (a + b) * 2 + n * r
  let (s, w) := s.push (.wire inp (a * 2) idE)
  let (s, sel) := s.push (.wire inp (b * 2 + n * r) (DagSort.selectExpr b (a + b) r a 0))
  let (s, sc) := s.push (.comp inp snd sel)
  let (s, app) := s.push (.append inp w sc)
  s.push (.comp inp fst app)

theorem buildUnchain_spec {s : DagState} (hV : s.Valid) {a b n r fst snd : ℕ}
    {first : Circuit signature (a * 2 + n * r) (n * r)}
    {second : Circuit signature (b * 2 + n * r) (n * r)}
    (hf : s.Has fst first) (hs : s.Has snd second) :
    let res := s.buildUnchain a b n r fst snd
    s.Extends res.1 ∧ res.1.Valid ∧ res.1.Has res.2 (bitonicSortTraceCircuit.unchain first second) ∧
      res.1.nodes.length = s.nodes.length + 5 := by
  dsimp only [buildUnchain]
  dag_push e1 v1 hw :=
    push_wire_of_realizes hV idE _ (Dag.realizes_unchainWiring (push_getElem?_self s _))
  dag_push e2 v2 hsel := push_wire_of_realizes v1 (DagSort.selectExpr b (a + b) r a 0) _
    (Dag.realizes_select (Fin.natAdd a) (id : Fin n → Fin n) (fun _ => by simp) (fun _ => by simp)
      (push_getElem?_self _ _))
  dag_push e3 v3 hsc := push_comp v2 hsel ((chain_ext [e1, e2]).has hV.1 hs)
  dag_push e4 v4 happ := push_append v3 ((chain_ext [e2, e3]).has v1.1 hw) hsc
  dag_push e5 v5 hres := push_comp v4 happ ((chain_ext [e1, e2, e3, e4]).has hV.1 hf)
  exact ⟨chain_ext [e1, e2, e3, e4, e5], v5, hres, by simp only [push_length]⟩

/-- Recursive builder returning `(s', unmerge, unsort)` for depth `d`. -/
def buildUnsortAux (r sw : ℕ) : ℕ → DagState → DagState × ℕ × ℕ
  | 0, s =>
    let (s, id0) := s.push (.wire r r idE)
    (s, id0, id0)
  | d + 1, s =>
    let (s, um, us) := buildUnsortAux r sw d s
    let n := arity d
    let mt := mergeTraceSize d
    let st := sortTraceSize d
    let (s, ul) := s.buildUnlayer r n sw
    let (s, uhm) := s.buildUnhalves mt mt n r um um
    let (s, um') := s.buildUnchain n (mt + mt) (n + n) r ul uhm
    let (s, uhs) := s.buildUnhalves st st n r us us
    let (s, us') := s.buildUnchain (st + st) (mergeTraceSize (d + 1)) (n + n) r uhs um'
    (s, um', us')

theorem buildUnsortAux_spec (r sw : ℕ) :
    ∀ d (s : DagState), s.Valid → s.Has sw (compareSwapCircuit.switch r) →
      let (next, unmerge, unsort) := buildUnsortAux r sw d s
      s.Extends next ∧ next.Valid ∧
        next.Has unmerge (bitonicUnmergeCircuit r d) ∧
        next.Has unsort (bitonicUnsortCircuit r d) ∧
        next.nodes.length = s.nodes.length + 1 + 29 * d
  | 0, s, hV, _ => by
    dsimp only [buildUnsortAux]
    dag_push e1 v1 hid := push_id hV r
    exact ⟨e1, v1,
      ⟨hid.1, by simp [hid.2.1, arity, mergeTraceSize], Dag.realizes_unmerge_zero r hid.2.2⟩,
      ⟨hid.1, by simp [hid.2.1, arity, sortTraceSize], Dag.realizes_unsort_zero r hid.2.2⟩,
      by simp [push_length]⟩
  | d + 1, s, hV, hsw => by
    dsimp only [buildUnsortAux]
    obtain ⟨e0, v0, hum, hus, hlen0⟩ := buildUnsortAux_spec r sw d s hV hsw
    obtain ⟨e1, v1, hul, hlen1⟩ := buildUnlayer_spec v0 r (arity d) (e0.has hV.1 hsw)
    obtain ⟨e2, v2, huhm, hlen2⟩ := buildUnhalves_spec v1 (e1.has v0.1 hum) (e1.has v0.1 hum)
    obtain ⟨e3, v3, hum', hlen3⟩ := buildUnchain_spec v2 (e2.has v1.1 hul) huhm
    have e03 := chain_ext [e1, e2, e3]
    obtain ⟨e4, v4, huhs, hlen4⟩ := buildUnhalves_spec v3 (e03.has v0.1 hus) (e03.has v0.1 hus)
    have hum'c : Has _ _ (bitonicUnmergeCircuit r (d + 1)) := e4.has v3.1 hum'
    obtain ⟨e5, v5, hus', hlen5⟩ := buildUnchain_spec v4 huhs hum'c
    exact ⟨chain_ext [e0, e03, e4, e5], v5, (chain_ext [e4, e5]).has v3.1 hum', hus', by omega⟩

/-- Build `bitonicUnsortCircuit width d` in `O(d)` nodes. -/
def buildUnsort (s : DagState) (width d : ℕ) : DagState × ℕ :=
  let (s, sw) := s.push (.leaf (2 + (width + width)) (compareSwapCircuit.switch width).code)
  let (s, _, us) := buildUnsortAux width sw d s
  (s, us)

theorem buildUnsort_spec {s : DagState} (hV : s.Valid) (width d : ℕ) :
    let res := s.buildUnsort width d
    s.Extends res.1 ∧ res.1.Valid ∧ res.1.Has res.2 (bitonicUnsortCircuit width d) ∧
      res.1.nodes.length = s.nodes.length + 2 + 29 * d := by
  dsimp only [buildUnsort]
  dag_push e1 v1 hsw := push_leaf hV (compareSwapCircuit.switch width)
  obtain ⟨e2, v2, _, hus, hlen⟩ := buildUnsortAux_spec width _ d _ v1 hsw
  exact ⟨e1.trans e2, v2, hus, by simp only [push_length] at hlen; omega⟩

/-- Build `broadcastCircuit Fin.castSucc (Fin.last k) count width` in 12 nodes. -/
def buildBroadcast (s : DagState) (count k width : ℕ) : DagState × ℕ :=
  let R := k + 1 + width
  let inp := count * R
  let (s, srcs) := s.push (.pi inp (width * count) (.broadcastSources count k width))
  let (s, lnks) := s.push (.pi inp count (.broadcastLinks count k width))
  let (s, app1) := s.push (.append inp srcs lnks)
  let (s, prop) := s.push (.propagate count)
  let (s, rep) := s.push (.replicate (count + count) width prop)
  let (s, scw) := s.push (.wire (width * count + count) (width * (count + count))
    (scansWireExpr count width width))
  let (s, scans) := s.push (.comp (width * count + count) rep scw)
  let (s, vals) := s.push (.comp inp scans app1)
  let (s, idn) := s.push (.wire inp inp idE)
  let (s, app2) := s.push (.append inp idn vals)
  let (s, outw) := s.push (.wire (inp + width * count) inp
    (broadcastOutputExpr count (k + 1) width))
  s.push (.comp inp outw app2)

theorem buildBroadcast_spec {s : DagState} (hV : s.Valid) (count k width : ℕ) :
    let res := s.buildBroadcast count k width
    s.Extends res.1 ∧ res.1.Valid ∧
      res.1.Has res.2 (broadcastCircuit (Fin.castSucc : Fin k → Fin (k + 1)) (Fin.last k)
        count width) ∧
      res.1.nodes.length = s.nodes.length + 12 := by
  dsimp only [buildBroadcast]
  dag_push e1 v1 hsrcs := push_pi hV (.broadcastSources count k width) _
    (AugFamily.member_broadcastSources_eq count k width)
  dag_push e2 v2 hlnks :=
    push_pi v1 (.broadcastLinks count k width) _ (AugFamily.member_broadcastLinks_eq count k width)
  dag_push e3 v3 happ1 := push_append v2 (e2.has v1.1 hsrcs) hlnks
  dag_push e4 v4 hprop := push_propagate v3 count
  dag_push e5 v5 hrep := push_replicate v4 width hprop
  dag_push e6 v6 hscw :=
    push_wire v5 (scansWireExpr count width width) _ (eval_scansWireExpr count width)
  dag_push e7 v7 hscans := push_comp v6 hscw (e6.has v5.1 hrep)
  dag_push e8 v8 hvals := push_comp v7 ((chain_ext [e4, e5, e6, e7]).has v3.1 happ1) hscans
  dag_push e9 v9 hidn := push_id v8 (count * (k + 1 + width))
  dag_push e10 v10 happ2 := push_append v9 hidn (e9.has v8.1 hvals)
  dag_push e11 v11 houtw := push_wire v10 (broadcastOutputExpr count (k + 1) width) _
    (eval_broadcastOutputExpr count (k + 1) width)
  dag_push e12 v12 hres := push_comp v11 (e11.has v10.1 happ2) houtw
  exact ⟨chain_ext [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12], v12, hres,
    by simp only [push_length]⟩

/-- Build `routeValuesCircuit Fin.castSucc (Fin.last k) d width` in `O(d)` nodes. -/
def buildRouteValues (s : DagState) (k d width : ℕ) : DagState × ℕ :=
  let h := k + 1
  let n := arity d
  let tr := sortTraceSize d * 2
  let key := routeValuesCircuit.matchingSelector (Fin.castSucc : Fin k → Fin h) (Fin.last k) width
  let (s, st) := s.buildSortTrace key d
  let (s, bc) := s.buildBroadcast n k width
  let (s, aw) := s.push (.wire (n * (h + width)) (n * width) (answerWiringExpr h width))
  let (s, ans) := s.push (.comp (n * (h + width)) aw bc)
  let (s, idn) := s.push (.wire tr tr idE)
  let (s, par) := s.push (.parallel tr (n * (h + width)) idn ans)
  let (s, mid) := s.push (.comp (n * (h + width)) par st)
  let (s, us) := s.buildUnsort width d
  s.push (.comp (n * (h + width)) us mid)

theorem buildRouteValues_spec {s : DagState} (hV : s.Valid) (k d width : ℕ) :
    let res := s.buildRouteValues k d width
    s.Extends res.1 ∧ res.1.Valid ∧
      res.1.Has res.2 (routeValuesCircuit (Fin.castSucc : Fin k → Fin (k + 1)) (Fin.last k)
        d width) ∧
      res.1.nodes.length = s.nodes.length + 23 + 68 * d := by
  dsimp only [buildRouteValues]
  set h := k + 1
  set n := arity d
  set tr := sortTraceSize d * 2
  set key := routeValuesCircuit.matchingSelector (Fin.castSucc : Fin k → Fin h) (Fin.last k) width
  obtain ⟨e1, v1, hst, hlen1⟩ := buildSortTrace_spec hV key d
  obtain ⟨e2, v2, hbc, hlen2⟩ := buildBroadcast_spec v1 n k width
  dag_push e3 v3 haw := push_wire v2 (answerWiringExpr h width) _ (eval_answerWiringExpr n h width)
  dag_push e4 v4 hans := push_comp v3 (e3.has v2.1 hbc) haw
  dag_push e5 v5 hidn := push_id v4 tr
  dag_push e6 v6 hpar := push_parallel v5 hidn (e5.has v4.1 hans)
  dag_push e7 v7 hmid := push_comp v6 ((chain_ext [e2, e3, e4, e5, e6]).has v1.1 hst) hpar
  obtain ⟨e8, v8, hus, hlen8⟩ := buildUnsort_spec v7 width d
  dag_push e9 v9 hres := push_comp v8 (e8.has v7.1 hmid) hus
  exact ⟨chain_ext [e1, e2, e3, e4, e5, e6, e7, e8, e9], v9,
    by simpa only [routeValuesCircuit, routeValuesCircuit.answerWiring] using hres,
    by rw [push_length, hlen8]; simp only [push_length, hlen2, hlen1]; omega⟩

/-- Build `compactLookup w ticks p` in `O(clog(ticks + 2^k))` nodes. -/
def buildCompactLookup {r : ℕ} (s : DagState) (w ticks : ℕ) (p : List (Instruction .exact r)) :
    DagState × ℕ :=
  let k := pcBits p.length
  let v := 5 + (w + (w + w))
  let d := batchLookupCircuit.depth ticks k
  let (s, sub) := s.push (.subst (ticks * k) (arity d * (k + 1 + v))
    (compactLookupSubstExpr w ticks p))
  let (s, rt) := s.buildRouteValues k d v
  let (s, inner) := s.push (.comp (ticks * k) rt sub)
  let (s, outw) := s.push (.wire (arity d * v) (ticks * v) idE)
  s.push (.comp (ticks * k) outw inner)

theorem buildCompactLookup_spec {r : ℕ} {s : DagState} (hV : s.Valid) (w ticks : ℕ)
    (p : List (Instruction .exact r)) :
    let res := s.buildCompactLookup w ticks p
    s.Extends res.1 ∧ res.1.Valid ∧ res.1.Has res.2 (compactLookup w ticks p) ∧
      res.1.nodes.length = s.nodes.length + 27 +
        68 * batchLookupCircuit.depth ticks (pcBits p.length) := by
  dsimp only [buildCompactLookup]
  set k := pcBits p.length
  set v := 5 + (w + (w + w))
  set d := batchLookupCircuit.depth ticks k
  have hpad := batchLookupCircuit.add_padding_eq_arity ticks k
  dag_push e1 v1 hsub :=
    push_subst hV (compactLookupSubstExpr w ticks p) _ (eval_compactLookupSubstExpr w ticks p)
  obtain ⟨e2, v2, hrt, hlen2⟩ := buildRouteValues_spec v1 k d v
  dag_push e3 v3 hinner := push_comp v2 (e2.has v1.1 hsub) hrt
  dag_push e4 v4 houtw := push_wire v3 idE (fun i : Fin (ticks * v) =>
      let jb := finProdFinEquiv.symm i
      finProdFinEquiv (batchOrCircuit.requestIndex hpad jb.1, jb.2))
    fun i => by
      obtain ⟨⟨req, b⟩, rfl⟩ := finProdFinEquiv.surjective i
      simp [batchOrCircuit.requestIndex, finProdFinEquiv_apply_val]
  dag_push e5 v5 hres := push_comp v4 (e4.has v3.1 hinner) houtw
  refine ⟨chain_ext [e1, e2, e3, e4, e5], v5, ?_,
    by rw [push_length, push_length, push_length, hlen2, push_length]; omega⟩
  rw [compactLookup_eq_bits]
  simpa only [batchLookupCircuit, batchLookupCircuit.withPadding, batchOrCircuit.withPadding,
    batchOrCircuit.outputs] using hres

end DagState

end Cslib.WordRAM.RegisterTrace.Compiler
