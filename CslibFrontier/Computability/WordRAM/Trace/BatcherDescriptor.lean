/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.BatcherFeed
public import CslibFrontier.Computability.Circuit.Boolean.Sorting.LayerEncoding
import CslibFrontier.Computability.Circuit.Boolean.Comparison.KeyEncoding
import all CslibFrontier.Computability.WordRAM.Trace.DescriptorRelocation
import all CslibFrontier.Computability.WordRAM.Trace.BatcherFeed
import all CslibFrontier.Computability.Circuit.Encoding.Combinators
import all CslibFrontier.Computability.WordRAM.Trace.GraphDescription
import CslibFrontier.Computability.WordRAM.RegisterFrame

/-!
# Normalized native gate rows for a Batcher layer

Each physical pair uses the same local compare-exchange template. The native
relocator emits its exact slice of the layer with the two gathered input rows
and the gate frontier for that slice.

## References

* [Batcher, *Sorting Networks and Their Applications*][Batcher1968]
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.PairSweep.DescriptorRelocation

open Circuits Circuits.Boolean Turing.MultiTapeTM ComputableInPolyTime
open bitonicLayerCircuit

/-- The actual local compare-exchange template used by the traced Batcher layer. -/
def comparator {k r : ℕ} (key : Fin k → Fin r) (up : Bool) :
    Circuit signature (r + r) (2 + (r + r)) :=
  bitonicSortTraceCircuit.pair
    (Formula.lexLt (Fin.natAdd r ∘ key) (Fin.castAdd r ∘ key)).toCircuit up

/-- The local widths and key indices determine the uniform comparator template. -/
theorem comparatorDescription_uniform {α : Type} {enc : α ↪ List Bool}
    {k r : α → ℕ} {key : (x : α) → Fin (k x) → Fin (r x)} (up : Bool)
    (hr : ComputableInPolyTime r enc encUnary) (hk : ComputableInPolyTime k enc encUnary)
    (hkey : ComputableInPolyTime (fun q : Σ x, Fin (k x) => (key q.1 q.2).val)
      (Circuit.encWithFinUnary enc k) encNat) :
    ComputableInPolyTime (fun x => graphDescription (comparator (key x) up).code) enc
      (encProd (encList encNat) (encList encNat)) := by
  let ekey := Circuit.encWithFinUnary enc k
  have hp : ComputableInPolyTime (fun q : Σ x, Fin (k x) => q.1) ekey enc :=
    Circuit.computableInPolyTime_withFinUnary_fst id'
  have hd := unary_to_binary.comp (unary_add' hr hr)
  have hwire := (unary_to_binary.comp (hr.comp hp))
  have hc := lexLt_uniform (l := fun x => Fin.natAdd (r x) ∘ key x)
    (r := fun x => Fin.castAdd (r x) ∘ key x) hd hk (binary_add' hwire hkey) hkey
  exact graphDescription_uniform.comp (bitonicSortTraceCircuit.pair_uniform up hr hc)

/-- Address/time sorting compares a contiguous leading key. Its small comparator
template is uniform from just the two local field widths. -/
theorem prefixComparatorDescription_uniform (up : Bool) :
    ComputableInPolyTime
      (fun d : ℕ × ℕ =>
        graphDescription (comparator (Fin.castAdd d.2 : Fin d.1 → _) up).code)
      (encProd encUnary encUnary) (encProd (encList encNat) (encList encNat)) := by
  have hk := fst encUnary encUnary
  have hp := snd encUnary encUnary
  apply comparatorDescription_uniform up (unary_add' hk hp) hk
  exact Circuit.computableInPolyTime_withFinUnary_val_binary (id' (encIn := _))

private theorem concat_index {α β : Type*} (xs : List α) (f : α → List β) (s : ℕ)
    (h : ∀ x ∈ xs, (f x).length = s) (i : ℕ) (hi : i < xs.length) (j : ℕ) (hj : j < s) :
    (xs.flatMap f)[i * s + j]? = (f xs[i])[j]? := by
  induction i generalizing xs with
  | zero =>
    cases xs with
    | nil => simp at hi
    | cons a as =>
      rw [List.flatMap_cons, Nat.zero_mul, Nat.zero_add]
      apply List.getElem?_append_left
      rwa [h a List.mem_cons_self]
  | succ i ih =>
    cases xs with
    | nil => simp at hi
    | cons a as =>
      have he := h a List.mem_cons_self
      have ht (b : α) (hb : b ∈ as) := h b (List.mem_cons_of_mem _ hb)
      have hh : (i + 1) * s + j = s + (i * s + j) := by rw [Nat.add_mul]; omega
      rw [List.flatMap_cons, hh, List.getElem?_append_right (by omega), he,
        Nat.add_sub_cancel_left, List.getElem_cons_succ]
      exact ih as ht (by simpa using hi)

private theorem layer_size {k r : ℕ} (key : Fin k → Fin r) (n : ℕ) (up : Bool) :
    (bitonicSortTraceCircuit.layer key n up).size = n * (comparator key up).size := by
  simp [bitonicSortTraceCircuit.layer, comparator]

private theorem gathered_wire (r n s : ℕ) (p : Fin n) (i : ℕ) :
    Circuit.compCodeWire ((n + n) * r) (Circuit.wiring signature (gather n r)).code
      (Circuit.replicateWire (r + r) s n p.val i) =
    wire (r + r) ((n + n) * r + p.val * s)
      (fun j => if hj : j < r + r then (pairInput p ⟨j, hj⟩).val else 0) i := by
  rw [Circuit.compCodeWire_code]
  unfold Program.appendWireCode
  by_cases hi : i < r + r
  · have hp : p.val * (r + r) + i < n * (r + r) := by
      have hh := Nat.mul_le_mul_right (r + r) (show p.val + 1 ≤ n from p.isLt)
      rw [Nat.add_mul] at hh
      omega
    simp only [Circuit.replicateWire, wire, ite_eq_left hi, dite_eq_left hp, dite_eq_left hi]
    have h : (⟨p.val * (r + r) + i, hp⟩ : Fin (n * (r + r))) =
        finProdFinEquiv (p, ⟨i, hi⟩) := by
      apply Fin.ext
      simp [finProdFinEquiv_apply_val, Nat.add_comm, Nat.mul_comm]
    rw [h]
    simp [Circuit.wiring, gather]
  · simp only [Circuit.replicateWire, wire, ite_eq_right hi]
    rw [dite_eq_right (by omega : ¬ n * (r + r) + p.val * s + (i - (r + r)) < n * (r + r))]
    rw [Circuit.size_wiring, Nat.add_zero]
    have he : (n + n) * r = n * (r + r) := by ring
    rw [he]
    omega

private theorem layer_code_slice {k r : ℕ} (key : Fin k → Fin r) (n : ℕ) (up : Bool)
    (p : Fin n) (g : Fin (comparator key up).size) :
    let c := comparator key up
    let h := wire (r + r) ((n + n) * r + p.val * c.size)
      (fun j => if hj : j < r + r then (pairInput p ⟨j, hj⟩).val else 0)
    let l := (c.program.lines g).code
    (bitonicSortTraceCircuit.layer key n up).code.1[p.val * c.size + g.val]? =
      some (l.1, l.2.map h) := by
  intro c h l
  let before := Circuit.wiring signature (gather n r)
  let index := p.val * c.size + g.val
  have hg : c.code.1[g.val]? = some l := gate_data c _ g.isLt
  have hs : c.code.1.length = c.size := Program.length_code c.program
  have hb : (bitonicSortTraceCircuit.layer key n up).code.1 =
      (Circuit.replicateCode (r + r) n c.code).1.map
        (fun t => (t.1, t.2.map (Circuit.compCodeWire ((n + n) * r) before.code))) := by
    simp only [bitonicSortTraceCircuit.layer, Circuit.code_comp, Circuit.compCode,
      Circuit.code_wiring, List.map_nil, List.append_nil, List.nil_append,
      Circuit.code_replicate, c, before, comparator]
  rw [hb, List.getElem?_map]
  have hr :
      (Circuit.replicateCode (r + r) n c.code).1[index]? =
        some (l.1, l.2.map (Circuit.replicateWire (r + r) c.size n p.val)) := by
    rw [Circuit.replicateCode, hs]
    let copy (i : ℕ) := c.code.1.map
      (fun a => (a.1, a.2.map (Circuit.replicateWire (r + r) c.size n i)))
    change ((List.range n).flatMap copy)[p.val * c.size + g.val]? = _
    have hlen (i : ℕ) : (copy i).length = c.size := by simp [copy, hs]
    rw [concat_index _ _ c.size (fun i _ => hlen i) p.val (by simp) g.val g.isLt,
      List.getElem_range]
    dsimp only [copy]
    rw [List.getElem?_map, hg, Option.map_some]
  rw [show p.val * c.size + g.val = index from rfl, hr, Option.map_some, List.map_map]
  congr 2
  apply List.map_congr_left
  intro i _
  exact gathered_wire r n c.size p i

/-- The fixed native relocator emits an actual Batcher pair's gate slice. The inputs come
from the specified two gathered rows; the global frontier is determined by its pair ordinal. -/
theorem code_exec_batcher_pair {k r : ℕ} (w n : ℕ) (key : Fin k → Fin r) (up : Bool)
    (p : Fin n) (L : Layout) (mem : ℕ → ℕ)
    (himage : DescriptionImage (comparator key up) L.sourceRows L.sourceOps mem)
    (hn : L.inputs = r + r) (hg : L.gates = (comparator key up).size)
    (hfront : L.frontier = (n + n) * r + p.val * (comparator key up).size)
    (hfeed : ∀ j : Fin (r + r), mem (L.feed + j.val) = (pairInput p j).val)
    (hsep : Separated L) (haddr : Fits w (L.targetOps + L.gates))
    (hlocal : Fits w (r + r + (comparator key up).size))
    (hresult : Fits w ((n + n) * r + (bitonicSortTraceCircuit.layer key n up).size)) :
    let c := comparator key up
    let layer := bitonicSortTraceCircuit.layer key n up
    ∃ y, ExecWithin w code (initial L mem) y (33 * c.size + 2) ∧
      (∀ (g : Fin c.size) (j : Fin 3),
        y.mem (L.targetRows + 3 * g.val + j.val) =
          (graphDescription layer.code).1[3 * (p.val * c.size + g.val) + j.val]?.getD 0) ∧
      (∀ g : Fin c.size, y.mem (L.targetOps + g.val) =
        (graphDescription layer.code).2[p.val * c.size + g.val]?.getD 0) ∧
      ∀ a, (a < L.targetRows ∨ L.targetRows + 3 * L.gates ≤ a) →
        (a < L.targetOps ∨ L.targetOps + L.gates ≤ a) → y.mem a = mem a := by
  intro c layer
  change L.frontier = (n + n) * r + p.val * c.size at hfront
  let ren := wire (r + r) ((n + n) * r + p.val * c.size)
    (fun j => if hj : j < r + r then (pairInput p ⟨j, hj⟩).val else 0)
  have hwire : wire L.inputs L.frontier (fun j => mem (L.feed + j)) = ren := by
    funext j
    rw [hn, hfront]
    by_cases hj : j < r + r
    · simpa only [ren, wire, ite_eq_left hj, dite_eq_left hj] using hfeed ⟨j, hj⟩
    · simp only [ren, wire, ite_eq_right hj]
  have hsize : layer.size = n * c.size := layer_size key n up
  have hspan : (p.val + 1) * c.size ≤ n * c.size := Nat.mul_le_mul_right _ p.isLt
  have hglobal : Fits w (L.frontier + c.size) :=
    hresult.of_le (by rw [hfront, hsize]; rw [Nat.add_mul] at hspan; omega)
  let slot (g : Fin c.size) : Fin layer.size := ⟨p.val * c.size + g.val, by
    rw [hsize]
    rw [Nat.add_mul] at hspan
    have := g.isLt
    omega⟩
  have hline (g : Fin c.size) :
      (layer.program.lines (slot g)).code =
        ((c.program.lines g).code.1, (c.program.lines g).code.2.map ren) := by
    have h : layer.code.1[p.val * c.size + g.val]? =
        some ((c.program.lines g).code.1, (c.program.lines g).code.2.map ren) :=
      layer_code_slice key n up p g
    have e : layer.code.1[p.val * c.size + g.val]? =
        some (layer.program.lines (slot g)).code := gate_data layer (slot g).val (slot g).isLt
    exact Option.some.inj (e.symm.trans h)
  obtain ⟨y, hrun, hrow, hop, hmem⟩ := code_exec w L mem hsep haddr
    (argument_source_fit c w L mem himage hn hg hlocal hglobal)
  refine ⟨y, by simpa only [hg] using hrun, ?_, ?_, hmem⟩
  · intro g j
    rw [hrow _ (by rw [hg]; exact g.isLt) j]
    have h := gate_column layer (slot g) j
    rw [hline g, show (slot g).val = p.val * c.size + g.val from rfl] at h
    rw [h]
    exact outputRow_renamed c L mem himage g ren hwire j
  · intro g
    rw [hop _ (by rw [hg]; exact g.isLt), himage.opcodes _ g.isLt]
    have h := graphDescription_opcode layer (slot g)
    rw [show (slot g).val = p.val * c.size + g.val from rfl] at h
    rw [h, graphDescription_opcode c g]
    have he := congrArg Prod.fst (hline g)
    simpa only [Line.code_fst, Option.getD_some] using
      congrArg (fun op => (Jobs.CheckerPins.Kind.gate op).tag) he.symm

private abbrev feedBank : Fin 10 ↪ Fin 27 := Fin.castAddEmb 17
private abbrev gateBank : Fin 17 ↪ Fin 27 := Fin.natAddEmb 10

/-- Produce the gathered input indices and immediately instantiate the local gate template. -/
def pairCode : Code .exact 27 :=
  .seq (BatcherFeed.code.rename feedBank) (code.rename gateBank)

/-- Initialize the two phases with disjoint register banks and one shared memory. -/
def pairInitial {n : ℕ} (p : Fin n) (r : ℕ) (L : Layout) (mem : ℕ → ℕ) : Data 27 :=
  ⟨Fin.append (BatcherFeed.initial p r L.feed mem).regs (initial L mem).regs, mem⟩

/-- One native program emits an actual Batcher comparator's exact normalized gate slice.
Its feed is generated from the physical pair ordinal, and the immutable local template
is the only source tape apart from the scalar layout parameters. -/
theorem pairCode_exec {k r : ℕ} (w n : ℕ) (key : Fin k → Fin r) (up : Bool)
    (p : Fin n) (L : Layout) (mem : ℕ → ℕ)
    (himage : DescriptionImage (comparator key up) L.sourceRows L.sourceOps mem)
    (hn : L.inputs = r + r) (hg : L.gates = (comparator key up).size)
    (hfront : L.frontier = (n + n) * r + p.val * (comparator key up).size)
    (hbeforeRows : L.sourceRows + (graphDescription (comparator key up).code).1.length ≤ L.feed)
    (hbeforeOps : L.sourceOps + L.gates ≤ L.feed)
    (hsep : Separated L) (haddr : Fits w (L.targetOps + L.gates))
    (hlocal : Fits w (r + r + (comparator key up).size))
    (hresult : Fits w ((n + n) * r + (bitonicSortTraceCircuit.layer key n up).size)) :
    let c := comparator key up
    let layer := bitonicSortTraceCircuit.layer key n up
    ∃ y, ExecWithin w pairCode (pairInitial p r L mem) y (33 * c.size + 12 * r + 6) ∧
      (∀ (g : Fin c.size) (j : Fin 3),
        y.mem (L.targetRows + 3 * g.val + j.val) =
          (graphDescription layer.code).1[3 * (p.val * c.size + g.val) + j.val]?.getD 0) ∧
      (∀ g : Fin c.size, y.mem (L.targetOps + g.val) =
        (graphDescription layer.code).2[p.val * c.size + g.val]?.getD 0) ∧
      ∀ a, (a < L.feed ∨ L.feed + (r + r) ≤ a) →
        (a < L.targetRows ∨ L.targetRows + 3 * L.gates ≤ a) →
        (a < L.targetOps ∨ L.targetOps + L.gates ≤ a) → y.mem a = mem a := by
  intro c layer
  change L.sourceRows + (graphDescription c.code).1.length ≤ L.feed at hbeforeRows
  change L.gates = c.size at hg
  let x := pairInitial p r L mem
  have hf : Fits w (L.feed + (r + r)) := by
    have hp := hsep.feed
    have ht := hsep.targets
    rw [hn] at hp
    exact haddr.of_le (by omega)
  obtain ⟨u, hu, huval, huframe⟩ := BatcherFeed.code_exec w r L.feed p mem hf
    (hresult.of_le (Nat.le_add_right _ _))
  let a := u.extend feedBank x
  have himage' : DescriptionImage c L.sourceRows L.sourceOps u.mem := by
    constructor
    · intro j hj
      rw [huframe _ (Or.inl (by omega)), himage.rows _ hj]
    · intro j hj
      rw [huframe _ (Or.inl (by omega)), himage.opcodes _ hj]
  obtain ⟨v, hv, hrows, hops, hframe⟩ := code_exec_batcher_pair w n key up p L u.mem
    himage' hn hg hfront huval hsep haddr hlocal hresult
  have hA : x.comap feedBank = BatcherFeed.initial p r L.feed mem := by
    ext i : 2
    · exact Fin.append_left _ _ i
    · rfl
  have hB : a.comap gateBank = initial L u.mem := by
    ext i : 2
    · have hi : 10 ≤ (gateBank i).val := Nat.le_add_right _ _
      have h := Data.extend_castLE_regs_of_le (hrs := by decide) u x (gateBank i) hi
      exact h.trans (Fin.append_right _ _ i)
    · rfl
  have hRunA : Exec w (BatcherFeed.code.rename feedBank) x a (12 * r + 4) :=
    Exec.rename feedBank.injective (by rw [hA]; exact hu)
  have hRunB : ExecWithin w (code.rename gateBank) a (v.extend gateBank a) (33 * c.size + 2) :=
    ExecWithin.rename gateBank.injective (by rw [hB]; exact hv)
  refine ⟨v.extend gateBank a, (hRunA.within.seq hRunB).mono (by omega), hrows, hops, ?_⟩
  intro b hf hr ho
  exact (hframe b hr ho).trans (huframe b hf)

end Cslib.WordRAM.RegisterTrace.Compiler.PairSweep.DescriptorRelocation
