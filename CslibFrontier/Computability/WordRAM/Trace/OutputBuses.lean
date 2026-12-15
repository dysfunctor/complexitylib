/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.PublicBuses
public import CslibFrontier.Computability.Circuit.Boolean.WordConstant.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits
import CslibFrontier.Foundations.Data.BitString.Counter
import Mathlib.Data.List.GetD

/-!
# Physical output buses for public row comparisons

A comparison can copy a zero-extended field of the packed predecessor, successor,
slot or action words, or read a static numeral. The entire array costs two constant gates;
the native generator computes the remaining variable and constant wire references.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, Section 14,
  encoding a random access trace][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.OutputBuses

open Circuits Circuits.Boolean BinaryChoice Jobs RowAdjacency PublicWiring PublicBuses
open Turing.MultiTapeTM ComputableInPolyTime

/-- A positive-width physical field or a literal word when its width is zero. -/
structure Slice where
  /-- Index of the first bit of a copied field. -/
  offset : ℕ
  /-- Number of bits copied from the input. -/
  width : ℕ
  /-- Constant on a zero-width slice. -/
  literal : ℕ

/-- Value of a zero-extended field or fixed literal. -/
def Slice.value (s : Slice) (u : List Bool) : ℕ :=
  if s.width = 0 then s.literal else ofBits ((u.drop s.offset).take s.width)

private def pin (n j : ℕ) (s : Slice) : Fin (n + 2) :=
  if s.width = 0 then Fin.natAdd n (if s.literal.testBit j then 1 else 0)
  else if h : j < s.width ∧ s.offset + j < n then Fin.castAdd 2 ⟨s.offset + j,h.2⟩
  else Fin.natAdd n 0

private def constants : BitString 2 := fun i => (2 : ℕ).testBit i.val

/-- Form a rectangular array of output words by selecting physical fields and constants. -/
def expand (n words k : ℕ) (s : ℕ → Slice) : Circuit signature n (words * k) :=
  (Circuit.wiring signature (fun i : Fin (words * k) => pin n (i.val % k) (s (i.val / k)))).comp
    ((Circuit.id signature n).append (wordConstCircuit n constants))

/-- All fields, zero padding and lane numerals share the same two gates. -/
theorem size_expand (n words k : ℕ) (s : ℕ → Slice) : (expand n words k s).size = 2 := by
  simp [expand]

private theorem pin_eq (n j : ℕ) (s : Slice) (x : BitString n) :
    Fin.append x constants (pin n j s) = (s.value (List.ofFn x)).testBit j := by
  by_cases hw : s.width = 0
  · have ht : (2 : ℕ).testBit 1 = true := by decide
    cases hbit : s.literal.testBit j <;> simp [pin, Slice.value, hw, hbit, constants, ht]
  · by_cases hh : j < s.width ∧ s.offset + j < n
    · simp only [pin, hw, ite_false, dite_eq_left hh, Fin.append_left, Slice.value,
        ofBits_eq_lsbValue, BitString.testBit_lsbValue, List.getD_eq_getElem?_getD,
        List.getElem?_take_of_lt hh.1, List.getElem?_drop, List.getElem?_ofFn, dite_eq_left hh.2,
        Option.getD_some]
    · have hh' : ((List.ofFn x).drop s.offset |>.take s.width)[j]? = none :=
        List.getElem?_eq_none (by simp; omega)
      simp [pin, Slice.value, hw, hh, constants, ofBits_eq_lsbValue,
        List.getD_eq_getElem?_getD, hh']

/-- The selected bits are exactly the low output-width bits of the field values. -/
theorem eval_expand (n words k : ℕ) (s : ℕ → Slice) (x : BitString n) :
    (expand n words k s).eval interpretation x =
      buses k (fun i : Fin words => (s i.val).value (List.ofFn x)) := by
  funext i
  obtain ⟨⟨j,b⟩,rfl⟩ := finProdFinEquiv.surjective i
  have hd : (finProdFinEquiv (j,b)).val / k = j.val :=
    congrArg (fun u : Fin words × Fin k => u.1.val) (finProdFinEquiv.symm_apply_apply (j,b))
  have hm : (finProdFinEquiv (j,b)).val % k = b.val :=
    congrArg (fun u : Fin words × Fin k => u.2.val) (finProdFinEquiv.symm_apply_apply (j,b))
  simp only [expand, Circuit.eval_comp, Circuit.eval_wiring, Circuit.eval_append,
    Circuit.id, Circuit.eval_wiring,
    eval_wordConstCircuit, Function.comp_apply, hd, hm, pin_eq]
  change _ = BitString.block (buses k _) j b
  simp [buses, word, BitString.equivFin_symm_apply, Nat.testBit_mod_two_pow, b.isLt]

/-- Compute every output reference in native polynomial time from the arities and the
offset, width and value of each numbered output field. -/
theorem expand_uniform {α : Type} {enc : α ↪ List Bool} {n f k : α → ℕ} {s : α → ℕ → Slice}
    (hn : ComputableInPolyTime n enc encUnary) (hf : ComputableInPolyTime f enc encUnary)
    (hk : ComputableInPolyTime k enc encUnary)
    (ho : ComputableInPolyTime (fun p : α × ℕ => (s p.1 p.2).offset)
      (encProd enc encUnary) encUnary)
    (hw : ComputableInPolyTime (fun p : α × ℕ => (s p.1 p.2).width)
      (encProd enc encUnary) encUnary)
    (hv : ComputableInPolyTime (fun p : α × ℕ => (s p.1 p.2).literal)
      (encProd enc encUnary) encNat) :
    ComputableInPolyTime (fun a => (expand (n a) (f a) (k a) (s a)).code) enc encCode := by
  let ei := Circuit.encWithFinUnary enc (fun a => f a * k a)
  have hp := Circuit.computableInPolyTime_withFinUnary_fst (id' (encIn := ei))
  have hi := Circuit.computableInPolyTime_withFinUnary_val (id' (encIn := ei))
  have hbit := unary_mod' hi (hk.comp hp)
  have hword := unary_div' hi (hk.comp hp)
  have hex := hp.prod hword
  have hpos := ho.comp hex
  have hsize := hw.comp hex
  have hlit := hv.comp hex
  have htest := binary_testBit hlit hbit
  have hnn := hn.comp hp
  have hnb := unary_to_binary.comp hn
  have hbank : ComputableInPolyTime (fun a => (wordConstCircuit (n a) constants).code)
      enc encCode := by
    change ComputableInPolyTime (fun a => (wordConstCircuit (n a)
      (fun i : Fin 2 => (2 : ℕ).testBit i.val)).code) enc encCode
    simpa only [wordConstCode_eq_bits, Function.comp_apply] using
      (computableInPolyTime_wordConstCode hnb (const 2) (const 2))
  unfold expand
  apply Circuit.computableInPolyTime_code_comp hnb _
    (Circuit.computableInPolyTime_code_append hnb (Circuit.computableInPolyTime_code_id hn) hbank)
  apply Circuit.computableInPolyTime_code_wiring (unary_mul' hf hk)
  have hval (N j : ℕ) (u : Slice) : (pin N j u).val =
      (if u.width = 0 then (if u.literal.testBit j then N + 1 else N)
       else if j < u.width ∧ u.offset + j < N then u.offset + j else N) := by
    unfold pin
    split_ifs <;> simp_all
  simp only [hval]
  apply unary_to_binary.comp
  exact ite_decide (by fun_prop) (htest.ite' (unary_add' hnn (const 1)) hnn)
    (ite_decide (by fun_prop) (unary_add' hpos hbit) hnn)

private def copy (pos len : ℕ) : Slice := ⟨pos,len,0⟩
private def lit (v : ℕ) : Slice := ⟨0,0,v⟩

private theorem copy_value (j d : ℕ) (xs : List Bool) :
    (copy j d).value xs = ofBits ((xs.drop j).take d) := by
  cases d <;> simp [Slice.value, copy, ofBits]

private def window (xs : List Bool) (j d : ℕ) := ofBits ((xs.drop j).take d)

private theorem window_left {xs ys : List Bool} {j d : ℕ} (h : j + d ≤ xs.length) :
    window (xs ++ ys) j d = window xs j d := by
  simp only [window, List.drop_append_of_le_length (show j ≤ xs.length by omega),
    List.take_append_of_le_length (show d ≤ (xs.drop j).length by simp; omega)]

private theorem window_right (xs ys : List Bool) (j d n : ℕ) (h : xs.length = n) :
    window (xs ++ ys) (n + j) d = window ys j d := by
  simp [window, ← h, List.drop_length_add_append]

private theorem window_row {r k : ℕ} (y : Row r k) (i : Fin (r + 2)) :
    window (List.ofFn (packedRow y)) (i.val * k) k = (y (columnAt i)).val := by
  change ofBits (BitString.listBlock k _ i.val) = _
  rw [BitString.listBlock_ofFn, block_packedRow, ofBits_ofFn, Equiv.apply_symm_apply]

/-- Width of the action tag and its three operands. -/
abbrev packetWidth (w : ℕ) := 4 + ((w + 1) + ((w + 1) + (w + 1)))
/-- Width of the combined action packet and arithmetic output. -/
abbrev actionWidth (r w : ℕ) := packetWidth w + (r * w + 1)
/-- Width of a packed guessed state. -/
abbrev rowWidth (r k : ℕ) := (r + 2) * k

/-- Raw inputs of one comparison bank, in shared-action, previous-row, next-row and slot order. -/
@[expose] def comparisonRow {r w k : ℕ} (out : BitString (actionWidth r w))
    (y z : Row r k) (x : Slot w) :
    BitString (actionWidth r w + (rowWidth r k + (rowWidth r k + (w + 1)))) :=
  Fin.append out (Fin.append (packedRow y) (Fin.append (packedRow z)
    (Fin.append ((BitString.equivFin w).symm x.2) (fun _ => x.1))))

/-- Physical fields supplied to the thirteen-word selector for one numbered column. -/
def field (r w k lane f : ℕ) : Slice :=
  let a := actionWidth r w
  let D := rowWidth r k
  if f = 0 then copy 0 4
  else if f = 1 then copy 4 (w + 1)
  else if f = 2 then copy (4 + (w + 1)) (w + 1)
  else if f = 3 then copy (4 + ((w + 1) + (w + 1))) (w + 1)
  else if f = 4 then lit lane
  else if f = 5 then copy (a + k) k
  else if f = 6 then if lane < 2 then lit 0 else copy (a + lane * k) k
  else if f = 7 then if lane < 2 then lit 0 else copy (packetWidth w + (lane - 2) * w) w
  else if f = 8 then copy (packetWidth w + r * w) 1
  else if f = 9 then copy (a + (D + lane * k)) k
  else if f = 10 then copy (a + 0) k
  else if f = 11 then copy (a + (D + (D + 0))) w
  else copy (a + (D + (D + w))) 1

private theorem window_action {r w : ℕ} (out : BitString (actionWidth r w))
    (tail : List Bool) (s : Registers r) :
    let bits := List.ofFn out ++ tail
    let run := tap s out
    window bits 0 4 = run.action.mode ∧ window bits 4 (w + 1) = run.action.a ∧
    window bits (4 + (w + 1)) (w + 1) = run.action.b ∧
    window bits (4 + ((w + 1) + (w + 1))) (w + 1) = run.action.c ∧
    (∀ i : Fin r, window bits (packetWidth w + i.val * w) w = run.arithmetic i) ∧
    window bits (packetWidth w + r * w) 1 = run.fault.toNat := by
  let ctrl := fun i : Fin (packetWidth w) => out (Fin.castAdd _ i)
  let ar := fun i : Fin (r * w + 1) => out (Fin.natAdd _ i)
  have hsplit : out = Fin.append ctrl ar := by
    funext i
    exact Fin.addCases (fun j => (Fin.append_left ctrl ar j).symm)
      (fun j => (Fin.append_right ctrl ar j).symm) i
  have hl : List.ofFn out ++ tail = List.ofFn ctrl ++ (List.ofFn ar ++ tail) := by
    conv_lhs => rw [hsplit, List.ofFn_fin_append, List.append_assoc]
  dsimp only
  rw [hl]
  have hc (j d : ℕ) (h : j + d ≤ packetWidth w) :
      window (List.ofFn ctrl ++ (List.ofFn ar ++ tail)) j d = window (List.ofFn ctrl) j d :=
    window_left (by simpa only [List.length_ofFn] using h)
  have hr (j d : ℕ) :
      window (List.ofFn ctrl ++ (List.ofFn ar ++ tail)) (packetWidth w + j) d =
        window (List.ofFn ar ++ tail) j d :=
    window_right _ _ _ _ _ List.length_ofFn
  have har : List.ofFn ar = List.ofFn (Fin.init ar) ++ [ar (Fin.last _)] := by
    rw [List.ofFn_succ' ar, List.concat_eq_append]
    rfl
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rw [hc 0 4 (by unfold packetWidth; omega)]
    rfl
  · rw [hc 4 (w+1) (by unfold packetWidth; omega)]
    rfl
  · rw [hc _ _ (by unfold packetWidth; omega)]
    simp only [tap, PublicControl.unpack, List.drop_drop, window, ctrl]
  · rw [hc _ _ (by unfold packetWidth; omega)]
    change ofBits _ = ofBits ((((List.ofFn ctrl).drop 4).drop (w+1)).drop (w+1))
    congr 1
    rw [List.drop_drop, List.drop_drop, Nat.add_assoc]
    apply List.take_of_length_le
    simp only [List.length_drop, List.length_ofFn, packetWidth]
    omega
  · intro i
    rw [hr, har, List.append_assoc, window_left]
    · change ofBits (BitString.listBlock w _ i.val) = _
      rw [BitString.listBlock_ofFn, ofBits_ofFn]
      rfl
    · simpa only [List.length_ofFn, ← Nat.succ_mul] using Nat.mul_le_mul_right w i.isLt
  · rw [hr, har, List.append_assoc]
    change window (List.ofFn (Fin.init ar) ++ ([ar (Fin.last _)] ++ tail)) (r*w + 0) 1 = _
    rw [window_right _ _ 0 1 (r*w) List.length_ofFn]
    change ofBits [ar (Fin.last _)] = (ar (Fin.last _)).toNat
    cases ar (Fin.last _) <;> rfl

/-- Every one of the thirteen physical word fields selects the semantic comparator argument,
including register lane zero padding and the slot claim at word width zero. -/
theorem field_value {r w k : ℕ} (out : BitString (actionWidth r w)) (y z : Row r k) (x : Slot w)
    (i : Fin (r + 2)) (f : Fin 13) :
    (field r w k i.val f.val).value (List.ofFn (comparisonRow out y z x)) =
      selectorInputs y x (tap (candidate y) out) (columnAt i) (z (columnAt i)).val f := by
  let sy := List.ofFn (packedRow y)
  let sz := List.ofFn (packedRow z)
  let q := List.ofFn ((BitString.equivFin w).symm x.2)
  let slots := q ++ [x.1]
  let rows := sy ++ (sz ++ slots)
  let src := List.ofFn out ++ rows
  have hsrc : List.ofFn (comparisonRow out y z x) = src := by
    have one : List.ofFn (fun _ : Fin 1 => x.1) = [x.1] := by simp [List.ofFn_succ]
    simp only [comparisonRow, List.ofFn_fin_append, one, src, rows, slots, q, sz, sy]
  rw [hsrc]
  obtain ⟨h0,h1,h2,h3,har,hfault⟩ := window_action out rows (candidate y)
  have hrow (j : Fin (r + 2)) :
      window src (actionWidth r w + j.val*k) k = (y (columnAt j)).val := by
    rw [show src = List.ofFn out ++ rows from rfl, window_right _ _ _ _ _ List.length_ofFn]
    change window (sy ++ _) _ _ = _
    rw [window_left]
    · exact window_row y j
    · simpa only [sy, List.length_ofFn, ← Nat.succ_mul] using Nat.mul_le_mul_right k j.isLt
  have hsucc (j : Fin (r + 2)) :
      window src (actionWidth r w + (rowWidth r k + j.val*k)) k = (z (columnAt j)).val := by
    rw [show src = List.ofFn out ++ rows from rfl, window_right _ _ _ _ _ List.length_ofFn]
    change window (sy ++ _) _ _ = _
    rw [window_right _ _ _ _ _ List.length_ofFn, window_left]
    · exact window_row z j
    · simpa only [sz, List.length_ofFn, ← Nat.succ_mul] using Nat.mul_le_mul_right k j.isLt
  have hslot (j d : ℕ) :
      window src (actionWidth r w + (rowWidth r k + (rowWidth r k + j))) d = window slots j d := by
    rw [show src = List.ofFn out ++ rows from rfl, window_right _ _ _ _ _ List.length_ofFn]
    change window (sy ++ (sz ++ slots)) _ _ = _
    rw [window_right _ _ _ _ _ List.length_ofFn, window_right _ _ _ _ _ List.length_ofFn]
  have hclaim : window slots 0 w = x.2.val := by
    simp [slots, q, window, ofBits_ofFn]
  have hchoice : window slots w 1 = x.1.toNat := by
    change window (q ++ [x.1]) (w + 0) 1 = _
    rw [window_right _ _ _ _ _ List.length_ofFn]
    change ofBits [x.1] = x.1.toNat
    cases x.1 <;> rfl
  have hidx : i.val = (columnAt i).index := by
    refine Fin.cases rfl (fun j => Fin.cases rfl (fun _ => rfl) j) i
  have hp := hrow (0 : Fin (r+1)).succ
  have hs := hrow (0 : Fin (r + 2))
  simp only [Fin.val_succ, Fin.val_zero, Nat.zero_add, Nat.one_mul, Nat.zero_mul,
    columnAt, Fin.cases_succ, Fin.cases_zero] at hp hs
  have hreg : (if i.val < 2 then lit 0 else copy (actionWidth r w + i.val*k) k).value src =
      (columnAt i).readReg (candidate y).regs := by
    refine Fin.cases rfl (fun j => Fin.cases rfl (fun b => ?_) j) i
    simpa [columnAt, Column.readReg, candidate, copy_value, window] using hrow b.succ.succ
  have halu : (if i.val < 2 then lit 0 else copy (packetWidth w + (i.val-2)*w) w).value src =
      (columnAt i).readReg (tap (candidate y) out).arithmetic := by
    refine Fin.cases rfl (fun j => Fin.cases rfl (fun b => ?_) j) i
    simpa [columnAt, Column.readReg, copy_value, window, src] using har b
  fin_cases f
  all_goals first
    | exact hidx
    | exact hreg
    | exact halu
    | (rw [show field r w k _ _ = copy _ _ from rfl, copy_value]
       first | exact h0 | exact h1 | exact h2 | exact h3 | exact hp | exact hfault
             | exact hsucc i | exact hs | exact (hslot 0 w).trans hclaim
             | exact (hslot w 1).trans hchoice)

/-- From a single set of physical inputs, wire the complete selector input for a column. -/
def selectorBus (r w k lane : ℕ) :
    Circuit signature (actionWidth r w + (rowWidth r k + (rowWidth r k + (w + 1)))) (13 * k) :=
  expand _ 13 k (field r w k lane)

/-- The generated bus is exact on arbitrary action outputs and arbitrary guessed rows. -/
theorem eval_selectorBus {r w k : ℕ} (out : BitString (actionWidth r w)) (y z : Row r k)
    (x : Slot w) (i : Fin (r + 2)) :
    (selectorBus r w k i.val).eval interpretation (comparisonRow out y z x) =
      buses k (selectorInputs y x (tap (candidate y) out) (columnAt i) (z (columnAt i)).val) := by
  rw [selectorBus, eval_expand]
  exact congrArg (buses k) (funext (field_value out y z x i))

private theorem fields_uniform {α : Type} {enc : α ↪ List Bool} {r w k lane f : α → ℕ}
    (hr : ComputableInPolyTime r enc encUnary) (hw : ComputableInPolyTime w enc encUnary)
    (hk : ComputableInPolyTime k enc encUnary) (hi : ComputableInPolyTime lane enc encUnary)
    (hf : ComputableInPolyTime f enc encUnary) (proj : Slice → ℕ)
    (hc : ∀ (a b : α → ℕ), ComputableInPolyTime a enc encUnary →
      ComputableInPolyTime b enc encUnary → ComputableInPolyTime (fun x => proj (copy (a x) (b x)))
        enc encUnary)
    (hl : ∀ (a : α → ℕ), ComputableInPolyTime a enc encUnary →
      ComputableInPolyTime (fun x => proj (lit (a x))) enc encUnary) :
    ComputableInPolyTime (fun x => proj (field (r x) (w x) (k x) (lane x) (f x))) enc encUnary := by
  have pi (p : Prop) [Decidable p] (a b : Slice) :
      proj (if p then a else b) = if p then proj a else proj b := by split <;> rfl
  unfold field
  simp only [pi, actionWidth, packetWidth, rowWidth]
  repeat' apply ite_decide (by fun_prop)
  all_goals first | apply hc <;> fun_prop | apply hl; fun_prop

/-- A single pair of constant gates supplies every column's wiring in a row. -/
def allInputs (r w k : ℕ) :
    Circuit signature (actionWidth r w + (rowWidth r k + (rowWidth r k + (w + 1))))
      ((r + 2) * (13 * k)) :=
  (Circuit.wiring signature (Fin.cast (Nat.mul_assoc (r + 2) 13 k).symm)).comp
    (expand _ ((r + 2)*13) k (fun u => field r w k (u / 13) (u % 13)))

/-- Generate every comparison input wire for every column using the three unary widths. -/
theorem allInputs_uniform {α : Type} {enc : α ↪ List Bool} {r w k : α → ℕ}
    (hr : ComputableInPolyTime r enc encUnary) (hw : ComputableInPolyTime w enc encUnary)
    (hk : ComputableInPolyTime k enc encUnary) :
    ComputableInPolyTime (fun x => (allInputs (r x) (w x) (k x)).code) enc encCode := by
  let m (x : α) := (r x+2) * (13*k x)
  have hn : ComputableInPolyTime (fun x => actionWidth (r x) (w x) +
      (rowWidth (r x) (k x) + (rowWidth (r x) (k x) + (w x + 1)))) enc encUnary := by
    unfold actionWidth packetWidth rowWidth
    fun_prop
  have hm : ComputableInPolyTime m enc encUnary := by unfold m; fun_prop
  have hh : ComputableInPolyTime (fun p : α × ℕ => p.2) (encProd enc encUnary) encUnary := snd _ _
  have hf := unary_mod' hh (const 13)
  have hi := unary_div' hh (const 13)
  have hp := fst enc encUnary
  unfold allInputs
  apply Circuit.computableInPolyTime_code_comp (unary_to_binary.comp hn)
  · apply Circuit.computableInPolyTime_code_wiring hm
    exact Circuit.computableInPolyTime_withFinUnary_val_binary (id' (encIn := _))
  · apply expand_uniform hn (by fun_prop) hk
    · exact fields_uniform (hr.comp hp) (hw.comp hp) (hk.comp hp) hi hf Slice.offset
        (fun _ _ ha _ => ha) (fun _ _ => const 0)
    · exact fields_uniform (hr.comp hp) (hw.comp hp) (hk.comp hp) hi hf Slice.width
        (fun _ _ _ hb => hb) (fun _ _ => const 0)
    · exact unary_to_binary.comp (fields_uniform (hr.comp hp) (hw.comp hp) (hk.comp hp) hi hf
        Slice.literal (fun _ _ _ _ => const 0) (fun _ ha => ha))

private theorem block_buses {n k : ℕ} (v : Fin n → ℕ) (j : Fin n) :
    BitString.block (buses k v) j = word k (v j) :=
  congrFun (BitString.blocksEquiv.apply_symm_apply (fun i => word k (v i))) j

/-- The physical thirteen-word inputs for every column are correct simultaneously. -/
theorem block_allInputs {r w k : ℕ} (out : BitString (actionWidth r w)) (y z : Row r k)
    (x : Slot w) (i : Fin (r + 2)) :
    BitString.block ((allInputs r w k).eval interpretation (comparisonRow out y z x)) i =
      buses k (selectorInputs y x (tap (candidate y) out) (columnAt i) (z (columnAt i)).val) := by
  funext u
  obtain ⟨⟨f,b⟩,rfl⟩ := finProdFinEquiv.surjective u
  have he : Fin.cast (Nat.mul_assoc (r + 2) 13 k).symm
      (finProdFinEquiv (i,finProdFinEquiv (f,b))) = finProdFinEquiv (finProdFinEquiv (i,f),b) := by
    apply Fin.ext
    simp only [Fin.val_cast, finProdFinEquiv_apply_val]
    ring
  have hd : (finProdFinEquiv (i,f)).val / 13 = i.val :=
    congrArg (fun u : Fin (r + 2) × Fin 13 => u.1.val) (finProdFinEquiv.symm_apply_apply (i,f))
  have hm : (finProdFinEquiv (i,f)).val % 13 = f.val :=
    congrArg (fun u : Fin (r + 2) × Fin 13 => u.2.val) (finProdFinEquiv.symm_apply_apply (i,f))
  simp only [allInputs, Circuit.eval_comp, Circuit.eval_wiring, eval_expand,
    BitString.block_apply, Function.comp_apply, he]
  change BitString.block (buses k _) (finProdFinEquiv (i,f)) b = BitString.block (buses k _) f b
  rw [block_buses, block_buses]
  simp only [hd,hm,field_value]

/-- All terminal selectors and all adjacency checks of one submitted clock row. -/
def comparisonBank (sel : SelectFamily) (cmp : RowAdjacency.Family) (r w k : ℕ) :
    Circuit signature (actionWidth r w + (rowWidth r k + (rowWidth r k + (w + 1)))) ((r + 2) * 1) :=
  ((comparison sel cmp r k).replicate (r + 2)).comp (allInputs r w k)

/-- Native uniformity includes the raw comparison-input wiring, selectors and checks. -/
theorem comparisonBank_uniform (sel : SelectFamily) (cmp : RowAdjacency.Family)
    {α : Type} {enc : α ↪ List Bool} {r w k : α → ℕ}
    (hr : ComputableInPolyTime r enc encUnary) (hw : ComputableInPolyTime w enc encUnary)
    (hk : ComputableInPolyTime k enc encUnary) :
    ComputableInPolyTime (fun x => (comparisonBank sel cmp (r x) (w x) (k x)).code)
      enc encCode := by
  unfold comparisonBank
  apply Circuit.computableInPolyTime_code_comp
    (unary_to_binary.comp (show ComputableInPolyTime (fun x => actionWidth (r x) (w x) +
      (rowWidth (r x) (k x) + (rowWidth (r x) (k x) + (w x + 1)))) enc encUnary by
        unfold actionWidth packetWidth rowWidth; fun_prop))
    _ (allInputs_uniform hr hw hk)
  exact Circuit.computableInPolyTime_code_replicate
    (unary_to_binary.comp (unary_mul' (const 13) hk))
    (unary_add' hr (const 2)) ((comparison_uniform sel cmp).comp (hr.prod hk))

/-- All wiring across the columns costs two additional gates per row. -/
theorem size_comparisonBank (sel : SelectFamily) (cmp : RowAdjacency.Family) (r w k : ℕ) :
    (comparisonBank sel cmp r w k).size = 2 + (r + 2) * (comparison sel cmp r k).size := by
  simp [comparisonBank, allInputs, size_expand]

private theorem normalize_fits {k : ℕ} (v : Fin 13 → ℕ) (h4 : Fits k 4)
    (h : ∀ i, Fits k (v i)) (i : Fin 10) : Fits k (normalize v i) := by
  have h2 : Fits k 2 := Nat.lt_trans (by decide : 2 < 4) h4
  have h0 : Fits k 0 := Nat.two_pow_pos _
  simp only [PublicWiring.normalize]
  split_ifs <;> first | exact h _ | assumption

private theorem physical_fits {r w pc t : ℕ} (out : BitString (actionWidth r w))
    (y z : Row r (busWidth r w pc t)) (x : Slot w) (i : Fin (r + 2)) (j : Fin 13) :
    Fits (busWidth r w pc t)
      (selectorInputs y x (tap (candidate y) out) (columnAt i) (z (columnAt i)).val j) := by
  let k := busWidth r w pc t
  let ar := tap (candidate y) out
  let c := columnAt i
  have hcap : 16 + 2 ^ (w+1) + r + 1 + pc + t < 2 ^ k := Nat.lt_log2_self
  have hpow : 0 < 2 ^ w := Nat.two_pow_pos _
  have h4 : 16 ≤ 2 ^ k := by omega
  have hw : 2 ^ w ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (word_le_busWidth _ _ _ _)
  have hw' : 2 ^ (w+1) ≤ 2 ^ k := by omega
  obtain ⟨hm,ha,hb,hc⟩ := PublicControl.unpack_bounds w (fun j => out (Fin.castAdd _ j))
  have he : Fits k ar.action.mode := hm.trans_le h4
  have ha' : Fits k ar.action.a := ha.trans_le hw'
  have hb' : Fits k ar.action.b := hb.trans_le hw'
  have hc' : Fits k ar.action.c := hc.trans_le hw'
  have hidx : Fits k c.index := by
    have h : (columnAt i).index = i.val := by
      refine Fin.cases rfl (fun j => Fin.cases rfl (fun _ => rfl) j) i
    change (columnAt i).index < 2 ^ k
    rw [h]; omega
  have hr : Fits k (c.readReg (candidate y).regs) := by
    cases c with
    | status | value => exact Nat.two_pow_pos _
    | reg j => exact (y (.reg j)).isLt
  have halu : Fits k (c.readReg ar.arithmetic) := by
    cases c with
    | status | value => exact Nat.two_pow_pos _
    | reg j => exact (BitString.equivFin _ _).isLt.trans_le hw
  have hbool (b : Bool) : Fits k b.toNat := by
    cases b
    · exact Nat.two_pow_pos _
    · exact Nat.lt_of_lt_of_le (by decide : 1 < 16) h4
  fin_cases j
  all_goals first
    | exact he | exact ha' | exact hb' | exact hc' | exact hidx
    | exact (y .value).isLt | exact hr | exact halu | exact hbool ar.fault | exact (z c).isLt
    | exact (y .status).isLt | exact x.2.isLt.trans_le hw | exact hbool x.1

/-- The physical bank tests the exact candidate successor word at the clock's explicit width.
The only input about the action producer concerns its outputs on running predecessor rows. -/
theorem comparisonBank_correct (sel : SelectFamily) (cmp : RowAdjacency.Family)
    (family : PublicControl.Family) (alu : ExactArithmetic.Family) {r w pc t : ℕ}
    (p : List (Instruction .exact r)) (out : BitString (actionWidth r w))
    (y z : Row r (busWidth r w pc t)) (x : Slot w) (i : Fin (r + 2))
    (ha : (y .status).val = 0 → tap (candidate y) out = signals family alu w p (candidate y) x) :
    let k := busWidth r w pc t
    let u := clockSignals family alu w p (readRow y) x
    let c := columnAt i
    BitString.block
        ((comparisonBank sel cmp r w k).eval interpretation (comparisonRow out y z x)) i =
      (cmp.circuitry r k).eval interpretation
        (encode k (input u.action u.current u.arithmetic u.fault c (z c).val)) := by
  intro k u c
  let v := selectorInputs y x (tap (candidate y) out) c (z c).val
  have hb := physical_fits out y z x i
  have h4 : Fits k 4 := by
    have hc : 16 + 2 ^ (w+1) + r + 1 + pc + t < 2 ^ k := Nat.lt_log2_self
    have hpow : 0 < 2 ^ w := Nat.two_pow_pos _
    change 4 < 2 ^ k
    omega
  have hv := normalize_clock family alu p y x (tap (candidate y) out) ha c (z c).val
  simp only [comparisonBank, Circuit.eval_comp, Circuit.eval_replicate, block_blockMap,
    block_allInputs, comparison]
  rw [select_correct sel k v hb (normalize_fits v h4 hb), hv]
  rfl

end Cslib.WordRAM.RegisterTrace.Compiler.OutputBuses
