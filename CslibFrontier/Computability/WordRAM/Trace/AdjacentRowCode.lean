/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.BatcherEqualityTail
public import CslibFrontier.Computability.WordRAM.Trace.AdjacentCircuit
import all CslibFrontier.Computability.WordRAM.Trace.BatcherEqualityTail
import all CslibFrontier.Computability.WordRAM.Trace.AdjacentCircuit

/-!
# Exact local gate order for sorted adjacent-row probe predicates
-/

public section

namespace Cslib.WordRAM.Probe.AdjacentCode

open Circuits Circuits.Boolean
open RegisterTrace.Compiler.PairSweep.DescriptorRelocation

/-- The Boolean operations and wire references of one straight-line fragment. -/
structure Fragment where
  /-- In-order gate words. -/
  gates : List (Circuits.Boolean.Op × List ℕ)
  /-- The wire designated as the fragment's single result. -/
  output : ℕ

private def codeFragment (code : List (Circuits.Boolean.Op × List ℕ) × List ℕ) : Fragment :=
  ⟨code.1, code.2.getD 0 0⟩

/-- A formula's exact gates and output in the numbering after `offset` earlier gates. -/
def compile {n : ℕ} (f : Formula signature n) (offset : ℕ) : Fragment :=
  codeFragment (Circuit.shiftCode n offset f.toCircuit.code)

private theorem shiftWire_twice (n p q : ℕ) :
    Circuit.shiftCodeWire n p ∘ Circuit.shiftCodeWire n q = Circuit.shiftCodeWire n (q + p) := by
  funext i
  by_cases h : i < n
  · simp [Circuit.shiftCodeWire, h]
  · have h' : ¬ i + q < n := by omega
    simp [Circuit.shiftCodeWire, h, h', Nat.add_assoc]

private theorem once {n : ℕ} (f : Formula signature n) :
    f.toCircuit.code.2 = [(f.toCircuit.outputs 0).toNat] := by
  simp [Circuit.code, List.ofFn_succ]

/-- Append a gate after the gates of its operand fragments. -/
def binary (op : Circuits.Boolean.Op) (frontier : ℕ) (a b : Fragment) : Fragment :=
  ⟨a.gates ++ b.gates ++ [(op, [a.output, b.output])],
    frontier + a.gates.length + b.gates.length⟩

/-- Append a negation after its operand fragment. -/
def negate (frontier : ℕ) (a : Fragment) : Fragment :=
  ⟨a.gates ++ [(.not, [a.output])], frontier + a.gates.length⟩

private theorem binary_raw {n : ℕ} (op : Circuits.Boolean.Op)
    (h : signature.Arity op = 2) (a b : Formula signature n) :
    (Formula.gate₂ op h a b).toCircuit.code =
      ((Circuit.appendCode n a.toCircuit.code b.toCircuit.code).1 ++
        [(op, [(a.toCircuit.outputs 0).toNat,
          Circuit.shiftCodeWire n a.toCircuit.code.1.length (b.toCircuit.outputs 0).toNat])],
        [n + a.toCircuit.code.1.length + b.toCircuit.code.1.length]) := by
  have hzero : Circuit.shiftCodeWire n 0 = id := by
    funext i
    by_cases hi : i < n <;> simp [Circuit.shiftCodeWire, hi]
  cases op
  · simp at h
  · simp at h
  all_goals
    simp [Formula.gate₂, Formula.toCircuit, Circuit.code_comp, Circuit.code_pi,
      Circuit.code_oneGate, List.ofFn_succ, Circuit.appendCodes, Circuit.appendCode, hzero,
      Circuit.compCode, Circuit.compCodeWire, once, List.getD_eq_getElem?_getD, Nat.add_assoc]

private theorem negate_raw {n : ℕ} (f : Formula signature n) :
    f.not.toCircuit.code =
      (f.toCircuit.code.1 ++ [(.not, [(f.toCircuit.outputs 0).toNat])],
        [n + f.toCircuit.code.1.length]) := by
  have hzero : Circuit.shiftCodeWire n 0 = id := by
    funext i
    by_cases hi : i < n <;> simp [Circuit.shiftCodeWire, hi]
  simp [Formula.not, Formula.toCircuit, Circuit.code_comp, Circuit.code_pi,
    Circuit.code_oneGate, List.ofFn_succ, Circuit.appendCodes, Circuit.appendCode, hzero,
    Circuit.compCode, Circuit.compCodeWire, once, List.getD_eq_getElem?_getD]

/-- The scalar fragment schedule preserves the original left-to-right gate order. -/
theorem compile_binary {n : ℕ} (op : Circuits.Boolean.Op) (h : signature.Arity op = 2)
    (a b : Formula signature n) (off : ℕ) :
    compile (Formula.gate₂ op h a b) off =
      binary op (n + off) (compile a off) (compile b (off + (compile a off).gates.length)) := by
  have hs (i : ℕ) :
      Circuit.shiftCodeWire n off (Circuit.shiftCodeWire n a.toCircuit.code.1.length i) =
        Circuit.shiftCodeWire n (off + a.toCircuit.code.1.length) i := by
    simpa only [Function.comp_apply, Nat.add_comm off] using
      congrFun (shiftWire_twice n off a.toCircuit.code.1.length) i
  have hg (i : ℕ) : Circuit.shiftCodeWire n off (n + i) = n + (off + i) := by
    simp [Circuit.shiftCodeWire, show ¬ n + i < n by omega, Nat.add_assoc, Nat.add_comm i off]
  simp [compile, binary_raw, binary, codeFragment, Circuit.shiftCode, Circuit.appendCode,
    List.map_map, once, Function.comp_def, hs, hg, Nat.add_assoc]

/-- Negation appends one gate after the exact operand fragment. -/
theorem compile_not {n : ℕ} (f : Formula signature n) (off : ℕ) :
    compile f.not off = negate (n + off) (compile f off) := by
  have hshift (i : ℕ) : ¬ n + i < n := by omega
  simp [compile, negate, negate_raw, Circuit.shiftCode, codeFragment, once,
    Circuit.shiftCodeWire, hshift, Nat.add_left_comm, Nat.add_comm, Nat.add_assoc]

/-- Equality scanners have the same forward and reverse gate order at every frontier. -/
theorem compile_equalBits {n k : ℕ} (a b : Fin k → Fin n) (off : ℕ) :
    compile (Formula.equalBits a b) off =
      ⟨EqualityTail.gates (n + off) (fun i => (a i).val) (fun i => (b i).val),
        n + off + 6 * k⟩ := by
  have hg (j : ℕ) : Circuit.shiftCodeWire n off (n + j) = n + off + j := by
    simp [Circuit.shiftCodeWire, show ¬ n + j < n by omega, Nat.add_right_comm]
  have hf (f : Fin k → Fin n) (i : Fin k) :
      Circuit.shiftCodeWire n off (f i).val = (f i).val := by
    simp [Circuit.shiftCodeWire, (f i).isLt]
  have hgate := EqualityTail.gates_map (fun i => (a i).val) (fun i => (b i).val)
    (Circuit.shiftCodeWire n off) hg
  have ha : (Circuit.shiftCodeWire n off ∘ fun i => (a i).val) = (fun i => (a i).val) :=
    funext (hf a)
  have hb : (Circuit.shiftCodeWire n off ∘ fun i => (b i).val) = (fun i => (b i).val) :=
    funext (hf b)
  rw [ha, hb] at hgate
  change (EqualityTail.gates n (fun i => (a i).val) (fun i => (b i).val)).map
    (fun g => (g.1, g.2.map (Circuit.shiftCodeWire n off))) = _ at hgate
  simp [compile, codeFragment, Circuit.shiftCode, EqualityTail.equalBits_code, hg, hgate]

/-- A scalar schedule parameterized by its first available gate wire. -/
abbrev Plan := ℕ → Fragment

/-- Designate one input number without producing any gates. -/
def input (i : ℕ) : Plan := fun _ => ⟨[], i⟩

/-- Compare two intervals of input bits, in order. -/
def compare (k left right : ℕ) : Plan := fun frontier =>
  ⟨EqualityTail.gates frontier (fun i : Fin k => left + i.val) (fun i => right + i.val),
    frontier + 6 * k⟩

/-- Emit two fragments consecutively and combine their designated outputs. -/
def join (op : Circuits.Boolean.Op) (a b : Plan) : Plan := fun frontier =>
  let A := a frontier
  binary op frontier A (b (frontier + A.gates.length))

/-- Emit a negation of the preceding fragment. -/
def neg (a : Plan) : Plan := fun frontier => negate frontier (a frontier)

/-- Per-row gate schedule for the original adjacent-row predicate. -/
def row (a w i : ℕ) : Plan :=
  let r := (a + (w + w)) + 1
  let here := r * i
  let before := r * (i - 1)
  let tag := input here
  let first := compare w (here + a + 1) (here + a + w + 1)
  if i = 0 then join .or tag first
  else
    let same := compare a (before + 1) (here + 1)
    let previous := compare w (here + a + 1) (before + a + 1)
    join .or tag (join .or (join .and same previous) (join .and (neg same) first))

private theorem compile_input {n : ℕ} (i : Fin n) (off : ℕ) :
    compile (.input i) off = input i.val (n + off) := by
  change codeFragment (Circuit.shiftCode n off (Circuit.wiring signature (fun _ : Fin 1 => i)).code)
    = _
  simp [Circuit.code_wiring, List.ofFn_succ, codeFragment, Circuit.shiftCode, input,
    Circuit.shiftCodeWire, i.isLt]

private theorem bin_plan {n : ℕ} (op : Circuits.Boolean.Op) (h : signature.Arity op = 2)
    {f g : Formula signature n} {a b : Plan}
    (ha : ∀ off, compile f off = a (n + off))
    (hb : ∀ off, compile g off = b (n + off)) (off : ℕ) :
    compile (Formula.gate₂ op h f g) off = join op a b (n + off) := by
  simp only [compile_binary, ha, hb, join, Nat.add_assoc]

private theorem neg_plan {n : ℕ} {f : Formula signature n} {a : Plan}
    (ha : ∀ off, compile f off = a (n + off)) (off : ℕ) :
    compile f.not off = neg a (n + off) := by rw [compile_not, ha, neg]

private theorem compare_plan {n k : ℕ} {a b : Fin k → Fin n} (left right : ℕ)
    (ha : ∀ j, (a j).val = left + j.val) (hb : ∀ j, (b j).val = right + j.val) (off : ℕ) :
    compile (Formula.equalBits a b) off = compare k left right (n + off) := by
  simp only [compile_equalBits, compare, ha, hb]

private theorem tag_val {n : ℕ} (a w : ℕ) (i : Fin n) :
    (rowPin a w i 0).val = width a w * i.val := by
  simp [rowPin, finProdFinEquiv_apply_val]

private theorem addr_val {n : ℕ} (a w : ℕ) (i : Fin n) (j : Fin a) :
    (addrPin a w i j).val = width a w * i.val + 1 + j.val := by
  simp [addrPin, rowPin, finProdFinEquiv_apply_val]
  omega

private theorem word_val {n : ℕ} (a w : ℕ) (i : Fin n) (j : Fin w) :
    (wordPin a w i j).val = width a w * i.val + a + 1 + j.val := by
  simp [wordPin, rowPin, finProdFinEquiv_apply_val, -Fin.natAdd_eq_addNat]
  omega

private theorem init_val {n : ℕ} (a w : ℕ) (i : Fin n) (j : Fin w) :
    (initPin a w i j).val = width a w * i.val + a + w + 1 + j.val := by
  simp [initPin, rowPin, finProdFinEquiv_apply_val, -Fin.natAdd_eq_addNat]
  omega

/-- The original adjacency formula for one sorted probe row. -/
def rowFormula {n : ℕ} (a w : ℕ) (i : Fin n) :
    Formula signature (n * ((a + (w + w)) + 1)) := rowCheck a w i

/-- The exact numbered gates of an individual sorted probe check. -/
theorem row_exact {n : ℕ} (a w : ℕ) (i : Fin n) (off : ℕ) :
    compile (rowFormula a w i) off = row a w i.val (n * ((a + (w + w)) + 1) + off) := by
  unfold rowFormula
  by_cases h : 0 < i.val
  · simp only [rowCheck, dite_eq_left h, row, show i.val ≠ 0 by omega, ite_false]
    have ht (j : ℕ) := (compile_input (rowPin a w i 0) j).trans
      (congrArg (fun t => input t (n * width a w + j)) (tag_val a w i))
    have hs : ∀ j, compile (Formula.equalBits
        (addrPin a w (⟨i.val - 1, by omega⟩ : Fin n)) (addrPin a w i)) j =
      compare a (width a w * (i.val - 1) + 1) (width a w * i.val + 1) (n * width a w + j) :=
      compare_plan _ _ (addr_val a w _) (addr_val a w i)
    have hp : ∀ j, compile (Formula.equalBits (wordPin a w i)
        (wordPin a w (⟨i.val - 1, by omega⟩ : Fin n))) j =
      compare w (width a w * i.val + a + 1) (width a w * (i.val - 1) + a + 1)
        (n * width a w + j) :=
      compare_plan _ _ (word_val a w i) (word_val a w _)
    have hf : ∀ j, compile (Formula.equalBits (wordPin a w i) (initPin a w i)) j =
      compare w (width a w * i.val + a + 1) (width a w * i.val + a + w + 1)
        (n * width a w + j) :=
      compare_plan _ _ (word_val a w i) (init_val a w i)
    exact bin_plan .or rfl ht
      (bin_plan .or rfl (bin_plan .and rfl hs hp) (bin_plan .and rfl (neg_plan hs) hf)) off
  · simp only [rowCheck, row, show i.val = 0 by omega, ite_true,
      Nat.mul_zero, Nat.zero_add]
    have ht (j : ℕ) : compile (.input (rowPin a w i 0)) j = input 0 (n * width a w + j) := by
      rw [compile_input, tag_val, show i.val = 0 by omega, Nat.mul_zero]
    have hf : ∀ j, compile (Formula.equalBits (wordPin a w i) (initPin a w i)) j =
      compare w (a + 1) (a + w + 1) (n * width a w + j) := by
      intro j
      refine compare_plan _ _ (fun k => ?_) (fun k => ?_) j
      · simp [word_val, show i.val = 0 by omega]
      · simp [init_val, show i.val = 0 by omega]
    exact bin_plan .or rfl ht hf off

/-- Exact postorder schedule for a perfect subtree of adjacent-row checks. -/
def block (a w : ℕ) : ℕ → ℕ → Plan
  | 0, start => row a w start
  | d + 1, start => join .and (block a w d start) (block a w d (start + 2 ^ d))

private def interval {α : Type} (f : ℕ → α) (d start : ℕ) : List α :=
  List.ofFn fun i : Fin (2 ^ d) => f (start + i.val)

private theorem interval_split {α : Type} (f : ℕ → α) (d start : ℕ) :
    interval f (d + 1) start = interval f d start ++ interval f d (start + 2 ^ d) := by
  unfold interval
  rw [List.ofFn_congr (show 2 ^ (d + 1) = 2 ^ d + 2 ^ d by rw [Nat.pow_succ, Nat.mul_two])]
  rw [← List.ofFn_fin_append]
  congr 1
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp
  · simp [Fin.val_natAdd, Nat.add_assoc, -Fin.natAdd_eq_addNat]

private theorem interval_len {α : Type} (f : ℕ → α) (d start : ℕ) :
    (interval f d start).length = 2 ^ d := by simp [interval]

private theorem fold_interval {n : ℕ} (f : ℕ → Formula signature n) (d start : ℕ) :
    let l := interval f (d + 1) start
    Formula.andList l =
      (Formula.andList (interval f d start)).and
        (Formula.andList (interval f d (start + 2 ^ d))) := by
  intro l
  have hl : l.length = 2 ^ d + 2 ^ d := by
    rw [interval_len, Nat.pow_succ, Nat.mul_two]
  have hpos := Nat.two_pow_pos d
  have hhalf : l.length / 2 = (interval f d start).length := by
    rw [hl, ← Nat.mul_two, Nat.mul_div_left _ (by decide), interval_len]
  have hsplit : l = interval f d start ++ interval f d (start + 2 ^ d) := interval_split _ _ _
  have htake : l.take (l.length / 2) = interval f d start := by
    rw [hhalf, hsplit, List.take_left]
  have hdrop : l.drop (l.length / 2) = interval f d (start + 2 ^ d) := by
    rw [hhalf, hsplit, List.drop_left]
  unfold Formula.andList Formula.balanced
  rw [List.balancedFold_of_two_le (by omega : 2 ≤ l.length), htake, hdrop,
    Formula.gate₂_and]

private theorem block_exact {n : ℕ} (a w : ℕ) (f : ℕ → Formula signature (n * width a w))
    (d start off : ℕ)
    (h : ∀ i, start ≤ i → i < start + 2 ^ d →
      ∀ j, compile (f i) j = row a w i (n * width a w + j)) :
    compile (Formula.andList (interval f d start)) off =
      block a w d start (n * width a w + off) := by
  induction d generalizing start off with
  | zero =>
    simpa [interval, block, List.ofFn_succ] using h start le_rfl (by simp) off
  | succ d ih =>
    rw [fold_interval, block]
    apply bin_plan .and rfl
    · intro j
      apply ih
      intro i hi hlo k
      apply h _ hi _ k
      rw [Nat.pow_succ, Nat.mul_two]
      omega
    · intro j
      apply ih
      intro i hi hlo k
      apply h _ (by omega) _ k
      rw [Nat.pow_succ, Nat.mul_two]
      omega

/-- The native traversal target is exactly the original balanced adjacent-row formula. -/
theorem adjacent_exact (d a w off : ℕ) :
    compile (adjacentCheck (2 ^ d) a w) off =
      block a w d 0 (2 ^ d * ((a + (w + w)) + 1) + off) := by
  let f (i : ℕ) : Formula signature (2 ^ d * width a w) :=
    if h : i < 2 ^ d then rowCheck a w ⟨i, h⟩ else Formula.const true
  have he : interval f d 0 = List.ofFn (rowCheck (n := 2 ^ d) a w) := by
    unfold interval
    congr 1
    funext i
    simp [f, i.isLt]
  rw [adjacentCheck, ← he]
  apply block_exact
  intro i hi hu j
  have hil : i < 2 ^ d := by omega
  rw [show f i = rowCheck a w ⟨i, hil⟩ by simp [f, hil]]
  exact row_exact _ _ _ _

/-- The bit tests, true constant and reverse joins occupy six gates per bit plus one. -/
theorem compare_length (k l r f : ℕ) : ((compare k l r f).gates).length = 6 * k + 1 := by
  simp [compare, EqualityTail.gates, EqualityTail.heads, EqualityTail.joins, EqualityTail.head,
    List.length_flatten, List.map_ofFn, Function.comp_def, Nat.mul_comm]
  omega

/-- Number of gates of each chronological row, with a shorter first-row case. -/
def rowCount (a w i : ℕ) : ℕ := if i = 0 then 6 * w + 2 else 12 * (a + w) + 9

/-- A serialized row has its exact branch-dependent number of gates. -/
theorem row_length (a w i f : ℕ) : (row a w i f).gates.length = rowCount a w i := by
  by_cases hi : i = 0 <;>
    simp [row, rowCount, hi, join, neg, input, binary, negate, compare_length]; omega

/-- The last gate of each row is its designated result. -/
theorem row_output (a w i f : ℕ) : (row a w i f).output = f + rowCount a w i - 1 := by
  by_cases hi : i = 0 <;>
    simp [row, rowCount, hi, join, neg, input, binary, negate, compare_length]; omega

/-- Count a complete dyadic range's row gates and one conjunction per internal node. -/
def blockCount (a w d start : ℕ) : ℕ :=
  let n := 2 ^ d
  (if start = 0 then (6 * w + 2) + (n - 1) * (12 * (a + w) + 9)
   else n * (12 * (a + w) + 9)) + (n - 1)

/-- The two child sizes precede their common root in postorder. -/
theorem blockCount_succ (a w d start : ℕ) :
    blockCount a w (d + 1) start =
      blockCount a w d start + blockCount a w d (start + 2 ^ d) + 1 := by
  have hn := Nat.two_pow_pos d
  have hstart : start + 2 ^ d ≠ 0 := by omega
  have hDouble : (2 ^ d + 2 ^ d : ℕ) - 1 = (2 ^ d - 1) + 2 ^ d := by omega
  by_cases hs : start = 0
  all_goals
    simp only [blockCount, Nat.pow_succ, Nat.mul_two, hs, hstart, ite_true, ite_false,
      hDouble, Nat.add_mul, Nat.zero_add, Nat.ne_of_gt hn]
    omega

/-- A perfect subtree's full gate span does not depend on its absolute wire frontier. -/
theorem block_length (a w d start f : ℕ) :
    (block a w d start f).gates.length = blockCount a w d start := by
  induction d generalizing start f with
  | zero =>
    rw [block, row_length]
    simp [rowCount, blockCount]
  | succ d ih =>
    simp only [block, join, binary, List.length_append, List.length_cons, List.length_nil,
      ih, blockCount_succ]

/-- Designated child wires can be computed directly from a subtree's size and first wire. -/
theorem block_output (a w d start f : ℕ) :
    (block a w d start f).output = f + blockCount a w d start - 1 := by
  cases d with
  | zero =>
    have h := block_length a w 0 start f
    rw [block, row_length] at h
    rw [block, row_output, h]
  | succ d =>
    simp only [block, join, binary, block_length, blockCount_succ, ← Nat.add_assoc,
      Nat.add_sub_cancel]

/-- A gate or an equality interval emitted by one piece of a row predicate. -/
inductive Piece where
  /-- A single literal gate with its wire references. -/
  | gate (op : Circuits.Boolean.Op) (wires : List ℕ)
  /-- All gates testing equality of two consecutive sections. -/
  | eq (width left right frontier : ℕ)

/-- Expand a single piece using the original equality ordering. -/
def Piece.gates : Piece → List (Circuits.Boolean.Op × List ℕ)
  | .gate op wires => [(op, wires)]
  | .eq width l r f => (compare width l r f).gates

/-- Order the small fixed set of literal/interval pieces for the original row predicate. -/
def pieces (a w i f : ℕ) : List Piece :=
  let stride := (a + (w + w)) + 1
  let cur := stride * i
  let prior := stride * (i - 1)
  let word := cur + a + 1
  let initial := cur + a + w + 1
  let A := 6 * a + 1
  let W := 6 * w + 1
  if i = 0 then [.eq w word initial f, .gate .or [cur, f + W - 1]]
  else
    let p := f + A
    let left := p + W
    let s := left + 1
    let neq := s + A
    let t := neq + 1
    let right := t + W
    let matchRead := right + 1
    [.eq a (prior + 1) (cur + 1) f, .eq w word (prior + a + 1) p,
      .gate .and [p - 1, left - 1], .eq a (prior + 1) (cur + 1) s,
      .gate .not [neq - 1], .eq w word initial t, .gate .and [neq, right - 1],
      .gate .or [left, right], .gate .or [cur, matchRead]]

/-- All literal and equality pieces concatenate to the exact serialized row. -/
theorem row_pieces (a w i f : ℕ) :
    (row a w i f).gates = (pieces a w i f).flatMap Piece.gates := by
  by_cases h : i = 0
  · simp [row, pieces, h, join, input, binary, Piece.gates, compare, Nat.add_assoc]
  · have hout (k l r frontier : ℕ) : (compare k l r frontier).output = frontier + 6 * k := rfl
    simp [row, pieces, h, join, input, binary, neg, negate, Piece.gates, compare_length,
      List.append_assoc, hout, Nat.add_assoc]
    constructor
    · omega
    constructor
    · omega
    omega

end Cslib.WordRAM.Probe.AdjacentCode
