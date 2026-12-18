/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.Encoding
public import CslibFrontier.Computability.Circuit.Arithmetic.ComputedWithin
public import Mathlib.Data.ZMod.Basic
import CslibFrontier.Computability.Circuit.Arithmetic.EncodingSize
import CslibFrontier.Computability.Circuit.Encoding.EvaluationTime
import CslibFrontier.Computability.Circuit.Encoding.MapOp
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinarySizeFacts
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD

/-!
# Arithmetic circuit evaluation with a runtime modulus

A binary modulus, a binary input list and ordinary circuit code with natural
constants suffice to evaluate an arithmetic circuit in polynomial bit time.
The evaluator reduces every value modulo the given modulus. Empty or invalid
wire references read zero, and modulus zero uses modulus one.

## Main definitions

* `modularGateValue` evaluates a single encoded gate.
* `modularTrace` records the input residues and the residue after each gate.
* `modularOutputs` reads the designated outputs from the trace.

## Main results

* `computableInPolyTime_modularTrace` and `computableInPolyTime_modularOutputs` give
  polynomial-time multi-tape machines for the trace and outputs.
* `modularOutputs_code` identifies the outputs with typed circuit evaluation over
  `ZMod p` when `p ≠ 0`.
* `length_enc_modular_code_le` bounds the code length, including constants and wire indices.
-/

public section

namespace Cslib.Circuits.Arithmetic

open Turing.MultiTapeTM ComputableInPolyTime

/-- Value of one encoded gate as a nonnegative residue. Missing arguments read zero. -/
@[expose] def modularGateValue (p : ℕ) (xs : List ℕ) (g : ArithOp ℕ × List ℕ) : ℕ :=
  arithInterpretation ℕ g.1 (fun i => g.2[i.val]?.elim 0 (xs.getD · 0)) % max p 1

/-- Trace of the binary-coded circuit over the runtime modulus.
Input and gate values are represented by their nonnegative residues. -/
@[expose] def modularTrace (p : ℕ) (xs : List ℕ) (gates : List (ArithOp ℕ × List ℕ)) : List ℕ :=
  gates.foldl (fun tr g => tr ++ [modularGateValue p tr g]) (xs.map (· % max p 1))

/-- The framed binary modulus, the framed list of binary inputs and the gate list.
Each gate carries an operation tag (a Boolean for addition or multiplication, or a binary
natural constant) and a list of binary wire indices. -/
abbrev encModularTraceArgs :
    (ℕ × List ℕ × List (ArithOp ℕ × List ℕ)) ↪ List Bool :=
  encProd encNat (encProd (encList encNat) (encList (Circuit.encGate (ArithOp.encoding encNat))))

private abbrev encGateStep :
    ((ℕ × List ℕ) × (ArithOp ℕ × List ℕ)) ↪ List Bool :=
  encProd (encProd encNat (encList encNat)) (Circuit.encGate (ArithOp.encoding encNat))

attribute [local fun_prop] binary_max' binary_mod'

private theorem modularGateValue_polyTime :
    ComputableInPolyTime (fun q : (ℕ × List ℕ) × (ArithOp ℕ × List ℕ) =>
      modularGateValue q.1.1 q.1.2 q.2) encGateStep encNat := by
  let encTag := encSum encBool encNat
  have hop : ComputableInPolyTime (fun q => q.2.1) encGateStep (ArithOp.encoding encNat) :=
    by polytime
  have htag : ComputableInPolyTime (fun q => ArithOp.equivSum q.2.1) encGateStep encTag :=
    hop.of_enc_eq (fun _ => rfl)
  let branch (q : (ℕ × List ℕ) × (ArithOp ℕ × List ℕ)) (multiply : Bool) :=
    let w := fun i => q.2.2[i]?.elim 0 (q.1.2.getD · 0)
    if multiply then w 0 * w 1 else w 0 + w 1
  have hbinary : ComputableInPolyTime (fun q => branch q.1 q.2)
      (encProd encGateStep encBool) encNat := by
    have harg (i : ℕ) : ComputableInPolyTime (fun q => q.1.2.2[i]?.elim 0 (q.1.1.2.getD · 0))
        (encProd encGateStep encBool) encNat :=
      optionElimWithInput (encB := encNat)
        (getElem? (encL := encList encNat) (by polytime) (const i)) (const 0)
        (listGetD_binary 0 (encL := encList encNat) (by polytime) (by polytime))
    polytime [branch]
  have hg := sumElimWithInput (left := branch) (right := fun _ c => c)
    htag hbinary (by polytime)
  have hmod : ComputableInPolyTime (fun q =>
      (ArithOp.equivSum q.2.1).elim (branch q) id % max q.1.1 1) encGateStep encNat := by
    polytime
  refine hmod.of_enc_eq ?_
  rintro ⟨_, op, _⟩
  cases op <;> rfl

private theorem modularGateValue_le (p : ℕ) (xs : List ℕ) (g : ArithOp ℕ × List ℕ) :
    modularGateValue p xs g ≤ p := by
  unfold modularGateValue
  exact Nat.le_of_lt_succ ((Nat.mod_lt _ (by omega : 0 < max p 1)).trans_le
    (by omega : max p 1 ≤ p + 1))

/-- One multi-tape machine evaluates encoded arithmetic gate lists in polynomial
time with the modulus supplied in binary. The runtime charges the whole input
and code, with no unit-cost field operations. -/
theorem computableInPolyTime_modularTrace :
    ComputableInPolyTime (fun q => modularTrace q.1 q.2.1 q.2.2) encModularTraceArgs
      (encList encNat) := by
  have hgate := modularGateValue_polyTime
  unfold modularTrace
  refine foldlWith_of_bounded_growth (encP := encNat) (encIn := encModularTraceArgs)
    (encA := Circuit.encGate (ArithOp.encoding encNat))
    (encL := encList (Circuit.encGate (ArithOp.encoding encNat)))
    (par := fun q => q.1)
    (step := fun p tr g => tr ++ [modularGateValue p tr g])
    ?_ ?_ ?_ ?_ (growth := fun q => 2 * (encNat q.1).length + 1) ?_ ?_
  iterate 4 polytime
  · growth_poly
  intro q tr g _
  have h := length_encNat_mono (modularGateValue_le q.1 tr g)
  simp only [encList_append, encList_cons, encList_nil, List.append_nil, List.length_append,
    length_delimit]
  omega

/-- The framed binary modulus and input list, then the circuit code.
The code pairs the list of tagged gates and their binary indices with the list of
binary output wire numbers. -/
abbrev encModularEvalArgs : (ℕ × List ℕ × (List (ArithOp ℕ × List ℕ) × List ℕ)) ↪ List Bool :=
  encProd encNat (encProd (encList encNat) (Circuit.encCode (ArithOp.encoding encNat)))

/-- Evaluate the binary-indexed outputs of a circuit with a runtime modulus. -/
@[expose] def modularOutputs (p : ℕ) (xs : List ℕ)
    (code : List (ArithOp ℕ × List ℕ) × List ℕ) : List ℕ :=
  code.2.map fun o => (modularTrace p xs code.1).getD o 0

/-- Evaluating all designated outputs also takes polynomial bit time. -/
theorem computableInPolyTime_modularOutputs :
    ComputableInPolyTime (fun q => modularOutputs q.1 q.2.1 q.2.2) encModularEvalArgs
      (encList encNat) := by
  have htrace := computableInPolyTime_modularTrace
  unfold modularOutputs
  refine mapWithInput (encA := encNat) ?_ ?_
  · polytime
  exact listGetD_binary 0 (encL := encList encNat) (by polytime) (by polytime)

private theorem modularGateValue_zmod {p : ℕ} [NeZero p] (xs : List (ZMod p))
    (g : ArithOp (ZMod p) × List ℕ) :
    modularGateValue p (xs.map ZMod.val) (ArithOp.map ZMod.val g.1, g.2) =
      (arithInterpretation (ZMod p) g.1
        (fun i => g.2[i.val]?.elim 0 (xs.getD · 0))).val := by
  rcases g with ⟨op, args⟩
  let arg (i : ℕ) := args[i]?.elim 0 (xs.getD · 0)
  let val (i : ℕ) := args[i]?.elim 0 ((xs.map ZMod.val).getD · 0)
  have hwire (i : ℕ) : val i = (arg i).val := by
    cases h : args[i]? with
    | none => simp [arg, val, h]
    | some a =>
      simp only [arg, val, h, Option.elim_some]
      exact (ZMod.val_zero (n := p) ▸ List.getD_map (l := xs) (d := 0) ZMod.val)
  cases op with
  | add =>
    change (val 0 + val 1) % max p 1 = (arg 0 + arg 1).val
    rw [max_eq_left NeZero.one_le, hwire, hwire, ZMod.val_add]
  | mul =>
    change val 0 * val 1 % max p 1 = (arg 0 * arg 1).val
    rw [max_eq_left NeZero.one_le, hwire, hwire, ZMod.val_mul]
  | const c =>
    change c.val % max p 1 = c.val
    rw [max_eq_left NeZero.one_le, Nat.mod_eq_of_lt (ZMod.val_lt c)]

private theorem modularTrace_zmod {p : ℕ} [NeZero p] (xs : List (ZMod p))
    (gates : List (ArithOp (ZMod p) × List ℕ)) :
    modularTrace p (xs.map ZMod.val) (gates.map fun g => (ArithOp.map ZMod.val g.1, g.2)) =
      (evalCode (arithInterpretation (ZMod p)) 0 xs gates).map ZMod.val := by
  unfold modularTrace
  rw [List.foldl_map, List.map_map]
  have hx : (fun a : ZMod p => a.val % max p 1) = ZMod.val := by
    funext a
    rw [max_eq_left NeZero.one_le, Nat.mod_eq_of_lt (ZMod.val_lt a)]
  change List.foldl _ (xs.map (fun a => a.val % max p 1)) gates = _
  rw [hx]
  unfold evalCode
  induction gates generalizing xs with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons]
    rw [modularGateValue_zmod xs g]
    simpa only [evalCodeStep, List.map_append, List.map_cons, List.map_nil] using
      ih (evalCodeStep (arithInterpretation (ZMod p)) 0 (xs, g))

/-- Mapping circuit constants to natural residues and using the runtime-modulus
evaluator computes exactly the residues of the circuit's modular outputs. -/
theorem modularOutputs_code {p N M : ℕ} [NeZero p]
    (c : Circuit (arithSignature (ZMod p)) N M) (x : Fin N → ZMod p) :
    modularOutputs p (List.ofFn (ZMod.val ∘ x)) (c.mapOp (ArithOp.map ZMod.val)).code =
      List.ofFn (ZMod.val ∘ c.eval (arithInterpretation (ZMod p)) x) := by
  rw [Circuit.code_mapOp, ← List.map_ofFn, ← List.map_ofFn,
    ← Circuit.evalOutputs_code c (arithInterpretation (ZMod p)) 0 x]
  simp only [modularOutputs, modularTrace_zmod, evalOutputs, List.map_map]
  congr 1
  funext o
  exact (ZMod.val_zero (n := p) ▸ List.getD_map (d := 0) _ ZMod.val)

/-- The code with constants replaced by their canonical residues has polynomial
length in its gate count and binary modulus width. All wire numbers are charged. -/
theorem length_enc_modular_code_le {p N M : ℕ} [NeZero p]
    (c : Circuit (arithSignature (ZMod p)) N M) {G : ℕ} (hG : c.size ≤ G) :
    let W := Nat.clog 2 (N + G + 1)
    let P := Nat.clog 2 p + 2
    (Circuit.encCode (ArithOp.encoding encNat) (c.mapOp (ArithOp.map ZMod.val)).code).length ≤
      2 * (G * (2 * (2 * P + 1 + 2 * (2 * W + 1)) + 1)) + 1 + M * (2 * W + 1) := by
  intro W P
  have hw (w : Wire N c.size) : (encNat w.toNat).length ≤ W :=
    length_encNat_le_of_lt_two_pow (w.toNat_lt.trans_le ((Nat.add_le_add_left hG N).trans
      ((Nat.le_succ _).trans (Nat.le_pow_clog Nat.one_lt_two _))))
  have hop (g : ArithOp ℕ × List ℕ) (hg : g ∈ (c.mapOp (ArithOp.map ZMod.val)).code.1) :
      (ArithOp.encoding encNat g.1).length ≤ P := by
    rw [Circuit.code_mapOp] at hg
    obtain ⟨⟨op, args⟩, -, rfl⟩ := List.mem_map.mp hg
    cases op with
    | add | mul =>
      change 2 ≤ Nat.clog 2 p + 2
      exact Nat.le_add_left _ _
    | const a =>
      change ((encNat a.val).length + 1) ≤ Nat.clog 2 p + 2
      have ha : (encNat a.val).length ≤ Nat.clog 2 p :=
        length_encNat_le_of_lt_two_pow ((ZMod.val_lt a).trans_le
          (Nat.le_pow_clog Nat.one_lt_two p))
      omega
  refine (length_encCode_le encNat (c.mapOp (ArithOp.map ZMod.val)) hop hw).trans ?_
  rw [Circuit.size_mapOp]
  gcongr

end Cslib.Circuits.Arithmetic
