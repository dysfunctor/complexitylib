/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Balanced
public import CslibFrontier.Computability.Circuit.Encoding.Basic
public import CslibFrontier.Computability.Circuit.Formula
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.InPlace
public import CslibFrontier.Foundations.Data.BitString.Block
import CslibFrontier.Computability.Circuit.Encoding.FamilyLookup
import CslibFrontier.Computability.Complexity.Problems.CircuitValue.Writer
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Cases
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.NatSize
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpaceLib
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Words
import CslibFrontier.Foundations.Data.List.Blocks
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.Space
import Mathlib.Data.List.GetD

/-!
# Compositional logspace-uniform circuit combinators

A typed circuit family `C : (a : α) → P a → Circuit σ (n a) (m a)` has a *linear-space code
specification* (`Circuit.LinearSpaceCodeOn P C enc encOp`) when its input count, output count, gate
count, indexed gate `C.code.1[i]?`, and indexed output wire `C.code.2.getD i 0` agree on `{a | P a}`
with functions computable in deterministic work space linear in the binary encoding lengths of the
parameter and wire/gate index. Total families use the abbreviation `Circuit.LinearSpaceCode`.

For bounded-arity signatures (`∀ op, σ.Arity op ≤ K`), `LinearSpaceCodeOn` composes directly over
the standard typed circuit constructors without leaving the typed `Circuit` representation:

* pure wirings (`wiring`, `id`), single gates (`oneGate`), and formulas
  (`formula_input`, `formula_gate`);
* parameter reindexing (`comp_param`, `mono`) and computable branching (`dite`);
* shared-input append (`append`), sequential composition (`comp`), prefix-indexed and uniform
  families (`appendFamily`, `pi_of_prefix`, `pi_uniform`);
* uniform-step sequential chains (`stepChain`) with gate-produced outputs (`Circuit.GateOutputs`),
  generalizing `CarryLookahead.scan` and repeated squaring; and
* exact half-split balanced trees (`Circuit.balanced`) with uniform leaf size and gate-output
  combiner, resolved in binary space by a single fixed-bound tail iteration
  (`ComputableInSpaceWithOutput.budget_iterate`).

Any single-output family `C : ∀ n, Circuit σ n 1` with `LinearSpaceCode C encNat encOp` and
polynomially bounded size is logspace-uniform (`LinearSpaceCode.computableInLogSpace`), emitting
`Circuit.encCircuit encOp 1 ⟨n, C n⟩` from `1^n` through `WriterSpec`.

## Main definitions

* `Cslib.Circuits.Circuit.appendFamily`: bundle `k` shared-input circuits of `m` outputs into one
  `k * m`-output circuit.
* `Cslib.Circuits.Circuit.stepChain`: sequential composition of `t` indexed endomorphism circuits.
* `Cslib.Circuits.Circuit.GateOutputs`: predicate stating that every output wire is produced by a
  gate (no direct input-to-output pass-through).
* `Cslib.Circuits.Circuit.LinearSpaceCodeOn`, `Cslib.Circuits.Circuit.LinearSpaceCode`:
  linear-workspace gate- and output-index specifications for typed circuit families.

## Main results

* `Cslib.Circuits.Circuit.block_eval_appendFamily`, `Cslib.Circuits.Circuit.size_appendFamily`,
  `Cslib.Circuits.Circuit.size_appendFamily_uniform`,
  `Cslib.Circuits.Circuit.depth_appendFamily_le`: semantics, size, and depth of `appendFamily`.
* `Cslib.Circuits.Circuit.eval_stepChain_zero`, `Cslib.Circuits.Circuit.eval_stepChain_succ`,
  `Cslib.Circuits.Circuit.size_stepChain`, `Cslib.Circuits.Circuit.depth_stepChain_le`:
  semantics, size, and depth of `stepChain`.
* `Cslib.Circuits.Circuit.LinearSpaceCodeOn.append`,
  `Cslib.Circuits.Circuit.LinearSpaceCodeOn.comp`,
  `Cslib.Circuits.Circuit.LinearSpaceCodeOn.appendFamily`,
  `Cslib.Circuits.Circuit.LinearSpaceCodeOn.pi_of_prefix`,
  `Cslib.Circuits.Circuit.LinearSpaceCodeOn.pi_uniform`,
  `Cslib.Circuits.Circuit.LinearSpaceCodeOn.stepChain`,
  `Cslib.Circuits.Circuit.LinearSpaceCodeOn.balanced`: compositional linear-space certificates.
* `Cslib.Circuits.Circuit.LinearSpaceCode.computableInLogSpace`,
  `Cslib.Circuits.Circuit.computableInLogSpace_encCircuit_of_chunks`,
  `Cslib.Circuits.Circuit.unaryOpSlotChunk`,
  `Cslib.Circuits.Circuit.unaryOpSlotChunk_inSpace`,
  `Cslib.Circuits.Circuit.flatten_unaryOpSlotChunk`,
  `Cslib.Circuits.Circuit.flatten_unaryOpSlotChunks`,
  `Cslib.Circuits.Circuit.computableInLogSpace_encCircuit_of_unaryOp_slots`: logspace uniformity
  bridges to `Circuit.encCircuit`.
-/

public section

namespace Cslib.Circuits

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpaceWithOutput
open Cslib.Complexity.CircuitValue

namespace Circuit

/-! ### Typed combinators: `appendFamily` and `stepChain` -/

section Combinators

variable {σ : Signature} {U : Type*}

/-- Bundle `k` shared-input circuits of `m` outputs each into a single `k * m`-output circuit. -/
def appendFamily {n m : ℕ} : {k : ℕ} → (Fin k → Circuit σ n m) → Circuit σ n (k * m)
  | 0, _ => wiring σ (fun i => Fin.elim0 (Fin.cast (Nat.zero_mul m) i))
  | k + 1, cs =>
    (wiring σ (Fin.cast (Nat.succ_mul k m))).comp
      ((appendFamily (fun j => cs j.castSucc)).append (cs (Fin.last k)))

/-- Block `j` of `appendFamily cs` evaluates to `(cs j).eval I x`. -/
theorem block_eval_appendFamily (I : Interpretation σ U) {n m k : ℕ}
    (cs : Fin k → Circuit σ n m) (x : Fin n → U) (j : Fin k) :
    BitString.block ((appendFamily cs).eval I x) j = (cs j).eval I x := by
  induction k with
  | zero => exact j.elim0
  | succ k ih =>
    funext i
    simp only [BitString.block_apply, appendFamily, eval_comp, eval_wiring, eval_append,
      Function.comp_apply]
    refine j.lastCases ?_ ?_
    · have hcast : Fin.cast (Nat.succ_mul k m) (finProdFinEquiv (Fin.last k, i)) =
          Fin.natAdd (k * m) i := Fin.ext (by simp [finProdFinEquiv]; ring)
      rw [hcast, Fin.append_right]
    · intro j'
      have hcast : Fin.cast (Nat.succ_mul k m) (finProdFinEquiv (j'.castSucc, i)) =
          Fin.castAdd m (finProdFinEquiv (j', i)) := Fin.ext (by simp [finProdFinEquiv])
      rw [hcast, Fin.append_left]
      exact congrFun (ih (fun t => cs t.castSucc) j') i

/-- The gate count of `appendFamily cs` is the sum of the component gate counts. -/
theorem size_appendFamily {n m k : ℕ} (cs : Fin k → Circuit σ n m) :
    (appendFamily cs).size = ∑ j : Fin k, (cs j).size := by
  induction k with
  | zero => simp [appendFamily]
  | succ k ih =>
    simp only [appendFamily, size_comp, size_wiring, size_append, add_zero,
      ih (fun j => cs j.castSucc), Fin.sum_univ_castSucc]

/-- When every component has size `s`, `appendFamily cs` has `k * s` gates. -/
theorem size_appendFamily_uniform {n m k s : ℕ} (cs : Fin k → Circuit σ n m)
    (hs : ∀ j, (cs j).size = s) : (appendFamily cs).size = k * s := by
  rw [size_appendFamily]
  simp [hs]

/-- The depth of `appendFamily cs` is bounded by any uniform bound on its components. -/
theorem depth_appendFamily_le {n m k D : ℕ} (cs : Fin k → Circuit σ n m)
    (hD : ∀ j, (cs j).depth ≤ D) : (appendFamily cs).depth ≤ D := by
  induction k with
  | zero => simp [appendFamily]
  | succ k ih =>
    have h1 := ih (fun j => cs j.castSucc) (fun j => hD j.castSucc)
    have h2 := hD (Fin.last k)
    refine (depth_comp_le _ _).trans ?_
    rw [depth_wiring, Nat.zero_add]
    exact (depth_append_le _ _).trans (max_le h1 h2)

private theorem code_appendFamily {n m k : ℕ} (cs : Fin k → Circuit σ n m) :
    (appendFamily cs).code = appendCodes n (List.ofFn fun j => (cs j).code) := by
  induction k with
  | zero =>
    simp only [appendFamily, code_wiring, List.ofFn_zero, appendCodes_nil, Prod.mk.injEq, true_and]
    exact List.eq_nil_of_length_eq_zero (by simp)
  | succ k ih =>
    have hw : (wiring σ (Fin.cast (Nat.succ_mul k m))).code = ([], List.range ((k + 1) * m)) := by
      simpa using code_wiring_eq_map (σ := σ) (f := Fin.cast (Nat.succ_mul k m))
        (g := _root_.id) fun _ => rfl
    rw [appendFamily, code_comp, hw,
      compCode_range_left n ((k + 1) * m) _ (by simp [Circuit.code, Nat.succ_mul]),
      code_append, ih (fun j => cs j.castSucc), List.ofFn_succ_last,
      appendCodes_append_singleton]

/-- Compose `t` indexed endomorphism circuits `step 0, …, step (t - 1)` in sequence. -/
@[expose] def stepChain {m : ℕ} (step : ℕ → Circuit σ m m) : ℕ → Circuit σ m m
  | 0 => wiring σ _root_.id
  | t + 1 => (step t).comp (stepChain step t)

/-- Base evaluation of `stepChain`. -/
@[simp] theorem eval_stepChain_zero (I : Interpretation σ U) {m : ℕ}
    (step : ℕ → Circuit σ m m) (x : Fin m → U) :
    (stepChain step 0).eval I x = x := by
  simp [stepChain]

/-- Inductive evaluation of `stepChain`. -/
@[simp] theorem eval_stepChain_succ (I : Interpretation σ U) {m : ℕ}
    (step : ℕ → Circuit σ m m) (t : ℕ) (x : Fin m → U) :
    (stepChain step (t + 1)).eval I x = (step t).eval I ((stepChain step t).eval I x) := by
  simp [stepChain]

/-- Exact size of `stepChain` when every stage `< t` has size `S`. -/
theorem size_stepChain {m t S : ℕ} (step : ℕ → Circuit σ m m)
    (hs : ∀ s < t, (step s).size = S) : (stepChain step t).size = t * S := by
  induction t with
  | zero => simp [stepChain]
  | succ t ih =>
    rw [stepChain, size_comp, ih (fun s h => hs s (Nat.lt_succ_of_lt h)),
      hs t (Nat.lt_succ_self t), Nat.succ_mul]

/-- Depth bound for `stepChain` when every stage `< t` has depth at most `D`. -/
theorem depth_stepChain_le {m t D : ℕ} (step : ℕ → Circuit σ m m)
    (hD : ∀ s < t, (step s).depth ≤ D) : (stepChain step t).depth ≤ t * D := by
  induction t with
  | zero => simp [stepChain]
  | succ t ih =>
    have h1 := ih (fun s h => hD s (Nat.lt_succ_of_lt h))
    have h2 := hD t (Nat.lt_succ_self t)
    exact (depth_comp_le _ _).trans (by rw [Nat.succ_mul]; omega)

/-- Every output wire of `c` is produced by a gate (no input-to-output pass-through). -/
@[expose] def GateOutputs {n m : ℕ} (c : Circuit σ n m) : Prop :=
  ∀ j : Fin m, n ≤ (c.outputs j).toNat

/-- In serialized form, `GateOutputs c` means every valid output wire index is at least `n`. -/
theorem GateOutputs.getD_ge {n m : ℕ} {c : Circuit σ n m} (h : c.GateOutputs) {i : ℕ}
    (hi : i < m) : n ≤ c.code.2.getD i 0 := by
  simpa [Circuit.code, List.getD_eq_getElem?_getD, hi] using h ⟨i, hi⟩

/-- `Circuit.oneGate` always has gate-produced output. -/
theorem GateOutputs.oneGate {n : ℕ} (op : σ.Op) (args : Fin (σ.Arity op) → Fin n) :
    (Circuit.oneGate op args).GateOutputs :=
  fun _ => by simp [Circuit.oneGate, Wire.toNat_gate]

/-- `Circuit.append` preserves `GateOutputs`. -/
theorem GateOutputs.append {n m p : ℕ} {c : Circuit σ n m} {d : Circuit σ n p}
    (hc : c.GateOutputs) (hd : d.GateOutputs) : (c.append d).GateOutputs := by
  intro j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · simpa [Circuit.append, Wire.toNat_castAdd] using hc i
  · have hi := hd i
    simp only [Circuit.append, Fin.append_right, Function.comp_apply, Program.appendedWire_toNat,
      Program.appendWireCode]
    split_ifs <;> omega

/-- `d.comp c` has `GateOutputs` whenever `d` does. -/
theorem GateOutputs.comp {n m p : ℕ} {d : Circuit σ m p} {c : Circuit σ n m}
    (hd : d.GateOutputs) : (d.comp c).GateOutputs := by
  intro j
  have hj := hd j
  simp only [Circuit.comp, Function.comp_apply, Program.appendedWire_toNat, Program.appendWireCode]
  split_ifs <;> omega

private theorem GateOutputs.wiring_comp {n m p : ℕ} (f : Fin p → Fin m) {c : Circuit σ n m}
    (hc : c.GateOutputs) : ((Circuit.wiring σ f).comp c).GateOutputs := fun j => by
  simpa [Circuit.comp, Circuit.wiring, Program.appendedWire_toNat, Program.appendWireCode] using
    hc (f j)

/-- A gate formula `(Formula.gate op args).toCircuit` always has `GateOutputs`. -/
theorem GateOutputs.formula_gate {n : ℕ} (op : σ.Op) (args : Fin (σ.Arity op) → Formula σ n) :
    (Formula.gate op args).toCircuit.GateOutputs :=
  GateOutputs.comp (GateOutputs.oneGate op _root_.id)

/-- `Circuit.pi` preserves `GateOutputs`. -/
theorem GateOutputs.pi {n k : ℕ} {cs : Fin k → Circuit σ n 1}
    (h : ∀ j, (cs j).GateOutputs) : (Circuit.pi cs).GateOutputs := by
  induction k with
  | zero => intro j; exact j.elim0
  | succ k ih => exact GateOutputs.append (ih (fun j => h j.castSucc)) (h (Fin.last k))

/-- `Circuit.appendFamily` preserves `GateOutputs`. -/
theorem GateOutputs.appendFamily {n m k : ℕ} {cs : Fin k → Circuit σ n m}
    (h : ∀ j, (cs j).GateOutputs) : (Circuit.appendFamily cs).GateOutputs := by
  induction k with
  | zero => intro j; exact Fin.elim0 (Fin.cast (Nat.zero_mul m) j)
  | succ k ih =>
    exact GateOutputs.wiring_comp _
      (GateOutputs.append (ih (fun j => h j.castSucc)) (h (Fin.last k)))

end Combinators

/-! ### Bounded-arity wire mapping and code lookup lemmas -/

section Helpers

private theorem length_code_snd {σ : Signature} {n m : ℕ} (c : Circuit σ n m) :
    c.code.2.length = m := by
  simp [Circuit.code]

private theorem budget_ite_lt {α β : Type} {enc : α ↪ List Bool} {encB : β ↪ List Bool}
    {Bs : α → ℕ} {a b : α → ℕ} {t e : α → β}
    (ha : ComputableInSpaceWithOutput a enc encNat Bs)
      (hb : ComputableInSpaceWithOutput b enc encNat Bs)
    (ht : ComputableInSpaceWithOutput t enc encB Bs)
      (he : ComputableInSpaceWithOutput e enc encB Bs) :
    ComputableInSpaceWithOutput (fun x => if a x < b x then t x else e x) enc encB Bs :=
  (budget_ite (budget_natLt ha hb) ht he).of_enc_eq fun _ => by simp only [decide_eq_true_eq]

private theorem budget_ite_eq_zero {α β : Type} {enc : α ↪ List Bool} {encB : β ↪ List Bool}
    {Bs : α → ℕ} {a : α → ℕ} {t e : α → β}
    (ha : ComputableInSpaceWithOutput a enc encNat Bs)
    (ht : ComputableInSpaceWithOutput t enc encB Bs)
      (he : ComputableInSpaceWithOutput e enc encB Bs) :
    ComputableInSpaceWithOutput (fun x => if a x = 0 then t x else e x) enc encB Bs :=
  (budget_ite (budget_natIsZero ha) ht he).of_enc_eq fun _ => by simp only [decide_eq_true_eq]

private theorem shiftCodeWire_inSpace :
    ComputableInSpaceWithOutput (fun q : (ℕ × ℕ) × ℕ => shiftCodeWire q.1.1 q.1.2 q.2)
      (encProd (encProd encNat encNat) encNat) encNat
      (fun q => (encProd (encProd encNat encNat) encNat q).length) := by
  space [shiftCodeWire]

/-- Unroll `List.map f l` up to `K` entries in linear workspace without an arity-sized loop. -/
def mapTake (K : ℕ) (f : ℕ → ℕ) (l : List ℕ) : List ℕ :=
  match K with
  | 0 => []
  | K + 1 => if l.isEmpty then [] else f (l.headD 0) :: mapTake K f l.tail

/-- When `l.length ≤ K`, `mapTake K f l` agrees with `l.map f`. -/
theorem mapTake_eq_map {K : ℕ} (f : ℕ → ℕ) {l : List ℕ} (hl : l.length ≤ K) :
    mapTake K f l = l.map f := by
  induction K generalizing l with
  | zero =>
    cases l with
    | nil => rfl
    | cons _ _ => simp at hl
  | succ K ih =>
    cases l with
    | nil => rfl
    | cons x xs =>
      simp only [mapTake, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
        List.headD_cons, List.tail_cons, List.map_cons]
      exact congrArg (f x :: ·) (ih (by simp at hl; omega))

/-- Unrolled `mapTake K` preserves `ComputableInSpaceWithOutput` under any budget-preserving
elementwise
map. -/
theorem budget_mapTake (K : ℕ) {α : Type} {enc : α ↪ List Bool}
    {Bs : α → ℕ} {f : α → ℕ → ℕ} {l : α → List ℕ}
    (hf : ∀ {w : α → ℕ}, ComputableInSpaceWithOutput w enc encNat Bs →
      ComputableInSpaceWithOutput (fun a => f a (w a)) enc encNat Bs)
    (hl : ComputableInSpaceWithOutput l enc (encList encNat) Bs) :
    ComputableInSpaceWithOutput (fun a => mapTake K (f a) (l a)) enc (encList encNat) Bs := by
  induction K generalizing l with
  | zero => exact budget_const []
  | succ K ih =>
    exact budget_ite (budget_isEmpty hl) (budget_const [])
      (budget_cons (hf (budget_headD 0 hl)) (ih (budget_tail hl)))

private theorem budget_mapGate {α β Op : Type} {enc : α ↪ List Bool}
    {encB : β ↪ List Bool} {encOp : Op ↪ List Bool} {Bs : α → ℕ} (K : ℕ)
    {f : β → ℕ → ℕ} {par : α → β} {g : α → Option (Op × List ℕ)}
    (hf : ComputableInSpaceWithOutput (fun p : β × ℕ => f p.1 p.2) (encProd encB encNat) encNat
      fun p => (encProd encB encNat p).length)
    (hpar : ComputableInSpaceWithOutput par enc encB Bs)
    (hg : ComputableInSpaceWithOutput g enc (encSilentOption (encGate encOp)) Bs) :
    ComputableInSpaceWithOutput
      (fun a => (g a).map fun gate => (gate.1, mapTake K (f (par a)) gate.2))
      enc (encSilentOption (encGate encOp)) Bs := by
  have hbranch : ComputableInSpaceWithOutput
      (fun q : β × (Op × List ℕ) => some (q.2.1, mapTake K (f q.1) q.2.2))
      (encProd encB (encGate encOp)) (encSilentOption (encGate encOp))
      (fun q => (encProd encB (encGate encOp) q).length) := by
    have hq1 : ComputableInSpaceWithOutput (fun q : β × (Op × List ℕ) => q.1)
        (encProd encB (encGate encOp)) encB
        (fun q => (encProd encB (encGate encOp) q).length) := fst _ _
    have hq2 : ComputableInSpaceWithOutput (fun q : β × (Op × List ℕ) => q.2)
        (encProd encB (encGate encOp)) (encGate encOp)
        (fun q => (encProd encB (encGate encOp) q).length) := snd _ _
    exact budget_optionSome
      (budget_prod (fst' hq2)
        (budget_mapTake K (fun hw => budget_comp_linear hf (budget_prod hq1 hw)) (snd' hq2)))
  have helim := optionElimSnd (encP := encB) (encA := encGate encOp)
    (encE := encSilentOption (encGate encOp)) (budget_const none) hbranch
  refine (budget_comp_linear helim (budget_prod hpar hg)).of_enc_eq fun a => ?_
  cases g a <;> rfl

/-- Over a signature with arity bounded by `K`, every serialized gate of `c` has at most `K`
input wires. -/
theorem gate_arity_le {σ : Signature} {n m K : ℕ}
    (hArity : ∀ op : σ.Op, σ.Arity op ≤ K) (c : Circuit σ n m) {i : ℕ}
    {g : σ.Op × List ℕ} (hg : c.code.1[i]? = some g) : g.2.length ≤ K := by
  have hmem : g ∈ c.code.1 := List.mem_of_getElem? hg
  rw [Circuit.code, Program.code_eq_ofFn_lines] at hmem
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hmem
  simpa using hArity (c.program.lines j).op

private theorem map_mapTake_gate {σ : Signature} {n m K : ℕ}
    (hArity : ∀ op : σ.Op, σ.Arity op ≤ K) (c : Circuit σ n m) (f : ℕ → ℕ) (i : ℕ) :
    (c.code.1[i]?.map fun g => (g.1, mapTake K f g.2)) =
      c.code.1[i]?.map fun g => (g.1, g.2.map f) := by
  rcases h : c.code.1[i]? with _ | g
  · rfl
  · simp [mapTake_eq_map _ (gate_arity_le hArity c h)]

private theorem shiftCodeWire_shiftCodeWire (n a b w : ℕ) :
    shiftCodeWire n a (shiftCodeWire n b w) = shiftCodeWire n (a + b) w := by
  simp only [shiftCodeWire]; split_ifs <;> omega

private theorem getD_appendCodes_snd {Op : Type*} (n m : ℕ)
    {codes : List (List (Op × List ℕ) × List ℕ)} {pref : ℕ → ℕ}
    (hg : IsCodePrefix codes Prod.fst pref)
    (hout : ∀ c ∈ codes, c.2.length = m) (i : ℕ) :
    (appendCodes n codes).2.getD i 0 =
      if h : 0 < m ∧ i / m < codes.length then
        shiftCodeWire n (pref (i / m)) (codes[i / m].2.getD (i % m) 0)
      else 0 := by
  have hp : IsCodePrefix codes Prod.snd (fun j => j * m) := by
    refine ⟨Nat.zero_mul _, fun j hj => ?_⟩
    rw [Nat.succ_mul, hout _ (List.getElem_mem hj)]
  obtain ⟨he, ho⟩ := getElem?_appendCodes_snd n hg hp i
  rw [List.getD_eq_getElem?_getD]
  split_ifs with h
  · have hmod : i % m < codes[i / m].2.length := by
      rw [hout _ (List.getElem_mem h.2)]
      exact Nat.mod_lt i h.1
    rw [he _ h.2 (Nat.div_mul_le_self i m) (by rw [Nat.succ_mul]; exact Nat.lt_div_mul_add h.1),
      ← Nat.mod_eq_sub_div_mul, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hmod]
    rfl
  · have hle : codes.length * m ≤ i := by
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp
      · exact le_of_not_gt fun hi => h ⟨hm, (Nat.div_lt_iff_lt_mul hm).mpr hi⟩
    rw [ho hle]
    rfl

end Helpers

/-! ### `LinearSpaceCodeOn` and compositional rules -/

/-- A circuit family `C : (a : α) → P a → Circuit σ (n a) (m a)` has a *linear-space code
specification on `P`* when its input/output widths and total linear-space gate/output/size
functions agree with `C a h` on every `a` satisfying `P a`. -/
structure LinearSpaceCodeOn {σ : Signature} {α : Type} (P : α → Prop)
    {n m : α → ℕ} (C : (a : α) → P a → Circuit σ (n a) (m a))
    (enc : α ↪ List Bool) (encOp : σ.Op ↪ List Bool) : Prop where
  /-- Input wire count computable in linear space. -/
  input_inSpace : ComputableInSpaceWithOutput n enc encNat fun a => (enc a).length
  /-- Output wire count computable in linear space. -/
  outputCount_inSpace : ComputableInSpaceWithOutput m enc encNat fun a => (enc a).length
  /-- Gate count agreeing with `(C a h).size` on `P`. -/
  size_inSpace : ∃ s : α → ℕ,
    ComputableInSpaceWithOutput s enc encNat (fun a => (enc a).length) ∧
    ∀ a (h : P a), s a = (C a h).size
  /-- Indexed gate lookup agreeing with `(C a h).code.1[i]?` on `P`. -/
  gate_inSpace : ∃ g : α × ℕ → Option (σ.Op × List ℕ),
    ComputableInSpaceWithOutput g (encProd enc encNat) (encSilentOption (encGate encOp))
      (fun p => (encProd enc encNat p).length) ∧
    ∀ a (h : P a) i, g (a, i) = (C a h).code.1[i]?
  /-- Indexed output wire lookup agreeing with `(C a h).code.2.getD i 0` on `P`. -/
  out_inSpace : ∃ o : α × ℕ → ℕ,
    ComputableInSpaceWithOutput o (encProd enc encNat) encNat
      (fun p => (encProd enc encNat p).length) ∧
    ∀ a (h : P a) i, o (a, i) = (C a h).code.2.getD i 0

/-- Linear-space code specification for a total circuit family
`C : (a : α) → Circuit σ (n a) (m a)`. -/
abbrev LinearSpaceCode {σ : Signature} {α : Type}
    {n m : α → ℕ} (C : (a : α) → Circuit σ (n a) (m a))
    (enc : α ↪ List Bool) (encOp : σ.Op ↪ List Bool) : Prop :=
  LinearSpaceCodeOn (fun _ => True) (fun a _ => C a) enc encOp

namespace LinearSpaceCodeOn

variable {σ : Signature} {α β : Type} {enc : α ↪ List Bool} {encB : β ↪ List Bool}
  {encOp : σ.Op ↪ List Bool}

/-- Transfer `LinearSpaceCodeOn` across circuits with equal serialized codes on `P`. -/
theorem of_code_eq {P : α → Prop} {n m : α → ℕ}
    {C₁ C₂ : (a : α) → P a → Circuit σ (n a) (m a)}
    (hC : LinearSpaceCodeOn P C₁ enc encOp)
    (heq : ∀ a (h : P a), (C₁ a h).code = (C₂ a h).code) :
    LinearSpaceCodeOn P C₂ enc encOp := by
  obtain ⟨hn, hm, ⟨s, hs, hseq⟩, ⟨g, hg, hgeq⟩, ⟨o, ho, hoeq⟩⟩ := hC
  refine ⟨hn, hm, ⟨s, hs, fun a h => ?_⟩, ⟨g, hg, fun a h i => ?_⟩, ⟨o, ho, fun a h i => ?_⟩⟩
  · rw [hseq a h, ← length_code_fst, heq a h, length_code_fst]
  · rw [hgeq a h i, heq a h]
  · rw [hoeq a h i, heq a h]

/-- Reindex a `LinearSpaceCodeOn` family along a linear-space map `f : α → β`. -/
theorem comp_param {P : α → Prop} {Q : β → Prop} {n m : β → ℕ}
    {C : (b : β) → Q b → Circuit σ (n b) (m b)}
    (hC : LinearSpaceCodeOn Q C encB encOp)
    {f : α → β} (hf : ComputableInSpaceWithOutput f enc encB fun a => (enc a).length)
    (hPQ : ∀ a, P a → Q (f a)) :
    LinearSpaceCodeOn P (fun a h => C (f a) (hPQ a h)) enc encOp := by
  obtain ⟨hn, hm, ⟨s, hs, hseq⟩, ⟨g, hg, hgeq⟩, ⟨o, ho, hoeq⟩⟩ := hC
  have hpair : ComputableInSpaceWithOutput (fun p : α × ℕ => (f p.1, p.2))
      (encProd enc encNat) (encProd encB encNat) (fun p => (encProd enc encNat p).length) :=
    budget_prod (budget_comp_linear hf (fst _ _)) (snd _ _)
  exact ⟨budget_comp_linear hn hf, budget_comp_linear hm hf,
    ⟨fun a => s (f a), budget_comp_linear hs hf, fun a h => hseq (f a) (hPQ a h)⟩,
    ⟨fun p => g (f p.1, p.2), budget_comp_linear hg hpair, fun a h i => hgeq (f a) (hPQ a h) i⟩,
    ⟨fun p => o (f p.1, p.2), budget_comp_linear ho hpair, fun a h i => hoeq (f a) (hPQ a h) i⟩⟩

/-- Restrict the domain predicate `P` to a stronger predicate `P'`. -/
theorem mono {P P' : α → Prop} {n m : α → ℕ}
    {C : (a : α) → P a → Circuit σ (n a) (m a)}
    (hC : LinearSpaceCodeOn P C enc encOp) (hP : ∀ a, P' a → P a) :
    LinearSpaceCodeOn P' (fun a h => C a (hP a h)) enc encOp :=
  hC.comp_param (of_inO ComputableInDegree.id'.inO_one) hP

/-- Pure wire relabeling `Circuit.wiring σ (sel a h)` with a linear-space wire selector. -/
theorem wiring {P : α → Prop} {n m : α → ℕ}
    (sel : (a : α) → P a → Fin (m a) → Fin (n a))
    (hn : ComputableInSpaceWithOutput n enc encNat fun a => (enc a).length)
    (hm : ComputableInSpaceWithOutput m enc encNat fun a => (enc a).length)
    (f : α × ℕ → ℕ)
    (hf : ComputableInSpaceWithOutput f (encProd enc encNat) encNat
      fun p => (encProd enc encNat p).length)
    (hfeq : ∀ a (h : P a) (i : Fin (m a)), f (a, i.val) = (sel a h i).val) :
    LinearSpaceCodeOn P (fun a h => Circuit.wiring σ (sel a h)) enc encOp := by
  refine ⟨hn, hm, ⟨fun _ => 0, budget_const 0, fun _ _ => rfl⟩,
    ⟨fun _ => none, budget_const none, fun _ _ _ => by simp [code_wiring]⟩,
    ⟨fun p => if p.2 < m p.1 then f p else 0,
      budget_ite_lt (snd _ _) (budget_comp_linear hm (fst _ _)) hf (budget_const 0),
      fun a h i => ?_⟩⟩
  simp only [code_wiring, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  split_ifs with hi
  · simpa using hfeq a h ⟨i, hi⟩
  · rfl

/-- The identity circuit `Circuit.id σ (n a)` has a linear-space code specification. -/
theorem id {P : α → Prop} {n : α → ℕ}
    (hn : ComputableInSpaceWithOutput n enc encNat fun a => (enc a).length) :
    LinearSpaceCodeOn P (fun a _ => Circuit.id σ (n a)) enc encOp :=
  wiring (fun _ _ => _root_.id) hn hn (fun p => p.2) (snd _ _) (fun _ _ _ => rfl)

/-- A single-gate circuit `Circuit.oneGate op (args a h)` with a fixed operation `op`. -/
theorem oneGate {P : α → Prop} {n : α → ℕ} (op : σ.Op)
    (args : (a : α) → P a → Fin (σ.Arity op) → Fin (n a))
    (hn : ComputableInSpaceWithOutput n enc encNat fun a => (enc a).length)
    (f : Fin (σ.Arity op) → α → ℕ)
    (hf : ∀ j, ComputableInSpaceWithOutput (f j) enc encNat fun a => (enc a).length)
    (hfeq : ∀ a (h : P a) j, f j a = (args a h j).val) :
    LinearSpaceCodeOn P (fun a h => Circuit.oneGate op (args a h)) enc encOp := by
  have hlist : ∀ (k : ℕ) (g : Fin k → α → ℕ),
      (∀ j, ComputableInSpaceWithOutput (g j) enc encNat fun a => (enc a).length) →
      ComputableInSpaceWithOutput (fun a => List.ofFn fun j => g j a) enc (encList encNat)
        (fun a => (enc a).length) := fun k => by
    induction k with
    | zero => intro _ _; exact budget_const []
    | succ k ih =>
      intro g hg
      exact (budget_cons (hg 0) (ih (fun j => g j.succ) (fun j => hg j.succ))).of_enc_eq fun a =>
        by rw [List.ofFn_succ]
  have hargs := hlist (σ.Arity op) f hf
  have harg1 := budget_comp_linear hargs (fst enc encNat)
  have hgate : ComputableInSpaceWithOutput
      (fun p : α × ℕ => if p.2 = 0 then some (op, List.ofFn fun j => f j p.1) else none)
      (encProd enc encNat) (encSilentOption (encGate encOp))
      (fun p => (encProd enc encNat p).length) :=
    budget_ite_eq_zero (snd _ _)
      (budget_optionSome (budget_prod (budget_const (encB := encOp) op) harg1))
      (budget_const none)
  refine ⟨hn, budget_const 1, ⟨fun _ => 1, budget_const 1, fun _ _ => rfl⟩,
    ⟨_, hgate, fun a h i => by rw [code_oneGate]; rcases i with _ | i <;> simp [hfeq a h]⟩,
    ⟨fun p => if p.2 = 0 then n p.1 else 0,
      budget_ite_eq_zero (snd _ _) (budget_comp_linear hn (fst _ _)) (budget_const 0),
      fun a h i => by rw [code_oneGate]; rcases i with _ | i <;> simp⟩⟩

/-- Computable dependent conditional `dite` of two `LinearSpaceCodeOn` families. -/
theorem dite {P : α → Prop} {n m : α → ℕ} {cond : α → Bool}
    (hcond : ComputableInSpaceWithOutput cond enc encBool fun a => (enc a).length)
    {c₁ : (a : α) → P a ∧ cond a = true → Circuit σ (n a) (m a)}
    {c₂ : (a : α) → P a ∧ cond a = false → Circuit σ (n a) (m a)}
    (h₁ : LinearSpaceCodeOn (fun a => P a ∧ cond a = true) c₁ enc encOp)
    (h₂ : LinearSpaceCodeOn (fun a => P a ∧ cond a = false) c₂ enc encOp) :
    LinearSpaceCodeOn P
      (fun a h => if hc : cond a = true then c₁ a ⟨h, hc⟩
        else c₂ a ⟨h, Bool.eq_false_iff.mpr hc⟩)
      enc encOp := by
  obtain ⟨hn, hm, ⟨s₁, hs₁, hs₁eq⟩, ⟨g₁, hg₁, hg₁eq⟩, ⟨o₁, ho₁, ho₁eq⟩⟩ := h₁
  obtain ⟨_, _, ⟨s₂, hs₂, hs₂eq⟩, ⟨g₂, hg₂, hg₂eq⟩, ⟨o₂, ho₂, ho₂eq⟩⟩ := h₂
  have hc1 := budget_comp_linear hcond (fst enc encNat)
  refine ⟨hn, hm,
    ⟨fun a => if cond a then s₁ a else s₂ a, budget_ite hcond hs₁ hs₂, fun a h => by
      by_cases hc : cond a = true <;> simp only [hc]
      · exact hs₁eq a ⟨h, hc⟩
      · exact hs₂eq a ⟨h, Bool.eq_false_iff.mpr hc⟩⟩,
    ⟨fun p => if cond p.1 then g₁ p else g₂ p, budget_ite hc1 hg₁ hg₂, fun a h i => by
      by_cases hc : cond a = true <;> simp only [hc]
      · exact hg₁eq a ⟨h, hc⟩ i
      · exact hg₂eq a ⟨h, Bool.eq_false_iff.mpr hc⟩ i⟩,
    ⟨fun p => if cond p.1 then o₁ p else o₂ p, budget_ite hc1 ho₁ ho₂, fun a h i => by
      by_cases hc : cond a = true <;> simp only [hc]
      · exact ho₁eq a ⟨h, hc⟩ i
      · exact ho₂eq a ⟨h, Bool.eq_false_iff.mpr hc⟩ i⟩⟩

/-- Shared-input `Circuit.append` preserves `LinearSpaceCodeOn` over bounded-arity signatures. -/
theorem append {K : ℕ} (hArity : ∀ op : σ.Op, σ.Arity op ≤ K)
    {P : α → Prop} {n m p : α → ℕ}
    {c : (a : α) → P a → Circuit σ (n a) (m a)}
    {d : (a : α) → P a → Circuit σ (n a) (p a)}
    (hc : LinearSpaceCodeOn P c enc encOp)
    (hd : LinearSpaceCodeOn P d enc encOp) :
    LinearSpaceCodeOn P (fun a h => (c a h).append (d a h)) enc encOp := by
  obtain ⟨hn, hm, ⟨sc, hsc, hsceq⟩, ⟨gc, hgc, hgceq⟩, ⟨oc, hoc, hoceq⟩⟩ := hc
  obtain ⟨_, hp, ⟨sd, hsd, hsdeq⟩, ⟨gd, hgd, hgdeq⟩, ⟨od, hod, hodeq⟩⟩ := hd
  have hn1 := budget_comp_linear hn (fst enc encNat)
  have hm1 := budget_comp_linear hm (fst enc encNat)
  have hp1 := budget_comp_linear hp (fst enc encNat)
  have hsc1 := budget_comp_linear hsc (fst enc encNat)
  have hgate := budget_ite_lt (snd _ _) hsc1 hgc
    (budget_mapGate K (par := fun q : α × ℕ => (n q.1, sc q.1))
      (f := fun q w => shiftCodeWire q.1 q.2 w) shiftCodeWire_inSpace (budget_prod hn1 hsc1)
      (budget_comp_linear hgd (budget_prod (fst _ _) (budget_natSub (snd _ _) hsc1))))
  have hout := budget_ite_lt (snd _ _) hm1 hoc
    (budget_ite_lt (snd _ _) (budget_natAdd hm1 hp1)
      (budget_comp_linear shiftCodeWire_inSpace (budget_prod (budget_prod hn1 hsc1)
        (budget_comp_linear hod (budget_prod (fst _ _) (budget_natSub (snd _ _) hm1)))))
      (budget_const 0))
  refine ⟨hn, budget_natAdd hm hp,
    ⟨fun a => sc a + sd a, budget_natAdd hsc hsd, fun a h => by simp [hsceq a h, hsdeq a h]⟩,
    ⟨_, hgate, fun a h i => ?_⟩, ⟨_, hout, fun a h i => ?_⟩⟩
  · rw [code_append, appendCode, hsceq a h, length_code_fst]
    by_cases hi : i < (c a h).size
    · simp only [hi, ↓reduceIte, hgceq a h i]; rw [List.getElem?_append_left (by simpa using hi)]
    · simp only [hi, ↓reduceIte, hgdeq a h (i - (c a h).size)]
      rw [List.getElem?_append_right (by simpa using Nat.le_of_not_lt hi), length_code_fst,
        List.getElem?_map, map_mapTake_gate hArity]
  · rw [code_append, appendCode, hsceq a h, length_code_fst]
    simp only [List.getD_eq_getElem?_getD]
    by_cases hi : i < m a
    · simp only [hi, ↓reduceIte, hoceq a h i, List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_left (by rw [length_code_snd]; exact hi)]
    · by_cases hi2 : i < m a + p a
      · simp only [hi, hi2, ↓reduceIte, hodeq a h (i - m a), List.getD_eq_getElem?_getD]
        rw [List.getElem?_append_right (by rw [length_code_snd]; omega), length_code_snd,
          List.getElem?_map, List.getElem?_eq_getElem (by rw [length_code_snd]; omega)]; simp
      · simp only [hi, hi2, ↓reduceIte]
        rw [List.getElem?_eq_none (by simp [length_code_snd]; omega)]; rfl

/-- Sequential composition `Circuit.comp` preserves `LinearSpaceCodeOn` over bounded-arity
signatures. -/
theorem comp {K : ℕ} (hArity : ∀ op : σ.Op, σ.Arity op ≤ K)
    {P : α → Prop} {n m p : α → ℕ}
    {d : (a : α) → P a → Circuit σ (m a) (p a)}
    {c : (a : α) → P a → Circuit σ (n a) (m a)}
    (hd : LinearSpaceCodeOn P d enc encOp)
    (hc : LinearSpaceCodeOn P c enc encOp) :
    LinearSpaceCodeOn P (fun a h => (d a h).comp (c a h)) enc encOp := by
  obtain ⟨hn, hm, ⟨sc, hsc, hsceq⟩, ⟨gc, hgc, hgceq⟩, ⟨oc, hoc, hoceq⟩⟩ := hc
  obtain ⟨_, hp, ⟨sd, hsd, hsdeq⟩, ⟨gd, hgd, hgdeq⟩, ⟨od, hod, hodeq⟩⟩ := hd
  have hsc1 := budget_comp_linear hsc (fst enc encNat)
  let wireFn (q : α × ℕ) : ℕ :=
    if q.2 < m q.1 then oc q else n q.1 + sc q.1 + (q.2 - m q.1)
  have hwire : ComputableInSpaceWithOutput wireFn (encProd enc encNat) encNat
      (fun q => (encProd enc encNat q).length) := by space [wireFn]
  have hwire_eq (a : α) (h : P a) (w : ℕ) :
      wireFn (a, w) = compCodeWire (n a) (c a h).code w := by
    simp only [wireFn, compCodeWire, length_code_snd, length_code_fst, hoceq a h w, hsceq a h]
  have hgate := budget_ite_lt (snd _ _) hsc1 hgc
    (budget_mapGate K (par := fun q : α × ℕ => q.1) (f := fun a w => wireFn (a, w)) hwire (fst _ _)
      (budget_comp_linear hgd (budget_prod (fst _ _) (budget_natSub (snd _ _) hsc1))))
  have hout := budget_ite_lt (snd _ _) (budget_comp_linear hp (fst _ _))
    (budget_comp_linear hwire (budget_prod (fst _ _) hod)) (budget_const 0)
  refine ⟨hn, hp,
    ⟨fun a => sc a + sd a, budget_natAdd hsc hsd, fun a h => by simp [hsceq a h, hsdeq a h]⟩,
    ⟨_, hgate, fun a h i => ?_⟩, ⟨_, hout, fun a h i => ?_⟩⟩
  · rw [code_comp, compCode, hsceq a h]
    by_cases hi : i < (c a h).size
    · simp only [hi, ↓reduceIte, hgceq a h i]; rw [List.getElem?_append_left (by simpa using hi)]
    · simp only [hi, ↓reduceIte, hgdeq a h (i - (c a h).size)]
      rw [List.getElem?_append_right (by simpa using Nat.le_of_not_lt hi), length_code_fst,
        List.getElem?_map, map_mapTake_gate hArity]
      simp [hwire_eq a h]
  · rw [code_comp, compCode]; simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    by_cases hi : i < p a
    · simp only [hi, ↓reduceIte, hwire_eq a h, hodeq a h i, List.getD_eq_getElem?_getD]
      rw [List.getElem?_eq_getElem (by rw [length_code_snd]; exact hi)]; rfl
    · simp only [hi, ↓reduceIte]; rw [List.getElem?_eq_none (by rw [length_code_snd]; omega)]; rfl

private theorem comp_pair_zero {α β : Type} {enc : α ↪ List Bool} {encB : β ↪ List Bool}
    {f : α × ℕ → β}
    (hf : ComputableInSpaceWithOutput f (encProd enc encNat) encB fun p =>
      (encProd enc encNat p).length) :
    ComputableInSpaceWithOutput (fun a => f (a, 0)) enc encB fun a => (enc a).length :=
  budget_comp_linear hf (budget_prod (of_inO ComputableInDegree.id'.inO_one) (budget_const 0))

private theorem appendFamily_of_prefix {K : ℕ} (hArity : ∀ op : σ.Op, σ.Arity op ≤ K)
    {P : α → Prop} {k n m : α → ℕ}
    (hk : ComputableInSpaceWithOutput k enc encNat fun a => (enc a).length)
    {cs : (a : α) → P a → Fin (k a) → Circuit σ (n a) (m a)}
    (hcs : LinearSpaceCodeOn (fun p : α × ℕ => P p.1 ∧ p.2 < k p.1)
      (fun p h => cs p.1 h.1 ⟨p.2, h.2⟩) (encProd enc encNat) encOp)
    (pref locate : α × ℕ → ℕ)
    (hpref : ComputableInSpaceWithOutput pref (encProd enc encNat) encNat
      fun p => (encProd enc encNat p).length)
    (hloc : ComputableInSpaceWithOutput locate (encProd enc encNat) encNat
      fun p => (encProd enc encNat p).length)
    (hpref0 : ∀ a, P a → pref (a, 0) = 0)
    (hpref_step : ∀ a (h : P a) j (hj : j < k a),
      pref (a, j + 1) = pref (a, j) + (cs a h ⟨j, hj⟩).size)
    (hloc_spec : ∀ a, P a → ∀ i, i < pref (a, k a) →
      locate (a, i) < k a ∧ pref (a, locate (a, i)) ≤ i ∧ i < pref (a, locate (a, i) + 1)) :
    LinearSpaceCodeOn P (fun a h => Circuit.appendFamily (cs a h)) enc encOp := by
  obtain ⟨hn', hm', _, ⟨gc, hgc, hgceq⟩, ⟨oc, hoc, hoceq⟩⟩ := hcs
  have hn : ComputableInSpaceWithOutput n enc encNat fun a => (enc a).length := comp_pair_zero hn'
  have hm : ComputableInSpaceWithOutput m enc encNat fun a => (enc a).length := comp_pair_zero hm'
  have hn1 := budget_comp_linear hn (fst enc encNat)
  have htot := budget_comp_linear hpref (budget_prod (of_inO ComputableInDegree.id'.inO_one) hk)
  have hpref_loc := budget_comp_linear hpref (budget_prod (fst _ _) hloc)
  have hgate := budget_ite_lt (snd _ _) (budget_comp_linear htot (fst _ _))
    (budget_mapGate K (par := fun q : α × ℕ => (n q.1, pref (q.1, locate q)))
      (f := fun p w => shiftCodeWire p.1 p.2 w) shiftCodeWire_inSpace
      (budget_prod hn1 hpref_loc)
      (budget_comp_linear hgc
        (budget_prod (budget_prod (fst _ _) hloc) (budget_natSub (snd _ _) hpref_loc))))
    (budget_const none)
  have hout : ComputableInSpaceWithOutput
      (fun q : α × ℕ => if 0 < m q.1 ∧ q.2 / m q.1 < k q.1 then
        shiftCodeWire (n q.1) (pref (q.1, q.2 / m q.1)) (oc ((q.1, q.2 / m q.1), q.2 % m q.1))
        else 0)
      (encProd enc encNat) encNat (fun q => (encProd enc encNat q).length) := by
    space [shiftCodeWire]
  have hgate_pref (a : α) (h : P a) :
      IsCodePrefix (List.ofFn fun j => (cs a h j).code) Prod.fst (fun j => pref (a, j)) := by
    refine ⟨hpref0 a h, fun j hj => ?_⟩
    simp only [List.length_ofFn] at hj
    simpa [hj] using hpref_step a h j hj
  refine ⟨hn, budget_natMul hk hm,
    ⟨fun a => pref (a, k a), htot, fun a h => by
      rw [← length_code_fst, code_appendFamily,
        length_appendCodes_eq_pref (n a) (hgate_pref a h),
        List.length_ofFn]⟩,
    ⟨_, hgate, fun a h i => ?_⟩, ⟨_, hout, fun a h i => ?_⟩⟩
  · have hcodes := getElem?_appendCodes_fst (n a) (hgate_pref a h) i
    rw [code_appendFamily]
    by_cases hi : i < pref (a, k a)
    · obtain ⟨hj, hlo, hhi⟩ := hloc_spec a h i hi
      simp only [hi, ↓reduceIte]
      rw [hcodes.1 (locate (a, i)) (by simpa using hj) hlo hhi, List.getElem_ofFn,
        hgceq (a, locate (a, i)) ⟨h, hj⟩ (i - pref (a, locate (a, i))), map_mapTake_gate hArity]
    · simp only [hi, ↓reduceIte]; exact (hcodes.2 (by simpa using Nat.le_of_not_lt hi)).symm
  · rw [code_appendFamily, getD_appendCodes_snd (n a) (m a) (hgate_pref a h)
      (fun c hc => by obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hc; exact length_code_snd _) i]
    simp only [List.length_ofFn]
    split_ifs with hc
    · simp only [List.getElem_ofFn, hoceq (a, i / m a) ⟨h, hc.2⟩ (i % m a)]
    · rfl

/-- Shared-input `Circuit.appendFamily` with uniform component gate counts. -/
theorem appendFamily {K : ℕ} (hArity : ∀ op : σ.Op, σ.Arity op ≤ K)
    {P : α → Prop} {k n m : α → ℕ}
    (hk : ComputableInSpaceWithOutput k enc encNat fun a => (enc a).length)
    {cs : (a : α) → P a → Fin (k a) → Circuit σ (n a) (m a)}
    (hcs : LinearSpaceCodeOn (fun p : α × ℕ => P p.1 ∧ p.2 < k p.1)
      (fun p h => cs p.1 h.1 ⟨p.2, h.2⟩) (encProd enc encNat) encOp)
    (hsize : ∀ a (h : P a) (j₁ j₂ : Fin (k a)), (cs a h j₁).size = (cs a h j₂).size) :
    LinearSpaceCodeOn P (fun a h => Circuit.appendFamily (cs a h)) enc encOp := by
  obtain ⟨s, hs, hseq⟩ := hcs.size_inSpace
  have hs0 : ComputableInSpaceWithOutput (fun a => s (a, 0)) enc encNat fun a => (enc a).length :=
    comp_pair_zero hs
  refine appendFamily_of_prefix hArity hk hcs
    (fun p => p.2 * s (p.1, 0)) (fun p => p.2 / s (p.1, 0)) (by space) (by space)
    (fun _ _ => Nat.zero_mul _) (fun a h j hj => ?_) (fun a _ i hi => ?_)
  · have h0 : 0 < k a := Nat.zero_lt_of_lt hj
    rw [Nat.succ_mul, hseq (a, 0) ⟨h, h0⟩, hsize a h ⟨j, hj⟩ ⟨0, h0⟩]
  · have hpos : 0 < s (a, 0) := Nat.pos_of_ne_zero fun hz => by simp [hz] at hi
    refine ⟨(Nat.div_lt_iff_lt_mul hpos).mpr hi, ?_, ?_⟩
    · rw [Nat.mul_comm]
      exact Nat.mul_div_le i (s (a, 0))
    · rw [Nat.succ_mul, Nat.mul_comm]
      exact (Nat.lt_mul_div_succ i hpos).trans_eq (by ring)

private theorem pi_of_appendFamily {P : α → Prop} {k n : α → ℕ}
    (hk : ComputableInSpaceWithOutput k enc encNat fun a => (enc a).length)
    {cs : (a : α) → P a → Fin (k a) → Circuit σ (n a) 1}
    (hfam : LinearSpaceCodeOn P (fun a h => Circuit.appendFamily (cs a h)) enc encOp) :
    LinearSpaceCodeOn P (fun a h => Circuit.pi (cs a h)) enc encOp := by
  obtain ⟨hn', _, ⟨s, hs, hseq⟩, ⟨g, hg, hgeq⟩, ⟨o, ho, hoeq⟩⟩ := hfam
  refine ⟨hn', hk,
    ⟨s, hs, fun a h => by rw [hseq a h, ← length_code_fst, code_appendFamily, ← code_pi,
      length_code_fst]⟩,
    ⟨g, hg, fun a h i => by rw [hgeq a h i, code_appendFamily, ← code_pi]⟩,
    ⟨o, ho, fun a h i => by rw [hoeq a h i, code_appendFamily, ← code_pi]⟩⟩

/-- Shared-input `Circuit.pi` with arbitrary linear-space prefix sums `pref` and block locator
`locate`. -/
theorem pi_of_prefix {K : ℕ} (hArity : ∀ op : σ.Op, σ.Arity op ≤ K)
    {P : α → Prop} {k n : α → ℕ}
    (hk : ComputableInSpaceWithOutput k enc encNat fun a => (enc a).length)
    {cs : (a : α) → P a → Fin (k a) → Circuit σ (n a) 1}
    (hcs : LinearSpaceCodeOn (fun p : α × ℕ => P p.1 ∧ p.2 < k p.1)
      (fun p h => cs p.1 h.1 ⟨p.2, h.2⟩) (encProd enc encNat) encOp)
    (pref locate : α × ℕ → ℕ)
    (hpref : ComputableInSpaceWithOutput pref (encProd enc encNat) encNat
      fun p => (encProd enc encNat p).length)
    (hloc : ComputableInSpaceWithOutput locate (encProd enc encNat) encNat
      fun p => (encProd enc encNat p).length)
    (hpref0 : ∀ a, P a → pref (a, 0) = 0)
    (hpref_step : ∀ a (h : P a) j (hj : j < k a),
      pref (a, j + 1) = pref (a, j) + (cs a h ⟨j, hj⟩).size)
    (hloc_spec : ∀ a, P a → ∀ i, i < pref (a, k a) →
      locate (a, i) < k a ∧ pref (a, locate (a, i)) ≤ i ∧ i < pref (a, locate (a, i) + 1)) :
    LinearSpaceCodeOn P (fun a h => Circuit.pi (cs a h)) enc encOp :=
  pi_of_appendFamily hk
    (appendFamily_of_prefix hArity hk hcs pref locate hpref hloc hpref0 hpref_step hloc_spec)

/-- Shared-input `Circuit.pi` with uniform component gate counts. -/
theorem pi_uniform {K : ℕ} (hArity : ∀ op : σ.Op, σ.Arity op ≤ K)
    {P : α → Prop} {k n : α → ℕ}
    (hk : ComputableInSpaceWithOutput k enc encNat fun a => (enc a).length)
    {cs : (a : α) → P a → Fin (k a) → Circuit σ (n a) 1}
    (hcs : LinearSpaceCodeOn (fun p : α × ℕ => P p.1 ∧ p.2 < k p.1)
      (fun p h => cs p.1 h.1 ⟨p.2, h.2⟩) (encProd enc encNat) encOp)
    (hsize : ∀ a (h : P a) (j₁ j₂ : Fin (k a)), (cs a h j₁).size = (cs a h j₂).size) :
    LinearSpaceCodeOn P (fun a h => Circuit.pi (cs a h)) enc encOp :=
  pi_of_appendFamily hk (appendFamily hArity hk hcs hsize)

private theorem pi_const_fin {K : ℕ} (hArity : ∀ op : σ.Op, σ.Arity op ≤ K)
    {P : α → Prop} {n : α → ℕ} (k : ℕ)
    (hn : ComputableInSpaceWithOutput n enc encNat fun a => (enc a).length)
    {cs : Fin k → (a : α) → P a → Circuit σ (n a) 1}
    (hcs : ∀ j, LinearSpaceCodeOn P (cs j) enc encOp) :
    LinearSpaceCodeOn P (fun a h => Circuit.pi fun j => cs j a h) enc encOp := by
  induction k with
  | zero =>
    exact wiring (fun _ _ => Fin.elim0) hn (budget_const 0) (fun _ => 0) (budget_const 0)
      (fun _ _ j => j.elim0)
  | succ k ih => exact append hArity (ih (fun j => hcs j.castSucc)) (hcs (Fin.last k))

/-- Input formula `(Formula.input (w a h)).toCircuit` has a linear-space code specification. -/
theorem formula_input {P : α → Prop} {n : α → ℕ}
    (w : (a : α) → P a → Fin (n a))
    (hn : ComputableInSpaceWithOutput n enc encNat fun a => (enc a).length)
    (f : α → ℕ)
    (hf : ComputableInSpaceWithOutput f enc encNat fun a => (enc a).length)
    (hfeq : ∀ a (h : P a), f a = (w a h).val) :
    LinearSpaceCodeOn P (fun a h => (Formula.input (σ := σ) (w a h)).toCircuit) enc encOp :=
  wiring (fun a h _ => w a h) hn (budget_const 1) (fun p => f p.1)
    (budget_comp_linear hf (fst _ _)) (fun a h _ => hfeq a h)

/-- Gate formula `(Formula.gate op (args a h)).toCircuit` preserves `LinearSpaceCodeOn`. -/
theorem formula_gate {K : ℕ} (hArity : ∀ op : σ.Op, σ.Arity op ≤ K)
    {P : α → Prop} {n : α → ℕ} (op : σ.Op)
    (args : (a : α) → P a → Fin (σ.Arity op) → Formula σ (n a))
    (hn : ComputableInSpaceWithOutput n enc encNat fun a => (enc a).length)
    (hargs : ∀ j, LinearSpaceCodeOn P (fun a h => (args a h j).toCircuit) enc encOp) :
    LinearSpaceCodeOn P (fun a h => (Formula.gate op (args a h)).toCircuit) enc encOp :=
  comp hArity
    (oneGate op (fun _ _ => _root_.id) (budget_const (σ.Arity op)) (fun j _ => j.val)
      (fun j => budget_const j.val) (fun _ _ _ => rfl))
    (pi_const_fin hArity (σ.Arity op) hn hargs)

/-! ### Uniform-step sequential chains (`stepChain`) -/

section StepChain

private theorem getD_stepChain_snd {σ : Signature} {m t S : ℕ}
    (step : ℕ → Circuit σ m m) (hsize : ∀ s < t, (step s).size = S)
    (hgate : ∀ s < t, (step s).GateOutputs) :
    ∀ s ≤ t, ∀ w < m,
      (Circuit.stepChain step s).code.2.getD w 0 =
        if s = 0 then w
        else m + (s - 1) * S + ((step (s - 1)).code.2.getD w 0 - m) := by
  intro s hs w hw
  rcases s with _ | s
  · simp [Circuit.stepChain, code_wiring, hw]
  · have hst : s < t := Nat.lt_of_succ_le hs
    have hw_len : w < (step s).code.2.length := by rw [length_code_snd]; exact hw
    have hge : m ≤ (step s).code.2.getD w 0 := (hgate s hst).getD_ge hw
    have hsz : (Circuit.stepChain step s).code.1.length = s * S := by
      rw [length_code_fst, size_stepChain _ (fun r hr => hsize r (Nat.lt_trans hr hst))]
    rw [Circuit.stepChain, code_comp, compCode]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
      List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hw_len,
      Option.map_some, Option.getD_some, compCodeWire, length_code_snd, hsz]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hw_len, Option.getD_some] at hge
    simp only [show ¬ (step s).code.2[w]'hw_len < m by omega, ↓reduceIte]

private theorem getElem?_stepChain_fst {σ : Signature} {m t S : ℕ}
    (step : ℕ → Circuit σ m m) (hsize : ∀ s < t, (step s).size = S) :
    ∀ s ≤ t, ∀ j,
      (Circuit.stepChain step s).code.1[j]? =
        if j < s * S then
          ((step (j / S)).code.1[j % S]?).map fun g =>
            (g.1, g.2.map (compCodeWire m (Circuit.stepChain step (j / S)).code))
        else none := by
  intro s
  induction s with
  | zero => intro _ j; simp [Circuit.stepChain, code_wiring]
  | succ s ih =>
    intro hs j
    rw [Circuit.stepChain, code_comp, compCode]
    have hsz : (Circuit.stepChain step s).code.1.length = s * S := by
      rw [length_code_fst, size_stepChain _ (fun r hr => hsize r (by omega))]
    by_cases hj : j < s * S
    · rw [List.getElem?_append_left (by omega), ih (by omega) j]
      have hj' : j < (s + 1) * S := by rw [Nat.succ_mul]; omega
      simp [hj, hj']
    · rw [List.getElem?_append_right (by omega), hsz, List.getElem?_map]
      by_cases hj2 : j < (s + 1) * S
      · have hSpos : 0 < S := Nat.pos_of_ne_zero fun hz => by simp [hz] at hj2
        have hq : j / S = s := by
          have h1 : s ≤ j / S := (Nat.le_div_iff_mul_le hSpos).mpr (by omega)
          have h2 : j / S < s + 1 := (Nat.div_lt_iff_lt_mul hSpos).mpr hj2
          omega
        have hr : j - s * S = j % S := by
          have := Nat.div_add_mod j S
          rw [hq, Nat.mul_comm] at this
          omega
        simp [hj2, hq, hr]
      · simp only [hj2, ↓reduceIte]
        rw [List.getElem?_eq_none
          (by rw [length_code_fst, hsize s (by omega), Nat.succ_mul] at *; omega)]
        rfl

/-- Uniform-step `Circuit.stepChain` with gate-output stages preserves `LinearSpaceCodeOn` over
bounded-arity signatures. -/
theorem stepChain {K : ℕ} (hArity : ∀ op : σ.Op, σ.Arity op ≤ K)
    {P : α → Prop} {m t : α → ℕ}
    (ht : ComputableInSpaceWithOutput t enc encNat fun a => (enc a).length)
    {step : (a : α) → P a → ℕ → Circuit σ (m a) (m a)}
    (hstep : LinearSpaceCodeOn (fun p : α × ℕ => P p.1 ∧ p.2 < t p.1)
      (fun p h => step p.1 h.1 p.2) (encProd enc encNat) encOp)
    (hsize : ∀ a (h : P a) s, s < t a → (step a h s).size = (step a h 0).size)
    (hstep_gate : ∀ a (h : P a) s, s < t a → (step a h s).GateOutputs) :
    LinearSpaceCodeOn P (fun a h => Circuit.stepChain (step a h) (t a)) enc encOp := by
  obtain ⟨hm', _, ⟨sStep, hsStep, hsStepEq⟩, ⟨gStep, hgStep, hgStepEq⟩,
    ⟨oStep, hoStep, hoStepEq⟩⟩ := hstep
  have hm : ComputableInSpaceWithOutput m enc encNat fun a => (enc a).length := comp_pair_zero hm'
  let s0 (a : α) : ℕ := sStep (a, 0)
  have hS : ComputableInSpaceWithOutput s0 enc encNat fun a => (enc a).length :=
    comp_pair_zero hsStep
  have hsize' (a : α) (h : P a) (r : ℕ) (hr : r < t a) : (step a h r).size = s0 a := by
    rw [hsize a h r hr, ← hsStepEq (a, 0) ⟨h, Nat.zero_lt_of_lt hr⟩]
  let wireFn (q : (α × ℕ) × ℕ) : ℕ :=
    if q.2 < m q.1.1 then
      if q.1.2 = 0 then q.2
      else m q.1.1 + (q.1.2 - 1) * s0 q.1.1 + (oStep ((q.1.1, q.1.2 - 1), q.2) - m q.1.1)
    else m q.1.1 + q.1.2 * s0 q.1.1 + (q.2 - m q.1.1)
  have hwire : ComputableInSpaceWithOutput wireFn (encProd (encProd enc encNat) encNat) encNat
      (fun q => (encProd (encProd enc encNat) encNat q).length) := by space [wireFn]
  have hwire_eq (a : α) (h : P a) (s : ℕ) (hs : s ≤ t a) (w : ℕ) :
      wireFn ((a, s), w) = compCodeWire (m a) (Circuit.stepChain (step a h) s).code w := by
    have hsz : (Circuit.stepChain (step a h) s).code.1.length = s * s0 a := by
      rw [length_code_fst, size_stepChain _ (fun r hr => hsize' a h r (Nat.lt_of_lt_of_le hr hs))]
    dsimp only [wireFn]
    rw [compCodeWire, length_code_snd, hsz]
    by_cases hw : w < m a
    · simp only [hw, ↓reduceIte,
        getD_stepChain_snd (step a h) (hsize' a h) (hstep_gate a h) s hs w hw]
      rcases s with _ | s
      · rfl
      · have hst : s < t a := by omega
        simp [hoStepEq (a, s) ⟨h, hst⟩ w]
    · simp [hw]
  have hS1 := budget_comp_linear hS (fst enc encNat)
  have hstage := budget_natDiv (snd enc encNat) hS1
  have hgate := budget_ite_lt (snd _ _) (budget_natMul (budget_comp_linear ht (fst _ _)) hS1)
    (budget_mapGate K (par := fun q : α × ℕ => (q.1, q.2 / s0 q.1))
      (f := fun p w => wireFn (p, w)) hwire (budget_prod (fst _ _) hstage)
      (budget_comp_linear hgStep (budget_prod (budget_prod (fst _ _) hstage)
        (budget_natMod (snd _ _) hS1))))
    (budget_const none)
  have hout : ComputableInSpaceWithOutput
      (fun q : α × ℕ => if q.2 < m q.1 then wireFn ((q.1, t q.1), q.2) else 0)
      (encProd enc encNat) encNat (fun q => (encProd enc encNat q).length) := by space [wireFn]
  refine ⟨hm, hm,
    ⟨fun a => t a * s0 a, budget_natMul ht hS,
      fun a h => (size_stepChain _ (hsize' a h)).symm⟩,
    ⟨_, hgate, fun a h i => ?_⟩, ⟨_, hout, fun a h i => ?_⟩⟩
  · rw [getElem?_stepChain_fst (step a h) (hsize' a h) (t a) le_rfl i]
    by_cases hi : i < t a * s0 a
    · have hSpos : 0 < s0 a := Nat.pos_of_ne_zero fun hz => by simp [hz] at hi
      have hs_lt : i / s0 a < t a := (Nat.div_lt_iff_lt_mul hSpos).mpr hi
      simp only [hi, ↓reduceIte, hgStepEq (a, i / s0 a) ⟨h, hs_lt⟩ (i % s0 a)]
      rw [map_mapTake_gate hArity]
      simp [hwire_eq a h (i / s0 a) hs_lt.le]
    · simp [hi]
  · by_cases hi : i < m a
    · simp only [hi, ↓reduceIte, hwire_eq a h (t a) le_rfl i, compCodeWire, length_code_snd]
    · simp only [hi, ↓reduceIte, List.getD_eq_getElem?_getD]
      rw [List.getElem?_eq_none (by rw [length_code_snd]; omega)]
      rfl

end StepChain

/-! ### Balanced trees (`Circuit.balanced`) with uniform leaf size -/

section Balanced

/-- Exact gate count of a nonempty balanced tree of `len` leaves of size `leafS` and operator size
`opS`. -/
private def balTreeSize (leafS opS len : ℕ) : ℕ :=
  len * leafS + (len - 1) * opS

private theorem take_one_drop_ofFn {β : Type*} {k : ℕ} (f : Fin k → β) {start : ℕ}
    (hs : start < k) : ((List.ofFn f).drop start).take 1 = [f ⟨start, hs⟩] :=
  List.ext_getElem (by simp; omega) fun idx hidx _ => by
    obtain rfl : idx = 0 := by simp at hidx; omega
    simp

private theorem size_balanced_slice {σ : Signature} {n r k leafS opS : ℕ}
    (op : Circuit σ (r + r) r) (unit : Circuit σ n r) (leaf : Fin k → Circuit σ n r)
    (hleafS : ∀ j, (leaf j).size = leafS) (hopS : op.size = opS)
    {start len : ℕ} (hlen : 1 ≤ len) (hbound : start + len ≤ k) :
    (Circuit.balanced op unit (((List.ofFn leaf).drop start).take len)).size =
      balTreeSize leafS opS len := by
  have hsub_len : (((List.ofFn leaf).drop start).take len).length = len := by simp; omega
  rw [size_balanced op unit (by intro h; simp [h] at hsub_len; omega), hsub_len, hopS,
    show (((List.ofFn leaf).drop start).take len).map Circuit.size = List.replicate len leafS from
      List.ext_getElem (by simp only [List.length_map, List.length_replicate, hsub_len])
        fun idx hidx _ => by
          have hidx' : idx < (((List.ofFn leaf).drop start).take len).length := by
            simp only [List.length_map] at hidx; exact hidx
          obtain ⟨t, ht⟩ := List.mem_ofFn.mp (List.mem_of_mem_drop
            (List.mem_of_mem_take (List.getElem_mem hidx')))
          simp only [List.getElem_map, List.getElem_replicate, ← ht, hleafS t],
    List.sum_replicate, smul_eq_mul, balTreeSize]

private theorem balanced_slice_split {σ : Signature} {n r k : ℕ}
    (op : Circuit σ (r + r) r) (unit : Circuit σ n r) (leaf : Fin k → Circuit σ n r)
    {start len : ℕ} (hlen : 2 ≤ len) (hbound : start + len ≤ k) :
    Circuit.balanced op unit (((List.ofFn leaf).drop start).take len) =
      op.comp
        ((Circuit.balanced op unit (((List.ofFn leaf).drop start).take (len / 2))).append
          (Circuit.balanced op unit
            (((List.ofFn leaf).drop (start + len / 2)).take (len - len / 2)))) := by
  have hsub_len : (((List.ofFn leaf).drop start).take len).length = len := by simp; omega
  simp only [Circuit.balanced]
  rw [List.balancedFold_of_two_le (by omega), hsub_len, List.take_take,
    Nat.min_eq_left (by omega), List.drop_take, List.drop_drop]

private theorem size_pred_halves {len : ℕ} (hlen : 2 ≤ len) :
    (len / 2 - 1).size + 1 ≤ (len - 1).size ∧
    (len - len / 2 - 1).size + 1 ≤ (len - 1).size := by
  have hdec : ((len - 1) / 2).size + 1 ≤ (len - 1).size := by
    have hpos : 1 ≤ (len - 1).size := Nat.pos_of_ne_zero fun h => by
      have := Nat.size_eq_zero.mp h; omega
    have hlt : (len - 1) / 2 < 2 ^ ((len - 1).size - 1) := by
      have h1 := Nat.lt_size_self (len - 1)
      have h2 : 2 ^ (len - 1).size = 2 * 2 ^ ((len - 1).size - 1) := by
        conv_lhs => rw [show (len - 1).size = ((len - 1).size - 1) + 1 by omega, pow_succ']
      omega
    have := Nat.size_le.mpr hlt; omega
  exact ⟨(Nat.add_le_add_right (Nat.size_le_size (by omega)) 1).trans hdec,
    (Nat.add_le_add_right (Nat.size_le_size (by omega)) 1).trans hdec⟩

/-- Closed-form relocated output wire `j` of a nonempty subtree `(start, len)` when every output
of `op` is a gate wire (`≥ r + r`). -/
private def balSubOut (n r leafS opS : ℕ) (oLeaf : ℕ × ℕ → ℕ) (oOp : ℕ → ℕ)
    (start len shift j : ℕ) : ℕ :=
  if len ≤ 1 then shiftCodeWire n shift (oLeaf (start, j))
  else
    let lS := balTreeSize leafS opS (len / 2)
    let rS := balTreeSize leafS opS (len - len / 2)
    n + shift + lS + rS + (oOp j - (r + r))

private theorem balSubOut_spec {σ : Signature} {n r k leafS opS : ℕ}
    (op : Circuit σ (r + r) r) (unit : Circuit σ n r) (leaf : Fin k → Circuit σ n r)
    (hleafS : ∀ j, (leaf j).size = leafS) (hopS : op.size = opS)
    (hop_gate : ∀ j < r, r + r ≤ op.code.2.getD j 0)
    (oLeaf : ℕ × ℕ → ℕ) (oOp : ℕ → ℕ)
    (hoLeaf : ∀ s (hs : s < k), ∀ j, oLeaf (s, j) = (leaf ⟨s, hs⟩).code.2.getD j 0)
    (hoOp : ∀ j, oOp j = op.code.2.getD j 0)
    {start len shift j : ℕ} (hlen : 1 ≤ len) (hbound : start + len ≤ k) (hj : j < r) :
    balSubOut n r leafS opS oLeaf oOp start len shift j =
      shiftCodeWire n shift
        ((Circuit.balanced op unit (((List.ofFn leaf).drop start).take len)).code.2.getD j 0) := by
  dsimp only [balSubOut]
  by_cases h1 : len ≤ 1
  · obtain rfl : len = 1 := by omega
    have hs : start < k := by omega
    simp [take_one_drop_ofFn leaf hs, Circuit.balanced, hoLeaf start hs j]
  · have hL := size_balanced_slice op unit leaf hleafS hopS (start := start) (len := len / 2)
      (by omega) (by omega)
    have hR := size_balanced_slice op unit leaf hleafS hopS (start := start + len / 2)
      (len := len - len / 2) (by omega) (by omega)
    have hj_len : j < op.code.2.length := by rw [length_code_snd]; exact hj
    have hge : r + r ≤ op.code.2[j]'hj_len := by
      simpa [List.getD_eq_getElem?_getD, hj_len] using hop_gate j hj
    rw [balanced_slice_split op unit leaf (by omega) hbound, code_comp, code_append, compCode,
      appendCode]
    simp only [h1, ↓reduceIte, hoOp j, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem hj_len, Option.map_some, Option.getD_some, compCodeWire,
      List.length_append, List.length_map, length_code_snd, length_code_fst, hL, hR, shiftCodeWire,
      show ¬ op.code.2[j]'hj_len < r + r by omega,
      show ¬ n + (balTreeSize leafS opS (len / 2) +
        balTreeSize leafS opS (len - len / 2)) + (op.code.2[j]'hj_len - (r + r)) < n by omega]
    omega

private abbrev BalNavState (α : Type) := Option (α × ℕ × ℕ × ℕ × ℕ)

private abbrev encBalX {α : Type} (enc : α ↪ List Bool) : α × ℕ × ℕ × ℕ × ℕ ↪ List Bool :=
  encProd enc (encProd encNat (encProd encNat (encProd encNat encNat)))

private def balNavStep {α : Type} (leafS opS : α → ℕ) : BalNavState α → BalNavState α
  | none => none
  | some (a, start, len, rem, shift) =>
    if len ≤ 1 then some (a, start, len, rem, shift)
    else
      let lLen := len / 2
      let rLen := len - lLen
      let lS := balTreeSize (leafS a) (opS a) lLen
      let rS := balTreeSize (leafS a) (opS a) rLen
      if rem < lS then some (a, start, lLen, rem, shift)
      else if rem < lS + rS then some (a, start + lLen, rLen, rem - lS, shift + lS)
      else some (a, start, len, rem, shift)

private theorem balNavStep_bounds {α : Type} (k leafS opS : α → ℕ) (a : α) (i : ℕ) :
    ∀ steps, ∃ st' len' rem' sh',
      (balNavStep leafS opS)^[steps] (some (a, 0, k a, i, 0)) = some (a, st', len', rem', sh') ∧
      st' + len' ≤ k a ∧ rem' + sh' = i := fun steps => by
  induction steps with
  | zero => exact ⟨0, k a, i, 0, rfl, by omega, by omega⟩
  | succ steps ih =>
    obtain ⟨st', len', rem', sh', heq, hst, hsum⟩ := ih
    rw [Function.iterate_succ_apply', heq, balNavStep]
    by_cases h1 : len' ≤ 1
    · simp only [h1, ↓reduceIte]; exact ⟨st', len', rem', sh', rfl, hst, hsum⟩
    · simp only [h1, ↓reduceIte]
      by_cases hlt1 : rem' < balTreeSize (leafS a) (opS a) (len' / 2)
      · simp only [hlt1, ↓reduceIte]; exact ⟨st', len' / 2, rem', sh', rfl, by omega, hsum⟩
      · by_cases hlt2 : rem' < balTreeSize (leafS a) (opS a) (len' / 2) +
            balTreeSize (leafS a) (opS a) (len' - len' / 2)
        · simp only [hlt1, hlt2, ↓reduceIte]
          exact ⟨st' + len' / 2, len' - len' / 2, rem' - balTreeSize (leafS a) (opS a) (len' / 2),
            sh' + balTreeSize (leafS a) (opS a) (len' / 2), rfl, by omega, by omega⟩
        · simp only [hlt1, hlt2, ↓reduceIte]; exact ⟨st', len', rem', sh', rfl, hst, hsum⟩

private theorem balNav_internal_gate {σ : Signature} {n r k leafS opS : ℕ}
    (op : Circuit σ (r + r) r) (unit : Circuit σ n r) (leaf : Fin k → Circuit σ n r)
    (hleafS : ∀ j, (leaf j).size = leafS) (hopS : op.size = opS)
    {start len rem shift : ℕ} (h2 : 2 ≤ len) (hbound : start + len ≤ k)
    (hge : balTreeSize leafS opS (len / 2) + balTreeSize leafS opS (len - len / 2) ≤ rem) :
    let lS := balTreeSize leafS opS (len / 2)
    let rS := balTreeSize leafS opS (len - len / 2)
    ((Circuit.balanced op unit (((List.ofFn leaf).drop start).take len)).code.1[rem]?).map
      (fun g => (g.1, g.2.map (shiftCodeWire n shift))) =
    (op.code.1[rem - (lS + rS)]?).map fun g =>
      (g.1, g.2.map fun w =>
        if w < r then
          shiftCodeWire n shift
            ((Circuit.balanced op unit
              (((List.ofFn leaf).drop start).take (len / 2))).code.2.getD w 0)
        else if w < r + r then
          shiftCodeWire n (shift + lS)
            ((Circuit.balanced op unit
              (((List.ofFn leaf).drop (start + len / 2)).take
                (len - len / 2))).code.2.getD (w - r) 0)
        else n + shift + lS + rS + (w - (r + r))) := by
  set L := Circuit.balanced op unit (((List.ofFn leaf).drop start).take (len / 2))
  set R := Circuit.balanced op unit (((List.ofFn leaf).drop (start + len / 2)).take (len - len / 2))
  have hL : L.size = balTreeSize leafS opS (len / 2) :=
    size_balanced_slice op unit leaf hleafS hopS (by omega) (by omega)
  have hR : R.size = balTreeSize leafS opS (len - len / 2) :=
    size_balanced_slice op unit leaf hleafS hopS (by omega) (by omega)
  have hbal_eq : Circuit.balanced op unit (((List.ofFn leaf).drop start).take len) =
      op.comp (L.append R) := balanced_slice_split op unit leaf h2 hbound
  rw [hbal_eq, code_comp, code_append, compCode, appendCode,
    List.getElem?_append_right
      (by simp only [List.length_append, List.length_map, length_code_fst, hL, hR]; exact hge)]
  simp only [List.length_append, List.length_map, length_code_fst, hL, hR,
    List.getElem?_map, Option.map_map]
  congr 1; funext g
  simp only [Function.comp_apply, List.map_map, Prod.mk.injEq, true_and]
  refine List.map_congr_left fun w _ => ?_
  simp only [Function.comp_apply, compCodeWire, List.length_append, List.length_map,
    length_code_snd, length_code_fst, hL, hR]
  by_cases hw1 : w < r
  · simp only [show w < r + r by omega, hw1, ↓reduceIte, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_left (by rw [length_code_snd]; exact hw1)]
  · by_cases hw2 : w < r + r
    · simp only [hw1, hw2, ↓reduceIte, List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_right (by rw [length_code_snd]; omega), length_code_snd,
        List.getElem?_map, List.getElem?_eq_getElem (by rw [length_code_snd]; omega)]
      simp [shiftCodeWire_shiftCodeWire]
    · simp only [hw1, hw2, ↓reduceIte, shiftCodeWire,
        show ¬ n + (balTreeSize leafS opS (len / 2) +
          balTreeSize leafS opS (len - len / 2)) + (w - (r + r)) < n by omega]
      omega

private theorem balNavStep_spec {σ : Signature} {α : Type}
    {n r k leafS opS : α → ℕ}
    (a : α) (op : Circuit σ (r a + r a) (r a)) (unit : Circuit σ (n a) (r a))
    (leaf : Fin (k a) → Circuit σ (n a) (r a))
    (hleafS : ∀ j, (leaf j).size = leafS a) (hopS : op.size = opS a) :
    ∀ steps start len rem shift,
      1 ≤ len → start + len ≤ k a → rem < balTreeSize (leafS a) (opS a) len →
      (len - 1).size ≤ steps →
      ∃ st' len' rem' sh',
        (balNavStep leafS opS)^[steps] (some (a, start, len, rem, shift)) =
          some (a, st', len', rem', sh') ∧
        st' + len' ≤ k a ∧ 1 ≤ len' ∧
        ((len' = 1 ∧ ∀ (hst' : st' < k a),
            ((Circuit.balanced op unit (((List.ofFn leaf).drop start).take len)).code.1[rem]?).map
              (fun g => (g.1, g.2.map (shiftCodeWire (n a) shift))) =
            ((leaf ⟨st', hst'⟩).code.1[rem']?).map
              (fun g => (g.1, g.2.map (shiftCodeWire (n a) sh')))) ∨
          (2 ≤ len' ∧
            let lS := balTreeSize (leafS a) (opS a) (len' / 2)
            let rS := balTreeSize (leafS a) (opS a) (len' - len' / 2)
            ((Circuit.balanced op unit (((List.ofFn leaf).drop start).take len)).code.1[rem]?).map
              (fun g => (g.1, g.2.map (shiftCodeWire (n a) shift))) =
            (op.code.1[rem' - (lS + rS)]?).map fun g =>
              (g.1, g.2.map fun w =>
                if w < r a then
                  shiftCodeWire (n a) sh'
                    ((Circuit.balanced op unit
                      (((List.ofFn leaf).drop st').take (len' / 2))).code.2.getD w 0)
                else if w < r a + r a then
                  shiftCodeWire (n a) (sh' + lS)
                    ((Circuit.balanced op unit
                      (((List.ofFn leaf).drop (st' + len' / 2)).take
                        (len' - len' / 2))).code.2.getD (w - r a) 0)
                else n a + sh' + lS + rS + (w - (r a + r a))))) := fun steps => by
  induction steps with
  | zero =>
    intro start len rem shift hlen hbound _ hsteps
    obtain rfl : len = 1 := by
      have := Nat.size_eq_zero.mp (show (len - 1).size = 0 by omega); omega
    exact ⟨start, 1, rem, shift, rfl, hbound, le_rfl,
      Or.inl ⟨rfl, fun _ => by simp [take_one_drop_ofFn leaf (by omega), Circuit.balanced]⟩⟩
  | succ steps ih =>
    intro start len rem shift hlen hbound hrem hsteps
    rw [Function.iterate_succ_apply, balNavStep]
    by_cases h1 : len ≤ 1
    · obtain rfl : len = 1 := by omega
      have hfix : balNavStep leafS opS (some (a, start, 1, rem, shift)) =
          some (a, start, 1, rem, shift) := by simp [balNavStep]
      have hs : start < k a := by omega
      simp only [le_refl, ↓reduceIte, Function.iterate_fixed hfix]
      exact ⟨start, 1, rem, shift, rfl, hbound, le_rfl,
        Or.inl ⟨rfl, fun _ => by simp [take_one_drop_ofFn leaf hs, Circuit.balanced]⟩⟩
    · have h2 : 2 ≤ len := by omega
      have hhalves := size_pred_halves h2
      set L := Circuit.balanced op unit (((List.ofFn leaf).drop start).take (len / 2))
      set R := Circuit.balanced op unit
        (((List.ofFn leaf).drop (start + len / 2)).take (len - len / 2))
      have hL : L.size = balTreeSize (leafS a) (opS a) (len / 2) :=
        size_balanced_slice op unit leaf hleafS hopS (by omega) (by omega)
      have hR : R.size = balTreeSize (leafS a) (opS a) (len - len / 2) :=
        size_balanced_slice op unit leaf hleafS hopS (by omega) (by omega)
      have hbal_eq : Circuit.balanced op unit (((List.ofFn leaf).drop start).take len) =
          op.comp (L.append R) := balanced_slice_split op unit leaf h2 hbound
      simp only [h1, ↓reduceIte]
      by_cases hlt1 : rem < balTreeSize (leafS a) (opS a) (len / 2)
      · simp only [hlt1, ↓reduceIte]
        have hgate_L :
            (Circuit.balanced op unit (((List.ofFn leaf).drop start).take len)).code.1[rem]? =
            L.code.1[rem]? := by
          rw [hbal_eq, code_comp, code_append, compCode, appendCode,
            List.getElem?_append_left
              (by simp only [List.length_append, List.length_map, length_code_fst, hL]; omega),
            List.getElem?_append_left (by rw [length_code_fst, hL]; exact hlt1)]
        rw [hgate_L]
        exact ih start (len / 2) rem shift (by omega) (by omega) hlt1 (by omega)
      · by_cases hlt2 : rem < balTreeSize (leafS a) (opS a) (len / 2) +
            balTreeSize (leafS a) (opS a) (len - len / 2)
        · simp only [hlt1, hlt2, ↓reduceIte]
          have hgate_R :
              ((Circuit.balanced op unit (((List.ofFn leaf).drop start).take len)).code.1[rem]?).map
                (fun g => (g.1, g.2.map (shiftCodeWire (n a) shift))) =
              (R.code.1[rem - balTreeSize (leafS a) (opS a) (len / 2)]?).map
                (fun g => (g.1, g.2.map (shiftCodeWire (n a)
                  (shift + balTreeSize (leafS a) (opS a) (len / 2))))) := by
            rw [hbal_eq, code_comp, code_append, compCode, appendCode,
              List.getElem?_append_left
                (by simp only [List.length_append, List.length_map, length_code_fst, hL, hR]
                    exact hlt2),
              List.getElem?_append_right (by rw [length_code_fst, hL]; omega), length_code_fst, hL,
              List.getElem?_map, Option.map_map]
            congr 1; funext g
            simp only [Function.comp_apply, List.map_map, Prod.mk.injEq, true_and]
            exact List.map_congr_left fun w _ => shiftCodeWire_shiftCodeWire (n a) shift _ w
          rw [hgate_R]
          exact ih (start + len / 2) (len - len / 2)
            (rem - balTreeSize (leafS a) (opS a) (len / 2))
            (shift + balTreeSize (leafS a) (opS a) (len / 2))
            (by omega) (by omega) (by omega) (by omega)
        · have hfix : balNavStep leafS opS (some (a, start, len, rem, shift)) =
              some (a, start, len, rem, shift) := by simp [balNavStep, h1, hlt1, hlt2]
          simp only [hlt1, hlt2, ↓reduceIte, Function.iterate_fixed hfix]
          exact ⟨start, len, rem, shift, rfl, hbound, hlen,
            Or.inr ⟨h2, balNav_internal_gate op unit leaf hleafS hopS h2 hbound (by omega)⟩⟩

private theorem balRunNav_inSpace {α : Type} {enc : α ↪ List Bool}
    {k leafS opS : α → ℕ}
    (hk : ComputableInSpaceWithOutput k enc encNat fun a => (enc a).length)
    (hleafS : ComputableInSpaceWithOutput leafS enc encNat fun a => (enc a).length)
    (hopS : ComputableInSpaceWithOutput opS enc encNat fun a => (enc a).length) :
    ComputableInSpaceWithOutput
      (fun q : α × ℕ => (balNavStep leafS opS)^[(k q.1).size] (some (q.1, 0, k q.1, q.2, 0)))
      (encProd enc encNat) (encSilentOption (encBalX enc))
      (fun q => (encProd enc encNat q).length) := by
  have hbalNavStep : ComputableInSpaceWithOutput (balNavStep leafS opS)
      (encSilentOption (encBalX enc)) (encSilentOption (encBalX enc))
      fun st => (encSilentOption (encBalX enc) st).length :=
    (optionElim none (by space [balTreeSize] : ComputableInSpaceWithOutput
      (fun x : α × ℕ × ℕ × ℕ × ℕ =>
        if x.2.2.1 ≤ 1 then some x
        else
          let lLen := x.2.2.1 / 2; let rLen := x.2.2.1 - lLen
          let lS := balTreeSize (leafS x.1) (opS x.1) lLen
          let rS := balTreeSize (leafS x.1) (opS x.1) rLen
          if x.2.2.2.1 < lS then some (x.1, x.2.1, lLen, x.2.2.2.1, x.2.2.2.2)
          else if x.2.2.2.1 < lS + rS then
            some (x.1, x.2.1 + lLen, rLen, x.2.2.2.1 - lS, x.2.2.2.2 + lS)
          else some x)
      (encBalX enc) (encSilentOption (encBalX enc))
      fun x => (encBalX enc x).length)).of_enc_eq fun st => by cases st <;> rfl
  have hk1 := budget_comp_linear hk (fst enc encNat)
  have hB : (fun q : α × ℕ => (encProd enc encNat q).length + (encNat (k q.1)).length + 1) ≼
      fun q => (encProd enc encNat q).length :=
    (BigOLe.refl _).add hk1.length_le |>.add (.of_le_linear 0 1 fun _ => by omega)
  refine budget_iterate (by space) (by space) hbalNavStep
    (B := fun q => 32 * ((encProd enc encNat q).length + (encNat (k q.1)).length + 1))
    (fun q s _ => ?_) (BigOLe.trans (.of_le_linear 32 0 fun _ => le_rfl) hB)
  obtain ⟨st', len', rem', sh', heq, hst, hsum⟩ := balNavStep_bounds k leafS opS q.1 q.2 s
  rw [heq]
  have hst_len := length_encNat_mono (show st' ≤ k q.1 by omega)
  have hlen_len := length_encNat_mono (show len' ≤ k q.1 by omega)
  have hrem_len := length_encNat_mono (show rem' ≤ q.2 by omega)
  have hsh_len := length_encNat_mono (show sh' ≤ q.2 by omega)
  enc_len [encBalX] at hst_len hlen_len hrem_len hsh_len ⊢

private def balInternalWire {α : Type} (n r leafS opS : α → ℕ)
    (oLeaf : (α × ℕ) × ℕ → ℕ) (oOp : α × ℕ → ℕ) (p : (α × ℕ × ℕ × ℕ) × ℕ) : ℕ :=
  let lLen := p.1.2.2.1 / 2
  let rLen := p.1.2.2.1 - lLen
  let lS := balTreeSize (leafS p.1.1) (opS p.1.1) lLen
  let rS := balTreeSize (leafS p.1.1) (opS p.1.1) rLen
  if p.2 < r p.1.1 then
    balSubOut (n p.1.1) (r p.1.1) (leafS p.1.1) (opS p.1.1)
      (fun q => oLeaf ((p.1.1, q.1), q.2)) (fun j => oOp (p.1.1, j))
      p.1.2.1 lLen p.1.2.2.2 p.2
  else if p.2 < r p.1.1 + r p.1.1 then
    balSubOut (n p.1.1) (r p.1.1) (leafS p.1.1) (opS p.1.1)
      (fun q => oLeaf ((p.1.1, q.1), q.2)) (fun j => oOp (p.1.1, j))
      (p.1.2.1 + lLen) rLen (p.1.2.2.2 + lS) (p.2 - r p.1.1)
  else n p.1.1 + p.1.2.2.2 + lS + rS + (p.2 - (r p.1.1 + r p.1.1))

private def balDecodeGate {α Op : Type} (K : ℕ) (n r leafS opS : α → ℕ)
    (gLeaf : (α × ℕ) × ℕ → Option (Op × List ℕ)) (gOp : α × ℕ → Option (Op × List ℕ))
    (oLeaf : (α × ℕ) × ℕ → ℕ) (oOp : α × ℕ → ℕ) (st : BalNavState α) :
    Option (Op × List ℕ) :=
  st.elim none fun x =>
    if x.2.2.1 ≤ 1 then
      (gLeaf ((x.1, x.2.1), x.2.2.2.1)).map fun g =>
        (g.1, mapTake K (shiftCodeWire (n x.1) x.2.2.2.2) g.2)
    else
      let lS := balTreeSize (leafS x.1) (opS x.1) (x.2.2.1 / 2)
      let rS := balTreeSize (leafS x.1) (opS x.1) (x.2.2.1 - x.2.2.1 / 2)
      (gOp (x.1, x.2.2.2.1 - (lS + rS))).map fun g =>
        (g.1, mapTake K
          (fun w => balInternalWire n r leafS opS oLeaf oOp
            ((x.1, x.2.1, x.2.2.1, x.2.2.2.2), w)) g.2)

private theorem balDecodeGate_inSpace {α Op : Type} {enc : α ↪ List Bool}
    {encOp : Op ↪ List Bool} (K : ℕ) {n r leafS opS : α → ℕ}
    {gLeaf : (α × ℕ) × ℕ → Option (Op × List ℕ)} {gOp : α × ℕ → Option (Op × List ℕ)}
    {oLeaf : (α × ℕ) × ℕ → ℕ} {oOp : α × ℕ → ℕ}
    (hn : ComputableInSpaceWithOutput n enc encNat fun a => (enc a).length)
    (hr : ComputableInSpaceWithOutput r enc encNat fun a => (enc a).length)
    (hleafS : ComputableInSpaceWithOutput leafS enc encNat fun a => (enc a).length)
    (hopS : ComputableInSpaceWithOutput opS enc encNat fun a => (enc a).length)
    (hgLeaf : ComputableInSpaceWithOutput gLeaf (encProd (encProd enc encNat) encNat)
      (encSilentOption (encGate encOp))
      fun p => (encProd (encProd enc encNat) encNat p).length)
    (hgOp : ComputableInSpaceWithOutput gOp (encProd enc encNat) (encSilentOption (encGate encOp))
      fun p => (encProd enc encNat p).length)
    (hoLeaf : ComputableInSpaceWithOutput oLeaf (encProd (encProd enc encNat) encNat) encNat
      fun p => (encProd (encProd enc encNat) encNat p).length)
    (hoOp : ComputableInSpaceWithOutput oOp (encProd enc encNat) encNat
      fun p => (encProd enc encNat p).length) :
    ComputableInSpaceWithOutput (balDecodeGate K n r leafS opS gLeaf gOp oLeaf oOp)
      (encSilentOption (encBalX enc)) (encSilentOption (encGate encOp))
      (fun st => (encSilentOption (encBalX enc) st).length) := by
  let encNode : α × ℕ × ℕ × ℕ ↪ List Bool :=
    encProd enc (encProd encNat (encProd encNat encNat))
  have hleafBranch := budget_mapGate K (f := fun p w => shiftCodeWire p.1 p.2 w)
    shiftCodeWire_inSpace (by space : ComputableInSpaceWithOutput
      (fun x : α × ℕ × ℕ × ℕ × ℕ => (n x.1, x.2.2.2.2))
      (encBalX enc) (encProd encNat encNat) fun x => (encBalX enc x).length)
    (budget_comp_linear hgLeaf (by space : ComputableInSpaceWithOutput
      (fun x : α × ℕ × ℕ × ℕ × ℕ => ((x.1, x.2.1), x.2.2.2.1))
      (encBalX enc) (encProd (encProd enc encNat) encNat) fun x => (encBalX enc x).length))
  have hopBranch := budget_mapGate K
    (f := fun p w => balInternalWire n r leafS opS oLeaf oOp (p, w))
    (by space [balInternalWire, balSubOut, balTreeSize, shiftCodeWire] :
      ComputableInSpaceWithOutput (balInternalWire n r leafS opS oLeaf oOp)
        (encProd encNode encNat) encNat fun p => (encProd encNode encNat p).length)
    (by space :
      ComputableInSpaceWithOutput (fun x : α × ℕ × ℕ × ℕ × ℕ => (x.1, x.2.1, x.2.2.1, x.2.2.2.2))
      (encBalX enc) encNode fun x => (encBalX enc x).length)
    (budget_comp_linear hgOp (by space [balTreeSize] : ComputableInSpaceWithOutput
      (fun x : α × ℕ × ℕ × ℕ × ℕ =>
        (x.1, x.2.2.2.1 - (balTreeSize (leafS x.1) (opS x.1) (x.2.2.1 / 2) +
          balTreeSize (leafS x.1) (opS x.1) (x.2.2.1 - x.2.2.1 / 2))))
      (encBalX enc) (encProd enc encNat) fun x => (encBalX enc x).length))
  exact optionElim none ((budget_ite (by space : ComputableInSpaceWithOutput
    (fun x : α × ℕ × ℕ × ℕ × ℕ => decide (x.2.2.1 ≤ 1))
    (encBalX enc) encBool fun x => (encBalX enc x).length) hleafBranch hopBranch).of_enc_eq fun _ =>
    by simp only [decide_eq_true_eq])

/-- Exact half-split `Circuit.balanced` with uniform leaf size and gate-output combiner preserves
`LinearSpaceCodeOn` over bounded-arity signatures. -/
theorem balanced {K : ℕ} (hArity : ∀ op : σ.Op, σ.Arity op ≤ K)
    {P : α → Prop} {k n r : α → ℕ}
    (hk : ComputableInSpaceWithOutput k enc encNat fun a => (enc a).length)
    {op : (a : α) → P a → Circuit σ (r a + r a) (r a)}
    {unit : (a : α) → P a → Circuit σ (n a) (r a)}
    {leaf : (a : α) → P a → Fin (k a) → Circuit σ (n a) (r a)}
    (hop : LinearSpaceCodeOn P op enc encOp)
    (hunit : LinearSpaceCodeOn P unit enc encOp)
    (hleaf : LinearSpaceCodeOn (fun p : α × ℕ => P p.1 ∧ p.2 < k p.1)
      (fun p h => leaf p.1 h.1 ⟨p.2, h.2⟩) (encProd enc encNat) encOp)
    (hsize : ∀ a (h : P a) (j₁ j₂ : Fin (k a)), (leaf a h j₁).size = (leaf a h j₂).size)
    (hop_gate : ∀ a (h : P a), (op a h).GateOutputs) :
    LinearSpaceCodeOn P
      (fun a h => Circuit.balanced (op a h) (unit a h) (List.ofFn (leaf a h))) enc encOp := by
  obtain ⟨_, hr, ⟨opS, hopS, hopSeq⟩, ⟨gOp, hgOp, hgOpEq⟩, ⟨oOp, hoOp, hoOpEq⟩⟩ := hop
  obtain ⟨hn, _, ⟨uS, huS, huSeq⟩, ⟨gUnit, hgUnit, hgUnitEq⟩, ⟨oUnit, hoUnit, hoUnitEq⟩⟩ := hunit
  obtain ⟨_, _, ⟨sL, hsL, hsLeq⟩, ⟨gLeaf, hgLeaf, hgLeafEq⟩, ⟨oLeaf, hoLeaf, hoLeafEq⟩⟩ := hleaf
  let lS0 (a : α) : ℕ := sL (a, 0)
  have hleafS : ComputableInSpaceWithOutput lS0 enc encNat fun a => (enc a).length :=
    comp_pair_zero hsL
  have hsize' (a : α) (h : P a) (j : Fin (k a)) : (leaf a h j).size = lS0 a := by
    have h0 : 0 < k a := Nat.zero_lt_of_lt j.isLt
    rw [hsize a h j ⟨0, h0⟩, ← hsLeq (a, 0) ⟨h, h0⟩]
  have hgate := budget_ite_eq_zero (budget_comp_linear hk (fst _ _)) hgUnit
    (budget_ite_lt (snd _ _) (by space [balTreeSize] : ComputableInSpaceWithOutput
      (fun q : α × ℕ => balTreeSize (lS0 q.1) (opS q.1) (k q.1))
      (encProd enc encNat) encNat fun q => (encProd enc encNat q).length)
      (budget_comp_linear (balDecodeGate_inSpace K hn hr hleafS hopS hgLeaf hgOp hoLeaf hoOp)
        (balRunNav_inSpace hk hleafS hopS))
      (budget_const none))
  have hsub0 (a : α) (h : P a) :
      ((List.ofFn (leaf a h)).drop 0).take (k a) = List.ofFn (leaf a h) := by simp
  have htot (a : α) (h : P a) (hkpos : 0 < k a) :
      (Circuit.balanced (op a h) (unit a h) (List.ofFn (leaf a h))).size =
        balTreeSize (lS0 a) (opS a) (k a) := by
    rw [← hsub0 a h]
    exact size_balanced_slice (op a h) (unit a h) (leaf a h) (hsize' a h)
      (hopSeq a h).symm hkpos (by omega)
  have hsub (a : α) (h : P a) {start len shift j : ℕ}
      (hlen : 1 ≤ len) (hbound : start + len ≤ k a) (hj : j < r a) :=
    balSubOut_spec (op a h) (unit a h) (leaf a h) (hsize' a h) (hopSeq a h).symm
      (fun u hu => (hop_gate a h).getD_ge hu) (fun q => oLeaf ((a, q.1), q.2))
      (fun u => oOp (a, u)) (fun s hs u => hoLeafEq (a, s) ⟨h, hs⟩ u) (hoOpEq a h)
      (shift := shift) hlen hbound hj
  refine ⟨hn, hr,
    ⟨fun a => if k a = 0 then uS a else balTreeSize (lS0 a) (opS a) (k a),
      by space [balTreeSize], fun a h => by
        rcases Nat.eq_zero_or_pos (k a) with hk0 | hkpos
        · simp [hk0, huSeq a h, Circuit.balanced]
        · simp [Nat.ne_of_gt hkpos, htot a h hkpos]⟩,
    ⟨_, hgate, fun a h i => ?_⟩,
    ⟨fun q => if k q.1 = 0 then oUnit q
      else if q.2 < r q.1 then balSubOut (n q.1) (r q.1) (lS0 q.1) (opS q.1)
        (fun p => oLeaf ((q.1, p.1), p.2)) (fun j => oOp (q.1, j)) 0 (k q.1) 0 q.2
      else 0, by space [balSubOut, balTreeSize, shiftCodeWire], fun a h i => ?_⟩⟩
  · rcases Nat.eq_zero_or_pos (k a) with hk0 | hkpos
    · simp [hk0, hgUnitEq a h i, Circuit.balanced]
    · simp only [Nat.ne_of_gt hkpos, ↓reduceIte]
      by_cases hi : i < balTreeSize (lS0 a) (opS a) (k a)
      · simp only [hi, ↓reduceIte]
        obtain ⟨st', len', rem', sh', heq, hst, _, hres⟩ :=
          balNavStep_spec a (op a h) (unit a h) (leaf a h) (hsize' a h) (hopSeq a h).symm
            (k a).size 0 (k a) i 0 hkpos (by omega) hi (Nat.size_le_size (Nat.sub_le _ 1))
        dsimp only [balDecodeGate]
        rw [heq]
        simp only [Option.elim_some]
        have hid : ∀ g : σ.Op × List ℕ, (g.1, g.2.map (shiftCodeWire (n a) 0)) = g :=
          fun g => Prod.ext rfl ((List.map_congr_left (g := _root_.id) fun w _ => by
            simp [shiftCodeWire]).trans (List.map_id _))
        rcases hres with ⟨rfl, hge⟩ | ⟨h2', hge⟩
        · have hst' : st' < k a := by omega
          have hge' := hge hst'
          simp only [hsub0 a h, hid, Option.map_id'] at hge'
          simp only [le_refl, ↓reduceIte, hgLeafEq (a, st') ⟨h, hst'⟩ rem', hge',
            map_mapTake_gate hArity]
        · simp only [hsub0 a h, hid, Option.map_id'] at hge
          simp only [show ¬ len' ≤ 1 by omega, ↓reduceIte, hgOpEq a h _, hge,
            map_mapTake_gate hArity]
          congr 1
          funext g
          refine Prod.ext rfl (List.map_congr_left fun w _ => ?_)
          dsimp only [balInternalWire]
          by_cases hw1 : w < r a
          · simp only [hw1, ↓reduceIte]
            exact hsub a h (by omega) (by omega) hw1
          · by_cases hw2 : w < r a + r a
            · simp only [hw1, hw2, ↓reduceIte]
              exact hsub a h (by omega) (by omega) (by omega)
            · simp [hw1, hw2]
      · simp only [hi, ↓reduceIte]
        exact (List.getElem?_eq_none (by rw [length_code_fst, htot a h hkpos]; omega)).symm
  · rcases Nat.eq_zero_or_pos (k a) with hk0 | hkpos
    · simp [hk0, hoUnitEq a h i, Circuit.balanced]
    · simp only [Nat.ne_of_gt hkpos, ↓reduceIte]
      by_cases hi : i < r a
      · simp only [hi, ↓reduceIte, hsub a h (start := 0) (len := k a) (shift := 0) hkpos
          (by omega) hi, hsub0 a h, shiftCodeWire, Nat.add_zero, ite_self]
      · simp only [hi, ↓reduceIte, List.getD_eq_getElem?_getD]
        rw [List.getElem?_eq_none (by rw [length_code_snd]; omega)]
        rfl

end Balanced

end LinearSpaceCodeOn

/-! ### Logspace uniformity bridge (`WriterSpec`) -/

section WriterBridge

private def chunkCircuitWriterSpec (numC : ℕ → ℕ) (chunkFn : ℕ → ℕ → List Bool)
    (outW : ℕ → ℕ) : WriterSpec where
  countUnit := [true, true]
  countEnd := [false]
  numChunks := numC
  chunk := chunkFn
  trailer n := [false] ++ Cslib.Encoding.delimit (encNat (outW n))
  copyBit _ := []

private theorem encCircuit_eq_writerSpec_output {σ : Signature} (encOp : σ.Op ↪ List Bool)
    {C : ∀ n, Circuit σ n 1} {gs : ℕ → List (σ.Op × List ℕ)}
    {numC : ℕ → ℕ} {chunkFn : ℕ → ℕ → List Bool} {outW : ℕ → ℕ}
    (hcode : ∀ n, (C n).code = (gs n, [outW n]))
    (hchunks : ∀ n, ((List.range (numC n)).map (chunkFn n)).flatten ++ [false] =
      Cslib.Encoding.delimit (encList (encGate encOp) (gs n)))
    (w : List Bool) :
    encCircuit encOp 1 (⟨w.length, C w.length⟩ : Σ n, Circuit σ n 1) =
      (chunkCircuitWriterSpec numC chunkFn outW).output w := by
  have hrep : doubled (List.replicate w.length true) =
      (List.replicate w.length [true, true]).flatten := by
    induction w.length with
    | zero => rfl
    | succ _ ih =>
      simp only [List.replicate_succ, doubled_cons, List.flatten_cons, ih, List.cons_append,
        List.nil_append]
  rw [encCircuit_apply, hcode w.length, WriterSpec.output]
  change encProd encUnary (encCode encOp) (w.length, gs w.length, [outW w.length]) =
    (List.replicate w.length [true, true]).flatten ++ [false] ++
      ((List.range (numC w.length)).map (chunkFn w.length)).flatten ++
      ([false] ++ Cslib.Encoding.delimit (encNat (outW w.length))) ++ w.flatMap fun _ => []
  have hflat : w.flatMap (fun _ => ([] : List Bool)) = [] := by simp
  rw [hflat, List.append_nil]
  simp only [encCode, encProd_apply, encUnary_apply, encList_cons, encList_nil, List.append_nil,
    ← List.append_assoc, ← hchunks w.length, delimit_eq_doubled, hrep]

/-- **Signature-polymorphic logspace uniformity from chunk emitters**: if a family of single-output
circuits `C n` over any gate signature `(σ, encOp)` has serialized gate list `gs n` whose framed
encoding splits into polynomially many linear-workspace chunks `chunkFn n i` (followed by the
closing `[false]` delimiter) and single output wire `outW n`, then `1^n ↦ ⟨n, C n⟩` is computable
in deterministic logarithmic space (`encUnary → Circuit.encCircuit encOp 1`). -/
theorem computableInLogSpace_encCircuit_of_chunks {σ : Signature} (encOp : σ.Op ↪ List Bool)
    (C : ∀ n, Circuit σ n 1)
    (gs : ℕ → List (σ.Op × List ℕ)) (numC : ℕ → ℕ) (chunkFn : ℕ → ℕ → List Bool) (outW : ℕ → ℕ)
    (hcode : ∀ n, (C n).code = (gs n, [outW n]))
    (hchunks : ∀ n, ((List.range (numC n)).map (chunkFn n)).flatten ++ [false] =
      Cslib.Encoding.delimit (encList (encGate encOp) (gs n)))
    (hpoly : PolynomiallyBounded numC)
    (hnumC : ComputableInSpaceWithOutput numC encNat encNat fun n => (encNat n).length)
    (hchunk :
      ComputableInSpaceWithOutput (fun p : ℕ × ℕ => chunkFn p.1 p.2) (encProd encNat encNat) encBits
      fun p => (encProd encNat encNat p).length)
    (houtW : ComputableInSpaceWithOutput outW encNat encNat fun n => (encNat n).length) :
    ComputableInLogSpace (fun n => (⟨n, C n⟩ : Σ n, Circuit σ n 1))
      encUnary (encCircuit encOp 1) := by
  have hpair : ComputableInSpaceWithOutput (fun p : (ℕ × ℕ × ℕ) × Bool => p.1.2)
      WriterSpec.encStepIn (encProd encNat encNat) (fun p => wBudget p.1) := by
    have hin : (fun p : (ℕ × ℕ × ℕ) × Bool => (encProd encNat3 encBool p).length) ≼
        fun p => wBudget p.1 := .of_le_linear 2 0 fun p => by enc_len [wBudget]
    exact snd' ((ComputableInSpaceWithOutput.fst encNat3 encBool).weaken hin)
  have hnumW := budget_comp_linear hnumC (fst' hpair)
  have hchunkW := budget_comp_linear hchunk hpair
  have houtW' := budget_comp_linear houtW (fst' hpair)
  have htrailer : ComputableInSpaceWithOutput
      (fun p : (ℕ × ℕ × ℕ) × Bool =>
        (chunkCircuitWriterSpec numC chunkFn outW).trailer p.1.2.1)
      WriterSpec.encStepIn encBits (fun p => wBudget p.1) := by
    have hfr := budget_comp_linear (ComputableInSpaceWithOutput.delimit encNat) houtW'
    exact (((budget_const (encB := encBits) [false]).append hfr
      (g := fun p : (ℕ × ℕ × ℕ) × Bool =>
        [false] ++ Cslib.Encoding.delimit (encNat (outW p.1.2.1)))
      (encD := encBits) fun _ => rfl).weaken (.add (.refl _) (.refl _)))
  have hwriter := (chunkCircuitWriterSpec numC chunkFn outW).computableInLogSpace
    (encCircuit_eq_writerSpec_output encOp hcode hchunks) hnumW hchunkW htrailer hpoly
  refine (hwriter.comp (computableInLogSpace_delimit encUnary)).congr fun n => ?_
  have hlen : n = (encUnary n).length := by simp only [encUnary_apply, List.length_replicate]
  have hsig : ∀ m, n = m → (⟨n, C n⟩ : Σ k, Circuit σ k 1) = ⟨m, C m⟩ := fun _ h => h ▸ rfl
  exact congrArg (encCircuit encOp 1) (hsig _ hlen)

/-- **Signature-polymorphic logspace uniformity from `LinearSpaceCode`**: any polynomially sized
single-output circuit family `C : ∀ n, Circuit σ n 1` with a linear-space code specification is
logspace-uniform (`encUnary → Circuit.encCircuit encOp 1`). -/
theorem LinearSpaceCode.computableInLogSpace {σ : Signature} {encOp : σ.Op ↪ List Bool}
    {C : ∀ n, Circuit σ n 1}
    (hC : LinearSpaceCode C encNat encOp)
    (hpoly : PolynomiallyBounded fun n => (C n).size) :
    ComputableInLogSpace (fun n => (⟨n, C n⟩ : Σ n, Circuit σ n 1))
      encUnary (encCircuit encOp 1) := by
  obtain ⟨_, _, ⟨s, hs, hseq⟩, ⟨g, hg, hgeq⟩, ⟨o, ho, hoeq⟩⟩ := hC
  have hdoubledGate : ComputableInSpaceWithOutput
      (fun gate : σ.Op × List ℕ => doubled (Cslib.Encoding.delimit (encGate encOp gate)))
      (encGate encOp) encBits (fun gate => (encGate encOp gate).length) :=
    (budget_comp_linear Turing.MultiTapeTM.doubled_inSpace
      (ComputableInSpaceWithOutput.delimit (encGate encOp))).of_enc_eq fun _ => rfl
  let chunkFn (n i : ℕ) : List Bool :=
    (g (n, i)).elim [] fun gate => doubled (Cslib.Encoding.delimit (encGate encOp gate))
  have hchunk := budget_comp_linear (optionElim [] hdoubledGate) hg
  have hcode (n : ℕ) : (C n).code = ((C n).code.1, [o (n, 0)]) := by
    have hlen : (C n).code.2.length = 1 := length_code_snd _
    rcases h2 : (C n).code.2 with _ | ⟨x, _ | ⟨_, _⟩⟩
    · simp [h2] at hlen
    · refine Prod.ext rfl ?_
      rw [hoeq n trivial 0, h2]
      rfl
    · simp [h2] at hlen
  have hchunks (n : ℕ) : ((List.range (s n)).map (chunkFn n)).flatten ++ [false] =
      Cslib.Encoding.delimit (encList (encGate encOp) (C n).code.1) := by
    have hmap : (List.range (s n)).map (chunkFn n) =
        (C n).code.1.map fun gate => doubled (Cslib.Encoding.delimit (encGate encOp gate)) :=
      List.ext_getElem (by simp [hseq n trivial]) fun i hi _ => by
        have hi' : i < (C n).code.1.length := by simpa [hseq n trivial] using hi
        simp only [List.getElem_map, List.getElem_range, chunkFn, hgeq n trivial i,
          List.getElem?_eq_getElem hi', Option.elim_some]
    rw [hmap, delimit_eq_doubled, show encList (encGate encOp) (C n).code.1 =
      ((C n).code.1.map fun gate => Cslib.Encoding.delimit (encGate encOp gate)).flatten from
      List.flatMap_def .., doubled_flatten, List.map_map]
    rfl
  exact computableInLogSpace_encCircuit_of_chunks encOp C (fun n => (C n).code.1) s chunkFn
    (fun n => o (n, 0)) hcode hchunks
    (hpoly.mono_of_le fun n => le_of_eq (hseq n trivial))
    hs hchunk (LinearSpaceCodeOn.comp_pair_zero ho)

private theorem flatten_map_range_mul {α : Type*} (N M : ℕ) (f : ℕ → List α) :
    ((List.range (N * M)).map f).flatten =
      ((List.range N).map fun i =>
        ((List.range M).map fun s => f (i * M + s)).flatten).flatten := by
  simp only [← List.flatMap_def, ← List.flatMap_range_mul, List.flatMap_assoc, List.flatMap_map]

private theorem flatten_map_range_add {α : Type*} (a b : ℕ) (f : ℕ → List α) :
    ((List.range (a + b)).map f).flatten =
      ((List.range a).map f).flatten ++ ((List.range b).map fun j => f (a + j)).flatten := by
  rw [List.range_add, List.map_append, List.flatten_append, List.map_map]
  rfl

/-- Single slot chunk for serializing a gate whose operation is encoded in unary as
`encUnary opNum`, followed by `arity` binary wire indices `wireAt 0, …, wireAt (arity - 1)`,
inside `doubled (Cslib.Encoding.delimit (encGate encOp _))`. -/
@[expose] def unaryOpSlotChunk (opNum arity : ℕ) (wireAt : ℕ → ℕ) (slot : ℕ) : List Bool :=
  if slot < opNum then doubled (doubled [true, true])
  else if slot = opNum then doubled (doubled [false])
  else if slot < opNum + 1 + arity then
    doubled (doubled (Cslib.Encoding.delimit (encNat (wireAt (slot - (opNum + 1))))))
  else if slot = opNum + 1 + arity then doubled [false]
  else []

/-- Computing `unaryOpSlotChunk` stays in any workspace budget `Bs` given certificates for the
operation code, arity, slot index, and the evaluated wire index at `slot - (opNum + 1)`. -/
theorem unaryOpSlotChunk_inSpace {α : Type} {enc : α ↪ List Bool} {Bs : α → ℕ}
    {opNum arity slot : α → ℕ} {wireAt : α → ℕ → ℕ}
    (hopNum : ComputableInSpaceWithOutput opNum enc encNat Bs)
    (harity : ComputableInSpaceWithOutput arity enc encNat Bs)
    (hslot : ComputableInSpaceWithOutput slot enc encNat Bs)
    (hwire : ComputableInSpaceWithOutput (fun a => wireAt a (slot a - (opNum a + 1))) enc encNat Bs)
      :
    ComputableInSpaceWithOutput (fun a => unaryOpSlotChunk (opNum a) (arity a) (wireAt a) (slot a))
      enc encBits Bs := by
  have hwireBits : ComputableInSpaceWithOutput
      (fun a =>
        doubled (doubled (Cslib.Encoding.delimit (encNat (wireAt a (slot a - (opNum a + 1)))))))
      enc encBits Bs :=
    (budget_comp_linear Turing.MultiTapeTM.doubled_inSpace
      (budget_comp_linear Turing.MultiTapeTM.doubled_inSpace
        (budget_comp_linear (ComputableInSpaceWithOutput.delimit encNat) hwire))).of_enc_eq fun _ =>
          rfl
  space [unaryOpSlotChunk]

/-- Concatenating `maxSlot` chunks of `unaryOpSlotChunk` reproduces the doubly-framed encoding
of a gate with unary operation code `opNum` and binary wire list `(List.range arity).map wireAt`. -/
theorem flatten_unaryOpSlotChunk {σ : Signature} (encOp : σ.Op ↪ List Bool)
    (op : σ.Op) (opNum arity maxSlot : ℕ) (wireAt : ℕ → ℕ)
    (hop : encOp op = encUnary opNum) (hslot : opNum + arity + 2 ≤ maxSlot) :
    ((List.range maxSlot).map (unaryOpSlotChunk opNum arity wireAt)).flatten =
      doubled (Cslib.Encoding.delimit (encGate encOp (op, (List.range arity).map wireAt))) := by
  have hmax : maxSlot = opNum + 1 + arity + 1 + (maxSlot - (opNum + arity + 2)) := by omega
  rw [hmax, flatten_map_range_add, flatten_map_range_add, flatten_map_range_add,
    flatten_map_range_add]
  have h1 : ((List.range opNum).map (unaryOpSlotChunk opNum arity wireAt)).flatten =
      doubled^[3] (List.replicate opNum true) := by
    rw [doubled_iter_replicate 3 opNum true]
    congr 1
    exact List.ext_getElem (by simp) fun j hj _ => by
      simp only [List.length_map, List.length_range] at hj
      simp [unaryOpSlotChunk, hj, Function.iterate_succ_apply']
  have h2 : ((List.range 1).map fun j =>
        unaryOpSlotChunk opNum arity wireAt (opNum + j)).flatten =
      doubled (doubled [false]) := by
    simp [unaryOpSlotChunk]
  have h3 : ((List.range arity).map fun j =>
        unaryOpSlotChunk opNum arity wireAt (opNum + 1 + j)).flatten =
      doubled (doubled (encList encNat ((List.range arity).map wireAt))) := by
    rw [show encList encNat ((List.range arity).map wireAt) =
        (((List.range arity).map wireAt).map fun w => Cslib.Encoding.delimit (encNat w)).flatten
        from List.flatMap_def .., doubled_flatten, doubled_flatten, List.map_map,
      List.map_map, List.map_map]
    congr 1
    refine List.map_congr_left fun j hj => ?_
    have hj_lt : j < arity := List.mem_range.mp hj
    dsimp only [Function.comp_def, unaryOpSlotChunk]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
      Nat.add_sub_cancel_left]
  have h4 : ((List.range 1).map fun j =>
        unaryOpSlotChunk opNum arity wireAt (opNum + 1 + arity + j)).flatten =
      doubled [false] := by
    simp only [List.range_one, List.map_singleton, List.flatten_singleton, Nat.add_zero,
      unaryOpSlotChunk]
    split_ifs <;> first | omega | rfl
  have h5 : ((List.range (maxSlot - (opNum + arity + 2))).map fun j =>
        unaryOpSlotChunk opNum arity wireAt (opNum + 1 + arity + 1 + j)).flatten = [] := by
    rw [List.flatten_eq_nil_iff]
    intro l hl
    rcases List.mem_map.mp hl with ⟨j, _, rfl⟩
    dsimp only [unaryOpSlotChunk]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega)]
  rw [h1, h2, h3, h4, h5, List.append_nil]
  simp only [encGate, encProd_apply, hop, encUnary_apply, delimit_eq_doubled,
    Function.iterate_succ_apply', Function.iterate_zero, id_eq, doubled_append,
    List.append_assoc]

/-- Concatenating all `gs.length * maxSlot` slot chunks reproduces the doubly-framed
gate-list encoding for any gate list whose operations are encoded in unary. -/
theorem flatten_unaryOpSlotChunks {σ : Signature} (encOp : σ.Op ↪ List Bool)
    (gs : List (σ.Op × List ℕ)) (maxSlot : ℕ)
    (opNum arity : ℕ → ℕ) (wireAt : ℕ → ℕ → ℕ)
    (hgate : ∀ (i : ℕ) (hi : i < gs.length),
      encOp gs[i].1 = encUnary (opNum i) ∧
      gs[i].2 = (List.range (arity i)).map (wireAt i) ∧
      opNum i + arity i + 2 ≤ maxSlot) :
    ((List.range (gs.length * maxSlot)).map fun idx =>
        unaryOpSlotChunk (opNum (idx / maxSlot)) (arity (idx / maxSlot))
          (wireAt (idx / maxSlot)) (idx % maxSlot)).flatten =
      (gs.map fun g => doubled (Cslib.Encoding.delimit (encGate encOp g))).flatten := by
  rw [flatten_map_range_mul]
  congr 1
  refine List.ext_getElem (by simp) fun i hi _ => ?_
  have hi' : i < gs.length := by simpa using hi
  obtain ⟨hop, hwires, hslot⟩ := hgate i hi'
  simp only [List.getElem_map, List.getElem_range]
  have hinner : ((List.range maxSlot).map fun s =>
      unaryOpSlotChunk (opNum ((i * maxSlot + s) / maxSlot))
        (arity ((i * maxSlot + s) / maxSlot))
        (wireAt ((i * maxSlot + s) / maxSlot))
        ((i * maxSlot + s) % maxSlot)) =
      (List.range maxSlot).map (unaryOpSlotChunk (opNum i) (arity i) (wireAt i)) := by
    refine List.map_congr_left fun s hs => ?_
    have hs_lt : s < maxSlot := List.mem_range.mp hs
    have hdiv : (i * maxSlot + s) / maxSlot = i := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hs_lt, Nat.zero_add]
    have hmod : (i * maxSlot + s) % maxSlot = s := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hs_lt]
    rw [hdiv, hmod]
  rw [hinner, flatten_unaryOpSlotChunk encOp gs[i].1 _ _ _ _ hop hslot, ← hwires]

/-- **Signature-polymorphic logspace uniformity from unary-op slot accessors**: if every gate
of `C n` has unary operation encoding `encOp op = encUnary (opNum n g)`, arity `arity n g`,
and indexed wires `wireAt n g j`, all computable in linear binary space alongside `numG n`,
`maxSlot n ≥ opNum n g + arity n g + 2`, and `outW n`, then `1^n ↦ ⟨n, C n⟩` is computable
in deterministic logarithmic space (`encUnary → Circuit.encCircuit encOp 1`). -/
theorem computableInLogSpace_encCircuit_of_unaryOp_slots {σ : Signature}
    (encOp : σ.Op ↪ List Bool) (C : ∀ n, Circuit σ n 1)
    (numG maxSlot outW : ℕ → ℕ)
    (opNum arity : ℕ → ℕ → ℕ) (wireAt : ℕ → ℕ → ℕ → ℕ)
    (hpolyG : PolynomiallyBounded numG) (hpolyS : PolynomiallyBounded maxSlot)
    (hsize : ∀ n, (C n).size = numG n)
    (hout : ∀ n, ((C n).outputs 0).toNat = outW n)
    (hop : ∀ n (g : Fin (C n).size),
      encOp ((C n).program.lines g).op = encUnary (opNum n g.val))
    (har : ∀ n (g : Fin (C n).size),
      σ.Arity ((C n).program.lines g).op = arity n g.val)
    (hwire : ∀ n (g : Fin (C n).size) (j : Fin (σ.Arity ((C n).program.lines g).op)),
      (((C n).program.lines g).wires j).toNat = wireAt n g.val j.val)
    (hslot : ∀ n, ∀ g < numG n, opNum n g + arity n g + 2 ≤ maxSlot n)
    (hnumG : ComputableInSpaceWithOutput numG encNat encNat fun n => (encNat n).length)
    (hmaxSlot : ComputableInSpaceWithOutput maxSlot encNat encNat fun n => (encNat n).length)
    (houtW : ComputableInSpaceWithOutput outW encNat encNat fun n => (encNat n).length)
    (hopNum :
      ComputableInSpaceWithOutput (fun p : ℕ × ℕ => opNum p.1 p.2) (encProd encNat encNat) encNat
      fun p => (encProd encNat encNat p).length)
    (harity :
      ComputableInSpaceWithOutput (fun p : ℕ × ℕ => arity p.1 p.2) (encProd encNat encNat) encNat
      fun p => (encProd encNat encNat p).length)
    (hwireAt : ComputableInSpaceWithOutput (fun p : (ℕ × ℕ) × ℕ => wireAt p.1.1 p.1.2 p.2)
      (encProd (encProd encNat encNat) encNat) encNat
      fun p => (encProd (encProd encNat encNat) encNat p).length) :
    ComputableInLogSpace (fun n => (⟨n, C n⟩ : Σ n, Circuit σ n 1))
      encUnary (encCircuit encOp 1) := by
  have hcode (n : ℕ) : (C n).code = ((C n).code.1, [outW n]) := by
    refine Prod.ext rfl ?_
    simp [Circuit.code, List.ofFn_succ, List.ofFn_zero, hout n]
  have hchunks (n : ℕ) :
      ((List.range (numG n * maxSlot n)).map fun idx =>
        unaryOpSlotChunk (opNum n (idx / maxSlot n)) (arity n (idx / maxSlot n))
          (wireAt n (idx / maxSlot n)) (idx % maxSlot n)).flatten ++ [false] =
      Cslib.Encoding.delimit (encList (encGate encOp) (C n).code.1) := by
    have hlen : (C n).code.1.length = numG n := (Program.length_code _).trans (hsize n)
    rw [← hlen, flatten_unaryOpSlotChunks encOp (C n).code.1 (maxSlot n) (opNum n) (arity n)
        (wireAt n) fun i hi => ?_]
    · rw [delimit_eq_doubled, show encList (encGate encOp) (C n).code.1 =
          ((C n).code.1.map fun g => Cslib.Encoding.delimit (encGate encOp g)).flatten from
          List.flatMap_def .., doubled_flatten, List.map_map]
      rfl
    · have hi' : i < (C n).size := by simpa [Circuit.code, Program.length_code] using hi
      have hget : (C n).code.1[i] = ((C n).program.lines ⟨i, hi'⟩).code := by
        simp [Circuit.code, Program.code_eq_ofFn_lines]
      refine ⟨by simpa [hget, Line.code] using hop n ⟨i, hi'⟩, ?_, hslot n i (hsize n ▸ hi')⟩
      rw [hget]
      refine List.ext_getElem (by simp [Line.code, har n ⟨i, hi'⟩]) fun j hj _ => ?_
      have hj' : j < σ.Arity ((C n).program.lines ⟨i, hi'⟩).op := by simpa [Line.code] using hj
      simpa [Line.code] using hwire n ⟨i, hi'⟩ ⟨j, hj'⟩
  have hchunk : ComputableInSpaceWithOutput
      (fun p : ℕ × ℕ =>
        unaryOpSlotChunk (opNum p.1 (p.2 / maxSlot p.1)) (arity p.1 (p.2 / maxSlot p.1))
          (wireAt p.1 (p.2 / maxSlot p.1)) (p.2 % maxSlot p.1))
      (encProd encNat encNat) encBits fun p => (encProd encNat encNat p).length :=
    unaryOpSlotChunk_inSpace (by space) (by space) (by space)
      (budget_comp_linear hwireAt (by space : ComputableInSpaceWithOutput
        (fun p : ℕ × ℕ => ((p.1, p.2 / maxSlot p.1),
          p.2 % maxSlot p.1 - (opNum p.1 (p.2 / maxSlot p.1) + 1)))
        (encProd encNat encNat) (encProd (encProd encNat encNat) encNat)
        fun p => (encProd encNat encNat p).length))
  exact computableInLogSpace_encCircuit_of_chunks encOp C (fun n => (C n).code.1)
    (fun n => numG n * maxSlot n)
    (fun n idx => unaryOpSlotChunk (opNum n (idx / maxSlot n)) (arity n (idx / maxSlot n))
      (wireAt n (idx / maxSlot n)) (idx % maxSlot n))
    outW hcode hchunks (hpolyG.mul hpolyS) (by space) hchunk houtW

end WriterBridge

end Circuit

end Cslib.Circuits
