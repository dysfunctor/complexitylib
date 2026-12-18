/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.Garbling.Basic
public import CslibFrontier.Foundations.Data.BitString.Sign
public import Cslib.Computability.Circuit.Boolean.Basic
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Data.ZMod.Basic
import CslibFrontier.Foundations.Data.BitString.ZModTwo
import CslibFrontier.Tactic.TotalDegree

/-!
# BMR '90 Multiparty Garbled-Table and Degree-3 Polynomial Steps

Formalizes intermediate multiparty garbled-table instantiation (via `Cslib.Crypto.Garbling`) and
depth-independent degree-3 row-polynomial steps after the Beaver–Micali–Rogaway constant-round MPC
construction [BeaverMicaliRogaway1990], extending Yao's garbled-circuit framework [Yao1986] over
`Cslib.Circuits.Circuit`.

Each party `i : Fin n` holds wire seed pairs `k (i, w, false), k (i, w, true) : BMR90Key κ`
(`Fin κ → ZMod 2`) and a mask share `mask i w : Bool` for each wire `w` of a circuit
`C : Circuit σ nIn nOut`. With total mask `Λ w = ∑ i, mask i w`, each gate table row
`r : Garbling.Row C.topology` adds a mask to the output super-key `j ↦ k (j, .gate r.1, χ)`
and external output bit `χ`. The mask sums keyed-function evaluations over parties and
argument slots. Each evaluation uses the seed `k (i, C.topology.wires r.1 arg, r.2 arg)`
and the slot `⟨r, arg⟩` together with a target party or signal slot. The active row selects
the active colour at every argument. Other rows may share some of those colours, and seeds
need not be distinct. For a gate with no arguments the mask is zero.

## Scope and model boundary

* **Intermediate building blocks (tracked in #13567 and #5293)**: this module does not construct
  the interactive constant-round `Cslib.Crypto.Protocols.MPC.Protocol` garbling phase over secret
  shares, nor does it define coalition views/simulators or prove computational PRF-reduction bounds
  and asymptotic `PseudorandomFunction` / `ProtocolFamily.SemiHonestSecure` security with
  `IsOraclePPT` reduction witnesses. Those milestones remain deferred to #13567 and #5293.
* **Keyed function vs. PRG**: original [BeaverMicaliRogaway1990] expands wire seeds via a PRG,
  whereas `BMR90PRF` uses a slot- and target-indexed keyed function matching
  `CslibFrontier.Crypto.Primitives.Garbling.Basic`.
* **Instantiation of `Cslib.Crypto.Garbling` (`bmr90GarbleWith`, `bmr90Eval_correct`)**:
  `bmr90GarbleWith` specializes `Cslib.Crypto.Garbling.garbleWith` with `K := BMR90SuperKey n κ`,
  `tw := id`, `perm := bmr90TotalMask mask`, transposed wire seeds, and the combined per-slot
  keyed function `bmr90SlotPRF F`; `bmr90Eval_correct` is a direct specialization of
  `Cslib.Crypto.Garbling.Garbled.run_garbleWith` for an arbitrary keyed function `F` (local
  evaluation without an `MPC.Protocol` round model).
* **Depth-independent degree-3 garbling (`bmr90GarbleRowKeyPoly_totalDegree`,
  `bmr90_garbleRow_eval_keyPoly`, `bmr90_garbleRow_eval_signalPoly`)**: expresses every garbled
  row bit of a `Boolean.signature` circuit as an explicit polynomial over `ZMod 2` of total degree
  at most `3` (`≤ 2` for the signal bit) in parties' locally computable values `(mask, k, F(k))`,
  independent of circuit depth. The degree counts precomputed `F(k)` bits as variables and
  need not hold after expanding them in the raw seed bits. Interactive BGW realization over
  characteristic-2 extension fields is tracked in #13567.

## Main definitions

* `Cslib.Crypto.Protocols.MPC.BMR90Key`, `BMR90SuperKey`, `BMR90WireSeeds`, `BMR90MaskShares`,
  `BMR90PRFInput`, `BMR90PRF`: wire keys, uncurried seeds, mask shares, and PRF domain over
  `Garbling.Slot`.
* `Cslib.Crypto.Protocols.MPC.bmr90TotalMask`, `bmr90SlotPRF`, `bmr90GarbleWith`: total wire masks,
  combined multiparty slot keyed function, and `Garbling.garbleWith` instantiation.
* `Cslib.Crypto.Protocols.MPC.BMR90LocalVar`, `bmr90GarbleRowKeyPoly`,
  `bmr90GarbleRowSignalPoly`, `bmr90LocalKeyAssign`, `bmr90LocalSignalAssign`: explicit
  depth-independent degree-`≤ 3` polynomials over `ZMod 2` for `Boolean.Op` gates and local
  assignments.

## Main results

* `Cslib.Crypto.Protocols.MPC.bmr90GarbleRowKeyPoly_totalDegree`,
  `bmr90GarbleRowSignalPoly_totalDegree`, `bmr90_garbleRow_eval_keyPoly`,
  `bmr90_garbleRow_eval_signalPoly`: degree-`≤ 3` / `≤ 2` polynomial bounds and exact evaluation
  identities for `Boolean.signature` circuits.

## References

* [D. Beaver, S. Micali, and P. Rogaway, *The Round Complexity of Secure
  Protocols*][BeaverMicaliRogaway1990], STOC 1990, pp. 503–513.
* [A. C.-C. Yao, *How to Generate and Exchange Secrets*][Yao1986], FOCS 1986, pp. 162–167.
-/

public section

namespace Cslib.Crypto.Protocols.MPC

open Cslib Cslib.BitString Cslib.Circuits Cslib.Crypto

/-! ### 1. Keys, Mask Shares, and PRF Domain -/

/-- A `κ`-bit symmetric wire key (seed) modeled as a vector over `ZMod 2`, so `+` is XOR. -/
abbrev BMR90Key (κ : ℕ) : Type := Fin κ → ZMod 2

/-- All `n` parties' wire key shares on a single wire. -/
abbrev BMR90SuperKey (n κ : ℕ) : Type := Fin n → BMR90Key κ

/-- Uncurried per-party wire seed table `(party, wire, colour) ↦ key` for `s` gates. -/
abbrev BMR90WireSeeds (n κ nIn s : ℕ) : Type :=
  (Fin n × Wire nIn s × Bool) → BMR90Key κ

/-- Per-party Boolean signal-mask shares on all `nIn + s` circuit wires. -/
abbrev BMR90MaskShares (n nIn s : ℕ) : Type := Fin n → Wire nIn s → Bool

/-- PRF domain input for BMR '90 row masking, distinguishing every argument slot and party. -/
@[ext] structure BMR90PRFInput {nIn nOut s : ℕ} (τ : Circuit.Topology nIn nOut s) (n : ℕ) where
  /-- Garbled table slot `(row, argumentIndex)`. -/
  slot : Garbling.Slot τ
  /-- Encrypted component: `some j` for party `j`'s key share, or `none` for the signal bit. -/
  target : Option (Fin n)
  deriving DecidableEq

instance {nIn nOut s : ℕ} (τ : Circuit.Topology nIn nOut s) (n : ℕ) :
    Fintype (BMR90PRFInput τ n) :=
  Fintype.ofEquiv (Garbling.Slot τ × Option (Fin n))
    ⟨fun p => ⟨p.fst, p.snd⟩, fun x => (x.slot, x.target), fun _ => rfl, fun _ => rfl⟩

/-- Type of concrete keyed functions used to mask BMR '90 gate rows. -/
abbrev BMR90PRF (n κ : ℕ) {nIn nOut s : ℕ} (τ : Circuit.Topology nIn nOut s) : Type :=
  BMR90Key κ → BMR90PRFInput τ n → BMR90Key κ

/-! ### 2. BMR '90 Garbling via `Cslib.Crypto.Garbling` -/

section GarbleEval

universe v

variable {σ : Signature.{v}} {n κ nIn nOut s : ℕ}

/-- Total wire mask `Λ_w = ∑_i mask i w` (XOR over all `n` parties). -/
@[expose] def bmr90TotalMask (mask : BMR90MaskShares n nIn s) (w : Wire nIn s) : Bool :=
  ∑ i : Fin n, mask i w

/-- Combined per-slot keyed function summing all `n` parties' `BMR90PRF` outputs into
`BMR90SuperKey n κ × Bool`, converting the `none`-target bit `0` from `ZMod 2` to `Bool`. -/
@[expose] def bmr90SlotPRF [NeZero κ] {τ : Circuit.Topology nIn nOut s}
    (F : BMR90PRF n κ τ) (sk : BMR90SuperKey n κ) (slot : Garbling.Slot τ) :
    BMR90SuperKey n κ × Bool :=
  (fun j => ∑ i : Fin n, F (sk i) ⟨slot, some j⟩,
   decide ((∑ i : Fin n, F (sk i) ⟨slot, none⟩ ⟨0, NeZero.pos κ⟩) = 1))

/-- BMR '90 multiparty garbling of circuit `C` with keyed function `F`, wire seeds `k`, and mask
shares `mask`, instantiating `Cslib.Crypto.Garbling.garbleWith`. -/
@[expose] def bmr90GarbleWith [NeZero κ] (C : Circuit σ nIn nOut) (Ieval : Interpretation σ Bool)
    (F : BMR90PRF n κ C.topology) (k : BMR90WireSeeds n κ nIn C.size)
    (mask : BMR90MaskShares n nIn C.size) :
    Garbling.Garbled C.topology (BMR90SuperKey n κ) :=
  Garbling.garbleWith C Ieval (bmr90SlotPRF F) id (fun p i => k (i, p.1, p.2))
    (bmr90TotalMask mask)

/-- **Local garbled evaluation correctness**: for every circuit `C`, input `x`, keyed function
`F`, wire seeds `k`, and mask shares `mask`, evaluating `bmr90GarbleWith` returns `C.eval Ieval x`
(direct specialization of `Cslib.Crypto.Garbling.Garbled.run_garbleWith`). -/
theorem bmr90Eval_correct [NeZero κ] (C : Circuit σ nIn nOut) (Ieval : Interpretation σ Bool)
    (F : BMR90PRF n κ C.topology) (k : BMR90WireSeeds n κ nIn C.size)
    (mask : BMR90MaskShares n nIn C.size) (x : Fin nIn → Bool) :
    (bmr90GarbleWith C Ieval F k mask).run (bmr90SlotPRF F) id x = C.eval Ieval x :=
  Garbling.Garbled.run_garbleWith C Ieval (bmr90SlotPRF F) id
    (fun p i => k (i, p.1, p.2)) (bmr90TotalMask mask) x

end GarbleEval

/-! ### 3. Depth-Independent Degree-3 Polynomial Representation (`Boolean.signature`) -/

section DegreeThree

open MvPolynomial

/-- Party-held local variables entering one bit of a `Boolean.signature` BMR '90 row. -/
inductive BMR90LocalVar (n arity : ℕ) : Type
  /-- Party `party`'s signal mask share on argument wire `arg`. -/
  | maskArg (arg : Fin arity) (party : Fin n)
  /-- Party `party`'s signal mask share on the gate output wire. -/
  | maskOut (party : Fin n)
  /-- Party `party`'s PRF pad bit evaluated at argument `arg`. -/
  | prfArg (arg : Fin arity) (party : Fin n)
  /-- Output key bit for colour `false`. -/
  | outSeedFalse
  /-- Output key bit for colour `true`. -/
  | outSeedTrue
  deriving DecidableEq

/-- Polynomial over `ZMod 2` computing a De Morgan gate `Boolean.Op` (degree `≤ 2` in `p`). -/
private noncomputable def bmr90BoolOpPoly {σ' : Type*} (op : Boolean.Op)
    (p : Fin (Boolean.signature.Arity op) → MvPolynomial σ' (ZMod 2)) : MvPolynomial σ' (ZMod 2) :=
  match op with
  | .const b => C (bitVal (ZMod 2) b)
  | .not => 1 + p 0
  | .and => p 0 * p 1
  | .or => p 0 + p 1 + p 0 * p 1

private lemma bmr90BoolOpPoly_eval {σ' : Type*} (op : Boolean.Op)
    (p : Fin (Boolean.signature.Arity op) → MvPolynomial σ' (ZMod 2)) (env : σ' → ZMod 2) :
    eval env (bmr90BoolOpPoly op p) =
      bitVal (ZMod 2) (Boolean.interpretation op fun arg => decide (eval env (p arg) = 1)) := by
  cases op with
  | const b => simp [bmr90BoolOpPoly, Boolean.interpretation]
  | not =>
    have hnot (a : ZMod 2) : 1 + a = bitVal (ZMod 2) (!decide (a = 1)) := by
      fin_cases a <;> decide
    simpa only [bmr90BoolOpPoly, map_add, map_one, Boolean.interpretation] using
      hnot (eval env (p 0))
  | and =>
    have hand (a b : ZMod 2) : a * b = bitVal (ZMod 2) (decide (a = 1) && decide (b = 1)) := by
      fin_cases a <;> fin_cases b <;> decide
    simpa only [bmr90BoolOpPoly, map_mul, Boolean.interpretation] using
      hand (eval env (p 0)) (eval env (p 1))
  | or =>
    have hor (a b : ZMod 2) :
        a + b + a * b = bitVal (ZMod 2) (decide (a = 1) || decide (b = 1)) := by
      fin_cases a <;> fin_cases b <;> decide
    simpa only [bmr90BoolOpPoly, map_add, map_mul, Boolean.interpretation] using
      hor (eval env (p 0)) (eval env (p 1))

/-- Explicit degree-`≤ 2` polynomial over `ZMod 2` for masked output colour `χ` of row `colour`
at a `Boolean.Op` gate (independent of circuit size and depth). -/
private noncomputable def bmr90ChiPoly (n : ℕ) (op : Boolean.Op)
    (colour : Fin (Boolean.signature.Arity op) → Bool) :
    MvPolynomial (BMR90LocalVar n (Boolean.signature.Arity op)) (ZMod 2) :=
  let p := fun arg =>
    C (bitVal (ZMod 2) (colour arg)) + ∑ i : Fin n, X (.maskArg arg i)
  bmr90BoolOpPoly op p + ∑ i : Fin n, X (.maskOut i)

/-- Explicit degree-`≤ 3` polynomial over `ZMod 2` for bit `b` of party `j`'s encrypted output
key share in a `Boolean.Op` gate row (independent of circuit size and depth; algebraic step toward
constant-round `MPC.Protocol` garbling in #13567). -/
noncomputable def bmr90GarbleRowKeyPoly (n : ℕ) (op : Boolean.Op)
    (colour : Fin (Boolean.signature.Arity op) → Bool) :
    MvPolynomial (BMR90LocalVar n (Boolean.signature.Arity op)) (ZMod 2) :=
  (∑ i : Fin n, ∑ arg : Fin (Boolean.signature.Arity op), X (.prfArg arg i)) +
    X .outSeedFalse + bmr90ChiPoly n op colour * (X .outSeedFalse + X .outSeedTrue)

/-- Explicit degree-`≤ 2` polynomial over `ZMod 2` for the encrypted output signal bit in a
`Boolean.Op` gate row (independent of circuit size and depth). -/
noncomputable def bmr90GarbleRowSignalPoly (n : ℕ) (op : Boolean.Op)
    (colour : Fin (Boolean.signature.Arity op) → Bool) :
    MvPolynomial (BMR90LocalVar n (Boolean.signature.Arity op)) (ZMod 2) :=
  (∑ i : Fin n, ∑ arg : Fin (Boolean.signature.Arity op), X (.prfArg arg i)) +
    bmr90ChiPoly n op colour

/-- Degree bound (`≤ 3`) on `bmr90GarbleRowKeyPoly`, independent of circuit size and depth. -/
theorem bmr90GarbleRowKeyPoly_totalDegree (n : ℕ) (op : Boolean.Op)
    (colour : Fin (Boolean.signature.Arity op) → Bool) :
    (bmr90GarbleRowKeyPoly n op colour).totalDegree ≤ 3 := by
  cases op <;> total_degree [bmr90GarbleRowKeyPoly, bmr90ChiPoly, bmr90BoolOpPoly]

/-- Degree bound (`≤ 2`) on `bmr90GarbleRowSignalPoly`, independent of circuit size and depth. -/
theorem bmr90GarbleRowSignalPoly_totalDegree (n : ℕ) (op : Boolean.Op)
    (colour : Fin (Boolean.signature.Arity op) → Bool) :
    (bmr90GarbleRowSignalPoly n op colour).totalDegree ≤ 2 := by
  cases op <;> total_degree [bmr90GarbleRowSignalPoly, bmr90ChiPoly, bmr90BoolOpPoly]

/-- Local variable assignment for bit `b` of party `j`'s key share in row `⟨g, colour⟩`. -/
@[expose] def bmr90LocalKeyAssign {n κ nIn nOut : ℕ}
    (circ : Circuit Boolean.signature nIn nOut) (F : BMR90PRF n κ circ.topology)
    (k : BMR90WireSeeds n κ nIn circ.size) (mask : BMR90MaskShares n nIn circ.size)
    (g : Fin circ.size) (colour : Fin (circ.topology.arity g) → Bool) (j : Fin n) (b : Fin κ) :
    BMR90LocalVar n (Boolean.signature.Arity (circ.program.lines g).op) → ZMod 2
  | .maskArg arg i => bitVal (ZMod 2) (mask i ((circ.program.lines g).wires arg))
  | .maskOut i => bitVal (ZMod 2) (mask i (.gate g))
  | .prfArg arg i =>
    F (k (i, (circ.program.lines g).wires arg, colour arg)) ⟨⟨⟨g, colour⟩, arg⟩, some j⟩ b
  | .outSeedFalse => k (j, .gate g, false) b
  | .outSeedTrue => k (j, .gate g, true) b

/-- Local variable assignment for the encrypted signal bit in row `⟨g, colour⟩`. -/
@[expose] def bmr90LocalSignalAssign {n κ nIn nOut : ℕ} [NeZero κ]
    (circ : Circuit Boolean.signature nIn nOut) (F : BMR90PRF n κ circ.topology)
    (k : BMR90WireSeeds n κ nIn circ.size) (mask : BMR90MaskShares n nIn circ.size)
    (g : Fin circ.size) (colour : Fin (circ.topology.arity g) → Bool) :
    BMR90LocalVar n (Boolean.signature.Arity (circ.program.lines g).op) → ZMod 2
  | .maskArg arg i => bitVal (ZMod 2) (mask i ((circ.program.lines g).wires arg))
  | .maskOut i => bitVal (ZMod 2) (mask i (.gate g))
  | .prfArg arg i =>
    F (k (i, (circ.program.lines g).wires arg, colour arg))
      ⟨⟨⟨g, colour⟩, arg⟩, none⟩ ⟨0, NeZero.pos κ⟩
  | .outSeedFalse => 0
  | .outSeedTrue => 0

private lemma bmr90ChiPoly_eval_of_masks {n nIn nOut : ℕ}
    (circ : Circuit Boolean.signature nIn nOut) (mask : BMR90MaskShares n nIn circ.size)
    (g : Fin circ.size) (colour : Fin (Boolean.signature.Arity (circ.program.lines g).op) → Bool)
    (env : BMR90LocalVar n (Boolean.signature.Arity (circ.program.lines g).op) → ZMod 2)
    (harg : ∀ arg i, env (.maskArg arg i) =
      bitVal (ZMod 2) (mask i ((circ.program.lines g).wires arg)))
    (hout : ∀ i, env (.maskOut i) = bitVal (ZMod 2) (mask i (.gate g))) :
    eval env (bmr90ChiPoly n (circ.program.lines g).op colour) =
      bitVal (ZMod 2)
        (Boolean.interpretation (circ.program.lines g).op
          (fun arg => colour arg + bmr90TotalMask mask ((circ.program.lines g).wires arg)) +
          bmr90TotalMask mask (.gate g)) := by
  simp only [bmr90ChiPoly, map_add, bmr90BoolOpPoly_eval, eval_C, map_sum, eval_X, harg, hout,
    bmr90TotalMask, ← bitEquiv_symm_apply]
  simp only [← map_sum bitEquiv.symm, ← map_add bitEquiv.symm]
  congr 3
  funext arg
  exact bitEquiv.apply_symm_apply _

/-- **Polynomial evaluation for garbled row key shares** (algebraic step after
[BeaverMicaliRogaway1990], tracked toward interactive `MPC.Protocol` garbling in #13567):
evaluating `bmr90GarbleRowKeyPoly` on party-local values reproduces
`((bmr90GarbleWith ...).table ⟨g, colour⟩).1 j b`. -/
theorem bmr90_garbleRow_eval_keyPoly {n κ nIn nOut : ℕ} [NeZero κ]
    (circ : Circuit Boolean.signature nIn nOut) (F : BMR90PRF n κ circ.topology)
    (k : BMR90WireSeeds n κ nIn circ.size) (mask : BMR90MaskShares n nIn circ.size)
    (g : Fin circ.size) (colour : Fin (circ.topology.arity g) → Bool) (j : Fin n) (b : Fin κ) :
    eval (bmr90LocalKeyAssign circ F k mask g colour j b)
        (bmr90GarbleRowKeyPoly n (circ.program.lines g).op colour) =
      ((bmr90GarbleWith circ Boolean.interpretation F k mask).table ⟨g, colour⟩).1 j b := by
  have hchi := bmr90ChiPoly_eval_of_masks circ mask g colour
    (bmr90LocalKeyAssign circ F k mask g colour j b) (fun _ _ => rfl) (fun _ => rfl)
  simp only [bmr90GarbleRowKeyPoly, map_add, map_mul, map_sum, eval_X, hchi, bmr90GarbleWith,
    Garbling.garbleWith, Garbling.garbleTable, Garbling.plainRow, Garbling.rowMask, bmr90SlotPRF,
    id_eq, Prod.fst_add, Prod.fst_sum, Pi.add_apply, Finset.sum_apply, bmr90LocalKeyAssign]
  dsimp only [Circuit.topology]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  conv_rhs => rw [add_comm]
  rw [add_assoc]
  congr 1
  cases Boolean.interpretation (circ.program.lines g).op
      (fun arg => colour arg + bmr90TotalMask mask ((circ.program.lines g).wires arg)) +
      bmr90TotalMask mask (.gate g)
  · simp only [bitVal, Bool.false_eq_true, ↓reduceIte, zero_mul, add_zero]
  · simp only [bitVal, ↓reduceIte, one_mul, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]

/-- **Polynomial evaluation for the garbled row signal bit** (algebraic step after
[BeaverMicaliRogaway1990]): evaluating `bmr90GarbleRowSignalPoly` on party-local values reproduces
`bitVal (ZMod 2) ((bmr90GarbleWith ...).table ⟨g, colour⟩).2`. -/
theorem bmr90_garbleRow_eval_signalPoly {n κ nIn nOut : ℕ} [NeZero κ]
    (circ : Circuit Boolean.signature nIn nOut) (F : BMR90PRF n κ circ.topology)
    (k : BMR90WireSeeds n κ nIn circ.size) (mask : BMR90MaskShares n nIn circ.size)
    (g : Fin circ.size) (colour : Fin (circ.topology.arity g) → Bool) :
    eval (bmr90LocalSignalAssign circ F k mask g colour)
        (bmr90GarbleRowSignalPoly n (circ.program.lines g).op colour) =
      bitVal (ZMod 2)
        ((bmr90GarbleWith circ Boolean.interpretation F k mask).table ⟨g, colour⟩).2 := by
  have hchi := bmr90ChiPoly_eval_of_masks circ mask g colour
    (bmr90LocalSignalAssign circ F k mask g colour) (fun _ _ => rfl) (fun _ => rfl)
  simp only [bmr90GarbleRowSignalPoly, map_add, map_sum, eval_X, hchi, bmr90GarbleWith,
    Garbling.garbleWith, Garbling.garbleTable, Garbling.plainRow, Garbling.rowMask, bmr90SlotPRF,
    id_eq, Prod.snd_add, Prod.snd_sum, bmr90LocalSignalAssign]
  conv_rhs => rw [← bitEquiv_symm_apply, map_add, map_sum]
  have hbit (c : ZMod 2) : bitEquiv.symm (decide (c = 1)) = c :=
    bitEquiv.symm_apply_apply c
  simp only [hbit, bitEquiv_symm_apply]
  dsimp only [Circuit.topology]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ), add_comm]
  rfl

end DegreeThree

end Cslib.Crypto.Protocols.MPC
