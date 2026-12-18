/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.MPC.CircuitEval
public import CslibFrontier.Crypto.Protocols.UC.Composition
public import CslibFrontier.Crypto.Protocols.UC.Functionality.AuthGMW
public import CslibFrontier.Crypto.Protocols.UC.SFE
import CslibFrontier.Crypto.Protocols.UC.Norm

/-!
# Malicious `n`-Party `fAuthGMW`-Hybrid GMW: Protocol, Simulator, and Transition Laws

Defines the original `fAuthGMW`-hybrid `n`-party Boolean-circuit protocol
`maliciousGMWAuthProtocol n wIn wOut C := compose (maliciousGMWAuthHybrid n wIn wOut C)
(fAuthGMW n (gmwCap n wIn wOut C)).toProtocol`, its finite-state straight-line UC simulator
`maliciousGMWAuthSim`, call-budget bounds, wire-specification invariants, and deterministic
machine-step equations used by `Simulation.lean` and `Completeness.lean`.

The OT-hybrid realization of `fAuthGMW` remains open under `#1212`; this development proves the
`fAuthGMW`-hybrid realization of `fsfe (MPC.circuitFunctionality n wIn wOut C)` in this library's
static-corruption, pull-only UC execution model (no equivalence with ITM UC [Canetti2020] is
claimed).

## Main definitions

* `Cslib.Crypto.Protocols.UC.gmwCapVal`, `Cslib.Crypto.Protocols.UC.gmwCap`,
  `Cslib.Crypto.Protocols.UC.gmwWireSpec`, `Cslib.Crypto.Protocols.UC.gmwSpecOp`,
  `Cslib.Crypto.Protocols.UC.gmwPartyOpenWires`: wire layout and topological circuit specification.
* `Cslib.Crypto.Protocols.UC.maliciousGMWAuthHybrid`,
  `Cslib.Crypto.Protocols.UC.maliciousGMWAuthHybridHandle`,
  `Cslib.Crypto.Protocols.UC.maliciousGMWAuthProtocol`: the `fAuthGMW`-hybrid protocol, its
  single-activation handler step, and its composition with `fAuthGMW`.
* `Cslib.Crypto.Protocols.UC.FinGateOp`, `Cslib.Crypto.Protocols.UC.FinWireOp`,
  `Cslib.Crypto.Protocols.UC.BoundedAuthState`, `Cslib.Crypto.Protocols.UC.maliciousGMWAuthSim`:
  finite-state straight-line simulator and bounded state representation.

## Main results

* `Cslib.Crypto.Protocols.UC.maliciousGMWAuthHybrid_polyBounded`,
  `Cslib.Crypto.Protocols.UC.isQueryBounded_maliciousGMWAuthHybridHandle`,
  `Cslib.Crypto.Protocols.UC.queriesSatisfy_maliciousGMWAuthHybridHandle`,
  `Cslib.Crypto.Protocols.UC.maliciousGMWAuthProtocol_polyBounded`,
  `Cslib.Crypto.Protocols.UC.maliciousGMWAuthSim_polyBounded`: constant call-budget bounds and
  handler query invariants.
* `Cslib.Crypto.Protocols.UC.finWireOp_inBounds`,
  `Cslib.Crypto.Protocols.UC.finWireOp_roundtrip`: bounded wire-operation roundtrip lemmas.
* `Cslib.Crypto.Protocols.UC.gmwWireSpec_sorted`,
  `Cslib.Crypto.Protocols.UC.mem_gmwWireSpec_input_iff`,
  `Cslib.Crypto.Protocols.UC.evalWireOp_eq_gmwExpectedVal`: topological wire-spec and evaluation
  laws.
* `Cslib.Crypto.Protocols.UC.gmwRealMachine_handle_inl_notMem_input`,
  `Cslib.Crypto.Protocols.UC.gmwRealMachine_handle_inl_notMem_query`: deterministic transition
  specifications for `maliciousGMWAuthHybrid` composed with `fAuthGMW`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4: UC execution and
  realization.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], v0.6, §23.5.3
  (printed pp. 1043–1044): ideal SFE specification adapted by `fsfe`.
* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Section 7.5.2.3 (pp. 705–707): multi-party Boolean circuit evaluation.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Circuits Cslib.Probability Polynomial

/-! ### Wire layout and topological circuit specification -/

/-- Wire ID carrying party `owner`'s `k`-th input bit. -/
def gmwInputWire (n wIn : ℕ) (owner : Fin n) (k : Fin wIn) : ℕ :=
  (finProdFinEquiv (owner, k)).val

private def gmwBarrier (n wIn t : ℕ) : ℕ := n * wIn + t

/-- Wire ID of the constant-`false` input-completeness barrier wire. -/
def gmwZeroBarrier (n wIn : ℕ) : ℕ := 2 * (n * wIn) + 1

private def gmwGateBase (n wIn : ℕ) : ℕ := 2 * (n * wIn) + 2

private def gmwGateAux1 (n wIn k : ℕ) : ℕ := gmwGateBase n wIn + 3 * k

private def gmwGateAux2 (n wIn k : ℕ) : ℕ := gmwGateBase n wIn + 3 * k + 1

private def gmwGateOut (n wIn k : ℕ) : ℕ := gmwGateBase n wIn + 3 * k + 2

private def gmwWireId (n wIn g : ℕ) : Wire (n * wIn) g → ℕ
  | .input u => u.val
  | .gate k => gmwGateOut n wIn k.val

/-- Starting wire ID for masked circuit output wires. -/
def gmwOutBase (n wIn : ℕ) {mOut : ℕ}
    (C : Circuit Boolean.signature (n * wIn) mOut) : ℕ :=
  gmwGateBase n wIn + 3 * C.size

/-- Masked output wire ID for party `r`'s `j`-th output bit. -/
def gmwOutWire (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) (r : Fin n) (j : Fin wOut) : ℕ :=
  gmwOutBase n wIn C + (finProdFinEquiv (r, j)).val

/-- Constant wire-ID upper bound for `maliciousGMWAuthProtocol`. -/
def gmwCapVal (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) : ℕ :=
  gmwOutBase n wIn C + n * wOut

/-- Wire-ID capacity function passed to `fAuthGMW` (constant in `κ`). -/
@[expose] def gmwCap (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) : ℕ → ℕ :=
  fun _ => gmwCapVal n wIn wOut C

/-- `gmwCapVal` is strictly positive for every circuit. -/
theorem gmwCapVal_pos (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) :
    0 < gmwCapVal n wIn wOut C := by
  simp only [gmwCapVal, gmwOutBase, gmwGateBase]
  omega

/-- Every input wire lies strictly below `gmwCapVal`. -/
private theorem gmwInputWire_lt_cap (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) {w : ℕ} (hw : w < n * wIn) :
    w < gmwCapVal n wIn wOut C := by
  simp only [gmwCapVal, gmwOutBase, gmwGateBase]
  omega

/-- `gmwInputWire` evaluates to `(finProdFinEquiv (owner, k)).val`. -/
theorem gmwInputWire_eq (n wIn : ℕ) (owner : Fin n) (k : Fin wIn) :
    gmwInputWire n wIn owner k = (finProdFinEquiv (owner, k)).val := by rfl

/-- `gmwOutWire` lies in `[gmwOutBase, gmwCapVal)`. -/
theorem gmwOutWire_bounds (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) (r : Fin n) (j : Fin wOut) :
    gmwOutBase n wIn C ≤ gmwOutWire n wIn wOut C r j ∧
      gmwOutWire n wIn wOut C r j < gmwCapVal n wIn wOut C := by
  simp only [gmwOutWire, gmwCapVal]
  omega

/-- Subtracting `gmwOutBase` from `gmwOutWire` recovers `finProdFinEquiv (r, j)`. -/
theorem gmwOutWire_sub_outBase (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) (r : Fin n) (j : Fin wOut) :
    gmwOutWire n wIn wOut C r j - gmwOutBase n wIn C = (finProdFinEquiv (r, j)).val := by
  simp only [gmwOutWire]
  omega

private def gmwLinePairs (n wIn size : ℕ) (k : Fin size)
    (line : Line Boolean.signature (n * wIn) size) : List (ℕ × AuthGMWWireOp n) :=
  match line with
  | ⟨.const b, _⟩ => [(gmwGateOut n wIn k.val, .gate (.const b))]
  | ⟨.not, ws⟩ => [(gmwGateOut n wIn k.val, .gate (.not (gmwWireId n wIn size (ws 0))))]
  | ⟨.and, ws⟩ =>
    [(gmwGateOut n wIn k.val,
      .gate (.and (gmwWireId n wIn size (ws 0)) (gmwWireId n wIn size (ws 1))))]
  | ⟨.or, ws⟩ =>
    let u₁ := gmwWireId n wIn size (ws 0)
    let u₂ := gmwWireId n wIn size (ws 1)
    [(gmwGateAux1 n wIn k.val, .gate (.xor u₁ u₂)),
     (gmwGateAux2 n wIn k.val, .gate (.and u₁ u₂)),
     (gmwGateOut n wIn k.val, .gate (.xor (gmwGateAux1 n wIn k.val) (gmwGateAux2 n wIn k.val)))]

/-- Strictly increasing topological list of all `(wireId, wireOp)` definitions for circuit `C`. -/
def gmwWireSpec (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) : List (ℕ × AuthGMWWireOp n) :=
  let inputs := (List.finRange (n * wIn)).map fun u =>
    (u.val, AuthGMWWireOp.input (finProdFinEquiv.symm u).1)
  let barrier := (gmwBarrier n wIn 0, AuthGMWWireOp.gate (.const false)) ::
    (List.finRange (n * wIn)).map (fun t =>
      (gmwBarrier n wIn (t.val + 1), .gate (.xor (gmwBarrier n wIn t.val) t.val))) ++
    [(gmwZeroBarrier n wIn, .gate (.xor (gmwBarrier n wIn (n * wIn)) (gmwBarrier n wIn (n * wIn))))]
  let gates := (List.finRange C.size).flatMap fun k =>
    gmwLinePairs n wIn C.size k (C.program.lines k)
  let outs := (List.finRange (n * wOut)).map fun u =>
    (gmwOutBase n wIn C + u.val,
      AuthGMWWireOp.gate (.xor (gmwWireId n wIn C.size (C.outputs u)) (gmwZeroBarrier n wIn)))
  inputs ++ barrier ++ gates ++ outs

/-- Canonical wire operation prescribed by `gmwWireSpec` at wire `w`. -/
def gmwSpecOp (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) (w : ℕ) : Option (AuthGMWWireOp n) :=
  ((gmwWireSpec n wIn wOut C).find? fun p => p.1 == w).map Prod.snd

/-- List of wires opened to party `i`: `gmwZeroBarrier` followed by party `i`'s `wOut` outputs. -/
def gmwPartyOpenWires (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) (i : Fin n) : List ℕ :=
  gmwZeroBarrier n wIn :: (List.finRange wOut).map (gmwOutWire n wIn wOut C i)

private def gmwOpenSpec (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) : List (ℕ × Fin n) :=
  (List.finRange n).flatMap fun r => (gmwPartyOpenWires n wIn wOut C r).map (·, r)

/-- Membership characterization for `gmwPartyOpenWires`. -/
theorem mem_gmwPartyOpenWires_iff {n wIn wOut : ℕ}
    {C : Circuit Boolean.signature (n * wIn) (n * wOut)} {r : Fin n} {w : ℕ} :
    w ∈ gmwPartyOpenWires n wIn wOut C r ↔
      w = gmwZeroBarrier n wIn ∨ ∃ j : Fin wOut, w = gmwOutWire n wIn wOut C r j := by
  simp only [gmwPartyOpenWires, List.mem_cons, List.mem_map, List.mem_finRange, true_and]
  constructor
  · rintro (rfl | ⟨j, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨j, rfl⟩
  · rintro (rfl | ⟨j, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨j, rfl⟩

/-- Every wire in `gmwPartyOpenWires` lies strictly below `gmwCapVal`. -/
theorem gmwPartyOpenWires_lt_cap {n wIn wOut : ℕ}
    {C : Circuit Boolean.signature (n * wIn) (n * wOut)} {r : Fin n} {w : ℕ}
    (hw : w ∈ gmwPartyOpenWires n wIn wOut C r) : w < gmwCapVal n wIn wOut C := by
  rcases mem_gmwPartyOpenWires_iff.mp hw with rfl | ⟨j, rfl⟩
  · simp only [gmwZeroBarrier, gmwCapVal, gmwOutBase, gmwGateBase]
    omega
  · exact (gmwOutWire_bounds n wIn wOut C r j).2

private theorem gmwWireId_lt_gateOut (n wIn size : ℕ) (k : Fin size)
    (p : Program Boolean.signature (n * wIn) size)
    (s : Fin (Boolean.signature.Arity (p.lines k).op)) :
    gmwWireId n wIn size ((p.lines k).wires s) < gmwGateAux1 n wIn k.val := by
  cases hw : (p.lines k).wires s with
  | input u =>
    simp only [gmwWireId, gmwGateAux1, gmwGateBase]
    omega
  | gate j =>
    have hlt := p.lt_of_lines_wires_eq_gate k s j hw
    simp only [gmwWireId, gmwGateOut, gmwGateAux1, gmwGateBase]
    omega

private theorem gmwWireId_lt_outBase (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) (u : Wire (n * wIn) C.size) :
    gmwWireId n wIn C.size u < gmwOutBase n wIn C := by
  cases u with
  | input i => simp only [gmwWireId, gmwOutBase, gmwGateBase]; omega
  | gate k => simp only [gmwWireId, gmwGateOut, gmwOutBase, gmwGateBase]; omega

private theorem gmwLinePairs_sorted_bounds (n wIn size : ℕ) (k : Fin size)
    (line : Line Boolean.signature (n * wIn) size) :
    ((gmwLinePairs n wIn size k line).map Prod.fst).Pairwise (· < ·) ∧
    ∀ p ∈ gmwLinePairs n wIn size k line,
      gmwGateAux1 n wIn k.val ≤ p.1 ∧ p.1 ≤ gmwGateOut n wIn k.val := by
  rcases line with ⟨op, ws⟩
  refine ⟨?_, fun p hp => ?_⟩
  · cases op <;>
      simp only [gmwLinePairs, List.map_cons, List.map_nil, List.pairwise_cons, List.Pairwise.nil,
        List.mem_cons, List.not_mem_nil, or_false, false_implies, implies_true, forall_eq_or_imp,
        forall_eq, and_true, gmwGateAux1, gmwGateAux2, gmwGateOut, gmwGateBase]
    omega
  · cases op <;>
      simp only [gmwLinePairs, List.mem_cons, List.not_mem_nil, or_false,
        gmwGateAux1, gmwGateAux2, gmwGateOut, gmwGateBase] at hp ⊢
    · subst hp; dsimp only; omega
    · subst hp; dsimp only; omega
    · subst hp; dsimp only; omega
    · rcases hp with rfl | rfl | rfl <;> dsimp only <;> omega

/-- `gmwWireSpec` lists wire IDs in strictly increasing order. -/
theorem gmwWireSpec_sorted (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) :
    ((gmwWireSpec n wIn wOut C).map Prod.fst).Pairwise (· < ·) := by
  let inL : List (ℕ × AuthGMWWireOp n) :=
    (List.finRange (n * wIn)).map fun u => (u.val, AuthGMWWireOp.input (finProdFinEquiv.symm u).1)
  let barL : List (ℕ × AuthGMWWireOp n) :=
    (gmwBarrier n wIn 0, AuthGMWWireOp.gate (n := n) (.const false)) ::
      (List.finRange (n * wIn)).map (fun t : Fin (n * wIn) =>
        (gmwBarrier n wIn (t.val + 1),
          AuthGMWWireOp.gate (n := n) (.xor (gmwBarrier n wIn t.val) t.val))) ++
      [(gmwZeroBarrier n wIn,
        AuthGMWWireOp.gate (n := n)
          (.xor (gmwBarrier n wIn (n * wIn)) (gmwBarrier n wIn (n * wIn))))]
  let gateL : List (ℕ × AuthGMWWireOp n) :=
    (List.finRange C.size).flatMap fun k => gmwLinePairs n wIn C.size k (C.program.lines k)
  let outL : List (ℕ × AuthGMWWireOp n) :=
    (List.finRange (n * wOut)).map fun u =>
      (gmwOutBase n wIn C + u.val, AuthGMWWireOp.gate (n := n)
        (.xor (gmwWireId n wIn C.size (C.outputs u)) (gmwZeroBarrier n wIn)))
  have h1 : (inL.map Prod.fst).Pairwise (· < ·) := by
    rw [List.map_map, List.pairwise_map]
    exact List.pairwise_lt_finRange (n * wIn)
  have h2 : (barL.map Prod.fst).Pairwise (· < ·) := by
    simp only [barL, List.map_append, List.map_cons, List.map_nil, List.map_map, Function.comp_def,
      List.pairwise_append, List.pairwise_cons, List.Pairwise.nil, List.mem_cons, List.mem_map,
      List.mem_finRange, List.not_mem_nil, or_false, false_implies, implies_true, true_and,
      and_true, forall_eq]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rintro _ ⟨t, rfl⟩
      simp only [gmwBarrier]; omega
    · rw [List.pairwise_map]
      exact (List.pairwise_lt_finRange (n * wIn)).imp fun {a b} h => by
        simp only [gmwBarrier]; omega
    · rintro a (rfl | ⟨t, rfl⟩) <;> simp only [gmwBarrier, gmwZeroBarrier] <;> omega
  have h3 : (gateL.map Prod.fst).Pairwise (· < ·) := by
    rw [List.map_flatMap, List.pairwise_flatMap]
    refine ⟨fun k _ => (gmwLinePairs_sorted_bounds n wIn C.size k (C.program.lines k)).1, ?_⟩
    exact (List.pairwise_lt_finRange C.size).imp fun {a b} hab x hx y hy => by
      simp only [List.mem_map] at hx hy
      obtain ⟨pa, hpa, rfl⟩ := hx
      obtain ⟨pb, hpb, rfl⟩ := hy
      have ha := (gmwLinePairs_sorted_bounds n wIn C.size a (C.program.lines a)).2 pa hpa
      have hb := (gmwLinePairs_sorted_bounds n wIn C.size b (C.program.lines b)).2 pb hpb
      simp only [gmwGateOut, gmwGateAux1] at ha hb
      omega
  have h4 : (outL.map Prod.fst).Pairwise (· < ·) := by
    rw [List.map_map, List.pairwise_map]
    exact (List.pairwise_lt_finRange (n * wOut)).imp fun {a b} h => by
      dsimp only [Function.comp_def]; omega
  have hin_lt : ∀ x ∈ inL.map Prod.fst, x < n * wIn := by
    rintro x hx
    simp only [inL, List.mem_map, List.mem_finRange, true_and] at hx
    obtain ⟨_, ⟨u, rfl⟩, rfl⟩ := hx
    exact u.isLt
  have hbar_bnd : ∀ x ∈ barL.map Prod.fst, n * wIn ≤ x ∧ x < gmwGateBase n wIn := by
    rintro x hx
    simp only [barL, List.mem_map, List.mem_append, List.mem_cons, List.mem_finRange, true_and,
      List.not_mem_nil, or_false] at hx
    rcases hx with ⟨_, (rfl | ⟨t, rfl⟩) | rfl, rfl⟩ <;>
      simp only [gmwBarrier, gmwZeroBarrier, gmwGateBase] <;> omega
  have hbnd : ∀ x ∈ gateL.map Prod.fst, gmwGateBase n wIn ≤ x ∧ x < gmwOutBase n wIn C := by
    rintro x hx
    simp only [gateL, List.mem_map, List.mem_flatMap, List.mem_finRange, true_and] at hx
    obtain ⟨p, ⟨k, hp⟩, rfl⟩ := hx
    have hk := (gmwLinePairs_sorted_bounds n wIn C.size k (C.program.lines k)).2 p hp
    simp only [gmwGateAux1, gmwGateOut, gmwOutBase, gmwGateBase] at hk ⊢
    omega
  have hout_ge : ∀ x ∈ outL.map Prod.fst, gmwOutBase n wIn C ≤ x := by
    rintro x hx
    simp only [outL, List.mem_map, List.mem_finRange, true_and] at hx
    obtain ⟨_, ⟨u, rfl⟩, rfl⟩ := hx
    exact Nat.le_add_right _ _
  change ((((inL ++ barL) ++ gateL) ++ outL).map Prod.fst).Pairwise (· < ·)
  simp only [List.map_append, List.pairwise_append]
  refine ⟨⟨⟨h1, h2, fun a ha b hb => Nat.lt_of_lt_of_le (hin_lt a ha) (hbar_bnd b hb).1⟩,
    h3, fun a ha b hb => ?_⟩, h4, fun a ha b hb => ?_⟩
  · have hb' := (hbnd b hb).1
    rcases List.mem_append.mp ha with ha | ha
    · have ha' := hin_lt a ha
      simp only [gmwGateBase] at hb'; omega
    · exact Nat.lt_of_lt_of_le (hbar_bnd a ha).2 hb'
  · have hb' := hout_ge b hb
    simp only [List.mem_append] at ha
    rcases ha with (ha | ha) | ha
    · have ha' := hin_lt a ha
      simp only [gmwOutBase, gmwGateBase] at hb'; omega
    · have ha' := (hbar_bnd a ha).2
      simp only [gmwOutBase, gmwGateBase] at ha' hb'; omega
    · exact Nat.lt_of_lt_of_le (hbnd a ha).2 hb'

/-- Wire IDs in `gmwWireSpec` are pairwise distinct. -/
private theorem gmwWireSpec_nodup (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) :
    ((gmwWireSpec n wIn wOut C).map Prod.fst).Nodup :=
  (gmwWireSpec_sorted n wIn wOut C).imp Nat.ne_of_lt

/-- `gmwSpecOp` matches membership in `gmwWireSpec`. -/
theorem gmwSpecOp_eq_some_iff {n wIn wOut : ℕ}
    {C : Circuit Boolean.signature (n * wIn) (n * wOut)} {w : ℕ} {op : AuthGMWWireOp n} :
    gmwSpecOp n wIn wOut C w = some op ↔ (w, op) ∈ gmwWireSpec n wIn wOut C := by
  unfold gmwSpecOp
  constructor
  · intro h
    obtain ⟨p, hfind, rfl⟩ := Option.map_eq_some_iff.mp h
    have hmem := List.mem_of_find?_eq_some hfind
    have hp1 : (p.1 == w) = true :=
      List.find?_some (p := fun q : ℕ × AuthGMWWireOp n => q.1 == w) hfind
    have heq : p.1 = w := beq_iff_eq.mp hp1
    rcases p with ⟨w', op'⟩
    dsimp only at heq
    subst heq
    exact hmem
  · intro hmem
    have hnodup := gmwWireSpec_nodup n wIn wOut C
    obtain ⟨p, hfind⟩ : ∃ p, (gmwWireSpec n wIn wOut C).find? (fun p => p.1 == w) = some p := by
      cases hf : (gmwWireSpec n wIn wOut C).find? (fun p => p.1 == w) with
      | some p => exact ⟨p, rfl⟩
      | none =>
        have hfalse := List.find?_eq_none.mp hf (w, op) hmem
        simp at hfalse
    have hp_mem := List.mem_of_find?_eq_some hfind
    have hp1 : (p.1 == w) = true :=
      List.find?_some (p := fun q : ℕ × AuthGMWWireOp n => q.1 == w) hfind
    have hp_fst : p.1 = w := beq_iff_eq.mp hp1
    have hp_eq : p = (w, op) := by
      rw [List.nodup_map_iff_inj_on (List.Nodup.of_map Prod.fst hnodup)] at hnodup
      exact hnodup p hp_mem (w, op) hmem hp_fst
    rw [hfind, hp_eq]
    rfl

/-- An input-wire entry `(w, .input owner)` appears in `gmwWireSpec` iff `w < n * wIn` and `owner`
is the first component of `finProdFinEquiv.symm ⟨w, hw⟩`. -/
theorem mem_gmwWireSpec_input_iff {n wIn wOut : ℕ}
    {C : Circuit Boolean.signature (n * wIn) (n * wOut)} {w : ℕ} {owner : Fin n} :
    (w, AuthGMWWireOp.input owner) ∈ gmwWireSpec n wIn wOut C ↔
      ∃ h : w < n * wIn, (finProdFinEquiv.symm ⟨w, h⟩).1 = owner := by
  constructor
  · intro hmem
    simp only [gmwWireSpec, List.mem_append, List.mem_map, List.mem_finRange, true_and,
      List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap] at hmem
    rcases hmem with ((⟨u, heq⟩ | ((heq | ⟨_, heq⟩) | heq)) | ⟨k, hk⟩) | ⟨_, heq⟩
    · obtain ⟨rfl, hop⟩ := Prod.mk.inj heq
      cases hop
      exact ⟨u.isLt, rfl⟩
    · cases (Prod.mk.inj heq).2
    · cases (Prod.mk.inj heq).2
    · cases (Prod.mk.inj heq).2
    · cases hl : C.program.lines k with
      | mk op' ws =>
        rw [hl] at hk
        cases op' <;> simp [gmwLinePairs] at hk
    · cases (Prod.mk.inj heq).2
  · rintro ⟨hw, rfl⟩
    simp only [gmwWireSpec, List.mem_append, List.mem_map, List.mem_finRange, true_and]
    exact Or.inl (Or.inl (Or.inl ⟨⟨w, hw⟩, rfl⟩))

/-- Every entry in `gmwWireSpec` lies below `gmwCapVal` and depends only on strictly earlier
wires. -/
theorem gmwWireSpec_mem_lt_cap {n wIn wOut : ℕ}
    {C : Circuit Boolean.signature (n * wIn) (n * wOut)}
    {p : ℕ × AuthGMWWireOp n} (hp : p ∈ gmwWireSpec n wIn wOut C) :
    p.1 < gmwCapVal n wIn wOut C ∧ ∀ u ∈ p.2.deps, u < p.1 := by
  simp only [gmwWireSpec, List.mem_append, List.mem_map, List.mem_finRange, true_and,
    List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap] at hp
  rcases hp with ((⟨u, rfl⟩ | ((rfl | ⟨t, rfl⟩) | rfl)) | ⟨k, hk⟩) | ⟨u, rfl⟩
  · exact ⟨by simp only [gmwCapVal, gmwOutBase, gmwGateBase]; omega, fun _ h => nomatch h⟩
  · exact ⟨by simp only [gmwBarrier, gmwCapVal, gmwOutBase, gmwGateBase]; omega,
      fun _ h => nomatch h⟩
  · refine ⟨by simp only [gmwBarrier, gmwCapVal, gmwOutBase, gmwGateBase]; omega, ?_⟩
    simp only [AuthGMWWireOp.deps, List.mem_cons, List.not_mem_nil, or_false, gmwBarrier]
    rintro _ (rfl | rfl) <;> omega
  · refine ⟨by simp only [gmwZeroBarrier, gmwCapVal, gmwOutBase, gmwGateBase]; omega, ?_⟩
    simp only [AuthGMWWireOp.deps, List.mem_cons, List.not_mem_nil, or_false,
      gmwZeroBarrier, gmwBarrier]
    rintro _ (rfl | rfl) <;> omega
  · have hbnd := (gmwLinePairs_sorted_bounds n wIn C.size k (C.program.lines k)).2 p hk
    have hlt_cap : p.1 < gmwCapVal n wIn wOut C := by
      simp only [gmwCapVal, gmwOutBase, gmwGateOut, gmwGateBase] at hbnd ⊢; omega
    refine ⟨hlt_cap, ?_⟩
    have hws0 : ∀ s,
        gmwWireId n wIn C.size ((C.program.lines k).wires s) < gmwGateAux1 n wIn k.val :=
      fun s => gmwWireId_lt_gateOut n wIn C.size k C.program s
    generalize hline : C.program.lines k = line at hk hws0
    rcases line with ⟨op, ws⟩
    have hws : ∀ s, gmwWireId n wIn C.size (ws s) < gmwGateAux1 n wIn k.val := hws0
    have hlt_aux2 : ∀ s, gmwWireId n wIn C.size (ws s) < gmwGateAux2 n wIn k.val := fun s =>
      Nat.lt_trans (hws s) (by simp only [gmwGateAux1, gmwGateAux2]; omega)
    have hlt_out : ∀ s, gmwWireId n wIn C.size (ws s) < gmwGateOut n wIn k.val := fun s =>
      Nat.lt_trans (hws s) (by simp only [gmwGateAux1, gmwGateOut]; omega)
    cases op with
    | const _ =>
      simp only [gmwLinePairs, List.mem_cons, List.not_mem_nil, or_false] at hk
      subst hk
      exact fun _ h => nomatch h
    | not =>
      simp only [gmwLinePairs, List.mem_cons, List.not_mem_nil, or_false] at hk
      subst hk
      rintro _ hu
      simp only [AuthGMWWireOp.deps, List.mem_cons, List.not_mem_nil, or_false] at hu
      exact hu ▸ hlt_out 0
    | and =>
      simp only [gmwLinePairs, List.mem_cons, List.not_mem_nil, or_false] at hk
      subst hk
      rintro _ hu
      simp only [AuthGMWWireOp.deps, List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl
      · exact hlt_out 0
      · exact hlt_out 1
    | or =>
      simp only [gmwLinePairs, List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl | rfl
      · rintro _ hu
        simp only [AuthGMWWireOp.deps, List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl
        · exact hws 0
        · exact hws 1
      · rintro _ hu
        simp only [AuthGMWWireOp.deps, List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl
        · exact hlt_aux2 0
        · exact hlt_aux2 1
      · intro u hu
        simp only [AuthGMWWireOp.deps, List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl <;> simp only [gmwGateAux1, gmwGateAux2, gmwGateOut] <;> omega
  · refine ⟨by simp only [gmwCapVal]; omega, ?_⟩
    simp only [AuthGMWWireOp.deps, List.mem_cons, List.not_mem_nil, or_false]
    rintro _ (rfl | rfl)
    · exact Nat.lt_of_lt_of_le (gmwWireId_lt_outBase n wIn wOut C (C.outputs u))
        (Nat.le_add_right _ _)
    · simp only [gmwZeroBarrier, gmwOutBase, gmwGateBase]; omega

/-- Every entry in `gmwWireSpec` has in-bounds wire ID and operand wire IDs below `gmwCapVal`. -/
theorem gmwWireSpec_inBounds {n wIn wOut : ℕ}
    {C : Circuit Boolean.signature (n * wIn) (n * wOut)}
    {p : ℕ × AuthGMWWireOp n} (hp : p ∈ gmwWireSpec n wIn wOut C) :
    p.1 < gmwCapVal n wIn wOut C ∧ p.2.inBounds (gmwCapVal n wIn wOut C) = true := by
  obtain ⟨h1, h2⟩ := gmwWireSpec_mem_lt_cap hp
  exact ⟨h1, (AuthGMWWireOp.inBounds_iff_deps _ _).mpr fun u hu => (h2 u hu).trans h1⟩

private theorem mem_gmwWireSpec_wireId (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) (w : Wire (n * wIn) C.size) :
    ∃ op, (gmwWireId n wIn C.size w, op) ∈ gmwWireSpec n wIn wOut C := by
  cases w with
  | input u =>
    exact ⟨.input (finProdFinEquiv.symm u).1, mem_gmwWireSpec_input_iff.mpr ⟨u.isLt, rfl⟩⟩
  | gate k =>
    cases hline : C.program.lines k with
    | mk op ws =>
      have hk : ∀ p ∈ gmwLinePairs n wIn C.size k (C.program.lines k),
          p ∈ gmwWireSpec n wIn wOut C := by
        intro p hp
        simp only [gmwWireSpec, List.mem_append, List.mem_flatMap, List.mem_finRange, true_and]
        exact Or.inl (Or.inr ⟨k, hp⟩)
      cases op with
      | const b => exact ⟨.gate (.const b), hk _ (by simp [hline, gmwLinePairs, gmwWireId])⟩
      | not => exact ⟨.gate (.not (gmwWireId n wIn C.size (ws 0))),
          hk _ (by simp [hline, gmwLinePairs, gmwWireId])⟩
      | and => exact ⟨.gate (.and (gmwWireId n wIn C.size (ws 0)) (gmwWireId n wIn C.size (ws 1))),
          hk _ (by simp [hline, gmwLinePairs, gmwWireId])⟩
      | or => exact ⟨.gate (.xor (gmwGateAux1 n wIn k.val) (gmwGateAux2 n wIn k.val)),
          hk _ (by simp [hline, gmwLinePairs, gmwWireId])⟩

private theorem mem_gmwWireSpec_barrier (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) (t : ℕ) (ht : t ≤ n * wIn) :
    ∃ op, (gmwBarrier n wIn t, op) ∈ gmwWireSpec n wIn wOut C := by
  cases t with
  | zero => exact ⟨.gate (.const false), by simp [gmwWireSpec]⟩
  | succ t =>
    refine ⟨.gate (.xor (gmwBarrier n wIn t) t), ?_⟩
    simp only [gmwWireSpec, List.mem_append, List.mem_cons, List.mem_map, List.mem_finRange,
      true_and]
    exact Or.inl (Or.inl (Or.inr (Or.inl (Or.inr ⟨⟨t, by omega⟩, rfl⟩))))

/-- `gmwZeroBarrier` is specified in `gmwWireSpec`. -/
theorem mem_gmwWireSpec_zeroBarrier (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) :
    ∃ op, (gmwZeroBarrier n wIn, op) ∈ gmwWireSpec n wIn wOut C :=
  ⟨.gate (.xor (gmwBarrier n wIn (n * wIn)) (gmwBarrier n wIn (n * wIn))), by simp [gmwWireSpec]⟩

/-- Every masked output wire `gmwOutWire` is specified in `gmwWireSpec`. -/
theorem mem_gmwWireSpec_outWire (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) (r : Fin n) (j : Fin wOut) :
    ∃ op, (gmwOutWire n wIn wOut C r j, op) ∈ gmwWireSpec n wIn wOut C := by
  refine ⟨.gate (.xor (gmwWireId n wIn C.size (C.outputs (finProdFinEquiv (r, j))))
    (gmwZeroBarrier n wIn)), ?_⟩
  simp only [gmwWireSpec, gmwOutWire, List.mem_append, List.mem_map, List.mem_finRange, true_and]
  exact Or.inr ⟨finProdFinEquiv (r, j), rfl⟩

/-- Every dependency wire of an entry in `gmwWireSpec` also appears in `gmwWireSpec`. -/
theorem gmwWireSpec_deps_mem {n wIn wOut : ℕ}
    {C : Circuit Boolean.signature (n * wIn) (n * wOut)}
    {p : ℕ × AuthGMWWireOp n} (hp : p ∈ gmwWireSpec n wIn wOut C)
    {u : ℕ} (hu : u ∈ p.2.deps) :
    ∃ op', (u, op') ∈ gmwWireSpec n wIn wOut C := by
  simp only [gmwWireSpec, List.mem_append, List.mem_map, List.mem_finRange, true_and,
    List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap] at hp
  rcases hp with ((⟨_, rfl⟩ | ((rfl | ⟨t, rfl⟩) | rfl)) | ⟨k, hk⟩) | ⟨v, rfl⟩
  · cases hu
  · cases hu
  · simp only [AuthGMWWireOp.deps, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl
    · exact mem_gmwWireSpec_barrier n wIn wOut C t.val (Nat.le_of_lt t.isLt)
    · exact mem_gmwWireSpec_wireId n wIn wOut C (.input t)
  · simp only [AuthGMWWireOp.deps, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl <;> exact mem_gmwWireSpec_barrier n wIn wOut C (n * wIn) (le_refl _)
  · cases hline : C.program.lines k with
    | mk op ws =>
      rw [hline] at hk
      have hgate : ∀ q ∈ gmwLinePairs n wIn C.size k ⟨op, ws⟩,
          q ∈ gmwWireSpec n wIn wOut C := by
        intro q hq
        simp only [gmwWireSpec, List.mem_append, List.mem_flatMap, List.mem_finRange, true_and]
        exact Or.inl (Or.inr ⟨k, hline.symm ▸ hq⟩)
      cases op <;> simp only [gmwLinePairs, List.mem_cons, List.not_mem_nil, or_false] at hk
      · subst hk; cases hu
      · subst hk
        simp only [AuthGMWWireOp.deps, List.mem_cons, List.not_mem_nil, or_false] at hu
        exact hu ▸ mem_gmwWireSpec_wireId n wIn wOut C (ws 0)
      · subst hk
        simp only [AuthGMWWireOp.deps, List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl
        · exact mem_gmwWireSpec_wireId n wIn wOut C (ws 0)
        · exact mem_gmwWireSpec_wireId n wIn wOut C (ws 1)
      · rcases hk with rfl | rfl | rfl <;>
          simp only [AuthGMWWireOp.deps, List.mem_cons, List.not_mem_nil, or_false] at hu
        · rcases hu with rfl | rfl
          · exact mem_gmwWireSpec_wireId n wIn wOut C (ws 0)
          · exact mem_gmwWireSpec_wireId n wIn wOut C (ws 1)
        · rcases hu with rfl | rfl
          · exact mem_gmwWireSpec_wireId n wIn wOut C (ws 0)
          · exact mem_gmwWireSpec_wireId n wIn wOut C (ws 1)
        · rcases hu with rfl | rfl
          · exact ⟨.gate (.xor (gmwWireId n wIn C.size (ws 0)) (gmwWireId n wIn C.size (ws 1))),
              hgate _ (by simp [gmwLinePairs])⟩
          · exact ⟨.gate (.and (gmwWireId n wIn C.size (ws 0)) (gmwWireId n wIn C.size (ws 1))),
              hgate _ (by simp [gmwLinePairs])⟩
  · simp only [AuthGMWWireOp.deps, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl
    · exact mem_gmwWireSpec_wireId n wIn wOut C (C.outputs v)
    · exact mem_gmwWireSpec_zeroBarrier n wIn wOut C

private theorem mem_gmwOpenSpec_iff {n wIn wOut : ℕ}
    {C : Circuit Boolean.signature (n * wIn) (n * wOut)} {w : ℕ} {r : Fin n} :
    (w, r) ∈ gmwOpenSpec n wIn wOut C ↔ w ∈ gmwPartyOpenWires n wIn wOut C r := by
  simp only [gmwOpenSpec, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map]
  constructor
  · rintro ⟨r', w', hw', hpair⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
    exact hw'
  · intro hw
    exact ⟨r, w, hw, rfl⟩

private theorem gmwOpenSpec_lt_cap {n wIn wOut : ℕ}
    {C : Circuit Boolean.signature (n * wIn) (n * wOut)}
    {w : ℕ} {r : Fin n} (h : (w, r) ∈ gmwOpenSpec n wIn wOut C) :
    w < gmwCapVal n wIn wOut C :=
  gmwPartyOpenWires_lt_cap (mem_gmwOpenSpec_iff.mp h)

/-! ### Expected logical wire values -/

private def gmwBarrierVal {n wIn : ℕ} (x : Fin n → BitString wIn) : ℕ → Bool
  | 0 => false
  | t + 1 =>
    let prev := gmwBarrierVal x t
    if h : t < n * wIn then prev ^^ BitString.blocksEquiv.symm x ⟨t, h⟩ else prev

/-- Expected logical Boolean value of wire `w` under input vector `x`. -/
def gmwExpectedVal (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut))
    (x : Fin n → BitString wIn) (w : ℕ) : Bool :=
  let flat := BitString.blocksEquiv.symm x
  let tr := C.program.trace Boolean.interpretation flat
  if h0 : w < n * wIn then
    flat ⟨w, h0⟩
  else if h1 : w < gmwZeroBarrier n wIn then
    gmwBarrierVal x (w - n * wIn)
  else if h2 : w = gmwZeroBarrier n wIn then
    false
  else if h3 : w < gmwOutBase n wIn C then
    let k : Fin C.size := ⟨(w - gmwGateBase n wIn) / 3, by
      simp only [gmwOutBase, gmwGateBase, gmwZeroBarrier] at h1 h2 h3 ⊢; omega⟩
    let rem := (w - gmwGateBase n wIn) % 3
    if rem = 2 then
      tr (.gate k)
    else
      match C.program.lines k with
      | ⟨.or, ws⟩ =>
        if rem = 0 then tr (ws 0) ^^ tr (ws 1) else tr (ws 0) && tr (ws 1)
      | _ => false
  else if h4 : w < gmwCapVal n wIn wOut C then
    tr (C.outputs ⟨w - gmwOutBase n wIn C, by simp only [gmwCapVal] at h4; omega⟩)
  else
    false

private theorem gmwExpectedVal_input (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut))
    (x : Fin n → BitString wIn) (u : Fin (n * wIn)) :
    gmwExpectedVal n wIn wOut C x u.val = BitString.blocksEquiv.symm x u := by
  simp [gmwExpectedVal, u.isLt]

private theorem gmwExpectedVal_barrier (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut))
    (x : Fin n → BitString wIn) (t : ℕ) (ht : t ≤ n * wIn) :
    gmwExpectedVal n wIn wOut C x (gmwBarrier n wIn t) = gmwBarrierVal x t := by
  unfold gmwExpectedVal
  have h1 : ¬ gmwBarrier n wIn t < n * wIn := by simp only [gmwBarrier]; omega
  have h2 : gmwBarrier n wIn t < gmwZeroBarrier n wIn := by
    simp only [gmwBarrier, gmwZeroBarrier]; omega
  have hsub : gmwBarrier n wIn t - n * wIn = t := by simp only [gmwBarrier]; omega
  simp [h1, h2, hsub]

/-- `gmwZeroBarrier` always evaluates to `false`. -/
theorem gmwExpectedVal_zeroBarrier (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) (x : Fin n → BitString wIn) :
    gmwExpectedVal n wIn wOut C x (gmwZeroBarrier n wIn) = false := by
  unfold gmwExpectedVal
  have h1 : ¬ gmwZeroBarrier n wIn < n * wIn := by simp only [gmwZeroBarrier]; omega
  simp [h1]

private theorem gmwGateSlot_bounds (n wIn wOut : ℕ)
    {C : Circuit Boolean.signature (n * wIn) (n * wOut)} (k : Fin C.size) (off : ℕ)
    (hoff : off < 3) :
    let w := gmwGateBase n wIn + 3 * k.val + off
    ¬ w < n * wIn ∧ ¬ w < gmwZeroBarrier n wIn ∧ w ≠ gmwZeroBarrier n wIn ∧
      w < gmwOutBase n wIn C ∧ (w - gmwGateBase n wIn) / 3 = k.val ∧
      (w - gmwGateBase n wIn) % 3 = off := by
  simp only [gmwGateBase, gmwZeroBarrier, gmwOutBase]
  omega

private theorem gmwExpectedVal_gateOut (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut))
    (x : Fin n → BitString wIn) (k : Fin C.size) :
    gmwExpectedVal n wIn wOut C x (gmwGateOut n wIn k.val) =
      C.program.trace Boolean.interpretation (BitString.blocksEquiv.symm x) (.gate k) := by
  obtain ⟨h0, h1, h2, h3, hdiv, hmod⟩ := gmwGateSlot_bounds n wIn wOut (C := C) k 2 (by omega)
  unfold gmwExpectedVal
  simp only [gmwGateOut, h0, h1, h2, h3, ↓reduceDIte, ↓reduceIte, hmod]
  congr 2
  exact Fin.ext hdiv

private theorem gmwExpectedVal_wireId (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut))
    (x : Fin n → BitString wIn) (u : Wire (n * wIn) C.size) :
    gmwExpectedVal n wIn wOut C x (gmwWireId n wIn C.size u) =
      C.program.trace Boolean.interpretation (BitString.blocksEquiv.symm x) u := by
  cases u with
  | input i => exact gmwExpectedVal_input n wIn wOut C x i
  | gate k => exact gmwExpectedVal_gateOut n wIn wOut C x k

private theorem gmwExpectedVal_aux (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut))
    (x : Fin n → BitString wIn) (k : Fin C.size)
    {ws : Fin 2 → Wire (n * wIn) C.size} (hl : C.program.lines k = ⟨.or, ws⟩) :
    let tr := C.program.trace Boolean.interpretation (BitString.blocksEquiv.symm x)
    gmwExpectedVal n wIn wOut C x (gmwGateAux1 n wIn k.val) = (tr (ws 0) ^^ tr (ws 1)) ∧
    gmwExpectedVal n wIn wOut C x (gmwGateAux2 n wIn k.val) = (tr (ws 0) && tr (ws 1)) := by
  constructor
  · obtain ⟨h0, h1, h2, h3, _, hm⟩ := gmwGateSlot_bounds n wIn wOut (C := C) k 0 (by omega)
    simp only [Nat.add_zero] at h0 h1 h2 h3 hm
    unfold gmwExpectedVal
    simp only [gmwGateAux1, h0, h1, h2, h3, ↓reduceDIte, hm, show (0 : ℕ) ≠ 2 by omega, ↓reduceIte]
    simp [hl]
  · obtain ⟨h0, h1, h2, h3, hd, hm⟩ := gmwGateSlot_bounds n wIn wOut (C := C) k 1 (by omega)
    unfold gmwExpectedVal
    simp only [gmwGateAux2, h0, h1, h2, h3, ↓reduceDIte, ↓reduceIte, hm,
      show (1 : ℕ) ≠ 2 by omega, show (1 : ℕ) ≠ 0 by omega]
    have hfk : (⟨(gmwGateBase n wIn + 3 * k.val + 1 - gmwGateBase n wIn) / 3,
        by simp only [gmwOutBase, gmwGateBase] at h3 ⊢; omega⟩ : Fin C.size) = k := Fin.ext hd
    simp [hfk, hl]

/-- Each masked output wire `gmwOutWire` evaluates to `MPC.circuitFunctionality`. -/
theorem gmwExpectedVal_outWire (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut))
    (x : Fin n → BitString wIn) (r : Fin n) (j : Fin wOut) :
    gmwExpectedVal n wIn wOut C x (gmwOutWire n wIn wOut C r j) =
      MPC.circuitFunctionality n wIn wOut C x r j := by
  unfold gmwExpectedVal
  have h0 : ¬ gmwOutWire n wIn wOut C r j < n * wIn := by
    simp only [gmwOutWire, gmwOutBase, gmwGateBase]; omega
  have h1 : ¬ gmwOutWire n wIn wOut C r j < gmwZeroBarrier n wIn := by
    simp only [gmwOutWire, gmwOutBase, gmwGateBase, gmwZeroBarrier]; omega
  have h2 : gmwOutWire n wIn wOut C r j ≠ gmwZeroBarrier n wIn := by
    simp only [gmwOutWire, gmwOutBase, gmwGateBase, gmwZeroBarrier]; omega
  have h3 : ¬ gmwOutWire n wIn wOut C r j < gmwOutBase n wIn C := by
    simp only [gmwOutWire]; omega
  have h4 : gmwOutWire n wIn wOut C r j < gmwCapVal n wIn wOut C := by
    simp only [gmwOutWire, gmwCapVal]; omega
  have hsub : (⟨gmwOutWire n wIn wOut C r j - gmwOutBase n wIn C,
      by simp only [gmwCapVal] at h4; omega⟩ : Fin (n * wOut)) = finProdFinEquiv (r, j) :=
    Fin.ext (gmwOutWire_sub_outBase n wIn wOut C r j)
  simp only [h0, h1, h2, h3, h4, ↓reduceDIte, hsub]
  rfl

/-- Evaluating any wire operation prescribed by `gmwWireSpec` against consistent wire and input
values produces `gmwExpectedVal`. -/
theorem evalWireOp_eq_gmwExpectedVal {n wIn wOut : ℕ}
    {C : Circuit Boolean.signature (n * wIn) (n * wOut)} {a : AuthGMWState n}
    {x : Fin n → BitString wIn}
    (hin : ∀ i k b, a.inputVal (gmwInputWire n wIn i k) i = some b → x i k = b)
    (hw : ∀ w b, a.wires w = some b → b = gmwExpectedVal n wIn wOut C x w)
    {w : ℕ} {op : AuthGMWWireOp n} {v : Bool}
    (hspec : (w, op) ∈ gmwWireSpec n wIn wOut C) (heval : a.evalWireOp w op = some v) :
    v = gmwExpectedVal n wIn wOut C x w := by
  have hor : ∀ p q : Bool, ((p ^^ q) ^^ (p && q)) = (p || q) := by decide
  have hbin : ∀ (u₁ u₂ : ℕ) (f : Bool → Bool → Bool),
      (match a.wires u₁, a.wires u₂ with
        | some b₁, some b₂ => some (f b₁ b₂) | _, _ => none) = some v →
      v = f (gmwExpectedVal n wIn wOut C x u₁) (gmwExpectedVal n wIn wOut C x u₂) := by
    intro u₁ u₂ f h
    cases h1 : a.wires u₁ with
    | none => simp [h1] at h
    | some b₁ =>
      cases h2 : a.wires u₂ with
      | none => simp [h1, h2] at h
      | some b₂ =>
        simp only [h1, h2, Option.some.injEq] at h
        rw [← h, hw _ _ h1, hw _ _ h2]
  simp only [gmwWireSpec, List.mem_append, List.mem_map, List.mem_finRange, true_and,
    List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap] at hspec
  rcases hspec with ((⟨u, h⟩ | ((h | ⟨t, h⟩) | h)) | ⟨k, hk⟩) | ⟨u, h⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hidx :
        gmwInputWire n wIn (finProdFinEquiv.symm u).1 (finProdFinEquiv.symm u).2 = u.val := by
      simp only [gmwInputWire, Prod.mk.eta, Equiv.apply_symm_apply]
    simp only [AuthGMWState.evalWireOp] at heval
    have hxv := hin _ _ v (hidx.symm ▸ heval)
    rw [gmwExpectedVal_input, BitString.blocksEquiv_symm_apply, hxv]
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h.symm
    simp only [AuthGMWState.evalWireOp, Option.some.injEq] at heval
    rw [← heval, gmwExpectedVal_barrier n wIn wOut C x 0 (Nat.zero_le _)]
    rfl
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    rw [hbin _ _ (· ^^ ·) heval, gmwExpectedVal_barrier n wIn wOut C x t.val (Nat.le_of_lt t.isLt),
      gmwExpectedVal_input, gmwExpectedVal_barrier n wIn wOut C x (t.val + 1) t.isLt]
    simp [gmwBarrierVal, t.isLt]
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h.symm
    rw [hbin _ _ (· ^^ ·) heval, Bool.xor_self, gmwExpectedVal_zeroBarrier]
  · cases hline : C.program.lines k with
    | mk op' ws =>
      rw [hline] at hk
      have htr := C.program.trace_gate Boolean.interpretation (BitString.blocksEquiv.symm x) k
      rw [hline] at htr
      cases op' <;> simp only [gmwLinePairs, List.mem_cons, List.not_mem_nil, or_false] at hk
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hk
        simp only [AuthGMWState.evalWireOp, Option.some.injEq] at heval
        rw [← heval, gmwExpectedVal_gateOut, htr]
        rfl
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hk
        simp only [AuthGMWState.evalWireOp] at heval
        obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp heval
        rw [hw _ _ hb, gmwExpectedVal_wireId, gmwExpectedVal_gateOut, htr]
        rfl
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hk
        rw [hbin _ _ (· && ·) heval, gmwExpectedVal_wireId, gmwExpectedVal_wireId,
          gmwExpectedVal_gateOut, htr]
        rfl
      · have ⟨ha1, ha2⟩ := gmwExpectedVal_aux n wIn wOut C x k hline
        rcases hk with h | h | h <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        · rw [hbin _ _ (· ^^ ·) heval, gmwExpectedVal_wireId, gmwExpectedVal_wireId, ha1]
        · rw [hbin _ _ (· && ·) heval, gmwExpectedVal_wireId, gmwExpectedVal_wireId, ha2]
        · rw [hbin _ _ (· ^^ ·) heval, ha1, ha2, hor, gmwExpectedVal_gateOut, htr]
          rfl
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hpos : gmwOutBase n wIn C + u.val =
        gmwOutWire n wIn wOut C (finProdFinEquiv.symm u).1 (finProdFinEquiv.symm u).2 := by
      simp only [gmwOutWire, Prod.mk.eta, Equiv.apply_symm_apply]
    rw [hbin _ _ (· ^^ ·) heval, gmwExpectedVal_wireId, gmwExpectedVal_zeroBarrier,
      Bool.xor_false, hpos, gmwExpectedVal_outWire]
    simp only [MPC.circuitFunctionality, BitString.block_apply, Circuit.eval, Prod.mk.eta,
      Equiv.apply_symm_apply]
    rfl

/-! ### Hybrid protocol `maliciousGMWAuthHybrid` and `maliciousGMWAuthProtocol` -/

private def gmwInputBit {n wIn : ℕ} (i : Fin n) (x : BitString wIn) (w : ℕ) : Bool :=
  if h : w < n * wIn then
    if (finProdFinEquiv.symm ⟨w, h⟩).1 = i then x (finProdFinEquiv.symm ⟨w, h⟩).2 else false
  else false

private def gmwWireCmd {n wIn : ℕ} (i : Fin n) (x : BitString wIn) :
    ℕ × AuthGMWWireOp n → AuthGMWInput n
  | (w, .input owner) => .commitInput w owner (gmwInputBit i x w)
  | (w, .gate g) => .gate w g

private def gmwPartyCmds (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) (i : Fin n) (x : BitString wIn) :
    List (AuthGMWInput n) :=
  (gmwWireSpec n wIn wOut C).map (gmwWireCmd i x) ++
    (gmwOpenSpec n wIn wOut C).map fun p => .openTo p.1 p.2

private def sendAuthCmds {n : ℕ} (i : Fin n) :
    List (AuthGMWInput n) → ProbOracleComp (partySpec n (AuthGMWInput n) AuthGMWOutput) Unit
  | [] => pure ()
  | cmd :: rest => do
    let _ ← ProbOracleComp.query (spec := partySpec n (AuthGMWInput n) AuthGMWOutput) (i, cmd)
    sendAuthCmds i rest

private def applyAuthCmds {n : ℕ} (i : Fin n) (cmds : List (AuthGMWInput n))
    (s : AuthGMWState n) : AuthGMWState n :=
  cmds.foldl (fun st cmd => (st.onInput i cmd).2) s

private def pollOpenList {n : ℕ} (i : Fin n) :
    List ℕ → ProbOracleComp (partySpec n (AuthGMWInput n) AuthGMWOutput)
      (Option (SFEOutput (List Bool)))
  | [] => pure (some (.output []))
  | w :: ws => do
    let r ← ProbOracleComp.query (spec := partySpec n (AuthGMWInput n) AuthGMWOutput)
      (i, .queryOpen w)
    let rest ← pollOpenList i ws
    match r, rest with
    | some (.opened b), some (.output bs) => pure (some (.output (b :: bs)))
    | some .aborted, _ => pure (some .aborted)
    | _, some .aborted => pure (some .aborted)
    | _, _ => pure none

/-- Single-activation handler step of `maliciousGMWAuthHybrid`. -/
def maliciousGMWAuthHybridHandle (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut))
    (q : (Fin n × SFEInput (BitString wIn)) ⊕ Unit) :
    StateT (Fin n → Bool) (ProbOracleComp (partySpec n (AuthGMWInput n) AuthGMWOutput))
      (protocolSpec n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut)) Unit Unit q) :=
  match q with
  | .inl (i, .input x) => fun st =>
    if st i then
      pure (none, st)
    else do
      sendAuthCmds i (gmwPartyCmds n wIn wOut C i x)
      return (none, Function.update st i true)
  | .inl (i, .query) => fun st => do
    let res ← pollOpenList i (gmwPartyOpenWires n wIn wOut C i)
    let out := match res with
      | some (.output (_ :: bs)) => some (.output fun j : Fin wOut => bs.getD j.val false)
      | some .aborted => some .aborted
      | _ => none
    return (out, st)
  | .inr () => fun st => pure ((), st)

/-- Malicious `n`-party Boolean-circuit GMW hybrid protocol in the `fAuthGMW`-hybrid model.
Each honest party `i` maintains only its own `Bool` submission flag (strict honest-party
isolation) and uses no extra network channel (`Unit`). -/
@[expose] def maliciousGMWAuthHybrid (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) :
    HybridProtocol n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      Unit Unit (AuthGMWInput n) AuthGMWOutput := fun _ _ => {
  State := Fin n → Bool
  init := pure (fun _ => false)
  handle := maliciousGMWAuthHybridHandle n wIn wOut C
}

/-- Composed malicious `n`-party GMW protocol in the `fAuthGMW`-hybrid model. -/
@[expose] def maliciousGMWAuthProtocol (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) :=
  compose (maliciousGMWAuthHybrid n wIn wOut C) (fAuthGMW n (gmwCap n wIn wOut C)).toProtocol

private theorem queriesSatisfy_sendAuthCmds {n : ℕ} (i : Fin n) (cmds : List (AuthGMWInput n)) :
    OracleComp.QueriesSatisfy (Sum.elim (fun _ => False) (fun _ => True))
      (sendAuthCmds i cmds) := by
  induction cmds with
  | nil => exact OracleComp.QueriesSatisfy.pure _
  | cons _ _ ih => exact (OracleComp.QueriesSatisfy.query trivial).bind fun _ => ih

private theorem queriesSatisfy_pollOpenList {n : ℕ} (i : Fin n) (ws : List ℕ) :
    OracleComp.QueriesSatisfy (Sum.elim (fun _ => False) (fun _ => True))
      (pollOpenList i ws) := by
  induction ws with
  | nil => exact OracleComp.QueriesSatisfy.pure _
  | cons _ _ ih =>
    exact (OracleComp.QueriesSatisfy.query trivial).bind fun r =>
      ih.bind fun res => by
        rcases r with _ | (_ | _ | _) <;> rcases res with _ | (_ | _) <;>
          exact OracleComp.QueriesSatisfy.pure _

/-- Every activation of `maliciousGMWAuthHybridHandle` queries only `fAuthGMW` party ports and
samples no private coins. -/
theorem queriesSatisfy_maliciousGMWAuthHybridHandle (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut))
    (q : (Fin n × SFEInput (BitString wIn)) ⊕ Unit) (st : Fin n → Bool) :
    OracleComp.QueriesSatisfy (Sum.elim (fun _ => False) (fun _ => True))
      ((maliciousGMWAuthHybridHandle n wIn wOut C q).run st) := by
  rcases q with ⟨i, x⟩ | ⟨⟩
  · cases x with
    | input v =>
      dsimp only [maliciousGMWAuthHybridHandle, StateT.run]
      split_ifs
      · exact OracleComp.QueriesSatisfy.pure _
      · exact (queriesSatisfy_sendAuthCmds i _).bind fun _ => OracleComp.QueriesSatisfy.pure _
    | query =>
      dsimp only [maliciousGMWAuthHybridHandle, StateT.run]
      exact (queriesSatisfy_pollOpenList i _).bind fun res => by
        cases res <;> exact OracleComp.QueriesSatisfy.pure _
  · exact OracleComp.QueriesSatisfy.pure _

private theorem isQueryBounded_sendAuthCmds {n : ℕ} (i : Fin n) (cmds : List (AuthGMWInput n)) :
    OracleComp.IsQueryBounded (sendAuthCmds i cmds) cmds.length := by
  induction cmds with
  | nil => exact OracleComp.IsCostBounded.pure _ 0
  | cons cmd rest ih =>
    exact (OracleComp.IsCostBounded.bind (OracleComp.IsCostBounded.query _) fun _ => ih).mono
      (by simp [Nat.add_comm])

private theorem isQueryBounded_pollOpenList {n : ℕ} (i : Fin n) (ws : List ℕ) :
    OracleComp.IsQueryBounded (pollOpenList i ws) ws.length := by
  induction ws with
  | nil => exact OracleComp.IsCostBounded.pure _ 0
  | cons w rest ih =>
    refine (OracleComp.IsCostBounded.bind (OracleComp.IsCostBounded.query _) fun r =>
      OracleComp.IsCostBounded.bind ih fun res => (by
        rcases r with _ | (_ | _ | _) <;> rcases res with _ | (_ | _) <;>
          exact OracleComp.IsCostBounded.pure _ 0 :
        OracleComp.IsQueryBounded _ 0)).mono (by simp [Nat.add_comm])

/-- Constant per-activation oracle-call budget for `maliciousGMWAuthHybrid`. -/
def gmwHybridBudget (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) : ℕ :=
  max ((gmwWireSpec n wIn wOut C).length + (gmwOpenSpec n wIn wOut C).length) (wOut + 1)

/-- Every activation of `maliciousGMWAuthHybridHandle` issues at most `gmwHybridBudget n wIn wOut C`
oracle queries. -/
theorem isQueryBounded_maliciousGMWAuthHybridHandle (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut))
    (q : (Fin n × SFEInput (BitString wIn)) ⊕ Unit) (st : Fin n → Bool) :
    OracleComp.IsQueryBounded ((maliciousGMWAuthHybridHandle n wIn wOut C q).run st)
      (gmwHybridBudget n wIn wOut C) := by
  rcases q with ⟨i, x⟩ | ⟨⟩
  · cases x with
    | input v =>
      dsimp only [maliciousGMWAuthHybridHandle, StateT.run]
      split_ifs
      · exact OracleComp.IsCostBounded.pure _ _
      · have hlen : (gmwPartyCmds n wIn wOut C i v).length + 0 ≤ gmwHybridBudget n wIn wOut C := by
          simp only [gmwPartyCmds, List.length_append, List.length_map, Nat.add_zero,
            gmwHybridBudget]
          exact le_max_left _ _
        exact ((isQueryBounded_sendAuthCmds i _).bind fun _ =>
          OracleComp.IsCostBounded.pure _ 0).mono hlen
    | query =>
      dsimp only [maliciousGMWAuthHybridHandle, StateT.run]
      have hlen : (gmwPartyOpenWires n wIn wOut C i).length + 0 ≤ gmwHybridBudget n wIn wOut C := by
        simp only [gmwPartyOpenWires, List.length_cons, List.length_map, List.length_finRange,
          Nat.add_zero, gmwHybridBudget]
        exact le_max_right _ _
      exact ((isQueryBounded_pollOpenList i _).bind fun _ =>
        OracleComp.IsCostBounded.pure _ 0).mono hlen
  · exact OracleComp.IsCostBounded.pure _ _

/-- `maliciousGMWAuthHybrid` has constant call budget `gmwHybridBudget n wIn wOut C`. -/
theorem maliciousGMWAuthHybrid_polyBounded (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) :
    (maliciousGMWAuthHybrid n wIn wOut C).PolyBounded
      (Polynomial.C (gmwHybridBudget n wIn wOut C)) := by
  intro κ Cset
  rw [Polynomial.eval_C]
  exact ⟨OracleComp.IsCostBounded.pure _ _,
    fun q st => isQueryBounded_maliciousGMWAuthHybridHandle n wIn wOut C q st⟩

/-- `maliciousGMWAuthProtocol` is polynomially call-bounded. -/
theorem maliciousGMWAuthProtocol_polyBounded (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) :
    (maliciousGMWAuthProtocol n wIn wOut C).PolyBounded
      (Polynomial.C (gmwHybridBudget n wIn wOut C) + 1) := by
  have h := compose_polyBounded (maliciousGMWAuthHybrid_polyBounded n wIn wOut C)
    (fAuthGMW_polyBounded n (gmwCap n wIn wOut C))
  simpa [maliciousGMWAuthProtocol, mul_zero, add_zero] using h

/-! ### Finite-state straight-line simulator `maliciousGMWAuthSim` -/

/-- Bounded gate operation with wire indices in `Fin M`. -/
inductive FinGateOp (M : ℕ) : Type
  | const (b : Bool)
  | not (w₁ : Fin M)
  | xor (w₁ w₂ : Fin M)
  | and (w₁ w₂ : Fin M)
  deriving DecidableEq, Repr

/-- Bounded wire operation with wire indices in `Fin M`. -/
inductive FinWireOp (n M : ℕ) : Type
  | input (owner : Fin n)
  | gate (op : FinGateOp M)
  deriving DecidableEq, Repr

/-- Embed a bounded gate operation into `AuthGMWGateOp`. -/
@[expose] def FinGateOp.toGateOp {M : ℕ} : FinGateOp M → AuthGMWGateOp
  | .const b => .const b
  | .not w₁ => .not w₁.val
  | .xor w₁ w₂ => .xor w₁.val w₂.val
  | .and w₁ w₂ => .and w₁.val w₂.val

/-- Narrow an `AuthGMWGateOp` to `FinGateOp M` when all wire references lie below `M`. -/
@[expose] def FinGateOp.ofGateOp? (M : ℕ) : AuthGMWGateOp → Option (FinGateOp M)
  | .const b => some (.const b)
  | .not w₁ => if h : w₁ < M then some (.not ⟨w₁, h⟩) else none
  | .xor w₁ w₂ => if h : w₁ < M ∧ w₂ < M then some (.xor ⟨w₁, h.1⟩ ⟨w₂, h.2⟩) else none
  | .and w₁ w₂ => if h : w₁ < M ∧ w₂ < M then some (.and ⟨w₁, h.1⟩ ⟨w₂, h.2⟩) else none

/-- Embed a bounded wire operation into `AuthGMWWireOp n`. -/
@[expose] def FinWireOp.toWireOp {n M : ℕ} : FinWireOp n M → AuthGMWWireOp n
  | .input owner => .input owner
  | .gate op => .gate op.toGateOp

/-- Narrow an `AuthGMWWireOp n` to `FinWireOp n M` when all wire references lie below `M`. -/
@[expose] def FinWireOp.ofWireOp? {n : ℕ} (M : ℕ) : AuthGMWWireOp n → Option (FinWireOp n M)
  | .input owner => some (.input owner)
  | .gate op => (FinGateOp.ofGateOp? M op).map .gate

/-- Finite representation of `AuthGMWState n` with wire capacity `M`. -/
structure BoundedAuthState (n M : ℕ) : Type where
  /-- Defined logical wire values for `w : Fin M`. -/
  wires : Fin M → Option Bool := fun _ => none
  /-- Write-once input bits for `w : Fin M`. -/
  inputVal : Fin M → Fin n → Option Bool := fun _ _ => none
  /-- Write-once wire-defining votes for `w : Fin M`. -/
  wireCmd : Fin M → Fin n → Option (FinWireOp n M) := fun _ _ => none
  /-- Monotone opening votes for `w : Fin M`. -/
  openVote : Fin M → Fin n → Fin n → Bool := fun _ _ _ => false
  /-- Monotone opened flags for `w : Fin M`. -/
  opened : Fin M → Fin n → Bool := fun _ _ => false
  /-- Global abort flag. -/
  aborted : Bool := false

/-- Embed a `BoundedAuthState n M` into `AuthGMWState n` with capacity `M`. -/
@[expose] def BoundedAuthState.toAuthState {n M : ℕ} (b : BoundedAuthState n M) :
    AuthGMWState n where
  cap := M
  wires w := if h : w < M then b.wires ⟨w, h⟩ else none
  inputVal w j := if h : w < M then b.inputVal ⟨w, h⟩ j else none
  wireCmd w j := if h : w < M then (b.wireCmd ⟨w, h⟩ j).map FinWireOp.toWireOp else none
  openVote w r j := if h : w < M then b.openVote ⟨w, h⟩ r j else false
  opened w r := if h : w < M then b.opened ⟨w, h⟩ r else false
  aborted := b.aborted

/-- Project an `AuthGMWState n` to `BoundedAuthState n M` by restricting wires to `Fin M`. -/
@[expose] def BoundedAuthState.ofAuthState {n : ℕ} (M : ℕ) (s : AuthGMWState n) :
    BoundedAuthState n M where
  wires w := s.wires w.val
  inputVal w j := s.inputVal w.val j
  wireCmd w j := (s.wireCmd w.val j).bind (FinWireOp.ofWireOp? M)
  openVote w r j := s.openVote w.val r j
  opened w r := s.opened w.val r
  aborted := s.aborted

/-- Network queries exposed to the dummy adversary of `maliciousGMWAuthProtocol`. -/
abbrev GMWAuthRealQ (n wIn : ℕ) : Type :=
  RoutedNetQ n (SFEInput (BitString wIn)) (Unit ⊕ RoutedNetQ n (AuthGMWInput n) (AuthGMWBackQ n))

/-- Network replies exposed to the dummy adversary of `maliciousGMWAuthProtocol`. -/
abbrev GMWAuthRealR (n wOut : ℕ) : Type :=
  RoutedNetR (SFEOutput (BitString wOut)) (Unit ⊕ RoutedNetR AuthGMWOutput (AuthGMWBackR n))

/-- Network queries made by `maliciousGMWAuthSim` to `fsfe`. -/
abbrev GMWAuthIdealQ (n wIn : ℕ) : Type :=
  RoutedNetQ n (SFEInput (BitString wIn)) (SFEBackdoor n)

/-- Network replies received by `maliciousGMWAuthSim` from `fsfe`. -/
abbrev GMWAuthIdealR (n wOut : ℕ) : Type :=
  RoutedNetR (SFEOutput (BitString wOut)) (SFEBackdoorReply n)

/-- Synchronize honest parties' canonical votes and dummy `false` input commitments into `a`
according to `fsfe`'s `submitted` bitvector. -/
@[expose] def gmwSimSyncHonest {n wIn wOut : ℕ}
    (C : Circuit Boolean.signature (n * wIn) (n * wOut))
    (Cset : Finset (Fin n)) (submitted : Fin n → Bool) (a : AuthGMWState n) : AuthGMWState n where
  cap := a.cap
  wires := a.wires
  inputVal w j :=
    if j ∉ Cset ∧ submitted j = true then
      if h : w < n * wIn then
        if (finProdFinEquiv.symm ⟨w, h⟩).1 = j then some false else none
      else none
    else a.inputVal w j
  wireCmd w j :=
    if j ∉ Cset ∧ submitted j = true then gmwSpecOp n wIn wOut C w else a.wireCmd w j
  openVote w r j :=
    if j ∉ Cset ∧ submitted j = true then decide (w ∈ gmwPartyOpenWires n wIn wOut C r)
    else a.openVote w r j
  opened := a.opened
  aborted := a.aborted

/-- Poll `fsfe`'s backdoor status flags. -/
@[expose] def gmwPollSFEStatus {n wIn wOut : ℕ} :
    ProbOracleComp (netSpec (GMWAuthIdealQ n wIn) (GMWAuthIdealR n wOut)) (SFEStatus n) := do
  let r ← queryNet (NetQ := GMWAuthIdealQ n wIn) (NetR := GMWAuthIdealR n wOut) (.inr .query)
  match r with
  | .inr (.status st) => pure st
  | _ => pure ⟨fun _ => false, fun _ => false, false⟩

/-- Submit each corrupted party's extracted `BitString wIn` input to `fsfe`. -/
@[expose] def gmwSimFlushCorruptAux {n wIn wOut : ℕ} (Cset : Finset (Fin n))
    (a : AuthGMWState n) :
    List (Fin n) → ProbOracleComp (netSpec (GMWAuthIdealQ n wIn) (GMWAuthIdealR n wOut)) Unit
  | [] => pure ()
  | c :: cs => do
    if c ∈ Cset then
      let x : BitString wIn := fun k => (a.inputVal (gmwInputWire n wIn c k) c).getD false
      let _ ← queryNet (NetQ := GMWAuthIdealQ n wIn) (NetR := GMWAuthIdealR n wOut)
        (.inl (c, .input x))
      gmwSimFlushCorruptAux Cset a cs
    else
      gmwSimFlushCorruptAux Cset a cs

/-- Submit all corrupted parties' committed inputs from `a` to `fsfe`. -/
@[expose] def gmwSimFlushCorrupt {n wIn wOut : ℕ} (Cset : Finset (Fin n)) (a : AuthGMWState n) :
    ProbOracleComp (netSpec (GMWAuthIdealQ n wIn) (GMWAuthIdealR n wOut)) Unit :=
  gmwSimFlushCorruptAux Cset a (List.finRange n)

/-- Compute the simulated `queryOpen w` reply for a corrupted party `i ∈ Cset` when
`Cset ≠ Finset.univ`: `gmwZeroBarrier` yields `false`, masked output wires read party `i`'s
ideal output from `fsfe`, and unopened wires return `aborted` or `none`. -/
@[expose] def gmwSimCorruptOpenReply {n wIn wOut : ℕ}
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) (a : AuthGMWState n) (i : Fin n)
    (w : ℕ) : ProbOracleComp (netSpec (GMWAuthIdealQ n wIn) (GMWAuthIdealR n wOut))
      (Option AuthGMWOutput) :=
  if w < a.cap ∧ a.opened w i then
    if w = gmwZeroBarrier n wIn then
      pure (some (.opened false))
    else if h : gmwOutBase n wIn C ≤ w ∧ w < gmwCapVal n wIn wOut C then do
      let r ← queryNet (NetQ := GMWAuthIdealQ n wIn) (NetR := GMWAuthIdealR n wOut)
        (.inl (i, .query))
      let j := (finProdFinEquiv.symm (⟨w - gmwOutBase n wIn C,
        by simp only [gmwCapVal] at h; omega⟩ : Fin (n * wOut))).2
      match r with
      | .inl (some (.output y)) => pure (some (.opened (y j)))
      | _ => pure ((a.wires w).map .opened)
    else
      pure ((a.wires w).map .opened)
  else if a.aborted then
    pure (some .aborted)
  else
    pure none

/-- Straight-line finite-state UC simulator for `maliciousGMWAuthProtocol` against
`fsfe (MPC.circuitFunctionality n wIn wOut C)`. Its internal state is a `BoundedAuthState` of fixed
capacity `gmwCapVal n wIn wOut C` (independent of `κ`). -/
@[expose] def maliciousGMWAuthSim (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) :
    Adversary n (GMWAuthRealQ n wIn) (GMWAuthRealR n wOut)
      (GMWAuthIdealQ n wIn) (GMWAuthIdealR n wOut) := fun _ Cset => {
  State := BoundedAuthState n (gmwCapVal n wIn wOut C)
  init := pure {}
  handle q b :=
    let M := gmwCapVal n wIn wOut C
    if Cset = Finset.univ then
      match q with
      | .inl _ => pure (.inl none, b)
      | .inr (.inl ()) => pure (.inr (.inl ()), b)
      | .inr (.inr (.inl (i, x))) =>
        let (rep, a') := b.toAuthState.onInput i x
        pure (.inr (.inr (.inl rep)), BoundedAuthState.ofAuthState M a')
      | .inr (.inr (.inr bq)) =>
        let (rep, a') := b.toAuthState.onBackdoor bq
        pure (.inr (.inr (.inr rep)), BoundedAuthState.ofAuthState M a')
    else
      match q with
      | .inl _ => pure (.inl none, b)
      | .inr (.inl ()) => pure (.inr (.inl ()), b)
      | .inr (.inr (.inl (i, x))) =>
        if i ∈ Cset then do
          let st ← gmwPollSFEStatus
          let a₁ := gmwSimSyncHonest C Cset st.submitted b.toAuthState
          match x with
          | .queryOpen w => do
            let rep ← gmwSimCorruptOpenReply C a₁ i w
            return (.inr (.inr (.inl rep)), BoundedAuthState.ofAuthState M a₁)
          | _ =>
            let (rep, a₂) := a₁.onInput i x
            return (.inr (.inr (.inl rep)), BoundedAuthState.ofAuthState M a₂)
        else
          pure (.inr (.inr (.inl none)), b)
      | .inr (.inr (.inr bq)) => do
        let st ← gmwPollSFEStatus
        let a₁ := gmwSimSyncHonest C Cset st.submitted b.toAuthState
        match bq with
        | .abort => do
          let _ ← queryNet (NetQ := GMWAuthIdealQ n wIn) (NetR := GMWAuthIdealR n wOut)
            (.inr .abort)
          return (.inr (.inr (.inr .ack)),
            BoundedAuthState.ofAuthState M { a₁ with aborted := true })
        | .deliverOpen w r =>
          let (_, a₂) := a₁.onBackdoor (.deliverOpen w r)
          let sync : ProbOracleComp (netSpec (GMWAuthIdealQ n wIn) (GMWAuthIdealR n wOut)) Unit :=
            if a₂.opened w r && !a₁.opened w r then do
              gmwSimFlushCorrupt Cset a₁
              if r ∈ Cset ∨ (gmwPartyOpenWires n wIn wOut C r).all (a₂.opened · r) then do
                let _ ← queryNet (NetQ := GMWAuthIdealQ n wIn) (NetR := GMWAuthIdealR n wOut)
                  (.inr (.deliver r))
                pure ()
              else pure ()
            else pure ()
          do
            sync
            return (.inr (.inr (.inr .ack)), BoundedAuthState.ofAuthState M a₂)
        | _ =>
          let (rep, a₂) := a₁.onBackdoor bq
          return (.inr (.inr (.inr rep)), BoundedAuthState.ofAuthState M a₂)
}

private theorem isQueryBounded_gmwPollSFEStatus {n wIn wOut : ℕ} :
    OracleComp.IsQueryBounded (gmwPollSFEStatus (n := n) (wIn := wIn) (wOut := wOut)) 1 :=
  (OracleComp.IsCostBounded.bind (OracleComp.IsCostBounded.query _) fun r => by
    cases r <;> [exact OracleComp.IsCostBounded.pure _ 0;
      (rename_i br; cases br <;> exact OracleComp.IsCostBounded.pure _ 0)]).mono (by omega)

private theorem isQueryBounded_gmwSimFlushCorruptAux {n wIn wOut : ℕ}
    (Cset : Finset (Fin n)) (a : AuthGMWState n) (L : List (Fin n)) :
    OracleComp.IsQueryBounded (gmwSimFlushCorruptAux (wIn := wIn) (wOut := wOut) Cset a L)
      L.length := by
  induction L with
  | nil => exact OracleComp.IsCostBounded.pure _ 0
  | cons c cs ih =>
    dsimp only [gmwSimFlushCorruptAux]
    split_ifs
    · exact (OracleComp.IsCostBounded.bind (OracleComp.IsCostBounded.query _) fun _ => ih).mono
        (by simp [Nat.add_comm])
    · exact ih.mono (Nat.le_succ _)

/-- `maliciousGMWAuthSim` makes at most `n + 2` ideal queries per activation. -/
theorem maliciousGMWAuthSim_polyBounded (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) :
    (maliciousGMWAuthSim n wIn wOut C).PolyBounded (Polynomial.C (n + 2)) := by
  intro κ Cset
  rw [Polynomial.eval_C]
  refine ⟨OracleComp.IsCostBounded.pure _ _, fun q b => ?_⟩
  dsimp only [maliciousGMWAuthSim, StateT.run]
  split_ifs with huniv
  · rcases q with _ | ⟨⟨⟩ | ⟨⟨_, _⟩ | _⟩⟩ <;> exact OracleComp.IsCostBounded.pure _ _
  · rcases q with _ | ⟨⟨⟩ | ⟨⟨i, x⟩ | bq⟩⟩
    · exact OracleComp.IsCostBounded.pure _ _
    · exact OracleComp.IsCostBounded.pure _ _
    · dsimp only
      split_ifs
      · refine (isQueryBounded_gmwPollSFEStatus.bind fun st => ?_).mono (by omega : 1 + 1 ≤ n + 2)
        cases x with
        | queryOpen w =>
          refine (OracleComp.IsCostBounded.bind ?_ fun _ =>
            OracleComp.IsCostBounded.pure _ 0).mono (by omega : 1 + 0 ≤ 1)
          dsimp only [gmwSimCorruptOpenReply]
          split_ifs
          · exact OracleComp.IsCostBounded.pure _ 1
          · exact (OracleComp.IsCostBounded.bind (OracleComp.IsCostBounded.query _) fun r => by
              rcases r with (_ | (_ | _)) | _ <;> exact OracleComp.IsCostBounded.pure _ 0).mono
              (by omega)
          · exact OracleComp.IsCostBounded.pure _ 1
          · exact OracleComp.IsCostBounded.pure _ 1
          · exact OracleComp.IsCostBounded.pure _ 1
        | _ => exact OracleComp.IsCostBounded.pure _ 1
      · exact OracleComp.IsCostBounded.pure _ _
    · dsimp only
      refine (isQueryBounded_gmwPollSFEStatus.bind fun st => ?_).mono
        (by omega : 1 + (n + 1) ≤ n + 2)
      cases bq with
      | abort =>
        exact (OracleComp.IsCostBounded.bind (OracleComp.IsCostBounded.query _) fun _ =>
          OracleComp.IsCostBounded.pure _ 0).mono (by omega)
      | deliverOpen w r =>
        dsimp only
        refine (OracleComp.IsCostBounded.bind ?_ (fun _ =>
          OracleComp.IsCostBounded.pure _ 0)).mono (by omega : (n + 1) + 0 ≤ n + 1)
        set a₁ := gmwSimSyncHonest C Cset st.submitted b.toAuthState
        by_cases hflp : ((a₁.onBackdoor (.deliverOpen w r)).2.opened w r && !a₁.opened w r) = true
        · rw [ite_eq_left hflp]
          have hfl : OracleComp.IsQueryBounded
              (gmwSimFlushCorrupt (wIn := wIn) (wOut := wOut) Cset a₁) n := by
            simpa [gmwSimFlushCorrupt] using
              isQueryBounded_gmwSimFlushCorruptAux (wIn := wIn) (wOut := wOut)
                Cset a₁ (List.finRange n)
          refine (hfl.bind fun _ => ?_).mono (by omega : n + 1 ≤ n + 1)
          split_ifs
          · exact (OracleComp.IsCostBounded.bind (OracleComp.IsCostBounded.query _) fun _ =>
              OracleComp.IsCostBounded.pure _ 0).mono (by omega)
          · exact OracleComp.IsCostBounded.pure _ 1
        · rw [ite_eq_right hflp]
          exact OracleComp.IsCostBounded.pure _ (n + 1)
      | _ => exact OracleComp.IsCostBounded.pure _ (n + 1)

/-! ### `InBounds`, `BoundedAuthState` roundtrip, and `WireDeps` -/

/-- State invariant ensuring all active wire entries of `s : AuthGMWState n` lie strictly below `M`.
-/
structure AuthGMWState.InBounds {n : ℕ} (M : ℕ) (s : AuthGMWState n) : Prop where
  /-- State capacity equals `M`. -/
  cap_eq : s.cap = M
  /-- Wires at index `≥ M` are undefined. -/
  wires_ge : ∀ w, M ≤ w → s.wires w = none
  /-- Input bits at index `≥ M` are undefined. -/
  inputVal_ge : ∀ w j, M ≤ w → s.inputVal w j = none
  /-- Wire commands at index `≥ M` are undefined. -/
  wireCmd_ge : ∀ w j, M ≤ w → s.wireCmd w j = none
  /-- Every stored wire command references only wire IDs `< M`. -/
  wireCmd_op : ∀ w j op, s.wireCmd w j = some op → op.inBounds M = true
  /-- Open votes at index `≥ M` are `false`. -/
  openVote_ge : ∀ w r j, M ≤ w → s.openVote w r j = false
  /-- Opened flags at index `≥ M` are `false`. -/
  opened_ge : ∀ w r, M ≤ w → s.opened w r = false

/-- Every `FinWireOp n M` embeds into an `InBounds M` `AuthGMWWireOp n`. -/
theorem finWireOp_inBounds {n M : ℕ} (op : FinWireOp n M) :
    op.toWireOp.inBounds M = true := by
  cases op with
  | input _ => rfl
  | gate g => cases g <;> simp [FinWireOp.toWireOp, FinGateOp.toGateOp,
      AuthGMWWireOp.inBounds, AuthGMWGateOp.inBounds]

/-- `FinWireOp.ofWireOp? M` inverts `FinWireOp.toWireOp` on `InBounds M` wire operations. -/
theorem finWireOp_roundtrip {n M : ℕ} {op : AuthGMWWireOp n} (h : op.inBounds M = true) :
    (FinWireOp.ofWireOp? M op).map FinWireOp.toWireOp = some op := by
  cases op with
  | input _ => rfl
  | gate g =>
    cases g <;> simp only [AuthGMWWireOp.inBounds, AuthGMWGateOp.inBounds, decide_eq_true_eq] at h
    · rfl
    · simp [FinWireOp.ofWireOp?, FinGateOp.ofGateOp?, h, FinWireOp.toWireOp, FinGateOp.toGateOp]
    · simp [FinWireOp.ofWireOp?, FinGateOp.ofGateOp?, h.1, h.2, FinWireOp.toWireOp,
        FinGateOp.toGateOp]
    · simp [FinWireOp.ofWireOp?, FinGateOp.ofGateOp?, h.1, h.2, FinWireOp.toWireOp,
        FinGateOp.toGateOp]

/-- Every `BoundedAuthState n M` embeds as an `InBounds M` `AuthGMWState n`. -/
theorem BoundedAuthState.toAuthState_inBounds {n M : ℕ} (b : BoundedAuthState n M) :
    b.toAuthState.InBounds M where
  cap_eq := rfl
  wires_ge w hw := by simp [BoundedAuthState.toAuthState, Nat.not_lt.mpr hw]
  inputVal_ge w j hw := by simp [BoundedAuthState.toAuthState, Nat.not_lt.mpr hw]
  wireCmd_ge w j hw := by simp [BoundedAuthState.toAuthState, Nat.not_lt.mpr hw]
  wireCmd_op w j op hop := by
    simp only [BoundedAuthState.toAuthState] at hop
    split_ifs at hop with hw
    obtain ⟨fop, _, rfl⟩ := Option.map_eq_some_iff.mp hop
    exact finWireOp_inBounds fop
  openVote_ge w r j hw := by simp [BoundedAuthState.toAuthState, Nat.not_lt.mpr hw]
  opened_ge w r hw := by simp [BoundedAuthState.toAuthState, Nat.not_lt.mpr hw]

/-- `BoundedAuthState.toAuthState ∘ BoundedAuthState.ofAuthState` is the identity on `InBounds`
states. -/
theorem BoundedAuthState.toAuthState_ofAuthState {n M : ℕ} {s : AuthGMWState n}
    (hs : s.InBounds M) :
    (BoundedAuthState.ofAuthState M s).toAuthState = s := by
  obtain ⟨hcap, hwg, hig, hcg, hco, hovg, hog⟩ := hs
  cases s with | mk cap wires inputVal wireCmd openVote opened aborted =>
    dsimp only at hcap hwg hig hcg hco hovg hog
    subst hcap
    simp only [BoundedAuthState.toAuthState, BoundedAuthState.ofAuthState]
    congr 1
    · funext w; split_ifs with h <;> [rfl; exact (hwg w (Nat.le_of_not_lt h)).symm]
    · funext w j; split_ifs with h <;> [rfl; exact (hig w j (Nat.le_of_not_lt h)).symm]
    · funext w j
      split_ifs with h
      · cases hc : wireCmd w j with
        | none => rfl
        | some op => simpa [Option.bind_some] using finWireOp_roundtrip (hco w j op hc)
      · exact (hcg w j (Nat.le_of_not_lt h)).symm
    · funext w r j; split_ifs with h <;> [rfl; exact (hovg w r j (Nat.le_of_not_lt h)).symm]
    · funext w r; split_ifs with h <;> [rfl; exact (hog w r (Nat.le_of_not_lt h)).symm]

/-- `AuthGMWState.onInput` preserves `InBounds M`. -/
theorem AuthGMWState.InBounds.onInput {n M : ℕ} {s : AuthGMWState n} (hs : s.InBounds M)
    (i : Fin n) (x : AuthGMWInput n) : (s.onInput i x).2.InBounds M := by
  have hne : ∀ {w w' : ℕ}, w < s.cap → M ≤ w' → w' ≠ w := fun h1 h2 => by
    have := hs.cap_eq
    omega
  cases x with
  | commitInput w owner b =>
    dsimp only [AuthGMWState.onInput]
    split_ifs with h1 h2
    · refine ⟨hs.cap_eq, hs.wires_ge,
        fun w' j hw' => by simp [hne h1.1 hw', hs.inputVal_ge w' j hw'],
        fun w' j hw' => by simp [hne h1.1 hw', hs.wireCmd_ge w' j hw'],
        fun w' j op hop => ?_, hs.openVote_ge, hs.opened_ge⟩
      dsimp only at hop
      split_ifs at hop with hww
      · cases hop; rfl
      · exact hs.wireCmd_op w' j op hop
    · refine ⟨hs.cap_eq, hs.wires_ge, hs.inputVal_ge,
        fun w' j hw' => by simp [hne h1.1 hw', hs.wireCmd_ge w' j hw'],
        fun w' j op hop => ?_, hs.openVote_ge, hs.opened_ge⟩
      dsimp only at hop
      split_ifs at hop with hww
      · cases hop; rfl
      · exact hs.wireCmd_op w' j op hop
    · exact hs
  | gate w op =>
    dsimp only [AuthGMWState.onInput]
    split_ifs with h1
    · refine ⟨hs.cap_eq, hs.wires_ge, hs.inputVal_ge,
        fun w' j hw' => by simp [hne h1.1 hw', hs.wireCmd_ge w' j hw'],
        fun w' j op' hop' => ?_, hs.openVote_ge, hs.opened_ge⟩
      dsimp only at hop'
      split_ifs at hop' with hww
      · cases hop'; exact hs.cap_eq ▸ h1.2.1
      · exact hs.wireCmd_op w' j op' hop'
    · exact hs
  | openTo w r =>
    dsimp only [AuthGMWState.onInput]
    split_ifs with h1
    · exact ⟨hs.cap_eq, hs.wires_ge, hs.inputVal_ge, hs.wireCmd_ge, hs.wireCmd_op,
        fun w' r' j hw' => by simp [hne h1 hw', hs.openVote_ge w' r' j hw'], hs.opened_ge⟩
    · exact hs
  | queryWire _ | queryOpen _ =>
    dsimp only [AuthGMWState.onInput]
    split_ifs <;> exact hs

/-- `AuthGMWState.onBackdoor` preserves `InBounds M`. -/
theorem AuthGMWState.InBounds.onBackdoor {n M : ℕ} {s : AuthGMWState n} (hs : s.InBounds M)
    (bq : AuthGMWBackQ n) : (s.onBackdoor bq).2.InBounds M := by
  have hne : ∀ {w w' : ℕ}, w < s.cap → M ≤ w' → w' ≠ w := fun h1 h2 => by
    have := hs.cap_eq
    omega
  cases bq with
  | queryWire _ _ | queryOpen _ _ =>
    dsimp only [AuthGMWState.onBackdoor]
    split_ifs <;> exact hs
  | deliverWire w op =>
    dsimp only [AuthGMWState.onBackdoor]
    split_ifs with h
    · cases s.evalWireOp w op with
      | none => exact hs
      | some v =>
        exact ⟨hs.cap_eq, fun w' hw' => by simp [hne h.1 hw', hs.wires_ge w' hw'],
          hs.inputVal_ge, hs.wireCmd_ge, hs.wireCmd_op, hs.openVote_ge, hs.opened_ge⟩
    · exact hs
  | deliverOpen w r =>
    dsimp only [AuthGMWState.onBackdoor]
    split_ifs with h
    · exact ⟨hs.cap_eq, hs.wires_ge, hs.inputVal_ge, hs.wireCmd_ge, hs.wireCmd_op,
        hs.openVote_ge, fun w' r' hw' => by simp [hne h.1 hw', hs.opened_ge w' r' hw']⟩
    · exact hs
  | abort =>
    exact ⟨hs.cap_eq, hs.wires_ge, hs.inputVal_ge, hs.wireCmd_ge, hs.wireCmd_op,
      hs.openVote_ge, hs.opened_ge⟩

/-- `gmwSimSyncHonest` preserves `InBounds (gmwCapVal n wIn wOut C)`. -/
theorem gmwSimSyncHonest_inBounds {n wIn wOut : ℕ}
    {C : Circuit Boolean.signature (n * wIn) (n * wOut)} {Cset : Finset (Fin n)}
    {sub : Fin n → Bool} {a : AuthGMWState n} (ha : a.InBounds (gmwCapVal n wIn wOut C)) :
    (gmwSimSyncHonest C Cset sub a).InBounds (gmwCapVal n wIn wOut C) where
  cap_eq := ha.cap_eq
  wires_ge := ha.wires_ge
  inputVal_ge w j hw := by
    dsimp only [gmwSimSyncHonest]
    split_ifs with h1 h2
    · exfalso; exact absurd (gmwInputWire_lt_cap n wIn wOut C h2) (Nat.not_lt.mpr hw)
    · exfalso; exact absurd (gmwInputWire_lt_cap n wIn wOut C h2) (Nat.not_lt.mpr hw)
    · rfl
    · exact ha.inputVal_ge w j hw
  wireCmd_ge w j hw := by
    dsimp only [gmwSimSyncHonest]
    split_ifs
    · cases hop : gmwSpecOp n wIn wOut C w with
      | none => rfl
      | some op =>
        exact absurd (gmwWireSpec_inBounds (gmwSpecOp_eq_some_iff.mp hop)).1
          (Nat.not_lt.mpr hw)
    · exact ha.wireCmd_ge w j hw
  wireCmd_op w j op hop := by
    dsimp only [gmwSimSyncHonest] at hop
    split_ifs at hop
    · exact (gmwWireSpec_inBounds (gmwSpecOp_eq_some_iff.mp hop)).2
    · exact ha.wireCmd_op w j op hop
  openVote_ge w r j hw := by
    dsimp only [gmwSimSyncHonest]
    split_ifs
    · simp only [decide_eq_false_iff_not]
      intro hmem
      exact absurd (gmwPartyOpenWires_lt_cap hmem) (Nat.not_lt.mpr hw)
    · exact ha.openVote_ge w r j hw
  opened_ge := ha.opened_ge

/-- Wire dependency closure invariant: every defined wire comes from `gmwWireSpec`, its operands
are defined, and defined input wires have committed `inputVal` and locked `wireCmd`. -/
structure WireDeps (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) (a : AuthGMWState n) : Prop where
  /-- Every defined wire is specified in `gmwWireSpec` with defined dependencies and committed
  owner inputs. -/
  spec : ∀ w, (a.wires w).isSome = true → ∃ op, (w, op) ∈ gmwWireSpec n wIn wOut C ∧
    (∀ u ∈ op.deps, (a.wires u).isSome = true) ∧
    (∀ owner, op = .input owner →
      (a.inputVal w owner).isSome = true ∧ a.wireCmd w owner = some (.input owner))

private theorem WireDeps.barrier_le {n wIn wOut : ℕ}
    {C : Circuit Boolean.signature (n * wIn) (n * wOut)} {a : AuthGMWState n}
    (hd : WireDeps n wIn wOut C a) :
    ∀ t ≤ n * wIn, (a.wires (gmwBarrier n wIn t)).isSome = true →
      ∀ s < t, (a.wires s).isSome = true := by
  intro t ht hdef
  induction t with
  | zero => intro s hs; omega
  | succ t ih =>
    have hmem : (gmwBarrier n wIn (t + 1),
        AuthGMWWireOp.gate (.xor (gmwBarrier n wIn t) t)) ∈ gmwWireSpec n wIn wOut C := by
      simp only [gmwWireSpec, List.mem_append, List.mem_cons, List.mem_map, List.mem_finRange,
        true_and]
      exact Or.inl (Or.inl (Or.inr (Or.inl (Or.inr ⟨⟨t, by omega⟩, rfl⟩))))
    obtain ⟨op, hop, hdeps, _⟩ := hd.spec _ hdef
    have hop_eq := Option.some.inj
      ((gmwSpecOp_eq_some_iff.mpr hop).symm.trans (gmwSpecOp_eq_some_iff.mpr hmem))
    subst hop_eq
    intro s hs
    rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hlt | rfl
    · exact ih (Nat.le_of_lt ht) (hdeps _ (by simp [AuthGMWWireOp.deps])) s hlt
    · exact hdeps _ (by simp [AuthGMWWireOp.deps])

/-- Once any wire in `gmwPartyOpenWires` is defined under `WireDeps`, every party has committed
every input bit and locked its corresponding input command. -/
theorem WireDeps.allInputs_of_openWire {n wIn wOut : ℕ}
    {C : Circuit Boolean.signature (n * wIn) (n * wOut)} {a : AuthGMWState n}
    (hd : WireDeps n wIn wOut C a) {w : ℕ} {r : Fin n}
    (hopen : w ∈ gmwPartyOpenWires n wIn wOut C r) (hdef : (a.wires w).isSome = true) :
    ∀ (i : Fin n) (k : Fin wIn),
      (a.inputVal (gmwInputWire n wIn i k) i).isSome = true ∧
      a.wireCmd (gmwInputWire n wIn i k) i = some (.input i) := by
  have hzb : (a.wires (gmwZeroBarrier n wIn)).isSome = true := by
    rcases mem_gmwPartyOpenWires_iff.mp hopen with rfl | ⟨j, rfl⟩
    · exact hdef
    · obtain ⟨op, hop, hdeps, _⟩ := hd.spec _ hdef
      have hmem : (gmwOutWire n wIn wOut C r j,
          AuthGMWWireOp.gate (.xor (gmwWireId n wIn C.size (C.outputs (finProdFinEquiv (r, j))))
            (gmwZeroBarrier n wIn))) ∈ gmwWireSpec n wIn wOut C := by
        simp only [gmwWireSpec, gmwOutWire, List.mem_append, List.mem_map, List.mem_finRange,
          true_and]
        exact Or.inr ⟨finProdFinEquiv (r, j), rfl⟩
      have hop_eq := Option.some.inj
        ((gmwSpecOp_eq_some_iff.mpr hop).symm.trans (gmwSpecOp_eq_some_iff.mpr hmem))
      subst hop_eq
      exact hdeps (gmwZeroBarrier n wIn) (by simp [AuthGMWWireOp.deps])
  obtain ⟨op, hop, hdeps, _⟩ := hd.spec _ hzb
  have hzb_mem : (gmwZeroBarrier n wIn, AuthGMWWireOp.gate
      (.xor (gmwBarrier n wIn (n * wIn)) (gmwBarrier n wIn (n * wIn)))) ∈
      gmwWireSpec n wIn wOut C := by simp [gmwWireSpec]
  have hop_eq := Option.some.inj
    ((gmwSpecOp_eq_some_iff.mpr hop).symm.trans (gmwSpecOp_eq_some_iff.mpr hzb_mem))
  subst hop_eq
  have hb := hdeps (gmwBarrier n wIn (n * wIn)) (by simp [AuthGMWWireOp.deps])
  intro i k
  have hwi := hd.barrier_le (n * wIn) (le_refl _) hb (gmwInputWire n wIn i k)
    (finProdFinEquiv (i, k)).isLt
  obtain ⟨op', hop', _, hin⟩ := hd.spec _ hwi
  have hmem : (gmwInputWire n wIn i k, AuthGMWWireOp.input i) ∈ gmwWireSpec n wIn wOut C := by
    refine mem_gmwWireSpec_input_iff.mpr ⟨(finProdFinEquiv (i, k)).isLt, ?_⟩
    have hfin : (⟨gmwInputWire n wIn i k, (finProdFinEquiv (i, k)).isLt⟩ : Fin (n * wIn)) =
        finProdFinEquiv (i, k) := Fin.ext rfl
    rw [hfin, Equiv.symm_apply_apply]
  have hop'_eq := Option.some.inj
    ((gmwSpecOp_eq_some_iff.mpr hop').symm.trans (gmwSpecOp_eq_some_iff.mpr hmem))
  exact hin i hop'_eq

/-! ### Command-list laws and deterministic machine-step equations -/

private theorem applyAuthCmds_inBounds {n M : ℕ} (i : Fin n) (cmds : List (AuthGMWInput n))
    (s : AuthGMWState n) (hs : s.InBounds M) : (applyAuthCmds i cmds s).InBounds M := by
  induction cmds generalizing s with
  | nil => exact hs
  | cons cmd rest ih => exact ih _ (hs.onInput i cmd)

private theorem applyAuthCmds_wireList {n wIn : ℕ} (i : Fin n) (x : BitString wIn)
    (L : List (ℕ × AuthGMWWireOp n)) (s : AuthGMWState n)
    (hbnd : ∀ p ∈ L, p.1 < s.cap ∧ p.2.inBounds s.cap = true)
    (hnodup : (L.map Prod.fst).Nodup)
    (hfree : ∀ p ∈ L, s.wireCmd p.1 i = none) :
    let s' := applyAuthCmds i (L.map (gmwWireCmd i x)) s
    s'.cap = s.cap ∧ s'.wires = s.wires ∧ s'.openVote = s.openVote ∧
    s'.opened = s.opened ∧ s'.aborted = s.aborted ∧
    (∀ w j, s'.wireCmd w j =
      if j = i then match L.find? (·.1 == w) with | some p => some p.2 | none => s.wireCmd w i
      else s.wireCmd w j) ∧
    (∀ w j, s'.inputVal w j =
      if j = i then
        match L.find? (·.1 == w) with
        | some (_, .input owner) => if i = owner then some (gmwInputBit i x w) else s.inputVal w i
        | _ => s.inputVal w i
      else s.inputVal w j) := by
  induction L generalizing s with
  | nil => simp [applyAuthCmds]
  | cons hd rest ih =>
    obtain ⟨w₀, op₀⟩ := hd
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnodup
    obtain ⟨hnotmem, hnodup'⟩ := hnodup
    have hhd_bnd := hbnd (w₀, op₀) List.mem_cons_self
    have hhd_free := hfree (w₀, op₀) List.mem_cons_self
    let s₁ := (s.onInput i (gmwWireCmd i x (w₀, op₀))).2
    have hs₁ : s₁.cap = s.cap ∧ s₁.wires = s.wires ∧ s₁.openVote = s.openVote ∧
        s₁.opened = s.opened ∧ s₁.aborted = s.aborted ∧
        (∀ w j, s₁.wireCmd w j = if w = w₀ ∧ j = i then some op₀ else s.wireCmd w j) ∧
        (∀ w j, s₁.inputVal w j =
          match op₀ with
          | .input owner =>
            if i = owner ∧ w = w₀ ∧ j = owner then some (gmwInputBit i x w₀) else s.inputVal w j
          | .gate _ => s.inputVal w j) := by
      cases op₀ with
      | input owner =>
        have hif : w₀ < s.cap ∧ (s.wireCmd w₀ i).isNone = true :=
          ⟨hhd_bnd.1, by simp [hhd_free]⟩
        dsimp only [s₁, gmwWireCmd, AuthGMWState.onInput]
        rw [ite_eq_left hif]
        refine ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, fun w j => ?_⟩
        dsimp only
        by_cases hio : i = owner <;> simp [hio]
      | gate g =>
        have hif : w₀ < s.cap ∧ g.inBounds s.cap = true ∧ (s.wireCmd w₀ i).isNone = true :=
          ⟨hhd_bnd.1, hhd_bnd.2, by simp [hhd_free]⟩
        dsimp only [s₁, gmwWireCmd, AuthGMWState.onInput]
        rw [ite_eq_left hif]
        exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl⟩
    obtain ⟨hs1c, hs1w, hs1ov, hs1o, hs1ab, hs1cmd, hs1in⟩ := hs₁
    have ih' := ih s₁ (fun p hp => hs1c.symm ▸ hbnd p (List.mem_cons_of_mem _ hp)) hnodup'
      (fun p hp => by
        rw [hs1cmd]
        have hne : p.1 ≠ w₀ := fun heq => hnotmem ⟨p, hp, heq⟩
        simp [hne, hfree p (List.mem_cons_of_mem _ hp)])
    have hnone₀ : rest.find? (·.1 == w₀) = none := List.find?_eq_none.mpr fun p hp h =>
      hnotmem ⟨p, hp, beq_iff_eq.mp h⟩
    have hstep : applyAuthCmds i (((w₀, op₀) :: rest).map (gmwWireCmd i x)) s =
        applyAuthCmds i (rest.map (gmwWireCmd i x)) s₁ := rfl
    rw [hstep]
    obtain ⟨hc, hw, hov, ho, ha, hcmd, hin⟩ := ih'
    refine ⟨hc.trans hs1c, hw.trans hs1w, hov.trans hs1ov, ho.trans hs1o, ha.trans hs1ab,
      fun w j => ?_, fun w j => ?_⟩
    · rw [hcmd]
      by_cases hji : j = i
      · subst hji
        simp only [↓reduceIte, List.find?_cons]
        by_cases hww : w₀ = w
        · subst hww; simp [hnone₀, hs1cmd]
        · simp [beq_eq_false_iff_ne.mpr hww, hs1cmd, Ne.symm hww]
      · simp [hji, hs1cmd]
    · rw [hin]
      by_cases hji : j = i
      · subst hji
        simp only [↓reduceIte, List.find?_cons]
        by_cases hww : w₀ = w
        · subst hww
          simp only [beq_self_eq_true, hnone₀, hs1in]
          cases op₀ with
          | input owner => by_cases hio : j = owner <;> simp [hio]
          | gate _ => rfl
        · have hne_in : s₁.inputVal w j = s.inputVal w j := by
            rw [hs1in]
            cases op₀ with
            | input owner => simp [Ne.symm hww]
            | gate _ => rfl
          simp only [beq_eq_false_iff_ne.mpr hww, hne_in]
      · simp only [hji, ↓reduceIte, hs1in]
        cases op₀ with
        | input owner =>
          by_cases hio : i = owner
          · subst hio; simp [hji]
          · simp [hio]
        | gate _ => rfl

private theorem applyAuthCmds_openList {n : ℕ} (i : Fin n) (L : List (ℕ × Fin n))
    (s : AuthGMWState n) (hbnd : ∀ p ∈ L, p.1 < s.cap) :
    let s' := applyAuthCmds i (L.map fun p => AuthGMWInput.openTo p.1 p.2) s
    s'.cap = s.cap ∧ s'.wires = s.wires ∧ s'.inputVal = s.inputVal ∧ s'.wireCmd = s.wireCmd ∧
    s'.opened = s.opened ∧ s'.aborted = s.aborted ∧
    (∀ w r j, s'.openVote w r j = if j = i ∧ (w, r) ∈ L then true else s.openVote w r j) := by
  induction L generalizing s with
  | nil => simp [applyAuthCmds]
  | cons hd rest ih =>
    obtain ⟨w₀, r₀⟩ := hd
    have hlt := hbnd (w₀, r₀) List.mem_cons_self
    let s₁ := (s.onInput i (.openTo w₀ r₀)).2
    have hs₁ : s₁ = { s with openVote := fun w r j =>
        if w = w₀ ∧ r = r₀ ∧ j = i then true else s.openVote w r j } := by
      simp [s₁, AuthGMWState.onInput, hlt]
    have hstep : applyAuthCmds i (((w₀, r₀) :: rest).map fun p => AuthGMWInput.openTo p.1 p.2) s =
        applyAuthCmds i (rest.map fun p => AuthGMWInput.openTo p.1 p.2) s₁ := rfl
    rw [hstep]
    obtain ⟨hc, hw, hi, hcmd, ho, ha, hov⟩ :=
      ih s₁ (fun p hp => hs₁.symm ▸ hbnd p (List.mem_cons_of_mem _ hp))
    refine ⟨hc.trans (by rw [hs₁]), hw.trans (by rw [hs₁]), hi.trans (by rw [hs₁]),
      hcmd.trans (by rw [hs₁]), ho.trans (by rw [hs₁]), ha.trans (by rw [hs₁]), fun w r j => ?_⟩
    rw [hov, hs₁]
    dsimp only
    by_cases h1 : j = i ∧ (w, r) ∈ rest
    · simp [h1]
    · by_cases h2 : w = w₀ ∧ r = r₀ ∧ j = i
      · obtain ⟨rfl, rfl, rfl⟩ := h2
        simp
      · have hnot : ¬ (j = i ∧ (w, r) ∈ (w₀, r₀) :: rest) := by
          rintro ⟨rfl, hmem⟩
          rcases List.mem_cons.mp hmem with heq | hmem'
          · exact h2 ⟨(Prod.mk.inj heq).1, (Prod.mk.inj heq).2, rfl⟩
          · exact h1 ⟨rfl, hmem'⟩
        simp only [h1, h2, hnot, ↓reduceIte]

private theorem applyAuthCmds_gmwPartyCmds {n wIn wOut : ℕ}
    {C : Circuit Boolean.signature (n * wIn) (n * wOut)} (i : Fin n) (x : BitString wIn)
    {s : AuthGMWState n} (hcap : s.cap = gmwCapVal n wIn wOut C)
    (hfree : ∀ w, s.wireCmd w i = none) (hin0 : ∀ w, s.inputVal w i = none)
    (hov0 : ∀ w r, s.openVote w r i = false) :
    let s' := applyAuthCmds i (gmwPartyCmds n wIn wOut C i x) s
    s'.cap = s.cap ∧ s'.wires = s.wires ∧ s'.opened = s.opened ∧ s'.aborted = s.aborted ∧
    (∀ w j, s'.wireCmd w j = if j = i then gmwSpecOp n wIn wOut C w else s.wireCmd w j) ∧
    (∀ w j, s'.inputVal w j =
      if j = i then
        if h : w < n * wIn then
          if (finProdFinEquiv.symm ⟨w, h⟩).1 = i then some (x (finProdFinEquiv.symm ⟨w, h⟩).2)
          else none
        else none
      else s.inputVal w j) ∧
    (∀ w r j, s'.openVote w r j =
      if j = i then decide (w ∈ gmwPartyOpenWires n wIn wOut C r) else s.openVote w r j) := by
  obtain ⟨h1c, h1w, h1ov, h1o, h1ab, h1cmd, h1in⟩ := applyAuthCmds_wireList i x
    (gmwWireSpec n wIn wOut C) s (fun p hp => hcap ▸ gmwWireSpec_inBounds hp)
    (gmwWireSpec_nodup n wIn wOut C) (fun p _ => hfree p.1)
  set s₁ := applyAuthCmds i ((gmwWireSpec n wIn wOut C).map (gmwWireCmd i x)) s
  obtain ⟨h2c, h2w, h2in, h2cmd, h2o, h2ab, h2ov⟩ := applyAuthCmds_openList i
    (gmwOpenSpec n wIn wOut C) s₁ (fun p hp => (h1c.trans hcap).symm ▸ gmwOpenSpec_lt_cap hp)
  have hfold : applyAuthCmds i (gmwPartyCmds n wIn wOut C i x) s =
      applyAuthCmds i ((gmwOpenSpec n wIn wOut C).map fun p => AuthGMWInput.openTo p.1 p.2) s₁ := by
    simp [gmwPartyCmds, applyAuthCmds, s₁, List.foldl_append]
  rw [hfold]
  refine ⟨h2c.trans h1c, h2w.trans h1w, h2o.trans h1o, h2ab.trans h1ab,
    fun w j => ?_, fun w j => ?_, fun w r j => ?_⟩
  · rw [h2cmd, h1cmd]
    by_cases hji : j = i
    · subst hji
      simp only [↓reduceIte, gmwSpecOp]
      cases (gmwWireSpec n wIn wOut C).find? (·.1 == w) <;> simp [hfree]
    · simp [hji]
  · rw [h2in, h1in]
    by_cases hji : j = i
    · subst hji
      simp only [↓reduceIte]
      by_cases hw : w < n * wIn
      · have hspec := gmwSpecOp_eq_some_iff.mpr
          (mem_gmwWireSpec_input_iff (C := C).mpr ⟨hw, rfl⟩)
        obtain ⟨⟨pw, pop⟩, hfind, hp2⟩ := Option.map_eq_some_iff.mp hspec
        have hp1 : pw = w := beq_iff_eq.mp
          (List.find?_some (p := fun q : ℕ × AuthGMWWireOp n => q.1 == w) hfind)
        dsimp only at hp2
        subst hp1 hp2
        simp only [hfind, hw, ↓reduceDIte, gmwInputBit]
        by_cases ho : (finProdFinEquiv.symm ⟨pw, hw⟩).1 = j
        · rw [ite_eq_left ho.symm, ite_eq_left ho, ite_eq_left ho]
        · rw [ite_eq_right (Ne.symm ho), ite_eq_right ho, hin0]
      · simp only [hw, ↓reduceDIte]
        cases hfind : (gmwWireSpec n wIn wOut C).find? (·.1 == w) with
        | none => exact hin0 w
        | some p =>
          rcases p with ⟨pw, _ | owner⟩
          · have hp1 : pw = w := beq_iff_eq.mp
              (List.find?_some (p := fun q : ℕ × AuthGMWWireOp n => q.1 == w) hfind)
            have ⟨hlt, _⟩ := mem_gmwWireSpec_input_iff.mp
              (hp1 ▸ List.mem_of_find?_eq_some hfind)
            exact absurd hlt hw
          · exact hin0 w
    · simp [hji]
  · rw [h2ov, h1ov]
    by_cases hji : j = i
    · subst hji; simp [mem_gmwOpenSpec_iff, hov0]
    · simp [hji]

/-- Routed real-world interactive machine of `maliciousGMWAuthProtocol`. -/
abbrev gmwRealMachine (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) (κ : ℕ) (Cset : Finset (Fin n)) :=
  corruptRouter Cset (maliciousGMWAuthProtocol n wIn wOut C κ Cset)

/-- Routed ideal-world interactive machine executing `fsfe` with `maliciousGMWAuthSim`. -/
abbrev gmwIdealMachine (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) (κ : ℕ) (Cset : Finset (Fin n)) :=
  execMachine (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol
    (maliciousGMWAuthSim n wIn wOut C) κ Cset

/-- Output value returned by an honest party `i` when polling `queryOpen` on its open wires. -/
def gmwDecodedOpenOut (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) (i : Fin n)
    (a : AuthGMWState n) : Option (SFEOutput (BitString wOut)) :=
  if ∀ w ∈ gmwPartyOpenWires n wIn wOut C i, a.opened w i = true then
    some (.output fun j : Fin wOut => (a.wires (gmwOutWire n wIn wOut C i j)).getD false)
  else if a.aborted then
    some .aborted
  else
    none

/-- If every wire in `gmwPartyOpenWires n wIn wOut C i` is opened and every output wire holds
`y j`, then `gmwDecodedOpenOut` returns `some (.output y)`. -/
theorem gmwDecodedOpenOut_eq_output {n wIn wOut : ℕ}
    {C : Circuit Boolean.signature (n * wIn) (n * wOut)} {i : Fin n} {a : AuthGMWState n}
    {y : BitString wOut}
    (hall : ∀ w ∈ gmwPartyOpenWires n wIn wOut C i, a.opened w i = true)
    (hvals : ∀ j : Fin wOut, a.wires (gmwOutWire n wIn wOut C i j) = some (y j)) :
    gmwDecodedOpenOut n wIn wOut C i a = some (.output y) := by
  simp only [gmwDecodedOpenOut, ite_eq_left hall]
  congr 2
  funext j
  simp [hvals j]

/-- If some wire in `gmwPartyOpenWires n wIn wOut C i` is not yet opened, `gmwDecodedOpenOut`
returns `some .aborted` when aborted and `none` otherwise. -/
theorem gmwDecodedOpenOut_of_not_all {n wIn wOut : ℕ}
    {C : Circuit Boolean.signature (n * wIn) (n * wOut)} {i : Fin n} {a : AuthGMWState n}
    (hnot : ¬ ∀ w ∈ gmwPartyOpenWires n wIn wOut C i, a.opened w i = true) :
    gmwDecodedOpenOut n wIn wOut C i a = if a.aborted then some .aborted else none := by
  simp only [gmwDecodedOpenOut, hnot, ↓reduceIte]

private theorem runFrom_sendAuthCmds {n : ℕ} {cap : ℕ → ℕ} (κ : ℕ) (Cset : Finset (Fin n))
    {i : Fin n} (hi : i ∉ Cset) (cmds : List (AuthGMWInput n)) (a : AuthGMWState n) :
    (corruptRouter Cset ((fAuthGMW n cap).toProtocol κ Cset)).runFrom
      (liftParty (sendAuthCmds i cmds)) a = pure ((), applyAuthCmds i cmds a) := by
  induction cmds generalizing a with
  | nil => rfl
  | cons cmd rest ih =>
    simp only [sendAuthCmds, applyAuthCmds, List.foldl_cons]
    uc_norm [corruptRouter_handle_inl_of_notMem _ _ hi]
    exact ih (a.onInput i cmd).2

private theorem runFrom_sendAuthCmds_mem {n : ℕ} {cap : ℕ → ℕ} (κ : ℕ) (Cset : Finset (Fin n))
    {i : Fin n} (hi : i ∈ Cset) (cmds : List (AuthGMWInput n)) (a : AuthGMWState n) :
    (corruptRouter Cset ((fAuthGMW n cap).toProtocol κ Cset)).runFrom
      (liftParty (sendAuthCmds i cmds)) a = pure ((), a) := by
  induction cmds with
  | nil => rfl
  | cons cmd rest ih =>
    simp only [sendAuthCmds]
    uc_norm [corruptRouter_handle_inl_of_mem _ _ hi]
    exact ih

private theorem runFrom_pollOpenList {n : ℕ} {cap : ℕ → ℕ} (κ : ℕ) (Cset : Finset (Fin n))
    {i : Fin n} (hi : i ∉ Cset) (ws : List ℕ) (a : AuthGMWState n)
    (hbnd : ∀ w ∈ ws, w < a.cap) (hdef : ∀ w ∈ ws, a.opened w i = true → (a.wires w).isSome) :
    (corruptRouter Cset ((fAuthGMW n cap).toProtocol κ Cset)).runFrom
      (liftParty (pollOpenList i ws)) a =
      pure (
        if ∀ w ∈ ws, a.opened w i = true then
          some (.output (ws.map fun w => (a.wires w).getD false))
        else if a.aborted then some .aborted
        else none,
        a) := by
  induction ws with
  | nil => rfl
  | cons w rest ih =>
    have hw_lt : w < a.cap := hbnd w List.mem_cons_self
    have ih' := ih (fun u hu => hbnd u (List.mem_cons_of_mem _ hu))
      (fun u hu => hdef u (List.mem_cons_of_mem _ hu))
    simp only [pollOpenList]
    uc_norm [corruptRouter_handle_inl_of_notMem _ _ hi]
    have hq : (((fAuthGMW n cap).toProtocol κ Cset).handle (.inl (i, .queryOpen w))).run a =
        pure (a.onInput i (.queryOpen w)) := rfl
    erw [hq, pure_bind]
    by_cases hop : a.opened w i = true
    · obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hdef w List.mem_cons_self hop)
      have hstep : a.onInput i (.queryOpen w) = (some (.opened b), a) := by
        simp [AuthGMWState.onInput, hw_lt, hop, hb]
      rw [hstep]
      uc_norm [ih']
      by_cases hrest : ∀ u ∈ rest, a.opened u i = true
      · have hall : ∀ u ∈ w :: rest, a.opened u i = true :=
          List.forall_mem_cons.mpr ⟨hop, hrest⟩
        rw [ite_eq_left hrest, ite_eq_left hall]
        simp only [hb, Option.getD_some, List.map_cons]
        uc_norm
      · have hnot : ¬ ∀ u ∈ w :: rest, a.opened u i = true := fun h =>
          hrest fun u hu => h u (List.mem_cons_of_mem _ hu)
        rw [ite_eq_right hrest, ite_eq_right hnot]
        cases a.aborted <;> uc_norm
    · have hnot : ¬ ∀ u ∈ w :: rest, a.opened u i = true := fun h =>
        hop (h w List.mem_cons_self)
      by_cases hab : a.aborted = true
      · have hstep : a.onInput i (.queryOpen w) = (some .aborted, a) := by
          simp [AuthGMWState.onInput, hw_lt, hop, hab]
        rw [hstep]
        uc_norm [ih']
        erw [ite_eq_right hnot, ite_eq_left hab]
        rfl
      · have hstep : a.onInput i (.queryOpen w) = (none, a) := by
          simp [AuthGMWState.onInput, hw_lt, hop, hab]
        rw [hstep]
        uc_norm [ih']
        by_cases hrest : ∀ u ∈ rest, a.opened u i = true
        · rw [ite_eq_left hrest, ite_eq_right hnot, ite_eq_right hab]
          uc_norm
        · rw [ite_eq_right hrest, ite_eq_right hnot, ite_eq_right hab]
          uc_norm

private theorem runFrom_pollOpenList_mem {n : ℕ} {cap : ℕ → ℕ} (κ : ℕ) (Cset : Finset (Fin n))
    {i : Fin n} (hi : i ∈ Cset) (ws : List ℕ) (a : AuthGMWState n) :
    (corruptRouter Cset ((fAuthGMW n cap).toProtocol κ Cset)).runFrom
      (liftParty (pollOpenList i ws)) a =
      pure (if ws = [] then some (.output []) else none, a) := by
  induction ws with
  | nil => rfl
  | cons w rest ih =>
    simp only [pollOpenList]
    uc_norm [corruptRouter_handle_inl_of_mem _ _ hi, ih]
    by_cases hnil : rest = [] <;> simp only [hnil, List.cons_ne_nil, ↓reduceIte] <;> uc_norm

/-- Constructs a `gmwRealMachine` state from party submission flags and an `fAuthGMW` state. -/
noncomputable def gmwRealState {n wIn wOut : ℕ}
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) (κ : ℕ) (Cset : Finset (Fin n))
    (st : Fin n → Bool) (a : AuthGMWState n) :
    (gmwRealMachine n wIn wOut C κ Cset).State :=
  (st, a)

/-- Initial state of `gmwRealMachine`. -/
theorem gmwRealMachine_init {n wIn wOut : ℕ}
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) (κ : ℕ) (Cset : Finset (Fin n)) :
    (gmwRealMachine n wIn wOut C κ Cset).init =
      pure (gmwRealState C κ Cset (fun _ : Fin n => false) { cap := gmwCapVal n wIn wOut C }) := by
  dsimp only [gmwRealMachine, gmwRealState, corruptRouter, maliciousGMWAuthProtocol, compose,
    Machine.comp, hybridWrap, hybridWrapWith, maliciousGMWAuthHybrid, IdealFunctionality.toProtocol,
    fAuthGMW, gmwCap]
  simp only [pure_bind]

/-- Initial state of `gmwIdealMachine`. -/
theorem gmwIdealMachine_init {n wIn wOut : ℕ}
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) (κ : ℕ) (Cset : Finset (Fin n)) :
    (gmwIdealMachine n wIn wOut C κ Cset).init = pure ({}, {}) := by
  dsimp only [gmwIdealMachine, execMachine, Machine.link, Machine.comp, corruptRouter,
    liftAdversary, Machine.liftRight, IdealFunctionality.toProtocol, fsfe, maliciousGMWAuthSim]
  simp only [pure_bind]

/-- Polling `gmwPollSFEStatus` against `fsfe` returns `sfe.status` without mutating state. -/
theorem runFrom_gmwPollSFEStatus {n wIn wOut : ℕ}
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) (κ : ℕ) (Cset : Finset (Fin n))
    (sfe : SFEState n (BitString wIn)) :
    (corruptRouter Cset ((fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol κ Cset)).runFrom
      (liftNet (gmwPollSFEStatus (n := n) (wIn := wIn) (wOut := wOut))) sfe =
      pure (sfe.status, sfe) := by
  dsimp only [gmwPollSFEStatus, liftNet]
  uc_norm

/-- Flushing corrupted inputs from `a` into `fsfe` populates every corrupted party in `L` that has
not yet submitted. -/
private theorem runFrom_gmwSimFlushCorruptAux {n wIn wOut : ℕ}
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) (κ : ℕ) (Cset : Finset (Fin n))
    (a : AuthGMWState n) (L : List (Fin n)) (sfe : SFEState n (BitString wIn)) :
    (corruptRouter Cset ((fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol κ Cset)).runFrom
      (liftNet (gmwSimFlushCorruptAux (wIn := wIn) (wOut := wOut) Cset a L)) sfe =
      pure ((), { sfe with
        inputs := fun i =>
          if (sfe.inputs i).isSome then sfe.inputs i
          else if i ∈ Cset ∧ i ∈ L then
            some (fun k => (a.inputVal (gmwInputWire n wIn i k) i).getD false)
          else none }) := by
  induction L generalizing sfe with
  | nil =>
    dsimp only [gmwSimFlushCorruptAux, liftNet]
    uc_norm
    congr 2
    cases sfe with | mk ins del ab =>
      congr 1
      funext i
      cases h : ins i <;> simp [h]
  | cons c cs ih =>
    dsimp only [gmwSimFlushCorruptAux]
    split_ifs with hc
    · dsimp only [liftNet, queryNet] at ih ⊢
      uc_norm [corruptRouter_fsfe_handle_inl_run _ _ hc, ih]
      let f := MPC.circuitFunctionality n wIn wOut C
      let xc : BitString wIn := fun k => (a.inputVal (gmwInputWire n wIn c k) c).getD false
      congr 2
      have hupd : ∀ i,
          (if ((SFEState.input f c (.input xc) sfe).2.inputs i).isSome then
            (SFEState.input f c (.input xc) sfe).2.inputs i
          else if i ∈ Cset ∧ i ∈ cs then
            some (fun k => (a.inputVal (gmwInputWire n wIn i k) i).getD false)
          else none) =
          (if (sfe.inputs i).isSome then sfe.inputs i
          else if i ∈ Cset ∧ i ∈ c :: cs then
            some (fun k => (a.inputVal (gmwInputWire n wIn i k) i).getD false)
          else none) := fun i => by
        simp only [SFEState.input]
        by_cases hcn : (sfe.inputs c).isNone = true
        · simp only [hcn, ↓reduceIte]
          by_cases hic : i = c
          · subst hic
            simp [Option.isNone_iff_eq_none.mp hcn, hc, xc]
          · simp [hic]
        · simp only [eq_false hcn, ↓reduceIte]
          by_cases hic : i = c
          · subst hic
            cases h : sfe.inputs i with
            | none => simp [h] at hcn
            | some _ => simp
          · simp [hic]
      have hda : (SFEState.input f c (.input xc) sfe).2.delivered = sfe.delivered ∧
          (SFEState.input f c (.input xc) sfe).2.aborted = sfe.aborted := by
        dsimp only [SFEState.input]
        split_ifs <;> exact ⟨rfl, rfl⟩
      cases h2 : (SFEState.input f c (.input xc) sfe).2
      rw [h2] at hda
      obtain ⟨hd, hab⟩ := hda
      cases sfe
      dsimp only at hd hab ⊢
      subst hd hab
      congr 1
      funext i
      simpa only [h2] using hupd i
    · rw [ih]
      congr 2
      cases sfe with | mk ins del ab =>
        congr 1
        funext i
        by_cases hic : i = c <;> simp [hic, hc]

/-- Ideal SFE state produced by flushing all corrupted parties' committed inputs from `a`. -/
@[expose] def gmwFlushedState {n wIn : ℕ} (Cset : Finset (Fin n)) (a : AuthGMWState n)
    (sfe : SFEState n (BitString wIn)) : SFEState n (BitString wIn) :=
  { sfe with
    inputs := fun i =>
      if (sfe.inputs i).isSome then sfe.inputs i
      else if i ∈ Cset ∧ i ∈ List.finRange n then
        some (fun k => (a.inputVal (gmwInputWire n wIn i k) i).getD false)
      else none }

/-- Running `gmwSimFlushCorrupt` against `fsfe` transitions `sfe` to `gmwFlushedState`. -/
theorem runFrom_gmwSimFlushCorrupt {n wIn wOut : ℕ}
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) (κ : ℕ) (Cset : Finset (Fin n))
    (a : AuthGMWState n) (sfe : SFEState n (BitString wIn)) :
    (corruptRouter Cset ((fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol κ Cset)).runFrom
      (liftNet (gmwSimFlushCorrupt (wIn := wIn) (wOut := wOut) Cset a)) sfe =
      pure ((), gmwFlushedState Cset a sfe) :=
  runFrom_gmwSimFlushCorruptAux C κ Cset a (List.finRange n) sfe

/-- `gmwFlushedState` leaves every honest party's ideal input slot unchanged. -/
theorem gmwFlushedState_inputs_honest {n wIn : ℕ} (Cset : Finset (Fin n)) (a : AuthGMWState n)
    (sfe : SFEState n (BitString wIn)) {h : Fin n} (hh : h ∉ Cset) :
    (gmwFlushedState Cset a sfe).inputs h = sfe.inputs h := by
  dsimp only [gmwFlushedState]
  cases sfe.inputs h <;> simp [hh]

/-- `gmwFlushedState` preserves an already-submitted corrupted party's ideal input and otherwise
fills it from `a`'s committed input wire values. -/
theorem gmwFlushedState_inputs_corrupt {n wIn : ℕ} (Cset : Finset (Fin n)) (a : AuthGMWState n)
    (sfe : SFEState n (BitString wIn)) {c : Fin n} (hc : c ∈ Cset) :
    (gmwFlushedState Cset a sfe).inputs c =
      (sfe.inputs c).or (some (fun k => (a.inputVal (gmwInputWire n wIn c k) c).getD false)) := by
  dsimp only [gmwFlushedState]
  cases sfe.inputs c <;> simp [hc]

/-- If every honest party has submitted, `gmwFlushedState` has all parties submitted. -/
theorem gmwFlushedState_allSubmitted {n wIn : ℕ} (Cset : Finset (Fin n)) (a : AuthGMWState n)
    (sfe : SFEState n (BitString wIn))
    (hhon : ∀ h ∉ Cset, (sfe.inputs h).isSome = true) :
    (gmwFlushedState Cset a sfe).allSubmitted = true := by
  simp only [SFEState.allSubmitted, decide_eq_true_eq]
  intro i
  by_cases hi : i ∈ Cset
  · rw [gmwFlushedState_inputs_corrupt Cset a sfe hi]
    cases sfe.inputs i <;> rfl
  · rw [gmwFlushedState_inputs_honest Cset a sfe hi]
    exact hhon i hi

/-- Party-port query to a corrupted party on `gmwRealMachine` is a no-op returning `none`. -/
theorem gmwRealMachine_handle_inl_mem {n wIn wOut : ℕ}
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) (κ : ℕ) (Cset : Finset (Fin n))
    {i : Fin n} (hi : i ∈ Cset) (x : SFEInput (BitString wIn))
    (st : Fin n → Bool) (a : AuthGMWState n) :
    ((gmwRealMachine n wIn wOut C κ Cset).handle (.inl (i, x))).run
        (gmwRealState C κ Cset st a) =
      pure (none, gmwRealState C κ Cset st a) := by
  dsimp only [gmwRealMachine, gmwRealState]
  rw [corruptRouter_handle_inl_of_mem _ _ hi]
  rfl

/-- Party-port query to a corrupted party on `gmwIdealMachine` is a no-op returning `none`. -/
theorem gmwIdealMachine_handle_inl_mem {n wIn wOut : ℕ}
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) (κ : ℕ) (Cset : Finset (Fin n))
    {i : Fin n} (hi : i ∈ Cset) (x : SFEInput (BitString wIn))
    (b : BoundedAuthState n (gmwCapVal n wIn wOut C)) (sfe : SFEState n (BitString wIn)) :
    ((gmwIdealMachine n wIn wOut C κ Cset).handle (.inl (i, x))).run (b, sfe) =
      pure (none, (b, sfe)) := by
  erw [execMachine_handle_inl_of_mem _ _ _ _ hi]
  rfl

/-- Party-port query to an honest party on `gmwIdealMachine` steps `SFEState.input`. -/
theorem gmwIdealMachine_handle_inl_notMem {n wIn wOut : ℕ}
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) (κ : ℕ) (Cset : Finset (Fin n))
    {i : Fin n} (hi : i ∉ Cset) (x : SFEInput (BitString wIn))
    (b : BoundedAuthState n (gmwCapVal n wIn wOut C)) (sfe : SFEState n (BitString wIn)) :
    ((gmwIdealMachine n wIn wOut C κ Cset).handle (.inl (i, x))).run (b, sfe) =
      pure ((SFEState.input (MPC.circuitFunctionality n wIn wOut C) i x sfe).1,
        (b, (SFEState.input (MPC.circuitFunctionality n wIn wOut C) i x sfe).2)) := by
  erw [execMachine_handle_inl_of_notMem _ _ _ _ hi]
  change (fun ((r, sfe') : Option (SFEOutput (BitString wOut)) × SFEState n (BitString wIn)) =>
    (r, (b, sfe'))) <$>
      (pure (SFEState.input (MPC.circuitFunctionality n wIn wOut C) i x sfe) :
        ProbOracleComp OracleSpec.empty _) = _
  rw [map_pure]

/-- Adversary-port step on `gmwIdealMachine` runs `maliciousGMWAuthSim` against `fsfe`. -/
theorem gmwIdealMachine_handle_inr {n wIn wOut : ℕ}
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) (κ : ℕ) (Cset : Finset (Fin n))
    (q : GMWAuthRealQ n wIn)
    (b : BoundedAuthState n (gmwCapVal n wIn wOut C)) (sfe : SFEState n (BitString wIn)) :
    ((gmwIdealMachine n wIn wOut C κ Cset).handle (.inr q)).run (b, sfe) =
      (fun (((r, sA), sP) :
          (GMWAuthRealR n wOut × BoundedAuthState n (gmwCapVal n wIn wOut C)) ×
            SFEState n (BitString wIn)) =>
        (r, (sA, sP))) <$>
        (corruptRouter Cset
          ((fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol κ Cset)).runFrom
          (liftNet (((maliciousGMWAuthSim n wIn wOut C κ Cset).handle q).run b)) sfe := rfl

private theorem gmwRealMachine_handle_inl_notMem {n wIn wOut : ℕ}
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) (κ : ℕ) (Cset : Finset (Fin n))
    {i : Fin n} (hi : i ∉ Cset) (x : SFEInput (BitString wIn))
    (st : Fin n → Bool) (a : AuthGMWState n) :
    ((gmwRealMachine n wIn wOut C κ Cset).handle (.inl (i, x))).run
        (gmwRealState C κ Cset st a) =
      (fun (((r, st'), a') :
          (Option (SFEOutput (BitString wOut)) × (Fin n → Bool)) × AuthGMWState n) =>
        (r, gmwRealState C κ Cset st' a')) <$>
        (corruptRouter Cset ((fAuthGMW n (gmwCap n wIn wOut C)).toProtocol κ Cset)).runFrom
          (liftParty (((maliciousGMWAuthHybrid n wIn wOut C κ Cset).handle (.inl (i, x))).run st))
          a := by
  dsimp only [gmwRealMachine, gmwRealState]
  erw [corruptRouter_handle_inl_of_notMem _ _ hi]
  rfl

/-- Honest party `i ∉ Cset` submitting `.input x` on `gmwRealMachine`: ignored if `st i = true`,
otherwise marks `st i := true` and records all wire commands, input bits, and open votes in
`fAuthGMW`. -/
theorem gmwRealMachine_handle_inl_notMem_input {n wIn wOut : ℕ}
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) (κ : ℕ) (Cset : Finset (Fin n))
    {i : Fin n} (hi : i ∉ Cset) (x : BitString wIn) (st : Fin n → Bool) (a : AuthGMWState n)
    (hcap : a.cap = gmwCapVal n wIn wOut C)
    (hfree : st i = false → ∀ w, a.wireCmd w i = none)
    (hin0 : st i = false → ∀ w, a.inputVal w i = none)
    (hov0 : st i = false → ∀ w r, a.openVote w r i = false) :
    ∃ a', ((gmwRealMachine n wIn wOut C κ Cset).handle (.inl (i, .input x))).run
          (gmwRealState C κ Cset st a) =
        pure (none, gmwRealState C κ Cset (if st i then st else Function.update st i true) a') ∧
      (st i = true → a' = a) ∧
      (st i = false →
        a'.cap = a.cap ∧ a'.wires = a.wires ∧ a'.opened = a.opened ∧ a'.aborted = a.aborted ∧
        (a.InBounds (gmwCapVal n wIn wOut C) → a'.InBounds (gmwCapVal n wIn wOut C)) ∧
        (∀ w j, a'.wireCmd w j = if j = i then gmwSpecOp n wIn wOut C w else a.wireCmd w j) ∧
        (∀ w j, a'.inputVal w j =
          if j = i then
            if h : w < n * wIn then
              if (finProdFinEquiv.symm ⟨w, h⟩).1 = i then some (x (finProdFinEquiv.symm ⟨w, h⟩).2)
              else none
            else none
          else a.inputVal w j) ∧
        (∀ w r j, a'.openVote w r j =
          if j = i then decide (w ∈ gmwPartyOpenWires n wIn wOut C r) else a.openVote w r j)) := by
  by_cases hst : st i = true
  · refine ⟨a, ?_, fun _ => rfl, fun hf => by simp [hst] at hf⟩
    rw [gmwRealMachine_handle_inl_notMem C κ Cset hi (.input x) st a]
    dsimp only [maliciousGMWAuthHybrid, maliciousGMWAuthHybridHandle, StateT.run]
    simp only [hst, ↓reduceIte]
    uc_norm
  · have hstf : st i = false := Bool.eq_false_iff.mpr hst
    refine ⟨applyAuthCmds i (gmwPartyCmds n wIn wOut C i x) a, ?_, fun ht => by simp [hstf] at ht,
      fun _ => ?_⟩
    · rw [gmwRealMachine_handle_inl_notMem C κ Cset hi (.input x) st a]
      dsimp only [maliciousGMWAuthHybrid, maliciousGMWAuthHybridHandle, StateT.run]
      simp only [hstf, Bool.false_eq_true, ↓reduceIte]
      uc_norm [runFrom_sendAuthCmds κ Cset hi]
    · obtain ⟨hc, hw, ho, hab, hcmd, hin, hov⟩ :=
        applyAuthCmds_gmwPartyCmds i x hcap (hfree hstf) (hin0 hstf) (hov0 hstf)
      exact ⟨hc, hw, ho, hab, applyAuthCmds_inBounds i _ a, hcmd, hin, hov⟩

/-- Honest party `i ∉ Cset` polling `.query` on `gmwRealMachine` returns `gmwDecodedOpenOut`
without mutating state. -/
theorem gmwRealMachine_handle_inl_notMem_query {n wIn wOut : ℕ}
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) (κ : ℕ) (Cset : Finset (Fin n))
    {i : Fin n} (hi : i ∉ Cset) (st : Fin n → Bool) (a : AuthGMWState n)
    (hcap : a.cap = gmwCapVal n wIn wOut C)
    (hdef : ∀ w ∈ gmwPartyOpenWires n wIn wOut C i, a.opened w i = true → (a.wires w).isSome) :
    ((gmwRealMachine n wIn wOut C κ Cset).handle (.inl (i, .query))).run
        (gmwRealState C κ Cset st a) =
      pure (gmwDecodedOpenOut n wIn wOut C i a, gmwRealState C κ Cset st a) := by
  have hbnd : ∀ w ∈ gmwPartyOpenWires n wIn wOut C i, w < a.cap := fun w hw =>
    hcap.symm ▸ gmwPartyOpenWires_lt_cap hw
  rw [gmwRealMachine_handle_inl_notMem C κ Cset hi .query st a]
  dsimp only [maliciousGMWAuthHybrid, maliciousGMWAuthHybridHandle, StateT.run]
  uc_norm [runFrom_pollOpenList κ Cset hi (gmwPartyOpenWires n wIn wOut C i) a hbnd hdef]
  congr 2
  dsimp only [gmwDecodedOpenOut]
  by_cases hall : ∀ w ∈ gmwPartyOpenWires n wIn wOut C i, a.opened w i = true
  · rw [ite_eq_left hall, ite_eq_left hall]
    simp only [gmwPartyOpenWires, List.map_cons, List.map_map]
    congr 2
    funext j
    simp [List.getD_eq_getElem?_getD, j.isLt]
  · rw [ite_eq_right hall, ite_eq_right hall]
    cases a.aborted <;> rfl

private theorem gmwRealMachine_handle_inr_inl_mem_eq {n wIn wOut : ℕ}
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) (κ : ℕ) (Cset : Finset (Fin n))
    {i : Fin n} (hi : i ∈ Cset) (x : SFEInput (BitString wIn))
    (st : Fin n → Bool) (a : AuthGMWState n) :
    ((gmwRealMachine n wIn wOut C κ Cset).handle (.inr (.inl (i, x)))).run
        (gmwRealState C κ Cset st a) =
      (fun (((r, st'), a') :
          (Option (SFEOutput (BitString wOut)) × (Fin n → Bool)) × AuthGMWState n) =>
        ((.inl r : GMWAuthRealR n wOut), gmwRealState C κ Cset st' a')) <$>
        (corruptRouter Cset ((fAuthGMW n (gmwCap n wIn wOut C)).toProtocol κ Cset)).runFrom
          (liftParty (((maliciousGMWAuthHybrid n wIn wOut C κ Cset).handle (.inl (i, x))).run st))
          a := by
  dsimp only [gmwRealMachine, gmwRealState]
  erw [corruptRouter_handle_inr_inl_of_mem _ _ hi, StateT.run_map]
  dsimp only [maliciousGMWAuthProtocol, compose, Machine.comp, hybridWrap, hybridWrapWith,
    maliciousGMWAuthHybrid, StateT.run]
  erw [Functor.map_map]
  rfl

/-- Corrupted-party outer SFE input on `gmwRealMachine` returns `.inl none` and preserves `a` and
all honest parties' submission flags. -/
theorem gmwRealMachine_handle_inr_inl {n wIn wOut : ℕ}
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) (κ : ℕ) (Cset : Finset (Fin n))
    (i : Fin n) (x : SFEInput (BitString wIn)) (st : Fin n → Bool) (a : AuthGMWState n) :
    ∃ st', (∀ h ∉ Cset, st' h = st h) ∧
      ((gmwRealMachine n wIn wOut C κ Cset).handle (.inr (.inl (i, x)))).run
          (gmwRealState C κ Cset st a) =
        pure (.inl none, gmwRealState C κ Cset st' a) := by
  by_cases hi : i ∈ Cset
  · cases x with
    | input v =>
      by_cases hst : st i
      · refine ⟨st, fun _ _ => rfl, ?_⟩
        rw [gmwRealMachine_handle_inr_inl_mem_eq C κ Cset hi (.input v) st a]
        dsimp only [maliciousGMWAuthHybrid, maliciousGMWAuthHybridHandle, StateT.run]
        simp only [hst, ↓reduceIte]
        uc_norm
      · refine ⟨Function.update st i true,
          fun h hh => Function.update_of_ne (fun (heq : h = i) => hh (heq ▸ hi)) _ _, ?_⟩
        rw [gmwRealMachine_handle_inr_inl_mem_eq C κ Cset hi (.input v) st a]
        dsimp only [maliciousGMWAuthHybrid, maliciousGMWAuthHybridHandle, StateT.run]
        simp only [hst, Bool.false_eq_true, ↓reduceIte]
        uc_norm [runFrom_sendAuthCmds_mem κ Cset hi]
    | query =>
      refine ⟨st, fun _ _ => rfl, ?_⟩
      rw [gmwRealMachine_handle_inr_inl_mem_eq C κ Cset hi .query st a]
      dsimp only [maliciousGMWAuthHybrid, maliciousGMWAuthHybridHandle, StateT.run]
      uc_norm [runFrom_pollOpenList_mem κ Cset hi]
  · refine ⟨st, fun _ _ => rfl, ?_⟩
    dsimp only [gmwRealMachine, gmwRealState]
    rw [corruptRouter_handle_inr_inl_of_notMem _ _ hi]
    rfl

/-- Trivial outer hybrid-network query on `gmwRealMachine` returns `.inr (.inl ())`. -/
theorem gmwRealMachine_handle_inr_inr_inl {n wIn wOut : ℕ}
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) (κ : ℕ) (Cset : Finset (Fin n))
    (st : Fin n → Bool) (a : AuthGMWState n) :
    ((gmwRealMachine n wIn wOut C κ Cset).handle (.inr (.inr (.inl ())))).run
        (gmwRealState C κ Cset st a) =
      pure (.inr (.inl ()), gmwRealState C κ Cset st a) := by
  dsimp only [gmwRealMachine, gmwRealState]
  erw [corruptRouter_handle_inr_inr, StateT.run_map]
  dsimp only [maliciousGMWAuthProtocol, compose, Machine.comp, hybridWrap, hybridWrapWith,
    maliciousGMWAuthHybrid, StateT.run]
  change (fun ((r, st_a) : (Unit ⊕ RoutedNetR AuthGMWOutput (AuthGMWBackR n)) ×
        ((Fin n → Bool) × AuthGMWState n)) => (Sum.inr r, st_a)) <$>
      ((fun (((r, st'), a') :
          ((Unit ⊕ RoutedNetR AuthGMWOutput (AuthGMWBackR n)) × (Fin n → Bool)) ×
            AuthGMWState n) => (r, (st', a'))) <$>
        (corruptRouter Cset ((fAuthGMW n (gmwCap n wIn wOut C)).toProtocol κ Cset)).runFrom
          (liftParty (pure (Sum.inl (), st))) a) = _
  uc_norm

/-- Corrupted party-port input to `fAuthGMW` on `gmwRealMachine`. -/
theorem gmwRealMachine_handle_inr_inr_inr_inl {n wIn wOut : ℕ}
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) (κ : ℕ) (Cset : Finset (Fin n))
    (i : Fin n) (x : AuthGMWInput n) (st : Fin n → Bool) (a : AuthGMWState n) :
    ((gmwRealMachine n wIn wOut C κ Cset).handle (.inr (.inr (.inr (.inl (i, x)))))).run
        (gmwRealState C κ Cset st a) =
      if i ∈ Cset then
        pure (.inr (.inr (.inl (a.onInput i x).1)), gmwRealState C κ Cset st (a.onInput i x).2)
      else pure (.inr (.inr (.inl none)), gmwRealState C κ Cset st a) := by
  dsimp only [gmwRealMachine, gmwRealState]
  erw [corruptRouter_handle_inr_inr, StateT.run_map]
  dsimp only [maliciousGMWAuthProtocol, compose, Machine.comp, hybridWrap, hybridWrapWith,
    StateT.run, StateT.lift]
  simp only [Functor.map_map, bind_pure_comp]
  uc_norm
  by_cases hi : i ∈ Cset
  · simp only [hi, ↓reduceIte]
    erw [corruptRouter_handle_inr_inl_of_mem _ _ hi]
    uc_norm
  · simp only [hi, ↓reduceIte]
    erw [corruptRouter_handle_inr_inl_of_notMem _ _ hi]
    uc_norm

/-- Backdoor query to `fAuthGMW` on `gmwRealMachine`. -/
theorem gmwRealMachine_handle_inr_inr_inr_inr {n wIn wOut : ℕ}
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) (κ : ℕ) (Cset : Finset (Fin n))
    (bq : AuthGMWBackQ n) (st : Fin n → Bool) (a : AuthGMWState n) :
    ((gmwRealMachine n wIn wOut C κ Cset).handle (.inr (.inr (.inr (.inr bq))))).run
        (gmwRealState C κ Cset st a) =
      pure (.inr (.inr (.inr (a.onBackdoor bq).1)),
        gmwRealState C κ Cset st (a.onBackdoor bq).2) := by
  dsimp only [gmwRealMachine, gmwRealState]
  erw [corruptRouter_handle_inr_inr, StateT.run_map]
  dsimp only [maliciousGMWAuthProtocol, compose, Machine.comp, hybridWrap, hybridWrapWith,
    StateT.run, StateT.lift]
  simp only [Functor.map_map, bind_pure_comp]
  uc_norm [corruptRouter_handle_inr_inr]

end Cslib.Crypto.Protocols.UC

end
