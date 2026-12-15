/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.CircuitDagBroadcast
public import CslibFrontier.Computability.WordRAM.Trace.CircuitDagWireAdvice
public import CslibFrontier.Computability.WordRAM.Trace.AugmentedWriterTrace
import all CslibFrontier.Computability.WordRAM.Trace.AdjacentCircuit
import all CslibFrontier.Computability.WordRAM.Trace.AdviceRecords
import all CslibFrontier.Computability.WordRAM.Trace.AugmentedReadTrace
import all CslibFrontier.Computability.WordRAM.Trace.AugmentedWriterTrace
import all CslibFrontier.Computability.WordRAM.Trace.CircuitDagWireAdvice
import all CslibFrontier.Computability.WordRAM.Trace.CircuitDagWireClock

/-!
# `Dag` builders for memory-checking circuits

This module constructs shared-subcircuit `Dag` nodes for:

* `Probe.traceCheck d a w` (using `buildBitonicSort`, `payloadPinExpr`, `AugFamily.adjacentRow`);
* `Probe.adviceTraceCheck a w n advice` (using `DagWires.adviceSubstExpr`);
* `Jobs.augmentedReadCheck a w u n advice addr` (using `DagWires.readTraceExpr`);
* `Jobs.augmentedWriterCheck a w d u n advice src dst` (using `DagWires.commandExpr`).
-/

@[expose] public section

namespace Cslib.WordRAM.RegisterTrace.Compiler

open Circuits Circuits.Boolean Jobs Probe
open BitonicSort (arity)

/-! ### Wire expression for `Probe.payloadPin` and input bounds for clock substitutions -/

/-- `Probe.payloadPin` skips the key of each record just as the answer wiring skips its header. -/
def payloadPinExpr (k r : ℕ) : WireExpr := answerWiringExpr k r

theorem nondeg_payloadPinExpr (k r : ℕ) : (payloadPinExpr k r).Nondeg :=
  nondeg_answerWiringExpr k r

theorem eval_payloadPinExpr (d k r : ℕ) (i : Fin (2 ^ d * r)) :
    (payloadPinExpr k r).eval i.val =
      (let u := finProdFinEquiv.symm i
       finProdFinEquiv ((BitonicSort.finArityEquiv d).symm u.1, Fin.natAdd k u.2)).val := by
  rw [payloadPinExpr, eval_answerWiringExpr (2 ^ d)]
  rfl

-- A read or command row takes only the final bit from an input wire.
-- The tag, address and padding bits are constants.
private theorem claimRow_inl {R a w offset o p : ℕ} {tag : Bool} {address : WireExpr}
    (hR : 0 < R)
    (hp : (SubstExpr.cond R 1 (.const tag)
      (.cond R a (.bit address (a - 1) (WireExpr.modE R))
        (.cond R w (.const false)
          (.inp (.digits R (.affine 1 offset) (.affine 0 0)))))).eval o = .inl p) :
    p = o / R + offset := by
  have hmod := Nat.mod_lt o hR
  rw [← Nat.mod_add_div o R] at hp
  simp (disch := omega) only [SubstExpr.eval_cond_add_mul, SubstExpr.eval_inp,
    SubstExpr.eval_bit, SubstExpr.eval_const, WireExpr.eval_digits_add_mul,
    WireExpr.eval_affine, one_mul, zero_mul, Nat.add_zero] at hp
  split_ifs at hp
  exact (Sum.inl.inj hp).symm

/-- Input-range bound for `DagWires.readTraceExpr`. -/
theorem readTraceExpr_inl_lt (a w u n base o : ℕ)
    (ho : o < (u + n) * ((a + (w + 1)) + 1)) (p : ℕ)
    (hp : (DagWires.readTraceExpr a w u base).eval o = .inl p) :
    p < u * ((a + (w + 1)) + 1) + n := by
  simp only [DagWires.readTraceExpr, SubstExpr.eval_cond 0, Nat.mod_zero] at hp
  set R := a + (w + 1) + 1
  have hR : 0 < R := Nat.succ_pos _
  split at hp
  · simp only [SubstExpr.eval_inp, WireExpr.eval_affine, Sum.inl.injEq] at hp
    omega
  · have hq : (o - u * R) / R < n := by
      rw [Nat.div_lt_iff_lt_mul hR]
      rw [Nat.add_mul] at ho
      omega
    rw [claimRow_inl hR hp]
    omega

/-- Input-range bound for `DagWires.commandExpr`. -/
theorem commandExpr_inl_lt (a w d u n : ℕ) (srcE : WireExpr) (o : ℕ)
    (ho : o < (d + u) * ((a + (w + 1)) + 1) + n) (p : ℕ)
    (hp : (DagWires.commandExpr a w d u srcE).eval o = .inl p) :
    p < d + (u * ((a + (w + 1)) + 1) + n) := by
  simp only [DagWires.commandExpr, SubstExpr.eval_cond 0, Nat.mod_zero] at hp
  set R := a + (w + 1) + 1
  have hR : 0 < R := Nat.succ_pos _
  split_ifs at hp with h₁ h₂
  · have hq : o / R < d := (Nat.div_lt_iff_lt_mul hR).2 h₂
    rw [claimRow_inl (offset := 0) hR hp]
    omega
  · simp only [SubstExpr.eval_inp, WireExpr.eval_affine, Sum.inl.injEq] at hp
    rw [Nat.add_mul] at h₁
    omega
  · simp only [SubstExpr.eval_inp, WireExpr.eval_affine, Sum.inl.injEq] at hp
    omega

/-! ### `DagState` builders for memory checkers -/

namespace DagState

/-- Build `Probe.traceCheck d a w` in `O(d)` nodes. -/
def buildTraceCheck (s : DagState) (d a w : ℕ) : DagState × ℕ :=
  let k := a + d
  let r := (a + (w + w)) + 1
  let inp := arity d * (k + r)
  let (s, srt) := s.buildBitonicSort (Fin.castAdd r : Fin k → Fin (k + r)) d
  let (s, pin) := s.push (.wire inp (2 ^ d * r) (payloadPinExpr k r))
  let (s, mid) := s.push (.comp inp pin srt)
  let (s, op) := s.push (.leaf 2 (Circuit.oneGate (σ := signature) .and id).code)
  let (s, unit) := s.push (.leaf (2 ^ d * r)
    (Formula.const (n := 2 ^ d * r) true).toCircuit.code)
  let (s, adj) := s.push (.balanced (2 ^ d * r) op unit (2 ^ d) (.adjacentRow (2 ^ d) a w))
  s.push (.comp inp adj mid)

theorem buildTraceCheck_spec {s : DagState} (hV : s.Valid) (d a w : ℕ) :
    let res := s.buildTraceCheck d a w
    s.Extends res.1 ∧ res.1.Valid ∧ res.1.Has res.2 (Probe.traceCheck d a w) ∧
      res.1.nodes.length = s.nodes.length + 11 + 39 * d := by
  dsimp only [buildTraceCheck]
  set k := a + d
  set r := (a + (w + w)) + 1
  set inp := arity d * (k + r)
  have hkr : k + r ≠ 0 := by omega
  obtain ⟨e1, v1, hsrt, hlen1⟩ := buildBitonicSort_spec hV (Fin.castAdd r : Fin k → Fin (k + r))
    hkr d
  set s1 := (s.buildBitonicSort (Fin.castAdd r : Fin k → Fin (k + r)) d).1
  set srt := (s.buildBitonicSort (Fin.castAdd r : Fin k → Fin (k + r)) d).2
  obtain ⟨e2, v2, hpin⟩ := push_with_extension <|
    push_wire v1 (payloadPinExpr k r) (Probe.payloadPin d k r)
      (eval_payloadPinExpr d k r)
  set s2 := (s1.push (.wire inp (2 ^ d * r) (payloadPinExpr k r))).1
  set pin := (s1.push (.wire inp (2 ^ d * r) (payloadPinExpr k r))).2
  obtain ⟨e3, v3, hmid⟩ := push_with_extension (push_comp v2 (e2.has v1.1 hsrt) hpin)
  set s3 := (s2.push (.comp inp pin srt)).1
  obtain ⟨e4, v4, hop⟩ := push_with_extension <|
    push_leaf v3 (Circuit.oneGate (σ := signature) .and id)
  set s4 := (s3.push (.leaf 2 (Circuit.oneGate (σ := signature) .and id).code)).1
  set op := (s3.push (.leaf 2 (Circuit.oneGate (σ := signature) .and id).code)).2
  obtain ⟨e5, v5, hunit⟩ := push_with_extension <|
    push_leaf v4 (Formula.const (n := 2 ^ d * r) true).toCircuit
  set s5 := (s4.push (.leaf (2 ^ d * r)
    (Formula.const (n := 2 ^ d * r) true).toCircuit.code)).1
  set unit := (s4.push (.leaf (2 ^ d * r)
    (Formula.const (n := 2 ^ d * r) true).toCircuit.code)).2
  obtain ⟨e6, v6, hadj⟩ := push_with_extension <|
    push_balanced v5 (.adjacentRow (2 ^ d) a w)
      (fun t : Fin (2 ^ d) => (Probe.AdjacentCode.rowFormula a w t).toCircuit)
      (e5.has v4.1 hop) hunit (AugFamily.member_adjacentRow_eq (2 ^ d) a w)
  set s6 := (s5.push (.balanced (2 ^ d * r) op unit (2 ^ d) (.adjacentRow (2 ^ d) a w))).1
  set adj := (s5.push (.balanced (2 ^ d * r) op unit (2 ^ d) (.adjacentRow (2 ^ d) a w))).2
  have hadj' : s6.Has adj (Probe.adjacentCheck (2 ^ d) a w).toCircuit :=
    ⟨hadj.1, hadj.2.1, AugFamily.realizes_adjacentCheck (push_getElem?_self s5 _)
      (lt_of_lt_of_le (e5.has v4.1 hop).1 le_rfl) hunit.1
      ((e5.trans e6).has v4.1 hop).2.2 (e6.has v5.1 hunit).2.2⟩
  obtain ⟨e7, v7, hres⟩ := push_with_extension <|
    push_comp v6
      ((e4.trans (e5.trans e6)).has v3.1 hmid) hadj'
  refine ⟨e1.trans (e2.trans (e3.trans (e4.trans (e5.trans (e6.trans e7))))), v7, ?_, ?_⟩
  · exact hres
  · simp only [s2, s3, s4, s5, s6, push_length]; omega

/-- Build `Probe.adviceTraceCheck a w n advice` in `O(clog(advice.length + n))` nodes. -/
def buildAdviceTraceCheck (s : DagState) {a w : ℕ} (n : ℕ)
    (advice : List (Fin (2 ^ a) × Fin (2 ^ w))) : DagState × ℕ :=
  let d := Nat.clog 2 (advice.length + n)
  let inp := n * ((a + w) + 1)
  let mid := arity d * ((a + d) + ((a + (w + w)) + 1))
  let (s, sub) := s.push (.subst inp mid (DagWires.adviceSubstExpr n advice))
  let (s, tc) := s.buildTraceCheck d a w
  s.push (.comp inp tc sub)

theorem buildAdviceTraceCheck_spec {s : DagState} (hV : s.Valid) {a w : ℕ} (n : ℕ)
    (advice : List (Fin (2 ^ a) × Fin (2 ^ w))) :
    let res := s.buildAdviceTraceCheck n advice
    s.Extends res.1 ∧ res.1.Valid ∧ res.1.Has res.2 (Probe.adviceTraceCheck a w n advice) ∧
      res.1.nodes.length = s.nodes.length + 13 + 39 * Nat.clog 2 (advice.length + n) := by
  dsimp only [buildAdviceTraceCheck]
  set d := Nat.clog 2 (advice.length + n)
  obtain ⟨e1, v1, hsub⟩ := push_with_extension <|
    push_subst hV (DagWires.adviceSubstExpr n advice) _
      (fun j => DagWires.eval_adviceSubstExpr advice n j)
  obtain ⟨e2, v2, htc, hlen2⟩ := buildTraceCheck_spec v1 d a w
  obtain ⟨e3, v3, hres⟩ := push_with_extension (push_comp v2 (e2.has v1.1 hsub) htc)
  refine ⟨e1.trans (e2.trans e3), v3, hres, ?_⟩
  rw [push_length]
  dsimp only [d, Probe.depth] at hlen2 ⊢
  rw [hlen2, push_length]; omega

/-- Build `Jobs.augmentedReadCheck a w u n advice addr` for `addr i = base + i`. -/
def buildAugmentedReadCheck (s : DagState) {a w : ℕ} (u n : ℕ)
    (advice : List (Fin (2 ^ a) × Fin (2 ^ (w + 1)))) (base : ℕ) : DagState × ℕ :=
  let inp := u * ((a + (w + 1)) + 1) + n
  let mid := (u + n) * ((a + (w + 1)) + 1)
  let (s, sub) := s.push (.subst inp mid (DagWires.readTraceExpr a w u base))
  let (s, atc) := s.buildAdviceTraceCheck (u + n) advice
  s.push (.comp inp atc sub)

theorem buildAugmentedReadCheck_spec {s : DagState} (hV : s.Valid) {a w : ℕ} (u n : ℕ)
    (advice : List (Fin (2 ^ a) × Fin (2 ^ (w + 1)))) (addr : Fin n → Fin (2 ^ a)) (base : ℕ)
    (haddr : ∀ i : Fin n, (addr i).val = base + i.val) :
    let res := s.buildAugmentedReadCheck u n advice base
    s.Extends res.1 ∧ res.1.Valid ∧
      res.1.Has res.2 (Jobs.augmentedReadCheck a w u n advice addr) ∧
      res.1.nodes.length = s.nodes.length + 15 + 39 * Nat.clog 2 (advice.length + (u + n)) := by
  dsimp only [buildAugmentedReadCheck]
  obtain ⟨e1, v1, hsub⟩ := push_with_extension <|
    push_subst_of_realizes hV (DagWires.readTraceExpr a w u base)
      (substituteCircuit (Jobs.readTracePins addr))
      (Dag.realizes_readSubstitution addr haddr (push_getElem?_self s _))
      (readTraceExpr_inl_lt a w u n base)
  obtain ⟨e2, v2, hatc, hlen2⟩ := buildAdviceTraceCheck_spec v1 (u + n) advice
  obtain ⟨e3, v3, hres⟩ := push_with_extension (push_comp v2 (e2.has v1.1 hsub) hatc)
  refine ⟨e1.trans (e2.trans e3), v3, hres, ?_⟩
  simp only [push_length] at hlen2 ⊢; omega

/-- Build `Jobs.augmentedWriterCheck a w d u n advice src dst` for `srcE` and `dst i = base + i`. -/
def buildAugmentedWriterCheck (s : DagState) {a w : ℕ} (d u n : ℕ)
    (advice : List (Fin (2 ^ a) × Fin (2 ^ (w + 1)))) (srcE : WireExpr) (base : ℕ) :
    DagState × ℕ :=
  let inp := d + (u * ((a + (w + 1)) + 1) + n)
  let mid := (d + u) * ((a + (w + 1)) + 1) + n
  let (s, sub) := s.push (.subst inp mid (DagWires.commandExpr a w d u srcE))
  let (s, rc) := s.buildAugmentedReadCheck (d + u) n advice base
  s.push (.comp inp rc sub)

theorem buildAugmentedWriterCheck_spec {s : DagState} (hV : s.Valid) {a w : ℕ} (d u n : ℕ)
    (advice : List (Fin (2 ^ a) × Fin (2 ^ (w + 1))))
    (src : Fin d → Fin (2 ^ a)) (srcE : WireExpr)
    (hsrc : ∀ i : Fin d, srcE.eval i.val = (src i).val)
    (dst : Fin n → Fin (2 ^ a)) (base : ℕ) (hdst : ∀ i : Fin n, (dst i).val = base + i.val) :
    let res := s.buildAugmentedWriterCheck d u n advice srcE base
    s.Extends res.1 ∧ res.1.Valid ∧
      res.1.Has res.2 (Jobs.augmentedWriterCheck a w d u n advice src dst) ∧
      res.1.nodes.length =
        s.nodes.length + 17 + 39 * Nat.clog 2 (advice.length + ((d + u) + n)) := by
  dsimp only [buildAugmentedWriterCheck]
  obtain ⟨e1, v1, hsub⟩ := push_with_extension <|
    push_subst_of_realizes hV (DagWires.commandExpr a w d u srcE)
      (substituteCircuit (Jobs.commandPins src))
      (Dag.realizes_commandSubstitution src hsrc (push_getElem?_self s _))
      (commandExpr_inl_lt a w d u n srcE)
  obtain ⟨e2, v2, hrc, hlen2⟩ := buildAugmentedReadCheck_spec v1 (d + u) n advice dst base hdst
  obtain ⟨e3, v3, hres⟩ := push_with_extension (push_comp v2 (e2.has v1.1 hsub) hrc)
  refine ⟨e1.trans (e2.trans e3), v3, hres, ?_⟩
  simp only [push_length] at hlen2 ⊢; omega

end DagState

end Cslib.WordRAM.RegisterTrace.Compiler
