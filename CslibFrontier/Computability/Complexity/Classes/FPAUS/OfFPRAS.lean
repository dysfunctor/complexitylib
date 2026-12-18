/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.FPAUS.Amplification
public import CslibFrontier.Computability.Complexity.Classes.FPAUS.Sampler
import CslibFrontier.Computability.Complexity.Classes.FPAUS.FPRAS
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.PPT
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.EncLen

/-!
# Approximate counting gives almost uniform sampling for self-reducible families

For a one-bit self-reducible witness family (`Cslib.Complexity.SelfReducible`), the
counting-to-sampling sampler `Cslib.Complexity.SelfReducible.sampler` is a strict probabilistic
polynomial-time program whenever its approximate counter is. One extra bit of precision per
witness bit turns its additive error into relative error for every witness. An approximate
counter thus yields a fully polynomial almost uniform generator
[Jerrum, Valiant and Vazirani][JerrumValiantVazirani1986],
[Sinclair, Lecture 4, Section 4.2.3][Sinclair2025].

## The certificate

The recursive walk down the self-reduction tree
(`Cslib.Complexity.SelfReducible.walk`) is run as a bounded loop of `len x` steps
(`Cslib.Probability.IsPPTOn.iterateWith_spec`) whose state is the current node, its estimate in
binary, the bits chosen so far, and a running flag. A rejected walk stops and keeps its state.
The loop invariant: the current node is no longer than `x`, at most `i` bits are recorded after
`i` steps, and the estimate is the root estimate or one returned at a node no longer than `x`.
The counter's output length is polynomial in its encoded input, and the counter is only called on
nodes no longer than `x` with parameters `4 ℓ + 3` and `q + ℓ + 4`, where `ℓ = len x`, so every
reachable state has encoded length polynomial in that of the input. The branching coin draws
`coinWidth` fair bits, polynomially many since the estimates are polynomially long, and compares
the draw with thresholds computed by binary arithmetic. The trials form a bounded retry loop
(`Cslib.Probability.IsPPTOn.retry`) with `trials q = 6 (q + 2)` rounds.

## Main results

* `Cslib.Complexity.SelfReducible.isPPTOn_sampler`: the sampler is strict PPT on `(x, q)`, with
  `q` in unary.
* `Cslib.Complexity.SelfReducible.isFPAUS_of_isFPRAS`: **an FPRAS gives an FPAUS**.
* `Cslib.Complexity.SelfReducible.mem_FPAUS_of_mem_FPRAS`: the class form.
* `Cslib.Complexity.SelfReducible.mem_FPAUS_iff_mem_FPRAS`: with
  `Cslib.Complexity.SelfReducible.mem_FPRAS_of_mem_FPAUS`, **sampling and counting are
  equivalent** for one-bit self-reducible families.

## Scope

The self-reduction fixes one bit per step, and the counter is called with relative error
`1 / (4 ℓ + 3)` on every intermediate instance, as in Sinclair's sketch. An FPRAS supplies any
requested accuracy in time polynomial in `1 / ε`, so this costs only a polynomial factor. Sinclair
and Jerrum's reduction from polynomial-error counting [Sinclair and Jerrum][SinclairJerrum1989] is
not formalized.

## References

* [M. R. Jerrum, L. G. Valiant, V. V. Vazirani, *Random generation of combinatorial structures from
  a uniform distribution*][JerrumValiantVazirani1986]
* [A. Sinclair, *CS294 Partition Functions*, Lecture 4, Section 4.2.3][Sinclair2025]
* [A. Sinclair, M. Jerrum, *Approximate counting, uniform generation and rapidly mixing Markov
  chains*][SinclairJerrum1989]
-/

public section

namespace Cslib.Complexity.SelfReducible

open Cslib.Probability Turing.MultiTapeTM

variable {α : Type}

/-! ### The walk as a bounded loop -/

/-- The state of a walk run as a loop: the current node, its estimate, the bits chosen so far in
reverse order, and whether the walk is still running. -/
private structure WalkState (α : Type) where
  /-- The current node in the self-reduction tree. -/
  node : α
  /-- The rational estimate `(num, den)` at the current node. -/
  est : ℕ × ℕ
  /-- The witness bits chosen so far, in reverse order. -/
  bits : List Bool
  /-- Whether the walk has not yet rejected. -/
  running : Bool

/-- The walk state encoding: node, estimate in binary, recorded bits, running flag. -/
private enc_structure encWalkState (enc : α ↪ List Bool) : WalkState α where
  node : enc, est : (encProd encNat encNat), bits : encBits, running : encBool

variable {enc : α ↪ List Bool} {W : α → Finset (List Bool)}
  (R : SelfReducible enc W) (A : α → ℕ → ℕ → ProbComp (ℕ × ℕ))

/-- Advance after the branching coin: on `some c` move to child `c` with estimate `e_c` and record
`c`; on `none` stop. -/
private def advance (s : WalkState α) (e₀ e₁ : ℕ × ℕ) (o : Option Bool) : WalkState α :=
  if o.isSome then ⟨R.child s.node (o.getD false), cond (o.getD false) e₁ e₀,
    o.getD false :: s.bits, true⟩ else { s with running := false }

/-- One level of a walk as a loop step: if running, estimate both children, flip the branching
coin and advance; otherwise stay. -/
private noncomputable def walkStep (p t m extra : ℕ) (s : WalkState α) :
    ProbComp (WalkState α) :=
  if s.running then do
    let e₀ ← R.nodeEstimate A p t (R.child s.node false)
    let e₁ ← R.nodeEstimate A p t (R.child s.node true)
    R.advance s e₀ e₁ <$> choose m extra s.est e₀ e₁
  else pure s

/-- The result of a finished loop: the recorded bits when the walk ran to a witness. -/
private def walkFinish (W : α → Finset (List Bool)) (s : WalkState α) : Option (List Bool) :=
  if s.running && decide ([] ∈ W s.node) then some s.bits.reverse else none

private theorem iterate_walkStep_stopped (p t m extra n : ℕ) (y : α) (e : ℕ × ℕ)
    (acc : List Bool) :
    OracleComp.iterate n (R.walkStep A p t m extra) ⟨y, e, acc, false⟩ =
      pure ⟨y, e, acc, false⟩ :=
  OracleComp.iterate_eq_pure n _ _ rfl

/-- **The walk as a loop**: `n` loop steps from a running state at `y` with recorded bits `acc`
give the walk's result, prefixed by the recorded bits. -/
private theorem map_walkFinish_iterate (p t m extra n : ℕ) (y : α) (e : ℕ × ℕ)
    (acc : List Bool) :
    walkFinish W <$> OracleComp.iterate n (R.walkStep A p t m extra) ⟨y, e, acc, true⟩ =
      Option.map (acc.reverse ++ ·) <$> R.walk A p t m extra n y e := by
  induction n generalizing y e acc with
  | zero =>
    by_cases h : [] ∈ W y
    · simp [walk, walkFinish, h, OracleComp.iterate]
    · simp [walk, walkFinish, h, OracleComp.iterate]
  | succ n ih =>
    rw [OracleComp.iterate_succ_bind]
    simp only [walk, walkStep, ↓reduceIte, bind_assoc, map_bind, bind_map_left]
    refine congrArg (_ >>= ·) (funext fun e₀ => congrArg (_ >>= ·) (funext fun e₁ =>
      congrArg (_ >>= ·) (funext fun o => ?_)))
    cases o with
    | none =>
      simp [advance, descend, iterate_walkStep_stopped, walkFinish]
    | some c =>
      simp only [advance, Option.isSome_some, ↓reduceIte, Option.getD_some, descend, ih,
        Functor.map_map]
      refine congrArg (· <$> _) (funext fun r => ?_)
      cases r <;> simp

/-- A trial is the walk loop from the root, followed by `walkFinish`. -/
private theorem trial_eq (x : α) (q : ℕ) (e : ℕ × ℕ) :
    R.trial A x q e = walkFinish W <$> OracleComp.iterate (R.len x)
      (R.walkStep A (counterAccuracy (R.len x)) (precision (R.len x) q) (damping (R.len x))
        (precision (R.len x) q)) ⟨x, e, [], true⟩ := by
  rw [map_walkFinish_iterate, trial]
  simp only [List.reverse_nil, List.nil_append, Option.map_id_fun', id_map]

/-! ### Polynomial-time pieces -/

variable {β : Type} {input : β ↪ List Bool}

@[local fun_prop]
private theorem computableInPolyTime_child {node : β → α} {b : β → Bool}
    (hnode : ComputableInPolyTime node input enc) (hb : ComputableInPolyTime b input encBool) :
    ComputableInPolyTime (fun x => R.child (node x) (b x)) input enc :=
  R.child_polytime.comp (hnode.prod hb)

/-- The branching coin is strict PPT when `m` and `extra` are computed in unary and the three
estimates in binary. -/
@[local fun_prop]
private theorem isPPTOn_choose {m extra : β → ℕ} {e e₀ e₁ : β → ℕ × ℕ}
    (hm : ComputableInPolyTime m input encUnary)
    (hextra : ComputableInPolyTime extra input encUnary)
    (he : ComputableInPolyTime e input (encProd encNat encNat))
    (he₀ : ComputableInPolyTime e₀ input (encProd encNat encNat))
    (he₁ : ComputableInPolyTime e₁ input (encProd encNat encNat)) :
    IsPPTOn input (encSilentOption encBool)
      (fun b => choose (m b) (extra b) (e b) (e₀ b) (e₁ b)) := by
  have hmBin : ComputableInPolyTime m input encNat :=
    ComputableInPolyTime.unary_to_binary.comp hm
  unfold choose branch coinOutcome coinWidth weight total
  dsimp only [Bool.cond_false, Bool.cond_true]
  fun_prop

/-- The node estimate is strict PPT when the node and the counter parameters are computed in
polynomial time, the parameters in unary. -/
@[local fun_prop]
private theorem isPPTOn_nodeEstimate
    (hA : IsPPTOn (encProd enc (encProd encUnary encUnary)) (encProd encNat encNat)
      (Function.uncurry fun x => Function.uncurry (A x)))
    {node : β → α} {p t : β → ℕ} (hnode : ComputableInPolyTime node input enc)
    (hp : ComputableInPolyTime p input encUnary) (ht : ComputableInPolyTime t input encUnary) :
    IsPPTOn input (encProd encNat encNat) (fun b => R.nodeEstimate A (p b) (t b) (node b)) := by
  have hnil : ComputableInPolyTime (fun b => decide ([] ∈ W (node b))) input encBool :=
    R.nil_mem_polytime.comp hnode
  ppt [nodeEstimate]

/-- One loop step is strict PPT on a captured input and the walk state, when the counter
parameters, the damping and the coin precision are computed from the captured input in unary. -/
private theorem isPPTOn_walkStep
    (hA : IsPPTOn (encProd enc (encProd encUnary encUnary)) (encProd encNat encNat)
      (Function.uncurry fun x => Function.uncurry (A x)))
    {p t m extra : β → ℕ} (hp : ComputableInPolyTime p input encUnary)
    (ht : ComputableInPolyTime t input encUnary) (hm : ComputableInPolyTime m input encUnary)
    (hextra : ComputableInPolyTime extra input encUnary) :
    IsPPTOn (encProd input (encWalkState enc)) (encWalkState enc)
      (fun r : β × WalkState α => R.walkStep A (p r.1) (t r.1) (m r.1) (extra r.1) r.2) := by
  unfold walkStep advance
  fun_prop

/-! ### The loop -/

/-- The possible results of one loop step: a stopped state stays, and a running state advances
after estimating both children. -/
private theorem mem_support_walkStep {p t m extra : ℕ} {s s' : WalkState α}
    (h : s' ∈ (ProbComp.eval (R.walkStep A p t m extra s)).support) :
    (s.running = false ∧ s' = s) ∨
      (s.running = true ∧
        ∃ e₀ ∈ (ProbComp.eval (R.nodeEstimate A p t (R.child s.node false))).support,
        ∃ e₁ ∈ (ProbComp.eval (R.nodeEstimate A p t (R.child s.node true))).support,
        ∃ o, s' = R.advance s e₀ e₁ o) := by
  supp_cases h [walkStep, apply_ite ProbComp.eval]
    with ⟨hrun, e₀, he₀, e₁, he₁, o, -, rfl⟩ | ⟨hrun, rfl⟩
  · exact Or.inr ⟨hrun, e₀, he₀, e₁, he₁, o, rfl⟩
  · exact Or.inl ⟨by simpa using hrun, rfl⟩

/-- A bound on the encoded estimates returned at nodes no longer than `x`, from a length bound
`c (n + 1) ^ d` for the counter. -/
private def estBound (enc : α ↪ List Bool) (c d : ℕ) (x : α) (p t : ℕ) : ℕ :=
  c * ((encProd enc (encProd encUnary encUnary) (x, p, t)).length + 1) ^ d +
    (encProd encNat encNat (1, 1)).length

private theorem length_estimate_le {c d : ℕ}
    (hcd : ∀ a result,
      result ∈ (ProbComp.eval ((Function.uncurry fun x => Function.uncurry (A x)) a)).support →
        (encProd encNat encNat result).length ≤
          c * ((encProd enc (encProd encUnary encUnary) a).length + 1) ^ d)
    {x y : α} {p t : ℕ} (hy : (enc y).length ≤ (enc x).length) {e : ℕ × ℕ}
    (he : e ∈ (ProbComp.eval (R.nodeEstimate A p t y)).support) :
    (encProd encNat encNat e).length ≤ estBound enc c d x p t := by
  unfold estBound
  unfold nodeEstimate at he
  by_cases h0 : R.len y = 0
  · simp only [h0, ↓reduceIte, ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at he
    subst he
    have h1 := length_encNat_mono (show (if [] ∈ W y then 1 else 0) ≤ 1 by split_ifs <;> omega)
    enc_len at h1 ⊢
  · simp only [h0, ↓reduceIte] at he
    have h := hcd (y, p, t) e he
    have hle : (encProd enc (encProd encUnary encUnary) (y, p, t)).length ≤
        (encProd enc (encProd encUnary encUnary) (x, p, t)).length := by
      enc_len
    have := Nat.mul_le_mul_left c (Nat.pow_le_pow_left (Nat.add_le_add_right hle 1) d)
    omega

/-- The sampler input `(x, q)` with the root estimate. -/
private abbrev encLoop (enc : α ↪ List Bool) : (α × ℕ) × (ℕ × ℕ) ↪ List Bool :=
  encProd (encProd enc encUnary) (encProd encNat encNat)

/-- **One trial is strict PPT** on the instance, the accuracy and the root estimate. The loop
invariant: the current node is no longer than `x`, at most `i` bits are recorded, a running walk
has `len x - i` levels left, and the estimate is the root estimate or one returned at a node no
longer than `x`. -/
private theorem isPPTOn_trial
    (hA : IsPPTOn (encProd enc (encProd encUnary encUnary)) (encProd encNat encNat)
      (Function.uncurry fun x => Function.uncurry (A x))) :
    IsPPTOn (encLoop enc) (encSilentOption encBits)
      (fun a : (α × ℕ) × (ℕ × ℕ) => R.trial A a.1.1 a.1.2 a.2) := by
  obtain ⟨c, d, hcd⟩ := hA.length_le
  have _ := R.len_polytime
  have hlen : ComputableInPolyTime (fun a : (α × ℕ) × (ℕ × ℕ) => R.len a.1.1) (encLoop enc)
      encUnary := by polytime
  have hP : ComputableInPolyTime (fun a : (α × ℕ) × (ℕ × ℕ) => counterAccuracy (R.len a.1.1))
      (encLoop enc) encUnary := by polytime [counterAccuracy]
  have hT : ComputableInPolyTime (fun a : (α × ℕ) × (ℕ × ℕ) => precision (R.len a.1.1) a.1.2)
      (encLoop enc) encUnary := by polytime [precision]
  have hM : ComputableInPolyTime (fun a : (α × ℕ) × (ℕ × ℕ) => damping (R.len a.1.1))
      (encLoop enc) encUnary := by polytime [damping]
  have hstep := R.isPPTOn_walkStep A hA hP hT hM hT
  have hloop := IsPPTOn.iterateWith_spec (input := encLoop enc) (stateEncoding := encWalkState enc)
    (initial := fun a => ⟨a.1.1, a.2, [], true⟩)
    (step := fun a => R.walkStep A (counterAccuracy (R.len a.1.1)) (precision (R.len a.1.1) a.1.2)
      (damping (R.len a.1.1)) (precision (R.len a.1.1) a.1.2))
    hlen (by fun_prop) hstep
    (fun a i s => (enc s.node).length ≤ (enc a.1.1).length ∧ s.bits.length ≤ i ∧
      (s.running = true → R.len s.node + i = R.len a.1.1) ∧
      (s.est = a.2 ∨ (encProd encNat encNat s.est).length ≤
        estBound enc c d a.1.1 (counterAccuracy (R.len a.1.1)) (precision (R.len a.1.1) a.1.2)))
    (fun _ => ⟨le_rfl, by simp, fun _ => by simp, Or.inl rfl⟩)
    (fun a i s hi ⟨henc, hacc, hrun, hest⟩ s' hs' => by
      rcases R.mem_support_walkStep A hs' with ⟨hdead, rfl⟩ | ⟨halive, e₀, he₀, e₁, he₁, o, rfl⟩
      · exact ⟨henc, hacc.trans (Nat.le_succ i), fun h => absurd (hdead ▸ h) Bool.false_ne_true,
          hest⟩
      · have hrun' := hrun halive
        have hpos : 0 < R.len s.node := by omega
        cases o with
        | none =>
          exact ⟨henc, hacc.trans (Nat.le_succ i), fun h => absurd h Bool.false_ne_true, hest⟩
        | some b =>
          simp only [advance, Option.isSome_some, ↓reduceIte, Option.getD_some]
          refine ⟨(R.length_child_le s.node hpos b).trans henc, ?_, fun _ => ?_, Or.inr ?_⟩
          · rw [List.length_cons]
            omega
          · rw [R.len_child s.node hpos b]
            omega
          · cases b
            · exact R.length_estimate_le A hcd
                ((R.length_child_le s.node hpos false).trans henc) he₀
            · exact R.length_estimate_le A hcd
                ((R.length_child_le s.node hpos true).trans henc) he₁)
    (size := fun a => 2 * (enc a.1.1).length + 1 +
      (2 * ((encProd encNat encNat a.2).length +
        estBound enc c d a.1.1 (counterAccuracy (R.len a.1.1)) (precision (R.len a.1.1) a.1.2)) +
        1 + (2 * R.len a.1.1 + 2)))
    (by growth_poly)
    (fun a i s hi ⟨henc, hacc, _, hest⟩ => by
      have hE : (encProd encNat encNat s.est).length ≤ (encProd encNat encNat a.2).length +
          estBound enc c d a.1.1 (counterAccuracy (R.len a.1.1))
            (precision (R.len a.1.1) a.1.2) := by
        rcases hest with h | h
        · rw [h]
          omega
        · omega
      enc_len [encWalkState_apply, encWalkStateFields, List.length_singleton] at hE ⊢)
  have hfinish :
      ComputableInPolyTime (walkFinish W) (encWalkState enc) (encSilentOption encBits) := by
    have _ := R.nil_mem_polytime
    polytime [walkFinish]
  refine (hloop.1.map hfinish).congr fun a => ?_
  rw [R.trial_eq]

/-- **The counting-to-sampling sampler is strict PPT** on the instance and the unary accuracy
`q`, when the counter is strict PPT on the instance and its unary parameters. It makes at most
`1 + 2 ℓ · trials q` counter calls, with `ℓ = len x`, on instances no longer than `x`. -/
theorem isPPTOn_sampler
    (hA : IsPPTOn (encProd enc (encProd encUnary encUnary)) (encProd encNat encNat)
      (Function.uncurry fun x => Function.uncurry (A x))) :
    IsPPTOn (encProd enc encUnary) (encSilentOption encBits) (Function.uncurry (R.sampler A)) := by
  have htrial := R.isPPTOn_trial A hA
  have hjoin : ComputableInPolyTime (Option.join (α := List Bool))
      (encSilentOption (encSilentOption encBits)) (encSilentOption encBits) :=
    (by fun_prop : ComputableInPolyTime (fun o : Option (Option (List Bool)) => o.getD none)
      _ _).of_enc_eq fun o => by cases o <;> rfl
  ppt [Function.uncurry, sampler, counterAccuracy, precision, trials]

/-- **Approximate counting gives almost uniform sampling** [Jerrum, Valiant and
Vazirani][JerrumValiantVazirani1986]: for a one-bit self-reducible witness family, a fully
polynomial randomized approximation scheme `A` for the number of witnesses yields a fully
polynomial almost uniform generator (the one-bit case of Theorem 6.3). The
extra precision bits account for the maximum possible number of witnesses. -/
theorem isFPAUS_of_isFPRAS (hA : IsFPRAS enc (fun x => (W x).card) A) :
    IsFPAUS enc W (R.atWitnessPrecision (R.sampler A)) :=
  R.isFPAUS_atWitnessPrecision (R.isPPTOn_sampler A hA.1)
    (fun x q _ => R.sampler_eq_zero_of_notMem A x q) (R.closeTo_sampler_of_isFPRAS hA)

include R in
/-- **The class form**: a one-bit self-reducible witness family whose witness counts have a fully
polynomial randomized approximation scheme has a fully polynomial almost uniform sampler. -/
theorem mem_FPAUS_of_mem_FPRAS (hW : (fun x => (W x).card) ∈ FPRAS enc) : W ∈ FPAUS enc :=
  let ⟨A, hA⟩ := hW
  ⟨R.atWitnessPrecision (R.sampler A), R.isFPAUS_of_isFPRAS A hA⟩

include R in
/-- **Sampling and counting are equivalent** for one-bit self-reducible witness families [Jerrum,
Valiant and Vazirani][JerrumValiantVazirani1986]: the family has a fully polynomial almost uniform
sampler exactly when its witness counts have a fully polynomial randomized approximation scheme. -/
theorem mem_FPAUS_iff_mem_FPRAS : W ∈ FPAUS enc ↔ (fun x => (W x).card) ∈ FPRAS enc :=
  ⟨R.mem_FPRAS_of_mem_FPAUS, R.mem_FPAUS_of_mem_FPRAS⟩

end Cslib.Complexity.SelfReducible
