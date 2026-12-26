/-
Copyright (c) 2026 Richard Dodson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Richard Dodson
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.Oracle.Time.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds
public import CslibFrontier.Languages.Probabilistic.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.Oracle.Iteration
import CslibFrontier.Computability.Probabilistic.Oracle.Time
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.Oracle.Normalization
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Languages.Probabilistic.QueryCount.Iterate
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Foundations.Data.List.WordsLe

/-!
# A countdown loop of queries at an explicit clock

Library infrastructure (no cited result): a program prepares a state from its input and keeps a
framed word for later. It then repeats one round until a counter in the state is `0`: send a request
computed from the state on one channel, keep a prefix of the reply of a length computed from the
state, and update the state from the old state and the kept reply. Last, it computes its output from
the kept word and the final state. Every deterministic part is given by a `ComputableInOWithOutput`
certificate. An invariant on the states reachable from a first state `s₀` bounds the cost of a round
by `round s₀` and the length of a state by `L s₀`, and on the final state reached from the prepared
state it bounds the cost of the output by `finish a`. One machine then runs the program within a
constant times `read a + (remaining s₀ + 1) (round s₀ + L s₀ + 1) + finish a + 1` steps, with `s₀`
the prepared state, and makes at most `remaining s₀` queries. As in `Capture.lean`, the loop's clock
depends only on the prepared state.

## Main definitions

* `Cslib.Probability.countdownStep`: one round.

## Main results

* `Cslib.Probability.exists_computesOracleInTimeAndQueriesOn_countdown`: the clock and the query
  count of the whole program.
-/

public section

namespace Cslib.Probability

open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapePTM

/-- One round of a countdown loop: send `request s` on channel `op`, keep the first `limit s`
bits of the reply, and update the state from the old state and the kept bits. -/
@[expose] def countdownStep {σ Operation : Type} (op : Operation) (request : σ → List Bool)
    (limit : σ → ℕ) (update : σ × List Bool → σ) (s : σ) : FunctionOracleComp Operation σ := do
  let reply ← List.take (limit s) <$>
    ProbOracleComp.query (spec := fun _ : Operation × List Bool => List Bool) (op, request s)
  pure (update (s, reply))

/-- One round as a clean phase: prepare the request, keep a framed copy of the state, query,
and update. The update is charged at its largest cost over replies of at most `limit s` bits. -/
private theorem countdownStep_tidy {σ Operation : Type} [DecidableEq Operation]
    [Finite Operation] {state : σ ↪ List Bool} (op : Operation) {request : σ → List Bool}
    {limit : σ → ℕ} {update : σ × List Bool → σ} {Tq Sq : σ → ℕ}
    {Tu Su : σ × List Bool → ℕ}
    (hrequest :
      ComputableInOWithOutput (fun s => (request s, limit s)) state (encProd encBits encUnary)
      Tq Sq)
    (hupdate : ComputableInOWithOutput update (encProd state encBits) state Tu Su) :
    ∃ c, Internal.Oracle.ComputesTidilyInTimeOn state state
      (fun s => c * (Tq s + (List.wordsLe Bool (limit s)).sup (fun r => Tu (s, r)) +
        (state s).length + 1))
      (countdownStep op request limit update) := by
  have hF := ComputableInOWithOutput.delimit' (ComputableInOWithOutput.of_eq (encIn := state)
    (encMid := encBits) (f := fun s : σ => state s) fun _ => rfl)
  obtain ⟨cq, hcq⟩ := hrequest.length_le_time
  have hq : Internal.Oracle.ComputesTidilyInTimeOn (Operation := Operation)
      (encProd encBits encUnary) encBits (fun v => 4 * v.1.length + 2 * v.2 + 6)
      (fun v => List.take v.2 <$>
        ProbOracleComp.query (spec := fun _ : Operation × List Bool => List Bool) (op, v.1)) :=
    ⟨inferInstance, _, _, inferInstance, queryTakePTM op, fun v => by
      simpa using (runsWords_queryTakePTM op v.1 v.2 []).computesTidily_map⟩
  obtain ⟨c, h⟩ := hq.map_with_retained (frame := state) (keep := id) (post := update)
    (read := fun s => Tq s + (state s).length) (Sp := Sq) (Sk := fun s => (state s).length)
    (finish := fun s => (List.wordsLe Bool (limit s)).sup (fun r => Tu (s, r)))
    (hrequest.mono 1 (fun s => by omega) (fun s => by omega))
    (hF.mono 1 (fun s => by omega) (fun s => by omega)) hupdate
    (fun s State oracle st z hz => by
      rw [ProbOracleComp.runWith_map] at hz
      obtain ⟨⟨b, t⟩, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
      exact Finset.le_sup (f := fun r => Tu (s, r)) (List.mem_wordsLe.2 (List.length_take_le _ _)))
  have hprog : countdownStep op request limit update = fun s =>
      (fun b => update (id s, b)) <$> (List.take (limit s) <$>
        ProbOracleComp.query (spec := fun _ : Operation × List Bool => List Bool)
          (op, request s)) := by
    funext s
    simp only [countdownStep, bind_pure_comp, id_eq]
  rw [hprog]
  refine ⟨c * (4 * cq + 8), h.mono fun s => ?_⟩
  have hlen := hcq s
  simp only [encProd_apply, List.length_append, length_delimit, encBits_apply, encUnary_apply,
    List.length_replicate] at hlen
  nlinarith [Nat.zero_le (c * Tq s), Nat.zero_le (c * (state s).length),
    Nat.zero_le (c * (List.wordsLe Bool (limit s)).sup (fun r => Tu (s, r)))]

/-- The counter's zero test as a clean phase: the word `[]` at `0`, `[true]` otherwise. -/
private theorem countdownZero_tidy {σ Operation : Type} [DecidableEq Operation]
    [Finite Operation] {state : σ ↪ List Bool} {remaining : σ → ℕ} {Tz Sz : σ → ℕ}
    (hzero : ComputableInOWithOutput (fun s => decide (remaining s = 0)) state encBool Tz Sz) :
    ∃ c, Internal.Oracle.ComputesTidilyInTimeOn state encBits
      (fun s => c * (Tz s + (state s).length + 1))
      (fun s => (pure (if remaining s = 0 then [] else [true]) :
        FunctionOracleComp Operation (List Bool))) := by
  have h :=
    ComputableInOWithOutput.ite (encMid := encBits) hzero
    (ComputableInOWithOutput.const ([] : List Bool))
    (ComputableInOWithOutput.const [true])
  obtain ⟨c, _, k, Q, hQ, M, hM⟩ :=
    Internal.Oracle.ComputesTidilyInTimeOn.of_inO (Operation := Operation) h
  refine ⟨2 * c, inferInstance, k, Q, hQ, M, fun x => ?_⟩
  refine ((hM x).mono ?_).congr fun State oracle s => ?_
  · simp only [ite_self]
    nlinarith
  · simp [decide_eq_true_eq]

private theorem computesOracleInTimeOn_of_tidy {Operation α β : Type} [DecidableEq Operation]
    {input : α ↪ List Bool} {output : β ↪ List Bool} {t : α → ℕ}
    {program : α → FunctionOracleComp Operation β}
    (h : Internal.Oracle.ComputesTidilyInTimeOn input output t program) :
    ComputesOracleInTimeOn input output t program := by
  obtain ⟨hops, k, Q, hQ, M, hM⟩ := h
  exact ⟨hops, k, Q, hQ, M, fun a State oracle s =>
    ⟨((hM a).runOracle oracle s).symm,
      ((hM a) []).halted oracle s (M.initialConfig (input a))
        (Cfg.init_eq_wordsCfg M.initial (input a)) (fun _ => rfl)⟩⟩

/-- A polynomial-time oracle round decreasing a binary or unary counter
runs to completion in time linear in the number of rounds times a polynomial
in the maximum encoded state size. The loop returns its entire final state. -/
theorem IsOraclePPTOn.exists_time_iterate_to_zero {σ Operation : Type} [DecidableEq Operation]
    {enc : σ ↪ List Bool} {step : σ → FunctionOracleComp Operation σ} {remaining size : σ → ℕ}
    (hp : IsOraclePPTOn enc enc step) (hne : ∀ a, enc a ≠ [])
    (htest : ComputableInPolyTime (fun a => decide (remaining a = 0)) enc encBool)
    (hdec : ∀ a, 0 < remaining a → ∀ b ∈ OracleComp.support (step a),
      remaining b + 1 = remaining a)
    (inv : σ → ℕ → σ → Prop) (hbase : ∀ a, inv a 0 a)
    (hpreserve : ∀ a i x, i < remaining a → inv a i x →
      ∀ y ∈ OracleComp.support (step x), inv a (i + 1) y)
    (hbound : ∀ a i x, i ≤ remaining a → inv a i x → (enc x).length ≤ size a) :
    ∃ Q : ℕ → ℕ, Cslib.PolynomiallyBounded Q ∧
      ComputesOracleInTimeOn enc enc (fun a => (remaining a + 1) * Q (size a))
        (fun a => OracleComp.iterate (remaining a) step a) := by
  obtain ⟨Q, hQ, h, -⟩ := hp.oraclePhase.exists_time_iterate_to_zero
    hne htest hdec inv hbase hpreserve hbound
  exact ⟨Q, hQ, computesOracleInTimeOn_of_tidy h⟩

/-- **A countdown loop of queries at an explicit clock.** Let a program prepare a state from its
input and keep a framed word, each within `read a` steps, then run `countdownStep` until the
counter `remaining` of the state is `0`, and compute its output from the kept word and the final
state. Suppose that each round from a state with a positive counter decreases it by one, and that
an invariant `inv s₀ i s`, holding at `s₀` itself and preserved by every round with a reply of at
most `limit s` bits, bounds the cost of a round from `s` by `round s₀` (the certificates of the
request, the update and the zero test) and the length of `s` by `L s₀`, and on the final state
from the prepared state bounds the cost of the output by `finish a`. Then one machine runs the
program within a constant times `read a + (remaining s₀ + 1) (round s₀ + L s₀ + 1) + finish a + 1`
steps, with `s₀ = prepare a`, and makes at most `remaining s₀` queries. -/
theorem exists_computesOracleInTimeAndQueriesOn_countdown
    {α σ κ δ Operation : Type} [DecidableEq Operation] [Finite Operation]
    {input : α ↪ List Bool} {state : σ ↪ List Bool} {frame : κ ↪ List Bool}
    {output : δ ↪ List Bool} (op : Operation)
    {prepare : α → σ} {keep : α → κ} {request : σ → List Bool} {limit : σ → ℕ}
    {update : σ × List Bool → σ} {remaining : σ → ℕ} {post : κ × σ → δ}
    {read finish Sprepare Skeep : α → ℕ} {round L : σ → ℕ}
    {Tq Sq Tz Sz : σ → ℕ} {Tu Su : σ × List Bool → ℕ} {Tp Sp : κ × σ → ℕ}
    (hprepare : ComputableInOWithOutput prepare input state read Sprepare)
    (hkeep : ComputableInOWithOutput (fun a => delimit (frame (keep a))) input encBits read Skeep)
    (hrequest :
      ComputableInOWithOutput (fun s => (request s, limit s)) state (encProd encBits encUnary)
      Tq Sq)
    (hupdate : ComputableInOWithOutput update (encProd state encBits) state Tu Su)
    (hzero : ComputableInOWithOutput (fun s => decide (remaining s = 0)) state encBool Tz Sz)
    (hpost : ComputableInOWithOutput post (encProd frame state) output Tp Sp)
    (hne : ∀ s, state s ≠ [])
    (hdec : ∀ s reply, 0 < remaining s → reply.length ≤ limit s →
      remaining (update (s, reply)) + 1 = remaining s)
    (inv : σ → ℕ → σ → Prop) (hbase : ∀ s₀, inv s₀ 0 s₀)
    (hpreserve : ∀ s₀ i s reply, i < remaining s₀ → inv s₀ i s →
      reply.length ≤ limit s → inv s₀ (i + 1) (update (s, reply)))
    (hround : ∀ s₀ i s reply, i ≤ remaining s₀ → inv s₀ i s → reply.length ≤ limit s →
      Tq s + Tu (s, reply) + Tz s ≤ round s₀)
    (hbound : ∀ s₀ i s, i ≤ remaining s₀ → inv s₀ i s → (state s).length ≤ L s₀)
    (hfinish : ∀ a s, inv (prepare a) (remaining (prepare a)) s → Tp (keep a, s) ≤ finish a) :
    ∃ c, ComputesOracleInTimeAndQueriesOn input output
      (fun a => c * (read a + (remaining (prepare a) + 1) *
        (round (prepare a) + L (prepare a) + 1) + finish a + 1))
      (fun a => remaining (prepare a))
      (fun a => (fun s => post (keep a, s)) <$>
        OracleComp.iterate (remaining (prepare a)) (countdownStep op request limit update)
          (prepare a)) := by
  obtain ⟨cs, hs⟩ := countdownStep_tidy op hrequest hupdate
  obtain ⟨cz, hz⟩ := countdownZero_tidy (Operation := Operation) hzero
  let step := countdownStep op request limit update
  have hsupp : ∀ x y, y ∈ OracleComp.support (step x) →
      ∃ reply : List Bool, reply.length ≤ limit x ∧ y = update (x, reply) := by
    intro x y hy
    simp only [step, countdownStep] at hy
    supp_cases hy
    exact ⟨_, List.length_take_le _ _, rfl⟩
  let tRound (s₀ : σ) := (2 * cz + cs) * (3 * round s₀ + L s₀ + 1)
  have hR := Internal.Oracle.ComputesTidilyInTimeOn.iterate_to_zero hs hne hz
    (fun x hx y hy => by
      obtain ⟨reply, hl, rfl⟩ := hsupp x y hy
      exact hdec x reply hx hl)
    inv hbase
    (fun s₀ i x hi hx y hy => by
      obtain ⟨reply, hl, rfl⟩ := hsupp x y hy
      exact hpreserve s₀ i x reply hi hx hl)
    (tRound := tRound)
    (fun s₀ i x hi hx => by
      have h0 := hround s₀ i x [] hi hx (Nat.zero_le _)
      have hU : (List.wordsLe Bool (limit x)).sup (fun r => Tu (x, r)) ≤ round s₀ :=
        Finset.sup_le fun r hr => by
          have := hround s₀ i x r hi hx (List.mem_wordsLe.1 hr)
          omega
      have hb := hbound s₀ i x hi hx
      dsimp only [tRound]
      nlinarith [Nat.zero_le (cz * Tz x), Nat.zero_le (cs * Tq x)])
    (L := L) hbound
  have hfin : ∀ a (State : Type) (oracle : Operation × List Bool → StateT State PMF (List Bool))
      (st : State), ∀ z ∈ (ProbOracleComp.runWith oracle
        (OracleComp.iterate (remaining (prepare a)) step (prepare a)) st).support,
        Tp (keep a, z.1) ≤ finish a := by
    intro a State oracle st z hz
    have hz' := ProbOracleComp.mem_support_of_mem oracle hz
    refine hfinish a z.1 (OracleComp.iterate_invariant (step := step)
      (count := remaining (prepare a)) (initial := prepare a) (inv (prepare a))
      (hbase _) (fun i x hi hx y hy => ?_) z.1 hz')
    obtain ⟨reply, hl, rfl⟩ := hsupp x y hy
    exact hpreserve _ i x reply hi hx hl
  obtain ⟨c, hM⟩ := hR.map_with_retained hprepare hkeep hpost hfin
  have hstepQ (x : σ) : (step x).IsQueryBounded 1 :=
    ProbOracleComp.isCostBounded_query_map_bind fun _ => OracleComp.IsCostBounded.pure _ 0
  refine ⟨c * (6 * cz + 3 * cs + 43), (computesOracleInTimeOn_of_tidy hM).mono fun a => ?_,
    fun a => ?_⟩
  · dsimp only [tRound]
    generalize remaining (prepare a) = r
    generalize round (prepare a) = q
    generalize L (prepare a) = l
    rw [Nat.mul_assoc]
    apply Nat.mul_le_mul_left
    nlinarith [Nat.zero_le (r * q), Nat.zero_le (r * l), Nat.zero_le ((2 * cz + cs) * q),
      Nat.zero_le ((2 * cz + cs) * (r * q)), Nat.zero_le ((2 * cz + cs) * (r * l)),
      Nat.zero_le ((2 * cz + cs) * r), Nat.zero_le ((2 * cz + cs) * l)]
  · change ProbOracleComp.IsQueryBounded ((fun s => post (keep a, s)) <$> _) _
    rw [map_eq_bind_pure_comp]
    exact (OracleComp.IsCostBounded.iterate hstepQ _ _).bind_pure.mono (Nat.mul_one _).le

end Cslib.Probability
