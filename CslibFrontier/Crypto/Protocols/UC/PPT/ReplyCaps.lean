/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.PPT.Link
public import CslibFrontier.Crypto.Protocols.UC.RuntimeCompositionConcrete
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Crypto.Protocols.UC.PPT.Composition
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.SuppCases

/-!
# Numeric reply caps for UC machine families

Library infrastructure (no cited theorem) toward `#1212` and `#11047`: a fixed-schedule numeric
counterpart of `Machine.IsReplyBounded`, used to derive the execution-boundary reply bound
`Computational.ExecReplyBoundedOn` of the concrete `RuntimeBudget` layer from separate bounds on
the protocol and on the adversary.

`Machine.RepliesWithin M iI iE inCap outCap` states that whenever every imported reply encodes to at
most `inCap κ` bits, every exported reply encodes to at most `outCap κ` bits. Imported replies are
typed and untruncated, and longer imported replies are left unconstrained, so a relaying adversary
such as `dummyAdversary` satisfies it with `outCap = inCap` over reply types with unbounded
encodings, whereas an adversary whose own replies exceed `outCap κ` is excluded.

## Main definitions

* `Cslib.Crypto.Protocols.UC.WordInterface.fittingReplies`: replies whose encodings fit in `b` bits.
* `Cslib.Crypto.Protocols.UC.Machine.RepliesWithin`: numeric exported-reply cap under an
  imported-reply cap.

## Main results

* `Cslib.Crypto.Protocols.UC.Machine.IsReplyBounded.exists_repliesWithin`: a globally reply-bounded
  family has a polynomially bounded exported cap at every polynomially bounded imported cap.
* `Cslib.Crypto.Protocols.UC.Machine.repliesWithin_id`,
  `Cslib.Crypto.Protocols.UC.Machine.RepliesWithin.comp`,
  `Cslib.Crypto.Protocols.UC.Machine.RepliesWithin.routeCorrupt`: explicit caps for the forwarding
  machine, sequential composition, and static-corruption routing.
* `Cslib.Crypto.Protocols.UC.Computational.execReplyBoundedOn_of_repliesWithin`:
  `Computational.ExecReplyBoundedOn` from a cap on the routed protocol and a cap on the adversary.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Turing.MultiTapeTM Cslib.Probability

variable {n : ℕ} {ιI ιJ ιE : Type} {I : ιI → Type} {J : ιJ → Type} {E : ιE → Type}
  {iI : WordInterface I} {iJ : WordInterface J} {iE : WordInterface E}

/-- Replies to the calls of a typed program over `I` whose encodings under `iI` have length at most
`b`; private samples are unrestricted. -/
@[expose] def WordInterface.fittingReplies (iI : WordInterface I) (b : ℕ) :
    (q : ℕ ⊕ ιI) → Set (probOracleSpec I q)
  | .inl _ => Set.univ
  | .inr q => {r | (iI.reply q r).length ≤ b}

/-- Every encoded reply that `M κ C` exports, in any activation from any state during which all
imported replies encode to at most `inCap κ` bits, has length at most `outCap κ`. This is the
fixed-schedule numeric counterpart of `Machine.IsReplyBounded`. -/
@[expose] def Machine.RepliesWithin (M : ℕ → Finset (Fin n) → Machine I E)
    (iI : WordInterface I) (iE : WordInterface E) (inCap outCap : ℕ → ℕ) : Prop :=
  ∀ κ C q s, ∀ x ∈ OracleComp.supportWith (iI.fittingReplies (inCap κ)) (((M κ C).handle q).run s),
    (iE.reply q x.1).length ≤ outCap κ

/-- `Machine.RepliesWithin` is monotone in the exported cap. -/
theorem Machine.RepliesWithin.mono {M : ℕ → Finset (Fin n) → Machine I E}
    {inCap outCap outCap' : ℕ → ℕ} (h : Machine.RepliesWithin M iI iE inCap outCap)
    (hout : ∀ κ, outCap κ ≤ outCap' κ) : Machine.RepliesWithin M iI iE inCap outCap' :=
  fun κ C q s x hx => (h κ C q s x hx).trans (hout κ)

/-- A globally reply-bounded family has a polynomially bounded exported cap at every polynomially
bounded imported cap. -/
theorem Machine.IsReplyBounded.exists_repliesWithin {M : ℕ → Finset (Fin n) → Machine I E}
    (h : Machine.IsReplyBounded M iI iE) {inCap : ℕ → ℕ} (hin : PolynomiallyBounded inCap) :
    ∃ outCap : ℕ → ℕ, PolynomiallyBounded outCap ∧
      Machine.RepliesWithin M iI iE inCap outCap := by
  obtain ⟨bound, hpoly, hle⟩ := h
  obtain ⟨c, d, hbound⟩ := hpoly.exists_le
  refine ⟨fun κ => c * (2 * κ + 2 * inCap κ + Nat.card (Finset (Fin n)) + 3) ^ d, by fun_prop,
    fun κ C q s x hx => ((hle ⟨κ, inCap κ, C⟩ q s x ?_).trans (hbound _)).trans ?_⟩
  · rw [ProbOracleComp.lowerWith, ProbOracleComp.simulate, OracleComp.support,
      OracleComp.supportWith_substitute]
    refine OracleComp.supportWith_mono (fun
      | .inl k => fun r _ => ?_
      | .inr q => fun r hr => ?_) _ hx
    · change r ∈ OracleComp.support (ProbOracleComp.sample (ProbComp.unifFin k))
      simp [PMF.uniformOfFintype_apply]
    · have := iI.mem_support_lowerWith_query q r (inCap κ) hr
      rwa [ProbOracleComp.lowerWith, ProbOracleComp.simulate_query] at this
  · refine Nat.mul_le_mul_left c (Nat.pow_le_pow_left ?_ d)
    have hC := length_encFinite_lt C
    enc_len [encPPTParam_apply, encPPTParamFields]

private theorem mem_supportWith_runFrom {α : Type} (M : Machine I J) {bI bJ : ℕ}
    (step : ∀ q s, ∀ y ∈ OracleComp.supportWith (iI.fittingReplies bI) ((M.handle q).run s),
      (iJ.reply q y.1).length ≤ bJ)
    (prog : ProbOracleComp J α) (s : M.State) {x : α × M.State}
    (hx : x ∈ OracleComp.supportWith (iI.fittingReplies bI) (M.runFrom prog s)) :
    x.1 ∈ OracleComp.supportWith (iJ.fittingReplies bJ) prog := by
  induction prog using OracleComp.induction generalizing s x with
  | pure a =>
    obtain rfl := OracleComp.eq_of_mem_supportWith_pure (by exact hx)
    rfl
  | query_bind q cont ih =>
    change x ∈ OracleComp.supportWith _ (M.runFrom (OracleComp.query q >>= cont) s) at hx
    rw [Machine.runFrom_bind] at hx
    supp_cases hx with ⟨y, hy, hx'⟩
    refine OracleComp.mem_supportWith_freeMBind_iff.mpr ⟨y.1, ?_, ih y.1 y.2 hx'⟩
    rw [OracleComp.supportWith_query]
    cases q with
    | inl k => trivial
    | inr q =>
      change y ∈ OracleComp.supportWith _ (M.runFrom (ProbOracleComp.query q) s) at hy
      rw [Machine.runFrom_query] at hy
      exact step q s y hy

/-- If each external call of `prog` is interpreted by a program whose results fit in `b` bits, and
private samples are kept, then every result is a result of `prog` on replies fitting in `b`
bits. -/
theorem mem_supportWith_fittingReplies_of_interpret {ιO α : Type} {O : ιO → Type}
    {iO : WordInterface O} {b c : ℕ} {f : (q : ιI) → ProbOracleComp O (I q)}
    (hf : ∀ q, ∀ r ∈ OracleComp.supportWith (iO.fittingReplies c) (f q),
      (iI.reply q r).length ≤ b) {prog : ProbOracleComp I α} {x : α}
    (hx : x ∈ OracleComp.supportWith (iO.fittingReplies c) (OracleComp.interpret
      (OracleComp.sumHandler
        (fun k => OracleComp.query (spec := probOracleSpec O) (Sum.inl k)) f) prog)) :
    x ∈ OracleComp.supportWith (iI.fittingReplies b) prog := by
  rw [OracleComp.supportWith_interpret] at hx
  exact OracleComp.supportWith_mono (fun | .inl _ => Set.subset_univ _ | .inr q => hf q) _ hx

/-- Sequential composition feeds the callee's exported cap to the caller's imported cap. -/
theorem Machine.RepliesWithin.comp {A : ℕ → Finset (Fin n) → Machine J E}
    {D : ℕ → Finset (Fin n) → Machine I J} {inCap midCap outCap : ℕ → ℕ}
    (hA : Machine.RepliesWithin A iJ iE midCap outCap)
    (hD : Machine.RepliesWithin D iI iJ inCap midCap) :
    Machine.RepliesWithin (fun κ C => (A κ C).comp (D κ C)) iI iE inCap outCap :=
  fun κ C q s x hx => by
    obtain ⟨y, hy, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp (by exact hx)
    exact hA κ C q s.1 y.1 (mem_supportWith_runFrom (D κ C) (hD κ C) _ s.2 hy)

/-- The forwarding machine `Machine.id` (hence `dummyAdversary`) exports exactly the cap it
imports. -/
theorem Machine.repliesWithin_id (iE : WordInterface E) (cap : ℕ → ℕ) :
    Machine.RepliesWithin (n := n) (fun _ _ => Machine.id E) iE iE cap cap :=
  fun _ _ q s x hx => by
    change x ∈ OracleComp.supportWith _ (ProbOracleComp.query q >>= fun r => pure (r, s)) at hx
    supp_cases hx [ProbOracleComp.supportWith_query] with ⟨r, hr, rfl⟩
    exact hr

/-- Static-corruption routing adds one sum bit and the constant `none` reply to the cap. -/
theorem Machine.RepliesWithin.routeCorrupt {In Out NetQ NetR : Type}
    {party : WordPort (Fin n × In) (Option Out)} {net : WordPort NetQ NetR}
    {M : ℕ → Finset (Fin n) → Machine I (protocolSpec n In Out NetQ NetR)}
    {inCap outCap : ℕ → ℕ}
    (h : Machine.RepliesWithin M iI (WordInterface.protocol party net) inCap outCap) :
    Machine.RepliesWithin (fun κ C => routeCorrupt C (M κ C)) iI
      (WordInterface.protocol party (WordPort.sum party net)) inCap
      (fun κ => outCap κ + (party.reply none).length + 1) := fun κ C q => by
  rcases q with ⟨i, inp⟩ | ⟨i, inp⟩ | nq <;> simp only [UC.routeCorrupt, UC.routeNet,
    WordInterface.protocol, WordInterface.sum, WordInterface.net, WordPort.sum] <;> intro s x hx
  · split_ifs at hx with hi
    · obtain rfl := OracleComp.eq_of_mem_supportWith_pure hx
      exact (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
    · exact (h κ C (.inl (i, inp)) s x hx).trans (by omega)
  · split_ifs at hx with hi
    · rw [StateT.run_map] at hx
      obtain ⟨y, hy, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hx
      rw [encSum_inl, List.length_cons]
      exact Nat.succ_le_succ ((h κ C (.inl (i, inp)) s y hy).trans (Nat.le_add_right _ _))
    · obtain rfl := OracleComp.eq_of_mem_supportWith_pure hx
      enc_len
  · rw [StateT.run_map] at hx
    obtain ⟨y, hy, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hx
    rw [encSum_inr, List.length_cons]
    exact Nat.succ_le_succ ((h κ C (.inr nq) s y hy).trans (Nat.le_add_right _ _))

private theorem mem_supportWith_of_mem_closeEval {α : Type} {p : ProbOracleComp OracleSpec.empty α}
    (b : ℕ) {x : α} (hx : x ∈ (Machine.closeEval p).support) :
    x ∈ OracleComp.supportWith (WordInterface.empty.fittingReplies b) p := by
  induction p using OracleComp.induction with
  | pure a => exact Machine.mem_support_closeEval_pure.mp hx
  | query_bind q cont ih =>
    cases q with
    | inr q => exact q.elim
    | inl k =>
      obtain ⟨a, _, ha⟩ := Machine.mem_support_closeEval_bind.mp (by exact hx)
      refine OracleComp.mem_supportWith_freeMBind_iff.mpr ⟨a, ?_, ih a ha⟩
      rw [OracleComp.supportWith_query]
      trivial

/-- Execution-boundary reply bound from separate caps: if the corruption-routed protocol replies
within `netCap κ` and `outCap κ` bits, and the adversary replies on its control port within
`outCap κ` bits whenever its network replies fit in `netCap κ` bits, then `execMachine π A κ C`
satisfies `Computational.ExecReplyBoundedOn` at `outCap κ`. -/
theorem Computational.execReplyBoundedOn_of_repliesWithin {In Out NetQ NetR AdvQ AdvR : Type}
    {party : WordPort (Fin n × In) (Option Out)} {net : WordPort NetQ NetR}
    {control : WordPort AdvQ AdvR}
    {π : Protocol n In Out NetQ NetR} {A : ExecAdversary n In Out NetQ NetR AdvQ AdvR}
    {netCap outCap : ℕ → ℕ}
    (hπ : Machine.RepliesWithin (fun κ C => corruptRouter C (π κ C)) WordInterface.empty
      (WordInterface.protocol party (WordPort.sum party net)) (fun _ => 0)
      (fun κ => min (netCap κ) (outCap κ)))
    (hA : Machine.RepliesWithin A (WordInterface.net (WordPort.sum party net))
      (WordInterface.net control) netCap outCap) (κ : ℕ) (C : Finset (Fin n)) :
    ExecReplyBoundedOn party control π A κ C (outCap κ) := by
  refine ⟨fun _ => True, fun _ _ => trivial, fun q s x _ hx => ⟨?_, trivial⟩⟩
  obtain ⟨y, hy, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp
    (by exact mem_supportWith_of_mem_closeEval 0 hx)
  have hr := mem_supportWith_runFrom (corruptRouter C (π κ C)) (hπ κ C) _ s.2 hy
  rcases q with p | aq
  · obtain ⟨r, hr, hy'⟩ := OracleComp.mem_supportWith_bind_iff.mp (by exact hr)
    rw [ProbOracleComp.supportWith_query] at hr
    exact (congrArg (fun z => (party.reply z.1).length)
      (OracleComp.eq_of_mem_supportWith_pure hy')).trans_le (le_trans hr (min_le_right _ _))
  · refine hA κ C aq s.1 y.1 ?_
    refine mem_supportWith_fittingReplies_of_interpret (fun q r hr => ?_) hr
    rw [ProbOracleComp.supportWith_query] at hr
    exact le_trans hr (min_le_left _ _)

end Cslib.Crypto.Protocols.UC
