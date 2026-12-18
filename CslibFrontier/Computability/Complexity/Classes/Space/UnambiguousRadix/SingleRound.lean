/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Space.UnambiguousRadix.DoubleCounting
import CslibFrontier.Computability.Complexity.Problems.STCON.SeedScheduler.Replay
import CslibFrontier.Foundations.Data.Nat.BinarySize
import CslibFrontier.Tactic.EncLen

/-!
# Single-round Justesen seed-scheduler correctness, clock, and space bounds

This module lifts the double-counting callback contracts from
`CslibFrontier.Computability.Complexity.Classes.Space.UnambiguousRadix.DoubleCounting` through the
retained source round, the full source loop, and the Justesen seed scheduler for a single radix
round `j` and sink selector `mode`. It proves that `roundSeedScheduler ntm w j mode`:

1. halts on every selector branch within `radixSeedSchedulerClock k (roundRadix State w.length j)`;
2. keeps every reachable encoded state within `cSched k State * (j + Nat.log2 w.length + 1)` bits;
3. admits a unique first-halting choice trace producing a reply, whose reachability bit decides
   `modeRoundInstance ntm w j mode ∈ STCON`.

## Main definitions

* `Cslib.Complexity.UnambiguousRadix.SingleRoundSpec`: named specification structure bundling the
  halting clock, linear state-length bound, and unique correct trace for a single round `j`.

## Main results

* `Cslib.Complexity.UnambiguousRadix.modeSeedScheduler_single_round`: establishes
  `SingleRoundSpec ntm w j mode` for every input `w`, round `j`, and sink mode `mode`.

## Implementation notes

The retained source-round, source-loop, and pure reference-controller (`modeRefScan`) lemmas remain
`private` to this module; the outer trace analysis imports only `SingleRoundSpec` and
`modeSeedScheduler_single_round`.
-/

public section

namespace Cslib.Complexity.UnambiguousRadix

open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeTM.ComputableInSpaceWithOutput
open _root_.Turing.MultiTapeNTM _root_.Turing.MultiTapeNTM.ConfigurationGraph
open _root_.Turing.DoubleCounting _root_.Turing.QueryMachine.Subdivision
open Cslib.Code.JustesenFamily Cslib.DoubleCounting Cslib.LayeredDigraph.Subdivision
open Cslib.Reachability.Hoza

section SingleRound

variable {k : ℕ} {State : Type} [Fintype State]

/-! ### Retained source-round and full source-loop layers -/

private theorem modeRetainedSourceRound_withInit
    (ntm : MultiTapeNTM k Bool State) (mode : TargetMode)
    (r : SourceRoundLoop.Registers STCON.JustesenSourceContext) :
    (modeRetainedSourceRound ntm mode (SourceRoundLoop.start dummySourceContext 0)).withInit
      (STCON.justesenRetainedSourceRoundEntry r) = modeRetainedSourceRound ntm mode r :=
  SourceRoundLoop.retainedRound_withInit STCON.JustesenSourceContext.size
    STCON.JustesenSourceContext.sourceID (modeRoundCallback ntm mode)
    (fun ctx => STCON.justesenRoundCallbackStart ctx.adjacency)
    STCON.justesenRoundCallbackReply (SourceRoundLoop.start dummySourceContext 0) r

private theorem modeRetainedSourceRound_correct
    (ntm : MultiTapeNTM k Bool State) (B : ℕ) (w : List Bool) (mode : TargetMode)
    (hB : Fintype.card (Option State) + 1 < B)
    (seed : Fin (modeSeedCount k B))
    (source target : Fin (radixVertexCount ntm w.length B)) (fuel radius : ℕ)
    (hpass : ∃! transcript,
      Passes (modeSubdivisionEdge ntm B w mode hB seed) source radius transcript)
    (bits : List Bool) (update : RoundUpdate)
    (hfirst : (modeRetainedSourceRound ntm mode
        ⟨radixSourceContext ntm w.length B seed.val source.val target.val, fuel, radius,
          expected (modeSubdivisionEdge ntm B w mode hB seed) source radius⟩).FirstHalting w bits
        (modeRetainedSourceRound ntm mode
          ⟨radixSourceContext ntm w.length B seed.val source.val target.val, fuel, radius,
            expected (modeSubdivisionEdge ntm B w mode hB seed) source radius⟩).init)
    (hreply : STCON.justesenRetainedSourceRoundReply
        ((modeRetainedSourceRound ntm mode
          ⟨radixSourceContext ntm w.length B seed.val source.val target.val, fuel, radius,
            expected (modeSubdivisionEdge ntm B w mode hB seed) source radius⟩).run w bits) =
        some update) :
    update.tally = expected (modeSubdivisionEdge ntm B w mode hB seed) source (radius + 1) ∧
    (update.bad = false ↔
      ∃! transcript,
        Passes (modeSubdivisionEdge ntm B w mode hB seed) source (radius + 1) transcript) := by
  let n := radixVertexCount ntm w.length B
  let edge := modeSubdivisionEdge ntm B w mode hB seed
  let context := radixSourceContext ntm w.length B seed.val source.val target.val
  let r : SourceRoundLoop.Registers STCON.JustesenSourceContext :=
    ⟨context, fuel, radius, expected edge source radius⟩
  have hscan := ((and_congr
    (SourceRoundLoop.retainedRound_firstHalting _ _ _ _ _ r w bits)
    (congrArg (STCON.justesenRetainedSourceRoundReply · = some update)
      (SourceRoundLoop.retainedRound_run _ _ _ _ _ r w bits)).to_iff).trans
    (SourceRound.firstHalting_iff_replayScan _ _ _ _ w bits update)).mp ⟨hfirst, hreply⟩
  refine SourceRound.replayScan_correct ⟨n, source.val, radius, expected edge source radius⟩
    source edge (modeRoundCallback ntm mode)
    (STCON.justesenRoundCallbackStart context.adjacency) STCON.justesenRoundCallbackReply w
    rfl hpass
    (fun u v call hit rest hcall => (congrArg (· = true)
      (modeRoundCallback_readReply_correct ntm B w mode hB seed source radius
        (.edge u.val v.val) ⟨u.isLt, v.isLt⟩ call hit rest hcall)).to_iff)
    (fun v call hit rest hcall =>
      (modeRoundCallback_readReply_correct ntm B w mode hB seed source radius
        (.member v.val) v.isLt call hit rest hcall).trans mem_round.symm) hscan

private theorem modeRetainedSourceRound_unique
    (ntm : MultiTapeNTM k Bool State) (B : ℕ) (w : List Bool) (mode : TargetMode)
    (hB : Fintype.card (Option State) + 1 < B)
    (seed : Fin (modeSeedCount k B))
    (source target : Fin (radixVertexCount ntm w.length B)) (fuel radius : ℕ)
    (hpass : ∃! transcript,
      Passes (modeSubdivisionEdge ntm B w mode hB seed) source radius transcript) :
    ∃! bits, ∃ update,
      (modeRetainedSourceRound ntm mode
        ⟨radixSourceContext ntm w.length B seed.val source.val target.val, fuel, radius,
          expected (modeSubdivisionEdge ntm B w mode hB seed) source radius⟩).FirstHalting w bits
        (modeRetainedSourceRound ntm mode
          ⟨radixSourceContext ntm w.length B seed.val source.val target.val, fuel, radius,
            expected (modeSubdivisionEdge ntm B w mode hB seed) source radius⟩).init ∧
      STCON.justesenRetainedSourceRoundReply
        ((modeRetainedSourceRound ntm mode
          ⟨radixSourceContext ntm w.length B seed.val source.val target.val, fuel, radius,
            expected (modeSubdivisionEdge ntm B w mode hB seed) source radius⟩).run w bits) =
        some update := by
  let n := radixVertexCount ntm w.length B
  let edge := modeSubdivisionEdge ntm B w mode hB seed
  let context := radixSourceContext ntm w.length B seed.val source.val target.val
  let r : SourceRoundLoop.Registers STCON.JustesenSourceContext :=
    ⟨context, fuel, radius, expected edge source radius⟩
  let R := modeRetainedSourceRound ntm mode r
  let ctx : SourceRound.Context := ⟨n, source.val, radius, expected edge source radius⟩
  let N := modeRoundCallback ntm mode
  let start := STCON.justesenRoundCallbackStart context.adjacency
  let scalar := SourceRound.machine ctx N start STCON.justesenRoundCallbackReply
  have hreq (req : SourceRound.Request) (hv : req.InRange ctx.size) :
      ∃! bits, N.FirstHalting w bits (start ctx req) ∧
        (STCON.justesenRoundCallbackReply (N.replay w bits (start ctx req))).isSome :=
    modeRoundCallback_existsUnique_firstHalting ntm B w mode hB seed source radius hpass req hv
  have hunique := SourceRound.subsingleton_successful_firstHalting ctx N start
    STCON.justesenRoundCallbackReply w (fun req hv _ hl _ hr => (hreq req hv).unique hl hr)
  obtain ⟨bits, update, hfirst, hanswer⟩ := SourceRound.exists_successful_firstHalting ctx N start
    STCON.justesenRoundCallbackReply w fun req hv =>
      let ⟨choices, ⟨hf, hsome⟩, _⟩ := hreq req hv
      let ⟨hit, hhit⟩ := Option.isSome_iff_exists.mp hsome
      ⟨choices, hit, hf, hhit⟩
  have htransfer (s : List Bool) (res : RoundUpdate) : R.FirstHalting w s R.init ∧
      STCON.justesenRetainedSourceRoundReply (R.run w s) = some res ↔
      scalar.FirstHalting w s scalar.init ∧ SourceRound.answer (scalar.run w s) = some res :=
    and_congr (SourceRoundLoop.retainedRound_firstHalting _ _ _ _ _ r w s)
      (congrArg (STCON.justesenRetainedSourceRoundReply · = some res)
        (SourceRoundLoop.retainedRound_run _ _ _ _ _ r w s)).to_iff
  refine ⟨bits, ⟨update, (htransfer bits update).mpr ⟨hfirst, hanswer⟩⟩,
    fun other ⟨result, hresult⟩ => ?_⟩
  obtain ⟨hfirst', hanswer'⟩ := (htransfer other result).mp hresult
  exact hunique ⟨hfirst', Option.isSome_iff_exists.mpr ⟨_, hanswer'⟩⟩
    ⟨hfirst, Option.isSome_iff_exists.mpr ⟨_, hanswer⟩⟩

private theorem modeSourceLoop_correct
    (ntm : MultiTapeNTM k Bool State) (B : ℕ) (w : List Bool) (mode : TargetMode)
    (hB : Fintype.card (Option State) + 1 < B)
    (seed : Fin (modeSeedCount k B))
    (source target : Fin (radixVertexCount ntm w.length B))
    (bits : List Bool) (verdict : ControllerVerdict)
    (hfirst : (modeSourceLoop ntm mode
        (radixSourceContext ntm w.length B seed.val source.val target.val)
        (radixVertexCount ntm w.length B)).FirstHalting w bits
        (modeSourceLoop ntm mode
          (radixSourceContext ntm w.length B seed.val source.val target.val)
          (radixVertexCount ntm w.length B)).init)
    (hresult : (modeSourceLoop ntm mode
        (radixSourceContext ntm w.length B seed.val source.val target.val)
        (radixVertexCount ntm w.length B)).run w bits = .inr (some verdict)) :
    verdict.Correct (modeSubdivisionEdge ntm B w mode hB seed) source target := by
  let n := radixVertexCount ntm w.length B
  let edge := modeSubdivisionEdge ntm B w mode hB seed
  let context := radixSourceContext ntm w.length B seed.val source.val target.val
  let initial := SourceRoundLoop.start context n
  let round := modeRetainedSourceRound ntm mode (SourceRoundLoop.start dummySourceContext 0)
  let member := modeSourceMembershipMachine ntm mode
  have hscan := (SourceRoundLoop.firstHalting_iff_replayRounds initial round
    STCON.justesenRetainedSourceRoundEntry STCON.justesenRetainedSourceRoundReply
    member STCON.justesenSourceMembershipStart MembershipTally.retainedReply
    w bits verdict).mp ⟨hfirst, hresult⟩
  exact SourceRoundLoop.replayRounds_correct round STCON.justesenRetainedSourceRoundEntry
    STCON.justesenRetainedSourceRoundReply member STCON.justesenSourceMembershipStart
    MembershipTally.retainedReply w (r := edge) (source := source) (target := target) context
    (fun fuel radius hpass selectors update rest hreply => by
      let r : SourceRoundLoop.Registers STCON.JustesenSourceContext :=
        ⟨context, fuel, radius, expected edge source radius⟩
      obtain ⟨callBits, _, hhalt, hret⟩ :=
        (round.readReply_iff STCON.justesenRetainedSourceRoundReply w selectors
          (STCON.justesenRetainedSourceRoundEntry r) update rest).mp hreply
      rw [← NondeterministicQueryMachine.firstHalting_withInit,
        modeRetainedSourceRound_withInit] at hhalt
      rw [← NondeterministicQueryMachine.run_withInit,
        modeRetainedSourceRound_withInit] at hret
      exact modeRetainedSourceRound_correct ntm B w mode hB seed source target fuel radius hpass
        callBits update hhalt hret)
    (fun fuel radius _ selectors hit rest hreply =>
      (modeMembershipTally_readReply_correct ntm B w mode hB seed source target
        radius selectors hit rest hreply).trans mem_round.symm)
    hscan

private theorem modeSourceLoop_correct_and_unique
    (ntm : MultiTapeNTM k Bool State) (B : ℕ) (w : List Bool) (mode : TargetMode)
    (hB : Fintype.card (Option State) + 1 < B)
    (seed : Fin (modeSeedCount k B))
    (source target : Fin (radixVertexCount ntm w.length B)) :
    (∃! bits, ∃ verdict,
      (modeSourceLoop ntm mode
          (radixSourceContext ntm w.length B seed.val source.val target.val)
          (radixVertexCount ntm w.length B)).FirstHalting w bits
          (modeSourceLoop ntm mode
            (radixSourceContext ntm w.length B seed.val source.val target.val)
            (radixVertexCount ntm w.length B)).init ∧
      (modeSourceLoop ntm mode
          (radixSourceContext ntm w.length B seed.val source.val target.val)
          (radixVertexCount ntm w.length B)).run w bits = .inr (some verdict)) ∧
    ∀ (bits : List Bool) (verdict : ControllerVerdict),
      (modeSourceLoop ntm mode
          (radixSourceContext ntm w.length B seed.val source.val target.val)
          (radixVertexCount ntm w.length B)).FirstHalting w bits
          (modeSourceLoop ntm mode
            (radixSourceContext ntm w.length B seed.val source.val target.val)
            (radixVertexCount ntm w.length B)).init →
      (modeSourceLoop ntm mode
          (radixSourceContext ntm w.length B seed.val source.val target.val)
          (radixVertexCount ntm w.length B)).run w bits = .inr (some verdict) →
      verdict.Correct (modeSubdivisionEdge ntm B w mode hB seed) source target := by
  let n := radixVertexCount ntm w.length B
  let edge := modeSubdivisionEdge ntm B w mode hB seed
  let context := radixSourceContext ntm w.length B seed.val source.val target.val
  refine ⟨?_, modeSourceLoop_correct ntm B w mode hB seed source target⟩
  let initial := SourceRoundLoop.start context n
  let round := modeRetainedSourceRound ntm mode (SourceRoundLoop.start dummySourceContext 0)
  let member := modeSourceMembershipMachine ntm mode
  let P := STCON.JustesenSourceRoundExact context edge source
  have hnormalized (r : SourceRoundLoop.Registers STCON.JustesenSourceContext) (hr : P r) :
      r = ⟨context, r.fuel, r.radius, expected edge source r.radius⟩ := by
    obtain ⟨hctx, _, _, htally, _⟩ := hr
    exact hctx ▸ htally ▸ rfl
  -- Prove that the exact-round invariant `P` is preserved across every retained round step.
  have hclosed : SourceRoundLoop.Closed round STCON.justesenRetainedSourceRoundEntry
      STCON.justesenRetainedSourceRoundReply w P := by
    intro r hr _ bits update hfirst hreply hbad hcount
    rcases r with ⟨actual, fuel, radius, tally⟩
    dsimp only [P, STCON.JustesenSourceRoundExact] at hr
    obtain ⟨rfl, hfuel, hpos, rfl, hgood⟩ := hr
    dsimp only [round] at hfirst hreply
    rw [← NondeterministicQueryMachine.firstHalting_withInit,
      modeRetainedSourceRound_withInit] at hfirst
    rw [← NondeterministicQueryMachine.run_withInit,
      modeRetainedSourceRound_withInit] at hreply
    obtain ⟨hnext, hpass⟩ := modeRetainedSourceRound_correct ntm B w mode hB seed source target
      fuel radius (hgood radius le_rfl) bits update hfirst hreply
    have hradius : radius + 1 < n := radius_succ_lt_of_expected_count_ne (hnext ▸ hcount)
    have hfuel' : fuel + radius = n := hfuel
    refine ⟨rfl, ?_, ?_, hnext, fun j hj =>
      (Nat.eq_or_lt_of_le hj).elim (fun h => h ▸ hpass.mp hbad)
        (fun h => hgood j (Nat.lt_succ_iff.mp h))⟩
    · dsimp only [SourceRoundLoop.Registers.advance]
      omega
    · dsimp only [SourceRoundLoop.Registers.advance]
      omega
  -- Establish uniqueness of the round and final-membership sub-traces under `P`.
  have hround (r : SourceRoundLoop.Registers STCON.JustesenSourceContext) (hr : P r) :
      ∃! bits, ∃ update, round.FirstHalting w bits (STCON.justesenRetainedSourceRoundEntry r) ∧
        STCON.justesenRetainedSourceRoundReply
          (round.replay w bits (STCON.justesenRetainedSourceRoundEntry r)) = some update := by
    have ⟨_, _, _, _, hgood⟩ := hr
    have h := modeRetainedSourceRound_unique ntm B w mode hB seed source target r.fuel r.radius
      (hgood r.radius le_rfl)
    rw [← hnormalized r hr, ← modeRetainedSourceRound_withInit] at h
    simpa only [NondeterministicQueryMachine.firstHalting_withInit,
      NondeterministicQueryMachine.run_withInit,
      NondeterministicQueryMachine.init_withInit] using h
  have hmember (r : SourceRoundLoop.Registers STCON.JustesenSourceContext) (hr : P r) :
      ∃! bits, member.FirstHalting w bits (STCON.justesenSourceMembershipStart r) ∧
        (MembershipTally.retainedReply
          (member.replay w bits (STCON.justesenSourceMembershipStart r))).isSome := by
    have ⟨_, _, _, _, hgood⟩ := hr
    have h := modeMembershipTally_existsUnique_firstHalting ntm B w mode hB
      seed source target r.radius (hgood r.radius le_rfl)
    rw [hnormalized r hr]
    let entry := STCON.justesenSourceMembershipStart
      ⟨context, r.fuel, r.radius, expected edge source r.radius⟩
    change ∃! bits, (member.withInit entry).FirstHalting w bits (member.withInit entry).init ∧
      (MembershipTally.retainedReply ((member.withInit entry).run w bits)).isSome
    dsimp only [member, entry, STCON.justesenSourceMembershipStart,
      STCON.justesenRoundMembershipStart, SourceRoundLoop.roundContext,
      STCON.JustesenSourceContext.size, context]
    rw [modeSourceMembershipMachine_withInit]
    exact h
  -- Combine existence and subsingleton uniqueness for the full `SourceRoundLoop.machine`.
  have hp : P initial := STCON.justesenSourceRoundExact_start context edge source
  obtain ⟨bits, verdict, hfirst, hreply⟩ := SourceRoundLoop.exists_successful_firstHalting
    initial round STCON.justesenRetainedSourceRoundEntry STCON.justesenRetainedSourceRoundReply
    member STCON.justesenSourceMembershipStart MembershipTally.retainedReply w P hp
    (fun _ ⟨_, _, hpos, _, _⟩ => hpos) hclosed (fun r hr => (hround r hr).exists) (fun r hr => by
      obtain ⟨choices, hfirst, hsome⟩ := (hmember r hr).exists
      exact ⟨choices, (Option.isSome_iff_exists.mp hsome).imp fun _ => And.intro hfirst⟩)
  have hunique := SourceRoundLoop.subsingleton_successful_firstHalting
    initial round STCON.justesenRetainedSourceRoundEntry STCON.justesenRetainedSourceRoundReply
    member STCON.justesenSourceMembershipStart MembershipTally.retainedReply w P hp hclosed
    (fun r hr _ _ hl _ hr' => (hround r hr).unique
      ((Option.isSome_iff_exists.mp hl.2).imp fun _ => And.intro hl.1)
      ((Option.isSome_iff_exists.mp hr'.2).imp fun _ => And.intro hr'.1))
    (fun r hr _ _ hl _ hr' => (hmember r hr).unique hl hr')
  refine ⟨bits, ⟨verdict, hfirst, hreply⟩, fun other ⟨result, hother, hret⟩ => ?_⟩
  have haccept := SourceRoundLoop.machine_accept_iff initial round
    STCON.justesenRetainedSourceRoundEntry STCON.justesenRetainedSourceRoundReply
    member STCON.justesenSourceMembershipStart MembershipTally.retainedReply
  exact hunique ⟨hother, (haccept _).mpr ⟨result, hret⟩⟩
    ⟨hfirst, (haccept _).mpr ⟨verdict, hreply⟩⟩

private theorem modeSourceLoop_env_bounds
    (ntm : MultiTapeNTM k Bool State) (w : List Bool) (j : ℕ)
    (seed : Fin (roundSeedCount k State w j))
    (source target : Fin (roundVertexCount ntm w j)) :
    SourceRoundLoop.registerStateBound STCON.encJustesenSourceContext
        (roundSourceContext ntm w j seed.val source.val target.val)
        (roundVertexCount ntm w j) (roundVertexCount ntm w j) ≤
      cEnv k State * (j + Nat.log2 w.length + 1) ∧
    2 * (STCON.encJustesenSourceContext
          (roundSourceContext ntm w j seed.val source.val target.val)).length + 1 +
      SourceRound.roundStateBound
        ⟨roundVertexCount ntm w j, source.val, roundVertexCount ntm w j,
          ⟨1 + roundVertexCount ntm w j * roundVertexCount ntm w j,
            roundVertexCount ntm w j * roundVertexCount ntm w j * roundVertexCount ntm w j⟩⟩
        (cRoundCb k State * (j + Nat.log2 w.length + 1)) ≤
      cEnv k State * (j + Nat.log2 w.length + 1) +
        cRoundCb k State * (j + Nat.log2 w.length + 1) := by
  let n := roundVertexCount ntm w j
  let b := j + Nat.log2 w.length + 1
  let context := roundSourceContext ntm w j seed.val source.val target.val
  have hctx : (STCON.encJustesenSubdivisionContext context.adjacency).length ≤ cCtx k State * b :=
    length_radixSubdivisionContext ntm w j seed.val seed.isLt
  have hn : (encNat n).length ≤ cSetup k State * b :=
    length_radixSubdivision_vertexCount_le ntm w j
  have hsrcCtx : (STCON.encJustesenSourceContext context).length ≤ cSrcCtx k State * b := by
    have hb : 1 ≤ b := Nat.succ_le_succ (Nat.zero_le _)
    have hs := (length_encNat_mono source.isLt.le).trans hn
    have ht := (length_encNat_mono target.isLt.le).trans hn
    simp only [context, STCON.encJustesenSourceContext_apply,
      STCON.encJustesenSourceContextFields, length_encProd]
    dsimp only [cSrcCtx]
    nlinarith
  have hb : 1 ≤ b := Nat.succ_le_succ (Nat.zero_le _)
  have hs : (encNat source.val).length ≤ (encNat n).length := length_encNat_mono source.isLt.le
  obtain ⟨hcountLen, hsumLen⟩ : (encNat (1 + n * n)).length ≤ 2 * (encNat n).length + 2 ∧
      (encNat (n * n * n)).length ≤ 3 * (encNat n).length :=
    length_encTally_fields_le_of_caps (tally := ⟨_, _⟩) le_rfl le_rfl le_rfl
  refine ⟨?_, ?_⟩
  · -- Bound `registerStateBound` directly from `hsrcCtx`, `hn`, and the tally caps.
    change SourceRoundLoop.registerStateBound STCON.encJustesenSourceContext context n n ≤
      cEnv k State * b
    rw [SourceRoundLoop.registerStateBound]
    have hone : (encNat 1).length = 1 := rfl
    dsimp only [cEnv]
    nlinarith
  · -- Bound the retained round state length by bounding the maximum tally value `V`.
    let roundCtx : SourceRound.Context := ⟨n, source.val, n, ⟨1 + n * n, n * n * n⟩⟩
    have hroundCtx : (SourceRound.encContext roundCtx).length ≤ 13 * (encNat n).length + 8 := by
      enc_len [roundCtx, SourceRound.encContext_apply, SourceRound.encContextFields,
        encTally_apply, encTallyFields]
    let count := 1 + n * n + n
    let total := n * n * n + n * (n + 1)
    let V := max count total
    have hcountWidth : (encNat count).length ≤ 3 * (encNat n).length + 3 :=
      (length_encNat_add_le_add (1 + n * n) n).trans (by omega)
    have htotalWidth : (encNat total).length ≤ 5 * (encNat n).length + 4 := by
      have hadd := length_encNat_add_le_add n 1
      have hmul := length_encNat_mul_le n (n + 1)
      have htotal := length_encNat_add_le_add (n * n * n) (n * (n + 1))
      have h1 : (encNat 1).length = 1 := rfl
      dsimp only [total]
      omega
    have hV : (encNat V).length ≤ 5 * (encNat n).length + 4 := by
      rcases max_choice count total with h | h <;> simp only [V, h] <;> omega
    have hlogN : Nat.log2 n ≤ (encNat n).length :=
      (Nat.log2_le_size n).trans_eq (length_encNat_eq_size n).symm
    have hlogV : Nat.log2 (V * V) ≤ 10 * (encNat n).length + 8 :=
      ((Nat.log2_le_size (V * V)).trans_eq (length_encNat_eq_size _).symm).trans
        ((length_encNat_mul_le V V).trans (by omega))
    change 2 * (STCON.encJustesenSourceContext context).length + 1 +
      (2 * (6 * (SourceRound.encContext roundCtx).length + 18 * (Nat.log2 n + 1) +
        12 * (Nat.log2 (V * V) + 1) + 33) + cRoundCb k State * b + 2) ≤
      cEnv k State * b + cRoundCb k State * b
    dsimp only [cEnv]
    linarith only [hsrcCtx, hroundCtx, hlogN, hlogV, hn, hb]

private theorem modeSourceLoop_round_bounds
    (ntm : MultiTapeNTM k Bool State) (w : List Bool) (j : ℕ) (mode : TargetMode)
    (seed : Fin (roundSeedCount k State w j))
    (source target : Fin (roundVertexCount ntm w j))
    (r : SourceRoundLoop.Registers STCON.JustesenSourceContext)
    (hr : SourceRoundLoop.Admissible
      (roundSourceContext ntm w j seed.val source.val target.val)
      (roundSourceContext ntm w j seed.val source.val target.val).size
      (roundVertexCount ntm w j) r) :
    ((modeRetainedSourceRound ntm mode (SourceRoundLoop.start dummySourceContext 0)).withInit
        (STCON.justesenRetainedSourceRoundEntry r)).HaltsWithin w
      (radixSourceRoundClock (roundVertexCount ntm w j)) ∧
    ∀ choices,
      (STCON.encJustesenRetainedSourceRoundState
        ((modeRetainedSourceRound ntm mode (SourceRoundLoop.start dummySourceContext 0)).replay
          w choices (STCON.justesenRetainedSourceRoundEntry r))).length ≤
        2 * (STCON.encJustesenSourceContext
              (roundSourceContext ntm w j seed.val source.val target.val)).length + 1 +
          SourceRound.roundStateBound
            ⟨roundVertexCount ntm w j, source.val, roundVertexCount ntm w j,
              ⟨1 + roundVertexCount ntm w j * roundVertexCount ntm w j,
                roundVertexCount ntm w j * roundVertexCount ntm w j *
                  roundVertexCount ntm w j⟩⟩
            (cRoundCb k State * (j + Nat.log2 w.length + 1)) := by
  let n := roundVertexCount ntm w j
  let b := j + Nat.log2 w.length + 1
  let context := roundSourceContext ntm w j seed.val source.val target.val
  obtain ⟨_, hrad, hcount, hsum⟩ := SourceRoundLoop.admissible_caps_le hr le_rfl
  have hcall (req : SourceRound.Request) (hv : req.InRange r.context.size) :
      let entry := STCON.justesenRoundCallbackStart r.context.adjacency
        (SourceRoundLoop.roundContext STCON.JustesenSourceContext.size
          STCON.JustesenSourceContext.sourceID r) req
      (modeRoundCallback ntm mode).HaltsFrom w entry (radixRoundCbClock n) ∧
        ∀ bits, (STCON.encJustesenRoundCallbackState
          ((modeRoundCallback ntm mode).replay w bits entry)).length ≤
            cRoundCb k State * b := by
    simp only [SourceRoundLoop.roundContext, hr.1] at hv ⊢
    exact modeRoundCallback_bounds ntm w j mode seed source r.radius r.tally
      hrad hcount hsum req hv
  refine ⟨?_, fun choices => ?_⟩
  · rw [modeRetainedSourceRound_withInit]
    simpa only [modeRetainedSourceRound, radixSourceRoundClock, hr.1,
      STCON.JustesenSourceContext.size, context] using
      SourceRoundLoop.retainedRound_haltsWithin STCON.JustesenSourceContext.size
        STCON.JustesenSourceContext.sourceID (modeRoundCallback ntm mode)
        (fun ctx => STCON.justesenRoundCallbackStart ctx.adjacency)
        STCON.justesenRoundCallbackReply r w (radixRoundCbClock n) fun req hv => (hcall req hv).1
  · rw [← NondeterministicQueryMachine.run_withInit, modeRetainedSourceRound_withInit]
    refine (SourceRoundLoop.retainedRound_length_run_le STCON.JustesenSourceContext.size
      STCON.JustesenSourceContext.sourceID (modeRoundCallback ntm mode)
      (fun ctx => STCON.justesenRoundCallbackStart ctx.adjacency)
      STCON.justesenRoundCallbackReply r STCON.encJustesenSourceContext
      STCON.encJustesenRoundCallbackState w choices (cRoundCb k State * b)
      (fun req hv => (hcall req hv).2)).trans ?_
    simpa only [SourceRoundLoop.retainedRoundStateBound, hr.1,
      STCON.JustesenSourceContext.size, context] using
      Nat.add_le_add_left (SourceRoundLoop.roundStateBound_le STCON.JustesenSourceContext.size
        STCON.JustesenSourceContext.sourceID context n r hr (cRoundCb k State * b))
        (2 * (STCON.encJustesenSourceContext context).length + 1)

private theorem modeSourceLoop_bounds
    (ntm : MultiTapeNTM k Bool State) (w : List Bool) (j : ℕ) (mode : TargetMode)
    (seed : Fin (roundSeedCount k State w j))
    (source target : Fin (roundVertexCount ntm w j)) :
    (modeSourceLoop ntm mode (roundSourceContext ntm w j seed.val source.val target.val)
        (roundVertexCount ntm w j)).HaltsWithin w
      (radixSourceLoopClock (roundVertexCount ntm w j)) ∧
    ∀ bits,
      (STCON.encJustesenSourceLoopState
        ((modeSourceLoop ntm mode (roundSourceContext ntm w j seed.val source.val target.val)
          (roundVertexCount ntm w j)).run w bits)).length ≤
        cLoop k State * (j + Nat.log2 w.length + 1) := by
  let n := roundVertexCount ntm w j
  let context := roundSourceContext ntm w j seed.val source.val target.val
  let b := j + Nat.log2 w.length + 1
  have hb : 1 ≤ b := Nat.succ_le_succ (Nat.zero_le _)
  let initial := SourceRoundLoop.start context n
  let round := modeRetainedSourceRound ntm mode (SourceRoundLoop.start dummySourceContext 0)
  let member := modeSourceMembershipMachine ntm mode
  -- Establish admissibility closure and per-callee halting and space bounds.
  have hclosed : SourceRoundLoop.Closed round STCON.justesenRetainedSourceRoundEntry
      STCON.justesenRetainedSourceRoundReply w
      (SourceRoundLoop.Admissible context context.size n) :=
    SourceRoundLoop.retainedRound_admissible_closed STCON.JustesenSourceContext.size
      STCON.JustesenSourceContext.sourceID (modeRoundCallback ntm mode)
      (fun ctx => STCON.justesenRoundCallbackStart ctx.adjacency)
      STCON.justesenRoundCallbackReply context n w
  have hround := modeSourceLoop_round_bounds ntm w j mode seed source target
  have hmember (r : SourceRoundLoop.Registers STCON.JustesenSourceContext)
      (hr : SourceRoundLoop.Admissible context context.size n r) :
      (member.withInit (STCON.justesenSourceMembershipStart r)).HaltsWithin w (radixTallyClock n) ∧
        ∀ choices, (MembershipTally.encRetainedState STCON.encJustesenSubdivisionContext
          STCON.encJustesenSubdivisionState
          (member.replay w choices (STCON.justesenSourceMembershipStart r))).length ≤
            cTally k State * b := by
    obtain ⟨_, hrad, hcount, hsum⟩ := SourceRoundLoop.admissible_caps_le hr le_rfl
    rcases r with ⟨actual, fuel, radius, tally⟩
    obtain rfl : actual = context := hr.1
    have h := modeMembershipTally_bounds ntm w j mode seed source target radius tally
      hrad hcount hsum
    refine ⟨?_, fun choices => ?_⟩
    · dsimp only [member, STCON.justesenSourceMembershipStart,
        STCON.justesenRoundMembershipStart, SourceRoundLoop.roundContext,
        STCON.JustesenSourceContext.size, context]
      rw [modeSourceMembershipMachine_withInit]
      exact h.1
    · rw [← NondeterministicQueryMachine.run_withInit]
      dsimp only [member, STCON.justesenSourceMembershipStart,
        STCON.justesenRoundMembershipStart, SourceRoundLoop.roundContext,
        STCON.JustesenSourceContext.size, context]
      rw [modeSourceMembershipMachine_withInit]
      exact h.2 choices
  -- Lift the callee bounds to the full `SourceRoundLoop` clock and encoded state length.
  refine ⟨SourceRoundLoop.haltsWithin initial round STCON.justesenRetainedSourceRoundEntry
      STCON.justesenRetainedSourceRoundReply member STCON.justesenSourceMembershipStart
      MembershipTally.retainedReply w _ (SourceRoundLoop.start_admissible context context.size n)
      hclosed (radixSourceRoundClock n) (radixTallyClock n) (fun r hr => (hround r hr).1)
      (fun r hr => (hmember r hr).1), fun bits => ?_⟩
  obtain ⟨hreg, hroundEnv⟩ := modeSourceLoop_env_bounds ntm w j seed source target
  have hn := length_radixSubdivision_vertexCount_le ntm w j
  change (encNat n).length ≤ cSetup k State * b at hn
  have hlength := SourceRoundLoop.length_run_le initial round
    STCON.justesenRetainedSourceRoundEntry STCON.justesenRetainedSourceRoundReply
    member STCON.justesenSourceMembershipStart MembershipTally.retainedReply w
    STCON.encJustesenSourceContext STCON.encJustesenRetainedSourceRoundState
    (MembershipTally.encRetainedState STCON.encJustesenSubdivisionContext
      STCON.encJustesenSubdivisionState) _
    (SourceRoundLoop.start_admissible context context.size n) hclosed
    (cEnv k State * b) (cEnv k State * b + cRoundCb k State * b) (cTally k State * b)
    (fun r hr => (SourceRoundLoop.length_encRegisters_le STCON.encJustesenSourceContext hr).trans
      hreg)
    (fun r hr choices => ((hround r hr).2 choices).trans hroundEnv)
    (fun r hr => (hmember r hr).2) bits
  refine hlength.trans ?_
  simp only [initial, SourceRoundLoop.start, Nat.add_zero]
  change 2 * (cEnv k State * b) + max (cEnv k State * b + cRoundCb k State * b)
    (cTally k State * b) + (encNat n).length + 4 ≤ cLoop k State * b
  dsimp only [cLoop]
  have hmax : max (cEnv k State * b + cRoundCb k State * b) (cTally k State * b) ≤
      cEnv k State * b + cRoundCb k State * b + cTally k State * b :=
    max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
  linarith only [hmax, hn, hb]

/-! ### Inner Justesen seed-scheduler bounds and mathematical reference match -/

private theorem modeSeedScheduler_reenter
    (ntm : MultiTapeNTM k Bool State) (w : List Bool) (j : ℕ) (mode : TargetMode)
    (f : STCON.SeedSchedulerFrame)
    (hs : f.request.setup = radixSeedSearchSetup ntm w.length (roundRadix State w.length j))
    (hv : f.Valid) :
    ∃ (seed : Fin (roundSeedCount k State w j)) (source : Fin (roundVertexCount ntm w j)),
      seed.val = f.request.seed ∧ source.val = f.request.sourceID ∧
      (modeSeedSchedulerScan ntm mode).withInit
        (STCON.justesenSourceLoopEntryOfRequest f.request
          (radixFieldContext k (roundRadix State w.length j))) =
        modeSourceLoop ntm mode
          (roundSourceContext ntm w j seed.val source.val
            (radixSeedSearchSetup ntm w.length (roundRadix State w.length j)).targetID)
          (roundVertexCount ntm w j) := by
  let B := roundRadix State w.length j
  let hB := card_lt_roundRadix (State := State) w.length j
  let setup := radixSeedSearchSetup ntm w.length B
  let n := roundVertexCount ntm w j
  have hends := radixSetup_endpoints_lt ntm w.length B hB
  have hroot (pos : ℕ) (hpos : pos < setup.parameters.search.subdivision.originalCount) :=
    radixSetup_originalSourceID_lt ntm w.length B hpos
  rcases f with ⟨⟨saved, rank, src⟩, cursor, ans⟩
  obtain rfl : saved = setup := hs
  refine ⟨⟨rank, hv.seed_lt⟩, ⟨src, hv.source_lt hends.1 hroot⟩, rfl, rfl, ?_⟩
  exact SourceRoundLoop.machine_withInit
    (SourceRoundLoop.start dummySourceContext 0)
    (SourceRoundLoop.start ⟨⟨setup.parameters, radixFieldContext k B, rank⟩, src, setup.targetID⟩ n)
    (modeRetainedSourceRound ntm mode (SourceRoundLoop.start dummySourceContext 0))
    STCON.justesenRetainedSourceRoundEntry STCON.justesenRetainedSourceRoundReply
    (modeSourceMembershipMachine ntm mode) STCON.justesenSourceMembershipStart
    MembershipTally.retainedReply

private theorem modeSeedScheduler_bounds
    (ntm : MultiTapeNTM k Bool State) (w : List Bool) (j : ℕ) (mode : TargetMode) :
    (roundSeedScheduler ntm w j mode).HaltsWithin w
        (radixSeedSchedulerClock k (roundRadix State w.length j)) ∧
    ∀ bits,
      (STCON.SeedSchedulerMachine.encState STCON.encJustesenSourceLoopState
        ((roundSeedScheduler ntm w j mode).run w bits)).length ≤
        cSched k State * (j + Nat.log2 w.length + 1) := by
  let B := roundRadix State w.length j
  let hB := card_lt_roundRadix (State := State) w.length j
  let setup := radixSeedSearchSetup ntm w.length B
  let field := radixFieldContext k B
  let n := roundVertexCount ntm w j
  let scan := modeSeedSchedulerScan ntm mode
  let start := fun r => STCON.justesenSourceLoopEntryOfRequest r field
  have hends := radixSetup_endpoints_lt ntm w.length B hB
  have hroot (pos : ℕ) (hpos : pos < setup.parameters.search.subdivision.originalCount) :=
    radixSetup_originalSourceID_lt ntm w.length B hpos
  have hbounds := modeSourceLoop_bounds ntm w j mode
  refine ⟨?_, fun bits => ?_⟩
  · -- Selector clock bound for the inner seed scheduler.
    exact STCON.SeedSchedulerMachine.haltsWithin setup scan start SourceRoundLoop.reply
      w (radixSourceLoopClock n) fun f hs hv _ => by
        obtain ⟨seed, source, _, _, hre⟩ := modeSeedScheduler_reenter ntm w j mode f hs hv
        rw [hre]
        exact (hbounds seed source ⟨setup.targetID, hends.2⟩).1
  · -- Encoded state-length bound across all scheduler frames and inner scan prefixes.
    let b := j + Nat.log2 w.length + 1
    have hb : 1 ≤ b := Nat.succ_le_succ (Nat.zero_le _)
    have hSetup : (STCON.encSeedSearchSetup setup).length ≤ cSetup k State * b :=
      (length_radix_components ntm w j).setup_le
    have hcap (f : STCON.SeedSchedulerFrame) (hs : f.request.setup = setup) (hv : f.Valid)
        (_ : f.needsScan = true) (choices : List Bool) :
        (STCON.encJustesenSourceLoopState (scan.replay w choices (start f.request))).length ≤
          cLoop k State * b := by
      obtain ⟨seed, source, _, _, hre⟩ := modeSeedScheduler_reenter ntm w j mode f hs hv
      rw [← NondeterministicQueryMachine.run_withInit, hre]
      exact (hbounds seed source ⟨setup.targetID, hends.2⟩).2 choices
    have hml := STCON.SeedSchedulerMachine.length_run_le setup scan start SourceRoundLoop.reply
      STCON.encJustesenSourceLoopState w (cLoop k State * b) hends.1 hroot hcap bits
    refine hml.trans ?_
    change 24 * (STCON.encSeedSearchSetup setup).length + cLoop k State * b + 21 ≤
      cSched k State * b
    dsimp only [cSched]
    linarith only [hSetup, hb]

private noncomputable def modeRefScan
    (ntm : MultiTapeNTM k Bool State) (B : ℕ) (w : List Bool) (mode : TargetMode)
    (hB : Fintype.card (Option State) + 1 < B) (req : STCON.SeedScanRequest) :
    Option ControllerVerdict :=
  let I := modeConfigurationInstance ntm B w mode hB
  let setup := radixSeedSearchSetup ntm w.length B
  let n := radixVertexCount ntm w.length B
  let index := modeSubdivisionIndex ntm B w mode hB
  let edge := generatedSubdivisionAdj (STCON.layeredDigraph I) index
    (fun i => req.seed.testBit i.val)
  if h : req.sourceID < n then
    @runController Id _ n (fun u v => @decide (edge u v) (Classical.propDecidable _))
      (fun rad _ v => @decide (v ∈ round edge ⟨req.sourceID, h⟩ rad) (Classical.propDecidable _))
      ⟨setup.targetID, (radixSetup_endpoints_lt ntm w.length B hB).2⟩
  else none

private theorem modeRefScan_correct
    (ntm : MultiTapeNTM k Bool State) (B : ℕ) (w : List Bool) (mode : TargetMode)
    (hB : Fintype.card (Option State) + 1 < B) (req : STCON.SeedScanRequest)
    (hsrc : req.sourceID < radixVertexCount ntm w.length B) :
    ∃ verdict, modeRefScan ntm B w mode hB req = some verdict ∧
      verdict.Correct
        (generatedSubdivisionAdj
          (STCON.layeredDigraph (modeConfigurationInstance ntm B w mode hB))
          (modeSubdivisionIndex ntm B w mode hB)
          (fun i => req.seed.testBit i.val))
        ⟨req.sourceID, hsrc⟩
        ⟨(radixSeedSearchSetup ntm w.length B).targetID,
          (radixSetup_endpoints_lt ntm w.length B hB).2⟩ := by
  dsimp only [modeRefScan]
  rw [dite_eq_left hsrc]
  exact @runController_correct Id _ _ _ _ ⟨req.sourceID, hsrc⟩
    ⟨(radixSeedSearchSetup ntm w.length B).targetID, (radixSetup_endpoints_lt ntm w.length B hB).2⟩
    (fun u v => @decide _ (Classical.propDecidable _))
    (fun rad _ v => @decide _ (Classical.propDecidable _))
    (fun _ _ => rfl) (fun _ _ _ => decide_eq_decide.mpr Iff.rfl)

private theorem modeSeedScheduler_math_spec
    (ntm : MultiTapeNTM k Bool State) (w : List Bool) (j : ℕ) (mode : TargetMode) :
    ∃ result : SeedAnswer
        (radixSeedSearchSetup ntm w.length
          (roundRadix State w.length j)).parameters.search.seedWidth,
      STCON.runSeedSchedulerFor
        (radixSeedSearchSetup ntm w.length (roundRadix State w.length j))
        (radixSetup_endpoints_lt ntm w.length (roundRadix State w.length j)
          (card_lt_roundRadix w.length j)).1
        (fun pos hpos => radixSetup_originalSourceID_lt ntm w.length
          (roundRadix State w.length j) (position := pos) hpos)
        (fun f => [modeRefScan ntm (roundRadix State w.length j) w mode
          (card_lt_roundRadix w.length j) f.request]) = [some result] ∧
      (result.reachable = true ↔ modeRoundInstance ntm w j mode ∈ STCON) := by
  let B := roundRadix State w.length j
  let hB := card_lt_roundRadix (State := State) w.length j
  let I := modeConfigurationInstance ntm B w mode hB
  let setup := radixSeedSearchSetup ntm w.length B
  let size := setup.parameters.search
  let n := size.subdivision.vertexCount
  let index := modeSubdivisionIndex ntm B w mode hB
  let hends := radixSetup_endpoints_lt ntm w.length B hB
  let hroot := fun pos hpos =>
    radixSetup_originalSourceID_lt ntm w.length B (position := pos) hpos
  let srcCoord := STCON.layeredCoordinates I (STCON.layeredStart I)
  let tgtCoord := STCON.layeredCoordinates I (STCON.layeredTarget I)
  -- Align setup endpoints and original-source roots with the indexed subdivision coordinates.
  have hids := radixSetup_endpoints ntm B w mode hB
  have hsourceEq : (⟨setup.sourceID, hends.1⟩ : Fin n) =
      index (root size.subdivision.chainBound srcCoord) :=
    Fin.ext (Prod.mk.inj hids).1
  have htargetEq : (⟨setup.targetID, hends.2⟩ : Fin n) =
      index (root size.subdivision.chainBound tgtCoord) :=
    Fin.ext (Prod.mk.inj hids).2
  have hroots : List.ofFn (fun pos : Fin size.subdivision.originalCount =>
      (⟨setup.originalSourceID pos.val, hroot _ pos.isLt⟩ : Fin n)) =
      List.ofFn (originalRootID index) := by
    refine List.ext_getElem ?_ fun i _ hi => Fin.ext ?_
    · simpa only [List.length_ofFn] using radixSetup_originalCount ntm B w mode hB
    · simpa [originalRootID, index, setup, modeSubdivisionIndex_val] using
        radixSetup_originalSourceID_eq ntm B w mode hB
          ⟨i, by simpa only [List.length_ofFn] using hi⟩
  -- Invoke `runGeneratedSeedSearch_correct` and translate via `runSeedSchedulerFor_eq`.
  let controller (sbits : Fin (codeLength I.n (I.n - 1)) → Bool) (u : Fin n) :=
    [modeRefScan ntm B w mode hB ⟨setup, (BitString.equivFin _ sbits).val, u.val⟩]
  have hb (sbits : Fin (codeLength I.n (I.n - 1)) → Bool)
      (v : Fin ((I.n - 1) + 1) × Fin I.n) :
      generatedWeight sbits v ≤ size.subdivision.chainBound :=
    (generatedWeight_lt_bound sbits v).le
  obtain ⟨result, hrun, _, _, hreach⟩ :=
    runGeneratedSeedSearch_correct (STCON.layeredDigraph I) (fun _ => rfl) index hb
      srcCoord tgtCoord controller fun sbits u => by
        obtain ⟨verdict, hscan, hcorr⟩ := modeRefScan_correct ntm B w mode hB
          ⟨setup, (BitString.equivFin _ sbits).val, u.val⟩ u.isLt
        have hbits : (fun i : Fin (codeLength I.n (I.n - 1)) =>
            (BitString.equivFin _ sbits).val.testBit i.val) = sbits :=
          funext fun _ => BitString.testBit_equivFin ..
        rw [hbits, htargetEq] at hcorr
        refine ⟨verdict, congrArg (· :: []) hscan, ?_⟩
        cases verdict with
        | bad _ => exact hcorr.2
        | decided _ => exact hcorr
  rw [runSeedSearchIndexed_eq] at hrun
  refine ⟨result, ?_, hreach.trans (STCON.layeredDigraph_reachable_iff I)⟩
  have hsched := STCON.runSeedSchedulerFor_eq setup hends.1 hroot
    (fun r => [modeRefScan ntm B w mode hB r])
  rw [hsched, runSeedSearchIndexed_eq, hroots, hsourceEq]
  exact hrun

/-! ### Complete single-round specification -/

/-- Complete single-round specification of `roundSeedScheduler ntm w j mode`: halting clock,
linear encoded-state bound, and a unique successful first-halting trace deciding
`modeRoundInstance ntm w j mode ∈ STCON`. -/
structure SingleRoundSpec
    (ntm : MultiTapeNTM k Bool State) (w : List Bool) (j : ℕ) (mode : TargetMode) : Prop where
  /-- Every branch halts within `radixSeedSchedulerClock k (roundRadix State w.length j)`. -/
  haltsWithin :
    (roundSeedScheduler ntm w j mode).HaltsWithin w
      (radixSeedSchedulerClock k (roundRadix State w.length j))
  /-- Every prefix state has encoded length at most
  `cSched k State * (j + Nat.log2 w.length + 1)`. -/
  length_run_le :
    ∀ bits,
      (STCON.SeedSchedulerMachine.encState STCON.encJustesenSourceLoopState
        ((roundSeedScheduler ntm w j mode).run w bits)).length ≤
        cSched k State * (j + Nat.log2 w.length + 1)
  /-- There is a unique first-halting choice trace producing a reply, and its reachability verdict
  decides `modeRoundInstance ntm w j mode ∈ STCON`. -/
  exists_unique_answer :
    ∃ (answer : STCON.SeedSchedulerMachine.Answer) (bits : List Bool),
      (answer.reachable = true ↔ modeRoundInstance ntm w j mode ∈ STCON) ∧
      (roundSeedScheduler ntm w j mode).FirstHalting w bits
        (roundSeedScheduler ntm w j mode).init ∧
      STCON.SeedSchedulerMachine.reply ((roundSeedScheduler ntm w j mode).run w bits) =
        some (some answer) ∧
      ∀ other,
        (roundSeedScheduler ntm w j mode).FirstHalting w other
          (roundSeedScheduler ntm w j mode).init →
        (STCON.SeedSchedulerMachine.reply ((roundSeedScheduler ntm w j mode).run w other)).isSome →
        other = bits

/-- Single-round correctness, clock, space, and trace-uniqueness theorem for the inner Justesen
seed scheduler at round `j` and sink selector `mode`. -/
theorem modeSeedScheduler_single_round
    (ntm : MultiTapeNTM k Bool State) (w : List Bool) (j : ℕ) (mode : TargetMode) :
    SingleRoundSpec ntm w j mode := by
  let B := roundRadix State w.length j
  let hB := card_lt_roundRadix (State := State) w.length j
  let I := modeConfigurationInstance ntm B w mode hB
  let setup := radixSeedSearchSetup ntm w.length B
  let field := radixFieldContext k B
  let n := roundVertexCount ntm w j
  let index := modeSubdivisionIndex ntm B w mode hB
  let scan := modeSeedSchedulerScan ntm mode
  let start := fun r => STCON.justesenSourceLoopEntryOfRequest r field
  obtain ⟨hscanHalt, hscanLen⟩ := modeSeedScheduler_bounds ntm w j mode
  refine ⟨hscanHalt, hscanLen, ?_⟩
  have hends := radixSetup_endpoints_lt ntm w.length B hB
  have hroot (pos : ℕ) (hpos : pos < setup.parameters.search.subdivision.originalCount) :=
    radixSetup_originalSourceID_lt ntm w.length B hpos
  -- Step 1: every valid requested source scan has a unique successful first-halting trace.
  have hspec (f : STCON.SeedSchedulerFrame) (hs : f.request.setup = setup) (hv : f.Valid) :
      ∃! bits, scan.FirstHalting w bits (start f.request) ∧
        (SourceRoundLoop.reply (scan.replay w bits (start f.request))).isSome := by
    obtain ⟨seed, source, _, _, hre⟩ := modeSeedScheduler_reenter ntm w j mode f hs hv
    change ∃! bits, (scan.withInit (start f.request)).FirstHalting w bits
        (scan.withInit (start f.request)).init ∧
      (SourceRoundLoop.reply ((scan.withInit (start f.request)).run w bits)).isSome
    rw [hre]
    have haccept := SourceRoundLoop.machine_accept_iff
      (SourceRoundLoop.start ⟨⟨setup.parameters, field, seed.val⟩, source.val, setup.targetID⟩ n)
      (modeRetainedSourceRound ntm mode (SourceRoundLoop.start dummySourceContext 0))
      STCON.justesenRetainedSourceRoundEntry STCON.justesenRetainedSourceRoundReply
      (modeSourceMembershipMachine ntm mode) STCON.justesenSourceMembershipStart
      MembershipTally.retainedReply
    refine (existsUnique_congr fun bits => ?_).mpr
      (modeSourceLoop_correct_and_unique ntm B w mode hB seed source
        ⟨setup.targetID, hends.2⟩).1
    exact (and_congr_right fun _ => haccept _).trans exists_and_left.symm
  -- Step 2: every successful source-scan reply matches the pure reference controller `modeRefScan`.
  have hscanEqRef (f : STCON.SeedSchedulerFrame) (hs : f.request.setup = setup) (hv : f.Valid)
      (bits : List Bool) (verdict : ControllerVerdict)
      (hfirst : scan.FirstHalting w bits (start f.request))
      (hret : SourceRoundLoop.reply (scan.replay w bits (start f.request)) = some verdict) :
      modeRefScan ntm B w mode hB f.request = some verdict := by
    obtain ⟨seed, source, hseed, hsource, hre⟩ := modeSeedScheduler_reenter ntm w j mode f hs hv
    have hrun : (scan.withInit (start f.request)).run w bits = .inr (some verdict) := by
      rw [NondeterministicQueryMachine.run_withInit]
      revert hret
      cases scan.replay w bits (start f.request) <;> simp [SourceRoundLoop.reply]
    change (scan.withInit (start f.request)).FirstHalting w bits
      (scan.withInit (start f.request)).init at hfirst
    rw [hre] at hfirst hrun
    have hcorr := (modeSourceLoop_correct_and_unique ntm B w mode hB seed source
      ⟨setup.targetID, hends.2⟩).2 bits verdict hfirst hrun
    have hbits : (BitString.equivFin (codeLength I.n (I.n - 1))).symm seed =
        fun i => f.request.seed.testBit i.val :=
      funext fun i =>
        (BitString.equivFin_symm_apply (n := codeLength I.n (I.n - 1)) seed i).trans
          (congrArg (·.testBit i.val) hseed)
    have hedgeEq : (fun u v => modeSubdivisionAdjacent ntm B w mode hB seed u v = true) =
        generatedSubdivisionAdj (STCON.layeredDigraph I) index
          (fun i => f.request.seed.testBit i.val) := by
      ext u v
      simp only [modeSubdivisionAdjacent, decide_eq_true_eq]
      rw [hbits]
    have hcorr' : verdict.Correct
        (generatedSubdivisionAdj (STCON.layeredDigraph I) index
          (fun i => f.request.seed.testBit i.val))
        source ⟨setup.targetID, hends.2⟩ := hedgeEq ▸ hcorr
    obtain ⟨ref, hscan, href⟩ := modeRefScan_correct ntm B w mode hB f.request
      (hsource ▸ source.isLt)
    have heq : source = ⟨f.request.sourceID, hsource ▸ source.isLt⟩ := Fin.ext hsource
    rw [hscan, href.eq (heq ▸ hcorr')]
  -- Step 3: lift scan existence/uniqueness and reference agreement to the full seed scheduler.
  obtain ⟨bits, hfirst, hresult⟩ :=
    STCON.SeedSchedulerMachine.exists_successful_firstHalting setup scan start SourceRoundLoop.reply
      w (fun f hs hv _ => (hspec f hs hv).exists)
  have hunique :=
    STCON.SeedSchedulerMachine.subsingleton_successful_firstHalting setup scan start
      SourceRoundLoop.reply w fun f hs hv _ _ hl _ hr => (hspec f hs hv).unique hl hr
  obtain ⟨answer, hanswer⟩ := Option.isSome_iff_exists.mp hresult
  obtain ⟨actual, hactual, hpack⟩ :=
    STCON.SeedSchedulerMachine.runSeedSchedulerFor_eq_of_firstHalting
      setup hends.1 hroot (radixSetup_seedLimit ntm w.length B) scan start SourceRoundLoop.reply w
      (fun r => [modeRefScan ntm B w mode hB r])
      (fun f hs hv _ trace value hhalt hret =>
        congrArg (fun x => [x]) (hscanEqRef f hs hv trace value hhalt hret))
      bits answer hfirst hanswer
  obtain ⟨result, hmathEq, hreach⟩ := modeSeedScheduler_math_spec ntm w j mode
  obtain rfl : actual = some result := List.singleton_inj.mp (hactual.symm.trans hmathEq)
  let selected : STCON.SeedSchedulerMachine.Answer := ⟨result.seed.val, result.reachable⟩
  obtain rfl : answer = some selected := hpack.symm
  exact ⟨selected, bits, hreach, hfirst, hanswer,
    fun other hother hr => hunique ⟨hother, hr⟩ ⟨hfirst, hresult⟩⟩

end SingleRound

end Cslib.Complexity.UnambiguousRadix
