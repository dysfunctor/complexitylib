/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.HCom.SimWord.Core
public import CslibFrontier.Crypto.Protocols.UC.Functionality.HomomorphicCommitment.WordState
import CslibFrontier.Crypto.Protocols.UC.ExecutionConcrete
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.List.LookupUpdate
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators

/-!
# Exact Execution Equivalence of `hComSim0Word` and `hComSim0`

The computable word-state simulator `hComSim0Word cap` and the simulator `hComSim0 cap` have the
same UC execution distribution against `fHCom 0 cap`, for every static corruption set, environment,
security parameter, and auxiliary input (#1212).

The proof is a refinement along `HComSimWordState.toSimState`. Each outer-network handler refines
its counterpart in `simOuter` as a program, that is, up to equality of `ProbOracleComp` terms. The
only step that holds up to distribution is the delivery of an OT output to a corrupted verifier,
where `sampleGF2Affine` replaces `ProbComp.sampleFinset`.

## Main results

* `Cslib.Crypto.Protocols.UC.eval_exec_hComSim0Word_eq`: execution equivalence of
  `hComSim0Word cap` and `hComSim0 cap` against `fHCom 0 cap`.
* `Cslib.Crypto.Protocols.UC.hComSim0Word_polyBounded`: the call budget `4 * X + 3` of `hComSim0`
  also holds for `hComSim0Word cap`.
* `Cslib.Crypto.Protocols.UC.eval_exec_fHComWord_hComSim0Word_eq`: the same equivalence with the
  word-state functionality `fHComWord 0 cap` on the left-hand side, combining it with
  `eval_exec_fHComWord_eq`.

## Scope and guarantees

These results hold in this library's two-party, static-corruption, pull-based word-port UC model;
no equivalence with interactive Turing machine UC [Canetti2020] is claimed.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.BitString Cslib.Probability
open Cslib.ForMathlib.List (lookup_cons_eq_functionUpdate lookup_cons_fin lookup_fill)

namespace HCom

/-! ### Simulated OT sessions -/

section Tables

variable (L : ℕ) (t : SimOTTables)

namespace SimOTTables

private theorem toSub_cons_msgs (sid : ℕ) (p : List Bool × List Bool) :
    ({ t with msgs := (sid, p) :: t.msgs } : SimOTTables).toSub L =
      Function.update (t.toSub L) sid { t.toSub L sid with
        ot := { (t.toSub L sid).ot with senderMsgs := some ⟨p.1, p.2⟩ } } := by
  funext j
  by_cases h : j = sid <;> simp [toSub, List.lookup_cons_eq_ite, Function.update, h]

private theorem toSub_cons_choice (sid : ℕ) (b : Bool) :
    ({ t with choice := (sid, b) :: t.choice } : SimOTTables).toSub L =
      Function.update (t.toSub L) sid { t.toSub L sid with
        ot := { (t.toSub L sid).ot with receiverChoice := some b } } := by
  funext j
  by_cases h : j = sid <;> simp [toSub, List.lookup_cons_eq_ite, Function.update, h]

private theorem toSub_cons_deliv (sid : ℕ) :
    ({ t with deliv := sid :: t.deliv } : SimOTTables).toSub L =
      Function.update (t.toSub L) sid { t.toSub L sid with
        ot := { (t.toSub L sid).ot with delivered := true } } := by
  funext j
  by_cases h : j = sid <;> simp [toSub, Function.update, h]

private theorem toSub_cons_abort (sid : ℕ) :
    ({ t with abort := sid :: t.abort } : SimOTTables).toSub L =
      Function.update (t.toSub L) sid { t.toSub L sid with
        ot := { (t.toSub L sid).ot with aborted := true } } := by
  funext j
  by_cases h : j = sid <;> simp [toSub, Function.update, h]

private theorem stepInput_toSub (sid : ℕ) (i : Fin 2) (x : OTInput (List Bool)) :
    Prod.map _root_.id (toSub L) (t.stepInput L sid i x) =
      Prod.map _root_.id (Function.update (t.toSub L) sid)
        (fotFixedLenInput i x (t.toSub L sid)) := by
  by_cases hi : i = 0
  · cases x with
    | send msgs =>
      have hm : (t.toSub L sid).ot.senderMsgs.isNone = (t.msgs.lookup sid).isNone :=
        Option.isNone_map
      simp only [stepInput, fotFixedLenInput, hi, ↓reduceIte, hm]
      split_ifs
      · simp only [Prod.map_apply, id_eq, toSub_cons_msgs, listRow_zero]
        rfl
      · simp
    | choose _ | query => simp [stepInput, fotFixedLenInput, hi]
  · cases x with
    | choose b =>
      have hc : (t.toSub L sid).ot.receiverChoice.isNone = (t.choice.lookup sid).isNone := rfl
      simp only [stepInput, fotFixedLenInput, hi, ↓reduceIte, hc]
      split_ifs <;> simp [toSub_cons_choice]
    | send _ | query => simp [stepInput, fotFixedLenInput, hi]

private theorem stepBackdoor_toSub (sid : ℕ) (q : OTBackdoor) :
    Prod.map _root_.id (toSub L) (t.stepBackdoor L sid q) =
      Prod.map _root_.id (Function.update (t.toSub L) sid)
        (fotFixedLenBackdoor q (t.toSub L sid)) := by
  cases q with
  | query => simp [stepBackdoor, fotFixedLenBackdoor]
  | deliver =>
    dsimp only [stepBackdoor, fotFixedLenBackdoor]
    rw [show (t.toSub L sid).ot.senderMsgs.isSome = (t.msgs.lookup sid).isSome from
      Option.isSome_map]
    change _ = Prod.map _ _ (if ((t.msgs.lookup sid).isSome && (t.choice.lookup sid).isSome &&
      !t.abort.contains sid) = true then _ else _)
    split_ifs <;> simp [toSub_cons_deliv]
  | abort =>
    dsimp only [stepBackdoor, fotFixedLenBackdoor]
    change _ = Prod.map _ _ (if (!t.deliv.contains sid) = true then _ else _)
    split_ifs <;> simp [toSub_cons_abort]

private theorem stepRouted_toSub (C : Finset (Fin 2)) (sid : ℕ)
    (rq : RoutedNetQ 2 (OTInput (List Bool)) OTBackdoor) :
    Prod.map _root_.id (toSub L) (t.stepRouted C L sid rq) =
      Prod.map _root_.id (Function.update (t.toSub L) sid)
        (routedPure C fotFixedLenInput fotFixedLenBackdoor rq (t.toSub L sid)) := by
  rcases rq with ⟨i, x⟩ | q
  · have h := stepInput_toSub L t sid i x
    simp only [Prod.map, id_eq, Prod.mk.injEq] at h
    rw [routedPure_inl]
    by_cases hi : i ∈ C <;> simp [stepRouted, hi, h]
  · have h := stepBackdoor_toSub L t sid q
    simp only [Prod.map, id_eq, Prod.mk.injEq] at h
    rw [routedPure_inr]
    simp [stepRouted, h]

private theorem toSub_fillMsgs (m : ℕ) (d : List Bool) :
    (t.fillMsgs m d).toSub L = fun sid =>
      if sid < m && (t.toSub L sid).ot.senderMsgs.isNone then
        { t.toSub L sid with ot := { (t.toSub L sid).ot with senderMsgs := some ⟨d, d⟩ } }
      else t.toSub L sid := by
  funext sid
  simp only [toSub, fillMsgs, lookup_fill, Option.isNone_map]
  split_ifs <;> rfl

private theorem toSub_fillChoice (m : ℕ) :
    (t.fillChoice m).toSub L = fun sid =>
      if sid < m && (t.toSub L sid).ot.receiverChoice.isNone then
        { t.toSub L sid with ot := { (t.toSub L sid).ot with receiverChoice := some false } }
      else t.toSub L sid := by
  funext sid
  simp only [toSub, fillChoice, lookup_fill]
  by_cases h : (decide (sid < m) && (t.choice.lookup sid).isNone) = true <;>
    simp only [h, ↓reduceIte, Bool.false_eq_true]

private theorem fullDiff_eq {c κ : ℕ} (j : Fin (4 * κ)) :
    t.fullDiff (c + κ) j.val = simFullDiff c (t.toSub (c + κ)) j := by
  dsimp only [fullDiff, simFullDiff, toSub]
  cases t.msgs.lookup j.val <;> rfl

private theorem mainDiff_eq {c κ : ℕ} (j : Fin (4 * κ)) :
    t.mainDiff c (c + κ) j.val = List.ofFn (simMainDiffs (c := c) (t.toSub (c + κ)) j) := by
  rw [mainDiff, listRow_zero]
  refine congrArg List.ofFn ?_
  dsimp only [fullDiff, simMainDiffs, toSub]
  cases t.msgs.lookup j.val with
  | none =>
    funext i
    simp only [ofList, List.getD_eq_getElem?_getD, List.getElem?_replicate]
    split <;> rfl
  | some p => exact ofList_listXor_pair_le (Nat.le_add_right c κ) p.1 p.2

private theorem selectAll_eq {κ : ℕ} (delta : List Bool) :
    t.selectAll (4 * κ) delta = List.ofFn fun j : Fin (4 * κ) =>
      simSelectOT (t.toSub L) j (delta.getD j.val false) := by
  rw [selectAll, List.map_range_eq_ofFn]
  refine congrArg List.ofFn (funext fun j => ?_)
  dsimp only [select, simSelectOT, toSub]
  cases t.msgs.lookup j.val <;> rfl

end SimOTTables

end Tables

/-! ### Word-level vector operations -/

private theorem ofList_linVecWord (c : ℕ) (ids : List ℕ) :
    ofList c (linVecWord c ids) = linVec c ids := by
  have h : ∀ (init : BitString c) (i : Fin c),
      ids.foldl (fun acc id => acc ^^ (id == i.val)) (init i) =
        ids.foldl (fun acc id => if h : id < c then acc + Pi.single ⟨id, h⟩ true else acc)
          init i := by
    induction ids with
    | nil => intro _ _; rfl
    | cons id ids ih =>
      intro init i
      rw [List.foldl_cons, List.foldl_cons, ← ih]
      refine congrArg (List.foldl _ · ids) ?_
      by_cases hid : id < c
      · simp [hid, Pi.single_apply, Fin.ext_iff, Bool.zero_eq_false, Bool.add_eq_xor, eq_comm,
          beq_eq_decide]
      · have hne : (id == i.val) = false := beq_false_of_ne (by omega)
        simp [hid, hne]
  funext i
  rw [linVec, ← h]
  simp [ofList, linVecWord, Bool.zero_eq_false]

private theorem strictMajorityWord_eq {c m : ℕ} (P : Fin m → BitString c) :
    strictMajorityWord (List.ofFn fun j => List.ofFn (P j)) =
      (strictMajorityVec P).map List.ofFn := by
  have hcount (j : Fin m) : (List.ofFn fun i => List.ofFn (P i)).count (List.ofFn (P j)) =
      (Finset.univ.filter fun i => P i = P j).card := by
    rw [List.count, List.ofFn_eq_map (f := fun i => List.ofFn (P i)), List.countP_map,
      List.countP_eq_length_filter]
    simp only [Function.comp_def, beq_eq_decide, List.ofFn_inj]
    rfl
  have hfind (l : List (Fin m)) :
      l.findSome? (fun j => if m < 2 * (Finset.univ.filter fun i => P i = P j).card
        then some (P j) else none) =
      (l.find? fun j => m < 2 * (Finset.univ.filter fun i => P i = P j).card).map P := by
    induction l with
    | nil => rfl
    | cons j l ih =>
      by_cases h : m < 2 * (Finset.univ.filter fun i => P i = P j).card <;>
        simp [h, ih]
  rw [strictMajorityVec, hfind, Option.map_map, strictMajorityWord]
  conv_lhs => rw [List.ofFn_eq_map, List.find?_map, ← List.ofFn_eq_map]
  simp only [Function.comp_def, List.length_ofFn, hcount]

private theorem setupSampleMask_getD {c κ : ℕ} (s : HComSimWordState) (es : List (List Bool))
    (resp : SetupResp) (j : Fin (4 * κ)) :
    (s.setupSampleMask c κ es resp.ys).getD j.val false = true ↔
      j ∈ simSetupSampleSet (s.toSimState c κ) es resp := by
  rw [HComSimWordState.setupSampleMask, List.getD_map_range _ _ j.isLt]
  dsimp only [simSetupSampleSet, HComSimWordState.toSimState]
  cases s.extractedU with
  | none => simp
  | some u =>
    change (!(s.sub.mainDiff c (c + κ) j.val == listRow c 0 u && _)) = true ↔ _
    simp only [Option.map_some, SimOTTables.mainDiff_eq, SimOTTables.fullDiff_eq, listRow_zero,
      Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true',
      Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq, List.ofFn_inj, not_and,
      List.all_eq_false, List.mem_range, beq_iff_eq, Fin.exists_iff, exists_prop]
    by_cases hu : simMainDiffs (s.sub.toSub (c + κ)) j = ofList c u <;> simp [hu]

/-! ### Sampling loops -/

/-- Columns represented by an association list of column words. -/
private def toCols {m : ℕ} (κ : ℕ) (acc : List (ℕ × List Bool)) : Fin m → BitString κ :=
  fun j => ofList κ ((acc.lookup j.val).getD [])

private theorem toCols_cons {m κ k : ℕ} (hk : k < m) (col : List Bool)
    (acc : List (ℕ × List Bool)) :
    (toCols κ ((k, col) :: acc) : Fin m → BitString κ) =
      Function.update (toCols κ acc) ⟨k, hk⟩ (ofList κ col) :=
  lookup_cons_fin hk (fun o => ofList κ (o.getD [])) col acc

private theorem simSetupTagsLoop_eq {c κ : ℕ} (es : List (List Bool)) (ys : List Bool)
    (s : HComSimWordState) :
    ∀ (k : ℕ) (hk : k ≤ 4 * κ),
      simSetupTagsLoop es ys (s.toSimState c κ).delQ k hk =
        toCols κ <$> setupTagsLoopWord c κ es ys s.delQ k
  | 0, _ => by
    rw [simSetupTagsLoop, setupTagsLoopWord, map_pure]
    exact congrArg pure (funext fun _ => funext fun _ => rfl)
  | k + 1, hk => by
    dsimp only [simSetupTagsLoop, setupTagsLoopWord]
    rw [simSetupTagsLoop_eq es ys s k (by omega), bind_map_left, map_bind]
    refine bind_congr fun acc => ?_
    dsimp only [HComSimWordState.toSimState]
    cases s.delQ.lookup k with
    | none => simp only [Option.map_none, map_bind, map_pure, toCols_cons hk]
    | some e =>
      simp only [Option.map_some, map_pure, toCols_cons hk]
      refine congrArg (fun col => pure (Function.update _ _ col)) (funext fun t => ?_)
      simp only [DelQWord.toDelQEntry, ofList, maskColumn, List.getD_map_range _ _ t.isLt, dotMain]

/-- Opening tag bits and per-session constraints represented by the result of
`openTagLoopWord`. -/
private def toOpenRes (c m : ℕ)
    (res : List (ℕ × Bool) × List (ℕ × OpenEqWord)) :
    BitString m × (Fin m → List (OpenEq c)) :=
  (fun j => (res.1.lookup j.val).getD false,
    fun j => (openEqsAt res.2 j.val).map (OpenEqWord.toOpenEq c))

private theorem update_openEqsAt {c m k : ℕ} (hk : k < m) (e : OpenEqWord)
    (l : List (ℕ × OpenEqWord)) :
    (fun j : Fin m => (openEqsAt ((k, e) :: l) j.val).map (OpenEqWord.toOpenEq c)) =
      Function.update (fun j : Fin m => (openEqsAt l j.val).map (OpenEqWord.toOpenEq c)) ⟨k, hk⟩
        (e.toOpenEq c :: (openEqsAt l k).map (OpenEqWord.toOpenEq c)) := by
  funext j
  by_cases h : j = ⟨k, hk⟩
  · subst h
    simp [openEqsAt]
  · have h' : k ≠ j.val := fun he => h (Fin.ext he.symm)
    simp [openEqsAt, h, h']

private theorem simOpenTagLoop_eq {c κ : ℕ} (ids : List ℕ) (v : Bool) (s : HComSimWordState) :
    ∀ (k : ℕ) (hk : k ≤ 4 * κ),
      simOpenTagLoop ids v (s.toSimState c κ).sentD (s.toSimState c κ).delQ
          (s.toSimState c κ).openEqs k hk =
        toOpenRes c (4 * κ) <$>
          openTagLoopWord c ids (linVecWord c ids) v s.sentD s.delQ s.openEqs k
  | 0, _ => by
    rw [simOpenTagLoop, openTagLoopWord, map_pure]
    rfl
  | k + 1, hk => by
    dsimp only [simOpenTagLoop, openTagLoopWord]
    rw [simOpenTagLoop_eq ids v s k (by omega), bind_map_left, map_bind]
    refine bind_congr fun res => ?_
    dsimp only [HComSimWordState.toSimState]
    cases s.delQ.lookup k with
    | some e =>
      simp only [Option.map_some, map_pure, toOpenRes, dotMain, ofList_linVecWord,
        lookup_cons_fin hk (Option.getD · false), Option.getD_some]
      rfl
    | none =>
      have hcons (b : Bool) : gf2ConsistentBitString c ((linVec c ids, b) ::
            ((openEqsAt res.2 k).map (OpenEqWord.toOpenEq c)).map fun e => (e.vec, e.tagBit)) =
          gf2Consistent c ((linVecWord c ids, b) ::
            (openEqsAt res.2 k).map fun e => (e.vec, e.tagBit)) := by
        rw [← gf2ConsistentBitString_map_ofList, List.map_cons, ofList_linVecWord, List.map_map,
          List.map_map]
        rfl
      simp only [Option.map_none, toOpenRes, hcons, apply_ite (Functor.map _), map_bind, map_pure,
        lookup_cons_fin hk (Option.getD · false), Option.getD_some, update_openEqsAt hk,
        OpenEqWord.toOpenEq, ofList_linVecWord]

/-! ### Outer-network handlers -/

section Handlers

open HComSimWordState SimOTTables

variable (c κ : ℕ) (C : Finset (Fin 2)) (s : HComSimWordState)

/-- Interpret the word state in a handler result. -/
private abbrev absRes (r : HComNetR × HComSimWordState) : HComNetR × HComSimState c κ :=
  Prod.map _root_.id (toSimState c κ) r

private theorem netStartCommitterSetup_refines :
    simOuter C .startCommitterSetup (s.toSimState c κ) =
      pure (absRes c κ (s.netStartCommitterSetup c κ C)) := by
  dsimp only [simOuter, netStartCommitterSetup, toSimState]
  split_ifs
  · rfl
  · simp only [absRes, Prod.map_apply, id_eq, toSimState, toSub_fillMsgs]

private theorem netStartVerifierSetup_refines :
    simOuter C .startVerifierSetup (s.toSimState c κ) =
      pure (absRes c κ (s.netStartVerifierSetup κ C)) := by
  dsimp only [simOuter, netStartVerifierSetup, toSimState]
  split_ifs
  · rfl
  · simp only [absRes, Prod.map_apply, id_eq, toSimState, toSub_fillChoice]

private theorem extractedU_eq :
    strictMajorityVec (simMainDiffs (c := c) (κ := κ) (s.sub.toSub (c + κ))) =
      (strictMajorityWord ((List.range (4 * κ)).map (s.sub.mainDiff c (c + κ)))).map
        (ofList c) := by
  rw [List.map_range_eq_ofFn]
  simp only [mainDiff_eq, strictMajorityWord_eq, Option.map_map, Function.comp_def, ofList_ofFn,
    Option.map_id']

private theorem netSendSetupChallenge_refines :
    simOuter C .sendSetupChallenge (s.toSimState c κ) =
      absRes c κ <$> s.netSendSetupChallenge c κ C := by
  dsimp only [simOuter, netSendSetupChallenge, toSimState]
  by_cases h1 : (1 : Fin 2) ∈ C
  · simp only [h1, ↓reduceIte, map_pure]
    rfl
  simp only [h1, ↓reduceIte]
  cases hes : s.chalEs with
  | some es => simp [toSimState, hes]
  | none =>
    by_cases h : (s.aborted || !s.verifierSetup) = true
    · simp [toSimState, hes, h]
    simp only [h, ↓reduceIte, Bool.false_eq_true]
    cases pollFixedLenSubState (s.sub.toSub (c + κ)) (4 * κ) with
    | aborted => simp [toSimState]
    | pending => simp [toSimState, hes]
    | ready qs =>
      simp only [map_bind, map_pure, absRes, Prod.map_apply, id_eq, toSimState, extractedU_eq,
        apply_ite (Option.map (ofList c)), Option.map_none]

private theorem netSendSetupResponse_refines (es : List (List Bool)) :
    simOuter C (.sendSetupResponse es) (s.toSimState c κ) =
      absRes c κ <$> s.netSendSetupResponse c κ C es := by
  dsimp only [simOuter, netSendSetupResponse]
  by_cases h0 : (0 : Fin 2) ∈ C
  · simp only [h0, ↓reduceIte, map_pure]
    rfl
  simp only [h0, ↓reduceIte]
  cases hr : s.setupResp with
  | some p =>
    simp [toSimState, hr]
  | none =>
    rw [show (s.toSimState c κ).setupResp = none by simp [toSimState, hr]]
    dsimp only
    rw [show (s.toSimState c κ).committerSetup = s.committerSetup from rfl,
      show (s.toSimState c κ).chalEs = s.chalEs from rfl]
    by_cases h : (s.committerSetup && (if (1 : Fin 2) ∈ C then true else s.chalEs == some es) &&
      es.length == κ) = true <;> simp only [h, ↓reduceIte, Bool.false_eq_true]
    · simp only [simSetupTagsLoop_eq, ProbOracleComp.sample_map, bind_map_left, map_bind, map_pure,
        List.map_range_eq_ofFn]
      rfl
    · rfl

private theorem ofFn_delta_eq (f : ℕ → Bool) (g : Fin (4 * κ) → Bool)
    (h : ∀ j : Fin (4 * κ), f j.val = g j) :
    (List.range (4 * κ)).map f = List.ofFn g := by
  rw [List.map_range_eq_ofFn]
  exact congrArg List.ofFn (funext h)

private theorem selectAll_ofFn (δ : Fin (4 * κ) → Bool) :
    s.sub.selectAll (4 * κ) (List.ofFn δ) =
      List.ofFn fun j => simSelectOT (s.toSimState c κ).sub j (δ j) := by
  rw [selectAll_eq (c + κ)]
  simp [toSimState]

private theorem netVerifySetup_refines (resp : SetupResp) :
    simOuter C (.verifySetup resp) (s.toSimState c κ) =
      absRes c κ <$> s.netVerifySetup c κ C resp := by
  dsimp only [simOuter, netVerifySetup]
  rw [show (s.toSimState c κ).aborted = s.aborted from rfl,
    show (s.toSimState c κ).setupPassed = s.setupPassed from rfl,
    show (s.toSimState c κ).verifierSetup = s.verifierSetup from rfl,
    show (s.toSimState c κ).chalEs = s.chalEs from rfl]
  by_cases h1 : ((1 : Fin 2) ∈ C || s.aborted || s.setupPassed || !s.verifierSetup) = true
  · simp only [h1, ↓reduceIte, map_pure]
    rfl
  simp only [h1, ↓reduceIte, Bool.false_eq_true]
  cases s.chalEs with
  | none => rfl
  | some es =>
    by_cases h0 : (0 : Fin 2) ∈ C <;> simp only [h0, ↓reduceIte]
    · rw [map_bind]
      refine bind_congr fun w => ?_
      rw [ofFn_delta_eq κ _ (fun j => if j ∈ simSetupSampleSet (s.toSimState c κ) es resp then
        w.getD j.val false else false) fun j => by simp only [setupSampleMask_getD],
        selectAll_ofFn c]
      have hset : (Finset.univ.filter fun j : Fin (4 * κ) =>
          (s.setupSampleMask c κ es resp.ys).getD j.val false = true) =
            simSetupSampleSet (s.toSimState c κ) es resp :=
        Finset.ext fun j => by simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          setupSampleMask_getD]
      split_ifs <;> simp only [map_bind, map_pure, absRes, Prod.map_apply, id_eq, toSimState,
        ofList_ofFn, hset]
    · have hresp : ((s.toSimState c κ).setupResp.map Prod.snd == some resp) =
          (s.setupResp.map Prod.snd == some (resp.ys, resp.tags)) := by
        rcases resp with ⟨ys, tags⟩
        dsimp only [toSimState]
        cases s.setupResp with
        | none => rfl
        | some p =>
          rw [Bool.eq_iff_iff]
          simp [Prod.ext_iff]
      rw [hresp]
      split_ifs <;> rfl

private theorem netSendCommit_refines (id : ℕ) :
    simOuter C (.sendCommit id) (s.toSimState c κ) = absRes c κ <$> s.netSendCommit C id := by
  dsimp only [simOuter, netSendCommit]
  by_cases h0 : (0 : Fin 2) ∈ C
  · simp only [h0, ↓reduceIte, map_pure]
    rfl
  simp only [h0, ↓reduceIte]
  rw [show (s.toSimState c κ).sentD id = s.sentD.lookup id from rfl,
    show (s.toSimState c κ).committerSetup = s.committerSetup from rfl]
  cases s.sentD.lookup id with
  | some d => rfl
  | none =>
    dsimp only
    cases s.committerSetup with
    | false => rfl
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, map_bind]
      refine bind_congr fun r => ?_
      rcases r with _ | (_ | (_ | _ | _)) <;>
        simp only [map_bind, map_pure, absRes, Prod.map_apply, id_eq, toSimState,
          lookup_cons_eq_functionUpdate]

private theorem netRecvCommit_refines (id : ℕ) (d : Bool) :
    simOuter C (.recvCommit id d) (s.toSimState c κ) =
      absRes c κ <$> s.netRecvCommit c C id d := by
  dsimp only [simOuter, netRecvCommit]
  rw [show (s.toSimState c κ).aborted = s.aborted from rfl,
    show (s.toSimState c κ).setupPassed = s.setupPassed from rfl,
    show (s.toSimState c κ).recvD id = s.recvD.lookup id from rfl,
    show (s.toSimState c κ).sentD id = s.sentD.lookup id from rfl]
  split_ifs with h h0 hid hs
  · rfl
  · have hu : ((s.toSimState c κ).extractedU.getD 0) ⟨id, hid⟩ =
        (s.extractedU.getD []).getD id false := by
      dsimp only [toSimState]
      cases s.extractedU <;> rfl
    rw [hu]
    simp only [map_bind, map_pure, absRes, Prod.map_apply, id_eq, toSimState,
      lookup_cons_eq_functionUpdate]
  · simp [hid] at h
  · simp only [map_bind, map_pure, absRes, Prod.map_apply, id_eq, toSimState,
      lookup_cons_eq_functionUpdate]
  · rfl

private theorem netSendOpen_refines (ids : List ℕ) :
    simOuter C (.sendOpen ids) (s.toSimState c κ) =
      absRes c κ <$> s.netSendOpen c κ C ids := by
  dsimp only [simOuter, netSendOpen]
  by_cases h0 : (0 : Fin 2) ∈ C
  · simp only [h0, ↓reduceIte, map_pure]
    rfl
  simp only [h0, ↓reduceIte]
  rw [show (s.toSimState c κ).sentOpen ids = s.sentOpen.lookup ids from rfl,
    show (s.toSimState c κ).committerSetup = s.committerSetup from rfl]
  cases s.sentOpen.lookup ids with
  | some msg => rfl
  | none =>
    dsimp only
    rw [show (ids.all fun id => ((s.toSimState c κ).sentD id).isSome) =
      ids.all fun id => (s.sentD.lookup id).isSome from rfl]
    by_cases h : (!s.committerSetup || !ids.all fun id => (s.sentD.lookup id).isSome) = true <;>
      simp only [h, ↓reduceIte, Bool.false_eq_true]
    · rfl
    rw [map_bind]
    refine bind_congr fun r => ?_
    rcases r with _ | (_ | (_ | ⟨_, v⟩ | _)) <;> try rfl
    dsimp only
    rw [simOpenTagLoop_eq]
    simp only [ProbOracleComp.sample_map, bind_map_left, map_bind, map_pure,
      List.map_range_eq_ofFn, absRes, Prod.map_apply, id_eq, toSimState,
      lookup_cons_eq_functionUpdate, toOpenRes]

private theorem settleOpen_refines (ids : List ℕ) (y : Bool) (tag : List Bool)
    (δ : Fin (4 * κ) → Bool) :
    absRes c κ <$> s.settleOpen κ ids y tag (List.ofFn δ) =
      if checkOpenMsg κ (List.ofFn δ)
          (List.ofFn fun j => simSelectOT (s.toSimState c κ).sub j (δ j))
          (s.toSimState c κ).recvD ids y tag then do
        let _ ← qIdeal (.inl (0, .openLin ids))
        let _ ← qIdeal (.inr (.deliverOpen ids))
        return (.ack, { s.toSimState c κ with
          recvOpen := Function.update (s.toSimState c κ).recvOpen ids (some y) })
      else do
        let _ ← qIdeal (.inr .abort)
        return (.ack, { s.toSimState c κ with aborted := true }) := by
  rw [settleOpen, selectAll_ofFn c]
  change absRes c κ <$> (if checkOpenMsg κ (List.ofFn δ) _ (s.toSimState c κ).recvD ids y tag
    then _ else _) = _
  split_ifs <;> simp only [map_bind, map_pure, absRes, Prod.map_apply, id_eq, toSimState,
    lookup_cons_eq_functionUpdate]

private theorem netRecvOpen_refines (ids : List ℕ) (y : Bool) (tag : List Bool) :
    simOuter C (.recvOpen ids y tag) (s.toSimState c κ) =
      absRes c κ <$> s.netRecvOpen c κ C ids y tag := by
  dsimp only [simOuter, netRecvOpen]
  have hall : (ids.all fun id => ((s.toSimState c κ).recvD id).isSome) =
      ids.all fun id => (s.recvD.lookup id).isSome := rfl
  rw [show (s.toSimState c κ).aborted = s.aborted from rfl,
    show (s.toSimState c κ).setupPassed = s.setupPassed from rfl,
    show (s.toSimState c κ).recvOpen ids = s.recvOpen.lookup ids from rfl,
    show (s.toSimState c κ).sentOpen ids = s.sentOpen.lookup ids from rfl, hall]
  by_cases h : ((1 : Fin 2) ∈ C || s.aborted || !s.setupPassed || (s.recvOpen.lookup ids).isSome ||
      !ids.all fun id => (s.recvD.lookup id).isSome) = true
  · simp only [h, ↓reduceIte, map_pure]
    rfl
  simp only [h, ↓reduceIte, Bool.false_eq_true]
  by_cases h0 : (0 : Fin 2) ∈ C <;> simp only [h0, ↓reduceIte]
  · have hu : (xorBits (s.toSimState c κ).recvD ids ^^
          (linVec c ids ⬝ᵥ (s.toSimState c κ).extractedU.getD 0)) =
        (xorBits (fun id => s.recvD.lookup id) ids ^^
          dotMain c (linVecWord c ids) (s.extractedU.getD [])) := by
      rw [dotMain, ofList_linVecWord]
      dsimp only [toSimState]
      cases s.extractedU <;> rfl
    rw [hu]
    by_cases hy : (y == (xorBits (fun id => s.recvD.lookup id) ids ^^
        dotMain c (linVecWord c ids) (s.extractedU.getD []))) = true <;>
      simp only [hy, ↓reduceIte, Bool.false_eq_true]
    · rw [ofFn_delta_eq κ _ (s.toSimState c κ).deltaVals fun _ => rfl, settleOpen_refines]
      rfl
    · rw [map_bind]
      refine bind_congr fun w => ?_
      have hK : (Finset.univ.filter fun j : Fin (4 * κ) =>
          (List.replicate (4 * κ) true).getD j.val false = true) = Finset.univ :=
        Finset.filter_true_of_mem fun j _ => by simp [List.getD, j.isLt]
      have hs (δ : Fin (4 * κ) → Bool) : ({ s with
            deltaKnown := List.replicate (4 * κ) true
            deltaVals := List.ofFn δ } : HComSimWordState).toSimState c κ =
          { s.toSimState c κ with deltaKnown := Finset.univ, deltaVals := δ } := by
        simp only [toSimState, hK, ofList_ofFn]
      rw [ofFn_delta_eq κ _ (fun j => if j ∈ (s.toSimState c κ).deltaKnown then
        (s.toSimState c κ).deltaVals j else w.getD j.val false)
        fun j => by simp [toSimState, ofList], settleOpen_refines, hs]
      rfl
  · split_ifs
    · simp only [map_bind, map_pure, absRes, Prod.map_apply, id_eq, toSimState,
        lookup_cons_eq_functionUpdate]
    · rfl

private theorem netHandle_refines (nq : HComNetQ) :
    simOuter C nq (s.toSimState c κ) = absRes c κ <$> s.netHandle c κ C nq := by
  cases nq with
  | startCommitterSetup => exact netStartCommitterSetup_refines c κ C s
  | startVerifierSetup => exact netStartVerifierSetup_refines c κ C s
  | sendSetupChallenge => exact netSendSetupChallenge_refines c κ C s
  | sendSetupResponse es => exact netSendSetupResponse_refines c κ C s es
  | verifySetup resp => exact netVerifySetup_refines c κ C s resp
  | sendCommit id => exact netSendCommit_refines c κ C s id
  | recvCommit id d => exact netRecvCommit_refines c κ C s id d
  | sendOpen ids => exact netSendOpen_refines c κ C s ids
  | recvOpen ids y tag => exact netRecvOpen_refines c κ C s ids y tag

end Handlers

/-! ### Corrupt-verifier OT sessions -/

private theorem eval_sampleFinset_linSol_bind {c : ℕ} {eqs : List (List Bool × Bool)}
    {eqs' : List (BitString c × Bool)} (h : eqs' = eqs.map fun e => (ofList c e.1, e.2))
    {α : Type} (next : BitString c → ProbComp α) :
    (if hne : gf2ConsistentBitString c eqs' = true then
        ProbComp.sampleFinset (linSol c eqs')
          ((gf2ConsistentBitString_eq_true_iff c eqs').mp hne) >>= next
      else pure 0 >>= next).eval =
      (sampleGF2Affine c eqs).eval.bind fun o => (next (ofList c (o.getD []))).eval := by
  rw [← Function.comp_def (fun x => (next x).eval) fun o : Option (List Bool) =>
    ofList c (o.getD []), ← PMF.bind_map,
    ← eval_sampleFinset_linSol_eq_map_sampleGF2Affine h, ← ProbComp.eval_bind]
  split_ifs <;> rfl

section CorruptVerifier

open HComSimWordState SimOTTables

variable (c κ : ℕ) (s : HComSimWordState)

private theorem ofList_maskColumn (es : List (List Bool)) (ys main : List Bool) (δ : Bool)
    (base : ℕ → Bool) :
    ofList κ (maskColumn c κ es ys main δ base) = fun t : Fin κ =>
      base t.val ^^ (ofList c (es.getD t.val []) ⬝ᵥ ofList c main) ^^ (δ && ys.getD t.val false) :=
  funext fun t => List.getD_map_range _ false t.isLt

private theorem deliverEqs_map (j : Fin (4 * κ)) (δ : Bool) :
    (((s.toSimState c κ).openEqs j).map fun e =>
        (e.vec, e.tagBit ^^ (δ && ((e.vec ⬝ᵥ fun i : Fin c =>
          ((s.toSimState c κ).sentD i.val).getD false) ^^ e.idealVal)))) =
      (s.deliverEqs c j.val δ).map fun e => (ofList c e.1, e.2) := by
  have hd : (fun i : Fin c => ((s.toSimState c κ).sentD i.val).getD false) =
      ofList c ((List.range c).map fun i => (s.sentD.lookup i).getD false) := by
    funext i
    rw [ofList, List.getD_map_range _ _ i.isLt]
    rfl
  rw [hd]
  dsimp only [toSimState, deliverEqs]
  rw [List.map_map, List.map_map]
  rfl

private theorem toSimState_recordDelivery (j : Fin (4 * κ)) (δ : Bool) (main mask : List Bool) :
    (s.recordDelivery c κ j.val δ main mask).toSimState c κ =
      let q := List.ofFn (ofList c main) ++ List.ofFn (ofList κ mask)
      let st := (s.toSimState c κ).sub j.val
      { s.toSimState c κ with
        sub := Function.update (s.toSimState c κ).sub j.val
          { st with ot := { st.ot with senderMsgs := some ⟨q, q⟩, delivered := true } }
        delQ := Function.update (s.toSimState c κ).delQ j
          (some { choice := δ, main := ofList c main, mask := ofList κ mask }) } := by
  have hsub := (toSub_cons_deliv (c + κ) { s.sub with
    msgs := (j.val, (listRow c 0 main ++ listRow κ 0 mask, listRow c 0 main ++ listRow κ 0 mask)) ::
      s.sub.msgs } j.val)
  rw [toSub_cons_msgs, Function.update_idem, Function.update_self] at hsub
  dsimp only [recordDelivery, toSimState]
  rw [hsub, lookup_cons_fin j.isLt (Option.map (DelQWord.toDelQEntry c κ)), listRow_zero,
    listRow_zero]
  rfl

private theorem subCorruptVerifier_deliver_refines (sid : ℕ) :
    (simSubCorruptVerifier sid (.inr .deliver) (s.toSimState c κ)).eval =
      (s.subCorruptVerifier c κ sid (.inr .deliver)).eval.map
        (Prod.map _root_.id (toSimState c κ)) := by
  have hskip : (pure (.inr .ack, s.toSimState c κ) : ProbComp
        (RoutedNetR (OTOutput (List Bool)) OTBackdoorReply × HComSimState c κ)).eval =
      (pure (.inr .ack, s) : ProbComp
        (RoutedNetR (OTOutput (List Bool)) OTBackdoorReply × HComSimWordState)).eval.map
          (Prod.map _root_.id (toSimState c κ)) := by
    rw [ProbComp.eval_pure, ProbComp.eval_pure, PMF.pure_map]
    rfl
  dsimp only [simSubCorruptVerifier, subCorruptVerifier]
  by_cases hsid : sid < 4 * κ
  swap
  · simp only [hsid, ↓reduceDIte, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact hskip
  rw [dite_eq_left hsid, decide_eq_true hsid, Bool.true_and]
  by_cases hg : (s.committerSetup && !s.sub.deliv.contains sid && !s.sub.abort.contains sid) = true
  swap
  · rw [ite_eq_right hg]
    exact (congrArg ProbComp.eval (ite_eq_right hg)).trans hskip
  rw [ite_eq_left hg]
  refine (congrArg ProbComp.eval (ite_eq_left hg)).trans ?_
  rw [show ((s.toSimState c κ).sub sid).ot.receiverChoice = s.sub.choice.lookup sid from rfl]
  cases hc : s.sub.choice.lookup sid with
  | none => exact hskip
  | some δ =>
    replace hc : ((s.toSimState c κ).sub sid).ot.receiverChoice = some δ := hc
    refine (eval_sampleFinset_linSol_bind (deliverEqs_map c κ s ⟨sid, hsid⟩ δ) _).trans ?_
    rw [ProbComp.eval_map, deliver, ProbComp.eval_bind, PMF.map_bind, PMF.map_bind]
    refine congrArg _ (funext fun o => ?_)
    have hrec := toSimState_recordDelivery c κ s ⟨sid, hsid⟩ δ (o.getD [])
    cases hr : s.setupResp with
    | none =>
      simp only [show (s.toSimState c κ).setupResp = none by simp [toSimState, hr], deliverMask, hr,
        ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure, PMF.bind_map, PMF.map_bind,
        PMF.pure_map, Prod.map_apply, id_eq, hrec, hc, Function.comp_def]
    | some p =>
      rcases p with ⟨es, ys, tags⟩
      simp only [show (s.toSimState c κ).setupResp = some (es, ⟨ys, tags⟩) by simp [toSimState, hr],
        deliverMask, hr, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind, PMF.pure_map,
        Prod.map_apply, id_eq, hrec, hc, ofList_maskColumn]

private theorem subCorruptVerifier_refines (sid : ℕ)
    (rq : RoutedNetQ 2 (OTInput (List Bool)) OTBackdoor) :
    (simSubCorruptVerifier sid rq (s.toSimState c κ)).eval =
      (s.subCorruptVerifier c κ sid rq).eval.map (Prod.map _root_.id (toSimState c κ)) := by
  rcases rq with ⟨i, x⟩ | (_ | _ | _)
  · dsimp only [simSubCorruptVerifier, subCorruptVerifier]
    have h := stepInput_toSub (c + κ) s.sub sid 1 x
    simp only [Prod.map, id_eq, Prod.mk.injEq] at h
    split_ifs
    · rw [ProbComp.eval_pure, ProbComp.eval_pure, PMF.pure_map]
      simp only [Prod.map, id_eq, toSimState, h]
    · rw [ProbComp.eval_pure, ProbComp.eval_pure, PMF.pure_map]
      rfl
  · rw [simSubCorruptVerifier, subCorruptVerifier, ProbComp.eval_pure, ProbComp.eval_pure,
      PMF.pure_map]
    rfl
  · exact subCorruptVerifier_deliver_refines c κ s sid
  · have h := stepBackdoor_toSub (c + κ) s.sub sid .abort
    simp only [Prod.map, id_eq, Prod.mk.injEq] at h
    rw [simSubCorruptVerifier, subCorruptVerifier, ProbComp.eval_pure, ProbComp.eval_pure,
      PMF.pure_map]
    simp only [Prod.map, id_eq, toSimState, h]

private theorem subCorruptVerifier_isQueryBounded (sid : ℕ)
    (rq : RoutedNetQ 2 (OTInput (List Bool)) OTBackdoor) :
    (s.subCorruptVerifier c κ sid rq).IsQueryBounded 2 := by
  have hmask (δ : Bool) (main : List Bool) :
      (s.deliverMask c κ sid δ main).IsQueryBounded 1 := by
    rw [deliverMask]
    split
    · exact .pure _ 1
    · exact uniformBits_isQueryBounded κ
  rcases rq with _ | (_ | _ | _) <;> dsimp only [subCorruptVerifier]
  · split <;> exact .pure _ 2
  · exact .pure _ 2
  · split
    · split
      · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
          ((sampleGF2Affine_isQueryBounded _ _).bind (m := 1) fun _ => (hmask _ _).bind_pure)
      · exact .pure _ 2
    · exact .pure _ 2
  · exact .pure _ 2

end CorruptVerifier

end HCom

open HCom

/-! ### Call budget -/

/-- Every activation of `hComSim0Word cap` makes at most `4 * κ + 3` calls, the bound of
`hComSim0_polyBounded` for `hComSim0 cap`. -/
theorem hComSim0Word_polyBounded (cap : ℕ → ℕ) :
    (hComSim0Word cap).PolyBounded (4 * Polynomial.X + 3) := fun κ C => by
  refine ⟨OracleComp.IsCostBounded.pure _ _, fun q (s : HComSimWordState) => ?_⟩
  rcases q with p | (nq | ⟨sid, rq⟩)
  · exact OracleComp.IsCostBounded.pure _ _
  · have h := (OracleComp.isCostBounded_map_iff _ _ _).mp
      ((hComSim0_polyBounded cap κ C).2 (.inr (.outer nq)) (s.toSimState (cap κ) κ))
    rw [netHandle_refines] at h
    exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
      ((OracleComp.isCostBounded_map_iff _ _ _).mp h)
  · dsimp only [hComSim0Word, StateT.run]
    split
    · refine ((OracleComp.isCostBounded_map_iff _ _ _).mpr (Machine.isQueryBounded_sample
        (subCorruptVerifier_isQueryBounded (cap κ) κ s sid rq))).mono ?_
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat]
      omega
    · exact OracleComp.IsCostBounded.pure _ _

/-! ### Execution equivalence -/

private theorem toSimState_init (c κ : ℕ) :
    ({} : HComSimWordState).toSimState c κ = ({} : HComSimState c κ) := by
  have hK : (Finset.univ.filter fun j : Fin (4 * κ) => ([] : List Bool).getD j.val false = true) =
      ∅ := by simp
  dsimp only [HComSimWordState.toSimState]
  rw [hK]
  rfl

private theorem runWith_lift_refines {σ A B : Type} {c κ : ℕ}
    (oracle : (q : RoutedNetQ 2 HComInput HComBackdoor) → σ → PMF (HComIdealNetSpec q × σ))
    (f : A → B) {pW : ProbOracleComp HComIdealNetSpec (A × HComSimWordState)}
    {pA : ProbOracleComp HComIdealNetSpec (A × HComSimState c κ)}
    (h : ∀ sF, ProbOracleComp.runWith oracle pA sF = (ProbOracleComp.runWith oracle pW sF).map
      (Prod.map (Prod.map _root_.id (HComSimWordState.toSimState c κ)) _root_.id)) (sF : σ) :
    (ProbOracleComp.runWith oracle ((fun p => (f p.1, p.2)) <$> pW) sF).map
        (Prod.map (Prod.map _root_.id (HComSimWordState.toSimState c κ)) _root_.id) =
      ProbOracleComp.runWith oracle ((fun p => (f p.1, p.2)) <$> pA) sF := by
  rw [ProbOracleComp.runWith_map, ProbOracleComp.runWith_map, h, PMF.map_comp, PMF.map_comp]
  rfl

private theorem runWith_hComSim0Word_handle {σ : Type} (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (oracle : (q : RoutedNetQ 2 HComInput HComBackdoor) → σ → PMF (HComIdealNetSpec q × σ))
    (q : RoutedNetQ 2 HComInput HComCompNetQ) (s : HComSimWordState) (sF : σ) :
    (ProbOracleComp.runWith oracle (((hComSim0Word cap κ C).handle q).run s) sF).map
        (Prod.map (Prod.map _root_.id (HComSimWordState.toSimState (cap κ) κ)) _root_.id) =
      ProbOracleComp.runWith oracle
        (((hComSim0 cap κ C).handle q).run (s.toSimState (cap κ) κ)) sF := by
  rcases q with p | (nq | ⟨sid, rq⟩)
  · refine (congrArg _ (ProbOracleComp.runWith_pure _ _ _)).trans ?_
    exact (PMF.pure_map _ _).trans (ProbOracleComp.runWith_pure _ _ _).symm
  · refine (runWith_lift_refines oracle
      (fun r => (.inr (.inl r) : RoutedNetR HComOutput HComCompNetR)) ?_ sF :)
    exact fun sF => by rw [netHandle_refines, ProbOracleComp.runWith_map]
  · by_cases hC : ((0 : Fin 2) ∉ C && (1 : Fin 2) ∈ C) = true
    · refine (congrArg (fun p => PMF.map _ (ProbOracleComp.runWith oracle p sF))
        (ite_eq_left hC)).trans (Eq.trans ?_
          (congrArg (ProbOracleComp.runWith oracle · sF) (ite_eq_left hC)).symm)
      refine (runWith_lift_refines oracle
        (fun r => (.inr (.inr r) : RoutedNetR HComOutput HComCompNetR)) ?_ sF :)
      intro sF
      rw [ProbOracleComp.runWith_sample, ProbOracleComp.runWith_sample, subCorruptVerifier_refines,
        PMF.map_comp, PMF.map_comp]
      rfl
    · refine (congrArg (fun p => PMF.map _ (ProbOracleComp.runWith oracle p sF))
        (ite_eq_right hC)).trans (Eq.trans ?_
          (congrArg (ProbOracleComp.runWith oracle · sF) (ite_eq_right hC)).symm)
      refine (congrArg _ (ProbOracleComp.runWith_pure _ _ _)).trans
        ((PMF.pure_map _ _).trans (Eq.trans ?_ (ProbOracleComp.runWith_pure _ _ _).symm))
      have h := SimOTTables.stepRouted_toSub (cap κ + κ) s.sub C sid rq
      simp only [Prod.map, id_eq, Prod.mk.injEq] at h
      refine congrArg PMF.pure ?_
      simp only [Prod.map, id_eq, HComSimWordState.toSimState, h]

/-- Exact UC execution equivalence between the computable word-state simulator `hComSim0Word cap`
and `hComSim0 cap` against `fHCom 0 cap`, for every static corruption set `C`, environment `Z`,
security parameter `κ`, and auxiliary input `z`. -/
theorem eval_exec_hComSim0Word_eq (cap : ℕ → ℕ) (C : Finset (Fin 2))
    (Z : Environment 2 HComInput HComOutput
      (RoutedNetQ 2 HComInput HComCompNetQ) (RoutedNetR HComOutput HComCompNetR))
    (κ : ℕ) (z : List Bool) :
    (exec (fHCom 0 cap).toProtocol (hComSim0Word cap) C Z κ z).eval =
      (exec (fHCom 0 cap).toProtocol (hComSim0 cap) C Z κ z).eval := by
  refine eval_exec_eq_of_adversary_represent (fHCom 0 cap) (hComSim0Word cap) (hComSim0 cap) C Z κ z
    (HComSimWordState.toSimState (cap κ) κ) ?_ fun q s sF => ?_
  · change (ProbComp.eval (pure ({} : HComSimWordState))).map _ =
      ProbComp.eval (pure ({} : HComSimState (cap κ) κ))
    rw [ProbComp.eval_pure, ProbComp.eval_pure, PMF.pure_map, toSimState_init]
  · exact runWith_hComSim0Word_handle cap κ C _ q s sF

/-- Exact UC execution equivalence between the word-state pair `(fHComWord 0 cap, hComSim0Word cap)`
and `(fHCom 0 cap, hComSim0 cap)`. -/
theorem eval_exec_fHComWord_hComSim0Word_eq (cap : ℕ → ℕ) (C : Finset (Fin 2))
    (Z : Environment 2 HComInput HComOutput
      (RoutedNetQ 2 HComInput HComCompNetQ) (RoutedNetR HComOutput HComCompNetR))
    (κ : ℕ) (z : List Bool) :
    (exec (fHComWord 0 cap).toProtocol (hComSim0Word cap) C Z κ z).eval =
      (exec (fHCom 0 cap).toProtocol (hComSim0 cap) C Z κ z).eval :=
  (eval_exec_fHComWord_eq 0 cap (hComSim0Word cap) C Z κ z).trans
    (eval_exec_hComSim0Word_eq cap C Z κ z)

end Cslib.Crypto.Protocols.UC

end
