/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
import CslibFrontier.Computability.Machines.ReadMachine.VirtualWord.Native
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.ListSlice
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.StoredLoop
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Unary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Tabulation
import CslibFrontier.Computability.Machines.Turing.MultiTape.HaltsAt
import CslibFrontier.Foundations.Data.List.Blocks
import CslibFrontier.Tactic.Space

/-!
# Streaming range maps in logarithmic space

Tabulate a sequence of variable-length output fragments over an arbitrary input encoding
`encA`. Each callback can read the full input, even when it cannot fit on the work tape.
A `QueryMachine` keeps only the binary loop counter `i`, the binary bound `count a`, the framed
prefix `delimit (encNat i)` and the simulated configuration of the callback machine. It answers
reads past the prefix directly from the read-only input tape holding `encA a`.

The unary-index version accepts arbitrary input encodings.

## Main results

* `Turing.MultiTapeTM.computableInLogSpace_flatMapRangeBits` concatenates bit words over
  a polynomially bounded range with a binary index.
* `Turing.MultiTapeTM.ComputableInLogSpace.flatMapBits_range` takes a unary count and index.
* `Turing.MultiTapeTM.ComputableInLogSpace.forall_lt` checks a unary-bounded quantifier.
* `Turing.MultiTapeTM.ComputableInLogSpace.flatMap_range_of_logSpace` concatenates a computed
  list per unary index. Each list can depend on the full input and may be empty.
* `Turing.MultiTapeTM.ComputableInLogSpace.map_range` writes one result per unary index.
* `Turing.MultiTapeTM.ComputableInLogSpace.mapWithInput` maps a computed list with access to the
  original input.
* `Turing.MultiTapeTM.ComputableInLogSpace.listDropWithInput` drops a unary prefix of a list.
* `Turing.MultiTapeTM.computableInLogSpace_mapRangeBool`: tabulates a logspace Boolean callback
  `f : ℕ × α → Bool` (with binary index `encNat`) over `List.range (count a)` for any
  polynomially bounded, logspace-computable binary count.
* `Turing.MultiTapeTM.ComputableInLogSpace.mapToBits_range`: unary-index counterpart tabulating
  `f : α × ℕ → Bool` (on `encProd encA encUnary`) over `List.range (count a)` for any
  logspace-computable unary count.
-/

public section

namespace Turing.MultiTapeTM

open ComputableInSpaceWithOutput

private structure StreamRangeState where
  idx : ℕ
  bound : ℕ
  pre : List Bool
  cfg : Universal.SCfg

private enc_structure encStreamRangeState : StreamRangeState where
  idx : encNat, bound : encNat, pre : encBits, cfg : Universal.eCfg

private def srVpos (s : StreamRangeState) : ℕ := s.cfg.inputPos - 1

private def srQuery (s : StreamRangeState) : ℕ := srVpos s - s.pre.length

private def srSymbol (s : StreamRangeState) (b : Option Bool) : Option Bool :=
  if srVpos s < s.pre.length then some (s.pre.getD (srVpos s) false) else b

private def srMachine (d : Universal.Desc) : QueryMachine StreamRangeState where
  init := ⟨0, 0, delimit [], Universal.init d⟩
  query := srQuery
  next p :=
    if p.fst.cfg.state.isNone then
      ⟨p.fst.idx + 1, p.fst.bound, delimit (encNat (p.fst.idx + 1)), Universal.init d⟩
    else
      ⟨p.fst.idx, p.fst.bound, p.fst.pre,
        (VirtualWord.Native.machine d).next (p.fst.cfg, srSymbol p.fst p.snd)⟩
  emit p :=
    if p.fst.cfg.state.isNone then []
    else (VirtualWord.Native.machine d).emit (p.fst.cfg, srSymbol p.fst p.snd)
  halted s := decide (s.bound ≤ s.idx)
  finish _ := []

private def srStageState (d : Universal.Desc) (w : List Bool) (bound i t : ℕ) :
    StreamRangeState :=
  ⟨i, bound, delimit (encNat i), (VirtualWord.Native.machine d).run (delimit (encNat i) ++ w) t⟩

private theorem srMachine_halted_false (d : Universal.Desc) (w : List Bool) {bound i : ℕ}
    (hi : i < bound) (t : ℕ) :
    (srMachine d).halted (srStageState d w bound i t) ≠ true := by
  simp [srMachine, srStageState, hi]

private theorem srSymbol_read (w : List Bool) (s : StreamRangeState) :
    srSymbol s (w[srQuery s]?) = (s.pre ++ w)[srVpos s]? := by
  unfold srSymbol srQuery
  split_ifs with h
  · rw [List.getElem?_append_left h, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
    rfl
  · rw [List.getElem?_append_right (Nat.le_of_not_gt h)]

attribute [local fun_prop] Universal.eCfg_inputPos_budget Universal.eCfg_state_budget

private theorem sr_parts_inSpace (d : Universal.Desc) :
    ComputableInSpaceWithOutput (srMachine d).query encStreamRangeState encNat
      (fun s => (encStreamRangeState s).length) ∧
    ComputableInSpaceWithOutput (srMachine d).next (QueryMachine.encStateRead encStreamRangeState)
      encStreamRangeState (fun p => (QueryMachine.encStateRead encStreamRangeState p).length) ∧
    ComputableInSpaceWithOutput (srMachine d).emit
      (QueryMachine.encStateRead encStreamRangeState) encBits
      (fun p => (QueryMachine.encStateRead encStreamRangeState p).length) ∧
    ComputableInSpaceWithOutput (srMachine d).halted encStreamRangeState encBool
      (fun s => (encStreamRangeState s).length) ∧
    ComputableInSpaceWithOutput (srMachine d).finish encStreamRangeState encBits
      (fun s => (encStreamRangeState s).length) := by
  obtain ⟨-, hn, he, -, -⟩ := VirtualWord.Native.components_inSpace d
  have hsym :
    ComputableInSpaceWithOutput (fun p : StreamRangeState × Option Bool => srSymbol p.fst p.snd)
      (QueryMachine.encStateRead encStreamRangeState) (encOption encBool)
      (fun p => (QueryMachine.encStateRead encStreamRangeState p).length) := by
    space [srSymbol, srVpos]
  have hdel : ComputableInSpaceWithOutput
      (fun p : StreamRangeState × Option Bool => delimit (encNat (p.fst.idx + 1)))
      (QueryMachine.encStateRead encStreamRangeState) encBits
      (fun p => (QueryMachine.encStateRead encStreamRangeState p).length) :=
    budget_comp_linear (f := fun p : StreamRangeState × Option Bool => p.fst.idx + 1)
      (ComputableInSpaceWithOutput.delimit encNat) (by space)
  exact ⟨by space [srMachine, srQuery, srVpos], by space [srMachine], by space [srMachine],
    by space [srMachine], budget_const []⟩

private theorem srMachine_runFrom_inner (d : Universal.Desc) (w : List Bool) {bound i T : ℕ}
    (hi : i < bound)
    (hrun : ∀ t < T,
      ((VirtualWord.Native.machine d).run (delimit (encNat i) ++ w) t).state.isNone = false) :
    ∀ t ≤ T, (srMachine d).runFrom w (srStageState d w bound i 0) t =
      srStageState d w bound i t := by
  intro t ht
  induction t with
  | zero => rfl
  | succ t ih =>
    have hnr : ((VirtualWord.Native.machine d).run
        (delimit (encNat i) ++ w) t).state.isNone ≠ true :=
      Bool.eq_false_iff.mp (hrun t (by omega))
    rw [QueryMachine.runFrom_succ, ih (by omega), QueryMachine.step,
      ite_eq_right (srMachine_halted_false d w hi t)]
    change (srMachine d).next
      (srStageState d w bound i t, w[srQuery (srStageState d w bound i t)]?) = _
    dsimp only [srMachine, srStageState]
    rw [ite_eq_right hnr, srSymbol_read, QueryMachine.run_succ, QueryMachine.step]
    exact congrArg (StreamRangeState.mk i bound (delimit (encNat i)))
      (ite_eq_right (show (VirtualWord.Native.machine d).halted _ ≠ true from hnr)).symm

private theorem srMachine_run_spec (d : Universal.Desc) (w : List Bool) (bound : ℕ) (τ : ℕ → ℕ)
    (hrun_f : ∀ i t, t < τ i →
      ((VirtualWord.Native.machine d).run (delimit (encNat i) ++ w) t).state.isNone = false)
    (hhalt_f : ∀ i,
      ((VirtualWord.Native.machine d).run (delimit (encNat i) ++ w) (τ i)).state.isNone = true) :
    let prefixTime (m : ℕ) : ℕ := ∑ i ∈ Finset.range m, (τ i + 1)
    (∀ m ≤ bound, (srMachine d).runFrom w (srStageState d w bound 0 0) (prefixTime m) =
      srStageState d w bound m 0) ∧
    (∀ u < prefixTime bound, ∃ i < bound, ∃ t ≤ τ i, u = prefixTime i + t) ∧
    (∀ i < bound, ∀ t ≤ τ i,
      (srMachine d).runFrom w (srStageState d w bound 0 0) (prefixTime i + t) =
        srStageState d w bound i t) := by
  intro prefixTime
  have hprefix : ∀ m ≤ bound,
      (srMachine d).runFrom w (srStageState d w bound 0 0) (prefixTime m) =
        srStageState d w bound m 0 := by
    intro m hm
    induction m with
    | zero => rfl
    | succ m ih =>
      have hm_lt : m < bound := by omega
      dsimp only [prefixTime] at ih ⊢
      rw [Finset.sum_range_succ, QueryMachine.runFrom_add, ih hm_lt.le, QueryMachine.runFrom_succ,
        srMachine_runFrom_inner d w hm_lt (hrun_f m) (τ m) le_rfl, QueryMachine.step,
        ite_eq_right (srMachine_halted_false d w hm_lt (τ m))]
      dsimp only [srMachine, srStageState]
      rw [ite_eq_left (hhalt_f m)]
      rfl
  have hdecomp : ∀ m u, u < prefixTime m → ∃ i < m, ∃ t ≤ τ i, u = prefixTime i + t := by
    intro m
    induction m with
    | zero =>
      intro _ h
      simp [prefixTime] at h
    | succ m ih =>
      intro u hlt
      have hpt : prefixTime (m + 1) = prefixTime m + (τ m + 1) := Finset.sum_range_succ _ m
      by_cases hlow : u < prefixTime m
      · obtain ⟨i, hi, t, ht, heq⟩ := ih u hlow
        exact ⟨i, by omega, t, ht, heq⟩
      · exact ⟨m, Nat.lt_succ_self m, u - prefixTime m, by omega, by omega⟩
  exact ⟨hprefix, hdecomp bound, fun i hi t ht => by
    rw [QueryMachine.runFrom_add, hprefix i hi.le,
      srMachine_runFrom_inner d w hi (hrun_f i) t ht]⟩

private theorem srMachine_output_eq (d : Universal.Desc) (w : List Bool) (bound : ℕ)
    (f : ℕ → List Bool) (τ : ℕ → ℕ)
    (hrun_f : ∀ i t, t < τ i →
      ((VirtualWord.Native.machine d).run (delimit (encNat i) ++ w) t).state.isNone = false)
    (hhalt_f : ∀ i,
      ((VirtualWord.Native.machine d).run (delimit (encNat i) ++ w) (τ i)).state.isNone = true)
    (hout_f : ∀ i,
      (VirtualWord.Native.machine d).output (delimit (encNat i) ++ w) (τ i) = f i)
    (hrun_any : ∀ i < bound, ∀ t ≤ τ i,
      (srMachine d).runFrom w (srStageState d w bound 0 0)
        ((∑ j ∈ Finset.range i, (τ j + 1)) + t) = srStageState d w bound i t) :
    (srMachine d).outputFrom w (srStageState d w bound 0 0)
      (∑ j ∈ Finset.range bound, (τ j + 1)) = (List.range bound).flatMap f := by
  let M := srMachine d
  let s₀ := srStageState d w bound 0 0
  let pT (m : ℕ) : ℕ := ∑ j ∈ Finset.range m, (τ j + 1)
  suffices ∀ m ≤ bound, M.outputFrom w s₀ (pT m) = (List.range m).flatMap f from this bound le_rfl
  intro m hm
  induction m with
  | zero => simp [QueryMachine.outputFrom, QueryMachine.output, pT, M, srMachine]
  | succ m ih =>
    have hm_lt : m < bound := by omega
    have hsplit : M.outputFrom w s₀ (pT (m + 1)) = M.outputFrom w s₀ (pT m) ++
        ((List.range (τ m + 1)).map fun t =>
          let s := M.runFrom w s₀ (pT m + t)
          if M.halted s then [] else M.emit (s, M.read w s)).flatten := by
      simp only [QueryMachine.outputFrom, QueryMachine.output, M, srMachine, List.append_nil,
        pT, Finset.sum_range_succ, List.range_add, List.map_append, List.flatten_append,
        List.map_map]
      rfl
    rw [hsplit, ih hm_lt.le, List.range_succ, List.map_append, List.flatten_append,
      List.map_singleton, List.flatten_singleton, List.range_succ, List.flatMap_append,
      List.flatMap_singleton]
    have hlast : (let s := M.runFrom w s₀ (pT m + τ m);
        if M.halted s then [] else M.emit (s, M.read w s)) = [] := by
      dsimp only [M, s₀, pT]
      rw [hrun_any m hm_lt (τ m) le_rfl, ite_eq_right (srMachine_halted_false d w hm_lt (τ m))]
      dsimp only [srMachine, srStageState]
      exact ite_eq_left (hhalt_f m)
    have hpre : ((List.range (τ m)).map fun t =>
        let s := M.runFrom w s₀ (pT m + t)
        if M.halted s then [] else M.emit (s, M.read w s)).flatten =
        (VirtualWord.Native.machine d).output (delimit (encNat m) ++ w) (τ m) := by
      rw [QueryMachine.output]
      change _ = _ ++ []
      rw [List.append_nil]
      congr 1
      refine List.map_congr_left fun t ht => ?_
      have ht_lt : t < τ m := List.mem_range.mp ht
      have hnr := Bool.eq_false_iff.mp (hrun_f m t ht_lt)
      dsimp only [M, s₀, pT]
      rw [hrun_any m hm_lt t ht_lt.le, ite_eq_right (srMachine_halted_false d w hm_lt t),
        ite_eq_right (show (VirtualWord.Native.machine d).halted _ ≠ true from hnr)]
      dsimp only [srMachine, srStageState]
      rw [ite_eq_right hnr]
      exact congrArg (fun b => (VirtualWord.Native.machine d).emit (_, b))
        (srSymbol_read w (srStageState d w bound m t))
    rw [hlast, List.append_nil, hpre, hout_f m]

private theorem srMachine_cfg_length_le {α : Type} {encA : α ↪ List Bool}
    {k : ℕ} {Q : Type} [Fintype Q] (eS : Q ↪ ℕ) (tm : MultiTapeTM k Bool Q)
    (cf K : ℕ)
    (hsp : ∀ a i, tm.RunsInSpace (delimit (encNat i) ++ encA a)
      (cf * (Nat.log2 (delimit (encNat i) ++ encA a).length + 1))) :
    ∃ C_nat : ℕ, ∀ (a : α) (i t : ℕ),
      (encNat i).length ≤ K * (Nat.log2 (encA a).length + 1) →
      (Universal.eCfg ((VirtualWord.Native.machine (Universal.desc eS Universal.eBit tm)).run
        (delimit (encNat i) ++ encA a) t)).length ≤
        C_nat * (cf * (2 * K + 4) + 2 * K + 4) * (Nat.log2 (encA a).length + 1) := by
  obtain ⟨C_nat, hC_nat⟩ := VirtualWord.Native.budget_le eS tm
  refine ⟨C_nat, fun a i t hli => ?_⟩
  let v := delimit (encNat i) ++ encA a
  have hL1 : 1 ≤ Nat.log2 (encA a).length + 1 := Nat.le_add_left _ _
  have hcfg_sp := VirtualWord.Native.length_native_run_le_of_space eS tm v t
    (cf * (Nat.log2 v.length + 1)) (hsp a i)
  have hbud := hC_nat v.length (cf * (Nat.log2 v.length + 1))
  have hlog_v : Nat.log2 v.length ≤ 2 * (encNat i).length + Nat.log2 (encA a).length + 2 := by
    simpa only [v, encProd_apply] using log2_length_encProd_le encNat encA (i, a)
  have hinner : cf * (Nat.log2 v.length + 1) + Nat.log2 v.length + 1 ≤
      (cf * (2 * K + 4) + 2 * K + 4) * (Nat.log2 (encA a).length + 1) := by
    have hlv : Nat.log2 v.length + 1 ≤ (2 * K + 4) * (Nat.log2 (encA a).length + 1) := by
      nlinarith
    have hcf := Nat.mul_le_mul_left cf hlv
    nlinarith
  exact (hcfg_sp.trans hbud).trans (by
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left C_nat hinner)

private theorem srStageState_length_le (d : Universal.Desc) (w : List Bool)
    {bound i t K B : ℕ}
    (hli : (encNat i).length ≤ K * (Nat.log2 w.length + 1))
    (hlb : (encNat bound).length ≤ K * (Nat.log2 w.length + 1))
    (hcfg : (Universal.eCfg ((VirtualWord.Native.machine d).run
      (delimit (encNat i) ++ w) t)).length ≤ B * (Nat.log2 w.length + 1)) :
    (encStreamRangeState (srStageState d w bound i t)).length ≤
      (10 * K + B + 6) * (Nat.log2 w.length + 1) := by
  have hL1 : 1 ≤ Nat.log2 w.length + 1 := Nat.le_add_left _ _
  simp only [srStageState, encStreamRangeState_apply, encStreamRangeStateFields, length_encProd,
    encBits_apply, length_delimit]
  nlinarith

/-- Concatenate the bit words produced by a logspace callback on the binary index and
the original input. The logspace binary count must be polynomial in the input length. -/
theorem computableInLogSpace_flatMapRangeBits {α : Type} {encA : α ↪ List Bool}
    {count : α → ℕ} {f : ℕ × α → List Bool}
    (hcount : ComputableInLogSpace count encA encNat)
    (hpoly : PolyBounded (fun a => (encA a).length) count)
    (hf : ComputableInLogSpace f (encProd encNat encA) encBits) :
    ComputableInLogSpace (fun a => (List.range (count a)).flatMap fun i => f (i, a))
      encA encBits := by
  classical
  obtain ⟨Ac, Dc, hAc⟩ := hpoly.exists_le
  obtain ⟨tf, cf, k, Q, _, tm, htm⟩ := hf
  let : Fintype Q := Fintype.ofFinite Q
  let eS : Q ↪ ℕ := (Fintype.equivFin Q).toEmbedding.trans Fin.valEmbedding
  set d := Universal.desc eS Universal.eBit tm
  choose τ _ hτ using fun (a : α) (i : ℕ) => exists_haltsAt_of_runsInTime (htm (i, a)).2.1
  have hrun_f (a : α) (i t : ℕ) (ht : t < τ a i) :
      ((VirtualWord.Native.machine d).run (delimit (encNat i) ++ encA a) t).state.isNone = false :=
    (VirtualWord.Native.halted_native eS tm _ t).trans
      (Bool.eq_false_iff.mpr (Option.isNone_iff_eq_none.not.mpr ((hτ a i).not_halted ht)))
  have hhalt_f (a : α) (i : ℕ) :
      ((VirtualWord.Native.machine d).run (delimit (encNat i) ++ encA a) (τ a i)).state.isNone =
        true :=
    (VirtualWord.Native.halted_native eS tm _ (τ a i)).trans
      (Option.isNone_iff_eq_none.mpr (hτ a i).halted)
  have hout_f (a : α) (i : ℕ) :
      (VirtualWord.Native.machine d).output (delimit (encNat i) ++ encA a) (τ a i) = f (i, a) :=
    (VirtualWord.Native.output_native eS tm _ _).trans (output_haltsAt (htm (i, a)).1 (hτ a i))
  have hspec (a : α) := srMachine_run_spec d (encA a) (count a) (τ a) (hrun_f a) (hhalt_f a)
  obtain ⟨hq, hnext, hemit, hhlt, hfin⟩ := sr_parts_inSpace d
  set K := Nat.size Ac + 2 * Dc + 1
  have hlen_cnt (a : α) {i : ℕ} (hi : i ≤ count a) :
      (encNat i).length ≤ K * (Nat.log2 (encA a).length + 1) :=
    (length_encNat_mono hi).trans (length_encNat_le_of_le_mul_pow (hAc a))
  have hcount_sp :
    ComputableInSpaceWithOutput count encA encNat (fun a => Nat.log2 (encA a).length + 1) :=
    (hcount.inSpace_of_length_log ⟨K, fun a => hlen_cnt a le_rfl⟩).mono_le
      fun _ => Nat.le_succ _
  have hstart : ComputableInSpaceWithOutput (fun a => srStageState d (encA a) (count a) 0 0)
      encA encStreamRangeState (fun a => Nat.log2 (encA a).length + 1) := by
    change ComputableInSpaceWithOutput (fun a => StreamRangeState.mk 0 (count a) (delimit [])
      (Universal.init d)) encA encStreamRangeState _
    space
  obtain ⟨C_nat, hcfg_nat⟩ := srMachine_cfg_length_le eS tm cf K fun a i => (htm (i, a)).2.2
  refine (srMachine d).computableInSpaceFrom hq hnext hemit hhlt hfin
    (fun a => ∑ i ∈ Finset.range (count a), (τ a i + 1))
    (fun a => Nat.log2 (encA a).length + 1) hstart
    (fun a => by
      rw [(hspec a).1 (count a) le_rfl]
      simp [srMachine, srStageState])
    (fun a => (srMachine_output_eq d (encA a) (count a) (fun i => f (i, a)) (τ a)
      (hrun_f a) (hhalt_f a) (hout_f a) (hspec a).2.2).symm)
    (fun _ => le_rfl)
    ⟨10 * K + C_nat * (cf * (2 * K + 4) + 2 * K + 4) + 6, fun a u hu => ?_⟩
  rcases lt_or_eq_of_le hu with hlt | rfl
  · obtain ⟨i, hi, t, ht, rfl⟩ := (hspec a).2.1 u hlt
    rw [(hspec a).2.2 i hi t ht]
    exact srStageState_length_le d (encA a) (hlen_cnt a hi.le) (hlen_cnt a le_rfl)
      (hcfg_nat a i t (hlen_cnt a hi.le))
  · rw [(hspec a).1 (count a) le_rfl]
    exact srStageState_length_le d (encA a) (hlen_cnt a le_rfl) (hlen_cnt a le_rfl)
      (hcfg_nat a (count a) 0 (hlen_cnt a le_rfl))

/-- Concatenate the bit words produced by a logspace callback on the original input and
each unary index below a logspace unary count. -/
theorem ComputableInLogSpace.flatMapBits_range {α : Type} {encA : α ↪ List Bool}
    {count : α → ℕ} {f : α × ℕ → List Bool}
    (hcount : ComputableInLogSpace count encA encUnary)
    (hf : ComputableInLogSpace f (encProd encA encUnary) encBits) :
    ComputableInLogSpace (fun a => (List.range (count a)).flatMap fun i => f (a, i))
      encA encBits := by
  have hpoly : PolyBounded (fun a => (encA a).length) count := by
    simpa only [encUnary_apply, List.length_replicate] using hcount.polyBounded_length
  let clamp (p : ℕ × α) : ℕ := if (encNat p.1).length ≤ (count p.2).size then p.1 else 0
  have hclampN : ComputableInLogSpace clamp (encProd encNat encA) encNat :=
    ite_decide
      (unaryLe (bitsLength.comp' (fst encNat encA).encoding_comp)
        (hcount.comp' (snd encNat encA)).unarySize)
      (fst encNat encA) (const 0)
  have hclamp_poly : PolyBounded (fun p : ℕ × α => (encProd encNat encA p).length) clamp := by
    obtain ⟨A, D, hA⟩ := hpoly.exists_le
    refine PolyBounded.of_forall_le (2 * A) D fun p => ?_
    dsimp only [clamp]
    split_ifs with hle
    · rw [encNat_apply, Nat.size_eq_bits_len] at hle
      have hlt : p.1 < 2 ^ (count p.2).size := Nat.size_le.mp hle
      have hle_two : p.1 ≤ 2 * count p.2 := by
        cases hs : (count p.2).size with
        | zero =>
          rw [hs] at hlt
          omega
        | succ s =>
          have hge : 2 ^ s ≤ count p.2 := Nat.le_of_not_gt (Nat.size_le.not.mp (by omega))
          rw [hs, Nat.pow_succ'] at hlt
          omega
      have hcnt : count p.2 ≤ A * ((encProd encNat encA p).length + 1) ^ D :=
        (hA p.2).trans (Nat.mul_le_mul_left A (Nat.pow_le_pow_left
          (Nat.succ_le_succ (length_le_encProd_right encNat encA p)) D))
      rw [Nat.mul_assoc]
      exact hle_two.trans (Nat.mul_le_mul_left 2 hcnt)
    · exact Nat.zero_le _
  have hf' := hf.comp' (pair (snd encNat encA) (hclampN.toUnary_of_polyBounded hclamp_poly))
  refine (computableInLogSpace_flatMapRangeBits hcount.unaryToBinary hpoly hf').congr_fun fun a =>
    List.flatMap_congr fun i hi => ?_
  have hle : (encNat i).length ≤ (count a).size := by
    rw [encNat_apply, Nat.size_eq_bits_len]
    exact Nat.size_le_size (List.mem_range.mp hi).le
  simp only [clamp, hle, ↓reduceIte]

/-- **Tabulating a Boolean callback over a polynomial range in logarithmic space** (binary index,
arbitrary input encoding): given a logspace, polynomially bounded count `count` in binary and a
logspace callback `f : ℕ × α → Bool` on `encProd encNat encA`, the bit word
`(List.range (count a)).map fun i => f (i, a)` is computable in logarithmic space. -/
theorem computableInLogSpace_mapRangeBool {α : Type} {encA : α ↪ List Bool}
    {count : α → ℕ} {f : ℕ × α → Bool}
    (hcount : ComputableInLogSpace count encA encNat)
    (hpoly : PolyBounded (fun a => (encA a).length) count)
    (hf : ComputableInLogSpace f (encProd encNat encA) encBool) :
    ComputableInLogSpace (fun a => (List.range (count a)).map fun i => f (i, a)) encA encBits := by
  simpa only [encBool_apply, List.map_eq_flatMap] using
    computableInLogSpace_flatMapRangeBits hcount hpoly hf.encoding_comp

/-- **Tabulating a Boolean callback over a unary-counted range in logarithmic space** (arbitrary
input encoding): given a logspace unary count `count` and a logspace callback `f : α × ℕ → Bool` on
`encProd encA encUnary`, the bit word `(List.range (count a)).map fun i => f (a, i)` is computable
in logarithmic space. -/
theorem ComputableInLogSpace.mapToBits_range {α : Type} {encA : α ↪ List Bool}
    {count : α → ℕ} {f : α × ℕ → Bool}
    (hcount : ComputableInLogSpace count encA encUnary)
    (hf : ComputableInLogSpace f (encProd encA encUnary) encBool) :
    ComputableInLogSpace (fun a => (List.range (count a)).map fun i => f (a, i)) encA encBits := by
  simpa only [encBool_apply, List.map_eq_flatMap] using
    hcount.flatMapBits_range hf.encoding_comp

/-- Decide a bounded universal quantifier by checking one bit per index.
Both the bound and the index are in unary. -/
theorem ComputableInLogSpace.forall_lt {α : Type} {e : α ↪ List Bool}
    {r : α → ℕ} {P : α → ℕ → Prop} [∀ a i, Decidable (P a i)]
    [∀ a, Decidable (∀ i < r a, P a i)]
    (hr : ComputableInLogSpace r e encUnary)
    (h : ComputableInLogSpace (fun z => decide (P z.1 z.2)) (encProd e encUnary) encBool) :
    ComputableInLogSpace (fun a => decide (∀ i < r a, P a i)) e encBool :=
  ((bitsAll _root_.id).comp' (hr.mapToBits_range h)).congr_fun fun a => by
    rw [Bool.eq_iff_iff]
    simp [List.all_eq_true]

/-- Concatenate a logspace-computable list for each index below a logspace unary count.
Each callback reads the original input and its unary index. The framed element encoding
allows the machine to emit the lists consecutively without storing intermediate results. -/
theorem ComputableInLogSpace.flatMap_range_of_logSpace {α β : Type}
    {encA : α ↪ List Bool} {enc : β ↪ List Bool} {count : α → ℕ} {f : α × ℕ → List β}
    (hcount : ComputableInLogSpace count encA encUnary)
    (hf : ComputableInLogSpace f (encProd encA encUnary) (encList enc)) :
    ComputableInLogSpace (fun a => (List.range (count a)).flatMap fun i => f (a, i))
      encA (encList enc) := by
  refine (hcount.flatMapBits_range hf.encoding_comp).congr fun a => ?_
  exact List.flatMap_assoc (l := List.range (count a)) (f := fun i => f (a, i))
    (g := Cslib.Encoding.delimit ∘ enc)

/-- Tabulate one result per unary index. The callback can read the entire input,
with no restriction on how that input is encoded. -/
theorem ComputableInLogSpace.map_range {α β : Type} {e : α ↪ List Bool} {enc : β ↪ List Bool}
    {r : α → ℕ} {f : α × ℕ → β}
    (hr : ComputableInLogSpace r e encUnary)
    (hf : ComputableInLogSpace f (encProd e encUnary) enc) :
    ComputableInLogSpace (fun a => (List.range (r a)).map fun i => f (a, i)) e (encList enc) := by
  simpa only [List.map_eq_flatMap] using
    hr.flatMap_range_of_logSpace (ComputableInLogSpace.listSingleton.comp' hf)

namespace ComputableInLogSpace

variable {α β γ : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool} {encC : γ ↪ List Bool}
  {xs : α → List β} {n : α → ℕ}

/-- Apply a callback to each element of a computed list, retaining access to the input.
Each step recomputes one element by its index. -/
@[fun_prop]
theorem mapWithInput {f : α → β → γ}
    (hx : ComputableInLogSpace xs encA (encList encB))
    (hf : ComputableInLogSpace (fun p : α × β => f p.1 p.2) (encProd encA encB) encC) :
    ComputableInLogSpace (fun a => (xs a).map (f a)) encA (encList encC) := by
  rcases isEmpty_or_nonempty β with h | h
  · exact (const []).congr_fun fun a => by simp [show xs a = [] from Subsingleton.elim _ _]
  obtain ⟨d⟩ := h
  have ha := fst encA encUnary
  have hb := (optionGetD d).comp' ((hx.comp' ha).getElem?' (snd encA encUnary))
  refine ((listLength.comp' hx).map_range (hf.comp' (ha.pair hb))).congr_fun fun a => ?_
  simpa only [List.map_map, Function.comp_def, List.getD_eq_getElem?_getD] using
    congrArg (List.map (f a)) (List.map_getD_range (xs a) d).symm

/-- Drop a unary-counted prefix of a framed list, recomputing the remaining elements. -/
@[fun_prop]
theorem listDropWithInput (hx : ComputableInLogSpace xs encA (encList encB))
    (hn : ComputableInLogSpace n encA encUnary) :
    ComputableInLogSpace (fun a => (xs a).drop (n a)) encA (encList encB) := by
  rcases isEmpty_or_nonempty β with h | h
  · exact (const []).congr_fun fun _ => Subsingleton.elim _ _
  obtain ⟨d⟩ := h
  have ha := fst encA encUnary
  have hi := (hn.comp' ha).unaryAdd (snd encA encUnary)
  have elem := (optionGetD d).comp' ((hx.comp' ha).getElem?' hi)
  refine (((listLength.comp' hx).unarySub hn).map_range elem).congr_fun fun a => ?_
  simpa only [List.length_drop, List.getD_eq_getElem?_getD, List.getElem?_drop] using
    (List.map_getD_range ((xs a).drop (n a)) d).symm

end ComputableInLogSpace

end Turing.MultiTapeTM
