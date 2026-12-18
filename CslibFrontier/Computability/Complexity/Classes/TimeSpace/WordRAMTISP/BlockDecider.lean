/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.TimeSpace.WordRAMTISP.Defs
public import CslibFrontier.Computability.Complexity.Classes.TimeSpace.WordRAMTISP.BlockLang
public import Mathlib.Data.Nat.NthRoot.Defs
import CslibFrontier.Computability.Complexity.Classes.TimeSpace.WordRAMTISP.Embedding
import CslibFrontier.Computability.Complexity.Classes.TimeSpace.WordRAMTISP.BlockQueryComp
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.StreamFoldFinal
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Complexity Upper Bound for `(RAMBlockLang p A_pow B_pow K_w)ᶜ` in `RAMTISP`

Combines the quasilinear static guard (`ramBlockStaticGuard_inO`), guarded initial write-table
construction (`ramBlockInitTable_guarded_inO`), uniform trajectory encoding bounds
(`ramBlockDecider_traj_bounds`), and counted multi-tape Turing-machine iteration
(`ramBlockDecider_iter_inO`) to prove that `ramBlockDecider` decides `RAMBlockLang` in time
`O((N + 1) * (N.size + 1) ^ D * (⌊(N + 1) ^ (B_pow / A_pow)⌋ + 1))` and space
`O((N + 1) * (N.size + 1) ^ D)`, and transfers the complement into `RAMTISP .additive` via
`TISP_subset_RAMTISP_additive` and `compl_mem_RAMTISP`.

## Main results

* `Cslib.WordRAM.ramBlockLang_compl_mem_RAMTISP`: for every additive word-RAM program `p` and
  `0 < A_pow`, `(RAMBlockLang p A_pow B_pow K_w)ᶜ` lies in `RAMTISP .additive` with time
  `(N + 1) * (N.size + 1) ^ D * (Nat.nthRoot A_pow ((N + 1) ^ B_pow) + 1)` and space
  `(N + 1) * (N.size + 1) ^ D`.

## Implementation notes

* All internal simulation and query-complexity modules (`BlockStep`, `BlockSim`, `BlockQueryComp`)
  are imported privately so `WordRAMTISP.Basic` only exposes `ramBlockLang_compl_mem_RAMTISP` and
  the public language definitions.
* `InitTableGatherBounds` and `BlockTrajBounds` bundle the intermediate list-length and encoding
  bounds as named `Prop`-valued structures, avoiding `let`-bindings in theorem statements and
  nested `.2.2` projections.
-/

public section

namespace Cslib.WordRAM

open _root_.Turing _root_.Turing.MultiTapeTM Cslib.Complexity
open _root_.Turing.MultiTapeTM.ComputableInOWithOutput (weaken_same)

private abbrev TMCompO {γ β : Type*} (f : γ → β) (encA : γ ↪ List Bool) (encB : β ↪ List Bool)
    (T S : γ → ℕ) : Prop := MultiTapeTM.ComputableInOWithOutput f encA encB T S

/-! ### 1. Guarded initial write-table construction in `QComp` -/

section InitTableComplexity

/-- Named length and element-encoding bounds on the two gathers feeding `ramBlockInitTable`. -/
private structure InitTableGatherBounds {r : ℕ} (K_w : ℕ) (q : RAMBlockQuery r) : Prop where
  base_length :
    (gatherByIndex q.w 0 (q.inputTotalLen :: q.inputPrefix)
      (q.endSnap.writes.map RAMWriteEntry.addr)).length = q.endSnap.writes.length
  start_length :
    (gatherByKey q.w (none : Option ℕ)
      (q.startSnap.writes.map fun e => (e.addr, some e.val))
      (q.endSnap.writes.map RAMWriteEntry.addr)).length = q.endSnap.writes.length
  base_listMax :
    listMax (fun v => (encNat v).length)
      (gatherByIndex q.w 0 (q.inputTotalLen :: q.inputPrefix)
        (q.endSnap.writes.map RAMWriteEntry.addr)) ≤ K_w * QS q
  start_listMax :
    listMax (fun o => (encOption encNat o).length)
      (gatherByKey q.w (none : Option ℕ)
        (q.startSnap.writes.map fun e => (e.addr, some e.val))
        (q.endSnap.writes.map RAMWriteEntry.addr)) ≤ (K_w + 1) * QS q
  endAddrs_listMax :
    listMax (fun a => (encNat a).length)
      (q.endSnap.writes.map RAMWriteEntry.addr) ≤ K_w * QS q

private theorem ramBlock_endAddrs_inO {r : ℕ} (A_pow B_pow K_w : ℕ) (hA : 0 < A_pow) :
    ∃ D : ℕ,
      QComp (ramBlockStaticGuard (r := r) A_pow B_pow K_w) encBool D ∧
      QComp (fun q : RAMBlockQuery r =>
        if ramBlockStaticGuard A_pow B_pow K_w q then
          q.endSnap.writes.map RAMWriteEntry.addr else []) (encList encNat) D := by
  obtain ⟨Dg, hg⟩ := ramBlockStaticGuard_inO (r := r) A_pow B_pow K_w hA
  obtain ⟨Dm, hDm, hendAddrs⟩ := qcomp_streamMap_writes (K_w := K_w) hg (qlin_endWrites r)
    q_endWrites_enc_le (f := RAMWriteEntry.addr)
    ((encRAMWriteEntry_addr_polyTime MultiTapeTM.ComputableInPolyTime.id').of_enc_eq fun _ => rfl)
    fun q h =>
      let hok := (ramBlockStaticGuard_iff q).mp h
      listMax_encRAMWriteEntry_le hok.w_le hok.end_wf.addr_fit hok.end_wf.val_fit
  exact ⟨Dm, qcomp_lift hDm hg, hendAddrs⟩

private theorem ramBlockInitTable_gathers_inO {r : ℕ} (A_pow B_pow K_w : ℕ) (hA : 0 < A_pow) :
    ∃ D : ℕ, QComp (fun q : RAMBlockQuery r =>
        if ramBlockStaticGuard A_pow B_pow K_w q then
          (gatherByIndex q.w 0 (q.inputTotalLen :: q.inputPrefix)
            (q.endSnap.writes.map RAMWriteEntry.addr),
           gatherByKey q.w (none : Option ℕ)
            (q.startSnap.writes.map fun e => (e.addr, some e.val))
            (q.endSnap.writes.map RAMWriteEntry.addr))
        else ([], []))
      (encProd (encList encNat) (encList (encOption encNat))) D := by
  obtain ⟨Dm1, hg, hendAddrs⟩ := ramBlock_endAddrs_inO (r := r) A_pow B_pow K_w hA
  obtain ⟨Dm2, hDm2, hstPairs⟩ := qcomp_streamMap_writes (K_w := K_w) hg (qlin_startWrites r)
    q_startWrites_enc_le (f := fun e => (e.addr, some e.val))
    (((encRAMWriteEntry_addr_polyTime MultiTapeTM.ComputableInPolyTime.id').prod
      ((MultiTapeTM.ComputableInPolyTime.optionSome encNat).comp
        (encRAMWriteEntry_val_polyTime MultiTapeTM.ComputableInPolyTime.id'))).of_enc_eq
      fun _ => rfl) fun q h =>
      let hok := (ramBlockStaticGuard_iff q).mp h
      listMax_encRAMWriteEntry_le hok.w_le hok.start_wf.addr_fit hok.start_wf.val_fit
  have hg_m := qcomp_lift (D := Dm2) hDm2 hg
  have hend_m := qcomp_lift (D := Dm2) hDm2 hendAddrs
  have hend_bd : ∀ q : RAMBlockQuery r, ramBlockStaticGuard A_pow B_pow K_w q = true →
      ∀ a ∈ q.endSnap.writes.map RAMWriteEntry.addr, (encNat a).length ≤ (K_w + 2) * QS q := by
    intro q h a ha
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
    have hok := (ramBlockStaticGuard_iff q).mp h
    exact (length_encNat_le_of_lt_two_pow (hok.end_wf.addr_fit e he)).trans
      (hok.w_le.trans (by nlinarith [Nat.succ_pos (QN q).size]))
  obtain ⟨Dgbk, hDgbk, hgbk⟩ := qcomp_gatherByKey (K_w := K_w) (none : Option ℕ) hg_m hstPairs
    hend_m (fun q h => ((ramBlockStaticGuard_iff q).mp h).w_le)
    (fun q _ => by
      rw [List.length_map]
      exact q_startWrites_len_le q)
    (fun q _ => by
      rw [List.length_map]
      exact q_endWrites_len_le q)
    (fun q h p hp => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp
      have hok := (ramBlockStaticGuard_iff q).mp h
      refine ⟨(length_encNat_le_of_lt_two_pow (hok.start_wf.addr_fit e he)).trans
        (by nlinarith [hok.w_le, Nat.succ_pos (QN q).size]), ?_⟩
      have := (length_encNat_le_of_lt_two_pow (hok.start_wf.val_fit e he)).trans hok.w_le
      rw [encOption_some, List.length_cons]
      nlinarith [Nat.succ_pos (QN q).size]) hend_bd
  have htab_g : QComp (fun q : RAMBlockQuery r =>
      if ramBlockStaticGuard A_pow B_pow K_w q then q.inputTotalLen :: q.inputPrefix else [])
      (encList encNat) Dm2 :=
    qcomp_ite hg_m (qcomp_of_lin (weaken_same (T' := QN)
      ((MultiTapeTM.ComputableInOWithOutput.delimit' (encRAMBlockQuery_inputTotalLen_inO r)).append
        (encRAMBlockQuery_inputPrefix_inO r) fun _ => (encList_cons encNat _ _).symm) 4 fun q => by
        have := encRAMBlockQuery_inputTotalLen_length_le r q
        have := encRAMBlockQuery_inputPrefix_length_le r q
        dsimp only [QN]
        omega)) (qcomp_const [] Dm2)
  obtain ⟨Dgbi, hDgbi, hgbi⟩ := qcomp_gatherByIndex (K_w := K_w) 0 hg_m htab_g hend_m
    (fun q h => ((ramBlockStaticGuard_iff q).mp h).w_le)
    (fun q _ => by
      simp only [List.length_cons]
      have := q_inputPrefix_len_le q
      omega)
    (fun q _ => by
      rw [List.length_map]
      exact q_endWrites_len_le q)
    (fun q h v hv => by
      have hok := (ramBlockStaticGuard_iff q).mp h
      exact (length_encNat_le_of_lt_two_pow
        ((List.mem_cons.mp hv).elim (fun he => he ▸ hok.inputTotalLen_fits)
          (hok.inputPrefix_fits v))).trans
        (hok.w_le.trans (by nlinarith [Nat.succ_pos (QN q).size]))) hend_bd
  let D := max Dgbi Dgbk
  exact ⟨D, (qcomp_ite (qcomp_lift (D := D) (le_trans hDgbi (le_max_left _ _)) hg_m)
    (qcomp_prod (qcomp_lift (D := D) (le_max_left _ _) hgbi)
      (qcomp_lift (D := D) (le_max_right _ _) hgbk))
    (qcomp_const ([], []) D)).of_enc_eq fun q => congrArg _ (by split_ifs <;> rfl)⟩

private theorem ramBlockInitTable_gather_bounds {r A_pow B_pow K_w : ℕ} (q : RAMBlockQuery r)
    (h : ramBlockStaticGuard A_pow B_pow K_w q = true) :
    InitTableGatherBounds K_w q := by
  have hok := (ramBlockStaticGuard_iff q).mp h
  have hend_lt : ∀ a ∈ q.endSnap.writes.map RAMWriteEntry.addr, a < 2 ^ q.w := fun a ha => by
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
    exact hok.end_wf.addr_fit e he
  have hgbi_eq := gatherByIndex_eq q.w 0 (q.inputTotalLen :: q.inputPrefix)
    (q.endSnap.writes.map RAMWriteEntry.addr)
    (by
      simp only [List.length_cons]
      have hfit := hok.inputTotalLen_fits
      unfold Fits at hfit
      have := hok.inputPrefix_len_le
      omega) hend_lt
  have hgbk_eq := gatherByKey_eq q.w (none : Option ℕ)
    (q.startSnap.writes.map fun e => (e.addr, some e.val))
    (q.endSnap.writes.map RAMWriteEntry.addr)
    (by
      rw [List.map_map]
      exact nodup_map_addr_of_strictlySorted _ hok.start_wf.writes_sorted)
    (fun p hp => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp
      exact hok.start_wf.addr_fit e he) hend_lt
  refine ⟨by
      rw [hgbi_eq]
      simp,
    by
      rw [hgbk_eq]
      simp, ?_, ?_, ?_⟩
  · rw [hgbi_eq]
    refine listMax_le fun v hv => ?_
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hv
    refine (length_encNat_le_of_lt_two_pow ?_).trans hok.w_le
    cases a with
    | zero => exact hok.inputTotalLen_fits
    | succ j =>
      simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ]
      cases hg0 : q.inputPrefix[j]? with
      | none => exact Nat.two_pow_pos q.w
      | some x => exact hok.inputPrefix_fits x (List.mem_of_getElem? hg0)
  · rw [hgbk_eq]
    refine listMax_le fun o ho => ?_
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp ho
    cases hf0 :
        (q.startSnap.writes.map fun e => (e.addr, some e.val)).find? (fun p => p.1 == a) with
    | none => simp [encOption_none]
    | some p =>
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some hf0)
      have := (length_encNat_le_of_lt_two_pow (hok.start_wf.val_fit e he)).trans hok.w_le
      simp only [Option.elim_some, encOption_some, List.length_cons]
      nlinarith [Nat.succ_pos (QN q).size]
  · refine listMax_le fun a ha => ?_
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
    exact (length_encNat_le_of_lt_two_pow (hok.end_wf.addr_fit e he)).trans hok.w_le

private theorem ramBlockInitTable_guarded_inO {r : ℕ} (A_pow B_pow K_w : ℕ) (hA : 0 < A_pow) :
    ∃ D : ℕ, QComp (fun q : RAMBlockQuery r =>
        if ramBlockStaticGuard A_pow B_pow K_w q then ramBlockInitTable q else [])
      (encList encRAMWriteEntry) D := by
  obtain ⟨Dea, _, hendAddrs⟩ := ramBlock_endAddrs_inO (r := r) A_pow B_pow K_w hA
  obtain ⟨Dgb, hgb⟩ := ramBlockInitTable_gathers_inO (r := r) A_pow B_pow K_w hA
  have hbase : QComp (fun q : RAMBlockQuery r =>
      if ramBlockStaticGuard A_pow B_pow K_w q then
        gatherByIndex q.w 0 (q.inputTotalLen :: q.inputPrefix)
          (q.endSnap.writes.map RAMWriteEntry.addr) else []) (encList encNat) Dgb :=
    ((MultiTapeTM.ComputableInOWithOutput.fst (encList encNat) _).comp_linear hgb).of_enc_eq
      fun q =>
      congrArg (encList encNat) (by
        dsimp only [Function.comp_apply]
        split_ifs <;> rfl)
  have hstart : QComp (fun q : RAMBlockQuery r =>
      if ramBlockStaticGuard A_pow B_pow K_w q then
        gatherByKey q.w (none : Option ℕ) (q.startSnap.writes.map fun e => (e.addr, some e.val))
          (q.endSnap.writes.map RAMWriteEntry.addr) else []) (encList (encOption encNat)) Dgb :=
    ((MultiTapeTM.ComputableInOWithOutput.snd (encList encNat) _).comp_linear hgb).of_enc_eq
      fun q =>
      congrArg (encList (encOption encNat)) (by
        dsimp only [Function.comp_apply]
        split_ifs <;> rfl)
  obtain ⟨Dz1, _, hinitVals⟩ := qcomp_zipWith (K := K_w + 1)
    (fun p : ℕ × Option ℕ => p.2.getD p.1)
    ((MultiTapeTM.ComputableInPolyTime.optionGetD encNat).comp
      ((MultiTapeTM.ComputableInPolyTime.snd _ _).prod (MultiTapeTM.ComputableInPolyTime.fst _ _)))
    hbase hstart
    (fun q h => by
      rw [(ramBlockInitTable_gather_bounds q h).base_length]
      exact q_endWrites_len_le q)
    (fun q h => by
      rw [(ramBlockInitTable_gather_bounds q h).start_length]
      exact q_endWrites_len_le q)
    (fun q h => (ramBlockInitTable_gather_bounds q h).base_listMax.trans
      (by nlinarith [Nat.succ_pos (QN q).size]))
    (fun q h => (ramBlockInitTable_gather_bounds q h).start_listMax)
  let D1 := max Dea Dz1
  obtain ⟨D2, _, htbl⟩ := qcomp_zipWith (K := K_w + 1)
    (fun p : ℕ × ℕ => (⟨p.1, p.2⟩ : RAMWriteEntry))
    (encRAMWriteEntry_mk_polyTime (MultiTapeTM.ComputableInPolyTime.fst _ _)
      (MultiTapeTM.ComputableInPolyTime.snd _ _))
    (qcomp_lift (D := D1) (le_max_left _ _) hendAddrs)
    (qcomp_lift (D := D1) (le_max_right _ _) hinitVals)
    (fun q _ => by
      rw [List.length_map]
      exact q_endWrites_len_le q)
    (fun q h => by
      have hgb_q := ramBlockInitTable_gather_bounds q h
      rw [List.length_zipWith, hgb_q.base_length, hgb_q.start_length, min_self]
      exact q_endWrites_len_le q)
    (fun q h => (ramBlockInitTable_gather_bounds q h).endAddrs_listMax.trans
      (by nlinarith [Nat.succ_pos (QN q).size]))
    (fun q h => listMax_le fun v hv => by
      set endAL := q.endSnap.writes.map RAMWriteEntry.addr
      set baseL := gatherByIndex q.w 0 (q.inputTotalLen :: q.inputPrefix) endAL
      set startL := gatherByKey q.w (none : Option ℕ)
        (q.startSnap.writes.map fun e => (e.addr, some e.val)) endAL
      have hgb_q := ramBlockInitTable_gather_bounds q h
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
      rw [List.getElem_zipWith]
      have hib : i < baseL.length := by
        rw [List.length_zipWith] at hi
        omega
      have his : i < startL.length := by
        rw [List.length_zipWith] at hi
        omega
      cases hsv : startL[i] with
      | none =>
        exact ((le_listMax (f := fun v => (encNat v).length) (List.getElem_mem hib)).trans
          hgb_q.base_listMax).trans (by nlinarith [Nat.succ_pos (QN q).size])
      | some x =>
        have hmx := (le_listMax (f := fun o => (encOption encNat o).length)
          (List.getElem_mem his)).trans hgb_q.start_listMax
        rw [hsv, encOption_some, List.length_cons] at hmx
        simp only [Option.getD_some]
        omega)
  exact ⟨D2, htbl.of_enc_eq fun _ => rfl⟩

end InitTableComplexity

/-! ### 2. Trajectory bounds, counted iteration, and `ramBlockLang_compl_mem_RAMTISP` -/

section DeciderComplexity

private theorem ramBlockDecider_pc_lt_inO {r : ℕ} (p : Program .additive r) :
    ∃ d_pc : ℕ,
      QComp (fun q : RAMBlockQuery r => decide (q.startSnap.pc < p.length)) encBool d_pc :=
  qcomp_size_screen (K := p.length.size + 1) (qlin_startPC r)
    (fun q => (encRAMSparseSnapshot_pc_length_le r q.startSnap).trans
      (encRAMBlockQuery_startSnap_length_le r q))
    (MultiTapeTM.ComputableInPolyTime.binary_le' (MultiTapeTM.ComputableInPolyTime.fst _ _)
      (MultiTapeTM.ComputableInPolyTime.const p.length.size))
    (MultiTapeTM.ComputableInPolyTime.binary_lt' (MultiTapeTM.ComputableInPolyTime.fst _ _)
      (MultiTapeTM.ComputableInPolyTime.const p.length))
    (fun _ h => decide_eq_true (Nat.size_le_size (of_decide_eq_true h).le))
    (fun q h => (of_decide_eq_true h).trans (by nlinarith [Nat.succ_pos (QN q).size]))

private def ramBlockRunCond {r : ℕ} (p : Program .additive r) (A_pow B_pow K_w : ℕ)
    (q : RAMBlockQuery r) : Bool :=
  ramBlockStaticGuard A_pow B_pow K_w q && !(q.steps == 0) && decide (q.startSnap.pc < p.length)

private def ramBlockRunSteps {r : ℕ} (p : Program .additive r) (A_pow B_pow K_w : ℕ)
    (q : RAMBlockQuery r) : ℕ :=
  if ramBlockRunCond p A_pow B_pow K_w q then q.steps else 0

private def ramBlockInitSt {r : ℕ} (p : Program .additive r) (A_pow B_pow K_w : ℕ)
    (q : RAMBlockQuery r) : BlockSimState :=
  if ramBlockRunCond p A_pow B_pow K_w q then
    ⟨true, q.w, q.inputTotalLen, q.inputPrefix, q.startSnap.pc, List.ofFn q.startSnap.regs,
      if ramBlockStaticGuard A_pow B_pow K_w q then ramBlockInitTable q else []⟩
  else default

private def ramBlockSimWidthConst {r : ℕ} (p : Program .additive r) (K_w : ℕ) : ℕ :=
  (2 * r + 8) * K_w + maxProgPC (progToFlat p) + 2 * r + 32

private def ramBlockSimEncConst {r : ℕ} (p : Program .additive r) (K_w : ℕ) : ℕ :=
  32 * ramBlockSimWidthConst p K_w + 64

/-- Uniform width, encoding-length, and list-length bounds for a simulated `BlockSimState`. -/
private structure BlockTrajBounds {r : ℕ} (p : Program .additive r) (K_w : ℕ)
    (q : RAMBlockQuery r) (st : BlockSimState) : Prop where
  simWidth_le : simWidth st ≤ ramBlockSimWidthConst p K_w * QS q
  enc_length_le : (encBlockSimState st).length ≤ ramBlockSimEncConst p K_w * ((QN q + 1) * QS q)
  lists_length_le : st.inputPrefix.length + st.memTable.length ≤ 2 * QN q

private theorem ramBlockDecider_traj_bounds {r : ℕ} (p : Program .additive r)
    {A_pow B_pow K_w : ℕ} (q : RAMBlockQuery r) (k : ℕ)
    (hk : k ≤ ramBlockRunSteps p A_pow B_pow K_w q) :
    BlockTrajBounds p K_w q
      ((blockSimStep (progToFlat p))^[k] (ramBlockInitSt p A_pow B_pow K_w q)) := by
  have hS1 : 1 ≤ QS q := Nat.succ_pos _
  by_cases hrc : ramBlockRunCond p A_pow B_pow K_w q = true
  · -- Phase 1: When the run guard holds, establish `BlockSimBounds` along the trajectory.
    have hrc' := hrc
    dsimp only [ramBlockRunCond] at hrc'
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hrc'
    obtain ⟨⟨hg_t, _⟩, hpc_lt⟩ := hrc'
    have hok := (ramBlockStaticGuard_iff q).mp hg_t
    have hw_le : q.w ≤ K_w * QS q := hok.w_le
    have hinv₀ : BlockSimInv q (ramBlockInitSt p A_pow B_pow K_w q)
        (q.startSnap.toStatePref q.inputTotalLen q.inputPrefix) := by
      have hst0 : ramBlockInitSt p A_pow B_pow K_w q =
          ⟨true, q.w, q.inputTotalLen, q.inputPrefix, q.startSnap.pc,
            List.ofFn q.startSnap.regs, ramBlockInitTable q⟩ := by
        dsimp only [ramBlockInitSt]
        simp [hrc, hg_t]
      exact hst0 ▸ ramBlockInitState_inv q hok.inputTotalLen_fits hok.inputPrefix_len_le
        hok.inputPrefix_fits hok.start_wf hok.end_wf hok.addrSet_subset
    have hbd := blockSimStep_iter_bounds (p := p) hok.end_wf (ramBlockInitSt p A_pow B_pow K_w q) _
      hinv₀ (by
        dsimp only [RAMSparseSnapshot.toStatePref, maxProgPC, progToFlat]
        rw [List.length_map]
        omega) k
    set st := (blockSimStep (progToFlat p))^[k] (ramBlockInitSt p A_pow B_pow K_w q)
    have hlen_p := q_inputPrefix_len_le q
    have hlen_e := q_endWrites_len_le q
    -- Phase 2: Deduce `simWidth st` and `(encBlockSimState st).length` bounds.
    have hsw_le : simWidth st ≤ ramBlockSimWidthConst p K_w * QS q := by
      have := size_le_mul_of_le_mul hS1 hw_le
      have hregs_enc : (encList encNat st.regs).length ≤ r * (2 * (K_w * QS q) + 1) := by
        have hl := length_encList_le encNat st.regs (b := K_w * QS q) fun v hv =>
          (length_encNat_le_of_lt_two_pow (hbd.regs_fit v hv)).trans hw_le
        rwa [hbd.regs_length] at hl
      have := listMax_le (f := fun v => (encNat v).length) fun v hv =>
        (length_encNat_le_of_lt_two_pow (hok.inputPrefix_fits v hv)).trans hw_le
      have := listMax_encRAMWriteEntry_le hw_le hbd.memTable_addr_fit hbd.memTable_val_fit
      have : q.inputTotalLen.size ≤ K_w * QS q :=
        (Nat.size_le.mpr hok.inputTotalLen_fits).trans hw_le
      have : st.pc.size ≤ maxProgPC (progToFlat p) := (Nat.size_le_self _).trans hbd.pc_le
      have : q.inputPrefix.length.size ≤ QS q := (Nat.size_le_size hlen_p).trans (Nat.le_succ _)
      unfold simWidth ramBlockSimWidthConst
      rw [hbd.w_eq, hbd.inputTotalLen_eq, hbd.inputPrefix_eq]
      nlinarith
    have hbs_le : (encBlockSimState st).length ≤ ramBlockSimEncConst p K_w * ((QN q + 1) * QS q) :=
        by
      rw [encBlockSimState_apply, encBlockSimStateFields, length_encProd, length_encProd,
        length_encProd, length_encProd, length_encProd, length_encProd]
      dsimp only
      have hnat_l (n : ℕ) : (encNat n).length = n.size := by rw [encNat_apply, Nat.size_eq_bits_len]
      rw [hnat_l, hnat_l, hnat_l]
      have := encBool_length_le_two st.ok
      have hsw' := hsw_le
      unfold simWidth at hsw'
      have := (length_encList_le_of_listMax encNat st.inputPrefix
        (b := ramBlockSimWidthConst p K_w * QS q) (by omega)).trans
        (Nat.mul_le_mul_right _ (Nat.le_succ_of_le (hbd.inputPrefix_eq ▸ hlen_p)))
      have := (length_encList_le_of_listMax encRAMWriteEntry st.memTable
        (b := ramBlockSimWidthConst p K_w * QS q) (by omega)).trans
        (Nat.mul_le_mul_right _ (Nat.le_succ_of_le (hbd.memTable_length ▸ hlen_e)))
      unfold ramBlockSimEncConst
      nlinarith
    exact ⟨hsw_le, hbs_le,
      (Nat.add_le_add (hbd.inputPrefix_eq ▸ hlen_p) (hbd.memTable_length ▸ hlen_e)).trans_eq
        (two_mul _).symm⟩
  · -- Phase 3: Guard false implies `k = 0` and `st = default`.
    simp only [Bool.not_eq_true] at hrc
    have hk0 : k = 0 := by
      simp only [ramBlockRunSteps, hrc, Bool.false_eq_true, ↓reduceIte] at hk
      omega
    subst hk0
    have hst_d : (blockSimStep (progToFlat p))^[0] (ramBlockInitSt p A_pow B_pow K_w q) =
        default := by simp [ramBlockInitSt, hrc]
    rw [hst_d]
    have hsw_d : simWidth default = 1 := by decide
    have hbs_d : (encBlockSimState default).length ≤ 64 := by decide
    have hKsw1 : 1 ≤ ramBlockSimWidthConst p K_w :=
      Nat.le_trans (by decide : 1 ≤ 32) (Nat.le_add_left 32 _)
    have hKbs64 : 64 ≤ ramBlockSimEncConst p K_w := Nat.le_add_left 64 _
    exact ⟨hsw_d ▸ Nat.mul_pos hKsw1 hS1,
      hbs_d.trans (hKbs64.trans (Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.succ_pos _) hS1))),
      by simp [default]⟩

private theorem ramBlockDecider_iter_inO {r : ℕ} (p : Program .additive r)
    {A_pow B_pow K_w : ℕ} (hA : 0 < A_pow) :
    ∃ D_it K_bs : ℕ, 0 < K_bs ∧
      TMCompO (fun q : RAMBlockQuery r =>
          (blockSimStep (progToFlat p))^[ramBlockRunSteps p A_pow B_pow K_w q]
            (ramBlockInitSt p A_pow B_pow K_w q))
        (encRAMBlockQuery r) encBlockSimState
        (fun q => QT D_it q * (Nat.nthRoot A_pow ((QN q + 1) ^ B_pow) + 1)) (QT D_it) ∧
      ∀ q : RAMBlockQuery r,
        (encBlockSimState ((blockSimStep (progToFlat p))^[ramBlockRunSteps p A_pow B_pow K_w q]
          (ramBlockInitSt p A_pow B_pow K_w q))).length ≤ K_bs * ((QN q + 1) * QS q) := by
  -- Phase 1: Assemble the run guard, step count, and initial `BlockSimState` in `QComp`.
  obtain ⟨Dg, hg⟩ := ramBlockStaticGuard_inO (r := r) A_pow B_pow K_w hA
  obtain ⟨Di, hinitTbl⟩ := ramBlockInitTable_guarded_inO (r := r) A_pow B_pow K_w hA
  obtain ⟨d_pc, hpc_lt⟩ := ramBlockDecider_pc_lt_inO p
  obtain ⟨d_step, hstep⟩ := computableInO_blockSimStep (progToFlat p)
  have hNot :=
    (ComputableInDegree.of_finite (encIn := encBool) (encMid := encBool) Bool.not).inO_one
  let D_rc := max Dg d_pc
  have hrunCond : QComp (ramBlockRunCond p A_pow B_pow K_w) encBool D_rc :=
    (qcomp_and (qcomp_and (qcomp_lift (le_max_left _ _) hg)
      (qcomp_of_lin (hNot.comp_linear (qlin_stepsIsZero r))))
      (qcomp_lift (le_max_right _ _) hpc_lt)).of_enc_eq fun _ => rfl
  let rs := ramBlockRunSteps p A_pow B_pow K_w
  have hrunSteps : QComp rs encNat D_rc :=
    qcomp_ite hrunCond (qcomp_of_lin (encRAMBlockQuery_steps_inO r)) (qcomp_const 0 D_rc)
  let D_init := max D_rc Di
  have hinitSt : QComp (ramBlockInitSt p A_pow B_pow K_w) encBlockSimState D_init :=
    qcomp_ite (qcomp_lift (D := D_init) (le_max_left _ _) hrunCond)
      (weaken_same (T' := QT D_init) (encBlockSimState_mk_inO (qcomp_const true D_init)
        (qcomp_of_lin (D := D_init) (encRAMBlockQuery_w_inO r))
        (qcomp_of_lin (D := D_init) (encRAMBlockQuery_inputTotalLen_inO r))
        (qcomp_of_lin (D := D_init) (encRAMBlockQuery_inputPrefix_inO r))
        (qcomp_of_lin (D := D_init) (qlin_startPC r))
        (qcomp_of_lin (D := D_init) (qlin_startRegs r))
        (qcomp_lift (D := D_init) (le_max_right _ _) hinitTbl)) 8 fun _ => by omega)
      (qcomp_const default D_init)
  -- Phase 2: Invoke counted TM iteration with uniform per-step bounds from `BlockTrajBounds`.
  let K_sw : ℕ := ramBlockSimWidthConst p K_w
  let K_bs : ℕ := ramBlockSimEncConst p K_w
  let R_it (q : RAMBlockQuery r) : ℕ := (K_bs + 3 * K_sw ^ d_step) * QT (d_step + 1) q
  let B_it (q : RAMBlockQuery r) : ℕ := K_bs * ((QN q + 1) * QS q)
  have hstep_bd : ∀ q k, k ≤ rs q →
      let st := (blockSimStep (progToFlat p))^[k] (ramBlockInitSt p A_pow B_pow K_w q)
      (encBlockSimState st).length + (st.inputPrefix.length + st.memTable.length + 1) *
        (simWidth st) ^ d_step ≤ R_it q := fun q k hk => by
    have htb := ramBlockDecider_traj_bounds p q k hk
    have hsw : simWidth _ ≤ K_sw * QS q := htb.simWidth_le
    have hbs : (encBlockSimState _).length ≤ K_bs * ((QN q + 1) * QS q) := htb.enc_length_le
    have hlen := htb.lists_length_le
    exact (Nat.add_le_add
      (hbs.trans (Nat.mul_le_mul_left K_bs
        (Nat.mul_le_mul_left _ (Nat.le_self_pow (Nat.succ_ne_zero _) (QS q)))))
      ((Nat.mul_le_mul (by omega : _ + _ + 1 ≤ 3 * (QN q + 1))
        (((Nat.pow_le_pow_left hsw d_step).trans_eq (mul_pow _ _ _)).trans
          (Nat.mul_le_mul_left _
            (Nat.pow_le_pow_right (Nat.le_add_left 1 _) (Nat.le_add_right d_step 1))))).trans_eq
        (by ring : _ = 3 * K_sw ^ d_step * QT (d_step + 1) q))).trans_eq (add_mul _ _ _).symm
  have hiter :=
    MultiTapeTM.ComputableInOWithOutput.iterate (R := R_it) (Q := R_it) (B := B_it) hrunSteps
    hinitSt hstep hstep_bd hstep_bd fun q k hk =>
      (ramBlockDecider_traj_bounds p q k hk).enc_length_le
  -- Phase 3: Collapse the iteration time and space bounds into `QT D_it q * F` and `QT D_it q`.
  let D_it := max D_init (d_step + 1) + 2
  let M_it := K_bs + 3 * K_sw ^ d_step + 2 * B_pow + 8
  let C_it := 32 * M_it ^ 2 + 32
  have hbd (q : RAMBlockQuery r) :
      (QT D_rc q + QT D_init q + (rs q + 1) * (R_it q + B_it q + ((encNat (rs q)).length + 1) ^ 2) ≤
        C_it * (QT D_it q * (Nat.nthRoot A_pow ((QN q + 1) ^ B_pow) + 1) + 1)) ∧
      (QT D_rc q + QT D_init q + R_it q + B_it q + (encNat (rs q)).length ≤
        C_it * (QT D_it q + 1)) := by
    set F := Nat.nthRoot A_pow ((QN q + 1) ^ B_pow) + 1
    have hS1 : 1 ≤ QS q := Nat.succ_pos _
    have hrun_le : rs q + 1 ≤ F ∧ (encNat (rs q)).length + 1 ≤ M_it * QS q := by
      dsimp only [rs, ramBlockRunSteps, F]
      split_ifs with hrc
      · simp only [ramBlockRunCond, Bool.and_eq_true] at hrc
        obtain ⟨⟨hg_t, _⟩, _⟩ := hrc
        have hpow := ((ramBlockStaticGuard_iff q).mp hg_t).steps_le
        refine ⟨Nat.add_le_add_right ((Nat.le_nthRoot_iff hA.ne').2 hpow) 1, ?_⟩
        rw [encNat_apply, Nat.size_eq_bits_len]
        have h1 := (size_le_of_pow_le_pow hA hpow).trans
          (Nat.add_le_add_right (Nat.mul_le_mul_left B_pow (size_qn_succ_le_qs q)) 2)
        simp only [M_it, add_mul, mul_assoc]
        omega
      · simp only [encNat_apply, Nat.zero_bits, List.length_nil]
        exact ⟨Nat.succ_pos _, Nat.mul_pos (Nat.le_add_left 8 _ |>.trans' (by decide)) hS1⟩
    have hR_le : R_it q ≤ M_it ^ 2 * QT D_it q := Nat.mul_le_mul
      ((Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans (Nat.le_self_pow two_ne_zero _)))
      (qt_mono (le_trans (le_max_right _ _) (Nat.le_add_right _ 2)) q)
    have hB_le : B_it q ≤ R_it q := Nat.mul_le_mul (Nat.le_add_right _ _)
      (Nat.mul_le_mul_left _ (Nat.le_self_pow (Nat.succ_ne_zero _) (QS q)))
    have hcnt_sq : ((encNat (rs q)).length + 1) ^ 2 ≤ M_it ^ 2 * QT D_it q :=
      ((Nat.pow_le_pow_left hrun_le.2 2).trans_eq (mul_pow _ _ _)).trans
        (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_right hS1 (Nat.le_add_left 2 _)).trans
          (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))))
    have hcnt_lin := (Nat.le_self_pow two_ne_zero _).trans hcnt_sq
    have hiter_tm : _ ≤ 3 * (M_it ^ 2 * (QT D_it q * F)) :=
      (Nat.mul_le_mul hrun_le.1 (Nat.add_le_add (Nat.add_le_add hR_le (hB_le.trans hR_le))
        hcnt_sq)).trans_eq (by ring)
    have hD_in : D_init ≤ D_it := le_trans (le_max_left _ _) (Nat.le_add_right _ 2)
    have hDrc_le := qt_mono ((le_max_left _ _).trans hD_in) q
    have hDin_le := qt_mono hD_in q
    have hTF : QT D_it q ≤ QT D_it q * F := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    dsimp only [C_it]
    have hmul (x : ℕ) : (32 * M_it ^ 2 + 32) * (x + 1) =
        32 * (M_it ^ 2 * x) + 32 * x + 32 * M_it ^ 2 + 32 := by ring
    rw [hmul, hmul]
    exact ⟨by omega, by omega⟩
  exact ⟨D_it, K_bs, Nat.le_trans (by decide : 1 ≤ 64) (Nat.le_add_left 64 _),
    hiter.mono C_it (fun q => (hbd q).1) (fun q => (hbd q).2),
    fun q => (ramBlockDecider_traj_bounds p q _ le_rfl).enc_length_le⟩

private theorem ramBlockInitTable_encLen_le {r : ℕ} {A_pow B_pow K_w : ℕ} (q : RAMBlockQuery r) :
    (encList encRAMWriteEntry
      (if ramBlockStaticGuard A_pow B_pow K_w q then ramBlockInitTable q else [])).length ≤
      (6 * K_w + 4) * ((QN q + 1) * QS q) := by
  by_cases h : ramBlockStaticGuard A_pow B_pow K_w q = true
  · simp only [h, ↓reduceIte]
    have hok := (ramBlockStaticGuard_iff q).mp h
    have hinv := ramBlockInitState_inv q hok.inputTotalLen_fits hok.inputPrefix_len_le
      hok.inputPrefix_fits hok.start_wf hok.end_wf hok.addrSet_subset
    have hlen_m : (ramBlockInitTable q).length = q.endSnap.writes.length := by
      have := congrArg List.length hinv.memTable_addrs
      simpa using this
    have hlen_e : q.endSnap.writes.length ≤ QN q := q_endWrites_len_le q
    have hl := length_encList_le encRAMWriteEntry (ramBlockInitTable q) (b := 3 * (K_w * QS q) + 1)
      fun e he => by
        have ha_in : e.addr ∈ q.endSnap.writes.map RAMWriteEntry.addr :=
          hinv.memTable_addrs ▸ List.mem_map.mpr ⟨e, he, rfl⟩
        obtain ⟨e', he', hea⟩ := List.mem_map.mp ha_in
        have hfv : Fits q.w e.val := hinv.memTable_vals e he ▸ hinv.bounded.2 e.addr
        have hw_le := hok.w_le
        exact (length_encRAMWriteEntry_le q.w e (hea ▸ hok.end_wf.addr_fit e' he') hfv).trans (by
          dsimp only [QS, QN]
          omega)
    rw [hlen_m] at hl
    have hQS : 1 ≤ QS q := Nat.succ_pos _
    have h1 : 2 * (3 * (K_w * QS q) + 1) + 1 ≤ (6 * K_w + 4) * QS q := by nlinarith
    exact hl.trans ((Nat.mul_le_mul (hlen_e.trans (Nat.le_add_right _ 1)) h1).trans_eq
      (mul_left_comm (QN q + 1) (6 * K_w + 4) (QS q)))
  · simp only [Bool.not_eq_true] at h
    simp [h]

private theorem ramBlockDecider_inO {r : ℕ} (p : Program .additive r)
    {A_pow B_pow K_w : ℕ} (hA : 0 < A_pow) :
    ∃ D : ℕ, TMCompO (ramBlockDecider p A_pow B_pow K_w) (encRAMBlockQuery r) encBool
      (fun q => QT D q * (Nat.nthRoot A_pow ((QN q + 1) ^ B_pow) + 1)) (QT D) := by
  -- Phase 1: Gather guard, initial table, PC bound, and iterated simulator certificates.
  obtain ⟨Dg, hg⟩ := ramBlockStaticGuard_inO (r := r) A_pow B_pow K_w hA
  obtain ⟨Di, hinitTbl⟩ := ramBlockInitTable_guarded_inO (r := r) A_pow B_pow K_w hA
  obtain ⟨d_pc, hpc_lt⟩ := ramBlockDecider_pc_lt_inO p
  obtain ⟨D_it, K_bs, _, hiter, hfin_bd⟩ :=
    ramBlockDecider_iter_inO p (A_pow := A_pow) (B_pow := B_pow) (K_w := K_w) hA
  let F (q : RAMBlockQuery r) : ℕ := Nat.nthRoot A_pow ((QN q + 1) ^ B_pow) + 1
  have hF1 : ∀ q, 1 ≤ F q := fun _ => Nat.succ_pos _
  let K_sz := max K_bs (6 * K_w + 4)
  have hK4 : 4 ≤ K_sz := by
    dsimp only [K_sz]
    omega
  have hN_K : ∀ q : RAMBlockQuery r, QN q ≤ K_sz * ((QN q + 1) * QS q) := fun q =>
    ((Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))).trans
      (Nat.le_mul_of_pos_left _ (by omega))
  have hfin_K : ∀ q, (encBlockSimState _).length ≤ K_sz * ((QN q + 1) * QS q) :=
    fun q => (hfin_bd q).trans (Nat.mul_le_mul_right _ (le_max_left _ _))
  have h1F : ∀ {D β} {encB : β ↪ List Bool} {f : RAMBlockQuery r → β},
      QComp f encB D → TMCompO f (encRAMBlockQuery r) encB (fun q => QT D q * F q) (QT D) :=
    fun hf => hf.mono_le (fun q => Nat.le_mul_of_pos_right _ (hF1 q)) fun _ => le_rfl
  -- Phase 2: Build quasilinear equality checks for the `steps = 0` and `steps > 0` branches.
  have hendPC_K (q : RAMBlockQuery r) : (encNat q.endSnap.pc).length ≤ K_sz * ((QN q + 1) * QS q) :=
    (encRAMSparseSnapshot_pc_length_le r _).trans ((encRAMBlockQuery_endSnap_length_le r q).trans
      (hN_K q))
  have hendRegs_K (q : RAMBlockQuery r) :
      (encList encNat (List.ofFn q.endSnap.regs)).length ≤ K_sz * ((QN q + 1) * QS q) :=
    (encRAMSparseSnapshot_regs_length_le r _).trans ((encRAMBlockQuery_endSnap_length_le r q).trans
      (hN_K q))
  have hendW_K (q : RAMBlockQuery r) :
      (encList encRAMWriteEntry q.endSnap.writes).length ≤ K_sz * ((QN q + 1) * QS q) :=
    (q_endWrites_enc_le q).trans (hN_K q)
  obtain ⟨D1, _, hz1⟩ := qcomp_fastEq hF1 hK4 (h1F (qcomp_of_lin (D := 1) (qlin_startPC r)))
    (qcomp_of_lin (qlin_endPC r)) (fun q => (encRAMSparseSnapshot_pc_length_le r _).trans
      ((encRAMBlockQuery_startSnap_length_le r q).trans (hN_K q))) hendPC_K
  obtain ⟨D2, _, hz2⟩ := qcomp_fastEq hF1 hK4 (h1F (qcomp_of_lin (D := 1) (qlin_startRegs r)))
    (qcomp_of_lin (qlin_endRegs r)) (fun q => (encRAMSparseSnapshot_regs_length_le r _).trans
      ((encRAMBlockQuery_startSnap_length_le r q).trans (hN_K q))) hendRegs_K
  obtain ⟨D3, _, hz3⟩ := qcomp_fastEq hF1 hK4 (h1F hinitTbl) (qcomp_of_lin (qlin_endWrites r))
    (fun q => (ramBlockInitTable_encLen_le q).trans (Nat.mul_le_mul_right _ (le_max_right _ _)))
    hendW_K
  obtain ⟨D4, _, hp1⟩ := qcomp_fastEq hF1 hK4 (encBlockSimState_pc_inO.comp_linear hiter)
    (qcomp_of_lin (qlin_endPC r)) (fun q => (encBlockSimState_pc_length_le _).trans (hfin_K q))
    hendPC_K
  obtain ⟨D5, _, hp2⟩ := qcomp_fastEq hF1 hK4 (encBlockSimState_regs_inO.comp_linear hiter)
    (qcomp_of_lin (qlin_endRegs r)) (fun q => (encBlockSimState_regs_length_le _).trans (hfin_K q))
    hendRegs_K
  obtain ⟨D6, _, hp3⟩ := qcomp_fastEq hF1 hK4 (encBlockSimState_memTable_inO.comp_linear hiter)
    (qcomp_of_lin (qlin_endWrites r))
    (fun q => (encBlockSimState_memTable_length_le _).trans (hfin_K q)) hendW_K
  -- Phase 3: Combine the branches and verify extensional agreement with `ramBlockDecider`.
  let D := max (max (max Dg d_pc) D_it) (max (max D1 D2) (max D3 (max D4 (max D5 D6))))
  have liftF : ∀ {d β} {encB : β ↪ List Bool} {f : RAMBlockQuery r → β}, d ≤ D →
      TMCompO f (encRAMBlockQuery r) encB (fun q => QT d q * F q) (QT d) →
      TMCompO f (encRAMBlockQuery r) encB (fun q => QT D q * F q) (QT D) := fun hd hf =>
    hf.mono_le (fun q => Nat.mul_le_mul_right _ (qt_mono hd q)) (qt_mono hd)
  have hzeroOk := ((liftF (by omega) hz1).and' (liftF (by omega) hz2)).and' (liftF (by omega) hz3)
  have hposOk :=
    (((liftF (by omega) (encBlockSimState_ok_inO.comp_linear hiter)).and'
      (liftF (by omega) hp1)).and' (liftF (by omega) hp2)).and' (liftF (by omega) hp3)
  have hdecFull := (h1F (qcomp_lift (D := D) (by omega) hg)).ite
    ((h1F (qcomp_of_lin (D := D) (qlin_stepsIsZero r))).ite hzeroOk
      ((h1F (qcomp_lift (D := D) (by omega) hpc_lt)).ite hposOk
        (h1F (qcomp_const false D)))) (h1F (qcomp_const false D))
  refine ⟨D, (hdecFull.of_enc_eq fun q => congrArg encBool (by
    dsimp only [Function.comp_apply, ramBlockDecider]
    by_cases h1 : ramBlockStaticGuard A_pow B_pow K_w q = true
    · simp only [h1, ↓reduceIte]
      cases hst0 : q.steps with
      | zero =>
        simp only [beq_self_eq_true, ↓reduceIte]
        rw [Bool.eq_iff_iff]
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
      | succ m =>
        have hne : (m + 1 == 0) = false := beq_eq_false_iff_ne.2 (Nat.succ_ne_zero m)
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        by_cases hpc : q.startSnap.pc < p.length
        · have hrc : ramBlockRunCond p A_pow B_pow K_w q = true := by
            simp [ramBlockRunCond, h1, hst0, hpc]
          have hstep_eq : ramBlockRunSteps p A_pow B_pow K_w q = m + 1 := by
            simp [ramBlockRunSteps, hrc, hst0]
          have hist_eq : ramBlockInitSt p A_pow B_pow K_w q =
              ⟨true, q.w, q.inputTotalLen, q.inputPrefix, q.startSnap.pc,
                List.ofFn q.startSnap.regs, ramBlockInitTable q⟩ := by
            simp [ramBlockInitSt, hrc, h1]
          simp only [decide_eq_true hpc, ↓reduceIte, hstep_eq, hist_eq]
          rw [Bool.eq_iff_iff]
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
        · simp only [decide_eq_false hpc, Bool.false_eq_true, ↓reduceIte]
    · simp only [Bool.not_eq_true] at h1
      simp only [h1, Bool.false_eq_true, ↓reduceIte])).mono 32
    (fun q => by
      dsimp only [F]
      split_ifs <;> omega)
    (fun q => by split_ifs <;> omega)⟩

end DeciderComplexity

/-- **Complexity of `(RAMBlockLang p A_pow B_pow K_w)ᶜ`:** on queries of encoded length `N`, the
complement of `RAMBlockLang` is decided in `RAMTISP .additive` in time
`O((N + 1) * (N.size + 1) ^ D * (⌊(N + 1) ^ (B_pow / A_pow)⌋ + 1))` and space
`O((N + 1) * (N.size + 1) ^ D)`. -/
theorem ramBlockLang_compl_mem_RAMTISP {r : ℕ} (p : Program .additive r)
    {A_pow B_pow K_w : ℕ} (hA : 0 < A_pow) :
    ∃ D : ℕ, (RAMBlockLang p A_pow B_pow K_w)ᶜ ∈
      RAMTISP .additive (encRAMBlockQuery r)
        (fun N => (N + 1) * (N.size + 1) ^ D * (Nat.nthRoot A_pow ((N + 1) ^ B_pow) + 1))
        (fun N => (N + 1) * (N.size + 1) ^ D) := by
  obtain ⟨D, hdec⟩ := ramBlockDecider_inO p (A_pow := A_pow) (B_pow := B_pow) (K_w := K_w) hA
  refine ⟨D, ?_⟩
  have hTISP : RAMBlockLang p A_pow B_pow K_w ∈
      TISP (encRAMBlockQuery r)
        (fun N => (N + 1) * (N.size + 1) ^ D * (Nat.nthRoot A_pow ((N + 1) ^ B_pow) + 1))
        (fun N => (N + 1) * (N.size + 1) ^ D) := by
    rw [mem_TISP_iff_computableInO]
    refine hdec.of_enc_eq fun q => congrArg encBool ?_
    dsimp only [indicator]
    by_cases h : q ∈ RAMBlockLang p A_pow B_pow K_w
    · simp only [h, ↓reduceIte]
      exact ((ramBlockDecider_iff p A_pow B_pow K_w q).mpr h).symm
    · simp only [h, ↓reduceIte]
      exact (Bool.eq_false_iff.mpr fun ht =>
          h ((ramBlockDecider_iff p A_pow B_pow K_w q).mp ht)).symm
  have hpoly : Cslib.PolynomiallyBounded (fun N : ℕ => (N + 1) * (N.size + 1) ^ D) := by
    rw [Cslib.polynomiallyBounded_iff_le]
    refine ⟨1, D + 1, fun N => ?_⟩
    have hsz : N.size + 1 ≤ N + 1 := by
      have := Nat.size_le_self N
      omega
    calc (N + 1) * (N.size + 1) ^ D
        ≤ (N + 1) * (N + 1) ^ D := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hsz D)
      _ = 1 * (N + 1) ^ (D + 1) := by rw [one_mul, pow_succ, Nat.mul_comm]
  exact compl_mem_RAMTISP (TISP_subset_RAMTISP_additive hpoly hTISP)

end Cslib.WordRAM
