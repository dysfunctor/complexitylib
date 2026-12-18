/-
Copyright (c) 2026 Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.NondetTuring.Defs
import CslibFrontier.Computability.WordRAM.NondetTuring.CoreQuery
import CslibFrontier.Computability.WordRAM.Native
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.StreamBatch

/-!
# Quasilinear `MultiTapeTM.ComputableInOWithOutput` verifier bounds

Assembles the memory-event emission, LSB radix sort, and sorted consistency scan stages on top of
`NondetTuring.CoreQuery` to prove unconditional quasilinear `MultiTapeTM.ComputableInOWithOutput`
time and
space bounds for `verifyAdditiveExec` and `verifyAdditiveExecList` on every certificate (valid or
malformed).

## Main results

* `Cslib.WordRAM.computableInO_verifyAdditiveExec`: unconditional quasilinear
  `ComputableInOWithOutput` bound
  for scalar-output verification.
* `Cslib.WordRAM.computableInO_verifyAdditiveExecList`: unconditional quasilinear
  `ComputableInOWithOutput`
  bound for list-output verification.
-/

namespace Cslib.WordRAM

open Turing
open Turing.MultiTapeTM (encBits encBool encNat encUnary encProd encList radixSortLSB listMax
  undelimit frames streamState streamRun streamState_inv_exact length_encProd length_encList_le
  length_encNat_eq_size computableInO_streamMapWith computableInO_radixSortLSB
  encBool_length_le_two le_listMax listMax_le encList_append encBits_apply encNat_apply
  encUnary_apply length_padBits padBits_polyTime)

private abbrev TMCompO {α β : Type*} (f : α → β) (encA : α ↪ List Bool) (encB : β ↪ List Bool)
    (T S : α → ℕ) : Prop := MultiTapeTM.ComputableInOWithOutput f encA encB T S

private abbrev TMPoly {α β : Type*} (f : α → β) (encA : α ↪ List Bool) (encB : β ↪ List Bool) :
    Prop := MultiTapeTM.ComputableInPolyTime f encA encB

private theorem core_checkMemSorted {D Kev : ℕ} (hD : 2 ≤ D) (hKev : 1 ≤ Kev)
    {evFn : CoreIn → List MemEvent} (hev : CoreComp evFn (encList encMemEvent) D)
    (hlen : ∀ qc, (evFn qc).length ≤ 4 * coreN qc)
    (hmax : ∀ qc, ∀ e ∈ evFn qc, (encMemEvent e).length ≤ Kev * coreW qc) :
    ∃ dc, CoreComp (fun qc => checkMemSorted (evFn qc)) encBool (max D dc) := by
  have hstep : TMPoly
      (fun q : MemScanState × MemEvent => memScanNext q.1 q.2)
      (encProd encMemScanState encMemEvent) encMemScanState := by
    open MultiTapeTM.ComputableInPolyTime in
    have hst := fst encMemScanState encMemEvent
    have he := snd encMemScanState encMemEvent
    have hok := encMemScanState_ok_polyTime hst
    have hea := encMemEvent_addr_polyTime he
    have hev' := encMemEvent_val_polyTime he
    have hcur := (bool_and' (encMemScanState_hasPrev_polyTime hst)
      (decide_eq' (encMemScanState_prevAddr_polyTime hst) hea)).ite'
      (encMemScanState_prevVal_polyTime hst) (const 0)
    exact (encMemEvent_isWrite_polyTime he).ite'
      (encMemScanState_mk_polyTime hok (const true) hea hev')
      (encMemScanState_mk_polyTime (bool_and' hok (decide_eq' hev' hcur)) (const true) hea hcur)
  obtain ⟨dc, h⟩ := core_foldl_finish (cN := 5) (K := 4 * Kev + 32) hD
    (core_const (⟨true, false, 0, 0⟩ : MemScanState) hD) hev
    (fun q => memScanNext q.1 q.2) MemScanState.ok hstep
    (encMemScanState_ok_polyTime MultiTapeTM.ComputableInPolyTime.id')
    (fun qc => by have := hlen qc; dsimp only [coreN] at this ⊢; omega)
    (fun qc j _ => by
      let s0 : MemScanState := ⟨true, false, 0, 0⟩
      obtain ⟨ha, hv⟩ := streamState_inv_exact (P := fun (s : MemScanState) (_ : ℕ) =>
          (encNat s.prevAddr).length ≤ Kev * coreW qc ∧ (encNat s.prevVal).length ≤ Kev * coreW qc)
        (Q := fun e => e ∈ evFn qc) (next := fun q => memScanNext q.1 q.2) (s := s0) (xs := evFn qc)
        ⟨by simp [s0], by simp [s0]⟩ (fun _ he => he)
        (fun s e _ ⟨ha, hv⟩ he => by
          have := hmax qc e he
          have := encMemEvent_addr_length_le e
          have := encMemEvent_val_length_le e
          have h0 : (encNat 0).length = 0 := by decide
          constructor <;> (simp only [memScanNext]; split_ifs <;> simp only at * <;> omega)) j
      rw [encMemScanState_apply, encMemScanStateFields, length_encProd, length_encProd,
        length_encProd]
      have hb1 :=
        encBool_length_le_two (streamState s0 (fun q => memScanNext q.1 q.2) (evFn qc) j).ok
      have hb2 :=
        encBool_length_le_two (streamState s0 (fun q => memScanNext q.1 q.2) (evFn qc) j).hasPrev
      have h1W := coreW_pos qc
      have : (4 * Kev + 32) * coreW qc = 4 * (Kev * coreW qc) + 32 * coreW qc := by ring
      dsimp only [s0] at hb1 hb2 ha hv ⊢
      omega)
    (fun qc e he => (hmax qc e he).trans (Nat.mul_le_mul_right _ (by omega)))
  exact ⟨dc, h.of_enc_eq fun _ => rfl⟩

private theorem core_keyMem_inO {D1 Kev : ℕ} (hD1 : 2 ≤ D1) (hKev : 1 ≤ Kev)
    (hbtW : CoreComp (fun qc => (qc.1.stepBound + 1).size) encUnary D1)
    (evFn : CoreIn → List MemEvent) (hev : CoreComp evFn (encList encMemEvent) D1)
    (hlen_ev : ∀ qc, (evFn qc).length ≤ 4 * coreN qc)
    (hmax_ev : ∀ qc, ∀ e ∈ evFn qc, (encMemEvent e).length ≤ Kev * coreW qc) :
    ∃ dk, CoreComp (fun qc => (evFn qc).map fun e => (memEventKey (qc.1.stepBound + 1).size e, e))
      (encList (encProd encBits encMemEvent)) (max D1 dk) := by
  obtain ⟨dk, hkeyMap⟩ := computableInO_streamMapWith
    (fun p : ℕ × MemEvent => (memEventKey p.1 p.2, p.2)) (by
      open MultiTapeTM.ComputableInPolyTime in
      have hbt := fst encUnary encMemEvent
      have he := snd encUnary encMemEvent
      exact (bitsAppend (padBits_polyTime.comp
        (hbt.prod (natBits.comp (encMemEvent_time_polyTime he))))
        (natBits.comp (encMemEvent_addr_polyTime he))).prod he)
  let Dk := max D1 dk
  have hDk2 : 2 ≤ Dk := hD1.trans (le_max_left _ _)
  refine ⟨dk, (hkeyMap.comp (core_prod_same hD1 hbtW hev)).weaken_same
    (5 * (Kev + 2) ^ Dk + 12 * Kev + 16) fun qc => ?_⟩
  dsimp only
  have hT := coreT_mono_exp (le_max_left D1 dk) qc
  have h1W := coreW_pos qc
  have hbt : (qc.1.stepBound + 1).size ≤ coreW qc :=
    (Nat.size_le_size (by dsimp only [coreN]; omega : qc.1.stepBound + 1 ≤ coreN qc)).trans
      (by dsimp only [coreW]; omega)
  have hm := listMax_le (hmax_ev qc)
  have hlen5 : (evFn qc).length + 1 ≤ 5 * coreN qc := by
    have := hlen_ev qc
    dsimp only [coreN] at this ⊢
    omega
  have hmul := core_mul_pow_T (cN := 5) (c := Kev + 2) (D := Dk) (by omega) (le_max_right D1 dk)
    hlen5 (show (encUnary (qc.1.stepBound + 1).size).length +
        listMax (fun e => (encMemEvent e).length) (evFn qc) + 1 ≤ (Kev + 2) * coreW qc by
      rw [encUnary_apply, List.length_replicate]
      nlinarith)
  have hpair : (encProd encUnary (encList encMemEvent)
      ((qc.1.stepBound + 1).size, evFn qc)).length ≤ (12 * Kev + 4) * coreT Dk qc := by
    rw [length_encProd, encUnary_apply, List.length_replicate]
    dsimp only
    have h1 := core_encList_le encMemEvent (D := Dk) (cN := 4) (K := Kev) (by omega) hKev
      (hlen_ev qc) (hmax_ev qc)
    have h2 : 2 * (qc.1.stepBound + 1).size + 1 ≤ 4 * coreT Dk qc :=
      (by have := coreN_pos qc; nlinarith :
        2 * (qc.1.stepBound + 1).size + 1 ≤ 4 * (coreN qc * coreW qc)).trans
        (Nat.mul_le_mul_left 4 (coreNW_le_coreT (by omega) qc))
    have : (12 * Kev + 4) * coreT Dk qc = 3 * 4 * Kev * coreT Dk qc + 4 * coreT Dk qc := by ring
    omega
  have hsp : (5 * (Kev + 2) ^ Dk + 12 * Kev + 16) * (coreT Dk qc + 1) =
      5 * (Kev + 2) ^ Dk * coreT Dk qc + (12 * Kev + 4) * coreT Dk qc + 12 * coreT Dk qc +
        (5 * (Kev + 2) ^ Dk + 12 * Kev + 16) := by ring
  dsimp only [Dk] at hT hmul hpair hsp ⊢
  omega

private theorem memEventKey_pair_len_le {Kev : ℕ} {qc : CoreIn}
    {L : List MemEvent} (hmax : ∀ e ∈ L, (encMemEvent e).length ≤ Kev * coreW qc)
    {p : List Bool × MemEvent}
    (hp : p ∈ L.map fun e => (memEventKey (qc.1.stepBound + 1).size e, e)) :
    (encProd encBits encMemEvent p).length ≤ (3 * Kev + 3) * coreW qc := by
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp
  rw [length_encProd, encBits_apply]
  dsimp only
  have hkl : (memEventKey (qc.1.stepBound + 1).size e).length =
      (qc.1.stepBound + 1).size + (encNat e.addr).length := by
    rw [memEventKey, List.length_append, length_padBits, encNat_apply]
  have := encMemEvent_addr_length_le e
  have := hmax e he
  have := coreW_pos qc
  have : (qc.1.stepBound + 1).size ≤ coreW qc :=
    (Nat.size_le_size (by dsimp only [coreN]; omega : qc.1.stepBound + 1 ≤ coreN qc)).trans
      (by dsimp only [coreW]; omega)
  nlinarith

private theorem core_radixSort_memEvents_inO {D1 Kev : ℕ} (hD1 : 2 ≤ D1) (hKev : 1 ≤ Kev)
    (hbtW : CoreComp (fun qc => (qc.1.stepBound + 1).size) encUnary D1)
    (hw : CoreComp (fun qc => qc.1.w) encNat D1)
    (evFn : CoreIn → List MemEvent) (hev : CoreComp evFn (encList encMemEvent) D1)
    (hlen_ev : ∀ qc, (evFn qc).length ≤ 4 * coreN qc)
    (hmax_ev : ∀ qc, ∀ e ∈ evFn qc, (encMemEvent e).length ≤ Kev * coreW qc) :
    ∃ Dr : ℕ, D1 ≤ Dr ∧
      CoreComp (fun qc => radixSortLSB ((qc.1.stepBound + 1).size + qc.1.w)
          ((evFn qc).map fun e => (memEventKey (qc.1.stepBound + 1).size e, e)))
        (encList (encProd encBits encMemEvent)) Dr := by
  obtain ⟨dk, hkeyed⟩ := core_keyMem_inO hD1 hKev hbtW evFn hev hlen_ev hmax_ev
  have hbt_le : ∀ qc : CoreIn, (qc.1.stepBound + 1).size ≤ coreW qc := fun qc =>
    (Nat.size_le_size (by dsimp only [coreN]; omega : qc.1.stepBound + 1 ≤ coreN qc)).trans
      (by dsimp only [coreW]; omega)
  obtain ⟨db, haddB⟩ := core_poly_of_coreW (core_prod_same hD1 hbtW hw) (K := 4)
    (fun qc => by
      rw [length_encProd, encUnary_apply, List.length_replicate]
      dsimp only
      have := hbt_le qc
      have := core_wLen_le_W qc
      have := coreW_pos qc
      omega)
    (by
      open MultiTapeTM.ComputableInPolyTime in
      exact binary_add.comp ((unary_to_binary.comp (fst encUnary encNat)).prod
        (snd encUnary encNat)))
  obtain ⟨dr, hradix⟩ := computableInO_radixSortLSB (encα := encMemEvent) (encIn := encCoreIn)
    (b := fun qc => (qc.1.stepBound + 1).size + qc.1.w)
    (L := fun qc => (evFn qc).map fun e => (memEventKey (qc.1.stepBound + 1).size e, e))
    (haddB.of_enc_eq (g := fun qc => (qc.1.stepBound + 1).size + qc.1.w) fun _ => rfl)
    hkeyed (M := fun qc => (3 * Kev + 3) * coreW qc)
    fun qc _ hp => memEventKey_pair_len_le (hmax_ev qc) hp
  let Dr := max (max (max D1 dk) db) (dr + 1)
  have hDk_Dr : max D1 dk ≤ Dr := (le_max_left _ _).trans (le_max_left _ _)
  have hD1_Dr : D1 ≤ Dr := (le_max_left D1 dk).trans hDk_Dr
  have hDr2 : 2 ≤ Dr := hD1.trans hD1_Dr
  have hD1b_Dr : max D1 db ≤ Dr := max_le hD1_Dr ((le_max_right _ _).trans (le_max_left _ _))
  have hdr1_Dr : dr + 1 ≤ Dr := le_max_right _ _
  have hdr_Dr : dr ≤ Dr := (Nat.le_succ _).trans hdr1_Dr
  let M := 16 * (3 * Kev + 6) ^ Dr + 32 * Kev + 128
  suffices hbd : ∀ qc, _ ∧ _ from
    ⟨Dr, hD1_Dr, hradix.weaken ⟨M, fun qc => (hbd qc).1⟩ ⟨M, fun qc => (hbd qc).2⟩⟩
  intro qc
  dsimp only [M]
  have h1W := coreW_pos qc
  have h1N := coreN_pos qc
  have hbt := hbt_le qc
  have hbw : (qc.1.stepBound + 1).size + qc.1.w + 1 ≤ 2 * coreW qc := by
    dsimp only [coreW] at hbt ⊢
    omega
  have hsz_bw : (encNat ((qc.1.stepBound + 1).size + qc.1.w)).length ≤ 2 * coreW qc := by
    rw [length_encNat_eq_size]
    exact (Nat.size_le_self _).trans (by omega)
  have hpow := coreW_pow_le (c := 3 * Kev + 6) (D := dr) (by omega) le_rfl
    (show (encNat ((qc.1.stepBound + 1).size + qc.1.w)).length +
      (3 * Kev + 3) * coreW qc + 1 ≤ (3 * Kev + 6) * coreW qc by nlinarith)
  have hNW := coreNW_le_coreT (D := Dr) (by omega) qc
  have hKdr : (3 * Kev + 6) ^ dr ≤ (3 * Kev + 6) ^ Dr := Nat.pow_le_pow_right (by omega) hdr_Dr
  have hlen5 : (evFn qc).length + 1 ≤ 5 * coreN qc := by
    have := hlen_ev qc
    omega
  have h1 : ((evFn qc).length + 1) * ((encNat ((qc.1.stepBound + 1).size + qc.1.w)).length +
      (3 * Kev + 3) * coreW qc + 1) ^ dr + 1 ≤
      6 * ((3 * Kev + 6) ^ dr * (coreN qc * (coreW qc) ^ dr)) := by
    have := Nat.mul_pos (Nat.one_le_pow dr (3 * Kev + 6) (by omega))
      (Nat.mul_pos h1N (Nat.one_le_pow dr (coreW qc) h1W))
    have := Nat.add_le_add_right (Nat.mul_le_mul hlen5 hpow) 1
    nlinarith
  have hrad1 : ((qc.1.stepBound + 1).size + qc.1.w + 1) *
      (((evFn qc).length + 1) * ((encNat ((qc.1.stepBound + 1).size + qc.1.w)).length +
        (3 * Kev + 3) * coreW qc + 1) ^ dr + 1) ≤ 12 * ((3 * Kev + 6) ^ Dr * coreT Dr qc) :=
    ((Nat.mul_le_mul hbw h1).trans_eq (by rw [pow_succ']; ring :
      2 * coreW qc * (6 * ((3 * Kev + 6) ^ dr * (coreN qc * (coreW qc) ^ dr))) =
        12 * ((3 * Kev + 6) ^ dr * (coreN qc * (coreW qc) ^ (dr + 1))))).trans
      (Nat.mul_le_mul_left 12 (Nat.mul_le_mul hKdr ((Nat.mul_le_mul_left _
        (Nat.pow_le_pow_right h1W hdr1_Dr)).trans (Nat.le_add_left _ _))))
  have hrad2 : ((evFn qc).length + 1) * ((3 * Kev + 3) * coreW qc + 1) ≤
      (32 * Kev + 32) * coreT Dr qc :=
    ((Nat.mul_le_mul hlen5 (by nlinarith : (3 * Kev + 3) * coreW qc + 1 ≤
      (4 * Kev + 4) * coreW qc)).trans_eq (by ring : 5 * coreN qc * ((4 * Kev + 4) * coreW qc) =
          (20 * Kev + 20) * (coreN qc * coreW qc))).trans (Nat.mul_le_mul (by omega) hNW)
  have hrad3 := hpow.trans (Nat.mul_le_mul hKdr
    ((Nat.pow_le_pow_right h1W hdr_Dr).trans (coreW_pow_le_coreT qc)))
  have hin : (encCoreIn qc).length ≤ 64 * coreT Dr qc := core_in_le hDr2 qc
  have hT1 := coreT_mono_exp hD1b_Dr qc
  have hTk := coreT_mono_exp hDk_Dr qc
  have hsp : (16 * (3 * Kev + 6) ^ Dr + 32 * Kev + 128) * (coreT Dr qc + 1) =
      16 * ((3 * Kev + 6) ^ Dr * coreT Dr qc) + (32 * Kev + 32) * coreT Dr qc +
        96 * coreT Dr qc + (16 * (3 * Kev + 6) ^ Dr + 32 * Kev + 128) := by ring
  rw [List.length_map]
  exact ⟨by omega, by omega⟩

private theorem core_sortAndCheck_inO {D1 Kev : ℕ} (hD1 : 2 ≤ D1) (hKev : 1 ≤ Kev)
    (hbtW : CoreComp (fun qc => (qc.1.stepBound + 1).size) encUnary D1)
    (hw : CoreComp (fun qc => qc.1.w) encNat D1)
    (evFn : CoreIn → List MemEvent) (hev : CoreComp evFn (encList encMemEvent) D1)
    (hlen_ev : ∀ qc, (evFn qc).length ≤ 4 * coreN qc)
    (hmax_ev : ∀ qc, ∀ e ∈ evFn qc, (encMemEvent e).length ≤ Kev * coreW qc) :
    ∃ Dfinal : ℕ, D1 ≤ Dfinal ∧
      CoreComp (fun qc => checkMemSorted (sortMemEvents (qc.1.stepBound + 1).size qc.1.w (evFn qc)))
        encBool Dfinal := by
  obtain ⟨Dr, hD1_Dr, hradixW⟩ := core_radixSort_memEvents_inO hD1 hKev hbtW hw evFn hev
    hlen_ev hmax_ev
  have hDr2 : 2 ≤ Dr := hD1.trans hD1_Dr
  obtain ⟨du, hsortedW⟩ := core_streamMap_inO (cN := 5) (K := 3 * Kev + 3) (Nat.le_of_succ_le hDr2)
    hradixW
    (Prod.snd : List Bool × MemEvent → MemEvent)
    (MultiTapeTM.ComputableInPolyTime.snd encBits encMemEvent) (fun qc => by
      simp only [radixSortLSB, MultiTapeTM.length_radixStep, List.length_map]
      have := hlen_ev qc
      dsimp only [coreN] at this ⊢
      omega)
    (fun qc _ hp => by
      rw [radixSortLSB, MultiTapeTM.mem_radixStep_iff] at hp
      exact memEventKey_pair_len_le (hmax_ev qc) hp)
  obtain ⟨dc, hchk⟩ := core_checkMemSorted (hDr2.trans (le_max_left Dr du)) hKev
    (hsortedW.of_enc_eq (g := fun qc => sortMemEvents (qc.1.stepBound + 1).size qc.1.w (evFn qc))
      fun _ => rfl)
    (fun qc => by
      simp only [sortMemEvents, radixSortLSB, List.length_map, MultiTapeTM.length_radixStep]
      exact hlen_ev qc)
    (fun qc e he => by
      simp only [sortMemEvents, radixSortLSB, List.mem_map, MultiTapeTM.mem_radixStep_iff] at he
      obtain ⟨_, ⟨e', he', rfl⟩, rfl⟩ := he
      exact hmax_ev qc e' he')
  exact ⟨max (max Dr du) dc, hD1_Dr.trans ((le_max_left Dr du).trans (le_max_left _ _)), hchk⟩

private theorem core_traceMemEvents_inO {r Dct : ℕ} (p : Program .additive r) (hDct2 : 2 ≤ Dct)
    (hsafeSnapsW : CoreComp (coreSafeSnaps p) (encList (encTraceSnap r)) Dct)
    (hsafeSnaps_len : ∀ qc, (coreSafeSnaps p qc).length ≤ qc.1.stepBound)
    (hsafeSnaps_elem : ∀ qc s, s ∈ coreSafeSnaps p qc →
      (encTraceSnap r s).length ≤ coreKsnap p.length r * coreW qc) :
    let Kev := 16 * coreKsnap p.length r + 64
    (∀ qc, (traceMemEvents p (coreSafeSnaps p qc)).length ≤ coreN qc ∧
      ∀ e ∈ traceMemEvents p (coreSafeSnaps p qc), (encMemEvent e).length ≤ Kev * coreW qc) ∧
    ∃ dtr, CoreComp (fun qc => traceMemEvents p (coreSafeSnaps p qc))
      (encList encMemEvent) (max Dct dtr) := by
  intro Kev
  let trNext : TraceEvState r × TraceSnap r → TraceEvState r := fun q =>
    if q.1.started then ⟨true, q.1.idx + 1, q.2⟩ else ⟨true, 0, q.2⟩
  let trEmit : TraceEvState r × TraceSnap r → List MemEvent := fun q =>
    if q.1.started then stepMemEventsAt (q.1.idx + 1) q.1.prev q.2 0 p else []
  have htrNext : TMPoly trNext
      (encProd (encTraceEvState r) (encTraceSnap r)) (encTraceEvState r) := by
    open MultiTapeTM.ComputableInPolyTime in
    have hst := fst (encTraceEvState r) (encTraceSnap r)
    have hcur := snd (encTraceEvState r) (encTraceSnap r)
    exact (encTraceEvState_started_polyTime r hst).ite'
      (encTraceEvState_mk_polyTime r (const true)
        (binary_add' (encTraceEvState_idx_polyTime r hst) (const 1)) hcur)
      (encTraceEvState_mk_polyTime r (const true) (const 0) hcur)
  have htrEmit : TMPoly trEmit
      (encProd (encTraceEvState r) (encTraceSnap r)) (encList encMemEvent) := by
    open MultiTapeTM.ComputableInPolyTime in
    have hst := fst (encTraceEvState r) (encTraceSnap r)
    have hcur := snd (encTraceEvState r) (encTraceSnap r)
    exact (encTraceEvState_started_polyTime r hst).ite'
      ((stepMemEventsAt_polyTime 0 p).comp
        ((binary_add' (encTraceEvState_idx_polyTime r hst) (const 1)).prod
          ((encTraceEvState_prev_polyTime r hst).prod hcur))) (const [])
  have htrRun : ∀ (st : TraceEvState r) (snaps : List (TraceSnap r)),
      traceMemEventsAux p st.started st.idx st.prev snaps = streamRun trNext trEmit st snaps := by
    intro st snaps
    induction snaps generalizing st with
    | nil => rfl
    | cons cur _ ih =>
      rcases st with ⟨started, idx, prev⟩
      cases started
      · simp only [traceMemEventsAux, streamRun, trEmit, trNext, Bool.false_eq_true, ↓reduceIte,
          List.nil_append]
        exact ih ⟨true, 0, cur⟩
      · simp only [traceMemEventsAux, streamRun, trEmit, trNext, ↓reduceIte]
        exact congrArg (_ ++ ·) (ih ⟨true, idx + 1, cur⟩)
  have htrace_bd : ∀ qc, (traceMemEvents p (coreSafeSnaps p qc)).length ≤ coreN qc ∧
      ∀ e ∈ traceMemEvents p (coreSafeSnaps p qc), (encMemEvent e).length ≤ Kev * coreW qc := by
    intro qc
    obtain ⟨hl, hm⟩ := traceMemEventsAux_bounds p false 0 (zeroSnap r) (coreSafeSnaps p qc)
    refine ⟨hl.trans ((hsafeSnaps_len qc).trans (by dsimp only [coreN]; omega)), fun e he => ?_⟩
    obtain ⟨h1, h2, h3⟩ := hm e he
    have := length_encMemEvent_le e
    have := core_natLen_le_W (k := e.time) (qc := qc)
      (by have := hsafeSnaps_len qc; dsimp only [coreN]; omega)
    have := listMax_le (hsafeSnaps_elem qc)
    have := length_encTraceSnap_zero r
    have h1W := coreW_pos qc
    have : Kev * coreW qc = 16 * (coreKsnap p.length r * coreW qc) + 64 * coreW qc := by
      dsimp only [Kev]
      ring
    have : r + 4 ≤ coreKsnap p.length r * coreW qc :=
      (by dsimp only [coreKsnap]; nlinarith : r + 4 ≤ coreKsnap p.length r).trans
        (Nat.le_mul_of_pos_right _ h1W)
    omega
  refine ⟨htrace_bd, core_streamFold (cN := 1) (K := coreKsnap p.length r + r + 16)
    (cB := 3 * Kev) hDct2
    (core_const (⟨false, 0, zeroSnap r⟩ : TraceEvState r) hDct2) hsafeSnapsW trNext trEmit
    htrNext htrEmit (fun qc => traceMemEvents p (coreSafeSnaps p qc))
    (fun qc => htrRun ⟨false, 0, zeroSnap r⟩ (coreSafeSnaps p qc))
    (fun qc => by have := hsafeSnaps_len qc; dsimp only [coreN]; omega)
    (fun qc j _ => by
      let s0 : TraceEvState r := ⟨false, 0, zeroSnap r⟩
      obtain ⟨hi, hp⟩ := streamState_inv_exact (P := fun (s : TraceEvState r) (k : ℕ) =>
          s.idx ≤ k ∧ (s.prev = zeroSnap r ∨ s.prev ∈ coreSafeSnaps p qc))
        (Q := fun a => a ∈ coreSafeSnaps p qc) (next := trNext) (s := s0)
        (xs := coreSafeSnaps p qc) ⟨le_rfl, Or.inl rfl⟩ (fun _ ha => ha)
        (fun s a _ ⟨hi, _⟩ ha => by
          dsimp only [trNext]
          split_ifs
          · exact ⟨by dsimp only; omega, Or.inr ha⟩
          · exact ⟨Nat.zero_le _, Or.inr ha⟩) j
      rw [encTraceEvState_apply, encTraceEvStateFields, length_encProd, length_encProd]
      have hb := encBool_length_le_two (streamState s0 trNext (coreSafeSnaps p qc) j).started
      have hidx := core_natLen_le_W (k := (streamState s0 trNext (coreSafeSnaps p qc) j).idx)
        (qc := qc) ((hi.trans (Nat.min_le_right _ _)).trans
          ((hsafeSnaps_len qc).trans (by dsimp only [coreN]; omega)))
      have h1W := coreW_pos qc
      have hplen : (encTraceSnap r (streamState s0 trNext (coreSafeSnaps p qc) j).prev).length ≤
          (coreKsnap p.length r + r + 4) * coreW qc :=
        hp.elim (fun h => by rw [h]; have := length_encTraceSnap_zero r; nlinarith)
          (fun h => by have := hsafeSnaps_elem qc _ h; nlinarith)
      have : (coreKsnap p.length r + r + 16) * coreW qc =
          (coreKsnap p.length r + r + 4) * coreW qc + 12 * coreW qc := by ring
      dsimp only [s0] at hb hidx hplen ⊢
      omega)
    (fun qc s hs => (hsafeSnaps_elem qc s hs).trans (Nat.mul_le_mul_right _ (by omega)))
    (fun qc => by
      have := coreW_pos qc
      have : 1 ≤ Kev := by dsimp only [Kev]; omega
      exact ((length_encList_le encMemEvent _ (htrace_bd qc).2).trans
        (Nat.mul_le_mul (htrace_bd qc).1
          (by nlinarith : 2 * (Kev * coreW qc) + 1 ≤ 3 * Kev * coreW qc))).trans_eq (by ring))⟩

private theorem core_outChecks_inO {r Dct : ℕ} (p : Program .additive r) (hDct2 : 2 ≤ Dct)
    (hw : CoreComp (fun qc => qc.1.w) encNat Dct)
    (hvW : CoreComp (fun qc => (coreHaltFn p qc).getD 0) encNat Dct)
    (houtVal : CoreComp (fun qc => qc.1.outSpec.getLeft?.getD 0) encNat Dct)
    (hlenInpW : CoreComp (fun qc => qc.1.input.length) encNat Dct)
    (hlenOutW : CoreComp (fun qc => (qc.1.outSpec.getRight?.getD []).length) encNat Dct)
    (hv_len : ∀ qc, (encNat ((coreHaltFn p qc).getD 0)).length ≤
      (coreKsnap p.length r + 1) * coreW qc)
    (hol_len : ∀ qc : CoreIn, (qc.1.outSpec.getRight?.getD []).length + 1 ≤ coreN qc) :
    ∃ d : ℕ,
      CoreComp (fun qc => decide (Fits qc.1.w qc.1.input.length)) encBool (max Dct d) ∧
      CoreComp (fun qc => decide ((coreHaltFn p qc).getD 0 = qc.1.outSpec.getLeft?.getD 0))
        encBool (max Dct d) ∧
      CoreComp (fun qc => decide (Fits qc.1.w
        ((coreHaltFn p qc).getD 0 + (qc.1.outSpec.getRight?.getD []).length)))
        encBool (max Dct d) := by
  obtain ⟨dfit, hfitIn0⟩ := core_poly_of_coreW (core_prod_same hDct2 hw hlenInpW) (K := 4)
    (fun qc => by
      rw [length_encProd]
      dsimp only [Function.comp_apply]
      have := core_wLen_le_W qc
      have := core_natLen_le_W (qc := qc)
        (show qc.1.input.length ≤ coreN qc by dsimp [coreN]; omega)
      have := coreW_pos qc
      omega)
    (nat_fits_polyTime (MultiTapeTM.ComputableInPolyTime.fst encNat encNat)
      (MultiTapeTM.ComputableInPolyTime.snd encNat encNat))
  obtain ⟨deq, hleftCond0⟩ := core_poly_of_coreW (core_prod_same hDct2 hvW houtVal)
    (K := 2 * coreKsnap p.length r + 8) (fun ⟨⟨w, inp, sb, os⟩, cert⟩ => by
      rw [length_encProd]
      dsimp only [Function.comp_apply]
      have := hv_len (⟨w, inp, sb, os⟩, cert)
      have : (encNat (os.getLeft?.getD 0)).length ≤ coreW (⟨w, inp, sb, os⟩, cert) := by
        cases os with
        | inr _ => simp
        | inl _ =>
          dsimp only [coreW, outSpecMaxBits]
          simp
          omega
      have := coreW_pos (⟨w, inp, sb, os⟩, cert)
      nlinarith)
    (by
      open MultiTapeTM.ComputableInPolyTime in
      exact decide_eq' (fst encNat encNat) (snd encNat encNat))
  obtain ⟨drc, hrightCond0⟩ := core_poly_of_coreW
    (core_prod_same hDct2 hw (core_prod_same hDct2 hvW hlenOutW))
    (K := 4 * coreKsnap p.length r + 16) (fun qc => by
      rw [length_encProd, length_encProd]
      dsimp only [Function.comp_apply]
      have := core_wLen_le_W qc
      have := hv_len qc
      have := core_natLen_le_W (qc := qc) ((Nat.le_succ _).trans (hol_len qc))
      have := coreW_pos qc
      nlinarith)
    (nat_fits_polyTime (MultiTapeTM.ComputableInPolyTime.fst encNat (encProd encNat encNat))
      (MultiTapeTM.ComputableInPolyTime.binary_add.comp
        (MultiTapeTM.ComputableInPolyTime.snd encNat (encProd encNat encNat))))
  let d := max (max dfit deq) drc
  exact ⟨d,
    core_lift (max_le_max_left Dct ((le_max_left _ _).trans (le_max_left _ _))) hfitIn0,
    core_lift (max_le_max_left Dct ((le_max_right _ _).trans (le_max_left _ _))) hleftCond0,
    core_lift (max_le_max_left Dct (le_max_right _ _)) hrightCond0⟩

private theorem core_allMemEvents_inO {r : ℕ} (p : Program .additive r) {Dl : ℕ} (hDl2 : 2 ≤ Dl)
    (hinp : CoreComp (fun qc => qc.1.input) (encList encNat) Dl)
    (hlenInp : CoreComp (fun qc => qc.1.input.length) encNat Dl)
    (hisLeft : CoreComp (fun qc => qc.1.outSpec.isLeft) encBool Dl)
    (houtList : CoreComp (fun qc => qc.1.outSpec.getRight?.getD []) (encList encNat) Dl)
    (hlenOut : CoreComp (fun qc => (qc.1.outSpec.getRight?.getD []).length) encNat Dl)
    (hsafeSnaps : CoreComp (coreSafeSnaps p) (encList (encTraceSnap r)) Dl)
    (hsnapsLen : CoreComp (fun qc => (coreSafeSnaps p qc).length) encNat Dl)
    (hvW : CoreComp (fun qc => (coreHaltFn p qc).getD 0) encNat Dl)
    (hsafeSnaps_len : ∀ qc, (coreSafeSnaps p qc).length ≤ qc.1.stepBound)
    (hsafeSnaps_elem : ∀ qc s, s ∈ coreSafeSnaps p qc →
      (encTraceSnap r s).length ≤ coreKsnap p.length r * coreW qc)
    (hv_len : ∀ qc, (encNat ((coreHaltFn p qc).getD 0)).length ≤
      (coreKsnap p.length r + 1) * coreW qc)
    (hol_len : ∀ qc, (qc.1.outSpec.getRight?.getD []).length + 1 ≤ coreN qc)
    (hol_max : ∀ qc, listMax (fun a => (encNat a).length)
      (qc.1.outSpec.getRight?.getD []) ≤ coreW qc) :
    let Kev := 16 * coreKsnap p.length r + 64
    let allEv := fun qc : CoreIn =>
      initMemEvents qc.1.input ++ traceMemEvents p (coreSafeSnaps p qc) ++
      if qc.1.outSpec.isLeft then [] else
        listOutEvents ((coreHaltFn p qc).getD 0) (coreSafeSnaps p qc).length
          (qc.1.outSpec.getRight?.getD [])
    ∃ D1, Dl ≤ D1 ∧ CoreComp allEv (encList encMemEvent) D1 ∧
      (∀ qc, (allEv qc).length ≤ 4 * coreN qc) ∧
      (∀ qc e, e ∈ allEv qc → (encMemEvent e).length ≤ Kev * coreW qc) := by
  dsimp only
  obtain ⟨dmb1, hinitEv0⟩ := core_memBlock_inO (K := 1) (isW := true) hDl2
    (core_const 0 hDl2) (core_const 0 hDl2) hinp hlenInp
    (fun _ => by simp) (fun _ => by simp)
    (fun qc => by dsimp only [Function.comp_apply, coreN]; omega)
    (fun qc => by dsimp only [Function.comp_apply, coreW]; omega)
  obtain ⟨dmb2, hlistOutEv0⟩ := core_memBlock_inO (K := coreKsnap p.length r + 1) (isW := false)
    hDl2 hvW hsnapsLen houtList hlenOut hv_len
    (fun qc => core_natLen_le_W (by have := hsafeSnaps_len qc; dsimp only [coreN]; omega))
    hol_len hol_max
  obtain ⟨htrace_bd, dtr, htraceEv0⟩ := core_traceMemEvents_inO p hDl2 hsafeSnaps
    hsafeSnaps_len hsafeSnaps_elem
  let D1 := max Dl (max dmb1 (max dmb2 dtr))
  have hD1_ge2 : 2 ≤ D1 := hDl2.trans (le_max_left _ _)
  have hextraEvW := core_ite hD1_ge2 (core_lift (le_max_left _ _) hisLeft) (core_const [] hD1_ge2)
    (core_lift (D := D1) (by omega) hlistOutEv0)
  have hevAllW : CoreComp (fun qc =>
        initMemEvents qc.1.input ++ traceMemEvents p (coreSafeSnaps p qc) ++
        if qc.1.outSpec.isLeft then [] else
          listOutEvents ((coreHaltFn p qc).getD 0) (coreSafeSnaps p qc).length
            (qc.1.outSpec.getRight?.getD [])) (encList encMemEvent) D1 :=
    (((core_lift (D := D1) (by omega) hinitEv0).append
      (core_lift (D := D1) (by omega) htraceEv0) fun _ => encList_append _ _ _).append hextraEvW
      fun _ => encList_append _ _ _).weaken_same 4 fun _ => by omega
  let Kev := 16 * coreKsnap p.length r + 64
  have hinit_bd := fun qc => memBlockEvents_encLen_le (K := coreKsnap p.length r + 1) (isW := true)
    (base := 0) (time := 0) (xs := qc.1.input) (qc := qc) (by simp) (by simp)
    (by dsimp only [coreN]; omega) (by dsimp only [coreW]; omega)
  have hlo_bd := fun qc => memBlockEvents_encLen_le (K := coreKsnap p.length r + 1) (isW := false)
    (base := (coreHaltFn p qc).getD 0) (time := (coreSafeSnaps p qc).length)
    (xs := qc.1.outSpec.getRight?.getD []) (qc := qc) (hv_len qc)
    (core_natLen_le_W (by have := hsafeSnaps_len qc; dsimp only [coreN]; omega))
    (hol_len qc) (hol_max qc)
  refine ⟨D1, le_max_left _ _, hevAllW, fun qc => ?_, fun qc e he => ?_⟩
  · rw [List.length_append, List.length_append]
    have := (hinit_bd qc).1
    have := (htrace_bd qc).1
    have := (hlo_bd qc).1
    split_ifs
    · simp only [List.length_nil]
      dsimp only [initMemEvents] at *
      omega
    · dsimp only [initMemEvents, listOutEvents] at *
      omega
  · have hKev_ge : (4 * (coreKsnap p.length r + 1) + 40) * coreW qc ≤ Kev * coreW qc :=
      Nat.mul_le_mul_right _ (by dsimp only [Kev]; omega)
    rw [List.mem_append, List.mem_append] at he
    rcases he with (he | he) | he
    · exact ((hinit_bd qc).2 e he).trans hKev_ge
    · exact (htrace_bd qc).2 e he
    · split_ifs at he with hL
      · simp at he
      · exact ((hlo_bd qc).2 e he).trans hKev_ge

private theorem computableInO_verifyAdditiveCore {r : ℕ} (p : Program .additive r) :
    ∃ d, CoreComp (fun qc =>
        verifyAdditiveCore p qc.1.w qc.1.input qc.1.stepBound qc.1.outSpec qc.2) encBool d := by
  have hq := MultiTapeTM.ComputableInOWithOutput.fst encCoreQuery encBits
  have hout0 := encCoreQuery_outSpec_inO.comp_linear hq
  obtain ⟨Dct, hDct2, hpfW, hsafeSnapsW, hhaltW, hsafeSnaps_len, hsafeSnaps_elem, hv_len⟩ :=
    core_pre_snaps_halt p
  have hw := core_of_linear (encCoreQuery_w_inO.comp_linear hq) hDct2
  have hinp := core_of_linear (encCoreQuery_input_inO.comp_linear hq) hDct2
  have hsb := core_of_linear (encCoreQuery_stepBound_inO.comp_linear hq) hDct2
  have hisLeft := core_of_linear
    ((MultiTapeTM.ComputableInOWithOutput.isLeft_deg encNat (encList encNat)).inO_one.comp_linear
      hout0) hDct2
  have houtVal := core_of_linear (MultiTapeTM.ComputableInOWithOutput.optionGetD 0
    ((MultiTapeTM.ComputableInOWithOutput.getLeft? encNat (encList encNat)).comp_linear hout0))
      hDct2
  have houtList := core_of_linear (MultiTapeTM.ComputableInOWithOutput.optionGetD ([] : List ℕ)
    ((MultiTapeTM.ComputableInOWithOutput.getRight? encNat (encList encNat)).comp_linear hout0))
      hDct2
  have hvW := MultiTapeTM.ComputableInOWithOutput.optionGetD 0 hhaltW
  have hol_len : ∀ qc : CoreIn,
      (qc.1.outSpec.getRight?.getD []).length + 1 ≤ coreN qc := fun ⟨⟨_, _, _, os⟩, _⟩ => by
    cases os <;> simp [outSpecLen, coreN]
    omega
  have hol_max : ∀ qc : CoreIn,
      listMax (fun a => (encNat a).length) (qc.1.outSpec.getRight?.getD []) ≤ coreW qc :=
    fun ⟨⟨_, _, _, os⟩, _⟩ => by
      cases os with
      | inl _ => simp [listMax]
      | inr _ =>
        dsimp only [coreW, outSpecMaxBits]
        simp
        omega
  obtain ⟨dl1, hlenInp0⟩ := core_listLength (K := 1) hDct2 hinp
    (fun qc => by dsimp only [Function.comp_apply, coreN]; omega)
    (fun qc a ha => by
      dsimp only [Function.comp_apply] at ha
      have := le_listMax (f := fun x => (encNat x).length) ha
      dsimp only [coreW]
      omega)
  obtain ⟨dl2, hlenOut0⟩ := core_listLength (K := 1) hDct2 houtList hol_len
    (fun qc a ha => by
      simpa only [one_mul] using
        (le_listMax (f := fun x => (encNat x).length) ha).trans (hol_max qc))
  obtain ⟨dl3, hsnapsLen0⟩ := core_listLength (K := coreKsnap p.length r) hDct2
    hsafeSnapsW
    (fun qc => by have := hsafeSnaps_len qc; dsimp only [coreN]; omega) hsafeSnaps_elem
  let Dl := max (max Dct dl1) (max dl2 dl3)
  have hDct_l : Dct ≤ Dl := (le_max_left _ _).trans (le_max_left _ _)
  have hDl2 : 2 ≤ Dl := hDct2.trans hDct_l
  have hlenInpW := core_lift (D := Dl) (le_max_left _ _) hlenInp0
  have hlenOutW := core_lift (D := Dl) (max_le hDct_l ((le_max_left _ _).trans (le_max_right _ _)))
    hlenOut0
  have hsnapsLenW := core_lift (D := Dl)
    (max_le hDct_l ((le_max_right _ _).trans (le_max_right _ _))) hsnapsLen0
  obtain ⟨dbt, hbtW0⟩ := core_poly_of_coreW (core_lift hDct_l hsb) (K := 1)
    (fun qc => by simpa using core_natLen_le_W (qc := qc) (by dsimp only [coreN]; omega))
    (by open MultiTapeTM.ComputableInPolyTime in exact binary_size.comp (binary_add' id' (const 1)))
  obtain ⟨dEv, hDl_ev, hevAll0, hev_len, hev_elem⟩ := core_allMemEvents_inO p hDl2
    (core_lift hDct_l hinp) hlenInpW (core_lift hDct_l hisLeft) (core_lift hDct_l houtList)
    hlenOutW (core_lift hDct_l hsafeSnapsW) hsnapsLenW (core_lift hDct_l hvW)
    hsafeSnaps_len hsafeSnaps_elem hv_len hol_len hol_max
  obtain ⟨doc, hfitIn0, hleftCond0, hrightCond0⟩ := core_outChecks_inO p hDl2
    (core_lift hDct_l hw) (core_lift hDct_l hvW) (core_lift hDct_l houtVal) hlenInpW hlenOutW
    hv_len hol_len
  let D1 := max dEv (max dbt doc)
  have hDct1 : Dct ≤ D1 := hDct_l.trans (hDl_ev.trans (le_max_left _ _))
  have hD1_ge2 : 2 ≤ D1 := hDct2.trans hDct1
  obtain ⟨Dfinal, hD1_fin, hsortAll⟩ := core_sortAndCheck_inO hD1_ge2
    (show 1 ≤ 16 * coreKsnap p.length r + 64 by omega)
    (core_lift (by omega) hbtW0) (core_lift hDct1 hw) _ (core_lift (le_max_left _ _) hevAll0)
    hev_len hev_elem
  have hDf2 : 2 ≤ Dfinal := hD1_ge2.trans hD1_fin
  have hDctF : Dct ≤ Dfinal := hDct1.trans hD1_fin
  have hcf := core_const (encA := encBool) false hDf2
  have hfull := core_ite hDf2 (core_lift hDctF hpfW)
    (core_ite hDf2 (core_lift (by omega) hfitIn0)
      (core_ite hDf2 (core_lift hDctF (MultiTapeTM.ComputableInOWithOutput.optionIsSome hhaltW))
        (core_ite hDf2 (core_lift hDctF hisLeft)
          (core_ite hDf2 (core_lift (by omega) hleftCond0) hsortAll hcf)
          (core_ite hDf2 (core_lift (by omega) hrightCond0) hsortAll hcf)) hcf) hcf) hcf
  refine ⟨Dfinal, hfull.of_enc_eq (g := fun qc : CoreIn =>
      verifyAdditiveCore p qc.1.w qc.1.input qc.1.stepBound qc.1.outSpec qc.2) fun qc => ?_⟩
  congr 1
  rcases qc with ⟨⟨w, inp, sb, os⟩, cert⟩
  unfold verifyAdditiveCore
  dsimp only [Function.comp_apply, corePrePred, coreSafeSnaps, coreHaltFn]
  by_cases hp : prefilterFrames (additiveTraceSnapBound p.length r w) sb (undelimit cert) = true
  · simp only [hp, ↓reduceIte]
    by_cases hf : decide (Fits w inp.length) = true
    · simp only [hf, ↓reduceIte]
      cases hchk : checkTraceAndHalt p w sb ((frames (undelimit cert)).map (decodeTraceSnap r)) with
      | none => simp
      | some v =>
        cases os <;> simp [initMemEvents, listOutEvents] <;> rfl
    · simp [hf]
  · simp [hp]

private theorem core_of_query_inO {Q : Type} {encQ : Q ↪ List Bool}
    {r : ℕ} (p : Program .additive r) (toCore : Q × List Bool → CoreQuery × List Bool)
    (htoCore : TMCompO toCore (encProd encQ encBits)
      (encProd encCoreQuery encBits) (fun qc => (encProd encQ encBits qc).length)
      (fun qc => (encProd encQ encBits qc).length))
    (hlen : ∀ qc, (encProd encQ encBits qc).length ≤
      2 * (encProd encCoreQuery encBits (toCore qc)).length + 8)
    (g : Q × List Bool → Bool)
    (hg : ∀ qc, g qc = verifyAdditiveCore p (toCore qc).1.w (toCore qc).1.input
      (toCore qc).1.stepBound (toCore qc).1.outSpec (toCore qc).2) :
    ∃ d, TMCompO g (encProd encQ encBits) encBool
      (fun qc => coreT d (toCore qc)) (fun qc => coreT d (toCore qc)) := by
  obtain ⟨d, hcore⟩ := computableInO_verifyAdditiveCore p
  refine ⟨max d 2, ((hcore.comp htoCore).of_enc_eq (g := g)
    fun qc => congrArg encBool (hg qc)).weaken_same 256 fun qc => ?_⟩
  have := hlen qc
  have := length_encCoreIn_le (toCore qc)
  have := coreT_mono_exp (le_max_left d 2) (toCore qc)
  have := coreT_mono_exp (le_max_right d 2) (toCore qc)
  omega

/-- **Quasilinear `MultiTapeTM` complexity of `verifyAdditiveExec`.** Runs unconditionally on
every certificate `cert : List Bool` (valid or malformed) in time and space
`O(|cert| · (log(w + stepBound + 2))^d + (|input| + stepBound + 1) · (w + maxBits(input) +
|outVal| + log(|input| + stepBound + 2))^d)`. -/
public theorem computableInO_verifyAdditiveExec {r : ℕ} (p : Program .additive r) :
    ∃ d, MultiTapeTM.ComputableInOWithOutput
      (fun qc : AdditiveExecQuery × List Bool => verifyAdditiveExec p qc.1 qc.2)
      encAdditiveExecQueryCert encBool
      (fun qc => qc.2.length * (Nat.size (qc.1.w + qc.1.stepBound + 1) + 1) ^ d +
        (qc.1.input.length + qc.1.stepBound + 1) *
          (qc.1.w + listMax (fun x => (encNat x).length) qc.1.input + (encNat qc.1.outVal).length +
            Nat.size (qc.1.input.length + qc.1.stepBound + 1) + 1) ^ d)
      (fun qc => qc.2.length * (Nat.size (qc.1.w + qc.1.stepBound + 1) + 1) ^ d +
        (qc.1.input.length + qc.1.stepBound + 1) *
          (qc.1.w + listMax (fun x => (encNat x).length) qc.1.input + (encNat qc.1.outVal).length +
            Nat.size (qc.1.input.length + qc.1.stepBound + 1) + 1) ^ d) := by
  have hq := MultiTapeTM.ComputableInOWithOutput.fst encAdditiveExecQuery encBits
  obtain ⟨d, h⟩ := core_of_query_inO p
    (fun qc : AdditiveExecQuery × List Bool =>
      (⟨qc.1.w, qc.1.input, qc.1.stepBound, .inl qc.1.outVal⟩, qc.2))
    (((encCoreQuery_mk_inO (encAdditiveExecQuery_w_inO.comp_linear hq)
      (encAdditiveExecQuery_input_inO.comp_linear hq)
      (encAdditiveExecQuery_stepBound_inO.comp_linear hq)
      ((MultiTapeTM.ComputableInOWithOutput.inl encNat (encList encNat)).comp_linear
        (encAdditiveExecQuery_outVal_inO.comp_linear hq))).prod
      (MultiTapeTM.ComputableInOWithOutput.snd encAdditiveExecQuery encBits)).weaken_same 8 fun _ =>
        by omega)
    (fun qc => by
      simp only [length_encProd, encAdditiveExecQuery_apply, encAdditiveExecQueryFields,
        encCoreQuery_apply, encCoreQueryFields, MultiTapeTM.encSum_inl, List.length_cons]
      omega)
    (fun qc => verifyAdditiveExec p qc.1 qc.2) (fun qc => verifyAdditiveExec_eq p qc.1 qc.2)
  exact ⟨d, h.weaken_same 1 fun qc => by
    simp only [coreT, coreN, coreW, outSpecLen, outSpecMaxBits, Nat.add_zero]
    omega⟩

/-- **Quasilinear `MultiTapeTM` complexity of `verifyAdditiveExecList`.** Runs unconditionally on
every certificate `cert : List Bool` (valid or malformed) in time and space linear in
`|cert| + |input| + |outList| + stepBound + 1` times `poly(w, maxBits, log(N))`. -/
public theorem computableInO_verifyAdditiveExecList {r : ℕ} (p : Program .additive r) :
    ∃ d, MultiTapeTM.ComputableInOWithOutput
      (fun qc : AdditiveExecListQuery × List Bool => verifyAdditiveExecList p qc.1 qc.2)
      encAdditiveExecListQueryCert encBool
      (fun qc => qc.2.length * (Nat.size (qc.1.w + qc.1.stepBound + 1) + 1) ^ d +
        (qc.1.input.length + qc.1.outList.length + qc.1.stepBound + 1) *
          (qc.1.w + listMax (fun x => (encNat x).length) qc.1.input +
            listMax (fun x => (encNat x).length) qc.1.outList +
            Nat.size (qc.1.input.length + qc.1.outList.length + qc.1.stepBound + 1) + 1) ^ d)
      (fun qc => qc.2.length * (Nat.size (qc.1.w + qc.1.stepBound + 1) + 1) ^ d +
        (qc.1.input.length + qc.1.outList.length + qc.1.stepBound + 1) *
          (qc.1.w + listMax (fun x => (encNat x).length) qc.1.input +
            listMax (fun x => (encNat x).length) qc.1.outList +
            Nat.size (qc.1.input.length + qc.1.outList.length + qc.1.stepBound + 1) + 1) ^ d) := by
  have hq := MultiTapeTM.ComputableInOWithOutput.fst encAdditiveExecListQuery encBits
  obtain ⟨d, h⟩ := core_of_query_inO p
    (fun qc : AdditiveExecListQuery × List Bool =>
      (⟨qc.1.w, qc.1.input, qc.1.stepBound, .inr qc.1.outList⟩, qc.2))
    (((encCoreQuery_mk_inO (encAdditiveExecListQuery_w_inO.comp_linear hq)
      (encAdditiveExecListQuery_input_inO.comp_linear hq)
      (encAdditiveExecListQuery_stepBound_inO.comp_linear hq)
      ((MultiTapeTM.ComputableInOWithOutput.inr encNat (encList encNat)).comp_linear
        (encAdditiveExecListQuery_outList_inO.comp_linear hq))).prod
      (MultiTapeTM.ComputableInOWithOutput.snd encAdditiveExecListQuery encBits)).weaken_same 8
        fun _ => by
        omega)
    (fun qc => by
      simp only [length_encProd, encAdditiveExecListQuery_apply, encAdditiveExecListQueryFields,
        encCoreQuery_apply, encCoreQueryFields, MultiTapeTM.encSum_inr, List.length_cons]
      omega)
    (fun qc => verifyAdditiveExecList p qc.1 qc.2) (fun qc => verifyAdditiveExecList_eq p qc.1 qc.2)
  exact ⟨d, h.weaken_same 1 fun qc => by
    simp only [coreT, coreN, coreW, outSpecLen, outSpecMaxBits]
    omega⟩

end Cslib.WordRAM
