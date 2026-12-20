/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeDiagonalVerifierColumn
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeDiagonalQuery
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeDiagonalVerifierStages
import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeDiagonalGuardBranch
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Exact verifier decomposition indexed by coefficient queries -/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob

open Turing.SignedReplay.PrivateBatch
open Turing.MultiTapeTM.Universal
open Cslib.WordRAM Cslib.WordRAM.GuessFrame
open Cslib.WordRAM.RegisterTrace.BinaryChoice
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.BlockTables
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock
open NativeBoundary CartierRow
open RecordWords
open CompressorClaims

attribute [local instance] degreeIndexFintype

attribute [local irreducible] BlockTables.widthIteration BlockTables.outputBases

variable {p₀ : ℕ} [Fact p₀.Prime]
  {K D_tab F_e : Type} [Field K] [ScalarIndex K]
  [Fintype D_tab] [DecidableEq D_tab]
  [Field F_e] [Finite F_e] [CharP F_e p₀] [Algebra (ZMod p₀) F_e]
  {T : BlockTables K D_tab} [IndexedTables T] {P : DiagonalMachines T}
  (X : DiagonalInstance (p₀ := p₀) P F_e)

/-- Decompose the verifier at all targets using the prepared layout and the same template
expansion for every source and exponent. -/
theorem diagonal_column_queries (P_loc : Desc) {C e budget hdrBound c_loc d_loc : ℕ}
    (hCircuit : DiagonalEntryCorrect X.B_e X.eAdv X.axes X.u X.S X.H X.W_e X.V_e X.circuit)
    (hscale : X.AtScale C e hdrBound c_loc d_loc budget)
    (ready : X.Prepared hdrBound) :
    let param := counterIndex (X.n * 2) X.sz X.n
    let D := ready.store
    let g := X.eAdv.equations
    let I := Index (Param (X.n * 2) X.sz X.n) (Fin X.a) X.H
    ∀ (advice : I → X.Advice)
      (_hAdvLen : ∀ src, (advice src).length = X.layout.adviceLen)
      (_hAdvAddrs : ∀ src, (advice src).map (·.1.val) = List.range (advice src).length)
      (_hAdvVals : ∀ src, (advice src).map (·.2.val) = description D param src)
      (target : I),
      let startMem := fun j => (description D param target)[j]?.getD 0
      (∑ slots : Fin X.clock → Slot X.wc,
        (verifyJobs X.wc P.program X.clock slots ⟨0, X.regs⟩ startMem).elim 0
          (fun z => (z.accepted X.n.sqrt).elim 0 (privateWeight X.n P_loc))) =
        (if target = X.seed then privateWeight X.n P_loc [] else 0) +
          ∑ pair : I × {m_e : Fin (counterSpan (X.n * 2) X.sz X.n) → Fin (X.colL + 1) //
              InDegree m_e},
            let m_e := fun j => pair.2.val (param j)
            (Nat.card (MatrixEntryChoices X.B_e X.u X.S X.H (polynomialAmbient (∏ l, g l))
              (ambientExponent m_e) pair.1 target) : ℤ) *
              X.queryWeight P_loc (advice pair.1) m_e := by
  intro param D g I advice hAdvLen hAdvAddrs hAdvVals target startMem
  let L := X.layout
  let V := X.wc
  let inp := X.input
  let out := packStaticRegion inp
  let plan := X.plan
  let decode := (chargedDecoder P.v P.eD plan.decoder X.expansion.bound).read
  let rAdm := AdmissionAndDirectory.regs T P.iDec P.tDec P.extraDec
  -- The target description supplies all initial words, including the static region.
  have hStoreLen : D.serialize.length = L.storeLen := ready.store_length
  have hStartRegsEq := diagonalStartRegs_eq D rAdm P.rCartier V X.a X.H X.colL L startMem hStoreLen
  have hStartRaw : ∀ q (hq : q < out.rawWords.length),
      startMem (inp.topPtr + q) = out.rawWords[q] := ready.read_static target
  have hStartMemFit : ∀ j, Fits V (startMem j) := fun j => by
    dsimp only [startMem]
    rw [← hAdvVals target, List.getElem?_map]
    cases (advice target)[j]? with
    | none => exact Nat.two_pow_pos _
    | some x => exact x.2.isLt
  have hRawEndLeBase : inp.topPtr + out.rawWords.length ≤ L.base :=
    (Nat.add_le_add_left ready.rawLength L.topPtr).trans
      (L.topPtr_add_W_pad_le_storeLen.trans L.storeLen_le_base)
  have hRawEndLeCA := hRawEndLeBase.trans (L.base_le_dest.trans L.dest_le_cABase)
  have hTopRawLeTier3 := hRawEndLeCA.trans L.cABase_le_tier3Base
  have hHdrLeCA : L.topPtr + 95 ≤ L.cABase :=
    (packStaticRegion_read inp startMem hStartRaw).hdrEnd.trans hRawEndLeCA
  have hFit20 : Fits V 20 :=
    (by decide : 20 < 2 ^ 40).trans_le (Nat.pow_le_pow_right (by decide) hscale.word)
  have hFitRecsEnd : Fits V L.arenaBase := ready.run.arenaEnd.of_le (Nat.le_add_right ..)
  have hFitTier3 : Fits V L.tier3Base := hFitRecsEnd.of_le L.tier3Base_le_arenaBase
  have hFitCA : Fits V L.cABase := hFitTier3.of_le L.cABase_le_tier3Base
  have hFitCBEnd : Fits V (L.cBBase + L.guardBits) :=
    hFitTier3.of_le (L.cBBase_add_guard_eq_widthBase ▸ L.widthBase_le_tier3Base)
  have hFitCAEnd : Fits V (L.cABase + L.Kcard * L.J) :=
    hFitCBEnd.of_le (L.cABase_add_KJ_eq_cBBase ▸ Nat.le_add_right _ _)
  -- The same decoder determines admission, the layout number and every job.
  let guardBits := guardBitCount L.G L.outB T.degree X.r L.qDir X.Rc
  let bits := flatAdmitBits L.G L.outB T.degree X.r L.qDir X.Rc
  let directory := flatDirectoryRec L.G L.outB T.degree X.r L.qDir X.Rc
  let guardOK : (Fin guardBits → BitString 1) → Prop :=
    fun cB => (decode (bits cB)).isSome ∧ DirectoryTape.PubOK (directory cB)
  let lamIdxCB := fun cB => (decode (bits cB)).elim 0 fun idx =>
    BitString.lsbValue (layoutBits (plan.paths idx).layouts)
  let segsFn (src : I) (m_e : Param (X.n * 2) X.sz X.n → Fin (X.colL + 1))
      (cA : Fin (ScalarIndex.size K * L.J) → BitString X.m.log2)
      (cB : Fin guardBits → BitString 1) :=
    let i := decode (bits cB)
    List.ofFn (X.queryJob (advice src) m_e (i.elim [] fun j => (plan.paths j).layouts)
      (decodedLevel T P.v X.hhigh X.template.width i) (bits cB) (directory cB) cA)
  let cardFn (src : I) (m_e : Param (X.n * 2) X.sz X.n → Fin (X.colL + 1)) : ℕ :=
    Nat.card (MatrixEntryChoices X.B_e X.u X.S X.H (polynomialAmbient (∏ l, g l))
      (ambientExponent m_e) src target)
  let R_cartier := (L.h + 1) * (X.b_e * Nat.clog 2 p₀) + Nat.clog 2 p₀
  have hValid := X.valid rAdm P.rCartier X.input
  dsimp only at hValid
  rw [X.install_input] at hValid
  obtain ⟨spec, hEval, hExtra, hReady⟩ :=
    hValid rfl hFitCAEnd (hFitCA.of_le hRawEndLeCA)
  have hTcfgCA : out.tcfg.cABase = L.cABase := rfl
  have hTcfgCB : out.tcfg.cBBase = L.cBBase := rfl
  have hCopy := L.copyLayout_eq D hStoreLen
  have hHdr12 : L.topPtr + 12 + 13 ≤ L.cABase := by
    rw [Nat.add_assoc]
    exact (Nat.add_le_add_left (by decide : 12 + 13 ≤ 95) _).trans hHdrLeCA
  unfold DiagonalInstance.queryWeight
  rw [← hEval, show X.regs = _ from hStartRegsEq.symm]
  refine LocalGuardTail.completed_local_guard_job_column
    (w := V) (h := L.h) (b := X.a) (H := X.H) (L := X.colL)
    (topPtr := L.topPtr) (n := X.n) (J := L.J) (digits := X.m.log2) (guardBits := guardBits)
    (admT := X.admissionTime) (gatherT := X.gather hdrBound) (issueBound := X.issue hdrBound)
    (entryT := X.entryTime) (R := R_cartier) (reserved := L.copyLayout.activeWords)
    (clock := X.clock) D param target X.seed 0 L.base L.dest L.targetBase L.seedBase startMem
    (AdmissionAndDirectory.code T P.eD P.prep P.shrink) (admInReg T P.iDec P.tDec P.extraDec)
    (AdmissionAndDirectory.hi T P.iDec P.tDec P.extraDec AdmissionAndDirectory.pOkOut)
    (AdmissionAndDirectory.hi T P.iDec P.tDec P.extraDec AdmissionAndDirectory.pLamOut)
    (admInReg_injective T P.iDec P.tDec P.extraDec) P.cartierCode P.cartierCfgReg P.cartierOut
    P_loc out.tcfg out.acfg spec guardOK lamIdxCB segsFn cardFn
    ready.height ready.dimension ready.column
    (by rw [hCopy]; exact L.copyLayout_valid V hFitCA)
    (hFitCA.of_le ((Nat.le_add_right L.topPtr 95).trans hHdrLeCA)) hStartMemFit
    (by rw [Nat.zero_add, hStoreLen]; exact le_rfl)
    (fun j _ => by rw [Nat.zero_add])
    (hFitCA.of_le (L.base_le_dest.trans L.dest_le_cABase))
    (hFitCA.of_le ((Nat.le_add_right _ _).trans
      (L.storeLen_le_base.trans (L.base_le_dest.trans L.dest_le_cABase))))
    (fun j => by
      dsimp only [startMem, DiagonalLayout.targetBase]
      rw [← hStoreLen]
      exact diagonalStore_read_target X.n X.R X.sz X.colL P.program ready.words param
        X.seed target X.B_e X.eAdv j)
    (fun j => by
      dsimp only [startMem, DiagonalLayout.seedBase]
      change (description D param target)[diagonalWordsPtr P.program + X.pad + j.val]?.getD 0 = _
      rw [← ready.words_length]
      exact diagonalStore_read_seed X.n X.R X.sz X.colL P.program ready.words param
        X.seed target X.B_e X.eAdv j)
    (by rw [hCopy, hExtra]; exact ready.run.time)
    rfl rfl hscale.digits rfl ((by decide : 1 ≤ 40).trans hscale.word)
    rfl rfl (Nat.mul_pos hscale.layout.outputs (Nat.two_pow_pos _))
    ((Nat.add_le_add_left (by decide : 12 ≤ 95) _).trans hHdrLeCA)
    hHdr12 le_rfl (hFit20.of_le (by decide))
    (hFitCA.of_le ((Nat.add_le_add_left (by decide : 11 ≤ 95) _).trans hHdrLeCA))
    (hFitCA.of_le hHdr12) hFitCAEnd hFitCBEnd hFitRecsEnd ?_
  · -- Check the suffix for each valid source and exponent.
    intro raw good y chosen m_e hPrep
    obtain ⟨hYAgreeBase, hYMemFit, hBoxY, hsource⟩ :=
      verifier_prep_reads D param target chosen.1 m_e L startMem y raw (advice chosen.1)
        rfl hStoreLen hStartMemFit (hAdvLen chosen.1) (hAdvVals chosen.1) hPrep
    -- All subsequent stages preserve the static prefix below the first guess tape.
    have hReadOfCA {mem : ℕ → ℕ} (hAg : ∀ q < L.cABase, mem q = y.mem q) :
        StaticRegionRead inp mem :=
      packStaticRegion_read_of_agree inp hStartRaw fun q _ hq =>
        (hAg q (hq.trans_le hRawEndLeCA)).trans (hYAgreeBase q (hq.trans_le hRawEndLeBase))
    have hCartierAt := X.verifier_cartier hCircuit ready chosen.1 target m_e hTopRawLeTier3
      (hFit20.of_le (by decide)) hBoxY hReadOfCA
    have hReadY := hReadOfCA (mem := y.mem) fun _ _ => rfl
    refine ⟨hReadY.tcfgStored, hReadY.acfgStored, ?_⟩
    let u0 : Data P.rCartier :=
      ⟨fun reg => if reg = P.cartierCfgReg then out.tcfg.cartierCfgPtr else 0, y.mem⟩
    obtain ⟨law₀, _, _, hLaw0Mass⟩ :=
      hCartierAt u0 (fun _ _ => rfl) (by simp [u0, out, inp]) hYMemFit
    refine ⟨fun _ => True, law₀, ?_⟩
    intro cA cB
    let memAB := PackedWords.install
      (PackedWords.install y.mem out.tcfg.cABase cA) out.tcfg.cBBase cB
    have hABAgreeCA : ∀ q < L.cABase, memAB q = y.mem q := fun q hq => by
      dsimp only [memAB]
      rw [hTcfgCB, hTcfgCA,
        PackedWords.install_outside _ _ _ (Or.inl (lt_of_lt_of_le hq L.cABase_le_cBBase)),
        PackedWords.install_outside _ _ _ (Or.inl hq)]
    have hAgreeCA {mem : ℕ → ℕ} (hAg : ∀ q < L.widthBase, mem q = memAB q) :
        ∀ q < L.cABase, mem q = y.mem q := fun q hq =>
      (hAg q (hq.trans_le (L.cABase_le_cBBase.trans L.cBBase_le_widthBase))).trans
        (hABAgreeCA q hq)
    have hMemABFit : ∀ q, Fits V (memAB q) :=
      PackedWords.install_fits ((by decide : 1 ≤ 40).trans hscale.word) _ _ cB
        (PackedWords.install_fits hscale.digits _ _ cA hYMemFit)
    let cAdmit := bits cB
    let dir := directory cB
    obtain ⟨hAdmitMemAB, hDirMemAB, hPayMemAB⟩ :=
      guardTape_reads memAB L.cBBase cB fun i => by
        rw [← hTcfgCB]
        exact PackedWords.install_read _ _ _ i
    have hAdmExec := X.verifier_admission hscale ready memAB cAdmit dir hTopRawLeTier3
      (hReadOfCA hABAgreeCA) hMemABFit hAdmitMemAB hDirMemAB hPayMemAB hFit20
    constructor
    · intro z hzMem hzRegs
      obtain ⟨y3, hRun3, hOk3, hAdmit3, hFr3⟩ := hAdmExec z hzMem hzRegs
      refine ⟨y3, hRun3, hOk3, ?_, ?_⟩
      · intro hAd
        obtain ⟨idx, hidx⟩ := Option.isSome_iff_exists.mp hAd.1
        simpa only [lamIdxCB, hidx, Option.elim_some] using (hAdmit3 idx hidx).1
      · exact fun _ => (hReadOfCA (hAgreeCA hFr3)).tcfgStored
    · intro y3 hAd hAdmWitness hGathHdr hGathLam
      obtain ⟨z, hzMem, hzRegs, hAdmRun⟩ := hAdmWitness
      obtain ⟨y3', hRun3', _, hAdmit3', hY3AgreeW⟩ := hAdmExec z hzMem hzRegs
      have hY3Eq : y3.comap (LocalGuardTail.bankAdm rAdm P.rCartier) = y3' := by
        rcases hAdmRun with ⟨_, _, e1⟩
        rcases hRun3' with ⟨_, _, e2⟩
        exact (e1.unique e2).1
      subst y3'
      change ∀ q < L.widthBase, y3.mem q = memAB q at hY3AgreeW
      obtain ⟨idx, hidx⟩ := Option.isSome_iff_exists.mp hAd.1
      let lamFin := planLayoutFin T P.v X.hhigh X.template.width idx
      have hLamVal : lamIdxCB cB = lamFin.val := by
        simp only [lamIdxCB, hidx, Option.elim_some]
        rfl
      have hY3AgreeCA := hAgreeCA hY3AgreeW
      have hRead3 := hReadOfCA hY3AgreeCA
      obtain ⟨hAdvMemY3, hMBaseY3⟩ := hsource _ hY3AgreeCA
      have hClaimsMemY3 : ∀ q : Fin (ScalarIndex.size K * L.J),
          y3.mem (L.cABase + q.val) = (BitString.equivFin X.m.log2 (cA q)).val := fun q => by
        have hltCB : L.cABase + q.val < L.cBBase := Nat.add_lt_add_left q.isLt _
        rw [hY3AgreeW _ (hltCB.trans_le L.cBBase_le_widthBase)]
        dsimp only [memAB]
        rw [hTcfgCB, hTcfgCA, PackedWords.install_outside _ _ _ (Or.inl hltCB)]
        exact PackedWords.install_read y.mem L.cABase cA q
      have hSegsEq : segsFn chosen.1 m_e cA cB =
          List.ofFn (X.queryJob (advice chosen.1) m_e (plan.paths idx).layouts (plan.final idx)
            cAdmit dir cA) := by
        dsimp only [segsFn]
        rw [show decode (bits cB) = some idx from hidx]
        rfl
      obtain ⟨y4, hrun, hlen, hstored, hissue, hcap, hframe⟩ :=
        X.verifier_gather hscale ready (advice chosen.1) (hAdvLen chosen.1) (hAdvAddrs chosen.1)
          m_e idx cAdmit dir cA (segsFn chosen.1 m_e cA cB) hSegsEq y3 memAB hAd.2
          hTopRawLeTier3 hRead3 hMemABFit hY3AgreeW hAdmitMemAB hDirMemAB hPayMemAB
          hAdvMemY3 hMBaseY3 hClaimsMemY3 (hAdmit3' idx hidx).2.1 (hAdmit3' idx hidx).2.2
          hGathHdr (hGathLam.trans hLamVal)
      -- Gathering preserves both the installed claims and the original Cartier input.
      have hAgree4 : ∀ q < L.widthBase, y4.mem q = memAB q := fun q hq =>
        (hframe q (hq.trans_le L.widthBase_le_tier3Base)).trans (hY3AgreeW q hq)
      have hRead4 := hReadOfCA (hAgreeCA hAgree4)
      refine ⟨y4, hrun, hlen, hstored, hissue, hcap, hRead4.tcfgStored, hReady _ hRead4,
        ?_, ?_, ?_⟩
      · intro i
        apply hscale.directory.totals.of_le
        refine (Finset.sum_le_card_nsmul Finset.univ (fun j => (guessedClaims cA j i).val) _
          fun j _ => Nat.le_sub_one_of_lt (guessedClaims cA j i).isLt).trans ?_
        rw [smul_eq_mul, Finset.card_univ, Fintype.card_fin]
        exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      · intro i j
        have hidx : i.val * L.J + j.val < ScalarIndex.size K * L.J := by
          simpa only [finProdFinEquiv_apply_val, Nat.mul_comm, Nat.add_comm] using
            (finProdFinEquiv (i, j)).isLt
        rw [hTcfgCA, Nat.add_assoc]
        exact hAgree4 _ ((Nat.add_lt_add_left hidx L.cABase).trans_le L.cBBase_le_widthBase)
      · intro uData huMem huCfg huFit
        obtain ⟨law, hLaw, hDepth, hMass⟩ := hCartierAt uData (by
          rw [huMem]; exact hAgreeCA hAgree4) huCfg huFit
        have heq : law = law₀ := Cslib.Probability.PMF.ext_bool (hMass.trans hLaw0Mass.symm)
        exact ⟨hLaw.congr_law heq, hDepth, hLaw0Mass⟩

end Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob

end
