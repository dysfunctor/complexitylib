/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeDiagonalGatherCertificate
import CslibFrontier.Foundations.Data.List.OfFn
-- The run unfolds the arena charge and the bit layout of the directory.
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeLocalDirectoryGather
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeLocalEncPrimitives

/-!
# Execution of the admitted branch of the diagonal verifier

`guardTape_reads` splits the installed guard tape into the admission, directory and payload bits.
The public layout fixes the region addresses. At the selected index, the static table
reads and the admitted tape determine the jobs to gather and issue. This module proves
the resulting memory and clock guarantees used by the column proof.
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob

open Turing.MultiTapeTM.Universal
open Cslib.WordRAM
open Cslib.WordRAM.RegisterTrace.Compiler
open Cslib.WordRAM.RegisterTrace.Compiler.PublicCount
open Cslib.WordRAM.RegisterTrace.Jobs
open Cslib.WordRAM.RegisterTrace.Jobs.SegmentIssuer
open Cslib.WordRAM.Probe.NativeTraceCheck
open Cslib.Circuits.Frontier.ShrinkPacking Cslib.Circuits.Frontier.ShrinkPacking.Recipe
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.BlockTables
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock
open RecordWords
open CompressorClaims

private theorem bitString_equivFin_one (b : BitString 1) :
    (BitString.equivFin 1 b).val = (b 0).toNat := by
  rw [show b = fun _ => b 0 from funext fun i => congrArg b (Subsingleton.elim i 0)]
  cases b 0 <;> decide

/-- Read the three slices of the guard tape using the indices from their definitions. -/
theorem guardTape_reads (mem : ℕ → ℕ) (base : ℕ)
    {G outB deg r qDir Rc : ℕ} (cB : Fin (guardBitCount G outB deg r qDir Rc) → BitString 1)
    (hRead : ∀ i : Fin (guardBitCount G outB deg r qDir Rc),
      mem (base + i.val) = (BitString.equivFin 1 (cB i)).val) :
    let cAdmit := flatAdmitBits G outB deg r qDir Rc cB
    let dir := flatDirectoryRec G outB deg r qDir Rc cB
    (∀ q : Fin G, mem (base + q.val) = (cAdmit q).toNat) ∧
    (∀ (a' : BinaryLane.Arc outB deg r) (j : Fin qDir),
      mem (base + G + ((arcNumber outB deg r a').val * qDir + j.val)) =
        (dir.1 a' j).toNat) ∧
    (∀ q : Fin Rc,
      mem (base + G + outB * deg * 2 ^ r * qDir + q.val) = (dir.2 q).toNat) := by
  intro cAdmit dir
  have read (i : Fin (guardBitCount G outB deg r qDir Rc)) :
      mem (base + i.val) = (cB i 0).toNat :=
    (hRead i).trans (bitString_equivFin_one _)
  unfold guardBitCount at read
  refine ⟨fun q => ?_, fun a' j => ?_, fun q => ?_⟩ <;>
    simp only [cAdmit, dir, flatAdmitBits, flatDirectoryRec, flatDirWidths, flatRecPayload,
      ← read, Fin.val_castAdd, Fin.val_natAdd, finProdFinEquiv_apply_val, Nat.add_assoc]
  rw [Nat.mul_comm qDir, Nat.add_comm j.val]

attribute [local instance] degreeIndexFintype
attribute [local irreducible] BlockTables.widthIteration BlockTables.outputBases

variable {p₀ : ℕ} [Fact p₀.Prime]
  {K D_tab F_e : Type} [Field K] [ScalarIndex K]
  [Fintype D_tab] [DecidableEq D_tab]
  [Field F_e] [Finite F_e] [CharP F_e p₀] [Algebra (ZMod p₀) F_e]
  {T : BlockTables K D_tab} [IndexedTables T] {P : DiagonalMachines T}
  (X : DiagonalInstance (p₀ := p₀) P F_e) {C e budget hdrBound c_loc d_loc : ℕ}

private theorem r_le_lanes : X.r ≤ X.lanes := by
  rw [DiagonalInstance.lanes, T.inputLanes_eq]; exact Nat.le_add_left _ _

private theorem cell_lt {a b i j : ℕ} (hi : i < a) (hj : j < b) :
    i * b + j < a * b :=
  (Nat.add_lt_add_left hj _).trans_le
    (Nat.succ_mul i b ▸ Nat.mul_le_mul_right b (Nat.succ_le_of_lt hi))

/-- Read the gather tables at the chosen layout directly from the static region.
Only the directory, payload, and claims depend on the guessed bits. -/
private theorem verifier_gather_spec
    (hscale : X.AtScale C e hdrBound c_loc d_loc budget) (ready : X.Prepared hdrBound)
    (lamFin : Fin X.input.numLayouts) (level : Level X.layout.outB T.degree X.r)
    (cA : Fin (ScalarIndex.size K * X.layout.J) → BitString X.m.log2)
    (dir : DirectoryTape.Rec X.layout.outB T.degree X.r X.layout.qDir X.Rc)
    (wps : Fin X.layout.outB → BitString X.r → List (Option FreeWindowParams))
    (memAB y3Mem : ℕ → ℕ)
    (hend : X.input.topPtr + (packStaticRegion X.input).rawWords.length ≤ X.layout.tier3Base)
    (rd : StaticRegionRead X.input y3Mem)
    (hPubOK : DirectoryTape.PubOK dir)
    (hY3AgreeW : ∀ q < X.layout.widthBase, y3Mem q = memAB q)
    (hMemABFit : ∀ q, Fits X.wc (memAB q)) :
    let L := X.layout
    let inp := X.input
    let out := packStaticRegion inp
    let outB := L.outB
    let wcfg := out.wcfg
    let seeds := inp.seeds lamFin
    (∀ q : Fin (ScalarIndex.size K * L.J),
      y3Mem (L.cABase + q.val) = (BitString.equivFin X.m.log2 (cA q)).val) →
    (∀ (a : BinaryLane.Arc outB T.degree X.r) (j : Fin L.qDir),
      memAB (L.dirBase + ((arcNumber outB T.degree X.r a).val * L.qDir + j.val)) =
        (dir.1 a j).toNat) →
    (∀ q : Fin X.Rc, memAB (L.payBase + q.val) = (dir.2 q).toNat) →
    (∀ q : Fin L.E, y3Mem (L.widthBase + q.val) =
      DirectoryTape.width dir ((arcNumber outB T.degree X.r).symm q)) →
    (∀ q : Fin L.E, y3Mem (L.startBase + q.val) =
      DirectoryTape.start dir ((arcNumber outB T.degree X.r).symm q)) →
    (∀ b, inp.recvs lamFin b = List.ofFn (levelArcEntry level b)) →
    (∀ b s win, some win ∈ wps b s →
      L.winBuf + (eFreeWindowParamsBin win).length ≤ L.laneBuf) →
    (∀ b s, L.laneBuf + (eLocalJobLane ⟨List.replicate (X.lanes - X.r) false ++ List.ofFn s,
      wps b s⟩).length ≤ L.recsBase) →
    (∀ b s, (seeds b).length = (wps b s).length) →
    (∀ b s (i : Fin (wps b s).length),
      WriteLocalJobLane.SeedSpec X.wc (L.topPtr + 48) L.tier3Base L.dest L.winBuf wcfg
        inp.argTbl inp.gateTbl inp.prefBits (BitString.equivFin X.r s).val (X.lanes - X.r)
        y3Mem (seeds b)[i.val]!.1 (seeds b)[i.val]!.2 (wps b s)[i.val]) →
    let pos := positionNumber outB X.r
    let claimsFn (b : Fin outB) (s : BitString X.r) : List ℕ :=
      CompressorClaimRow.words (guessedClaims cA (pos (b, s)))
    let dirBits (eIdx : ℕ) : List Bool :=
      if h : eIdx < outB * T.degree * 2 ^ X.r then
        List.ofFn (dir.1 ((arcNumber outB T.degree X.r).symm ⟨eIdx, h⟩))
      else []
    let payBits (eIdx : ℕ) : List Bool :=
      if h : eIdx < outB * T.degree * 2 ^ X.r then
        DirectoryTape.slice dir ((arcNumber outB T.degree X.r).symm ⟨eIdx, h⟩)
      else []
    let wFn (eIdx : ℕ) : ℕ :=
      if h : eIdx < outB * T.degree * 2 ^ X.r then
        DirectoryTape.width dir ((arcNumber outB T.degree X.r).symm ⟨eIdx, h⟩)
      else 0
    let stFn (eIdx : ℕ) : ℕ :=
      if h : eIdx < outB * T.degree * 2 ^ X.r then
        DirectoryTape.start dir ((arcNumber outB T.degree X.r).symm ⟨eIdx, h⟩)
      else 0
    LocalDirectoryGather.GatherSpec X.wc (L.topPtr + 25) (out.layoutPtrs lamFin) out.gcfg
      wcfg inp.argTbl inp.gateTbl inp.prefBits (out.baseEntries lamFin) (inp.baseObjs lamFin)
      seeds (inp.halos lamFin) (inp.recvs lamFin) wps claimsFn dirBits payBits wFn stFn y3Mem := by
  intro L inp out outB wcfg seeds hClaimsMem hDirMemAB hPayMemAB hWMem3 hStMem3
    hRecvsEq hWinCap hLaneCap hSeedsLen hSeedsSpec
  have hFitTwoH := ready.literals.lanes
  have hFitRecsEnd : Fits X.wc L.arenaBase := ready.run.arenaEnd.of_le (Nat.le_add_right ..)
  let J := L.J
  let pos := positionNumber outB X.r
  have hl := rd.layoutEnd lamFin
  have hHdr : L.topPtr + 95 ≤ L.tier3Base := rd.hdrEnd.trans hend
  have hPosVal (b : Fin outB) (s : BitString X.r) :
      (pos (b, s)).val = b.val * 2 ^ X.r + (BitString.equivFin X.r s).val := by
    simp only [pos, positionNumber, Equiv.trans_apply, Equiv.prodCongr_apply,
      Equiv.refl_apply, Prod.map_apply, finProdFinEquiv_apply_val]
    rw [Nat.mul_comm, Nat.add_comm]
  have hFitTier3 : Fits X.wc L.tier3Base := hFitRecsEnd.of_le L.tier3Base_le_arenaBase
  have hFitCBEnd : Fits X.wc (L.cBBase + L.guardBits) :=
    hFitTier3.of_le (L.cBBase_add_guard_eq_widthBase ▸ L.widthBase_le_tier3Base)
  have hFitCAEnd : Fits X.wc (L.cABase + L.Kcard * L.J) :=
    hFitCBEnd.of_le (L.cABase_add_KJ_eq_cBBase ▸ Nat.le_add_right _ _)
  have hRecvArcLt (b : Fin outB) (s : BitString out.gcfg.rVal)
      (e : ℕ × ℕ) (he : e ∈ inp.recvs lamFin b) :
      e.1 + (e.2 ^^^ (BitString.equivFin out.gcfg.rVal s).val) < outB * T.degree * 2 ^ X.r := by
    obtain ⟨side, rfl⟩ := List.mem_ofFn.mp (hRecvsEq b ▸ he)
    change _ + (_ ^^^ (BitString.equivFin X.r s).val) < _
    rw [← arcNumber_halfArc_eq_xor level b s side]
    exact (arcNumber outB T.degree X.r _).isLt
  have hHalo (b : Fin outB) (s : BitString out.gcfg.rVal)
      (e : ℕ × ℕ × ℕ) (he : e ∈ inp.halos lamFin b) :
      GatherHalo.address out.gcfg.cBBase (BitString.equivFin out.gcfg.rVal s).val e <
        L.widthBase := by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp he
    exact L.cBBase_add_lt_widthBase (orbitHaloEntry_eq P.v P.eD X.hhigh X.Wd b s i ▸
      (orbitEmbedding P.v P.eD (paddedButterflyLevel X.hhigh T.degree) X.Wd (b, s) i).isLt)
  have below {a b : ℕ} (h : a + b ≤ 95) : L.topPtr + a + b ≤ L.tier3Base :=
    (Nat.add_assoc ..).symm ▸ (Nat.add_le_add_left h _).trans hHdr
  have hclaimIdx (b : Fin outB) (s : BitString X.r)
      (i : Fin (CompressorClaimRow.words (guessedClaims cA (pos (b, s)))).length) :
      i.val * J + (pos (b, s)).val < ScalarIndex.size K * J :=
    cell_lt (by simpa only [CompressorClaimRow.words_length] using i.isLt) (pos (b, s)).isLt
  have hFitTwoR := hFitTwoH.of_le (Nat.pow_le_pow_right (by decide) (r_le_lanes X))
  refine
    { twoPow := rfl
      gcfgMem := rd.gcfgMem
      baseMem := rd.layoutBaseMem lamFin
      baseTagLen := packStaticRegion_baseTagLen inp lamFin
      baseTagMem := rd.layoutBaseTagMem lamFin
      midMem := rd.midMem
      postMem := rd.postMem
      wcfgMem := rd.wcfgMem
      twoPowD := rfl
      nPos := lt_of_lt_of_le (by decide) hscale.large
      argLen := (windowLinkRange_eq_findLeafRec P.emit P.addr P.sel P.cmp P.family P.alu
        X.w X.n X.clock P.program 0 P.dst hscale.clockMin ready.writer L.adviceLen 0 0).1
      gateLen := (windowGateRange_eq_findLeafRec P.emit P.addr P.sel P.cmp P.family P.alu
        X.w X.n X.clock P.program 0 P.dst X.checker hscale.clockMin ready.writer
        L.adviceLen X.R 0 0).1
      argMem := rd.argTblMem
      gateMem := rd.gateTblMem
      prefLen := rfl
      prefMem := rd.prefMem
      seedsLen := hSeedsLen
      seedCnt := fun b s =>
        (hSeedsLen b s).symm.trans (packStaticRegion_seedCount inp lamFin b).symm
      seedsMem := rd.layoutSeedsMem lamFin
      seedsSpec := hSeedsSpec
      claimsSpan := fun b s => by
        change (CompressorClaimRow.words (guessedClaims cA (pos (b, s)))).length *
          (outB * 2 ^ X.r) = L.Kcard * L.J
        rw [CompressorClaimRow.words_length]; rfl
      claimsMem := fun b s i => by
        change y3Mem (L.cABase + (b.val * 2 ^ X.r + (BitString.equivFin X.r s).val) +
          i.val * J) = (CompressorClaimRow.words (guessedClaims cA (pos (b, s))))[i.val]'i.isLt
        rw [← hPosVal b s, Nat.add_assoc, Nat.add_comm (pos (b, s)).val,
          hClaimsMem ⟨_, hclaimIdx b s i⟩, CompressorClaimRow.words_get]
        rfl
      claimsFit := fun b s i => by
        rw [CompressorClaimRow.words_get]
        exact lt_of_lt_of_le (guessedClaims cA (pos (b, s)) _).isLt
          (Nat.pow_le_pow_right (by decide) hscale.digits)
      haloLen := packStaticRegion_haloLen inp lamFin
      haloMem := rd.layoutHalosMem lamFin
      haloValFit := fun b s e he => (hY3AgreeW _ (hHalo b s e he)) ▸ hMemABFit _
      recvLen := fun b => by rw [hRecvsEq b, List.length_ofFn]; exact (Nat.two_mul T.degree).symm
      recvMem := rd.layoutRecvsMem lamFin
      dirLen := fun b s e he => by
        dsimp only; rw [dite_eq_left (hRecvArcLt b s e he), List.length_ofFn]; rfl
      payLen := fun b s e he => by
        dsimp only; simp only [dite_eq_left (hRecvArcLt b s e he)]
        exact DirectoryTape.length_slice dir hPubOK _
      dirMem := fun b s e he => by
        have hlt := hRecvArcLt b s e he
        dsimp only; rw [dite_eq_left hlt]; intro j
        have hq : j.val < L.qDir := by simpa only [List.length_ofFn] using j.isLt
        rw [List.getElem_ofFn, Nat.add_assoc]
        have hmem := hDirMemAB ((arcNumber outB T.degree X.r).symm ⟨_, hlt⟩) ⟨j.val, hq⟩
        simp only [Equiv.apply_symm_apply] at hmem
        exact (hY3AgreeW _ (L.dirBase_add_lt_widthBase (cell_lt hlt hq))).trans hmem
      payMem := fun b s e he => by
        have hlt := hRecvArcLt b s e he
        dsimp only; simp only [dite_eq_left hlt]; intro j
        have hjRc : DirectoryTape.start dir ((arcNumber outB T.degree X.r).symm ⟨_, hlt⟩) + j.val <
            X.Rc := Nat.lt_of_lt_of_le
          (Nat.add_lt_add_left ((DirectoryTape.length_slice dir hPubOK _) ▸ j.isLt) _)
          (DirectoryTape.start_add_width_le dir hPubOK _)
        rw [Nat.add_assoc]
        refine (hY3AgreeW _ (L.payBase_add_lt_widthBase hjRc)).trans ?_
        simpa only [DirectoryTape.slice, List.getElem_take, List.getElem_drop,
          List.getElem_ofFn] using hPayMemAB ⟨_, hjRc⟩
      wMem := fun b s e he => by
        dsimp only; rw [dite_eq_left (hRecvArcLt b s e he)]; exact hWMem3 ⟨_, _⟩
      stMem := fun b s e he => by
        dsimp only; rw [dite_eq_left (hRecvArcLt b s e he)]; exact hStMem3 ⟨_, _⟩
      belowHdr := below (a := 25) (b := 23) (by decide)
      belowBaseTbl := hl.1.trans hend
      belowBaseTag := fun b => (hl.2 b).1.trans hend
      belowSeeds := fun b => (hl.2 b).2.1.trans hend
      belowHalo := fun b => (hl.2 b).2.2.1.trans hend
      belowRecv := fun b => (hl.2 b).2.2.2.trans hend
      belowWcfg := below (a := 48) (b := 20) (by decide)
      belowArg := rd.argTblEnd.trans hend
      belowGate := rd.gateTblEnd.trans hend
      belowPref := rd.prefEnd.trans hend
      belowMid := below (a := 90) (b := 2) (by decide)
      belowPost := below (a := 92) (b := 3) le_rfl
      belowClaims := fun b s i => by
        change L.cABase + (b.val * 2 ^ X.r + (BitString.equivFin X.r s).val) + i.val * J <
          L.tier3Base
        rw [← hPosVal b s, Nat.add_assoc, Nat.add_comm (pos (b, s)).val]
        exact (Nat.add_lt_add_left (hclaimIdx b s i) _).trans_le
          (L.cBBase_le_widthBase.trans L.widthBase_le_tier3Base)
      belowCB := fun b s e he => (hHalo b s e he).trans_le L.widthBase_le_tier3Base
      belowDir := fun b s e he => by
        have hm := Nat.mul_le_mul_right L.qDir (Nat.succ_le_of_lt (hRecvArcLt b s e he))
        rw [Nat.succ_mul] at hm
        change L.dirBase + _ * L.qDir + L.qDir ≤ L.tier3Base
        rw [Nat.add_assoc]
        exact (L.dirBase_add_le_widthBase hm).trans L.widthBase_le_tier3Base
      belowPay := fun b s e he => by
        dsimp only; simp only [dite_eq_left (hRecvArcLt b s e he)]
        change L.payBase + _ + _ ≤ L.tier3Base
        rw [Nat.add_assoc]
        exact (L.payBase_add_le_widthBase (DirectoryTape.start_add_width_le dir hPubOK _)).trans
          L.widthBase_le_tier3Base
      belowArr := fun b s e he =>
        ⟨L.widthBase_add_lt_tier3Base (hRecvArcLt b s e he),
          L.startBase_add_lt_tier3Base (hRecvArcLt b s e he)⟩
      outWin := le_refl _
      winLane0 := L.winBuf_le_laneBuf
      laneRecs0 := L.laneBuf_le_recsBase
      winCap := hWinCap
      laneRecs := hLaneCap
      recsAr := L.recsBase_add_le_arenaBase
      fitN := ready.literals.input
      fitTwoPow := hFitTwoR
      fitJ := hFitCAEnd.of_le ((Nat.le_mul_of_pos_left J
        (Nat.zero_lt_of_lt (ScalarIndex.number (0 : K)).isLt)).trans (Nat.le_add_left _ _))
      fitClaimsEnd := fun b s => hFitRecsEnd.of_le (by
        change L.cABase + (b.val * 2 ^ X.r + (BitString.equivFin X.r s).val) + L.Kcard * L.J ≤
          L.arenaBase
        rw [← hPosVal b s, Nat.add_right_comm, L.cABase_add_KJ_eq_cBBase]
        have h3 : L.cBBase ≤ L.recsBase := L.cBBase_le_widthBase.trans
          (L.widthBase_le_tier3Base.trans ((Nat.le_add_right L.tier3Base 8).trans
            (L.winBuf_le_laneBuf.trans L.laneBuf_le_recsBase)))
        exact (Nat.add_le_add h3 ((pos (b, s)).isLt.le.trans
          (Nat.le_mul_of_pos_left L.J (by decide)))).trans L.recsBase_add_le_arenaBase)
      fitXor := fun b s e he => by
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp he
        exact hFitTwoR.of_le (Nat.le_of_lt (Nat.xor_lt_two_pow
          (orbitHaloEntry_bounds P.v P.eD X.hhigh X.Wd b i).2.1 (BitString.equivFin X.r s).isLt))
      fitArc := fun b s e he =>
        hFitTier3.of_le ((hRecvArcLt b s e he).le.trans (Nat.le_add_left L.E L.startBase)) }

open LocalDirectoryGather in
/-- Convert both the arena charge and the output addresses to the writer's position order. -/
private theorem gather_numbered {w hdr0 lamIdx baseTbl0 : ℕ}
    {gcfg : GatherCfg} {wcfg : WindowCfg}
    {argTbl gateTbl : List (ℕ × ℕ)} {prefBits : List Bool}
    {baseEntries : Fin gcfg.outB → BaseEntry}
    {baseObjs : Fin gcfg.outB → LocalJobBase}
    {seeds : Fin gcfg.outB → List (ℕ × ℕ)}
    {haloEntries : Fin gcfg.outB → List (ℕ × ℕ × ℕ)}
    {recvEntries : Fin gcfg.outB → List (ℕ × ℕ)}
    {wps : Fin gcfg.outB → BitString gcfg.rVal → List (Option FreeWindowParams)}
    {claims : Fin gcfg.outB → BitString gcfg.rVal → List ℕ}
    {dirBits payBits : ℕ → List Bool} {wFn stFn : ℕ → ℕ}
    (x : Data 48)
    (hHdr : x.regs hdrBase = hdr0) (hLam : x.regs basePtr = lamIdx)
    (hLayout : x.mem (gcfg.layoutTblPtr + lamIdx) = baseTbl0)
    (hFitLam : Fits w (gcfg.layoutTblPtr + lamIdx))
    (spec : GatherSpec w hdr0 baseTbl0 gcfg wcfg argTbl gateTbl prefBits baseEntries baseObjs
      seeds haloEntries recvEntries wps claims dirBits payBits wFn stFn x.mem)
    (job : Fin (gcfg.outB * 2 ^ gcfg.rVal) → Segments)
    (hjob : ∀ (b : Fin gcfg.outB) (s : BitString gcfg.rVal),
      jobSeg gcfg (baseObjs b) (haloEntries b) (recvEntries b) (wps b s)
        (claims b s) dirBits payBits x.mem s = job (positionNumber _ _ (b, s)))
    (segs : List Segments) (hs : segs = List.ofFn job)
    (hfit : Fits w (gcfg.arenaBase + (segs.map jobArena).sum)) :
    ∃ y, ExecWithin w code x y
        (totalTicks gcfg wcfg prefBits.length spec.twoPow baseEntries haloEntries
          recvEntries wps wFn) ∧
      (∀ i : Fin segs.length, SegmentIssuer.Stored w y.mem (gcfg.outB * 2 ^ gcfg.rVal)
        (gcfg.recsBase + 12 * i.val) segs[i.val]) ∧
      (∀ a, a < gcfg.outFrame → y.mem a = x.mem a) := by
  subst segs
  let pos := positionNumber gcfg.outB gcfg.rVal
  have harena :
      totalArena gcfg spec.twoPow baseObjs haloEntries recvEntries wps claims dirBits payBits
        x.mem = ((List.ofFn job).map jobArena).sum := by
    rw [List.map_ofFn, List.sum_ofFn]
    simp only [totalArena, slotArena, spec.twoPow, List.sum_map_range, Fin.isLt, dite_true,
      Fin.eta]
    rw [← Fintype.sum_prod_type']
    refine Fintype.sum_equiv
      ((Equiv.prodCongr (Equiv.refl _) (BitString.equivFin _).symm).trans pos) _ _ fun ⟨b, _⟩ =>
      congrArg jobArena (hjob b _)
  obtain ⟨y, hrun, hstored, hframe, _⟩ :=
    LocalDirectoryGather.exec x hHdr hLam hLayout hFitLam spec (by rwa [harena])
  refine ⟨y, hrun, fun i => ?_, hframe⟩
  let j : Fin (gcfg.outB * 2 ^ gcfg.rVal) := ⟨i.val, by simpa using i.isLt⟩
  simpa only [hjob, Prod.mk.eta, pos, Equiv.apply_symm_apply, spec.twoPow, List.getElem_ofFn] using
    hstored (pos.symm j).1 (pos.symm j).2

/-- Run the gather on the layout selected by admission. The issued records follow the
query's position order and the memory below the working region is unchanged. -/
theorem DiagonalInstance.verifier_gather
    (hscale : X.AtScale C e hdrBound c_loc d_loc budget) (ready : X.Prepared hdrBound)
    (advice : X.Advice) (hlen : advice.length = X.layout.adviceLen)
    (haddr : advice.map (·.1.val) = List.range advice.length)
    (m_e : Param (X.n * 2) X.sz X.n → Fin (X.colL + 1))
    (idx : X.plan.Index) (c : BitString X.layout.G)
    (dir : DirectoryTape.Rec X.layout.outB T.degree X.r X.layout.qDir X.Rc)
    (cA : Fin (ScalarIndex.size K * X.layout.J) → BitString X.m.log2)
    (segs : List Segments)
    (hsegs : segs = List.ofFn
      (X.queryJob advice m_e (X.plan.paths idx).layouts (X.plan.final idx) c dir cA))
    (y : Data P.registerCount) (mem : ℕ → ℕ)
    (hpub : DirectoryTape.PubOK dir)
    (hend : X.input.topPtr + (packStaticRegion X.input).rawWords.length ≤ X.layout.tier3Base)
    (rd : StaticRegionRead X.input y.mem)
    (hfit : ∀ q, Fits X.wc (mem q)) (hagree : ∀ q < X.layout.widthBase, y.mem q = mem q)
    (hbits : ∀ q : Fin X.layout.G, mem (X.layout.cBBase + q.val) = (c q).toNat)
    (hdir : ∀ (a : BinaryLane.Arc X.layout.outB T.degree X.r) (j : Fin X.layout.qDir),
      mem (X.layout.dirBase + ((arcNumber X.layout.outB T.degree X.r a).val * X.layout.qDir +
        j.val)) = (dir.1 a j).toNat)
    (hpay : ∀ q : Fin X.Rc, mem (X.layout.payBase + q.val) = (dir.2 q).toNat) :
    let L : DiagonalLayout := X.layout
    let out := packStaticRegion X.input
    let lamFin := planLayoutFin T P.v X.hhigh X.template.width idx
    let gather := y.comap (LocalGuardTail.bankGather
      (AdmissionAndDirectory.regs T P.iDec P.tDec P.extraDec) P.rCartier)
    (∀ j (hj : j < advice.length),
      y.mem (L.dest + j) = (advice.map (·.2.val))[j]'(by simpa using hj)) →
    (∀ j : Fin L.h, y.mem (L.mBase + j.val) =
      codedExponent m_e ((counterIndex (X.n * 2) X.sz X.n).symm j)) →
    (∀ q : Fin (ScalarIndex.size K * L.J),
      y.mem (L.cABase + q.val) = (BitString.equivFin X.m.log2 (cA q)).val) →
    (∀ q : Fin L.E, y.mem (L.widthBase + q.val) =
      DirectoryTape.width dir ((arcNumber L.outB T.degree X.r).symm q)) →
    (∀ q : Fin L.E, y.mem (L.startBase + q.val) =
      DirectoryTape.start dir ((arcNumber L.outB T.degree X.r).symm q)) →
    gather.regs LocalDirectoryGather.hdrBase = out.tcfg.gatherHdr →
    gather.regs LocalDirectoryGather.basePtr = lamFin.val →
    ∃ z, ExecWithin X.wc LocalDirectoryGather.code gather z (X.gather hdrBound) ∧
      segs.length = L.J ∧
      (∀ i : Fin segs.length, SegmentIssuer.Stored X.wc z.mem L.J
        (out.tcfg.recsBase + 12 * i.val) segs[i.val]) ∧
      (segs.map fun sg => sg.ticks + 1).sum + 2 ≤ X.issue hdrBound ∧
      (∀ sg ∈ segs, sg.bits.length ≤ X.n.sqrt) ∧
      (∀ q < L.tier3Base, z.mem q = y.mem q) := by
  intro L out lamFin gather hadv hexp hclaims hwidth hstart hhdr hlam
  let inp := X.input
  let lam := (X.plan.paths idx).layouts
  let level := X.plan.final idx
  have har : Fits X.wc L.arenaBase := ready.run.arenaEnd.of_le (Nat.le_add_right ..)
  have htop := har.of_le L.tier3Base_le_arenaBase
  obtain ⟨hwin, hlane, harena, hgather, hissue, hcap⟩ :=
    diagonal_gather_certificate X hscale ready advice hlen m_e idx c dir cA hpub
  rw [← hsegs] at harena hissue hcap
  have hpick := pickPlanIndex_layouts_eq T P.v X.hhigh X.template.width idx
  have hfinal : X.plan.final (pickPlanIndex T P.v X.hhigh X.template.width lamFin) = level :=
    (VertexIteration.eq_of_layouts _ _ hpick).1
  have hbase (b : Fin L.outB) : inp.baseObjs lamFin b =
      orbitLocalJobBase P.v P.eD X.expansion.fixed X.checker X.innerProcessor X.Wd
        (clockRoot X.m) X.m X.padded L.qDir X.low X.clockC X.kBus X.wc X.mLit X.startRow
        lam b := by rw [show lam = _ from hpick.symm]; rfl
  have hrecvs (b : Fin L.outB) : inp.recvs lamFin b = List.ofFn (levelArcEntry level b) := by
    rw [← hfinal]; rfl
  have hseeds (b : Fin L.outB) : inp.seeds lamFin b =
      (orbitSeedBits canonicalOrders P.v X.expansion.fixed b
        (BitString.lsbValue (layoutBits lam))).map fun q => (q.1, BitString.lsbValue q.2) := by
    rw [show lam = _ from hpick.symm]; rfl
  have hca := har.of_le (L.cABase_le_tier3Base.trans L.tier3Base_le_arenaBase)
  have hcfg : out.wcfg = mkWindowCfg P.emit P.addr P.sel P.cmp P.family P.alu X.w X.n X.clock
      P.program 0 P.dst X.checker X.layout.adviceLen X.R X.sz X.lanes X.low X.clockC X.mLit
      out.wcfg.winConstPtr (freeWindowConstPrefix X.w X.n X.clock 0 X.row X.layout.adviceLen
        X.R X.sz X.wc).length out.wcfg.argTblPtr out.wcfg.gateTblPtr L.mBase := rfl
  have hspec := verifier_gather_spec X hscale ready lamFin level cA dir
    (X.queryWindows advice m_e idx) mem y.mem hend rd hpub hagree hfit hclaims hdir hpay hwidth
    hstart hrecvs hwin hlane
    (fun b s => by
      rw [hseeds b]
      simp only [DiagonalInstance.queryWindows, orbitLocalJobLane, List.length_map, lam])
    (fun b s i => by
      have hshift : (BitString.equivFin X.r s).val <<< (X.lanes - X.r) ≤ 2 ^ X.lanes := by
        rw [Nat.shiftLeft_eq]
        exact (Nat.mul_le_mul_right _ (BitString.equivFin X.r s).isLt.le).trans
          (by rw [← Nat.pow_add, Nat.add_sub_cancel' (r_le_lanes X)])
      have h := orbitSeedSpec P.v X.expansion.fixed P.emit P.addr P.sel P.cmp P.family P.alu
        X.w X.n X.clock P.program 0 X.row advice P.dst X.checker X.R X.wc X.sz X.low X.clockC
        X.mLit (codedExponent m_e) lam b s X.wc (L.topPtr + 48) L.tier3Base L.dest L.winBuf
        out.wcfg.winConstPtr out.wcfg.argTblPtr out.wcfg.gateTblPtr L.mBase y.mem hscale.clockMin
        ready.writer X.mLit_eq haddr hadv hexp
        (by rw [hlen]; exact L.dest_add_advice_le_cABase.trans L.cABase_le_tier3Base)
        L.cABase_le_tier3Base (ready.literals.lanes.of_le hshift) ready.literals.lanes
        (fun ℓ hℓ => by dsimp only; rw [hlen, ← hcfg]; exact ready.static.ranges ℓ hℓ)
        (by rw [hlen]; exact hca.of_le L.adviceLen_le_cABase)
        (by rw [hlen]; exact hca.of_le L.dest_add_advice_le_cABase)
        hca (fun x _ => x.2.isLt)
        (fun j => by
          rw [codedExponent_apply]
          exact lt_of_le_of_lt (Nat.le_of_lt_succ (m_e _).isLt) ready.column)
        (fun win hw => by
          obtain ⟨_, ho, rfl⟩ := List.mem_filterMap.mp hw
          exact har.of_le ((hwin b s win ho).trans L.laneBuf_le_arenaBase)) i
      rw [hseeds b]; rwa [hlen, ← hcfg] at h)
  have hptr := htop.of_le ((Nat.le_of_lt (Nat.add_lt_add_left lamFin.isLt _)).trans
    (rd.layoutTblEnd.trans hend))
  obtain ⟨z, hz, hstored, hframe⟩ := gather_numbered (hdr0 := L.topPtr + 25)
    (baseTbl0 := out.layoutPtrs lamFin) (lamIdx := lamFin.val) gather hhdr hlam
    (rd.layoutTblMem lamFin) hptr hspec (X.queryJob advice m_e lam level c dir cA) (fun b s => by
      have hpos : positionNumber (packStaticRegion X.input).gcfg.outB
          (packStaticRegion X.input).gcfg.rVal (b, s) = positionNumber L.outB X.r (b, s) := rfl
      rw [hpos]
      dsimp only [DiagonalInstance.queryJob]
      rw [Equiv.symm_apply_apply, hbase b, hrecvs b,
        show inp.halos lamFin b = List.ofFn (orbitHaloEntry P.v P.eD X.hhigh X.Wd b) from rfl]
      exact jobSeg_eq_orbitLocalJobSegments P.v P.eD X.expansion.fixed P.emit P.addr P.sel
        P.cmp P.family P.alu X.w X.n X.clock P.program 0 X.row advice P.dst X.checker
        X.innerProcessor X.Wd (clockRoot X.m) X.m X.padded L.qDir X.Rc X.R X.wc X.sz X.low
        X.clockC X.kBus X.mLit X.startRow (codedExponent m_e) lam level c dir
        (guessedClaims cA (positionNumber L.outB X.r (b, s))) out.gcfg y.mem b s rfl rfl
        (fun q => (hagree _ (L.cBBase_add_lt_widthBase q.isLt)).trans (hbits q))) segs hsegs harena
  exact ⟨z, hz.mono hgather, by rw [hsegs, List.length_ofFn], hstored, hissue, hcap, hframe⟩

end Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob

end
