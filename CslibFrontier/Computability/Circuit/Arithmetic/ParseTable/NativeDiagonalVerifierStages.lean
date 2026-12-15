/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeDiagonalVerifierColumn
-- The admission proof evaluates the shifted registers and the directory configuration.
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeLocalPublicAdmission

/-!
# Execution stages of the diagonal verifier

Preparation, admission and Cartier evaluation use only the public layout and their own
memory hypotheses. Each stage is independent of the gather implementation.
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob

open Turing.MultiTapeTM.Universal
open Cslib.WordRAM Cslib.WordRAM.GuessFrame Cslib.WordRAM.RegisterTrace
open Cslib.WordRAM.RegisterTrace.Compiler
open Cslib.WordRAM.RegisterTrace.BinaryChoice
open Cslib.Circuits.Frontier.ShrinkPacking
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.BlockTables
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock
open NativeBoundary CartierRow RecordWords

attribute [local instance] degreeIndexFintype

/-! ### Memory agreement -/

/-- Reads of the static region survive changes outside the packed words. -/
theorem packStaticRegion_read_of_agree (inp : StaticRegionInput) {mem₁ mem₂ : ℕ → ℕ}
    (hRead : ∀ k (hk : k < (packStaticRegion inp).rawWords.length),
      mem₁ (inp.topPtr + k) = (packStaticRegion inp).rawWords[k])
    (hAg : ∀ q, inp.topPtr ≤ q → q < inp.topPtr + (packStaticRegion inp).rawWords.length →
      mem₂ q = mem₁ q) :
    StaticRegionRead inp mem₂ :=
  packStaticRegion_read inp mem₂ fun k hk =>
    (hAg (inp.topPtr + k) (by omega) (by omega)).trans (hRead k hk)

/-! ### Cartier evaluation, preparation and admission -/

variable {p₀ : ℕ} [Fact p₀.Prime] {K D F_e : Type} [Field K] [ScalarIndex K]
  [Fintype D] [DecidableEq D] [Field F_e] [Finite F_e] [CharP F_e p₀] [Algebra (ZMod p₀) F_e]
  {T : BlockTables K D} [IndexedTables T] {P : DiagonalMachines T}
  (X : DiagonalInstance (p₀ := p₀) P F_e)

/-- The entry law depends only on the source, target and exponents.
Any later state with the same input prefix gives the same true mass. -/
theorem DiagonalInstance.verifier_cartier {hdrBound : ℕ}
    (hCircuit : DiagonalEntryCorrect X.B_e X.eAdv X.axes X.u X.S X.H X.W_e X.V_e X.circuit)
    (ready : X.Prepared hdrBound)
    (src target : Index (Param (X.n * 2) X.sz X.n) (Fin X.a) X.H)
    (m_e : Param (X.n * 2) X.sz X.n → Fin (X.colL + 1))
    (hend : X.input.topPtr + (packStaticRegion X.input).rawWords.length ≤ X.layout.tier3Base)
    (h6 : Fits X.wc 6) {mem : ℕ → ℕ}
    (hbox : TorusEntryInput.Boxed X.layout.entrySrc (counterIndex (X.n * 2) X.sz X.n)
      src target (fun i => (m_e i).val) mem)
    (hread : ∀ {mem' : ℕ → ℕ}, (∀ q < X.layout.cABase, mem' q = mem q) →
      StaticRegionRead X.input mem')
    (x : Data P.rCartier)
    (hagree : ∀ q < X.layout.cABase, x.mem q = mem q)
    (hcfg : x.regs P.cartierCfgReg = (packStaticRegion X.input).tcfg.cartierCfgPtr)
    (hfit : ∀ q, Fits X.wc (x.mem q)) :
    let g := X.eAdv.equations
    let R := (X.layout.h + 1) * (X.b_e * Nat.clog 2 p₀) + Nat.clog 2 p₀
    ∃ law : PMF Bool,
      ExecRandLaw X.wc P.cartierCode x (fun _ => True) X.entryTime R
        (fun v => decide (v.regs P.cartierOut = 1)) law ∧
      AtDepth R (codeComp X.wc P.cartierCode x) ∧
      law true =
        (Nat.card (MatrixEntryChoices X.B_e X.u X.S X.H (polynomialAmbient (∏ l, g l))
          (ambientExponent m_e) src target) : ENNReal) / 2 ^ R := by
  intro g R
  let L := X.layout
  let inp := X.input
  let out := packStaticRegion inp
  let param := counterIndex (X.n * 2) X.sz X.n
  let μ := fun l : Option (Param (X.n * 2) X.sz X.n) => l.elim 0 (fun i => (m_e i).val)
  have rd := hread hagree
  have base : out.cartierCfg.bitBase = L.tier3Base := rfl
  have hpins :
      (let addr := TorusEntryAddresses.packed (counterSpan (X.n * 2) X.sz X.n + 1)
          X.I_e X.M_e (Nat.clog 2 X.a) out.cartierCfg.bitBase
       let axis := torusEntryAxis (k := F_e) (p := p₀) X.axes X.u X.S X.H X.I_e X.M_e src target μ
       let fixed := publicTorusEntryOfGuesses X.axes X.B_e X.u X.S X.H X.W_e X.I_e X.M_e X.V_e
         src target μ (fun _ _ _ => false) X.circuit (fun _ => false)
       (addr.layout axis X.b_e (Nat.clog 2 p₀)).nativePins fixed torusReadOrDraw) =
        inp.pinsGuess := by
    rw [base]
    dsimp only [inp, DiagonalInstance.input, diagonalStaticInput, L, DiagonalInstance.layout]
    exact TorusEntryAddresses.nativePins_eq
      (TorusEntryAddresses.packed (L.h + 1) X.I_e X.M_e (Nat.clog 2 X.a) L.tier3Base)
      X.axes X.B_e X.u X.S X.H X.W_e X.V_e X.circuit src target X.seed X.seed μ (fun _ => 0)
  have hbits : inp.pinsBit.length = X.bits := X.pinsBit_length
  have hμ : ∀ l, μ l < 2 ^ X.M_e := by
    rintro (_ | i)
    · exact Nat.two_pow_pos _
    · exact (m_e i).isLt.trans_le (Nat.le_pow_clog Nat.one_lt_two _)
  have hsrc := L.entrySrc_below_cABase
  have hhdr : inp.topPtr + 95 ≤ L.tier3Base := rd.hdrEnd.trans hend
  have below {a b : ℕ} (h : a + b < 95) : inp.topPtr + a + b < L.tier3Base := by
    rw [Nat.add_assoc]
    exact (Nat.add_lt_add_left h _).trans_le hhdr
  have hc := P.hCartier (p := p₀) param X.axes L.entrySrc X.B_e X.u X.S X.W_e X.I_e X.M_e X.V_e
    g src target (fun l => (m_e l).val) X.circuit X.wc out.tcfg.cartierCfgPtr out.cartierCfg x
  dsimp only at hc
  rw [hpins] at hc
  have hlen : out.cartierCfg.guessLen = inp.pinsGuess.length := by
    dsimp only [out, packStaticRegion, StaticRegionInput.cartierCfg]
  obtain ⟨law, hlaw, hdepth, hmass⟩ :=
    hc hcfg rd.cartierStored hbits (congrArg (inp.bitBase + ·) hbits) hlen
      rd.bitTblMem rd.guessTblMem
      (by simpa only [out, inp, DiagonalInstance.input, diagonalStaticInput] using rd.pipeStored)
      (hbox.of_agree_below hsrc.1 hsrc.2.1 hsrc.2.2 hagree)
      (Nat.le_pow_clog Nat.one_lt_two _) hμ (fun z guess => hCircuit src target _ z guess)
      (below (a := 77) (b := 6) (by decide))
      (by
        change out.cartierCfg.bitTbl + 2 * X.bits ≤ L.tier3Base
        rw [← hbits]
        exact rd.bitTblEnd.trans hend)
      (rd.guessTblEnd.trans hend)
      (below (a := 84) (b := 5) (by decide))
      (hsrc.1.trans L.cABase_le_tier3Base) (hsrc.2.1.trans L.cABase_le_tier3Base)
      (hsrc.2.2.trans L.cABase_le_tier3Base) h6
      (by
        change Fits X.wc (L.tier3Base + inp.pinsBit.length +
          entryReservation _ (P.sd _) (P.U _) (P.se (P.U _)))
        rw [hbits]
        exact ready.cartierEnd) hfit
  refine ⟨law, ?_, hdepth, ?_⟩
  · exact hlaw.mono (fun _ _ => trivial) le_rfl le_rfl
  · rw [hmass, card_binaryPolynomialEntryChoices_natExponent_eq X.B_e X.u X.S X.H X.V_e
      g m_e src target]

/-- Preparation preserves the static prefix, loads the two indices and exponents, and
copies the source description below the guess tapes. -/
theorem verifier_prep_reads
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {V rD dw h b H colL : ℕ}
    (D : Stored rD dw) (param : ι ≃ Fin h)
    (target src : Index ι (Fin b) H) (m_e : ι → Fin (colL + 1))
    (L : DiagonalLayout) (startMem : ℕ → ℕ)
    (y : Data rD) (raw : NativeColumnGuess.Raw V h)
    (adviceV : List (Fin (2 ^ (V + 1)) × Fin (2 ^ V)))
    (hL_h : L.h = h)
    (hStoreLen : D.serialize.length = L.storeLen)
    (hStartMemFit : ∀ j, Fits V (startMem j))
    (hAdvLen : adviceV.length = L.adviceLen)
    (hAdvVals : adviceV.map (·.2.val) = description D param src)
    (hPrep : Prepared D param target src m_e (NativeColumnGuessCopy.layout D h 0 L.base L.dest)
      (PackedWords.install startMem L.base raw) y.mem) :
    (∀ q < L.base, y.mem q = startMem q) ∧
    (∀ t, Fits V (y.mem t)) ∧
    TorusEntryInput.Boxed L.entrySrc param src target (fun l => (m_e l).val) y.mem ∧
    ∀ mem : ℕ → ℕ, (∀ q < L.cABase, mem q = y.mem q) →
      (∀ j (hj : j < adviceV.length),
        mem (L.dest + j) = (adviceV.map (·.2.val))[j]'(by simpa using hj)) ∧
      (∀ j : Fin h, mem (L.mBase + j.val) = codedExponent m_e (param.symm j)) := by
  have hPLayout : NativeColumnGuessCopy.layout D h 0 L.base L.dest = L.copyLayout := by
    rw [← hL_h]; exact L.copyLayout_eq D hStoreLen
  have hEntry := hPrep.entry
  rw [hPLayout] at hEntry
  refine ⟨?_, ?_, hEntry, fun mem hmem => ⟨?_, ?_⟩⟩
  · intro q hq
    have h1 := hPrep.image.outside q (Or.inl (by
      rw [hPLayout]; exact lt_of_lt_of_le hq L.base_le_dest))
    rw [h1, PackedWords.install_outside _ _ _ (Or.inl hq)]
  · exact hPrep.image.fits
      (NativeColumnGuessCopy.loaded_bounded startMem L.base raw hStartMemFit)
  · intro j hj
    have hjL := hj.trans_eq hAdvLen
    have hDes := hPrep.description j
    have hDesLen : L.copyLayout.descriptionWords = L.adviceLen := by
      simp only [DiagonalLayout.copyLayout, DescriptionCopy.Append.Layout.descriptionWords,
        DiagonalLayout.adviceLen, hL_h]
    rw [hPLayout, descriptionView, ite_eq_left (hjL.trans_eq hDesLen.symm)] at hDes
    change y.mem (L.dest + j) = _ at hDes
    rw [hmem _ ((Nat.add_lt_add_left hjL _).trans_le L.dest_add_advice_le_cABase), hDes,
      ← hAdvVals, List.getElem?_eq_getElem (by simpa using hj), Option.getD_some]
  · intro j
    have hBox := hEntry.exponent (param.symm j)
    rw [hmem _ (show L.mBase + j.val < L.mBase + L.h from
      Nat.add_lt_add_left (j.isLt.trans_eq hL_h.symm) _)]
    rw [codedExponent_apply]
    simpa only [DiagonalLayout.entrySrc, entrySources, DiagonalLayout.copyLayout,
      DescriptionCopy.Append.Layout.exponentOutput,
      DescriptionCopy.Append.Layout.descriptionWords, DiagonalLayout.mBase,
      DiagonalLayout.adviceLen, hL_h, Equiv.apply_symm_apply] using hBox

attribute [local irreducible] BlockTables.widthIteration BlockTables.outputBases

/-- Decode a guard against the static tables prepared for this instance. On success the
width and start arrays describe the selected directory. The prefix below the arrays survives. -/
theorem DiagonalInstance.verifier_admission {C e budget hdrBound c_loc d_loc : ℕ}
    (hscale : X.AtScale C e hdrBound c_loc d_loc budget) (ready : X.Prepared hdrBound)
    (mem : ℕ → ℕ) (c : BitString X.layout.G)
    (dir : DirectoryTape.Rec X.layout.outB T.degree X.r X.layout.qDir X.Rc)
    (hend : X.input.topPtr + (packStaticRegion X.input).rawWords.length ≤ X.layout.tier3Base)
    (hread : StaticRegionRead X.input mem) (hfit : ∀ q, Fits X.wc (mem q))
    (hbits : ∀ q : Fin X.layout.G, mem (X.layout.cBBase + q.val) = (c q).toNat)
    (hdir : ∀ (a : BinaryLane.Arc X.layout.outB T.degree X.r) (j : Fin X.layout.qDir),
      mem (X.layout.dirBase + ((arcNumber X.layout.outB T.degree X.r a).val * X.layout.qDir +
        j.val)) = (dir.1 a j).toNat)
    (hpay : ∀ q : Fin X.Rc, mem (X.layout.payBase + q.val) = (dir.2 q).toNat)
    (h20 : Fits X.wc 20)
    (z : Data (AdmissionAndDirectory.regs T P.iDec P.tDec P.extraDec))
    (hzMem : z.mem = mem)
    (hzRegs : ∀ i : Fin 13, z.regs (admInReg T P.iDec P.tDec P.extraDec i) =
      (packStaticRegion X.input).acfg.valAt i) :
    let L : DiagonalLayout := X.layout
    let decode := (chargedDecoder P.v P.eD X.plan.decoder X.expansion.bound).read
    ∃ y, ExecWithin X.wc (AdmissionAndDirectory.code T P.eD P.prep P.shrink) z y X.admissionTime ∧
      y.regs (AdmissionAndDirectory.hi T P.iDec P.tDec P.extraDec AdmissionAndDirectory.pOkOut) =
        (decide ((decode c).isSome ∧ DirectoryTape.PubOK dir)).toNat ∧
      (∀ idx, decode c = some idx →
        y.regs (AdmissionAndDirectory.hi T P.iDec P.tDec P.extraDec AdmissionAndDirectory.pLamOut) =
          BitString.lsbValue (layoutBits (X.plan.paths idx).layouts) ∧
        (∀ q : Fin L.E, y.mem (L.widthBase + q.val) =
          DirectoryTape.width dir ((arcNumber L.outB T.degree X.r).symm q)) ∧
        (∀ q : Fin L.E, y.mem (L.startBase + q.val) =
          DirectoryTape.start dir ((arcNumber L.outB T.degree X.r).symm q))) ∧
      (∀ q < L.widthBase, y.mem q = mem q) := by
  intro L decode
  have hStages : X.input.stages =
      shiftedLayoutStages T P.iDec P.tDec L.tier3Base X.r X.k X.Wd := by
    dsimp only [DiagonalInstance.input, diagonalStaticInput]
  have hStageLen : X.input.stages.length = (X.k + 1) * T.degrees.length := by
    rw [hStages]
    exact length_iterationLayoutStages T X.r _ (X.k + 1) _ _ _
  have hInit : X.input.initTab =
      List.ofFn (shiftedInitRegs T P.iDec P.tDec P.extraDec L.tier3Base X.r X.k X.Wd) := by
    dsimp only [DiagonalInstance.input, diagonalStaticInput]
  have hInitLen : X.input.initTab.length = decisionRegs T P.iDec P.tDec P.extraDec := by
    rw [hInit, List.length_ofFn]
  have hDirEnd := L.dirBase_add_le_widthBase le_rfl
  have hPayEnd := L.payBase_add_le_widthBase le_rfl
  let cfg := (packStaticRegion X.input).acfg
  obtain ⟨y, hrun, hok, hadmit, hframe⟩ :=
    AdmissionAndDirectory.exec T P.v P.encT P.eD P.generate P.machine L.tier3Base X.r X.k X.Wd
      L.outB T.degree L.qDir X.Rc X.template (fun _ => rfl) X.expansion.decision
      (binary := chargedDecoder P.v P.eD X.plan.decoder X.expansion.bound)
      (fun _ => rfl) c dir L.cBBase cfg.initTab cfg.stageTab L.widthBase L.startBase X.wc z
      (hzRegs 0) (hzRegs 1) (hzRegs 2) (hzRegs 3) (hzRegs 4) ((hzRegs 5).trans hStageLen)
      (hzRegs 6) (hzRegs 7) (hzRegs 8) (hzRegs 9) (hzRegs 10) (hzRegs 11) (hzRegs 12)
      (by rw [hzMem]; exact hbits) (by rw [hzMem]; exact hdir) (by rw [hzMem]; exact hpay)
      (fun j => by
        rw [hzMem]
        have h := hread.initTabMem ⟨j.val, by rw [hInitLen]; exact j.isLt⟩
        simpa only [hInit, List.getElem_ofFn] using h)
      (fun j => by
        rw [hzMem]
        have h := hread.stageTabMem ⟨j.val, by rw [hStages]; exact j.isLt⟩
        simpa only [hStages] using h)
      (hPayEnd.trans L.widthBase_le_tier3Base)
      (by have h := hread.initTabEnd.trans hend; rw [hInitLen] at h; exact h)
      (by have h := hread.stageTabEnd.trans hend; rw [hStageLen] at h; exact h)
      L.startBase_le_tier3Base le_rfl
      (Or.inl hDirEnd) (Or.inl (hDirEnd.trans L.widthBase_le_startBase))
      (Or.inl hPayEnd) (Or.inl (hPayEnd.trans L.widthBase_le_startBase))
      (Or.inl le_rfl) (by rw [hzMem]; exact hfit)
      hscale.directory.stage ready.run.decision ready.run.source h20 ready.run.stages
      hscale.directory.layouts hscale.directory.width hscale.directory.arcs hscale.directory.records
  refine ⟨y, hrun, hok, hadmit, fun q hq => ?_⟩
  exact (hframe q (hq.trans_le L.widthBase_le_tier3Base) (Or.inl hq)
    (Or.inl (hq.trans_le L.widthBase_le_startBase))).trans (congrFun hzMem q)

end Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob

end
