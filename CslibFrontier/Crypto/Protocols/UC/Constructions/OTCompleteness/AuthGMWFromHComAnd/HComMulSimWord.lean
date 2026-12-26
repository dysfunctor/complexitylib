/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulSimWord.Core
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulWordState
public import CslibFrontier.Crypto.Protocols.UC.PPT.Composition
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulSimWord.Cost
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulSimWord.Equiv
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulSimWord.PolyTime
import CslibFrontier.Crypto.Protocols.UC.PPT.Wrappers
import CslibFrontier.Tactic.RealizePPT

/-!
# Strict-PPT Word-State Simulator for `hComMulProtocol`

Assembles the word-state ideal-world execution equivalence and uniform strict-PPT certificates for
the word-state straight-line simulator `hComMulSimWord` (defined in the companion `Core.lean`,
#1212), the association-list counterpart of `hComMulSim` over `fHComAnd` and multi-session
`fotFixedLen`.

The underlying pieces live in the companion submodules: binary word ports in `Ports.lean` (with
`hcomMulPartyPort`, `hcomMulBackPort`, and `hcomMulIdealNetPort` in `HComMulPorts.lean`), exact
execution equivalence `eval_exec_hComMulSimWord_eq` against `fHComMul` in `Equiv.lean`,
reply-bound-independent state-growth bounds (`growth_simHandleWord`) in `Bounds.lean`, outgoing
request-cost bounds (`isCostBounded_simHandleWord`) in `Cost.lean`, and the lowered
single-activation oracle-PPT certificate (`isOraclePPTOn_hComMulSimWord_wordHandle`) in
`PolyTime.lean`.

Because `hComMulSimWord` filters `queryMul` requests through `MulSpec.inBounds` (`lookupMulReq`),
stores multi-session OT fields in split width-normalized prepend-only lists (`MulOTWordState`), and
places its `HComAndWordState` field last and unframed, its additive encoded-state growth bound does
not depend on `PPTParam.replyBound`. This supports both outer composition with any
`SteadyAdversaryAdmissible` adversary and inner composition with `fHComMulWord` via
`fHComMulWord_exists_linear_cert`, `isCostBounded_liftRightProgram`, and
`PPTCertificate.isPPT_comp_of_steady`.

## Main results

* `Cslib.Crypto.Protocols.UC.eval_exec_fHComMulWord_hComMulSimWord_eq`: exact UC execution
  equivalence between `hComMulSimWord` against `fHComMulWord` and `hComMulSim` against `fHComMul`.
* `Cslib.Crypto.Protocols.UC.hComMulSimWord_isPPT`: uniform strict-PPT certificate for
  `hComMulSimWord` over `hcomMulIdealNetPort` and `HComMulSimWord.hcomMulRealNetPort`.
* `Cslib.Crypto.Protocols.UC.isPPT_compSim_hComMulSimWord`: uniform strict-PPT closure of
  `compSim` with `hComMulSimWord` for every `SteadyAdversaryAdmissible` adversary.
* `Cslib.Crypto.Protocols.UC.isPPTFamily_execMachine_hComMulSimWord`: uniform strict-PPT
  certificate for the composed ideal-world `execMachine` of `fHComMulWord` and `hComMulSimWord`.

## Scope and guarantees

* **Capacity and equivalence:** `eval_exec_fHComMulWord_hComMulSimWord_eq` holds for every capacity
  schedule, static corruption set, unbounded environment, security parameter, and auxiliary input.
  The strict-PPT theorems require `ComputableInPolyTime` from unary `encUnary` to binary `encNat`,
  so superpolynomial binary capacities (such as `2 ^ κ`) are admitted without a polynomial bound on
  the capacity value.
* **No global `Machine.IsReplyBounded`:** subroutine-`0` replies such as `HComAndOutput.openedLin`
  can echo environment-supplied identifier lists of arbitrary length, so replies of
  `hComMulSimWord` are bounded relative to the encoded state, incoming query length, and
  `PPTParam.replyBound` rather than by a polynomial in `PPTParam` alone.
* **Adversary restriction and model boundary:** `isPPT_compSim_hComMulSimWord` restricts general
  adversaries to `SteadyAdversaryAdmissible`; lifting that restriction and assembling the full
  word-level strict-PPT UC realization against `fHComMulWord` (and down to bit OT) are unresolved
  scope tracked under #1212, #5293, and #10521. All statements live in this library's two-party,
  static-corruption, pull-based word-port UC model
  (`CslibFrontier/Crypto/Protocols/UC/WordInterface.lean`,
  `CslibFrontier/Crypto/Protocols/UC/PPT.lean`, and
  `CslibFrontier/Crypto/Protocols/UC/PPT/Composition.lean`); no equivalence with interactive Turing
  machine UC [Canetti2020] is claimed.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4.
* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001], Figure 2.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Turing.MultiTapeTM HComMulSimWord HComMulSimWord.Internal

/-! ### Exact UC execution equivalence against `fHComMulWord` -/

/-- Exact UC execution equivalence between the fully word-state ideal network
`(fHComMulWord cap).toProtocol` with `hComMulSimWord cap` and the abstract ideal network
`(fHComMul cap).toProtocol` with `hComMulSim cap`, for every capacity `cap`, static corruption set
`C`, environment `Z`, security parameter `κ`, and auxiliary input `z`. -/
theorem eval_exec_fHComMulWord_hComMulSimWord_eq (cap : ℕ → ℕ) (C : Finset (Fin 2))
    (Z : Environment 2 HComMulInput HComMulOutput
      (RoutedNetQ 2 HComMulInput HComMulCompNetQ) (RoutedNetR HComMulOutput HComMulCompNetR))
    (κ : ℕ) (z : List Bool) :
    (exec (fHComMulWord cap).toProtocol (hComMulSimWord cap) C Z κ z).eval =
      (exec (fHComMul cap).toProtocol (hComMulSim cap) C Z κ z).eval :=
  (eval_exec_fHComMulWord_eq cap (hComMulSimWord cap) C Z κ z).trans
    (eval_exec_hComMulSimWord_eq cap C Z κ z)

/-! ### Steady `PPTCertificate` and composition theorems -/

private theorem exists_slotBitsBound {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    ∃ cE dE : ℕ, ∀ κ : ℕ, slotBits (cap κ) κ ≤ cE * (κ + 1) ^ dE := by
  have hExt : ComputableInPolyTime (fun κ => cap κ + cap κ * mulSlotStride κ) encUnary encNat :=
    hcap.binary_add' (hcap.binary_mul' (computable_mulSlotStride_bin .id'))
  obtain ⟨gE, hgE_poly, hgE⟩ := hExt.polyBounded_length
  obtain ⟨cE, dE, hcE⟩ := polynomiallyBounded_iff_le.mp hgE_poly
  refine ⟨cE, dE, fun κ => ?_⟩
  simpa only [slotBits, encUnary_apply, List.length_replicate] using
    (hgE κ).trans (hcE (encUnary κ).length)

private noncomputable def hComMulSimWordCertificate {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    PPTCertificate (hComMulSimWord cap)
      (WordInterface.net hcomMulIdealNetPort) (WordInterface.net hcomMulRealNetPort) :=
  have hExt : ComputableInPolyTime (fun κ => cap κ + cap κ * mulSlotStride κ) encUnary encNat :=
    hcap.binary_add' (hcap.binary_mul' (computable_mulSlotStride_bin .id'))
  have hinit : ComputableInPolyTime
      (fun p : PPTParam 2 => HComMulSimWordState.init (cap p.secParam) p.secParam)
      (encPPTParam 2) encHComMulSimWordState := by
    have hExtP : ComputableInPolyTime
        (fun p : PPTParam 2 => cap p.secParam + cap p.secParam * mulSlotStride p.secParam)
        (encPPTParam 2) encNat := hExt.comp (by realize_ppt)
    realize_ppt [HComMulSimWordState.init, HComAndWordState.init, HCom2WordState.init,
      HComWordState.init]
  let g (p : PPTParam 2) (w : List Bool) : ℕ :=
    64 * (hcomMulRealNetPort.query (hcomMulRealNetPort.queryDecoder.decode w)).length +
      netGrowth (cap p.secParam) p.secParam
  have hg_poly : PolyBounded (fun pair : PPTParam 2 × List Bool =>
      (encProd (encPPTParam 2) encBits pair).length) (fun pair => g pair.1 pair.2) := by
    have hq := hcomMulRealNetPort.queryDecoder.computableInPolyTime
    have hE := (hExt.comp (by realize_ppt : ComputableInPolyTime
      (fun pair : PPTParam 2 × List Bool => pair.1.secParam)
      (encProd (encPPTParam 2) encBits) encUnary)).polyBounded_length
    dsimp only [g, netGrowth, slotBits, mulCheckReps]
    growth_poly [hq, hE]
  { codec _ _ := WordCodec.ofDecoder hcomMulSimWordStateDecoder
    init := hinit.encoding_comp.isPPTOn.congr fun _ => by
      dsimp only [hComMulSimWord]
      simp only [map_pure]
      rfl
    handle := isOraclePPTOn_hComMulSimWord_wordHandle hcap
    normalize := WordCodec.computable_normalize_ofDecoder hcomMulSimWordStateDecoder
    growth := g
    growth_poly := hg_poly
    preserve p req s _ hr := by
      unfold wordHandle at hr
      rw [WordCodec.decode_enc] at hr
      obtain ⟨y, hy, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hr
      obtain ⟨_, _, hR⟩ := hcomMulIdealNetPort.exists_decodeReply_length_bound
      have hg := (growth_simHandleWord cap p
        (hcomMulRealNetPort.queryDecoder.decode req.2) s (hR p.replyBound) hy).2
      dsimp only [g, slen] at hg ⊢
      omega }

/-- Uniform strict-PPT certificate for `hComMulSimWord cap` over `hcomMulIdealNetPort` and
`hcomMulRealNetPort`, for any capacity function `cap` computable in polynomial time from unary `κ`
to binary `encNat`. -/
theorem hComMulSimWord_isPPT {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encNat) :
    (hComMulSimWord cap).IsPPT hcomMulIdealNetPort hcomMulRealNetPort :=
  ⟨hComMulSimWordCertificate hcap⟩

/-- Composing `hComMulSimWord cap` with any `SteadyAdversaryAdmissible` real-world adversary `A`
yields a uniform strict-PPT ideal-world adversary `compSim (hComMulSimWord cap) A` over
`hcomMulIdealNetPort` and `control` via `PPTCertificate.isPPT_comp_of_steady`. -/
theorem isPPT_compSim_hComMulSimWord {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary 2 HComMulInput HComMulOutput HComMulCompNetQ HComMulCompNetR Q R}
    (hA : SteadyAdversaryAdmissible hcomMulRealNetPort control A) :
    (compSim (hComMulSimWord cap) A).IsPPT hcomMulIdealNetPort control := by
  obtain ⟨⟨a, hsteady⟩, budget, hbudget, hsends⟩ := hA
  obtain ⟨cR, dR, hR⟩ := hcomMulIdealNetPort.exists_decodeReply_length_bound
  obtain ⟨cE, dE, hE⟩ := exists_slotBitsBound hcap
  let K (p : PPTParam 2) : ℕ :=
    8192 * (p.secParam + 1) * (p.secParam + 1) * (cE * (p.secParam + 1) ^ dE + 1) +
      cR * (p.replyBound + 1) ^ dR + 64
  have hK : ComputableInPolyTime K (encPPTParam 2) encUnary := by
    dsimp only [K]
    realize_ppt
  refine a.isPPT_comp_of_steady (hComMulSimWordCertificate hcap) hsteady budget hbudget
    (fun p req s => hsends p req.2 s) K hK fun p q s y hy => ?_
  obtain ⟨hr, hg⟩ := growth_simHandleWord cap p q s (hR p.replyBound) hy
  have hG : netGrowth (cap p.secParam) p.secParam ≤
      8192 * (p.secParam + 1) * (p.secParam + 1) * (cE * (p.secParam + 1) ^ dE + 1) := by
    dsimp only [netGrowth, mulCheckReps]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (hE p.secParam) 1)
  have hmul : 64 * (hcomMulRealNetPort.query q).length ≤
      K p * (hcomMulRealNetPort.query q).length :=
    Nat.mul_le_mul_right _ (Nat.le_add_left 64 _)
  have hKeq : K p * ((hcomMulRealNetPort.query q).length + 1) =
      K p * (hcomMulRealNetPort.query q).length + K p := by
    rw [Nat.mul_add, Nat.mul_one]
  have hKge : 8192 * (p.secParam + 1) * (p.secParam + 1) * (cE * (p.secParam + 1) ^ dE + 1) +
      cR * (p.replyBound + 1) ^ dR ≤ K p := Nat.le_add_right _ 64
  dsimp only [WordInterface.net, hComMulSimWordCertificate, WordCodec.ofDecoder, slen] at hr hg ⊢
  exact ⟨by omega, by omega⟩

/-- The composed word-state ideal execution machine
`execMachine (fHComMulWord cap).toProtocol (hComMulSimWord cap)` is a uniform strict-PPT machine
family over `WordInterface.empty` and `WordInterface.exec hcomMulPartyPort hcomMulRealNetPort`, for
any capacity function `cap` computable in polynomial time from unary `κ` to binary `encNat`. -/
theorem isPPTFamily_execMachine_hComMulSimWord {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    Machine.IsPPTFamily
      (execMachine (fHComMulWord cap).toProtocol (hComMulSimWord cap))
      WordInterface.empty (WordInterface.exec hcomMulPartyPort hcomMulRealNetPort) := by
  obtain ⟨d, hd⟩ := fHComMulWord_exists_linear_cert hcap
  obtain ⟨cE, dE, hE⟩ := exists_slotBitsBound hcap
  let a := (hComMulSimWordCertificate hcap).liftAdversary hcomMulPartyPort
  let budget (p : PPTParam 2) (w : List Bool) : ℕ :=
    (hcomMulPartyPort.query (hcomMulPartyPort.queryDecoder.decode w)).length +
      (hcomMulRealNetPort.query (hcomMulRealNetPort.queryDecoder.decode w)).length +
      64 * (cE * (p.secParam + 1) ^ dE + 1) + 1
  have hbudget : ComputableInPolyTime (fun x : PPTParam 2 × List Bool => budget x.1 x.2)
      (encProd (encPPTParam 2) encBits) encUnary := by
    have hP := hcomMulPartyPort.queryDecoder.computableInPolyTime.encoding_comp
    have hR := hcomMulRealNetPort.queryDecoder.computableInPolyTime.encoding_comp
    dsimp only [budget]
    realize_ppt
  refine a.isPPT_comp_of_steady d (fun _ _ _ => le_rfl) budget hbudget ?_
    (fun _ => 256) (.const 256) fun p q s y hy => ?_
  · rintro p ⟨⟨⟨⟩⟩ | ⟨⟨⟩⟩, w⟩ s
    · refine ((OracleComp.IsCostBounded.query
        (cost := (WordInterface.protocol hcomMulPartyPort hcomMulIdealNetPort).requestCost)
        (Sum.inr (Sum.inl (hcomMulPartyPort.queryDecoder.decode w)))).bind
        fun _ => .pure _ 0).mono ?_
      simp only [WordInterface.requestCost, WordInterface.protocol, WordInterface.sum,
        WordInterface.net, Sum.elim_inr, Sum.elim_inl, add_zero, budget]
      omega
    · have hB := hE p.secParam
      refine (isCostBounded_liftRightProgram (WordInterface.net hcomMulPartyPort)
        (WordInterface.net hcomMulIdealNetPort)
        (isCostBounded_simHandleWord cap p.secParam p.corrupted
          (hcomMulRealNetPort.queryDecoder.decode w) s)).mono ?_
      dsimp only [budget]
      omega
  · obtain ⟨hr, hs⟩ := hd p q s y hy
    omega

/-! ### Checked non-vacuity witness -/

-- Identity and zero capacities instantiate all three strict-PPT theorems (with `dummyAdversary`
-- witnessing `SteadyAdversaryAdmissible`).
private example :
    (hComMulSimWord fun _ => 0).IsPPT hcomMulIdealNetPort hcomMulRealNetPort ∧
      (compSim (hComMulSimWord fun κ => κ)
        (dummyAdversary 2 (RoutedNetQ 2 HComMulInput HComMulCompNetQ)
          (RoutedNetR HComMulOutput HComMulCompNetR))).IsPPT
        hcomMulIdealNetPort hcomMulRealNetPort ∧
      Machine.IsPPTFamily
        (execMachine (fHComMulWord fun κ => κ).toProtocol (hComMulSimWord fun κ => κ))
        WordInterface.empty (WordInterface.exec hcomMulPartyPort hcomMulRealNetPort) :=
  ⟨hComMulSimWord_isPPT (.const 0),
    isPPT_compSim_hComMulSimWord .unary_to_binary
      (steadyAdversaryAdmissible_dummy 2 hcomMulRealNetPort),
    isPPTFamily_execMachine_hComMulSimWord .unary_to_binary⟩

end Cslib.Crypto.Protocols.UC

end
