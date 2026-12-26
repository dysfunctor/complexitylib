/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.StringOT.SimWord.Core
public import CslibFrontier.Crypto.Protocols.UC.Functionality.StringOT.WordState
public import CslibFrontier.Crypto.Protocols.UC.PPT.Composition
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Crypto.Protocols.UC.Constructions.StringOT.SimWord.Growth
import CslibFrontier.Crypto.Protocols.UC.Constructions.StringOT.SimWord.PolyTime
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Uniform Strict-PPT Certificates for `stringOTSimWord`

Assembles the uniform strict-PPT certificates for the computable word-state straight-line
simulator `stringOTSimWord len` (`Constructions.StringOT.SimWord.Core`) over
`fotFixedLenIdealNetPort` and `stringOTRoutedNetPort`:

* `stringOTSimWord_isPPT`:
  `(stringOTSimWord len).IsPPT fotFixedLenIdealNetPort stringOTRoutedNetPort`
  whenever `ComputableInPolyTime len encUnary encUnary`.
* `stringOTSimWord_isReplyBounded`: global polynomial reply-length bound whenever
  `Cslib.PolynomiallyBounded len`.
* `isPPT_compSim_stringOTSimWord`: uniform strict-PPT closure of `compSim (stringOTSimWord len) A`
  for every `SteadyAdversaryAdmissible` adversary `A` (#5293).
* `isPPTFamily_execMachine_stringOTSimWord`: uniform strict-PPT certificate for the composed
  ideal-world execution machine `execMachine (fotFixedLen len).toProtocol (stringOTSimWord len)`.

## Model boundary

All certificates operate inside this library's two-party, static-corruption, pull-based word-port
UC model (`UC.WordInterface`, `UC.PPT`, `UC.PPT.Composition`, `UC.PPT.StepBounds`); no
equivalence with interactive Turing machine UC [Canetti2020] is claimed.
`isPPT_compSim_stringOTSimWord` restricts general adversaries to `SteadyAdversaryAdmissible`
(#5293).

## Main results

* `Cslib.Crypto.Protocols.UC.stringOTSimWord_isPPT`: uniform strict-PPT certificate for
  `stringOTSimWord len`.
* `Cslib.Crypto.Protocols.UC.stringOTSimWord_isReplyBounded`: global reply-length bound for
  `stringOTSimWord len`.
* `Cslib.Crypto.Protocols.UC.isPPT_compSim_stringOTSimWord`: uniform strict-PPT closure under
  `compSim` for `SteadyAdversaryAdmissible` adversaries.
* `Cslib.Crypto.Protocols.UC.isPPTFamily_execMachine_stringOTSimWord`: uniform strict-PPT
  certificate for `execMachine (fotFixedLen len).toProtocol (stringOTSimWord len)`.

## References

* [G. Brassard, C. Crépeau, J.-M. Robert,
  *All-or-Nothing Disclosure of Secrets*][BrassardCrepeauRobert1987].
* [C. Crépeau, *Equivalence between Two Flavours of Oblivious Transfers*][Crepeau1988].
* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Turing.MultiTapeTM Cslib.Probability
open Cslib.Crypto.Protocols.UC.StringOTSimWord.Internal

private noncomputable def stringOTSimWordCert {len : ℕ → ℕ}
    (hlen : ComputableInPolyTime len encUnary encUnary) :
    PPTCertificate (stringOTSimWord len)
      (WordInterface.net fotFixedLenIdealNetPort)
      (WordInterface.net stringOTRoutedNetPort) :=
  let g (p : PPTParam 2) (w : List Bool) : ℕ :=
    simStepGrowth len p.secParam
      (stringOTRoutedNetPort.query (stringOTRoutedNetPort.queryDecoder.decode w)).length
  have hg : PolyBounded
      (fun pair : PPTParam 2 × List Bool => (encProd (encPPTParam 2) encBits pair).length)
      (fun pair => g pair.1 pair.2) := by
    have hl : ComputableInPolyTime (fun pair : PPTParam 2 × List Bool => len pair.1.secParam)
        (encProd (encPPTParam 2) encBits) encUnary := by realize_ppt
    have hlenP : PolyBounded
        (fun pair : PPTParam 2 × List Bool => (encProd (encPPTParam 2) encBits pair).length)
        (fun pair => len pair.1.secParam) := by
      have hu : ∀ n : ℕ, (encUnary n).length = n := fun _ => List.length_replicate
      simpa only [hu] using hl.polyBounded_length
    have hsec : PolyBounded
        (fun pair : PPTParam 2 × List Bool => (encProd (encPPTParam 2) encBits pair).length)
        (fun pair => pair.1.secParam) :=
      (ComputableInPolyTime.fst (encPPTParam 2) encBits).polyBounded_length.mono fun _ => by
        enc_len [encPPTParam_apply]
    have hw := stringOTRoutedNetPort.queryDecoder.computableInPolyTime.polyBounded_length.comp
      (g := Prod.snd) (ComputableInPolyTime.snd (encPPTParam 2) encBits).polyBounded_length
    dsimp only [g, simStepGrowth, stringOTCount, stringOTHashInput]
    growth_poly
  { codec := fun _ _ => WordCodec.ofDecoder stringOTSimWordStateDecoder
    init := (ComputableInPolyTime.const (encIn := encPPTParam 2) (encOut := encBits)
      (encStringOTSimWordState {})).isPPTOn.congr fun _ => by
        simp only [stringOTSimWord, map_pure]
        rfl
    handle := isOraclePPTOn_stringOTSimWord_wordHandle hlen
    normalize := WordCodec.computable_normalize_ofDecoder stringOTSimWordStateDecoder
    growth := g
    growth_poly := hg
    preserve := fun p req s _ hr => by
      unfold wordHandle at hr
      rw [WordCodec.decode_enc] at hr
      obtain ⟨y, hy, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hr
      exact (bounds_simHandleWord len p.secParam p.corrupted _ s y
        (ProbOracleComp.support_lowerWith_subset _ _ _ hy)).2 }

/-- In the word-port UC model over `(fotFixedLenIdealNetPort, stringOTRoutedNetPort)`,
`stringOTSimWord len` is uniform strict PPT whenever `len` is computable in polynomial time from
unary `κ` to unary `len κ`. -/
theorem stringOTSimWord_isPPT {len : ℕ → ℕ} (hlen : ComputableInPolyTime len encUnary encUnary) :
    (stringOTSimWord len).IsPPT fotFixedLenIdealNetPort stringOTRoutedNetPort :=
  ⟨stringOTSimWordCert hlen⟩

/-- Global reply-length bound for `stringOTSimWord len` whenever `len` is polynomially bounded:
every exported reply has encoded length at most `simReplyBound len κ`. -/
theorem stringOTSimWord_isReplyBounded {len : ℕ → ℕ} (hlen : Cslib.PolynomiallyBounded len) :
    Machine.IsReplyBounded (stringOTSimWord len)
      (WordInterface.net fotFixedLenIdealNetPort)
      (WordInterface.net stringOTRoutedNetPort) := by
  have hsec : PolyBounded (fun p : PPTParam 2 => (encPPTParam 2 p).length) (·.secParam) :=
    PolyBounded.self.mono fun _ => by enc_len [encPPTParam_apply]
  have hlenP := PolyBounded.of_polynomiallyBounded_comp hlen hsec
  refine ⟨fun p => simReplyBound len p.secParam, by
      dsimp only [simReplyBound, stringOTHashInput]
      growth_poly,
    fun p q s y hy =>
      (bounds_simHandleWord len p.secParam p.corrupted q s y
        (ProbOracleComp.support_lowerWith_subset _ _ _ hy)).1⟩

/-- Composing `stringOTSimWord len` with any `SteadyAdversaryAdmissible` real-world adversary `A`
yields a uniform strict-PPT ideal-world adversary `compSim (stringOTSimWord len) A` over
`fotFixedLenIdealNetPort` and `control` (#5293) whenever
`ComputableInPolyTime len encUnary encUnary`. -/
theorem isPPT_compSim_stringOTSimWord {len : ℕ → ℕ}
    (hlen : ComputableInPolyTime len encUnary encUnary) {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary 2 (OTInput (List Bool)) (OTOutput (List Bool))
      StringOTCompNetQ StringOTCompNetR Q R}
    (hA : SteadyAdversaryAdmissible stringOTRoutedNetPort control A) :
    (compSim (stringOTSimWord len) A).IsPPT fotFixedLenIdealNetPort control := by
  obtain ⟨⟨a, hsteady⟩, budget, hbudget, hsends⟩ := hA
  let K (p : PPTParam 2) : ℕ :=
    8 * (len p.secParam * stringOTHashInput len p.secParam) + 6 * len p.secParam +
      stringOTCount len p.secParam + 128
  have hK : ComputableInPolyTime K (encPPTParam 2) encUnary := by
    realize_ppt [K, stringOTCount, stringOTHashInput]
  refine a.isPPT_comp_of_steady (stringOTSimWordCert hlen) hsteady budget hbudget
    (fun p req s => hsends p req.2 s) K hK fun p q s y hy => ?_
  obtain ⟨hr, hg⟩ := bounds_simHandleWord len p.secParam p.corrupted q s y
    (ProbOracleComp.support_lowerWith_subset _ _ _ hy)
  have h16 : 16 * (stringOTRoutedNetPort.query q).length ≤
      K p * (stringOTRoutedNetPort.query q).length :=
    Nat.mul_le_mul_right _ <| by
      dsimp only [K]
      omega
  have hKmul : K p * ((stringOTRoutedNetPort.query q).length + 1) =
      K p * (stringOTRoutedNetPort.query q).length + K p := by ring
  dsimp only [WordInterface.net, stringOTSimWordCert, WordCodec.ofDecoder, simStateLen,
    simReplyBound, simStepGrowth] at hr hg ⊢
  rw [hKmul]
  dsimp only [K] at hr hg h16 ⊢
  exact ⟨by omega, by omega⟩

/-- The composed ideal-world execution machine
`execMachine (fotFixedLen len).toProtocol (stringOTSimWord len)` is a uniform strict-PPT machine
family over `WordInterface.empty` and
`WordInterface.exec fotFixedLenPartyPort stringOTRoutedNetPort` whenever
`ComputableInPolyTime len encUnary encUnary`. -/
theorem isPPTFamily_execMachine_stringOTSimWord {len : ℕ → ℕ}
    (hlen : ComputableInPolyTime len encUnary encUnary) :
    Machine.IsPPTFamily
      (execMachine (fotFixedLen len).toProtocol (stringOTSimWord len))
      WordInterface.empty
      (WordInterface.exec fotFixedLenPartyPort stringOTRoutedNetPort) := by
  obtain ⟨fCert, hStep⟩ := fotFixedLen_exists_stepPolyBounded hlen
  have hRouted := hStep.routeCorrupt
  let a := (stringOTSimWordCert hlen).liftAdversary fotFixedLenPartyPort
  let budget (p : PPTParam 2) (w : List Bool) : ℕ :=
    (fotFixedLenPartyPort.query (fotFixedLenPartyPort.queryDecoder.decode w)).length +
      3 * len p.secParam + 33
  have hbudget : ComputableInPolyTime (fun x : PPTParam 2 × List Bool => budget x.1 x.2)
      (encProd (encPPTParam 2) encBits) encUnary := by
    have hp := fotFixedLenPartyPort.queryDecoder.computableInPolyTime.encoding_comp
    dsimp only [budget]
    realize_ppt
  refine hRouted.isPPT_comp a (fun _ _ _ => le_rfl) budget hbudget fun p req s => ?_
  rcases req with ⟨⟨⟨⟩⟩ | ⟨⟨⟩⟩, w⟩
  · dsimp only [WordInterface.exec, WordInterface.sum, WordInterface.net, liftAdversary,
      Machine.liftRight, StateT.run_lift]
    refine ((OracleComp.IsCostBounded.query
      (cost := (WordInterface.protocol fotFixedLenPartyPort fotFixedLenIdealNetPort).requestCost)
      (Sum.inr (Sum.inl (fotFixedLenPartyPort.queryDecoder.decode w)))).bind
      fun _ => .pure _ 0).mono ?_
    simp only [WordInterface.requestCost, WordInterface.protocol, WordInterface.sum,
      WordInterface.net, Sum.elim_inr, Sum.elim_inl, add_zero, budget]
    omega
  · dsimp only [WordInterface.exec, WordInterface.sum, WordInterface.net, liftAdversary,
      Machine.liftRight, stringOTSimWord, StateT.run]
    refine (isCostBounded_liftRightProgram (WordInterface.net fotFixedLenPartyPort)
      (WordInterface.net fotFixedLenIdealNetPort)
      (isCostBounded_simHandleWord len p.secParam p.corrupted
        (stringOTRoutedNetPort.queryDecoder.decode w) s)).mono ?_
    dsimp only [budget]
    omega

/-! ### Checked non-vacuity witness -/

private example :
    (stringOTSimWord fun κ => κ).IsPPT fotFixedLenIdealNetPort stringOTRoutedNetPort ∧
      Machine.IsReplyBounded (stringOTSimWord fun κ => κ)
        (WordInterface.net fotFixedLenIdealNetPort) (WordInterface.net stringOTRoutedNetPort) ∧
      (compSim (stringOTSimWord fun κ => κ)
        (dummyAdversary 2 _ _)).IsPPT fotFixedLenIdealNetPort stringOTRoutedNetPort ∧
      Machine.IsPPTFamily
        (execMachine (fotFixedLen fun κ => κ).toProtocol (stringOTSimWord fun κ => κ))
        WordInterface.empty
        (WordInterface.exec fotFixedLenPartyPort stringOTRoutedNetPort) :=
  ⟨stringOTSimWord_isPPT ComputableInPolyTime.id',
   stringOTSimWord_isReplyBounded Cslib.PolynomiallyBounded.id,
   isPPT_compSim_stringOTSimWord ComputableInPolyTime.id'
     (steadyAdversaryAdmissible_dummy 2 stringOTRoutedNetPort),
   isPPTFamily_execMachine_stringOTSimWord ComputableInPolyTime.id'⟩

end Cslib.Crypto.Protocols.UC

end
