/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.HCom.SimWord.Core
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.HCom.SimWord.Ports
public import CslibFrontier.Crypto.Protocols.UC.PPT.Composition
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.HCom.SimWord.Growth
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.HCom.SimWord.PolyTime
import CslibFrontier.Tactic.RealizePPT

/-!
# Strict-PPT Certificate for `hComSim0Word`

Certifies uniform strict PPT (`hComSim0Word_isPPT`) for the computable word-state straight-line
simulator `hComSim0Word cap` (`HCom.SimWord.Core`, #1212; exact execution equivalence with
`hComSim0 cap` is `eval_exec_hComSim0Word_eq` in `HCom.SimWord.Equiv`) over `hComIdealNetPort` and
`hComRealNetPort`.

The per-activation handler strict oracle-PPT certificate is
`HComWordInternal.isOraclePPTOn_hComSim0Word_wordHandle` (`HCom.SimWord.PolyTime`), and the
reply-bound-independent single-activation state-growth and reply-length bounds are proved in
`HCom.SimWord.Growth` (`length_hComSim0Word_handle_le`). This module assembles the private
`PPTCertificate`, packages `hComSim0Word_isPPT`, and lifts uniform strict-PPT closure to
`compSim (hComSim0Word cap) A` for every `SteadyAdversaryAdmissible` adversary `A`
(`isPPT_compSim_hComSim0Word`).

## Main results

* `Cslib.Crypto.Protocols.UC.hComSim0Word_isPPT`: uniform strict-PPT certificate for
  `hComSim0Word cap` (`Adversary.IsPPT (hComSim0Word cap) hComIdealNetPort hComRealNetPort`),
  matching `hComNetPort` inside `hComRealNetPort` and `fHComWord`'s ideal network port
  `hComIdealNetPort`.
* `Cslib.Crypto.Protocols.UC.isPPT_compSim_hComSim0Word`: uniform strict-PPT closure of
  `compSim (hComSim0Word cap) A` for every `SteadyAdversaryAdmissible` adversary `A`.

## Scope and guarantees

For any capacity schedule `cap : ℕ → ℕ` computable in polynomial time from unary `κ` to unary
`cap κ`, `hComSim0Word_isPPT` and `isPPT_compSim_hComSim0Word` operate inside this library's
two-party, static-corruption, pull-based word-port UC model
(`CslibFrontier/Crypto/Protocols/UC/WordInterface.lean`,
`CslibFrontier/Crypto/Protocols/UC/PPT.lean`, and
`CslibFrontier/Crypto/Protocols/UC/PPT/Composition.lean`), with `isPPT_compSim_hComSim0Word`
requiring `SteadyAdversaryAdmissible` and full word-level HCom realization composition in
unresolved scope tracked under `#1212` / `#5293` / `#10521`; no equivalence with [Canetti2020]
interactive Turing machines is claimed.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4.
* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001], Figure 2.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Turing.MultiTapeTM Cslib.Probability HCom HComWordInternal

private noncomputable def hComSimGrowth (cap : ℕ → ℕ) (p : PPTParam 2) (w : List Bool) : ℕ :=
  16 * (hComRealNetPort.query (hComRealNetPort.queryDecoder.decode w)).length +
    368 * (p.secParam + 1) * (cap p.secParam + p.secParam + 1) + 128

private theorem polyBounded_hComSimGrowth {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary) :
    PolyBounded
      (fun pair : PPTParam 2 × List Bool => (encProd (encPPTParam 2) encBits pair).length)
      (fun pair => hComSimGrowth cap pair.1 pair.2) := by
  have hqDec := hComRealNetPort.queryDecoder.computableInPolyTime
  have hq : ComputableInPolyTime
      (fun pair : PPTParam 2 × List Bool =>
        hComRealNetPort.query (hComRealNetPort.queryDecoder.decode pair.2))
      (encProd (encPPTParam 2) encBits) encBits := by
    realize_ppt
  have hκ : ComputableInPolyTime (fun pair : PPTParam 2 × List Bool => pair.1.secParam)
      (encProd (encPPTParam 2) encBits) encUnary := by
    realize_ppt
  obtain ⟨gq, hgq_poly, hgq⟩ := hq.polyBounded_length
  obtain ⟨gκ, hgκ_poly, hgκ⟩ := hκ.polyBounded_length
  obtain ⟨gc, hgc_poly, hgc⟩ := (hcap.comp hκ).polyBounded_length
  let boundFn : PPTParam 2 × List Bool → ℕ := fun pair =>
    let n := (encProd (encPPTParam 2) encBits pair).length
    16 * gq n + 368 * (gκ n + 1) * (gc n + gκ n + 1) + 128
  have hb_poly : PolyBounded
      (fun pair : PPTParam 2 × List Bool => (encProd (encPPTParam 2) encBits pair).length)
      boundFn := by
    dsimp only [boundFn]
    growth_poly [hgq_poly, hgκ_poly, hgc_poly]
  refine hb_poly.mono fun pair => ?_
  have h1 := hgq pair
  have h2 := hgκ pair
  have h3 := hgc pair
  dsimp only [Function.comp_apply] at h3
  simp only [encBits_apply, encUnary_apply, List.length_replicate] at h1 h2 h3
  have hmul : 368 * (pair.1.secParam + 1) * (cap pair.1.secParam + pair.1.secParam + 1) ≤
      368 * (gκ (encProd (encPPTParam 2) encBits pair).length + 1) *
        (gc (encProd (encPPTParam 2) encBits pair).length +
          gκ (encProd (encPPTParam 2) encBits pair).length + 1) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.succ_le_succ h2)) (by omega)
  set ql := (hComRealNetPort.query (hComRealNetPort.queryDecoder.decode pair.2)).length
  have h1' : ql ≤ gq ((encProd (encPPTParam 2) encBits) pair).length := h1
  dsimp only [hComSimGrowth, boundFn]
  change 16 * ql + 368 * (pair.1.secParam + 1) * (cap pair.1.secParam + pair.1.secParam + 1) + 128 ≤
    _
  exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16 h1') hmul) le_rfl

private theorem preserve_hComSim0WordCertificate (cap : ℕ → ℕ)
    (p : PPTParam 2) (request : (WordInterface.net hComRealNetPort).Channel × List Bool)
    (s : HComSimWordState) (result : List Bool × List Bool)
    (hr : result ∈ OracleComp.support (wordHandle (hComSim0Word cap)
      (WordInterface.net hComIdealNetPort) (WordInterface.net hComRealNetPort)
      (fun _ _ => WordCodec.ofDecoder hComSimWordStateDecoder) p request
      ((WordCodec.ofDecoder hComSimWordStateDecoder).enc s))) :
    result.2.length ≤ ((WordCodec.ofDecoder hComSimWordStateDecoder).enc s).length +
      hComSimGrowth cap p request.2 := by
  dsimp only [wordHandle] at hr
  obtain ⟨y, hy, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hr
  have hdec : hComSimWordStateDecoder.decode (encHComSimWordState s) = s :=
    hComSimWordStateDecoder.decode_enc s
  have hq : (WordInterface.net hComRealNetPort).decodeQuery request.1 request.2 =
      hComRealNetPort.queryDecoder.decode request.2 := rfl
  rw [hdec, hq] at hy
  have hle := (length_hComSim0Word_handle_le cap p.secParam p.replyBound p.corrupted
    (hComRealNetPort.queryDecoder.decode request.2) s hy).2
  change (encHComSimWordState y.2).length ≤ (encHComSimWordState s).length +
    hComSimGrowth cap p request.2
  dsimp only [hComSimGrowth]
  simp only [Nat.add_assoc] at hle ⊢
  exact hle

private noncomputable def hComSim0WordCertificate {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary) :
    PPTCertificate (hComSim0Word cap)
      (WordInterface.net hComIdealNetPort) (WordInterface.net hComRealNetPort) where
  codec := fun _ _ => WordCodec.ofDecoder hComSimWordStateDecoder
  init := by
    refine (ComputableInPolyTime.const (encHComSimWordState {})).isPPTOn.congr fun _ => ?_
    change (ProbComp.eval (encHComSimWordState <$> pure {}) : PMF (List Bool)) = _
    rw [map_pure, ProbComp.eval_pure]
    rfl
  handle := isOraclePPTOn_hComSim0Word_wordHandle hcap
  normalize := WordCodec.computable_normalize_ofDecoder hComSimWordStateDecoder
  growth := hComSimGrowth cap
  growth_poly := polyBounded_hComSimGrowth hcap
  preserve := preserve_hComSim0WordCertificate cap

/-- Uniform strict-PPT theorem for `hComSim0Word cap` over `hComIdealNetPort` and
`hComRealNetPort`, for any capacity schedule `cap` computable in polynomial time from unary `κ` to
unary `cap κ`. -/
theorem hComSim0Word_isPPT {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encUnary) :
    (hComSim0Word cap).IsPPT hComIdealNetPort hComRealNetPort :=
  ⟨hComSim0WordCertificate hcap⟩

/-- Uniform strict-PPT closure of the composed simulator `compSim (hComSim0Word cap) A` for
every `SteadyAdversaryAdmissible` adversary `A` targeting `hComRealNetPort`. -/
theorem isPPT_compSim_hComSim0Word {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary)
    {AdvQ AdvR : Type} {control : WordPort AdvQ AdvR}
    {A : Adversary 2 AdvQ AdvR (RoutedNetQ 2 HComInput HComCompNetQ)
      (RoutedNetR HComOutput HComCompNetR)}
    (hA : SteadyAdversaryAdmissible hComRealNetPort control A) :
    (compSim (hComSim0Word cap) A).IsPPT hComIdealNetPort control := by
  obtain ⟨certA, hsteady⟩ := hA.steady
  obtain ⟨budget, hbudget, hsends⟩ := hA.sends
  let K : PPTParam 2 → ℕ := fun p =>
    368 * (p.secParam + 1) * (cap p.secParam + p.secParam + 1) + 128
  have hK : ComputableInPolyTime K (encPPTParam 2) encUnary := by
    have hκ : ComputableInPolyTime (fun p : PPTParam 2 => p.secParam) (encPPTParam 2) encUnary := by
      realize_ppt
    have hck : ComputableInPolyTime (fun p : PPTParam 2 => cap p.secParam)
        (encPPTParam 2) encUnary :=
      hcap.comp hκ
    dsimp only [K]
    realize_ppt
  refine PPTCertificate.isPPT_comp_of_steady certA (hComSim0WordCertificate hcap) hsteady budget
    hbudget (fun p req s => by simpa [WordInterface.net] using hsends p req.2 s) K hK
    fun p q s y hy => ?_
  have hstep := length_hComSim0Word_handle_le cap p.secParam p.replyBound p.corrupted q s hy
  have hs1 : (hComRealNetPort.reply y.1).length ≤
      (encHComSimWordState s).length + K p * ((hComRealNetPort.query q).length + 1) := hstep.1
  have hs2 : (encHComSimWordState y.2).length ≤
      (encHComSimWordState s).length + (16 * (hComRealNetPort.query q).length + K p) := by
    have h2 := hstep.2
    rw [Nat.add_assoc, Nat.add_assoc] at h2
    exact h2
  refine ⟨hs1, hs2.trans ?_⟩
  have hK_ge : 16 ≤ K p := by
    dsimp only [K]
    nlinarith
  have hmul : 16 * (hComRealNetPort.query q).length + K p ≤
      K p * ((hComRealNetPort.query q).length + 1) := by
    rw [Nat.mul_add, Nat.mul_one]
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hK_ge) _
  exact Nat.add_le_add_left hmul _

/-! ### Inline instantiation witnesses -/

private example :
    (hComSim0Word fun κ => κ).IsPPT hComIdealNetPort hComRealNetPort :=
  hComSim0Word_isPPT ComputableInPolyTime.id'

private example :
    (compSim (hComSim0Word fun κ => κ)
      (dummyAdversary 2 (RoutedNetQ 2 HComInput HComCompNetQ)
        (RoutedNetR HComOutput HComCompNetR))).IsPPT hComIdealNetPort hComRealNetPort :=
  isPPT_compSim_hComSim0Word ComputableInPolyTime.id'
    (steadyAdversaryAdmissible_dummy 2 hComRealNetPort)

private example (s : HComSimWordState) :
    hComSimWordStateDecoder.decode (encHComSimWordState s) = s :=
  hComSimWordStateDecoder.decode_enc s

end Cslib.Crypto.Protocols.UC

end
