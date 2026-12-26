/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.PPT.HetMultiSession
public import CslibFrontier.Crypto.Protocols.UC.PPT.Wrappers
public import CslibFrontier.Crypto.Protocols.UC.PairEmbed
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Crypto.Protocols.UC.PPT.Concrete
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Strict-PPT Certificates with Per-Step Growth Bounds

Library infrastructure (no cited result) for certifying composed word-state UC protocols:

* `PPTCertificate.ofDecoder` certifies a protocol machine whose state has a total `Decoder`, whose
  party step is deterministic and silent on corrupted parties, and whose network step is certified
  separately, with additive state growth `a * |request| + b p`, where `b` is polynomially bounded
  in the activation parameters `p`.
* `StepPolyBounded cert c d` bounds every reply and next encoded state of one activation by
  `c * (|request| + 1) ^ d` bits above the current encoded state. It holds for reply-bounded ideal
  functionalities, is preserved by `PPTCertificate.embedPair`, `PPTCertificate.routeCorrupt` and
  `parFinDepCert`, and suffices for steady composition.

The embedding `Protocol.embedPair` places a two-party protocol on two distinct parties of a fixed
party count `n ≥ 1`. All statements concern this library's static-corruption, pull-based word-port
model; no equivalence with interactive Turing machine UC [Canetti2020] is claimed.

## Main definitions

* `Cslib.Crypto.Protocols.UC.PPTCertificate.ofDecoder`: certificate for a decoder-backed protocol
  machine.
* `Cslib.Crypto.Protocols.UC.StepPolyBounded`: polynomial-in-request reply and state-growth bound.
* `Cslib.Crypto.Protocols.UC.PPTCertificate.embedPair`: certificate for `Protocol.embedPair`.

## Main results

* `Cslib.Crypto.Protocols.UC.StepPolyBounded.exists_ideal`: a reply-bounded strict-PPT ideal
  functionality has a step-bounded certificate.
* `Cslib.Crypto.Protocols.UC.StepPolyBounded.embedPair`,
  `Cslib.Crypto.Protocols.UC.StepPolyBounded.routeCorrupt`,
  `Cslib.Crypto.Protocols.UC.StepPolyBounded.parFinDep`: closure under pair embedding, static
  corruption routing and finite parallel families.
* `Cslib.Crypto.Protocols.UC.StepPolyBounded.isPPT_comp`: steady composition with a caller of
  polynomially bounded request cost.
* `Cslib.Crypto.Protocols.UC.HybridProtocol.IsPPT.compose_of_queryBounded`: strict-PPT composition
  of a query-bounded hybrid protocol over a constant-reply imported party port with an arbitrary
  `Protocol.IsPPT` subprotocol.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 4 and 6.3.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Turing.MultiTapeTM Cslib.Probability Cslib.Probability.ControlTime

private theorem mem_wordHandle_enc_iff {n : ℕ} {ιI ιE : Type} {I : ιI → Type} {E : ιE → Type}
    {M : ℕ → Finset (Fin n) → Machine I E} {iI : WordInterface I} {iE : WordInterface E}
    {codec : StateCodec M} {p : PPTParam n} {req : iE.Channel × List Bool}
    {s : (M p.secParam p.corrupted).State} {res : List Bool × List Bool} :
    res ∈ OracleComp.support (wordHandle M iI iE codec p req
        ((codec p.secParam p.corrupted).enc s)) ↔
      ∃ y ∈ OracleComp.support (ProbOracleComp.lowerWith iI p.replyBound
          (((M p.secParam p.corrupted).handle (iE.decodeQuery req.1 req.2)).run s)),
        (iE.reply (iE.decodeQuery req.1 req.2) y.1,
          (codec p.secParam p.corrupted).enc y.2) = res := by
  dsimp only [wordHandle]
  rw [(codec p.secParam p.corrupted).decode_enc, OracleComp.mem_supportWith_map_iff]

/-! ### Decoder-backed protocol machines -/

section OfDecoder

variable {n : ℕ} {ιI S In Out NetQ NetR : Type} {I : ιI → Type} {iI : WordInterface I}
  {encS : S ↪ List Bool} (dS : Decoder encS)
  (party : WordPort (Fin n × In) (Option Out)) (net : WordPort NetQ NetR) (s₀ : S)
  (handle : ℕ → Finset (Fin n) → (q : (Fin n × In) ⊕ NetQ) →
    StateT S (ProbOracleComp I) (protocolSpec n In Out NetQ NetR q))
  (step : ℕ → Fin n × In → S → Option Out × S)

private theorem ofDecoder_branch {Q R ch : Type} [Finite ch] (port : WordPort Q R)
    {f : (PPTParam n × S) × Q → FunctionOracleComp iI.Channel (R × S)}
    (hf : IsOraclePPTOn (encProd (encProd (encPPTParam n) encS) port.query)
      (encProd port.reply encS) f) :
    IsOraclePPTOn (encHandlerCall (encPPTParam n) (encFinite ch) encBits)
      (encProd encBits encBits) fun x =>
        (fun r => (port.reply r.1, encS r.2)) <$>
          f ((x.1, dS.decode x.2.2), port.queryDecoder.decode x.2.1.2) := by
  have hsd := dS.computableInPolyTime
  have hqd := port.queryDecoder.computableInPolyTime
  have hprep : ComputableInPolyTime (fun x : PPTParam n × (ch × List Bool) × List Bool =>
      ((x.1, dS.decode x.2.2), port.queryDecoder.decode x.2.1.2))
      (encHandlerCall (encPPTParam n) (encFinite ch) encBits)
      (encProd (encProd (encPPTParam n) encS) port.query) := by
    unfold encHandlerCall; realize_ppt
  have hR : ComputableInPolyTime port.reply port.reply encBits := .of_eq fun _ => rfl
  have hS : ComputableInPolyTime encS encS encBits := .of_eq fun _ => rfl
  exact (hf.preprocess hprep).map ((hR.comp (.fst _ _)).prod (hS.comp (.snd _ _)))

private theorem ofDecoder_handle
    (hparty : ∀ κ C q s, (handle κ C (.inl q)).run s =
      if q.1 ∈ C then pure (none, s) else pure (step κ q s))
    (hstep : ComputableInPolyTime
      (fun x : (PPTParam n × S) × (Fin n × In) =>
        if x.2.1 ∈ x.1.1.corrupted then (none, x.1.2) else step x.1.1.secParam x.2 x.1.2)
      (encProd (encProd (encPPTParam n) encS) party.query) (encProd party.reply encS))
    (hnet : IsOraclePPTOn (encProd (encProd (encPPTParam n) encS) net.query)
      (encProd net.reply encS) fun x : (PPTParam n × S) × NetQ =>
        ProbOracleComp.lowerWith iI x.1.1.replyBound
          ((handle x.1.1.secParam x.1.1.corrupted (.inr x.2)).run x.1.2)) :
    let iE := WordInterface.protocol party net
    IsOraclePPTOn (encHandlerCall (encPPTParam n) (encFinite iE.Channel) encBits)
      (encProd encBits encBits) fun x =>
        wordHandle (fun κ C => ⟨S, pure s₀, handle κ C⟩) iI iE
          (fun _ _ => WordCodec.ofDecoder dS) x.1 x.2.1 x.2.2 := by
  intro iE
  refine IsOraclePPTOn.finite_cases (tagEncoding := encFinite iE.Channel)
    (tag := fun x : PPTParam n × (iE.Channel × List Bool) × List Bool => x.2.1.1)
    (branch := fun c x => wordHandle (fun κ C => ⟨S, pure s₀, handle κ C⟩) iI iE
      (fun _ _ => WordCodec.ofDecoder dS) x.1 (c, x.2.1.2) x.2.2)
    (by unfold encHandlerCall; realize_ppt) ?_
  rintro (⟨⟩ | ⟨⟩)
  · refine (ofDecoder_branch dS party hstep.isOraclePPTOn).congr
      fun ⟨p, ⟨_, w⟩, sw⟩ _ _ _ => congrArg (fun m => ProbOracleComp.runWith _ m _) ?_
    change _ = _ <$> ProbOracleComp.lowerWith iI p.replyBound
      ((handle p.secParam p.corrupted (.inl (party.queryDecoder.decode w))).run (dS.decode sw))
    rw [hparty]
    split_ifs <;> simp only [ProbOracleComp.lowerWith_pure, map_pure] <;> rfl
  · exact (ofDecoder_branch dS net hnet).congr fun _ _ _ _ => rfl

/-- Certificate for a protocol machine with a decoder-backed state `S`, a deterministic party step
that is silent on corrupted parties, and a network step certified by `hnet`. Every activation grows
the encoded state by at most `a * |request| + b p` bits, where the polynomially bounded `b` may
depend on the activation parameters `p`. -/
@[expose] noncomputable def PPTCertificate.ofDecoder (a : ℕ) (b : PPTParam n → ℕ)
    (hb : PolyBounded (fun p => (encPPTParam n p).length) b)
    (hparty : ∀ κ C q s, (handle κ C (.inl q)).run s =
      if q.1 ∈ C then pure (none, s) else pure (step κ q s))
    (hstep : ComputableInPolyTime
      (fun x : (PPTParam n × S) × (Fin n × In) =>
        if x.2.1 ∈ x.1.1.corrupted then (none, x.1.2) else step x.1.1.secParam x.2 x.1.2)
      (encProd (encProd (encPPTParam n) encS) party.query) (encProd party.reply encS))
    (hnet : IsOraclePPTOn (encProd (encProd (encPPTParam n) encS) net.query)
      (encProd net.reply encS) fun x : (PPTParam n × S) × NetQ =>
        ProbOracleComp.lowerWith iI x.1.1.replyBound
          ((handle x.1.1.secParam x.1.1.corrupted (.inr x.2)).run x.1.2))
    (hstepLen : ∀ (p : PPTParam n) q s, (encS (step p.secParam q s).2).length ≤
      (encS s).length + (a * (party.query q).length + b p))
    (hnetLen : ∀ (p : PPTParam n) q s, ∀ y ∈ OracleComp.support
      (ProbOracleComp.lowerWith iI p.replyBound
        ((handle p.secParam p.corrupted (.inr q)).run s)),
      (encS y.2).length ≤ (encS s).length + (a * (net.query q).length + b p)) :
    PPTCertificate (fun κ C => ⟨S, pure s₀, handle κ C⟩) iI (WordInterface.protocol party net) where
  codec _ _ := WordCodec.ofDecoder dS
  init := (isPPTOn_iff_encoded.mp (ComputableInPolyTime.const (encIn := encPPTParam n)
    (encOut := encS) s₀).isPPTOn).congr fun _ => rfl
  normalize := WordCodec.computable_normalize_ofDecoder dS
  growth p w := a * ((party.query (party.queryDecoder.decode w)).length +
    (net.query (net.queryDecoder.decode w)).length) + b p
  growth_poly := ((PolyBounded.const a).mul
    ((party.queryDecoder.computableInPolyTime.polyBounded_length.add
      net.queryDecoder.computableInPolyTime.polyBounded_length).comp (g := Prod.snd)
      (ComputableInPolyTime.snd (encPPTParam n) encBits).polyBounded_length)).add
    (hb.comp (g := Prod.fst) (ComputableInPolyTime.fst (encPPTParam n) encBits).polyBounded_length)
  handle := by exact ofDecoder_handle dS party net s₀ handle step hparty hstep hnet
  preserve p req s res hres := by
    obtain ⟨y, hy, rfl⟩ := mem_wordHandle_enc_iff.mp hres
    rcases req with ⟨⟨⟩ | ⟨⟩, w⟩
    · change y ∈ OracleComp.support (ProbOracleComp.lowerWith iI p.replyBound
        ((handle p.secParam p.corrupted (.inl (party.queryDecoder.decode w))).run s)) at hy
      rw [hparty] at hy
      split_ifs at hy <;> obtain rfl := WordInterface.eq_of_mem_lowerWith_pure hy
      · exact Nat.le_add_right _ _
      · exact (hstepLen p _ s).trans (by rw [Nat.mul_add]; dsimp only; omega)
    · refine (hnetLen p (net.queryDecoder.decode w) s y hy).trans ?_
      rw [Nat.mul_add]; dsimp only; omega

end OfDecoder

/-! ### Per-step polynomial bounds -/

/-- Every activation certified by `cert` produces a reply and a next encoded state of at most
`c * (|request| + 1) ^ d` bits above the current encoded state. -/
abbrev StepPolyBounded {n : ℕ} {ιI ιE : Type} {I : ιI → Type} {E : ιE → Type}
    {M : ℕ → Finset (Fin n) → Machine I E} {iI : WordInterface I} {iE : WordInterface E}
    (cert : PPTCertificate M iI iE) (c d : ℕ) : Prop :=
  ∀ (p : PPTParam n) (q : ιE) (s : (M p.secParam p.corrupted).State)
    (y : E q × (M p.secParam p.corrupted).State),
    y ∈ OracleComp.support (ProbOracleComp.lowerWith iI p.replyBound
      (((M p.secParam p.corrupted).handle q).run s)) →
    (iE.reply q y.1).length ≤ ((cert.codec p.secParam p.corrupted).enc s).length +
        c * ((iE.request q).length + 1) ^ d ∧
      ((cert.codec p.secParam p.corrupted).enc y.2).length ≤
        ((cert.codec p.secParam p.corrupted).enc s).length + c * ((iE.request q).length + 1) ^ d

/-- `StepPolyBounded` is monotone in its coefficient and degree. -/
theorem StepPolyBounded.mono {n c₁ d₁ c₂ d₂ : ℕ} {ιI ιE : Type} {I : ιI → Type} {E : ιE → Type}
    {M : ℕ → Finset (Fin n) → Machine I E} {iI : WordInterface I} {iE : WordInterface E}
    {cert : PPTCertificate M iI iE}
    (h : StepPolyBounded cert c₁ d₁) (hc : c₁ ≤ c₂) (hd : d₁ ≤ d₂) :
    StepPolyBounded cert c₂ d₂ := fun p q s y hy => by
  obtain ⟨hr, hs⟩ := h p q s y hy
  have hle : c₁ * ((iE.request q).length + 1) ^ d₁ ≤ c₂ * ((iE.request q).length + 1) ^ d₂ :=
    Nat.mul_le_mul hc (Nat.pow_le_pow_right (Nat.succ_pos _) hd)
  exact ⟨hr.trans (Nat.add_le_add_left hle _), hs.trans (Nat.add_le_add_left hle _)⟩

private theorem mem_support_of_lower_sample {α : Type} {lim : ℕ} {m : ProbComp α} {y : α}
    (h : y ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty lim
      (ProbOracleComp.sample m))) : y ∈ OracleComp.support m := by
  rw [ProbOracleComp.lowerWith, ProbOracleComp.simulate_sample,
    ProbOracleComp.support_sample] at h
  exact (ProbComp.support_eval m) ▸ h

/-- A strict-PPT ideal functionality whose supported replies have length at most
`cR * (|request| + 1)` has a `StepPolyBounded` certificate. -/
theorem StepPolyBounded.exists_ideal {n cR : ℕ} {In Out BackQ BackR : Type}
    {F : IdealFunctionality n In Out BackQ BackR}
    {party : WordPort (Fin n × In) (Option Out)} {backPort : WordPort BackQ BackR}
    (hF : F.IsPPT party backPort)
    (hin : ∀ i x s y, y ∈ OracleComp.support (F.onInput i x s) →
      (party.reply y.1).length ≤ cR * ((party.query (i, x)).length + 1))
    (hbk : ∀ bq s y, y ∈ OracleComp.support (F.onBackdoor bq s) →
      (backPort.reply y.1).length ≤ cR * ((backPort.query bq).length + 1)) :
    ∃ (c d : ℕ) (cert : PPTCertificate F.toProtocol WordInterface.empty
      (WordInterface.protocol party backPort)), StepPolyBounded cert c d := by
  obtain ⟨fc⟩ := hF
  obtain ⟨a, d, ha⟩ := fc.growth_poly.exists_le
  let iE := WordInterface.protocol party backPort
  refine ⟨a + cR, d + 1, fc.toProtocol, fun p q s y hy => ⟨?_, ?_⟩⟩
  · refine le_trans ?_ ((Nat.mul_le_mul (Nat.le_add_left cR a)
      (Nat.le_self_pow d.succ_ne_zero _)).trans (Nat.le_add_left _ _))
    rcases q with ⟨i, x⟩ | bq
    exacts [hin i x s y (mem_support_of_lower_sample hy),
      hbk bq s y (mem_support_of_lower_sample hy)]
  · refine (fc.toProtocol.preserve p (iE.channel q, iE.request q) s
      (iE.reply q y.1, _) (mem_wordHandle_enc_iff.mpr
        (by rw [iE.decodeQuery_request q]; exact ⟨y, hy, rfl⟩))).trans (Nat.add_le_add_left ?_ _)
    exact (ha _).trans (Nat.mul_le_mul (Nat.le_add_right a cR)
      (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_succ d)))

/-- Static corruption routing preserves `StepPolyBounded`, raising the coefficient and degree by
one to absorb the `WordPort.sum` tag bit. -/
theorem StepPolyBounded.routeCorrupt {n c d : ℕ} [NeZero n] {ιI In Out NetQ NetR : Type}
    {I : ιI → Type} {iI : WordInterface I}
    {M : ℕ → Finset (Fin n) → Machine I (protocolSpec n In Out NetQ NetR)}
    {inPort : WordPort In Out} {netPort : WordPort NetQ NetR}
    {cert : PPTCertificate M iI (WordInterface.protocol (WordPort.party inPort) netPort)}
    (h : StepPolyBounded cert c d) :
    StepPolyBounded (cert.routeCorrupt (WordPort.computable_partyIndex inPort)) (c + 1) (d + 1) :=
  fun p _ s _ hy =>
    have h' := h.mono (Nat.le_succ c) (Nat.le_succ d) p
    routeCorrupt_step_bounds (M p.secParam p.corrupted) p.corrupted iI p.replyBound
      (WordPort.party inPort) netPort
      (fun s => ((cert.codec p.secParam p.corrupted).enc s).length)
      (fun L => (c + 1) * (L + 1) ^ (d + 1))
      (fun _ => Nat.mul_lt_mul_of_pos_left
        (Nat.pow_lt_pow_left (Nat.lt_succ_self _) d.succ_ne_zero) c.succ_pos)
      (Nat.zero_le _) hy
      (fun i x _ r s' hr => h' (.inl (i, x)) s (r, s') hr)
      (fun bq _ r s' hr => h' (.inr bq) s (r, s') hr)

/-- Lift uniform `StepPolyBounded` bounds across `parFinDepCert` at twice the coefficient. -/
theorem StepPolyBounded.parFinDep {n m c d : ℕ} {ι : Fin m → Type}
    {E : (j : Fin m) → ι j → Type}
    {M : (j : Fin m) → ℕ → Finset (Fin n) → Machine OracleSpec.empty (E j)}
    {iE : (j : Fin m) → WordInterface (E j)}
    {certs : (j : Fin m) → PPTCertificate (M j) WordInterface.empty (iE j)}
    (h : ∀ j, StepPolyBounded (certs j) c d) :
    StepPolyBounded (parFinDepCert certs) (2 * c) d := fun p ⟨j, qj⟩ s y hy => by
  rw [show ((SSP.parFinDep fun k => M k p.secParam p.corrupted).handle ⟨j, qj⟩).run s = _ from
      SSP.parFinDep_handle (fun k => M k p.secParam p.corrupted) j qj s,
    ProbOracleComp.lowerWith, ProbOracleComp.simulate_map] at hy
  obtain ⟨yj, hyj, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hy
  obtain ⟨hr, hs⟩ := h j p qj (s j) yj hyj
  rw [parFinDepCert_codec]
  let cs := fun k => (certs k).codec p.secParam p.corrupted
  have hent : ((cs j).enc (s j)).length ≤ ((finPiCodec cs).enc s).length := by
    change ((cs j).enc (s j)).length ≤ (encFinFn m encBits fun k => (cs k).enc (s k)).length
    rw [length_encFinFn]
    simp only [encBits_apply]
    have hsj : 2 * ((cs j).enc (s j)).length + 1 ≤
        ∑ k : Fin m, (2 * ((cs k).enc (s k)).length + 1) :=
      Finset.single_le_sum (f := fun k => 2 * ((cs k).enc (s k)).length + 1)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    omega
  have h2 : c * (((iE j).request qj).length + 1) ^ d ≤
      2 * c * (((iE j).request qj).length + 1) ^ d := Nat.mul_le_mul_right _ (by omega)
  exact ⟨hr.trans (Nat.add_le_add hent h2),
    (length_finPiCodec_update_le cs s j yj.2 hs).trans (by rw [Nat.mul_assoc]; exact le_rfl)⟩

/-- Steady composition of a caller of polynomial request cost with a `StepPolyBounded` callee. -/
theorem StepPolyBounded.isPPT_comp {n c d : ℕ} {ιI ιJ ιE : Type} {I : ιI → Type} {J : ιJ → Type}
    {E : ιE → Type} {A : ℕ → Finset (Fin n) → Machine J E} {D : ℕ → Finset (Fin n) → Machine I J}
    {iI : WordInterface I} {iJ : WordInterface J} {iE : WordInterface E}
    {callee : PPTCertificate D iI iJ} (h : StepPolyBounded callee c d)
    (caller : PPTCertificate A iJ iE)
    (steady : ∀ (p : PPTParam n) (b : ℕ) (w : List Bool),
      caller.growth ⟨p.secParam, b, p.corrupted⟩ w ≤ caller.growth p w)
    (budget : PPTParam n → List Bool → ℕ)
    (hbudget : ComputableInPolyTime (fun x : PPTParam n × List Bool => budget x.1 x.2)
      (encProd (encPPTParam n) encBits) encUnary)
    (sends : ∀ (p : PPTParam n) (req : iE.Channel × List Bool)
      (s : (A p.secParam p.corrupted).State),
      OracleComp.IsCostBounded iJ.requestCost
        (((A p.secParam p.corrupted).handle (iE.decodeQuery req.1 req.2)).run s)
        (budget p req.2)) :
    Machine.IsPPTFamily (fun κ C => (A κ C).comp (D κ C)) iI iE := by
  have hpow := (ComputableInPolyTime.unary_pow d).comp hbudget
  refine caller.isPPT_comp_of_steady_budget callee steady budget
    (fun p w => c * budget p w ^ d) hbudget (by realize_ppt) sends fun p w q s y hfit hy => ?_
  have hrate : c * ((iJ.request q).length + 1) ^ d ≤
      c * budget p w ^ d * ((iJ.request q).length + 1) :=
    (Nat.mul_le_mul_left c (Nat.pow_le_pow_left hfit d)).trans
      (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  obtain ⟨hr, hs⟩ := h p q s y hy
  exact ⟨hr.trans (Nat.add_le_add_left hrate _), hs.trans (Nat.add_le_add_left hrate _)⟩

/-! ### Embedding two-party protocols on a pair of parties -/

private def pairParam {n : ℕ} (p0 p1 : Fin n) (hne : p0 ≠ p1) (p : PPTParam n) : PPTParam 2 :=
  ⟨p.secParam, p.replyBound, pairCorrupt p0 p1 hne p.corrupted⟩

private theorem computable_pairParam {n : ℕ} (p0 p1 : Fin n) (hne : p0 ≠ p1) :
    ComputableInPolyTime (pairParam p0 p1 hne) (encPPTParam n) (encPPTParam 2) := by
  have hc : ComputableInPolyTime (pairCorrupt p0 p1 hne)
      (encFinite (Finset (Fin n))) (encFinite (Finset (Fin 2))) := .of_finite _
  realize_ppt [pairParam]

private def remapPartyWord {n : ℕ} [NeZero n] {In Out : Type} (inPort : WordPort In Out)
    (p0 p1 : Fin n) (hne : p0 ≠ p1) (w : List Bool) : List Bool :=
  let q := (WordPort.party (n := n) inPort).queryDecoder.decode w
  match pairIndex p0 p1 hne q.1 with
  | some role => (WordPort.party (n := 2) inPort).query (role, q.2)
  | none => []

private theorem computable_remapPartyWord {n : ℕ} [NeZero n] {In Out : Type}
    (inPort : WordPort In Out) (p0 p1 : Fin n) (hne : p0 ≠ p1) :
    ComputableInPolyTime (remapPartyWord inPort p0 p1 hne) encBits encBits := by
  have hdec := (WordPort.party (n := n) inPort).queryDecoder.computableInPolyTime
  refine ((ComputableInPolyTime.fst _ _).comp hdec).finite_cases (branch := fun i w =>
      match pairIndex p0 p1 hne i with
      | some role => (WordPort.party (n := 2) inPort).query
          (role, ((WordPort.party (n := n) inPort).queryDecoder.decode w).2)
      | none => []) fun i => ?_
  cases pairIndex p0 p1 hne i with
  | none => exact .const []
  | some role =>
    exact ((ComputableInPolyTime.const (encIn := encBits) (encOut := encFinEnum (Fin 2)) role).prod
      ((ComputableInPolyTime.snd _ _).comp hdec)).encoding_comp

private theorem length_partyQuery_two_le {n : ℕ} [NeZero n] {In Out : Type}
    (inPort : WordPort In Out) (role : Fin 2) (i : Fin n) (x : In) :
    ((WordPort.party (n := 2) inPort).query (role, x)).length ≤
      ((WordPort.party (n := n) inPort).query (i, x)).length + 2 := by
  have hr : role.val ≤ 1 := by omega
  change (encProd (encFinEnum (Fin 2)) inPort.query (role, x)).length ≤
    (encProd (encFinEnum (Fin n)) inPort.query (i, x)).length + 2
  enc_len [encFinEnum_fin_apply]

private theorem polyBounded_comp_prod {α β : Type} {eA : α ↪ List Bool} {eB : β ↪ List Bool}
    {g : β → List Bool → ℕ}
    (hg : PolyBounded (fun x : β × List Bool => (encProd eB encBits x).length)
      (fun x => g x.1 x.2))
    {p : α → β} (hp : ComputableInPolyTime p eA eB)
    {f : List Bool → List Bool} (hf : ComputableInPolyTime f encBits encBits) :
    PolyBounded (fun x : α × List Bool => (encProd eA encBits x).length)
      (fun x => g (p x.1) (f x.2)) :=
  hg.comp (g := fun x : α × List Bool => (p x.1, f x.2))
    ((hp.comp (.fst eA encBits)).prod (hf.comp (.snd eA encBits))).polyBounded_length

private theorem decode_remap_party {n : ℕ} [NeZero n] {In Out : Type}
    (inPort : WordPort In Out) {p0 p1 : Fin n} {hne : p0 ≠ p1} {w : List Bool} {role : Fin 2}
    (hr : pairIndex p0 p1 hne ((WordPort.party (n := n) inPort).queryDecoder.decode w).1 =
      some role) :
    (WordPort.party (n := 2) inPort).queryDecoder.decode (remapPartyWord inPort p0 p1 hne w) =
      (role, ((WordPort.party (n := n) inPort).queryDecoder.decode w).2) := by
  dsimp only [remapPartyWord]
  rw [hr]
  exact (WordPort.party (n := 2) inPort).queryDecoder.decode_enc _

private theorem handle_inl_congr {n : ℕ} {In Out NQ NR : Type}
    (M : Machine OracleSpec.empty (protocolSpec n In Out NQ NR))
    {q₁ q₂ : Fin n × In} (h : q₁ = q₂) (s : M.State) :
    (M.handle (.inl q₁)).run s = (M.handle (.inl q₂)).run s := h ▸ rfl

private theorem embedPair_handle_ppt {n : ℕ} [NeZero n] {In Out NQ NR : Type}
    (inPort : WordPort In Out) (backPort : WordPort NQ NR) (p0 p1 : Fin n) (hne : p0 ≠ p1)
    {π : Protocol 2 In Out NQ NR}
    (cert : PPTCertificate π WordInterface.empty
      (WordInterface.protocol (WordPort.party inPort) backPort)) :
    let iN := WordInterface.protocol (WordPort.party (n := n) inPort) backPort
    IsOraclePPTOn (encHandlerCall (encPPTParam n) (encFinite iN.Channel) encBits)
      (encProd encBits encBits)
      (fun x => wordHandle (π.embedPair p0 p1 hne) WordInterface.empty iN
        (fun κ C => cert.codec κ (pairCorrupt p0 p1 hne C)) x.1 x.2.1 x.2.2) := by
  intro iN
  let E := encHandlerCall (encPPTParam n) (encFinite iN.Channel) encBits
  let pN := WordPort.party (n := n) inPort
  let pp := pairParam p0 p1 hne
  let ch2 := (WordInterface.protocol (WordPort.party (n := 2) inPort) backPort).Channel
  have hw : ComputableInPolyTime (fun x : PPTParam n × (iN.Channel × List Bool) × List Bool =>
      x.2.1.2) E encBits := by unfold E encHandlerCall; realize_ppt
  have hp : ComputableInPolyTime (fun x : PPTParam n × (iN.Channel × List Bool) × List Bool =>
      pp x.1) E (encPPTParam 2) := (computable_pairParam p0 p1 hne).comp (.fst _ _)
  have hs : ComputableInPolyTime (fun x : PPTParam n × (iN.Channel × List Bool) × List Bool =>
      x.2.2) E encBits := by unfold E encHandlerCall; realize_ppt
  have hrun (c : ch2) {f : List Bool → List Bool} (hf : ComputableInPolyTime f encBits encBits) :=
    cert.handle.preprocess (hp.prod
      (((ComputableInPolyTime.const (encOut := encFinite ch2) c).prod (hf.comp hw)).prod hs))
  refine IsOraclePPTOn.finite_cases (tagEncoding := encFinite iN.Channel)
    (tag := fun x : PPTParam n × (iN.Channel × List Bool) × List Bool => x.2.1.1)
    (branch := fun ch x => wordHandle (π.embedPair p0 p1 hne) WordInterface.empty iN
      (fun κ C => cert.codec κ (pairCorrupt p0 p1 hne C)) x.1 (ch, x.2.1.2) x.2.2)
    (by unfold encHandlerCall; realize_ppt) ?_
  rintro (⟨⟩ | ⟨⟩)
  · refine (IsOraclePPTOn.finite_cases (tagEncoding := encFinEnum (Fin n))
      (tag := fun x : PPTParam n × (iN.Channel × List Bool) × List Bool =>
        (pN.queryDecoder.decode x.2.1.2).1)
      ((ComputableInPolyTime.fst _ _).comp (pN.queryDecoder.computableInPolyTime.comp hw))
      (branch := fun i x => match pairIndex p0 p1 hne i with
        | some _ => wordHandle π WordInterface.empty
            (WordInterface.protocol (WordPort.party inPort) backPort) cert.codec (pp x.1)
            (.inl (), remapPartyWord inPort p0 p1 hne x.2.1.2) x.2.2
        | none => pure (pN.reply none, (cert.codec (pp x.1).secParam (pp x.1).corrupted).enc
            ((cert.codec (pp x.1).secParam (pp x.1).corrupted).decode x.2.2))) fun i => ?_).congr
      fun ⟨p, ⟨_, w⟩, sw⟩ _ _ _ => congrArg (fun m => ProbOracleComp.runWith _ m _) ?_
    · cases pairIndex p0 p1 hne i with
      | none =>
        exact ((ComputableInPolyTime.const (pN.reply none)).prod
          (cert.normalize.comp (hp.prod hs))).isOraclePPTOn
      | some _ => exact hrun (.inl ()) (computable_remapPartyWord inPort p0 p1 hne)
    · dsimp only [wordHandle, iN, pN, pp, WordInterface.protocol, WordInterface.sum,
        WordInterface.net, Protocol.embedPair, pairParam, StateT.run]
      cases hr : pairIndex p0 p1 hne ((WordPort.party (n := n) inPort).queryDecoder.decode w).1
      · rfl
      · dsimp only
        rw [decode_remap_party inPort hr]
        rfl
  · exact (hrun (.inr ()) .id').congr fun _ _ _ _ => rfl

private theorem embedPair_preserve {n : ℕ} [NeZero n] {In Out NQ NR : Type}
    (inPort : WordPort In Out) (backPort : WordPort NQ NR)
    (p0 p1 : Fin n) (hne : p0 ≠ p1) {π : Protocol 2 In Out NQ NR}
    (cert : PPTCertificate π WordInterface.empty
      (WordInterface.protocol (WordPort.party inPort) backPort))
    (p : PPTParam n)
    (req : (WordInterface.protocol (WordPort.party (n := n) inPort) backPort).Channel × List Bool)
    (s : (π.embedPair p0 p1 hne p.secParam p.corrupted).State) (res : List Bool × List Bool)
    (hres : res ∈ OracleComp.support (wordHandle (π.embedPair p0 p1 hne) WordInterface.empty
      (WordInterface.protocol (WordPort.party inPort) backPort)
      (fun κ C => cert.codec κ (pairCorrupt p0 p1 hne C)) p req
      ((cert.codec p.secParam (pairCorrupt p0 p1 hne p.corrupted)).enc s))) :
    res.2.length ≤ ((cert.codec p.secParam (pairCorrupt p0 p1 hne p.corrupted)).enc s).length +
      (cert.growth (pairParam p0 p1 hne p) req.2 +
        cert.growth (pairParam p0 p1 hne p) (remapPartyWord inPort p0 p1 hne req.2)) := by
  rcases req with ⟨⟨⟩ | ⟨⟩, w⟩
  · obtain ⟨y, hy, rfl⟩ := mem_wordHandle_enc_iff.mp hres
    dsimp only [WordInterface.protocol, WordInterface.sum, WordInterface.net,
      Protocol.embedPair, StateT.run] at hy
    cases hr : pairIndex p0 p1 hne ((WordPort.party (n := n) inPort).queryDecoder.decode w).1 with
    | none =>
      simp only [hr] at hy
      exact (WordInterface.eq_of_mem_lowerWith_pure hy) ▸ Nat.le_add_right _ _
    | some role =>
      simp only [hr] at hy
      refine (cert.preserve (pairParam p0 p1 hne p)
        (.inl (), remapPartyWord inPort p0 p1 hne w) s _ (mem_wordHandle_enc_iff.mpr ?_)).trans
        (Nat.add_le_add_left (Nat.le_add_left _ _) _)
      exact ⟨y, handle_inl_congr (π p.secParam (pairCorrupt p0 p1 hne p.corrupted))
        (decode_remap_party inPort hr).symm s ▸ hy, rfl⟩
  · exact (cert.preserve (pairParam p0 p1 hne p) (.inr (), w) s res hres).trans
      (Nat.add_le_add_left (Nat.le_add_right _ _) _)

/-- Certificate for a two-party protocol embedded on distinct parties `p0`, `p1` of `n ≥ 1`, with
the two-party state codec at the restricted corruption set. -/
noncomputable def PPTCertificate.embedPair {n : ℕ} [NeZero n] {In Out NQ NR : Type}
    {inPort : WordPort In Out} {backPort : WordPort NQ NR} {π : Protocol 2 In Out NQ NR}
    (cert : PPTCertificate π WordInterface.empty
      (WordInterface.protocol (WordPort.party inPort) backPort))
    (p0 p1 : Fin n) (hne : p0 ≠ p1) :
    PPTCertificate (π.embedPair p0 p1 hne) WordInterface.empty
      (WordInterface.protocol (WordPort.party inPort) backPort) :=
  have hpp := computable_pairParam p0 p1 hne
  { codec := fun κ C => cert.codec κ (pairCorrupt p0 p1 hne C)
    init := cert.init.preprocess hpp
    handle := embedPair_handle_ppt inPort backPort p0 p1 hne cert
    normalize := cert.normalize.comp ((hpp.comp (.fst _ _)).prod (.snd _ _))
    growth := fun p w => cert.growth (pairParam p0 p1 hne p) w +
      cert.growth (pairParam p0 p1 hne p) (remapPartyWord inPort p0 p1 hne w)
    growth_poly := (polyBounded_comp_prod cert.growth_poly hpp .id').add
      (polyBounded_comp_prod cert.growth_poly hpp (computable_remapPartyWord inPort p0 p1 hne))
    preserve := embedPair_preserve inPort backPort p0 p1 hne cert }

/-- Pair embedding preserves `StepPolyBounded`; the factor `3 ^ d` absorbs the longer encoding of
the two-party role index. -/
theorem StepPolyBounded.embedPair {n c d : ℕ} [NeZero n] {In Out NQ NR : Type}
    {inPort : WordPort In Out} {backPort : WordPort NQ NR} {π : Protocol 2 In Out NQ NR}
    {cert : PPTCertificate π WordInterface.empty
      (WordInterface.protocol (WordPort.party inPort) backPort)}
    (h : StepPolyBounded cert c d) (p0 p1 : Fin n) (hne : p0 ≠ p1) :
    StepPolyBounded (cert.embedPair p0 p1 hne) (c * 3 ^ d) d := fun p q s y hy => by
  have hscale {k l : ℕ} (hkl : k ≤ l + 2) : c * (k + 1) ^ d ≤ c * 3 ^ d * (l + 1) ^ d := by
    rw [Nat.mul_assoc, ← Nat.mul_pow]
    exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by omega) d)
  rcases q with ⟨i, x⟩ | bq
  · dsimp only [Protocol.embedPair] at hy
    cases hr : pairIndex p0 p1 hne i with
    | none =>
      simp only [hr] at hy
      obtain rfl := WordInterface.eq_of_mem_lowerWith_pure hy
      exact ⟨Nat.zero_le _, Nat.le_add_right _ _⟩
    | some role =>
      simp only [hr] at hy
      obtain ⟨h1, h2⟩ := h (pairParam p0 p1 hne p) (.inl (role, x)) s y hy
      have hle := hscale (length_partyQuery_two_le inPort role i x)
      exact ⟨h1.trans (Nat.add_le_add_left hle _), h2.trans (Nat.add_le_add_left hle _)⟩
  · obtain ⟨h1, h2⟩ := h (pairParam p0 p1 hne p) (.inr bq) s y hy
    have hle := hscale (Nat.le_add_right (backPort.query bq).length 2)
    exact ⟨h1.trans (Nat.add_le_add_left hle _), h2.trans (Nat.add_le_add_left hle _)⟩

/-! ### Composition of a query-bounded hybrid protocol over a constant-reply party port -/

section ComposeQueryBounded

variable {n : ℕ} {In Out NetQ NetR SubIn SubOut NQ NR : Type}

private theorem repliesFitOn_liftParty_of_le {α State NQ' NR' : Type}
    (subParty : WordPort (Fin n × SubIn) (Option SubOut)) (nq : WordPort NQ' NR')
    (D : Machine OracleSpec.empty (protocolSpec n SubIn SubOut NQ' NR'))
    {b cap Rsub : ℕ} (hRsub : ∀ r, (subParty.reply r).length ≤ Rsub) (hcap : Rsub ≤ cap)
    (o : WordInterface.empty.Channel × List Bool → StateT State PMF (List Bool))
    (prog : ProbOracleComp (partySpec n SubIn SubOut) α) (sD : D.State) (t : State) :
    RepliesFitOn D WordInterface.empty (WordInterface.protocol subParty nq) b cap o
      (liftParty prog) sD t := by
  induction prog using ProbOracleComp.induction generalizing sD t with
  | pure a => exact .pure a sD t
  | sample_bind _ _ ih =>
    rw [liftParty_bind, liftParty_sample]
    exact .coin fun u => ih u sD t
  | query_bind _ _ ih =>
    rw [liftParty_bind, liftParty_query]
    exact .query (fun x _ => (hRsub x.1.1).trans hcap) fun x _ => ih x.1.1 x.1.2 x.2

private theorem runFrom_liftParty_bounds {α NQ' NR' : Type}
    (subParty : WordPort (Fin n × SubIn) (Option SubOut)) (nq : WordPort NQ' NR')
    (m : Machine OracleSpec.empty (protocolSpec n SubIn SubOut NQ' NR'))
    (size : m.State → ℕ) (b : ℕ) {Rsub Q_hyb stepGrow : ℕ}
    (hRsub : ∀ r, (subParty.reply r).length ≤ Rsub)
    (hstep : ∀ jq s (y : Option SubOut × m.State), (subParty.query jq).length ≤ Q_hyb →
      y ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty b
        ((m.handle (.inl jq)).run s)) → size y.2 ≤ size s + stepGrow)
    (prog : ProbOracleComp (partySpec n SubIn SubOut) α) {K : ℕ}
    (hk : ProbOracleComp.IsQueryBounded prog K)
    (hqs : ProbOracleComp.QueriesSatisfy (fun jq => (subParty.query jq).length ≤ Q_hyb) prog)
    (s : m.State) (v : α × m.State)
    (hv : v ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty b
      (m.runFrom (liftParty prog) s))) :
    v.1 ∈ OracleComp.support
        (ProbOracleComp.lowerWith (WordInterface.protocol subParty nq) Rsub (liftParty prog)) ∧
      size v.2 ≤ size s + K * stepGrow := by
  rw [support_lowerWith_liftParty]
  induction prog using ProbOracleComp.induction generalizing K s v with
  | pure a =>
    rw [liftParty_pure, Machine.runFrom_pure] at hv
    obtain rfl := OracleComp.eq_of_mem_supportWith_pure hv
    exact ⟨by simp [ProbOracleComp.lowerWith, OracleComp.support], Nat.le_add_right _ _⟩
  | sample_bind j cont ih =>
    rw [ProbOracleComp.sample_unifFin] at hk hqs
    supp_cases hv [liftParty_bind, liftParty_sample, Machine.runFrom_bind, Machine.runFrom_sample,
      bind_map_left, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
      ProbOracleComp.simulate_sample] with ⟨u, -, hu⟩
    obtain ⟨hsup, hlen⟩ := ih u ((OracleComp.IsCostBounded.liftBind_iff.mp hk).2 u)
      ((OracleComp.QueriesSatisfy.liftBind_iff.mp hqs).2 u) s v hu
    rw [ProbOracleComp.lowerWith_bind, ProbOracleComp.lowerWith_sample]
    exact ⟨OracleComp.mem_supportWith_bind_iff.mpr
      ⟨u, by simp [ProbOracleComp.support_sample], hsup⟩, by simpa using hlen⟩
  | query_bind jq cont ih =>
    have hks := OracleComp.IsCostBounded.liftBind_iff.mp hk
    have hqs' := OracleComp.QueriesSatisfy.liftBind_iff.mp hqs
    supp_cases hv [liftParty_bind, liftParty_query jq.1 jq.2, Machine.runFrom_bind, queryParty,
      Machine.runFrom_query, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind] with
      ⟨y, hy, hvy⟩
    obtain ⟨hsup, h2⟩ := ih y.1 (hks.2 y.1) (hqs'.2 y.1) y.2 v hvy
    rw [ProbOracleComp.lowerWith_bind]
    refine ⟨OracleComp.mem_supportWith_bind_iff.mpr
      ⟨y.1, WordInterface.mem_support_lowerWith_query _ jq y.1 Rsub (hRsub y.1), hsup⟩, ?_⟩
    have := hstep jq s y hqs'.1 hy
    simp only [Sum.elim_inr] at hks h2
    rw [← Nat.sub_add_cancel hks.1, Nat.add_mul, Nat.one_mul]
    omega

private theorem mem_lowerWith_runFrom_hybridWrap_inr_inr
    (M : Machine (partySpec n SubIn SubOut) (protocolSpec n In Out NetQ NetR))
    (P : Machine OracleSpec.empty
      (protocolSpec n SubIn SubOut (RoutedNetQ n SubIn NQ) (RoutedNetR SubOut NR)))
    {q : Fin n × In ⊕ (NetQ ⊕ RoutedNetQ n SubIn NQ)}
    (sq : RoutedNetQ n SubIn NQ) (hq : q = .inr (.inr sq)) (s1 : M.State) (s2 : P.State)
    (limit : ℕ)
    {v : (protocolSpec n In Out (NetQ ⊕ RoutedNetQ n SubIn NQ) (NetR ⊕ RoutedNetR SubOut NR)
      q × (UC.hybridWrap (NQ := RoutedNetQ n SubIn NQ)
        (NR := RoutedNetR SubOut NR) M).State) × P.State}
    (hv : v ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty limit
      (P.runFrom ((UC.hybridWrap (NQ := RoutedNetQ n SubIn NQ)
        (NR := RoutedNetR SubOut NR) M).handle q s1) s2))) :
    ∃ y ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty limit
        ((P.handle (.inr sq)).run s2)),
      v.1.2 = s1 ∧ v.2 = y.2 := by
  subst hq
  dsimp only [UC.hybridWrap, UC.hybridWrapWith, protocolSpec] at hv
  have h1 := hybridWrap_handle_inr_inr (NQ := RoutedNetQ n SubIn NQ)
    (NR := RoutedNetR SubOut NR) M sq s1
  dsimp only [UC.hybridWrap, UC.hybridWrapWith, StateT.run] at h1
  rw [h1, Machine.runFrom_map, Machine.runFrom_query, ProbOracleComp.lowerWith,
    ProbOracleComp.simulate_map] at hv
  obtain ⟨y, hy, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hv
  exact ⟨y, hy, rfl, rfl⟩

section

variable [NeZero n]
  {ρ : HybridProtocol n In Out NetQ NetR SubIn SubOut}
  {D : ℕ → Finset (Fin n) → Machine OracleSpec.empty
    (protocolSpec n SubIn SubOut (RoutedNetQ n SubIn NQ) (RoutedNetR SubOut NR))}
  {party : WordPort (Fin n × In) (Option Out)} {net : WordPort NetQ NetR}
  {subInPort : WordPort SubIn SubOut} {subNet : WordPort NQ NR}

private theorem compose_of_queryBounded_fits
    (d : PPTCertificate D WordInterface.empty
      (WordInterface.protocol (WordPort.party (n := n) subInPort)
        (WordPort.sum (WordPort.party (n := n) subInPort) subNet)))
    {Rsub cD dD : ℕ}
    (hRsub : ∀ r, ((WordPort.party (n := n) subInPort).reply r).length ≤ Rsub)
    (hD : ∀ (p : PPTParam n) q s y,
      y ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty p.replyBound
        (((D p.secParam p.corrupted).handle q).run s)) →
      ((WordInterface.protocol (WordPort.party (n := n) subInPort)
          (WordPort.sum (WordPort.party (n := n) subInPort) subNet)).reply q y.1).length ≤
        gluePoly cD dD (4 * p.secParam + 2 * Nat.card (Finset (Fin n)) +
          4 * Nat.card (WordInterface.protocol (WordPort.party (n := n) subInPort)
            (WordPort.sum (WordPort.party (n := n) subInPort) subNet)).Channel +
          2 * ((WordInterface.protocol (WordPort.party (n := n) subInPort)
            (WordPort.sum (WordPort.party (n := n) subInPort) subNet)).request q).length +
          ((d.codec p.secParam p.corrupted).enc s).length + 8))
    (x : PPTParam n × ((WordInterface.protocol party
      (WordPort.sum net (WordPort.sum (WordPort.party (n := n) subInPort) subNet))).Channel ×
      List Bool) × List Bool)
    {σ₀ : Type} (o : WordInterface.empty.Channel × List Bool → StateT σ₀ PMF (List Bool))
    (s1 : (ρ x.1.secParam x.1.corrupted).State) (t : σ₀) :
    RepliesFitOn (D x.1.secParam x.1.corrupted) WordInterface.empty
      (WordInterface.protocol (WordPort.party (n := n) subInPort)
        (WordPort.sum (WordPort.party (n := n) subInPort) subNet))
      x.1.replyBound
      (max Rsub (gluePoly cD dD (4 * x.1.secParam + 2 * Nat.card (Finset (Fin n)) +
        4 * Nat.card (WordInterface.protocol (WordPort.party (n := n) subInPort)
          (WordPort.sum (WordPort.party (n := n) subInPort) subNet)).Channel +
        2 * ((WordPort.sum net (WordPort.sum (WordPort.party (n := n) subInPort) subNet)).query
          ((WordPort.sum net (WordPort.sum (WordPort.party (n := n) subInPort)
            subNet)).queryDecoder.decode x.2.1.2)).length +
        ((d.codec x.1.secParam x.1.corrupted).enc
          ((d.codec x.1.secParam x.1.corrupted).decode (dropDelimited x.2.2))).length + 8)))
      o (((UC.hybridWrap (ρ x.1.secParam x.1.corrupted)).handle
        ((WordInterface.protocol party (WordPort.sum net
          (WordPort.sum (WordPort.party (n := n) subInPort) subNet))).decodeQuery
          x.2.1.1 x.2.1.2)).run s1)
      ((d.codec x.1.secParam x.1.corrupted).decode (dropDelimited x.2.2)) t := by
  rcases x with ⟨p, ⟨⟨⟩ | ⟨⟩, w⟩, sw⟩
  · exact repliesFitOn_liftParty_of_le _ _ _ hRsub (le_max_left _ _) o _ _ _
  · dsimp only [WordInterface.protocol, WordInterface.sum, WordInterface.net,
      WordInterface.decodeQuery]
    cases (net.sum ((subInPort.party (n := n)).sum subNet)).queryDecoder.decode w with
    | inl oq => exact ((hybridWrap_handle_inr_inl _ oq s1).trans (liftParty_map _ _).symm) ▸
      repliesFitOn_liftParty_of_le _ _ _ hRsub (le_max_left _ _) o _ _ _
    | inr sq =>
      rw [hybridWrap_handle_inr_inr, map_eq_bind_pure_comp]
      refine .query (fun z hz => (hD p (.inr sq) _ z.1
        (ProbOracleComp.mem_support_of_mem o hz)).trans ((gluePoly_mono_right cD dD ?_).trans
          (le_max_right _ _))) fun z _ => .pure _ z.1.2 z.2
      exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_left
        (Nat.mul_le_mul_left 2 (Nat.le_succ _)) _) _) _

private theorem compose_of_queryBounded_liftStep
    (certρ : PPTCertificate ρ (WordInterface.net (WordPort.party (n := n) subInPort))
      (WordInterface.protocol party net))
    (d : PPTCertificate D WordInterface.empty
      (WordInterface.protocol (WordPort.party (n := n) subInPort)
        (WordPort.sum (WordPort.party (n := n) subInPort) subNet)))
    {Rsub cDG dDG : ℕ} (K Q_hyb extra : ℕ)
    (hRsub : ∀ r, ((WordPort.party (n := n) subInPort).reply r).length ≤ Rsub)
    (hD : ∀ (p : PPTParam n) (jq : Fin n × SubIn) (s : (D p.secParam p.corrupted).State)
      (y : Option SubOut × (D p.secParam p.corrupted).State),
      y ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty p.replyBound
        (((D p.secParam p.corrupted).handle (.inl jq)).run s)) →
      ((d.codec p.secParam p.corrupted).enc y.2).length ≤
        ((d.codec p.secParam p.corrupted).enc s).length + gluePoly cDG dDG
          (4 * p.secParam + 2 * Nat.card (Finset (Fin n)) +
            ((WordPort.party (n := n) subInPort).query jq).length + 6))
    (p : PPTParam n)
    (req : (WordInterface.protocol party (WordPort.sum net
      (WordPort.sum (WordPort.party (n := n) subInPort) subNet))).Channel × List Bool)
    (q : Fin n × In ⊕ (NetQ ⊕ RoutedNetQ n SubIn NQ))
    (hq_eq : (WordInterface.protocol party (WordPort.sum net
      (WordPort.sum (WordPort.party (n := n) subInPort) subNet))).decodeQuery req.1 req.2 = q)
    (s1 : (ρ p.secParam p.corrupted).State) (s2 : (D p.secParam p.corrupted).State)
    (v : ((protocolSpec n In Out (NetQ ⊕ RoutedNetQ n SubIn NQ) (NetR ⊕ RoutedNetR SubOut NR)
      ((WordInterface.protocol party (WordPort.sum net
        (WordPort.sum (WordPort.party (n := n) subInPort) subNet))).decodeQuery req.1 req.2)) ×
      (ρ p.secParam p.corrupted).State) × (D p.secParam p.corrupted).State)
    (prog : ProbOracleComp (partySpec n SubIn SubOut)
      (protocolSpec n In Out (NetQ ⊕ RoutedNetQ n SubIn NQ) (NetR ⊕ RoutedNetR SubOut NR) q ×
        (ρ p.secParam p.corrupted).State))
    (hb : ProbOracleComp.IsQueryBounded prog K)
    (hq : ProbOracleComp.QueriesSatisfy
      (fun jq => ((WordPort.party (n := n) subInPort).query jq).length ≤ Q_hyb) prog)
    (heq : (((UC.hybridWrap (ρ p.secParam p.corrupted)).handle q).run s1) =
      liftParty (NetQ := RoutedNetQ n SubIn NQ) (NetR := RoutedNetR SubOut NR) prog)
    (hv : v ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty p.replyBound
      ((D p.secParam p.corrupted).runFrom
        (((UC.hybridWrap (ρ p.secParam p.corrupted)).handle
          ((WordInterface.protocol party (WordPort.sum net
            (WordPort.sum (WordPort.party (n := n) subInPort) subNet))).decodeQuery
            req.1 req.2)).run s1) s2))) :
    (((certρ.hybridWrap (nq := WordPort.sum (WordPort.party (n := n) subInPort) subNet)).codec
        p.secParam p.corrupted).enc v.1.2).length ≤
      (((certρ.hybridWrap (nq := WordPort.sum (WordPort.party (n := n) subInPort) subNet)).codec
        p.secParam p.corrupted).enc s1).length +
        (certρ.hybridWrap (nq := WordPort.sum (WordPort.party (n := n) subInPort) subNet)).growth
          ⟨p.secParam, Rsub, p.corrupted⟩ req.2 ∧
      ((d.codec p.secParam p.corrupted).enc v.2).length ≤
        ((d.codec p.secParam p.corrupted).enc s2).length +
          max (K * gluePoly cDG dDG (4 * p.secParam + 2 * Nat.card (Finset (Fin n)) + Q_hyb + 6))
            extra := by
  subst hq_eq
  rw [heq] at hv
  obtain ⟨hsup, hdLen⟩ := runFrom_liftParty_bounds (WordPort.party (n := n) subInPort)
    (WordPort.sum (WordPort.party (n := n) subInPort) subNet) (D p.secParam p.corrupted)
    (fun s => ((d.codec p.secParam p.corrupted).enc s).length) p.replyBound hRsub
    (fun jq s y hjq hy => (hD p jq s y hy).trans (Nat.add_le_add_left
      (gluePoly_mono_right cDG dDG (Nat.add_le_add_right (Nat.add_le_add_left hjq _) 6)) _))
    prog hb hq s2 v hv
  exact ⟨(certρ.hybridWrap (nq := _)).preserve ⟨p.secParam, Rsub, p.corrupted⟩ req s1 _
    (mem_wordHandle_enc_iff.mpr ⟨v.1, heq ▸ hsup, rfl⟩),
    hdLen.trans (Nat.add_le_add_left (le_max_left _ _) _)⟩

/-- Strict-PPT composition theorem for `UC.compose ρ σ`: composes a strict-PPT hybrid protocol
`ρ` whose activations make at most `K` queries to `WordPort.party subInPort` of query-word length
at most `Q_hyb` (where `WordPort.party subInPort` replies fit in `Rsub` bits) with any
`Protocol.IsPPT` subprotocol `σ`. -/
theorem HybridProtocol.IsPPT.compose_of_queryBounded
    {σ : Protocol n SubIn SubOut NQ NR}
    (hρ : ρ.IsPPT party net (WordPort.party subInPort))
    (hσ : σ.IsPPT (WordPort.party subInPort) subNet)
    (Rsub : ℕ) (hRsub : ∀ r, ((WordPort.party (n := n) subInPort).reply r).length ≤ Rsub)
    (K Q_hyb : ℕ)
    (hK : ∀ κ C q s, ProbOracleComp.IsQueryBounded (((ρ κ C).handle q).run s) K)
    (hQ : ∀ κ C q s, ProbOracleComp.QueriesSatisfy
      (fun jq => ((WordPort.party (n := n) subInPort).query jq).length ≤ Q_hyb)
      (((ρ κ C).handle q).run s)) :
    (UC.compose ρ σ).IsPPT party
      (WordPort.sum net (WordPort.sum (WordPort.party subInPort) subNet)) := by
  rcases hρ, hσ with ⟨⟨certρ⟩, ⟨d₀⟩⟩
  let subRouted := WordPort.sum (WordPort.party (n := n) subInPort) subNet
  let compNet := WordPort.sum net subRouted
  let a := certρ.hybridWrap (nq := subRouted)
  let d := d₀.routeCorrupt (WordPort.computable_partyIndex subInPort)
  let reqLen : List Bool → ℕ := fun w => (compNet.query (compNet.queryDecoder.decode w)).length
  obtain ⟨cD, dD, cDG, dDG, _, _, _, _, hD⟩ := d.exists_empty_handle_bounds
  have hqLen : ComputableInPolyTime reqLen encBits encUnary :=
    ComputableInPolyTime.length_bits.comp compNet.queryDecoder.computableInPolyTime.encoding_comp
  have _ := d.normalize
  refine ⟨PPTCertificate.compOfReachable a d
    (fun x => max Rsub (gluePoly cD dD (4 * x.1.secParam + 2 * Nat.card (Finset (Fin n)) +
      4 * Nat.card (WordInterface.protocol (WordPort.party (n := n) subInPort) subRouted).Channel +
      2 * reqLen x.2.1.2 + ((d.codec x.1.secParam x.1.corrupted).enc
        ((d.codec x.1.secParam x.1.corrupted).decode (dropDelimited x.2.2))).length + 8)))
    (by
      unfold encHandlerCall gluePoly
      realize_ppt)
    (fun x _ o t => compose_of_queryBounded_fits d hRsub
      (fun p q s y hy => (hD p q s y hy).1) x o _ t)
    (fun p w => 2 * a.growth ⟨p.secParam, Rsub, p.corrupted⟩ w +
      max (K * gluePoly cDG dDG (4 * p.secParam + 2 * Nat.card (Finset (Fin n)) + Q_hyb + 6))
        (gluePoly cDG dDG (4 * p.secParam + 2 * Nat.card (Finset (Fin n)) + reqLen w + 6)))
    (by growth_poly [a.growth_poly, gluePoly, encPPTParam_apply, encPPTParamFields]) ?_⟩
  intro p req s codec w r hr
  simp only [wordHandle, Machine.comp, StateT.run, ProbOracleComp.lowerWith,
    ProbOracleComp.simulate_map, Functor.map_map] at hr
  obtain ⟨v, hv, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hr
  rw [(codec p.secParam p.corrupted).decode_enc s] at hv
  have ⟨h1, h2⟩ : ((a.codec _ _).enc v.1.2).length ≤ ((a.codec _ _).enc s.1).length +
      a.growth ⟨p.secParam, Rsub, p.corrupted⟩ req.2 ∧
      ((d.codec _ _).enc v.2).length ≤ ((d.codec _ _).enc s.2).length +
      max (K * gluePoly cDG dDG (4 * p.secParam + 2 * Nat.card (Finset (Fin n)) + Q_hyb + 6))
        (gluePoly cDG dDG (4 * p.secParam + 2 * Nat.card (Finset (Fin n)) + reqLen req.2 + 6)) := by
    let lift := compose_of_queryBounded_liftStep certρ d K Q_hyb
      (gluePoly cDG dDG (4 * p.secParam + 2 * Nat.card (Finset (Fin n)) + reqLen req.2 + 6))
      hRsub (fun p' jq => (hD p' (.inl jq) · · · |>.2)) p req
    rcases req with ⟨⟨⟩ | ⟨⟩, rw_⟩
    · exact lift _ rfl s.1 s.2 v _ (hK _ _ _ _) (hQ _ _ _ _) (hybridWrap_handle_inl _ _ _) hv
    · cases hdec : compNet.queryDecoder.decode rw_ with
      | inl oq =>
        exact lift _ (congrArg Sum.inr hdec) s.1 s.2 v _
          ((OracleComp.isCostBounded_map_iff _ _ _).mpr (hK _ _ _ _))
          ((OracleComp.queriesSatisfy_map_iff _ _).mpr (hQ _ _ _ _))
          ((hybridWrap_handle_inr_inl _ oq s.1).trans (liftParty_map _ _).symm) hv
      | inr sq =>
        obtain ⟨y', hy', hy1, hy2⟩ := mem_lowerWith_runFrom_hybridWrap_inr_inr
          (ρ p.secParam p.corrupted) (corruptRouter p.corrupted (σ p.secParam p.corrupted))
          sq (congrArg Sum.inr hdec) s.1 s.2 p.replyBound hv
        rw [hy1, hy2]
        refine ⟨Nat.le_add_right _ _, (hD p (.inr sq) s.2 y' hy').2.trans (Nat.add_le_add_left
          ((gluePoly_mono_right cDG dDG ?_).trans (le_max_right _ _)) _)⟩
        dsimp only [reqLen]
        rw [hdec]
        exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.le_succ _) _) 6
  change (encProd (a.codec _ _).enc (d.codec _ _).enc (v.1.2, v.2)).length ≤
    (encProd (a.codec _ _).enc (d.codec _ _).enc (s.1, s.2)).length + _
  enc_len

end

end ComposeQueryBounded

end Cslib.Crypto.Protocols.UC
