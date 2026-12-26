/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.WordSignature
public import CslibFrontier.Crypto.Primitives.ByteString.Bits
public import CslibFrontier.Crypto.Protocols.PAKE.SequentialCombiner
public import CslibFrontier.Crypto.Protocols.PAKE.WPA3SAE.Dragonfly
public import CslibFrontier.Foundations.Data.BitString.Basic
import CslibFrontier.Tactic.SuppCases

/-!
# WPA3 SAE, SAEv2/SAEv3, and SAE-PK Protocol Specification, Attacks, and Completeness

Formalizes the full WPA3 SAE key schedule and Confirm exchange (`hostap` `src/common/sae.c` and
RFC 7664 §§3.3–3.4), modeled abstractions of the authentication-hardened variants `SAEv2` and
`SAEv3` addressing the missing role/identity/SSID binding of standard IEEE 802.11 SAE (motivated
by the abstract of Chen–Pan–Sanina, EUROCRYPT 2026 / ePrint 2026/348), the canonical `StagePAKE`
instantiation bridging WPA3 SAE into `Cslib.Crypto.Protocols.PAKE.SequentialCombiner`, and both
standard WPA3 SAE-PK (`hostap` `src/common/sae_pk.c`) and a modeled encrypted-credential variant
`SAE-PK+`. Because `ChenPanSanina2026` was checked only at abstract/metadata level
(`manual/sources.md`), the concrete `lvCat` / `SAERole.toBytes` wire framings of `.saev2`,
`.saev3`, and `SAE-PK+` are modeled abstractions motivated by the ePrint 2026/348 abstract rather
than byte-level transcriptions of the unread PDF.

## Main definitions

* `Cslib.Crypto.Protocols.PAKE.WPA3SAE.SAERole`,
  `Cslib.Crypto.Protocols.PAKE.WPA3SAE.SAEVariant`: client/AP roles (`.sta`, `.ap`) and protocol
  variants (`.sae`, `.saev2`, `.saev3`).
* `Cslib.Crypto.Protocols.PAKE.WPA3SAE.saeKdfContext`,
  `Cslib.Crypto.Protocols.PAKE.WPA3SAE.saeConfirmInput`,
  `Cslib.Crypto.Protocols.PAKE.WPA3SAE.SAEKeySchedule`,
  `Cslib.Crypto.Protocols.PAKE.WPA3SAE.saeDeriveKeys`,
  `Cslib.Crypto.Protocols.PAKE.WPA3SAE.saeMakeConfirm`,
  `Cslib.Crypto.Protocols.PAKE.WPA3SAE.saeVerifyConfirm`: variant-parameterized WPA3 SAE KDF
  context, Confirm framing, key derivation, and verification.
* `Cslib.Crypto.Protocols.PAKE.WPA3SAE.WPA3SAEStageTranscript`,
  `Cslib.Crypto.Protocols.PAKE.WPA3SAE.wpa3SaeRunSession`,
  `Cslib.Crypto.Protocols.PAKE.WPA3SAE.wpa3SaeStagePAKE`: canonical
  `Cslib.Crypto.Protocols.PAKE.StagePAKE` instantiation of honest WPA3 SAE with RFC 7664 §3.3
  commit-secret sampling (`5 ≤ q`), `processCommitRfc` validation, and `saeVerifyConfirm` key
  confirmation.
* `Cslib.Crypto.Protocols.PAKE.WPA3SAE.SAEPKWrap`,
  `Cslib.Crypto.Protocols.PAKE.WPA3SAE.SAEPKConfig`,
  `Cslib.Crypto.Protocols.PAKE.WPA3SAE.saePkFingerprint`,
  `Cslib.Crypto.Protocols.PAKE.WPA3SAE.saePkSigData`,
  `Cslib.Crypto.Protocols.PAKE.WPA3SAE.saePkApConfirm`,
  `Cslib.Crypto.Protocols.PAKE.WPA3SAE.saePkStaVerify`,
  `Cslib.Crypto.Protocols.PAKE.WPA3SAE.saePkPlusApConfirm`,
  `Cslib.Crypto.Protocols.PAKE.WPA3SAE.saePkPlusStaVerify`: standard WPA3 SAE-PK (plaintext
  `K_AP` and `KeyAuth`, wrapped `M`) and fixed `SAE-PK+` (wrapping `(M, K_AP, KeyAuth)` under
  `KEK`).

## Main results

* `Cslib.Crypto.Protocols.PAKE.WPA3SAE.saeKdfContext_honest_eq`,
  `Cslib.Crypto.Protocols.PAKE.WPA3SAE.sae_honest_key_agreement`: honest-run key and mutual
  confirm agreement for `.sae`, `.saev2`, and `.saev3` under both H&P and H2E PWE modes.
* `Cslib.Crypto.Protocols.PAKE.WPA3SAE.standardSAE_sameRole_relay_attack`: password-blind
  same-role relay attack against standard `.sae` — two honest `.sta` sessions bypass the
  reflection check, derive the identical `(KCK, PMK)`, and mutually accept each other's confirm
  tags because `.sae` omits role and MAC binding from `saeConfirmInput`.
* `Cslib.Crypto.Protocols.PAKE.WPA3SAE.saev2_blocks_sameRole_relay`,
  `Cslib.Crypto.Protocols.PAKE.WPA3SAE.saev3_blocks_crossSsid_relay`,
  `Cslib.Crypto.Protocols.PAKE.WPA3SAE.saeKdfContext_saev3_injective`: structural role-binding
  and cross-SSID domain separation of `.saev2` and `.saev3`.
* `Cslib.Crypto.Protocols.PAKE.WPA3SAE.wpa3SaeStagePAKE_correct`,
  `Cslib.Crypto.Protocols.PAKE.WPA3SAE.wpa3SaeStagePAKE_commit_valid`,
  `Cslib.Crypto.Protocols.PAKE.WPA3SAE.wpa3SaeStagePAKE_accepted_sound`,
  `Cslib.Crypto.Protocols.PAKE.WPA3SAE.wpa3SaeStagePAKE_nonvacuous`,
  `Cslib.Crypto.Protocols.PAKE.WPA3SAE.wpa3SaeStagePAKE_commits_eq_passiveCommitRfcLaw`: exact
  `StagePAKE.Correct`, RFC 7664 §3.3 commit/confirm soundness, non-vacuity, and
  `passiveCommitRfcLaw` marginal equivalence for `wpa3SaeStagePAKE`.
* `Cslib.Crypto.Protocols.PAKE.WPA3SAE.saePkCheckFingerprint_eq_true_iff`,
  `Cslib.Crypto.Protocols.PAKE.WPA3SAE.saePkSigData_injective`,
  `Cslib.Crypto.Protocols.PAKE.WPA3SAE.saePk_honest_complete`,
  `Cslib.Crypto.Protocols.PAKE.WPA3SAE.saePkPlus_honest_complete`: fingerprint characterization,
  injective signature transcript framing, and exact honest-run completeness for both SAE-PK and
  SAE-PK+.

## References

* `[Harkins2015]` D. Harkins, *Dragonfly Key Exchange*, IRTF RFC 7664 (November 2015), Sections
  3.3–3.4.
* J. Malinen, `hostap` reference implementation `src/common/sae.c` (`sae_derive_keys`,
  `sae_cn_confirm`) and `src/common/sae_pk.c` (`sae_pk_hash_sig_data`, `sae_write_confirm_pk`,
  `sae_pk_valid_fingerprint`, `sae_check_confirm_pk`).
* `[ChenPanSanina2026]` S. Chen, K. Pan, and O. Sanina, *Provable Security and Privacy Analysis of
  WPA3's SAE and SAE-PK Protocols*, EUROCRYPT 2026 / IACR ePrint 2026/348 (abstract verified;
  internal PDF locators not verified).
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.PAKE.WPA3SAE

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.PAKE Cslib.Crypto.Protocols.PAKE.CPace
  Cslib.Probability

/-! ### Roles, variants, scalar framing, and SAE key/confirm transcripts -/

/-- Role of a WPA3 SAE participant: client station (`.sta`) or access point (`.ap`). -/
inductive SAERole where
  /-- Client station (STA). -/
  | sta
  /-- Access point (AP). -/
  | ap
  deriving DecidableEq, Repr

/-- Opposite role of a WPA3 SAE participant. -/
def SAERole.dual : SAERole → SAERole
  | .sta => .ap
  | .ap => .sta

/-- Involutive property of `SAERole.dual`. -/
@[simp, scoped grind =] theorem SAERole.dual_dual (r : SAERole) : r.dual.dual = r := by
  cases r <;> rfl

/-- Distinctness of a role from its dual. -/
@[simp] theorem SAERole.dual_ne_self (r : SAERole) : r.dual ≠ r := by
  cases r <;> decide

scoped grind_pattern SAERole.dual_ne_self => r.dual

/-- Canonical single-byte role tag (`0x00` for STA, `0x01` for AP). -/
def SAERole.toBytes : SAERole → List Byte
  | .sta => [0x00]
  | .ap => [0x01]

/-- `SAERole.toBytes` is injective. -/
theorem SAERole.toBytes_injective : Function.Injective SAERole.toBytes := by
  intro r₁ r₂ h
  cases r₁ <;> cases r₂ <;> simp_all [SAERole.toBytes]

/-- Protocol variant selector: standard IEEE 802.11 / WPA3 `.sae`, role/MAC-authenticated
`.saev2`, or full-transcript SSID/MAC/role-bound `.saev3` (motivated by Chen–Pan–Sanina,
ePrint 2026/348). -/
inductive SAEVariant where
  /-- Standard IEEE 802.11 / WPA3 SAE: confirm omits MACs, role, and SSID (`sae.c` line 2336). -/
  | sae
  /-- Role- and MAC-bound SAE variant: confirm binds `(ownMac, peerMac, ownRole)`. -/
  | saev2
  /-- Full-transcript SAE variant: confirm and KDF context bind `(ssid, staMac, apMac, commits)`
  and `ownRole`. -/
  | saev3
  deriving DecidableEq, Repr

/-- Canonical injective byte encoding of a `ZMod q` scalar using `CPace.leb128Encode`. -/
def encodeScalar {q : ℕ} (s : ZMod q) : List Byte :=
  leb128Encode s.val

/-- `encodeScalar` is injective on `ZMod q` whenever `NeZero q`. -/
theorem encodeScalar_injective {q : ℕ} [NeZero q] : Function.Injective (encodeScalar (q := q)) := by
  intro s₁ s₂ h
  exact ZMod.val_injective q (leb128Encode_injective h)

/-- Session metadata provisioned to one WPA3 SAE participant for a single handshake. -/
structure SAESessionCtx where
  /-- Network SSID bytes. -/
  ssid : List Byte
  /-- Shared password bytes. -/
  password : List Byte
  /-- Optional password identifier bytes (empty in standard mode). -/
  passwordId : List Byte
  /-- Local participant MAC address. -/
  ownMac : List Byte
  /-- Expected peer MAC address. -/
  peerMac : List Byte
  /-- Local participant role (`.sta` or `.ap`). -/
  role : SAERole
  deriving DecidableEq

/-- Dual peer context matching `ctx` (swapping MAC addresses and flipping `.sta ↔ .ap`). -/
def SAESessionCtx.peerCtx (ctx : SAESessionCtx) : SAESessionCtx :=
  { ctx with ownMac := ctx.peerMac, peerMac := ctx.ownMac, role := ctx.role.dual }

/-- `peerCtx` is an involution. -/
@[simp, scoped grind =] theorem SAESessionCtx.peerCtx_peerCtx (ctx : SAESessionCtx) :
    ctx.peerCtx.peerCtx = ctx := by
  cases ctx; simp [peerCtx]

/-- Key-derivation context bytes passed alongside `F(K)` into the SAE KDF.
* In `.sae` and `.saev2`, matches `sae.c` line 1575: `(ownScalar + peerScalar) mod q`.
* In `.saev3`, binds `(ssid, staMac, apMac, staScalar, staElem, apScalar, apElem)` in canonical
  STA-then-AP order using `CPace.lvCat`. -/
def saeKdfContext {q : ℕ} {G : Type*} [AddCommGroup G] [Module (ZMod q) G]
    (p : DragonflyParams q G) (variant : SAEVariant) (ctx : SAESessionCtx)
    (ownMsg peerMsg : CommitMsg q G) : List Byte :=
  match variant with
  | .sae | .saev2 => encodeScalar (ownMsg.scalar + peerMsg.scalar)
  | .saev3 =>
    match ctx.role with
    | .sta =>
      lvCat [asciiBytes "SAEv3", ctx.ssid, ctx.ownMac, ctx.peerMac,
        encodeScalar ownMsg.scalar, p.encode ownMsg.element,
        encodeScalar peerMsg.scalar, p.encode peerMsg.element]
    | .ap =>
      lvCat [asciiBytes "SAEv3", ctx.ssid, ctx.peerMac, ctx.ownMac,
        encodeScalar peerMsg.scalar, p.encode peerMsg.element,
        encodeScalar ownMsg.scalar, p.encode ownMsg.element]

/-- Both honest peers (with dual roles and swapped MACs) always compute the exact same KDF
context in all three SAE variants. -/
theorem saeKdfContext_honest_eq {q : ℕ} {G : Type*} [AddCommGroup G] [Module (ZMod q) G]
    (p : DragonflyParams q G) (variant : SAEVariant) (ctx : SAESessionCtx)
    (ownMsg peerMsg : CommitMsg q G) :
    saeKdfContext p variant ctx ownMsg peerMsg =
      saeKdfContext p variant ctx.peerCtx peerMsg ownMsg := by
  cases variant with
  | sae => simp [saeKdfContext, add_comm]
  | saev2 => simp [saeKdfContext, add_comm]
  | saev3 =>
    cases hrole : ctx.role <;> simp [saeKdfContext, SAESessionCtx.peerCtx, SAERole.dual, hrole]

/-- In `.saev3`, the KDF context is jointly injective in `(ssid, staMac, apMac, staMsg, apMsg)`. -/
theorem saeKdfContext_saev3_injective {q : ℕ} [NeZero q] {G : Type*} [AddCommGroup G]
    [Module (ZMod q) G] (p : DragonflyParams q G)
    {ctx₁ ctx₂ : SAESessionCtx} (hr₁ : ctx₁.role = .sta) (hr₂ : ctx₂.role = .sta)
    {sta₁ ap₁ sta₂ ap₂ : CommitMsg q G}
    (h : saeKdfContext p .saev3 ctx₁ sta₁ ap₁ = saeKdfContext p .saev3 ctx₂ sta₂ ap₂) :
    ctx₁.ssid = ctx₂.ssid ∧ ctx₁.ownMac = ctx₂.ownMac ∧ ctx₁.peerMac = ctx₂.peerMac ∧
      sta₁ = sta₂ ∧ ap₁ = ap₂ := by
  simp only [saeKdfContext, hr₁, hr₂] at h
  have hlist := lvCat_injective h
  simp only [List.cons.injEq, true_and, and_true] at hlist
  obtain ⟨hssid, hmacS, hmacA, hsS, heS, hsA, heA⟩ := hlist
  have hsta : sta₁ = sta₂ := by
    cases sta₁; cases sta₂
    simp only [CommitMsg.mk.injEq]
    exact ⟨encodeScalar_injective hsS, encode_injective p heS⟩
  have hap : ap₁ = ap₂ := by
    cases ap₁; cases ap₂
    simp only [CommitMsg.mk.injEq]
    exact ⟨encodeScalar_injective hsA, encode_injective p heA⟩
  exact ⟨hssid, hmacS, hmacA, hsta, hap⟩

/-- Framed Confirm-MAC input constructed by a sender for `sendConfirm : ℕ`.
* In `.sae` (`sae.c` line 2336), binds ONLY `(sendConfirm, ownScalar, ownElem, peerScalar,
  peerElem)` — omitting peer MAC addresses, sender role, and SSID.
* In `.saev2`, appends `(ownMac, peerMac, ownRole)`.
* In `.saev3`, appends `(ownMac, peerMac, ownRole, ssid)`. -/
def saeConfirmInput {q : ℕ} {G : Type*} [AddCommGroup G] [Module (ZMod q) G]
    (p : DragonflyParams q G) (variant : SAEVariant) (ctx : SAESessionCtx)
    (sendConfirm : ℕ) (ownMsg peerMsg : CommitMsg q G) : List Byte :=
  match variant with
  | .sae =>
    lvCat [leb128Encode sendConfirm,
      encodeScalar ownMsg.scalar, p.encode ownMsg.element,
      encodeScalar peerMsg.scalar, p.encode peerMsg.element]
  | .saev2 =>
    lvCat [leb128Encode sendConfirm,
      encodeScalar ownMsg.scalar, p.encode ownMsg.element,
      encodeScalar peerMsg.scalar, p.encode peerMsg.element,
      ctx.ownMac, ctx.peerMac, ctx.role.toBytes]
  | .saev3 =>
    lvCat [leb128Encode sendConfirm,
      encodeScalar ownMsg.scalar, p.encode ownMsg.element,
      encodeScalar peerMsg.scalar, p.encode peerMsg.element,
      ctx.ownMac, ctx.peerMac, ctx.role.toBytes, ctx.ssid]

/-- In `.saev2`, `saeConfirmInput` is jointly injective in `(sendConfirm, ownMsg, peerMsg, ownMac,
peerMac, role)`. -/
theorem saeConfirmInput_saev2_injective {q : ℕ} [NeZero q] {G : Type*} [AddCommGroup G]
    [Module (ZMod q) G] (p : DragonflyParams q G) {ctx₁ ctx₂ : SAESessionCtx} {sc₁ sc₂ : ℕ}
    {own₁ peer₁ own₂ peer₂ : CommitMsg q G}
    (h : saeConfirmInput p .saev2 ctx₁ sc₁ own₁ peer₁ =
      saeConfirmInput p .saev2 ctx₂ sc₂ own₂ peer₂) :
    sc₁ = sc₂ ∧ own₁ = own₂ ∧ peer₁ = peer₂ ∧
      ctx₁.ownMac = ctx₂.ownMac ∧ ctx₁.peerMac = ctx₂.peerMac ∧ ctx₁.role = ctx₂.role := by
  simp only [saeConfirmInput] at h
  have hlist := lvCat_injective h
  simp only [List.cons.injEq, and_true] at hlist
  obtain ⟨hsc, hoS, hoE, hpS, hpE, hm1, hm2, hrole⟩ := hlist
  refine ⟨leb128Encode_injective hsc, ?_, ?_, hm1, hm2, SAERole.toBytes_injective hrole⟩
  · cases own₁; cases own₂
    exact congrArg₂ CommitMsg.mk (encodeScalar_injective hoS) (encode_injective p hoE)
  · cases peer₁; cases peer₂
    exact congrArg₂ CommitMsg.mk (encodeScalar_injective hpS) (encode_injective p hpE)

/-- In `.saev3`, `saeConfirmInput` is jointly injective in `(sendConfirm, ownMsg, peerMsg, ownMac,
peerMac, role, ssid)`. -/
theorem saeConfirmInput_saev3_injective {q : ℕ} [NeZero q] {G : Type*} [AddCommGroup G]
    [Module (ZMod q) G] (p : DragonflyParams q G) {ctx₁ ctx₂ : SAESessionCtx} {sc₁ sc₂ : ℕ}
    {own₁ peer₁ own₂ peer₂ : CommitMsg q G}
    (h : saeConfirmInput p .saev3 ctx₁ sc₁ own₁ peer₁ =
      saeConfirmInput p .saev3 ctx₂ sc₂ own₂ peer₂) :
    sc₁ = sc₂ ∧ own₁ = own₂ ∧ peer₁ = peer₂ ∧
      ctx₁.ownMac = ctx₂.ownMac ∧ ctx₁.peerMac = ctx₂.peerMac ∧
      ctx₁.role = ctx₂.role ∧ ctx₁.ssid = ctx₂.ssid := by
  simp only [saeConfirmInput] at h
  have hlist := lvCat_injective h
  simp only [List.cons.injEq, and_true] at hlist
  obtain ⟨hsc, hoS, hoE, hpS, hpE, hm1, hm2, hrole, hssid⟩ := hlist
  refine ⟨leb128Encode_injective hsc, ?_, ?_, hm1, hm2, SAERole.toBytes_injective hrole, hssid⟩
  · cases own₁; cases own₂
    exact congrArg₂ CommitMsg.mk (encodeScalar_injective hoS) (encode_injective p hoE)
  · cases peer₁; cases peer₂
    exact congrArg₂ CommitMsg.mk (encodeScalar_injective hpS) (encode_injective p hpE)

/-! ### Key schedule, confirm tags, and honest-run agreement -/

/-- Derived WPA3 SAE session keys `(KCK, PMK)` and optional SAE-PK `KEK` (`sae.c` lines
1514–1623). -/
structure SAESessionKeys (bKck bPmk bKek : ℕ) where
  /-- Key Confirmation Key `KCK`. -/
  kck : BitString bKck
  /-- Pairwise Master Key `PMK`. -/
  pmk : BitString bPmk
  /-- Key Encryption Key `KEK` (present in SAE-PK mode, `none` in standard SAE). -/
  kek : Option (BitString bKek)
  deriving DecidableEq

/-- Cryptographic KDF and Confirm-MAC primitives of a WPA3 SAE suite (`sae.c` lines 1513–1623,
2322–2358). -/
structure SAEKeySchedule (bKck bPmk bKek bConfirm : ℕ) where
  /-- Standard SAE key derivation `KDF(F(K), "SAE KCK and PMK", context) → (KCK, PMK)`. -/
  kdfSAE : List Byte → List Byte → BitString bKck × BitString bPmk
  /-- SAE-PK key derivation `KDF(F(K), "SAE-PK keys", context) → (KCK, PMK, KEK)`. -/
  kdfSAEPK : List Byte → List Byte → BitString bKck × BitString bPmk × BitString bKek
  /-- Confirm MAC `CN(KCK, confirmInput) → confirm`. -/
  confirmMac : BitString bKck → List Byte → BitString bConfirm

section HonestProtocol

variable {q bKck bPmk bKek bConfirm : ℕ} {G : Type*} [AddCommGroup G] [Module (ZMod q) G]

/-- Derive `(KCK, PMK, optional KEK)` from shared group element `kElem` and commit pair. -/
def saeDeriveKeys (p : DragonflyParams q G) (ks : SAEKeySchedule bKck bPmk bKek bConfirm)
    (variant : SAEVariant) (isPk : Bool) (ctx : SAESessionCtx)
    (ownMsg peerMsg : CommitMsg q G) (kElem : G) : SAESessionKeys bKck bPmk bKek :=
  let shared := p.encodeShared kElem
  let kdfCtx := saeKdfContext p variant ctx ownMsg peerMsg
  if isPk then
    let (kck, pmk, kek) := ks.kdfSAEPK shared kdfCtx
    ⟨kck, pmk, some kek⟩
  else
    let (kck, pmk) := ks.kdfSAE shared kdfCtx
    ⟨kck, pmk, none⟩

/-- Compute the sender's SAE Confirm tag `CN(KCK, confirmInput)`. -/
def saeMakeConfirm (p : DragonflyParams q G) (ks : SAEKeySchedule bKck bPmk bKek bConfirm)
    (variant : SAEVariant) (ctx : SAESessionCtx) (kck : BitString bKck)
    (sendConfirm : ℕ) (ownMsg peerMsg : CommitMsg q G) : BitString bConfirm :=
  ks.confirmMac kck (saeConfirmInput p variant ctx sendConfirm ownMsg peerMsg)

/-- Verify a peer's received SAE Confirm tag against the expected `ctx.peerCtx` input. -/
def saeVerifyConfirm (p : DragonflyParams q G) (ks : SAEKeySchedule bKck bPmk bKek bConfirm)
    (variant : SAEVariant) (ctx : SAESessionCtx) (kck : BitString bKck)
    (peerSendConfirm : ℕ) (ownMsg peerMsg : CommitMsg q G)
    (peerConfirm : BitString bConfirm) : Bool :=
  decide (peerConfirm = saeMakeConfirm p ks variant ctx.peerCtx kck peerSendConfirm peerMsg ownMsg)

/-- **Exact Honest-Run Key and Mutual Confirm Agreement (WPA3 SAE, SAEv2, SAEv3; H&P & H2E):**
whenever honest STA (`ctx`) and honest AP (`ctx.peerCtx`) derive a nonzero PWE and exchange
distinct valid commits, both processCommit calls succeed with identical `SAESessionKeys` and both
peers accept each other's Confirm tags. -/
private theorem processCommitGroup_honest_pair [DecidableEq G] (pwe : G)
    (sec₁ sec₂ : CommitSecrets q) (hpwe : pwe ≠ 0)
    (hne : commit pwe sec₂ ≠ commit pwe sec₁)
    (hsca₁ : (commit pwe sec₁).scalar ≠ 0) (hsca₂ : (commit pwe sec₂).scalar ≠ 0) :
    let kElem := ((sec₁.rand : ZMod q) * (sec₂.rand : ZMod q)) • pwe
    processCommitGroup pwe sec₁ (commit pwe sec₂) = some kElem ∧
    processCommitGroup pwe sec₂ (commit pwe sec₁) = some kElem :=
  ⟨processCommitGroup_honest_eq_some pwe sec₁ sec₂ hpwe hne hsca₂, by
    rw [mul_comm (sec₁.rand : ZMod q)]
    exact processCommitGroup_honest_eq_some pwe sec₂ sec₁ hpwe hne.symm hsca₁⟩

theorem sae_honest_key_agreement [DecidableEq G] (p : DragonflyParams q G)
    (ks : SAEKeySchedule bKck bPmk bKek bConfirm) (variant : SAEVariant) (mode : PWEMode)
    (isPk : Bool) (ctx : SAESessionCtx) (secOwn secPeer : CommitSecrets q) (scOwn scPeer : ℕ)
    (hpwe : derivePWE p mode ctx.ssid ctx.password ctx.passwordId ctx.ownMac ctx.peerMac ≠ 0)
    (hne : commit (derivePWE p mode ctx.ssid ctx.password ctx.passwordId ctx.ownMac ctx.peerMac)
        secPeer ≠
      commit (derivePWE p mode ctx.ssid ctx.password ctx.passwordId ctx.ownMac ctx.peerMac) secOwn)
    (hscaOwn : (commit (derivePWE p mode ctx.ssid ctx.password ctx.passwordId ctx.ownMac
        ctx.peerMac) secOwn).scalar ≠ 0)
    (hscaPeer : (commit (derivePWE p mode ctx.ssid ctx.password ctx.passwordId ctx.ownMac
        ctx.peerMac) secPeer).scalar ≠ 0) :
    let pweOwn := derivePWE p mode ctx.ssid ctx.password ctx.passwordId ctx.ownMac ctx.peerMac
    let pwePeer := derivePWE p mode ctx.peerCtx.ssid ctx.peerCtx.password ctx.peerCtx.passwordId
      ctx.peerCtx.ownMac ctx.peerCtx.peerMac
    let msgOwn := commit pweOwn secOwn
    let msgPeer := commit pwePeer secPeer
    ∃ kElem : G,
      processCommitGroup pweOwn secOwn msgPeer = some kElem ∧
      processCommitGroup pwePeer secPeer msgOwn = some kElem ∧
      let keysOwn := saeDeriveKeys p ks variant isPk ctx msgOwn msgPeer kElem
      let keysPeer := saeDeriveKeys p ks variant isPk ctx.peerCtx msgPeer msgOwn kElem
      keysOwn = keysPeer ∧
      saeVerifyConfirm p ks variant ctx keysOwn.kck scPeer msgOwn msgPeer
        (saeMakeConfirm p ks variant ctx.peerCtx keysPeer.kck scPeer msgPeer msgOwn) = true ∧
      saeVerifyConfirm p ks variant ctx.peerCtx keysPeer.kck scOwn msgPeer msgOwn
        (saeMakeConfirm p ks variant ctx keysOwn.kck scOwn msgOwn msgPeer) = true := by
  dsimp only
  have hpweEq : derivePWE p mode ctx.peerCtx.ssid ctx.peerCtx.password ctx.peerCtx.passwordId
      ctx.peerCtx.ownMac ctx.peerCtx.peerMac =
      derivePWE p mode ctx.ssid ctx.password ctx.passwordId ctx.ownMac ctx.peerMac :=
    derivePWE_comm p mode ctx.ssid ctx.password ctx.passwordId ctx.peerMac ctx.ownMac
  set pwe := derivePWE p mode ctx.ssid ctx.password ctx.passwordId ctx.ownMac ctx.peerMac
  obtain ⟨h1, h2⟩ := processCommitGroup_honest_pair pwe secOwn secPeer hpwe hne hscaOwn hscaPeer
  rw [hpweEq]
  refine ⟨((secOwn.rand : ZMod q) * (secPeer.rand : ZMod q)) • pwe, h1, h2, ?_, ?_, ?_⟩
  · simp only [saeDeriveKeys, saeKdfContext_honest_eq p variant ctx]
  · simp only [saeVerifyConfirm, saeDeriveKeys, saeKdfContext_honest_eq p variant ctx, decide_true]
  · simp only [saeVerifyConfirm, saeDeriveKeys, saeKdfContext_honest_eq p variant ctx,
      SAESessionCtx.peerCtx_peerCtx, decide_true]

end HonestProtocol

/-! ### Structural authentication attack on standard `.sae` vs `.saev2` and `.saev3` -/

section AuthSeparation

variable {q bKck bPmk bKek bConfirm : ℕ} {G : Type*} [AddCommGroup G] [Module (ZMod q) G]

/-- **Password-Blind Same-Role Relay Attack on Standard WPA3 `.sae`** (Chen–Pan–Sanina,
EUROCRYPT 2026 / ePrint 2026/348): take two honest sessions with the **same role** (`ctx₁.role =
ctx₂.role`, e.g., two honest `.sta` clients) sharing `(ssid, pw, pwId)` and swapped MACs
(`ctx₂.ownMac = ctx₁.peerMac`, `ctx₂.peerMac = ctx₁.ownMac`) with distinct fresh commits.
A network relay with **zero knowledge of the password** forwards their Commit and Confirm frames
verbatim; BOTH honest sessions bypass RFC 7664's reflection check, derive the **exact same
`(KCK, PMK)`**, and **accept each other's Confirm tag** (`saeVerifyConfirm = true`), violating
role-authenticated peer binding. -/
theorem standardSAE_sameRole_relay_attack [DecidableEq G] (p : DragonflyParams q G)
    (ks : SAEKeySchedule bKck bPmk bKek bConfirm) (mode : PWEMode) (isPk : Bool)
    (ctx₁ ctx₂ : SAESessionCtx) (sec₁ sec₂ : CommitSecrets q) (sc₁ sc₂ : ℕ)
    (hssid : ctx₂.ssid = ctx₁.ssid) (hpw : ctx₂.password = ctx₁.password)
    (hpwId : ctx₂.passwordId = ctx₁.passwordId)
    (hmac₁ : ctx₂.ownMac = ctx₁.peerMac) (hmac₂ : ctx₂.peerMac = ctx₁.ownMac)
    (hpwe : derivePWE p mode ctx₁.ssid ctx₁.password ctx₁.passwordId ctx₁.ownMac ctx₁.peerMac ≠ 0)
    (hne : commit (derivePWE p mode ctx₁.ssid ctx₁.password ctx₁.passwordId ctx₁.ownMac
        ctx₁.peerMac) sec₂ ≠
      commit (derivePWE p mode ctx₁.ssid ctx₁.password ctx₁.passwordId ctx₁.ownMac
        ctx₁.peerMac) sec₁)
    (hsca₁ : (commit (derivePWE p mode ctx₁.ssid ctx₁.password ctx₁.passwordId ctx₁.ownMac
        ctx₁.peerMac) sec₁).scalar ≠ 0)
    (hsca₂ : (commit (derivePWE p mode ctx₁.ssid ctx₁.password ctx₁.passwordId ctx₁.ownMac
        ctx₁.peerMac) sec₂).scalar ≠ 0) :
    let pwe₁ := derivePWE p mode ctx₁.ssid ctx₁.password ctx₁.passwordId ctx₁.ownMac ctx₁.peerMac
    let pwe₂ := derivePWE p mode ctx₂.ssid ctx₂.password ctx₂.passwordId ctx₂.ownMac ctx₂.peerMac
    let msg₁ := commit pwe₁ sec₁
    let msg₂ := commit pwe₂ sec₂
    ∃ kElem : G,
      processCommitGroup pwe₁ sec₁ msg₂ = some kElem ∧
      processCommitGroup pwe₂ sec₂ msg₁ = some kElem ∧
      let keys₁ := saeDeriveKeys p ks .sae isPk ctx₁ msg₁ msg₂ kElem
      let keys₂ := saeDeriveKeys p ks .sae isPk ctx₂ msg₂ msg₁ kElem
      keys₁ = keys₂ ∧
      saeVerifyConfirm p ks .sae ctx₁ keys₁.kck sc₂ msg₁ msg₂
        (saeMakeConfirm p ks .sae ctx₂ keys₂.kck sc₂ msg₂ msg₁) = true ∧
      saeVerifyConfirm p ks .sae ctx₂ keys₂.kck sc₁ msg₂ msg₁
        (saeMakeConfirm p ks .sae ctx₁ keys₁.kck sc₁ msg₁ msg₂) = true := by
  dsimp only
  have hpweEq : derivePWE p mode ctx₂.ssid ctx₂.password ctx₂.passwordId ctx₂.ownMac ctx₂.peerMac =
      derivePWE p mode ctx₁.ssid ctx₁.password ctx₁.passwordId ctx₁.ownMac ctx₁.peerMac := by
    rw [hssid, hpw, hpwId, hmac₁, hmac₂]
    exact derivePWE_comm p mode ctx₁.ssid ctx₁.password ctx₁.passwordId ctx₁.peerMac ctx₁.ownMac
  set pwe := derivePWE p mode ctx₁.ssid ctx₁.password ctx₁.passwordId ctx₁.ownMac ctx₁.peerMac
  obtain ⟨h1, h2⟩ := processCommitGroup_honest_pair pwe sec₁ sec₂ hpwe hne hsca₁ hsca₂
  rw [hpweEq]
  refine ⟨((sec₁.rand : ZMod q) * (sec₂.rand : ZMod q)) • pwe, h1, h2, ?_, ?_, ?_⟩
  · simp only [saeDeriveKeys, saeKdfContext, add_comm]
  · simp only [saeVerifyConfirm, saeMakeConfirm, saeDeriveKeys, saeKdfContext, saeConfirmInput,
      add_comm, decide_true]
  · simp only [saeVerifyConfirm, saeMakeConfirm, saeDeriveKeys, saeKdfContext, saeConfirmInput,
      add_comm, decide_true]

/-- **`SAEv2` and `SAEv3` Block Same-Role Relay Attacks:** for `variant ∈ {.saev2, .saev3}`,
whenever two sessions share the same role (`ctx₂.role = ctx₁.role`), the confirm input produced by
`ctx₂` is strictly distinct from the confirm input expected by `ctx₁` (which binds
`ctx₁.role.dual ≠ ctx₁.role`). Hence under any injective (collision-free) confirm MAC on the
transcript, `saeVerifyConfirm` rejects with `false`. -/
theorem saev2_blocks_sameRole_relay [NeZero q] (p : DragonflyParams q G)
    {variant : SAEVariant} (hv : variant ≠ .sae)
    (ctx₁ ctx₂ : SAESessionCtx) (hrole : ctx₂.role = ctx₁.role)
    (sc : ℕ) (msg₁ msg₂ : CommitMsg q G) :
    saeConfirmInput p variant ctx₂ sc msg₂ msg₁ ≠
      saeConfirmInput p variant ctx₁.peerCtx sc msg₂ msg₁ := by
  cases variant with
  | sae => exact absurd rfl hv
  | saev2 =>
    intro h
    have hr := (saeConfirmInput_saev2_injective p h).2.2.2.2.2
    simp only [SAESessionCtx.peerCtx, hrole] at hr
    exact SAERole.dual_ne_self ctx₁.role hr.symm
  | saev3 =>
    intro h
    have hr := (saeConfirmInput_saev3_injective p h).2.2.2.2.2.1
    simp only [SAESessionCtx.peerCtx, hrole] at hr
    exact SAERole.dual_ne_self ctx₁.role hr.symm

/-- **`SAEv3` Blocks Cross-SSID Relay Attacks:** even when two networks reuse the same password
(and legacy H&P yields an identical `PWE`), distinct SSIDs (`ctx₂.ssid ≠ ctx₁.ssid`) produce
strictly distinct confirm inputs in `.saev3` (KDF-context distinctness under distinct SSIDs
likewise follows from `saeKdfContext_saev3_injective`). -/
theorem saev3_blocks_crossSsid_relay [NeZero q] (p : DragonflyParams q G)
    (ctx₁ ctx₂ : SAESessionCtx) (hssid : ctx₂.ssid ≠ ctx₁.ssid)
    (sc : ℕ) (msg₁ msg₂ : CommitMsg q G) :
    saeConfirmInput p .saev3 ctx₂ sc msg₂ msg₁ ≠
      saeConfirmInput p .saev3 ctx₁.peerCtx sc msg₂ msg₁ := by
  intro h
  have hs := (saeConfirmInput_saev3_injective p h).2.2.2.2.2.2
  simp only [SAESessionCtx.peerCtx] at hs
  exact hssid hs

end AuthSeparation

/-! ### Canonical `SequentialCombiner.StagePAKE` instantiation for WPA3 SAE -/

/-- Transcript of one honest WPA3 SAE execution: `(msgSTA, msgAP, confirmSTA, confirmAP)`. -/
structure WPA3SAETranscript (q bConfirm : ℕ) (G : Type*) where
  /-- STA commit message. -/
  staCommit : CommitMsg q G
  /-- AP commit message. -/
  apCommit : CommitMsg q G
  /-- STA confirm tag. -/
  staConfirm : BitString bConfirm
  /-- AP confirm tag. -/
  apConfirm : BitString bConfirm
  deriving DecidableEq

/-- Wire transcript of one two-party WPA3 SAE `StagePAKE` execution: Round-1 commits
`(staCommit, apCommit)` followed by optional Round-2 confirm tags `(staConfirm, apConfirm)`
(`none` when the sender aborts during `processCommitRfc`). -/
structure WPA3SAEStageTranscript (q bConfirm : ℕ) (G : Type*) where
  /-- STA Round-1 commit message. -/
  staCommit : CommitMsg q G
  /-- AP Round-1 commit message. -/
  apCommit : CommitMsg q G
  /-- Optional STA Round-2 confirm tag (`none` if STA rejected `apCommit`). -/
  staConfirm : Option (BitString bConfirm)
  /-- Optional AP Round-2 confirm tag (`none` if AP rejected `staCommit`). -/
  apConfirm : Option (BitString bConfirm)
  deriving DecidableEq

/-- Canonical product equivalence for `WPA3SAEStageTranscript`. -/
def WPA3SAEStageTranscript.equivProd {q bConfirm : ℕ} {G : Type*} :
    WPA3SAEStageTranscript q bConfirm G ≃
      CommitMsg q G × CommitMsg q G × Option (BitString bConfirm) × Option (BitString bConfirm)
    where
  toFun tr := (tr.staCommit, tr.apCommit, tr.staConfirm, tr.apConfirm)
  invFun | (a, b, c, d) => ⟨a, b, c, d⟩
  left_inv tr := by cases tr; rfl
  right_inv t := by rcases t with ⟨_, _, _, _⟩; rfl

instance WPA3SAEStageTranscript.instFintype {q bConfirm : ℕ} {G : Type*} [NeZero q] [Fintype G] :
    Fintype (WPA3SAEStageTranscript q bConfirm G) :=
  Fintype.ofEquiv _ WPA3SAEStageTranscript.equivProd.symm

instance WPA3SAEStageTranscript.instNonempty {q bConfirm : ℕ} {G : Type*} [Nonempty G] :
    Nonempty (WPA3SAEStageTranscript q bConfirm G) :=
  ⟨⟨Classical.arbitrary _, Classical.arbitrary _, none, none⟩⟩

/-- Extract the completed 4-message `WPA3SAETranscript` when both peers accepted the commit phase
and emitted confirm tags. -/
def WPA3SAEStageTranscript.toTranscript? {q bConfirm : ℕ} {G : Type*}
    (tr : WPA3SAEStageTranscript q bConfirm G) : Option (WPA3SAETranscript q bConfirm G) :=
  match tr.staConfirm, tr.apConfirm with
  | some cA, some cB => some ⟨tr.staCommit, tr.apCommit, cA, cB⟩
  | _, _ => none

/-- Deterministic two-party WPA3 SAE handshake execution from RFC 7664 §3.3 valid commit secrets
`(secA, secB)`: emits Round-1 commits via `commitRfc`, validates peer commits via
`processCommitRfc` (enforcing `1 < scalar < q`, non-identity element, anti-reflection, and nonzero
shared secret `K ≠ 0`), exchanges Round-2 confirm tags when commit processing succeeds, and outputs
`some PMK` only after `saeVerifyConfirm` accepts the peer's confirm tag. -/
def wpa3SaeRunSession {q bKck bPmk bKek bConfirm : ℕ} [Fact q.Prime]
    {G : Type} [AddCommGroup G] [Module (ZMod q) G] [DecidableEq G]
    (p : DragonflyParams q G) (ks : SAEKeySchedule bKck bPmk bKek bConfirm)
    (variant : SAEVariant) (mode : PWEMode)
    (ssid pwId staMac apMac pwSTA pwAP : List Byte)
    (secA secB : RfcCommitSecrets q) :
    StageOutcome (WPA3SAEStageTranscript q bConfirm G) (Option (BitString bPmk)) :=
  let ctxSTA : SAESessionCtx := ⟨ssid, pwSTA, pwId, staMac, apMac, .sta⟩
  let ctxAP : SAESessionCtx := ⟨ssid, pwAP, pwId, apMac, staMac, .ap⟩
  let pweSTA := derivePWE p mode ssid pwSTA pwId staMac apMac
  let pweAP := derivePWE p mode ssid pwAP pwId apMac staMac
  let msgA := commitRfc pweSTA secA
  let msgB := commitRfc pweAP secB
  let keysSTA? := (processCommitRfc pweSTA secA.toCommitSecrets msgB).map
    (saeDeriveKeys p ks variant false ctxSTA msgA msgB)
  let keysAP? := (processCommitRfc pweAP secB.toCommitSecrets msgA).map
    (saeDeriveKeys p ks variant false ctxAP msgB msgA)
  let cA? := keysSTA?.map fun keys => saeMakeConfirm p ks variant ctxSTA keys.kck 1 msgA msgB
  let cB? := keysAP?.map fun keys => saeMakeConfirm p ks variant ctxAP keys.kck 1 msgB msgA
  let pmkSTA? := match keysSTA?, cB? with
    | some keys, some cB =>
      if saeVerifyConfirm p ks variant ctxSTA keys.kck 1 msgA msgB cB then some keys.pmk
      else none
    | _, _ => none
  let pmkAP? := match keysAP?, cA? with
    | some keys, some cA =>
      if saeVerifyConfirm p ks variant ctxAP keys.kck 1 msgB msgA cA then some keys.pmk
      else none
    | _, _ => none
  let tr : WPA3SAEStageTranscript q bConfirm G := ⟨msgA, msgB, cA?, cB?⟩
  ⟨tr, tr, pmkSTA?, pmkAP?⟩

/-- Honest two-party WPA3 SAE execution packaged as a canonical
`Cslib.Crypto.Protocols.PAKE.StagePAKE`
(`CslibFrontier/Crypto/Protocols/PAKE/SequentialCombiner.lean`) for prime group order `5 ≤ q`:
draws independent RFC 7664 §3.3 valid commit secrets `secA, secB` uniformly from
`RfcCommitSecrets q`, validates peer commits through `processCommitRfc`, and has each party output
`some PMK` once both peers pass `processCommitRfc` and that party's `saeVerifyConfirm` accepts the
peer's confirm tag (`none` otherwise). -/
noncomputable def wpa3SaeStagePAKE {q bKck bPmk bKek bConfirm : ℕ} [Fact q.Prime]
    {G : Type} [AddCommGroup G] [Module (ZMod q) G] [DecidableEq G]
    (p : DragonflyParams q G) (ks : SAEKeySchedule bKck bPmk bKek bConfirm)
    (variant : SAEVariant) (mode : PWEMode) (hq : 5 ≤ q)
    (ssid pwId staMac apMac : List Byte) :
    StagePAKE (List Byte) (WPA3SAEStageTranscript q bConfirm G) (Option (BitString bPmk)) where
  execute pwSTA pwAP := do
    let secA ← @ProbComp.uniform (RfcCommitSecrets q) _ (RfcCommitSecrets.nonempty q hq)
    let secB ← @ProbComp.uniform (RfcCommitSecrets q) _ (RfcCommitSecrets.nonempty q hq)
    return wpa3SaeRunSession p ks variant mode ssid pwId staMac apMac pwSTA pwAP secA secB

/-- Support characterization for `wpa3SaeStagePAKE.execute pwSTA pwAP`. -/
theorem mem_support_wpa3SaeStagePAKE_iff {q bKck bPmk bKek bConfirm : ℕ} [Fact q.Prime]
    {G : Type} [AddCommGroup G] [Module (ZMod q) G] [DecidableEq G]
    (p : DragonflyParams q G) (ks : SAEKeySchedule bKck bPmk bKek bConfirm)
    (variant : SAEVariant) (mode : PWEMode) (hq : 5 ≤ q)
    (ssid pwId staMac apMac pwSTA pwAP : List Byte)
    (out : StageOutcome (WPA3SAEStageTranscript q bConfirm G) (Option (BitString bPmk))) :
    out ∈ (ProbComp.eval ((wpa3SaeStagePAKE p ks variant mode hq ssid pwId staMac apMac).execute
        pwSTA pwAP)).support ↔
      ∃ secA secB : RfcCommitSecrets q,
        wpa3SaeRunSession p ks variant mode ssid pwId staMac apMac pwSTA pwAP secA secB = out := by
  have := RfcCommitSecrets.nonempty q hq
  simp [wpa3SaeStagePAKE]

/-- Exact deterministic acceptance equation for `wpa3SaeRunSession` on matching password `pw` with
nonzero PWE and distinct RFC 7664 §3.3 secret pairs `secB ≠ secA`. -/
theorem wpa3SaeRunSession_honest_eq {q bKck bPmk bKek bConfirm : ℕ} [Fact q.Prime]
    {G : Type} [AddCommGroup G] [Module (ZMod q) G] [DecidableEq G]
    (p : DragonflyParams q G) (ks : SAEKeySchedule bKck bPmk bKek bConfirm)
    (variant : SAEVariant) (mode : PWEMode)
    (ssid pwId staMac apMac pw : List Byte) (secA secB : RfcCommitSecrets q)
    (hpwe : derivePWE p mode ssid pw pwId staMac apMac ≠ 0) (hne : secB ≠ secA) :
    let ctxSTA : SAESessionCtx := ⟨ssid, pw, pwId, staMac, apMac, .sta⟩
    let pwe := derivePWE p mode ssid pw pwId staMac apMac
    let msgA := commitRfc pwe secA
    let msgB := commitRfc pwe secB
    let kElem := (secA.rand * secB.rand) • pwe
    let keys := saeDeriveKeys p ks variant false ctxSTA msgA msgB kElem
    let cA := saeMakeConfirm p ks variant ctxSTA keys.kck 1 msgA msgB
    let cB := saeMakeConfirm p ks variant ctxSTA.peerCtx keys.kck 1 msgB msgA
    let tr : WPA3SAEStageTranscript q bConfirm G := ⟨msgA, msgB, some cA, some cB⟩
    wpa3SaeRunSession p ks variant mode ssid pwId staMac apMac pw pw secA secB =
      ⟨tr, tr, some keys.pmk, some keys.pmk⟩ := by
  dsimp only [wpa3SaeRunSession]
  have hpweEq : derivePWE p mode ssid pw pwId apMac staMac =
      derivePWE p mode ssid pw pwId staMac apMac :=
    derivePWE_comm p mode ssid pw pwId apMac staMac
  set ctxSTA : SAESessionCtx := ⟨ssid, pw, pwId, staMac, apMac, .sta⟩
  set pwe := derivePWE p mode ssid pw pwId staMac apMac
  have hctxAP : (⟨ssid, pw, pwId, apMac, staMac, .ap⟩ : SAESessionCtx) = ctxSTA.peerCtx := rfl
  have hprocA := processCommitRfc_commitRfc_eq_some pwe secA secB hpwe hne
  have hprocB : processCommitRfc pwe secB.toCommitSecrets (commitRfc pwe secA) =
      some ((secA.rand * secB.rand) • pwe) := by
    rw [mul_comm secA.rand secB.rand]
    exact processCommitRfc_commitRfc_eq_some pwe secB secA hpwe hne.symm
  have hkeys : saeDeriveKeys p ks variant false ctxSTA.peerCtx (commitRfc pwe secB)
      (commitRfc pwe secA) ((secA.rand * secB.rand) • pwe) =
      saeDeriveKeys p ks variant false ctxSTA (commitRfc pwe secA) (commitRfc pwe secB)
        ((secA.rand * secB.rand) • pwe) := by
    simp only [saeDeriveKeys, saeKdfContext_honest_eq p variant ctxSTA]
  rw [hpweEq, hctxAP, hprocA, hprocB]
  simp only [Option.map_some, hkeys, saeVerifyConfirm, SAESessionCtx.peerCtx_peerCtx, decide_true,
    ↓reduceIte]

/-- **Exact `StagePAKE.Correct` for `wpa3SaeStagePAKE`:** for every `variant`, `mode`, and matching
password `pw`, honest STA and AP output identical transcripts and identical `Option (BitString
bPmk)` outcomes (`some pmk` on distinct valid commits over nonzero PWE, and `none` for both peers
on reflection or degenerate zero PWE). -/
theorem wpa3SaeStagePAKE_correct {q bKck bPmk bKek bConfirm : ℕ} [Fact q.Prime]
    {G : Type} [AddCommGroup G] [Module (ZMod q) G] [DecidableEq G]
    (p : DragonflyParams q G) (ks : SAEKeySchedule bKck bPmk bKek bConfirm)
    (variant : SAEVariant) (mode : PWEMode) (hq : 5 ≤ q)
    (ssid pwId staMac apMac : List Byte) :
    (wpa3SaeStagePAKE p ks variant mode hq ssid pwId staMac apMac).Correct := by
  intro pw out hmem
  obtain ⟨secA, secB, rfl⟩ := (mem_support_wpa3SaeStagePAKE_iff p ks variant mode hq
    ssid pwId staMac apMac pw pw out).mp hmem
  have hpweEq : derivePWE p mode ssid pw pwId apMac staMac =
      derivePWE p mode ssid pw pwId staMac apMac :=
    derivePWE_comm p mode ssid pw pwId apMac staMac
  by_cases hpwe : derivePWE p mode ssid pw pwId staMac apMac = 0
  · refine ⟨rfl, ?_⟩
    simp [wpa3SaeRunSession, hpweEq, hpwe, commitRfc, commitFull]
  · by_cases hne : secB = secA
    · refine ⟨rfl, ?_⟩
      subst hne
      simp [wpa3SaeRunSession, hpweEq]
    · rw [wpa3SaeRunSession_honest_eq p ks variant mode ssid pwId staMac apMac pw secA secB
        hpwe hne]
      exact ⟨rfl, rfl⟩

/-- **RFC 7664 §3.3 Commit Admissibility and Nonzero Unmasked Share:** every outcome in the
support of `wpa3SaeStagePAKE` emits scalars strictly greater than `1`, and whenever the sender's
PWE is nonzero, emits a non-identity commit element with nonzero unmasked share
`element + scalar • pwe ≠ 0` (eliminating the `rand = 0` zero-unmasked-share degeneracy, which
paired with `K = 0` confirm-tag detection would expose `pwe`). -/
theorem wpa3SaeStagePAKE_commit_valid {q bKck bPmk bKek bConfirm : ℕ} [Fact q.Prime]
    {G : Type} [AddCommGroup G] [Module (ZMod q) G] [DecidableEq G]
    (p : DragonflyParams q G) (ks : SAEKeySchedule bKck bPmk bKek bConfirm)
    (variant : SAEVariant) (mode : PWEMode) (hq : 5 ≤ q)
    (ssid pwId staMac apMac pwSTA pwAP : List Byte)
    {out : StageOutcome (WPA3SAEStageTranscript q bConfirm G) (Option (BitString bPmk))}
    (hmem : out ∈ (ProbComp.eval ((wpa3SaeStagePAKE p ks variant mode hq ssid pwId staMac
      apMac).execute pwSTA pwAP)).support) :
    let pweSTA := derivePWE p mode ssid pwSTA pwId staMac apMac
    let pweAP := derivePWE p mode ssid pwAP pwId apMac staMac
    let msgA := out.clientTranscript.staCommit
    let msgB := out.clientTranscript.apCommit
    1 < msgA.scalar.val ∧ 1 < msgB.scalar.val ∧
      (pweSTA ≠ 0 → msgA.element ≠ 0 ∧ msgA.element + msgA.scalar • pweSTA ≠ 0) ∧
      (pweAP ≠ 0 → msgB.element ≠ 0 ∧ msgB.element + msgB.scalar • pweAP ≠ 0) := by
  obtain ⟨secA, secB, rfl⟩ := (mem_support_wpa3SaeStagePAKE_iff p ks variant mode hq
    ssid pwId staMac apMac pwSTA pwAP out).mp hmem
  exact ⟨secA.scalar_val_gt_one, secB.scalar_val_gt_one,
    fun hpweA => ⟨commitRfc_element_ne_zero hpweA secA, commitRfc_recover_ne_zero hpweA secA⟩,
    fun hpweB => ⟨commitRfc_element_ne_zero hpweB secB, commitRfc_recover_ne_zero hpweB secB⟩⟩

/-- **Accepted-Session Guard Invariant for `wpa3SaeStagePAKE`:** support-level guard invariant on
honest two-party execution (without an active network adversary and without implying
`pwSTA = pwAP`): whenever either party outputs `some pmk`, both parties record the same completed
4-message transcript (`out.serverTranscript = out.clientTranscript`,
`out.clientTranscript.toTranscript? = some trFull`) with `commitRfc` commits satisfying
`trFull.staCommit ≠ trFull.apCommit`, both peers pass `processCommitRfc` (and hence
`processCommitGroup` and `processCommitWire`) with nonzero shared elements `kSTA ≠ 0` and
`kAP ≠ 0`, and each accepting party outputs `some pmk` after its own `saeVerifyConfirm` accepts the
peer's confirm tag. -/
theorem wpa3SaeStagePAKE_accepted_sound {q bKck bPmk bKek bConfirm : ℕ} [Fact q.Prime]
    {G : Type} [AddCommGroup G] [Module (ZMod q) G] [DecidableEq G]
    (p : DragonflyParams q G) (ks : SAEKeySchedule bKck bPmk bKek bConfirm)
    (variant : SAEVariant) (mode : PWEMode) (hq : 5 ≤ q)
    (ssid pwId staMac apMac pwSTA pwAP : List Byte)
    {out : StageOutcome (WPA3SAEStageTranscript q bConfirm G) (Option (BitString bPmk))}
    (hmem : out ∈ (ProbComp.eval ((wpa3SaeStagePAKE p ks variant mode hq ssid pwId staMac
      apMac).execute pwSTA pwAP)).support)
    {pmk : BitString bPmk} (hacc : out.clientKey = some pmk ∨ out.serverKey = some pmk) :
    let ctxSTA : SAESessionCtx := ⟨ssid, pwSTA, pwId, staMac, apMac, .sta⟩
    let ctxAP : SAESessionCtx := ⟨ssid, pwAP, pwId, apMac, staMac, .ap⟩
    let pweSTA := derivePWE p mode ssid pwSTA pwId staMac apMac
    let pweAP := derivePWE p mode ssid pwAP pwId apMac staMac
    ∃ (secA secB : RfcCommitSecrets q) (trFull : WPA3SAETranscript q bConfirm G) (kSTA kAP : G),
      out.serverTranscript = out.clientTranscript ∧
      out.clientTranscript.toTranscript? = some trFull ∧
      trFull.staCommit = commitRfc pweSTA secA ∧
      trFull.apCommit = commitRfc pweAP secB ∧
      trFull.staCommit ≠ trFull.apCommit ∧
      kSTA ≠ 0 ∧ kAP ≠ 0 ∧
      processCommitRfc pweSTA secA.toCommitSecrets trFull.apCommit = some kSTA ∧
      processCommitRfc pweAP secB.toCommitSecrets trFull.staCommit = some kAP ∧
      processCommitGroup pweSTA secA.toCommitSecrets trFull.apCommit = some kSTA ∧
      processCommitGroup pweAP secB.toCommitSecrets trFull.staCommit = some kAP ∧
      processCommitWire p pweSTA secA.toCommitSecrets
        ⟨trFull.apCommit.scalar.val, p.encode trFull.apCommit.element⟩ =
        some (p.encodeShared kSTA) ∧
      processCommitWire p pweAP secB.toCommitSecrets
        ⟨trFull.staCommit.scalar.val, p.encode trFull.staCommit.element⟩ =
        some (p.encodeShared kAP) ∧
      (out.clientKey = some pmk →
        pmk = (saeDeriveKeys p ks variant false ctxSTA trFull.staCommit trFull.apCommit kSTA).pmk ∧
        saeVerifyConfirm p ks variant ctxSTA
          (saeDeriveKeys p ks variant false ctxSTA trFull.staCommit trFull.apCommit kSTA).kck
          1 trFull.staCommit trFull.apCommit trFull.apConfirm = true) ∧
      (out.serverKey = some pmk →
        pmk = (saeDeriveKeys p ks variant false ctxAP trFull.apCommit trFull.staCommit kAP).pmk ∧
        saeVerifyConfirm p ks variant ctxAP
          (saeDeriveKeys p ks variant false ctxAP trFull.apCommit trFull.staCommit kAP).kck
          1 trFull.apCommit trFull.staCommit trFull.staConfirm = true) := by
  obtain ⟨secA, secB, rfl⟩ := (mem_support_wpa3SaeStagePAKE_iff p ks variant mode hq
    ssid pwId staMac apMac pwSTA pwAP out).mp hmem
  dsimp only [wpa3SaeRunSession] at hacc ⊢
  set pweSTA := derivePWE p mode ssid pwSTA pwId staMac apMac
  set pweAP := derivePWE p mode ssid pwAP pwId apMac staMac
  set msgA := commitRfc pweSTA secA
  set msgB := commitRfc pweAP secB
  cases hA : processCommitRfc pweSTA secA.toCommitSecrets msgB with
  | none => simp [hA] at hacc
  | some kSTA =>
    cases hB : processCommitRfc pweAP secB.toCommitSecrets msgA with
    | none => simp [hA, hB] at hacc
    | some kAP =>
      have hgrp {pwe : G} {ownSec : CommitSecrets q} {peer : CommitMsg q G} {k : G}
          (hr : processCommitRfc pwe ownSec peer = some k) :
          processCommitGroup pwe ownSec peer = some k := by
        unfold processCommitRfc at hr
        split_ifs at hr
        exact hr
      obtain ⟨_, _, hneBA, _, _, hkSTA⟩ :=
        (processCommitRfc_eq_some_iff pweSTA secA.toCommitSecrets msgB kSTA).mp hA
      obtain ⟨_, _, _, _, _, hkAP⟩ :=
        (processCommitRfc_eq_some_iff pweAP secB.toCommitSecrets msgA kAP).mp hB
      let ctxSTA : SAESessionCtx := ⟨ssid, pwSTA, pwId, staMac, apMac, .sta⟩
      let ctxAP : SAESessionCtx := ⟨ssid, pwAP, pwId, apMac, staMac, .ap⟩
      let keysSTA := saeDeriveKeys p ks variant false ctxSTA msgA msgB kSTA
      let keysAP := saeDeriveKeys p ks variant false ctxAP msgB msgA kAP
      let cA := saeMakeConfirm p ks variant ctxSTA keysSTA.kck 1 msgA msgB
      let cB := saeMakeConfirm p ks variant ctxAP keysAP.kck 1 msgB msgA
      refine ⟨secA, secB, ⟨msgA, msgB, cA, cB⟩, kSTA, kAP, rfl, rfl, rfl, rfl,
        fun h => hneBA h.symm, hkSTA, hkAP, hA, hB, hgrp hA, hgrp hB,
        processCommitWire_of_processCommitRfc_eq_some p pweSTA _ hA,
        processCommitWire_of_processCommitRfc_eq_some p pweAP _ hB, ?_, ?_⟩
      · intro hc
        simp only [Option.map_some] at hc
        split_ifs at hc with hv
        exact ⟨(Option.some.inj hc).symm, hv⟩
      · intro hs
        simp only [Option.map_some] at hs
        split_ifs at hs with hv
        exact ⟨(Option.some.inj hs).symm, hv⟩

/-- **Honest Non-Vacuity of `wpa3SaeStagePAKE`:** for every `5 ≤ q` and matching password `pw`
with nonzero derived PWE, `wpa3SaeStagePAKE` admits an accepted 4-message execution in support
where both peers output `some pmk`. -/
theorem wpa3SaeStagePAKE_nonvacuous {q bKck bPmk bKek bConfirm : ℕ} [Fact q.Prime]
    {G : Type} [AddCommGroup G] [Module (ZMod q) G] [DecidableEq G]
    (p : DragonflyParams q G) (ks : SAEKeySchedule bKck bPmk bKek bConfirm)
    (variant : SAEVariant) (mode : PWEMode) (hq : 5 ≤ q)
    (ssid pwId staMac apMac pw : List Byte)
    (hpwe : derivePWE p mode ssid pw pwId staMac apMac ≠ 0) :
    ∃ (out : StageOutcome (WPA3SAEStageTranscript q bConfirm G) (Option (BitString bPmk)))
      (trFull : WPA3SAETranscript q bConfirm G) (pmk : BitString bPmk),
      out ∈ (ProbComp.eval ((wpa3SaeStagePAKE p ks variant mode hq ssid pwId staMac
        apMac).execute pw pw)).support ∧
      out.clientTranscript.toTranscript? = some trFull ∧
      out.clientKey = some pmk ∧ out.serverKey = some pmk := by
  have hcard : 1 < Fintype.card (RfcCommitSecrets q) :=
    lt_of_lt_of_le Nat.one_lt_two (two_le_card_rfcCommitSecrets q hq)
  obtain ⟨secA, secB, hne⟩ := Fintype.exists_pair_of_one_lt_card hcard
  refine ⟨wpa3SaeRunSession p ks variant mode ssid pwId staMac apMac pw pw secA secB, ?_⟩
  have hmem : wpa3SaeRunSession p ks variant mode ssid pwId staMac apMac pw pw secA secB ∈
      (ProbComp.eval ((wpa3SaeStagePAKE p ks variant mode hq ssid pwId staMac apMac).execute
        pw pw)).support :=
    (mem_support_wpa3SaeStagePAKE_iff p ks variant mode hq ssid pwId staMac apMac pw pw _).mpr
      ⟨secA, secB, rfl⟩
  rw [wpa3SaeRunSession_honest_eq p ks variant mode ssid pwId staMac apMac pw secA secB
    hpwe hne.symm] at hmem ⊢
  exact ⟨⟨_, _, _, _⟩, _, hmem, rfl, rfl, rfl⟩

/-- **Round-1 Commit-Marginal Bridge:** on matching password `pw`, the Round-1 `(staCommit,
apCommit)` marginal of `wpa3SaeStagePAKE` equals `passiveCommitRfcLaw q hq pwe` (so under
`[Fintype G]`, `Fintype.card G = q`, and nonzero derived PWEs `pwe₁ ≠ 0`, `pwe₂ ≠ 0`, any two
Round-1 marginals satisfy the `≤ 24 / q` statistical password-hiding bound
`closeTo_passiveCommitRfcLaw_of_ne_zero`). -/
theorem wpa3SaeStagePAKE_commits_eq_passiveCommitRfcLaw
    {q bKck bPmk bKek bConfirm : ℕ} [Fact q.Prime]
    {G : Type} [AddCommGroup G] [Module (ZMod q) G] [DecidableEq G]
    (p : DragonflyParams q G) (ks : SAEKeySchedule bKck bPmk bKek bConfirm)
    (variant : SAEVariant) (mode : PWEMode) (hq : 5 ≤ q)
    (ssid pwId staMac apMac pw : List Byte) :
    (ProbComp.eval ((wpa3SaeStagePAKE p ks variant mode hq ssid pwId staMac apMac).execute
        pw pw)).map
      (fun out => (out.clientTranscript.staCommit, out.clientTranscript.apCommit)) =
      passiveCommitRfcLaw q hq (derivePWE p mode ssid pw pwId staMac apMac) := by
  have := RfcCommitSecrets.nonempty q hq
  have hpweEq : derivePWE p mode ssid pw pwId apMac staMac =
      derivePWE p mode ssid pw pwId staMac apMac :=
    derivePWE_comm p mode ssid pw pwId apMac staMac
  rw [passiveCommitRfcLaw,
    ← uniformOfFintype_rfcCommitSecrets_map q hq (derivePWE p mode ssid pw pwId staMac apMac)]
  simp only [wpa3SaeStagePAKE, wpa3SaeRunSession, hpweEq,
    ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure, PMF.map, PMF.bind_bind,
    PMF.pure_bind, Function.comp_def]

/-! ### WPA3 SAE-PK and SAE-PK+ Specification (`hostap` `src/common/sae_pk.c`) -/

/-- Symmetric authenticated wrapping interface (`AES-SIV(KEK, plaintext)` in `sae_pk.c` lines
694–696 and 831–833). -/
structure SAEPKWrap (bKek : ℕ) (Plain : Type) where
  /-- Deterministic key-wrap / SIV encryption under `KEK`. -/
  wrap : BitString bKek → Plain → List Byte
  /-- Validating key-unwrap / SIV decryption under `KEK`, returning `none` on integrity failure. -/
  unwrap : BitString bKek → List Byte → Option Plain
  /-- Exact round-trip correctness. -/
  unwrap_wrap : ∀ kek m, unwrap kek (wrap kek m) = some m

attribute [simp, scoped grind =] SAEPKWrap.unwrap_wrap

/-- Raw SAE-PK fingerprint bits `L(Hash(SSID || M || K_AP), 0, 8 * sec + fpBits)` (`sae_pk.c`
line 725). The password encodes the `fpBits` suffix after verifying the `8 * sec` leading zero bits.
-/
def saePkFingerprint (fpHash : List Byte → List Bool) (sec fpBits : ℕ)
    (ssid modifier kAp : List Byte) : List Bool :=
  (fpHash (lvCat [ssid, modifier, kAp])).take (8 * sec + fpBits)

/-- SAE-PK fingerprint validation predicate (`sae_pk.c` `sae_pk_valid_fingerprint`): checks that
`Hash(SSID || M || K_AP)` has at least `8 * sec + fpBits` bits, starts with `8 * sec` zero bits,
and matches `expectedFp` on the remaining `fpBits` bits of `saePkFingerprint`. -/
def saePkCheckFingerprint (fpHash : List Byte → List Bool) (sec fpBits : ℕ)
    (ssid modifier kAp : List Byte) (expectedFp : List Bool) : Bool :=
  let digest := fpHash (lvCat [ssid, modifier, kAp])
  let fp := saePkFingerprint fpHash sec fpBits ssid modifier kAp
  decide (8 * sec + fpBits ≤ digest.length) &&
    (fp.take (8 * sec)).all (· == false) &&
    decide (fp.drop (8 * sec) = expectedFp)

/-- `saePkCheckFingerprint` holds if and only if the digest has length at least `8 * sec + fpBits`
and `saePkFingerprint` equals `8 * sec` zero bits followed by `expectedFp`. -/
theorem saePkCheckFingerprint_eq_true_iff (fpHash : List Byte → List Bool) (sec fpBits : ℕ)
    (ssid modifier kAp : List Byte) (expectedFp : List Bool) :
    saePkCheckFingerprint fpHash sec fpBits ssid modifier kAp expectedFp = true ↔
      8 * sec + fpBits ≤ (fpHash (lvCat [ssid, modifier, kAp])).length ∧
        saePkFingerprint fpHash sec fpBits ssid modifier kAp =
          List.replicate (8 * sec) false ++ expectedFp := by
  unfold saePkCheckFingerprint
  set fp := saePkFingerprint fpHash sec fpBits ssid modifier kAp
  constructor
  · intro h
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at h
    obtain ⟨⟨hlen, hall⟩, hdrop⟩ := h
    have hlen_fp : fp.length = 8 * sec + fpBits := by
      simp only [fp, saePkFingerprint, List.length_take, Nat.min_eq_left hlen]
    have hle : 8 * sec ≤ fp.length := by omega
    have htake : fp.take (8 * sec) = List.replicate (8 * sec) false :=
      List.eq_replicate_iff.mpr ⟨by simp only [List.length_take, Nat.min_eq_left hle], hall⟩
    exact ⟨hlen, by rw [← List.take_append_drop (8 * sec) fp, htake, hdrop]⟩
  · rintro ⟨hlen, hfp⟩
    have htake : fp.take (8 * sec) = List.replicate (8 * sec) false := by
      rw [hfp, List.take_left' (by simp)]
    have hdrop : fp.drop (8 * sec) = expectedFp := by
      rw [hfp, List.drop_left' (by simp)]
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq]
    refine ⟨⟨hlen, fun b hb => ?_⟩, hdrop⟩
    rw [htake] at hb
    exact List.eq_of_mem_replicate hb

/-- Framed SAE-PK `KeyAuth` signature transcript matching `sae_pk.c` line 560:
`eleAP || eleSTA || scaAP || scaSTA || M || K_AP || AP-BSSID || STA-MAC`, encoded to `List Bool`
via `Cslib.Crypto.bytesToBitsBE` for canonical `WordSignatureScheme`. -/
def saePkSigData {q : ℕ} {G : Type*} [AddCommGroup G] [Module (ZMod q) G]
    (p : DragonflyParams q G) (apMsg staMsg : CommitMsg q G)
    (modifier kAp apBssid staMac : List Byte) : List Bool :=
  bytesToBitsBE <| lvCat
    [p.encode apMsg.element, p.encode staMsg.element,
     encodeScalar apMsg.scalar, encodeScalar staMsg.scalar,
     modifier, kAp, apBssid, staMac]

/-- `saePkSigData` is jointly injective in all eight signed protocol fields. -/
theorem saePkSigData_injective {q : ℕ} [NeZero q] {G : Type*} [AddCommGroup G] [Module (ZMod q) G]
    (p : DragonflyParams q G) {ap₁ sta₁ ap₂ sta₂ : CommitMsg q G}
    {m₁ k₁ b₁ s₁ m₂ k₂ b₂ s₂ : List Byte}
    (h : saePkSigData p ap₁ sta₁ m₁ k₁ b₁ s₁ = saePkSigData p ap₂ sta₂ m₂ k₂ b₂ s₂) :
    ap₁ = ap₂ ∧ sta₁ = sta₂ ∧ m₁ = m₂ ∧ k₁ = k₂ ∧ b₁ = b₂ ∧ s₁ = s₂ := by
  have hbytes : lvCat [p.encode ap₁.element, p.encode sta₁.element,
      encodeScalar ap₁.scalar, encodeScalar sta₁.scalar, m₁, k₁, b₁, s₁] =
      lvCat [p.encode ap₂.element, p.encode sta₂.element,
      encodeScalar ap₂.scalar, encodeScalar sta₂.scalar, m₂, k₂, b₂, s₂] := by
    have hdec := congrArg bitsToBytesBE? h
    simpa only [saePkSigData, bitsToBytesBE?_bytesToBitsBE, Option.some.injEq] using hdec
  have hlist := lvCat_injective hbytes
  simp only [List.cons.injEq, and_true] at hlist
  obtain ⟨heA, heS, hsA, hsS, hm, hk, hb, hs⟩ := hlist
  refine ⟨?_, ?_, hm, hk, hb, hs⟩
  · cases ap₁; cases ap₂
    exact congrArg₂ CommitMsg.mk (encodeScalar_injective hsA) (encode_injective p heA)
  · cases sta₁; cases sta₂
    exact congrArg₂ CommitMsg.mk (encodeScalar_injective hsS) (encode_injective p heS)

/-- Standard SAE-PK AP Confirm payload (`sae_pk.c` lines 673–697): sends `confirmAP`, plaintext
`kAp` (FILS Public Key), plaintext `keyAuth` (FILS Key Confirmation signature), and `KEK`-wrapped
`encModifier` (SAE-PK element). -/
structure SAEPKConfirmPayload (bConfirm : ℕ) where
  /-- Standard SAE Confirm tag `CN(KCK, ...)`. -/
  confirmAP : BitString bConfirm
  /-- AP public verification key `K_AP` (transmitted in plaintext in standard SAE-PK). -/
  kAp : List Byte
  /-- Digital signature `KeyAuth = Sign(sk_AP, sigData)` (transmitted in plaintext in SAE-PK). -/
  keyAuth : List Bool
  /-- `KEK`-wrapped modifier `EncryptedModifier = Wrap(KEK, M)`. -/
  encModifier : List Byte
  deriving DecidableEq

/-- Plaintext credential bundle encrypted under `KEK` in the hardened `SAE-PK+` variant so passive
observers receive neither plaintext `K_AP` nor a plaintext signature oracle `KeyAuth` for `M`. -/
structure SAEPKBundle where
  /-- Secret modifier `M`. -/
  modifier : List Byte
  /-- AP public verification key `K_AP`. -/
  kAp : List Byte
  /-- AP signature `KeyAuth = Sign(sk_AP, sigData)`. -/
  keyAuth : List Bool
  deriving DecidableEq

/-- Hardened `SAE-PK+` AP Confirm payload: sends `confirmAP` and a single `KEK`-wrapped
`encBundle = Wrap(KEK, (M, K_AP, KeyAuth))`. -/
structure SAEPKPlusConfirmPayload (bConfirm : ℕ) where
  /-- SAE Confirm tag `CN(KCK, ...)`. -/
  confirmAP : BitString bConfirm
  /-- `KEK`-wrapped `(M, K_AP, KeyAuth)` bundle. -/
  encBundle : List Byte
  deriving DecidableEq

/-- Configuration of an SAE-PK / SAE-PK+ deployment over canonical `WordSignatureScheme`. -/
structure SAEPKConfig (bKek : ℕ) where
  /-- Proof-of-work security parameter `Sec` (`8 * sec` leading zero bits in fingerprint). -/
  sec : ℕ
  /-- Fingerprint payload bit length embedded in the Base32 SAE-PK password. -/
  fpBits : ℕ
  /-- Fingerprint hash `Hash(SSID || M || K_AP) → bits`. -/
  fpHash : List Byte → List Bool
  /-- Canonical digital signature scheme (`WordSignatureScheme`). -/
  sigScheme : WordSignatureScheme
  /-- Modifier wrapper (`AES-SIV` under `KEK`) for standard SAE-PK. -/
  modWrap : SAEPKWrap bKek (List Byte)
  /-- Full-bundle wrapper (`AES-SIV` under `KEK`) for hardened SAE-PK+. -/
  bundleWrap : SAEPKWrap bKek SAEPKBundle

section SAEPKExecution

variable {q bKck bPmk bKek bConfirm : ℕ} {G : Type*} [AddCommGroup G] [Module (ZMod q) G]

/-- Standard SAE-PK AP Confirm generation (`sae_pk.c` `sae_write_confirm_pk`). -/
def saePkApConfirm (p : DragonflyParams q G) (ks : SAEKeySchedule bKck bPmk bKek bConfirm)
    (cfg : SAEPKConfig bKek) (variant : SAEVariant) (ctxAP : SAESessionCtx)
    (kck : BitString bKck) (kek : BitString bKek) (scAP : ℕ)
    (apMsg staMsg : CommitMsg q G) (modifier kAp : List Byte) (skAp : List Bool) :
    ProbComp (SAEPKConfirmPayload bConfirm) := do
  let confirmAP := saeMakeConfirm p ks variant ctxAP kck scAP apMsg staMsg
  let sigMsg := saePkSigData p apMsg staMsg modifier kAp ctxAP.ownMac ctxAP.peerMac
  let keyAuth ← cfg.sigScheme.sign skAp sigMsg
  let encMod := cfg.modWrap.wrap kek modifier
  return ⟨confirmAP, kAp, keyAuth, encMod⟩

/-- Standard SAE-PK STA Confirm verification (`sae_pk.c` `sae_check_confirm_pk`): verifies
`confirmAP`, unwraps `M` using `KEK`, checks `saePkCheckFingerprint`, and verifies `KeyAuth` under
`K_AP`. -/
def saePkStaVerify (p : DragonflyParams q G) (ks : SAEKeySchedule bKck bPmk bKek bConfirm)
    (cfg : SAEPKConfig bKek) (variant : SAEVariant) (ctxSTA : SAESessionCtx)
    (kck : BitString bKck) (kek : BitString bKek) (scAP : ℕ)
    (staMsg apMsg : CommitMsg q G) (expectedFp : List Bool)
    (payload : SAEPKConfirmPayload bConfirm) : Bool :=
  if !saeVerifyConfirm p ks variant ctxSTA kck scAP staMsg apMsg payload.confirmAP then
    false
  else
    match cfg.modWrap.unwrap kek payload.encModifier with
    | none => false
    | some modifier =>
      if !saePkCheckFingerprint cfg.fpHash cfg.sec cfg.fpBits
          ctxSTA.ssid modifier payload.kAp expectedFp then
        false
      else
        let sigMsg := saePkSigData p apMsg staMsg modifier payload.kAp ctxSTA.peerMac ctxSTA.ownMac
        cfg.sigScheme.verify (bytesToBitsBE payload.kAp) sigMsg payload.keyAuth

/-- Hardened `SAE-PK+` AP Confirm generation: encrypts `(M, K_AP, KeyAuth)` jointly under `KEK`. -/
def saePkPlusApConfirm (p : DragonflyParams q G) (ks : SAEKeySchedule bKck bPmk bKek bConfirm)
    (cfg : SAEPKConfig bKek) (variant : SAEVariant) (ctxAP : SAESessionCtx)
    (kck : BitString bKck) (kek : BitString bKek) (scAP : ℕ)
    (apMsg staMsg : CommitMsg q G) (modifier kAp : List Byte) (skAp : List Bool) :
    ProbComp (SAEPKPlusConfirmPayload bConfirm) := do
  let confirmAP := saeMakeConfirm p ks variant ctxAP kck scAP apMsg staMsg
  let sigMsg := saePkSigData p apMsg staMsg modifier kAp ctxAP.ownMac ctxAP.peerMac
  let keyAuth ← cfg.sigScheme.sign skAp sigMsg
  let encBundle := cfg.bundleWrap.wrap kek ⟨modifier, kAp, keyAuth⟩
  return ⟨confirmAP, encBundle⟩

/-- Hardened `SAE-PK+` STA Confirm verification: verifies `confirmAP`, unwraps `(M, K_AP, KeyAuth)`
under `KEK`, checks the fingerprint, and verifies `KeyAuth`. -/
def saePkPlusStaVerify (p : DragonflyParams q G) (ks : SAEKeySchedule bKck bPmk bKek bConfirm)
    (cfg : SAEPKConfig bKek) (variant : SAEVariant) (ctxSTA : SAESessionCtx)
    (kck : BitString bKck) (kek : BitString bKek) (scAP : ℕ)
    (staMsg apMsg : CommitMsg q G) (expectedFp : List Bool)
    (payload : SAEPKPlusConfirmPayload bConfirm) : Bool :=
  if !saeVerifyConfirm p ks variant ctxSTA kck scAP staMsg apMsg payload.confirmAP then
    false
  else
    match cfg.bundleWrap.unwrap kek payload.encBundle with
    | none => false
    | some bundle =>
      if !saePkCheckFingerprint cfg.fpHash cfg.sec cfg.fpBits
          ctxSTA.ssid bundle.modifier bundle.kAp expectedFp then
        false
      else
        let sigMsg := saePkSigData p apMsg staMsg bundle.modifier bundle.kAp
          ctxSTA.peerMac ctxSTA.ownMac
        cfg.sigScheme.verify (bytesToBitsBE bundle.kAp) sigMsg bundle.keyAuth

/-- **Exact Honest-Run Completeness of Standard WPA3 SAE-PK:** under a valid AP key pair
`(bytesToBitsBE kAp, skAp) ∈ (cfg.sigScheme.keyGen n).support` matching `expectedFp`, every
payload emitted by `saePkApConfirm` is accepted by `saePkStaVerify`. -/
theorem saePk_honest_complete (p : DragonflyParams q G)
    (ks : SAEKeySchedule bKck bPmk bKek bConfirm) (cfg : SAEPKConfig bKek)
    (variant : SAEVariant) (ctxSTA : SAESessionCtx)
    (kck : BitString bKck) (kek : BitString bKek) (scAP : ℕ)
    (staMsg apMsg : CommitMsg q G) (n : ℕ) (modifier kAp : List Byte) (skAp : List Bool)
    (expectedFp : List Bool)
    (hkey : (bytesToBitsBE kAp, skAp) ∈ (ProbComp.eval (cfg.sigScheme.keyGen n)).support)
    (hfp : saePkCheckFingerprint cfg.fpHash cfg.sec cfg.fpBits ctxSTA.ssid modifier kAp
      expectedFp = true)
    (payload : SAEPKConfirmPayload bConfirm)
    (hmem : payload ∈ (ProbComp.eval (saePkApConfirm p ks cfg variant ctxSTA.peerCtx kck kek scAP
      apMsg staMsg modifier kAp skAp)).support) :
    saePkStaVerify p ks cfg variant ctxSTA kck kek scAP staMsg apMsg expectedFp payload = true := by
  dsimp only [saePkApConfirm] at hmem
  supp_cases hmem with ⟨sig, hsig, rfl⟩
  have hvf := cfg.sigScheme.verify_sign n (bytesToBitsBE kAp) skAp hkey _ sig hsig
  simp only [saePkStaVerify, saeVerifyConfirm, decide_true, Bool.not_true, Bool.false_eq_true,
    ↓reduceIte, cfg.modWrap.unwrap_wrap, hfp, SAESessionCtx.peerCtx] at hvf ⊢
  exact hvf

/-- **Exact Honest-Run Completeness of Hardened `SAE-PK+`:** under a valid AP key pair matching
`expectedFp`, every payload emitted by `saePkPlusApConfirm` is accepted by `saePkPlusStaVerify`. -/
theorem saePkPlus_honest_complete (p : DragonflyParams q G)
    (ks : SAEKeySchedule bKck bPmk bKek bConfirm) (cfg : SAEPKConfig bKek)
    (variant : SAEVariant) (ctxSTA : SAESessionCtx)
    (kck : BitString bKck) (kek : BitString bKek) (scAP : ℕ)
    (staMsg apMsg : CommitMsg q G) (n : ℕ) (modifier kAp : List Byte) (skAp : List Bool)
    (expectedFp : List Bool)
    (hkey : (bytesToBitsBE kAp, skAp) ∈ (ProbComp.eval (cfg.sigScheme.keyGen n)).support)
    (hfp : saePkCheckFingerprint cfg.fpHash cfg.sec cfg.fpBits ctxSTA.ssid modifier kAp
      expectedFp = true)
    (payload : SAEPKPlusConfirmPayload bConfirm)
    (hmem : payload ∈ (ProbComp.eval (saePkPlusApConfirm p ks cfg variant ctxSTA.peerCtx kck kek
      scAP apMsg staMsg modifier kAp skAp)).support) :
    saePkPlusStaVerify p ks cfg variant ctxSTA kck kek scAP staMsg apMsg expectedFp
      payload = true := by
  dsimp only [saePkPlusApConfirm] at hmem
  supp_cases hmem with ⟨sig, hsig, rfl⟩
  have hvf := cfg.sigScheme.verify_sign n (bytesToBitsBE kAp) skAp hkey _ sig hsig
  simp only [saePkPlusStaVerify, saeVerifyConfirm, decide_true, Bool.not_true, Bool.false_eq_true,
    ↓reduceIte, cfg.bundleWrap.unwrap_wrap, hfp, SAESessionCtx.peerCtx] at hvf ⊢
  exact hvf

end SAEPKExecution

end Cslib.Crypto.Protocols.PAKE.WPA3SAE
