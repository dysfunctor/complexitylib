/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.PAKE.CPace.Framing
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Module.Defs
import CslibFrontier.Crypto.Computational.UnitSampling
import CslibFrontier.Foundations.Algebra.Module.ZModPrimeOrder
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.UniformRelabel

/-!
# WPA3 SAE / Dragonfly Prime-Order Group Core and Commit Hiding

Formalizes the prime-order group layer of the Dragonfly key exchange (RFC 7664, §§2–3) and WPA3
Simultaneous Authentication of Equals (IEEE 802.11 SAE, supporting both Hunting-and-Pecking and
Hash-to-Element PWE derivation as implemented in `hostap` `src/common/sae.c`) over an additive
prime-order `ZMod q`-module `G`, directly aligned with `CslibFrontier.Crypto.Protocols.PAKE.CPace`.

## Main definitions

* `Cslib.Crypto.Protocols.PAKE.WPA3SAE.sortedMacPair`: canonical `(max, min)` MAC-address pair
  ordered via `CPace.lexGreater` (RFC 7664 §1.2.1, `sae.c` `sae_max_min_addr`).
* `Cslib.Crypto.Protocols.PAKE.WPA3SAE.PWEMode`,
  `Cslib.Crypto.Protocols.PAKE.WPA3SAE.DragonflyParams`: PWE derivation mode selector
  (`.huntingAndPecking`, `.hashToElement`) and prime-order group/hash environment.
* `Cslib.Crypto.Protocols.PAKE.WPA3SAE.derivePWEHnP`,
  `Cslib.Crypto.Protocols.PAKE.WPA3SAE.derivePT`,
  `Cslib.Crypto.Protocols.PAKE.WPA3SAE.derivePWEH2E`,
  `Cslib.Crypto.Protocols.PAKE.WPA3SAE.derivePWE`: Hunting-and-Pecking and Hash-to-Element PWE
  derivation (`PWE = val • PT` with unit MAC-binding scalar `val ∈ (ZMod q)ˣ`).
* `Cslib.Crypto.Protocols.PAKE.WPA3SAE.CommitSecrets`,
  `Cslib.Crypto.Protocols.PAKE.WPA3SAE.IsRfcCommitSecrets`,
  `Cslib.Crypto.Protocols.PAKE.WPA3SAE.RfcCommitSecrets`,
  `Cslib.Crypto.Protocols.PAKE.WPA3SAE.CommitMsg`,
  `Cslib.Crypto.Protocols.PAKE.WPA3SAE.WireCommitMsg`,
  `Cslib.Crypto.Protocols.PAKE.WPA3SAE.commitFull`,
  `Cslib.Crypto.Protocols.PAKE.WPA3SAE.commit`,
  `Cslib.Crypto.Protocols.PAKE.WPA3SAE.commitRfc`,
  `Cslib.Crypto.Protocols.PAKE.WPA3SAE.deriveSharedGroup`,
  `Cslib.Crypto.Protocols.PAKE.WPA3SAE.processCommitGroup`,
  `Cslib.Crypto.Protocols.PAKE.WPA3SAE.processCommitRfc`,
  `Cslib.Crypto.Protocols.PAKE.WPA3SAE.processCommitWire`: Dragonfly Commit construction
  `scalar = rand + mask`, `element = -(mask • PWE)`, group-level (`processCommitRfc`) and
  wire-level (`processCommitWire`) `1 < scalar < q` validation alongside `processCommitGroup`
  reflection/non-identity/nonzero-`K` guards, and shared-secret recovery
  `K = rand • (peer.element + peer.scalar • PWE)` (RFC 7664 §3.3).
* `Cslib.Crypto.Protocols.PAKE.WPA3SAE.commitFullLaw`,
  `Cslib.Crypto.Protocols.PAKE.WPA3SAE.passiveCommitFullLaw`,
  `Cslib.Crypto.Protocols.PAKE.WPA3SAE.commitUnitLaw`,
  `Cslib.Crypto.Protocols.PAKE.WPA3SAE.passiveCommitUnitLaw`,
  `Cslib.Crypto.Protocols.PAKE.WPA3SAE.commitRfcLaw`,
  `Cslib.Crypto.Protocols.PAKE.WPA3SAE.passiveCommitRfcLaw`: single-commit and two-message passive
  commit distributions over full `ZMod q`, the relaxed unit `(ZMod q)ˣ` model, and exact
  RFC 7664 §3.3 valid secrets (`rand, mask, rand + mask ∉ {0, 1}`, nonempty for `5 ≤ q`).

## Main results

* `Cslib.Crypto.Protocols.PAKE.WPA3SAE.sortedMacPair_comm`,
  `Cslib.Crypto.Protocols.PAKE.WPA3SAE.derivePWE_comm`,
  `Cslib.Crypto.Protocols.PAKE.WPA3SAE.derivePWEH2E_ne_zero_iff`,
  `Cslib.Crypto.Protocols.PAKE.WPA3SAE.derivePWEH2E_mac_ratio`: MAC-order symmetry of both PWE
  derivation modes, non-degeneracy preservation of H2E, and cross-MAC H2E unit-ratio relation.
* `Cslib.Crypto.Protocols.PAKE.WPA3SAE.deriveSharedGroup_commitFull`,
  `Cslib.Crypto.Protocols.PAKE.WPA3SAE.deriveSharedGroup_commit`,
  `Cslib.Crypto.Protocols.PAKE.WPA3SAE.deriveSharedGroup_commitRfc`,
  `Cslib.Crypto.Protocols.PAKE.WPA3SAE.commitRfc_eq_commit`,
  `Cslib.Crypto.Protocols.PAKE.WPA3SAE.deriveSharedGroup_comm`,
  `Cslib.Crypto.Protocols.PAKE.WPA3SAE.processCommitGroup_reflection_none`,
  `Cslib.Crypto.Protocols.PAKE.WPA3SAE.processCommitGroup_honest_eq_some`,
  `Cslib.Crypto.Protocols.PAKE.WPA3SAE.processCommitRfc_eq_some_iff`,
  `Cslib.Crypto.Protocols.PAKE.WPA3SAE.processCommitRfc_commitRfc_eq_some`,
  `Cslib.Crypto.Protocols.PAKE.WPA3SAE.processCommitWire_commitRfc_eq_some`,
  `Cslib.Crypto.Protocols.PAKE.WPA3SAE.nonempty_rfcCommitSecrets_iff`,
  `Cslib.Crypto.Protocols.PAKE.WPA3SAE.two_le_card_rfcCommitSecrets`: exact Dragonfly
  cancellation, honest shared-secret agreement, RFC 7664 §3.3 group/wire acceptance, sharp `5 ≤ q`
  secret-existence boundary, and reflection abort.
* `Cslib.Crypto.Protocols.PAKE.WPA3SAE.commit_reblind_invariant`: algebraic commit malleability
  invariance under `(scalar + δ, element - δ • pwe)`.
* `Cslib.Crypto.Protocols.PAKE.WPA3SAE.commitFull_eq_of_publicShare`: exact reparameterization
  `element = a • pwe - scalar • pwe` enabling tight DDH embedding in `Security.lean`.
* `Cslib.Crypto.Protocols.PAKE.WPA3SAE.commitFullLaw_uniform`,
  `Cslib.Crypto.Protocols.PAKE.WPA3SAE.commitFullLaw_eq_of_ne_zero`,
  `Cslib.Crypto.Protocols.PAKE.WPA3SAE.passiveCommitFullLaw_eq_of_ne_zero`: exact uniformity and
  unconditional password hiding of Dragonfly commits over `ZMod q × ZMod q`.
* `Cslib.Crypto.Protocols.PAKE.WPA3SAE.closeTo_commitUnitLaw_commitFullLaw`,
  `Cslib.Crypto.Protocols.PAKE.WPA3SAE.closeTo_passiveCommitUnitLaw_passiveCommitFullLaw`,
  `Cslib.Crypto.Protocols.PAKE.WPA3SAE.closeTo_passiveCommitUnitLaw_of_ne_zero`: statistical
  distance `≤ 2 / q` per relaxed `(ZMod q)ˣ` commit, `≤ 4 / q` per passive pair, and `≤ 8 / q`
  passive two-PWE hiding (via `Cslib.Crypto.closeTo_uniformOfFintype_zmod_units`).
* `Cslib.Crypto.Protocols.PAKE.WPA3SAE.closeTo_commitRfcLaw_commitFullLaw`,
  `Cslib.Crypto.Protocols.PAKE.WPA3SAE.closeTo_passiveCommitRfcLaw_passiveCommitFullLaw`,
  `Cslib.Crypto.Protocols.PAKE.WPA3SAE.closeTo_passiveCommitRfcLaw_of_ne_zero`: statistical
  distance `≤ 6 / q` per exact RFC 7664 §3.3 commit, `≤ 12 / q` per passive pair, and `≤ 24 / q`
  passive two-PWE hiding for `5 ≤ q`.

## References

* `[Harkins2015]` D. Harkins, *Dragonfly Key Exchange*, IRTF RFC 7664 (November 2015), Sections
  1.2, 2.1–2.2, and 3.2–3.3.
* J. Malinen, `hostap` reference implementation `src/common/sae.c` (IEEE 802.11 SAE H&P and H2E
  `sae_derive_pwe_from_pt_ecc`, `sae_process_commit`).
* `[ChenPanSanina2026]` S. Chen, K. Pan, and O. Sanina, *Provable Security and Privacy Analysis of
  WPA3's SAE and SAE-PK Protocols*, EUROCRYPT 2026 / IACR ePrint 2026/348 (abstract verified;
  internal PDF locators not verified).
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.PAKE.WPA3SAE

open Cslib.Crypto Cslib.Crypto.Protocols.PAKE.CPace Cslib.Probability
open scoped ENNReal NNReal

/-! ### Canonical MAC-address ordering and PWE derivation modes -/

/-- Canonical `(max(macA, macB), min(macA, macB))` ordering of two MAC addresses via
`CPace.lexGreater` (RFC 7664 §1.2.1; `hostap` `sae_max_min_addr`). -/
def sortedMacPair (macA macB : List Byte) : List Byte × List Byte :=
  if lexGreater macA macB then (macA, macB) else (macB, macA)

/-- `sortedMacPair` is idempotent on identical MAC addresses. -/
@[simp, scoped grind =] theorem sortedMacPair_self (mac : List Byte) :
    sortedMacPair mac mac = (mac, mac) := by
  simp [sortedMacPair]

/-- `sortedMacPair` is unconditionally symmetric in the two peer MAC addresses. -/
theorem sortedMacPair_comm (macA macB : List Byte) :
    sortedMacPair macA macB = sortedMacPair macB macA := by
  rcases lexGreater_or_eq_or_symm macA macB with h | rfl | h
  · simp [sortedMacPair, h, lexGreater_asymm h]
  · rfl
  · simp [sortedMacPair, h, lexGreater_asymm h]

/-- `sortedMacPair` uniquely determines the unordered pair `{macA, macB}`. -/
theorem sortedMacPair_eq_iff {a₁ b₁ a₂ b₂ : List Byte} :
    sortedMacPair a₁ b₁ = sortedMacPair a₂ b₂ ↔
      (a₁ = a₂ ∧ b₁ = b₂) ∨ (a₁ = b₂ ∧ b₁ = a₂) := by
  constructor
  · intro h
    simp only [sortedMacPair] at h
    split_ifs at h <;> obtain ⟨h1, h2⟩ := Prod.mk.inj h <;> simp_all
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact sortedMacPair_comm a₁ b₁

/-- Password-Element (PWE) derivation mode in WPA3 SAE: legacy Hunting-and-Pecking (RFC 7664 §3.2)
or constant-time Hash-to-Element (IEEE 802.11 H2E / WPA3 v3). -/
inductive PWEMode where
  /-- Legacy Hunting-and-Pecking PWE derivation bound directly to sorted MACs and password. -/
  | huntingAndPecking
  /-- Hash-to-Element PWE derivation: `PT = hashToPT(SSID, pw, pwId)` then `PWE = val • PT`. -/
  | hashToElement
  deriving DecidableEq, Repr

/-- Prime-order additive Dragonfly / WPA3 SAE group and hash environment (RFC 7664 §§2.1–2.2,
`sae.c` H&P and H2E). The group carrier `G` is an additive `ZMod q`-module with neutral element
`0`, wire encoding `encode`, validating decoder `decode`, shared-secret projection `encodeShared`
(e.g., elliptic-curve x-coordinate `F(Q)` in RFC 7664 §2.1), and H&P/H2E PWE maps. -/
structure DragonflyParams (q : ℕ) (G : Type*) [AddCommGroup G] [Module (ZMod q) G] where
  /-- Wire encoding of a group element (e.g., uncompressed ECC coordinates). -/
  encode : G → List Byte
  /-- Shared-secret projection `F(K)` (e.g., x-coordinate in RFC 7664 §2.1). -/
  encodeShared : G → List Byte
  /-- Validating wire decoder returning `none` on malformed encodings. -/
  decode : List Byte → Option G
  /-- Every encoded group element decodes back to itself. -/
  decode_encode : ∀ x : G, decode (encode x) = some x
  /-- Hunting-and-Pecking PWE map from `(maxMac, minMac)` and password bytes (RFC 7664 §3.2). -/
  hashPWE : List Byte × List Byte → List Byte → G
  /-- H2E offline Password Token map `PT = H2E(SSID, pw, pwId)` (`sae.c` `sae_derive_pt`). -/
  hashToPT : List Byte → List Byte → List Byte → G
  /-- H2E online MAC-binding unit scalar `val ∈ (ZMod q)ˣ` from `(maxMac, minMac)` (`sae.c`
  `sae_derive_pwe_from_pt_ecc`: `val = H(0^n, max || min) mod (q - 1) + 1`). -/
  deriveMacScalar : List Byte × List Byte → (ZMod q)ˣ

attribute [simp, scoped grind =] DragonflyParams.decode_encode

section PWE

variable {q : ℕ} {G : Type*} [AddCommGroup G] [Module (ZMod q) G]

/-- `encode` is injective because `decode (encode x) = some x`. -/
theorem encode_injective (p : DragonflyParams q G) : Function.Injective p.encode := by
  intro x y h
  exact Option.some.inj (by rw [← p.decode_encode x, ← p.decode_encode y, h])

/-- Legacy Hunting-and-Pecking PWE derivation (RFC 7664 §3.2). -/
def derivePWEHnP (p : DragonflyParams q G) (pw macA macB : List Byte) : G :=
  p.hashPWE (sortedMacPair macA macB) pw

/-- H2E offline Password Token `PT` (independent of peer MAC addresses; `sae.c`
`sae_derive_pt`). -/
def derivePT (p : DragonflyParams q G) (ssid pw pwId : List Byte) : G :=
  p.hashToPT ssid pw pwId

/-- H2E online PWE derivation `PWE = val • PT` (`sae.c` `sae_derive_pwe_from_pt_ecc`). -/
def derivePWEH2E (p : DragonflyParams q G) (ssid pw pwId macA macB : List Byte) : G :=
  p.deriveMacScalar (sortedMacPair macA macB) • derivePT p ssid pw pwId

/-- Unified WPA3 SAE PWE derivation dispatching on `PWEMode`. -/
def derivePWE (p : DragonflyParams q G) (mode : PWEMode)
    (ssid pw pwId macA macB : List Byte) : G :=
  match mode with
  | .huntingAndPecking => derivePWEHnP p pw macA macB
  | .hashToElement => derivePWEH2E p ssid pw pwId macA macB

/-- Hunting-and-Pecking PWE derivation is symmetric in `(macA, macB)`. -/
theorem derivePWEHnP_comm (p : DragonflyParams q G) (pw macA macB : List Byte) :
    derivePWEHnP p pw macA macB = derivePWEHnP p pw macB macA := by
  simp [derivePWEHnP, sortedMacPair_comm]

/-- Hash-to-Element PWE derivation is symmetric in `(macA, macB)`. -/
theorem derivePWEH2E_comm (p : DragonflyParams q G) (ssid pw pwId macA macB : List Byte) :
    derivePWEH2E p ssid pw pwId macA macB = derivePWEH2E p ssid pw pwId macB macA := by
  simp [derivePWEH2E, sortedMacPair_comm]

/-- Both WPA3 SAE PWE derivation modes are unconditionally symmetric in `(macA, macB)`. -/
theorem derivePWE_comm (p : DragonflyParams q G) (mode : PWEMode)
    (ssid pw pwId macA macB : List Byte) :
    derivePWE p mode ssid pw pwId macA macB = derivePWE p mode ssid pw pwId macB macA := by
  cases mode
  · exact derivePWEHnP_comm p pw macA macB
  · exact derivePWEH2E_comm p ssid pw pwId macA macB

/-- H2E preserves non-degeneracy: `derivePWEH2E ≠ 0` if and only if the offline Password Token
`PT = derivePT p ssid pw pwId` is nonzero. -/
@[simp, scoped grind =] theorem derivePWEH2E_ne_zero_iff (p : DragonflyParams q G)
    (ssid pw pwId macA macB : List Byte) :
    derivePWEH2E p ssid pw pwId macA macB ≠ 0 ↔ derivePT p ssid pw pwId ≠ 0 := by
  simp only [derivePWEH2E, ne_eq]
  refine not_congr ⟨fun h => ?_, fun h => by simp [h]⟩
  simpa only [inv_smul_smul, smul_zero] using
    congrArg ((p.deriveMacScalar (sortedMacPair macA macB))⁻¹ • ·) h

/-- Any two H2E PWEs for the same `(ssid, pw, pwId)` across distinct MAC pairs are related by an
explicit unit ratio `(val₂ * val₁⁻¹) • pwe₁ = pwe₂`. -/
theorem derivePWEH2E_mac_ratio (p : DragonflyParams q G) (ssid pw pwId
    macA₁ macB₁ macA₂ macB₂ : List Byte) :
    (p.deriveMacScalar (sortedMacPair macA₂ macB₂) *
      (p.deriveMacScalar (sortedMacPair macA₁ macB₁))⁻¹) •
      derivePWEH2E p ssid pw pwId macA₁ macB₁ =
      derivePWEH2E p ssid pw pwId macA₂ macB₂ := by
  simp only [derivePWEH2E, mul_smul, inv_smul_smul]

end PWE

/-! ### Dragonfly Commit messages, shared secret, and malleability (RFC 7664 §3.3) -/

/-- Relaxed ephemeral unit commit secrets `(rand, mask) ∈ (ZMod q)ˣ × (ZMod q)ˣ` of one Dragonfly
party. This relaxed `(ZMod q)ˣ` model omits the RFC 7664 §3.3 exclusions `rand ≠ 1`, `mask ≠ 1`,
and `rand + mask ∉ {0, 1}` (see `RfcCommitSecrets` for exact RFC 7664 §3.3 secret validity). -/
structure CommitSecrets (q : ℕ) where
  /-- Ephemeral private scalar `rand`. -/
  rand : (ZMod q)ˣ
  /-- Ephemeral blinding scalar `mask`. -/
  mask : (ZMod q)ˣ
  deriving DecidableEq

/-- RFC 7664 §3.3 secret-validity predicate on `(rand, mask) : ZMod q × ZMod q`: for `q > 0`,
requires `1 < rand < q`, `1 < mask < q`, and `1 < (rand + mask) mod q < q` (expressed in `ZMod q`
as `rand, mask, rand + mask ∉ {0, 1}`). -/
def IsRfcCommitSecrets {q : ℕ} (rand mask : ZMod q) : Prop :=
  rand ≠ 0 ∧ rand ≠ 1 ∧ mask ≠ 0 ∧ mask ≠ 1 ∧ rand + mask ≠ 0 ∧ rand + mask ≠ 1

instance {q : ℕ} (rand mask : ZMod q) : Decidable (IsRfcCommitSecrets rand mask) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))

/-- RFC 7664 §3.3 valid ephemeral commit secrets `(rand, mask)` with `1 < rand < q`, `1 < mask < q`,
and `1 < (rand + mask) mod q < q`. -/
structure RfcCommitSecrets (q : ℕ) where
  /-- Ephemeral private scalar `rand`. -/
  rand : ZMod q
  /-- Ephemeral blinding scalar `mask`. -/
  mask : ZMod q
  /-- Proof of RFC 7664 §3.3 secret validity (`rand, mask, rand + mask ∉ {0, 1}`). -/
  valid : IsRfcCommitSecrets rand mask
  deriving DecidableEq

/-- Canonical equivalence between `RfcCommitSecrets q` and the subtype of valid secret pairs in
`ZMod q × ZMod q`. -/
def RfcCommitSecrets.equivSubtype {q : ℕ} :
    RfcCommitSecrets q ≃ { p : ZMod q × ZMod q // IsRfcCommitSecrets p.1 p.2 } where
  toFun s := ⟨(s.rand, s.mask), s.valid⟩
  invFun p := ⟨p.val.1, p.val.2, p.property⟩
  left_inv s := by cases s; rfl
  right_inv p := by rcases p with ⟨⟨_, _⟩, _⟩; rfl

instance RfcCommitSecrets.instFintype {q : ℕ} [NeZero q] : Fintype (RfcCommitSecrets q) :=
  Fintype.ofEquiv _ RfcCommitSecrets.equivSubtype.symm

/-- Embed RFC 7664 §3.3 valid commit secrets into relaxed `CommitSecrets q` when `q` is prime. -/
def RfcCommitSecrets.toCommitSecrets {q : ℕ} [Fact q.Prime] (sec : RfcCommitSecrets q) :
    CommitSecrets q :=
  ⟨Units.mk0 sec.rand sec.valid.1, Units.mk0 sec.mask sec.valid.2.2.1⟩

/-- Every RFC 7664 §3.3 valid secret pair yields a commit scalar satisfying `1 < scalar.val`. -/
theorem RfcCommitSecrets.scalar_val_gt_one {q : ℕ} [NeZero q] (sec : RfcCommitSecrets q) :
    1 < (sec.rand + sec.mask).val := by
  rcases sec with ⟨r, m, _, _, _, _, hsum0, hsum1⟩
  dsimp only
  have h0 : (r + m).val ≠ 0 := fun h => hsum0 ((ZMod.val_eq_zero _).mp h)
  have h1 : (r + m).val ≠ 1 := fun h => hsum1 (by
    have := congrArg (fun n : ℕ => (n : ZMod q)) h
    simpa only [ZMod.natCast_zmod_val, Nat.cast_one] using this)
  omega

/-- On-the-wire Dragonfly Commit message `(scalar, element)` at the group level (RFC 7664 §3.3). -/
structure CommitMsg (q : ℕ) (G : Type*) where
  /-- Commit scalar `scalar = rand + mask (mod q)`. -/
  scalar : ZMod q
  /-- Commit element `element = -(mask • PWE)`. -/
  element : G
  deriving DecidableEq

/-- Wire-encoded Dragonfly Commit message `(scalar, elementBytes)` carrying the raw unreduced wire
scalar `scalar : ℕ` prior to RFC 7664 §3.3 range validation `1 < scalar < q`. -/
structure WireCommitMsg where
  /-- Raw wire commit scalar prior to RFC 7664 §3.3 range validation `1 < scalar < q`. -/
  scalar : ℕ
  /-- Wire-encoded commit element bytes. -/
  elementBytes : List Byte
  deriving DecidableEq

/-- Canonical equivalence `CommitMsg q G ≃ ZMod q × G`. -/
def CommitMsg.equivProd {q : ℕ} {G : Type*} : CommitMsg q G ≃ ZMod q × G where
  toFun m := (m.scalar, m.element)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance CommitMsg.instFintype {q : ℕ} {G : Type*} [NeZero q] [Fintype G] :
    Fintype (CommitMsg q G) :=
  Fintype.ofEquiv (ZMod q × G) CommitMsg.equivProd.symm

instance CommitMsg.instNonempty {q : ℕ} {G : Type*} [Nonempty G] :
    Nonempty (CommitMsg q G) :=
  ⟨⟨0, Classical.arbitrary G⟩⟩

section CommitAlgebra

variable {q : ℕ} {G : Type*} [AddCommGroup G] [Module (ZMod q) G]

/-- Unconstrained Dragonfly commit construction from arbitrary `(rand, mask) : ZMod q × ZMod q`:
`scalar = rand + mask`, `element = -(mask • pwe)` (RFC 7664 §3.3). -/
def commitFull (pwe : G) (rand mask : ZMod q) : CommitMsg q G :=
  ⟨rand + mask, -(mask • pwe)⟩

/-- Relaxed unit-secret Dragonfly commit construction from `sec : CommitSecrets q`. -/
def commit (pwe : G) (sec : CommitSecrets q) : CommitMsg q G :=
  commitFull pwe sec.rand sec.mask

/-- Exact RFC 7664 §3.3 Dragonfly commit construction from `sec : RfcCommitSecrets q`. -/
def commitRfc (pwe : G) (sec : RfcCommitSecrets q) : CommitMsg q G :=
  commitFull pwe sec.rand sec.mask

/-- Exact RFC 7664 §3.3 commit agrees with `commit` on the embedded unit secrets
`sec.toCommitSecrets`. -/
@[simp] theorem commitRfc_eq_commit [Fact q.Prime] (pwe : G)
    (sec : RfcCommitSecrets q) :
    commitRfc pwe sec = commit pwe sec.toCommitSecrets := rfl

/-- In any `ZMod q`-module over prime `q`, `(rand, mask) ↦ commitFull pwe rand mask` is injective
whenever `pwe ≠ 0`. -/
theorem commitFull_injective [Fact q.Prime] {pwe : G} (hpwe : pwe ≠ 0) :
    Function.Injective (fun p : ZMod q × ZMod q => commitFull pwe p.1 p.2) := by
  rintro ⟨r₁, m₁⟩ ⟨r₂, m₂⟩ h
  obtain ⟨hsca, helem⟩ := CommitMsg.mk.inj h
  have hsub : (m₁ - m₂) • pwe = 0 := by
    rw [sub_smul, sub_eq_zero]
    exact neg_inj.mp helem
  have hm : m₁ = m₂ := by
    by_contra hne
    have h0 : pwe = 0 := by
      simpa only [← mul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hne), one_smul, smul_zero] using
        congrArg ((m₁ - m₂)⁻¹ • ·) hsub
    exact hpwe h0
  subst hm
  exact Prod.ext (add_right_cancel hsca) rfl

/-- `commitRfc pwe` is injective on `RfcCommitSecrets q` whenever `q` is prime and `pwe ≠ 0`. -/
theorem commitRfc_injective [Fact q.Prime] {pwe : G} (hpwe : pwe ≠ 0) :
    Function.Injective (commitRfc (q := q) pwe) := by
  intro s₁ s₂ h
  have hp := @commitFull_injective q G _ _ _ pwe hpwe (s₁.rand, s₁.mask) (s₂.rand, s₂.mask) h
  cases s₁; cases s₂
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
  rfl

/-- Every RFC 7664 §3.3 valid commit over a nonzero `pwe` has a non-identity group element. -/
theorem commitRfc_element_ne_zero [Fact q.Prime] {pwe : G} (hpwe : pwe ≠ 0)
    (sec : RfcCommitSecrets q) : (commitRfc pwe sec).element ≠ 0 := by
  rcases sec with ⟨_, m, _, _, hm0, _, _, _⟩
  simp only [commitRfc, commitFull, ne_eq, neg_eq_zero]
  intro h
  have h0 : pwe = 0 := by
    simpa only [← mul_smul, inv_mul_cancel₀ hm0, one_smul, smul_zero] using
      congrArg (m⁻¹ • ·) h
  exact hpwe h0

/-- Every RFC 7664 §3.3 valid commit over a nonzero `pwe` has nonzero unmasked share
`element + scalar • pwe = rand • pwe ≠ 0`, eliminating the `rand = 0` zero-unmasked-share
degeneracy (which paired with `K = 0` confirm-tag detection would expose `pwe`). -/
theorem commitRfc_recover_ne_zero [Fact q.Prime] {pwe : G} (hpwe : pwe ≠ 0)
    (sec : RfcCommitSecrets q) :
    (commitRfc pwe sec).element + (commitRfc pwe sec).scalar • pwe ≠ 0 := by
  rcases sec with ⟨r, m, hr0, _, _, _, _, _⟩
  have heq : -(m • pwe) + (r + m) • pwe = r • pwe := by
    rw [add_smul]
    abel
  simp only [commitRfc, commitFull, heq, ne_eq]
  intro h
  have h0 : pwe = 0 := by
    simpa only [← mul_smul, inv_mul_cancel₀ hr0, one_smul, smul_zero] using
      congrArg (r⁻¹ • ·) h
  exact hpwe h0

/-- Wire-encoded Dragonfly commit message with canonical scalar `(commit pwe sec).scalar.val`. -/
def commitWire (p : DragonflyParams q G) (pwe : G) (sec : CommitSecrets q) : WireCommitMsg :=
  let msg := commit pwe sec
  ⟨msg.scalar.val, p.encode msg.element⟩

/-- Exact reparameterization of `commitFull` via the DH public share `a • pwe` and commit scalar
`s = a + m`: `element = a • pwe - s • pwe`. Used by the DDH reduction in `Security.lean`. -/
theorem commitFull_eq_of_publicShare (pwe : G) (a m : ZMod q) :
    commitFull pwe a m = ⟨a + m, a • pwe - (a + m) • pwe⟩ := by
  simp only [commitFull, CommitMsg.mk.injEq, true_and, add_smul]
  abel

/-- Dragonfly shared-secret group element computation (RFC 7664 §3.3):
`K = rand • (peer.element + peer.scalar • pwe)`. -/
def deriveSharedGroup (pwe : G) (ownRand : ZMod q) (peer : CommitMsg q G) : G :=
  ownRand • (peer.element + peer.scalar • pwe)

/-- **Exact Dragonfly cancellation identity (unconstrained):**
`deriveSharedGroup pwe rA (commitFull pwe rB mB) = (rA * rB) • pwe`. -/
@[simp, scoped grind =] theorem deriveSharedGroup_commitFull (pwe : G) (rA rB mB : ZMod q) :
    deriveSharedGroup pwe rA (commitFull pwe rB mB) = (rA * rB) • pwe := by
  simp only [deriveSharedGroup, commitFull, add_smul, mul_smul]
  congr 1
  abel

/-- **Exact Dragonfly cancellation identity (unit secrets):**
`deriveSharedGroup pwe secA.rand (commit pwe secB) = (secA.rand * secB.rand) • pwe`. -/
@[simp, scoped grind =] theorem deriveSharedGroup_commit (pwe : G) (secA secB : CommitSecrets q) :
    deriveSharedGroup pwe secA.rand (commit pwe secB) =
      ((secA.rand : ZMod q) * (secB.rand : ZMod q)) • pwe :=
  deriveSharedGroup_commitFull (q := q) pwe secA.rand secB.rand secB.mask

/-- **Exact Dragonfly cancellation identity (RFC 7664 §3.3 secrets):**
`deriveSharedGroup pwe secA.rand (commitRfc pwe secB) = (secA.rand * secB.rand) • pwe`. -/
@[simp] theorem deriveSharedGroup_commitRfc (pwe : G)
    (secA secB : RfcCommitSecrets q) :
    deriveSharedGroup pwe secA.rand (commitRfc pwe secB) = (secA.rand * secB.rand) • pwe :=
  deriveSharedGroup_commitFull (q := q) pwe secA.rand secB.rand secB.mask

/-- **Honest Dragonfly shared-secret commutativity (RFC 7664 §3.3):** both peers derive the exact
same group element `(rA * rB) • pwe`. -/
theorem deriveSharedGroup_comm (pwe : G) (secA secB : CommitSecrets q) :
    deriveSharedGroup pwe secA.rand (commit pwe secB) =
      deriveSharedGroup pwe secB.rand (commit pwe secA) := by
  simp only [deriveSharedGroup_commit, mul_comm]

/-- **Dragonfly Commit Malleability / Equivalent-Representation Invariance:** shifting any commit
`(scalar, element)` by `(scalar + δ, element - δ • pwe)` preserves `element + scalar • pwe` and
therefore produces the exact same derived shared secret `K` for every `ownRand`. -/
@[simp, scoped grind =] theorem commit_reblind_invariant (pwe : G) (ownRand δ : ZMod q)
    (peer : CommitMsg q G) :
    deriveSharedGroup pwe ownRand ⟨peer.scalar + δ, peer.element - δ • pwe⟩ =
      deriveSharedGroup pwe ownRand peer := by
  simp only [deriveSharedGroup, add_smul]
  congr 1
  abel

/-- Validated group-level Dragonfly commit processing (RFC 7664 §3.3): aborts with `none` on
reflection (`peer = commit pwe ownSec`), invalid peer scalar/element (`scalar = 0 ∨ element = 0`),
or neutral shared secret `K = 0`; otherwise returns `some K`. (Note: RFC 7664 §3.3 additionally
requires `1 < scalar < q`, excluding `scalar = 1` and unreduced values `≥ q`; this relaxed
unit-secret guard checks `scalar ≠ 0`, whereas `processCommitRfc` adds group-level
`1 < peer.scalar.val ∧ peer.scalar.val < q` validation matching `commit` / `commitRfc`, and
`processCommitWire` enforces the wire-level `1 < peer.scalar ∧ peer.scalar < q` check.) -/
def processCommitGroup [DecidableEq G] (pwe : G) (ownSec : CommitSecrets q)
    (peer : CommitMsg q G) : Option G :=
  if peer = commit pwe ownSec ∨ peer.scalar = 0 ∨ peer.element = 0 then
    none
  else
    let k := deriveSharedGroup pwe ownSec.rand peer
    if k = 0 then none else some k

/-- Validated wire-level Dragonfly commit processing (RFC 7664 §3.3): rejects raw wire scalars
failing `1 < peer.scalar < q` (including `0`, `1`, and unreduced values `≥ q`) and malformed
element encodings, then delegates to `processCommitGroup` and returns `F(K)`. -/
def processCommitWire [DecidableEq G] (p : DragonflyParams q G) (pwe : G)
    (ownSec : CommitSecrets q) (peer : WireCommitMsg) : Option (List Byte) :=
  if 1 < peer.scalar ∧ peer.scalar < q then
    match p.decode peer.elementBytes with
    | none => none
    | some elem =>
      (processCommitGroup pwe ownSec ⟨(peer.scalar : ZMod q), elem⟩).map p.encodeShared
  else
    none

/-- RFC 7664 §3.3 wire scalar lower-bound guard: raw scalars `≤ 1` (including `0` and `1`) abort. -/
@[simp] theorem processCommitWire_of_le_one [DecidableEq G] (p : DragonflyParams q G) (pwe : G)
    (ownSec : CommitSecrets q) {peer : WireCommitMsg} (hle : peer.scalar ≤ 1) :
    processCommitWire p pwe ownSec peer = none := by
  simp [processCommitWire, show ¬(1 < peer.scalar ∧ peer.scalar < q) by omega]

/-- RFC 7664 §3.3 wire scalar upper-bound guard: raw scalars `≥ q` abort without reduction. -/
@[simp] theorem processCommitWire_of_ge [DecidableEq G] (p : DragonflyParams q G) (pwe : G)
    (ownSec : CommitSecrets q) {peer : WireCommitMsg} (hge : q ≤ peer.scalar) :
    processCommitWire p pwe ownSec peer = none := by
  simp [processCommitWire, show ¬(1 < peer.scalar ∧ peer.scalar < q) by omega]

/-- RFC 7664 §3.3 reflection check: echoing a party's own commit back to it always aborts. -/
@[simp, scoped grind =] theorem processCommitGroup_reflection_none [DecidableEq G] (pwe : G)
    (ownSec : CommitSecrets q) :
    processCommitGroup pwe ownSec (commit pwe ownSec) = none := by
  simp [processCommitGroup]

/-- A peer commit with zero scalar always aborts. -/
@[simp, scoped grind =] theorem processCommitGroup_zero_scalar [DecidableEq G] (pwe : G)
    (ownSec : CommitSecrets q) (elem : G) :
    processCommitGroup pwe ownSec ⟨0, elem⟩ = none := by
  simp [processCommitGroup]

/-- A peer commit with identity element `0` always aborts. -/
@[simp, scoped grind =] theorem processCommitGroup_zero_element [DecidableEq G] (pwe : G)
    (ownSec : CommitSecrets q) (scalar : ZMod q) :
    processCommitGroup pwe ownSec ⟨scalar, 0⟩ = none := by
  simp [processCommitGroup]

/-- Honest group-level commit processing succeeds with `some ((rA * rB) • pwe)` whenever `pwe ≠ 0`,
the peer commit differs from the local commit, and `peer.scalar ≠ 0`. -/
theorem processCommitGroup_honest_eq_some [DecidableEq G] (pwe : G) (secA secB : CommitSecrets q)
    (hpwe : pwe ≠ 0) (hne : commit pwe secB ≠ commit pwe secA)
    (hsca : (commit pwe secB).scalar ≠ 0) :
    processCommitGroup pwe secA (commit pwe secB) =
      some (((secA.rand : ZMod q) * (secB.rand : ZMod q)) • pwe) := by
  have helem : (commit pwe secB).element ≠ 0 := by
    simp only [commit, commitFull, ne_eq, neg_eq_zero]
    intro h
    exact hpwe (by
      have h' : secB.mask • pwe = 0 := by simpa only [Units.smul_def]
      simpa only [inv_smul_smul, smul_zero] using congrArg (secB.mask⁻¹ • ·) h')
  have hk : ((secA.rand : ZMod q) * (secB.rand : ZMod q)) • pwe ≠ 0 := fun h => hpwe (by
    have h' : (secA.rand * secB.rand) • pwe = 0 := by simpa only [Units.smul_def, Units.val_mul]
    simpa only [inv_smul_smul, smul_zero] using congrArg ((secA.rand * secB.rand)⁻¹ • ·) h')
  simp [processCommitGroup, hne, hsca, helem, hk]

/-- Honest wire-level commit processing succeeds with `some (p.encodeShared ((rA * rB) • pwe))`
whenever `pwe ≠ 0`, the peer commit differs from the local commit, and `1 < peer.scalar.val`. -/
theorem processCommitWire_honest_eq_some [NeZero q] [DecidableEq G] (p : DragonflyParams q G)
    (pwe : G) (secA secB : CommitSecrets q) (hpwe : pwe ≠ 0)
    (hne : commit pwe secB ≠ commit pwe secA) (hsca : 1 < (commit pwe secB).scalar.val) :
    processCommitWire p pwe secA (commitWire p pwe secB) =
      some (p.encodeShared (((secA.rand : ZMod q) * (secB.rand : ZMod q)) • pwe)) := by
  have hlt : (commit pwe secB).scalar.val < q := ZMod.val_lt _
  have hsca0 : (commit pwe secB).scalar ≠ 0 := fun h => by
    rw [h, ZMod.val_zero] at hsca
    omega
  simp only [processCommitWire, commitWire, hsca, hlt, and_self, ↓reduceIte, p.decode_encode,
    ZMod.natCast_zmod_val]
  rw [show (⟨(commit pwe secB).scalar, (commit pwe secB).element⟩ : CommitMsg q G) =
      commit pwe secB from rfl,
    processCommitGroup_honest_eq_some pwe secA secB hpwe hne hsca0]
  rfl

/-- Honest wire-level commit processing for RFC 7664 §3.3 valid secrets (`commitRfc`) satisfies
the `1 < scalar < q` wire guard automatically without an external scalar-range hypothesis. -/
theorem processCommitWire_commitRfc_eq_some [Fact q.Prime] [DecidableEq G]
    (p : DragonflyParams q G) (pwe : G) (secA secB : RfcCommitSecrets q) (hpwe : pwe ≠ 0)
    (hne : commitRfc pwe secB ≠ commitRfc pwe secA) :
    processCommitWire p pwe secA.toCommitSecrets
        ⟨(commitRfc pwe secB).scalar.val, p.encode (commitRfc pwe secB).element⟩ =
      some (p.encodeShared ((secA.rand * secB.rand) • pwe)) :=
  processCommitWire_honest_eq_some p pwe secA.toCommitSecrets secB.toCommitSecrets hpwe hne
    secB.scalar_val_gt_one

/-- Validated group-level RFC 7664 §3.3 commit processing: enforces
`1 < peer.scalar.val ∧ peer.scalar.val < q` (excluding `0` and `1` in `ZMod q` and rejecting all
commits at degenerate `q = 0`, matching `processCommitWire` on canonical scalars for every `q : ℕ`)
and delegates to `processCommitGroup` (rejecting reflection, identity elements `0`, and neutral
shared secrets `K = 0`). -/
def processCommitRfc [DecidableEq G] (pwe : G) (ownSec : CommitSecrets q)
    (peer : CommitMsg q G) : Option G :=
  if 1 < peer.scalar.val ∧ peer.scalar.val < q then processCommitGroup pwe ownSec peer else none

/-- RFC 7664 §3.3 reflection check on `processCommitRfc`: echoing a party's own commit aborts. -/
@[simp] theorem processCommitRfc_reflection_none [DecidableEq G]
    (pwe : G) (ownSec : CommitSecrets q) :
    processCommitRfc pwe ownSec (commit pwe ownSec) = none := by
  simp [processCommitRfc]

/-- A peer commit with zero scalar always aborts under `processCommitRfc`. -/
@[simp] theorem processCommitRfc_zero_scalar [DecidableEq G]
    (pwe : G) (ownSec : CommitSecrets q) (elem : G) :
    processCommitRfc pwe ownSec ⟨0, elem⟩ = none := by
  simp [processCommitRfc]

/-- A peer commit with unit scalar `1` always aborts under `processCommitRfc` (RFC 7664 §3.3
`1 < scalar < q`). -/
@[simp] theorem processCommitRfc_one_scalar [DecidableEq G]
    (pwe : G) (ownSec : CommitSecrets q) (elem : G) :
    processCommitRfc pwe ownSec ⟨1, elem⟩ = none := by
  have hle : (1 : ZMod q).val ≤ 1 := (ZMod.val_one_eq_one_mod q).trans_le (Nat.mod_le 1 q)
  simp [processCommitRfc, show ¬(1 < (1 : ZMod q).val) by omega]

/-- A peer commit with identity element `0` always aborts under `processCommitRfc`. -/
@[simp] theorem processCommitRfc_zero_element [DecidableEq G]
    (pwe : G) (ownSec : CommitSecrets q) (scalar : ZMod q) :
    processCommitRfc pwe ownSec ⟨scalar, 0⟩ = none := by
  simp [processCommitRfc]

/-- Exact characterization of `processCommitRfc = some k`: the peer commit satisfies
`1 < peer.scalar.val` and `peer.scalar.val < q`, is non-reflected and non-identity, and yields a
nonzero shared group element `k = deriveSharedGroup pwe ownSec.rand peer`. -/
theorem processCommitRfc_eq_some_iff [DecidableEq G] (pwe : G)
    (ownSec : CommitSecrets q) (peer : CommitMsg q G) (k : G) :
    processCommitRfc pwe ownSec peer = some k ↔
      1 < peer.scalar.val ∧ peer.scalar.val < q ∧
        peer ≠ commit pwe ownSec ∧ peer.element ≠ 0 ∧
        deriveSharedGroup pwe ownSec.rand peer = k ∧ k ≠ 0 := by
  unfold processCommitRfc
  by_cases hrange : 1 < peer.scalar.val ∧ peer.scalar.val < q
  · rw [ite_eq_left hrange]
    have hs0 : peer.scalar ≠ 0 := fun hs => by
      rw [hs, ZMod.val_zero] at hrange
      omega
    unfold processCommitGroup
    by_cases href : peer = commit pwe ownSec ∨ peer.scalar = 0 ∨ peer.element = 0
    · rw [ite_eq_left href]
      rcases href with h | h | h
      · simp [h]
      · exact absurd h hs0
      · simp [h]
    · rw [ite_eq_right href]
      push Not at href
      rcases href with ⟨hne, _, helem⟩
      by_cases hk0 : deriveSharedGroup pwe ownSec.rand peer = 0
      · simp only [hk0, ↓reduceIte, reduceCtorEq, false_iff]
        rintro ⟨_, _, _, _, rfl, hne0⟩
        exact hne0 rfl
      · simp only [hk0, ↓reduceIte, Option.some.injEq, hrange.1, hrange.2, hne, helem, ne_eq,
          not_false_eq_true, true_and]
        exact ⟨fun h => ⟨h, h ▸ hk0⟩, fun h => h.1⟩
  · rw [ite_eq_right hrange]
    exact ⟨by simp, fun ⟨h1, hlt, _⟩ => absurd ⟨h1, hlt⟩ hrange⟩

/-- Every commit accepted by `processCommitRfc` is also accepted by `processCommitWire` on its
canonical wire encoding (for every `q : ℕ`, since `peer.scalar.val < q` excludes `q = 0`). -/
theorem processCommitWire_of_processCommitRfc_eq_some [DecidableEq G]
    (p : DragonflyParams q G) (pwe : G) (ownSec : CommitSecrets q)
    {peer : CommitMsg q G} {k : G}
    (h : processCommitRfc pwe ownSec peer = some k) :
    processCommitWire p pwe ownSec ⟨peer.scalar.val, p.encode peer.element⟩ =
      some (p.encodeShared k) := by
  unfold processCommitRfc at h
  split_ifs at h with hrange
  have : NeZero q := ⟨by omega⟩
  simp only [processCommitWire, hrange, p.decode_encode, ZMod.natCast_zmod_val]
  rw [show (⟨peer.scalar, peer.element⟩ : CommitMsg q G) = peer from rfl, h]
  rfl

/-- Honest `processCommitRfc` acceptance for distinct RFC 7664 §3.3 secret pairs over any nonzero
`pwe ≠ 0`. -/
theorem processCommitRfc_commitRfc_eq_some [Fact q.Prime] [DecidableEq G]
    (pwe : G) (secA secB : RfcCommitSecrets q) (hpwe : pwe ≠ 0) (hne : secB ≠ secA) :
    processCommitRfc pwe secA.toCommitSecrets (commitRfc pwe secB) =
      some ((secA.rand * secB.rand) • pwe) := by
  have h1 : 1 < (commitRfc pwe secB).scalar.val := secB.scalar_val_gt_one
  have hlt : (commitRfc pwe secB).scalar.val < q := ZMod.val_lt _
  have hsca0 : (commit pwe secB.toCommitSecrets).scalar ≠ 0 := fun h => by
    change (commitRfc pwe secB).scalar = 0 at h
    rw [h, ZMod.val_zero] at h1
    omega
  have hmsgNe : commit pwe secB.toCommitSecrets ≠ commit pwe secA.toCommitSecrets :=
    fun h => hne (commitRfc_injective hpwe h)
  rw [processCommitRfc, ite_eq_left ⟨h1, hlt⟩, commitRfc_eq_commit]
  exact processCommitGroup_honest_eq_some pwe secA.toCommitSecrets secB.toCommitSecrets
    hpwe hmsgNe hsca0

end CommitAlgebra

/-! ### Unconditional Dragonfly Commit Uniformity and Password Hiding -/

section CommitDistributions

variable (q : ℕ) {G : Type*} [AddCommGroup G] [Module (ZMod q) G]

/-- Single-message commit distribution over uniform full scalars `(rand, mask) ← U(ZMod q)²`. -/
noncomputable def commitFullLaw [NeZero q] (pwe : G) : PMF (CommitMsg q G) :=
  (PMF.uniformOfFintype (ZMod q)).bind fun r =>
    (PMF.uniformOfFintype (ZMod q)).map fun m => commitFull pwe r m

/-- Passive two-message commit transcript distribution over independent uniform full scalars. -/
noncomputable def passiveCommitFullLaw [NeZero q] (pwe : G) :
    PMF (CommitMsg q G × CommitMsg q G) :=
  (commitFullLaw q pwe).bind fun msgA => (commitFullLaw q pwe).map fun msgB => (msgA, msgB)

/-- Single-message commit distribution over uniform relaxed unit scalars
`(rand, mask) ← U((ZMod q)ˣ)²`. This relaxed `(ZMod q)ˣ` model omits the RFC 7664 §3.3 exclusions
`rand ≠ 1`, `mask ≠ 1`, and `rand + mask ∉ {0, 1}` (see `commitRfcLaw` for exact RFC 7664 §3.3
sampling). -/
noncomputable def commitUnitLaw [NeZero q] (pwe : G) : PMF (CommitMsg q G) :=
  (PMF.uniformOfFintype (ZMod q)ˣ).bind fun r =>
    (PMF.uniformOfFintype (ZMod q)ˣ).map fun m => commit pwe ⟨r, m⟩

/-- Passive two-message commit transcript distribution over independent relaxed unit scalars
`(ZMod q)ˣ × (ZMod q)ˣ` (see `passiveCommitRfcLaw` for exact RFC 7664 §3.3 sampling). -/
noncomputable def passiveCommitUnitLaw [NeZero q] (pwe : G) :
    PMF (CommitMsg q G × CommitMsg q G) :=
  (commitUnitLaw q pwe).bind fun msgA => (commitUnitLaw q pwe).map fun msgB => (msgA, msgB)

/-- Finite set of all RFC 7664 §3.3 valid secret pairs `(rand, mask) ∈ (ZMod q)²` satisfying
`rand, mask, rand + mask ∉ {0, 1}`. -/
def rfcCommitSecretSet [NeZero q] : Finset (ZMod q × ZMod q) :=
  Finset.univ.filter fun p => IsRfcCommitSecrets p.1 p.2

/-- For every `5 ≤ q`, `(2, 2)` is an RFC 7664 §3.3 valid secret pair, so `rfcCommitSecretSet q` is
nonempty. -/
theorem rfcCommitSecretSet_nonempty [NeZero q] (hq : 5 ≤ q) :
    (rfcCommitSecretSet q).Nonempty := by
  refine ⟨((2 : ZMod q), (2 : ZMod q)), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
  have h2 : (2 : ZMod q).val = 2 := by
    simpa only [Nat.cast_ofNat] using ZMod.val_natCast_of_lt (a := 2) (n := q) (by omega)
  have h4 : ((2 : ZMod q) + 2).val = 4 := by
    rw [show (2 : ZMod q) + 2 = ((4 : ℕ) : ZMod q) by norm_num]
    exact ZMod.val_natCast_of_lt (by omega)
  have h1 : (1 : ZMod q).val = 1 := by
    simpa only [Nat.cast_one] using ZMod.val_natCast_of_lt (a := 1) (n := q) (by omega)
  have hne : ∀ a b : ZMod q, a.val ≠ b.val → a ≠ b := fun a b h hab => h (congrArg ZMod.val hab)
  exact ⟨hne _ _ (by rw [h2, ZMod.val_zero]; omega), hne _ _ (by rw [h2, h1]; omega),
    hne _ _ (by rw [h2, ZMod.val_zero]; omega), hne _ _ (by rw [h2, h1]; omega),
    hne _ _ (by rw [h4, ZMod.val_zero]; omega), hne _ _ (by rw [h4, h1]; omega)⟩

/-- For every `5 ≤ q`, `RfcCommitSecrets q` is nonempty. -/
theorem RfcCommitSecrets.nonempty (hq : 5 ≤ q) :
    Nonempty (RfcCommitSecrets q) := by
  have : NeZero q := ⟨by omega⟩
  obtain ⟨⟨r, m⟩, hmem⟩ := rfcCommitSecretSet_nonempty q hq
  exact ⟨⟨r, m, (Finset.mem_filter.mp hmem).2⟩⟩

/-- For prime group order `q`, RFC 7664 §3.3 valid commit secrets exist if and only if `5 ≤ q`
(`q = 2` and `q = 3` admit no `(rand, mask)` with `rand, mask, rand + mask ∉ {0, 1}`). -/
theorem nonempty_rfcCommitSecrets_iff [Fact q.Prime] :
    Nonempty (RfcCommitSecrets q) ↔ 5 ≤ q := by
  refine ⟨fun ⟨sec⟩ => ?_, fun hq => RfcCommitSecrets.nonempty q hq⟩
  have hprime : q.Prime := Fact.out
  by_contra hlt
  have hq23 : q = 2 ∨ q = 3 := by
    have h2 := hprime.two_le
    have hne4 : q ≠ 4 := fun h => by subst h; exact absurd hprime (by decide)
    omega
  rcases hq23 with rfl | rfl
  · have hmem : (sec.rand, sec.mask) ∈ rfcCommitSecretSet 2 :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, sec.valid⟩
    have hemp : rfcCommitSecretSet 2 = ∅ := by decide
    exact Finset.notMem_empty _ (hemp ▸ hmem)
  · have hmem : (sec.rand, sec.mask) ∈ rfcCommitSecretSet 3 :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, sec.valid⟩
    have hemp : rfcCommitSecretSet 3 = ∅ := by decide
    exact Finset.notMem_empty _ (hemp ▸ hmem)

/-- For every `5 ≤ q`, `RfcCommitSecrets q` contains at least two distinct valid secret pairs
(witnessed by `(2, 2)` and `(q - 1, q - 1)`), ensuring non-reflected honest commit pairs always
exist. -/
theorem two_le_card_rfcCommitSecrets [NeZero q] (hq : 5 ≤ q) :
    2 ≤ Fintype.card (RfcCommitSecrets q) := by
  have h1val : (1 : ZMod q).val = 1 := by
    simpa only [Nat.cast_one] using ZMod.val_natCast_of_lt (a := 1) (n := q) (by omega)
  have hok : ∀ x : ZMod q, 1 < x.val → x ≠ 0 ∧ x ≠ 1 := fun x hx =>
    ⟨fun h => Nat.ne_of_gt (Nat.zero_lt_one.trans hx)
        (by simpa only [ZMod.val_zero] using congrArg ZMod.val h),
     fun h => Nat.ne_of_gt hx (by simpa only [h1val] using congrArg ZMod.val h)⟩
  have h2val : (2 : ZMod q).val = 2 := by
    simpa only [Nat.cast_ofNat] using ZMod.val_natCast_of_lt (a := 2) (n := q) (by omega)
  have h2gt : 1 < (2 : ZMod q).val := by omega
  have h4gt : 1 < ((2 : ZMod q) + 2).val := by
    have h4val : ((2 : ZMod q) + 2).val = 4 := by
      rw [show (2 : ZMod q) + 2 = ((4 : ℕ) : ZMod q) by norm_num]
      exact ZMod.val_natCast_of_lt (by omega)
    omega
  let c : ZMod q := ((q - 1 : ℕ) : ZMod q)
  have hcval : c.val = q - 1 := ZMod.val_natCast_of_lt (by omega)
  have hcgt : 1 < c.val := by omega
  have hccgt : 1 < (c + c).val := by
    have hsum : (q - 1) + (q - 1) = q + (q - 2) := by omega
    have heq : c + c = ((q - 2 : ℕ) : ZMod q) := by
      dsimp only [c]
      rw [← Nat.cast_add, hsum, Nat.cast_add, ZMod.natCast_self, zero_add]
    have hccval : (c + c).val = q - 2 := by
      rw [heq]
      exact ZMod.val_natCast_of_lt (by omega)
    omega
  let s₁ : RfcCommitSecrets q :=
    ⟨2, 2, (hok 2 h2gt).1, (hok 2 h2gt).2, (hok 2 h2gt).1, (hok 2 h2gt).2,
      (hok _ h4gt).1, (hok _ h4gt).2⟩
  let s₂ : RfcCommitSecrets q :=
    ⟨c, c, (hok c hcgt).1, (hok c hcgt).2, (hok c hcgt).1, (hok c hcgt).2,
      (hok _ hccgt).1, (hok _ hccgt).2⟩
  have hsne : s₁ ≠ s₂ := fun h => by
    have heq := congrArg (fun s => s.rand.val) h
    dsimp only [s₁, s₂] at heq
    omega
  simpa only [Finset.card_pair hsne] using Finset.card_le_univ ({s₁, s₂} : Finset _)

/-- Single-message Dragonfly commit distribution under exact RFC 7664 §3.3 secret sampling: uniform
over `(rand, mask) ∈ rfcCommitSecretSet q` (`1 < rand < q`, `1 < mask < q`,
`1 < (rand + mask) mod q < q`), nonempty for `5 ≤ q`. -/
noncomputable def commitRfcLaw [NeZero q] (hq : 5 ≤ q) (pwe : G) : PMF (CommitMsg q G) :=
  (PMF.uniformOfFinset (rfcCommitSecretSet q) (rfcCommitSecretSet_nonempty q hq)).map fun p =>
    commitFull pwe p.1 p.2

/-- Mapping uniform `RfcCommitSecrets q` through `commitRfc pwe` yields `commitRfcLaw q hq pwe`. -/
theorem uniformOfFintype_rfcCommitSecrets_map [NeZero q] (hq : 5 ≤ q) (pwe : G) :
    (@PMF.uniformOfFintype (RfcCommitSecrets q) _ (RfcCommitSecrets.nonempty q hq)).map
        (commitRfc pwe) =
      commitRfcLaw q hq pwe := by
  have := RfcCommitSecrets.nonempty q hq
  have : Nonempty ↥(rfcCommitSecretSet q) := (rfcCommitSecretSet_nonempty q hq).to_subtype
  let e : RfcCommitSecrets q ≃ ↥(rfcCommitSecretSet q) :=
    RfcCommitSecrets.equivSubtype.trans
      (Equiv.subtypeEquivRight fun p => by simp [rfcCommitSecretSet])
  rw [commitRfcLaw,
    ← Cslib.Probability.PMF.uniformOfFintype_finset_map_val (rfcCommitSecretSet q)]
  relabel_uniform e

/-- Passive two-message Dragonfly commit transcript distribution under independent exact
RFC 7664 §3.3 secret sampling (`5 ≤ q`). -/
noncomputable def passiveCommitRfcLaw [NeZero q] (hq : 5 ≤ q) (pwe : G) :
    PMF (CommitMsg q G × CommitMsg q G) :=
  (commitRfcLaw q hq pwe).bind fun msgA => (commitRfcLaw q hq pwe).map fun msgB => (msgA, msgB)

/-- The passive commit transcript law is invariant under swapping the two peers' commits. -/
theorem passiveCommitFullLaw_swap [NeZero q] (pwe : G) :
    (passiveCommitFullLaw q pwe).map Prod.swap = passiveCommitFullLaw q pwe := by
  simp only [passiveCommitFullLaw, PMF.map_bind, PMF.map_comp, Function.comp_def, Prod.swap_prod_mk]
  simp only [PMF.map, Function.comp_def]
  pmf_swap

/-- Bijection `(rand, mask) ↦ commitFull pwe rand mask` from `ZMod q × ZMod q` to `CommitMsg q G`
in any prime-order group `G` (`Fintype.card G = q`, `pwe ≠ 0`). -/
private noncomputable def commitFullEquiv [Fact q.Prime] [Fintype G]
    (hcard : Fintype.card G = q) {pwe : G} (hpwe : pwe ≠ 0) :
    (ZMod q × ZMod q) ≃ CommitMsg q G :=
  let eG : ZMod q ≃ G :=
    (Equiv.neg (ZMod q)).trans
      (Equiv.ofBijective _ (ZMod.smul_left_bijective_of_card_eq hcard hpwe))
  { toFun := fun ⟨r, m⟩ => commitFull pwe r m
    invFun := fun msg => (msg.scalar - eG.symm msg.element, eG.symm msg.element)
    left_inv := fun ⟨r, m⟩ => by
      have he : eG.symm (-(m • pwe)) = m := by
        apply eG.injective
        simp [eG]
      simp [commitFull, he]
    right_inv := fun msg => by
      have he : -((eG.symm msg.element) • pwe) = msg.element := by
        have h := eG.apply_symm_apply msg.element
        simpa only [eG, Equiv.trans_apply, Equiv.neg_apply, Equiv.ofBijective_apply,
          neg_smul] using h
      simp [commitFull, he] }

/-- **Exact Dragonfly Commit Uniformity:** in a prime-order group `G` (`Fintype.card G = q`),
for every nonzero `pwe ≠ 0`, `commitFullLaw q pwe` is identically
`PMF.uniformOfFintype (CommitMsg q G)` — completely independent of `pwe` (and hence of the
password and MAC addresses). -/
theorem commitFullLaw_uniform [Fact q.Prime] [Fintype G]
    (hcard : Fintype.card G = q) {pwe : G} (hpwe : pwe ≠ 0) :
    commitFullLaw q pwe = PMF.uniformOfFintype (CommitMsg q G) := by
  have hprod : commitFullLaw q pwe =
      (PMF.uniformOfFintype (ZMod q × ZMod q)).map (commitFullEquiv q hcard hpwe) := by
    rw [← PMF.uniformOfFintype_prod]
    simp only [commitFullLaw, commitFullEquiv, Equiv.coe_fn_mk, PMF.map_bind, PMF.map_comp,
      Function.comp_def]
  rw [hprod]
  relabel_uniform (commitFullEquiv q hcard hpwe) with p

/-- **Unconditional Single-Commit Password Hiding:** any two nonzero PWEs induce the exact same
single-commit distribution. -/
theorem commitFullLaw_eq_of_ne_zero [Fact q.Prime] [Fintype G]
    (hcard : Fintype.card G = q) {pwe₁ pwe₂ : G} (h₁ : pwe₁ ≠ 0) (h₂ : pwe₂ ≠ 0) :
    commitFullLaw q pwe₁ = commitFullLaw q pwe₂ := by
  rw [commitFullLaw_uniform q hcard h₁, commitFullLaw_uniform q hcard h₂]

/-- **Unconditional Two-Message Passive Commit Password Hiding:** any two nonzero PWEs induce the
exact same two-message passive commit transcript distribution. -/
theorem passiveCommitFullLaw_eq_of_ne_zero [Fact q.Prime] [Fintype G]
    (hcard : Fintype.card G = q) {pwe₁ pwe₂ : G} (h₁ : pwe₁ ≠ 0) (h₂ : pwe₂ ≠ 0) :
    passiveCommitFullLaw q pwe₁ = passiveCommitFullLaw q pwe₂ := by
  simp only [passiveCommitFullLaw, commitFullLaw_eq_of_ne_zero q hcard h₁ h₂]

/-- **Unit-to-Full Single-Commit Distance (`≤ 2 / q`):** sampling `(rand, mask)` uniformly from
`(ZMod q)ˣ × (ZMod q)ˣ` is within statistical distance `2 / q` of `commitFullLaw q pwe`. -/
theorem closeTo_commitUnitLaw_commitFullLaw [Fact q.Prime] (pwe : G) :
    CloseTo (commitUnitLaw q pwe) (commitFullLaw q pwe) (2 * (q : ℝ≥0∞)⁻¹) := by
  have h1 : commitUnitLaw q pwe =
      ((PMF.uniformOfFintype (ZMod q)ˣ).map Units.val).bind fun r =>
        ((PMF.uniformOfFintype (ZMod q)ˣ).map Units.val).map fun m => commitFull pwe r m := by
    simp only [commitUnitLaw, commit, PMF.bind_map, PMF.map_comp, Function.comp_def]
  rw [h1, commitFullLaw]
  have hu := (closeTo_uniformOfFintype_zmod_units q).symm
  have hstep := CloseTo.bind hu (fun r _ => hu.map (commitFull pwe r))
  simpa only [two_mul] using hstep

/-- **Unit-to-Full Passive Commit Pair Distance (`≤ 4 / q`):** a two-message passive unit-sampled
Dragonfly commit transcript is within statistical distance `4 / q` of `passiveCommitFullLaw q pwe`.
-/
theorem closeTo_passiveCommitUnitLaw_passiveCommitFullLaw [Fact q.Prime] (pwe : G) :
    CloseTo (passiveCommitUnitLaw q pwe) (passiveCommitFullLaw q pwe) (4 * (q : ℝ≥0∞)⁻¹) := by
  have hstep := CloseTo.bind (closeTo_commitUnitLaw_commitFullLaw q pwe)
    (fun msgA _ => (closeTo_commitUnitLaw_commitFullLaw q pwe).map (msgA, ·))
  have h4 : (2 : ℝ≥0∞) * (q : ℝ≥0∞)⁻¹ + 2 * (q : ℝ≥0∞)⁻¹ = 4 * (q : ℝ≥0∞)⁻¹ := by
    rw [← add_mul]
    norm_num
  simpa only [passiveCommitUnitLaw, passiveCommitFullLaw, h4] using hstep

/-- **Statistical Password Hiding of Relaxed Unit-Sampled Passive Dragonfly Commits (`≤ 8 / q`):**
for any two nonzero PWEs in a prime-order group `G`, the two-message passive relaxed `(ZMod q)ˣ`
commit distributions are within statistical distance `8 / q`. -/
theorem closeTo_passiveCommitUnitLaw_of_ne_zero [Fact q.Prime] [Fintype G]
    (hcard : Fintype.card G = q) {pwe₁ pwe₂ : G} (h₁ : pwe₁ ≠ 0) (h₂ : pwe₂ ≠ 0) :
    CloseTo (passiveCommitUnitLaw q pwe₁) (passiveCommitUnitLaw q pwe₂) (8 * (q : ℝ≥0∞)⁻¹) := by
  have hc1 := closeTo_passiveCommitUnitLaw_passiveCommitFullLaw q pwe₁
  have hc2 := (closeTo_passiveCommitUnitLaw_passiveCommitFullLaw q pwe₂).symm
  rw [passiveCommitFullLaw_eq_of_ne_zero q hcard h₁ h₂] at hc1
  have h8 : (4 : ℝ≥0∞) * (q : ℝ≥0∞)⁻¹ + 4 * (q : ℝ≥0∞)⁻¹ = 8 * (q : ℝ≥0∞)⁻¹ := by
    rw [← add_mul]
    norm_num
  simpa only [h8] using hc1.trans hc2

/-- At most `6 * q` pairs in `ZMod q × ZMod q` fail the RFC 7664 §3.3 secret validity predicate
`IsRfcCommitSecrets` (the union of the six lines `r = 0`, `r = 1`, `m = 0`, `m = 1`, `r + m = 0`,
and `r + m = 1`). -/
theorem card_compl_rfcCommitSecretSet_le [NeZero q] :
    (Finset.univ \ rfcCommitSecretSet q).card ≤ 6 * q := by
  let s1 : Finset (ZMod q × ZMod q) := Finset.univ.image fun m => ((0 : ZMod q), m)
  let s2 : Finset (ZMod q × ZMod q) := Finset.univ.image fun m => ((1 : ZMod q), m)
  let s3 : Finset (ZMod q × ZMod q) := Finset.univ.image fun r => (r, (0 : ZMod q))
  let s4 : Finset (ZMod q × ZMod q) := Finset.univ.image fun r => (r, (1 : ZMod q))
  let s5 : Finset (ZMod q × ZMod q) := Finset.univ.image fun r => (r, -r)
  let s6 : Finset (ZMod q × ZMod q) := Finset.univ.image fun r => (r, 1 - r)
  have hsub : Finset.univ \ rfcCommitSecretSet q ⊆ s1 ∪ s2 ∪ s3 ∪ s4 ∪ s5 ∪ s6 := by
    intro ⟨r, m⟩ hmem
    rw [Finset.mem_sdiff, rfcCommitSecretSet, Finset.mem_filter] at hmem
    have hnot : ¬ IsRfcCommitSecrets r m := fun hr => hmem.2 ⟨Finset.mem_univ _, hr⟩
    simp only [IsRfcCommitSecrets, not_and, not_not] at hnot
    by_cases h1 : r = 0
    · subst h1; simp [s1]
    by_cases h2 : r = 1
    · subst h2; simp [s2]
    by_cases h3 : m = 0
    · subst h3; simp [s3]
    by_cases h4 : m = 1
    · subst h4; simp [s4]
    by_cases h5 : r + m = 0
    · have hm : m = -r := eq_neg_of_add_eq_zero_right h5
      subst hm; simp [s5]
    · have hm : m = 1 - r := eq_sub_of_add_eq' (hnot h1 h2 h3 h4 h5)
      subst hm; simp [s6]
  have hc (f : ZMod q → ZMod q × ZMod q) : (Finset.univ.image f).card ≤ q := by
    simpa only [Finset.card_univ, ZMod.card] using Finset.card_image_le (s := Finset.univ) (f := f)
  calc (Finset.univ \ rfcCommitSecretSet q).card
      ≤ (s1 ∪ s2 ∪ s3 ∪ s4 ∪ s5 ∪ s6).card := Finset.card_le_card hsub
    _ ≤ s1.card + s2.card + s3.card + s4.card + s5.card + s6.card := by
        linarith [Finset.card_union_le (s1 ∪ s2 ∪ s3 ∪ s4 ∪ s5) s6,
          Finset.card_union_le (s1 ∪ s2 ∪ s3 ∪ s4) s5, Finset.card_union_le (s1 ∪ s2 ∪ s3) s4,
          Finset.card_union_le (s1 ∪ s2) s3, Finset.card_union_le s1 s2]
    _ ≤ 6 * q := by
        linarith [hc (fun m => ((0 : ZMod q), m)), hc (fun m => ((1 : ZMod q), m)),
          hc (fun r => (r, (0 : ZMod q))), hc (fun r => (r, (1 : ZMod q))),
          hc (fun r => (r, -r)), hc (fun r => (r, 1 - r))]

/-- **RFC 7664 §3.3-to-Full Single-Commit Distance (`≤ 6 / q`):** sampling `(rand, mask)` uniformly
from RFC 7664 §3.3 valid secrets (`rand, mask, rand + mask ∉ {0, 1}`, for `5 ≤ q`) is within
statistical distance `6 / q` of `commitFullLaw q pwe`. -/
theorem closeTo_commitRfcLaw_commitFullLaw [NeZero q] (hq : 5 ≤ q) (pwe : G) :
    CloseTo (commitRfcLaw q hq pwe) (commitFullLaw q pwe) (((6 : ℝ≥0) / (q : ℝ≥0) : ℝ≥0)) := by
  let S := rfcCommitSecretSet q
  have hS : S.Nonempty := rfcCommitSecretSet_nonempty q hq
  let μ := PMF.uniformOfFintype (ZMod q × ZMod q)
  let ν := PMF.uniformOfFinset S hS
  have hfull : commitFullLaw q pwe = μ.map fun p => commitFull pwe p.1 p.2 := by
    rw [show μ = (PMF.uniformOfFintype (ZMod q)).bind fun r =>
        (PMF.uniformOfFintype (ZMod q)).map (r, ·) from (PMF.uniformOfFintype_prod ..).symm]
    simp only [commitFullLaw, PMF.map_bind, PMF.map_comp, Function.comp_def]
  have hclose : CloseTo μ ν (μ.toOuterMeasure {p | p ∉ S}) :=
    CloseTo.of_le_off_event {p | p ∉ S} fun p hp => by
      have hpS : p ∈ S := by simpa only [Set.mem_ofPred_eq, not_not] using hp
      simp only [μ, ν, PMF.uniformOfFintype_apply, PMF.uniformOfFinset_apply, hpS, ↓reduceIte]
      exact ENNReal.inv_le_inv.mpr (by exact_mod_cast Finset.card_le_univ S)
  have hbad : μ.toOuterMeasure {p | p ∉ S} ≤ (((6 : ℝ≥0) / (q : ℝ≥0) : ℝ≥0) : ℝ≥0∞) := by
    have hfilt : (Finset.univ.filter fun x : ZMod q × ZMod q => x ∈ {p | p ∉ S}) =
        Finset.univ \ S := by
      ext p; simp
    rw [Probability.PMF.toOuterMeasure_uniformOfFintype, hfilt, Fintype.card_prod, ZMod.card,
      ENNReal.coe_div (Nat.cast_ne_zero.mpr (NeZero.ne q)), ENNReal.coe_ofNat, ENNReal.coe_natCast,
      div_eq_mul_inv, Nat.cast_mul,
      ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr (NeZero.ne q)))
        (Or.inl (ENNReal.natCast_ne_top q))]
    calc ((Finset.univ \ S).card : ℝ≥0∞) * ((q : ℝ≥0∞)⁻¹ * (q : ℝ≥0∞)⁻¹)
        ≤ ((6 * q : ℕ) : ℝ≥0∞) * ((q : ℝ≥0∞)⁻¹ * (q : ℝ≥0∞)⁻¹) :=
          mul_le_mul_of_nonneg_right
            (by exact_mod_cast card_compl_rfcCommitSecretSet_le q) zero_le
      _ = 6 * ((q : ℝ≥0∞) * (q : ℝ≥0∞)⁻¹) * (q : ℝ≥0∞)⁻¹ := by push_cast; ring
      _ = 6 * (q : ℝ≥0∞)⁻¹ := by
          rw [ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (NeZero.ne q))
            (ENNReal.natCast_ne_top q), mul_one]
  rw [hfull]
  exact (hclose.mono hbad).symm.map fun p => commitFull pwe p.1 p.2

/-- **RFC 7664 §3.3-to-Full Passive Commit Pair Distance (`≤ 12 / q`):** a two-message passive
RFC 7664 §3.3 commit transcript (`5 ≤ q`) is within statistical distance `12 / q` of
`passiveCommitFullLaw q pwe`. -/
theorem closeTo_passiveCommitRfcLaw_passiveCommitFullLaw [NeZero q] (hq : 5 ≤ q) (pwe : G) :
    CloseTo (passiveCommitRfcLaw q hq pwe) (passiveCommitFullLaw q pwe)
      (((12 : ℝ≥0) / (q : ℝ≥0) : ℝ≥0)) := by
  have hstep := CloseTo.bind (closeTo_commitRfcLaw_commitFullLaw q hq pwe)
    (fun msgA _ => (closeTo_commitRfcLaw_commitFullLaw q hq pwe).map (msgA, ·))
  rw [← ENNReal.coe_add, ← add_div, show (6 : ℝ≥0) + 6 = 12 by norm_num] at hstep
  exact hstep

/-- **Statistical Password Hiding of Exact RFC 7664 §3.3 Passive Dragonfly Commits (`≤ 24 / q`):**
for any two nonzero PWEs in a prime-order group `G` (`5 ≤ q`), the two-message passive
RFC 7664 §3.3 commit distributions are within statistical distance `24 / q`. -/
theorem closeTo_passiveCommitRfcLaw_of_ne_zero [Fact q.Prime] [Fintype G]
    (hq : 5 ≤ q) (hcard : Fintype.card G = q) {pwe₁ pwe₂ : G} (h₁ : pwe₁ ≠ 0) (h₂ : pwe₂ ≠ 0) :
    CloseTo (passiveCommitRfcLaw q hq pwe₁) (passiveCommitRfcLaw q hq pwe₂)
      (((24 : ℝ≥0) / (q : ℝ≥0) : ℝ≥0)) := by
  have hc1 := closeTo_passiveCommitRfcLaw_passiveCommitFullLaw q hq pwe₁
  rw [passiveCommitFullLaw_eq_of_ne_zero q hcard h₁ h₂] at hc1
  have htr := hc1.trans (closeTo_passiveCommitRfcLaw_passiveCommitFullLaw q hq pwe₂).symm
  rw [← ENNReal.coe_add, ← add_div, show (12 : ℝ≥0) + 12 = 24 by norm_num] at htr
  exact htr

end CommitDistributions

section Witnesses

private instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private def testParamsZ5 : DragonflyParams 5 (ZMod 5) where
  encode x := [⟨x.val, by have := x.val_lt; omega⟩]
  encodeShared x := [⟨x.val, by have := x.val_lt; omega⟩]
  decode
    | [b] => if b.val < 5 then some (b.val : ZMod 5) else none
    | _ => none
  decode_encode x := by simp [x.val_lt]
  hashPWE _ _ := 1
  hashToPT _ _ _ := 1
  deriveMacScalar _ := 1

/-- Positive and negative wire-level validation witnesses at `q = 5`: honest RFC 7664 §3.3 secrets
`(2, 2)` vs `(3, 4)` succeed via `commitRfc`, while peer scalars `0`, `1`, `5` (`= q`), and `7`
(`7 % 5 = 2`, which would pass `processCommitGroup` if reduced mod `5`) are rejected. -/
private example :
    let secA : RfcCommitSecrets 5 := ⟨2, 2, by decide⟩
    let secB : RfcCommitSecrets 5 := ⟨3, 4, by decide⟩
    let msgB := commitRfc (1 : ZMod 5) secB
    deriveSharedGroup (1 : ZMod 5) secA.rand msgB = (1 : ZMod 5) ∧
    processCommitWire testParamsZ5 (1 : ZMod 5) secA.toCommitSecrets
        ⟨msgB.scalar.val, testParamsZ5.encode msgB.element⟩ =
      some (testParamsZ5.encodeShared (1 : ZMod 5)) ∧
    processCommitWire testParamsZ5 (1 : ZMod 5) secA.toCommitSecrets
        ⟨0, testParamsZ5.encode (1 : ZMod 5)⟩ = none ∧
    processCommitWire testParamsZ5 (1 : ZMod 5) secA.toCommitSecrets
        ⟨1, testParamsZ5.encode (1 : ZMod 5)⟩ = none ∧
    processCommitWire testParamsZ5 (1 : ZMod 5) secA.toCommitSecrets
        ⟨5, testParamsZ5.encode (1 : ZMod 5)⟩ = none ∧
    processCommitWire testParamsZ5 (1 : ZMod 5) secA.toCommitSecrets
        ⟨7, testParamsZ5.encode (1 : ZMod 5)⟩ = none := by
  intro secA secB msgB
  have hk : ((secA.rand * secB.rand) • (1 : ZMod 5)) = 1 := by decide
  refine ⟨by simpa only [msgB, deriveSharedGroup_commitRfc] using hk, ?_,
    processCommitWire_of_le_one testParamsZ5 1 _ (by decide),
    processCommitWire_of_le_one testParamsZ5 1 _ (by decide),
    processCommitWire_of_ge testParamsZ5 1 _ (by decide),
    processCommitWire_of_ge testParamsZ5 1 _ (by decide)⟩
  have h := processCommitWire_commitRfc_eq_some testParamsZ5 (1 : ZMod 5) secA secB
    (by decide) (by decide)
  rwa [hk] at h

/-- Negative statistical-distance witness at `q = 5`: `commitRfcLaw 5` has exact distance
`21 / 25 > 2 / 5` from `commitFullLaw 5`, falsifying the relaxed `2 / q` bound for exact
RFC 7664 §3.3 sampling. -/
private example :
    ¬ CloseTo (commitRfcLaw 5 (by decide) (1 : ZMod 5)) (commitFullLaw 5 (1 : ZMod 5))
        (((2 : ℝ≥0) / (5 : ℝ≥0) : ℝ≥0)) := by
  intro h
  let S := rfcCommitSecretSet 5
  let E : Set (CommitMsg 5 (ZMod 5)) := {m | ∃ p ∈ S, commitFull (1 : ZMod 5) p.1 p.2 = m}
  have h1 : (commitRfcLaw 5 (by decide) (1 : ZMod 5)).toOuterMeasure E = 1 := by
    rw [PMF.toOuterMeasure_apply]
    trans ∑' m, (commitRfcLaw 5 (by decide) (1 : ZMod 5)) m
    · refine tsum_congr fun m => ?_
      by_cases hm : m ∈ E
      · simp [hm]
      · simp only [Set.indicator_of_notMem hm]
        symm
        by_contra hne
        have hsupp : m ∈ (commitRfcLaw 5 (by decide) (1 : ZMod 5)).support :=
          (PMF.mem_support_iff _ _).mpr hne
        simp only [commitRfcLaw, PMF.mem_support_map_iff,
          PMF.mem_support_uniformOfFinset_iff] at hsupp
        exact hm hsupp
    · exact PMF.tsum_coe _
  have hcardE : (Finset.univ.filter fun m : CommitMsg 5 (ZMod 5) => m ∈ E).card = 4 := by
    have himg : (Finset.univ.filter fun m : CommitMsg 5 (ZMod 5) => m ∈ E) =
        S.image (fun p => commitFull (1 : ZMod 5) p.1 p.2) := by
      ext m; simp [E]
    rw [himg, Finset.card_image_of_injective S (by
      intro ⟨r₁, m₁⟩ ⟨r₂, m₂⟩ h
      exact (commitFullEquiv 5 (ZMod.card 5) (by decide : (1 : ZMod 5) ≠ 0)).injective h)]
    decide
  have h2 : (commitFullLaw 5 (1 : ZMod 5)).toOuterMeasure E = (4 : ℝ≥0∞) / 25 := by
    rw [commitFullLaw_uniform 5 (ZMod.card 5) (by decide),
      Probability.PMF.toOuterMeasure_uniformOfFintype, hcardE,
      Fintype.card_congr CommitMsg.equivProd, Fintype.card_prod, ZMod.card, div_eq_mul_inv]
    norm_num
  have hle := h E
  rw [h1, h2, ENNReal.coe_div (by norm_num : (5 : ℝ≥0) ≠ 0), ENNReal.coe_ofNat,
    ENNReal.coe_ofNat] at hle
  have hbad : (1 : ℝ≥0∞) ≤ (14 : ℝ≥0∞) / 25 := hle.trans_eq (by
    rw [show (2 : ℝ≥0∞) / 5 = (10 : ℝ≥0∞) / 25 by
      rw [ENNReal.div_eq_div_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; norm_num,
      ← ENNReal.add_div]
    norm_num)
  have h14 : (25 : ℝ≥0∞) ≤ 14 := by
    rwa [ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by norm_num)), one_mul] at hbad
  norm_num at h14

end Witnesses

end Cslib.Crypto.Protocols.PAKE.WPA3SAE
