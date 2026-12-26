/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.PAKE.PQPAKE.Spec
import CslibFrontier.Crypto.Protocols.PAKE.WPA3SAE.Protocol

/-!
# Adversarial edge-case vectors: CPace framing, RFC 9497 OPRF wire format, PQ-PAKE, and WPA3 SAE

Kernel-checked adversarial edge-case theorems for `CPace` framing, RFC 9497 OPRF/VOPRF/POPRF wire
transcripts, CFRG PQ-PAKE (`PublicContext`, `RegistrationMsg`, `xorBytes`, `oquakeFinish`), and
WPA3 SAE / Dragonfly RFC 7664 §3.3 commit randomness and `StagePAKE` validation,
covering non-duplicated cases beyond `CPace/{Framing,Spec}.lean`, `RFC9497/WireFormat.lean`,
`PQPAKE/{Encoding,Spec}.lean`, `WPA3SAE/{Dragonfly,Protocol,Security}.lean`, and
`Vectors/ProtocolsAndWire.lean`:

* CPace 3-to-4-byte LEB128 rollover (`2 ^ 21 - 1` vs. `2 ^ 21`) and truncated 3-byte continuation,
  `lvCat` concatenation-collision and arity separation, `transcriptIR` role-swap asymmetry vs.
  `transcriptOC` symmetry, and `generatorString` `zpadLen = 0` saturation and 1-bit tamper checks.
* RFC 9497 `compositeInput` 16-bit index boundary (`65535` vs. `65536`), `frameFields` /
  `finalizeInput` concatenation-collision and arity separation, cross-mode / cross-tag /
  cross-ciphersuite DST disjointness, cross-transcript disjointness, and `deriveKeyPairInput`
  counter/info tamper checks.
* PQ-PAKE `decodePublicContext` / `decodeRegistration` truncation and trailing-byte rejections,
  `encodePublicContext` concatenation-collision separation, `xorBytes` mismatched-length zip
  truncation, and `oquakeFinish` silent `fallbackKey` fallback on `decaps = none`.
* WPA3 SAE small-prime RFC 7664 §3.3 secret-emptiness boundary (`q = 2, 3` empty vs. `q = 5` card
  `4`), `processCommitRfc` rejection of degenerate `q = 0` (`ZMod 0 = ℤ`), `scalar ∈ {0, 1}`,
  identity elements, reflection, and mismatching-password `K = 0` cancellation, `wpa3SaeStagePAKE`
  elimination of `K = 0` session keys and the `rand = 0` zero-unmasked-share degeneracy
  (`element + scalar • pwe ≠ 0`), and `wpa3SaeRunSession` confirm-tag mismatch rejection
  (`saeVerifyConfirm = false`).
-/

-- This test module exercises exported protocol-framing APIs and exports no test fixtures.
set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.AdversarialVectors.PAKEAndFraming

open Cslib Cslib.Crypto Cslib.Probability
open Cslib.Crypto.Protocols.PAKE.CPace
open Cslib.Crypto.Protocols.OPRF.RFC9497.Wire
open Cslib.Crypto.Protocols.PAKE.PQPAKE
open Cslib.Crypto.Protocols.PAKE.WPA3SAE

/-! ### CPace LEB128 3-to-4-byte rollover, `lvCat`, transcripts, and `generatorString` -/

/-- Exact 3-to-4-byte LEB128 rollover (`2 ^ 21 - 1` vs. `2 ^ 21`) and truncated 3-byte
continuation rejection (`[0xff, 0xff, 0x80]`). -/
theorem cpace_leb128_threeToFourByte_rollover_and_truncated :
    leb128Encode (2 ^ 21 - 1) = [0xff, 0xff, 0x7f] ∧
      leb128Encode (2 ^ 21) = [0x80, 0x80, 0x80, 0x01] ∧
      leb128Decode [0xff, 0xff, 0x80] = none := by
  decide

/-- `lvCat` defeats boundary-shift concatenation collisions (`("ab", "c")` vs. `("a", "bc")`),
empty-field reordering, and arity confusion (`[[], []]` vs. `[[]]`). -/
theorem cpace_lvCat_concat_collision_and_arity_defeated :
    lvCat [[0x61, 0x62], [0x63]] ≠ lvCat [[0x61], [0x62, 0x63]] ∧
      lvCat [[], [0x00]] ≠ lvCat [[0x00], []] ∧
      lvCat [[], []] ≠ lvCat [[]] := by
  decide

/-- CPace transcript role separation: symmetric `transcriptOC` is invariant under party swap,
whereas `transcriptIR` distinguishes swapped initiator/responder pairs and differs from
`transcriptOC`. -/
theorem cpace_transcript_roleSwap_vs_symmetry :
    let ya : List Byte := [0x01]
    let ada : List Byte := [0xaa]
    let yb : List Byte := [0x02]
    let adb : List Byte := [0xbb]
    transcriptOC ya ada yb adb = transcriptOC yb adb ya ada ∧
      transcriptIR ya ada yb adb ≠ transcriptIR yb adb ya ada ∧
      transcriptIR ya ada yb adb ≠ transcriptOC ya ada yb adb := by
  decide

/-- CPace `generatorString` saturates `zpadLen` to `0` when `DSI` and `PRS` exceed `sInBytes`,
fills exact first blocks when short, and separates 1-bit tampers in `PRS`, `CI`, or `sid`. -/
theorem cpace_generatorString_padding_saturation_and_tamper :
    let dsi : List Byte := [0x43, 0x50]
    let prs : List Byte := [0x70, 0x77]
    let ci : List Byte := [0x01]
    let sid : List Byte := [0x02]
    zpadLen dsi prs 2 = 0 ∧
      (lvCat [dsi, prs, zeroBytes (zpadLen dsi prs 16)]).length = 16 ∧
      generatorString dsi prs ci sid 16 ≠ generatorString dsi [0x70, 0x76] ci sid 16 ∧
      generatorString dsi prs ci sid 16 ≠ generatorString dsi prs [0x00] sid 16 ∧
      generatorString dsi prs ci sid 16 ≠ generatorString dsi prs ci [0x03] 16 := by
  decide

/-! ### RFC 9497 OPRF / VOPRF / POPRF wire boundaries and domain separation -/

/-- RFC 9497 `compositeInput` 16-bit index boundary: accepts `65535` and rejects `65536` with
`none`. -/
theorem oprf_compositeInput_u16_boundary :
    (compositeInput [0x01] 65535 [0x02] [0x03]).isSome = true ∧
      compositeInput [0x01] 65536 [0x02] [0x03] = none := by
  decide

/-- RFC 9497 2-byte length framing defeats boundary-shift concatenation collisions and arity
confusion in both `frameFields` and `finalizeInput`. -/
theorem oprf_frameFields_concat_collision_and_arity_defeated :
    frameFields [[0x61, 0x62], [0x63]] ≠ frameFields [[0x61], [0x62, 0x63]] ∧
      finalizeInput [0x61, 0x62] [0x63] ≠ finalizeInput [0x61] [0x62, 0x63] ∧
      frameFields [[], []] ≠ frameFields [[]] := by
  decide

/-- RFC 9497 domain-separation tags separate modes (`OPRF`, `VOPRF`, `POPRF`), tag kinds
(`HashToGroup`, `HashToScalar`, `DeriveKeyPair`, `Seed`), and ciphersuites (`P256-SHA256`,
`ristretto255-SHA512`, `decaf448-SHAKE256`). -/
theorem oprf_dst_crossMode_crossTag_crossSuite_disjoint :
    let p256 := Ciphersuite.p256Sha256.params.suiteIDBytes
    let r255 := Ciphersuite.ristretto255Sha512.params.suiteIDBytes
    let d448 := Ciphersuite.decaf448Shake256.params.suiteIDBytes
    dst .hashToGroup modeOPRF p256 ≠ dst .hashToGroup modeVOPRF p256 ∧
      dst .hashToGroup modeVOPRF p256 ≠ dst .hashToGroup modePOPRF p256 ∧
      dst .hashToGroup modeOPRF p256 ≠ dst .hashToScalar modeOPRF p256 ∧
      dst .deriveKeyPair modeOPRF p256 ≠ dst .seed modeOPRF p256 ∧
      dst .hashToGroup modeOPRF p256 ≠ dst .hashToGroup modeOPRF r255 ∧
      dst .hashToGroup modeOPRF r255 ≠ dst .hashToGroup modeOPRF d448 := by
  decide

/-- RFC 9497 cross-transcript disjointness: `finalizeInput` vs. `poprfFinalizeInput`,
`compositeInput` vs. `challengeInput`, and `framedInfo` vs. `compositeInput` never collide on
matching payloads. -/
theorem oprf_crossTranscript_disjointness :
    finalizeInput [0x01] [0x02] ≠ poprfFinalizeInput [0x01] [] [0x02] ∧
      compositeInput [0x01] 0 [0x02] [0x03] ≠ challengeInput [0x01] [0x00] [0x02] [0x03] [] ∧
      framedInfo [0x01] ≠ compositeInput [0x01] 0 [0x02] [0x03] := by
  decide

/-- Flipping the counter (`0x00` vs. `0x01` vs. `0xff`) or `info` byte changes RFC 9497
`deriveKeyPairInput`. -/
theorem oprf_deriveKeyPairInput_tamper :
    deriveKeyPairInput [0xaa] [0x01] 0x00 ≠ deriveKeyPairInput [0xaa] [0x01] 0x01 ∧
      deriveKeyPairInput [0xaa] [0x01] 0x00 ≠ deriveKeyPairInput [0xaa] [0x01] 0xff ∧
      deriveKeyPairInput [0xaa] [0x01] 0x00 ≠ deriveKeyPairInput [0xaa] [0x02] 0x00 := by
  decide

/-! ### PQ-PAKE wire rejections, `xorBytes` truncation, and `decaps = none` fallback -/

/-- `decodePublicContext` rejects 3-field truncation, 5-field extra data, and trailing garbage
bytes, while `encodePublicContext` defeats boundary-shift concatenation collisions across fields. -/
theorem pqpake_publicContext_truncation_trailing_and_collision_defeated :
    let c1 : PublicContext := { sid := [0x61, 0x62], clientID := [0x63] }
    let c2 : PublicContext := { sid := [0x61], clientID := [0x62, 0x63] }
    decodePublicContext [0x00, 0x00, 0x00, 0x00, 0x00, 0x00] = none ∧
      decodePublicContext [0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00] = none ∧
      decodePublicContext [0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00] = none ∧
      encodePublicContext c1 ≠ encodePublicContext c2 := by
  decide +kernel

/-- `decodeRegistration` rejects truncated fixed prefixes, truncated `lv`-framed identifiers, and
trailing bytes. -/
theorem pqpake_registration_truncation_and_trailing_rejected :
    let salt := List.replicate 32 (0x11 : Byte)
    let kb := List.replicate 32 (0x44 : Byte)
    let wire := salt ++ [0x22, 0x33] ++ kb ++ [0x00, 0x01, 0x75, 0x00, 0x00]
    decodeRegistration 1 1 (wire.take 65) = none ∧
      decodeRegistration 1 1 (wire.take 70) = none ∧
      decodeRegistration 1 1 (wire ++ [0x00]) = none := by
  decide +kernel

/-- `xorBytes` handles all-zero identity, all-`0xff` inversion, and self-cancellation, while
silently truncating mismatched lengths via `List.zipWith` (explaining why untrusted wire inputs
must pass `decode*` length validation first). -/
theorem pqpake_xorBytes_edges_and_zipTruncation :
    xorBytes [0x12, 0xab] [0x00, 0x00] = [0x12, 0xab] ∧
      xorBytes [0x12, 0xab] [0xff, 0xff] = [0xed, 0x54] ∧
      xorBytes [0x12, 0xab] [0x12, 0xab] = [0x00, 0x00] ∧
      (xorBytes [0x12, 0xab] [0xff]).length = 1 := by
  decide

/-- Minimal concrete `KDFSpec` returning deterministic length-exact byte lists for executable
`OQUAKE` `decaps = none` fallback checks. -/
private def toyKDF : KDFSpec where
  nx := 4
  extract salt ikm :=
    let acc : ℕ := (salt ++ ikm).foldl (fun a b => (a * 31 + b.val + 1) % 256) 7
    [⟨acc % 256, Nat.mod_lt _ (by decide)⟩, ⟨(acc + 17) % 256, Nat.mod_lt _ (by decide)⟩,
      ⟨(acc + 53) % 256, Nat.mod_lt _ (by decide)⟩, ⟨(acc + 97) % 256, Nat.mod_lt _ (by decide)⟩]
  expand prk info len :=
    let seed : ℕ := (prk ++ info).foldl (fun a b => (a * 17 + b.val + 3) % 256) 11
    (List.range len).map fun i => ⟨(seed + 13 * i) % 256, Nat.mod_lt _ (by decide)⟩
  extract_length _ _ := rfl
  expand_length _ _ len := by simp

/-- Minimal concrete `BUASkemSpec` (`Npk = 4`, `Nt = 2`, `Nrho = 2`, `Nct = 2`) returning `none`
from `decaps` whenever the ciphertext's first byte does not match `sk[0] ^^^ 0x5a`. -/
private def toyBUASkem : BUASkemSpec where
  KeyGenRand := Byte
  EncRand := Byte
  nPk := 4
  nUt := 2
  nRho := 2
  nCt := 2
  nUt_add_nRho := rfl
  keyGen r := ([r], [r, r + 1, r + 2, r + 3])
  split pk := (pk.take 2, pk.drop 2)
  combine ut rho := ut ++ rho
  encaps pk r :=
    let k0 := pk.getD 0 0
    ([k0 + r, k0 + r + 1], [⟨k0.val ^^^ 0x5a, Nat.xor_lt_two_pow k0.isLt (by decide)⟩, r])
  decaps ct sk :=
    match ct, sk with
    | [c0, r], [s0] =>
      if c0.val = s0.val ^^^ 0x5a then some [s0 + r, s0 + r + 1] else none
    | _, _ => none
  keyGen_pk_length _ := rfl
  split_ut_length pk h := by simp [h]
  split_rho_length pk h := by simp [h]
  combine_length ut rho hu hr := by simp [hu, hr]
  combine_split pk _ := List.take_append_drop 2 pk
  split_combine ut rho hu _ := by simp [hu]
  encaps_ct_length _ _ _ := rfl

/-- Minimal executable `OquakeConfig` over `toyBUASkem` and `toyKDF`. -/
private def toyOquakeCfg : OquakeConfig where
  bua := toyBUASkem
  kdf := toyKDF
  dst := [0x4f, 0x51]
  nR := 2
  nKc := 2
  nKey := 2

/-- `OQUAKE` implicit-rejection check on decapsulation failure: tampering the ciphertext so that
`BUASkemSpec.decaps` returns `none` causes `oquakeFinish` to silently return `fallbackKey` rather
than failing or returning the honest session key. -/
theorem pqpake_oquakeFinish_decapsNone_fallback :
    let prs : List Byte := [0x70, 0x77]
    let pubCtx : List Byte := [0x00, 0x00]
    let r : List Byte := [0x11, 0x22]
    let fallback : List Byte := [0xde, 0xad]
    let run := (oquakeInit toyOquakeCfg prs pubCtx none (0x05 : Byte) r).bind fun (st, initMsg) =>
      (oquakeRespond toyOquakeCfg prs pubCtx none initMsg (0x09 : Byte)).map fun resp =>
        (st, resp)
    run.isSome = true ∧
      (run.map fun (st, resp) =>
        toyBUASkem.decaps (xorBytes resp.msg.ct [0x01, 0x00]) st.sk) = some none ∧
      (run.bind fun (st, resp) =>
        let badCt : OquakeRespMsg :=
          { resp.msg with ct := xorBytes resp.msg.ct [0x01, 0x00] }
        (oquakeFinish toyOquakeCfg st badCt fallback).map (·.key)) =
        some fallback ∧
      run.map (·.2.key) ≠ some fallback := by
  decide +kernel

/-! ### WPA3 SAE RFC 7664 §3.3 commit-secret boundary, `processCommitRfc`, and `wpa3SaeStagePAKE` -/

private instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Minimal prime-order `ZMod 5` Dragonfly group mapping the leading password byte to `ZMod 5`. -/
private def toyDragonflyZ5 : DragonflyParams 5 (ZMod 5) where
  encode x := [⟨x.val, (ZMod.val_lt x).trans (by decide)⟩]
  encodeShared x := [⟨x.val, (ZMod.val_lt x).trans (by decide)⟩]
  decode
    | [b] => if b.val < 5 then some (b.val : ZMod 5) else none
    | _ => none
  decode_encode x := by simp [ZMod.val_lt x]
  hashPWE _ pw := match pw with | b :: _ => (b.val : ZMod 5) | [] => 1
  hashToPT _ pw _ := match pw with | b :: _ => (b.val : ZMod 5) | [] => 1
  deriveMacScalar _ := 1

/-- Toy 1-bit key schedule setting `KCK` and `PMK` to the indicator `shared != [0]` (distinguishing
nonzero encoded shared secrets from `[0]`) and computing a 1-bit confirm tag by XORing `kck i` with
`decide (msg.length % 2 = 1)`. -/
private def toySaeKs : SAEKeySchedule 1 1 1 1 where
  kdfSAE shared _ := (fun _ => shared != [(0 : Byte)], fun _ => shared != [(0 : Byte)])
  kdfSAEPK shared _ :=
    (fun _ => shared != [(0 : Byte)], fun _ => shared != [(0 : Byte)], fun _ => false)
  confirmMac kck msg := fun i => xor (kck i) (decide (msg.length % 2 = 1))

/-- Sharp small-prime boundary for `RfcCommitSecrets`: primes `q = 2` and `q = 3` admit zero valid
RFC 7664 §3.3 commit-secret pairs, whereas `q = 5` admits exactly `4` (`(2, 2)`, `(3, 4)`, `(4, 3)`,
`(4, 4)`). -/
theorem wpa3sae_rfcCommitSecrets_smallPrime_boundary :
    ¬ Nonempty (RfcCommitSecrets 2) ∧
      ¬ Nonempty (RfcCommitSecrets 3) ∧
      Nonempty (RfcCommitSecrets 5) ∧
      Fintype.card (RfcCommitSecrets 5) = 4 := by
  refine ⟨?_, ?_, (nonempty_rfcCommitSecrets_iff (q := 5)).mpr (by decide), ?_⟩
  · rw [nonempty_rfcCommitSecrets_iff (q := 2)]
    decide
  · rw [nonempty_rfcCommitSecrets_iff (q := 3)]
    decide
  · rw [Fintype.card_congr RfcCommitSecrets.equivSubtype]
    decide

/-- `processCommitRfc` accepts distinct RFC 7664 §3.3 commits (agreeing with `processCommitWire`),
rejects `q = 0` commits (`ZMod 0 = ℤ`, where `(2 : ZMod 0).val = 2 > 1` and `processCommitGroup`
returns `some 5`), rejects `scalar = 0`, `scalar = 1` (even when `processCommitGroup` returns
`some`), `element = 0`, and reflection, and rejects mismatching-password commits whose derived
shared element cancels to `0` (`pweSTA = 1`, `pweAP = 3`, `secB = (3, 4)`). -/
theorem wpa3sae_processCommitRfc_accepts_valid_and_rejects_degenerate :
    let secA : RfcCommitSecrets 5 := ⟨2, 2, by decide⟩
    let secB : RfcCommitSecrets 5 := ⟨3, 4, by decide⟩
    let msgB := commitRfc (1 : ZMod 5) secB
    let sec0 : CommitSecrets 0 := ⟨1, 1⟩
    let peer0 : CommitMsg 0 (ZMod 0) := ⟨2, 3⟩
    processCommitRfc (1 : ZMod 5) secA.toCommitSecrets msgB = some 1 ∧
      processCommitWire toyDragonflyZ5 (1 : ZMod 5) secA.toCommitSecrets
        ⟨msgB.scalar.val, toyDragonflyZ5.encode msgB.element⟩ = some [0x01] ∧
      1 < peer0.scalar.val ∧
      processCommitGroup (1 : ZMod 0) sec0 peer0 = some 5 ∧
      processCommitRfc (1 : ZMod 0) sec0 peer0 = none ∧
      processCommitRfc (1 : ZMod 5) secA.toCommitSecrets (commit (1 : ZMod 5) secA.toCommitSecrets)
        = none ∧
      processCommitRfc (1 : ZMod 5) secA.toCommitSecrets ⟨0, 2⟩ = none ∧
      processCommitRfc (1 : ZMod 5) secA.toCommitSecrets ⟨1, 2⟩ = none ∧
      processCommitGroup (1 : ZMod 5) secA.toCommitSecrets ⟨1, 2⟩ = some 1 ∧
      processCommitRfc (1 : ZMod 5) secA.toCommitSecrets ⟨2, 0⟩ = none ∧
      commitRfc (3 : ZMod 5) secB ≠ commit (1 : ZMod 5) secA.toCommitSecrets ∧
      processCommitRfc (1 : ZMod 5) secA.toCommitSecrets (commitRfc (3 : ZMod 5) secB) = none := by
  intro secA secB msgB sec0 peer0
  have hacc : processCommitRfc (1 : ZMod 5) secA.toCommitSecrets msgB = some 1 := by decide
  exact ⟨hacc, processCommitWire_of_processCommitRfc_eq_some toyDragonflyZ5 1 _ hacc,
    by decide, by decide, by decide,
    processCommitRfc_reflection_none 1 _, processCommitRfc_zero_scalar 1 _ 2,
    processCommitRfc_one_scalar 1 _ 2, by decide, processCommitRfc_zero_element 1 _ 2,
    by decide, by decide⟩

/-- On the `ZMod 5` H2E `.saev3` instance (`pw = [0x01]`), `wpa3SaeStagePAKE` satisfies
`StagePAKE.Correct`, matches `passiveCommitRfcLaw`, eliminates the `rand = 0` zero-unmasked-share
degeneracy (`element + scalar • pwe ≠ 0`, which paired with `K = 0` confirm-tag detection would
expose `pwe`), never outputs the `K = 0` key as an accepted `some pmk`, and aborts to `none` on
every reflected commit pair. -/
theorem wpa3sae_stagePAKE_zmod5_blocks_zeroRand_keyCollapse_and_dictOracle :
    let stage := wpa3SaeStagePAKE toyDragonflyZ5 toySaeKs .saev3 .hashToElement (by decide)
      [0x53] [] [0x01] [0x02]
    let pw : List Byte := [0x01]
    let pwe := derivePWE toyDragonflyZ5 .hashToElement [0x53] pw [] [0x01] [0x02]
    let ctxPubSTA : SAESessionCtx := ⟨[0x53], [], [], [0x01], [0x02], .sta⟩
    let passiveZeroKey (tr : WPA3SAEStageTranscript 5 1 (ZMod 5)) : BitString 1 :=
      (saeDeriveKeys toyDragonflyZ5 toySaeKs .saev3 false ctxPubSTA tr.staCommit tr.apCommit 0).pmk
    stage.Correct ∧
      (ProbComp.eval (stage.execute pw pw)).map
        (fun out => (out.clientTranscript.staCommit, out.clientTranscript.apCommit)) =
        passiveCommitRfcLaw 5 (by decide) pwe ∧
      ∀ out ∈ (ProbComp.eval (stage.execute pw pw)).support,
        1 < out.clientTranscript.staCommit.scalar.val ∧
        out.clientTranscript.staCommit.element ≠ 0 ∧
        out.clientTranscript.staCommit.element + out.clientTranscript.staCommit.scalar • pwe ≠ 0 ∧
        out.clientKey ≠ some (passiveZeroKey out.clientTranscript) ∧
        (out.clientTranscript.staCommit = out.clientTranscript.apCommit →
          out.clientKey = none ∧ out.serverKey = none) := by
  intro stage pw pwe ctxPubSTA passiveZeroKey
  have hpwe : pwe ≠ 0 := by decide
  refine ⟨wpa3SaeStagePAKE_correct toyDragonflyZ5 toySaeKs .saev3 .hashToElement (by decide)
      [0x53] [] [0x01] [0x02],
    wpa3SaeStagePAKE_commits_eq_passiveCommitRfcLaw toyDragonflyZ5 toySaeKs .saev3 .hashToElement
      (by decide) [0x53] [] [0x01] [0x02] pw, fun out hmem => ?_⟩
  obtain ⟨hscaA, _, hA, _⟩ := wpa3SaeStagePAKE_commit_valid toyDragonflyZ5 toySaeKs .saev3
    .hashToElement (by decide) [0x53] [] [0x01] [0x02] pw pw hmem
  obtain ⟨helemA, hrecA⟩ := hA hpwe
  refine ⟨hscaA, helemA, hrecA, fun hzero => ?_, fun href => ?_⟩
  · obtain ⟨_, _, trFull, kSTA, _, _, _, _, _, _, hkSTA, _, _, _, _, _, _, _, hc, _⟩ :=
      wpa3SaeStagePAKE_accepted_sound toyDragonflyZ5 toySaeKs .saev3 .hashToElement (by decide)
        [0x53] [] [0x01] [0x02] pw pw hmem (Or.inl hzero)
    have hpmk := (hc hzero).1
    have htrue : (saeDeriveKeys toyDragonflyZ5 toySaeKs .saev3 false ⟨[0x53], pw, [], [0x01],
        [0x02], .sta⟩ trFull.staCommit trFull.apCommit kSTA).pmk 0 = true := by
      fin_cases kSTA
      · exact absurd rfl hkSTA
      all_goals rfl
    have hfalse : (passiveZeroKey out.clientTranscript) 0 = false := rfl
    exact Bool.false_ne_true (hfalse.symm.trans ((congrFun hpmk 0).trans htrue))
  · have hck0 : out.clientKey = none := by
      cases hck : out.clientKey with
      | none => rfl
      | some pmk =>
        obtain ⟨_, _, trFull, _, _, _, htr, _, _, hne, _⟩ :=
          wpa3SaeStagePAKE_accepted_sound toyDragonflyZ5 toySaeKs .saev3 .hashToElement (by decide)
            [0x53] [] [0x01] [0x02] pw pw hmem (Or.inl hck)
        cases hca : out.clientTranscript.staConfirm with
        | none => simp [WPA3SAEStageTranscript.toTranscript?, hca] at htr
        | some cA =>
          cases hcb : out.clientTranscript.apConfirm with
          | none => simp [WPA3SAEStageTranscript.toTranscript?, hca, hcb] at htr
          | some cB =>
            simp only [WPA3SAEStageTranscript.toTranscript?, hca, hcb, Option.some.injEq] at htr
            subst htr
            exact absurd href hne
    have hcorr := (wpa3SaeStagePAKE_correct toyDragonflyZ5 toySaeKs .saev3 .hashToElement
      (by decide) [0x53] [] [0x01] [0x02] pw out hmem).2
    exact ⟨hck0, hcorr.symm.trans hck0⟩

/-- Three individual `wpa3SaeRunSession` runs over `ZMod 5`: on matching `pw = [0x01]`, distinct
secrets `(2, 2)` vs. `(3, 4)` accept with `some (fun _ => true)` while reflected `(2, 2)` vs.
`(2, 2)` aborts both peers to `none`; on mismatching `(pw = [0x01], pw3 = [0x03])` at `(3, 4)` vs.
`(3, 4)`, STA aborts at commit (`staConfirm = none`) while AP emits `apConfirm ≠ none` and then
aborts to `serverKey = none` for lack of STA confirm. -/
theorem wpa3sae_stagePAKE_zmod5_acceptance_and_asymmetric_abort :
    let s22 : RfcCommitSecrets 5 := ⟨2, 2, by decide⟩
    let s34 : RfcCommitSecrets 5 := ⟨3, 4, by decide⟩
    let okRun := wpa3SaeRunSession toyDragonflyZ5 toySaeKs .saev3 .hashToElement
      [0x53] [] [0x01] [0x02] [0x01] [0x01] s22 s34
    let reflRun := wpa3SaeRunSession toyDragonflyZ5 toySaeKs .saev3 .hashToElement
      [0x53] [] [0x01] [0x02] [0x01] [0x01] s22 s22
    let asymRun := wpa3SaeRunSession toyDragonflyZ5 toySaeKs .saev3 .hashToElement
      [0x53] [] [0x01] [0x02] [0x01] [0x03] s34 s34
    okRun.clientTranscript.toTranscript?.isSome = true ∧
      okRun.clientKey = some (fun _ => true) ∧
      okRun.serverKey = some (fun _ => true) ∧
      reflRun.clientTranscript.staConfirm = none ∧
      reflRun.clientTranscript.apConfirm = none ∧
      reflRun.clientKey = none ∧
      reflRun.serverKey = none ∧
      asymRun.clientTranscript.staConfirm = none ∧
      asymRun.clientTranscript.apConfirm.isSome = true ∧
      asymRun.clientKey = none ∧
      asymRun.serverKey = none := by
  decide +kernel

/-- Key schedule distinguishing shared secret `2` (`KCK = true`) from `4` (`KCK = false`) so
mismatching passwords that both pass `processCommitRfc` fail `saeVerifyConfirm`. -/
private def toySaeConfirmDiffKs : SAEKeySchedule 1 1 1 1 where
  kdfSAE shared _ := (fun _ => shared == [(0x02 : Byte)], fun _ => shared != [(0 : Byte)])
  kdfSAEPK shared _ :=
    (fun _ => shared == [(0x02 : Byte)], fun _ => shared != [(0 : Byte)], fun _ => false)
  confirmMac kck msg := fun i => xor (kck i) (decide (msg.length % 2 = 1))

/-- Confirm-rejection branch of `wpa3SaeRunSession` (`saeVerifyConfirm = false`): on mismatching
passwords `([0x01], [0x02])` with secrets `(2, 2)` vs. `(4, 3)`, both STA and AP pass
`processCommitRfc` (with distinct nonzero shared elements `2` and `4`) and emit confirm tags
(`toTranscript?.isSome = true`), after which both `saeVerifyConfirm` checks evaluate to `false` and
reject to `clientKey = none` and `serverKey = none`. -/
theorem wpa3sae_runSession_zmod5_confirm_mismatch_rejects :
    let s22 : RfcCommitSecrets 5 := ⟨2, 2, by decide⟩
    let s43 : RfcCommitSecrets 5 := ⟨4, 3, by decide⟩
    let ctxSTA : SAESessionCtx := ⟨[0x53], [0x01], [], [0x01], [0x02], .sta⟩
    let ctxAP : SAESessionCtx := ⟨[0x53], [0x02], [], [0x02], [0x01], .ap⟩
    let msgA := commitRfc (1 : ZMod 5) s22
    let msgB := commitRfc (2 : ZMod 5) s43
    let keysSTA := saeDeriveKeys toyDragonflyZ5 toySaeConfirmDiffKs .saev3 false ctxSTA msgA msgB 2
    let keysAP := saeDeriveKeys toyDragonflyZ5 toySaeConfirmDiffKs .saev3 false ctxAP msgB msgA 4
    let cA := saeMakeConfirm toyDragonflyZ5 toySaeConfirmDiffKs .saev3 ctxSTA keysSTA.kck 1 msgA
      msgB
    let cB := saeMakeConfirm toyDragonflyZ5 toySaeConfirmDiffKs .saev3 ctxAP keysAP.kck 1 msgB msgA
    let badConfirmRun := wpa3SaeRunSession toyDragonflyZ5 toySaeConfirmDiffKs .saev3 .hashToElement
      [0x53] [] [0x01] [0x02] [0x01] [0x02] s22 s43
    processCommitRfc (1 : ZMod 5) s22.toCommitSecrets msgB = some 2 ∧
      processCommitRfc (2 : ZMod 5) s43.toCommitSecrets msgA = some 4 ∧
      saeVerifyConfirm toyDragonflyZ5 toySaeConfirmDiffKs .saev3 ctxSTA keysSTA.kck 1 msgA msgB
        cB = false ∧
      saeVerifyConfirm toyDragonflyZ5 toySaeConfirmDiffKs .saev3 ctxAP keysAP.kck 1 msgB msgA
        cA = false ∧
      badConfirmRun.clientTranscript.toTranscript?.isSome = true ∧
      badConfirmRun.clientKey = none ∧
      badConfirmRun.serverKey = none := by
  decide +kernel

end CslibFrontierTests.Crypto.AdversarialVectors.PAKEAndFraming
