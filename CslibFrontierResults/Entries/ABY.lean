/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.MPC.ABY

/-!
# Collected results: ABY two-party OT-hybrid share conversions (`Y2B`, `B2Y`, `B2A`, `Y2A`)
-/

register_result "aby-2pc-ot-conversions" where
  title := "ABY two-party Y2B, B2Y, B2A, and Y2A = B2A ∘ Y2B share conversions with output \
    correctness and exact hybrid-model semi-honest privacy (unrestricted simulators)"
  topic := "cryptography"
  sources := [
    { paper := DemmlerSchneiderZohner2015,
      theorem := "Sharing definitions and non-garbled-circuit conversions Y2B, B2Y, B2A, and \
        Y2A = B2A ∘ Y2B",
      locator := "NDSS 2015 PDF (DSZ15.pdf), Section III (pp. 5–6) and Sections IV-A, IV-B, \
        IV-E, IV-F (pp. 7–8)" }
  ]
  theorems := [
    Cslib.Crypto.Protocols.MPC.ABY.y2b_correct,
    Cslib.Crypto.Protocols.MPC.ABY.y2bProtocol_correct,
    Cslib.Crypto.Protocols.MPC.ABY.perfectSemiHonestPrivate_y2b,
    Cslib.Crypto.Protocols.MPC.ABY.b2yProtocol_correct,
    Cslib.Crypto.Protocols.MPC.ABY.perfectSemiHonestPrivate_b2y,
    Cslib.Crypto.Protocols.MPC.ABY.b2aProtocol_correct,
    Cslib.Crypto.Protocols.MPC.ABY.perfectSemiHonestPrivate_b2a,
    Cslib.Crypto.Protocols.MPC.ABY.y2aViaB2AProtocol_correct,
    Cslib.Crypto.Protocols.MPC.ABY.perfectSemiHonestPrivate_y2aViaB2A
  ]
  corollaries := [
    Cslib.Crypto.Protocols.MPC.ABY.y2b_decodeWord_eq,
    Cslib.Crypto.Protocols.MPC.ABY.y2b_share_uniform,
    Cslib.Crypto.Protocols.MPC.ABY.b2y_correct,
    Cslib.Crypto.Protocols.MPC.ABY.b2a_correct,
    Cslib.Crypto.Protocols.MPC.ABY.y2aViaB2A_correct
  ]
  scope := "Formalizes two-party ABY Arithmetic (AShare over ZMod (2 ^ k)), Boolean (BShare over \
    BitString k), and point-and-permute Yao (YShare with independent per-wire keys and colour \
    bits) sharings together with zero-communication Y2B (bridged to PointPermute.decodeWord), \
    OT-based B2Y, OT-based B2A (for every k : Nat), and ABY's preferred interactive \
    Y2A = B2A ∘ Y2B protocol via Protocol.mapInput. Each protocol proves output correctness and \
    exact joint view-and-output PerfectSemiHonestPrivate against every static coalition \
    I : Finset (Fin 2) in noOracleWorld (Y2B) or ideal batchOTWorld (B2Y, B2A, Y2A = B2A ∘ Y2B) \
    with unrestricted ProbComp simulators (no simulator efficiency certificates). Simplifications \
    relative to Demmler–Schneider–Zohner (NDSS 2015, DSZ15.pdf, SHA-256 \
    59962676cbd6f50a4fb5b5b9cd6325e25a21abf3900e585c2cb433bbefb71455): (1) OT-based protocols use \
    ideal batchOTWorld without OT extension or C-OT bit truncation (§IV-E); (2) Yao shares use \
    independent per-wire keys (as allowed by §III-C1, p. 6, matching Cslib.Crypto.Garbling) \
    rather than free-XOR correlated keys; (3) in §IV-E (p. 7), b2aBitOffer implements s_{i,c} = \
    (b_0[i] ⊕ c)·2^i - r_i matching the receiver formula, correcting the swapped prose definitions \
    of s_{i,0} and s_{i,1}. Per-instance fixed-k garbled-circuit A2Y, A2B, and k-OT Y2A steps \
    over CslibFrontier.Crypto.Protocols.MPC.Yao live in ABY.GarbledConversions and are not \
    registered as asymptotic security headlines (tracked in #13261)."
