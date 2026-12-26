/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.UC.Constructions.StringOT.SimWord.Core

/-!
# External Tests for `stringOTSimWord`

Exercises the computable word-state straight-line simulator `stringOTSimWord`, its total binary
decoder `stringOTSimWordStateDecoder`, its `𝔽₂` row-reduction helpers, and its call-budget bound
`stringOTSimWord_polyBounded` from an external `module`.
-/

namespace CslibFrontierTests.Crypto.UCStringOTSimWord

open Cslib.Crypto.Protocols.UC
open Cslib.Crypto.Protocols.UC.StringOTSimWord.Internal
open Turing.MultiTapeTM

-- Codec framing pins matching the pre-consolidation field encodings for `OTState Bool`,
-- `StringOTCipher`, and `StringOTSimWordState` (`policy/statements.md#encodings-in-statements`),
-- plus a concrete `by decide` bit-list check on a non-empty simulator state.
example (ot : OTState Bool) (c : StringOTCipher) (s : StringOTSimWordState) :
    let oldEncOT :=
      encProd (encSilentOption encOTBoolMsgs)
        (encProd (encSilentOption encBool) (encProd encBool encBool))
    let oldEncCipher := encProd encBits (encProd encBits (encProd encBits encBits))
    let oldEncSim :=
      encProd (encList (encProd encNat oldEncOT))
        (encProd (encSilentOption oldEncCipher) (encProd (encSilentOption oldEncCipher)
          (encProd encBool (encProd encBool (encProd encBool (encProd encBool
            (encProd (encList (encProd encNat encBool))
              (encProd (encList (encProd encNat encBool))
                (encSilentOption (encProd encBool encBits))))))))))
    let compactOT : OTState Bool :=
      { senderMsgs := some ⟨true, false⟩, receiverChoice := none,
        delivered := true, aborted := false }
    let compactCipher : StringOTCipher :=
      { seed0 := [true], seed1 := [], ct0 := [false], ct1 := [] }
    let compactSim : StringOTSimWordState :=
      { sub := [(0, compactOT)],
        sentCipher := some compactCipher,
        recvFromSent := true,
        idealDelivered := true,
        rev0 := [(0, true)],
        extracted := some (false, [true]) }
    let compactSub : List (ℕ × (Option (OTMessages Bool) × Option Bool × Bool × Bool)) :=
      [(0, (some ⟨true, false⟩, none, true, false))]
    let compactCipherTuple : List Bool × List Bool × List Bool × List Bool :=
      ([true], [], [false], [])
    encOTBoolState ot = oldEncOT (ot.senderMsgs, ot.receiverChoice, ot.delivered, ot.aborted) ∧
      encStringOTCipher c = oldEncCipher (c.seed0, c.seed1, c.ct0, c.ct1) ∧
      encStringOTSimWordState s =
        encProd (encList (encProd encNat encOTBoolState))
          (encProd (encSilentOption encStringOTCipher)
            (encProd (encSilentOption encStringOTCipher)
              (encProd encBool (encProd encBool (encProd encBool (encProd encBool
                (encProd (encList (encProd encNat encBool))
                  (encProd (encList (encProd encNat encBool))
                    (encSilentOption (encProd encBool encBits))))))))))
          (s.sub, s.sentCipher, s.recvCipher, s.recvFromSent, s.outerAborted,
            s.idealDelivered, s.idealAborted, s.rev0, s.rev1, s.extracted) ∧
      encStringOTSimWordState compactSim =
        oldEncSim
          (compactSub, some compactCipherTuple, none, true, false, true, false,
            [(0, true)], [], some (false, [true])) ∧
      encStringOTSimWordState compactSim =
        [true, true, true, false, true, true, true, true, true, true, true, true, true, true,
          true, true, true, true, true, true, true, true, true, true, true, true, true, true,
          true, true, true, true, true, true, true, false, true, true, true, true, true, true,
          true, false, true, true, true, false, true, true, true, false, true, true, true, true,
          true, true, true, true, true, true, true, false, true, true, true, false, true, false,
          false, true, true, true, true, true, true, true, false, true, false, true, true, true,
          false, true, false, false, false, true, true, false, true, false, false, true, true,
          false, true, false, false, true, true, true, false, true, true, true, true, true, false,
          false, false, true, true, false, false, true] := by
  refine ⟨rfl, rfl, rfl, ?_, ?_⟩ <;> decide

-- Codec round-trip and executability on representative word states.
example :
    let ot : OTState Bool :=
      { senderMsgs := some ⟨true, false⟩, receiverChoice := some true,
        delivered := true, aborted := false }
    let c : StringOTCipher :=
      { seed0 := [true, false], seed1 := [false, true], ct0 := [true], ct1 := [false] }
    let s : StringOTSimWordState :=
      { sub := [(2, ot)], sentCipher := some c, recvFromSent := true,
        outerAborted := false, idealDelivered := true, idealAborted := false,
        rev0 := [(0, true), (3, false)], rev1 := [(1, true)],
        extracted := some (true, [false, true, true, false]) }
    stringOTSimWordStateDecoder.decode (encStringOTSimWordState s) = s := by
  intro ot c s
  set d := stringOTSimWordStateDecoder.decode (encStringOTSimWordState s)
  have hcheck :
      (d.sub.map (fun p => (p.1, p.2.senderMsgs.map (fun m => (m.m₀, m.m₁)),
          p.2.receiverChoice, p.2.delivered, p.2.aborted)) ==
        [(2, some (true, false), some true, true, false)]) &&
      (d.sentCipher.map (fun x => (x.seed0, x.seed1, x.ct0, x.ct1)) ==
        some ([true, false], [false, true], [true], [false])) &&
      d.recvCipher.isNone && d.recvFromSent && !d.outerAborted &&
      d.idealDelivered && !d.idealAborted &&
      (d.rev0 == [(0, true), (3, false)]) && (d.rev1 == [(1, true)]) &&
      (d.extracted == some (true, [false, true, true, false])) = true := by
    decide +kernel
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Option.isNone_iff_eq_none,
    Bool.not_eq_true'] at hcheck
  rcases hcheck with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hsub, hsc⟩, hrc⟩, hrfs⟩, hoa⟩, hid⟩, hia⟩, hr0⟩, hr1⟩, hext⟩
  rcases d with ⟨sub, sc, rc, rfs, oa, id, ia, r0, r1, ext⟩
  dsimp only at hsub hsc hrc hrfs hoa hid hia hr0 hr1 hext
  rcases sub with _ | ⟨⟨sid, ⟨sm, rc', del, ab⟩⟩, _ | _⟩ <;>
    simp only [List.map_nil, List.map_cons, List.cons.injEq, and_false, reduceCtorEq] at hsub
  rcases sm with _ | ⟨m0, m1⟩ <;>
    simp only [Option.map_none, Option.map_some, Option.some.injEq, Prod.mk.injEq,
      and_false, false_and, reduceCtorEq] at hsub
  rcases sc with _ | ⟨s0, s1, c0, c1⟩ <;>
    simp only [Option.map_none, Option.map_some, Option.some.injEq, Prod.mk.injEq,
      reduceCtorEq] at hsc
  rcases hsub with ⟨⟨rfl, ⟨rfl, rfl⟩, rfl, rfl, rfl⟩, _⟩
  rcases hsc with ⟨rfl, rfl, rfl, rfl⟩
  subst hrc hrfs hoa hid hia hr0 hr1 hext
  rfl

-- Executable `isSurjWord` boundary checks (l = 0, full-rank on empty rev, rank-deficient when
-- branch-0 systematic and middle bits are all revealed).
example : isSurjWord false 0 3 [] [] = true := by decide
example : isSurjWord false 1 2 [true, false] [] = true := by decide
example : isSurjWord true 1 2 [true, false] [] = true := by decide
example : isSurjWord false 1 2 [true, false] [(0, false), (1, true), (2, false)] = false := by
  decide
example : isSurjWord false 1 2 [true, false] [(1, true), (2, false)] = true := by decide

-- Executable RREF consistency and fiber completion checks for `l = 1, M = 2, N = 4`.
example :
    (rref (branchEqs false 1 2 [true, false] [true] [false] [(0, true), (1, false)])).consistent =
      true := by decide

example :
    (rref (branchEqs false 1 2 [true, false] [true] [false] [(0, false), (1, false)])).consistent =
      false := by decide

example :
    let rev := [(0, false), (2, true)]
    let st := rref (branchEqs false 1 2 [true, false] [true] [false] rev)
    let r := completeFib 4 rev st.pivots [false, false, false, false]
    st.consistent = true ∧ r.length = 4 ∧ r.getD 0 false = false ∧ r.getD 1 false = true := by
  decide

-- Computable `stringOTSimWord` handle produces deterministic output on `readCipher` when `0 ∈ C`.
example (len : ℕ → ℕ) (κ : ℕ) :
    (stringOTSimWord len).PolyBounded 8 ∧
      (∀ s, ((stringOTSimWord len κ {0}).handle (.inr (.outer .readCipher)) s) =
        pure (.inr (.inl (.cipher none)), s)) :=
  ⟨stringOTSimWord_polyBounded len, fun _ => rfl⟩

-- Executable `setSentCipher` preserves `effectiveRecvCipher = none` on off-trace aliased states,
-- and `completeAff` preserves revealed coordinates while extending to width `N`.
example :
    let c : StringOTCipher := { seed0 := [true], seed1 := [false], ct0 := [true], ct1 := [false] }
    let s : StringOTSimWordState := { recvCipher := some c, recvFromSent := true }
    s.effectiveRecvCipher = none ∧ (s.setSentCipher c).effectiveRecvCipher = none ∧
      completeAff 3 [(1, true)] [false, false, true] = [false, true, true] := by
  decide

-- Executable round-trip check for `stringOTRoutedNetPort` query decoder on outer and sub-session
-- queries.
example :
    (match stringOTRoutedNetPort.queryDecoder.decode
        (stringOTRoutedNetPort.query (.inr (.outer .readCipher))) with
      | .inr (.outer .readCipher) => true
      | _ => false) = true ∧
    (match stringOTRoutedNetPort.queryDecoder.decode
        (stringOTRoutedNetPort.query (.inr (.sub 3 (.inr .deliver)))) with
      | .inr (.sub 3 (.inr .deliver)) => true
      | _ => false) = true := by
  decide +kernel

end CslibFrontierTests.Crypto.UCStringOTSimWord
