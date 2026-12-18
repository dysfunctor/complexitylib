/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Crypto.Protocols.UC.Constructions.JointStateSignature
import CslibFrontier.Crypto.Protocols.UC.Constructions.JointStateSignature.Concrete
import CslibFrontier.Crypto.Protocols.UC.Constructions.JointStateSignature.Realize
import CslibFrontier.Tactic.PPT

set_option linter.privateModule false

/-!
# UC joint-state signature and PPT tests
-/

/-! ## Tests for the joint-state signature construction -/

section

namespace Cslib.Crypto.Protocols.UC.JointStateSignatureTests

/-! ### Tags -/

/-- A tag is the session index in unary, the separator `false`, and the message. -/
example : tagSession (1 : Fin 3) [true] = [true, false, true] := rfl

/-- A tag is read back. -/
example : untagSession (m := 3) [true, false, true] = some (1, [true]) := rfl

/-- A word that names a session beyond the number of sessions is not a tagged message. -/
example : untagSession (m := 2) [true, true, false, true] = none := rfl

/-- A word without the separator is not a tagged message. -/
example : untagSession (m := 2) [true] = none := rfl

/-- A message is tagged differently in different sessions. -/
example (msg : List Bool) : tagSession (0 : Fin 2) msg ≠ tagSession (1 : Fin 2) msg :=
  fun h => absurd (tagSession_injective h).1 (by decide)

/-! ### The shared key reaches every session

The adversary schedules the signer's key requests with `JucNetQ.key` and registers the key
`[true]` with the shared functionality. -/

/-- The signer of the first session that asks for a key obtains the key that the adversary
registers with the shared functionality. -/
example :
    (jucRealParty (m := 2) ∅ 0 ⟨0, .pollKey⟩
      (jucRealNet ∅ (.inr (.inl (.key 0)))
        (jucRealNet ∅ (.inr (.inr (.inr (.deliverKeyGen [true]))))
          (jucRealNet ∅ (.inr (.inl (.key 0)))
            (jucRealParty ∅ 0 ⟨0, .keyGen⟩
              (({} : JucState 2), { signerCorrupt := false })).2).2).2).2).1 =
      some (.key [true]) :=
  rfl

/-- A later session obtains the same key from the shared functionality, with no new key
generation: here the shared key `[true]` is registered already. -/
example :
    (jucRealParty (m := 2) ∅ 0 ⟨1, .pollKey⟩
      (jucRealNet ∅ (.inr (.inl (.key 1)))
        (jucRealParty ∅ 0 ⟨1, .keyGen⟩
          (({} : JucState 2), { signerCorrupt := false, vk := some [true] })).2).2).1 =
      some (.key [true]) :=
  rfl

/-- Until the adversary schedules the request, the session has no key. -/
example :
    (jucRealParty (m := 2) ∅ 0 ⟨1, .pollKey⟩
      (jucRealParty ∅ 0 ⟨1, .keyGen⟩
        (({} : JucState 2), { signerCorrupt := false, vk := some [true] })).2).1 = none :=
  rfl

/-- On the same scheduling query, the simulator delivers the key of its shared copy to the copy
of the session. -/
example :
    (match jucIdealNet (m := 2) ∅ (.inr (.inl (.key 1)))
        (({ signerCorrupt := false, vk := some [true] } : SigState),
          (jucMultiInput 0 ⟨1, .keyGen⟩
            ({ secParam := 0, corrupted := ∅, sessions := fun _ => none } :
              MultiSessionState 2 (Fin 2) SigState)).2) with
      | (_, _, t) => (jucMultiInput 0 ⟨1, .pollKey⟩ t).1) =
      some (.key [true]) :=
  rfl

/-! ### A signature of one session does not verify in another

The shared functionality has the key `[true]` and has delivered the signature `[false]` on the
message `[true, true]` of session `0`, that is, on `tagSession 0 [true, true]`. The verifier of a
session asks for the verification of that signature on that message, the adversary schedules the
request and proposes a verdict to the shared functionality, and the verifier polls. -/

/-- In session `0` the signature is accepted, even if the adversary proposes to reject it. -/
example :
    (jucRealParty (m := 2) ∅ 1 ⟨0, .pollVerify⟩
      (jucRealNet ∅ (.inr (.inr (.inr (.deliverVerify false))))
        (jucRealNet ∅ (.inr (.inl (.submit 1 0)))
          (jucRealParty ∅ 1 ⟨0, .verify [true] [true, true] [false]⟩
            (({} : JucState 2),
              { signerCorrupt := false, vk := some [true],
                signedPairs := [([false], tagSession (0 : Fin 2) [true, true])] })).2).2).2).1 =
      some (.verified true) :=
  rfl

/-- In session `1` the same signature on the same message is rejected, even if the adversary
proposes to accept it: the signer is honest and has signed nothing in session `1`. -/
example :
    (jucRealParty (m := 2) ∅ 1 ⟨1, .pollVerify⟩
      (jucRealNet ∅ (.inr (.inr (.inr (.deliverVerify true))))
        (jucRealNet ∅ (.inr (.inl (.submit 1 1)))
          (jucRealParty ∅ 1 ⟨1, .verify [true] [true, true] [false]⟩
            (({} : JucState 2),
              { signerCorrupt := false, vk := some [true],
                signedPairs := [([false], tagSession (0 : Fin 2) [true, true])] })).2).2).2).1 =
      some (.verified false) :=
  rfl

/-- With a corrupted signer nothing is promised: the adversary's proposal decides in session
`1`. -/
example :
    (jucRealParty (m := 2) {0} 1 ⟨1, .pollVerify⟩
      (jucRealNet {0} (.inr (.inr (.inr (.deliverVerify true))))
        (jucRealNet {0} (.inr (.inl (.submit 1 1)))
          (jucRealParty {0} 1 ⟨1, .verify [true] [true, true] [false]⟩
            (({} : JucState 2),
              { signerCorrupt := true, vk := some [true],
                signedPairs := [([false], tagSession (0 : Fin 2) [true, true])] })).2).2).2).1 =
      some (.verified true) :=
  rfl

/-- The multi-session functionality with the simulator rejects in session `1` as well: the
simulator passes the verdict of its shared copy on, and the copy of session `1`, in which nothing
was signed, rejects by its own rule. -/
example :
    (match jucIdealNet (m := 2) ∅ (.inr (.inr (.inr (.deliverVerify true))))
        (jucIdealNet ∅ (.inr (.inl (.submit 1 1)))
          (({ signerCorrupt := false, vk := some [true],
              signedPairs := [([false], tagSession (0 : Fin 2) [true, true])] } : SigState),
            (jucMultiInput 1 ⟨1, .verify [true] [true, true] [false]⟩
              ({ secParam := 0, corrupted := ∅,
                 sessions := fun j => some
                   (if j = 0 then
                     { signerCorrupt := false, vk := some [true],
                       signedPairs := [([false], [true, true])] }
                   else { signerCorrupt := false, vk := some [true] }) } :
                MultiSessionState 2 (Fin 2) SigState)).2)).2 with
      | (_, _, t) => (jucMultiInput 1 ⟨1, .pollVerify⟩ t).1) =
      some (.verified false) :=
  rfl

/-- The multi-session functionality with the simulator accepts in session `0`, even if the
adversary proposes to reject. -/
example :
    (match jucIdealNet (m := 2) ∅ (.inr (.inr (.inr (.deliverVerify false))))
        (jucIdealNet ∅ (.inr (.inl (.submit 1 0)))
          (({ signerCorrupt := false, vk := some [true],
              signedPairs := [([false], tagSession (0 : Fin 2) [true, true])] } : SigState),
            (jucMultiInput 1 ⟨0, .verify [true] [true, true] [false]⟩
              ({ secParam := 0, corrupted := ∅,
                 sessions := fun j => some
                   (if j = 0 then
                     { signerCorrupt := false, vk := some [true],
                       signedPairs := [([false], [true, true])] }
                   else { signerCorrupt := false, vk := some [true] }) } :
                MultiSessionState 2 (Fin 2) SigState)).2)).2 with
      | (_, _, t) => (jucMultiInput 1 ⟨0, .pollVerify⟩ t).1) =
      some (.verified true) :=
  rfl

/-! ### What the simulator forwards -/

/-- The simulator passes the verdict of its shared copy on to the copy of the session named by
the tag. Here the request is for session `1` and the adversary proposes to accept; the shared
copy rejects, because the honest signer signed the message in session `0` only. -/
example :
    jucForward (m := 2) ∅
        { signerCorrupt := false, vk := some [true],
          signedPairs := [([false], tagSession (0 : Fin 2) [true, true])],
          pendingVerify := some ([true], tagSession (1 : Fin 2) [true, true], [false]) }
        (.inr (.deliverVerify true)) =
      some ⟨1, .deliverVerify false⟩ :=
  rfl

/-- A signature that the shared copy accepts for an honest signer goes to the copy of the
session named by the tag of the signed message. -/
example :
    jucForward (m := 2) ∅
        { signerCorrupt := false, vk := some [true],
          pendingSign := some (tagSession (1 : Fin 2) [true, true]) }
        (.inr (.deliverSign [false])) =
      some ⟨1, .deliverSign [false]⟩ :=
  rfl

/-- A signature that the shared copy refuses, because it rejected the same triple before, is not
forwarded. -/
example :
    jucForward (m := 2) ∅
        { signerCorrupt := false, vk := some [true],
          pendingSign := some (tagSession (1 : Fin 2) [true, true]),
          verifyTable := [(false, [true], tagSession (1 : Fin 2) [true, true], [false])] }
        (.inr (.deliverSign [false])) =
      none :=
  rfl

/-- For a corrupted signer the simulator forwards no signature: the adversary acts for the signer
in every session itself. -/
example :
    jucForward (m := 2) {0}
        { signerCorrupt := true, vk := some [true],
          pendingSign := some (tagSession (1 : Fin 2) [true, true]) }
        (.inr (.deliverSign [false])) =
      none :=
  rfl

/-! ### Honest and corrupted signer on the routed port of the shared functionality -/

/-- A corrupted signer reaches the shared functionality directly and can ask for a signature on
any word, tagged or not. -/
example :
    (match jucRealNet (m := 2) {0} (.inr (.inr (.inl (0, .sign [true]))))
        (({} : JucState 2), { signerCorrupt := true, vk := some [true] }) with
      | (_, _, e) => e.pendingSign) =
      some [true] :=
  rfl

/-- The direct input of an honest signer is refused. -/
example :
    (match jucRealNet (m := 2) ∅ (.inr (.inr (.inl (0, .sign [true]))))
        (({} : JucState 2), { signerCorrupt := false, vk := some [true] }) with
      | (_, _, e) => e.pendingSign) =
      none :=
  rfl

/-! ### End-to-end execution of `jucSigProtocol` and `jucSigSim`

From the initial state with two sessions and no corrupted parties, the environment drives key
generation for session `0`, signs `[true, true]` in session `0`, and verifies the resulting
signature in session `0` (adversary proposes `false`, accepted by completeness) and in session `1`
(adversary proposes `true`, rejected by cross-session isolation). Both the real execution of
`jucSigProtocol 2` with the dummy adversary and the ideal execution of
`(fsig.multiSession (Fin 2)).toProtocol` with `jucSigSim 2` evaluate to `PMF.pure true`. -/

/-- The environment driving the end-to-end keyGen, sign, and cross-session verify scenario. -/
def endToEndEnv :
    Environment 2 (SubSessionInput (Fin 2) SigInput) SigOutput (JucRoutedQ 2) JucRoutedR :=
  fun _ _ => do
    let _ ← queryParty 0 ⟨0, .keyGen⟩
    let _ ← queryAdv (.inr (.inl (.key 0)))
    let _ ← queryAdv (.inr (.inr (.inr (.deliverKeyGen [true]))))
    let _ ← queryAdv (.inr (.inl (.key 0)))
    let k0 ← queryParty 0 ⟨0, .pollKey⟩
    let _ ← queryParty 0 ⟨0, .sign [true, true]⟩
    let _ ← queryAdv (.inr (.inl (.submit 0 0)))
    let _ ← queryAdv (.inr (.inr (.inr (.deliverSign [false]))))
    let s0 ← queryParty 0 ⟨0, .pollSign⟩
    let _ ← queryParty 1 ⟨0, .verify [true] [true, true] [false]⟩
    let _ ← queryAdv (.inr (.inl (.submit 1 0)))
    let _ ← queryAdv (.inr (.inr (.inr (.deliverVerify false))))
    let v0 ← queryParty 1 ⟨0, .pollVerify⟩
    let _ ← queryParty 1 ⟨1, .verify [true] [true, true] [false]⟩
    let _ ← queryAdv (.inr (.inl (.submit 1 1)))
    let _ ← queryAdv (.inr (.inr (.inr (.deliverVerify true))))
    let v1 ← queryParty 1 ⟨1, .pollVerify⟩
    return decide (k0 = some (.key [true]) ∧ s0 = some (.signature [false]) ∧
      v0 = some (.verified true) ∧ v1 = some (.verified false))

private theorem jucSide_eq {a b : JucSide 2} (hs : ∀ j, a.slots j = b.slots j)
    (ha : a.active = b.active) : a = b := by
  cases a; cases b; congr 1; funext j; exact hs j

private theorem jucState_eq {a b : JucState 2}
    (hs : ∀ i j, (a.side i).slots j = (b.side i).slots j)
    (ha : ∀ i, (a.side i).active = (b.side i).active)
    (hk : ∀ j, a.keys j = b.keys j) : a = b := by
  cases a; cases b; congr 1
  · funext i; exact jucSide_eq (hs i) (ha i)
  · funext j; exact hk j

/-- Running `exec (jucSigProtocol 2) (dummyAdversary 2 _ _) ∅ endToEndEnv 0 []` from the initial
state outputs `PMF.pure true`. -/
private theorem endToEnd_real_eval :
    (exec (jucSigProtocol 2) (dummyAdversary 2 _ _) ∅ endToEndEnv 0 []).eval = PMF.pure true := by
  rw [exec_dummyAdversary]
  have stepIn : ∀ (i : Fin 2) (req : SubSessionInput (Fin 2) SigInput)
      {st : JucState 2 × SigState}
      {k : Option SigOutput →
        ProbOracleComp
          (protocolSpec 2 (SubSessionInput (Fin 2) SigInput) SigOutput (JucRoutedQ 2) JucRoutedR)
          Bool},
      (jucRealMachine 2 0 ∅).runFrom (queryParty i req >>= k) st =
        (jucRealMachine 2 0 ∅).runFrom
          (k (jucRealParty ∅ i req st).1) (jucRealParty ∅ i req st).2 := by
    intro i req ⟨s, e⟩ k
    erw [Machine.runFrom_bind, Machine.runFrom_query,
      jucRealMachine_handle_inl_of_notMem 2 0 ∅ (Finset.notMem_empty i) req s e, pure_bind]
  have stepNet : ∀ (q : JucRoutedQ 2) {st : JucState 2 × SigState}
      {k : JucRoutedR →
        ProbOracleComp
          (protocolSpec 2 (SubSessionInput (Fin 2) SigInput) SigOutput (JucRoutedQ 2) JucRoutedR)
          Bool},
      (jucRealMachine 2 0 ∅).runFrom (queryAdv q >>= k) st =
        (jucRealMachine 2 0 ∅).runFrom
          (k (jucRealNet ∅ q st).1) (jucRealNet ∅ q st).2 := by
    intro q ⟨s, e⟩ k
    erw [Machine.runFrom_bind, Machine.runFrom_query,
      jucRealMachine_handle_net 2 0 ∅ q s e, pure_bind]
  let st0 : JucState 2 × SigState := ({}, { signerCorrupt := false })
  let st1 : JucState 2 × SigState :=
    ({ side := fun _ => {}, keys := fun j => if j = 0 then some [true] else none },
      { signerCorrupt := false, vk := some [true] })
  let st2 : JucState 2 × SigState :=
    ({ side := fun i => if i = 0 then
          { slots := fun j => if j = 0 then { sigOut := some [false] } else {} }
        else {}
       keys := fun j => if j = 0 then some [true] else none },
      { signerCorrupt := false, vk := some [true],
        sigOut := some [false],
        signedPairs := [([false], tagSession (0 : Fin 2) [true, true])] })
  let st3 : JucState 2 × SigState :=
    ({ side := fun i => if i = 0 then
          { slots := fun j => if j = 0 then { sigOut := some [false] } else {} }
        else
          { slots := fun j => if j = 0 then { verifyOut := some true } else {} }
       keys := fun j => if j = 0 then some [true] else none },
      { signerCorrupt := false, vk := some [true],
        sigOut := some [false],
        verifyOut := some true,
        signedPairs := [([false], tagSession (0 : Fin 2) [true, true])] })
  have hk0 : (jucRealParty ∅ 0 ⟨0, .pollKey⟩
      (jucRealNet ∅ (.inr (.inl (.key 0)))
        (jucRealNet ∅ (.inr (.inr (.inr (.deliverKeyGen [true]))))
          (jucRealNet ∅ (.inr (.inl (.key 0)))
            (jucRealParty ∅ 0 ⟨0, .keyGen⟩ st0).2).2).2).2).1 = some (.key [true]) := rfl
  have hst1 : (jucRealParty ∅ 0 ⟨0, .pollKey⟩
      (jucRealNet ∅ (.inr (.inl (.key 0)))
        (jucRealNet ∅ (.inr (.inr (.inr (.deliverKeyGen [true]))))
          (jucRealNet ∅ (.inr (.inl (.key 0)))
            (jucRealParty ∅ 0 ⟨0, .keyGen⟩ st0).2).2).2).2).2 = st1 :=
    Prod.ext (jucState_eq (fun i j => by fin_cases i <;> fin_cases j <;> rfl)
      (fun i => by fin_cases i <;> rfl) (fun j => by fin_cases j <;> rfl)) rfl
  have hs0 : (jucRealParty ∅ 0 ⟨0, .pollSign⟩
      (jucRealNet ∅ (.inr (.inr (.inr (.deliverSign [false]))))
        (jucRealNet ∅ (.inr (.inl (.submit 0 0)))
          (jucRealParty ∅ 0 ⟨0, .sign [true, true]⟩ st1).2).2).2).1 =
      some (.signature [false]) := rfl
  have hst2 : (jucRealParty ∅ 0 ⟨0, .pollSign⟩
      (jucRealNet ∅ (.inr (.inr (.inr (.deliverSign [false]))))
        (jucRealNet ∅ (.inr (.inl (.submit 0 0)))
          (jucRealParty ∅ 0 ⟨0, .sign [true, true]⟩ st1).2).2).2).2 = st2 :=
    Prod.ext (jucState_eq (fun i j => by fin_cases i <;> fin_cases j <;> rfl)
      (fun i => by fin_cases i <;> rfl) (fun j => by fin_cases j <;> rfl)) rfl
  have hv0 : (jucRealParty ∅ 1 ⟨0, .pollVerify⟩
      (jucRealNet ∅ (.inr (.inr (.inr (.deliverVerify false))))
        (jucRealNet ∅ (.inr (.inl (.submit 1 0)))
          (jucRealParty ∅ 1 ⟨0, .verify [true] [true, true] [false]⟩ st2).2).2).2).1 =
      some (.verified true) := rfl
  have hst3 : (jucRealParty ∅ 1 ⟨0, .pollVerify⟩
      (jucRealNet ∅ (.inr (.inr (.inr (.deliverVerify false))))
        (jucRealNet ∅ (.inr (.inl (.submit 1 0)))
          (jucRealParty ∅ 1 ⟨0, .verify [true] [true, true] [false]⟩ st2).2).2).2).2 = st3 :=
    Prod.ext (jucState_eq (fun i j => by fin_cases i <;> fin_cases j <;> rfl)
      (fun i => by fin_cases i <;> rfl) (fun j => by fin_cases j <;> rfl)) rfl
  have hv1 : (jucRealParty ∅ 1 ⟨1, .pollVerify⟩
      (jucRealNet ∅ (.inr (.inr (.inr (.deliverVerify true))))
        (jucRealNet ∅ (.inr (.inl (.submit 1 1)))
          (jucRealParty ∅ 1 ⟨1, .verify [true] [true, true] [false]⟩ st3).2).2).2).1 =
      some (.verified false) := rfl
  have hlink : ∀ (p : ProbOracleComp
      (protocolSpec 2 (SubSessionInput (Fin 2) SigInput) SigOutput (JucRoutedQ 2) JucRoutedR)
      Bool),
      (jucRealMachine 2 0 ∅).link p = Prod.fst <$> (jucRealMachine 2 0 ∅).runFrom p st0 :=
    fun _ => rfl
  have hval : Prod.fst <$> (jucRealMachine 2 0 ∅).runFrom (endToEndEnv 0 []) st0 = pure true := by
    dsimp only [endToEndEnv]
    erw [stepIn, stepNet, stepNet, stepNet, stepIn, hk0, hst1,
         stepIn, stepNet, stepNet, stepIn, hs0, hst2,
         stepIn, stepNet, stepNet, stepIn, hv0, hst3,
         stepIn, stepNet, stepNet, stepIn, hv1,
         Machine.runFrom_pure]
    rfl
  have hrun : (jucRealMachine 2 0 ∅).run (endToEndEnv 0 []) = pure true :=
    congrArg Machine.closeProgram ((hlink (endToEndEnv 0 [])).trans hval)
  rw [hrun]
  exact ProbComp.eval_pure true

/-- End-to-end real execution on `endToEndEnv` evaluates to `PMF.pure true`. -/
example :
    (exec (jucSigProtocol 2) (dummyAdversary 2 _ _) ∅ endToEndEnv 0 []).eval = PMF.pure true :=
  endToEnd_real_eval

/-- By `eval_exec_jucSig_eq`, the ideal execution of `(fsig.multiSession (Fin 2)).toProtocol` with
`jucSigSim 2` on `endToEndEnv` evaluates to `PMF.pure true` as well. -/
example :
    (exec (fsig.multiSession (Fin 2)).toProtocol (jucSigSim 2) ∅ endToEndEnv 0 []).eval =
      PMF.pure true :=
  (eval_exec_jucSig_eq 2 ∅ endToEndEnv 0 []).symm.trans endToEnd_real_eval

end Cslib.Crypto.Protocols.UC.JointStateSignatureTests

end

/-! ## Tests for the strict polynomial-time side of joint-state signatures

The words of the ports of `JointStateSignature/Ports.lean` at two sessions; the conditions of the
class `jucSigSource` for an adversary that is not the dummy adversary; and a strict
polynomial-time environment that runs the joint-state signature protocol in both sessions. The
output law of that environment is computed in both executions, and the three statements of
`JointStateSignature/Realize.lean` are applied to it.
-/

section

namespace Cslib.Crypto.Protocols.UC.JointStateSignaturePPTTests

open Turing.MultiTapeTM Cslib.Probability

/-- The word port with the single query `()` and the single reply `()`, both the empty word. -/
private def unitPort : WordPort Unit Unit where
  query := encUnit
  queryDecoder := Decoder.unit
  reply := encUnit
  replyDecoder := Decoder.unit

/-! ### Words of the ports at two sessions -/

/-- An input to a session carries the framed unary index of the session in front of the input. -/
example : (jucIOPort 2).query ⟨0, .keyGen⟩ = [false, false] ∧
    (jucIOPort 2).query ⟨1, .pollKey⟩ = [true, true, false, true, false] := ⟨rfl, rfl⟩

/-- A party input carries the index of the party and then the index of the session. -/
example : (jucPartyPort 2).query (1, ⟨0, .sign [true]⟩) =
    [true, true, false, false, true, true, false, true] := rfl

/-- Scheduling queries: `key j` has the tag `false` and `submit i j` the tag `true`; the reply is
the empty word. -/
example : (jucTickPort 2).query (.key 1) = [false, true, true, false] ∧
    (jucTickPort 2).query (.submit 1 0) = [true, true, true, false, false] ∧
    (jucTickPort 2).reply () = [] := ⟨rfl, rfl, rfl⟩

/-- A backdoor query carries the index of the copy that it addresses. -/
example : (jucBackPort 2).query ⟨1, .pollKeyGen⟩ = [true, true, false, false] ∧
    (jucBackPort 2).query ⟨0, .deliverSign [true]⟩ = [false, true, true, true, false, true] :=
  ⟨rfl, rfl⟩

/-- Behind routing: a scheduling query of the protocol, and a backdoor query to a copy. -/
example : (jucRealNetPort 2).query (.inr (.inl (.key 1))) =
      [true, false, false, true, true, false] ∧
    (jucIdealNetPort 2).query (.inr ⟨1, .pollKeyGen⟩) = [true, true, true, false, false] :=
  ⟨rfl, rfl⟩

/-- Replies: the answer to a scheduling query, and an absent output of a corrupted party. -/
example : (jucRealNetPort 2).reply (.inr (.inl ())) = [true, false] ∧
    (jucIdealNetPort 2).reply (.inl none) = [false] := ⟨rfl, rfl⟩

/-- Words are read back: the index of the party, the index of the session and the payload. -/
example : (jucPartyPort 2).queryDecoder.decode
      [true, true, false, false, true, true, false, true] = (1, ⟨0, .sign [true]⟩) ∧
    (jucTickPort 2).queryDecoder.decode [true, true, true, false, false] = .submit 1 0 ∧
    (jucBackPort 2).queryDecoder.decode [true, true, false, false] = ⟨1, .pollKeyGen⟩ ∧
    (jucRealNetPort 2).replyDecoder.decode [true, false] = .inr (.inl ()) := ⟨rfl, rfl, rfl, rfl⟩

/-- Decoders are total. The empty word decodes to the first query of each port, and a session
index that is out of range is reduced: the unary index `3` names the session `1`. -/
example : (jucTickPort 2).queryDecoder.decode [] = .key 0 ∧
    (jucBackPort 2).queryDecoder.decode [] = ⟨0, .pollKeyGen⟩ ∧
    (jucRealNetPort 2).queryDecoder.decode [] = .inl (0, ⟨0, .keyGen⟩) ∧
    (jucIdealNetPort 2).queryDecoder.decode [] = .inl (0, ⟨0, .keyGen⟩) ∧
    (jucTickPort 2).queryDecoder.decode
      [false, true, true, true, true, true, true, false] = .key 1 := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Reply words with missing or trailing bits. -/
example : (jucRealNetPort 2).replyDecoder.decode [] = .inl none ∧
    (jucIdealNetPort 2).replyDecoder.decode [true, true, true, true] = .inr .ack := ⟨rfl, rfl⟩

/-- The `enc_structure` simulator state codec keeps the framed slots-and-ledger tuple layout on
every state. -/
example (s : SigState) :
    jucSigSimCodec.enc s =
      encProd
        (encProd encBool (encProd (encSilentOption encBits) (encProd (encSilentOption encBits)
          (encProd (encSilentOption (encProd encBits (encProd encBits encBits)))
            (encSilentOption encBool)))))
        (encProd encBool (encProd (encSilentOption encBits)
          (encProd (encList (encProd encBits encBits))
            (encList (encProd encBool (encProd encBits (encProd encBits encBits)))))))
        ((s.keyGenPending, s.pendingSign, s.sigOut, s.pendingVerify, s.verifyOut),
          (s.signerCorrupt, s.vk, s.signedPairs, s.verifyTable)) :=
  jucSigSimCodec_enc s

/-! ### An adversary that is not the dummy adversary -/

/-- A concrete adversary other than the dummy adversary meets both conditions of the class
`jucSigSource`, with no assumption. Its control port carries no information (`unitPort`). On
every request it sends the scheduling query `key 0` to the network of the protocol, discards the
reply and answers `()`; it keeps no state.

Strict polynomial time is shown by a certificate built here: the state word is empty, an
activation is one lowered call, and the growth bound is `0`, which does not depend on the reply
bound. The request that the adversary sends has four bits, so the cost of an activation is `5`.
The composed simulator is then strict polynomial time (`isPPT_compSim_jucSigSim`) and simulates
the adversary on every strict polynomial-time environment (`jucSig_admissible_witness`). -/
example
    (A : ExecAdversary 2 (SubSessionInput (Fin 2) SigInput) SigOutput
      (JucNetQ 2 ⊕ RoutedNetQ 2 SigInput SigBackQ) (Unit ⊕ RoutedNetR SigOutput SigBackR)
      Unit Unit)
    (hA : A = fun _ _ =>
      { State := PUnit
        init := pure PUnit.unit
        handle := fun _ => StateT.lift do
          let _ ← ProbOracleComp.query (Sum.inr (Sum.inl (JucNetQ.key 0)))
          pure () }) :
    (jucSigSource 2 unitPort).Eligible unitPort A ∧
      (jucSigTarget 2 Unit Unit).Eligible unitPort (compSim (jucSigSim 2) A) ∧
      ∀ (C : Finset (Fin 2))
        (Z : Environment 2 (SubSessionInput (Fin 2) SigInput) SigOutput Unit Unit),
        Z.IsPPT (jucPartyPort 2) unitPort →
          Computational.Close (exec (jucSigProtocol 2) A C Z)
            (exec (fsig.multiSession (Fin 2)).toProtocol (compSim (jucSigSim 2) A) C Z) := by
  have hadm : JucSigAdversaryAdmissible 2 unitPort A := by
    subst hA
    refine ⟨⟨{ codec := fun _ _ => punitWordCodec
               init := ?_
               handle := ?_
               normalize := ComputableInPolyTime.const
                 (encIn := encProd (encPPTParam 2) encBits) (encOut := encBits) []
               growth := fun _ _ => 0
               growth_poly := PolyBounded.const 0
               preserve := ?_ }, fun _ _ _ => le_rfl⟩, 5, 0, fun κ C q s => ?_⟩
    · change IsPPTOn (encPPTParam 2) encBits (fun _ => pure [])
      exact (ComputableInPolyTime.const (encIn := encPPTParam 2) (encOut := encBits) []).isPPTOn
    · have hcall : IsOraclePPTOn (Operation := Unit)
          (encHandlerCall (encPPTParam 2) (encFinite Unit) encBits) encBits
          (fun x : PPTParam 2 × (Unit × List Bool) × List Bool =>
            (WordInterface.net (jucRealNetPort 2)).reply (Sum.inr (Sum.inl (JucNetQ.key 0))) <$>
              ProbOracleComp.lowerWith (WordInterface.net (jucRealNetPort 2)) x.1.replyBound
                (ProbOracleComp.query (Sum.inr (Sum.inl (JucNetQ.key 0))))) := by
        refine (WordInterface.net (jucRealNetPort 2)).isOraclePPTOn_lowerWith_query
          (query := fun _ : PPTParam 2 × (Unit × List Bool) × List Bool =>
            Sum.inr (Sum.inl (JucNetQ.key 0)))
          (limit := fun x => x.1.replyBound) (.const _) (.const _) ?_
        unfold encHandlerCall
        fun_prop
      have hpair := hcall.map (ComputableInPolyTime.const (encIn := encBits)
        (encOut := encProd encBits encBits) (([], []) : List Bool × List Bool))
      refine hpair.congr fun x State oracle s => ?_
      simp only [wordHandle, punitWordCodec, StateT.run, StateT.lift, ProbOracleComp.lowerWith,
        ProbOracleComp.simulate_bind, ProbOracleComp.simulate_pure, map_eq_bind_pure_comp,
        bind_assoc, pure_bind, Function.comp_apply]
      rfl
    · intro p request s result hresult
      dsimp only [wordHandle] at hresult
      rw [OracleComp.mem_supportWith_map_iff] at hresult
      rcases hresult with ⟨x, _, rfl⟩
      exact Nat.le_refl 0
    · refine OracleComp.IsCostBounded.mono
        (OracleComp.IsCostBounded.bind
          (OracleComp.IsCostBounded.bind
            (OracleComp.IsCostBounded.query (Sum.inr (Sum.inr (Sum.inl (JucNetQ.key 0)))))
            fun _ => OracleComp.IsCostBounded.pure () 0)
          fun a => OracleComp.IsCostBounded.pure (a, s) 0) ?_
      rw [Nat.pow_zero]
      decide
  have helig : (jucSigSource 2 unitPort).Eligible unitPort A := by
    obtain ⟨a, -⟩ := hadm.steady
    exact ⟨⟨a⟩, hadm⟩
  exact ⟨helig, ⟨isPPT_compSim_jucSigSim 2 hadm, trivial⟩,
    fun C Z hZ => (jucSig_admissible_witness 2 unitPort A helig).close C Z ⟨hZ, trivial⟩⟩

/-! ### A run of the protocol in two sessions -/

/-- An environment that runs the protocol in both sessions, with both parties honest. It gives
the verifier `1` a verification request in the session `0` and one in the session `1`, both for
the same key, message and signature. It has the verifier pass the request of the session `0` on
to the shared copy of `fsig` (`submit 1 0`) and answers it on the backdoor of that copy with the
verdict `false`; then it does the same for the session `1` (`submit 1 1`) with the verdict
`true`. Finally it polls the verifier in both sessions, and it outputs `true` exactly when the
session `0` reports the verdict `false` and the session `1` the verdict `true`.

The shared copy answers one verification request at a time, so the second request is passed on
only after the first verdict was delivered. No key is registered, so the shared copy takes the
proposed verdict unless it recorded one for the same request. The two requests reach it with the
tags of their sessions and are therefore different requests: the verdict `false` recorded for the
session `0` does not decide the request of the session `1`. -/
def twoSessionEnv :
    Environment 2 (SubSessionInput (Fin 2) SigInput) SigOutput (JucRoutedQ 2) JucRoutedR :=
  fun _ _ => do
    let _ ← ProbOracleComp.query (Sum.inl (1, ⟨0, SigInput.verify [] [true] []⟩))
    let _ ← ProbOracleComp.query (Sum.inl (1, ⟨1, SigInput.verify [] [true] []⟩))
    let _ ← ProbOracleComp.query (Sum.inr (Sum.inr (Sum.inl (JucNetQ.submit 1 0))))
    let _ ← ProbOracleComp.query
      (Sum.inr (Sum.inr (Sum.inr (Sum.inr (SigBackQ.deliverVerify false)))))
    let _ ← ProbOracleComp.query (Sum.inr (Sum.inr (Sum.inl (JucNetQ.submit 1 1))))
    let _ ← ProbOracleComp.query
      (Sum.inr (Sum.inr (Sum.inr (Sum.inr (SigBackQ.deliverVerify true)))))
    let r₀ : Option SigOutput ← ProbOracleComp.query (Sum.inl (1, ⟨0, SigInput.pollVerify⟩))
    let r₁ : Option SigOutput ← ProbOracleComp.query (Sum.inl (1, ⟨1, SigInput.pollVerify⟩))
    return decide ((r₀, r₁) =
      (some (SigOutput.verified false), some (SigOutput.verified true)))

/-- One call of a program to a machine whose activation returns `res`: the run continues with the
reply and from the state of `res`. -/
private theorem fst_runFrom_query {ιI ιE : Type} {I : ιI → Type} {E : ιE → Type} {α : Type}
    (M : Machine I E) (q : ιE) (next : E q → ProbOracleComp E α) (x : M.State)
    {res : E q × M.State} (h : (M.handle q).run x = pure res) :
    Prod.fst <$> M.runFrom (ProbOracleComp.query q >>= next) x =
      Prod.fst <$> M.runFrom (next res.1) res.2 :=
  congrArg (Prod.fst <$> ·) ((Machine.runFrom_bind M _ next x).trans
    ((congrArg (· >>= fun y => M.runFrom (next y.1) y.2)
      ((Machine.runFrom_query M q x).trans h)).trans (pure_bind _ _)))

/-- A program that returns a value runs to that value. -/
private theorem fst_runFrom_pure {ιI ιE : Type} {I : ιI → Type} {E : ιE → Type} {α : Type}
    (M : Machine I E) (x : M.State) {a b : α} (h : a = b) :
    Prod.fst <$> M.runFrom (pure a) x = pure b := by
  subst h
  simp only [Machine.runFrom_pure, map_pure]

/-- An input to an honest party, as a step of the run of the protocol machine with no corrupted
party: the reply and the next state are those of `jucRealParty`. -/
private theorem fst_runFrom_party {α : Type} (κ : ℕ) (i : Fin 2)
    (req : SubSessionInput (Fin 2) SigInput)
    (next : Option SigOutput → ProbOracleComp
      (protocolSpec 2 (SubSessionInput (Fin 2) SigInput) SigOutput (JucRoutedQ 2) JucRoutedR) α)
    (x : JucState 2 × SigState) :
    Prod.fst <$> (jucRealMachine 2 κ ∅).runFrom
        (ProbOracleComp.query (Sum.inl (i, req)) >>= next) x =
      Prod.fst <$> (jucRealMachine 2 κ ∅).runFrom (next (jucRealParty ∅ i req x).1)
        (jucRealParty ∅ i req x).2 := by
  obtain ⟨s, e⟩ := x
  exact fst_runFrom_query (jucRealMachine 2 κ ∅) (Sum.inl (i, req)) next (s, e)
    (jucRealMachine_handle_inl_of_notMem 2 κ ∅ (Finset.notMem_empty i) req s e)

/-- A network query, as a step of the run of the protocol machine with no corrupted party: the
reply and the next state are those of `jucRealNet`. -/
private theorem fst_runFrom_net {α : Type} (κ : ℕ) (q : JucRoutedQ 2)
    (next : JucRoutedR → ProbOracleComp
      (protocolSpec 2 (SubSessionInput (Fin 2) SigInput) SigOutput (JucRoutedQ 2) JucRoutedR) α)
    (x : JucState 2 × SigState) :
    Prod.fst <$> (jucRealMachine 2 κ ∅).runFrom (ProbOracleComp.query (Sum.inr q) >>= next) x =
      Prod.fst <$> (jucRealMachine 2 κ ∅).runFrom (next (jucRealNet ∅ q x).1)
        (jucRealNet ∅ q x).2 := by
  obtain ⟨s, e⟩ := x
  exact fst_runFrom_query (jucRealMachine 2 κ ∅) (Sum.inr q) next (s, e)
    (jucRealMachine_handle_net 2 κ ∅ q s e)

/-- The output law of an execution of the protocol with the dummy adversary and no corrupted
party, from the result of the run of the environment against the protocol machine, started in
the initial states of the protocol and of the shared copy of `fsig`. -/
private theorem eval_exec_of_runFrom
    (Z : Environment 2 (SubSessionInput (Fin 2) SigInput) SigOutput (JucRoutedQ 2) JucRoutedR)
    (κ : ℕ) (z : List Bool) {b : Bool}
    (h : Prod.fst <$> (jucRealMachine 2 κ ∅).runFrom (Z κ z)
      (({} : JucState 2),
        ({ signerCorrupt := decide ((0 : Fin 2) ∈ (∅ : Finset (Fin 2))) } : SigState)) =
      pure b) :
    (exec (jucSigProtocol 2) (dummyAdversary 2 _ _) ∅ Z κ z).eval = PMF.pure b := by
  have hlink : (jucRealMachine 2 κ ∅).link (Z κ z) = pure b := h
  rw [exec_dummyAdversary]
  change (Machine.closeProgram ((jucRealMachine 2 κ ∅).link (Z κ z))).eval = _
  rw [hlink, Machine.closeProgram_pure, ProbComp.eval_pure]

/-- **The output of the run is `true` in both executions**, at every security parameter and on
every input: in the execution of `jucSigProtocol 2` with the dummy adversary, and in the
execution of the multi-session functionality with the simulator `jucSigSim 2`.

The first law is computed. The execution with the dummy adversary is the run of the environment
against the protocol machine (`exec_dummyAdversary`), each of the eight calls is one activation
(`jucRealMachine_handle_inl_of_notMem`, `jucRealMachine_handle_net`), and the output after the
last call is a closed Boolean term, which reduces to `true`. The second law follows from the
equality of the two executions (`eval_exec_jucSig_eq`). -/
example (κ : ℕ) (z : List Bool) :
    (exec (jucSigProtocol 2) (dummyAdversary 2 _ _) ∅ twoSessionEnv κ z).eval = PMF.pure true ∧
      (exec (fsig.multiSession (Fin 2)).toProtocol (jucSigSim 2) ∅ twoSessionEnv κ z).eval =
        PMF.pure true := by
  have hrun : Prod.fst <$> (jucRealMachine 2 κ ∅).runFrom (twoSessionEnv κ z)
      (({} : JucState 2),
        ({ signerCorrupt := decide ((0 : Fin 2) ∈ (∅ : Finset (Fin 2))) } : SigState)) =
      pure true := by
    unfold twoSessionEnv
    refine (fst_runFrom_party κ 1 ⟨0, SigInput.verify [] [true] []⟩ _ _).trans ?_
    refine (fst_runFrom_party κ 1 ⟨1, SigInput.verify [] [true] []⟩ _ _).trans ?_
    refine (fst_runFrom_net κ (Sum.inr (Sum.inl (JucNetQ.submit 1 0))) _ _).trans ?_
    refine (fst_runFrom_net κ
      (Sum.inr (Sum.inr (Sum.inr (SigBackQ.deliverVerify false)))) _ _).trans ?_
    refine (fst_runFrom_net κ (Sum.inr (Sum.inl (JucNetQ.submit 1 1))) _ _).trans ?_
    refine (fst_runFrom_net κ
      (Sum.inr (Sum.inr (Sum.inr (SigBackQ.deliverVerify true)))) _ _).trans ?_
    refine (fst_runFrom_party κ 1 ⟨0, SigInput.pollVerify⟩ _ _).trans ?_
    refine (fst_runFrom_party κ 1 ⟨1, SigInput.pollVerify⟩ _ _).trans ?_
    exact fst_runFrom_pure _ _ rfl
  have hreal := eval_exec_of_runFrom twoSessionEnv κ z hrun
  exact ⟨hreal, (eval_exec_jucSig_eq 2 ∅ twoSessionEnv κ z).symm.trans hreal⟩

/-- The environment `twoSessionEnv` is an accepted test of the class `jucSigSource` against the
dummy adversary, and the three statements hold on it.

The environment is strict polynomial time: it makes eight calls, reads each reply up to the reply
bound, and compares the last two. The dummy adversary meets both conditions of the class. This is
all that an accepted test asks. The execution of the protocol is therefore close to the execution
of the multi-session functionality with `jucSigSim 2` (`jucSig_dummy_witness`), with that
simulator composed with the dummy adversary (`jucSig_admissible_witness`), and with the simulator
that `jucSig_emulatesOn_admissible` gives for the dummy adversary, which is in the class
`jucSigTarget`. -/
example :
    (jucSigSource 2 (jucRealNetPort 2)).Tests (jucPartyPort 2) (jucRealNetPort 2)
        (dummyAdversary 2 _ _) ∅ twoSessionEnv ∧
      Computational.Close (exec (jucSigProtocol 2) (dummyAdversary 2 _ _) ∅ twoSessionEnv)
        (exec (fsig.multiSession (Fin 2)).toProtocol (jucSigSim 2) ∅ twoSessionEnv) ∧
      Computational.Close (exec (jucSigProtocol 2) (dummyAdversary 2 _ _) ∅ twoSessionEnv)
        (exec (fsig.multiSession (Fin 2)).toProtocol
          (compSim (jucSigSim 2) (dummyAdversary 2 _ _)) ∅ twoSessionEnv) ∧
      ∃ Sim, (jucSigTarget 2 _ _).Eligible (jucRealNetPort 2) Sim ∧
        Computational.Close (exec (jucSigProtocol 2) (dummyAdversary 2 _ _) ∅ twoSessionEnv)
          (exec (fsig.multiSession (Fin 2)).toProtocol Sim ∅ twoSessionEnv) := by
  have htest : (jucSigSource 2 (jucRealNetPort 2)).Tests (jucPartyPort 2) (jucRealNetPort 2)
      (dummyAdversary 2 _ _) ∅ twoSessionEnv := by
    refine ⟨?_, trivial⟩
    let get (q : (Fin 2 × SubSessionInput (Fin 2) SigInput) ⊕ JucRoutedQ 2) (e : EnvParam) :=
      ProbOracleComp.lowerWith (WordInterface.exec (jucPartyPort 2) (jucRealNetPort 2))
        e.replyBound (ProbOracleComp.query q)
    have hget (q : (Fin 2 × SubSessionInput (Fin 2) SigInput) ⊕ JucRoutedQ 2) :
        IsOraclePPTOn
          (Operation := (WordInterface.exec (jucPartyPort 2) (jucRealNetPort 2)).Channel)
          encEnvParam ((WordInterface.exec (jucPartyPort 2) (jucRealNetPort 2)).reply q)
          (get q) :=
      IsOraclePPTOn.iff_encoded.mpr <|
        (WordInterface.exec (jucPartyPort 2)
          (jucRealNetPort 2)).isOraclePPTOn_lowerWith_query
          (query := fun _ : EnvParam => q) (limit := EnvParam.replyBound) (.const _) (.const _)
          (by fun_prop)
    have hthen (q : (Fin 2 × SubSessionInput (Fin 2) SigInput) ⊕ JucRoutedQ 2)
        {rest : EnvParam → FunctionOracleComp
          (WordInterface.exec (jucPartyPort 2) (jucRealNetPort 2)).Channel Bool}
        (hrest : IsOraclePPTOn encEnvParam encBool rest) :
        IsOraclePPTOn encEnvParam encBool (fun e => get q e >>= fun _ => rest e) :=
      (hget q).bind_with (second := fun e _ => rest e)
        (hrest.preprocess (ComputableInPolyTime.fst encEnvParam _))
    have hpair : ComputableInPolyTime
        (fun a : (EnvParam × Option SigOutput) × Option SigOutput =>
          decide ((a.1.2, a.2) =
            (some (SigOutput.verified false), some (SigOutput.verified true))))
        (encProd (encProd encEnvParam (jucPartyPort 2).reply) (jucPartyPort 2).reply) encBool :=
      (((ComputableInPolyTime.snd encEnvParam (jucPartyPort 2).reply).comp
        (ComputableInPolyTime.fst (encProd encEnvParam (jucPartyPort 2).reply)
          (jucPartyPort 2).reply)).prod
        (ComputableInPolyTime.snd (encProd encEnvParam (jucPartyPort 2).reply)
          (jucPartyPort 2).reply)).decide_eq' (.const _)
    have hlast : IsOraclePPTOn encEnvParam encBool (fun e =>
        get (Sum.inl (1, ⟨0, SigInput.pollVerify⟩)) e >>= fun r₀ : Option SigOutput =>
          (fun r₁ : Option SigOutput => decide ((r₀, r₁) =
            (some (SigOutput.verified false), some (SigOutput.verified true)))) <$>
            get (Sum.inl (1, ⟨1, SigInput.pollVerify⟩)) e) :=
      (hget (Sum.inl (1, ⟨0, SigInput.pollVerify⟩))).bind_with
        (second := fun e (r₀ : Option SigOutput) =>
          (fun r₁ : Option SigOutput => decide ((r₀, r₁) =
            (some (SigOutput.verified false), some (SigOutput.verified true)))) <$>
            get (Sum.inl (1, ⟨1, SigInput.pollVerify⟩)) e)
        (((hget (Sum.inl (1, ⟨1, SigInput.pollVerify⟩))).preprocess
          (ComputableInPolyTime.fst encEnvParam _)).map_with
          (f := fun (a : EnvParam × Option SigOutput) (r₁ : Option SigOutput) =>
            decide ((a.2, r₁) =
              (some (SigOutput.verified false), some (SigOutput.verified true)))) hpair)
    refine (hthen (Sum.inl (1, ⟨0, SigInput.verify [] [true] []⟩))
      (hthen (Sum.inl (1, ⟨1, SigInput.verify [] [true] []⟩))
        (hthen (Sum.inr (Sum.inr (Sum.inl (JucNetQ.submit 1 0))))
          (hthen (Sum.inr (Sum.inr (Sum.inr (Sum.inr (SigBackQ.deliverVerify false)))))
            (hthen (Sum.inr (Sum.inr (Sum.inl (JucNetQ.submit 1 1))))
              (hthen (Sum.inr (Sum.inr (Sum.inr (Sum.inr (SigBackQ.deliverVerify true)))))
                hlast)))))).congr
      fun e State oracle s => congrArg (fun p => ProbOracleComp.runWith oracle p s) ?_
    simp [twoSessionEnv, get, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
      ProbOracleComp.simulate_pure, ProbOracleComp.simulate_query, map_eq_bind_pure_comp]
  have hdummy : (jucSigSource 2 (jucRealNetPort 2)).Eligible (jucRealNetPort 2)
      (dummyAdversary 2 (JucRoutedQ 2) JucRoutedR) :=
    ⟨Adversary.isPPT_dummyAdversary 2 (jucRealNetPort 2), jucSigAdversaryAdmissible_dummy 2⟩
  refine ⟨htest, (jucSig_dummy_witness 2).close ∅ _ htest,
    (jucSig_admissible_witness 2 (jucRealNetPort 2) _ hdummy).close ∅ _ htest, ?_⟩
  obtain ⟨Sim, w⟩ :=
    jucSig_emulatesOn_admissible 2 (jucRealNetPort 2) (dummyAdversary 2 _ _) hdummy
  exact ⟨Sim, w.eligible, w.close ∅ _ htest⟩

/-- Concrete `0`-error `Game.IndistinguishableWithin` client on the 8-query environment
`twoSessionEnv`, exercising both `jucSig_dummy_indistinguishableWithin` and
`jucSig_indistinguishableWithin` across arbitrary static corruption `C` and sampler `draw`. -/
example (C : Finset (Fin 2)) (draw : Computational.Sampler) (κ : ℕ) :
    Game.advantage
        (Computational.sampled (exec (jucSigProtocol 2) (dummyAdversary 2 _ _) C twoSessionEnv)
          draw κ)
        (Computational.sampled (exec (fsig.multiSession (Fin 2)).toProtocol (jucSigSim 2) C
          twoSessionEnv) draw κ) = 0 ∧
      Game.advantage
          (Computational.sampled (exec (jucSigProtocol 2) (dummyAdversary 2 _ _) C twoSessionEnv)
            draw κ)
          (Computational.sampled (exec (fsig.multiSession (Fin 2)).toProtocol
            (compSim (jucSigSim 2) (dummyAdversary 2 _ _)) C twoSessionEnv) draw κ) = 0 := by
  have h1 := jucSig_dummy_indistinguishableWithin 2 C draw (fun _ (_ : Unit) _ => True)
    κ () twoSessionEnv trivial
  have h2 := jucSig_indistinguishableWithin 2 (dummyAdversary 2 _ _) C draw
    (fun _ (_ : Unit) _ => True) κ () twoSessionEnv trivial
  exact ⟨le_antisymm h1 zero_le, le_antisymm h2 zero_le⟩

end Cslib.Crypto.Protocols.UC.JointStateSignaturePPTTests

end
