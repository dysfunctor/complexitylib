/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.HCom.Ports
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString.Dot
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Crypto.Protocols.UC.Functionality.HomomorphicCommitment.WordState
import CslibFrontier.Tactic.RealizePPT

/-!
# Shared Polynomial-Time Checkers for `hComProtocol0`

Certifies the pure GF(2) dot-product, list-XOR, setup-check, and opening-check helpers shared
between the hybrid protocol PPT proof (`HCom.ProtocolWord.PPT`) and the word-state simulator PPT
proof (`HCom.SimWord.PolyTimeSub` and `HCom.SimWord.PolyTime`, #1212).

## Main results

* `Cslib.Crypto.Protocols.UC.HCom.computable_xorList`: `xorList` at binary-encoded indices.
* `Cslib.Crypto.Protocols.UC.HCom.computable_xorBits_lookup`: `xorBits` backed by a binary-keyed
  association list.
* `Cslib.Crypto.Protocols.UC.HCom.computable_dotMain`: main-coordinate GF(2) dot product `dotMain`.
* `Cslib.Crypto.Protocols.UC.HCom.computable_checkVal`: setup check evaluation `checkVal`.
* `Cslib.Crypto.Protocols.UC.HCom.computable_checkSetupResp`: setup-response verifier
  `checkSetupResp`.
* `Cslib.Crypto.Protocols.UC.HCom.computable_checkOpenMsg`: linear-opening verifier `checkOpenMsg`.
-/

public section

namespace Cslib.Crypto.Protocols.UC.HCom

open Turing.MultiTapeTM Cslib.BitString

variable {γ : Type} {encIn : γ ↪ List Bool}

private theorem all_finRange_eq (n : ℕ) (f : ℕ → Bool) :
    ((List.finRange n).all fun i => f i.val) = (List.range n).all f := by
  rw [← List.map_coe_finRange_eq_range, List.all_map]
  rfl

private theorem dotMain_eq_listDot (c : ℕ) (e v : List Bool) :
    dotMain c e v = listDot (listRow c 0 e) (listRow c 0 v) := by
  simp only [dotMain, listRow_zero, listDot_ofFn]

/-- `xorList` at binary-encoded indices is computable in polynomial time. -/
@[fun_prop]
theorem computable_xorList {v : γ → List Bool} {ids : γ → List ℕ}
    (hv : ComputableInPolyTime v encIn encBits)
    (hi : ComputableInPolyTime ids encIn (encList encNat)) :
    ComputableInPolyTime (fun x => xorList (v x) (ids x)) encIn encBool := by
  have hget := ComputableInPolyTime.listGetD_binary (encA := encBool) (encL := encBits) false
    (hv.comp (.fst encIn encNat)) (.snd encIn encNat)
  exact computable_xorBits_with (read := fun x id => some ((v x).getD id false))
    (by realize_ppt) hi

/-- `xorBits` read from a binary-keyed association list is computable in polynomial time. -/
@[fun_prop]
theorem computable_xorBits_lookup {bits : γ → List (ℕ × Bool)} {ids : γ → List ℕ}
    (hb : ComputableInPolyTime bits encIn (encList (encProd encNat encBool)))
    (hi : ComputableInPolyTime ids encIn (encList encNat)) :
    ComputableInPolyTime (fun x => xorBits (fun id => (bits x).lookup id) (ids x))
      encIn encBool :=
  computable_xorBits_with (read := fun x id => (bits x).lookup id) (by realize_ppt) hi

/-- Main-coordinate GF(2) dot product `dotMain` (unary width `c`) is computable in polynomial
time. -/
@[fun_prop]
theorem computable_dotMain {c : γ → ℕ} {e v : γ → List Bool}
    (hc : ComputableInPolyTime c encIn encUnary) (he : ComputableInPolyTime e encIn encBits)
    (hv : ComputableInPolyTime v encIn encBits) :
    ComputableInPolyTime (fun x => dotMain (c x) (e x) (v x)) encIn encBool := by
  simp only [dotMain_eq_listDot]
  realize_ppt

/-- Setup linear-check evaluation `checkVal` (unary `c`, `t`) is computable in polynomial time. -/
@[fun_prop]
theorem computable_checkVal {c t : γ → ℕ} {e v : γ → List Bool}
    (hc : ComputableInPolyTime c encIn encUnary) (ht : ComputableInPolyTime t encIn encUnary)
    (he : ComputableInPolyTime e encIn encBits) (hv : ComputableInPolyTime v encIn encBits) :
    ComputableInPolyTime (fun x => checkVal (c x) (t x) (e x) (v x)) encIn encBool := by
  realize_ppt [checkVal]

/-- Setup consistency verifier `checkSetupResp` (unary `c`, `κ`) is computable in polynomial
time. -/
@[fun_prop]
theorem computable_checkSetupResp {c κ : γ → ℕ}
    {delta : γ → List Bool} {qs es : γ → List (List Bool)} {resp : γ → SetupResp}
    (hc : ComputableInPolyTime c encIn encUnary) (hκ : ComputableInPolyTime κ encIn encUnary)
    (hd : ComputableInPolyTime delta encIn encBits)
    (hq : ComputableInPolyTime qs encIn (encList encBits))
    (he : ComputableInPolyTime es encIn (encList encBits))
    (hr : ComputableInPolyTime resp encIn encSetupResp) :
    ComputableInPolyTime
      (fun x => checkSetupResp (c x) (κ x) (delta x) (qs x) (es x) (resp x)) encIn encBool := by
  have hall (x : γ) : checkSetupResp (c x) (κ x) (delta x) (qs x) (es x) (resp x) =
      (List.range (κ x)).all fun t => (List.range (4 * κ x)).all fun j =>
        ((resp x).tags.getD t []).getD j false ==
          (checkVal (c x) t ((es x).getD t []) ((qs x).getD j []) ^^
            ((delta x).getD j false && (resp x).ys.getD t false)) := by
    simp only [← all_finRange_eq]
    rfl
  simp only [hall]
  realize_ppt

/-- Linear-opening verifier `checkOpenMsg` (unary `κ`, association-list `recvD`) is computable in
polynomial time. -/
@[fun_prop]
theorem computable_checkOpenMsg {κ : γ → ℕ}
    {delta tag : γ → List Bool} {qs : γ → List (List Bool)} {recvD : γ → List (ℕ × Bool)}
    {ids : γ → List ℕ} {y : γ → Bool}
    (hκ : ComputableInPolyTime κ encIn encUnary)
    (hd : ComputableInPolyTime delta encIn encBits)
    (hq : ComputableInPolyTime qs encIn (encList encBits))
    (hr : ComputableInPolyTime recvD encIn (encList (encProd encNat encBool)))
    (hi : ComputableInPolyTime ids encIn (encList encNat))
    (hy : ComputableInPolyTime y encIn encBool) (ht : ComputableInPolyTime tag encIn encBits) :
    ComputableInPolyTime (fun x => checkOpenMsg (κ x) (delta x) (qs x)
      (fun id => (recvD x).lookup id) (ids x) (y x) (tag x)) encIn encBool := by
  have hall (x : γ) : checkOpenMsg (κ x) (delta x) (qs x) (fun id => (recvD x).lookup id)
        (ids x) (y x) (tag x) =
      (List.range (4 * κ x)).all fun j => (tag x).getD j false ==
        (xorList ((qs x).getD j []) (ids x) ^^
          ((delta x).getD j false &&
            (y x ^^ xorBits (fun id => (recvD x).lookup id) (ids x)))) := by
    rw [← all_finRange_eq]
    rfl
  simp only [hall]
  realize_ppt

end Cslib.Crypto.Protocols.UC.HCom

end
