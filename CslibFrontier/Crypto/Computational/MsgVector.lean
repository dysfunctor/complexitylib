/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Partial
public import Mathlib.Data.ZMod.Basic
import CslibFrontier.Tactic.RealizePPT

/-!
# Canonical Message-Vector Encodings and Partial Decoders

Provides shared word-level encodings, strict partial decoders, polynomial-time recognizers, and
canonical uniqueness lemmas for fixed-length scalar vectors `Fin r → ZMod q` encoded as
`encList encNat`.

## Main definitions

* `Cslib.Crypto.natListDecoder`: strict partial decoder for `List ℕ` (`encList encNat`).
* `Cslib.Crypto.encodeMsgVector`: canonical `encList encNat` encoding of `Fin r → ZMod q`.
* `Cslib.Crypto.isMsgVector`: Boolean recognizer for canonical `r`-message vectors modulo `q`.
* `Cslib.Crypto.decodeMsgVector`: strict partial decoder for `Fin r → ZMod q`.

## Main results

* `Cslib.Crypto.computableInPolyTime_isMsgVector`: polynomial-time recognizer certificate.
* `Cslib.Crypto.isMsgVector_eq_isSome_decodeMsgVector`: agreement between `isMsgVector` and
  `decodeMsgVector`.
* `Cslib.Crypto.list_ofFn_zmodVal_all_lt`: canonical residues of `Fin r → ZMod q` are `< q` when
  `NeZero q`.
* `Cslib.Crypto.decodeMsgVector_encode`, `Cslib.Crypto.encodeMsgVector_eq_of_decode_eq_some`,
  `Cslib.Crypto.natListDecoder_decode_of_decodeMsgVector_eq_some`: round-trip and canonical
  uniqueness.
-/

public section

namespace Cslib.Crypto

open Turing.MultiTapeTM

/-- Canonical strict partial decoder for `List ℕ` (`encList encNat`). -/
def natListDecoder : PartialDecoder (encList encNat) :=
  PartialDecoder.list (PartialDecoder.ofDecoder Decoder.nat)

/-- Encode a block of `r` field scalars `m : Fin r → ZMod q` canonically as `encList encNat`. -/
@[expose] def encodeMsgVector {q r : ℕ} (m : Fin r → ZMod q) : List Bool :=
  encList encNat (List.ofFn fun i => (m i).val)

/-- Boolean recognizer for canonical encoded `r`-message vectors modulo `q`. -/
@[expose] def isMsgVector (q r : ℕ) (w : List Bool) : Bool :=
  match natListDecoder.decode w with
  | none => false
  | some xs => (xs.length == r) && xs.all (· < q)

/-- Recognizing canonical `r`-message vectors modulo `q` runs in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_isMsgVector {α : Type} {enc : α ↪ List Bool}
    {q r : α → ℕ} {w : α → List Bool} (hq : ComputableInPolyTime q enc encNat)
    (hr : ComputableInPolyTime r enc encUnary) (hw : ComputableInPolyTime w enc encBits) :
    ComputableInPolyTime (fun x => isMsgVector (q x) (r x) (w x)) enc encBool := by
  have _ := natListDecoder.computable
  realize_ppt [isMsgVector]

/-- Decode a canonical `r`-message vector modulo `q`. -/
@[expose] def decodeMsgVector (q r : ℕ) (w : List Bool) : Option (Fin r → ZMod q) :=
  match natListDecoder.decode w with
  | none => none
  | some xs =>
    if hlen : xs.length = r then
      if xs.all (· < q) then
        some (fun i => (xs[i.val]'(by omega) : ZMod q))
      else none
    else none

/-- `isMsgVector q r w` holds iff `decodeMsgVector q r w` succeeds. -/
theorem isMsgVector_eq_isSome_decodeMsgVector (q r : ℕ) (w : List Bool) :
    isMsgVector q r w = (decodeMsgVector q r w).isSome := by
  dsimp only [isMsgVector, decodeMsgVector]
  cases natListDecoder.decode w with
  | none => rfl
  | some xs =>
    by_cases hlen : xs.length = r
    · cases hall : xs.all (· < q) <;> simp [hlen, hall]
    · simp [hlen]

/-- Every canonical representative `(m i).val` of `m : Fin r → ZMod q` is strictly less than `q`. -/
theorem list_ofFn_zmodVal_all_lt {q r : ℕ} [NeZero q] (m : Fin r → ZMod q) :
    (List.ofFn fun i : Fin r => (m i).val).all (· < q) = true := by
  simp only [List.all_eq_true, List.mem_ofFn, decide_eq_true_eq]
  rintro _ ⟨i, rfl⟩
  exact ZMod.val_lt (m i)

/-- Decoding a canonically encoded `r`-message vector modulo `q ≠ 0` recovers `m`. -/
theorem decodeMsgVector_encode {q r : ℕ} [NeZero q] (m : Fin r → ZMod q) :
    decodeMsgVector q r (encodeMsgVector m) = some m := by
  have hdec : natListDecoder.decode (encodeMsgVector m) = some (List.ofFn fun i => (m i).val) :=
    natListDecoder.decode_enc _
  simp only [decodeMsgVector, hdec, List.length_ofFn, ↓reduceDIte, list_ofFn_zmodVal_all_lt m,
    ↓reduceIte]
  congr 1
  ext i
  simp

/-- Any word decoding to `m` via `decodeMsgVector` equals `encodeMsgVector m`. -/
theorem encodeMsgVector_eq_of_decode_eq_some {q r : ℕ} {w : List Bool}
    {m : Fin r → ZMod q} (h : decodeMsgVector q r w = some m) :
    w = encodeMsgVector m := by
  simp only [decodeMsgVector] at h
  match hdec : natListDecoder.decode w with
  | none => simp [hdec] at h
  | some xs =>
    simp only [hdec] at h
    split_ifs at h with hlen hall
    · have hm := Option.some.inj h
      have hxs : xs = List.ofFn fun i : Fin r => (m i).val := by
        apply List.ext_getElem (by simp [hlen])
        intro j hj1 hj2
        have hlt : xs[j] < q := by
          rw [List.all_eq_true] at hall
          simpa using hall xs[j] (List.getElem_mem hj1)
        have hmi := congrFun hm ⟨j, by omega⟩
        dsimp only at hmi
        rw [List.getElem_ofFn, ← hmi, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
      unfold encodeMsgVector
      rw [← hxs]
      exact ((natListDecoder.decode_eq_some_iff w xs).mp hdec).symm

/-- When `decodeMsgVector` succeeds on `w`, `natListDecoder` recovers `(m i).val`. -/
theorem natListDecoder_decode_of_decodeMsgVector_eq_some {q r : ℕ} {w : List Bool}
    {m : Fin r → ZMod q} (h : decodeMsgVector q r w = some m) :
    natListDecoder.decode w = some (List.ofFn fun i => (m i).val) := by
  rw [encodeMsgVector_eq_of_decode_eq_some h]
  exact natListDecoder.decode_enc _

section ConcreteChecks

private example :
    isMsgVector 7 2 (encList encNat [3, 6]) = true ∧
    isMsgVector 7 2 (encList encNat [3, 7]) = false ∧
    isMsgVector 7 2 (encList encNat [3]) = false := by
  simp only [isMsgVector, natListDecoder.decode_enc]
  decide

private example :
    (decodeMsgVector 7 2 (encodeMsgVector (q := 7) ![3, 6])).map (fun m => ![m 0, m 1]) =
      some ![3, 6] ∧
    decodeMsgVector 7 2 (encList encNat [3, 7]) = none := by
  constructor
  · rw [decodeMsgVector_encode]
    decide
  · have his : isMsgVector 7 2 (encList encNat [3, 7]) = false := by
      simp only [isMsgVector, natListDecoder.decode_enc]
      decide
    rw [isMsgVector_eq_isSome_decodeMsgVector, Option.isSome_eq_false_iff,
      Option.isNone_iff_eq_none] at his
    exact his

end ConcreteChecks

end Cslib.Crypto
