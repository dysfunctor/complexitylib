/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.Oracle.Counting
public import CslibFrontier.Computability.Complexity.Classes.Oracle.FunctionOracle
public import CslibFrontier.Computability.Complexity.Classes.PH
public import CslibFrontier.Computability.Complexity.Problems.Permanent.Basic
import CslibFrontier.Computability.Complexity.Classes.BPP.PermanentCollapse
import CslibFrontier.Computability.Complexity.Problems.Permanent.Valiant
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryTestBit
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary.Decode
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.RealizePPT

/-!
# Word-returning permanent function oracles

This module connects permanent verification and `Cslib.Complexity.MetricReducible` (`IntPermanent`
and `ZeroOnePermanent`) to word-returning function oracles (`Cslib.Complexity.PWithFunctionOracle`
and `Cslib.Complexity.NPWithFunctionOracle`), without any arithmetic-circuit dependencies.

Specifically:

1. `Cslib.Complexity.zeroOnePermanentOracle` and `Cslib.Complexity.intPermanentOracle` package total
   word-returning function oracles for `ZeroOnePermanent` and `IntPermanent` via
   `Cslib.Complexity.canonicalFunctionOracle`, answering canonical encoded tables (`encBoolTable`,
   `encIntTable`) with `encNat` / `encIntBin` outputs and returning `[]` on non-canonical words
   (note `encNat 0 = []`, so for `zeroOnePermanentOracle` the non-canonical `[]` return collides
   with canonical tables of permanent `0`, whereas `encIntBin` is always nonempty).
2. Any word oracle `V` answering canonical `encIntTable` inputs with `encIntBin (IntPermanent A)`
   (whatever its behavior on malformed strings) decides `bitGraph encBoolTable ZeroOnePermanent`
   in `PWithFunctionOracle V encBits`
   (`bitGraph_zeroOnePermanent_mem_PWithFunctionOracle_of_intPermanent`; the witness makes
   one query on a canonical encoded table and returns `false` on non-canonical input words via
   `cond w && ...`, while `PWithFunctionOracle` itself asserts no query bound), yielding `PH ⊆ P^V`
   (`PH_subset_PWithFunctionOracle_intPermanent`, combining Toda + Valiant).
3. Conversely, via Goldreich's Proposition 6.22 (`metricReducible_intPermanent_zeroOnePermanent`),
   `IntPermanent` and both canonical function oracles compute in
   `FP^{bitGraph encBoolTable ZeroOnePermanent}`, yielding exact class equalities
   `P^intPermanentOracle = P^{bitGraph ZeroOnePermanent}`,
   `NP^intPermanentOracle = NP^{bitGraph ZeroOnePermanent}`,
   `P^zeroOnePermanentOracle = P^{bitGraph ZeroOnePermanent}`, and
   `NP^zeroOnePermanentOracle = NP^{bitGraph ZeroOnePermanent}`.

## Main definitions

* `Cslib.Complexity.zeroOnePermanentOracle`: canonical word-returning `ZeroOnePermanent` oracle
  (`encBoolTable → encNat`).
* `Cslib.Complexity.intPermanentOracle`: canonical word-returning `IntPermanent` oracle
  (`encIntTable → encIntBin`).

## Main results

* `Cslib.Complexity.zeroOnePermanentOracle_encBoolTable`,
  `Cslib.Complexity.zeroOnePermanentOracle_nonCanonical`,
  `Cslib.Complexity.intPermanentOracle_encIntTable`,
  `Cslib.Complexity.intPermanentOracle_nonCanonical`: canonical and non-canonical specifications.
* `Cslib.Complexity.intPermanent_computableInPolyTimeWithOracle_zeroOnePermanent`,
  `Cslib.Complexity.computableInPolyTimeWithOracle_intPermanentOracle`,
  `Cslib.Complexity.computableInPolyTimeWithOracle_zeroOnePermanentOracle`: `FP` oracle
  computability relative to `bitGraph encBoolTable ZeroOnePermanent`.
* `Cslib.Complexity.bitGraph_zeroOnePermanent_mem_PWithFunctionOracle_of_intPermanent`,
  `Cslib.Complexity.PH_subset_PWithFunctionOracle_intPermanent`: deciding
  `bitGraph encBoolTable ZeroOnePermanent` and `PH` with any word oracle answering `IntPermanent` on
  canonical tables.
* `Cslib.Complexity.PWithFunctionOracle_intPermanentOracle_eq`,
  `Cslib.Complexity.NPWithFunctionOracle_intPermanentOracle_eq`,
  `Cslib.Complexity.PWithFunctionOracle_zeroOnePermanentOracle_eq`,
  `Cslib.Complexity.NPWithFunctionOracle_zeroOnePermanentOracle_eq`: exact coincidence of
  word-returning `P` and `NP` permanent oracles with the 0/1 permanent bit graph.

## References

* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*, draft of
  2007-01-08][AroraBarak07], Lemma 16.25
* [O. Goldreich, *Computational Complexity: A Conceptual Perspective*, Chapters 6--7, public draft
  r3.pdf, February 2007][Goldreich2007Draft], Proposition 6.22
-/

public section

namespace Cslib.Complexity

open Probability _root_.Turing.MultiTapeTM
open _root_.Turing.MultiTapeTM.ComputableInPolyTime

/-! ### Canonical word-returning permanent oracles -/

private def decBoolTable : Decoder encBoolTable :=
  Decoder.list (Decoder.list Decoder.bool)

private def decIntTable : Decoder encIntTable :=
  Decoder.list (Decoder.list Decoder.intBin)

/-- Canonical word-returning oracle for `ZeroOnePermanent`: canonical `encBoolTable` inputs
receive `encNat (ZeroOnePermanent B)`, and non-canonical words return `[]` (colliding with
`encNat 0 = []` when `ZeroOnePermanent B = 0`). -/
def zeroOnePermanentOracle (w : List Bool) : List Bool :=
  canonicalFunctionOracle decBoolTable ZeroOnePermanent encNat w

/-- On every canonical Boolean table, `zeroOnePermanentOracle` returns
`encNat (ZeroOnePermanent B)`. -/
@[simp] theorem zeroOnePermanentOracle_encBoolTable (B : List (List Bool)) :
    zeroOnePermanentOracle (encBoolTable B) = encNat (ZeroOnePermanent B) :=
  canonicalFunctionOracle_enc decBoolTable ZeroOnePermanent encNat B

/-- On malformed bit strings outside the range of `encBoolTable`, `zeroOnePermanentOracle` returns
`[]`. -/
theorem zeroOnePermanentOracle_nonCanonical {w : List Bool} (hw : ∀ B, encBoolTable B ≠ w) :
    zeroOnePermanentOracle w = [] :=
  canonicalFunctionOracle_nonCanonical decBoolTable ZeroOnePermanent encNat hw

/-- Canonical word-returning oracle for `IntPermanent`: canonical `encIntTable` inputs receive
`encIntBin (IntPermanent A)`, and non-canonical words return `[]`. -/
def intPermanentOracle (w : List Bool) : List Bool :=
  canonicalFunctionOracle decIntTable IntPermanent encIntBin w

/-- On every canonical integer table, `intPermanentOracle` returns `encIntBin (IntPermanent A)`. -/
@[simp] theorem intPermanentOracle_encIntTable (A : List (List ℤ)) :
    intPermanentOracle (encIntTable A) = encIntBin (IntPermanent A) :=
  canonicalFunctionOracle_enc decIntTable IntPermanent encIntBin A

/-- On malformed bit strings outside the range of `encIntTable`, `intPermanentOracle` returns `[]`.
-/
theorem intPermanentOracle_nonCanonical {w : List Bool} (hw : ∀ A, encIntTable A ≠ w) :
    intPermanentOracle w = [] :=
  canonicalFunctionOracle_nonCanonical decIntTable IntPermanent encIntBin hw

/-- `IntPermanent` is polynomial-time computable relative to
`bitGraph encBoolTable ZeroOnePermanent` by Goldreich's Proposition 6.22
(`metricReducible_intPermanent_zeroOnePermanent`). -/
theorem intPermanent_computableInPolyTimeWithOracle_zeroOnePermanent :
    ComputableInPolyTimeWithOracle (bitGraph encBoolTable ZeroOnePermanent) IntPermanent
      encIntTable encIntBin := by
  obtain ⟨p, hp⟩ := SharpP.exists_le_two_pow ZeroOnePermanent.mem_SharpP
  exact metricReducible_intPermanent_zeroOnePermanent.computableInPolyTimeWithOracle
    (p := p + 1) fun B => (hp B).trans_lt (Nat.pow_lt_pow_right (by norm_num) (by simp))

/-- `intPermanentOracle` is polynomial-time computable relative to
`bitGraph encBoolTable ZeroOnePermanent`. -/
theorem computableInPolyTimeWithOracle_intPermanentOracle :
    ComputableInPolyTimeWithOracle (bitGraph encBoolTable ZeroOnePermanent) intPermanentOracle
      encBits encBits :=
  intPermanent_computableInPolyTimeWithOracle_zeroOnePermanent.canonicalFunctionOracle decIntTable

/-- `zeroOnePermanentOracle` is polynomial-time computable relative to
`bitGraph encBoolTable ZeroOnePermanent`. -/
theorem computableInPolyTimeWithOracle_zeroOnePermanentOracle :
    ComputableInPolyTimeWithOracle (bitGraph encBoolTable ZeroOnePermanent) zeroOnePermanentOracle
      encBits encBits :=
  (zeroOnePermanent_computableInPolyTimeWithOracle
    ZeroOnePermanent.mem_SharpP).canonicalFunctionOracle decBoolTable

/-! ### Simulating the 0/1 permanent bit graph via word-returning function oracles -/

private def boolTableToIntTable (B : List (List Bool)) : List (List ℤ) :=
  B.map fun row => row.map fun b => if b then (1 : ℤ) else 0

private theorem intPermanent_boolTableToIntTable (B : List (List Bool)) :
    IntPermanent (boolTableToIntTable B) = (ZeroOnePermanent B : ℤ) := by
  have hlen : (boolTableToIntTable B).length = B.length := List.length_map _
  have hsub : tableMatrix (boolTableToIntTable B) =
      ((boolTableMatrix B).map (Nat.cast : ℕ → ℤ)).submatrix
        (finCongr hlen) (finCongr hlen) := by
    ext i j
    simp only [tableMatrix_apply, Matrix.submatrix_apply, Matrix.map_apply, boolTableMatrix_apply,
      finCongr_apply]
    have hi : i.val < B.length := hlen ▸ i.isLt
    change (boolTableToIntTable B)[i.val].getD j.val 0 = ((B[i.val].getD j.val false).toNat : ℤ)
    simp only [boolTableToIntTable, List.getElem_map, List.getD_eq_getElem?_getD,
      List.getElem?_map]
    cases B[i.val][j.val]? with
    | none => simp
    | some b => cases b <;> simp
  rw [IntPermanent, hsub, Cslib.ForMathlib.Matrix.permanent_submatrix_equiv, ZeroOnePermanent,
    ← Nat.coe_castRingHom, (Nat.castRingHom ℤ).map_permanent]

private theorem computableInPolyTime_boolTableToIntTable :
    ComputableInPolyTime boolTableToIntTable encBoolTable encIntTable := by
  unfold boolTableToIntTable
  fun_prop

private theorem bitGraph_zeroOnePermanent_mem_PWithFunctionOracle_of_sim
    (V : List Bool → List Bool)
    (req : List (List Bool) → List Bool) (limit : List (List Bool) → ℕ)
    (decodeNat : List Bool → ℕ)
    (hreq : ComputableInPolyTime req encBoolTable encBits)
    (hlimit : ComputableInPolyTime limit encBoolTable encUnary)
    (hdec : ComputableInPolyTime decodeNat encBits encNat)
    (hspec : ∀ B : List (List Bool),
      decodeNat ((V (req B)).take (limit B)) = ZeroOnePermanent B) :
    bitGraph encBoolTable ZeroOnePermanent ∈ PWithFunctionOracle V encBits := by
  classical
  let decPerm : Decoder (encProd encBoolTable encNat) := Decoder.pair decBoolTable Decoder.nat
  let cond : List Bool → Bool := fun w =>
    decide (encProd encBoolTable encNat (decPerm.decode w) = w)
  let prog : List Bool → WordQueryComp Unit Bool := fun w =>
    (fun reply => cond w && (decodeNat reply).testBit (decPerm.decode w).2) <$>
      (List.take (limit (decPerm.decode w).1) <$> OracleComp.query ((), req (decPerm.decode w).1))
  have hdecPerm : ComputableInPolyTime decPerm.decode encBits (encProd encBoolTable encNat) :=
    decPerm.computableInPolyTime
  have hdecEnc : ComputableInPolyTime (fun w => encProd encBoolTable encNat (decPerm.decode w))
      encBits encBits :=
    hdecPerm.encoding_comp
  have htestBit : ComputableInPolyTime
      (fun p : List Bool × List Bool => (decodeNat p.2).testBit (decPerm.decode p.1).2)
      (encProd encBits encBits) encBool :=
    binary_testBit_binary (by polytime) (by polytime)
  have hppt : IsOraclePPTOn encBits encBool
      (fun w => OracleComp.interpret ProbOracleComp.query (prog w)) := by
    have hr : IsOraclePPTOn encBits encBool
        (fun w =>
          (fun reply => cond w && (decodeNat reply).testBit (decPerm.decode w).2) <$>
            (List.take (limit (decPerm.decode w).1) <$>
              ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
                ((), req (decPerm.decode w).1))) := by
      dsimp only [cond]
      realize_ppt
    simpa only [prog, OracleComp.interpret_map, OracleComp.interpret_query] using hr
  refine ⟨prog, hppt, fun w => ?_⟩
  simp only [prog, OracleComp.interpret_map, OracleComp.interpret_query]
  by_cases hw : encProd encBoolTable encNat (decPerm.decode w) = w
  · have hcond : cond w = true := decide_eq_true hw
    change w ∈ bitGraph encBoolTable ZeroOnePermanent ↔
      (cond w && (decodeNat ((V (req (decPerm.decode w).1)).take
        (limit (decPerm.decode w).1))).testBit (decPerm.decode w).2) = true
    rw [hcond, Bool.true_and, hspec (decPerm.decode w).1]
    conv_lhs => rw [← hw]
    exact answersBits_bitGraph encBoolTable ZeroOnePermanent _ _
  · have hcond : cond w = false := decide_eq_false hw
    change w ∈ bitGraph encBoolTable ZeroOnePermanent ↔
      (cond w && (decodeNat ((V (req (decPerm.decode w).1)).take
        (limit (decPerm.decode w).1))).testBit (decPerm.decode w).2) = true
    rw [hcond, Bool.false_and]
    simp only [Bool.false_eq_true, iff_false]
    rintro ⟨x, _, rfl⟩
    exact hw (congrArg (encProd encBoolTable encNat) (decPerm.decode_enc x))

/-- Any word-returning oracle answering `IntPermanent` on canonical `encIntTable` inputs decides
`bitGraph encBoolTable ZeroOnePermanent` in polynomial time (regardless of its replies on malformed
strings; the canonical witness makes one query on a canonical encoded table and discards its reply
on non-canonical input words via `cond w && ...`, while `PWithFunctionOracle` asserts no query
bound). -/
theorem bitGraph_zeroOnePermanent_mem_PWithFunctionOracle_of_intPermanent
    {V : List Bool → List Bool} (hV : ∀ A, V (encIntTable A) = encIntBin (IntPermanent A)) :
    bitGraph encBoolTable ZeroOnePermanent ∈ PWithFunctionOracle V encBits := by
  have hreq : ComputableInPolyTime (fun B => encIntTable (boolTableToIntTable B))
      encBoolTable encBits :=
    computableInPolyTime_boolTableToIntTable.encoding_comp
  have hlimit : ComputableInPolyTime (fun B : List (List Bool) => B.length * B.length + 2)
      encBoolTable encUnary := by
    polytime
  have hdec : ComputableInPolyTime (fun r => (Decoder.intBin.decode r).natAbs) encBits encNat :=
    intBin_natAbs.comp Decoder.intBin.computableInPolyTime
  refine bitGraph_zeroOnePermanent_mem_PWithFunctionOracle_of_sim V
    (fun B => encIntTable (boolTableToIntTable B)) (fun B => B.length * B.length + 2)
    (fun r => (Decoder.intBin.decode r).natAbs) hreq hlimit hdec fun B => ?_
  rw [hV (boolTableToIntTable B), intPermanent_boolTableToIntTable]
  have hlen : (encIntBin (ZeroOnePermanent B : ℤ)).length ≤ B.length * B.length + 2 := by
    rw [length_encIntBin, Int.natAbs_natCast]
    have hlt := zeroOnePermanent_lt_two_pow B
    have hsize : (ZeroOnePermanent B).size ≤ B.length * B.length + 1 := Nat.size_le.mpr hlt
    omega
  rw [List.take_of_length_le hlen, Decoder.intBin.decode_enc, Int.natAbs_natCast]

private theorem bitGraph_zeroOnePermanent_mem_PWithFunctionOracle_of_zeroOnePermanent
    {V : List Bool → List Bool} (hV : ∀ B, V (encBoolTable B) = encNat (ZeroOnePermanent B)) :
    bitGraph encBoolTable ZeroOnePermanent ∈ PWithFunctionOracle V encBits := by
  have hreq : ComputableInPolyTime (fun B => encBoolTable B) encBoolTable encBits :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have hlimit : ComputableInPolyTime (fun B : List (List Bool) => B.length * B.length + 1)
      encBoolTable encUnary := by
    polytime
  refine bitGraph_zeroOnePermanent_mem_PWithFunctionOracle_of_sim V encBoolTable
    (fun B => B.length * B.length + 1) Decoder.nat.decode hreq hlimit
    Decoder.nat.computableInPolyTime fun B => ?_
  rw [hV B]
  have hlen : (encNat (ZeroOnePermanent B)).length ≤ B.length * B.length + 1 := by
    rw [length_encNat_eq_size]
    exact Nat.size_le.mpr (zeroOnePermanent_lt_two_pow B)
  rw [List.take_of_length_le hlen, Decoder.nat.decode_enc]

/-! ### Exact oracle-class equivalences and `PH` containment -/

/-- **Toda + Valiant for word-returning integer permanent oracles**: `PH ⊆ P^V` for every word
oracle `V` answering `IntPermanent` on canonical `encIntTable` inputs. -/
theorem PH_subset_PWithFunctionOracle_intPermanent
    {V : List Bool → List Bool} (hV : ∀ A, V (encIntTable A) = encIntBin (IntPermanent A))
    {α : Type} (enc : α ↪ List Bool) :
    PH enc ⊆ PWithFunctionOracle V enc :=
  PH_subset_PWithOracle_bitGraph_zeroOnePermanent.trans
    (PWithOracle_subset_PWithFunctionOracle
      (bitGraph_zeroOnePermanent_mem_PWithFunctionOracle_of_intPermanent hV) enc)

/-- `P` with word-returning `intPermanentOracle` equals
`P^{bitGraph encBoolTable ZeroOnePermanent}`. -/
theorem PWithFunctionOracle_intPermanentOracle_eq {α : Type} (enc : α ↪ List Bool) :
    PWithFunctionOracle intPermanentOracle enc =
      PWithOracle (bitGraph encBoolTable ZeroOnePermanent) enc :=
  PWithFunctionOracle_eq_PWithOracle computableInPolyTimeWithOracle_intPermanentOracle
    (bitGraph_zeroOnePermanent_mem_PWithFunctionOracle_of_intPermanent
      intPermanentOracle_encIntTable) enc

/-- `NP` with word-returning `intPermanentOracle` equals
`NP^{bitGraph encBoolTable ZeroOnePermanent}`. -/
theorem NPWithFunctionOracle_intPermanentOracle_eq {α : Type} (enc : α ↪ List Bool) :
    NPWithFunctionOracle intPermanentOracle enc =
      NPWithOracle (bitGraph encBoolTable ZeroOnePermanent) enc :=
  NPWithFunctionOracle_eq_NPWithOracle computableInPolyTimeWithOracle_intPermanentOracle
    (bitGraph_zeroOnePermanent_mem_PWithFunctionOracle_of_intPermanent
      intPermanentOracle_encIntTable) enc

/-- `P` with word-returning `zeroOnePermanentOracle` equals
`P^{bitGraph encBoolTable ZeroOnePermanent}`. -/
theorem PWithFunctionOracle_zeroOnePermanentOracle_eq {α : Type} (enc : α ↪ List Bool) :
    PWithFunctionOracle zeroOnePermanentOracle enc =
      PWithOracle (bitGraph encBoolTable ZeroOnePermanent) enc :=
  PWithFunctionOracle_eq_PWithOracle computableInPolyTimeWithOracle_zeroOnePermanentOracle
    (bitGraph_zeroOnePermanent_mem_PWithFunctionOracle_of_zeroOnePermanent
      zeroOnePermanentOracle_encBoolTable) enc

/-- `NP` with word-returning `zeroOnePermanentOracle` equals
`NP^{bitGraph encBoolTable ZeroOnePermanent}`. -/
theorem NPWithFunctionOracle_zeroOnePermanentOracle_eq {α : Type} (enc : α ↪ List Bool) :
    NPWithFunctionOracle zeroOnePermanentOracle enc =
      NPWithOracle (bitGraph encBoolTable ZeroOnePermanent) enc :=
  NPWithFunctionOracle_eq_NPWithOracle computableInPolyTimeWithOracle_zeroOnePermanentOracle
    (bitGraph_zeroOnePermanent_mem_PWithFunctionOracle_of_zeroOnePermanent
      zeroOnePermanentOracle_encBoolTable) enc

end Cslib.Complexity
