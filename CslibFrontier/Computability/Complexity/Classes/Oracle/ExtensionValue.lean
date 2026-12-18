/-
Copyright (c) 2026 Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Oracle.Extension
public import CslibFrontier.Computability.Complexity.Classes.Oracle.FunctionOracle
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Basic
import CslibFrontier.Computability.Complexity.Classes.Oracle.Deterministic
import CslibFrontier.Computability.Complexity.Classes.Oracle.QueryBit
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Tactic.PolyTime

/-!
# Replies of an extension oracle that are whole values

The oracle machines of [AaronsonWigderson2009], Definition 2.2, query the polynomial of a field at
a point and receive an element of the field. The language of an extension oracle
(`Cslib.Complexity.ExtensionOracle.language`) answers one bit of that element. This module shows
that nothing is lost: a polynomial-time machine that receives whole values can be simulated in
polynomial time with the language.

## The convention for whole values

A request writes the field and the point as a query of the language does: the characteristic, the
coefficients of a monic irreducible modulus, and each coordinate of the point in the power basis,
with numbers in binary. The two positions of the query word are ignored. The reply
(`Cslib.Complexity.ExtensionOracle.valueOracle`) is the whole value, its coefficients in the power
basis written as those of a coordinate of the point are written
(`Cslib.Complexity.ExtensionOracle.valueOracle_encExtensionQuery`). So a request is at least as
long as the number of variables and as the degree of the field.

## The simulation

The reply is assembled from one bit query for each of the `size p` low-order bits of each of the
`deg f` coefficients, and these queries are computed from the request in polynomial time. So the
value oracle is computable in polynomial time relative to the language
(`Cslib.Complexity.ExtensionOracle.computableInPolyTimeWithOracle_valueOracle`), and every problem
decided in polynomial time with whole values is in `P` relative to the language
(`Cslib.Complexity.ExtensionOracle.PWithFunctionOracle_valueOracle_subset`), and likewise for `NP`
(`Cslib.Complexity.ExtensionOracle.NPWithFunctionOracle_valueOracle_subset`).

## Main definitions

* `Cslib.Complexity.ExtensionQueryData.decoder`: the decoder of the fields of queries.
* `Cslib.Complexity.ExtensionOracle.valueOracle`: the replies that are whole values.

## Main results

* `Cslib.Complexity.ExtensionOracle.valueOracle_encExtensionQuery`: the reply to a query is the
  value at its point.
* `Cslib.Complexity.ExtensionOracle.computableInPolyTimeWithOracle_valueOracle`,
  `Cslib.Complexity.ExtensionOracle.PWithFunctionOracle_valueOracle_subset`,
  `Cslib.Complexity.ExtensionOracle.NPWithFunctionOracle_valueOracle_subset`: whole values are
  obtained from the language in polynomial time.

## References

* [S. Aaronson and A. Wigderson, *Algebrization: a new barrier in complexity theory*]
  [AaronsonWigderson2009], Definitions 2.2 and 2.3.
-/

public section

namespace Cslib.Complexity

open BitString Turing.MultiTapeTM

/-- The decoder of the fields of queries. -/
def ExtensionQueryData.decoder : Decoder encExtensionQueryData :=
  (Decoder.pair .nat (.pair (.list .nat) (.pair (.list (.list .nat)) (.pair .nat .nat)))).map
    (fun ⟨p, fl, z, i, j⟩ => ⟨p, fl, z, i, j⟩)
    (fun d => (d.characteristic, d.modulus, d.point, d.coefficient, d.bit))
    (fun _ => rfl) fun ⟨_, _, _, _, _⟩ => rfl

/-- The degree of the field read from the request `w`: the number of coefficients of its
modulus. -/
private def degreeRead (w : List Bool) : ℕ := (ExtensionQueryData.decoder.decode w).modulus.length

/-- The number of binary digits of the characteristic read from the request `w`. -/
private def widthRead (w : List Bool) : ℕ :=
  (ExtensionQueryData.decoder.decode w).characteristic.size

/-- The word of the query that has the field and point read from the request `w` and asks for bit
`j` of coefficient `i`. -/
private def bitRequest (w : List Bool) (i j : ℕ) : List Bool :=
  let q := ExtensionQueryData.decoder.decode w
  encExtensionQueryData ⟨q.characteristic, q.modulus, q.point, i, j⟩

/-- The framed list of the numbers in consecutive blocks of `p.2`, as many blocks and as long as
the request `p.1` asks for. -/
private def blockNumbers (p : List Bool × List Bool) : List Bool :=
  encList encNat <| (List.range (degreeRead p.1)).map fun i =>
    ofBits <| (p.2.drop (i * widthRead p.1)).take (widthRead p.1)

@[local fun_prop]
private theorem computableInPolyTime_degreeRead :
    ComputableInPolyTime degreeRead encBits encUnary :=
  (ComputableInPolyTime.length encNat).comp
    (encExtensionQueryData_modulus_polyTime ExtensionQueryData.decoder.computableInPolyTime)

@[local fun_prop]
private theorem computableInPolyTime_widthRead :
    ComputableInPolyTime widthRead encBits encUnary :=
  ComputableInPolyTime.binary_size.comp
    (encExtensionQueryData_characteristic_polyTime ExtensionQueryData.decoder.computableInPolyTime)

/-- The `k`-th bit request of a request word, counting bits across coefficients, is computed in
polynomial time. -/
private theorem computableInPolyTime_bitRequest :
    ComputableInPolyTime
      (fun p : List Bool × ℕ => bitRequest p.1 (p.2 / widthRead p.1) (p.2 % widthRead p.1))
      (encProd encBits encUnary) encBits := by
  have _ := ExtensionQueryData.decoder.computableInPolyTime
  exact (encExtensionQueryData_mk_polyTime (by polytime) (by polytime) (by polytime)
    (by polytime) (by polytime)).encoding_comp

private theorem computableInPolyTime_blockNumbers :
    ComputableInPolyTime blockNumbers (encProd encBits encBits) encBits :=
  (ComputableInPolyTime.mapWithInput (by polytime)
    (ComputableInPolyTime.bitsToNat.comp (by polytime))).encoding_comp

namespace ExtensionOracle

variable {A : Set (List Bool)} {d : ℕ}

open Classical in
/-- **The value oracle of an extension oracle** under a naming. A request is read as the fields of
a query, and its two positions are ignored. The reply lists one number for each coefficient of the
modulus read, with the low-order bits answered by the language of the extension, as many bits as
the characteristic read has. On the word of a query these are the coefficients of the value at its
point (`valueOracle_encExtensionQuery`); the replies to other words play no role for a machine that
only asks queries. -/
noncomputable def valueOracle (E : ExtensionOracle A d) (ν : FieldNaming) (w : List Bool) :
    List Bool :=
  encList encNat <| (List.range (degreeRead w)).map fun i =>
    ofBits <| (List.range (widthRead w)).map fun j => decide (bitRequest w i j ∈ E.language ν)

/-- **The reply to a query is the value at its point**: the coefficients in the power basis of the
code, from the constant term up, as representatives below the characteristic, written as the
coefficients of a coordinate of the point are written. The two positions of the query play no
role. -/
theorem valueOracle_encExtensionQuery (E : ExtensionOracle A d) (ν : FieldNaming)
    (q : ExtensionQuery) :
    E.valueOracle ν (encExtensionQuery q) =
      encList encNat (List.ofFn fun i : Fin q.code.f.natDegree =>
        ((AdjoinRoot.modByMonicHom q.code.monic (E.value ν q.code q.point)).coeff i).val) := by
  classical
  have : NeZero q.code.p := ⟨q.code.prime.out.ne_zero⟩
  have hdec : ExtensionQueryData.decoder.decode (encExtensionQuery q) = q.data :=
    ExtensionQueryData.decoder.decode_enc q.data
  have hmem (i j : ℕ) : bitRequest (encExtensionQuery q) i j ∈ E.language ν ↔
      ((AdjoinRoot.modByMonicHom q.code.monic
        (E.value ν q.code q.point)).coeff i).val.testBit j = true := by
    have h : bitRequest (encExtensionQuery q) i j =
        encExtensionQuery ⟨q.code, q.point, i, j⟩ := by
      unfold bitRequest
      rw [hdec]
      rfl
    rw [h]
    exact encExtensionQuery.injective.mem_set_image
  have hdegree : degreeRead (encExtensionQuery q) = q.code.f.natDegree := by
    simp [degreeRead, hdec, ExtensionQuery.data]
  have hwidth : widthRead (encExtensionQuery q) = q.code.p.size := by
    rw [widthRead, hdec]
    rfl
  unfold valueOracle
  rw [hwidth]
  refine congrArg _ (List.ext_getElem (by simp [hdegree]) fun i _ _ => ?_)
  simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
  set v := ((AdjoinRoot.modByMonicHom q.code.monic (E.value ν q.code q.point)).coeff i).val
    with hv
  have hbits : ((List.range q.code.p.size).map fun j =>
      decide (bitRequest (encExtensionQuery q) i j ∈ E.language ν)) = lowBits q.code.p.size v :=
    List.map_congr_left fun j _ => by
      rw [Bool.eq_iff_iff, decide_eq_true_iff, hmem]
  rw [hbits]
  exact (lsbValue_eq_foldr_bit _).symm.trans
    (lsbValue_lowBits ((ZMod.val_lt _).trans (Nat.lt_size_self _)))

/-- **Whole values are obtained from the language in polynomial time**: the value oracle is
computable in polynomial time relative to the language of the extension, with one query for each
bit of each coefficient. -/
theorem computableInPolyTimeWithOracle_valueOracle (E : ExtensionOracle A d) (ν : FieldNaming) :
    ComputableInPolyTimeWithOracle (E.language ν) (E.valueOracle ν) encBits encBits := by
  classical
  let req (w : List Bool) (k : ℕ) : List Bool := bitRequest w (k / widthRead w) (k % widthRead w)
  let count (w : List Bool) : ℕ := degreeRead w * widthRead w
  have hreq : ComputableInPolyTime (fun p : List Bool × ℕ => req p.1 p.2)
      (encProd encBits encUnary) encBits := computableInPolyTime_bitRequest
  have hcount : ComputableInPolyTime count encBits encUnary := by polytime [count]
  refine ⟨fun w => (fun bits => blockNumbers (w, bits)) <$> readBitsProgram req count w, ?_,
    fun w => ?_⟩
  · refine Probability.IsOraclePPTOn.isOraclePolyTimeOn ?_
    simpa only [OracleComp.interpret_map] using
      (isOraclePPTOn_readBitsProgram hreq hcount).map_with
        (f := fun w bits => blockNumbers (w, bits)) computableInPolyTime_blockNumbers
  · rw [OracleComp.interpret_map, interpret_readBitsProgram]
    change encList encNat ((List.range (degreeRead w)).map _) = _
    unfold valueOracle
    refine congrArg (encList encNat ·) (List.map_congr_left fun i hi => congrArg ofBits ?_)
    have hi : i < degreeRead w := List.mem_range.mp hi
    have hblock : widthRead w ≤ degreeRead w * widthRead w - i * widthRead w := by
      rw [← Nat.sub_mul]
      exact Nat.le_mul_of_pos_left _ (by omega)
    refine List.ext_getElem (by simpa [count] using hblock) fun j hj _ => ?_
    have hj : j < widthRead w := lt_of_lt_of_le hj (List.length_take_le _ _)
    have hdiv : (i * widthRead w + j) / widthRead w = i := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hj, Nat.zero_add]
    have hmod : (i * widthRead w + j) % widthRead w = j := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
    simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn, List.getElem_map,
      List.getElem_range, req, hdiv, hmod]

/-- **A machine receiving whole values is simulated by one querying the language**: every problem
decided in polynomial time with the value oracle is in `P` relative to the language of the
extension. -/
theorem PWithFunctionOracle_valueOracle_subset (E : ExtensionOracle A d) (ν : FieldNaming)
    {α : Type} (enc : α ↪ List Bool) :
    PWithFunctionOracle (E.valueOracle ν) enc ⊆ PWithOracle (E.language ν) enc :=
  PWithFunctionOracle_subset_PWithOracle (E.computableInPolyTimeWithOracle_valueOracle ν) enc

/-- **A nondeterministic machine receiving whole values is simulated by one querying the
language**: every problem with verifiers decided in polynomial time with the value oracle is in
`NP` relative to the language of the extension. -/
theorem NPWithFunctionOracle_valueOracle_subset (E : ExtensionOracle A d) (ν : FieldNaming)
    {α : Type} (enc : α ↪ List Bool) :
    NPWithFunctionOracle (E.valueOracle ν) enc ⊆ NPWithOracle (E.language ν) enc :=
  NPWithFunctionOracle_subset_NPWithOracle (E.computableInPolyTimeWithOracle_valueOracle ν) enc

end ExtensionOracle

end Cslib.Complexity
