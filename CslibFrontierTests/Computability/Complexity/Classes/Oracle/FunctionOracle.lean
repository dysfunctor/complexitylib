/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.Oracle.FunctionOracle
import CslibFrontier.Computability.Complexity.Classes.Oracle.BakerGillSolovay
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Finite
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Tactic.PolyTime

/-!
# Tests for `CslibFrontier.Computability.Complexity.Classes.Oracle.FunctionOracle`

Strict `module` tests exercising `PWithFunctionOracle`, `NPWithFunctionOracle`,
`ComputableInPolyTimeWithOracle.of_functionOracle`, `PWithFunctionOracle_subset_PWithOracle`, and
`NPWithFunctionOracle_subset_NPWithOracle` on a genuine 2-bit function oracle whose leading bit is
constantly `false` and whose second bit carries membership in an oracle language `A`, including
holding and non-membership witnesses, a concrete witness-reading `NPWithFunctionOracle` verifier,
and a non-Boolean word-output call to `of_functionOracle`.
-/

public section

namespace CslibFrontierTests.Computability.Complexity.Classes.Oracle.FunctionOracle

open Cslib Cslib.Complexity Cslib.Probability _root_.Turing.MultiTapeTM

open Classical in
/-- A 2-bit function oracle whose first bit is always `false` and whose second bit decides
`w ∈ A`. -/
noncomputable def pairOracle (A : Set (List Bool)) (w : List Bool) : List Bool :=
  [false, decide (w ∈ A)]

private theorem computableInPolyTimeWithOracle_pairOracle (A : Set (List Bool)) :
    ComputableInPolyTimeWithOracle A (pairOracle A) encBits encBits :=
  (computableInPolyTimeWithOracle_mem A).map
    (ComputableInPolyTime.of_finite (encOut := encBits) fun b : Bool => [false, b])

private theorem computableInPolyTime_secondBit :
    ComputableInPolyTime (fun r : List Bool => (r.drop 1).headD false) encBits encBool :=
  Decoder.bool.computableInPolyTime.comp (ComputableInPolyTime.bitsDropWithInput .id' (.const 1))

/-- An input-reading program that reads bit `1` of the 2-bit reply decides `A` in
`PWithFunctionOracle (pairOracle A) encBits`. -/
example (A : Set (List Bool)) : A ∈ PWithFunctionOracle (pairOracle A) encBits := by
  classical
  let prog (w : List Bool) : WordQueryComp Unit Bool :=
    (fun r => (r.drop 1).headD false) <$> (List.take 2 <$> OracleComp.query ((), w))
  refine ⟨prog, ?_, fun w => ?_⟩
  · simpa only [prog, OracleComp.interpret_map, OracleComp.interpret_query] using
      (IsOraclePPTOn.query_take (input := encBits) () .id' (.const 2)).map
        computableInPolyTime_secondBit
  · simp only [prog, OracleComp.interpret_map, OracleComp.interpret_query]
    change w ∈ A ↔ (((pairOracle A w).take 2).drop 1).headD false = true
    simp [pairOracle]

/-- Direct non-Boolean call to `ComputableInPolyTimeWithOracle.of_functionOracle`: reading the full
2-bit word reply of `pairOracle A` is computable in polynomial time relative to `A`. -/
example (A : Set (List Bool)) :
    ComputableInPolyTimeWithOracle A (pairOracle A) encBits encBits := by
  let prog (w : List Bool) : WordQueryComp Unit (List Bool) :=
    List.take 2 <$> OracleComp.query ((), w)
  have hprog : IsOraclePPTOn encBits encBits
      (fun w => OracleComp.interpret ProbOracleComp.query (prog w)) := by
    simpa only [prog, OracleComp.interpret_map, OracleComp.interpret_query] using
      IsOraclePPTOn.query_take (input := encBits) () .id' (.const 2)
  have h := ComputableInPolyTimeWithOracle.of_functionOracle
    (computableInPolyTimeWithOracle_pairOracle A) hprog
  have heq : (fun w => OracleComp.interpret (m := Id) (fun q => pairOracle A q.2) (prog w)) =
      pairOracle A := funext fun w => by
    simp only [prog, OracleComp.interpret_map, OracleComp.interpret_query]
    change (pairOracle A w).take 2 = pairOracle A w
    simp [pairOracle]
  exact heq ▸ h

/-- Failing instance: `PWithFunctionOracle (pairOracle B) encBits` is non-vacuous — some oracle `B`
leaves `unaryLengthLanguage B` outside `PWithFunctionOracle (pairOracle B) encBits`. -/
example : ∃ B : Set (List Bool),
    unaryLengthLanguage B ∉ PWithFunctionOracle (pairOracle B) encBits := by
  obtain ⟨B, hB⟩ := exists_unaryLengthLanguage_notMem_PWithOracle
  exact ⟨B, fun hmem =>
    hB (PWithFunctionOracle_subset_PWithOracle (computableInPolyTimeWithOracle_pairOracle B)
      encBits hmem)⟩

/-- A concrete certificate-reading verifier against the 2-bit `pairOracle A` places the
equal-length membership language in `NPWithFunctionOracle (pairOracle A) encBits` and hence, via
`NPWithFunctionOracle_subset_NPWithOracle`, in `NPWithOracle A encBits`. -/
example (A : Set (List Bool)) :
    {w : List Bool | ∃ u : List Bool, u.length = w.length ∧ u ∈ A} ∈
        NPWithFunctionOracle (pairOracle A) encBits ∧
      {w : List Bool | ∃ u : List Bool, u.length = w.length ∧ u ∈ A} ∈
        NPWithOracle A encBits := by
  classical
  -- Witnesses are words of the instance's length in `A`; the program checks the length and asks
  -- the oracle for membership.
  let prog (p : List Bool × List Bool) : WordQueryComp Unit Bool :=
    (fun r => decide (p.2.length = p.1.length) && (r.drop 1).headD false) <$>
      (List.take 2 <$> OracleComp.query ((), p.2))
  have hmem : {w : List Bool | ∃ u : List Bool, u.length = w.length ∧ u ∈ A} ∈
      NPWithFunctionOracle (pairOracle A) encBits := by
    refine ⟨{p | p.2.length = p.1.length ∧ p.2 ∈ A}, ⟨id, .id, fun x hx => by simp [hx.1]⟩,
      ⟨prog, ?_, fun p => ?_⟩, ?_⟩
    · simpa only [prog, OracleComp.interpret_map, OracleComp.interpret_query] using
        (IsOraclePPTOn.query_take (input := encProd encBits encBits) ()
          (.snd encBits encBits) (.const 2)).map_with (output := encBool)
          (f := fun (p : List Bool × List Bool) (r : List Bool) =>
            decide (p.2.length = p.1.length) && (r.drop 1).headD false) (by polytime)
    · simp only [prog, OracleComp.interpret_map, OracleComp.interpret_query]
      change (p.2.length = p.1.length ∧ p.2 ∈ A) ↔
        (decide (p.2.length = p.1.length) &&
          (((pairOracle A p.2).take 2).drop 1).headD false) = true
      simp [pairOracle]
    · ext w
      simp [Set.mem_image]
  exact ⟨hmem, NPWithFunctionOracle_subset_NPWithOracle
    (computableInPolyTimeWithOracle_pairOracle A) encBits hmem⟩

/-- Canonical and non-canonical boundary on `canonicalFunctionOracle`: canonical `encBool` inputs
return the negated bit, while non-canonical length-2 words return `[]`. -/
example :
    canonicalFunctionOracle Decoder.bool (! ·) encBool [true] = [false] ∧
      canonicalFunctionOracle Decoder.bool (! ·) encBool [true, false] = [] := by
  refine ⟨canonicalFunctionOracle_enc Decoder.bool (! ·) encBool true, ?_⟩
  exact canonicalFunctionOracle_nonCanonical Decoder.bool (! ·) encBool fun b h => by
    cases b <;> cases h

open Classical in
/-- Exact coincidence `P^V = P^A` and `NP^V = NP^A` for a canonical word-returning characteristic
function oracle `canonicalFunctionOracle Decoder.bits (fun w => decide (w ∈ A)) encBool`. -/
example (A : Set (List Bool)) :
    let V := canonicalFunctionOracle Decoder.bits (fun w => decide (w ∈ A)) encBool
    PWithFunctionOracle V encBits = PWithOracle A encBits ∧
      NPWithFunctionOracle V encBits = NPWithOracle A encBits ∧
      P encBits ⊆ PWithFunctionOracle V encBits ∧
      NP encBits ⊆ NPWithFunctionOracle V encBits := by
  let V := canonicalFunctionOracle Decoder.bits (fun w => decide (w ∈ A)) encBool
  have hV : ComputableInPolyTimeWithOracle A V encBits encBits :=
    (computableInPolyTimeWithOracle_mem A).canonicalFunctionOracle Decoder.bits
  have hA : A ∈ PWithFunctionOracle V encBits := by
    refine ⟨fun w => (fun r => decide (r = [true])) <$> (List.take 1 <$> OracleComp.query ((), w)),
      ?_, fun w => ?_⟩
    · simpa only [OracleComp.interpret_map, OracleComp.interpret_query] using
        (IsOraclePPTOn.query_take (input := encBits) () ComputableInPolyTime.id'
          (ComputableInPolyTime.const 1)).map
          (ComputableInPolyTime.id'.decide_eq' (ComputableInPolyTime.const [true]))
    · dsimp only [V]
      simp only [OracleComp.interpret_map, OracleComp.interpret_query]
      change w ∈ A ↔ decide (List.take 1
        (canonicalFunctionOracle Decoder.bits (fun w => decide (w ∈ A)) encBool (encBits w)) =
        [true]) = true
      rw [canonicalFunctionOracle_enc, encBool_apply]
      by_cases hw : w ∈ A <;> simp [hw]
  exact ⟨PWithFunctionOracle_eq_PWithOracle hV hA encBits,
    NPWithFunctionOracle_eq_NPWithOracle hV hA encBits,
    P_subset_PWithFunctionOracle V encBits,
    NP_subset_NPWithFunctionOracle V encBits⟩

/-- A word oracle agreeing with `pairOracle A` on canonical `encBool` inputs `[b]` and using a
non-empty polynomial-time fallback `fun w => w ++ [true]` on non-canonical words remains computable
in polynomial time relative to `A` via `of_agreeOnCanonical`. -/
example (A : Set (List Bool)) :
    let V : List Bool → List Bool := fun w =>
      if encBool (Decoder.bool.decode w) = w then pairOracle A w else w ++ [true]
    ComputableInPolyTimeWithOracle A V encBits encBits ∧
      V [] = [true] ∧ V [true, false] = [true, false, true] := by
  dsimp only
  have hpoly : ComputableInPolyTime (fun b : Bool => [b]) encBool encBits :=
    ComputableInPolyTime.of_finite (encIn := encBool) (encOut := encBits) fun b => [b]
  refine ⟨((computableInPolyTimeWithOracle_pairOracle A).preprocess hpoly).of_agreeOnCanonical
    Decoder.bool (fallback := fun w => w ++ [true]) (by polytime)
    (fun b => by rw [Decoder.bool.decode_enc, ite_eq_left rfl, encBool_apply, encBits_apply])
    fun w hw => ite_eq_right (hw _), by simp [encBool_apply], by simp [encBool_apply]⟩

end CslibFrontierTests.Computability.Complexity.Classes.Oracle.FunctionOracle
