/-
Copyright (c) 2026 Abdulrahman Diaa, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Probabilistic.Oracle.Parameter
public import CslibFrontier.Crypto.Computational.GPVIBE.IBEEager
public import CslibFrontier.Crypto.Computational.LWE.Basic
public import CslibFrontier.Crypto.Computational.LWE.DualRegev.Security
public import CslibFrontier.Languages.Probabilistic.Oracle.Substitution

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Prefix
import CslibFrontier.Computability.Probabilistic.Oracle.RunState
import CslibFrontier.Crypto.Game.Hybrid
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.List.SortedAssoc
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.Uniform.DyadicSum
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.UniformRelabel

/-!
# Computable Bit-Word Reduction and `IsPPT` Realization for `GPVIBE`

Realizes the eager `(m + 1)`-sample Decision-LWE distinguisher `gpvIBELWEAdv` from
`CslibFrontier.Crypto.Computational.GPVIBE.IBEEager` as a uniform strict-PPT `LWE.Distinguisher`
(`gpvWordLWEDistinguisher` and `isPPT_gpvWordLWEDistinguisher`), using:

* binary-word extraction (`gpvLWEExtractA`, `gpvLWEExtractUSlot`, `DualRegev.lweExtractChallenge`),
  direct `mod 2 ^ w` syndrome evaluation (`gpvSyndromeWord`), and framed integer-list preimage
  encoding (`gpvEncodePre`, `gpvVecOfList`);
* a uniform strict-PPT stateful simulator oracle (`gpvWordSimOracle`) verified via `realize_ppt` and
  `IsOraclePPTOn.isPPTOn_runState`;
* exact dyadic target-slot sampling via `ProbComp.sampleDyadicIndex (q₁ κ + 1)` whose abort branch
  returns the fresh challenge bit `bit`, giving the exact scaling identity
  `gpvIBELWEProb_eq_dyadic_mul_advantage` via `Probability.mul_uniform_eq_padded_ite` and
  `Game.advantage_eq_mul_of_sub_eq`.

This implements the computable word-level LWE distinguisher and PPT reduction half of `#13801`
item 1; concrete `gpvMPTrapdoorIdeal` PPT instantiation, primary-source verification, and
`CslibFrontierResults/` registration remain tracked in `#13801` items 2–3 alongside `#6861`,
`#1213`, and `#640`.

## Main definitions

* `Cslib.Crypto.GPVIBE.encGPVChallenge`: framed `enc_structure` encoding for
  `GPVIBEChallenge (List Bool)`.
* `Cslib.Crypto.GPVIBE.GPVWordAdversary`, `Cslib.Crypto.GPVIBE.GPVWordAdversary.toTyped`:
  word-level two-stage adaptive ROM adversary and canonical untruncated adapter compiling bit-word
  `(choose, guess)` programs into a typed `GPVIBEAdversary n m w (List Bool)`.
* `Cslib.Crypto.GPVIBE.GPVWordAdversaryFamily`,
  `Cslib.Crypto.GPVIBE.GPVWordAdversaryFamily.atParam`,
  `Cslib.Crypto.GPVIBE.GPVWordAdversaryFamily.IsPPT`: parameter-indexed word-level `GPVIBE`
  adversary family, parameter specialization, and uniform strict oracle-PPT predicate.
* `Cslib.Crypto.GPVIBE.gpvEncodeSyndrome`, `Cslib.Crypto.GPVIBE.gpvEncodePre`,
  `Cslib.Crypto.GPVIBE.gpvVecOfList`: canonical binary encodings and zero-padded list decoder.
* `Cslib.Crypto.GPVIBE.gpvWordLWEDistinguisher`: computable `(m + 1)`-sample Decision-LWE
  distinguisher realizing `gpvIBELWEAdv` with dyadic target-slot sampling.

## Main results

* `Cslib.Crypto.GPVIBE.isPPT_gpvWordLWEDistinguisher`: uniform strict-PPT certificate
  (`LWE.Distinguisher.IsPPT`) for `gpvWordLWEDistinguisher`.
* `Cslib.Crypto.GPVIBE.gpvIBELWEProb_eq_dyadic_mul_advantage`,
  `Cslib.Crypto.GPVIBE.mul_gpvIBELWEProb_le_advantage`: exact dyadic-scaling identity and bound
  relating `gpvIBELWEProb` on `(ProbComp.eval (D_prog κ)).map (gpvVecOfList (m κ))` to
  `LWE.advantage` of `gpvWordLWEDistinguisher`.
-/

public section

namespace Cslib.Crypto.GPVIBE

open Cslib.Probability Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

/-- Framed encoding of `GPVIBEChallenge (List Bool)` into bit lists via `enc_structure`. -/
enc_structure encGPVChallenge : GPVIBEChallenge (List Bool) where
  idStar : encBits, m₀ : encBool, m₁ : encBool, state : encBits

/-- Word-level two-stage oracle adversary over `Operation := Bool` (`false` = `Extract`,
`true` = `H`) for `GPVIBE`. -/
structure GPVWordAdversary where
  /-- Stage 1: given encoded public matrix `A`, query `Extract`/`H` and output a challenge. -/
  choose : List Bool → FunctionOracleComp Bool (GPVIBEChallenge (List Bool))
  /-- Stage 2: given `(state, serialized ct)`, query `Extract`/`H` and output a bit. -/
  guess : List Bool → List Bool → FunctionOracleComp Bool Bool

/-- Compile a `GPVWordAdversary` without state truncation to a typed
`GPVIBEAdversary n m w (List Bool)` using preimage and digest encoders (`encodePre`, `encodeH`). -/
@[expose] def GPVWordAdversary.toTyped (n m w : ℕ)
    (encodePre : (Fin m → ℤ) → List Bool)
    (encodeH : (Fin n → ZMod (2 ^ w)) → List Bool)
    (adv : GPVWordAdversary) : GPVIBEAdversary n m w (List Bool) where
  choose A := ProbOracleComp.simulate
    (fun (q : Bool × List Bool) =>
      if q.1 then
        encodeH <$> ProbOracleComp.query (spec := GPVIBEOracleSpec n m w (List Bool)) (Sum.inr q.2)
      else
        encodePre <$>
          ProbOracleComp.query (spec := GPVIBEOracleSpec n m w (List Bool)) (Sum.inl q.2))
    (adv.choose (Cslib.Matrix.toBinary A))
  guess st ct := ProbOracleComp.simulate
    (fun (q : Bool × List Bool) =>
      if q.1 then
        encodeH <$> ProbOracleComp.query (spec := GPVIBEOracleSpec n m w (List Bool)) (Sum.inr q.2)
      else
        encodePre <$>
          ProbOracleComp.query (spec := GPVIBEOracleSpec n m w (List Bool)) (Sum.inl q.2))
    (adv.guess st (DualRegev.serializeCiphertext ct))

/-- Parameter-indexed word-level two-stage adaptive ROM adversary for `GPVIBE`. -/
structure GPVWordAdversaryFamily where
  /-- Stage 1: given unary security parameter and binary `A`, query `(Extract, H)` and choose
  `(id*, m₀, m₁, state)`. -/
  choose : ℕ → List Bool → FunctionOracleComp Bool (GPVIBEChallenge (List Bool))
  /-- Stage 2: given unary security parameter, saved state, and serialized ciphertext, query
  `(Extract, H)` and output a distinguishing bit. -/
  guess : ℕ → List Bool → List Bool → FunctionOracleComp Bool Bool

/-- Specialize a `GPVWordAdversaryFamily` at security parameter `κ` to a `GPVWordAdversary`. -/
@[expose] def GPVWordAdversaryFamily.atParam (adv : GPVWordAdversaryFamily) (κ : ℕ) :
    GPVWordAdversary where
  choose := adv.choose κ
  guess := adv.guess κ

/-- Uniform strict oracle PPT admissibility for both stages of a `GPVWordAdversaryFamily`. -/
@[expose] def GPVWordAdversaryFamily.IsPPT (adv : GPVWordAdversaryFamily) : Prop :=
  IsOraclePPT (Operation := Bool) encGPVChallenge adv.choose ∧
    IsOraclePPTOn (Operation := Bool) (encProd encUnary (encProd encBits encBits)) encBool
      (fun x => adv.guess x.1 x.2.1 x.2.2)

/-- Canonical `n * w`-bit row-vector encoding of a digest `u : Fin n → ZMod (2 ^ w)`. -/
@[expose] def gpvEncodeSyndrome (n w : ℕ) (u : Fin n → ZMod (2 ^ w)) : List Bool :=
  Cslib.Matrix.toBinary (_root_.Matrix.of fun _ : Fin 1 => u)

/-- Framed binary integer list encoding of a preimage vector `e : Fin m → ℤ`. -/
@[expose] def gpvEncodePre (m : ℕ) (e : Fin m → ℤ) : List Bool :=
  encList encIntBin (List.ofFn e)

/-- Total decoder from `List ℤ` to `Fin m → ℤ` (zero-padded). -/
@[expose] def gpvVecOfList (m : ℕ) (zs : List ℤ) : Fin m → ℤ :=
  fun i => zs.getD i.val 0

private def gpvLWEExtractA (n m w : ℕ) (lweWord : List Bool) : List Bool :=
  (List.range m).flatMap fun i =>
    (List.range n).flatMap fun j =>
      Cslib.BitString.lowBits w (Cslib.Matrix.binaryEntry (n + 1) w lweWord (i + 1) (j + 1))

private def gpvLWEExtractUSlot (n w : ℕ) (lweWord : List Bool) : List Bool :=
  (List.range n).flatMap fun j =>
    Cslib.BitString.lowBits w (Cslib.Matrix.binaryEntry (n + 1) w lweWord 0 (j + 1))

private def gpvSyndromeWord (n m w : ℕ) (aWord : List Bool) (zs : List ℤ) : List Bool :=
  (List.range n).flatMap fun j =>
    Cslib.BitString.lowBits w
      (((((List.range m).map fun i =>
          zs.getD i 0 * (Cslib.Matrix.binaryEntry n w aWord i j : ℤ)).sum).emod
        ((2 ^ w : ℕ) : ℤ)).toNat)

private def gpvEncodePreList (m : ℕ) (zs : List ℤ) : List Bool :=
  encList encIntBin ((List.range m).map fun i => zs.getD i 0)

private theorem gpvEncodePreList_eq (m : ℕ) (zs : List ℤ) :
    gpvEncodePreList m zs = gpvEncodePre m (gpvVecOfList m zs) := by
  unfold gpvEncodePreList gpvEncodePre gpvVecOfList
  congr 1
  apply List.ext_getElem (by simp)
  intro i hi _
  simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]

private theorem gpvEncodePreList_zero (m : ℕ) :
    gpvEncodePreList m [] = gpvEncodePre m 0 := by
  rw [gpvEncodePreList_eq]
  rfl

private theorem length_gpvSyndromeWord_eq (n m w : ℕ) (aWord : List Bool) (zs : List ℤ) :
    (gpvSyndromeWord n m w aWord zs).length = n * w := by
  unfold gpvSyndromeWord
  rw [List.length_flatMap,
    List.map_congr_left (fun _ _ => Cslib.BitString.length_lowBits _ _),
    List.map_const', List.sum_replicate, List.length_range, smul_eq_mul]

private theorem length_gpvLWEExtractUSlot (n w : ℕ) (lweWord : List Bool) :
    (gpvLWEExtractUSlot n w lweWord).length = n * w := by
  unfold gpvLWEExtractUSlot
  rw [List.length_flatMap,
    List.map_congr_left (fun _ _ => Cslib.BitString.length_lowBits _ _),
    List.map_const', List.sum_replicate, List.length_range, smul_eq_mul]

private theorem gpvLWEExtractA_toBinary {n m w : ℕ}
    (M : _root_.Matrix (Fin (m + 1)) (Fin (n + 1)) (ZMod (2 ^ w))) :
    gpvLWEExtractA n m w (Cslib.Matrix.toBinary M) =
      Cslib.Matrix.toBinary (_root_.Matrix.of fun i j => M i.succ j.succ) := by
  unfold gpvLWEExtractA
  conv_rhs => rw [Cslib.Matrix.toBinary_eq]
  simp only [List.flatMap_def, List.map_range_eq_ofFn]
  refine congrArg List.flatten (congrArg List.ofFn (funext fun i =>
    congrArg List.flatten (congrArg List.ofFn (funext fun j => ?_))))
  rw [← Cslib.BitString.lowBits_mod_two_pow, ← ZMod.val_natCast, ← Fin.val_succ i, ← Fin.val_succ j,
    Cslib.Matrix.binaryEntry_toBinary M i.succ j.succ, Cslib.BitString.lowBits_eq_ofFn]
  rfl

private theorem gpvLWEExtractUSlot_toBinary {n m w : ℕ}
    (M : _root_.Matrix (Fin (m + 1)) (Fin (n + 1)) (ZMod (2 ^ w))) :
    gpvLWEExtractUSlot n w (Cslib.Matrix.toBinary M) =
      gpvEncodeSyndrome n w (fun j => M 0 j.succ) := by
  unfold gpvLWEExtractUSlot gpvEncodeSyndrome
  conv_rhs => rw [Cslib.Matrix.toBinary_eq]
  simp only [List.flatMap_def, List.map_range_eq_ofFn, List.ofFn_succ, List.ofFn_zero,
    List.flatten_cons, List.flatten_nil, List.append_nil]
  refine congrArg List.flatten (congrArg List.ofFn (funext fun j => ?_))
  have h0 := Cslib.Matrix.binaryEntry_toBinary M 0 j.succ
  simp only [Fin.val_zero, Fin.val_succ] at h0
  rw [← Cslib.BitString.lowBits_mod_two_pow, ← ZMod.val_natCast, h0,
    Cslib.BitString.lowBits_eq_ofFn]
  rfl

private theorem gpvSyndromeWord_toBinary {n m w : ℕ}
    (A : _root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w))) (zs : List ℤ) :
    gpvSyndromeWord n m w (Cslib.Matrix.toBinary A) zs =
      gpvEncodeSyndrome n w (GPVSignature.gpvSyndromeOf A (gpvVecOfList m zs)) := by
  unfold gpvSyndromeWord gpvEncodeSyndrome
  conv_rhs => rw [Cslib.Matrix.toBinary_eq]
  simp only [List.flatMap_def, List.map_range_eq_ofFn, List.ofFn_succ, List.ofFn_zero,
    List.flatten_cons, List.flatten_nil, List.append_nil]
  refine congrArg List.flatten (congrArg List.ofFn (funext fun j => ?_))
  have hval :
      (((((List.ofFn fun i : Fin m =>
          zs.getD i.val 0 * (Cslib.Matrix.binaryEntry n w (Cslib.Matrix.toBinary A) i.val j.val :
            ℤ)).sum).emod ((2 ^ w : ℕ) : ℤ)).toNat : ℕ)) =
        (GPVSignature.gpvSyndromeOf A (gpvVecOfList m zs) j).val := by
    have hsum :
        ((((List.ofFn fun i : Fin m =>
            zs.getD i.val 0 *
              (Cslib.Matrix.binaryEntry n w (Cslib.Matrix.toBinary A) i.val j.val : ℤ)).sum : ℤ) :
          ZMod (2 ^ w))) = GPVSignature.gpvSyndromeOf A (gpvVecOfList m zs) j := by
      simp only [List.sum_ofFn, Int.cast_sum, Int.cast_mul, Int.cast_natCast,
        Cslib.Matrix.binaryEntry_toBinary, GPVSignature.gpvSyndromeOf,
        DualRegev.castVector, gpvVecOfList, _root_.Matrix.vecMul, dotProduct]
    have hpos : (0 : ℤ) < (2 ^ w : ℕ) := by positivity
    have heq : (((((List.ofFn fun i : Fin m =>
        zs.getD i.val 0 * (Cslib.Matrix.binaryEntry n w (Cslib.Matrix.toBinary A) i.val j.val :
          ℤ)).sum % ((2 ^ w : ℕ) : ℤ)).toNat : ℕ) : ZMod (2 ^ w))) =
        GPVSignature.gpvSyndromeOf A (gpvVecOfList m zs) j := by
      rw [← hsum, ← Int.cast_natCast, Int.toNat_of_nonneg (Int.emod_nonneg _ hpos.ne'),
        ZMod.intCast_mod]
    have hlt : (((List.ofFn fun i : Fin m =>
        zs.getD i.val 0 * (Cslib.Matrix.binaryEntry n w (Cslib.Matrix.toBinary A) i.val j.val :
          ℤ)).sum % ((2 ^ w : ℕ) : ℤ)).toNat) < 2 ^ w := by
      have := Int.emod_lt_of_pos ((List.ofFn fun i : Fin m =>
        zs.getD i.val 0 * (Cslib.Matrix.binaryEntry n w (Cslib.Matrix.toBinary A) i.val j.val :
          ℤ)).sum) hpos
      omega
    change (((((List.ofFn fun i : Fin m =>
        zs.getD i.val 0 * (Cslib.Matrix.binaryEntry n w (Cslib.Matrix.toBinary A) i.val j.val :
          ℤ)).sum % ((2 ^ w : ℕ) : ℤ)).toNat : ℕ))) =
      (GPVSignature.gpvSyndromeOf A (gpvVecOfList m zs) j).val
    rw [← heq, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
  rw [hval, Cslib.BitString.lowBits_eq_ofFn]
  rfl

private def gpvTargetSlotNat (q_1 : ℕ) (keys : List (List Bool)) (idStar : List Bool) : ℕ :=
  let rev := keys.reverse
  if rev.idxOf idStar < q_1 ∧ idStar ∈ keys then rev.idxOf idStar else q_1

private theorem gpvTargetSlot_val_eq (q_1 : ℕ) (keys : List (List Bool)) (idStar : List Bool) :
    (gpvTargetSlot q_1 keys idStar).val = gpvTargetSlotNat q_1 keys idStar := by
  have hidx : @List.idxOf (List Bool) instBEqOfDecidableEq idStar keys.reverse =
      keys.reverse.idxOf idStar := by
    simp only [List.idxOf]
    congr 1
    funext x
    exact Bool.eq_iff_iff.mpr (by simp)
  simp only [gpvTargetSlot, gpvTargetSlotNat]
  split_ifs <;> first | exact hidx | rfl | (exfalso; simp_all)

private structure GPVWordSimState where
  cache : List (List Bool × (List Bool × Option (List Bool)))
  aborted : Bool

private enc_structure encGPVWordSimState : GPVWordSimState where
  cache : (encMemoCache encBits (encProd encBits (encSilentOption encBits))),
  aborted : encBool

private noncomputable def gpvWordSimOracle (n m w : ℕ) (D : ProbComp (List ℤ))
    (aWord uSlotWord : List Bool) (targetIdx : ℕ) (phase2Target : Option (List Bool))
    (request : Bool × List Bool) (state : GPVWordSimState) :
    ProbComp (List Bool × GPVWordSimState) :=
  phase2Target.elim
    ((state.cache.lookup request.2).elim
      (if state.cache.length = targetIdx then
        pure (if request.1 then uSlotWord else gpvEncodePreList m [],
          ⟨(request.2, (uSlotWord, none)) :: state.cache, state.aborted || !request.1⟩)
      else do
        let zs ← D
        let uWord := gpvSyndromeWord n m w aWord zs
        let eWord := gpvEncodePreList m zs
        pure (if request.1 then uWord else eWord,
          ⟨(request.2, (uWord, some eWord)) :: state.cache, state.aborted⟩))
      fun entry => entry.2.elim
        (pure (if request.1 then entry.1 else gpvEncodePreList m [],
          ⟨state.cache, state.aborted || !request.1⟩))
        (fun eWord => pure (if request.1 then entry.1 else eWord, state)))
    fun idStar =>
      if !request.1 && decide (request.2 = idStar) then
        pure (gpvEncodePreList m [], ⟨state.cache, true⟩)
      else
        (state.cache.lookup request.2).elim
          (do
            let zs ← D
            let uWord := gpvSyndromeWord n m w aWord zs
            let eWord := gpvEncodePreList m zs
            pure (if request.1 then uWord else eWord,
              ⟨(request.2, (uWord, some eWord)) :: state.cache, state.aborted⟩))
          fun entry => entry.2.elim
            (pure (if request.1 then entry.1 else gpvEncodePreList m [],
              ⟨state.cache, state.aborted || !request.1⟩))
            (fun eWord => pure (if request.1 then entry.1 else eWord, state))

section WordPolyTime

variable {α : Type} {input : α ↪ List Bool}

@[fun_prop]
private theorem computableInPolyTime_gpvLWEExtractA {n m w : α → ℕ} {lweWord : α → List Bool}
    (hn : ComputableInPolyTime n input encUnary)
    (hm : ComputableInPolyTime m input encUnary)
    (hw : ComputableInPolyTime w input encUnary)
    (hlwe : ComputableInPolyTime lweWord input encBits) :
    ComputableInPolyTime (fun a => gpvLWEExtractA (n a) (m a) (w a) (lweWord a)) input encBits := by
  realize_ppt [gpvLWEExtractA]

@[fun_prop]
private theorem computableInPolyTime_gpvLWEExtractUSlot {n w : α → ℕ} {lweWord : α → List Bool}
    (hn : ComputableInPolyTime n input encUnary)
    (hw : ComputableInPolyTime w input encUnary)
    (hlwe : ComputableInPolyTime lweWord input encBits) :
    ComputableInPolyTime (fun a => gpvLWEExtractUSlot (n a) (w a) (lweWord a)) input encBits := by
  realize_ppt [gpvLWEExtractUSlot]

@[fun_prop]
private theorem computableInPolyTime_gpvEncodePreList {m : α → ℕ} {zs : α → List ℤ}
    (hm : ComputableInPolyTime m input encUnary)
    (hzs : ComputableInPolyTime zs input (encList encIntBin)) :
    ComputableInPolyTime (fun a => gpvEncodePreList (m a) (zs a)) input encBits := by
  have hlist : ComputableInPolyTime (fun a => (List.range (m a)).map fun i => (zs a).getD i 0)
      input (encList encIntBin) := by
    refine Turing.MultiTapeTM.ComputableInPolyTime.listTabulate hm ?_
    exact Turing.MultiTapeTM.ComputableInPolyTime.listGetDWithInput (by fun_prop) (by fun_prop) 0
  exact hlist.of_enc_eq fun _ => by simp [gpvEncodePreList, encBits_apply]

@[fun_prop]
private theorem computableInPolyTime_gpvSyndromeWord {n m w : α → ℕ} {aWord : α → List Bool}
    {zs : α → List ℤ} (hn : ComputableInPolyTime n input encUnary)
    (hm : ComputableInPolyTime m input encUnary)
    (hw : ComputableInPolyTime w input encUnary)
    (ha : ComputableInPolyTime aWord input encBits)
    (hzs : ComputableInPolyTime zs input (encList encIntBin)) :
    ComputableInPolyTime (fun a => gpvSyndromeWord (n a) (m a) (w a) (aWord a) (zs a))
      input encBits := by
  realize_ppt [gpvSyndromeWord]

@[fun_prop]
private theorem computableInPolyTime_gpvTargetSlotNat {q_1 : α → ℕ} {keys : α → List (List Bool)}
    {idStar : α → List Bool} (hq : ComputableInPolyTime q_1 input encUnary)
    (hkeys : ComputableInPolyTime keys input (encList encBits))
    (hid : ComputableInPolyTime idStar input encBits) :
    ComputableInPolyTime (fun a => gpvTargetSlotNat (q_1 a) (keys a) (idStar a))
      input encUnary := by
  have hidx_find : ComputableInPolyTime
      (fun a => (keys a).reverse.findIdx (fun x => decide (x = idStar a))) input encUnary := by
    polytime
  have hidx : ComputableInPolyTime (fun a => (keys a).reverse.idxOf (idStar a)) input encUnary :=
    hidx_find.of_enc_eq fun a => congrArg encUnary (by
      simp only [List.idxOf]; congr 1; funext x; by_cases hx : x = idStar a <;> simp [hx])
  have hmem : ComputableInPolyTime (fun a => decide (idStar a ∈ keys a)) input encBool := by
    have hany : ComputableInPolyTime (fun a => (keys a).any (fun k => decide (k = idStar a)))
        input encBool := by
      polytime
    exact hany.of_enc_eq fun a => congrArg encBool (by
      rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq, List.any_eq_true]
      exact ⟨fun hm => ⟨idStar a, hm, rfl⟩, fun ⟨_, hm, heq⟩ => heq ▸ hm⟩)
  unfold gpvTargetSlotNat
  polytime

end WordPolyTime

private structure GPVWordCaller where
  n : ℕ
  m : ℕ
  w : ℕ
  aWord : List Bool
  uSlotWord : List Bool
  targetIdx : ℕ
  phase2Target : Option (List Bool)
  secParam : ℕ

private enc_structure encGPVWordCaller : GPVWordCaller where
  n : encUnary,
  m : encUnary,
  w : encUnary,
  aWord : encBits,
  uSlotWord : encBits,
  targetIdx : encUnary,
  phase2Target : (encSilentOption encBits),
  secParam : encUnary

private theorem isPPTOn_gpvWordSimOracle {D : ℕ → ProbComp (List ℤ)}
    (hD : IsPPTOn encUnary (encList encIntBin) D) :
    IsPPTOn (encHandlerCall encGPVWordCaller encBool encGPVWordSimState)
      (encProd encBits encGPVWordSimState)
      (fun x => gpvWordSimOracle x.1.n x.1.m x.1.w (D x.1.secParam) x.1.aWord x.1.uSlotWord
        x.1.targetIdx x.1.phase2Target x.2.1 x.2.2) := by
  have _ : IsPPTOn (encHandlerCall encGPVWordCaller encBool encGPVWordSimState)
      (encList encIntBin) (fun x : GPVWordCaller × (Bool × List Bool) × GPVWordSimState =>
        D x.1.secParam) :=
    hD.preprocess
      (prepare := fun x : GPVWordCaller × (Bool × List Bool) × GPVWordSimState => x.1.secParam)
      (by dsimp only [encHandlerCall]; fun_prop)
  have _ : ComputableInPolyTime
      (fun x : GPVWordCaller × (Bool × List Bool) × GPVWordSimState =>
        x.2.2.cache.lookup x.2.1.2)
      (encHandlerCall encGPVWordCaller encBool encGPVWordSimState)
      (encSilentOption (encProd encBits (encSilentOption encBits))) :=
    Turing.MultiTapeTM.ComputableInPolyTime.listLookup_with
      (by dsimp only [encHandlerCall]; fun_prop) (by dsimp only [encHandlerCall]; fun_prop)
  realize_ppt [gpvWordSimOracle, encHandlerCall]

private theorem length_encGPVWordSimState (s : GPVWordSimState) :
    (encGPVWordSimState s).length =
      2 * (encMemoCache encBits (encProd encBits (encSilentOption encBits)) s.cache).length +
        2 := by
  enc_len [encGPVWordSimState_apply]

private theorem length_encList_encIntBin_range_getD_le (m : ℕ) (zs : List ℤ) :
    (encList encIntBin ((List.range m).map fun i => zs.getD i 0)).length ≤
      m * (2 * (encList encIntBin zs).length + 3) := by
  rw [length_encList]
  have hterm : ∀ i ∈ (List.range m).map (fun i => zs.getD i 0),
      2 * (encIntBin i).length + 1 ≤ 2 * (encList encIntBin zs).length + 3 := by
    intro x hx
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
    by_cases hj : j < zs.length
    · have hmem : zs[j] ∈ zs := List.getElem_mem hj
      have hlen_x : (encIntBin (zs.getD j 0)).length ≤ (encList encIntBin zs).length := by
        rw [List.getD, List.getElem?_eq_getElem hj, Option.getD_some, length_encList]
        have hle := List.le_sum_of_mem (x := 2 * (encIntBin zs[j]).length + 1)
          (xs := zs.map fun a : ℤ => 2 * (encIntBin a).length + 1)
          (List.mem_map.mpr ⟨zs[j], hmem, rfl⟩)
        omega
      omega
    · have hdef : zs.getD j 0 = 0 := by
        simp [List.getD, List.getElem?_eq_none (Nat.le_of_not_lt hj)]
      rw [hdef]
      have h0 : (encIntBin 0).length = 1 := rfl
      omega
  have hsum : (((List.range m).map (fun i => zs.getD i 0)).map
      fun a => 2 * (encIntBin a).length + 1).sum ≤
      ((List.range m).map (fun i => zs.getD i 0)).length *
        (2 * (encList encIntBin zs).length + 3) := by
    refine (List.sum_le_sum (g := fun _ => 2 * (encList encIntBin zs).length + 3)
      (fun a ha => hterm a ha)).trans_eq ?_
    rw [List.map_const', List.sum_replicate, smul_eq_mul]
  simpa using hsum

private def gpvWordOracleBound (n w preBound : ℕ) (reqWord : List Bool) : ℕ :=
  8 * reqWord.length + 8 * (n * w) + 4 * preBound + 32

private theorem gpvWordSimOracle_cons_len {n w : ℕ} {req : Bool × List Bool}
    {state : GPVWordSimState} {preBound : ℕ} {u : List Bool} {opt : Option (List Bool)}
    (hu : u.length ≤ n * w) (ho : opt.elim True (fun e => e.length ≤ preBound)) :
    (encGPVWordSimState ⟨(req.2, (u, opt)) :: state.cache, state.aborted || !req.1⟩).length ≤
      (encGPVWordSimState state).length + gpvWordOracleBound n w preBound req.2 ∧
    (encGPVWordSimState ⟨(req.2, (u, opt)) :: state.cache, state.aborted⟩).length ≤
      (encGPVWordSimState state).length + gpvWordOracleBound n w preBound req.2 := by
  have hopt : (encSilentOption encBits opt).length ≤ preBound + 1 := by
    cases opt with
    | none => simp
    | some e => simpa [encSilentOption] using Nat.succ_le_succ ho
  have hpair : (encProd encBits (encProd encBits (encSilentOption encBits))
      (req.2, (u, opt))).length ≤ 2 * req.2.length + 2 * (n * w) + preBound + 3 := by enc_len
  have hcache :
      (encMemoCache encBits (encProd encBits (encSilentOption encBits))
        ((req.2, (u, opt)) :: state.cache)).length ≤
        (encMemoCache encBits (encProd encBits (encSilentOption encBits)) state.cache).length +
          2 * (2 * req.2.length + 2 * (n * w) + preBound + 3) + 1 := by
    simp only [encMemoCache, List.map_cons, List.sum_cons, length_encList]; omega
  simp only [length_encGPVWordSimState, gpvWordOracleBound]
  constructor <;> omega

private theorem gpvWordSimOracle_draw_preserve {D : ℕ → ProbComp (List ℤ)} {cD dD : ℕ}
    (hD_len : ∀ κ zs, zs ∈ (ProbComp.eval (D κ)).support →
      (encList encIntBin zs).length ≤ cD * (κ + 1) ^ dD)
    {n m w κ : ℕ} {aWord : List Bool} {req : Bool × List Bool} {state : GPVWordSimState}
    (hinv : ∀ p ∈ state.cache,
      p.2.1.length ≤ n * w ∧
        p.2.2.elim True (fun e => e.length ≤ m * (2 * (cD * (κ + 1) ^ dD) + 3)))
    {res : List Bool × GPVWordSimState}
    (hres : res ∈ (ProbComp.eval ((D κ) >>= fun zs => pure
      (if req.1 then gpvSyndromeWord n m w aWord zs else gpvEncodePreList m zs,
        ⟨(req.2, (gpvSyndromeWord n m w aWord zs, some (gpvEncodePreList m zs))) :: state.cache,
          state.aborted⟩))).support) :
    (∀ p ∈ res.2.cache,
      p.2.1.length ≤ n * w ∧
        p.2.2.elim True (fun e => e.length ≤ m * (2 * (cD * (κ + 1) ^ dD) + 3))) ∧
      res.1.length ≤ gpvWordOracleBound n w (m * (2 * (cD * (κ + 1) ^ dD) + 3)) req.2 ∧
      (encGPVWordSimState res.2).length ≤ (encGPVWordSimState state).length +
        gpvWordOracleBound n w (m * (2 * (cD * (κ + 1) ^ dD) + 3)) req.2 := by
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
    PMF.support_pure, Set.mem_singleton_iff] at hres
  obtain ⟨zs, hzs, rfl⟩ := hres
  have hu : (gpvSyndromeWord n m w aWord zs).length ≤ n * w :=
    (length_gpvSyndromeWord_eq n m w aWord zs).le
  have he : (gpvEncodePreList m zs).length ≤ m * (2 * (cD * (κ + 1) ^ dD) + 3) :=
    (length_encList_encIntBin_range_getD_le m zs).trans
      (Nat.mul_le_mul_left m (by have := hD_len κ zs hzs; omega))
  refine ⟨fun p hp => (List.mem_cons.mp hp).elim (fun h => h ▸ ⟨hu, he⟩) (hinv p), ?_,
    (gpvWordSimOracle_cons_len (opt := some _) hu he).2⟩
  cases req.1 <;> simp [gpvWordOracleBound] <;> omega

private theorem gpvWordSimOracle_lookup_hit {n m w preBound : ℕ}
    {req : Bool × List Bool} {state : GPVWordSimState}
    (hzero : (gpvEncodePreList m []).length ≤ preBound)
    (hinv : ∀ p ∈ state.cache, p.2.1.length ≤ n * w ∧ p.2.2.elim True (·.length ≤ preBound))
    {uWord : List Bool} {opt : Option (List Bool)}
    (hlk : state.cache.lookup req.2 = some (uWord, opt))
    {res : List Bool × GPVWordSimState}
    (hres : res ∈ (ProbComp.eval (opt.elim
      (pure (if req.1 then uWord else gpvEncodePreList m [],
        ⟨state.cache, state.aborted || !req.1⟩))
      fun e => pure (if req.1 then uWord else e, state))).support) :
    (∀ p ∈ res.2.cache, p.2.1.length ≤ n * w ∧ p.2.2.elim True (·.length ≤ preBound)) ∧
      res.1.length ≤ gpvWordOracleBound n w preBound req.2 ∧
      (encGPVWordSimState res.2).length ≤
        (encGPVWordSimState state).length + gpvWordOracleBound n w preBound req.2 := by
  have ⟨hu, ho⟩ := hinv (req.2, (uWord, opt)) (List.mem_of_lookup_eq_some hlk)
  dsimp only at hu ho
  cases opt <;> simp only [Option.elim_some, Option.elim_none, ProbComp.eval_pure,
      PMF.support_pure, Set.mem_singleton_iff] at hres <;> subst hres
  · exact ⟨hinv, by cases req.1 <;> simp [gpvWordOracleBound] <;> omega,
      by simp only [length_encGPVWordSimState, gpvWordOracleBound]; omega⟩
  · dsimp only [Option.elim] at ho
    exact ⟨hinv, by cases req.1 <;> simp [gpvWordOracleBound] <;> omega,
      by simp only [length_encGPVWordSimState, gpvWordOracleBound]; omega⟩

private theorem gpvWordSimOracle_preserve {D : ℕ → ProbComp (List ℤ)} {cD dD : ℕ}
    (hD_len : ∀ κ zs, zs ∈ (ProbComp.eval (D κ)).support →
      (encList encIntBin zs).length ≤ cD * (κ + 1) ^ dD)
    {n m w κ : ℕ} {aWord uSlotWord : List Bool}
    (huSlot : uSlotWord.length ≤ n * w) {targetIdx : ℕ} {phase2Target : Option (List Bool)}
    {req : Bool × List Bool} {state : GPVWordSimState}
    (hinv : ∀ p ∈ state.cache,
      p.2.1.length ≤ n * w ∧
        p.2.2.elim True (fun e => e.length ≤ m * (2 * (cD * (κ + 1) ^ dD) + 3)))
    {res : List Bool × GPVWordSimState}
    (hres : res ∈ (ProbComp.eval (gpvWordSimOracle n m w (D κ) aWord uSlotWord targetIdx
      phase2Target req state)).support) :
    (∀ p ∈ res.2.cache,
      p.2.1.length ≤ n * w ∧
        p.2.2.elim True (fun e => e.length ≤ m * (2 * (cD * (κ + 1) ^ dD) + 3))) ∧
      res.1.length ≤ gpvWordOracleBound n w (m * (2 * (cD * (κ + 1) ^ dD) + 3)) req.2 ∧
      (encGPVWordSimState res.2).length ≤ (encGPVWordSimState state).length +
        gpvWordOracleBound n w (m * (2 * (cD * (κ + 1) ^ dD) + 3)) req.2 := by
  let preBound := m * (2 * (cD * (κ + 1) ^ dD) + 3)
  have hzero : (gpvEncodePreList m []).length ≤ preBound :=
    (length_encList_encIntBin_range_getD_le m []).trans (Nat.mul_le_mul_left m (by simp))
  unfold gpvWordSimOracle at hres
  cases phase2Target with
  | none =>
    simp only [Option.elim_none] at hres
    cases hlk : state.cache.lookup req.2 with
    | none =>
      rw [hlk] at hres; simp only [Option.elim_none] at hres
      by_cases hslot : state.cache.length = targetIdx
      · simp only [hslot, ↓reduceIte, ProbComp.eval_pure, PMF.support_pure,
          Set.mem_singleton_iff] at hres
        subst hres
        exact ⟨fun p hp => (List.mem_cons.mp hp).elim (fun h => h ▸ ⟨huSlot, trivial⟩) (hinv p),
          by cases req.1 <;> simp [gpvWordOracleBound] <;> omega,
          (gpvWordSimOracle_cons_len (opt := none) huSlot trivial).1⟩
      · simp only [hslot, ↓reduceIte] at hres
        exact gpvWordSimOracle_draw_preserve hD_len hinv hres
    | some val =>
      rw [hlk] at hres; exact gpvWordSimOracle_lookup_hit hzero hinv hlk hres
  | some idStar =>
    simp only [Option.elim_some] at hres
    by_cases hmatch : (!req.1 && decide (req.2 = idStar)) = true
    · simp only [hmatch, ↓reduceIte, ProbComp.eval_pure, PMF.support_pure,
        Set.mem_singleton_iff] at hres
      subst hres
      exact ⟨hinv, hzero.trans (by simp [gpvWordOracleBound]; omega),
        by simp only [length_encGPVWordSimState, gpvWordOracleBound]; omega⟩
    · simp only [hmatch, Bool.false_eq_true, ↓reduceIte] at hres
      cases hlk : state.cache.lookup req.2 with
      | none => rw [hlk] at hres; exact gpvWordSimOracle_draw_preserve hD_len hinv hres
      | some val => rw [hlk] at hres; exact gpvWordSimOracle_lookup_hit hzero hinv hlk hres

private noncomputable def gpvWordLWEDistinguisherCore (n m w : ℕ → ℕ)
    (D : ℕ → ProbComp (List ℤ)) (q₁ : ℕ → ℕ) (adv : GPVWordAdversaryFamily)
    (κ : ℕ) (lweWord : List Bool) : ProbComp Bool := do
  let aWord := gpvLWEExtractA (n κ) (m κ) (w κ) lweWord
  let uSlotWord := gpvLWEExtractUSlot (n κ) (w κ) lweWord
  let bit ← ProbComp.uniform Bool
  let iStarRaw ← ProbComp.sampleDyadicIndex (q₁ κ + 1)
  if iStarRaw < q₁ κ + 1 then
    let out₁ ← (ProbOracleComp.runState (adv.choose κ aWord)
      (gpvWordSimOracle (n κ) (m κ) (w κ) (D κ) aWord uSlotWord iStarRaw none)).run ⟨[], false⟩
    let ch := out₁.1
    let st₁ := out₁.2
    if st₁.aborted || !decide (gpvTargetSlotNat (q₁ κ) (st₁.cache.map Prod.fst) ch.idStar =
        iStarRaw) then
      return bit
    else
      let cache₁' := if (st₁.cache.lookup ch.idStar).isSome then st₁.cache
        else (ch.idStar, (uSlotWord, none)) :: st₁.cache
      let msg := if bit then ch.m₁ else ch.m₀
      let ctWord := DualRegev.lweExtractChallenge (m κ) (n κ) (w κ) lweWord msg
      let out₂ ← (ProbOracleComp.runState (adv.guess κ ch.state ctWord)
        (gpvWordSimOracle (n κ) (m κ) (w κ) (D κ) aWord uSlotWord iStarRaw
          (some ch.idStar))).run ⟨cache₁', false⟩
      return (if out₂.2.aborted then false else out₂.1) ^^ bit
  else
    return bit

/-- Computable uniform strict-PPT `(m + 1)`-sample Decision-LWE distinguisher realizing
`gpvIBELWEAdv` with dyadic target-slot sampling (`ProbComp.sampleDyadicIndex (q₁ κ + 1)`). -/
noncomputable def gpvWordLWEDistinguisher (n m w : ℕ → ℕ)
    (D : ℕ → ProbComp (List ℤ)) (q₁ : ℕ → ℕ) (adv : GPVWordAdversaryFamily) :
    LWE.Distinguisher n (fun κ => m κ + 1) w :=
  LWE.Distinguisher.ofWords (gpvWordLWEDistinguisherCore n m w D q₁ adv)

private theorem gpvWordInv_init_stage2 {n m w cD dD κ : ℕ} {uSlotWord idStar : List Bool}
    (huSlot : uSlotWord.length ≤ n * w)
    {cache : List (List Bool × (List Bool × Option (List Bool)))}
    (hinv : ∀ p ∈ cache,
      p.2.1.length ≤ n * w ∧
        p.2.2.elim True (fun e => e.length ≤ m * (2 * (cD * (κ + 1) ^ dD) + 3))) :
    ∀ p ∈ (if (cache.lookup idStar).isSome then cache else (idStar, (uSlotWord, none)) :: cache),
      p.2.1.length ≤ n * w ∧
        p.2.2.elim True (fun e => e.length ≤ m * (2 * (cD * (κ + 1) ^ dD) + 3)) := by
  by_cases hlk : (cache.lookup idStar).isSome <;> simp only [hlk, ↓reduceIte, Bool.false_eq_true]
  · exact hinv
  · intro p hp
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact ⟨huSlot, trivial⟩
    · exact hinv p hp'

private def gpvWordOkCache (n m w : ℕ → ℕ) (cD dD : ℕ) (κ : ℕ) (s : GPVWordSimState) :
    Bool :=
  s.cache.all fun p =>
    decide (p.2.1.length ≤ n κ * w κ) &&
      p.2.2.elim true fun e => decide (e.length ≤ m κ * (2 * (cD * (κ + 1) ^ dD) + 3))

private abbrev GPVWordStage2Input :=
  ((ℕ × List Bool) × (Bool × ℕ)) × (GPVIBEChallenge (List Bool) × GPVWordSimState)

private def gpvWordStage2Init (n m w : ℕ → ℕ) (cD dD κ : ℕ) (lweWord idStar : List Bool)
    (st₁ : GPVWordSimState) : GPVWordSimState :=
  let uSlotWord := gpvLWEExtractUSlot (n κ) (w κ) lweWord
  let safeCache := if gpvWordOkCache n m w cD dD κ st₁ then st₁.cache else []
  let cache₁' := if (safeCache.lookup idStar).isSome then safeCache
    else (idStar, (uSlotWord, none)) :: safeCache
  ⟨cache₁', false⟩

private theorem computableInPolyTime_gpvWordStage2Init {n m w : ℕ → ℕ} (cD dD : ℕ)
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hm : ComputableInPolyTime m encUnary encUnary)
    (hw : ComputableInPolyTime w encUnary encUnary) :
    ComputableInPolyTime
      (fun z : GPVWordStage2Input =>
        gpvWordStage2Init n m w cD dD z.1.1.1 z.1.1.2 z.2.1.idStar z.2.2)
      (encProd (encProd (encProd encUnary encBits) (encProd encBool encUnary))
        (encProd encGPVChallenge encGPVWordSimState))
      encGPVWordSimState := by
  have _ : ComputableInPolyTime
      (fun z : GPVWordStage2Input => gpvWordOkCache n m w cD dD z.1.1.1 z.2.2)
      (encProd (encProd (encProd encUnary encBits) (encProd encBool encUnary))
        (encProd encGPVChallenge encGPVWordSimState)) encBool := by
    unfold gpvWordOkCache
    fun_prop
  unfold gpvWordStage2Init
  realize_ppt

private noncomputable def gpvWordDistSafe (n m w : ℕ → ℕ) (D : ℕ → ProbComp (List ℤ))
    (q₁ : ℕ → ℕ) (adv : GPVWordAdversaryFamily) (cD dD : ℕ)
    (κ : ℕ) (lweWord : List Bool) : ProbComp Bool := do
  let aWord := gpvLWEExtractA (n κ) (m κ) (w κ) lweWord
  let uSlotWord := gpvLWEExtractUSlot (n κ) (w κ) lweWord
  let bit ← ProbComp.uniform Bool
  let iStarRaw ← ProbComp.sampleDyadicIndex (q₁ κ + 1)
  if iStarRaw < q₁ κ + 1 then
    let out₁ ← (ProbOracleComp.runState (adv.choose κ aWord)
      (gpvWordSimOracle (n κ) (m κ) (w κ) (D κ) aWord uSlotWord iStarRaw none)).run ⟨[], false⟩
    if out₁.2.aborted || !decide (gpvTargetSlotNat (q₁ κ) (out₁.2.cache.map Prod.fst)
        out₁.1.idStar = iStarRaw) then
      return bit
    else
      let msg := if bit then out₁.1.m₁ else out₁.1.m₀
      let ctWord := DualRegev.lweExtractChallenge (m κ) (n κ) (w κ) lweWord msg
      let out₂ ← (ProbOracleComp.runState (adv.guess κ out₁.1.state ctWord)
        (gpvWordSimOracle (n κ) (m κ) (w κ) (D κ) aWord uSlotWord iStarRaw
          (some out₁.1.idStar))).run
          (gpvWordStage2Init n m w cD dD κ lweWord out₁.1.idStar out₁.2)
      return (if out₂.2.aborted then false else out₂.1) ^^ bit
  else
    return bit

private theorem gpvWordInv_stage2Init {n m w : ℕ → ℕ} {cD dD κ : ℕ} {uSlotWord idStar : List Bool}
    (huSlot : uSlotWord.length ≤ n κ * w κ) {st₁ : GPVWordSimState} :
    ∀ p ∈ (if ((if gpvWordOkCache n m w cD dD κ st₁ then st₁.cache else []).lookup idStar).isSome
        then (if gpvWordOkCache n m w cD dD κ st₁ then st₁.cache else [])
        else (idStar, (uSlotWord, none)) ::
          (if gpvWordOkCache n m w cD dD κ st₁ then st₁.cache else [])),
      p.2.1.length ≤ n κ * w κ ∧
        p.2.2.elim True (fun e => e.length ≤ m κ * (2 * (cD * (κ + 1) ^ dD) + 3)) := by
  refine gpvWordInv_init_stage2 huSlot ?_
  by_cases hok : gpvWordOkCache n m w cD dD κ st₁ = true
  · simp only [hok, ↓reduceIte]
    intro p hp
    have hall := List.all_eq_true.mp hok p hp
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hall
    exact ⟨hall.1, by cases h2 : p.2.2 with | none => trivial | some e => simpa [h2] using hall.2⟩
  · simp [hok]

private theorem isPPTOn_gpvWordSimRun {ι α β : Type} {encι : ι ↪ List Bool}
    {encα : α ↪ List Bool} {encβ : β ↪ List Bool}
    {D : ℕ → ProbComp (List ℤ)} (cD dD : ℕ)
    (hD : IsPPTOn encUnary (encList encIntBin) D)
    (hD_len : ∀ κ zs, zs ∈ (ProbComp.eval (D κ)).support →
      (encList encIntBin zs).length ≤ cD * (κ + 1) ^ dD)
    (caller : ι → GPVWordCaller) (hcaller : ComputableInPolyTime caller encι encGPVWordCaller)
    (huSlot : ∀ z, (caller z).uSlotWord.length ≤ (caller z).n * (caller z).w)
    {program : α → FunctionOracleComp Bool β} (hprog : IsOraclePPTOn encα encβ program)
    (prep : ι → α) (hprep : ComputableInPolyTime prep encι encα)
    (init : ι → GPVWordSimState) (hinit : ComputableInPolyTime init encι encGPVWordSimState)
    (hinit_inv : ∀ z, ∀ p ∈ (init z).cache, p.2.1.length ≤ (caller z).n * (caller z).w ∧
      p.2.2.elim True (fun e =>
        e.length ≤ (caller z).m * (2 * (cD * ((caller z).secParam + 1) ^ dD) + 3))) :
    IsPPTOn encι (encProd encβ encGPVWordSimState) (fun z =>
      (ProbOracleComp.runState (program (prep z))
        (gpvWordSimOracle (caller z).n (caller z).m (caller z).w (D (caller z).secParam)
          (caller z).aWord (caller z).uSlotWord (caller z).targetIdx
          (caller z).phase2Target)).run (init z)) := by
  have hprep_or : ComputableInPolyTime
      (fun p : ι × (Bool × List Bool) × GPVWordSimState => (caller p.1, p.2))
      (encProd encι (encProd (encProd encBool encBits) encGPVWordSimState))
      (encProd encGPVWordCaller (encProd (encProd encBool encBits) encGPVWordSimState)) := by
    fun_prop
  have horacle := (isPPTOn_gpvWordSimOracle hD).preprocess
    (prepare := fun p : ι × (Bool × List Bool) × GPVWordSimState => (caller p.1, p.2))
    (by dsimp only [encHandlerCall]; exact hprep_or)
  have hres : ComputableInPolyTime
      (fun p : ι × List Bool => gpvWordOracleBound (caller p.1).n (caller p.1).w
        ((caller p.1).m * (2 * (cD * ((caller p.1).secParam + 1) ^ dD) + 3)) p.2)
      (encProd encι encBits) encUnary := by
    unfold gpvWordOracleBound
    fun_prop
  exact IsOraclePPTOn.isPPTOn_runState (program := program)
    (oracle := fun z req state =>
      gpvWordSimOracle (caller z).n (caller z).m (caller z).w (D (caller z).secParam)
        (caller z).aWord (caller z).uSlotWord (caller z).targetIdx (caller z).phase2Target
        req state)
    hprog hprep horacle hinit
    (fun z s => ∀ p ∈ s.cache, p.2.1.length ≤ (caller z).n * (caller z).w ∧
      p.2.2.elim True (fun e =>
        e.length ≤ (caller z).m * (2 * (cD * ((caller z).secParam + 1) ^ dD) + 3)))
    hinit_inv hres (fun z req s hs res hres => gpvWordSimOracle_preserve hD_len (huSlot z) hs hres)

private theorem gpvWordOkCache_runState {n m w : ℕ → ℕ} {D : ℕ → ProbComp (List ℤ)}
    {cD dD : ℕ} (hD_len : ∀ κ zs, zs ∈ (ProbComp.eval (D κ)).support →
      (encList encIntBin zs).length ≤ cD * (κ + 1) ^ dD)
    {α : Type} {prog : FunctionOracleComp Bool α} {κ : ℕ} {lweWord : List Bool}
    {targetIdx : ℕ} {out : α × GPVWordSimState}
    (hout : out ∈ (ProbOracleComp.runWith
      (fun q s => ProbComp.eval (gpvWordSimOracle (n κ) (m κ) (w κ) (D κ)
        (gpvLWEExtractA (n κ) (m κ) (w κ) lweWord)
        (gpvLWEExtractUSlot (n κ) (w κ) lweWord) targetIdx none q s))
      prog ⟨[], false⟩).support) :
    gpvWordOkCache n m w cD dD κ out.2 = true := by
  have hinv := ProbOracleComp.runWith_invariant _
    (fun s : GPVWordSimState => ∀ p ∈ s.cache, p.2.1.length ≤ n κ * w κ ∧
      p.2.2.elim True (fun e => e.length ≤ m κ * (2 * (cD * (κ + 1) ^ dD) + 3)))
    (fun req s hs a s' hsupp =>
      (gpvWordSimOracle_preserve hD_len (length_gpvLWEExtractUSlot _ _ _).le hs hsupp).1)
    prog ⟨[], false⟩ (fun _ hp => by cases hp) out.1 out.2 hout
  simp only [gpvWordOkCache, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  intro p hp
  obtain ⟨hp1, hp2⟩ := hinv p hp
  refine ⟨hp1, ?_⟩
  cases hopt : p.2.2 with | none => simp | some e => simpa [hopt] using hp2

/-- Uniform strict-PPT admissibility of `gpvWordLWEDistinguisher` for any unary poly-time
parameter tuple `(n, m, w, q₁)`, PPT sampler `D`, and `GPVWordAdversaryFamily.IsPPT` `adv`. -/
theorem isPPT_gpvWordLWEDistinguisher {n m w q₁ : ℕ → ℕ} {D : ℕ → ProbComp (List ℤ)}
    {adv : GPVWordAdversaryFamily}
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hm : ComputableInPolyTime m encUnary encUnary)
    (hw : ComputableInPolyTime w encUnary encUnary)
    (hq₁ : ComputableInPolyTime q₁ encUnary encUnary)
    (hD : IsPPTOn encUnary (encList encIntBin) D) (hadv : adv.IsPPT) :
    (gpvWordLWEDistinguisher n m w D q₁ adv).IsPPT := by
  obtain ⟨cD, dD, hD_len'⟩ := hD.length_le
  have hD_len : ∀ κ zs, zs ∈ (ProbComp.eval (D κ)).support →
      (encList encIntBin zs).length ≤ cD * (κ + 1) ^ dD := fun κ zs hzs => by
    simpa [(by enc_len : (encUnary κ).length = κ)] using hD_len' κ zs hzs
  let caller₁ (z : (ℕ × List Bool) × ℕ) : GPVWordCaller :=
    ⟨n z.1.1, m z.1.1, w z.1.1, gpvLWEExtractA (n z.1.1) (m z.1.1) (w z.1.1) z.1.2,
      gpvLWEExtractUSlot (n z.1.1) (w z.1.1) z.1.2, z.2, none, z.1.1⟩
  let caller₂ (z : GPVWordStage2Input) : GPVWordCaller :=
    ⟨n z.1.1.1, m z.1.1.1, w z.1.1.1, gpvLWEExtractA (n z.1.1.1) (m z.1.1.1) (w z.1.1.1) z.1.1.2,
      gpvLWEExtractUSlot (n z.1.1.1) (w z.1.1.1) z.1.1.2, z.1.2.2,
      some z.2.1.idStar, z.1.1.1⟩
  have h1 := isPPTOn_gpvWordSimRun (encι := encProd (encProd encUnary encBits) encUnary)
    cD dD hD hD_len caller₁ (by unfold caller₁; fun_prop)
    (fun _ => (length_gpvLWEExtractUSlot _ _ _).le) hadv.1.on
    (fun z : (ℕ × List Bool) × ℕ => (z.1.1, gpvLWEExtractA (n z.1.1) (m z.1.1) (w z.1.1) z.1.2))
    (by fun_prop) (fun _ => ⟨[], false⟩) (by fun_prop) (fun _ _ hp => by cases hp)
  dsimp only [caller₁] at h1
  have h2 := isPPTOn_gpvWordSimRun
    (encι := encProd (encProd (encProd encUnary encBits) (encProd encBool encUnary))
      (encProd encGPVChallenge encGPVWordSimState))
    cD dD hD hD_len caller₂ (by unfold caller₂; fun_prop)
    (fun _ => (length_gpvLWEExtractUSlot _ _ _).le) hadv.2
    (fun z : GPVWordStage2Input =>
      (z.1.1.1, z.2.1.state, DualRegev.lweExtractChallenge (m z.1.1.1) (n z.1.1.1)
        (w z.1.1.1) z.1.1.2 (if z.1.2.1 then z.2.1.m₁ else z.2.1.m₀)))
    (by realize_ppt [DualRegev.lweExtractChallenge])
    (fun z : GPVWordStage2Input =>
      gpvWordStage2Init n m w cD dD z.1.1.1 z.1.1.2 z.2.1.idStar z.2.2)
    (computableInPolyTime_gpvWordStage2Init cD dD hn hm hw)
    (fun _ => gpvWordInv_stage2Init (length_gpvLWEExtractUSlot _ _ _).le)
  dsimp only [caller₂] at h2
  have hsafe_ppt : IsPPTOn (encProd encUnary encBits) encBool
      (fun p => gpvWordDistSafe n m w D q₁ adv cD dD p.1 p.2) := by
    unfold gpvWordDistSafe; realize_ppt
  have hcore_ppt : IsPPTOn (encProd encUnary encBits) encBool
      (fun p => gpvWordLWEDistinguisherCore n m w D q₁ adv p.1 p.2) := by
    refine hsafe_ppt.congr fun ⟨κ, lweWord⟩ => ?_
    dsimp only [gpvWordLWEDistinguisherCore, gpvWordDistSafe, gpvWordStage2Init]
    simp only [ProbComp.eval_bind]
    refine PMF.bind_congr_on_support _ _ _ fun bit _ =>
      PMF.bind_congr_on_support _ _ _ fun iStarRaw _ => ?_
    by_cases hlt : iStarRaw < q₁ κ + 1
    · simp only [hlt, ↓reduceIte, ProbComp.eval_bind]
      refine PMF.bind_congr_on_support _ _ _ fun out₁ hout₁ => ?_
      rw [ProbOracleComp.eval_runState] at hout₁
      simp only [gpvWordOkCache_runState hD_len hout₁, ↓reduceIte]
    · simp only [hlt, ↓reduceIte]
  exact hcore_ppt.preprocess (prepare := LWE.Input.words)
    (ComputableInPolyTime.of_eq fun _ => rfl)

private def gpvEncodeSimEntry (n m w : ℕ)
    (p : (Fin n → ZMod (2 ^ w)) × Option (Fin m → ℤ)) : List Bool × Option (List Bool) :=
  (gpvEncodeSyndrome n w p.1, p.2.map (gpvEncodePre m))

private def gpvEncodeSimCache (n m w : ℕ) (c : GPVIBESimCache n m w (List Bool)) :
    List (List Bool × (List Bool × Option (List Bool))) :=
  c.map fun e => (e.1, gpvEncodeSimEntry n m w e.2)

private def gpvEncodeSimState (n m w : ℕ) (st : GPVIBESimCache n m w (List Bool) × Bool) :
    GPVWordSimState :=
  ⟨gpvEncodeSimCache n m w st.1, st.2⟩

private theorem lookup_decidableEq_eq {α : Type} {d : DecidableEq (List Bool)}
    (k : List Bool) (l : List (List Bool × α)) :
    @List.lookup (List Bool) α (@instBEqOfDecidableEq (List Bool) d) k l = l.lookup k := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨a, b⟩
    simp only [List.lookup_cons]
    by_cases h : k = a
    · subst h; simp
    · have h1 : (@BEq.beq (List Bool) (@instBEqOfDecidableEq (List Bool) d) k a) = false := by
        simp [BEq.beq, h]
      simp [h1, beq_false_of_ne h, ih]

private noncomputable def gpvToTypedOracleHandler (n m w : ℕ) (q : Bool × List Bool) :
    ProbOracleComp (GPVIBEOracleSpec n m w (List Bool)) (List Bool) :=
  if q.1 then
    gpvEncodeSyndrome n w <$>
      ProbOracleComp.query (spec := GPVIBEOracleSpec n m w (List Bool)) (Sum.inr q.2)
  else
    gpvEncodePre m <$>
      ProbOracleComp.query (spec := GPVIBEOracleSpec n m w (List Bool)) (Sum.inl q.2)

private theorem gpvWordSimOracle_sim1_step {n m w q₁ : ℕ} (D_prog : ProbComp (List ℤ))
    (A : _root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w))) (uSlot : Fin n → ZMod (2 ^ w))
    (iStar : Fin (q₁ + 1)) (q : Bool × List Bool)
    (st : GPVIBESimCache n m w (List Bool) × Bool) :
    ((ProbOracleComp.runWith (gpvIBESimHandler1PMF ((ProbComp.eval D_prog).map (gpvVecOfList m))
          A uSlot iStar) (gpvToTypedOracleHandler n m w q) st).map
        fun (ans, st') => (ans, gpvEncodeSimState n m w st')) =
      ProbComp.eval (gpvWordSimOracle n m w D_prog (Cslib.Matrix.toBinary A)
        (gpvEncodeSyndrome n w uSlot) iStar.val none q (gpvEncodeSimState n m w st)) := by
  rcases st with ⟨c, ab⟩
  (cases hq : q.1 <;> simp only [gpvToTypedOracleHandler, hq, ↓reduceIte, Bool.false_eq_true,
    ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, PMF.map_comp, Function.comp_def,
    gpvIBESimHandler1PMF, gpvWordSimOracle, gpvEncodeSimState, Option.elim_none]) <;>
    (rw [gpvEncodeSimCache, List.lookup_map_snd, lookup_decidableEq_eq]
     cases hlk : c.lookup q.2 with
     | none =>
       simp only [Option.map_none, Option.elim_none, List.length_map]
       by_cases hlen : c.length = iStar.val
       · simp [hlen, gpvEncodeSimCache, gpvEncodeSimEntry, gpvEncodePreList_zero]
       · simp [hlen, gpvEncodeSimCache, gpvEncodeSimEntry, gpvSyndromeWord_toBinary,
           gpvEncodePreList_eq, PMF.map, Function.comp_def, PMF.bind_bind, PMF.pure_bind]
     | some val =>
       rcases val with ⟨u, opt⟩
       cases opt <;> simp [gpvEncodeSimCache, gpvEncodeSimEntry, gpvEncodePreList_zero])

private theorem gpvWordSimOracle_sim2_step {n m w : ℕ} (D_prog : ProbComp (List ℤ))
    (A : _root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w))) (uSlotWord idStar : List Bool)
    (targetIdx : ℕ) (q : Bool × List Bool)
    (st : GPVIBESimCache n m w (List Bool) × Bool) :
    ((ProbOracleComp.runWith (gpvIBESimHandler2PMF ((ProbComp.eval D_prog).map (gpvVecOfList m))
          A idStar) (gpvToTypedOracleHandler n m w q) st).map
        fun (ans, st') => (ans, gpvEncodeSimState n m w st')) =
      ProbComp.eval (gpvWordSimOracle n m w D_prog (Cslib.Matrix.toBinary A)
        uSlotWord targetIdx (some idStar) q (gpvEncodeSimState n m w st)) := by
  rcases st with ⟨c, ab⟩
  by_cases hid : q.1 = false ∧ q.2 = idStar
  · rcases hid with ⟨hq, hid⟩; subst hid
    simp [gpvToTypedOracleHandler, hq, gpvIBESimHandler2PMF, gpvWordSimOracle, gpvEncodeSimState,
      gpvEncodePreList_zero]
  · have hne : q.1 = false → q.2 ≠ idStar := fun hq he => hid ⟨hq, he⟩
    (cases hq : q.1 <;>
      [simp only [gpvToTypedOracleHandler, hq, Bool.false_eq_true, ↓reduceIte, hne hq,
        decide_false, Bool.not_false, Bool.true_and, ProbOracleComp.runWith_map,
        ProbOracleComp.runWith_query, PMF.map_comp, Function.comp_def, gpvIBESimHandler2PMF,
        gpvWordSimOracle, gpvEncodeSimState, Option.elim_some];
       simp only [gpvToTypedOracleHandler, hq, ↓reduceIte, ProbOracleComp.runWith_map,
        ProbOracleComp.runWith_query, PMF.map_comp, Function.comp_def, gpvIBESimHandler2PMF,
        gpvWordSimOracle, gpvEncodeSimState, Option.elim_some, Bool.not_true, Bool.false_and,
        Bool.false_eq_true, ↓reduceIte]]) <;>
      (rw [gpvEncodeSimCache, List.lookup_map_snd, lookup_decidableEq_eq]
       cases hlk : c.lookup q.2 with
       | none => simp [gpvEncodeSimCache, gpvEncodeSimEntry, gpvSyndromeWord_toBinary,
           gpvEncodePreList_eq, PMF.map, Function.comp_def]
       | some val =>
         rcases val with ⟨u, opt⟩
         cases opt <;> simp [gpvEncodeSimCache, gpvEncodeSimEntry, gpvEncodePreList_zero])

private theorem gpvRunWith_sim_eq {n m w : ℕ} {β : Type} (D_prog : ProbComp (List ℤ))
    (A : _root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))
    (handler : (q : List Bool ⊕ List Bool) →
      StateT (GPVIBESimCache n m w (List Bool) × Bool) PMF ((GPVIBEOracleSpec n m w (List Bool)) q))
    (uSlotWord : List Bool) (targetIdx : ℕ) (phase2Target : Option (List Bool))
    (prog : FunctionOracleComp Bool β) (st : GPVIBESimCache n m w (List Bool) × Bool)
    (hstep : ∀ q s,
      ((ProbOracleComp.runWith handler (gpvToTypedOracleHandler n m w q) s).map
          fun (ans, s') => (ans, gpvEncodeSimState n m w s')) =
        ProbComp.eval (gpvWordSimOracle n m w D_prog (Cslib.Matrix.toBinary A)
          uSlotWord targetIdx phase2Target q (gpvEncodeSimState n m w s))) :
    (ProbOracleComp.runWith handler (ProbOracleComp.simulate (gpvToTypedOracleHandler n m w) prog)
        st).map (fun (ans, st') => (ans, gpvEncodeSimState n m w st')) =
      ProbComp.eval ((ProbOracleComp.runState prog (gpvWordSimOracle n m w D_prog
        (Cslib.Matrix.toBinary A) uSlotWord targetIdx phase2Target)).run
        (gpvEncodeSimState n m w st)) := by
  rw [ProbOracleComp.runWith_simulate, ProbOracleComp.eval_runState]
  have hsim := ProbOracleComp.runWith_simulation
    (fun q => ProbOracleComp.runWith handler (gpvToTypedOracleHandler n m w q))
    (fun q s => ProbComp.eval (gpvWordSimOracle n m w D_prog (Cslib.Matrix.toBinary A)
      uSlotWord targetIdx phase2Target q s))
    (fun s => PMF.pure (gpvEncodeSimState n m w s))
    (fun q s => by
      simpa only [PMF.map, Function.comp_def, PMF.pure_bind] using hstep q s)
    prog st
  simpa only [PMF.map, Function.comp_def, PMF.pure_bind] using hsim

private theorem gpvWordLWEDistinguisherCore_stage2_eq {n m w : ℕ}
    (D_prog : ProbComp (List ℤ))
    (guess : List Bool → List Bool → FunctionOracleComp Bool Bool)
    (M : _root_.Matrix (Fin (m + 1)) (Fin (n + 1)) (ZMod (2 ^ w)))
    (bit : Bool) (iStarRaw : ℕ) (ch : GPVIBEChallenge (List Bool))
    (cache₁ c₁' : GPVIBESimCache n m w (List Bool))
    (hc₁' : c₁' = match cache₁.lookup ch.idStar with
      | some _ => cache₁
      | none => (ch.idStar, (fun j => M 0 j.succ, none)) :: cache₁) :
    (ProbComp.eval ((ProbOracleComp.runState
        (guess ch.state (DualRegev.lweExtractChallenge m n w (Cslib.Matrix.toBinary M)
          (if bit then ch.m₁ else ch.m₀)))
        (gpvWordSimOracle n m w D_prog
          (Cslib.Matrix.toBinary fun i j => M i.succ j.succ)
          (gpvEncodeSyndrome n w fun j => M 0 j.succ) iStarRaw (some ch.idStar))).run
        ⟨if ((gpvEncodeSimCache n m w cache₁).lookup ch.idStar).isSome then
          gpvEncodeSimCache n m w cache₁
          else (ch.idStar, (gpvEncodeSyndrome n w (fun j => M 0 j.succ), none)) ::
            gpvEncodeSimCache n m w cache₁, false⟩)).bind
        (fun a => ProbComp.eval (pure ((if a.2.aborted then false else a.1) ^^ bit))) =
      PMF.map (· ^^ bit) ((ProbOracleComp.runWith
        (gpvIBESimHandler2PMF ((ProbComp.eval D_prog).map (gpvVecOfList m))
          (fun i j => M i.succ j.succ) ch.idStar)
        (ProbOracleComp.simulate (gpvToTypedOracleHandler n m w) (guess ch.state
          (DualRegev.serializeCiphertext
            ⟨fun i => M i.succ 0, M 0 0 + LWE.encodeBit w (if bit then ch.m₁ else ch.m₀)⟩)))
        (c₁', false)).map fun x => if x.2.2 then false else x.1) := by
  have hsim2 := gpvRunWith_sim_eq D_prog (fun i j => M i.succ j.succ)
    (gpvIBESimHandler2PMF ((ProbComp.eval D_prog).map (gpvVecOfList m))
      (fun i j => M i.succ j.succ) ch.idStar)
    (gpvEncodeSyndrome n w fun j => M 0 j.succ) iStarRaw (some ch.idStar)
    (guess ch.state (DualRegev.serializeCiphertext
      ⟨fun i => M i.succ 0, M 0 0 + LWE.encodeBit w (if bit then ch.m₁ else ch.m₀)⟩))
    (c₁', false)
    (gpvWordSimOracle_sim2_step D_prog _ (gpvEncodeSyndrome n w fun j => M 0 j.succ) ch.idStar
      iStarRaw)
  rw [DualRegev.lweExtractChallenge_toBinary, show (⟨if ((gpvEncodeSimCache n m w cache₁).lookup
      ch.idStar).isSome then gpvEncodeSimCache n m w cache₁
    else (ch.idStar, (gpvEncodeSyndrome n w fun j => M 0 j.succ, none)) ::
      gpvEncodeSimCache n m w cache₁, false⟩ : GPVWordSimState) =
      gpvEncodeSimState n m w (c₁', false) by subst hc₁'; simp only [gpvEncodeSimState,
        gpvEncodeSimCache, List.lookup_map_snd]; cases cache₁.lookup ch.idStar <;>
        simp [gpvEncodeSimEntry], ← hsim2]
  simp only [PMF.map, Function.comp_def, PMF.bind_bind, PMF.pure_bind, ProbComp.eval_pure,
    gpvEncodeSimState]

private theorem gpvWordLWEDistinguisherCore_eval_eq (n m w : ℕ → ℕ)
    (D_prog : ℕ → ProbComp (List ℤ)) (q₁ : ℕ → ℕ) (adv : GPVWordAdversaryFamily)
    (κ : ℕ) (M : _root_.Matrix (Fin (m κ + 1)) (Fin (n κ + 1)) (ZMod (2 ^ w κ))) :
    ProbComp.eval (gpvWordLWEDistinguisherCore n m w D_prog q₁ adv κ (Cslib.Matrix.toBinary M)) =
      (ProbComp.eval (ProbComp.sampleDyadicIndex (q₁ κ + 1))).bind fun iStarRaw =>
        if h : iStarRaw < q₁ κ + 1 then
          let A : _root_.Matrix (Fin (m κ)) (Fin (n κ)) (ZMod (2 ^ w κ)) :=
            fun i j => M i.succ j.succ
          let uSlot : Fin (n κ) → ZMod (2 ^ w κ) := fun j => M 0 j.succ
          let D_vec := (ProbComp.eval (D_prog κ)).map (gpvVecOfList (m κ))
          let advT := (adv.atParam κ).toTyped (n κ) (m κ) (w κ)
            (gpvEncodePre (m κ)) (gpvEncodeSyndrome (n κ) (w κ))
          (PMF.uniformOfFintype Bool).bind fun bit =>
            (gpvIBESimPhase A uSlot ⟨iStarRaw, h⟩ D_vec advT fun ch =>
              PMF.pure ⟨fun i => M i.succ 0,
                M 0 0 + LWE.encodeBit (w κ) (if bit then ch.m₁ else ch.m₀)⟩).map (· ^^ bit)
        else PMF.uniformOfFintype Bool := by
  unfold gpvWordLWEDistinguisherCore
  simp only [ProbComp.eval_bind, ProbComp.eval_uniform]
  rw [PMF.bind_comm (PMF.uniformOfFintype Bool)]
  refine PMF.bind_congr_on_support _ _ _ fun iStarRaw _ => ?_
  by_cases hlt : iStarRaw < q₁ κ + 1
  · simp only [hlt, ↓reduceDIte, ↓reduceIte, ProbComp.eval_bind]
    refine PMF.bind_congr_on_support _ _ _ fun bit _ => ?_
    rw [gpvLWEExtractA_toBinary, gpvLWEExtractUSlot_toBinary]
    let A : _root_.Matrix (Fin (m κ)) (Fin (n κ)) (ZMod (2 ^ w κ)) := fun i j => M i.succ j.succ
    let uSlot : Fin (n κ) → ZMod (2 ^ w κ) := fun j => M 0 j.succ
    have hsim1 := (gpvRunWith_sim_eq (D_prog κ) A
      (gpvIBESimHandler1PMF ((ProbComp.eval (D_prog κ)).map (gpvVecOfList (m κ)))
        A uSlot ⟨iStarRaw, hlt⟩)
      (gpvEncodeSyndrome (n κ) (w κ) uSlot) iStarRaw none
      (adv.choose κ (Cslib.Matrix.toBinary A)) ([], false)
      (gpvWordSimOracle_sim1_step (D_prog κ) A uSlot ⟨iStarRaw, hlt⟩)).symm
    dsimp only [GPVWordAdversary.toTyped, GPVWordAdversaryFamily.atParam,
      gpvToTypedOracleHandler] at hsim1 ⊢
    simp only [gpvEncodeSimState, gpvEncodeSimCache, List.map_nil] at hsim1
    rw [show _root_.Matrix.of (fun i j => M i.succ j.succ) = A from rfl,
      show (fun j => M 0 j.succ) = uSlot from rfl, hsim1]
    unfold gpvIBESimPhase
    simp only [PMF.map, Function.comp_def, PMF.bind_bind, PMF.pure_bind]
    refine PMF.bind_congr_on_support _ _ _ fun ⟨ch, ⟨cache₁, ab₁⟩⟩ _ => ?_
    have hslot : decide (gpvTargetSlotNat (q₁ κ) ((cache₁.map fun e => (e.1, gpvEncodeSimEntry
          (n κ) (m κ) (w κ) e.2)).map Prod.fst) ch.idStar = iStarRaw) =
        decide (gpvTargetSlot (q₁ κ) (cache₁.map Prod.fst) ch.idStar = ⟨iStarRaw, hlt⟩) := by
      simp only [List.map_map, Function.comp_def, ← gpvTargetSlot_val_eq, Fin.ext_iff]
    dsimp only at ⊢
    rw [hslot]
    by_cases hcond :
        (ab₁ || !decide (gpvTargetSlot (q₁ κ) (cache₁.map Prod.fst) ch.idStar = ⟨iStarRaw, hlt⟩)) =
          true
    · simp [hcond, ProbComp.eval_pure]
    · simp only [Bool.eq_false_iff.mpr hcond, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_bind]
      refine (gpvWordLWEDistinguisherCore_stage2_eq (D_prog κ) (adv.guess κ) M bit iStarRaw ch
        cache₁ _ rfl).trans ?_
      simp only [PMF.map, Function.comp_def, PMF.bind_bind, PMF.pure_bind]
      congr 1 with ⟨b₂, ⟨c₂, ab₂⟩⟩ : 1
      cases ab₂ <;> · dsimp only [A, uSlot]; congr 4; simp only [lookup_decidableEq_eq]
  · simp [hlt, ProbComp.eval_pure]

private theorem advantage_dyadicGuard_eq {q₁ : ℕ}
    (r u : Fin (q₁ + 1) → PMF Bool) (c : PMF Bool) :
    Game.advantage
        ((ProbComp.eval (ProbComp.sampleDyadicIndex (q₁ + 1))).bind fun i =>
          if h : i < q₁ + 1 then r ⟨i, h⟩ else c)
        ((ProbComp.eval (ProbComp.sampleDyadicIndex (q₁ + 1))).bind fun i =>
          if h : i < q₁ + 1 then u ⟨i, h⟩ else c) =
      ((q₁ + 1 : ℝ≥0) / dyadicSize (q₁ + 1)) *
        Game.advantage
          ((PMF.uniformOfFintype (Fin (q₁ + 1))).bind r)
          ((PMF.uniformOfFintype (Fin (q₁ + 1))).bind u) := by
  let N := q₁ + 1
  let M := dyadicSize N
  let pad (g : Fin N → PMF Bool) (i : Fin M) : PMF Bool :=
    if h : i.val < N then g ⟨i.val, h⟩ else c
  let f (i : ℕ) : ℝ :=
    if h : i < N then (Game.succProbability (r ⟨i, h⟩) : ℝ) - Game.succProbability (u ⟨i, h⟩)
    else 0
  have hbind (g : Fin N → PMF Bool) :
      ((ProbComp.eval (ProbComp.sampleDyadicIndex N)).bind fun i =>
          if h : i < N then g ⟨i, h⟩ else c) = (PMF.uniformOfFintype (Fin M)).bind (pad g) := by
    rw [ProbComp.eval_sampleDyadicIndex, PMF.bind_map]; rfl
  have hM : (M : ℝ) ≠ 0 := by exact_mod_cast (Probability.dyadicSize_pos N).ne'
  have hpad := Probability.mul_uniform_eq_padded_ite N M (Nat.succ_pos q₁)
    (Probability.lt_dyadicSize N).le f
  refine Game.advantage_eq_mul_of_sub_eq ?_
  rw [hbind r, hbind u, Game.succProbability_uniform, Game.succProbability_uniform,
    Game.succProbability_uniform, Game.succProbability_uniform]
  simp only [NNReal.coe_div, NNReal.coe_sum, NNReal.coe_natCast, Fintype.card_fin, ← sub_div,
    ← Finset.sum_sub_distrib, NNReal.coe_add, NNReal.coe_one]
  rw [Finset.sum_congr rfl fun i _ => show (Game.succProbability (pad r i) : ℝ) -
        Game.succProbability (pad u i) = if i.val < N then f i.val else 0 by
      by_cases h : i.val < N <;> simp [pad, f, h],
    Finset.sum_congr rfl fun i _ => show (Game.succProbability (r i) : ℝ) -
        Game.succProbability (u i) = f i.val by dsimp only [f]; rw [dite_eq_left i.isLt],
    div_eq_iff hM]
  calc (∑ i : Fin M, if i.val < N then f i.val else 0)
      = (M : ℝ) * ((∑ i : Fin M, if i.val < N then f i.val else 0) / M) := by field_simp
    _ = (N : ℝ) * ((∑ i : Fin N, f i.val) / N) := hpad.symm
    _ = (↑q₁ + 1) / ↑M * ((∑ i : Fin N, f i.val) / ↑(q₁ + 1)) * M := by
        dsimp only [N]; field_simp [hM]; push_cast; ring

/-- Exact dyadic-scaling identity relating `gpvIBELWEProb` (for the decoded sampler law
`(ProbComp.eval (D_prog κ)).map (gpvVecOfList (m κ))`) to `LWE.advantage` of
`gpvWordLWEDistinguisher`. -/
theorem gpvIBELWEProb_eq_dyadic_mul_advantage (n m w η q₁ : ℕ → ℕ)
    (D_prog : ℕ → ProbComp (List ℤ)) (adv : GPVWordAdversaryFamily) (κ : ℕ) :
    ((q₁ κ + 1 : ℝ≥0) / dyadicSize (q₁ κ + 1)) *
        gpvIBELWEProb (η κ) (q₁ κ) ((ProbComp.eval (D_prog κ)).map (gpvVecOfList (m κ)))
          ((adv.atParam κ).toTyped (n κ) (m κ) (w κ)
            (gpvEncodePre (m κ)) (gpvEncodeSyndrome (n κ) (w κ))) =
      LWE.advantage
        (PMF.uniformOfFintype (Fin (n κ) → ZMod (2 ^ w κ)))
        (PMF.pi fun _ : Fin (m κ + 1) => LWE.noiseLaw (w κ) (η κ))
        (gpvWordLWEDistinguisher n m w D_prog q₁ adv κ) := by
  let D_vec := (ProbComp.eval (D_prog κ)).map (gpvVecOfList (m κ))
  let advT := (adv.atParam κ).toTyped (n κ) (m κ) (w κ)
    (gpvEncodePre (m κ)) (gpvEncodeSyndrome (n κ) (w κ))
  let stepAdv (M : _root_.Matrix (Fin (m κ + 1)) (Fin (n κ + 1)) (ZMod (2 ^ w κ)))
      (iStar : Fin (q₁ κ + 1)) : PMF Bool :=
    (PMF.uniformOfFintype Bool).bind fun bit =>
      (gpvIBESimPhase (fun i j => M i.succ j.succ) (fun j => M 0 j.succ) iStar D_vec advT fun ch =>
        PMF.pure ⟨fun i => M i.succ 0,
          M 0 0 + LWE.encodeBit (w κ) (if bit then ch.m₁ else ch.m₀)⟩).map (· ^^ bit)
  have hwrap (law : PMF (_root_.Matrix (Fin (m κ + 1)) (Fin (n κ + 1)) (ZMod (2 ^ w κ)))) :
      law.bind (fun M => ProbComp.eval
          (gpvWordLWEDistinguisherCore n m w D_prog q₁ adv κ (Cslib.Matrix.toBinary M))) =
        (ProbComp.eval (ProbComp.sampleDyadicIndex (q₁ κ + 1))).bind fun iStarRaw =>
          if h : iStarRaw < q₁ κ + 1 then law.bind (fun M => stepAdv M ⟨iStarRaw, h⟩)
          else PMF.uniformOfFintype Bool := by
    have hrhs : ((ProbComp.eval (ProbComp.sampleDyadicIndex (q₁ κ + 1))).bind fun iStarRaw =>
        if h : iStarRaw < q₁ κ + 1 then law.bind (fun M => stepAdv M ⟨iStarRaw, h⟩)
        else PMF.uniformOfFintype Bool) =
        (ProbComp.eval (ProbComp.sampleDyadicIndex (q₁ κ + 1))).bind fun iStarRaw =>
          law.bind fun M => if h : iStarRaw < q₁ κ + 1 then stepAdv M ⟨iStarRaw, h⟩
            else PMF.uniformOfFintype Bool := by
      congr 1 with iStarRaw : 1
      by_cases h : iStarRaw < q₁ κ + 1
      · simp [h]
      · rw [show (if h' : iStarRaw < q₁ κ + 1 then law.bind (fun M => stepAdv M ⟨iStarRaw, h'⟩)
            else PMF.uniformOfFintype Bool) = PMF.uniformOfFintype Bool from by simp [h]]
        drop_uniform with M
        simp [h]
    rw [hrhs]
    simp_rw [gpvWordLWEDistinguisherCore_eval_eq]
    pmf_swap
  have hadv_unif (law : PMF (_root_.Matrix (Fin (m κ + 1)) (Fin (n κ + 1)) (ZMod (2 ^ w κ)))) :
      law.bind (gpvIBELWEAdv (q₁ κ) D_vec advT) =
        (PMF.uniformOfFintype (Fin (q₁ κ + 1))).bind fun iStar =>
          law.bind (fun M => stepAdv M iStar) := by
    unfold gpvIBELWEAdv; simp only [PMF.map_bind, stepAdv]; pmf_swap
  have hreal : LWE.realGame (PMF.uniformOfFintype (Fin (n κ) → ZMod (2 ^ w κ)))
      (PMF.pi fun _ : Fin (m κ + 1) => LWE.noiseLaw (w κ) (η κ))
      (gpvWordLWEDistinguisher n m w D_prog q₁ adv κ) =
      (LWE.publicMatrixLaw (n κ) (m κ + 1) (LWE.noiseLaw (w κ) (η κ))).bind fun M =>
        ProbComp.eval
          (gpvWordLWEDistinguisherCore n m w D_prog q₁ adv κ (Cslib.Matrix.toBinary M)) := by
    simpa [Cslib.Crypto.distinguishingGame_eq_bind, LWE.realEnsemble, PMF.bind_map,
      Function.comp_def, gpvWordLWEDistinguisher] using
      (LWE.distinguishingGame_realEnsemble (n := n) (m := fun κ => m κ + 1) (w := w)
        (fun κ => LWE.noiseLaw (w κ) (η κ))
        (gpvWordLWEDistinguisherCore n m w D_prog q₁ adv) κ).symm
  have hrand : LWE.randomGame (gpvWordLWEDistinguisher n m w D_prog q₁ adv κ) =
      (PMF.uniformOfFintype (_root_.Matrix (Fin (m κ + 1)) (Fin (n κ + 1)) (ZMod (2 ^ w κ)))).bind
        fun M => ProbComp.eval
          (gpvWordLWEDistinguisherCore n m w D_prog q₁ adv κ (Cslib.Matrix.toBinary M)) := by
    simpa [Cslib.Crypto.distinguishingGame_eq_bind, LWE.uniformEnsemble, PMF.bind_map,
      Function.comp_def, gpvWordLWEDistinguisher] using
      (LWE.distinguishingGame_uniformEnsemble (n := n) (m := fun κ => m κ + 1) (w := w)
        (gpvWordLWEDistinguisherCore n m w D_prog q₁ adv) κ).symm
  rw [LWE.advantage, hreal, hrand, hwrap, hwrap, gpvIBELWEProb, hadv_unif, hadv_unif]
  exact (advantage_dyadicGuard_eq _ _ (PMF.uniformOfFintype Bool)).symm

/-- Dyadic-range upper bound deriving
`(q₁ κ + 1) * gpvIBELWEProb ≤ 2 * (q₁ κ + 2) * LWE.advantage`. -/
theorem mul_gpvIBELWEProb_le_advantage (n m w η q₁ : ℕ → ℕ)
    (D_prog : ℕ → ProbComp (List ℤ)) (adv : GPVWordAdversaryFamily) (κ : ℕ) :
    ((q₁ κ + 1 : ℕ) : ℝ≥0) *
        gpvIBELWEProb (η κ) (q₁ κ) ((ProbComp.eval (D_prog κ)).map (gpvVecOfList (m κ)))
          ((adv.atParam κ).toTyped (n κ) (m κ) (w κ)
            (gpvEncodePre (m κ)) (gpvEncodeSyndrome (n κ) (w κ))) ≤
      2 * ((q₁ κ + 2 : ℕ) : ℝ≥0) *
        LWE.advantage
          (PMF.uniformOfFintype (Fin (n κ) → ZMod (2 ^ w κ)))
          (PMF.pi fun _ : Fin (m κ + 1) => LWE.noiseLaw (w κ) (η κ))
          (gpvWordLWEDistinguisher n m w D_prog q₁ adv κ) := by
  have heq := gpvIBELWEProb_eq_dyadic_mul_advantage n m w η q₁ D_prog adv κ
  have hd_pos : (0 : ℝ≥0) < dyadicSize (q₁ κ + 1) := by
    exact_mod_cast Probability.dyadicSize_pos (q₁ κ + 1)
  have hd_le : (dyadicSize (q₁ κ + 1) : ℝ≥0) ≤ 2 * ((q₁ κ + 2 : ℕ) : ℝ≥0) := by
    exact_mod_cast (Probability.dyadicSize_le (q₁ κ + 1)).trans_eq (by ring)
  calc ((q₁ κ + 1 : ℕ) : ℝ≥0) *
        gpvIBELWEProb (η κ) (q₁ κ) ((ProbComp.eval (D_prog κ)).map (gpvVecOfList (m κ)))
          ((adv.atParam κ).toTyped (n κ) (m κ) (w κ)
            (gpvEncodePre (m κ)) (gpvEncodeSyndrome (n κ) (w κ)))
      = (dyadicSize (q₁ κ + 1) : ℝ≥0) *
          (((q₁ κ + 1 : ℝ≥0) / dyadicSize (q₁ κ + 1)) *
            gpvIBELWEProb (η κ) (q₁ κ) ((ProbComp.eval (D_prog κ)).map (gpvVecOfList (m κ)))
              ((adv.atParam κ).toTyped (n κ) (m κ) (w κ)
                (gpvEncodePre (m κ)) (gpvEncodeSyndrome (n κ) (w κ)))) := by
          push_cast
          rw [← mul_assoc, mul_div_cancel₀ _ hd_pos.ne']
    _ = (dyadicSize (q₁ κ + 1) : ℝ≥0) *
          LWE.advantage
            (PMF.uniformOfFintype (Fin (n κ) → ZMod (2 ^ w κ)))
            (PMF.pi fun _ : Fin (m κ + 1) => LWE.noiseLaw (w κ) (η κ))
            (gpvWordLWEDistinguisher n m w D_prog q₁ adv κ) := by rw [heq]
    _ ≤ 2 * ((q₁ κ + 2 : ℕ) : ℝ≥0) *
          LWE.advantage
            (PMF.uniformOfFintype (Fin (n κ) → ZMod (2 ^ w κ)))
            (PMF.pi fun _ : Fin (m κ + 1) => LWE.noiseLaw (w κ) (η κ))
            (gpvWordLWEDistinguisher n m w D_prog q₁ adv κ) :=
          mul_le_mul_of_nonneg_right hd_le bot_le

end Cslib.Crypto.GPVIBE
