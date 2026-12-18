/-
Copyright (c) 2026 Olivia Daniels, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Olivia Daniels, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.SymAnd.ACC0.ThrEval.BoxCore
import CslibFrontier.Computability.Circuit.Boolean.SymAnd.ACC0.ThrEval.BoxStage1
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.RadixTransform
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.StreamPasses
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.List.ZipSum
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Ring

/-!
# Stages 2–3 native `MultiTapeTM` `ComputableInOWithOutput` certificates (`fastEval`)

Proves native `MultiTapeTM` `ComputableInOWithOutput` certificates for Stage 2 (`matPOf`, `colMeta`,
`matQOf`, `rectMatMul`, `bulkCountsOf`), Stage 3 (`bndCandsOf`, `bndHitsOf`, `boundaryCountsOf`),
and the full fast evaluator `fastEval` under `fastBox d x + rectMatMulTime c_rm (matMulInputOf x)`.

## Main results

* `Cslib.Circuits.Boolean.SymAnd.ThrEval.matQOf_bounds`: length and entry-encoding bounds for
  `matQOf`.
* `Cslib.Circuits.Boolean.SymAnd.ThrEval.computableInO_fastEval`: native `MultiTapeTM`
  `ComputableInOWithOutput` certificate for `fastEval`.
-/

public section

namespace Cslib.Circuits.Boolean.SymAnd.ThrEval

open Finset Cslib.BitString Cslib.Circuits.Boolean Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime

/-! #### 4.6 Stage 2 (`matP`, `matQ`, `bulkCounts`), Stage 3 (`bndCands`, `boundaryCounts`) -/

private theorem box_zipPair {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {d1 d2 : ℕ} {L1 : SymAndThrInstance → List α} {L2 : SymAndThrInstance → List β}
    (h1 : ComputableInOWithOutput L1 encSymAndThrInstance (encList encA) (fastBox d1) (fastBox d1))
    (h2 : ComputableInOWithOutput L2 encSymAndThrInstance (encList encB) (fastBox d2) (fastBox d2))
    (h1_len : (fun x => (L1 x).length) ≼ fastLen)
    (h1_mem : ∃ c, ∀ x, ∀ a ∈ L1 x, (encA a).length ≤ c * (fastWidth x + 1))
    (h2_len : (fun x => (L2 x).length) ≼ fastLen)
    (h2_mem : ∃ c, ∀ x, ∀ b ∈ L2 x, (encB b).length ≤ c * (fastWidth x + 1)) :
    (∃ d, ComputableInOWithOutput (fun x => List.zipWith Prod.mk (L1 x) (L2 x))
      encSymAndThrInstance (encList (encProd encA encB)) (fastBox d) (fastBox d)) ∧
    (∃ c, ∀ x, ∀ p ∈ List.zipWith Prod.mk (L1 x) (L2 x),
      (encProd encA encB p).length ≤ c * (fastWidth x + 1)) :=
  ⟨computableInO_listZipWith_box h1 h2 (id' (encIn := encProd encA encB))
      fastLen_size_bigO h1_len h1_mem h2_len h2_mem,
    mem_zipWith_mk_len_le encA encB h1_mem h2_mem⟩

private def matPEntriesOf (x : SymAndThrInstance) : List (ℕ × ℤ) :=
  let p := evalParamsOf x
  let idxs := List.range (p.N₁ * p.M)
  let offFor := idxs.map fun idx => (gateOffsetsFrom p.B 0 0 x.gates).getD (idx % p.M) (0, 0)
  List.zipWith (fun idx (bo : List ℕ × (ℕ × ℕ)) =>
      ((idx / p.M) * p.dIn + bo.2.2 + Nat.ofDigits p.B bo.1, (1 : ℤ)))
    idxs (List.zipWith Prod.mk (bktVecTableOf x) offFor)

private theorem matPEntriesOf_bounds (x : SymAndThrInstance) :
    (matPEntriesOf x).length ≤ fastLen x ∧
    ∀ q ∈ matPEntriesOf x,
      (encNat q.1).length ≤ 12 * (fastWidth x + 1) ∧
      (encIntBin q.2).length ≤ 12 * (fastWidth x + 1) := by
  have hdom := fastLen_dom x
  have hNM_le := hdom.N₁_mul_M_le
  refine ⟨by
      dsimp only [matPEntriesOf]
      rw [List.length_zipWith, List.length_range]
      exact (Nat.min_le_left _ _).trans hNM_le, fun q hq => ?_⟩
  obtain ⟨idx, hi, bo, hbo_m, rfl⟩ := List.exists_of_mem_zipWith hq
  obtain ⟨v, hv, o, ho, rfl⟩ := List.exists_of_mem_zipWith hbo_m
  obtain ⟨hvl, huv, _⟩ := (vecTable_bounds x).2.2 v hv
  have hidx_le : idx / (evalParamsOf x).M ≤ fastLen x :=
    (Nat.div_le_self _ _).trans ((List.mem_range.mp hi).le.trans hNM_le)
  have ho2_le : o.2 ≤ fastLen x := by
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp ho
    rcases List.getD_mem_or (gateOffsetsFrom (evalParamsOf x).B 0 0 x.gates) (j % _) (0, 0) with
      hm | h0
    · exact (gateOffsets_mem_bounds x hm).2.1
    · rw [h0]; exact Nat.zero_le _
  have hbb_sz : (Nat.ofDigits (evalParamsOf x).B v).size ≤ 6 * (fastWidth x + 1) := by
    have h1 := size_ofDigits_le (evalParamsOf x).B v ((fastLen x).size + 1) fun d hd =>
      (Nat.size_le_size (huv d hd)).trans (size_fastLen_add_one x)
    have hB := size_B_le_fastWidth x
    have h2 := h1.trans (Nat.mul_le_mul hvl (by omega :
      (evalParamsOf x).B.size + ((fastLen x).size + 1) + 1 ≤ 3 * (fastLen x).size + 3))
    have h3 : (evalParamsOf x).K * (3 * (fastLen x).size + 3) =
        3 * ((evalParamsOf x).K * (fastLen x).size) + 3 * (evalParamsOf x).K := by ring
    rw [h3] at h2
    dsimp only [fastWidth]; omega
  have hkey_sz : (encNat ((idx / (evalParamsOf x).M) * (evalParamsOf x).dIn + o.2 +
      Nat.ofDigits (evalParamsOf x).B v)).length ≤ 12 * (fastWidth x + 1) := by
    rw [length_encNat_eq_size]
    have := Nat.size_add_le_max ((idx / (evalParamsOf x).M) * (evalParamsOf x).dIn + o.2)
      (Nat.ofDigits (evalParamsOf x).B v)
    have hmul := encNat_mul_add_le_fastWidth x hidx_le hdom.dIn_le ho2_le
    rw [length_encNat_eq_size] at hmul
    dsimp only [fastWidth] at hbb_sz ⊢; omega
  have hv_sz : (encIntBin (1 : ℤ)).length ≤ 2 := by rw [length_encIntBin]; decide
  exact ⟨hkey_sz, hv_sz.trans (by omega)⟩

private theorem box_matPEntriesOf :
    ∃ d,
      ComputableInOWithOutput matPEntriesOf encSymAndThrInstance
      (encList (encProd encNat encIntBin))
      (fastBox d) (fastBox d) := by
  obtain ⟨dp, hP⟩ := box_evalParamsOf
  obtain ⟨doff, hoff⟩ := box_gateOffsetsFrom
  obtain ⟨dbkt, hbkt⟩ := box_bktVecTableOf
  have hNM_le (x : SymAndThrInstance) :
      (evalParamsOf x).N₁ * (evalParamsOf x).M ≤ fastLen x :=
    (fastLen_dom x).N₁_mul_M_le
  have hNM_poly : ComputableInPolyTime (fun p : EvalParams => p.N₁ * p.M) encEvalParams encNat :=
    by polytime
  obtain ⟨drNM, hrNM⟩ := box_evalRange hNM_poly hNM_le
  obtain ⟨dmq, hmq⟩ := box_evalRangeMap hNM_poly (by polytime : ComputableInPolyTime
    (fun q : EvalParams × ℕ => q.2 % q.1.M) (encProd encEvalParams encNat) encNat) hNM_le
  obtain ⟨doffFor, hoffFor⟩ := computableInO_listMap_getD_box ((0 : ℕ), (0 : ℕ)) hoff hmq
    fastLen_size_bigO
    ⟨1, fun x => by
      dsimp only
      rw [gateOffsetsFrom_spec, List.length_map, List.length_range, ← evalParams_M x]
      have := (fastLen_dom x).M_le
      omega⟩
    ⟨5, fun x _ ho => (gateOffsets_mem_bounds x ho).2.2⟩
    ((BigOLe.of_le fun _ => by simp only [List.length_map]; exact le_rfl).trans
      (range_len_bigO hNM_le))
    ⟨1, encNat_mem_mod_range_le (dFn := fun x => (evalParamsOf x).M) hNM_le⟩
  obtain ⟨⟨dbo, hbo⟩, hbo_mem⟩ := box_zipPair hbkt hoffFor
    ⟨3, fun x => (vecTable_bounds x).2.1.trans (by omega)⟩
    ⟨6, fun x v hv => ((vecTable_bounds x).2.2 v hv).2.2⟩
    ((BigOLe.of_le fun _ => by simp only [List.length_map]; exact le_rfl).trans
      (range_len_bigO hNM_le))
    (mem_map_getD_len_le (encProd encNat encNat) (0, 0)
      ⟨5, fun x _ ho => (gateOffsets_mem_bounds x ho).2.2⟩)
  have hbb : ComputableInPolyTime (fun q : EvalParams × (ℕ × (List ℕ × (ℕ × ℕ))) =>
      Nat.ofDigits q.1.B q.2.2.1)
      (encProd encEvalParams (encProd encNat (encProd (encList encNat) (encProd encNat encNat))))
      encNat := polyTime_ofDigits.comp (by polytime : ComputableInPolyTime
        (fun q : EvalParams × (ℕ × (List ℕ × (ℕ × ℕ))) => (q.1.B, q.2.2.1))
        (encProd encEvalParams (encProd encNat (encProd (encList encNat) (encProd encNat encNat))))
        (encProd encNat (encList encNat)))
  have hent_poly : ComputableInPolyTime (fun q : EvalParams × (ℕ × (List ℕ × (ℕ × ℕ))) =>
      ((q.2.1 / q.1.M) * q.1.dIn + q.2.2.2.2 + Nat.ofDigits q.1.B q.2.2.1, (1 : ℤ)))
      (encProd encEvalParams (encProd encNat (encProd (encList encNat) (encProd encNat encNat))))
      (encProd encNat encIntBin) := by polytime
  obtain ⟨dent, hent⟩ := computableInO_zipWithPar_box hP hrNM hbo hent_poly
    fastLen_size_bigO box_evalParams_sz
    (range_len_bigO hNM_le) ⟨1, encNat_mem_range_le hNM_le⟩
    ⟨1, fun x => by
      dsimp only
      simp only [List.length_zipWith, List.length_map, List.length_range]
      exact (Nat.min_le_right _ _).trans (by have := hNM_le x; omega)⟩
    hbo_mem
  exact ⟨dent, hent.of_enc_eq fun x => congrArg (encList (encProd encNat encIntBin)) (by
    dsimp only [matPEntriesOf]
    rw [List.map_map]
    rfl)⟩

private theorem box_matPOf :
    ∃ d,
      ComputableInOWithOutput matPOf encSymAndThrInstance (encList encIntBin) (fastBox d)
      (fastBox d) := by
  obtain ⟨dp, hP⟩ := box_evalParamsOf
  obtain ⟨dent, hent⟩ := box_matPEntriesOf
  have hND_le (x : SymAndThrInstance) :
      (evalParamsOf x).N₁ * (evalParamsOf x).dIn ≤ fastLen x :=
    (fastLen_dom x).N₁_mul_dIn_le
  obtain ⟨dN1D, hN1D⟩ := box_poly hP (by polytime :
    ComputableInPolyTime (fun p : EvalParams => p.N₁ * p.dIn) encEvalParams encNat)
    box_evalParams_sz
  obtain ⟨drND, hrND⟩ := box_listRange_le hN1D hND_le
  obtain ⟨db, hb⟩ := box_poly hN1D (unary_to_binary.comp binary_size) (encNat_le_fastWidth hND_le)
  exact computableInO_gatherByKey_box (0 : ℤ) hb hent hrND fastLen_size_bigO
    ⟨1, fun x => by
      dsimp only
      have := Nat.size_le_size (hND_le x)
      dsimp only [fastWidth]; omega⟩
    ⟨1, fun x => (matPEntriesOf_bounds x).1.trans (by omega)⟩
    (range_len_bigO hND_le)
    ⟨12, fun x q hq => (matPEntriesOf_bounds x).2 q hq⟩
    ⟨1, encNat_mem_range_le hND_le⟩

private theorem colMetaScan_fold_inv (c : ℕ × ℕ) (l : List (List Bool × ((ℕ × ℕ) ⊕ ℕ))) :
    let next : (ℕ × ℕ) × (List Bool × ((ℕ × ℕ) ⊕ ℕ)) → ℕ × ℕ :=
      fun q => q.2.2.elim id fun _ => q.1
    l.foldl (fun s a => next (s, a)) c = c ∨
      ∃ k, (k, Sum.inl (l.foldl (fun s a => next (s, a)) c)) ∈ l := by
  intro next
  induction l generalizing c with
  | nil => exact Or.inl rfl
  | cons a t ih =>
    rcases a with ⟨k, v | d⟩
    · rcases ih v with h | ⟨k', hk'⟩
      · exact Or.inr ⟨k, by simp [next, h]⟩
      · exact Or.inr ⟨k', List.mem_cons_of_mem _ (by simpa [next] using hk')⟩
    · rcases ih c with h | ⟨k', hk'⟩
      · exact Or.inl (by simpa [next] using h)
      · exact Or.inr ⟨k', List.mem_cons_of_mem _ (by simpa [next] using hk')⟩

private theorem colMetaScan_mem_inv (c : ℕ × ℕ) (l : List (List Bool × ((ℕ × ℕ) ⊕ ℕ))) :
    (colMetaScan c l).length ≤ l.length ∧
    ∀ p ∈ colMetaScan c l,
      (p.1 = c.1 ∨ ∃ k u, (k, Sum.inl u) ∈ l ∧ p.1 = u.1) ∧
      ∃ k d, (k, Sum.inr d) ∈ l ∧ p.2 ≤ d := by
  induction l generalizing c with
  | nil => simp [colMetaScan]
  | cons a t ih =>
    rcases a with ⟨k, v | d⟩
    · obtain ⟨hl, hm⟩ := ih v
      refine ⟨by simp [colMetaScan]; omega, fun p hp => ?_⟩
      obtain ⟨h1, k', d', hd', h2⟩ := hm p hp
      refine ⟨?_, k', d', List.mem_cons_of_mem _ hd', h2⟩
      rcases h1 with hp1 | ⟨k'', u, hu, hpu⟩
      · exact Or.inr ⟨k, v, List.mem_cons_self, hp1⟩
      · exact Or.inr ⟨k'', u, List.mem_cons_of_mem _ hu, hpu⟩
    · obtain ⟨hl, hm⟩ := ih c
      refine ⟨by simp [colMetaScan]; omega, fun p hp => ?_⟩
      rw [colMetaScan, List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact ⟨Or.inl rfl, k, d, List.mem_cons_self, Nat.sub_le _ _⟩
      · obtain ⟨h1, k', d', hd', h2⟩ := hm p hp
        refine ⟨?_, k', d', List.mem_cons_of_mem _ hd', h2⟩
        rcases h1 with h1 | ⟨k'', u, hu, hpu⟩
        · exact Or.inl h1
        · exact Or.inr ⟨k'', u, List.mem_cons_of_mem _ hu, hpu⟩

private theorem colMetaScan_bounds (cur : ℕ × ℕ) (L : List (List Bool × ((ℕ × ℕ) ⊕ ℕ))) :
    let next : (ℕ × ℕ) × (List Bool × ((ℕ × ℕ) ⊕ ℕ)) → ℕ × ℕ :=
      fun q => q.2.2.elim id fun _ => q.1
    let emit : (ℕ × ℕ) × (List Bool × ((ℕ × ℕ) ⊕ ℕ)) → List (ℕ × ℕ) :=
      fun q => q.2.2.elim (fun _ => []) fun d => [(q.1.1, d - q.1.2)]
    encList (encProd encNat encNat) (colMetaScan cur L) =
      streamEmit next (fun q => encList (encProd encNat encNat) (emit q)) cur L ∧
    (colMetaScan cur L).length ≤ L.length ∧
    (∀ j ≤ L.length, streamState cur next L j = cur ∨
      ∃ k, (k, Sum.inl (streamState cur next L j)) ∈ L) ∧
    (∀ p ∈ colMetaScan cur L,
      (p.1 = cur.1 ∨ ∃ k c, (k, Sum.inl c) ∈ L ∧ p.1 = c.1) ∧
      ∃ k d, (k, Sum.inr d) ∈ L ∧ p.2 ≤ d) := by
  intro next emit
  have hse : ∀ c l, encList (encProd encNat encNat) (colMetaScan c l) =
      streamEmit next (fun q => encList (encProd encNat encNat) (emit q)) c l := by
    intro c l
    induction l generalizing c with
    | nil => rfl
    | cons a t ih =>
      rcases a with ⟨k, v | d⟩ <;> simp [colMetaScan, streamEmit, next, emit, ih]
  refine ⟨hse cur L, (colMetaScan_mem_inv cur L).1, fun j _ => ?_, (colMetaScan_mem_inv cur L).2⟩
  rcases colMetaScan_fold_inv cur (L.take j) with h | ⟨k, hk⟩
  · exact Or.inl h
  · exact Or.inr ⟨k, List.mem_of_mem_take hk⟩

private def colMetaCombOf (x : SymAndThrInstance) : List (List Bool × ((ℕ × ℕ) ⊕ ℕ)) :=
  ((gateOffsetsFrom (evalParamsOf x).B 0 0 x.gates).map fun c =>
      (false :: Nat.bits c.2, (Sum.inl c : (ℕ × ℕ) ⊕ ℕ))) ++
    ((List.range (evalParamsOf x).dIn).map fun d =>
      (true :: Nat.bits d, (Sum.inr d : (ℕ × ℕ) ⊕ ℕ)))

private theorem colMetaCombOf_bounds (x : SymAndThrInstance) :
    (colMetaCombOf x).length ≤ 2 * (fastLen x + 1) ∧
    ∀ q ∈ colMetaCombOf x,
      (encProd encBits (encSum (encProd encNat encNat) encNat) q).length ≤
        10 * (fastWidth x + 1) := by
  refine ⟨?_, fun q hq => ?_⟩
  · simp only [colMetaCombOf, List.length_append, List.length_map, List.length_range,
      gateOffsetsFrom_spec]
    have := (fastLen_dom x).dIn_le
    have := (fastLen_dom x).M_le
    rw [← evalParams_M x]
    omega
  · rcases List.mem_append.mp hq with h1 | h2
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp h1
      obtain ⟨h1l, h2l, _⟩ := gateOffsets_mem_bounds x hc
      have h1s := Nat.size_le_size h1l
      have h2s := Nat.size_le_size h2l
      enc_len [Nat.size_eq_bits_len, length_encNat_eq_size, fastWidth]
    · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp h2
      have hds := Nat.size_le_size ((List.mem_range.mp hd).le.trans (fastLen_dom x).dIn_le)
      enc_len [Nat.size_eq_bits_len, length_encNat_eq_size, fastWidth]

private theorem box_colMetaSorted :
    ∃ d,
      ComputableInOWithOutput
      (fun x => radixSortLSB ((evalParamsOf x).dIn.size + 1) (colMetaCombOf x))
      encSymAndThrInstance (encRadixList (encSum (encProd encNat encNat) encNat))
      (fastBox d) (fastBox d) := by
  obtain ⟨dp, hP⟩ := box_evalParamsOf
  obtain ⟨doff, hoff⟩ := box_gateOffsetsFrom
  have hD := encEvalParams_dIn_inO.comp_linear hP
  obtain ⟨drD, hrD⟩ := box_listRange_le hD fun x => (fastLen_dom x).dIn_le
  let encIt := encProd encBits (encSum (encProd encNat encNat) encNat)
  have hf1 : ComputableInPolyTime (fun c : ℕ × ℕ =>
      (false :: Nat.bits c.2, (Sum.inl c : (ℕ × ℕ) ⊕ ℕ))) (encProd encNat encNat) encIt :=
    (bitsAppend (const [false]) (natBits.comp (snd _ _))).prod
      (by polytime : ComputableInPolyTime (fun c : ℕ × ℕ => (Sum.inl c : (ℕ × ℕ) ⊕ ℕ))
        (encProd encNat encNat) (encSum (encProd encNat encNat) encNat))
  have hf2 : ComputableInPolyTime (fun d : ℕ =>
      (true :: Nat.bits d, (Sum.inr d : (ℕ × ℕ) ⊕ ℕ))) encNat encIt :=
    (bitsAppend (const [true]) natBits).prod
      (by polytime : ComputableInPolyTime (fun d : ℕ => (Sum.inr d : (ℕ × ℕ) ⊕ ℕ))
        encNat (encSum (encProd encNat encNat) encNat))
  obtain ⟨dm1, hm1⟩ := computableInO_streamMap_box hoff hf1
    ⟨1, fun x => by
      dsimp only
      rw [gateOffsetsFrom_spec, List.length_map, List.length_range, ← evalParams_M x]
      have := (fastLen_dom x).M_le
      omega⟩
    ⟨5, fun x _ ho => (gateOffsets_mem_bounds x ho).2.2⟩
  obtain ⟨dm2, hm2⟩ := computableInO_streamMap_box hrD hf2
    (range_len_bigO fun x => (fastLen_dom x).dIn_le)
    ⟨1, encNat_mem_range_le fun x => (fastLen_dom x).dIn_le⟩
  have hsz1 : ComputableInPolyTime (fun n : ℕ => n.size + 1) encNat encNat :=
    binary_add' (unary_to_binary.comp binary_size) (const 1)
  obtain ⟨db, hb⟩ := box_poly hD hsz1
    (encNat_le_fastWidth fun x => (fastLen_dom x).dIn_le)
  obtain ⟨drs, _, hrs⟩ := computableInO_radixSortLSB_box hb (computableInO_append_box hm1 hm2)
    (BigOLe.refl _)
    ⟨2, fun x => by
      dsimp only [Function.comp_apply]
      have := Nat.size_le_size (fastLen_dom x).dIn_le
      dsimp only [fastWidth]; omega⟩
    ⟨2, fun x => (colMetaCombOf_bounds x).1⟩ ⟨10, fun x q hq => (colMetaCombOf_bounds x).2 q hq⟩
  exact ⟨drs, hrs.of_enc_eq fun _ => rfl⟩

private theorem box_colMeta :
    ∃ d, ComputableInOWithOutput
      (fun x : SymAndThrInstance =>
        buildColMeta (evalParamsOf x).dIn (gateOffsetsFrom (evalParamsOf x).B 0 0 x.gates))
      encSymAndThrInstance (encList (encProd encNat encNat)) (fastBox d) (fastBox d) := by
  obtain ⟨drs, hrs⟩ := box_colMetaSorted
  let encIt := encProd encBits (encSum (encProd encNat encNat) encNat)
  let next : (ℕ × ℕ) × (List Bool × ((ℕ × ℕ) ⊕ ℕ)) → ℕ × ℕ :=
    fun q => q.2.2.elim id fun _ => q.1
  let emit : (ℕ × ℕ) × (List Bool × ((ℕ × ℕ) ⊕ ℕ)) → List (ℕ × ℕ) :=
    fun q => q.2.2.elim (fun _ => []) fun d => [(q.1.1, d - q.1.2)]
  have hnext : ComputableInPolyTime next (encProd (encProd encNat encNat) encIt)
      (encProd encNat encNat) := by polytime [next]
  have hemit : ComputableInPolyTime emit (encProd (encProd encNat encNat) encIt)
      (encList (encProd encNat encNat)) := by polytime [emit]
  have hcomb_len : (fun x => (colMetaCombOf x).length) ≼ fastLen :=
    ⟨2, fun x => (colMetaCombOf_bounds x).1⟩
  exact computableInO_streamFold_emit_box (computableInO_const_box 1 ((0 : ℕ), (0 : ℕ)))
    hrs hnext hemit (fun x => (colMetaScan_bounds (0, 0) _).1)
    ((BigOLe.of_le fun x => (perm_radixSortLSB _ _).length_eq.le).trans hcomb_len)
    ⟨10, fun x j hj => by
      rcases (colMetaScan_bounds (0, 0) _).2.2.1 j hj with h0 | ⟨k, hk⟩
      · rw [h0]
        have : (encProd encNat encNat (0, 0)).length ≤ 10 := by decide
        omega
      · have h1 := (colMetaCombOf_bounds x).2 _ ((perm_radixSortLSB _ _).mem_iff.mp hk)
        simp only [next, length_encProd, encSum_inl, List.length_cons] at h1 ⊢
        omega⟩
    ⟨10, fun x q hq => (colMetaCombOf_bounds x).2 q ((perm_radixSortLSB _ _).mem_iff.mp hq)⟩
    ((BigOLe.of_le fun x => (colMetaScan_bounds (0, 0) _).2.1.trans
      (perm_radixSortLSB _ _).length_eq.le).trans hcomb_len)
    ⟨32, fun x p hp => by
      obtain ⟨h1, k, d, hd, h2⟩ := (colMetaScan_bounds (0, 0) _).2.2.2 p hp
      have hp1 : (encNat p.1).length ≤ 10 * (fastWidth x + 1) := by
        rcases h1 with h0 | ⟨k', c, hc, hpc⟩
        · rw [h0]; simp [encNat_apply]
        · have hm := (colMetaCombOf_bounds x).2 _ ((perm_radixSortLSB _ _).mem_iff.mp hc)
          rw [hpc]
          simp only [length_encProd, encSum_inl, List.length_cons] at hm
          omega
      have hp2 : (encNat p.2).length ≤ 10 * (fastWidth x + 1) := by
        have hm := (colMetaCombOf_bounds x).2 _ ((perm_radixSortLSB _ _).mem_iff.mp hd)
        have hle := length_encNat_mono h2
        simp only [length_encProd, encSum_inr, List.length_cons] at hm
        omega
      enc_len⟩

private theorem colMetaOf_bounds (x : SymAndThrInstance) :
    (buildColMeta (evalParamsOf x).dIn
      (gateOffsetsFrom (evalParamsOf x).B 0 0 x.gates)).length ≤ 2 * fastLen x ∧
    ∀ c ∈ buildColMeta (evalParamsOf x).dIn (gateOffsetsFrom (evalParamsOf x).B 0 0 x.gates),
      c.1 ≤ fastLen x ∧ c.2 ≤ fastLen x ∧
        (encProd encNat encNat c).length ≤ 5 * (fastWidth x + 1) := by
  have hdom := fastLen_dom x
  refine ⟨(colMetaScan_bounds (0, 0) _).2.1.trans (by
      rw [(perm_radixSortLSB _ _).length_eq, List.length_append, List.length_map, List.length_map,
        gateOffsetsFrom_spec, List.length_map, List.length_range, List.length_range,
        ← evalParams_M x]
      have := hdom.M_le
      have := hdom.dIn_le
      omega), fun c hc => ?_⟩
  obtain ⟨h1, k, d, hd, h2⟩ := (colMetaScan_bounds (0, 0) _).2.2.2 c hc
  have hc1 : c.1 ≤ fastLen x := by
    rcases h1 with h0 | ⟨k', u, hu, hcu⟩
    · rw [h0]; exact Nat.zero_le _
    · rcases List.mem_append.mp ((perm_radixSortLSB _ _).mem_iff.mp hu) with ho | hr'
      · obtain ⟨o, ho', heq⟩ := List.mem_map.mp ho
        have hou : o = u := Sum.inl.inj (Prod.mk.inj heq).2
        rw [hcu, ← hou]
        exact (gateOffsets_mem_bounds x ho').1
      · obtain ⟨_, _, heq⟩ := List.mem_map.mp hr'
        exact absurd (Prod.mk.inj heq).2 (by simp)
  have hc2 : c.2 ≤ fastLen x := by
    rcases List.mem_append.mp ((perm_radixSortLSB _ _).mem_iff.mp hd) with ho | hr'
    · obtain ⟨_, _, heq⟩ := List.mem_map.mp ho
      exact absurd (Prod.mk.inj heq).2 (by simp)
    · obtain ⟨d', hd', heq⟩ := List.mem_map.mp hr'
      have hd_eq : d' = d := Sum.inr.inj (Prod.mk.inj heq).2
      rw [← hd_eq] at h2
      exact h2.trans ((List.mem_range.mp hd').le.trans hdom.dIn_le)
  have h1s := Nat.size_le_size hc1
  have h2s := Nat.size_le_size hc2
  exact ⟨hc1, hc2, by enc_len [length_encNat_eq_size, fastWidth]⟩

private def matQColMetaOf (x : SymAndThrInstance) : List (ℕ × ℕ) :=
  let p := evalParamsOf x
  (List.range (p.dIn * p.N₁)).map fun idx =>
    (buildColMeta p.dIn (gateOffsetsFrom p.B 0 0 x.gates)).getD (idx / p.N₁) (0, 0)

private theorem matQColMetaOf_mem (x : SymAndThrInstance) {c : ℕ × ℕ}
    (hc : c ∈ matQColMetaOf x) :
    c.1 ≤ fastLen x ∧ c.2 ≤ fastLen x ∧
      (encProd encNat encNat c).length ≤ 5 * (fastWidth x + 1) := by
  obtain ⟨idx, _, rfl⟩ := List.mem_map.mp hc
  rcases List.getD_mem_or _ (idx / (evalParamsOf x).N₁) (0, 0) with hm | h0
  · exact (colMetaOf_bounds x).2 _ hm
  · rw [h0]
    have : (encProd encNat encNat (0, 0)).length ≤ 5 := by decide
    exact ⟨Nat.zero_le _, Nat.zero_le _, by omega⟩

private theorem matQIdxLen_le (x : SymAndThrInstance) :
    (evalParamsOf x).dIn * (evalParamsOf x).N₁ ≤ fastLen x := by
  rw [Nat.mul_comm]
  exact (fastLen_dom x).N₁_mul_dIn_le

private theorem polyTime_matQIdxLen :
    ComputableInPolyTime (fun p : EvalParams => p.dIn * p.N₁) encEvalParams encNat := by polytime

private theorem box_matQColMetaOf :
    ∃ d,
      ComputableInOWithOutput matQColMetaOf encSymAndThrInstance (encList (encProd encNat encNat))
      (fastBox d) (fastBox d) := by
  obtain ⟨dcm, hcm⟩ := box_colMeta
  obtain ⟨ddq, hdq⟩ := box_evalRangeMap polyTime_matQIdxLen (by polytime : ComputableInPolyTime
    (fun q : EvalParams × ℕ => q.2 / q.1.N₁) (encProd encEvalParams encNat) encNat) matQIdxLen_le
  obtain ⟨dcmFor, hcmFor⟩ := computableInO_listMap_getD_box ((0 : ℕ), (0 : ℕ)) hcm hdq
    fastLen_size_bigO
    ⟨2, fun x => (colMetaOf_bounds x).1.trans (by omega)⟩
    ⟨5, fun x c hc => ((colMetaOf_bounds x).2 c hc).2.2⟩
    ((BigOLe.of_le fun _ => by simp only [List.length_map]; exact le_rfl).trans
      (range_len_bigO matQIdxLen_le))
    ⟨1, encNat_mem_div_range_le (dFn := fun x => (evalParamsOf x).N₁) matQIdxLen_le⟩
  exact ⟨dcmFor, hcmFor.of_enc_eq fun x => congrArg (encList (encProd encNat encNat)) (by
    dsimp only [matQColMetaOf]
    rw [List.map_map]
    rfl)⟩

private def matQBetaVecsOf (x : SymAndThrInstance) : List (List ℕ) :=
  let p := evalParamsOf x
  (List.zipWith (fun cm idx => cm.1 * p.N₂ + idx % p.N₁)
    (matQColMetaOf x) (List.range (p.dIn * p.N₁))).map fun i => (betaVecTableOf x).getD i []

private theorem box_matQBetaVecsOf :
    ∃ d, ComputableInOWithOutput matQBetaVecsOf encSymAndThrInstance (encList (encList encNat))
      (fastBox d) (fastBox d) := by
  obtain ⟨dp, hP⟩ := box_evalParamsOf
  obtain ⟨dcmFor, hcmFor⟩ := box_matQColMetaOf
  obtain ⟨dbv, hbv⟩ := box_betaVecTableOf
  obtain ⟨dr, hr⟩ := box_evalRange polyTime_matQIdxLen matQIdxLen_le
  obtain ⟨dqIdx, hqIdx⟩ := computableInO_zipWithPar_box hP hcmFor hr (by polytime :
      ComputableInPolyTime (fun q : EvalParams × ((ℕ × ℕ) × ℕ) =>
        q.2.1.1 * q.1.N₂ + q.2.2 % q.1.N₁)
      (encProd encEvalParams (encProd (encProd encNat encNat) encNat)) encNat)
    fastLen_size_bigO box_evalParams_sz
    ((BigOLe.of_le fun _ => by simp only [matQColMetaOf, List.length_map]; exact le_rfl).trans
      (range_len_bigO matQIdxLen_le))
    ⟨5, fun x c hc => (matQColMetaOf_mem x hc).2.2⟩
    (range_len_bigO matQIdxLen_le) ⟨1, encNat_mem_range_le matQIdxLen_le⟩
  exact computableInO_listMap_getD_box ([] : List ℕ) hbv hqIdx fastLen_size_bigO
    ⟨3, fun x => (vecTable_bounds x).1.1.trans (by omega)⟩
    ⟨6, fun x v hv => ((vecTable_bounds x).1.2 v hv).2.2⟩
    ((BigOLe.of_le fun _ => by simp only [List.length_zipWith]; exact Nat.min_le_right _ _).trans
      (range_len_bigO matQIdxLen_le))
    ⟨4, fun x q hq => by
      obtain ⟨c, hc, idx, _, rfl⟩ := List.exists_of_mem_zipWith hq
      have hdom := fastLen_dom x
      have h := encNat_mul_add_le_fastWidth x (matQColMetaOf_mem x hc).1 hdom.N₂_le
        ((Nat.mod_lt idx (evalParams_N1_pos x)).le.trans hdom.N₁_le)
      dsimp only [fastWidth]; omega⟩

private theorem box_matQOf :
    ∃ d,
      ComputableInOWithOutput matQOf encSymAndThrInstance (encList encIntBin) (fastBox d)
      (fastBox d) := by
  obtain ⟨dp, hP⟩ := box_evalParamsOf
  obtain ⟨dcmFor, hcmFor⟩ := box_matQColMetaOf
  obtain ⟨dbvFor, hbvFor⟩ := box_matQBetaVecsOf
  obtain ⟨dr, hr⟩ := box_evalRange polyTime_matQIdxLen matQIdxLen_le
  obtain ⟨⟨dci, hci⟩, hci_mem⟩ := box_zipPair hcmFor hr
    ((BigOLe.of_le fun _ => by simp only [matQColMetaOf, List.length_map]; exact le_rfl).trans
      (range_len_bigO matQIdxLen_le))
    ⟨5, fun x c hc => (matQColMetaOf_mem x hc).2.2⟩
    (range_len_bigO matQIdxLen_le) ⟨1, encNat_mem_range_le matQIdxLen_le⟩
  let encQ := encProd encEvalParams
    (encProd (encProd (encProd encNat encNat) encNat) (encList encNat))
  have hchk : ComputableInPolyTime (fun q : EvalParams × (((ℕ × ℕ) × ℕ) × List ℕ) =>
      checkTupleGe q.1.B q.2.1.1.2 q.2.2) encQ encBool :=
    polyTime_checkTupleGe.comp (by polytime : ComputableInPolyTime
      (fun q : EvalParams × (((ℕ × ℕ) × ℕ) × List ℕ) => (q.1.B, q.2.1.1.2, q.2.2))
      encQ (encProd encNat (encProd encNat (encList encNat))))
  have hlt : ComputableInPolyTime (fun q : EvalParams × (((ℕ × ℕ) × ℕ) × List ℕ) =>
      decide (q.2.1.2 % q.1.N₁ < q.1.N₂)) encQ encBool :=
    binary_lt' (by polytime) (by polytime)
  have hQ_poly : ComputableInPolyTime (fun q : EvalParams × (((ℕ × ℕ) × ℕ) × List ℕ) =>
      if q.2.1.2 % q.1.N₁ < q.1.N₂ && checkTupleGe q.1.B q.2.1.1.2 q.2.2 then (1 : ℤ) else 0)
      encQ encIntBin := by polytime
  exact computableInO_zipWithPar_box hP hci hbvFor hQ_poly fastLen_size_bigO box_evalParams_sz
    ((BigOLe.of_le fun _ => by simp only [List.length_zipWith]; exact Nat.min_le_right _ _).trans
      (range_len_bigO matQIdxLen_le))
    hci_mem
    ((BigOLe.of_le fun _ => by
      simp only [matQBetaVecsOf, List.length_map, List.length_zipWith]
      exact Nat.min_le_right _ _).trans (range_len_bigO matQIdxLen_le))
    (mem_map_getD_len_le (encList encNat) [] ⟨6, fun x u hu => ((vecTable_bounds x).1.2 u hu).2.2⟩)

theorem matQOf_bounds (x : SymAndThrInstance) :
    (matQOf x).length = (evalParamsOf x).dIn * (evalParamsOf x).N₁ ∧
    ∀ z ∈ matQOf x, z = 0 ∨ z = 1 := by
  refine ⟨by simp [matQOf, buildQ], fun z hz => ?_⟩
  obtain ⟨⟨⟨_, _⟩, _⟩, _, _, _, rfl⟩ := List.exists_of_mem_zipWith hz
  dsimp only
  split_ifs <;> simp

private theorem rectMatMul_mem_enc_le (x : SymAndThrInstance) {z : ℤ}
    (hz : z ∈ rectMatMul (matMulInputOf x)) :
    z.natAbs.size ≤ 2 * fastWidth x ∧ (encIntBin z).length ≤ 3 * (fastWidth x + 1) := by
  obtain ⟨idx, _, rfl⟩ := List.mem_map.mp hz
  dsimp only [matMulInputOf]
  have hP_m : ∀ u ∈ matPOf x, u.natAbs.size ≤ fastWidth x := fun u hu => by
    have h1 := le_listMax (f := fun z => (encIntBin z).length) hu
    rw [length_encIntBin] at h1
    dsimp only [fastWidth]; omega
  have hQ_m : ∀ v ∈ matQOf x, v.natAbs ≤ 1 := fun v hv => by
    rcases (matQOf_bounds x).2 v hv with rfl | rfl <;> decide
  have hterm : ∀ t ∈ (List.range (evalParamsOf x).dIn).map (fun k =>
      (matPOf x).getD ((idx / (evalParamsOf x).N₁) * (evalParamsOf x).dIn + k) 0 *
      (matQOf x).getD (k * (evalParamsOf x).N₁ + idx % (evalParamsOf x).N₁) 0),
      t.natAbs.size ≤ fastWidth x := by
    intro t ht
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp ht
    have h1 : ((matPOf x).getD
        ((idx / (evalParamsOf x).N₁) * (evalParamsOf x).dIn + k) 0).natAbs.size ≤
        fastWidth x := by
      rcases List.getD_mem_or (matPOf x) _ 0 with hm | h0
      · exact hP_m _ hm
      · rw [h0]; simp
    have h2 : ((matQOf x).getD
        (k * (evalParamsOf x).N₁ + idx % (evalParamsOf x).N₁) 0).natAbs ≤ 1 := by
      rcases List.getD_mem_or (matQOf x) _ 0 with hm | h0
      · exact hQ_m _ hm
      · rw [h0]; decide
    rw [Int.natAbs_mul]
    exact (Nat.size_le_size (Nat.mul_le_mul_left _ h2)).trans (by simpa using h1)
  have hsum := Int.size_natAbs_sum_le hterm
  rw [List.length_map, List.length_range] at hsum
  have hDs := Nat.size_le_size (fastLen_dom x).dIn_le
  have hsz : (((List.range (evalParamsOf x).dIn).map fun k =>
      (matPOf x).getD ((idx / (evalParamsOf x).N₁) * (evalParamsOf x).dIn + k) 0 *
      (matQOf x).getD (k * (evalParamsOf x).N₁ + idx % (evalParamsOf x).N₁) 0).sum).natAbs.size ≤
      2 * fastWidth x := by
    dsimp only [fastWidth] at hsum ⊢; omega
  exact ⟨hsz, by rw [length_encIntBin]; omega⟩

private abbrev fastRMBox (d c_rm : ℕ) (x : SymAndThrInstance) : ℕ :=
  fastBox d x + rectMatMulTime c_rm (matMulInputOf x)

private theorem box_listZipWith_rm {α β γ : Type}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {encC : γ ↪ List Bool}
    {d1 d2 c_rm : ℕ} {L1 : SymAndThrInstance → List α} {L2 : SymAndThrInstance → List β}
    {f : α × β → γ}
    (h1 : ComputableInOWithOutput L1 encSymAndThrInstance (encList encA)
      (fastRMBox d1 c_rm) (fastRMBox d1 c_rm))
    (h2 : ComputableInOWithOutput L2 encSymAndThrInstance (encList encB) (fastBox d2) (fastBox d2))
    (hf : ComputableInPolyTime f (encProd encA encB) encC)
    (h1_len : (fun x => (L1 x).length) ≼ fastLen)
    (h1_mem : ∃ c, ∀ x, ∀ a ∈ L1 x, (encA a).length ≤ c * (fastWidth x + 1))
    (h2_len : (fun x => (L2 x).length) ≼ fastLen)
    (h2_mem : ∃ c, ∀ x, ∀ b ∈ L2 x, (encB b).length ≤ c * (fastWidth x + 1)) :
    ∃ d, ComputableInOWithOutput (fun x => List.zipWith (Function.curry f) (L1 x) (L2 x))
      encSymAndThrInstance (encList encC) (fastRMBox d c_rm) (fastRMBox d c_rm) := by
  let E (x : SymAndThrInstance) := (encSymAndThrInstance x).length +
    rectMatMulTime c_rm (matMulInputOf x)
  have heq (d : ℕ) (x : SymAndThrInstance) :
      fastRMBox d c_rm x = linearPolyBox (E x) (fastLen x) (fastWidth x) d := by
    dsimp only [fastRMBox, fastBox, linearPolyBox, E]
    omega
  have h1' := h1.weaken (BigOLe.of_le fun x => (heq d1 x).le)
    (BigOLe.of_le fun x => (heq d1 x).le)
  have h2le : fastBox d2 ≼ fun x => linearPolyBox (E x) (fastLen x) (fastWidth x) d2 :=
    BigOLe.of_le fun x => by rw [← heq d2 x]; exact Nat.le_add_right _ _
  have h2' := h2.weaken h2le h2le
  obtain ⟨d, hd⟩ := computableInO_listZipWith_box h1' h2' hf fastLen_size_bigO
    h1_len h1_mem h2_len h2_mem
  exact ⟨d, hd.weaken (BigOLe.of_le fun x => (heq d x).symm.le)
    (BigOLe.of_le fun x => (heq d x).symm.le)⟩

private theorem computableInO_rectMatMulOf :
    ∃ d c_rm, ComputableInOWithOutput (fun x => rectMatMul (matMulInputOf x))
      encSymAndThrInstance (encList encIntBin) (fastRMBox d c_rm) (fastRMBox d c_rm) := by
  obtain ⟨dp, hP⟩ := box_evalParamsOf
  obtain ⟨dP, hmatP⟩ := box_matPOf
  obtain ⟨dQ, hmatQ⟩ := box_matQOf
  obtain ⟨c_rm, hrm⟩ := computableInO_rectMatMul
  let D := max (max dp dP) dQ
  have hbd : (fun x => fastBox dp x + (fastBox dp x + (fastBox dP x + fastBox dQ x))) ≼
      fastBox D :=
    ⟨4, fun x => by
      dsimp only
      have h1 : fastBox dp x ≤ fastBox D x := linearPolyBox_mono le_rfl le_rfl le_rfl (by omega)
      have h2 : fastBox dP x ≤ fastBox D x := linearPolyBox_mono le_rfl le_rfl le_rfl (by omega)
      have h3 : fastBox dQ x ≤ fastBox D x := linearPolyBox_mono le_rfl le_rfl le_rfl (by omega)
      omega⟩
  exact ⟨D, c_rm, hrm.comp
    ((encRectMatMulInput_mk_inO (encEvalParams_N₁_inO.comp_linear hP)
      (encEvalParams_dIn_inO.comp_linear hP) hmatP hmatQ).weaken hbd hbd)⟩

private theorem box_streamFilterMap_rm {σ α β : Type}
    {encS : σ ↪ List Bool} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {dP dL c_rm : ℕ} {pFn : SymAndThrInstance → σ} {LFn : SymAndThrInstance → List α}
    {pred : σ × α → Bool} {f : α → β}
    (hP : ComputableInOWithOutput pFn encSymAndThrInstance encS (fastBox dP) (fastBox dP))
    (hL : ComputableInOWithOutput LFn encSymAndThrInstance (encList encA)
      (fastRMBox dL c_rm) (fastRMBox dL c_rm))
    (hpred : ComputableInPolyTime pred (encProd encS encA) encBool)
    (hf : ComputableInPolyTime f encA encB)
    (hP_sz : (fun x => (encS (pFn x)).length) ≼ fastWidth)
    (hL_len : (fun x => (LFn x).length) ≼ fastLen)
    (hL_mem : ∃ c, ∀ x, ∀ a ∈ LFn x, (encA a).length ≤ c * (fastWidth x + 1)) :
    ∃ d, ComputableInOWithOutput (fun x => ((LFn x).filter fun a => pred (pFn x, a)).map f)
      encSymAndThrInstance (encList encB) (fastRMBox d c_rm) (fastRMBox d c_rm) := by
  obtain ⟨cL, hcL⟩ := hL_mem
  obtain ⟨dflt, hflt_raw⟩ := ComputableInOWithOutput.streamFilterWith (p := pred) hpred
  obtain ⟨dmap, hmap_raw⟩ := ComputableInOWithOutput.streamMap (f := f) hf
  let D := max (max (max dP dL) (max dflt dmap)) 1
  have hD1 : 1 ≤ D := le_max_right _ _
  have hflt_len : (fun x => ((LFn x).filter fun a => pred (pFn x, a)).length) ≼ fastLen :=
    (BigOLe.of_le fun _ => List.length_filter_le _ _).trans hL_len
  have hflt_mem : ∀ x, ∀ a ∈ (LFn x).filter (fun a => pred (pFn x, a)),
      (encA a).length ≤ cL * (fastWidth x + 1) :=
    fun x a ha => hcL x a (List.mem_filter.mp ha).1
  have htoRM {u : SymAndThrInstance → ℕ} (hu : u ≼ fastBox D) : u ≼ fastRMBox D c_rm :=
    hu.trans (BigOLe.of_le fun _ => Nat.le_add_right _ _)
  have hP_up : fastBox dP ≼ fastRMBox D c_rm :=
    htoRM (BigOLe.of_le fun _ => linearPolyBox_mono le_rfl le_rfl le_rfl (by omega : dP ≤ D))
  have hL_up : fastRMBox dL c_rm ≼ fastRMBox D c_rm :=
    BigOLe.of_le fun _ => Nat.add_le_add_right
      (linearPolyBox_mono le_rfl le_rfl le_rfl (by omega : dL ≤ D)) _
  have hWflt := (hP_sz.add (BigOLe.listMax_of_mem_le hcL)).add (BigOLe.const 1 fastWidth)
  have hft := htoRM ((BigOLe.encList_linearPolyBox encA hL_len ⟨cL, hcL⟩ hD1).add
    (BigOLe.mul_pow_linearPolyBox (hL_len.add (BigOLe.const 1 fastLen)) hWflt
      (by omega : dflt ≤ D)))
  have hfs := htoRM ((BigOLe.encList_linearPolyBox encA hL_len ⟨cL, hcL⟩ hD1).add
    (BigOLe.pow_linearPolyBox hWflt (by omega : dflt ≤ D)))
  have hmc := htoRM ((BigOLe.encList_linearPolyBox encA hflt_len ⟨cL, hflt_mem⟩ hD1).add
    (BigOLe.mul_pow_linearPolyBox (hflt_len.add (BigOLe.const 1 fastLen))
      ((BigOLe.listMax_of_mem_le hflt_mem).add (BigOLe.const 1 fastWidth))
      (by omega : dmap ≤ D)))
  exact ⟨D, (hmap_raw.comp (hflt_raw.comp (hP.prod hL))).weaken
    (((hP_up.add hL_up).add hft).add hmc) (((hP_up.add hL_up).add hfs).add hmc)⟩

private theorem computableInO_bulkCountsOf :
    ∃ d c_rm, ComputableInOWithOutput bulkCountsOf encSymAndThrInstance (encList encNat)
      (fastRMBox d c_rm) (fastRMBox d c_rm) := by
  obtain ⟨dp, hP⟩ := box_evalParamsOf
  obtain ⟨d_rm, c_rm, hrm⟩ := computableInO_rectMatMulOf
  have hN12_bd (x : SymAndThrInstance) :
      (evalParamsOf x).N₁ * (evalParamsOf x).N₁ ≤ fastLen x :=
    (fastLen_dom x).N₁_mul_N₁_le
  obtain ⟨drN12, hrN12⟩ := box_evalRange (by polytime : ComputableInPolyTime
    (fun p : EvalParams => p.N₁ * p.N₁) encEvalParams encNat) hN12_bd
  obtain ⟨dz, hzip⟩ := box_listZipWith_rm hrm hrN12 (id' (encIn := encProd encIntBin encNat))
    ⟨1, fun x => by
      dsimp only
      rw [length_rectMatMul]
      have := hN12_bd x
      dsimp only [matMulInputOf]; omega⟩
    ⟨3, fun x _ hz => (rectMatMul_mem_enc_le x hz).2⟩
    (range_len_bigO hN12_bd) ⟨1, encNat_mem_range_le hN12_bd⟩
  have hpred : ComputableInPolyTime (fun q : EvalParams × (ℤ × ℕ) =>
      decide (q.2.2 % q.1.N₁ < q.1.N₂))
      (encProd encEvalParams (encProd encIntBin encNat)) encBool :=
    binary_lt' (by polytime) (by polytime)
  obtain ⟨df, hfin⟩ := box_streamFilterMap_rm hP hzip hpred
    (by polytime : ComputableInPolyTime (fun q : ℤ × ℕ => q.1.toNat)
      (encProd encIntBin encNat) encNat)
    box_evalParams_sz
    ((BigOLe.of_le fun _ => by simp only [List.length_zipWith]; exact Nat.min_le_right _ _).trans
      (range_len_bigO hN12_bd))
    (mem_zipWith_mk_len_le encIntBin encNat ⟨3, fun x _ hz => (rectMatMul_mem_enc_le x hz).2⟩
      ⟨1, encNat_mem_range_le hN12_bd⟩)
  exact ⟨df, c_rm, hfin.of_enc_eq fun _ => congrArg (encList encNat) rfl⟩

private theorem bndCandsOf_length (x : SymAndThrInstance) :
    (bndCandsOf x).length =
      (evalParamsOf x).lTot * (evalParamsOf x).N₂ * (evalParamsOf x).bucketSz :=
  (buildBndCands_getElem x (evalParamsOf x) (ltfMetaFrom 0 x.gates) (sortedABktOf x)
    (betaTableOf x) (bktVecTableOf x) (betaVecTableOf x)).1

private theorem bndHitsOf_length_le (x : SymAndThrInstance) :
    (bndHitsOf x).length ≤ fastLen x := by
  have hfl : ∀ l : List BndCand, (l.flatMap (evalBndCand (evalParamsOf x))).length ≤ l.length := by
    intro l; induction l with
    | nil => simp
    | cons c t ih =>
      rw [List.flatMap_cons, List.length_append, List.length_cons]
      have h1 : (evalBndCand (evalParamsOf x) c).length ≤ 1 := by
        dsimp only [evalBndCand]; split_ifs <;> simp
      omega
  exact (hfl (bndCandsOf x)).trans
    (by rw [bndCandsOf_length]; exact (fastLen_dom x).lTot_mul_N₂_mul_bucketSz_le)

private theorem bndIdxLen_le (x : SymAndThrInstance) :
    (evalParamsOf x).lTot * (evalParamsOf x).N₂ * (evalParamsOf x).bucketSz ≤ fastLen x :=
  (fastLen_dom x).lTot_mul_N₂_mul_bucketSz_le

private theorem polyTime_bndIdxLen :
    ComputableInPolyTime (fun p : EvalParams => p.lTot * p.N₂ * p.bucketSz) encEvalParams encNat :=
  by polytime

private def bndLtfEntriesOf (x : SymAndThrInstance) : List LtfEntry :=
  let p := evalParamsOf x
  ((List.range (p.lTot * p.N₂ * p.bucketSz)).map fun idx => (idx / p.bucketSz) / p.N₂).map
    fun t => (ltfMetaFrom 0 x.gates).getD t defaultLtfEntry

private theorem bndLtfEntriesOf_mem (x : SymAndThrInstance) {e : LtfEntry}
    (he : e ∈ bndLtfEntriesOf x) :
    e.j ≤ fastLen x ∧ (encLtfEntry e).length ≤ 6 * (fastWidth x + 1) := by
  obtain ⟨t, _, rfl⟩ := List.mem_map.mp he
  have hb := ltfEntry_bounds x (List.getD_mem_or _ t defaultLtfEntry)
  exact ⟨hb.1, hb.2.2.2⟩

private theorem box_bndLtfEntriesOf :
    ∃ d, ComputableInOWithOutput bndLtfEntriesOf encSymAndThrInstance (encList encLtfEntry)
      (fastBox d) (fastBox d) :=
  box_ltfEntriesByIndex polyTime_bndIdxLen (by polytime : ComputableInPolyTime
      (fun q : EvalParams × ℕ => (q.2 / q.1.bucketSz) / q.1.N₂)
      (encProd encEvalParams encNat) encNat)
    bndIdxLen_le
    (fun x _idx hi => (Nat.div_le_self _ _).trans ((Nat.div_le_self _ _).trans
      (hi.le.trans (bndIdxLen_le x))))

private def bndPosInfoOf (x : SymAndThrInstance) : List (Bool × ℕ) :=
  let p := evalParamsOf x
  let idxs := List.range (p.lTot * p.N₂ * p.bucketSz)
  let βList := (idxs.map fun idx => idx / p.bucketSz).map fun tb => (betaTableOf x).getD tb 0
  List.zipWith (fun idx β =>
      let t := (idx / p.bucketSz) / p.N₂
      let off := idx % p.bucketSz
      let pos := (β - 1) * p.bucketSz + off
      (decide (0 < β ∧ pos < p.N₁), t * p.N₁ + pos)) idxs βList

private theorem bndPosInfoOf_mem (x : SymAndThrInstance) {pi : Bool × ℕ}
    (hpi : pi ∈ bndPosInfoOf x) :
    (encNat pi.2).length ≤ 6 * (fastWidth x + 1) ∧
    (encProd encBool encNat pi).length ≤ 12 * (fastWidth x + 1) := by
  obtain ⟨idx, hi, β, hβ, rfl⟩ := List.exists_of_mem_zipWith hpi
  have hdom := fastLen_dom x
  have hβs : β.size ≤ fastWidth x + 1 := by
    obtain ⟨tb, _, rfl⟩ := List.mem_map.mp hβ
    rcases List.getD_mem_or (betaTableOf x) tb 0 with hm | h0
    · have h1 := le_listMax (f := fun u => (encNat u).length) hm
      rw [length_encNat_eq_size] at h1
      dsimp only [fastWidth]; omega
    · rw [h0]; simp
  have hts := Nat.size_le_size ((Nat.div_le_self (idx / (evalParamsOf x).bucketSz)
    (evalParamsOf x).N₂).trans ((Nat.div_le_self idx (evalParamsOf x).bucketSz).trans
    ((List.mem_range.mp hi).le.trans (bndIdxLen_le x))))
  have hoffs := Nat.size_le_size ((Nat.mod_le idx (evalParamsOf x).bucketSz).trans
    ((List.mem_range.mp hi).le.trans (bndIdxLen_le x)))
  have hN1s := Nat.size_le_size hdom.N₁_le
  have hbks := Nat.size_le_size hdom.bucketSz_le
  have h2 : (encNat (((idx / (evalParamsOf x).bucketSz) / (evalParamsOf x).N₂) *
      (evalParamsOf x).N₁ + ((β - 1) * (evalParamsOf x).bucketSz +
      idx % (evalParamsOf x).bucketSz))).length ≤ 6 * (fastWidth x + 1) := by
    rw [length_encNat_eq_size]
    have := Nat.size_add_le_max (((idx / (evalParamsOf x).bucketSz) / (evalParamsOf x).N₂) *
      (evalParamsOf x).N₁) ((β - 1) * (evalParamsOf x).bucketSz + idx % (evalParamsOf x).bucketSz)
    have := Nat.size_mul_le ((idx / (evalParamsOf x).bucketSz) / (evalParamsOf x).N₂)
      (evalParamsOf x).N₁
    have := Nat.size_add_le_max ((β - 1) * (evalParamsOf x).bucketSz)
      (idx % (evalParamsOf x).bucketSz)
    have := Nat.size_mul_le (β - 1) (evalParamsOf x).bucketSz
    have := Nat.size_le_size (Nat.sub_le β 1)
    dsimp only [fastWidth] at hβs ⊢; omega
  have hbv := encBool_length_le_two (decide (0 < β ∧ (β - 1) * (evalParamsOf x).bucketSz +
    idx % (evalParamsOf x).bucketSz < (evalParamsOf x).N₁))
  exact ⟨h2, by rw [length_encProd]; dsimp only; omega⟩

private theorem box_bndPosInfoOf :
    ∃ d,
      ComputableInOWithOutput bndPosInfoOf encSymAndThrInstance (encList (encProd encBool encNat))
      (fastBox d) (fastBox d) := by
  obtain ⟨dp, hP⟩ := box_evalParamsOf
  obtain ⟨dbt, hbt⟩ := box_betaTableOf
  obtain ⟨dr, hr⟩ := box_evalRange polyTime_bndIdxLen bndIdxLen_le
  obtain ⟨dtbL, htbL⟩ := box_evalRangeMap polyTime_bndIdxLen (by polytime : ComputableInPolyTime
    (fun q : EvalParams × ℕ => q.2 / q.1.bucketSz) (encProd encEvalParams encNat) encNat)
    bndIdxLen_le
  have hbt_mem : ∃ c, ∀ x, ∀ β ∈ betaTableOf x, (encNat β).length ≤ c * (fastWidth x + 1) :=
    ⟨1, fun x β hβ => (le_listMax (f := fun β => (encNat β).length) hβ).trans
      (by dsimp only [fastWidth]; omega)⟩
  obtain ⟨dβL, hβL⟩ := computableInO_listMap_getD_box (0 : ℕ) hbt htbL fastLen_size_bigO
    ⟨1, fun x => by dsimp only [fastLen]; omega⟩ hbt_mem
    ((BigOLe.of_le fun _ => by simp only [List.length_map]; exact le_rfl).trans
      (range_len_bigO bndIdxLen_le))
    ⟨1, encNat_mem_div_range_le (dFn := fun x => (evalParamsOf x).bucketSz) bndIdxLen_le⟩
  let encQ := encProd encEvalParams (encProd encNat encNat)
  have hlt1 : ComputableInPolyTime (fun q : EvalParams × (ℕ × ℕ) => decide (0 < q.2.2))
      encQ encBool :=
    binary_lt' (const 0) (by polytime : ComputableInPolyTime
      (fun q : EvalParams × (ℕ × ℕ) => q.2.2) encQ encNat)
  have hlt2 : ComputableInPolyTime (fun q : EvalParams × (ℕ × ℕ) =>
      decide ((q.2.2 - 1) * q.1.bucketSz + q.2.1 % q.1.bucketSz < q.1.N₁)) encQ encBool :=
    binary_lt' (by polytime : ComputableInPolyTime (fun q : EvalParams × (ℕ × ℕ) =>
        (q.2.2 - 1) * q.1.bucketSz + q.2.1 % q.1.bucketSz) encQ encNat)
      (by polytime : ComputableInPolyTime (fun q : EvalParams × (ℕ × ℕ) => q.1.N₁) encQ encNat)
  have hact : ComputableInPolyTime (fun q : EvalParams × (ℕ × ℕ) =>
      decide (0 < q.2.2 ∧ (q.2.2 - 1) * q.1.bucketSz + q.2.1 % q.1.bucketSz < q.1.N₁))
      encQ encBool :=
    (bool_and' hlt1 hlt2).of_enc_eq fun _ => congrArg encBool (by simp)
  have hpos_poly : ComputableInPolyTime (fun q : EvalParams × (ℕ × ℕ) =>
      (decide (0 < q.2.2 ∧ (q.2.2 - 1) * q.1.bucketSz + q.2.1 % q.1.bucketSz < q.1.N₁),
        ((q.2.1 / q.1.bucketSz) / q.1.N₂) * q.1.N₁ +
          ((q.2.2 - 1) * q.1.bucketSz + q.2.1 % q.1.bucketSz)))
      encQ (encProd encBool encNat) := by polytime
  exact computableInO_zipWithPar_box hP hr hβL hpos_poly fastLen_size_bigO box_evalParams_sz
    (range_len_bigO bndIdxLen_le) ⟨1, encNat_mem_range_le bndIdxLen_le⟩
    ((BigOLe.of_le fun _ => by simp only [List.length_map]; exact le_rfl).trans
      (range_len_bigO bndIdxLen_le))
    (mem_map_getD_len_le encNat 0 hbt_mem)

private def bndAOf (x : SymAndThrInstance) : List ℕ :=
  ((bndPosInfoOf x).map Prod.snd).map fun i => ((sortedABktOf x).map fun q => q.1.a).getD i 0

private theorem bndAOf_mem (x : SymAndThrInstance) {a : ℕ} (ha : a ∈ bndAOf x) :
    a ≤ fastLen x ∧ (encNat a).length ≤ 1 * (fastWidth x + 1) := by
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
  rcases List.getD_mem_or _ i 0 with hm | h0
  · obtain ⟨q, hq, hqa⟩ := List.mem_map.mp hm
    rw [← hqa]
    have ha_le := ((sortedAOf_bounds x).2 q.1 ((sortedABktOf_bounds x).2 q hq).1).2.2.2.1
    exact ⟨ha_le, by
      rw [length_encNat_eq_size]
      have := Nat.size_le_size ha_le
      dsimp only [fastWidth]; omega⟩
  · rw [h0]
    exact ⟨Nat.zero_le _, by simp [encNat_apply]⟩

private theorem box_bndAOf :
    ∃ d,
      ComputableInOWithOutput bndAOf encSymAndThrInstance (encList encNat) (fastBox d)
      (fastBox d) := by
  obtain ⟨dsb, hsb⟩ := box_sortedABktOf
  obtain ⟨dpi, hpi⟩ := box_bndPosInfoOf
  obtain ⟨dpi2, hpi2⟩ := computableInO_streamMap_box hpi (snd encBool encNat)
    ((BigOLe.of_le fun _ => by
      simp only [bndPosInfoOf, List.length_zipWith]
      exact Nat.min_le_left _ _).trans (range_len_bigO bndIdxLen_le))
    ⟨12, fun x pi h => (bndPosInfoOf_mem x h).2⟩
  obtain ⟨dsb_a, hsb_a⟩ := computableInO_streamMap_box hsb
    (by polytime : ComputableInPolyTime (fun q : AItem × ℕ => q.1.a)
      (encProd encAItem encNat) encNat)
    ⟨1, fun x => by
      dsimp only
      rw [(sortedABktOf_bounds x).1]
      have := (fastLen_dom x).lTot_mul_N₁_le
      omega⟩
    ⟨36, fun x q hq => ((sortedABktOf_bounds x).2 q hq).2.2⟩
  exact computableInO_listMap_getD_box (0 : ℕ) hsb_a hpi2 fastLen_size_bigO
    ⟨1, fun x => by
      dsimp only
      rw [List.length_map, (sortedABktOf_bounds x).1]
      have := (fastLen_dom x).lTot_mul_N₁_le
      omega⟩
    ⟨1, fun x a ha => by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ha
      rw [length_encNat_eq_size]
      have := Nat.size_le_size
        ((sortedAOf_bounds x).2 q.1 ((sortedABktOf_bounds x).2 q hq).1).2.2.2.1
      dsimp only [fastWidth]; omega⟩
    ((BigOLe.of_le fun _ => by
      simp only [List.length_map, bndPosInfoOf, List.length_zipWith]
      exact Nat.min_le_left _ _).trans (range_len_bigO bndIdxLen_le))
    ⟨6, fun x i hi => by
      obtain ⟨pi, hpi_m, rfl⟩ := List.mem_map.mp hi
      exact (bndPosInfoOf_mem x hpi_m).1⟩

private def bndCandPart1Of (x : SymAndThrInstance) :
    List ((Bool × ℕ) × (LtfEntry × ℕ)) :=
  let p := evalParamsOf x
  let idxs := List.range (p.lTot * p.N₂ * p.bucketSz)
  List.zipWith Prod.mk
    (List.zipWith (fun pi idx => (pi.1, (idx / p.bucketSz) % p.N₂)) (bndPosInfoOf x) idxs)
    (List.zipWith Prod.mk (bndLtfEntriesOf x) (bndAOf x))

private theorem bndCandPart1Of_bounds (x : SymAndThrInstance) :
    (bndCandPart1Of x).length ≤ fastLen x ∧
    ∀ q ∈ bndCandPart1Of x,
      (encProd (encProd encBool encNat) (encProd encLtfEntry encNat) q).length ≤
        26 * (fastWidth x + 1) := by
  refine ⟨by
      simp only [bndCandPart1Of, List.length_zipWith, List.length_range]
      exact ((Nat.min_le_left _ _).trans (Nat.min_le_right _ _)).trans (bndIdxLen_le x),
    fun q hq => ?_⟩
  obtain ⟨p1a, hp1a_m, p1b, hp1b_m, rfl⟩ := List.exists_of_mem_zipWith hq
  obtain ⟨pi, _, idx, _, rfl⟩ := List.exists_of_mem_zipWith hp1a_m
  obtain ⟨e, he, a, ha, rfl⟩ := List.exists_of_mem_zipWith hp1b_m
  have h1 := encBool_length_le_two pi.1
  have h2 : (encNat ((idx / (evalParamsOf x).bucketSz) % (evalParamsOf x).N₂)).length ≤
      fastWidth x := by
    rw [length_encNat_eq_size]
    have := Nat.size_le_size
      ((Nat.mod_lt (idx / (evalParamsOf x).bucketSz) (evalParams_N2_pos x)).le.trans
        (fastLen_dom x).N₂_le)
    dsimp only [fastWidth]; omega
  have h3 := (bndLtfEntriesOf_mem x he).2
  have h4 := (bndAOf_mem x ha).2
  enc_len

private theorem box_bndCandPart1Of :
    ∃ d, ComputableInOWithOutput bndCandPart1Of encSymAndThrInstance
      (encList (encProd (encProd encBool encNat) (encProd encLtfEntry encNat)))
      (fastBox d) (fastBox d) := by
  obtain ⟨dp, hP⟩ := box_evalParamsOf
  obtain ⟨dr, hr⟩ := box_evalRange polyTime_bndIdxLen bndIdxLen_le
  obtain ⟨dpi, hpi⟩ := box_bndPosInfoOf
  obtain ⟨deL, heL⟩ := box_bndLtfEntriesOf
  obtain ⟨daL, haL⟩ := box_bndAOf
  have hr_len := range_len_bigO bndIdxLen_le
  obtain ⟨dp1a, hp1a⟩ := computableInO_zipWithPar_box hP hpi hr (by polytime :
      ComputableInPolyTime (fun q : EvalParams × ((Bool × ℕ) × ℕ) =>
        (q.2.1.1, (q.2.2 / q.1.bucketSz) % q.1.N₂))
      (encProd encEvalParams (encProd (encProd encBool encNat) encNat)) (encProd encBool encNat))
    fastLen_size_bigO box_evalParams_sz
    ((BigOLe.of_le fun _ => by
      simp only [bndPosInfoOf, List.length_zipWith]
      exact Nat.min_le_left _ _).trans hr_len)
    ⟨12, fun x pi h => (bndPosInfoOf_mem x h).2⟩ hr_len ⟨1, encNat_mem_range_le bndIdxLen_le⟩
  obtain ⟨⟨dp1b, hp1b⟩, hp1b_mem⟩ := box_zipPair heL haL
    ((BigOLe.of_le fun _ => by simp only [bndLtfEntriesOf, List.length_map]; exact le_rfl).trans
      hr_len)
    ⟨6, fun x e he => (bndLtfEntriesOf_mem x he).2⟩
    ((BigOLe.of_le fun _ => by
      simp only [bndAOf, List.length_map, bndPosInfoOf, List.length_zipWith]
      exact Nat.min_le_left _ _).trans hr_len)
    ⟨1, fun x a ha => (bndAOf_mem x ha).2⟩
  exact (box_zipPair hp1a hp1b
    ((BigOLe.of_le fun _ => by simp only [List.length_zipWith]; exact Nat.min_le_right _ _).trans
      hr_len)
    ⟨6, fun x q hq => by
      obtain ⟨pi, _, idx, _, rfl⟩ := List.exists_of_mem_zipWith hq
      have h1 := encBool_length_le_two pi.1
      have h2 : (encNat ((idx / (evalParamsOf x).bucketSz) % (evalParamsOf x).N₂)).length ≤
          fastWidth x := by
        rw [length_encNat_eq_size]
        have := Nat.size_le_size
          ((Nat.mod_lt (idx / (evalParamsOf x).bucketSz) (evalParams_N2_pos x)).le.trans
            (fastLen_dom x).N₂_le)
        dsimp only [fastWidth]; omega
      enc_len⟩
    ((BigOLe.of_le fun _ => by
      simp only [List.length_zipWith, bndLtfEntriesOf, List.length_map]
      exact Nat.min_le_left _ _).trans hr_len)
    hp1b_mem).1

private theorem box_bndVecLookup {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {dT d1 d2 : ℕ} {tabFn : SymAndThrInstance → List (List ℕ)}
    {L1 : SymAndThrInstance → List α} {L2 : SymAndThrInstance → List β}
    {f : EvalParams × (α × β) → ℕ}
    (htab : ComputableInOWithOutput tabFn encSymAndThrInstance (encList (encList encNat))
      (fastBox dT) (fastBox dT))
    (h1 : ComputableInOWithOutput L1 encSymAndThrInstance (encList encA) (fastBox d1) (fastBox d1))
    (h2 : ComputableInOWithOutput L2 encSymAndThrInstance (encList encB) (fastBox d2) (fastBox d2))
    (hf : ComputableInPolyTime f (encProd encEvalParams (encProd encA encB)) encNat)
    (htab_len : (fun x => (tabFn x).length) ≼ fastLen)
    (htab_mem : ∃ c, ∀ x, ∀ v ∈ tabFn x, (encList encNat v).length ≤ c * (fastWidth x + 1))
    (h1_len : (fun x => (L1 x).length) ≼ fastLen)
    (h1_mem : ∃ c, ∀ x, ∀ a ∈ L1 x, (encA a).length ≤ c * (fastWidth x + 1))
    (h2_len : (fun x => (L2 x).length) ≼ fastLen)
    (h2_mem : ∃ c, ∀ x, ∀ b ∈ L2 x, (encB b).length ≤ c * (fastWidth x + 1))
    (hf_mem : ∀ x, ∀ a ∈ L1 x, ∀ b ∈ L2 x, (encNat (f (evalParamsOf x, (a, b)))).length ≤
      4 * (fastWidth x + 1)) :
    ∃ d, ComputableInOWithOutput
      (fun x => (List.zipWith (fun a b => f (evalParamsOf x, (a, b))) (L1 x) (L2 x)).map
        fun i => (tabFn x).getD i [])
      encSymAndThrInstance (encList (encList encNat)) (fastBox d) (fastBox d) := by
  obtain ⟨dp, hP⟩ := box_evalParamsOf
  obtain ⟨dq, hq⟩ := computableInO_zipWithPar_box hP h1 h2 hf fastLen_size_bigO box_evalParams_sz
    h1_len h1_mem h2_len h2_mem
  exact computableInO_listMap_getD_box ([] : List ℕ) htab hq fastLen_size_bigO htab_len htab_mem
    ((BigOLe.of_le fun _ => by simp only [List.length_zipWith]; exact Nat.min_le_right _ _).trans
      h2_len)
    ⟨4, fun x i hi => by
      obtain ⟨a, ha, b, hb, rfl⟩ := List.exists_of_mem_zipWith hi
      exact hf_mem x a ha b hb⟩

private def bndBktForOf (x : SymAndThrInstance) : List (List ℕ) :=
  let p := evalParamsOf x
  (List.zipWith (fun a e => a * p.M + e.j) (bndAOf x) (bndLtfEntriesOf x)).map
    fun i => (bktVecTableOf x).getD i []

private theorem box_bndBktForOf :
    ∃ d, ComputableInOWithOutput bndBktForOf encSymAndThrInstance (encList (encList encNat))
      (fastBox d) (fastBox d) := by
  obtain ⟨dbkt, hbkt⟩ := box_bktVecTableOf
  obtain ⟨deL, heL⟩ := box_bndLtfEntriesOf
  obtain ⟨daL, haL⟩ := box_bndAOf
  have hr_len := range_len_bigO bndIdxLen_le
  have hj_bkt : ComputableInPolyTime (fun q : EvalParams × (ℕ × LtfEntry) => q.2.2.j)
      (encProd encEvalParams (encProd encNat encLtfEntry)) encNat :=
    encLtfEntry_j_polyTime ((snd encNat encLtfEntry).comp (snd _ _))
  exact box_bndVecLookup hbkt haL heL (by polytime :
      ComputableInPolyTime (fun q : EvalParams × (ℕ × LtfEntry) => q.2.1 * q.1.M + q.2.2.j)
      (encProd encEvalParams (encProd encNat encLtfEntry)) encNat)
    ⟨3, fun x => (vecTable_bounds x).2.1.trans (by omega)⟩
    ⟨6, fun x v hv => ((vecTable_bounds x).2.2 v hv).2.2⟩
    ((BigOLe.of_le fun _ => by
      simp only [bndAOf, List.length_map, bndPosInfoOf, List.length_zipWith]
      exact Nat.min_le_left _ _).trans hr_len)
    ⟨1, fun x a ha => (bndAOf_mem x ha).2⟩
    ((BigOLe.of_le fun _ => by simp only [bndLtfEntriesOf, List.length_map]; exact le_rfl).trans
      hr_len)
    ⟨6, fun x e he => (bndLtfEntriesOf_mem x he).2⟩
    fun x a ha e he => by
      have h := encNat_mul_add_le_fastWidth x (bndAOf_mem x ha).1
        (fastLen_dom x).M_le (bndLtfEntriesOf_mem x he).1
      dsimp only [fastWidth]; omega

private def bndBktBetaForOf (x : SymAndThrInstance) : List (List ℕ × List ℕ) :=
  let p := evalParamsOf x
  let idxs := List.range (p.lTot * p.N₂ * p.bucketSz)
  let betaFor := (List.zipWith (fun e idx => e.j * p.N₂ + (idx / p.bucketSz) % p.N₂)
    (bndLtfEntriesOf x) idxs).map fun i => (betaVecTableOf x).getD i []
  List.zipWith Prod.mk (bndBktForOf x) betaFor

private theorem box_bndBktBetaForOf :
    ∃ d, ComputableInOWithOutput bndBktBetaForOf encSymAndThrInstance
      (encList (encProd (encList encNat) (encList encNat))) (fastBox d) (fastBox d) := by
  obtain ⟨dbet, hbet⟩ := box_betaVecTableOf
  obtain ⟨dr, hr⟩ := box_evalRange polyTime_bndIdxLen bndIdxLen_le
  obtain ⟨deL, heL⟩ := box_bndLtfEntriesOf
  obtain ⟨dbktFor, hbktFor⟩ := box_bndBktForOf
  have hr_len := range_len_bigO bndIdxLen_le
  have heL_len : (fun x => (bndLtfEntriesOf x).length) ≼ fastLen :=
    (BigOLe.of_le fun _ => by simp only [bndLtfEntriesOf, List.length_map]; exact le_rfl).trans
      hr_len
  have hj_bet : ComputableInPolyTime (fun q : EvalParams × (LtfEntry × ℕ) => q.2.1.j)
      (encProd encEvalParams (encProd encLtfEntry encNat)) encNat :=
    encLtfEntry_j_polyTime ((fst encLtfEntry encNat).comp (snd _ _))
  obtain ⟨dbetFor, hbetFor⟩ := box_bndVecLookup hbet heL hr (by polytime :
      ComputableInPolyTime (fun q : EvalParams × (LtfEntry × ℕ) =>
        q.2.1.j * q.1.N₂ + (q.2.2 / q.1.bucketSz) % q.1.N₂)
      (encProd encEvalParams (encProd encLtfEntry encNat)) encNat)
    ⟨3, fun x => (vecTable_bounds x).1.1.trans (by omega)⟩
    ⟨6, fun x v hv => ((vecTable_bounds x).1.2 v hv).2.2⟩
    heL_len ⟨6, fun x e he => (bndLtfEntriesOf_mem x he).2⟩
    hr_len ⟨1, encNat_mem_range_le bndIdxLen_le⟩
    fun x e he idx _ => by
      have hdom := fastLen_dom x
      have h := encNat_mul_add_le_fastWidth x (bndLtfEntriesOf_mem x he).1 hdom.N₂_le
        ((Nat.mod_lt (idx / (evalParamsOf x).bucketSz) (evalParams_N2_pos x)).le.trans
          hdom.N₂_le)
      dsimp only [fastWidth]; omega
  exact (box_zipPair hbktFor hbetFor
    ((BigOLe.of_le fun _ => by
      simp only [bndBktForOf, List.length_map, List.length_zipWith]
      exact Nat.min_le_right _ _).trans heL_len)
    (mem_map_getD_len_le (encList encNat) [] ⟨6, fun x u hu => ((vecTable_bounds x).2.2 u hu).2.2⟩)
    ((BigOLe.of_le fun _ => by
      simp only [List.length_map, List.length_zipWith]
      exact Nat.min_le_right _ _).trans hr_len)
    (mem_map_getD_len_le (encList encNat) []
      ⟨6, fun x u hu => ((vecTable_bounds x).1.2 u hu).2.2⟩)).1

private def bndCandPart2Of (x : SymAndThrInstance) :
    List ((List ℕ × List ℕ) × List IntLTFCode) :=
  let gateFor := ((bndLtfEntriesOf x).map LtfEntry.j).map fun j => x.gates.getD j []
  List.zipWith Prod.mk (bndBktBetaForOf x) gateFor

private theorem bndCandPart2Of_bounds (x : SymAndThrInstance) :
    (bndCandPart2Of x).length ≤ fastLen x ∧
    ∀ q ∈ bndCandPart2Of x,
      (encProd (encProd (encList encNat) (encList encNat)) (encList encIntLTFCode) q).length ≤
        40 * (fastWidth x + 1) := by
  refine ⟨by
      simp only [bndCandPart2Of, List.length_zipWith, List.length_map, bndLtfEntriesOf,
        List.length_range]
      exact (Nat.min_le_right _ _).trans (bndIdxLen_le x), fun q hq => ?_⟩
  obtain ⟨p2a, hp2a_m, g, hg, rfl⟩ := List.exists_of_mem_zipWith hq
  obtain ⟨v1, hv1, v2, hv2, rfl⟩ := List.exists_of_mem_zipWith hp2a_m
  have h1 : (encList encNat v1).length ≤ 6 * (fastWidth x + 1) := by
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hv1
    rcases List.getD_mem_or (bktVecTableOf x) i [] with hm | h0
    · exact ((vecTable_bounds x).2.2 _ hm).2.2
    · rw [h0]; simp [encList_nil]
  have h2 : (encList encNat v2).length ≤ 6 * (fastWidth x + 1) := by
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hv2
    rcases List.getD_mem_or (betaVecTableOf x) i [] with hm | h0
    · exact ((vecTable_bounds x).1.2 _ hm).2.2
    · rw [h0]; simp [encList_nil]
  have h3 : (encList encIntLTFCode g).length ≤ fastWidth x + 1 := by
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hg
    rcases List.getD_mem_or x.gates j [] with hm | h0
    · exact (le_listMax (f := fun g => (encList encIntLTFCode g).length) hm).trans
        (by dsimp only [maxGateEnc, fastWidth]; omega)
    · rw [h0]; simp [encList_nil]
  enc_len

private theorem box_bndCandPart2Of :
    ∃ d, ComputableInOWithOutput bndCandPart2Of encSymAndThrInstance
      (encList (encProd (encProd (encList encNat) (encList encNat)) (encList encIntLTFCode)))
      (fastBox d) (fastBox d) := by
  obtain ⟨deL, heL⟩ := box_bndLtfEntriesOf
  obtain ⟨dp2a, hp2a⟩ := box_bndBktBetaForOf
  have hr_len := range_len_bigO bndIdxLen_le
  have heL_len : (fun x => (bndLtfEntriesOf x).length) ≼ fastLen :=
    (BigOLe.of_le fun _ => by simp only [bndLtfEntriesOf, List.length_map]; exact le_rfl).trans
      hr_len
  obtain ⟨djL, hjL⟩ := computableInO_streamMap_box heL
    (by polytime : ComputableInPolyTime LtfEntry.j encLtfEntry encNat)
    heL_len ⟨6, fun x e he => (bndLtfEntriesOf_mem x he).2⟩
  have hgate_mem : ∃ c, ∀ x, ∀ g ∈ x.gates,
      (encList encIntLTFCode g).length ≤ c * (fastWidth x + 1) :=
    ⟨1, fun x g hg => (le_listMax (f := fun g => (encList encIntLTFCode g).length) hg).trans
      (by dsimp only [maxGateEnc, fastWidth]; omega)⟩
  obtain ⟨dgFor, hgFor⟩ := computableInO_listMap_getD_box ([] : List IntLTFCode) box_gates hjL
    fastLen_size_bigO
    ⟨1, fun x => by dsimp only; rw [← evalParams_M x]; have := (fastLen_dom x).M_le; omega⟩
    hgate_mem
    ((BigOLe.of_le fun _ => by simp only [List.length_map]; exact le_rfl).trans heL_len)
    ⟨1, fun x j hj => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hj
      rw [length_encNat_eq_size]
      have := Nat.size_le_size (bndLtfEntriesOf_mem x he).1
      dsimp only [fastWidth]; omega⟩
  exact (box_zipPair hp2a hgFor
    ((BigOLe.of_le fun _ => by
      simp only [bndBktBetaForOf, List.length_zipWith, List.length_map]
      exact (Nat.min_le_right _ _).trans (Nat.min_le_right _ _)).trans hr_len)
    (mem_zipWith_mk_len_le (encList encNat) (encList encNat)
      (mem_map_getD_len_le (encList encNat) []
        ⟨6, fun x u hu => ((vecTable_bounds x).2.2 u hu).2.2⟩)
      (mem_map_getD_len_le (encList encNat) []
        ⟨6, fun x u hu => ((vecTable_bounds x).1.2 u hu).2.2⟩))
    ((BigOLe.of_le fun _ => by simp only [List.length_map]; exact le_rfl).trans heL_len)
    (mem_map_getD_len_le (encList encIntLTFCode) [] hgate_mem)).1

private theorem bndCandsOf_eq_zipWith (x : SymAndThrInstance) :
    bndCandsOf x = List.zipWith
      (fun (p1 : (Bool × ℕ) × (LtfEntry × ℕ)) (p2 : (List ℕ × List ℕ) × List IntLTFCode) =>
        (⟨p1.1.1, p1.2.1.r, p1.2.2, p1.1.2, p2.1.1, p2.1.2, p2.2⟩ : BndCand))
      (bndCandPart1Of x) (bndCandPart2Of x) := by
  have ha_getD (i : ℕ) :
      ((sortedABktOf x).map fun q => q.1.a).getD i 0 =
        ((sortedABktOf x).getD i (defaultAItem, 0)).1.a := by
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases (sortedABktOf x)[i]? <;> rfl
  refine List.ext_getElem (by
      simp [bndCandsOf, buildBndCands, bndCandPart1Of, bndCandPart2Of, bndBktBetaForOf,
        bndBktForOf, bndPosInfoOf, bndLtfEntriesOf, bndAOf]) fun idx h1 h2 => ?_
  simp only [bndCandsOf, buildBndCands, bndCandPart1Of, bndCandPart2Of, bndBktBetaForOf,
    bndBktForOf, bndPosInfoOf, bndLtfEntriesOf, bndAOf, List.getElem_zipWith, List.getElem_map,
    List.getElem_range, ha_getD]

private theorem box_bndCandsOf :
    ∃ d, ComputableInOWithOutput bndCandsOf encSymAndThrInstance (encList encBndCand)
      (fastBox d) (fastBox d) := by
  obtain ⟨dp1, hp1⟩ := box_bndCandPart1Of
  obtain ⟨dp2, hp2⟩ := box_bndCandPart2Of
  have hmk : ComputableInPolyTime (fun q : ((Bool × ℕ) × (LtfEntry × ℕ)) ×
      ((List ℕ × List ℕ) × List IntLTFCode) =>
      (⟨q.1.1.1, q.1.2.1.r, q.1.2.2, q.1.1.2, q.2.1.1, q.2.1.2, q.2.2⟩ : BndCand))
      (encProd (encProd (encProd encBool encNat) (encProd encLtfEntry encNat))
        (encProd (encProd (encList encNat) (encList encNat)) (encList encIntLTFCode))) encBndCand :=
    encBndCand_mk_polyTime (by polytime)
      (encLtfEntry_r_polyTime ((fst encLtfEntry encNat).comp ((snd _ _).comp (fst _ _))))
      (by polytime) (by polytime) (by polytime) (by polytime) (by polytime)
  obtain ⟨dc, hc⟩ := computableInO_listZipWith_box hp1 hp2 hmk fastLen_size_bigO
    ⟨1, fun x => (bndCandPart1Of_bounds x).1.trans (by omega)⟩
    ⟨26, fun x q hq => (bndCandPart1Of_bounds x).2 q hq⟩
    ⟨1, fun x => (bndCandPart2Of_bounds x).1.trans (by omega)⟩
    ⟨40, fun x q hq => (bndCandPart2Of_bounds x).2 q hq⟩
  exact ⟨dc, hc.of_enc_eq fun x => congrArg (encList encBndCand) (bndCandsOf_eq_zipWith x)⟩

private theorem bndCandsOf_enc_le (x : SymAndThrInstance) {c : BndCand} (hc : c ∈ bndCandsOf x) :
    (encBndCand c).length ≤ 420 * (fastWidth x + 1) := by
  rw [bndCandsOf_eq_zipWith] at hc
  obtain ⟨⟨⟨act, b⟩, ⟨e, a⟩⟩, hp1, ⟨⟨bv, betv⟩, g⟩, hp2, rfl⟩ := List.exists_of_mem_zipWith hc
  have h1 := (bndCandPart1Of_bounds x).2 ((act, b), (e, a)) hp1
  have h2 := (bndCandPart2Of_bounds x).2 ((bv, betv), g) hp2
  simp only [length_encProd, encLtfEntry_apply, encLtfEntryFields, encUnary_apply,
    List.length_replicate] at h1 h2
  enc_len [encBndCand_apply, encBndCandFields, encUnary_apply, List.length_replicate]

private theorem box_bndHitsOf :
    ∃ d, ComputableInOWithOutput bndHitsOf encSymAndThrInstance (encList (encProd encBits encBool))
      (fastBox d) (fastBox d) := by
  obtain ⟨dp, hP⟩ := box_evalParamsOf
  obtain ⟨dc, hc⟩ := box_bndCandsOf
  exact computableInO_streamFlatMapWith_box hP hc polyTime_evalBndCand box_evalParams_sz
    ⟨1, fun x => by dsimp only; rw [bndCandsOf_length]; have := bndIdxLen_le x; omega⟩
    ⟨420, fun x _ hc => bndCandsOf_enc_le x hc⟩

private def boundaryCombOf (x : SymAndThrInstance) : List (List Bool × Bool) :=
  bndHitsOf x ++ (allMasks x.n).map (·, true)

private theorem boundaryCombOf_bounds (x : SymAndThrInstance) :
    (boundaryCombOf x).length ≤ 2 * fastLen x ∧
    ∀ q ∈ boundaryCombOf x, (encProd encBits encBool q).length ≤ 3 * (fastWidth x + 1) := by
  refine ⟨by
      simp only [boundaryCombOf, List.length_append, List.length_map, length_allMasks]
      have := bndHitsOf_length_le x
      have := (fastLen_dom x).pow_le
      omega, fun q hq => ?_⟩
  rcases List.mem_append.mp hq with h1 | h2
  · obtain ⟨c, _, hqc⟩ := List.mem_flatMap.mp h1
    dsimp only [evalBndCand] at hqc
    split_ifs at hqc
    · obtain rfl := List.mem_singleton.mp hqc
      have h2 := encBool_length_le_two false
      enc_len [length_lowBits, evalParamsOf, fastWidth]
    · simp at hqc
  · obtain ⟨bs, hbs, rfl⟩ := List.mem_map.mp h2
    rw [allMasks_eq, List.mem_map] at hbs
    obtain ⟨_, _, rfl⟩ := hbs
    have h2 := encBool_length_le_two true
    enc_len [length_lowBits, fastWidth]

private theorem boundaryCountsOf_bounds (x : SymAndThrInstance) :
    (boundaryCountsOf x).length ≤ 2 * fastLen x ∧
    ∀ v ∈ boundaryCountsOf x, (encNat v).length ≤ 3 * (fastWidth x + 1) := by
  have hcb := (boundaryCombOf_bounds x).1
  refine ⟨by
      dsimp only [boundaryCountsOf, buildBoundaryCounts, evalParamsOf]
      exact (countEmitted_bounds 0 _).1.trans ((perm_radixSortLSB _ _).length_eq.le.trans hcb),
    fun v hv => ?_⟩
  dsimp only [boundaryCountsOf, buildBoundaryCounts, evalParamsOf] at hv
  have hv1 := (countEmitted_bounds 0 _).2 v hv
  rw [(perm_radixSortLSB _ _).length_eq, Nat.zero_add] at hv1
  have hle : v ≤ 2 * fastLen x := hv1.trans hcb
  rw [length_encNat_eq_size]
  have := (Nat.size_le_size hle).trans (Nat.size_mul_le 2 (fastLen x))
  have : (2 : ℕ).size = 2 := by decide
  dsimp only [fastWidth]; omega

private theorem box_boundaryCountsOf :
    ∃ d, ComputableInOWithOutput boundaryCountsOf encSymAndThrInstance (encList encNat)
      (fastBox d) (fastBox d) := by
  obtain ⟨dh, hh⟩ := box_bndHitsOf
  obtain ⟨dm, hm_raw⟩ := computableInO_allMasks
  have hm_bd : (fun x : SymAndThrInstance =>
      (encSymAndThrInstance x).length + 2 ^ x.n * (x.n + 1) ^ dm) ≼ fastBox dm :=
    BigOLe.linearPolyBox_base.add (BigOLe.mul_pow_linearPolyBox
      ⟨1, fun x => by dsimp only; have := (fastLen_dom x).pow_le; omega⟩
      ⟨1, fun x => by dsimp only [fastWidth]; omega⟩ le_rfl)
  have hm : ComputableInOWithOutput (fun x : SymAndThrInstance => allMasks x.n)
      encSymAndThrInstance (encList encBits) (fastBox dm) (fastBox dm) :=
    (hm_raw.comp encSymAndThrInstance_n_inO).weaken hm_bd hm_bd
  obtain ⟨dsent, hsent⟩ := computableInO_streamMap_box hm
    (by polytime : ComputableInPolyTime (fun bs : List Bool => (bs, true))
      encBits (encProd encBits encBool))
    ⟨1, fun x => by dsimp only; rw [length_allMasks]; have := (fastLen_dom x).pow_le; omega⟩
    ⟨1, fun x bs hbs => by
      rw [allMasks_eq, List.mem_map] at hbs
      obtain ⟨_, _, rfl⟩ := hbs
      rw [encBits_apply, length_lowBits]
      dsimp only [fastWidth]; omega⟩
  have hcomb_len : (fun x => (boundaryCombOf x).length) ≼ fastLen :=
    ⟨2, fun x => (boundaryCombOf_bounds x).1.trans (by omega)⟩
  obtain ⟨drs, _, hrs⟩ := computableInO_radixSortLSB_box box_n
    (computableInO_append_box hh hsent) (BigOLe.refl _)
    ⟨1, fun x => by dsimp only [fastWidth]; omega⟩
    hcomb_len ⟨3, fun x q hq => (boundaryCombOf_bounds x).2 q hq⟩
  let next : ℕ × (List Bool × Bool) → ℕ := fun q => if q.2.2 then 0 else q.1 + 1
  let emit : ℕ × (List Bool × Bool) → List ℕ := fun q => if q.2.2 then [q.1] else []
  have hnext : ComputableInPolyTime next (encProd encNat (encProd encBits encBool)) encNat := by
    polytime [next]
  have hemit : ComputableInPolyTime emit (encProd encNat (encProd encBits encBool))
      (encList encNat) := by polytime [emit]
  exact computableInO_streamFold_emit_box (computableInO_const_box 1 (0 : ℕ)) hrs hnext hemit
    (fun x => countEmitted_streamEmit 0 _)
    ((BigOLe.of_le fun x => (perm_radixSortLSB _ _).length_eq.le).trans hcomb_len)
    ⟨3, fun x j _ => by
      change (encNat (streamState 0 next (radixSortLSB x.n (boundaryCombOf x)) j)).length ≤ _
      have hs := streamState_count_le 0 (radixSortLSB x.n (boundaryCombOf x)) j
      rw [(perm_radixSortLSB _ _).length_eq, Nat.zero_add] at hs
      have hle : streamState 0 next (radixSortLSB x.n (boundaryCombOf x)) j ≤ 2 * fastLen x :=
        hs.trans (boundaryCombOf_bounds x).1
      rw [length_encNat_eq_size]
      have := (Nat.size_le_size hle).trans (Nat.size_mul_le 2 (fastLen x))
      have : (2 : ℕ).size = 2 := by decide
      dsimp only [fastWidth]; omega⟩
    ⟨3, fun x q hq => (boundaryCombOf_bounds x).2 q ((perm_radixSortLSB _ _).mem_iff.mp hq)⟩
    ⟨2, fun x => (boundaryCountsOf_bounds x).1.trans (by omega)⟩
    ⟨3, fun x v hv => (boundaryCountsOf_bounds x).2 v hv⟩

private theorem bulkCountsOf_bounds (x : SymAndThrInstance) :
    (bulkCountsOf x).length ≤ fastLen x ∧
    ∀ v ∈ bulkCountsOf x, (encNat v).length ≤ 3 * (fastWidth x + 1) := by
  refine ⟨by
      have h1 : (bulkCountsOf x).length ≤ (rectMatMul (matMulInputOf x)).length := by
        dsimp only [bulkCountsOf, buildBulkCounts]
        rw [List.length_map]
        exact (List.length_filter_le _ _).trans (by simp)
      rw [length_rectMatMul] at h1
      dsimp only [matMulInputOf] at h1
      exact h1.trans (fastLen_dom x).N₁_mul_N₁_le, fun v hv => ?_⟩
  dsimp only [bulkCountsOf, buildBulkCounts] at hv
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hv
  obtain ⟨z, hz, _, _, hqe⟩ := List.exists_of_mem_zipWith (List.mem_filter.mp hq).1
  have hq1 : q.1 = z := by rw [← hqe]
  rw [hq1, length_encNat_eq_size]
  have hto : z.toNat.size ≤ z.natAbs.size := Nat.size_le_size (by omega)
  exact hto.trans ((rectMatMul_mem_enc_le x hz).1.trans (by omega))

theorem computableInO_fastEval :
    ∃ d c_rm, ComputableInOWithOutput fastEval encSymAndThrInstance (encList encNat)
      (fun x => fastBox d x + rectMatMulTime c_rm (matMulInputOf x))
      (fun x => fastBox d x + rectMatMulTime c_rm (matMulInputOf x)) := by
  obtain ⟨dbk, c_rm, hbk⟩ := computableInO_bulkCountsOf
  obtain ⟨dbd, hbd⟩ := box_boundaryCountsOf
  obtain ⟨d, hfin⟩ := box_listZipWith_rm hbk hbd
    (by polytime : ComputableInPolyTime (fun q : ℕ × ℕ => q.1 + q.2) (encProd encNat encNat) encNat)
    ⟨1, fun x => (bulkCountsOf_bounds x).1.trans (by omega)⟩
    ⟨3, fun x v hv => (bulkCountsOf_bounds x).2 v hv⟩
    ⟨2, fun x => (boundaryCountsOf_bounds x).1.trans (by omega)⟩
    ⟨3, fun x v hv => (boundaryCountsOf_bounds x).2 v hv⟩
  exact ⟨d, c_rm, hfin.of_enc_eq fun _ => congrArg (encList encNat) rfl⟩

end Cslib.Circuits.Boolean.SymAnd.ThrEval
