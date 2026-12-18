/-
Copyright (c) 2026 Olivia Daniels, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Olivia Daniels, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.SymAnd.ACC0.ThrEval.BoxCore
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.RadixTransform
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.StreamPasses
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.List.ZipSum
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Stage 1 native `MultiTapeTM` `fastBox` certificates

Proves native `MultiTapeTM` `ComputableInOWithOutput` certificates under `fastBox` for flattened LTF
metadata (`ltfMetaFrom`), gate column offsets (`gateOffsetsFrom`), `K`-capped group collection
(`collectGrouped`), Stage 1 upper-half sorting (`sortedAOf`, `sortedABktOf`), critical-bucket
merge-scan (`betaRawOf`, `betaTableOf`), and grouped per-gate tables (`bktVecTableOf`,
`betaVecTableOf`).

## Main results

* `Cslib.Circuits.Boolean.SymAnd.ThrEval.box_ltfEntriesByIndex`, `.box_gateOffsetsFrom`: `fastBox`
  certificates for gate and LTF metadata tables.
* `Cslib.Circuits.Boolean.SymAnd.ThrEval.box_sortedABktOf`, `.box_betaTableOf`: `fastBox`
  certificates for Stage 1 bucket sorting and critical-threshold computation.
* `Cslib.Circuits.Boolean.SymAnd.ThrEval.box_bktVecTableOf`, `.box_betaVecTableOf`: `fastBox`
  certificates for grouped per-gate bucket and threshold tables.
-/

public section

namespace Cslib.Circuits.Boolean.SymAnd.ThrEval

open Finset Cslib.BitString Cslib.Circuits.Boolean Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime

theorem ltfEntry_bounds (x : SymAndThrInstance) {e : LtfEntry}
    (he : e ∈ ltfMetaFrom 0 x.gates ∨ e = defaultLtfEntry) :
    e.j ≤ fastLen x ∧ e.r ≤ (evalParamsOf x).K ∧ (encIntLTFCode e.ltf).length ≤ maxGateEnc x + 4 ∧
    (encLtfEntry e).length ≤ 6 * (fastWidth x + 1) := by
  rcases he with hmem | rfl
  · obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hmem
    obtain ⟨_, hj, hr, hltf, _⟩ := ltfMetaFrom_rev x.gates 0 t ht
    simp only [Nat.sub_zero] at hj hr hltf
    have hjm : (ltfMetaFrom 0 x.gates)[t].j ≤ fastLen x :=
      hj.le.trans (by rw [← evalParams_M x]; exact (fastLen_dom x).M_le)
    have hrm : (ltfMetaFrom 0 x.gates)[t].r ≤ (evalParamsOf x).K := by
      rw [evalParams_K x]
      exact hr.le.trans (le_listMax (f := List.length) (List.getElem_mem hj))
    have hlm : (encIntLTFCode (ltfMetaFrom 0 x.gates)[t].ltf).length ≤ maxGateEnc x := by
      rw [hltf]
      exact (length_le_encList_of_mem encIntLTFCode (List.getElem_mem hr)).trans
        (le_listMax (f := fun g => (encList encIntLTFCode g).length) (List.getElem_mem hj))
    have hjs : (encNat (ltfMetaFrom 0 x.gates)[t].j).length ≤ (fastLen x).size := by
      rw [length_encNat_eq_size]
      exact Nat.size_le_size hjm
    refine ⟨hjm, hrm, by omega, ?_⟩
    enc_len [encLtfEntry_apply, encLtfEntryFields, encUnary_apply, List.length_replicate,
      fastWidth]
  · have hd_len : (encIntLTFCode defaultLtfEntry.ltf).length ≤ 4 := by decide
    have hle : (encLtfEntry defaultLtfEntry).length ≤ 10 := by decide
    exact ⟨Nat.zero_le _, Nat.zero_le _, by omega, by dsimp only [fastWidth]; omega⟩

private theorem box_ltfMetaFrom :
    ∃ d, ComputableInOWithOutput (fun x : SymAndThrInstance => ltfMetaFrom 0 x.gates)
      encSymAndThrInstance (encList encLtfEntry) (fastBox d) (fastBox d) := by
  let next : ℕ × List IntLTFCode → ℕ := fun q => q.1 + 1
  let emit : ℕ × List IntLTFCode → List LtfEntry :=
    fun q => q.2.zipIdx.map fun p => ⟨q.1, p.2, p.1⟩
  have hnext : ComputableInPolyTime next (encProd encNat (encList encIntLTFCode)) encNat := by
    polytime [next]
  have hemit : ComputableInPolyTime emit
      (encProd encNat (encList encIntLTFCode)) (encList encLtfEntry) :=
    mapWithInput ((zipIdx encIntLTFCode).comp (snd _ _)) (by polytime)
  have hstream : ∀ (j : ℕ) (gs : List (List IntLTFCode)),
      encList encLtfEntry (ltfMetaFrom j gs) =
        streamEmit next (fun p => encList encLtfEntry (emit p)) j gs := by
    intro j gs
    induction gs generalizing j with
    | nil => rfl
    | cons g rest ih => simp only [ltfMetaFrom, encList_append, streamEmit, next, emit, ih]
  exact computableInO_streamFold_emit_box (computableInO_const_box 1 (0 : ℕ)) box_gates hnext
    hemit (fun x => hstream 0 x.gates)
    ⟨1, fun x => by
      dsimp only
      rw [← evalParams_M x]
      have := (fastLen_dom x).M_le
      omega⟩
    ⟨2, fun x j _ => by
      have hs : streamState 0 next x.gates j ≤ x.gates.length := by simp [streamState, next]
      rw [length_encNat_eq_size]
      have hM : x.gates.length ≤ fastLen x := by
        rw [← evalParams_M x]
        exact (fastLen_dom x).M_le
      have h1 := Nat.size_le_size (hs.trans hM)
      dsimp only [fastWidth]
      omega⟩
    ⟨1, fun x g hg => (le_listMax (f := fun g => (encList encIntLTFCode g).length) hg).trans
      (by dsimp only [maxGateEnc, fastWidth]; omega)⟩
    ⟨1, fun x => by
      dsimp only
      rw [length_ltfMetaFrom, ← evalParams_lTot x]
      have := (fastLen_dom x).lTot_le
      omega⟩
    ⟨6, fun x e he => (ltfEntry_bounds x (Or.inl he)).2.2.2⟩

theorem gateOffsets_mem_bounds (x : SymAndThrInstance) {o : ℕ × ℕ}
    (ho : o ∈ gateOffsetsFrom (evalParamsOf x).B 0 0 x.gates) :
    o.1 ≤ fastLen x ∧ o.2 ≤ fastLen x ∧
      (encProd encNat encNat o).length ≤ 5 * (fastWidth x + 1) := by
  rw [gateOffsetsFrom_spec, List.mem_map] at ho
  obtain ⟨j, hj, rfl⟩ := ho
  have hj_lt := List.mem_range.mp hj
  have hj_le : j ≤ fastLen x :=
    hj_lt.le.trans (by rw [← evalParams_M x]; exact (fastLen_dom x).M_le)
  have hco_le : colOff (evalParamsOf x).B x.gates j ≤ fastLen x := by
    refine le_trans ?_ (fastLen_dom x).dIn_le
    change colOff (evalParamsOf x).B x.gates j ≤ innerDim (evalParamsOf x).B x.gates
    rw [← colOff_length]
    exact colOff_mono (evalParamsOf x).B x.gates hj_lt.le
  have h1 := Nat.size_le_size hj_le
  have h2 := Nat.size_le_size hco_le
  simp only [Nat.zero_add]
  exact ⟨hj_le, hco_le, by enc_len [length_encNat_eq_size, fastWidth]⟩

private theorem gateOffsetsFrom_foldl (B j off : ℕ) (gs : List (List IntLTFCode)) :
    gs.foldl (fun (s : ℕ × ℕ × ℕ) (g : List IntLTFCode) =>
        (s.1, (s.2.1 + 1, s.2.2 + s.1 ^ g.length))) (B, (j, off)) =
      (B, (j + gs.length, off + innerDim B gs)) := by
  induction gs generalizing j off with
  | nil => simp [innerDim]
  | cons g rest ih =>
    simp only [List.foldl_cons, ih, innerDim, List.map_cons, List.sum_cons,
      List.length_cons, Nat.add_assoc, Nat.add_comm 1]

theorem box_gateOffsetsFrom :
    ∃ d,
      ComputableInOWithOutput
      (fun x : SymAndThrInstance => gateOffsetsFrom (evalParamsOf x).B 0 0 x.gates)
      encSymAndThrInstance (encList (encProd encNat encNat)) (fastBox d) (fastBox d) := by
  obtain ⟨dp, hP⟩ := box_evalParamsOf
  let encS := encProd encNat (encProd encNat encNat)
  let next : (ℕ × ℕ × ℕ) × List IntLTFCode → ℕ × ℕ × ℕ :=
    fun q => (q.1.1, (q.1.2.1 + 1, q.1.2.2 + q.1.1 ^ q.2.length))
  let emit : (ℕ × ℕ × ℕ) × List IntLTFCode → List (ℕ × ℕ) := fun q => [q.1.2]
  have hnext : ComputableInPolyTime next (encProd encS (encList encIntLTFCode)) encS := by
    polytime [next]
  have hemit : ComputableInPolyTime emit
      (encProd encS (encList encIntLTFCode)) (encList (encProd encNat encNat)) := by
    polytime [emit]
  have hstream : ∀ (B j off : ℕ) (gs : List (List IntLTFCode)),
      encList (encProd encNat encNat) (gateOffsetsFrom B j off gs) =
        streamEmit next (fun p => encList (encProd encNat encNat) (emit p)) (B, (j, off)) gs := by
    intro B j off gs
    induction gs generalizing j off with
    | nil => rfl
    | cons g rest ih =>
      simp only [gateOffsetsFrom, encList_cons, streamEmit, next, emit, encList_nil,
        List.append_nil, ih]
  have hinit := computableInO_prod_box (encEvalParams_B_inO.comp_linear hP)
    (computableInO_const_box (encA := encProd encNat encNat) 1 ((0 : ℕ), (0 : ℕ)))
  exact computableInO_streamFold_emit_box hinit box_gates hnext hemit
    (fun x => hstream (evalParamsOf x).B 0 0 x.gates)
    ⟨1, fun x => by
      dsimp only
      rw [← evalParams_M x]
      have := (fastLen_dom x).M_le
      omega⟩
    ⟨10, fun x j hj => by
      have heq : streamState ((evalParamsOf x).B, (0, 0)) next x.gates j =
          ((evalParamsOf x).B, ((x.gates.take j).length,
            innerDim (evalParamsOf x).B (x.gates.take j))) := by
        simpa only [streamState, Nat.zero_add] using
          gateOffsetsFrom_foldl (evalParamsOf x).B 0 0 (x.gates.take j)
      dsimp only [Function.comp_apply]
      rw [heq]
      have hBsz := size_B_le_fastWidth x
      have hjs : (x.gates.take j).length.size ≤ (fastLen x).size :=
        Nat.size_le_size ((List.length_take_le j x.gates).trans
          (hj.trans (by rw [← evalParams_M x]; exact (fastLen_dom x).M_le)))
      have hos := Nat.size_le_size
        ((innerDim_take_le_dIn x j).trans (fastLen_dom x).dIn_le)
      enc_len [length_encNat_eq_size, fastWidth]⟩
    ⟨1, fun x g hg => (le_listMax (f := fun g => (encList encIntLTFCode g).length) hg).trans
      (by dsimp only [maxGateEnc, fastWidth]; omega)⟩
    ⟨1, fun x => by
      dsimp only
      rw [gateOffsetsFrom_spec, List.length_map, List.length_range, ← evalParams_M x]
      have := (fastLen_dom x).M_le
      omega⟩
    ⟨5, fun x _ ho => (gateOffsets_mem_bounds x ho).2.2⟩

private theorem collectScan_fold_inv (K : ℕ) (a : List ℕ)
    (l : List (List Bool × (ℕ ⊕ Unit))) :
    let next : (ℕ × List ℕ) × (List Bool × (ℕ ⊕ Unit)) → ℕ × List ℕ :=
      fun q => (q.1.1, q.2.2.elim (fun v => if q.1.2.length < q.1.1 then v :: q.1.2 else q.1.2)
        fun _ => [])
    (l.foldl (fun s p => next (s, p)) (K, a)).1 = K ∧
    (l.foldl (fun s p => next (s, p)) (K, a)).2.length ≤ max a.length K ∧
    ∀ v ∈ (l.foldl (fun s p => next (s, p)) (K, a)).2, v ∈ a ∨ ∃ k, (k, Sum.inl v) ∈ l := by
  intro next
  induction l generalizing a with
  | nil => exact ⟨rfl, le_max_left _ _, fun _ hv => Or.inl hv⟩
  | cons p t ih =>
    rcases p with ⟨k, v | ⟨⟩⟩
    · simp only [List.foldl_cons, next, Sum.elim_inl]
      by_cases hlt : a.length < K
      · simp only [hlt, ↓reduceIte]
        obtain ⟨h1, h2, h3⟩ := ih (v :: a)
        refine ⟨h1, h2.trans (by simp; omega), fun u hu => ?_⟩
        rcases h3 u hu with hu' | ⟨k', hk'⟩
        · rcases List.mem_cons.mp hu' with rfl | ha'
          · exact Or.inr ⟨k, List.mem_cons_self⟩
          · exact Or.inl ha'
        · exact Or.inr ⟨k', List.mem_cons_of_mem _ hk'⟩
      · simp only [hlt, ↓reduceIte]
        obtain ⟨h1, h2, h3⟩ := ih a
        exact ⟨h1, h2, fun u hu => (h3 u hu).imp_right
          fun ⟨k', hk'⟩ => ⟨k', List.mem_cons_of_mem _ hk'⟩⟩
    · simp only [List.foldl_cons, next, Sum.elim_inr]
      obtain ⟨h1, h2, h3⟩ := ih []
      refine ⟨h1, h2.trans (by simp), fun u hu => ?_⟩
      rcases h3 u hu with hu' | ⟨k', hk'⟩
      · simp at hu'
      · exact Or.inr ⟨k', List.mem_cons_of_mem _ hk'⟩

private theorem collectScan_mem_inv (K : ℕ) (a : List ℕ)
    (l : List (List Bool × (ℕ ⊕ Unit))) :
    (collectScan K a l).length ≤ l.length ∧
    ∀ vec ∈ collectScan K a l,
      vec.length ≤ max a.length K ∧ ∀ v ∈ vec, v ∈ a ∨ ∃ k, (k, Sum.inl v) ∈ l := by
  induction l generalizing a with
  | nil => simp [collectScan]
  | cons p t ih =>
    rcases p with ⟨k, v | ⟨⟩⟩
    · simp only [collectScan]
      by_cases hlt : a.length < K
      · simp only [hlt, ↓reduceIte]
        obtain ⟨hl, hm⟩ := ih (v :: a)
        refine ⟨by simp; omega, fun vec hvec => ?_⟩
        obtain ⟨hvl, hvm⟩ := hm vec hvec
        refine ⟨hvl.trans (by simp; omega), fun u hu => ?_⟩
        rcases hvm u hu with hu' | ⟨k', hk'⟩
        · rcases List.mem_cons.mp hu' with rfl | ha'
          · exact Or.inr ⟨k, List.mem_cons_self⟩
          · exact Or.inl ha'
        · exact Or.inr ⟨k', List.mem_cons_of_mem _ hk'⟩
      · simp only [hlt, ↓reduceIte]
        obtain ⟨hl, hm⟩ := ih a
        exact ⟨by simp; omega, fun vec hvec =>
          ⟨(hm vec hvec).1, fun u hu => ((hm vec hvec).2 u hu).imp_right
            fun ⟨k', hk'⟩ => ⟨k', List.mem_cons_of_mem _ hk'⟩⟩⟩
    · obtain ⟨hl, hm⟩ := ih []
      refine ⟨by simp [collectScan]; omega, fun vec hvec => ?_⟩
      rw [collectScan, List.mem_cons] at hvec
      rcases hvec with rfl | hvec
      · exact ⟨by simp, fun u hu => Or.inl (List.mem_reverse.mp hu)⟩
      · obtain ⟨hvl, hvm⟩ := hm vec hvec
        refine ⟨hvl.trans (by simp), fun u hu => ?_⟩
        rcases hvm u hu with hu' | ⟨k', hk'⟩
        · simp at hu'
        · exact Or.inr ⟨k', List.mem_cons_of_mem _ hk'⟩

private theorem collectScan_bounds (K : ℕ) (acc : List ℕ)
    (L : List (List Bool × (ℕ ⊕ Unit))) :
    let next : (ℕ × List ℕ) × (List Bool × (ℕ ⊕ Unit)) → ℕ × List ℕ :=
      fun q => (q.1.1, q.2.2.elim (fun v => if q.1.2.length < q.1.1 then v :: q.1.2 else q.1.2)
        fun _ => [])
    let emit : (ℕ × List ℕ) × (List Bool × (ℕ ⊕ Unit)) → List (List ℕ) :=
      fun q => q.2.2.elim (fun _ => []) fun _ => [q.1.2.reverse]
    encList (encList encNat) (collectScan K acc L) =
      streamEmit next (fun q => encList (encList encNat) (emit q)) (K, acc) L ∧
    (collectScan K acc L).length ≤ L.length ∧
    (∀ j ≤ L.length,
      (streamState (K, acc) next L j).1 = K ∧
      (streamState (K, acc) next L j).2.length ≤ max acc.length K ∧
      ∀ v ∈ (streamState (K, acc) next L j).2, v ∈ acc ∨ ∃ k, (k, Sum.inl v) ∈ L) ∧
    (∀ vec ∈ collectScan K acc L,
      vec.length ≤ max acc.length K ∧ ∀ v ∈ vec, v ∈ acc ∨ ∃ k, (k, Sum.inl v) ∈ L) := by
  intro next emit
  have hse : ∀ a l, encList (encList encNat) (collectScan K a l) =
      streamEmit next (fun q => encList (encList encNat) (emit q)) (K, a) l := by
    intro a l
    induction l generalizing a with
    | nil => rfl
    | cons p t ih =>
      rcases p with ⟨k, v | ⟨⟩⟩ <;> simp [collectScan, streamEmit, next, emit, ih]
  refine ⟨hse acc L, (collectScan_mem_inv K acc L).1, fun j _ => ?_,
    (collectScan_mem_inv K acc L).2⟩
  obtain ⟨h1, h2, h3⟩ := collectScan_fold_inv K acc (L.take j)
  exact ⟨h1, h2, fun v hv => (h3 v hv).imp_right fun ⟨k, hk⟩ => ⟨k, List.mem_of_mem_take hk⟩⟩

private def collectComb (n K : ℕ) (items : List (ℕ × ℕ × ℕ)) :
    List (List Bool × (ℕ ⊕ Unit)) :=
  (items.map fun p => (lowBits (K + 1).size p.2.1 ++ lowBits n.size p.1, Sum.inl p.2.2)) ++
    ((List.range n).map fun g => (lowBits (K + 1).size K ++ lowBits n.size g, Sum.inr ()))

private theorem collectComb_mem_le {nFn kFn : SymAndThrInstance → ℕ}
    {itemsFn : SymAndThrInstance → List (ℕ × ℕ × ℕ)} {cS cI : ℕ}
    (hcS : ∀ x, (nFn x).size ≤ cS * (fastWidth x + 1)) (hK_le : ∀ x, kFn x ≤ (evalParamsOf x).K)
    (hcI : ∀ x, ∀ p ∈ itemsFn x,
      (encNat p.1).length ≤ cI * (fastWidth x + 1) ∧
      (encNat p.2.1).length ≤ cI * (fastWidth x + 1) ∧
      (encNat p.2.2).length ≤ cI * ((fastLen x).size + 1))
    (x : SymAndThrInstance) :
    ∀ q ∈ collectComb (nFn x) (kFn x) (itemsFn x),
      (encProd encBits (encSum encNat encUnit) q).length ≤
        (2 * cS + cI + 6) * (fastWidth x + 1) := by
  intro q hq
  have hn1 := hcS x
  have hk_le : kFn x ≤ fastWidth x := by have := hK_le x; dsimp only [fastWidth]; omega
  have hk1 : (kFn x + 1).size ≤ fastWidth x + 1 :=
    (Nat.size_le_self _).trans (Nat.add_le_add_right hk_le 1)
  rcases List.mem_append.mp hq with h1 | h2
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h1
    have h3 : (encNat p.2.2).length ≤ cI * (fastWidth x + 1) :=
      (hcI x p hp).2.2.trans (Nat.mul_le_mul_left cI (by dsimp only [fastWidth]; omega))
    simp only [length_encProd, encBits_apply, List.length_append, length_lowBits,
      encSum_inl, List.length_cons]
    nlinarith
  · obtain ⟨g, _, rfl⟩ := List.mem_map.mp h2
    have hu : (encUnit ()).length = 0 := rfl
    simp only [length_encProd, encBits_apply, List.length_append, length_lowBits,
      encSum_inr, List.length_cons, hu]
    nlinarith

private theorem box_collectComb_sort {dN dK dI cS cI : ℕ}
    {nFn kFn : SymAndThrInstance → ℕ} {itemsFn : SymAndThrInstance → List (ℕ × ℕ × ℕ)}
    (hN : ComputableInOWithOutput nFn encSymAndThrInstance encNat (fastBox dN) (fastBox dN))
    (hK : ComputableInOWithOutput kFn encSymAndThrInstance encUnary (fastBox dK) (fastBox dK))
    (hI : ComputableInOWithOutput itemsFn encSymAndThrInstance
      (encList (encProd encNat (encProd encNat encNat))) (fastBox dI) (fastBox dI))
    (hN_len : nFn ≼ fastLen)
    (hcS : ∀ x, (nFn x).size ≤ cS * (fastWidth x + 1)) (hK_le : ∀ x, kFn x ≤ (evalParamsOf x).K)
    (hI_len : (fun x => (itemsFn x).length) ≼ fastLen)
    (hcI : ∀ x, ∀ p ∈ itemsFn x,
      (encNat p.1).length ≤ cI * (fastWidth x + 1) ∧
      (encNat p.2.1).length ≤ cI * (fastWidth x + 1) ∧
      (encNat p.2.2).length ≤ cI * ((fastLen x).size + 1)) :
    ∃ d, ComputableInOWithOutput (fun x =>
        radixSortLSB ((kFn x + 1).size + (nFn x).size) (collectComb (nFn x) (kFn x) (itemsFn x)))
      encSymAndThrInstance (encRadixList (encSum encNat encUnit)) (fastBox d) (fastBox d) := by
  have hNsz : (fun x => (encNat (nFn x)).length) ≼ fastWidth :=
    ⟨cS, fun x => by dsimp only; rw [length_encNat_eq_size]; exact hcS x⟩
  have hk_le (x : SymAndThrInstance) : kFn x ≤ fastWidth x :=
    (hK_le x).trans (by dsimp only [fastWidth]; omega)
  have hKsz : (fun x => (encUnary (kFn x)).length) ≼ fastWidth :=
    ⟨1, fun x => by simpa [encUnary_apply] using (hk_le x).trans (Nat.le_succ _)⟩
  have hk1 (x : SymAndThrInstance) : (kFn x + 1).size ≤ fastWidth x + 1 :=
    (Nat.size_le_self _).trans (Nat.add_le_add_right (hk_le x) 1)
  have hsz1 : ComputableInPolyTime (fun k : ℕ => (k + 1).size) encUnary encUnary :=
    binary_size.comp (binary_add' unary_to_binary (const 1))
  obtain ⟨dbR, hbR⟩ := box_poly hK hsz1 hKsz
  obtain ⟨dbG, hbG⟩ := box_poly hN
    (by polytime : ComputableInPolyTime Nat.size encNat encUnary) hNsz
  obtain ⟨drN, hrN⟩ := computableInO_listRange_box hN hN_len hNsz
  let encP := encProd encUnary (encProd encUnary encUnary)
  let hpar := computableInO_prod_box hK (computableInO_prod_box hbR hbG)
  have hpar_sz : (fun x => (encP (kFn x, ((kFn x + 1).size, (nFn x).size))).length) ≼ fastWidth :=
    ⟨2 * cS + 10, fun x => by
      dsimp only [encP]
      simp only [length_encProd, encUnary_apply, List.length_replicate]
      nlinarith [hk1 x, hcS x, hk_le x]⟩
  let encIt := encProd encBits (encSum encNat encUnit)
  obtain ⟨dmD, hmD⟩ := computableInO_streamMapWith_box hpar hI
    (by polytime : ComputableInPolyTime (fun q : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) =>
      (lowBits q.1.2.1 q.2.2.1 ++ lowBits q.1.2.2 q.2.1, (Sum.inl q.2.2.2 : ℕ ⊕ Unit)))
      (encProd encP (encProd encNat (encProd encNat encNat))) encIt)
    hpar_sz hI_len ⟨5 * cI + 2, fun x p hp => by
      obtain ⟨h1, h2, h3⟩ := hcI x p hp
      have h3' := h3.trans (Nat.mul_le_mul_left cI
        (by dsimp only [fastWidth]; omega : (fastLen x).size + 1 ≤ fastWidth x + 1))
      simp only [length_encProd]
      nlinarith⟩
  obtain ⟨dmS, hmS⟩ := computableInO_streamMapWith_box hpar hrN
    (by polytime : ComputableInPolyTime (fun q : (ℕ × ℕ × ℕ) × ℕ =>
      (lowBits q.1.2.1 q.1.1 ++ lowBits q.1.2.2 q.2, (Sum.inr () : ℕ ⊕ Unit)))
      (encProd encP encNat) encIt)
    hpar_sz ((BigOLe.of_le fun _ => by simp).trans hN_len)
    ⟨cS, fun x g hg => by
      rw [length_encNat_eq_size]
      exact (Nat.size_le_size (List.mem_range.mp hg).le).trans (hcS x)⟩
  have hadd : ComputableInPolyTime (fun q : ℕ × ℕ => q.1 + q.2)
      (encProd encUnary encUnary) encNat :=
    unary_to_binary.comp (by polytime : ComputableInPolyTime (fun q : ℕ × ℕ => q.1 + q.2)
      (encProd encUnary encUnary) encUnary)
  obtain ⟨dbTot, hbTot⟩ := box_poly (computableInO_prod_box hbR hbG) hadd
    ⟨cS + 4, fun x => by
      simp only [length_encProd, encUnary_apply, List.length_replicate]
      nlinarith [hk1 x, hcS x]⟩
  have hcomb_len : (fun x => (collectComb (nFn x) (kFn x) (itemsFn x)).length) ≼ fastLen :=
    (BigOLe.of_le fun x => by
      simp only [collectComb, List.length_append, List.length_map, List.length_range]
      exact le_rfl).trans (hI_len.add hN_len)
  obtain ⟨drs, _, hrs⟩ := computableInO_radixSortLSB_box hbTot (computableInO_append_box hmD hmS)
    (BigOLe.refl _) ⟨cS + 2, fun x => by dsimp only; nlinarith [hk1 x, hcS x]⟩
    hcomb_len ⟨2 * cS + cI + 6, collectComb_mem_le hcS hK_le hcI⟩
  exact ⟨drs, hrs.of_enc_eq fun _ => rfl⟩

private theorem collectGrouped_vec_enc_le {nFn kFn : SymAndThrInstance → ℕ}
    {itemsFn : SymAndThrInstance → List (ℕ × ℕ × ℕ)} {cI : ℕ}
    (hK_le : ∀ x, kFn x ≤ (evalParamsOf x).K)
    (hcI : ∀ x, ∀ p ∈ itemsFn x, (encNat p.2.2).length ≤ cI * ((fastLen x).size + 1))
    (x : SymAndThrInstance) (vec : List ℕ) (hl : vec.length ≤ kFn x)
    (hm : ∀ v ∈ vec, ∃ k, (k, Sum.inl v) ∈
      radixSortLSB ((kFn x + 1).size + (nFn x).size) (collectComb (nFn x) (kFn x) (itemsFn x))) :
    (encList encNat vec).length ≤ (4 * cI + 2) * (fastWidth x + 1) := by
  have hel : ∀ v ∈ vec, (encNat v).length ≤ cI * ((fastLen x).size + 1) := fun v hv => by
    obtain ⟨k, hk⟩ := hm v hv
    rcases List.mem_append.mp ((perm_radixSortLSB _ _).mem_iff.mp hk) with h1 | h2
    · obtain ⟨p, hp, hpeq⟩ := List.mem_map.mp h1
      exact (Sum.inl.inj (Prod.mk.inj hpeq).2) ▸ hcI x p hp
    · obtain ⟨_, _, hpeq⟩ := List.mem_map.mp h2
      exact absurd (Prod.mk.inj hpeq).2 (by simp)
  have h1 := length_encList_le_mul encNat (hl.trans (hK_le x)) hel
  have h2 : (evalParamsOf x).K * (2 * (cI * ((fastLen x).size + 1)) + 1) =
      2 * cI * ((evalParamsOf x).K * (fastLen x).size) + (2 * cI + 1) * (evalParamsOf x).K := by
    ring
  rw [h2] at h1
  have hKf : (evalParamsOf x).K * (fastLen x).size ≤ fastWidth x + 1 := by
    dsimp only [fastWidth]; omega
  have hKw : (evalParamsOf x).K ≤ fastWidth x + 1 := by dsimp only [fastWidth]; omega
  nlinarith

private theorem box_collectGrouped {dN dK dI : ℕ}
    {nFn kFn : SymAndThrInstance → ℕ} {itemsFn : SymAndThrInstance → List (ℕ × ℕ × ℕ)}
    (hN : ComputableInOWithOutput nFn encSymAndThrInstance encNat (fastBox dN) (fastBox dN))
    (hK : ComputableInOWithOutput kFn encSymAndThrInstance encUnary (fastBox dK) (fastBox dK))
    (hI : ComputableInOWithOutput itemsFn encSymAndThrInstance
      (encList (encProd encNat (encProd encNat encNat))) (fastBox dI) (fastBox dI))
    (hN_len : nFn ≼ fastLen) (hK_le : ∀ x, kFn x ≤ (evalParamsOf x).K)
    (hI_len : (fun x => (itemsFn x).length) ≼ fastLen)
    (hI_mem : ∃ c, ∀ x, ∀ p ∈ itemsFn x,
      (encNat p.1).length ≤ c * (fastWidth x + 1) ∧
      (encNat p.2.1).length ≤ c * (fastWidth x + 1) ∧
      (encNat p.2.2).length ≤ c * ((fastLen x).size + 1)) :
    ∃ d, ComputableInOWithOutput (fun x => collectGrouped (nFn x) (kFn x) (itemsFn x))
      encSymAndThrInstance (encList (encList encNat)) (fastBox d) (fastBox d) := by
  obtain ⟨cS, hcS⟩ := BigOLe.size_of_le_bound hN_len fastLen_size_bigO
  obtain ⟨cI, hcI⟩ := hI_mem
  obtain ⟨drs, hrs⟩ := box_collectComb_sort hN hK hI hN_len hcS hK_le hI_len hcI
  let encIt := encProd encBits (encSum encNat encUnit)
  let encSt := encProd encUnary (encList encNat)
  have hnext : ComputableInPolyTime (fun q : (ℕ × List ℕ) × (List Bool × (ℕ ⊕ Unit)) =>
      (q.1.1, q.2.2.elim (fun v => if q.1.2.length < q.1.1 then v :: q.1.2 else q.1.2)
        fun _ => [])) (encProd encSt encIt) encSt :=
    ((fst encUnary (encList encNat)).comp (fst encSt encIt)).prod
      (sumElimWithInput ((snd encBits (encSum encNat encUnit)).comp (snd encSt encIt))
        (by polytime) (const []))
  have hemit : ComputableInPolyTime (fun q : (ℕ × List ℕ) × (List Bool × (ℕ ⊕ Unit)) =>
      q.2.2.elim (fun _ => []) fun _ => [q.1.2.reverse])
      (encProd encSt encIt) (encList (encList encNat)) :=
    sumElimWithInput ((snd encBits (encSum encNat encUnit)).comp (snd encSt encIt))
      (const []) (by polytime)
  have hcomb_len : (fun x => (collectComb (nFn x) (kFn x) (itemsFn x)).length) ≼ fastLen :=
    (BigOLe.of_le fun x => by
      simp only [collectComb, List.length_append, List.length_map, List.length_range]
      exact le_rfl).trans (hI_len.add hN_len)
  exact computableInO_streamFold_emit_box
    (computableInO_prod_box hK (computableInO_const_box 1 ([] : List ℕ))) hrs
    hnext hemit (fun x => (collectScan_bounds (kFn x) [] _).1)
    ((BigOLe.of_le fun x => (perm_radixSortLSB _ _).length_eq.le).trans hcomb_len)
    ⟨4 * cI + 5, fun x j hj => by
      obtain ⟨h1, h2, h3⟩ := (collectScan_bounds (kFn x) [] _).2.2.1 j hj
      simp only [List.length_nil, Nat.zero_max, List.not_mem_nil, false_or] at h2 h3
      have hv := collectGrouped_vec_enc_le hK_le (fun y p hp => (hcI y p hp).2.2) x _ h2 h3
      have hk : kFn x ≤ fastWidth x := by have := hK_le x; dsimp only [fastWidth]; omega
      simp only [length_encProd, h1, encUnary_apply, List.length_replicate]
      nlinarith⟩
    ⟨2 * cS + cI + 6, fun x q hq =>
      collectComb_mem_le hcS hK_le hcI x q ((perm_radixSortLSB _ _).mem_iff.mp hq)⟩
    ((BigOLe.of_le fun x => (collectScan_bounds (kFn x) [] _).2.1.trans
      (perm_radixSortLSB _ _).length_eq.le).trans hcomb_len)
    ⟨4 * cI + 2, fun x vec hvec => by
      obtain ⟨h1, h2⟩ := (collectScan_bounds (kFn x) [] _).2.2.2 vec hvec
      simp only [List.length_nil, Nat.zero_max, List.not_mem_nil, false_or] at h1 h2
      exact collectGrouped_vec_enc_le hK_le (fun y p hp => (hcI y p hp).2.2) x vec h1 h2⟩

/-! #### 4.5 Stage 1, Stage 2, and Stage 3 `ComputableInOWithOutput` certificates -/

theorem sortedAOf_bounds (x : SymAndThrInstance) :
    (sortedAOf x).length = (evalParamsOf x).lTot * (evalParamsOf x).N₁ ∧
    ∀ it ∈ sortedAOf x, it.t ≤ fastLen x ∧ it.j ≤ fastLen x ∧ it.r ≤ (evalParamsOf x).K ∧
      it.a ≤ fastLen x ∧ (encIntBin it.u).length ≤ 2 * maxGateEnc x + 10 ∧
      (encAItem it).length ≤ 16 * (fastWidth x + 1) := by
  have hlen : (sortedAOf x).length = (evalParamsOf x).lTot * (evalParamsOf x).N₁ := by
    dsimp only [sortedAOf, buildSortedA]
    rw [List.length_map, (perm_radixSortLSB _ _).length_eq]
    simp [buildAEval]
  refine ⟨hlen, fun it hit => ?_⟩
  dsimp only [sortedAOf, buildSortedA] at hit
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hit
  have hq' := (perm_radixSortLSB _ _).mem_iff.mp hq
  obtain ⟨e, he, idx, hidx, hqe⟩ := List.exists_of_mem_zipWith hq'
  have hidx_lt := List.mem_range.mp hidx
  have he' : e ∈ ltfMetaFrom 0 x.gates ∨ e = defaultLtfEntry := by
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp he
    exact List.getD_mem_or _ _ _
  obtain ⟨hjm, hrm, hlm, _⟩ := ltfEntry_bounds x he'
  have hu := (size_evalHalf_le_of_enc (n₂ := (evalParamsOf x).n₂)
    (a := idx % (evalParamsOf x).N₁) (b := 0) hlm).1
  have hdom := fastLen_dom x
  have ht_le : idx / (evalParamsOf x).N₁ ≤ fastLen x :=
    (Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])).le.trans hdom.lTot_le
  have ha_le : idx % (evalParamsOf x).N₁ ≤ fastLen x :=
    (Nat.mod_lt _ (evalParams_N1_pos x)).le.trans hdom.N₁_le
  have hts : (encNat (idx / (evalParamsOf x).N₁)).length ≤ (fastLen x).size := by
    rw [length_encNat_eq_size]; exact Nat.size_le_size ht_le
  have hjs : (encNat e.j).length ≤ (fastLen x).size := by
    rw [length_encNat_eq_size]; exact Nat.size_le_size hjm
  have has : (encNat (idx % (evalParamsOf x).N₁)).length ≤ (fastLen x).size := by
    rw [length_encNat_eq_size]; exact Nat.size_le_size ha_le
  have hq2 : q.2 = ⟨idx / (evalParamsOf x).N₁, e.j, e.r, idx % (evalParamsOf x).N₁,
      evalHalfHi (evalParamsOf x).n₂ e.ltf (idx % (evalParamsOf x).N₁)⟩ := by
    rw [← hqe]
  rw [hq2]
  refine ⟨ht_le, hjm, hrm, ha_le, hu, ?_⟩
  enc_len [encAItem_apply, encAItemFields, encUnary_apply, List.length_replicate, fastWidth]

theorem encNat_mul_add_le_fastWidth (x : SymAndThrInstance) {a b c : ℕ}
    (ha : a ≤ fastLen x) (hb : b ≤ fastLen x) (hc : c ≤ fastLen x) :
    (encNat (a * b + c)).length ≤ 3 * (fastLen x).size + 2 := by
  rw [length_encNat_eq_size]
  have := Nat.size_add_le_max (a * b) c
  have := Nat.size_mul_le a b
  have := Nat.size_le_size ha
  have := Nat.size_le_size hb
  have := Nat.size_le_size hc
  omega

private theorem encNat_le_fastLen_size_add_one (x : SymAndThrInstance) {v : ℕ}
    (hv : v ≤ fastLen x + 1) : (encNat v).length ≤ (fastLen x).size + 1 := by
  rw [length_encNat_eq_size]
  exact (Nat.size_le_size hv).trans (size_fastLen_add_one x)

theorem box_ltfEntriesByIndex {lenFn : EvalParams → ℕ} {tFn : EvalParams × ℕ → ℕ}
    (hlen : ComputableInPolyTime lenFn encEvalParams encNat)
    (ht : ComputableInPolyTime tFn (encProd encEvalParams encNat) encNat)
    (hle : ∀ x, lenFn (evalParamsOf x) ≤ fastLen x)
    (ht_le : ∀ x, ∀ idx < lenFn (evalParamsOf x), tFn (evalParamsOf x, idx) ≤ fastLen x) :
    ∃ d, ComputableInOWithOutput (fun x =>
        ((List.range (lenFn (evalParamsOf x))).map fun idx => tFn (evalParamsOf x, idx)).map
          fun t => (ltfMetaFrom 0 x.gates).getD t defaultLtfEntry)
      encSymAndThrInstance (encList encLtfEntry) (fastBox d) (fastBox d) := by
  obtain ⟨dltf, hltf⟩ := box_ltfMetaFrom
  obtain ⟨dtq, htq⟩ := box_evalRangeMap hlen ht hle
  exact computableInO_listMap_getD_box defaultLtfEntry hltf htq fastLen_size_bigO
    ⟨1, fun x => by
      dsimp only
      rw [length_ltfMetaFrom, ← evalParams_lTot x]
      have := (fastLen_dom x).lTot_le
      omega⟩
    ⟨6, fun x e he => (ltfEntry_bounds x (Or.inl he)).2.2.2⟩
    ((BigOLe.of_le fun _ => by simp only [List.length_map]; exact le_rfl).trans
      (range_len_bigO hle))
    ⟨1, fun x t ht => by
      obtain ⟨idx, hi, rfl⟩ := List.mem_map.mp ht
      rw [length_encNat_eq_size]
      have := Nat.size_le_size (ht_le x idx (List.mem_range.mp hi))
      dsimp only [fastWidth]
      omega⟩

private theorem box_zipLtfRange {α : Type} {encA : α ↪ List Bool}
    {dFn : EvalParams → ℕ} {f : EvalParams × (LtfEntry × ℕ) → α}
    (hd : ComputableInPolyTime dFn encEvalParams encNat)
    (hf : ComputableInPolyTime f (encProd encEvalParams (encProd encLtfEntry encNat)) encA)
    (hle : ∀ x, (evalParamsOf x).lTot * dFn (evalParamsOf x) ≤ fastLen x) :
    ∃ d, ComputableInOWithOutput (fun x =>
        let p := evalParamsOf x
        List.zipWith (fun e idx => f (p, e, idx))
          ((List.range (p.lTot * dFn p)).map fun idx =>
            (ltfMetaFrom 0 x.gates).getD (idx / dFn p) defaultLtfEntry)
          (List.range (p.lTot * dFn p)))
      encSymAndThrInstance (encList encA) (fastBox d) (fastBox d) := by
  obtain ⟨dp, hP⟩ := box_evalParamsOf
  obtain ⟨dr, hr⟩ := box_evalRange
    (by polytime : ComputableInPolyTime (fun p : EvalParams => p.lTot * dFn p) encEvalParams encNat)
    hle
  obtain ⟨dent, hent⟩ := box_ltfEntriesByIndex
    (by polytime : ComputableInPolyTime (fun p : EvalParams => p.lTot * dFn p) encEvalParams encNat)
    (by polytime : ComputableInPolyTime (fun q : EvalParams × ℕ => q.2 / dFn q.1)
      (encProd encEvalParams encNat) encNat)
    hle
    (fun x idx hi => (Nat.div_le_self _ _).trans (hi.le.trans (hle x)))
  obtain ⟨dz, hz⟩ := computableInO_zipWithPar_box hP hent hr hf fastLen_size_bigO box_evalParams_sz
    ((BigOLe.of_le fun _ => by simp only [List.length_map]; exact le_rfl).trans
      (range_len_bigO hle))
    ⟨6, fun x e he => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp he
      exact (ltfEntry_bounds x (List.getD_mem_or _ _ _)).2.2.2⟩
    (range_len_bigO hle) ⟨1, encNat_mem_range_le hle⟩
  exact ⟨dz, hz.of_enc_eq fun x => congrArg (encList encA) (by dsimp only; rw [List.map_map]; rfl)⟩

private theorem polyTime_keyBitsOf {α : Type} {encA : α ↪ List Bool}
    {vFn : EvalParams × α → ℤ}
    (hv : ComputableInPolyTime vFn (encProd encEvalParams encA) encIntBin) :
    ComputableInPolyTime (fun q : EvalParams × α => keyBits (q.1.W + (q.1.n + 1).size) (vFn q))
      (encProd encEvalParams encA) encBits :=
  polyTime_keyBits.comp (by polytime : ComputableInPolyTime
    (fun q : EvalParams × α => (q.1.W + (q.1.n + 1).size, vFn q))
    (encProd encEvalParams encA) (encProd encUnary encIntBin))

private theorem box_buildAEval :
    ∃ d, ComputableInOWithOutput (fun x => buildAEval (evalParamsOf x) (ltfMetaFrom 0 x.gates))
      encSymAndThrInstance (encRadixList encAItem) (fastBox d) (fastBox d) := by
  let encQ := encProd encEvalParams (encProd encLtfEntry encNat)
  have hhi : ComputableInPolyTime (fun q : EvalParams × (LtfEntry × ℕ) =>
      evalHalfHi q.1.n₂ q.2.1.ltf (q.2.2 % q.1.N₁)) encQ encIntBin :=
    polyTime_evalHalfHi.comp (by polytime : ComputableInPolyTime
      (fun q : EvalParams × (LtfEntry × ℕ) => ((q.1.n₂, q.2.1.ltf), q.2.2 % q.1.N₁)) encQ
      (encProd (encProd encUnary encIntLTFCode) encNat))
  have hkb := polyTime_keyBitsOf hhi
  have hitem : ComputableInPolyTime (fun q : EvalParams × (LtfEntry × ℕ) =>
      (⟨q.2.2 / q.1.N₁, q.2.1.j, q.2.1.r, q.2.2 % q.1.N₁,
        evalHalfHi q.1.n₂ q.2.1.ltf (q.2.2 % q.1.N₁)⟩ : AItem)) encQ encAItem :=
    encAItem_mk_polyTime (by polytime) (encLtfEntry_j_polyTime ((fst _ _).comp (snd _ _)))
      (encLtfEntry_r_polyTime ((fst _ _).comp (snd _ _))) (by polytime) hhi
  exact box_zipLtfRange
    (by polytime : ComputableInPolyTime EvalParams.N₁ encEvalParams encNat)
    (by polytime : ComputableInPolyTime (fun q : EvalParams × (LtfEntry × ℕ) =>
      (keyBits (q.1.W + (q.1.n + 1).size) (evalHalfHi q.1.n₂ q.2.1.ltf (q.2.2 % q.1.N₁)) ++
          lowBits q.1.lTot.size (q.2.2 / q.1.N₁),
        (⟨q.2.2 / q.1.N₁, q.2.1.j, q.2.1.r, q.2.2 % q.1.N₁,
          evalHalfHi q.1.n₂ q.2.1.ltf (q.2.2 % q.1.N₁)⟩ : AItem)))
      encQ (encProd encBits encAItem))
    fun x => (fastLen_dom x).lTot_mul_N₁_le

private theorem box_sortedAOf :
    ∃ d, ComputableInOWithOutput sortedAOf encSymAndThrInstance (encList encAItem)
      (fastBox d) (fastBox d) := by
  obtain ⟨dae, hae⟩ := box_buildAEval
  obtain ⟨db, hb⟩ := box_evalShiftBits 0
  have hLN1_le (x : SymAndThrInstance) :
      (evalParamsOf x).lTot * (evalParamsOf x).N₁ ≤ fastLen x :=
    (fastLen_dom x).lTot_mul_N₁_le
  have hae_mem : ∀ x, ∀ q ∈ buildAEval (evalParamsOf x) (ltfMetaFrom 0 x.gates),
      (encProd encBits encAItem q).length ≤ 24 * (fastWidth x + 1) := by
    intro x q hq
    have hq_mem : q.2 ∈ sortedAOf x :=
      List.mem_map.mpr ⟨q, (perm_radixSortLSB _ _).mem_iff.mpr hq, rfl⟩
    have ha_bd := (sortedAOf_bounds x).2 q.2 hq_mem |>.2.2.2.2.2
    obtain ⟨e, _, idx, _, hqe⟩ := List.exists_of_mem_zipWith hq
    have hk_len : (encBits q.1).length =
        (evalParamsOf x).W + ((evalParamsOf x).n + 1).size + 1 + (evalParamsOf x).lTot.size := by
      rw [← hqe]
      simp only [encBits_apply, List.length_append, length_keyBits, length_lowBits]
    have hns : (x.n + 1).size ≤ x.n + 1 := Nat.size_le_self _
    have hLs := Nat.size_le_size (fastLen_dom x).lTot_le
    change (encProd encBits encAItem q).length ≤ 24 * (fastWidth x + 1)
    rw [length_encProd, hk_len]
    dsimp only [evalParamsOf, fastWidth] at ha_bd hLs ⊢
    omega
  have hlen : (fun x => (buildAEval (evalParamsOf x) (ltfMetaFrom 0 x.gates)).length) ≼ fastLen :=
    ⟨1, fun x => by
      dsimp only
      simp only [buildAEval, List.length_zipWith, List.length_map, List.length_range, min_self]
      have := hLN1_le x
      omega⟩
  obtain ⟨drs, _, hrs⟩ := computableInO_radixSortLSB_box hb hae (BigOLe.refl _)
    (evalShiftBits_bigO 0) hlen ⟨24, hae_mem⟩
  obtain ⟨dm, hm⟩ := computableInO_streamMap_box hrs (snd encBits encAItem)
    ((BigOLe.of_le fun x => (perm_radixSortLSB _ _).length_eq.le).trans hlen)
    ⟨24, fun x q hq => hae_mem x q ((perm_radixSortLSB _ _).mem_iff.mp hq)⟩
  exact ⟨dm, hm.of_enc_eq fun x => congrArg (encList encAItem) (by
    dsimp only [sortedAOf, buildSortedA]
    rw [Nat.add_zero]
    rfl)⟩

theorem sortedABktOf_bounds (x : SymAndThrInstance) :
    (sortedABktOf x).length = (evalParamsOf x).lTot * (evalParamsOf x).N₁ ∧
    ∀ q ∈ sortedABktOf x, q.1 ∈ sortedAOf x ∧ q.2 ≤ fastLen x ∧
      (encProd encAItem encNat q).length ≤ 36 * (fastWidth x + 1) := by
  have hlen : (sortedABktOf x).length = (evalParamsOf x).lTot * (evalParamsOf x).N₁ := by
    dsimp only [sortedABktOf, buildSortedABkt]
    rw [List.length_zipWith, (sortedAOf_bounds x).1, List.length_range, min_self]
  refine ⟨hlen, fun q hq => ?_⟩
  obtain ⟨it, hit, idx, _, rfl⟩ := List.exists_of_mem_zipWith hq
  have hq2 : (idx % (evalParamsOf x).N₁) / (evalParamsOf x).bucketSz ≤ fastLen x :=
    (Nat.div_le_self _ _).trans
      ((Nat.mod_lt _ (evalParams_N1_pos x)).le.trans (fastLen_dom x).N₁_le)
  have h1 := (sortedAOf_bounds x).2 it hit |>.2.2.2.2.2
  have h2 : (encNat ((idx % (evalParamsOf x).N₁) / (evalParamsOf x).bucketSz)).length ≤
      fastWidth x := by
    rw [length_encNat_eq_size]
    have := Nat.size_le_size hq2
    dsimp only [fastWidth]
    omega
  exact ⟨hit, hq2, by enc_len⟩

theorem box_sortedABktOf :
    ∃ d,
      ComputableInOWithOutput sortedABktOf encSymAndThrInstance (encList (encProd encAItem encNat))
      (fastBox d) (fastBox d) := by
  obtain ⟨dp, hP⟩ := box_evalParamsOf
  obtain ⟨dsa, hsa⟩ := box_sortedAOf
  have hLN1_le (x : SymAndThrInstance) :
      (evalParamsOf x).lTot * (evalParamsOf x).N₁ ≤ fastLen x :=
    (fastLen_dom x).lTot_mul_N₁_le
  obtain ⟨dr, hr⟩ := box_evalRange
    (by polytime : ComputableInPolyTime (fun p : EvalParams => p.lTot * p.N₁) encEvalParams encNat)
    hLN1_le
  exact computableInO_zipWithPar_box hP hsa hr
    (by polytime : ComputableInPolyTime (fun q : EvalParams × (AItem × ℕ) =>
      (q.2.1, (q.2.2 % q.1.N₁) / q.1.bucketSz))
      (encProd encEvalParams (encProd encAItem encNat)) (encProd encAItem encNat))
    fastLen_size_bigO box_evalParams_sz
    ⟨1, fun x => by dsimp only; rw [(sortedAOf_bounds x).1]; have := hLN1_le x; omega⟩
    ⟨16, fun x it hit => (sortedAOf_bounds x).2 it hit |>.2.2.2.2.2⟩
    (range_len_bigO hLN1_le) ⟨1, encNat_mem_range_le hLN1_le⟩

private theorem betaScan_fold_inv (s : ℕ × ℕ)
    (l : List (List Bool × ((ℕ × ℕ) ⊕ BetaQuery))) :
    let next : (ℕ × ℕ) × (List Bool × ((ℕ × ℕ) ⊕ BetaQuery)) → ℕ × ℕ :=
      fun q => betaStep q.1 q.2
    let f := l.foldl (fun a b => next (a, b)) s
    (f.1 = s.1 ∨ (∃ k v, (k, Sum.inl (f.1, v)) ∈ l) ∨
      (∃ k bq, (k, Sum.inr bq) ∈ l ∧ f.1 = bq.t)) ∧
    (f.2 = 0 ∨ f.2 = s.2 ∨ ∃ k t, (k, Sum.inl (t, f.2)) ∈ l) := by
  intro next
  induction l generalizing s with
  | nil => exact ⟨Or.inl rfl, Or.inr (Or.inl rfl)⟩
  | cons a rest ih =>
    rcases a with ⟨k, ⟨t', bp⟩ | bq⟩
    · have hs' : next (s, (k, Sum.inl (t', bp))) =
          (t', if t' == s.1 then max s.2 bp else bp) := rfl
      simp only [List.foldl_cons, hs']
      obtain ⟨h1, h2⟩ := ih (t', if t' == s.1 then max s.2 bp else bp)
      refine ⟨?_, ?_⟩
      · rcases h1 with h | ⟨k', v, hv⟩ | ⟨k', bq', hq, ht⟩
        · exact Or.inr (Or.inl ⟨k, bp, h ▸ List.mem_cons_self⟩)
        · exact Or.inr (Or.inl ⟨k', v, List.mem_cons_of_mem _ hv⟩)
        · exact Or.inr (Or.inr ⟨k', bq', List.mem_cons_of_mem _ hq, ht⟩)
      · rcases h2 with h0 | h | ⟨k', t'', ht''⟩
        · exact Or.inl h0
        · generalize hres : (List.foldl (fun a b => next (a, b))
            (t', if (t' == s.1) = true then max s.2 bp else bp) rest).2 = v at h ⊢
          by_cases hte : (t' == s.1) = true
          · rw [ite_eq_left hte] at h
            rcases max_choice s.2 bp with hm | hm <;> rw [hm] at h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr ⟨k, t', by rw [h]; exact List.mem_cons_self⟩)
          · rw [ite_eq_right hte] at h
            exact Or.inr (Or.inr ⟨k, t', by rw [h]; exact List.mem_cons_self⟩)
        · exact Or.inr (Or.inr ⟨k', t'', List.mem_cons_of_mem _ ht''⟩)
    · have hs' : next (s, (k, Sum.inr bq)) = (bq.t, if bq.t == s.1 then s.2 else 0) := rfl
      simp only [List.foldl_cons, hs']
      obtain ⟨h1, h2⟩ := ih (bq.t, if bq.t == s.1 then s.2 else 0)
      refine ⟨?_, ?_⟩
      · rcases h1 with h | ⟨k', v, hv⟩ | ⟨k', bq', hq, ht⟩
        · exact Or.inr (Or.inr ⟨k, bq, List.mem_cons_self, h⟩)
        · exact Or.inr (Or.inl ⟨k', v, List.mem_cons_of_mem _ hv⟩)
        · exact Or.inr (Or.inr ⟨k', bq', List.mem_cons_of_mem _ hq, ht⟩)
      · rcases h2 with h0 | h | ⟨k', t'', ht''⟩
        · exact Or.inl h0
        · generalize hres : (List.foldl (fun a b => next (a, b))
            (bq.t, if (bq.t == s.1) = true then s.2 else 0) rest).2 = v at h ⊢
          dsimp only at h
          split_ifs at h
          · exact Or.inr (Or.inl h)
          · exact Or.inl h
        · exact Or.inr (Or.inr ⟨k', t'', List.mem_cons_of_mem _ ht''⟩)

private theorem betaScan_mem_inv (s : ℕ × ℕ)
    (l : List (List Bool × ((ℕ × ℕ) ⊕ BetaQuery))) :
    (betaScan s l).length ≤ l.length ∧
    ∀ r ∈ betaScan s l,
      (∃ k, (k, Sum.inr r.1) ∈ l) ∧ (r.2 = 0 ∨ r.2 = s.2 ∨ ∃ k t, (k, Sum.inl (t, r.2)) ∈ l) := by
  induction l generalizing s with
  | nil => simp [betaScan]
  | cons a rest ih =>
    rcases s with ⟨cT, cM⟩
    rcases a with ⟨k, ⟨t', bp⟩ | bq⟩
    · obtain ⟨hl, hm⟩ := ih (t', if t' == cT then max cM bp else bp)
      refine ⟨by simp only [betaScan, List.length_cons]; omega, fun r hr => ?_⟩
      obtain ⟨⟨k', hk'⟩, h2⟩ := hm r hr
      refine ⟨⟨k', List.mem_cons_of_mem _ hk'⟩, ?_⟩
      rcases h2 with h0 | h | ⟨k'', t'', ht''⟩
      · exact Or.inl h0
      · by_cases hte : (t' == cT) = true
        · rw [ite_eq_left hte] at h
          rcases max_choice cM bp with hm' | hm' <;> rw [hm'] at h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr ⟨k, t', by rw [h]; exact List.mem_cons_self⟩)
        · rw [ite_eq_right hte] at h
          exact Or.inr (Or.inr ⟨k, t', by rw [h]; exact List.mem_cons_self⟩)
      · exact Or.inr (Or.inr ⟨k'', t'', List.mem_cons_of_mem _ ht''⟩)
    · obtain ⟨hl, hm⟩ := ih (bq.t, if bq.t == cT then cM else 0)
      refine ⟨by simp only [betaScan, List.length_cons]; omega, fun r hr => ?_⟩
      rw [betaScan, List.mem_cons] at hr
      rcases hr with rfl | hr
      · refine ⟨⟨k, List.mem_cons_self⟩, ?_⟩
        split_ifs
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
      · obtain ⟨⟨k', hk'⟩, h2⟩ := hm r hr
        refine ⟨⟨k', List.mem_cons_of_mem _ hk'⟩, ?_⟩
        rcases h2 with h0 | h | ⟨k'', t'', ht''⟩
        · exact Or.inl h0
        · split_ifs at h
          · exact Or.inr (Or.inl h)
          · exact Or.inl h
        · exact Or.inr (Or.inr ⟨k'', t'', List.mem_cons_of_mem _ ht''⟩)

private theorem betaScan_bounds (st : ℕ × ℕ)
    (L : List (List Bool × ((ℕ × ℕ) ⊕ BetaQuery))) :
    let next : (ℕ × ℕ) × (List Bool × ((ℕ × ℕ) ⊕ BetaQuery)) → ℕ × ℕ :=
      fun q => betaStep q.1 q.2
    let emit : (ℕ × ℕ) × (List Bool × ((ℕ × ℕ) ⊕ BetaQuery)) → List (BetaQuery × ℕ) :=
      fun q => q.2.2.elim (fun _ => []) fun bq => [(bq, if bq.t == q.1.1 then q.1.2 else 0)]
    encList (encProd encBetaQuery encNat) (betaScan st L) =
      streamEmit next (fun q => encList (encProd encBetaQuery encNat) (emit q)) st L ∧
    (betaScan st L).length ≤ L.length ∧
    (∀ j ≤ L.length,
      (streamState st next L j).1 = st.1 ∨
        (∃ k v, (k, Sum.inl ((streamState st next L j).1, v)) ∈ L) ∨
        (∃ k bq, (k, Sum.inr bq) ∈ L ∧ (streamState st next L j).1 = bq.t)) ∧
    (∀ j ≤ L.length,
      (streamState st next L j).2 = 0 ∨ (streamState st next L j).2 = st.2 ∨
        ∃ k t, (k, Sum.inl (t, (streamState st next L j).2)) ∈ L) ∧
    (∀ r ∈ betaScan st L,
      (∃ k, (k, Sum.inr r.1) ∈ L) ∧
      (r.2 = 0 ∨ r.2 = st.2 ∨ ∃ k t, (k, Sum.inl (t, r.2)) ∈ L)) := by
  intro next emit
  have hse : ∀ s l, encList (encProd encBetaQuery encNat) (betaScan s l) =
      streamEmit next (fun q => encList (encProd encBetaQuery encNat) (emit q)) s l := by
    intro s l
    induction l generalizing s with
    | nil => rfl
    | cons a t ih =>
      rcases s with ⟨cT, cM⟩
      rcases a with ⟨k, ⟨t', bp⟩ | bq⟩ <;>
        simp [betaScan, streamEmit, next, emit, betaStep, ih]
  refine ⟨hse st L, (betaScan_mem_inv st L).1, fun j _ => ?_, fun j _ => ?_,
    (betaScan_mem_inv st L).2⟩
  · rcases (betaScan_fold_inv st (L.take j)).1 with h | ⟨k, v, hv⟩ | ⟨k, bq, hq, ht⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨k, v, List.mem_of_mem_take hv⟩)
    · exact Or.inr (Or.inr ⟨k, bq, List.mem_of_mem_take hq, ht⟩)
  · rcases (betaScan_fold_inv st (L.take j)).2 with h | h | ⟨k, t, ht⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨k, t, List.mem_of_mem_take ht⟩)

private def betaCombOf (x : SymAndThrInstance) :
    List (List Bool × ((ℕ × ℕ) ⊕ BetaQuery)) :=
  let p := evalParamsOf x
  let shiftS := p.W + (p.n + 1).size
  let bT := p.lTot.size
  let idxs := List.range (p.lTot * p.N₂)
  let entries := idxs.map fun idx => (ltfMetaFrom 0 x.gates).getD (idx / p.N₂) defaultLtfEntry
  List.zipWith (fun e idx =>
    (false :: (keyBits shiftS (evalHalfLo p.n₂ e.ltf (idx % p.N₂)) ++ lowBits bT (idx / p.N₂)),
      (Sum.inr ⟨idx / p.N₂, e.j, e.r, idx % p.N₂⟩ : (ℕ × ℕ) ⊕ BetaQuery))) entries idxs ++
  (sortedABktOf x).map fun r =>
    (true :: (keyBits shiftS r.1.u ++ lowBits bT r.1.t), Sum.inl (r.1.t, r.2 + 1))

private theorem betaCombOf_mem_bounds (x : SymAndThrInstance) :
    (betaCombOf x).length ≤ 2 * fastLen x ∧
    (∀ k t v, (k, Sum.inl (t, v)) ∈ betaCombOf x → t ≤ fastLen x ∧ v ≤ fastLen x + 1) ∧
    (∀ k bq, (k, Sum.inr bq) ∈ betaCombOf x →
      bq.t ≤ fastLen x ∧ bq.j ≤ fastLen x ∧ bq.r ≤ (evalParamsOf x).K ∧ bq.b ≤ fastLen x) := by
  have hdom := fastLen_dom x
  refine ⟨?_, fun k t v hm => ?_, fun k bq hm => ?_⟩
  · simp only [betaCombOf, List.length_append, List.length_zipWith, List.length_map,
      List.length_range, min_self, (sortedABktOf_bounds x).1]
    have h1 := hdom.lTot_mul_N₁_le
    have h2 := hdom.lTot_mul_N₂_le
    omega
  · rcases List.mem_append.mp hm with h1 | h2
    · obtain ⟨_, _, _, _, heq⟩ := List.exists_of_mem_zipWith h1
      exact absurd (Prod.mk.inj heq).2 (by simp)
    · obtain ⟨r, hr, heq⟩ := List.mem_map.mp h2
      have hp := Prod.mk.inj (Sum.inl.inj (Prod.mk.inj heq).2)
      rw [← hp.1, ← hp.2]
      exact ⟨((sortedAOf_bounds x).2 r.1 ((sortedABktOf_bounds x).2 r hr).1).1,
        Nat.add_le_add_right ((sortedABktOf_bounds x).2 r hr).2.1 1⟩
  · rcases List.mem_append.mp hm with h1 | h2
    · obtain ⟨e, he, idx, hidx, heq⟩ := List.exists_of_mem_zipWith h1
      have hbq := (Sum.inr.inj (Prod.mk.inj heq).2).symm
      have he' : e ∈ ltfMetaFrom 0 x.gates ∨ e = defaultLtfEntry := by
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp he
        exact List.getD_mem_or _ _ _
      obtain ⟨hjm, hrm, _, _⟩ := ltfEntry_bounds x he'
      rw [hbq]
      refine ⟨(Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact List.mem_range.mp hidx)).le.trans
        hdom.lTot_le, hjm, hrm,
        (Nat.mod_lt idx (evalParams_N2_pos x)).le.trans hdom.N₂_le⟩
    · obtain ⟨_, _, heq⟩ := List.mem_map.mp h2
      exact absurd (Prod.mk.inj heq).2 (by simp)

private theorem betaCombOf_enc_le (x : SymAndThrInstance) :
    ∀ item ∈ betaCombOf x,
      (encProd encBits (encSum (encProd encNat encNat) encBetaQuery) item).length ≤
        28 * (fastWidth x + 1) := by
  intro item hi
  have hns : (x.n + 1).size ≤ x.n + 1 := Nat.size_le_self _
  have hLs := Nat.size_le_size (fastLen_dom x).lTot_le
  rcases List.mem_append.mp hi with h1 | h2
  · obtain ⟨e, he, idx, hidx, rfl⟩ := List.exists_of_mem_zipWith h1
    have hbq := (betaCombOf_mem_bounds x).2.2 _ _ (List.mem_append_left _ h1)
    dsimp only at hbq
    have hts : (encNat (idx / (evalParamsOf x).N₂)).length ≤ fastWidth x := by
      rw [length_encNat_eq_size]
      have := Nat.size_le_size hbq.1
      dsimp only [fastWidth]
      omega
    have hjs : (encNat e.j).length ≤ fastWidth x := by
      rw [length_encNat_eq_size]
      have := Nat.size_le_size hbq.2.1
      dsimp only [fastWidth]
      omega
    have hbs : (encNat (idx % (evalParamsOf x).N₂)).length ≤ fastWidth x := by
      rw [length_encNat_eq_size]
      have := Nat.size_le_size hbq.2.2.2
      dsimp only [fastWidth]
      omega
    have hrm' : e.r ≤ fastWidth x := by have := hbq.2.2.1; dsimp only [fastWidth]; omega
    have hk1 : (keyBits ((evalParamsOf x).W + ((evalParamsOf x).n + 1).size)
        (evalHalfLo (evalParamsOf x).n₂ e.ltf (idx % (evalParamsOf x).N₂))).length ≤
        2 * fastWidth x + 2 := by
      rw [length_keyBits]
      dsimp only [evalParamsOf, fastWidth]
      omega
    have hk2 : (lowBits (evalParamsOf x).lTot.size (idx / (evalParamsOf x).N₂)).length ≤
        fastWidth x := by
      rw [length_lowBits]
      dsimp only [fastWidth]
      omega
    enc_len [encBetaQuery_apply, encBetaQueryFields, encUnary_apply, List.length_replicate]
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp h2
    have hdl := (betaCombOf_mem_bounds x).2.1 _ _ _ (List.mem_append_right _ h2)
    have hts : (encNat r.1.t).length ≤ fastWidth x := by
      rw [length_encNat_eq_size]
      have := Nat.size_le_size hdl.1
      dsimp only [fastWidth]
      omega
    have h2s : (encNat (r.2 + 1)).length ≤ fastWidth x + 1 := by
      have := encNat_le_fastLen_size_add_one x hdl.2
      dsimp only [fastWidth]
      omega
    have hk1 : (keyBits ((evalParamsOf x).W + ((evalParamsOf x).n + 1).size) r.1.u).length ≤
        2 * fastWidth x + 2 := by
      rw [length_keyBits]
      dsimp only [evalParamsOf, fastWidth]
      omega
    have hk2 : (lowBits (evalParamsOf x).lTot.size r.1.t).length ≤ fastWidth x := by
      rw [length_lowBits]
      dsimp only [fastWidth]
      omega
    enc_len

private theorem betaRawOf_bounds (x : SymAndThrInstance) :
    (betaRawOf x).length ≤ 2 * fastLen x ∧
    ∀ r ∈ betaRawOf x, r.1.t ≤ fastLen x ∧ r.1.j ≤ fastLen x ∧ r.1.r ≤ (evalParamsOf x).K ∧
      r.1.b ≤ fastLen x ∧ r.2 ≤ fastLen x + 1 ∧
      (encProd encBetaQuery encNat r).length ≤ 16 * (fastWidth x + 1) := by
  have hlen : (betaRawOf x).length ≤ 2 * fastLen x :=
    (betaScan_bounds (0, 0) _).2.1.trans
      ((perm_radixSortLSB _ _).length_eq.le.trans (betaCombOf_mem_bounds x).1)
  refine ⟨hlen, fun r hr => ?_⟩
  obtain ⟨⟨k, hk⟩, h2⟩ := (betaScan_bounds (0, 0) _).2.2.2.2 r hr
  obtain ⟨ht_le, hjm, hrm, hb_le⟩ :=
    (betaCombOf_mem_bounds x).2.2 k r.1 ((perm_radixSortLSB _ _).mem_iff.mp hk)
  have hr2 : r.2 ≤ fastLen x + 1 := by
    rcases h2 with h0 | h0 | ⟨k', t', ht'⟩
    · omega
    · omega
    · exact ((betaCombOf_mem_bounds x).2.1 k' t' r.2 ((perm_radixSortLSB _ _).mem_iff.mp ht')).2
  refine ⟨ht_le, hjm, hrm, hb_le, hr2, ?_⟩
  have hts : (encNat r.1.t).length ≤ fastWidth x := by
    rw [length_encNat_eq_size]
    have := Nat.size_le_size ht_le
    dsimp only [fastWidth]; omega
  have hjs : (encNat r.1.j).length ≤ fastWidth x := by
    rw [length_encNat_eq_size]
    have := Nat.size_le_size hjm
    dsimp only [fastWidth]; omega
  have hbs : (encNat r.1.b).length ≤ fastWidth x := by
    rw [length_encNat_eq_size]
    have := Nat.size_le_size hb_le
    dsimp only [fastWidth]; omega
  have hrm' : r.1.r ≤ fastWidth x := by dsimp only [fastWidth]; omega
  have hr2' : (encNat r.2).length ≤ fastWidth x + 1 := by
    have := encNat_le_fastLen_size_add_one x hr2
    dsimp only [fastWidth]; omega
  enc_len [encBetaQuery_apply, encBetaQueryFields, encUnary_apply, List.length_replicate]

private theorem box_betaCombOf :
    ∃ d, ComputableInOWithOutput betaCombOf encSymAndThrInstance
      (encRadixList (encSum (encProd encNat encNat) encBetaQuery)) (fastBox d) (fastBox d) := by
  obtain ⟨dp, hP⟩ := box_evalParamsOf
  obtain ⟨dsb, hsb⟩ := box_sortedABktOf
  let encQ := encProd encEvalParams (encProd encLtfEntry encNat)
  let encOut := encProd encBits (encSum (encProd encNat encNat) encBetaQuery)
  have hlo : ComputableInPolyTime (fun q : EvalParams × (LtfEntry × ℕ) =>
      evalHalfLo q.1.n₂ q.2.1.ltf (q.2.2 % q.1.N₂)) encQ encIntBin :=
    polyTime_evalHalfLo.comp (by polytime : ComputableInPolyTime
      (fun q : EvalParams × (LtfEntry × ℕ) => ((q.1.n₂, q.2.1.ltf), q.2.2 % q.1.N₂)) encQ
      (encProd (encProd encUnary encIntLTFCode) encNat))
  have hkbQ := polyTime_keyBitsOf hlo
  have hbq : ComputableInPolyTime (fun q : EvalParams × (LtfEntry × ℕ) =>
      (⟨q.2.2 / q.1.N₂, q.2.1.j, q.2.1.r, q.2.2 % q.1.N₂⟩ : BetaQuery)) encQ encBetaQuery :=
    encBetaQuery_mk_polyTime (by polytime) (encLtfEntry_j_polyTime ((fst _ _).comp (snd _ _)))
      (encLtfEntry_r_polyTime ((fst _ _).comp (snd _ _))) (by polytime)
  have hqf : ComputableInPolyTime (fun q : EvalParams × (LtfEntry × ℕ) =>
      (false :: (keyBits (q.1.W + (q.1.n + 1).size)
          (evalHalfLo q.1.n₂ q.2.1.ltf (q.2.2 % q.1.N₂)) ++ lowBits q.1.lTot.size (q.2.2 / q.1.N₂)),
        (Sum.inr ⟨q.2.2 / q.1.N₂, q.2.1.j, q.2.1.r, q.2.2 % q.1.N₂⟩ : (ℕ × ℕ) ⊕ BetaQuery)))
      encQ encOut :=
    (bitsAppend (const [false]) (by polytime)).prod (by polytime)
  obtain ⟨dq, hq⟩ := box_zipLtfRange (by polytime : ComputableInPolyTime EvalParams.N₂
      encEvalParams encNat) hqf fun x => (fastLen_dom x).lTot_mul_N₂_le
  let encD := encProd encEvalParams (encProd encAItem encNat)
  have hkbD := polyTime_keyBitsOf (by polytime : ComputableInPolyTime
    (fun q : EvalParams × (AItem × ℕ) => q.2.1.u) encD encIntBin)
  have hdf : ComputableInPolyTime (fun q : EvalParams × (AItem × ℕ) =>
      (true :: (keyBits (q.1.W + (q.1.n + 1).size) q.2.1.u ++ lowBits q.1.lTot.size q.2.1.t),
        (Sum.inl (q.2.1.t, q.2.2 + 1) : (ℕ × ℕ) ⊕ BetaQuery))) encD encOut :=
    (bitsAppend (const [true]) (by polytime)).prod (by polytime)
  obtain ⟨dd, hd⟩ := computableInO_streamMapWith_box hP hsb hdf box_evalParams_sz
    ⟨1, fun x => by
      dsimp only
      rw [(sortedABktOf_bounds x).1]
      have := (fastLen_dom x).lTot_mul_N₁_le
      omega⟩
    ⟨36, fun x q hq => ((sortedABktOf_bounds x).2 q hq).2.2⟩
  exact ⟨max dq dd, computableInO_append_box hq hd⟩

private theorem box_betaRawOf :
    ∃ d,
      ComputableInOWithOutput betaRawOf encSymAndThrInstance (encList (encProd encBetaQuery encNat))
      (fastBox d) (fastBox d) := by
  obtain ⟨dc, hc⟩ := box_betaCombOf
  obtain ⟨db, hb⟩ := box_evalShiftBits 1
  have hcomb_len : (fun x => (betaCombOf x).length) ≼ fastLen :=
    ⟨2, fun x => (betaCombOf_mem_bounds x).1.trans (by omega)⟩
  obtain ⟨drs, _, hrs⟩ := computableInO_radixSortLSB_box hb hc (BigOLe.refl _)
    (evalShiftBits_bigO 1) hcomb_len ⟨28, betaCombOf_enc_le⟩
  let encVal := encSum (encProd encNat encNat) encBetaQuery
  let encIt := encProd encBits encVal
  let encSt := encProd encNat encNat
  have hmax : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × (List Bool × ((ℕ × ℕ) ⊕ BetaQuery))) × (ℕ × ℕ) => max p.1.1.2 p.2.2)
      (encProd (encProd encSt encIt) encSt) encNat := binary_max' (by polytime) (by polytime)
  have hnext : ComputableInPolyTime (fun q : (ℕ × ℕ) × (List Bool × ((ℕ × ℕ) ⊕ BetaQuery)) =>
      betaStep q.1 q.2) (encProd encSt encIt) encSt :=
    (sumElimWithInput
      (left := fun q (x : ℕ × ℕ) => (x.1, if x.1 = q.1.1 then max q.1.2 x.2 else x.2))
      (right := fun q (bq : BetaQuery) => (bq.t, if bq.t = q.1.1 then q.1.2 else 0))
      ((snd encBits encVal).comp (snd encSt _)) (by polytime) (by polytime)
    ).of_enc_eq fun ⟨_, ⟨_, v⟩⟩ => by dsimp only [encSt]; cases v <;> simp [betaStep, beq_iff_eq]
  have hemit : ComputableInPolyTime (fun q : (ℕ × ℕ) × (List Bool × ((ℕ × ℕ) ⊕ BetaQuery)) =>
      q.2.2.elim (fun _ => []) fun bq => [(bq, if bq.t == q.1.1 then q.1.2 else 0)])
      (encProd encSt encIt) (encList (encProd encBetaQuery encNat)) :=
    (sumElimWithInput
      (left := fun _ (_ : ℕ × ℕ) => ([] : List (BetaQuery × ℕ)))
      (right := fun q (bq : BetaQuery) => [(bq, if bq.t = q.1.1 then q.1.2 else 0)])
      ((snd encBits encVal).comp (snd encSt _)) (const []) (by polytime)
    ).of_enc_eq fun ⟨_, ⟨_, v⟩⟩ => by cases v <;> simp [beq_iff_eq]
  exact computableInO_streamFold_emit_box (computableInO_const_box 1 ((0 : ℕ), (0 : ℕ))) hrs
    hnext hemit
    (fun x => by
      dsimp only [betaRawOf, buildBetaRaw]
      rw [Nat.add_comm 1]
      exact (betaScan_bounds (0, 0) _).1)
    ((BigOLe.of_le fun x => (perm_radixSortLSB _ _).length_eq.le).trans hcomb_len)
    ⟨10, fun x j hj => by
      set L := radixSortLSB
        ((evalParamsOf x).W + ((evalParamsOf x).n + 1).size + 1 + (evalParamsOf x).lTot.size + 1)
        (betaCombOf x)
      have hs1 : (encNat (streamState (0, 0) (fun q => betaStep q.1 q.2) L j).1).length ≤
          (fastLen x).size := by
        rcases (betaScan_bounds (0, 0) L).2.2.1 j hj with h0 | ⟨k, v, hv⟩ | ⟨k, bq, hq', ht'⟩
        · simp [h0, encNat_apply]
        · simpa only [length_encNat_eq_size] using Nat.size_le_size
            ((betaCombOf_mem_bounds x).2.1 k _ v ((perm_radixSortLSB _ _).mem_iff.mp hv)).1
        · simpa only [ht', length_encNat_eq_size] using Nat.size_le_size
            ((betaCombOf_mem_bounds x).2.2 k bq ((perm_radixSortLSB _ _).mem_iff.mp hq')).1
      have hs2 : (encNat (streamState (0, 0) (fun q => betaStep q.1 q.2) L j).2).length ≤
          (fastLen x).size + 1 := by
        rcases (betaScan_bounds (0, 0) L).2.2.2.1 j hj with h0 | h0 | ⟨k, t, ht'⟩
        · simp [h0, encNat_apply]
        · simp [h0, encNat_apply]
        · exact encNat_le_fastLen_size_add_one x
            ((betaCombOf_mem_bounds x).2.1 k t _ ((perm_radixSortLSB _ _).mem_iff.mp ht')).2
      dsimp only [encSt, fastWidth]
      rw [length_encProd]
      omega⟩
    ⟨28, fun x item hi => betaCombOf_enc_le x item ((perm_radixSortLSB _ _).mem_iff.mp hi)⟩
    ⟨2, fun x => (betaRawOf_bounds x).1.trans (by omega)⟩
    ⟨16, fun x r hr => ((betaRawOf_bounds x).2 r hr).2.2.2.2.2⟩

theorem box_betaTableOf :
    ∃ d, ComputableInOWithOutput betaTableOf encSymAndThrInstance (encList encNat)
      (fastBox d) (fastBox d) := by
  obtain ⟨dp, hP⟩ := box_evalParamsOf
  obtain ⟨dbr, hbr⟩ := box_betaRawOf
  have hLN2_le (x : SymAndThrInstance) :
      (evalParamsOf x).lTot * (evalParamsOf x).N₂ ≤ fastLen x :=
    (fastLen_dom x).lTot_mul_N₂_le
  obtain ⟨dLN2, hLN2⟩ := box_poly hP (by polytime : ComputableInPolyTime
    (fun p : EvalParams => p.lTot * p.N₂) encEvalParams encNat) box_evalParams_sz
  obtain ⟨db, hb⟩ := box_poly hLN2 (unary_to_binary.comp binary_size)
    (encNat_le_fastWidth hLN2_le)
  obtain ⟨dr, hr⟩ := box_listRange_le hLN2 hLN2_le
  obtain ⟨dd, hd⟩ := computableInO_streamMapWith_box hP hbr
    (by polytime : ComputableInPolyTime (fun q : EvalParams × (BetaQuery × ℕ) =>
      (q.2.1.t * q.1.N₂ + q.2.1.b, q.2.2))
      (encProd encEvalParams (encProd encBetaQuery encNat)) (encProd encNat encNat))
    box_evalParams_sz ⟨2, fun x => (betaRawOf_bounds x).1.trans (by omega)⟩
    ⟨16, fun x r hr => ((betaRawOf_bounds x).2 r hr).2.2.2.2.2⟩
  exact computableInO_gatherByKey_box 0 hb hd hr fastLen_size_bigO
    ⟨1, fun x => by dsimp only; have := Nat.size_le_size (hLN2_le x); dsimp only [fastWidth]; omega⟩
    ⟨2, fun x => by dsimp only; rw [List.length_map]; exact (betaRawOf_bounds x).1.trans (by omega)⟩
    (range_len_bigO hLN2_le)
    ⟨4, fun x q hq => by
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
      obtain ⟨ht, _, _, hb, hr2, _⟩ := (betaRawOf_bounds x).2 r hr
      have hk := encNat_mul_add_le_fastWidth x ht (fastLen_dom x).N₂_le hb
      have hv := encNat_le_fastLen_size_add_one x hr2
      dsimp only [fastWidth]
      exact ⟨by omega, by omega⟩⟩
    ⟨1, encNat_mem_range_le hLN2_le⟩

theorem box_betaVecTableOf :
    ∃ d, ComputableInOWithOutput betaVecTableOf encSymAndThrInstance (encList (encList encNat))
      (fastBox d) (fastBox d) := by
  obtain ⟨dp, hP⟩ := box_evalParamsOf
  obtain ⟨dbr, hbr⟩ := box_betaRawOf
  obtain ⟨dMN2, hMN2⟩ := box_poly hP (by polytime : ComputableInPolyTime
    (fun p : EvalParams => p.M * p.N₂) encEvalParams encNat) box_evalParams_sz
  have hK := encEvalParams_K_inO.comp_linear hP
  obtain ⟨di, hi⟩ := computableInO_streamMapWith_box hP hbr
    (by polytime : ComputableInPolyTime (fun q : EvalParams × (BetaQuery × ℕ) =>
      (q.2.1.j * q.1.N₂ + q.2.1.b, (q.2.1.r, q.2.2)))
      (encProd encEvalParams (encProd encBetaQuery encNat))
      (encProd encNat (encProd encNat encNat)))
    box_evalParams_sz ⟨2, fun x => (betaRawOf_bounds x).1.trans (by omega)⟩
    ⟨16, fun x r hr => ((betaRawOf_bounds x).2 r hr).2.2.2.2.2⟩
  exact box_collectGrouped hMN2 hK hi
    ⟨1, fun x => by dsimp only; have := (fastLen_dom x).M_mul_N₂_le; omega⟩
    (fun _ => le_rfl)
    ⟨2, fun x => by dsimp only; rw [List.length_map]; exact (betaRawOf_bounds x).1.trans (by omega)⟩
    ⟨4, fun x q hq => by
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
      obtain ⟨_, hj, hr', hb, hr2, _⟩ := (betaRawOf_bounds x).2 r hr
      have hdom := fastLen_dom x
      have h1 := encNat_mul_add_le_fastWidth x hj hdom.N₂_le hb
      have h2 : (encNat r.1.r).length ≤ (fastLen x).size := by
        rw [length_encNat_eq_size]
        exact Nat.size_le_size (hr'.trans hdom.K_le)
      have h3 := encNat_le_fastLen_size_add_one x hr2
      dsimp only [fastWidth]
      exact ⟨by omega, by omega, by omega⟩⟩

theorem box_bktVecTableOf :
    ∃ d, ComputableInOWithOutput bktVecTableOf encSymAndThrInstance (encList (encList encNat))
      (fastBox d) (fastBox d) := by
  obtain ⟨dp, hP⟩ := box_evalParamsOf
  obtain ⟨dsb, hsb⟩ := box_sortedABktOf
  obtain ⟨dN1M, hN1M⟩ := box_poly hP (by polytime : ComputableInPolyTime
    (fun p : EvalParams => p.N₁ * p.M) encEvalParams encNat) box_evalParams_sz
  have hK := encEvalParams_K_inO.comp_linear hP
  obtain ⟨di, hi⟩ := computableInO_streamMapWith_box hP hsb
    (by polytime : ComputableInPolyTime (fun q : EvalParams × (AItem × ℕ) =>
      (q.2.1.a * q.1.M + q.2.1.j, (q.2.1.r, q.2.2)))
      (encProd encEvalParams (encProd encAItem encNat))
      (encProd encNat (encProd encNat encNat)))
    box_evalParams_sz ⟨1, fun x => by
      dsimp only
      rw [(sortedABktOf_bounds x).1]
      have := (fastLen_dom x).lTot_mul_N₁_le
      omega⟩
    ⟨36, fun x q hq => ((sortedABktOf_bounds x).2 q hq).2.2⟩
  exact box_collectGrouped hN1M hK hi
    ⟨1, fun x => by dsimp only; have := (fastLen_dom x).N₁_mul_M_le; omega⟩
    (fun _ => le_rfl)
    ⟨1, fun x => by
      dsimp only
      rw [List.length_map, (sortedABktOf_bounds x).1]
      have := (fastLen_dom x).lTot_mul_N₁_le
      omega⟩
    ⟨4, fun x q hq => by
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hq
      obtain ⟨hu1, hu2, _⟩ := (sortedABktOf_bounds x).2 u hu
      obtain ⟨_, hj, hr', ha, _, _⟩ := (sortedAOf_bounds x).2 u.1 hu1
      have hdom := fastLen_dom x
      have h1 := encNat_mul_add_le_fastWidth x ha hdom.M_le hj
      have h2 : (encNat u.1.r).length ≤ (fastLen x).size := by
        rw [length_encNat_eq_size]
        exact Nat.size_le_size (hr'.trans hdom.K_le)
      have h3 : (encNat u.2).length ≤ (fastLen x).size + 1 := by
        rw [length_encNat_eq_size]
        exact (Nat.size_le_size hu2).trans (Nat.le_succ _)
      dsimp only [fastWidth]
      exact ⟨by omega, by omega, by omega⟩⟩

theorem vecTable_bounds (x : SymAndThrInstance) :
    ((betaVecTableOf x).length ≤ 3 * fastLen x ∧
      ∀ v ∈ betaVecTableOf x, v.length ≤ (evalParamsOf x).K ∧
        (∀ u ∈ v, u ≤ fastLen x + 1) ∧ (encList encNat v).length ≤ 6 * (fastWidth x + 1)) ∧
    ((bktVecTableOf x).length ≤ 3 * fastLen x ∧
      ∀ v ∈ bktVecTableOf x, v.length ≤ (evalParamsOf x).K ∧
        (∀ u ∈ v, u ≤ fastLen x + 1) ∧ (encList encNat v).length ≤ 6 * (fastWidth x + 1)) := by
  have haux {N : ℕ} {items : List (ℕ × ℕ × ℕ)} (hN : N ≤ fastLen x)
      (hI : items.length ≤ 2 * fastLen x) (hV : ∀ p ∈ items, p.2.2 ≤ fastLen x + 1) :
      (collectGrouped N (evalParamsOf x).K items).length ≤ 3 * fastLen x ∧
      ∀ v ∈ collectGrouped N (evalParamsOf x).K items,
        v.length ≤ (evalParamsOf x).K ∧ (∀ u ∈ v, u ≤ fastLen x + 1) ∧
        (encList encNat v).length ≤ 6 * (fastWidth x + 1) := by
    have hlen : (collectGrouped N (evalParamsOf x).K items).length ≤ 3 * fastLen x := by
      refine (collectScan_bounds (evalParamsOf x).K [] _).2.1.trans ?_
      rw [(perm_radixSortLSB _ _).length_eq]; simp; omega
    refine ⟨hlen, fun v hv => ?_⟩
    obtain ⟨hvl, hvm⟩ := (collectScan_bounds (evalParamsOf x).K [] _).2.2.2 v hv
    simp only [List.length_nil, Nat.zero_max, List.not_mem_nil, false_or] at hvl hvm
    have huv : ∀ u ∈ v, u ≤ fastLen x + 1 := fun u hu => by
      obtain ⟨k, hk⟩ := hvm u hu
      rcases List.mem_append.mp ((perm_radixSortLSB _ _).mem_iff.mp hk) with h1 | h2
      · obtain ⟨p, hp, hpeq⟩ := List.mem_map.mp h1
        exact (Sum.inl.inj (Prod.mk.inj hpeq).2) ▸ hV p hp
      · obtain ⟨_, _, hpeq⟩ := List.mem_map.mp h2; exact absurd (Prod.mk.inj hpeq).2 (by simp)
    have hel : ∀ u ∈ v, (encNat u).length ≤ (fastLen x).size + 1 := fun u hu =>
      encNat_le_fastLen_size_add_one x (huv u hu)
    have h1 := length_encList_le_mul encNat hvl hel
    have h2 : (evalParamsOf x).K * (2 * ((fastLen x).size + 1) + 1) =
        2 * ((evalParamsOf x).K * (fastLen x).size) + 3 * (evalParamsOf x).K := by ring
    rw [h2] at h1
    exact ⟨hvl, huv, by dsimp only [fastWidth]; nlinarith⟩
  have hdom := fastLen_dom x
  refine ⟨haux hdom.M_mul_N₂_le
      (by rw [List.length_map]; exact (betaRawOf_bounds x).1)
      (fun p hp => by
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hp; exact ((betaRawOf_bounds x).2 r hr).2.2.2.2.1),
    haux hdom.N₁_mul_M_le
      (by rw [List.length_map, (sortedABktOf_bounds x).1]
          have := hdom.lTot_mul_N₁_le; omega)
      (fun p hp => by
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hp
        exact (((sortedABktOf_bounds x).2 u hu).2.1).trans (Nat.le_succ _))⟩

end Cslib.Circuits.Boolean.SymAnd.ThrEval
