/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Interactive.GKR.Uniform
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
public import CslibFrontier.Foundations.Data.BitString.List.Binary
import CslibFrontier.Foundations.Data.BitString.WeightedEnumeration
import Mathlib.Data.List.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Streaming.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString.BinaryWord
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Tactic.RealizePPT

/-!
# Streaming evaluation of a GKR input or output table

The coefficient at address `i` contributes its value times the multilinear indicator at
`binaryWord k i`. Coefficients beyond the Boolean cube are ignored, and omitted coefficients
have value zero. The scan consumes delimited low-bit-first binary representations, reducing as
it advances even within one long coefficient. The framing combinators may copy the table during
setup, which the time and workspace bounds charge.
-/

public section

namespace Cslib.Interactive.GKR

open Cslib.BitString Cslib.Complexity Turing.MultiTapeTM

/-- Interpret a list of field-element representatives `vals` as a Boolean-cube table
`(Fin k → Bool) → ZMod p`, reading index `binaryValue (List.ofFn a)` and defaulting to `0`. -/
@[expose]
def tableFn (p k : ℕ) (vals : List ℕ) (a : Fin k → Bool) : ZMod p :=
  ((vals.getD (binaryValue (List.ofFn a)) 0 : ℕ) : ZMod p)

/-- Evaluate the zero-padded coefficient table at the zero-padded point `r`. For `p ≠ 0` the
result is the canonical representative of its multilinear extension in `ZMod p`
(`natCast_evalTableMLEMod`). For `p = 0` the evaluator returns the sentinel `0`.
Only addresses below both `vals.length` and `2 ^ k` contribute. -/
@[expose] def evalTableMLEMod (p k : ℕ) (vals r : List ℕ) : ℕ :=
  if p = 0 then 0
  else
    ((List.range vals.length).map fun idx =>
      if decide (idx.bits.length ≤ k) then
        let w := binaryWord k idx
        let basis := evalIndicatorMod p w r
        ((vals.getD idx 0 % p) * basis) % p
      else 0).sum % p

/-- For positive modulus the evaluator returns the canonical residue below the modulus. -/
theorem evalTableMLEMod_lt {p : ℕ} (hp : 0 < p) (k : ℕ) (vals r : List ℕ) :
    evalTableMLEMod p k vals r < p := by
  simp only [evalTableMLEMod, hp.ne', ↓reduceIte]
  exact Nat.mod_lt _ hp

/-- At nonzero modulus the sparse evaluator represents the value of the multilinear extension
of the zero-padded Boolean-cube table. -/
theorem natCast_evalTableMLEMod {p : ℕ} [NeZero p] (k : ℕ) (vals r : List ℕ) :
    ((evalTableMLEMod p k vals r : ℕ) : ZMod p) =
      MvPolynomial.eval (vecOfList p k r) (multilinearExtension (tableFn p k vals)) := by
  simp only [evalTableMLEMod, NeZero.ne p, ↓reduceIte, ZMod.natCast_mod]
  rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range, Nat.cast_sum]
  let term (idx : ℕ) : ZMod p :=
    (vals.getD idx 0 : ℕ) * (evalIndicatorMod p (binaryWord k idx) r : ZMod p)
  have hcast (idx : ℕ) :
      (((if decide (idx.bits.length ≤ k) then
          (vals.getD idx 0 % p * evalIndicatorMod p (binaryWord k idx) r) % p
        else 0 : ℕ) : ZMod p)) = if idx < 2 ^ k then term idx else 0 := by
    have hltIff : idx.bits.length ≤ k ↔ idx < 2 ^ k := by
      rw [Nat.size_eq_bits_len, Nat.size_le]
    by_cases h : idx < 2 ^ k <;>
      simp [hltIff, h, term, ZMod.natCast_mod]
  simp_rw [hcast]
  have hsum : (∑ idx ∈ Finset.range vals.length, if idx < 2 ^ k then term idx else 0) =
      ∑ idx ∈ Finset.range (2 ^ k), term idx := by
    have hmin : ∀ m, (∑ idx ∈ Finset.range m, if idx < 2 ^ k then term idx else 0) =
        ∑ idx ∈ (Finset.range m).filter (· < 2 ^ k), term idx := fun m => by
      rw [Finset.sum_filter]
    rw [hmin]
    have hflt : (Finset.range vals.length).filter (· < 2 ^ k) =
        Finset.range (min vals.length (2 ^ k)) := by
      ext idx
      simp only [Finset.mem_filter, Finset.mem_range, Nat.lt_min]
    rw [hflt]
    by_cases hle : vals.length ≤ 2 ^ k
    · rw [Nat.min_eq_left hle, ← Finset.sum_range_add_sum_Ico term hle]
      have hzero : ∑ idx ∈ Finset.Ico vals.length (2 ^ k), term idx = 0 :=
        Finset.sum_eq_zero fun idx hidx => by
          have hi : vals.length ≤ idx := (Finset.mem_Ico.mp hidx).1
          simp [term, List.getD_eq_getElem?_getD, List.getElem?_eq_none hi]
      rw [hzero, add_zero]
    · have hge : 2 ^ k ≤ vals.length := le_of_not_ge hle
      rw [Nat.min_eq_right hge]
  let weight (w : List Bool) : ZMod p :=
    (vals.getD (binaryValue w) 0 : ℕ) * (evalIndicatorMod p w r : ZMod p)
  have hterm (idx : ℕ) : term idx = weight (binaryWord k idx) := by
    simp [term, weight, binaryValue_binaryWord]
  simp_rw [hsum, hterm]
  rw [sum_binaryWord, eval_multilinearExtension_eq_sum]
  simp only [weight, tableFn, natCast_evalIndicatorMod]

/-- Parameters of a sparse table evaluation. Missing coordinates have value zero. -/
structure TablePoint where
  /-- Binary modulus. -/
  modulus : ℕ
  /-- Number of address bits. -/
  width : ℕ
  /-- Coordinates from the most significant address bit to the least significant. -/
  point : List ℕ

/-- The binary modulus, unary width, and list of delimited binary coordinates, in that order. -/
enc_structure encTablePoint : TablePoint where
  modulus : encNat, width : encUnary, point : encNatList

namespace TablePoint

private def basis (q : TablePoint) (i : ℕ) : ℕ :=
  if i < 2 ^ q.width then evalIndicatorMod q.modulus (binaryWord q.width i) q.point else 0

private structure Scan where
  params : TablePoint
  address : ℕ
  total : ℕ
  weight : ℕ
  payload : Bool

private enc_structure encScan : Scan where
  params : encTablePoint, address : encNat, total : encNat, weight : encNat, payload : encBool

private def boundary (q : TablePoint) (i v : ℕ) : Scan :=
  ⟨q, min i (2 ^ q.width), v, if q.modulus = 0 then 0 else q.basis i, false⟩

private def step (s : Scan) (b : Bool) : Scan :=
  if s.params.modulus = 0 then s
  else if s.payload then
    { s with total := (s.total + if b then s.weight else 0) % s.params.modulus,
             weight := (2 * s.weight) % s.params.modulus, payload := false }
  else if b then {s with payload := true}
  else boundary s.params (s.address + 1) (s.total % s.params.modulus)

private theorem boundary_cap (q : TablePoint) (i v : ℕ) :
    boundary q (min i (2 ^ q.width) + 1) v = boundary q (i + 1) v := by
  by_cases h : i ≤ 2 ^ q.width
  · rw [Nat.min_eq_left h]
  · have h' : 2 ^ q.width ≤ i := by omega
    simp [boundary, basis, Nat.min_eq_right h', Nat.min_eq_right (by omega : 2 ^ q.width ≤ i + 1),
      show ¬ i + 1 < 2 ^ q.width by omega]

private theorem fold_frame (q : TablePoint) (hp : q.modulus ≠ 0) (i v w : ℕ) (bits : List Bool) :
    ((Cslib.Encoding.delimit bits).foldl step ⟨q, i, v, w, false⟩) =
      boundary q (i + 1) ((v + w * bits.foldr Nat.bit 0) % q.modulus) := by
  induction bits generalizing v w with
  | nil => simp [Cslib.Encoding.delimit, step, hp]
  | cons b bits ih =>
    change (true :: b :: Cslib.Encoding.delimit bits).foldl step _ = _
    simp only [List.foldl_cons, step, hp, Bool.false_eq_true, ite_false, ite_true,
      List.foldr_cons]
    rw [ih]
    congr 1
    rw [Nat.bit_val, Nat.mod_add_mod]
    rw [Nat.add_mod _ (_ % _ * _) _, Nat.mod_mul_mod, ← Nat.add_mod]
    cases b <;> simp <;> congr 1 <;> ring

private theorem fold_coeff (q : TablePoint) (hp : q.modulus ≠ 0) (i v a : ℕ) :
    (Cslib.Encoding.delimit (encNat a)).foldl step (boundary q i v) =
      boundary q (i + 1) ((v + q.basis i * a) % q.modulus) := by
  simp only [boundary, hp, ↓reduceIte, encNat_apply]
  rw [fold_frame q hp, Nat.foldr_bit_bits, boundary_cap]
  simp [boundary, hp]

private theorem eval_append (q : TablePoint) (hp : q.modulus ≠ 0) (xs : List ℕ) (a : ℕ) :
    evalTableMLEMod q.modulus q.width (xs ++ [a]) q.point =
      (evalTableMLEMod q.modulus q.width xs q.point + q.basis xs.length * a) % q.modulus := by
  let term (l : List ℕ) (i : ℕ) :=
    if decide (i.bits.length ≤ q.width) then
      (l.getD i 0 % q.modulus * evalIndicatorMod q.modulus (binaryWord q.width i) q.point) %
        q.modulus else 0
  change (if q.modulus = 0 then 0 else
    ((List.range (xs ++ [a]).length).map (term (xs ++ [a]))).sum % q.modulus) = _
  simp only [hp, ↓reduceIte, List.length_append, List.length_singleton, List.range_succ,
    List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
  have h : (List.range xs.length).map (term (xs ++ [a])) = (List.range xs.length).map (term xs) :=
    List.map_congr_left fun j hj => by
      have hj' := List.mem_range.mp hj
      simp [term, List.getD_eq_getElem?_getD, List.getElem?_append_left hj']
  rw [h]
  simp only [evalTableMLEMod, hp, ↓reduceIte]
  change _ = (((List.range xs.length).map (term xs)).sum % q.modulus + q.basis xs.length * a)
      % q.modulus
  have hsz : xs.length.bits.length ≤ q.width ↔ xs.length < 2 ^ q.width := by
    rw [Nat.size_eq_bits_len, Nat.size_le]
  simp only [term, List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl _),
    Nat.sub_self, List.getElem?_cons_zero, Option.getD_some, hsz, basis]
  simp only [decide_eq_true_eq]
  by_cases h : xs.length < 2 ^ q.width
  · simp only [h, ↓reduceIte, Nat.mod_add_mod, Nat.add_mod_mod, Nat.mod_mul_mod]
    rw [Nat.mul_comm]
  · simp [h]

private theorem fold_table (q : TablePoint) (hp : q.modulus ≠ 0) (xs : List ℕ) :
    (encNatList xs).foldl step (boundary q 0 0) =
      boundary q xs.length (evalTableMLEMod q.modulus q.width xs q.point) := by
  induction xs using List.reverseRecOn with
  | nil => simp [encNatList, evalTableMLEMod, hp]
  | append_singleton xs a ih =>
    change ((xs ++ [a]).flatMap (Cslib.Encoding.delimit ∘ encNat)).foldl step _ = _
    rw [List.flatMap_append, List.foldl_append]
    simp only [List.flatMap_singleton, Function.comp_apply]
    change (Cslib.Encoding.delimit (encNat a)).foldl step ((encNatList xs).foldl step _) = _
    rw [ih, fold_coeff q hp, eval_append q hp]
    simp

private def normalize (q : TablePoint) : TablePoint :=
  { q with point := if q.modulus = 0 then [] else (q.point.take q.width).map (· % q.modulus) }

private theorem eval_normalize (q : TablePoint) (xs : List ℕ) :
    evalTableMLEMod q.modulus q.width xs q.normalize.point =
      evalTableMLEMod q.modulus q.width xs q.point := by
  by_cases hp : q.modulus = 0
  · simp [evalTableMLEMod, hp]
  unfold evalTableMLEMod
  congr 3
  apply List.map_congr_left
  intro i _
  by_cases hi : i.bits.length ≤ q.width
  · simp only [hi, decide_true, ↓reduceIte]
    congr 2
    have hlen := length_binaryWord (w := q.width) (a := i) (Nat.size_le.mp
      (by simpa only [Nat.size_eq_bits_len] using hi))
    simpa only [normalize, hp, ↓reduceIte, hlen] using
      evalIndicatorMod_take_map_mod q.modulus (binaryWord q.width i) q.point
  · simp [hi]

private theorem scan_eq (q : TablePoint) (xs : List ℕ) :
    ((encNatList xs).foldl step (boundary q.normalize 0 0)).total =
      evalTableMLEMod q.modulus q.width xs q.point := by
  by_cases hp : q.modulus = 0
  · have hn : q.normalize.modulus = 0 := hp
    rw [List.foldl_fixed' (fun b => by simp [step, boundary, hn])]
    simp [boundary, evalTableMLEMod, hp]
  · rw [fold_table q.normalize hp]
    exact eval_normalize q xs

open ComputableInPolyTime in
private theorem basis_pt {α : Type} {enc : α ↪ List Bool} {q : α → TablePoint} {i : α → ℕ}
    (hq : ComputableInPolyTime q enc encTablePoint) (hi : ComputableInPolyTime i enc encNat) :
    ComputableInPolyTime (fun x => (q x).basis (i x)) enc encNat := by
  have _ := @binaryWord_polyTime
  polytime [basis]

attribute [local fun_prop] basis_pt ComputableInPolyTime.binary_min'
  ComputableInPolyTime.binary_mod'

open ComputableInPolyTime in
private theorem boundary_pt {α : Type} {enc : α ↪ List Bool} {q : α → TablePoint} {i v : α → ℕ}
    (hq : ComputableInPolyTime q enc encTablePoint) (hi : ComputableInPolyTime i enc encNat)
    (hv : ComputableInPolyTime v enc encNat) :
    ComputableInPolyTime (fun x => boundary (q x) (i x) (v x)) enc encScan := by
  unfold boundary
  apply encScan_mk_polyTime _ _ _ _ _ <;> first | assumption | fun_prop

attribute [local fun_prop] boundary_pt

open ComputableInPolyTime in
private theorem step_pt : ComputableInPolyTime (fun p : Scan × Bool => step p.1 p.2)
    (encProd encScan encBool) encScan := by
  unfold step
  fun_prop

private theorem init_pt :
    ComputableInPolyTime (fun q => boundary (normalize q) 0 0) encTablePoint encScan := by
  realize_ppt [normalize]

private def Valid (q : TablePoint) (s : Scan) : Prop :=
  s.params = q ∧ s.address ≤ 2 ^ q.width ∧ s.total ≤ q.modulus ∧ s.weight ≤ q.modulus

private theorem valid_boundary (q : TablePoint) (i v : ℕ) (hv : v ≤ q.modulus) :
    Valid q (boundary q i v) := by
  refine ⟨rfl, min_le_right _ _, hv, ?_⟩
  simp only [boundary, basis]
  split_ifs with hp hi
  · exact Nat.zero_le _
  · exact (evalIndicatorMod_lt (Nat.pos_of_ne_zero hp) _ _).le
  · exact Nat.zero_le _

private theorem valid_step (q : TablePoint) {s : Scan} (hs : Valid q s) (b : Bool) :
    Valid q (step s b) := by
  obtain ⟨rfl, ha, ht, hw⟩ := hs
  unfold step
  split_ifs with hp hd hb <;> first
    | exact ⟨rfl, ha, ht, hw⟩
    | exact ⟨rfl, ha, (Nat.mod_lt _ (Nat.pos_of_ne_zero hp)).le,
        (Nat.mod_lt _ (Nat.pos_of_ne_zero hp)).le⟩
    | exact valid_boundary _ _ _ (Nat.mod_lt _ (Nat.pos_of_ne_zero hp)).le

private theorem size_valid (q : TablePoint) (s : Scan) (hs : Valid q.normalize s) :
    (encScan s).length + 1 ≤ (q.width + Nat.log2 q.modulus + 8) ^ 3 := by
  obtain ⟨hq, ha, ht, hw⟩ := hs
  have hlen : q.normalize.point.length ≤ q.width := by
    by_cases hp : q.modulus = 0 <;> simp [normalize, hp]
  have hcoord (a : ℕ) (ha : a ∈ q.normalize.point) : a ≤ q.modulus := by
    by_cases hp : q.modulus = 0
    · simp [normalize, hp] at ha
    · simp only [normalize, hp, ↓reduceIte, List.mem_map] at ha
      obtain ⟨b, _, rfl⟩ := ha
      exact (Nat.mod_lt _ (Nat.pos_of_ne_zero hp)).le
  have hpoint := (length_encList_le encNat q.normalize.point fun a ha =>
    length_encNat_le_log2 (hcoord a ha)).trans (Nat.mul_le_mul_right _ hlen)
  have haddr := length_encNat_le_of_lt_two_pow (a := s.address) (p := q.width + 1)
    (by change s.address ≤ 2 ^ q.width at ha; rw [pow_succ]; have := Nat.two_pow_pos q.width; omega)
  have htotal := length_encNat_le_log2 (show s.total ≤ q.modulus from ht)
  have hweight := length_encNat_le_log2 (show s.weight ≤ q.modulus from hw)
  have hp := length_encNat_le_log2 (le_refl q.modulus)
  simp only [encScan_apply, length_encProd, hq, encTablePoint_apply, encBool_apply,
    List.length_singleton, encUnary_apply, List.length_replicate]
  change 2 * (2 * (encNat q.modulus).length + 1 +
    (2 * q.width + 1 + (encNatList q.normalize.point).length)) + 1 +
    (2 * (encNat s.address).length + 1 + (2 * (encNat s.total).length + 1 +
      (2 * (encNat s.weight).length + 1 + 1))) + 1 ≤ _
  change (encNatList q.normalize.point).length ≤ _ at hpoint
  calc _ ≤ 4 * (q.width + Nat.log2 q.modulus + 8) ^ 2 := by nlinarith
       _ ≤ _ := by
         rw [pow_succ _ 2, Nat.mul_comm ((q.width + q.modulus.log2 + 8) ^ 2)]
         exact Nat.mul_le_mul_right _ (by omega)

end TablePoint

open TablePoint in
/-- An ordinary multi-tape machine evaluates a sparse table in time linear in the coefficient
stream for fixed parameters. Preprocessing is polynomial in the supplied parameters, including
oversized or extra coordinates. Thereafter the cost per input bit is polynomial only in the
width and binary modulus length. The framed parameters precede the coefficient list. -/
theorem exists_computableInO_evalTableMLEMod :
    ∃ e d, ComputableInOWithOutput
      (fun x : TablePoint × List ℕ => evalTableMLEMod x.1.modulus x.1.width x.2 x.1.point)
      (encProd encTablePoint encNatList) encNat
      (fun x => ((encTablePoint x.1).length + 1) ^ e +
        ((encNatList x.2).length + 1) * (x.1.width + Nat.log2 x.1.modulus + 8) ^ d)
      (fun x => ((encTablePoint x.1).length + 1) ^ e + (encNatList x.2).length +
        (x.1.width + Nat.log2 x.1.modulus + 8) ^ d) := by
  let D (p : Scan × List Bool) := listMax
    (fun i => (encScan ((p.2.take i).foldl step p.1)).length) (List.range (p.2.length + 1))
  obtain ⟨d, hscan⟩ := ComputableInOWithOutput.foldl_bits_pair_of_polyTime step_pt D
    (fun p i hi => le_listMax (f := fun j => (encScan ((p.2.take j).foldl step p.1)).length)
      (List.mem_range.mpr (Nat.lt_succ_of_le hi)))
  obtain ⟨e, _, hinit⟩ := init_pt.exists_degree
  have hinit' := hinit.inO.comp (ComputableInOWithOutput.fst encTablePoint encNatList)
  have htable := (ComputableInOWithOutput.snd encTablePoint encNatList).of_enc_eq
    (encC := encBits) (g := fun x : TablePoint × List ℕ => encNatList x.2) fun _ => rfl
  have hrun := encScan_total_inO.comp_linear (hscan.comp (hinit'.prod htable))
  have hD (q : TablePoint) (w : List Bool) :
      D (boundary q.normalize 0 0, w) + 1 ≤ (q.width + Nat.log2 q.modulus + 8) ^ 3 := by
    refine Nat.succ_le_of_lt ?_
    apply lt_of_le_of_lt (listMax_le (b := (q.width + Nat.log2 q.modulus + 8) ^ 3 - 1) ?_)
    · have : 0 < (q.width + Nat.log2 q.modulus + 8) ^ 3 := by positivity
      omega
    · intro i _
      have h := size_valid q _ ((w.take i).foldlRecOn step
        (valid_boundary q.normalize 0 0 (Nat.zero_le _)) (fun _ hs b _ => valid_step _ hs b))
      exact Nat.le_sub_of_add_le h
  have hm := hrun.of_enc_eq (g := fun x : TablePoint × List ℕ =>
    evalTableMLEMod x.1.modulus x.1.width x.2 x.1.point) fun x =>
      congrArg encNat (scan_eq _ _).symm
  refine ⟨e + 1, 3 * d, hm.mono 8 (fun x => ?_) fun x => ?_⟩
  all_goals
    have hd := Nat.pow_le_pow_left (hD x.1 (encNatList x.2)) d
    rw [← pow_mul] at hd
    have he : ((encTablePoint x.1).length + 1) ^ e ≤ ((encTablePoint x.1).length + 1) ^ (e + 1) :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_succ _)
    have hq := Nat.le_self_pow (by omega : e + 1 ≠ 0) ((encTablePoint x.1).length + 1)
    have hpos := Nat.one_le_pow (3 * d) (x.1.width + Nat.log2 x.1.modulus + 8) (by omega)
    simp only [Function.comp_apply, length_encProd]
  · have := Nat.mul_le_mul_left ((encNatList x.2).length + 1) hd
    have := Nat.le_mul_of_pos_right ((encNatList x.2).length + 1) hpos
    omega
  · omega

end Cslib.Interactive.GKR
