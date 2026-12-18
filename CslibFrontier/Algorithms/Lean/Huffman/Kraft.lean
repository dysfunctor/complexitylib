/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.Huffman.Basic
public import Mathlib.InformationTheory.Coding.Kraft
public import Mathlib.InformationTheory.Coding.KraftMcMillan

import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Tactic.Ring

/-!
# Binary Kraft Converse, Prefix-Free Trie Compaction, and McMillan Reduction

Mathlib's `Mathlib.InformationTheory.Coding.Kraft` and `KraftMcMillan` prove the forward $D$-ary
Kraft and Kraft–McMillan inequalities `∑ w ∈ S, (1 / D) ^ w.length ≤ 1` for finite prefix-free and
uniquely decodable codes. This module supplies the finite binary ($D = 2$, alphabet `Bool`)
constructive converse and tree reductions needed for Huffman optimality ([Kraft1949];
[McMillan1956]; [CoverThomas2006], Theorems 5.2.1 and 5.5.1, specialized from $D$-ary to binary
codes and from real probability weights to arbitrary ordered additive commutative monoids `β`):

1. **Prefix-free codebook compaction (`treeOfCodebook`)**: any nonempty prefix-free binary codebook
   contracts (by eliminating unary internal nodes) to a full binary `CodeTree α` with the same leaf
   symbols and at most the same weighted external path length under nonnegative weights.
2. **Constructive binary Kraft converse (`kraftAssign`, `exists_isPrefixFree_iff_kraft_le_one`)**:
   sorting symbols in nondecreasing order of target length `ℓ` and assigning consecutive dyadic
   subintervals of `[0, 2 ^ L)` constructs an explicit injective prefix-free binary code achieving
   exact lengths `ℓ` whenever `∑ a ∈ s, (1 / 2 : ℝ) ^ ℓ a ≤ 1`, completing the if-and-only-if
   characterization.
3. **McMillan tree reduction (`exists_codeTree_of_isUniquelyDecodable`)**: combining Mathlib's
   `IsUniquelyDecodable.finsetSum_one_div_card_pow_length_le_one` with the binary Kraft converse and
   `treeOfCodebook`, every finite injective uniquely decodable binary code on at least two symbols
   (`2 ≤ syms.length`) admits a full binary `CodeTree α` whose codebook is itself
   `InformationTheory.IsUniquelyDecodable` and whose weighted path length is at most that of the
   original code over any ordered additive commutative monoid `β`. (For a single symbol, the unique
   full binary `CodeTree.leaf a` has `codewordSet = {[]}`, which is `IsPrefixFree` in Mathlib but
   not `IsUniquelyDecodable`.)

## Main definitions

* `Cslib.Algorithms.Lean.Huffman.bitsOfNat`, `natOfBits`: MSB-first fixed-width binary encoding and
  decoding on `ℕ`.
* `Cslib.Algorithms.Lean.Huffman.kraftAssign`: constructive sorted dyadic codeword assignment.
* `Cslib.Algorithms.Lean.Huffman.treeOfCodebook`: compaction of a binary codebook into a full binary
  `CodeTree α`.

## Main results

* `Cslib.Algorithms.Lean.Huffman.kraftAssign_spec`: dyadic-interval bounds and pairwise
  prefix-incomparability of `kraftAssign` on length-sorted inputs.
* `Cslib.Algorithms.Lean.Huffman.exists_isPrefixFree_of_kraft_nat`: integer-scaled constructive
  binary Kraft converse.
* `Cslib.Algorithms.Lean.Huffman.exists_isPrefixFree_iff_kraft_le_one`: **Binary Kraft Theorem**
  (`∃` injective prefix-free binary code of lengths `ℓ` `↔ ∑ a ∈ s, (1 / 2 : ℝ) ^ ℓ a ≤ 1`).
* `Cslib.Algorithms.Lean.Huffman.exists_codeTree_of_isPrefixFree`: every nonempty finite injective
  prefix-free binary code is dominated in weighted path length by a full `CodeTree α`.
* `Cslib.Algorithms.Lean.Huffman.exists_codeTree_of_isUniquelyDecodable`: every finite injective
  uniquely decodable binary code on at least two symbols (`2 ≤ syms.length`) is dominated in
  weighted path length by a full `CodeTree α` whose own codebook is uniquely decodable.

## References

* [Kraft1949] Leon G. Kraft, *A Device for Quantizing, Grouping, and Coding Amplitude-Modulated
  Pulses*, M.S. thesis, MIT, 1949.
* [McMillan1956] Brockway McMillan, *Two Inequalities Implied by Unique Decipherability*, 1956.
* [CoverThomas2006] Thomas M. Cover and Joy A. Thomas, *Elements of Information Theory* (2nd ed.),
  Section 5.2 and Section 5.5, 2006.
-/

public section

namespace Cslib.Algorithms.Lean.Huffman

/-! ## Fixed-width binary representation and dyadic prefix intervals -/

/-- Most-significant-bit-first `k`-bit binary representation of `q % 2 ^ k`. -/
@[expose] def bitsOfNat : ℕ → ℕ → List Bool
  | 0, _ => []
  | k + 1, q => bitsOfNat k (q / 2) ++ [decide (q % 2 = 1)]

@[simp] theorem bitsOfNat_zero (q : ℕ) : bitsOfNat 0 q = [] := rfl

theorem bitsOfNat_succ (k q : ℕ) :
    bitsOfNat (k + 1) q = bitsOfNat k (q / 2) ++ [decide (q % 2 = 1)] := rfl

/-- Natural number represented by a most-significant-bit-first list of bits. -/
@[expose] def natOfBits (bs : List Bool) : ℕ :=
  bs.foldl (fun acc b => 2 * acc + cond b 1 0) 0

@[simp] theorem natOfBits_nil : natOfBits [] = 0 := rfl

@[simp] theorem length_bitsOfNat (k q : ℕ) : (bitsOfNat k q).length = k := by
  fun_induction bitsOfNat k q <;> simp_all

private theorem foldl_bitStep_eq (bs : List Bool) (acc : ℕ) :
    bs.foldl (fun a b => 2 * a + cond b 1 0) acc = acc * 2 ^ bs.length + natOfBits bs := by
  induction bs generalizing acc with
  | nil => simp
  | cons b bs ih =>
    have h0 : natOfBits (b :: bs) = (cond b 1 0) * 2 ^ bs.length + natOfBits bs := by
      simpa [natOfBits] using ih (cond b 1 0)
    simp only [List.foldl_cons, List.length_cons, ih, h0, Nat.pow_succ]
    ring

theorem natOfBits_cons (b : Bool) (bs : List Bool) :
    natOfBits (b :: bs) = cond b 1 0 * 2 ^ bs.length + natOfBits bs := by
  simpa [natOfBits] using foldl_bitStep_eq bs (cond b 1 0)

theorem natOfBits_append (u v : List Bool) :
    natOfBits (u ++ v) = natOfBits u * 2 ^ v.length + natOfBits v := by
  rw [natOfBits, List.foldl_append, foldl_bitStep_eq, ← natOfBits]

theorem natOfBits_lt_two_pow (bs : List Bool) : natOfBits bs < 2 ^ bs.length := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    rw [natOfBits_cons, List.length_cons, Nat.pow_succ]
    cases b <;> simp only [cond] <;> omega

theorem natOfBits_bitsOfNat {k q : ℕ} (hq : q < 2 ^ k) :
    natOfBits (bitsOfNat k q) = q := by
  induction k generalizing q with
  | zero => exact (Nat.lt_one_iff.mp hq).symm
  | succ k ih =>
    rw [Nat.pow_succ] at hq
    have hbit : natOfBits [decide (q % 2 = 1)] = q % 2 := by grind [natOfBits]
    rw [bitsOfNat, natOfBits_append, ih (by omega), List.length_singleton, Nat.pow_one, hbit]
    omega

/-- Left endpoint of the dyadic subinterval of `[0, 2 ^ L)` associated with codeword `c`. -/
private def dyadicStart (L : ℕ) (c : List Bool) : ℕ :=
  natOfBits c * 2 ^ (L - c.length)

private theorem dyadicStart_bounds_of_prefix {L : ℕ} {c₁ c₂ : List Bool}
    (hpref : c₁ <+: c₂) (hc₂ : c₂.length ≤ L) :
    dyadicStart L c₁ ≤ dyadicStart L c₂ ∧
      dyadicStart L c₂ < dyadicStart L c₁ + 2 ^ (L - c₁.length) := by
  rcases hpref with ⟨t, rfl⟩
  simp only [List.length_append] at hc₂
  have hsub : L - c₁.length = t.length + (L - (c₁.length + t.length)) := by omega
  have hexp : dyadicStart L (c₁ ++ t) =
      dyadicStart L c₁ + natOfBits t * 2 ^ (L - (c₁.length + t.length)) := by
    unfold dyadicStart
    rw [natOfBits_append, List.length_append, hsub, Nat.pow_add]
    ring
  have hlt : natOfBits t * 2 ^ (L - (c₁.length + t.length)) < 2 ^ (L - c₁.length) := by
    rw [hsub, Nat.pow_add]
    exact Nat.mul_lt_mul_of_pos_right (natOfBits_lt_two_pow t) (Nat.two_pow_pos _)
  rw [hexp]
  exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hlt _⟩

/-! ## Constructive binary Kraft converse -/

/-- Assign consecutive dyadic codewords of lengths `ℓ` inside `[0, 2 ^ L)` to a list of symbols
sorted in nondecreasing order of `ℓ`. -/
@[expose] def kraftAssign {α : Type*} (L : ℕ) (ℓ : α → ℕ) :
    ℕ → List α → List (α × List Bool)
  | _, [] => []
  | offset, a :: xs =>
    let step := 2 ^ (L - ℓ a)
    (a, bitsOfNat (ℓ a) (offset / step)) :: kraftAssign L ℓ (offset + step) xs

@[simp] theorem kraftAssign_nil {α : Type*} (L : ℕ) (ℓ : α → ℕ) (offset : ℕ) :
    kraftAssign L ℓ offset [] = [] := rfl

@[simp] theorem kraftAssign_cons {α : Type*} (L : ℕ) (ℓ : α → ℕ) (offset : ℕ)
    (a : α) (xs : List α) :
    kraftAssign L ℓ offset (a :: xs) =
      (a, bitsOfNat (ℓ a) (offset / 2 ^ (L - ℓ a))) ::
        kraftAssign L ℓ (offset + 2 ^ (L - ℓ a)) xs := rfl

@[simp] theorem map_fst_kraftAssign {α : Type*} (L : ℕ) (ℓ : α → ℕ) (offset : ℕ) (xs : List α) :
    (kraftAssign L ℓ offset xs).map Prod.fst = xs := by
  fun_induction kraftAssign L ℓ offset xs <;> simp_all

theorem length_snd_of_mem_kraftAssign {α : Type*} {L : ℕ} {ℓ : α → ℕ} {offset : ℕ} {xs : List α}
    {p : α × List Bool} (hp : p ∈ kraftAssign L ℓ offset xs) :
    p.2.length = ℓ p.1 := by
  induction xs generalizing offset with
  | nil => cases hp
  | cons a xs ih => exact (List.mem_cons.mp hp).elim (fun h => by simp [h]) ih

/-- On a length-sorted symbol list `xs` whose target lengths satisfy `ℓ x ≤ L`, whose dyadic
widths `2 ^ (L - ℓ x)` divide `offset`, and whose total dyadic width fits inside `[offset, 2 ^ L)`,
`kraftAssign L ℓ offset xs` places each codeword's dyadic interval inside
`[offset, offset + ∑ x ∈ xs, 2 ^ (L - ℓ x))` and produces pairwise prefix-incomparable codewords. -/
theorem kraftAssign_spec {α : Type*} {L : ℕ} {ℓ : α → ℕ} (xs : List α) (offset : ℕ)
    (hL : ∀ x ∈ xs, ℓ x ≤ L)
    (hpw : xs.Pairwise (fun x y => ℓ x ≤ ℓ y))
    (hdvd : ∀ x ∈ xs, 2 ^ (L - ℓ x) ∣ offset)
    (hsum : offset + (xs.map fun x => 2 ^ (L - ℓ x)).sum ≤ 2 ^ L) :
    (∀ p ∈ kraftAssign L ℓ offset xs,
      offset ≤ natOfBits p.2 * 2 ^ (L - p.2.length) ∧
        natOfBits p.2 * 2 ^ (L - p.2.length) + 2 ^ (L - ℓ p.1) ≤
          offset + (xs.map fun x => 2 ^ (L - ℓ x)).sum) ∧
      ((kraftAssign L ℓ offset xs).map Prod.snd).Pairwise
        (fun c₁ c₂ => ¬ c₁ <+: c₂ ∧ ¬ c₂ <+: c₁) := by
  change (∀ p ∈ kraftAssign L ℓ offset xs,
    offset ≤ dyadicStart L p.2 ∧
      dyadicStart L p.2 + 2 ^ (L - ℓ p.1) ≤ offset + (xs.map fun x => 2 ^ (L - ℓ x)).sum) ∧ _
  induction xs generalizing offset with
  | nil => simp
  | cons a xs ih =>
    simp only [List.pairwise_cons, List.map_cons, List.sum_cons] at hpw hsum
    have haL : ℓ a ≤ L := hL a List.mem_cons_self
    have ha_dvd : 2 ^ (L - ℓ a) ∣ offset := hdvd a List.mem_cons_self
    have hstep_pos : 0 < 2 ^ (L - ℓ a) := Nat.two_pow_pos _
    have hq_lt : offset / 2 ^ (L - ℓ a) < 2 ^ ℓ a := by
      refine Nat.div_lt_of_lt_mul ?_
      rw [← Nat.pow_add, Nat.sub_add_cancel haL]
      omega
    have hca_len : (bitsOfNat (ℓ a) (offset / 2 ^ (L - ℓ a))).length = ℓ a :=
      length_bitsOfNat _ _
    have hca_start : dyadicStart L (bitsOfNat (ℓ a) (offset / 2 ^ (L - ℓ a))) = offset := by
      unfold dyadicStart
      rw [hca_len, natOfBits_bitsOfNat hq_lt, Nat.div_mul_cancel ha_dvd]
    have hL' : ∀ x ∈ xs, ℓ x ≤ L := fun x hx => hL x (List.mem_cons_of_mem a hx)
    have hdvd' : ∀ x ∈ xs, 2 ^ (L - ℓ x) ∣ offset + 2 ^ (L - ℓ a) := fun x hx =>
      Nat.dvd_add (hdvd x (List.mem_cons_of_mem a hx)) (Nat.pow_dvd_pow 2 (by grind))
    rcases ih (offset + 2 ^ (L - ℓ a)) hL' hpw.2 hdvd' (by omega) with ⟨hbds, hpw_tail⟩
    refine ⟨?_, ?_⟩
    · intro p hp
      simp only [kraftAssign_cons, List.mem_cons, List.map_cons, List.sum_cons] at hp ⊢
      rcases hp with rfl | htail
      · dsimp only; rw [hca_start]; exact ⟨le_rfl, by omega⟩
      · rcases hbds p htail with ⟨hlo, hhi⟩; exact ⟨by omega, by omega⟩
    · simp only [kraftAssign_cons, List.map_cons, List.pairwise_cons, List.forall_mem_map]
      refine ⟨fun p hp => ?_, hpw_tail⟩
      have hp_L : p.2.length ≤ L := (length_snd_of_mem_kraftAssign hp).symm ▸
        hL' p.1 (map_fst_kraftAssign L ℓ (offset + 2 ^ (L - ℓ a)) xs ▸ List.mem_map_of_mem hp)
      rcases hbds p hp with ⟨hp_lo, _⟩
      exact ⟨fun h => by
          have := (dyadicStart_bounds_of_prefix h hp_L).2
          rw [hca_start, hca_len] at this; omega,
        fun h => by
          have := (dyadicStart_bounds_of_prefix h (hca_len ▸ haL)).1
          rw [hca_start] at this; omega⟩

/-- **Integer-Scaled Binary Kraft Converse**: if `s : Finset α` and `ℓ : α → ℕ` satisfy
`∀ a ∈ s, ℓ a ≤ L` and `∑ a ∈ s, 2 ^ (L - ℓ a) ≤ 2 ^ L`, then there exists an injective prefix-free
binary code on `s` whose codewords have exact lengths `ℓ`. -/
theorem exists_isPrefixFree_of_kraft_nat {α : Type*} (s : Finset α) (ℓ : α → ℕ) (L : ℕ)
    (hL : ∀ a ∈ s, ℓ a ≤ L)
    (hkraft : (∑ a ∈ s, 2 ^ (L - ℓ a)) ≤ 2 ^ L) :
    ∃ code : α → List Bool,
      Set.InjOn code (s : Set α) ∧
      InformationTheory.IsPrefixFree (code '' (s : Set α)) ∧
      ∀ a ∈ s, (code a).length = ℓ a := by
  classical
  let sorted := s.toList.mergeSort (fun a b => decide (ℓ a ≤ ℓ b))
  have hperm : sorted.Perm s.toList := List.mergeSort_perm s.toList _
  have hpw_sorted : sorted.Pairwise (fun a b => ℓ a ≤ ℓ b) := by
    simpa [decide_eq_true_eq] using List.pairwise_mergeSort (le := fun a b => decide (ℓ a ≤ ℓ b))
      (fun a b c => by grind)
      (fun a b => by grind) s.toList
  have hL_sorted : ∀ a ∈ sorted, ℓ a ≤ L := fun a ha =>
    hL a (Finset.mem_toList.mp (hperm.subset ha))
  have hsum_sorted : 0 + (sorted.map fun x => 2 ^ (L - ℓ x)).sum ≤ 2 ^ L := by
    simpa [(hperm.map _).sum_eq] using hkraft
  let pairs := kraftAssign L ℓ 0 sorted
  have hspec := (kraftAssign_spec sorted 0 hL_sorted hpw_sorted (fun _ _ => Nat.dvd_zero _)
    hsum_sorted).2
  have hfst : pairs.map Prod.fst = sorted := map_fst_kraftAssign L ℓ 0 sorted
  let code : α → List Bool := fun a =>
    match pairs.find? (fun p => p.1 == a) with
    | some p => p.2
    | none => []
  have hcode_mem : ∀ a ∈ s, (a, code a) ∈ pairs := by
    intro a ha
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (hfst ▸ hperm.symm.subset (Finset.mem_toList.mpr ha))
    cases hfind : pairs.find? (fun q => q.1 == p.1) with
    | none => exact absurd (List.find?_eq_none.mp hfind p hp) (by simp)
    | some q =>
      obtain ⟨q1, q2⟩ := q
      obtain rfl : q1 = p.1 := by simpa using List.find?_some hfind
      simpa only [code, hfind] using List.mem_of_find?_eq_some hfind
  have : Std.Symm (fun (p q : α × List Bool) => ¬ p.2 <+: q.2 ∧ ¬ q.2 <+: p.2) :=
    ⟨fun _ _ h => ⟨h.2, h.1⟩⟩
  have hnc : ∀ {a b : α}, a ∈ s → b ∈ s → code a <+: code b → a = b := fun ha hb hpref =>
    by_contra fun hne => ((List.pairwise_map.mp hspec).forall (hcode_mem _ ha) (hcode_mem _ hb)
      (fun h => hne (Prod.mk.inj h).1)).1 hpref
  refine ⟨code, fun _ ha _ hb hEq => hnc ha hb (hEq ▸ List.prefix_refl _), ?_,
    fun a ha => length_snd_of_mem_kraftAssign (hcode_mem a ha)⟩
  rintro _ ⟨_, ha, rfl⟩ _ ⟨_, hb, rfl⟩ hpref
  exact congrArg code (hnc ha hb hpref)

/-- **Binary Kraft Theorem** ([Kraft1949]; [CoverThomas2006], Theorem 5.2.1 specialized to binary
alphabet `Bool`, $D = 2$, on finite codebooks `s : Finset α`): a finite symbol set `s` admits an
injective prefix-free binary code with codeword lengths `ℓ` if and only if
`∑ a ∈ s, (1 / 2 : ℝ) ^ ℓ a ≤ 1`. -/
theorem exists_isPrefixFree_iff_kraft_le_one {α : Type*} (s : Finset α) (ℓ : α → ℕ) :
    (∃ code : α → List Bool,
      Set.InjOn code (s : Set α) ∧
      InformationTheory.IsPrefixFree (code '' (s : Set α)) ∧
      ∀ a ∈ s, (code a).length = ℓ a) ↔
      (∑ a ∈ s, (1 / 2 : ℝ) ^ ℓ a) ≤ 1 := by
  classical
  constructor
  · rintro ⟨code, hinj, hpf, hlen⟩
    have hS : InformationTheory.IsPrefixFree
        ((s.image code : Finset (List Bool)) : Set (List Bool)) := by
      simpa [Finset.coe_image] using hpf
    have hkraft := hS.finsetSum_one_div_card_pow_length_le_one
    rw [Fintype.card_bool, Nat.cast_ofNat, Finset.sum_image hinj] at hkraft
    exact (Finset.sum_congr rfl fun a ha => by rw [hlen a ha]).symm.trans_le hkraft
  · intro hkraft
    let L : ℕ := s.sup ℓ
    have hL : ∀ a ∈ s, ℓ a ≤ L := fun _ ha => Finset.le_sup ha
    refine exists_isPrefixFree_of_kraft_nat s ℓ L hL ?_
    have hcast_mul : ((∑ a ∈ s, 2 ^ (L - ℓ a) : ℕ) : ℝ) =
        (2 : ℝ) ^ L * ∑ a ∈ s, (1 / 2 : ℝ) ^ ℓ a := by
      change (Nat.castAddMonoidHom ℝ) _ = (AddMonoidHom.mulLeft ((2 : ℝ) ^ L)) _
      rw [map_sum, map_sum]
      exact Finset.sum_congr rfl fun a ha => by simp [pow_sub₀ (2 : ℝ) two_ne_zero (hL a ha)]
    exact_mod_cast hcast_mul.trans_le (mul_le_of_le_one_right (by positivity) hkraft)

/-! ## Prefix-free codebook compaction to `CodeTree` and McMillan reduction -/

/-- Total codeword bit length of a codebook `ps`. -/
private def codebookBitLength {α : Type*} (ps : List (α × List Bool)) : ℕ :=
  (ps.map fun p => p.2.length).sum

private theorem codebookBitLength_filterMap_add_le {α : Type*} (bit : Bool)
    (ps : List (α × List Bool)) :
    let ch := ps.filterMap fun p =>
      p.2.casesOn none fun b bs => if b = bit then some (p.1, bs) else none
    codebookBitLength ch + ch.length ≤ codebookBitLength ps := by
  induction ps with
  | nil => simp [codebookBitLength]
  | cons p ps ih =>
    rcases p with ⟨a, _ | ⟨b, bs⟩⟩
    · simp only [List.filterMap_cons, codebookBitLength, List.map_cons, List.sum_cons] at ih ⊢
      omega
    · by_cases hb : b = bit <;> simp [hb, codebookBitLength] at ih ⊢ <;> omega

private theorem codebookBitLength_lt_of_filterMap_eq {α : Type*} (bit : Bool)
    {ps : List (α × List Bool)} {q : α × List Bool} {qs : List (α × List Bool)}
    (h : (ps.filterMap fun p =>
      p.2.casesOn none fun b bs => if b = bit then some (p.1, bs) else none) = q :: qs) :
    codebookBitLength (q :: qs) < codebookBitLength ps := by
  have hle := codebookBitLength_filterMap_add_le bit ps
  dsimp only at hle
  rw [h, List.length_cons] at hle
  omega

/-- Compact a binary codebook `pairs : List (α × List Bool)` into a full binary `CodeTree α` by
recursively branching on first bits and contracting unary internal nodes. -/
@[expose] def treeOfCodebook {α : Type*} : List (α × List Bool) → Option (CodeTree α)
  | [] => none
  | [(a, _)] => some (.leaf a)
  | p₁ :: p₂ :: rest =>
    go ((p₁ :: p₂ :: rest).map fun p => p.2.length).sum (p₁ :: p₂ :: rest)
where
  /-- Fuel-bounded recursive trie compaction for `treeOfCodebook`. -/
  go (fuel : ℕ) (ps : List (α × List Bool)) : Option (CodeTree α) :=
    match fuel, ps with
    | _, [] => none
    | _, [(a, _)] => some (.leaf a)
    | 0, p₁ :: p₂ :: rest => (p₁ :: p₂ :: rest).foldr (fun p acc => some (match acc with
        | none => .leaf p.1
        | some t => .branch (.leaf p.1) t)) none
    | fuel + 1, p₁ :: p₂ :: rest =>
      let ls := (p₁ :: p₂ :: rest).filterMap fun p =>
        p.2.casesOn none fun b bs => if b = false then some (p.1, bs) else none
      let rs := (p₁ :: p₂ :: rest).filterMap fun p =>
        p.2.casesOn none fun b bs => if b = true then some (p.1, bs) else none
      match ls, rs with
      | [], [] => (p₁ :: p₂ :: rest).foldr (fun p acc => some (match acc with
          | none => .leaf p.1
          | some t => .branch (.leaf p.1) t)) none
      | l₁ :: ls', [] => go fuel (l₁ :: ls')
      | [], r₁ :: rs' => go fuel (r₁ :: rs')
      | l₁ :: ls', r₁ :: rs' => do
        let tl ← go fuel (l₁ :: ls')
        let tr ← go fuel (r₁ :: rs')
        pure (.branch tl tr)

@[simp] theorem treeOfCodebook_nil {α : Type*} :
    treeOfCodebook ([] : List (α × List Bool)) = none := rfl

@[simp] theorem treeOfCodebook_singleton {α : Type*} (a : α) (c : List Bool) :
    treeOfCodebook [(a, c)] = some (.leaf a) := rfl

theorem treeOfCodebook_eq_none_iff {α : Type*} {pairs : List (α × List Bool)} :
    treeOfCodebook pairs = none ↔ pairs = [] := by
  refine ⟨fun h => ?_, by rintro rfl; rfl⟩
  have hgo : ∀ (fuel : ℕ) (ps : List (α × List Bool)),
      treeOfCodebook.go fuel ps = none → ps = [] := by
    intro fuel ps hnone
    fun_induction treeOfCodebook.go fuel ps with
    | case1 => rfl
    | case2 => simp at hnone
    | case3 => simp at hnone
    | case4 => simp at hnone
    | case5 _ _ _ _ _ _ _ _ _ _ ih => exact absurd (ih hnone) (List.cons_ne_nil _ _)
    | case6 _ _ _ _ _ _ _ _ _ _ ih => exact absurd (ih hnone) (List.cons_ne_nil _ _)
    | case7 fuel _ _ _ _ _ l₁ ls' r₁ rs' _ _ ihL ihR =>
      cases htl : treeOfCodebook.go fuel (l₁ :: ls') with
      | none => exact absurd (ihL htl) (List.cons_ne_nil _ _)
      | some tl =>
        cases htr : treeOfCodebook.go fuel (r₁ :: rs') with
        | none => exact absurd (ihR htr) (List.cons_ne_nil _ _)
        | some tr => simp [htl, htr] at hnone
  rcases pairs with _ | ⟨⟨a, c⟩, _ | ⟨p₂, rest⟩⟩
  · rfl
  · simp at h
  · exact hgo _ _ h

private theorem eq_of_filterMap_child {α : Type*} {bit : Bool} {p q : α × List Bool}
    (h : (p.2.casesOn none fun b bs => if b = bit then some (p.1, bs) else none) = some q) :
    p = (q.1, bit :: q.2) := by
  rcases p with ⟨a, _ | ⟨b, bs⟩⟩
  · simp at h
  · simp only [Option.ite_none_right_eq_some, Option.some.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl

private theorem mem_filterMap_children_imp {α : Type*} {bit : Bool} {ps : List (α × List Bool)}
    {q : α × List Bool}
    (hq : q ∈ ps.filterMap fun p =>
      p.2.casesOn none fun b bs => if b = bit then some (p.1, bs) else none) :
    (q.1, bit :: q.2) ∈ ps := by
  obtain ⟨p, hp, h⟩ := List.mem_filterMap.mp hq
  exact eq_of_filterMap_child h ▸ hp

private theorem pairwise_filterMap_children {α : Type*} (bit : Bool) {ps : List (α × List Bool)}
    (hinc : (ps.map Prod.snd).Pairwise (fun c₁ c₂ => ¬ c₁ <+: c₂ ∧ ¬ c₂ <+: c₁)) :
    ((ps.filterMap fun p =>
      p.2.casesOn none fun b bs => if b = bit then some (p.1, bs) else none).map
      Prod.snd).Pairwise (fun c₁ c₂ => ¬ c₁ <+: c₂ ∧ ¬ c₂ <+: c₁) := by
  apply List.pairwise_map.mpr
  refine (List.pairwise_map.mp hinc).filterMap _ ?_
  intro p p' hrel q hq q' hq'
  rw [eq_of_filterMap_child hq, eq_of_filterMap_child hq'] at hrel
  exact ⟨fun hp => hrel.1 (List.cons_prefix_cons.mpr ⟨rfl, hp⟩),
    fun hp => hrel.2 (List.cons_prefix_cons.mpr ⟨rfl, hp⟩)⟩

private theorem partition_children_of_ne_nil {α β : Type*} [AddCommMonoid β]
    (w : α → β) {ps : List (α × List Bool)} (hne : ∀ p ∈ ps, p.2 ≠ []) :
    let ls := ps.filterMap fun p =>
      p.2.casesOn none fun b bs => if b = false then some (p.1, bs) else none
    let rs := ps.filterMap fun p =>
      p.2.casesOn none fun b bs => if b = true then some (p.1, bs) else none
    ((ls ++ rs).map Prod.fst).Perm (ps.map Prod.fst) ∧
      (ps.map fun p => p.2.length • w p.1).sum =
        (ls.map fun p => p.2.length • w p.1).sum +
          (rs.map fun p => p.2.length • w p.1).sum +
          (ps.map fun p => w p.1).sum := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    rcases p with ⟨a, _ | ⟨b, bs⟩⟩
    · exact absurd rfl (hne (a, []) List.mem_cons_self)
    · rcases ih (fun q hq => hne q (List.mem_cons_of_mem _ hq)) with ⟨hperm, hcost⟩
      dsimp only [List.casesOn] at hperm hcost
      cases b
      · simp only [List.filterMap_cons, Bool.false_eq_true, ↓reduceIte,
          List.cons_append, List.map_cons, List.sum_cons, List.length_cons, succ_nsmul, hcost]
        exact ⟨hperm.cons a, by ac_rfl⟩
      · simp only [List.filterMap_cons, Bool.true_eq_false, ↓reduceIte,
          List.map_append, List.map_cons, List.sum_cons, List.length_cons, succ_nsmul, hcost]
        rw [List.map_append] at hperm
        refine ⟨List.perm_middle.trans (hperm.cons a), ?_⟩
        rw [add_comm (bs.length • w a) (w a), add_assoc (w a), add_comm (w a),
          ← add_assoc (bs.length • w a), add_left_comm (bs.length • w a), add_assoc,
          add_comm _ (w a)]

/-- On any nonempty prefix-incomparable codebook `pairs`, `treeOfCodebook pairs` succeeds and
produces a full binary `CodeTree α` with the same leaf multiset and at most the same weighted
path length under nonnegative weights. -/
theorem treeOfCodebook_spec {α β : Type*} [AddCommMonoid β] [PartialOrder β] [IsOrderedAddMonoid β]
    {pairs : List (α × List Bool)} (hne : pairs ≠ [])
    (hinc : (pairs.map Prod.snd).Pairwise (fun c₁ c₂ => ¬ c₁ <+: c₂ ∧ ¬ c₂ <+: c₁))
    {w : α → β} (hw : ∀ p ∈ pairs, 0 ≤ w p.1) :
    ∃ T, treeOfCodebook pairs = some T ∧
      T.leaves.Perm (pairs.map Prod.fst) ∧
      T.weightedPathLength w ≤ (pairs.map fun p => p.2.length • w p.1).sum := by
  have hno_nil {p₁ p₂ : α × List Bool} {rest : List (α × List Bool)}
      (hpw : ((p₁ :: p₂ :: rest).map Prod.snd).Pairwise (fun c₁ c₂ => ¬ c₁ <+: c₂ ∧ ¬ c₂ <+: c₁)) :
      ∀ p ∈ p₁ :: p₂ :: rest, p.2 ≠ [] := fun p hp hnil => by
    simp only [List.map_cons, List.pairwise_cons] at hpw
    exact (List.mem_cons.mp hp).elim
      (fun h => (hpw.1 p₂.2 List.mem_cons_self).1 (h ▸ hnil ▸ List.nil_prefix))
      (fun h => (hpw.1 p.2 (List.mem_map.mpr ⟨p, h, rfl⟩)).2 (hnil ▸ List.nil_prefix))
  let P (n : ℕ) (ps : List (α × List Bool)) : Prop :=
    codebookBitLength ps ≤ n → ps ≠ [] →
    (ps.map Prod.snd).Pairwise (fun c₁ c₂ => ¬ c₁ <+: c₂ ∧ ¬ c₂ <+: c₁) →
    (∀ p ∈ ps, 0 ≤ w p.1) →
    ∃ T, treeOfCodebook.go n ps = some T ∧ T.leaves.Perm (ps.map Prod.fst) ∧
      T.weightedPathLength w ≤ (ps.map fun p => p.2.length • w p.1).sum
  have hstep {b n ps' q qs} (hle : codebookBitLength ps' ≤ n + 1)
      (hpw : (ps'.map Prod.snd).Pairwise (fun c₁ c₂ => ¬ c₁ <+: c₂ ∧ ¬ c₂ <+: c₁))
      (hw' : ∀ p ∈ ps', 0 ≤ w p.1) (ih : P n (q :: qs))
      (hch : (ps'.filterMap fun p =>
        p.2.casesOn none fun c cs => if c = b then some (p.1, cs) else none) = q :: qs) :=
    ih (Nat.lt_succ_iff.mp ((codebookBitLength_lt_of_filterMap_eq b hch).trans_le hle))
      (List.cons_ne_nil _ _) (hch ▸ pairwise_filterMap_children b hpw)
      fun p hp => hw' (p.1, b :: p.2) (mem_filterMap_children_imp (hch ▸ hp))
  suffices ∀ fuel ps, P fuel ps by
    have heq : treeOfCodebook pairs = treeOfCodebook.go (codebookBitLength pairs) pairs := by
      rcases pairs with _ | ⟨⟨_, _⟩, _ | _⟩ <;>
        simp [treeOfCodebook, treeOfCodebook.go, codebookBitLength]
    exact heq ▸ this _ _ le_rfl hne hinc hw
  intro fuel ps hle hne' hpw hw'
  fun_induction treeOfCodebook.go fuel ps with
  | case1 => exact absurd rfl hne'
  | case2 _ a c =>
    exact ⟨.leaf a, rfl, List.Perm.refl _, by
      simpa only [CodeTree.weightedPathLength_leaf, List.map_singleton, List.sum_singleton]
        using nsmul_nonneg (hw' (a, c) List.mem_cons_self) c.length⟩
  | case3 p₁ _ _ =>
    simp only [codebookBitLength, List.map_cons, List.sum_cons, Nat.le_zero, Nat.add_eq_zero_iff,
      List.length_eq_zero_iff] at hle
    exact absurd hle.1 (hno_nil hpw p₁ List.mem_cons_self)
  | case4 _ _ _ _ ls rs hR hL =>
    dsimp only [ls, rs] at hL hR
    simpa [hL, hR] using (partition_children_of_ne_nil w (hno_nil hpw)).1.length_eq
  | case5 _ _ _ _ ls rs _ _ hR hL ih =>
    dsimp only [ls, rs] at hL hR
    obtain ⟨tl, htl, hpermL, hwplL⟩ := hstep hle hpw hw' ih hL
    obtain ⟨hperm, hcost⟩ := partition_children_of_ne_nil w (hno_nil hpw)
    simp only [hL, hR, List.append_nil, List.map_nil, List.sum_nil, add_zero] at hperm hcost
    exact ⟨tl, htl, hpermL.trans hperm,
      hcost ▸ le_add_of_le_of_nonneg hwplL (List.sum_nonneg (List.forall_mem_map.mpr hw'))⟩
  | case6 _ _ _ _ ls rs _ _ hR hL ih =>
    dsimp only [ls, rs] at hL hR
    obtain ⟨tr, htr, hpermR, hwplR⟩ := hstep hle hpw hw' ih hR
    obtain ⟨hperm, hcost⟩ := partition_children_of_ne_nil w (hno_nil hpw)
    simp only [hL, hR, List.nil_append, List.map_nil, List.sum_nil, zero_add] at hperm hcost
    exact ⟨tr, htr, hpermR.trans hperm,
      hcost ▸ le_add_of_le_of_nonneg hwplR (List.sum_nonneg (List.forall_mem_map.mpr hw'))⟩
  | case7 _ p₁ p₂ rest ls rs _ _ _ _ hR hL ihL ihR =>
    dsimp only [ls, rs] at hL hR
    obtain ⟨tl, htl, hpermL, hwplL⟩ := hstep hle hpw hw' ihL hL
    obtain ⟨tr, htr, hpermR, hwplR⟩ := hstep hle hpw hw' ihR hR
    obtain ⟨hperm, hcost⟩ := partition_children_of_ne_nil w (hno_nil hpw)
    rw [hL, hR] at hperm hcost
    have hperm_br : (CodeTree.branch tl tr).leaves.Perm ((p₁ :: p₂ :: rest).map Prod.fst) :=
      ((List.map_append ▸ hpermL.append hpermR) : _).trans hperm
    exact ⟨.branch tl tr, by simp [htl, htr], hperm_br, by
      rw [CodeTree.weightedPathLength_branch, ← CodeTree.weight_branch,
        CodeTree.weight_eq_sum_leaves, (hperm_br.map w).sum_eq, List.map_map, hcost]
      exact add_le_add (add_le_add hwplL hwplR) le_rfl⟩

/-- **Prefix-Free Code Tree Reduction**: every nonempty finite injective prefix-free binary code on
`syms` admits a full binary `CodeTree α` with the same leaf symbols and at most the same weighted
path length under nonnegative weights. -/
theorem exists_codeTree_of_isPrefixFree {α β : Type*}
    [AddCommMonoid β] [PartialOrder β] [IsOrderedAddMonoid β]
    {syms : List α} (hne : syms ≠ []) (hnodup : syms.Nodup)
    {code : α → List Bool}
    (hinj : Set.InjOn code {a | a ∈ syms})
    (hpf : InformationTheory.IsPrefixFree (code '' {a | a ∈ syms}))
    {w : α → β} (hw : ∀ a ∈ syms, 0 ≤ w a) :
    ∃ T : CodeTree α,
      T.leaves.Perm syms ∧
      T.weightedPathLength w ≤ (syms.map fun a => (code a).length • w a).sum := by
  let pairs := syms.map fun a => (a, code a)
  have hpairs_ne : pairs ≠ [] := fun hnil => hne (List.map_eq_nil_iff.mp hnil)
  have hinc : (pairs.map Prod.snd).Pairwise (fun c₁ c₂ => ¬ c₁ <+: c₂ ∧ ¬ c₂ <+: c₁) := by
    simp only [pairs, List.map_map, Function.comp_def, List.pairwise_map]
    refine hnodup.imp_of_mem fun {a b} ha hb hab => ?_
    have hcne : code a ≠ code b := fun hEq => hab (hinj ha hb hEq)
    exact ⟨fun hp => hcne (hpf _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hp),
      fun hp => hcne.symm (hpf _ ⟨b, hb, rfl⟩ _ ⟨a, ha, rfl⟩ hp)⟩
  rcases treeOfCodebook_spec hpairs_ne hinc (List.forall_mem_map.mpr hw) with ⟨T, _, hperm, hwpl⟩
  exact ⟨T, by simpa [pairs, List.map_map, Function.comp_def] using hperm,
    by simpa [pairs, List.map_map, Function.comp_def] using hwpl⟩

/-- **McMillan Code Tree Reduction** (derived from McMillan's forward inequality [McMillan1956] /
[CoverThomas2006], Theorem 5.5.1 in Mathlib together with the finite binary Kraft converse of
Theorem 5.2.1 and `exists_codeTree_of_isPrefixFree`): every finite injective uniquely decodable
binary ($D = 2$) code on at least two distinct symbols (`2 ≤ syms.length`) admits a full binary
`CodeTree α` with the same leaf symbols, a uniquely decodable codebook
(`InformationTheory.IsUniquelyDecodable T.codewordSet`), and at most the same weighted path length
under nonnegative weights over any ordered additive commutative monoid `β`.

The hypothesis `2 ≤ syms.length` is necessary for the `CodeTree` representation: on a 1-symbol
alphabet, the only full binary tree `CodeTree.leaf a` assigns the empty codeword `[]`
(`codewordSet = {[]}`), which satisfies `InformationTheory.IsPrefixFree` in Mathlib but violates
`InformationTheory.IsUniquelyDecodable.epsilon_notMem`, whereas every uniquely decodable 1-symbol
code has length at least `1`. -/
theorem exists_codeTree_of_isUniquelyDecodable {α β : Type*}
    [AddCommMonoid β] [PartialOrder β] [IsOrderedAddMonoid β]
    {syms : List α} (h2 : 2 ≤ syms.length) (hnodup : syms.Nodup)
    {code : α → List Bool}
    (hinj : Set.InjOn code {a | a ∈ syms})
    (hud : InformationTheory.IsUniquelyDecodable (code '' {a | a ∈ syms}))
    {w : α → β} (hw : ∀ a ∈ syms, 0 ≤ w a) :
    ∃ T : CodeTree α,
      T.leaves.Perm syms ∧
      InformationTheory.IsUniquelyDecodable T.codewordSet ∧
      T.weightedPathLength w ≤ (syms.map fun a => (code a).length • w a).sum := by
  classical
  have hne : syms ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hS_ud : InformationTheory.IsUniquelyDecodable
      ((syms.toFinset.image code : Finset (List Bool)) : Set (List Bool)) := by
    simpa [Finset.coe_image, List.coe_toFinset] using hud
  have hmc := hS_ud.finsetSum_one_div_card_pow_length_le_one
  rw [Fintype.card_bool, Nat.cast_ofNat,
    Finset.sum_image ((List.coe_toFinset syms).symm ▸ hinj)] at hmc
  rcases (exists_isPrefixFree_iff_kraft_le_one syms.toFinset (fun a => (code a).length)).mpr hmc
    with ⟨code', hinj', hpf', hlen'⟩
  rw [List.coe_toFinset] at hinj' hpf'
  rcases exists_codeTree_of_isPrefixFree hne hnodup hinj' hpf' hw with ⟨T, hperm, hwpl⟩
  exact ⟨T, hperm, T.isUniquelyDecodable_codewordSet_iff.mpr (hperm.length_eq.symm ▸ h2), by
    rwa [← List.map_congr_left fun a ha =>
      congrArg (· • w a) (hlen' a (List.mem_toFinset.mpr ha))]⟩

end Cslib.Algorithms.Lean.Huffman
