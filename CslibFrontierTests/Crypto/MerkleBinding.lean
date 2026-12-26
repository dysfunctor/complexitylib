/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.MerkleDamgard
import CslibFrontier.Crypto.Computational.MerkleTree.ROMExtract
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.RealizePPT
import CslibFrontierTests.Crypto.MerkleTestHash

set_option linter.privateModule false

/-!
# Concrete and Boundary Tests for Merkle Trees, Binding, and ROM Trace Extraction

Consolidates concrete witnesses for `MerkleTree`, `MerkleTree.Binding`, and
`MerkleTree.ROMExtract`:
1. Verification under `polyHash` (accept honest openings; reject wrong leaf, short path,
   out-of-range position, non-digest label, and pair-as-leaf depth confusion; plus trailing
   empty-leaf root ambiguity on non-power-of-two leaf lists).
2. Leaf-level and internal-node collision extraction (`xorHash`, `truncHash`), leaf-space and
   `merkleHashDomain` boundaries, `encMerkleBindingOutput` binary-position layout guard, and
   non-vacuity of `MerklePositionBinding` (`not_merklePositionBinding_constHash`).
3. Straight-line trace extraction on full and partial traces, plus dual collision extraction under
   a colliding leaf hash.
4. Superpolynomial binary positions (`2 ^ n - 1` at depth `n`): positive PPT opening witness and
   negative witnesses refuting `MerklePositionBinding` on the punctured right-spine hash (both for
   a concrete polynomial-time hash and for any collision-resistant `HashFamily`).
-/

namespace CslibFrontierTests.Crypto.MerkleBinding

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open CslibFrontierTests.Crypto.MerkleTestHash

private abbrev leaves3 : List (List Bool) := [[true], [false, true], [true, true]]
private abbrev leaves4 : List (List Bool) := [[true], [false, true], [true, false], [true, true]]
private abbrev key : List Bool := [false, true]
private def idHash (_ x : List Bool) : List Bool := polyHash x
private abbrev oneBitLeaves (_ : ℕ) (x : List Bool) : Bool := x.length == 1
private abbrev twoBitLeaves (_ : ℕ) (x : List Bool) : Bool := x.length == 2

/-! ### 1. Verification and boundary rejections under a collision-free hash -/

private abbrev pairLeaf : List Bool :=
  encProd encBits encBits (idHash key [true], idHash key [false])

example :
    (∀ i : Fin 4,
      merkleVerify idHash key 2 (merkleRoot idHash key leaves3) i (leaves3.getD i [])
        (merklePath idHash key leaves3 i) = true) ∧
    merkleVerify idHash key 2 (merkleRoot idHash key leaves3) 1 [true, true]
      (merklePath idHash key leaves3 1) = false ∧
    merkleVerify idHash key 2 (merkleRoot idHash key leaves3) 1 [false, true]
      (merklePath idHash key leaves3 1).tail = false ∧
    merkleRootOfPath idHash key [true] 4 (merklePath idHash key leaves3 0) =
      merkleRoot idHash key leaves3 ∧
    merkleVerify idHash key 2 (merkleRoot idHash key leaves3) 4 [true]
      (merklePath idHash key leaves3 0) = false ∧
    merkleVerify idHash key 2 (merkleRoot idHash key leaves3) 1 [false, true]
      ((merklePath idHash key leaves3 1).set 0 []) = false ∧
    merkleRootOfPath idHash key pairLeaf 0 [] = merkleRoot idHash key [[true], [false]] ∧
    merkleVerify idHash key 1 (merkleRoot idHash key [[true], [false]]) 0 pairLeaf [] = false ∧
    leaves3 ≠ leaves3 ++ [[]] ∧
    merkleRoot idHash key leaves3 = merkleRoot idHash key (leaves3 ++ [[]]) := by
  decide +kernel

/-! ### 2. Binding breaks, collision extraction, domain checks, and non-vacuity -/

private def xorHash (k x : List Bool) : List Bool :=
  (padOrTake k.length (x.take k.length)).zipWith Bool.xor
    (padOrTake k.length (x.drop k.length))

private theorem length_xorHash (k x : List Bool) : (xorHash k x).length = k.length := by
  simp [xorHash]

private def truncHash (k x : List Bool) : List Bool :=
  (x ++ List.replicate k.length false).take k.length

private abbrev breakOut : MerkleBindingOutput :=
  { root := merkleRoot xorHash key leaves3, position := 1,
    first := ⟨[false, true], merklePath xorHash key leaves3 1⟩,
    second := ⟨[true, true], merklePath xorHash key leaves3 1⟩ }

private def keyLengthHash (k x : List Bool) : List Bool :=
  if x.length = k.length then x else List.replicate k.length false

private abbrev labelBreak : MerkleBindingOutput :=
  { root := [false], position := 0, first := ⟨[false], [[true, true]]⟩,
    second := ⟨[true], [[true, true]]⟩ }

example :
    merkleBreaksBinding xorHash twoBitLeaves 2 key breakOut = true ∧
    merkleBreaksBinding xorHash twoBitLeaves 2 key
      { breakOut with second := ⟨[true], merklePath xorHash key leaves3 1⟩ } = false ∧
    extractMerkleCollision xorHash key [false, true] [true, true] 1
      (merklePath xorHash key leaves3 1) (merklePath xorHash key leaves3 1) =
        ([true, true, true, false, false, false, true],
          [true, true, true, false, false, true, true]) ∧
    extractMerkleCollision truncHash [false, false] [true, true, false] [true, true, true] 0
      [[false, true]] [[false, true]] = ([true, true, false], [true, true, true]) ∧
    merkleRootOfPath truncHash [false, false] [true, false] 0 [[false, false]] =
      merkleRootOfPath truncHash [false, false] [true, true] 0 [[false, false]] ∧
    (extractMerkleCollision truncHash [false, false] [true, false] [true, true] 0
      [[false, false]] [[false, false]]).1 ≠ [true, false] ∧
    merkleRootOfPath keyLengthHash [true] [false] 0 [[true, true]] = [false] ∧
    merkleRootOfPath keyLengthHash [true] [true] 0 [[true, true]] = [false] ∧
    extractMerkleCollision keyLengthHash [true] [false] [true] 0 [[true, true]] [[true, true]] =
      (encProd encBits encBits ([false], [true, true]),
        encProd encBits encBits ([true], [true, true])) ∧
    merkleHashDomain oneBitLeaves 1 (encProd encBits encBits ([false], [true, true])) = false ∧
    merkleVerify keyLengthHash [true] 1 [false] 0 [false] [[true, true]] = false ∧
    merkleBreaksBinding keyLengthHash oneBitLeaves 1 [true] labelBreak = false ∧
    merkleHashDomain oneBitLeaves 2 [true] = true ∧
    merkleHashDomain oneBitLeaves 2
      (encProd encBits encBits ([true, false], [false, false])) = true ∧
    merkleHashDomain oneBitLeaves 2 [true, false] = false ∧
    merkleHashDomain oneBitLeaves 2 (encProd encBits encBits ([true], [false, false])) = false := by
  decide

example : isCollision xorHash (merkleHashDomain twoBitLeaves) 2 key
    (extractMerkleCollision xorHash key [false, true] [true, true] 1
      (merklePath xorHash key leaves3 1) (merklePath xorHash key leaves3 1)).1
    (extractMerkleCollision xorHash key [false, true] [true, true] 1
      (merklePath xorHash key leaves3 1) (merklePath xorHash key leaves3 1)).2 = true :=
  isCollision_of_merkleBreaksBinding length_xorHash (k := key) rfl (out := breakOut) (by decide)

-- Binary `encNat` layout guard for `encMerkleBindingOutput`: root and binary position, then the
-- two openings.
example (out : MerkleBindingOutput) :
    encMerkleBindingOutput out =
      encProd (encProd encBits encNat)
          (encProd (encProd encBits (encList encBits)) (encProd encBits (encList encBits)))
        ((out.root, out.position), (out.first.leaf, out.first.path),
          (out.second.leaf, out.second.path)) := rfl

private def constHash (k _ : List Bool) : List Bool := k

private def constBreaker : MerkleBindingAdversary := fun _ k =>
  pure { root := k, position := 0, first := ⟨[false], []⟩, second := ⟨[true], []⟩ }

private theorem isPPT_constBreaker : IsPPT encMerkleBindingOutput constBreaker := by
  unfold constBreaker
  ppt

/-- Merkle trees over `constHash` with one-bit leaves are not position-binding: `constBreaker`
wins at every parameter. -/
private theorem not_merklePositionBinding_constHash :
    ¬ MerklePositionBinding constHash oneBitLeaves := by
  intro h
  have hwin (n : ℕ) : 1 ≤ Game.succProbability
      (ProbComp.eval (merkleBindingGame constHash oneBitLeaves constBreaker n)) := by
    have hbne : ([false] != [true]) = true := rfl
    have heval : ProbComp.eval (merkleBindingGame constHash oneBitLeaves constBreaker n) =
        PMF.pure true := by
      simp only [merkleBindingGame, constBreaker, merkleBreaksBinding, MerkleOpening.verify_id,
        merkleVerify, merkleRootOfPath, constHash, pure_bind,
        ProbComp.eval_bind, BitString.eval_sampleList, ProbComp.eval_pure]
      simp [oneBitLeaves, hbne]
    rw [Game.succProbability, heval, PMF.pure_apply_self, ENNReal.toNNReal_one]
  exact not_negligible_const one_ne_zero
    (negligible_of_le (h.negligible constBreaker isPPT_constBreaker) hwin)

/-! ### 3. Straight-line ROM trace extraction and dual collision extraction -/

private def pathTrace (H : List Bool → List Bool → List Bool) (k : List Bool) (i : ℕ)
    (leaf : List Bool) (path : List (List Bool)) : List (List Bool × List Bool) :=
  (merkleInputs H k leaf i path).map fun q => (q, H k q)

private def fullTreeTrace (H : List Bool → List Bool → List Bool) (k : List Bool) :
    List (List Bool × List Bool) :=
  ((List.range 4).flatMap fun i =>
    pathTrace H k i (leaves4.getD i []) (merklePath H k leaves4 i)).eraseDups

private abbrev rtId : List Bool := merkleRoot idHash key leaves4
private abbrev trId : List (List Bool × List Bool) := fullTreeTrace idHash key
private abbrev trPartial : List (List Bool × List Bool) :=
  pathTrace idHash key 2 [true, false] (merklePath idHash key leaves4 2)

private def collideLeavesHash (_ x : List Bool) : List Bool :=
  polyHash (if x == [true, true] then [false, true] else x)

private abbrev rtCollide : List Bool := merkleRoot collideLeavesHash key leaves4
private abbrev pathCollide1 : List (List Bool) := merklePath collideLeavesHash key leaves4 1
private abbrev trCollide : List (List Bool × List Bool) :=
  pathTrace collideLeavesHash key 1 [false, true] pathCollide1 ++
    pathTrace collideLeavesHash key 1 [true, true] pathCollide1

example :
    TraceConsistentWith (idHash key) trId ∧
    TraceCollisionFree trId ∧
    extractTableFromTrace trId 2 rtId [] = leaves4 ∧
    extractLeafFromTrace trPartial 2 rtId 2 = some [true, false] ∧
    extractLeafFromTrace trPartial 2 rtId 0 = none ∧
    extractTraceCollision idHash key trId 2 [true, false]
      (merklePath idHash key leaves4 2) = ([], []) ∧
    TraceConsistentWith (collideLeavesHash key) trCollide ∧
    ¬ TraceCollisionFree trCollide ∧
    merkleVerify collideLeavesHash key 2 rtCollide 1 [true, true] pathCollide1 = true ∧
    extractLeafFromTrace trCollide 2 rtCollide 1 = some [false, true] ∧
    extractTraceCollision collideLeavesHash key trCollide 1 [true, true] pathCollide1 =
      ([true, true], [false, true]) := by
  decide +kernel

/-! ### 4. Superpolynomial binary positions (`2 ^ n - 1` at depth `n`) and punctured right spine -/

private def rightSpineTop (H0 : List Bool → List Bool → List Bool) (k : List Bool) (b : Bool) :
    List Bool :=
  (merkleInputs H0 k (List.replicate k.length b) (2 ^ k.length - 1)
    (List.replicate k.length (H0 k []))).headD []

private def puncturedRightSpine (H0 : List Bool → List Bool → List Bool) (k x : List Bool) :
    List Bool :=
  if 2 ≤ k.length && x == rightSpineTop H0 k true then
    H0 k (rightSpineTop H0 k false)
  else
    H0 k x

private def rightSpineOut (H0 : List Bool → List Bool → List Bool) (n : ℕ) (k : List Bool) :
    MerkleBindingOutput :=
  { root := H0 k (rightSpineTop H0 k false)
    position := 2 ^ n - 1
    first := ⟨List.replicate n false, List.replicate n (H0 k [])⟩
    second := ⟨List.replicate n true, List.replicate n (H0 k [])⟩ }

private def rightSpineAttacker (H0 : List Bool → List Bool → List Bool) :
    MerkleBindingAdversary := fun n k => pure (rightSpineOut H0 n k)

private theorem length_puncturedRightSpine {H0 : List Bool → List Bool → List Bool}
    (hlen : ∀ k x, (H0 k x).length = k.length) (k x : List Bool) :
    (puncturedRightSpine H0 k x).length = k.length := by
  unfold puncturedRightSpine
  split_ifs <;> exact hlen k _

private theorem computableInPolyTime_rightSpineTop {H0 : List Bool → List Bool → List Bool}
    (hH0 : ComputableInPolyTime (fun p : List Bool × List Bool => H0 p.1 p.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ k x, (H0 k x).length = k.length) (b : Bool) :
    ComputableInPolyTime (fun k : List Bool => rightSpineTop H0 k b) encBits encBits := by
  have _ := computableInPolyTime_merkleInputs (H := H0) (encIn := encBits) hH0 hlen
    (k := id) (leaf := fun k => List.replicate k.length b) (i := fun k => 2 ^ k.length - 1)
    (path := fun k => List.replicate k.length (H0 k []))
    (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
  realize_ppt [rightSpineTop]

private theorem computableInPolyTime_puncturedRightSpine {H0 : List Bool → List Bool → List Bool}
    (hH0 : ComputableInPolyTime (fun p : List Bool × List Bool => H0 p.1 p.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ k x, (H0 k x).length = k.length) :
    ComputableInPolyTime (fun p : List Bool × List Bool => puncturedRightSpine H0 p.1 p.2)
      (encProd encBits encBits) encBits := by
  have _ := computableInPolyTime_rightSpineTop hH0 hlen true
  have _ := computableInPolyTime_rightSpineTop hH0 hlen false
  realize_ppt [puncturedRightSpine]

private theorem isPPT_rightSpineAttacker {H0 : List Bool → List Bool → List Bool}
    (hH0 : ComputableInPolyTime (fun p : List Bool × List Bool => H0 p.1 p.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ k x, (H0 k x).length = k.length) :
    IsPPT encMerkleBindingOutput (rightSpineAttacker H0) := by
  have _ := computableInPolyTime_rightSpineTop hH0 hlen false
  realize_ppt [rightSpineAttacker, rightSpineOut]

private theorem allOnes_bit_ne_zero {m n : ℕ} (h : m < n) : ((2 ^ n - 1) / 2 ^ m) % 2 ≠ 0 := by
  have hposm : 0 < 2 ^ m := Nat.two_pow_pos m
  have hposn : 0 < 2 ^ n := Nat.two_pow_pos n
  have hposr : 0 < 2 ^ (n - m) := Nat.two_pow_pos (n - m)
  have hpos1 : 0 < 2 ^ (n - m - 1) := Nat.two_pow_pos (n - m - 1)
  have hpow : 2 ^ (n - m) * 2 ^ m = 2 ^ n := by rw [← pow_add, Nat.sub_add_cancel h.le]
  have hsub : 2 ^ (n - m) = 2 * 2 ^ (n - m - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have hdiv : (2 ^ n - 1) / 2 ^ m = 2 ^ (n - m) - 1 := by
    refine Nat.div_eq_of_lt_le ?_ ?_
    · rw [Nat.sub_mul, one_mul, hpow]
      omega
    · rw [Nat.sub_add_cancel (by omega : 1 ≤ 2 ^ (n - m)), hpow]
      omega
  rw [hdiv, hsub]
  omega

private theorem length_encProd_gt {n : ℕ} {a b : List Bool} (ha : a.length = n) :
    n < (encProd encBits encBits (a, b)).length := by
  simp only [length_encProd, encBits_apply, ha]
  omega

private theorem replicate_false_ne_true {n : ℕ} (hn : 1 ≤ n) :
    List.replicate n false ≠ List.replicate n true := by
  cases n with
  | zero => omega
  | succ m => simp [List.replicate_succ]

private theorem merkleInputs_replicate_succ (H : List Bool → List Bool → List Bool)
    (k leaf s : List Bool) {m n : ℕ} (h : m < n) :
    merkleInputs H k leaf (2 ^ n - 1) (List.replicate (m + 1) s) =
      encProd encBits encBits (s, merkleRootOfPath H k leaf (2 ^ n - 1) (List.replicate m s)) ::
        merkleInputs H k leaf (2 ^ n - 1) (List.replicate m s) := by
  rw [List.replicate_succ', merkleInputs_concat, List.length_replicate]
  simp only [allOnes_bit_ne_zero h, ↓reduceIte]

private theorem mem_merkleInputs_replicate_iff (H : List Bool → List Bool → List Bool)
    (k leaf s : List Bool) {d n : ℕ} (hd : d ≤ n) {q : List Bool} :
    q ∈ merkleInputs H k leaf (2 ^ n - 1) (List.replicate d s) ↔
      q = leaf ∨ ∃ m < d, q = encProd encBits encBits
        (s, merkleRootOfPath H k leaf (2 ^ n - 1) (List.replicate m s)) := by
  induction d with
  | zero => simp [merkleInputs]
  | succ d ih =>
    rw [merkleInputs_replicate_succ H k leaf s (by omega), List.mem_cons, ih (by omega)]
    constructor
    · rintro (rfl | rfl | ⟨m, hm, rfl⟩)
      · exact Or.inr ⟨d, Nat.lt_succ_self d, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨m, Nat.lt_succ_of_lt hm, rfl⟩
    · rintro (rfl | ⟨m, hm, rfl⟩)
      · exact Or.inr (Or.inl rfl)
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hm | rfl
        · exact Or.inr (Or.inr ⟨m, hm, rfl⟩)
        · exact Or.inl rfl

private theorem merkleInputs_congr_tail {H₁ H₂ : List Bool → List Bool → List Bool}
    {k leaf : List Bool} {i : ℕ} {path : List (List Bool)}
    (hagree : ∀ q ∈ (merkleInputs H₁ k leaf i path).tail, H₁ k q = H₂ k q) :
    merkleInputs H₁ k leaf i path = merkleInputs H₂ k leaf i path := by
  induction path using List.reverseRecOn with
  | nil => rfl
  | append_singleton path s ih =>
    have hprev : merkleInputs H₁ k leaf i path = merkleInputs H₂ k leaf i path := by
      refine ih fun q hq => hagree q ?_
      rw [merkleInputs_concat, List.tail_cons]
      exact List.mem_of_mem_tail hq
    have hhead : H₁ k ((merkleInputs H₁ k leaf i path).headD []) =
        H₂ k ((merkleInputs H₂ k leaf i path).headD []) := by
      rw [← hprev]
      apply hagree
      rw [merkleInputs_concat, List.tail_cons]
      cases hne : merkleInputs H₁ k leaf i path with
      | nil => exact (merkleInputs_ne_nil H₁ k leaf i path hne).elim
      | cons x xs => simp
    rw [merkleInputs_concat, merkleInputs_concat, hprev, merkleRootOfPath, merkleRootOfPath, hhead]

private theorem merkleBreaksBinding_puncturedRightSpine {H0 : List Bool → List Bool → List Bool}
    {leafSpace : ℕ → List Bool → Bool} (hlen : ∀ k x, (H0 k x).length = k.length) {n : ℕ}
    (hn : 2 ≤ n) {k : List Bool} (hk : k.length = n)
    (hleafF : leafSpace n (List.replicate n false) = true)
    (hleafT : leafSpace n (List.replicate n true) = true)
    (hnoF : rightSpineTop H0 k true ∉
      merkleInputs H0 k (List.replicate n false) (2 ^ n - 1) (List.replicate n (H0 k [])))
    (hnoT : rightSpineTop H0 k true ∉
      (merkleInputs H0 k (List.replicate n true) (2 ^ n - 1) (List.replicate n (H0 k []))).tail) :
    merkleBreaksBinding (puncturedRightSpine H0) leafSpace n k
      (rightSpineOut H0 n k) = true := by
  set p := List.replicate n (H0 k [])
  set i := 2 ^ n - 1
  have hH_ne {q : List Bool} (hq : q ≠ rightSpineTop H0 k true) :
      H0 k q = puncturedRightSpine H0 k q := by simp [puncturedRightSpine, hq]
  have hinF : merkleInputs H0 k (List.replicate n false) i p =
      merkleInputs (puncturedRightSpine H0) k (List.replicate n false) i p :=
    merkleInputs_congr_tail fun q hq => hH_ne fun heq => hnoF (heq ▸ List.mem_of_mem_tail hq)
  have hinT : merkleInputs H0 k (List.replicate n true) i p =
      merkleInputs (puncturedRightSpine H0) k (List.replicate n true) i p :=
    merkleInputs_congr_tail fun q hq => hH_ne fun heq => hnoT (heq ▸ hq)
  have htopF_ne : rightSpineTop H0 k false ≠ rightSpineTop H0 k true := by
    intro heq
    apply hnoF
    rw [← heq, rightSpineTop, hk]
    cases hne : merkleInputs H0 k (List.replicate n false) i p with
    | nil => exact (merkleInputs_ne_nil H0 k _ _ _ hne).elim
    | cons x xs => simp
  have hrootF : merkleRootOfPath (puncturedRightSpine H0) k (List.replicate n false) i p =
      H0 k (rightSpineTop H0 k false) := by
    have heqF : (merkleInputs H0 k (List.replicate n false) i p).headD [] =
        rightSpineTop H0 k false := by simp [rightSpineTop, hk, i, p]
    rw [merkleRootOfPath, ← hinF, heqF, ← hH_ne htopF_ne]
  have hrootT : merkleRootOfPath (puncturedRightSpine H0) k (List.replicate n true) i p =
      H0 k (rightSpineTop H0 k false) := by
    have heqT : (merkleInputs H0 k (List.replicate n true) i p).headD [] =
        rightSpineTop H0 k true := by simp [rightSpineTop, hk, i, p]
    rw [merkleRootOfPath, ← hinT, heqT, puncturedRightSpine]
    simp [hk, hn]
  have hlt : i < 2 ^ n := Nat.sub_lt (Nat.two_pow_pos n) Nat.one_pos
  have hlen_p : ∀ s ∈ p, s.length = (H0 k (rightSpineTop H0 k false)).length := fun s hs => by
    obtain rfl := List.eq_of_mem_replicate hs
    rw [hlen, hlen]
  simp only [merkleBreaksBinding, rightSpineOut, MerkleOpening.verify_mk, id_eq,
    List.length_replicate, merkleVerify_eq_true_iff, Bool.and_eq_true, bne_iff_ne, ne_eq,
    hleafF, hleafT]
  exact ⟨⟨⟨⟨trivial, trivial⟩, ⟨trivial, hlt, hlen_p, hrootF⟩⟩,
    ⟨trivial, hlt, hlen_p, hrootT⟩⟩, replicate_false_ne_true (by omega)⟩

private def shiftHash (k x : List Bool) : List Bool :=
  if x == List.replicate k.length true then
    (true :: List.replicate k.length false).take k.length
  else if k.length < x.length && (dropDelimited x).headD false then
    ((true :: dropDelimited x) ++ List.replicate k.length false).take k.length
  else
    List.replicate k.length false

private theorem length_shiftHash (k x : List Bool) : (shiftHash k x).length = k.length := by
  unfold shiftHash
  split_ifs
  · simp
  · simp only [List.length_take, List.length_append, List.length_cons, List.length_replicate]
    omega
  · simp

private theorem computableInPolyTime_shiftHash :
    ComputableInPolyTime (fun p : List Bool × List Bool => shiftHash p.1 p.2)
      (encProd encBits encBits) encBits := by
  realize_ppt [shiftHash]

private theorem shiftHash_nil {n : ℕ} (hn : 1 ≤ n) {k : List Bool} (hk : k.length = n) :
    shiftHash k [] = List.replicate n false := by
  unfold shiftHash
  rw [hk]
  cases n with
  | zero => omega
  | succ r => simp

private theorem shiftHash_rightSpine_false {n : ℕ} (hn : 2 ≤ n) {k : List Bool}
    (hk : k.length = n) (m : ℕ) (hm : m ≤ n) :
    merkleRootOfPath shiftHash k (List.replicate n false) (2 ^ n - 1)
      (List.replicate m (shiftHash k [])) = List.replicate n false := by
  induction m with
  | zero =>
    rw [List.replicate_zero, merkleRootOfPath, merkleInputs, List.foldl_nil, List.headD_cons,
      shiftHash, hk, beq_eq_false_iff_ne.mpr (replicate_false_ne_true (by omega))]
    simp
  | succ m ih =>
    rw [List.replicate_succ', merkleRootOfPath_concat, List.length_replicate,
      ite_eq_right (fun hc => (allOnes_bit_ne_zero (by omega) hc).elim),
      ih (by omega), shiftHash_nil (by omega) hk]
    have hgt := length_encProd_gt (b := List.replicate n false)
      (List.length_replicate (n := n) (a := false))
    have hne : encProd encBits encBits (List.replicate n false, List.replicate n false) ≠
        List.replicate n true := fun h => by
      have hlen := congrArg List.length h
      rw [List.length_replicate] at hlen
      omega
    have hhead : (List.replicate n false).headD false = false := by
      cases n with
      | zero => omega
      | succ r => simp [List.replicate_succ]
    unfold shiftHash
    rw [hk, beq_eq_false_iff_ne.mpr hne, encProd_apply, dropDelimited_delimit_append,
      encBits_apply, hhead]
    simp

private theorem shiftHash_rightSpine_true {n : ℕ} (hn : 2 ≤ n) {k : List Bool}
    (hk : k.length = n) (m : ℕ) (hm : m < n) :
    merkleRootOfPath shiftHash k (List.replicate n true) (2 ^ n - 1)
      (List.replicate m (shiftHash k [])) =
      List.replicate (m + 1) true ++ List.replicate (n - 1 - m) false := by
  induction m with
  | zero =>
    rw [List.replicate_zero, merkleRootOfPath, merkleInputs, List.foldl_nil, List.headD_cons,
      shiftHash, hk]
    simp only [beq_self_eq_true, ↓reduceIte, Nat.sub_zero]
    cases n with
    | zero => omega
    | succ r => simp [List.take_replicate]
  | succ m ih =>
    rw [List.replicate_succ', merkleRootOfPath_concat, List.length_replicate,
      ite_eq_right (fun hc => (allOnes_bit_ne_zero (by omega) hc).elim),
      ih (by omega), shiftHash_nil (by omega) hk]
    set prev := List.replicate (m + 1) true ++ List.replicate (n - 1 - m) false
    have hprev_len : prev.length = n := by
      simp only [prev, List.length_append, List.length_replicate]
      omega
    have hlen_gt := length_encProd_gt (b := prev) (List.length_replicate (n := n) (a := false))
    have hne : encProd encBits encBits (List.replicate n false, prev) ≠ List.replicate n true := by
      intro h
      have hlen := congrArg List.length h
      rw [List.length_replicate] at hlen
      omega
    have hhead : prev.headD false = true := by simp [prev, List.replicate_succ]
    unfold shiftHash
    rw [hk, beq_eq_false_iff_ne.mpr hne, decide_eq_true hlen_gt]
    simp only [Bool.false_eq_true, ↓reduceIte, encProd_apply, dropDelimited_delimit_append,
      encBits_apply, hhead, Bool.and_self]
    have hcons : true :: prev =
        List.replicate (m + 2) true ++ List.replicate (n - 1 - m) false := by
      simp [prev, List.replicate_succ]
    rw [List.take_append_of_le_length (by simp [hprev_len]), hcons, List.take_append,
      List.take_of_length_le (by rw [List.length_replicate]; omega), List.length_replicate,
      List.take_replicate, show min (n - (m + 2)) (n - 1 - m) = n - 1 - (m + 1) by omega]

private theorem merkleBreaksBinding_punctured_shiftHash {leafSpace : ℕ → List Bool → Bool}
    {n : ℕ} (hn : 2 ≤ n) {k : List Bool} (hk : k.length = n)
    (hleafF : leafSpace n (List.replicate n false) = true)
    (hleafT : leafSpace n (List.replicate n true) = true) :
    merkleBreaksBinding (puncturedRightSpine shiftHash) leafSpace n k
      (rightSpineOut shiftHash n k) = true := by
  have htop : rightSpineTop shiftHash k true =
      encProd encBits encBits (shiftHash k [], List.replicate n true) := by
    rw [rightSpineTop, hk, show n = (n - 1) + 1 by omega,
      merkleInputs_replicate_succ shiftHash k _ _ (by omega), List.headD_cons,
      show (n - 1) + 1 = n by omega, shiftHash_rightSpine_true hn hk (n - 1) (by omega)]
    simp [show n - 1 + 1 = n by omega]
  have hgt : n < (rightSpineTop shiftHash k true).length :=
    htop ▸ length_encProd_gt ((length_shiftHash k []).trans hk)
  refine merkleBreaksBinding_puncturedRightSpine length_shiftHash hn hk hleafF hleafT ?_ ?_
  · rw [mem_merkleInputs_replicate_iff _ _ _ _ le_rfl]
    rintro (heq | ⟨m, hm, heq⟩)
    · have hlen := congrArg List.length heq
      rw [List.length_replicate] at hlen
      omega
    · have hroot := congrArg Prod.snd ((encProd encBits encBits).injective (htop.symm.trans heq))
      rw [shiftHash_rightSpine_false hn hk m hm.le] at hroot
      exact replicate_false_ne_true (by omega) hroot.symm
  · rw [show n = (n - 1) + 1 by omega, merkleInputs_replicate_succ shiftHash k _ _ (by omega),
      List.tail_cons, show (n - 1) + 1 = n by omega,
      mem_merkleInputs_replicate_iff _ _ _ _ (by omega)]
    rintro (heq | ⟨m, hm, heq⟩)
    · have hlen := congrArg List.length heq
      rw [List.length_replicate] at hlen
      omega
    · have hroot := congrArg Prod.snd ((encProd encBits encBits).injective (htop.symm.trans heq))
      dsimp only at hroot
      rw [shiftHash_rightSpine_true hn hk m (by omega)] at hroot
      have hfalse : false ∈ List.replicate (m + 1) true ++ List.replicate (n - 1 - m) false :=
        List.mem_append_right _ (List.mem_replicate.mpr ⟨by omega, rfl⟩)
      rw [← hroot] at hfalse
      simp at hfalse

private theorem merkleRootOfPath_replicate_add (H : List Bool → List Bool → List Bool)
    (k leaf s : List Bool) {r m n : ℕ} (h : r + m ≤ n) :
    merkleRootOfPath H k
      ((merkleInputs H k leaf (2 ^ n - 1) (List.replicate r s)).headD [])
      (2 ^ n - 1) (List.replicate m s) =
      merkleRootOfPath H k leaf (2 ^ n - 1) (List.replicate (r + m) s) := by
  induction m with
  | zero => simp [merkleRootOfPath, merkleInputs]
  | succ m ih =>
    rw [show r + (m + 1) = (r + m) + 1 by omega, List.replicate_succ', List.replicate_succ',
      merkleRootOfPath_concat, merkleRootOfPath_concat, List.length_replicate,
      List.length_replicate,
      ite_eq_right (fun hc => (allOnes_bit_ne_zero (by omega) hc).elim),
      ite_eq_right (fun hc => (allOnes_bit_ne_zero (by omega) hc).elim), ih (by omega)]

private def spineCandidate (H0 : List Bool → List Bool → List Bool) (n : ℕ) (k : List Bool)
    (b : Bool) (m : ℕ) : List Bool × List Bool :=
  let s := H0 k []
  let mid := (merkleInputs H0 k (List.replicate n true) (2 ^ n - 1)
    (List.replicate (n - 1 - m) s)).headD []
  extractMerkleCollision H0 k (List.replicate n b) mid (2 ^ n - 1)
    (List.replicate m s) (List.replicate m s)

private def spineCollision (H0 : List Bool → List Bool → List Bool) (n : ℕ) (k : List Bool) :
    List Bool × List Bool :=
  let cands := (List.range n).map (spineCandidate H0 n k false) ++
    (List.range n).map (spineCandidate H0 n k true)
  (cands.find? fun p => p.1 != p.2 && H0 k p.1 == H0 k p.2).getD ([], [])

private theorem isPPT_spineCollisionFinder {H0 : List Bool → List Bool → List Bool}
    (hH0 : ComputableInPolyTime (fun p : List Bool × List Bool => H0 p.1 p.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ k x, (H0 k x).length = k.length) :
    IsPPT (encProd encBits encBits) (fun n k => pure (spineCollision H0 n k)) := by
  have _ := computableInPolyTime_merkleInputs (H := H0)
    (encIn := encProd (encProd encUnary encBits) encUnary) hH0 hlen
    (k := fun p : (ℕ × List Bool) × ℕ => p.1.2)
    (leaf := fun p : (ℕ × List Bool) × ℕ => List.replicate p.1.1 true)
    (i := fun p : (ℕ × List Bool) × ℕ => 2 ^ p.1.1 - 1)
    (path := fun p : (ℕ × List Bool) × ℕ => List.replicate (p.1.1 - 1 - p.2) (H0 p.1.2 []))
    (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
  have _ := computableInPolyTime_extractMerkleCollision (H := H0) hH0 hlen
  realize_ppt [spineCollision, spineCandidate]

private theorem isCollision_spineCollision_of_root_eq {H0 : List Bool → List Bool → List Bool}
    (hlen : ∀ k x, (H0 k x).length = k.length) {n : ℕ} (hn : 2 ≤ n) {k : List Bool}
    (hk : k.length = n) {b : Bool} {m : ℕ} (hm : m < n) (hbm : ¬ (b = true ∧ m = n - 1))
    (hroot : merkleRootOfPath H0 k (List.replicate n b) (2 ^ n - 1) (List.replicate m (H0 k [])) =
      merkleRootOfPath H0 k (List.replicate n true) (2 ^ n - 1)
        (List.replicate (n - 1) (H0 k []))) :
    isCollision H0 (fun _ _ => true) n k (spineCollision H0 n k).1 (spineCollision H0 n k).2 =
      true := by
  set s := H0 k []
  set mid := (merkleInputs H0 k (List.replicate n true) (2 ^ n - 1)
    (List.replicate (n - 1 - m) s)).headD []
  have hmid_ne : List.replicate n b ≠ mid := by
    by_cases hr : n - 1 - m = 0
    · have hb : b = false := by
        cases b
        · rfl
        · exact (hbm ⟨rfl, by omega⟩).elim
      subst hb
      simpa [mid, hr, merkleInputs] using replicate_false_ne_true (by omega)
    · intro heq
      set t := n - 1 - m - 1
      have hstep : mid = encProd encBits encBits
          (s, merkleRootOfPath H0 k (List.replicate n true) (2 ^ n - 1) (List.replicate t s)) := by
        simp only [mid, show n - 1 - m = t + 1 by omega]
        rw [merkleInputs_replicate_succ H0 k _ _ (by omega), List.headD_cons]
      have hgt := length_encProd_gt (a := s)
        (b := merkleRootOfPath H0 k (List.replicate n true) (2 ^ n - 1) (List.replicate t s))
        ((hlen k []).trans hk)
      have hlen_eq := congrArg List.length (heq.trans hstep)
      rw [List.length_replicate] at hlen_eq
      omega
  have hroot_mid : merkleRootOfPath H0 k (List.replicate n b) (2 ^ n - 1) (List.replicate m s) =
      merkleRootOfPath H0 k mid (2 ^ n - 1) (List.replicate m s) := by
    rw [hroot, merkleRootOfPath_replicate_add H0 k _ s (by omega),
      show n - 1 - m + m = n - 1 by omega]
  have hcol := isCollision_extractMerkleCollision (H := H0) (k := k) n rfl hmid_ne hroot_mid
  set cands := (List.range n).map (spineCandidate H0 n k false) ++
    (List.range n).map (spineCandidate H0 n k true)
  have hmem : spineCandidate H0 n k b m ∈ cands := by
    cases b
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨m, List.mem_range.mpr hm, rfl⟩)
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨m, List.mem_range.mpr hm, rfl⟩)
  have hsome : (cands.find? fun p => p.1 != p.2 && H0 k p.1 == H0 k p.2).isSome :=
    List.find?_isSome.mpr ⟨spineCandidate H0 n k b m, hmem, by
      simpa [isCollision, spineCandidate, s, mid] using hcol⟩
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp hsome
  simpa [spineCollision, cands, hp, isCollision] using List.find?_some hp

private theorem breaks_or_spineCollision {H0 : List Bool → List Bool → List Bool}
    {leafSpace : ℕ → List Bool → Bool} (hlen : ∀ k x, (H0 k x).length = k.length) {n : ℕ}
    (hn : 2 ≤ n) {k : List Bool} (hk : k.length = n)
    (hleafF : leafSpace n (List.replicate n false) = true)
    (hleafT : leafSpace n (List.replicate n true) = true) :
    merkleBreaksBinding (puncturedRightSpine H0) leafSpace n k (rightSpineOut H0 n k) = true ∨
      isCollision H0 (fun _ _ => true) n k (spineCollision H0 n k).1 (spineCollision H0 n k).2 =
        true := by
  have htop_eq : rightSpineTop H0 k true = encProd encBits encBits
      (H0 k [], merkleRootOfPath H0 k (List.replicate n true) (2 ^ n - 1)
        (List.replicate (n - 1) (H0 k []))) := by
    rw [rightSpineTop, hk, show n = (n - 1) + 1 by omega,
      merkleInputs_replicate_succ H0 k _ _ (by omega), List.headD_cons,
      show (n - 1) + 1 = n by omega]
  have hgt : n < (rightSpineTop H0 k true).length :=
    htop_eq ▸ length_encProd_gt ((hlen k []).trans hk)
  by_cases hF : rightSpineTop H0 k true ∈
      merkleInputs H0 k (List.replicate n false) (2 ^ n - 1) (List.replicate n (H0 k []))
  · right
    rcases (mem_merkleInputs_replicate_iff _ _ _ _ le_rfl).mp hF with heq | ⟨m, hm, heq⟩
    · have hlen_eq := congrArg List.length heq
      rw [List.length_replicate] at hlen_eq
      omega
    · exact isCollision_spineCollision_of_root_eq hlen hn hk hm (by simp)
        (congrArg Prod.snd ((encProd encBits encBits).injective (htop_eq.symm.trans heq))).symm
  · by_cases hT : rightSpineTop H0 k true ∈
        (merkleInputs H0 k (List.replicate n true) (2 ^ n - 1) (List.replicate n (H0 k []))).tail
    · right
      rw [show n = (n - 1) + 1 by omega, merkleInputs_replicate_succ H0 k _ _ (by omega),
        List.tail_cons, show (n - 1) + 1 = n by omega,
        mem_merkleInputs_replicate_iff _ _ _ _ (by omega)] at hT
      rcases hT with heq | ⟨m, hm, heq⟩
      · have hlen_eq := congrArg List.length heq
        rw [List.length_replicate] at hlen_eq
        omega
      · exact isCollision_spineCollision_of_root_eq hlen hn hk (by omega) (by omega)
          (congrArg Prod.snd ((encProd encBits encBits).injective (htop_eq.symm.trans heq))).symm
    · exact Or.inl (merkleBreaksBinding_puncturedRightSpine hlen hn hk hleafF hleafT hF hT)

-- Positive PPT witness opening superpolynomial position `2 ^ n - 1` at depth `d = n`, accepted by
-- `merkleVerify` under `shiftHash`.
example :
    IsPPT encMerkleBindingOutput (rightSpineAttacker shiftHash) ∧
    (∀ (n : ℕ) (k : List Bool), 1 ≤ n → k.length = n →
      merkleVerify shiftHash k n (shiftHash k (rightSpineTop shiftHash k false)) (2 ^ n - 1)
        (List.replicate n false) (List.replicate n (shiftHash k [])) = true) := by
  refine ⟨isPPT_rightSpineAttacker computableInPolyTime_shiftHash length_shiftHash,
    fun n k hn hk => merkleVerify_eq_true_iff.mpr ⟨by simp,
      Nat.sub_lt (Nat.two_pow_pos n) Nat.one_pos, fun s hs => by
        obtain rfl := List.eq_of_mem_replicate hs
        rw [length_shiftHash, length_shiftHash], by
        rw [merkleRootOfPath, rightSpineTop, hk]⟩⟩

-- Negative witness (assumption-free, concrete): `puncturedRightSpine shiftHash` is polytime and
-- length-preserving, yet `rightSpineAttacker shiftHash` breaks `MerklePositionBinding` with
-- probability `1` for every `n ≥ 2`.
example :
    let leafSpace : ℕ → List Bool → Bool := fun n x =>
      (x == List.replicate n false) || (x == List.replicate n true)
    ComputableInPolyTime (fun p : List Bool × List Bool => puncturedRightSpine shiftHash p.1 p.2)
      (encProd encBits encBits) encBits ∧
    (∀ k x, (puncturedRightSpine shiftHash k x).length = k.length) ∧
    ¬ MerklePositionBinding (puncturedRightSpine shiftHash) leafSpace := by
  intro leafSpace
  refine ⟨computableInPolyTime_puncturedRightSpine computableInPolyTime_shiftHash length_shiftHash,
    length_puncturedRightSpine length_shiftHash, fun hbind => ?_⟩
  have hwin (n : ℕ) : 1 ≤ Game.succProbability (ProbComp.eval
      (merkleBindingGame (puncturedRightSpine shiftHash) leafSpace
        (rightSpineAttacker shiftHash) (n + 2))) := by
    have heval : ProbComp.eval (merkleBindingGame (puncturedRightSpine shiftHash) leafSpace
        (rightSpineAttacker shiftHash) (n + 2)) = PMF.pure true := by
      simp only [pmf_norm, merkleBindingGame, rightSpineAttacker, BitString.eval_sampleList]
      rw [← PMF.bind_const (BitString.uniformList (n + 2)) (PMF.pure true)]
      exact Probability.PMF.bind_congr_on_support _ _ _ fun k hk => by
        rw [merkleBreaksBinding_punctured_shiftHash (by omega)
          (BitString.length_of_mem_support_uniformList hk) (by simp [leafSpace])
          (by simp [leafSpace])]
    rw [Game.succProbability, heval, PMF.pure_apply_self, ENNReal.toNNReal_one]
  exact not_negligible_const one_ne_zero (negligible_of_le
    ((hbind.negligible _ (isPPT_rightSpineAttacker computableInPolyTime_shiftHash
      length_shiftHash)).shift 2) hwin)

-- Negative witness (general `HashFamily H0`): for any collision-resistant `HashFamily H0`, the
-- punctured right-spine hash `puncturedRightSpine H0` is polytime and length-preserving, yet
-- `rightSpineAttacker H0` breaks `MerklePositionBinding` with probability `1 - negl(n)`.
example {H0 : List Bool → List Bool → List Bool} (hH0 : HashFamily H0) :
    let leafSpace : ℕ → List Bool → Bool := fun n x =>
      (x == List.replicate n false) || (x == List.replicate n true)
    ComputableInPolyTime (fun p : List Bool × List Bool => puncturedRightSpine H0 p.1 p.2)
      (encProd encBits encBits) encBits ∧
    (∀ k x, (puncturedRightSpine H0 k x).length = k.length) ∧
    ¬ MerklePositionBinding (puncturedRightSpine H0) leafSpace := by
  intro leafSpace
  refine ⟨computableInPolyTime_puncturedRightSpine hH0.polyTime hH0.length_eq,
    length_puncturedRightSpine hH0.length_eq, fun hbind => ?_⟩
  have hsum (n : ℕ) : 1 ≤
      Game.succProbability (ProbComp.eval (merkleBindingGame (puncturedRightSpine H0) leafSpace
        (rightSpineAttacker H0) (n + 2))) +
      Game.succProbability (ProbComp.eval (collisionGame H0 (fun _ _ => true)
        (fun m k => pure (spineCollision H0 m k)) (n + 2))) := by
    have henn : (1 : ENNReal) ≤
        (ProbComp.eval (merkleBindingGame (puncturedRightSpine H0) leafSpace
          (rightSpineAttacker H0) (n + 2))) true +
        (ProbComp.eval (collisionGame H0 (fun _ _ => true)
          (fun m k => pure (spineCollision H0 m k)) (n + 2))) true := by
      simp only [pmf_norm, merkleBindingGame, collisionGame, rightSpineAttacker,
        BitString.eval_sampleList, PMF.bind_apply]
      rw [← tsum_add, ← (BitString.uniformList (n + 2)).tsum_coe]
      refine tsum_le_tsum fun k => ?_
      by_cases hk : k ∈ (BitString.uniformList (n + 2)).support
      · rw [← mul_add]
        have hone : (1 : ENNReal) ≤
            (PMF.pure (merkleBreaksBinding (puncturedRightSpine H0) leafSpace (n + 2) k
              (rightSpineOut H0 (n + 2) k))) true +
            (PMF.pure (isCollision H0 (fun _ _ => true) (n + 2) k
              (spineCollision H0 (n + 2) k).1 (spineCollision H0 (n + 2) k).2)) true := by
          rcases breaks_or_spineCollision (leafSpace := leafSpace) hH0.length_eq (by omega)
              (BitString.length_of_mem_support_uniformList hk) (by simp [leafSpace])
              (by simp [leafSpace]) with h1 | h2
          · simp [h1]
          · simp [h2]
        simpa only [mul_one] using mul_le_mul_right hone ((BitString.uniformList (n + 2)) k)
      · rw [PMF.mem_support_iff, not_not] at hk
        simp [hk]
    have hto := ENNReal.toNNReal_mono (ENNReal.add_ne_top.mpr ⟨PMF.apply_ne_top _ _,
      PMF.apply_ne_top _ _⟩) henn
    rwa [ENNReal.toNNReal_one, ENNReal.toNNReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
      at hto
  have hnegB := hbind.negligible _ (isPPT_rightSpineAttacker hH0.polyTime hH0.length_eq)
  have hnegC := hH0.collisionResistant.negligible _
    (isPPT_spineCollisionFinder hH0.polyTime hH0.length_eq)
  exact not_negligible_const one_ne_zero (negligible_of_le ((hnegB.add hnegC).shift 2) hsum)

end CslibFrontierTests.Crypto.MerkleBinding
