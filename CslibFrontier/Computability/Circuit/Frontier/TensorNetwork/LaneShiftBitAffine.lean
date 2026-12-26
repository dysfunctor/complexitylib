/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LaneShiftChargedBits
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LaneShiftVisitOrder
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LocalDecodeWords
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LaneShiftTape

/-!
# Guess bits of a lane orbit as affine-XOR tables

Translating a terminal lane by `s` moves the bits of a charged guess tape by the permutation
`PlacementTable.NativeBlock.bitShift`. Every lane on the way, from the terminal lane to the input
lane of a shrinking stage, embeds the terminal lane by prepending zero bits
(`BlockTables.isPrefixZeroEmbed_iterationLaneEmbed`), and the lane occupies the low bits of every
row, region and bundle number. So for a fixed bit the moved position depends on `s` only through an
exclusive or: it is `offset + (mask ^^^ s) * stride` for three numbers that do not depend on `s`.

A head reads the guess bits of a terminal position `(b, s)` as the union halo bits of the base
`(b, 0)` of its orbit, moved by the lane `s` (`BlockTables.orbitEmbedding`). It can therefore read
them from a static table of triples (`BlockTables.orbitHaloEntry`), one per union halo bit.

## Main definitions

* `IsPrefixZeroEmbed`: a lane embedding that prepends zero bits.
* `BlockTables.orbitEmbedding`: the guess bits read at a terminal position.
* `BlockTables.orbitHaloEntry`: the affine-XOR triple of each of these bits.

## Main results

* `BlockTables.isPrefixZeroEmbed_iterationLaneEmbed`: the input lane of every block prepends zero
  bits to the terminal lane.
* `IsPrefixZeroEmbed.lsbValue_zipWith_xor`: XOR with an embedded lane is XOR with a shifted number.
* `BlockTables.orbitEmbedding_eq_xor`: the guess bits read at `(b, s)` are given by the triples.
* `BlockTables.orbitHaloEntry_bounds`: the offset is below the tape length, the stride at most the
  tape length, and the mask below `2 ^ r`.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane

/-! ### Lanes that prepend zero bits -/

/-- A lane embedding `f : BitString r → BitString m` that prepends `m - r` false bits, so that the
number of `f s` is the number of `s` shifted up by `m - r` bits. -/
@[expose] def IsPrefixZeroEmbed {r m : ℕ} (f : BitString r → BitString m) : Prop :=
  ∀ s, List.ofFn (f s) = List.replicate (m - r) false ++ List.ofFn s

namespace IsPrefixZeroEmbed

variable {r m : ℕ} {f : BitString r → BitString m}

private theorem le (hf : IsPrefixZeroEmbed f) : r ≤ m := by
  have := congrArg List.length (hf 0)
  simp only [List.length_ofFn, List.length_append, List.length_replicate] at this
  omega

private theorem id (r : ℕ) : IsPrefixZeroEmbed (fun s : BitString r => s) := fun s => by simp

private theorem comp {r₁ r₂ r₃ : ℕ} {f : BitString r₁ → BitString r₂}
    {g : BitString r₂ → BitString r₃} (hf : IsPrefixZeroEmbed f) (hg : IsPrefixZeroEmbed g) :
    IsPrefixZeroEmbed (g ∘ f) := fun s => by
  have := hf.le
  have := hg.le
  rw [Function.comp_apply, hg, hf, ← List.append_assoc, ← List.replicate_add]
  congr 2
  omega

private theorem append_zero (p r : ℕ) :
    IsPrefixZeroEmbed (fun s : BitString r => (Fin.append (0 : BitString p) s)) := fun s => by
  rw [List.ofFn_fin_append, Nat.add_sub_cancel]
  exact congrArg (· ++ List.ofFn s) (List.ofFn_const p false)

/-- The number of an embedded lane is the number of the lane shifted past the zero bits. -/
private theorem val_equivFin (hf : IsPrefixZeroEmbed f) (s : BitString r) :
    (BitString.equivFin m (f s)).val = (BitString.equivFin r s).val * 2 ^ (m - r) := by
  rw [← BitString.lsbValue_ofFn, hf s, BitString.lsbValue_append, List.length_replicate,
    BitString.lsbValue_ofFn, BitString.lsbValue_replicate_false, Nat.zero_add, Nat.mul_comm]

end IsPrefixZeroEmbed

private theorem isPrefixZeroEmbed_historyLaneEmbed (port suffix : ℕ) (js : List ℕ) :
    IsPrefixZeroEmbed (historyLaneEmbed port suffix js) := by
  induction js with
  | nil => exact IsPrefixZeroEmbed.id _
  | cons j js ih =>
    exact ih.comp (((IsPrefixZeroEmbed.append_zero _ _).comp
      (IsPrefixZeroEmbed.append_zero j _)).comp (IsPrefixZeroEmbed.append_zero _ _))

/-- **The input lane of every block prepends zero bits to the terminal lane.** -/
theorem BlockTables.isPrefixZeroEmbed_iterationLaneEmbed {K D : Type} [Fintype D]
    (T : BlockTables K D) (r depth : ℕ) : IsPrefixZeroEmbed (T.iterationLaneEmbed r depth) := by
  induction depth with
  | zero => exact IsPrefixZeroEmbed.id r
  | succ depth ih =>
    exact ih.comp ((IsPrefixZeroEmbed.append_zero _ _).comp
      (isPrefixZeroEmbed_historyLaneEmbed _ _ _))

/-- Exclusive or with `b * 2 ^ p` changes only the part of `a` above bit `p`. -/
private theorem xor_mul_two_pow (a b p : ℕ) :
    a ^^^ (b * 2 ^ p) = a % 2 ^ p + ((a / 2 ^ p) ^^^ b) * 2 ^ p := by
  rw [← Nat.mod_add_div (a ^^^ _) (2 ^ p), Nat.xor_mod_two_pow, Nat.xor_div_two_pow,
    Nat.mul_mod_left, Nat.xor_zero, Nat.mul_div_cancel _ (Nat.two_pow_pos p), Nat.mul_comm]

private theorem lsbValue_zipWith_xor {a b : List Bool} (h : a.length = b.length) :
    BitString.lsbValue (List.zipWith xor a b) = BitString.lsbValue a ^^^ BitString.lsbValue b := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [Nat.testBit_xor, BitString.testBit_lsbValue, BitString.testBit_lsbValue,
    BitString.testBit_lsbValue]
  by_cases hi : i < a.length
  · simp [List.getD_eq_getElem?_getD, hi, h ▸ hi]
  · simp [List.getD_eq_getElem?_getD, Nat.le_of_not_lt hi, h ▸ Nat.le_of_not_lt hi]

/-- **XOR with an embedded lane**: for a seed of length `m`, XOR with the lane `f s` is XOR with
the number of `s` shifted past the zero bits. -/
theorem IsPrefixZeroEmbed.lsbValue_zipWith_xor {r m : ℕ} {f : BitString r → BitString m}
    (hf : IsPrefixZeroEmbed f) {seed : List Bool} (hlen : seed.length = m) (s : BitString r) :
    BitString.lsbValue (List.zipWith xor seed (List.ofFn (f s))) =
      BitString.lsbValue seed ^^^ ((BitString.equivFin r s).val <<< (m - r)) := by
  rw [BinaryLane.lsbValue_zipWith_xor (by rw [List.length_ofFn, hlen]), BitString.lsbValue_ofFn,
    hf.val_equivFin s, Nat.shiftLeft_eq]

/-! ### Affine-XOR tables -/

/-- The value `offset + (mask ^^^ x) * stride` of a triple `(offset, mask, stride)` at `x`. -/
private abbrev affineXor (e : ℕ × ℕ × ℕ) (x : ℕ) : ℕ := e.1 + (e.2.1 ^^^ x) * e.2.2

/-- The triple of index `i` when the low `m` bits of the index hold a lane, translated by a lane
of `r` bits that prepends zero bits. -/
private def laneAffine (r m i : ℕ) : ℕ × ℕ × ℕ :=
  (i / 2 ^ m * 2 ^ m + i % 2 ^ m % 2 ^ (m - r), i % 2 ^ m / 2 ^ (m - r), 2 ^ (m - r))

/-- The triple of index `i` of an array of rows of width `w`, when row `a` moves as `E a`. -/
private def blockAffine (w : ℕ) (E : ℕ → ℕ × ℕ × ℕ) (i : ℕ) : ℕ × ℕ × ℕ :=
  ((E (i / w)).1 * w + i % w, (E (i / w)).2.1, (E (i / w)).2.2 * w)

/-- The triple of index `i` of two arrays side by side, the first of length `A`. -/
private def splitAffine (A : ℕ) (E E' : ℕ → ℕ × ℕ × ℕ) (i : ℕ) : ℕ × ℕ × ℕ :=
  if i < A then E i else (A + (E' (i - A)).1, (E' (i - A)).2)

/-- A permutation that moves every index `i` to `affineXor (E i) x`. -/
private def Realizes {N : ℕ} (σ : Equiv.Perm (Fin N)) (E : ℕ → ℕ × ℕ × ℕ) (x : ℕ) : Prop :=
  ∀ i, (σ i).val = affineXor (E i) x

/-- The masks of a table are below `2 ^ r` and its strides at most its length `N`. -/
private def Bounded (r N : ℕ) (E : ℕ → ℕ × ℕ × ℕ) : Prop :=
  ∀ i < N, (E i).2.1 < 2 ^ r ∧ (E i).2.2 ≤ N

private theorem realizes_lane {r m N : ℕ} {f : BitString r → BitString m}
    (hf : IsPrefixZeroEmbed f) (s : BitString r) (σ : Equiv.Perm (Fin (N * 2 ^ m)))
    (hσ : ∀ a g, σ (finProdFinEquiv (a, BitString.equivFin m g)) =
      finProdFinEquiv (a, BitString.equivFin m (g + f s))) :
    Realizes σ (laneAffine r m) (BitString.equivFin r s).val := by
  intro i
  obtain ⟨⟨a, k⟩, rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨g, rfl⟩ := (BitString.equivFin m).surjective k
  have hg := (BitString.equivFin m g).isLt
  rw [hσ, finProdFinEquiv_apply_val, finProdFinEquiv_apply_val, BitString.val_equivFin_add,
    hf.val_equivFin, xor_mul_two_pow]
  simp only [affineXor, laneAffine, Nat.add_mul_div_left _ _ (Nat.two_pow_pos m),
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hg, Nat.div_eq_of_lt hg]
  ring

private theorem bounded_lane (r m N : ℕ) : Bounded r (N * 2 ^ m) (laneAffine r m) := by
  intro i hi
  refine ⟨?_, ?_⟩
  · rw [laneAffine, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← pow_add]
    exact (Nat.mod_lt _ (Nat.two_pow_pos m)).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  · have hN : 0 < N := Nat.pos_of_mul_pos_right (Nat.zero_lt_of_lt hi)
    exact (Nat.pow_le_pow_right (by decide) (Nat.sub_le ..)).trans (Nat.le_mul_of_pos_left _ hN)

private theorem realizes_block {len w x : ℕ} {E : ℕ → ℕ × ℕ × ℕ} (σ : Equiv.Perm (Fin (len * w)))
    (P : Equiv.Perm (Fin len)) (hσ : ∀ a b, σ (finProdFinEquiv (a, b)) = finProdFinEquiv (P a, b))
    (hP : Realizes P E x) : Realizes σ (blockAffine w E) x := by
  intro i
  obtain ⟨⟨a, b⟩, rfl⟩ := finProdFinEquiv.surjective i
  have hb := b.isLt
  rw [hσ, finProdFinEquiv_apply_val, finProdFinEquiv_apply_val, hP]
  simp only [affineXor, blockAffine, Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt hb),
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb, Nat.div_eq_of_lt hb, Nat.zero_add]
  ring

private theorem bounded_block {r len w : ℕ} {E : ℕ → ℕ × ℕ × ℕ} (hE : Bounded r len E) :
    Bounded r (len * w) (blockAffine w E) := by
  intro i hi
  have hw : 0 < w := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt hi)
  have := hE (i / w) ((Nat.div_lt_iff_lt_mul hw).mpr hi)
  exact ⟨this.1, Nat.mul_le_mul_right w this.2⟩

private theorem realizes_split {A c x : ℕ} {E E' : ℕ → ℕ × ℕ × ℕ}
    (σ : Equiv.Perm (Fin (A + c))) (P : Equiv.Perm (Fin A)) (Q : Equiv.Perm (Fin c))
    (hl : ∀ i, σ (Fin.castAdd c i) = Fin.castAdd c (P i))
    (hr : ∀ i, σ (Fin.natAdd A i) = Fin.natAdd A (Q i))
    (hP : Realizes P E x) (hQ : Realizes Q E' x) : Realizes σ (splitAffine A E E') x := by
  intro i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · rw [hl, Fin.val_castAdd, hP i, Fin.val_castAdd]
    simp [splitAffine]
  · rw [hr, Fin.val_natAdd, hQ i, Fin.val_natAdd]
    simp only [splitAffine, Nat.not_lt.mpr (Nat.le_add_right A i.val), ite_false,
      Nat.add_sub_cancel_left, affineXor]
    omega

private theorem bounded_split {r A c : ℕ} {E E' : ℕ → ℕ × ℕ × ℕ} (hE : Bounded r A E)
    (hE' : Bounded r c E') : Bounded r (A + c) (splitAffine A E E') := by
  intro i hi
  unfold splitAffine
  split_ifs with h
  · exact (hE i h).imp_right (·.trans (Nat.le_add_right ..))
  · exact (hE' (i - A) (by omega)).imp_right (·.trans (Nat.le_add_left ..))

private theorem realizes_finCongr {N N' x : ℕ} {E : ℕ → ℕ × ℕ × ℕ} (h : N = N')
    {σ : Equiv.Perm (Fin N)} (hσ : Realizes σ E x) : Realizes ((finCongr h).permCongr σ) E x :=
  fun i => hσ (Fin.cast h.symm i)

/-- A permutation of a sum of two intervals, given on each of them. -/
private theorem permCongr_sumCongr_castAdd {a b : ℕ} (P : Equiv.Perm (Fin a))
    (Q : Equiv.Perm (Fin b)) (i : Fin a) :
    finSumFinEquiv.permCongr (Equiv.sumCongr P Q) (Fin.castAdd b i) = Fin.castAdd b (P i) := by
  simp [Equiv.permCongr_apply]

private theorem permCongr_sumCongr_natAdd {a b : ℕ} (P : Equiv.Perm (Fin a))
    (Q : Equiv.Perm (Fin b)) (i : Fin b) :
    finSumFinEquiv.permCongr (Equiv.sumCongr P Q) (Fin.natAdd a i) = Fin.natAdd a (Q i) := by
  simp [Equiv.permCongr_apply]

private theorem permCongr_prodCongr {a b : ℕ} (P : Equiv.Perm (Fin a)) (i : Fin a) (j : Fin b) :
    finProdFinEquiv.permCongr (P.prodCongr (Equiv.refl _)) (finProdFinEquiv (i, j)) =
      finProdFinEquiv (P i, j) := by
  simp [Equiv.permCongr_apply]

/-! ### The rows of a shrinking tape -/

open Geometry ShrinkVertexStep in
/-- The triples of the row permutation of a shrinking tape. -/
private def rowsAffine (r port suffix : ℕ) : List ℕ → ℕ → ℕ → ℕ × ℕ × ℕ
  | [], _ => fun i => (i, 0, 0)
  | j :: js, n =>
    splitAffine (bundleCount n j (laneBits port suffix js) * (3 * quarter (2 ^ j)))
      (blockAffine (3 * quarter (2 ^ j)) (laneAffine r (laneBits port suffix js)))
      (rowsAffine r port suffix js (n * 2 ^ tagBits (2 ^ j)))

open Geometry ShrinkVertexStep in
private theorem realizes_rowsPerm {r port suffix : ℕ} {f : BitString r → BitString (port + suffix)}
    (hf : IsPrefixZeroEmbed f) (s : BitString r) (js : List ℕ) (n : ℕ) :
    Realizes (rowsPerm port suffix js n (f s)) (rowsAffine r port suffix js n)
      (BitString.equivFin r s).val := by
  induction js generalizing n with
  | nil => exact fun i => i.elim0
  | cons j js ih =>
    have hh : IsPrefixZeroEmbed (historyLaneEmbed port suffix js ∘ f) :=
      hf.comp (isPrefixZeroEmbed_historyLaneEmbed port suffix js)
    refine realizes_split _ _ _ (rowsPerm_castAdd port suffix j js n (f s))
      (rowsPerm_natAdd port suffix j js n (f s)) ?_ (ih _)
    let t := historyLaneEmbed port suffix js (f s)
    refine realizes_block (rowShift n j _ (3 * quarter (2 ^ j)) t)
      (((bundleNumber n j _).symm.trans (positionShift t)).trans (bundleNumber n j _))
      (fun a b => ?_) (realizes_lane hh s _ fun a g => ?_)
    · simp [rowShift]
    · obtain ⟨⟨x, k⟩, rfl⟩ := ((finProdFinEquiv.prodCongr
        (BitString.zmodEquivFin (tagBits (2 ^ j)))).trans finProdFinEquiv).surjective a
      simp [bundleNumber, positionShift, shiftPosition, t]

/-! ### The words of a block and the bits of a charged guess tape -/

namespace PlacementTable.NativeBlock

variable {K D : Type} [Fintype D] (T : BlockTables K D)

/-- The triples of `wordShift`: the shrinking rows, then the refresh regions. -/
private def wordAffine (r rB n : ℕ) : ℕ → ℕ × ℕ × ℕ :=
  splitAffine (guessRows T.port rB T.degrees n * 8)
    (blockAffine 8 (rowsAffine r T.port rB T.degrees n))
    (blockAffine (2 ^ T.port * Fintype.card D) (laneAffine r rB))

private theorem realizes_wordShift {r rB : ℕ} {f : BitString r → BitString rB}
    (hf : IsPrefixZeroEmbed f) (s : BitString r) (n : ℕ) :
    Realizes (wordShift T rB n (f s)) (wordAffine T r rB n) (BitString.equivFin r s).val := by
  refine realizes_split _ _ _ (permCongr_sumCongr_castAdd _ _) (permCongr_sumCongr_natAdd _ _)
    ?_ ?_
  · refine realizes_block _ ((Equiv.refl _).permCongr
      (rowsPerm T.port rB T.degrees n (RefreshNumbering.refreshLaneEmbed T.port rB (f s))))
      (permCongr_prodCongr _) fun i => ?_
    exact realizes_rowsPerm (hf.comp (IsPrefixZeroEmbed.append_zero T.port rB)) s T.degrees n i
  · let regions := ((Equiv.refl (Fin (beforeRefresh T.degrees n))).prodCongr
      (BitString.equivFin rB)).trans finProdFinEquiv
    refine realizes_finCongr _ (realizes_block _ (regions.permCongr (shiftNum (f s)))
      (permCongr_prodCongr _) (realizes_lane hf s _ fun a g => ?_))
    simp [regions, shiftNum, Equiv.permCongr_apply]

/-- **The affine-XOR triples of `bitShift`**, one per bit of the charged guess tape. -/
private def bitShiftEntry (growth r : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ × ℕ × ℕ
  | 0, _, _ => fun i => (i, 0, 0)
  | k + 1, n, W =>
    splitAffine (headWords T (T.inputLanes r k) n * stageBits growth W)
      (blockAffine (stageBits growth W) (wordAffine T r (T.inputLanes r k) n))
      (bitShiftEntry growth r k (T.nextBases n) (growth * (W + 1)))

private theorem realizes_bitShift (growth : ℕ) {r : ℕ} (s : BitString r) (k n W : ℕ) :
    Realizes (bitShift T (wordShift T) growth s k n W) (bitShiftEntry T growth r k n W)
      (BitString.equivFin r s).val := by
  induction k generalizing n W with
  | zero => exact fun i => i.elim0
  | succ k ih =>
    refine realizes_split _ _ _ (permCongr_sumCongr_castAdd _ _) (permCongr_sumCongr_natAdd _ _)
      (realizes_block _ _ (permCongr_prodCongr _) ?_) (ih _ _)
    exact realizes_wordShift T (T.isPrefixZeroEmbed_iterationLaneEmbed r k) s n

private theorem bounded_bitShiftEntry (growth r : ℕ) (k n W : ℕ) :
    Bounded r (guessBitCharge T growth r k n W) (bitShiftEntry T growth r k n W) := by
  have rows (rB : ℕ) (js : List ℕ) (n : ℕ) :
      Bounded r (guessRows T.port rB js n) (rowsAffine r T.port rB js n) := by
    induction js generalizing n with
    | nil => exact fun i hi => absurd hi (Nat.not_lt_zero _)
    | cons j js ih =>
      exact bounded_split (bounded_block (w := 3 * Geometry.quarter (2 ^ j))
        (bounded_lane r (laneBits T.port rB js) (n * 2 ^ j * 2 ^ tagBits (2 ^ j))))
        (ih (n * 2 ^ tagBits (2 ^ j)))
  induction k generalizing n W with
  | zero => exact fun i hi => absurd hi (Nat.not_lt_zero _)
  | succ k ih =>
    refine bounded_split (bounded_block ?_) (ih _ _)
    have h := bounded_split (bounded_block (w := 8) (rows (T.inputLanes r k) T.degrees n))
      (bounded_block (w := 2 ^ T.port * Fintype.card D) (bounded_lane r (T.inputLanes r k)
        (beforeRefresh T.degrees n)))
    rwa [stageTapes_refresh_size] at h

end PlacementTable.NativeBlock

/-! ### The guess bits of a lane orbit -/

namespace BlockTables

open PlacementTable.NativeBlock

variable {K D : Type} [Fintype D] {T : BlockTables K D} (e : D ≃ Fin (Fintype.card D))
  (growth : ℕ) {r k n : ℕ}

/-- **The guess bits read at a terminal position** `x`: the union halo bits of the base `(x.1, 0)`
of its lane orbit, moved by the bit permutation of its lane `x.2`. -/
@[expose] noncomputable def orbitEmbedding
    (L : Level n (2 ^ T.degrees.headD T.port) (T.inputLanes r k)) (Wd : ℕ)
    (x : Fin (T.outputBases k n) × BitString r) :
    Fin (unionLength e growth L Wd (x.1, 0)) → Fin (guessBitCharge T growth r k n Wd) :=
  fun i => bitShift T (wordShift T) growth x.2 k n Wd (unionEmbedding e growth L Wd (x.1, 0) i)

/-- The affine-XOR triple `(offset, mask, stride)` of union halo bit `i` of the base `b`. -/
noncomputable def orbitHaloEntry (L : Level n (2 ^ T.degrees.headD T.port) (T.inputLanes r k))
    (Wd : ℕ) (b : Fin (T.outputBases k n)) (i : Fin (unionLength e growth L Wd (b, 0))) :
    ℕ × ℕ × ℕ :=
  bitShiftEntry T growth r k n Wd (unionEmbedding e growth L Wd (b, 0) i)

/-- **The guess bits of a lane orbit are affine-XOR in the lane**: bit `i` read at `(b, s)` is
`offset + (mask ^^^ s) * stride` for the triple `orbitHaloEntry` of `i`. -/
theorem orbitEmbedding_eq_xor (L : Level n (2 ^ T.degrees.headD T.port) (T.inputLanes r k))
    (Wd : ℕ) (b : Fin (T.outputBases k n)) (s : BitString r)
    (i : Fin (unionLength e growth L Wd (b, 0))) :
    let (offset, mask, stride) := orbitHaloEntry e growth L Wd b i
    (orbitEmbedding e growth L Wd (b, s) i).val =
      offset + (mask ^^^ (BitString.equivFin r s).val) * stride :=
  realizes_bitShift T growth s k n Wd _

/-- The offset of every triple is below the length `G` of the charged guess tape, its stride is at
most `G`, and its mask is below `2 ^ r`. -/
theorem orbitHaloEntry_bounds (L : Level n (2 ^ T.degrees.headD T.port) (T.inputLanes r k))
    (Wd : ℕ) (b : Fin (T.outputBases k n)) (i : Fin (unionLength e growth L Wd (b, 0))) :
    let G := guessBitCharge T growth r k n Wd
    let (offset, mask, stride) := orbitHaloEntry e growth L Wd b i
    offset < G ∧ mask < 2 ^ r ∧ stride ≤ G := by
  dsimp only
  let s₀ := (BitString.equivFin r).symm ⟨0, Nat.two_pow_pos r⟩
  have h := orbitEmbedding_eq_xor e growth L Wd b s₀ i
  have := (orbitEmbedding e growth L Wd (b, s₀) i).isLt
  simp only [s₀, Equiv.apply_symm_apply, Nat.xor_zero] at h
  exact ⟨by omega, bounded_bitShiftEntry T growth r k n Wd _
    (unionEmbedding e growth L Wd (b, 0) i).isLt⟩

end BlockTables

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane
