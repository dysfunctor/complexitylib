/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Lean.Yates
public import CslibFrontier.Computability.Circuit.Boolean.SymAnd
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.ListLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.RadixSort
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.StreamPasses
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCountedIteration
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.NatLog

/-!
# Evaluating a `SYM ∘ AND` circuit on all inputs

Williams's **Evaluation Lemma** ([Williams2014], Lemma 4.2, numbered as in the author's full
version of 31 July 2012): a `SYM ∘ AND` circuit with `s` AND gates on `n` inputs can be evaluated on
all `2 ^ n` inputs in `(2 ^ n + poly(s)) · poly(n)` time, given a `poly(s)`-time evaluator for its
symmetric gate. This file formalizes the source's first proof (dynamic programming, after
Björklund), both as a pure Lean algorithm (`multiplicity`, `truthTable`) and on multi-tape Turing
machines (`Turing.MultiTapeTM.ComputableInOWithOutput`).

Let `f S` be the number of AND gates reading exactly the positions `S` (`gateMultiplicity`). The
number of AND gates satisfied by the input with true positions `T` is
`g T = ∑_{S ⊆ T} f S`, the zeta transform of `f` (`count_eq_subsetZeta`).

## Source-to-Lean mapping

* The source's `SYM⁺` circuit `C''` with `s''` AND gates `G_j ⊆ [n]` is a
  `C : Circuits.Boolean.SymAnd (Fin n)` with `C.size = s`. On multi-tape Turing machines, instances
  are given by `SymAndInstance` (`encSymAndInstance`), pairing the unary input arity `n` with the
  framed list of characteristic bit-vector gate masks (`encList encBits`).
* The pure specification `truthTable gates out` builds the multiplicity vector `multiplicity gates`,
  evaluates `subsetZeta` at each cell `maskSet n k`, and reads `out`.
* The `k`-th entry of `SymAndInstance.truthTableList` is the output at
  `(BitString.equivFin n).symm k` (coordinate `0` least significant bit).
* The multi-tape Turing-machine realization (`computableInO_truthTableList_of_computableInO` and
  `computableInO_truthTableList`) proceeds in four streaming/radix-sort stages:
  1. Generate all `2 ^ n` input masks in LSB-first order by `n` doubling passes, normalize each gate
     to length `n`, radix-sort the tagged union by LSB bits `0, …, n - 1`, and stream-count gate
     multiplicities `[c₀, …, c_{2^n - 1}]`.
  2. Run `n` cyclic butterfly passes of Yates's fast zeta transform over `List ℕ`, producing
     `[g₀, …, g_{2^n - 1}]` where `g_k ≤ s`.
  3. Tabulate `(j, out j)` for `j = 0, …, s` using the supplied binary-input Turing-machine
     evaluator `out`.
  4. Look up `[out g₀, …, out g_{2^n - 1}]` against the tabulated pairs via
     `Turing.MultiTapeTM.gatherByKey` (LSB radix-sorting the tagged table and queries on
     `Nat.size s` bits, streaming `out g_k` onto query positions, and LSB radix-sorting back into
     mask order).
* The source's hypothesis `s ≤ 2^{0.1 n}` is not assumed: in Proof 1 it only absorbs `s · poly(n)`
  into `O(2 ^ n)`, and `(2 ^ n + poly(|enc x|)) · poly(n)` keeps the circuit-size term explicit.
  Any `2 ^ n · (log₂ s + 2)^d` binary-length factors are absorbed unconditionally via
  `two_pow_mul_log2_pow_le`. On well-formed gate masks of length at most `n`,
  `(encSymAndInstance x).length ≤ (s + 2) * (2 * n + 2)` (`length_encSymAndInstance_le`).

## Main definitions

* `Cslib.Circuits.Boolean.SymAnd.gateMultiplicity`: the number of AND gates reading exactly `S`.
* `Cslib.Circuits.Boolean.SymAnd.multiplicity`, `.truthTable`: pure multiplicity and truth-table
  evaluation.
* `Cslib.Circuits.Boolean.SymAnd.SymAndInstance`, `.encSymAndInstance`: circuit instance and
  binary-tape encoding.
* `Cslib.Circuits.Boolean.SymAnd.SymAndInstance.countList`: the satisfied-AND counts across all
  `2 ^ x.n` inputs, independent of `out`.
* `Cslib.Circuits.Boolean.SymAnd.SymAndInstance.truthTableList`: the truth table as a `List Bool`.

## Main results

* `Cslib.Circuits.Boolean.SymAnd.count_eq_subsetZeta`: the AND count is a zeta transform.
* `Cslib.Circuits.Boolean.SymAnd.truthTable_eq`: correctness of pure `truthTable`.
* `Cslib.Circuits.Boolean.SymAnd.computableInO_countList`: multi-tape Turing machine Yates zeta
  evaluation of `SymAndInstance.countList` in time and space
  `O((2 ^ n + (|enc x| + 1) ^ c) * (n + 1) ^ c)`.
* `Cslib.Circuits.Boolean.SymAnd.computableInO_truthTableList_of_computableInO`: Williams's
  Evaluation Lemma on multi-tape Turing machines, parametric in a `ComputableInOWithOutput`
  evaluator `out`.
* `Cslib.Circuits.Boolean.SymAnd.computableInO_truthTableList`: Williams's Evaluation Lemma for any
  polynomial-time symmetric gate evaluator `out`, in time and space
  `O((2 ^ n + (|enc x| + 1) ^ c) * (n + 1) ^ c)`.

## References

* [A. Björklund, T. Husfeldt, M. Koivisto, *Set Partitioning via
  Inclusion–Exclusion*][BjorklundHusfeldtKoivisto2009]
* [R. Williams, *Nonuniform ACC Circuit Lower Bounds*][Williams2014]
-/

public section

namespace Cslib.Circuits.Boolean.SymAnd

open Finset Cslib.BitString Cslib.Algorithms.Lean Cslib.Algorithms.Lean.Yates
open Turing.MultiTapeTM

section Count

variable {ι : Type*} [DecidableEq ι]

/-- The number of AND gates of `C` reading exactly the positions `S`. -/
@[expose] def gateMultiplicity (C : SymAnd ι) (S : Finset ι) : ℕ :=
  C.gates.count S

/-- **The AND count is a zeta transform**: the number of AND gates satisfied by the input with
true positions `T` is `∑_{S ⊆ T} gateMultiplicity C S`. -/
theorem count_eq_subsetZeta (C : SymAnd ι) (T : Finset ι) :
    C.count (fun i => decide (i ∈ T)) = subsetZeta C.gateMultiplicity T := by
  obtain ⟨gates, out⟩ := C
  simp only [count, subsetZeta, gateMultiplicity]
  induction gates using Multiset.induction_on with
  | empty => simp
  | cons G gs ih =>
    rw [Multiset.countP_cons, ih]
    simp only [Multiset.count_cons, sum_add_distrib, sum_ite_eq', mem_powerset]
    congr 1
    by_cases h : G ⊆ T
    · rw [ite_eq_left h, ite_eq_left fun i hi => decide_eq_true (h hi)]
    · rw [ite_eq_right h, ite_eq_right fun hG => h fun i hi => of_decide_eq_true (hG i hi)]

/-- The AND count at an arbitrary input, over finitely many positions, as a zeta transform. -/
theorem count_eq_subsetZeta_filter [Fintype ι] (C : SymAnd ι) (x : ι → Bool) :
    C.count x = subsetZeta C.gateMultiplicity (univ.filter fun i => x i = true) := by
  rw [← count_eq_subsetZeta]
  congr 1 with i : 1
  cases h : x i <;> simp [h]

end Count

section Pure

variable {n : ℕ}

/-- The table of multiplicities: start from `2 ^ n` zeros, then for each AND gate increment the
cell of its position set. -/
@[expose] def multiplicity (gates : List (Finset (Fin n))) : Vector ℕ (2 ^ n) :=
  gates.foldl (fun t G =>
    t.set (maskIndex G : ℕ) (t[(maskIndex G : ℕ)] + 1) (maskIndex G).isLt)
    (Vector.replicate (2 ^ n) 0)

private theorem getElem_foldl_multiplicity (gates : List (Finset (Fin n)))
    (t : Vector ℕ (2 ^ n)) (k : ℕ) (hk : k < 2 ^ n) :
    (gates.foldl (fun t G =>
      t.set (maskIndex G : ℕ) (t[(maskIndex G : ℕ)] + 1) (maskIndex G).isLt) t)[k] =
      t[k] + gates.count (maskSet n k) := by
  induction gates generalizing t with
  | nil => simp
  | cons G gs ih =>
    rw [List.foldl_cons, ih, List.count_cons, Vector.getElem_set]
    by_cases h : (maskIndex G : ℕ) = k
    · have hG : G = maskSet n k := by rw [← h, maskSet_maskIndex]
      rw [ite_eq_left h, ite_eq_left (beq_iff_eq.mpr hG)]
      subst h
      omega
    · have hG : G ≠ maskSet n k := by
        rintro rfl
        exact h (congrArg Fin.val (maskIndex_maskSet ⟨k, hk⟩))
      rw [ite_eq_right h, ite_eq_right fun h' => hG (beq_iff_eq.mp h'), add_zero]

/-- The cell of `S` in the table of multiplicities holds the number of gates reading `S`. -/
theorem getElem_multiplicity (gates : List (Finset (Fin n))) (k : ℕ) (hk : k < 2 ^ n) :
    (multiplicity gates)[k] = gates.count (maskSet n k) := by
  simp [multiplicity, getElem_foldl_multiplicity]

/-- Pure evaluation of the truth table: compute gate multiplicities, take their zeta transform at
each input mask, and evaluate `out` at every cell. -/
@[expose] def truthTable (gates : List (Finset (Fin n))) (out : ℕ → Bool) :
    Vector Bool (2 ^ n) :=
  let m := multiplicity gates
  Vector.ofFn fun k => out (subsetZeta (fun T => m[(maskIndex T : ℕ)]) (maskSet n k.val))

/-- **Cell correctness of `truthTable`**: entry `k` agrees with `C.eval` at
`(BitString.equivFin n).symm k`. -/
theorem getElem_truthTable (C : SymAnd (Fin n)) (gates : List (Finset (Fin n)))
    (hgates : (gates : Multiset (Finset (Fin n))) = C.gates) (out : ℕ → Bool)
    (hout : ∀ j ≤ C.size, out j = C.out j) (k : Fin (2 ^ n)) :
    (truthTable gates out)[k.val] = C.eval ((BitString.equivFin n).symm k) := by
  have hm : ∀ T : Finset (Fin n),
      (multiplicity gates)[(maskIndex T : ℕ)] = C.gateMultiplicity T := fun T => by
    rw [getElem_multiplicity, maskSet_maskIndex, gateMultiplicity, ← hgates, Multiset.coe_count]
  have hg : subsetZeta (fun T => (multiplicity gates)[(maskIndex T : ℕ)]) (maskSet n k.val) =
      C.count ((BitString.equivFin n).symm k) := by
    rw [equivFin_symm_eq_decide_mem_maskSet, count_eq_subsetZeta]
    exact Finset.sum_congr rfl fun T _ => hm T
  simp only [truthTable, Vector.getElem_ofFn, hg]
  exact hout _ (C.count_le_size _)

/-- **Correctness of `truthTable`**: when `gates` lists `C.gates` and `out` agrees with `C.out` on
`0, …, C.size`, `truthTable gates out` equals the truth table of `C` in the order of
`BitString.equivFin`. -/
theorem truthTable_eq (C : SymAnd (Fin n)) (gates : List (Finset (Fin n)))
    (hgates : (gates : Multiset (Finset (Fin n))) = C.gates) (out : ℕ → Bool)
    (hout : ∀ j ≤ C.size, out j = C.out j) :
    truthTable gates out = Vector.ofFn fun k => C.eval ((BitString.equivFin n).symm k) := by
  ext k hk
  rw [Vector.getElem_ofFn]
  exact getElem_truthTable C gates hgates out hout ⟨k, hk⟩

end Pure

section InstanceEncoding

/-- Input instance for evaluating a `SYM ∘ AND` circuit on all `2 ^ n` inputs: the unary input
arity `n` together with the list of AND gates, each given as a characteristic bit vector `g` whose
`i`-th entry is `true` iff input `i` feeds into the gate (`g.getD i false = true`). -/
structure SymAndInstance where
  /-- Number of Boolean inputs to the circuit. -/
  n : ℕ
  /-- List of AND gates, each represented as a bit vector of positive input positions. -/
  gates : List (List Bool)
  deriving DecidableEq

/-- Binary-tape encoding of `SymAndInstance`: framed unary arity `n` (`encUnary`) followed by the
framed list of raw bit-vector gate masks (`encList encBits`). -/
enc_structure encSymAndInstance : SymAndInstance where
  n : encUnary, gates : (encList encBits)

/-- The set of input positions `i : Fin n` read by a bit-vector gate mask `g`. -/
@[expose] def gateSet (n : ℕ) (g : List Bool) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n => g.getD i.val false = true

/-- The `SYM ∘ AND` circuit represented by `x : SymAndInstance` and symmetric gate `out`. -/
@[expose] def SymAndInstance.toSymAnd (x : SymAndInstance) (out : ℕ → Bool) :
    SymAnd (Fin x.n) where
  gates := (x.gates.map (gateSet x.n) : Multiset (Finset (Fin x.n)))
  out := out

/-- The list of satisfied-AND counts of `x` across all `2 ^ x.n` inputs, in the
`BitString.equivFin x.n` order `0, …, 2 ^ x.n - 1`. -/
@[expose] def SymAndInstance.countList (x : SymAndInstance) : List ℕ :=
  List.ofFn fun k : Fin (2 ^ x.n) =>
    (x.toSymAnd fun _ => false).count ((BitString.equivFin x.n).symm k)

/-- `x.countList` has length `2 ^ x.n`. -/
@[simp] theorem SymAndInstance.length_countList (x : SymAndInstance) :
    x.countList.length = 2 ^ x.n := by
  simp [SymAndInstance.countList]

/-- Entry `k` of `x.countList` is the number of AND gates satisfied by
`(BitString.equivFin x.n).symm k`, independent of the symmetric output gate `out`. -/
theorem SymAndInstance.getElem_countList (x : SymAndInstance) (out : ℕ → Bool)
    (k : ℕ) (hk : k < x.countList.length) :
    x.countList[k] =
      (x.toSymAnd out).count ((BitString.equivFin x.n).symm ⟨k, by simpa using hk⟩) := by
  simp [SymAndInstance.countList, SymAnd.count, SymAndInstance.toSymAnd]

/-- Every entry of `x.countList` is at most the number of AND gates `x.gates.length`. -/
theorem SymAndInstance.countList_le_gates_length (x : SymAndInstance) {c : ℕ}
    (hc : c ∈ x.countList) : c ≤ x.gates.length := by
  rw [SymAndInstance.countList, List.mem_ofFn] at hc
  obtain ⟨k, rfl⟩ := hc
  simpa [SymAnd.size, SymAndInstance.toSymAnd] using
    (x.toSymAnd fun _ => false).count_le_size ((BitString.equivFin x.n).symm k)

/-- The truth table of `x.toSymAnd out`, listed in the `BitString.equivFin x.n` order
`0, …, 2 ^ x.n - 1`. -/
@[expose] def SymAndInstance.truthTableList (x : SymAndInstance) (out : ℕ → Bool) : List Bool :=
  List.ofFn fun k : Fin (2 ^ x.n) => (x.toSymAnd out).eval ((BitString.equivFin x.n).symm k)

/-- The truth table of `x.toSymAnd out` is `out` mapped over `x.countList`. -/
theorem SymAndInstance.truthTableList_eq_map_countList (x : SymAndInstance) (out : ℕ → Bool) :
    x.truthTableList out = x.countList.map out := by
  refine List.ext_getElem (by simp [SymAndInstance.truthTableList]) fun k hk1 hk2 => ?_
  simp [SymAndInstance.truthTableList, SymAndInstance.countList, SymAnd.eval, SymAnd.count,
    SymAndInstance.toSymAnd]

/-- Agreement between the list truth table `x.truthTableList out` and pure `truthTable`. -/
theorem SymAndInstance.truthTableList_eq_truthTable (x : SymAndInstance) (out : ℕ → Bool) :
    x.truthTableList out = (truthTable (x.gates.map (gateSet x.n)) out).toList := by
  rw [truthTable_eq (x.toSymAnd out) (x.gates.map (gateSet x.n)) rfl out (fun _ _ => rfl)]
  refine List.ext_getElem (by simp [SymAndInstance.truthTableList]) fun k hk1 hk2 => ?_
  simp [SymAndInstance.truthTableList]

/-- Well-formed gate masks of length at most `x.n` give an instance encoding of length
`O((s + 1) * (n + 1))`. -/
theorem length_encSymAndInstance_le (x : SymAndInstance)
    (hgates : ∀ g ∈ x.gates, g.length ≤ x.n) :
    (encSymAndInstance x).length ≤ (x.gates.length + 2) * (2 * x.n + 2) := by
  have hlist : (encList encBits x.gates).length ≤ x.gates.length * (2 * x.n + 1) :=
    Turing.MultiTapeTM.length_encList_le encBits x.gates fun g hg => by
      simpa [encBits_apply] using hgates g hg
  rw [encSymAndInstance_apply]
  have hn : (encUnary x.n).length = x.n := by simp [encUnary_apply]
  rw [length_encProd, hn]
  nlinarith

end InstanceEncoding

section MultiTapeTM

open Turing.MultiTapeTM.ComputableInPolyTime

/-! ### Stage 1 & 2: Enumerating all `2 ^ n` masks and counting gate multiplicities -/

private theorem encNat_length_le_succ (n : ℕ) : (encNat n).length ≤ n + 1 :=
  (length_encNat_le_self n).trans (Nat.le_succ n)

private theorem length_of_mem_allMasks {n : ℕ} {bs : List Bool} (hbs : bs ∈ allMasks n) :
    bs.length = n := by
  rw [allMasks_eq, List.mem_map] at hbs
  obtain ⟨j, _, rfl⟩ := hbs
  exact length_lowBits n j

private theorem computableInO_n_nat :
    ComputableInOWithOutput (fun x : SymAndInstance => x.n) encSymAndInstance encNat
      (fun x => (encSymAndInstance x).length) (fun x => (encSymAndInstance x).length) :=
  (ComputableInOWithOutput.unaryToNat.mono_le (fun _ => by simp [encUnary_apply])
    (fun _ => by simp [encUnary_apply])).comp_linear encSymAndInstance_n_inO

private theorem computableInO_allMasks_inst :
    ∃ d, ComputableInOWithOutput (fun x : SymAndInstance => allMasks x.n) encSymAndInstance
      (encList encBits)
      (fun x => (encSymAndInstance x).length + 2 ^ x.n * (x.n + 1) ^ d)
      (fun x => (encSymAndInstance x).length + 2 ^ x.n * (x.n + 1) ^ d) := by
  obtain ⟨d, hm⟩ := Turing.MultiTapeTM.computableInO_allMasks
  exact ⟨d, hm.comp computableInO_n_nat⟩

/-! ### Stage 2b: Counting gate multiplicities across sorted masks -/

private def normGates (x : SymAndInstance) : List (List Bool) :=
  x.gates.map fun g => (List.range x.n).map fun i => g.getD i false

private theorem gateSet_normGate (n : ℕ) (g : List Bool) :
    Finset.univ.filter (fun i : Fin n =>
      ((List.range n).map fun j => g.getD j false).getD i.val false = true) =
      gateSet n g := by
  ext i
  simp [gateSet, List.getD_eq_getElem?_getD]

private theorem normGate_eq_lowBits_iff {n : ℕ} {g : List Bool} {k : ℕ} :
    ((List.range n).map fun i => g.getD i false) = lowBits n k ↔ gateSet n g = maskSet n k := by
  constructor
  · intro heq
    rw [← gateSet_normGate n g, heq]
    ext i
    simp [lowBits, mem_maskSet, List.getD_eq_getElem?_getD]
  · intro heq
    refine List.ext_getElem (by simp [lowBits]) fun i hi1 hi2 => ?_
    have hin : i < n := by simpa using hi1
    have hmem : (⟨i, hin⟩ : Fin n) ∈ gateSet n g ↔ (⟨i, hin⟩ : Fin n) ∈ maskSet n k := by
      rw [heq]
    simp only [gateSet, Finset.mem_filter, Finset.mem_univ, true_and, mem_maskSet] at hmem
    simp only [lowBits, List.getD_eq_getElem?_getD,
      List.getElem_map, List.getElem_range] at hmem ⊢
    exact Bool.eq_iff_iff.2 hmem

private def taggedMasks (x : SymAndInstance) : List (List Bool × Bool) :=
  (normGates x).map (·, false) ++ (allMasks x.n).map (·, true)

private def countMasks (x : SymAndInstance) : List ℕ :=
  countEmitted 0 (radixSortLSB x.n (taggedMasks x))

private theorem countMasks_eq (x : SymAndInstance) :
    countMasks x = (List.range (2 ^ x.n)).map fun k =>
      (x.gates.map (gateSet x.n)).count (maskSet x.n k) := by
  rw [countMasks, radixSortLSB_eq]
  have heq : (List.range (2 ^ x.n)).flatMap
      (fun k => (taggedMasks x).filter fun p => evalBits x.n p.1 == k) =
      ((List.range (2 ^ x.n)).map fun k =>
        (taggedMasks x).filter fun p => evalBits x.n p.1 == k).flatMap id := by
    rw [List.flatMap_map]; rfl
  rw [heq, countEmitted_flatMap_eq]
  · rw [List.map_map]
    refine List.map_congr_left fun k hk => ?_
    have hk_lt : k < 2 ^ x.n := List.mem_range.1 hk
    have hfalse : (((normGates x).map (·, false)).filter
        fun p => evalBits x.n p.1 == k).length =
        (x.gates.map (gateSet x.n)).count (maskSet x.n k) := by
      rw [normGates, List.map_map]
      induction x.gates with
      | nil => simp
      | cons g gs ih =>
        have hlen : ((List.range x.n).map fun i => g.getD i false).length = x.n := by simp
        have hmb : (lowBits x.n k).length = x.n := length_lowBits x.n k
        have hev : evalBits x.n ((List.range x.n).map fun i => g.getD i false) = k ↔
            gateSet x.n g = maskSet x.n k := by
          rw [← normGate_eq_lowBits_iff]
          constructor
          · intro h
            exact evalBits_of_len_eq hlen hmb (h.trans (evalBits_lowBits x.n k hk_lt).symm)
          · intro h; rw [h, evalBits_lowBits x.n k hk_lt]
        simp only [List.map_cons, Function.comp_apply, List.filter_cons, List.count_cons,
          beq_iff_eq] at ih ⊢
        simp only [List.getD_eq_getElem?_getD] at ih
        by_cases h : gateSet x.n g = maskSet x.n k
        · have h1 : evalBits x.n ((List.range x.n).map fun i => g.getD i false) = k := hev.2 h
          simp only [List.getD_eq_getElem?_getD] at h1
          simp [h, h1, ih]
        · have h1 : evalBits x.n ((List.range x.n).map fun i => g.getD i false) ≠ k :=
            fun h' => h (hev.1 h')
          simp only [List.getD_eq_getElem?_getD] at h1
          simp [h, h1, ih]
    simp only [Function.comp_apply, taggedMasks, List.filter_append, List.filter_filter]
    have hf1 : ((normGates x).map (·, false)).filter
        (fun p => !p.2 && (evalBits x.n p.1 == k)) =
        ((normGates x).map (·, false)).filter (fun p => evalBits x.n p.1 == k) := by
      refine List.filter_congr fun p hp => ?_
      rw [List.mem_map] at hp
      obtain ⟨_, _, rfl⟩ := hp
      simp
    have hf2 : ((allMasks x.n).map (·, true)).filter
        (fun p => !p.2 && (evalBits x.n p.1 == k)) = [] :=
      List.filter_eq_nil_iff.2 fun p hp => by
        rw [List.mem_map] at hp; obtain ⟨_, _, rfl⟩ := hp; simp
    rw [hf1, hf2, List.append_nil]
    exact hfalse
  · intro l hl
    rw [List.mem_map] at hl
    obtain ⟨k, hk, rfl⟩ := hl
    have hk_lt : k < 2 ^ x.n := List.mem_range.1 hk
    refine ⟨((normGates x).map (·, false)).filter (fun p => evalBits x.n p.1 == k),
      lowBits x.n k, fun p hp => ?_, ?_⟩
    · rw [List.mem_filter, List.mem_map] at hp
      obtain ⟨⟨_, _, rfl⟩, _⟩ := hp
      rfl
    · simp only [taggedMasks, List.filter_append]
      congr 1
      rw [allMasks_eq, List.map_map, List.filter_map]
      change ((List.range (2 ^ x.n)).filter
          (fun j => evalBits x.n (lowBits x.n j) == k)).map (fun j => (lowBits x.n j, true)) =
        [(lowBits x.n k, true)]
      rw [list_range_filter_unique hk_lt _ (by simp [evalBits_lowBits x.n k hk_lt])
        (fun j hj hne => by simp [evalBits_lowBits x.n j hj, hne]), List.map_singleton]

private theorem two_pow_mul_log2_pow_le (n s d : ℕ) :
    2 ^ n * (Nat.log2 s + 2) ^ d ≤ (2 ^ n + (s + 2) ^ (d + 1)) * (n + 2) ^ d := by
  by_cases h : Nat.log2 s ≤ n
  · calc 2 ^ n * (Nat.log2 s + 2) ^ d
        ≤ 2 ^ n * (n + 2) ^ d := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) d)
      _ ≤ (2 ^ n + (s + 2) ^ (d + 1)) * (n + 2) ^ d := Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  · have hlt : n < Nat.log2 s := by omega
    have hs_pos : s ≠ 0 := by rintro rfl; simp at hlt
    have hpow : 2 ^ n ≤ s := by nat_log
    have hlog : Nat.log2 s ≤ s := by nat_log
    have h1 : 1 ≤ (n + 2) ^ d := Nat.one_le_pow _ _ (by omega)
    calc 2 ^ n * (Nat.log2 s + 2) ^ d
        ≤ s * (s + 2) ^ d := Nat.mul_le_mul hpow (Nat.pow_le_pow_left (by omega) d)
      _ ≤ (s + 2) * (s + 2) ^ d := Nat.mul_le_mul_right _ (by omega)
      _ = (s + 2) ^ (d + 1) := by ring
      _ ≤ 2 ^ n + (s + 2) ^ (d + 1) := Nat.le_add_left _ _
      _ ≤ (2 ^ n + (s + 2) ^ (d + 1)) * (n + 2) ^ d := Nat.le_mul_of_pos_right _ h1

private theorem gates_length_le_encSymAndInstance (x : SymAndInstance) :
    x.gates.length ≤ (encSymAndInstance x).length :=
  (length_le_length_encList encBits x.gates).trans (encSymAndInstance_gates_length_le x)

private theorem countMasks_length (x : SymAndInstance) : (countMasks x).length = 2 ^ x.n := by
  rw [countMasks_eq, List.length_map, List.length_range]

private theorem countMasks_mem_le (x : SymAndInstance) {v : ℕ} (hv : v ∈ countMasks x) :
    v ≤ x.gates.length := by
  rw [countMasks_eq, List.mem_map] at hv
  obtain ⟨k, _, rfl⟩ := hv
  exact (List.count_le_length).trans (by simp)

private theorem length_encNat_mul_pow_le (n m : ℕ) :
    (encNat (2 ^ n * (m + 1))).length ≤ n + Nat.log2 (m + 1) + 1 := by
  rw [encNat_apply, Nat.size_eq_bits_len]
  nat_log

private theorem radix_log_absorb (n A k : ℕ) (hA : 1 ≤ A) :
    (2 ^ n + A) * (Nat.log2 A + 2) ^ k ≤
      2 * 3 ^ (k + 1) * 2 ^ k * (2 ^ n + A ^ (k + 1)) * (n + 1) ^ k := by
  have h2m := two_pow_mul_log2_pow_le n A k
  have hlog_A : Nat.log2 A ≤ A := Nat.lt_two_pow_self.le.trans (Nat.log2_self_le (by omega))
  have hA_pow : A * (Nat.log2 A + 2) ^ k ≤ (A + 2) ^ (k + 1) := by
    calc A * (Nat.log2 A + 2) ^ k ≤ (A + 2) * (A + 2) ^ k :=
          Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) k)
      _ = (A + 2) ^ (k + 1) := by ring
  have hAd : (A + 2) ^ (k + 1) ≤ 3 ^ (k + 1) * A ^ (k + 1) := by
    calc (A + 2) ^ (k + 1) ≤ (3 * A) ^ (k + 1) := Nat.pow_le_pow_left (by omega) _
      _ = 3 ^ (k + 1) * A ^ (k + 1) := Nat.mul_pow _ _ _
  have hn2 : (n + 2) ^ k ≤ 2 ^ k * (n + 1) ^ k := by
    calc (n + 2) ^ k ≤ (2 * (n + 1)) ^ k := Nat.pow_le_pow_left (by omega) _
      _ = 2 ^ k * (n + 1) ^ k := Nat.mul_pow _ _ _
  have hn1 : 1 ≤ (n + 1) ^ k := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hc1 : 1 ≤ 3 ^ (k + 1) := Nat.one_le_pow _ _ (by decide)
  have hc2 : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by decide)
  have hstep1 : (2 ^ n + (A + 2) ^ (k + 1)) * (n + 2) ^ k ≤
      3 ^ (k + 1) * 2 ^ k * ((2 ^ n + A ^ (k + 1)) * (n + 1) ^ k) := by
    have h2pow : 2 ^ n + (A + 2) ^ (k + 1) ≤ 3 ^ (k + 1) * (2 ^ n + A ^ (k + 1)) := by
      calc 2 ^ n + (A + 2) ^ (k + 1)
          ≤ 3 ^ (k + 1) * 2 ^ n + 3 ^ (k + 1) * A ^ (k + 1) :=
            Nat.add_le_add (Nat.le_mul_of_pos_left _ hc1) hAd
        _ = 3 ^ (k + 1) * (2 ^ n + A ^ (k + 1)) := by ring
    calc (2 ^ n + (A + 2) ^ (k + 1)) * (n + 2) ^ k
        ≤ (3 ^ (k + 1) * (2 ^ n + A ^ (k + 1))) * (2 ^ k * (n + 1) ^ k) :=
          Nat.mul_le_mul h2pow hn2
      _ = 3 ^ (k + 1) * 2 ^ k * ((2 ^ n + A ^ (k + 1)) * (n + 1) ^ k) := by ring
  have hstep2 : (A + 2) ^ (k + 1) ≤
      3 ^ (k + 1) * 2 ^ k * ((2 ^ n + A ^ (k + 1)) * (n + 1) ^ k) := by
    calc (A + 2) ^ (k + 1) ≤ 3 ^ (k + 1) * A ^ (k + 1) := hAd
      _ ≤ 3 ^ (k + 1) * ((2 ^ n + A ^ (k + 1)) * (n + 1) ^ k) :=
          Nat.mul_le_mul_left _ ((Nat.le_add_left _ _).trans (Nat.le_mul_of_pos_right _ hn1))
      _ ≤ 3 ^ (k + 1) * 2 ^ k * ((2 ^ n + A ^ (k + 1)) * (n + 1) ^ k) := by
          rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hc2)
  rw [Nat.add_mul]
  nlinarith

private abbrev symBox (c : ℕ) (F : ℕ → ℕ) (x : SymAndInstance) : ℕ :=
  (2 ^ x.n + ((encSymAndInstance x).length + 1) ^ c * (F x.gates.length + 1)) * (x.n + 1) ^ c

private theorem symBox_mono {c₁ c₂ : ℕ} {F₁ F₂ : ℕ → ℕ} (hc : c₁ ≤ c₂)
    (hF : ∀ s, F₁ s ≤ F₂ s) (x : SymAndInstance) : symBox c₁ F₁ x ≤ symBox c₂ F₂ x :=
  Nat.mul_le_mul
    (Nat.add_le_add_left (Nat.mul_le_mul
      (Nat.pow_le_pow_right (Nat.succ_pos _) hc) (Nat.succ_le_succ (hF _))) _)
    (Nat.pow_le_pow_right (Nat.succ_pos _) hc)

private theorem A_pow_mul_le_symBox {d c : ℕ} (hdc : d ≤ c) (F : ℕ → ℕ) (x : SymAndInstance) :
    ((encSymAndInstance x).length + 1) ^ d * (F x.gates.length + 1) ≤ symBox c F x :=
  ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (Nat.succ_pos _) hdc)).trans
    (Nat.le_add_left _ _)).trans (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ (Nat.succ_pos _)))

private theorem A_pow_le_symBox {d c : ℕ} (hdc : d ≤ c) (F : ℕ → ℕ) (x : SymAndInstance) :
    ((encSymAndInstance x).length + 1) ^ d ≤ symBox c F x :=
  (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans (A_pow_mul_le_symBox hdc F x)

private theorem symBox_zero_le_symBox {c₁ c₂ : ℕ} (hc : c₁ ≤ c₂) (F : ℕ → ℕ) (x : SymAndInstance) :
    (2 ^ x.n + ((encSymAndInstance x).length + 1) ^ c₁) * (x.n + 1) ^ c₁ ≤ symBox c₂ F x := by
  simpa only [symBox, Nat.zero_add, Nat.mul_one] using
    symBox_mono hc (F₁ := fun _ => 0) (F₂ := F) (fun _ => Nat.zero_le _) x

private theorem enc_le_symBox {c : ℕ} (hc : 1 ≤ c) (F : ℕ → ℕ) (x : SymAndInstance) :
    (encSymAndInstance x).length ≤ symBox c F x :=
  ((Nat.le_succ _).trans (Nat.pow_one _).symm.le).trans (A_pow_le_symBox hc F x)

private theorem n_pow_le_symBox {d c : ℕ} (hdc : d ≤ c) (F : ℕ → ℕ) (x : SymAndInstance) :
    (x.n + 1) ^ d ≤ symBox c F x :=
  (Nat.pow_le_pow_right (Nat.succ_pos _) hdc).trans
    (Nat.le_mul_of_pos_left _ (Nat.add_pos_left (Nat.two_pow_pos _) _))

private theorem two_pow_mul_n_le_symBox {d c : ℕ} (hdc : d ≤ c) (F : ℕ → ℕ) (x : SymAndInstance) :
    2 ^ x.n * (x.n + 1) ^ d ≤ symBox c F x :=
  Nat.mul_le_mul (Nat.le_add_right _ _) (Nat.pow_le_pow_right (Nat.succ_pos _) hdc)

private theorem symBox_log_le {r k c : ℕ} (hrc : k + r ≤ c) (hkc : k + 1 ≤ c) (F : ℕ → ℕ)
    (x : SymAndInstance) :
    (2 ^ x.n + ((encSymAndInstance x).length + 1)) * (x.n + 1) ^ r *
        (Nat.log2 ((encSymAndInstance x).length + 1) + 2) ^ k ≤
      2 * 3 ^ (k + 1) * 2 ^ k * symBox c F x := by
  set A := (encSymAndInstance x).length + 1
  set N := x.n + 1
  have hlog := radix_log_absorb x.n A k (Nat.succ_pos _)
  have hbox : (2 ^ x.n + A ^ (k + 1)) * N ^ (k + r) ≤ symBox c F x :=
    Nat.mul_le_mul (Nat.add_le_add_left
      ((Nat.pow_le_pow_right (Nat.succ_pos _) hkc).trans
        (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))) _)
      (Nat.pow_le_pow_right (Nat.succ_pos _) hrc)
  calc (2 ^ x.n + A) * N ^ r * (Nat.log2 A + 2) ^ k
      = N ^ r * ((2 ^ x.n + A) * (Nat.log2 A + 2) ^ k) := by ring
    _ ≤ N ^ r * (2 * 3 ^ (k + 1) * 2 ^ k * (2 ^ x.n + A ^ (k + 1)) * N ^ k) :=
        Nat.mul_le_mul_left _ hlog
    _ = 2 * 3 ^ (k + 1) * 2 ^ k * ((2 ^ x.n + A ^ (k + 1)) * N ^ (k + r)) := by
        rw [pow_add]; ring
    _ ≤ 2 * 3 ^ (k + 1) * 2 ^ k * symBox c F x := Nat.mul_le_mul_left _ hbox

private theorem symBox_zero_weaken {α : Type} {f : SymAndInstance → α} {encOut : α ↪ List Bool}
    {c : ℕ} (h : ComputableInOWithOutput f encSymAndInstance encOut
      (symBox c fun _ => 0) (symBox c fun _ => 0)) :
    ComputableInOWithOutput f encSymAndInstance encOut
      (fun x => (2 ^ x.n + ((encSymAndInstance x).length + 1) ^ c) * (x.n + 1) ^ c)
      (fun x => (2 ^ x.n + ((encSymAndInstance x).length + 1) ^ c) * (x.n + 1) ^ c) :=
  h.weaken
    (BigOLe.of_le fun _ => by simp only [symBox, Nat.zero_add, Nat.mul_one, le_rfl])
    (BigOLe.of_le fun _ => by simp only [symBox, Nat.zero_add, Nat.mul_one, le_rfl])

-- Absorb the number of records times any fixed power of their encoded width.
private theorem symBox_stream_work {entries width : SymAndInstance → ℕ} {k e C : ℕ}
    (hlen : ∀ x, entries x ≤ 2 * (2 ^ x.n + ((encSymAndInstance x).length + 1)))
    (hwidth : ∀ x, width x ≤ k * (x.n + 1) * (Nat.log2 ((encSymAndInstance x).length + 1) + 2))
    (he : e + e ≤ C) (he₁ : e + 1 ≤ C) (G : ℕ → ℕ) :
    (fun x => entries x * width x ^ e) ≼ symBox C G := by
  refine BigOLe.of_le_linear (2 * k ^ e * (2 * 3 ^ (e + 1) * 2 ^ e)) 0 fun x => ?_
  let A := (encSymAndInstance x).length + 1
  calc _ ≤ (2 * (2 ^ x.n + A)) * (k * (x.n + 1) * (Nat.log2 A + 2)) ^ e :=
        Nat.mul_le_mul (hlen x) (Nat.pow_le_pow_left (hwidth x) e)
    _ = (2 * k ^ e) * ((2 ^ x.n + A) * (x.n + 1) ^ e * (Nat.log2 A + 2) ^ e) := by
      rw [Nat.mul_pow, Nat.mul_pow]
      ring
    _ ≤ (2 * k ^ e) * (2 * 3 ^ (e + 1) * 2 ^ e * symBox C G x) :=
      Nat.mul_le_mul_left _ (symBox_log_le he he₁ G x)
    _ = _ := by ring

-- Compose a stream with a producer, keeping the producer's time and space parameters independent.
private theorem symBox_stream_comp {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {src : SymAndInstance → List α} {pass : List α → β} {width space : List α → ℕ} {d c k : ℕ}
    {T S : ℕ → ℕ}
    (hsrc : ComputableInOWithOutput src encSymAndInstance (encList encA) (symBox c T) (symBox c S))
    (hpass : ComputableInOWithOutput pass (encList encA) encB
      (fun l => (encList encA l).length + (l.length + 1) * (width l + 1) ^ d) space)
    (hspace : ∀ l, space l ≤ (encList encA l).length +
      (l.length + 1) * (width l + 1) ^ d + (l.length + 1) * (width l + 1))
    (helem : ∀ l, listMax (fun a => (encA a).length) l ≤ width l)
    (hlen : ∀ x, (src x).length + 1 ≤ 2 * (2 ^ x.n + ((encSymAndInstance x).length + 1)))
    (hwidth : ∀ x, width (src x) + 1 ≤
      k * (x.n + 1) * (Nat.log2 ((encSymAndInstance x).length + 1) + 2)) :
    ∃ C, ComputableInOWithOutput (fun x => pass (src x)) encSymAndInstance encB
      (symBox C T) (symBox C S) := by
  let C := c + 2 * (d + 1) + 1
  have hwork (G : ℕ → ℕ) (e : ℕ) (he : e ≤ d + 1) :=
    symBox_stream_work (C := C) (e := e) hlen hwidth (by dsimp [C]; omega) (by dsimp [C]; omega) G
  have hlinear (G : ℕ → ℕ) :
      (fun x => ((src x).length + 1) * (width (src x) + 1)) ≼ symBox C G := by
    simpa only [pow_one] using hwork G 1 (by omega)
  have henc (G : ℕ → ℕ) : (fun x => (encList encA (src x)).length) ≼ symBox C G := by
    refine (BigOLe.of_le fun x => ?_).trans ((hlinear G).const_mul 2)
    have h := length_encList_le encA (src x) (b := width (src x)) fun a ha =>
      (le_listMax (f := fun b => (encA b).length) ha).trans (helem _)
    nlinarith
  have hbox (G : ℕ → ℕ) : symBox c G ≼ symBox C G :=
    BigOLe.of_le (symBox_mono (by dsimp [C]; omega : c ≤ C) (fun _ => le_rfl))
  have htime (G : ℕ → ℕ) := (henc G).add (hwork G d (Nat.le_succ _))
  exact ⟨C, (hpass.comp hsrc).weaken ((hbox T).add (htime T))
    ((hbox S).add ((BigOLe.of_le fun x => hspace (src x)).trans ((htime S).add (hlinear S))))⟩

private theorem fst_length_mem_taggedMasks {x : SymAndInstance} {p : List Bool × Bool}
    (hp : p ∈ taggedMasks x) : p.1.length = x.n := by
  rw [taggedMasks, List.mem_append, List.mem_map, List.mem_map] at hp
  rcases hp with ⟨g, hg, rfl⟩ | ⟨bs, hbs, rfl⟩
  · rw [normGates, List.mem_map] at hg
    obtain ⟨_, _, rfl⟩ := hg
    simp
  · exact length_of_mem_allMasks hbs

-- Radix sorting on the `x.n` key bits via `computableInO_radixSortLSB_box` stays inside `symBox`.
private theorem symBox_arity_radixSort {α : Type} {enc : α ↪ List Bool}
    {L : SymAndInstance → List (List Bool × α)} {c : ℕ} {T S : ℕ → ℕ}
    (hL : ComputableInOWithOutput L encSymAndInstance (encList (encProd encBits enc))
      (symBox c T) (symBox c S))
    (hlen : ∀ x, (L x).length + 1 ≤ 2 * (2 ^ x.n + ((encSymAndInstance x).length + 1)))
    (hitem : ∀ x, ∀ p ∈ L x, (encProd encBits enc p).length ≤ 2 * x.n + 8) :
    ∃ C, ComputableInOWithOutput (fun x => radixSortLSB x.n (L x)) encSymAndInstance
      (encList (encProd encBits enc)) (symBox C T) (symBox C S) := by
  let N (x : SymAndInstance) := 2 ^ x.n + ((encSymAndInstance x).length + 1)
  have henc (G : ℕ → ℕ) := BigOLe.of_le (enc_le_symBox (by omega : 1 ≤ max c 1) G)
  have hbase (G : ℕ → ℕ) : symBox c G ≼ fun x => linearPolyBox (symBox (max c 1) G x) (N x) x.n 0 :=
    BigOLe.of_le fun x =>
      (symBox_mono (le_max_left c 1) (fun _ => le_rfl) x).trans (Nat.le_add_right _ _)
  obtain ⟨d, _, hsort⟩ := computableInO_radixSortLSB_box (db := 0)
    (ET := symBox (max c 1) T) (ES := symBox (max c 1) S) (N := N) (W := fun x => x.n)
    (computableInO_n_nat.weaken ((henc T).trans BigOLe.linearPolyBox_base)
      ((henc S).trans BigOLe.linearPolyBox_base))
    (hL.weaken (hbase T) (hbase S)) (henc T) (BigOLe.refl _)
    ⟨2, fun x => ((Nat.le_succ _).trans (hlen x)).trans (Nat.mul_le_mul_left 2 (Nat.le_succ _))⟩
    ⟨8, fun x p hp => (hitem x p hp).trans (by omega)⟩
  let C := max c (2 * d + 1)
  have hweaken (G : ℕ → ℕ) :
      (fun x => linearPolyBox (symBox (max c 1) G x) (N x) x.n d) ≼ symBox C G :=
    (BigOLe.of_le fun x => symBox_mono (by omega) (fun _ => le_rfl) x).add
      (symBox_stream_work (k := 1) (e := d)
        (fun x => (Nat.add_le_add_left (Nat.le_add_left_of_le (Nat.succ_pos _)) (N x)).trans_eq
          (Nat.two_mul (N x)).symm)
        (fun x => by simpa only [one_mul] using Nat.le_mul_of_pos_right (x.n + 1) (by omega))
        (by omega) (by omega) G)
  exact ⟨C, hsort.weaken (hweaken T) (hweaken S)⟩

private theorem computableInO_countMasks :
    ∃ c, ComputableInOWithOutput countMasks encSymAndInstance (encList encNat)
      (fun x => (2 ^ x.n + ((encSymAndInstance x).length + 1) ^ c) * (x.n + 1) ^ c)
      (fun x => (2 ^ x.n + ((encSymAndInstance x).length + 1) ^ c) * (x.n + 1) ^ c) := by
  have hnorm : ComputableInPolyTime (fun x : SymAndInstance => (normGates x).map (·, false))
      encSymAndInstance (encList (encProd encBits encBool)) := by
    have hbits : ComputableInPolyTime
        (fun p : ℕ × List Bool => (List.range p.1).map fun i => p.2.getD i false)
        (encProd encUnary encBits) encBits :=
      ComputableInPolyTime.mapToBitsWithInput (by fun_prop) (by fun_prop)
    have hbody : ComputableInPolyTime
        (fun p : ℕ × List Bool => ((List.range p.1).map fun i => p.2.getD i false, false))
        (encProd encUnary encBits) (encProd encBits encBool) :=
      hbits.prod (const false)
    simpa [normGates, List.map_map, List.getD_eq_getElem?_getD, Function.comp_def] using
      mapWith hbody (by fun_prop) (by fun_prop)
  obtain ⟨d₁, _, hdeg₁⟩ := hnorm.exists_degree
  obtain ⟨d_masks, hmasks⟩ := computableInO_allMasks_inst
  obtain ⟨d_map, hmap_pair⟩ := ComputableInOWithOutput.streamMap
    (f := fun bs : List Bool => (bs, true)) ((id' (encIn := encBits)).prod (const true))
  have hmask := (BigOLe.of_le (enc_le_symBox (le_max_right d_masks 1) (fun _ => 0))).add
    (BigOLe.of_le (two_pow_mul_n_le_symBox (le_max_left d_masks 1) (fun _ => 0)))
  obtain ⟨c_r, hright⟩ := symBox_stream_comp (k := 1) (hmasks.weaken hmask hmask) hmap_pair
    (fun _ => Nat.le_add_right _ _) (fun _ => le_rfl) (fun x => by rw [length_allMasks]; omega)
    (fun x => by
      have h : listMax (fun bs : List Bool => (encBits bs).length) (allMasks x.n) ≤ x.n :=
        listMax_le fun _ hbs => (length_of_mem_allMasks hbs).le
      nlinarith)
  let c := max d₁ c_r
  have htagged :
    ComputableInOWithOutput taggedMasks encSymAndInstance (encList (encProd encBits encBool))
      (symBox c fun _ => 0) (symBox c fun _ => 0) := by
    have hl := BigOLe.of_le (A_pow_le_symBox (le_max_left d₁ c_r) (fun _ => 0))
    have hr := BigOLe.of_le (symBox_mono (le_max_right d₁ c_r)
      (F₁ := fun _ => 0) (F₂ := fun _ => 0) (fun _ => le_rfl))
    exact ((ComputableInOWithOutput.of_linear
      (ComputableInDegree.listAppend (encProd encBits encBool))).comp_linear
      (hdeg₁.inO.prod hright)).weaken (hl.add hr) (hl.add hr)
  have hM : ∀ x : SymAndInstance, ∀ p ∈ taggedMasks x,
      (encProd encBits encBool p).length ≤ 2 * x.n + 8 := fun x p hp => by
    have hp1 := fst_length_mem_taggedMasks hp
    enc_len [hp1]
  let sorted (x : SymAndInstance) := radixSortLSB x.n (taggedMasks x)
  have hlen_tag (x : SymAndInstance) :
      (taggedMasks x).length + 1 ≤ 2 ^ x.n + ((encSymAndInstance x).length + 1) := by
    have := gates_length_le_encSymAndInstance x
    simp [taggedMasks, normGates, length_allMasks]
    omega
  have hlen_le (x : SymAndInstance) :
      (sorted x).length + 1 ≤ 2 ^ x.n + ((encSymAndInstance x).length + 1) := by
    simpa only [sorted, radixSortLSB, (perm_radixStep _ _ _).length_eq] using hlen_tag x
  obtain ⟨c_s, hsort⟩ := symBox_arity_radixSort htagged (fun x => (hlen_tag x).trans (by omega)) hM
  let width (l : List (List Bool × Bool)) :=
    Nat.log2 (l.length + 1) + listMax (fun p => (encProd encBits encBool p).length) l + 8
  obtain ⟨d, hfold⟩ := ComputableInOWithOutput.streamFold_const (encA := encProd encBits encBool)
    (encS := encNat) (encB := encNat) 0 (by fun_prop) (by fun_prop) (g := countEmitted 0)
    (countEmitted_streamEmit 0)
    (lMax := width) (B := fun l => (l.length + 1) * (width l + 1)) 1
    (fun l j _ =>
      (length_encNat_le_log2
        ((streamState_count_le 0 l j).trans (show 0 + l.length ≤ l.length + 1 by omega))).trans
        (by dsimp only [width]; omega))
    (fun l j hj => by
      have := le_listMax (f := fun p => (encProd encBits encBool p).length) (List.getElem_mem hj)
      dsimp only [width]; omega)
    ⟨3, fun l => by
      obtain ⟨hl, hm⟩ := countEmitted_bounds 0 l
      have henc := length_encList_le encNat (countEmitted 0 l) (b := width l) fun v hv =>
        (length_encNat_le_log2 (show v ≤ l.length + 1 from (hm v hv).trans (by omega))).trans
          (by dsimp [width]; omega)
      calc _ ≤ l.length * (2 * width l + 1) := henc.trans (Nat.mul_le_mul_right _ hl)
        _ ≤ _ := by dsimp only; nlinarith⟩
  obtain ⟨C, h⟩ := symBox_stream_comp (src := sorted) (k := 11) (width := width) hsort hfold
    (fun l => Nat.add_le_add_right (Nat.add_le_add_left
      (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)) _) _) (fun l => by dsimp [width]; omega)
    (fun x => (hlen_le x).trans (by omega)) fun x => by
      set A := (encSymAndInstance x).length + 1
      have hlog : Nat.log2 ((sorted x).length + 1) ≤ x.n + Nat.log2 A + 1 := by
        have hl := hlen_le x
        nat_log
      have hmax : listMax (fun p => (encProd encBits encBool p).length) (sorted x) ≤ 2 * x.n + 8 :=
        listMax_le fun p hp => hM x p ((perm_radixStep _ _ _).subset hp)
      dsimp only [width]
      nlinarith
  exact ⟨C, symBox_zero_weaken h⟩

/-! ### Stage 3: Cyclic butterfly fast zeta transform over `List ℕ` -/

private abbrev passOddsAdd : List ℕ → List ℕ := Turing.MultiTapeTM.pairAdjacent (· + ·)

private def yatesStep (L : List ℕ) : List ℕ :=
  streamEvens L ++ passOddsAdd L

private def yatesZeta (n : ℕ) (L : List ℕ) : List ℕ :=
  yatesStep^[n] L

private theorem length_passOddsAdd_two_mul {L : List ℕ} {m : ℕ} (h : L.length = 2 * m) :
    (passOddsAdd L).length = m := by
  induction L using list_two_step_ind generalizing m with
  | h0 => simp at h; simp [passOddsAdd, pairAdjacent, h]
  | h1 x => simp at h; omega
  | h2 x y rest ih =>
    rcases m with _ | m
    · simp at h
    · simp only [List.length_cons] at h
      simp only [passOddsAdd, pairAdjacent, List.length_cons]
      exact congrArg (· + 1) (ih (m := m) (by omega))

private theorem length_yatesStep_two_mul {L : List ℕ} {m : ℕ} (h : L.length = 2 * m) :
    (yatesStep L).length = 2 * m := by
  rw [yatesStep, List.length_append, length_evens_two_mul h, length_passOddsAdd_two_mul h]
  omega

private theorem getElem_passOddsAdd {L : List ℕ} (k : ℕ) (hk : k < (passOddsAdd L).length) :
    ∃ h : 2 * k + 1 < L.length, (passOddsAdd L)[k] = L[2 * k]'(by omega) + L[2 * k + 1]'h := by
  induction L using list_two_step_ind generalizing k with
  | h0 => simp [passOddsAdd, pairAdjacent] at hk
  | h1 x => simp [passOddsAdd, pairAdjacent] at hk
  | h2 x y rest ih =>
    rcases k with _ | k
    · simp [passOddsAdd, pairAdjacent]
    · simp only [passOddsAdd, pairAdjacent, List.length_cons, Nat.add_lt_add_iff_right] at hk
      obtain ⟨hl, he⟩ := ih k hk
      exact ⟨by simp; omega,
        by simpa [passOddsAdd, pairAdjacent, Nat.mul_add, Nat.add_assoc] using he⟩

private theorem length_yatesStep_iter_two_pow {n i : ℕ} {L : List ℕ} (hL : L.length = 2 ^ n)
    (hi : i ≤ n) : (yatesStep^[i] L).length = 2 ^ n := by
  induction i with
  | zero => exact hL
  | succ i ih =>
    have hn : 0 < n := by omega
    have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by rw [← pow_succ', Nat.sub_add_cancel hn]
    rw [Function.iterate_succ_apply']
    exact (length_yatesStep_two_mul ((ih (by omega)).trans hpow)).trans hpow.symm

private def rotMaskSet (n i k : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun j : Fin n => k.testBit ((j.val + (n - i)) % n) = true

private theorem rotMaskSet_zero (n k : ℕ) : rotMaskSet n 0 k = maskSet n k := by
  ext j
  simp [rotMaskSet, mem_maskSet, Nat.mod_eq_of_lt j.isLt]

private theorem rotMaskSet_self (n k : ℕ) : rotMaskSet n n k = maskSet n k := by
  ext j
  simp [rotMaskSet, mem_maskSet, Nat.mod_eq_of_lt j.isLt]

private theorem yatesStep_iter_correct {n : ℕ} (F : Finset (Fin n) → ℕ)
    (L₀ : List ℕ) (hLen : L₀.length = 2 ^ n)
    (hL₀ : ∀ k (hk : k < 2 ^ n), L₀[k]'(by omega) = F (maskSet n k)) :
    ∀ i (hi : i ≤ n), ∀ k (hk : k < 2 ^ n),
      (yatesStep^[i] L₀)[k]'((length_yatesStep_iter_two_pow hLen hi).symm ▸ hk) =
        yatesTransform (1 : ℕ) ((List.finRange n).take i) F (rotMaskSet n i k) := by
  intro i hi
  induction i with
  | zero =>
    intro k hk
    simp [rotMaskSet_zero, hL₀ k hk]
  | succ i ih =>
    intro k hk
    have hn : 0 < n := by omega
    have hi_lt : i < n := by omega
    have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by rw [← pow_succ', Nat.sub_add_cancel hn]
    have hLen_i : (yatesStep^[i] L₀).length = 2 * 2 ^ (n - 1) :=
      (length_yatesStep_iter_two_pow hLen (by omega)).trans hpow
    set L := yatesStep^[i] L₀
    set ci : Fin n := ⟨i, hi_lt⟩
    set S := rotMaskSet n (i + 1) k
    let m := k % 2 ^ (n - 1)
    have hm_lt : m < 2 ^ (n - 1) := Nat.mod_lt _ (Nat.two_pow_pos _)
    have hrot_other (j : Fin n) (hj : j ≠ ci) (b : ℕ) (hb : b < 2) :
        j ∈ rotMaskSet n i (2 * m + b) ↔ j ∈ S := by
      let r := (j.val + (n - (i + 1))) % n
      have hne : j.val ≠ i := fun h => hj (Fin.ext h)
      have hr : r < n - 1 ∧ (j.val + (n - i)) % n = r + 1 := by
        dsimp only [r]
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
        · rw [show j.val + (n - (i + 1)) = n + (j.val - i - 1) by omega, Nat.add_mod_left,
              Nat.mod_eq_of_lt (by omega),
              show j.val + (n - i) = n + (j.val - i) by omega, Nat.add_mod_left,
              Nat.mod_eq_of_lt (by omega)]
          omega
      simp only [rotMaskSet, S, Finset.mem_filter, Finset.mem_univ, true_and, hr.2]
      rw [Nat.testBit_succ, show (2 * m + b) / 2 = m by omega, Nat.testBit_mod_two_pow]
      simp [hr.1, r]
    have hci_next : ci ∈ S ↔ k.testBit (n - 1) = true := by
      simp only [S, ci, rotMaskSet, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [show i + (n - (i + 1)) = n - 1 by omega, Nat.mod_eq_of_lt (by omega)]
    have hrot_ci (b : ℕ) : ci ∈ rotMaskSet n i (2 * m + b) ↔ (2 * m + b).testBit 0 = true := by
      simp only [ci, rotMaskSet, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [Nat.add_sub_of_le (by omega), Nat.mod_self]
    have hrot0 : rotMaskSet n i (2 * m) = S.erase ci := Finset.ext fun j => by
      by_cases hj : j = ci
      · subst hj; simpa [Finset.notMem_erase] using hrot_ci 0
      · simpa [Finset.mem_erase, hj] using hrot_other j hj 0 (by decide)
    have hrot1 : rotMaskSet n i (2 * m + 1) = insert ci S := Finset.ext fun j => by
      by_cases hj : j = ci
      · subst hj; simpa using hrot_ci 1
      · simpa [Finset.mem_insert, hj] using hrot_other j hj 1 (by decide)
    have htake : (List.finRange n).take (i + 1) = (List.finRange n).take i ++ [ci] := by
      rw [List.take_succ_eq_append_getElem (by simp [hi_lt])]; simp [ci]
    rw [htake, yatesTransform_append, yatesTransform_cons, yatesTransform_nil, yatesPass, one_smul]
    simp only [Function.iterate_succ_apply']
    change (yatesStep L)[k]'_ = _
    have hev_len : (streamEvens L).length = 2 ^ (n - 1) := length_evens_two_mul hLen_i
    have ih₀ := ih (by omega) (2 * m) (by omega)
    have ih₁ := ih (by omega) (2 * m + 1) (by omega)
    by_cases hbit : k < 2 ^ (n - 1)
    · have hci_not : ci ∉ S := by rw [hci_next]; simp [Nat.testBit_lt_two_pow hbit]
      have hm_eq : m = k := Nat.mod_eq_of_lt hbit
      rw [ite_eq_right hci_not]
      simp only [yatesStep]
      rw [List.getElem_append_left (by omega), (getElem_evens (L := L) k (by omega)).2]
      simp only [← hm_eq]
      rw [ih₀, hrot0, Finset.erase_eq_of_notMem hci_not]
    · have hk_eq : k = 2 ^ (n - 1) + (k - 2 ^ (n - 1)) := by omega
      have hci_mem : ci ∈ S := by
        rw [hci_next, Nat.testBit_eq_decide_div_mod_eq, hk_eq,
          Nat.add_div_left _ (Nat.two_pow_pos _), Nat.div_eq_of_lt (by omega)]
        simp
      have hm_eq : k - 2 ^ (n - 1) = m := by
        dsimp only [m]
        conv_rhs => rw [hk_eq, Nat.add_mod_left]
        rw [Nat.mod_eq_of_lt (by omega)]
      rw [ite_eq_left hci_mem]
      simp only [yatesStep]
      rw [List.getElem_append_right (by omega)]
      have hp := (getElem_passOddsAdd (L := L) (k - 2 ^ (n - 1)) (by
        rw [length_passOddsAdd_two_mul hLen_i]; omega)).2
      simp only [hev_len] at hp ⊢
      rw [hp]
      simp only [hm_eq]
      rw [ih₀, ih₁, hrot0, hrot1, Finset.insert_eq_of_mem hci_mem, Nat.add_comm]

private theorem yatesZeta_eq_countList (x : SymAndInstance) :
    yatesZeta x.n (countMasks x) = x.countList := by
  have hlen_cm : (countMasks x).length = 2 ^ x.n := countMasks_length x
  refine List.ext_getElem (by
      rw [yatesZeta, length_yatesStep_iter_two_pow hlen_cm le_rfl, x.length_countList])
    fun k _ hk' => ?_
  have hk : k < 2 ^ x.n := by simpa using hk'
  simp only [yatesZeta]
  rw [x.getElem_countList (fun _ => false) k hk',
    yatesStep_iter_correct (fun S => (x.gates.map (gateSet x.n)).count S) (countMasks x) hlen_cm
      (fun j hj => by simp only [countMasks_eq, List.getElem_map, List.getElem_range])
      x.n le_rfl k hk,
    show (List.finRange x.n).take x.n = List.finRange x.n from List.take_of_length_le (by simp),
    rotMaskSet_self, yatesTransform_one_apply (List.nodup_finRange x.n) _ (by simp),
    equivFin_symm_eq_decide_mem_maskSet, count_eq_subsetZeta]
  exact Finset.sum_congr rfl fun T _ => by simp [gateMultiplicity, SymAndInstance.toSymAnd]

private theorem yatesZeta_mem_le (x : SymAndInstance) {v : ℕ}
    (hv : v ∈ yatesZeta x.n (countMasks x)) : v ≤ x.gates.length :=
  x.countList_le_gates_length (yatesZeta_eq_countList x ▸ hv)

private theorem yatesStep_mem_le {L : List ℕ} {M : ℕ} (hL : ∀ v ∈ L, v ≤ M) :
    ∀ v ∈ yatesStep L, v ≤ 2 * M := by
  intro v hv
  rcases List.mem_append.1 hv with hv | hv
  · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hv
    obtain ⟨h, he⟩ := getElem_evens k hk
    have := hL L[2 * k] (List.getElem_mem h)
    omega
  · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hv
    obtain ⟨h, he⟩ := getElem_passOddsAdd k hk
    have h1 := hL L[2 * k] (List.getElem_mem (by omega))
    have h2 := hL L[2 * k + 1] (List.getElem_mem h)
    omega

private theorem yatesStep_iter_mem_le (x : SymAndInstance) (i : ℕ) :
    ∀ v ∈ yatesStep^[i] (countMasks x), v ≤ 2 ^ i * x.gates.length := by
  induction i with
  | zero => simpa using fun v hv => countMasks_mem_le x hv
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    intro v hv
    have := yatesStep_mem_le ih v hv
    calc v ≤ 2 * (2 ^ i * x.gates.length) := this
      _ = 2 ^ (i + 1) * x.gates.length := by ring

private theorem computableInO_yatesZeta :
    ∃ c, ComputableInOWithOutput (fun x : SymAndInstance => yatesZeta x.n (countMasks x))
      encSymAndInstance (encList encNat)
      (fun x => (2 ^ x.n + ((encSymAndInstance x).length + 1) ^ c) * (x.n + 1) ^ c)
      (fun x => (2 ^ x.n + ((encSymAndInstance x).length + 1) ^ c) * (x.n + 1) ^ c) := by
  obtain ⟨d_ev, hev⟩ := ComputableInOWithOutput.streamEvens encNat
  obtain ⟨d_po, hpo0⟩ := ComputableInOWithOutput.streamPairAdjacentWith
    (encP := encUnit) (encA := encNat) (encB := encNat)
    (f := fun (_ : Unit) x y => x + y) (by fun_prop)
  have hpo : ComputableInOWithOutput passOddsAdd (encList encNat) (encList encNat)
      (fun L => (encList encNat L).length +
        (L.length + 1) * (listMax (fun v => (encNat v).length) L + 1) ^ d_po)
      (fun L => (encList encNat L).length +
        (L.length + 1) * (listMax (fun v => (encNat v).length) L + 1) ^ d_po) := by
    have hwrap := (ComputableInOWithOutput.constZero (encMid := encUnit) ()).prod
      (ComputableInOWithOutput.id' (encMid := encList encNat))
    refine (hpo0.comp hwrap).mono 3 (fun L => ?_) (fun L => ?_) <;>
    · enc_len [encStreamInput, encUnit_apply, zero_add]
  let D_st := max d_ev (max d_po 1)
  have hyst : ComputableInOWithOutput yatesStep (encList encNat) (encList encNat)
      (fun L => (encList encNat L).length +
        (L.length + 1) * (listMax (fun v => (encNat v).length) L + 1) ^ D_st)
      (fun L => (encList encNat L).length +
        (L.length + 1) * (listMax (fun v => (encNat v).length) L + 1) ^ D_st) := by
    refine ((ComputableInOWithOutput.of_linear (ComputableInDegree.listAppend encNat)).comp_linear
      (hev.prod hpo)).weaken ⟨2, fun L => ?_⟩ ⟨2, fun L => ?_⟩ <;>
    · dsimp only
      set m := listMax (fun v => (encNat v).length) L + 1
      have hp1 : m ^ d_ev ≤ m ^ D_st := Nat.pow_le_pow_right (by omega) (le_max_left _ _)
      have hp2 : m ^ d_po ≤ m ^ D_st :=
        Nat.pow_le_pow_right (by omega) ((le_max_left d_po 1).trans (le_max_right _ _))
      have hm1 := Nat.mul_le_mul_left (L.length + 1) hp1
      have hm2 := Nat.mul_le_mul_left (L.length + 1) hp2
      have hle := hp1.trans (Nat.le_mul_of_pos_left _ (by omega : 0 < L.length + 1))
      omega
  obtain ⟨c_cm, hcm⟩ := computableInO_countMasks
  let W (x : SymAndInstance) := x.n + Nat.log2 ((encSymAndInstance x).length + 1) + 2
  have hmax_k (x : SymAndInstance) (k : ℕ) (hk : k ≤ x.n) :
      listMax (fun v => (encNat v).length) (yatesStep^[k] (countMasks x)) + 1 ≤ W x := by
    have hle : listMax (fun v => (encNat v).length) (yatesStep^[k] (countMasks x)) ≤
        x.n + Nat.log2 ((encSymAndInstance x).length + 1) + 1 := listMax_le fun v hv => by
      have hpow : 2 ^ k * x.gates.length ≤ 2 ^ x.n * ((encSymAndInstance x).length + 1) :=
        Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hk)
          ((gates_length_le_encSymAndInstance x).trans (Nat.le_succ _))
      exact (length_encNat_mono ((yatesStep_iter_mem_le x k v hv).trans hpow)).trans
        (length_encNat_mul_pow_le x.n (encSymAndInstance x).length)
    dsimp only [W]; omega
  have henc_k (x : SymAndInstance) (k : ℕ) (hk : k ≤ x.n) :
      (encList encNat (yatesStep^[k] (countMasks x))).length ≤ 2 ^ x.n * (2 * W x + 1) := by
    have hlen := length_yatesStep_iter_two_pow (countMasks_length x) hk
    exact (length_encList_le encNat _ fun v hv => by
      have := (le_listMax hv).trans (Nat.le_of_succ_le (hmax_k x k hk)); omega).trans
      (by rw [hlen])
  let R_y (x : SymAndInstance) := 2 ^ x.n * (2 * W x + 1) + (2 ^ x.n + 1) * W x ^ D_st
  have hstep_R (x : SymAndInstance) (k : ℕ) (hk : k ≤ x.n) :
      (encList encNat (yatesStep^[k] (countMasks x))).length +
        ((yatesStep^[k] (countMasks x)).length + 1) *
          (listMax (fun v => (encNat v).length) (yatesStep^[k] (countMasks x)) + 1) ^ D_st ≤
        R_y x := by
    have h1 := henc_k x k hk
    have h2 := length_yatesStep_iter_two_pow (countMasks_length x) hk
    have hm := Nat.mul_le_mul_left (2 ^ x.n + 1) (Nat.pow_le_pow_left (hmax_k x k hk) D_st)
    dsimp only [R_y]; rw [h2]; omega
  have hit := ComputableInOWithOutput.iterate computableInO_n_nat hcm hyst
    (R := R_y) (Q := R_y) (B := fun x => 2 ^ x.n * (2 * W x + 1)) hstep_R hstep_R henc_k
  let C_y := max c_cm (2 * D_st + 3)
  have hwork : (fun x => (2 ^ x.n + 1) * W x ^ (D_st + 1)) ≼ symBox C_y (fun _ => 0) :=
    symBox_stream_work (k := 1) (fun _ => by omega) (fun x => by
      dsimp only [W]
      have : x.n ≤ x.n * (Nat.log2 ((encSymAndInstance x).length + 1) + 2) :=
        Nat.le_mul_of_pos_right _ (by omega)
      nlinarith) (by dsimp [C_y]; omega) (by dsimp [C_y]; omega) (fun _ => 0)
  have hNR_y : (fun x => (x.n + 1) * (R_y x + 2 ^ x.n * (2 * W x + 1))) ≼
      symBox C_y (fun _ => 0) :=
    (BigOLe.of_le fun x => by
      have hW1 : W x ≤ W x ^ D_st := Nat.le_self_pow (by dsimp [D_st]; omega) _
      have h1 : 2 ^ x.n * (2 * W x + 1) ≤ 3 * ((2 ^ x.n + 1) * W x ^ D_st) :=
        (Nat.mul_le_mul (by omega : 2 ^ x.n ≤ 2 ^ x.n + 1)
          (by dsimp [W] at hW1 ⊢; omega : 2 * W x + 1 ≤ 3 * W x ^ D_st)).trans_eq (by ring)
      calc (x.n + 1) * (R_y x + 2 ^ x.n * (2 * W x + 1))
          ≤ W x * (7 * ((2 ^ x.n + 1) * W x ^ D_st)) :=
            Nat.mul_le_mul (by dsimp [W]; omega) (by dsimp [R_y]; omega)
        _ = 7 * ((2 ^ x.n + 1) * W x ^ (D_st + 1)) := by rw [pow_succ]; ring).trans
      (hwork.const_mul 7)
  have hNsq : (fun x => (x.n + 1) * ((encNat x.n).length + 1) ^ 2) ≼ symBox C_y (fun _ => 0) :=
    BigOLe.of_le_linear 4 0 fun x => by
      have hlen := encNat_length_le_succ x.n
      have hsq : ((encNat x.n).length + 1) ^ 2 ≤ 4 * (x.n + 1) ^ 2 :=
        (Nat.pow_le_pow_left (by omega : (encNat x.n).length + 1 ≤ 2 * (x.n + 1)) 2).trans_eq
          (by ring)
      have hN3 := n_pow_le_symBox (by dsimp [C_y]; omega : 3 ≤ C_y) (fun _ => 0) x
      calc (x.n + 1) * ((encNat x.n).length + 1) ^ 2
          ≤ (x.n + 1) * (4 * (x.n + 1) ^ 2) := Nat.mul_le_mul_left _ hsq
        _ = 4 * (x.n + 1) ^ 3 := by ring
        _ ≤ 4 * symBox C_y (fun _ => 0) x + 0 := by omega
  have hNR : (fun x => (x.n + 1) * (R_y x + 2 ^ x.n * (2 * W x + 1) +
      ((encNat x.n).length + 1) ^ 2)) ≼ symBox C_y (fun _ => 0) :=
    (BigOLe.of_le fun x => by rw [Nat.mul_add]).trans (hNR_y.add hNsq)
  have henc := BigOLe.of_le (enc_le_symBox (by dsimp [C_y]; omega : 1 ≤ C_y) (fun _ => 0))
  have hcm_b :
      (fun x => (2 ^ x.n + ((encSymAndInstance x).length + 1) ^ c_cm) * (x.n + 1) ^ c_cm) ≼
        symBox C_y (fun _ => 0) :=
    BigOLe.of_le (symBox_zero_le_symBox (le_max_left c_cm _) (fun _ => 0))
  have hT := (henc.add hcm_b).add hNR
  refine ⟨C_y, symBox_zero_weaken (hit.weaken hT ((BigOLe.of_le fun x => ?_).trans hT))⟩
  have hnsq : (encNat x.n).length ≤ ((encNat x.n).length + 1) ^ 2 :=
    (Nat.le_succ _).trans (Nat.le_self_pow (by decide) _)
  have hmul := Nat.le_mul_of_pos_left
    (R_y x + 2 ^ x.n * (2 * W x + 1) + ((encNat x.n).length + 1) ^ 2) (by omega : 0 < x.n + 1)
  omega

/-! ### Stage 4: Tabulating `out` and batched lookup via `gatherByKey` -/

private def tabulateStep (out : ℕ → Bool) (p : ℕ × List (ℕ × Bool)) : ℕ × List (ℕ × Bool) :=
  (p.1 + 1, (p.1, out p.1) :: p.2)

private def tabulateOut (out : ℕ → Bool) (s : ℕ) : List (ℕ × Bool) :=
  (s, out s) :: ((tabulateStep out)^[s] (0, [])).2

private theorem tabulateStep_iter (out : ℕ → Bool) (k : ℕ) :
    ((tabulateStep out)^[k] (0, [])).1 = k ∧
      ((tabulateStep out)^[k] (0, [])).2 =
        (List.range k).reverse.map fun j => (j, out j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', tabulateStep, ih.1, ih.2, List.range_succ,
      List.reverse_append, List.reverse_singleton, List.singleton_append, List.map_cons]
    exact ⟨rfl, rfl⟩

private theorem tabulateOut_eq (out : ℕ → Bool) (s : ℕ) :
    tabulateOut out s = (List.range (s + 1)).reverse.map fun j => (j, out j) := by
  rw [tabulateOut, (tabulateStep_iter out s).2, List.range_succ, List.reverse_append,
    List.reverse_singleton, List.singleton_append, List.map_cons]

private theorem truthTableList_eq_gatherByKey (x : SymAndInstance) (out : ℕ → Bool) :
    gatherByKey x.gates.length.size false (tabulateOut out x.gates.length)
        (yatesZeta x.n (countMasks x)) =
      x.truthTableList out := by
  set s := x.gates.length
  set g := yatesZeta x.n (countMasks x)
  have hfst : (tabulateOut out s).map Prod.fst = (List.range (s + 1)).reverse := by
    rw [tabulateOut_eq, List.map_map]
    exact List.map_id _
  have hnodup : ((tabulateOut out s).map Prod.fst).Nodup :=
    hfst ▸ List.nodup_reverse.mpr List.nodup_range
  have hd : ∀ p ∈ tabulateOut out s, p.1 < 2 ^ s.size := by
    intro p hp
    rw [tabulateOut_eq, List.mem_map] at hp
    obtain ⟨j, hj, rfl⟩ := hp
    rw [List.mem_reverse, List.mem_range] at hj
    exact (Nat.lt_succ_iff.mp hj).trans_lt (Nat.lt_size_self s)
  have hq : ∀ v ∈ g, v < 2 ^ s.size := fun v hv =>
    (yatesZeta_mem_le x hv).trans_lt (Nat.lt_size_self s)
  rw [gatherByKey_eq s.size false (tabulateOut out s) g hnodup hd hq,
    SymAndInstance.truthTableList_eq_map_countList, ← yatesZeta_eq_countList x]
  refine List.map_congr_left fun v hv => ?_
  have hfind : (tabulateOut out s).find? (fun p => p.1 == v) = some (v, out v) := by
    rw [tabulateOut_eq, List.find?_map]
    have hmem : v ∈ (List.range (s + 1)).reverse :=
      List.mem_reverse.mpr (List.mem_range.mpr (Nat.lt_succ_of_le (yatesZeta_mem_le x hv)))
    simp only [Function.comp_def]
    cases hf : (List.range (s + 1)).reverse.find? (fun j => j == v) with
    | none => exact absurd (List.find?_eq_none.mp hf v hmem) (by simp)
    | some j =>
      have hj : j = v := by simpa using List.find?_some hf
      subst hj
      rfl
  simp [hfind]

private theorem computableInO_gates_len :
    ComputableInOWithOutput (fun x : SymAndInstance => x.gates.length) encSymAndInstance encNat
      (fun x => (encSymAndInstance x).length) (fun x => (encSymAndInstance x).length) :=
  (ComputableInOWithOutput.listLengthBin encBits).comp_linear encSymAndInstance_gates_inO

private theorem computableInO_size_gates :
    ∃ c, ComputableInOWithOutput (fun x : SymAndInstance => Nat.size x.gates.length)
      encSymAndInstance encNat
      (fun x => ((encSymAndInstance x).length + 1) ^ c)
      (fun x => ((encSymAndInstance x).length + 1) ^ c) := by
  have h : ComputableInPolyTime (fun x : SymAndInstance => Nat.size x.gates.length)
      encSymAndInstance encNat :=
    ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.binary_size.comp
        (ComputableInPolyTime.unary_to_binary.comp (by fun_prop)))
  obtain ⟨c, _, hdeg⟩ := h.exists_degree
  exact ⟨c, hdeg.inO⟩

private theorem computableInO_tabulateOut {out : ℕ → Bool} {T S : ℕ → ℕ}
    (hT_mono : Monotone T) (hS_mono : Monotone S)
    (hout : ComputableInOWithOutput out encNat encBool T S) :
    ∃ c, ComputableInOWithOutput (fun x : SymAndInstance => tabulateOut out x.gates.length)
      encSymAndInstance (encList (encProd encNat encBool))
      (fun x => ((encSymAndInstance x).length + 1) ^ c * (T x.gates.length + 1))
      (fun x => ((encSymAndInstance x).length + 1) ^ c * (S x.gates.length + 1)) := by
  let encE := encProd encNat encBool
  have hfst := ComputableInOWithOutput.fst encNat (encList encE)
  have hcons : ComputableInOWithOutput (fun p : ℕ × List (ℕ × Bool) => (p.1, out p.1) :: p.2)
      (encProd encNat (encList encE)) (encList encE)
      (fun p => (encProd encNat (encList encE) p).length + T p.1)
      (fun p => (encProd encNat (encList encE) p).length + S p.1) :=
    ((ComputableInOWithOutput.of_linear (ComputableInDegree.cons encE)).comp_linear
      ((hfst.prod (hout.comp hfst)).prod (ComputableInOWithOutput.snd encNat (encList encE)))).mono
        4
      (fun _ => by omega) (fun _ => by omega)
  have hstep : ComputableInOWithOutput (tabulateStep out)
      (encProd encNat (encList encE)) (encProd encNat (encList encE))
      (fun p => (encProd encNat (encList encE) p).length + ((encNat p.1).length + 1) ^ 2 + T p.1)
      (fun p => (encProd encNat (encList encE) p).length + ((encNat p.1).length + 1) ^ 2 + S p.1) :=
    ((ComputableInOWithOutput.natSucc.comp hfst).prod hcons).mono 2 (fun _ => by omega) (fun p => by
      have : (encNat p.1).length + 1 ≤ ((encNat p.1).length + 1) ^ 2 :=
        Nat.le_self_pow (by decide) _
      omega)
  have hk_len (x : SymAndInstance) {k : ℕ} (hk : k ≤ x.gates.length) :
      (encNat k).length + 1 ≤ (encSymAndInstance x).length + 1 :=
    Nat.succ_le_succ
      ((length_encNat_le_self k).trans (hk.trans (gates_length_le_encSymAndInstance x)))
  have hstep_enc_le (x : SymAndInstance) (k : ℕ) (hk : k ≤ x.gates.length) :
      (encProd encNat (encList encE) ((tabulateStep out)^[k] (0, []))).length ≤
        14 * ((encSymAndInstance x).length + 1) ^ 2 := by
    obtain ⟨hf, hl⟩ := tabulateStep_iter out k
    set A := (encSymAndInstance x).length + 1
    have hA1 : 1 ≤ A := Nat.succ_pos _
    have hkA : k ≤ A := (hk.trans (gates_length_le_encSymAndInstance x)).trans (Nat.le_succ _)
    have hkn : (encNat k).length ≤ A := (length_encNat_le_self k).trans hkA
    have hlist := length_encList_le encE ((List.range k).reverse.map fun j => (j, out j))
      (b := 2 * A + 3) fun p hp => by
        obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hp
        have hmn := (length_encNat_mono
          (Nat.le_of_lt (List.mem_range.mp (List.mem_reverse.mp hm)))).trans hkn
        have := encBool_length_le_two (out m)
        enc_len [encE]
    simp only [List.length_map, List.length_reverse, List.length_range] at hlist
    have hA_sq : A ≤ A ^ 2 := Nat.le_self_pow (by decide) A
    rw [length_encProd, hf, hl]
    nlinarith
  have hit := ComputableInOWithOutput.iterate computableInO_gates_len
    (ComputableInOWithOutput.const (encIn := encSymAndInstance)
      (encMid := encProd encNat (encList encE))
      ((0 : ℕ), ([] : List (ℕ × Bool)))) hstep
    (R := fun x => 15 * ((encSymAndInstance x).length + 1) ^ 2 + T x.gates.length)
    (Q := fun x => 15 * ((encSymAndInstance x).length + 1) ^ 2 + S x.gates.length)
    (fun x k hk => by
      rw [(tabulateStep_iter out k).1]
      linarith [hstep_enc_le x k hk, Nat.pow_le_pow_left (hk_len x hk) 2, hT_mono hk])
    (fun x k hk => by
      rw [(tabulateStep_iter out k).1]
      linarith [hstep_enc_le x k hk, Nat.pow_le_pow_left (hk_len x hk) 2, hS_mono hk])
    hstep_enc_le
  have htab : ComputableInOWithOutput (fun x : SymAndInstance => tabulateOut out x.gates.length)
      encSymAndInstance (encList encE) _ _ :=
    (hcons.comp hit).of_enc_eq fun x => congrArg (encList encE) <| by
      simp only [Function.comp_apply, tabulateOut, (tabulateStep_iter out x.gates.length).1]
  have hmain (F : ℕ → ℕ) :
      (fun x : SymAndInstance =>
        (encSymAndInstance x).length + (encSymAndInstance x).length +
          (x.gates.length + 1) * (15 * ((encSymAndInstance x).length + 1) ^ 2 +
            F x.gates.length + 14 * ((encSymAndInstance x).length + 1) ^ 2 +
            ((encNat x.gates.length).length + 1) ^ 2) +
          ((encProd encNat (encList encE) ((tabulateStep out)^[x.gates.length] (0, []))).length +
            F ((tabulateStep out)^[x.gates.length] (0, [])).1)) ≼
        fun x => ((encSymAndInstance x).length + 1) ^ 3 * (F x.gates.length + 1) := by
    refine BigOLe.of_le_linear 48 0 fun x => ?_
    set A := (encSymAndInstance x).length + 1
    have hg : x.gates.length + 1 ≤ A := Nat.succ_le_succ (gates_length_le_encSymAndInstance x)
    have hsq : ((encNat x.gates.length).length + 1) ^ 2 ≤ A ^ 2 :=
      Nat.pow_le_pow_left (hk_len x le_rfl) 2
    have hA1 : 1 ≤ A := Nat.succ_pos _
    have hA2 : A ≤ A ^ 2 := Nat.le_self_pow (by decide) A
    have hA3 : A ^ 2 ≤ A ^ 3 := Nat.pow_le_pow_right hA1 (by decide)
    have hprod : (x.gates.length + 1) * (30 * A ^ 2 + F x.gates.length) ≤
        30 * (A ^ 3 * (F x.gates.length + 1)) := by
      have h2 : 30 * A ^ 2 + F x.gates.length ≤ 30 * A ^ 2 * (F x.gates.length + 1) := by
        nlinarith [Nat.one_le_pow 2 A hA1]
      exact (Nat.mul_le_mul hg h2).trans_eq (by ring)
    have henc : (encProd encNat (encList encE)
        ((tabulateStep out)^[x.gates.length] (0, []))).length ≤ 14 * A ^ 2 :=
      hstep_enc_le x x.gates.length le_rfl
    have hA_enc : (encSymAndInstance x).length ≤ A := Nat.le_succ _
    rw [(tabulateStep_iter out x.gates.length).1]
    nlinarith [Nat.mul_le_mul_left (x.gates.length + 1)
        (show 15 * A ^ 2 + F x.gates.length + 14 * A ^ 2 +
          ((encNat x.gates.length).length + 1) ^ 2 ≤ 30 * A ^ 2 + F x.gates.length by omega),
      Nat.one_le_pow 3 A hA1]
  refine ⟨3, htab.weaken (hmain T) ((BigOLe.of_le fun x => ?_).trans (hmain S))⟩
  have h1 : (encNat x.gates.length).length ≤ ((encNat x.gates.length).length + 1) ^ 2 :=
    (Nat.le_succ _).trans (Nat.le_self_pow (by decide) _)
  have h2 := Nat.le_mul_of_pos_left
    (15 * ((encSymAndInstance x).length + 1) ^ 2 + S x.gates.length +
      14 * ((encSymAndInstance x).length + 1) ^ 2 + ((encNat x.gates.length).length + 1) ^ 2)
    (by omega : 0 < x.gates.length + 1)
  omega

/-- **Williams's Evaluation Lemma on multi-tape Turing machines** ([Williams2014], Lemma 4.2,
Proof 1): given any monotonic binary-input Turing-machine evaluator `out` running in time `T` and
space `S`, `x.truthTableList out` is computed in time
`O((2 ^ x.n + ((encSymAndInstance x).length + 1) ^ c * (T x.gates.length + 1)) * (x.n + 1) ^ c)`
and space
`O((2 ^ x.n + ((encSymAndInstance x).length + 1) ^ c * (S x.gates.length + 1)) * (x.n + 1) ^ c)`. -/
theorem computableInO_truthTableList_of_computableInO {out : ℕ → Bool} {T S : ℕ → ℕ}
    (hT_mono : Monotone T) (hS_mono : Monotone S)
    (hout : ComputableInOWithOutput out encNat encBool T S) :
    ∃ c,
      ComputableInOWithOutput
      (fun x : SymAndInstance => x.truthTableList out) encSymAndInstance encBits
      (fun x => (2 ^ x.n + ((encSymAndInstance x).length + 1) ^ c * (T x.gates.length + 1)) *
        (x.n + 1) ^ c)
      (fun x => (2 ^ x.n + ((encSymAndInstance x).length + 1) ^ c * (S x.gates.length + 1)) *
        (x.n + 1) ^ c) := by
  obtain ⟨c_sz, hsz⟩ := computableInO_size_gates
  obtain ⟨c_tab, htab⟩ := computableInO_tabulateOut hT_mono hS_mono hout
  obtain ⟨c_y, hyates⟩ := computableInO_yatesZeta
  let M (x : SymAndInstance) := Nat.log2 ((encSymAndInstance x).length + 1) + 2
  have hlog (x : SymAndInstance) {v : ℕ} (hv : v ≤ x.gates.length) : (encNat v).length ≤ M x :=
    (length_encNat_le_log2 (hv.trans ((gates_length_le_encSymAndInstance x).trans
      (Nat.le_succ _)))).trans (Nat.le_succ _)
  have hMD (x : SymAndInstance) : ∀ p ∈ tabulateOut out x.gates.length,
      (encNat p.1).length ≤ M x ∧ (encBool p.2).length ≤ M x := fun p hp => by
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp (tabulateOut_eq out x.gates.length ▸ hp)
    exact ⟨hlog x (Nat.lt_succ_iff.mp (List.mem_range.mp (List.mem_reverse.mp hj))),
      (encBool_length_le_two _).trans (Nat.le_add_left _ _)⟩
  obtain ⟨d, hgather⟩ := computableInO_gatherByKey false hsz htab hyates hMD
    (fun x q hq => hlog x (yatesZeta_mem_le x hq))
  let C := c_sz + c_tab + c_y + 2 * (d + 1) + 1
  let g (x : SymAndInstance) := yatesZeta x.n (countMasks x)
  let N_g (x : SymAndInstance) := (tabulateOut out x.gates.length).length + (g x).length
  let W_g (x : SymAndInstance) := (encNat x.gates.length.size).length + (g x).length.size + M x + 1
  let K_g (x : SymAndInstance) := x.gates.length.size + (g x).length.size + 1
  have hwork (G : ℕ → ℕ) : (fun x => K_g x * ((N_g x + 1) * W_g x ^ d + 1)) ≼ symBox C G := by
    have hsw := symBox_stream_work (entries := fun x => N_g x + 1)
      (width := fun x => W_g x + K_g x) (k := 8) (e := d + 1) (C := C)
      (fun x => by
        have htl : (tabulateOut out x.gates.length).length = x.gates.length + 1 := by
          simp [tabulateOut_eq]
        have hgl : (g x).length = 2 ^ x.n := by
          simp [g, yatesZeta_eq_countList]
        have := gates_length_le_encSymAndInstance x
        dsimp only [N_g]
        omega)
      (fun x => by
        have hg := gates_length_le_encSymAndInstance x
        have hsz_le : x.gates.length.size ≤ Nat.log2 ((encSymAndInstance x).length + 1) + 1 := by
          nat_log
        have hgs : (g x).length.size ≤ x.n + 1 := by
          rw [show (g x).length = 2 ^ x.n by simp [g, yatesZeta_eq_countList]]
          nat_log
        have henc := hlog x (Nat.size_le_self _)
        dsimp only [W_g, K_g, M] at henc ⊢
        nlinarith)
      (by omega) (by omega) G
    refine (BigOLe.of_le fun x => ?_).trans (hsw.const_mul 2)
    have h1 : 1 ≤ (N_g x + 1) * (W_g x + K_g x) ^ d :=
      Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos (Nat.succ_pos _))
    have hp := Nat.mul_le_mul_left (N_g x + 1)
      (Nat.pow_le_pow_left (Nat.le_add_right (W_g x) (K_g x)) d)
    have hm := Nat.mul_le_mul (Nat.le_add_left (K_g x) (W_g x)) (Nat.add_le_add hp h1)
    linarith [show (W_g x + K_g x) * ((N_g x + 1) * (W_g x + K_g x) ^ d +
        (N_g x + 1) * (W_g x + K_g x) ^ d) = 2 * ((N_g x + 1) * (W_g x + K_g x) ^ (d + 1)) by ring]
  have hbound (G : ℕ → ℕ) :=
    ((((BigOLe.of_le (enc_le_symBox (by omega : 1 ≤ C) G)).add
      (BigOLe.of_le (A_pow_le_symBox (by omega : c_sz ≤ C) G))).add
      (BigOLe.of_le (A_pow_mul_le_symBox (by omega : c_tab ≤ C) G))).add
      (BigOLe.of_le (symBox_zero_le_symBox (by omega : c_y ≤ C) G))).add (hwork G)
  have hbits :=
    ((ComputableInOWithOutput.of_linear ComputableInDegree.listToBits).comp_linear hgather).weaken
    (hbound T) ((BigOLe.of_le fun x => Nat.add_le_add_left
      ((Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))) _).trans (hbound S))
  exact ⟨C, hbits.of_enc_eq fun x => congrArg encBits (truthTableList_eq_gatherByKey x out).symm⟩

/-- **Williams's Evaluation Lemma on multi-tape Turing machines** ([Williams2014], Lemma 4.2,
Proof 1): for any polynomial-time symmetric gate evaluator `out`, evaluating `x.truthTableList out`
across all `2 ^ x.n` inputs runs in time and space
`O((2 ^ x.n + ((encSymAndInstance x).length + 1) ^ c) * (x.n + 1) ^ c)`. -/
theorem computableInO_truthTableList {out : ℕ → Bool}
    (hout : ComputableInPolyTime out encNat encBool) :
    ∃ c,
      ComputableInOWithOutput
      (fun x : SymAndInstance => x.truthTableList out) encSymAndInstance encBits
      (fun x => (2 ^ x.n + ((encSymAndInstance x).length + 1) ^ c) * (x.n + 1) ^ c)
      (fun x => (2 ^ x.n + ((encSymAndInstance x).length + 1) ^ c) * (x.n + 1) ^ c) := by
  obtain ⟨d, _, hdeg⟩ := hout.exists_degree
  let B : ℕ → ℕ := fun n => ((encNat n).length + 1) ^ d
  have hmono : Monotone B := fun a b hab =>
    Nat.pow_le_pow_left (by have := length_encNat_mono hab; omega) d
  obtain ⟨c, hc⟩ := computableInO_truthTableList_of_computableInO hmono hmono hdeg.inO
  refine ⟨c + d, hc.mono 2 (fun x => ?_) (fun x => ?_)⟩ <;>
  · set A := (encSymAndInstance x).length + 1
    set N := x.n + 1
    have hg := gates_length_le_encSymAndInstance x
    have hlen := length_encNat_le_self x.gates.length
    have hB : B x.gates.length + 1 ≤ 2 * A ^ d := by
      have h1 : B x.gates.length ≤ A ^ d := by
        dsimp only [B]
        exact Nat.pow_le_pow_left (by omega) d
      have h2 : 1 ≤ A ^ d := Nat.one_le_pow _ _ (Nat.succ_pos _)
      omega
    have hN : N ^ c ≤ N ^ (c + d) := Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)
    calc (2 ^ x.n + A ^ c * (B x.gates.length + 1)) * N ^ c
        ≤ (2 ^ x.n + A ^ c * (2 * A ^ d)) * N ^ (c + d) :=
          Nat.mul_le_mul (Nat.add_le_add_left (Nat.mul_le_mul_left _ hB) _) hN
      _ ≤ (2 * (2 ^ x.n + A ^ (c + d))) * N ^ (c + d) := by
          refine Nat.mul_le_mul_right _ ?_
          have hpow_c : A ^ c * (2 * A ^ d) = 2 * A ^ (c + d) := by rw [pow_add]; ring
          have h2n : 1 ≤ 2 ^ x.n := Nat.one_le_pow _ _ (by decide)
          omega
      _ = 2 * ((2 ^ x.n + A ^ (c + d)) * N ^ (c + d)) := by ring
      _ ≤ 2 * ((2 ^ x.n + A ^ (c + d)) * N ^ (c + d) + 1) :=
          Nat.mul_le_mul_left 2 (Nat.le_succ _)

/-- **Yates zeta count table on multi-tape Turing machines**: computing the satisfied-AND count for
all `2 ^ x.n` inputs (`SymAndInstance.countList`, independent of any symmetric output gate `out`)
runs in time and space `O((2 ^ x.n + ((encSymAndInstance x).length + 1) ^ c) * (x.n + 1) ^ c)`. -/
theorem computableInO_countList :
    ∃ c, ComputableInOWithOutput SymAndInstance.countList encSymAndInstance (encList encNat)
      (fun x => (2 ^ x.n + ((encSymAndInstance x).length + 1) ^ c) * (x.n + 1) ^ c)
      (fun x => (2 ^ x.n + ((encSymAndInstance x).length + 1) ^ c) * (x.n + 1) ^ c) := by
  obtain ⟨c, hc⟩ := computableInO_yatesZeta
  exact ⟨c, hc.of_enc_eq fun x => congrArg (encList encNat) (yatesZeta_eq_countList x).symm⟩

end MultiTapeTM
end Cslib.Circuits.Boolean.SymAnd
