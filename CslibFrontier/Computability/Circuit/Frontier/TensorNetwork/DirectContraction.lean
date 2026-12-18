/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.Explicit
public import CslibFrontier.Computability.GenericRAM.Native.BooleanFold
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString.Positions
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.Data.List.OfFnGetD
import CslibFrontier.Foundations.Data.Nat.ResidueSum
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.NatLog
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD

/-!
# Contracting an explicit tensor network by direct summation

The leaf and small-size case of the contraction theorem, Theorem D.1 of [OpenAI2026ETH]
(Appendix D.4.7, p. 64), where a leaf sums directly over all Boolean edge assignments, and the
fallback for small sizes (Appendix D.4.2, p. 58). On an input `x : ContractionInput` with
precision `x.precision`, row count `x.rows` (the bipartition the fast algorithm uses) and explicit
network `x.network`, direct summation computes the contraction of `x.network` modulo
`2 ^ x.precision`. It ignores `x.rows`.

`directContraction` streams over the `2 ^ m` assignments of bits to the `m` edges with
`Cslib.GenericRAM.BooleanFold`, in their binary order, keeping only the current index and a live
state `SumState` pairing the precision and network (`SumParams`) with an accumulator below `2 ^ P`.
For each assignment it multiplies the table entries at the bits on the ports, reducing modulo
`2 ^ P` after each factor (`weightMod`), and adds the product to the accumulator modulo `2 ^ P`
(`sumStep`). `directContraction_eq` proves that the result is
`x.network.contraction % 2 ^ x.precision`.

**Input encoding** (`encContractionInput`). A `ContractionInput` is encoded as a right-nested
triple of its fields: `precision` in unary, then `rows` in binary and `network`. The network `d`
(`encExplicitNetwork`) is the pair of its number of edges, in unary, and its list of vertices. Each
vertex is the pair of its list of ports and its table, both lists of binary numbers. The unary
fields keep the arithmetic modulo `2 ^ P` and the streamed assignments polynomial in the input
length.

**Precision in binary** (`directContractionBinaryCertificate`). The same `ContractionInput` with
`precision` in binary (`encBinaryInput`) is handled by capping first: the contraction is below
`2 ^ |d|` for `|d|` the encoded length of `d`, so `precision` can be replaced by the unary
`min |d| precision` (`capPrecision`) without changing the residue. The bounds carry over.

## Main definitions

* `Cslib.Circuits.Frontier.ExplicitTensorNetwork.ContractionInput`,
  `Cslib.Circuits.Frontier.ExplicitTensorNetwork.SumParams`,
  `Cslib.Circuits.Frontier.ExplicitTensorNetwork.SumState`: the contraction input, loop parameters,
  and streaming loop state records.
* `Cslib.Circuits.Frontier.ExplicitTensorNetwork.weightMod`: the weight of an assignment modulo
  `2 ^ P`.
* `Cslib.Circuits.Frontier.ExplicitTensorNetwork.sumStep`: one step of direct summation.
* `Cslib.Circuits.Frontier.ExplicitTensorNetwork.directContraction`: direct summation on a
  `ContractionInput`.
* `Cslib.Circuits.Frontier.ExplicitTensorNetwork.encExplicitNetwork`,
  `Cslib.Circuits.Frontier.ExplicitTensorNetwork.encContractionInput`,
  `Cslib.Circuits.Frontier.ExplicitTensorNetwork.encSumParams`,
  `Cslib.Circuits.Frontier.ExplicitTensorNetwork.encWeightInput`,
  `Cslib.Circuits.Frontier.ExplicitTensorNetwork.encSumState`,
  `Cslib.Circuits.Frontier.ExplicitTensorNetwork.encBinaryInput`: the input and state encodings.
* `Cslib.Circuits.Frontier.ExplicitTensorNetwork.directContractionCertificate`: one native
  machine for direct summation, streaming with `BooleanFold`.
* `Cslib.Circuits.Frontier.ExplicitTensorNetwork.capPrecision`,
  `Cslib.Circuits.Frontier.ExplicitTensorNetwork.directContractionBinaryCertificate`: capping a
  binary precision, and direct summation with the precision in binary.

## Main results

* `Cslib.Circuits.Frontier.ExplicitTensorNetwork.weightMod_ofFn`: the weight of an assignment.
* `Cslib.Circuits.Frontier.ExplicitTensorNetwork.directContraction_eq`: direct summation computes
  the contraction modulo `2 ^ P`.
* `Cslib.Circuits.Frontier.ExplicitTensorNetwork.runPrefix_sumStep`: every prefix of the loop
  retains the input and keeps its accumulator below `2 ^ P`.
* `Cslib.Circuits.Frontier.ExplicitTensorNetwork.weightMod_polyTime`,
  `Cslib.Circuits.Frontier.ExplicitTensorNetwork.sumStep_polyTime`,
  `Cslib.Circuits.Frontier.ExplicitTensorNetwork.numEdges_polyTime`,
  `Cslib.Circuits.Frontier.ExplicitTensorNetwork.initial_polyTime`: the weight, one step, the
  width and the initial state in polynomial time.
* `Cslib.Circuits.Frontier.ExplicitTensorNetwork.directContractionCertificate_bounds`: on every
  input, polynomial workspace and time `2 ^ m + 1` times a polynomial in the input length, where
  `m` is the number of edges.
* `Cslib.Circuits.Frontier.ExplicitTensorNetwork.exists_directContractionCertificate_le`: the same
  with one constant, time `K (n + 1) ^ K 2 ^ m` and workspace `K (n + 1) ^ K` for input length
  `n`.
* `Cslib.Circuits.Frontier.ExplicitTensorNetwork.exists_computableInO_contraction_mod`: the
  contraction modulo `2 ^ P` is computable within time `(n + 1) ^ K 2 ^ m` and space
  `(n + 1) ^ K`, up to constants, on every input.

* `Cslib.Circuits.Frontier.ExplicitTensorNetwork.contraction_lt_two_pow_length`,
  `Cslib.Circuits.Frontier.ExplicitTensorNetwork.contraction_mod_two_pow_min`,
  `Cslib.Circuits.Frontier.ExplicitTensorNetwork.capPrecision_polyTime`: the contraction is below
  `2 ^ |d|`, so capping the precision at `|d|` keeps the residue, in polynomial time.
* `Cslib.Circuits.Frontier.ExplicitTensorNetwork.directContractionBinaryCertificate_bounds`,
  `Cslib.Circuits.Frontier.ExplicitTensorNetwork.exists_directContractionBinaryCertificate_le`:
  the same bounds with the precision in binary.

These bounds hold on every input because the live state keeps only the binary index, the input
and an accumulator below `2 ^ P`, and `P` is unary (`runPrefix_sumStep`, with
`Cslib.GenericRAM.BooleanFold.certificate_bounds`) or capped at the input length.

## References

* [OpenAI2026ETH], Theorem D.1 (Appendix D.1, p. 53) and its proof (Appendix D.4.7, p. 64).
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ExplicitTensorNetwork

open Cslib.BitString Cslib.GenericRAM Turing.MultiTapeTM

/-- An input to explicit tensor-network contraction: a precision `precision` (for reduction modulo
`2 ^ precision`), the number `rows` of row vertices in the bipartition, and the explicit Boolean
tensor network `network`. -/
@[ext] structure ContractionInput where
  /-- The precision `P`: the contraction is computed modulo `2 ^ P`. -/
  precision : ℕ
  /-- The number `r` of row vertices in the bipartition (unused by direct summation). -/
  rows : ℕ
  /-- The explicit Boolean tensor network over `ℕ`. -/
  network : ExplicitTensorNetwork ℕ

/-- The fixed parameters retained across direct summation: a precision `precision` and an explicit
Boolean tensor network `network`. -/
@[ext] structure SumParams where
  /-- The precision `P` for reducing weights and partial sums modulo `2 ^ P`. -/
  precision : ℕ
  /-- The explicit Boolean tensor network being contracted. -/
  network : ExplicitTensorNetwork ℕ

/-- The live state of the `BooleanFold` loop in direct summation: the retained parameters `params`
paired with the running accumulator `acc` modulo `2 ^ params.precision`. -/
@[ext] structure SumState where
  /-- The retained precision and explicit network. -/
  params : SumParams
  /-- The running sum of assignment weights modulo `2 ^ params.precision`. -/
  acc : ℕ

/-- The weight modulo `2 ^ P` of an assignment of bits to the edges, given as a word: port `i`
reads bit `i` of the word, and `false` past its end. It is the product of the table entries at
the bits on the ports, reduced modulo `2 ^ P` after each factor. -/
def weightMod (P : ℕ) (d : ExplicitTensorNetwork ℕ) (word : List Bool) : ℕ :=
  d.vertices.foldl (fun acc v => acc * entry v.2 (v.1.map fun i => word.getD i false) % 2 ^ P)
    (1 % 2 ^ P)

/-- One step of direct summation, as a `BooleanFold` body: add the weight of the current word to
the accumulator modulo `2 ^ P`, retaining the precision `P` and the network. -/
def sumStep : BooleanFold.CallbackInput SumState → SumState
  | ⟨⟨_, word⟩, ⟨params, acc⟩⟩ =>
    ⟨params, (acc + weightMod params.precision params.network word) % 2 ^ params.precision⟩

/-- **Direct summation** on a contraction input `x`: stream over the `2 ^ m` assignments to the `m`
edges of `x.network`, accumulating their weights modulo `2 ^ x.precision`. The number `x.rows` of
row vertices is not used. -/
def directContraction (x : ContractionInput) : ℕ :=
  (BooleanFold.run sumStep x.network.numEdges ⟨⟨x.precision, x.network⟩, 0⟩).2.acc.acc

/-! ### Input encoding -/

/-- **The encoding of an explicit network**: its number of edges in unary, then its list of
vertices, each the pair of its list of ports and its table, as lists of binary numbers. -/
def encExplicitNetwork : ExplicitTensorNetwork ℕ ↪ List Bool :=
  encOfEquiv DescribedNetwork.equivProd
    (encProd encUnary (encList (encProd (encList encNat) (encList encNat))))

/-- **The encoding of a contraction input**: the precision in unary (`encUnary`), framed, then the
number of row vertices in binary (`encNat`), framed, and the explicit network
(`encExplicitNetwork`), unframed. -/
enc_structure encContractionInput : ContractionInput where
  precision : encUnary, rows : encNat, network : encExplicitNetwork

/-! ### Correctness -/

/-- **The weight of an assignment.** On the word of an assignment `x` to the edges, `weightMod` is
the product of the table entries at the bits on the ports, modulo `2 ^ P`. -/
theorem weightMod_ofFn (P : ℕ) (d : ExplicitTensorNetwork ℕ) (x : Fin d.numEdges → Bool) :
    weightMod P d (List.ofFn x) =
      (d.vertices.map fun v => entry v.2 (d.portBits x v.1)).prod % 2 ^ P := by
  rw [weightMod, Nat.foldl_mul_mod, Nat.one_mul]
  simp only [portBits, List.getD_ofFn_eq_dite]

private theorem foldl_sumStep (params : SumParams) (n : ℕ) (words : List (List Bool)) (a : ℕ) :
    words.foldl (fun acc word => sumStep ⟨⟨n, word⟩, acc⟩) ⟨params, a % 2 ^ params.precision⟩ =
      ⟨params, (a + (words.map (weightMod params.precision params.network)).sum) %
        2 ^ params.precision⟩ := by
  rw [← Nat.foldl_add_mod]
  exact List.foldl_hom (SumState.mk params) (fun _ _ => rfl)

private theorem sum_enumList (n : ℕ) (g : List Bool → ℕ) :
    ((enumList n).map g).sum = ∑ σ : BitString n, g (List.ofFn σ) := by
  have hall : (enum n).toFinset = Finset.univ := by ext; simp
  rw [enumList_eq_map_ofFn, List.map_map, ← List.sum_toFinset _ (nodup_enum n), hall]
  rfl

/-- **Direct summation computes the contraction modulo `2 ^ x.precision`**, on every input. -/
theorem directContraction_eq (x : ContractionInput) :
    directContraction x = x.network.contraction % 2 ^ x.precision := by
  have h :=
    foldl_sumStep ⟨x.precision, x.network⟩ x.network.numEdges (enumList x.network.numEdges) 0
  rw [Nat.zero_mod] at h
  change (BooleanFold.run sumStep x.network.numEdges ⟨⟨x.precision, x.network⟩, 0⟩).2.acc.acc = _
  rw [BooleanFold.run_accumulator, h, Nat.zero_add, sum_enumList, contraction]
  simp only [weightMod_ofFn]
  exact (Finset.sum_nat_mod _ _ _).symm

/-! ### One step in polynomial time -/

/-- The vertices of an explicit network over `ℕ`: a list of framed vertices, each the framed list
of its ports followed by its table, the entries of both framed binary numbers (`encNat`). -/
private abbrev encVertices : List (List ℕ × List ℕ) ↪ List Bool :=
  encList (encProd (encList encNat) (encList encNat))

/-- **The encoding of `SumParams`**: the precision in unary (`encUnary`), framed, followed by the
explicit network (`encExplicitNetwork`), unframed. -/
enc_structure encSumParams : SumParams where
  precision : encUnary, network : encExplicitNetwork

/-- The encoding of `(params, word)` for `weightMod`: the precision and network (`encSumParams`),
framed, followed by the current assignment bit word `word` unframed (`encBits`). -/
abbrev encWeightInput : SumParams × List Bool ↪ List Bool :=
  encProd encSumParams encBits

attribute [local fun_prop] ComputableInPolyTime.binary_mod'

/-- Deconstructing an explicit network into its number of edges and vertices is polynomial-time. -/
@[local fun_prop]
private theorem equivProd_polyTime :
    ComputableInPolyTime (DescribedNetwork.equivProd (T := List ℕ)) encExplicitNetwork
      (encProd encUnary encVertices) :=
  ComputableInPolyTime.of_eq fun _ => rfl

/-- The vertices of a network, read from its encoding. -/
@[local fun_prop]
private theorem vertices_polyTime :
    ComputableInPolyTime (fun d : ExplicitTensorNetwork ℕ => d.vertices) encExplicitNetwork
      encVertices := by
  change ComputableInPolyTime (fun d => (DescribedNetwork.equivProd d).2) _ _
  polytime

/-- The weight of the current word modulo `2 ^ P` is computable in polynomial time. -/
theorem weightMod_polyTime :
    ComputableInPolyTime (fun q : SumParams × List Bool =>
      weightMod q.1.precision q.1.network q.2) encWeightInput encNat := by
  unfold weightMod
  refine ComputableInPolyTime.foldlWithInput_of_bounded_growth
    (encA := encProd (encList encNat) (encList encNat)) (encL := encVertices)
    (by polytime) ⟨by polytime, ?_, inferInstance, inferInstance⟩
    (growth := fun q : SumParams × List Bool => q.1.precision)
    ⟨by growth_poly, fun _ _ _ _ =>
      (length_encNat_le_of_lt_two_pow (Nat.mod_lt _ (Nat.two_pow_pos _))).trans
        (Nat.le_add_left _ _)⟩
  have hentry : ComputableInPolyTime (fun p => entry p.2.2 (readPositions p.2.1 p.1.1.2))
      (encProd (encProd encWeightInput encNat) (encProd (encList encNat) (encList encNat)))
      encNat := by
    simp only [entry, lsbValue_eq_binaryValue_reverse]
    exact ComputableInPolyTime.listGetD_binary 0 (by polytime) (by polytime)
  dsimp only [readPositions] at hentry
  polytime

/-- **The encoding of the live state `SumState`** of direct summation: the retained parameters
(`encSumParams`), framed, followed by the accumulator in binary (`encNat`), unframed. -/
enc_structure encSumState : SumState where
  params : encSumParams, acc : encNat

/-- **One step of direct summation is computable in polynomial time**, in the encoding of the
`BooleanFold` callback input: the width and the current word, and the live state. -/
theorem sumStep_polyTime :
    ComputableInPolyTime sumStep (BooleanFold.encCallbackInput encSumState) encSumState := by
  open scoped BooleanFold in
  have hweight := weightMod_polyTime.comp
    (encIn := BooleanFold.encCallbackInput encSumState)
    (g := fun p : BooleanFold.CallbackInput SumState => (p.acc.params, p.word)) (by polytime)
  dsimp only [Function.comp_def] at hweight
  change ComputableInPolyTime
    (fun p : BooleanFold.CallbackInput SumState =>
      SumState.mk p.acc.params
        ((p.acc.acc + weightMod p.acc.params.precision p.acc.params.network p.word) %
          2 ^ p.acc.params.precision)) _ _
  polytime

/-! ### The streaming loop -/

/-- **The live state of every prefix** of the loop: the precision and the network are retained,
and the accumulator is the sum of the weights of the visited words modulo `2 ^ params.precision`,
so it stays below `2 ^ params.precision`. -/
theorem runPrefix_sumStep (params : SumParams) (j : ℕ) :
    (BooleanFold.runPrefix sumStep params.network.numEdges j ⟨params, 0⟩).2.acc =
      ⟨params,
        (((List.range j).map (lowBits params.network.numEdges)).map
          (weightMod params.precision params.network)).sum % 2 ^ params.precision⟩ := by
  have h := foldl_sumStep params params.network.numEdges
    ((List.range j).map (lowBits params.network.numEdges)) 0
  rw [Nat.zero_mod, Nat.zero_add] at h
  rw [BooleanFold.prefix_accumulator, ← h, List.foldl_map]

/-- The width of the loop: the number of edges, in unary. -/
theorem numEdges_polyTime :
    ComputableInPolyTime (fun x : ContractionInput => x.network.numEdges)
      encContractionInput encUnary := by
  change ComputableInPolyTime
    (fun x : ContractionInput => (DescribedNetwork.equivProd x.network).1) _ _
  polytime

/-- The initial live state: the precision, the network and a zero accumulator. -/
theorem initial_polyTime :
    ComputableInPolyTime (fun x : ContractionInput => (⟨⟨x.precision, x.network⟩, 0⟩ : SumState))
      encContractionInput encSumState := by
  fun_prop

/-- **A native certificate for direct summation**: one finite machine streams the `2 ^ m`
assignments with `BooleanFold`, running the polynomial-time step `sumStep` on each. Its explicit
bounds are `directContractionCertificate_bounds` and `exists_directContractionCertificate_le`. -/
noncomputable def directContractionCertificate :
    NativeCertificate directContraction encContractionInput encNat :=
  NativeCertificate.post
    (NativeCertificate.post
      (NativeCertificate.snd
        (BooleanFold.certificate (NativeCertificate.ofPolyTime numEdges_polyTime)
          (NativeCertificate.ofPolyTime initial_polyTime)
          (NativeCertificate.ofPolyTime sumStep_polyTime)))
      (BooleanFold.encStreamAcc_acc_inO encSumState))
    encSumState_acc_inO

/-! ### Explicit bounds -/

/-- The live state of every prefix is at most three times as long as the input: it retains the
precision and the network, and its accumulator is below `2 ^ x.precision`. -/
private theorem length_runPrefix_sumStep_le (x : ContractionInput) (j : ℕ) :
    (encSumState (BooleanFold.runPrefix sumStep x.network.numEdges j
      ⟨⟨x.precision, x.network⟩, 0⟩).2.acc).length ≤
      3 * (encContractionInput x).length := by
  obtain ⟨P, r, d⟩ := x
  rw [runPrefix_sumStep ⟨P, d⟩ j]
  have h := length_encNat_le_of_lt_two_pow
    (Nat.mod_lt (((List.range j).map (lowBits d.numEdges)).map (weightMod P d)).sum
      (Nat.two_pow_pos P))
  enc_len [encContractionInput_apply, encContractionInputFields, encSumState_apply,
    encSumStateFields, encSumParams_apply, encSumParamsFields]

/-- **The bounds of direct summation**, on every input `x : ContractionInput`: polynomial workspace
in the input length, and time `2 ^ m + 1` times a polynomial in the input length, where `m` is the
number of edges of `x.network`. -/
theorem directContractionCertificate_bounds :
    PolyBounded (fun x => (encContractionInput x).length) directContractionCertificate.space ∧
      ∃ T : ContractionInput → ℕ,
        PolyBounded (fun x => (encContractionInput x).length) T ∧
        ∀ x, directContractionCertificate.time x ≤ (2 ^ x.network.numEdges + 1) * T x :=
  BooleanFold.certificate_bounds (NativeCertificate.ofPolyTime_isPolynomial numEdges_polyTime)
    (NativeCertificate.ofPolyTime_isPolynomial initial_polyTime)
    (NativeCertificate.ofPolyTime_isPolynomial sumStep_polyTime)
    ((PolyBounded.const 3).mul .self) fun x j _ => length_runPrefix_sumStep_le x j

/-- One constant for bounds of the form `(2 ^ m + 1)` times a polynomial in time and a polynomial in
space. -/
private theorem exists_le_of_bounds {enc : ContractionInput ↪ List Bool}
    {time space T : ContractionInput → ℕ}
    (hspace : PolyBounded (fun x => (enc x).length) space)
    (hT : PolyBounded (fun x => (enc x).length) T)
    (htime : ∀ x, time x ≤ (2 ^ x.network.numEdges + 1) * T x) :
    ∃ K : ℕ, ∀ x, time x ≤ K * ((enc x).length + 1) ^ K * 2 ^ x.network.numEdges ∧
      space x ≤ K * ((enc x).length + 1) ^ K := by
  obtain ⟨ct, dt, hct⟩ := hT.exists_le
  obtain ⟨cs, ds, hcs⟩ := hspace.exists_le
  refine ⟨2 * ct + cs + dt + ds, fun x => ⟨?_, ?_⟩⟩
  · have h1 : 2 ^ x.network.numEdges + 1 ≤ 2 * 2 ^ x.network.numEdges := by
      have := Nat.one_le_two_pow (n := x.network.numEdges)
      omega
    have h2 : ((enc x).length + 1) ^ dt ≤ ((enc x).length + 1) ^ (2 * ct + cs + dt + ds) :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)
    calc time x
        ≤ (2 * 2 ^ x.network.numEdges) * (ct * ((enc x).length + 1) ^ dt) :=
          (htime x).trans (Nat.mul_le_mul h1 (hct x))
      _ = 2 * ct * ((enc x).length + 1) ^ dt * 2 ^ x.network.numEdges := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) h2)
  · exact (hcs x).trans (Nat.mul_le_mul (by omega)
      (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)))

/-- **The bounds of direct summation in one constant**: there is `K` such that on every input
`x : ContractionInput` the time is at most `K (n + 1) ^ K 2 ^ m` and the workspace at most
`K (n + 1) ^ K`, where `n` is the input length and `m` the number of edges of `x.network`. Since
`2 ^ m ≤ 2 ^ (K m)`, this gives the unconditional `K (n + 1) ^ K 2 ^ (K m)` form of the
contraction contract. -/
theorem exists_directContractionCertificate_le :
    ∃ K : ℕ, ∀ x : ContractionInput,
      directContractionCertificate.time x ≤
          K * ((encContractionInput x).length + 1) ^ K * 2 ^ x.network.numEdges ∧
        directContractionCertificate.space x ≤ K * ((encContractionInput x).length + 1) ^ K :=
  let ⟨hspace, _, hT, htime⟩ := directContractionCertificate_bounds
  exists_le_of_bounds hspace hT htime

/-- **Direct summation is computable within time `(n + 1) ^ K 2 ^ m` and space `(n + 1) ^ K`**,
up to constants, on every input `x : ContractionInput`, where `n` is the input length and `m` the
number of edges of `x.network`. The output is the contraction of `x.network` modulo
`2 ^ x.precision`, in binary. -/
theorem exists_computableInO_contraction_mod :
    ∃ K : ℕ, ComputableInOWithOutput
      (fun x : ContractionInput => x.network.contraction % 2 ^ x.precision)
      encContractionInput encNat
      (fun x => ((encContractionInput x).length + 1) ^ K * 2 ^ x.network.numEdges)
      (fun x => ((encContractionInput x).length + 1) ^ K) := by
  obtain ⟨K, hK⟩ := exists_directContractionCertificate_le
  refine ⟨K, (directContractionCertificate.computes.mono K (fun x => ?_) (fun x => ?_)).of_enc_eq
    fun x => ?_⟩
  · refine (hK x).1.trans ?_
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left K (Nat.le_succ _)
  · exact (hK x).2.trans (Nat.mul_le_mul_left K (Nat.le_succ _))
  · rw [directContraction_eq]

/-! ### The precision in binary

A precision given in binary can be exponentially larger than the input. It can be capped: the
contraction is below `2 ^ |d|`, for `|d|` the encoded length of the network, so reducing modulo
`2 ^ min |d| P` gives the same residue. The capped precision is unary and at most `|d|`, so direct
summation keeps its bounds. -/

/-- **The encoding of a contraction input with binary precision**: the precision in binary
(`encNat`), framed, then the number of row vertices in binary (`encNat`), framed, and the explicit
network (`encExplicitNetwork`), unframed. -/
enc_structure encBinaryInput : ContractionInput where
  precision : encNat, rows : encNat, network : encExplicitNetwork

private theorem sum_lt_two_pow_length (t : List ℕ) : t.sum < 2 ^ (encList encNat t).length := by
  induction t with
  | nil => simp
  | cons e t ih =>
    have he : e < 2 ^ (encNat e).length := by
      simpa only [encNat_apply, Nat.size_eq_bits_len] using Nat.lt_size_self e
    have hlen : (encNat e).length + (encList encNat t).length + 1 ≤
        (encList encNat (e :: t)).length := by enc_len
    rw [List.sum_cons]
    nat_log

private theorem entry_le_sum (t : List ℕ) (bs : List Bool) : entry t bs ≤ t.sum := by
  unfold entry
  rcases lt_or_ge (lsbValue bs) t.length with h | h
  · rw [List.getD_eq_getElem _ _ h]
    exact List.le_sum_of_mem (List.getElem_mem h)
  · rw [List.getD_eq_default _ _ h]
    exact Nat.zero_le _

private theorem prod_le_two_pow_length (vs : List (List ℕ × List ℕ)) (f : List ℕ × List ℕ → ℕ)
    (hf : ∀ v ∈ vs, f v ≤ v.2.sum) :
    (vs.map f).prod ≤ 2 ^ (encVertices vs).length := by
  induction vs with
  | nil => simp
  | cons v vs ih =>
    have hv : f v ≤ 2 ^ (encList encNat v.2).length :=
      (hf v List.mem_cons_self).trans (sum_lt_two_pow_length v.2).le
    have hlen : (encList encNat v.2).length + (encVertices vs).length ≤
        (encVertices (v :: vs)).length := by enc_len [encVertices]
    have hih := ih fun w hw => hf w (List.mem_cons_of_mem _ hw)
    rw [List.map_cons, List.prod_cons]
    nat_log

/-- **The contraction is below `2 ^ |d|`**, for `|d|` the encoded length of the network: each
table entry is at most the sum of its table, and there are `2 ^ m` assignments. -/
theorem contraction_lt_two_pow_length (d : ExplicitTensorNetwork ℕ) :
    d.contraction < 2 ^ (encExplicitNetwork d).length := by
  calc d.contraction
      ≤ ∑ _x : Fin d.numEdges → Bool, 2 ^ (encVertices d.vertices).length :=
        Finset.sum_le_sum fun x _ => prod_le_two_pow_length _ _ fun v _ => entry_le_sum _ _
    _ = 2 ^ (d.numEdges + (encVertices d.vertices).length) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_fin, smul_eq_mul, pow_add]
    _ < 2 ^ (encExplicitNetwork d).length :=
        Nat.pow_lt_pow_right one_lt_two
          (by enc_len [encExplicitNetwork, encOfEquiv_apply, DescribedNetwork.equivProd,
            Equiv.coe_fn_mk, encVertices])

/-- Capping the precision at the encoded length of the network does not change the residue. -/
theorem contraction_mod_two_pow_min (P : ℕ) (d : ExplicitTensorNetwork ℕ) :
    d.contraction % 2 ^ min (encExplicitNetwork d).length P = d.contraction % 2 ^ P := by
  rcases le_total (encExplicitNetwork d).length P with h | h
  · have := contraction_lt_two_pow_length d
    rw [min_eq_left h, Nat.mod_eq_of_lt this, Nat.mod_eq_of_lt (by nat_log)]
  · rw [min_eq_right h]

/-- Cap the precision at the encoded length of the network. -/
def capPrecision (x : ContractionInput) : ContractionInput :=
  ⟨min (encExplicitNetwork x.network).length x.precision, x.rows, x.network⟩

/-- **Capping is computable in polynomial time**, from the precision in binary to the capped
precision in unary. -/
theorem capPrecision_polyTime :
    ComputableInPolyTime capPrecision encBinaryInput encContractionInput := by
  polytime [capPrecision]

/-- **Direct summation with the precision in binary**: cap the precision, then sum directly. The
input `x : ContractionInput` is encoded as `precision` in binary, then `rows` in binary and
`network`, and the output is `x.network.contraction % 2 ^ x.precision` in binary. -/
noncomputable def directContractionBinaryCertificate :
    NativeCertificate (fun x : ContractionInput => x.network.contraction % 2 ^ x.precision)
      encBinaryInput encNat :=
  (directContractionCertificate.comp (NativeCertificate.ofPolyTime capPrecision_polyTime)).congr
    fun x => (directContraction_eq (capPrecision x)).trans
      (contraction_mod_two_pow_min x.precision x.network)

/-- **The bounds of direct summation with the precision in binary**, on every input
`x : ContractionInput`: polynomial workspace in the input length, and time `2 ^ m + 1` times a
polynomial in the input length, where `m` is the number of edges of `x.network`. -/
theorem directContractionBinaryCertificate_bounds :
    PolyBounded (fun x => (encBinaryInput x).length) directContractionBinaryCertificate.space ∧
      ∃ T : ContractionInput → ℕ,
        PolyBounded (fun x => (encBinaryInput x).length) T ∧
        ∀ x, directContractionBinaryCertificate.time x ≤
          (2 ^ x.network.numEdges + 1) * T x := by
  obtain ⟨hspace, T, hT, htime⟩ := directContractionCertificate_bounds
  have hcap := NativeCertificate.ofPolyTime_isPolynomial capPrecision_polyTime
  have hlen : PolyBounded (fun x => (encBinaryInput x).length)
      fun x => (encContractionInput (capPrecision x)).length := by growth_poly
  refine ⟨hcap.2.add (hspace.comp hlen), fun x =>
    (NativeCertificate.ofPolyTime capPrecision_polyTime).time x + T (capPrecision x),
    hcap.1.add (hT.comp hlen), fun x => ?_⟩
  have h := htime (capPrecision x)
  change (NativeCertificate.ofPolyTime capPrecision_polyTime).time x +
    directContractionCertificate.time (capPrecision x) ≤ _
  rw [Nat.mul_add]
  exact Nat.add_le_add (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)) h

/-- **The bounds of direct summation with the precision in binary, in one constant**: there is `K`
such that on every input the time is at most `K (n + 1) ^ K 2 ^ m` and the workspace at most
`K (n + 1) ^ K`, where `n` is the input length and `m` the number of edges. -/
theorem exists_directContractionBinaryCertificate_le :
    ∃ K : ℕ, ∀ x : ContractionInput,
      directContractionBinaryCertificate.time x ≤
          K * ((encBinaryInput x).length + 1) ^ K * 2 ^ x.network.numEdges ∧
        directContractionBinaryCertificate.space x ≤ K * ((encBinaryInput x).length + 1) ^ K :=
  let ⟨hspace, _, hT, htime⟩ := directContractionBinaryCertificate_bounds
  exists_le_of_bounds hspace hT htime

end Cslib.Circuits.Frontier.ExplicitTensorNetwork
