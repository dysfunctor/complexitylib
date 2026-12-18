# Finding circuit and logspace results from OpenAI and Anthropic

The native results in this guide are indexed at [6775a2d4cc](https://github.com/cslib-community/cslib-frontier/tree/6775a2d4cc4197bc29e38a25d7f911afab61ca41).
Use the linked declarations for the precise hypotheses and the linked issues for work in progress.
The [results registry](README.md) records individual source checks.

| Question | What can I use in Frontier? | Where is the remaining work? |
| --- | --- | --- |
| Does square matrix multiplication have exponent 9/4? | [Exact equality over every field in the optional comparison](../comparisons/MatrixExponent/Square.lean) and [native upper bound](../CslibFrontier/Computability/Circuit/Arithmetic/MatrixMultiplication/NineQuarters.lean) | [#9127](https://github.com/cslib-community/cslib-frontier/issues/9127) tracks the native lower bound. |
| What does a spectral metric certify? | [Complete CAT(0) realization](../CslibFrontier/Computability/Circuit/Arithmetic/Separation/Curvature/Curvature.lean), [a circuit criterion](../CslibFrontier/Computability/Circuit/Arithmetic/MatrixMultiplication/CAT0.lean) and [sharp ratio 9/8 in the comparison](../comparisons/MatrixExponent/Check.lean) | [#8623](https://github.com/cslib-community/cslib-frontier/issues/8623#issuecomment-7662969302) tracks further geometry. |
| Is VP strictly contained in VNP? | [Exact separation over every field](../CslibFrontier/Computability/Circuit/Arithmetic/Separation/AllFields.lean) and [the external statement](../CslibFrontierTests/ArithmeticVpVnpEquivalence.lean) | [#16814](https://github.com/cslib-community/cslib-frontier/pull/16814) covers Laurent-series approximation. |
| Does randomized logspace equal deterministic logspace? | [L ⊆ RL](../CslibFrontier/Computability/Complexity/Classes/LogSpace/Randomized.lean) and [RL ⊆ BPL](../CslibFrontier/Computability/Complexity/Classes/LogSpace/Randomized/Amplification.lean) | [#9624](https://github.com/cslib-community/cslib-frontier/issues/9624) tracks BPL ⊆ L for the native classes. |

## Matrix multiplication

The [optional comparison](../comparisons/MatrixExponent/README.md) uses OpenAI's pinned
compression and tagged-permutation proofs to supply both inputs to Frontier's network argument.
[Square.lean](../comparisons/MatrixExponent/Square.lean) gives equality over fields and the
finite rank and nonscalar gate bounds below over every nonzero commutative ring.
[Distinctness.lean](../comparisons/MatrixExponent/Distinctness.lean) uses the same tagged
hardness to prove a superlinear lower bound for unrestricted binary Boolean circuits.
The native development below uses only the default dependencies.

OpenAI's [Lean proof](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/LinearAlgebra/SpectralBooks/ExactExponent.lean) contains
`square_exponent`, `dual_exponent` and `rectangular_exponent`. Its
[scope statement](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/107.md) specifies formal polynomial identities over every field.
The [source model](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/MatrixExponent.lean) charges additions, subtractions
and multiplications. Frontier's [`ComputesMatMul` and `AdmissibleExponent`](../CslibFrontier/Computability/Circuit/Arithmetic/MatrixMultiplication/Exponent.lean)
also use formal identities, with gates for constants, addition and multiplication. When comparing
finite bounds, keep these gate counts separate from both tensor rank and nonscalar multiplication
count. The latter ignores multiplication by a formal constant.

For square matrices [`omega_le_nine_quarters`](../CslibFrontier/Computability/Circuit/Arithmetic/MatrixMultiplication/NineQuarters.lean) gives the upper bound.
The lower bound has several useful formulations.

* **Finite rank.** [`div_le_omega_iff_rank_pow`](../CslibFrontier/Computability/Circuit/Arithmetic/MatrixMultiplication/StrassenRank.lean) at 9 and 4 asks for
  `n ^ 9 ≤ r ^ 4` for every `n ≥ 2` and every rank-`r` decomposition of the matrix product tensor.
* **Circuits.** In the same file, `le_omega_iff_forall_nonscalarMulCost` asks for
  `n ^ (9/4) ≤ 2 * C.nonscalarMulCost` for every positive size and every circuit
  computing the matrix product as formal polynomials.
* **Geometry.** [`nonscalarMulCost_bound_iff_exists_cat0_triangle`](../CslibFrontier/Computability/Circuit/Arithmetic/MatrixMultiplication/CAT0.lean) asks for
  three sites of perimeter at least 9/4 and shared-bit price one in a complete CAT(0) spectral
  space. The witness includes the compatible spectral system. Drawing a metric triangle alone
  does not supply this witness.

For the network proof, [`exists_prime_field_of_omega_lt`](../CslibFrontier/Computability/Circuit/Arithmetic/MatrixMultiplication/Characteristic.lean) transfers a
strict saving to a prime field. [`nine_quarters_le_omega_of_network_bounds`](../CslibFrontier/Computability/Circuit/Arithmetic/MatrixMultiplication/Compression.lean)
then needs both of the following inputs over that field.

1. A strict saving must imply [`HasTensorPowerCompression`](../CslibFrontier/Computability/Circuit/Frontier/TensorNetwork/Compression.lean).
2. Batches of `t` element-distinctness tests need a joint volume lower bound uniform over
   `1 ≤ t ≤ 2 ^ w` at all sufficiently large widths. A single-copy bound does not suffice.
   [`exists_batchVolume_lower_of_taggedPermutation_lower`](../CslibFrontier/Computability/Circuit/Boolean/ElementDistinctness/ManyListTransfer.lean) reduces
   this obligation to [`TaggedPermutationHard`](../CslibFrontier/Computability/Circuit/Boolean/ElementDistinctness/TaggedVolume.lean). A proof by contradiction
   can use [`frequently_dictionaryProduct_of_not_taggedPermutationHard`](../CslibFrontier/Computability/Circuit/Boolean/ElementDistinctness/DictionaryLookup.lean).
   Compare the [source descent](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/LinearAlgebra/MatrixExponent/BatchDescent/Hard.lean) and
   [resistance bound](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/LinearAlgebra/MatrixExponent/Diagonal/Bounds.lean).

## Tensor restriction and spectral metrics

| If the proof needs… | Start here |
| --- | --- |
| a particular computing program | [`LocalMap.Computes.comp`, `eval_parallel`, `eval_push`](../CslibFrontier/Foundations/LinearAlgebra/Tensor/Party/LocalMap.lean) |
| a sum of programs on two suppliers | [`LocalMap.eval_copair`, `le_directSum_iff`](../CslibFrontier/Foundations/LinearAlgebra/Tensor/Party/DirectSum.lean) |
| inequalities with no chosen program | [restriction and `CoveredBy`](../CslibFrontier/Foundations/LinearAlgebra/Tensor/Party/Basic.lean), [the ordered semiring on classes](../CslibFrontier/Foundations/LinearAlgebra/Tensor/Party/Semiring.lean) |
| an exact test on two parties | [`le_iff_rank_toMatrix_le`, `coveredBy_iff_rank_le_sum`](../CslibFrontier/Foundations/LinearAlgebra/Tensor/Party/MatrixRank.lean) |
| the normalization needed for additivity | [`SpectralPoint.isAdditive_iff_map_unit`](../CslibFrontier/Foundations/LinearAlgebra/Tensor/Party/AdditiveSpectrum.lean) |
| conversion between prices and asymptotic restriction | [`pow_le_iff_forall_priceBits_le`](../CslibFrontier/Computability/Circuit/Arithmetic/Separation/Curvature/Curvature.lean) |

A wire measures the cost of copying one bit to two sites. A diagonal can involve more sites.
[`isGreatest_cat0_perimeter`](../CslibFrontier/Computability/Circuit/Arithmetic/MatrixMultiplication/CAT0.lean) maximizes perimeter **subject to** unit diagonal
price. The separate [`rate_zeroLift_le_of_axioms`](../CslibFrontier/Foundations/LinearAlgebra/Tensor/Party/Price/SpectralDiagonal.lean) takes
[monotonicity, submodularity for intersecting sets and a Euclidean patch law](../CslibFrontier/Foundations/Geometry/DiagonalRate.lean)
on the lifted space. These are extra proof obligations when applying the unit-star estimate.
For the geometry of the diagonal on a Euclidean flat, see
[OpenAI's Euclidean paper](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/paper.pdf).

## Arithmetic separation

Compare Anthropic's [statements](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp/Statement.lean), [solutions](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp/Solution.lean) and
[paper](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp/paper.pdf) with [the circuit translation](../CslibFrontierTests/ArithmeticVpVnpEquivalence.lean).
The node budget counts input nodes as well as constants and arithmetic gates.
The lower bounds hold beyond one threshold for each characteristic, uniformly over fields
of that characteristic. Hamiltonian cycle works even in characteristic two. The permanent
conclusion excludes characteristic two.

| Paper | Statement to look for |
| --- | --- |
| L.1 | Exact real permanent lower bound, the [real challenge](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp/Challenge.lean) |
| 1.1 / M.3 | [`size_gt_of_charP`](../CslibFrontier/Computability/Circuit/Arithmetic/Separation/AllFields.lean) |
| 1.2 / M.4 | [`VP_ssubset_VNP`](../CslibFrontier/Computability/Circuit/Arithmetic/Separation/AllFields.lean) |
| 1.4 / N.5 | [Border lower bound and noncontainment](https://github.com/cslib-community/cslib-frontier/pull/16814) |

The [border model](../CslibFrontier/Computability/Circuit/Arithmetic/Border.lean) uses Laurent-series constants. Each output coefficient
must have no negative powers and the prescribed constant term. The separation `VNP ⊈ VPBar`
does not assert that `VPBar ⊆ VNP`.

## Logspace

The [OpenAI proof](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/Logspace/Equality.lean) concludes
`exact_logarithmic_space_derandomization`. Frontier's [classes](../CslibFrontier/Computability/Complexity/Classes/LogSpace/Randomized.lean) take an
encoding and require termination on every branch. A proof of BPL ⊆ L would yield BPL = L by
`L_subset_BPL`. Then [`RL_eq_L_of_BPL_eq_L`](../CslibFrontier/Computability/Complexity/Classes/LogSpace/Randomized/CoRL.lean)
gives RL = L. An estimator must be implemented on the native machine
with its space bound. The [programs with calls work](https://github.com/cslib-community/cslib-frontier/pull/17408)
targets reuse of that implementation across compositions.
