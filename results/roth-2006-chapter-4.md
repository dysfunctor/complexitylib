# Roth (2006), Chapter 4 coverage audit

Ron M. Roth, *Introduction to Coding Theory*, Cambridge University Press, 2006,
Chapter 4, *Bounds on the parameters of codes*, printed pp. 93–146.
[Publisher chapter](https://doi.org/10.1017/CBO9780511808968.005).
The publisher PDF consulted for this audit has SHA-256
`b1378920bee6a898fe1aeb57e07e885a6eae7bf75ddb798f6376a78328f3ceb4`.

The 18 numbered results in the main text and four numbered results in its notes have
Lean routes. The seven worked examples and 33 end-of-chapter problems are listed separately.
The problem table records remaining exercise formalizations alongside reusable Lean results.
It is a Chapter 4 inventory for the scope identified in
[#5194](https://github.com/cslib-community/cslib-frontier/issues/5194).

The chapter copy includes the revised comparison on p. 110. The author's
[second-printing changes](https://ronny.cswp.cs.technion.ac.il/wp-content/uploads/sites/54/2016/05/changes2007.pdf)
and [later errata](https://ronny.cswp.cs.technion.ac.il/wp-content/uploads/sites/54/2025/03/errata.pdf)
affect several exercises, including 4.10, 4.12, 4.21 and 4.22. The number 4.22 in this
errata note denotes the exercise, which is distinct from the theorem in the notes.

## Conventions

F is a finite field of q elements (an alphabet of size q for 4.1 and 4.3). `V_q(n, t)` is the
volume of a Hamming ball. Entropy and divergence are in nats: Roth's `H_q(x)` is
`Real.qaryEntropy q x / log q`, so `q ^ (n H_q)` is `exp (n · qaryEntropy)`, and Roth's
`q ^ (-n D_q(θ‖p))` is `exp (-n · Cslib.Probability.binaryKL θ p)`. Names are in `Cslib.Code`
unless qualified. “Covered” means the comparison snapshot has a Lean route for the stated result. “Partial” identifies the part of a source obligation that remains open.

## Coverage matrix

| Item · page | Claim | Status | Lean route and scope |
|---|---|---|---|
| 4.1 · 94 | Singleton bound, M ≤ q^(n−d+1) | Covered | `card_le_pow_of_le_minDist`; linear form `finrank_add_le_card_add_one`. |
| 4.2 · 95 | RS codes are MDS | Covered | `finrank_and_isMDSCode_reedSolomonSubmodule` with `isMDSCode_orthogonal_iff`. Roth's RS code is the kernel of the parity-check matrix, the dual of the evaluation code. |
| 4.3 · 95 | Sphere-packing bound | Covered | `card_mul_sum_choose_le_of_two_mul_lt_minDist`. |
| 4.4 · 97 | Linear [n, k, ≥ d] code exists if V_q(n−1, d−2) < q^(n−k) | Covered (#22326) | `exists_linearCode_of_sum_choose_lt` (GilbertVarshamovParityCheck) chooses parity columns one at a time, then takes a k-dimensional subspace of the kernel. The binary [7, 4, 3] Hamming parameters are a test case. |
| 4.5 · 98 | Fraction of bad codes | Covered (#22326) | `card_filter_linearCodes_minDist_lt_le` (Foundations RandomLinear) counts codes in `linearCodes F n k`, cleared of denominators. A private matrix count double counts pairs of a matrix and a bad message, using the q−1 nonzero multiples of each message. Averaging transfers it to codes, since each code has equally many generator matrices. |
| 4.6 · 100 | MacWilliams identity | Covered | `macwilliams_homWeightEnum`; (4.8) `macwilliams_weightCount_krawtchouk`; (4.11) `pless_binomial_moment`. |
| 4.7 · 105 | V_q(n, t) ≤ q^(n H_q(t/n)) for t/n ≤ 1−1/q | Covered | `sum_choose_mul_pow_le_exp_mul_qaryEntropy`, `card_filter_hammingDist_le_le_exp_mul_qaryEntropy`. |
| 4.8 · 106 | Shell lower bound, q^(n H_q(t/n))/(n+1) | Covered | `exp_mul_qaryEntropy_le_succ_mul_choose_mul_pow` (shell); ball form `exp_mul_qaryEntropy_le_succ_mul_sum_choose_mul_pow` (#22343), used by 4.9's Elias route and 4.14. |
| 4.9 · 107 | Asymptotic sphere-packing bound, R ≤ 1 − H_q(δ/2) + o(1) | Covered (#22328) | `eventually_rate_le_one_sub_qaryEntropy_half` (EliasBassalygo) for families with relative distance ≥ δ. Here it is derived from the Elias bound via J_q(δ) ≥ δ/2. Roth's route is 4.3 with 4.8. |
| 4.10 · 107 | Asymptotic Gilbert–Varshamov bound | Covered | `exists_linearCode_of_le_entropyRate` (see the companion Chapter 12 result in the registry). |
| 4.11 · 107 | Johnson bound | Covered | `card_filter_hammingDist_le_mul_le_of_mul_le` (Johnson). |
| 4.12 · 108 | Elias bound | Covered | `eventually_rate_le_one_sub_qaryEntropy_johnsonRadius`. |
| 4.13 · 112 | Noise-weight tails, q^(−n D_q(θ‖p)) | Covered | [#22343](https://github.com/cslib-community/cslib-frontier/pull/22343). `qaryNoise_hammingNorm_le_le_exp` (i), `qaryNoise_le_hammingNorm_le_exp` (ii) in SymmetricChannel. The noise weight is binomial (`qaryNoise_toOuterMeasure_hammingNorm`). The tilted binomial tails are in `CslibFrontier.Probability.BinaryKL`. |
| 4.14 · 113 | Converse coding theorem | Covered | [#22343](https://github.com/cslib-community/cslib-frontier/pull/22343). `eventually_one_sub_exp_le_memorylessError_qarySymmetric` (SymmetricChannelConverse); finite form `exists_one_sub_le_memorylessError_qarySymmetric`. Encoders may repeat codewords and decoders return a message, which is at least as general as Roth's model. Roth's p > 0 follows from 1 − H_q(p) < R ≤ 1, so it is dropped. |
| 4.15 · 115 | Average over codes, error vector fixed | Covered | [#22425](https://github.com/cslib-community/cslib-frontier/pull/22425). Taking μ = `PMF.pure e` in 4.16 (private example in Probability RandomLinear). |
| 4.16 · 116 | Average over codes, error on a ball | Covered | [#22425](https://github.com/cslib-community/cslib-frontier/pull/22425). `sum_linearCodes_toOuterMeasure_div_le`. Unconditional form: multiply Roth's conditional bound by μ(wt ≤ t). The error event (some nonzero codeword u has wt(e−u) ≤ wt e) bounds every nearest-codeword decoder under any tie-breaking. Codes are `linearCodes F n k`. `LinearCodeEnsemble` proves that every code has equally many generator matrices (Roth's Problem 2.2). |
| 4.17 · 117 | Coding theorem, averaged over linear codes | Covered | [#22425](https://github.com/cslib-community/cslib-frontier/pull/22425). `sum_linearCodes_qaryNoise_div_lt` for k ≤ r·n. The bound is q^(−n E_q(p, r)), sharper than Roth's 2·q^(−n E_q): both error parts are compared with one tilted distribution. `memorylessError_qarySymmetric_le` bounds the decoding error of any injective encoder into the code by the averaged event. |
| 4.18 · 118 | Fraction of good codes | Covered | [#22425](https://github.com/cslib-community/cslib-frontier/pull/22425). `card_filter_linearCodes_qaryNoise_lt` for every ρ > 0, with threshold q^(−n E_q)/ρ. |
| 4.19 · 138 | Delsarte LP bound | Covered | `card_code_le_delsarte_rat`. |
| 4.20 · 139 | Chernoff bound for i.i.d. sums | Covered | [#22395](https://github.com/cslib-community/cslib-frontier/pull/22395). `Cslib.Probability.measureReal_sum_le_le_rpow_mul_integral` for a finite family indexed by `s` with a common law, for each z ∈ (0, 1] with z^X integrable. The infimum form follows. |
| 4.21 · 141 | Gallager random coding bound | Covered | [#22350](https://github.com/cslib-community/cslib-frontier/pull/22350). `sum_prod_toOuterMeasure_le_gallager` (RandomCoding) for any finite channel, input distribution, maximum-likelihood decoder family and ρ ∈ [0, 1]. Roth's X = Fⁿ, Y = Φⁿ is a special case. The encoder law is `PMF.pi`. The ρ-union bound, (4.26) with (4.27), is `sum_prod_toOuterMeasure_le_sum_sum_rpow`. |
| 4.22 · 144 | Coding theorem below capacity | Covered | `exists_injective_memorylessError_lt_four_mul_exp_gallagerRateExponent` gives the optimized strict bound with the rate-prescribed ceiling size, and `gallagerRateExponent_pos_of_lt_capacity` gives positivity. Units are nats. The fixed-parameter bound from [#22440](https://github.com/cslib-community/cslib-frontier/pull/22440) supplies expurgation. |

## Examples

| Item · page | Status | Lean route |
|---|---|---|
| 4.1 · 96 | Covered | Binary odd repetition codes are perfect: `exists_binaryRepetition_perfect` (TietavainenPerfectCodesAndGolay). |
| 4.2 · 96 | Covered | Hamming codes are perfect: `exists_hamming_perfect`. |
| 4.3 · 96–97 | Covered | `add_two_mul_le_of_binary_distance_five` gives the packing upper bound for binary codes of at least 2ᵏ words at length 2ᵐ−1. `exists_binary_linear_code_distance_five` proves existence with redundancy at most 2m using a BCH construction for m>0 and the zero code at m=0. |
| 4.4 · 99 | Covered | `homWeightEnum_simplexCode` gives the homogeneous enumerator. Substituting X = 1 gives Roth’s univariate form. |
| 4.5 · 101 | Covered | `homWeightEnum_hammingCode` gives the homogeneous MacWilliams transform with the nonzero cardinality denominator cleared. `orthogonal_simplexCode` identifies the normalized-projective parity-check kernel. |
| 4.6 · 104 | Covered | `weightCount_of_isMDSCode`. |
| 4.7 · 145–146 | Separate | The symmetric-channel formulas and the scope of the partial formalization are in [#22760](https://github.com/cslib-community/cslib-frontier/pull/22760). Theorem 4.22 gives the general rate-optimized coding bound. |

## Problems

The table records one disposition per problem. Partial means a matching Lean route exists for
some of the obligation. Open means this pass found no matching endpoint. Calculation and
Not reusable identify worked instances and direct consequences omitted as standalone targets.

| Problem · printed page | Obligation | Disposition | Lean route or remaining work |
|---|---|---|---|
| 4.1 · 119 | Generator column criterion and dual MDS equivalence. | Partial | The duality endpoint is `isMDSCode_orthogonal_iff`. Check the generator criterion through the restriction to an information set. |
| 4.2 · 119 | Systematic MDS criterion through square minors. | Open | Derive from the generator-column criterion by expanding along identity columns. |
| 4.3 · 119 | Residual code rank, fibers, and distance. | Partial | The Griesmer residual-code proof covers the distance and dimension reduction. The explicit fibers of size q need a separate correspondence. |
| 4.4 · 120 | Griesmer recurrence and bound, code lengths, and equality examples. | Partial | The library proves the Griesmer bound and simplex parameters. The complete table of minima and the other sharp instances are separate. |
| 4.5 · 120 | Cardinality of a Hamming ball centered at an arbitrary word. | Covered | Use the exact ball count underlying the sphere-packing theorem 4.3. |
| 4.6 · 120 | Odd minimum distance of perfect codes. | Covered | `minDist_of_isPerfectCode` gives the lower bound and `exists_codeWordDist_eq_of_isPerfectCode` exhibits equality for codes with at least two words. |
| 4.7 · 120 | Order divisibility for perfect linear codes of prime length. | Open | Combine exact sphere packing with divisibility of the intermediate binomial coefficients. The binary and ternary instances are calculations. |
| 4.8 · 121 | Hamming weight recurrence and weight-three count. | Open | Count the radius-one decoding fibers at a fixed weight. Example 4.5 gives a second route to the count. |
| 4.9 · 121 | Minimum-weight count for a perfect code containing zero. | Open | Double-count words at weight t+1 covered by minimum-weight codewords. |
| 4.10 · 121 | Constant-weight codes attaining distance equal to weight. | Open | Check the corrected statement before building a constant-weight construction. |
| 4.11 · 122 | Partition the complement of the parity code by radius-one neighborhoods of a Reed–Muller dual. | Open | Reuse the check-matrix distance bound and count the affine columns and radius-one fibers. |
| 4.12 · 122 | Sphere-packing restrictions and Singleton-type bounds for bursts. | Open | Use the corrected positive-dimension statement and distinguish detection from correction. The Chapter 8 burst-detection result does not establish the packing bounds. |
| 4.13 · 123 | Covering radius, syndrome leaders and the sphere-covering bound. | Open | A common covering-radius API would connect the eight parts and Chapter 5 Problem 5.5. |
| 4.14 · 123 | Finite ternary covering example for a betting form. | Calculation | Use the covering-radius and sphere-covering results from Problem 4.13. |
| 4.15 · 123 | Bad-code fraction for systematic parity-check matrices. | Open | Theorem 4.5 counts the full linear-code ensemble. The prescribed systematic ensemble needs its own counting argument. |
| 4.16 · 124 | Alternative binomial formula for the Krawtchouk polynomial. | Open | Reuse the generating-function proof and compare coefficients after a change of variables. |
| 4.17 · 124 | MacWilliams binomial moments for a code and its dual. | Open | Classify the exact endpoints against `pless_binomial_moment` and the weight-count transform. The alternate form should be derived from the same API. |
| 4.18 · 125 | Uniqueness and inversion of the MDS weight equations. | Partial | The library has `weightCount_of_isMDSCode`. Abstract uniqueness of the triangular equations is a separate clause. |
| 4.19 · 125 | When maximum likelihood agrees with nearest or farthest Hamming distance. | Not reusable | A direct comparison of the two single-coordinate masses, including the uniform-output threshold. |
| 4.20 · 125 | Error and undetected error for a decoder with an erasure option. | Open | Reuse weight counts, but give the erasure decision and misdetection event their own definitions. |
| 4.21 · 126 | ML decoding and error events for a q-ary erasure channel. | Open | Separate ambiguity from declared erasures. The existing binary channel is a related special case. |
| 4.22 · 126 | Bounds on low-weight words using nonzero generator columns. | Open | Apply the corrected part 3 hint and count weight contributions coordinatewise. |
| 4.23 · 127 | Plotkin bound, equality conditions, and equidistant constructions. | Partial | The finite averaging and Plotkin bounds have Lean routes. Classify the tightness and construction clauses separately. |
| 4.24 · 128 | Sharp Johnson examples from simplex and Hadamard codes. | Open | Check equality in the existing Johnson bound using the appropriate alphabet and distance conventions. |
| 4.25 · 128 | Balanced-column construction attaining a Johnson configuration. | Open | The construction needs a multiset of balanced columns and exact double counting. |
| 4.26 · 129 | Discrete minimization of a quadratic under an integer sum constraint. | Open | A balanced integer allocation lemma would be reusable for refined bounds. |
| 4.27 · 129 | Finite-integer refinements of the Johnson bound. | Open | Depends on the discrete minimization in 4.26. |
| 4.28 · 131 | Constant-weight codes attaining the refined Johnson configuration. | Open | Depends on 4.25–4.27. |
| 4.29 · 131 | Finite-integer improvements to the Plotkin bound and their relation to refined Johnson. | Open | Depends on 4.26–4.27. |
| 4.30 · 131 | Asymptotic Johnson behavior via constant-weight constructions. | Open | Keep the rate and weight conventions aligned with the problem before comparing to existing asymptotic bounds. |
| 4.31 · 132 | Error versus misdetection trade-off for linear codes with a distance margin. | Open | Depends on 4.20 and needs the two separate error events. Theorem 4.17 handles the zero-margin nearest-decoding estimate. |
| 4.32 · 134 | Converse at rate 1−p for the q-ary erasure channel. | Open | Use the number of unerased positions and cardinality of possible observations. The q-ary symmetric substitution converse uses a different channel. |
| 4.33 · 135 | Linear-code achievability at rate 1−p for the q-ary erasure channel. | Open | Requires the erasure model and a random-linear-code rank estimate for observed coordinates. |
