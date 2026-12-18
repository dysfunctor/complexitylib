# Circuit bounds from the OpenAI matrix exponent proof

This optional comparison uses Frontier's existing circuit and network definitions. It
builds the external proof from Lean source with Frontier's toolchain. The ordinary
`CslibFrontier` target and its dependency manifest stay unchanged.

## Running the comparison

From the repository root, with the usual Frontier dependencies installed, run

```sh
python3 comparisons/MatrixExponent/check.py
```

Use `--distinctness` for the Boolean result alone. To skip downloading the archive, pass
`--source /path/to/math` with a checkout of
[openai/math at 3344da5999](https://github.com/openai/math/tree/3344da59991ed94f9ba711217b29c1d760badfa6).
The full target [checks the circuit bounds, a self-loop, a rank obstruction over
`ZMod 6` and the sharp spectral price ratio](Check.lean).
It reports the axioms used by seven theorems and fails on any axiom outside
`propext`, `Classical.choice` and `Quot.sound`.
The comparison modules use the same non-module import mode as the external proof.

The checker collects the 489 Lean files reachable from
[`BatchDescent.Hard`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/LinearAlgebra/MatrixExponent/BatchDescent/Hard.lean) and
[`Rounds.Installation`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/LinearAlgebra/MatrixExponent/Rounds/Installation.lean).
It verifies a SHA-256 digest of the sorted paths and file hashes before applying
[the compatibility changes](toolchain.patch) in a temporary directory. These update imports,
lemma applications, elaboration and proof scripts for Lean 4.37.0-rc2. A few internal
names used across files are made visible because this toolchain lacks `open private`.
The patch incorporates porting work from [#8449](https://github.com/cslib-community/cslib-frontier/pull/8449).
The external development uses the Apache 2.0 license. No external proof modules are copied
into the source tree tracked by Git.

## Boolean circuits

1. [Network.lean](Network.lean) converts a trivalent `OpenBitNetwork` to the source's
   `Net`. Each vertex contributes one local table. The two ends of a loop occupy distinct
   ports with the same assigned bit. The contraction is preserved for every exterior input.
2. [Tagged.lean](Tagged.lean) identifies the two encodings of the tagged permutation.
   It permutes the output rows to match the source's order of addresses. The source
   [`BatchDescent.hard`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/LinearAlgebra/MatrixExponent/BatchDescent/Hard.lean#L17-L18)
   lower-bounds vertex count. Frontier also charges internal and exterior wires, so the
   same bound proves `taggedPermutationHard_of_finiteField` for every finite field in `Type`.
3. [Distinctness.lean](Distinctness.lean) specializes to `ZMod 2`. Frontier's transfer
   gives hardness for joint networks, including batches of one. Its circuit compiler
   and padding argument give `elementDistinctness_circuit_lower_bound`. For some fixed
   positive `c` and `ε`, all sufficiently large record counts `m` require more than
   `c N (log₂ N)^ε` gates, where `N = m · 2⌈log₂ m⌉`. The basis contains all binary
   Boolean gates. Depth and fan-out are unrestricted. The minimum size eventually
   exceeds every fixed multiple of `N`.

## Square matrix multiplication

[Square.lean](Square.lean) proves `omega_eq_nine_quarters` for every field.
The lower bound uses Frontier's [network argument](../../CslibFrontier/Computability/Circuit/Arithmetic/MatrixMultiplication/Compression.lean).
[Check.lean](Check.lean) guards against importing OpenAI's final iteration and exponent theorems.

1. **Compression.** Over a finite field, a strict saving gives a rank decomposition
   with `r < n^(9/4)` at some `n ≥ 2`. Transposing the output coefficients gives the
   [source rank equations](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/LinearAlgebra/MatrixExponent/RationalCircuits.lean#L46-L51).
   The [rank criterion](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/LinearAlgebra/MatrixExponent/RankCriterion.lean#L57-L61)
   transfers the saving, yielding [shared prices](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/LinearAlgebra/MatrixExponent/Valued/Shared.lean#L603-L606)
   and then [tensor-power compression](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/LinearAlgebra/MatrixExponent/Rounds/Installation.lean#L16-L19).
   [Network.lean](Network.lean) bundles named exterior bits and converts the compressed
   diagram back. Each copy has independent inputs indexed by `Fin d × I`. The size is
   exactly the vertex count plus `d * Nat.card I`. This preserves the
   [uniform estimate](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/LinearAlgebra/MatrixExponent/Shaving/Defs.lean#L17-L31) for arbitrary trivalent networks.
2. **Volume.** The same tagged hardness used for Boolean circuits supplies Frontier's
   [joint lower bound](../../CslibFrontier/Computability/Circuit/Boolean/ElementDistinctness/ManyListTransfer.lean)
   for every batch size `1 ≤ t ≤ 2^w` at sufficiently large widths. The one-list
   Boolean gate bound alone would leave this step open.
3. **Contradiction.** Frontier iterates compression to violate the joint bound.
   [Finite specialization](../../CslibFrontier/Computability/Circuit/Arithmetic/MatrixMultiplication/Characteristic.lean)
   gives `nine_quarters_le_omega` over every nonzero commutative ring. Over fields the
   [matching upper bound](../../CslibFrontier/Computability/Circuit/Arithmetic/MatrixMultiplication/NineQuarters.lean)
   of Amanov, van den Berg and Zuiddam completes the equality.

Two finite bounds hold over every nonzero commutative ring. For `n ≥ 2`,
`pow_nine_le_pow_four_of_rank_mm` gives `n^9 ≤ r^4` for every rank-`r` decomposition.
At every side length, `ComputesMatMul.nine_quarters_le_two_mul_nonscalarMulCost`
gives `n^(9/4) ≤ 2M`, where `M` counts multiplications of two nonconstant formal
polynomials in a division-free circuit. Correctness means formal polynomial identity,
even over a finite field.

The [geometric client](Check.lean) evaluates Frontier's
[sharp ratio](../../CslibFrontier/Computability/Circuit/Arithmetic/MatrixMultiplication/CAT0.lean)
`omega K / 2` at `9/8`. Among pairs of triples with equal pairwise distances in complete
CAT(0) spaces carrying compatible spectral systems over the same field, this is the
attained maximum ratio of shared-bit prices with positive denominator.

The native ports of the external arguments are tracked in
[#8448](https://github.com/cslib-community/cslib-frontier/issues/8448) and
[#9127](https://github.com/cslib-community/cslib-frontier/issues/9127).
