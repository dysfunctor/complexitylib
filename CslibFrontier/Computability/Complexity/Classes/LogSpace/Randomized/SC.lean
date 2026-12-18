/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.LogSpace.Randomized.SC.Main

/-!
# `BPL ⊆ SC²` ([Nisan1994])

Umbrella module re-exporting Nisan's simultaneous time-space derandomization ([Nisan1994];
building on [Nisan1992]): every language in two-sided-error randomized logarithmic space
(`Cslib.Complexity.BPL`) — and hence `Cslib.Complexity.RL` — is decided deterministically by a
single multi-tape Turing machine running simultaneously in polynomial time and
`O((log₂ n + 1)²)` work space (`Cslib.Complexity.BPL_subset_SC_two`).

## Module layout

* `CslibFrontier.Computability.Complexity.Classes.LogSpace.Randomized.SC.SimultaneousBridges`:
  configuration counting upgrade (`ComputableInSpaceWithOutput` to simultaneous
  `ComputableInOWithOutput`) and
  multi-pass `QueryMachine` simultaneous time-space simulation.
* `CslibFrontier.Computability.Complexity.Classes.LogSpace.Randomized.SC.Combinatorics`:
  packed Toeplitz-seed generator, Cauchy–Schwarz per-level seed existence, row-`ℓ¹` telescoping,
  and compact configuration-graph acceptance-probability equivalence.
* `CslibFrontier.Computability.Complexity.Classes.LogSpace.Randomized.SC.Machine`:
  flat `QueryMachine` state records, `enc_structure` encodings, transition functions, and
  visited-state/trajectory invariants (`ValidState`, `RunsValid`, `FullRunResult`).
* `CslibFrontier.Computability.Complexity.Classes.LogSpace.Randomized.SC.Trajectory`:
  exact step-by-step execution, candidate search, and halting acceptance-tally analysis.
* `CslibFrontier.Computability.Complexity.Classes.LogSpace.Randomized.SC.Certificates`:
  simultaneous `ComputableInOWithOutput` and `ComputableInSpaceWithOutput` resource certificates for
  `nisanQM`.
* `CslibFrontier.Computability.Complexity.Classes.LogSpace.Randomized.SC.Main`:
  acceptance-probability approximation, polynomial total-time bound, and headline `SC²` / `SC`
  inclusions.

## Main results

* `Cslib.Complexity.BPL_subset_SC_two`: `BPL enc ⊆ SCk 2 enc`.
* `Cslib.Complexity.RL_subset_SC_two`: `RL enc ⊆ SCk 2 enc`.
* `Cslib.Complexity.BPL_subset_SC`: `BPL enc ⊆ SC enc`.

## Implementation notes

`SC.Main` imports the internal `SC.*` helper modules privately, so importing this umbrella exposes
only the three complexity-class inclusions in `Cslib.Complexity` without adding internal machine
definitions or encodings to downstream public environments.

## References

* [N. Nisan, *Pseudorandom generators for space-bounded computation*][Nisan1992]
* [N. Nisan, *RL ⊆ SC*][Nisan1994]
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09]
-/
