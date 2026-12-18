/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Space.BlockPebblingTimeSpaceUB

/-!
# Collected results: Block-pebbling time-to-space simulation for multi-bit transducers
-/

register_result "block-pebbling-transducer-time-space-ub" where
  title := "Block-pebbling O(t / log₂ t) workspace simulation for multi-bit deterministic \
    multi-tape Turing machine transducers"
  topic := "space complexity"
  sources := [
    { paper := HopcroftPaulValiant1977, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Turing.MultiTapeTM.ComputableInTimeAndSpace.exists_space_div_log,
    Turing.MultiTapeTM.ComputableInTimeAndSpaceOfLength.exists_space_div_log,
    Turing.MultiTapeTM.ComputableInO.exists_space_div_log,
    Turing.MultiTapeTM.ComputableInTimeAndSpace.exists_space_blockPebbling,
    Turing.MultiTapeTM.ComputableInTimeAndSpace.exists_space_of_evaluator,
    Turing.MultiTapeTM.ComputableInTimeAndSpace.computableInSpace_div_log_of_length_le
  ]
  corollaries := [
    Turing.MultiTapeTM.blockPebblingSpace_dyadic_le
  ]
  review := .recorded
  scope := "Extends the Hopcroft–Paul–Valiant descending-DAG block-pebbling time-to-space \
    simulation from Boolean language recognition to arbitrary multi-bit deterministic multi-tape \
    Turing machine transducers f : α → β with injective encodings encIn, encOut and per-input \
    clocks t : α → ℕ (requiring neither |encIn a| ≤ t a nor time-constructibility). Streams \
    arbitrarily long outputs bit-by-bit onto the uncharged write-only output tape via a \
    virtual-input QueryMachine and an amortized linear-time output-bit probe."
