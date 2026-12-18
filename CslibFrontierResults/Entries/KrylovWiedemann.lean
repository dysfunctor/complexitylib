/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Algorithms.WordRAM.SparseLinearAlgebra.KrylovWiedemann

/-!
# Collected results: Deterministic coordinate-adaptive Krylov sparse linear solver on Word-RAM
-/

register_result "adaptive-krylov-sparse-linear-solving-wordram" where
  title := "Deterministic coordinate-adaptive Krylov sparse linear solver on Word-RAM"
  topic := "algorithms"
  original := true
  sources := []
  theorems := [
    Cslib.Algorithms.WordRAM.SparseLinearAlgebra.krylov_solvable_iff,
    Cslib.Algorithms.WordRAM.SparseLinearAlgebra.exists_isKrylovSeparating,
    Cslib.Algorithms.WordRAM.SparseLinearAlgebra.exists_invertible_krylov_blind_of_card_lt,
    Cslib.Algorithms.WordRAM.SparseLinearAlgebra.adaptiveKrylovCode_exec,
    Cslib.Algorithms.WordRAM.SparseLinearAlgebra.adaptiveKrylovProgram_executesList,
    Cslib.Algorithms.WordRAM.SparseLinearAlgebra.adaptiveKrylovProgram_computesListInTime
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author agent audit at 0d67ba64b39 on 2026-12-11 by \
    reviewer-t1-1c-shard2 (not human review). Library-original result: checked all 6 theorems \
    (krylov_solvable_iff, exists_isKrylovSeparating, exists_invertible_krylov_blind_of_card_lt, \
    adaptiveKrylovCode_exec, adaptiveKrylovProgram_executesList, \
    adaptiveKrylovProgram_computesListInTime) and WordRAM definitions (IsRandFree, ReadsWidth) \
    for mathematical faithfulness, non-vacuity, and genuine instruction/space bounds."
  scope := "Library-original formalization of algebraic Krylov minimal-polynomial theorems over \
    arbitrary fields K (including universal existence of a separating functional \
    exists_isKrylovSeparating and the sharp oblivious-projection lower bound \
    exists_invertible_krylov_blind_of_card_lt) together with the compiled, deterministic, \
    width-independent Word-RAM solver adaptiveKrylovProgram (Program .standard 32, \
    not_readsWidth_* / isRandFree_*) for canonical CSR SparseModPSystem inputs over prime fields \
    ZMod p (including p = 2 and n = 0). Under fitting word widths Fits w (p^2 + p + 4) and \
    Fits w (dbase + 10n + 32), the structured code leaves final memory unchanged outside the \
    10n + 32 cells starting at dbase. This comparison of initial and final memory does not \
    establish peak space. The deterministic program runs in O((d + 1) n (n + m) + (d + 1) \
    log p) time (d = deg(minpolyVec A b) ≤ n), recovers minpolyVec A b, and certifies either \
    a solution (status = 1) or a nonzero kernel vector (status = 2). The module also includes \
    projectedKrylovStepProgram, a deterministic step based on the scalar recurrence in \
    Wiedemann (1986) with Berlekamp–Massey synthesis. The caller supplies the projection vector. \
    Formalizing the randomized solver remains open (#13029)."
