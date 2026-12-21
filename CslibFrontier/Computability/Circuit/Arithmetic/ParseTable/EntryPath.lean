/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.TorusEntryAddresses
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.PublicTorusGuesses
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.EntryPipeline
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.PublicTorusPins
public import CslibFrontier.Computability.WordRAM.Randomized.GuessFrame
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Uniform

/-!
# The native torus entry acceptance law

A precompiled mixed template reads shared caller words and draws independent binary words.
Its deterministic continuation performs the entry comparison inside the same reservation.
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable

open Cslib.WordRAM Cslib.Probability Turing.MultiTapeTM

/-- The entry read from the caller's boxed words and the ordered geometric guess bits. -/
@[expose] def TorusEntryAddresses.entry {c I M A : ℕ} (addr : TorusEntryAddresses c I M A)
    (axis : Fin c → PublicTorusAxis) (fixed : PublicTorusEntry) (b k : ℕ) (read : ℕ → Bool)
    (bits : Fin (c * (b * k) + k) → Fin 2) : PublicTorusEntry :=
  (addr.layout axis b k).read fixed
    (Sum.elim read fun s => decide ((bits ((torusDrawOrder c b k).symm s)).val = 1))

/-- The native Boolean law recovers the number of accepted binary words when multiplied
by the size of the full guess box. An equivalence can identify those words with the
Cartier entry choices supplied by the algebraic evaluator theorem. -/
theorem uniformEntry_accept_mass {n : ℕ} (entry : (Fin n → Fin 2) → PublicTorusEntry)
    {α : Type*} [Fintype α] (e : {bits // (entry bits).raw.accepts = true} ≃ α) :
    ((PMF.uniformOfFintype (Fin n → Fin 2)).map (fun bits => (entry bits).raw.accepts)) true =
      (Fintype.card α : ENNReal) / 2 ^ n := by
  rw [PMF.uniformOfFintype_map_apply, Nat.card_eq_fintype_card, Fintype.card_congr e]
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]

end Cslib.Circuits.Arithmetic.ParseTable

end
