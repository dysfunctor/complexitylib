/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.LinkerWords
public import CslibFrontier.Computability.WordRAM.Trace.PairSweepMatching

/-!
# The actual packed graph endpoint tape as native linker input

The matching sweep emits two ordered links per consumer, four words per link. Reindexing
these links leaves their physical tape unchanged and gives the literal words for the
corresponding signed processor family.
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.LinkerWords

open PairSweep
open Cslib.Probability BinaryChoice Turing.MultiTapeTM Turing.MultiTapeTM.Universal
open scoped Nat

private def linkOrder (count : ℕ) : Fin (2 * count) ≃ Fin count × Fin 2 :=
  (finCongr (Nat.mul_comm 2 count)).trans finProdFinEquiv.symm

private theorem linkOrder_val (count : ℕ) (i : Fin (2 * count)) :
    2 * (linkOrder count i).1.val + (linkOrder count i).2.val = i.val := by
  have he : finProdFinEquiv (linkOrder count i) = (finCongr (Nat.mul_comm 2 count)) i :=
    Equiv.apply_symm_apply finProdFinEquiv _
  have hv := congrArg Fin.val he
  simp only [finProdFinEquiv_apply_val, Fin.val_cast, finCongr_apply] at hv
  omega

private def endpointOrder (count : ℕ) : Fin (2 * count) × Fin 2 ≃ Fin count × Fin 4 :=
  ((Equiv.prodCongr (linkOrder count) (Equiv.refl (Fin 2))).trans
    (Equiv.prodAssoc (Fin count) (Fin 2) (Fin 2))).trans
    (Equiv.prodCongr (Equiv.refl (Fin count)) finProdFinEquiv)

private theorem endpointOrder_address (count : ℕ) (u : Fin (2 * count) × Fin 2) :
    8 * (endpointOrder count u).1.val + 2 * (endpointOrder count u).2.val =
      4 * u.1.val + 2 * u.2.val := by
  have hi := linkOrder_val count u.1
  change 8 * (linkOrder count u.1).1.val +
      2 * (finProdFinEquiv ((linkOrder count u.1).2, u.2)).val = _
  rw [finProdFinEquiv_apply_val]
  change 8 * (linkOrder count u.1).1.val + 2 * (u.2.val + 2 * (linkOrder count u.1).2.val) = _
  omega

/-- A well-formed Section 13 matching from the compiler's actual packed physical positions. -/
def packedDiagram (L : PairSweep.Layout) (m : ℕ → ℕ) (h : ConsumerTable L m)
    (program : Desc) (n : ℕ) (hn : 24 ≤ n)
    (hhead : 2 * ((delimit (eDesc program)).length + 1) ≤ n)
    (literal : Slot ((L.wireCount + L.count) ⌈/⌉ (n / 24)) n → Bool) :
    Diagram ((L.wireCount + L.count) ⌈/⌉ (n / 24)) n (2 * L.count) where
  endpoint := (endpointOrder L.count).toEmbedding.trans
    (matchedPackedPorts L m h program n hn hhead)
  literal := literal

end Cslib.WordRAM.RegisterTrace.Compiler.LinkerWords

end
