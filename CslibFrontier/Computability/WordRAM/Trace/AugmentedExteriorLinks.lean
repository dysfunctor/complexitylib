/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.AugmentedPublicGraph
public import CslibFrontier.Computability.WordRAM.Trace.PackedExteriorLinks
import all CslibFrontier.Computability.WordRAM.Trace.PackedExteriorLinks
import all CslibFrontier.Computability.WordRAM.Trace.AugmentedPublicGraph

/-!
# Physical links from final reads to the private input words

One external pair per reserved bit joins its designated output copy slot
to the corresponding private chunk's raw payload slot. The internal circuit's
matching uses neither end of these exterior links.
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.PairSweep

open Circuits Circuits.Boolean OutputBuses PublicCount EventOutput Jobs Jobs.Writer Jobs.CheckerPins
open Turing.MultiTapeTM Turing.MultiTapeTM.Universal

variable {a o : ℕ} (c : Circuit signature a o)

/-- Each flat stream position determines its private chunk and its bit within that chunk. -/
def finalStreamLink (checker processor : Desc) (width base count : ℕ)
    (hn : 24 ≤ width) (hh : 2 * ((delimit (eDesc checker)).length + 1) ≤ width)
    (pins : Fin (count * (width / 8)) → Fin o) (i : Fin (count * (width / 8))) : ExteriorLink :=
  let p := finProdFinEquiv.symm i
  exteriorLink c checker processor width base hn hh (pins i) p.1.val p.2

/-- Distinct reserved output pins use distinct physical source slots. -/
theorem finalStreamLink_sources_injective (checker processor : Desc) (width base count : ℕ)
    (hn : 24 ≤ width) (hh : 2 * ((delimit (eDesc checker)).length + 1) ≤ width)
    (pins : Fin (count * (width / 8)) → Fin o) (hp : Function.Injective pins) :
    Function.Injective fun i =>
      let e := finalStreamLink c checker processor width base count hn hh pins i
      (e.sourceProcessor, e.sourceSlot) := by
  let V := (consumerLayout c base).wireCount + (consumerLayout c base).count
  let place := packedIncidenceSlot checker width V hn hh
  intro i j h
  have he :
      place (outputVertex c (pins i) base, 1) = place (outputVertex c (pins j) base, 1) :=
    Prod.ext (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h))
  have hv := congrArg Prod.fst (place.injective he)
  apply hp
  apply Fin.ext
  have hface := congrArg Fin.val hv
  change a + c.size + (pins i).val = a + c.size + (pins j).val at hface
  omega

/-- Every private raw chunk slot has exactly one incoming link. -/
theorem finalStreamLink_targets_injective (checker processor : Desc) (width base count : ℕ)
    (hn : 24 ≤ width) (hh : 2 * ((delimit (eDesc checker)).length + 1) ≤ width)
    (pins : Fin (count * (width / 8)) → Fin o) :
    Function.Injective fun i =>
      let e := finalStreamLink c checker processor width base count hn hh pins i
      (e.privateProcessor, e.privateSlot) := by
  intro i j h
  apply finProdFinEquiv.symm.injective
  have hproc := congrArg Prod.fst h
  have hslot := congrArg Prod.snd h
  exact Prod.ext (Fin.ext (Nat.add_left_cancel hproc))
    (processorSlotAddress_injective processor width hslot)

/-- The augmented graph's late read pins are pairwise distinct and in flat stream order. -/
theorem augmentedReadOutputIndex_injective (r w n t : ℕ) :
    Function.Injective (augmentedReadOutputIndex r w n t) :=
  (Fin.castSucc_injective _).comp (Fin.natAdd_injective _ _)

end Cslib.WordRAM.RegisterTrace.Compiler.PairSweep
