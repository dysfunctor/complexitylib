/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.AugmentedPublicGraph
public import CslibFrontier.Computability.WordRAM.Trace.NativeExteriorLink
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

/-- The source slot has the actual graph output label and the target slot is exactly
the designated private payload bit. -/
theorem finalStreamLink_slots (checker processor : Desc)
    (width base count gateSource tagBase : ℕ)
    (hn : 24 ≤ width) (hh : 2 * ((delimit (eDesc checker)).length + 1) ≤ width)
    (pins : Fin (count * (width / 8)) → Fin o) (i : Fin (count * (width / 8))) :
    let e := finalStreamLink c checker processor width base count hn hh pins i
    let words := checkerWords checker width (checkerRecords c gateSource tagBase)
    (words[e.sourceProcessor]?.bind (fun word => word[e.sourceSlot]?)) =
        some (.inr (3 * (a + c.size + (pins i).val) + 1)) ∧
      (processorSlots processor width)[e.privateSlot]? =
        some (.inr (finProdFinEquiv.symm i).2) :=
  exteriorLink_slots c checker processor width base gateSource tagBase hn hh (pins i)
    (finProdFinEquiv.symm i).1.val (finProdFinEquiv.symm i).2

open scoped Nat in
/-- The fixed native endpoint writer emits a selected stream link in sixteen steps,
and modifies only its four consecutive output words. -/
theorem finalStreamLink_native (w : ℕ) (checker processor : Desc)
    (width base count dst : ℕ) (hn : 4096 ≤ width)
    (hh : 2 * ((delimit (eDesc checker)).length + 1) ≤ width)
    (hprocessor : 16 * (eDesc processor).length + 64 ≤ width)
    (pins : Fin (count * (width / 8)) → Fin o) (i : Fin (count * (width / 8)))
    (mem : ℕ → ℕ) (hw : Fits w width)
    (hv : Fits w ((consumerLayout c base).wireCount + (consumerLayout c base).count))
    (hworkers : Fits w (((consumerLayout c base).wireCount +
      (consumerLayout c base).count) ⌈/⌉ (width / 24) + count))
    (hf : Fits w (dst + 4)) :
    let V := (consumerLayout c base).wireCount + (consumerLayout c base).count
    let workers := V ⌈/⌉ (width / 24)
    let q := finProdFinEquiv.symm i
    let x := ExteriorWrite.initial width (delimit (eDesc checker)).length
      (a + c.size + (pins i).val) dst workers q.1.val q.2.val
      (processorSlotPrefix processor width).length mem
    let e := finalStreamLink c checker processor width base count (by omega) hh pins i
    ∃ y, ExecWithin w ExteriorWrite.code x y 16 ∧
      y.mem dst = e.sourceProcessor ∧ y.mem (dst + 1) = e.sourceSlot ∧
      y.mem (dst + 2) = e.privateProcessor ∧ y.mem (dst + 3) = e.privateSlot ∧
      ∀ a, a < dst ∨ dst + 4 ≤ a → y.mem a = mem a :=
  ExteriorWrite.code_exec w c checker processor width base dst count (pins i)
    (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2 mem hn hh hprocessor hw hv hworkers hf

/-- The augmented graph's late read pins are pairwise distinct and in flat stream order. -/
theorem augmentedReadOutputIndex_injective (r w n t : ℕ) :
    Function.Injective (augmentedReadOutputIndex r w n t) :=
  (Fin.castSucc_injective _).comp (Fin.natAdd_injective _ _)

/-- The native source vertex increments by one for each consecutive reserved bit. -/
theorem augmentedReadOutputIndex_val (r w n t : ℕ) (i : Fin (StreamPipeline.bitCount w n t)) :
    (augmentedReadOutputIndex r w n t i).val =
      (t * ((r + 2) * 1) + t * outputWidth w + 1) +
        (writerTicks w n t * ((40 + 2) * 1) + writerTicks w n t * outputWidth w) + i.val := by
  simp only [augmentedReadOutputIndex, Fin.val_castSucc, Fin.val_natAdd]

end Cslib.WordRAM.RegisterTrace.Compiler.PairSweep
