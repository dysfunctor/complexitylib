/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.BlockComputation.ScheduleReadCorrect
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpaceLib
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinarySizeFacts
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.Space

/-!
# Native space bounds for streamed schedule digit counts

The number of tapes, head offset and queried digit are fixed parameters. The schedule number
and interval count are binary runtime inputs. Reading rows repeatedly divides by the fixed row
radix; the state retains only the unread suffix and one count. In particular, it does not build
a list of intervals or a power with runtime exponent.
-/

public section

namespace Turing.MultiTapePTM.BlockComputation.ScheduleRead

open MultiTapeTM MultiTapeTM.ComputableInSpaceWithOutput

/-- Binary encoding of `(suffix, count)`: framed unread schedule suffix (`encNat`) followed by
the binary digit counter (`encNat`). -/
enc_structure encState : State where
  suffix : encNat, count : encNat

/-- One fixed-head digit-count step uses native space linear in its stored state. -/
theorem step_inSpace (k c δ : ℕ) :
    ComputableInSpaceWithOutput (step k c δ) encState encState (fun a => (encState a).length) := by
  space [step]

/-- Counting a fixed schedule digit uses space linear in the binary schedule and interval
count, including when the schedule is zero and the interval count is very large. -/
theorem read_inSpace (k c δ : ℕ) :
    ComputableInSpaceWithOutput (read k c δ) (encProd encNat encNat) encNat
      (fun a => (encProd encNat encNat a).length) := by
  have hinit := encState_mk_budget (fst encNat encNat) (budget_const (encB := encNat) 0)
  have hstates (a : ℕ × ℕ) (j : ℕ) (hj : j ≤ a.2) :
      (encState ((step k c δ)^[j] ⟨a.1, 0⟩)).length ≤ (encProd encNat encNat a).length := by
    have hs := length_encNat_mono (iterate_suffix_le k c δ a.1 j)
    have hn := length_encNat_mono ((iterate_count_le k c δ a.1 j).trans hj)
    enc_len [encState_apply, encStateFields]
  have hrun := budget_iterate (snd encNat encNat) hinit (step_inSpace k c δ)
    hstates (.refl _)
  exact encState_count_budget hrun

/-- Positive and negative movement counts give the signed block origin without storing
an integer whose magnitude is charged separately. -/
@[expose] def origin (k c : ℕ) (a : ℕ × ℕ) : ℕ × ℕ :=
  (read k c 2 a, read k c 0 a)

/-- Native signed-origin preparation keeps both binary counts within the input budget. -/
theorem origin_inSpace (k c : ℕ) :
    ComputableInSpaceWithOutput (origin k c) (encProd encNat encNat) (encProd encNat encNat)
      (fun a => (encProd encNat encNat a).length) :=
  budget_prod (read_inSpace k c 2) (read_inSpace k c 0)

/-- The two prepared counters represent the functional schedule's exact block origin. -/
theorem origin_sub_eq_scheduleBlock {k q : ℕ} (σ i : ℕ) (hi : i ≤ q)
    (head : Option (Fin k)) :
    let (positive, negative) := origin k ((finSuccEquiv k).symm head) (σ, i)
    (positive : ℤ) - negative = scheduleBlock (scheduleOfNat k q σ) i head := by
  simpa only [origin, read_eq_digitCount] using
    (scheduleBlock_scheduleOfNat (k := k) σ hi head).symm

end Turing.MultiTapePTM.BlockComputation.ScheduleRead
