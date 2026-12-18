/-
Copyright (c) 2026 Samuel Schlesinger and Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Bound
public import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.InputHead
import Mathlib.Tactic.Ring

/-!
# First-hit transition lookup

Look up an action from a universal machine description and transition key. The same
search certificate applies to request layouts with different key and description projections.

## Main results

* `Turing.MultiTapeTM.Universal.lookupAction_clip` preserves the first hit under input clipping.
* `Turing.MultiTapeTM.Universal.lookupAction_inO` certifies cubic time and linear space in the
  request length.
-/

namespace Turing.MultiTapeTM.Universal

open Cslib.Encoding ComputableInOWithOutput

/-- The selected action of the first row matching the transition key, if there is one. -/
@[expose] public def lookupAction (r : Desc × Key) : Option Act :=
  (r.1.table.find? (·.1 = r.2)).map Prod.snd

/-- A successful lookup returns an action from the description's transition table. -/
public theorem exists_entry_of_lookupAction {d : Desc} {key : Key} {a : Act}
    (h : lookupAction (d, key) = some a) : ∃ e ∈ d.table, e.2 = a := by
  obtain ⟨entry, hfind, he⟩ := Option.map_eq_some_iff.mp h
  exact ⟨entry, List.mem_of_find?_eq_some hfind, he⟩

/-- Capping an oversized input symbol preserves the selected action. -/
public theorem lookupAction_clip (d : Desc) (q : ℕ) (input : Option ℕ)
    (work : List (Option ℕ)) :
    lookupAction (d, ⟨q, input.map (min (descLen d + 1)), work⟩) =
      lookupAction (d, ⟨q, input, work⟩) :=
  congrArg (Option.map Prod.snd) (find?_clip d q work input (descLen d + 1) (Nat.lt_succ_self _))

/-- Linear-time projections of the description and key give a cubic-time, linear-space
first-hit lookup. The projection certificates charge the lengths of their encoded outputs,
including any framing added by the key projection. -/
public theorem lookupAction_inO {α : Type} {enc : α ↪ List Bool} {desc : α → Desc} {key : α → Key}
    (hdesc :
      ComputableInOWithOutput desc enc eDesc (fun r => (enc r).length) (fun r => (enc r).length))
    (hkey :
      ComputableInOWithOutput key enc eKey (fun r => (enc r).length) (fun r => (enc r).length)) :
    ComputableInOWithOutput (fun r => lookupAction (desc r, key r)) enc (encOption eAct)
      (fun r => ((enc r).length + 1) ^ 3) (fun r => (enc r).length) := by
  have htable := eDesc_table_inO.comp_linear hdesc
  have hmap := optionMap_linear (ComputableInDegree.snd eKey eAct)
  have hsearch := hmap.comp_linear (find_inO hkey htable)
  obtain ⟨c, _, hlenTable⟩ := htable
  obtain ⟨b, _, hlenKey⟩ := hkey
  let cubic := (c + 1) ^ 2 * (c + b + 1)
  refine hsearch.mono (cubic + (c + b + 3)) ?_ ?_
  · intro r
    let n := (enc r).length + 1
    let table := (desc r).table
    let size := (encList (encProd eKey eAct) table).length
    have ht : size ≤ c * n := hlenTable r
    have hk : (eKey (key r)).length ≤ b * n := hlenKey r
    have hn := (length_le_length_encList (encProd eKey eAct) table).trans ht
    have hproduct := Nat.mul_le_mul (Nat.mul_le_mul
      (show table.length + 1 ≤ (c + 1) * n by rw [Nat.add_mul, one_mul]; omega)
      (show size + 1 ≤ (c + 1) * n by rw [Nat.add_mul, one_mul]; omega))
      (show size + (eKey (key r)).length + 1 ≤ (c + b + 1) * n by
        rw [Nat.add_mul, Nat.add_mul, one_mul]
        omega)
    rw [show (c + 1) * n * ((c + 1) * n) * ((c + b + 1) * n) = cubic * n ^ 3 by
      dsimp only [cubic]
      ring] at hproduct
    calc
      _ ≤ 3 * n + cubic * n ^ 3 := Nat.add_le_add (by dsimp only [n]; omega) hproduct
      _ ≤ cubic * n ^ 3 + (c + b + 3) * n ^ 3 := by
        have hlinear := Nat.mul_le_mul (show 3 ≤ c + b + 3 by omega)
          (Nat.le_self_pow (a := n) (n := 3) (by decide))
        omega
      _ = (cubic + (c + b + 3)) * n ^ 3 := (Nat.add_mul ..).symm
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_succ _)
  · intro r
    dsimp only [Function.comp_apply]
    have ht := hlenTable r
    have hk := hlenKey r
    dsimp only [Function.comp_apply] at ht hk
    rw [Nat.add_mul, Nat.add_mul, Nat.add_mul]
    omega

end Turing.MultiTapeTM.Universal
