/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic

/-!
# Polynomial-time left folds over fixed lists

Certifies `ComputableInPolyTime` for `List.foldl` over a fixed list `l : List ι`, without requiring
an encoding of `ι` or `Fintype ι`.

## Main results

* `Turing.MultiTapeTM.ComputableInPolyTime.foldlConst`: left fold over a fixed list `l` with
  input-dependent initial value and step.
-/

public section

namespace Turing.MultiTapeTM.ComputableInPolyTime

/-- Left fold over a fixed list `l` with input-dependent initial value and step, without requiring
an encoding of `ι`. -/
theorem foldlConst {ι γ β : Type*} {eg : γ ↪ List Bool} {eb : β ↪ List Bool}
    (l : List ι) {init : γ → β} {step : ι → γ → β → β}
    (hinit : ComputableInPolyTime init eg eb)
    (hstep : ∀ i ∈ l, ComputableInPolyTime (fun p : γ × β => step i p.1 p.2) (encProd eg eb) eb) :
    ComputableInPolyTime (fun a => l.foldl (fun acc i => step i a acc) (init a)) eg eb := by
  induction l generalizing init with
  | nil => exact hinit
  | cons x xs ih =>
    have hx := hstep x List.mem_cons_self
    have hinit' : ComputableInPolyTime (fun a => step x a (init a)) eg eb :=
      hx.comp (ComputableInPolyTime.id'.prod hinit)
    exact ih hinit' fun i hi => hstep i (List.mem_cons_of_mem x hi)

end Turing.MultiTapeTM.ComputableInPolyTime
