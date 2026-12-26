/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Probabilistic.QueryCount
public import Mathlib.Basic.Finite.Defs

/-!
# Cost bounds of programs with finite answer types

A program over an oracle with finite answer types is a finite tree, so it has a worst-case cost
bound for every cost function, and a finite family of such programs has a common one.

## Main results

* `Cslib.OracleComp.exists_forall_isCostBounded`: a common cost bound for a finite family of
  programs.
-/

public section

namespace Cslib.OracleComp

universe u v w

variable {ι : Type u} {spec : OracleSpec.{u, v} ι}

private theorem exists_isCostBounded [∀ q, Finite (spec q)] {α : Type v} (cost : ι → ℕ)
    (program : OracleComp spec α) : ∃ n, IsCostBounded cost program n := by
  induction program with
  | pure a => exact ⟨0, .pure a 0⟩
  | liftBind q cont ih =>
    choose bound hbound using ih
    obtain ⟨n, hn⟩ := Finite.exists_le bound
    exact ⟨n + cost q, .liftBind q cont n fun a => (hbound a).mono (hn a)⟩

/-- A finite family of programs over an oracle with finite answer types has a common worst-case
cost bound, for every cost function on the calls. -/
theorem exists_forall_isCostBounded [∀ q, Finite (spec q)] {κ : Type w} [Finite κ]
    {α : κ → Type v} (cost : ι → ℕ) (program : (k : κ) → OracleComp spec (α k)) :
    ∃ n, ∀ k, IsCostBounded cost (program k) n := by
  choose bound hbound using fun k => exists_isCostBounded cost (program k)
  obtain ⟨n, hn⟩ := Finite.exists_le bound
  exact ⟨n, fun k => (hbound k).mono (hn k)⟩

end Cslib.OracleComp

end
