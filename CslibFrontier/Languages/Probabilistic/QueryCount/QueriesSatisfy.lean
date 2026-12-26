/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Languages.Probabilistic.QueryCount.Support

/-!
# Query-predicate combinators for `OracleComp`

Provides conjunction and bind-inversion helpers for `Cslib.OracleComp.QueriesSatisfy` in a
low-fan-in submodule outside `QueryCount` and `QueryCount.Support`.

## Main results

* `Cslib.OracleComp.QueriesSatisfy.and`: conjunction of two query predicates along a program.
* `Cslib.OracleComp.QueriesSatisfy.bind_iff`: characterization of `QueriesSatisfy p (m >>= g)`.
-/

public section

namespace Cslib.OracleComp.QueriesSatisfy

universe u v

variable {ι : Type u} {spec : OracleSpec.{u, v} ι} {α β : Type v}

/-- Every call of `program` satisfies `fun x => p x ∧ q x` when every call satisfies `p` and every
call satisfies `q`. -/
theorem and {p q : ι → Prop} {program : OracleComp spec α}
    (hp : QueriesSatisfy p program) (hq : QueriesSatisfy q program) :
    QueriesSatisfy (fun x => p x ∧ q x) program := by
  induction program with
  | pure a => exact pure a
  | liftBind x cont ih =>
    rw [liftBind_iff] at hp hq ⊢
    exact ⟨⟨hp.1, hq.1⟩, fun r => ih r (hp.2 r) (hq.2 r)⟩

/-- `m >>= g` satisfies `p` on every call iff `m` satisfies `p` and every continuation `g a` on
`m.support` satisfies `p`. -/
theorem bind_iff {p : ι → Prop} {m : OracleComp spec α} {g : α → OracleComp spec β} :
    QueriesSatisfy p (m >>= g) ↔ QueriesSatisfy p m ∧ ∀ a ∈ m.support, QueriesSatisfy p (g a) := by
  refine ⟨fun h => ?_, fun ⟨hm, hg⟩ => IsCostBounded.bind_on_support hm hg⟩
  induction m with
  | pure a => exact ⟨pure a, fun _ ha => by simpa [OracleComp.support] using ha ▸ h⟩
  | liftBind q cont ih =>
    have hstep := liftBind_iff.mp h
    refine ⟨liftBind_iff.mpr ⟨hstep.1, fun x => (ih x (hstep.2 x)).1⟩, fun a ha => ?_⟩
    obtain ⟨x, -, hxa⟩ := mem_supportWith_bind_iff.mp
      (show a ∈ (OracleComp.query q >>= cont).support from ha)
    exact (ih x (hstep.2 x)).2 a hxa

end Cslib.OracleComp.QueriesSatisfy
