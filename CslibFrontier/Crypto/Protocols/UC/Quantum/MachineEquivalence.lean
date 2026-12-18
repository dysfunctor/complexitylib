/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.Machine
import CslibFrontier.Crypto.Protocols.UC.Quantum.Worlds
import CslibFrontier.Crypto.Protocols.UC.Machine.Simulate

/-!
# Equality of runs for closed quantum machines

A caller may make adaptive calls, lend wires, and share an arbitrary state with a reference.

## Main definitions

* `QMachine.RunEq` compares the output laws of two machines for every such caller.
  The private registers can have different dimensions.
* `QMachine.place` relabels the private wires of a closed machine by a bijection.

## Main results

* `QMachine.RunEq.comp` preserves equality of runs under an outer machine.
* `QMachine.place_run` proves that relabeling private wires preserves each run.
* `QMachine.runEq_of_place` also transports the classical state under a map that respects
  initialization and each handler.
-/

public section

namespace Cslib.Crypto.Protocols.UC.Quantum

open Cslib.Quantum

/-- Give a closed handler access to its private and lent wires in a larger machine. -/
@[expose] def deviceAt {ι U W : Type} {L E : ι → Type} (e : U ↪ W) :
    (q : QOp U ⊕ (Σ i : Empty, (fun _ : Empty => Empty) i ↪ U)) →
      ProbOracleComp (QPorts W L E) ((QPorts U (fun _ : Empty => Empty) OracleSpec.empty) q)
  | .inl op => ProbOracleComp.query (spec := QPorts W L E) (.inl (op.map e))
  | .inr ⟨i, _⟩ => i.elim

namespace QMachine

/-- Two closed machines give the same output law for every caller, reference and initial state.
Their private registers may have different dimensions. -/
@[expose] def RunEq {ι O O' : Type} {L S : ι → Type} [Wires O] [Wires O']
    (M : QMachine O (fun _ : Empty => Empty) OracleSpec.empty L S)
    (N : QMachine O' (fun _ : Empty => Empty) OracleSpec.empty L S) : Prop :=
  ∀ {W Ref α : Type} [Wires W] [Fintype Ref] [DecidableEq Ref]
    (Z : ProbOracleComp (QPorts W L S) α) (ρ : DeviceState (Wires.card W) Ref Unit),
    M.run Z ρ = N.run Z ρ

/-- An outer machine can be placed in front of equal backends with different registers. -/
theorem RunEq.comp {ι ι' OA O O' : Type} {L S : ι → Type} {LE E : ι' → Type}
    [Wires OA] [Wires O] [Wires O']
    {M : QMachine O (fun _ : Empty => Empty) OracleSpec.empty L S}
    {N : QMachine O' (fun _ : Empty => Empty) OracleSpec.empty L S}
    (h : RunEq M N) (A : QMachine OA L S LE E) : RunEq (A.comp M) (A.comp N) := by
  intro W Ref α _ _ _ Z ρ
  rw [QMachine.run_comp, QMachine.run_comp]
  exact h _ _

variable {O O' ι : Type} {L S : ι → Type}

/-- Place a closed machine's public-call handlers on an equivalent private register. -/
@[expose] def place (M : QMachine O (fun _ : Empty => Empty) OracleSpec.empty L S) (e : O ≃ O') :
    QMachine O' (fun _ : Empty => Empty) OracleSpec.empty L S where
  State := M.State
  init := M.init
  handle q s := ProbOracleComp.simulate
    (wireMap (Equiv.sumCongr e (Equiv.refl (L q))).toEmbedding) ((M.handle q).run s)

/-- A relabelling of the private wires preserves the initialization and every hosted run. -/
theorem place_run (M : QMachine O (fun _ : Empty => Empty) OracleSpec.empty L S)
    [Wires O] [Wires O'] (e : O ≃ O') : RunEq (place M e) M := by
  intro W Ref α _ _ _ Z ρ
  let F := Equiv.sumCongr (Equiv.refl W) e
  have linked : ((place M e).host W).link Z =
      ProbOracleComp.simulate (wireMap F.toEmbedding) ((M.host W).link Z) := by
    refine Machine.link_simulate ((place M e).host W) (M.host W) id (wireMap F.toEmbedding) ?_ ?_ Z
    · simp [place, QMachine.host]
    · intro q s
      refine Eq.trans ?_ (id_map _).symm
      rcases q with op | ⟨q, f⟩
      · rfl
      · simp only [place, StateT.run, simulate_wireMap_wireMap]
        congr 2
        ext x
        cases x <;> rfl
  unfold QMachine.run
  rw [linked, ← relabelState_zeroExtend F (fun _ => rfl) ρ]
  apply runWith_closedHandler_wireMap_fst

/-- A state map and a wire permutation can be used together to compare closed machines. -/
theorem runEq_of_place {M : QMachine O (fun _ : Empty => Empty) OracleSpec.empty L S}
    {N : QMachine O' (fun _ : Empty => Empty) OracleSpec.empty L S}
    [Wires O] [Wires O'] (e : O ≃ O') (f : M.State → N.State)
    (init : N.init.eval = M.init.eval.map f)
    (step : ∀ q s, (fun x => (x.1, f x.2)) <$> ((place M e).handle q).run s =
      (N.handle q).run (f s)) : RunEq M N := by
  intro W Ref α _ _ _ Z ρ
  exact ((place_run M e Z ρ).symm).trans
    (QMachine.run_eq_of_map (place M e) N f init step Z ρ)

end QMachine
end Cslib.Crypto.Protocols.UC.Quantum
