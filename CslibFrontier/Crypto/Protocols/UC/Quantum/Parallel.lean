/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.MachineEquivalence
import CslibFrontier.Crypto.Protocols.UC.Quantum.Worlds

/-!
# Independent closed machines on a sum of quantum ports

A caller queries either machine by tagging its port. It can reuse the same lent wires across
calls and entangle them with a reference. Only the selected machine updates its classical state.
Each machine has a separate private register.

## Main definitions

* `QMachine.Parallel.pair` gives a caller access to both machines.
* `QMachine.Parallel.keepLeft` and `QMachine.Parallel.keepRight` implement one side and
  forward calls to the other.

## Main results

* `QMachine.Parallel.keepLeft_run` and `QMachine.Parallel.keepRight_run` express the pair as a
  sequential composition in either order.
* `QMachine.Parallel.congr` permits independent replacement of both machines by run-equivalent
  implementations.
* `QMachine.Parallel.isBounded_of_bounds` counts both samplers at initialization and
  just the selected handler at each activation.
-/

public section

namespace Cslib.Crypto.Protocols.UC.Quantum.QMachine.Parallel

open Cslib.Quantum

variable {OA OB ιA ιB : Type} {LA EA : ιA → Type} {LB EB : ιB → Type}

/-- A quantum machine exposing only the specified ports to a caller. -/
abbrev Closed (O : Type) {ι : Type} (L E : ι → Type) :=
  QMachine O (fun _ : Empty => Empty) OracleSpec.empty L E

/-- Embed the right private register and the lent wires into a paired activation. -/
abbrev rightWires (A B L : Type) : B ⊕ L ↪ (A ⊕ B) ⊕ L :=
  innerWires (Function.Embedding.refl _) Function.Embedding.inr

/-- Each call runs the selected machine on its own private register and all wires lent to that
call. The other classical state is preserved, including when the handler measures a register. -/
@[expose] def pair (A : Closed OA LA EA) (B : Closed OB LB EB) :
    Closed (OA ⊕ OB) (Sum.elim LA LB) (EA ⊕ₒ EB) where
  State := A.State × B.State
  init := do
    let b ← B.init
    let a ← A.init
    return (a, b)
  handle
    | .inl q => fun s => (fun x => (x.1, x.2, s.2)) <$>
      ProbOracleComp.simulate (wireMap compWires) ((A.handle q).run s.1)
    | .inr q => fun s => (fun x => (x.1, s.1, x.2)) <$>
      ProbOracleComp.simulate (wireMap (rightWires OA OB (LB q))) ((B.handle q).run s.2)

/-- Keep the left machine and forward calls addressed to the right machine. -/
@[expose] def keepLeft (A : Closed OA LA EA) (LB EB : ιB → Type) :
    QMachine OA LB EB (Sum.elim LA LB) (EA ⊕ₒ EB) where
  State := A.State
  init := A.init
  handle
    | .inl q => fun s => ProbOracleComp.simulate (deviceAt (Function.Embedding.refl _))
      ((A.handle q).run s)
    | .inr q => StateT.lift (ProbOracleComp.query (spec := QPorts (OA ⊕ LB q) LB EB)
      (.inr ⟨q, Function.Embedding.inr⟩))

/-- Keep the right machine and forward calls addressed to the left machine. -/
@[expose] def keepRight (B : Closed OB LB EB) (LA EA : ιA → Type) :
    QMachine OB LA EA (Sum.elim LA LB) (EA ⊕ₒ EB) where
  State := B.State
  init := B.init
  handle
    | .inr q => fun s => ProbOracleComp.simulate (deviceAt (Function.Embedding.refl _))
      ((B.handle q).run s)
    | .inl q => StateT.lift (ProbOracleComp.query (spec := QPorts (OB ⊕ LA q) LA EA)
      (.inr ⟨q, Function.Embedding.inr⟩))

/-- Running a closed device program in the outer machine leaves an untouched inner backend at
its original state. The quantum evolution on the outer and lent registers is preserved. -/
theorem below_deviceAt (B : Closed OB LB EB) (L : Type) {β : Type}
    (p : ProbOracleComp (QPorts (OA ⊕ L) (fun _ : Empty => Empty) OracleSpec.empty) β)
    (b : B.State) :
    (B.below OA (Function.Embedding.refl ((OA ⊕ OB) ⊕ L))).runFrom
        (ProbOracleComp.simulate (deviceAt (Function.Embedding.refl _)) p) b =
      (fun v => (v, b)) <$> ProbOracleComp.simulate (wireMap compWires) p := by
  induction p using ProbOracleComp.induction with
  | pure v => simp
  | sample_bind n k ih =>
    simp only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample, Machine.runFrom_bind,
      Machine.runFrom_sample, bind_map_left, map_bind, ih]
  | query_bind q k ih =>
    rcases q with op | ⟨i, _⟩
    · simp only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query, Machine.runFrom_bind,
        deviceAt, Machine.runFrom_query, StateT.run_lift, bind_assoc, pure_bind, map_bind, ih,
        wireMap_inl]
      rfl
    · exact i.elim

/-- A forwarded call uses the inner register and the lent wires, preserving the outer state. -/
theorem below_forward (B : Closed OB LB EB) (q : ιB) {σ : Type} (a : σ) (b : B.State) :
    (B.below OA (Function.Embedding.refl ((OA ⊕ OB) ⊕ LB q))).runFrom
        ((StateT.lift (ProbOracleComp.query (spec := QPorts (OA ⊕ LB q) LB EB)
          (.inr ⟨q, Function.Embedding.inr⟩)) : StateT σ _ _).run a) b =
      (fun x => ((x.1, a), x.2)) <$>
        ProbOracleComp.simulate (wireMap (rightWires OA OB (LB q))) ((B.handle q).run b) := by
  simp only [StateT.run_lift, bind_pure_comp, Machine.runFrom_map, Machine.runFrom_query]
  rfl

/-- Activations of the left-first composition, including forwarded reads with dependent replies. -/
theorem keepLeft_handle (A : Closed OA LA EA) (B : Closed OB LB EB)
    (q : ιA ⊕ ιB) (a : A.State) (b : B.State) :
    (((keepLeft A LB EB).comp B).handle q).run (a, b) = ((pair A B).handle q).run (a, b) := by
  rw [QMachine.comp_handle_run_below (keepLeft A LB EB) B q (a, b)]
  cases q with
  | inl q =>
    change Equiv.prodAssoc _ _ _ <$> (B.below OA _).runFrom
      (ProbOracleComp.simulate (deviceAt (Function.Embedding.refl _)) ((A.handle q).run a)) b = _
    refine (congrArg (fun p => Equiv.prodAssoc _ _ _ <$> p)
      (below_deviceAt B (LA q) ((A.handle q).run a) b)).trans ?_
    rw [Functor.map_map]
    rfl
  | inr q =>
    change Equiv.prodAssoc _ _ _ <$> (B.below OA _).runFrom
      ((StateT.lift (ProbOracleComp.query (spec := QPorts (OA ⊕ LB q) LB EB)
        (.inr ⟨q, Function.Embedding.inr⟩)) : StateT A.State _ _).run a) b = _
    refine (congrArg (fun p => Equiv.prodAssoc _ _ _ <$> p)
      (below_forward (OA := OA) B q a b)).trans ?_
    rw [Functor.map_map]
    rfl

/-- The parallel oracle is ordinary sequential composition with the right machine underneath. -/
theorem keepLeft_run [Wires OA] [Wires OB] (A : Closed OA LA EA) (B : Closed OB LB EB) :
    RunEq ((keepLeft A LB EB).comp B) (pair A B) := by
  intro W Ref α _ _ _ Z ρ
  refine QMachine.run_eq_of_map ((keepLeft A LB EB).comp B) (pair A B) id ?_ ?_ Z ρ
  · exact (PMF.map_id _).symm
  · intro q s
    change id <$> _ = _
    rw [id_map]
    exact keepLeft_handle A B q s.1 s.2

private theorem swap_handle {L β V σ X Y : Type}
    (p : ProbOracleComp (QPorts V (fun _ : Empty => Empty) OracleSpec.empty) (β × σ))
    (put : σ → X × Y)
    (fromWires : V ↪ (OB ⊕ OA) ⊕ L) (toWires : V ↪ (OA ⊕ OB) ⊕ L)
    (h : fromWires.trans (Equiv.sumCongr (Equiv.sumComm OB OA) (Equiv.refl L)).toEmbedding =
      toWires) :
    (fun x => (x.1, Prod.swap x.2)) <$> ProbOracleComp.simulate
        (wireMap (Equiv.sumCongr (Equiv.sumComm OB OA) (Equiv.refl L)).toEmbedding)
        ((fun x => (x.1, put x.2)) <$> ProbOracleComp.simulate (wireMap fromWires) p) =
      (fun x => (x.1, Prod.swap (put x.2))) <$> ProbOracleComp.simulate (wireMap toWires) p := by
  rw [ProbOracleComp.simulate_map, simulate_wireMap_wireMap, Functor.map_map, h]

/-- The left backend can also be placed underneath the right machine. Only the private registers
are permuted. The external register, reference and every port's lending are preserved. -/
theorem keepRight_run [Wires OA] [Wires OB] (A : Closed OA LA EA) (B : Closed OB LB EB) :
    RunEq ((keepRight B LA EA).comp A) (pair A B) := by
  apply runEq_of_place (M := (keepRight B LA EA).comp A) (N := pair A B)
    (Equiv.sumComm OB OA) Prod.swap
  · simp only [pair, keepRight, QMachine.comp, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.map_bind, PMF.pure_map]
    exact PMF.bind_comm _ _ _
  · intro q st
    rcases st with ⟨b, a⟩
    have swapped (q : ιB ⊕ ιA) := congrArg (fun p => (fun x : (EB ⊕ₒ EA) q × B.State × A.State =>
      (x.1, Prod.swap x.2)) <$> ProbOracleComp.simulate
        (wireMap (Equiv.sumCongr (Equiv.sumComm OB OA)
          (Equiv.refl (Sum.elim LB LA q))).toEmbedding) p) (keepLeft_handle B A q b a)
    cases q with
    | inl q =>
      refine (swapped (.inr q)).trans ?_
      exact swap_handle ((A.handle q).run a) (fun s => (b, s))
        (rightWires OB OA (LA q)) compWires (by ext x; cases x <;> rfl)
    | inr q =>
      refine (swapped (.inl q)).trans ?_
      exact swap_handle ((B.handle q).run b) (fun s => (s, a))
        compWires (rightWires OA OB (LB q)) (by ext x; cases x <;> rfl)

/-- Either backend can be replaced independently in an arbitrary caller, also across changes to
the private register dimensions. Adaptive calls may reuse or overlap their lent wires. -/
theorem congr {OA' OB' : Type} [Wires OA] [Wires OA'] [Wires OB] [Wires OB']
    {A : Closed OA LA EA} {A' : Closed OA' LA EA} {B : Closed OB LB EB} {B' : Closed OB' LB EB}
    (hA : RunEq A A') (hB : RunEq B B') : RunEq (pair A B) (pair A' B') := by
  intro W Ref α _ _ _ Z ρ
  exact (keepRight_run A B Z ρ).symm.trans <|
    (RunEq.comp hA (keepRight B LA EA) Z ρ).trans <|
    (keepRight_run A' B Z ρ).trans <|
    (keepLeft_run A' B Z ρ).symm.trans <|
    (RunEq.comp hB (keepLeft A' LB EB) Z ρ).trans (keepLeft_run A' B' Z ρ)

section Budgets

open OracleComp (IsCostBounded IsQueryBounded)

variable {A : Closed OA LA EA} {B : Closed OB LB EB}

/-- Initializing the two independent classical states pays for both samplers. -/
theorem init_bound {m n : ℕ} (a : IsQueryBounded A.init m) (b : IsQueryBounded B.init n) :
    IsQueryBounded (pair A B).init (m + n) := by
  rw [Nat.add_comm]
  exact b.bind (m := m) fun _ => a.bind (m := 0) fun _ => IsCostBounded.pure _ _

/-- A left activation has its original bound, including private samples and device operations. -/
theorem left_bound (q : ιA) (a : A.State) (b : B.State) {m : ℕ}
    (h : IsQueryBounded ((A.handle q).run a) m) :
    IsQueryBounded (((pair A B).handle (.inl q)).run (a, b)) m :=
  (OracleComp.isCostBounded_map_iff _ _ _).mpr
    (ProbOracleComp.isQueryBounded_simulate_withSamples (isQueryBounded_wireMap_call _) h)

/-- A right activation pays for its selected handler. -/
theorem right_bound (q : ιB) (a : A.State) (b : B.State) {m : ℕ}
    (h : IsQueryBounded ((B.handle q).run b) m) :
    IsQueryBounded (((pair A B).handle (.inr q)).run (a, b)) m :=
  (OracleComp.isCostBounded_map_iff _ _ _).mpr
    (ProbOracleComp.isQueryBounded_simulate_withSamples (isQueryBounded_wireMap_call _) h)

/-- A common budget covers the sum of the initialization costs and either handler's bound.
In particular, a pure initialization contributes no queries. -/
theorem isBounded_of_bounds {a₀ b₀ m n : ℕ}
    (a : IsQueryBounded A.init a₀) (b : IsQueryBounded B.init b₀)
    (left : ∀ q s, IsQueryBounded ((A.handle q).run s) m)
    (right : ∀ q s, IsQueryBounded ((B.handle q).run s) n) :
    (pair A B).IsBounded (max (a₀ + b₀) (max m n)) := by
  refine ⟨(init_bound a b).mono (le_max_left _ _), ?_⟩
  rintro (q | q) ⟨s, t⟩
  · exact (left_bound q s t (left _ _)).mono (by omega)
  · exact (right_bound q s t (right _ _)).mono (by omega)

/-- For two machines each having a common initialization and activation bound, the sum suffices. -/
theorem isBounded {m n : ℕ} (a : A.IsBounded m) (b : B.IsBounded n) :
    (pair A B).IsBounded (m + n) :=
  (isBounded_of_bounds a.1 b.1 a.2 b.2).mono (by omega)

end Budgets
end Cslib.Crypto.Protocols.UC.Quantum.QMachine.Parallel
