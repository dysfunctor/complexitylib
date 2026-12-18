/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.Security
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Languages.Probabilistic.UntilBad.Flag
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.PMF.Pointwise
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.SuppCases

/-!
# Worlds and hybrid arguments for quantum UC

A hybrid proof against the quantum UC execution of
`CslibFrontier.Crypto.Protocols.UC.Quantum.Execution` is a chain of *worlds*: closed quantum
machines that export the environment's interface (`QWorld`). The real world is the closed system
`qExecMachine π A κ C`, the ideal world is `qExecMachine φ S κ C` (`execWorld`), and every hybrid is
another closed machine with the same interface. A step bounds the advantage of an environment in
telling two worlds apart (`QWorld.dist`), and the steps add up along the chain
(`QWorld.dist_le_sum`). The advantage of the execution is the distance of its two worlds
(`qAdvantage_eq_dist`).

The steps are about cslib's quantum machines and their `QMachine.run`; no other execution model is
introduced.

* **Exact steps.** Two worlds with the same register give every program the same law when the
  state of one is a function of the state of the other (`QMachine.run_eq_of_map`), when their states
  are related by a relation that their activations preserve (`QMachine.run_eq_of_rel`, from
  `Machine.runFrom_intertwine` on the hosted machines), or when the state of one is a kernel image
  of the state of the other (`QMachine.run_eq_of_kernel`, the twin of
  `Machine.eval_run_eq_of_kernel`).
  The last one moves a private coin from the initial state to its first use. Its step hypothesis
  is observational: the activations agree when run against every stateful oracle, which is closed
  under renaming the wires (`ProbOracleComp.runWith_simulate`). An exact step on an inner
  machine is an exact step on every composition around it (`QMachine.run_comp_congr`).
* **Identical until bad.** `QMachine.runState` runs a program and keeps the closed machine's final
  state. Two worlds on one state whose activations agree, as programs, until a bad state, and in
  which bad states are absorbing (`QMachine.IdenticalUntilBad`), are told apart with advantage at
  most the probability that the first world ends in a bad state
  (`QMachine.advantage_run_le_of_identicalUntilBad`), as
  `OracleComp.IdenticalUntilBad.advantage_le`.
* **Innermost machines.** An inner machine of a protocol, such as a functionality the protocol
  calls, runs as the innermost machine of the execution (`qExecMachine_comp_run`) and of subroutine
  replacement (`QProtocol.compose_comp_run`, `qExecMachine_compose_comp_run`). This is the form in
  which a hardness game inside a protocol is reached (`QGame.adv_linkWith`).

## Main definitions

* `QMachine.closedCall`: the hosted machine and the joint device answering one call.
* `QWorld`, `QWorld.dist`: worlds of an interface, and the advantage of an environment in telling
  two apart.
* `execWorld`: the closed system of the UC execution as a world.
* `QMachine.runState`: running a program against a closed machine, keeping its final state.
* `QMachine.IdenticalUntilBad`: two activation families that agree until a bad state.

## Main results

* `QMachine.run_eq_closedCall`, `QMachine.runState_eq_closedCall`: evaluation by iterating
  the closed handler, with or without the final machine state.
* `QMachine.closedCall_inl`, `QMachine.closedCall_inr`: the device and port cases of that handler.
* `QWorld.dist_self`, `QWorld.dist_comm`, `QWorld.dist_triangle`, `QWorld.dist_le_sum`,
  `QWorld.dist_congr`: the distance of worlds, and the hybrid argument.
* `QMachine.run_eq_map_runState`: `run` forgets the final state of `runState`.
* `QMachine.run_eq_of_map`, `QMachine.run_eq_of_rel`, `QMachine.run_eq_of_kernel`: exact steps.
* `QMachine.run_comp_congr`: exact steps under composition.
* `QMachine.advantage_run_le_of_identicalUntilBad`: the difference lemma for worlds.
* `qExecMachine_comp_run`, `QProtocol.compose_comp_run`, `qExecMachine_compose_run`,
  `qExecMachine_compose_comp_run`: an inner machine of a protocol or of a subroutine is the
  innermost machine of the execution.
-/

public section

namespace Cslib.Crypto.Protocols.UC.Quantum

open Cslib.Quantum
open scoped NNReal

/-! ### Worlds -/

/-- A world of the interface `S`, whose calls of `s` lend `L κ s` wires: for every security
parameter, a closed quantum machine with register `O κ`, exporting `S`. The closed system of the UC
execution is a world (`execWorld`), and so is every hybrid of a proof about it; the worlds of a
hardness game are worlds of the game's interface (`QGame`). -/
structure QWorld {ι : Type} (L : ℕ → ι → Type) (S : ι → Type) : Type 1 where
  /-- The register at each security parameter. -/
  O : ℕ → Type
  /-- The positions of its wires. -/
  [wires : ∀ κ, Wires (O κ)]
  /-- The closed machine at each security parameter. -/
  machine : (κ : ℕ) → QMachine (O κ) (fun _ : Empty => Empty) OracleSpec.empty (L κ) S

attribute [instance] QWorld.wires

namespace QWorld

variable {ι : Type} {L : ℕ → ι → Type} {S : ι → Type}

instance : CoeFun (QWorld L S)
    (fun W => (κ : ℕ) → QMachine (W.O κ) (fun _ : Empty => Empty) OracleSpec.empty (L κ) S) :=
  ⟨QWorld.machine⟩

/-- The advantage of the environment `Z` in telling the world `W` from the world `W'`, at security
parameter `κ` and input `z`: `Z`'s program run against each world, from `Z`'s initial state, with
the world's register in `|0⟩`. -/
@[expose] noncomputable def dist (W W' : QWorld L S) (Z : QEnvironmentOn L S) (κ : ℕ)
    (z : List Bool) : ℝ≥0 :=
  Game.advantage ((W κ).run (Z κ z) (Z.init κ z)) ((W' κ).run (Z κ z) (Z.init κ z))

variable (Z : QEnvironmentOn L S) (κ : ℕ) (z : List Bool)

/-- A world cannot be told from itself. -/
@[simp] theorem dist_self (W : QWorld L S) : W.dist W Z κ z = 0 :=
  Game.advantage_self _

/-- The distance of worlds is symmetric. -/
theorem dist_comm (W W' : QWorld L S) : W.dist W' Z κ z = W'.dist W Z κ z :=
  Game.advantage_comm _ _

/-- The triangle inequality through an intermediate world. -/
theorem dist_triangle (W₁ W₂ W₃ : QWorld L S) :
    W₁.dist W₃ Z κ z ≤ W₁.dist W₂ Z κ z + W₂.dist W₃ Z κ z :=
  Game.advantage_triangle _ _ _

/-- **The hybrid argument**: along a chain of worlds `W 0, …, W k`, the distance from the first to
the last is at most the sum of the distances of consecutive worlds. -/
theorem dist_le_sum {k : ℕ} (W : Fin (k + 1) → QWorld L S) :
    (W 0).dist (W (Fin.last k)) Z κ z ≤ ∑ i : Fin k, (W i.castSucc).dist (W i.succ) Z κ z := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    refine (dist_triangle Z κ z _ (W (Fin.last k).castSucc) _).trans (add_le_add ?_ ?_)
    · exact ih fun i => W i.castSucc
    · rw [Fin.succ_last]

/-- Replacing each world by one that gives the environment's program the same law keeps the
distance: it depends on the worlds only through their runs. -/
theorem dist_congr {W₁ W₁' W₂ W₂' : QWorld L S}
    (h₁ : (W₁ κ).run (Z κ z) (Z.init κ z) = (W₁' κ).run (Z κ z) (Z.init κ z))
    (h₂ : (W₂ κ).run (Z κ z) (Z.init κ z) = (W₂' κ).run (Z κ z) (Z.init κ z)) :
    W₁.dist W₂ Z κ z = W₁'.dist W₂' Z κ z := by
  rw [dist, dist, h₁, h₂]

end QWorld

section Exec

variable {n : ℕ} {In Out NetQ NetR NetQ₁ NetR₁ NetQ₂ NetR₂ AdvQ AdvR : Type} {O O₁ O₂ : ℕ → Type}
  [∀ κ, Wires (O κ)] [∀ κ, Wires (O₁ κ)] [∀ κ, Wires (O₂ κ)] {LP : ℕ → Fin n × In → Type}
  {LN : ℕ → NetQ → Type} {LN₁ : ℕ → NetQ₁ → Type} {LN₂ : ℕ → NetQ₂ → Type}
  {LAdv : ℕ → AdvQ → Type}

/-- The closed system of the UC execution of the protocol `π` with the adversary `A` and the
corrupted parties `C`, as a world of the environment's interface: `qExecMachine π A κ C`, whose
register is the adversary's beside the protocol's. -/
@[expose] def execWorld (π : QProtocol n In Out NetQ NetR O LP LN)
    (A : QExecAdversary n In Out NetQ NetR AdvQ AdvR LP LN LAdv) (C : Finset (Fin n)) :
    QWorld (fun κ => Sum.elim (LP κ) (LAdv κ)) (execSpec n In Out AdvQ AdvR) where
  O κ := A.Reg κ ⊕ O κ
  wires _ := inferInstance
  machine κ := qExecMachine π A κ C

/-- **The advantage of the execution is the distance of its worlds.** -/
theorem qAdvantage_eq_dist (π : QProtocol n In Out NetQ₁ NetR₁ O₁ LP LN₁)
    (φ : QProtocol n In Out NetQ₂ NetR₂ O₂ LP LN₂)
    (A : QExecAdversary n In Out NetQ₁ NetR₁ AdvQ AdvR LP LN₁ LAdv)
    (S : QExecAdversary n In Out NetQ₂ NetR₂ AdvQ AdvR LP LN₂ LAdv) (C : Finset (Fin n))
    (Z : QEnvironment n In Out AdvQ AdvR LP LAdv) (κ : ℕ) (z : List Bool) :
    qAdvantage π φ A S C Z κ z = (execWorld π A C).dist (execWorld φ S C) Z κ z :=
  rfl

end Exec

/-! ### Running with the final state -/

variable {O : Type} {ιE : Type} {LE : ιE → Type} {E : ιE → Type} {α : Type}

namespace QMachine

/-- One call of a program with wires `WZ` against a closed machine, with the device closed: the
hosted activation run against the device of the joint register `WZ ⊕ O`, as a stateful oracle on
the joint state of the machine and the register. -/
@[expose] noncomputable def closedCall
    (M : QMachine O (fun _ : Empty => Empty) OracleSpec.empty LE E) (WZ : Type) [Wires WZ]
    [Wires O] (Ref : Type) [Fintype Ref] [DecidableEq Ref] :
    (q : QOp WZ ⊕ (Σ i : ιE, LE i ↪ WZ)) →
      StateT (M.State × DeviceState (Wires.card (WZ ⊕ O)) Ref Unit) PMF ((QPorts WZ LE E) q) :=
  fun q st => (ProbOracleComp.runWith (closedHandler (WZ ⊕ O)) (((M.host WZ).handle q).run st.1)
    st.2).map fun ⟨⟨a, b⟩, c⟩ => (a, b, c)

variable {WZ : Type} [Wires WZ] [Wires O] {Ref : Type} [Fintype Ref] [DecidableEq Ref]

/-- Run a program with wires `WZ` against a closed machine, as `QMachine.run`, and keep the
machine's final state: the joint law of the program's output and the machine's final state. -/
@[expose] noncomputable def runState
    (M : QMachine O (fun _ : Empty => Empty) OracleSpec.empty LE E)
    (Z : ProbOracleComp (QPorts WZ LE E) α) (ρ : DeviceState (Wires.card WZ) Ref Unit) :
    PMF (α × M.State) :=
  (ProbOracleComp.runWith (closedHandler (WZ ⊕ O))
    (ProbOracleComp.sample M.init >>= fun s => (M.host WZ).runFrom Z s)
    (zeroExtend ρ (Wires.card O))).map Prod.fst

/-- **`run` forgets the final state of `runState`.** -/
theorem run_eq_map_runState (M : QMachine O (fun _ : Empty => Empty) OracleSpec.empty LE E)
    (Z : ProbOracleComp (QPorts WZ LE E) α) (ρ : DeviceState (Wires.card WZ) Ref Unit) :
    M.run Z ρ = (M.runState Z ρ).map Prod.fst := by
  have hlink : (M.host WZ).link Z = Prod.fst <$>
      (ProbOracleComp.sample M.init >>= fun s => (M.host WZ).runFrom Z s) :=
    (map_bind _ _ _).symm
  rw [QMachine.run, QMachine.runState, hlink, ProbOracleComp.runWith_map, PMF.map_comp,
    PMF.map_comp]
  rfl

/-- **`runState` is a run against the closed calls**, from the machine's initial state. -/
theorem runState_eq_closedCall
    (M : QMachine O (fun _ : Empty => Empty) OracleSpec.empty LE E)
    (Z : ProbOracleComp (QPorts WZ LE E) α) (ρ : DeviceState (Wires.card WZ) Ref Unit) :
    M.runState Z ρ = M.init.eval.bind fun s =>
      (ProbOracleComp.runWith (closedCall M WZ Ref) Z (s, zeroExtend ρ (Wires.card O))).map
        fun ⟨reply, state, _⟩ => (reply, state) := by
  rw [QMachine.runState, ProbOracleComp.runWith_sample_bind, PMF.map_bind]
  refine congrArg _ (funext fun s => ?_)
  refine (congrArg (PMF.map Prod.fst) (ProbOracleComp.runWith_run_interpret
    ((M.host WZ).handle) (closedHandler (WZ ⊕ O)) Z s (zeroExtend ρ (Wires.card O)))).trans ?_
  rw [PMF.map_comp]
  rfl

/-- **`run` is a run against the closed calls**, from the machine's initial state. -/
theorem run_eq_closedCall
    (M : QMachine O (fun _ : Empty => Empty) OracleSpec.empty LE E)
    (Z : ProbOracleComp (QPorts WZ LE E) α) (ρ : DeviceState (Wires.card WZ) Ref Unit) :
    M.run Z ρ = M.init.eval.bind fun s =>
      (ProbOracleComp.runWith (closedCall M WZ Ref) Z (s, zeroExtend ρ (Wires.card O))).map
        Prod.fst := by
  rw [run_eq_map_runState, runState_eq_closedCall, PMF.map_bind]
  simp only [PMF.map_comp]
  rfl

/-- A device call of the program passes through the closed call, leaving the machine's state. -/
theorem closedCall_inl
    (M : QMachine O (fun _ : Empty => Empty) OracleSpec.empty LE E) (op : QOp WZ)
    (st : M.State × DeviceState (Wires.card (WZ ⊕ O)) Ref Unit) :
    closedCall M WZ Ref (.inl op) st =
      (closedHandler (WZ ⊕ O) (.inl (op.map Function.Embedding.inl)) st.2).map
        fun x => (x.1, st.1, x.2) := by
  change PMF.map _ (ProbOracleComp.runWith _ (((M.host WZ).handle (.inl op)).run st.1) st.2) = _
  rw [host_handle_inl, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, PMF.map_comp]
  rfl

/-- A call lending `e` runs the activation, renamed by `resolve e`, against the closed device. -/
theorem closedCall_inr
    (M : QMachine O (fun _ : Empty => Empty) OracleSpec.empty LE E) (i : ιE) (e : LE i ↪ WZ)
    (st : M.State × DeviceState (Wires.card (WZ ⊕ O)) Ref Unit) :
    closedCall M WZ Ref (.inr ⟨i, e⟩) st =
      (ProbOracleComp.runWith (closedHandler (WZ ⊕ O))
        (ProbOracleComp.simulate (wireMap (resolve e)) ((M.handle i).run st.1)) st.2).map
        fun ⟨⟨reply, state⟩, device⟩ => (reply, state, device) :=
  rfl

/-! ### Exact steps -/

/-- **Kernel intertwining for worlds**, the quantum twin of `Machine.eval_run_eq_of_kernel`. Let `μ`
send each state of `M₂` to a distribution over states of `M₁`. Suppose that from every state `s` of
`M₂` satisfying `Inv`, drawing a state of `M₁` from `μ s` and running its activation has, against
every stateful oracle answering the device calls, the law of running the activation of `M₂` and
then drawing from `μ` at the new state (`step`); that activations of `M₂` preserve `Inv`
(`keep`); and that `μ` carries the initial law of `M₂` to that of `M₁` (`init`). Then every program
run against the two machines has the same law.

The step hypothesis is observational, as the activations act on a device and cannot be closed by
themselves: it quantifies over every oracle and its state, so it holds below every caller.
This permits sampling a private coin at its first use instead of at `init`.
That is sound only for coins that no device operation depends on before their first use:
a coin drawn at `init` and used, say, to choose a unitary at the first activation is drawn by the
lazy machine at that activation, and `step` must then hold there. -/
theorem run_eq_of_kernel (M₁ M₂ : QMachine O (fun _ : Empty => Empty) OracleSpec.empty LE E)
    (Inv : M₂.State → Prop) (μ : M₂.State → PMF M₁.State)
    (step : ∀ (q : ιE) (s : M₂.State), Inv s → ∀ {τ : Type}
      (oracle : (x : _) → StateT τ PMF (QPorts (O ⊕ LE q) (fun _ : Empty => Empty)
        OracleSpec.empty x)) (t : τ),
      (μ s).bind (fun s₁ => ProbOracleComp.runWith oracle ((M₁.handle q).run s₁) t) =
        (ProbOracleComp.runWith oracle ((M₂.handle q).run s) t).bind fun ((r, s'), t') =>
          (μ s').map fun s₁ => ((r, s₁), t'))
    (keep : ∀ (q : ιE) (s : M₂.State), Inv s → ∀ {τ : Type}
      (oracle : (x : _) → StateT τ PMF (QPorts (O ⊕ LE q) (fun _ : Empty => Empty)
        OracleSpec.empty x)) (t : τ),
      ∀ r s' t',
        ((r, s'), t') ∈ (ProbOracleComp.runWith oracle ((M₂.handle q).run s) t).support → Inv s')
    (init : M₁.init.eval = M₂.init.eval.bind μ) (hinit : ∀ s ∈ M₂.init.eval.support, Inv s)
    (Z : ProbOracleComp (QPorts WZ LE E) α) (ρ : DeviceState (Wires.card WZ) Ref Unit) :
    M₁.run Z ρ = M₂.run Z ρ := by
  rw [run_eq_closedCall, run_eq_closedCall (M := M₂), init, PMF.bind_bind]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun s hs => ?_
  have hsim := ProbOracleComp.runWith_simulation_of_invariant (closedCall M₂ WZ Ref)
    (closedCall M₁ WZ Ref) (fun st => (μ st.1).map (·, st.2)) (fun st => Inv st.1) ?preserve
    ?step Z (s, zeroExtend ρ (Wires.card O)) (hinit s hs)
  case preserve =>
    rintro (op | ⟨i, e⟩) ⟨s', d⟩ hs' a st' hst'
    · rw [closedCall_inl] at hst'
      supp_cases hst' with ⟨x, -, hx⟩
      rw [← hx.2]
      exact hs'
    · rw [closedCall_inr, ProbOracleComp.runWith_simulate] at hst'
      supp_cases hst' with ⟨x, hx, hxa⟩
      rw [← hxa.2]
      rcases x with ⟨⟨r, s''⟩, t'⟩
      exact keep i s' hs' _ d r s'' t' hx
  case step =>
    rintro (op | ⟨i, e⟩) ⟨s', d⟩ hs'
    · have hR : ((μ s').map (·, d)).bind (closedCall M₁ WZ Ref (.inl op)) =
          (μ s').bind fun s₁ =>
            (closedHandler (WZ ⊕ O) (.inl (op.map Function.Embedding.inl)) d).map
              fun x => (x.1, s₁, x.2) := by
        rw [PMF.bind_map]
        exact congrArg (PMF.bind (μ s')) (funext fun s₁ => closedCall_inl M₁ op (s₁, d))
      rw [hR, closedCall_inl, PMF.bind_map]
      simp only [Function.comp_def, PMF.map_comp]
      pmf_swap
    · have h₁ : (closedCall M₁ WZ Ref (.inr ⟨i, e⟩) ∘ fun s₁ => (s₁, d)) = fun s₁ =>
          (ProbOracleComp.runWith (fun x => ProbOracleComp.runWith (closedHandler (WZ ⊕ O))
            (wireMap (resolve e) x)) ((M₁.handle i).run s₁) d).map
            fun x => (x.1.1, x.1.2, x.2) :=
        funext fun s₁ => (closedCall_inr M₁ i e (s₁, d)).trans
          (by rw [ProbOracleComp.runWith_simulate])
      rw [closedCall_inr, ProbOracleComp.runWith_simulate, PMF.bind_map, PMF.bind_map, h₁,
        ← PMF.map_bind, step i s' hs' _ d, PMF.map_bind]
      refine congrArg _ (funext fun y => ?_)
      simp only [Function.comp_def, PMF.map_comp]
  calc (μ s).bind (fun s₁ => (ProbOracleComp.runWith (closedCall M₁ WZ Ref) Z
        (s₁, zeroExtend ρ (Wires.card O))).map Prod.fst)
      = (((μ s).map (·, zeroExtend ρ (Wires.card O))).bind
          (ProbOracleComp.runWith (closedCall M₁ WZ Ref) Z)).map Prod.fst := by
        rw [PMF.map_bind, PMF.bind_map]
        rfl
    _ = ((ProbOracleComp.runWith (closedCall M₂ WZ Ref) Z (s, zeroExtend ρ (Wires.card O))).bind
          fun (a, s') => ((μ s'.1).map (·, s'.2)).map (a, ·)).map Prod.fst := by
        rw [hsim]
        rfl
    _ = (ProbOracleComp.runWith (closedCall M₂ WZ Ref) Z
          (s, zeroExtend ρ (Wires.card O))).map Prod.fst := by
        rw [PMF.map_bind]
        refine (congrArg _ (funext fun x => ?_)).trans (PMF.bind_pure_comp _ _)
        rcases x with ⟨a, s'⟩
        rw [PMF.map_comp, PMF.map_comp]
        exact PMF.map_const _ _

/-- **An exact step by a map of states**: if the state of `M'` is a function `f` of the state of
`M`, `f` carries the initial law of `M` to that of `M'`, and every activation of `M'` from `f s` is
the activation of `M` from `s` with its final state mapped by `f`, then every program run against
the two machines has the same law. The special case of `run_eq_of_kernel` with a deterministic
kernel. -/
theorem run_eq_of_map (M M' : QMachine O (fun _ : Empty => Empty) OracleSpec.empty LE E)
    (f : M.State → M'.State) (hinit : M'.init.eval = M.init.eval.map f)
    (hstep : ∀ q s, (fun x => (x.1, f x.2)) <$> (M.handle q).run s = (M'.handle q).run (f s))
    (Z : ProbOracleComp (QPorts WZ LE E) α) (ρ : DeviceState (Wires.card WZ) Ref Unit) :
    M.run Z ρ = M'.run Z ρ := by
  refine (run_eq_of_kernel M' M (fun _ => True) (fun s => PMF.pure (f s))
    (fun q s _ τ oracle t => ?_) (by intros; trivial) hinit (fun _ _ => trivial) Z ρ).symm
  rw [PMF.pure_bind, ← hstep, ProbOracleComp.runWith_map]
  simp only [PMF.pure_map]
  rfl

/-- **An exact step by a relation of states**, from `Machine.runFrom_intertwine` on the hosted
machines. Let `R` relate the states of two machines with the same register. Suppose that from
related states, the two activations, with their wires placed anywhere by `g`, followed by
continuations that agree on related states, are the same program (`step`), and that the initial
laws are coupled by a law `ν` on related pairs (`init`). Then every program run against the two
machines has the same law.

A coupling of the activations as programs gives `step`: if both are maps of one program `p` with
related final states, every renaming and every pair of continuations that agree on related states
give the same program. -/
theorem run_eq_of_rel (M₁ M₂ : QMachine O (fun _ : Empty => Empty) OracleSpec.empty LE E)
    (R : M₁.State → M₂.State → Prop)
    (step : ∀ (q : ιE) (s₁ : M₁.State) (s₂ : M₂.State), R s₁ s₂ → ∀ {V β : Type}
      (g : O ⊕ LE q ↪ V)
      (k₁ : E q × M₁.State → ProbOracleComp (QPorts V (fun _ : Empty => Empty) OracleSpec.empty) β)
      (k₂ : E q × M₂.State → ProbOracleComp (QPorts V (fun _ : Empty => Empty) OracleSpec.empty) β),
      (∀ r s₁' s₂', R s₁' s₂' → k₁ (r, s₁') = k₂ (r, s₂')) →
      ProbOracleComp.simulate (wireMap g) ((M₁.handle q).run s₁) >>= k₁ =
        ProbOracleComp.simulate (wireMap g) ((M₂.handle q).run s₂) >>= k₂)
    (init : ∃ ν : PMF (M₁.State × M₂.State), (∀ x ∈ ν.support, R x.1 x.2) ∧
      M₁.init.eval = ν.map Prod.fst ∧ M₂.init.eval = ν.map Prod.snd)
    (Z : ProbOracleComp (QPorts WZ LE E) α) (ρ : DeviceState (Wires.card WZ) Ref Unit) :
    M₁.run Z ρ = M₂.run Z ρ := by
  obtain ⟨ν, hν, h₁, h₂⟩ := init
  rw [run_eq_bind, run_eq_bind, h₁, h₂, PMF.bind_map, PMF.bind_map]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun x hx => ?_
  have hrun := Machine.runFrom_intertwine (M₁.host WZ) (M₂.host WZ) (fun _ => True) R Z
    (OracleComp.QueriesSatisfy.of_forall (fun q => by cases q <;> trivial) _) x.1 x.2 (hν x hx)
    (fun y => pure y.1) (fun y => pure y.1) (fun _ _ _ _ => rfl) fun q s₁ s₂ k₁ k₂ _ hR hk => by
      rcases q with op | ⟨i, e⟩
      · rw [host_handle_inl, host_handle_inl, bind_map_left, bind_map_left]
        exact bind_congr fun a => hk a s₁ s₂ hR
      · rw [host_handle_inr, host_handle_inr]
        exact step i s₁ s₂ hR (resolve e) k₁ k₂ hk
  simp only [bind_pure_comp] at hrun
  simp only [Function.comp_apply, hrun]

/-- Replace an inner machine by another with a possibly different private register. It suffices
that the two machines agree on programs with the outer register and the given output type. -/
theorem run_comp_congr {OA OP₁ OP₂ ιJ : Type} {LJ : ιJ → Type} {J : ιJ → Type}
    [Wires OA] [Wires OP₁] [Wires OP₂] (A : QMachine OA LJ J LE E)
    {P₁ : QMachine OP₁ (fun _ : Empty => Empty) OracleSpec.empty LJ J}
    {P₂ : QMachine OP₂ (fun _ : Empty => Empty) OracleSpec.empty LJ J}
    (h : ∀ (Y : ProbOracleComp (QPorts (WZ ⊕ OA) LJ J) α)
      (σ : DeviceState (Wires.card (WZ ⊕ OA)) Ref Unit), P₁.run Y σ = P₂.run Y σ)
    (Z : ProbOracleComp (QPorts WZ LE E) α) (ρ : DeviceState (Wires.card WZ) Ref Unit) :
    (A.comp P₁).run Z ρ = (A.comp P₂).run Z ρ := by
  rw [run_comp, run_comp, h]

/-! ### Identical until bad -/

/-- Two activation families on one state `σ` agree until `bad`, as programs, as the handlers of
`OracleComp.IdenticalUntilBad` do as distributions.

* From a good state, the two activations of `q` are one program `p` that either ends in a good
  state, with the same answer for both, or hands over to continuations `b₁` and `b₂` that end in
  bad states (`agree`). The common program may act on the device; the continuations may act on it
  differently.
* From a bad state, both activations end in bad states (`absorb_first`, `absorb_second`).

Equal activations, and activations that both end in bad states, are special cases
(`IdenticalUntilBad.of_eq_or_bad`): a query flagged by the state that changes the answer, or an
extractor whose failure is recorded in the state. -/
structure IdenticalUntilBad {ιI : Type} {LI : ιI → Type} {I : ιI → Type} {σ : Type}
    (h₁ h₂ : (q : ιE) → StateT σ (ProbOracleComp (QPorts (O ⊕ LE q) LI I)) (E q))
    (bad : σ → Prop) : Prop where
  /-- From a good state, the activations are one program until a bad state. -/
  agree : ∀ q s, ¬bad s → ∃ (γ : Type)
    (p : ProbOracleComp (QPorts (O ⊕ LE q) LI I) ((E q × {t // ¬bad t}) ⊕ γ))
    (b₁ b₂ : γ → ProbOracleComp (QPorts (O ⊕ LE q) LI I) (E q × {t // bad t})),
    (h₁ q).run s = p >>= Sum.elim (fun x => pure (x.1, x.2.val))
      (fun c => (fun y => (y.1, y.2.val)) <$> b₁ c) ∧
    (h₂ q).run s = p >>= Sum.elim (fun x => pure (x.1, x.2.val))
      (fun c => (fun y => (y.1, y.2.val)) <$> b₂ c)
  /-- Bad states are absorbing for the first family. -/
  absorb_first : ∀ q s, bad s →
    ∃ b : ProbOracleComp (QPorts (O ⊕ LE q) LI I) (E q × {t // bad t}),
      (h₁ q).run s = (fun y => (y.1, y.2.val)) <$> b
  /-- Bad states are absorbing for the second family. -/
  absorb_second : ∀ q s, bad s →
    ∃ b : ProbOracleComp (QPorts (O ⊕ LE q) LI I) (E q × {t // bad t}),
      (h₂ q).run s = (fun y => (y.1, y.2.val)) <$> b

omit [Wires O] in
/-- Activations that are equal from each good state, or both end in bad states there, and that
both end in bad states from bad states, are identical until bad. -/
theorem IdenticalUntilBad.of_eq_or_bad {ιI : Type} {LI : ιI → Type} {I : ιI → Type} {σ : Type}
    {h₁ h₂ : (q : ιE) → StateT σ (ProbOracleComp (QPorts (O ⊕ LE q) LI I)) (E q)}
    {bad : σ → Prop}
    (hgood : ∀ q s, ¬bad s → (h₁ q).run s = (h₂ q).run s ∨
      ((∃ b : ProbOracleComp (QPorts (O ⊕ LE q) LI I) (E q × {t // bad t}),
          (h₁ q).run s = (fun y => (y.1, y.2.val)) <$> b) ∧
        ∃ b : ProbOracleComp (QPorts (O ⊕ LE q) LI I) (E q × {t // bad t}),
          (h₂ q).run s = (fun y => (y.1, y.2.val)) <$> b))
    (habsorb₁ : ∀ q s, bad s →
      ∃ b : ProbOracleComp (QPorts (O ⊕ LE q) LI I) (E q × {t // bad t}),
        (h₁ q).run s = (fun y => (y.1, y.2.val)) <$> b)
    (habsorb₂ : ∀ q s, bad s →
      ∃ b : ProbOracleComp (QPorts (O ⊕ LE q) LI I) (E q × {t // bad t}),
        (h₂ q).run s = (fun y => (y.1, y.2.val)) <$> b) :
    IdenticalUntilBad h₁ h₂ bad where
  agree q s hs := by
    classical
    rcases hgood q s hs with heq | ⟨⟨b₁, hb₁⟩, ⟨b₂, hb₂⟩⟩
    · let split : E q × σ → ProbOracleComp (QPorts (O ⊕ LE q) LI I)
          ((E q × {t // ¬bad t}) ⊕ (E q × {t // bad t})) := fun x =>
        if hx : bad x.2 then pure (.inr (x.1, ⟨x.2, hx⟩)) else pure (.inl (x.1, ⟨x.2, hx⟩))
      refine ⟨E q × {t // bad t}, (h₁ q).run s >>= split, pure, pure, ?_⟩
      have hsplit : (h₁ q).run s = ((h₁ q).run s >>= split) >>=
          Sum.elim (fun x => pure (x.1, x.2.val))
            (fun c => (fun y => (y.1, y.2.val)) <$> pure c) := by
        rw [bind_assoc]
        conv_lhs => rw [← bind_pure ((h₁ q).run s)]
        refine bind_congr fun x => ?_
        by_cases hx : bad x.2
        · simp only [split, hx, ↓reduceDIte, pure_bind, Sum.elim_inr, map_pure]
        · simp only [split, hx, ↓reduceDIte, pure_bind, Sum.elim_inl]
      exact ⟨hsplit, heq ▸ hsplit⟩
    · exact ⟨Unit, pure (.inr ()), fun _ => b₁, fun _ => b₂, by rw [pure_bind, hb₁]; rfl,
        by rw [pure_bind, hb₂]; rfl⟩
  absorb_first := habsorb₁
  absorb_second := habsorb₂

/-- The closed step of an activation that ends in bad states ends in bad states. -/
private theorem closedCall_inr_bad (M : QMachine O (fun _ : Empty => Empty) OracleSpec.empty LE E)
    (bad : M.State → Prop) (i : ιE) (e : LE i ↪ WZ)
    (st : M.State × DeviceState (Wires.card (WZ ⊕ O)) Ref Unit)
    (b : ProbOracleComp (QPorts (O ⊕ LE i) (fun _ : Empty => Empty) OracleSpec.empty)
      (E i × {t // bad t}))
    (hb : (M.handle i).run st.1 = (fun y => (y.1, y.2.val)) <$> b) :
    closedCall M WZ Ref (.inr ⟨i, e⟩) st =
      (ProbOracleComp.runWith (closedHandler (WZ ⊕ O))
        (ProbOracleComp.simulate (wireMap (resolve e)) b) st.2).map
        fun x => (x.1.1, x.1.2.val, x.2) := by
  rw [closedCall_inr, hb, ProbOracleComp.simulate_map, ProbOracleComp.runWith_map, PMF.map_comp]
  rfl

/-- Closing an activation preserves absorption of the bad states. -/
private theorem closedCall_absorb (M : QMachine O (fun _ : Empty => Empty) OracleSpec.empty LE E)
    (bad : M.State → Prop)
    (habsorb : ∀ q s, bad s →
      ∃ b : ProbOracleComp (QPorts (O ⊕ LE q) (fun _ : Empty => Empty) OracleSpec.empty)
        (E q × {t // bad t}), (M.handle q).run s = (fun y => (y.1, y.2.val)) <$> b)
    (q : _) (st : M.State × DeviceState (Wires.card (WZ ⊕ O)) Ref Unit) (hs : bad st.1)
    (x : _) (hx : x ∈ (closedCall M WZ Ref q st).support) : bad x.2.1 := by
  rcases q with op | ⟨i, e⟩
  · rw [closedCall_inl] at hx
    supp_cases hx with ⟨y, -, rfl⟩
    exact hs
  · obtain ⟨b, hb⟩ := habsorb i st.1 hs
    rw [closedCall_inr_bad M bad i e st b hb] at hx
    supp_cases hx with ⟨y, -, rfl⟩
    exact y.1.2.property

/-- Activations identical until bad as programs give closed steps identical until bad as
distributions, below every program. -/
private theorem identicalUntilBad_closedCall {σ : Type} {init₁ init₂ : ProbComp σ}
    {h₁ h₂ : (q : ιE) →
      StateT σ (ProbOracleComp (QPorts (O ⊕ LE q) (fun _ : Empty => Empty) OracleSpec.empty)) (E q)}
    {bad : σ → Prop} (h : IdenticalUntilBad h₁ h₂ bad) :
    OracleComp.IdenticalUntilBad (closedCall (QMachine.mk σ init₁ h₁) WZ Ref)
      (closedCall (QMachine.mk σ init₂ h₂) WZ Ref) (fun st => bad st.1) where
  agree q st hs a st' hs' := by
    rcases q with op | ⟨i, e⟩
    · rfl
    · obtain ⟨γ, p, b₁, b₂, e₁, e₂⟩ := h.agree i st.1 hs
      rw [closedCall_inr, closedCall_inr]
      dsimp only
      rw [e₁, e₂, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_bind,
        ProbOracleComp.runWith_bind, ProbOracleComp.runWith_bind, PMF.map_bind, PMF.map_bind,
        PMF.bind_apply, PMF.bind_apply]
      refine tsum_congr fun y => congrArg _ ?_
      rcases y with ⟨x | c, d⟩
      · rfl
      · simp only [Sum.elim_inr, ProbOracleComp.simulate_map, ProbOracleComp.runWith_map,
          PMF.map_comp]
        refine Eq.trans (Probability.PMF.map_apply_eq_zero_of_forall_ne _ ?_)
          (Probability.PMF.map_apply_eq_zero_of_forall_ne _ ?_).symm
        all_goals
          rintro z _ he
          exact hs' (show bad (a, st').2.1 from he ▸ z.1.2.property)
  absorb_first := closedCall_absorb (QMachine.mk σ init₁ h₁) bad h.absorb_first
  absorb_second := closedCall_absorb (QMachine.mk σ init₂ h₂) bad h.absorb_second

/-- **The difference lemma for worlds**, as `OracleComp.IdenticalUntilBad.advantage_le`
([BonehShoup2023], Theorem 4.7). Two closed machines on one state `σ`, with initial states of one
law, whose activations are identical until `bad` (`QMachine.IdenticalUntilBad`), are told apart by
every program with advantage at most the probability that the first machine ends in a bad state
(`runState`). There is no bound on the number of calls. Machines on different states are first
brought to one state by an exact step (`run_eq_of_map`, `run_eq_of_rel`, `run_eq_of_kernel`). -/
theorem advantage_run_le_of_identicalUntilBad {σ : Type} {init₁ init₂ : ProbComp σ}
    {h₁ h₂ : (q : ιE) →
      StateT σ (ProbOracleComp (QPorts (O ⊕ LE q) (fun _ : Empty => Empty) OracleSpec.empty)) (E q)}
    {bad : σ → Prop} [DecidablePred bad] (h : IdenticalUntilBad h₁ h₂ bad)
    (hinit : init₁.eval = init₂.eval) (Z : ProbOracleComp (QPorts WZ LE E) Bool)
    (ρ : DeviceState (Wires.card WZ) Ref Unit) :
    Game.advantage ((QMachine.mk σ init₁ h₁).run Z ρ) ((QMachine.mk σ init₂ h₂).run Z ρ) ≤
      Game.succProbability
        (((QMachine.mk σ init₁ h₁).runState Z ρ).map fun x => decide (bad x.2)) := by
  have hP : ProbOracleComp.IdenticalUntilBad (closedCall (QMachine.mk σ init₁ h₁) WZ Ref)
      (closedCall (QMachine.mk σ init₂ h₂) WZ Ref) (fun st => bad st.1) :=
    (identicalUntilBad_closedCall h).probOracleComp
  have e₁ := run_eq_closedCall (QMachine.mk σ init₁ h₁) Z ρ
  have e₂ := run_eq_closedCall (QMachine.mk σ init₂ h₂) Z ρ
  rw [e₁, e₂, runState_eq_closedCall, PMF.map_bind]
  dsimp only
  rw [← hinit]
  refine Game.advantage_bind_le_succProbability_bind _ _ _ _ fun s =>
    ⟨(hP.bind_apply_le Z _ (fun x => PMF.pure x.1) true).trans_eq ?_,
      (hP.symm.bind_apply_le Z _ (fun x => PMF.pure x.1) true).trans_eq ?reverse⟩
  case' reverse => rw [← hP.bad_eq]
  all_goals
    simp only [PMF.map_comp, Function.comp_def]
    rw [Cslib.Probability.PMF.map_decide_apply_true]
    rfl

end QMachine

/-! ### Innermost machines -/

section Innermost

variable {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type} {LP : ℕ → Fin n × In → Type}
  {LN : ℕ → NetQ → Type} {LAdv : ℕ → AdvQ → Type} {ιJ : Type} {LJ : ℕ → ιJ → Type}
  {J : ιJ → Type} {Oρ OQ : ℕ → Type} [∀ κ, Wires (Oρ κ)] [∀ κ, Wires (OQ κ)]
  {WZ β : Type} [Wires WZ] {Ref : Type} [Fintype Ref] [DecidableEq Ref]

/-- **An inner machine of a protocol is the innermost machine of the execution.** The execution of
a protocol of the form `fun κ C => (P κ C).comp (Q κ)`, whose machines call the closed machine
`Q κ`, such as a functionality or an oracle, runs as the adversary in front of the
corruption-routed `P`, composed with `Q`. The left side of the composition is the reduction of a
game hop inside a protocol (`QGame.adv_linkWith`). -/
theorem qExecMachine_comp_run
    (P : (κ : ℕ) → Finset (Fin n) → QMachine (Oρ κ) (LJ κ) J (Sum.elim (LP κ) (LN κ))
      (protocolSpec n In Out NetQ NetR))
    (Q : (κ : ℕ) → QMachine (OQ κ) (fun _ : Empty => Empty) OracleSpec.empty (LJ κ) J)
    (A : QExecAdversary n In Out NetQ NetR AdvQ AdvR LP LN LAdv) (κ : ℕ) (C : Finset (Fin n))
    (Z : ProbOracleComp (QPorts WZ (Sum.elim (LP κ) (LAdv κ)) (execSpec n In Out AdvQ AdvR)) β)
    (ρ : DeviceState (Wires.card WZ) Ref Unit) :
    (qExecMachine (O := fun κ => Oρ κ ⊕ OQ κ) (fun κ C => (P κ C).comp (Q κ)) A κ C).run Z ρ =
      ((((A κ C).liftRight (LP κ) (partySpec n In Out)).comp ((P κ C).routeCorrupt C)).comp
        (Q κ)).run Z ρ := by
  dsimp only [qExecMachine]
  rw [QMachine.routeCorrupt_comp, ← QMachine.run_comp_assoc]

variable {SubIn SubOut NQ NR : Type} {Oσ : ℕ → Type} [∀ κ, Wires (Oσ κ)]
  {LS : ℕ → Fin n × SubIn → Type} {LNσ : ℕ → NQ → Type}

/-- **An inner machine of a subroutine is the innermost machine of subroutine replacement.** For a
subroutine of the form `fun κ C => (σ κ C).comp (Q κ)`, the composed protocol runs as the wrapped
hybrid protocol in front of the corruption-routed `σ`, composed with `Q`. -/
theorem QProtocol.compose_comp_run
    (ρ : QHybridProtocol n In Out NetQ NetR SubIn SubOut Oρ LS LP LN)
    (σ : (κ : ℕ) → Finset (Fin n) → QMachine (Oσ κ) (LJ κ) J (Sum.elim (LS κ) (LNσ κ))
      (protocolSpec n SubIn SubOut NQ NR))
    (Q : (κ : ℕ) → QMachine (OQ κ) (fun _ : Empty => Empty) OracleSpec.empty (LJ κ) J)
    (κ : ℕ) (C : Finset (Fin n))
    (Z : ProbOracleComp (QPorts WZ (Sum.elim (LP κ) (Sum.elim (LN κ) (Sum.elim (LS κ) (LNσ κ))))
      (protocolSpec n In Out (NetQ ⊕ RoutedNetQ n SubIn NQ) (NetR ⊕ RoutedNetR SubOut NR))) β)
    (ρ₀ : DeviceState (Wires.card WZ) Ref Unit) :
    (QProtocol.compose (Oσ := fun κ => Oσ κ ⊕ OQ κ) ρ (fun κ C => (σ κ C).comp (Q κ)) κ C).run
        Z ρ₀ =
      (((ρ κ C).hybridWrap.comp ((σ κ C).routeCorrupt C)).comp (Q κ)).run Z ρ₀ := by
  dsimp only [QProtocol.compose]
  rw [QMachine.routeCorrupt_comp, ← QMachine.run_comp_assoc]

/-- **The execution of subroutine replacement, machine by machine**: the adversary in front of the
corruption-routed wrapped hybrid protocol, in front of the corruption-routed subroutine. -/
theorem qExecMachine_compose_run
    (ρ : QHybridProtocol n In Out NetQ NetR SubIn SubOut Oρ LS LP LN)
    (σ : QProtocol n SubIn SubOut NQ NR Oσ LS LNσ)
    (A : QExecAdversary n In Out (NetQ ⊕ RoutedNetQ n SubIn NQ) (NetR ⊕ RoutedNetR SubOut NR)
      AdvQ AdvR LP (fun κ => Sum.elim (LN κ) (Sum.elim (LS κ) (LNσ κ))) LAdv)
    (κ : ℕ) (C : Finset (Fin n))
    (Z : ProbOracleComp (QPorts WZ (Sum.elim (LP κ) (LAdv κ)) (execSpec n In Out AdvQ AdvR)) β)
    (ρ₀ : DeviceState (Wires.card WZ) Ref Unit) :
    (qExecMachine (QProtocol.compose ρ σ) A κ C).run Z ρ₀ =
      ((((A κ C).liftRight (LP κ) (partySpec n In Out)).comp
        ((ρ κ C).hybridWrap.routeCorrupt C)).comp ((σ κ C).routeCorrupt C)).run Z ρ₀ := by
  dsimp only [qExecMachine, QProtocol.compose]
  rw [QMachine.routeCorrupt_comp, ← QMachine.run_comp_assoc]

/-- **An inner machine of a subroutine is the innermost machine of the execution of subroutine
replacement**: the adversary in front of the corruption-routed wrapped hybrid protocol, in front of
the corruption-routed `σ`, composed with `Q`. -/
theorem qExecMachine_compose_comp_run
    (ρ : QHybridProtocol n In Out NetQ NetR SubIn SubOut Oρ LS LP LN)
    (σ : (κ : ℕ) → Finset (Fin n) → QMachine (Oσ κ) (LJ κ) J (Sum.elim (LS κ) (LNσ κ))
      (protocolSpec n SubIn SubOut NQ NR))
    (Q : (κ : ℕ) → QMachine (OQ κ) (fun _ : Empty => Empty) OracleSpec.empty (LJ κ) J)
    (A : QExecAdversary n In Out (NetQ ⊕ RoutedNetQ n SubIn NQ) (NetR ⊕ RoutedNetR SubOut NR)
      AdvQ AdvR LP (fun κ => Sum.elim (LN κ) (Sum.elim (LS κ) (LNσ κ))) LAdv)
    (κ : ℕ) (C : Finset (Fin n))
    (Z : ProbOracleComp (QPorts WZ (Sum.elim (LP κ) (LAdv κ)) (execSpec n In Out AdvQ AdvR)) β)
    (ρ₀ : DeviceState (Wires.card WZ) Ref Unit) :
    (qExecMachine (QProtocol.compose (Oσ := fun κ => Oσ κ ⊕ OQ κ) ρ
        (fun κ C => (σ κ C).comp (Q κ))) A κ C).run Z ρ₀ =
      (((((A κ C).liftRight (LP κ) (partySpec n In Out)).comp
        ((ρ κ C).hybridWrap.routeCorrupt C)).comp ((σ κ C).routeCorrupt C)).comp (Q κ)).run
        Z ρ₀ := by
  dsimp only [qExecMachine, QProtocol.compose]
  rw [QMachine.routeCorrupt_comp C (σ κ C) (Q κ), QMachine.routeCorrupt_comp,
    ← QMachine.run_comp_assoc, ← QMachine.run_comp_assoc]

end Innermost

end Cslib.Crypto.Protocols.UC.Quantum
