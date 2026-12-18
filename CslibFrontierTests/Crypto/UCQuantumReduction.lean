/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: local-only (test)

public import CslibFrontier.Crypto.Protocols.UC.Quantum.Reduction

/-!
# Emulation up to an explicit reduction, with a one-bit game

A game hop inside a protocol, and an instance of `QEmulatesUpTo` with one game.

* `qAdvantage_hop`: for a game `G` and a machine family `ρ` that calls `G`'s port, the protocols
  `hopLeft G ρ` (`ρ` composed with the left world) and `hopRight G ρ` (with the right world) are
  told apart by an environment `Z` with adversary `A` exactly as well as `Z`, linked with the
  reduction `hopRed G ρ A`, tells the two worlds of `G` apart. The reduction is the adversary in
  front of the corruption-routed `ρ`, as in `qExecMachine`.
* `bitGame`: the left world answers its one challenge query with `false`, the right world with
  `true`. Both are lifted classical machines with no register.
* `forward`: one party that answers its input with the game's challenge bit. So
  `hopLeft bitGame forward` answers `false` and `hopRight bitGame forward` answers `true`.
* `forward_emulatesUpTo`: the first emulates the second up to the reduction that forwards the
  environment's party query to the game's challenge port, with zero error, the adversary as its own
  simulator, and reduction overhead `2 X + 3`.
* `bitParty` returns a fixed bit. The tests `not_emulatesWithin_bit` and `not_emulatesUpTo_bit`
  rule out every error below one at the distinguishing query's budgets, with no game terms.
-/

public section

open scoped NNReal

namespace CslibFrontierTests.Crypto.UCQuantumReduction

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum

/-! ### A game hop inside a protocol -/

section Hop

variable {n : ℕ} {In Out NetQ NetR : Type} {LP : ℕ → Fin n × In → Type} {LN : ℕ → NetQ → Type}
  (G : QGame) {Oρ : ℕ → Type} [∀ κ, Wires (Oρ κ)]
  (ρ : (κ : ℕ) → QMachine (Oρ κ) (G.L κ) G.spec (Sum.elim (LP κ) (LN κ))
    (protocolSpec n In Out NetQ NetR))

/-- The protocol `ρ` with its calls of the game answered by the left world. -/
abbrev hopLeft : QProtocol n In Out NetQ NetR (fun κ => Oρ κ ⊕ G.left.O κ) LP LN :=
  fun κ _ => (ρ κ).comp (G.left κ)

/-- The protocol `ρ` with its calls of the game answered by the right world. -/
abbrev hopRight : QProtocol n In Out NetQ NetR (fun κ => Oρ κ ⊕ G.right.O κ) LP LN :=
  fun κ _ => (ρ κ).comp (G.right κ)

/-- The reduction of the hop: the adversary in front of the corruption-routed `ρ`, as in
`qExecMachine`, with `ρ`'s calls of the game sent to the game. -/
def hopRed {AdvQ AdvR : Type} {LAdv : ℕ → AdvQ → Type}
    (A : QExecAdversary n In Out NetQ NetR AdvQ AdvR LP LN LAdv) :
    QExecReduction n In Out AdvQ AdvR LP LAdv G where
  Reg κ := A.Reg κ ⊕ Oρ κ
  wires _ := inferInstance
  machine κ C := ((A κ C).liftRight (LP κ) (partySpec n In Out)).comp ((ρ κ).routeCorrupt C)

variable {AdvQ AdvR : Type} {LAdv : ℕ → AdvQ → Type}
  (A : QExecAdversary n In Out NetQ NetR AdvQ AdvR LP LN LAdv) (C : Finset (Fin n))
  (Z : QEnvironment n In Out AdvQ AdvR LP LAdv) (κ : ℕ) (z : List Bool)

/-- The execution of `hopLeft G ρ` is the hop's reduction composed with the left world. -/
theorem qExec_hopLeft :
    qExec (hopLeft G ρ) A C Z κ z =
      (((hopRed G ρ A) κ C).comp (G.left κ)).run (Z κ z) (Z.init κ z) :=
  qExecMachine_comp_run (fun κ _ => ρ κ) G.left A κ C (Z κ z) (Z.init κ z)

/-- The execution of `hopRight G ρ` is the hop's reduction composed with the right world. -/
theorem qExec_hopRight :
    qExec (hopRight G ρ) A C Z κ z =
      (((hopRed G ρ A) κ C).comp (G.right κ)).run (Z κ z) (Z.init κ z) :=
  qExecMachine_comp_run (fun κ _ => ρ κ) G.right A κ C (Z κ z) (Z.init κ z)

/-- **A game hop inside a protocol**: telling `hopLeft G ρ` from `hopRight G ρ`, with the same
adversary, is telling the worlds of `G` apart with the environment linked with `hopRed G ρ A`. -/
theorem qAdvantage_hop :
    qAdvantage (hopLeft G ρ) (hopRight G ρ) A A C Z κ z =
      G.adv (Z.linkWith (hopRed G ρ A) C) κ z := by
  rw [QGame.adv_linkWith, qAdvantage, qExec_hopLeft, qExec_hopRight]

end Hop

/-! ### The one-bit game -/

/-- A world that answers its one challenge query with `b`: a lifted classical machine with no
register. -/
abbrev bitWorld (b : Bool) :
    QMachine Empty (fun _ : Empty => Empty) OracleSpec.empty (fun _ : Unit => Empty)
      (fun _ : Unit => Bool) :=
  QMachine.ofMachine _ _
    { State := Unit
      init := pure ()
      handle := fun _ s => pure (b, s) }

/-- The one-bit game: the left world answers `false`, the right world `true`. -/
abbrev bitGame : QGame where
  ι := Unit
  spec _ := Bool
  L _ _ := Empty
  left := { O := fun _ => Empty, wires := fun _ => inferInstanceAs (Wires Empty),
             machine := fun _ => bitWorld false }
  right := { O := fun _ => Empty, wires := fun _ => inferInstanceAs (Wires Empty),
             machine := fun _ => bitWorld true }

/-- One party that answers its input with the game's challenge bit; its network port does
nothing. It has no register and lends nothing. -/
abbrev forward : QMachine Empty (fun _ : Unit => Empty) (fun _ : Unit => Bool)
    (Sum.elim (fun _ : Fin 1 × Unit => Empty) (fun _ : Unit => Empty))
    (protocolSpec 1 Unit Bool Unit Unit) where
  State := Unit
  init := pure ()
  handle
    | .inl _ => fun s => (fun b => (some b, s)) <$> liftC ()
    | .inr _ => fun s => pure ((), s)

/-- `forward` makes at most one call per activation. -/
theorem forward_isBounded : forward.IsBounded 1 := by
  refine ⟨OracleComp.IsCostBounded.pure _ _, fun q s => ?_⟩
  rcases q with p | q
  · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (OracleComp.IsCostBounded.query _)
  · exact OracleComp.IsCostBounded.pure _ _

/-- The protocol answering `false`: `forward` with the left world of the game. -/
abbrev falseProtocol :=
  hopLeft (LP := fun _ _ => Empty) (LN := fun _ _ => Empty) bitGame fun _ => forward

/-- The protocol answering `true`: `forward` with the right world of the game. -/
abbrev trueProtocol :=
  hopRight (LP := fun _ _ => Empty) (LN := fun _ _ => Empty) bitGame fun _ => forward

/-- **Emulation up to the forwarding reduction**: the protocol answering `false` emulates the
protocol answering `true`, with zero error and the adversary as its own simulator, up to the
advantage against the one-bit game of the environment linked with the reduction that forwards the
party query to the challenge port. -/
theorem forward_emulatesUpTo :
    QEmulatesUpTo falseProtocol trueProtocol Polynomial.X (fun _ _ _ => 0) ![bitGame]
      (fun A => A)
      (fun A j => (hopRed (LP := fun _ _ => Empty) bitGame (fun _ => forward) A).cast
        (Matrix.cons_val_fin_one bitGame ![] j).symm)
      (2 * Polynomial.X + 3) := by
  intro AdvQ AdvR LAdv _ A pA hA
  refine ⟨pA, hA, SimPolyBound.refl pA, fun j κ C => ?_, fun C Z pZ _ κ z => ?_⟩
  · beta_reduce
    rw [QReduction.isBounded_cast]
    refine ((QMachine.isBounded_liftRight _ _ (hA κ C)).comp
      (QMachine.isBounded_routeCorrupt C forward_isBounded)).mono ?_
    simp only [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_X, Polynomial.eval_ofNat]
    omega
  · beta_reduce
    rw [Fin.sum_univ_one, QGame.adv_linkWith_cast, zero_add]
    exact le_of_eq (qAdvantage_hop _ _ A C Z κ z)

/-- Transitivity appends the games: the hop followed by reflexivity has one game. -/
example :
    QEmulatesUpTo falseProtocol trueProtocol (Polynomial.X.comp (Polynomial.X + Polynomial.X))
      (fun _ _ _ => 0 + 0) (Fin.append ![bitGame] (Fin.elim0 : Fin 0 → QGame))
      (fun A => A)
      (fun A => QReduction.append
        (fun j => (hopRed (LP := fun _ _ => Empty) bitGame (fun _ => forward) A).cast
          (Matrix.cons_val_fin_one bitGame ![] j).symm)
        (fun j => j.elim0))
      (2 * Polynomial.X + 3 + (0 : Polynomial ℕ).comp (Polynomial.X + Polynomial.X)) :=
  forward_emulatesUpTo.trans
    (QEmulatesUpTo.refl (Gs := Fin.elim0) (red := fun _ j => j.elim0) (r := 0) trueProtocol)

/-- With no games, `QEmulatesUpTo` gives `QEmulatesWithin`. -/
example : QEmulatesWithin falseProtocol falseProtocol Polynomial.X (fun _ _ _ => 0) :=
  (QEmulatesUpTo.refl (Gs := Fin.elim0) (red := fun _ j => j.elim0) (r := 0)
    falseProtocol).toQEmulatesWithin

/-! ### A live party distinguishes two worlds even against a quantum simulator -/

/-- The ideal functionality returns its fixed bit on every party input. -/
abbrev bitIdeal (b : Bool) : QIdealFunctionality 1 Unit Bool Unit Unit
    (fun _ _ => Empty) (fun _ _ => Empty) where
  State := Unit
  init _ _ := pure ()
  onInput _ _ _ s := pure (some b, s)
  onBackdoor _ _ s := pure ((), s)

/-- The protocol implementing the constant-bit functionality directly. -/
abbrev bitParty (b : Bool) := (bitIdeal b).toQProtocol

private abbrev idle :
    QExecAdversary 1 Unit Bool Unit Unit Empty Unit (fun _ _ => Empty) (fun _ _ => Empty)
      (fun _ _ => Empty) where
  Reg _ := Empty
  machine _ _ := { State := Unit, init := pure (), handle := fun q => q.elim }

private abbrev ports := QPorts Empty
  (Sum.elim (fun _ : Fin 1 × Unit => Empty) (fun _ : Empty => Empty))
  (execSpec 1 Unit Bool Empty Unit)

private noncomputable abbrev ask :
    QEnvironment 1 Unit Bool Empty Unit (fun _ _ => Empty) (fun _ _ => Empty) where
  Reg _ := Empty
  init _ _ := basis fun _ => false
  prog _ _ := (fun r : Option Bool => r.getD false) <$>
    ProbOracleComp.query (spec := ports) (.inr ⟨.inl (0, ()), Function.Embedding.refl Empty⟩)

private theorem ask_law (b : Bool)
    (A : QExecAdversary 1 Unit Bool Unit Unit Empty Unit (fun _ _ => Empty) (fun _ _ => Empty)
      (fun _ _ => Empty)) :
    qExec (bitParty b) A ∅ ask 0 [] = PMF.pure b := by
  rw [qExec_eq_bind]
  calc
    _ = PMF.bind _ (fun _ => PMF.pure b) := by
      congr 1 with s : 1
      dsimp only [ask]
      rw [Machine.runFrom_map, Machine.runFrom_query]
      rw [qExecMachine_host_party_of_notMem (bitParty b) A 0 ∅ (i := 0) (by simp) ()
        (Function.Embedding.refl Empty) s]
      simp only [bitParty, QIdealFunctionality.toQProtocol, bitIdeal, StateT.run]
      change (ProbOracleComp.runWith _ (pure b) _).map Prod.fst = PMF.pure b
      rw [ProbOracleComp.runWith_pure, PMF.pure_map]
    _ = PMF.pure b := PMF.bind_const _ _

/-- The honest party's reply distinguishes the two protocols against every quantum simulator. -/
theorem not_emulatesWithin_bit (g : Polynomial ℕ)
    (ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0) (hε : ε 0 1 0 < 1) :
    ¬ QEmulatesWithin (bitParty true) (bitIdeal false).toQProtocol g ε := by
  intro h
  obtain ⟨S, _, _, _, hadv⟩ := h Empty Unit (fun _ _ => Empty) idle 0
    (fun _ _ => ⟨OracleComp.IsCostBounded.pure _ _, fun q => q.elim⟩)
  have hZ : ask.PolyBounded 1 := fun _ _ => by
    rw [Polynomial.eval_one]
    exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (OracleComp.IsCostBounded.query _)
  have hbit := hadv ∅ ask 1 hZ 0 []
  rw [qAdvantage, ask_law, ask_law] at hbit
  apply hε.not_ge
  simpa [Cslib.Crypto.Game.succProbability, PMF.pure_apply] using hbit

/-- With no game terms, no designated simulator and reduction can absorb that distinction. -/
theorem not_emulatesUpTo_bit (g r : Polynomial ℕ)
    (ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0) (hε : ε 0 1 0 < 1) (Gs : Fin 0 → QGame)
    (sim : QSimulatorMap 1 Unit Bool Unit Unit Unit Unit
      (fun _ _ => Empty) (fun _ _ => Empty) (fun _ _ => Empty))
    (red : QReductionMap 1 Unit Bool Unit Unit (fun _ _ => Empty) (fun _ _ => Empty) Gs) :
    ¬ QEmulatesUpTo (bitParty true) (bitIdeal false).toQProtocol g ε Gs sim red r :=
  fun h => not_emulatesWithin_bit g ε hε h.toQEmulatesWithin

end CslibFrontierTests.Crypto.UCQuantumReduction
