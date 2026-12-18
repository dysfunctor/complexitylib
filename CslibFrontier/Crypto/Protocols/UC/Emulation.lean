/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Negligible
public import CslibFrontier.Crypto.Protocols.UC.Execution

/-!
# Call-bounded statistical UC emulation against budgeted adversaries and environments

This module defines the call-bounded statistical UC emulation and realization notions
(`UC.EmulatesWithin`, `UC.RealizesWithin`, `UC.Emulates`, `UC.Realizes`). Adversaries and
simulators are bounded only by their initialization and per-activation call counts
(`Adversary.PolyBounded`, via `Cslib.Crypto.Protocols.UC.Machine.IsBounded`), while environments
are bounded only by their total call count including private samples (`Environment.PolyBounded`,
via `OracleComp.IsQueryBounded`), leaving local computation unbounded. For computational
strict-PPT UC emulation over word ports see `Cslib.Crypto.Protocols.UC.Computational.EmulatesOn`,
and for machine-model-polymorphic concrete UC emulation with resource cost transformers see
`Cslib.Crypto.Protocols.UC.Computational.ConcreteEmulates`.

`UC.EmulatesWithin π φ g ε` is the concrete polynomial-budget layer: protocol `π` UC-emulates
protocol `φ` with simulator call overhead `g` and error `ε` against call-bounded, computationally
unbounded adversaries and environments: for every adversary `A` whose initialization and
activations each make at most `pA.eval κ` calls there is a simulator `S` whose initialization and
activations each make at most `pS.eval κ` calls, with `pS` bounded by `g` at `κ + pA.eval κ`
(`UC.SimPolyBound`), such that for every set of corrupted parties `C` and every environment `Z`
making at most `pZ.eval κ` calls in total, `Z` distinguishes `(π, A)` from `(φ, S)` with
advantage at most `ε pA pZ κ`. The error may depend on the security parameter and on the budgets
of the adversary and the environment, as in [Canetti2020]. `UC.RealizesWithin π F g ε` is
call-bounded statistical emulation of the ideal protocol of the functionality `F`.

The simulator is chosen after the adversary and before the environment, so one simulator serves
every environment. Like every `ExecAdversary`, it is a family `S κ C` that receives the static
corruption set `C`, as in static-corruption UC. Emulation is reflexive with zero error
(`UC.EmulatesWithin.refl`) and transitive (`UC.EmulatesWithin.trans`): the simulators compose,
the intermediate simulator's polynomial budget is normalized to `g₁₂.comp (X + pA)`, and the errors
add directly via `UC.advantage_triangle` with no monotonicity premise on the second error.

`UC.Emulates π φ` is the asymptotic call-bounded statistical notion: every adversary with a
polynomial initialization and per-activation call budget has a simulator with a polynomial
initialization and per-activation call budget such that, for every polynomial total call budget
`pZ` on the environment, one negligible function of `κ` bounds the advantage of every environment
with budget `pZ`, uniformly in the corrupted parties and the auxiliary input.
`UC.EmulatesWithin π φ g ε` implies it whenever every error `ε pA pZ` is negligible
(`UC.EmulatesWithin.emulates`). It is reflexive and transitive, and its transitivity needs no
monotonicity, because the negligible bound for the second step is chosen after the intermediate
simulator. Since participants are only call-bounded, these are not UC security against
polynomial-time machines (`Cslib.Crypto.Protocols.UC.Computational.EmulatesOn`), which restricts
the simulator as well as the adversary and the environment, and no implication to or from that
notion is established here.

## Main definitions

* `Cslib.Crypto.Protocols.UC.EmulatesWithin`: call-bounded statistical concrete UC emulation
  against budgeted adversaries and environments.
* `Cslib.Crypto.Protocols.UC.RealizesWithin`: call-bounded statistical concrete UC realization of
  an ideal functionality.
* `Cslib.Crypto.Protocols.UC.Emulates`, `Cslib.Crypto.Protocols.UC.Realizes`: call-bounded
  statistical UC emulation and realization with negligible error (distinct from computational
  strict-PPT `Cslib.Crypto.Protocols.UC.Computational.EmulatesOn`).

## Main results

* `Cslib.Crypto.Protocols.UC.EmulatesWithin.mono`: a larger error bound is still an error bound.
* `Cslib.Crypto.Protocols.UC.EmulatesWithin.refl`: every protocol emulates itself with zero error.
* `Cslib.Crypto.Protocols.UC.EmulatesWithin.trans`: emulation is transitive.
* `Cslib.Crypto.Protocols.UC.EmulatesWithin.emulates`: concrete emulation with negligible errors is
  emulation.
* `Cslib.Crypto.Protocols.UC.Emulates.refl`, `Cslib.Crypto.Protocols.UC.Emulates.trans`: emulation
  with negligible error is a preorder.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4: UC emulation, and the
  transitivity of UC emulation. Here corruptions are static, and polynomial time is replaced by
  polynomial call budgets for adversaries, simulators and environments.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open scoped NNReal

variable {n : ℕ} {In Out NetQ NetR NetQ₁ NetR₁ NetQ₂ NetR₂ NetQ₃ NetR₃ BackQ BackR : Type}

/-- Call-bounded statistical concrete UC emulation: protocol `π` emulates protocol `φ` with
simulator call overhead `g` and error `ε` against call-bounded, computationally unbounded
adversaries and environments. Every adversary `A` with initialization and per-activation call
budget `pA` (`Adversary.PolyBounded`) has a computationally unbounded simulator `S` with
initialization and per-activation call budget `pS ≤ g (κ + pA κ)` such that every environment with
total call budget `pZ` (`Environment.PolyBounded`), whatever the corrupted parties, distinguishes
`(π, A)` from `(φ, S)` with advantage at most `ε pA pZ κ`. For computational strict-PPT emulation
see `Cslib.Crypto.Protocols.UC.Computational.EmulatesOn`, and for machine-polymorphic concrete
emulation see `Cslib.Crypto.Protocols.UC.Computational.ConcreteEmulates`.

*Source.* This is UC emulation with emulation slack `ε` and simulation overhead `g` of
[Canetti2020] (Cryptology ePrint Archive 2000/067, revision of February 11, 2020), Definition 15,
p. 51, in the statistical setting of Section 4.4, p. 50, where the adversary and the environment
have unbounded complexity. It differs from the source as follows.
* Adversaries and simulators are bounded by their initialization and per-activation call counts
  (`Machine.IsBounded`), and environments by their total call counts (`OracleComp.IsQueryBounded`),
  not by running time, and their computation is otherwise unbounded. For the simulator this is the
  variant that Section 4.4 says gives a weaker guarantee, a simulator of unlimited computational
  power; here its call budget is at most `g` at `κ + pA κ`, where Definition 15 bounds its running
  time by `g(pA)`.
* Corruptions are static: the corrupted set `C` is fixed before the execution; the simulator is
  chosen before `C` is quantified but, as an `ExecAdversary`, receives `C` as an argument, as with
  the non-adaptive corruptions of Section 7.1.1, p. 74.
* Environments are not identity-bounded (Canetti's `ξ = {0,1}*`), and the bound holds at every `κ`
  and for auxiliary inputs `z` of every length, where Definition 15 asks for it at large enough `k`
  and for inputs of length `pE(k)`.
* A protocol has a fixed set of `n` parties: it is one closed machine per security parameter and
  corrupted set, with a party port and a network port (`UC.Protocol`), where the source's machine
  instances, with their identities, are created during the execution (Section 3.1, p. 21).
  Corruption reroutes the corrupted parties' ports to the adversary (`UC.corruptRouter`); any
  further corruption behaviour is the protocol's own dependence on the corrupted set.

*Status.* This notion is novel to this library. Compared with Definition 15 for polynomial-time
participants, it admits more adversaries and environments, and also more simulators, in a different
execution model. It is not source-identical, and no implication to or from Definition 15 is
established here. It is plausible as a statistical,
call-bounded notion of emulation: it is reflexive and transitive (`EmulatesWithin.refl`,
`EmulatesWithin.trans`) and closed under composition (`EmulatesWithin.compose`). It is not
trivial: by `not_realizesWithin_fcom`, a plain commitment scheme with one commitment and one
opening message whose honest acceptance probabilities are large enough does not realize `fcom`
under it. -/
@[expose] def EmulatesWithin (π : Protocol n In Out NetQ₁ NetR₁) (φ : Protocol n In Out NetQ₂ NetR₂)
    (g : Polynomial ℕ) (ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0) : Prop :=
  ∀ (AdvQ AdvR : Type) (A : ExecAdversary n In Out NetQ₁ NetR₁ AdvQ AdvR)
    (pA : Polynomial ℕ), A.PolyBounded pA →
    ∃ (S : ExecAdversary n In Out NetQ₂ NetR₂ AdvQ AdvR) (pS : Polynomial ℕ),
      S.PolyBounded pS ∧ SimPolyBound g pA pS ∧
        ∀ (C : Finset (Fin n)) (Z : Environment n In Out AdvQ AdvR) (pZ : Polynomial ℕ),
          Z.PolyBounded pZ → ∀ (κ : ℕ) (z : List Bool), advantage π φ A S C Z κ z ≤ ε pA pZ κ

/-- Call-bounded statistical concrete UC realization: protocol `π` emulates the ideal protocol of
`F` with simulator call overhead `g` and distinguishing error `ε` against call-bounded,
computationally unbounded adversaries and environments. This is UC realization of [Canetti2020]
(ePrint revision of February 11, 2020), Definition 20, p. 58, with `EmulatesWithin` in place of
Definition 9's UC emulation (see `EmulatesWithin` for the concrete call-budget and error bounds,
the contrast with computational strict-PPT `Cslib.Crypto.Protocols.UC.Computational.EmulatesOn`,
and the differences from Definition 15), and without Definition 20's further requirement that `π`
be subroutine-respecting. Like `EmulatesWithin`, it is novel to this library: it is not
source-identical, and no implication to or from Definitions 15 or 20 is established here. It implies
`Realizes` whenever every `ε pA pZ` is negligible (`EmulatesWithin.emulates`), and is plausible for
the same reasons (`RealizesWithin.compose_trans`, `not_realizesWithin_fcom`). -/
abbrev RealizesWithin (π : Protocol n In Out NetQ NetR)
    (F : IdealFunctionality n In Out BackQ BackR)
    (g : Polynomial ℕ) (ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0) : Prop :=
  EmulatesWithin π F.toProtocol g ε

namespace EmulatesWithin

/-- A larger error bound is still an error bound. -/
theorem mono {π : Protocol n In Out NetQ₁ NetR₁} {φ : Protocol n In Out NetQ₂ NetR₂}
    {g : Polynomial ℕ} {ε ε' : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0}
    (h : EmulatesWithin π φ g ε) (hε : ∀ pA pZ κ, ε pA pZ κ ≤ ε' pA pZ κ) :
    EmulatesWithin π φ g ε' := by
  intro AdvQ AdvR A pA hA
  obtain ⟨S, pS, hS, hSg, hadv⟩ := h AdvQ AdvR A pA hA
  exact ⟨S, pS, hS, hSg, fun C Z pZ hZ κ z => (hadv C Z pZ hZ κ z).trans (hε pA pZ κ)⟩

/-- Every protocol emulates itself with zero error: the adversary is its own simulator. -/
theorem refl (π : Protocol n In Out NetQ NetR) : EmulatesWithin π π Polynomial.X (fun _ _ _ => 0) :=
  fun _ _ A pA hA => ⟨A, pA, hA, SimPolyBound.refl pA, fun C Z _ _ κ z => by grind⟩

/-- Transitivity of concrete UC emulation. If `π₁` emulates `π₂` with overhead `g₁₂` and error
`ε₁₂`, and `π₂` emulates `π₃` with overhead `g₂₃` and error `ε₂₃`, then `π₁` emulates `π₃`:
normalizing the intermediate simulator's budget to `g₁₂.comp (X + pA)` avoids any monotonicity
hypothesis on `ε₂₃` and adds the distinguishing errors directly via `UC.advantage_triangle`. -/
theorem trans {π₁ : Protocol n In Out NetQ₁ NetR₁} {π₂ : Protocol n In Out NetQ₂ NetR₂}
    {π₃ : Protocol n In Out NetQ₃ NetR₃} {g₁₂ g₂₃ : Polynomial ℕ}
    {ε₁₂ ε₂₃ : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0}
    (h₁₂ : EmulatesWithin π₁ π₂ g₁₂ ε₁₂) (h₂₃ : EmulatesWithin π₂ π₃ g₂₃ ε₂₃) :
    EmulatesWithin π₁ π₃ (g₂₃.comp (Polynomial.X + g₁₂))
      (fun pA pZ κ => ε₁₂ pA pZ κ + ε₂₃ (g₁₂.comp (Polynomial.X + pA)) pZ κ) := by
  intro AdvQ AdvR A pA hA
  obtain ⟨S₂, pS₂, hS₂, hS₂g, hadv₁₂⟩ := h₁₂ AdvQ AdvR A pA hA
  let pMid : Polynomial ℕ := g₁₂.comp (Polynomial.X + pA)
  obtain ⟨S₃, pS₃, hS₃, hS₃g, hadv₂₃⟩ :=
    h₂₃ AdvQ AdvR S₂ pMid (hS₂.mono hS₂g.le_eval_comp)
  have hbound : SimPolyBound (g₂₃.comp (Polynomial.X + g₁₂)) pA pS₃ :=
    SimPolyBound.trans (fun κ => by
      simp only [pMid, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, le_rfl])
      hS₃g
  refine ⟨S₃, pS₃, hS₃, hbound, fun C Z pZ hZ κ z =>
    (advantage_triangle π₁ π₂ π₃ A S₂ S₃ C Z κ z).trans
      (add_le_add (hadv₁₂ C Z pZ hZ κ z) (hadv₂₃ C Z pZ hZ κ z))⟩

end EmulatesWithin

/-! ### Negligible error -/

/-- Call-bounded statistical UC emulation with negligible error: every adversary with a polynomial
initialization and per-activation call budget (`Adversary.PolyBounded`) has a computationally
unbounded simulator with a polynomial initialization and per-activation call budget, such that for
each polynomial total call budget on the environment (`Environment.PolyBounded`) one negligible
function bounds the advantage of every such environment, for all corrupted parties and auxiliary
inputs. Unlike computational strict-PPT UC emulation
(`Cslib.Crypto.Protocols.UC.Computational.EmulatesOn`), local computation of adversaries,
environments, and simulators is unbounded.

*Source.* This is UC emulation, [Canetti2020] (Cryptology ePrint Archive 2000/067, revision of
February 11, 2020), Definition 9, p. 43: for every adversary `A` there is a simulator `S` such that
every environment's output with `(φ, S)` is indistinguishable from its output with `(π, A)`. It is
read in the statistical setting of Section 4.4, p. 50, and differs from the source as
`EmulatesWithin` does: adversaries and simulators are bounded by their initialization and
per-activation calls and environments by their total calls, rather than by polynomial running time,
and all participants are otherwise computationally unbounded, the simulator included;
corruptions are static; environments are not identity-bounded; protocols have a fixed set of `n`
parties, with corruption rerouting their ports; and one negligible function bounds every
environment with budget `pZ`, at every `κ` and for every auxiliary input. It therefore admits
more adversaries and environments than Definition 9, and also more simulators.

*Status.* This notion is novel to this library. It is not source-identical, and no implication to
or from Definition 9 is established here.
It follows from `EmulatesWithin` with negligible errors (`EmulatesWithin.emulates`). It is
plausible as a statistical, call-bounded notion of emulation: it is reflexive and transitive
(`Emulates.refl`, `Emulates.trans`) and closed under composition (`Emulates.compose`), and by
`not_realizes_fcom` no plain one-message commitment scheme with polynomial-call-bounded
verification and nontrivial completeness realizes `fcom` under it. -/
@[expose] def Emulates (π : Protocol n In Out NetQ₁ NetR₁) (φ : Protocol n In Out NetQ₂ NetR₂) :
    Prop :=
  ∀ (AdvQ AdvR : Type) (A : ExecAdversary n In Out NetQ₁ NetR₁ AdvQ AdvR)
    (pA : Polynomial ℕ), A.PolyBounded pA →
    ∃ (S : ExecAdversary n In Out NetQ₂ NetR₂ AdvQ AdvR) (pS : Polynomial ℕ),
      S.PolyBounded pS ∧
        ∀ pZ : Polynomial ℕ, ∃ ν : ℕ → ℝ≥0, Negligible ν ∧
          ∀ (C : Finset (Fin n)) (Z : Environment n In Out AdvQ AdvR),
            Z.PolyBounded pZ → ∀ (κ : ℕ) (z : List Bool), advantage π φ A S C Z κ z ≤ ν κ

/-- Call-bounded statistical UC realization with negligible error: protocol `π` emulates the ideal
protocol of `F` under `Emulates` (call-bounded, computationally unbounded participants; distinct
from computational strict-PPT `Cslib.Crypto.Protocols.UC.Computational.EmulatesOn`). This is UC
realization of [Canetti2020] (ePrint revision of February 11, 2020), Definition 20, p. 58, with
`Emulates` in place of Definition 9's UC emulation (see `Emulates` for the differences), and
without Definition 20's further requirement that `π` be subroutine-respecting. Like `Emulates`, it
is novel to this library: it is not source-identical, and no implication to or from Definition 20
is established here. It is plausible for the same reasons (`Realizes.compose`,
`not_realizes_fcom`). -/
abbrev Realizes (π : Protocol n In Out NetQ NetR) (F : IdealFunctionality n In Out BackQ BackR) :
    Prop :=
  Emulates π F.toProtocol

/-- Concrete emulation whose errors are negligible for all budgets is emulation. -/
theorem EmulatesWithin.emulates {π : Protocol n In Out NetQ₁ NetR₁}
    {φ : Protocol n In Out NetQ₂ NetR₂} {g : Polynomial ℕ}
    {ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0} (h : EmulatesWithin π φ g ε)
    (hε : ∀ pA pZ, Negligible (ε pA pZ)) : Emulates π φ := by
  intro AdvQ AdvR A pA hA
  obtain ⟨S, pS, hS, _, hadv⟩ := h AdvQ AdvR A pA hA
  exact ⟨S, pS, hS, fun pZ => ⟨ε pA pZ, hε pA pZ, fun C Z hZ κ z => hadv C Z pZ hZ κ z⟩⟩

namespace Emulates

/-- Every protocol emulates itself. -/
theorem refl (π : Protocol n In Out NetQ NetR) : Emulates π π :=
  (EmulatesWithin.refl π).emulates fun _ _ => negligible_zero

/-- UC emulation is transitive. -/
theorem trans {π₁ : Protocol n In Out NetQ₁ NetR₁} {π₂ : Protocol n In Out NetQ₂ NetR₂}
    {π₃ : Protocol n In Out NetQ₃ NetR₃} (h₁₂ : Emulates π₁ π₂) (h₂₃ : Emulates π₂ π₃) :
    Emulates π₁ π₃ := by
  intro AdvQ AdvR A pA hA
  obtain ⟨S₂, pS₂, hS₂, hadv₁₂⟩ := h₁₂ AdvQ AdvR A pA hA
  obtain ⟨S₃, pS₃, hS₃, hadv₂₃⟩ := h₂₃ AdvQ AdvR S₂ pS₂ hS₂
  refine ⟨S₃, pS₃, hS₃, fun pZ => ?_⟩
  obtain ⟨ν₁₂, hν₁₂, h₁⟩ := hadv₁₂ pZ
  obtain ⟨ν₂₃, hν₂₃, h₂⟩ := hadv₂₃ pZ
  refine ⟨ν₁₂ + ν₂₃, hν₁₂.add hν₂₃, fun C Z hZ κ z => ?_⟩
  exact (advantage_triangle π₁ π₂ π₃ A S₂ S₃ C Z κ z).trans
    (add_le_add (h₁ C Z hZ κ z) (h₂ C Z hZ κ z))

end Emulates

end Cslib.Crypto.Protocols.UC
