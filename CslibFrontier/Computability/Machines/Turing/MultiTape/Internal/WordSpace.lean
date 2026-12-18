/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Combinators.StreamFold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OnWords
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.NormalForm
import Mathlib.Tactic.Linarith

/-!
# Executing linear-space functions on designated work words

Compile plain linear-space functions as work-tape subroutines. The caller chooses the number
of tapes and designated work words after collecting the scratch tape requirements of all its
callbacks. The running times are existential and each routine returns its heads to the origins.
-/

public section

namespace Turing.MultiTapeTM.ComputableInSpaceWithOutput

variable {α β : Type} {encIn : α ↪ List Bool} {encOut : β ↪ List Bool}

/-- Compute a word from a designated work tape, leaving the source intact and writing the
result to a second tape. The physical input can be frozen at the caller's cursor. -/
theorem exists_writeWork {f : α → β}
    (hf : ComputableInSpaceWithOutput f encIn encOut fun a => (encIn a).length) :
    ∃ minTapes, ∀ K ≥ minTapes, ∀ V O : Fin K, V ≠ O →
      ∃ (State : Type) (_ : Finite State) (tm : MultiTapeTM K Bool State) (time : α → ℕ) (c : ℕ),
        ∀ a, TransformsTapes tm
          (fun _ ws => ws = Function.update (fun _ => []) V (encIn a))
          (fun _ ws ws' e => ws' = Function.update ws O (encOut (f a)) ∧ e = [])
          (time a) (c * ((encIn a).length + 1)) := by
  obtain ⟨T, hT⟩ := hf.exists_inO
  obtain ⟨b, ⟨k, State, _, tm, htm⟩, hlen⟩ := Internal.NormalForm.inO hT
  refine ⟨k + 1 + 2, ?_⟩
  intro K hK V O hVO
  obtain ⟨e, hi, ho⟩ := Fin.exists_embedding_eq₂ hK (i := Fin.natAdd (k + 1) (0 : Fin 2))
    (o := (Fin.last k).castAdd 2) (by simp [Fin.ext_iff]) hVO
  refine ⟨_, inferInstance, (tm.onWords true).extendTapes e,
    fun a => b * (T a + 1) + (encOut (f a)).length + 6, 3 * b + 4 * K + 17, fun a => ?_⟩
  exact (transformsTapes_onWords htm hi ho a).imp (fun _ _ h => h)
    (fun _ _ _ _ _ h => h) le_rfl (by have := hlen a; nlinarith)

/-- Read a linear-space function's argument from a designated tape and stream its result,
leaving the work words intact. -/
theorem exists_emitWork {f : α → List Bool}
    (hf : ComputableInSpaceWithOutput f encIn encBits fun a => (encIn a).length) :
    ∃ minTapes, ∀ K ≥ minTapes, ∀ V : Fin K,
      ∃ (State : Type) (_ : Finite State) (tm : MultiTapeTM K Bool State) (time : α → ℕ) (c : ℕ),
        ∀ a, TransformsTapes tm
          (fun _ ws => ws = Function.update (fun _ => []) V (encIn a))
          (fun _ ws ws' e => ws' = ws ∧ e = f a) (time a) (c * ((encIn a).length + 1)) := by
  obtain ⟨T, hT⟩ := hf.exists_inO
  obtain ⟨b, ⟨k, State, _, tm, htm⟩, _⟩ := Internal.NormalForm.inO hT
  refine ⟨k + 2, ?_⟩
  intro K hK V
  obtain ⟨e, he⟩ := Fin.exists_embedding_eq hK (Fin.natAdd k (0 : Fin 2)) V
  refine ⟨_, inferInstance, (tm.inputFromWord true).extendTapes e,
    fun a => b * (T a + 1) + 4, b + 3 * K + 12, fun a => ?_⟩
  exact (transformsTapes_inputFromWord_fun htm he a).imp (fun _ _ h => h)
    (fun _ _ _ _ _ h => h) le_rfl (by nlinarith)

/-- Stream a linear-space result, then replace the designated word with a linear-space update.
Both callbacks read the same old word. The other work tapes are left blank. -/
theorem exists_replaceWork {f : α → β} {g : α → List Bool}
    (hf : ComputableInSpaceWithOutput f encIn encOut fun a => (encIn a).length)
    (hg : ComputableInSpaceWithOutput g encIn encBits fun a => (encIn a).length) :
    ∃ minTapes, ∀ K ≥ minTapes, ∀ V N F : Fin K, V ≠ N → V ≠ F → N ≠ F →
      ∃ (State : Type) (_ : Finite State) (tm : MultiTapeTM K Bool State) (time : α → ℕ) (c : ℕ),
        ∀ a, TransformsWords tm (Function.update (fun _ => []) V (encIn a))
          (Function.update (fun _ => []) V (encOut (f a))) (g a) (time a)
          (c * ((encIn a).length + 1)) := by
  obtain ⟨n, hn⟩ := exists_writeWork hf
  obtain ⟨e, he⟩ := exists_emitWork hg
  obtain ⟨b, hlen⟩ := hf.length_le
  refine ⟨max n e, ?_⟩
  intro K hK V N F hVN hVF hNF
  obtain ⟨SN, _, tmN, tN, cN, hN⟩ := hn K (by omega) V N hVN
  obtain ⟨SE, _, tmE, tE, cE, hE⟩ := he K (by omega) V
  refine ⟨_, inferInstance, frozenRound tmE tmN V N F hVN hVF hNF,
    fun a => tE a + (tN a + (3 * ((encIn a).length + 1) +
      ((3 * (encOut (f a)).length + 10) + 3 * ((encOut (f a)).length + 1)))),
    cE + cN + 12 * b + 8 * K + 40, fun a => ?_⟩
  have h := transformsTapes_frozenRound hVN hVF hNF (hE a) (hN a)
  exact ((h.imp (fun _ _ h => h) (fun _ _ _ _ _ h => h) le_rfl
    (by have := hlen a; nlinarith)).words (fun _ => rfl) (fun _ _ _ h => h))

end Turing.MultiTapeTM.ComputableInSpaceWithOutput
