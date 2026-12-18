/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.KernelOnWords
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.KernelTransducer
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.ExtendCursor
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.NormalForm
import CslibFrontier.Tactic.FinIndex
import Mathlib.Data.Fin.Tuple.Embedding
import Mathlib.Tactic.FinCases

/-! # Running tidy machines on selected work tapes

The embedded `onWords` specification stores the output on the selected tape while preserving
all other tape words. The encoded-function specializations give time and space bounds for
running their machine witnesses on selected tape layouts.
-/

namespace Turing.MultiTapeTM

open Cslib

/-- **`onWords` on embedded tapes**, with every other tape arbitrary: the input on the tape
selected for the input of `onWords`, its other tapes blank. -/
public theorem transformsTapes_onWords_embed {k K : ℕ} {Symbol S : Type*}
    {tm : MultiTapeTM k Symbol S}
    {x y : List Symbol} {t s : ℕ}
    (h : TransformsTapes tm (fun inp ws => inp = x ∧ ws = fun _ => [])
      (fun _ _ ws' e => ws' = (fun _ => []) ∧ e = y) t s) (mark : Symbol)
    (e : Fin (k + 1 + 2) ↪ Fin K) :
    TransformsTapes ((tm.onWords mark).extendTapes e)
      (fun _ ws => ws (e (Fin.natAdd (k + 1) 0)) = x ∧
        ∀ j ≠ Fin.natAdd (k + 1) 0, ws (e j) = [])
      (fun _ ws ws' em => ws' = Function.update ws (e ((Fin.last k).castAdd 2)) y ∧ em = [])
      (t + y.length + 6) (s + 2 * x.length + 2 * y.length + 3 * k + 18 + (K - (k + 1 + 2))) := by
  refine ((ComputesTidilyInTimeAndSpace.onWords mark h).extendTapes e).imp
    (fun _ ws ⟨hx, hb⟩ => ?_)
    (fun _ ws ws' _ _ ⟨⟨hv, hy⟩, hx⟩ => ⟨?_, hy⟩) le_rfl le_rfl
  · funext j
    by_cases hj : j = Fin.natAdd (k + 1) 0
    · subst hj
      simp [hx]
    · rw [Function.update_of_ne hj]
      exact hb j hj
  · funext l
    by_cases hl : l ∈ Set.range e
    · obtain ⟨j, rfl⟩ := hl
      have : ws' (e j) = Function.update (fun j => ws (e j)) ((Fin.last k).castAdd 2) y j :=
        congrFun hv j
      rw [this]
      by_cases hj : j = (Fin.last k).castAdd 2
      · subst hj
        simp
      · rw [Function.update_of_ne hj, Function.update_of_ne (e.injective.ne hj)]
    · rw [hx l hl, Function.update_of_ne fun h => hl ⟨_, h.symm⟩]

/-- Select scratch tapes from the first block and the output, input and marker tapes from
the second block for a buffered word computation. -/
public def onWordsTapes {n k b : ℕ} (scratch : Fin k ↪ Fin n)
    (ports : Fin 3 ↪ Fin b) : Fin (k + 3) ↪ Fin (n + b) :=
  Fin.Embedding.append (x := scratch.trans (Fin.castAddEmb b))
    (y := ports.trans (Fin.natAddEmb n)) (by
      rw [Set.disjoint_left]
      rintro _ ⟨i, rfl⟩ ⟨j, h⟩
      exact Fin.castAdd_ne_natAdd (scratch i) (ports j) h.symm)

/-- Indices in the first block access the selected scratch tapes. -/
public theorem onWordsTapes_left {n k b : ℕ} (scratch : Fin k ↪ Fin n)
    (ports : Fin 3 ↪ Fin b) (i : Fin k) :
    onWordsTapes scratch ports (i.castAdd 3) = (scratch i).castAdd b := by
  simp only [onWordsTapes, Fin.Embedding.coe_append, Fin.append_left]
  rfl

/-- Indices in the second block access the fixed ports. -/
public theorem onWordsTapes_right {n k b : ℕ} (scratch : Fin k ↪ Fin n)
    (ports : Fin 3 ↪ Fin b) (i : Fin 3) :
    onWordsTapes scratch ports (Fin.natAdd k i) = Fin.natAdd n (ports i) := by
  simp only [onWordsTapes, Fin.Embedding.coe_append, Fin.append_right]
  rfl

/-- In an `onWordsTapes` layout, the source is the second fixed port. -/
public theorem onWordsTapes_source {n k b : ℕ} (scratch : Fin k ↪ Fin n)
    (ports : Fin 3 ↪ Fin b) :
    onWordsTapes scratch ports (Fin.natAdd (k + 1) (0 : Fin 2)) =
      Fin.natAdd n (ports 1) := by
  exact onWordsTapes_right scratch ports 1

/-- In an `onWordsTapes` layout, the result is the first fixed port. -/
public theorem onWordsTapes_target {n k b : ℕ} (scratch : Fin k ↪ Fin n)
    (ports : Fin 3 ↪ Fin b) :
    onWordsTapes scratch ports ((Fin.last k).castAdd 2) = Fin.natAdd n (ports 0) := by
  rw [show (Fin.last k).castAdd 2 = Fin.natAdd k (0 : Fin 3) from rfl]
  exact onWordsTapes_right scratch ports 0

/-- A fixed slot outside the ports is untouched by a buffered word computation. -/
public theorem onWordsTapes_avoids {n k b : ℕ} (scratch : Fin k ↪ Fin n)
    (ports : Fin 3 ↪ Fin b) (fixed : Fin b) (h : ∀ j, ports j ≠ fixed)
    (i : Fin (k + 3)) : onWordsTapes scratch ports i ≠ Fin.natAdd n fixed := by
  induction i using Fin.addCases with
  | left i =>
    rw [onWordsTapes_left]
    exact Fin.castAdd_ne_natAdd (scratch i) fixed
  | right i =>
    rw [onWordsTapes_right]
    exact fun hi => h i ((Fin.natAddEmb n).injective hi)

/-- The selected tapes start blank apart from the input word of `onWords`. -/
@[expose] public def onWordsRegisters {Symbol : Type*} (k : ℕ) (word : List Symbol) :
    Fin (k + 3) → List Symbol :=
  Function.update (fun _ => []) (Fin.natAdd (k + 1) (0 : Fin 2)) word

/-- Writing the source word on selected blank tapes prepares the registers for `onWords`. -/
public theorem onWordsRegisters_update_source {K s : ℕ} {Symbol : Type*}
    (registers : Fin (s + 3) ↪ Fin K) (tapes : Fin K → ℤ → Option Symbol)
    (source : Fin K) (word : List Symbol)
    (hsource : registers (Fin.natAdd (s + 1) (0 : Fin 2)) = source)
    (hblank : ∀ i, tapes (registers i) = tapeOfList []) (i : Fin (s + 3)) :
    Function.update tapes source (tapeOfList word) (registers i) =
      tapeOfList (onWordsRegisters s word i) := by
  rw [← hsource]
  by_cases h : i = Fin.natAdd (s + 1) (0 : Fin 2)
  · subst i
    simp [onWordsRegisters]
  · simp [onWordsRegisters, h, registers.injective.ne h, hblank]

/-- Run a tidy input-to-output computation on prepared work registers at arbitrary tape
positions outside the selection. Only the result tape changes. -/
public theorem ComputesTidilyInTimeAndSpace.runsBetween_onWords {k K : ℕ} {Symbol S : Type*}
    {tm : MultiTapeTM k Symbol S} {word result : List Symbol} {t s : ℕ}
    (h : tm.ComputesTidilyInTimeAndSpace word result t s) (mark : Symbol)
    (e : Fin (k + 3) ↪ Fin K) {x : List Symbol} (c : Cfg K Symbol Unit x)
    (hwords : ∀ i, c.workTapes (e i) = tapeOfList (onWordsRegisters k word i))
    (hheads : ∀ i, c.workTapePos (e i) = 0) :
    RunsBetween ((tm.onWords mark).freezeInput.extendTapes e) c
      { c with
        workTapes := Function.update c.workTapes (e ((Fin.last k).castAdd 2)) (tapeOfList result) }
      (t + result.length + 6)
      (s + 2 * word.length + 2 * result.length + 3 * k + 18 + (K - (k + 3))) := by
  let out := (Fin.last k).castAdd 2
  let ws := onWordsRegisters k word
  have hcall := ((h.onWords mark).words
    (fun _ => rfl) (fun _ _ _ h => h)).freezeInput x c.inputPos.val
  change TransformsWordsAt _ _ _ _ ws (Function.update ws out result) [] _ _ at hcall
  exact TransformsWordsAt.runsBetween_update e c hcall hwords hheads

/-- Realize a polynomial-time function on selected work registers while preserving the input
cursor and every tape except its result tape. The bound includes the encoded result length. -/
public theorem ComputableInPolyTime.exists_runsBetween_onWords {α β : Type}
    {encIn : α ↪ List Bool} {encOut : β ↪ List Bool} {f : α → β}
    (h : ComputableInPolyTime f encIn encOut) (mark : Bool) :
    ∃ (scratch factor degree : ℕ), ∀ {K : ℕ} (registers : Fin (scratch + 3) ↪ Fin K),
      ∃ (State : Type) (_ : Finite State) (tm : MultiTapeTM K Bool State),
        ∀ {input : List Bool} (c : Cfg K Bool Unit input) (a : α),
          let word := encIn a
          let result := encOut (f a)
          let cost := factor * (word.length + 1) ^ degree
          (∀ i, c.workTapes (registers i) = tapeOfList (onWordsRegisters scratch word i)) →
          (∀ i, c.workTapePos (registers i) = 0) →
          RunsBetween tm c
            { c with
              workTapes := Function.update c.workTapes
                (registers ((Fin.last scratch).castAdd 2)) (tapeOfList result) }
            (cost + result.length + 6)
            (cost + 2 * word.length + 2 * result.length + 3 * scratch + 18 +
              (K - (scratch + 3))) := by
  obtain ⟨C, D, s, State, _, encoder, hencoder⟩ := Internal.NormalForm.polyTime h
  exact ⟨s, C, D, fun registers => ⟨_, inferInstance,
    (encoder.onWords mark).freezeInput.extendTapes registers,
    fun c a => (hencoder a).runsBetween_onWords mark registers c⟩⟩

/-- Control for a projection from one buffered work word to another. -/
public abbrev WorkWordProjectionState (Symbol Q : Type*) :=
  MarkWorkState ⊕ ((((Q × Option Symbol × Bool) ⊕ RewindState) ⊕ RewindWorkState) ⊕ MarkWorkState)

/-- Run a transducer on a buffered word, using a blank destination and one scratch tape.
The embedding selects the destination, source and scratch in that order. -/
public noncomputable def Transducer.projectWorkWord {k : ℕ} {Symbol Q : Type*}
    (τ : Transducer Symbol Q) (mark : Symbol) (e : Fin 3 ↪ Fin k) :
    MultiTapeTM k Symbol (WorkWordProjectionState Symbol Q) :=
  (((τ.toTM.seq (rewindInput Symbol)).onWords mark).extendTapes e).freezeInput

/-- Project a buffered word while retaining the source word, the input cursor and all
unselected work words. The selected heads start and finish at their word origins. -/
public theorem Transducer.transformsWordsAt_projectWorkWord {k : ℕ} {Symbol Q : Type*}
    (τ : Transducer Symbol Q) (mark : Symbol) (e : Fin 3 ↪ Fin k)
    (input : List Symbol) (pos : ℕ) (ws : Fin k → List Symbol)
    (hdest : ws (e 0) = []) (hscratch : ws (e 2) = []) :
    let src := ws (e 1)
    let dst := τ.run τ.q₀ src
    TransformsWordsAt (τ.projectWorkWord mark e) input pos pos ws
      (Function.update ws (e 0) dst) []
      (4 * src.length + dst.length + 14) (2 * src.length + 2 * dst.length + 18 + (k - 3)) := by
  dsimp only
  have he := (transformsTapes_onWords_embed (τ.computesTidily (ws (e 1))) mark e).freezeInput
  have hb : ∀ j : Fin 3, j ≠ 1 → ws (e j) = [] := by
    intro j hj
    fin_cases j
    · exact hdest
    · exact (hj rfl).elim
    · exact hscratch
  have ht := he.wordsAt (x := input) (p := pos) (p' := pos)
    (fun _ _ => ⟨rfl, hb⟩) fun _ _ _ _ hp ⟨rfl, hw, hem⟩ => ⟨hp, hw, hem⟩
  exact ht.mono (by omega) (by omega)

/-- Realize a fixed finite family of word computations on the same input. The first
`tapes` work words hold their respective results; the extra scratch tapes are blank
at the end. Every head is reset, no output is emitted, and the total cost is linear
in the common bound for the individual computations. -/
public theorem ComputableInOWithOutput.exists_loadWorkWords {α : Type} {tapes : ℕ}
    {enc : α ↪ List Bool} {word : Fin tapes → α → List Bool} {B : α → ℕ}
    (hword : ∀ i, ComputableInOWithOutput (word i) enc encBits B B) :
    ∃ (scratch C : ℕ) (Q : Type) (_ : Finite Q) (tm : MultiTapeTM (tapes + scratch) Bool Q),
      ∀ a, TransformsTapes tm (fun input ws => input = enc a ∧ ws = fun _ => [])
        (fun _ _ ws out => ws = Fin.append (fun i => word i a) (fun _ => []) ∧ out = [])
        (C * (B a + 1)) (C * (B a + 1)) := by
  classical
  choose c hex hsize using fun i => Internal.NormalForm.inO (hword i)
  choose k Q hQ tm hrun using hex
  let scratch := Finset.univ.sup k
  let K := tapes + scratch
  have hk (i : Fin tapes) : k i ≤ scratch := Finset.le_sup (Finset.mem_univ i)
  let place (i : Fin tapes) : Fin (k i + 1) → Fin K :=
    Fin.lastCases (i.castAdd scratch) (fun j => Fin.natAdd tapes (j.castLE (hk i)))
  let ports (i : Fin tapes) : Fin (k i + 1) ↪ Fin K := ⟨place i, by
      intro l r e
      dsimp only [place] at e
      induction l using Fin.lastCases <;> induction r using Fin.lastCases <;>
        fin_index [Fin.lastCases_last, Fin.lastCases_castSucc]⟩
  let words (s : Finset (Fin tapes)) (a : α) : Fin K → List Bool :=
    Fin.append (fun i => if i ∈ s then word i a else []) (fun _ => [])
  have prep (s : Finset (Fin tapes)) : ∃ (C : ℕ) (S : Type) (_ : Finite S)
      (M : MultiTapeTM K Bool S), ∀ a,
      TransformsTapes M (fun input ws => input = enc a ∧ ws = fun _ => [])
        (fun _ _ ws out => ws = words s a ∧ out = [])
        (C * (B a + 1)) (C * (B a + 1)) := by
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨K + 1, _, inferInstance, nop K Bool, fun a => ?_⟩
      have hb : K + 1 ≤ (K + 1) * (B a + 1) := Nat.le_mul_of_pos_right _ (by omega)
      refine (transformsTapes_nop K Bool).imp (fun _ _ _ => trivial) ?_ (by omega) (by omega)
      rintro _ _ _ _ ⟨_, rfl⟩ ⟨rfl, rfl⟩
      refine ⟨funext (Fin.addCases ?_ ?_), rfl⟩ <;> simp [words]
    | insert i s hi ih =>
      obtain ⟨A, S, hS, M, hM⟩ := ih
      let _ : Finite (Q i) := hQ i
      let D := 3 * c i + K + 4
      refine ⟨A + D, _, inferInstance, M.seq ((tm i).outputToWord.extendTapes (ports i)),
        fun a => ?_⟩
      have hone := (hrun i a).outputToWord_extendTapes (ports i)
      have hblank (j : Fin (k i + 1)) : words s a (ports i j) = [] := by
        induction j using Fin.lastCases with
        | last =>
          change words s a (place i (Fin.last (k i))) = []
          simp [place, words, hi]
        | cast j =>
          change words s a (place i j.castSucc) = []
          simp [place, words]
      have hupdate : Function.update (words s a) (ports i (Fin.last (k i))) (word i a) =
          words (insert i s) a := by
        have hport : ports i (Fin.last (k i)) = i.castAdd scratch := by
          change place i (Fin.last (k i)) = _
          exact Fin.lastCases_last
        rw [hport]
        funext j
        induction j using Fin.addCases with
        | left j =>
          by_cases h : j = i
          · subst j
            simp [words]
          · have he : j.castAdd scratch ≠ i.castAdd scratch := (Fin.castAdd_injective _ _).ne h
            simp [words, Function.update_of_ne he, Finset.mem_insert, h]
        | right j =>
          have h : Fin.natAdd tapes j ≠ i.castAdd scratch := by fin_index
          simp [words, Function.update_of_ne h]
      have ho : (word i a).length ≤ c i * (B a + 1) := by simpa only [encBits_apply] using hsize i a
      have hd : D * (B a + 1) = 3 * (c i * (B a + 1)) + (K + 4) * (B a + 1) := by
        simp only [D, Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
      have hK : K + 4 ≤ (K + 4) * (B a + 1) := Nat.le_mul_of_pos_right _ (by omega)
      simp only [encBits_apply] at hone
      have phase := transformsTapes_seq (hM a) hone (by
        rintro _ _ _ _ ⟨rfl, _⟩ ⟨rfl, _⟩
        exact ⟨rfl, hblank⟩)
      refine phase.imp (fun _ _ h => h) ?_ ?_ ?_
      · rintro _ _ _ _ _ ⟨_, _, _, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl⟩
        exact ⟨hupdate, rfl⟩
      · rw [Nat.add_mul, hd]
        omega
      · have hkK : k i ≤ K := (hk i).trans (Nat.le_add_left _ _)
        rw [Nat.add_mul, hd]
        omega
  obtain ⟨C, S, hS, M, hM⟩ := prep Finset.univ
  exact ⟨scratch, C, S, hS, M, fun a => by simpa only [words, Finset.mem_univ, ite_true] using hM a⟩

section Tapes

variable {β δ : Type*} {k K : ℕ} {S : Type*} {tm : MultiTapeTM k Bool S} {encB : β ↪ List Bool}
  {encD : δ ↪ List Bool} {f : β → δ} {t s : β → ℕ}

/-- A tidy machine writing its output to tape `V`. -/
public lemma transformsTapes_outputToWord (h : ComputesFunTidilyInTimeAndSpace tm encB encD f t s)
    {e : Fin (k + 1) ↪ Fin K} {V : Fin K} (he : e (Fin.last k) = V) (b : β) :
    TransformsTapes (tm.outputToWord.extendTapes e) (fun inp ws => inp = encB b ∧ ws = fun _ => [])
      (fun _ _ ws' em => ws' = Function.update (fun _ => []) V (encD (f b)) ∧ em = [])
      (t b + (encD (f b)).length + 2) (s b + 2 * (encD (f b)).length + 2 * K + 3) := by
  have hk : k + 1 ≤ K := by simpa using Fintype.card_le_of_embedding e
  have h' := ((h b).outputToWord.imp
      (P' := fun inp ws => inp = encB b ∧ ws = Function.update (fun _ => []) (Fin.last k) [])
      (Q' := fun _ ws ws' em => ws' = Function.update ws (Fin.last k) (encD (f b)) ∧ em = [])
      (fun _ _ ⟨hin, hws⟩ => ⟨hin, by simp [hws]⟩)
      (fun _ _ _ _ ⟨_, hws⟩ ⟨hws', he⟩ => ⟨by simp [hws', hws], he⟩) le_rfl le_rfl
    ).extendTapes_update e
  rw [he] at h'
  exact h'.imp (fun _ _ ⟨hin, hws⟩ => ⟨hin, by simp [hws]⟩)
    (fun _ _ _ _ ⟨_, hws⟩ ⟨hws', he⟩ => ⟨by simp [hws', hws], he⟩) le_rfl (by omega)

/-- A tidy machine run on the word on tape `V`, emitting its output. -/
public lemma transformsTapes_inputFromWord_fun
    (h : ComputesFunTidilyInTimeAndSpace tm encB encD f t s)
    {e : Fin (k + 2) ↪ Fin K} {V : Fin K} (he : e (Fin.natAdd k 0) = V) (b : β) :
    TransformsTapes ((tm.inputFromWord true).extendTapes e)
      (fun _ ws => ws = Function.update (fun _ => []) V (encB b))
      (fun _ ws ws' em => ws' = ws ∧ em = encD (f b))
      (t b + 4) (s b + 2 * (encB b).length + 3 * K + 10) := by
  have hk : k + 2 ≤ K := by simpa using Fintype.card_le_of_embedding e
  exact ((h b).inputFromWord_extendTapes true he).imp (fun _ _ h => h) (fun _ _ _ _ _ h => h)
    le_rfl (by omega)

/-- A tidy machine run on the word on tape `V`, writing its output to tape `O`. -/
public lemma transformsTapes_onWords (h : ComputesFunTidilyInTimeAndSpace tm encB encD f t s)
    {e : Fin (k + 1 + 2) ↪ Fin K} {V O : Fin K} (hi : e (Fin.natAdd (k + 1) 0) = V)
    (ho : e ((Fin.last k).castAdd 2) = O) (b : β) :
    TransformsTapes ((tm.onWords true).extendTapes e)
      (fun _ ws => ws = Function.update (fun _ => []) V (encB b))
      (fun _ ws ws' em => ws' = Function.update ws O (encD (f b)) ∧ em = [])
      (t b + (encD (f b)).length + 6)
      (s b + 2 * (encB b).length + 2 * (encD (f b)).length + 4 * K + 15) := by
  have hk : k + 1 + 2 ≤ K := by simpa using Fintype.card_le_of_embedding e
  exact ((h b).onWords_extendTapes true hi ho).imp (fun _ _ h => h) (fun _ _ _ _ _ h => h)
    le_rfl (by omega)

end Tapes

end Turing.MultiTapeTM
