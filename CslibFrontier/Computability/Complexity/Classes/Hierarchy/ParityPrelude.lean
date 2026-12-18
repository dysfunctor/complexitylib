/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Hierarchy.ParityBudget
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.WorkTranscript.VerifiedRound
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OnWords
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolynomialPadding
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.LinearCodecPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.PolyTime
import Mathlib.Tactic.FinCases

/-!
# Loading the parity diagonal's work words

Load the unary certificate length and round fuel, the decoded verifier's lookup and
replay templates, and the framed diagonal input. Each register uses the same deterministic
input, with shared scratch tapes restored between writes. All heads finish at their origins.
-/

namespace Cslib.Complexity.Diagonal

open Encoding (encProd delimit undelimit)
open Turing Turing.MultiTapeTM Turing.MultiTapeTM.Universal WorkTranscriptRow

variable {K g s f r a m o : ℕ} {layout : TranscriptRoundTapes K g s f r a m o}

private noncomputable def fixedWord (layout : TranscriptRoundTapes K g s f r a m o)
    (reserve : Fin 10 ↪ Fin K) (i : Fin K) (d : Desc) : List Bool :=
  open scoped Classical in
  if i = layout.read.guess 0 then encUnary (2 * d.tapes)
  else if i = layout.read.append.key 0 then eDesc d
  else if i = layout.read.append.key 1 then encUnary d.q₀
  else if i = layout.read.append.sample 1 then peekWord none
  else if i = layout.read.append.request 0 then encUnary (descLen d + 2)
  else if h : i ∈ Set.range reserve then verdictReserveWords (descLen d + 2) d.tapes h.choose
  else []

private theorem fixedWord_of_not_mem_carry
    (reserve : Fin 10 ↪ Fin K) (i : Fin K) (d : Desc)
    (hguess : i ≠ layout.read.guess 0) (hcarry : i ∉ layout.read.append.carryRegisters) :
    fixedWord layout reserve i d =
      if h : i ∈ Set.range reserve then verdictReserveWords (descLen d + 2) d.tapes h.choose
      else [] := by
  classical
  have ne (j : Fin K) (hj : j ∈ layout.read.append.carryRegisters) : i ≠ j :=
    fun h => hcarry (h.symm ▸ hj)
  have key0 := ne (layout.read.append.key 0) (by simp [LookupAppendTapes.carryRegisters])
  have key1 := ne (layout.read.append.key 1) (by simp [LookupAppendTapes.carryRegisters])
  have sample := ne (layout.read.append.sample 1) (by simp [LookupAppendTapes.carryRegisters])
  have width := ne (layout.read.append.request 0) (by simp [LookupAppendTapes.carryRegisters])
  simp only [fixedWord, ite_eq_right hguess, ite_eq_right key0, ite_eq_right key1,
    ite_eq_right sample, ite_eq_right width]

private theorem computableInPolyTime_fixedWord (layout : TranscriptRoundTapes K g s f r a m o)
    (reserve : Fin 10 ↪ Fin K) (i : Fin K) :
    ComputableInPolyTime (fixedWord layout reserve i) eDesc encBits := by
  classical
  have ht : ComputableInPolyTime Desc.tapes eDesc encUnary := by fun_prop
  have hq : ComputableInPolyTime Desc.q₀ eDesc encUnary := by fun_prop
  unfold fixedWord
  split
  · apply ComputableInPolyTime.encoding_comp (output := encUnary)
    fun_prop
  split
  · exact ComputableInPolyTime.of_eq fun _ => rfl
  split
  · exact hq.encoding_comp
  split
  · exact ComputableInPolyTime.const (peekWord none)
  split
  · exact (ComputableInPolyTime.unary_add' (ComputableInPolyTime.encoding_length eDesc)
      (ComputableInPolyTime.const 2)).encoding_comp
  split
  · exact computableInPolyTime_verdictReserveWord _
  · exact ComputableInPolyTime.const []

private def parityDesc (x : List Bool) : Desc :=
  decodeDesc (if shortDesc (undelimit x) then undelimit (undelimit x) else [])

private def fuel (bound overhead : ℕ → ℕ) (x : List Bool) : ℕ :=
  bound x.length / (overhead (undelimit x).length + 1)

private noncomputable def controllerWord (timed : TimedRoundTapes layout)
    (reserve : Fin 10 ↪ Fin K) (bound overhead : ℕ → ℕ) (x : List Bool) (i : Fin K) : List Bool :=
  if i = timed.clock 2 then encUnary (fuel bound overhead x)
  else if i = timed.clock 3 then
    if shortDesc (undelimit x) then (encUnary (fuel bound overhead x)).take 1 else []
  else fixedWord layout reserve i (parityDesc x)

private theorem controllerWord_eq_nil (timed : TimedRoundTapes layout)
    (reserve : Fin 10 ↪ Fin K) (bound overhead : ℕ → ℕ) (x : List Bool) (i : Fin K)
    (hfuel : i ≠ timed.clock 2) (hlive : i ≠ timed.clock 3)
    (hguess : i ≠ layout.read.guess 0) (hcarry : i ∉ layout.read.append.carryRegisters)
    (hreserve : i ∉ Set.range reserve) :
    controllerWord timed reserve bound overhead x i = [] := by
  simp only [controllerWord, ite_eq_right hfuel, ite_eq_right hlive,
    fixedWord_of_not_mem_carry reserve i _ hguess hcarry, dite_eq_right hreserve]

/-- The diagonal verifier's work words before placing the left boundary markers.
The five extra words hold the certificate length, its marker and guess destination,
then the framed input and its marker. -/
public noncomputable def parityWorkWords (timed : TimedRoundTapes layout)
    (reserve : Fin 10 ↪ Fin K) (bound overhead : ℕ → ℕ) (x : List Bool) :
    Fin (K + 5) → List Bool :=
  Fin.append
    (controllerWord timed reserve bound overhead x)
    ![encUnary (fuel bound overhead x / ((undelimit x).length + 1)), [], [], delimit x, []]

/-- The extra words hold the certificate budget and the framed input, with blank scratch. -/
public theorem parityWorkWords_aux (timed : TimedRoundTapes layout)
    (reserve : Fin 10 ↪ Fin K) (bound overhead : ℕ → ℕ) (x : List Bool) (i : Fin 5) :
    let envelope := undelimit x
    let J := bound x.length / (overhead envelope.length + 1)
    parityWorkWords timed reserve bound overhead x (Fin.natAdd K i) =
      ![encUnary (J / (envelope.length + 1)), [], [], delimit x, []] i := by
  simp only [parityWorkWords, Fin.append_right, fuel]

/-- The verifier's read scanner marker tape is initially blank. -/
public theorem parityWorkWords_scanMarker (timed : TimedRoundTapes layout)
    (reserve : Fin 10 ↪ Fin K) (hreserve : ∀ i, layout.FreshTape (reserve i))
    (bound overhead : ℕ → ℕ) (x : List Bool) :
    parityWorkWords timed reserve bound overhead x ((layout.read.guess 1).castAdd 5) = [] := by
  have read : layout.read.guess 1 ∈ layout.read.registers := Or.inl (Or.inl (Or.inl ⟨1, rfl⟩))
  have n₂ : layout.read.guess 1 ≠ timed.clock 2 := fun h => (timed.fresh 0).1 (h ▸ read)
  have n₃ : layout.read.guess 1 ≠ timed.clock 3 := fun h => (timed.fresh 1).1 (h ▸ read)
  have hc : layout.read.guess 1 ∉ layout.read.append.carryRegisters :=
    fun h => layout.read.guess_not_mem_append 1
      (layout.read.append.carryRegisters_subset_registers h)
  have hr : layout.read.guess 1 ∉ Set.range reserve :=
    fun ⟨j, hj⟩ => (hreserve j).1 (hj.symm ▸ read)
  simpa only [parityWorkWords, Fin.append_left] using
    controllerWord_eq_nil timed reserve bound overhead x _ n₂ n₃
      (layout.read.guess.injective.ne (by decide)) hc hr

/-- Load the diagonal work words in time and space linear in input length plus the
original clock. The scratch tapes finish blank, and the deterministic loader emits no bits. -/
public theorem exists_loadParityWorkWords (timed : TimedRoundTapes layout)
    (reserve : Fin 10 ↪ Fin K) {bound overhead : ℕ → ℕ}
    (hbound : TimeConstructible bound) (hover : ComputableInPolyTime overhead encNat encNat) :
    ∃ (scratch C : ℕ) (Q : Type) (_ : Finite Q)
      (tm : MultiTapeTM ((K + 5) + scratch) Bool Q),
      ∀ x : List Bool,
        let B := x.length + bound x.length + 1
        TransformsTapes tm (fun input ws => input = x ∧ ws = fun _ => [])
          (fun _ _ ws out => ws = Fin.append (parityWorkWords timed reserve bound overhead x)
            (fun _ => []) ∧ out = []) (C * B) (C * B) := by
  let B (x : List Bool) := x.length + bound x.length
  have hbudgets := computableInO_parityBudgets hbound hover
  have hread : ComputableInOWithOutput encUnary encUnary encBits (fun n => (encUnary n).length)
      (fun n => (encUnary n).length) := ComputableInOWithOutput.of_eq fun _ => rfl
  have hshort :
    ComputableInOWithOutput (fun x : List Bool => shortDesc (undelimit x)) encBits encBool
      List.length List.length := by
    refine (computableInO_shortDesc.comp ComputableInOWithOutput.undelimit).mono 2 ?_ ?_ <;> intro x
    all_goals
      have hl := length_undelimit_le x
      change x.length + (undelimit x).length ≤ 2 * (x.length + 1)
      omega
  have charge {w : List Bool → List Bool}
      (h : ComputableInOWithOutput w encBits encBits List.length List.length) :
      ComputableInOWithOutput w encBits encBits B B :=
    h.mono 1 (fun x => by dsimp [B]; omega) (fun x => by dsimp [B]; omega)
  have hblank : ComputableInOWithOutput (fun _ : List Bool => []) encBits encBits B B :=
    charge
      ((ComputableInOWithOutput.constZero []).mono 1 (fun x => by simp) (fun _ => Nat.zero_le _))
  have hone : ComputableInOWithOutput (fun n => (encUnary n).take 1) encUnary encBits
      (fun n => (encUnary n).length) (fun n => (encUnary n).length) :=
    ComputableInOWithOutput.of_linear (ComputableInDegree.of_take_one fun _ => rfl)
  have hlive := hshort.ite (hone.comp_linear hbudgets.snd')
    (ComputableInOWithOutput.constZero ([] : List Bool))
  have hw (i : Fin (K + 5)) :
      ComputableInOWithOutput (fun x => parityWorkWords timed reserve bound overhead x i)
        encBits encBits B B := by
    induction i using Fin.addCases with
    | left i =>
      simp only [parityWorkWords, Fin.append_left, controllerWord]
      split
      · exact hread.comp_linear hbudgets.snd'
      split
      · refine hlive.mono 2 ?_ ?_ <;> intro x
        all_goals
          have hx : (encBits x).length = x.length := by rfl
          split <;> dsimp only [B] <;> omega
      · exact charge (computableInO_shortEnvelope
          ((computableInPolyTime_fixedWord layout reserve i).comp computableInPolyTime_decodeDesc))
    | right i =>
      simp only [parityWorkWords, Fin.append_right]
      fin_cases i
      · exact hread.comp_linear hbudgets.fst'
      · exact hblank
      · exact hblank
      · exact charge (ComputableInOWithOutput.id' (encMid := encBits)).delimit'
      · exact hblank
  exact ComputableInOWithOutput.exists_loadWorkWords hw

/-- The verifier sees the loaded controller words, with a left marker on the guess
scanner's marker tape. The physical simulated input has its own cursor. -/
@[expose] public noncomputable def parityVerifierCfg {input : List Bool}
    (p : Fin (input.length + 2)) (timed : TimedRoundTapes layout) (reserve : Fin 10 ↪ Fin K)
    (bound overhead : ℕ → ℕ) (x : List Bool) : Cfg K Bool Unit input :=
  ⟨none, p, Function.update
    (fun i => tapeOfList (parityWorkWords timed reserve bound overhead x (i.castAdd 5)))
    (layout.read.guess 1) (Function.update (fun _ => none) (-1) (some true)),
    fun _ => 0, []⟩

/-- The completion flag is blank before any simulation step. -/
public theorem parityVerifierCfg_completion {input : List Bool} (p : Fin (input.length + 2))
    (timed : TimedRoundTapes layout) (reserve : Fin 10 ↪ Fin K)
    (hreserve : ∀ i, reserve i ∉ Set.range timed.clock)
    (bound overhead : ℕ → ℕ) (x : List Bool) :
    (parityVerifierCfg p timed reserve bound overhead x).workTapeSymbols (timed.clock 4) =
      none := by
  have hg (i : Fin 3) : timed.clock 4 ≠ layout.read.guess i := fun h =>
    (timed.fresh 2).1 (h.symm ▸ Or.inl (Or.inl (Or.inl ⟨i, rfl⟩)))
  have hc : timed.clock 4 ∉ layout.read.append.carryRegisters :=
    fun h => (timed.fresh 2).1 (Or.inr (layout.read.append.carryRegisters_subset_registers h))
  have hr : timed.clock 4 ∉ Set.range reserve := fun ⟨j, hj⟩ => hreserve j ⟨4, hj.symm⟩
  have blank := controllerWord_eq_nil timed reserve bound overhead x (timed.clock 4)
    (timed.clock.injective.ne (by decide)) (timed.clock.injective.ne (by decide)) (hg 0) hc hr
  simp only [Cfg.workTapeSymbols, parityVerifierCfg, Function.update_of_ne (hg 1),
    parityWorkWords, Fin.append_left, blank, tapeOfList_nil]

/-- The writer skips every round when the envelope fails the shortness test or there
is no fuel. Its continuation cell is blank in both cases. -/
public theorem parityVerifierCfg_inactive {input : List Bool} (p : Fin (input.length + 2))
    (timed : TimedRoundTapes layout) (reserve : Fin 10 ↪ Fin K) (bound overhead : ℕ → ℕ)
    (x : List Bool) (h : shortDesc (undelimit x) ≠ true ∨
      bound x.length / (overhead (undelimit x).length + 1) = 0) :
    (parityVerifierCfg p timed reserve bound overhead x).workTapeSymbols (timed.clock 3) =
      none := by
  have hg : timed.clock 3 ≠ layout.read.guess 1 := fun h =>
    (timed.fresh 1).1 (h.symm ▸ Or.inl (Or.inl (Or.inl ⟨1, rfl⟩)))
  have h₂ : timed.clock 3 ≠ timed.clock 2 := timed.clock.injective.ne (by decide)
  simp only [Cfg.workTapeSymbols, parityVerifierCfg, Function.update_of_ne hg, parityWorkWords,
    Fin.append_left, controllerWord, ite_eq_right h₂, ite_true]
  rcases h with hn | hz
  · simp only [ite_eq_right hn, tapeOfList_nil]
  · simp only [fuel, hz, encUnary_apply, List.replicate_zero, List.take_nil, ite_self,
      tapeOfList_nil]

/-- The loaded controller words start the transcript at the decoded initial state,
with an empty log and prefix, parked fuel, live flag and blank completion flag. -/
public theorem parityVerifierCfg_ready {input : List Bool} (p : Fin (input.length + 2))
    (timed : TimedRoundTapes layout) (reset : RoundRefreshTapes timed)
    (reserve : Fin 10 ↪ Fin K)
    (fresh : ∀ i, layout.FreshTape (reserve i) ∧ reserve i ∉ Set.range timed.clock ∧
      reserve i ∉ reset.localRegisters)
    (bound overhead : ℕ → ℕ) (x : List Bool) (hshort : shortDesc (undelimit x) = true)
    (hpos : 0 < bound x.length / (overhead (undelimit x).length + 1)) :
    let d := decodeDesc (undelimit (undelimit x))
    let J := bound x.length / (overhead (undelimit x).length + 1)
    let c := parityVerifierCfg p timed reserve bound overhead x
    reset.Ready d d.q₀ (peekWord none) 0 [] [] 0 J c ∧
      c.workTapeSymbols (timed.clock 3) ≠ none ∧ c.workTapeSymbols (timed.clock 4) = none ∧
      HoldsRegisterWords reserve c (verdictReserveWords (descLen d + 2) d.tapes) := by
  classical
  intro d J c
  have hd : parityDesc x = d := by simp [parityDesc, hshort, d]
  let l := layout.read.append
  have hport (i : Fin 3) : layout.read.guess i ∈ layout.read.registers :=
    Or.inl (Or.inl (Or.inl ⟨i, rfl⟩))
  have hcarry (i : Fin K) (hi : i ∈ l.carryRegisters) : i ∈ layout.read.registers :=
    Or.inr (l.carryRegisters_subset_registers hi)
  have hclock {i : Fin K} (hi : i ∈ layout.read.registers) (j : Fin 3) :
      i ≠ timed.clock (Fin.natAdd 2 j) := fun h => (timed.fresh j).1 (h ▸ hi)
  have hfuel {i} (hi : i ∈ layout.read.registers) : i ≠ timed.clock 2 := hclock hi 0
  have hlive {i} (hi : i ∈ layout.read.registers) : i ≠ timed.clock 3 := hclock hi 1
  have hdone {i} (hi : i ∈ layout.read.registers) : i ≠ timed.clock 4 := hclock hi 2
  have haver (i : Fin K) (hi : i ∈ reset.roundRegisters) : i ∉ Set.range reserve := by
    rintro ⟨j, rfl⟩
    rcases hi with (h | h) | h
    · exact (fresh j).1.1 h
    · exact (fresh j).1.2 h
    · exact (fresh j).2.2 h
  have lookupMem (i : Fin K) (hi : i ∈ l.registers) : i ≠ layout.read.guess 1 := fun h =>
    layout.read.guess_not_mem_append 1 (h ▸ hi)
  have word (i : Fin K) (hi : i ≠ layout.read.guess 1) :
      c.workTapes i = tapeOfList (controllerWord timed reserve bound overhead x i) := by
    simp only [c, parityVerifierCfg, Function.update_of_ne hi, parityWorkWords, Fin.append_left]
  have keep (i : Fin K) (hi : i ∈ l.carryRegisters) :
      c.workTapes i = tapeOfList (fixedWord layout reserve i d) := by
    rw [word i (lookupMem i (l.carryRegisters_subset_registers hi)), controllerWord,
      ite_eq_right (hfuel (hcarry i hi)), ite_eq_right (hlive (hcarry i hi)), hd]
  have empty (i : Fin K) (hi : i ∈ reset.roundRegisters)
      (hn : i ∉ RoundRefreshTapes.retained timed) : c.workTapes i = tapeOfList [] := by
    simp only [RoundRefreshTapes.retained, List.mem_append, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
    rcases hn with ⟨g0, g1, carry, _, fuel, live, _⟩
    rw [word i g1, controllerWord_eq_nil timed reserve bound overhead x i
      fuel live g0 carry (haver i hi)]
  have hb : reset.BlankScratch c := fun i hi hn => ⟨empty i hi hn, rfl⟩
  have hbLookup (i : Fin K) (hi : i ∈ l.blankRegisters) : c.workTapes i = tapeOfList [] := by
    have happ := l.blankRegisters_subset_registers hi
    exact empty i (Or.inl (Or.inl (Or.inr happ)))
      (RoundRefreshTapes.read_not_mem_retained timed i (Or.inr happ)
        (fun h => layout.read.guess_not_mem_append 0 (h ▸ happ)) (lookupMem i happ)
        (layout.repeatSeparate.blank _ hi))
  have carried := layout.repeatSeparate.carryNodup
  change [l.key 0, l.key 1, l.sample 1, l.request 0, l.writer 1].Nodup at carried
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at carried
  rcases carried with ⟨⟨key01, key0Sample, key0Width, key0Log⟩,
    ⟨key1Sample, key1Width, key1Log⟩, ⟨sampleWidth, sampleLog⟩, widthLog, _⟩
  have fromCarry (i : Fin K) (hi : i ∈ l.carryRegisters) : i ≠ layout.read.guess 0 :=
    fun h => layout.read.guess_not_mem_append 0 (h ▸ l.carryRegisters_subset_registers hi)
  have carriedWord (i : Fin K) (hi : i ∈ l.carryRegisters) :
      c.workTapes i = tapeOfList (if i = l.key 0 then eDesc d else
        if i = l.key 1 then encUnary d.q₀ else if i = l.sample 1 then peekWord none else
        if i = l.request 0 then encUnary (descLen d + 2) else []) := by
    have hr := hcarry i hi
    rw [keep i hi]
    simp only [fixedWord, ite_eq_right (fromCarry i hi),
      dite_eq_right (haver i (Or.inl (Or.inl hr))), l]
  have key0 : c.workTapes (l.key 0) = tapeOfList (eDesc d) := by
    rw [carriedWord _ (by simp [l, LookupAppendTapes.carryRegisters]), ite_eq_left rfl]
  have key1 : c.workTapes (l.key 1) = tapeOfList (encUnary d.q₀) := by
    rw [carriedWord _ (by simp [l, LookupAppendTapes.carryRegisters]),
      ite_eq_right (Ne.symm key01), ite_eq_left rfl]
  have sample : c.workTapes (l.sample 1) = tapeOfList (peekWord none) := by
    rw [carriedWord _ (by simp [l, LookupAppendTapes.carryRegisters]),
      ite_eq_right (Ne.symm key0Sample), ite_eq_right (Ne.symm key1Sample), ite_eq_left rfl]
  have width : c.workTapes (l.request 0) = tapeOfList (encUnary (descLen d + 2)) := by
    rw [carriedWord _ (by simp [l, LookupAppendTapes.carryRegisters]),
      ite_eq_right (Ne.symm key0Width), ite_eq_right (Ne.symm key1Width),
      ite_eq_right (Ne.symm sampleWidth), ite_eq_left rfl]
  have log : c.workTapes (l.writer 1) = tapeOfList [] := by
    rw [carriedWord _ (by simp [l, LookupAppendTapes.carryRegisters]),
      ite_eq_right (Ne.symm key0Log), ite_eq_right (Ne.symm key1Log),
      ite_eq_right (Ne.symm sampleLog), ite_eq_right (Ne.symm widthLog)]
  have hready : LookupAppendReady l d d.q₀ (peekWord none) c :=
    LookupAppendReady.of_blank _ _ _ _ _ (q₀_le d) rfl
      ⟨key0, rfl⟩ ⟨key1, rfl⟩ ⟨sample, rfl⟩ ⟨width, rfl⟩ (fun i hi => ⟨hbLookup i hi, rfl⟩)
  refine ⟨⟨hb, hready, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩, ?_, ?_, ?_⟩
  · refine ⟨fun j => ?_, fun _ => rfl⟩
    have hdj : layout.read.decoder j ∈ layout.read.registers := Or.inl (Or.inl (Or.inr ⟨j, rfl⟩))
    exact empty _ (Or.inl (Or.inl hdj)) (RoundRefreshTapes.decoder_not_mem_retained timed j)
  · refine ⟨fun j => ?_, fun _ => rfl⟩
    have hdj : layout.read.decoded j ∈ layout.read.registers := Or.inl (Or.inr ⟨j, rfl⟩)
    exact empty _ (Or.inl (Or.inl hdj)) (RoundRefreshTapes.decoded_not_mem_retained timed j)
  · have ha : layout.advance.pack 0 ∈ layout.advance.registers := Or.inl (Or.inr ⟨0, rfl⟩)
    have hnr := layout.advanceSeparate _ ha (layout.advance.pack.injective.ne (by decide))
    have hg (j : Fin 3) : layout.advance.pack 0 ≠ layout.read.guess j :=
      fun h => hnr (h.symm ▸ hport j)
    have hk (i : Fin K) (hi : i ∈ l.carryRegisters) : layout.advance.pack 0 ≠ i :=
      fun h => hnr (h.symm ▸ hcarry i hi)
    have ht (j : Fin 3) : layout.advance.pack 0 ≠ timed.clock (Fin.natAdd 2 j) := fun h =>
      (timed.fresh j).2 (h ▸ ha)
    have hpack : c.workTapes (layout.advance.pack 0) = tapeOfList [] := by
      rw [word _ (hg 1), controllerWord_eq_nil timed reserve bound overhead x _
        (ht 0) (ht 1) (hg 0) (fun h => hk _ h rfl) (haver _ (Or.inl (Or.inr ha)))]
    exact RoundRefreshTapes.advanceReady_of_blank timed c d [] (by simp)
      (by simp) hpack rfl (fun i hi hn => ⟨empty i (Or.inl (Or.inr hi)) hn, rfl⟩)
  · have hw0 : c.workTapes (layout.read.guess 0) = tapeOfList (encUnary (2 * d.tapes)) := by
      rw [word _ (layout.read.guess.injective.ne (by decide)), controllerWord,
        ite_eq_right (hfuel (hport 0)), ite_eq_right (hlive (hport 0)),
        fixedWord, ite_eq_left rfl, hd]
    have hw2 := empty (layout.read.guess 2) (Or.inl (Or.inl (hport 2)))
      (RoundRefreshTapes.read_not_mem_retained timed _ (hport 2)
        (layout.read.guess.injective.ne (by decide))
        (layout.read.guess.injective.ne (by decide))
        (fun h => layout.read.guess_not_mem_append 2 (l.carryRegisters_subset_registers h)))
    have he : viewCfg layout.read.guess c = guessReadCfg p (2 * d.tapes) none 0 [] := by
      refine Cfg.ext rfl rfl (funext fun j => ?_) (funext fun j => ?_) rfl
      · fin_cases j
        · exact hw0
        · simp [viewCfg, c, parityVerifierCfg, guessReadCfg]
        · exact hw2
      · fin_cases j <;> rfl
    change embed layout.read.guess (guessReadCfg p (2 * d.tapes) none 0 []) _ _ = c
    rw [← he, embed_viewCfg]
  · have hblank (z : ℤ) : c.workTapes (l.writer 1) z = none := by simp [log]
    exact ⟨⟨fun j => Fin.elim0 j, fun z _ => hblank z⟩, by simp [c, parityVerifierCfg, entryPos],
      fun z _ => hblank z, by simp, by simp, by simp [BinaryReads]⟩
  · rw [word _ (fun h => hfuel (hport 1) h.symm), controllerWord, ite_eq_left rfl]
    rfl
  · have hc : c.workTapes (timed.clock 3) = tapeOfList [true] := by
      rw [word _ (fun h => hlive (hport 1) h.symm), controllerWord,
        ite_eq_right (timed.clock.injective.ne (by decide)), ite_eq_left rfl, ite_eq_left hshort]
      change tapeOfList ((encUnary J).take 1) = tapeOfList [true]
      obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (show 0 < J from hpos))
      rw [hj]
      rfl
    change c.workTapes (timed.clock 3) ((0 : ℕ) : ℤ) ≠ none
    rw [hc, tapeOfList_ofNat]
    decide
  · exact parityVerifierCfg_completion p timed reserve (fun i => (fresh i).2.1) bound overhead x
  · refine ⟨fun j => ?_, fun _ => rfl⟩
    have hn (i : Fin K) (hi : i ∈ layout.read.registers) : reserve j ≠ i := fun h =>
      (fresh j).1.1 (h.symm ▸ hi)
    have hc (i : Fin K) (hi : i ∈ l.carryRegisters) : reserve j ≠ i := hn _ (hcarry i hi)
    have ht (i : Fin 5) : reserve j ≠ timed.clock i := fun h => (fresh j).2.1 ⟨i, h.symm⟩
    rw [word _ (hn _ (hport 1)), controllerWord, ite_eq_right (ht 2), ite_eq_right (ht 3), hd,
      fixedWord_of_not_mem_carry reserve _ d (hn _ (hport 0)) (fun h => hc _ h rfl)]
    split
    · rename_i h
      rw [reserve.injective h.choose_spec]
    · rename_i h
      exact (h ⟨j, rfl⟩).elim

end Cslib.Complexity.Diagonal
