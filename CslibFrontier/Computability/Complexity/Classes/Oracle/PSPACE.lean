/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Oracle
public import CslibFrontier.Computability.Complexity.Classes.Space
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Replay.Simulation
import CslibFrontier.Computability.Complexity.Classes.Oracle.Deterministic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolySpace.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.Oracle.Normalization
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.Data.BitString.ShortWords
import CslibFrontier.Probability.PMF.Uniform

/-!
# Polynomial space relative to an oracle language (`PSPACEWithOracle`)

`Cslib.Complexity.ComputableInPolySpaceWithOracle` and `Cslib.Complexity.PSPACEWithOracle`
relativize `Turing.MultiTapeTM.ComputableInPolySpace` and `Cslib.Complexity.PSPACE` on the canonical
deterministic multi-tape oracle machine (`Turing.MultiTapePTM.answerStep`), charging encoded output
length, every work tape, the pending oracle query buffer, and the answer tape against a polynomial
bound in `|input a|` ([Arora and Barak, Section 3.4][AroraBarak09]; unlike the uncharged write-only
oracle-tape model introduced for sublinear space by [Ladner and Lynch, Section 2][LadnerLynch1976],
bounding the query buffer by `poly(|input a|)` ensures `PSPACE^A = PSPACE` for `A ∈ PSPACE`):

1. **Two-sided unrelativized and `PSPACE`-oracle validation:**
   * Every unrelativized polynomial-space computation embeds into
     `ComputableInPolySpaceWithOracle A` via `Turing.MultiTapePTM.ofDeterministic`, giving
     `PSPACE enc ⊆ PSPACEWithOracle A enc` (`Cslib.Complexity.PSPACE_subset_PSPACEWithOracle`).
   * Conversely, when `A ∈ PSPACE encBits`, every configuration along an oracle polynomial-space run
     satisfies `Turing.MultiTapeMachine.FiniteConfig.SpaceBound (input a).length (S a) 0`, so its
     encoded configuration has polynomial length `≤ B a`. By the pigeonhole principle on
     `Cslib.BitString.shortWords`, halting occurs within `2 ^ (B a + 1)` instructions, which
     `Turing.MultiTapeTM.ComputableInPolySpace.iterate` simulates within unrelativized polynomial
     space (`Cslib.Complexity.ComputableInPolySpaceWithOracle.computableInPolySpace`,
     `Cslib.Complexity.PSPACEWithOracle_eq_PSPACE`, `Cslib.Complexity.PSPACEWithOracle_empty`)
     [AroraBarak09, Section 3.4].
2. **Oracle polynomial time embeds in oracle polynomial space:**
   Normalizing an `IsOraclePPTOn` certificate via `Cslib.Probability.IsOraclePPTOn.oraclePhase`
   yields a halting polynomial-clock oracle machine whose `answerStep` trajectory stays within
   `FiniteConfig.SpaceBound` at every step, giving
   `Cslib.Complexity.ComputableInPolyTimeWithOracle.computableInPolySpaceWithOracle` and
   `Cslib.Complexity.PWithOracle_subset_PSPACEWithOracle`.

## Main definitions

* `Cslib.Complexity.ComputableInPolySpaceWithOracle`: polynomial-space oracle computability with
  polynomially bounded output, work tapes, query buffer, and answer tape.
* `Cslib.Complexity.PSPACEWithOracle`: deterministic polynomial space relative to an oracle
  language.

## Main results

* `Turing.MultiTapeTM.ComputableInPolySpace.computableInPolySpaceWithOracle`,
  `Cslib.Complexity.PSPACE_subset_PSPACEWithOracle`: `PSPACE ⊆ PSPACE^A`.
* `Cslib.Complexity.ComputableInPolySpaceWithOracle.computableInPolySpace`,
  `Cslib.Complexity.PSPACEWithOracle_subset_PSPACE`,
  `Cslib.Complexity.PSPACEWithOracle_eq_PSPACE`,
  `Cslib.Complexity.PSPACEWithOracle_empty`: `PSPACE^A = PSPACE` for `A ∈ PSPACE`, and
  `PSPACE^∅ = PSPACE`.
* `Cslib.Complexity.ComputableInPolyTimeWithOracle.computableInPolySpaceWithOracle`,
  `Cslib.Complexity.PWithOracle_subset_PSPACEWithOracle`: `P^A ⊆ PSPACE^A`.

## References

* [R. E. Ladner, N. A. Lynch, *Relativization of Questions About Log Space Computability*, Section
  2][LadnerLynch1976]
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*, Section 3.4][AroraBarak09]
-/

public section

namespace Cslib.Complexity

open Finset _root_.Turing _root_.Turing.MultiTapeTM Probability

variable {α β : Type} {enc : α ↪ List Bool}

/-! ### Polynomial space relative to an oracle (`PSPACEWithOracle`) -/

/-- `f` is computable within polynomial space relative to the oracle language `A`: a single
deterministic finite-control oracle machine halts on every encoded input `input a` with output
`output (f a)` of polynomial length, while keeping every work tape, the oracle query buffer, and the
answer tape bounded by a polynomial in `|input a|` along the entire run
([Arora and Barak, Section 3.4][AroraBarak09], contrasting with
[Ladner and Lynch, Section 2][LadnerLynch1976]'s uncharged query-tape model for sublinear space). -/
@[expose]
def ComputableInPolySpaceWithOracle (A : Set (List Bool)) (f : α → β)
    (input : α ↪ List Bool) (output : β ↪ List Bool) : Prop :=
  ∃ (k : ℕ) (State : Type) (_ : Finite State)
    (machine : MultiTapePTM k Bool State Unit) (S : α → ℕ),
    PolyBounded (fun a => (input a).length) S ∧
    ∀ a,
      (∃ T,
        ((machine.answerStep (languageOracle A))^[T]
          (MultiTapeMachine.FiniteConfig.init machine.initial (input a))).tapes.state = none ∧
        ((machine.answerStep (languageOracle A))^[T]
          (MultiTapeMachine.FiniteConfig.init machine.initial (input a))).tapes.output =
            output (f a)) ∧
      (output (f a)).length ≤ S a ∧
      ∀ t,
        (∀ tape,
          (((machine.answerStep (languageOracle A))^[t]
            (MultiTapeMachine.FiniteConfig.init machine.initial (input a))).tapes.workTapes
              tape).spaceUsed ≤ S a) ∧
        (((machine.answerStep (languageOracle A))^[t]
          (MultiTapeMachine.FiniteConfig.init machine.initial (input a))).channels ()).1.length ≤
            S a ∧
        (((machine.answerStep (languageOracle A))^[t]
          (MultiTapeMachine.FiniteConfig.init machine.initial (input a))).channels ()).2.spaceUsed ≤
            S a

/-- Deterministic polynomial space relative to an oracle language `A`, with respect to `enc`. -/
@[expose]
def PSPACEWithOracle (A : Set (List Bool)) (enc : α ↪ List Bool) : Set (Set α) :=
  {L | ∃ f : α → Bool, ComputableInPolySpaceWithOracle A f enc encBool ∧
    ∀ a, a ∈ L ↔ f a = true}

theorem mem_PSPACEWithOracle {A : Set (List Bool)} {L : Set α} :
    L ∈ PSPACEWithOracle A enc ↔
      ∃ f : α → Bool, ComputableInPolySpaceWithOracle A f enc encBool ∧
        ∀ a, a ∈ L ↔ f a = true :=
  Iff.rfl

/-- Helper equivalence for `ComputableInPolySpaceWithOracle` under pointwise function equality. -/
theorem ComputableInPolySpaceWithOracle.of_eq_fun {A : Set (List Bool)} {f g : α → β}
    {input : α ↪ List Bool} {output : β ↪ List Bool}
    (hf : ComputableInPolySpaceWithOracle A f input output) (hfg : ∀ a, f a = g a) :
    ComputableInPolySpaceWithOracle A g input output := by
  rwa [show g = f from funext fun a => (hfg a).symm]

/-- Precomposing with an input embedding preserves `ComputableInPolySpaceWithOracle` without
changing the underlying oracle machine. -/
theorem ComputableInPolySpaceWithOracle.comp_embedding {A : Set (List Bool)}
    {f : List Bool → β} {output : β ↪ List Bool}
    (hf : ComputableInPolySpaceWithOracle A f encBits output) (enc : α ↪ List Bool) :
    ComputableInPolySpaceWithOracle A (fun a => f (enc a)) enc output := by
  obtain ⟨k, State, hfin, machine, S, hS, hrun⟩ := hf
  obtain ⟨c, d, hS_le⟩ := hS.exists_le
  refine ⟨k, State, hfin, machine, fun a => S (enc a),
    PolyBounded.of_forall_le c d (fun a => hS_le (enc a)), fun a => ?_⟩
  simpa only [encBits_apply] using hrun (enc a)

/-! ### Unrelativized lower bound and `PSPACE`-oracle upper bound -/

private theorem answerStep_ofDeterministic_iterate {k : ℕ} {State : Type}
    (tm : MultiTapeTM k Bool State) (A : Set (List Bool)) (x : List Bool) (m : ℕ) :
    let finCfg := ((MultiTapePTM.ofDeterministic (Oracle := Unit) tm).answerStep
      (languageOracle A))^[m] (MultiTapeMachine.FiniteConfig.init tm.q₀ x)
    finCfg.tapes.state = (tm.runFrom (tm.initCfg x) m).state ∧
      finCfg.tapes.output = (tm.runFrom (tm.initCfg x) m).output ∧
      (∀ tape, (finCfg.tapes.workTapes tape).Represents
        ((tm.runFrom (tm.initCfg x) m).workTapes tape)
        ((tm.runFrom (tm.initCfg x) m).workTapePos tape)) ∧
      finCfg.channels = fun _ => ([], Cslib.Turing.BiTape.nil) := by
  suffices ∀ m,
      ∃ (finCfg : MultiTapeMachine.FiniteConfig k Bool State Unit) (h : finCfg.tapes.input = x),
        finCfg = ((MultiTapePTM.ofDeterministic (Oracle := Unit) tm).answerStep
          (languageOracle A))^[m] (MultiTapeMachine.FiniteConfig.init tm.q₀ x) ∧
        finCfg.tapes.Represents (h.symm ▸ tm.runFrom (tm.initCfg x) m) ∧
        finCfg.channels = fun _ => ([], Cslib.Turing.BiTape.nil) by
    obtain ⟨finCfg, h, hfeq, hrep, hch⟩ := this m
    subst h
    rw [← hfeq]
    exact ⟨hrep.state, hrep.output, hrep.workTapes, hch⟩
  intro m
  induction m with
  | zero =>
    exact ⟨MultiTapeMachine.FiniteConfig.init tm.q₀ x, rfl, rfl,
      FiniteCfg.represents_init tm.q₀ x, rfl⟩
  | succ m ih =>
    obtain ⟨finCfg, hin, hfin_eq, hrep, hch⟩ := ih
    subst hin
    dsimp only at hrep
    let natCfg := tm.runFrom (tm.initCfg finCfg.tapes.input) m
    have hst : finCfg.tapes.state = natCfg.state := hrep.state
    have hinp : finCfg.tapes.inputSymbol = natCfg.inputSymbol := hrep.inputSymbol
    have hwork : finCfg.tapes.workTapeSymbols = natCfg.workTapeSymbols := hrep.workTapeSymbols
    cases hfs : finCfg.tapes.state with
    | none =>
      have hans_eq : (MultiTapePTM.ofDeterministic (Oracle := Unit) tm).answerStep
          (languageOracle A) finCfg = finCfg := by
        simp only [MultiTapePTM.answerStep, hfs]
      have hhalt : natCfg.Halted := hst.symm.trans hfs
      refine ⟨finCfg, rfl, ?_, ?_, hch⟩
      · rw [Function.iterate_succ_apply', ← hfin_eq, hans_eq]
      · rw [MultiTapeTM.runFrom_succ, MultiTapeTM.step_of_halt hhalt]
        exact hrep
    | some q =>
      let act := tm.tr q finCfg.tapes.inputSymbol finCfg.tapes.workTapeSymbols
      have hans_eq : (MultiTapePTM.ofDeterministic (Oracle := Unit) tm).answerStep
          (languageOracle A) finCfg = finCfg.step act (fun _ => none) (fun _ => 0) := by
        simp only [MultiTapePTM.answerStep, hfs, MultiTapePTM.ofDeterministic, act]
      have hnat_st : natCfg.state = some q := hst.symm.trans hfs
      refine ⟨finCfg.step act (fun _ => none) (fun _ => 0), rfl, ?_, ?_, ?_⟩
      · rw [Function.iterate_succ_apply', ← hfin_eq, hans_eq]
      · rw [MultiTapeTM.runFrom_succ, MultiTapeTM.step_of_state hnat_st, ← hinp, ← hwork]
        exact hrep.step act
      · funext u
        simp only [MultiTapeMachine.FiniteConfig.step, hch, Option.toList, List.append_nil,
          Cslib.Turing.BiTape.step, Option.elim_none]

/-- Unrelativized polynomial-space functions are computable in polynomial space relative to every
oracle language `A`. -/
theorem _root_.Turing.MultiTapeTM.ComputableInPolySpace.computableInPolySpaceWithOracle
    {f : α → β} {input : α ↪ List Bool} {output : β ↪ List Bool}
    (hf : ComputableInPolySpace f input output) (A : Set (List Bool)) :
    ComputableInPolySpaceWithOracle A f input output := by
  obtain ⟨t, s, hs_poly, ⟨k, State, hfin, tm, htm⟩, hout_len⟩ := hf
  refine ⟨k, State, hfin, MultiTapePTM.ofDeterministic tm,
    fun a => 4 * s (input a).length + 1, by growth_poly, fun a => ?_⟩
  obtain ⟨⟨u, hhalt, hout⟩, -, hspace⟩ := htm a
  refine ⟨⟨u, ?_⟩, by dsimp only; exact (hout_len a).trans (by omega), fun m => ?_⟩
  · obtain ⟨hst_u, hout_u, -, -⟩ := answerStep_ofDeterministic_iterate tm A (input a) u
    exact ⟨hst_u.trans hhalt, hout_u.trans hout⟩
  · obtain ⟨-, -, hwork_m, hch_m⟩ := answerStep_ofDeterministic_iterate tm A (input a) m
    refine ⟨fun tape => ?_, ?_, ?_⟩
    · let p := MultiTapeNTM.ComputationPath.ofDeterministic tm (input a) m
      have hp_sp : MultiTapeNTM.RunPath.space p.toRunPath ≤ s (input a).length := hspace p
      have hle : MultiTapeNTM.RunPath.spaceUsedByTape p.toRunPath tape ≤ s (input a).length :=
        (Finset.single_le_sum (f := fun i => MultiTapeNTM.RunPath.spaceUsedByTape p.toRunPath i)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ tape)).trans hp_sp
      obtain ⟨hhead, hcells⟩ := MultiTapeNTM.RunPath.natAbs_lt_spaceUsedByTape p.toRunPath tape
        (fun z => by rw [p.head_eq]; rfl) (by rw [p.head_eq]; rfl)
      have hlast : p.last = tm.runFrom (tm.initCfg (input a)) m :=
        MultiTapeTM.computationPath_last_eq_runFrom p
      rw [hlast] at hhead hcells
      exact (hwork_m tape).spaceUsed_le (hhead.trans_le hle)
        (fun z hz => (hcells z hz).trans_le hle)
    · have hq0 : (MultiTapePTM.ofDeterministic (Oracle := Unit) tm).initial = tm.q₀ := rfl
      rw [hq0, hch_m]
      exact Nat.zero_le _
    · have hq0 : (MultiTapePTM.ofDeterministic (Oracle := Unit) tm).initial = tm.q₀ := rfl
      rw [hq0, hch_m]
      simp [Cslib.Turing.BiTape.spaceUsed, Cslib.Turing.BiTape.nil]

/-- Unrelativized `PSPACE` lies inside `PSPACE` relative to every oracle. -/
theorem PSPACE_subset_PSPACEWithOracle (A : Set (List Bool)) (enc : α ↪ List Bool) :
    PSPACE enc ⊆ PSPACEWithOracle A enc := fun _ ⟨f, hf, hL⟩ =>
  ⟨f, hf.computableInPolySpaceWithOracle A, hL⟩

private theorem answerStep_of_halted {k : ℕ} {State : Type}
    (machine : MultiTapePTM k Bool State Unit) (ans : Unit × List Bool → List Bool)
    (cfg : MultiTapeMachine.FiniteConfig k Bool State Unit) (h : cfg.tapes.state = none) :
    machine.answerStep ans cfg = cfg := by
  simp only [MultiTapePTM.answerStep, h]

private theorem iterate_answerStep_of_halted {k : ℕ} {State : Type}
    (machine : MultiTapePTM k Bool State Unit) (ans : Unit × List Bool → List Bool)
    (cfg : MultiTapeMachine.FiniteConfig k Bool State Unit) (h : cfg.tapes.state = none) (m : ℕ) :
    (machine.answerStep ans)^[m] cfg = cfg :=
  Function.iterate_fixed (answerStep_of_halted machine ans cfg h) m

private theorem input_iterate_answerStep {k : ℕ} {State : Type}
    (machine : MultiTapePTM k Bool State Unit) (ans : Unit × List Bool → List Bool)
    (x : List Bool) (m : ℕ) :
    (((machine.answerStep ans)^[m]
      (MultiTapeMachine.FiniteConfig.init machine.initial x)).tapes.input) = x := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    unfold MultiTapePTM.answerStep
    split
    · exact ih
    · split <;> exact ih

private theorem length_output_answerStep_le {k : ℕ} {State : Type}
    (machine : MultiTapePTM k Bool State Unit) (ans : Unit × List Bool → List Bool)
    (cfg : MultiTapeMachine.FiniteConfig k Bool State Unit) :
    cfg.tapes.output.length ≤ (machine.answerStep ans cfg).tapes.output.length := by
  unfold MultiTapePTM.answerStep
  split
  · exact le_rfl
  · split
    · simp only [MultiTapeMachine.FiniteConfig.step, FiniteCfg.step, List.length_append,
        Nat.le_add_right]
    · exact le_rfl

private theorem length_output_iterate_answerStep_le {k : ℕ} {State : Type}
    (machine : MultiTapePTM k Bool State Unit) (ans : Unit × List Bool → List Bool)
    (init : MultiTapeMachine.FiniteConfig k Bool State Unit) {m T : ℕ} (hle : m ≤ T) :
    ((machine.answerStep ans)^[m] init).tapes.output.length ≤
      ((machine.answerStep ans)^[T] init).tapes.output.length := by
  suffices ∀ d,
      ((machine.answerStep ans)^[m] init).tapes.output.length ≤
        ((machine.answerStep ans)^[m + d] init).tapes.output.length by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    exact this d
  intro d
  induction d with
  | zero => exact le_rfl
  | succ d ih =>
    rw [← Nat.add_assoc, Function.iterate_succ_apply']
    exact ih.trans (length_output_answerStep_le machine ans _)

private theorem computableInPolySpace_answerStep {k : ℕ} {State : Type} [Finite State]
    (machine : MultiTapePTM k Bool State Unit) {g : List Bool → Bool}
    (hg : ComputableInPolySpace g encBits encBool) :
    ComputableInPolySpace (machine.answerStep fun q => [g q.2])
      encFiniteConfig encFiniteConfig :=
  (ComputableInPolySpace.ite
    (.of_polyTime ((ComputableInPolyTime.of_finite Option.isSome).comp machine.pendingQuery_pt))
    ((ComputableInPolySpace.of_polyTime machine.receiveBit_pt).comp
      (ComputableInPolySpace.id'.prod (hg.comp (.of_polyTime machine.pendingRequest_pt))))
    (.of_polyTime machine.localStep_pt)).congr fun cfg => (machine.answerStep_bit g cfg).symm

private theorem finiteConfig_init_ps {k : ℕ} {State : Type} [Finite State]
    (input : α ↪ List Bool) (q₀ : State) :
    ComputableInPolySpace
      (fun a => MultiTapeMachine.FiniteConfig.init (k := k) (Oracle := Unit) q₀ (input a))
      input encFiniteConfig :=
  .of_polyTime (ComputableInPolyTime.finiteConfig_init
    (ComputableInPolyTime.of_eq (f := input) (encOut := encBits) fun _ => rfl) q₀)

private theorem finiteConfig_output_ps {k : ℕ} {State : Type} [Finite State] :
    ComputableInPolySpace
      (fun cfg : MultiTapeMachine.FiniteConfig k Bool State Unit => cfg.tapes.output)
      encFiniteConfig encBits :=
  .of_polyTime (by fun_prop)

private theorem iterate_answerStep_halted_of_enc_le {k : ℕ} {State : Type} [Finite State]
    (machine : MultiTapePTM k Bool State Unit) (ans : Unit × List Bool → List Bool)
    (init : MultiTapeMachine.FiniteConfig k Bool State Unit) {T B : ℕ}
    (hT_halt : ((machine.answerStep ans)^[T] init).tapes.state = none)
    (hlen : ∀ m, (encFiniteConfig ((machine.answerStep ans)^[m] init)).length ≤ B) :
    (machine.answerStep ans)^[2 ^ (B + 1)] init = (machine.answerStep ans)^[T] init := by
  classical
  let step := machine.answerStep ans
  have hex : ∃ m, (step^[m] init).tapes.state = none := ⟨T, hT_halt⟩
  set T₀ := Nat.find hex
  have hT₀_halt : (step^[T₀] init).tapes.state = none := Nat.find_spec hex
  have hT₀_le_T : T₀ ≤ T := Nat.find_min' hex hT_halt
  have hT₀_eq_T : step^[T₀] init = step^[T] init := by
    symm
    rw [show T = (T - T₀) + T₀ by omega, Function.iterate_add_apply,
      iterate_answerStep_of_halted machine ans _ hT₀_halt]
  set N := 2 ^ (B + 1)
  have hT₀_le_N : T₀ ≤ N := by
    refine Nat.le_of_not_lt fun hgt => ?_
    have hcard_lt : #(BitString.shortWords B) < #(Finset.univ : Finset (Fin (N + 1))) := by
      have hc1 := BitString.card_shortWords_lt B
      simp only [Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨i, -, j, -, hij, henc_eq⟩ :=
      Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard_lt fun idx _ =>
        BitString.mem_shortWords.mpr (hlen idx.val)
    have hcfg_eq : step^[i.val] init = step^[j.val] init :=
      encFiniteConfig.injective henc_eq
    have hex_lt : ∃ u j' : ℕ, u < j' ∧ j' ≤ N ∧ step^[u] init = step^[j'] init := by
      rcases lt_trichotomy i.val j.val with hlt | heq | hgt'
      · exact ⟨i.val, j.val, hlt, Nat.le_of_lt_succ j.isLt, hcfg_eq⟩
      · exact absurd (Fin.ext heq) hij
      · exact ⟨j.val, i.val, hgt', Nat.le_of_lt_succ i.isLt, hcfg_eq.symm⟩
    obtain ⟨u, j', huj, hjN, huj_eq⟩ := hex_lt
    have hT'_lt : (T₀ - j') + u < T₀ := by omega
    have hT'_eq : step^[(T₀ - j') + u] init = step^[T₀] init := by
      rw [Function.iterate_add_apply, huj_eq, ← Function.iterate_add_apply,
        show (T₀ - j') + j' = T₀ by omega]
    exact Nat.find_min hex hT'_lt (by rw [hT'_eq]; exact hT₀_halt)
  have hpow_eq : step^[N] init = step^[T₀] init := by
    rw [show N = (N - T₀) + T₀ by omega,
      Function.iterate_add_apply, iterate_answerStep_of_halted machine ans _ hT₀_halt]
  exact hpow_eq.trans hT₀_eq_T

/-- **Polynomial space relative to an oracle in `PSPACE` is polynomial space.** Each instruction
of the finite-control oracle machine is simulated in polynomial space using the `PSPACE` decider
for `A`; since every reachable configuration has polynomial encoded length `≤ B a`, halting must
occur within `2 ^ (B a + 1)` steps by the pigeonhole principle on `BitString.shortWords`
[AroraBarak09, Section 3.4]. -/
theorem ComputableInPolySpaceWithOracle.computableInPolySpace {A : Set (List Bool)}
    {f : α → β} {input : α ↪ List Bool} {output : β ↪ List Bool}
    (hA : A ∈ PSPACE encBits) (hf : ComputableInPolySpaceWithOracle A f input output) :
    ComputableInPolySpace f input output := by
  obtain ⟨g, hg, hgA⟩ := hA
  have hlA : (languageOracle A : Unit × List Bool → List Bool) = fun q => [g q.2] := by
    classical
    funext q
    rw [languageOracle_apply]
    congr 1
    exact Bool.eq_iff_iff.mpr ⟨fun h => (hgA q.2).mp (of_decide_eq_true h),
      fun h => decide_eq_true ((hgA q.2).mpr h)⟩
  obtain ⟨k, State, hfin, machine, S, hS, hrun⟩ := hf
  simp only [hlA] at hrun
  obtain ⟨c, d, hS_le⟩ := hS.exists_le
  obtain ⟨cf, hcf⟩ := length_encFiniteConfig_le (k := k) (State := State) (Oracle := Unit)
  let _ : Inhabited (MultiTapeMachine.FiniteConfig k Bool State Unit) :=
    ⟨MultiTapeMachine.FiniteConfig.init machine.initial []⟩
  set ans : Unit × List Bool → List Bool := fun q => [g q.2]
  set B_poly : α → ℕ := fun a => cf * ((input a).length + c * ((input a).length + 1) ^ d + 1)
  have hcfg_len (a : α) (m : ℕ) :
      (encFiniteConfig ((machine.answerStep ans)^[m]
        (MultiTapeMachine.FiniteConfig.init machine.initial (input a)))).length ≤ B_poly a := by
    obtain ⟨⟨T, hT_halt, hT_out⟩, hout_le, hspace_m⟩ := hrun a
    have hout_m :
        (((machine.answerStep ans)^[m]
          (MultiTapeMachine.FiniteConfig.init machine.initial (input a))).tapes.output).length ≤
            S a := by
      rcases le_total m T with hle | hge
      · exact (length_output_iterate_answerStep_le machine ans _ hle).trans (hT_out ▸ hout_le)
      · have heq : (machine.answerStep ans)^[m]
            (MultiTapeMachine.FiniteConfig.init machine.initial (input a)) =
            (machine.answerStep ans)^[T]
              (MultiTapeMachine.FiniteConfig.init machine.initial (input a)) := by
          rw [show m = (m - T) + T by omega, Function.iterate_add_apply,
            iterate_answerStep_of_halted machine ans _ hT_halt]
        rw [heq, hT_out]
        exact hout_le
    obtain ⟨hw_m, hq_m, ha_m⟩ := hspace_m m
    have hsb : MultiTapeMachine.FiniteConfig.SpaceBound (input a).length (S a) 0
        ((machine.answerStep ans)^[m]
          (MultiTapeMachine.FiniteConfig.init machine.initial (input a))) := by
      refine ⟨?_, fun tape => (hw_m tape).trans (Nat.le_succ _), hout_m,
        fun ch => by cases ch; exact hq_m,
        fun ch => by cases ch; exact ha_m.trans (by omega)⟩
      rw [input_iterate_answerStep]
    have h1 := hcf (input a).length (S a) 0 _ hsb
    have h2 := hS_le a
    exact h1.trans (Nat.mul_le_mul_left cf (by omega))
  have hfinal_out (a : α) :
      ((machine.answerStep ans)^[2 ^ (B_poly a + 1)]
        (MultiTapeMachine.FiniteConfig.init machine.initial (input a))).tapes.output =
          output (f a) := by
    obtain ⟨⟨T, hT_halt, hT_out⟩, -, -⟩ := hrun a
    rw [iterate_answerStep_halted_of_enc_le machine ans _ hT_halt (hcfg_len a), hT_out]
  let P : Polynomial ℕ :=
    Polynomial.C cf *
      (Polynomial.X + Polynomial.C c * (Polynomial.X + Polynomial.C 1) ^ d + Polynomial.C 1) +
      Polynomial.C 1
  have hB_unary : ComputableInPolyTime (fun a => B_poly a + 1) input encUnary :=
    ((ComputableInPolyTime.unary_eval P).comp
      (ComputableInPolyTime.encoding_length input)).of_enc_eq fun a => by
        simp only [P, B_poly, Function.comp_apply, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow]
  have hn : ComputableInPolyTime (fun a => 2 ^ (B_poly a + 1)) input encNat :=
    ComputableInPolyTime.binary_two_pow.comp hB_unary
  have hit : ComputableInPolySpace
      (fun a => (machine.answerStep ans)^[2 ^ (B_poly a + 1)]
        (MultiTapeMachine.FiniteConfig.init machine.initial (input a)))
      input encFiniteConfig :=
    ComputableInPolySpace.iterate hn (finiteConfig_init_ps input machine.initial)
      (computableInPolySpace_answerStep machine hg) (B := B_poly) (by growth_poly)
      fun a m _ => hcfg_len a m
  have hraw : ComputableInPolySpace
      (fun a => ((machine.answerStep ans)^[2 ^ (B_poly a + 1)]
        (MultiTapeMachine.FiniteConfig.init machine.initial (input a))).tapes.output)
      input encBits :=
    finiteConfig_output_ps.comp hit
  obtain ⟨S_raw, hS_raw, hc_raw⟩ := hraw.exists_inSpace
  exact ComputableInPolySpace.of_inSpace hS_raw (hc_raw.of_enc_eq fun a => (hfinal_out a).symm)

/-- **`PSPACE` relative to an oracle in `PSPACE` lies within `PSPACE`.** -/
theorem PSPACEWithOracle_subset_PSPACE {A : Set (List Bool)} (hA : A ∈ PSPACE encBits)
    (enc : α ↪ List Bool) : PSPACEWithOracle A enc ⊆ PSPACE enc := fun _ ⟨f, hf, hL⟩ =>
  ⟨f, hf.computableInPolySpace hA, hL⟩

/-- **An oracle in `PSPACE` adds nothing to `PSPACE`: `PSPACE^A = PSPACE`**
[AroraBarak09, Section 3.4]. -/
theorem PSPACEWithOracle_eq_PSPACE {A : Set (List Bool)} (hA : A ∈ PSPACE encBits)
    (enc : α ↪ List Bool) : PSPACEWithOracle A enc = PSPACE enc :=
  (PSPACEWithOracle_subset_PSPACE hA enc).antisymm (PSPACE_subset_PSPACEWithOracle A enc)

/-- **`PSPACE` relative to the empty oracle is `PSPACE`.** -/
@[simp]
theorem PSPACEWithOracle_empty (enc : α ↪ List Bool) :
    PSPACEWithOracle ∅ enc = PSPACE enc :=
  PSPACEWithOracle_eq_PSPACE (P_subset_PSPACE empty_mem_P) enc

/-! ### Oracle polynomial time embeds in oracle polynomial space -/

private noncomputable def statelessOracle (A : Set (List Bool)) :
    Unit × List Bool → StateT Unit PMF (List Bool) :=
  fun q _ => PMF.pure (languageOracle A q, ())

private theorem runWith_statelessOracle_interpret {γ : Type} (A : Set (List Bool))
    (prog : WordQueryComp Unit γ) :
    ProbOracleComp.runWith (statelessOracle A)
      (OracleComp.interpret ProbOracleComp.query prog) () =
      PMF.pure (OracleComp.interpret (m := Id) (languageOracle A) prog, ()) := by
  induction prog using PFunctor.FreeM.induction with
  | pure a => rfl
  | lift_bind q cont ih =>
    change (ProbOracleComp.runWith (statelessOracle A)
      (ProbOracleComp.query q >>= fun ans =>
        OracleComp.interpret ProbOracleComp.query (cont ans)) ()) = _
    rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query]
    simp only [statelessOracle, PMF.pure_bind]
    exact ih (languageOracle A q)

private theorem exists_represents_mem_support {k : ℕ} {State : Type}
    (machine : MultiTapePTM k Bool State Unit) (A : Set (List Bool)) (t : ℕ)
    (finCfg : MultiTapeMachine.FiniteConfig k Bool State Unit)
    (cfg : MultiTapeMachine.Config k Bool State Unit finCfg.tapes.input)
    (hrep : finCfg.Represents cfg) :
    ∃ (h : ((machine.answerStep (languageOracle A))^[t] finCfg).tapes.input = finCfg.tapes.input)
      (cfg' : MultiTapeMachine.Config k Bool State Unit finCfg.tapes.input),
      ((machine.answerStep (languageOracle A))^[t] finCfg).Represents (h.symm ▸ cfg') ∧
      (cfg', ()) ∈ (ProbOracleComp.runWith (statelessOracle A)
        (machine.runOracleConfigFrom t cfg) ()).support := by
  induction t generalizing finCfg cfg with
  | zero =>
    exact ⟨rfl, cfg, hrep, by
      simp only [MultiTapePTM.runOracleConfigFrom, MultiTapePTM.runConfigFrom,
        MultiTapeMachine.runConfigFrom, ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff]⟩
  | succ t ih =>
    rw [Function.iterate_succ_apply]
    cases hfs : finCfg.tapes.state with
    | none =>
      have hst : cfg.tapes.state = none := hrep.tapes.state.symm.trans hfs
      have hans : machine.answerStep (languageOracle A) finCfg = finCfg :=
        answerStep_of_halted machine _ finCfg hfs
      rw [hans, iterate_answerStep_of_halted machine _ finCfg hfs]
      exact ⟨rfl, cfg, hrep, by
        simp only [MultiTapePTM.runOracleConfigFrom, MultiTapePTM.runConfigFrom,
          MultiTapeMachine.runConfigFrom, hst, ProbOracleComp.runWith_pure,
          PMF.mem_support_pure_iff]⟩
    | some q =>
      have hst : cfg.tapes.state = some q := hrep.tapes.state.symm.trans hfs
      cases htr : machine.tr q finCfg.tapes.inputSymbol finCfg.tapes.workTapeSymbols
          finCfg.answerSymbols false with
      | step action symbol move =>
        have hans : machine.answerStep (languageOracle A) finCfg =
            finCfg.step action symbol move := by
          simp only [MultiTapePTM.answerStep, hfs, htr]
        rw [hans]
        obtain ⟨h, cfg', hrep', hmem⟩ :=
          ih (finCfg.step action symbol move) (cfg.step action symbol move)
            (hrep.step action symbol move)
        refine ⟨h, cfg', hrep', ?_⟩
        dsimp only [MultiTapePTM.runOracleConfigFrom, MultiTapePTM.runConfigFrom]
        rw [MultiTapeMachine.runConfigFrom]
        simp only [hst, bind_map_left, ProbOracleComp.runWith_bind,
          MultiTapePTM.run_interpret_sample_uniform_bool, PMF.bind_map, Function.comp_def,
          PMF.mem_support_bind_iff]
        refine ⟨false, Probability.PMF.mem_support_uniformOfFintype false, ?_⟩
        rw [← hrep.tapes.inputSymbol, ← hrep.tapes.workTapeSymbols, ← hrep.answerSymbols, htr]
        exact hmem
      | query op next =>
        have hans : machine.answerStep (languageOracle A) finCfg =
            finCfg.receive op next (languageOracle A (op, (finCfg.channels op).1)) := by
          simp only [MultiTapePTM.answerStep, hfs, htr]
        rw [hans]
        have hq_eq := hrep.queries op
        obtain ⟨h, cfg', hrep', hmem⟩ :=
          ih (finCfg.receive op next (languageOracle A (op, (finCfg.channels op).1)))
            (cfg.receive op next (languageOracle A (op, (cfg.channels op).queryBuffer)))
            (by rw [hq_eq]; exact hrep.receive op next _)
        refine ⟨h, cfg', hrep', ?_⟩
        dsimp only [MultiTapePTM.runOracleConfigFrom, MultiTapePTM.runConfigFrom]
        rw [MultiTapeMachine.runConfigFrom]
        simp only [hst, bind_map_left, ProbOracleComp.runWith_bind,
          MultiTapePTM.run_interpret_sample_uniform_bool, PMF.bind_map, Function.comp_def,
          PMF.mem_support_bind_iff]
        refine ⟨false, Probability.PMF.mem_support_uniformOfFintype false, ?_⟩
        rw [← hrep.tapes.inputSymbol, ← hrep.tapes.workTapeSymbols, ← hrep.answerSymbols, htr]
        rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query]
        simp only [statelessOracle, PMF.pure_bind]
        exact hmem

private theorem spaceBound_iterate_answerStep_languageOracle {k : ℕ} {State : Type}
    (machine : MultiTapePTM k Bool State Unit) (A : Set (List Bool)) (x : List Bool) (t : ℕ) :
    MultiTapeMachine.FiniteConfig.SpaceBound x.length t 1
      ((machine.answerStep (languageOracle A))^[t]
        (MultiTapeMachine.FiniteConfig.init machine.initial x)) := by
  classical
  have hlA : (languageOracle A : Unit × List Bool → List Bool) = fun q => [decide (q.2 ∈ A)] :=
    funext fun q => languageOracle_apply A q
  rw [hlA]
  induction t with
  | zero => exact MultiTapeMachine.FiniteConfig.spaceBound_init _ _ _
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact machine.spaceBound_answerStep (fun w => decide (w ∈ A)) ih

/-- Every function computable in polynomial time relative to an oracle `A` is computable in
polynomial space relative to `A`. -/
theorem ComputableInPolyTimeWithOracle.computableInPolySpaceWithOracle {A : Set (List Bool)}
    {f : α → β} {input : α ↪ List Bool} {output : β ↪ List Bool}
    (hf : ComputableInPolyTimeWithOracle A f input output) :
    ComputableInPolySpaceWithOracle A f input output := by
  obtain ⟨prog, hcert, hprog⟩ := hf
  obtain ⟨_, k, State, hfin, machine, c, d, htidy⟩ := hcert.isOraclePPTOn.oraclePhase
  let T : α → ℕ := fun a => c * ((input a).length + 1) ^ d
  refine ⟨k, State, hfin, machine, fun a => T a + 2, by growth_poly, fun a => ?_⟩
  obtain ⟨h_in, cfg, hrep, hmem⟩ := exists_represents_mem_support machine A (T a)
    (MultiTapeMachine.FiniteConfig.init machine.initial (input a))
    (machine.initialConfig (input a)) (MultiTapeMachine.FiniteConfig.represents_init _ _)
  obtain ⟨⟨w, hw, htap⟩, -⟩ := (htidy a []).mem_support (statelessOracle A) ()
    (machine.initialConfig (input a)) (Cfg.init_eq_wordsCfg machine.initial (input a))
    (fun _ => rfl) hmem
  have hw_eq : w = output (f a) := by
    rw [ProbOracleComp.runWith_map, runWith_statelessOracle_interpret, PMF.pure_map,
      PMF.mem_support_pure_iff] at hw
    exact (Prod.mk.inj hw).1.trans (congrArg output (hprog a))
  have hst_out :
      ((machine.answerStep (languageOracle A))^[T a]
        (MultiTapeMachine.FiniteConfig.init machine.initial (input a))).tapes.state =
          cfg.tapes.state ∧
      ((machine.answerStep (languageOracle A))^[T a]
        (MultiTapeMachine.FiniteConfig.init machine.initial (input a))).tapes.output =
          cfg.tapes.output :=
    (show ∀ {x : List Bool} {finT : MultiTapeMachine.FiniteConfig k Bool State Unit}
      {cfg' : MultiTapeMachine.Config k Bool State Unit x} (h : finT.tapes.input = x),
      finT.Represents (h.symm ▸ cfg') →
      finT.tapes.state = cfg'.tapes.state ∧ finT.tapes.output = cfg'.tapes.output from
      fun h hr => by subst h; exact ⟨hr.tapes.state, hr.tapes.output⟩) h_in hrep
  have hhalt : ((machine.answerStep (languageOracle A))^[T a]
      (MultiTapeMachine.FiniteConfig.init machine.initial (input a))).tapes.state = none :=
    hst_out.1.trans (by rw [htap]; rfl)
  have hout : ((machine.answerStep (languageOracle A))^[T a]
      (MultiTapeMachine.FiniteConfig.init machine.initial (input a))).tapes.output =
        output (f a) := by
    rw [hst_out.2, htap]
    simpa [wordsCfg] using hw_eq
  have hsbT := spaceBound_iterate_answerStep_languageOracle machine A (input a) (T a)
  refine ⟨⟨T a, hhalt, hout⟩, hout ▸ hsbT.output.trans (by dsimp only; omega), fun t => ?_⟩
  have hsb_t : MultiTapeMachine.FiniteConfig.SpaceBound (input a).length (T a) 1
      ((machine.answerStep (languageOracle A))^[t]
        (MultiTapeMachine.FiniteConfig.init machine.initial (input a))) := by
    rcases le_total t (T a) with hle | hge
    · exact (spaceBound_iterate_answerStep_languageOracle machine A (input a) t).mono
        le_rfl hle le_rfl
    · rw [show t = (t - T a) + T a by omega, Function.iterate_add_apply,
        iterate_answerStep_of_halted machine _ _ hhalt]
      exact hsbT
  exact ⟨fun tape => (hsb_t.work tape).trans (by dsimp only; omega),
    (hsb_t.query ()).trans (by dsimp only; omega), hsb_t.answer ()⟩

/-- **`P^A ⊆ PSPACE^A`** for every oracle `A` and instance encoding `enc`. -/
theorem PWithOracle_subset_PSPACEWithOracle (A : Set (List Bool)) (enc : α ↪ List Bool) :
    PWithOracle A enc ⊆ PSPACEWithOracle A enc := fun _ ⟨f, hf, hL⟩ =>
  ⟨f, hf.computableInPolySpaceWithOracle, hL⟩

end Cslib.Complexity
