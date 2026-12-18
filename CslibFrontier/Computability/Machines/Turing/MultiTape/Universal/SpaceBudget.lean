/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.InPlace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Quantitative
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Tactic.Degree
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Foundations.Data.List.Extract

/-!
# The universal machine within a space budget

`Turing.MultiTapeTM.Universal.budgetedUniversal (d, x, t, b)` runs the machine described by `d` on
`x` for `t` steps, as the universal function does, but within the *budget* `b`: a step whose
configuration of the simulation is encoded by more than `b` bits is not taken, and the simulation
stays at the last configuration within the budget (`Turing.MultiTapeTM.Universal.budgetStep`). It
returns the first two symbols of the output and whether the machine has halted: enough to tell
whether the output is a single given symbol, without storing an output that may be as long as the
run.

It is computed by the in-place run of the universal machine
(`Turing.MultiTapeTM.Universal.computableInTimeAndSpace_universal_inPlace`): the same
multi-pass fold over the input, one pass per step, reading the symbol under the simulated input
head by counting down the symbols of `x`, with the budget and the first two symbols of the output
added to its state, and a budget test at the end of each pass. So it is computable within
space linear in `Turing.MultiTapeTM.Universal.budgetSpace`: the description, the budget, the
number of steps and the length of `x` in binary, and the largest symbol of `x`
(`Turing.MultiTapeTM.Universal.computableInO_budgetedUniversal`), never the length of `x`
itself or the space the described machine would use beyond the budget.

Within the budget it agrees with the universal function
(`Turing.MultiTapeTM.Universal.budgetedUniversal_eq_of_le`), and on the description of a machine
it returns the first two symbols of the output of the machine whenever the bound
`Turing.MultiTapeTM.Universal.cfgSpace` on the configurations of the simulation, linear in the
cells the machine visits, is within the budget
(`Turing.MultiTapeTM.Universal.budgetedUniversal_desc`).

## Main definitions

* `Turing.MultiTapeTM.Universal.budgetStep`: a step of the simulation within a budget.
* `Turing.MultiTapeTM.Universal.budgetedUniversal`: the universal function within a space budget.
* `Turing.MultiTapeTM.Universal.budgetSpace`: the bound on the states of its fold.

## Main results

* `Turing.MultiTapeTM.Universal.budgetStep_iterate`: the run within the budget is the run of the
  simulation up to some step.
* `Turing.MultiTapeTM.Universal.budgetedUniversal_eq_of_le`,
  `Turing.MultiTapeTM.Universal.budgetedUniversal_desc`: within the budget, the universal function.
* `Turing.MultiTapeTM.Universal.computableInTimeAndSpace_budgetedUniversal`,
  `Turing.MultiTapeTM.Universal.computableInO_budgetedUniversal`: it is computable in
  space linear in `budgetSpace`.
* `Turing.MultiTapeTM.Universal.budgetSpace_le`: `budgetSpace` is linear in the description, the
  budget and the lengths of the number of steps and of the length of the input in binary, plus
  the largest symbol of the input.

## Implementation notes

The fold reuses the parts of the in-place fold (`Turing.MultiTapeTM.Universal.foldNext`,
`Turing.MultiTapeTM.Universal.stepAt`, `Turing.MultiTapeTM.Universal.foldEnd`) on the state of the
in-place fold, and its proof of computability adapts that of
`Turing.MultiTapeTM.Universal.computableInTimeAndSpace_universal_inPlace`, by Christian
Reitwiessner. The events of the input (`Turing.MultiTapeTM.Universal.inTr_events_delimit`) and the
parts the initial state reads (`Turing.MultiTapeTM.Universal.extractT_run_delimit`) are those of the
in-place fold, since the encoding `Turing.MultiTapeTM.Universal.eInS` only appends a budget to the
number of steps.

## References

* [M. Sipser, *Introduction to the Theory of Computation*, Theorem 9.3][Sipser2013]: the
  simulation within a space budget in the proof of the space hierarchy theorem.
-/

namespace Turing.MultiTapeTM.Universal

/-! ### Simulating within a budget -/

/-- A step of the simulation within the budget `b`, keeping the first two symbols of the output:
the step of the machine described by `d` on `x`, unless the configuration it reaches is encoded by
more than `b` bits, in which case the configuration and the output stay. -/
@[expose] public def budgetStep (d : Desc) (x : List ℕ) (b : ℕ) (p : SCfg × List ℕ) :
    SCfg × List ℕ :=
  if (eCfg (step d x p.1).1).length ≤ b then
    ((step d x p.1).1, (p.2 ++ (step d x p.1).2.toList).take 2)
  else p

/-- **The universal function within a space budget.** The machine described by `d` runs on the
input `x` for `t` steps within the budget `b` (`budgetStep`); the result is the first two symbols
of its output and whether it has halted. -/
@[expose] public def budgetedUniversal (i : Desc × List ℕ × ℕ × ℕ) : List ℕ × Bool :=
  let (d, x, t, b) := i
  let final := (budgetStep d x b)^[t] (init d, [])
  (final.2, final.1.state.isNone)

/-- The encoding of inputs of `budgetedUniversal`: the number of steps in binary, the budget in
unary. -/
public abbrev eInS : Desc × List ℕ × ℕ × ℕ ↪ List Bool :=
  encProd eDesc (encProd (encList encUnary) (encProd encNat encUnary))

variable (d : Desc) (x : List ℕ) (b : ℕ)

/-- One more step of `stepOut` appends the optional output symbol of `step`. -/
public lemma stepOut_iterate_succ (j : ℕ) :
    (stepOut d x)^[j + 1] (init d, []) =
      (run d x (j + 1), ((stepOut d x)^[j] (init d, [])).2 ++
        (step d x (run d x j)).2.toList) := by
  rw [Function.iterate_succ_apply', run_succ]
  rfl

/-- **The run within the budget** is the run of the simulation up to some step, with the first two
symbols of its output; past the start, that configuration is within the budget. -/
public theorem budgetStep_iterate (i : ℕ) : ∃ j ≤ i,
    (budgetStep d x b)^[i] (init d, []) = (run d x j, ((stepOut d x)^[j] (init d, [])).2.take 2) ∧
      (j = 0 ∨ (eCfg (run d x j)).length ≤ b) := by
  induction i with
  | zero => exact ⟨0, le_rfl, rfl, Or.inl rfl⟩
  | succ i ih =>
    obtain ⟨j, hj, heq, hb⟩ := ih
    rw [Function.iterate_succ_apply', heq, budgetStep]
    dsimp only
    split_ifs with h
    · refine ⟨j + 1, by omega, ?_, Or.inr (by rwa [run_succ])⟩
      rw [stepOut_iterate_succ, List.take_two_append_take_two, run_succ]
    · exact ⟨j, by omega, rfl, hb⟩

/-- The run within the budget keeps at most two symbols of the output. -/
private lemma length_budgetStep_iterate_le (i : ℕ) :
    ((budgetStep d x b)^[i] (init d, [])).2.length ≤ 2 := by
  obtain ⟨j, -, heq, -⟩ := budgetStep_iterate d x b i
  simpa only [heq] using List.length_take_le 2 _

/-- The symbols of the output kept by the run within the budget are numbers of the description. -/
private lemma le_of_mem_budgetStep_iterate (i : ℕ) {o : ℕ}
    (ho : o ∈ ((budgetStep d x b)^[i] (init d, [])).2) : o ≤ descLen d := by
  obtain ⟨j, -, heq, -⟩ := budgetStep_iterate d x b i
  rw [heq] at ho
  exact (inv_iterate d x j).2.2 o (List.mem_of_mem_take ho)

/-- **Within the budget**, the run is the run of the simulation, with the first two symbols of its
output. -/
private theorem budgetStep_iterate_of_le {t : ℕ}
    (hb : ∀ j < t, (eCfg (run d x (j + 1))).length ≤ b) :
    (budgetStep d x b)^[t] (init d, []) = (run d x t, (simulate d x t).1.take 2) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih fun j hj => hb j (Nat.lt_succ_of_lt hj), budgetStep]
    dsimp only
    split_ifs with h
    · simp only [simulate, stepOut_iterate_succ, ← run_succ, List.take_two_append_take_two]
    · exact absurd (run_succ d x t ▸ hb t (Nat.lt_succ_self t)) h

/-- **Within the budget, the universal function**: if every configuration of the simulation within
`t` steps is encoded within `b` bits, `budgetedUniversal` returns the first two symbols of the
output of the universal function and whether the machine has halted. -/
public theorem budgetedUniversal_eq_of_le {t : ℕ}
    (hb : ∀ j < t, (eCfg (run d x (j + 1))).length ≤ b) :
    budgetedUniversal (d, x, t, b) = ((universal (d, x, t)).1.take 2, (universal (d, x, t)).2) := by
  simp only [budgetedUniversal, budgetStep_iterate_of_le d x b hb, universal]
  rfl

/-- **On the description of a machine**, within a budget that holds the configurations of the
simulation (`Turing.MultiTapeTM.Universal.cfgSpace`, linear in the space of the machine), the
budgeted universal function returns the first two symbols of the numbered output of the machine
and whether it has halted. -/
public theorem budgetedUniversal_desc {k : ℕ} {Symbol S : Type} [Fintype S] [Fintype Symbol]
    (eS : S ↪ ℕ) (eY : Symbol ↪ ℕ) (tm : MultiTapeTM k Symbol S) (x : List Symbol) (t b : ℕ)
    (hb : cfgSpace (desc eS eY tm) (x.map eY) t ≤ b) :
    budgetedUniversal (desc eS eY tm, x.map eY, t, b) =
      (((tm.runFrom (tm.initCfg x) t).output.map eY).take 2,
        (tm.runFrom (tm.initCfg x) t).state.isNone) := by
  rw [budgetedUniversal_eq_of_le _ _ _ fun j hj => ?_, universal_desc]
  refine (length_eCfg_le_space _ _ (j + 1)).trans (le_trans ?_ hb)
  have := simSpace_mono (desc eS eY tm) (x.map eY) (Nat.succ_le_of_lt hj)
  unfold cfgSpace
  gcongr

/-! ### The fold within a budget -/

/-- The states of the fold within a budget: the state of the in-place fold
(`Turing.MultiTapeTM.Universal.St`), the budget and the first two symbols of the output so far. -/
private structure SSt where
  /-- The state of the in-place fold (`Turing.MultiTapeTM.Universal.St`). -/
  state : St
  /-- The space budget on encoded configurations. -/
  budget : ℕ
  /-- The first two symbols of the output collected so far. -/
  output : List ℕ

/-- The encoding of the states of the fold within a budget, with the budget in unary. -/
private enc_structure eSSt : SSt where
  state : eSt,
  budget : encUnary,
  output : (encList encUnary)

/-- The extracted header of an input to `budgetedUniversal`: description, step count and space
budget (dropping the input tape `x`). -/
private structure BudgetHeader where
  /-- The description of the simulated machine. -/
  desc : Desc
  /-- The number of steps to simulate. -/
  steps : ℕ
  /-- The space budget on encoded configurations. -/
  budget : ℕ

/-- The encoding of `BudgetHeader`: description, binary step count and unary space budget. -/
private enc_structure eBudgetHeader : BudgetHeader where
  desc : eDesc,
  steps : encNat,
  budget : encUnary

/-- The initial state: the initial state of the in-place fold, the budget and no output. -/
private def foldInitS (i : Desc × List ℕ × ℕ × ℕ) : SSt :=
  let (d, x, t, b) := i
  ⟨foldInit (d, x, t), b, []⟩

/-- A round: one event of the countdown, as in the in-place fold. -/
private def foldNextS (p : SSt × Bool) : SSt :=
  ⟨foldNext (p.1.state, p.2), p.1.budget, p.1.output⟩

/-- The end of a pass within the budget: the step of the in-place fold if the configuration it
reaches is encoded within the budget, keeping the first two symbols of the output; otherwise the
configuration stays, one step less is left and the countdown is reset to the input head. -/
private def foldEndS (s : SSt) : SSt :=
  if (eCfg (stepAt s.state).1).length ≤ s.budget then
    ⟨foldEnd s.state, s.budget, (s.output ++ (stepAt s.state).2.toList).take 2⟩
  else
    ⟨{ s.state with
        stepsLeft := s.state.stepsLeft - 1, countdown := s.state.cfg.inputPos, cur := 0 },
      s.budget, s.output⟩

/-- Whether another pass follows. -/
private def foldContS (s : SSt) : Bool := foldCont s.state

/-- The result: the first two symbols of the output, and whether the machine has halted. -/
private def foldFinishS (s : SSt) : List ℕ × Bool := (s.output, s.state.cfg.state.isNone)

lemma streamState_foldNextS (s : SSt) (l : List Bool) (j : ℕ) :
    streamState s foldNextS l j =
      ⟨{ s.state with
          countdown := ((l.take j).foldl scan (s.state.countdown, s.state.cur)).1,
          cur := ((l.take j).foldl scan (s.state.countdown, s.state.cur)).2 },
        s.budget, s.output⟩ :=
  List.foldl_hom
    (fun a : ℕ × ℕ =>
      SSt.mk (St.mk s.state.toSimState s.state.stepsLeft a.1 a.2) s.budget s.output)
    (g₁ := scan) (g₂ := fun s b => foldNextS (s, b)) (l := l.take j)
    (init := (s.state.countdown, s.state.cur)) (fun _ _ => rfl)

/-- **The passes within the budget** follow the run within the budget, as long as steps are
left. -/
private theorem passState_foldS (t i : ℕ) :
    passState (foldInitS (d, x, t, b)) foldNextS foldEndS (events x) i =
      ⟨{ desc := d, cfg := ((budgetStep d x b)^[min i t] (init d, [])).1,
          stepsLeft := t - i,
          countdown := ((budgetStep d x b)^[min i t] (init d, [])).1.inputPos, cur := 0 }, b,
        ((budgetStep d x b)^[min i t] (init d, [])).2⟩ := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [passState, ih, streamState_foldNextS, List.take_length]
    dsimp only
    rcases Nat.lt_or_ge i t with h | h
    · rw [Nat.min_eq_left (Nat.succ_le_of_lt h), Nat.min_eq_left h.le,
        Function.iterate_succ_apply', foldEndS, stepAt_scan d x, budgetStep]
      simp only [Nat.sub_ne_zero_iff_lt.mpr h, ↓reduceIte, foldEnd, stepAt_scan d x]
      split_ifs <;>
        simp only [SSt.mk.injEq, St.mk.injEq, true_and, and_true] <;> omega
    · rw [Nat.min_eq_right (Nat.le_succ_of_le h), Nat.min_eq_right h, foldEndS, stepAt_scan d x]
      simp only [Nat.sub_eq_zero_of_le h, ↓reduceIte, foldEnd, stepAt_scan d x, Option.toList_none,
        List.append_nil, List.take_of_length_le (length_budgetStep_iterate_le d x b t)]
      split_ifs <;>
        simp only [SSt.mk.injEq, St.mk.injEq, true_and, and_true] <;> omega

/-! ### The events of the input -/

/-- The events of the encoded input of `budgetedUniversal` are the events of the symbols of `x`. -/
private theorem events_eInS (t : ℕ) : inTr.events (eInS (d, x, t, b)) = events x :=
  inTr_events_delimit _ _ _

/-! ### The size of the states -/

/-- A bound on the states of the fold within the budget `b`: the description, a configuration
within the budget or the initial one, the number of steps and the position of the input head in
binary, the largest symbol of the input, the budget in unary and two symbols of the output. -/
@[expose] public def budgetSpace (i : Desc × List ℕ × ℕ × ℕ) : ℕ :=
  let (d, x, t, b) := i
  2 * (2 * (2 * descLen d + 1 + max b (eCfg (init d)).length) + 1 +
    (2 * (encNat t).length + 1 + (2 * (encNat (x.length + 1)).length + 1 +
      x.foldr max 0))) + 1 + (2 * b + 1 + 2 * (2 * descLen d + 1))

/-- **The size of the states** of the fold within the budget. -/
private lemma length_eSSt_le (t i j : ℕ) :
    (eSSt (streamState (passState (foldInitS (d, x, t, b)) foldNextS foldEndS (events x) i)
      foldNextS (events x) j)).length ≤ budgetSpace (d, x, t, b) := by
  rw [passState_foldS, streamState_foldNextS]
  obtain ⟨j', -, heq, hb'⟩ := budgetStep_iterate d x b (min i t)
  rw [heq]
  dsimp only
  obtain ⟨hinv₁, -, hinv₂⟩ := inv_iterate d x j'
  have hout := List.length_take_le 2 ((stepOut d x)^[j'] (init d, [])).2
  have hc : (eCfg (run d x j')).length ≤ max b (eCfg (init d)).length :=
    hb'.elim (fun h0 => h0 ▸ le_max_right _ _) fun hb' => hb'.trans (le_max_left _ _)
  obtain ⟨hk, hcur⟩ := scan_take x (run d x j').inputPos 0 j
  have hr := length_encNat_mono (Nat.sub_le t i)
  have hk' := length_encNat_mono (hk.trans hinv₁.inputPos)
  have ho := length_encList_le encUnary (((stepOut d x)^[j'] (init d, [])).2.take 2)
    (b := descLen d) fun o ho => by
      simpa only [encUnary_apply, List.length_replicate] using hinv₂ o (List.mem_of_mem_take ho)
  have ho' := Nat.mul_le_mul_right (2 * descLen d + 1) hout
  enc_len [budgetSpace, descLen, eSSt_apply, eSt_apply, eSimState_apply] at *

/-! ### The parts of the fold, within bounds in the length of the state -/

open ComputableInOWithOutput

/-- The first two elements of a list, in linear time and space. -/
@[local fun_prop]
lemma take_two_deg : ComputableInDegree (fun l : List ℕ => l.take 2) (encList encUnary)
    (encList encUnary) 1 1 := by
  refine (by degree : ComputableInDegree
    (fun l : List ℕ => match l.head? with
      | none => []
      | some a => a :: l.tail.head?.toList)
    (encList encUnary) (encList encUnary) 1 1).of_enc_eq fun l => ?_
  rcases l with _ | ⟨a, _ | ⟨c, l⟩⟩ <;> rfl

/-- The first two symbols of a list followed by an optional symbol, in linear time and space. -/
lemma keepTwo_deg : ComputableInDegree
    (fun p : List ℕ × Option ℕ => (p.1 ++ p.2.toList).take 2)
    (encProd (encList encUnary) eSym) (encList encUnary) 1 1 := by
  degree

/-- The first two symbols of a list followed by an optional symbol, in time and space linear in the
encoded input. -/
public lemma keepTwo_inO :
    ComputableInOWithOutput (fun p : List ℕ × Option ℕ => (p.1 ++ p.2.toList).take 2)
    (encProd (encList encUnary) eSym) (encList encUnary)
    (fun p => (encProd (encList encUnary) eSym p).length)
    fun p => (encProd (encList encUnary) eSym p).length :=
  keepTwo_deg.inO_one

/-- The initial state, in the space of the description, the number of steps and the budget. -/
private lemma foldInitS_inO : ComputableInOWithOutput foldInitS eInS eSSt
    (fun i => (eInS i).length +
      ((encProd eDesc (encProd encNat encUnary) (i.1, i.2.2)).length + 1) ^ 2)
    fun i => (encProd eDesc (encProd encNat encUnary) (i.1, i.2.2)).length + 1 := by
  have hext := ComputableInOWithOutput.of_transducer extractT
    (f := fun i : Desc × List ℕ × ℕ × ℕ => BudgetHeader.mk i.1 i.2.2.1 i.2.2.2)
    (encIn := eInS) (encOut := eBudgetHeader) fun ⟨d, x, t, b⟩ =>
    (extractT_run_delimit (eDesc d) (encList encUnary x) (encProd encNat encUnary (t, b))).symm
  have hd := eBudgetHeader_desc_inO
  have hst := eSt_mk_inO (eSimState_mk_inO hd (init_inO.comp hd)) eBudgetHeader_steps_inO
    (const (encMid := encNat) 1) (const (encMid := encUnary) 0)
  have hg := eSSt_mk_inO hst eBudgetHeader_budget_inO (const (encMid := encList encUnary) [])
  refine ((hg.comp hext).of_enc_eq (g := foldInitS) fun ⟨_, _, _, _⟩ => rfl).mono 20 (fun i => ?_)
    fun i => ?_
  all_goals
    have : (eDesc i.1).length ≤ (encProd eDesc (encProd encNat encUnary) (i.1, i.2.2)).length := by
      enc_len
    dsimp only [Function.comp_apply, eBudgetHeader_apply, eBudgetHeaderFields]
    nlinarith

/-- A round of the countdown. -/
private lemma foldNextS_inO : ComputableInOWithOutput foldNextS (encProd eSSt encBool) eSSt
    (fun p => ((encProd eSSt encBool p).length + 1) ^ 2)
    fun p => (encProd eSSt encBool p).length + 1 := by
  have h₁ := fst eSSt encBool
  have hst := eSSt_state_inO.comp_linear h₁
  have hbud := eSSt_budget_inO.comp_linear h₁
  have hout := eSSt_output_inO.comp_linear h₁
  refine ((eSSt_mk_inO (foldNext_inO.comp (hst.prod (snd eSSt encBool))) hbud hout).of_enc_eq
    (g := foldNextS) fun _ => rfl).mono 25 (fun p => ?_) fun p => ?_
  all_goals
    have : (encProd eSt encBool (p.1.state, p.2)).length ≤ (encProd eSSt encBool p).length := by
      enc_len [eSSt_apply]
    dsimp only [Function.comp_apply]
    nlinarith

/-- Whether another pass follows. -/
private lemma foldContS_inO : ComputableInOWithOutput foldContS eSSt encBool
    (fun s => ((eSSt s).length + 1) ^ 3) fun s => (eSSt s).length + 1 := by
  have h := foldCont_inO.comp eSSt_state_inO
  refine (h.of_enc_eq (g := foldContS) fun _ => rfl).mono 2 (fun s => ?_) fun s => ?_
  all_goals
    have hle : (eSt s.state).length + 1 ≤ (eSSt s).length + 1 :=
      Nat.add_le_add_right (eSSt_state_length_le s) 1
    have := Nat.pow_le_pow_left hle 3
    have := Nat.le_self_pow (by decide : 3 ≠ 0) ((eSSt s).length + 1)
    omega

/-- The result: the first two symbols of the output, and whether the machine has halted. -/
private lemma foldFinishS_inO : ComputableInOWithOutput foldFinishS eSSt eOut
    (fun s => ((eSSt s).length + 1) ^ 3) fun s => (eSSt s).length + 1 := by
  -- bridge for #862: tidy client of the plain `state_inO`
  have hst := state_inO.comp_linear
    (eSimState_cfg_inO.comp_linear (eSt_toSimState_inO.comp_linear eSSt_state_inO))
  have hnone := (by degree : ComputableInDegree (fun o : Option ℕ => !o.isSome)
    eSym encBool 1 0).inO_one.comp_linear hst
  refine ((eSSt_output_inO.prod hnone).of_enc_eq (g := foldFinishS) fun s => ?_).mono 2
    (fun s => ?_) fun s => ?_
  · simp only [foldFinishS, Function.comp_apply]
    cases s.state.cfg.state <;> rfl
  all_goals
    have := Nat.le_self_pow (by decide : 3 ≠ 0) ((eSSt s).length + 1)
    omega

lemma length_eSSt (s : SSt) : (eSSt s).length =
    2 * (eSt s.state).length + 1 + (2 * s.budget + 1 + (encList encUnary s.output).length) := by
  rw [eSSt_apply, length_encProd (enc₁ := eSt) (enc₂ := encProd encUnary (encList encUnary)),
    length_encProd (enc₁ := encUnary) (enc₂ := encList encUnary), encUnary_apply,
    List.length_replicate]

/-- The budget test: whether the configuration the step reaches is encoded within the budget. -/
lemma budgetTest_inO : ComputableInOWithOutput
    (fun s : SSt => decide ((eCfg (stepAt s.state).1).length ≤ s.budget))
    eSSt encBool (fun s => ((eSSt s).length + 1) ^ 3) fun s => (eSSt s).length + 1 := by
  have hword := (stepAt_inO.comp eSSt_state_inO).fst'.of_enc_eq (encOut := encBits)
    (g := fun s : SSt => eCfg (stepAt s.state).1) fun _ => rfl
  obtain ⟨cS, hcS⟩ := stepAt_inO.length_le
  refine ((ComputableInOWithOutput.unaryLe.comp ((ComputableInOWithOutput.lengthUnary.comp
    hword).prod eSSt_budget_inO)).of_enc_eq fun _ => rfl).mono (3 * (4 * cS + 5) ^ 2 + 3)
    (fun s => ?_) fun s => ?_
  all_goals
    dsimp only [Function.comp_apply, encBits_apply]
    have e₁ := length_eSSt s
    have e₃ := length_encProd (enc₁ := encUnary) (enc₂ := encUnary)
      ((eCfg (stepAt s.state).1).length, s.budget)
    have h₄ := hcS s.state
    rw [length_encProd (enc₁ := eCfg) (enc₂ := eSym)] at h₄
    simp only [encUnary_apply, List.length_replicate] at e₃
    rw [e₃]
    generalize (eSSt s).length = L at *
    generalize (eCfg (stepAt s.state).1).length = w at *
    generalize (eSt s.state).length = A at *
    have h₅ : cS * (A + 1 + 1) ≤ cS * (2 * (L + 1)) := Nat.mul_le_mul_left _ (by omega)
    have hw : 2 * w + 1 + s.budget + 1 ≤ (4 * cS + 5) * (L + 1) := by nlinarith
    have hX : L + 1 ≤ (L + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
    have hA : (A + 1) ^ 3 ≤ (L + 1) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have hQ : (4 * cS + 5) * (L + 1) ≤ (4 * cS + 5) ^ 2 * (L + 1) ^ 3 :=
      Nat.mul_le_mul (Nat.le_self_pow (by norm_num) _) hX
    have hS : (2 * w + 1 + s.budget + 1) ^ 2 ≤ (4 * cS + 5) ^ 2 * (L + 1) ^ 3 :=
      calc (2 * w + 1 + s.budget + 1) ^ 2 ≤ ((4 * cS + 5) * (L + 1)) ^ 2 :=
            Nat.pow_le_pow_left hw 2
        _ = (4 * cS + 5) ^ 2 * (L + 1) ^ 2 := mul_pow ..
        _ ≤ (4 * cS + 5) ^ 2 * (L + 1) ^ 3 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
    have hQ1 : L + 1 ≤ (4 * cS + 5) ^ 2 * (L + 1) :=
      Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega))
    have hQ2 : (4 * cS + 5) * (L + 1) ≤ (4 * cS + 5) ^ 2 * (L + 1) :=
      Nat.mul_le_mul_right _ (Nat.le_self_pow (by norm_num) _)
    generalize (4 * cS + 5) ^ 2 = Q at *
    generalize (L + 1) ^ 3 = Y at *
  · have e : (3 * Q + 3) * (Y + 1) = 3 * (Q * Y) + 3 * Q + 3 * Y + 3 := by ring
    omega
  · have e : (3 * Q + 3) * (L + 1 + 1) = 3 * (Q * (L + 1)) + 3 * Q + 3 * (L + 1) + 3 := by ring
    omega

/-- The end of a pass within the budget: the step of the in-place fold, the budget test on the
length of the configuration it reaches, and either branch. -/
private lemma foldEndS_inO : ComputableInOWithOutput foldEndS eSSt eSSt
    (fun s => ((eSSt s).length + 1) ^ 3) fun s => (eSSt s).length + 1 := by
  -- the step taken
  have hkeep := keepTwo_deg.inO_one.comp_linear
    (eSSt_output_inO.prod (stepAt_inO.comp eSSt_state_inO).snd')
  have htaken : ComputableInOWithOutput (fun s : SSt =>
      SSt.mk (foldEnd s.state) s.budget ((s.output ++ (stepAt s.state).2.toList).take 2))
      eSSt eSSt (fun s => ((eSSt s).length + 1) ^ 3) fun s => (eSSt s).length + 1 := by
    refine (eSSt_mk_inO (foldEnd_inO.comp eSSt_state_inO) eSSt_budget_inO hkeep).mono 8
      (fun s => ?_) fun s => ?_
    all_goals
      have e₁ := length_eSSt s
      generalize (eSSt s).length = L at *
      generalize (eSt s.state).length = A at *
      have hX : L + 1 ≤ (L + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
      have hA : (A + 1) ^ 3 ≤ (L + 1) ^ 3 := Nat.pow_le_pow_left (by omega) 3
      omega
  -- the configuration stays
  have hsim := eSt_toSimState_inO.comp_linear eSSt_state_inO
  have hpos := eCfg_inputPos_inO.comp_linear (eSimState_cfg_inO.comp_linear hsim)
  have hstay : ComputableInOWithOutput (fun s : SSt =>
      SSt.mk { s.state with
          stepsLeft := s.state.stepsLeft - 1, countdown := s.state.cfg.inputPos, cur := 0 }
        s.budget s.output)
      eSSt eSSt (fun s => ((eSSt s).length + 1) ^ 3) fun s => (eSSt s).length + 1 := by
    have hst := eSt_mk_inO hsim
      (ComputableInOWithOutput.natPred.comp (eSt_stepsLeft_inO.comp_linear eSSt_state_inO))
      hpos (const (encMid := encUnary) 0)
    refine (eSSt_mk_inO hst eSSt_budget_inO eSSt_output_inO).mono 10 (fun s => ?_) fun s => ?_
    all_goals
      have hr : (encNat s.state.stepsLeft).length + 1 ≤ (eSSt s).length + 1 :=
        Nat.add_le_add_right ((eSt_stepsLeft_length_le s.state).trans (eSSt_state_length_le s)) 1
      have hsq := Nat.pow_le_pow_left hr 2
      have hX : (eSSt s).length + 1 ≤ ((eSSt s).length + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
      have hX2 : ((eSSt s).length + 1) ^ 2 ≤ ((eSSt s).length + 1) ^ 3 :=
        Nat.pow_le_pow_right (by omega) (by omega)
      dsimp only [Function.comp_apply]
      omega
  refine ((budgetTest_inO.ite htaken hstay).of_enc_eq (g := foldEndS) fun s => ?_).mono 2
    (fun s => ?_) fun s => ?_
  · simp only [foldEndS, decide_eq_true_eq]
  all_goals
    have : (eSSt s).length + 1 ≤ ((eSSt s).length + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
    split_ifs <;> omega

/-! ### The universal machine within a space budget -/

lemma length_eSSt_le' (t i j : ℕ) :
    (eSSt (streamState (passState (foldInitS (d, x, t, b)) foldNextS foldEndS
      (inTr.events (eInS (d, x, t, b))) i) foldNextS (inTr.events (eInS (d, x, t, b))) j)).length ≤
      budgetSpace (d, x, t, b) :=
  events_eInS d x b t ▸ length_eSSt_le d x b t i j

local instance : FinEnum InState :=
  FinEnum.ofList [.descMarker, .descBit, .marker, .bit, .digitMarker, .digit, .steps]
    fun q => by cases q <;> decide

/-- **The universal machine within a space budget.** The budgeted universal function is
computable within space linear in the bound `budgetSpace` on the states of its fold, by the
multi-pass fold of the in-place universal machine with the budget test at the end of each pass.
Each of the `t` passes reads the whole input. -/
public theorem computableInTimeAndSpace_budgetedUniversal : ∃ c,
    ComputableInTimeAndSpace budgetedUniversal eInS eOut
      (fun i => c * ((i.2.2.1 + 1) * ((eInS i).length + 1) ^ 2 * (budgetSpace i + 1) ^ 3))
      (fun i => c * (budgetSpace i + 1)) := by
  refine Exists.elim (ComputableInTimeAndSpace.multiPassFold_translate inTr
    (encQ := encFinEnum InState) foldInitS_inO foldNextS_inO
    (const (encIn := eSSt) (encMid := encBits) ([] : List Bool)) foldEndS_inO foldContS_inO
    foldFinishS_inO (passes := fun i => i.2.2.1 - 1) (g := budgetedUniversal) (encOut := eOut) ?_ ?_
    (tMax := fun i => 9 * (budgetSpace i + 1) ^ 3)
    (sMax := fun i => 9 * (budgetSpace i + 1))
    (lMax := fun i => budgetSpace i) ?_ ?_ ?_ ?_ ?_ ?_) fun c h => ?_
  case refine_1 =>
    rintro ⟨d, x, t, b⟩ i hi
    rw [events_eInS, passState_foldS]
    simp only [foldContS, foldCont, decide_eq_decide]
    omega
  case refine_2 =>
    rintro ⟨d, x, t, b⟩
    have hmin : min (t - 1 + 1) t = t := by omega
    rw [events_eInS, passState_foldS, hmin]
    simp only [encBits_apply, List.map_const', List.flatten_replicate_nil, List.nil_append,
      foldFinishS, budgetedUniversal]
  case refine_3 =>
    rintro ⟨d, x, t, b⟩ i - j -
    have := length_eSSt_le' d x b t i j
    rw [length_encProd, encBool_apply, List.length_singleton]
    generalize (eSSt _).length = a at this ⊢
    have hlin : 2 * a + 1 + 1 + 1 ≤ 3 * (budgetSpace (d, x, t, b) + 1) := by omega
    have h₁ := Nat.pow_le_pow_left hlin 2
    have h₂ : (budgetSpace (d, x, t, b) + 1) ^ 2 ≤ (budgetSpace (d, x, t, b) + 1) ^ 3 :=
      Nat.pow_le_pow_right (by omega) (by omega)
    nlinarith
  case refine_4 =>
    rintro ⟨d, x, t, b⟩ i - j -
    have := length_eSSt_le' d x b t i j
    enc_len at this ⊢
  case refine_5 =>
    rintro ⟨d, x, t, b⟩ i -
    have h₁ := length_eSSt_le' d x b t i (inTr.events (eInS (d, x, t, b))).length
    have h₂ := streamState_zero _ foldNextS (inTr.events (eInS (d, x, t, b))) ▸
      length_eSSt_le' d x b t (i + 1) 0
    have := Nat.pow_le_pow_left (Nat.add_le_add_right h₁ 1) 3
    have := Nat.pow_le_pow_left (Nat.add_le_add_right h₂ 1) 3
    have := Nat.le_self_pow (by decide : 3 ≠ 0) (budgetSpace (d, x, t, b) + 1)
    omega
  case refine_6 =>
    rintro ⟨d, x, t, b⟩ i -
    have h₁ := length_eSSt_le' d x b t i (inTr.events (eInS (d, x, t, b))).length
    have h₂ := streamState_zero _ foldNextS (inTr.events (eInS (d, x, t, b))) ▸
      length_eSSt_le' d x b t (i + 1) 0
    omega
  case refine_7 => exact fun ⟨d, x, t, b⟩ i _ j _ => length_eSSt_le' d x b t i j
  case refine_8 =>
    rintro ⟨d, x, t, b⟩
    simpa only [streamState_zero] using length_eSSt_le' d x b t (t - 1 + 1) 0
  refine ⟨20 * c, h.mono
    (fun i => ?_) fun i => ?_⟩
  all_goals
    obtain ⟨d, x, t, b⟩ := i
    dsimp only
    have hP : (encProd eDesc (encProd encNat encUnary) (d, t, b)).length ≤
        budgetSpace (d, x, t, b) := by
      enc_len [budgetSpace, descLen]
    have hE := length_eSSt_le' d x b t (t - 1 + 1) 0
    rw [streamState_zero] at hE
  · exact final_time c _ t _ _ _ hP hE
  · nlinarith

/-- The initial configuration is encoded within `11 * descLen d + 6` bits: the initial state, the
input head at `1` and blank work tapes. -/
public lemma length_eCfg_init_le : (eCfg (init d)).length ≤ 11 * descLen d + 6 := by
  have hqk : d.q₀ ≤ descLen d ∧ d.tapes ≤ descLen d := by
    enc_len [descLen, eDesc_apply]
  have ht := List.length_replicate (n := d.tapes) ▸
    length_encList_le eTape (List.replicate d.tapes ⟨0, [], []⟩) (b := 4)
      fun t ht => List.eq_of_mem_replicate ht ▸ le_rfl
  have : (encNat 1).length = 1 := rfl
  enc_len [init, eCfg_apply, eSym]

/-- **The space of the universal machine within a budget**: `budgetSpace` is linear in the
description, the budget and the lengths of the number of steps and of the length of the input in
binary, plus the largest symbol of the input. -/
public theorem budgetSpace_le (t : ℕ) :
    budgetSpace (d, x, t, b) ≤ 60 * (descLen d + 1) + 6 * b + 4 * (encNat t).length +
      4 * (encNat (x.length + 1)).length + 2 * x.foldr max 0 := by
  have := length_eCfg_init_le d
  simp only [budgetSpace]
  omega

/-- The encoded result of the universal function within a budget is within `budgetSpace`. -/
public lemma length_eOut_budgetedUniversal_le (t : ℕ) :
    (eOut (budgetedUniversal (d, x, t, b))).length ≤ budgetSpace (d, x, t, b) := by
  have ho := length_encList_le encUnary ((budgetStep d x b)^[t] (init d, [])).2 (b := descLen d)
    fun o ho => by simpa [encUnary_apply] using le_of_mem_budgetStep_iterate d x b t ho
  have := Nat.mul_le_mul_right (2 * descLen d + 1) (length_budgetStep_iterate_le d x b t)
  enc_len [budgetedUniversal, budgetSpace]

/-- **The universal machine within a space budget**, up to constants: within time
`O((t + 1) * (n + 1) ^ 2 * (budgetSpace + 1) ^ 3)` on an encoded input of length `n` and space
`O(budgetSpace)` (`Turing.MultiTapeTM.Universal.budgetSpace_le`). -/
public theorem computableInO_budgetedUniversal :
    ComputableInOWithOutput budgetedUniversal eInS eOut
      (fun i => (i.2.2.1 + 1) * ((eInS i).length + 1) ^ 2 * (budgetSpace i + 1) ^ 3)
      budgetSpace := by
  obtain ⟨c, h⟩ := computableInTimeAndSpace_budgetedUniversal
  refine .of_bounds h (c + 1) (fun _ => Nat.mul_le_mul (Nat.le_succ c) (Nat.le_succ _))
    (fun _ => Nat.mul_le_mul (Nat.le_succ c) le_rfl) fun ⟨d, x, t, b⟩ => ?_
  have := length_eOut_budgetedUniversal_le d x b t
  nlinarith

end Turing.MultiTapeTM.Universal
