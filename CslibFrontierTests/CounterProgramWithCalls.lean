/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.WithCallsSpace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.WithCallsTriple
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Context
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength

/-!
# Counter programs with calls: a usability client

No library module runs a counter program with calls yet, so these programs check the interface
of `Turing.CounterProgram.WithCalls`: runs built rule by rule or by the rules of
`Turing.CounterProgram.WithCalls.Triple` and `Turing.CounterProgram.WithCalls.Spec`, and space
bounds from `Turing.CounterProgram.WithCalls.computableInSpace` and
`Turing.CounterProgram.WithCalls.computableInLogSpace`.

* `firstBit`: a procedure stores a global register and calls a second one, which reads the first
  bit of the input.
* `nested`: two nested calls, each caller keeping a nonzero local register across its call and
  using it afterwards; the budget is exactly what the calls charge.
* `length`: the length of the input, by a primitive.
* A call of a procedure that the program does not have returns its first argument.
* `log2Length`: `⌊log₂ n⌋` of the length `n` of the input by a recursion of depth `⌊log₂ n⌋`, with
  one local register per frame, in logarithmic space.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.CounterProgramWithCalls

open Turing CounterProgram WithCalls MultiTapeTM

/-! ### Reading the first bit -/

/-- Procedure `0` stores `1` in global register `0` and calls procedure `1` on the argument `0`;
procedure `1` reads the input at the position in its local register `0`. -/
private def firstBit : WithCalls where
  procs := [.seq (.store 0 (.const 1)) (.call 0 1 [.const 0]), .read 0 (.reg 0)]

private theorem width_readCode (b : Option Bool) : width [readCode b] ≤ 10 := by
  rcases b with _ | _ | _ <;> decide

/-- The specification of `firstBit`: procedure `0` starts without registers, procedure `1` with
the global register `1` and the argument `0`; both end with the global register `1` and the first
bit of the input. -/
private def firstBitSpec (u : List Bool) : Spec where
  pre p g args := (p = 0 ∧ g = [] ∧ args = []) ∨ (p = 1 ∧ g = [1] ∧ args = [0])
  post _ _ _ g' v := g' = [1] ∧ v = readCode u[0]?
  need p _ _ := if p = 0 then 1 else 0

private theorem firstBit_holdsAt (u : List Bool) (p : ℕ) (g args : List ℕ) :
    (firstBitSpec u).HoldsAt firstBit u 10 10 p g args := by
  refine Spec.holdsAt wellFounded_lt (fun p _ _ => 1 - p) (fun p g args hpre hS => ?_) p g args
  rcases hpre with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · refine .seq (mid := (· = ([1], [])))
      (.store fun g r h => by cases h; exact ⟨by decide, by decide, rfl⟩)
      (Spec.call hS fun g r h => ?_)
    cases h
    refine ⟨by decide, by decide, .inr ⟨rfl, rfl, rfl⟩, by simp [firstBitSpec], ?_⟩
    rintro g' v ⟨rfl, rfl⟩
    exact ⟨⟨(by decide : width [1] ≤ 10), width_readCode _⟩, rfl, rfl⟩
  · exact .read fun g r h => by
      cases h
      exact ⟨⟨by decide, by decide⟩, ⟨(by decide : width [1] ≤ 10), width_readCode _⟩, rfl, rfl⟩

example : ComputableInSpaceWithOutput (fun w : List Bool => readCode w[0]?) encBits encNat
    fun w => 0 + 10 + 10 + 1 + Nat.log2 (encBits w).length := by
  refine firstBit.computableInSpace 0 (glob := fun _ => []) (args := fun _ => [])
    (S := fun _ => 0) (W := fun _ => 10) (G := fun _ => 10) (B := fun _ => 1)
    (ComputableInSpaceWithOutput.budget_const []) (ComputableInSpaceWithOutput.budget_const [])
    fun w => ?_
  obtain ⟨v, hv, _, -, rfl⟩ :=
    (firstBit_holdsAt (encBits w) 0 [] []).returns (.inl ⟨rfl, rfl, rfl⟩)
  exact hv

/-! ### Registers kept across nested calls -/

/-- Procedure `0` keeps `5` in its local register `1` across a call of procedure `1`, which keeps
`2` in its local register `1` across a call of procedure `2`, which adds one to its argument. Each
caller adds its kept register to the value of its call, so procedure `0` returns `1 + 2 + 5`. -/
private def nested : WithCalls where
  procs :=
    [.seq (.assign 1 (.const 5)) (.seq (.call 0 1 [.const 0]) (.assign 0 (.add (.reg 0) (.reg 1)))),
      .seq (.assign 1 (.const 2)) (.seq (.call 0 2 [.reg 0]) (.assign 0 (.add (.reg 0) (.reg 1)))),
      .assign 0 (.add (.reg 0) (.const 1))]

/-- The inner call charges the width `6` of the registers `[0, 2]` of procedure `1` plus one, and
the outer call the width `8` of the registers `[0, 5]` of procedure `0` plus one plus the budget
`7` of procedure `1`: the budget `16` is exactly enough. -/
private theorem nested_returns (w : List Bool) : nested.Returns w 16 0 0 [] [] 16 8 := by
  have h₂ : nested.Runs w 16 0 (nested.body 2) ([], [0]) 0 ([], [1]) :=
    .assign ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
  have h₁ : nested.Runs w 16 0 (nested.body 1) ([], [0]) 7 ([], [3, 2]) :=
    .seq (.assign ⟨by decide, by decide⟩ ⟨by decide, by decide⟩)
      (.seq (.call ⟨by decide, by decide⟩ h₂ ⟨by decide, by decide⟩ (by decide))
        (.assign ⟨by decide, by decide⟩ ⟨by decide, by decide⟩))
  exact ⟨_, .seq (.assign ⟨by decide, by decide⟩ ⟨by decide, by decide⟩)
    (.seq (.call ⟨by decide, by decide⟩ h₁ ⟨by decide, by decide⟩ (by decide))
      (.assign ⟨by decide, by decide⟩ ⟨by decide, by decide⟩)), rfl⟩

example : ComputableInSpaceWithOutput (fun _ : List Bool => 8) encBits encNat
    fun w => 0 + 16 + 0 + 16 + Nat.log2 (encBits w).length :=
  nested.computableInSpace 0 (glob := fun _ => []) (args := fun _ => []) (S := fun _ => 0)
    (ComputableInSpaceWithOutput.budget_const []) (ComputableInSpaceWithOutput.budget_const [])
    fun w =>
    nested_returns (encBits w)

/-! ### The length of the input -/

/-- The length of the input word, as a primitive. -/
private def inputLength : Prim :=
  ⟨fun x => x.2.length, ComputableInSpaceWithOutput.budget_inputLength (encA := encBits) (.refl _)⟩

/-- Procedure `0` stores the length of the input in its local register `0`. -/
private def length : WithCalls where
  procs := [.prim 0 0 []]
  prims := [inputLength]

example : ComputableInSpaceWithOutput (fun w : List Bool => w.length) encBits encNat
    fun w => 0 + width [w.length] + 0 + 0 + Nat.log2 (encBits w).length :=
  length.computableInSpace 0 (glob := fun _ => []) (args := fun _ => []) (S := fun _ => 0)
    (ComputableInSpaceWithOutput.budget_const []) (ComputableInSpaceWithOutput.budget_const [])
    fun w => by
    obtain ⟨x, hx, hv⟩ := Triple.prim (P := length) (w := encBits w) (i := 0) (k := 0) (args := [])
      (pre := (· = ([], [])))
      (post := fun x => x.2.getD 0 0 = w.length) (fun g r h => by
        cases h
        exact ⟨⟨le_rfl, Nat.zero_le _⟩, ⟨le_rfl, le_rfl⟩, rfl⟩) _ rfl
    exact ⟨x, hx, hv⟩

/-! ### A call of a missing procedure -/

/-- The program has no procedure `7`, so the call runs `skip` and returns its first argument. -/
example (w : List Bool) :
    (⟨[.call 0 7 [.const 3, .const 4]], []⟩ : WithCalls).Returns w 20 0 0 [] [] 1 3 :=
  ⟨_, .call ⟨by decide, by decide⟩ (.skip (n := 0) ⟨by decide, by decide⟩) ⟨by decide, by decide⟩
    (by decide), rfl⟩

/-! ### `⌊log₂ n⌋` by recursion -/

/-- Procedure `0` stores the length `n` of the input in global register `0` and calls procedure
`1`. Procedure `1` returns `0` if global register `0` holds `m < 2`, and otherwise halves it and
returns one more than its own value. Every frame keeps one local register, cleared before the
call. -/
private def log2Length : WithCalls where
  procs :=
    [.seq (.prim 0 0 []) (.seq (.store 0 (.reg 0)) (.seq (.assign 0 (.const 0)) (.call 0 1 []))),
      .seq (.load 0 0) (.ite (.reg 0) (.const 2) (.assign 0 (.const 0))
        (.seq (.store 0 (.div (.reg 0) (.const 2))) (.seq (.assign 0 (.const 0))
          (.seq (.call 0 1 []) (.assign 0 (.add (.reg 0) (.const 1)))))))]
  prims := [inputLength]

/-- The specification of `log2Length` on an input of length `N`: procedure `1`, started with
`m ≤ N` in global register `0`, returns `⌊log₂ m⌋` and leaves a number at most `N` there, within
the budget `2 ⌊log₂ m⌋`. -/
private def log2Spec (N : ℕ) : Spec where
  pre p g args := args = [] ∧ (p = 0 ∧ g = [] ∨ p = 1 ∧ ∃ m ≤ N, g = [m])
  post p g _ g' v := (∃ m ≤ N, g' = [m]) ∧ v = Nat.log2 (if p = 0 then N else g.getD 0 0)
  need p g _ := 2 * Nat.log2 (if p = 0 then N else g.getD 0 0) + 2 * (1 - p)

/-- The width of one register at most `N`. -/
private abbrev log2Width (N : ℕ) : ℕ := 2 * (encNat N).length + 1

private theorem width_single_le {N v : ℕ} (h : v ≤ N) : width [v] ≤ log2Width N := by
  have := length_encNat_mono h
  simp only [log2Width, width_cons, width_nil]
  omega

private theorem fits_single {N a b : ℕ} (ha : a ≤ N) (hb : b ≤ N) :
    Fits (log2Width N) (log2Width N) ([a], [b]) :=
  ⟨width_single_le ha, width_single_le hb⟩

/-- One halving step of `⌊log₂ m⌋`; Mathlib states it only through `Nat.log2_def`. -/
private theorem log2_eq {m : ℕ} (h : 2 ≤ m) : Nat.log2 m = Nat.log2 (m / 2) + 1 := by
  rw [Nat.log2_def]
  simp [h]

private theorem log2_holdsAt (u : List Bool) (p : ℕ) (g args : List ℕ) :
    (log2Spec u.length).HoldsAt log2Length u (log2Width u.length) (log2Width u.length) p g
      args := by
  set N := u.length
  have h0 : (0 : ℕ) ≤ N := Nat.zero_le _
  refine Spec.holdsAt wellFounded_lt (fun p g _ => if p = 0 then N + 1 else g.getD 0 0)
    (fun p g args hpre hS => ?_) p g args
  obtain ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, m, hm, rfl⟩⟩ := hpre
  · -- procedure `0`
    refine .seq (mid := (· = ([], [N]))) (.prim fun g r h => by
        cases h
        exact ⟨⟨by simp, by simp⟩, ⟨by simp, (width_single_le le_rfl : width [N] ≤ _)⟩, rfl⟩)
      (.seq (mid := (· = ([N], [N]))) (.store fun g r h => by
          cases h
          exact ⟨⟨by simp, width_single_le le_rfl⟩, fits_single le_rfl le_rfl, rfl⟩)
        (.seq (mid := (· = ([N], [0]))) (.assign fun g r h => by
            cases h
            exact ⟨fits_single le_rfl le_rfl, fits_single le_rfl h0, rfl⟩)
          (Spec.call hS fun g r h => ?_)))
    cases h
    refine ⟨fits_single le_rfl h0, by simp, ⟨rfl, .inr ⟨rfl, N, le_rfl, rfl⟩⟩,
      by simp [log2Spec]; omega, ?_⟩
    rintro g' v ⟨⟨m', hm', rfl⟩, rfl⟩
    exact ⟨fits_single hm' ((Nat.log2_le_self _).trans (by simp)), ⟨m', hm', rfl⟩, by simp [write]⟩
  · -- procedure `1`
    refine .seq (mid := (· = ([m], [m]))) (.load fun g r h => by
        cases h
        exact ⟨⟨width_single_le hm, by simp⟩, fits_single hm hm, rfl⟩) (.ite ?_ ?_)
    · refine .assign fun g r ⟨h, hlt⟩ => ?_
      cases h
      refine ⟨fits_single hm hm, fits_single hm h0, ⟨m, hm, rfl⟩, ?_⟩
      simp only [Expr.eval_reg, Expr.eval_const, List.getD_cons_zero] at hlt
      rw [Nat.log2_def]
      simp [write, show ¬ 2 ≤ m by omega]
    · refine .seq (mid := (· = ([m / 2], [m]) ∧ 2 ≤ m)) (.store fun g r ⟨h, hge⟩ => ?_)
        (.seq (mid := (· = ([m / 2], [0]) ∧ 2 ≤ m)) (.assign fun g r ⟨h, hge⟩ => ?_)
          (.seq (mid := fun x => ∃ m' ≤ N, x = ([m'], [Nat.log2 (m / 2)]) ∧ 2 ≤ m)
            (Spec.call hS fun g r ⟨h, hge⟩ => ?_) (.assign fun g r ⟨m', hm', h, hge⟩ => ?_)))
      · cases h
        simp only [Expr.eval_reg, Expr.eval_const, List.getD_cons_zero] at hge
        exact ⟨fits_single hm hm, fits_single (by simp; omega) hm, by simp [write], hge⟩
      · cases h
        exact ⟨fits_single (by omega) hm, fits_single (by omega) h0, rfl, hge⟩
      · cases h
        refine ⟨fits_single (by omega) h0, by simp; omega,
          ⟨rfl, .inr ⟨rfl, m / 2, by omega, rfl⟩⟩, ?_, ?_⟩
        · simp [log2Spec, log2_eq hge]
          omega
        · rintro g' v ⟨⟨m', hm', rfl⟩, rfl⟩
          refine ⟨fits_single hm' ?_, m', hm', by simp [write], hge⟩
          exact (Nat.log2_le_self _).trans (by simp; omega)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        have := log2_eq hge
        refine ⟨fits_single hm' ((Nat.log2_le_self _).trans (by omega)),
          fits_single hm' ?_, ⟨m', hm', rfl⟩, ?_⟩
        · simp only [Expr.eval_add, Expr.eval_reg, Expr.eval_const, List.getD_cons_zero]
          rw [← this]
          exact (Nat.log2_le_self _).trans hm
        · simp [write, this]

/-- `⌊log₂ n⌋` of the length `n` of the input in logarithmic space, through the recursion of
`log2Length`. -/
example : ComputableInLogSpace (fun w : List Bool => Nat.log2 w.length) encBits encNat := by
  refine log2Length.computableInLogSpace 0 (glob := fun _ => []) (args := fun _ => [])
    (S := fun _ => 0) (W := fun w => log2Width w.length) (G := fun w => log2Width w.length)
    (B := fun w => 2 * Nat.log2 w.length + 2)
    (ComputableInSpaceWithOutput.budget_const []) (ComputableInSpaceWithOutput.budget_const [])
    (fun w => ?_)
    (.const 0 _) ?_ ?_ ?_
  · obtain ⟨v, hv, -, -, hval⟩ :=
      (log2_holdsAt (encBits w) 0 [] []).returns ⟨rfl, .inl ⟨rfl, rfl⟩⟩
    subst hval
    simpa [log2Spec] using hv
  all_goals
    refine .of_le_linear 4 3 fun w => ?_
    have := length_encNat_le_log2 (le_refl (encBits w).length)
    simp only [log2Width, encBits_apply] at this ⊢
    omega

end CslibFrontierTests.CounterProgramWithCalls
