/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FrameRecursion
import CslibFrontier.Tactic.EncLen

/-!
# Recursion with linear scratch space

A recursion in which the body works in space linear in what it reads: the frame in control, the
waiting frames and the shared state, and the logarithm of the length of the input. Then only the
frames that wait are charged along a chain of calls. The scratch space is charged once, with a
constant that depends on neither the depth nor the number of calls.

## Main definitions

* `Turing.MultiTapeTM.Calls`: the runs of a body, with the length of the saved frames.

## Main results

* `Turing.MultiTapeTM.ComputableInSpaceWithOutput.recWithCalls`: the value and the final state of a
  recursion
  with linear scratch space.
-/

public section

namespace Turing.MultiTapeTM

open ComputableInSpaceWithOutput CallStack

variable {α φ β σ : Type}

/-- Above the waiting frames `l`, control with the frame, returned value and state `c` returns
`r`. The control frames and states have length at most `W`, the frames waiting above `l` cost
at most `n`, and every return satisfies `AnswerOk`. -/
inductive Calls (body : (((φ × Option β) × List φ) × σ) × α → ((φ × φ) ⊕ β) × σ)
    (encF : φ ↪ List Bool) (encS : σ ↪ List Bool) (a : α) (W : ℕ) :
    List φ → (φ × Option β) × σ → ℕ → β × σ → (AnswerOk : β → Prop := fun _ => True) → Prop
  /-- The body returns an admitted value. -/
  | ret {l : List φ} {c : φ × Option β} {s s' : σ} {v : β} {n : ℕ} {AnswerOk : β → Prop}
      (hbody : body (((c, l), s), a) = (.inr v, s'))
      (hf : (encF c.1).length ≤ W) (hs : (encS s).length ≤ W)
      (hv : AnswerOk v := by trivial) :
      Calls body encF encS a W l (c, s) n (v, s') AnswerOk
  /-- The body calls `child`, and `saved` resumes with its value. -/
  | call {l : List φ} {c : φ × Option β} {s s' : σ} {saved child : φ} {n n₁ n₂ : ℕ}
      {r₁ r₂ : β × σ} {AnswerOk : β → Prop} :
    body (((c, l), s), a) = (.inl (saved, child), s') → (encF c.1).length ≤ W →
    (encS s).length ≤ W → Calls body encF encS a W (saved :: l) ((child, none), s') n₁ r₁ AnswerOk →
    Calls body encF encS a W l ((saved, some r₁.1), r₁.2) n₂ r₂ AnswerOk →
    (encF saved).length + 1 + n₁ ≤ n → n₂ ≤ n →
    Calls body encF encS a W l (c, s) n r₂ AnswerOk

namespace Calls

variable {body : (((φ × Option β) × List φ) × σ) × α → ((φ × φ) ⊕ β) × σ}
  {encF : φ ↪ List Bool} {encB : β ↪ List Bool} {encS : σ ↪ List Bool} {a : α} {W : ℕ}
  {l : List φ} {c : (φ × Option β) × σ} {n : ℕ} {r : β × σ} {AnswerOk : β → Prop}

/-- The final result is admitted by the same predicate as the child returns. -/
theorem answer_ok (h : Calls body encF encS a W l c n r AnswerOk) : AnswerOk r.1 := by
  induction h with
  | ret _ _ _ hv => exact hv
  | call _ _ _ _ _ _ _ _ ih => exact ih

private theorem runs {A : ℕ} {T : (((φ × Option β) × List φ) × σ) × α → ℕ} {b N : ℕ}
    (hT : ∀ q, T (q, a) = (encProd (encProd (encProd encF (encSilentOption encB)) (encList encF))
      encS q).length + A) (hb : ∀ v, AnswerOk v → (encB v).length ≤ b)
    (h : Calls body encF encS a W l c n r AnswerOk) (hc : ∀ v ∈ c.1.2, AnswerOk v)
    (hN : cost encF l + n ≤ N) :
    Runs body T encF a l c (n + (20 * W + 20 * b + 20 * N + A + 40)) r := by
  have hfit {l : List φ} {f : φ} {o : Option β} {s : σ} {n : ℕ} {ok : β → Prop}
      (bound : ∀ v, ok v → (encB v).length ≤ b) (hf : (encF f).length ≤ W)
      (hs : (encS s).length ≤ W) (ho : ∀ v ∈ o, ok v) (hl : cost encF l + n ≤ N) :
      T ((((f, o), l), s), a) ≤ n + (20 * W + 20 * b + 20 * N + A + 40) + cost encF l := by
    have hl' := CallStack.length_encList_le encF l
    have hb' : (encSilentOption encB o).length ≤ b + 1 := by
      rcases o with _ | v
      · simp
      · simpa using bound v (ho v (by simp))
    enc_len [hT]
  induction h with
  | ret hbody hf hs _ => exact .ret hbody (hfit hb hf hs hc hN)
  | @call l c s s' saved child n n₁ n₂ r₁ r₂ ok hbody hf hs hchild _ hn₁ hn₂ ih₁ ih₂ =>
    have hnone : ∀ v ∈ (none : Option β), ok v := by simp
    have hsome : ∀ v ∈ some r₁.1, ok v := by simpa using hchild.answer_ok
    exact .call hbody (hfit hb hf hs hc hN)
      (ih₁ hb hnone (by rw [cost_cons]; omega)) (ih₂ hb hsome (by omega)) (by omega) (by omega)

end Calls

namespace ComputableInSpaceWithOutput

variable {encA : α ↪ List Bool} {encF : φ ↪ List Bool} {encB : β ↪ List Bool}
  {encS : σ ↪ List Bool}

/-- **Recursion with linear scratch space.** The body takes a frame, the value that a call has just
returned to it, if any, the waiting frames, the innermost first, the shared state and the input.
It is computable in space linear in those registers and logarithmic in the input. On input `a`,
the run uses control frames and states of length at most `W a` and waiting frames of cost at most
`B a`. Only the answers admitted by the run predicate need an encoding bound `b a`. -/
theorem recWithCalls {body : (((φ × Option β) × List φ) × σ) × α → ((φ × φ) ⊕ β) × σ}
    {init : α → φ × σ} {f : α → β × σ} {S W B b : α → ℕ} {AnswerOk : α → β → Prop}
    (hinit : ComputableInSpaceWithOutput init encA (encProd encF encS) S)
    (hbody : ComputableInSpaceWithOutput body
      (encProd (encProd (encProd (encProd encF (encSilentOption encB)) (encList encF)) encS) encA)
      (encProd (encSum (encProd encF encF) encB) encS) fun p =>
        (encProd (encProd (encProd encF (encSilentOption encB)) (encList encF)) encS p.1).length +
          Nat.log2 (encA p.2).length)
    (hb : ∀ a v, AnswerOk a v → (encB v).length ≤ b a)
    (h : ∀ a, Calls body encF encS a (W a) [] (((init a).1, none), (init a).2) (B a) (f a)
      (AnswerOk a)) :
    ComputableInSpaceWithOutput f encA (encProd encB encS)
      fun a => S a + W a + B a + b a + Nat.log2 (encA a).length := by
  refine (recWithRuns hinit hbody fun a => (h a).runs (A := Nat.log2 (encA a).length)
    (fun _ => rfl) (hb a) (by simp) (N := B a) (by simp)).weaken ⟨100, fun a => ?_⟩
  dsimp only
  omega

end ComputableInSpaceWithOutput

end Turing.MultiTapeTM
