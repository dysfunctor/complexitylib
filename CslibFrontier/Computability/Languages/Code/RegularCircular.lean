/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.Code.RegularDecision
public import CslibFrontier.Computability.Languages.Code.Synchronization

/-!
# Deciding circular codes for regular languages

Table 9.1 of Jürgensen and Konstantinidis [JurgensenKonstantinidis1997, §9, p. 576] lists the
classes `L_circular` of circular codes and `L_unif-synch` of uniformly synchronous codes as
decidable for regular languages, citing [73], with the remark "[78] for finite". This module
proves the circular-code entry for regular languages and the uniform-synchronization entry for
finite languages: for a finite DFA `M` over a finite alphabet, it is decidable whether
`M.accepts` satisfies condition (C_circular) (`IsCircularCode`, p. 556), and, when `M.accepts`
is finite, whether it is a uniformly synchronous code (Definition 4.2, p. 535, noiseless channel,
η = *).

By `isCircularCode_iff_forall_kstar`, `K` fails to be circular iff there are nonempty words `w`,
`s` and a message `y ∈ K*` with `w s ∈ K` and `s y w ∈ K*`. Such a word `z = s y w` is guessed
together with two marking tracks, each marking the last letter of every factor (as in
`pairDFA`). The first track is a factorization of `z` over `K`, checked by `pairDFA.cutDFA M`.
The second track marks the end of `s` and of each factor of `y` and leaves `w` unmarked; for a
guessed state `q`, `wrapCutDFA M q` runs `M` on `s` from `q`, requires acceptance at the first
mark, checks the factors of `y`, and finally requires that `M` reaches `q` on `w` from its start
state, so that `w s ∈ M.accepts`. Hence `M.accepts` is circular iff `circularDFA M q` accepts
nothing for every state `q` (`isCircularCode_accepts_iff`).

For finite languages, Corollary 6.1 (p. 557, `isCircularCode_iff_exists_isUniformlySynchronous`)
turns this into a decision procedure for uniformly synchronous codes
(`isUniformlySynchronousCode_accepts_iff_of_finite`). For infinite regular languages the two
classes differ, and the `L_unif-synch` entry for regular languages is not formalized here.

The source assumes an alphabet with `|X| > 1` [JurgensenKonstantinidis1997, p. 522]; the results
here hold for every finite alphabet. The table cites [73] and [78] and gives no procedure; the
procedure here is original.

## Main definitions

* `Cslib.Language.wrapCutDFA`, `Cslib.Language.circularDFA`: the automata above.

## Main results

* `Cslib.Language.isCircularCode_accepts_iff`: the automaton characterization.
* `Cslib.Language.instDecidableIsCircularCodeAccepts`: the decision procedure for circularity.
* `Cslib.Language.isUniformlySynchronousCode_accepts_iff_of_finite`,
  `Cslib.Language.decidableUniformlySynchronousCodeAcceptsOfFinite`: uniformly synchronous codes
  among finite DFA languages.

## References

* [H. Jürgensen, S. Konstantinidis, *Codes*][JurgensenKonstantinidis1997], in *Handbook of Formal
  Languages*, Vol. 1, Ch. 8, pp. 511–607, 1997.
-/

public section

namespace Cslib.Language

open InformationTheory
open scoped Computability

universe u v

variable {α : Type u} {σ : Type v}

variable (M : DFA α σ) [DecidablePred (· ∈ M.accept)]

/-- The automaton for the wrapped marking track: started inside a factor in state `q`, it reads
cut-marked factors like `pairDFA.cutDFA M`, records whether a mark was read, and accepts iff a
mark was read and the run ends inside a factor in state `q` again. -/
@[expose] def wrapCutDFA (q : σ) : DFA (α × Bool) (Option (Option σ) × Bool) where
  step := fun (o, seen) x => ((pairDFA.cutDFA M).step o x, seen || x.2)
  start := (some (some q), false)
  accept := {(some (some q), true)}

/-- The automaton of witnesses against circularity with guessed state `q`: the first marking
track is a factorization over `M.accepts`, the second one is accepted by `wrapCutDFA M q`. -/
@[expose] def circularDFA (q : σ) :
    DFA (α × Bool × Bool) (Option (Option σ) × (Option (Option σ) × Bool)) :=
  ((pairDFA.cutDFA M).comap fun (a, left, _) => (a, left)).inter
    ((wrapCutDFA M q).comap fun (a, _, right) => (a, right))

/-- Acceptance in `circularDFA M q` is decidable when state equality in `M` is decidable. -/
instance instDecidableMemAcceptCircularDFA [DecidableEq σ] (q : σ) :
    DecidablePred (· ∈ (circularDFA M q).accept) :=
  fun (s₁, s₂) => inferInstanceAs (Decidable (s₁ = some none ∧ s₂ = (some (some q), true)))

private theorem wrapCutDFA_evalFrom (q : σ) (o : Option (Option σ)) (b : Bool)
    (z : List (α × Bool)) :
    (wrapCutDFA M q).evalFrom (o, b) z =
      ((pairDFA.cutDFA M).evalFrom o z, b || z.any (·.2)) := by
  induction z generalizing o b with
  | nil => simp
  | cons x z ih =>
    rw [DFA.evalFrom_cons, DFA.evalFrom_cons]
    change (wrapCutDFA M q).evalFrom ((pairDFA.cutDFA M).step o x, b || x.2) z = _
    rw [ih, List.any_cons, Bool.or_assoc]

private theorem cutDFA_evalFrom_map_false (o : Option σ) {w : List α} (hw : w ≠ []) :
    (pairDFA.cutDFA M).evalFrom (some o) (w.map (·, false)) =
      some (some (M.evalFrom (o.getD M.start) w)) := by
  induction w generalizing o with
  | nil => exact absurd rfl hw
  | cons a t ih =>
    cases t with
    | nil => rfl
    | cons b t =>
      rw [List.map_cons, DFA.evalFrom_cons]
      exact ih (some _) (List.cons_ne_nil _ _)

private theorem map_fst_map_false (w : List α) :
    List.map (Prod.fst ∘ fun a => (a, false)) w = w := by
  induction w <;> simp_all

/-- A run from inside a factor that reaches the cut state reads a marked letter. -/
private theorem exists_mark_of_cutDFA_evalFrom {p : σ} {z : List (α × Bool)}
    (h : (pairDFA.cutDFA M).evalFrom (some (some p)) z = some none) : ∃ x ∈ z, x.2 = true := by
  induction z generalizing p with
  | nil => simp at h
  | cons x z ih =>
    obtain ⟨a, b⟩ := x
    cases b with
    | true => exact ⟨_, List.mem_cons_self, rfl⟩
    | false =>
      obtain ⟨y, hy, hy'⟩ := ih (p := M.step p a)
        (by simpa [DFA.evalFrom_cons, pairDFA.cutDFA] using h)
      exact ⟨y, List.mem_cons_of_mem _ hy, hy'⟩

/-- A marked word splits at its last marked letter. -/
private theorem exists_eq_append_mark {z : List (α × Bool)} (h : ∃ x ∈ z, x.2 = true) :
    ∃ z₁ a, ∃ w : List α, z = z₁ ++ (a, true) :: w.map (·, false) := by
  induction z with
  | nil => simp at h
  | cons x z ih =>
    by_cases hz : ∃ y ∈ z, y.2 = true
    · obtain ⟨z₁, a, w, rfl⟩ := ih hz
      exact ⟨x :: z₁, a, w, rfl⟩
    · obtain ⟨a, b⟩ := x
      obtain ⟨y, hy, hy'⟩ := h
      obtain rfl : b = true := by
        rcases List.mem_cons.mp hy with rfl | hy
        · exact hy'
        · exact absurd ⟨y, hy, hy'⟩ hz
      refine ⟨[], a, z.map Prod.fst, ?_⟩
      simp only [not_exists, not_and, Bool.not_eq_true] at hz
      simp only [List.nil_append, List.map_map, List.cons.injEq, true_and]
      conv_lhs => rw [← List.map_id z]
      exact List.map_congr_left fun y hy => Prod.ext rfl (by simpa using (hz y hy).symm)

private theorem mem_accepts_wrapCutDFA {q : σ} {z : List (α × Bool)} :
    z ∈ (wrapCutDFA M q).accepts ↔ ∃ s Y w, M.evalFrom q s ∈ M.accept ∧ s ≠ [] ∧
      (∀ v ∈ Y, v ∈ M.accepts ∧ v ≠ []) ∧ w ≠ [] ∧ M.evalFrom M.start w = q ∧
      z = markLast s ++ encodeCuts Y ++ w.map (·, false) := by
  have hiff : z ∈ (wrapCutDFA M q).accepts ↔
      (pairDFA.cutDFA M).evalFrom (some (some q)) z = some (some q) ∧ z.any (·.2) = true := by
    change (wrapCutDFA M q).evalFrom (some (some q), false) z ∈
      ({(some (some q), true)} : Set _) ↔ _
    rw [wrapCutDFA_evalFrom, Set.mem_singleton_iff, Prod.mk.injEq, Bool.false_or]
  rw [hiff]
  clear hiff
  constructor
  · rintro ⟨hrun, hmark⟩
    obtain ⟨z₁, a, w, rfl⟩ := exists_eq_append_mark (by simpa using hmark)
    rw [DFA.evalFrom_of_append, DFA.evalFrom_cons] at hrun
    have ht : (pairDFA.cutDFA M).step ((pairDFA.cutDFA M).evalFrom (some (some q)) z₁)
        (a, true) = some none := by
      have hcases : ∀ t, (pairDFA.cutDFA M).step t (a, true) = some none ∨
          (pairDFA.cutDFA M).step t (a, true) = none := by
        rintro (_ | o)
        · exact Or.inr rfl
        · by_cases hp : M.step (o.getD M.start) a ∈ M.accept
          · exact Or.inl (by simp [pairDFA.cutDFA, hp])
          · exact Or.inr (by simp [pairDFA.cutDFA, hp])
      rcases hcases ((pairDFA.cutDFA M).evalFrom (some (some q)) z₁) with h | h
      · exact h
      · rw [h, cutDFA_evalFrom_none] at hrun
        exact absurd hrun (by simp)
    rw [ht] at hrun
    have hw : w ≠ [] := by
      rintro rfl
      simp at hrun
    rw [cutDFA_evalFrom_map_false M none hw] at hrun
    have hpre :
        (pairDFA.cutDFA M).evalFrom (some (some q)) (z₁ ++ [(a, true)]) = some none := by
      rw [DFA.evalFrom_of_append]
      exact ht
    rcases exists_of_cutDFA_evalFrom M hpre with ⟨h, -⟩ | ⟨s, Y, hs, hacc, hY, heq⟩
    · simp at h
    · refine ⟨s, Y, w, by simpa using hacc, hs, hY, hw, by simpa using hrun, ?_⟩
      rw [← heq, List.append_assoc, List.singleton_append]
  · rintro ⟨s, Y, w, hacc, hs, hY, hw, rfl, rfl⟩
    have h₁ : (pairDFA.cutDFA M).evalFrom (some (some (M.evalFrom M.start w)))
        (markLast s ++ encodeCuts Y) = some none := by
      rw [DFA.evalFrom_of_append, cutDFA_evalFrom_markLast M _ hs]
      simp only [Option.getD_some, hacc, ↓reduceIte]
      exact cutDFA_evalFrom_encodeCuts M hY
    refine ⟨?_, ?_⟩
    · rw [DFA.evalFrom_of_append, h₁, cutDFA_evalFrom_map_false M none hw]
      rfl
    · obtain ⟨x, hx, hx'⟩ := exists_mark_of_cutDFA_evalFrom M h₁
      exact List.any_eq_true.mpr ⟨x, List.mem_append_left _ hx, hx'⟩

/-- **Circular codes recognized by automata.** `M.accepts` satisfies condition (C_circular)
exactly when, for every state `q`, the automaton `circularDFA M q` of witnesses against
circularity accepts nothing. -/
theorem isCircularCode_accepts_iff :
    IsCircularCode M.accepts ↔ ∀ q, ¬∃ z, z ∈ (circularDFA M q).accepts := by
  rw [isCircularCode_iff_forall_kstar]
  constructor
  · rintro h q ⟨z, hz⟩
    rw [circularDFA, DFA.accepts_inter, Language.mem_inf, DFA.accepts_comap,
      DFA.accepts_comap] at hz
    obtain ⟨h₁, h₂⟩ := hz
    obtain ⟨U, hU, he₁⟩ := (mem_accepts_cutDFA M).mp h₁
    obtain ⟨s, Y, w, hacc, hs, hY, hw, rfl, he₂⟩ := (mem_accepts_wrapCutDFA M).mp h₂
    have hflat : U.flatten = s ++ Y.flatten ++ w := by
      have h₁' := congrArg (List.map Prod.fst) he₁
      have h₂' := congrArg (List.map Prod.fst) he₂
      simp only [map_fst_encodeCuts, List.map_map, List.map_append, map_fst_markLast,
        Function.comp_def, List.map_id'] at h₁' h₂'
      rw [h₁', h₂']
    refine h w s Y.flatten hw hs ?_ (Language.join_mem_kstar fun v hv => (hY v hv).1) ?_
    · change M.evalFrom M.start (w ++ s) ∈ M.accept
      rw [DFA.evalFrom_of_append]
      exact hacc
    · exact hflat ▸ Language.join_mem_kstar fun v hv => (hU v hv).1
  · intro h w s y hw hs hws hy hsyw
    obtain ⟨Y, rfl, hY⟩ := Language.mem_kstar_iff_exists_nonempty.mp hy
    obtain ⟨U, hU, hUK⟩ := Language.mem_kstar_iff_exists_nonempty.mp hsyw
    set e₁ := encodeCuts U
    set e₂ := markLast s ++ encodeCuts Y ++ w.map (·, false)
    have hfst : e₁.map Prod.fst = e₂.map Prod.fst := by
      simp only [e₁, e₂, map_fst_encodeCuts, List.map_append, map_fst_markLast, List.map_map,
        ← hU]
      rw [map_fst_map_false]
    obtain ⟨hz₁, hz₂⟩ := map_zipWith_tracks hfst
    refine h (M.evalFrom M.start w) ⟨List.zipWith (fun x y => (x.1, x.2, y.2)) e₁ e₂, ?_⟩
    rw [circularDFA, DFA.accepts_inter, Language.mem_inf, DFA.accepts_comap, DFA.accepts_comap]
    refine ⟨?_, ?_⟩
    · change _ ∈ (pairDFA.cutDFA M).accepts
      rw [hz₁, mem_accepts_cutDFA]
      exact ⟨U, hUK, rfl⟩
    · change _ ∈ (wrapCutDFA M _).accepts
      rw [hz₂, mem_accepts_wrapCutDFA]
      refine ⟨s, Y, w, ?_, hs, hY, hw, rfl, rfl⟩
      rw [← DFA.evalFrom_of_append]
      exact hws

/-- **Jürgensen–Konstantinidis, Table 9.1, row `L_circular`.** Whether the language of a finite
DFA over a finite alphabet satisfies condition (C_circular) is decidable. Together with the
decidable test `M.start ∉ M.accept`, this decides membership in the class of circular codes. -/
instance instDecidableIsCircularCodeAccepts [Fintype α] [Fintype σ] [DecidableEq σ] :
    Decidable (IsCircularCode M.accepts) :=
  decidable_of_iff _ (isCircularCode_accepts_iff M).symm

omit [DecidablePred (· ∈ M.accept)] in
/-- For a finite DFA language, being a uniformly synchronous code (noiseless channel, η = *) is
equivalent to the decidable conditions `M.start ∉ M.accept` and (C_circular)
([JurgensenKonstantinidis1997, Corollary 6.1]). -/
theorem isUniformlySynchronousCode_accepts_iff_of_finite
    (hfin : (M.accepts : Set (List α)).Finite) :
    (IsUniquelyDecodable (M.accepts : Set (List α)) ∧
      ∃ n, IsUniformlySynchronous M.accepts n) ↔
      M.start ∉ M.accept ∧ IsCircularCode M.accepts :=
  ⟨fun ⟨hK, h⟩ => ⟨hK.epsilon_notMem,
      (isCircularCode_iff_exists_isUniformlySynchronous hfin hK).mpr h⟩,
    fun ⟨hnil, h⟩ => ⟨h.isUniquelyDecodable hnil, h.exists_isUniformlySynchronous hfin hnil⟩⟩

/-- **Jürgensen–Konstantinidis, Table 9.1, row `L_unif-synch`, for finite languages.** Whether
the finite language of a DFA over a finite alphabet is a uniformly synchronous code is
decidable. -/
def decidableUniformlySynchronousCodeAcceptsOfFinite [Fintype α] [Fintype σ] [DecidableEq σ]
    (hfin : (M.accepts : Set (List α)).Finite) :
    Decidable (IsUniquelyDecodable (M.accepts : Set (List α)) ∧
      ∃ n, IsUniformlySynchronous M.accepts n) :=
  decidable_of_iff _ (isUniformlySynchronousCode_accepts_iff_of_finite M hfin).symm

end Cslib.Language
