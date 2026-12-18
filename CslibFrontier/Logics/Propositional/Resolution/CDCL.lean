/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.CDCL.System
public import CslibFrontier.Logics.Propositional.Resolution.Proof
public import Cslib.Foundations.Relation.RelatesInSteps
import CslibFrontier.Logics.Propositional.CNF.Vars

/-!
# CDCL with eager propagation and asserting clause learning

Conflict-driven clause learning as run by solvers, on the trails and states of
`Cslib.Algorithms.Lean.CDCL.State`, and its simulation by resolution. The converse simulation is in
`CslibFrontier.Logics.Propositional.Resolution.CDCLSimulation`.

The steps (`Cslib.Algorithms.Lean.CDCL.EagerStep`) are:

* **unit propagation**, while no clause is false;
* **decide**, only if no clause is false and no unit propagation applies;
* **restart** whenever the current trail falsifies no clause. This permits a restart even
  when unit propagation would expose a contradiction. Algorithm 1 of [PipatsrisawatDarwiche2011]
  (preprint, pp. 6–7, lines 4–14) checks for such a contradiction before considering a restart.
* **fail**, if a clause is false and there is no decision;
* **learn and backjump**, at a conflict, for a clause allowed by the learning scheme that is an
  *asserting clause* (`Cslib.Algorithms.Lean.CDCL.IsAssertingClause`): it follows from the
  database, it is false, and exactly one of its literals is falsified at the newest decision level.
  The trail is cut back to the lowest level at which that literal is implied by the clause, and the
  literal is added.

A learning scheme is a predicate `P M F C` saying which clauses may be learned at a trail `M` with
database `F`. Two properties of schemes are used:

* `Cslib.Algorithms.Lean.CDCL.IsLearningScheme`: `P` allows an asserting clause at every conflict
  above level `0`;
* `Cslib.Algorithms.Lean.CDCL.IsAnalysisScheme`: at such conflicts, `P` allows only clauses obtained
  from a false clause of the database by resolving with reasons of trail literals
  (`Cslib.Algorithms.Lean.CDCL.IsConflictClause`).

First-UIP analysis (`Cslib.Algorithms.Lean.CDCL.firstUIP`) has both
(`Cslib.Algorithms.Lean.CDCL.isLearningScheme_firstUIP`,
`Cslib.Algorithms.Lean.CDCL.isAnalysisScheme_firstUIP`).

Every step other than a restart is made of steps of DPLL with learning
(`Cslib.Algorithms.Lean.CDCL.EagerStep.restart_or_reflTransGen_step`), so a run ending in `fail`
shows unsatisfiability (`Cslib.Algorithms.Lean.CDCL.not_satisfiable_of_reflTransGen_eagerStep`).
For a scheme that only learns clauses obtained by conflict analysis, a run ending in `fail` after
`k` steps gives a resolution refutation with at most `|φ| + n * k` lines, where `n` is the number of
variables of `φ` (`Cslib.Algorithms.Lean.CDCL.refutableInSize_of_relatesInSteps`).

## Main definitions

* `Cslib.Algorithms.Lean.CDCL.EagerStep`: the transition system.
* `Cslib.Algorithms.Lean.CDCL.IsAssertingClause`, `Cslib.Algorithms.Lean.CDCL.IsConflictClause`:
  asserting clauses and clauses obtained by conflict analysis.
* `Cslib.Algorithms.Lean.CDCL.IsLearningScheme`, `Cslib.Algorithms.Lean.CDCL.IsAnalysisScheme`:
  properties of learning schemes.
* `Cslib.Algorithms.Lean.CDCL.EagerTrail`: the trails the system builds.
* `Cslib.Algorithms.Lean.CDCL.firstUIP`: first-UIP conflict analysis.

## Main results

* `Cslib.Algorithms.Lean.CDCL.isLearningScheme_firstUIP`: first-UIP analysis gives an asserting
  clause at every conflict above level `0`.
* `Cslib.Algorithms.Lean.CDCL.not_satisfiable_of_reflTransGen_eagerStep`: soundness.
* `Cslib.Algorithms.Lean.CDCL.refutableInSize_of_relatesInSteps`: resolution polynomially
  simulates CDCL.

## References

* [K. Pipatsrisawat, A. Darwiche, *On the power of clause-learning SAT solvers as resolution
  engines*][PipatsrisawatDarwiche2011]
* [P. Beame, H. Kautz, A. Sabharwal, *Towards understanding and harnessing the potential of clause
  learning*][BeameKautzSabharwal2004]
* [R. Nieuwenhuis, A. Oliveras, C. Tinelli, *Solving SAT and SAT Modulo Theories: From an Abstract
  Davis–Putnam–Logemann–Loveland Procedure to DPLL(T)*][NieuwenhuisOliverasTinelli2006]
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.CDCL

open Cslib.Logic.PL Relation

/-! ### Reasons, conflicts and propagation -/

/-- `r` is a reason for `l` over `M`: it contains `l`, and every other literal of it is false. -/
def Trail.IsReason (M : Trail) (r : Clause ℕ) (l : Literal ℕ) : Prop :=
  l ∈ r ∧ ∀ x ∈ r, x ≠ l → x.negate ∈ Trail.lits M

instance (M : Trail) (r : Clause ℕ) (l : Literal ℕ) : Decidable (M.IsReason r l) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- No clause of `F` is false. -/
def NoConflict (F : CNF ℕ) (M : Trail) : Prop := ∀ c ∈ F, ¬ M.Falsifies c

/-- No unit propagation applies: a literal with a reason in `F` is already assigned. -/
def Propagated (F : CNF ℕ) (M : Trail) : Prop :=
  ∀ r ∈ F, ∀ l, M.IsReason r l → l.1 ∈ Trail.vars M

/-- The trail below the newest decision. -/
def Trail.beforeDecision : Trail → Trail
  | [] => []
  | e :: M => bif e.decision then M else Trail.beforeDecision M

theorem Trail.beforeDecision_append {N M : Trail} {d : Literal ℕ}
    (hN : ∀ e ∈ N, e.decision = false) :
    Trail.beforeDecision (N ++ ⟨d, true⟩ :: M) = M := by
  induction N with
  | nil => rfl
  | cons e N ih =>
    have he := hN e List.mem_cons_self
    simpa [Trail.beforeDecision, he] using ih fun e' h => hN e' (List.mem_cons_of_mem _ h)

private theorem Literal.negate_ne (l : Literal ℕ) : l.negate ≠ l := by
  obtain ⟨v, b⟩ := l
  cases b <;> simp [Std.Sat.Literal.negate]

/-- A trail assigning the variable of `l` contains `l` or its negation. -/
theorem Trail.mem_lits_or_negate_mem {M : Trail} {l : Literal ℕ} (h : l.1 ∈ Trail.vars M) :
    l ∈ Trail.lits M ∨ l.negate ∈ Trail.lits M := by
  obtain ⟨e, he, hev⟩ := List.mem_map.1 h
  have hmem : e.lit ∈ Trail.lits M := List.mem_map_of_mem he
  have hcases : e.lit = l ∨ e.lit = l.negate := by
    obtain ⟨⟨v, b⟩, d⟩ := e
    obtain ⟨w, c⟩ := l
    obtain rfl : v = w := hev
    cases b <;> cases c <;> simp [Std.Sat.Literal.negate]
  rcases hcases with h | h
  exacts [.inl (h ▸ hmem), .inr (h ▸ hmem)]

/-! ### The trails of the system -/

/-- The trails the system builds over the database `F`: each implied literal has a reason in `F`,
and each decision was made on a variable of `F` when no clause was false and no unit propagation
applied. -/
inductive EagerTrail (F : CNF ℕ) : Trail → Prop
  /-- The empty trail. -/
  | nil : EagerTrail F []
  /-- A literal implied by a clause of `F`. -/
  | implied {M : Trail} {r : Clause ℕ} {l : Literal ℕ} (h : EagerTrail F M) (hr : r ∈ F)
      (hreason : M.IsReason r l) (hundef : l.1 ∉ Trail.vars M) : EagerTrail F (⟨l, false⟩ :: M)
  /-- A decision. -/
  | decision {M : Trail} {l : Literal ℕ} (h : EagerTrail F M) (hconf : NoConflict F M)
      (hprop : Propagated F M) (hundef : l.1 ∉ Trail.vars M) (hv : l.1 ∈ F.vars) :
      EagerTrail F (⟨l, true⟩ :: M)

namespace EagerTrail

variable {F : CNF ℕ} {M N : Trail}

theorem of_append (h : EagerTrail F (N ++ M)) : EagerTrail F M := by
  induction N with
  | nil => simpa using h
  | cons e N ih => cases h <;> exact ih ‹_›

theorem nodup (h : EagerTrail F M) : (Trail.vars M).Nodup := by
  induction h with
  | nil => simp [Trail.vars]
  | implied _ _ _ hundef ih => exact List.nodup_cons.2 ⟨hundef, ih⟩
  | decision _ _ _ hundef _ ih => exact List.nodup_cons.2 ⟨hundef, ih⟩

theorem mem_vars (h : EagerTrail F M) {x : ℕ} (hx : x ∈ Trail.vars M) : x ∈ F.vars := by
  induction h with
  | nil => simp [Trail.vars] at hx
  | implied _ hr hreason _ ih =>
    rcases List.mem_cons.1 hx with rfl | hx
    · exact CNF.mem_vars.2 ⟨_, hr, _, hreason.1⟩
    · exact ih hx
  | decision _ _ _ _ hv ih =>
    rcases List.mem_cons.1 hx with rfl | hx
    · exact hv
    · exact ih hx

/-- The trail assigns at most the variables of `V`. -/
theorem length_le (h : EagerTrail F M) {V : Finset ℕ} (hV : ∀ x ∈ F.vars, x ∈ V) :
    M.length ≤ V.card := by
  have hsub : (Trail.vars M).toFinset ⊆ V := fun x hx =>
    hV x (h.mem_vars (List.mem_toFinset.1 hx))
  have hcard := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup h.nodup, Trail.vars, List.length_map] at hcard
  exact hcard

/-- At a decision no clause was false and no unit propagation applied. -/
private theorem of_decision {d : Literal ℕ} (h : EagerTrail F (N ++ ⟨d, true⟩ :: M)) :
    NoConflict F M ∧ Propagated F M := by
  cases h.of_append with
  | decision _ hconf hprop _ _ => exact ⟨hconf, hprop⟩

/-- Adding a clause that was neither false nor unit at any decision. -/
private theorem cons_clause {C : Clause ℕ} (h : EagerTrail F M)
    (hC : ∀ (N : Trail) d (M' : Trail), M = N ++ ⟨d, true⟩ :: M' →
      ¬ M'.Falsifies C ∧ ∀ l, M'.IsReason C l → l.1 ∈ Trail.vars M') :
    EagerTrail (C :: F) M := by
  induction h with
  | nil => exact .nil
  | implied _ hr hreason hundef ih =>
    exact .implied (ih fun N d M' h => hC (_ :: N) d M' (by rw [h]; rfl))
      (List.mem_cons_of_mem _ hr) hreason hundef
  | decision _ hconf hprop hundef hv ih =>
    have hC' := hC [] _ _ rfl
    refine .decision (ih fun N d M' h => hC (_ :: N) d M' (by rw [h]; rfl)) ?_ ?_ hundef ?_
    · exact fun c hc => by
        rcases List.mem_cons.1 hc with rfl | hc
        exacts [hC'.1, hconf c hc]
    · exact fun c hc => by
        rcases List.mem_cons.1 hc with rfl | hc
        exacts [hC'.2, hprop c hc]
    · exact CNF.mem_vars_cons.2 (.inr hv)

end EagerTrail

/-! ### Conflict analysis -/

/-- `C` is obtained from `c` by walking the trail from its newest literal and, at some implied
literals whose negation occurs in the clause, resolving with a reason in `F`. -/
inductive TrailResolution (F : CNF ℕ) : Trail → Clause ℕ → Clause ℕ → Prop
  /-- No further step. -/
  | refl (M : Trail) (c : Clause ℕ) : TrailResolution F M c c
  /-- Passing over a literal. -/
  | skip {M : Trail} {c C : Clause ℕ} (e : Entry) (h : TrailResolution F M c C) :
      TrailResolution F (e :: M) c C
  /-- Resolving with a reason of an implied literal. -/
  | resolve {M : Trail} {c r C : Clause ℕ} {l : Literal ℕ} (hr : r ∈ F) (hreason : M.IsReason r l)
      (hc : l.negate ∈ c) (h : TrailResolution F M (CNF.resolveOn l r c) C) :
      TrailResolution F (⟨l, false⟩ :: M) c C

/-- The resolvent of a false clause with a reason is false below the resolved literal. -/
private theorem falsifies_resolveOn {M T : Trail} {c r : Clause ℕ} {l : Literal ℕ}
    (hreason : M.IsReason r l) (hMT : Trail.lits M ⊆ Trail.lits T)
    (hc : ∀ x ∈ c, x ≠ l.negate → x.negate ∈ Trail.lits T) : T.Falsifies (CNF.resolveOn l r c) := by
  intro x hx
  rcases CNF.mem_resolveOn.1 hx with ⟨hx, hne⟩ | ⟨hx, hne⟩
  · exact hMT (hreason.2 x hx hne)
  · exact hc x hx hne

/-- Conflict analysis keeps the clause false. -/
theorem TrailResolution.falsifies {F : CNF ℕ} {M : Trail} {c C : Clause ℕ}
    (h : TrailResolution F M c C) {T : Trail} (hMT : Trail.lits M ⊆ Trail.lits T)
    (hc : T.Falsifies c) : T.Falsifies C := by
  induction h with
  | refl => exact hc
  | skip e _ ih => exact ih (fun x hx => hMT (List.mem_cons_of_mem _ hx)) hc
  | @resolve M _ _ _ _ _ hreason _ _ ih =>
    have hsub : Trail.lits M ⊆ Trail.lits T := fun x hx => hMT (List.mem_cons_of_mem _ hx)
    exact ih hsub (falsifies_resolveOn hreason hsub fun x hx _ => hc x hx)

/-- Conflict analysis is a resolution derivation with at most one new line per trail literal. -/
theorem TrailResolution.exists_isProof {F φ : CNF ℕ} {M : Trail} {c C : Clause ℕ}
    (h : TrailResolution F M c C) {ls : List (Clause ℕ)} (hls : φ.IsProof ls)
    (hF : ∀ r ∈ F, r ∈ ls) (hc : c ∈ ls) :
    ∃ ls', φ.IsProof ls' ∧ C ∈ ls' ∧ ls ⊆ ls' ∧ ls'.length ≤ ls.length + M.length := by
  induction h generalizing ls with
  | refl => exact ⟨ls, hls, hc, List.Subset.refl _, Nat.le_add_right _ _⟩
  | skip e _ ih =>
    obtain ⟨ls', h', hC, hsub, hlen⟩ := ih hls hF hc
    exact ⟨ls', h', hC, hsub, hlen.trans (by simp)⟩
  | @resolve M c r C l hr hreason hneg _ ih =>
    have hline : φ.IsProof (CNF.resolveOn l r c :: ls) :=
      hls.resolveOn (hF r hr) hc hreason.1 hneg
    obtain ⟨ls', h', hC, hsub, hlen⟩ := ih hline (fun r hr => List.mem_cons_of_mem _ (hF r hr))
      List.mem_cons_self
    refine ⟨ls', h', hC, fun x hx => hsub (List.mem_cons_of_mem _ hx), ?_⟩
    simp only [List.length_cons] at hlen ⊢
    omega

/-- Without decisions, conflict analysis reaches the empty clause. -/
private theorem EagerTrail.trailResolution_nil {F : CNF ℕ} {M : Trail} (h : EagerTrail F M)
    (hdec : ∀ e ∈ M, e.decision = false) {c : Clause ℕ} (hc : M.Falsifies c) :
    TrailResolution F M c [] := by
  induction h generalizing c with
  | nil =>
    have : c = [] := List.eq_nil_iff_forall_not_mem.2 fun x hx => by
      simpa [Trail.lits] using hc x hx
    exact this ▸ .refl _ _
  | @implied M r l _ hr hreason _ ih =>
    have hdec' := fun e he => hdec e (List.mem_cons_of_mem _ he)
    have htail : ∀ x ∈ c, x ≠ l.negate → x.negate ∈ Trail.lits M := fun x hx hne => by
      rcases List.mem_cons.1 (hc x hx) with heq | hmem
      · have := congrArg Std.Sat.Literal.negate heq
        exact absurd (by simpa using this) hne
      · exact hmem
    by_cases hneg : l.negate ∈ c
    · exact .resolve hr hreason hneg
        (ih hdec' (falsifies_resolveOn hreason (List.Subset.refl _) htail))
    · exact .skip _ (ih hdec' fun x hx => htail x hx fun h => hneg (h ▸ hx))
  | decision => exact absurd (hdec _ List.mem_cons_self) (by simp)

/-- **Asserting clauses**: `C` follows from the database `F`, is false, and exactly one of its
literals is falsified at the newest decision level. -/
structure IsAssertingClause (F : CNF ℕ) (M : Trail) (C : Clause ℕ) : Prop where
  /-- `C` follows from the database. -/
  entailed : ∀ σ, F.eval σ = true → C.eval σ = true
  /-- `C` is false. -/
  falsifies : M.Falsifies C
  /-- There is a decision, and exactly one literal of `C` is not already false below the newest
  one. -/
  asserting : (∃ e ∈ M, e.decision = true) ∧
    ∃ u ∈ C, u.negate ∉ Trail.lits M.beforeDecision ∧
      ∀ x ∈ C, x ≠ u → x.negate ∈ Trail.lits M.beforeDecision

/-- `C` is obtained from a false clause of `F` by conflict analysis. -/
def IsConflictClause (F : CNF ℕ) (M : Trail) (C : Clause ℕ) : Prop :=
  ∃ c ∈ F, M.Falsifies c ∧ TrailResolution F M c C

theorem IsConflictClause.falsifies {F : CNF ℕ} {M : Trail} {C : Clause ℕ}
    (h : IsConflictClause F M C) : M.Falsifies C := by
  obtain ⟨c, _, hfalse, hres⟩ := h
  exact hres.falsifies (List.Subset.refl _) hfalse

theorem IsConflictClause.entailed {F : CNF ℕ} {M : Trail} {C : Clause ℕ}
    (h : IsConflictClause F M C) {σ : ℕ → Bool} (hσ : F.eval σ = true) : C.eval σ = true := by
  obtain ⟨c, hc, _, hres⟩ := h
  obtain ⟨ls, hls, hC, _⟩ := hres.exists_isProof (φ := F) (ls := F)
    (CNF.IsProof.of_forall_mem fun _ h => h) (fun _ h => h) hc
  exact (hls.derives hC).eval_eq_true hσ

/-- `P` allows an asserting clause at every conflict above level `0` of every trail the system
builds. -/
def IsLearningScheme (P : Trail → CNF ℕ → Clause ℕ → Prop) : Prop :=
  ∀ F M, EagerTrail F M → (∃ e ∈ M, e.decision = true) → ¬ NoConflict F M →
    ∃ C, P M F C ∧ IsAssertingClause F M C

/-- At the conflicts of the trails the system builds, `P` allows only clauses obtained by conflict
analysis. -/
def IsAnalysisScheme (P : Trail → CNF ℕ → Clause ℕ → Prop) : Prop :=
  ∀ F M C, EagerTrail F M → (∃ e ∈ M, e.decision = true) → ¬ NoConflict F M → P M F C →
    IsConflictClause F M C

/-! ### First-UIP analysis -/

/-- First-UIP analysis of the clause `c` along the newest level, where `K` is the trail below the
newest decision: walking the trail, resolve with a reason of each literal whose negation occurs,
until the next such literal is the only one of the newest level. -/
def analyzeUIP (F : CNF ℕ) (K : Trail) : Trail → Clause ℕ → Clause ℕ
  | [], c => c
  | ⟨_, true⟩ :: _, c => c
  | ⟨l, false⟩ :: M, c =>
    if l.negate ∈ c then
      if ∀ x ∈ c, x ≠ l.negate → x.negate ∈ Trail.lits K then c
      else analyzeUIP F K M
        (CNF.resolveOn l ((F.find? fun r => decide (Trail.IsReason M r l)).getD []) c)
    else analyzeUIP F K M c

/-- The **first-UIP** learning scheme: analysis of the first false clause of the database. -/
def firstUIP (M : Trail) (F : CNF ℕ) : Clause ℕ :=
  analyzeUIP F M.beforeDecision M ((F.find? fun c => decide (M.Falsifies c)).getD [])

/-- The reason chosen by `analyzeUIP` is a reason. -/
private theorem find_reason {F : CNF ℕ} {M : Trail} {l : Literal ℕ}
    (h : EagerTrail F (⟨l, false⟩ :: M)) :
    (F.find? fun r => decide (M.IsReason r l)).getD [] ∈ F ∧
      M.IsReason ((F.find? fun r => decide (M.IsReason r l)).getD []) l := by
  cases h with
  | implied _ hr hreason _ =>
    cases hf : F.find? fun r => decide (M.IsReason r l) with
    | none => exact absurd hreason (by simpa using List.find?_eq_none.1 hf _ hr)
    | some r' => exact ⟨List.mem_of_find?_eq_some hf, by simpa using List.find?_some hf⟩

private theorem analyzeUIP_spec {F : CNF ℕ} {K : Trail} {d : Literal ℕ} {N : Trail}
    (hN : ∀ e ∈ N, e.decision = false) (h : EagerTrail F (N ++ ⟨d, true⟩ :: K)) {c : Clause ℕ}
    (hc : (N ++ ⟨d, true⟩ :: K : Trail).Falsifies c) (hnew : ∃ x ∈ c, x.negate ∉ Trail.lits K) :
    TrailResolution F (N ++ ⟨d, true⟩ :: K) c (analyzeUIP F K (N ++ ⟨d, true⟩ :: K) c) ∧
      ∃ u ∈ analyzeUIP F K (N ++ ⟨d, true⟩ :: K) c, u.negate ∉ Trail.lits K ∧
        ∀ x ∈ analyzeUIP F K (N ++ ⟨d, true⟩ :: K) c, x ≠ u → x.negate ∈ Trail.lits K := by
  induction N generalizing c with
  | nil =>
    obtain ⟨u, hu, hunew⟩ := hnew
    refine ⟨.refl _ _, u, hu, hunew, fun x hx hne => ?_⟩
    have hud : u.negate = d := (List.mem_cons.1 (hc u hu)).resolve_right hunew
    rcases List.mem_cons.1 (hc x hx) with hxd | hxK
    · exact absurd (by simpa using congrArg Std.Sat.Literal.negate (hxd.trans hud.symm)) hne
    · exact hxK
  | cons e N ih =>
    obtain ⟨l, b⟩ := e
    obtain rfl : b = false := hN _ List.mem_cons_self
    have hN' := fun e he => hN e (List.mem_cons_of_mem _ he)
    rw [List.cons_append] at h hc ⊢
    have h' : EagerTrail F (N ++ ⟨d, true⟩ :: K) := h.of_append (N := [_])
    have htail : ∀ x ∈ c, x ≠ l.negate → x.negate ∈ Trail.lits (N ++ ⟨d, true⟩ :: K) :=
      fun x hx hne => by
        rcases List.mem_cons.1 (hc x hx) with heq | hmem
        · exact absurd (by simpa using congrArg Std.Sat.Literal.negate heq) hne
        · exact hmem
    simp only [analyzeUIP]
    split_ifs with hneg hlast
    · have hundef : l.1 ∉ Trail.vars (N ++ ⟨d, true⟩ :: K) :=
        (List.nodup_cons.1 h.nodup).1
      have hlK : l ∉ Trail.lits K := fun hl => hundef
        ((((List.suffix_cons _ _).trans (List.suffix_append _ _)).map _).subset
          (Trail.mem_vars_of_mem_lits hl))
      exact ⟨.refl _ _, l.negate, hneg, by simpa using hlK, hlast⟩
    · obtain ⟨hr, hreason⟩ := find_reason h
      push Not at hlast
      obtain ⟨x, hx, hne, hxK⟩ := hlast
      obtain ⟨hres, hu⟩ := ih hN' h' (falsifies_resolveOn hreason (List.Subset.refl _) htail)
        ⟨x, CNF.mem_resolveOn.2 (.inr ⟨hx, hne⟩), hxK⟩
      exact ⟨.resolve hr hreason hneg hres, hu⟩
    · obtain ⟨hres, hu⟩ := ih hN' h' (fun x hx => htail x hx fun heq => hneg (heq ▸ hx)) hnew
      exact ⟨.skip _ hres, hu⟩

private theorem firstUIP_spec {F : CNF ℕ} {M : Trail} (h : EagerTrail F M)
    (hdec : ∃ e ∈ M, e.decision = true) (hconf : ¬ NoConflict F M) :
    IsConflictClause F M (firstUIP M F) ∧
      ∃ u ∈ firstUIP M F, u.negate ∉ Trail.lits M.beforeDecision ∧
        ∀ x ∈ firstUIP M F, x ≠ u → x.negate ∈ Trail.lits M.beforeDecision := by
  obtain ⟨c, hf⟩ : ∃ c, (F.find? fun c => decide (M.Falsifies c)) = some c := by
    refine Option.isSome_iff_exists.1 (List.find?_isSome.2 ?_)
    simpa [NoConflict] using hconf
  have hcF := List.mem_of_find?_eq_some hf
  have hfalse : M.Falsifies c := by simpa using List.find?_some hf
  obtain ⟨N, d, K, rfl, hN⟩ := Trail.exists_split hdec
  have hK : Trail.beforeDecision (N ++ ⟨d, true⟩ :: K) = K := Trail.beforeDecision_append hN
  have hnew : ∃ x ∈ c, x.negate ∉ Trail.lits K := by
    by_contra hcon
    exact h.of_decision.1 c hcF fun x hx => by_contra fun hx' => hcon ⟨x, hx, hx'⟩
  obtain ⟨hres, hu⟩ := analyzeUIP_spec hN h hfalse hnew
  have heq : firstUIP (N ++ ⟨d, true⟩ :: K) F = analyzeUIP F K (N ++ ⟨d, true⟩ :: K) c := by
    rw [firstUIP, hK, hf]
    rfl
  rw [heq]
  exact ⟨⟨c, hcF, hfalse, hres⟩, hK.symm ▸ hu⟩

/-- First-UIP analysis learns only clauses obtained by conflict analysis. -/
theorem isAnalysisScheme_firstUIP : IsAnalysisScheme fun M F C => C = firstUIP M F :=
  fun _ _ _ h hdec hconf hC => hC ▸ (firstUIP_spec h hdec hconf).1

/-- **First-UIP analysis** gives an asserting clause at every conflict above level `0`. -/
theorem isAssertingClause_firstUIP {F : CNF ℕ} {M : Trail} (h : EagerTrail F M)
    (hdec : ∃ e ∈ M, e.decision = true) (hconf : ¬ NoConflict F M) :
    IsAssertingClause F M (firstUIP M F) :=
  have hspec := firstUIP_spec h hdec hconf
  ⟨fun _ hσ => hspec.1.entailed hσ, hspec.1.falsifies, hdec, hspec.2⟩

/-- First-UIP analysis is a learning scheme. -/
theorem isLearningScheme_firstUIP : IsLearningScheme fun M F C => C = firstUIP M F :=
  fun _ _ h hdec hconf => ⟨_, rfl, isAssertingClause_firstUIP h hdec hconf⟩

/-! ### The transition system -/

/-- **CDCL with eager unit propagation and asserting clause learning**, learning only clauses
allowed by `P`. Nothing but analysis is possible while a clause is false, and no decision is made
while a unit propagation applies. -/
inductive EagerStep (P : Trail → CNF ℕ → Clause ℕ → Prop) : State → State → Prop
  /-- Unit propagation. -/
  | unitPropagate {M : Trail} {F : CNF ℕ} {r : Clause ℕ} {l : Literal ℕ} (hconf : NoConflict F M)
      (hr : r ∈ F) (hreason : M.IsReason r l) (hundef : l.1 ∉ Trail.vars M) :
      EagerStep P (.run M F) (.run (⟨l, false⟩ :: M) F)
  /-- A decision, when no clause is false and no unit propagation applies. -/
  | decide {M : Trail} {F : CNF ℕ} {l : Literal ℕ} (hconf : NoConflict F M) (hprop : Propagated F M)
      (hundef : l.1 ∉ Trail.vars M) (hv : l.1 ∈ F.vars) :
      EagerStep P (.run M F) (.run (⟨l, true⟩ :: M) F)
  /-- A restart, when no clause is false. -/
  | restart {M : Trail} {F : CNF ℕ} (hconf : NoConflict F M) : EagerStep P (.run M F) (.run [] F)
  /-- Failure: a false clause and no decision. -/
  | fail {M : Trail} {F : CNF ℕ} {c : Clause ℕ} (hc : c ∈ F) (hfalse : M.Falsifies c)
      (hlevel : ∀ e ∈ M, e.decision = false) : EagerStep P (.run M F) .fail
  /-- At a conflict, learning an asserting clause `C` and backjumping to the lowest level at which
  it implies its literal `u`. -/
  | learn {N M₀ : Trail} {F : CNF ℕ} {d u : Literal ℕ} {C : Clause ℕ}
      (hconf : ¬ NoConflict F (N ++ ⟨d, true⟩ :: M₀))
      (hP : P (N ++ ⟨d, true⟩ :: M₀) F C) (hC : IsAssertingClause F (N ++ ⟨d, true⟩ :: M₀) C)
      (hu : u ∈ C) (hunit : ∀ x ∈ C, x ≠ u → x.negate ∈ Trail.lits M₀)
      (hundef : u.1 ∉ Trail.vars M₀)
      (hlow : ∀ (N' : Trail) d' (M' : Trail), M₀ = N' ++ ⟨d', true⟩ :: M' →
        ∃ x ∈ C, x ≠ u ∧ x.negate ∉ Trail.lits M') :
      EagerStep P (.run (N ++ ⟨d, true⟩ :: M₀) F) (.run (⟨u, false⟩ :: M₀) (C :: F))

variable {P : Trail → CNF ℕ → Clause ℕ → Prop}

/-- Steps keep the invariant of the trail. -/
theorem EagerStep.eagerTrail {M M' : Trail} {F F' : CNF ℕ}
    (hstep : EagerStep P (.run M F) (.run M' F')) (h : EagerTrail F M) : EagerTrail F' M' := by
  cases hstep with
  | unitPropagate _ hr hreason hundef => exact .implied h hr hreason hundef
  | decide hconf hprop hundef hv => exact .decision h hconf hprop hundef hv
  | restart => exact .nil
  | @learn N M₀ _ d u C _ _ _ hu hunit hundef hlow =>
    have h₀ : EagerTrail F M₀ := (h.of_append (N := N)).of_append (N := [_])
    refine .implied (h₀.cons_clause fun N' d' M' heq => ?_) List.mem_cons_self ⟨hu, hunit⟩ hundef
    obtain ⟨x, hx, hne, hxM⟩ := hlow N' d' M' heq
    refine ⟨fun hfalse => hxM (hfalse x hx), fun l hl => ?_⟩
    obtain rfl : x = l := by_contra fun hxl => hxM (hl.2 x hx hxl)
    refine absurd (Trail.mem_vars_of_mem_lits (hl.2 u hu hne.symm)) fun hmem => hundef ?_
    exact heq ▸ (((List.suffix_cons _ _).trans (List.suffix_append _ _)).map _).subset hmem

/-- Backjumping never leaves a clause false. -/
private theorem noConflict_backjump {N M₀ : Trail} {F : CNF ℕ} {d u : Literal ℕ} {C : Clause ℕ}
    (h : EagerTrail F (N ++ ⟨d, true⟩ :: M₀)) (hu : u ∈ C) (hundef : u.1 ∉ Trail.vars M₀) :
    NoConflict (C :: F) (⟨u, false⟩ :: M₀) := by
  have hnu : u.negate ∉ Trail.lits (⟨u, false⟩ :: M₀) := fun hmem => by
    rcases List.mem_cons.1 hmem with heq | hmem
    · exact Literal.negate_ne u heq
    · exact hundef (by
        simpa [Std.Sat.Literal.negate] using Trail.mem_vars_of_mem_lits hmem)
  intro c hc hfalse
  rcases List.mem_cons.1 hc with rfl | hc
  · exact hnu (hfalse u hu)
  obtain ⟨hconf, hprop⟩ := h.of_decision
  have htail : ∀ x ∈ c, x ≠ u.negate → x.negate ∈ Trail.lits M₀ := fun x hx hne => by
    rcases List.mem_cons.1 (hfalse x hx) with heq | hmem
    · exact absurd (by simpa using congrArg Std.Sat.Literal.negate heq) hne
    · exact hmem
  by_cases hneg : u.negate ∈ c
  · exact hundef (by simpa [Std.Sat.Literal.negate] using hprop c hc u.negate ⟨hneg, htail⟩)
  · exact hconf c hc fun x hx => htail x hx fun heq => hneg (heq ▸ hx)

/-- At a conflict, every asserting clause that `P` allows can be learned. -/
theorem exists_eagerStep_learn {F : CNF ℕ} {M : Trail} {C : Clause ℕ} (h : EagerTrail F M)
    (hconf : ¬ NoConflict F M) (hP : P M F C) (hC : IsAssertingClause F M C) :
    ∃ u ∈ C, u.negate ∉ Trail.lits M.beforeDecision ∧
      (∀ x ∈ C, x ≠ u → x.negate ∈ Trail.lits M.beforeDecision) ∧
      ∃ M₀, EagerStep P (.run M F) (.run (⟨u, false⟩ :: M₀) (C :: F)) ∧
        NoConflict (C :: F) (⟨u, false⟩ :: M₀) := by
  obtain ⟨hdec, u, hu, hunew, hrest⟩ := hC.asserting
  refine ⟨u, hu, hunew, hrest, ?_⟩
  obtain ⟨N₁, d₁, K, rfl, hN₁⟩ := Trail.exists_split hdec
  rw [Trail.beforeDecision_append hN₁] at hunew hrest
  have huK : u.1 ∉ Trail.vars K := fun hmem => by
    have hnodup := h.nodup
    rw [vars_append] at hnodup
    have hnegM := hC.falsifies u hu
    rw [lits_append] at hnegM
    rcases List.mem_append.1 hnegM with hneg | hneg
    · exact List.disjoint_of_nodup_append hnodup (by
        simpa [Std.Sat.Literal.negate] using Trail.mem_vars_of_mem_lits hneg)
        (List.mem_cons_of_mem _ hmem)
    rcases List.mem_cons.1 hneg with heq | hneg
    · have : d₁.1 = u.1 := (congrArg Prod.fst heq).symm
      exact (List.nodup_cons.1 hnodup.of_append_right).1 (show d₁.1 ∈ Trail.vars K from this ▸ hmem)
    · exact hunew hneg
  suffices ∀ n (K' N : Trail) (d : Literal ℕ), K'.length = n →
      N₁ ++ ⟨d₁, true⟩ :: K = N ++ ⟨d, true⟩ :: K' → Trail.vars K' ⊆ Trail.vars K →
      (∀ x ∈ C, x ≠ u → x.negate ∈ Trail.lits K') →
      ∃ M₀, EagerStep P (.run (N₁ ++ ⟨d₁, true⟩ :: K) F) (.run (⟨u, false⟩ :: M₀) (C :: F)) ∧
        NoConflict (C :: F) (⟨u, false⟩ :: M₀) from
    this _ K N₁ d₁ rfl rfl (List.Subset.refl _) hrest
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro K' N d hlen heq hsub hunit
    by_cases hlower : ∃ N' d' M', K' = N' ++ ⟨d', true⟩ :: M' ∧
        ∀ x ∈ C, x ≠ u → x.negate ∈ Trail.lits M'
    · obtain ⟨N', d', M', rfl, hunit'⟩ := hlower
      refine ih M'.length (by simp [← hlen]; omega) M' (N ++ ⟨d, true⟩ :: N') d' rfl
        (by simp [heq]) (fun x hx => hsub
          ((((List.suffix_cons _ _).trans (List.suffix_append _ _)).map _).subset hx)) hunit'
    have hundef : u.1 ∉ Trail.vars K' := fun hmem => huK (hsub hmem)
    have hlow : ∀ N' d' M', K' = N' ++ ⟨d', true⟩ :: M' →
        ∃ x ∈ C, x ≠ u ∧ x.negate ∉ Trail.lits M' := fun N' d' M' hsplit => by
      by_contra hcon
      exact hlower ⟨N', d', M', hsplit, fun x hx hne => by_contra fun hx' =>
        hcon ⟨x, hx, hne, hx'⟩⟩
    rw [heq] at hconf hP hC h ⊢
    exact ⟨K', .learn hconf hP hC hu hunit hundef hlow, noConflict_backjump h hu hundef⟩

/-! ### Relation to DPLL with learning -/

/-- Every step other than a restart is made of steps of DPLL with learning. -/
theorem EagerStep.restart_or_reflTransGen_step {S S' : State} (hstep : EagerStep P S S') :
    (∃ M F, S = .run M F ∧ S' = .run [] F) ∨ ReflTransGen Step S S' := by
  cases hstep with
  | unitPropagate _ hr hreason hundef =>
    exact .inr (.single (.inl (.unitPropagate hr hreason.1 hreason.2 hundef)))
  | decide _ _ hundef hv => exact .inr (.single (.inl (.decide hundef hv)))
  | restart => exact .inl ⟨_, _, rfl, rfl⟩
  | fail hc hfalse hlevel => exact .inr (.single (.inl (.fail hc hfalse hlevel)))
  | @learn N M₀ F d u C _ _ hC hu hunit hundef _ =>
    have hlearn : Step (.run (N ++ ⟨d, true⟩ :: M₀) F) (.run (N ++ ⟨d, true⟩ :: M₀) (C :: F)) :=
      .inr (.inl (.learn hC.entailed fun x hx => .inr (by
        simpa [Std.Sat.Literal.negate] using Trail.mem_vars_of_mem_lits (hC.falsifies x hx))))
    refine .inr (.head hlearn (.single (.inl (.backjump List.mem_cons_self hC.falsifies
      (fun σ hσ => ?_) hu hunit hundef (.inl ?_)))))
    · exact (CNF.eval_eq_true_iff σ _).1 hσ C List.mem_cons_self
    · exact CNF.mem_vars.2 ⟨C, List.mem_cons_self, u.2, hu⟩

/-! ### Soundness -/

/-- A formula on which some run reaches `fail` is unsatisfiable, whatever is learned. -/
theorem not_satisfiable_of_reflTransGen_eagerStep {φ : CNF ℕ}
    (h : ReflTransGen (EagerStep P) (.run [] φ) .fail) : ¬ φ.Satisfiable := by
  suffices ∀ S, ReflTransGen (EagerStep P) (.run [] φ) S → Inv φ φ.vars S from this _ h
  intro S hS
  induction hS with
  | refl => exact Inv.init fun c hc l hl => CNF.mem_vars.2 ⟨c, hc, l.2, hl⟩
  | tail _ hstep ih =>
    rcases hstep.restart_or_reflTransGen_step with ⟨M, F, rfl, rfl⟩ | hsteps
    · exact ⟨ih.models, ih.pmodels, by simp [Trail.vars], by simp [Trail.vars], ih.db_vars, .nil⟩
    clear hstep
    induction hsteps with
    | refl => exact ih
    | tail _ h ih' => exact h.inv ih'

/-! ### Resolution simulates CDCL -/

/-- What a run from `φ` has proved: in a running state, a proof containing the database; in `fail`,
a refutation. -/
private def Proved (φ : CNF ℕ) (s : ℕ) : State → Prop
  | .fail => φ.RefutableInSize s
  | .run M F => EagerTrail F M ∧ (∀ x ∈ F.vars, x ∈ φ.vars) ∧
      ∃ ls, φ.IsProof ls ∧ (∀ c ∈ F, c ∈ ls) ∧ ls.length ≤ s

private theorem Proved.step (hP : IsAnalysisScheme P) {φ : CNF ℕ} {s : ℕ} {S S' : State}
    (h : Proved φ s S)
    (hstep : EagerStep P S S') : Proved φ (s + φ.vars.toFinset.card) S' := by
  have hmono : ∀ M F, EagerTrail F M → (∀ x ∈ F.vars, x ∈ φ.vars) →
      (∃ ls, φ.IsProof ls ∧ (∀ c ∈ F, c ∈ ls) ∧ ls.length ≤ s) →
      Proved φ (s + φ.vars.toFinset.card) (.run M F) := fun M F ht hv ⟨ls, hls, hF, hlen⟩ =>
    ⟨ht, hv, ls, hls, hF, hlen.trans (Nat.le_add_right _ _)⟩
  cases S with
  | fail => cases hstep
  | run M F =>
    obtain ⟨ht, hv, ls, hls, hF, hlen⟩ := h
    have hM : M.length ≤ φ.vars.toFinset.card :=
      ht.length_le fun x hx => List.mem_toFinset.2 (hv x hx)
    cases hstep with
    | unitPropagate hconf hr hreason hundef =>
      exact hmono _ _ (.implied ht hr hreason hundef) hv ⟨ls, hls, hF, hlen⟩
    | decide hconf hprop hundef hvar =>
      exact hmono _ _ (.decision ht hconf hprop hundef hvar) hv ⟨ls, hls, hF, hlen⟩
    | restart => exact hmono _ _ .nil hv ⟨ls, hls, hF, hlen⟩
    | fail hc hfalse hlevel =>
      obtain ⟨ls', hls', hnil, _, hlen'⟩ :=
        (ht.trailResolution_nil hlevel hfalse).exists_isProof hls hF (hF _ hc)
      exact ⟨ls', hls', hnil, by omega⟩
    | @learn N M₀ _ d u C hconf hPC hC hu hunit hundef hlow =>
      have hstep' : EagerStep P (.run (N ++ ⟨d, true⟩ :: M₀) F)
          (.run (⟨u, false⟩ :: M₀) (C :: F)) :=
        .learn hconf hPC hC hu hunit hundef hlow
      obtain ⟨c, hc, _, hres⟩ := hP F _ C ht hC.asserting.1 hconf hPC
      obtain ⟨ls', hls', hCls, hsub, hlen'⟩ := hres.exists_isProof hls hF (hF _ hc)
      refine ⟨hstep'.eagerTrail ht, fun x hx => ?_, ls', hls', fun c hc => ?_, by omega⟩
      · rcases CNF.mem_vars_cons.1 hx with ⟨b, hb⟩ | hx
        · refine hv x (ht.mem_vars ?_)
          simpa [Std.Sat.Literal.negate] using
            Trail.mem_vars_of_mem_lits (hC.falsifies _ hb)
        · exact hv x hx
      · rcases List.mem_cons.1 hc with rfl | hc
        exacts [hCls, hsub (hF c hc)]

/-- **Resolution polynomially simulates CDCL** [BeameKautzSabharwal2004, Lemma 3]: if `P`
learns only clauses obtained by conflict analysis, a run of `k` steps from `φ` to `fail` gives a
resolution refutation with at most `|φ| + n * k` lines, where `n` is the number of variables of
`φ`. -/
theorem refutableInSize_of_relatesInSteps (hP : IsAnalysisScheme P) {φ : CNF ℕ} {k : ℕ}
    (h : RelatesInSteps (EagerStep P) (.run [] φ) .fail k) :
    φ.RefutableInSize (φ.length + φ.vars.toFinset.card * k) := by
  suffices ∀ S k, RelatesInSteps (EagerStep P) (.run [] φ) S k →
      Proved φ (φ.length + φ.vars.toFinset.card * k) S from this _ _ h
  intro S k hrun
  generalize hinit : (State.run [] φ : State) = S₀ at hrun
  induction hrun with
  | refl =>
    subst hinit
    exact ⟨.nil, fun _ h => h, φ, CNF.IsProof.of_forall_mem fun _ h => h, fun _ h => h, by simp⟩
  | tail _ _ _ _ hstep ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc]
    exact ih.step hP hstep

end Cslib.Algorithms.Lean.CDCL
