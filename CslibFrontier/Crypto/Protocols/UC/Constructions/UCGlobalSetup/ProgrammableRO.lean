/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.GlobalSetup.Authenticated
public import CslibFrontier.Crypto.Protocols.UC.Norm.Init
public import CslibFrontier.Languages.Probabilistic.RandomOracle
public import Mathlib.Data.List.Sigma
import CslibFrontier.Crypto.Protocols.UC.Machine.Combinators
import CslibFrontier.Languages.Probabilistic.QueryCount.Support

/-!
# Authenticated programming of a shared classical random oracle

This construction uses an overwritable cache with no public flag for programmed cells.
Anyone can read any session, even before it starts. A session's functionality can issue any
number of atomic batch writes. Each batch replaces the listed answers, including those
returned by earlier reads. The caller's proof must account for any observable change.

The deployment reserves the functionality position `⟨sid, none⟩` in both experiments and
uses `Position.party` as the ownership map in `GlobalPort.AuthEmulatesWithin`. An ordinary
party can share the session identifier without receiving programming authority. A program
request contains no session identifier. The resource obtains it from the authenticated
caller. There is no registration race.

As with other authenticated setups, the raw stamped interface is private to the wiring.
This is a classical, static-corruption construction. The call bound counts private
samples, with no time charge for processing a batch. The setup receives a complete
batch in one activation. Protocols that limit writes must enforce that limit themselves.

## Main definitions

* `Position` distinguishes party positions from the functionality of the same session.
* `resource` combines lazy sampling with authenticated batch writes.

## Main results

* `program_iff` and `program_access` characterize successful and denied writes.
* `read_eval` relates the answer and the next state to the library's random oracle.
* `read_program_eq_sample` gives the joint law for installing a fresh uniform answer.
* `read_installed` identifies the visible value when a batch repeats a key.
-/

public noncomputable section

namespace Cslib.Crypto.Protocols.UC.ProgrammableRO

open GlobalPort

variable {Sid X : Type} {V : X → Type} {n : ℕ}

/-- A session has one functionality position and a position for each party. -/
structure Position (Sid : Type) (n : ℕ) where
  /-- Public session identifier, also used to address reads. -/
  sid : Sid
  /-- The party owning this position, or `none` for the functionality. -/
  party : Option (Fin n)
  deriving DecidableEq

/-- A finite batch of typed address/value pairs. The first occurrence of a key wins. -/
abbrev Writes (V : X → Type) := List (Sigma V)

/-- Read an arbitrary session or use the caller's own programming permission. -/
inductive Request (Sid : Type) (V : X → Type) where
  | read (sid : Sid) (x : X)
  | program (w : Writes V)

/-- A read returns a value in the address's range. A write reports acceptance. -/
@[expose] def Reply (Sid : Type) (V : X → Type) : Request Sid V → Type
  | .read _ x => V x
  | .program _ => Bool

/-- One lazily populated cache per session. -/
structure State (Sid : Type) (V : X → Type) where
  /-- Current answers from sampling or programming. -/
  cells : Sid → RandomOracle.Cache V

/-- Initial state before any public reads or writes. -/
@[expose] def empty : State Sid V := ⟨fun _ _ => none⟩

/-- Every cell in the initial empty state is `none`. -/
@[simp, scoped grind =]
theorem empty_cells (sid : Sid) (x : X) : (empty : State Sid V).cells sid x = none := rfl

variable [DecidableEq Sid] [DecidableEq X]

/-- Install the batch in one session's cache. -/
@[expose] def patch (w : Writes V) (cells : (x : X) → Option (V x)) : (x : X) → Option (V x) :=
  w.foldr (fun e acc => Function.update acc e.1 (some e.2)) cells

omit [DecidableEq Sid] in
/-- Look up the first occurrence in the batch, keeping the cached answer for an
unlisted address. This law also covers an empty batch. -/
@[simp, scoped grind =]
theorem patch_apply (w : Writes V) (cells : RandomOracle.Cache V) (x : X) :
    patch w cells x = (w.dlookup x).or (cells x) := by
  induction w with
  | nil => rfl
  | cons e w ih =>
    rcases e with ⟨y, v⟩
    by_cases h : x = y
    · subst y
      simp [patch]
    · rw [List.dlookup_cons_ne _ _ h, ← ih]
      exact Function.update_of_ne h _ _

/-- Apply an authorized batch to exactly one session. -/
@[expose] def commit (sid : Sid) (w : Writes V) (s : State Sid V) : State Sid V :=
  ⟨Function.update s.cells sid (patch w (s.cells sid))⟩

/-- Committing batch `w` to session `sid` updates `s.cells` at `sid` via `patch`. -/
@[simp, scoped grind =]
theorem commit_cells (sid : Sid) (w : Writes V) (s : State Sid V) :
    (commit sid w s).cells = Function.update s.cells sid (patch w (s.cells sid)) := rfl

/-- Re-committing a single entry already stored at `(sid, x)` leaves the state unchanged. -/
@[simp, scoped grind =]
theorem commit_singleton_of_eq (sid : Sid) (x : X) (v : V x) (s : State Sid V)
    (h : s.cells sid x = some v) :
    commit sid [⟨x, v⟩] s = s := by
  cases s with | mk cells =>
  simp only [commit, patch, List.foldr_cons, List.foldr_nil, State.mk.injEq]
  have hx : Function.update (cells sid) x (some v) = cells sid := by
    rw [← h, Function.update_eq_self]
  rw [hx, Function.update_eq_self]

/-- Only the functionality of a session can program that session. -/
@[expose] def program (c : Caller (Position Sid n)) (w : Writes V) (s : State Sid V) :
    Bool × State Sid V :=
  match c with
  | .component ⟨i, none⟩ => (true, commit i w s)
  | _ => (false, s)

/-- Programming from a session's functionality position succeeds and commits `w`. -/
@[simp, scoped grind =, uc_norm]
theorem program_component_none (i : Sid) (w : Writes V) (s : State Sid V) :
    program (.component (⟨i, none⟩ : Position Sid n)) w s = (true, commit i w s) := rfl

/-- Programming from a party position is rejected and leaves the state unchanged. -/
@[simp, scoped grind =, uc_norm]
theorem program_component_some (i : Sid) (p : Fin n) (w : Writes V) (s : State Sid V) :
    program (.component (⟨i, some p⟩ : Position Sid n)) w s = (false, s) := rfl

/-- Programming from the environment caller is rejected and leaves the state unchanged. -/
@[simp, scoped grind =, uc_norm]
theorem program_environment (w : Writes V) (s : State Sid V) :
    program (.environment : Caller (Position Sid n)) w s = (false, s) := rfl

/-- Programming from the adversary caller is rejected and leaves the state unchanged. -/
@[simp, scoped grind =, uc_norm]
theorem program_adversary (w : Writes V) (s : State Sid V) :
    program (.adversary : Caller (Position Sid n)) w s = (false, s) := rfl

/-- Every rejected request leaves the entire state unchanged. -/
theorem program_rejected (c : Caller (Position Sid n)) (w : Writes V) (s : State Sid V)
    (h : (program c w s).1 = false) : (program c w s).2 = s := by
  rcases c with _ | _ | ⟨i, _ | p⟩ <;> simp at h ⊢

/-- The authenticated position alone determines whether a write succeeds. -/
theorem program_iff (c : Caller (Position Sid n)) (w : Writes V) (s : State Sid V) :
    (program c w s).1 = true ↔ ∃ i, c = .component ⟨i, none⟩ := by
  rcases c with _ | _ | ⟨i, _ | p⟩ <;> simp

/-- A corrupt party cannot program through the direct adversary or simulator interface,
even when every party is corrupt. -/
@[simp, scoped grind =, uc_norm]
theorem program_access (D : Set (Position Sid n)) (C : Finset (Fin n))
    (c : ↥(access D Position.party C)) (w : Writes V) (s : State Sid V) :
    program c.val w s = (false, s) := by
  have h : (program c.val w s).1 = false := by
    rw [Bool.eq_false_iff, Ne, program_iff]
    rintro ⟨i, hi⟩
    exact no_access_of_unowned (owner := Position.party) (i := ⟨i, none⟩) rfl D C
      (hi ▸ c.property)
  exact Prod.ext h (program_rejected _ _ _ h)

/-- A client without the target position cannot program the target cache. -/
@[scoped grind =]
theorem program_other (c : Caller (Position Sid n)) (w : Writes V) (s : State Sid V)
    {t : Sid} (h : c ≠ .component ⟨t, none⟩) :
    (program c w s).2.cells t = s.cells t := by
  rcases c with _ | _ | ⟨i, _ | p⟩ <;> try rfl
  have hti : t ≠ i := fun e => h (e ▸ rfl)
  exact Function.update_of_ne hti _ _

variable [∀ x, Fintype (V x)] [∀ x, Nonempty (V x)]

/-- Lazy uniform sampling on a cache miss, including before the first write. -/
@[expose] def read (sid : Sid) (x : X) (s : State Sid V) : ProbComp (V x × State Sid V) :=
  match s.cells sid x with
  | some v => pure (v, s)
  | none =>
    let store := fun v => Function.update s.cells sid (Function.update (s.cells sid) x (some v))
    (fun v => (v, {s with cells := store v})) <$> ProbComp.uniform (V x)

/-- One live oracle shared by every authenticated view in both experiments. -/
@[expose] def resource (n : ℕ) (Sid : Type) [DecidableEq Sid] (V : X → Type)
    [∀ x, Fintype (V x)] [∀ x, Nonempty (V x)] :
    GlobalSetup (Stamped (Position Sid n) (Reply Sid V)) := fun _ => {
  State := State Sid V
  init := pure empty
  handle
    | (_, .read i x) => fun s => ProbOracleComp.sample (read i x s)
    | (c, .program w) => fun s => pure (program c w s) }

/-- The initial state of `resource n Sid V κ` is `empty`. -/
@[simp, scoped grind =, uc_norm]
theorem resource_init (κ : ℕ) : (resource n Sid V κ).init = pure empty := rfl

/-- Handling a `.read` activation on `resource` samples `read i x s`. -/
@[simp, scoped grind =, uc_norm]
theorem resource_handle_read (κ : ℕ) (c : Caller (Position Sid n)) (i : Sid) (x : X)
    (s : State Sid V) :
    ((resource n Sid V κ).handle (c, .read i x)).run s = ProbOracleComp.sample (read i x s) := rfl

/-- Handling a `.program` activation on `resource` returns `program c w s` deterministically. -/
@[simp, scoped grind =, uc_norm]
theorem resource_handle_program (κ : ℕ) (c : Caller (Position Sid n)) (w : Writes V)
    (s : State Sid V) :
    ((resource n Sid V κ).handle (c, .program w)).run s = pure (program c w s) := rfl

/-- Evaluating `(resource n Sid V κ).run prog` starts from the empty cache `empty`. -/
@[simp, scoped grind =, uc_norm]
theorem resource_eval_run (κ : ℕ) {α : Type}
    (prog : ProbOracleComp (Stamped (Position Sid n) (Reply Sid V)) α) :
    ((resource n Sid V κ).run prog).eval =
      (Machine.closeEval ((resource n Sid V κ).runFrom prog empty)).map Prod.fst :=
  Machine.eval_run_of_init_pure (resource n Sid V κ) prog rfl

/-- A cached value, including a value installed by programming, is returned unchanged. -/
@[simp]
theorem read_hit (sid : Sid) (x : X)
    (s : State Sid V) (v : V x) (h : s.cells sid x = some v) :
    read sid x s = pure (v, s) := by simp [read, h]

/-- On a cache miss, `read` draws uniformly from `V x` and commits the singleton write
`[⟨x, v⟩]`. -/
@[scoped grind =]
theorem read_miss (sid : Sid) (x : X) (s : State Sid V) (h : s.cells sid x = none) :
    read sid x s = (fun v => (v, commit sid [⟨x, v⟩] s)) <$> ProbComp.uniform (V x) := by
  simp [read, h, commit, patch]

/-- Reading `(sid, x)` and immediately re-committing the returned answer leaves the joint
distribution unchanged from any state `s` (hit or miss). -/
theorem read_bind_commit_self (sid : Sid) (x : X) (s : State Sid V) :
    (read sid x s >>= fun r => pure (r.1, commit sid [⟨x, r.1⟩] r.2)) = read sid x s := by
  cases h : s.cells sid x with
  | some v => simp [h]
  | none => simp [read_miss sid x s h, bind_pure_comp]

/-- Every outcome `(v, s')` in the support of `(read sid x s).eval` is either a cache hit leaving
`s` unchanged or a cache miss committing `[⟨x, v⟩]` into session `sid`. -/
theorem mem_support_read_eval {sid : Sid} {x : X} {s : State Sid V} {v : V x}
    {s' : State Sid V} (h : (v, s') ∈ (read sid x s).eval.support) :
    (s.cells sid x = some v ∧ s' = s) ∨
      (s.cells sid x = none ∧ s' = commit sid [⟨x, v⟩] s) := by
  cases hc : s.cells sid x with
  | some old =>
    have eq : v = old ∧ s' = s := by simpa [hc] using h
    exact Or.inl ⟨eq.1 ▸ rfl, eq.2⟩
  | none =>
    simp only [read_miss sid x s hc, ProbComp.eval_map, PMF.mem_support_map_iff] at h
    obtain ⟨w, _, he⟩ := h
    cases he
    exact Or.inr ⟨rfl, rfl⟩

/-- Every outcome `(v, s')` in `(read sid x s).eval.support` stores `some v` at `(sid, x)`. -/
theorem cells_self_of_mem_support_read_eval {sid : Sid} {x : X} {s : State Sid V} {v : V x}
    {s' : State Sid V} (h : (v, s') ∈ (read sid x s).eval.support) :
    s'.cells sid x = some v := by
  rcases mem_support_read_eval h with ⟨hc, rfl⟩ | ⟨_, rfl⟩
  · exact hc
  · simp

scoped grind_pattern cells_self_of_mem_support_read_eval =>
  (v, s') ∈ (read sid x s).eval.support

/-- Reading `(sid, x)` preserves every previously cached cell across all sessions. -/
theorem cells_eq_of_mem_support_read_eval {sid u : Sid} {x y : X} {s s' : State Sid V}
    {v : V x} (h : (v, s') ∈ (read sid x s).eval.support) (hne : s.cells u y ≠ none) :
    s'.cells u y = s.cells u y := by
  rcases mem_support_read_eval h with ⟨_, rfl⟩ | ⟨hnone, rfl⟩
  · rfl
  · rcases eq_or_ne u sid with rfl | hus
    · rcases eq_or_ne y x with rfl | hyx
      · exact absurd hnone hne
      · simp [List.dlookup_cons_ne [] ⟨x, v⟩ hyx]
    · simp [Function.update_of_ne hus]

scoped grind_pattern cells_eq_of_mem_support_read_eval =>
  (v, s') ∈ (read sid x s).eval.support, s.cells u y

/-- At most one private sample is needed per activation. -/
theorem resource_isBounded (κ : ℕ) : (resource n Sid V κ).IsBounded 1 := by
  refine ⟨.pure _ _, ?_⟩
  rintro ⟨c, ⟨i, x⟩ | w⟩ s
  · dsimp only [resource, StateT.run]
    apply Machine.isQueryBounded_sample
    cases h : s.cells i x with
    | some v =>
      rw [read_hit i x s v h]
      exact .pure _ _
    | none =>
      rw [read_miss i x s h]
      exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbComp.isQueryBounded_uniform _)
  · exact .pure _ _

/-- Read with the ordinary random-oracle semantics in one session. The joint law
records both the answer and its insertion on a miss. Other sessions are unchanged. -/
theorem read_eval (sid : Sid) (x : X) (s : State Sid V) :
    (read sid x s).eval =
      (RandomOracle.answer (fun y => Probability.PMF.uniformOfFintype (V y)) x
        (s.cells sid)).map (fun r => (r.1, {s with cells := Function.update s.cells sid r.2})) := by
  cases h : s.cells sid x with
  | some v => simp [h, RandomOracle.answer_of_some]
  | none =>
    rw [RandomOracle.answer_of_none _ _ _ h]
    simp [read, h, PMF.map_comp, Function.comp_def]

/-- An accepted batch overwrites an earlier read. A later duplicate has no effect.
The prefix condition identifies the first occurrence of the requested address. -/
theorem read_installed (i : Sid) (x : X) (v : V x) (pre post : Writes V) (s : State Sid V)
    (first : ∀ e ∈ pre, e.fst ≠ x) :
    let w := pre ++ ⟨x, v⟩ :: post
    let t := (program (.component (⟨i, none⟩ : Position Sid n)) w s).2
    read i x t = pure (v, t) := by
  apply read_hit
  have miss : pre.dlookup x = none :=
    List.dlookup_eq_none.mpr (List.notMem_keys.mpr fun v hv => first _ hv rfl)
  simp [List.dlookup_append, miss]

/-- At a fresh address, reading and programming the answer has the same joint law as
sampling and installing it directly. The continuation can inspect the full state. -/
theorem read_program_eq_sample (i : Sid) (x : X) (s : State Sid V)
    (miss : s.cells i x = none) :
    let c : Caller (Position Sid n) := .component ⟨i, none⟩
    (read i x s >>= fun r => pure (r.1, (program c [⟨x, r.1⟩] r.2).2)) =
      (fun v => (v, (program c [⟨x, v⟩] s).2)) <$> ProbComp.uniform (V x) := by
  simp [read_miss i x s miss, bind_pure_comp]

end Cslib.Crypto.Protocols.UC.ProgrammableRO
