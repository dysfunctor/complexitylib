/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeIterationInput

/-!
# Shared-register execution of successive selected blocks

Only public argument rows are reloaded. Successive stages take their numbered network from
the preceding refresh and keep all earlier history records below the new graph workspace.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock

open WordRAM Geometry SixPartyLayout ShrinkVertexStep ForbiddenRows

variable {K D : Type} [Field K] [Fintype D] [DecidableEq D] {T : BlockTables K D} {v : T.Valid}

/-- Fixed register-bank size including the two graph relabeling passes. -/
abbrev rowSize (i t : Params) (T : BlockTables K D) := (registers i t T.degrees.tail + 93 + 14) + 50

/-- The final block uses zeroes for the two unused graph setup banks. -/
def FrameLayout.lastWords (x : FrameLayout) (T : BlockTables K D) (i t : Params) :
    Fin (rowSize i t T) → ℕ :=
  Fin.append (Fin.append (x.words T i t) (fun _ : Fin 14 => 0)) (fun _ : Fin 50 => 0)

namespace Stage

private abbrev coreBank {r : ℕ} (a : Fin r) : Fin ((r + 14) + 50) :=
  Fin.castAdd 50 (Fin.castAdd 14 a)

/-- Give the last block the same register bank as all its predecessors. -/
def lastWords (s : Stage T v) (i t : Params) : Fin (rowSize i t T) → ℕ :=
  s.layoutArgs.lastWords T i t

private theorem last_exec {s : Stage T v} {i t : Params} {w : ℕ}
    {p : Code .exact (registers i t T.degrees.tail + 93)} {mem : ℕ → ℕ} {y : Data _}
    (run : ExecWithin w p ⟨s.words i t, mem⟩ y (s.cost i t)) :
    ∃ z, ExecWithin w (p.rename coreBank) ⟨s.lastWords i t, mem⟩ z (s.cost i t) ∧
      z.mem = y.mem := by
  let x : Data _ := ⟨s.lastWords i t, mem⟩
  have eq : x.comap coreBank = ⟨s.words i t, mem⟩ := by
    refine Data.ext ?_ rfl
    funext a
    simp only [x, Data.comap_regs, coreBank, lastWords, FrameLayout.lastWords, Stage.words,
      Fin.append_left]
  exact ⟨_, (eq.symm ▸ run).rename ((Fin.castAdd_injective _ 50).comp (Fin.castAdd_injective _ 14)),
    rfl⟩

/-- All subsequent graph and history writes begin above the preceding refreshed network. -/
theorem Follows.frontier_le {s u : Stage T v} (link : Follows s u) :
    s.frontier ≤ u.cursor.base := by
  conv_rhs => rw [link.cursor]
  change s.frontier ≤ (s.frontier + _ + _ + _) + _ + _ + _ + _
  omega

end Stage

/-- The published rows for the schedule are independent of all selected tensors. -/
def RowsAt (i t : Params) (rom : ℕ → ℕ) : ℕ → List (Stage T v) → Prop
  | _, [] => True
  | base, s :: ss =>
    (∀ a : Fin (rowSize i t T), rom (base + a.val) =
      (match ss with | [] => s.lastWords i t | u :: _ => s.linkWords u i t) a) ∧
    RowsAt i t rom (base + rowSize i t T) ss

/-- Successive selected stages represent the same network on both sides of each handoff. -/
def Adjacent : List (Stage T v) → Prop
  | [] | [_] => True
  | s :: u :: ss => s.Follows u ∧ Adjacent (u :: ss)

/-- The initial stage has its labeled graph. Later graphs are produced during execution. -/
def Begins (mem : ℕ → ℕ) : List (Stage T v) → Prop
  | [] => True
  | s :: _ => Ready T.grid s.cursor s.shapes s.step s.after s.N s.M mem

/-- Sum of the concrete block clocks and all required graph handoffs. -/
def stageTime (i t : Params) : List (Stage T v) → ℕ
  | [] => 0
  | s :: ss =>
    (s.cost i t + (match ss with
      | [] => 0 | u :: _ => nextGraphTime u.n (T.degrees.headD T.port))) +
      stageTime i t ss

/-- Each selected stage's complete output survives through the end of the shared run. -/
inductive Images (e : D ≃ Fin (Fintype.card D)) :
    List (Stage T v) → (ℕ → ℕ) → (ℕ → ℕ) → Prop
  | nil (mem : ℕ → ℕ) : Images e [] mem mem
  | cons {s : Stage T v} {ss : List (Stage T v)} {mem built next final : ℕ → ℕ}
      (out : s.Output e mem built) (persist : ∀ a < s.frontier, final a = built a)
      (rest : Images e ss next final) : Images e (s :: ss) mem final

theorem Images.frame {e : D ≃ Fin (Fintype.card D)} {s : Stage T v} {ss : List (Stage T v)}
    {mem final : ℕ → ℕ} (h : Images e (s :: ss) mem final) :
    ∀ a < s.cursor.base, final a = mem a := by
  cases h with
  | cons out persist _ =>
    exact fun a ha => (persist _ (ha.trans_le s.base_le_frontier)).trans (out.frame a ha)

private theorem buildChain (i t : Params) (p : Code .exact (registers i t T.degrees.tail + 93))
    (e : D ≃ Fin (Fintype.card D)) (w : ℕ)
    (run : ∀ (s : Stage T v) (mem : ℕ → ℕ), s.Input i t e w mem →
      ∃ y, ExecWithin w p ⟨s.words i t, mem⟩ y (s.cost i t) ∧ s.Output e mem y.mem)
    (rom : ℕ → ℕ) (low : ℕ) (xs : List (Stage T v)) (base : ℕ) (mem : ℕ → ℕ)
    (fits : ∀ a, Fits w (mem a)) (kept : ∀ a < low, mem a = rom a)
    (rows : RowsAt i t rom base xs) (range : base + rowSize i t T * xs.length ≤ low)
    (prepared : ∀ s ∈ xs, s.Prepared i t e w low rom) (adj : Adjacent xs) (first : Begins mem xs) :
    ∃ final, Loop.Chain w (NativeNextLabels.afterRoute p (T.degrees.headD T.port))
        (p.rename Stage.coreBank) base xs.length (stageTime i t xs) mem final ∧
        Images e xs mem final := by
  induction xs generalizing base mem with
  | nil => exact ⟨mem, .nil _ _, .nil _⟩
  | cons s ss ih =>
    obtain ⟨row, rest⟩ := rows
    have start := prepared s List.mem_cons_self
    obtain ⟨y, exec, output⟩ := run s mem (start.input kept fits first)
    have rowMem (a : Fin (rowSize i t T)) : mem (base + a.val) =
        (match ss with | [] => s.lastWords i t | u :: _ => s.linkWords u i t) a := by
      apply (kept _ ?_).trans (row a)
      have h := a.isLt
      rw [List.length_cons, Nat.mul_succ] at range
      omega
    cases ss with
    | nil =>
      obtain ⟨z, done, zm⟩ := Stage.last_exec exec
      have rowEq : (fun a => mem (base + a.val)) = s.lastWords i t := funext rowMem
      rw [← rowEq] at done
      have chain := Loop.Chain.cons (link := NativeNextLabels.afterRoute p (T.degrees.headD T.port))
        (more := 0) (by simpa only [↓reduceIte] using done) (Loop.Chain.nil _ z.mem)
      refine ⟨z.mem, ?_, .cons output (fun a _ => congrFun zm a) (.nil _)⟩
      simpa only [stageTime, Nat.add_zero, List.length_cons, List.length_nil] using chain
    | cons u us =>
      obtain ⟨link, later⟩ := adj
      have second := prepared u (List.mem_cons_of_mem _ List.mem_cons_self)
      have still (a : ℕ) (ha : a < low) :=
        (output.frame a (ha.trans_le start.base)).trans (kept a ha)
      obtain ⟨history, shape⟩ := second.read still
      have bound := start.base.trans s.base_le_frontier
      obtain ⟨z, next, ready, saved⟩ := Stage.link_exec link exec rfl output second.bounded history
        shape (second.guessEnd.trans bound) (second.shapeEnd.trans bound) second.entryFit
        (link.lanes ▸ second.laneFit) second.tagFit
      have rowEq : (fun a => mem (base + a.val)) = s.linkWords u i t := funext rowMem
      rw [← rowEq] at next
      have bounded := next.bounded (show (⟨_, mem⟩ : Data (rowSize i t T)).Bounded w from
        ⟨fun a => fits (base + a.val), fits⟩)
      have range' : base + rowSize i t T + rowSize i t T * (u :: us).length ≤ low := by
        rw [List.length_cons (a := s), Nat.mul_succ] at range
        omega
      obtain ⟨final, suffix, images⟩ := ih _ z.mem bounded.2
        (fun a ha => (saved a (ha.trans_le bound)).trans (still a ha)) rest range'
        (fun a h => prepared a (List.mem_cons_of_mem s h)) later ready
      have chain := Loop.Chain.cons (by simpa only [List.length_cons, Nat.succ_ne_zero,
        ↓reduceIte] using next) suffix
      exact ⟨final, chain, .cons output
        (fun a ha => (images.frame a (ha.trans_le link.frontier_le)).trans (saved a ha)) images⟩

/-- One program, with a fixed bank reused at every depth, emits each selected network and
its history from a single immutable prefix and the initial labeled network. -/
theorem exists_iteration (T : BlockTables K D) (v : T.Valid) (e : D ≃ Fin (Fintype.card D)) :
    ∃ (i t : Params) (program : Code .exact (rowSize i t T + 3)),
      ∀ (w low base : ℕ) (xs : List (Stage T v)) (mem : ℕ → ℕ),
      RowsAt i t mem base xs → base + rowSize i t T * xs.length ≤ low → Fits w low →
      (∀ a, Fits w (mem a)) → (∀ s ∈ xs, s.Prepared i t e w low mem) → Adjacent xs →
      Begins mem xs → ∃ y, ExecWithin w program (Loop.initial base xs.length mem) y
        (stageTime i t xs + (2 * rowSize i t T + 5) * xs.length + 2) ∧ Images e xs mem y.mem := by
  obtain ⟨i, t, p, native⟩ := Stage.exists_code T v e
  refine ⟨i, t, Loop.code (NativeNextLabels.afterRoute p (T.degrees.headD T.port))
    (p.rename Stage.coreBank), ?_⟩
  intro w low base xs mem rows range fit bounded prepared adjacent first
  obtain ⟨final, chain, images⟩ := buildChain i t p e w (fun s => native s w) mem low xs base mem
    bounded (fun _ _ => rfl) rows range prepared adjacent first
  obtain ⟨y, exec, same⟩ := Loop.exec _ _ (by omega) chain (fit.of_le range)
  exact ⟨y, exec, same.symm ▸ images⟩

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock
