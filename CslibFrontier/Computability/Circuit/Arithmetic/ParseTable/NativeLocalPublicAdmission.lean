/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeButterflyBitDecision
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeLocalDirectoryCheck
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LocalDecodeIteration
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LaneShiftWidths
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeBaseColors
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeBaseOffsets
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeBlockLoop
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeRefreshPortTables
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeShapeGrid
import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.RegisterFrame
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-!
# Fixed-before-`n` public admission, layout scan, and directory check (`D2b`)

This module packages public admission of a charged guard tape together with layout-bit extraction
and directory prefix validation into a single fixed-before-`n` exact-basis WordRAM program:

1. `LoadBank.code R`: loads `R` contiguous words from memory into registers `0 .. R - 1`
   without modifying memory.
2. `blockLayoutStages` / `iterationLayoutStages`: public addresses `(wb_k, motifs_k)` of every
   shrinking stage's retained supply-width matrix in the shifted `DecisionRoot` workspace.
3. `shifted_decisionRoot_run`: executes the unmodified `DecisionRoot.program` in a workspace
   starting at an arbitrary `workBase`, framing all memory `< workBase` and proving that on any
   admitted tape all stage supply-width matrices remain intact with `cheaperLayout` matching
   `BlockTables.layoutBits (paths idx).layouts`.
4. `AdmissionAndDirectory.code`: combines `CopyBits.code`, `LoadBank.code`, `DecisionRoot.program`,
   `LayoutScan.code`, and `DirectoryPrefix.code` into one fixed-before-`n` block returning
   `admit ∧ DirectoryTape.PubOK dir`, `BitString.lsbValue (layoutBits lam)`, and the populated
   `widthArr` and `startArr` tables.
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob

open Cslib.WordRAM
open Cslib.Circuits.Frontier.ShrinkPacking
open Cslib.Circuits.Frontier.SixPartyLayout
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ForbiddenRows
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeDecidingGraph.Block
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ButterflyRoot
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ButterflyRoot.DecisionRoot
open Cslib.Circuits.Arithmetic.ParseTable

/-! ### Part 1: Fixed-size register-bank loader `LoadBank` -/

namespace LoadBank

abbrev ptr (R : ℕ) : Fin (R + 2) := ⟨R, by omega⟩
private abbrev one (R : ℕ) : Fin (R + 2) := ⟨R + 1, by omega⟩

private def loadAux (R : ℕ) : ℕ → Code .exact (R + 2)
  | 0 => .op (.const (one R) 1)
  | k + 1 =>
    if hk : k < R then
      .seq (loadAux R k)
        (.seq (.op (.load ⟨k, by omega⟩ (ptr R)))
          (.op (.exactBin .add (ptr R) (ptr R) (one R))))
    else
      loadAux R k

/-- Fixed-size code loading `R` contiguous words from `*ptr` into registers `0 .. R - 1`. -/
def code (R : ℕ) : Code .exact (R + 2) := loadAux R R

/-- Tick budget of `LoadBank.code R`. -/
def ticks (R : ℕ) : ℕ := 2 * R + 1

private theorem loadAux_exec {w R : ℕ} (base : ℕ) (x : Data (R + 2))
    (hPtr : x.regs (ptr R) = base) (hFit : Fits w (base + R)) (h1 : Fits w 1) :
    ∀ k ≤ R, ∃ y, ExecWithin w (loadAux R k) x y (2 * k + 1) ∧
      y.mem = x.mem ∧ y.regs (ptr R) = base + k ∧ y.regs (one R) = 1 ∧
      ∀ j : Fin R, j.val < k → y.regs (j.castAdd 2) = x.mem (base + j.val) := by
  intro k hk
  induction k with
  | zero =>
    refine ⟨x.set (one R) 1, ExecWithin.const h1, rfl, ?_, ?_,
      fun _ h => (Nat.not_lt_zero _ h).elim⟩
    · simp only [Data.set, Function.update_of_ne (show ptr R ≠ one R by simp [ptr, one]), hPtr]
      omega
    · simp [Data.set]
  | succ k ih =>
    have hklt : k < R := by omega
    obtain ⟨z, hRun, hm, hp, ho, hregs⟩ := ih (by omega)
    have hStep : ∃ z2, ExecWithin w
        (.seq (.op (.load ⟨k, by omega⟩ (ptr R))) (.op (.exactBin .add (ptr R) (ptr R) (one R))))
        z z2 2 ∧ z2.mem = x.mem ∧ z2.regs (ptr R) = base + (k + 1) ∧ z2.regs (one R) = 1 ∧
        ∀ j : Fin R, j.val < k + 1 → z2.regs (j.castAdd 2) = x.mem (base + j.val) := by
      wram_exec [hm, hp, ho, hFit.of_le (by omega : base + k + 1 ≤ base + R)]
      have hneP : ptr R ≠ ⟨k, by omega⟩ := by
        intro h; have h1 : R = k := congrArg Fin.val h; omega
      have hneO : one R ≠ ⟨k, by omega⟩ := by
        intro h; have h1 : R + 1 = k := congrArg Fin.val h; omega
      have hneOP : one R ≠ ptr R := by simp [one, ptr]
      refine ⟨hm, by simp [Data.set]; omega,
        by simp [Data.set, hneOP, hneO, ho], ?_⟩
      intro j hj
      have hneJP : j.castAdd 2 ≠ ptr R := by
        intro h; have h1 : j.val = R := congrArg Fin.val h; omega
      simp only [Data.set, Function.update_of_ne hneJP]
      by_cases hjk : j.val = k
      · have heq : j.castAdd 2 = (⟨k, by omega⟩ : Fin (R + 2)) := Fin.ext (by simpa using hjk)
        rw [heq, Function.update_self, hjk]
      · have hneJK : j.castAdd 2 ≠ (⟨k, by omega⟩ : Fin (R + 2)) := by
          intro h; have h1 : j.val = k := congrArg Fin.val h; exact hjk h1
        rw [Function.update_of_ne hneJK]
        exact hregs j (by omega)
    obtain ⟨z2, hRunStep, hm2, hp2, ho2, hregs2⟩ := hStep
    have hRunFull : ExecWithin w (loadAux R (k + 1)) x z2 (2 * (k + 1) + 1) := by
      unfold loadAux
      simp only [hklt, ↓reduceDIte]
      exact (hRun.seq hRunStep).mono (by omega)
    exact ⟨z2, hRunFull, hm2, hp2, ho2, hregs2⟩

theorem exec {w R : ℕ} (base : ℕ) (x : Data (R + 2))
    (hPtr : x.regs (ptr R) = base) (hFit : Fits w (base + R)) (h1 : Fits w 1) :
    ∃ y, ExecWithin w (code R) x y (ticks R) ∧
      y.mem = x.mem ∧ ∀ j : Fin R, y.regs (j.castAdd 2) = x.mem (base + j.val) := by
  obtain ⟨y, hRun, hm, _, _, hregs⟩ := loadAux_exec base x hPtr hFit h1 R le_rfl
  exact ⟨y, hRun, hm, fun j => hregs j j.isLt⟩

end LoadBank

/-! ### Part 2: Retained layout stages across a shrinking iteration -/

section RetainedStages

variable {K D : Type} [Fintype D]

/-- Public `(wb, motifs)` addresses of every shrinking stage inside one block. -/
def blockLayoutStages (S : ShrinkGrid K) (port suffix : ℕ) :
    List ℕ → ℕ → Cursor → List (ℕ × ℕ)
  | [], _, _ => []
  | j :: js, n, c =>
    let r := laneBits port suffix js
    let out := 2 ^ js.headD port
    let a := arena n j r out c.base
    (a.desc + a.motifs * 4, a.motifs) ::
      blockLayoutStages S port suffix js (n * 2 ^ tagBits (2 ^ j))
        (advance S c n j (js.headD port) (laneBits port suffix js.tail))

/-- Upper bound on the supply-width entries across all shrinking stages inside one block. -/
def blockMaxWidth (S : ShrinkGrid K) (port suffix : ℕ) : List ℕ → ℕ → Cursor → ℕ
  | [], _, _ => 0
  | j :: js, n, c =>
    max ((c.widthBound + 1) * S.fieldFactor)
      (blockMaxWidth S port suffix js (n * 2 ^ tagBits (2 ^ j))
        (advance S c n j (js.headD port) (laneBits port suffix js.tail)))

theorem length_blockLayoutStages (S : ShrinkGrid K) (port suffix : ℕ) :
    ∀ (js : List ℕ) (n : ℕ) (c : Cursor),
      (blockLayoutStages S port suffix js n c).length = js.length
  | [], _, _ => rfl
  | j :: js, n, c => by
    simp [blockLayoutStages, length_blockLayoutStages S port suffix js]

/-- Public `(wb, motifs)` addresses of every shrinking stage across a `depth`-block iteration. -/
def iterationLayoutStages (T : BlockTables K D) (r shapes : ℕ) :
    (depth n : ℕ) → Cursor → ℕ → List (ℕ × ℕ)
  | 0, _, _, _ => []
  | k + 1, n, c, raw =>
    let f : FrameLayout := ⟨n, T.inputLanes r k, c, raw, shapes⟩
    blockLayoutStages T.grid T.port f.suffix T.degrees n c ++
      iterationLayoutStages T r shapes k (T.nextBases n)
        (f.nextCursor T (T.nextBases n)) (raw + f.indexWords T)

/-- Upper bound on the supply-width entries across all shrinking stages of a `depth`-block run. -/
def iterationMaxWidth (T : BlockTables K D) (r shapes : ℕ) :
    (depth n : ℕ) → Cursor → ℕ → ℕ
  | 0, _, _, _ => 0
  | k + 1, n, c, raw =>
    let f : FrameLayout := ⟨n, T.inputLanes r k, c, raw, shapes⟩
    max (blockMaxWidth T.grid T.port f.suffix T.degrees n c)
      (iterationMaxWidth T r shapes k (T.nextBases n)
        (f.nextCursor T (T.nextBases n)) (raw + f.indexWords T))

theorem length_iterationLayoutStages (T : BlockTables K D) (r shapes : ℕ) :
    ∀ (depth n : ℕ) (c : Cursor) (raw : ℕ),
      (iterationLayoutStages T r shapes depth n c raw).length = depth * T.degrees.length
  | 0, _, _, _ => by simp [iterationLayoutStages]
  | k + 1, n, c, raw => by
    simp only [iterationLayoutStages, List.length_append, length_blockLayoutStages,
      length_iterationLayoutStages T r shapes k]
    ring

/-- Every stage's retained rows carry bounded widths whose `cheaperLayout` matches `layouts`. -/
def StageRows (stages : List (ℕ × ℕ)) (W : ℕ) (expected : List Bool) (mem : ℕ → ℕ) : Prop :=
  ∃ widths : (m : Fin stages.length) → Fin stages[m.val].2 → Supply → ℕ,
    (∀ (m : Fin stages.length) (i : Fin stages[m.val].2) (j : Fin 8),
      mem (stages[m.val].1 + 8 * i.val + j.val) = widths m i (NativeAdmission.supplyOrder j)) ∧
    (∀ m i e, widths m i e ≤ W) ∧
    List.ofFn (fun m : Fin stages.length => cheaperLayout (widths m)) = expected

private theorem stageRows_mono_W {stages : List (ℕ × ℕ)} {W₁ W₂ : ℕ} {expected : List Bool}
    {mem : ℕ → ℕ} (h : StageRows stages W₁ expected mem) (hle : W₁ ≤ W₂) :
    StageRows stages W₂ expected mem := by
  obtain ⟨widths, hMem, hBnd, hLay⟩ := h
  exact ⟨widths, hMem, fun m i e => (hBnd m i e).trans hle, hLay⟩

private theorem stageRows_nil (W : ℕ) (mem : ℕ → ℕ) : StageRows [] W [] mem :=
  ⟨fun m => (Nat.not_lt_zero _ m.isLt).elim, fun m => (Nat.not_lt_zero _ m.isLt).elim,
    fun m => (Nat.not_lt_zero _ m.isLt).elim, rfl⟩

private theorem stageRows_cons {wb motifs W : ℕ} {rest : List (ℕ × ℕ)} {b : Bool} {bs : List Bool}
    {mem : ℕ → ℕ} (w0 : Fin motifs → Supply → ℕ)
    (hMem0 : ∀ (i : Fin motifs) (j : Fin 8),
      mem (wb + 8 * i.val + j.val) = w0 i (NativeAdmission.supplyOrder j))
    (hBnd0 : ∀ i e, w0 i e ≤ W) (hLay0 : cheaperLayout w0 = b)
    (hRest : StageRows rest W bs mem) :
    StageRows ((wb, motifs) :: rest) W (b :: bs) mem := by
  obtain ⟨wR, hMemR, hBndR, hLayR⟩ := hRest
  let widths : (m : Fin ((wb, motifs) :: rest).length) → Fin ((wb, motifs) :: rest)[m.val].2 →
      Supply → ℕ := fun m =>
    match m with
    | ⟨0, _⟩ => w0
    | ⟨k + 1, hk⟩ => wR ⟨k, Nat.lt_of_succ_lt_succ hk⟩
  refine ⟨widths, ?_, ?_, ?_⟩
  · intro m i j
    rcases m with ⟨_ | k, hk⟩
    · exact hMem0 i j
    · exact hMemR ⟨k, Nat.lt_of_succ_lt_succ hk⟩ i j
  · intro m i e
    rcases m with ⟨_ | k, hk⟩
    · exact hBnd0 i e
    · exact hBndR ⟨k, Nat.lt_of_succ_lt_succ hk⟩ i e
  · rw [List.ofFn_succ]
    exact congrArg₂ List.cons hLay0 hLayR

private theorem stageRows_append {s₁ s₂ : List (ℕ × ℕ)} {W : ℕ} {e₁ e₂ : List Bool}
    {mem : ℕ → ℕ} (h₁ : StageRows s₁ W e₁ mem) (h₂ : StageRows s₂ W e₂ mem) :
    StageRows (s₁ ++ s₂) W (e₁ ++ e₂) mem := by
  induction s₁ generalizing e₁ with
  | nil =>
    obtain ⟨_, _, _, hLay⟩ := h₁
    simp only [List.ofFn_zero] at hLay
    subst hLay
    simpa using h₂
  | cons p s₁ ih =>
    obtain ⟨w, hMem, hBnd, hLay⟩ := h₁
    rcases e₁ with _ | ⟨b, bs⟩
    · simp at hLay
    · simp only [List.ofFn_succ, List.cons.injEq] at hLay
      have hTail : StageRows s₁ W bs mem :=
        ⟨fun m => w m.succ, fun m => hMem m.succ, fun m => hBnd m.succ, hLay.2⟩
      exact stageRows_cons (w ⟨0, Nat.zero_lt_succ _⟩)
        (hMem ⟨0, Nat.zero_lt_succ _⟩) (hBnd ⟨0, Nat.zero_lt_succ _⟩) hLay.1 (ih hTail)

private theorem retained_stageRows [Field K] (S : ShrinkGrid K) (port suffix : ℕ) :
    ∀ {js : List ℕ} {n : ℕ} {A : Level n (2 ^ js.headD port) (laneBits port suffix js)}
      {Z : Level (beforeRefresh js n) (2 ^ port) (port + suffix)}
      (h : ShrinkVertexHistory port suffix js A Z) (N : A.Network K) (M : Z.Network K)
      (c : Cursor) (mem : ℕ → ℕ),
      Retained S h N M c mem →
      StageRows (blockLayoutStages S port suffix js n c) (blockMaxWidth S port suffix js n c)
        h.layouts mem
  | [], _, _, _, .nil _, _, _, _, _, _ => stageRows_nil 0 _
  | j :: js, n, _, _, .cons step after, N, M, c, mem, hRet => by
    obtain ⟨term, _, hLay, _, hBnd, _, hRows, _, hAfter⟩ := hRet
    let w0 : Fin (arena n j (laneBits port suffix js) (2 ^ js.headD port) c.base).motifs →
        Supply → ℕ := fun i => term.width (step.motifAt i)
    have hMem0 : ∀ (i : Fin (arena n j (laneBits port suffix js) (2 ^ js.headD port) c.base).motifs)
        (col : Fin 8),
        mem ((arena n j (laneBits port suffix js) (2 ^ js.headD port) c.base).desc +
          (arena n j (laneBits port suffix js) (2 ^ js.headD port) c.base).motifs * 4 +
          8 * i.val + col.val) = w0 i (NativeAdmission.supplyOrder col) := fun i col => by
      simpa only [Nat.mul_comm 8 i.val] using hRows.supply i col
    have hLay0 : cheaperLayout w0 = step.layout :=
      (cheaperLayout_comp_equiv step.motifAt term.width).trans hLay.symm
    have hTail := retained_stageRows S port suffix after
      (step.outputNumbering.network term.network) M
      (advance S c n j (js.headD port) (laneBits port suffix js.tail)) mem hAfter
    exact stageRows_cons w0 hMem0 (fun i e => (hBnd _ e).trans (le_max_left _ _)) hLay0
      (stageRows_mono_W hTail (le_max_right _ _))

private theorem iteration_stageRows [Field K] [DecidableEq D]
    (T : BlockTables K D) (v : T.Valid) (r shapes : ℕ) (mem : ℕ → ℕ) :
    ∀ {depth n : ℕ} {L : Level n T.degree (T.inputLanes r depth)}
      {F : Level (T.outputBases depth n) T.degree r}
      (path : BlockTables.VertexIteration T r depth L F) (N : L.Network K) (M : F.Network K)
      (c : Cursor) (raw : ℕ), IterationRetained T v r shapes mem path N M c raw →
      StageRows (iterationLayoutStages T r shapes depth n c raw)
        (iterationMaxWidth T r shapes depth n c raw) (BlockTables.layoutBits path.layouts) mem
  | 0, _, _, _, .nil _, _, _, _, _, _ => stageRows_nil 0 _
  | k + 1, n, _, _, .cons block rest, N, M, c, raw, retained => by
    let f : FrameLayout := ⟨n, T.inputLanes r k, c, raw, shapes⟩
    obtain ⟨H, chosen, head, tail⟩ := retained
    have first :=
      retained_stageRows T.grid T.port f.suffix block.shrinking N chosen.middle c mem head
    have later := iteration_stageRows T v r shapes mem rest H M (f.nextCursor T (T.nextBases n))
      (raw + f.indexWords T) tail
    exact stageRows_append (stageRows_mono_W first (le_max_left _ _))
      (stageRows_mono_W later (le_max_right _ _))

/-! ### Part 3: Shifted `DecisionRoot` preserving memory `< workBase` -/

/-- Literal bit source address inside a `workBase`-shifted `DecisionRoot` workspace. -/
def shiftedSource (workBase d : ℕ) : ℕ := workBase + DecisionRoot.source d

/-- `DecisionRoot` visit state shifted to start at `workBase`. -/
def shiftedState (T : BlockTables K D) (i t : Params) (workBase r d W : ℕ) : Visit.State :=
  let h := T.inputLanes r d
  let src := shiftedSource workBase d
  let base := src + guessBitCharge T r d h W
  let g := base + rowSize T i t * d
  let raw := g + guessSize T r d h
  let shapes := raw + indexSize T r d h
  ⟨h, r, d, DecisionRoot.cursor T.grid h (T.degrees.headD T.port) shapes g W, raw, shapes, base⟩

/-- Register count of `DecisionRoot.program T e prep shrink`. -/
abbrev decisionRegs (T : BlockTables K D) (i t : Params) (extra : ℕ) : ℕ :=
  3 + (17 + 14 + 50) + (24 + Visit.Control.regs extra + (28 + 3 + (rowSize T i t + 3)))

/-- Body initial state for a `workBase`-shifted `DecisionRoot` run. -/
def shiftedBodyState (T : BlockTables K D) (i t : Params) (extra workBase : ℕ)
    (s : Visit.State) (W : ℕ) (mem : ℕ → ℕ) :=
  NativeOrdered.banks (prepareState T extra s W workBase (shiftedSource workBase s.remaining) mem)
    (decisionState T i t s workBase mem).regs

/-- Public initial register vector for `DecisionRoot.program` shifted to `workBase`. -/
def shiftedInitRegs (T : BlockTables K D) (i t : Params) (extra workBase r k W : ℕ) :
    Fin (decisionRegs T i t extra) → ℕ :=
  let s := shiftedState T i t workBase r (k + 1) W
  (NativeOrdered.banks (DecisionRoot.rootState T s k W (fun _ => 0))
    (shiftedBodyState T i t extra workBase s W (fun _ => 0)).regs).regs

/-- Word-size envelope for a `workBase`-shifted `DecisionRoot` run. -/
def shiftedBound (T : BlockTables K D) (i t : Params) (extra workBase r k W : ℕ) : ℕ :=
  let s := shiftedState T i t workBase r (k + 1) W
  Capacity.largest (![2, Capacity.largest (fun z => (T.grid.shape z).bound), 2 ^ s.n,
    2 ^ tagBits T.degree, s.cursor.base, writerCapacity T i t s,
    tableBound T i t r s.shapes (k + 1) s.n s.cursor s.raw,
    Capacity.largest (DecisionRoot.rootState T s k W (fun _ => 0)).regs,
    Capacity.largest (prepareState T extra s W workBase (shiftedSource workBase s.remaining)
      (fun _ => 0)).regs,
    Capacity.largest (decisionState T i t s workBase (fun _ => 0)).regs] : Fin 10 → ℕ)

/-- Total tick budget of `DecisionRoot.program`. -/
def decisionClock (T : BlockTables K D) (i t : Params) (per workBase r k W : ℕ) : ℕ :=
  let s := shiftedState T i t workBase r (k + 1) W
  DecisionRoot.time T.grid s.n (T.degrees.headD T.port) + preparedClock T i t per s W

/-- Public `(wb, motifs)` stage list for a `workBase`-shifted `DecisionRoot` run. -/
def shiftedLayoutStages (T : BlockTables K D) (i t : Params) (workBase r k W : ℕ) :
    List (ℕ × ℕ) :=
  let s := shiftedState T i t workBase r (k + 1) W
  iterationLayoutStages T r s.shapes (k + 1) s.n s.cursor s.raw

/-- Supply-width upper bound for a `workBase`-shifted `DecisionRoot` run. -/
def shiftedMaxWidth (T : BlockTables K D) (i t : Params) (workBase r k W : ℕ) : ℕ :=
  let s := shiftedState T i t workBase r (k + 1) W
  iterationMaxWidth T r s.shapes (k + 1) s.n s.cursor s.raw

private theorem shifted_layout (T : BlockTables K D) (i t : Params) (workBase r d W : ℕ) :
    TapeLayout T i t (shiftedState T i t workBase r d W) W workBase (shiftedSource workBase d) :=
  ⟨by simp [shiftedSource, DecisionRoot.source, shiftedState], le_rfl, le_rfl, le_rfl⟩

private theorem shiftedInitRegs_eq (T : BlockTables K D) (i t : Params) (extra workBase r k W : ℕ)
    (mem : ℕ → ℕ) :
    let s := shiftedState T i t workBase r (k + 1) W
    (⟨shiftedInitRegs T i t extra workBase r k W, mem⟩ : Data (decisionRegs T i t extra)) =
      NativeOrdered.banks (DecisionRoot.rootState T s k W mem)
        (shiftedBodyState T i t extra workBase s W mem).regs := by
  rfl

/-- Execute `DecisionRoot.program` in a workspace starting at `workBase`, framing all memory
`< workBase` and retaining every shrinking stage's supply-width matrix on admitted tapes. -/
theorem shifted_decisionRoot_run [Field K] [DecidableEq D]
    (T : BlockTables K D) (v : T.Valid) (enc : T.Encoding)
    (e : D ≃ Fin (Fintype.card D)) {i t : Params} {extra per : ℕ}
    {prep : Code .exact (24 + Visit.Control.regs extra)}
    (generate : PrepProgram T i t extra per prep)
    {shrink : (p j : ℕ) → (js : List ℕ) → Code .exact (size i t js)}
    (machine : ∀ js, Decides i t shrink js) (workBase r k W : ℕ)
    (N : (paddedButterflyLevel (T.inputLanes_two_le v r (k + 1)
      (Nat.zero_lt_succ k)) T.degree).Network K)
    (widths : ∀ a, N.width a = paddedButterflyWidth W a) {I : Type}
    {F : I → Level (T.outputBases (k + 1) (T.inputLanes r (k + 1))) T.degree r}
    {M : (idx : I) → (F idx).Network K}
    {paths : (idx : I) → BlockTables.VertexIteration T r (k + 1) _ (F idx)}
    {decoder : SelectionDecoder (T.IterationTape r (k + 1) (T.inputLanes r (k + 1))) I}
    (decision : T.IterationDecision v r (k + 1) _ N I F M paths decoder)
    {binary : SelectionDecoder
      (BitString (guessBitCharge T r (k + 1) (T.inputLanes r (k + 1)) W)) I}
    (agree : ∀ tape, binary.read tape =
      decoder.read (((iterationBits v e r (k + 1) (T.inputLanes r (k + 1)) W).symm tape).val))
    (w : ℕ) (hWidth : stageBits T W + (k + 1) * growthBits T + 2 ≤ w)
    (hFit : Fits w (shiftedBound T i t extra workBase r k W))
    (tape : BitString (guessBitCharge T r (k + 1) (T.inputLanes r (k + 1)) W))
    (mem : ℕ → ℕ) (hMemFit : ∀ a, Fits w (mem a))
    (hTape : ∀ q, mem (shiftedSource workBase (k + 1) + q.val) = (tape q).toNat) :
    ∃ y, ExecWithin w (DecisionRoot.program T e prep shrink)
        ⟨shiftedInitRegs T i t extra workBase r k W, mem⟩ y
        (decisionClock T i t per workBase r k W) ∧
      y.regs (DecisionRoot.flag T i t extra) = (binary.read tape).isSome.toNat ∧
      (∀ a < workBase, y.mem a = mem a) ∧
      ∀ idx, binary.read tape = some idx →
        StageRows (shiftedLayoutStages T i t workBase r k W)
          (shiftedMaxWidth T i t workBase r k W)
          (BlockTables.layoutBits (paths idx).layouts) y.mem := by
  let s := shiftedState T i t workBase r (k + 1) W
  have part := Capacity.entry hFit
  have two : Fits w 2 := part 0
  obtain ⟨a, rootRun, started, keepRoot⟩ :=
    DecisionRoot.starts_at T v r k W w s.cursor.guesses s.shapes N mem widths
      (Capacity.entry (part 1)) (part 2) (part 3) (Nat.le_add_right ..) (part 4)
  have rootSmall : (DecisionRoot.rootState T s k W mem).Bounded w :=
    ⟨Capacity.entry (part 7), hMemFit⟩
  have smallPrep : (prepareState T extra s W workBase (shiftedSource workBase s.remaining)
      a.mem).Bounded w :=
    ⟨Capacity.entry (part 8), (rootRun.bounded rootSmall).2⟩
  have l := shifted_layout T i t workBase r (k + 1) W
  have bitsA (q) : a.mem (shiftedSource workBase (k + 1) + q.val) = (tape q).toNat :=
    (keepRoot _ (l.before_arrays T
      ((Nat.add_lt_add_left q.isLt _).trans_le l.literal)).1).trans (hTape q)
  have allocated : s.shapes ≤ s.cursor.base := shapes_le_cursor T.grid _ _ _ _ _
  have room := (show Fits w s.cursor.base from part 4).of_le allocated
  have lims := limits_of_layout T v enc l le_rfl allocated (part 6)
  have tbls := DecisionRoot.tables T.grid s.n (T.degrees.headD T.port) s.shapes s.cursor.guesses W
    T.degree (T.inputLanes r (k + 1))
  obtain ⟨p, prepRun, pack, rows, outPrep⟩ := generate s W workBase
    (shiftedSource workBase (k + 1)) a.mem w l hWidth room (part 5) smallPrep
  obtain ⟨initP, protTbls, readP⟩ := l.after_prepare T outPrep started tbls bitsA
  have srcEnd := l.literal.trans ((Nat.le_add_right ..).trans l.schedule)
  obtain ⟨chState, chRun, chBit, chFrame, retained⟩ :=
    charged_exec_retained T v e machine decision s.cursor s.shapes w s.shapes s.raw s.address
      workBase (shiftedSource workBase (k + 1)) tape p.mem (prepRun.bounded smallPrep).2 pack
      readP two (by omega) l.configuration srcEnd l.guesses room (schedule_from_rows T lims rows)
      l.schedule initP protTbls
  obtain ⟨bodyState, bodyRun, bodyRegs, bodyMem⟩ := NativeOrdered.followedBy_exec_right
    (regs := (decisionState T i t s workBase a.mem).regs) prepRun chRun
  obtain ⟨y, fullRun, fullRegs, fullMem⟩ := NativeOrdered.followedBy_exec_right
    (regs := (shiftedBodyState T i t extra workBase s W mem).regs) rootRun bodyRun
  have hMemEq : y.mem = chState.mem := fullMem.trans bodyMem
  refine ⟨y, ?_, ?_, ?_, ?_⟩
  · rw [shiftedInitRegs_eq]
    exact fullRun
  · rw [agree tape]
    exact (fullRegs _).trans ((bodyRegs _).trans chBit)
  · intro z hz
    have below : z < shiftedSource workBase (k + 1) :=
      hz.trans_le ((Nat.le_add_right ..).trans l.configuration)
    have address : z < s.address := below.trans_le ((Nat.le_add_right ..).trans l.literal)
    obtain ⟨low, outside⟩ := l.before_arrays T address
    exact (congrFun hMemEq z).trans ((chFrame z low outside).trans
      ((outPrep z (.inl hz) (.inl address)).trans (keepRoot z low)))
  · intro idx hidx
    rw [hMemEq]
    rw [agree tape] at hidx
    exact iteration_stageRows T v r s.shapes chState.mem _ _ _ _ _ (retained idx hidx)

end RetainedStages

/-! ### Part 4: Combined fixed-before-`n` `AdmissionAndDirectory` block -/

namespace AdmissionAndDirectory

variable {K D : Type} [Fintype D]

/-- Low scratch bank size hosting `CopyBits`, `LoadBank`, `DecisionRoot`, `LayoutScan`, and
`DirectoryPrefix`. -/
def lowSize (T : BlockTables K D) (i t : Params) (extra : ℕ) : ℕ :=
  max (decisionRegs T i t extra + 2) 17

/-- Total fixed register count of `AdmissionAndDirectory.code`. -/
def regs (T : BlockTables K D) (i t : Params) (extra : ℕ) : ℕ :=
  lowSize T i t extra + 16

def low (T : BlockTables K D) (i t : Params) (extra : ℕ)
    (r : Fin (lowSize T i t extra)) : Fin (regs T i t extra) :=
  r.castAdd 16

def hi (T : BlockTables K D) (i t : Params) (extra : ℕ)
    (j : Fin 16) : Fin (regs T i t extra) :=
  Fin.natAdd (lowSize T i t extra) j

-- High-bank parameter/output indices (fixed `Fin 16`)
abbrev pCBBase : Fin 16 := 0
abbrev pSrcAddr : Fin 16 := 1
abbrev pGLen : Fin 16 := 2
abbrev pInitTab : Fin 16 := 3
abbrev pStageTab : Fin 16 := 4
abbrev pStageCnt : Fin 16 := 5
abbrev pDirBase : Fin 16 := 6
abbrev pPayBase : Fin 16 := 7
abbrev pWidthBase : Fin 16 := 8
abbrev pStartBase : Fin 16 := 9
abbrev pECnt : Fin 16 := 10
abbrev pQReg : Fin 16 := 11
abbrev pRcReg : Fin 16 := 12
abbrev pZero : Fin 16 := 13
abbrev pOkOut : Fin 16 := 14
abbrev pLamOut : Fin 16 := 15

private def embCopy (T : BlockTables K D) (i t : Params) (extra : ℕ) :
    Fin 6 → Fin (regs T i t extra) :=
  fun r => low T i t extra ⟨r.val, by have := r.isLt; dsimp only [lowSize]; omega⟩

private def embLoad (T : BlockTables K D) (i t : Params) (extra : ℕ) :
    Fin (decisionRegs T i t extra + 2) → Fin (regs T i t extra) :=
  fun r => low T i t extra ⟨r.val, by have := r.isLt; dsimp only [lowSize]; omega⟩

private def embDec (T : BlockTables K D) (i t : Params) (extra : ℕ) :
    Fin (decisionRegs T i t extra) → Fin (regs T i t extra) :=
  fun r => low T i t extra ⟨r.val, by have := r.isLt; dsimp only [lowSize]; omega⟩

private def embScan (T : BlockTables K D) (i t : Params) (extra : ℕ) :
    Fin 17 → Fin (regs T i t extra) :=
  fun r => low T i t extra ⟨r.val, by have := r.isLt; dsimp only [lowSize]; omega⟩

private def embDir (T : BlockTables K D) (i t : Params) (extra : ℕ) :
    Fin 16 → Fin (regs T i t extra) :=
  fun r => low T i t extra ⟨r.val, by have := r.isLt; dsimp only [lowSize]; omega⟩

private theorem embCopy_inj (T : BlockTables K D) (i t : Params) (extra : ℕ) :
    Function.Injective (embCopy T i t extra) := fun _ _ h =>
  Fin.ext (by simpa [embCopy, low] using congrArg Fin.val h)

private theorem embLoad_inj (T : BlockTables K D) (i t : Params) (extra : ℕ) :
    Function.Injective (embLoad T i t extra) := fun _ _ h =>
  Fin.ext (by simpa [embLoad, low] using congrArg Fin.val h)

private theorem embDec_inj (T : BlockTables K D) (i t : Params) (extra : ℕ) :
    Function.Injective (embDec T i t extra) := fun _ _ h =>
  Fin.ext (by simpa [embDec, low] using congrArg Fin.val h)

private theorem embScan_inj (T : BlockTables K D) (i t : Params) (extra : ℕ) :
    Function.Injective (embScan T i t extra) := fun _ _ h =>
  Fin.ext (by simpa [embScan, low] using congrArg Fin.val h)

private theorem embDir_inj (T : BlockTables K D) (i t : Params) (extra : ℕ) :
    Function.Injective (embDir T i t extra) := fun _ _ h =>
  Fin.ext (by simpa [embDir, low] using congrArg Fin.val h)

private def copySetup (T : BlockTables K D) (i t : Params) (extra : ℕ) :
    Code .exact (regs T i t extra) :=
  .seq (.op (.copy (embCopy T i t extra CopyBits.src) (hi T i t extra pCBBase)))
    (.seq (.op (.copy (embCopy T i t extra CopyBits.dst) (hi T i t extra pSrcAddr)))
      (.op (.copy (embCopy T i t extra CopyBits.rem) (hi T i t extra pGLen))))

private def loadSetup (T : BlockTables K D) (i t : Params) (extra : ℕ) :
    Code .exact (regs T i t extra) :=
  .op (.copy (embLoad T i t extra ⟨decisionRegs T i t extra, by omega⟩) (hi T i t extra pInitTab))

private def scanSetup (T : BlockTables K D) (i t : Params) (extra : ℕ) :
    Code .exact (regs T i t extra) :=
  .seq (.op (.copy (embScan T i t extra LayoutScan.tabPtr) (hi T i t extra pStageTab)))
    (.op (.copy (embScan T i t extra LayoutScan.count) (hi T i t extra pStageCnt)))

private def dirSetup (T : BlockTables K D) (i t : Params) (extra : ℕ) :
    Code .exact (regs T i t extra) :=
  .seq (.op (.copy (embDir T i t extra DirectoryPrefix.dirPtr) (hi T i t extra pDirBase)))
    (.seq (.op (.copy (embDir T i t extra DirectoryPrefix.payPtr) (hi T i t extra pPayBase)))
      (.seq (.op (.copy (embDir T i t extra DirectoryPrefix.wPtr) (hi T i t extra pWidthBase)))
        (.seq (.op (.copy (embDir T i t extra DirectoryPrefix.sPtr) (hi T i t extra pStartBase)))
          (.seq (.op (.copy (embDir T i t extra DirectoryPrefix.eCnt) (hi T i t extra pECnt)))
            (.seq (.op (.copy (embDir T i t extra DirectoryPrefix.qReg) (hi T i t extra pQReg)))
              (.op (.copy (embDir T i t extra DirectoryPrefix.rcReg)
                (hi T i t extra pRcReg))))))))

private def admitBranch (T : BlockTables K D) (i t : Params) (extra : ℕ) :
    Code .exact (regs T i t extra) :=
  .seq (scanSetup T i t extra)
    (.seq (LayoutScan.code.rename (embScan T i t extra))
      (.seq (.op (.copy (hi T i t extra pLamOut) (embScan T i t extra LayoutScan.lamAcc)))
        (.seq (dirSetup T i t extra)
          (.seq (DirectoryPrefix.code.rename (embDir T i t extra))
            (.op (.copy (hi T i t extra pOkOut) (embDir T i t extra DirectoryPrefix.ok)))))))

private def rejectBranch (T : BlockTables K D) (i t : Params) (extra : ℕ) :
    Code .exact (regs T i t extra) :=
  .seq (.op (.const (hi T i t extra pOkOut) 0)) (.op (.const (hi T i t extra pLamOut) 0))

/-- Fixed-before-`n` WordRAM program performing public admission (`DecisionRoot.program`),
layout extraction (`LayoutScan.code`), and directory prefix validation (`DirectoryPrefix.code`). -/
def code (T : BlockTables K D) (e : D ≃ Fin (Fintype.card D)) {i t : Params} {extra : ℕ}
    (prep : Code .exact (24 + Visit.Control.regs extra))
    (shrink : (p j : ℕ) → (js : List ℕ) → Code .exact (size i t js)) :
    Code .exact (regs T i t extra) :=
  .seq (copySetup T i t extra)
    (.seq (CopyBits.code.rename (embCopy T i t extra))
      (.seq (loadSetup T i t extra)
        (.seq ((LoadBank.code (decisionRegs T i t extra)).rename (embLoad T i t extra))
          (.seq ((DecisionRoot.program T e prep shrink).rename (embDec T i t extra))
            (.seq (.op (.const (hi T i t extra pZero) 0))
              (.branch (.lt (hi T i t extra pZero)
                  (embDec T i t extra (DecisionRoot.flag T i t extra)))
                (admitBranch T i t extra) (rejectBranch T i t extra)))))))

/-- Total tick budget for `AdmissionAndDirectory.code`. -/
def ticks (T : BlockTables K D) (i t : Params) (extra per workBase r k W E qDir Rc : ℕ) : ℕ :=
  let G := guessBitCharge T r (k + 1) (T.inputLanes r (k + 1)) W
  let stages := shiftedLayoutStages T i t workBase r k W
  CopyBits.ticks G + LoadBank.ticks (decisionRegs T i t extra) +
    decisionClock T i t per workBase r k W +
    LayoutScan.ticks (stages.map Prod.snd) + DirectoryPrefix.ticks E qDir Rc + 20

private theorem extend_hi_eq {T : BlockTables K D} {i t : Params} {extra m : ℕ}
    (emb : Fin m → Fin (regs T i t extra))
    (hLow : ∀ r, (emb r).val < lowSize T i t extra)
    (sub : Data m) (outer : Data (regs T i t extra)) (j : Fin 16) :
    (sub.extend emb outer).regs (hi T i t extra j) = outer.regs (hi T i t extra j) :=
  Data.extend_regs_of_forall_ne sub outer _ fun r =>
    Fin.ne_of_val_ne ((hLow r).trans_le (Nat.le_add_right _ j.val)).ne

private theorem hi_ne_emb {T : BlockTables K D} {i t : Params} {extra m : ℕ}
    (emb : Fin m → Fin (regs T i t extra))
    (hLow : ∀ r, (emb r).val < lowSize T i t extra) (r : Fin m) (j : Fin 16) :
    hi T i t extra j ≠ emb r :=
  Fin.ne_of_val_ne ((hLow r).trans_le (Nat.le_add_right _ j.val)).ne'

private theorem hi_ne_of_ne {T : BlockTables K D} {i t : Params} {extra : ℕ}
    {j₁ j₂ : Fin 16} (hne : j₁ ≠ j₂) : hi T i t extra j₁ ≠ hi T i t extra j₂ :=
  (Fin.natAdd_injective 16 (lowSize T i t extra)).ne hne

private theorem two_mul_lt_add_le {a m n b : ℕ} (h1 : m < n) (h2 : a + 2 * n ≤ b) :
    a + 2 * m < b ∧ a + 2 * m + 1 < b := by omega

private theorem dir_cell_lt_work {cBBase G E qDir Rc workBase idx j : ℕ}
    (h1 : idx < E) (h2 : j < qDir) (h3 : cBBase + G + E * qDir + Rc ≤ workBase) :
    cBBase + G + (idx * qDir + j) < workBase := by
  have hle := Nat.mul_le_mul_right qDir (Nat.succ_le_of_lt h1)
  rw [Nat.succ_mul] at hle
  omega

private theorem pay_cell_lt_work {cBBase G E qDir Rc workBase q : ℕ}
    (h1 : q < Rc) (h2 : cBBase + G + E * qDir + Rc ≤ workBase) :
    cBBase + G + E * qDir + q < workBase := by omega

private theorem admit_clock_le (a b : ℕ) : 2 + (a + (1 + (7 + (b + 1)))) ≤ a + b + 11 := by omega

private theorem branch_clock_le (a b : ℕ) : a + b + 11 + 1 ≤ a + b + 15 := by omega

private theorem full_clock_le (c l d s dr : ℕ) :
    3 + (c + (1 + (l + (d + (1 + (s + dr + 15)))))) ≤ c + l + d + s + dr + 20 := by omega

private theorem scanSetup_exec {T : BlockTables K D} {i t : Params} {extra w : ℕ}
    (z : Data (regs T i t extra)) :
    ∃ zS, ExecWithin w (scanSetup T i t extra) z zS 2 ∧ zS.mem = z.mem ∧
      zS.regs (embScan T i t extra LayoutScan.tabPtr) = z.regs (hi T i t extra pStageTab) ∧
      zS.regs (embScan T i t extra LayoutScan.count) = z.regs (hi T i t extra pStageCnt) ∧
      ∀ j : Fin 16, zS.regs (hi T i t extra j) = z.regs (hi T i t extra j) := by
  have hLowS : ∀ q : Fin 17, (embScan T i t extra q).val < lowSize T i t extra := fun q => by
    have := q.isLt; simp only [embScan, low, Fin.val_castAdd, lowSize]; omega
  wram_exec [scanSetup]
  wram_simp (disch := first
    | exact hi_ne_emb _ hLowS _ _
    | apply (embScan_inj T i t extra).ne; decide) [forall_const]

private theorem dirSetup_exec {T : BlockTables K D} {i t : Params} {extra w : ℕ}
    (z : Data (regs T i t extra)) :
    ∃ d, ExecWithin w (dirSetup T i t extra) z d 7 ∧ d.mem = z.mem ∧
      d.regs (embDir T i t extra DirectoryPrefix.dirPtr) = z.regs (hi T i t extra pDirBase) ∧
      d.regs (embDir T i t extra DirectoryPrefix.payPtr) = z.regs (hi T i t extra pPayBase) ∧
      d.regs (embDir T i t extra DirectoryPrefix.wPtr) = z.regs (hi T i t extra pWidthBase) ∧
      d.regs (embDir T i t extra DirectoryPrefix.sPtr) = z.regs (hi T i t extra pStartBase) ∧
      d.regs (embDir T i t extra DirectoryPrefix.eCnt) = z.regs (hi T i t extra pECnt) ∧
      d.regs (embDir T i t extra DirectoryPrefix.qReg) = z.regs (hi T i t extra pQReg) ∧
      d.regs (embDir T i t extra DirectoryPrefix.rcReg) = z.regs (hi T i t extra pRcReg) ∧
      ∀ j : Fin 16, d.regs (hi T i t extra j) = z.regs (hi T i t extra j) := by
  have hLowDir : ∀ q : Fin 16, (embDir T i t extra q).val < lowSize T i t extra := fun q => by
    have := q.isLt; simp only [embDir, low, Fin.val_castAdd, lowSize]; omega
  wram_exec [dirSetup]
  wram_simp (disch := first
    | exact hi_ne_emb _ hLowDir _ _
    | apply (embDir_inj T i t extra).ne; decide) [forall_const]

private theorem admitBranch_exec {T : BlockTables K D} {i t : Params} {extra : ℕ}
    {outB deg r qDir Rc : ℕ} (stages : List (ℕ × ℕ)) (Wmax : ℕ) (expected : List Bool)
    (dir : DirectoryTape.Rec outB deg r qDir Rc)
    (stageTab dirBase payBase widthBase startBase workBase w : ℕ)
    (z : Data (regs T i t extra))
    (hStageTab : z.regs (hi T i t extra pStageTab) = stageTab)
    (hStageCnt : z.regs (hi T i t extra pStageCnt) = stages.length)
    (hDirBase : z.regs (hi T i t extra pDirBase) = dirBase)
    (hPayBase : z.regs (hi T i t extra pPayBase) = payBase)
    (hWidthBase : z.regs (hi T i t extra pWidthBase) = widthBase)
    (hStartBase : z.regs (hi T i t extra pStartBase) = startBase)
    (hECnt : z.regs (hi T i t extra pECnt) = outB * deg * 2 ^ r)
    (hQReg : z.regs (hi T i t extra pQReg) = qDir)
    (hRcReg : z.regs (hi T i t extra pRcReg) = Rc)
    (hStageRows : StageRows stages Wmax expected z.mem)
    (hStageMem : ∀ m : Fin stages.length,
      z.mem (stageTab + 2 * m.val) = stages[m.val].1 ∧
      z.mem (stageTab + 2 * m.val + 1) = stages[m.val].2)
    (hDirMem : ∀ (a : Arc outB deg r) (j : Fin qDir),
      z.mem (dirBase + ((arcNumber outB deg r a).val * qDir + j.val)) = (dir.1 a j).toNat)
    (hPayMem : ∀ q : Fin Rc, z.mem (payBase + q.val) = (dir.2 q).toNat)
    (hFitStageTab : Fits w (stageTab + 2 * stages.length))
    (hFitStages : ∀ m : Fin stages.length,
      Fits w (stages[m.val].1 + 8 * stages[m.val].2) ∧
      Fits w (stages[m.val].2 * (41 * Wmax ^ 2)))
    (hFit20 : Fits w 20)
    (hFitLamPow : Fits w (2 ^ stages.length))
    (hFitQPow : Fits w (2 ^ qDir))
    (hFitDir : Fits w (dirBase + outB * deg * 2 ^ r * qDir))
    (hFitPay : Fits w (payBase + Rc))
    (hFitW : Fits w (widthBase + outB * deg * 2 ^ r))
    (hFitS : Fits w (startBase + outB * deg * 2 ^ r))
    (hFitTot : Fits w (outB * deg * 2 ^ r * 2 ^ qDir))
    (hFitRc : Fits w Rc)
    (hDisjDirW : dirBase + outB * deg * 2 ^ r * qDir ≤ widthBase ∨
      widthBase + outB * deg * 2 ^ r ≤ dirBase)
    (hDisjDirS : dirBase + outB * deg * 2 ^ r * qDir ≤ startBase ∨
      startBase + outB * deg * 2 ^ r ≤ dirBase)
    (hDisjPayW : payBase + Rc ≤ widthBase ∨ widthBase + outB * deg * 2 ^ r ≤ payBase)
    (hDisjPayS : payBase + Rc ≤ startBase ∨ startBase + outB * deg * 2 ^ r ≤ payBase)
    (hDisjWS : widthBase + outB * deg * 2 ^ r ≤ startBase ∨
      startBase + outB * deg * 2 ^ r ≤ widthBase) :
    let E := outB * deg * 2 ^ r
    ∃ y, ExecWithin w (admitBranch T i t extra) z y
        (LayoutScan.ticks (stages.map Prod.snd) + DirectoryPrefix.ticks E qDir Rc + 11) ∧
      y.regs (hi T i t extra pOkOut) = (decide (DirectoryTape.PubOK dir)).toNat ∧
      y.regs (hi T i t extra pLamOut) = BitString.lsbValue expected ∧
      (∀ q : Fin E, y.mem (widthBase + q.val) =
        DirectoryTape.width dir ((arcNumber outB deg r).symm q)) ∧
      (∀ q : Fin E, y.mem (startBase + q.val) =
        DirectoryTape.start dir ((arcNumber outB deg r).symm q)) ∧
      (∀ a < workBase, (a < widthBase ∨ widthBase + E ≤ a) →
        (a < startBase ∨ startBase + E ≤ a) → y.mem a = z.mem a) := by
  intro E
  have hLowS : ∀ q : Fin 17, (embScan T i t extra q).val < lowSize T i t extra := fun q => by
    have := q.isLt; simp only [embScan, low, Fin.val_castAdd, lowSize]; omega
  obtain ⟨zS, hRunSS, hmSS, hTabRaw, hCntRaw, hHiSS⟩ := scanSetup_exec (w := w) z
  obtain ⟨wStage, hWMem, hWBnd, hWLay⟩ := hStageRows
  have hmSS' : (zS.comap (embScan T i t extra)).mem = z.mem := hmSS
  obtain ⟨z7Low, hRunScanLow, hm7Low, hLam7⟩ := LayoutScan.exec stageTab stages wStage Wmax
    (zS.comap (embScan T i t extra)) (hTabRaw.trans hStageTab) (hCntRaw.trans hStageCnt)
    (fun m => by rw [hmSS']; exact hStageMem m)
    (fun m q col => by rw [hmSS']; exact hWMem m q col)
    hWBnd hFitStageTab hFitStages hFit20 hFitLamPow
  set z7 := z7Low.extend (embScan T i t extra) zS
  have hRunScan : ExecWithin w (LayoutScan.code.rename (embScan T i t extra)) zS z7
      (LayoutScan.ticks (stages.map Prod.snd)) := hRunScanLow.rename (embScan_inj T i t extra)
  have hm7 : z7.mem = z.mem := hm7Low.trans hmSS
  have hLam7' : z7.regs (embScan T i t extra LayoutScan.lamAcc) = BitString.lsbValue expected := by
    rw [Data.extend_regs_of_eq (embScan_inj T i t extra) z7Low zS _ _ rfl, hLam7, hWLay]
  have hHi7 : ∀ j : Fin 16, z7.regs (hi T i t extra j) = z.regs (hi T i t extra j) := fun j =>
    (extend_hi_eq (embScan T i t extra) hLowS z7Low zS j).trans (hHiSS j)
  set z8 := z7.set (hi T i t extra pLamOut) (z7.regs (embScan T i t extra LayoutScan.lamAcc))
  have hRunLamCopy : ExecWithin w
      (Code.op (B := .exact)
        (.copy (hi T i t extra pLamOut) (embScan T i t extra LayoutScan.lamAcc))) z7 z8 1 :=
    ExecWithin.copy
  have hHi8 : ∀ j : Fin 16, j ≠ pLamOut →
      z8.regs (hi T i t extra j) = z.regs (hi T i t extra j) := fun j hj => by
    simp only [z8, Data.set, Function.update_of_ne (hi_ne_of_ne hj), hHi7 j]
  have hLam8 : z8.regs (hi T i t extra pLamOut) = BitString.lsbValue expected := by
    simp only [z8, Data.set, Function.update_self, hLam7']
  have hLowDir : ∀ q : Fin 16, (embDir T i t extra q).val < lowSize T i t extra := fun q => by
    have := q.isLt; simp only [embDir, low, Fin.val_castAdd, lowSize]; omega
  obtain ⟨d7, hRunDS, hmDS, hDDirR, hDPayR, hDWR, hDSR, hDER, hDQR, hDRcR, hHiDS⟩ :=
    dirSetup_exec (w := w) z8
  have hmD7 : (d7.comap (embDir T i t extra)).mem = z.mem := hmDS.trans hm7
  obtain ⟨z9Low, hRunDirLow, hOk9, hW9, hS9, hFr9⟩ := DirectoryPrefix.exec dir dirBase payBase
    widthBase startBase (d7.comap (embDir T i t extra))
    (hDDirR.trans ((hHi8 pDirBase (by decide)).trans hDirBase))
    (hDPayR.trans ((hHi8 pPayBase (by decide)).trans hPayBase))
    (hDWR.trans ((hHi8 pWidthBase (by decide)).trans hWidthBase))
    (hDSR.trans ((hHi8 pStartBase (by decide)).trans hStartBase))
    (hDER.trans ((hHi8 pECnt (by decide)).trans hECnt))
    (hDQR.trans ((hHi8 pQReg (by decide)).trans hQReg))
    (hDRcR.trans ((hHi8 pRcReg (by decide)).trans hRcReg))
    (fun a j => by rw [hmD7]; exact hDirMem a j)
    (fun q => by rw [hmD7]; exact hPayMem q)
    hFitQPow hFitDir hFitPay hFitW hFitS hFitTot hFitRc
    hDisjDirW hDisjDirS hDisjPayW hDisjPayS hDisjWS
  set z9 := z9Low.extend (embDir T i t extra) d7
  have hRunDir : ExecWithin w (DirectoryPrefix.code.rename (embDir T i t extra)) d7 z9
      (DirectoryPrefix.ticks E qDir Rc) := hRunDirLow.rename (embDir_inj T i t extra)
  have hLam9 : z9.regs (hi T i t extra pLamOut) = BitString.lsbValue expected :=
    (extend_hi_eq (embDir T i t extra) hLowDir z9Low d7 pLamOut).trans
      ((hHiDS pLamOut).trans hLam8)
  have hOk9' : z9.regs (embDir T i t extra DirectoryPrefix.ok) =
      (decide (DirectoryTape.PubOK dir)).toNat :=
    (Data.extend_regs_of_eq (embDir_inj T i t extra) z9Low d7 _ _ rfl).trans hOk9
  set z10 := z9.set (hi T i t extra pOkOut) (z9.regs (embDir T i t extra DirectoryPrefix.ok))
  have hRunOkCopy : ExecWithin w
      (Code.op (B := .exact)
        (.copy (hi T i t extra pOkOut) (embDir T i t extra DirectoryPrefix.ok))) z9 z10 1 :=
    ExecWithin.copy
  refine ⟨z10,
    (hRunSS.seq (hRunScan.seq (hRunLamCopy.seq (hRunDS.seq (hRunDir.seq hRunOkCopy))))).mono
      (admit_clock_le _ _),
    by simp only [z10, Data.set, Function.update_self, hOk9'],
    by simp only [z10, Data.set,
      Function.update_of_ne (hi_ne_of_ne (show pLamOut ≠ pOkOut by decide)), hLam9],
    hW9, hS9, fun a _ haW haS => (hFr9 a haW haS).trans (by rw [hmD7])⟩

/-- Full specification of `AdmissionAndDirectory.code`: runs `CopyBits`, `LoadBank`,
`DecisionRoot.program`, and (on admission) `LayoutScan` and `DirectoryPrefix`, returning
`admit ∧ PubOK dir`, `BitString.lsbValue (layoutBits lam)`, and the populated `widthArr` and
`startArr` tables while framing all memory `< workBase` outside `widthArr` and `startArr`. -/
theorem exec [Field K] [DecidableEq D] (T : BlockTables K D) (v : T.Valid) (enc : T.Encoding)
    (e : D ≃ Fin (Fintype.card D)) {i t : Params} {extra per : ℕ}
    {prep : Code .exact (24 + Visit.Control.regs extra)}
    (generate : PrepProgram T i t extra per prep)
    {shrink : (p j : ℕ) → (js : List ℕ) → Code .exact (size i t js)}
    (machine : ∀ js, Decides i t shrink js)
    (workBase r k W outB deg qDir Rc : ℕ)
    (N : (paddedButterflyLevel (T.inputLanes_two_le v r (k + 1)
      (Nat.zero_lt_succ k)) T.degree).Network K)
    (widths : ∀ a, N.width a = paddedButterflyWidth W a) {I : Type}
    {F : I → Level (T.outputBases (k + 1) (T.inputLanes r (k + 1))) T.degree r}
    {M : (idx : I) → (F idx).Network K}
    {paths : (idx : I) → BlockTables.VertexIteration T r (k + 1) _ (F idx)}
    {decoder : SelectionDecoder (T.IterationTape r (k + 1) (T.inputLanes r (k + 1))) I}
    (decision : T.IterationDecision v r (k + 1) _ N I F M paths decoder)
    {binary : SelectionDecoder
      (BitString (guessBitCharge T r (k + 1) (T.inputLanes r (k + 1)) W)) I}
    (agree : ∀ tape, binary.read tape =
      decoder.read (((iterationBits v e r (k + 1) (T.inputLanes r (k + 1)) W).symm tape).val))
    (cAdmit : BitString (guessBitCharge T r (k + 1) (T.inputLanes r (k + 1)) W))
    (dir : DirectoryTape.Rec outB deg r qDir Rc)
    (cBBase initTab stageTab widthBase startBase w : ℕ)
    (x : Data (regs T i t extra))
    (hCB : x.regs (hi T i t extra pCBBase) = cBBase)
    (hSrc : x.regs (hi T i t extra pSrcAddr) = shiftedSource workBase (k + 1))
    (hGLen : x.regs (hi T i t extra pGLen) =
      guessBitCharge T r (k + 1) (T.inputLanes r (k + 1)) W)
    (hInitTab : x.regs (hi T i t extra pInitTab) = initTab)
    (hStageTab : x.regs (hi T i t extra pStageTab) = stageTab)
    (hStageCnt : x.regs (hi T i t extra pStageCnt) = (k + 1) * T.degrees.length)
    (hDirBase : x.regs (hi T i t extra pDirBase) =
      cBBase + guessBitCharge T r (k + 1) (T.inputLanes r (k + 1)) W)
    (hPayBase : x.regs (hi T i t extra pPayBase) =
      cBBase + guessBitCharge T r (k + 1) (T.inputLanes r (k + 1)) W +
        outB * deg * 2 ^ r * qDir)
    (hWidthBase : x.regs (hi T i t extra pWidthBase) = widthBase)
    (hStartBase : x.regs (hi T i t extra pStartBase) = startBase)
    (hECnt : x.regs (hi T i t extra pECnt) = outB * deg * 2 ^ r)
    (hQReg : x.regs (hi T i t extra pQReg) = qDir)
    (hRcReg : x.regs (hi T i t extra pRcReg) = Rc)
    -- Memory contents below `workBase`
    (hAdmitMem : ∀ q : Fin (guessBitCharge T r (k + 1) (T.inputLanes r (k + 1)) W),
      x.mem (cBBase + q.val) = (cAdmit q).toNat)
    (hDirMem : ∀ (a : Arc outB deg r) (j : Fin qDir),
      x.mem (cBBase + guessBitCharge T r (k + 1) (T.inputLanes r (k + 1)) W +
        ((arcNumber outB deg r a).val * qDir + j.val)) = (dir.1 a j).toNat)
    (hPayMem : ∀ q : Fin Rc,
      x.mem (cBBase + guessBitCharge T r (k + 1) (T.inputLanes r (k + 1)) W +
        outB * deg * 2 ^ r * qDir + q.val) = (dir.2 q).toNat)
    (hInitMem : ∀ j : Fin (decisionRegs T i t extra),
      x.mem (initTab + j.val) = shiftedInitRegs T i t extra workBase r k W j)
    (hStageMem : let stages := shiftedLayoutStages T i t workBase r k W
      ∀ m : Fin stages.length,
        x.mem (stageTab + 2 * m.val) = stages[m.val].1 ∧
        x.mem (stageTab + 2 * m.val + 1) = stages[m.val].2)
    -- Separation below `workBase`
    (hCBEnd : cBBase + guessBitCharge T r (k + 1) (T.inputLanes r (k + 1)) W +
      outB * deg * 2 ^ r * qDir + Rc ≤ workBase)
    (hInitEnd : initTab + decisionRegs T i t extra ≤ workBase)
    (hStageEnd : stageTab + 2 * ((k + 1) * T.degrees.length) ≤ workBase)
    (hWEnd : widthBase + outB * deg * 2 ^ r ≤ workBase)
    (hSEnd : startBase + outB * deg * 2 ^ r ≤ workBase)
    (hDisjDirW : cBBase + guessBitCharge T r (k + 1) (T.inputLanes r (k + 1)) W +
        outB * deg * 2 ^ r * qDir ≤ widthBase ∨
      widthBase + outB * deg * 2 ^ r ≤
        cBBase + guessBitCharge T r (k + 1) (T.inputLanes r (k + 1)) W)
    (hDisjDirS : cBBase + guessBitCharge T r (k + 1) (T.inputLanes r (k + 1)) W +
        outB * deg * 2 ^ r * qDir ≤ startBase ∨
      startBase + outB * deg * 2 ^ r ≤
        cBBase + guessBitCharge T r (k + 1) (T.inputLanes r (k + 1)) W)
    (hDisjPayW : cBBase + guessBitCharge T r (k + 1) (T.inputLanes r (k + 1)) W +
        outB * deg * 2 ^ r * qDir + Rc ≤ widthBase ∨
      widthBase + outB * deg * 2 ^ r ≤
        cBBase + guessBitCharge T r (k + 1) (T.inputLanes r (k + 1)) W +
          outB * deg * 2 ^ r * qDir)
    (hDisjPayS : cBBase + guessBitCharge T r (k + 1) (T.inputLanes r (k + 1)) W +
        outB * deg * 2 ^ r * qDir + Rc ≤ startBase ∨
      startBase + outB * deg * 2 ^ r ≤
        cBBase + guessBitCharge T r (k + 1) (T.inputLanes r (k + 1)) W +
          outB * deg * 2 ^ r * qDir)
    (hDisjWS : widthBase + outB * deg * 2 ^ r ≤ startBase ∨
      startBase + outB * deg * 2 ^ r ≤ widthBase)
    -- Word-size bounds
    (hMemFit : ∀ a, Fits w (x.mem a))
    (hWidth : stageBits T W + (k + 1) * growthBits T + 2 ≤ w)
    (hFitDec : Fits w (shiftedBound T i t extra workBase r k W))
    (hFitSrcEnd : Fits w (shiftedSource workBase (k + 1) +
      guessBitCharge T r (k + 1) (T.inputLanes r (k + 1)) W))
    (hFit20 : Fits w 20)
    (hFitStages : let stages := shiftedLayoutStages T i t workBase r k W
      let Wmax := shiftedMaxWidth T i t workBase r k W
      ∀ m : Fin stages.length,
        Fits w (stages[m.val].1 + 8 * stages[m.val].2) ∧
        Fits w (stages[m.val].2 * (41 * Wmax ^ 2)))
    (hFitLamPow : Fits w (2 ^ ((k + 1) * T.degrees.length)))
    (hFitQPow : Fits w (2 ^ qDir))
    (hFitTot : Fits w (outB * deg * 2 ^ r * 2 ^ qDir))
    (hFitRc : Fits w Rc) :
    let E := outB * deg * 2 ^ r
    ∃ y, ExecWithin w (code T e prep shrink) x y
        (ticks T i t extra per workBase r k W E qDir Rc) ∧
      y.regs (hi T i t extra pOkOut) =
        (decide ((binary.read cAdmit).isSome ∧ DirectoryTape.PubOK dir)).toNat ∧
      (∀ idx, binary.read cAdmit = some idx →
        y.regs (hi T i t extra pLamOut) =
          BitString.lsbValue (BlockTables.layoutBits (paths idx).layouts) ∧
        (∀ q : Fin E, y.mem (widthBase + q.val) =
          DirectoryTape.width dir ((arcNumber outB deg r).symm q)) ∧
        (∀ q : Fin E, y.mem (startBase + q.val) =
          DirectoryTape.start dir ((arcNumber outB deg r).symm q))) ∧
      (∀ a < workBase, (a < widthBase ∨ widthBase + E ≤ a) →
        (a < startBase ∨ startBase + E ≤ a) → y.mem a = x.mem a) := by
  intro E
  let G := guessBitCharge T r (k + 1) (T.inputLanes r (k + 1)) W
  let stages := shiftedLayoutStages T i t workBase r k W
  let Wmax := shiftedMaxWidth T i t workBase r k W
  have h1 : Fits w 1 := hFit20.of_le (by decide)
  have h0 : Fits w 0 := h1.of_le (by decide)
  have hFitWork : Fits w workBase :=
    hFitSrcEnd.of_le (by dsimp only [shiftedSource, DecisionRoot.source]; omega)
  -- Phase 1: `copySetup` + `CopyBits.code`
  have hCopySetup : ∃ z1, ExecWithin w (copySetup T i t extra) x z1 3 ∧
      z1.mem = x.mem ∧
      z1.regs (embCopy T i t extra CopyBits.src) = cBBase ∧
      z1.regs (embCopy T i t extra CopyBits.dst) = shiftedSource workBase (k + 1) ∧
      z1.regs (embCopy T i t extra CopyBits.rem) = G ∧
      ∀ j : Fin 16, z1.regs (hi T i t extra j) = x.regs (hi T i t extra j) := by
    have hLowC : ∀ q : Fin 6, (embCopy T i t extra q).val < lowSize T i t extra := fun q => by
      have := q.isLt; simp only [embCopy, low, Fin.val_castAdd, lowSize]; omega
    wram_exec [copySetup]
    wram_simp (disch := first
      | exact hi_ne_emb _ hLowC _ _
      | apply (embCopy_inj T i t extra).ne; decide) [hCB, hSrc, hGLen, G, forall_const]
  obtain ⟨z1, hRunCS, hm1, hCsrc, hCdst, hCrem, hHi1⟩ := hCopySetup
  have hDisjCB : cBBase + G ≤ shiftedSource workBase (k + 1) ∨
      shiftedSource workBase (k + 1) + G ≤ cBBase :=
    Or.inl (by dsimp only [shiftedSource, DecisionRoot.source]; omega)
  obtain ⟨z2Low, hRunCLow, hCopied, hCFrame⟩ :=
    CopyBits.exec cBBase (shiftedSource workBase (k + 1)) G (z1.comap (embCopy T i t extra))
      hCsrc hCdst hCrem (hFitWork.of_le (by omega)) hFitSrcEnd hDisjCB h1
  set z2 := z2Low.extend (embCopy T i t extra) z1
  have hRunC : ExecWithin w (CopyBits.code.rename (embCopy T i t extra)) z1 z2 (CopyBits.ticks G) :=
    hRunCLow.rename (embCopy_inj T i t extra)
  have hHi2 : ∀ j : Fin 16, z2.regs (hi T i t extra j) = x.regs (hi T i t extra j) := fun j =>
    (extend_hi_eq (embCopy T i t extra) (fun q => by
      have := q.isLt; simp only [embCopy, low, Fin.val_castAdd, lowSize]; omega)
      z2Low z1 j).trans (hHi1 j)
  have hMem2Low : ∀ a < workBase, z2.mem a = x.mem a := fun a ha => by
    have hlt : a < shiftedSource workBase (k + 1) := by
      dsimp only [shiftedSource, DecisionRoot.source]; omega
    exact (hCFrame a (Or.inl hlt)).trans (congrFun hm1 a)
  have hMem2Tape : ∀ q : Fin G,
      z2.mem (shiftedSource workBase (k + 1) + q.val) = (cAdmit q).toNat :=
    fun q => by
      calc z2.mem (shiftedSource workBase (k + 1) + q.val)
          = z1.mem (cBBase + q.val) := hCopied q.val q.isLt
        _ = x.mem (cBBase + q.val) := congrFun hm1 _
        _ = (cAdmit q).toNat := hAdmitMem q
  have hMem2Fit : ∀ a, Fits w (z2.mem a) := fun a => by
    by_cases hIn : shiftedSource workBase (k + 1) ≤ a ∧
        a < shiftedSource workBase (k + 1) + G
    · have hi : a - shiftedSource workBase (k + 1) < G := by omega
      have ha : shiftedSource workBase (k + 1) + (a - shiftedSource workBase (k + 1)) = a := by
        omega
      rw [← ha, hMem2Tape ⟨a - shiftedSource workBase (k + 1), hi⟩]
      exact h1.of_le (Bool.toNat_le _)
    · have hEq : z2.mem a = x.mem a := (hCFrame a (by omega)).trans (congrFun hm1 a)
      rw [hEq]
      exact hMemFit a
  -- Phase 2: `loadSetup` + `LoadBank.code`
  have hLowL : ∀ q : Fin (decisionRegs T i t extra + 2),
      (embLoad T i t extra q).val < lowSize T i t extra := fun q => by
    have := q.isLt; simp only [embLoad, low, Fin.val_castAdd, lowSize]; omega
  set z3 := z2.set (embLoad T i t extra ⟨decisionRegs T i t extra, by omega⟩)
    (z2.regs (hi T i t extra pInitTab))
  have hRunLS : ExecWithin w (loadSetup T i t extra) z2 z3 1 := ExecWithin.copy
  have hHi3 : ∀ j : Fin 16, z3.regs (hi T i t extra j) = x.regs (hi T i t extra j) := fun j => by
    simp [z3, Data.set, Function.update_of_ne (hi_ne_emb _ hLowL _ _), hHi2 j]
  have hPtr3 : (z3.comap (embLoad T i t extra)).regs ⟨decisionRegs T i t extra, by omega⟩ =
      initTab := by
    rw [Data.comap_regs]
    simp only [z3, Data.set_regs_self, hHi2 pInitTab, hInitTab]
  obtain ⟨z4Low, hRunLLow, hm4Low, hLoaded⟩ := LoadBank.exec initTab
    (z3.comap (embLoad T i t extra)) hPtr3 (hFitWork.of_le hInitEnd) h1
  set z4 := z4Low.extend (embLoad T i t extra) z3
  have hRunL : ExecWithin w ((LoadBank.code (decisionRegs T i t extra)).rename
      (embLoad T i t extra)) z3 z4 (LoadBank.ticks (decisionRegs T i t extra)) :=
    hRunLLow.rename (embLoad_inj T i t extra)
  have hm4 : z4.mem = z2.mem := (Data.extend_mem _ _ _).trans (hm4Low.trans (Data.comap_mem _))
  have hHi4 : ∀ j : Fin 16, z4.regs (hi T i t extra j) = x.regs (hi T i t extra j) := fun j =>
    (extend_hi_eq (embLoad T i t extra) hLowL z4Low z3 j).trans (hHi3 j)
  have hComapDec : z4.comap (embDec T i t extra) =
      ⟨shiftedInitRegs T i t extra workBase r k W, z2.mem⟩ := by
    cases h : z4.comap (embDec T i t extra) with
    | mk regsD memD =>
      have hmD : memD = z2.mem := by
        have := congrArg Data.mem h; simpa [Data.comap, hm4] using this.symm
      have hrD : regsD = shiftedInitRegs T i t extra workBase r k W := by
        funext j
        have hj := congrFun (congrArg Data.regs h) j
        have hEqEmb : embDec T i t extra j = embLoad T i t extra (j.castAdd 2) :=
          Fin.ext (by simp only [embDec, embLoad, low, Fin.val_castAdd])
        have hstep : z4.regs (embDec T i t extra j) =
            z4Low.regs (j.castAdd 2) := by
          rw [hEqEmb]
          exact Data.extend_regs_of_eq (embLoad_inj T i t extra) z4Low z3 _ _ rfl
        have hLoadJ := hLoaded j
        have hlt : initTab + j.val < workBase := by have := j.isLt; omega
        calc regsD j = z4.regs (embDec T i t extra j) := hj.symm
          _ = z4Low.regs (j.castAdd 2) := hstep
          _ = z2.mem (initTab + j.val) := hLoadJ
          _ = x.mem (initTab + j.val) := hMem2Low _ hlt
          _ = shiftedInitRegs T i t extra workBase r k W j := hInitMem j
      subst hmD hrD; rfl
  -- Phase 3: `DecisionRoot.program`
  obtain ⟨z5Low, hRunDLow, hVerdict, hDecKeep, hDecRows⟩ := shifted_decisionRoot_run T v enc e
    generate machine workBase r k W N widths decision agree w hWidth hFitDec cAdmit z2.mem
    hMem2Fit hMem2Tape
  have ⟨z5, hRunD, hm5, hHi5, hFlag5⟩ : ∃ z5,
      ExecWithin w ((DecisionRoot.program T e prep shrink).rename (embDec T i t extra)) z4 z5
        (decisionClock T i t per workBase r k W) ∧
      z5.mem = z5Low.mem ∧
      (∀ j : Fin 16, z5.regs (hi T i t extra j) = x.regs (hi T i t extra j)) ∧
      z5.regs (embDec T i t extra (DecisionRoot.flag T i t extra)) =
        (binary.read cAdmit).isSome.toNat := by
    have hLowD : ∀ q : Fin (decisionRegs T i t extra),
        (embDec T i t extra q).val < lowSize T i t extra := fun q => by
      have := q.isLt; simp only [embDec, low, Fin.val_castAdd, lowSize]; omega
    rw [← hComapDec] at hRunDLow
    exact ⟨z5Low.extend (embDec T i t extra) z4, hRunDLow.rename (embDec_inj T i t extra),
      Data.extend_mem _ _ _,
      fun j => (extend_hi_eq (embDec T i t extra) hLowD z5Low z4 j).trans (hHi4 j),
      (Data.extend_regs_of_eq (embDec_inj T i t extra) z5Low z4 _ _ rfl).trans hVerdict⟩
  have hMem5Low : ∀ a < workBase, z5.mem a = x.mem a := fun a ha =>
    (congrFun hm5 a).trans ((hDecKeep a ha).trans (hMem2Low a ha))
  -- Phase 4: set `pZero ← #0` and branch on `pZero < flag`
  have ⟨z6, hRunZ, hm6, hFlag6, hZero6, hHi6⟩ : ∃ z6,
      ExecWithin w (Code.op (B := .exact) (.const (hi T i t extra pZero) 0)) z5 z6 1 ∧
      z6.mem = z5.mem ∧
      z6.regs (embDec T i t extra (DecisionRoot.flag T i t extra)) =
        (binary.read cAdmit).isSome.toNat ∧
      z6.regs (hi T i t extra pZero) = 0 ∧
      ∀ j : Fin 16, j ≠ pZero → z6.regs (hi T i t extra j) = x.regs (hi T i t extra j) := by
    have hLowD : ∀ q : Fin (decisionRegs T i t extra),
        (embDec T i t extra q).val < lowSize T i t extra := fun q => by
      have := q.isLt; simp only [embDec, low, Fin.val_castAdd, lowSize]; omega
    refine ⟨z5.set (hi T i t extra pZero) 0, ExecWithin.const h0, rfl, ?_,
      by simp only [Data.set, Function.update_self], ?_⟩
    · have hne : embDec T i t extra (DecisionRoot.flag T i t extra) ≠ hi T i t extra pZero :=
        (hi_ne_emb _ hLowD _ _).symm
      simp only [Data.set, Function.update_of_ne hne, hFlag5]
    · intro j hj
      simp only [Data.set, Function.update_of_ne (hi_ne_of_ne hj), hHi5 j]
  have hMem6Low : ∀ a < workBase, z6.mem a = x.mem a := fun a ha =>
    (congrFun hm6 a).trans (hMem5Low a ha)
  have hBranch : ∃ y, ExecWithin w
      (Code.branch (B := .exact)
        (.lt (hi T i t extra pZero) (embDec T i t extra (DecisionRoot.flag T i t extra)))
        (admitBranch T i t extra) (rejectBranch T i t extra)) z6 y
      (LayoutScan.ticks (stages.map Prod.snd) + DirectoryPrefix.ticks E qDir Rc + 15) ∧
      y.regs (hi T i t extra pOkOut) =
        (decide ((binary.read cAdmit).isSome ∧ DirectoryTape.PubOK dir)).toNat ∧
      (∀ idx, binary.read cAdmit = some idx →
        y.regs (hi T i t extra pLamOut) =
          BitString.lsbValue (BlockTables.layoutBits (paths idx).layouts) ∧
        (∀ q : Fin E, y.mem (widthBase + q.val) =
          DirectoryTape.width dir ((arcNumber outB deg r).symm q)) ∧
        (∀ q : Fin E, y.mem (startBase + q.val) =
          DirectoryTape.start dir ((arcNumber outB deg r).symm q))) ∧
      (∀ a < workBase, (a < widthBase ∨ widthBase + E ≤ a) →
        (a < startBase ∨ startBase + E ≤ a) → y.mem a = x.mem a) := by
    cases hRead : binary.read cAdmit with
    | none =>
      have hNotPos : ¬(Cond.lt (hi T i t extra pZero)
          (embDec T i t extra (DecisionRoot.flag T i t extra))).Holds z6 := by
        change ¬z6.regs (hi T i t extra pZero) <
          z6.regs (embDec T i t extra (DecisionRoot.flag T i t extra))
        rw [hZero6, hFlag6, hRead]; simp
      let zR1 := z6.set (hi T i t extra pOkOut) 0
      let zR2 := zR1.set (hi T i t extra pLamOut) 0
      have hRunRej : ExecWithin w (rejectBranch T i t extra) z6 zR2 2 :=
        (ExecWithin.const h0).seq (ExecWithin.const h0)
      have hOkR : zR2.regs (hi T i t extra pOkOut) = 0 := by
        have hne : hi T i t extra pOkOut ≠ hi T i t extra pLamOut := hi_ne_of_ne (by decide)
        simp only [zR2, zR1, Data.set, Function.update_of_ne hne, Function.update_self]
      refine ⟨zR2, (ExecWithin.branch_neg hNotPos hRunRej).mono (by omega),
        by simpa [hRead] using hOkR,
        (fun _ h => by cases h),
        fun a ha _ _ => hMem6Low a ha⟩
    | some idx =>
      have hPos : (Cond.lt (hi T i t extra pZero)
          (embDec T i t extra (DecisionRoot.flag T i t extra))).Holds z6 := by
        change z6.regs (hi T i t extra pZero) <
          z6.regs (embDec T i t extra (DecisionRoot.flag T i t extra))
        rw [hZero6, hFlag6, hRead]; simp
      have hLenStages : stages.length = (k + 1) * T.degrees.length :=
        length_iterationLayoutStages T r _ (k + 1) _ _ _
      have hRows6 : StageRows stages Wmax (BlockTables.layoutBits (paths idx).layouts) z6.mem := by
        rw [hm6, hm5]; exact hDecRows idx hRead
      obtain ⟨z10, hRunAdmit, hOk10, hLam10, hW10, hS10, hFr10⟩ := admitBranch_exec
        stages Wmax (BlockTables.layoutBits (paths idx).layouts) dir
        stageTab (cBBase + G) (cBBase + G + E * qDir) widthBase startBase workBase w z6
        ((hHi6 pStageTab (by decide)).trans hStageTab)
        ((hHi6 pStageCnt (by decide)).trans (hStageCnt.trans hLenStages.symm))
        ((hHi6 pDirBase (by decide)).trans hDirBase)
        ((hHi6 pPayBase (by decide)).trans hPayBase)
        ((hHi6 pWidthBase (by decide)).trans hWidthBase)
        ((hHi6 pStartBase (by decide)).trans hStartBase)
        ((hHi6 pECnt (by decide)).trans hECnt)
        ((hHi6 pQReg (by decide)).trans hQReg)
        ((hHi6 pRcReg (by decide)).trans hRcReg)
        hRows6
        (fun m => by
          have ⟨hm1, hm2⟩ := two_mul_lt_add_le (Nat.lt_of_lt_of_eq m.isLt hLenStages) hStageEnd
          exact ⟨(hMem6Low _ hm1).trans (hStageMem m).1, (hMem6Low _ hm2).trans (hStageMem m).2⟩)
        (fun a j =>
          (hMem6Low _ (dir_cell_lt_work (arcNumber outB deg r a).isLt j.isLt hCBEnd)).trans
            (hDirMem a j))
        (fun q => (hMem6Low _ (pay_cell_lt_work q.isLt hCBEnd)).trans (hPayMem q))
        (hFitWork.of_le (by rw [hLenStages]; exact hStageEnd)) hFitStages hFit20
        (by rw [hLenStages]; exact hFitLamPow) hFitQPow
        (hFitWork.of_le (Nat.le_trans (Nat.le_add_right _ Rc) hCBEnd))
        (hFitWork.of_le hCBEnd) (hFitWork.of_le hWEnd) (hFitWork.of_le hSEnd)
        hFitTot hFitRc hDisjDirW hDisjDirS hDisjPayW hDisjPayS hDisjWS
      refine ⟨z10, (ExecWithin.branch_pos hPos hRunAdmit).mono (branch_clock_le _ _),
        by simp only [hOk10, Option.isSome_some, true_and], ?_,
        fun a ha haW haS => (hFr10 a ha haW haS).trans (hMem6Low a ha)⟩
      intro idx' hidx'
      rcases Option.some.inj hidx' with rfl
      exact ⟨hLam10, hW10, hS10⟩
  obtain ⟨y, hRunBr, hOkY, hAdmitY, hFrameY⟩ := hBranch
  have hRunAll : ExecWithin w (code T e prep shrink) x y
      (ticks T i t extra per workBase r k W E qDir Rc) :=
    (hRunCS.seq (hRunC.seq (hRunLS.seq (hRunL.seq (hRunD.seq (hRunZ.seq hRunBr)))))).mono
      (full_clock_le _ _ _ _ _)
  exact ⟨y, hRunAll, hOkY, hAdmitY, hFrameY⟩

end AdmissionAndDirectory

end Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob
