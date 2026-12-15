/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeButterflyInitialized
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeButterflyScheduleCapacity
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeSelectionWords
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeWeightedInput
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeButterflyStartupBounds

/-!
# Execute a selected physical butterfly from its two private tapes

The compiler generates the full public argument interval, then runs the initialized physical
iteration in that same memory. The initial machine receives only public scalars, table literals,
the chosen shrinking guesses, the raw indices and the caller's old memory.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ButterflyRoot

open WordRAM Geometry ShrinkVertexStep PlacementTable NativeBlock BlockTables

variable {K D : Type} [Field K] [Fintype D] [DecidableEq D]

def generatedInitial (T : BlockTables K D) (i t : Params) (extra base suffix depth port : ℕ)
    (mem : ℕ → ℕ) :=
  NativeOrdered.banks (FrameAllocator.initial T i t extra base suffix depth port mem)
    (Startup.driverInitial T i t base suffix depth port mem).regs

def GeneratedExecutes {T : BlockTables K D} (v : T.Valid) (e : D ≃ Fin (Fintype.card D))
    (i t : Params) (extra unit : ℕ) (bound : FrameSeed.Fields → ℕ)
    (p : Code .exact ((23 + (9 + extra)) + (53 + (81 + (rowSize i t T + 3)))))
    {r k h : ℕ} {L : Level h T.degree (T.inputLanes r (k + 1))}
    {F : Level (T.outputBases (k + 1) h) T.degree r} (hist : VertexIteration T r (k + 1) L F)
    (N : L.Network K) (M : F.Network K) (port base : ℕ) (old : ℕ → ℕ)
    (tape : Option (T.IterationTape r (k + 1) h) := none) : Prop :=
  let depth := k + 1
  let a := FrameSeed.fields T i t base r depth port
  ∃ xs : List (Stage T v),
    Encodes v r hist N M xs ∧ PackedFor v r depth h xs tape ∧
    xs.map Stage.layoutArgs = rootLayouts T i t r depth h port base a.shapes a.widths ∧
    let src := (privateWords e xs).install a.guesses old
    ∀ w, Fits w (bound a) → (∀ j, Fits w (old j)) →
      let args := generatedInitial T i t extra base r depth port src
      args.Bounded w ∧ ∃ y rootMem, ExecWithin w p args y ((h * 2 ^ h) * unit) ∧
        Images e xs rootMem y.mem ∧ (rootInput T i t e r depth h port base a.shapes a.widths xs).At
          base y.mem ∧ NativeGridAdmission.Holds T.grid.resolution (fun z => (T.grid.shape z).bound)
            a.shapes y.mem

/-- Run the compiler on the caller's unmodified memory when its two private slices decode to this
summand. The output uses the same selected stages as the weighted contraction. -/
theorem GeneratedExecutes.on_read {T : BlockTables K D} {v : T.Valid} (e : D ≃ Fin (Fintype.card D))
    {i t : Params} {extra unit : ℕ} {bound : FrameSeed.Fields → ℕ}
    {p : Code .exact ((23 + (9 + extra)) + (53 + (81 + (rowSize i t T + 3))))}
    {r k h : ℕ} {L : Level h T.degree (T.inputLanes r (k + 1))}
    {F : Level (T.outputBases (k + 1) h) T.degree r} {hist : VertexIteration T r (k + 1) L F}
    {N : L.Network K} {M : F.Network K} {port base : ℕ} {mem : ℕ → ℕ} {I : Type}
    (decoder : SelectionDecoder (PrivateTapes T r (k + 1) h) I) {j : I}
    (run : GeneratedExecutes v e i t extra unit bound p hist N M port base mem
      (some ((selectionTapeEquiv T v e r (k + 1) h).symm (decoder.write j)))) :
    let a := FrameSeed.fields T i t base r (k + 1) port
    decoder.read (readPrivate T r (k + 1) h a.guesses mem) = some j →
    ∀ w, Fits w (bound a) → (∀ z, Fits w (mem z)) →
      let args := generatedInitial T i t extra base r (k + 1) port mem
      args.Bounded w ∧ ∃ xs y rootMem, Encodes v r hist N M xs ∧
        xs.map Stage.layoutArgs = rootLayouts T i t r (k + 1) h port base a.shapes a.widths ∧
        ExecWithin w p args y ((h * 2 ^ h) * unit) ∧ Images e xs rootMem y.mem ∧
        (rootInput T i t e r (k + 1) h port base a.shapes a.widths xs).At base y.mem ∧
        NativeGridAdmission.Holds T.grid.resolution (fun z => (T.grid.shape z).bound)
          a.shapes y.mem := by
  intro a yes w room small args
  obtain ⟨xs, enc, ⟨_, trace⟩, layouts, step⟩ := run
  have same : (privateWords e xs).install a.guesses mem = mem :=
    trace.install_read e decoder mem yes
  obtain ⟨bounded, y, rootMem, checked, rest⟩ := step w room small
  rw [same] at bounded checked
  exact ⟨bounded, xs, y, rootMem, enc, layouts, checked, rest⟩

/-- The complete public word envelope, evaluated from the nine root fields. -/
def generatedBound (T : BlockTables K D) (i t : Params) : FrameSeed.Fields → ℕ :=
  FrameSeed.capacity T i t (FrameSeed.writerBound T i t)

/-- Generated execution with the exact block table annotation on its selected stages. -/
def GeneratedExecutesAnnotated (requireGrid : Prop) {T : BlockTables K D} (v : T.Valid)
    (e : D ≃ Fin (Fintype.card D))
    (i t : Params) (extra unit : ℕ) (bound : FrameSeed.Fields → ℕ)
    (p : Code .exact ((23 + (9 + extra)) + (53 + (81 + (rowSize i t T + 3)))))
    {r k h : ℕ} {L : Level h T.degree (T.inputLanes r (k + 1))}
    {F : Level (T.outputBases (k + 1) h) T.degree r} (hist : VertexIteration T r (k + 1) L F)
    (N : L.Network K) (M : F.Network K) (port base : ℕ) (old : ℕ → ℕ)
    (tape : Option (T.IterationTape r (k + 1) h) := none) : Prop :=
  let depth := k + 1
  let a := FrameSeed.fields T i t base r depth port
  ∃ xs : List (Stage T v),
    Encodes v r hist N M xs ∧ PackedFor v r depth h xs tape ∧
    xs.map Stage.layoutArgs = rootLayouts T i t r depth h port base a.shapes a.widths ∧
    (requireGrid → ∀ s ∈ xs, s.FollowsFixedGrid) ∧
    let src := (privateWords e xs).install a.guesses old
    ∀ w, Fits w (bound a) → (∀ j, Fits w (old j)) →
      let args := generatedInitial T i t extra base r depth port src
      args.Bounded w ∧ ∃ y rootMem, ExecWithin w p args y ((h * 2 ^ h) * unit) ∧
        Images e xs rootMem y.mem ∧ (rootInput T i t e r depth h port base a.shapes a.widths xs).At
          base y.mem ∧ NativeGridAdmission.Holds T.grid.resolution (fun z => (T.grid.shape z).bound)
            a.shapes y.mem

/-- Any numerical execution can be used when no grid equalities are required. -/
theorem GeneratedExecutes.annotated {T : BlockTables K D} {v : T.Valid}
    {e : D ≃ Fin (Fintype.card D)} {i t : Params} {extra unit : ℕ}
    {bound : FrameSeed.Fields → ℕ}
    {p : Code .exact ((23 + (9 + extra)) + (53 + (81 + (rowSize i t T + 3))))}
    {r k h : ℕ} {L : Level h T.degree (T.inputLanes r (k + 1))}
    {F : Level (T.outputBases (k + 1) h) T.degree r} {hist : VertexIteration T r (k + 1) L F}
    {N : L.Network K} {M : F.Network K} {port base : ℕ} {mem : ℕ → ℕ}
    {tape : Option (T.IterationTape r (k + 1) h)}
    (run : GeneratedExecutes v e i t extra unit bound p hist N M port base mem tape) :
    GeneratedExecutesAnnotated False v e i t extra unit bound p hist N M port base mem tape := by
  obtain ⟨xs, enc, packed, layouts, step⟩ := run
  exact ⟨xs, enc, packed, layouts, False.elim, step⟩

/-- Run the compiler on the caller's unmodified memory when its two private slices decode to this
summand. The output uses the same selected stages as the weighted contraction. -/
theorem GeneratedExecutesAnnotated.on_read {T : BlockTables K D} {v : T.Valid}
    {requireGrid : Prop} (e : D ≃ Fin (Fintype.card D))
    {i t : Params} {extra unit : ℕ} {bound : FrameSeed.Fields → ℕ}
    {p : Code .exact ((23 + (9 + extra)) + (53 + (81 + (rowSize i t T + 3))))}
    {r k h : ℕ} {L : Level h T.degree (T.inputLanes r (k + 1))}
    {F : Level (T.outputBases (k + 1) h) T.degree r} {hist : VertexIteration T r (k + 1) L F}
    {N : L.Network K} {M : F.Network K} {port base : ℕ} {mem : ℕ → ℕ} {I : Type}
    (decoder : SelectionDecoder (PrivateTapes T r (k + 1) h) I) {j : I}
    (run : GeneratedExecutesAnnotated requireGrid v e i t extra unit bound p hist N M port base mem
      (some ((selectionTapeEquiv T v e r (k + 1) h).symm (decoder.write j)))) :
    let a := FrameSeed.fields T i t base r (k + 1) port
    decoder.read (readPrivate T r (k + 1) h a.guesses mem) = some j →
    ∀ w, Fits w (bound a) → (∀ z, Fits w (mem z)) →
      let args := generatedInitial T i t extra base r (k + 1) port mem
      args.Bounded w ∧ ∃ xs y rootMem, Encodes v r hist N M xs ∧
        xs.map Stage.layoutArgs = rootLayouts T i t r (k + 1) h port base a.shapes a.widths ∧
        (requireGrid → ∀ s ∈ xs, s.FollowsFixedGrid) ∧
        ExecWithin w p args y ((h * 2 ^ h) * unit) ∧ Images e xs rootMem y.mem ∧
        (rootInput T i t e r (k + 1) h port base a.shapes a.widths xs).At base y.mem ∧
        NativeGridAdmission.Holds T.grid.resolution (fun z => (T.grid.shape z).bound)
          a.shapes y.mem := by
  intro a yes w room small args
  obtain ⟨xs, enc, ⟨_, trace⟩, layouts, annotation, step⟩ := run
  have same : (privateWords e xs).install a.guesses mem = mem :=
    trace.install_read e decoder mem yes
  obtain ⟨bounded, y, rootMem, checked, rest⟩ := step w room small
  rw [same] at bounded checked
  exact ⟨bounded, xs, y, rootMem, enc, layouts, annotation, checked, rest⟩


/-- For fixed tables, the same native program generates all public frames and executes every
selected history in time linear in the number of root positions. -/
theorem generated_program_for_annotated_tape (T : BlockTables K D)
    (v : T.Valid) (encoding : T.Encoding)
    (e : D ≃ Fin (Fintype.card D)) :
    ∃ (i t : Params) (extra unit : ℕ)
        (p : Code .exact ((23 + (9 + extra)) + (53 + (81 + (rowSize i t T + 3))))),
      ∀ suffix k,
        let h := T.inputLanes suffix (k + 1)
        let hh := T.inputLanes_two_le v suffix (k + 1) (Nat.zero_lt_succ _)
        let L := paddedButterflyLevel hh T.degree
        ∀ {F : Level (T.outputBases (k + 1) h) T.degree suffix}
          (hist : VertexIteration T suffix (k + 1) L F) (N : L.Network K) (M : F.Network K),
          ∀ {requireGrid : Prop} {tape : T.IterationTape suffix (k + 1) h},
          hist.MatchesAnnotatedWords T requireGrid v N M tape →
          ∀ port base old,
          (∀ j, N.width j = paddedButterflyWidth port j) →
          GeneratedExecutesAnnotated requireGrid v e i t extra unit (generatedBound T i t) p
            hist N M port base old (some tape) := by
  obtain ⟨i, t, body, run⟩ := exists_initialized_program_annotated_words T v e
  obtain ⟨extra, per, writer, generate⟩ := FrameAllocator.writer_with_capacity T v i t
  let j := T.degrees.headD T.port
  let physical := (3 * ((T.grid.resolution + 1) * (T.grid.resolution + 1)) + 147 + rowSize i t T) +
    (26 * 2 ^ j + nextGraphTime 1 j + 2) + (iterationUnit T i t + (2 * rowSize i t T + 5) + 2)
  refine ⟨i, t, extra, (per + per) + physical,
    NativeOrdered.followedBy writer body, ?_⟩
  intro suffix k h hh L F hist N M requireGrid tape choices port base old widths
  let depth := k + 1
  let a := FrameSeed.fields T i t base suffix depth port
  let pub := FrameAllocator.frames T i t base suffix depth port
  obtain ⟨xs, mem, enc, ⟨packed, trace⟩, layouts, annotation, contents, frame, execute⟩ :=
    run suffix k hist N M choices port base old widths
  let priv := privateWords e xs
  let src := priv.install a.guesses old
  have full : (pub.append priv).At base mem := contents
  have value := enc.sizes e
  have ending : base + (pub.append priv).size = a.shapes := by
    change base + (pub.size + ((stageWords Stage.guesses xs).size +
      (stageWords (fun s => s.indices e) xs).size)) = _
    dsimp only [pub]
    rw [FrameAllocator.frames_size, value.1, value.2]
    change _ = base + rowSize i t T * depth + guessSize T suffix depth h +
      indexSize T suffix depth h
    simp only [h, depth, Nat.add_assoc]
  have writes : (pub.append priv).Writes base old mem :=
    ⟨full, fun q loc => frame q (by rwa [ending] at loc)⟩
  have restored : pub.install base src = mem := by
    have eq : base + pub.size = a.guesses := congrArg (base + ·) (FrameAllocator.frames_size ..)
    simpa only [src, ← eq] using restore_inputs pub priv base old mem writes
  refine ⟨xs, enc, ⟨packed, trace⟩, layouts, annotation, ?_⟩
  intro source w cap oldFit args
  obtain ⟨capacity, enough, limits, values⟩ :=
    FrameSeed.capacity_spec T encoding i t (FrameSeed.writerBound T i t) a cap
  have choiceFit := privateWords_fits enc packed i t e port base a.shapes a.widths
    (fun j => (widths j).trans_le (paddedButterflyWidth_le port j)) layouts
    (fun x hx => (limits x hx).2)
  have inputFit := privateInstall_fits priv a.guesses old choiceFit oldFit
  have starts := frameAllocator_bounded T v i t extra base suffix k port src capacity inputFit
  have driver := startup_bounded T v i t base suffix k port src capacity inputFit
  have inputBound : args.Bounded w := bankBounds starts driver.1
  obtain ⟨vol, wb⟩ := startup_frame_bounds T v i t base suffix k port capacity
  obtain ⟨z, first, bytes⟩ := generate base suffix k port src w vol wb enough
  have same : z.mem = mem := bytes.trans restored
  have bounded : ∀ q, Fits w (mem q) := same ▸ (first.bounded starts).2
  obtain ⟨_, y, rootMem, second, images, preserved, grid⟩ :=
    execute w capacity bounded limits values
  have initialEq : (⟨(Startup.driverInitial T i t base suffix depth port src).regs, z.mem⟩ :
      Data _) = Startup.driverInitial T i t base suffix depth port mem := by
    rw [same, driverInitial_mem T i t base suffix depth port src mem]
  obtain ⟨u, both, output⟩ := NativeOrdered.followedBy_exec first (initialEq.symm ▸ second)
  refine ⟨inputBound, u, rootMem, both.mono ?_, output.symm ▸ images, ?_, output.symm ▸ grid⟩
  · let V := h * 2 ^ h
    have le : depth ≤ V := depth_le_volume T v suffix k
    have one : 1 ≤ V := (Nat.succ_le_succ (Nat.zero_le k)).trans le
    have cost := Nat.mul_le_mul_left per (Nat.add_le_add le one)
    change per * (depth + 1) + V * physical ≤ V * ((per + per) + physical)
    simpa only [Nat.mul_add, Nat.mul_comm per V] using Nat.add_le_add_right cost (V * physical)
  · intro q
    have within : base + q.val < base + (pub.append priv).size := Nat.add_lt_add_left q.isLt base
    have lt := within.trans_eq ending
    exact (congrFun output _).trans ((preserved _ lt).trans (contents q))

/-- For fixed tables, the same native program generates all public frames and executes every
selected history in time linear in the number of root positions. -/
theorem generated_program_for_tape (T : BlockTables K D) (v : T.Valid) (encoding : T.Encoding)
    (e : D ≃ Fin (Fintype.card D)) :
    ∃ (i t : Params) (extra unit : ℕ)
        (p : Code .exact ((23 + (9 + extra)) + (53 + (81 + (rowSize i t T + 3))))),
      ∀ suffix k,
        let h := T.inputLanes suffix (k + 1)
        let hh := T.inputLanes_two_le v suffix (k + 1) (Nat.zero_lt_succ _)
        let L := paddedButterflyLevel hh T.degree
        ∀ {F : Level (T.outputBases (k + 1) h) T.degree suffix}
          (hist : VertexIteration T suffix (k + 1) L F) (N : L.Network K) (M : F.Network K),
          ∀ {tape : T.IterationTape suffix (k + 1) h}, hist.MatchesWords T v N M tape →
          ∀ port base old,
          (∀ j, N.width j = paddedButterflyWidth port j) →
          GeneratedExecutes v e i t extra unit (generatedBound T i t) p hist N M port base old
            (some tape) := by
  obtain ⟨i, t, extra, unit, p, run⟩ := generated_program_for_annotated_tape T v encoding e
  refine ⟨i, t, extra, unit, p, ?_⟩
  intro suffix k h hh L F hist N M tape choices port base old widths
  have annotated := VertexIteration.MatchesWords.annotated T choices
  obtain ⟨xs, enc, packed, layouts, _, execute⟩ :=
    run suffix k hist N M annotated port base old widths
  exact ⟨xs, enc, packed, layouts, execute⟩

/-- The same generated program works for every history supplied with block selections. -/
theorem generated_program_with_capacity (T : BlockTables K D) (v : T.Valid) (encoding : T.Encoding)
    (e : D ≃ Fin (Fintype.card D)) :
    ∃ (i t : Params) (extra unit : ℕ)
        (p : Code .exact ((23 + (9 + extra)) + (53 + (81 + (rowSize i t T + 3))))),
      ∀ suffix k,
        let h := T.inputLanes suffix (k + 1)
        let hh := T.inputLanes_two_le v suffix (k + 1) (Nat.zero_lt_succ _)
        let L := paddedButterflyLevel hh T.degree
        ∀ {F : Level (T.outputBases (k + 1) h) T.degree suffix}
          (hist : VertexIteration T suffix (k + 1) L F) (N : L.Network K) (M : F.Network K),
          hist.HasSelections T v N M → ∀ port base old,
          (∀ j, N.width j = paddedButterflyWidth port j) →
          GeneratedExecutes v e i t extra unit (generatedBound T i t) p hist N M port base old := by
  obtain ⟨i, t, extra, unit, p, run⟩ := generated_program_for_tape T v encoding e
  refine ⟨i, t, extra, unit, p, ?_⟩
  intro suffix k h hh L F hist N M selected port base old widths
  obtain ⟨tape, matchW⟩ := exists_matching_tape hist N M selected
  obtain ⟨xs, enc, ⟨packed, _⟩, rest⟩ := run suffix k hist N M matchW port base old widths
  exact ⟨xs, enc, packed, rest⟩

/-- Package the explicit public envelope with the generated program. -/
theorem exists_generated_program (T : BlockTables K D) (v : T.Valid) (encoding : T.Encoding)
    (e : D ≃ Fin (Fintype.card D)) :
    ∃ (i t : Params) (extra unit : ℕ) (bound : FrameSeed.Fields → ℕ)
        (p : Code .exact ((23 + (9 + extra)) + (53 + (81 + (rowSize i t T + 3))))),
      ∀ suffix k,
        let h := T.inputLanes suffix (k + 1)
        let hh := T.inputLanes_two_le v suffix (k + 1) (Nat.zero_lt_succ _)
        let L := paddedButterflyLevel hh T.degree
        ∀ {F : Level (T.outputBases (k + 1) h) T.degree suffix}
          (hist : VertexIteration T suffix (k + 1) L F) (N : L.Network K) (M : F.Network K),
          hist.HasSelections T v N M → ∀ port base old,
          (∀ j, N.width j = paddedButterflyWidth port j) →
          GeneratedExecutes v e i t extra unit bound p hist N M port base old := by
  obtain ⟨i, t, extra, unit, p, run⟩ := generated_program_with_capacity T v encoding e
  exact ⟨i, t, extra, unit, generatedBound T i t, p, run⟩

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ButterflyRoot
