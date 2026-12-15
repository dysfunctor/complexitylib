/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryWeightedBlock
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.CompressorEnergyPath
import Mathlib.Algebra.Order.Chebyshev

/-!
# Iterated block expansions of physical networks

A history chooses one summand at every block. Its network has the prescribed final
base and lane counts. `WidthIteration` records the common choices for all inputs of
the same widths. Its expansion gives both a pointwise width bound and the uniform
square-root energy estimate along each history.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking

/-- The total arc width is bounded by the square root of the network energy. -/
theorem WidthNetwork.sum_width_le_sqrt_energy {V E K : Type} [Fintype E] {src dst : E → V}
    (M : WidthNetwork src dst K) :
    (∑ e, (M.width e : ℝ)) ≤ √M.energy := by
  apply Real.le_sqrt_of_sq_le
  simpa only [Finset.card_univ, WidthNetwork.energy] using
    (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun e => (M.width e : ℝ)))

end Cslib.Circuits.Frontier.ShrinkPacking

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.BlockTables

open Geometry Finset Compressor

variable {K D : Type} [Field K] [Fintype D] [DecidableEq D] (B : BlockTables K D)

/-- Lane bits needed for a specified number of blocks and a terminal suffix. -/
def inputLanes (r : ℕ) : ℕ → ℕ
  | 0 => r
  | t + 1 => laneBits B.port (inputLanes r t) B.degrees

/-- Base count after a specified number of complete blocks. -/
def outputBases : ℕ → ℕ → ℕ
  | 0, n => n
  | t + 1, n => outputBases t (B.nextBases n)

omit [Field K] [DecidableEq D] in
/-- Each block multiplies the base count by the same factor. -/
theorem outputBases_eq_mul_pow (t n : ℕ) : B.outputBases t n = n * B.nextBases 1 ^ t := by
  induction t generalizing n with
  | zero => simp [outputBases]
  | succ t ih => rw [outputBases, ih, B.nextBases_eq_mul_one n, Nat.mul_assoc, pow_succ']

omit [Field K] [DecidableEq D] in
/-- Iterating blocks preserves the initial lower bound on the base count. -/
theorem le_outputBases (t n : ℕ) : n ≤ B.outputBases t n := by
  rw [B.outputBases_eq_mul_pow]
  exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (B.le_nextBases 1))

/-- The selected graph and layout history of one summand of the iterated contraction. -/
inductive VertexIteration (tables : BlockTables K D) (r : ℕ) :
    (t : ℕ) → {n : ℕ} →
      Level n tables.degree (tables.inputLanes r t) →
      Level (tables.outputBases t n) tables.degree r → Type
  /-- At depth zero each original position owns itself. -/
  | nil {n : ℕ} (L : Level n tables.degree r) : VertexIteration tables r 0 L L
  /-- Retain the first block's placement and continue from its numbered output graph. -/
  | cons {t n : ℕ}
      {L : Level n tables.degree (tables.inputLanes r (t + 1))}
      {A : Level (tables.nextBases n) tables.degree (tables.inputLanes r t)}
      {F : Level (tables.outputBases t (tables.nextBases n)) tables.degree r}
      {hn : 2 ≤ 2 ^ tables.port} {nl : ∀ j i, tables.graph.neighbor j i ≠ j}
      (block : BlockVertexHistory tables.graph hn nl tables.slots tables.degrees L A)
      (rest : VertexIteration tables r t A F) : VertexIteration tables r (t + 1) L F

namespace VertexIteration

variable {B}

/-- The numbered owner of an original tensor in the selected terminal network. -/
def place {r t n : ℕ} {L : Level n B.degree (B.inputLanes r t)}
    {F : Level (B.outputBases t n) B.degree r} (history : VertexIteration B r t L F) :
    (Fin n × BitString (B.inputLanes r t)) → Fin (B.outputBases t n) × BitString r :=
  match history with
  | .nil _ => id
  | .cons block rest =>
    let next := place rest
    next ∘ block.place
termination_by structural history

/-- Unfold the local record addresses backward from one terminal network. -/
def terminalRecords {r t n : ℕ} {L : Level n B.degree (B.inputLanes r t)}
    {F : Level (B.outputBases t n) B.degree r} (history : VertexIteration B r t L F) :
    RecordFamily (NumberedPosition n (B.inputLanes r t)) →
      RecordFamily (NumberedPosition (B.outputBases t n) r) :=
  match history with
  | .nil _ => id
  | .cons block rest =>
    let next := terminalRecords rest
    fun old => next (block.terminalRecords old)
termination_by structural history

/-- Follow the old record to its unique terminal vertex across the actual selected history. -/
def recordTransfer {r t n : ℕ} {L : Level n B.degree (B.inputLanes r t)}
    {F : Level (B.outputBases t n) B.degree r} (history : VertexIteration B r t L F) :
    ∀ old, RecordTransfer old (history.terminalRecords old) history.place :=
  match history with
  | .nil _ => RecordTransfer.identity
  | .cons block rest =>
    let next := recordTransfer rest
    fun old => (block.recordTransfer old).append (next (block.terminalRecords old))
termination_by structural history

/-- One refresh origin at each actual earlier output position owned by a terminal vertex. -/
def refreshOrigins {r t n : ℕ} {L : Level n B.degree (B.inputLanes r t)}
    {F : Level (B.outputBases t n) B.degree r} (history : VertexIteration B r t L F) :
    NumberedPosition (B.outputBases t n) r → Type :=
  match history with
  | .nil _ => fun _ => Empty
  | .cons _block rest =>
    let later := refreshOrigins rest
    fun v => later v ⊕ ((_ : {u // rest.place u = v}) × Unit)
termination_by structural history

variable {r t n : ℕ} {L : Level n B.degree (B.inputLanes r t)}
  {F : Level (B.outputBases t n) B.degree r} (history : VertexIteration B r t L F)

omit [Field K] [DecidableEq D] in
/-- Each terminal tensor contains exactly the block divisor to the iteration depth
many occurrences of original vertex tensors. -/
theorem card_fiber : ∀ v, Nat.card {u // history.place u = v} = divisor B.degrees ^ t := by
  induction history with
  | nil L =>
    intro v
    exact VertexPlacement.card_equiv (Equiv.refl _) v
  | cons block rest ih =>
    intro v
    exact (VertexPlacement.card_comp block.card_fiber ih v).trans
      (by rw [pow_succ, Nat.mul_comm])

omit [Field K] [DecidableEq D] in
/-- The selected refresh origins form a finite family at every terminal position. -/
theorem refreshOrigins_finite : ∀ v, Finite (history.refreshOrigins v) := by
  induction history with
  | nil L =>
    intro v
    change Finite Empty
    infer_instance
  | cons block rest ih =>
    intro v
    let : Finite (rest.refreshOrigins v) := ih v
    change Finite (rest.refreshOrigins v ⊕ ((u : {u // rest.place u = v}) × Unit))
    infer_instance

omit [Field K] [DecidableEq D] in
/-- Each terminal position has one distinct refresh occurrence for each successive owner fiber. -/
theorem refreshOrigins_card : ∀ v, Nat.card (history.refreshOrigins v) =
    ∑ j ∈ range t, divisor B.degrees ^ j := by
  induction history with
  | nil L =>
    intro v
    change Nat.card Empty = ∑ j ∈ range 0, divisor B.degrees ^ j
    simp
  | @cons t n L A F hn nl block rest ih =>
    intro v
    change NumberedPosition (B.outputBases t (B.nextBases n)) r at v
    let : Finite (rest.refreshOrigins v) := rest.refreshOrigins_finite v
    let fiber := {u // rest.place u = v}
    let positioned : ((u : fiber) × Unit) ≃ fiber :=
      { toFun := Sigma.fst
        invFun u := ⟨u, ()⟩
        left_inv := by
          rintro ⟨u, b⟩
          cases b
          rfl
        right_inv _ := rfl }
    change Nat.card (rest.refreshOrigins v ⊕ ((u : fiber) × Unit)) =
      ∑ j ∈ range (t + 1), divisor B.degrees ^ j
    rw [Nat.card_sum, Nat.card_congr positioned, ih, Finset.sum_range_succ]
    exact congrArg (_ + ·) (rest.card_fiber v)

end VertexIteration

omit [Field K] [DecidableEq D] in
/-- Each block consumes the same number of lane bits. -/
theorem inputLanes_eq (r t : ℕ) :
    B.inputLanes r t = t * laneBits B.port 0 B.degrees + r := by
  induction t with
  | zero => simp [inputLanes]
  | succ t ih => rw [inputLanes, laneBits_eq, ih, Nat.succ_mul]; omega

/-- A selection at each actual network transition of the given iterated summand. -/
def VertexIteration.HasSelections (v : B.Valid) {r t n : ℕ}
    {L : Level n B.degree (B.inputLanes r t)} {F : Level (B.outputBases t n) B.degree r}
    (history : VertexIteration B r t L F) : L.Network K → F.Network K → Prop :=
  match history with
  | .nil _ => fun N M => N = M
  | .cons block rest => fun N M => ∃ middle,
    Nonempty (B.BlockSelection v block N middle) ∧ rest.HasSelections v middle M

/-- The two tapes at each visit in physical order. Their domains depend only on the input size. -/
def IterationTape (r : ℕ) : ℕ → ℕ → Type
  | 0, _ => Unit
  | t + 1, n => B.SelectionTape n (B.inputLanes r t) × IterationTape r t (B.nextBases n)

/-- Every transition uses the particular private words supplied at this visit. -/
def VertexIteration.MatchesWords (v : B.Valid) {r t n : ℕ}
    {L : Level n B.degree (B.inputLanes r t)} {F : Level (B.outputBases t n) B.degree r}
    (history : VertexIteration B r t L F) : L.Network K → F.Network K → B.IterationTape r t n →
      Prop :=
  match history with
  | .nil _ => fun N M _ => N = M
  | .cons block rest => fun N M w => ∃ middle, ∃ sel : B.BlockSelection v block N middle,
    sel.words B = w.1 ∧ rest.MatchesWords v middle M w.2

/-- Decoded private words with the optional fixed-grid descriptor used by replay. -/
def VertexIteration.MatchesAnnotatedWords (requireGrid : Prop) (v : B.Valid) {r t n : ℕ}
    {L : Level n B.degree (B.inputLanes r t)} {F : Level (B.outputBases t n) B.degree r}
    (history : VertexIteration B r t L F) : L.Network K → F.Network K → B.IterationTape r t n →
      Prop :=
  match history with
  | .nil _ => fun N M _ => N = M
  | .cons block rest => fun N M w => ∃ middle, ∃ sel : B.BlockSelection v block N middle,
    sel.words B = w.1 ∧ (requireGrid → sel.FollowsFixedGrid B) ∧
      rest.MatchesAnnotatedWords requireGrid v middle M w.2

/-- Fixed-grid certificates at every selected refresh. -/
abbrev VertexIteration.MatchesGridWords := VertexIteration.MatchesAnnotatedWords B True

/-- The annotated certificate includes the original accepted private words. -/
theorem VertexIteration.MatchesAnnotatedWords.matchesWords {requireGrid : Prop}
    {v : B.Valid} {r t n : ℕ}
    {L : Level n B.degree (B.inputLanes r t)} {F : Level (B.outputBases t n) B.degree r}
    {history : VertexIteration B r t L F} {N : L.Network K} {M : F.Network K}
    {w : B.IterationTape r t n} (h : history.MatchesAnnotatedWords B requireGrid v N M w) :
    history.MatchesWords B v N M w := by
  induction history with
  | nil => exact h
  | cons _ _ ih =>
    obtain ⟨middle, selection, words, _, tail⟩ := h
    exact ⟨middle, selection, words, ih tail⟩

/-- Standalone word replay does not require the fixed-grid descriptor. -/
theorem VertexIteration.MatchesWords.annotated {v : B.Valid} {r t n : ℕ}
    {L : Level n B.degree (B.inputLanes r t)} {F : Level (B.outputBases t n) B.degree r}
    {history : VertexIteration B r t L F} {N : L.Network K} {M : F.Network K}
    {w : B.IterationTape r t n} (h : history.MatchesWords B v N M w) :
    history.MatchesAnnotatedWords B False v N M w := by
  induction history with
  | nil => exact h
  | cons _ _ ih =>
    obtain ⟨middle, selection, words, tail⟩ := h
    exact ⟨middle, selection, words, False.elim, ih tail⟩

theorem VertexIteration.MatchesWords.hasSelections {v : B.Valid} {r t n : ℕ}
    {L : Level n B.degree (B.inputLanes r t)} {F : Level (B.outputBases t n) B.degree r}
    {history : VertexIteration B r t L F} {N : L.Network K} {M : F.Network K}
    {w : B.IterationTape r t n} (h : history.MatchesWords B v N M w) :
    history.HasSelections B v N M := by
  induction history with
  | nil => exact h
  | cons _ _ ih =>
    obtain ⟨middle, sel, _, tail⟩ := h
    exact ⟨middle, ⟨sel⟩, ih tail⟩

/-- The empty iteration accepts its single empty tape. -/
def emptyDecoder : SelectionDecoder Unit Unit :=
  ⟨id, some, fun _ => rfl, fun _ _ eq => (Option.some.inj eq).symm⟩

/-- Every visited block uses the same weighted decision certificate that the physical
block machine consumes. Only its admitted output determines the next subtree. -/
inductive IterationDecision (v : B.Valid) (r : ℕ) : (t : ℕ) → {n : ℕ} →
    (L : Level n B.degree (B.inputLanes r t)) → L.Network K → (I : Type) →
    (F : I → Level (B.outputBases t n) B.degree r) → ((i : I) → (F i).Network K) →
    ((i : I) → VertexIteration B r t L (F i)) → SelectionDecoder (B.IterationTape r t n) I →
    Prop where
  | nil {n : ℕ} (L : Level n B.degree r) (N : L.Network K) :
      IterationDecision v r 0 L N Unit (fun _ => L) (fun _ => N) (fun _ => .nil L) emptyDecoder
  | cons {t n : ℕ} {L : Level n B.degree (B.inputLanes r (t + 1))} {N : L.Network K}
      {I : Type} {A : I → Level (B.nextBases n) B.degree (B.inputLanes r t)}
      {H : (i : I) → (A i).Network K}
      {block : (i : I) → BlockVertexHistory B.graph v.portOrder v.loopless B.slots
        B.degrees L (A i)}
      {first : SelectionDecoder (B.SelectionTape n (B.inputLanes r t)) I}
      (decision : B.BlockDecision v N I A H block first)
      {J : I → Type} {F : (i : I) → J i → Level (B.outputBases t (B.nextBases n)) B.degree r}
      {M : (i : I) → (j : J i) → (F i j).Network K}
      {rest : (i : I) → (j : J i) → VertexIteration B r t (A i) (F i j)}
      {remaining : (i : I) → SelectionDecoder (B.IterationTape r t (B.nextBases n)) (J i)}
      (subtrees : ∀ i, IterationDecision v r t (A i) (H i) (J i) (F i) (M i)
        (rest i) (remaining i)) :
      IterationDecision v r (t + 1) L N (Sigma J) (fun k => F k.1 k.2) (fun k => M k.1 k.2)
        (fun k => .cons (block k.1) (rest k.1 k.2)) (first.pair remaining)

/-- The data of an iterated weighted expansion that is fixed by the input widths: the summand
index, the terminal level, the selected history and the terminal widths of every summand, and
the decoder of the private tapes. -/
structure WidthIteration (r t : ℕ) {n : ℕ} (L : Level n B.degree (B.inputLanes r t)) where
  /-- The summand index. -/
  Index : Type
  /-- The summand index is finite. -/
  fintype : Fintype Index
  /-- The terminal level of each summand. -/
  final : Index → Level (B.outputBases t n) B.degree r
  /-- The selected graph and layout history of each summand. -/
  paths : (i : Index) → VertexIteration B r t L (final i)
  /-- The decoder of the chronological private tapes. -/
  decoder : SelectionDecoder (B.IterationTape r t n) Index
  /-- The terminal widths of each summand. -/
  finalWidth : Index → Arc (B.outputBases t n) B.degree r → ℕ

attribute [instance] WidthIteration.fintype

variable {B}

/-- The width-level data select the weighted expansion of every input network with the widths
`w`, including fixed-grid certificates for each private tape. -/
structure WidthIteration.Selects (v : B.Valid) {r t n : ℕ}
    {L : Level n B.degree (B.inputLanes r t)} (plan : B.WidthIteration r t L)
    (w : Arc n B.degree (B.inputLanes r t) → ℕ) : Prop where
  /-- Each terminal tensor owns the iterated block divisor many original tensors. -/
  card : ∀ i u, Nat.card {x // (plan.paths i).place x = u} = divisor B.degrees ^ t
  /-- Some summand exists. -/
  nonempty : Nonempty plan.Index
  /-- Every input network with the widths `w` expands through the same data. -/
  expand : ∀ N : L.Network K, N.width = w →
    ∃ M : (i : plan.Index) → (plan.final i).Network K,
      (∀ i, (M i).width = plan.finalWidth i) ∧
      B.IterationDecision v r t L N plan.Index plan.final M plan.paths plan.decoder ∧
      (∀ i, (plan.paths i).MatchesGridWords B v N (M i) (plan.decoder.write i)) ∧
      N.value = ∑ i, (M i).value ∧
      (∀ i, Nonempty (KernelWidthHistory N.width (M i).width (B.kernelGrowth ^ t))) ∧
      (∀ i old, Nonempty ((eval : PreparedContraction N (M i) (plan.paths i).place
        ((plan.paths i).terminalRecords old).Address) ×
          AddressedEvaluation N (M i) (plan.paths i).place
            ((plan.paths i).terminalRecords old).Address ×
          RefreshNumbering.Coverage (degree := B.degree) (graph := B.graph) eval
            ((plan.paths i).recordTransfer old) (plan.paths i).refreshOrigins ×
          (0 < t → OriginalPortRecords eval) ×
          PLift (eval.BoundsFieldWidths (B.kernelGrowth ^ t)))) ∧
      (∀ i, EnergyPath (divisor B.degrees) B.charge t (n * 2 ^ B.inputLanes r t : ℕ)
        N.energy (B.outputBases t n * 2 ^ r : ℕ) (M i).energy) ∧
      (∀ W, (∀ e, N.width e ≤ W) → ∀ i e, (M i).width e + 1 ≤ B.fieldGrowth ^ t * (W + 1))

variable (B)

/-- Choose one expansion plan for all networks with the given input widths. Iteration
is possible because a block fixes its output widths before seeing the input tensors. -/
theorem exists_widthIteration_selects (v : B.Valid) (r t : ℕ) {n : ℕ} (hn : 0 < n)
    (L : Level n B.degree (B.inputLanes r t)) (w : Arc n B.degree (B.inputLanes r t) → ℕ) :
    ∃ plan : B.WidthIteration r t L, plan.Selects v w := by
  classical
  induction t generalizing n with
  | zero =>
    refine ⟨⟨Unit, inferInstance, fun _ => L, fun _ => .nil L, emptyDecoder, fun _ => w⟩,
      fun _ u => VertexPlacement.card_equiv (Equiv.refl _) u, ⟨()⟩, ?_⟩
    intro N hN
    refine ⟨fun _ => N, fun _ => hN, .nil L N, fun _ => rfl, ?_,
      fun _ => ⟨KernelWidthHistory.identity N.width⟩,
      fun _ old => ⟨PreparedContraction.identity N old.Address,
        AddressedEvaluation.identity N old.Address,
        RefreshNumbering.Coverage.empty _ (RecordTransfer.identity old),
        fun h => (Nat.not_lt_zero _ h).elim,
        ⟨PreparedContraction.boundsFieldWidths_identity N old.Address⟩⟩, ?_, ?_⟩
    · change N.value = ∑ _ : Unit, N.value
      simp
    · intro _
      exact .nil (Nat.cast_nonneg _) (by unfold WidthNetwork.energy; positivity)
    · intro W hw _ e
      simpa using Nat.add_le_add_right (hw e) 1
  | succ t ih =>
    obtain ⟨J, fj, A, block, first, cw, _, ⟨origin⟩, spec⟩ := B.weighted_block_widthOnly v hn L w
    have hn' : 0 < B.nextBases n := hn.trans_le (B.le_nextBases n)
    choose later selects using fun j => ih hn' (A j) (cw j)
    let joined (k : (j : J) × (later j).Index) :=
      VertexIteration.cons (block k.1) ((later k.1).paths k.2)
    refine ⟨⟨(j : J) × (later j).Index, inferInstance, fun k => (later k.1).final k.2, joined,
      first.pair fun j => (later j).decoder, fun k => (later k.1).finalWidth k.2⟩,
      fun i => (joined i).card_fiber,
      ⟨⟨origin, Classical.choice (selects origin).nonempty⟩⟩, ?_⟩
    intro N hN
    obtain ⟨H, hH, decision, choices, value, fields, firstEvaluations, energy, widths⟩ :=
      spec N hN
    choose M hM decisions chosen vals kernels finalEvaluations paths ws using
      fun j => (selects j).expand (H j) (hH j)
    refine ⟨fun k => M k.1 k.2, fun k => hM k.1 k.2, .cons decision decisions, ?_, ?_, ?_, ?_,
      ?_, ?_⟩
    · rintro ⟨i, j⟩
      obtain ⟨sel, words, grid⟩ := choices i
      exact ⟨H i, sel, words, fun _ => grid, chosen i j⟩
    · apply value.trans
      rw [Fintype.sum_sigma]
      exact sum_congr rfl fun j _ => vals j
    · rintro ⟨j, k⟩
      obtain ⟨before⟩ := fields j
      obtain ⟨after⟩ := kernels j k
      rw [pow_succ]
      exact ⟨before.append after⟩
    · rintro ⟨j, k⟩ old
      obtain ⟨preparedBefore, before, beforeCover, originalPorts, beforeWidths⟩ :=
        firstEvaluations j old
      let previous := (block j).terminalRecords old
      obtain ⟨preparedAfter, after, afterCover, _, afterWidths⟩ := finalEvaluations j k previous
      obtain ⟨firstKernel⟩ := fields j
      obtain ⟨lastKernel⟩ := kernels j k
      let transfer := ((later j).paths k).recordTransfer previous
      refine ⟨preparedBefore.append preparedAfter transfer.embedAt transfer.recover,
        before.append after transfer.embedAt (fun _ => id), beforeCover.append afterCover,
        fun _ => originalPorts.append preparedAfter transfer, ⟨?_⟩⟩
      rw [pow_succ]
      exact beforeWidths.down.append afterWidths.down firstKernel lastKernel.growth_pos
        transfer.embedAt transfer.recover
    · rintro ⟨j, k⟩
      apply EnergyPath.cons (Nat.cast_nonneg _) _ _ (energy j) (paths j k)
      · unfold WidthNetwork.energy
        positivity
      · have hd := v.positions
        have hpos : (0 : ℝ) < divisor B.degrees := by
          exact_mod_cast (by omega : 0 < divisor B.degrees)
        apply (le_div_iff₀ hpos).2
        exact_mod_cast (B.positions_eq n (B.inputLanes r t)).symm.le
    · intro W hw k e
      let a := B.fieldGrowth * (W + 1)
      have ha : 0 < a := by dsimp [a, fieldGrowth]; positivity
      have hw' (e) : (H k.1).width e ≤ a - 1 := by have := widths W hw k.1 e; omega
      have h := ws k.1 (a - 1) hw' k.2 e
      rw [Nat.sub_add_cancel ha] at h
      simpa only [a, pow_succ, Nat.mul_assoc] using h

/-- The same selected weighted summands carry the fixed-grid descriptor of every refresh
along their chronological private words. -/
theorem weighted_iteration_decision_with_grid (v : B.Valid) (r t : ℕ)
    {n : ℕ} (hn : 0 < n) (L : Level n B.degree (B.inputLanes r t)) (N : L.Network K) :
    ∃ (I : Type) (_ : Fintype I) (F : I → Level (B.outputBases t n) B.degree r)
      (M : (i : I) → (F i).Network K)
      (placement : (i : I) → VertexIteration B r t L (F i)),
      ∃ decoder : SelectionDecoder (B.IterationTape r t n) I,
      B.IterationDecision v r t L N I F M placement decoder ∧
      (∀ i, (placement i).MatchesGridWords B v N (M i) (decoder.write i)) ∧
      N.value = ∑ i, (M i).value ∧
      (∀ i v, Nat.card {u // (placement i).place u = v} = divisor B.degrees ^ t) ∧
      (∀ i, Nonempty (KernelWidthHistory N.width (M i).width (B.kernelGrowth ^ t))) ∧
      (∀ i old, Nonempty ((eval : PreparedContraction N (M i) (placement i).place
        ((placement i).terminalRecords old).Address) ×
          AddressedEvaluation N (M i) (placement i).place
            ((placement i).terminalRecords old).Address ×
          RefreshNumbering.Coverage (degree := B.degree) (graph := B.graph) eval
            ((placement i).recordTransfer old) (placement i).refreshOrigins ×
          (0 < t → OriginalPortRecords eval) ×
          PLift (eval.BoundsFieldWidths (B.kernelGrowth ^ t)))) ∧
      (∀ i, EnergyPath (divisor B.degrees) B.charge t (n * 2 ^ B.inputLanes r t : ℕ)
        N.energy (B.outputBases t n * 2 ^ r : ℕ) (M i).energy) ∧
      (∀ W, (∀ e, N.width e ≤ W) → ∀ i e, (M i).width e + 1 ≤ B.fieldGrowth ^ t * (W + 1)) ∧
      Nonempty I := by
  obtain ⟨plan, selects⟩ := B.exists_widthIteration_selects v r t hn L N.width
  obtain ⟨M, _, decision, grid, value, kernels, evaluations, energy, widths⟩ :=
    selects.expand N rfl
  exact ⟨plan.Index, plan.fintype, plan.final, M, plan.paths, plan.decoder, decision, grid,
    value, selects.card, kernels, evaluations, energy, widths, selects.nonempty⟩

/-- A partial decoder selects every summand exactly once from its sequence of private words. -/
theorem weighted_iteration_decision (v : B.Valid) (r t : ℕ)
    {n : ℕ} (hn : 0 < n) (L : Level n B.degree (B.inputLanes r t)) (N : L.Network K) :
    ∃ (I : Type) (_ : Fintype I) (F : I → Level (B.outputBases t n) B.degree r)
      (M : (i : I) → (F i).Network K)
      (placement : (i : I) → VertexIteration B r t L (F i)),
      ∃ decoder : SelectionDecoder (B.IterationTape r t n) I,
      B.IterationDecision v r t L N I F M placement decoder ∧
      (∀ i, (placement i).MatchesWords B v N (M i) (decoder.write i)) ∧
      N.value = ∑ i, (M i).value ∧
      (∀ i v, Nat.card {u // (placement i).place u = v} = divisor B.degrees ^ t) ∧
      (∀ i, Nonempty (KernelWidthHistory N.width (M i).width (B.kernelGrowth ^ t))) ∧
      (∀ i old, Nonempty ((eval : PreparedContraction N (M i) (placement i).place
        ((placement i).terminalRecords old).Address) ×
          AddressedEvaluation N (M i) (placement i).place
            ((placement i).terminalRecords old).Address ×
          RefreshNumbering.Coverage (degree := B.degree) (graph := B.graph) eval
            ((placement i).recordTransfer old) (placement i).refreshOrigins ×
          (0 < t → OriginalPortRecords eval) ×
          PLift (eval.BoundsFieldWidths (B.kernelGrowth ^ t)))) ∧
      (∀ i, EnergyPath (divisor B.degrees) B.charge t (n * 2 ^ B.inputLanes r t : ℕ)
        N.energy (B.outputBases t n * 2 ^ r : ℕ) (M i).energy) ∧
      ∀ W, (∀ e, N.width e ≤ W) → ∀ i e, (M i).width e + 1 ≤ B.fieldGrowth ^ t * (W + 1) := by
  obtain ⟨I, finite, F, M, paths, decoder, decision, words, hvalue, fibers, widths,
    evaluations, energy, width, _⟩ := B.weighted_iteration_decision_with_grid v r t hn L N
  exact ⟨I, finite, F, M, paths, decoder, decision,
    (fun i => VertexIteration.MatchesAnnotatedWords.matchesWords B (words i)),
    hvalue, fibers, widths, evaluations, energy, width⟩

/-- A partial decoder selects every summand exactly once from its sequence of private words. -/
theorem weighted_iteration_decoded (v : B.Valid) (r t : ℕ)
    {n : ℕ} (hn : 0 < n) (L : Level n B.degree (B.inputLanes r t)) (N : L.Network K) :
    ∃ (I : Type) (_ : Fintype I) (F : I → Level (B.outputBases t n) B.degree r)
      (M : (i : I) → (F i).Network K)
      (placement : (i : I) → VertexIteration B r t L (F i)),
      ∃ decoder : SelectionDecoder (B.IterationTape r t n) I,
      (∀ i, (placement i).MatchesWords B v N (M i) (decoder.write i)) ∧
      N.value = ∑ i, (M i).value ∧
      (∀ i v, Nat.card {u // (placement i).place u = v} = divisor B.degrees ^ t) ∧
      (∀ i, Nonempty (KernelWidthHistory N.width (M i).width (B.kernelGrowth ^ t))) ∧
      (∀ i old, Nonempty ((eval : PreparedContraction N (M i) (placement i).place
        ((placement i).terminalRecords old).Address) ×
          AddressedEvaluation N (M i) (placement i).place
            ((placement i).terminalRecords old).Address ×
          RefreshNumbering.Coverage (degree := B.degree) (graph := B.graph) eval
            ((placement i).recordTransfer old) (placement i).refreshOrigins ×
          (0 < t → OriginalPortRecords eval) ×
          PLift (eval.BoundsFieldWidths (B.kernelGrowth ^ t)))) ∧
      (∀ i, EnergyPath (divisor B.degrees) B.charge t (n * 2 ^ B.inputLanes r t : ℕ)
        N.energy (B.outputBases t n * 2 ^ r : ℕ) (M i).energy) ∧
      ∀ W, (∀ e, N.width e ≤ W) → ∀ i e, (M i).width e + 1 ≤ B.fieldGrowth ^ t * (W + 1) := by
  obtain ⟨I, fi, F, M, place, decoder, _, spec⟩ := B.weighted_iteration_decision v r t hn L N
  exact ⟨I, fi, F, M, place, decoder, spec⟩

/-- The same weighted family carries all physical block selections and prepared evaluations. -/
theorem weighted_iteration_selected (v : B.Valid) (r t : ℕ)
    {n : ℕ} (hn : 0 < n) (L : Level n B.degree (B.inputLanes r t)) (N : L.Network K) :
    ∃ (I : Type) (_ : Fintype I) (F : I → Level (B.outputBases t n) B.degree r)
      (M : (i : I) → (F i).Network K)
      (placement : (i : I) → VertexIteration B r t L (F i)),
      (∀ i, (placement i).HasSelections B v N (M i)) ∧ N.value = ∑ i, (M i).value ∧
      (∀ i v, Nat.card {u // (placement i).place u = v} = divisor B.degrees ^ t) ∧
      (∀ i, Nonempty (KernelWidthHistory N.width (M i).width (B.kernelGrowth ^ t))) ∧
      (∀ i old, Nonempty ((eval : PreparedContraction N (M i) (placement i).place
        ((placement i).terminalRecords old).Address) ×
          AddressedEvaluation N (M i) (placement i).place
            ((placement i).terminalRecords old).Address ×
          RefreshNumbering.Coverage (degree := B.degree) (graph := B.graph) eval
            ((placement i).recordTransfer old) (placement i).refreshOrigins ×
          (0 < t → OriginalPortRecords eval) ×
          PLift (eval.BoundsFieldWidths (B.kernelGrowth ^ t)))) ∧
      (∀ i, EnergyPath (divisor B.degrees) B.charge t (n * 2 ^ B.inputLanes r t : ℕ)
        N.energy (B.outputBases t n * 2 ^ r : ℕ) (M i).energy) ∧
      ∀ W, (∀ e, N.width e ≤ W) → ∀ i e, (M i).width e + 1 ≤ B.fieldGrowth ^ t * (W + 1) := by
  obtain ⟨I, fin, F, M, place, _, chosen, rest⟩ := B.weighted_iteration_decoded v r t hn L N
  exact ⟨I, fin, F, M, place, fun i => (chosen i).hasSelections B, rest⟩

/-- The exact weighted iteration retains every refresh map and, at positive
depth, the original port records of the same selected evaluation. The kernel
growth bounds each actual prepared word. -/
theorem weighted_iteration_with_ports (v : B.Valid) (r t : ℕ)
    {n : ℕ} (hn : 0 < n) (L : Level n B.degree (B.inputLanes r t)) (N : L.Network K) :
    ∃ (I : Type) (_ : Fintype I) (F : I → Level (B.outputBases t n) B.degree r)
      (M : (i : I) → (F i).Network K)
      (placement : (i : I) → VertexIteration B r t L (F i)),
      N.value = ∑ i, (M i).value ∧
      (∀ i v, Nat.card {u // (placement i).place u = v} = divisor B.degrees ^ t) ∧
      (∀ i, Nonempty (KernelWidthHistory N.width (M i).width (B.kernelGrowth ^ t))) ∧
      (∀ i old, Nonempty ((eval : PreparedContraction N (M i) (placement i).place
        ((placement i).terminalRecords old).Address) ×
          AddressedEvaluation N (M i) (placement i).place
            ((placement i).terminalRecords old).Address ×
          RefreshNumbering.Coverage (degree := B.degree) (graph := B.graph) eval
            ((placement i).recordTransfer old) (placement i).refreshOrigins ×
          (0 < t → OriginalPortRecords eval) ×
          PLift (eval.BoundsFieldWidths (B.kernelGrowth ^ t)))) ∧
      (∀ i, EnergyPath (divisor B.degrees) B.charge t (n * 2 ^ B.inputLanes r t : ℕ)
        N.energy (B.outputBases t n * 2 ^ r : ℕ) (M i).energy) ∧
      ∀ W, (∀ e, N.width e ≤ W) → ∀ i e, (M i).width e + 1 ≤ B.fieldGrowth ^ t * (W + 1) := by
  obtain ⟨I, f, F, M, placement, _, rest⟩ := B.weighted_iteration_selected v r t hn L N
  exact ⟨I, f, F, M, placement, rest⟩

/-- The exact weighted iteration with every original refresh map and its literal arguments. -/
theorem weighted_iteration_covered (v : B.Valid) (r t : ℕ)
    {n : ℕ} (hn : 0 < n) (L : Level n B.degree (B.inputLanes r t)) (N : L.Network K) :
    ∃ (I : Type) (_ : Fintype I) (F : I → Level (B.outputBases t n) B.degree r)
      (M : (i : I) → (F i).Network K)
      (placement : (i : I) → VertexIteration B r t L (F i)),
      N.value = ∑ i, (M i).value ∧
      (∀ i v, Nat.card {u // (placement i).place u = v} = divisor B.degrees ^ t) ∧
      (∀ i, Nonempty (KernelWidthHistory N.width (M i).width (B.kernelGrowth ^ t))) ∧
      (∀ i old, Nonempty ((eval : PreparedContraction N (M i) (placement i).place
        ((placement i).terminalRecords old).Address) ×
          AddressedEvaluation N (M i) (placement i).place
            ((placement i).terminalRecords old).Address ×
          RefreshNumbering.Coverage (degree := B.degree) (graph := B.graph) eval
            ((placement i).recordTransfer old) (placement i).refreshOrigins)) ∧
      (∀ i, EnergyPath (divisor B.degrees) B.charge t (n * 2 ^ B.inputLanes r t : ℕ)
        N.energy (B.outputBases t n * 2 ^ r : ℕ) (M i).energy) ∧
      ∀ W, (∀ e, N.width e ≤ W) → ∀ i e, (M i).width e + 1 ≤ B.fieldGrowth ^ t * (W + 1) := by
  obtain ⟨I, fi, F, M, place, sum, fibers, fields, eval, energy, widths⟩ :=
    B.weighted_iteration_with_ports v r t hn L N
  refine ⟨I, fi, F, M, place, sum, fibers, fields, ?_, energy, widths⟩
  intro i old
  obtain ⟨prepared, addressed, covered, _, _⟩ := eval i old
  exact ⟨prepared, addressed, covered⟩

/-- Flatten the summands while retaining the exact vertex ownership and physical
energy history of every selected terminal network. -/
theorem weighted_iteration (v : B.Valid) (r t : ℕ)
    {n : ℕ} (hn : 0 < n) (L : Level n B.degree (B.inputLanes r t)) (N : L.Network K) :
    ∃ (I : Type) (_ : Fintype I) (F : I → Level (B.outputBases t n) B.degree r)
      (M : (i : I) → (F i).Network K)
      (placement : (i : I) → VertexIteration B r t L (F i)),
      N.value = ∑ i, (M i).value ∧
      (∀ i v, Nat.card {u // (placement i).place u = v} = divisor B.degrees ^ t) ∧
      (∀ i, Nonempty (KernelWidthHistory N.width (M i).width (B.kernelGrowth ^ t))) ∧
      (∀ i old, Nonempty (AddressedEvaluation N (M i) (placement i).place
        ((placement i).terminalRecords old).Address ×
          PreparedContraction N (M i) (placement i).place
            ((placement i).terminalRecords old).Address)) ∧
      (∀ i, EnergyPath (divisor B.degrees) B.charge t (n * 2 ^ B.inputLanes r t : ℕ)
        N.energy (B.outputBases t n * 2 ^ r : ℕ) (M i).energy) ∧
      ∀ W, (∀ e, N.width e ≤ W) → ∀ i e, (M i).width e + 1 ≤ B.fieldGrowth ^ t * (W + 1) := by
  obtain ⟨I, fi, F, M, place, value, fibers, fields, evaluate, energy, widths⟩ :=
    B.weighted_iteration_covered v r t hn L N
  refine ⟨I, fi, F, M, place, value, fibers, fields, ?_, energy, widths⟩
  intro i old
  obtain ⟨eval, addressed, _⟩ := evaluate i old
  exact ⟨addressed, eval⟩

/-- A uniform bound on total wire width and on each terminal field in an exact
expansion with vertex ownership at every depth. -/
def BoundsIterations (C : ℝ) : Prop :=
  ∀ (r t n : ℕ) (_ : 0 < n)
    (L : Level n B.degree (B.inputLanes r t)) (N : L.Network K),
    ∃ (I : Type) (_ : Fintype I) (F : I → Level (B.outputBases t n) B.degree r)
      (M : (i : I) → (F i).Network K)
      (placement : (i : I) → VertexIteration B r t L (F i)),
      N.value = ∑ i, (M i).value ∧
      (∀ i v, Nat.card {u // (placement i).place u = v} = divisor B.degrees ^ t) ∧
      (∀ i, (2 : ℝ) ^ t * (∑ e, ((M i).width e : ℝ)) ≤
        √N.energy + C * (n * 2 ^ B.inputLanes r t : ℕ)) ∧
      ∀ W, (∀ e, N.width e ≤ W) → ∀ i e,
        (M i).width e + 1 ≤ B.fieldGrowth ^ t * (W + 1)

/-- The iterated wire bound, retaining every intermediate field along the same
weighted summands and vertex histories. -/
def BoundsKernelIterations (C : ℝ) : Prop :=
  ∀ (r t n : ℕ) (_ : 0 < n)
    (L : Level n B.degree (B.inputLanes r t)) (N : L.Network K),
    ∃ (I : Type) (_ : Fintype I) (F : I → Level (B.outputBases t n) B.degree r)
      (M : (i : I) → (F i).Network K)
      (placement : (i : I) → VertexIteration B r t L (F i)),
      N.value = ∑ i, (M i).value ∧
      (∀ i v, Nat.card {u // (placement i).place u = v} = divisor B.degrees ^ t) ∧
      (∀ i, Nonempty (KernelWidthHistory N.width (M i).width (B.kernelGrowth ^ t))) ∧
      (∀ i, Nonempty (OwnedEvaluation N (M i) (placement i).place)) ∧
      (∀ i, (2 : ℝ) ^ t * (∑ e, ((M i).width e : ℝ)) ≤
        √N.energy + C * (n * 2 ^ B.inputLanes r t : ℕ)) ∧
      ∀ W, (∀ e, N.width e ≤ W) → ∀ i e,
        (M i).width e + 1 ≤ B.fieldGrowth ^ t * (W + 1)

/-- The iterated resource bound retaining typed reads at every selected terminal position. -/
def BoundsAddressedIterations (C : ℝ) : Prop :=
  ∀ (r t n : ℕ) (_ : 0 < n)
    (L : Level n B.degree (B.inputLanes r t)) (N : L.Network K),
    ∃ (I : Type) (_ : Fintype I) (F : I → Level (B.outputBases t n) B.degree r)
      (M : (i : I) → (F i).Network K)
      (placement : (i : I) → VertexIteration B r t L (F i)),
      N.value = ∑ i, (M i).value ∧
      (∀ i v, Nat.card {u // (placement i).place u = v} = divisor B.degrees ^ t) ∧
      (∀ i, Nonempty (KernelWidthHistory N.width (M i).width (B.kernelGrowth ^ t))) ∧
      (∀ i old, Nonempty (AddressedEvaluation N (M i) (placement i).place
        ((placement i).terminalRecords old).Address)) ∧
      (∀ i, (2 : ℝ) ^ t * (∑ e, ((M i).width e : ℝ)) ≤
        √N.energy + C * (n * 2 ^ B.inputLanes r t : ℕ)) ∧
      ∀ W, (∀ e, N.width e ≤ W) → ∀ i e,
        (M i).width e + 1 ≤ B.fieldGrowth ^ t * (W + 1)

/-- Iterated physical bounds with the fixed hidden choices and prepared words
of the very same terminal terms. -/
def BoundsPreparedIterations (C : ℝ) : Prop :=
  ∀ (r t n : ℕ) (_ : 0 < n)
    (L : Level n B.degree (B.inputLanes r t)) (N : L.Network K),
    ∃ (I : Type) (_ : Fintype I) (F : I → Level (B.outputBases t n) B.degree r)
      (M : (i : I) → (F i).Network K)
      (placement : (i : I) → VertexIteration B r t L (F i)),
      N.value = ∑ i, (M i).value ∧
      (∀ i v, Nat.card {u // (placement i).place u = v} = divisor B.degrees ^ t) ∧
      (∀ i, Nonempty (KernelWidthHistory N.width (M i).width (B.kernelGrowth ^ t))) ∧
      (∀ i old, Nonempty (AddressedEvaluation N (M i) (placement i).place
        ((placement i).terminalRecords old).Address ×
          PreparedContraction N (M i) (placement i).place
            ((placement i).terminalRecords old).Address)) ∧
      (∀ i, (2 : ℝ) ^ t * (∑ e, ((M i).width e : ℝ)) ≤
        √N.energy + C * (n * 2 ^ B.inputLanes r t : ℕ)) ∧
      ∀ W, (∀ e, N.width e ≤ W) → ∀ i e,
        (M i).width e + 1 ≤ B.fieldGrowth ^ t * (W + 1)

/-- The same constant controls the total terminal wire width at every depth
and for every initial tensor network. -/
theorem exists_prepared_iteration_width_bound (v : B.Valid) :
    ∃ C : ℝ, 0 ≤ C ∧ B.BoundsPreparedIterations C := by
  have hk : (2 : ℝ) < divisor B.degrees := by exact_mod_cast v.positions
  obtain ⟨C, hC, bound⟩ := exists_path_sqrt_bound (c := B.charge) hk
  refine ⟨C, hC, fun r t n hn L N => ?_⟩
  obtain ⟨I, fi, F, M, placement, value, sizes, kernels, evaluations, paths, width⟩ :=
    B.weighted_iteration v r t hn L N
  refine ⟨I, fi, F, M, placement, value, sizes, kernels, evaluations, fun i => ?_, width⟩
  exact (mul_le_mul_of_nonneg_left (M i).sum_width_le_sqrt_energy (by positivity)).trans
    (bound (paths i))

/-- Retain the original addressed interface on the same bounded terms. -/
theorem exists_addressed_iteration_width_bound (v : B.Valid) :
    ∃ C : ℝ, 0 ≤ C ∧ B.BoundsAddressedIterations C := by
  obtain ⟨C, hC, bound⟩ := B.exists_prepared_iteration_width_bound v
  refine ⟨C, hC, fun r t n hn L N => ?_⟩
  obtain ⟨I, fi, F, M, place, value, sizes, kernels, eval, wire, width⟩ := bound r t n hn L N
  exact ⟨I, fi, F, M, place, value, sizes, kernels,
    fun i old => (eval i old).map Prod.fst, wire, width⟩

/-- The same terms yield the ownership-only evaluator and its original wire bound. -/
theorem exists_kernel_iteration_width_bound (v : B.Valid) :
    ∃ C : ℝ, 0 ≤ C ∧ B.BoundsKernelIterations C := by
  obtain ⟨C, hC, bound⟩ := B.exists_addressed_iteration_width_bound v
  refine ⟨C, hC, fun r t n hn L N => ?_⟩
  obtain ⟨I, fi, F, M, place, value, sizes, kernels, eval, wire, width⟩ := bound r t n hn L N
  refine ⟨I, fi, F, M, place, value, sizes, kernels, ?_, wire, width⟩
  intro i
  obtain ⟨a⟩ := eval i (RecordFamily.original _)
  exact ⟨a.toOwned⟩

omit [DecidableEq D] in
/-- Project the intermediate-field version to the existing iterated output bound. -/
theorem BoundsKernelIterations.toBoundsIterations {C : ℝ} (h : B.BoundsKernelIterations C) :
    B.BoundsIterations C := by
  intro r t n hn L N
  obtain ⟨I, fi, F, M, placement, value, sizes, _, _, wire, width⟩ := h r t n hn L N
  exact ⟨I, fi, F, M, placement, value, sizes, wire, width⟩

/-- The same constant controls the total terminal wire width at every depth. -/
theorem exists_iteration_width_bound (v : B.Valid) :
    ∃ C : ℝ, 0 ≤ C ∧ B.BoundsIterations C := by
  obtain ⟨C, hC, bound⟩ := B.exists_kernel_iteration_width_bound v
  exact ⟨C, hC, bound.toBoundsIterations⟩

/-- Ports in characteristic two give one finite field, one block and a single
wire bound for all physical tensor networks and iteration depths. -/
theorem exists_binary_iteration (h : PartyTensor.HasPorts (AlgebraicClosure (ZMod 2))) :
    ∃ (e : ℕ) (_ : 0 < e) (D : Type) (_ : Fintype D) (_ : DecidableEq D)
      (B : BlockTables (GaloisField 2 e) D), B.Valid ∧ ∃ C : ℝ, 0 ≤ C ∧ B.BoundsIterations C := by
  obtain ⟨e, he, D, fi, de, B, v⟩ := exists_binary h
  exact ⟨e, he, D, fi, de, B, v, B.exists_iteration_width_bound v⟩

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.BlockTables
