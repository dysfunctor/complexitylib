/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinarySelectionDecoder
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedRefresh
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryAddressedRefresh
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryBlockTables
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryNetworkRefresh
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryBlockRefreshCoverage
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.WidthOnlyRefresh

/-!
# Weighted shrinking and refresh for fixed widths

Replace each terminal shrinking network by its full refresh expansion. Flattening
the two finite indices gives one history per contribution. The composed estimate
charges a quarter of the original energy and an additive multiple of its squared
position count. The input widths determine the common index, placements, final widths
and private decoder for all input networks. All terminal networks have the original degree.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.BlockTables

open Geometry SixPartyLayout RotationMap PortRefresh Finset Compressor

variable {K D : Type} [Field K] [Fintype D] [DecidableEq D] (B : BlockTables K D)

/-- Restored degree, also the input degree of the first shrinking stage. -/
def degree := 2 ^ B.degrees.headD B.port

/-- Number of bases after the final port bits have been incorporated. -/
def nextBases (n : ℕ) := beforeRefresh B.degrees n * 2 ^ B.port

omit [Field K] [DecidableEq D] in
/-- The number of bases scales linearly with the initial count. -/
theorem nextBases_eq_mul_one (n : ℕ) : B.nextBases n = n * B.nextBases 1 := by
  have h := beforeRefresh_scale B.degrees n 1
  rw [Nat.mul_one] at h
  rw [nextBases, h, Nat.mul_assoc, nextBases]

omit [Field K] [DecidableEq D] in
/-- Shrinking and port refresh can only increase the number of bases. -/
theorem le_nextBases (n : ℕ) : n ≤ B.nextBases n := by
  suffices h : n ≤ beforeRefresh B.degrees n from
    h.trans (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
  induction B.degrees generalizing n with
  | nil => exact le_rfl
  | cons j js ih => exact (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)).trans (ih _)

/-- Physical coefficient bounding every port field, including the external bundle. -/
def portFieldFactor := max (2 ^ B.port) (B.power + univ.sup (fun z => (B.table z).bound))

/-- Amplification of the maximum width plus one over all substeps of this block. -/
def fieldGrowth := (B.portFieldFactor + 1) * (B.grid.fieldFactor + 1) ^ B.degrees.length

/-- Amplification for all intermediate fields and map-copy counts within the block. -/
def kernelGrowth := BundlePlan.kernelFactor B.table * B.grid.kernelGrowth B.degrees

/-- Charge for shrinking followed by refresh, in units of the squared initial position count. -/
def charge : ℝ := B.refreshFactor * B.degrees.length * B.shrinkCharge + B.portCharge

omit [Field K] [DecidableEq D] in
/-- The position count divides exactly by the physical block divisor. -/
theorem positions_eq (n r : ℕ) : n * 2 ^ laneBits B.port r B.degrees =
    (B.nextBases n * 2 ^ r) * divisor B.degrees := by
  simpa only [finalBases_eq, nextBases] using block_positions n B.port r B.degrees

private theorem block_energy (v : B.Valid) {E mid last P Q : ℝ}
    (he : 0 ≤ E) (hq : 0 ≤ Q) (hpq : Q ≤ P)
    (shr : mid ≤ B.shrinkRate ^ B.degrees.length * E + B.degrees.length * B.shrinkCharge * P ^ 2)
    (ref : last ≤ B.refreshFactor * mid + B.portCharge * Q ^ 2) :
    last ≤ E / 4 + B.charge * P ^ 2 := by
  have a := mul_le_mul_of_nonneg_left shr v.refreshNonneg
  have b := mul_le_mul_of_nonneg_right v.quarter he
  have c := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq hpq 2) (Nat.cast_nonneg B.portCharge)
  unfold charge
  linarith only [a, b, c, ref]

/-- Raw shrinking guesses and indexed refresh choices belonging to this very summand. -/
structure BlockSelection (v : B.Valid) {n r : ℕ}
    {L : Level n B.degree (laneBits B.port r B.degrees)}
    {F : Level (B.nextBases n) B.degree r}
    (place : BlockVertexHistory B.graph v.portOrder v.loopless B.slots B.degrees L F)
    (N : L.Network K) (M : F.Network K) where
  middle : place.middle.Network K
  tape : PayloadTape (guessRows B.port r B.degrees n)
  matched : MatchesGuessTape B.grid place.shrinking N middle tape
  term : (RefreshNumbering.plan place.middle middle).PortTerm (G := B.graph) (K := K)
  indexed : term.IndexedPayload B.degree B.resolution B.power B.portRate B.portCharge
  output : HEq M
    (RefreshNumbering.termNetwork place.middle middle v.portOrder v.loopless B.slots term)
  growth : ∀ W, (∀ a, N.width a ≤ W) → ∀ a, M.width a + 1 ≤ B.fieldGrowth * (W + 1)

/-- Sizes and coordinates of both private inputs are fixed before selecting a summand. -/
abbrev SelectionTape (n r : ℕ) :=
  PayloadTape (guessRows B.port r B.degrees n) ×
    ((Fin (beforeRefresh B.degrees n) × BitString r) → (Fin (2 ^ B.port) × D) → ℕ)

/-- The shrinking words and the actual refresh indices attached to a physical block. -/
def BlockSelection.words {v : B.Valid} {n r : ℕ}
    {L : Level n B.degree (laneBits B.port r B.degrees)}
    {F : Level (B.nextBases n) B.degree r}
    {place : BlockVertexHistory B.graph v.portOrder v.loopless B.slots B.degrees L F}
    {N : L.Network K} {M : F.Network K} (sel : B.BlockSelection v place N M) :
    B.SelectionTape n r := (sel.tape, fun x e => ((sel.indexed.indices x).val e).val)

/-- The physical decomposition of a weighted block decoder. The shrinking result determines
both the input network and the raw index used by the refresh decoder. -/
inductive BlockDecision (v : B.Valid) {n r : ℕ} {L : Level n B.degree (laneBits B.port r B.degrees)}
    (N : L.Network K) : (I : Type) → (F : I → Level (B.nextBases n) B.degree r) →
    ((i : I) → (F i).Network K) →
    ((i : I) → BlockVertexHistory B.graph v.portOrder v.loopless B.slots B.degrees L (F i)) →
    SelectionDecoder (B.SelectionTape n r) I → Prop where
  | pair {I : Type} {J : I → Type}
      {F : I → Level (beforeRefresh B.degrees n) (2 ^ B.port) (B.port + r)}
      {M : (i : I) → (F i).Network K}
      {paths : (i : I) → ShrinkVertexHistory B.port r B.degrees L (F i)}
      {codec : PayloadCodec (guessRows B.port r B.degrees n) I}
      (decision : ShrinkDecisionTree B.grid B.port r B.degrees L N I F M paths codec)
      (matched : ∀ i, MatchesGuessTape B.grid (paths i) N (M i) (codec.write i))
      (widths : ∀ W, (∀ e, N.width e ≤ W) → ∀ i e,
        (M i).width e + 1 ≤ (B.grid.fieldFactor + 1) ^ B.degrees.length * (W + 1))
      (raw : ∀ i, (RefreshNumbering.plan (F i) (M i)).RawIndex B.table B.degree
        B.portRate B.portCharge (J i))
      {out : (i : I) → J i → ((F i).refresh B.graph v.portOrder v.loopless B.slots).Network K}
      (selected : (i : I) → J i → (RefreshNumbering.plan (F i) (M i)).PortTerm (G := B.graph)
        (K := K))
      (agrees : ∀ i k, out i k =
        RefreshNumbering.termNetwork (F i) (M i) v.portOrder v.loopless B.slots (selected i k))
      (indexed : ∀ i k, (selected i k).IndexedPayload B.degree B.resolution B.power
        B.portRate B.portCharge)
      (readback : ∀ i k x e, (((indexed i k).indices x).val e).val = ((raw i).rows k x).val e)
      (growth : ∀ W, (∀ e, N.width e ≤ W) → ∀ (v : Sigma J) e,
        (out v.1 v.2).width e + 1 ≤ B.fieldGrowth * (W + 1)) :
      BlockDecision v N (Sigma J) (fun a => (F a.1).refresh B.graph v.portOrder v.loopless B.slots)
        (fun a => out a.1 a.2) (fun a => ⟨F a.1, paths a.1, rfl⟩)
        ((SelectionDecoder.shrinking codec).pair fun i => SelectionDecoder.refresh (raw i))

/-- This exact selected term comes from the fixed port grid. Each descriptor is indexed by
the direction of the original pre-refresh widths. -/
def BlockSelection.FollowsFixedGrid {v : B.Valid} {n r : ℕ}
    {L : Level n B.degree (laneBits B.port r B.degrees)}
    {F : Level (B.nextBases n) B.degree r}
    {place : BlockVertexHistory B.graph v.portOrder v.loopless B.slots B.degrees L F}
    {N : L.Network K} {M : F.Network K} (sel : B.BlockSelection v place N M) : Prop :=
  let plan := RefreshNumbering.plan place.middle sel.middle
  ∃ dir : _ → RefreshTie (Fin (2 ^ B.port)) → Fin (B.resolution + 1),
    (∀ x a, (dir x a).val = WireEnergyGrid.direction (plan.blockWidth x a)
      (Finset.univ.sup (plan.blockWidth x)) B.resolution B.power) ∧
    sel.term.FollowsGrid B.slot₀ B.table dir

/-- The block index, output levels, placements, decoder and output widths depend only on
the incoming widths. Each network with those widths expands over this same index. -/
theorem weighted_block_widthOnly (v : B.Valid) {n r : ℕ} (hn : 0 < n)
    (L : Level n B.degree (laneBits B.port r B.degrees))
    (w : Arc n B.degree (laneBits B.port r B.degrees) → ℕ) :
    let P := n * 2 ^ laneBits B.port r B.degrees
    ∃ (I : Type) (_ : Fintype I) (F : I → Level (B.nextBases n) B.degree r)
      (placement : (i : I) →
        BlockVertexHistory B.graph v.portOrder v.loopless B.slots B.degrees L (F i))
      (decoder : SelectionDecoder (B.SelectionTape n r) I)
      (cw : I → Arc (B.nextBases n) B.degree r → ℕ),
      (∀ i u, Nat.card {x // (placement i).place x = u} = divisor B.degrees) ∧
      Nonempty I ∧
      ∀ N : L.Network K, N.width = w →
      ∃ M : (i : I) → (F i).Network K,
        (∀ i, (M i).width = cw i) ∧
        B.BlockDecision v N I F M placement decoder ∧
        (∀ i, ∃ sel : B.BlockSelection v (placement i) N (M i),
          sel.words B = decoder.write i ∧ sel.FollowsFixedGrid B) ∧
        N.value = ∑ i, (M i).value ∧
        (∀ i, Nonempty (KernelWidthHistory N.width (M i).width B.kernelGrowth)) ∧
        (∀ i old, Nonempty ((eval : PreparedContraction N (M i) (placement i).place
          ((placement i).terminalRecords old).Address) ×
            AddressedEvaluation N (M i) (placement i).place
              ((placement i).terminalRecords old).Address ×
            RefreshNumbering.Coverage (degree := B.degree) (graph := B.graph) eval
              ((placement i).recordTransfer old) (fun _ => Unit) × OriginalPortRecords eval ×
            PLift (eval.BoundsFieldWidths B.kernelGrowth))) ∧
        (∀ i, (M i).energy ≤ N.energy / 4 + B.charge * (P : ℝ) ^ 2) ∧
        (∀ W, (∀ e, N.width e ≤ W) → ∀ i e, (M i).width e + 1 ≤ B.fieldGrowth * (W + 1)) := by
  classical
  have tree := hasRoutingTree supplyNumbers B.graph v.portOrder v.loopless B.slots B.degrees L
  obtain ⟨I, fi, F, histories, codec, cw, _, _, ⟨first⟩, spec⟩ :=
    weighted_history_widthOnly B.grid v.shrinking
      v.shrinkNonneg v.shrinkLt.le v.chargeNonneg B.degrees v.admissible hn L w tree
  choose m dec cw' positive later using
    fun i => (F i).refresh_networks_widthOnly (cw i) B.graph
    v.portOrder v.loopless v.slotsFit B.slots B.slot₀ B.table v.refresh
  let next (i : I) := (F i).refresh B.graph v.portOrder v.loopless B.slots
  let history (i : I) : BlockVertexHistory B.graph v.portOrder v.loopless B.slots
      B.degrees L (next i) := ⟨F i, histories i, rfl⟩
  let decoder := (SelectionDecoder.shrinking codec).pair dec
  refine ⟨(i : I) × Fin (m i), inferInstance, fun k => next k.1, fun k => history k.1, decoder,
    fun k => cw' k.1 k.2, fun k => (history k.1).card_fiber, ⟨⟨first, ⟨0, positive first⟩⟩⟩, ?_⟩
  intro N hN
  obtain ⟨M, hM, decision, matched, sum, fields, evaluations, energy, widths⟩ := spec N hN
  choose out raw hraw hout eq kernels en terms width using fun i => later i (M i) (hM i)
  choose selected agrees grid indexed readback using fun i k => terms i k
  have growth (W : ℕ) (hw : ∀ e, N.width e ≤ W) (k : (i : I) × Fin (m i)) (e) :
      (out k.1 k.2).width e + 1 ≤ B.fieldGrowth * (W + 1) := by
    let a := (B.grid.fieldFactor + 1) ^ B.degrees.length * (W + 1)
    have ha : 0 < a := by dsimp [a]; positivity
    have hw' (e) : (M k.1).width e ≤ a - 1 := by have := widths W hw k.1 e; omega
    have h := width k.1 (a - 1) hw' k.2 e
    rw [Nat.sub_add_cancel ha] at h
    calc
      _ ≤ a * B.portFieldFactor + 1 := Nat.add_le_add_right h 1
      _ ≤ a * B.portFieldFactor + a := Nat.add_le_add_left ha _
      _ = _ := by dsimp only [a, fieldGrowth]; ring
  have block : B.BlockDecision v N ((i : I) × Fin (m i)) (fun k => next k.1)
      (fun k => out k.1 k.2) (fun k => history k.1) decoder := by
    change B.BlockDecision v N _ _ _ _ ((SelectionDecoder.shrinking codec).pair dec)
    rw [← funext hraw]
    exact BlockDecision.pair decision matched widths raw selected agrees indexed readback growth
  refine ⟨fun k => out k.1 k.2, fun k => hout k.1 k.2, block, ?_, ?_, ?_, ?_, ?_, growth⟩
  · rintro ⟨i, k⟩
    refine ⟨⟨M i, codec.write i, matched i, selected i k, indexed i k, heq_of_eq (agrees i k),
      fun W hw => growth W hw ⟨i, k⟩⟩, Prod.ext rfl ?_, (raw i).direction,
      (raw i).direction_eq, grid i k⟩
    change _ = (dec i).write k
    rw [← hraw i]
    exact funext fun x => funext fun e => readback i k x e
  · apply sum.trans
    rw [Fintype.sum_sigma]
    exact sum_congr rfl fun i _ => eq i
  · rintro ⟨i, t⟩
    obtain ⟨before⟩ := fields i
    obtain ⟨after⟩ := kernels i t
    exact ⟨before.append after⟩
  · rintro ⟨i, t⟩ old
    obtain ⟨before, preparedBefore, ports, beforeWidths⟩ := evaluations i old
    obtain ⟨beforeKernel⟩ := fields i
    obtain ⟨afterKernel⟩ := kernels i t
    have hDegrees : B.degrees ≠ [] := by
      intro empty
      have h := v.positions
      rw [empty, divisor] at h
      omega
    let term := selected i t
    have same : out i t = _ := agrees i t
    let after := RefreshNumbering.addressedTerm (hn := v.portOrder) (nl := v.loopless)
      (slots := B.slots) term
    let preparedAfter := (history i).refreshEvaluator old (M i) term
    let transfer := (history i).refreshTransfer old
    let eval := preparedBefore.append preparedAfter transfer.embedAt transfer.recover
    let prior := RefreshNumbering.Coverage.empty (degree := B.degree) (graph := B.graph)
      preparedBefore ((histories i).recordTransfer old)
    let covered := prior.append ((history i).refreshCoverage old (M i) term)
    change Nonempty ((p : PreparedContraction N (out i t) (history i).place
        ((history i).terminalRecords old).Address) ×
      AddressedEvaluation N (out i t) (history i).place ((history i).terminalRecords old).Address ×
      RefreshNumbering.Coverage (degree := B.degree) (graph := B.graph) p
        ((history i).recordTransfer old) (fun _ => Unit) × OriginalPortRecords p ×
      PLift (p.BoundsFieldWidths B.kernelGrowth))
    rw [same] at afterKernel ⊢
    have afterWidths : preparedAfter.BoundsFieldWidths (BundlePlan.kernelFactor B.table) := by
      dsimp only [preparedAfter, BlockVertexHistory.refreshEvaluator]
      apply PreparedContraction.BoundsFieldWidths.rekey
      exact RefreshNumbering.preparedTerm_boundsFieldWidths (F i) (M i) v.portOrder v.loopless
        B.slots term afterKernel
    exact ⟨eval, before.append after transfer.embedAt (fun _ => Sum.inl),
      covered.reindex (fun _ => Function.Embedding.inl),
      (ports hDegrees).append preparedAfter transfer,
      ⟨beforeWidths.down.append afterWidths beforeKernel afterKernel.growth_pos
        transfer.embedAt transfer.recover⟩⟩
  · rintro ⟨i, t⟩
    have hp := B.positions_eq n r
    have hpos : 0 < divisor B.degrees := lt_trans (by decide) v.positions
    have hq : beforeRefresh B.degrees n * 2 ^ (B.port + r) ≤
        n * 2 ^ laneBits B.port r B.degrees := by
      rw [hp, ← refresh_positions]
      exact Nat.le_mul_of_pos_right _ hpos
    apply B.block_energy v _ (by positivity) _ (energy i) (en i t)
    · unfold WidthNetwork.energy
      positivity
    · exact_mod_cast hq

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.BlockTables
