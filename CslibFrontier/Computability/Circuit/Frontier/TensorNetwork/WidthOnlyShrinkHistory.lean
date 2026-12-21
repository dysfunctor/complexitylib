/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryMatchedWidths
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.WidthOnlyShrinkStep
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryOriginalPortRecords
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedFieldWidths
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryAddressedShrinking
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryRecordAddresses
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryShrinkDecisionTree
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryVertexHistory

/-!
# Weighted shrinking histories for fixed widths

Each step chooses a routing subtree and the next widths before reading the incoming
tensors. Iterating gives a common family of histories and one payload decoder. Only
the tensors assigned to the terminal levels depend on the input tensors.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane

open Geometry SixPartyLayout RotationMap PortRefresh Finset Compressor

/-- The degree requirements of successive shrinking steps. The final output is the port order. -/
@[expose] def AdmissibleDegrees {K : Type} (S : ShrinkGrid K) (ρ C : ℝ) (port : ℕ) :
    List ℕ → Prop
  | [] => True
  | j :: js =>
    let d := 2 ^ j
    let next := js.headD port
    (∀ e, 0 < slotCount (2 ^ (2 * d + 1) * d) d (2 ^ next) e) ∧
      BundleOrder.PhysicalBound S.rate S.allowance ρ C d next ∧ AdmissibleDegrees S ρ C port js

/-- Successive bounds on widths plus one compose by multiplying their growth factors. -/
theorem fieldGrowth_comp {E : Type} {w : E → ℕ} {x W f g : ℕ}
    (hf : 0 < f) (first : ∀ e, w e + 1 ≤ f * (W + 1))
    (later : ∀ R, (∀ e, w e ≤ R) → x + 1 ≤ g * (R + 1)) :
    x + 1 ≤ g * f * (W + 1) := by
  obtain ⟨R, h⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.mul_pos hf (Nat.succ_pos W)).ne'
  rw [Nat.mul_assoc, h]
  exact later R fun e => Nat.le_of_succ_le_succ ((first e).trans_eq h)

private theorem energy_cons_of_le {ρ C P Q E mid final : ℝ} {s : ℕ} (hr : 0 ≤ ρ) (hr' : ρ ≤ 1)
    (hc : 0 ≤ C) (hq : 0 ≤ Q) (hpq : Q ≤ P) (one : mid ≤ ρ * E + C * P ^ 2)
    (later : final ≤ ρ ^ s * mid + s * C * Q ^ 2) :
    final ≤ ρ ^ (s + 1) * E + (s + 1 : ℕ) * C * P ^ 2 := by
  have a := mul_le_mul_of_nonneg_left one (pow_nonneg hr s)
  have b := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq hpq 2)
    (show 0 ≤ (s : ℝ) * C by positivity)
  have c := mul_le_mul_of_nonneg_right (pow_le_one₀ hr hr' (n := s))
    (show 0 ≤ C * P ^ 2 by positivity)
  rw [pow_succ, Nat.cast_succ]
  linarith only [later, a, b, c]

theorem fieldWidth_succ_le {w W f : ℕ} (h : w ≤ (W + 1) * f) :
    w + 1 ≤ (f + 1) * (W + 1) := by
  rw [Nat.mul_comm, Nat.mul_succ]
  exact Nat.add_le_add h (Nat.succ_pos W)

variable {K D : Type} [Field K] {port d₀ pad suffix : ℕ}
    {ports : RotationMap (Fin (2 ^ port)) D} {slots : Slot D pad ≃ Fin d₀}

/-- Choose the terminal levels, histories, payload codec and final widths once for all
incoming networks of widths `w`. Each expansion retains the addressed evaluations, port
records and energy and field bounds. -/
theorem weighted_history_widthOnly (S : ShrinkGrid K) (expands : S.ExpandsAll) {ρ C : ℝ}
    (hr : 0 ≤ ρ) (hr' : ρ ≤ 1) (hc : 0 ≤ C) (js : List ℕ)
    (degrees : AdmissibleDegrees S ρ C port js) {n : ℕ} (hn : 0 < n)
    (A : Level n (2 ^ js.headD port) (laneBits port suffix js))
    (w : Arc n (2 ^ js.headD port) (laneBits port suffix js) → ℕ)
    (tree : HasRoutingTree supplyOrder ports slots js A) :
    let P := n * 2 ^ laneBits port suffix js
    ∃ (I : Type) (_ : Fintype I) (B : I → Level (beforeRefresh js n) (2 ^ port) (port + suffix))
      (placement : (i : I) → ShrinkVertexHistory port suffix js A (B i))
      (codec : PayloadCodec (guessRows port suffix js n) I)
      (cw : I → Arc (beforeRefresh js n) (2 ^ port) (port + suffix) → ℕ),
      (∀ i, HasRoutingTree supplyOrder ports slots [] (B i)) ∧
      (∀ i v, Nat.card {u // (placement i).place u = v} = divisor js) ∧
      Nonempty I ∧
      ∀ N : A.Network K, N.width = w →
      ∃ M : (i : I) → (B i).Network K,
        (∀ i, (M i).width = cw i) ∧
        ShrinkDecisionTree S port suffix js A N I B M placement codec ∧
        (∀ i, MatchesGuessTape S (placement i) N (M i) (codec.write i)) ∧
        N.value = ∑ i, (M i).value ∧
        (∀ i, Nonempty (KernelWidthHistory N.width (M i).width (S.kernelGrowth js))) ∧
        (∀ i old, Nonempty (AddressedEvaluation N (M i) (placement i).place
          ((placement i).terminalRecords old).Address ×
            (eval : PreparedContraction N (M i) (placement i).place
              ((placement i).terminalRecords old).Address) ×
            (js ≠ [] → OriginalPortRecords eval) ×
            PLift (eval.BoundsFieldWidths (S.kernelGrowth js)))) ∧
        (∀ i, (M i).energy ≤ ρ ^ js.length * N.energy + js.length * C * (P : ℝ) ^ 2) ∧
        (∀ W, (∀ e, N.width e ≤ W) → ∀ i e,
          (M i).width e + 1 ≤ (S.fieldFactor + 1) ^ js.length * (W + 1)) := by
  classical
  induction js generalizing n with
  | nil =>
    refine ⟨Unit, inferInstance, fun _ => A, fun _ => .nil A, PayloadCodec.empty, fun _ => w,
      fun _ => tree, fun _ v => VertexPlacement.card_equiv (Equiv.refl _) v, ⟨()⟩, ?_⟩
    intro N hN
    refine ⟨fun _ => N, fun _ => hN, .nil A N, fun _ => rfl, ?_,
      fun _ => ⟨KernelWidthHistory.identity N.width⟩,
      fun _ old => ⟨AddressedEvaluation.identity N old.Address,
        PreparedContraction.identity N old.Address, fun h => (h rfl).elim,
        ⟨PreparedContraction.boundsFieldWidths_identity N old.Address⟩⟩, ?_, ?_⟩
    · change N.value = ∑ _ : Unit, N.value
      simp
    · intro _
      simp only [List.length_nil, pow_zero, one_mul, Nat.cast_zero, zero_mul, add_zero]
      exact le_rfl
    · intro W hw _ e
      simpa using Nat.add_le_add_right (hw e) 1
  | cons j js ih =>
    obtain ⟨pos, rate, rest⟩ := degrees
    obtain ⟨I, fi, B, place, idx, cw, trees, ⟨first⟩, spec⟩ :=
      weighted_shrink_widthOnly S A w (fun _ => expands _ _) tree pos rate
    let n' := n * 2 ^ tagBits (2 ^ j)
    have hn' : 0 < n' := by dsimp [n']; positivity
    choose T ft F history codecs cw' leaves _multiplicity inhabited later using
      fun i => ih rest hn' (B i) (cw i) (trees i)
    let : (i : I) → Fintype (T i) := ft
    let joined (i : (i : I) × T i) := ShrinkVertexHistory.cons (place i.1) (history i.1 i.2)
    refine ⟨(i : I) × T i, inferInstance, fun v => F v.1 v.2, joined,
      (PayloadCodec.ofIndex idx).append codecs, fun v => cw' v.1 v.2, fun v => leaves v.1 v.2,
      fun v => (joined v).card_fiber, ⟨⟨first, Classical.choice (inhabited first)⟩⟩, ?_⟩
    intro N hN
    obtain ⟨M, hM, eq, resources, terms, costs, widths⟩ := spec N hN
    obtain ⟨initial, _, order, _, _, data⟩ := terms first
    have demands (t) := (data t).1.symm
    simp only [order] at demands
    choose H hH decisions tapeMatches endEq kernels evaluations energy width using
      fun i => later i (M i) (hM i)
    refine ⟨fun v => H v.1 v.2, fun v => hH v.1 v.2,
      .cons place idx (place first) demands ?_ decisions, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      obtain ⟨term, same, ord, lay, grid, rows⟩ := terms i
      exact ⟨term, same, ord, lay, grid, fun t => ⟨(rows t).1, (rows t).2.2⟩⟩
    · rintro ⟨i, t⟩
      obtain ⟨term, same, ord, lay, grid, exactRow⟩ := terms i
      refine ⟨term, ord, lay, grid, ?_, ?_⟩
      · intro j e
        exact (exactRow j).2.2 e |>.trans
          (congrFun (Fin.append_left ((PayloadCodec.ofIndex idx).write i)
            ((codecs i).write t) j).symm _)
      · have tail : (Fin.append ((PayloadCodec.ofIndex idx).write i) ((codecs i).write t) ∘
            Fin.natAdd _) = (codecs i).write t := funext fun j => Fin.append_right ..
        change MatchesGuessTape S (history i t) ((place i).outputNumbering.network term.network)
          (H i t) (Fin.append ((PayloadCodec.ofIndex idx).write i) ((codecs i).write t) ∘ _)
        rw [← same]
        exact (congrArg (MatchesGuessTape S (history i t) (M i) (H i t)) tail).mpr
          (tapeMatches i t)
    · apply eq.trans
      rw [Fintype.sum_sigma]
      exact sum_congr rfl fun i _ => endEq i
    · rintro ⟨i, t⟩
      obtain ⟨start⟩ := resources i
      obtain ⟨finish⟩ := kernels i t
      exact ⟨start.append finish⟩
    · rintro ⟨i, t⟩ old
      obtain ⟨term, same, _, _, grid, _⟩ := terms i
      let previous := (place i).terminalRecords old
      obtain ⟨after, preparedAfter, _, afterWidths⟩ := evaluations i t previous
      obtain ⟨firstKernel⟩ := resources i
      obtain ⟨lastKernel⟩ := kernels i t
      have before : AddressedEvaluation N (M i) (place i).place previous.Address :=
        same.symm ▸ ((place i).addressedTerm N term).rekey (fun _ => Sum.inl)
      let preparedBefore : PreparedContraction N (M i) (place i).place previous.Address :=
        same.symm ▸ ((place i).preparedTerm N term S grid).rekey (fun _ => Sum.inl)
          (fun _ => Sum.elim some (fun _ => none))
      let transfer := (history i t).recordTransfer previous
      let direct := (place i).originalPorts N term S grid
      let lifted : OriginalPortRecords (Address := previous.Address)
          (((place i).preparedTerm N term S grid).rekey (fun _ => Sum.inl)
            (fun _ => Sum.elim some (fun _ => none))) :=
        { key := fun v u a => Sum.inl (direct.key v u a)
          read_at := fun v h bits u a => direct.read_at v h bits u a }
      let originalPorts := lifted.castNetwork same.symm
      have beforeWidths : preparedBefore.BoundsFieldWidths (S.kernelFactor (2 ^ j)) :=
        (((place i).preparedTerm_boundsFieldWidths N term S grid).rekey (fun _ => Sum.inl)
          (fun _ => Sum.elim some (fun _ => none))).castOutput same.symm
      exact ⟨before.append after transfer.embedAt (fun _ => id),
        preparedBefore.append preparedAfter transfer.embedAt transfer.recover,
        fun _ => originalPorts.append preparedAfter transfer,
        ⟨beforeWidths.append afterWidths.down firstKernel lastKernel.growth_pos
          transfer.embedAt transfer.recover⟩⟩
    · rintro ⟨i, t⟩
      have hpq := shrink_positions_le n j (laneBits port suffix js)
      exact energy_cons_of_le hr hr' hc (Nat.cast_nonneg _) (by exact_mod_cast hpq)
        (costs i) (energy i t)
    · intro W hw v e
      rw [List.length_cons, pow_succ]
      exact fieldGrowth_comp (Nat.succ_pos _)
        (fun a => fieldWidth_succ_le (widths W hw v.1 a))
        (fun R hr => width v.1 R hr v.2 e)

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane
