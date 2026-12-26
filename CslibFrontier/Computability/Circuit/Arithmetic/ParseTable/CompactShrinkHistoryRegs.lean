/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/
module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.CompactShrinkArcRegs
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LocalDecodeDeps

/-!
# Compact registers for the widths of a shrinking history

A selected shrinking summand computes the width of every numbered arc after every step of its
history (`NativeOwnerSchedule.SelectedShrinks.widthAt`). The width of an output arc of one step is
computed by a register program of `Recipe.CompactReg` instructions
(`BinaryLane.ShrinkVertexStep.emitArcWidth`) from the input widths of the demand darts of the motif
owning its slot and from the payload row of that motif, which are its dependencies
(`BinaryLane.ShrinkVertexHistory.stepDeps`). This file runs that emitter at any step of a history:
the registers of the stage quantities are given by one map on
`BinaryLane.ShrinkVertexHistory.StageQuantity`, and the history is unwound with
`StageQuantity.lift`. If the registers of the dependencies (`ShrinkVertexHistory.depsAt`) hold
their values, the emitted register holds the width after the step. It also bounds every stage
width of a selected summand, the bound on the dependencies that the soundness takes, and shows that
the AB and CD arcs of a motif are demand darts of the motif
(`BinaryLane.ShrinkVertexStep.demandDart_motifAbArc`, `demandDart_motifArc`).

## Main definitions

* `BinaryLane.ShrinkVertexHistory.emitStepWidth`: the width of an output arc of the step at a
  given index, in at most five registers.

## Main results

* `BinaryLane.ShrinkVertexHistory.emitStepWidth_sound`: its last register holds the width after
  the step.
* `BinaryLane.ShrinkVertexHistory.emitStepWidth_bounded`: its instructions satisfy
  `CompactReg.Bounded`.
* `BinaryLane.NativeOwnerSchedule.SelectedShrinks.widthAt_add_one_le`: every stage width is below
  `(S.fieldFactor + 1) ^ js.length * (W + 1)` when the input widths are at most `W`.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane

open Recipe Geometry SixPartyLayout NativeOwnerSchedule
open ShrinkVertexStep (arcNumber)

/-! ### Demand darts of a motif -/

namespace ShrinkVertexStep

variable {n j r out : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
  {B : Level (n * 2 ^ tagBits (2 ^ j)) out r} (step : ShrinkVertexStep A B)

/-- The AB arcs of a motif are demand darts of the motif. -/
theorem demandDart_motifAbArc (m : step.geometry.Motif) (i : Fin (quarter (2 ^ j))) :
    (relativeBundleOrder step.geometry).DemandDart m
      (step.inputNumbering.edges (step.motifAbArc m i)) := by
  rw [motifAbArc, Equiv.apply_symm_apply]
  exact Or.inl ⟨i, rfl⟩

/-- The CD arc of a motif is a demand dart of the motif. -/
theorem demandDart_motifArc (m : step.geometry.Motif) :
    (relativeBundleOrder step.geometry).DemandDart m
      (step.inputNumbering.edges (step.motifArc m)) := by
  rw [motifArc, Equiv.apply_symm_apply]
  exact Or.inr
    (congrArg Subtype.val ((relativeBundleOrder step.geometry).motifOrder.apply_symm_apply m)).symm

end ShrinkVertexStep

/-! ### The emitter -/

namespace ShrinkVertexHistory

variable {port suffix : ℕ}

/-- At an output arc in the slot `idx` of the supply wire `e` of a motif `m`, the dependencies of
the step list the widths of the AB and CD arcs of `m` and the columns of the row of `m`. -/
private theorem mem_stepDeps_of_slot {n j : ℕ} {js : List ℕ}
    {A : Level n (2 ^ j) (shrinkBits j (laneBits port suffix js))}
    {B : Level (n * 2 ^ tagBits (2 ^ j)) (2 ^ js.headD port) (laneBits port suffix js)}
    {step : ShrinkVertexStep A B} {a : ℕ}
    {arc : Arc (n * 2 ^ tagBits (2 ^ j)) (2 ^ js.headD port) (laneBits port suffix js)}
    (harc : decodeArc _ _ _ a = some arc) {e : Supply} {m : step.geometry.Motif}
    {idx : Fin (keptCount (2 ^ j) (2 ^ js.headD port) step.layout e)}
    (hs : step.outputNumbering.edges.symm arc = .inl ⟨e, m, idx⟩) :
    (∀ k, .inl (0, arcNumber _ _ _ (step.motifAbArc m k)) ∈ stepDeps step a) ∧
      .inl (0, arcNumber _ _ _ (step.motifArc m)) ∈ stepDeps step a ∧
      ∀ c, .inr (Fin.castAdd (guessRows port suffix js _) (step.motifAt.symm m), c) ∈
        stepDeps step a := by
  classical
  have h : ∀ q ∈ stepDeps step a, q ∈ stepDeps step a := fun _ hq => hq
  simp only [stepDeps, harc] at h ⊢
  obtain ⟨widths, rows⟩ := forall_stepInputs.mp h
  have hm : step.NeedMotif {arc} ∅ m := Or.inr ⟨arc, rfl, e, idx, hs⟩
  refine ⟨fun k => widths _ (Or.inr ⟨m, hm, step.demandDart_motifAbArc m k⟩),
    widths _ (Or.inr ⟨m, hm, step.demandDart_motifArc m⟩), rows _ ?_⟩
  rwa [Equiv.apply_symm_apply]

/-- The width of the output arc numbered `a` of a step that heads a history, in the registers of
`ShrinkVertexStep.emitArcWidth`, and the constant `0` for an arc number out of range. -/
private def emitHeadWidth {n j : ℕ} {js : List ℕ}
    {A : Level n (2 ^ j) (shrinkBits j (laneBits port suffix js))}
    {B : Level (n * 2 ^ tagBits (2 ^ j)) (2 ^ js.headD port) (laneBits port suffix js)}
    (step : ShrinkVertexStep A B) (res power a : ℕ)
    (reg : StageQuantity port suffix (j :: js) n → ℕ) (prog : List CompactReg) :
    ℕ × List CompactReg :=
  match decodeArc (n * 2 ^ tagBits (2 ^ j)) (2 ^ js.headD port) (laneBits port suffix js) a with
  | none => emitReg prog (.const 0)
  | some arc =>
    step.emitArcWidth res power arc (fun b => reg (.inl (0, arcNumber _ _ _ b)))
      (fun m e => reg (.inr (Fin.castAdd (guessRows port suffix js _) (step.motifAt.symm m),
        supplyOrder.symm e)))
      prog

/-- Emit the width of the output arc numbered `a` of the step at index `s` of a shrinking history,
that is, its width at stage `s + 1`. The register of each stage quantity is read from `reg`. An
arc number out of range, or an index past the last step, gets the constant `0`. The result is the
last register and the extended program. -/
def emitStepWidth : {js : List ℕ} → {n : ℕ} →
    {A : Level n (2 ^ js.headD port) (laneBits port suffix js)} →
    {C : Level (beforeRefresh js n) (2 ^ port) (port + suffix)} →
    ShrinkVertexHistory port suffix js A C → (res power s a : ℕ) →
    (StageQuantity port suffix js n → ℕ) → List CompactReg → ℕ × List CompactReg
  | [], _, _, _, .nil _, _, _, _, _, _, prog => emitReg prog (.const 0)
  | _ :: _, _, _, _, .cons step _, res, power, 0, a, reg, prog =>
    emitHeadWidth step res power a reg prog
  | _ :: _, _, _, _, .cons _ rest, res, power, s + 1, a, reg, prog =>
    emitStepWidth rest res power s a (reg ∘ StageQuantity.lift) prog

section Emission

variable (res power : ℕ)

private theorem emitStepWidth_spec : ∀ {js : List ℕ} {n : ℕ}
    {A : Level n (2 ^ js.headD port) (laneBits port suffix js)}
    {C : Level (beforeRefresh js n) (2 ^ port) (port + suffix)}
    (hist : ShrinkVertexHistory port suffix js A C) (s a : ℕ)
    (reg : StageQuantity port suffix js n → ℕ) (prog : List CompactReg),
    let w := hist.emitStepWidth res power s a reg prog
    prog <+: w.2 ∧ w.1 < w.2.length ∧ w.2.length ≤ prog.length + 5
  | _, _, _, _, .nil _, _, _, _, prog =>
    ⟨emitReg_prefix .., emitReg_lt .., by
      change (prog ++ [CompactReg.const 0]).length ≤ _
      simp⟩
  | _ :: _, _, _, _, .cons step rest, 0, a, reg, prog => by
    change prog <+: (emitHeadWidth step res power a reg prog).2 ∧
      (emitHeadWidth step res power a reg prog).1 <
        (emitHeadWidth step res power a reg prog).2.length ∧
      (emitHeadWidth step res power a reg prog).2.length ≤ prog.length + 5
    unfold emitHeadWidth
    split
    · exact ⟨emitReg_prefix .., emitReg_lt .., by simp [emitReg]⟩
    · exact ⟨step.emitArcWidth_prefix .., step.emitArcWidth_lt .., step.emitArcWidth_length_le ..⟩
  | _ :: _, _, _, _, .cons _ rest, s + 1, a, _, _ => emitStepWidth_spec rest ..

variable {js : List ℕ} {n : ℕ} {A : Level n (2 ^ js.headD port) (laneBits port suffix js)}
  {C : Level (beforeRefresh js n) (2 ^ port) (port + suffix)}
  (hist : ShrinkVertexHistory port suffix js A C) (s a : ℕ)
  (reg : StageQuantity port suffix js n → ℕ) (prog : List CompactReg)

/-- `emitStepWidth` only appends to the program. -/
theorem emitStepWidth_prefix : prog <+: (hist.emitStepWidth res power s a reg prog).2 :=
  (emitStepWidth_spec res power hist s a reg prog).1

/-- The register returned by `emitStepWidth` is in bounds. -/
theorem emitStepWidth_lt :
    (hist.emitStepWidth res power s a reg prog).1 <
      (hist.emitStepWidth res power s a reg prog).2.length :=
  (emitStepWidth_spec res power hist s a reg prog).2.1

/-- `emitStepWidth` appends at most five registers. -/
theorem emitStepWidth_length_le :
    (hist.emitStepWidth res power s a reg prog).2.length ≤ prog.length + 5 :=
  (emitStepWidth_spec res power hist s a reg prog).2.2

end Emission

/-- The instructions of `emitStepWidth` are bounded. The premise on registers is only required at
the dependencies of the width, and the premises of `ShrinkVertexStep.emitArcWidth_bounded` only at
the step at index `s` and its layout (`ShrinkVertexHistory.layouts`), uniformly over its supply
wires. -/
theorem emitStepWidth_bounded (res power : ℕ) : ∀ {js : List ℕ} {n : ℕ}
    {A : Level n (2 ^ js.headD port) (laneBits port suffix js)}
    {C : Level (beforeRefresh js n) (2 ^ port) (port + suffix)}
    (hist : ShrinkVertexHistory port suffix js A C) (s a : ℕ)
    (reg : StageQuantity port suffix js n → ℕ) (prog : List CompactReg) {M L B_bits : ℕ},
    (∀ g ∈ prog, g.Bounded M L B_bits) →
    (∀ q ∈ hist.depsAt (s + 1) a, reg q ≤ M) →
    (∀ j ∈ js[s]?, quarter (2 ^ j) ≤ L ∧
      max (prog.length + 3) (max (3 * quarter (2 ^ j)) (max (power * res) power)) ≤ M ∧
      ∀ first ∈ hist.layouts[s]?, ∀ e,
        keptCount (2 ^ j) (2 ^ (js.drop (s + 1)).headD port) first e ≤ M) →
    ∀ g ∈ (hist.emitStepWidth res power s a reg prog).2, g.Bounded M L B_bits
  | _, _, _, _, .nil _, _, _, _, _, _, _, _, hp, _, _ => emitReg_bounded hp (Nat.zero_le _)
  | j :: js, _, _, _, .cons step rest, 0, a, reg, prog, _, _, _, hp, hreg, hstep => by
    obtain ⟨hL, hM, hkept⟩ := hstep j rfl
    change ∀ g ∈ (emitHeadWidth step res power a reg prog).2, _
    unfold emitHeadWidth
    split
    · exact emitReg_bounded hp (Nat.zero_le _)
    · rename_i arc harc
      exact step.emitArcWidth_bounded res power arc _ _ prog hp
        (fun _ _ _ hs k => hreg _ ((mem_stepDeps_of_slot harc hs).1 k))
        (fun _ _ _ hs => hreg _ (mem_stepDeps_of_slot harc hs).2.1)
        (fun _ _ _ hs => hreg _ ((mem_stepDeps_of_slot harc hs).2.2 _))
        (fun e _ _ _ => hkept step.layout rfl e) hL hM
  | _ :: _, _, _, _, .cons _ rest, s + 1, a, _, prog, _, _, _, hp, hreg, hstep =>
    emitStepWidth_bounded res power rest s a _ prog hp
      (fun _ hq => hreg _ (List.mem_map_of_mem hq)) hstep

/-! ### Soundness -/

variable {K : Type} [CommSemiring K] {S : ShrinkGrid K}

/-- The step at the head of a selected summand: `emitStepWidth` at index `0`. -/
private theorem emitStepWidth_sound_zero {n j : ℕ} {js : List ℕ}
    {A : Level n (2 ^ j) (shrinkBits j (laneBits port suffix js))}
    {B : Level (n * 2 ^ tagBits (2 ^ j)) (2 ^ js.headD port) (laneBits port suffix js)}
    {C : Level (beforeRefresh js (n * 2 ^ tagBits (2 ^ j))) (2 ^ port) (port + suffix)}
    {step : ShrinkVertexStep A B} {rest : ShrinkVertexHistory port suffix js B C}
    {N : A.Network K} {M : C.Network K} {words : PayloadTape (guessRows port suffix (j :: js) n)}
    (sel : SelectedShrinks S port suffix (.cons step rest) N M words) (a : ℕ)
    (reg : StageQuantity port suffix (j :: js) n → ℕ)
    {bound Wmax WordMax : ℕ} {input : List Bool} {prog : List CompactReg}
    (hreg : ∀ q ∈ (ShrinkVertexHistory.cons step rest).depsAt 1 a,
      RegHolds bound input prog (reg q) (sel.stageValue q))
    (hwidth : ∀ s' a', .inl (s', a') ∈ (ShrinkVertexHistory.cons step rest).depsAt 1 a →
      sel.widthAt s' a' ≤ Wmax)
    (hword : ∀ i c, .inr (i, c) ∈ (ShrinkVertexHistory.cons step rest).depsAt 1 a →
      words i c ≤ WordMax)
    (hab : quarter (2 ^ j) * Wmax ≤ bound) (hbd : (Wmax + 1) * S.power + WordMax ≤ bound) :
    let w := (ShrinkVertexHistory.cons step rest).emitStepWidth S.resolution S.power 0 a reg prog
    RegHolds bound input w.2 w.1 (sel.widthAt 1 a) := by
  cases sel with
  | cons term order layout grid stored later =>
  change RegHolds bound input (emitHeadWidth step S.resolution S.power a reg prog).2
    (emitHeadWidth step S.resolution S.power a reg prog).1 (later.widthAt 0 a)
  rw [later.widthAt_zero]
  unfold emitHeadWidth widthNum
  split
  · rename_i harc
    rw [harc]
    exact .emitReg_const (Nat.zero_le _)
  · rename_i arc harc
    rw [harc]
    have hin (b) (hb : .inl (0, (arcNumber _ _ _ b : ℕ)) ∈ stepDeps step a) :
        RegHolds bound input prog (reg (.inl (0, arcNumber _ _ _ b))) (N.width b) ∧
          N.width b ≤ Wmax := by
      have h₁ : RegHolds bound input prog _ (widthNum N _) := hreg _ hb
      have h₂ : widthNum N _ ≤ Wmax := hwidth _ _ hb
      rw [widthNum_arcNumber] at h₁ h₂
      exact ⟨h₁, h₂⟩
    refine step.emitArcWidth_sound S N term order grid arc _ _
      (fun _ _ _ hs k => hin _ ((mem_stepDeps_of_slot harc hs).1 k))
      (fun _ _ _ hs => hin _ (mem_stepDeps_of_slot harc hs).2.1)
      (fun e m _ hs => ?_) hab hbd
    have hrow := (mem_stepDeps_of_slot harc hs).2.2 (supplyOrder.symm e)
    have hst := stored (step.motifAt.symm m) e
    rw [Equiv.apply_symm_apply] at hst
    exact hst ▸ ⟨hreg _ hrow, hword _ _ hrow⟩

/-- **Soundness of `emitStepWidth`.** If the register of every dependency of the width at stage
`s + 1` of the arc numbered `a` (`ShrinkVertexHistory.depsAt`) holds its value, a width dependency
is at most `Wmax` and a row dependency at most `WordMax`, and if the premises `quarter (2 ^ j) *
Wmax ≤ bound` and `(Wmax + 1) * S.power + WordMax ≤ bound` of
`ShrinkVertexStep.emitArcWidth_sound` hold at the step at index `s`, the register returned by
`emitStepWidth` holds the width at stage `s + 1`. -/
theorem emitStepWidth_sound :
    ∀ {js : List ℕ} {n : ℕ} {A : Level n (2 ^ js.headD port) (laneBits port suffix js)}
      {C : Level (beforeRefresh js n) (2 ^ port) (port + suffix)}
      {hist : ShrinkVertexHistory port suffix js A C} {N : A.Network K} {M : C.Network K}
      {words : PayloadTape (guessRows port suffix js n)}
      (sel : SelectedShrinks S port suffix hist N M words) (s a : ℕ)
      (reg : StageQuantity port suffix js n → ℕ)
      {bound Wmax WordMax : ℕ} {input : List Bool} {prog : List CompactReg},
      (∀ q ∈ hist.depsAt (s + 1) a, RegHolds bound input prog (reg q) (sel.stageValue q)) →
      (∀ s' a', .inl (s', a') ∈ hist.depsAt (s + 1) a → sel.widthAt s' a' ≤ Wmax) →
      (∀ i c, .inr (i, c) ∈ hist.depsAt (s + 1) a → words i c ≤ WordMax) →
      (∀ j ∈ js[s]?, quarter (2 ^ j) * Wmax ≤ bound ∧ (Wmax + 1) * S.power + WordMax ≤ bound) →
      let w := hist.emitStepWidth S.resolution S.power s a reg prog
      RegHolds bound input w.2 w.1 (sel.widthAt (s + 1) a)
  | [], _, _, _, _, _, _, _, .nil .., s, a, _, _, _, _, _, _, _, _, _, _ => by
    change RegHolds _ _ _ _ (if s + 1 = 0 then _ else 0)
    rw [ite_eq_right (Nat.succ_ne_zero s)]
    exact .emitReg_const (Nat.zero_le _)
  | j :: _, _, _, _, _, _, _, _, .cons .., 0, a, reg, _, _, _, _, _, hreg, hwidth, hword, hstep =>
    emitStepWidth_sound_zero _ a reg hreg hwidth hword (hstep j rfl).1 (hstep j rfl).2
  | _ :: _, _, _, _, _, _, _, _, .cons _ _ _ _ _ later, s + 1, a, reg, _, _, _, _, _, hreg,
      hwidth, hword, hstep =>
    emitStepWidth_sound later s a (reg ∘ StageQuantity.lift)
      (fun q hq => by rcases q with ⟨_, _⟩ | ⟨_, _⟩ <;> exact hreg _ (List.mem_map_of_mem hq))
      (fun _ _ hq => hwidth _ _ (List.mem_map_of_mem (f := StageQuantity.lift) hq))
      (fun _ _ hq => hword _ _ (List.mem_map_of_mem (f := StageQuantity.lift) hq)) hstep

end ShrinkVertexHistory

namespace NativeOwnerSchedule.SelectedShrinks

variable {K : Type} [CommSemiring K] {S : ShrinkGrid K} {port suffix : ℕ}

/-! ### Stage width bounds -/

omit [CommSemiring K] in
private theorem widthNum_le {n d r W : ℕ} {A : Level n d r} {N : A.Network K}
    (hW : ∀ a, N.width a ≤ W) (a : ℕ) : widthNum N a ≤ W := by
  unfold widthNum
  cases decodeArc n d r a with
  | none => exact Nat.zero_le _
  | some arc => exact hW arc

/-- **Stage widths of a selected summand.** If the input widths are at most `W`, every stage width
plus one is at most `(S.fieldFactor + 1) ^ js.length * (W + 1)`: each step multiplies the bound
`W + 1` by `S.fieldFactor + 1`. -/
theorem widthAt_add_one_le :
    ∀ {js : List ℕ} {n : ℕ} {A : Level n (2 ^ js.headD port) (laneBits port suffix js)}
      {C : Level (beforeRefresh js n) (2 ^ port) (port + suffix)}
      {hist : ShrinkVertexHistory port suffix js A C} {N : A.Network K} {M : C.Network K}
      {words : PayloadTape (guessRows port suffix js n)}
      (sel : SelectedShrinks S port suffix hist N M words) {W : ℕ},
      (∀ a, N.width a ≤ W) → ∀ s a, sel.widthAt s a + 1 ≤ (S.fieldFactor + 1) ^ js.length * (W + 1)
  | [], _, _, _, _, _, _, _, .nil .., _, hW, s, a => by
    simp only [widthAt, List.length_nil, pow_zero, one_mul]
    apply Nat.succ_le_succ
    split
    exacts [widthNum_le hW a, Nat.zero_le _]
  | _ :: _, _, _, _, _, _, _, _, .cons (step := step) term _ _ grid _ later, W, hW, s, a => by
    rcases s with _ | s
    · exact (Nat.succ_le_succ (widthNum_le hW a)).trans
        (Nat.le_mul_of_pos_left _ (Nat.pow_pos (Nat.succ_pos _)))
    refine (widthAt_add_one_le later (step.selected_output_le _ term grid hW) s a).trans ?_
    rw [List.length_cons, pow_succ, Nat.mul_assoc]
    apply Nat.mul_le_mul_left
    rw [Nat.add_mul S.fieldFactor 1, Nat.one_mul, Nat.mul_comm S.fieldFactor]
    exact Nat.add_le_add_left (Nat.succ_pos W) _

end NativeOwnerSchedule.SelectedShrinks

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane
