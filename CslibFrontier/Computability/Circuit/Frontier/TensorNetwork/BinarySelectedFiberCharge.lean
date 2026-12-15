/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryIterationOwnerSchedule
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedFiberCharge
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryShrinkGuessTape
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryShrinkGuessTape
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryIterationOwnerSchedule
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryVertexHistory
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeOwnerSchedule

/-!
# Private hidden bit lengths along the selected shrinking schedule

The exact fields at a shrinking stage come from the very admitted term read
from the selected weighted words. The activity predicate is the suffix of
the native owner schedule. The sum of physical bit lengths has a bound in
terms of the active terminal fiber and the public width growth.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.NativeOwnerSchedule

open Geometry SixPartyLayout ShrinkVertexStep

variable {K : Type} [Field K]

/-- The actual admitted term and grid at each stage of a weighted shrinking summand. -/
inductive SelectedShrinks (S : ShrinkGrid K) (port suffix : ℕ) :
    {js : List ℕ} → {n : ℕ} → {A : Level n (2 ^ js.headD port) (laneBits port suffix js)} →
    {C : Level (beforeRefresh js n) (2 ^ port) (port + suffix)} →
    ShrinkVertexHistory port suffix js A C → A.Network K → C.Network K →
    PayloadTape (guessRows port suffix js n) → Type
  | nil {n} {A : Level n (2 ^ port) (port + suffix)} (N : A.Network K) (words : PayloadTape 0) :
      SelectedShrinks S port suffix (.nil A) N N words
  | cons {n j : ℕ} {js : List ℕ}
      {A : Level n (2 ^ j) (shrinkBits j (laneBits port suffix js))}
      {B : Level (n * 2 ^ tagBits (2 ^ j)) (2 ^ js.headD port) (laneBits port suffix js)}
      {C : Level (beforeRefresh js (n * 2 ^ tagBits (2 ^ j))) (2 ^ port) (port + suffix)}
      {step : ShrinkVertexStep A B} {rest : ShrinkVertexHistory port suffix js B C}
      {N : A.Network K} {M : C.Network K}
      {words : PayloadTape (guessRows port suffix (j :: js) n)}
      (term : step.geometry.PackedTerm (step.inputNetwork N) step.layout (2 ^ js.headD port)
        (cyclicTag (tagNumbers (tagBits (2 ^ j)))))
      (order : term.order = relativeBundleOrder step.geometry)
      (layout : step.layout = cheaperLayout term.width)
      (grid : S.SelectedGridTerm (step.inputNetwork N) term)
      (stored : ∀ (i : Fin (bundleCount n j (laneBits port suffix js) * (3 * quarter (2 ^ j)))) e,
        ((grid.choice (step.motifAt i)).val e).val =
          words (Fin.castAdd (guessRows port suffix js _) i) (NativeAdmission.supplyOrder.symm e))
      (later : SelectedShrinks S port suffix rest (step.outputNumbering.network term.network) M
        (words ∘ Fin.natAdd (bundleCount n j (laneBits port suffix js) * (3 * quarter (2 ^ j))))) :
      SelectedShrinks S port suffix (.cons step rest) N M words

/-- The actual decoder provides a selected term witness at every shrinking phase. -/
theorem SelectedShrinks.of_match (S : ShrinkGrid K) {port suffix n : ℕ} {js : List ℕ}
    {A : Level n (2 ^ js.headD port) (laneBits port suffix js)}
    {C : Level (beforeRefresh js n) (2 ^ port) (port + suffix)}
    (hist : ShrinkVertexHistory port suffix js A C) (N : A.Network K) (M : C.Network K)
    (words : PayloadTape (guessRows port suffix js n))
    (matched : MatchesGuessTape S hist N M words) :
    Nonempty (SelectedShrinks S port suffix hist N M words) := by
  induction hist with
  | nil A =>
    change M = N at matched
    subst M
    exact ⟨.nil N words⟩
  | cons step tail ih =>
    obtain ⟨term, order, layout, grid, stored, later⟩ := matched
    obtain ⟨chosen⟩ := ih _ _ _ later
    exact ⟨.cons term order layout grid stored chosen⟩

/-- A typed position contributes when its ordinal follows the suffix path to the terminal. -/
abbrev Path.owns {nodes lanes final : ℕ} (path : Path (nodes * 2 ^ lanes) final) (v : Fin final)
    (u : NumberedPosition nodes lanes) : Prop :=
  path.owner (positionNumber nodes lanes u) = v

/-- Reading the computed suffix mask gives the exact predicate used by a local fiber gather. -/
theorem Path.Masks.owns {nodes lanes final : ℕ} {path : Path (nodes * 2 ^ lanes) final}
    {v : Fin final} {base : ℕ} {mem : ℕ → ℕ} (masks : path.Masks v base mem) :
    NativePreparedOwnerMasks.ChildMask nodes lanes (path.owns v) (path.beginMask base) mem :=
  masks.childMask

private theorem card_owns {nodes lanes final : ℕ} (path : Path (nodes * 2 ^ lanes) final)
    (v : Fin final) : Nat.card {u // path.owns v u} = Nat.card {i // path.owner i = v} :=
  Nat.card_congr (Equiv.subtypeEquiv (positionNumber nodes lanes) fun _ => Iff.rfl)

private theorem suffix_fiber {port suffix n final : ℕ} {js : List ℕ}
    {A : Level n (2 ^ js.headD port) (laneBits port suffix js)}
    {C : Level (beforeRefresh js n) (2 ^ port) (port + suffix)}
    (hist : ShrinkVertexHistory port suffix js A C) (rows : ℕ → ℕ) (offset : ℕ)
    (next : Path (beforeRefresh js n * 2 ^ (port + suffix)) final) (v : Fin final) :
    Nat.card {u // (prependShrinking hist rows offset next).owns v u} =
      divisor js * Nat.card {i // next.owner i = v} := by
  let nextOwner := next.owner ∘ positionNumber (beforeRefresh js n) (port + suffix)
  have rel (u : NumberedPosition n (laneBits port suffix js)) :
      (prependShrinking hist rows offset next).owns v u ↔ (nextOwner ∘ hist.place) u = v := by
    unfold Path.owns
    rw [prependShrinking_owner]
    rfl
  calc
    _ = Nat.card {u // (nextOwner ∘ hist.place) u = v} :=
      Nat.card_congr (Equiv.subtypeEquiv (Equiv.refl _) rel)
    _ = _ := by
      classical
      let OwnerFiber := {u // nextOwner u = v}
      let := Fintype.ofFinite OwnerFiber
      rw [Nat.card_congr (PreparedContraction.composeFiber hist.place nextOwner v), Nat.card_sigma]
      have equal : Nat.card OwnerFiber = Nat.card {i // next.owner i = v} := card_owns next v
      have per (u : OwnerFiber) : Nat.card {x // hist.place x = u.val} = divisor js :=
        hist.card_fiber u.val
      calc
        _ = Nat.card OwnerFiber * divisor js := by
          change (∑ u : OwnerFiber, Nat.card {x // hist.place x = u.val}) = _
          simp only [per, Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul,
            Nat.card_eq_fintype_card]
        _ = _ := by rw [equal, Nat.mul_comm]

/-- Exact number of private half-wire and absorbed bits at successive shrinking levels.
One tape is shared by all contributing positions at each stage. -/
noncomputable def SelectedShrinks.privateBits (S : ShrinkGrid K) {port suffix final : ℕ} :
    {js : List ℕ} → {n : ℕ} →
    {A : Level n (2 ^ js.headD port) (laneBits port suffix js)} →
    {C : Level (beforeRefresh js n) (2 ^ port) (port + suffix)} →
    {hist : ShrinkVertexHistory port suffix js A C} → {N : A.Network K} → {M : C.Network K} →
    {words : PayloadTape (guessRows port suffix js n)} →
    (selection : SelectedShrinks S port suffix hist N M words) →
    (ℕ → ℕ) → ℕ → Path (beforeRefresh js n * 2 ^ (port + suffix)) final → Fin final → ℕ
  | [], _, _, _, _, _, _, _, .nil .., _, _, _, _ => 0
  | _ :: _, _, _, _, _, N, _, _, .cons (step := step) (rest := tail) term _ _ _ _ later,
      rows, offset, next, v =>
    let path := prependShrinking tail rows (offset + 1) next
    let eligible := path.owns v
    (step.fiberOldTape N eligible).extent + (step.fiberAbsorbedTape N term eligible).extent +
      privateBits S later rows (offset + 1) next v
termination_by structural selection => selection

/-- Public count of the possible guessed fields per contributing child position. -/
def fieldsPerOwner (j : ℕ) : ℕ :=
  (2 ^ (2 * 2 ^ j + 1) * 2 ^ j) * (2 ^ j + 2 ^ j) + localPartyCount j

/-- Aggregate bound using the exact remaining shrink divisors and local input widths. -/
def shrinkBitBudget (S : ShrinkGrid K) (owners : ℕ) : List ℕ → ℕ → ℕ
  | [], _ => 0
  | j :: js, W =>
    let next := (W + 1) * (S.fieldFactor + 1)
    divisor js * owners * fieldsPerOwner j * next + shrinkBitBudget S owners js next

private theorem selected_widths (S : ShrinkGrid K) {n j r out W : ℕ}
    {A : Level n (2 ^ j) (shrinkBits j r)} {B : Level (n * 2 ^ tagBits (2 ^ j)) out r}
    (step : ShrinkVertexStep A B) (N : A.Network K)
    (term : step.geometry.PackedTerm (step.inputNetwork N) step.layout out
      (cyclicTag (tagNumbers (tagBits (2 ^ j)))))
    (grid : S.SelectedGridTerm (step.inputNetwork N) term) (bounds : ∀ a, N.width a ≤ W) :
    (∀ m e, term.width m e ≤ (W + 1) * S.fieldFactor) ∧
      ∀ a, (step.outputNumbering.network term.network).width a ≤ (W + 1) * S.fieldFactor := by
  refine ⟨fun m e => ?_, fun a => ?_⟩
  · rw [grid.width_eq]
    exact S.supplyField_le term.order (step.inputNetwork N).width (fun _ => bounds _)
      m (grid.direction m) e (grid.choice m)
  · change step.geometry.paddedWidth term.width (step.outputNumbering.edges.symm a) ≤ _
    rw [show term.width = fun m => (grid.choice m).width from funext grid.width_eq]
    exact S.paddedField_le term.order (step.inputNetwork N).width (fun _ => bounds _)
      step.layout grid.direction grid.choice (step.outputNumbering.edges.symm a)

/-- All shrinking guesses of a selected block are charged to the terminal owner fiber. -/
theorem SelectedShrinks.privateBits_le (S : ShrinkGrid K) {port suffix final : ℕ}
    {js : List ℕ} {n : ℕ}
    {A : Level n (2 ^ js.headD port) (laneBits port suffix js)}
    {C : Level (beforeRefresh js n) (2 ^ port) (port + suffix)}
    {hist : ShrinkVertexHistory port suffix js A C} {N : A.Network K} {M : C.Network K}
    {words : PayloadTape (guessRows port suffix js n)}
    (selection : SelectedShrinks S port suffix hist N M words)
    (rows : ℕ → ℕ) (offset : ℕ) (next : Path (beforeRefresh js n * 2 ^ (port + suffix)) final)
    (v : Fin final) (W : ℕ) (bounded : ∀ a, N.width a ≤ W) :
    selection.privateBits S rows offset next v ≤
      shrinkBitBudget S (Nat.card {i // next.owner i = v}) js W := by
  induction selection generalizing W offset with
  | nil => exact le_rfl
  | @cons n j js A B C step tail N M words term order layout grid stored later ih =>
    let path := prependShrinking tail rows (offset + 1) next
    let eligible := path.owns v
    let bound := (W + 1) * (S.fieldFactor + 1)
    have boundOld : W ≤ bound :=
      (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
    have grow : (W + 1) * S.fieldFactor ≤ bound :=
      Nat.mul_le_mul_left _ (Nat.le_succ _)
    obtain ⟨supplies, child⟩ := selected_widths S step N term grid bounded
    have localCharge := BinaryPreparedFiberCharge.width_charge_le step N term eligible bound
      (fun e => (bounded e).trans boundOld) (fun m e => (supplies m e).trans grow)
    have laterCharge := ih (offset + 1) next bound (fun a => (child a).trans grow)
    have owners := suffix_fiber tail rows (offset + 1) next v
    change Nat.card {u // eligible u} = _ at owners
    rw [owners] at localCharge
    exact Nat.add_le_add localCharge laterCharge

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.NativeOwnerSchedule
