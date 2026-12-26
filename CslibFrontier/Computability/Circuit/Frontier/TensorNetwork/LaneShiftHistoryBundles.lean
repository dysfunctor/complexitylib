/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LaneShiftLaneOrders
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LaneShiftBlockAddresses
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LaneShiftSelectedShrinks
import CslibFrontier.Foundations.Data.Fin.SigmaFinEquiv

/-!
# The bundle of a shrinking history under lane translation

Translating a terminal position `v` of a shrinking history by a lane `s` translates every
position of its fiber by `s` embedded below the mask, slot and tag bits of every stage
(`historyLaneEmbed`), and the addresses at `v` and at its translate correspond stage after stage
(`ShrinkVertexHistory.addrShift`, and `BlockVertexHistory.addrShift` through a refresh). When
the shrinking orders at a translate are the transported orders, the address order of a history
agrees under these correspondences whenever the order of the older records does; when the stage
orders are invariant under lane translation (`StageOrders.LaneInvariant`), so does the address
order of a block.

Two selections of one shrinking history agree under translation
(`NativeOwnerSchedule.SelectedShrinks.ShiftAgree`) when, at every stage, translation preserves the
input widths and every chosen payload. At each stage this gives the hypotheses of the stage lemma
`ShrinkVertexStep.leafBundle_shiftMatch` at every position. So, when moreover the received widths
of a terminal position `v` and of its translate agree and the order of the older records agrees
under translation, the bundles of the two selections at `v` and at its translate shift-match
(`Recipe.Bundle.ShiftMatch`) under the correspondences of the addresses and of the fibers.

## Main results

* `BlockVertexHistory.addrOrder_shiftCompatible`: the block address order agrees under
  translation.
* `RefreshNumbering.shiftNum_eq_refreshFiberShift`: a translated owner of a restored position is
  the owner of the translate.
* `NativeOwnerSchedule.SelectedShrinks.bundle_shiftMatch`: translated history bundles
  shift-match.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane

open Recipe PortRefresh RotationMap RefreshNumbering

/-! ### One shrinking stage -/

private theorem val_cast_fin {α : Type*} {c : α → ℕ} {a b : α} (h : a = b) (y : Fin (c a)) :
    ((h ▸ y : Fin (c b)) : ℕ) = y := by
  subst h
  rfl

private theorem val_sigmaCongrLeft'_snd {α : Type*} {m : ℕ} {c : α → ℕ} (f : α ≃ Fin m) (a : α)
    (y : Fin (c a)) :
    ((Equiv.sigmaCongrLeft' (β := fun a => Fin (c a)) f ⟨a, y⟩).2 : ℕ) = y :=
  val_cast_fin _ y

namespace ShrinkVertexStep

variable {n j r out : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
  {B : Level (n * 2 ^ tagBits (2 ^ j)) out r} (step : ShrinkVertexStep A B) (t : BitString r)
  (old : RecordFamily (NumberedPosition n (shrinkBits j r)))
  (σ : ∀ u, old.Address u ≃ old.Address (shiftNum (shrinkLaneEmbed j r t) u))

private theorem order_addrShift {ord : AddrOrder old}
    (hord : ord.ShiftCompatible (shrinkLaneEmbed j r t) σ)
    {v : Fin (n * 2 ^ tagBits (2 ^ j)) × BitString r} (O₁ : step.ShrinkOrders v)
    (O₂ : step.ShrinkOrders (shiftNum t v)) (h : O₂ = O₁.shift step t)
    (x : (step.terminalRecords old).Address v) :
    (((Equiv.sumCongr O₂.order (((Equiv.sigmaCongrRight fun u => ord.order u.val).trans
        (Equiv.sigmaCongrLeft' O₂.owners)).trans finSigmaFinEquiv)).trans finSumFinEquiv)
        (step.addrShift t old σ v x) : ℕ) =
      ((Equiv.sumCongr O₁.order (((Equiv.sigmaCongrRight fun u => ord.order u.val).trans
        (Equiv.sigmaCongrLeft' O₁.owners)).trans finSigmaFinEquiv)).trans finSumFinEquiv) x := by
  subst h
  rcases x with k | ⟨u, a⟩
  · exact congrArg Fin.val (ShrinkOrders.shift_order O₁ k)
  · exact congrArg (O₁.count + ·) (ForMathlib.finSigmaFinEquiv_congr rfl
      (fun _ _ => ord.count_shiftNum _ σ _) _ _ _ _
      (congrArg Fin.val (ShrinkOrders.shift_owners O₁ u))
      ((val_sigmaCongrLeft'_snd (c := fun w : {w // step.place w = shiftNum t v} =>
          ord.count w.val) _ _ _).trans
        ((hord u.val a).trans (val_sigmaCongrLeft'_snd
          (c := fun w : {w // step.place w = v} => ord.count w.val) _ _ _).symm)))

/-- The stage address order agrees under translation, for stage orders transported under
translation and an old address order that agrees under translation. -/
private theorem addrOrder_shiftCompatible (O : ∀ v, step.ShrinkOrders v)
    (hO : ∀ v, O (shiftNum t v) = (O v).shift step t) {ord : AddrOrder old}
    (hord : ord.ShiftCompatible (shrinkLaneEmbed j r t) σ) :
    (step.addrOrder O ord).ShiftCompatible t (step.addrShift t old σ) :=
  fun v x => step.order_addrShift t old σ hord (O v) _ (hO v) x

end ShrinkVertexStep

/-! ### A shrinking history -/

namespace ShrinkVertexHistory

variable {port suffix : ℕ} (s : BitString (port + suffix))

/-- The history address order agrees under translation, for stage orders whose shrinking orders
at a translate are the transported orders, and an old address order that agrees under
translation. -/
private theorem addrOrder_shiftCompatible (orders : StageOrders)
    (hshift : ∀ {n j r out : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
      {B : Level (n * 2 ^ tagBits (2 ^ j)) out r} (step : ShrinkVertexStep A B) (t : BitString r)
      (v : Fin (n * 2 ^ tagBits (2 ^ j)) × BitString r),
      orders.shrink step (shiftNum t v) = (orders.shrink step v).shift step t) :
    {js : List ℕ} → {n : ℕ} →
    {A : Level n (2 ^ js.headD port) (laneBits port suffix js)} →
    {C : Level (beforeRefresh js n) (2 ^ port) (port + suffix)} →
    (hist : ShrinkVertexHistory port suffix js A C) →
    {old : RecordFamily (NumberedPosition n (laneBits port suffix js))} →
    (σ : ∀ u, old.Address u ≃ old.Address (shiftNum (historyLaneEmbed port suffix js s) u)) →
    {ord : AddrOrder old} → ord.ShiftCompatible (historyLaneEmbed port suffix js s) σ →
    (hist.addrOrder orders ord).ShiftCompatible s (hist.addrShift s old σ)
  | [], _, _, _, .nil _, _, _, _, h => h
  | _ :: _, _, _, _, .cons step rest, old, σ, _, h =>
    addrOrder_shiftCompatible orders hshift rest _
      (step.addrOrder_shiftCompatible _ old σ _ (hshift step _) h)

end ShrinkVertexHistory

/-! ### A block -/

/-- Translating an owner of a restored position `v` gives the owner of the translate of `v`
that `RefreshNumbering.refreshFiberShift` pairs with it. -/
theorem RefreshNumbering.shiftNum_eq_refreshFiberShift {n p r : ℕ} (t : BitString r)
    (v : Fin (n * 2 ^ p) × BitString r) (u : {u // vertices n p r u = v}) :
    shiftNum (refreshLaneEmbed p r t) u.val = (refreshFiberShift t v u).val :=
  (vertices _ _ _).injective (((vertices_shiftNum t _).trans (congrArg _ u.property)).trans
    (refreshFiberShift t v u).property.symm)

private theorem val_order_cast {X : Type} {R : RecordFamily X} (ord : AddrOrder R) {w₁ w₂ : X}
    (h : w₁ = w₂) (y : R.Address w₁) :
    (ord.order w₂ (Equiv.cast (congrArg R.Address h) y) : ℕ) = ord.order w₁ y := by
  subst h
  rfl

/-- The order of a sum of records followed by addresses, under a correspondence fixing the
records. -/
private theorem val_sumCongr_shift {P Q Q' : Type} {c c' d d' : ℕ} (O₁ : P ≃ Fin c)
    (O₂ : P ≃ Fin c') (hO : ∀ k, (O₂ k : ℕ) = O₁ k) (o₁ : Q ≃ Fin d) (o₂ : Q' ≃ Fin d')
    (τ : Q ≃ Q') (ho : ∀ a, (o₂ (τ a) : ℕ) = o₁ a) (x : P ⊕ Q) :
    (((Equiv.sumCongr O₂ o₂).trans finSumFinEquiv) (Equiv.sumCongr (Equiv.refl P) τ x) : ℕ) =
      ((Equiv.sumCongr O₁ o₁).trans finSumFinEquiv) x := by
  obtain rfl : c' = c := Fin.equiv_iff_eq.mp ⟨O₂.symm.trans O₁⟩
  rcases x with _ | _ <;> simp [hO, ho]

namespace BlockVertexHistory

variable {D : Type} {port d₀ pad suffix n : ℕ}
  {ports : RotationMap (Fin (2 ^ port)) D} {hn : 2 ≤ 2 ^ port}
  {nl : ∀ v i, ports.neighbor v i ≠ v} {slots : Slot D pad ≃ Fin d₀} {js : List ℕ}
  {A : Level n (2 ^ js.headD port) (laneBits port suffix js)}
  {F : Level (beforeRefresh js n * 2 ^ port) d₀ suffix}
  (history : BlockVertexHistory ports hn nl slots js A F) (t : BitString suffix)

/-- **The block address order agrees under translation**, for lane-invariant stage orders and an
old address order that agrees under translation. -/
theorem addrOrder_shiftCompatible (orders : StageOrders) (hinv : orders.LaneInvariant)
    {old : RecordFamily (NumberedPosition n (laneBits port suffix js))}
    (σ : ∀ u, old.Address u ≃ old.Address (shiftNum (blockLaneEmbed port suffix js t) u))
    {ord : AddrOrder old} (hord : ord.ShiftCompatible (blockLaneEmbed port suffix js t) σ) :
    (history.addrOrder orders ord).ShiftCompatible t (history.addrShift t old σ) := by
  have : Finite D := Finite.of_injective (fun i => slots (.inr (.inl i)))
    fun _ _ h => Sum.inl.inj (Sum.inr.inj (slots.injective h))
  intro v x
  refine val_sumCongr_shift _ _
    (fun k => congrArg (fun O => (O.order k : ℕ)) (hinv.refresh ports pad t v)) _ _ _ (fun a => ?_)
    x
  exact (val_order_cast _ (vertices_symm_shiftNum t v).symm _).trans
    (history.shrinking.addrOrder_shiftCompatible (refreshLaneEmbed port suffix t) orders
      hinv.shrink σ hord _ a)

end BlockVertexHistory

/-! ### The bundles of two selections -/

namespace NativeOwnerSchedule.SelectedShrinks

variable {K : Type} [CommSemiring K] {S : ShrinkGrid K} {port suffix : ℕ}
  (s : BitString (port + suffix))

variable {k : ℕ} {scalar : Fin k → K} in
/-- **The bundles of two selections of one shrinking history shift-match** at `v` and at its
translate by `s`, in stage orders whose shrinking orders at a translate are the transported orders
(the `shrink` field of `StageOrders.LaneInvariant`), when the selections agree under translation
(`NativeOwnerSchedule.SelectedShrinks.ShiftAgree`), the received widths of the two terminal
positions agree, and the old address order agrees under translation, for any banks over one scalar
list with a left inverse `label`. -/
theorem bundle_shiftMatch (orders : StageOrders)
    (hshift : ∀ {n j r out : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
      {B : Level (n * 2 ^ tagBits (2 ^ j)) out r} (step : ShrinkVertexStep A B) (t : BitString r)
      (v : Fin (n * 2 ^ tagBits (2 ^ j)) × BitString r),
      orders.shrink step (shiftNum t v) = (orders.shrink step v).shift step t)
    (label : K → ℕ) (hlabel : ∀ i, label (scalar i) = i.val) :
    {js : List ℕ} → {n : ℕ} →
    {A : Level n (2 ^ js.headD port) (laneBits port suffix js)} →
    {C : Level (beforeRefresh js n) (2 ^ port) (port + suffix)} →
    {hist : ShrinkVertexHistory port suffix js A C} → {N N' : A.Network K} →
    {M M' : C.Network K} → {words words' : PayloadTape (guessRows port suffix js n)} →
    (sel : SelectedShrinks S port suffix hist N M words) →
    (sel' : SelectedShrinks S port suffix hist N' M' words') →
    (old : RecordFamily (NumberedPosition n (laneBits port suffix js))) →
    (σ : ∀ u, old.Address u ≃ old.Address (shiftNum (historyLaneEmbed port suffix js s) u)) →
    (ord : AddrOrder old) → ord.ShiftCompatible (historyLaneEmbed port suffix js s) σ →
    sel.ShiftAgree s sel' → (v : NumberedPosition (beforeRefresh js n) (port + suffix)) →
    levelRecWidth C (shiftNum s v) M'.width = levelRecWidth C v M.width →
    (bank : (sel.prepared old).ScalarBank v scalar) →
    (bank' : (sel'.prepared old).ScalarBank (shiftNum s v) scalar) →
    Bundle.ShiftMatch (sel.bundle orders old ord v bank)
      (sel'.bundle orders old ord (shiftNum s v) bank') (hist.addrShift s old σ v)
      (hist.fiberShift s v)
  | [], _, _, _, _, _, _, _, _, _, _, .nil .., .nil .., old, σ, ord, hord, _, v, hrec, _, _ =>
    Bundle.ShiftMatch.identity old.Address _ _ _ _ _ _ (σ v) _ (hord v)
      (congrArg (fun f => ∑ i, f i) hrec)
  | _ :: js, _, _, _, _, _, _, _, _, _, _,
      .cons (step := step) (rest := rest) _ horder _ grid _ later,
      .cons _ horder' _ grid' _ later', old, σ, ord, hord, hagree, v, hrec, bank, bank' => by
    have hE := step.addrOrder_shiftCompatible (historyLaneEmbed port suffix js s) old σ
      (orders.shrink step) (hshift step _) hord
    refine Bundle.ShiftMatch.congr_fiber
      (ρ := PreparedContraction.composeFiberCongr (rest.fiberShift s v)
        fun mid => step.fiberShift (historyLaneEmbed port suffix js s) mid.val) (fun _ => rfl) ?_
    exact Bundle.ShiftMatch.append bank bank'
      (bundle_shiftMatch orders hshift label hlabel later later' (step.terminalRecords old)
        (step.addrShift _ old σ) _ hE hagree.1 v hrec bank.upper bank'.upper)
      (fun mid => Bundle.ShiftMatch.rekey _ _ _ _ (step.addrShift _ old σ mid.val)
        (by
          have e := step.leafBundle_shiftMatch _ grid grid' mid.val (orders.shrink step mid.val)
            label hlabel horder horder' (fun _ e _ => hagree.2.1 e)
            (fun m p => hagree.2.2 m.motif p)
            (bank.lower mid).unrekey (bank'.lower (rest.fiberShift s v mid)).unrekey
          rw [← hshift step _ mid.val] at e
          exact e)
        (hE mid.val) fun a => by cases a <;> rfl)
      (rest.recover_addrShift s (step.terminalRecords old) (step.addrShift _ old σ) v)

end NativeOwnerSchedule.SelectedShrinks

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane
