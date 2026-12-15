/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LaneShiftRefresh
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LocalRecipeShrinkShift

/-!
# The bundle of a shrinking history under lane translation

Translating a terminal position of a shrinking history by a lane `s` translates every position of
its fiber by `s` embedded below the mask, slot and tag bits of every stage
(`historyLaneEmbed`). The addresses at a position and at its translate correspond stage after
stage (`ShrinkVertexHistory.addrShift`), and record recovery commutes with the correspondence.

Two selections of one shrinking history agree under translation at `v`
(`NativeOwnerSchedule.SelectedShrinks.ShiftAgree`) when, at every stage, the halo of every
position over `v` agrees with the halo of its translate (`ShrinkVertexStep.HaloShift`: input
widths on the translated halo and payloads of the translated motifs). Their bundles at `v` and at
its translate then shift-match, in stage orders invariant under lane translation
(`StageOrders.LaneInvariant`).

## Main definitions

* `AddrOrder.ShiftCompatible`: an address order that agrees under translation.
* `StageOrders.LaneInvariant`: stage orders compatible at every position and its translate.
* `ShrinkVertexStep.HaloShift`: the halo of a position agrees under translation.
* `NativeOwnerSchedule.SelectedShrinks.ShiftAgree`: two selections agree under translation.

## Main results

* `ShrinkVertexStep.ShrinkDataShift.leafBundle_shiftMatch`: translated stage leaves shift-match.
* `ShrinkVertexHistory.addrOrder_shiftCompatible`, `ShrinkVertexHistory.recover_addrShift`.
* `NativeOwnerSchedule.SelectedShrinks.bundle_shiftMatch`: translated history bundles
  shift-match.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane

open Recipe RefreshNumbering Geometry SixPartyLayout

/-! ### Address orders that agree under translation -/

/-- An address order agrees with a correspondence `σ` of the addresses at every position and at
its translate by `e` when corresponding addresses have the same number. -/
def AddrOrder.ShiftCompatible {n bits : ℕ} {R : RecordFamily (NumberedPosition n bits)}
    (ord : AddrOrder R) (e : BitString bits) (σ : ∀ u, R.Address u ≃ R.Address (shiftNum e u)) :
    Prop :=
  ∀ u a, (ord.order (shiftNum e u) (σ u a) : ℕ) = ord.order u a

theorem AddrOrder.count_shiftNum {n bits : ℕ} {R : RecordFamily (NumberedPosition n bits)}
    (ord : AddrOrder R) (e : BitString bits) (σ : ∀ u, R.Address u ≃ R.Address (shiftNum e u))
    (u : NumberedPosition n bits) : ord.count (shiftNum e u) = ord.count u :=
  Fin.equiv_iff_eq.mp ⟨(ord.order _).symm.trans ((σ u).symm.trans (ord.order u))⟩

/-- The single original address agrees with itself at every translate. -/
theorem AddrOrder.original_shiftCompatible {n bits : ℕ} (e : BitString bits) :
    (AddrOrder.original (NumberedPosition n bits)).ShiftCompatible e fun _ => Equiv.refl _ :=
  fun _ _ => rfl

/-- **Stage orders invariant under lane translation**: the orders of every shrinking stage at a
position and at its translate are compatible, and the orders of every refresh at a translate are
the orders at the position. -/
structure StageOrders.LaneInvariant (orders : StageOrders) : Prop where
  /-- The shrinking orders at a position and at its translate are compatible. -/
  shrink : ∀ {n j r out : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
    {B : Level (n * 2 ^ tagBits (2 ^ j)) out r} (step : ShrinkVertexStep A B) (t : BitString r)
    (v : Fin (n * 2 ^ tagBits (2 ^ j)) × BitString r),
    (orders.shrink step v).Compatible step t (orders.shrink step (shiftNum t v))
  /-- The refresh orders at a translate are the orders at the position. -/
  refresh : ∀ {D : Type} [Fintype D] {n p r : ℕ} (ports : RotationMap (Fin (2 ^ p)) D) (d₀ : ℕ)
    (t : BitString r) (v : Fin (n * 2 ^ p) × BitString r),
    orders.refresh ports d₀ (shiftNum t v) = (orders.refresh ports d₀ v).laneShift t

/-- A shift match under one owner correspondence is a shift match under every owner
correspondence with the same values. -/
theorem _root_.Cslib.Circuits.Frontier.ShrinkPacking.Recipe.Bundle.ShiftMatch.congr_fiber
    {V E W F K : Type} [Finite V] [CommSemiring K]
    {src dst : E → V} {src' dst' : F → W} {N N' : WidthNetwork src dst K}
    {M M' : WidthNetwork src' dst' K} {place : V → W} {A : W → Type} {k : ℕ}
    {scalar : Fin k → K} {eval : PreparedContraction N M place A}
    {eval' : PreparedContraction N' M' place A} {v v' : W} {bank : eval.ScalarBank v scalar}
    {bank' : eval'.ScalarBank v' scalar} {recOf : ((e : F) → BitString (M.width e)) → List Bool}
    {recOf' : ((e : F) → BitString (M'.width e)) → List Bool}
    {lowerRec : {u : V // place u = v} → ((e : E) → BitString (N.width e)) → List Bool}
    {lowerRec' : {u : V // place u = v'} → ((e : E) → BitString (N'.width e)) → List Bool}
    {b : Bundle eval v bank recOf lowerRec} {b' : Bundle eval' v' bank' recOf' lowerRec'}
    {τ : A v ≃ A v'} {ρ ρ' : {u : V // place u = v} ≃ {u : V // place u = v'}}
    (hρ : ∀ u, (ρ' u).val = (ρ u).val) (h : b.ShiftMatch b' τ ρ) : b.ShiftMatch b' τ ρ' :=
  ⟨h.data, h.order, fun u => by rw [show ρ' u = ρ u from Subtype.ext (hρ u)]; exact h.owners u⟩

/-! ### One shrinking stage -/

theorem val_cast_fin {α : Type*} {c : α → ℕ} {a b : α} (h : a = b) (y : Fin (c a)) :
    ((h ▸ y : Fin (c b)) : ℕ) = y := by
  subst h
  rfl

theorem val_sigmaCongrLeft'_snd {α : Type*} {m : ℕ} {c : α → ℕ} (f : α ≃ Fin m) (a : α)
    (y : Fin (c a)) :
    ((Equiv.sigmaCongrLeft' (β := fun a => Fin (c a)) f ⟨a, y⟩).2 : ℕ) = y :=
  val_cast_fin _ y

namespace ShrinkVertexStep

variable {n j r out : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
  {B : Level (n * 2 ^ tagBits (2 ^ j)) out r} (step : ShrinkVertexStep A B) (t : BitString r)
  (old : RecordFamily (NumberedPosition n (shrinkBits j r)))
  (σ : ∀ u, old.Address u ≃ old.Address (shiftNum (shrinkLaneEmbed j r t) u))

/-- The addresses of a shrinking stage at a position and at its translate: corresponding
immediate records, and corresponding old addresses of corresponding old tensors. -/
def addrShift (v : Fin (n * 2 ^ tagBits (2 ^ j)) × BitString r) :
    (step.terminalRecords old).Address v ≃ (step.terminalRecords old).Address (shiftNum t v) :=
  Equiv.sumCongr (step.recordsShift t v) (Equiv.sigmaCongr (step.fiberShift t v) fun u => σ u.val)

private theorem order_addrShift {ord : AddrOrder old}
    (hord : ord.ShiftCompatible (shrinkLaneEmbed j r t) σ)
    {v : Fin (n * 2 ^ tagBits (2 ^ j)) × BitString r} (O₁ : step.ShrinkOrders v)
    (O₂ : step.ShrinkOrders (shiftNum t v)) (h : O₁.Compatible step t O₂)
    (x : (step.terminalRecords old).Address v) :
    (((Equiv.sumCongr O₂.order (((Equiv.sigmaCongrRight fun u => ord.order u.val).trans
        (Equiv.sigmaCongrLeft' O₂.owners)).trans finSigmaFinEquiv)).trans finSumFinEquiv)
        (step.addrShift t old σ v x) : ℕ) =
      ((Equiv.sumCongr O₁.order (((Equiv.sigmaCongrRight fun u => ord.order u.val).trans
        (Equiv.sigmaCongrLeft' O₁.owners)).trans finSigmaFinEquiv)).trans finSumFinEquiv) x := by
  obtain rfl := h.eq_shift
  rcases x with k | ⟨u, a⟩
  · change (((O₁.shift step t).order (step.recordsShift t v k) : ℕ)) = O₁.order k
    rw [ShrinkOrders.shift_order]
  · change O₁.count + (finSigmaFinEquiv (Equiv.sigmaCongrLeft'
        (β := fun w : {w // step.place w = shiftNum t v} => Fin (ord.count w.val))
        (O₁.shift step t).owners ⟨step.fiberShift t v u, ord.order _ (σ u.val a)⟩) : ℕ) =
      O₁.count + (finSigmaFinEquiv (Equiv.sigmaCongrLeft'
        (β := fun w : {w // step.place w = v} => Fin (ord.count w.val)) O₁.owners
          ⟨u, ord.order u.val a⟩) : ℕ)
    congr 1
    refine finSigmaFinEquiv_congr rfl (fun i hi => ?_) _ _ _ _ ?_ ?_
    · exact ord.count_shiftNum _ σ _
    · exact congrArg Fin.val (ShrinkOrders.shift_owners O₁ u)
    · exact (val_sigmaCongrLeft'_snd
        (c := fun w : {w // step.place w = shiftNum t v} => ord.count w.val) _ _ _).trans
        ((hord u.val a).trans (val_sigmaCongrLeft'_snd
          (c := fun w : {w // step.place w = v} => ord.count w.val) _ _ _).symm)

/-- **The stage address order agrees under translation**, for compatible stage orders and an old
address order that agrees under translation. -/
theorem addrOrder_shiftCompatible (O : ∀ v, step.ShrinkOrders v)
    (hO : ∀ v, (O v).Compatible step t (O (shiftNum t v))) {ord : AddrOrder old}
    (hord : ord.ShiftCompatible (shrinkLaneEmbed j r t) σ) :
    (step.addrOrder O ord).ShiftCompatible t (step.addrShift t old σ) :=
  fun v x => step.order_addrShift t old σ hord (O v) _ (hO v) x

variable {K : Type} [Field K] {S : ShrinkGrid K} {N N' : A.Network K}
  {term : step.geometry.PackedTerm (step.inputNetwork N) step.layout out
    (cyclicTag (tagNumbers (tagBits (2 ^ j))))}
  {term' : step.geometry.PackedTerm (step.inputNetwork N') step.layout out
    (cyclicTag (tagNumbers (tagBits (2 ^ j))))}
  {grid : S.SelectedGridTerm (step.inputNetwork N) term}
  {grid' : S.SelectedGridTerm (step.inputNetwork N') term'}

open SixPartyLayout.NativeShrinkLookupBatch in
/-- **The leaf bundles of translated selections shift-match**, in compatible orders, under the
correspondences of the immediate records and of the old tensors. -/
theorem ShrinkDataShift.leafBundle_shiftMatch [ScalarIndex K]
    {v : Fin (n * 2 ^ tagBits (2 ^ j)) × BitString r}
    (h : step.ShrinkDataShift t v S grid grid') (O : step.ShrinkOrders v)
    {O' : step.ShrinkOrders (shiftNum t v)} (hO : O.Compatible step t O')
    (bank : (step.preparedTerm N term S grid).ScalarBank v (ScalarIndex.scalar (K := K)))
    (bank' : (step.preparedTerm N' term' S grid').ScalarBank (shiftNum t v)
      (ScalarIndex.scalar (K := K))) :
    Bundle.ShiftMatch (step.leafBundle N term S grid v O bank)
      (step.leafBundle N' term' S grid' (shiftNum t v) O' bank') (step.recordsShift t v)
      (step.fiberShift t v) :=
  ⟨congrArg LocalData.shrink
    (h.shrinkData_eq_of_index O (fun x => ScalarIndex.number x)
      ScalarIndex.label_scalar bank bank' hO),
    fun a => (val_finCongr_trans O'.order _ _).trans
      ((hO.order a).trans (val_finCongr_trans O.order _ a).symm),
    fun u => (val_finCongr_trans O'.owners _ _).trans
      ((hO.owners u).trans (val_finCongr_trans O.owners _ u).symm)⟩

/-- **The halo of a position agrees under translation**: the input widths at the translate agree
with those at `v` on the translated halo of `v`, and the payloads at the translates of the motifs
with a site at `v` agree with theirs. -/
structure HaloShift (v : Fin (n * 2 ^ tagBits (2 ^ j)) × BitString r)
    (grid : S.SelectedGridTerm (step.inputNetwork N) term)
    (grid' : S.SelectedGridTerm (step.inputNetwork N') term') : Prop where
  /-- The input widths agree on the translated halo. -/
  width : ∀ e, step.HaloDart (relativeBundleOrder step.geometry) v e →
    WidthNetwork.width (step.inputNetwork N') (shiftDart t e) =
      WidthNetwork.width (step.inputNetwork N) e
  /-- The payloads of the translated motifs with a site at `v` agree. -/
  choice : ∀ mo s, step.geometry.roleSite step.layout mo s = step.outputNumbering.nodes.symm v →
    ∀ p, ((grid'.choice (step.geometry.shiftMotif t mo)).val p).val =
      ((grid.choice mo).val p).val

end ShrinkVertexStep

/-! ### A shrinking history -/

/-- A remaining lane of the terminal level as an input lane of a shrinking history: zero mask,
slot and tag bits at every stage. -/
def historyLaneEmbed (port suffix : ℕ) :
    (js : List ℕ) → BitString (port + suffix) → BitString (laneBits port suffix js)
  | [], s => s
  | j :: js, s => shrinkLaneEmbed j (laneBits port suffix js) (historyLaneEmbed port suffix js s)

namespace ShrinkVertexHistory

variable {port suffix : ℕ} (s : BitString (port + suffix))

/-- **The history placement commutes with translation.** -/
theorem place_shiftNum : {js : List ℕ} → {n : ℕ} →
    {A : Level n (2 ^ js.headD port) (laneBits port suffix js)} →
    {C : Level (beforeRefresh js n) (2 ^ port) (port + suffix)} →
    (hist : ShrinkVertexHistory port suffix js A C) → (u : NumberedPosition n _) →
    hist.place (shiftNum (historyLaneEmbed port suffix js s) u) = shiftNum s (hist.place u)
  | [], _, _, _, .nil _, _ => rfl
  | _ :: _, _, _, _, .cons step rest, u =>
    (congrArg rest.place (step.place_shiftNum (historyLaneEmbed port suffix _ s) u)).trans
      (place_shiftNum rest (step.place u))

variable {js : List ℕ} {n : ℕ} {A : Level n (2 ^ js.headD port) (laneBits port suffix js)}
  {C : Level (beforeRefresh js n) (2 ^ port) (port + suffix)}

/-- The fiber of a terminal position and the fiber of its translate. -/
def fiberShift (hist : ShrinkVertexHistory port suffix js A C)
    (v : NumberedPosition (beforeRefresh js n) (port + suffix)) :
    {u // hist.place u = v} ≃ {u // hist.place u = shiftNum s v} :=
  Equiv.subtypeEquiv ((Equiv.refl _).prodCongr (Equiv.addRight (historyLaneEmbed port suffix js s)))
    fun u => by
      change hist.place u = v ↔
        hist.place (shiftNum (historyLaneEmbed port suffix js s) u) = shiftNum s v
      rw [hist.place_shiftNum]
      exact (shiftNum_injective s).eq_iff.symm

theorem fiberShift_val (hist : ShrinkVertexHistory port suffix js A C)
    (v : NumberedPosition (beforeRefresh js n) (port + suffix)) (u : {u // hist.place u = v}) :
    (hist.fiberShift s v u).val = shiftNum (historyLaneEmbed port suffix js s) u.val :=
  rfl

/-- The addresses at the end of a shrinking history at a position and at its translate, stage
after stage, from a correspondence of the old addresses. -/
def addrShift : {js : List ℕ} → {n : ℕ} →
    {A : Level n (2 ^ js.headD port) (laneBits port suffix js)} →
    {C : Level (beforeRefresh js n) (2 ^ port) (port + suffix)} →
    (hist : ShrinkVertexHistory port suffix js A C) →
    (old : RecordFamily (NumberedPosition n (laneBits port suffix js))) →
    (∀ u, old.Address u ≃ old.Address (shiftNum (historyLaneEmbed port suffix js s) u)) →
    ∀ v, (hist.terminalRecords old).Address v ≃ (hist.terminalRecords old).Address (shiftNum s v)
  | [], _, _, _, .nil _, _, σ => σ
  | _ :: _, _, _, _, .cons step rest, old, σ =>
    addrShift rest (step.terminalRecords old) (step.addrShift _ old σ)

/-- **The history address order agrees under translation**, for lane-invariant stage orders and
an old address order that agrees under translation. -/
theorem addrOrder_shiftCompatible (orders : StageOrders) (hinv : orders.LaneInvariant) :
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
    addrOrder_shiftCompatible orders hinv rest _
      (step.addrOrder_shiftCompatible _ old σ _ (hinv.shrink step _) h)

/-- **Record recovery commutes with translation.** -/
theorem recover_addrShift : {js : List ℕ} → {n : ℕ} →
    {A : Level n (2 ^ js.headD port) (laneBits port suffix js)} →
    {C : Level (beforeRefresh js n) (2 ^ port) (port + suffix)} →
    (hist : ShrinkVertexHistory port suffix js A C) →
    (old : RecordFamily (NumberedPosition n (laneBits port suffix js))) →
    (σ : ∀ u, old.Address u ≃ old.Address (shiftNum (historyLaneEmbed port suffix js s) u)) →
    ∀ v x, (hist.recordTransfer old).recover (shiftNum s v) (hist.addrShift s old σ v x) =
      ((hist.recordTransfer old).recover v x).map fun p => ⟨hist.fiberShift s v p.1, σ p.1.val p.2⟩
  | [], _, _, _, .nil _, _, _, _, _ => rfl
  | _ :: _, _, _, _, .cons step rest, old, σ, v, x => by
    change (((rest.recordTransfer _).recover (shiftNum s v)
      (rest.addrShift s _ (step.addrShift _ old σ) v x)).bind _) = _
    refine (congrArg (fun o => Option.bind o _) (recover_addrShift rest (step.terminalRecords old)
      (step.addrShift _ old σ) v x)).trans ?_
    change _ = (((rest.recordTransfer _).recover v x).bind _).map _
    refine (Option.bind_map ..).trans ((congrArg _ (funext fun p => ?_)).trans
      (Option.map_bind ..).symm)
    obtain ⟨mid, k | ⟨u, a⟩⟩ := p <;> rfl

end ShrinkVertexHistory

namespace NativeOwnerSchedule.SelectedShrinks

variable {K : Type} [Field K] {S : ShrinkGrid K} {port suffix : ℕ} (s : BitString (port + suffix))

/-- **Two selections of one shrinking history agree under translation by `s` at `v`**: at every
stage, the halo of every position over `v` agrees with the halo of its translate. -/
def ShiftAgree : {js : List ℕ} → {n : ℕ} →
    {A : Level n (2 ^ js.headD port) (laneBits port suffix js)} →
    {C : Level (beforeRefresh js n) (2 ^ port) (port + suffix)} →
    {hist : ShrinkVertexHistory port suffix js A C} → {N N' : A.Network K} →
    {M M' : C.Network K} → {words words' : PayloadTape (guessRows port suffix js n)} →
    SelectedShrinks S port suffix hist N M words →
    SelectedShrinks S port suffix hist N' M' words' →
    NumberedPosition (beforeRefresh js n) (port + suffix) → Prop
  | [], _, _, _, _, _, _, _, _, _, _, .nil .., .nil .., _ => True
  | _ :: js, _, _, _, _, _, _, _, _, _, _, .cons (step := step) (rest := rest) _ _ _ grid _ later,
      .cons _ _ _ grid' _ later', v =>
    ShiftAgree later later' v ∧ ∀ mid : {z // rest.place z = v},
      step.HaloShift (historyLaneEmbed port suffix js s) mid.val grid grid'

open SixPartyLayout.NativeShrinkLookupBatch in
/-- **The bundles of two selections of one shrinking history shift-match** at `v` and at its
translate by `s`, when the selections agree under translation at `v`, the received widths of the
two terminal positions agree, and the old address order agrees under translation. -/
theorem bundle_shiftMatch [ScalarIndex K] (orders : StageOrders) (hinv : orders.LaneInvariant) :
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
    (v : NumberedPosition (beforeRefresh js n) (port + suffix)) → sel.ShiftAgree s sel' v →
    levelRecWidth C (shiftNum s v) M'.width = levelRecWidth C v M.width →
    (bank : (sel.prepared old).ScalarBank v (ScalarIndex.scalar (K := K))) →
    (bank' : (sel'.prepared old).ScalarBank (shiftNum s v) (ScalarIndex.scalar (K := K))) →
    Bundle.ShiftMatch (sel.bundle orders old ord v bank)
      (sel'.bundle orders old ord (shiftNum s v) bank') (hist.addrShift s old σ v)
      (hist.fiberShift s v)
  | [], _, _, _, _, _, _, _, _, _, _, .nil .., .nil .., old, σ, ord, hord, v, _, hrec, _, _ =>
    Bundle.ShiftMatch.identity old.Address _ _ _ _ _ _ (σ v) _ (hord v)
      (congrArg (fun f => ∑ i, f i) hrec)
  | _ :: js, _, _, _, _, _, _, _, _, _, _,
      .cons (step := step) (rest := rest) _ horder _ grid _ later,
      .cons _ horder' _ grid' _ later', old, σ, ord, hord, v, hagree, hrec, bank, bank' => by
    have hE := step.addrOrder_shiftCompatible (historyLaneEmbed port suffix js s) old σ
      (orders.shrink step) (hinv.shrink step _) hord
    refine Bundle.ShiftMatch.congr_fiber (ρ := appendFiberShift (rest.fiberShift s v)
      fun mid => step.fiberShift (historyLaneEmbed port suffix js s) mid.val) (fun _ => rfl) ?_
    exact Bundle.ShiftMatch.append bank bank'
      (bundle_shiftMatch orders hinv later later' (step.terminalRecords old)
        (step.addrShift _ old σ) _ hE v hagree.1 hrec bank.upper bank'.upper)
      (fun mid => Bundle.ShiftMatch.rekey _ _ _ _ (step.addrShift _ old σ mid.val)
        ((ShrinkVertexStep.ShrinkDataShift.of_halo (step := step)
          (t := historyLaneEmbed port suffix js s) (horder := horder)
          (horder' := horder') (hagree.2 mid).width
          (hagree.2 mid).choice).leafBundle_shiftMatch (O := orders.shrink step mid.val)
          (hO := hinv.shrink step _ mid.val) (bank := _) (bank' := _))
        (hE mid.val) fun a => by cases a <;> rfl)
      (rest.recover_addrShift s (step.terminalRecords old) (step.addrShift _ old σ) v)

end NativeOwnerSchedule.SelectedShrinks

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane
