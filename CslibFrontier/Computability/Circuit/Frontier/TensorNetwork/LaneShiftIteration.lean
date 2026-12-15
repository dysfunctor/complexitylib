/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LaneShiftHistory

/-!
# The local data of a selected iteration under lane translation

A block translates a restored position by `t` and its pre-refresh position by `t` placed above
the port bits; an iteration composes the block embeddings (`BlockTables.iterationLaneEmbed`).
The addresses of blocks and iterations at a position and at its translate correspond, their
orders agree under translation in lane-invariant stage orders, and record recovery commutes with
the correspondences.

Two selections of one block agree under translation (`BlockTables.BlockSelection.ShiftAgree`)
when their refresh terms do (`RefreshNumbering.RefreshDataShift`) and, over the position, their
shrinking selections do and the received widths agree. Two selections of one iteration agree
(`NativeOwnerSchedule.SelectedBlocks.ShiftAgree`) when, at every block, the selections over the
position do. Their extracted local data at a position and at its translate are then equal.

## Main definitions

* `BlockVertexHistory.addrShift`, `BlockTables.VertexIteration.addrShift`: corresponding
  addresses.
* `BlockTables.BlockSelection.ShiftAgree`, `NativeOwnerSchedule.SelectedBlocks.ShiftAgree`.

## Main results

* `BlockTables.BlockSelection.bundle_shiftMatch`: translated block bundles shift-match.
* `NativeOwnerSchedule.SelectedBlocks.bundle_shiftMatch`: translated iteration bundles
  shift-match.
* `NativeOwnerSchedule.SelectedBlocks.extract_shift`: equal local data at translated positions.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane

open Recipe RefreshNumbering PortRefresh RotationMap

/-! ### Positions of a shrinking history at two translates -/

namespace NativeOwnerSchedule.SelectedShrinks

variable {K : Type} [Field K] {S : ShrinkGrid K} {port suffix : ℕ} (s : BitString (port + suffix))

open SixPartyLayout.NativeShrinkLookupBatch in
/-- **The bundles of two selections of one shrinking history shift-match** at `w` and at any
position `w'` equal to the translate of `w`. -/
theorem bundle_shiftMatch_of_eq [ScalarIndex K] (orders : StageOrders)
    (hinv : orders.LaneInvariant) {js : List ℕ} {n : ℕ}
    {A : Level n (2 ^ js.headD port) (laneBits port suffix js)}
    {C : Level (beforeRefresh js n) (2 ^ port) (port + suffix)}
    {hist : ShrinkVertexHistory port suffix js A C} {N N' : A.Network K}
    {M M' : C.Network K} {words words' : PayloadTape (guessRows port suffix js n)}
    (sel : SelectedShrinks S port suffix hist N M words)
    (sel' : SelectedShrinks S port suffix hist N' M' words')
    (old : RecordFamily (NumberedPosition n (laneBits port suffix js)))
    (σ : ∀ u, old.Address u ≃ old.Address (shiftNum (historyLaneEmbed port suffix js s) u))
    (ord : AddrOrder old) (hord : ord.ShiftCompatible (historyLaneEmbed port suffix js s) σ)
    {w w' : NumberedPosition (beforeRefresh js n) (port + suffix)} (hw : shiftNum s w = w')
    (hagree : sel.ShiftAgree s sel' w)
    (hrec : levelRecWidth C (shiftNum s w) M'.width = levelRecWidth C w M.width)
    (bank : (sel.prepared old).ScalarBank w (ScalarIndex.scalar (K := K)))
    (bank' : (sel'.prepared old).ScalarBank w' (ScalarIndex.scalar (K := K))) :
    Bundle.ShiftMatch (sel.bundle orders old ord w bank) (sel'.bundle orders old ord w' bank')
      ((hist.addrShift s old σ w).trans (Equiv.cast (congrArg _ hw)))
      ((hist.fiberShift s w).trans (Equiv.subtypeEquivRight fun u => by rw [hw])) := by
  subst hw
  have h := sel.bundle_shiftMatch s orders hinv sel' old σ ord hord w hagree hrec bank bank'
  exact ⟨h.data, h.order, h.owners⟩

end NativeOwnerSchedule.SelectedShrinks

/-! ### Orders of sums -/

theorem val_order_cast {X : Type} {R : RecordFamily X} (ord : AddrOrder R) {w₁ w₂ : X}
    (h : w₁ = w₂) (y : R.Address w₁) :
    (ord.order w₂ (Equiv.cast (congrArg R.Address h) y) : ℕ) = ord.order w₁ y := by
  subst h
  rfl

/-- The order of a sum of records followed by addresses, under a correspondence fixing the
records. -/
theorem val_sumCongr_shift {P Q Q' : Type} {c c' d d' : ℕ} (O₁ : P ≃ Fin c) (O₂ : P ≃ Fin c')
    (hO : ∀ k, (O₂ k : ℕ) = O₁ k) (o₁ : Q ≃ Fin d) (o₂ : Q' ≃ Fin d') (τ : Q ≃ Q')
    (ho : ∀ a, (o₂ (τ a) : ℕ) = o₁ a) (x : P ⊕ Q) :
    (((Equiv.sumCongr O₂ o₂).trans finSumFinEquiv) (Equiv.sumCongr (Equiv.refl P) τ x) : ℕ) =
      ((Equiv.sumCongr O₁ o₁).trans finSumFinEquiv) x := by
  obtain rfl : c' = c := Fin.equiv_iff_eq.mp ⟨O₂.symm.trans O₁⟩
  rcases x with k | a
  · simp [hO]
  · simp [ho]

/-- Recovery at a position equal to another, through the cast of its addresses. -/
theorem RecordTransfer.recover_cast {V W : Type} {R : RecordFamily V} {T : RecordFamily W}
    {place : V → W} (tr : RecordTransfer R T place) {w₁ w₂ : W} (h : w₁ = w₂)
    (y : T.Address w₁) :
    tr.recover w₂ (Equiv.cast (congrArg T.Address h) y) =
      (tr.recover w₁ y).map fun p => ⟨⟨p.1.val, p.1.property.trans h⟩, p.2⟩ := by
  subst h
  change tr.recover w₁ y = _
  cases tr.recover w₁ y <;> rfl

/-! ### A block -/

namespace BlockVertexHistory

variable {D : Type} [Fintype D] {port d₀ pad suffix n : ℕ}
  {ports : RotationMap (Fin (2 ^ port)) D} {hn : 2 ≤ 2 ^ port}
  {nl : ∀ v i, ports.neighbor v i ≠ v} {slots : Slot D pad ≃ Fin d₀} {js : List ℕ}
  {A : Level n (2 ^ js.headD port) (laneBits port suffix js)}
  {F : Level (beforeRefresh js n * 2 ^ port) d₀ suffix}
  (history : BlockVertexHistory ports hn nl slots js A F) (t : BitString suffix)

/-- A remaining lane of the restored level as an input lane of a block. -/
abbrev blockLaneEmbed (port suffix : ℕ) (js : List ℕ) (t : BitString suffix) :
    BitString (laneBits port suffix js) :=
  historyLaneEmbed port suffix js (refreshLaneEmbed port suffix t)

omit [Fintype D] in
/-- **The block placement commutes with translation.** -/
theorem place_shiftNum (u : NumberedPosition n (laneBits port suffix js)) :
    history.place (shiftNum (blockLaneEmbed port suffix js t) u) =
      shiftNum t (history.place u) :=
  (congrArg (vertices history.middle ports hn nl slots)
    (history.shrinking.place_shiftNum (refreshLaneEmbed port suffix t) u)).trans
    (vertices_shiftNum history.middle ports hn nl slots t _)

/-- The fiber of a restored position and the fiber of its translate. -/
def fiberShift (v : NumberedPosition (beforeRefresh js n * 2 ^ port) suffix) :
    {u // history.place u = v} ≃ {u // history.place u = shiftNum t v} :=
  Equiv.subtypeEquiv
    ((Equiv.refl _).prodCongr (Equiv.addRight (blockLaneEmbed port suffix js t))) fun u => by
      change history.place u = v ↔
        history.place (shiftNum (blockLaneEmbed port suffix js t) u) = shiftNum t v
      rw [history.place_shiftNum]
      exact (shiftNum_injective t).eq_iff.symm

omit [Fintype D] in
/-- The pre-refresh position of a translate, as the translate of the pre-refresh position. -/
theorem vertices_symm_shiftNum' (v : NumberedPosition (beforeRefresh js n * 2 ^ port) suffix) :
    shiftNum (refreshLaneEmbed port suffix t)
        ((vertices history.middle ports hn nl slots).symm v) =
      (vertices history.middle ports hn nl slots).symm (shiftNum t v) :=
  (vertices_symm_shiftNum history.middle ports hn nl slots t v).symm

/-- The addresses of a block at a position and at its translate: the same refresh records, and
the corresponding addresses of the pre-refresh positions. -/
def addrShift (old : RecordFamily (NumberedPosition n (laneBits port suffix js)))
    (σ : ∀ u, old.Address u ≃ old.Address (shiftNum (blockLaneEmbed port suffix js t) u))
    (v : NumberedPosition (beforeRefresh js n * 2 ^ port) suffix) :
    (history.terminalRecords old).Address v ≃
      (history.terminalRecords old).Address (shiftNum t v) :=
  Equiv.sumCongr (Equiv.refl _)
    ((history.shrinking.addrShift (refreshLaneEmbed port suffix t) old σ _).trans
      (Equiv.cast (congrArg _ (history.vertices_symm_shiftNum' t v))))

/-- **The block address order agrees under translation**, for lane-invariant stage orders and an
old address order that agrees under translation. -/
theorem addrOrder_shiftCompatible (orders : StageOrders) (hinv : orders.LaneInvariant)
    {old : RecordFamily (NumberedPosition n (laneBits port suffix js))}
    (σ : ∀ u, old.Address u ≃ old.Address (shiftNum (blockLaneEmbed port suffix js t) u))
    {ord : AddrOrder old} (hord : ord.ShiftCompatible (blockLaneEmbed port suffix js t) σ) :
    (history.addrOrder orders ord).ShiftCompatible t (history.addrShift t old σ) := by
  intro v x
  have hS := history.shrinking.addrOrder_shiftCompatible (refreshLaneEmbed port suffix t) orders
    hinv σ hord
  refine val_sumCongr_shift _ _ (fun k => ?_) _ _ _ (fun a => ?_) x
  · rw [hinv.refresh ports pad t v]
    rfl
  · exact (val_order_cast _ (history.vertices_symm_shiftNum' t v) _).trans (hS _ a)

omit [Fintype D] in
/-- A pre-refresh position over `v`, translated, is the pre-refresh position of the translate. -/
theorem shiftNum_fiber (v : NumberedPosition (beforeRefresh js n * 2 ^ port) suffix)
    (mid : {z // vertices history.middle ports hn nl slots z = v}) :
    shiftNum (refreshLaneEmbed port suffix t) mid.val =
      (refreshFiberShift history.middle ports hn nl slots t v mid).val := by
  obtain ⟨z, rfl⟩ := mid
  rw [refreshFiberShift_val, vertices_symm_shiftNum, Equiv.symm_apply_apply]

/-- **Record recovery through a block commutes with translation.** -/
theorem recover_addrShift (old : RecordFamily (NumberedPosition n (laneBits port suffix js)))
    (σ : ∀ u, old.Address u ≃ old.Address (shiftNum (blockLaneEmbed port suffix js t) u))
    (v : NumberedPosition (beforeRefresh js n * 2 ^ port) suffix)
    (x : (history.terminalRecords old).Address v) :
    (history.recordTransfer old).recover (shiftNum t v) (history.addrShift t old σ v x) =
      ((history.recordTransfer old).recover v x).map
        fun p => ⟨history.fiberShift t v p.1, σ p.1.val p.2⟩ := by
  rcases x with k | e
  · rfl
  · change Option.map _ ((history.shrinking.recordTransfer old).recover _
        (Equiv.cast (congrArg _ (history.vertices_symm_shiftNum' t v))
          (history.shrinking.addrShift _ old σ _ e))) =
      Option.map _ (Option.map _ ((history.shrinking.recordTransfer old).recover _ e))
    rw [RecordTransfer.recover_cast _ (history.vertices_symm_shiftNum' t v),
      ShrinkVertexHistory.recover_addrShift]
    cases (history.shrinking.recordTransfer old).recover _ e <;> rfl

end BlockVertexHistory

namespace RefreshNumbering

variable {K D : Type} [Field K] [ScalarIndex K] {n p r d₀ pad : ℕ}
  {L : Level n (2 ^ p) (p + r)} {N N' : L.Network K} {ports : RotationMap (Fin (2 ^ p)) D}
  {hn : 2 ≤ 2 ^ p} {nl : ∀ v i, ports.neighbor v i ≠ v} {slots : Slot D pad ≃ Fin d₀}
  {t : BitString r} {v : Fin (n * 2 ^ p) × BitString r}
  {term : (plan L N).PortTerm (G := ports) (K := K)}
  {term' : (plan L N').PortTerm (G := ports) (K := K)}

open SixPartyLayout.NativeShrinkLookupBatch in
/-- The leaf bundles of translated refresh selections shift-match, in any orders at the
translate equal to the transported orders. -/
theorem RefreshDataShift.leafBundle_shiftMatch_of_eq
    (h : RefreshDataShift L ports hn nl slots t v term term') (O : RefreshOrders ports pad v)
    {O' : RefreshOrders ports pad (shiftNum t v)} (hO : O' = O.laneShift t)
    (bank : (preparedTerm (hn := hn) (nl := nl) (slots := slots) term).ScalarBank v
      (ScalarIndex.scalar (K := K)))
    (bank' : (preparedTerm (hn := hn) (nl := nl) (slots := slots) term').ScalarBank
      (shiftNum t v) (ScalarIndex.scalar (K := K))) :
    Bundle.ShiftMatch (leafBundle L N ports hn nl slots v term O bank)
      (leafBundle L N' ports hn nl slots (shiftNum t v) term' O' bank')
      (Equiv.refl _) (refreshFiberShift L ports hn nl slots t v) := by
  subst hO
  exact h.leafBundle_shiftMatch O bank bank'

end RefreshNumbering

namespace BlockTables.BlockSelection

open NativeOwnerSchedule

variable {K D : Type} [Field K] [Fintype D] [DecidableEq D] {B : BlockTables K D}
  {valid : B.Valid} {n suffix : ℕ}
  {A : Level n B.degree (laneBits B.port suffix B.degrees)}
  {F : Level (B.nextBases n) B.degree suffix}
  {history : BlockVertexHistory B.graph valid.portOrder valid.loopless B.slots B.degrees A F}
  {input input' : A.Network K} {output output' : F.Network K}

/-- **Two selections of one block agree under translation by `t` at `v`**: their refresh terms
agree under translation at `v`, and at the pre-refresh position over `v` their shrinking
selections agree under translation and the received widths agree. -/
structure ShiftAgree (choice : B.BlockSelection valid history input output)
    (choice' : B.BlockSelection valid history input' output')
    (shrinking : SelectedShrinks B.grid B.port suffix history.shrinking input choice.middle
      choice.tape)
    (shrinking' : SelectedShrinks B.grid B.port suffix history.shrinking input' choice'.middle
      choice'.tape)
    (t : BitString suffix) (v : NumberedPosition (B.nextBases n) suffix) : Prop where
  /-- The refresh terms agree under translation. -/
  refresh : RefreshDataShift history.middle B.graph valid.portOrder valid.loopless B.slots t v
    choice.term choice'.term
  /-- The shrinking selections agree under translation over `v`. -/
  shrinking : ∀ w, vertices history.middle B.graph valid.portOrder valid.loopless B.slots w = v →
    shrinking.ShiftAgree (refreshLaneEmbed B.port suffix t) shrinking' w
  /-- The received widths of the pre-refresh position over `v` and of its translate agree. -/
  recv : ∀ w, vertices history.middle B.graph valid.portOrder valid.loopless B.slots w = v →
    levelRecWidth history.middle (shiftNum (refreshLaneEmbed B.port suffix t) w)
      choice'.middle.width = levelRecWidth history.middle w choice.middle.width

open SixPartyLayout.NativeShrinkLookupBatch in
/-- **The bundles of two selections of one block shift-match** at `v` and at its translate by
`t`, when the selections agree under translation at `v` and the old address order agrees under
translation. -/
theorem bundle_shiftMatch [ScalarIndex K] (orders : StageOrders) (hinv : orders.LaneInvariant)
    (choice : B.BlockSelection valid history input output)
    (choice' : B.BlockSelection valid history input' output')
    (shrinking : SelectedShrinks B.grid B.port suffix history.shrinking input choice.middle
      choice.tape)
    (shrinking' : SelectedShrinks B.grid B.port suffix history.shrinking input' choice'.middle
      choice'.tape)
    (t : BitString suffix)
    (old : RecordFamily (NumberedPosition n (laneBits B.port suffix B.degrees)))
    (σ : ∀ u, old.Address u ≃
      old.Address (shiftNum (BlockVertexHistory.blockLaneEmbed B.port suffix B.degrees t) u))
    (ord : AddrOrder old)
    (hord : ord.ShiftCompatible (BlockVertexHistory.blockLaneEmbed B.port suffix B.degrees t) σ)
    (v : NumberedPosition (B.nextBases n) suffix)
    (h : ShiftAgree choice choice' shrinking shrinking' t v)
    (bank : (choice.prepared shrinking old).ScalarBank v (ScalarIndex.scalar (K := K)))
    (bank' : (choice'.prepared shrinking' old).ScalarBank (shiftNum t v)
      (ScalarIndex.scalar (K := K))) :
    Bundle.ShiftMatch (choice.bundle orders shrinking old ord v bank)
      (choice'.bundle orders shrinking' old ord (shiftNum t v) bank')
      (history.addrShift t old σ v) (history.fiberShift t v) := by
  have hE := history.addrOrder_shiftCompatible t orders hinv σ hord
  cases history with
  | mk middle shrink restored =>
    cases restored
    dsimp only [BlockSelection.bundle]
    apply Bundle.ShiftMatch.ofHEq_left
    intro bnk
    apply Bundle.ShiftMatch.ofHEq_right
    intro bnk'
    refine Bundle.ShiftMatch.congr_fiber
      (ρ := appendFiberShift (refreshFiberShift middle B.graph valid.portOrder valid.loopless
        B.slots t v) fun mid => (shrink.fiberShift (refreshLaneEmbed B.port suffix t) mid.val).trans
          (Equiv.subtypeEquivRight fun u => by
            rw [BlockVertexHistory.shiftNum_fiber ⟨middle, shrink, rfl⟩ t v mid]))
      (fun _ => rfl) ?_
    exact Bundle.ShiftMatch.append bnk bnk'
      (Bundle.ShiftMatch.rekey _ _ _ _ _
        (h.refresh.leafBundle_shiftMatch_of_eq (orders.refresh B.graph _ v)
          (hinv.refresh B.graph _ t v) _ _) (hE v) fun a => by cases a <;> rfl)
      (fun mid => shrinking.bundle_shiftMatch_of_eq (refreshLaneEmbed B.port suffix t) orders hinv
        shrinking' old σ ord hord (BlockVertexHistory.shiftNum_fiber ⟨middle, shrink, rfl⟩ t v mid)
        (h.shrinking mid.val mid.property) (h.recv mid.val mid.property) _ _)
      fun x => by cases x <;> rfl

end BlockTables.BlockSelection

/-! ### A selected iteration -/

namespace BlockTables

variable {K D : Type} [Field K] [Fintype D] [DecidableEq D] (B : BlockTables K D)

/-- A terminal lane as an input lane of an iteration of `depth` blocks. -/
def iterationLaneEmbed (r : ℕ) : (depth : ℕ) → BitString r → BitString (B.inputLanes r depth)
  | 0, s => s
  | depth + 1, s => BlockVertexHistory.blockLaneEmbed B.port (B.inputLanes r depth) B.degrees
    (iterationLaneEmbed r depth s)

namespace VertexIteration

variable {B} {r : ℕ} (s : BitString r)

omit [Field K] [DecidableEq D] in
/-- **The iteration placement commutes with translation.** -/
theorem place_shiftNum : {depth n : ℕ} → {L : Level n B.degree (B.inputLanes r depth)} →
    {F : Level (B.outputBases depth n) B.degree r} → (history : VertexIteration B r depth L F) →
    (u : NumberedPosition n (B.inputLanes r depth)) →
    history.place (shiftNum (B.iterationLaneEmbed r depth s) u) = shiftNum s (history.place u)
  | 0, _, _, _, .nil _, _ => rfl
  | _ + 1, _, _, _, .cons block rest, u =>
    (congrArg rest.place (block.place_shiftNum (B.iterationLaneEmbed r _ s) u)).trans
      (place_shiftNum rest (block.place u))

variable {depth n : ℕ} {L : Level n B.degree (B.inputLanes r depth)}
  {F : Level (B.outputBases depth n) B.degree r}

/-- The fiber of a terminal position and the fiber of its translate. -/
def fiberShift (history : VertexIteration B r depth L F)
    (v : NumberedPosition (B.outputBases depth n) r) :
    {u // history.place u = v} ≃ {u // history.place u = shiftNum s v} :=
  Equiv.subtypeEquiv ((Equiv.refl _).prodCongr (Equiv.addRight (B.iterationLaneEmbed r depth s)))
    fun u => by
      change history.place u = v ↔
        history.place (shiftNum (B.iterationLaneEmbed r depth s) u) = shiftNum s v
      rw [place_shiftNum s history]
      exact (shiftNum_injective s).eq_iff.symm

/-- The addresses at the end of an iteration at a position and at its translate, block after
block. -/
def addrShift : {depth n : ℕ} → {L : Level n B.degree (B.inputLanes r depth)} →
    {F : Level (B.outputBases depth n) B.degree r} → (history : VertexIteration B r depth L F) →
    (old : RecordFamily (NumberedPosition n (B.inputLanes r depth))) →
    (∀ u, old.Address u ≃ old.Address (shiftNum (B.iterationLaneEmbed r depth s) u)) →
    ∀ v, (history.terminalRecords old).Address v ≃
      (history.terminalRecords old).Address (shiftNum s v)
  | 0, _, _, _, .nil _, _, σ => σ
  | _ + 1, _, _, _, .cons block rest, old, σ =>
    addrShift rest (block.terminalRecords old) (block.addrShift _ old σ)

omit [Field K] [DecidableEq D] in
/-- **The iteration address order agrees under translation.** -/
theorem addrOrder_shiftCompatible (orders : StageOrders) (hinv : orders.LaneInvariant) :
    {depth n : ℕ} → {L : Level n B.degree (B.inputLanes r depth)} →
    {F : Level (B.outputBases depth n) B.degree r} → (history : VertexIteration B r depth L F) →
    {old : RecordFamily (NumberedPosition n (B.inputLanes r depth))} →
    (σ : ∀ u, old.Address u ≃ old.Address (shiftNum (B.iterationLaneEmbed r depth s) u)) →
    {ord : AddrOrder old} → ord.ShiftCompatible (B.iterationLaneEmbed r depth s) σ →
    (history.addrOrder orders ord).ShiftCompatible s (history.addrShift s old σ)
  | 0, _, _, _, .nil _, _, _, _, h => h
  | _ + 1, _, _, _, .cons block rest, _, σ, _, h =>
    addrOrder_shiftCompatible orders hinv rest _
      (block.addrOrder_shiftCompatible _ orders hinv σ h)

omit [Field K] [DecidableEq D] in
/-- **Record recovery through an iteration commutes with translation.** -/
theorem recover_addrShift : {depth n : ℕ} → {L : Level n B.degree (B.inputLanes r depth)} →
    {F : Level (B.outputBases depth n) B.degree r} → (history : VertexIteration B r depth L F) →
    (old : RecordFamily (NumberedPosition n (B.inputLanes r depth))) →
    (σ : ∀ u, old.Address u ≃ old.Address (shiftNum (B.iterationLaneEmbed r depth s) u)) →
    ∀ v x, (history.recordTransfer old).recover (shiftNum s v) (history.addrShift s old σ v x) =
      ((history.recordTransfer old).recover v x).map
        fun p => ⟨history.fiberShift s v p.1, σ p.1.val p.2⟩
  | 0, _, _, _, .nil _, _, _, _, _ => rfl
  | _ + 1, _, _, _, .cons block rest, old, σ, v, x => by
    change (((rest.recordTransfer _).recover (shiftNum s v)
      (rest.addrShift s _ (block.addrShift _ old σ) v x)).bind _) = _
    refine (congrArg (fun o => Option.bind o _) (recover_addrShift rest
      (block.terminalRecords old) (block.addrShift _ old σ) v x)).trans ?_
    change _ = (((rest.recordTransfer _).recover v x).bind _).map _
    refine (Option.bind_map ..).trans ((congrArg _ (funext fun p => ?_)).trans
      (Option.map_bind ..).symm)
    obtain ⟨mid, m⟩ := p
    refine (congrArg (Option.map _) (block.recover_addrShift _ old σ mid.val m)).trans ?_
    change _ = Option.map _ (Option.map _ ((block.recordTransfer old).recover mid.val m))
    cases (block.recordTransfer old).recover mid.val m <;> rfl

end VertexIteration

end BlockTables

namespace NativeOwnerSchedule.SelectedBlocks

open BlockTables

variable {K D : Type} [Field K] [Fintype D] [DecidableEq D] {B : BlockTables K D}
  {valid : B.Valid} {r : ℕ} (s : BitString r)

/-- **Two selections of one iteration agree under translation by `s` at `v`**: at every block,
the selections of every position over `v` agree under translation. -/
def ShiftAgree : {depth n : ℕ} → {A : Level n B.degree (B.inputLanes r depth)} →
    {F : Level (B.outputBases depth n) B.degree r} →
    {history : VertexIteration B r depth A F} → {input input' : A.Network K} →
    {output output' : F.Network K} → {tape tape' : B.IterationTape r depth n} →
    SelectedBlocks valid r history input output tape →
    SelectedBlocks valid r history input' output' tape' →
    NumberedPosition (B.outputBases depth n) r → Prop
  | 0, _, _, _, _, _, _, _, _, _, _, .nil .., .nil .., _ => True
  | depth + 1, _, _, _, _, _, _, _, _, _, _, .cons (rest := rest) choice _ shrinking later,
      .cons choice' _ shrinking' later', v =>
    ShiftAgree later later' v ∧ ∀ mid : {z // rest.place z = v},
      choice.ShiftAgree choice' shrinking shrinking' (B.iterationLaneEmbed r depth s) mid.val

open SixPartyLayout.NativeShrinkLookupBatch in
/-- **The bundles of two selections of one iteration shift-match** at `v` and at its translate
by `s`, when the selections agree under translation at `v`, the received widths of the two
terminal positions agree, and the old address order agrees under translation. -/
theorem bundle_shiftMatch [ScalarIndex K] (orders : StageOrders) (hinv : orders.LaneInvariant) :
    {depth n : ℕ} → {A : Level n B.degree (B.inputLanes r depth)} →
    {F : Level (B.outputBases depth n) B.degree r} →
    {history : VertexIteration B r depth A F} → {input input' : A.Network K} →
    {output output' : F.Network K} → {tape tape' : B.IterationTape r depth n} →
    (sel : SelectedBlocks valid r history input output tape) →
    (sel' : SelectedBlocks valid r history input' output' tape') →
    (old : RecordFamily (NumberedPosition n (B.inputLanes r depth))) →
    (σ : ∀ u, old.Address u ≃ old.Address (shiftNum (B.iterationLaneEmbed r depth s) u)) →
    (ord : AddrOrder old) → ord.ShiftCompatible (B.iterationLaneEmbed r depth s) σ →
    (v : NumberedPosition (B.outputBases depth n) r) → sel.ShiftAgree s sel' v →
    levelRecWidth F (shiftNum s v) output'.width = levelRecWidth F v output.width →
    (bank : (sel.prepared old).ScalarBank v (ScalarIndex.scalar (K := K))) →
    (bank' : (sel'.prepared old).ScalarBank (shiftNum s v) (ScalarIndex.scalar (K := K))) →
    Bundle.ShiftMatch (sel.bundle orders old ord v bank)
      (sel'.bundle orders old ord (shiftNum s v) bank') (history.addrShift s old σ v)
      (history.fiberShift s v)
  | 0, _, _, _, _, _, _, _, _, _, _, .nil .., .nil .., old, σ, ord, hord, v, _, hrec, _, _ =>
    Bundle.ShiftMatch.identity old.Address _ _ _ _ _ _ (σ v) _ (hord v)
      (congrArg (fun f => ∑ i, f i) hrec)
  | depth + 1, _, _, _, _, _, _, _, _, _, _, .cons (block := block) (rest := rest) choice _
      shrinking later, .cons choice' _ shrinking' later', old, σ, ord, hord, v, hagree, hrec,
      bank, bank' => by
    have hE := block.addrOrder_shiftCompatible (B.iterationLaneEmbed r depth s) orders hinv σ hord
    refine Bundle.ShiftMatch.congr_fiber (ρ := appendFiberShift (rest.fiberShift s v)
      fun mid => block.fiberShift (B.iterationLaneEmbed r depth s) mid.val) (fun _ => rfl) ?_
    exact Bundle.ShiftMatch.append bank bank'
      (bundle_shiftMatch orders hinv later later' (block.terminalRecords old)
        (block.addrShift _ old σ) _ hE v hagree.1 hrec bank.upper bank'.upper)
      (fun mid => choice.bundle_shiftMatch orders hinv choice' shrinking shrinking' _ old σ ord
        hord mid.val (hagree.2 mid) _ _)
      (rest.recover_addrShift s (block.terminalRecords old) (block.addrShift _ old σ) v)

variable {depth n : ℕ} {A : Level n B.degree (B.inputLanes r depth)}
  {F : Level (B.outputBases depth n) B.degree r}
  {history : VertexIteration B r depth A F} {input input' : A.Network K}
  {output output' : F.Network K} {tape tape' : B.IterationTape r depth n}

open SixPartyLayout.NativeShrinkLookupBatch in
/-- **The local data of two selections of one iteration agree at translated positions**, in
lane-invariant stage orders, when the selections agree under translation at `x` and the received
widths of `x` and of its translate agree. -/
theorem extract_shift [ScalarIndex K] (orders : StageOrders) (hinv : orders.LaneInvariant)
    (sel : SelectedBlocks valid r history input output tape)
    (sel' : SelectedBlocks valid r history input' output' tape')
    (x : NumberedPosition (B.outputBases depth n) r) (hagree : sel.ShiftAgree s sel' x)
    (hrec : levelRecWidth F (shiftNum s x) output'.width = levelRecWidth F x output.width)
    (bank : (sel.prepared (RecordFamily.original _)).ScalarBank x
      (ScalarIndex.scalar (K := K)))
    (bank' : (sel'.prepared (RecordFamily.original _)).ScalarBank (shiftNum s x)
      (ScalarIndex.scalar (K := K))) :
    sel'.extract orders (shiftNum s x) bank' = sel.extract orders x bank :=
  (sel.bundle_shiftMatch s orders hinv sel' _ (fun _ => Equiv.refl _) _
    (AddrOrder.original_shiftCompatible _) x hagree hrec bank bank').data

open SixPartyLayout.NativeShrinkLookupBatch in
/-- **The recipes of two selections of one iteration agree at translated positions.** -/
theorem extract_recipe_shift [ScalarIndex K] (orders : StageOrders) (hinv : orders.LaneInvariant)
    (sel : SelectedBlocks valid r history input output tape)
    (sel' : SelectedBlocks valid r history input' output' tape')
    (x : NumberedPosition (B.outputBases depth n) r) (hagree : sel.ShiftAgree s sel' x)
    (hrec : levelRecWidth F (shiftNum s x) output'.width = levelRecWidth F x output.width)
    (bank : (sel.prepared (RecordFamily.original _)).ScalarBank x
      (ScalarIndex.scalar (K := K)))
    (bank' : (sel'.prepared (RecordFamily.original _)).ScalarBank (shiftNum s x)
      (ScalarIndex.scalar (K := K))) :
    (sel'.extract orders (shiftNum s x) bank').recipe = (sel.extract orders x bank).recipe :=
  congrArg LocalData.recipe (extract_shift s orders hinv sel sel' x hagree hrec bank bank')

end NativeOwnerSchedule.SelectedBlocks

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane
