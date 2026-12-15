/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LocalDecodeShape
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LocalDecodeRegisters
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LocalRecipeIteration
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.SelectedScalarCatalog
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LocalRecipeRefreshCongr

/-!
# Canonical orders and the leaves of a shrinking summand

This file fixes canonical stage orders and shows that the local data of two selected shrinking
summands of one history have the same shape, and the same leaves wherever the two selections
agree on the keys of the leaf.

## Main definitions

* `canonicalOrders`: stage orders from the classical numberings of finite types.
* `ShrinkVertexHistory.stepKeys`: the keys of the stage data of a step at a position: the input
  widths of its halo and the descriptor rows of the motifs with a site there.
* `NativeOwnerSchedule.SelectedShrinks.keysAt`: the keys of the leaf at every path of the local
  data of a selected shrinking summand.

## Main results

* `ShrinkVertexStep.shrinkData_congr_of_rows`: the stage data of a step is fixed by the input
  widths of the halo and the payloads of the motifs with a site at the position; the output
  widths of the position follow.
* `NativeOwnerSchedule.SelectedShrinks.bundle_pair`: two selected summands of one history have
  matching bundles, the same keys, and the same leaves wherever their values agree on the keys.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane

open Recipe Geometry SixPartyLayout PortRefresh RotationMap
open SixPartyLayout.NativeShrinkLookupBatch

open Classical in
/-- **Canonical stage orders**, from the classical numberings of the finite record, owner and
port types. -/
noncomputable def canonicalOrders : StageOrders :=
  StageOrders.mk
    (fun step v =>
      ShrinkVertexStep.ShrinkOrders.mk _ (Finite.equivFin (step.Records v)) _
        (Finite.equivFin _) _ (Finite.equivFin _) _ (Finite.equivFin _)
        _ (fun _ => (Finite.equivFin _).symm))
    (fun _ _ _ => RefreshNumbering.RefreshOrders.mk _ (Finite.equivFin _) _
      (Finite.equivFin _).symm _ (Finite.equivFin _).symm _ (Finite.equivFin _))

theorem val_trans_finCongr {X : Type*} {m a : ℕ} (O : X ≃ Fin m) (h : m = a) (x : X) :
    ((O.trans (finCongr h)) x : ℕ) = O x :=
  rfl

namespace ShrinkVertexStep

variable {K : Type} [Field K] (S : ShrinkGrid K) {n j r out : ℕ}
  {A : Level n (2 ^ j) (shrinkBits j r)} {B : Level (n * 2 ^ tagBits (2 ^ j)) out r}
  (step : ShrinkVertexStep A B)

omit [Field K] in
/-- The motif owning the slot of a half-wire of a position has a site at the position. -/
theorem roleSite_of_halfArc (v : Fin (n * 2 ^ tagBits (2 ^ j)) × BitString r)
    (s : Fin out ⊕ Fin out) {e m i}
    (h : step.outputNumbering.edges.symm (B.halfArc v s) = .inl ⟨e, m, i⟩) :
    ∃ site', step.geometry.roleSite step.layout m site' = step.outputNumbering.nodes.symm v := by
  rcases s with i₀ | i₀
  · have h₁ := step.outputNumbering.source_eq
      (step.outputNumbering.edges.symm (B.halfArc v (.inl i₀)))
    rw [Equiv.apply_symm_apply, h] at h₁
    exact ⟨_, (Equiv.eq_symm_apply _).mpr h₁.symm⟩
  · have h₁ := step.outputNumbering.target_eq
      (step.outputNumbering.edges.symm (B.halfArc v (.inr i₀)))
    rw [Equiv.apply_symm_apply, h] at h₁
    refine ⟨_, (Equiv.eq_symm_apply _).mpr (h₁.symm.trans ?_)⟩
    change site (B.route (B.route.symm ((v.1, i₀), v.2))) = v
    rw [Equiv.apply_symm_apply]
    rfl

/-- **The stage data of a step is fixed by its halo and its rows.** Two selected grid terms in
the relative bundle order have equal stage data at a position, in any banks into
the common scalar list, when their input widths agree on the halo of the position and their
payloads agree at the motifs with a site there. -/
theorem shrinkData_congr_of_rows [ScalarIndex K] {N N' : A.Network K}
    {term : step.geometry.PackedTerm (step.inputNetwork N) step.layout out
      (cyclicTag (tagNumbers (tagBits (2 ^ j))))}
    {term' : step.geometry.PackedTerm (step.inputNetwork N') step.layout out
      (cyclicTag (tagNumbers (tagBits (2 ^ j))))}
    {grid : S.SelectedGridTerm (step.inputNetwork N) term}
    {grid' : S.SelectedGridTerm (step.inputNetwork N') term'}
    (horder : term.order = relativeBundleOrder step.geometry)
    (horder' : term'.order = relativeBundleOrder step.geometry)
    {v : Fin (n * 2 ^ tagBits (2 ^ j)) × BitString r}
    (hw : ∀ e, step.HaloDart (relativeBundleOrder step.geometry) v e →
      (step.inputNetwork N).width e = (step.inputNetwork N').width e)
    (hc : ∀ mo s, step.geometry.roleSite step.layout mo s = step.outputNumbering.nodes.symm v →
      ∀ p, ((grid.choice mo).val p).val = ((grid'.choice mo).val p).val)
    (O : step.ShrinkOrders v)
    (bank : (step.preparedTerm N term S grid).ScalarBank v (ScalarIndex.scalar (K := K)))
    (bank' : (step.preparedTerm N' term' S grid').ScalarBank v
      (ScalarIndex.scalar (K := K))) :
    step.shrinkData N term S grid v O bank = step.shrinkData N' term' S grid' v O bank' := by
  refine step.shrinkData_congr_of_index horder horder' hw hc (fun s => ?_) O
    (fun x => ScalarIndex.number x) ScalarIndex.label_scalar bank bank'
  refine step.outputWidth_eq_of_choice S grid grid' _ fun s' m i hs => ?_
  obtain ⟨site', hsite⟩ := step.roleSite_of_halfArc v s hs
  refine ⟨?_, hc m site' hsite⟩
  rw [horder, horder']
  exact (relativeBundleOrder step.geometry).demandAt_congr m fun e he =>
    hw e (Or.inr ⟨m, site', hsite, he⟩)

/-- Two bundles of one shrinking stage at a position, in the same orders, match. -/
theorem leafBundle_match {N N' : A.Network K}
    {term : step.geometry.PackedTerm (step.inputNetwork N) step.layout out
      (cyclicTag (tagNumbers (tagBits (2 ^ j))))}
    {term' : step.geometry.PackedTerm (step.inputNetwork N') step.layout out
      (cyclicTag (tagNumbers (tagBits (2 ^ j))))}
    (grid : S.SelectedGridTerm (step.inputNetwork N) term)
    (grid' : S.SelectedGridTerm (step.inputNetwork N') term')
    (v : Fin (n * 2 ^ tagBits (2 ^ j)) × BitString r) (O : step.ShrinkOrders v) {k : ℕ}
    {scalar : Fin k → K} (bank : (step.preparedTerm N term S grid).ScalarBank v scalar)
    (bank' : (step.preparedTerm N' term' S grid').ScalarBank v scalar) :
    Bundle.Match (step.leafBundle N term S grid v O bank)
      (step.leafBundle N' term' S grid' v O bank') := by
  refine ⟨LocalData.skel_shrink _ _, fun a => ?_, fun u => ?_⟩
  · dsimp only [leafBundle]
    exact (val_trans_finCongr O.order _ a).trans (val_trans_finCongr O.order _ a).symm
  · dsimp only [leafBundle]
    exact (val_trans_finCongr O.owners _ u).trans (val_trans_finCongr O.owners _ u).symm

end ShrinkVertexStep

namespace ShrinkVertexHistory

open ShrinkVertexStep

variable {port suffix : ℕ}

open Classical in
/-- **The keys of the stage data of a step** at a position: the input widths of the darts of its
halo, and the eight columns of the rows of the motifs with a site at the position. -/
noncomputable def stepKeys {n j : ℕ} {js : List ℕ}
    {A : Level n (2 ^ j) (shrinkBits j (laneBits port suffix js))}
    {B : Level (n * 2 ^ tagBits (2 ^ j)) (2 ^ js.headD port) (laneBits port suffix js)}
    (step : ShrinkVertexStep A B)
    (w : Fin (n * 2 ^ tagBits (2 ^ j)) × BitString (laneBits port suffix js)) :
    List (StageQuantity port suffix (j :: js) n) :=
  (arcNums {a | step.HaloDart (relativeBundleOrder step.geometry) w
      ((inputNumbering A step.geometry (readShrinkLane j _) step.inputRoute).edges a)}).map
      (fun a => .inl (0, a)) ++
    (Finset.univ.filter fun i => ∃ s, step.geometry.roleSite step.layout (step.motifAt i) s =
        step.outputNumbering.nodes.symm w).toList.flatMap fun i =>
      (List.finRange 8).map fun c => .inr (Fin.castAdd (guessRows port suffix js _) i, c)

/-- **The keys of an identity stage** at a position: the input widths of its half-wires. -/
noncomputable def identityKeys {n : ℕ} (A : Level n (2 ^ port) (port + suffix))
    (v : NumberedPosition n (port + suffix)) : List (StageQuantity port suffix [] n) :=
  (List.finRange (2 ^ port + 2 ^ port)).map fun i =>
    .inl (0, (arcNumber _ _ _ (A.halfArc v (finSumFinEquiv.symm i)) : ℕ))

end ShrinkVertexHistory

namespace NativeOwnerSchedule.SelectedShrinks

open ShrinkVertexHistory ShrinkVertexStep

variable {K : Type} [Field K] [ScalarIndex K] {S : ShrinkGrid K} [IndexedGrid S] {port suffix : ℕ}

/-- **The keys of the leaves of a selected shrinking summand**, by path: the identity keys at the
end of the history, the step keys of the owner at a lower stage, and the lifted keys of the
remaining steps at the upper stage. The owner numbers are read from the bundle of the remaining
steps in the common bank. -/
noncomputable def keysAt (orders : StageOrders) :
    {js : List ℕ} → {n : ℕ} →
    {A : Level n (2 ^ js.headD port) (laneBits port suffix js)} →
    {C : Level (beforeRefresh js n) (2 ^ port) (port + suffix)} →
    {hist : ShrinkVertexHistory port suffix js A C} → {N : A.Network K} →
    {M : C.Network K} → {words : PayloadTape (guessRows port suffix js n)} →
    (selection : SelectedShrinks S port suffix hist N M words) →
    (old : RecordFamily (NumberedPosition n (laneBits port suffix js))) →
    (ord : AddrOrder old) → (v : NumberedPosition (beforeRefresh js n) (port + suffix)) →
    List ℕ → List (StageQuantity port suffix js n)
  | [], _, A, _, _, _, _, _, .nil .., _, _, v, _ => identityKeys A v
  | _ :: _, _, _, _, _, _, _, _, .cons (step := step) _ _ _ _ _ later, old, ord, v, p =>
    match p with
    | [] => []
    | 0 :: q => (keysAt orders later (step.terminalRecords old)
        (step.addrOrder (orders.shrink step) ord) v q).map StageQuantity.lift
    | (i + 1) :: _ =>
      let ub := later.bundle orders (step.terminalRecords old)
        (step.addrOrder (orders.shrink step) ord) v (later.indexBank _ v)
      if h : i < ub.data.recipe.oldOut.length then stepKeys step (ub.owners.symm ⟨i, h⟩).val
      else []
termination_by structural selection => selection

section ConsPair

variable {n j : ℕ} {js : List ℕ}
  {A : Level n (2 ^ j) (shrinkBits j (laneBits port suffix js))}
  {B : Level (n * 2 ^ tagBits (2 ^ j)) (2 ^ js.headD port) (laneBits port suffix js)}
  {C : Level (beforeRefresh js (n * 2 ^ tagBits (2 ^ j))) (2 ^ port) (port + suffix)}
  {step : ShrinkVertexStep A B} {rest : ShrinkVertexHistory port suffix js B C}
  {N N' : A.Network K} {M M' : C.Network K}
  {words words' : PayloadTape (guessRows port suffix (j :: js) n)}
  {term : step.geometry.PackedTerm (step.inputNetwork N) step.layout (2 ^ js.headD port)
    (cyclicTag (tagNumbers (tagBits (2 ^ j))))}
  {term' : step.geometry.PackedTerm (step.inputNetwork N') step.layout (2 ^ js.headD port)
    (cyclicTag (tagNumbers (tagBits (2 ^ j))))}
  {order : term.order = relativeBundleOrder step.geometry}
  {order' : term'.order = relativeBundleOrder step.geometry}
  {layout : step.layout = cheaperLayout term.width}
  {layout' : step.layout = cheaperLayout term'.width}
  {grid : S.SelectedGridTerm (step.inputNetwork N) term}
  {grid' : S.SelectedGridTerm (step.inputNetwork N') term'}
  {stored : ∀ (i : Fin (bundleCount n j (laneBits port suffix js) * (3 * quarter (2 ^ j)))) e,
    ((grid.choice (step.motifAt i)).val e).val =
      words (Fin.castAdd (guessRows port suffix js _) i) (NativeAdmission.supplyOrder.symm e)}
  {stored' : ∀ (i : Fin (bundleCount n j (laneBits port suffix js) * (3 * quarter (2 ^ j)))) e,
    ((grid'.choice (step.motifAt i)).val e).val =
      words' (Fin.castAdd (guessRows port suffix js _) i) (NativeAdmission.supplyOrder.symm e)}
  {later : SelectedShrinks S port suffix rest (step.outputNumbering.network term.network) M
    (words ∘ Fin.natAdd (bundleCount n j (laneBits port suffix js) * (3 * quarter (2 ^ j))))}
  {later' : SelectedShrinks S port suffix rest (step.outputNumbering.network term'.network) M'
    (words' ∘ Fin.natAdd (bundleCount n j (laneBits port suffix js) * (3 * quarter (2 ^ j))))}
  (orders : StageOrders) (old : RecordFamily (NumberedPosition n (laneBits port suffix (j :: js))))
  (ord : AddrOrder old) (v : NumberedPosition (beforeRefresh (j :: js) n) (port + suffix))

theorem keysAt_cons_zero (q : List ℕ) :
    keysAt orders (.cons term order layout grid stored later) old ord v (0 :: q) =
      (keysAt orders later (step.terminalRecords old) (step.addrOrder (orders.shrink step) ord) v
        q).map StageQuantity.lift :=
  rfl

theorem keysAt_cons_succ (i : ℕ) (q : List ℕ) :
    keysAt orders (.cons term order layout grid stored later) old ord v ((i + 1) :: q) =
      if h : i < (later.bundle orders (step.terminalRecords old)
          (step.addrOrder (orders.shrink step) ord) v
          (later.indexBank _ v)).data.recipe.oldOut.length then
        stepKeys step ((later.bundle orders (step.terminalRecords old)
          (step.addrOrder (orders.shrink step) ord) v
          (later.indexBank _ v)).owners.symm ⟨i, h⟩).val
      else [] :=
  rfl

omit [ScalarIndex K] [IndexedGrid S] in
theorem stageValue_lift (p : StageQuantity port suffix js (n * 2 ^ tagBits (2 ^ j))) :
    (SelectedShrinks.cons term order layout grid stored later).stageValue
      (StageQuantity.lift p) = later.stageValue p := by
  rcases p with p | p <;> rfl

/-- The keys of a lower stage are the step keys of its owner. -/
theorem keysAt_cons_owner
    {b : (later.prepared (step.terminalRecords old)).ScalarBank v ScalarIndex.scalar}
    (hb : Bundle.Match (later.bundle orders _ (step.addrOrder (orders.shrink step) ord) v b)
      (later.bundle orders _ (step.addrOrder (orders.shrink step) ord) v
        (later.indexBank _ v)))
    (mid : {z // rest.place z = v}) (p : List ℕ) :
    keysAt orders (.cons term order layout grid stored later) old ord v
      ((((later.bundle orders _ (step.addrOrder (orders.shrink step) ord) v b).owners mid : ℕ) +
        1) :: p) = stepKeys step mid.val := by
  rw [keysAt_cons_succ]
  have hlt := ((later.bundle orders _ (step.addrOrder (orders.shrink step) ord) v
    (later.indexBank _ v)).owners mid).isLt
  rw [← hb.owners mid] at hlt
  rw [dite_eq_left hlt]
  congr 2
  exact (Equiv.symm_apply_eq _).mpr (Fin.ext (hb.owners mid))

/-- Matching remaining steps with the same keys give the same keys. -/
theorem keysAt_cons_eq
    (h : Bundle.Match (later.bundle orders _ (step.addrOrder (orders.shrink step) ord) v
        (later.indexBank _ v))
      (later'.bundle orders _ (step.addrOrder (orders.shrink step) ord) v
        (later'.indexBank _ v)))
    (hk : later.keysAt orders _ (step.addrOrder (orders.shrink step) ord) v =
      later'.keysAt orders _ (step.addrOrder (orders.shrink step) ord) v) :
    keysAt orders (.cons term order layout grid stored later) old ord v =
      keysAt orders (.cons term' order' layout' grid' stored' later') old ord v := by
  funext p
  rcases p with _ | ⟨_ | i, q⟩
  · rfl
  · rw [keysAt_cons_zero, keysAt_cons_zero, hk]
  · rw [keysAt_cons_succ, keysAt_cons_succ]
    have hlen := Bundle.Match.oldOut_length
      (b := later.bundle orders _ (step.addrOrder (orders.shrink step) ord) v
        (later.indexBank _ v))
      (later'.bundle orders _ (step.addrOrder (orders.shrink step) ord) v
        (later'.indexBank _ v))
    by_cases hi : i < (later.bundle orders _ (step.addrOrder (orders.shrink step) ord) v
      (later.indexBank _ v)).data.recipe.oldOut.length
    · rw [dite_eq_left hi, dite_eq_left (hi.trans_eq hlen)]
      have ho := h.owners_symm i hi (hi.trans_eq hlen)
      rw [ho]
    · rw [dite_eq_right hi, dite_eq_right fun h' => hi (h'.trans_eq hlen.symm)]

/-- **The leaves of a step agree** when the remaining steps agree on theirs: the upper stage by
the lifted keys, and each lower stage by the step keys of its owner. -/
theorem leafAgree_cons
    (bank : ((SelectedShrinks.cons term order layout grid stored later).prepared old).ScalarBank v
      (ScalarIndex.scalar (K := K)))
    (bank' : ((SelectedShrinks.cons term' order' layout' grid' stored' later').prepared
      old).ScalarBank v (ScalarIndex.scalar (K := K)))
    (hU : Bundle.Match (later.bundle orders _ (step.addrOrder (orders.shrink step) ord) v
        bank.upper) (later'.bundle orders _ (step.addrOrder (orders.shrink step) ord) v
        bank'.upper))
    (hUleaf : LocalData.LeafAgree (later.bundle orders _ (step.addrOrder (orders.shrink step) ord)
        v bank.upper).data (later'.bundle orders _ (step.addrOrder (orders.shrink step) ord) v
        bank'.upper).data (later.keysAt orders _ (step.addrOrder (orders.shrink step) ord) v)
        later.stageValue later'.stageValue)
    (h₀ : Bundle.Match (later.bundle orders _ (step.addrOrder (orders.shrink step) ord) v
        bank.upper) (later.bundle orders _ (step.addrOrder (orders.shrink step) ord) v
        (later.indexBank _ v))) :
    LocalData.LeafAgree
      ((SelectedShrinks.cons term order layout grid stored later).bundle orders old ord v
        bank).data
      ((SelectedShrinks.cons term' order' layout' grid' stored' later').bundle orders old ord v
        bank').data
      ((SelectedShrinks.cons term order layout grid stored later).keysAt orders old ord v)
      (SelectedShrinks.cons term order layout grid stored later).stageValue
      (SelectedShrinks.cons term' order' layout' grid' stored' later').stageValue := by
  refine Bundle.leafAgree_append _ _ hU ?_ fun mid => ?_
  · have e : (fun p => keysAt orders (.cons term order layout grid stored later) old ord v
        (0 :: p)) = fun p => (later.keysAt orders _ (step.addrOrder (orders.shrink step) ord) v
          p).map StageQuantity.lift :=
      funext fun p => keysAt_cons_zero orders old ord v p
    rw [e]
    refine (LocalData.LeafAgree.map_iff _).mpr (hUleaf.congr_val fun p q _ h => ?_)
    rw [Function.comp_apply, Function.comp_apply, stageValue_lift, stageValue_lift] at h
    exact h
  · refine LocalData.LeafAgree.mono (keys := fun _ => stepKeys step mid.val) ?_
      fun p q hq => (congrArg (q ∈ ·) (keysAt_cons_owner orders old ord v h₀ mid p)).mpr hq
    refine LocalData.LeafAgree.rekey (LocalData.LeafAgree.shrink fun hk => ?_)
    let input := inputNumbering A step.geometry (readShrinkLane j (laneBits port suffix js))
      step.inputRoute
    refine step.shrinkData_congr_of_rows S order order' (fun e he => ?_)
      (fun mo s hs p => ?_) _ _ _
    · have hmem : (arcNumber _ _ _ (input.edges.symm e) : ℕ) ∈ arcNums {a |
          step.HaloDart (relativeBundleOrder step.geometry) mid.val (input.edges a)} := by
        refine arcNumber_mem_arcNums ?_
        change step.HaloDart _ mid.val (input.edges (input.edges.symm e))
        rw [Equiv.apply_symm_apply]
        exact he
      have hq := hk (.inl (0, (arcNumber _ _ _ (input.edges.symm e) : ℕ)))
        (List.mem_append_left _ (List.mem_map_of_mem hmem))
      exact (widthNum_arcNumber N (input.edges.symm e)).symm.trans
        (hq.trans (widthNum_arcNumber N' (input.edges.symm e)))
    · refine step.choice_val_eq_of_row S grid grid' (Fin.castAdd _) words words' stored stored'
        mo (funext fun c => ?_) p
      refine hk (.inr (Fin.castAdd _ (step.motifAt.symm mo), c))
        (List.mem_append_right _ (List.mem_flatMap.mpr ⟨step.motifAt.symm mo, ?_,
          List.mem_map.mpr ⟨c, List.mem_finRange c, rfl⟩⟩))
      refine Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, s, ?_⟩)
      rw [Equiv.apply_symm_apply]
      exact hs

omit [IndexedGrid S] in
/-- Appended bundles of a step match when the bundles of the remaining steps match. -/
theorem bundle_match_cons
    (bank : ((SelectedShrinks.cons term order layout grid stored later).prepared old).ScalarBank v
      (ScalarIndex.scalar (K := K)))
    (bank' : ((SelectedShrinks.cons term' order' layout' grid' stored' later').prepared
      old).ScalarBank v (ScalarIndex.scalar (K := K)))
    (hU : Bundle.Match (later.bundle orders _ (step.addrOrder (orders.shrink step) ord) v
        bank.upper) (later'.bundle orders _ (step.addrOrder (orders.shrink step) ord) v
        bank'.upper)) :
    Bundle.Match
      ((SelectedShrinks.cons term order layout grid stored later).bundle orders old ord v bank)
      ((SelectedShrinks.cons term' order' layout' grid' stored' later').bundle orders old ord v
        bank') := by
  refine Bundle.Match.append _ _ hU fun mid => Bundle.Match.rekey _ _ _ ?_
  exact step.leafBundle_match S grid grid' _ _ _ _

end ConsPair

variable {js : List ℕ} {n : ℕ} {A : Level n (2 ^ js.headD port) (laneBits port suffix js)}
  {C : Level (beforeRefresh js n) (2 ^ port) (port + suffix)}
  {hist : ShrinkVertexHistory port suffix js A C} {N N' : A.Network K} {M M' : C.Network K}
  {words words' : PayloadTape (guessRows port suffix js n)}

/-- **Two selected shrinking summands of one history** have matching bundles at every position,
in any banks into the common scalar list, the same keys, and the same leaves wherever their
values agree on the keys of the leaf. -/
theorem bundle_pair (orders : StageOrders) (sel : SelectedShrinks S port suffix hist N M words)
    (sel' : SelectedShrinks S port suffix hist N' M' words')
    (old : RecordFamily (NumberedPosition n (laneBits port suffix js))) (ord : AddrOrder old)
    (v : NumberedPosition (beforeRefresh js n) (port + suffix))
    (bank : (sel.prepared old).ScalarBank v (ScalarIndex.scalar (K := K)))
    (bank' : (sel'.prepared old).ScalarBank v (ScalarIndex.scalar (K := K))) :
    Bundle.Match (sel.bundle orders old ord v bank) (sel'.bundle orders old ord v bank') ∧
      sel.keysAt orders old ord v = sel'.keysAt orders old ord v ∧
      LocalData.LeafAgree (sel.bundle orders old ord v bank).data
        (sel'.bundle orders old ord v bank').data (sel.keysAt orders old ord v)
        sel.stageValue sel'.stageValue := by
  induction sel with
  | @nil n A N words =>
    cases sel' with
    | nil N' words'' =>
    refine ⟨Bundle.Match.identity _ _ _ _ _ _ _, rfl, ?_⟩
    refine LocalData.LeafAgree.identity fun hk => Finset.sum_congr rfl fun i _ => ?_
    have hq := hk (.inl (0, (arcNumber _ _ _ (A.halfArc v (finSumFinEquiv.symm i)) : ℕ)))
      (List.mem_map_of_mem (List.mem_finRange i))
    exact (widthNum_arcNumber N _).symm.trans (hq.trans (widthNum_arcNumber N' _))
  | @cons n j js A B C step rest N M words term order layout grid stored later ih =>
    cases sel' with
    | cons term' order' layout' grid' stored' later' =>
    let earlier := step.addrOrder (orders.shrink step) ord
    have hU := ih later' (step.terminalRecords old) earlier v bank.upper bank'.upper
    have h₀ := ih later (step.terminalRecords old) earlier v bank.upper
      (later.indexBank _ v)
    have h₀' := ih later' (step.terminalRecords old) earlier v
      (later.indexBank _ v) (later'.indexBank _ v)
    exact ⟨bundle_match_cons orders old ord v bank bank' hU.1,
      keysAt_cons_eq orders old ord v h₀'.1 hU.2.1,
      leafAgree_cons orders old ord v bank bank' hU.1 hU.2.2 h₀.1⟩

end NativeOwnerSchedule.SelectedShrinks

namespace RefreshNumbering

variable {K D : Type} [Field K] {n p r d₀ pad : ℕ} (L : Level n (2 ^ p) (p + r))
  (ports : RotationMap (Fin (2 ^ p)) D) (hn : 2 ≤ 2 ^ p)
  (nl : ∀ v i, ports.neighbor v i ≠ v) (slots : Slot D pad ≃ Fin d₀)
  (v : Fin (n * 2 ^ p) × BitString r)

/-- Two bundles of one refresh at a restored position, in the same orders, match. -/
theorem leafBundle_match {N N' : L.Network K} (term : (plan L N).PortTerm (G := ports) (K := K))
    (term' : (plan L N').PortTerm (G := ports) (K := K)) (O : RefreshOrders ports pad v)
    {k : ℕ} {scalar : Fin k → K}
    (bank : (preparedTerm (hn := hn) (nl := nl) (slots := slots) term).ScalarBank v scalar)
    (bank' : (preparedTerm (hn := hn) (nl := nl) (slots := slots) term').ScalarBank v scalar) :
    Bundle.Match (leafBundle L N ports hn nl slots v term O bank)
      (leafBundle L N' ports hn nl slots v term' O bank') := by
  refine ⟨LocalData.skel_refresh _ _, fun a => ?_, fun u => ?_⟩
  · dsimp only [leafBundle]
    exact (val_trans_finCongr O.order _ a).trans (val_trans_finCongr O.order _ a).symm
  · dsimp only [leafBundle]
    exact (val_trans_finCongr (ownerOrder L ports hn nl slots v) _ u).trans
      (val_trans_finCongr (ownerOrder L ports hn nl slots v) _ u).symm

end RefreshNumbering

namespace BlockTables

open NativeOwnerSchedule RefreshNumbering ShrinkVertexStep PlacementTable.NativeBlock

variable {K D : Type} [Field K] [ScalarIndex K] [Fintype D] [DecidableEq D] {B : BlockTables K D}
  [IndexedGrid B.grid]
  (valid : B.Valid) (e : D ≃ Fin (Fintype.card D)) {r k n : ℕ}
  {L : Level n B.degree (B.inputLanes r (k + 1))}
  {A : Level (B.nextBases n) B.degree (B.inputLanes r k)}

/-- **The keys of the refresh stage data** of a block at a restored position: the pre-refresh
widths of the arcs of the region of its port, and the refresh words of that region. -/
noncomputable def refreshKeys
    (block : BlockVertexHistory B.graph valid.portOrder valid.loopless B.slots B.degrees L A)
    (v : NumberedPosition (B.nextBases n) (B.inputLanes r k)) :
    List (B.HaloQuantity r (k + 1) n) :=
  (arcNums (block.regionArcs (refreshPort block v).1)).map (.width 0 B.degrees.length) ++
    (refreshWords e (B.inputLanes r k) n (refreshPort block v).1).map fun w => .word (Sum.inl w)

/-- **The keys of the leaves of a checked block**, by path: the refresh keys at the upper
stage, and the keys of the shrinking summand at the unique pre-refresh position below. -/
noncomputable def blockKeys (orders : StageOrders)
    {block : BlockVertexHistory B.graph valid.portOrder valid.loopless B.slots B.degrees L A}
    {input : L.Network K} {middle : block.middle.Network K}
    {tape : PayloadTape (guessRows B.port (B.inputLanes r k) B.degrees n)}
    (shrinking : SelectedShrinks B.grid B.port (B.inputLanes r k) block.shrinking input middle
      tape)
    (old : RecordFamily (NumberedPosition n (B.inputLanes r (k + 1)))) (ord : AddrOrder old)
    (v : NumberedPosition (B.nextBases n) (B.inputLanes r k)) :
    List ℕ → List (B.HaloQuantity r (k + 1) n)
  | [] => []
  | 0 :: _ => refreshKeys valid e block v
  | (_ + 1) :: q => (shrinking.keysAt orders old ord
      ((vertices block.middle B.graph valid.portOrder valid.loopless B.slots).symm v) q).map
      (shrinkQuantity valid)

theorem blockKeys_congr (orders : StageOrders)
    {block : BlockVertexHistory B.graph valid.portOrder valid.loopless B.slots B.degrees L A}
    {input input' : L.Network K} {middle middle' : block.middle.Network K}
    {tape tape' : PayloadTape (guessRows B.port (B.inputLanes r k) B.degrees n)}
    (shrinking : SelectedShrinks B.grid B.port (B.inputLanes r k) block.shrinking input middle
      tape)
    (shrinking' : SelectedShrinks B.grid B.port (B.inputLanes r k) block.shrinking input' middle'
      tape')
    (old : RecordFamily (NumberedPosition n (B.inputLanes r (k + 1)))) (ord : AddrOrder old)
    (v : NumberedPosition (B.nextBases n) (B.inputLanes r k))
    (h : shrinking.keysAt orders old ord
        ((vertices block.middle B.graph valid.portOrder valid.loopless B.slots).symm v) =
      shrinking'.keysAt orders old ord
        ((vertices block.middle B.graph valid.portOrder valid.loopless B.slots).symm v)) :
    blockKeys valid e orders shrinking old ord v =
      blockKeys valid e orders shrinking' old ord v := by
  funext p
  rcases p with _ | ⟨_ | i, q⟩
  · rfl
  · rfl
  · simp only [blockKeys, h]

section Pair

variable {block : BlockVertexHistory B.graph valid.portOrder valid.loopless B.slots B.degrees L A}
  {input input' : L.Network K} {mid mid' : A.Network K}
  (choice : B.BlockSelection valid block input mid)
  (choice' : B.BlockSelection valid block input' mid')
  {val val' : B.HaloQuantity r (k + 1) n → ℕ}
  (hwid : ∀ a, val (.width 0 B.degrees.length a) = widthNum choice.middle a)
  (hwid' : ∀ a, val' (.width 0 B.degrees.length a) = widthNum choice'.middle a)
  (hword : ∀ y p d, val (.word (Sum.inl (refreshWord e (B.inputLanes r k) n y p d))) =
    (choice.words B).2 y (p, d))
  (hword' : ∀ y p d, val' (.word (Sum.inl (refreshWord e (B.inputLanes r k) n y p d))) =
    (choice'.words B).2 y (p, d))
include hwid hwid' hword hword'

omit [ScalarIndex K] [IndexedGrid B.grid] hword hword' in
theorem regionWidthsAgree_of_keys (v : NumberedPosition (B.nextBases n) (B.inputLanes r k))
    (hk : ∀ q ∈ refreshKeys valid e block v, val q = val' q) :
    PortRefresh.BundlePlan.RegionWidthsAgree (plan block.middle choice.middle)
      (plan block.middle choice'.middle) (refreshPort block v).1 := by
  refine block.regionWidthsAgree_of_regionArcs fun a ha => ?_
  have hq := hk (.width 0 B.degrees.length (arcNumber _ _ _ a))
    (List.mem_append_left _ (List.mem_map_of_mem (arcNumber_mem_arcNums ha)))
  rw [hwid, hwid', widthNum_arcNumber, widthNum_arcNumber] at hq
  exact hq

omit [ScalarIndex K] [IndexedGrid B.grid] hwid hwid' in
theorem refreshWords_eq_of_keys (v : NumberedPosition (B.nextBases n) (B.inputLanes r k))
    (hk : ∀ q ∈ refreshKeys valid e block v, val q = val' q) :
    (choice.words B).2 (refreshPort block v).1 = (choice'.words B).2 (refreshPort block v).1 := by
  funext ⟨p, d⟩
  have hq := hk (.word (Sum.inl (refreshWord e _ n (refreshPort block v).1 p d)))
    (List.mem_append_right _ (List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨(p, d),
      Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩, rfl⟩))
  rwa [hword, hword'] at hq

omit [IndexedGrid B.grid] in
/-- **The refresh stage data of a block is fixed by its keys.** -/
theorem refreshData_eq_of_keys (fc : choice.FollowsFixedGrid B) (fc' : choice'.FollowsFixedGrid B)
    (v : NumberedPosition (B.nextBases n) (B.inputLanes r k))
    (hk : ∀ q ∈ refreshKeys valid e block v, val q = val' q)
    (O : RefreshOrders B.graph (B.degree - (1 + Fintype.card D)) v)
    (bank : (preparedTerm (hn := valid.portOrder) (nl := valid.loopless) (slots := B.slots)
      choice.term).ScalarBank v (ScalarIndex.scalar (K := K)))
    (bank' : (preparedTerm (hn := valid.portOrder) (nl := valid.loopless) (slots := B.slots)
      choice'.term).ScalarBank v (ScalarIndex.scalar (K := K))) :
    refreshData block.middle choice.middle B.graph valid.portOrder valid.loopless B.slots v
        choice.term O bank =
      refreshData block.middle choice'.middle B.graph valid.portOrder valid.loopless B.slots v
        choice'.term O bank' :=
  (choice.refreshDataAgree choice' fc fc' v
    (regionWidthsAgree_of_keys valid e choice choice' hwid hwid' v hk)
    (refreshWords_eq_of_keys valid e choice choice' hword hword' v hk)).refreshData_eq O
      (fun x => ScalarIndex.number x) ScalarIndex.label_scalar bank bank'

omit [ScalarIndex K] [IndexedGrid B.grid] in
/-- **The output widths of a block at a restored position are fixed by its refresh keys.** -/
theorem levelRecWidth_eq_of_keys (fc : choice.FollowsFixedGrid B)
    (fc' : choice'.FollowsFixedGrid B) (v : NumberedPosition (B.nextBases n) (B.inputLanes r k))
    (hk : ∀ q ∈ refreshKeys valid e block v, val q = val' q) (i : Fin (B.degree + B.degree)) :
    levelRecWidth A v mid.width i = levelRecWidth A v mid'.width i := by
  have h := choice.refreshDataAgree choice' fc fc' v
    (regionWidthsAgree_of_keys valid e choice choice' hwid hwid' v hk)
    (refreshWords_eq_of_keys valid e choice choice' hword hword' v hk)
  cases block with
  | mk middle shrink restored =>
  cases restored
  exact Level.width_eq_of_heq rfl choice.output choice'.output
    (h.restoredWidth_halfArc_eq (finSumFinEquiv.symm i))

/-- **Two checked selections of one block** have matching bundles at every restored position, in
any banks into the common scalar list, and the same leaves wherever the values agree on the
block keys, when the values read the shrinking quantities, the pre-refresh widths and the
refresh words of the two selections. -/
theorem BlockSelection.bundle_pair (orders : StageOrders) (fc : choice.FollowsFixedGrid B)
    (fc' : choice'.FollowsFixedGrid B)
    (shrinking : SelectedShrinks B.grid B.port (B.inputLanes r k) block.shrinking input
      choice.middle choice.tape)
    (shrinking' : SelectedShrinks B.grid B.port (B.inputLanes r k) block.shrinking input'
      choice'.middle choice'.tape)
    (hsh : ∀ q, val (shrinkQuantity valid q) = shrinking.stageValue q)
    (hsh' : ∀ q, val' (shrinkQuantity valid q) = shrinking'.stageValue q)
    (old : RecordFamily (NumberedPosition n (B.inputLanes r (k + 1)))) (ord : AddrOrder old)
    (v : NumberedPosition (B.nextBases n) (B.inputLanes r k))
    (bank : (choice.prepared shrinking old).ScalarBank v (ScalarIndex.scalar (K := K)))
    (bank' : (choice'.prepared shrinking' old).ScalarBank v (ScalarIndex.scalar (K := K))) :
    Bundle.Match (choice.bundle orders shrinking old ord v bank)
        (choice'.bundle orders shrinking' old ord v bank') ∧
      LocalData.LeafAgree (choice.bundle orders shrinking old ord v bank).data
        (choice'.bundle orders shrinking' old ord v bank').data
        (blockKeys valid e orders shrinking old ord v) val val' := by
  have hsp := fun w b b' => SelectedShrinks.bundle_pair orders shrinking shrinking' old ord w b b'
  have hre := refreshData_eq_of_keys valid e choice choice' hwid hwid' hword hword' fc fc'
    v
  cases block with
  | mk middle shrink restored =>
  cases restored
  unfold BlockSelection.bundle
  refine ⟨Bundle.Match.ofHEq_left _ _ _ _ fun b₀ =>
      Bundle.Match.ofHEq_right _ _ _ _ fun b₀' => ?_,
    Bundle.leafAgree_ofHEq_left _ _ _ _ fun b₀ => Bundle.leafAgree_ofHEq_right _ _ _ _
      fun b₀' => ?_⟩
  · exact Bundle.Match.append _ _ (Bundle.Match.rekey _ _ _
      (leafBundle_match _ _ _ _ _ _ _ _ _ _ _)) fun m => (hsp m.val _ _).1
  · refine Bundle.leafAgree_append _ _ (Bundle.Match.rekey _ _ _
      (leafBundle_match _ _ _ _ _ _ _ _ _ _ _)) ?_ fun m => ?_
    · exact LocalData.LeafAgree.rekey (LocalData.LeafAgree.refresh fun hk => hre hk _ _ _)
    · have hm : m.val = (vertices middle B.graph valid.portOrder valid.loopless B.slots).symm v :=
        (Equiv.eq_symm_apply _).mpr m.property
      refine LocalData.LeafAgree.mono
        (keys := fun p => (shrinking.keysAt orders old ord m.val p).map (shrinkQuantity valid))
        ?_ fun p q hq => ?_
      · refine (LocalData.LeafAgree.map_iff _).mpr
          ((hsp m.val _ _).2.2.congr_val fun _ q _ h => ?_)
        rw [Function.comp_apply, Function.comp_apply, hsh, hsh'] at h
        exact h
      · rw [hm] at hq
        exact hq

end Pair

end BlockTables

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane
