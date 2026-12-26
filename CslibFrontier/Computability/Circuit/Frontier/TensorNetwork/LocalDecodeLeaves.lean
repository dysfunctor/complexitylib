/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryHistoryHalo
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LocalRecipeIteration
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LocalRecipeShrinkCongr
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.PreparedScalarBank

/-!
# The leaves of a selected shrinking summand and their keys

The bundle `NativeOwnerSchedule.SelectedShrinks.bundle` of a selected shrinking history at a
position is a tree of local data whose leaves are the stage data of the steps of the history.
This file shows that two selections of one history have bundles of the same shape, and that
each leaf is fixed by a short list of numbers of the selection, its *keys*. For the leaf of a
step at a position these are the input widths of the darts read there
(`ShrinkVertexStep.NeedDart`) and the descriptor rows of the motifs with a site there
(`ShrinkVertexStep.NeedMotif`), which fix its stage data (`ShrinkVertexStep.shrinkStageData_congr`).

A key is a *stage quantity* (`ShrinkVertexHistory.StageQuantity`): the width of a numbered arc
after some steps, or a column of a descriptor row of the guess tape. The keys of a leaf are
listed by its path in the bundle (`NativeOwnerSchedule.SelectedShrinks.keysAt`); the owner
numbers of the bundle, which fix the paths, are read in any scalar bank.

## Main definitions

* `widthNum`, `arcNums`: the width of the arc with a given number, and the numbers of a set of
  arcs.
* `ShrinkVertexHistory.StageQuantity`, `NativeOwnerSchedule.SelectedShrinks.stageValue`: the
  quantities of a shrinking summand and their values in a selection.
* `canonicalOrders`: stage orders from the classical numberings of finite types.
* `ShrinkVertexHistory.stepKeys`: the keys of the stage data of a step at a position.
* `NativeOwnerSchedule.SelectedShrinks.keysAt`: the keys of the leaf at every path of the bundle
  of a selected shrinking summand.

## Main results

* `NativeOwnerSchedule.SelectedShrinks.bundle_match`: two selections of one history have
  matching bundles at every position.
* `NativeOwnerSchedule.SelectedShrinks.keysAt_eq`: two selections of one history have the same
  keys at every position where both have a bank.
* `NativeOwnerSchedule.SelectedShrinks.bundle_leafAgree`: two selections of one history have the
  same leaves wherever their values agree on the keys of the leaf, in banks into an injective
  scalar list.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane

open Recipe Geometry SixPartyLayout ShrinkVertexStep

/-! ### Numbered arcs -/

/-- The arc with a given number, if the number is in range. -/
def decodeArc (n d r a : ℕ) : Option (Arc n d r) :=
  if h : a < n * d * 2 ^ r then some ((arcNumber n d r).symm ⟨a, h⟩) else none

/-- Decoding the number of an arc gives the arc. -/
@[simp] theorem decodeArc_arcNumber {n d r : ℕ} (a : Arc n d r) :
    decodeArc n d r (arcNumber n d r a) = some a := by
  simp [decodeArc]

/-- The width of the arc with a given number, `0` out of range. -/
def widthNum {K : Type} {n d r : ℕ} {A : Level n d r} (N : A.Network K) (a : ℕ) : ℕ :=
  ((decodeArc n d r a).map N.width).getD 0

/-- The width at the number of an arc is the width of the arc. -/
@[simp] theorem widthNum_arcNumber {K : Type} {n d r : ℕ} {A : Level n d r} (N : A.Network K)
    (a : Arc n d r) : widthNum N (arcNumber n d r a) = N.width a := by
  simp [widthNum]

open Classical in
/-- The numbers of the arcs of a set. -/
noncomputable def arcNums {n d r : ℕ} (S : Set (Arc n d r)) : List ℕ :=
  (Finset.univ.filter (· ∈ S)).toList.map fun a => (arcNumber n d r a : ℕ)

/-- The numbers of a set of arcs are the numbers of its arcs. -/
theorem mem_arcNums {n d r : ℕ} {S : Set (Arc n d r)} {i : ℕ} :
    i ∈ arcNums S ↔ ∃ a ∈ S, (arcNumber n d r a : ℕ) = i := by
  simp [arcNums]

/-! ### Quantities of a shrinking history -/

namespace ShrinkVertexHistory

variable {port suffix : ℕ}

/-- **A quantity of a shrinking summand**: the width of a numbered arc after some steps, or a
column of a descriptor row. -/
abbrev StageQuantity (port suffix : ℕ) (js : List ℕ) (n : ℕ) : Type :=
  (ℕ × ℕ) ⊕ (Fin (guessRows port suffix js n) × Fin 8)

/-- A quantity of the remaining levels, as a quantity with one more level. -/
def StageQuantity.lift {j : ℕ} {js : List ℕ} {n : ℕ} :
    StageQuantity port suffix js (n * 2 ^ tagBits (2 ^ j)) →
      StageQuantity port suffix (j :: js) n
  | .inl p => .inl (p.1 + 1, p.2)
  | .inr p => .inr (Fin.natAdd (bundleCount n j (laneBits port suffix js) *
      (3 * quarter (2 ^ j))) p.1, p.2)

section Inputs

variable {n j : ℕ} {js : List ℕ}
  (arcs : Set (Arc n (2 ^ j) (shrinkBits j (laneBits port suffix js))))
  (includeRow : Fin (bundleCount n j (laneBits port suffix js) * (3 * quarter (2 ^ j))) → Prop)
  [DecidablePred includeRow]

/-- The inputs of one shrinking step: the widths of a set of input arcs, followed by the eight
columns of each selected descriptor row in the prefix of the tape. -/
noncomputable def stepInputs : List (StageQuantity port suffix (j :: js) n) :=
  (arcNums arcs).map (fun a => .inl (0, a)) ++
    (Finset.univ.filter includeRow).toList.flatMap fun i =>
      (List.finRange 8).map fun c => .inr (Fin.castAdd (guessRows port suffix js _) i, c)

variable {arcs includeRow}

/-- A property holds on all inputs of a step when it holds on the width of each arc of the set
and on every column of each selected row. -/
theorem forall_stepInputs {P : StageQuantity port suffix (j :: js) n → Prop} :
    (∀ q ∈ stepInputs arcs includeRow, P q) ↔
      (∀ a ∈ arcs, P (.inl (0, arcNumber _ _ _ a))) ∧
      ∀ i, includeRow i → ∀ c, P (.inr (Fin.castAdd (guessRows port suffix js _) i, c)) := by
  simp only [stepInputs, arcNums, List.forall_mem_append, List.forall_mem_map,
    List.forall_mem_flatMap, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and,
    List.mem_finRange, forall_const]

end Inputs

end ShrinkVertexHistory

namespace NativeOwnerSchedule.SelectedShrinks

open ShrinkVertexHistory

variable {K : Type} [CommSemiring K] {S : ShrinkGrid K} {port suffix : ℕ}

/-- **The width of a numbered arc after `s` steps** of a selected shrinking summand, `0` past
the last level. -/
noncomputable def widthAt : {js : List ℕ} → {n : ℕ} →
    {A : Level n (2 ^ js.headD port) (laneBits port suffix js)} →
    {C : Level (beforeRefresh js n) (2 ^ port) (port + suffix)} →
    {hist : ShrinkVertexHistory port suffix js A C} → {N : A.Network K} →
    {M : C.Network K} → {words : PayloadTape (guessRows port suffix js n)} →
    SelectedShrinks S port suffix hist N M words → ℕ → ℕ → ℕ
  | [], _, _, _, _, _, _, _, .nil N _, s, a => if s = 0 then widthNum N a else 0
  | _ :: _, _, _, _, _, N, _, _, .cons .., 0, a => widthNum N a
  | _ :: _, _, _, _, _, _, _, _, .cons _ _ _ _ _ later, s + 1, a => widthAt later s a

variable {js : List ℕ} {n : ℕ} {A : Level n (2 ^ js.headD port) (laneBits port suffix js)}
  {C : Level (beforeRefresh js n) (2 ^ port) (port + suffix)}
  {hist : ShrinkVertexHistory port suffix js A C} {N : A.Network K} {M : C.Network K}
  {words : PayloadTape (guessRows port suffix js n)}

/-- The value of a quantity of a selected shrinking summand. -/
noncomputable def stageValue (sel : SelectedShrinks S port suffix hist N M words) :
    StageQuantity port suffix js n → ℕ
  | .inl p => sel.widthAt p.1 p.2
  | .inr p => words p.1 p.2

end NativeOwnerSchedule.SelectedShrinks

/-! ### Canonical orders -/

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

/-! ### Keys -/

namespace ShrinkVertexHistory

variable {port suffix : ℕ}

open Classical in
/-- **The keys of the stage data of a step** at a position: the input widths of the darts read
there, and the eight columns of the rows of the motifs with a site there. -/
noncomputable def stepKeys {n j : ℕ} {js : List ℕ}
    {A : Level n (2 ^ j) (shrinkBits j (laneBits port suffix js))}
    {B : Level (n * 2 ^ tagBits (2 ^ j)) (2 ^ js.headD port) (laneBits port suffix js)}
    (step : ShrinkVertexStep A B)
    (w : Fin (n * 2 ^ tagBits (2 ^ j)) × BitString (laneBits port suffix js)) :
    List (StageQuantity port suffix (j :: js) n) :=
  stepInputs {a | step.NeedDart ∅ {w} (step.inputNumbering.edges a)}
    (fun i => step.NeedMotif ∅ {w} (step.motifAt i))

/-- **The keys of an identity stage** at a position: the input widths of its half-wires. -/
noncomputable def identityKeys {n : ℕ} (A : Level n (2 ^ port) (port + suffix))
    (v : NumberedPosition n (port + suffix)) : List (StageQuantity port suffix [] n) :=
  (List.finRange (2 ^ port + 2 ^ port)).map fun i =>
    .inl (0, (arcNumber _ _ _ (A.halfArc v (finSumFinEquiv.symm i)) : ℕ))

end ShrinkVertexHistory

namespace NativeOwnerSchedule.SelectedShrinks

open ShrinkVertexHistory PreparedContraction

variable {K : Type} [CommSemiring K] {S : ShrinkGrid K} {port suffix : ℕ} {k : ℕ}
  {scalar : Fin k → K}

/-- **Two selections of one history have matching bundles** at every position, in any banks. -/
theorem bundle_match (orders : StageOrders) {js : List ℕ} {n : ℕ}
    {A : Level n (2 ^ js.headD port) (laneBits port suffix js)}
    {C : Level (beforeRefresh js n) (2 ^ port) (port + suffix)}
    {hist : ShrinkVertexHistory port suffix js A C} {N N' : A.Network K} {M M' : C.Network K}
    {words words' : PayloadTape (guessRows port suffix js n)}
    (sel : SelectedShrinks S port suffix hist N M words)
    (sel' : SelectedShrinks S port suffix hist N' M' words')
    (old : RecordFamily (NumberedPosition n (laneBits port suffix js))) (ord : AddrOrder old)
    (v : NumberedPosition (beforeRefresh js n) (port + suffix))
    (bank : (sel.prepared old).ScalarBank v scalar)
    (bank' : (sel'.prepared old).ScalarBank v scalar) :
    Bundle.Match (sel.bundle orders old ord v bank) (sel'.bundle orders old ord v bank') := by
  induction sel with
  | nil => cases sel' with | nil => exact Bundle.Match.identity _ _ _ _ _ _ _
  | @cons n j js A B C step rest N M words term order layout grid stored later ih =>
    cases sel' with | cons term' order' layout' grid' stored' later' =>
    exact Bundle.Match.append _ _ (ih later' _ _ v bank.upper bank'.upper) fun _ =>
      Bundle.Match.rekey _ _ _ (step.leafBundle_match _ grid grid' _ _ _)

/-- **The keys of the leaves of a selected shrinking summand**, by path: the identity keys at the
end of the history, the step keys of the owner at a lower stage, and the lifted keys of the
remaining steps at the upper stage. The owner numbers are read from the bundle of the remaining
steps in a bank into `scalar`; they do not depend on the bank (`keysAt_cons_succ`). A lower
stage has no keys when there is no such bank. -/
noncomputable def keysAt (orders : StageOrders) (scalar : Fin k → K) :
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
    | 0 :: q => (keysAt orders scalar later (step.terminalRecords old)
        (step.addrOrder (orders.shrink step) ord) v q).map StageQuantity.lift
    | (i + 1) :: _ =>
      ScalarBank.withBank (fun b : (later.prepared (step.terminalRecords old)).ScalarBank v
          scalar =>
        let ub := later.bundle orders (step.terminalRecords old)
          (step.addrOrder (orders.shrink step) ord) v b
        if h : i < ub.data.recipe.oldOut.length then stepKeys step (ub.owners.symm ⟨i, h⟩).val
        else []) []
termination_by structural selection => selection

/-- Matching bundles read the same keys at an owner number. -/
private theorem dite_owners_eq {V E W F : Type} [Finite V] {src dst : E → V}
    {src' dst' : F → W} {N N' : WidthNetwork src dst K} {M M' : WidthNetwork src' dst' K}
    {place : V → W} {Addr : W → Type} {eval : PreparedContraction N M place Addr}
    {eval' : PreparedContraction N' M' place Addr} {v : W}
    {bank : eval.ScalarBank v scalar} {bank' : eval'.ScalarBank v scalar}
    {recOf : ((e : F) → BitString (M.width e)) → List Bool}
    {recOf' : ((e : F) → BitString (M'.width e)) → List Bool}
    {lowerRec : {u : V // place u = v} → ((e : E) → BitString (N.width e)) → List Bool}
    {lowerRec' : {u : V // place u = v} → ((e : E) → BitString (N'.width e)) → List Bool}
    {ub : Bundle eval v bank recOf lowerRec} {ub' : Bundle eval' v bank' recOf' lowerRec'}
    (h : Bundle.Match ub ub') {Q : Type} (f : {u : V // place u = v} → List Q) (i : ℕ) :
    (if hi : i < ub.data.recipe.oldOut.length then f (ub.owners.symm ⟨i, hi⟩) else []) =
      if hi : i < ub'.data.recipe.oldOut.length then f (ub'.owners.symm ⟨i, hi⟩) else [] := by
  have hlen := Bundle.oldOut_length_eq ub ub'
  by_cases hi : i < ub.data.recipe.oldOut.length
  · rw [dite_eq_left hi, dite_eq_left (hi.trans_eq hlen), h.owners_symm i hi (hi.trans_eq hlen)]
  · rw [dite_eq_right hi, dite_eq_right fun h' => hi (h'.trans_eq hlen.symm)]

/-- A left inverse of an injective scalar list, `0` off the list. -/
private noncomputable def scalarLabel (scalar : Fin k → K) (x : K) : ℕ :=
  ((Function.partialInv scalar x).map Fin.val).getD 0

section ConsPair

variable {n j : ℕ} {js : List ℕ}
  {A : Level n (2 ^ j) (shrinkBits j (laneBits port suffix js))}
  {B : Level (n * 2 ^ tagBits (2 ^ j)) (2 ^ js.headD port) (laneBits port suffix js)}
  {C : Level (beforeRefresh js (n * 2 ^ tagBits (2 ^ j))) (2 ^ port) (port + suffix)}
  {step : ShrinkVertexStep A B} {rest : ShrinkVertexHistory port suffix js B C}
  {N N' : A.Network K} {M M' : C.Network K}
  {words words' : PayloadTape (guessRows port suffix (j :: js) n)}
  {term : step.geometry.PackedTerm (step.inputNetwork N) step.layout (2 ^ js.headD port)
    (cyclicTag (BitString.zmodEquivFin (tagBits (2 ^ j))))}
  {term' : step.geometry.PackedTerm (step.inputNetwork N') step.layout (2 ^ js.headD port)
    (cyclicTag (BitString.zmodEquivFin (tagBits (2 ^ j))))}
  {order : term.order = relativeBundleOrder step.geometry}
  {order' : term'.order = relativeBundleOrder step.geometry}
  {layout : step.layout = cheaperLayout term.width}
  {layout' : step.layout = cheaperLayout term'.width}
  {grid : S.SelectedGridTerm (step.inputNetwork N) term}
  {grid' : S.SelectedGridTerm (step.inputNetwork N') term'}
  {stored : ∀ (i : Fin (bundleCount n j (laneBits port suffix js) * (3 * quarter (2 ^ j)))) e,
    ((grid.choice (step.motifAt i)).val e).val =
      words (Fin.castAdd (guessRows port suffix js _) i) (supplyOrder.symm e)}
  {stored' : ∀ (i : Fin (bundleCount n j (laneBits port suffix js) * (3 * quarter (2 ^ j)))) e,
    ((grid'.choice (step.motifAt i)).val e).val =
      words' (Fin.castAdd (guessRows port suffix js _) i) (supplyOrder.symm e)}
  {later : SelectedShrinks S port suffix rest (step.outputNumbering.network term.network) M
    (words ∘ Fin.natAdd (bundleCount n j (laneBits port suffix js) * (3 * quarter (2 ^ j))))}
  {later' : SelectedShrinks S port suffix rest (step.outputNumbering.network term'.network) M'
    (words' ∘ Fin.natAdd (bundleCount n j (laneBits port suffix js) * (3 * quarter (2 ^ j))))}
  (orders : StageOrders) (old : RecordFamily (NumberedPosition n (laneBits port suffix (j :: js))))
  (ord : AddrOrder old) (v : NumberedPosition (beforeRefresh (j :: js) n) (port + suffix))

local notation "earlierOrd" => step.addrOrder (orders.shrink step) ord
local notation "selCons" => SelectedShrinks.cons term order layout grid stored later
local notation "selCons'" => SelectedShrinks.cons term' order' layout' grid' stored' later'
local notation "laterBun " b:max => later.bundle orders (step.terminalRecords old) earlierOrd v b
local notation "laterBun' " b:max => later'.bundle orders (step.terminalRecords old) earlierOrd v b

/-- The keys of a lower stage of a step are the step keys of the owner with that number, in the
bundle of the remaining steps in any bank. -/
theorem keysAt_cons_succ (b : (later.prepared (step.terminalRecords old)).ScalarBank v scalar)
    (i : ℕ) (q : List ℕ) :
    keysAt orders scalar selCons old ord v ((i + 1) :: q) =
      if h : i < (laterBun b).data.recipe.oldOut.length then
        stepKeys step ((laterBun b).owners.symm ⟨i, h⟩).val
      else [] := by
  change ScalarBank.withBank (fun b => if h : i < (laterBun b).data.recipe.oldOut.length then
    stepKeys step ((laterBun b).owners.symm ⟨i, h⟩).val else []) [] = _
  unfold ScalarBank.withBank
  rw [dite_eq_left ⟨b⟩]
  exact dite_owners_eq (bundle_match orders later later _ _ v _ b) (fun u => stepKeys step u.val) i

/-- The keys of a lower stage of a step are the step keys of its owner. -/
theorem keysAt_cons_owner (b : (later.prepared (step.terminalRecords old)).ScalarBank v scalar)
    (mid : {z // rest.place z = v}) (p : List ℕ) :
    keysAt orders scalar selCons old ord v ((((laterBun b).owners mid : ℕ) + 1) :: p) =
      stepKeys step mid.val := by
  rw [keysAt_cons_succ orders old ord v b, dite_eq_left ((laterBun b).owners mid).isLt]
  simp only [Fin.eta, Equiv.symm_apply_apply]

/-- Two selections with the same keys of the remaining steps have the same keys. -/
private theorem keysAt_cons_eq (bank : ((selCons).prepared old).ScalarBank v scalar)
    (bank' : ((selCons').prepared old).ScalarBank v scalar)
    (hk : later.keysAt orders scalar _ earlierOrd v = later'.keysAt orders scalar _ earlierOrd v) :
    keysAt orders scalar selCons old ord v = keysAt orders scalar selCons' old ord v := by
  funext p
  rcases p with _ | ⟨_ | i, q⟩
  · rfl
  · exact congrArg (List.map StageQuantity.lift) (congrFun hk q)
  · rw [keysAt_cons_succ orders old ord v bank.upper,
      keysAt_cons_succ orders old ord v bank'.upper]
    exact dite_owners_eq (bundle_match orders later later' _ _ v _ _)
      (fun u => stepKeys step u.val) i

private theorem stageValue_lift
    (p : StageQuantity port suffix js (n * 2 ^ tagBits (2 ^ j))) :
    (selCons).stageValue (StageQuantity.lift p) = later.stageValue p := by
  rcases p with p | p <;> rfl

/-- In a bank into an injective scalar list, a parameter is numbered by the label of its
scalar. -/
private theorem shrinkStageData_eq_label (hinj : Function.Injective scalar) {N : A.Network K}
    {term : step.geometry.PackedTerm (step.inputNetwork N) step.layout (2 ^ js.headD port)
      (cyclicTag (BitString.zmodEquivFin (tagBits (2 ^ j))))}
    (grid : S.SelectedGridTerm (step.inputNetwork N) term)
    (w : NumberedPosition (n * 2 ^ tagBits (2 ^ j)) (laneBits port suffix js))
    (O : step.ShrinkOrders w) (bank : (step.preparedTerm N term S grid).ScalarBank w scalar) :
    step.shrinkStageData N term w O.owners O.privOrder O.order S grid O.mapOrder O.inc
        (fun m a => (bank.number m a).val) =
      step.shrinkStageData N term w O.owners O.privOrder O.order S grid O.mapOrder O.inc
        (fun m => scalarLabel scalar ∘ S.scalar (grid.direction m.motif)) := by
  refine congrArg _ (funext fun m => funext fun a => ?_)
  change _ = scalarLabel scalar (((step.preparedTerm N term S grid).mapParameters w m).scalar a)
  rw [← bank.value_eq m a]
  simp [scalarLabel, Function.partialInv_left hinj]

/-- **The leaves of a step agree** when the remaining steps agree on theirs: the upper stage by
the lifted keys, and each lower stage by the step keys of its owner. -/
private theorem leafAgree_cons (hinj : Function.Injective scalar)
    (bank : ((selCons).prepared old).ScalarBank v scalar)
    (bank' : ((selCons').prepared old).ScalarBank v scalar)
    (hU : LocalData.LeafAgree (laterBun bank.upper).data (laterBun' bank'.upper).data
        (later.keysAt orders scalar _ earlierOrd v) later.stageValue later'.stageValue) :
    LocalData.LeafAgree ((selCons).bundle orders old ord v bank).data
      ((selCons').bundle orders old ord v bank').data ((selCons).keysAt orders scalar old ord v)
      (selCons).stageValue (selCons').stageValue := by
  refine Bundle.leafAgree_append _ _ (bundle_match orders later later' _ _ v _ _).owners
    ((LocalData.LeafAgree.map_iff (keys := later.keysAt orders scalar _ earlierOrd v) _).mpr
      (hU.congr_val fun _ _ _ h => by simpa only [Function.comp_apply, stageValue_lift] using h))
    fun mid => LocalData.LeafAgree.mono (keys := fun _ => stepKeys step mid.val)
      (LocalData.LeafAgree.rekey (LocalData.LeafAgree.shrink fun hk => ?_))
      fun p q hq => (congrArg (q ∈ ·) (keysAt_cons_owner orders old ord v bank.upper mid p)).mpr hq
  classical
  obtain ⟨widths, rows⟩ := forall_stepInputs.mp hk
  have site (a : step.geometry.LocalSite step.layout (step.outputNumbering.nodes.symm mid.val)) :
      step.NeedMotif ∅ {mid.val} a.val.1 := Or.inl ⟨mid.val, rfl, a.val.2, a.property⟩
  refine (shrinkStageData_eq_label hinj grid mid.val _ (bank.lower mid).unrekey).trans
    ((step.shrinkStageData_congr _ _ _ _ _ _ (order.trans order'.symm) (fun a e he => ?_)
      fun a p => step.choice_val_eq_of_row S grid grid' (Fin.castAdd _) words words' stored
        stored' _ (funext (rows _ (by rw [Equiv.apply_symm_apply]; exact site a))) p).trans
      (shrinkStageData_eq_label hinj grid' mid.val _ (bank'.lower mid).unrekey).symm)
  let x := step.inputNumbering.edges.symm e
  have hx : step.NeedDart ∅ {mid.val} (step.inputNumbering.edges x) := by
    rw [Equiv.apply_symm_apply]
    exact Or.inr ⟨a.val.1, site a, order ▸ he⟩
  exact (widthNum_arcNumber N x).symm.trans ((widths x hx).trans (widthNum_arcNumber N' x))

end ConsPair

variable {js : List ℕ} {n : ℕ} {A : Level n (2 ^ js.headD port) (laneBits port suffix js)}
  {C : Level (beforeRefresh js n) (2 ^ port) (port + suffix)}
  {hist : ShrinkVertexHistory port suffix js A C} {N N' : A.Network K} {M M' : C.Network K}
  {words words' : PayloadTape (guessRows port suffix js n)}

/-- **Two selections of one history have the same keys** at every position, when both have a
bank into the scalar list there. -/
theorem keysAt_eq (orders : StageOrders) (sel : SelectedShrinks S port suffix hist N M words)
    (sel' : SelectedShrinks S port suffix hist N' M' words')
    (old : RecordFamily (NumberedPosition n (laneBits port suffix js))) (ord : AddrOrder old)
    (v : NumberedPosition (beforeRefresh js n) (port + suffix))
    (bank : (sel.prepared old).ScalarBank v scalar)
    (bank' : (sel'.prepared old).ScalarBank v scalar) :
    sel.keysAt orders scalar old ord v = sel'.keysAt orders scalar old ord v := by
  induction sel with
  | nil => cases sel' with | nil => rfl
  | @cons n j js A B C step rest N M words term order layout grid stored later ih =>
    cases sel' with | cons term' order' layout' grid' stored' later' =>
    exact keysAt_cons_eq orders old ord v bank bank'
      (ih later' _ (step.addrOrder (orders.shrink step) ord) v bank.upper bank'.upper)

/-- **Two selections of one history have the same leaves** at every position wherever their
values agree on the keys of the leaf, in banks into an injective scalar list. -/
theorem bundle_leafAgree (orders : StageOrders) (hinj : Function.Injective scalar)
    (sel : SelectedShrinks S port suffix hist N M words)
    (sel' : SelectedShrinks S port suffix hist N' M' words')
    (old : RecordFamily (NumberedPosition n (laneBits port suffix js))) (ord : AddrOrder old)
    (v : NumberedPosition (beforeRefresh js n) (port + suffix))
    (bank : (sel.prepared old).ScalarBank v scalar)
    (bank' : (sel'.prepared old).ScalarBank v scalar) :
    LocalData.LeafAgree (sel.bundle orders old ord v bank).data
      (sel'.bundle orders old ord v bank').data (sel.keysAt orders scalar old ord v)
      sel.stageValue sel'.stageValue := by
  induction sel with
  | @nil n A N words =>
    cases sel' with | nil N' _ =>
    refine LocalData.LeafAgree.identity fun hk => Finset.sum_congr rfl fun i _ => ?_
    have hq := hk (.inl (0, (arcNumber _ _ _ (A.halfArc v (finSumFinEquiv.symm i)) : ℕ)))
      (List.mem_map_of_mem (List.mem_finRange i))
    exact (widthNum_arcNumber N _).symm.trans (hq.trans (widthNum_arcNumber N' _))
  | @cons n j js A B C step rest N M words term order layout grid stored later ih =>
    cases sel' with | cons term' order' layout' grid' stored' later' =>
    exact leafAgree_cons orders old ord v hinj bank bank'
      (ih later' _ (step.addrOrder (orders.shrink step) ord) v bank.upper bank'.upper)

end NativeOwnerSchedule.SelectedShrinks

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane
