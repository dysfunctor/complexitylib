/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedSupplyGather
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedAbsorbedTape
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedShrinking
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.PreparedSourceImage
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.TerminalFieldTape

/-!
# Canonical private choice coordinates at a numbered shrinking level

Old half-wires are ordered by the actual numbered old tensor and its
oriented slot. Each absorbed choice is stored once, at a motif and one of
its four absorbed columns. Child data use the numbered outgoing arcs, so
either incidence reads the same boundary word.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep

open Geometry SixPartyLayout NativeMotifInput WordRAM

/-- The four absorbed original columns in their native supply order. -/
def absorbedColumn (first : Bool) (i : Fin 4) : Fin 8 :=
  if first then Fin.castAdd 4 i else Fin.natAdd 4 i

/-- The compact columns have the exact selected absorption group. -/
theorem absorbedColumn_group (first : Bool) (i : Fin 4) :
    firstGroup (NativeAdmission.supplyOrder (absorbedColumn first i)) = first := by
  cases first <;> fin_cases i <;> rfl

/-- Column within either of the two four-supply groups. -/
def compactSupplyColumn : Supply → Fin 4
  | .ac | .bc => 0
  | .am | .bn => 1
  | .cm | .cn => 2
  | .dn | .dm => 3

/-- Every absorbed supply appears at exactly one compact column. -/
def absorbedColumns (first : Bool) : Fin 4 ≃ {e : Supply // firstGroup e = first} where
  toFun i := ⟨NativeAdmission.supplyOrder (absorbedColumn first i), absorbedColumn_group first i⟩
  invFun e := compactSupplyColumn e.val
  left_inv := by
    intro i
    cases first <;> fin_cases i <;> rfl
  right_inv := by
    rintro ⟨e, he⟩
    cases first <;> cases e <;> simp [firstGroup] at he
    all_goals
      apply Subtype.ext
      rfl

/-- Site-major outgoing and incoming widths at any numbered level. -/
@[expose] def orientedHalfTape {K : Type} {n d bits : ℕ} {L : Level n d bits} (N : L.Network K) :
    FieldTape (NumberedPosition n bits × (Fin d ⊕ Fin d)) (n * 2 ^ bits * (d + d)) :=
  ⟨((positionNumber n bits).prodCongr finSumFinEquiv).trans finProdFinEquiv,
    fun q => N.width (L.halfArc q.1 q.2)⟩

variable {K : Type} [Field K] {n j r out : ℕ}
  {A : Level n (2 ^ j) (shrinkBits j r)} {B : Level (n * 2 ^ tagBits (2 ^ j)) out r}
  (step : ShrinkVertexStep A B) (N : A.Network K)
  (term : step.geometry.PackedTerm (step.inputNetwork N) step.layout out
    (cyclicTag (tagNumbers (tagBits (2 ^ j)))))

local notation "D" => 2 ^ j
local notation "H" => 2 ^ shrinkBits j r
local notation "Nodes" => n * 2 ^ tagBits (2 ^ j)
local notation "Motifs" => bundleCount n j r * (3 * quarter D)
local notation "ChildCount" => Nodes * out * 2 ^ r
local notation "HalfCount" => n * H * (D + D)
local notation "OldSite" => NumberedPosition n (shrinkBits j r)
local notation "Site" => NumberedPosition Nodes r
local notation "Slot" => Fin D ⊕ Fin D
local notation "HalfKey" => OldSite × Slot
local notation "OldArc" => Arc n D (shrinkBits j r)
local notation "Child" => step.outputNumbering.network term.network

/-- The native old half-wire numbering used by the A/B, C/D and original-factor reads. -/
def halfChoiceNumber (nodes j tail : ℕ) :
    (NumberedPosition nodes (shrinkBits j tail) × (Fin (2 ^ j) ⊕ Fin (2 ^ j))) ≃
      Fin (nodes * 2 ^ shrinkBits j tail * (2 ^ j + 2 ^ j)) :=
  ((positionNumber nodes (shrinkBits j tail)).prodCongr finSumFinEquiv).trans finProdFinEquiv

/-- The exact address offset in the physical old pointer table. -/
theorem halfChoiceNumber_val (q : HalfKey) :
    (halfChoiceNumber n j r q).val =
      (positionNumber n (shrinkBits j r) q.fst).val * (D + D) + (finSumFinEquiv q.snd).val := by
  change _ + (D + D) * _ = _
  ac_rfl

/-- The packed old hidden layout uses the width of each actual departure or arrival. -/
def oldChoiceTape : FieldTape HalfKey HalfCount :=
  orientedHalfTape N

/-- The exact recursive hidden word at a numbered old tensor's oriented half-wire. -/
def oldChoiceWord (hidden : step.LevelHiddenAssignment N term) (q : HalfKey) :
    BitString ((oldChoiceTape N).width q) :=
  let v := step.place q.fst
  let u : {u // step.place u = v} := ⟨q.fst, rfl⟩
  let args := (hidden v).fst (step.fiberEquiv v u)
  step.originalArguments N v (step.fiberEquiv v u) args (A.halfArc q.fst q.snd)

/-- The old half-wire input is a tight packing of its distinct hidden words. -/
def oldChoiceBits (hidden : step.LevelHiddenAssignment N term) :
    BitString (oldChoiceTape N).extent :=
  (oldChoiceTape N).pack (step.oldChoiceWord N term hidden)

/-- Use one compact slot for each private original supply, with no retained coordinates. -/
def absorbedChoiceTape : FieldTape (Fin Motifs × Fin 4) (Motifs * 4) :=
  ⟨finProdFinEquiv, fun q => term.width (step.motifAt q.fst)
    (NativeAdmission.supplyOrder (absorbedColumn step.layout q.snd))⟩

/-- The recursive private word in this compact motif column. -/
def absorbedChoiceWord (hidden : step.LevelHiddenAssignment N term) (q : Fin Motifs × Fin 4) :
    BitString ((step.absorbedChoiceTape N term).width q) :=
  step.absorbedTapeWord N term hidden (step.motifAt q.fst)
    (NativeAdmission.supplyOrder (absorbedColumn step.layout q.snd))

/-- The compact absorbed tape contains only the selected owners' private words. -/
def absorbedChoiceBits (hidden : step.LevelHiddenAssignment N term) :
    BitString (step.absorbedChoiceTape N term).extent :=
  (step.absorbedChoiceTape N term).pack (step.absorbedChoiceWord N term hidden)

/-- The child assignment is packed in the actual numbered outgoing arc order. -/
def childChoiceTape : FieldTape (Arc Nodes out r) ChildCount :=
  ⟨arcNumber Nodes out r, (Child).width⟩

/-- Child arguments are shared boundary words, with one physical copy per numbered arc. -/
def childChoiceBits (bits : (a : Arc Nodes out r) → BitString ((Child).width a)) :
    BitString (step.childChoiceTape N term).extent :=
  (step.childChoiceTape N term).pack bits

/-- The selected record width and bit are those of the globally numbered old half-wire. -/
theorem oldChoiceWord_selected (S : ShrinkGrid K)
    (grid : S.SelectedGridTerm (step.inputNetwork N) term)
    (hidden : step.LevelHiddenAssignment N term) (v : Site) (u : {u // step.place u = v})
    (s : Slot) (bits : (a : Arc Nodes out r) → BitString ((Child).width a)) :
    (step.preparedTerm N term S grid).sourceWord v (hidden v) bits (step.halfKey v u s) =
      ⟨(oldChoiceTape N).width (u.val, s), step.oldChoiceWord N term hidden (u.val, s)⟩ := by
  unfold PreparedContraction.sourceWord
  rw [step.prepare_oldHalf N term S grid v u s (hidden v) bits, Option.getD_some]
  obtain ⟨u, h⟩ := u
  subst v
  rfl

omit [Field K] in
/-- The old and absorbed projections together determine every recursive local hidden choice. -/
theorem levelHiddenAssignment_injective :
    Function.Injective fun h : step.LevelHiddenAssignment N term =>
      (step.oldChoiceBits N term h, step.absorbedChoiceBits N term h) := by
  intro a b eq
  have oldPack := (oldChoiceTape N).pack_injective (congrArg Prod.fst eq)
  have absPack : step.absorbedChoiceWord N term a = step.absorbedChoiceWord N term b :=
    (step.absorbedChoiceTape N term).pack_injective (congrArg Prod.snd eq)
  funext v
  apply Prod.ext
  · funext u
    obtain ⟨u, rfl⟩ := (step.fiberEquiv v).surjective u
    obtain ⟨u, Hu⟩ := u
    subst v
    let v := step.place u
    let q : {u // step.place u = v} := ⟨u, rfl⟩
    let xa := (a v).fst (step.fiberEquiv v q)
    let xb := (b v).fst (step.fiberEquiv v q)
    apply Prod.ext
    · funext s
      have bits := congrFun oldPack (u, Sum.inl s)
      have old : (⟨(oldChoiceTape N).width (u, Sum.inl s),
          step.oldChoiceWord N term a (u, Sum.inl s)⟩ : PreparedWord) =
          ⟨_, step.oldChoiceWord N term b (u, Sum.inl s)⟩ := congrArg (Sigma.mk _) bits
      have eq := (step.originalArguments_departure v N q xa s).symm.trans
        (old.trans (step.originalArguments_departure v N q xb s))
      exact eq_of_heq (Sigma.mk.inj eq).2
    · funext s
      have bits := congrFun oldPack (u, Sum.inr s)
      have old : (⟨(oldChoiceTape N).width (u, Sum.inr s),
          step.oldChoiceWord N term a (u, Sum.inr s)⟩ : PreparedWord) =
          ⟨_, step.oldChoiceWord N term b (u, Sum.inr s)⟩ := congrArg (Sigma.mk _) bits
      have eq := (step.originalArguments_arrival v N q xa s).symm.trans
        (old.trans (step.originalArguments_arrival v N q xb s))
      exact eq_of_heq (Sigma.mk.inj eq).2
  · funext u e
    have xa := step.absorbedTapeWord_owner N term a v u e
    have xb := step.absorbedTapeWord_owner N term b v u e
    let i := step.motifAt.symm (Prod.fst (Subtype.val u))
    let c := (absorbedColumns step.layout).symm ⟨e.val, e.property.1⟩
    have me : step.motifAt i = Prod.fst (Subtype.val u) := step.motifAt.apply_symm_apply _
    have ke : NativeAdmission.supplyOrder (absorbedColumn step.layout c) = e.val :=
      congrArg Subtype.val ((absorbedColumns step.layout).apply_symm_apply _)
    have whole := congrFun absPack (i, c)
    let w₁ :=
      term.width (step.motifAt i) (NativeAdmission.supplyOrder (absorbedColumn step.layout c))
    have words : (⟨w₁, step.absorbedTapeWord N term a (step.motifAt i)
        (NativeAdmission.supplyOrder (absorbedColumn step.layout c))⟩ : PreparedWord) =
      ⟨w₁, step.absorbedTapeWord N term b (step.motifAt i)
        (NativeAdmission.supplyOrder (absorbedColumn step.layout c))⟩ := congrArg (Sigma.mk _) whole
    let pack (h : step.LevelHiddenAssignment N term) (m : step.geometry.Motif) (s : Supply) :
        PreparedWord := ⟨term.width m s, step.absorbedTapeWord N term h m s⟩
    have ea := congrArg₂ (pack a) me ke
    have eb := congrArg₂ (pack b) me ke
    have words' := ea.symm.trans (words.trans eb)
    exact xa.symm.trans ((eq_of_heq (Sigma.mk.inj words').2).trans xb)

omit [Field K] in
/-- Every real physical old half-wire is charged once at the maximum old width. -/
theorem oldChoice_extent_le (U : ℕ) (bound : ∀ a : OldArc, N.width a ≤ U) :
    (oldChoiceTape N).extent ≤ HalfCount * U :=
  (oldChoiceTape N).extent_le U (fun q => bound (A.halfArc q.fst q.snd))

omit [Field K] in
/-- The absorbed guess length charges only the four actual private supply columns. -/
theorem absorbedChoice_extent_le (U : ℕ) (bound : ∀ m e, term.width m e ≤ U) :
    (step.absorbedChoiceTape N term).extent ≤ (Motifs * 4) * U :=
  (step.absorbedChoiceTape N term).extent_le U (fun q =>
    bound (step.motifAt q.fst) (NativeAdmission.supplyOrder (absorbedColumn step.layout q.snd)))

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep
