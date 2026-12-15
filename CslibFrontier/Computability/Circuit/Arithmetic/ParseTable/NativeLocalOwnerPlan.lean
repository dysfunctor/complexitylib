/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeLocalBucketLead
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LaneShiftOwners
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListMap
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinaryNormalization
import CslibFrontier.Foundations.GroupTheory.Perm.Fin
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeLocalOwnersRetained
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeRetainedOldFactors
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.PhysicalBucketInput
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.PhysicalButterflyNumbering
import all CslibFrontier.Computability.WordRAM.Trace.ButterflyRelayScan
import all CslibFrontier.Computability.WordRAM.Trace.ButterflyNetwork

/-!
# The owner plan of a local job from public seeds

The owner verdict of a local job reads the four old ports of every owner from its old output
(`Recipe.portPlan`), after a literal lead `Recipe.portLead`. This file computes the leads from
public data of polynomial size:

* a record `OwnerConsts` of public constants;
* one seed `(cursor, laneBase)` per owner, in owner order: the row of the owner table of the
  orbit (`BinaryLane.BlockTables.orbitOwnerTable`) with its lanes as raw bits;
* the shift bits: the input lane `iterationLaneEmbed x.2` of the terminal lane, as raw bits;
* the literal bits of the advice slice of every owner (used by cursor-zero owners only).

The lane of an owner is `laneBase ⊕ shift` (`Recipe.laneXor`). A cursor-zero owner sends the
bucket lead `bucketLeadC` at this lane; any other owner sends the relay lead `relayLeadC`, which
depends only on the cursor.

## Main definitions

* `Recipe.OwnerConsts`, `Recipe.eOwnerConsts`, `Recipe.ownerConsts`: the public constants.
* `Recipe.relayLeadC`: the relay lead of a cursor, from thirteen scalars.
* `Recipe.laneXor`, `Recipe.ownerLead`, `Recipe.ownerLeads`: the lead of each owner.
* `Recipe.ownerPlan`: the port plan of the owner leads.
* `Recipe.ownerSeedBits`: a row of seeds with its lanes as raw bits.

## Main results

* `Recipe.relayLead_eq_relayLeadC`, `Recipe.ownerLead_eq_portLead`: the leads are `portLead`.
* `Recipe.ownerLeads_eq`: the owner leads discharge the lead hypothesis of
  `Recipe.ownerVerdict_portPlan_iff`.
* `BinaryLane.BlockTables.ownerLeads_eq_orbit`:
  the seeds of the owner table and the shift bits of the terminal lane give the owners of every
  decoded summand, and so the leads `portLead`.
* `BinaryLane.BlockTables.ofFn_iterationLaneEmbed`: the shift bits are zeros followed by the
  terminal lane.
* `Recipe.computableInPolyTime_ownerLeads`, `Recipe.computableInPolyTime_ownerPlan`,
  `Recipe.computableInPolyTime_ownerVerdict_ownerPlan`: everything is polynomial-time.
* `Recipe.length_ownerPlan_le`: the encoded plan has polynomial length.
* `Recipe.tensor_eq_ownerPlanRecipeCounts`: `Recipe.tensor_eq_portRecipeCounts` with the owner plan.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking

namespace Recipe

open Turing Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open Cslib.WordRAM Cslib.WordRAM.RegisterTrace Cslib.WordRAM.RegisterTrace.Compiler
open Butterfly Butterfly.Clock Butterfly.Layers Butterfly.NativeWeightedBucket
open Butterfly.Chronological.Fetch SixPartyLayout.NativeMotifInput
open BinaryLane BinaryLane.NativeRetainedOldFactors BucketHead

/-! ### Constants and the relay lead -/

/-- The public constants of the owner leads: the constants of the cursor-zero bucket leads, which
also carry the dimensions `h, low, k, w` of the relay leads. -/
structure OwnerConsts where
  /-- The constants of the bucket leads. -/
  bucket : BucketConsts
  deriving DecidableEq, Repr

/-- Encoding of the owner constants: the encoded bucket constants. -/
enc_structure eOwnerConsts : OwnerConsts where
  bucket : eBucketConsts

/-- The constants of the original public parameters. -/
def ownerConsts (h low t k w adviceLength : ℕ) (start : RowAdjacency.Row 115 k) : OwnerConsts :=
  ⟨bucketConsts h low t k w adviceLength start⟩

/-- The 25 initial registers of the relay at a cursor, over the bank `bucketBase` with the cursor
in the lane slot: the physical relay layout (`RelayScan.physical`) at base `relayBase = 26`. -/
def relayHeadE : Fin 25 → BucketExpr 13 :=
  ![0, strideE, vRows, vH + vLow, cellsE, vLane, vLow, 0, 0, 0, 0, 0,
    .ifZero vLane (vH - 1) (vLane - 1), 0, portE, 26 + 0 * portE, 26 + 1 * portE,
    26 + (2 + 0) * portE, 26 + (2 + 1) * portE, 1, 1, 0, 0, 0, 0]

/-- The relay clock `55 * inputPortSize + 58`. -/
def relayTicksE : BucketExpr 13 := 55 * portE + 58

/-- **The relay lead at a cursor**: the framed unary width `2 * w + 16`, the framed binary clock
and the listed initial registers. -/
noncomputable def relayLeadC (c : BucketConsts) (cursor : ℕ) : List Bool :=
  delimit (encUnary (2 * c.w + 16)) ++ delimit (encNat (relayTicksE.eval (c.base cursor))) ++
    encList encNat (List.ofFn fun j => (relayHeadE j).eval (c.base cursor))

/-- **The relay lead of an original position is `relayLeadC`** at its cursor. -/
theorem relayLead_eq_relayLeadC {h low t k w : ℕ} (adviceLength : ℕ)
    (start : RowAdjacency.Row 115 k) (pos : Position h) :
    relayLead h low k w pos (2 * w + 16) =
      relayLeadC (bucketConsts h low t k w adviceLength start) pos.1.val := by
  unfold relayLead relayLeadC
  refine congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) rfl rfl)
    (congrArg (encList encNat) (congrArg List.ofFn (funext fun j => ?_)))
  fin_cases j
  all_goals first | rfl | exact val_finRotate_symm pos.1

/-! ### The lead of each owner -/

/-- The bitwise exclusive or of two words, up to the shorter length. -/
def laneXor (a b : List Bool) : List Bool :=
  List.zipWith xor a b

/-- The listed sum of two bit strings is the exclusive or of the listed strings. -/
theorem ofFn_add_eq_laneXor {m : ℕ} (a b : BitString m) :
    List.ofFn (a + b) = laneXor (List.ofFn a) (List.ofFn b) := by
  refine List.ext_getElem (by simp [laneXor]) fun i hi hi' => ?_
  simp only [laneXor, List.getElem_ofFn, List.getElem_zipWith]
  rfl

/-- **The lead of an owner** with seed `(cursor, laneBase)` and literal bits `lits`, at the shift
`shift`: at cursor zero the bucket lead at the lane `laneBase ⊕ shift`, read as a binary number
least significant bit first; elsewhere the relay lead of the cursor. -/
noncomputable def ownerLead (c : OwnerConsts) (shift : List Bool) (seed : ℕ × List Bool)
    (lits : List Bool) : Bool × List Bool :=
  if seed.1 = 0 then
    (false, bucketLeadC c.bucket (BitString.lsbValue (laneXor seed.2 shift)) lits)
  else (true, relayLeadC c.bucket seed.1)

/-- **The leads of the owners**, in owner order: owner `i` has seed `seeds[i]` and literal bits
`lits[i]` (empty when missing). -/
noncomputable def ownerLeads (c : OwnerConsts) (seeds : List (ℕ × List Bool)) (shift : List Bool)
    (lits : List (List Bool)) : List (Bool × List Bool) :=
  seeds.zipIdx.map fun p => ownerLead c shift p.1 (lits.getD p.2 [])

/-- There is one lead per seed. -/
theorem length_ownerLeads (c : OwnerConsts) (seeds : List (ℕ × List Bool)) (shift : List Bool)
    (lits : List (List Bool)) : (ownerLeads c seeds shift lits).length = seeds.length := by
  simp [ownerLeads]

/-- The lead of owner `i` is the lead of its seed and literal bits. -/
theorem getD_ownerLeads (c : OwnerConsts) (seeds : List (ℕ × List Bool)) (shift : List Bool)
    (lits : List (List Bool)) {i : ℕ} (hi : i < seeds.length) :
    (ownerLeads c seeds shift lits).getD i (false, []) =
      ownerLead c shift (seeds.getD i (0, [])) (lits.getD i []) := by
  rw [List.getD_eq_getElem _ _ (by rw [length_ownerLeads]; exact hi),
    List.getD_eq_getElem _ _ hi]
  simp [ownerLeads]

/-- The original lane of a numbered position is the binary value of its lane bits. -/
theorem lsbValue_ofFn_numbered {h : ℕ} (u : NumberedPosition h h) :
    BitString.lsbValue (List.ofFn u.2) = ((numberedButterflyPosition h).symm u).2.val := by
  rw [BitString.lsbValue_ofFn]
  rfl

/-- **The lead of an owner is its port lead** when its seed has its cursor, the exclusive or of
the lane base and the shift is its lane, and at cursor zero its literal bits are those of the
advice slice of its lane. -/
theorem ownerLead_eq_portLead {h low t k w : ℕ} (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w)))
    (start : RowAdjacency.Row 115 k) (u : NumberedPosition h h) (shift : List Bool)
    (seed : ℕ × List Bool) (lits : List Bool) (hcursor : seed.1 = u.1.val)
    (hlane : laneXor seed.2 shift = List.ofFn u.2)
    (hlits : u.1.val = 0 → lits = retainedBucketLiterals
      (Clock.bucketAdvice h low t advice ((numberedButterflyPosition h).symm u).2)) :
    ownerLead (ownerConsts h low t k w advice.length start) shift seed lits =
      portLead h low t k w advice start u := by
  unfold ownerLead
  by_cases zero : u.1.val = 0
  · rw [ite_eq_left (hcursor.trans zero), portLead_eq_bucketLeadC advice start u zero, hlane,
      lsbValue_ofFn_numbered, hlits zero]
    rfl
  · rw [ite_eq_right (hcursor ▸ zero)]
    unfold portLead
    rw [ite_eq_right zero, relayLead_eq_relayLeadC advice.length start, hcursor]
    rfl

/-- **The owner leads are the port leads.** For owners numbered by `owners` at numbered
positions `pos`, when the seed of every owner has its cursor, the exclusive or of its lane base
and the shift is its lane, and at cursor zero its literal bits are those of the advice slice of
its lane, the owner leads at the original public constants give every owner its port lead. This
is the lead hypothesis of `Recipe.ownerVerdict_portPlan_iff`. -/
theorem ownerLeads_eq {h low t k w : ℕ} (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w)))
    (start : RowAdjacency.Row 115 k) {U : Type} (owners : U → ℕ)
    (pos : U → NumberedPosition h h) (seeds : List (ℕ × List Bool)) (shift : List Bool)
    (lits : List (List Bool)) (hlen : ∀ u, owners u < seeds.length)
    (hcursor : ∀ u, (seeds.getD (owners u) (0, [])).1 = (pos u).1.val)
    (hlane : ∀ u, laneXor (seeds.getD (owners u) (0, [])).2 shift = List.ofFn (pos u).2)
    (hlits : ∀ u, (pos u).1.val = 0 → lits.getD (owners u) [] = retainedBucketLiterals
      (Clock.bucketAdvice h low t advice ((numberedButterflyPosition h).symm (pos u)).2))
    (u : U) :
    (ownerLeads (ownerConsts h low t k w advice.length start) seeds shift lits).getD (owners u)
      (false, []) = portLead h low t k w advice start (pos u) := by
  rw [getD_ownerLeads _ _ _ _ (hlen u)]
  exact ownerLead_eq_portLead advice start (pos u) shift _ _ (hcursor u) (hlane u) (hlits u)

/-- A row of seeds with its lanes listed as raw bits. -/
def ownerSeedBits {m : ℕ} (row : List (ℕ × BitString m)) : List (ℕ × List Bool) :=
  row.map fun p => (p.1, List.ofFn p.2)

/-! ### The owner plan -/

/-- **The owner plan** of a recipe: the port plan (`Recipe.portPlan`) of the owner leads. -/
noncomputable def ownerPlan (c : OwnerConsts) (R : LocalRecipe) (seeds : List (ℕ × List Bool))
    (shift : List Bool) (lits : List (List Bool)) : List OwnerTemplate :=
  portPlan (ownerLeads c seeds shift lits) R

/-- The owner plan has one template per old output. -/
theorem length_ownerPlan (c : OwnerConsts) (R : LocalRecipe) (seeds : List (ℕ × List Bool))
    (shift : List Bool) (lits : List (List Bool)) :
    (ownerPlan c R seeds shift lits).length = R.oldOut.length :=
  List.length_ofFn

/-- The port plan as a map over the numbered old outputs. -/
theorem portPlan_eq_map (leads : List (Bool × List Bool)) (R : LocalRecipe) :
    portPlan leads R =
      R.oldOut.zipIdx.map fun p => portTemplate (leads.getD p.2 (false, [])) p.1 := by
  refine List.ext_getElem (by simp [portPlan]) fun i hi hi' => ?_
  simp [portPlan]

section PolyTime

variable {γ : Type} {encIn : γ ↪ List Bool}

/-- The relay lead is polynomial-time on computed constants and a computed binary cursor. -/
theorem relayLeadC_polyTime {c : γ → BucketConsts} {cursor : γ → ℕ}
    (hc : ComputableInPolyTime c encIn eBucketConsts)
    (hcursor : ComputableInPolyTime cursor encIn encNat) :
    ComputableInPolyTime (fun a => relayLeadC (c a) (cursor a)) encIn encBits := by
  have hb := BucketConsts.base_polyTime hc hcursor
  have hwidth : ComputableInPolyTime (fun a => 2 * (c a).w + 16) encIn encUnary :=
    unary_add' (unary_mul' (const 2) (eBucketConsts_w_polyTime hc)) (const 16)
  have hhead : ComputableInPolyTime
      (fun a => List.ofFn fun j => (relayHeadE j).eval ((c a).base (cursor a))) encIn
      (encList encNat) :=
    ComputableInPolyTime.ofFn fun j => BucketExpr.eval_polyTime hb (relayHeadE j)
  exact bitsAppend (bitsAppend ((bitsFrame encUnary).comp hwidth)
    ((bitsFrame encNat).comp (BucketExpr.eval_polyTime hb relayTicksE)))
    ((of_eq (f := encList encNat) (encOut := encBits) fun _ => rfl).comp hhead)

/-- The lane `laneBase ⊕ shift` read in binary is polynomial-time on computed raw words. -/
theorem lsbValue_laneXor_polyTime {a b : γ → List Bool}
    (ha : ComputableInPolyTime a encIn encBits) (hb : ComputableInPolyTime b encIn encBits) :
    ComputableInPolyTime (fun x => BitString.lsbValue (laneXor (a x) (b x))) encIn encNat := by
  simp only [← ofBits_eq_lsbValue]
  exact bitsToNat.comp (bitsZipWithInput xor ha hb)

/-- The lead of an owner is polynomial-time on computed constants, shift, seed and literal
bits. -/
theorem ownerLead_polyTime {c : γ → OwnerConsts} {shift : γ → List Bool}
    {seed : γ → ℕ × List Bool} {lits : γ → List Bool}
    (hc : ComputableInPolyTime c encIn eOwnerConsts)
    (hshift : ComputableInPolyTime shift encIn encBits)
    (hseed : ComputableInPolyTime seed encIn (encProd encNat encBits))
    (hlits : ComputableInPolyTime lits encIn encBits) :
    ComputableInPolyTime (fun a => ownerLead (c a) (shift a) (seed a) (lits a)) encIn
      (encProd encBool encBits) := by
  have hb := eOwnerConsts_bucket_polyTime hc
  have hcursor : ComputableInPolyTime (fun a => (seed a).1) encIn encNat := hseed.fst'
  unfold ownerLead
  exact ite_decide (decide_eq' hcursor (const 0))
    ((const false).prod (bucketLeadC_polyTime hb
      (lsbValue_laneXor_polyTime hseed.snd' hshift) hlits))
    ((const true).prod (relayLeadC_polyTime hb hcursor))

/-- The owner leads are polynomial-time on computed constants, seeds, shift and literal bits. -/
theorem ownerLeads_polyTime {c : γ → OwnerConsts} {seeds : γ → List (ℕ × List Bool)}
    {shift : γ → List Bool} {lits : γ → List (List Bool)}
    (hc : ComputableInPolyTime c encIn eOwnerConsts)
    (hseeds : ComputableInPolyTime seeds encIn (encList (encProd encNat encBits)))
    (hshift : ComputableInPolyTime shift encIn encBits)
    (hlits : ComputableInPolyTime lits encIn (encList encBits)) :
    ComputableInPolyTime (fun a => ownerLeads (c a) (seeds a) (shift a) (lits a)) encIn
      (encList (encProd encBool encBits)) := by
  unfold ownerLeads
  let encP := encProd (encProd encNat encBits) encUnary
  have hp := snd encIn encP
  have ha := fst encIn encP
  exact mapWithInput ((zipIdx _).comp hseeds)
    (ownerLead_polyTime (hc.comp ha) (hshift.comp ha) hp.fst'
      (listGetDWithInput (hlits.comp ha) hp.snd' []))

/-- **The owner leads are polynomial-time** in the constants, the seeds (binary cursors, raw lane
bases), the raw shift and the raw literal bits of every owner. -/
theorem computableInPolyTime_ownerLeads :
    ComputableInPolyTime
      (fun p : OwnerConsts × List (ℕ × List Bool) × List Bool × List (List Bool) =>
        ownerLeads p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encProd eOwnerConsts (encProd (encList (encProd encNat encBits))
        (encProd encBits (encList encBits))))
      (encList (encProd encBool encBits)) :=
  ownerLeads_polyTime (fst _ _) (snd _ _).fst' (snd _ _).snd'.fst' (snd _ _).snd'.snd'

/-- The template of a computed tagged lead on computed reads is polynomial-time. -/
theorem portTemplate_polyTime {lead : γ → Bool × List Bool} {reads : γ → List Src}
    (hlead : ComputableInPolyTime lead encIn (encProd encBool encBits))
    (hreads : ComputableInPolyTime reads encIn (encList eSrc)) :
    ComputableInPolyTime (fun a => portTemplate (lead a) (reads a)) encIn eOwnerTemplate := by
  unfold portTemplate portRelayTemplate portBucketTemplate
  exact ite' hlead.fst'
    (eOwnerTemplate_mk_polyTime (const true) hlead.snd' hreads (const _) (const _))
    (eOwnerTemplate_mk_polyTime (const false) hlead.snd' hreads (const _) (const _))

/-- The port plan of computed leads and a computed recipe is polynomial-time. -/
theorem portPlan_polyTime {leads : γ → List (Bool × List Bool)} {R : γ → LocalRecipe}
    (hleads : ComputableInPolyTime leads encIn (encList (encProd encBool encBits)))
    (hR : ComputableInPolyTime R encIn eLocalRecipe) :
    ComputableInPolyTime (fun a => portPlan (leads a) (R a)) encIn (encList eOwnerTemplate) := by
  simp only [portPlan_eq_map]
  let encP := encProd (encList eSrc) encUnary
  have hp := snd encIn encP
  have ha := fst encIn encP
  exact mapWithInput ((zipIdx _).comp (LocalRecipe.oldOut_polyTime hR))
    (portTemplate_polyTime (listGetDWithInput (hleads.comp ha) hp.snd' (false, [])) hp.fst')

/-- The owner plan is polynomial-time on computed constants, recipe, seeds, shift and literal
bits. -/
theorem ownerPlan_polyTime {c : γ → OwnerConsts} {R : γ → LocalRecipe}
    {seeds : γ → List (ℕ × List Bool)} {shift : γ → List Bool} {lits : γ → List (List Bool)}
    (hc : ComputableInPolyTime c encIn eOwnerConsts)
    (hR : ComputableInPolyTime R encIn eLocalRecipe)
    (hseeds : ComputableInPolyTime seeds encIn (encList (encProd encNat encBits)))
    (hshift : ComputableInPolyTime shift encIn encBits)
    (hlits : ComputableInPolyTime lits encIn (encList encBits)) :
    ComputableInPolyTime (fun a => ownerPlan (c a) (R a) (seeds a) (shift a) (lits a)) encIn
      (encList eOwnerTemplate) :=
  portPlan_polyTime (ownerLeads_polyTime hc hseeds hshift hlits) hR

/-- The input encoding of the owner plan: the constants, the recipe, the seeds, the shift and the
literal bits of every owner. -/
abbrev eOwnerPlanInput :
    OwnerConsts × LocalRecipe × List (ℕ × List Bool) × List Bool × List (List Bool) ↪
      List Bool :=
  encProd eOwnerConsts (encProd eLocalRecipe (encProd (encList (encProd encNat encBits))
    (encProd encBits (encList encBits))))

/-- **The owner plan is polynomial-time** in the constants, the recipe, the seeds (binary cursors,
raw lane bases), the raw shift and the raw literal bits of every owner. -/
theorem computableInPolyTime_ownerPlan :
    ComputableInPolyTime
      (fun p : OwnerConsts × LocalRecipe × List (ℕ × List Bool) × List Bool × List (List Bool) =>
        ownerPlan p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
      eOwnerPlanInput (encList eOwnerTemplate) :=
  ownerPlan_polyTime (fst _ _) (snd _ _).fst' (snd _ _).snd'.fst' (snd _ _).snd'.snd'.fst'
    (snd _ _).snd'.snd'.snd'

/-- **The encoded owner plan has polynomial length** in the encoded input of the plan. -/
theorem length_ownerPlan_le : ∃ P : Polynomial ℕ, ∀ (c : OwnerConsts) (R : LocalRecipe)
    (seeds : List (ℕ × List Bool)) (shift : List Bool) (lits : List (List Bool)),
    (encList eOwnerTemplate (ownerPlan c R seeds shift lits)).length ≤
      P.eval (eOwnerPlanInput (c, R, seeds, shift, lits)).length := by
  obtain ⟨P, hP⟩ := computableInPolyTime_ownerPlan.exists_polynomial_eval_length_le
    Polynomial.X
  exact ⟨P, fun c R seeds shift lits => by simpa using hP (c, R, seeds, shift, lits)⟩

/-- The owner verdict of the owner plan of computed inputs, with a computed unary clock and a
computed environment, is polynomial-time. -/
theorem ownerVerdict_ownerPlan_polyTime (bucket relay : Universal.Desc) {clock : γ → ℕ}
    {c : γ → OwnerConsts} {R : γ → LocalRecipe} {seeds : γ → List (ℕ × List Bool)}
    {shift : γ → List Bool} {lits : γ → List (List Bool)} {env : γ → Env}
    (hclock : ComputableInPolyTime clock encIn encUnary)
    (hc : ComputableInPolyTime c encIn eOwnerConsts)
    (hR : ComputableInPolyTime R encIn eLocalRecipe)
    (hseeds : ComputableInPolyTime seeds encIn (encList (encProd encNat encBits)))
    (hshift : ComputableInPolyTime shift encIn encBits)
    (hlits : ComputableInPolyTime lits encIn (encList encBits))
    (henv : ComputableInPolyTime env encIn encEnv) :
    ComputableInPolyTime
      (fun a => ownerVerdict bucket relay (clock a)
        (ownerPlan (c a) (R a) (seeds a) (shift a) (lits a)) (env a)) encIn encBool :=
  ownerVerdict_polyTime bucket relay hclock (ownerPlan_polyTime hc hR hseeds hshift hlits) henv

/-- **The owner verdict of the owner plan is polynomial-time** in the unary clock, the input of
the plan and the environment. -/
theorem computableInPolyTime_ownerVerdict_ownerPlan (bucket relay : Universal.Desc) :
    ComputableInPolyTime
      (fun p : (ℕ × (OwnerConsts × LocalRecipe × List (ℕ × List Bool) × List Bool ×
          List (List Bool))) × Env =>
        ownerVerdict bucket relay p.1.1
          (ownerPlan p.1.2.1 p.1.2.2.1 p.1.2.2.2.1 p.1.2.2.2.2.1 p.1.2.2.2.2.2) p.2)
      (encProd (encProd encUnary eOwnerPlanInput) encEnv) encBool := by
  have hq := (fst (encProd encUnary eOwnerPlanInput) encEnv).snd'
  exact ownerVerdict_ownerPlan_polyTime bucket relay (fst _ _).fst' hq.fst' hq.snd'.fst'
    hq.snd'.snd'.fst' hq.snd'.snd'.snd'.fst' hq.snd'.snd'.snd'.snd' (snd _ _)

end PolyTime

/-! ### The owner verdict of the owner plan -/

section Owners

open Turing.MultiTapeTM Universal
open Cslib.Circuits.Arithmetic.ParseTable.RecordWords.NativeLinked (program BorderBucketBounds)

variable {h d low t k w : ℕ} {K : Type} [Field K]
  (hh : 2 ≤ h) (hd : 2 ≤ d)
  (cmp : RowAdjacency.Family) (control : PublicControl.Family) (alu : ExactArithmetic.Family)
  (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w)))
  (cover : advice.length + t ≤ 2 ^ (h + low))
  (start : RowAdjacency.Row 115 k)

local notation "P" => Memory.ordinary program
local notation "pre" => Clock.literals h low t advice
local notation "cap" => Clock.length_literals advice cover
local notation "haltOne" => (fun a => (BucketTerminal.haltOne a : K))
local notation "N" => paddedButterflyPhysicalNetwork hh hd pre cap cmp control alu P start haltOne

variable {W E : Type} {src dst : E → W} {M : WidthNetwork src dst K}
  {place : NumberedPosition h h → W} {A : W → Type}
  {eval : PreparedContraction (paddedButterflyPhysicalNetwork hh hd
    (Clock.literals h low t advice) (Clock.length_literals advice cover) cmp control alu
    (Memory.ordinary program) start (fun a => (BucketTerminal.haltOne a : K))) M place A}
  {v : W} {R : LocalRecipe} {scalars : ℕ} {scalar : Fin scalars → K}
  {bank : eval.ScalarBank v scalar} {recOf : ((e : E) → BitString (M.width e)) → List Bool}
  {order : A v ≃ Fin R.fields.length} {owners : {u // place u = v} ≃ Fin R.oldOut.length}

/-- **The owner verdict of the owner plan checks the old factors.**
`Recipe.ownerVerdict_portPlan_iff` with the owner leads at the original public constants, when the
seed of every owner has its cursor, the exclusive or of its lane base and the shift is its lane,
and at cursor zero its literal bits are those of the advice slice of its lane. -/
theorem ownerVerdict_ownerPlan_iff {bucketTapes relayTapes : ℕ} {BQ RQ : Type}
    [Fintype BQ] [Fintype RQ] (eBucket : BQ ↪ ℕ) (eRelay : RQ ↪ ℕ)
    (bucketMachine : MultiTapeTM bucketTapes Bool BQ)
    (relayMachine : MultiTapeTM relayTapes Bool RQ)
    {bucketThreshold relayThreshold n size recordCap fieldGain : ℕ}
    (bucket : VerifiesHistoryBucket bucketThreshold bucketMachine)
    (relay : VerifiesOldRelay relayThreshold relayMachine)
    (profile : BorderBucketBounds n size h low t k w recordCap fieldGain)
    (bucketReady : bucketThreshold ≤ n) (relayReady : relayThreshold ≤ n)
    (dense : ∀ q : Fin advice.length, (advice[q]).1.val = q.val)
    (rep : Represents R eval v bank recOf
      (fun u bits => levelRec (paddedButterflyLevel hh d) u.val bits) order owners)
    (seeds : List (ℕ × List Bool)) (shift : List Bool) (lits : List (List Bool))
    (hlen : ∀ u, (owners u : ℕ) < seeds.length)
    (hcursor : ∀ u, (seeds.getD (owners u) (0, [])).1 = u.val.1.val)
    (hlane : ∀ u, laneXor (seeds.getD (owners u) (0, [])).2 shift = List.ofFn u.val.2)
    (hlits : ∀ u, u.val.1.val = 0 → lits.getD (owners u) [] = retainedBucketLiterals
      (Clock.bucketAdvice h low t advice ((numberedButterflyPosition h).symm u.val).2))
    (z : eval.Hidden v) (bits : (e : E) → BitString (M.width e)) :
    ownerVerdict (desc eBucket eBit bucketMachine) (desc eRelay eBit relayMachine) n
        (ownerPlan (ownerConsts h low t k w advice.length start) R seeds shift lits)
        (List.ofFn (rep.word z), recOf bits) = true ↔
      ∀ u : {u // place u = v}, (N).tensor u.val (eval.oldAssignment v z bits u) = 1 :=
  ownerVerdict_portPlan_iff hh hd cmp control alu advice cover start eBucket eRelay bucketMachine
    relayMachine bucket relay profile bucketReady relayReady dense rep _
    (ownerLeads_eq advice start (fun u => (owners u : ℕ)) Subtype.val seeds shift lits hlen
      hcursor hlane hlits) z bits

open Cslib.Circuits.Arithmetic.ParseTable CompressorClaims in
/-- **The terminal tensor counts the guesses accepted with the owner plan.**
`Recipe.tensor_eq_portRecipeCounts` with the owner leads at the original public constants, under
the hypotheses of `Recipe.ownerVerdict_ownerPlan_iff` on the seeds, shift and literal bits. -/
theorem tensor_eq_ownerPlanRecipeCounts {bucketTapes relayTapes : ℕ} {BQ RQ : Type}
    [Fintype BQ] [Fintype RQ] (eBucket : BQ ↪ ℕ) (eRelay : RQ ↪ ℕ)
    (bucketMachine : MultiTapeTM bucketTapes Bool BQ)
    (relayMachine : MultiTapeTM relayTapes Bool RQ)
    {bucketThreshold relayThreshold n size recordCap fieldGain digits padded : ℕ}
    (bucket : VerifiesHistoryBucket bucketThreshold bucketMachine)
    (relay : VerifiesOldRelay relayThreshold relayMachine)
    (profile : BorderBucketBounds n size h low t k w recordCap fieldGain)
    (bucketReady : bucketThreshold ≤ n) (relayReady : relayThreshold ≤ n)
    (dense : ∀ q : Fin advice.length, (advice[q]).1.val = q.val)
    (rep : Represents R eval v bank recOf
      (fun u bits => levelRec (paddedButterflyLevel hh d) u.val bits) order owners)
    (seeds : List (ℕ × List Bool)) (shift : List Bool) (lits : List (List Bool))
    (hlen : ∀ u, (owners u : ℕ) < seeds.length)
    (hcursor : ∀ u, (seeds.getD (owners u) (0, [])).1 = u.val.1.val)
    (hlane : ∀ u, laneXor (seeds.getD (owners u) (0, [])).2 shift = List.ofFn u.val.2)
    (hlits : ∀ u, u.val.1.val = 0 → lits.getD (owners u) [] = retainedBucketLiterals
      (Clock.bucketAdvice h low t advice ((numberedButterflyPosition h).symm u.val).2))
    (bits : (e : E) → BitString (M.width e)) (fits : R.hidden ≤ padded)
    (width : ∀ z j, eval.claim v bank z bits j < 2 ^ digits) :
    M.tensor v bits = ∑ c : Claim scalars digits,
      (Nat.card {g : BitString padded //
          recipeVerdict R (ownerVerdict (desc eBucket eBit bucketMachine)
            (desc eRelay eBit relayMachine) n
              (ownerPlan (ownerConsts h low t k w advice.length start) R seeds shift lits))
            padded (CompressorClaimRow.words c) (recOf bits) (List.ofFn g) = true} : K) *
        ∏ j, scalar j ^ (c j).val :=
  tensor_eq_portRecipeCounts hh hd cmp control alu advice cover start eBucket eRelay
    bucketMachine relayMachine bucket relay profile bucketReady relayReady dense rep _
    (ownerLeads_eq advice start (fun u => (owners u : ℕ)) Subtype.val seeds shift lits hlen
      hcursor hlane hlits) bits fits width

end Owners

end Recipe

namespace BinaryLane

open Recipe NativeOwnerSchedule PlacementTable.NativeBlock
open SixPartyLayout.NativeShrinkLookupBatch
open Cslib.WordRAM.RegisterTrace.Compiler Cslib.WordRAM.RegisterTrace.Compiler.Butterfly
open NativeRetainedOldFactors (retainedBucketLiterals)

/-! ### The shift bits of a terminal lane -/

/-- Prefixing zeros lists the zeros before the word. -/
theorem ofFn_append_zero {a b : ℕ} (s : BitString b) :
    List.ofFn (Fin.append (0 : BitString a) s) = List.replicate a false ++ List.ofFn s := by
  rw [List.ofFn_fin_append]
  exact congrArg (· ++ List.ofFn s) (List.ofFn_const a false)

/-- The input lane of a block history lists zeros before the lane. -/
theorem ofFn_historyLaneEmbed (port suffix : ℕ) :
    ∀ (js : List ℕ) (s : BitString (port + suffix)),
      List.ofFn (historyLaneEmbed port suffix js s) =
        List.replicate (laneBits port suffix js - (port + suffix)) false ++ List.ofFn s
  | [], s => by simp [historyLaneEmbed, laneBits]
  | j :: js, s => by
    have ih := ofFn_historyLaneEmbed port suffix js s
    have hlen := congrArg List.length ih
    simp only [List.length_ofFn, List.length_append, List.length_replicate] at hlen
    change List.ofFn (Fin.append 0 (Fin.append 0 (Fin.append 0
      (historyLaneEmbed port suffix js s)))) = _
    rw [ofFn_append_zero, ofFn_append_zero, ofFn_append_zero, ih]
    simp only [← List.append_assoc, List.replicate_append_replicate]
    congr 2
    simp only [laneBits]
    omega

namespace BlockTables

section Shift

variable {K D : Type} [Field K] [Fintype D] [DecidableEq D] (T : BlockTables K D)

omit [Field K] [DecidableEq D] in
/-- **The shift bits of a terminal lane**: the input lane `iterationLaneEmbed s` lists zeros
followed by the lane `s`. -/
theorem ofFn_iterationLaneEmbed (r : ℕ) :
    ∀ (depth : ℕ) (s : BitString r), List.ofFn (T.iterationLaneEmbed r depth s) =
      List.replicate (T.inputLanes r depth - r) false ++ List.ofFn s
  | 0, s => by simp [iterationLaneEmbed, inputLanes]
  | depth + 1, s => by
    have ih := ofFn_iterationLaneEmbed r depth s
    have hlen := congrArg List.length ih
    simp only [List.length_ofFn, List.length_append, List.length_replicate] at hlen
    have hist := ofFn_historyLaneEmbed T.port (T.inputLanes r depth) T.degrees
      (RefreshNumbering.refreshLaneEmbed T.port _ (T.iterationLaneEmbed r depth s))
    have hlen' := congrArg List.length hist
    simp only [List.length_ofFn, List.length_append, List.length_replicate] at hlen'
    change List.ofFn (historyLaneEmbed T.port (T.inputLanes r depth) T.degrees
      (RefreshNumbering.refreshLaneEmbed T.port _ (T.iterationLaneEmbed r depth s))) = _
    rw [hist]
    unfold RefreshNumbering.refreshLaneEmbed
    rw [ofFn_append_zero, ih]
    simp only [← List.append_assoc, List.replicate_append_replicate]
    congr 2
    change _ = laneBits T.port (T.inputLanes r depth) T.degrees - r
    omega

end Shift

/-! ### The owners of a decoded summand from the seeds -/

section Family

variable (base : StageOrders) {K D : Type} [Field K] [ScalarIndex K] [Fintype D] [DecidableEq D]
  {T : BlockTables K D} [IndexedTables T] (v : T.Valid) {r : ℕ}
variable {depth n : ℕ} {L : Level n T.degree (T.inputLanes r depth)} {N : L.Network K}
  {I : Type} {F : I → Level (T.outputBases depth n) T.degree r} {M : (i : I) → (F i).Network K}
  {paths : (i : I) → VertexIteration T r depth L (F i)}
  {dec : SelectionDecoder (T.IterationTape r depth n) I}
  (fixed : ∀ i, (paths i).MatchesGridWords T v N (M i) (dec.write i))

/-- The bundle of a decoded summand at a terminal position, in the lane orders. -/
noncomputable abbrev summandBundle (j : I) (x : NumberedPosition (T.outputBases depth n) r) :=
  (decodedSelection v fixed j).bundle (laneOrders base) _ (AddrOrder.original _) x
    (decodedBank v fixed j x)

/-- **The seed row of an orbit**: the row of the owner table of the base `b` at the value `l` of
the layout bits, with its lanes listed as raw bits. -/
noncomputable def orbitSeedBits (b : Fin (T.outputBases depth n)) (l : ℕ) :
    List (ℕ × List Bool) :=
  ownerSeedBits ((orbitOwnerTable base v fixed b).getD l [])

/-- **The seeds give the owners.** For every owner `u` of the bundle of a decoded summand at a
terminal position `x`, numbered `i` by the bundle, the `i`-th seed of the seed row of `x.1` at the
layout bits of the summand has the cursor of `u`, and the exclusive or of its lane base with the
shift bits of `x.2` lists the lane of `u`. -/
theorem owner_eq_orbitSeedBits (hd : T.IterationDecision v r depth L N I F M paths dec)
    (hN : ∀ s a, N.width (shiftNum (T.iterationLaneEmbed r depth s) a) = N.width a) (j : I)
    (x : Fin (T.outputBases depth n) × BitString r)
    (u : {u // (paths j).place u = x}) :
    let seeds := orbitSeedBits base v fixed x.1 (BitString.lsbValue (layoutBits (paths j).layouts))
    let i : ℕ := (summandBundle base v fixed j x).owners u
    i < seeds.length ∧ (seeds.getD i (0, [])).1 = (u.val.1 : ℕ) ∧
      laneXor (seeds.getD i (0, [])).2 (List.ofFn (T.iterationLaneEmbed r depth x.2)) =
        List.ofFn u.val.2 := by
  intro seeds i
  let o := (summandBundle base v fixed j x).owners u
  have hrow := length_orbitSeeds base v fixed hd hN j x
  have hi : i < ((orbitOwnerTable base v fixed x.1).getD
      (BitString.lsbValue (layoutBits (paths j).layouts)) []).length := hrow ▸ o.isLt
  have hseeds : i < seeds.length := by
    simp only [seeds, orbitSeedBits, ownerSeedBits, List.length_map]
    exact hi
  obtain ⟨h1, h2⟩ := owner_eq_orbitSeed base v fixed hd hN j x o
  simp only [o, Equiv.symm_apply_apply] at h1 h2
  have hget : seeds.getD i (0, []) =
      ((orbitSeed base v fixed x.1 (BitString.lsbValue (layoutBits (paths j).layouts)) i).1,
        List.ofFn (orbitSeed base v fixed x.1
          (BitString.lsbValue (layoutBits (paths j).layouts)) i).2) := by
    simp only [seeds, orbitSeedBits, ownerSeedBits, orbitSeed]
    rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hi),
      List.getD_eq_getElem _ _ hi, List.getElem_map]
  refine ⟨hseeds, ?_, ?_⟩
  · rw [hget]
    exact h1.symm
  · rw [hget, ← ofFn_add_eq_laneXor, ← h2]

/-- **The owner leads of the seed row are the port leads** of the owners of a decoded summand.
The leads are computed from the seed row of the base `x.1` at the layout bits of the summand, the
shift bits of the lane `x.2` and literal bits `lits`. Each owner `u` is identified with a numbered
butterfly position `pos u` with the same cursor and lane bits; at cursor zero its literal bits are
those of the advice slice of its lane. This discharges the lead hypothesis of
`Recipe.ownerVerdict_portPlan_iff` for the bundle of the summand. -/
theorem ownerLeads_eq_orbit {h low t k w : ℕ} (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w)))
    (start : RowAdjacency.Row 115 k) (hd : T.IterationDecision v r depth L N I F M paths dec)
    (hN : ∀ s a, N.width (shiftNum (T.iterationLaneEmbed r depth s) a) = N.width a) (j : I)
    (x : Fin (T.outputBases depth n) × BitString r) (lits : List (List Bool))
    (pos : {u // (paths j).place u = x} → NumberedPosition h h)
    (hpos : ∀ u, ((pos u).1 : ℕ) = u.val.1 ∧ List.ofFn (pos u).2 = List.ofFn u.val.2)
    (hlits : ∀ u, ((pos u).1 : ℕ) = 0 →
      lits.getD ((summandBundle base v fixed j x).owners u) [] = retainedBucketLiterals
        (Clock.bucketAdvice h low t advice ((numberedButterflyPosition h).symm (pos u)).2))
    (u : {u // (paths j).place u = x}) :
    (ownerLeads (ownerConsts h low t k w advice.length start)
        (orbitSeedBits base v fixed x.1 (BitString.lsbValue (layoutBits (paths j).layouts)))
        (List.ofFn (T.iterationLaneEmbed r depth x.2)) lits).getD
      ((summandBundle base v fixed j x).owners u) (false, []) =
      portLead h low t k w advice start (pos u) :=
  ownerLeads_eq advice start (fun u => ((summandBundle base v fixed j x).owners u : ℕ)) pos _ _
    lits (fun u => (owner_eq_orbitSeedBits base v fixed hd hN j x u).1)
    (fun u => (owner_eq_orbitSeedBits base v fixed hd hN j x u).2.1.trans (hpos u).1.symm)
    (fun u => (owner_eq_orbitSeedBits base v fixed hd hN j x u).2.2.trans (hpos u).2.symm)
    hlits u

end Family

end BlockTables

end BinaryLane

end Cslib.Circuits.Frontier.ShrinkPacking
