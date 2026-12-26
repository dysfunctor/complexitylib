/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.BucketPortAccepts
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.LocalOwnerPlan

/-!
# The owner verdict of the port plan counts the terminal tensor

A local job checks the old factors of its terminal fiber with the owner verdict
(`Cslib.Circuits.Frontier.ShrinkPacking.Recipe.ownerVerdict`) of a plan of owner templates.
The port plan (`Cslib.Circuits.Frontier.ShrinkPacking.Recipe.portPlan`) sends each owner a
literal lead followed by its old output. When the received bits of the old stage are those of
the padded butterfly level, the old output of an owner is its four ports side by side
(`Cslib.Circuits.Frontier.ShrinkPacking.Recipe.levelRec_paddedButterfly`), so the plan needs only
one public lead per owner, `Cslib.Circuits.Frontier.ShrinkPacking.Recipe.portLead`:

* at cursor zero the bucket lead
  (`Cslib.Circuits.Frontier.ShrinkPacking.Recipe.bucketLead`), for the bucket verifier
  (`Cslib.Circuits.Frontier.ShrinkPacking.Recipe.portBucket_accepts`);
* elsewhere the relay lead (`Cslib.Circuits.Frontier.ShrinkPacking.Recipe.relayLead`) with the
  private word width `2 * w + 16`, for the relay verifier
  (`Cslib.Circuits.Frontier.ShrinkPacking.Recipe.portRelay_accepts`).

On the border grid, the owner verdict of this plan therefore accepts exactly when every old
factor of the fiber is one. With the halting terminal test every old factor is `0` or `1`
(`Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Clock.tensor_haltOne`), so their product is the
indicator of this event, and the terminal tensor is the claim-weighted count of the guesses that
the recipe verdict accepts with this owner verdict
(`Cslib.Circuits.Frontier.ShrinkPacking.Recipe.tensor_eq_recipeCounts`).

## Main definitions

* `Cslib.Circuits.Frontier.ShrinkPacking.Recipe.portLead`: the tagged lead of the owner at a
  position.

## Main results

* `Cslib.Circuits.Frontier.ShrinkPacking.Recipe.tensor_eq_portRecipeCounts`: the terminal tensor
  is the claim-weighted count of the guesses accepted with the owner verdict of the port plan.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  §14.3, proof of Theorem 14.1(2), “Checking the private counts” (p. 62)]
  [OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.Recipe

open Cslib.WordRAM Cslib.WordRAM.RegisterTrace Cslib.WordRAM.RegisterTrace.Compiler
open Butterfly Butterfly.Clock Butterfly.Layers SlotDirection BinaryLane
open Butterfly.PhysicalBucket (inputPortSize)
open Cslib.Circuits.Arithmetic.ParseTable.RecordWords.NativeLinked (program BorderBucketBounds)
open Turing Turing.MultiTapeTM Universal

/-- The tagged lead of the owner at a numbered position: at cursor zero the bucket lead
`bucketLead`, for the bucket verifier; elsewhere the relay lead `relayLead` at the row bus `115`
with the private word width `2 * w + 16`, for the relay verifier. -/
@[expose] noncomputable def portLead (h low t k w : ℕ)
    (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w))) (start : PublicWiring.Row 115 k)
    (u : NumberedPosition h h) : Bool × List Bool :=
  if u.1.val = 0 then
    (false, bucketLead h low t k w advice start ((numberedButterflyPosition h).symm u))
  else (true, relayLead h low 115 k w ((numberedButterflyPosition h).symm u) (2 * w + 16))

/-- A product of factors that are each `0` or `1` is the indicator that all of them are `1`. -/
private theorem prod_eq_ite_of_zero_or_one {ι K : Type*} [Fintype ι] [CommSemiring K]
    (f : ι → K) (hf : ∀ i, f i = 0 ∨ f i = 1) :
    ∏ i, f i = @ite K (∀ i, f i = 1) (Classical.propDecidable _) 1 0 := by
  classical
  convert Fintype.prod_boole (p := fun i => f i = 1) (M₀ := K) using 2 with i
  rcases hf i with h | h <;> simp [h]

variable {h d low t k w : ℕ} {K : Type} [CommSemiring K]
  (hh : 2 ≤ h) (hd : 2 ≤ d)
  (cmp : RowAdjacency.Family) (control : PublicControl.Family) (alu : ExactArithmetic.Family)
  (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w)))
  (cover : advice.length + t ≤ 2 ^ (h + low))
  (start : PublicWiring.Row 115 k)

local notation "P" => program.map Jobs.Instruction.native

/-- The physical clock of the linked program with the halting terminal test, on the padded
numbered level. -/
local notation "N" => paddedButterflyNetwork hh hd
  (ordinalEquiv h low (tickWidth 115 k w + memoryWidth h low w))
  (Neighbors.mask (physicalSchedule h low 115 k w)) (fun _ _ => true)
  (FreeInput.localFactor (physicalSchedule h low 115 k w)
    (physicalRows (literals h low t advice) (Eq.le (length_literals advice cover)) start)
    (lastWeight (List.length (literals h low t advice)) (length_literals advice cover) start
      (fun x => (BucketTerminal.haltOne x : K)))
    (physicalFinish (t := t) (List.length (literals h low t advice)) cmp control alu P start))

/-- With the halting terminal test, every factor of the padded clock is `0` or `1`. -/
private theorem tensor_zero_or_one (u : NumberedPosition h h)
    (words : (a : BinaryLane.Arc h d h) →
      BitString (paddedButterflyWidth (inputPortSize h low 115 k w) a)) :
    (N).tensor u words = 0 ∨ (N).tensor u words = 1 := by
  obtain ⟨bit, -, hK⟩ := tensor_haltOne (R := K) (literals h low t advice)
    (length_literals advice cover) cmp control alu P start ((numberedButterflyPosition h).symm u)
    (readPaddedButterflyBits hd (ordinalEquiv h low _) words)
  change (physicalNetwork (literals h low t advice) (length_literals advice cover) cmp control
    alu P start (fun x => (BucketTerminal.haltOne x : K))).tensor _ _ = 0 ∨
    (physicalNetwork (literals h low t advice) (length_literals advice cover) cmp control
      alu P start (fun x => (BucketTerminal.haltOne x : K))).tensor _ _ = 1
  rw [hK]
  cases bit <;> simp

variable {W E : Type} {src dst : E → W} {M : WidthNetwork src dst K}
  {place : NumberedPosition h h → W} {A : W → Type}
  {eval : PreparedContraction (paddedButterflyNetwork hh hd
    (ordinalEquiv h low (tickWidth 115 k w + memoryWidth h low w))
    (Neighbors.mask (physicalSchedule h low 115 k w)) (fun _ _ => true)
    (FreeInput.localFactor (physicalSchedule h low 115 k w)
      (physicalRows (literals h low t advice) (length_literals advice cover).le start)
      (lastWeight (literals h low t advice).length (length_literals advice cover) start
        (fun x => (BucketTerminal.haltOne x : K)))
      (physicalFinish (t := t) (literals h low t advice).length cmp control alu P start)))
    M place A}
  {v : W} {R : LocalRecipe} {scalars : ℕ} {scalar : Fin scalars → K}
  {bank : eval.ScalarBank v scalar} {recOf : ((e : E) → BitString (M.width e)) → List Bool}
  {order : A v ≃ Fin R.fields.length} {owners : {u // place u = v} ≃ Fin R.oldOut.length}

/-- **The template of an owner checks its old factor.** For a recipe representing the prepared
contraction with received bits `levelRec`, on the border grid, the request of the port template
of an owner with its lead `portLead` accepts exactly when the old factor of the owner is one. -/
private theorem portTemplate_accepts [Nontrivial K] {bucketTapes relayTapes : ℕ} {BQ RQ : Type}
    [Fintype BQ] [Fintype RQ] (eBucket : BQ ↪ ℕ) (eRelay : RQ ↪ ℕ)
    {bucketMachine : MultiTapeTM bucketTapes Bool BQ}
    {relayMachine : MultiTapeTM relayTapes Bool RQ} {bucketThreshold relayThreshold n : ℕ}
    (bucket : VerifiesOldBucket bucketThreshold bucketMachine)
    (relay : VerifiesOldRelay relayThreshold relayMachine)
    (profile : BorderBucketBounds n h low k w)
    (bucketReady : bucketThreshold ≤ n) (relayReady : relayThreshold ≤ n)
    (dense : ∀ q : Fin advice.length, (advice[q]).1.val = q.val)
    (rep : Represents R eval v bank recOf
      (fun u bits => levelRec (paddedButterflyLevel hh d) u.val bits) order owners)
    (z : eval.Hidden v) (bits : (e : E) → BitString (M.width e)) (u : {u // place u = v}) :
    requestAccepts (desc eBucket eBit bucketMachine) (desc eRelay eBit relayMachine) (n ^ 20)
        ((portTemplate (portLead h low t k w advice start u.val) R.oldOut[owners u]).request
          (List.ofFn (rep.word z), recOf bits)) = true ↔
      (N).tensor u.val (eval.oldAssignment v z bits u) = 1 := by
  let pos := (numberedButterflyPosition h).symm u.val
  have back : numberedButterflyPosition h pos = u.val := Equiv.apply_symm_apply _ _
  have tape : Src.readAll (List.ofFn (rep.word z), recOf bits) R.oldOut[owners u] =
      List.ofFn (BitString.blocksEquiv.symm
        (paddedPorts hd (eval.oldAssignment v z bits u) pos)) := by
    rw [← rep.old z bits u, ← back]
    exact levelRec_paddedButterfly hh hd (D := inputPortSize h low 115 k w) _ pos
  unfold portLead
  by_cases cursor : u.val.1.val = 0
  · rw [ite_eq_left cursor]
    change requestAccepts _ _ _ (false, _ ++ OwnerTemplate.expand
      ⟨false, _, R.oldOut[owners u], [false], [true]⟩ (Src.readAll _ R.oldOut[owners u])) =
        true ↔ _
    rw [OwnerTemplate.expand_singletons, tape]
    have key := portBucket_accepts (K := K) eBucket bucket (desc eRelay eBit relayMachine) hh hd
      cmp control alu advice cover dense start pos cursor (eval.oldAssignment v z bits u) profile
      bucketReady
    rwa [back] at key
  · rw [ite_eq_right cursor]
    change requestAccepts _ _ _ (true, _ ++ (Src.readAll _ R.oldOut[owners u]).flatMap
      fun b => if b then delimit (encNat 1) else delimit (encNat 0)) = true ↔ _
    rw [tape]
    have geometry := profile.geometry
    have room :
        Fits (2 * w + 16) (relayBase + 4 * inputPortSize h low 115 k w + 2 * (h + low)) := by
      apply Fits.mono (w := w + 5) _ (by omega)
      change 26 + 4 * inputPortSize h low 115 k w + 2 * (h + low) < 2 ^ (w + 5)
      change 8 * inputPortSize h low 115 k w + 2 * (h + low) < 2 ^ w at geometry
      rw [pow_add]
      omega
    have key := portRelay_accepts eRelay relay (desc eBucket eBit bucketMachine) hh hd
      (literals h low t advice) (length_literals advice cover) cmp control alu P start
      (fun x => (BucketTerminal.haltOne x : K)) pos cursor (eval.oldAssignment v z bits u)
      relayReady room (by have := profile.ticks; omega) (by have := profile.wordWidth; omega)
    rwa [back] at key

/-- **The owner verdict of the port plan checks the old factors.** With the lead `portLead` of
each owner in owner order, the owner verdict of `portPlan` on a represented hidden choice accepts
exactly when every old factor of the terminal fiber is one. -/
private theorem ownerVerdict_portPlan_iff [Nontrivial K] {bucketTapes relayTapes : ℕ}
    {BQ RQ : Type} [Fintype BQ] [Fintype RQ] (eBucket : BQ ↪ ℕ) (eRelay : RQ ↪ ℕ)
    {bucketMachine : MultiTapeTM bucketTapes Bool BQ}
    {relayMachine : MultiTapeTM relayTapes Bool RQ} {bucketThreshold relayThreshold n : ℕ}
    (bucket : VerifiesOldBucket bucketThreshold bucketMachine)
    (relay : VerifiesOldRelay relayThreshold relayMachine)
    (profile : BorderBucketBounds n h low k w)
    (bucketReady : bucketThreshold ≤ n) (relayReady : relayThreshold ≤ n)
    (dense : ∀ q : Fin advice.length, (advice[q]).1.val = q.val)
    (rep : Represents R eval v bank recOf
      (fun u bits => levelRec (paddedButterflyLevel hh d) u.val bits) order owners)
    {leads : List (Bool × List Bool)}
    (hleads : ∀ u, leads.getD (owners u) (false, []) = portLead h low t k w advice start u.val)
    (z : eval.Hidden v) (bits : (e : E) → BitString (M.width e)) :
    ownerVerdict (desc eBucket eBit bucketMachine) (desc eRelay eBit relayMachine) n
        (portPlan leads R) (List.ofFn (rep.word z), recOf bits) = true ↔
      ∀ u : {u // place u = v}, (N).tensor u.val (eval.oldAssignment v z bits u) = 1 := by
  have point (u : {u // place u = v}) := hleads u ▸ portTemplate_accepts hh hd cmp control alu
    advice cover start eBucket eRelay bucket relay profile bucketReady relayReady dense rep z bits u
  rw [ownerVerdict, portPlan, List.map_ofFn, List.all_eq_true]
  refine ⟨fun all u => (point u).mp (all _ (List.mem_ofFn.mpr ⟨owners u, rfl⟩)),
    fun all _ hm => ?_⟩
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hm
  simpa only [Function.comp_apply, Equiv.apply_symm_apply] using (point (owners.symm i)).mpr (all _)

open Cslib.Circuits.Arithmetic.ParseTable CompressorClaims in
/-- **The terminal tensor counts the guesses accepted with the port owner checks.** Let a recipe
represent the prepared contraction of the padded physical clock, with the halting terminal test
and received bits `levelRec`. Let the bucket and relay machines evaluate the old factors from
their thresholds on, let the advice rows be numbered in order, let the border grid
`BorderBucketBounds` hold at `n` above both thresholds, and let `leads` give every owner its lead
`portLead`. Then the terminal tensor is the claim-weighted sum of the numbers of padded guesses
that `recipeVerdict` accepts with the owner verdict of the port plan of `leads`. This holds over
every commutative semiring. -/
theorem tensor_eq_portRecipeCounts {bucketTapes relayTapes : ℕ} {BQ RQ : Type}
    [Fintype BQ] [Fintype RQ] (eBucket : BQ ↪ ℕ) (eRelay : RQ ↪ ℕ)
    {bucketMachine : MultiTapeTM bucketTapes Bool BQ}
    {relayMachine : MultiTapeTM relayTapes Bool RQ}
    {bucketThreshold relayThreshold n digits padded : ℕ}
    (bucket : VerifiesOldBucket bucketThreshold bucketMachine)
    (relay : VerifiesOldRelay relayThreshold relayMachine)
    (profile : BorderBucketBounds n h low k w)
    (bucketReady : bucketThreshold ≤ n) (relayReady : relayThreshold ≤ n)
    (dense : ∀ q : Fin advice.length, (advice[q]).1.val = q.val)
    (rep : Represents R eval v bank recOf
      (fun u bits => levelRec (paddedButterflyLevel hh d) u.val bits) order owners)
    {leads : List (Bool × List Bool)}
    (hleads : ∀ u, leads.getD (owners u) (false, []) = portLead h low t k w advice start u.val)
    (bits : (e : E) → BitString (M.width e)) (fits : R.hidden ≤ padded)
    (width : ∀ z j, eval.claim v bank z bits j < 2 ^ digits) :
    M.tensor v bits = ∑ c : Claim scalars digits,
      (Nat.card {g : BitString padded //
          recipeVerdict R (ownerVerdict (desc eBucket eBit bucketMachine)
            (desc eRelay eBit relayMachine) n (portPlan leads R)) padded
            (CompressorClaimRow.words c) (recOf bits) (List.ofFn g) = true} : K) *
        ∏ j, scalar j ^ (c j).val := by
  rcases subsingleton_or_nontrivial K with _ | _
  · exact Subsingleton.elim _ _
  refine tensor_eq_recipeCounts rep bits
    (fun z => ∀ u : {u // place u = v}, (N).tensor u.val (eval.oldAssignment v z bits u) = 1)
    _ (ownerVerdict_portPlan_iff hh hd cmp control alu advice cover start eBucket eRelay bucket
      relay profile bucketReady relayReady dense rep hleads · bits) fits width fun z => ?_
  let := Fintype.ofFinite {u // place u = v}
  exact prod_eq_ite_of_zero_or_one _ fun u =>
    tensor_zero_or_one hh hd cmp control alu advice cover start u.val _

end Cslib.Circuits.Frontier.ShrinkPacking.Recipe
