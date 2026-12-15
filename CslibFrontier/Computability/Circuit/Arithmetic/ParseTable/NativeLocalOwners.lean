/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeLocalRecipePolyTime
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeOldFactorDispatch
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeOldFactorDispatch

/-!
# The owner verdict of a local job

The old factors of a terminal position are checked by the fixed dispatcher `batchAccepts` of the
retained original factors. Each of its requests is a literal word followed by an expansion of
bits read from the local environment: every read bit is replaced by one of two fixed words. An
`OwnerTemplate` records this shape, and `ownerVerdict` runs the dispatcher on the requests of a
list of templates. It depends only on a public clock, the list of templates, and the hidden and
received bits of the local check.

## Main definitions

* `Recipe.OwnerTemplate`, `Recipe.OwnerTemplate.request`: a request with a literal lead and
  expanded source bits.
* `Recipe.ownerVerdict`: the dispatcher on the requests of a plan of templates.
* `Recipe.eOwnerTemplate`: the encoding of a template, its words framed.

## Main results

* `Recipe.computableInPolyTime_ownerVerdict`: the owner verdict is polynomial-time in the unary
  clock, the plan and the environment.
* `Recipe.computableInPolyTime_recipeVerdict_owner`: the recipe verdict with the owner verdict as
  its old factors is polynomial-time.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.Recipe

open Turing Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime Universal
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.NativeRetainedOldFactors
  (TaggedRequest batchAccepts batchEncoding)

/-- A request to the dispatcher of original factors: the tag selecting the bucket (`false`) or
relay (`true`) verifier, a literal lead, and source bits that are each expanded to the word `one`
or `zero`. -/
structure OwnerTemplate where
  /-- The dispatcher tag: `false` for the bucket verifier, `true` for the relay verifier. -/
  tag : Bool
  /-- The literal start of the request word. -/
  lead : List Bool
  /-- The source bits expanded after the lead. -/
  reads : List Src
  /-- The word written for a false source bit. -/
  zero : List Bool
  /-- The word written for a true source bit. -/
  one : List Bool
  deriving DecidableEq, Repr

/-- Expand a word bit by bit into the words `one` and `zero` of a template. -/
def OwnerTemplate.expand (o : OwnerTemplate) (bits : List Bool) : List Bool :=
  bits.flatMap fun b => if b then o.one else o.zero

/-- The request of a template in an environment: the lead followed by the expanded sources. -/
def OwnerTemplate.request (o : OwnerTemplate) (env : Env) : TaggedRequest :=
  (o.tag, o.lead ++ o.expand (Src.readAll env o.reads))

/-- The owner verdict: the fixed dispatcher with clock `clock ^ 20` on the requests of the plan,
in plan order. -/
def ownerVerdict (bucket relay : Desc) (clock : ℕ) (plan : List OwnerTemplate) (env : Env) :
    Bool :=
  batchAccepts bucket relay (clock ^ 20, plan.map (·.request env))

/-- Expanding with the words `[false]` and `[true]` returns the word. -/
theorem expand_singletons (lead : List Bool) (reads : List Src) (tag : Bool) (bits : List Bool) :
    OwnerTemplate.expand ⟨tag, lead, reads, [false], [true]⟩ bits = bits := by
  unfold OwnerTemplate.expand
  induction bits with
  | nil => rfl
  | cons b bits ih => cases b <;> simp [ih]

/-- Encoding of an owner template: its tag bit, then its lead, sources and the two expansion words
as framed words, the source indices in unary. -/
enc_structure eOwnerTemplate : OwnerTemplate where
  tag : encBool, lead : encBits, reads : (encList eSrc), zero : encBits, one : encBits

section PolyTime

variable {γ : Type} {encIn : γ ↪ List Bool}

private theorem bitsOfList {w : γ → List Bool}
    (hw : ComputableInPolyTime w encIn (encList encBool)) :
    ComputableInPolyTime w encIn encBits :=
  (bits_encList_polyTime encBool).2.comp hw

private theorem listOfBits {w : γ → List Bool} (hw : ComputableInPolyTime w encIn encBits) :
    ComputableInPolyTime w encIn (encList encBool) :=
  (bits_encList_polyTime encBool).1.comp hw

/-- The request of a computed template in a computed environment. -/
theorem OwnerTemplate.request_polyTime {o : γ → OwnerTemplate} {env : γ → Env}
    (ho : ComputableInPolyTime o encIn eOwnerTemplate)
    (henv : ComputableInPolyTime env encIn encEnv) :
    ComputableInPolyTime (fun x => (o x).request (env x)) encIn (encProd encBool encBits) := by
  unfold OwnerTemplate.request OwnerTemplate.expand
  have hread : ComputableInPolyTime (fun x => Src.readAll (env x) (o x).reads) encIn encBits :=
    Src.readAll_polyTime henv (eOwnerTemplate_reads_polyTime ho)
  have ho' := ho.comp (fst encIn encBool)
  have hbit : ComputableInPolyTime (fun p : γ × Bool => if p.2 then (o p.1).one else (o p.1).zero)
      (encProd encIn encBool) encBits :=
    ite' (snd encIn encBool) (eOwnerTemplate_one_polyTime ho')
      (eOwnerTemplate_zero_polyTime ho')
  have hexp := bitsOfList (flatMapWithInput (f := fun x b => if b then (o x).one else (o x).zero)
    (listOfBits hread) (listOfBits hbit))
  exact (eOwnerTemplate_tag_polyTime ho).prod (bitsAppend (eOwnerTemplate_lead_polyTime ho) hexp)

/-- **The owner verdict is polynomial-time** in the unary clock, the plan and the environment. -/
theorem computableInPolyTime_ownerVerdict (bucket relay : Desc) :
    ComputableInPolyTime
      (fun p : (ℕ × List OwnerTemplate) × Env => ownerVerdict bucket relay p.1.1 p.1.2 p.2)
      (encProd (encProd encUnary (encList eOwnerTemplate)) encEnv) encBool := by
  let enc := encProd (encProd encUnary (encList eOwnerTemplate)) encEnv
  have hclock : ComputableInPolyTime (fun p : (ℕ × List OwnerTemplate) × Env => p.1.1 ^ 20) enc
      encUnary := (unary_pow 20).comp (fst _ _).fst'
  have hplan : ComputableInPolyTime
      (fun p : (ℕ × List OwnerTemplate) × Env => p.1.2.map (·.request p.2))
      enc (encList (encProd encBool encBits)) := by
    refine mapWithInput (fst _ _).snd' ?_
    exact OwnerTemplate.request_polyTime (snd enc eOwnerTemplate)
      ((snd _ _).comp (fst enc eOwnerTemplate))
  exact (BinaryLane.NativeRetainedOldFactors.computableInPolyTime_batchAccepts bucket
    relay).comp (hclock.prod hplan)

/-- The owner verdict of a computed clock and plan, on a computed environment. -/
theorem ownerVerdict_polyTime (bucket relay : Desc) {clock : γ → ℕ}
    {plan : γ → List OwnerTemplate} {env : γ → Env}
    (hclock : ComputableInPolyTime clock encIn encUnary)
    (hplan : ComputableInPolyTime plan encIn (encList eOwnerTemplate))
    (henv : ComputableInPolyTime env encIn encEnv) :
    ComputableInPolyTime (fun x => ownerVerdict bucket relay (clock x) (plan x) (env x)) encIn
      encBool := by
  have h := (computableInPolyTime_ownerVerdict bucket relay).comp ((hclock.prod hplan).prod henv)
  exact h

end PolyTime

/-- **The recipe verdict with owner checks is polynomial-time** at a fixed padded width `cap`:
on a recipe with its claim words (binary) and received bits, the unary clock and the plan of owner
templates, paired with the guess. -/
theorem computableInPolyTime_recipeVerdict_owner (bucket relay : Desc) (cap : ℕ) :
    ComputableInPolyTime
      (fun p : ((LocalRecipe × List ℕ × List Bool) × (ℕ × List OwnerTemplate)) ×
          List Bool =>
        recipeVerdict p.1.1.1 (ownerVerdict bucket relay p.1.2.1 p.1.2.2) cap p.1.1.2.1
          p.1.1.2.2 p.2)
      (encProd (encProd (encProd eLocalRecipe (encProd (encList encNat) encBits))
        (encProd encUnary (encList eOwnerTemplate))) encBits) encBool := by
  let encJob := encProd eLocalRecipe (encProd (encList encNat) encBits)
  let encOwner := encProd encUnary (encList eOwnerTemplate)
  have hpair := fst (encProd encJob encOwner) encBits
  have hjob := hpair.fst'
  have howner := hpair.snd'
  have hword := snd (encProd encJob encOwner) encBits
  have hR := hjob.fst'
  have hrec := hjob.snd'.snd'
  refine recipeVerdict_polyTime hR (const cap) hjob.snd'.fst' hrec hword ?_
  exact ownerVerdict_polyTime bucket relay howner.fst' howner.snd'
    ((bitsTakeWithInput hword (LocalRecipe.hidden_polyTime hR)).prod hrec)

end Cslib.Circuits.Frontier.ShrinkPacking.Recipe
