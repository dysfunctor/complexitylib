/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.InputCursor
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Machine
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Quantitative
import CslibFrontier.Tactic.Space

/-!
# The cached state of a physical-input universal transition

Between rounds one work word holds the machine description, the simulated configuration with a
constant placeholder for the physical head, and the preceding movement. The live observation
replaces the placeholder with its actual left-end marker before `stepWith` runs.
-/

@[expose] public section

namespace Turing.MultiTapeTM.Universal.InputCursor

/-- The persistent work word of the physical interpreter. -/
structure Cache where
  /-- Machine being interpreted. -/
  desc : Desc
  /-- Simulated state and work tapes, with a placeholder input position. -/
  cfg : SCfg
  /-- The pending physical head movement. -/
  move : SignType

/-- Cached description, local configuration, and pending movement, with standard field framing. -/
enc_structure eCache : Cache where desc : eDesc, cfg : eCfg, move : encSign

/-- The cache frame awaiting its input observation. -/
abbrev eStored := encDelimited eCache

/-- A raw sample tagged false at ordinary input positions and true at the simulated left blank. -/
abbrev Observation := Option ℕ ⊕ Option ℕ

/-- The left-blank tag followed directly by the capped optional unary symbol. -/
abbrev eObservation := encSum eSym eSym

/-- The transition request consists of the cached frame followed by the observation. -/
structure Request where
  /-- Cached machine description, local configuration, and pending movement. -/
  cache : Cache
  /-- Live physical input observation. -/
  observation : Observation

/-- The assembled input of one transition: `(cache, observation)` in field order as
`encProd eCache eObservation` (delimited cache, one left-end bit, then the optional unary token). -/
enc_structure eRequest : Request where
  cache : eCache,
  observation : eObservation

/-- Replace the local head field by zero. -/
def resetHead (c : SCfg) : SCfg := {c with inputPos := 0}

/-- The stored initial configuration does not keep the physical input coordinate. -/
def initCache (d : Desc) : Cache := ⟨d, resetHead (init d), 0⟩

/-- Restore the marker from the physical probe and replace its dummy left-end token by blank. -/
def requestCtx (r : Request) : WCtx :=
  ((r.cache.desc, {r.cache.cfg with inputPos := if r.observation.isLeft then 1 else 0}),
    r.observation.getLeft?.getD none)

/-- Execute a local transition, retain its next state and work tapes, and record the movement
requested by the change of the local marker field. -/
def update (r : Request) : Cache :=
  let ctx := requestCtx r
  let next := (stepWith ctx.desc ctx.cfg ctx.sym).1
  ⟨ctx.desc, resetHead next, markerMove ctx.cfg.inputPos next.inputPos⟩

/-- The stream of delimited unary output words emitted by the partial universal machine. -/
def emit (r : Request) : List Bool :=
  let ctx := requestCtx r
  (stepWith ctx.desc ctx.cfg ctx.sym).2.elim [] fun n => delimit (encUnary n)

open ComputableInSpaceWithOutput

private theorem resetHead_space :
    ComputableInSpaceWithOutput resetHead eCfg eCfg fun c => (eCfg c).length := by
  space [resetHead]

private theorem store_cache {α : Type} {enc : α ↪ List Bool} {S : α → ℕ} {f : α → Cache}
    (hf : ComputableInSpaceWithOutput f enc eCache S) :
      ComputableInSpaceWithOutput f enc eStored S :=
  budget_comp_linear (g := id) (of_inO (.of_linear (ComputableInDegree.of_delimit (f := id)
    (encIn := eCache) (encMid := eStored) fun _ => rfl))) hf

/-- Initializing the cached frame from the raw description takes linear work space. -/
theorem initCache_space : ComputableInSpaceWithOutput initCache eDesc eStored fun d =>
    (eDesc d).length :=
  store_cache <| by
    have := (of_inO init_inO).weaken linear_succ
    have := resetHead_space
    space [initCache]

private theorem unpack_cache : ComputableInSpaceWithOutput id eStored eCache fun c =>
    (eStored c).length :=
  of_inO (.of_linear (ComputableInDegree.of_undelimit (f := id) fun _ => by simp))

/-- The reader capacity is one more than the description length, on a unary work tape. -/
theorem capacity_space :
    ComputableInSpaceWithOutput (fun c : Cache => descLen c.desc + 1) eStored encUnary
      fun c => (eStored c).length := by
  have hd := eCache_desc_budget unpack_cache
  have hl := budget_comp_linear (of_inO (ComputableInOWithOutput.lengthUnary.comp_enc eDesc)) hd
  exact budget_comp_linear (of_inO ComputableInOWithOutput.unarySucc') hl

/-- Recover the pending physical direction from a stored cache. -/
theorem move_space : ComputableInSpaceWithOutput Cache.move eStored encSign fun c =>
    (eStored c).length :=
  eCache_move_budget unpack_cache

/-- The loop runs precisely while the source control state is present. -/
theorem continue_space :
    ComputableInSpaceWithOutput (fun c : Cache => c.cfg.state.isSome) eStored encBool
      fun c => (eStored c).length :=
  budget_optionIsSome (eCfg_state_budget (eCache_cfg_budget unpack_cache))

private theorem ctx_space :
    ComputableInSpaceWithOutput requestCtx eRequest eWCtx fun r => (eRequest r).length := by
  have := of_inO (ComputableInOWithOutput.isLeft_deg eSym eSym).inO_one
  have := of_inO (ComputableInOWithOutput.getLeft? eSym eSym)
  space [requestCtx]

private theorem result_space :
    ComputableInSpaceWithOutput (fun r : Request =>
      stepWith (requestCtx r).desc (requestCtx r).cfg (requestCtx r).sym)
      eRequest (encProd eCfg eSym) fun r => (eRequest r).length :=
  budget_comp_linear (of_inO stepWith_inO) ctx_space

/-- Updating the state and pending movement takes linear space in the request word. -/
theorem update_space :
    ComputableInSpaceWithOutput update eRequest eStored fun r => (eRequest r).length :=
  store_cache <| by
    have := ctx_space
    have := result_space
    have := resetHead_space
    space [update, markerMove]

/-- Emitting the optional result as a framed unary token takes linear work space. -/
theorem emit_space : ComputableInSpaceWithOutput emit eRequest encBits fun r =>
    (eRequest r).length := by
  have ho := result_space.snd'
  have hframe := budget_comp_linear (of_inO (.of_linear (ComputableInDegree.of_delimit
    (f := fun n => delimit (encUnary n)) (encIn := encUnary) (encMid := encBits) fun _ => rfl)))
    (budget_optionGetD 0 ho)
  exact (budget_ite (budget_optionIsSome ho) hframe (budget_const (encB := encBits) [])).of_enc_eq
    (g := emit) fun r => by
      dsimp only [emit]
      cases (stepWith (requestCtx r).desc (requestCtx r).cfg (requestCtx r).sym).2 <;> rfl

end Turing.MultiTapeTM.Universal.InputCursor
