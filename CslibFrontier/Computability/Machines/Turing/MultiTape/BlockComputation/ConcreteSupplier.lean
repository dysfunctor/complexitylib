/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.BlockComputation.GateReplyBounds
public import CslibFrontier.Computability.Machines.Turing.MultiTape.BlockComputation.NodeReply
public import CslibFrontier.Computability.TreeEval.Ary.Packed.RawControllerQuery
import CslibFrontier.Tactic.Space

/-!
# Concrete native requests for the uniform raw evaluator

Node requests return the existing paid node reply. Gate requests initialize the existing routed
gate-vector supplier on the same original input. Runtime alphabet and assignment capacity are
stored explicitly; initialization does not expand binary chunk-width metadata into an alphabet
or a vector. The existing gate-reply machine, answer and encoding serve both request kinds.
-/

public section

namespace Turing.MultiTapePTM.BlockComputation.ConcreteSupplier

open MultiTapeTM MultiTapeTM.ComputableInSpaceWithOutput Cslib.TreeEval.Ary.Packed
open scoped ImplicitPath InitialVector NodeReply QueryGate QueryReplay.Interpolation
  QueryReplay.GateVector QueryReplay.GateReply RawController RawController.Query

variable {k s : ℕ} {Q : Type}

/-- Input length, block width, schedule, horizon, chunk width, alphabet and paid capacity. -/
structure Context where
  /-- Original input length. -/
  inputLength : ℕ
  /-- Simulation block width. -/
  blockWidth : ℕ
  /-- Enumerated schedule number. -/
  schedule : ℕ
  /-- Interval horizon (implicit block-tree depth). -/
  horizon : ℕ
  /-- Number of bits in a packed chunk. -/
  chunkWidth : ℕ
  /-- Packed chunk alphabet cardinality. -/
  alphabet : ℕ
  /-- Paid assignment capacity. -/
  limit : ℕ
  deriving @[expose] DecidableEq

/-- The raw evaluator's actual request, including its runtime field/arity/count header. -/
abbrev Args := RawController.Query.RequestArgs Context

/-- Binary encoding of `(inputLength, (blockWidth, (schedule, (horizon, (chunkWidth,
(alphabet, limit))))))`: seven explicitly retained framed binary metadata registers (`encNat`). -/
enc_structure encContext : Context where
  inputLength : encNat, blockWidth : encNat, schedule : encNat, horizon : encNat,
  chunkWidth : encNat, alphabet : encNat, limit : encNat

/-- Reuse the raw evaluator's concrete request encoding. -/
@[expose] noncomputable def encArgs : Args ↪ List Bool :=
  RawController.Query.encRequestArgs encContext

/-- Pass the actual path and paid source-vector metadata to node classification. -/
@[expose] def nodeArgs (args : Args) : NodeReply.Args :=
  ⟨⟨args.reader.schedule, args.reader.horizon, args.need.path⟩,
    ⟨args.reader.limit, args.reader.chunkWidth, args.params.width⟩⟩

/-- Pass the actual stored point to routed interpolation, retaining the supplied alphabet. -/
@[expose] def gateArgs (args : Args) : QueryReplay.GateReply.Args :=
  ⟨⟨args.reader.schedule, args.reader.horizon, args.need.path⟩,
    ⟨⟨⟨args.reader.inputLength, args.reader.blockWidth, args.reader.schedule, 0,
      args.reader.chunkWidth, args.need.chunk, args.params.width * args.reader.chunkWidth⟩,
      ⟨args.params.modulus, args.reader.alphabet, args.params.fanIn * args.params.width⟩,
      args.need.point, args.reader.limit⟩, args.params.width⟩⟩

/-- Node replies are immediate; gate requests enter the existing concrete gate supplier. -/
@[expose] def start (M : MultiTapeTM k Bool Q) (e : Q ≃ Fin s) :
    Args → QueryReplay.GateReply.State k Q := fun args =>
  if args.need.tag = 0 then .inl (NodeReply.reply M e (nodeArgs args))
  else if args.need.tag = 1 then QueryReplay.GateReply.initial M e (gateArgs args)
  else .inl ⟨0, []⟩

/-- Node argument extraction is native in actual request storage. -/
theorem nodeArgs_inSpace : ComputableInSpaceWithOutput nodeArgs encArgs NodeReply.encArgs
    (fun a => (encArgs a).length) := by
  unfold encArgs
  space [nodeArgs]

/-- Gate argument extraction performs only binary products and retains the actual point. -/
theorem gateArgs_inSpace :
    ComputableInSpaceWithOutput gateArgs encArgs QueryReplay.GateReply.encArgs
    (fun a => (encArgs a).length) := by
  unfold encArgs
  space [gateArgs]

variable [Finite Q]

/-- Request dispatch and concrete supplier initialization use native linear local space. -/
theorem start_inSpace (M : MultiTapeTM k Bool Q) (e : Q ≃ Fin s) :
    ComputableInSpaceWithOutput (start M e) encArgs QueryReplay.GateReply.encState
      (fun a => (encArgs a).length) := by
  have := budget_comp_linear (NodeReply.reply_inSpace M e) nodeArgs_inSpace
  have := budget_comp_linear (QueryReplay.GateReply.initial_inSpace M e) gateArgs_inSpace
  unfold encArgs QueryReplay.GateReply.encState
  space [start]

end Turing.MultiTapePTM.BlockComputation.ConcreteSupplier
