/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryRefreshTapeLift

/-!
# The actual refresh maps of a prepared history

Each refresh occurrence retains its physical port, selected table, exact
literal records and selected scalar labels. The placement of earlier
occurrences in the full map enumeration follows the same fiber that owns
their intermediate tensor in the chosen weighted history.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.RefreshNumbering

open PartyTensor PortRefresh RotationMap Compressor

variable {K D : Type} [Field K] {p degree : ℕ}
  (graph : RotationMap (Fin (2 ^ p)) D)

/-- One selected native port of a graph whose restored degree is fixed. -/
structure NativeSite where
  /-- The number of bases before incorporating the port bits. -/
  bases : ℕ
  /-- The residual lane after incorporating the port bits. -/
  suffix : ℕ
  /-- The number of unused restored slots. -/
  pad : ℕ
  /-- The numbered level immediately before refresh. -/
  level : Level bases (2 ^ p) (p + suffix)
  /-- The actual incoming tensor network of the chosen summand. -/
  network : level.Network K
  /-- The port graph has at least two positions. -/
  ports : 2 ≤ 2 ^ p
  /-- Every port neighbor differs from its source. -/
  loopless : ∀ v i, graph.neighbor v i ≠ v
  /-- The numbering of restored slots including any padding. -/
  slots : Slot D pad ≃ Fin degree
  /-- The actual selected term of the port expansion. -/
  term : (plan level network).PortTerm (G := graph) (K := K)
  /-- The numbered position of this local map. -/
  position : NumberedPosition (bases * 2 ^ p) suffix

namespace NativeSite

variable {graph} (site : NativeSite (K := K) (degree := degree) graph)

/-- The exact hidden half-wires of this port. -/
abbrev Hidden := HiddenArguments (N := site.network) (hn := site.ports)
  (nl := site.loopless) (slots := site.slots) site.position

/-- The outgoing assignment of the same selected port term. -/
abbrev Assignment := (e : Arc (site.bases * 2 ^ p) degree site.suffix) →
  BitString
    ((termNetwork site.level site.network site.ports site.loopless site.slots site.term).width e)

/-- Its actual installed native table and copy count. -/
abbrev template := nativeTemplate (hn := site.ports) (nl := site.loopless) (slots := site.slots)
  site.term site.position

/-- The algebraic port at this numbered position. -/
abbrev node := physicalNode (L := site.level) (ports := graph) (hn := site.ports)
  (nl := site.loopless) (slots := site.slots) site.position

/-- The scalar indices selected by the native table on its own literal arguments. -/
def selected (h : site.Hidden) (bits : site.Assignment) :
    Option (Fin site.template.parameters.copies → site.template.parameters.Parameter) :=
  site.template.select site.node.2
    (nativeDemand (hn := site.ports) (nl := site.loopless) (slots := site.slots)
      site.term site.position h bits)
    (nativeArcBits (hn := site.ports) (nl := site.loopless) (slots := site.slots)
      site.term site.position bits)

end NativeSite

variable {graph} {V E W F : Type} [Finite V] {src dst : E → V} {src' dst' : F → W}
  {N : WidthNetwork src dst K} {M : WidthNetwork src' dst' K}
  {place : V → W} {Address : W → Type} (eval : PreparedContraction N M place Address)
  (v : W) (h : eval.Hidden v) (bits : (e : F) → BitString (M.width e)) (m : eval.Map v)

/-- The full prepared occurrence still uses the original port and scalar alphabet. -/
structure Occurrence where
  /-- The original numbered refresh port and table. -/
  site : NativeSite (K := K) (degree := degree) graph
  /-- The actual local hidden words in the recursive assignment. -/
  hidden : site.Hidden
  /-- The actual incident network assignment. -/
  assignment : site.Assignment
  /-- The exact physical argument addresses in the current prepared history. -/
  tape : TapePort site.term site.position hidden assignment eval v h bits
  /-- The map itself is recorded at this port's map address. -/
  mapAddress : eval.mapAddress v m = tape.key .localMap
  /-- The complete local scalar alphabet and copy count are unchanged. -/
  parameters : eval.mapParameters v m = site.template.parameters
  /-- The actual selected labels are exactly those of the selected native table. -/
  selected : cast (congrArg (fun P : LocalMapParameters K => Option (Fin P.copies → P.Parameter))
    parameters) (eval.selectParameters v h bits m) = site.selected hidden assignment

/-- The geometrically enumerated refresh origins inject into the exact map occurrences. -/
structure Coverage {old : RecordFamily V} {new : RecordFamily W}
    (eval : PreparedContraction N M place new.Address) (transfer : RecordTransfer old new place)
    (origins : W → Type) where
  /-- Every origin selects its own map occurrence at the terminal position. -/
  map : ∀ v, origins v ↪ eval.Map v
  /-- Its original values and selected table are available for each fixed hidden assignment. -/
  occurrence : ∀ v h bits (a : origins v),
    Occurrence (degree := degree) (graph := graph) eval v h bits (map v a)
  /-- Each argument address was created by a refresh within this part of the history. -/
  fresh : ∀ v h bits (a : origins v) key,
    transfer.recover v ((occurrence v h bits a).tape.key key) = none

namespace Coverage

/-- An evaluator with no physical refresh stages has an empty refresh origin family. -/
def empty {old : RecordFamily V} {new : RecordFamily W}
    (eval : PreparedContraction N M place new.Address) (transfer : RecordTransfer old new place) :
    Coverage (degree := degree) (graph := graph) eval transfer (fun _ => Empty) where
  map _ := ⟨Empty.elim, by intro a; exact a.elim⟩
  occurrence _ _ _ a := a.elim
  fresh _ _ _ a := a.elim

/-- Reindex physical refresh origins while keeping every addressed occurrence. -/
def reindex {old : RecordFamily V} {new : RecordFamily W}
    {eval : PreparedContraction N M place new.Address} {transfer : RecordTransfer old new place}
    {A B : W → Type} (cover : Coverage (degree := degree) (graph := graph) eval transfer B)
    (origin : ∀ v, A v ↪ B v) : Coverage (degree := degree) (graph := graph) eval transfer A where
  map v := (origin v).trans (cover.map v)
  occurrence v h bits a := cover.occurrence v h bits (origin v a)
  fresh v h bits a := cover.fresh v h bits (origin v a)

/-- Combine the exact port origins using the same intermediate owner fiber as `append`. -/
def append [Finite W] {X J : Type} {src₂ dst₂ : J → X} {T : WidthNetwork src₂ dst₂ K}
    {next : W → X} {old : RecordFamily V} {middle : RecordFamily W} {new : RecordFamily X}
    {earlier : PreparedContraction N M place middle.Address}
    {later : PreparedContraction M T next new.Address}
    {moveBefore : RecordTransfer old middle place} {moveAfter : RecordTransfer middle new next}
    {A : W → Type} {B : X → Type}
    (before : Coverage (degree := degree) (graph := graph) earlier moveBefore A)
    (after : Coverage (degree := degree) (graph := graph) later moveAfter B) :
    Coverage (degree := degree) (graph := graph)
      (earlier.append later moveAfter.embedAt moveAfter.recover) (moveBefore.append moveAfter)
      (fun z => B z ⊕ ((mid : {w // next w = z}) × A mid.val)) where
  map z := (after.map z).sumMap (.sigmaMap (.refl _) (fun mid => before.map mid.val))
  occurrence z h bits origin := by
    rcases origin with a | ⟨mid, a⟩
    · let atPort := after.occurrence z h.1 bits a
      refine ⟨atPort.site, atPort.hidden, atPort.assignment,
        TapePort.appendLater atPort.site.term atPort.site.position atPort.hidden atPort.assignment
          later z h.1 bits atPort.tape earlier moveAfter.embedAt moveAfter.recover h.2
          (after.fresh z h.1 bits a), ?_, ?_, ?_⟩
      · exact atPort.mapAddress
      · exact atPort.parameters
      · exact atPort.selected
    · let oldBits := later.oldAssignment z h.1 bits mid
      let atPort := before.occurrence mid.val (h.2 mid) oldBits a
      refine ⟨atPort.site, atPort.hidden, atPort.assignment,
        TapePort.appendTransfer atPort.site.term atPort.site.position atPort.hidden
          atPort.assignment earlier later z mid h.1 bits h.2 middle.finite moveAfter atPort.tape,
          ?_, ?_, ?_⟩
      · exact congrArg (moveAfter.embedAt z mid) atPort.mapAddress
      · exact atPort.parameters
      · exact atPort.selected
  fresh z h bits origin key := by
    rcases origin with a | ⟨mid, a⟩
    · simp only [RecordTransfer.append, TapePort.appendLater, after.fresh]
      rfl
    · simp only [RecordTransfer.append, TapePort.appendTransfer, TapePort.appendEarlier,
        RecordTransfer.recover_embedAt, Option.bind_some, before.fresh, Option.map_none]

end Coverage

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.RefreshNumbering
