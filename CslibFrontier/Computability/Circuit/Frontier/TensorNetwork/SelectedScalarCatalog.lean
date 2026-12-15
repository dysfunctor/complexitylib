/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BlockScalarCatalog
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryConeLocalityHaloIteration
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LocalScalarIndex

/-! # The fixed table catalog covers every selected compressor iteration -/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane

namespace BlockTables.ScalarCatalog

variable {K : Type} [Field K] {D : Type} [Fintype D] {B : BlockTables K D}

/-- Install only the fixed table entries as a numbering. -/
@[instance_reducible] noncomputable def numbering (C : B.ScalarCatalog) : ScalarIndex K :=
  letI : Nonempty (Fin C.size) := ⟨C.zero.choose⟩
  ⟨C.size, C.scalar, Function.invFun C.scalar, Function.leftInverse_invFun C.scalar.injective⟩

theorem indexedGrid (C : B.ScalarCatalog) :
    letI := C.numbering
    IndexedGrid B.grid := by
  let := C.numbering
  exact ⟨C.shrink⟩

end BlockTables.ScalarCatalog

open Geometry SixPartyLayout PortRefresh RotationMap
open NativeOwnerSchedule RefreshNumbering BlockTables

namespace NativeOwnerSchedule.SelectedShrinks

variable {K : Type} [ScalarIndex K] [Field K] {S : ShrinkGrid K} [IndexedGrid S]
  {port suffix : ℕ} {js : List ℕ} {n : ℕ}
  {A : Level n (2 ^ js.headD port) (laneBits port suffix js)}
  {F : Level (beforeRefresh js n) (2 ^ port) (port + suffix)}
  {hist : ShrinkVertexHistory port suffix js A F} {N : A.Network K}
  {M : F.Network K} {words : PayloadTape (guessRows port suffix js n)}
  (sel : SelectedShrinks S port suffix hist N M words)
  (old : RecordFamily (NumberedPosition n (laneBits port suffix js)))

theorem scalar_mem_index :
    ∀ v m a, ((sel.prepared old).mapParameters v m).scalar a ∈
      Set.range (ScalarIndex.scalar (K := K)) := by
  induction sel with
  | nil => intro v m; exact Empty.elim m
  | cons _ _ _ _ _ _ ih =>
    rintro v (m | ⟨u, m⟩) a
    · exact ih _ v m a
    · exact IndexedGrid.covers (S := S) _ a

/-- The common numbering restricted to the maps of a selected shrinking history. -/
noncomputable def indexBank (v : NumberedPosition (beforeRefresh js n) (port + suffix)) :
    (sel.prepared old).ScalarBank v ScalarIndex.scalar :=
  ScalarIndex.bankOfCovers (sel.scalar_mem_index old v)

end NativeOwnerSchedule.SelectedShrinks

variable {K D : Type} [Field K] [Fintype D] {B : BlockTables K D}
  (C : B.ScalarCatalog)

variable [DecidableEq D] {valid : B.Valid}

omit [DecidableEq D] in
private theorem covers_cast {V E W F : Type} [Finite V] {src dst : E → V}
    {src' dst' : F → W} {N : WidthNetwork src dst K} {M M' : WidthNetwork src' dst' K}
    {place : V → W} {Address : W → Type}
    {e : PreparedContraction N M place Address} {e' : PreparedContraction N M' place Address}
    (ho : M = M') (he : HEq e e')
    (hc : ∀ v m a, (e.mapParameters v m).scalar a ∈ Set.range C.scalar) :
    ∀ v m a, (e'.mapParameters v m).scalar a ∈ Set.range C.scalar := by
  subst M'
  exact eq_of_heq he ▸ hc

omit [DecidableEq D] in
private theorem refresh_covers {base : RefreshTie (Fin (2 ^ B.port)) → ℕ}
    (R : RefreshTable B.graph base K) (z : RefreshTie (Fin (2 ^ B.port)) → Fin (B.resolution + 1))
    (hb : base = fun i => B.power * (z i).val) (he : HEq R (B.table z)) :
    ∀ a : R.PortParameter, R.entry a.term a.port a.demand a.supply ∈ Set.range C.scalar := by
  subst base
  rw [eq_of_heq he]
  exact fun _ => C.refresh _ _ _ _ _

private theorem block_covers {n suffix : ℕ}
    {A : Level n B.degree (laneBits B.port suffix B.degrees)}
    {F : Level (B.nextBases n) B.degree suffix}
    {history : BlockVertexHistory B.graph valid.portOrder valid.loopless B.slots B.degrees A F}
    {input : A.Network K} {output : F.Network K}
    (choice : B.BlockSelection valid history input output)
    (shrinking : SelectedShrinks B.grid B.port suffix history.shrinking
      input choice.middle choice.tape)
    (old : RecordFamily (NumberedPosition n (laneBits B.port suffix B.degrees)))
    (hg : choice.FollowsFixedGrid B) :
    ∀ v m a, ((choice.prepared shrinking old).mapParameters v m).scalar a ∈ Set.range C.scalar := by
  cases history with
  | mk middle shrink restored =>
    cases restored
    refine covers_cast C (eq_of_heq choice.output).symm
      (BlockSelection.prepared_heq choice shrinking old) ?_
    rintro v (m | ⟨u, m⟩) a
    · obtain ⟨dir, _, hg⟩ := hg
      let L := RefreshNumbering.output middle B.graph valid.portOrder valid.loopless B.slots
      let x := (L.nodes.symm v).1
      exact refresh_covers C (choice.term.template x).table (dir x) (hg.base x) (hg.table_eq x) a
    · let := C.numbering
      let := C.indexedGrid
      exact shrinking.scalar_mem_index old u.val m a

namespace NativeOwnerSchedule.SelectedBlocks

variable {r t n : ℕ} {A : Level n B.degree (B.inputLanes r t)}
  {F : Level (B.outputBases t n) B.degree r} {history : VertexIteration B r t A F}
  {input : A.Network K} {output : F.Network K} {tape : B.IterationTape r t n}
  (sel : SelectedBlocks valid r history input output tape)
  (old : RecordFamily (NumberedPosition n (B.inputLanes r t)))

/-- All parameters of a selected iteration belong to the same catalog, regardless
of the iteration depth, network widths or old record family. -/
theorem scalar_mem_catalog (hg : sel.AllFollowGrid) :
    ∀ v m a, ((sel.prepared old).mapParameters v m).scalar a ∈ Set.range C.scalar := by
  induction sel with
  | nil => intro v m; exact Empty.elim m
  | cons choice _ shrinking _ ih =>
    rintro v (m | ⟨u, m⟩) a
    · exact ih _ hg.2 v m a
    · exact block_covers C choice shrinking old hg.1 u.val m a

end NativeOwnerSchedule.SelectedBlocks

omit [DecidableEq D] in
/-- A numbering covering the entries of all iterations selected on the fixed grid. -/
class IndexedTables [ScalarIndex K] (T : BlockTables K D) : Prop extends IndexedGrid T.grid where
  /-- Coverage is needed only for the selections that follow this grid. -/
  coversSelection [DecidableEq D] {v : T.Valid} {r t n : ℕ}
    {A : Level n T.degree (T.inputLanes r t)}
    {F : Level (T.outputBases t n) T.degree r} {history : VertexIteration T r t A F}
    {input : A.Network K} {output : F.Network K} {tape : T.IterationTape r t n}
    (sel : SelectedBlocks v r history input output tape)
    (old : RecordFamily (NumberedPosition n (T.inputLanes r t))) :
    sel.AllFollowGrid → ∀ x m a, ((sel.prepared old).mapParameters x m).scalar a ∈
      Set.range (ScalarIndex.scalar (K := K))

omit [DecidableEq D] in
theorem BlockTables.ScalarCatalog.indexedTables :
    letI := C.numbering
    IndexedTables B := by
  let := C.numbering
  exact { toIndexedGrid := C.indexedGrid
          coversSelection sel old hg := sel.scalar_mem_catalog C old hg }

omit [DecidableEq D] in
instance (priority := low) [Fintype K] (T : BlockTables K D) : IndexedTables T where
  toIndexedGrid := inferInstance
  coversSelection _ _ _ _ _ _ := (Fintype.equivFin K).symm.surjective _

/-- The selected bank is available on every checked iteration, including over
an infinite coefficient field. -/
noncomputable def NativeOwnerSchedule.SelectedBlocks.indexBank
    [ScalarIndex K] [IndexedTables B] {r t n : ℕ} {A : Level n B.degree (B.inputLanes r t)}
    {F : Level (B.outputBases t n) B.degree r} {history : VertexIteration B r t A F}
    {input : A.Network K} {output : F.Network K} {tape : B.IterationTape r t n}
    (sel : SelectedBlocks valid r history input output tape)
    (old : RecordFamily (NumberedPosition n (B.inputLanes r t))) (hg : sel.AllFollowGrid)
    (x : NumberedPosition (B.outputBases t n) r) :
    (sel.prepared old).ScalarBank x ScalarIndex.scalar :=
  ScalarIndex.bankOfCovers (IndexedTables.coversSelection sel old hg x)

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane
