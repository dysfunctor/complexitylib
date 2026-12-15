/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeDecidingSlots
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeBlockStep
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeOrderedAssembly

/-!
# Total shrinking admission and selected slots from the incoming graph

The same register image handles every word tape. The entry conditions depend on the incoming
graph, its widths, the public table and available memory. No child witness is needed on a
rejected input, including a node whose entire family is empty.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeDecidingGraph

open WordRAM Geometry SixPartyLayout ShrinkVertexStep NativeBlock

abbrev Registers (k : ℕ) := NativeOrdered.Registers k + 23 + 53 + NativeDecidingSlots.bankSize
abbrev result (k : ℕ) : Fin (Registers k) := Fin.castAdd _
  (Fin.natAdd (NativeOrdered.Registers k + 23) NativePayloadLevel.result)
abbrev layout (k : ℕ) : Fin (Registers k) :=
  Fin.natAdd (NativeOrdered.Registers k + 23 + 53) NativeDecidingSlots.layoutReg

def initial {K : Type} (k : ℕ) (S : ShrinkGrid K) (c : Cursor) (n j r out shapes : ℕ)
    (mem : ℕ → ℕ) : Data (Registers k) :=
  let a := arena n j r out c.base
  let L : NativePayloadLevel.Tables := ⟨a.desc, c.guesses, shapes, a.desc + a.motifs * 4⟩
  let x := NativeOrdered.banks (NativePieceTable.initial k c.graph n j r c.base c.widths mem)
    (NativeGraphAdmission.regs S a.motifs L)
  NativeOrdered.banks x (NativeDecidingSlots.start n j r out L.widths
    (L.widths + a.motifs * 8) a.slots mem).regs

/-- Installing the register banks leaves the input graph memory in place. -/
theorem initial_mem {K : Type} (k : ℕ) (S : ShrinkGrid K) (c : Cursor) (n j r out shapes : ℕ)
    (mem : ℕ → ℕ) : (initial k S c n j r out shapes mem).mem = mem := by
  rfl

def admissionTime (C n j r : ℕ) :=
  let src := arcCount n j r
  let bundles := bundleCount n j r
  let q := quarter (2 ^ j)
  let m := bundles * (3 * q)
  C * (src + bundles + 1) + (59 * src + 2) + ((13 * bundleStride j + 24) * src + 5) +
    (bundles * (8 * q + 25 * (3 * q) + 17) + 8) + (225 * m + 7)

def time (C n j r out : ℕ) (accepted : Bool) :=
  admissionTime C n j r + (if accepted then 51 * NativeDecidingSlots.count n j r +
    106 * NativeDecidingSlots.arcs n j r out + 68 else 3)

/-- Evidence about the incoming physical inputs, independent of the decoder outcome. -/
structure Inputs {K : Type} (S : ShrinkGrid K) (c : Cursor) {n j r out : ℕ}
    {A : Level n (2 ^ j) (shrinkBits j r)} {B : Level (n * 2 ^ tagBits (2 ^ j)) out r}
    (step : ShrinkVertexStep A B) (N : A.Network K) (shapes : ℕ) (mem : ℕ → ℕ) : Prop where
  allocated : c.graph.Allocated n (2 ^ j) c.base
  holds : c.graph.Holds step mem
  widthEnd : c.widths + arcCount n j r ≤ c.base
  widthAt : ∀ e, mem (c.widths + (arcNumber n _ _ e).val) = N.width e
  bounded : ∀ e, N.width e ≤ c.widthBound
  guessesEnd : c.guesses + NativeDecidingSlots.count n j r * 8 ≤ c.base
  shapesEnd : shapes + (S.resolution + 1) * (S.resolution + 1) ≤ c.base
  shapesAt : NativeGridAdmission.Holds S.resolution (fun z => (S.shape z).bound) shapes mem

/-- Physical output and clock on the particular candidate in memory. -/
def Runs {K I : Type} [Field K] {k C : ℕ} (p : ℕ → ℕ → Code .exact (Registers k))
    (S : ShrinkGrid K) (c : Cursor) {n j r out : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
    (N : A.Network K) {B : I → Level (n * 2 ^ tagBits (2 ^ j)) out r}
    (place : (i : I) → ShrinkVertexStep A (B i))
    (idx : S.GuessIndex (NativeDecidingSlots.count n j r) I)
    (children : ∀ i, NativeDecidingSlots.Child N place idx i) (shapes w : ℕ) (mem : ℕ → ℕ) : Prop :=
  let a := arena n j r out c.base
  let words := fun (i : Fin a.motifs) (col : Fin 8) => mem (c.guesses + i.val * 8 + col.val)
  let decoded := (PayloadCodec.ofIndex idx).read words
  ∃ z, ExecWithin w (p j out) (initial k S c n j r out shapes mem) z
      (time C n j r out decoded.isSome) ∧ z.regs (result k) = decoded.isSome.toNat ∧
    (∀ i, decoded = some i → Rows (place i) a (children i).term.width N z.mem ∧
      z.regs (layout k) = (place i).layout.toNat) ∧ ∀ b < c.base, z.mem b = mem b

/-- The contract of a deciding graph-to-slot program at arbitrary public dimensions. -/
def Pass (k C : ℕ) (p : ℕ → ℕ → Code .exact (Registers k)) : Prop :=
  ∀ {K I : Type} [Field K] (S : ShrinkGrid K) (c : Cursor) {n j r out shapes w : ℕ}
      {A : Level n (2 ^ j) (shrinkBits j r)} {B₀ : Level (n * 2 ^ tagBits (2 ^ j)) out r}
      (source : ShrinkVertexStep A B₀) (N : A.Network K)
      {B : I → Level (n * 2 ^ tagBits (2 ^ j)) out r}
      (place : (i : I) → ShrinkVertexStep A (B i))
      (idx : S.GuessIndex (NativeDecidingSlots.count n j r) I)
      (children : ∀ i, NativeDecidingSlots.Child N place idx i)
      (mem : ℕ → ℕ),
    (∀ t, idx.demand t = (relativeBundleOrder source.geometry).demandAt
      (source.inputNetwork N).width (source.motifAt t)) →
    Inputs S c source N shapes mem → GridBounds S w →
    Arithmetic S w n j r out c.widthBound c.base → (∀ a, Fits w (mem a)) →
    Runs (C := C) p S c N place idx children shapes w mem

/-- The fixed program returns the physical decoder bit on all tapes. On success it writes
the decoded child's cut and motif rows and returns its actual layout. On failure only
three instructions follow the graph scan. -/
theorem exists_builder : ∃ (k C : ℕ) (p : ℕ → ℕ → Code .exact (Registers k)), Pass k C p := by
  obtain ⟨k, C, program, scan⟩ := NativeGraphAdmission.exists_deciding_builder
  let flag := Fin.natAdd (NativeOrdered.Registers k + 23) NativePayloadLevel.result
  refine ⟨k, C, fun j out => NativeCheckedChoice.code program flag
    (NativeDecidingSlots.install j out) (NativeDecidingSlots.bank 0) (NativeDecidingSlots.bank 1),
    ?_⟩
  intro K I inst S c n j r out shapes w A B₀ source N B place idx children mem demands input
    grid budget bounded
  unfold Runs
  intro a words decoded
  let wb := a.desc + a.motifs * 4
  let table := wb + a.motifs * 8
  have tableEnd : table + 16 = a.slots := rfl
  have baseLe : c.base ≤ a.desc := by dsimp only [a, arena]; omega
  have tableLe : a.desc + a.motifs * 4 ≤ table := Nat.le_add_right ..
  obtain ⟨mass, lanes, stride, env, wf, df, lf, rf, scores⟩ := budget
  have bound := NativePairedDarts.wordBounds env
  have rankRoom : Fits w a.rankBase := bound.arena.of_le (by
    change a.rankBase ≤ NativePairedDarts.endAddress n j r out a.rankBase
    rw [NativePairedDarts.endAddress_eq]; omega)
  have cap : Fits w table := rankRoom.of_le (by
    change table ≤ a.slots + a.count * 6
    omega)
  obtain ⟨y, test, bit, widths, ids, demandImage, pieceImage, old⟩ :=
    scan S c.graph source N mem idx demands bounded
      input.allocated input.holds input.widthEnd (fun e => by
        simpa only [Equiv.apply_symm_apply] using input.widthAt ((arcNumber n _ _).symm e))
      input.bounded mass lanes stride grid.constant input.guessesEnd input.shapesEnd input.shapesAt
      grid.resolution grid.power grid.product cap ⟨wf, df, lf, rf⟩
  obtain ⟨z, run, answer, _, ready, keep⟩ := NativeDecidingSlots.after_admission N place
    flag idx words children test bit widths input.bounded (le_refl table) tableEnd.le rankRoom
    bound.degree (grid.constant.of_le (by decide : 20 ≤ 80)) scores wf
  have below (addr : ℕ) (lt : addr < table) : z.mem addr = y.mem addr :=
    keep addr (.inl lt) (.inl (by omega))
  refine ⟨z, run, answer, ?_, fun b hb => (below _ (by omega)).trans (old b hb)⟩
  intro i hit
  obtain ⟨cuts, picked⟩ := ready i hit
  have supplies (t : Fin (bundleCount n j r * (3 * quarter (2 ^ j)))) (col : Fin 8) :
      z.mem (wb + t.val * 8 + col.val) =
        (children i).term.width ((place i).motifAt t) (NativeAdmission.supplyOrder col) := by
    have ht : t.val < a.motifs := t.isLt
    have hc := col.isLt
    refine (below _ (by dsimp only [table]; omega)).trans ((widths t col).trans ?_)
    have matchRows := (PayloadCodec.ofIndex_read_eq_some idx words i).mp hit
    obtain ⟨demand, _, payload⟩ := (children i).physical t
    exact NativeGraphAdmission.accepted_width (place i) N (children i).term (children i).grid idx
      i t _ col _ (matchRows t) demand payload
  refine ⟨⟨cuts, ?_, supplies, ?_, ?_⟩, picked⟩
  · intro t
    have lt := t.isLt
    change t.val < a.motifs at lt
    exact (below _ (by omega)).trans ((ids t).trans (congrArg (fun arc => (arcNumber n _ _ arc).val)
      (source.motifArc_at_eq (place i) t)))
  · have retained := demandImage.congr_prefix (fun k hk => below k (hk.trans_le tableLe))
    have agree : idx.demand = fun t =>
        (relativeBundleOrder (place i).geometry).demandAt
          ((place i).inputNetwork N).width ((place i).motifAt t) := by
      funext t
      have read := ((children i).physical t).1.symm
      rw [(children i).ordered] at read
      exact read
    exact agree ▸ retained
  · exact (pieceImage.congr_prefix (fun k hk => below k (hk.trans_le tableLe))).of_other (place i)

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeDecidingGraph
