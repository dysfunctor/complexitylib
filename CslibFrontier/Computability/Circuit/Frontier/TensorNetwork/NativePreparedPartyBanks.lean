/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedABDescriptor
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedSupplyOffsets
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedABAssembly
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedCDScatter
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedSupplyOffsets
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedSupplyPointers
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedCDRawLookup
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPartyRecordOrder

/-!
# All native party raw pointers on a single tape

The C/D, A/B and supply producers update disjoint party columns of a common
row bank. Their scratch spans follow the common immutable input prefix.
The combined native run returns the actual source images together.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep.NativePreparedPartyBanks

open WordRAM Geometry SixPartyLayout NativeMotifInput PlacementTable

/-- The physical public layout of the three pointer passes. -/
structure Layout where
  prefixBase : ℕ
  bundles : ℕ
  pieces : ℕ
  capacity : ℕ

namespace Layout

/-- Number of original weighted motif records. -/
def motifs (L : Layout) : ℕ := L.bundles * (3 * L.pieces)

/-- The exclusive prefix of supply lengths produces this canonical pointer bank. -/
def supply (L : Layout) : ℕ := L.prefixBase

/-- Two compact temporary pointers per original CD motif. -/
def cd (L : Layout) : ℕ := L.supply + L.motifs * 8

/-- Reusable gather descriptors for one thick bundle. -/
def rows (L : Layout) : ℕ := L.cd + 2 * L.motifs

/-- Persistent concatenations of both actual orientations of each bundle. -/
def ab (L : Layout) : ℕ := L.rows + 3 * L.pieces

/-- Two compact temporary slice pointers per AB motif. -/
def compact (L : Layout) : ℕ := L.ab + (2 * L.bundles) * L.capacity

/-- Single original-index party pointer bank shared by the three producers. -/
def raw (L : Layout) : ℕ := L.compact + L.motifs * 2

/-- First address after the original-index party pointer bank. -/
def limit (L : Layout) : ℕ := L.raw + L.motifs * 32

/-- The initialized raw pointers start after the input prefix. -/
theorem prefixBase_le_raw (L : Layout) : L.prefixBase ≤ L.raw := by
  unfold raw compact ab rows cd supply
  omega

/-- The address range reserved for party preparation contains the input boundary. -/
theorem prefixBase_le_limit (L : Layout) : L.prefixBase ≤ L.limit :=
  L.prefixBase_le_raw.trans (Nat.le_add_right ..)

/-- Exact native pointer preparation clock. -/
def ticks (L : Layout) : ℕ :=
  234 * L.motifs + 4 +
    (((7 * L.capacity + 62 * L.pieces + 59) * (2 * L.bundles) + 2 + (78 * L.motifs + 4)) +
      (1216 * L.motifs + 4))

end Layout

/-- The actual read-only physical producer tables and canonical supply payload origin. -/
structure Inputs where
  graph : PlacementTable.Tables
  old : NativePreparedCDRawLookup.Arrays
  ordered : ℕ
  desc : ℕ
  rom : ℕ
  supplyWidths : ℕ
  supplyPayload : ℕ

/-- Use the supplied native A/B producer between the stock C/D and supply passes. -/
def codeWithAB (abCode : Code .exact 146) : Code .exact 324 :=
  NativeOrdered.followedBy NativePreparedCDScatter.rawBankCode
    (NativeOrdered.followedBy abCode supplyAddressesCode)

/-- Assemble the two stock banks around the supplied A/B starter registers. -/
def initialWithAB (T : Inputs) (L : Layout) (j r : ℕ) (layout : Bool)
    (abRegs : Fin 146 → ℕ) (mem : ℕ → ℕ) : Data 324 :=
  let cd := NativePreparedCDScatter.rawBankInitial T.graph T.old j r T.desc L.cd L.raw
    L.motifs layout mem
  let supply := supplyAddressesInitial T.rom T.supplyWidths L.supply L.raw
    T.supplyPayload L.motifs mem
  NativeOrdered.banks cd (NativeOrdered.banks ⟨abRegs, mem⟩ supply.regs).regs

/-- Deterministic C/D and supply charges surrounding the actual A/B code. -/
def Layout.ticksWithAB (L : Layout) (abTime : ℕ) : ℕ :=
  234 * L.motifs + 4 + (abTime + (1216 * L.motifs + 4))

/-- Fixed C/D, A/B, and supply passes on the same memory. -/
def code : Code .exact 324 :=
  NativeOrdered.followedBy NativePreparedCDScatter.rawBankCode
    (NativeOrdered.followedBy NativePreparedABAssembly.code supplyAddressesCode)

/-- Initialize the three banks from public dimensions and addresses alone. -/
def initial (T : Inputs) (L : Layout) (j r : ℕ) (layout : Bool) (mem : ℕ → ℕ) : Data 324 :=
  let cd := NativePreparedCDScatter.rawBankInitial T.graph T.old j r T.desc L.cd L.raw
    L.motifs layout mem
  let ab := NativePreparedABAssembly.initial T.old j r L.bundles T.ordered L.rows L.ab
    L.capacity T.desc L.compact L.raw layout mem
  let supply := supplyAddressesInitial T.rom T.supplyWidths L.supply L.raw
    T.supplyPayload L.motifs mem
  NativeOrdered.banks cd (NativeOrdered.banks ab supply.regs).regs

variable {K : Type} {n j r out : ℕ}
  {A : Level n (2 ^ j) (shrinkBits j r)} {B : Level (n * 2 ^ tagBits (2 ^ j)) out r}
  (step : ShrinkVertexStep A B) (N : A.Network K)
  (term : step.geometry.PackedTerm (step.inputNetwork N) step.layout out
    (cyclicTag (tagNumbers (tagBits (2 ^ j)))))

local notation "D" => 2 ^ j
local notation "H" => 2 ^ shrinkBits j r
local notation "Q" => quarter D
local notation "P" => 3 * Q
local notation "Bundles" => bundleCount n j r
local notation "Motifs" => Bundles * P
local notation "OldArc" => Arc n (2 ^ j) (shrinkBits j r)

/-- All original physical tables precede the new native scratch and pointer banks. -/
structure Below (T : Inputs) (L : Layout) (n j r : ℕ) : Prop where
  graph : T.graph.Allocated n (2 ^ j) L.prefixBase
  routes : T.old.routes + n * 2 ^ j * 2 ^ shrinkBits j r ≤ L.prefixBase
  widths : T.old.widths + n * 2 ^ j * 2 ^ shrinkBits j r ≤ L.prefixBase
  hidden : T.old.hidden + n * 2 ^ shrinkBits j r * (2 ^ j + 2 ^ j) ≤ L.prefixBase
  ordered : T.ordered + bundleCount n j r * bundleStride j ≤ L.prefixBase
  desc : T.desc + bundleCount n j r * (3 * quarter (2 ^ j)) * 4 ≤ L.prefixBase
  rom : T.rom + 128 ≤ L.prefixBase
  supplyWidths : T.supplyWidths + bundleCount n j r * (3 * quarter (2 ^ j)) * 8 ≤ L.prefixBase

/-- Immutable producer tables preceding the newly generated raw pointer bank. -/
structure StaticBelow (T : Inputs) (n j r bank : ℕ) : Prop where
  graph : T.graph.Allocated n (2 ^ j) bank
  routes : T.old.routes + n * 2 ^ j * 2 ^ shrinkBits j r ≤ bank
  widths : T.old.widths + n * 2 ^ j * 2 ^ shrinkBits j r ≤ bank
  ordered : T.ordered + bundleCount n j r * bundleStride j ≤ bank
  desc : T.desc + bundleCount n j r * (3 * quarter (2 ^ j)) * 4 ≤ bank
  rom : T.rom + 128 ≤ bank
  supplyWidths : T.supplyWidths + bundleCount n j r * (3 * quarter (2 ^ j)) * 8 ≤ bank

/-- All immutable physical graph and descriptor readbacks consumed by the three native passes. -/
structure Image (T : Inputs) (mem : ℕ → ℕ) : Prop where
  graph : T.graph.Holds step mem
  cd : ∀ m : Fin Motifs, mem (T.desc + m.val * 4 + 2) =
    (arcNumber n D (shrinkBits j r) (step.motifArc (step.motifAt m))).val
  ordered : ∀ (b : Fin Bundles) (k : Fin (bundleStride j)),
    mem (T.ordered + (b.val * bundleStride j + k.val)) = Fin.val (Subtype.val (step.orderedAt b k))
  routes : ∀ a : OldArc, mem (T.old.routes + (arcNumber n D (shrinkBits j r) a).val) =
    (arcNumber n D (shrinkBits j r) (A.route a)).val
  widths : ∀ a : OldArc, mem (T.old.widths + (arcNumber n D (shrinkBits j r) a).val) = N.width a
  supply : ∀ (i : Fin Motifs) (e : Supply),
    mem (T.supplyWidths + (i.val * 8 + (NativeAdmission.supplyOrder.symm e).val)) =
      term.width (step.motifAt i) e
  rom : PartyRecordOrder.NativeRom.Stored step.layout T.rom mem
  ab : step.RawABOffsets N term T.desc mem

/-- Preserve the static graph data while allowing writes to the raw pointer bank. -/
theorem Image.congr_static_prefix {T : Inputs} {bank : ℕ} {mem next : ℕ → ℕ}
    (image : Image step N term T mem) (below : StaticBelow T n j r bank)
    (same : ∀ a < bank, next a = mem a) : Image step N term T next := by
  refine ⟨T.graph.holds_of_agree step below.graph image.graph same, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro m
    exact (same _ (by have := m.isLt; have := below.desc; omega)).trans (image.cd m)
  · intro b k
    have layout := Nat.mul_le_mul_right (bundleStride j) b.isLt
    rw [Nat.succ_mul] at layout
    exact (same _ (by have := k.isLt; have := below.ordered; omega)).trans (image.ordered b k)
  · intro a
    exact (same _ ((Nat.add_lt_add_left (arcNumber n D (shrinkBits j r) a).isLt _).trans_le
      below.routes)).trans (image.routes a)
  · intro a
    exact (same _ ((Nat.add_lt_add_left (arcNumber n D (shrinkBits j r) a).isLt _).trans_le
      below.widths)).trans (image.widths a)
  · intro i e
    have col := (NativeAdmission.supplyOrder.symm e).isLt
    have row := i.isLt
    exact (same _ (by have := below.supplyWidths; omega)).trans (image.supply i e)
  · exact image.rom.congr_prefix below.rom same
  · exact RawABOffsets.congr_below step N term image.ab below.desc same

/-- The physical inputs remain valid under a frame on their original prefix. -/
theorem Image.congr_prefix {T : Inputs} {L : Layout} {mem next : ℕ → ℕ}
    (image : Image step N term T mem) (below : Below T L n j r)
    (same : ∀ a < L.prefixBase, next a = mem a) : Image step N term T next :=
  Image.congr_static_prefix step N term image
    ⟨below.graph, below.routes, below.widths, below.ordered, below.desc, below.rom,
      below.supplyWidths⟩ same

/-- C/D demand slots are not supply records in the actual public role ROM. -/
private theorem cdColumn_not_supply (layout atC : Bool) :
    ¬ NativePreparedSupplyPointers.usesSupply layout
      (NativePreparedCDScatter.column layout atC) := by
  unfold NativePreparedSupplyPointers.usesSupply PartyRecordOrder.words
  have col : PartyRecordOrder.column layout (NativePreparedCDScatter.column layout atC) =
      ⟨cdParty atC, .inr (.inl ())⟩ := (PartyRecordOrder.column layout).apply_symm_apply _
  rw [col]
  exact (by decide : ¬ 2 ≤ 1)

/-- Different columns cannot alias, even across distinct motif rows. -/
private theorem address_ne_of_column_ne {c d : Fin 32} (hne : c ≠ d) (base i j : ℕ) :
    base + (i * 32 + c.val) ≠ base + j * 32 + d.val := by
  intro eq
  rw [Nat.add_assoc, Nat.add_right_inj] at eq
  apply hne
  apply Fin.ext
  have cells := congrArg (· % 32) eq
  simpa only [Nat.mul_add_mod_of_lt c.isLt, Nat.mul_add_mod_of_lt d.isLt] using cells

/-- A fixed-stride bundle capacity from one public bound on all original arc widths. -/
def levelLayout (n j r start oldWidth : ℕ) : Layout :=
  ⟨start, bundleCount n j r, quarter (2 ^ j), quarter (2 ^ j) * oldWidth⟩

/-- Empty fields are the only party pointer slots not written by one of the three passes. -/
def UnusedColumn (layout : Bool) (c : Fin 32) : Prop :=
  ¬ NativePreparedSupplyPointers.usesSupply layout c ∧
    (∀ side, c ≠ NativePreparedCDScatter.column layout side) ∧
    ∀ side, c ≠ NativePreparedABPointers.column layout side

/-- The three images, canonical supply addresses, and immutable prefix are returned together. -/
structure Result (T : Inputs) (L : Layout) (mem next : ℕ → ℕ) : Prop where
  cd : step.RawCDImage L.raw T.old.hidden next
  abPointer : step.RawABPointerImage T.desc L.ab L.capacity L.raw next
  abPayload : step.RawABBundleLinked N T.old L.ab L.capacity next
  supply : step.RawSupplyImage L.raw L.supply next
  absolute : ∀ (m : step.geometry.Motif) (e : Supply),
    next (step.supplyPointerAddress L.supply m e) =
      T.supplyPayload + ((step.supplyTape N term).slice (step.motifAt.symm m, e)).start
  inputs : Image step N term T next
  untouched : ∀ (i : Fin (L.motifs)) (c : Fin 32), UnusedColumn step.layout c →
    next (L.raw + (i.val * 32 + c.val)) = mem (L.raw + (i.val * 32 + c.val))
  frame : ∀ a, a < L.prefixBase ∨ L.limit ≤ a → next a = mem a

-- Compose the three native producers and use their disjoint physical frames.
-- The three fixed register banks expand to a single concrete initializer.
/-- Assemble the actual C/D and supply images around a checked native A/B execution. -/
theorem execWithAB {w start oldWidth abTime : ℕ} (T : Inputs) (mem : ℕ → ℕ)
    (abCode : Code .exact 146) (abRegs : Fin 146 → ℕ)
    (words : (a : OldArc) → Bool → BitString (N.width a))
    (below : Below T (levelLayout n j r start oldWidth) n j r)
    (image : Image step N term T mem)
    (bound : ∀ a, N.width a ≤ oldWidth)
    (oldFit : Fits w (n * H)) (arcFit : Fits w (arcCount n j r))
    (room : Fits w (levelLayout n j r start oldWidth).limit)
    (supplyFit : Fits w (T.supplyPayload + (step.supplyTape N term).extent))
    (reads : ∀ (a : OldArc) (outgoing : Bool) (bit : Fin (N.width a)),
      mem (NativePreparedABGatherRows.rawPointer (A := A) T.old (!outgoing) mem a + bit.val) =
        (words a outgoing bit).toNat)
    (rawBefore : ∀ (a : OldArc) (outgoing : Bool),
      NativePreparedABGatherRows.rawPointer (A := A) T.old (!outgoing) mem a + N.width a ≤ start)
    (runAB :
      let L := levelLayout n j r start oldWidth
      ∀ previous,
      (∀ a < start, previous a = mem a) →
      (∀ a, L.ab ≤ a → a < L.compact → previous a = mem a) →
      Image step N term T previous →
      NativePreparedABLevel.Before T.old n j r T.ordered L.rows →
      (∀ (a : OldArc) (side : Bool) (b : Fin (N.width a)),
        previous (NativePreparedABGatherRows.rawPointer (A := A) T.old (!side) previous a +
          b.val) = (words a side b).toNat) →
      (∀ (a : OldArc) (side : Bool),
        NativePreparedABGatherRows.rawPointer (A := A) T.old (!side) previous a +
          N.width a ≤ L.rows) →
      ∃ b, ExecWithin w abCode ⟨abRegs, previous⟩ b abTime ∧
        step.RawABBundleLinked N T.old L.ab L.capacity b.mem ∧
        step.RawABPointerImage T.desc L.ab L.capacity L.raw b.mem ∧
        (∀ a < L.rows, b.mem a = previous a) ∧
        ∀ a, (a < L.rows ∨ L.rows + 3 * Q ≤ a) →
          (a < L.ab ∨ L.ab + (2 * Bundles) * L.capacity ≤ a) →
          (a < L.compact ∨ L.compact + Motifs * 2 ≤ a) →
          (∀ (i : Fin Motifs) (side : Bool), a ≠ NativePreparedCDScatter.locationFor L.raw
            (NativePreparedABPointers.column step.layout) i.val side) →
          b.mem a = previous a) :
    let L := levelLayout n j r start oldWidth
    ∃ y, ExecWithin w (codeWithAB abCode) (initialWithAB T L j r step.layout abRegs mem)
      y (L.ticksWithAB abTime) ∧ Result step N term T L mem y.mem := by
  intro L
  have start_cd : start ≤ L.cd := Nat.le_add_right ..
  have cd_row : L.cd ≤ L.rows := Nat.le_add_right ..
  have row_ab : L.rows ≤ L.ab := Nat.le_add_right ..
  have ab_compact : L.ab ≤ L.compact := Nat.le_add_right ..
  have start_row := start_cd.trans cd_row
  have compact_raw : L.compact ≤ L.raw := Nat.le_add_right ..
  have row_raw := row_ab.trans (ab_compact.trans compact_raw)
  have start_raw := start_row.trans row_raw
  have supply_raw : L.supply + Motifs * 8 ≤ L.raw := cd_row.trans row_raw
  have cdBefore : NativePreparedCDCompact.Below T.graph T.old n j r T.desc L.cd :=
    ⟨below.graph.mono start_cd,
      below.routes.trans start_cd, below.widths.trans start_cd, below.hidden.trans start_cd,
      below.desc.trans start_cd⟩
  have cdEnd : L.cd + Motifs * 2 ≤ L.rows := by rw [Nat.mul_comm Motifs 2]; exact le_rfl
  have cdRoom := cdEnd.trans row_raw
  have rawEnd : L.raw ≤ L.limit := Nat.le_add_right ..
  have beyond {addr : ℕ} (h : L.limit ≤ addr) (i : Fin Motifs) (col : Fin 32) :
      addr ≠ L.raw + i.val * 32 + col.val := by
    change L.raw + Motifs * 32 ≤ addr at h
    omega
  obtain ⟨a, cd, cdCells, cdFrame⟩ := NativePreparedCDScatter.rawBank_exec step N T.graph T.old
    mem cdBefore cdRoom room oldFit arcFit image.graph image.cd image.routes image.widths
  have cdBelow (addr : ℕ) (h : addr < L.raw) (i : Fin Motifs) (atC : Bool) :
      addr ≠ NativePreparedCDScatter.location L.raw step.layout i.val atC :=
    (h.trans_le ((Nat.le_add_right ..).trans (Nat.le_add_right ..))).ne
  have aPrefix (addr : ℕ) (h : addr < start) : a.mem addr = mem addr :=
    cdFrame addr (.inl (h.trans_le start_cd)) (cdBelow addr (h.trans_le start_raw))
  have aBeyond (addr : ℕ) (h : L.limit ≤ addr) : a.mem addr = mem addr :=
    cdFrame addr (.inr (cdRoom.trans (rawEnd.trans h))) (fun i _ => beyond h i _)
  have aImage := Image.congr_prefix step N term image below aPrefix
  have rawReadsA (x : OldArc) (side : Bool) (bit : Fin (N.width x)) :
      a.mem (NativePreparedABGatherRows.rawPointer (A := A) T.old (!side) a.mem x + bit.val) =
        (words x side bit).toNat :=
    (NativePreparedABGatherRows.rawBit_of_prefix below.hidden aPrefix
      (rawBefore x side) bit).trans (reads x side bit)
  have abBefore : NativePreparedABLevel.Before T.old n j r T.ordered L.rows :=
    ⟨below.ordered.trans start_row, below.routes.trans start_row, below.widths.trans start_row,
      below.hidden.trans start_row⟩
  have capBound (b : Fin Bundles) : (step.abBundleTape N b).extent ≤ L.capacity :=
    step.abBundleTape_extent_le N b oldWidth bound
  have aAB (address : ℕ) (lo : L.ab ≤ address) (hi : address < L.compact) :
      a.mem address = mem address :=
    cdFrame address (.inr (cdEnd.trans (row_ab.trans lo)))
      (cdBelow address (hi.trans_le compact_raw))
  obtain ⟨b, ab, abPayload, abPointers, abLow, abFrame⟩ :=
    runAB a.mem aPrefix aAB aImage abBefore rawReadsA
      (fun x side => by
        rw [NativePreparedABGatherRows.rawPointer_of_prefix below.hidden aPrefix]
        exact (rawBefore x side).trans start_row)
  have abRaw (addr : ℕ) (above : L.raw ≤ addr)
      (other : ∀ (i : Fin Motifs) (side : Bool), addr ≠ NativePreparedCDScatter.locationFor L.raw
        (NativePreparedABPointers.column step.layout) i.val side) : b.mem addr = a.mem addr :=
    abFrame addr (.inr ((ab_compact.trans compact_raw).trans above))
      (.inr (compact_raw.trans above)) (.inr above) other
  have bPrefix (addr : ℕ) (h : addr < start) : b.mem addr = mem addr :=
    (abLow addr (h.trans_le start_row)).trans (aPrefix addr h)
  have bImage := Image.congr_prefix step N term image below bPrefix
  obtain ⟨c, supplies, absolute, supplyImage, supplyOther, supplyFrame⟩ :=
    step.supplyAddresses_exec N term b.mem bImage.supply bImage.rom below.rom below.supplyWidths
      supply_raw room supplyFit
  -- Keep the register banks folded: unifying through `Fin.append` exhausts the recursion depth.
  let supplyRegs := (supplyAddressesInitial T.rom T.supplyWidths L.supply L.raw T.supplyPayload
    Motifs b.mem).regs
  replace supplies : ExecWithin w supplyAddressesCode ⟨supplyRegs, b.mem⟩ c _ := supplies
  obtain ⟨bc, rest, tailMem⟩ := NativeOrdered.followedBy_exec ab supplies
  obtain ⟨y, full, sameMem⟩ := NativeOrdered.followedBy_exec
    (regs := (NativeOrdered.banks ⟨abRegs, a.mem⟩ supplyRegs).regs) cd rest
  have yMem : y.mem = c.mem := sameMem.trans tailMem
  have yFrame (addr : ℕ) (supply : addr < start ∨ L.supply + Motifs * 8 ≤ addr)
      (raw : addr < L.raw ∨ L.limit ≤ addr) : y.mem addr = b.mem addr :=
    (congrFun yMem addr).trans (supplyFrame addr supply raw)
  have laterLow (addr : ℕ) (h : addr < start) : y.mem addr = b.mem addr :=
    yFrame addr (.inl h) (.inl (h.trans_le start_raw))
  have yPrefix (addr : ℕ) (h : addr < start) : y.mem addr = mem addr :=
    (laterLow addr h).trans (bPrefix addr h)
  have outCD : step.RawCDImage L.raw T.old.hidden y.mem := by
    apply RawCDImage.of_frame step below.hidden yPrefix
    intro i atC
    let addr := NativePreparedCDScatter.location L.raw step.layout i.val atC
    have above : L.raw ≤ addr := (Nat.le_add_right ..).trans (Nat.le_add_right ..)
    have spot := cdCells i atC
    have keep : b.mem addr = a.mem addr := by
      apply abRaw addr above
      intro j outgoing
      unfold addr NativePreparedCDScatter.location
      rw [Nat.add_assoc]
      exact address_ne_of_column_ne (abColumn_ne_cd step.layout outgoing atC).symm _ _ _
    have supplyKeep : c.mem addr = b.mem addr := by
      unfold addr NativePreparedCDScatter.location
      simpa only [Nat.add_assoc] using
        supplyOther i (NativePreparedCDScatter.column step.layout atC)
          (cdColumn_not_supply step.layout atC)
    change y.mem addr = _
    rw [yMem]
    exact supplyKeep.trans (keep.trans spot)
  have outAB : step.RawABPointerImage T.desc L.ab L.capacity L.raw y.mem := by
    intro i outgoing
    let col := NativePreparedABPointers.column step.layout outgoing
    let addr := L.raw + (i.val * 32 + col.val)
    have stayed := supplyOther i col (abColumn_not_supply step.layout outgoing)
    have abd : b.mem addr = NativePreparedABPointers.pointer P L.capacity L.ab T.desc
        b.mem i.val outgoing := by
      have actual := abPointers i outgoing
      change b.mem (NativePreparedCDScatter.locationFor L.raw
        (NativePreparedABPointers.column step.layout) i.val outgoing) = _ at actual
      simpa only [addr, NativePreparedCDScatter.locationFor, col, Nat.add_assoc] using actual
    have lower : T.desc + i.val * 4 < start := by
      have dh : T.desc + Motifs * 4 ≤ start := below.desc
      have il : i.val < Motifs := i.isLt
      omega
    have samePointer : NativePreparedABPointers.pointer P L.capacity L.ab T.desc b.mem
        i.val outgoing = NativePreparedABPointers.pointer P L.capacity L.ab T.desc y.mem
        i.val outgoing := by
      unfold NativePreparedABPointers.pointer
      rw [laterLow _ lower]
    simpa only [addr, col, NativePreparedCDScatter.locationFor, Nat.add_assoc] using
      (congrFun yMem addr).trans (stayed.trans (abd.trans samePointer))
  have outPayload : step.RawABBundleLinked N T.old L.ab L.capacity y.mem := by
    intro j side i k
    let addr := abBundleBase L.ab L.capacity j side +
      ((step.abBundleTape N j).numberedSlice i).start + k.val
    have low : L.supply + Motifs * 8 ≤ addr := by
      have prefixLe : L.supply + Motifs * 8 ≤ L.ab := cd_row.trans row_ab
      unfold addr abBundleBase
      omega
    have high : addr < L.raw := by
      have piece := (Nat.add_lt_add_left k.isLt _).trans_le
        ((step.abBundleTape N j).numberedSlice i).endpoint
      unfold addr
      rw [Nat.add_assoc]
      exact ((Nat.add_lt_add_left piece _).trans_le
        (abBundleBase_end_le L.ab j side (capBound j))).trans_le compact_raw
    let arc := step.abBundleArc j i
    have held := abPayload j side i k
    change b.mem addr = b.mem (NativePreparedABGatherRows.rawPointer (A := A)
      T.old (!side) b.mem arc + k.val) at held
    change y.mem addr = y.mem (NativePreparedABGatherRows.rawPointer (A := A)
      T.old (!side) y.mem arc + k.val)
    rw [yFrame addr (.inr low) (.inl high), held]
    exact (NativePreparedABGatherRows.rawBit_of_prefix below.hidden bPrefix
      (rawBefore arc side) k).trans
        (NativePreparedABGatherRows.rawBit_of_prefix below.hidden yPrefix
          (rawBefore arc side) k).symm
  refine ⟨y, full, outCD, outAB, outPayload, ?_, ?_, Image.congr_prefix step N term image below
    yPrefix, ?_, ?_⟩
  · rw [yMem]
    exact supplyImage
  · rw [yMem]
    exact absolute
  · rintro i col ⟨noSupply, noCD, noAB⟩
    let addr := L.raw + (i.val * 32 + col.val)
    have above : L.raw ≤ addr := Nat.le_add_right ..
    have keepCD := cdFrame addr (.inr (cdRoom.trans above))
      (fun j side => address_ne_of_column_ne (noCD side) _ _ j.val)
    have keepAB := abRaw addr above
      (fun j side => address_ne_of_column_ne (noAB side) _ _ j.val)
    rw [yMem]
    exact (supplyOther i col noSupply).trans (keepAB.trans keepCD)
  · rintro addr (h | h)
    · exact yPrefix addr h
    have bPast := abRaw addr (rawEnd.trans h) (fun i _ => beyond h i _)
    exact (yFrame addr (.inr (supply_raw.trans (rawEnd.trans h))) (.inr h)).trans
      (bPast.trans (aBeyond addr h))

/-- Generate the actual A/B, C/D and supply pointer images on one tape. -/
theorem exec {w start oldWidth : ℕ} (T : Inputs) (mem : ℕ → ℕ)
    (words : (a : OldArc) → Bool → BitString (N.width a))
    (below : Below T (levelLayout n j r start oldWidth) n j r)
    (image : Image step N term T mem)
    (bound : ∀ a, N.width a ≤ oldWidth) (positive : 0 < P)
    (small : Fits w 2) (indexFit : Fits w (2 * Bundles))
    (oldFit : Fits w (n * H)) (arcFit : Fits w (arcCount n j r))
    (room : Fits w (levelLayout n j r start oldWidth).limit)
    (supplyFit : Fits w (T.supplyPayload + (step.supplyTape N term).extent))
    (reads : ∀ (a : OldArc) (outgoing : Bool) (bit : Fin (N.width a)),
      mem (NativePreparedABGatherRows.rawPointer (A := A) T.old (!outgoing) mem a + bit.val) =
        (words a outgoing bit).toNat)
    (rawBefore : ∀ (a : OldArc) (outgoing : Bool),
      NativePreparedABGatherRows.rawPointer (A := A) T.old (!outgoing) mem a + N.width a ≤ start) :
    let L := levelLayout n j r start oldWidth
    ∃ y, ExecWithin w code (initial T L j r step.layout mem) y L.ticks ∧
      Result step N term T L mem y.mem := by
  intro L
  have low : start ≤ L.rows :=
    (Nat.le_add_right ..).trans (Nat.le_add_right ..)
  let abRegs := (NativePreparedABAssembly.initial T.old j r Bundles T.ordered L.rows
    L.ab L.capacity T.desc L.compact L.raw step.layout mem).regs
  let abTime := (7 * L.capacity + 62 * Q + 59) * (2 * Bundles) + 2 + (78 * Motifs + 4)
  refine execWithAB step N term T mem NativePreparedABAssembly.code abRegs words below image
    bound oldFit arcFit room supplyFit reads rawBefore (abTime := abTime) ?_
  intro _ beforeMem _ _ abImage abBefore abReads abSource
  exact NativePreparedABAssembly.exec step N T.old words beforeMem abBefore
    (below.desc.trans low) (le_rfl : L.rows + 3 * Q ≤ L.ab)
    (le_rfl : L.ab + (2 * Bundles) * L.capacity ≤ L.compact)
    (le_rfl : L.compact + Motifs * 2 ≤ L.raw) room small indexFit positive
    (fun b => step.abBundleTape_extent_le N b oldWidth bound)
    abImage.ordered abImage.routes abImage.widths abReads abSource
    (RawABOffsets.bound step N term abImage.ab bound)

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep.NativePreparedPartyBanks
