/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedABRawLookup
import CslibFrontier.Computability.WordRAM.ExactNotation
import CslibFrontier.Computability.WordRAM.PreservesMask
import CslibFrontier.Computability.WordRAM.Record
import CslibFrontier.Computability.WordRAM.SymbolicExec
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedCDRawLookup
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeOrderedAssembly

/-!
# Form a thick-bundle gather row with the actual native raw-field lookup

The row reads the selected ordered departure, then writes the actual raw
pointer, current destination, and original width. The running destination
advances by exactly that width.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep

namespace NativePreparedABGatherRows

open WordRAM SixPartyLayout.NativeMotifInput

private abbrev bank (i : Fin 20) : Fin 34 := Fin.castAdd 14 i
private abbrev cursor : Fin 34 := 20
private abbrev stop : Fin 34 := 21
private abbrev inputs : Fin 34 := 22
private abbrev rows : Fin 34 := 23
private abbrev dest : Fin 34 := 24
private abbrev one : Fin 34 := 25
private abbrev zero : Fin 34 := 26
private abbrev routeBase : Fin 34 := 27
private abbrev widthBase : Fin 34 := 28
private abbrev hiddenBase : Fin 34 := 29
private abbrev degree : Fin 34 := 30
private abbrev lanes : Fin 34 := 31
private abbrev orientation : Fin 34 := 32
private abbrev flagBase : Fin 34 := 33

private abbrev r0 : Fin 34 := bank 0
private abbrev r1 : Fin 34 := bank 1
private abbrev r2 : Fin 34 := bank 2
private abbrev r3 : Fin 34 := bank 3
private abbrev r4 : Fin 34 := bank 4
private abbrev r5 : Fin 34 := bank 5
private abbrev r6 : Fin 34 := bank 6
private abbrev r7 : Fin 34 := bank 7
private abbrev r8 : Fin 34 := bank 8
private abbrev r9 : Fin 34 := bank 9
private abbrev r10 : Fin 34 := bank 10
private abbrev r11 : Fin 34 := bank 11
private abbrev r12 : Fin 34 := bank 12
private abbrev r13 : Fin 34 := bank 13
private abbrev r14 : Fin 34 := bank 14
private abbrev r15 : Fin 34 := bank 15
private abbrev r16 : Fin 34 := bank 16
private abbrev r17 : Fin 34 := bank 17
private abbrev r18 : Fin 34 := bank 18
private abbrev r19 : Fin 34 := bank 19

private abbrev half : Fin 34 :=
  bank (NativePreparedCDRawLookup.bank NativePreparedCDRawLookup.halfWire)
private abbrev src : Fin 34 := bank (NativePreparedCDRawLookup.bank NativePreparedCDRawLookup.raw)
private abbrev width : Fin 34 :=
  bank (NativePreparedCDRawLookup.bank NativePreparedCDRawLookup.fieldWidth)

private def prepare : Code .exact 34 := ram_exact[
  r0 ← routeBase; r1 ← widthBase; r2 ← hiddenBase; r3 ← zero; r4 ← orientation;
  r5 ← degree; r6 ← lanes; r7 ← zero; r8 ← zero; r9 ← zero; r10 ← zero; r11 ← zero;
  r12 ← zero; r13 ← zero; r14 ← zero; r15 ← zero; r16 ← zero; r17 ← zero; r18 ← zero;
  r19 ← inputs + cursor]

private def emit : Code .exact 34 := ram_exact[
  *rows ← src; rows ← rows + one; *rows ← dest; rows ← rows + one;
  *rows ← width; rows ← rows + one; dest ← dest + width; cursor ← cursor + one]

/-- Fixed lookup and descriptor writer for one selected original departure. -/
def visit : Code .exact 34 := .seq prepare
  (.seq (NativePreparedCDRawLookup.fromAddressCode.rename bank) emit)

/-- The fixed native loop builds the gather rows in the actual visited order. -/
def code : Code .exact 34 := .loop (.lt cursor stop) visit

private def applyMask : Code .exact 34 := ram_exact[
  r0 ← flagBase + half; r1 ← *r0; r2 ← width * r1; r0 ← rows - one; *r0 ← r2]

private def maskedVisit : Code .exact 34 := .seq visit applyMask

/-- Emit the original destinations but record only the widths selected by the old-half flags. -/
def maskedCode : Code .exact 34 := .loop (.lt cursor stop) maskedVisit

/-- The public bases, side, and original graph dimensions. -/
@[expose] def initial (T : NativePreparedCDRawLookup.Arrays)
    (d h ordinals rowBase dst count : ℕ) (toTarget : Bool) (mem : ℕ → ℕ) : Data 34 :=
  ⟨Fin.append (fun _ : Fin 20 => 0)
    ![0, count, ordinals, rowBase, dst, 1, 0,
      T.routes, T.widths, T.hidden, d, h, toTarget.toNat, 0],
    mem⟩

/-- The additional stable word is the physical old-half activity column. -/
def maskedInitial (T : NativePreparedCDRawLookup.Arrays)
    (d h ordinals rowBase dst count flags : ℕ) (toTarget : Bool) (mem : ℕ → ℕ) : Data 34 :=
  (initial T d h ordinals rowBase dst count toTarget mem).set flagBase flags

/-- Registers which stay stable during the complete thick bundle scan. -/
def Fixed (x : Data 34) (T : NativePreparedCDRawLookup.Arrays)
    (ordinals count d h : ℕ) (side : Bool) : Prop :=
  x.regs stop = count ∧ x.regs inputs = ordinals ∧ x.regs one = 1 ∧ x.regs zero = 0 ∧
    x.regs routeBase = T.routes ∧ x.regs widthBase = T.widths ∧ x.regs hiddenBase = T.hidden ∧
    x.regs degree = d ∧ x.regs lanes = h ∧ x.regs orientation = side.toNat

-- Both the direct write and the masked patch leave these registers unchanged.
private theorem Fixed.transfer {x y : Data 34} {T : NativePreparedCDRawLookup.Arrays}
    {ordinals count d h : ℕ} {side : Bool} (fixed : Fixed x T ordinals count d h side)
    (same : ∀ j : Fin 34, j.val = 21 ∨ j.val = 22 ∨ 25 ≤ j.val → y.regs j = x.regs j) :
    Fixed y T ordinals count d h side := by
  unfold Fixed
  simp (disch := decide) only [same]
  exact fixed

-- Inline the live raw-pointer bank and write the original width into the compact row.
/-- Compute the raw pointer and write the corresponding three-word gather row. -/
private theorem visit_exec {n d r w ordinals count i rowBase dst : ℕ} {A : Level n d r} {K : Type}
    (N : A.Network K) (T : NativePreparedCDRawLookup.Arrays) (a : Arc n d r) (side : Bool)
    (x : Data 34) (fixed : Fixed x T ordinals count d (2 ^ r) side)
    (hCursor : x.regs cursor = i) (hRows : x.regs rows = rowBase) (hDest : x.regs dest = dst)
    (ordAt : x.mem (ordinals + i) = (arcNumber n d r a).val)
    (routeAt : x.mem (T.routes + (arcNumber n d r a).val) =
      (arcNumber n d r (A.route a)).val)
    (widthAt : x.mem (T.widths + (arcNumber n d r a).val) = N.width a)
    (routeFit : Fits w (T.routes + n * d * 2 ^ r))
    (widthFit : Fits w (T.widths + n * d * 2 ^ r))
    (hiddenFit : Fits w (T.hidden + n * 2 ^ r * (d + d)))
    (addrFit : Fits w (ordinals + i)) (rowsFit : Fits w (rowBase + 3))
    (destFit : Fits w (dst + N.width a)) (cursorFit : Fits w (i + 1)) :
    let endp := if side then A.route a else a
    let index := halfWireOrdinal d (2 ^ r) (arcNumber n d r endp).val side
    let source := x.mem (T.hidden + index)
    ∃ y, ExecWithin w visit x y 47 ∧ Fixed y T ordinals count d (2 ^ r) side ∧
      y.regs cursor = i + 1 ∧ y.regs rows = rowBase + 3 ∧ y.regs dest = dst + N.width a ∧
      y.mem = writeWords x.mem rowBase ![source, dst, N.width a] ∧
      y.regs half = index ∧ y.regs width = N.width a ∧ y.regs flagBase = x.regs flagBase := by
  intro endp index source
  obtain ⟨inputsAt, oneAt, zeroAt, routesAt, widthsAt, hiddenAt, degreeAt, lanesAt,
    orientationAt⟩ := fixed.2
  let input := NativePreparedCDRawLookup.fromAddressInitial T d (2 ^ r) (ordinals + i) side x.mem
  obtain ⟨z, pre, view⟩ : ∃ z, ExecWithin w prepare x z 20 ∧ z.comap bank = input := by
    wram_exec [prepare, routesAt, widthsAt, hiddenAt, degreeAt, lanesAt, orientationAt, zeroAt,
      inputsAt, hCursor, addrFit]
    apply Data.ext
    · funext j
      fin_cases j <;> rfl
    · rfl
  obtain ⟨a', lookup, indexAt, pointer, widthAt', unchanged⟩ :=
    NativePreparedCDRawLookup.exec_fromAddress N T a side (ordinals + i) x.mem ordAt
      routeAt widthAt routeFit widthFit hiddenFit
  have inject : Function.Injective bank := Fin.castAdd_injective 20 14
  let b := a'.extend bank z
  have query : ExecWithin w (NativePreparedCDRawLookup.fromAddressCode.rename bank) z b 19 := by
    change ExecWithin w NativePreparedCDRawLookup.fromAddressCode input a' 19 at lookup
    exact (view.symm ▸ lookup).rename inject
  have reg (k : Fin 20) : b.regs (bank k) = a'.regs k :=
    Data.extend_regs_of_eq inject a' z _ _ rfl
  have sourceAt : b.regs src = source := (reg _).trans pointer
  have sizeAt : b.regs width = N.width a := (reg _).trans widthAt'
  have bMem : b.mem = x.mem := unchanged
  have kept (j : Fin 34) (hj : 20 ≤ j.val) : b.regs j = x.regs j :=
    (Data.extend_castLE_regs_of_le (hrs := by decide) a' z j hj).trans
      (pre.regs_eq (Code.preserves_of_preservesAllPred
        (P := fun j => 20 ≤ j.val) (by decide) j hj))
  have atCursor : b.regs cursor = i := (kept cursor (by decide)).trans hCursor
  have atRows : b.regs rows = rowBase := (kept rows (by decide)).trans hRows
  have atDest : b.regs dest = dst := (kept dest (by decide)).trans hDest
  have atOne : b.regs one = 1 := (kept one (by decide)).trans oneAt
  have next1 := rowsFit.of_le (show rowBase + 1 ≤ rowBase + 3 by omega)
  have next2 := rowsFit.of_le (show rowBase + 2 ≤ rowBase + 3 by omega)
  obtain ⟨y, emitted, cur, row, target, contents⟩ : ∃ y, ExecWithin w emit b y 8 ∧
      y.regs cursor = i + 1 ∧ y.regs rows = rowBase + 3 ∧ y.regs dest = dst + N.width a ∧
      y.mem = writeWords x.mem rowBase ![source, dst, N.width a] := by
    wram_exec [emit, atRows, atDest, atCursor, atOne, sourceAt, sizeAt, bMem,
      next1, next2, rowsFit, destFit, cursorFit, Nat.add_assoc]
    refine ⟨rfl, rfl, rfl, ?_⟩
    change writeWords b.mem rowBase ![source, dst, N.width a] = _
    rw [bMem]
  have same (j : Fin 34) (keep : j.val = 21 ∨ j.val = 22 ∨ 25 ≤ j.val) :
      y.regs j = x.regs j :=
    (emitted.regs_eq (Code.preserves_of_preservesAllPred
      (P := fun j => j.val = 21 ∨ j.val = 22 ∨ 25 ≤ j.val) (by decide) j keep)).trans
      (kept j (by omega))
  have halfAt : b.regs half = index := (reg _).trans indexAt
  have keptResult (k : Fin 34) (hk : k = half ∨ k = width) : y.regs k = b.regs k :=
    emitted.regs_eq (Code.preserves_of_preservesAllPred
      (P := fun k => k = half ∨ k = width) (by decide) k hk)
  exact ⟨y, pre.seq (query.seq emitted), fixed.transfer same, cur, row, target, contents,
    (keptResult half (.inl rfl)).trans halfAt, (keptResult width (.inr rfl)).trans sizeAt,
    same flagBase (by decide)⟩

-- The full-width increment has already run when the one copy-width word is replaced.
/-- Gate the native gather row using the actual flag of its numbered half-wire. -/
private theorem maskedVisit_exec {n d r w ordinals count i rowBase dst flags : ℕ}
    {A : Level n d r} {K : Type} (N : A.Network K) (T : NativePreparedCDRawLookup.Arrays)
    (a : Arc n d r) (side flag : Bool)
    (x : Data 34) (fixed : Fixed x T ordinals count d (2 ^ r) side)
    (hCursor : x.regs cursor = i) (hRows : x.regs rows = rowBase) (hDest : x.regs dest = dst)
    (hFlags : x.regs flagBase = flags)
    (ordAt : x.mem (ordinals + i) = (arcNumber n d r a).val)
    (routeAt : x.mem (T.routes + (arcNumber n d r a).val) =
      (arcNumber n d r (A.route a)).val)
    (widthAt : x.mem (T.widths + (arcNumber n d r a).val) = N.width a)
    (routeFit : Fits w (T.routes + n * d * 2 ^ r))
    (widthFit : Fits w (T.widths + n * d * 2 ^ r))
    (hiddenFit : Fits w (T.hidden + n * 2 ^ r * (d + d)))
    (addrFit : Fits w (ordinals + i)) (rowsFit : Fits w (rowBase + 3))
    (destFit : Fits w (dst + N.width a)) (cursorFit : Fits w (i + 1))
    (flagsBefore : flags + n * 2 ^ r * (d + d) ≤ rowBase)
    (flagAt : x.mem (flags + halfWireOrdinal d (2 ^ r)
      (arcNumber n d r (if side then A.route a else a)).val side) = flag.toNat) :
    let endp := if side then A.route a else a
    let index := halfWireOrdinal d (2 ^ r) (arcNumber n d r endp).val side
    let source := x.mem (T.hidden + index)
    ∃ y, ExecWithin w maskedVisit x y 52 ∧ Fixed y T ordinals count d (2 ^ r) side ∧
      y.regs cursor = i + 1 ∧ y.regs rows = rowBase + 3 ∧ y.regs dest = dst + N.width a ∧
      y.regs flagBase = flags ∧
      y.mem = writeWords x.mem rowBase ![source, dst, N.width a * flag.toNat] := by
  intro endp index source
  obtain ⟨z, rawRun, stable, countAt, rowAt, destAt, memory, halfAt, widthAt', flagsAt⟩ :=
    visit_exec N T a side x fixed hCursor hRows hDest ordAt routeAt widthAt routeFit widthFit
      hiddenFit addrFit rowsFit destFit cursorFit
  have flagLow := (Nat.add_lt_add_left (NativePreparedCDRawLookup.halfWire_lt endp side)
    flags).trans_le flagsBefore
  have lookup : z.mem (flags + index) = flag.toNat := by
    rw [memory, writeWords_of_not_owns]
    · exact flagAt
    · change ¬(rowBase ≤ flags + index ∧ _)
      exact fun h => (Nat.not_lt_of_ge h.1) flagLow
  have flagsAt' := flagsAt.trans hFlags
  have flagFit := rowsFit.of_le (flagLow.le.trans (Nat.le_add_right ..))
  have flagLe : flag.toNat ≤ 1 := by cases flag <;> decide
  have widthLe : N.width a * flag.toNat ≤ N.width a :=
    (Nat.mul_le_mul_left _ flagLe).trans (Nat.mul_one _).le
  have copiedFit : Fits w (N.width a * flag.toNat) :=
    destFit.of_le (widthLe.trans (Nat.le_add_left ..))
  have oneAt : z.regs one = 1 := stable.2.2.1
  let y0 := (z.set r0 (flags + index)).set r1 flag.toNat
  let y1 := (y0.set r2 (N.width a * flag.toNat)).set r0 (rowBase + 2)
  let y : Data 34 := ⟨y1.regs, Function.update z.mem (rowBase + 2) (N.width a * flag.toNat)⟩
  have lastFit : Fits w (rowBase + 2) := rowsFit.of_le (by omega)
  have sub : rowBase + 3 - 1 = rowBase + 2 := by omega
  have patch : ExecWithin w applyMask z y 5 := by
    dsimp only [index, endp] at lookup flagFit
    wram_exec [applyMask, flagsAt', halfAt, flagFit, lookup, widthAt', copiedFit, rowAt,
      oneAt, lastFit, sub, y, y1, y0]
    rfl
  have keep (k : Fin 34) (hk : 20 ≤ k.val) : y.regs k = z.regs k :=
    patch.regs_eq (Code.preserves_of_preservesAllPred
      (P := fun k => 20 ≤ k.val) (by decide) k hk)
  have allStable : Fixed y T ordinals count d (2 ^ r) side :=
    stable.transfer fun k hk => keep k (by omega)
  refine ⟨y, rawRun.seq patch, allStable, (keep _ (by decide)).trans countAt,
    (keep _ (by decide)).trans rowAt, (keep _ (by decide)).trans destAt,
    (keep _ (by decide)).trans flagsAt', ?_⟩
  change Function.update z.mem (rowBase + 2) (N.width a * flag.toNat) = _
  rw [memory, writeWords_succ, Function.update_idem, writeWords_succ]
  rfl

/-- Actual raw input address at a selected oriented old departure or arrival. -/
def rawPointer {n d r : ℕ} {A : Level n d r} (T : NativePreparedCDRawLookup.Arrays)
    (side : Bool) (mem : ℕ → ℕ) (a : Arc n d r) : ℕ :=
  let endp := if side then A.route a else a
  mem (T.hidden + halfWireOrdinal d (2 ^ r) (arcNumber n d r endp).val side)

/-- The pointer of an oriented half-wire is unchanged if the hidden table is in the
preserved prefix of memory. -/
theorem rawPointer_of_prefix {n d r limit : ℕ} {A : Level n d r}
    {T : NativePreparedCDRawLookup.Arrays} {mem next : ℕ → ℕ}
    (hidden : T.hidden + n * 2 ^ r * (d + d) ≤ limit)
    (same : ∀ addr < limit, next addr = mem addr) (side : Bool) (a : Arc n d r) :
    rawPointer (A := A) T side next a = rawPointer (A := A) T side mem a := by
  apply same
  exact (Nat.add_lt_add_left (NativePreparedCDRawLookup.halfWire_lt
    (if side then A.route a else a) side) _).trans_le hidden

/-- A payload bit is preserved when both the pointer table and the word lie in the prefix. -/
theorem rawBit_of_prefix {n d r limit width : ℕ} {A : Level n d r}
    {T : NativePreparedCDRawLookup.Arrays} {mem next : ℕ → ℕ} {side : Bool} {a : Arc n d r}
    (hidden : T.hidden + n * 2 ^ r * (d + d) ≤ limit)
    (same : ∀ addr < limit, next addr = mem addr)
    (word : rawPointer (A := A) T side mem a + width ≤ limit) (i : Fin width) :
    next (rawPointer (A := A) T side next a + i.val) =
      mem (rawPointer (A := A) T side mem a + i.val) := by
  rw [rawPointer_of_prefix hidden same]
  exact same _ ((Nat.add_lt_add_left i.isLt _).trans_le word)

private def visitFor (masked : Bool) : Code .exact 34 :=
  if masked then maskedVisit else visit

private def initialFor (masked : Bool) (T : NativePreparedCDRawLookup.Arrays)
    (d h ordinals rowBase dst count flags : ℕ) (side : Bool) (mem : ℕ → ℕ) : Data 34 :=
  if masked then maskedInitial T d h ordinals rowBase dst count flags side mem
  else initial T d h ordinals rowBase dst count side mem

private def copyWidths {α : Type} {q : ℕ} (layout : FieldTape α q)
    (masked : Bool) (enabled : Fin q → Bool) (i : Fin q) : ℕ :=
  if masked then layout.lengths i * (enabled i).toNat else layout.lengths i

-- The prefix and original source tables stay coupled through all native loop visits.
private theorem execFor {n d r q w : ℕ} {A : Level n d r} {K α : Type}
    (N : A.Network K) (T : NativePreparedCDRawLookup.Arrays) (layout : FieldTape α q)
    (arcs : Fin q → Arc n d r) (side masked : Bool) (ordinals rowBase scratch flags : ℕ)
    (mem : ℕ → ℕ) (enabled : Fin q → Bool)
    (ordAt : ∀ i, mem (ordinals + i.val) = (arcNumber n d r (arcs i)).val)
    (routesAt : ∀ e, mem (T.routes + (arcNumber n d r e).val) =
      (arcNumber n d r (A.route e)).val)
    (widthsAt : ∀ e, mem (T.widths + (arcNumber n d r e).val) = N.width e)
    (lengths : ∀ i, layout.lengths i = N.width (arcs i))
    (ordBefore : ordinals + q ≤ rowBase) (routeBefore : T.routes + n * d * 2 ^ r ≤ rowBase)
    (widthBefore : T.widths + n * d * 2 ^ r ≤ rowBase)
    (hiddenBefore : T.hidden + n * 2 ^ r * (d + d) ≤ rowBase)
    (flagsBefore : masked = true → flags + n * 2 ^ r * (d + d) ≤ rowBase)
    (flagsAt : masked = true → ∀ i, mem (flags + halfWireOrdinal d (2 ^ r)
      (arcNumber n d r (if side then A.route (arcs i) else arcs i)).val side) =
      (enabled i).toNat)
    (rowsBefore : rowBase + 3 * q ≤ scratch) (room : Fits w (scratch + layout.extent))
    (sourceBefore : ∀ i,
      rawPointer (A := A) T side mem (arcs i) + layout.lengths i ≤ rowBase) :
    ∃ y, ExecWithin w (.loop (.lt cursor stop) (visitFor masked))
      (initialFor masked T d (2 ^ r) ordinals rowBase scratch q flags side mem) y
      ((if masked then 54 else 49) * q + 2) ∧
      TerminalRecordGather.GappedRowImage layout rowBase scratch y.mem
        (fun i => rawPointer (A := A) T side mem (arcs i)) (copyWidths layout masked enabled) ∧
      ∀ b, b < rowBase ∨ rowBase + 3 * q ≤ b → y.mem b = mem b := by
  let x := initialFor masked T d (2 ^ r) ordinals rowBase scratch q flags side mem
  let source (i : Fin q) := rawPointer (A := A) T side mem (arcs i)
  let prefixWidth (k : ℕ) := ∑ j : Fin k, if h : j.val < q then layout.lengths ⟨j.val, h⟩ else 0
  let copied := copyWidths layout masked enabled
  let fields (i : Fin q) : Fin 3 → ℕ :=
    ![source i, TerminalRecordGather.destination layout scratch i, copied i]
  let I (z : Data 34) : Prop :=
    Fixed z T ordinals q d (2 ^ r) side ∧
    z.regs flagBase = (if masked then flags else 0) ∧
    z.regs rows = rowBase + 3 * z.regs cursor ∧
    z.regs dest = scratch + prefixWidth (z.regs cursor)
  have prefixAt (i : Fin q) : prefixWidth i.val = (layout.numberedSlice i).start := by
    change prefixWidth i.val = Packing.offset layout.lengths id i
    rw [Packing.offset_id_eq_sum]
    exact Finset.sum_congr rfl fun j _ => dite_eq_left (j.isLt.trans i.isLt)
  have initCursor : x.regs cursor = 0 := by cases masked <;> rfl
  have initMem : x.mem = mem := by cases masked <;> rfl
  have start : I x := by
    dsimp only [I]
    rw [initCursor]
    simp only [Nat.mul_zero, prefixWidth, Finset.univ_eq_empty, Finset.sum_empty, Nat.add_zero]
    cases masked <;> exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
  obtain ⟨y, run, cells, frame⟩ := ExecWithin.loop_writeWords
    (ticks := if masked then 52 else 47) (visitFor masked) cursor stop x rowBase mem fields
    I start initCursor initMem (fun _ ok => ok.1.1) (by
      intro z ok frame go
      obtain ⟨fixed, flag, atRows, atTarget⟩ := ok
      let i : Fin q := ⟨z.regs cursor, go⟩
      let row := rowBase + 3 * i.val
      let target := TerminalRecordGather.destination layout scratch i
      have ilt := i.isLt
      have index : z.regs cursor = i.val := rfl
      have atDest : z.regs dest = target := by
        rw [atTarget, index, prefixAt]
        rfl
      have read {base count : ℕ} (before : base + count ≤ rowBase) (j : Fin count) :
          z.mem (base + j.val) = mem (base + j.val) :=
        frame _ (Or.inl ((Nat.add_lt_add_left j.isLt base).trans_le before))
      let arc := arcNumber n d r (arcs i)
      have readBranch := (read ordBefore i).trans (ordAt i)
      have readRoute := (read routeBefore arc).trans (routesAt (arcs i))
      have readWidth := (read widthBefore arc).trans (widthsAt (arcs i))
      have destFit : Fits w (target + N.width (arcs i)) := by
        apply room.of_le
        have endpoint := (layout.numberedSlice i).endpoint
        rw [← lengths]
        unfold target TerminalRecordGather.destination
        omega
      let endp := if side then A.route (arcs i) else arcs i
      let halfAt := halfWireOrdinal d (2 ^ r) (arcNumber n d r endp).val side
      let half : Fin (n * 2 ^ r * (d + d)) :=
        ⟨halfAt, NativePreparedCDRawLookup.halfWire_lt endp side⟩
      have sourceAt : z.mem (T.hidden + halfAt) = source i := read hiddenBefore half
      have bounded (a : ℕ) (ha : a ≤ rowBase) : Fits w a := room.of_le (by omega)
      have rowAt : z.regs rows = row := atRows
      have rowFit : Fits w (row + 3) := room.of_le (by dsimp only [row]; omega)
      have nextFit : Fits w (i.val + 1) := room.of_le (by omega)
      have addrFit : Fits w (ordinals + i.val) := bounded _ (by omega)
      obtain ⟨y, run, yFixed, yIndex, yRows, yTarget, yFlag, memory⟩ :
          ∃ y, ExecWithin w (visitFor masked) z y (if masked then 52 else 47) ∧
            Fixed y T ordinals q d (2 ^ r) side ∧
            y.regs cursor = i.val + 1 ∧ y.regs rows = row + 3 ∧
            y.regs dest = target + N.width (arcs i) ∧
            y.regs flagBase = (if masked then flags else 0) ∧
            y.mem = writeWords z.mem row ![source i, target, copied i] := by
        cases h : masked
        · obtain ⟨y, run, stable, atIndex, atRow, atDest, memory, _, _, keepFlag⟩ :=
            visit_exec N T (arcs i) side z fixed index rowAt atDest
              readBranch readRoute readWidth (bounded _ routeBefore) (bounded _ widthBefore)
              (bounded _ hiddenBefore) addrFit rowFit destFit nextFit
          have memory' : y.mem = writeWords z.mem row ![source i, target, copied i] := by
            change y.mem = writeWords z.mem row
              ![source i, target, copyWidths layout masked enabled i]
            rw [memory, ← lengths, sourceAt, copyWidths, h]
            rfl
          have kept : y.regs flagBase = 0 := (keepFlag.trans flag).trans
            (ite_eq_right (fun H => by simp only [h, Bool.false_eq_true] at H))
          exact ⟨y, run, stable, atIndex, atRow, atDest, kept, memory'⟩
        · have actualFlag : z.regs flagBase = flags := flag.trans (ite_eq_left h)
          have flagsLow : flags + n * 2 ^ r * (d + d) ≤ row :=
            (flagsBefore h).trans (Nat.le_add_right ..)
          have flagRead : z.mem (flags + halfAt) = (enabled i).toNat :=
            (read (flagsBefore h) half).trans (flagsAt h i)
          obtain ⟨y, run, stable, atIndex, atRow, atDest, keepFlag, memory⟩ :=
            maskedVisit_exec N T (arcs i) side (enabled i) z fixed index rowAt atDest actualFlag
              readBranch readRoute readWidth (bounded _ routeBefore) (bounded _ widthBefore)
              (bounded _ hiddenBefore) addrFit rowFit destFit nextFit flagsLow flagRead
          have memory' : y.mem = writeWords z.mem row ![source i, target, copied i] := by
            change y.mem = writeWords z.mem row
              ![source i, target, copyWidths layout masked enabled i]
            rw [memory, ← lengths, sourceAt, copyWidths, ite_eq_left h]
          exact ⟨y, run, stable, atIndex, atRow, atDest, keepFlag, memory'⟩
      refine ⟨y, run, ⟨yFixed, yFlag, ?_, ?_⟩, yIndex, memory⟩
      · rw [yRows, yIndex]
        omega
      · rw [yTarget, ← lengths, yIndex]
        have step : prefixWidth (i.val + 1) = prefixWidth i.val + layout.lengths i := by
          simp only [prefixWidth, Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last,
            dite_eq_left i.isLt]
        rw [step, prefixAt]
        exact Nat.add_assoc ..)
  have copyBound (i : Fin q) : copied i ≤ layout.lengths i := by
    simp only [copied, copyWidths]
    split
    · exact (Nat.mul_le_mul_left _ (Bool.toNat_le _)).trans (Nat.mul_one _).le
    · exact le_rfl
  refine ⟨y, ?_, ⟨rowsBefore, ?_, copyBound, ?_, ?_, ?_⟩, frame⟩
  · cases masked <;> exact run
  · intro i
    exact (Nat.add_le_add_left (copyBound i) _).trans
      ((sourceBefore i).trans ((Nat.le_add_right ..).trans rowsBefore))
  · exact fun i => cells i 0
  · exact fun i => cells i 1
  · exact fun i => cells i 2

/-- Emit the complete gather descriptor from the ordered physical old arc tape. -/
theorem exec {n d r q w : ℕ} {A : Level n d r} {K α : Type}
    (N : A.Network K) (T : NativePreparedCDRawLookup.Arrays) (layout : FieldTape α q)
    (arcs : Fin q → Arc n d r) (side : Bool) (ordinals rowBase scratch : ℕ) (mem : ℕ → ℕ)
    (ordAt : ∀ i, mem (ordinals + i.val) = (arcNumber n d r (arcs i)).val)
    (routesAt : ∀ e, mem (T.routes + (arcNumber n d r e).val) =
      (arcNumber n d r (A.route e)).val)
    (widthsAt : ∀ e, mem (T.widths + (arcNumber n d r e).val) = N.width e)
    (lengths : ∀ i, layout.lengths i = N.width (arcs i))
    (ordBefore : ordinals + q ≤ rowBase) (routeBefore : T.routes + n * d * 2 ^ r ≤ rowBase)
    (widthBefore : T.widths + n * d * 2 ^ r ≤ rowBase)
    (hiddenBefore : T.hidden + n * 2 ^ r * (d + d) ≤ rowBase)
    (rowsBefore : rowBase + 3 * q ≤ scratch) (room : Fits w (scratch + layout.extent))
    (sourceBefore : ∀ i,
      rawPointer (A := A) T side mem (arcs i) + layout.lengths i ≤ rowBase) :
    ∃ y, ExecWithin w code (initial T d (2 ^ r) ordinals rowBase scratch q side mem) y
        (49 * q + 2) ∧
      TerminalRecordGather.RowImage layout rowBase scratch y.mem
        (fun i => rawPointer (A := A) T side mem (arcs i)) ∧
      ∀ b, b < rowBase ∨ rowBase + 3 * q ≤ b → y.mem b = mem b := by
  obtain ⟨y, run, image, frame⟩ := execFor N T layout arcs side false ordinals rowBase
    scratch 0 mem (fun _ => true)
    ordAt routesAt widthsAt lengths ordBefore routeBefore widthBefore hiddenBefore
    (fun h => by cases h) (fun h => by cases h)
    rowsBefore room sourceBefore
  exact ⟨y, run, ⟨image.before, image.sourceBefore, image.sourceWord, image.destinationWord,
    image.widthWord⟩, frame⟩

/-- Emit all actual field destinations and only the selected copy widths from live flags. -/
theorem masked_exec {n d r q w : ℕ} {A : Level n d r} {K α : Type}
    (N : A.Network K) (T : NativePreparedCDRawLookup.Arrays) (layout : FieldTape α q)
    (arcs : Fin q → Arc n d r) (side : Bool) (ordinals rowBase scratch flags : ℕ)
    (mem : ℕ → ℕ) (enabled : Fin q → Bool)
    (ordAt : ∀ i, mem (ordinals + i.val) = (arcNumber n d r (arcs i)).val)
    (routesAt : ∀ e, mem (T.routes + (arcNumber n d r e).val) =
      (arcNumber n d r (A.route e)).val)
    (widthsAt : ∀ e, mem (T.widths + (arcNumber n d r e).val) = N.width e)
    (lengths : ∀ i, layout.lengths i = N.width (arcs i))
    (ordBefore : ordinals + q ≤ rowBase) (routeBefore : T.routes + n * d * 2 ^ r ≤ rowBase)
    (widthBefore : T.widths + n * d * 2 ^ r ≤ rowBase)
    (hiddenBefore : T.hidden + n * 2 ^ r * (d + d) ≤ rowBase)
    (flagsBefore : flags + n * 2 ^ r * (d + d) ≤ rowBase)
    (flagsAt : ∀ i, mem (flags + halfWireOrdinal d (2 ^ r)
      (arcNumber n d r (if side then A.route (arcs i) else arcs i)).val side) =
      (enabled i).toNat)
    (rowsBefore : rowBase + 3 * q ≤ scratch) (room : Fits w (scratch + layout.extent))
    (sourceBefore : ∀ i,
      rawPointer (A := A) T side mem (arcs i) + layout.lengths i ≤ rowBase) :
    ∃ y, ExecWithin w maskedCode
      (maskedInitial T d (2 ^ r) ordinals rowBase scratch q flags side mem) y (54 * q + 2) ∧
      TerminalRecordGather.GappedRowImage layout rowBase scratch y.mem
        (fun i => rawPointer (A := A) T side mem (arcs i))
        (fun i => layout.lengths i * (enabled i).toNat) ∧
      ∀ b, b < rowBase ∨ rowBase + 3 * q ≤ b → y.mem b = mem b := by
  exact execFor N T layout arcs side true ordinals rowBase scratch flags mem enabled
    ordAt routesAt widthsAt lengths ordBefore routeBefore widthBefore hiddenBefore
    (fun _ => flagsBefore) (fun _ => flagsAt)
    rowsBefore room sourceBefore

end NativePreparedABGatherRows

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep
