/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryRefreshGraphWords
public import CslibFrontier.Computability.WordRAM.ArraySum
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeKeyRows
import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.ExactNotation
import CslibFrontier.Computability.WordRAM.PreservesMask
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-!
# Emit all dense widths of the actual restored term

The external widths sum the old consecutive segments. For an internal arc,
a fixed public port-template word addresses its raw selected payload. The
selected region supplies its copy count and header width. Padding writes zero.

`NativeDartScan.exec` supplies the common decoder and traversal for this pass and the route
pass. `NativeDartScan.readBundle` and `NativeDartScan.readTemplate` justify their shared inputs.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.RefreshNumbering

open WordRAM BitString PortRefresh RotationMap ShrinkVertexStep

/-- The flattened address of a row and column lies within the table. -/
theorem NativeWidths.rowIndex {v d : ℕ} (x : Fin v) (i : Fin d) :
    x.val * d + i.val < v * d := by
  simpa only [Nat.mul_comm d] using Nat.mul_add_lt_mul_of_lt_of_lt x.isLt i.isLt

namespace NativeDartScan

/-- Split the dense dart index into the numbered node, slot and suffix lane. -/
@[expose] def decode {R : ℕ} (cursor lanes degree scratch slotAt node suffix : Fin R) :
    Code .exact R := ram_exact[
  suffix ← cursor % lanes; scratch ← cursor / lanes;
  slotAt ← scratch % degree; node ← scratch / degree]

/-- Scan the restored darts in their numbered order. A visit after decoding sees the input
tables below `base` and writes the value of the decoded dart. Decoding takes four instructions,
and the loop charges two more per dart. -/
theorem exec {R n p r restored pad w ticks base : ℕ} {D : Type}
    (slots : Slot D pad ≃ Fin restored)
    (cursor stop lanes degree scratch slotAt node suffix : Fin R)
    (body : Code .exact R) (word : Arc (n * 2 ^ p) restored r → ℕ)
    (x : Data R) (stable : Fin R → Prop)
    (init : x.regs cursor = 0 ∧ x.regs stop = n * 2 ^ p * restored * 2 ^ r ∧
      x.regs lanes = 2 ^ r ∧ x.regs degree = restored)
    (distinct : Function.Injective ![cursor, lanes, degree, scratch, slotAt, node, suffix])
    (fixed : stable stop ∧ stable lanes ∧ stable degree)
    (keep : ∀ k, stable k →
      ((decode cursor lanes degree scratch slotAt node suffix).seq body).Preserves k)
    (room : Fits w (base + n * 2 ^ p * restored * 2 ^ r))
    (emit : ∀ (v : Fin n) (port : Fin (2 ^ p)) (s : Slot D pad) (g : BitString r) (a : Data R),
      let dart := restoredDart slots (v, port) g s
      let i := arcNumber _ _ _ dart
      let packed := (finProdFinEquiv (v, port)).val
      let loc := (slots s).val
      let ng := (equivFin r g).val
      a.regs cursor = i.val → a.regs slotAt = loc →
      a.regs node = packed → a.regs suffix = ng →
      (∀ k, stable k → a.regs k = x.regs k) → (∀ addr < base, a.mem addr = x.mem addr) →
      Fits w (base + i.val) → Fits w (i.val + 1) →
      ∃ y, ExecWithin w body a y ticks ∧ y.regs cursor = i.val + 1 ∧
        y.mem = Function.update a.mem (base + i.val) (word dart)) :
    ∃ y, ExecWithin w (.loop (.lt cursor stop)
        (.seq (decode cursor lanes degree scratch slotAt node suffix) body)) x y
        ((ticks + 6) * (n * 2 ^ p * restored * 2 ^ r) + 2) ∧
      (∀ a, y.mem (base + (arcNumber _ _ _ a).val) = word a) ∧
      ∀ a, a < base ∨ base + n * 2 ^ p * restored * 2 ^ r ≤ a → y.mem a = x.mem a := by
  obtain ⟨start, limit, countLanes, degreeEq⟩ := init
  obtain ⟨fixedStop, fixedLanes, fixedDegree⟩ := fixed
  let ordinal := arcNumber (n * 2 ^ p) restored r
  let config (z : Data R) := ∀ k, stable k → z.regs k = x.regs k
  let visit := (decode cursor lanes degree scratch slotAt node suffix).seq body
  have step (z : Data R) (i : Fin (n * 2 ^ p * restored * 2 ^ r)) (ix : z.regs cursor = i.val)
      (cfg : config z) (frame : ∀ addr < base, z.mem addr = x.mem addr) :
      ∃ y, ExecWithin w visit z y (ticks + 4) ∧ y.regs cursor = i.val + 1 ∧ config y ∧
        y.mem = Function.update z.mem (base + i.val) (word (ordinal.symm i)) := by
    obtain ⟨v, port, s, g, self, readNode, readSlot, readSuffix⟩ :=
      exists_restoredDart_decode (n := n) (p := p) (r := r) slots i
    let bank : Fin 7 → Fin R := ![cursor, lanes, degree, scratch, slotAt, node, suffix]
    have inj : Function.Injective bank := distinct
    have idx : z.regs (bank 0) = i.val := ix
    have lanesAt : z.regs (bank 1) = 2 ^ r := (cfg lanes fixedLanes).trans countLanes
    have degreeAt : z.regs (bank 2) = restored := (cfg degree fixedDegree).trans degreeEq
    have fits := room.of_le (i.isLt.le.trans (Nat.le_add_left _ base))
    have qFit := fits.of_le (Nat.div_le_self i.val (2 ^ r))
    have pos := (Nat.two_pow_pos r).ne'
    have outPos := (Nat.zero_lt_of_lt (slots s).isLt).ne'
    obtain ⟨a, dec, amem, aCur, aSlot, aNode, aSuffix⟩ :
        ∃ a, ExecWithin w (decode (bank 0) (bank 1) (bank 2) (bank 3) (bank 4) (bank 5)
          (bank 6)) z a 4 ∧ a.mem = z.mem ∧ a.regs (bank 0) = i.val ∧
          a.regs (bank 4) = (slots s).val ∧ a.regs (bank 5) = (finProdFinEquiv (v, port)).val ∧
          a.regs (bank 6) = (equivFin r g).val := by
      wram_exec [decode, idx, lanesAt, degreeAt, pos, outPos, qFit,
        qFit.of_le (Nat.mod_le _ restored), fits.of_le (Nat.mod_le _ (2 ^ r)),
        qFit.of_le (Nat.div_le_self _ restored)]
      wram_simp [idx]
      exact ⟨readSlot, readNode, readSuffix⟩
    change ExecWithin w (decode cursor lanes degree scratch slotAt node suffix) z a 4 at dec
    have arg : config a := fun k hk => (dec.regs_eq (keep k hk).1).trans (cfg k hk)
    have below (addr : ℕ) (ha : addr < base) : a.mem addr = x.mem addr :=
      (congrFun amem addr).trans (frame addr ha)
    have addrFit := room.of_le (Nat.add_le_add_left i.isLt.le base)
    have stepFit := room.of_le (Nat.succ_le_of_lt (i.isLt.trans_le (Nat.le_add_left _ base)))
    have num := ordinal.symm_apply_eq.mp self
    rw [num] at aCur addrFit stepFit ⊢
    rw [Equiv.symm_apply_apply]
    obtain ⟨y, out, tick, write⟩ :=
      emit v port s g a aCur aSlot aNode aSuffix arg below addrFit stepFit
    let full := dec.seq out
    refine ⟨y, full.mono (Nat.add_comm 4 ticks).le, tick, ?_, ?_⟩
    · exact fun k hk => (full.regs_eq (keep k hk)).trans (cfg k hk)
    · rw [write, amem]
  obtain ⟨y, run, _, table, frame⟩ := PlacementTable.scatterWords (base := base)
    cursor stop visit (Equiv.refl _) (fun i => word (ordinal.symm i)) config x start
    (fun _ _ => rfl) (fun _ cfg => (cfg stop fixedStop).trans limit) step
  refine ⟨y, run, ?_, frame⟩
  intro a
  simpa only [Equiv.refl_apply, Equiv.symm_apply_apply] using table (ordinal a)

/-- A bundle occupies consecutive old table cells. All intermediate addresses and the
exclusive end of the bundle fit before the output table. -/
theorem readBundle {n p r w src base : ℕ} {mem mem' : ℕ → ℕ}
    {word : Arc n (2 ^ p) (p + r) → ℕ} (a : Fin n × Fin (2 ^ p)) (g : BitString r)
    (room : Fits w base) (before : src + n * 2 ^ p * 2 ^ (p + r) ≤ base)
    (below : ∀ i < base, mem' i = mem i)
    (old : ∀ e, mem (src + (arcNumber _ _ _ e).val) = word e) :
    let first := positionWord a g * 2 ^ p
    let addr := src + first
    Fits w ((finProdFinEquiv a).val * 2 ^ r) ∧ Fits w (positionWord a g) ∧
      Fits w first ∧ Fits w addr ∧ Fits w (addr + 2 ^ p) ∧
      ∀ k, mem' (addr + k.val) = word (oldDart a g k) := by
  intro first addr
  have idx : positionWord a g < n * 2 ^ p * 2 ^ r :=
    NativeWidths.rowIndex (finProdFinEquiv a) (equivFin r g)
  have last := Nat.mul_le_mul_right (2 ^ p) (Nat.succ_le_of_lt idx)
  rw [Nat.succ_mul, Nat.mul_assoc (n * 2 ^ p), Nat.mul_comm (2 ^ r) (2 ^ p), ← pow_add] at last
  have bound : addr + 2 ^ p ≤ base :=
    (Nat.add_assoc src first _).le.trans ((Nat.add_le_add_left last src).trans before)
  have endFit := room.of_le bound
  have addrFit := endFit.of_le (Nat.le_add_right addr _)
  have firstFit := addrFit.of_le (Nat.le_add_left first _)
  have rowFit := firstFit.of_le (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos p))
  refine ⟨rowFit.of_le (Nat.le_add_right ..), rowFit, firstFit, addrFit, endFit, fun k => ?_⟩
  rw [below _ ((Nat.add_lt_add_left k.isLt addr).trans_le bound), ← old, oldDart_word]
  exact congrArg mem (Nat.add_assoc ..)

/-- The slot of a local wire differs from the external slot. The port-template lookup and
all its address calculations lie below the output table. -/
theorem readTemplate {D : Type} {d restored pad w src base tag : ℕ} {mem mem' : ℕ → ℕ}
    (slots : Slot D pad ≃ Fin restored) (port : Fin d) (s : D ⊕ Fin pad)
    (room : Fits w base) (before : src + d * restored ≤ base)
    (below : ∀ i < base, mem' i = mem i)
    (entry : mem (src + (port.val * restored + (slots (.inr s)).val)) = tag) :
    let loc := (slots (.inr s)).val
    let off := port.val * restored + loc
    loc ≠ (slots (.inl ())).val ∧ Fits w port.val ∧ Fits w (port.val * restored) ∧
      Fits w off ∧ Fits w (src + off) ∧ mem' (src + off) = tag := by
  intro loc off
  have small := (Nat.add_lt_add_left (NativeWidths.rowIndex port (slots (.inr s))) src).trans_le
    before
  have addrFit := room.of_le small.le
  have offFit := addrFit.of_le (Nat.le_add_left off src)
  have mulFit := offFit.of_le (Nat.le_add_right (port.val * restored) loc)
  have pos := Nat.zero_lt_of_lt (slots (.inr s)).isLt
  refine ⟨?_, mulFit.of_le (Nat.le_mul_of_pos_right _ pos), mulFit, offFit, addrFit,
    (below _ small).trans entry⟩
  exact fun h => Sum.inr_ne_inl (slots.injective (Fin.ext h))

end NativeDartScan

namespace NativeWidths

/-- Width inputs and one fresh dense output array for the restored term. -/
structure Arrays where
  oldWidth : ℕ
  template : ℕ
  header : ℕ
  payload : ℕ
  width : ℕ

variable {n p r restored pad edges : ℕ} {D : Type}

private abbrev cursor : Fin 28 := 0
private abbrev stop : Fin 28 := 1
private abbrev lanes : Fin 28 := 2
private abbrev portsCount : Fin 28 := 3
private abbrev degree : Fin 28 := 4
private abbrev oldWidth : Fin 28 := 5
private abbrev template : Fin 28 := 6
private abbrev headers : Fin 28 := 7
private abbrev payload : Fin 28 := 8
private abbrev target : Fin 28 := 9
private abbrev external : Fin 28 := 10
private abbrev localSpan : Fin 28 := 11
private abbrev one : Fin 28 := 12
private abbrev zero : Fin 28 := 13
private abbrev scratch : Fin 28 := 14
private abbrev slotAt : Fin 28 := 15
private abbrev node : Fin 28 := 16
private abbrev suffix : Fin 28 := 17
private abbrev ptr : Fin 28 := 18
private abbrev index : Fin 28 := 19
private abbrev header : Fin 28 := 20
private abbrev tag : Fin 28 := 21
private abbrev result : Fin 28 := 22
private abbrev sumBank : Fin 5 → Fin 28 := Fin.natAdd 23
private abbrev sumStart : Fin 28 := sumBank 0
private abbrev sumEnd : Fin 28 := sumBank 1
private abbrev sumOne : Fin 28 := sumBank 2
private abbrev sumValue : Fin 28 := sumBank ArraySum.result

private def prepareSum : Code .exact 28 := ram_exact[
  sumStart ← node * lanes; sumStart ← sumStart + suffix; sumStart ← sumStart * portsCount;
  sumStart ← oldWidth + sumStart; sumEnd ← sumStart + portsCount; sumOne ← one; sumValue ← zero]

private def externalWidth : Code .exact 28 := .seq prepareSum
  (.seq (ArraySum.code.rename sumBank) (.op (.copy result sumValue)))

private def lookupTag : Code .exact 28 := ram_exact[
  ptr ← node % portsCount; ptr ← ptr * degree; ptr ← ptr + slotAt; ptr ← template + ptr;
  tag ← *ptr]

private def internalWidth : Code .exact 28 := ram_exact[
  index ← node / portsCount; index ← index * lanes; index ← index + suffix;
  ptr ← index + index; ptr ← headers + ptr; header ← *ptr; ptr ← ptr + one; ptr ← *ptr;
  header ← header * ptr; ptr ← index * localSpan; tag ← tag - one; ptr ← ptr + tag;
  ptr ← payload + ptr; result ← *ptr; result ← header + result]

private def localWidth : Code .exact 28 := .seq lookupTag
  (.branch (.eq tag zero) (.op (.copy result zero)) internalWidth)

private def computeWidth : Code .exact 28 := .branch (.eq slotAt external) externalWidth localWidth

private def store : Code .exact 28 := ram_exact[
  ptr ← target + cursor; *ptr ← result; cursor ← cursor + one]

private def visit : Code .exact 28 :=
  .seq (NativeDartScan.decode cursor lanes degree scratch slotAt node suffix)
    (.seq computeWidth store)

/-- One program computes all restored width words in dense numbered order. -/
def code : Code .exact 28 := .loop (.lt cursor stop) visit

/-- The input contains only public table addresses and dimensions. -/
@[expose] def initial (T : Arrays) (n p r restored edges externalSlot : ℕ) (mem : ℕ → ℕ) :
    Data 28 :=
  ⟨![0, n * 2 ^ p * restored * 2 ^ r, 2 ^ r, 2 ^ p, restored, T.oldWidth,
      T.template, T.header, T.payload, T.width, externalSlot, 2 ^ p * edges, 1, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], mem⟩

/-- The public payload numbering is positive on internal arcs and zero elsewhere. -/
def payloadTag (slots : Slot D pad ≃ Fin restored)
    (edgeNumbers : D ≃ Fin edges)
    (port : Fin (2 ^ p)) (slot : Fin restored) : ℕ :=
  match slots.symm slot with
  | .inl _ | .inr (.inr _) => 0
  | .inr (.inl edge) => port.val * edges + (edgeNumbers edge).val + 1

/-- Selected header and raw internal payload fields of the actual term. -/
structure Selected {K : Type} [Field K] {L : Level n (2 ^ p) (p + r)} {N : L.Network K}
    {ports : RotationMap (Fin (2 ^ p)) D} (term : (plan L N).PortTerm (G := ports) (K := K))
    (edgeNumbers : D ≃ Fin edges) (T : Arrays) (mem : ℕ → ℕ) : Prop where
  copies (v : Fin n) (g : BitString r) :
    mem (T.header + 2 * (v.val * 2 ^ r + (equivFin r g).val)) = (term.template (v, g)).copies
  headerWidth (v : Fin n) (g : BitString r) :
    mem (T.header + 2 * (v.val * 2 ^ r + (equivFin r g).val) + 1) =
      (term.template (v, g)).headerWidth
  payload (v : Fin n) (g : BitString r) (port : Fin (2 ^ p)) (edge : D) :
    mem (T.payload + ((v.val * 2 ^ r + (equivFin r g).val) * (2 ^ p * edges) +
      (port.val * edges + (edgeNumbers edge).val))) = (term.template (v, g)).payload (port, edge)

/-- All width data is installed before the fresh numbered output. -/
structure Below (T : Arrays) (n p r restored edges : ℕ) : Prop where
  oldWidth : T.oldWidth + n * 2 ^ p * 2 ^ (p + r) ≤ T.width
  template : T.template + 2 ^ p * restored ≤ T.width
  header : T.header + 2 * (n * 2 ^ r) ≤ T.width
  payload : T.payload + (n * 2 ^ r) * (2 ^ p * edges) ≤ T.width

variable {K : Type} [Field K] (L : Level n (2 ^ p) (p + r)) (N : L.Network K)
  (ports : RotationMap (Fin (2 ^ p)) D) (hn : 2 ≤ 2 ^ p)
  (nl : ∀ v i, ports.neighbor v i ≠ v) (slots : Slot D pad ≃ Fin restored)
  (term : (plan L N).PortTerm (G := ports) (K := K))

/-- The fixed refresh width program uses the exact preceding widths and selected term fields. -/
theorem exec {w : ℕ} (edgeNumbers : D ≃ Fin edges) (T : Arrays) (mem : ℕ → ℕ)
    (old : ∀ a, mem (T.oldWidth + (arcNumber _ _ _ a).val) = N.width a)
    (table : ∀ (port : Fin (2 ^ p)) (slot : Fin restored),
      mem (T.template + (port.val * restored + slot.val)) = payloadTag slots edgeNumbers port slot)
    (selected : Selected term edgeNumbers T mem) (before : Below T n p r restored edges)
    (room : Fits w (T.width + n * 2 ^ p * restored * 2 ^ r))
    (wordFit : ∀ e, Fits w ((termNetwork L N hn nl slots term).width e)) :
    ∃ y, ExecWithin w code (initial T n p r restored edges (slots (.inl ())).val mem) y
      ((5 * 2 ^ p + 33) * (n * 2 ^ p * restored * 2 ^ r) + 2) ∧
      (∀ a, y.mem (T.width + (arcNumber _ _ _ a).val) =
        (termNetwork L N hn nl slots term).width a) ∧
      ∀ a, a < T.width ∨ T.width + n * 2 ^ p * restored * 2 ^ r ≤ a → y.mem a = mem a := by
  let d := 2 ^ p
  let h := 2 ^ r
  let ext := (slots (.inl ())).val
  let arcs := n * d * restored * h
  let x := initial T n p r restored edges ext mem
  let value := (termNetwork L N hn nl slots term).width
  have dPos : 0 < d := Nat.two_pow_pos _
  have hPos : 0 < h := Nat.two_pow_pos _
  have baseFit := room.of_le (Nat.le_add_right T.width arcs)
  have headerEnd : T.header + 2 * (n * h) ≤ T.width := before.header
  let stable (k : Fin 28) := 1 ≤ k.val ∧ k.val ≤ 13
  exact NativeDartScan.exec (n := n) (p := p) (r := r) (ticks := 5 * d + 27) slots
    cursor stop lanes degree scratch slotAt node suffix (.seq computeWidth store) value x stable
    ⟨rfl, rfl, rfl, rfl⟩ (by decide) (by decide)
    (Code.preserves_of_preservesAllPred (P := stable) (by decide)) room <| by
    intro v port s g a dart i packed loc ng ix aSlot aNode aSuffix cfg below addrFit stepFit
    have arg (k : Fin 28) (hk : stable k := by decide) := cfg k hk
    have aH : a.regs lanes = h := arg lanes
    have aOut : a.regs degree = restored := arg degree
    have aD : a.regs portsCount = d := arg portsCount
    have aExt : a.regs external = ext := arg external
    have aOne : a.regs one = 1 := arg one
    have aZero : a.regs zero = 0 := arg zero
    obtain ⟨b, comp, bmem, rightWidth⟩ : ∃ b, ExecWithin w computeWidth a b (5 * d + 24) ∧
        b.mem = a.mem ∧ b.regs result = value dart := by
      cases s with
      | inl u =>
        cases u
        have positive : (Cond.eq slotAt external).Holds a := aSlot.trans aExt.symm
        let addr := T.oldWidth + positionWord (v, port) g * d
        obtain ⟨mulFits, bundleFits, firstFit, addrFit, sumRoom, read⟩ :=
          NativeDartScan.readBundle (v, port) g baseFit before.oldWidth below old
        have oldAt : a.regs oldWidth = T.oldWidth := arg oldWidth
        obtain ⟨q, prep, qMem, qStart, qEnd, qOne, qZero⟩ :
            ∃ q, ExecWithin w prepareSum a q 7 ∧ q.mem = a.mem ∧ q.regs sumStart = addr ∧
              q.regs sumEnd = addr + d ∧ q.regs sumOne = 1 ∧ q.regs sumValue = 0 := by
          wram_exec (disch := assumption) [prepareSum, aNode, aSuffix, aH, aD, aOne,
            aZero, oldAt]
          exact ⟨rfl, rfl, rfl, rfl, rfl⟩
        have sumEq : (∑ k : Fin d, q.mem (addr + k.val)) = value dart := by
          rw [qMem]
          exact (Finset.sum_congr rfl fun k _ => read k).trans
            (restoredWidth_external L ports hn nl slots N term (v, port) g).symm
        obtain ⟨u, sum, ⟨uMem, resultAt⟩, _⟩ :=
          ExecWithin.rename_post (Fin.natAdd_injective 5 23)
            (ArraySum.exec (q.comap sumBank) qStart qEnd qOne qZero sumRoom
              (sumEq.symm ▸ wordFit dart))
        have copy := ExecWithin.copy (B := .exact) (w := w) (x := u) (d := result) (s := sumValue)
        refine ⟨_, (ExecWithin.branch_pos positive (prep.seq (sum.seq copy))).mono ?_,
          uMem.trans qMem, resultAt.trans sumEq⟩
        omega
      | inr s =>
        obtain ⟨ne, portFit, mulPort, offFit, addrFit, readyTag⟩ :=
          NativeDartScan.readTemplate slots port s baseFit before.template below
            (table port (slots (.inr s)))
        have negative : ¬(Cond.eq slotAt external).Holds a := by
          change a.regs slotAt ≠ a.regs external
          rw [aSlot, aExt]
          exact ne
        let off := port.val * restored + loc
        obtain ⟨readV, readPort⟩ := packedBase_decode v port
        change packed / d = v.val at readV
        change packed % d = port.val at readPort
        have aTable : a.regs template = T.template := arg template
        have localRun : ∃ b, ExecWithin w localWidth a b 22 ∧
            b.mem = a.mem ∧ b.regs result = value dart := by
          cases s with
          | inr padding =>
            have read : a.mem (T.template + off) = 0 := by
              simpa only [payloadTag, Equiv.symm_apply_apply] using readyTag
            have valueZero : value dart = 0 :=
              restoredWidth_padding L ports hn nl slots N term v port g padding
            wram_exec [localWidth, lookupTag, aSlot, aNode, aD, aOut, aZero, aTable,
              readPort, off, portFit, mulPort, offFit, addrFit, read, valueZero]
            exact ⟨rfl, valueZero.symm⟩
          | inl edge =>
            let key := port.val * edges + (edgeNumbers edge).val
            let region := v.val * h + ng
            let copies := (term.template (v, g)).copies
            let headWidth := (term.template (v, g)).headerWidth
            let raw := (term.template (v, g)).payload (port, edge)
            have rawAt : a.mem (T.template + off) = key + 1 := by
              simpa only [payloadTag, Equiv.symm_apply_apply, key] using readyTag
            have regionLt : region < n * h := rowIndex v (equivFin r g)
            have keyLt : key < d * edges := rowIndex port (edgeNumbers edge)
            have indexLt : region * (d * edges) + key < (n * h) * (d * edges) :=
              rowIndex ⟨region, regionLt⟩ ⟨key, keyLt⟩
            have payloadLt := (Nat.add_lt_add_left indexLt T.payload).trans_le before.payload
            have headerLt : T.header + (region + region) + 1 < T.width := by omega
            have copyLt := Nat.lt_of_succ_lt headerLt
            have rawFit := baseFit.of_le payloadLt.le
            have headNext := baseFit.of_le headerLt.le
            have headFit := baseFit.of_le copyLt.le
            have sumIdx := headFit.of_le (Nat.le_add_left (region + region) T.header)
            have regFit := sumIdx.of_le (Nat.le_add_right region region)
            have regMul := regFit.of_le (Nat.le_add_right (v.val * h) ng)
            have vFit := regMul.of_le (Nat.le_mul_of_pos_right _ hPos)
            have idxFit := rawFit.of_le (Nat.le_add_left (region * (d * edges) + key) T.payload)
            have idxMul : Fits w (region * (d * edges)) := idxFit.of_le (Nat.le_add_right ..)
            have keyFit : Fits w key := idxFit.of_le (Nat.le_add_left ..)
            have aHeader : a.regs headers = T.header := arg headers
            have aPayload : a.regs payload = T.payload := arg payload
            have aSpan : a.regs localSpan = d * edges := arg localSpan
            have copyRead : a.mem (T.header + (region + region)) = copies := by
              rw [below _ copyLt, ← Nat.two_mul]
              exact selected.copies v g
            have headerRead : a.mem (T.header + (region + region) + 1) = headWidth := by
              rw [below _ headerLt, ← Nat.two_mul]
              exact selected.headerWidth v g
            have payloadRead : a.mem (T.payload + (region * (d * edges) + key)) = raw :=
              (below _ payloadLt).trans (selected.payload v g port edge)
            have valueEq : value dart = copies * headWidth + raw :=
              restoredWidth_internal L ports hn nl slots N term v port g edge
            have finalFits : Fits w (copies * headWidth + raw) := valueEq ▸ wordFit dart
            have prodFits : Fits w (copies * headWidth) := finalFits.of_le (Nat.le_add_right ..)
            have nonzero : key + 1 ≠ 0 := Nat.succ_ne_zero _
            wram_exec [localWidth, lookupTag, internalWidth, aSlot, aNode, aSuffix, aD, aOut,
              aZero, aOne, aTable, aH, aHeader, aPayload, aSpan, readPort, readV, off, portFit,
              mulPort, offFit, addrFit, rawAt, nonzero, region, key, dPos.ne', vFit, regFit,
              regMul, sumIdx, headFit, headNext, idxMul, idxFit, keyFit, rawFit, copyRead,
              headerRead, payloadRead, finalFits, prodFits, valueEq]
            exact ⟨rfl, valueEq.symm⟩
        obtain ⟨b, run, bmem, number⟩ := localRun
        exact ⟨b, (ExecWithin.branch_neg negative run).mono (by omega), bmem, number⟩
    have keep (k : Fin 28) (hk : k.val ≤ 13 := by decide) : b.regs k = a.regs k :=
      comp.regs_eq (Code.preserves_of_preservesAllPred
        (P := fun k => k.val ≤ 13) (by decide) k hk)
    have curAt : b.regs cursor = i.val := (keep cursor).trans ix
    have dstAt : b.regs target = T.width := (keep target).trans (arg target)
    have oneAt : b.regs one = 1 := (keep one).trans (arg one)
    obtain ⟨y, run, tick, write⟩ : ∃ y, ExecWithin w store b y 3 ∧
        y.regs cursor = i.val + 1 ∧
        y.mem = Function.update a.mem (T.width + i.val) (value dart) := by
      wram_exec [store, curAt, dstAt, oneAt, rightWidth, addrFit, stepFit]
      wram_simp [bmem]
    exact ⟨y, comp.seq run, tick, write⟩

end NativeWidths

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.RefreshNumbering
