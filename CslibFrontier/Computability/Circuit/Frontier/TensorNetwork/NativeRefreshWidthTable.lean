/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryRefreshGraphWords
public import CslibFrontier.Computability.WordRAM.ArraySum
import all CslibFrontier.Computability.WordRAM.ArraySum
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
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.RefreshNumbering.NativeWidths

open WordRAM BitString PortRefresh RotationMap ShrinkVertexStep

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

private def decode : Code .exact 28 := ram_exact[
  suffix ← cursor % lanes; scratch ← cursor / lanes;
  slotAt ← scratch % degree; node ← scratch / degree]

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

private def visit : Code .exact 28 := .seq decode (.seq computeWidth store)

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

/-- The flattened address of a row and column lies within the table. -/
theorem rowIndex {v d : ℕ} (x : Fin v) (i : Fin d) :
    x.val * d + i.val < v * d := by
  simpa only [Nat.mul_comm d] using Nat.mul_add_lt_mul_of_lt_of_lt x.isLt i.isLt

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
  let ordinal := arcNumber (n * d) restored r
  let value (i : Fin arcs) := (termNetwork L N hn nl slots term).width (ordinal.symm i)
  change Fits w (T.width + arcs) at room
  have cap (a : ℕ) (ha : a ≤ T.width + arcs) := room.of_le ha
  have dPos : 0 < d := Nat.two_pow_pos _
  have hPos : 0 < h := Nat.two_pow_pos _
  have outPos : 0 < restored := Nat.zero_lt_of_lt (slots (.inl ())).isLt
  have oldEnd : T.oldWidth + n * d * 2 ^ (p + r) ≤ T.width := before.oldWidth
  have templateEnd : T.template + d * restored ≤ T.width := before.template
  have headerEnd : T.header + 2 * (n * h) ≤ T.width := before.header
  have payloadEnd : T.payload + (n * h) * (d * edges) ≤ T.width := before.payload
  let stable (k : Fin 28) := 1 ≤ k.val ∧ k.val ≤ 13
  let config (z : Data 28) := ∀ j, stable j → z.regs j = x.regs j
  have visitRun (z : Data 28) (i : Fin arcs) (ix : z.regs cursor = i.val)
      (cfg : config z) (frame : ∀ a < T.width, z.mem a = x.mem a) :
      ∃ y, ExecWithin w visit z y (5 * d + 31) ∧ y.regs cursor = i.val + 1 ∧ config y ∧
        y.mem = Function.update z.mem (T.width + i.val) (value i) := by
    obtain ⟨v, port, s, g, self, readNode, readSlot, readSuffix⟩ :=
      exists_restoredDart_decode (n := n) (p := p) (r := r) slots i
    let ng := (equivFin r g).val
    let packed := (finProdFinEquiv (v, port)).val
    let loc := (slots s).val
    have atH : z.regs lanes = h := cfg lanes (by decide)
    have atOut : z.regs degree = restored := cfg degree (by decide)
    have maxIdx : i.val ≤ T.width + arcs := by have := i.isLt; omega
    have fit := cap i.val maxIdx
    have qFit := fit.of_le (Nat.div_le_self i.val h)
    have sFit := qFit.of_le (Nat.mod_le _ restored)
    have hFit := fit.of_le (Nat.mod_le _ h)
    have vFit := qFit.of_le (Nat.div_le_self _ restored)
    obtain ⟨a, dec, amem, aSlot, aNode, aSuffix⟩ :
        ∃ a, ExecWithin w decode z a 4 ∧ a.mem = z.mem ∧ a.regs slotAt = loc ∧
          a.regs node = packed ∧ a.regs suffix = ng := by
      wram_exec [decode, ix, atH, atOut, hPos.ne', outPos.ne', qFit, vFit, sFit, hFit]
      exact ⟨rfl, readSlot, readNode, readSuffix⟩
    have keepDecode (k : Fin 28) (hk : k.val ≤ 13) : a.regs k = z.regs k :=
      dec.regs_eq (Code.preserves_of_preservesAllPred
        (P := fun k => k.val ≤ 13) (by decide) k hk)
    have arg (k : Fin 28) (hk : 1 ≤ k.val ∧ k.val ≤ 13 := by decide) :=
      (keepDecode k hk.2).trans (cfg k hk)
    have aH : a.regs lanes = h := arg lanes
    have aOut : a.regs degree = restored := arg degree
    have aD : a.regs portsCount = d := arg portsCount
    have aExt : a.regs external = ext := arg external
    have aOne : a.regs one = 1 := arg one
    have aZero : a.regs zero = 0 := arg zero
    have below (addr : ℕ) (ha : addr < T.width) : a.mem addr = mem addr :=
      (congrFun amem addr).trans (frame addr ha)
    obtain ⟨b, comp, bmem, rightWidth⟩ : ∃ b, ExecWithin w computeWidth a b (5 * d + 24) ∧
        b.mem = a.mem ∧ b.regs result = value i := by
      cases s with
      | inl u =>
        cases u
        have positive : (Cond.eq slotAt external).Holds a := aSlot.trans aExt.symm
        let firstOld := (packed * h + ng) * d
        let addr := T.oldWidth + firstOld
        have bundleLt : packed * h + ng < n * d * h :=
          rowIndex (finProdFinEquiv (v, port)) (equivFin r g)
        have firstEnd : firstOld + d ≤ n * d * 2 ^ (p + r) := by
          calc
            _ = (packed * h + ng + 1) * d := by dsimp [firstOld]; ring
            _ ≤ n * d * h * d := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt bundleLt)
            _ = _ := by dsimp [d, h]; rw [pow_add]; ring
        have addressed : addr + d ≤ T.width := by dsimp [addr]; omega
        have read (k : Fin d) : a.mem (addr + k.val) = N.width (oldDart (v, port) g k) := by
          have loc : addr + k.val = T.oldWidth + (arcNumber _ _ _ (oldDart (v, port) g k)).val :=
            by
              rw [oldDart_word]
              exact Nat.add_assoc ..
          exact (below _ (by have := k.isLt; omega)).trans (loc ▸ old (oldDart (v, port) g k))
        have sumEq : (∑ k : Fin d, a.mem (addr + k.val)) = value i := by
          rw [show value i = ∑ k : Fin d, N.width (oldDart (v, port) g k) by
            unfold value
            rw [self]
            exact restoredWidth_external L ports hn nl slots N term (v, port) g]
          exact Finset.sum_congr rfl (fun k _ => read k)
        have oldAt : a.regs oldWidth = T.oldWidth := arg oldWidth
        have bundleFits : Fits w (packed * h + ng) := cap _
          ((Nat.le_mul_of_pos_right _ dPos).trans (by change firstOld ≤ _; omega))
        have mulFits : Fits w (packed * h) := bundleFits.of_le (Nat.le_add_right ..)
        have firstFit := cap firstOld (by omega)
        have addrFit := cap addr (by omega)
        have sumRoom := cap (addr + d) (by omega)
        obtain ⟨q, prep, qMem, qStart, qEnd, qOne, qZero⟩ :
            ∃ q, ExecWithin w prepareSum a q 7 ∧ q.mem = a.mem ∧ q.regs sumStart = addr ∧
              q.regs sumEnd = addr + d ∧ q.regs sumOne = 1 ∧ q.regs sumValue = 0 := by
          wram_exec [prepareSum, aNode, aSuffix, aH, aD, aOne, aZero, oldAt,
            mulFits, bundleFits, firstFit, addrFit, sumRoom, addr, firstOld]
          exact ⟨rfl, rfl, rfl, rfl, rfl⟩
        have bound : Fits w (∑ k : Fin d, (q.comap sumBank).mem (addr + k.val)) := by
          change Fits w (∑ k : Fin d, q.mem (addr + k.val))
          rw [qMem, sumEq]
          exact wordFit _
        obtain ⟨u, sum, ⟨uMem, resultAt⟩, _⟩ :=
          ExecWithin.rename_post (Fin.natAdd_injective 5 23)
            (ArraySum.exec (q.comap sumBank) qStart qEnd qOne qZero sumRoom bound)
        have resultWord : u.regs sumValue = value i := by
          change u.regs sumValue = _ at resultAt
          change u.regs sumValue = ∑ k : Fin d, q.mem (addr + k.val) at resultAt
          rwa [qMem, sumEq] at resultAt
        let b := u.set result (value i)
        have copy : ExecWithin (B := .exact) w (.op (.copy result sumValue)) u b 1 := by
          apply WP.execWithin
          wram_exec [resultWord, b]
          rfl
        refine ⟨b, (ExecWithin.branch_pos positive (prep.seq (sum.seq copy))).mono ?_,
          uMem.trans qMem, rfl⟩
        omega
      | inr s =>
        have ne : loc ≠ ext := fun eq => by
          have bad := slots.injective (Fin.ext eq)
          cases bad
        have negative : ¬(Cond.eq slotAt external).Holds a := by
          change a.regs slotAt ≠ a.regs external
          rw [aSlot, aExt]
          exact ne
        let off := port.val * restored + loc
        obtain ⟨readV, readPort⟩ := packedBase_decode v port
        change packed / d = v.val at readV
        change packed % d = port.val at readPort
        have aTable : a.regs template = T.template := arg template
        have offLt : off < d * restored := rowIndex port (slots (.inr s))
        have offFit := cap off (by omega)
        have mulPort : Fits w (port.val * restored) := offFit.of_le (Nat.le_add_right ..)
        have portFit := cap port.val (by
          have bound := Nat.le_mul_of_pos_right d outPos
          have := port.isLt
          omega)
        have addrFit := cap (T.template + off) (by omega)
        have readyTag : a.mem (T.template + off) =
            payloadTag slots edgeNumbers port (slots (.inr s)) :=
          (below _ (by omega)).trans (table port (slots (.inr s)))
        have localRun : ∃ b, ExecWithin w localWidth a b 22 ∧
            b.mem = a.mem ∧ b.regs result = value i := by
          cases s with
          | inr padding =>
            have read : a.mem (T.template + off) = 0 := by
              simpa only [payloadTag, Equiv.symm_apply_apply] using readyTag
            have valueZero : value i = 0 := by
              unfold value
              rw [self, restoredWidth_padding L ports hn nl slots N term]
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
            have indexLt : region * (d * edges) + key < (n * h) * (d * edges) := by
              exact rowIndex ⟨region, regionLt⟩ ⟨key, keyLt⟩
            have rawFit := cap (T.payload + (region * (d * edges) + key)) (by omega)
            have headFit := cap (T.header + (region + region)) (by omega)
            have headNext := cap (T.header + (region + region) + 1) (by omega)
            have sumIdx := cap (region + region) (by omega)
            have regFit := cap region (by omega)
            have regMul := regFit.of_le (Nat.le_add_right (v.val * h) ng)
            have vFit := regMul.of_le (Nat.le_mul_of_pos_right _ hPos)
            have idxFit := cap (region * (d * edges) + key) (by omega)
            have idxMul : Fits w (region * (d * edges)) := idxFit.of_le (Nat.le_add_right ..)
            have keyFit : Fits w key := idxFit.of_le (Nat.le_add_left ..)
            have aHeader : a.regs headers = T.header := arg headers
            have aPayload : a.regs payload = T.payload := arg payload
            have aSpan : a.regs localSpan = d * edges := arg localSpan
            have copyRead : a.mem (T.header + (region + region)) = copies := by
              rw [← Nat.two_mul]
              exact (below _ (by omega)).trans (selected.copies v g)
            have headerRead : a.mem (T.header + (region + region) + 1) = headWidth := by
              rw [← Nat.two_mul]
              exact (below _ (by omega)).trans (selected.headerWidth v g)
            have payloadRead : a.mem (T.payload + (region * (d * edges) + key)) = raw :=
              (below _ (by omega)).trans (selected.payload v g port edge)
            have valueEq : value i = copies * headWidth + raw := by
              unfold value
              rw [self]
              exact restoredWidth_internal L ports hn nl slots N term v port g edge
            have finalFits : Fits w (copies * headWidth + raw) := valueEq ▸ wordFit (ordinal.symm i)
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
    have keep (k : Fin 28) (hk : k.val ≤ 13) : b.regs k = z.regs k :=
      (dec.seq comp).regs_eq (Code.preserves_of_preservesAllPred
        (P := fun k => k.val ≤ 13) (by decide) k hk)
    have curAt : b.regs cursor = i.val := (keep cursor (by decide)).trans ix
    have dstAt : b.regs target = T.width := (keep target (by decide)).trans (cfg target (by decide))
    have oneAt : b.regs one = 1 := (keep one (by decide)).trans (cfg one (by decide))
    have addrFit := cap (T.width + i.val) (Nat.add_le_add_left i.isLt.le _)
    have stepFit := cap (i.val + 1) (by have := i.isLt; omega)
    obtain ⟨y, run, tick, write⟩ : ∃ y, ExecWithin w store b y 3 ∧
        y.regs cursor = i.val + 1 ∧
        y.mem = Function.update z.mem (T.width + i.val) (value i) := by
      wram_exec [store, curAt, dstAt, oneAt, rightWidth, addrFit, stepFit]
      refine ⟨rfl, ?_⟩
      change Function.update b.mem (T.width + i.val) (value i) = _
      rw [bmem, amem]
    have step := dec.seq (comp.seq run)
    refine ⟨y, step.mono (by omega), tick, ?_, write⟩
    intro k hk
    exact (step.regs_eq (Code.preserves_of_preservesAllPred (P := stable) (by decide) k hk)).trans
      (cfg k hk)
  obtain ⟨y, run, _, table, frame⟩ := PlacementTable.scatterWords (base := T.width)
    cursor stop visit (Equiv.refl _) value config x rfl (fun _ _ => rfl)
    (fun _ cfg => cfg stop (by decide)) visitRun
  refine ⟨y, run, ?_, frame⟩
  intro a
  simpa only [value, Equiv.refl_apply, Equiv.symm_apply_apply] using table (ordinal a)

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.RefreshNumbering.NativeWidths
