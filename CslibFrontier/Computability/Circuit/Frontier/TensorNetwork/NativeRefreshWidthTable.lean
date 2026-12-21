/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeDartScan
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePlacementScans
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryNetworkRefresh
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

section

variable {n p r restored pad : ℕ} {D : Type}

private theorem pair_decode {m d : ℕ} (a : Fin m) (b : Fin d) :
    (finProdFinEquiv (a, b)).val / d = a.val ∧
      (finProdFinEquiv (a, b)).val % d = b.val := by
  have back := finProdFinEquiv.symm_apply_apply (a, b)
  exact ⟨congrArg (fun z => z.1.val) back, congrArg (fun z => z.2.val) back⟩

/-- The packed base splits into the preceding base vertex and the absorbed port. -/
theorem packedBase_decode (x : Fin n) (port : Fin (2 ^ p)) :
    let word := (finProdFinEquiv (x, port)).val
    word / 2 ^ p = x.val ∧ word % 2 ^ p = port.val := by
  exact pair_decode x port

variable (L : Level n (2 ^ p) (p + r))
  (ports : RotationMap (Fin (2 ^ p)) D) (hn : 2 ≤ 2 ^ p)
  (nl : ∀ v i, ports.neighbor v i ≠ v) (slots : Slot D pad ≃ Fin restored)

variable {K : Type} [Field K]
  (N : L.Network K) (t : (plan L N).PortTerm (G := ports) (K := K))

/-- The refreshed external width is the sum of the exact old physical source widths. -/
theorem restoredWidth_external (a : Fin n × Fin (2 ^ p)) (g : BitString r) :
    (termNetwork L N hn nl slots t).width (restoredDart slots a g (.inl ())) =
      ∑ port : Fin (2 ^ p), N.width (oldDart a g port) := by
  obtain ⟨x, j⟩ := a
  let e := (((x, g), j), (.inl () : Slot D pad))
  change ((plan L N).slotWidth t.width) ((output L ports hn nl slots).edges.symm
    ((output L ports hn nl slots).edges e)) = _
  rw [Equiv.symm_apply_apply]
  rfl

/-- The selected internal width uses the actual admitted header dimensions and raw payload. -/
theorem restoredWidth_internal (x : Fin n) (port : Fin (2 ^ p)) (g : BitString r) (edge : D) :
    (termNetwork L N hn nl slots t).width
      (restoredDart slots (x, port) g (.inr (.inl edge))) =
      (t.template (x, g)).copies * (t.template (x, g)).headerWidth +
        (t.template (x, g)).payload (port, edge) := by
  let e := (((x, g), port), (.inr (.inl edge) : Slot D pad))
  change ((plan L N).slotWidth t.width) ((output L ports hn nl slots).edges.symm
    ((output L ports hn nl slots).edges e)) = _
  rw [Equiv.symm_apply_apply]
  exact (t.template (x, g)).width_eq (port, edge)

/-- All physical dummy arcs still have zero width. -/
theorem restoredWidth_padding (x : Fin n) (port : Fin (2 ^ p)) (g : BitString r)
    (padding : Fin pad) :
    (termNetwork L N hn nl slots t).width
      (restoredDart slots (x, port) g (.inr (.inr padding))) = 0 := by
  let e := (((x, g), port), (.inr (.inr padding) : Slot D pad))
  change ((plan L N).slotWidth t.width) ((output L ports hn nl slots).edges.symm
    ((output L ports hn nl slots).edges e)) = _
  rw [Equiv.symm_apply_apply]
  rfl

end

namespace NativeDartScan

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
  refine ⟨fun h => Sum.inr_ne_inl (slots.injective (Fin.ext h)),
    mulFit.of_le (Nat.le_mul_of_pos_right _ (Nat.zero_lt_of_lt (slots (.inr s)).isLt)),
    mulFit, offFit, addrFit, (below _ small).trans entry⟩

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
  let x := initial T n p r restored edges ext mem
  let value := (termNetwork L N hn nl slots term).width
  have baseFit := room.of_le (Nat.le_add_right T.width (n * d * restored * h))
  let stable (k : Fin 28) := 1 ≤ k.val ∧ k.val ≤ 13
  exact NativeDartScan.exec (n := n) (p := p) (r := r) (ticks := 5 * d + 27) slots
    cursor stop lanes degree scratch slotAt node suffix (.seq computeWidth store) value x stable
    ⟨rfl, rfl, rfl, rfl⟩ (by decide) (by decide)
    (Code.preserves_of_preservesAllPred (P := stable) (by decide)) room <| by
    intro v port s g a dart i packed loc ng ix aSlot aNode aSuffix cfg below addrFit stepFit
    have arg (k : Fin 28) (hk : stable k := by decide) := cfg k hk
    have ⟨aH, aOut, aD, aExt, aOne, aZero⟩ : a.regs lanes = h ∧ a.regs degree = restored ∧
        a.regs portsCount = d ∧ a.regs external = ext ∧ a.regs one = 1 ∧ a.regs zero = 0 :=
      ⟨arg lanes, arg degree, arg portsCount, arg external, arg one, arg zero⟩
    obtain ⟨b, comp, bmem, rightWidth⟩ : ∃ b, ExecWithin w computeWidth a b (5 * d + 24) ∧
        b.mem = a.mem ∧ b.regs result = value dart := by
      cases s with
      | inl u =>
        cases u
        let addr := T.oldWidth + positionWord (v, port) g * d
        obtain ⟨mulFits, bundleFits, firstFit, addrFit, sumRoom, read⟩ :=
          NativeDartScan.readBundle (v, port) g baseFit before.oldWidth below old
        have oldAt : a.regs oldWidth = T.oldWidth := arg oldWidth
        obtain ⟨q, prep, qMem, qStart, qEnd, qOne, qZero⟩ :
            ∃ q, ExecWithin w prepareSum a q 7 ∧ q.mem = a.mem ∧ q.regs sumStart = addr ∧
              q.regs sumEnd = addr + d ∧ q.regs sumOne = 1 ∧ q.regs sumValue = 0 := by
          wram_exec (disch := assumption) [prepareSum, aNode, aSuffix, aH, aD, aOne, aZero, oldAt]
          exact ⟨rfl, rfl, rfl, rfl, rfl⟩
        have sumEq : (∑ k : Fin d, q.mem (addr + k.val)) = value dart := by
          rw [qMem]
          exact (Finset.sum_congr rfl fun k _ => read k).trans
            (restoredWidth_external L ports hn nl slots N term (v, port) g).symm
        obtain ⟨u, sum, ⟨uMem, resultAt⟩, _⟩ := ExecWithin.rename_post (Fin.natAdd_injective 5 23)
          (ArraySum.exec (q.comap sumBank) qStart qEnd qOne qZero sumRoom
            (sumEq.symm ▸ wordFit dart))
        have positive : (Cond.eq slotAt external).Holds a := aSlot.trans aExt.symm
        refine ⟨_, (ExecWithin.branch_pos positive
          (prep.seq (sum.seq (ExecWithin.copy (B := .exact) (w := w) (x := u))))).mono (by omega),
          uMem.trans qMem, resultAt.trans sumEq⟩
      | inr s =>
        obtain ⟨ne, portFit, mulPort, offFit, tmplFit, readyTag⟩ :=
          NativeDartScan.readTemplate slots port s baseFit before.template below
            (table port (slots (.inr s)))
        have negative : ¬(Cond.eq slotAt external).Holds a := by
          simpa only [Cond.Holds, aSlot, aExt] using ne
        let off := port.val * restored + loc
        obtain ⟨readV, readPort⟩ := packedBase_decode v port
        change packed / d = v.val at readV
        change packed % d = port.val at readPort
        have aTable : a.regs template = T.template := arg template
        cases s with
        | inr padding =>
          have read : a.mem (T.template + off) = 0 := by
            simpa only [payloadTag, Equiv.symm_apply_apply] using readyTag
          have valueZero : value dart = 0 :=
            restoredWidth_padding L ports hn nl slots N term v port g padding
          obtain ⟨b, run, bmem, res⟩ :
              ∃ b, ExecWithin w localWidth a b 22 ∧ b.mem = a.mem ∧ b.regs result = value dart := by
            wram_exec [localWidth, lookupTag, aSlot, aNode, aD, aOut, aZero, aTable,
              readPort, off, portFit, mulPort, offFit, tmplFit, read, valueZero]
            exact ⟨rfl, valueZero.symm⟩
          exact ⟨b, (ExecWithin.branch_neg negative run).mono (by omega), bmem, res⟩
        | inl edge =>
          let key := port.val * edges + (edgeNumbers edge).val
          let region := v.val * h + ng
          let copies := (term.template (v, g)).copies
          let headWidth := (term.template (v, g)).headerWidth
          let raw := (term.template (v, g)).payload (port, edge)
          have rawAt : a.mem (T.template + off) = key + 1 := by
            simpa only [payloadTag, Equiv.symm_apply_apply, key] using readyTag
          have regionLt : region < n * h := rowIndex v (equivFin r g)
          have indexLt : region * (d * edges) + key < (n * h) * (d * edges) :=
            rowIndex ⟨region, regionLt⟩ ⟨key, rowIndex port (edgeNumbers edge)⟩
          have payloadLt := (Nat.add_lt_add_left indexLt T.payload).trans_le before.payload
          have headerLt : T.header + (region + region) + 1 < T.width := by
            have : T.header + 2 * (n * h) ≤ T.width := before.header
            omega
          have rawFit := baseFit.of_le payloadLt.le
          have headNext := baseFit.of_le headerLt.le
          have headFit := baseFit.of_le (Nat.lt_of_succ_lt headerLt).le
          have sumIdx := headFit.of_le (Nat.le_add_left (region + region) T.header)
          have regFit := sumIdx.of_le (Nat.le_add_right region region)
          have regMul := regFit.of_le (Nat.le_add_right (v.val * h) ng)
          have vFit := regMul.of_le (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos r))
          have idxFit := rawFit.of_le (Nat.le_add_left (region * (d * edges) + key) T.payload)
          have ⟨aHeader, aPayload, aSpan⟩ : a.regs headers = T.header ∧ a.regs payload = T.payload ∧
              a.regs localSpan = d * edges := ⟨arg headers, arg payload, arg localSpan⟩
          have copyRead : a.mem (T.header + (region + region)) = copies := by
            rw [below _ (Nat.lt_of_succ_lt headerLt), ← Nat.two_mul]
            exact selected.copies v g
          have headerRead : a.mem (T.header + (region + region) + 1) = headWidth := by
            rw [below _ headerLt, ← Nat.two_mul]
            exact selected.headerWidth v g
          have payloadRead : a.mem (T.payload + (region * (d * edges) + key)) = raw :=
            (below _ payloadLt).trans (selected.payload v g port edge)
          have valueEq : value dart = copies * headWidth + raw :=
            restoredWidth_internal L ports hn nl slots N term v port g edge
          have finalFits : Fits w (copies * headWidth + raw) := valueEq ▸ wordFit dart
          obtain ⟨b, run, bmem, res⟩ :
              ∃ b, ExecWithin w localWidth a b 22 ∧ b.mem = a.mem ∧ b.regs result = value dart := by
            wram_exec [localWidth, lookupTag, internalWidth, aSlot, aNode, aSuffix, aD, aOut,
              aZero, aOne, aTable, aH, aHeader, aPayload, aSpan, readPort, readV, off, portFit,
              mulPort, offFit, tmplFit, rawAt, Nat.succ_ne_zero key, region, key,
              (Nat.two_pow_pos p).ne', vFit, regFit, regMul, sumIdx, headFit, headNext,
              (idxFit.of_le (Nat.le_add_right ..) : Fits w (region * (d * edges))), idxFit,
              (idxFit.of_le (Nat.le_add_left ..) : Fits w key), rawFit, copyRead, headerRead,
              payloadRead, finalFits, finalFits.of_le (Nat.le_add_right ..), valueEq]
            exact ⟨rfl, valueEq.symm⟩
          exact ⟨b, (ExecWithin.branch_neg negative run).mono (by omega), bmem, res⟩
    have keep (k : Fin 28) (hk : k.val ≤ 13 := by decide) : b.regs k = a.regs k :=
      comp.regs_eq (Code.preserves_of_preservesAllPred (P := fun k => k.val ≤ 13) (by decide) k hk)
    have ⟨curAt, dstAt, oneAt⟩ : b.regs cursor = i.val ∧ b.regs target = T.width ∧ b.regs one = 1 :=
      ⟨(keep cursor).trans ix, (keep target).trans (arg target), (keep one).trans aOne⟩
    obtain ⟨y, run, tick, write⟩ : ∃ y, ExecWithin w store b y 3 ∧
        y.regs cursor = i.val + 1 ∧
        y.mem = Function.update a.mem (T.width + i.val) (value dart) := by
      wram_exec [store, curAt, dstAt, oneAt, rightWidth, addrFit, stepFit]
      wram_simp [bmem]
    exact ⟨y, comp.seq run, tick, write⟩

end NativeWidths

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.RefreshNumbering
