/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryRefreshGraphWords
public import CslibFrontier.Computability.WordRAM.Structured
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeKeyRows
import CslibFrontier.Computability.WordRAM.ExactNotation
import CslibFrontier.Computability.WordRAM.PreservesMask
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-!
# Native dense routes for the actual restored level

The scan reads the preceding flat numbered route for external wires and the
fixed port-template row for local wires. It writes one restored route word
per arc, in the ordinary numbered order.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.RefreshNumbering.NativeRoute

open WordRAM BitString PortRefresh RotationMap ShrinkVertexStep

/-- Addresses of the original route, fixed template and new numbered route. -/
structure Arrays where
  oldRoute : ℕ
  template : ℕ
  route : ℕ

private abbrev cursor : Fin 17 := 0
private abbrev stop : Fin 17 := 1
private abbrev lanes : Fin 17 := 2
private abbrev portsCount : Fin 17 := 3
private abbrev degree : Fin 17 := 4
private abbrev oldRoute : Fin 17 := 5
private abbrev template : Fin 17 := 6
private abbrev target : Fin 17 := 7
private abbrev external : Fin 17 := 8
private abbrev one : Fin 17 := 9
private abbrev blockSpan : Fin 17 := 10
private abbrev scratch : Fin 17 := 11
private abbrev slotAt : Fin 17 := 12
private abbrev node : Fin 17 := 13
private abbrev suffix : Fin 17 := 14
private abbrev ptr : Fin 17 := 15
private abbrev answer : Fin 17 := 16

private def decode : Code .exact 17 := ram_exact[
  suffix ← cursor % lanes; scratch ← cursor / lanes;
  slotAt ← scratch % degree; node ← scratch / degree]

private def choose : Code .exact 17 := ram_exact[
  if slotAt = external then [
    ptr ← node * lanes; ptr ← ptr + suffix; ptr ← ptr * portsCount;
    ptr ← oldRoute + ptr; answer ← *ptr; answer ← answer / portsCount;
    suffix ← answer % lanes; answer ← answer / lanes;
    answer ← answer * degree; answer ← answer + external
  ] else [
    scratch ← node % portsCount; ptr ← scratch * degree; ptr ← ptr + slotAt;
    ptr ← template + ptr; answer ← *ptr; scratch ← node / portsCount;
    scratch ← scratch * blockSpan; answer ← scratch + answer
  ]]

private def store : Code .exact 17 := ram_exact[
  answer ← answer * lanes; answer ← answer + suffix;
  ptr ← target + cursor; *ptr ← answer; cursor ← cursor + one]

private def visit : Code .exact 17 := .seq decode (.seq choose store)

/-- The same program emits all external, expander and cyclic padding routes. -/
def code : Code .exact 17 := .loop (.lt cursor stop) visit

/-- Public dimensions and the three route-array addresses. -/
@[expose] def initial (T : Arrays) (n p r restored externalSlot : ℕ) (mem : ℕ → ℕ) : Data 17 :=
  ⟨![0, n * 2 ^ p * restored * 2 ^ r, 2 ^ r, 2 ^ p, restored, T.oldRoute,
      T.template, T.route, externalSlot, 1, 2 ^ p * restored, 0, 0, 0, 0, 0, 0], mem⟩

variable {n p r restored pad : ℕ} {D : Type} (L : Level n (2 ^ p) (p + r))
  (ports : RotationMap (Fin (2 ^ p)) D) (hn : 2 ≤ 2 ^ p)
  (nl : ∀ v i, ports.neighbor v i ≠ v) (slots : Slot D pad ≃ Fin restored)

/-- Read the exact old numbered route and public template and write the exact new numbered route,
preserving all cells outside the output array. -/
theorem exec {w : ℕ} (T : Arrays) (mem : ℕ → ℕ)
    (old : ∀ a, mem (T.oldRoute + (arcNumber _ _ _ a).val) =
      (arcNumber _ _ _ (L.route a)).val)
    (table : ∀ (port : Fin (2 ^ p)) (s : Fin restored),
      mem (T.template + (port.val * restored + s.val)) =
        localDestination ports slots port s)
    (oldEnd : T.oldRoute + n * 2 ^ p * 2 ^ (p + r) ≤ T.route)
    (templateEnd : T.template + 2 ^ p * restored ≤ T.route)
    (room : Fits w (T.route + n * 2 ^ p * restored * 2 ^ r)) :
    ∃ y, ExecWithin w code (initial T n p r restored (slots (.inl ())).val mem) y
      (23 * (n * 2 ^ p * restored * 2 ^ r) + 2) ∧
      (∀ a, y.mem (T.route + (arcNumber _ _ _ a).val) =
        (arcNumber _ _ _ ((L.refresh ports hn nl slots).route a)).val) ∧
      ∀ a, a < T.route ∨ T.route + n * 2 ^ p * restored * 2 ^ r ≤ a → y.mem a = mem a := by
  let d := 2 ^ p
  let h := 2 ^ r
  let ext := (slots (.inl ())).val
  let fresh := L.refresh ports hn nl slots
  let arcs := n * d * restored * h
  let x := initial T n p r restored ext mem
  let ordinal := arcNumber (n * d) restored r
  let value (i : Fin arcs) := (ordinal (fresh.route (ordinal.symm i))).val
  change T.template + d * restored ≤ T.route at templateEnd
  change T.oldRoute + n * d * 2 ^ (p + r) ≤ T.route at oldEnd
  change Fits w (T.route + arcs) at room
  have cap (a : ℕ) (ha : a ≤ T.route + arcs) := room.of_le ha
  have dPos : 0 < d := Nat.two_pow_pos _
  have hPos : 0 < h := Nat.two_pow_pos _
  have outPos : 0 < restored := Nat.zero_lt_of_lt (slots (.inl ())).isLt
  let stable (k : Fin 17) := 1 ≤ k.val ∧ k.val ≤ 10
  let config (z : Data 17) := ∀ j, stable j → z.regs j = x.regs j
  have visitRun (z : Data 17) (i : Fin arcs) (ix : z.regs cursor = i.val)
      (cfg : config z) (frame : ∀ a < T.route, z.mem a = x.mem a) :
      ∃ y, ExecWithin w visit z y 21 ∧ y.regs cursor = i.val + 1 ∧ config y ∧
        y.mem = Function.update z.mem (T.route + i.val) (value i) := by
    obtain ⟨v, port, s, g, self, readNode, readSlot, readSuffix⟩ :=
      exists_restoredDart_decode (n := n) (p := p) (r := r) slots i
    let ng := (equivFin r g).val
    let packed := (finProdFinEquiv (v, port)).val
    let loc := (slots s).val
    have atH : z.regs lanes = h := cfg lanes (by decide)
    have atOut : z.regs degree = restored := cfg degree (by decide)
    have maxIdx : i.val ≤ T.route + arcs := by have := i.isLt; omega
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
    have stay (k : Fin 17) (hk : k.val ≤ 10) : a.regs k = z.regs k :=
      dec.regs_eq (Code.preserves_of_preservesAllPred
        (P := fun k => k.val ≤ 10) (by decide) k hk)
    have arg (k : Fin 17) (hk : 1 ≤ k.val ∧ k.val ≤ 10 := by decide) :=
      (stay k hk.2).trans (cfg k hk)
    have aH : a.regs lanes = h := arg lanes
    have aOut : a.regs degree = restored := arg degree
    have aD : a.regs portsCount = d := arg portsCount
    have aExt : a.regs external = ext := arg external
    have below (addr : ℕ) (ha : addr < T.route) : a.mem addr = mem addr :=
      (congrFun amem addr).trans (frame addr ha)
    have valueLt : value i < arcs := (ordinal (fresh.route (ordinal.symm i))).isLt
    have atValue : Fits w (value i) := cap _ (by omega)
    have mulFit {u l : ℕ} (eq : u * h + l = value i) : Fits w u := atValue.of_le
      ((Nat.le_mul_of_pos_right u hPos).trans (eq ▸ Nat.le_add_right ..))
    obtain ⟨b, run, bmem, bNum⟩ : ∃ b, ExecWithin w choose a b 12 ∧ b.mem = a.mem ∧
        b.regs answer * h + b.regs suffix = value i := by
      cases s with
      | inl u =>
        cases u
        have aSlot' : a.regs slotAt = ext := aSlot
        let firstOld := (packed * h + ng) * d
        let oldDart := RefreshNumbering.oldDart (v, port) g 0
        let raw := (arcNumber _ _ _ (L.route oldDart)).val
        let thin := raw / d
        let result := thin / h * restored + ext
        have input : (arcNumber _ _ _ oldDart).val = firstOld := by
          rw [oldDart_word]
          exact Nat.add_zero _
        have belowOld : firstOld < n * d * 2 ^ (p + r) :=
          input ▸ (arcNumber _ _ _ oldDart).isLt
        have destLt : raw < n * d * 2 ^ (p + r) := (arcNumber _ _ _ (L.route oldDart)).isLt
        have aOld : a.regs oldRoute = T.oldRoute := arg oldRoute
        have read : a.mem (T.oldRoute + firstOld) = raw :=
          (below _ (by omega)).trans (input ▸ old oldDart)
        have exactRoute : result * h + thin % h = value i := by
          unfold value
          rw [self]
          exact (externalRoute_word L ports hn nl slots (v, port) g 0).symm
        have addr := cap (T.oldRoute + firstOld) (by omega)
        have fstFit := cap firstOld (by omega)
        have apart := cap (packed * h + ng)
          ((Nat.le_mul_of_pos_right _ dPos).trans (by change firstOld ≤ _; omega))
        have timesFit := apart.of_le (Nat.le_add_right ..)
        have thinFit := cap thin ((Nat.div_le_self ..).trans (by omega))
        have bSuffix : Fits w (thin % h) := thinFit.of_le (Nat.mod_le ..)
        have bBase : Fits w (thin / h) := thinFit.of_le (Nat.div_le_self ..)
        have numFit := mulFit exactRoute
        have bProduct : Fits w (thin / h * restored) := numFit.of_le (Nat.le_add_right ..)
        wram_exec [choose, aSlot', aExt, aNode, aSuffix, aH, aD, aOut, aOld, firstOld, read, addr,
          fstFit, apart, timesFit, thinFit, bSuffix, bBase, numFit, bProduct, dPos.ne', hPos.ne']
        exact ⟨rfl, exactRoute⟩
      | inr s =>
        have different : loc ≠ ext := fun eq => by
          have clash := slots.injective (Fin.ext eq)
          cases clash
        let off := port.val * restored + loc
        let groupWord := v.val * (d * restored)
        let localDest := localDestination ports slots port (slots (.inr s))
        let result := groupWord + localDest
        obtain ⟨readV, readPort⟩ := packedBase_decode v port
        change packed / d = v.val at readV
        change packed % d = port.val at readPort
        have aTable : a.regs template = T.template := arg template
        have aBlock : a.regs blockSpan = d * restored := arg blockSpan
        have offLt : off < d * restored := by
          simpa only [Nat.mul_comm restored] using
            Nat.mul_add_lt_mul_of_lt_of_lt port.isLt (slots (.inr s)).isLt
        have offFit := cap off (by omega)
        have mulPort : Fits w (port.val * restored) := offFit.of_le (Nat.le_add_right ..)
        have portFit := cap port.val (by
          have bound := Nat.le_mul_of_pos_right d outPos
          have := port.isLt
          omega)
        have addrFit := cap (T.template + off) (by omega)
        have read : a.mem (T.template + off) = localDest :=
          (below _ (by omega)).trans (table port (slots (.inr s)))
        have exactRoute : result * h + ng = value i := by
          unfold value
          rw [self]
          exact (localRoute_word L ports hn nl slots v port g s).symm
        have numFit := mulFit exactRoute
        have partFit : Fits w groupWord := numFit.of_le (Nat.le_add_right ..)
        have vCap : Fits w v.val := partFit.of_le (Nat.le_mul_of_pos_right _
          (Nat.mul_pos dPos outPos))
        wram_exec [choose, aSlot, aExt, aNode, aSuffix, aD, aOut, aTable, aBlock, readV, readPort,
          different, off, groupWord, portFit, mulPort, offFit, addrFit, read, vCap, partFit,
          numFit, dPos.ne']
        refine ⟨rfl, ?_⟩
        change result * h + a.regs suffix = value i
        rw [aSuffix]
        exact exactRoute
    have keep (k : Fin 17) (hk : k.val ≤ 10) : b.regs k = z.regs k :=
      (dec.seq run).regs_eq (Code.preserves_of_preservesAllPred
        (P := fun k => k.val ≤ 10) (by decide) k hk)
    have curAt : b.regs cursor = i.val := (keep cursor (by decide)).trans ix
    have hAt : b.regs lanes = h := (keep lanes (by decide)).trans atH
    have dstAt : b.regs target = T.route := (keep target (by decide)).trans (cfg target (by decide))
    have oneAt : b.regs one = 1 := (keep one (by decide)).trans (cfg one (by decide))
    have prodFit : Fits w (b.regs answer * h) := atValue.of_le (bNum ▸ Nat.le_add_right ..)
    have addrFit := cap (T.route + i.val) (Nat.add_le_add_left i.isLt.le _)
    have stepFit := cap (i.val + 1) (by have := i.isLt; omega)
    obtain ⟨y, writeRun, tick, write⟩ : ∃ y, ExecWithin w store b y 5 ∧
        y.regs cursor = i.val + 1 ∧
        y.mem = Function.update z.mem (T.route + i.val) (value i) := by
      wram_exec [store, curAt, hAt, dstAt, oneAt, prodFit, atValue, bNum, addrFit, stepFit]
      refine ⟨rfl, ?_⟩
      change Function.update b.mem (T.route + i.val) (value i) = _
      rw [bmem, amem]
    have step := dec.seq (run.seq writeRun)
    refine ⟨y, step.mono (by decide), tick, ?_, write⟩
    intro k hk
    exact (step.regs_eq (Code.preserves_of_preservesAllPred (P := stable) (by decide) k hk)).trans
      (cfg k hk)
  obtain ⟨y, run, _, table, frame⟩ := PlacementTable.scatterWords (base := T.route)
    cursor stop visit (Equiv.refl _) value config x rfl (fun _ _ => rfl)
    (fun _ cfg => cfg stop (by decide)) visitRun
  refine ⟨y, run, ?_, frame⟩
  intro a
  simpa only [value, Equiv.refl_apply, Equiv.symm_apply_apply] using table (ordinal a)

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.RefreshNumbering.NativeRoute
