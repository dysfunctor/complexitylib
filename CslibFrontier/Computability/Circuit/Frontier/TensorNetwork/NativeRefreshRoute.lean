/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryRefreshGraphWords
public import CslibFrontier.Computability.WordRAM.Structured
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeRefreshWidthTable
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

private def visit : Code .exact 17 :=
  .seq (NativeDartScan.decode cursor lanes degree scratch slotAt node suffix) (.seq choose store)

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
  let value (e : Arc (n * d) restored r) := (ordinal (fresh.route e)).val
  have baseFit := room.of_le (Nat.le_add_right T.route arcs)
  have dPos : 0 < d := Nat.two_pow_pos _
  have hPos : 0 < h := Nat.two_pow_pos _
  have outPos : 0 < restored := Nat.zero_lt_of_lt (slots (.inl ())).isLt
  let stable (k : Fin 17) := 1 ≤ k.val ∧ k.val ≤ 10
  exact NativeDartScan.exec (n := n) (p := p) (r := r) (ticks := 17) slots
    cursor stop lanes degree scratch slotAt node suffix (.seq choose store) value x stable
    ⟨rfl, rfl, rfl, rfl⟩ (by decide) (by decide)
    (Code.preserves_of_preservesAllPred (P := stable) (by decide)) room <| by
    intro v port s g a dart i packed loc ng ix aSlot aNode aSuffix cfg below addrFit stepFit
    have arg (k : Fin 17) (hk : stable k := by decide) := cfg k hk
    have aH : a.regs lanes = h := arg lanes
    have aOut : a.regs degree = restored := arg degree
    have aD : a.regs portsCount = d := arg portsCount
    have aExt : a.regs external = ext := arg external
    have valueLt : value dart < arcs := (ordinal (fresh.route dart)).isLt
    have atValue := room.of_le (valueLt.le.trans (Nat.le_add_left _ T.route))
    have mulFit {u l : ℕ} (eq : u * h + l = value dart) : Fits w u := atValue.of_le
      ((Nat.le_mul_of_pos_right u hPos).trans (eq ▸ Nat.le_add_right ..))
    obtain ⟨b, run, bmem, bNum⟩ : ∃ b, ExecWithin w choose a b 12 ∧ b.mem = a.mem ∧
        b.regs answer * h + b.regs suffix = value dart := by
      cases s with
      | inl u =>
        cases u
        have aSlot' : a.regs slotAt = ext := aSlot
        let firstOld := (packed * h + ng) * d
        let oldDart := RefreshNumbering.oldDart (v, port) g 0
        let raw := (arcNumber _ _ _ (L.route oldDart)).val
        let thin := raw / d
        let result := thin / h * restored + ext
        obtain ⟨timesFit, apart, fstFit, addr, _, oldAt⟩ :=
          NativeDartScan.readBundle (v, port) g baseFit oldEnd below old
        have aOld : a.regs oldRoute = T.oldRoute := arg oldRoute
        have read : a.mem (T.oldRoute + firstOld) = raw := oldAt 0
        have exactRoute : result * h + thin % h = value dart :=
          (externalRoute_word L ports hn nl slots (v, port) g 0).symm
        have destLt : raw < n * d * 2 ^ (p + r) := (arcNumber _ _ _ (L.route oldDart)).isLt
        have thinFit : Fits w thin := baseFit.of_le
          ((Nat.div_le_self ..).trans (destLt.le.trans ((Nat.le_add_left ..).trans oldEnd)))
        have bSuffix : Fits w (thin % h) := thinFit.of_le (Nat.mod_le ..)
        have bBase : Fits w (thin / h) := thinFit.of_le (Nat.div_le_self ..)
        have numFit := mulFit exactRoute
        have bProduct : Fits w (thin / h * restored) := numFit.of_le (Nat.le_add_right ..)
        have dNe := dPos.ne'
        have hNe := hPos.ne'
        wram_exec (disch := assumption) [choose, aSlot', aExt, aNode, aSuffix, aH, aD, aOut,
          aOld, firstOld, read]
        exact ⟨rfl, exactRoute⟩
      | inr s =>
        obtain ⟨different, portFit, mulPort, offFit, addrFit, read⟩ :=
          NativeDartScan.readTemplate slots port s baseFit templateEnd below
            (table port (slots (.inr s)))
        let off := port.val * restored + loc
        let groupWord := v.val * (d * restored)
        let localDest := localDestination ports slots port (slots (.inr s))
        let result := groupWord + localDest
        change a.mem (T.template + off) = localDest at read
        obtain ⟨readV, readPort⟩ := packedBase_decode v port
        change packed / d = v.val at readV
        change packed % d = port.val at readPort
        have aTable : a.regs template = T.template := arg template
        have aBlock : a.regs blockSpan = d * restored := arg blockSpan
        have exactRoute : result * h + ng = value dart :=
          (localRoute_word L ports hn nl slots v port g s).symm
        have numFit := mulFit exactRoute
        have partFit : Fits w groupWord := numFit.of_le (Nat.le_add_right ..)
        have vCap : Fits w v.val := partFit.of_le (Nat.le_mul_of_pos_right _
          (Nat.mul_pos dPos outPos))
        wram_exec [choose, aSlot, aExt, aNode, aSuffix, aD, aOut, aTable, aBlock, readV, readPort,
          different, off, groupWord, portFit, mulPort, offFit, addrFit, read, vCap, partFit,
          numFit, dPos.ne']
        exact ⟨rfl, (congrArg (result * h + ·) aSuffix).trans exactRoute⟩
    have keep (k : Fin 17) (hk : k.val ≤ 10 := by decide) : b.regs k = a.regs k :=
      run.regs_eq (Code.preserves_of_preservesAllPred
        (P := fun k => k.val ≤ 10) (by decide) k hk)
    have curAt : b.regs cursor = i.val := (keep cursor).trans ix
    have hAt : b.regs lanes = h := (keep lanes).trans aH
    have dstAt : b.regs target = T.route := (keep target).trans (arg target)
    have oneAt : b.regs one = 1 := (keep one).trans (arg one)
    have prodFit : Fits w (b.regs answer * h) := atValue.of_le (bNum ▸ Nat.le_add_right ..)
    obtain ⟨y, writeRun, tick, write⟩ : ∃ y, ExecWithin w store b y 5 ∧
        y.regs cursor = i.val + 1 ∧
        y.mem = Function.update a.mem (T.route + i.val) (value dart) := by
      wram_exec [store, curAt, hAt, dstAt, oneAt, prodFit, atValue, bNum, addrFit, stepFit]
      wram_simp [bmem]
    exact ⟨y, run.seq writeRun, tick, write⟩

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.RefreshNumbering.NativeRoute
