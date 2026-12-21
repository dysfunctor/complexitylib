/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

import CslibFrontier.Computability.WordRAM.ExactNotation
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinarySlotEndpoints
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePlacementOwner
import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Computability.WordRAM.PreservesMask

/-!
# Native endpoint lookup on the emitted six-word child slot records

The query reads the slot's kind and dispatches to the cyclic padding shift or the original
CD descriptor. The latter reads the role determined by the surviving supply column. Each
answer is the actual numbered packed position at the requested end.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeSlotEndpoint

open BitString (zmodEquivFin)
open WordRAM ShrinkVertexStep Geometry SixPartyLayout

private abbrev tags : Fin 33 := 9
private abbrev lanes : Fin 33 := 10
private abbrev two : Fin 33 := 11
private abbrev result : Fin 33 := 17
private abbrev desc : Fin 33 := 18
private abbrev role : Fin 33 := 19
private abbrev kind : Fin 33 := 20
private abbrev zero : Fin 33 := 21
private abbrev loadAt : Fin 33 := 22
private abbrev owner : Fin 33 := 23
private abbrev col : Fin 33 := 24
private abbrev four : Fin 33 := 25
private abbrev three : Fin 33 := 26
private abbrev packed : Fin 33 := 27
private abbrev group : Fin 33 := 28
private abbrev tag : Fin 33 := 29
private abbrev suffix : Fin 33 := 30
private abbrev one : Fin 33 := 31
private abbrev slotPtr : Fin 33 := 32

private def start : Code .exact 33 :=
  ram_exact[kind ← *slotPtr; zero ← #0; one ← #1; loadAt ← slotPtr + one; owner ← *loadAt]
private def retained : Code .exact 33 :=
  ram_exact[loadAt ← slotPtr + two; col ← *loadAt; four ← #4; three ← #3;
    col ← col % four; loadAt ← owner * four; desc ← desc + loadAt]
private def label (outgoing : Bool) : Code .exact 33 :=
  if outgoing then ram_exact[if col < two then [role ← #1]
    else [if col = two then [role ← #0] else [role ← #2]]]
  else ram_exact[if col = zero then [role ← #0]
    else [if col = three then [role ← #0] else [role ← #2]]]
private def pad (outgoing : Bool) : Code .exact 33 :=
  if outgoing then ram_exact[result ← owner]
  else ram_exact[packed ← owner / lanes; suffix ← owner % lanes; group ← packed / tags;
    tag ← packed + one; tag ← tag % tags; result ← group * tags; result ← result + tag;
    result ← result * lanes; result ← result + suffix]

/-- The two fixed endpoint queries share the descriptor and slot-row formats. -/
def code (outgoing : Bool) : Code .exact 33 :=
  .seq start (.branch (.eq kind zero)
    (.seq retained (.seq (label outgoing) NativeRoleAddress.code)) (pad outgoing))

private theorem label_exec {w : ℕ} (outgoing : Bool) (c : Fin 8) (x : Data 33)
    (rc : x.regs col = c.val % 4) (r2 : x.regs two = 2) (r0 : x.regs zero = 0)
    (r3 : x.regs three = 3) (big : Fits w 2) :
    ∃ y, ExecWithin w (label outgoing) x y 5 ∧ y.mem = x.mem ∧
      y.regs role = NativeRoleAddress.roleWord (retainedRole outgoing c.val) := by
  have unit := big.of_le (by decide : 1 ≤ 2)
  cases outgoing <;> fin_cases c <;>
    simp only [label, Bool.false_eq_true, ↓reduceIte] <;>
    wram_exec [rc, r2, r0, r3, unit, big] <;> exact ⟨rfl, rfl⟩

private theorem pad_exec {w V tagsN lanesN word : ℕ} (outgoing : Bool) (x : Data 33)
    (read : x.regs owner = word) (rt : x.regs tags = tagsN) (rl : x.regs lanes = lanesN)
    (ro : x.regs one = 1) (ht : 0 < tagsN) (hl : 0 < lanesN)
    (valid : word < V * tagsN * lanesN) (space : Fits w (V * tagsN * lanesN)) :
    ∃ y, ExecWithin w (pad outgoing) x y 9 ∧ y.mem = x.mem ∧
      y.regs result = if outgoing then word else paddingTarget tagsN lanesN word := by
  have wordFit := space.of_le valid.le
  cases outgoing with
  | true =>
    simp only [pad, ↓reduceIte]
    wram_exec [read]
    exact ⟨rfl, rfl⟩
  | false =>
    let p := word / lanesN
    let g := p / tagsN
    let t := (p + 1) % tagsN
    let s := word % lanesN
    have hp : p < V * tagsN := (Nat.div_lt_iff_lt_mul hl).mpr valid
    have hg : g < V := (Nat.div_lt_iff_lt_mul ht).mpr hp
    have htag : t < tagsN := Nat.mod_lt _ ht
    have hs : s < lanesN := Nat.mod_lt _ hl
    have hb : g * tagsN + t < V * tagsN := by
      simpa only [Nat.mul_comm tagsN] using Nat.mul_add_lt_mul_of_lt_of_lt hg htag
    have full : (g * tagsN + t) * lanesN + s < V * tagsN * lanesN := by
      simpa only [Nat.mul_comm lanesN] using Nat.mul_add_lt_mul_of_lt_of_lt hb hs
    have scale := Nat.le_mul_of_pos_right (V * tagsN) hl
    have pf := wordFit.of_le (Nat.div_le_self word lanesN)
    have gf := pf.of_le (Nat.div_le_self p tagsN)
    have inc := space.of_le (hp.trans_le scale)
    have sf := wordFit.of_le (Nat.mod_le word lanesN)
    have tf := inc.of_le (Nat.mod_le (p + 1) tagsN)
    have baseFit := space.of_le ((Nat.le_add_right (g * tagsN) t).trans (hb.le.trans scale))
    have packFit := space.of_le (hb.le.trans scale)
    have prodFit := space.of_le ((Nat.le_add_right _ s).trans full.le)
    have finalFit := space.of_le full.le
    simp only [pad, Bool.false_eq_true, ↓reduceIte]
    wram_exec [read, rl, rt, ro, ht, hl, pf, gf, sf, inc, tf, baseFit, packFit, prodFit,
      finalFit, p, t, g, s]
    exact ⟨rfl, rfl⟩

variable {n j r out : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
    {B : Level (n * 2 ^ tagBits (2 ^ j)) out r} (T : Tables) (step : ShrinkVertexStep A B)

local notation "M" => bundleCount n j r * (3 * quarter (2 ^ j))
local notation "Slot" => step.geometry.PaddedSlot step.layout out

/-- Running the same query on every physical row gives the source or target position of
every child edge, including the cyclic padding arcs. The width tape is only used to name
the already emitted record, since endpoint addresses are independent of the actual widths. -/
theorem exec {w limit descriptors rowBase : ℕ} (outgoing : Bool)
    (width : step.geometry.Motif → Supply → ℕ) (a : Slot) (x : Data 33)
    (rs : x.regs 32 = rowBase) (rd : x.regs 18 = descriptors)
    (ready : NativeOwner.QueryReady T j r step.layout 0 (x.comap (Fin.castAdd 15)))
    (stored : ∀ k : Fin 6, x.mem (rowBase + k.val) = NativeSlotRecord.fields step width a k)
    (motifs : ∀ i : Fin M, x.mem (descriptors + i.val * 4 + 2) =
      (arcNumber n _ _ (step.motifArc (step.motifAt i))).val)
    (alloc : T.Allocated n (2 ^ j) limit) (graph : T.Holds step x.mem) (fits : Fits w limit)
    (rowSpace : Fits w (rowBase + 6)) (descSpace : Fits w (descriptors + M * 4))
    (srcSpace : Fits w (arcCount n j r)) (oldSpace : Fits w (n * 2 ^ shrinkBits j r))
    (childSpace : Fits w (n * 2 ^ tagBits (2 ^ j) * 2 ^ r)) :
    ∃ y, ExecWithin w (code outgoing) x y 84 ∧ y.mem = x.mem ∧ y.regs 17 =
      (step.slotPositionNumber (step.geometry.paddedEnd (cyclicTag (zmodEquivFin (tagBits (2 ^ j))))
        step.layout outgoing a)).val := by
  let f := NativeSlotRecord.fields step width a
  have flagRead : x.mem rowBase = f 0 := by simpa only [Fin.val_zero, Nat.add_zero] using stored 0
  have ownRead : x.mem (rowBase + 1) = f 1 := stored 1
  have colRead : x.mem (rowBase + 2) = f 2 := stored 2
  have unit := rowSpace.of_le (show 1 ≤ rowBase + 6 by omega)
  have twoFit := rowSpace.of_le (show 2 ≤ rowBase + 6 by omega)
  obtain ⟨z, initRun, zm, flag, own, z0, z1⟩ : ∃ z, ExecWithin w start x z 5 ∧
      z.mem = x.mem ∧ z.regs kind = f 0 ∧ z.regs owner = f 1 ∧ z.regs zero = 0 ∧
      z.regs one = 1 := by
    have ptrFit := rowSpace.of_le (show rowBase + 1 ≤ rowBase + 6 by omega)
    wram_exec [start, rs, ptrFit, unit, flagRead, ownRead]
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  have stable (k : Fin 33) (hk : k.val ≤ 19 ∨ k = slotPtr) : z.regs k = x.regs k :=
    initRun.regs_eq (Code.preserves_of_preservesAllPred (P := fun k => k.val ≤ 19 ∨ k = slotPtr)
      (by decide) k hk)
  have r2 : x.regs two = 2 := ready 11 (by decide)
  rcases a with ⟨e, m, s⟩ | ⟨v, s⟩
  · obtain ⟨c, rfl⟩ := supplyOrder.surjective e
    let i := step.motifAt.symm m
    let p := descriptors + i.val * 4
    have atCol : z.mem (rowBase + 2) = c.val := (congrFun zm _).trans (by
      simpa [f, NativeSlotRecord.fields] using colRead)
    have atOwner : z.regs owner = i.val := own
    have pFit := descSpace.of_le (show p + 2 ≤ descriptors + M * 4 by
      dsimp [p]; have := i.isLt; omega)
    have mulFit := pFit.of_le (show i.val * 4 ≤ p + 2 by dsimp [p]; omega)
    obtain ⟨b, prep, bm, pc, vc, t3⟩ : ∃ b, ExecWithin w retained z b 7 ∧ b.mem = z.mem ∧
        b.regs desc = p ∧ b.regs col = c.val % 4 ∧ b.regs three = 3 := by
      have ptrFit := rowSpace.of_le (show rowBase + 2 ≤ rowBase + 6 by omega)
      have modFit := rowSpace.of_le (show c.val % 4 ≤ rowBase + 6 by omega)
      wram_exec [retained, (stable slotPtr (.inr rfl)).trans rs,
        (stable two (.inl (by decide))).trans r2,
        (stable desc (.inl (by decide))).trans rd, atOwner, atCol, mulFit, ptrFit, modFit,
        pFit.of_le (Nat.le_add_right ..), rowSpace.of_le (show 4 ≤ rowBase + 6 by omega),
        rowSpace.of_le (show 3 ≤ rowBase + 6 by omega)]
      exact ⟨rfl, rfl, rfl, rfl⟩
    have held (k : Fin 33) (hk : k.val < 18 ∨ k = zero) : b.regs k = z.regs k :=
      prep.regs_eq (Code.preserves_of_preservesAllPred
        (P := fun k => k.val < 18 ∨ k = zero) (by decide) k hk)
    obtain ⟨u, roles, um, rr⟩ := label_exec outgoing c b vc
      ((held two (.inl (by decide))).trans ((stable two (.inl (by decide))).trans r2))
      ((held zero (.inr rfl)).trans z0) t3 twoFit
    have keep (k : Fin 33) (hk : k ≠ role) : u.regs k = b.regs k :=
      roles.regs_eq (Code.preserves_of_preservesAllPred (P := fun k => k ≠ role)
        (by cases outgoing <;> decide) k hk)
    have memory : u.mem = x.mem := um.trans (bm.trans zm)
    have ready' : NativeOwner.QueryReady T j r step.layout 0 (u.comap (Fin.castAdd 15)) := by
      intro h hh
      have bound : (Fin.castAdd 15 h).val < 18 := h.isLt
      apply (keep _ (fun he => by
        have := congrArg Fin.val he; change h.val = 19 at this; omega)).trans
      exact (held _ (.inl bound)).trans ((stable _ (.inl (by omega))).trans (ready h hh))
    have ident : u.mem (p + 2) = (arcNumber n _ _ (step.motifArc m)).val := by
      rw [memory]
      simpa only [i, Equiv.apply_symm_apply] using motifs i
    obtain ⟨y, inner, mem, addr⟩ := NativeRoleAddress.exec T step u m (retainedRole outgoing c.val)
      ((keep desc (by decide)).trans pc) rr ident ready' alloc (memory.symm ▸ graph) fits pFit
      srcSpace oldSpace childSpace
    have yes : (Cond.eq kind zero).Holds z := by
      change z.regs kind = z.regs zero; rw [flag, z0]; rfl
    have branch := (prep.seq (roles.seq inner)).branch_pos (neg := pad outgoing) yes
    exact ⟨y, (initRun.seq branch).mono (by decide), mem.trans memory,
      addr.trans (congrArg (fun v => (step.slotPositionNumber v).val)
        (step.retainedEndpoint outgoing c m s)).symm⟩
  · have rt : z.regs tags = 2 ^ tagBits (2 ^ j) :=
      (stable _ (.inl (by decide))).trans (ready 9 (by decide))
    have rl : z.regs lanes = 2 ^ r := (stable _ (.inl (by decide))).trans (ready 10 (by decide))
    let id := step.slotPositionNumber v
    obtain ⟨y, run, mem, addr⟩ := pad_exec outgoing z (word := id.val) own rt rl z1
      (Nat.two_pow_pos _) (Nat.two_pow_pos _) id.isLt childSpace
    have no : ¬ (Cond.eq kind zero).Holds z := by
      change ¬ z.regs kind = z.regs zero
      change z.regs kind = 1 at flag
      omega
    have branch := run.branch_neg
      (pos := .seq retained (.seq (label outgoing) NativeRoleAddress.code)) no
    exact ⟨y, (initRun.seq branch).mono (by decide), mem.trans zm,
      addr.trans (step.paddingEndpoint outgoing v s).symm⟩

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeSlotEndpoint
