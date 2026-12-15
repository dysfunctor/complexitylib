/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeRefreshScore
public import CslibFrontier.Computability.WordRAM.Call
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeRefreshScore
import CslibFrontier.Computability.WordRAM.ExactNotation
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call

/-!
# Native admission of a raw refresh region

Two scans read the input and proposed widths. An oversized private word rejects the region.
Otherwise the integer energy comparison uses the two scores left in the machine registers.
-/

public section

namespace Cslib.Circuits.Frontier.PortRefresh.BundlePlan.NativeRegionAdmission

open WordRAM RotationMap

private abbrev first (i : Fin 10) : Fin 24 := ⟨i, by omega⟩
private abbrev second (i : Fin 10) : Fin 24 := ⟨10 + i, by omega⟩
private def energy : Fin 9 → Fin 24 := ![8, 18, 20, 21, 22, 23, 6, 7, 19]
abbrev verdict : Fin 24 := 19

private def reject : Code .exact 24 := ram_exact[verdict ← #0]
private def finish : Code .exact 24 :=
  .branch (.eq verdict 9) (NativeEnergy.code.rename energy) reject

def code : Code .exact 24 :=
  .seq (NativeScore.code.rename first) (.seq (NativeScore.code.rename second) finish)

def initial (oldBase oldCount oldLimit rawBase rawCount head limit mass neg pos allowance : ℕ)
    (mem : ℕ → ℕ) : Data 24 :=
  ⟨Fin.append (NativeScore.initial oldBase oldCount 0 oldLimit mem).regs
    (Fin.append (NativeScore.initial rawBase rawCount head limit mem).regs
      ![mass, neg, pos, allowance]), mem⟩

variable {D : Type} [Fintype D] {n : ℕ}

/-- Physical refresh payloads enumerate the port before the edge label. -/
@[expose] def arcOrder (e : D ≃ Fin (Fintype.card D)) :
    Fin n × D ≃ Fin (n * Fintype.card D) :=
  ((Equiv.refl _).prodCongr e).trans finProdFinEquiv

/-- The physical incoming and outgoing demand fields have two port coordinates each. -/
@[expose] def tieOrder (n : ℕ) : RefreshTie (Fin n) ≃ Fin (2 * (n * n)) :=
  ((Equiv.refl (Fin 2)).prodCongr finProdFinEquiv).trans finProdFinEquiv

/-- Public magnitude bounds suffice for every candidate, including out-of-rectangle words. -/
theorem exec {w degree : ℕ} (hn : 0 < n) (hd : 0 < degree) (e : D ≃ Fin (Fintype.card D))
    (rate : ℚ) (C u s bound oldLimit oldBase rawBase : ℕ) (mem : ℕ → ℕ)
    (src : RefreshTie (Fin n) → ℕ) (raw : Fin n × D → ℕ)
    (oldReads : ∀ i, mem (oldBase + (tieOrder n i).val) = src i)
    (rawReads : ∀ i, mem (rawBase + (arcOrder e i).val) = raw i)
    (oldSmall : ∀ i, src i ≤ oldLimit) (unit : Fits w 1) :
    let oc := 2 * (n * n)
    let rc := n * Fintype.card D
    let head := u * s
    let limit := u * bound
    let oldMax := oc * oldLimit ^ 2
    let rawMax := rc * (head + limit) ^ 2
    let mass := degree * rate.den
    let neg := n * (-rate.num).toNat
    let pos := n * rate.num.toNat
    let allowance := n * rate.den * C
    Fits w (oldBase + oc) → Fits w (rawBase + rc) → Fits w oldLimit → Fits w (head + limit) →
    Fits w oldMax → Fits w rawMax → Fits w (mass * rawMax + neg * oldMax) →
    Fits w (pos * oldMax + allowance) →
    ∃ y, ExecWithin w code
      (initial oldBase oc oldLimit rawBase rc head limit mass neg pos allowance mem) y
      (11 * (oc + rc) + 22) ∧ y.mem = mem ∧ (y.regs verdict = 1 ↔
        LegalRaw src degree rate C u s bound raw) ∧ (y.regs verdict = 0 ∨ y.regs verdict = 1) := by
  classical
  intro oc rc head limit oldMax rawMax mass neg pos allowance oldSpan rawSpan oldFit wide
    oldRoom rawRoom left right
  let x := initial oldBase oc oldLimit rawBase rc head limit mass neg pos allowance mem
  have scan := NativeScore.exec (x.comap first) (base := oldBase) (count := oc)
    (head := 0) (limit := oldLimit) rfl rfl rfl rfl oldSpan unit (by simpa using oldFit)
    (by simpa [oldMax] using oldRoom)
  obtain ⟨a, h₁, ⟨hm, os, good⟩, keep₁⟩ := ExecWithin.rename_post
    (show Function.Injective first from fun _ _ h =>
      Fin.ext (congrArg (fun z : Fin 24 => z.val) h)) scan
  change a.mem = mem at hm
  have upper (i : Fin 24) (hi : 10 ≤ i.val := by decide) : a.regs i = x.regs i :=
    keep₁ _ fun j eq => by have h := congrArg Fin.val eq; change j.val = i.val at h; omega
  have sameOld : NativeScore.scoreSum mem oldBase 0 oldLimit oc = squareScore src := by
    rw [NativeScore.scoreSum_eq (tieOrder n) _ _ _ _ (fun j => (oldReads j).trans_le (oldSmall j))]
    simp only [oldReads, Nat.zero_add]
  have allOld : ∀ i < oc, mem (oldBase + i) ≤ oldLimit :=
    (NativeScore.stored_iff (tieOrder n) mem oldBase oldLimit).2
      (fun i => (oldReads i).trans_le (oldSmall i))
  change a.regs 8 = NativeScore.scoreSum mem oldBase 0 oldLimit oc at os
  change a.regs 9 = (decide (∀ i < oc, mem (oldBase + i) ≤ oldLimit)).toNat at good
  rw [sameOld] at os
  simp only [decide_eq_true allOld, Bool.toNat_true] at good
  have scan₂ := NativeScore.exec (a.comap second) (base := rawBase) (count := rc)
    (head := head) (limit := limit) (upper 10) (upper 11) (upper 12) (upper 13)
    rawSpan unit wide rawRoom
  obtain ⟨b, h₂, ⟨bm, rs, valid⟩, keep₂⟩ := ExecWithin.rename_post
    (show Function.Injective second from fun _ _ h =>
      Fin.ext (Nat.add_left_cancel (congrArg (fun z : Fin 24 => z.val) h))) scan₂
  change b.mem = a.mem at bm
  have outside (i : Fin 24) (hi : i.val < 10 ∨ 20 ≤ i.val := by decide) :
      b.regs i = a.regs i := keep₂ _ fun j eq => by
    have h := congrArg Fin.val eq
    change 10 + j.val = i.val at h
    omega
  have coeff (i : Fin 24) (hi : 20 ≤ i.val := by decide) : b.regs i = x.regs i :=
    (outside i (.inr hi)).trans (upper i (by omega))
  change b.regs 18 = NativeScore.scoreSum a.mem rawBase head limit rc at rs
  change b.regs verdict = (decide (∀ i < rc, a.mem (rawBase + i) ≤ limit)).toNat at valid
  rw [hm] at rs valid
  have ok : (∀ j < rc, mem (rawBase + j) ≤ limit) ↔ ∀ i, raw i ≤ limit := by
    rw [NativeScore.stored_iff (arcOrder e)]; simp only [rawReads]
  have oldOne : b.regs 9 = 1 := (outside 9).trans good
  have output : ∃ y, ExecWithin w finish b y 10 ∧ y.mem = mem ∧
      (y.regs verdict = 1 ↔ LegalRaw src degree rate C u s bound raw) ∧
      (y.regs verdict = 0 ∨ y.regs verdict = 1) := by
    by_cases legal : ∀ i, raw i ≤ limit
    · have accept : b.regs verdict = 1 := by
        simpa only [decide_eq_true (ok.2 legal), Bool.toNat_true] using valid
      let dst := fun i => head + raw i
      have sameRaw : NativeScore.scoreSum mem rawBase head limit rc = squareScore dst := by
        rw [NativeScore.scoreSum_eq (arcOrder e) _ _ _ _ (fun j => (rawReads j).trans_le (legal j))]
        simp only [rawReads, dst]
      have oldLe : squareScore src ≤ oldMax := by
        rw [← sameOld]
        simpa only [Nat.zero_add, oldMax] using NativeScore.scoreSum_le mem oldBase 0 oldLimit oc
      have rawLe : squareScore dst ≤ rawMax :=
        sameRaw ▸ NativeScore.scoreSum_le mem rawBase head limit rc
      have check := NativeEnergy.exec hn hd rate C src dst (b.comap energy) ((outside 8).trans os)
        (rs.trans sameRaw) (coeff 20) (coeff 21) (coeff 22) (coeff 23) unit
        (left.of_le (Nat.add_le_add (Nat.mul_le_mul_left mass rawLe)
          (Nat.mul_le_mul_left neg oldLe)))
        (right.of_le (Nat.add_le_add_right (Nat.mul_le_mul_left pos oldLe) allowance))
      obtain ⟨z, run, ⟨mem', val⟩, _⟩ := ExecWithin.rename_post
        (show Function.Injective energy by decide +revert) check
      have test : (Cond.eq verdict 9).Holds b := accept.trans oldOne.symm
      change z.regs verdict = (admitsRefresh degree rate C src dst).toNat at val
      refine ⟨z, (ExecWithin.branch_pos test run).mono (by decide),
        mem'.trans (bm.trans hm), ?_, ?_⟩
      · rw [val]
        change _ ↔ (∀ i, raw i ≤ limit) ∧ admitsRefresh degree rate C src dst = true
        cases admitsRefresh degree rate C src dst <;> simp [legal]
      · rw [val]; cases admitsRefresh degree rate C src dst <;> decide
    · have no := fun h => legal (ok.mp h)
      have zero : b.regs verdict = 0 := by
        simpa only [decide_eq_false no, Bool.toNat_false] using valid
      have test : ¬ (Cond.eq verdict 9).Holds b := by
        change b.regs verdict ≠ b.regs 9
        omega
      have halt : ExecWithin w reject b (b.set verdict 0) 1 := ExecWithin.const (fits_zero _)
      refine ⟨_, (ExecWithin.branch_neg test halt).mono (by decide), bm.trans hm, ?_, .inl rfl⟩
      exact ⟨fun h => (Nat.zero_ne_one h).elim, fun h => (legal h.1).elim⟩
  obtain ⟨y, last, result⟩ := output
  exact ⟨y, (h₁.seq (h₂.seq last)).mono (by omega), result⟩

end Cslib.Circuits.Frontier.PortRefresh.BundlePlan.NativeRegionAdmission
