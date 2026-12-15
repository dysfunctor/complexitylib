/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.CompressorMapAdmission
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.CompressorExponentCheck
import CslibFrontier.Computability.WordRAM.RegisterFrame

/-!
# One six-party private admission and exponent-check program

Read the physical selector headers, compute and verify their payload widths, then
compare the exponents of the selected scalar stream with the supplied claim.
The caller supplies the selected scalar addresses in the format stated in `exec`.
Only the numeric selector buffer and the private exponent counters can change.
-/

public section

namespace Cslib.Circuits.Frontier.SixPartyLayout.NativeLocalJob

open Cslib.WordRAM

/-- Local descriptor memory and the independent exponent checker arrays. -/
structure Layout (v : Party) where
  /-- The physical header, declared lengths and packed selector buffer. -/
  admission : NativeAdmission.Layout v
  /-- The literal scalar stream, public exponents and private counter bank. -/
  exponents : NativeClaim.Layout

/-- The two writable banks are disjoint and the public inputs outlive the first call. -/
structure Layout.Valid {v : Party} (L : Layout v) (w N u s k : ℕ) : Prop where
  /-- All selector and width addresses fit. -/
  admission : L.admission.Valid w N u s
  /-- All scalar-stream and exponent addresses fit. -/
  exponents : L.exponents.Valid w u k
  /-- Packing the selectors preserves the selected scalar addresses. -/
  numbers_before_entries : L.admission.numbers + u ≤ L.exponents.entries
  /-- Packing the selectors preserves the public exponent vector. -/
  numbers_before_claim : L.admission.numbers + u ≤ L.exponents.claim

private abbrev admitBank : Fin 143 → Fin 162 := Fin.castAdd 19
private abbrev claimBank (i : Fin 18) : Fin 162 := Fin.natAdd 143 (Fin.castAdd 1 i)
private abbrev one : Fin 162 := 161

/-- Final verdict of the local map and its exponent claim. -/
abbrev verdict : Fin 162 := 156

private def runClaim : Code .exact 162 :=
  .branch (.eq (admitBank NativeAdmission.verdict) one) (NativeClaim.code.rename claimBank)
    (.op (.const verdict 0))

/-- A failed descriptor is rejected before touching the scalar counter bank. -/
def code : Code .exact 162 := .seq (NativeAdmission.code.rename admitBank) runClaim

/-- Initialize both subprograms from the same physical memory. -/
def initial {v : Party} (L : Layout v) (N u s k : ℕ) (payload : Supply → ℕ)
    (mem : ℕ → ℕ) : Data 162 :=
  ⟨fun j => Fin.addCases (NativeAdmission.initial L.admission N u s payload mem).regs
    (Fin.addCases (NativeClaim.initial L.exponents u k mem).regs (fun _ : Fin 1 => 1)) j, mem⟩

private theorem admit_disjoint (j : Fin 143) (r : Fin 162) (hr : 143 ≤ r.val) :
    admitBank j ≠ r := by
  intro he
  have hv : j.val = r.val := congrArg Fin.val he
  have := j.isLt
  omega

private theorem claim_inj : claimBank.Injective :=
  (Fin.natAdd_injective 19 143).comp (Fin.castAdd_injective 18 1)

/-- The physical private job accepts exactly the checked local monomial with the stated
public exponent vector. The scalar-address tape is needed only on admitted inputs. -/
theorem exec {w N u s k : ℕ} (v : Party) (L : Layout v) (valid : L.Valid w N u s k)
    (width : Fin N → Supply → ℕ) (target : Demand → ℕ) (payload : Supply → ℕ)
    (fields : (e : Incident v) → SelectorField u s (payload e.val))
    (output : Fin u → BitString (targetWidth target v)) (mem : ℕ → ℕ)
    (index : EntryIndex width target ≃ Fin k)
    (hBudget : ∀ e, Fits w (∑ i : Fin u,
      let j := (BitString.equivFin s ((fields (anchor v)).header i)).val
      if h : j < N then width ⟨j, h⟩ e else 0))
    (hTable : ∀ (i : Fin N) (j : Fin 8),
      mem (L.admission.table + 8 * i.val + j.val) = width i (NativeAdmission.supplyOrder j))
    (hRead : ∀ (e : Incident v) (i : Fin u) (j : Fin s),
      mem (L.admission.header e + i.val * s + j.val) = ((fields e).header i j).toNat)
    (hEntries : ∀ labels, localEntry width target v payload fields output = some labels →
      ∀ i : Fin u,
        mem (L.exponents.entries + i.val) = L.exponents.counters + (index (labels i)).val) :
    ∃ y, ExecWithin w code (initial L N u s k payload mem) y
        (NativeAdmission.ticks u s + (8 * u + 14 * k + 8)) ∧
      (∀ a, (a < L.admission.numbers ∨ L.admission.numbers + u ≤ a) →
        (a < L.exponents.counters ∨ L.exponents.counters + k ≤ a) → y.mem a = mem a) ∧
      y.regs verdict ≤ 1 ∧
      (y.regs verdict = 1 ↔ ∃ labels,
        localEntry width target v payload fields output = some labels ∧
          ∀ e, mem (L.exponents.claim + (index e).val) = exponent labels e) := by
  let x := initial L N u s k payload mem
  have hi := Fin.castAdd_injective 143 19
  have hv : x.comap admitBank = NativeAdmission.initial L.admission N u s payload mem := by
    apply Data.ext
    · funext j
      simp only [x, Data.comap_regs, initial, Fin.addCases_left]
    · rfl
  obtain ⟨a, ha, hm, _, _, hp⟩ := NativeAdmission.exec v L.admission valid.admission
    width target payload fields output mem hBudget hTable hRead
  let z := a.extend admitBank x
  have hAdmit : ExecWithin w (NativeAdmission.code.rename admitBank) x z
      (NativeAdmission.ticks u s) := ExecWithin.rename hi (hv.symm ▸ ha)
  have hBit : z.regs (admitBank NativeAdmission.verdict) = a.regs NativeAdmission.verdict :=
    Data.extend_regs_of_eq hi a x _ _ rfl
  have hOne : z.regs one = 1 := by
    rw [Data.extend_regs_of_forall_ne a x _ (fun j => admit_disjoint j _ (by decide))]
    change x.regs (Fin.natAdd 143 (Fin.natAdd 18 (0 : Fin 1))) = 1
    simp only [x, initial, Fin.addCases_right]
  have hGuard : (Cond.eq (admitBank NativeAdmission.verdict) one).Holds z ↔
      (localEntry width target v payload fields output).isSome := by
    change z.regs (admitBank NativeAdmission.verdict) = z.regs one ↔ _
    rw [hBit, hOne, hp]
  cases hLocal : localEntry width target v payload fields output with
  | none =>
    have fail : ¬ (Cond.eq (admitBank NativeAdmission.verdict) one).Holds z := by
      simp only [hGuard, hLocal, Option.isSome_none, Bool.false_eq_true, not_false_eq_true]
    have stop := ExecWithin.branch_neg (pos := NativeClaim.code.rename claimBank) fail
      (ExecWithin.const (d := verdict) (fits_zero w))
    refine ⟨z.set verdict 0, (hAdmit.seq stop).mono (by omega), fun a h _ => hm a h, ?_, ?_⟩
    · simp only [Data.set_regs, Function.update_self, Nat.zero_le]
    · simp [Data.set_regs]
  | some labels =>
    have pass : (Cond.eq (admitBank NativeAdmission.verdict) one).Holds z := by
      simp only [hGuard, hLocal, Option.isSome_some]
    have hView : z.comap claimBank = NativeClaim.initial L.exponents u k z.mem := by
      apply Data.ext
      · funext j
        rw [Data.comap_regs, Data.extend_regs_of_forall_ne a x _
          (fun i => admit_disjoint i _ (by change 143 ≤ 143 + j.val; omega))]
        simp only [x, initial, claimBank, Fin.addCases_right, Fin.addCases_left]
        rfl
      · rfl
    have hReadLabels (i : Fin u) :
        z.mem (L.exponents.entries + i.val) = L.exponents.counters + (index (labels i)).val := by
      have h := valid.numbers_before_entries
      exact (hm _ (Or.inr (by omega))).trans (hEntries labels hLocal i)
    obtain ⟨b, hb, _, frame, hSmall, hAccept⟩ :=
      NativeClaim.exec_selected L.exponents index labels z.mem valid.exponents hReadLabels
    let y := b.extend claimBank z
    have hRun : ExecWithin w (NativeClaim.code.rename claimBank) z y (8 * u + 14 * k + 6) :=
      ExecWithin.rename claim_inj (hView.symm ▸ hb)
    have hFinal : y.regs verdict = b.regs NativeClaim.verdict :=
      Data.extend_regs_of_eq claim_inj b z _ _ rfl
    refine ⟨y, (hAdmit.seq (ExecWithin.branch_pos pass (neg := .op (.const verdict 0)) hRun)).mono
      (by omega), fun a hn hc => (frame a hc).trans (hm a hn), hFinal.symm ▸ hSmall, ?_⟩
    rw [hFinal, hAccept]
    simp only [Option.some.injEq]
    constructor
    · intro h
      refine ⟨labels, rfl, fun e => ?_⟩
      have he : a.mem (L.exponents.claim + (index e).val) = exponent labels e := h e
      have hn := valid.numbers_before_claim
      rw [hm _ (Or.inr (by omega))] at he
      exact he
    · rintro ⟨labels', rfl, h⟩ e
      have hn := valid.numbers_before_claim
      exact (hm _ (Or.inr (by omega))).trans (h e)

end Cslib.Circuits.Frontier.SixPartyLayout.NativeLocalJob

end
