/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.CompressorLocalEntries
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.CompressorLocalJob
import CslibFrontier.Computability.WordRAM.RegisterFrame

/-!
# Native six-party job from physical payload bits and exponent claims

Admission, the coordinate scan and address lookup, and the exponent test run in
a single fixed native program. Scratch banks can start with arbitrary contents.
The scalar tape is written by the job, so admission requires only the raw
descriptor and the read-only lookup tables.
-/

public section

namespace Cslib.Circuits.Frontier.SixPartyLayout.NativeRawLocalJob

open Cslib.WordRAM

/-- Addresses for the raw entry and its dense exponent claim. -/
structure Layout (v : Party) where
  /-- The physical descriptor, lookup tables, and entry scratch. -/
  entry : NativeLocalEntries.Layout v
  /-- Read-only exponent claims. -/
  claim : ℕ

/-- View the two entry banks from the exponent checker. -/
@[expose] def Layout.exponents {v : Party} (L : Layout v) : NativeClaim.Layout :=
  ⟨L.entry.entries, L.claim, L.entry.counters⟩

/-- Input banks survive all earlier stages and native arithmetic fits. -/
structure Layout.Valid {v : Party} (L : Layout v) (w N u s B k : ℕ)
    (payload : Supply → ℕ) (outWidth : ℕ) : Prop where
  /-- Admission's header and selector operations fit. -/
  admission : L.entry.admission.Valid w N u s
  /-- The sum of the selected coordinate widths fits a word. -/
  sum_fits : Fits w (u * B)
  /-- Both writes of the entry computation fit. -/
  entries : L.entry.Valid w N u s B k payload outWidth
  /-- The counter and claim ranges fit. -/
  exponents : L.exponents.Valid w u k
  /-- Admission leaves every raw supply payload intact. -/
  source_before : ∀ e, L.entry.admission.header e + u * s + payload e.val ≤
    L.entry.admission.numbers
  /-- Admission leaves the target literal width intact. -/
  target_width_before : L.entry.targetWidthCell < L.entry.admission.numbers
  /-- Admission leaves unused slot width zero. -/
  zero_before : L.entry.zeroWidth < L.entry.admission.numbers
  /-- Admission leaves the padded target tape intact. -/
  target_before : L.entry.targetBits + u * outWidth ≤ L.entry.admission.numbers
  /-- Admission leaves the scalar index table intact. -/
  table_before : L.entry.table + NativeScalar.slots N B ≤ L.entry.admission.numbers
  /-- The exponent claim lies beyond both address scratch banks. -/
  claim_after : L.entry.entries + u ≤ L.claim

/-- The physical requirements for reading one motif and preparing its entries.
The continuation's counter and claim policy is independent of these read banks. -/
structure EntryReady {v : Party} (E : NativeLocalEntries.Layout v) (w N u s B k : ℕ)
    (payload : Supply → ℕ) (outWidth : ℕ) : Prop where
  /-- Admission's header and selector operations fit. -/
  admission : E.admission.Valid w N u s
  /-- The sum of the selected coordinate widths fits a word. -/
  sum_fits : Fits w (u * B)
  /-- The scalar-address emitter fits. -/
  entries : E.Valid w N u s B k payload outWidth
  /-- Admission preserves the physical supply bits. -/
  source_before : ∀ e, E.admission.header e + u * s + payload e.val ≤ E.admission.numbers
  /-- Admission preserves the target width. -/
  target_width_before : E.targetWidthCell < E.admission.numbers
  /-- Admission preserves the zero width of unused coordinate slots. -/
  zero_before : E.zeroWidth < E.admission.numbers
  /-- Admission preserves the padded target image. -/
  target_before : E.targetBits + u * outWidth ≤ E.admission.numbers
  /-- Admission preserves the fixed index table. -/
  table_before : E.table + NativeScalar.slots N B ≤ E.admission.numbers

/-- The original one-motif checker already supplies the common preparation requirements. -/
theorem Layout.Valid.entryReady {v : Party} {L : Layout v} {w N u s B k : ℕ}
    {payload : Supply → ℕ} {outWidth : ℕ}
    (h : L.Valid w N u s B k payload outWidth) :
    EntryReady L.entry w N u s B k payload outWidth :=
  ⟨h.admission, h.sum_fits, h.entries, h.source_before, h.target_width_before, h.zero_before,
    h.target_before, h.table_before⟩

private abbrev admitBank : Fin 143 → Fin 377 := Fin.castAdd 234
private abbrev emitBank (i : Fin 215) : Fin 377 := Fin.natAdd 143 (Fin.castAdd 19 i)
private abbrev claimBank (i : Fin 18) : Fin 377 :=
  Fin.natAdd 143 (Fin.natAdd 215 (Fin.castAdd 1 i))
private abbrev one : Fin 377 := 376

/-- The final one-bit verdict. -/
abbrev verdict : Fin 377 := 371

private def withEntries (tail : Code .exact 377) : Code .exact 377 :=
  .seq (NativeAdmission.code.rename admitBank) <|
    .branch (.eq (admitBank NativeAdmission.verdict) one)
      (.seq (NativeLocalEntries.code.rename emitBank) tail) (.op (.const verdict 0))

/-- One uniform native program for local entry validation and exponent claims. -/
def code : Code .exact 377 := withEntries (NativeClaim.code.rename claimBank)

/-- Independent fixed register banks for admission, entry generation and claims. -/
def initial {v : Party} (L : Layout v) (N u s B k : ℕ) (payload : Supply → ℕ)
    (mem : ℕ → ℕ) : Data 377 :=
  ⟨fun j => Fin.addCases (NativeAdmission.initial L.entry.admission N u s payload mem).regs
    (Fin.addCases (NativeLocalEntries.initial L.entry u s B mem).regs
      (Fin.addCases (NativeClaim.initial L.exponents u k mem).regs (fun _ : Fin 1 => 1))) j,
    mem⟩

/-- The register image depends on the motif description and declared lengths. -/
theorem initial_regs {v : Party} (L : Layout v) (N u s B k : ℕ) (payload : Supply → ℕ)
    (mem₁ mem₂ : ℕ → ℕ) :
    (initial L N u s B k payload mem₁).regs = (initial L N u s B k payload mem₂).regs := by
  rfl

/-- The raw job starts on the caller's memory. -/
theorem initial_mem {v : Party} (L : Layout v) (N u s B k : ℕ) (payload : Supply → ℕ)
    (mem : ℕ → ℕ) : (initial L N u s B k payload mem).mem = mem := by
  rfl

/-- Common clock including the failing admission branch. -/
@[expose] def ticks (u s B k : ℕ) : ℕ :=
  NativeAdmission.ticks u s + NativeLocalEntries.ticks u B + (8 * u + 14 * k + 8)

private theorem away_admit (i : Fin 143) (r : Fin 377) (h : 143 ≤ r.val) :
    admitBank i ≠ r := by
  intro hEq
  have hv : i.val = r.val := congrArg Fin.val hEq
  have hi := i.isLt
  omega

private theorem away_emit (i : Fin 215) (r : Fin 377) (h : 358 ≤ r.val) :
    emitBank i ≠ r := by
  intro hEq
  have hv : 143 + i.val = r.val := congrArg Fin.val hEq
  have hi := i.isLt
  omega

private theorem emit_inj : emitBank.Injective :=
  (Fin.natAdd_injective 234 143).comp (Fin.castAdd_injective 215 19)

private theorem claim_inj : claimBank.Injective :=
  (Fin.natAdd_injective 234 143).comp
    ((Fin.natAdd_injective 19 215).comp (Fin.castAdd_injective 18 1))

private theorem entry_labels {N u s : ℕ} (width : Fin N → Supply → ℕ)
    (target : Demand → ℕ) (v : Party) (payload : Supply → ℕ)
    (fields : (e : Incident v) → SelectorField u s (payload e.val))
    (output : Fin u → BitString (targetWidth target v))
    (labels : Fin u → EntryIndex width target)
    (h : localEntry width target v payload fields output = some labels) :
    ∃ selector, decodeSelectors N (fields (anchor v)).header = some selector ∧
      ∃ hp : payloadWidth width selector = payload,
        readEntries width target v selector payload hp (fun e => (fields e).bits) output =
          labels := by
  unfold localEntry at h
  split at h
  · cases hs : decodeSelectors N (fields (anchor v)).header with
    | none => simp [hs] at h
    | some selector =>
      by_cases hp : payloadWidth width selector = payload
      · exact ⟨selector, rfl, hp,
          Option.some.inj (by simpa only [hs, Option.bind_some, dite_eq_left hp] using h)⟩
      · simp [hs, hp] at h
  · contradiction

private theorem selector_number {N u s : ℕ} {header : Fin u → BitString s}
    {selector : Fin u → Fin N} (h : decodeSelectors N header = some selector) (i : Fin u) :
    (BitString.equivFin s (header i)).val = (selector i).val := by
  unfold decodeSelectors at h
  split at h
  · obtain rfl := Option.some.inj h
    rfl
  · contradiction

private theorem runWithEntries {w N u s k : ℕ} (v : Party) (L : Layout v)
    (width : Fin N → Supply → ℕ) (target : Demand → ℕ) (payload : Supply → ℕ)
    (S : NativeScalar.Shape width target)
    (valid : EntryReady L.entry w N u s S.bits k payload (targetWidth target v))
    (fields : (e : Incident v) → SelectorField u s (payload e.val))
    (output : Fin u → BitString (targetWidth target v)) (mem : ℕ → ℕ)
    (index : EntryIndex width target → Fin k)
    (hWidths : ∀ (i : Fin N) (j : Fin 8),
      mem (L.entry.admission.table + 8 * i.val + j.val) = width i (NativeAdmission.supplyOrder j))
    (hHeaders : ∀ (e : Incident v) (i : Fin u) (j : Fin s),
      mem (L.entry.admission.header e + i.val * s + j.val) = ((fields e).header i j).toNat)
    (hBits : ∀ (e : Incident v) (j : Fin (payload e.val)),
      mem (L.entry.admission.header e + u * s + j.val) = ((fields e).bits j).toNat)
    (hZero : mem L.entry.zeroWidth = 0)
    (hWidth : mem L.entry.targetWidthCell = targetWidth target v)
    (hTarget : ∀ (i : Fin u) (j : Fin (targetWidth target v)),
      mem (L.entry.targetBits + i.val * targetWidth target v + j.val) = (output i j).toNat)
    (hTable : ∀ i : Fin (NativeScalar.slots N S.bits),
      mem (L.entry.table + i.val) = NativeScalar.tableWord S index i)
    {tail : Code .exact 377} {T : ℕ} {Result : Data 377 → Prop}
    (onNone : localEntry width target v payload fields output = none →
      ∀ z : Data 377,
        (∀ a, a < L.entry.admission.numbers ∨ L.entry.admission.numbers + u ≤ a →
          z.mem a = mem a) → Result (z.set verdict 0))
    (onSome : ∀ labels, localEntry width target v payload fields output = some labels →
      ∀ z : Data 377, z.comap claimBank = NativeClaim.initial L.exponents u k z.mem →
        (∀ i : Fin u,
          z.mem (L.entry.entries + i.val) = L.entry.counters + (index (labels i)).val) →
        (∀ a, (a < L.entry.admission.numbers ∨ L.entry.admission.numbers + u ≤ a) →
          (a < L.entry.rows ∨ L.entry.rows + u * 9 ≤ a) →
          (a < L.entry.entries ∨ L.entry.entries + u ≤ a) → z.mem a = mem a) →
        ∃ y, ExecWithin w tail z y T ∧ Result y) :
    ∃ y, ExecWithin w (withEntries tail) (initial L N u s S.bits k payload mem) y
      (NativeAdmission.ticks u s + NativeLocalEntries.ticks u S.bits + T + 2) ∧ Result y := by
  let x := initial L N u s S.bits k payload mem
  have hAdmitInj := Fin.castAdd_injective 143 234
  have hView : x.comap admitBank = NativeAdmission.initial L.entry.admission N u s payload mem := by
    apply Data.ext
    · funext i
      simp only [x, initial, Data.comap_regs, Fin.addCases_left]
    · rfl
  obtain ⟨a, ha, haFrame, hNumbers, _, hAccept⟩ := NativeAdmission.exec v L.entry.admission
    valid.admission width target payload fields output mem (by
      intro e
      apply valid.sum_fits.of_le
      rw [show u * S.bits = ∑ _ : Fin u, S.bits by simp]
      apply Finset.sum_le_sum
      intro i _
      dsimp only
      split
      · exact S.source_fits _ _
      · exact Nat.zero_le _) hWidths hHeaders
  let z := a.extend admitBank x
  have hAdmit := ExecWithin.rename hAdmitInj (hView.symm ▸ ha)
  have hAReg : z.regs (admitBank NativeAdmission.verdict) = a.regs NativeAdmission.verdict :=
    Data.extend_regs_of_eq hAdmitInj a x _ _ rfl
  have hOne : z.regs one = 1 := by
    rw [Data.extend_regs_of_forall_ne a x _ (fun i => away_admit i _ (by decide))]
    change x.regs (Fin.natAdd 143 (Fin.natAdd 215 (Fin.natAdd 18 (0 : Fin 1)))) = 1
    simp only [x, initial, Fin.addCases_right]
  have hGuard : (Cond.eq (admitBank NativeAdmission.verdict) one).Holds z ↔
      (localEntry width target v payload fields output).isSome := by
    change z.regs (admitBank NativeAdmission.verdict) = z.regs one ↔ _
    rw [hAReg, hOne, hAccept]
  cases hLocal : localEntry width target v payload fields output with
  | none =>
    have hFail : ¬(Cond.eq (admitBank NativeAdmission.verdict) one).Holds z := by
      simp only [hGuard, hLocal, Option.isSome_none, Bool.false_eq_true, not_false_eq_true]
    have hStop := ExecWithin.branch_neg
      (pos := .seq (NativeLocalEntries.code.rename emitBank) tail) hFail
      (ExecWithin.const (d := verdict) (fits_zero w))
    exact ⟨z.set verdict 0, (hAdmit.seq hStop).mono (by unfold NativeLocalEntries.ticks; omega),
      onNone hLocal z haFrame⟩
  | some labels =>
    have hPass : (Cond.eq (admitBank NativeAdmission.verdict) one).Holds z := by
      simp only [hGuard, hLocal, Option.isSome_some]
    have prepare :
        ∃ t, ExecWithin w (NativeLocalEntries.code.rename emitBank) z t
            (NativeLocalEntries.ticks u S.bits) ∧
          t.comap claimBank = NativeClaim.initial L.exponents u k t.mem ∧
          (∀ i : Fin u,
            t.mem (L.entry.entries + i.val) = L.entry.counters + (index (labels i)).val) ∧
          ∀ p, (p < L.entry.admission.numbers ∨ L.entry.admission.numbers + u ≤ p) →
            (p < L.entry.rows ∨ L.entry.rows + u * 9 ≤ p) →
            (p < L.entry.entries ∨ L.entry.entries + u ≤ p) → t.mem p = mem p := by
      obtain ⟨selector, hDecode, hp, hLabels⟩ :=
        entry_labels width target v payload fields output labels hLocal
      have below p (h : p < L.entry.admission.numbers) : a.mem p = mem p :=
        haFrame p (Or.inl h)
      have row_width (i : Fin N) (j : Fin 8) :
          a.mem (L.entry.admission.table + 8 * i.val + j.val) =
            width i (NativeAdmission.supplyOrder j) := by
        have hb := valid.admission.table_before
        have hi := i.isLt
        have hj := j.isLt
        exact (below _ (by omega)).trans (hWidths i j)
      have bits (e : Incident v) (j : Fin (payload e.val)) :
          a.mem (L.entry.admission.header e + u * s + j.val) = ((fields e).bits j).toNat := by
        have hb := valid.source_before e
        have hj := j.isLt
        exact (below _ (by omega)).trans (hBits e j)
      have dst (i : Fin u) (j : Fin (targetWidth target v)) :
          a.mem (L.entry.targetBits + i.val * targetWidth target v + j.val) =
            (output i j).toNat := by
        have hb := valid.target_before
        have hi := Nat.mul_le_mul_right (targetWidth target v) i.isLt
        have hj := j.isLt
        rw [Nat.succ_mul] at hi
        exact (below _ (by omega)).trans (hTarget i j)
      have tbl (i : Fin (NativeScalar.slots N S.bits)) :
          a.mem (L.entry.table + i.val) = NativeScalar.tableWord S index i := by
        have hb := valid.table_before
        have hi := i.isLt
        exact (below _ (by omega)).trans (hTable i)
      obtain ⟨b, hb, hEntry, hbFrame⟩ := NativeLocalEntries.exec_selected L.entry S index payload
        valid.entries selector hp fields output a.mem
        (fun i => (hNumbers i).trans (selector_number hDecode i)) row_width bits
        ((below _ valid.zero_before).trans hZero)
        ((below _ valid.target_width_before).trans hWidth) dst tbl
      let t := b.extend emitBank z
      have hEntryView :
          z.comap emitBank = NativeLocalEntries.initial L.entry u s S.bits a.mem := by
        apply Data.ext
        · funext i
          rw [Data.comap_regs, Data.extend_regs_of_forall_ne a x _
            (fun j => away_admit j _ (by change 143 ≤ 143 + i.val; omega))]
          simp only [x, initial, emitBank, Fin.addCases_right, Fin.addCases_left]
          exact congrFun (NativeLocalEntries.initial_regs L.entry u s S.bits mem a.mem) i
        · rw [NativeLocalEntries.initial_mem]
          rfl
      have hEmit : ExecWithin w (NativeLocalEntries.code.rename emitBank) z t
          (NativeLocalEntries.ticks u S.bits) :=
        ExecWithin.rename emit_inj (hEntryView.symm ▸ hb)
      have hClaimView : t.comap claimBank = NativeClaim.initial L.exponents u k t.mem := by
        apply Data.ext
        · funext i
          have hi : 358 ≤ (claimBank i).val := by change 358 ≤ 143 + (215 + i.val); omega
          rw [Data.comap_regs, Data.extend_regs_of_forall_ne b z _ (fun j => away_emit j _ hi),
            Data.extend_regs_of_forall_ne a x _ (fun j => away_admit j _ (by omega))]
          simp only [x, initial, claimBank, Fin.addCases_right, Fin.addCases_left]
          rfl
        · rfl
      refine ⟨t, hEmit, hClaimView, ?_, ?_⟩
      · intro i
        rw [← hLabels]
        exact hEntry i
      · intro p hp hr he
        exact (hbFrame p hr he).trans (haFrame p hp)
    obtain ⟨t, hEmit, hView, hEntry, hFrame⟩ := prepare
    obtain ⟨y, hy, hResult⟩ := onSome labels hLocal t hView hEntry hFrame
    have hRun := hAdmit.seq (ExecWithin.branch_pos hPass (neg := .op (.const verdict 0))
      (hEmit.seq hy))
    exact ⟨y, hRun.mono (by omega), hResult⟩

/-- Realize the checked local monomial and its dense exponent vector from the actual
descriptor bits and fixed advice tables. Every address outside the four writable banks
is preserved. A failed admission writes only its numeric scratch. -/
theorem exec {w N u s k : ℕ} (v : Party) (L : Layout v)
    (width : Fin N → Supply → ℕ) (target : Demand → ℕ) (payload : Supply → ℕ)
    (S : NativeScalar.Shape width target)
    (valid : L.Valid w N u s S.bits k payload (targetWidth target v))
    (fields : (e : Incident v) → SelectorField u s (payload e.val))
    (output : Fin u → BitString (targetWidth target v)) (mem : ℕ → ℕ)
    (index : EntryIndex width target ≃ Fin k)
    (hWidths : ∀ (i : Fin N) (j : Fin 8),
      mem (L.entry.admission.table + 8 * i.val + j.val) = width i (NativeAdmission.supplyOrder j))
    (hHeaders : ∀ (e : Incident v) (i : Fin u) (j : Fin s),
      mem (L.entry.admission.header e + i.val * s + j.val) = ((fields e).header i j).toNat)
    (hBits : ∀ (e : Incident v) (j : Fin (payload e.val)),
      mem (L.entry.admission.header e + u * s + j.val) = ((fields e).bits j).toNat)
    (hZero : mem L.entry.zeroWidth = 0)
    (hWidth : mem L.entry.targetWidthCell = targetWidth target v)
    (hTarget : ∀ (i : Fin u) (j : Fin (targetWidth target v)),
      mem (L.entry.targetBits + i.val * targetWidth target v + j.val) = (output i j).toNat)
    (hTable : ∀ i : Fin (NativeScalar.slots N S.bits),
      mem (L.entry.table + i.val) = NativeScalar.tableWord S index i) :
    ∃ y, ExecWithin w code (initial L N u s S.bits k payload mem) y (ticks u s S.bits k) ∧
      (∀ a, (a < L.entry.admission.numbers ∨ L.entry.admission.numbers + u ≤ a) →
        (a < L.entry.rows ∨ L.entry.rows + u * 9 ≤ a) →
        (a < L.entry.entries ∨ L.entry.entries + u ≤ a) →
        (a < L.entry.counters ∨ L.entry.counters + k ≤ a) → y.mem a = mem a) ∧
      y.regs verdict ≤ 1 ∧
      (y.regs verdict = 1 ↔ ∃ labels,
        localEntry width target v payload fields output = some labels ∧
          ∀ e, mem (L.claim + (index e).val) = exponent labels e) := by
  let accepts := fun y : Data 377 =>
    (∀ a, (a < L.entry.admission.numbers ∨ L.entry.admission.numbers + u ≤ a) →
      (a < L.entry.rows ∨ L.entry.rows + u * 9 ≤ a) →
      (a < L.entry.entries ∨ L.entry.entries + u ≤ a) →
      (a < L.entry.counters ∨ L.entry.counters + k ≤ a) → y.mem a = mem a) ∧
    y.regs verdict ≤ 1 ∧
    (y.regs verdict = 1 ↔ ∃ labels, localEntry width target v payload fields output = some labels ∧
      ∀ e, mem (L.claim + (index e).val) = exponent labels e)
  suffices ∃ y, ExecWithin w code (initial L N u s S.bits k payload mem) y
      (NativeAdmission.ticks u s + NativeLocalEntries.ticks u S.bits + (8 * u + 14 * k + 6) + 2) ∧
        accepts y by
    obtain ⟨y, hy, hResult⟩ := this
    exact ⟨y, hy.mono (by unfold ticks; omega), hResult⟩
  apply runWithEntries v L width target payload S valid.entryReady fields
    output mem index hWidths hHeaders hBits hZero hWidth hTarget hTable
  · intro hLocal z hm
    refine ⟨fun p hp _ _ _ => hm p hp, ?_, ?_⟩
    · simp only [Data.set_regs, Function.update_self, Nat.zero_le]
    · simp [Data.set_regs, hLocal]
  · intro labels hLocal t hClaimView hReadLabels frame
    obtain ⟨c, hc, _, hcFrame, hSmall, hExact⟩ :=
      NativeClaim.exec_selected L.exponents index labels t.mem valid.exponents hReadLabels
    let y := c.extend claimBank t
    have hClaim : ExecWithin w (NativeClaim.code.rename claimBank) t y (8 * u + 14 * k + 6) :=
      ExecWithin.rename claim_inj (hClaimView.symm ▸ hc)
    have hFinal : y.regs verdict = c.regs NativeClaim.verdict :=
      Data.extend_regs_of_eq claim_inj c t _ _ rfl
    refine ⟨y, hClaim, fun p h₁ h₂ h₃ h₄ => (hcFrame p h₄).trans (frame p h₁ h₂ h₃),
      hFinal.symm ▸ hSmall, ?_⟩
    have hClaimMem (e : EntryIndex width target) :
        t.mem (L.claim + (index e).val) = mem (L.claim + (index e).val) := by
      have ha := valid.claim_after
      have hn := valid.entries.numbers_before
      have hr := valid.entries.rows_before
      exact frame _ (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega))
    rw [hFinal, hExact, hLocal]
    simp only [Layout.exponents, Option.some.injEq]
    constructor
    · intro h
      exact ⟨labels, rfl, fun e => (hClaimMem e).symm.trans (h e)⟩
    · rintro ⟨_, rfl, h⟩ e
      exact (hClaimMem e).trans (h e)

private abbrev claimTallyBank (i : Fin 6) : Fin 18 := Fin.natAdd 4 (Fin.castAdd 8 i)
private abbrev accumulateBank := claimBank ∘ claimTallyBank

private theorem accumulate_inj : accumulateBank.Injective :=
  claim_inj.comp ((Fin.natAdd_injective 14 4).comp (Fin.castAdd_injective 6 8))

private def addCounts : Code .exact 377 :=
  .seq (RecordTally.code.rename accumulateBank) (.op (.const verdict 1))

/-- Check one raw occurrence and add its actual scalar multiplicities to the
shared dense counter bank. A rejected occurrence adds nothing. -/
def accumulateCode : Code .exact 377 := withEntries addCounts

/-- The initial arguments contain the physical motif and the common counter bank.
There is no per-occurrence exponent claim. -/
@[expose] def accumulateInitial {v : Party} (E : NativeLocalEntries.Layout v) (N u s B k : ℕ)
    (payload : Supply → ℕ) (mem : ℕ → ℕ) : Data 377 :=
  initial ⟨E, 0⟩ N u s B k payload mem

/-- Common clock for generating and adding the local exponents, including rejection. -/
@[expose] def accumulateTicks (u s B : ℕ) : ℕ :=
  NativeAdmission.ticks u s + NativeLocalEntries.ticks u B + (8 * u + 5)

/-- Add the selected entries to their numbers in the common scalar bank.
The bit records admission. Outside the three motif scratch banks and the shared counters,
the physical memory matches the caller's original memory. -/
theorem accumulate_global_exec {w N u s k : ℕ} (v : Party) (E : NativeLocalEntries.Layout v)
    (width : Fin N → Supply → ℕ) (target : Demand → ℕ) (payload : Supply → ℕ)
    (S : NativeScalar.Shape width target)
    (valid : EntryReady E w N u s S.bits k payload (targetWidth target v))
    (fields : (e : Incident v) → SelectorField u s (payload e.val))
    (output : Fin u → BitString (targetWidth target v)) (mem : ℕ → ℕ)
    (index : EntryIndex width target → Fin k)
    (hWidths : ∀ (i : Fin N) (j : Fin 8),
      mem (E.admission.table + 8 * i.val + j.val) = width i (NativeAdmission.supplyOrder j))
    (hHeaders : ∀ (e : Incident v) (i : Fin u) (j : Fin s),
      mem (E.admission.header e + i.val * s + j.val) = ((fields e).header i j).toNat)
    (hBits : ∀ (e : Incident v) (j : Fin (payload e.val)),
      mem (E.admission.header e + u * s + j.val) = ((fields e).bits j).toNat)
    (hZero : mem E.zeroWidth = 0)
    (hWidth : mem E.targetWidthCell = targetWidth target v)
    (hTarget : ∀ (i : Fin u) (j : Fin (targetWidth target v)),
      mem (E.targetBits + i.val * targetWidth target v + j.val) = (output i j).toNat)
    (hTable : ∀ i : Fin (NativeScalar.slots N S.bits),
      mem (E.table + i.val) = NativeScalar.tableWord S index i)
    (hSeparate : E.entries + u ≤ E.counters)
    (hCap : ∀ j : Fin k, Fits w (mem (E.counters + j.val) + u)) :
    let selected := localEntry width target v payload fields output
    ∃ y, ExecWithin w accumulateCode (accumulateInitial E N u s S.bits k payload mem) y
        (accumulateTicks u s S.bits) ∧
      y.regs verdict = selected.isSome.toNat ∧
      (∀ j : Fin k, y.mem (E.counters + j.val) = mem (E.counters + j.val) +
        selected.elim 0 (fun labels => exponent (index ∘ labels) j)) ∧
      ∀ a, (a < E.admission.numbers ∨ E.admission.numbers + u ≤ a) →
        (a < E.rows ∨ E.rows + u * 9 ≤ a) → (a < E.entries ∨ E.entries + u ≤ a) →
        (a < E.counters ∨ E.counters + k ≤ a) → y.mem a = mem a := by
  intro selected
  let out := fun y : Data 377 => y.regs verdict = selected.isSome.toNat ∧
    (∀ j : Fin k, y.mem (E.counters + j.val) = mem (E.counters + j.val) +
      selected.elim 0 (fun labels => exponent (index ∘ labels) j)) ∧
    ∀ a, (a < E.admission.numbers ∨ E.admission.numbers + u ≤ a) →
      (a < E.rows ∨ E.rows + u * 9 ≤ a) → (a < E.entries ∨ E.entries + u ≤ a) →
      (a < E.counters ∨ E.counters + k ≤ a) → y.mem a = mem a
  let L : Layout v := ⟨E, 0⟩
  have hNum := valid.entries.numbers_before
  have hRows := valid.entries.rows_before
  suffices ∃ y, ExecWithin w accumulateCode (accumulateInitial E N u s S.bits k payload mem) y
      (NativeAdmission.ticks u s + NativeLocalEntries.ticks u S.bits + (8 * u + 3) + 2) ∧
        out y by
    obtain ⟨y, hy, hv⟩ := this
    exact ⟨y, hy.mono (by unfold accumulateTicks; omega), hv⟩
  apply runWithEntries v L width target payload S valid fields output mem index
    hWidths hHeaders hBits hZero hWidth hTarget hTable
  · intro hLocal x hx
    dsimp only [L] at hx
    have hNone : selected = none := hLocal
    refine ⟨by simp [Data.set_regs, hNone], ?_, fun a ha _ _ _ => hx a ha⟩
    intro j
    have hOut := hx (E.counters + j.val) (Or.inr (by omega))
    simpa only [hNone, Option.elim_none, Nat.add_zero, Data.set_mem] using hOut
  · intro labels hLocal x hx hRead frame
    dsimp only [L] at frame
    have hSome : selected = some labels := hLocal
    have old (j : Fin k) :
        x.mem (E.counters + j.val) = mem (E.counters + j.val) :=
      frame _ (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega))
    obtain ⟨b, hb, hAdd, hm⟩ := NativeClaim.add_numbered_exec E.entries E.counters (index ∘ labels)
      x.mem hSeparate valid.entries.counters_fit hRead (fun i => by
        rw [old]
        exact (hCap _).of_le (Nat.add_le_add_left (exponent_le _ _) _))
    have hBank : x.comap accumulateBank = RecordTally.initial E.entries u x.mem := by
      apply Data.ext
      · funext i
        have hr := congrFun (congrArg Data.regs hx) (claimTallyBank i)
        simpa only [Data.comap_regs, accumulateBank, Function.comp_apply, claimTallyBank,
          NativeClaim.initial, Fin.addCases_right, Fin.addCases_left, Layout.exponents] using hr
      · rfl
    let z := b.extend accumulateBank x
    have hTally : ExecWithin w (RecordTally.code.rename accumulateBank) x z (8 * u + 2) :=
      ExecWithin.rename accumulate_inj ⟨_, le_rfl, hBank.symm ▸ hb⟩
    have hOne := valid.admission.two_fits.of_le (by decide : 1 ≤ 2)
    let y := z.set verdict 1
    have hFinish : ExecWithin (B := .exact) w (.op (.const verdict 1)) z y 1 :=
      ExecWithin.const hOne
    refine ⟨y, (hTally.seq hFinish).mono (by omega), ?_, ?_, ?_⟩
    · simp only [y, Data.set_regs, Function.update_self, hSome, Option.isSome_some,
        Bool.toNat_true]
    · intro j
      have hh := (hAdd j).trans
        (congrArg (· + exponent (index ∘ labels) j) (old j))
      simpa only [y, z, Data.set_mem, Data.extend_mem, hSome, Option.elim_some] using hh
    · intro a hn hr he hc
      exact (hm a hc).trans (frame a hn hr he)

/-- On a passing occurrence the exact local exponents are added to the previous counts.
The bit records admission. Outside the three motif scratch banks and the shared counters,
the physical memory matches the caller's original memory. -/
theorem accumulate_exec {w N u s k : ℕ} (v : Party) (E : NativeLocalEntries.Layout v)
    (width : Fin N → Supply → ℕ) (target : Demand → ℕ) (payload : Supply → ℕ)
    (S : NativeScalar.Shape width target)
    (valid : EntryReady E w N u s S.bits k payload (targetWidth target v))
    (fields : (e : Incident v) → SelectorField u s (payload e.val))
    (output : Fin u → BitString (targetWidth target v)) (mem : ℕ → ℕ)
    (index : EntryIndex width target ≃ Fin k)
    (hWidths : ∀ (i : Fin N) (j : Fin 8),
      mem (E.admission.table + 8 * i.val + j.val) = width i (NativeAdmission.supplyOrder j))
    (hHeaders : ∀ (e : Incident v) (i : Fin u) (j : Fin s),
      mem (E.admission.header e + i.val * s + j.val) = ((fields e).header i j).toNat)
    (hBits : ∀ (e : Incident v) (j : Fin (payload e.val)),
      mem (E.admission.header e + u * s + j.val) = ((fields e).bits j).toNat)
    (hZero : mem E.zeroWidth = 0)
    (hWidth : mem E.targetWidthCell = targetWidth target v)
    (hTarget : ∀ (i : Fin u) (j : Fin (targetWidth target v)),
      mem (E.targetBits + i.val * targetWidth target v + j.val) = (output i j).toNat)
    (hTable : ∀ i : Fin (NativeScalar.slots N S.bits),
      mem (E.table + i.val) = NativeScalar.tableWord S index i)
    (hSeparate : E.entries + u ≤ E.counters)
    (hCap : ∀ e, Fits w (mem (E.counters + (index e).val) + u)) :
    let selected := localEntry width target v payload fields output
    ∃ y, ExecWithin w accumulateCode (accumulateInitial E N u s S.bits k payload mem) y
        (accumulateTicks u s S.bits) ∧
      y.regs verdict = selected.isSome.toNat ∧
      (∀ e, y.mem (E.counters + (index e).val) = mem (E.counters + (index e).val) +
        selected.elim 0 (fun labels => exponent labels e)) ∧
      ∀ a, (a < E.admission.numbers ∨ E.admission.numbers + u ≤ a) →
        (a < E.rows ∨ E.rows + u * 9 ≤ a) → (a < E.entries ∨ E.entries + u ≤ a) →
        (a < E.counters ∨ E.counters + k ≤ a) → y.mem a = mem a := by
  have cap (j : Fin k) : Fits w (mem (E.counters + j.val) + u) := by
    obtain ⟨e, rfl⟩ := index.surjective j
    exact hCap e
  obtain ⟨y, run, accepted, counts, frame⟩ := accumulate_global_exec v E width target payload S
    valid fields output mem index hWidths hHeaders hBits hZero hWidth hTarget hTable hSeparate cap
  refine ⟨y, run, accepted, ?_, frame⟩
  intro e
  have count := counts (index e)
  cases h : localEntry width target v payload fields output with
  | none => simpa only [h, Option.elim_none] using count
  | some labels =>
    simp only [h, Option.elim_some] at count
    simp only [Option.elim_some]
    simpa only [exponent, Function.comp_apply, index.injective.eq_iff] using count

end Cslib.Circuits.Frontier.SixPartyLayout.NativeRawLocalJob

end
