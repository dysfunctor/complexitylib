/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeRefreshAdmission
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeRefreshCopyFields
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.CompressorExponentCheck
import CslibFrontier.Computability.WordRAM.RegisterFrame

/-!
# One native refresh occurrence accumulating its true scalar labels

Read the physical selector and width arguments. An admitted refresh row
extracts the exact copy entries from the padded ties and incident payloads
and accumulates their global scalar addresses. A rejected row leaves the
counter bank unchanged. The prepared field tape is read-only in both cases.
-/

public section

namespace Cslib.RotationMap.NativeRefreshJob

open Cslib.WordRAM PartyTensor Cslib.Circuits.Frontier.SixPartyLayout
open Cslib.Circuits.Frontier.PortRefresh
open NativeRefreshScalar Cslib.Circuits.Arithmetic.ParseTable.RecordWords

/-- Register count of the admitted digit and scalar scans. -/
abbrev scanRegs (extra : ℕ) := (extra + 1) * 21 + 26

/-- Register count of the port admission stage. -/
abbrev admitRegs := NativeRefreshAdmission.registers

private abbrev admitBank {probes columns extra : ℕ} :
    Fin (admitRegs probes columns) → Fin (admitRegs probes columns + (scanRegs extra + 7)) :=
  Fin.castAdd (scanRegs extra + 7)

private abbrev scanBank {probes columns extra : ℕ} (i : Fin (scanRegs extra)) :
    Fin (admitRegs probes columns + (scanRegs extra + 7)) :=
  Fin.natAdd (admitRegs probes columns) (Fin.castAdd 7 i)

private abbrev tallyBank {probes columns extra : ℕ} (i : Fin 6) :
    Fin (admitRegs probes columns + (scanRegs extra + 7)) :=
  Fin.natAdd (admitRegs probes columns) (Fin.natAdd (scanRegs extra) (Fin.castAdd 1 i))

private abbrev zero (probes columns extra : ℕ) :
    Fin (admitRegs probes columns + (scanRegs extra + 7)) :=
  Fin.natAdd (admitRegs probes columns) (Fin.natAdd (scanRegs extra) (Fin.natAdd 6 (0 : Fin 1)))

/-- The final native Boolean admission bit of this occurrence. -/
abbrev verdict (probes columns extra : ℕ) :
    Fin (NativeRefreshAdmission.registers probes columns + ((extra + 1) * 21 + 26 + 7)) :=
  Fin.castAdd ((extra + 1) * 21 + 26 + 7) (NativeRefreshAdmission.verdict probes columns)

private def readAndTally (probes columns extra : ℕ) :
    Code .exact (admitRegs probes columns + (scanRegs extra + 7)) :=
  .seq ((rowsCode extra).rename scanBank) (RecordTally.code.rename tallyBank)

/-- Execute the native occurrence against the common counter bank. -/
def code (probes columns extra : ℕ) :
    Code .exact (admitRegs probes columns + (scanRegs extra + 7)) :=
  .seq ((NativeRefreshAdmission.code probes columns).rename admitBank)
    (.branch (.lt (zero probes columns extra) (verdict probes columns extra))
      (readAndTally probes columns extra) (.op (.copy (zero probes columns extra)
        (zero probes columns extra))))

/-- Pay for admission, conditional digit and scalar reads, and accumulation. -/
def ticks (probes columns extra u s bits : ℕ) : ℕ :=
  NativeRefreshAdmission.ticks probes columns u s + rowsTicks (extra + 1) u bits + (8 * u + 2) + 2

variable {V D K : Type} {G : RotationMap V D} {base : RefreshTie V → ℕ}
  (S : RefreshTable G base K) (v : V) (i₀ : D) {probes columns extra : ℕ}
  (portOrder : Fin probes ≃ G.PortArcs v) (arcOrder : Fin columns ≃ V × D)
  (admit : SelectorAdmission.Layout (G.PortArcs v)) (rows : RowsLayout extra)

/-- Supply the native argument registers on the same prepared word image. -/
@[expose] def initial (u s bits : ℕ) (payload : V × D → ℕ) (mem : ℕ → ℕ) :
    Data (admitRegs probes columns + (scanRegs extra + 7)) :=
  ⟨fun i => Fin.addCases
    (NativeRefreshAdmission.initial G v i₀ portOrder arcOrder admit S.count u s payload mem).regs
    (Fin.addCases (rowsInitial rows u bits mem).regs
      (Fin.addCases (m := 6) (n := 1) (motive := fun _ => ℕ)
        (RecordTally.initial rows.output u mem).regs (fun _ => 0))) i, mem⟩

private theorem admit_ne {p c x : ℕ} (i : Fin (admitRegs p c))
    (j : Fin (admitRegs p c + (scanRegs x + 7))) (hj : admitRegs p c ≤ j.val) :
    admitBank i ≠ j := by
  intro same
  have he : i.val = j.val := congrArg Fin.val same
  have hi := i.isLt
  omega

private theorem scan_ne {p c x : ℕ} (i : Fin (scanRegs x))
    (j : Fin (admitRegs p c + (scanRegs x + 7)))
    (hj : j.val < admitRegs p c ∨ admitRegs p c + scanRegs x ≤ j.val) : scanBank i ≠ j := by
  intro same
  have he : admitRegs p c + i.val = j.val := congrArg Fin.val same
  have hi := i.isLt
  omega

private theorem tally_ne {p c x : ℕ} (i : Fin 6) (j : Fin (admitRegs p c + (scanRegs x + 7)))
    (hj : j.val < admitRegs p c + scanRegs x) : tallyBank i ≠ j := by
  intro same
  have he : admitRegs p c + (scanRegs x + i.val) = j.val := congrArg Fin.val same
  omega

variable [Fintype V] [DecidableEq V] [Fintype D]

/-- Run the complete native refresh occurrence on its actual prepared map inputs.
An admitted row adds the monomial's literal global counts. A failed admission
changes neither counters nor shared fields. -/
theorem exec {w u s k : ℕ} (shape : Shape S v (extra + 1))
    (number : S.PortParameter → Fin k) (old : RefreshTie V → ℕ)
    (payload : V × D → ℕ)
    (demand : WireEnds tieSrc tieDst old v)
    (bits : (e : G.PortArcs v) → BitString (u * s + payload e.val)) (mem : ℕ → ℕ)
    (source : CopySources (G := G) (columnCount := columns) v)
    (valid : admit.Valid columns w S.count u s) (hSum : Fits w (u * shape.bits))
    (hCap : shape.bits ≤ w)
    (sameNumbers : rows.scatter.numbers = admit.numbers)
    (hEnd : Fits w (rows.scatter.rows + (extra + 1) + u * (extra + 1)))
    (hNumbers : admit.numbers + u ≤ rows.scatter.rows)
    (hTable : rows.table + slots S v shape ≤ admit.numbers)
    (hRows : rows.scatter.rows + u * (extra + 1) ≤ rows.output)
    (hOutput : Fits w (rows.output + u)) (hCounters : Fits w (rows.counters + k))
    (separate : rows.output + u ≤ rows.counters)
    (hWidths : ∀ (j : Fin S.count) (e : Fin columns),
      mem (admit.table + columns * j.val + e.val) = S.width j (arcOrder e))
    (hHeaders : ∀ (e : G.PortArcs v) (i : Fin u) (j : Fin s),
      mem (admit.header e + i.val * s + j.val) =
        (((SelectorField.equivBits u s (payload e.val)).symm (bits e)).header i j).toNat)
    (hTableRead : ∀ j : Fin (slots S v shape),
      mem (rows.table + j.val) = tableWord S v shape number j)
    (image : CopySources.Image S v rows shape old payload demand bits mem source)
    (prefixReady : CopySources.Before S v payload source (u := u) (s := s) admit.numbers)
    (hRoom : ∀ j : Fin k, Fits w (mem (rows.counters + j.val) + u)) :
    let selected := S.portParameterLabelsAt i₀ old payload v bits demand
    ∃ y, ExecWithin w (code probes columns extra)
        (initial S v i₀ portOrder arcOrder admit rows u s shape.bits payload mem) y
        (ticks probes columns extra u s shape.bits) ∧
      y.regs (verdict probes columns extra) = selected.isSome.toNat ∧
      (∀ j : Fin k, y.mem (rows.counters + j.val) = mem (rows.counters + j.val) +
        selected.elim 0 (fun labels => exponent (number ∘ labels) j)) ∧
      ∀ a, (a < admit.numbers ∨ admit.numbers + u ≤ a) →
        (a < rows.scatter.rows ∨ rows.output + u ≤ a) →
        (a < rows.counters ∨ rows.counters + k ≤ a) → y.mem a = mem a := by
  intro selected
  let x := initial S v i₀ portOrder arcOrder admit rows u s shape.bits payload mem
  let fields (e : G.PortArcs v) := (SelectorField.equivBits u s (payload e.val)).symm (bits e)
  let ah := Fin.castAdd_injective (admitRegs probes columns) (scanRegs extra + 7)
  have sh : (scanBank (probes := probes) (columns := columns) (extra := extra)).Injective :=
    (Fin.natAdd_injective _ _).comp (Fin.castAdd_injective _ _)
  have th : (tallyBank (probes := probes) (columns := columns) (extra := extra)).Injective :=
    (Fin.natAdd_injective _ _).comp
      ((Fin.natAdd_injective _ _).comp (Fin.castAdd_injective _ _))
  have av : x.comap admitBank =
      NativeRefreshAdmission.initial G v i₀ portOrder arcOrder admit S.count u s payload mem := by
    apply Data.ext
    · funext i
      simp only [x, initial, Data.comap_regs, Fin.addCases_left]
    · rfl
  obtain ⟨a, hA, hInitialFrame, hNumber, hSmall, hAccept⟩ := NativeRefreshAdmission.exec
    G v i₀ portOrder arcOrder admit portOrder.surjective arcOrder.surjective S.width payload
    fields mem valid (by
      intro e
      apply hSum.of_le
      rw [show u * shape.bits = ∑ _ : Fin u, shape.bits by simp]
      apply Finset.sum_le_sum
      intro i _
      dsimp only
      split
      · exact shape.arc_fits _ _
      · exact Nat.zero_le _) hWidths hHeaders
  let z := a.extend admitBank x
  have first := ExecWithin.rename ah (av.symm ▸ hA)
  have hAdmitBit : z.regs (verdict probes columns extra) =
      a.regs (NativeRefreshAdmission.verdict probes columns) :=
    Data.extend_regs_of_eq ah a x _ _ rfl
  have hZero : z.regs (zero probes columns extra) = 0 := by
    rw [Data.extend_regs_of_forall_ne a x _ (fun i => admit_ne i _ (by
      change admitRegs probes columns ≤ admitRegs probes columns + (scanRegs extra + (6 + 0))
      omega))]
    simp only [x, initial, zero, Fin.addCases_right]
  let test := Cond.lt (zero probes columns extra) (verdict probes columns extra)
  have hTest : test.Holds z ↔ 0 < a.regs (NativeRefreshAdmission.verdict probes columns) := by
    change z.regs (zero probes columns extra) < z.regs (verdict probes columns extra) ↔ _
    rw [hZero, hAdmitBit]
  have hStart : admit.numbers + u ≤ rows.output :=
    hNumbers.trans ((Nat.le_add_right ..).trans hRows)
  cases hr : G.readPortSelectors i₀ S.width payload v fields with
  | none =>
    have no : ¬test.Holds z := by
      rw [hTest]
      have notOne : ¬ a.regs (NativeRefreshAdmission.verdict probes columns) = 1 := by
        simp [hAccept, hr]
      omega
    have sel : selected = none := by
      change (G.readPortSelectors i₀ S.width payload v fields).map _ = none
      rw [hr, Option.map_none]
    have last := ExecWithin.branch_neg (pos := readAndTally probes columns extra) no
      (ExecWithin.copy_self (d := zero probes columns extra) (w := w))
    have count (j : Fin k) : z.mem (rows.counters + j.val) = mem (rows.counters + j.val) :=
      hInitialFrame _ (Or.inr (by omega))
    refine ⟨z, (first.seq last).mono (by unfold ticks; omega), ?_, ?_, ?_⟩
    · rw [sel, hAdmitBit]
      have := mt hTest.mpr no
      simpa only [Option.isSome_none, Bool.toNat_false] using Nat.eq_zero_of_not_pos this
    · intro j
      simpa only [sel, Option.elim_none, Nat.add_zero] using count j
    · intro a ha _ _
      exact hInitialFrame a ha
  | some seq =>
    have trueBit : a.regs (NativeRefreshAdmission.verdict probes columns) = 1 :=
      hAccept.mpr (by simp only [hr, Option.isSome_some])
    have yes : test.Holds z := by
      rw [hTest, trueBit]
      decide
    have sel : selected = some (fun i =>
        (copyEntry S v old payload seq demand bits i).parameter) :=
      portParameterLabelsAt_eq S v old payload seq demand bits i₀ hr
    have sv : z.comap scanBank = rowsInitial rows u shape.bits z.mem := by
      apply Data.ext
      · funext i
        rw [Data.comap_regs, Data.extend_regs_of_forall_ne a x _ (fun j => admit_ne j _ (by
          change admitRegs probes columns ≤ admitRegs probes columns + i.val
          omega))]
        simp only [x, initial, scanBank, rowsInitial, Fin.addCases_right, Fin.addCases_left]
        rfl
      · rfl
    have nn (j : Fin u) : z.mem (rows.scatter.numbers + j.val) = (seq.val j).val := by
      change a.mem (rows.scatter.numbers + j.val) = (seq.val j).val
      rw [sameNumbers, hNumber]
      have dec := hr
      unfold readPortSelectors at dec
      dsimp only at dec
      split at dec
      next =>
        cases de : decodeSelectors S.count (fields ⟨(v, i₀), Or.inl rfl⟩).header with
        | none => simp only [de, Option.bind_none, reduceCtorEq] at dec
        | some list =>
          simp only [de, Option.bind_some] at dec
          split at dec
          next fit =>
            have same : list = seq.val := congrArg Subtype.val (Option.some.inj dec)
            have decoded := de
            unfold decodeSelectors at decoded
            split at decoded
            next inRange =>
              have point := congrFun ((Option.some.inj decoded).trans same) j
              exact congrArg Fin.val point
            next => contradiction
          next => cases dec
      next => cases dec
    have tableZ (j : Fin (slots S v shape)) :
        z.mem (rows.table + j.val) = tableWord S v shape number j :=
      (hInitialFrame _ (Or.inl (by have := j.isLt; omega))).trans (hTableRead j)
    obtain ⟨b, hScan, hAddresses, scanFrame⟩ := copyRows_exec S v rows shape old payload
      seq demand bits z.mem source number
      (CopySources.Image.transport S v rows shape old payload demand bits mem source image
        prefixReady (fun a ha => hInitialFrame a (Or.inl ha)))
      hCap valid.two_fits hEnd (by rwa [sameNumbers])
      (hTable.trans (Nat.le_add_right ..) |>.trans hNumbers) hRows hOutput hCounters nn tableZ
    let t := b.extend scanBank z
    have scan := ExecWithin.rename sh (sv.symm ▸ hScan)
    have tv : t.comap tallyBank = RecordTally.initial rows.output u t.mem := by
      apply Data.ext
      · funext i
        rw [Data.comap_regs, Data.extend_regs_of_forall_ne b z _ (fun j => scan_ne j _ (Or.inr (by
          change admitRegs probes columns + scanRegs extra ≤
            admitRegs probes columns + (scanRegs extra + i.val)
          omega))), Data.extend_regs_of_forall_ne a x _ (fun j => admit_ne j _ (by
          change admitRegs probes columns ≤ admitRegs probes columns + (scanRegs extra + i.val)
          omega))]
        simp only [x, initial, tallyBank, Fin.addCases_right, Fin.addCases_left]
        rfl
      · rfl
    let labels (i : Fin u) := number (copyEntry S v old payload seq demand bits i).parameter
    have prior (j : Fin k) : t.mem (rows.counters + j.val) = mem (rows.counters + j.val) :=
      (scanFrame _ (Or.inr (by omega))).trans (hInitialFrame _ (Or.inr (by omega)))
    obtain ⟨c, hAdd, exactCounts, tallyFrame⟩ := NativeClaim.add_numbered_exec rows.output
      rows.counters labels t.mem separate hCounters hAddresses (fun i => by
        rw [prior]
        exact (hRoom _).of_le (Nat.add_le_add_left (exponent_le _ _) _))
    let y := c.extend tallyBank t
    have tally := ExecWithin.rename th ⟨_, le_rfl, tv.symm ▸ hAdd⟩
    have last := ExecWithin.branch_pos (neg := .op (.copy (zero probes columns extra)
      (zero probes columns extra))) yes (scan.seq tally)
    refine ⟨y, (first.seq last).mono (by unfold ticks; omega), ?_, ?_, ?_⟩
    · have top : (verdict probes columns extra).val < admitRegs probes columns :=
        (NativeRefreshAdmission.verdict probes columns).isLt
      rw [Data.extend_regs_of_forall_ne c t _ (fun i => tally_ne i _ (by omega)),
        Data.extend_regs_of_forall_ne b z _ (fun i => scan_ne i _ (Or.inl top)), hAdmitBit, sel]
      exact trueBit
    · intro j
      simp only [sel, Option.elim_some]
      change c.mem _ = _
      exact (exactCounts j).trans (congrArg (· + exponent labels j) (prior j))
    · intro q hN hS hC
      exact (tallyFrame q hC).trans ((scanFrame q hS).trans (hInitialFrame q hN))

end Cslib.RotationMap.NativeRefreshJob
