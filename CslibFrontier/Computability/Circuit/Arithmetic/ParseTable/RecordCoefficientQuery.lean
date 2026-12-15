/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.RecordAddressStream
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.RecordLeafBatch
public import CslibFrontier.Computability.WordRAM.ArrayCompare
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.RecordRectangle

/-!
# Native coefficient query on validated processor records

The leaf pass checks the signed wiring before touching the shared parameter counters. A successful
leaf pass triggers the reset, the global tally, and a read-only comparison with the query vector.
The resulting shared counters remain available for evaluating the compressor monomial.
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.RecordWords.CoefficientQuery

open Cslib.WordRAM

/-- Physical bases of the read-only inputs and the three workspaces. -/
structure Layout where
  /-- Rectangular six-word record array. -/
  records : ℕ
  /-- Contiguous `n`-cell word for each processor. -/
  wires : ℕ
  /-- Dense exponent query in mixed-radix parameter order. -/
  query : ℕ
  /-- Private leaf counters, reused for each processor. -/
  leaves : ℕ
  /-- Address stream written by the global parameter tally. -/
  addresses : ℕ
  /-- Shared parameter counters in mixed-radix order. -/
  parameters : ℕ

/-- Every input is below the three disjoint write intervals, and the final endpoint fits. -/
structure Layout.Valid (L : Layout) (w s n rows p : ℕ) : Prop where
  /-- The raw records precede the leaf scratch. -/
  records_le : L.records + p * (6 * rows) ≤ L.leaves
  /-- The signed wiring precedes the leaf scratch. -/
  wires_le : L.wires + p * n ≤ L.leaves
  /-- The complete dense query precedes the leaf scratch. -/
  query_le : L.query + counterSpan (n * 2) s n ≤ L.leaves
  /-- The leaf scratch ends before the address stream. -/
  leaves_le : L.leaves + n * 2 ≤ L.addresses
  /-- The complete address stream ends before the parameter bank. -/
  addresses_le : L.addresses + p * rows ≤ L.parameters
  /-- The entire parameter interval fits the word width. -/
  end_fits : Fits w (L.parameters + counterSpan (n * 2) s n)
  /-- The loop counter can store the number of processors. -/
  processors_fits : Fits w p

private abbrev low (r s : ℕ) (i : Fin r) : Fin (r + s) := Fin.castAdd s i
private abbrev high (r s : ℕ) (i : Fin s) : Fin (r + s) := Fin.natAdd r i

private def join {r s : ℕ} (a : Data r) (b : Data s) : Data (r + s) :=
  ⟨fun i => Fin.addCases a.regs b.regs i, a.mem⟩

private def withMem {r : ℕ} (a : Data r) (mem : ℕ → ℕ) : Data r := ⟨a.regs, mem⟩

private theorem join_low {r s : ℕ} (a : Data r) (b : Data s) :
    (join a b).comap (low r s) = a := by
  apply Data.ext
  · funext i
    simp only [Data.comap_regs, join, Fin.addCases_left]
  · rfl

private theorem join_high {r s : ℕ} (a : Data r) (b : Data s) :
    (join a b).comap (high r s) = withMem b a.mem := by
  apply Data.ext
  · funext i
    simp only [Data.comap_regs, join, withMem, Fin.addCases_right]
  · rfl

private theorem join_extend_low {r s : ℕ} (a a' : Data r) (b : Data s) :
    a'.extend (low r s) (join a b) = join a' b := by
  apply Data.ext
  · funext i
    refine Fin.addCases (m := r) (n := s) (motive := fun j =>
      (a'.extend (low r s) (join a b)).regs j = (join a' b).regs j) ?_ ?_ i
    · intro j
      change Function.extend (low r s) a'.regs (join a b).regs (low r s j) = _
      rw [(Fin.castAdd_injective r s).extend_apply]
      simp only [join, Fin.addCases_left]
    · intro j
      rw [show (a'.extend (low r s) (join a b)).regs (high r s j) =
        (join a b).regs (high r s j) from Function.extend_apply' _ _ _ (by
          rintro ⟨k, he⟩
          have hv := congrArg Fin.val he
          change k.val = r + j.val at hv
          omega)]
      simp only [join, Fin.addCases_right]
  · rfl

private theorem join_fits {r s w : ℕ} (a : Data r) (b : Data s)
    (ha : ∀ i, Fits w (a.regs i)) (hb : ∀ i, Fits w (b.regs i)) (i : Fin (r + s)) :
    Fits w ((join a b).regs i) := by
  refine Fin.addCases (m := r) (n := s) (motive := fun j => Fits w ((join a b).regs j)) ?_ ?_ i
  · intro j
    simpa only [join, Fin.addCases_left] using ha j
  · intro j
    simpa only [join, Fin.addCases_right] using hb j

private def tallyCompare : Code .exact 31 :=
  .seq (addressTallyCode.rename (low 23 8)) (ArrayCompare.code.rename (high 23 8))

private def tailCode : Code .exact 35 :=
  .seq (LeafProcessor.clearCode.rename (low 4 31)) (tallyCompare.rename (high 4 31))

private abbrev tailReg (i : Fin 8) : Fin 35 := high 4 31 (high 23 8 i)
private abbrev resultReg (i : Fin 8) : Fin 72 := high 37 35 (tailReg i)

/-- The final one-bit query verdict, including the initial wiring check. -/
abbrev verdict : Fin 72 := 67

private def wireTest : Cond 72 := .eq (low 37 35 LeafBatch.verdict) (resultReg 4)
private def reject : Code .exact 72 := .op (.copy verdict (resultReg 5))

/-- One fixed native coefficient query. A failed wiring verdict skips the shared counter banks. -/
def code : Code .exact 72 :=
  .seq (LeafBatch.code.rename (low 37 35)) (.branch wireTest (tailCode.rename (high 37 35)) reject)

/-- The flat program has a static size independent of the arrays and word widths. -/
theorem code_size : code.size = 136 := by
  have hcmp : tallyCompare.size = 55 := by
    change (addressTallyCode.rename (low 23 8)).size +
      (ArrayCompare.code.rename (high 23 8)).size = 55
    rw [Code.size_rename, Code.size_rename, addressTallyCode_size, ArrayCompare.code_size]
  have htail : tailCode.size = 60 := by
    change (LeafProcessor.clearCode.rename (low 4 31)).size +
      (tallyCompare.rename (high 4 31)).size = 60
    rw [Code.size_rename, Code.size_rename, LeafProcessor.clearCode_size, hcmp]
  have hr : reject.size = 1 := rfl
  change (LeafBatch.code.rename (low 37 35)).size +
    (reject.size + (tailCode.rename (high 37 35)).size + 2) = 136
  rw [Code.size_rename, Code.size_rename, LeafBatch.code_size, htail, hr]

private def tallyInput (L : Layout) (s n count : ℕ) (mem : ℕ → ℕ) : Data 31 :=
  join (addressTallyInput (n * 2) s n L.records L.addresses L.parameters count mem)
    (ArrayCompare.initial L.parameters L.query (counterSpan (n * 2) s n) mem)

private def tailInput (L : Layout) (s n count : ℕ) (mem : ℕ → ℕ) : Data 35 :=
  join (LeafProcessor.clearInput L.parameters (counterSpan (n * 2) s n) mem)
    (tallyInput L s n count mem)

/-- Initialize the independent register banks for the chosen layout and dimensions. -/
def initial (L : Layout) (s n rows p : ℕ) (mem : ℕ → ℕ) : Data 72 :=
  join (LeafBatch.initial L.records L.wires L.leaves rows n p mem) (tailInput L s n (p * rows) mem)

/-- The common clock covers the wiring pass, reset, tally and dense comparison. -/
@[expose] def ticks (s n rows p : ℕ) : ℕ :=
  LeafBatch.ticks rows n p + 38 * (p * rows) + 14 * counterSpan (n * 2) s n + 9

private theorem tallyInput_withMem (L : Layout) (s n count : ℕ) (mem mem' : ℕ → ℕ) :
    withMem (tallyInput L s n count mem) mem' = tallyInput L s n count mem' := by
  have h := addressTallyInput_regs_eq (n * 2) s n L.records L.addresses L.parameters count mem mem'
  apply Data.ext
  · simp only [tallyInput, withMem, join, h]
    rfl
  · simp only [withMem, tallyInput, join, addressTallyInput_mem]

private theorem tailInput_withMem (L : Layout) (s n count : ℕ) (mem mem' : ℕ → ℕ) :
    withMem (tailInput L s n count mem) mem' = tailInput L s n count mem' := by
  have h := congrArg Data.regs (tallyInput_withMem L s n count mem mem')
  apply Data.ext
  · simp only [tailInput, withMem, join, LeafProcessor.clearInput, ← h]
  · rfl

/-- The coefficient verifier starts on the caller's current memory. -/
@[simp] theorem initial_mem (L : Layout) (s n rows p : ℕ) (mem : ℕ → ℕ) :
    (initial L s n rows p mem).mem = mem := by
  unfold initial
  rfl

/-- Initial verifier registers can be installed before a preceding memory-only stage. -/
theorem initial_replace_mem (L : Layout) (s n rows p : ℕ) (mem mem' : ℕ → ℕ) :
    (⟨(initial L s n rows p mem).regs, mem'⟩ : Data 72) = initial L s n rows p mem' := by
  have h := congrArg Data.regs (tailInput_withMem L s n (p * rows) mem mem')
  apply Data.ext
  · simp only [initial, join, ← h, withMem]
    rfl
  · rw [initial_mem]

private theorem compare_tally_exec {s n w : ℕ} (L : Layout) (xs : List (Param (n * 2) s n))
    (ν : Param (n * 2) s n →₀ ℕ) (mem : ℕ → ℕ)
    (hrow : L.records + 6 * xs.length ≤ L.addresses)
    (haddr : L.addresses + xs.length ≤ L.parameters)
    (hq : L.query + counterSpan (n * 2) s n ≤ L.addresses)
    (hfit : Fits w (L.parameters + counterSpan (n * 2) s n))
    (hin : ∀ i (hi : i < xs.length) (f : Fin 6), mem (L.records + 6 * i + f.val) = encode xs[i] f)
    (hquery : ∀ a, mem (L.query + (counterIndex (n * 2) s n a).val) = ν a)
    (hzero : ∀ j < counterSpan (n * 2) s n, mem (L.parameters + j) = 0) :
    ∃ y, ExecWithin w tallyCompare (tallyInput L s n xs.length mem) y
        (38 * xs.length + 10 * counterSpan (n * 2) s n + 6) ∧
      (y.regs (high 23 8 ArrayCompare.verdict) = 1 ↔
        Multiset.toFinsupp (xs : Multiset _) = ν) ∧
      y.regs (high 23 8 ArrayCompare.verdict) ≤ 1 ∧
      (∀ a, y.mem (L.parameters + (counterIndex (n * 2) s n a).val) =
        Multiset.toFinsupp (xs : Multiset _) a) ∧
      ∀ j, (j < L.addresses ∨ L.addresses + xs.length ≤ j) →
        (j < L.parameters ∨ L.parameters + counterSpan (n * 2) s n ≤ j) →
        y.mem j = mem j := by
  let span := counterSpan (n * 2) s n
  let d := ArrayCompare.initial L.parameters L.query span mem
  let x := tallyInput L s n xs.length mem
  obtain ⟨a, ha, hhist, _, hframe⟩ :=
    addressTally_exec xs L.records L.addresses L.parameters mem hrow haddr hfit hin hzero
  have hview : x.comap (low 23 8) =
      addressTallyInput (n * 2) s n L.records L.addresses L.parameters xs.length mem :=
    join_low _ _
  rw [← hview] at ha
  have hfirst := ha.rename (Fin.castAdd_injective 23 8)
  have hnew : a.extend (low 23 8) x = join a d := join_extend_low _ _ _
  rw [hnew] at hfirst
  obtain ⟨b, hb, hm, hbit, hv⟩ := ArrayCompare.exec L.parameters L.query span a.mem hfit
    (hfit.of_le (by omega))
  have hright : (join a d).comap (high 23 8) =
      ArrayCompare.initial L.parameters L.query span a.mem := join_high _ _
  rw [← hright] at hb
  let y := b.extend (high 23 8) (join a d)
  have hout : y.regs (high 23 8 ArrayCompare.verdict) = b.regs ArrayCompare.verdict :=
    (Fin.natAdd_injective 8 23).extend_apply _ _ _
  have hymem : y.mem = a.mem := hm
  have hrun := hfirst.seq (hb.rename (Fin.natAdd_injective 8 23))
  refine ⟨y, hrun.mono (by omega), ?_, ?_, ?_, ?_⟩
  · rw [hout, hv]
    have hcell (k : ℕ) (hk : k < span) :
        a.mem (L.parameters + k) = a.mem (L.query + k) ↔
          Multiset.toFinsupp (xs : Multiset _) ((counterIndex (n * 2) s n).symm ⟨k, hk⟩) =
          ν ((counterIndex (n * 2) s n).symm ⟨k, hk⟩) := by
      let i := (counterIndex (n * 2) s n).symm ⟨k, hk⟩
      have hindex : (counterIndex (n * 2) s n i).val = k := by simp [i]
      have hhi := hhist i
      have hqi := hquery i
      have hbelow : L.query + k < L.addresses := by omega
      have hf := hframe _ (Or.inl hbelow) (Or.inl (by omega))
      rw [hindex] at hhi hqi
      rw [hhi, hf, hqi]
    constructor
    · intro h
      apply Finsupp.ext
      intro i
      have hi := (counterIndex (n * 2) s n i).isLt
      have hh := (hcell _ hi).mp (h _ hi)
      change Multiset.toFinsupp (xs : Multiset _)
          ((counterIndex (n * 2) s n).symm (counterIndex (n * 2) s n i)) =
        ν ((counterIndex (n * 2) s n).symm (counterIndex (n * 2) s n i)) at hh
      simpa only [Equiv.symm_apply_apply] using hh
    · intro h i hi
      exact (hcell i hi).mpr (DFunLike.congr_fun h _)
  · exact hout.trans_le hbit
  · simpa only [hymem] using hhist
  · simpa only [hymem] using hframe

private theorem tail_exec {s n w : ℕ} (L : Layout) (xs : List (Param (n * 2) s n))
    (ν : Param (n * 2) s n →₀ ℕ) (mem : ℕ → ℕ)
    (hrow : L.records + 6 * xs.length ≤ L.addresses)
    (haddr : L.addresses + xs.length ≤ L.parameters)
    (hq : L.query + counterSpan (n * 2) s n ≤ L.addresses)
    (hfit : Fits w (L.parameters + counterSpan (n * 2) s n))
    (hin : ∀ i (hi : i < xs.length) (f : Fin 6), mem (L.records + 6 * i + f.val) = encode xs[i] f)
    (hquery : ∀ a, mem (L.query + (counterIndex (n * 2) s n a).val) = ν a) :
    ∃ y, ExecWithin w tailCode (tailInput L s n xs.length mem) y
        (38 * xs.length + 14 * counterSpan (n * 2) s n + 8) ∧
      (y.regs (tailReg ArrayCompare.verdict) = 1 ↔
        Multiset.toFinsupp (xs : Multiset _) = ν) ∧
      y.regs (tailReg ArrayCompare.verdict) ≤ 1 ∧
      (∀ a, y.mem (L.parameters + (counterIndex (n * 2) s n a).val) =
        Multiset.toFinsupp (xs : Multiset _) a) ∧
      ∀ j, (j < L.addresses ∨ L.addresses + xs.length ≤ j) →
        (j < L.parameters ∨ L.parameters + counterSpan (n * 2) s n ≤ j) →
        y.mem j = mem j := by
  let span := counterSpan (n * 2) s n
  let d := tallyInput L s n xs.length mem
  let x := tailInput L s n xs.length mem
  obtain ⟨a, ha, hclear⟩ := LeafProcessor.clear_exec L.parameters span mem hfit
  have hview : x.comap (low 4 31) = LeafProcessor.clearInput L.parameters span mem := join_low _ _
  rw [← hview] at ha
  have hfirst := ha.rename (Fin.castAdd_injective 4 31)
  have hnew : a.extend (low 4 31) x = join a d := join_extend_low _ _ _
  rw [hnew] at hfirst
  have hframe (j : ℕ) (hj : j < L.parameters ∨ L.parameters + span ≤ j) :
      a.mem j = mem j := by
    rw [hclear]
    exact clear_of_not_owns (show ¬(L.parameters ≤ j ∧ j < L.parameters + span) by omega)
  have hinit (j : ℕ) (hj : j < span) : a.mem (L.parameters + j) = 0 := by
    rw [hclear]
    exact clear_of_owns ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hj _⟩
  have hrows (i : ℕ) (hi : i < xs.length) (f : Fin 6) :
      a.mem (L.records + 6 * i + f.val) = encode xs[i] f :=
    (hframe _ (Or.inl (by have := f.isLt; omega))).trans (hin i hi f)
  have hquery' (i : Param (n * 2) s n) :
      a.mem (L.query + (counterIndex (n * 2) s n i).val) = ν i :=
    (hframe _ (Or.inl (by have := (counterIndex (n * 2) s n i).isLt; omega))).trans (hquery i)
  obtain ⟨b, hb, hv, hbit, hhist, hframe'⟩ :=
    compare_tally_exec L xs ν a.mem hrow haddr hq hfit hrows hquery' hinit
  have hright : (join a d).comap (high 4 31) = tallyInput L s n xs.length a.mem :=
    (join_high _ _).trans (tallyInput_withMem ..)
  rw [← hright] at hb
  let y := b.extend (high 4 31) (join a d)
  have hout : y.regs (tailReg ArrayCompare.verdict) = b.regs (high 23 8 ArrayCompare.verdict) :=
    (Fin.natAdd_injective 31 4).extend_apply _ _ _
  refine ⟨y, (hfirst.within.seq (hb.rename (Fin.natAdd_injective 31 4))).mono (by omega),
    hout ▸ hv, hout ▸ hbit, hhist, ?_⟩
  exact fun j hj₁ hj₂ => (hframe' j hj₁ hj₂).trans (hframe j hj₂)

/-- Every canonical processor record stream has exactly the leaves of its supplied word. -/
@[expose] def WiringMatches {s n rows p : ℕ} (records : Fin p → Fin rows → Param (n * 2) s n)
    (words : Fin p → Fin n → Bool) : Prop :=
  ∀ i, inputHistogram (List.ofFn (records i)) = parseExponent (words i)

/-- All initial registers fit at the supplied width, including the fixed six-word stride. -/
theorem initial_fits {w s n rows p : ℕ} (L : Layout) (h : L.Valid w s n rows p)
    (mem : ℕ → ℕ)
    (hstride : Fits w (6 * rows)) (h₆ : Fits w 6) (i : Fin 72) :
    Fits w ((initial L s n rows p mem).regs i) := by
  have hflat : L.records + 6 * (p * rows) ≤ L.addresses := by
    have hr := h.records_le
    rw [show 6 * (p * rows) = p * (6 * rows) by ring]
    have hl := h.leaves_le
    omega
  have hleafEnd : Fits w (L.leaves + n * 2) := h.end_fits.of_le (by
    have hl := h.leaves_le
    have ha := h.addresses_le
    omega)
  have hbase : Fits w L.parameters := h.end_fits.of_le (Nat.le_add_right _ _)
  have hquery : Fits w L.query := hbase.of_le (by
    have hq := h.query_le
    have hl := h.leaves_le
    have ha := h.addresses_le
    omega)
  have hspan : Fits w (counterSpan (n * 2) s n) := h.end_fits.of_le (Nat.le_add_left _ _)
  have h₀ := fits_zero w
  have h₁ : Fits w 1 := h₆.of_le (by decide)
  have hLeaf := LeafBatch.initial_fits L.records L.wires L.leaves rows n p mem
    (by have := h.records_le; omega) (by have := h.wires_le; omega) hleafEnd
    h.processors_fits hstride h₆
  refine join_fits (r := 37) (s := 35) _ _ hLeaf ?_ i
  intro j
  refine join_fits (r := 4) (s := 31) _ _ ?_ (fun k =>
    join_fits (r := 23) (s := 8) _ _
    (addressTallyInput_fits _ _ _ _ _ _ _ mem hflat h.addresses_le h.end_fits) ?_ k) j
  · intro k
    fin_cases k <;> first | exact hbase | exact h.end_fits | exact h₀ | exact h₁
  · intro k
    fin_cases k <;> first | exact hbase | exact hquery | exact hspan | exact h₀ | exact h₁

/-- Run the whole coefficient query on the canonical raw rectangle. The computed parameter
counters remain available whenever the wiring passes, including when the exponent query fails.
A failed wiring verdict skips the reset and tally and leaves the parameter bank untouched. -/
theorem exec {w s n rows p : ℕ} (L : Layout) (h : L.Valid w s n rows p)
    (records : Fin p → Fin rows → Param (n * 2) s n) (words : Fin p → Fin n → Bool)
    (ν : Param (n * 2) s n →₀ ℕ) (mem : ℕ → ℕ)
    (hin : ∀ (i : Fin p) (j : Fin rows) (f : Fin 6),
      mem (L.records + i.val * (6 * rows) + 6 * j.val + f.val) = encode (records i j) f)
    (hbits : ∀ (i : Fin p) (j : Fin n), mem (L.wires + i.val * n + j.val) = (words i j).toNat)
    (hquery : ∀ a, mem (L.query + (counterIndex (n * 2) s n a).val) = ν a) :
    ∃ y, ExecWithin w code (initial L s n rows p mem) y (ticks s n rows p) ∧
      y.regs verdict ≤ 1 ∧
      (y.regs verdict = 1 ↔
        WiringMatches records words ∧
          ∑ i, Multiset.toFinsupp (List.ofFn (records i) : Multiset _) = ν) ∧
      (WiringMatches records words → ∀ a,
        y.mem (L.parameters + (counterIndex (n * 2) s n a).val) =
          (∑ i, Multiset.toFinsupp (List.ofFn (records i) : Multiset _)) a) ∧
      (¬WiringMatches records words →
        ∀ j, j < L.leaves ∨ L.leaves + n * 2 ≤ j → y.mem j = mem j) ∧
      ∀ j, (j < L.leaves ∨ L.leaves + n * 2 ≤ j) →
        (j < L.addresses ∨ L.addresses + p * rows ≤ j) →
        (j < L.parameters ∨ L.parameters + counterSpan (n * 2) s n ≤ j) →
        y.mem j = mem j := by
  let d := tailInput L s n (p * rows) mem
  let x := initial L s n rows p mem
  have hleafEnd : Fits w (L.leaves + n * 2) := h.end_fits.of_le (by
    have hl := h.leaves_le
    have ha := h.addresses_le
    omega)
  obtain ⟨a, ha, hv, _, hframe⟩ := LeafBatch.exec records words L.records L.wires L.leaves mem
    h.processors_fits h.records_le h.wires_le hleafEnd hin hbits
  have hview : x.comap (low 37 35) = LeafBatch.initial L.records L.wires L.leaves rows n p mem :=
    join_low _ _
  rw [← hview] at ha
  have hfirst := ha.rename (Fin.castAdd_injective 37 35)
  have hnext : a.extend (low 37 35) x = join a d := join_extend_low _ _ _
  rw [hnext] at hfirst
  have hwval : (join a d).regs (low 37 35 LeafBatch.verdict) = a.regs LeafBatch.verdict := by
    simp only [join, Fin.addCases_left]
  have hright : (join a d).comap (high 37 35) = tailInput L s n (p * rows) a.mem :=
    (join_high _ _).trans (tailInput_withMem ..)
  have hOne : (join a d).regs (resultReg 4) = 1 := by
    simp only [join, tailInput, tallyInput, d, Fin.addCases_right]
    rfl
  have hTest : wireTest.Holds (join a d) ↔ WiringMatches records words := by
    change (join a d).regs (low 37 35 LeafBatch.verdict) = (join a d).regs (resultReg 4) ↔ _
    rw [hwval, hOne]
    exact hv
  by_cases hgood : WiringMatches records words
  · let xs := flattenRecords records
    have hlen : xs.length = p * rows := flattenRecords_length records
    have hs : L.records + 6 * xs.length ≤ L.leaves := by
      rw [hlen, show 6 * (p * rows) = p * (6 * rows) by ring]
      exact h.records_le
    have hin' : ∀ i (hi : i < xs.length) (f : Fin 6),
        a.mem (L.records + 6 * i + f.val) = encode xs[i] f := fun i hi f =>
      (hframe _ (Or.inl (by have := f.isLt; omega))).trans
        (flattenRecords_memory records L.records mem hin i hi f)
    have hquery' (i : Param (n * 2) s n) :
        a.mem (L.query + (counterIndex (n * 2) s n i).val) = ν i := by
      have hi := (counterIndex (n * 2) s n i).isLt
      have hq := h.query_le
      exact (hframe _ (Or.inl (by omega))).trans (hquery i)
    obtain ⟨b, hb, hbv, hbit, hhist, hframe'⟩ := tail_exec L xs ν a.mem
      (hs.trans (by have := h.leaves_le; omega)) (hlen ▸ h.addresses_le)
      (h.query_le.trans (by have := h.leaves_le; omega)) h.end_fits hin' hquery'
    rw [hlen, ← hright] at hb
    let y := b.extend (high 37 35) (join a d)
    have hout : y.regs verdict = b.regs (tailReg ArrayCompare.verdict) := by
      change Function.extend (high 37 35) b.regs (join a d).regs
        (high 37 35 (tailReg ArrayCompare.verdict)) = _
      exact (Fin.natAdd_injective 35 37).extend_apply _ _ _
    have ht := (hb.rename (Fin.natAdd_injective 35 37)).branch_pos
      (neg := reject) (hTest.mpr hgood)
    have hsum := toFinsupp_flattenRecords records
    refine ⟨y, (hfirst.seq ht).mono (by unfold ticks; omega), hout ▸ hbit, ?_, ?_, ?_, ?_⟩
    · rw [hout, hbv, hsum]
      simp only [hgood, true_and]
    · intro _ i
      exact (hhist i).trans (DFunLike.congr_fun hsum i)
    · exact fun hb => False.elim (hb hgood)
    · exact fun j hj₁ hj₂ hj₃ => (hframe' j (hlen ▸ hj₂) hj₃).trans (hframe j hj₁)
  · let y := (join a d).set verdict 0
    have hzero : (join a d).regs (resultReg 5) = 0 := by
      simp only [join, tailInput, tallyInput, d, Fin.addCases_right]
      rfl
    have hreject : ExecWithin w reject (join a d) y 1 := by
      have he : ExecWithin w reject (join a d) ((join a d).set verdict
        ((join a d).regs (resultReg 5))) 1 := ExecWithin.copy
      simpa only [hzero] using he
    have hneg := hreject.branch_neg (pos := tailCode.rename (high 37 35))
      (fun hg => hgood (hTest.mp hg))
    have hy : y.regs verdict = 0 := by
      simp only [y, Data.set_regs, Function.update_self]
    refine ⟨y, (hfirst.seq hneg).mono (by unfold ticks; omega), by omega, ?_, ?_, ?_, ?_⟩
    · simp [hy, hgood]
    · exact fun hg => False.elim (hgood hg)
    · exact fun _ j hj => hframe j hj
    · exact fun j hj _ _ => hframe j hj

/-- Zero processors give the zero exponent and still clear every shared counter. -/
theorem exec_zero {w s n rows : ℕ} (L : Layout) (h : L.Valid w s n rows 0)
    (ν : Param (n * 2) s n →₀ ℕ) (mem : ℕ → ℕ)
    (hquery : ∀ a, mem (L.query + (counterIndex (n * 2) s n a).val) = ν a) :
    ∃ y, ExecWithin w code (initial L s n rows 0 mem) y (ticks s n rows 0) ∧
      (y.regs verdict = 1 ↔ ν = 0) ∧
      ∀ a, y.mem (L.parameters + (counterIndex (n * 2) s n a).val) = 0 := by
  let records (i : Fin 0) : Fin rows → Param (n * 2) s n := Fin.elim0 i
  let words (i : Fin 0) : Fin n → Bool := Fin.elim0 i
  obtain ⟨y, hy, _, hv, hc, _, _⟩ := exec L h records words ν mem
    (fun i => Fin.elim0 i) (fun i => Fin.elim0 i) hquery
  have hgood : WiringMatches records words := fun i => Fin.elim0 i
  exact ⟨y, hy, by simpa [hgood, eq_comm] using hv, by simpa using hc hgood⟩

/-- The shared counter bank can be passed directly to the prime-field factor routine. -/
theorem counterMonomial_eq_globalHistogram {s n rows p : ℕ} (q base : ℕ)
    (records : Fin p → Fin rows → Param (n * 2) s n) (scalar : Param (n * 2) s n → ℕ)
    (mem : ℕ → ℕ) (h : ∀ a, mem (base + (counterIndex (n * 2) s n a).val) =
      (∑ i, Multiset.toFinsupp (List.ofFn (records i) : Multiset _)) a) :
    compressorCounterMonomial q (counterScalars scalar) base mem =
      ∏ a : Param (n * 2) s n, (scalar a : ZMod q) ^
        (∑ i, Multiset.toFinsupp (List.ofFn (records i) : Multiset _)) a := by
  have hh (a : Param (n * 2) s n) :
      mem (base + (counterIndex (n * 2) s n a).val) =
        Multiset.toFinsupp (flattenRecords records : Multiset _) a := by
    rw [toFinsupp_flattenRecords]
    exact h a
  simpa only [toFinsupp_flattenRecords] using
    counterMonomial_eq_histogram q base scalar (flattenRecords records) mem hh

end Cslib.Circuits.Arithmetic.ParseTable.RecordWords.CoefficientQuery

end
