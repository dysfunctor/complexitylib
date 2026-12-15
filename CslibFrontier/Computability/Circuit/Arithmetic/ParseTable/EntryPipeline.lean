/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.RawEntryFrame
import CslibFrontier.Computability.WordRAM.Call

/-!
# The native torus entry pipeline

The public input, decoder scratch, decoded frame, and entry scratch use
four consecutive intervals. A caller may put its own description and
compressor workspace below the beginning of this reservation.
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable

open Cslib.WordRAM Turing.MultiTapeTM

/-- The decoder's scratch base after the public length and payload. -/
abbrev entryDecodeBase (start n : ℕ) : ℕ := start + n + 1

/-- The raw entry frame follows the entire decoder scratch interval. -/
abbrev entryRawBase (start n decodeSpan : ℕ) : ℕ :=
  entryDecodeBase start n + decodeSpan

/-- The exact evaluator's scratch starts after the reserved raw frame. -/
abbrev entryEvalBase (start n decodeSpan rawBudget : ℕ) : ℕ :=
  entryRawBase start n decodeSpan + rawBudget + 1

/-- Total number of words reserved, including the two frame headers. -/
abbrev entryReservation (n decodeSpan rawBudget evalSpan : ℕ) : ℕ :=
  n + 1 + decodeSpan + rawBudget + 1 + evalSpan

private def setup3 {r : ℕ} (a b c : Fin r) (u v z : ℕ) : Code .exact r :=
  .seq (.op (.const a u)) (.seq (.op (.const b v)) (.op (.const c z)))

private theorem exec_setup3 {r w : ℕ} (x : Data r) (a b c : Fin r) (u v z : ℕ)
    (hu : Fits w u) (hv : Fits w v) (hz : Fits w z) :
    ExecWithin w (setup3 a b c u v z) x (((x.set a u).set b v).set c z) 3 :=
  (ExecWithin.const hu).seq ((ExecWithin.const hv).seq (ExecWithin.const hz))

private def setup2 {r : ℕ} (a b : Fin r) (u v : ℕ) : Code .exact r :=
  .seq (.op (.const a u)) (.op (.const b v))

private theorem exec_setup2 {r w : ℕ} (x : Data r) (a b : Fin r) (u v : ℕ)
    (hu : Fits w u) (hv : Fits w v) :
    ExecWithin w (setup2 a b u v) x ((x.set a u).set b v) 2 :=
  (ExecWithin.const hu).seq (ExecWithin.const hv)

/-- The three register banks have a common memory contract. Installation and
decoding each establish the next bank's precondition and preserve the caller's
memory outside the reservation, including any configuration table. -/
theorem exists_publicTorusEntry_stages :
    ∃ (rd re : ℕ) (decode : Code .exact (rd + 2 + 9)) (evaluate : Code .exact (re + 2 + 8))
      (out : Fin (re + 2 + 8)) (td sd te se U : ℕ → ℕ),
      PolynomiallyBounded td ∧ PolynomiallyBounded sd ∧ PolynomiallyBounded te ∧
      PolynomiallyBounded se ∧ PolynomiallyBounded U ∧
      ∀ (a : PublicTorusEntry) (w start : ℕ) (mem : ℕ → ℕ),
        let n := (encPublicTorusEntry a).length
        let input := (encPublicTorusEntry a).map Bool.toNat
        let S := entryReservation n (sd n) (U n) (se (U n))
        let d := entryDecodeBase start n
        let raw := entryRawBase start n (sd n)
        let e := entryEvalBase start n (sd n) (U n)
        let frame := fun m : ℕ → ℕ => ∀ j, j < start ∨ start + S ≤ j → m j = mem j
        Fits w (start + S) →
        (∀ j ≤ n, mem (start + j) = (Data.init input : Data 8).mem j) →
        Fits w (d + sd n) ∧ Fits w (e + se (U n)) ∧ (encRawTorusEntry a.raw).length ≤ U n ∧
        ∃ installed decoded : (ℕ → ℕ) → Prop,
          (∀ m, installed m → frame m) ∧ (∀ m, decoded m → frame m) ∧
          (∀ x : Data 8, x.mem = mem → x.regs ScratchInput.source = start →
            x.regs ScratchInput.dest = d → x.regs ScratchInput.size = sd n →
            ∃ y, ExecWithin w ScratchInput.program x y (9 * sd n + 5) ∧ installed y.mem) ∧
          (∀ x : Data (rd + 2 + 9), installed x.mem →
            x.regs (OutputFrame.tapeBank rd ExactMemoryWindow.base) = d →
            x.regs (OutputFrame.exportBank rd OutputFrame.dst) = raw →
            ∃ y, ExecWithin w decode x y (td n) ∧ decoded y.mem) ∧
          (∀ x : Data (re + 2 + 8), decoded x.mem →
            x.regs (torusInstallerBank re ScratchInput.source) = raw →
            x.regs (torusInstallerBank re ScratchInput.dest) = e →
            x.regs (torusInstallerBank re ScratchInput.size) = se (U n) →
            ∃ y, ExecWithin w evaluate x y (9 * se (U n) + 6 + te (U n)) ∧
              y.regs out = a.raw.accepts.toNat ∧ frame y.mem) := by
  obtain ⟨rd, decode, td, sd, htd, hsd, hsdPos, hdecode⟩ := exists_publicTorusEntry_sourceFrame
  obtain ⟨re, evaluate, out, te, se, hte, hse, _, heval⟩ :=
    exists_rawTorusEntry_call_from_frame
  obtain ⟨U, hU, hrawLen⟩ := computableInPolyTime_publicTorusEntry.polyBounded_length
  refine ⟨rd, re, decode, evaluate, out, td, sd, te, se, U, htd, hsd, hte, hse, hU, ?_⟩
  intro a w start mem n input S d raw e frame hfit hin
  let output := (encRawTorusEntry a.raw).map Bool.toNat
  have hEnd : start + S = e + se (U n) := by
    simp only [S, e, entryRawBase, entryDecodeBase, Nat.add_assoc]
  have hdRaw : d + sd n = raw := rfl
  have hRawEval : raw + U n + 1 = e := rfl
  have hStart : start + n < d := Nat.lt_succ_self _
  have hB : output.length ≤ U n := by simpa only [output, List.length_map] using hrawLen a
  have hInput : input.length = n := List.length_map _
  have hD : Fits w (d + sd n) := hfit.of_le (by omega)
  have hR : Fits w (raw + output.length) := hfit.of_le (by omega)
  have hE : Fits w (e + se (U n)) := hEnd ▸ hfit
  let ready (p : ℕ) (bits : List ℕ) (limit : ℕ) (m : ℕ → ℕ) :=
    (∀ j < limit, m (p + j) = (Data.init bits : Data 8).mem j) ∧ frame m
  refine ⟨hD, hE, hrawLen a, ready d input (sd n), ready raw output (output.length + 1),
    fun _ h => h.2, fun _ h => h.2, ?_, ?_, ?_⟩
  · intro x hm hs hd hn
    have hbits : ∀ v ∈ input, Fits w v := by
      intro v hv
      obtain ⟨bit, _, rfl⟩ := List.mem_map.mp hv
      exact hD.of_le ((Bool.toNat_le bit).trans (by omega))
    obtain ⟨y, hy, hym, _⟩ := ScratchInput.exec x input
      (by rw [hs]; exact hD.of_le (by omega)) (by rw [hd, hn]; exact hD)
      hbits (by rw [hn, hInput]; exact hsdPos n) (by rw [hs, hd]; exact Or.inl (by omega))
      (by rw [hm, hs, hInput]; exact hin)
    rw [hn] at hy
    rw [hm, hd, hn] at hym
    refine ⟨y, hy, ?_, ?_⟩
    · intro j hj
      rw [hym, ScratchInput.installPrefix_read hj]
    · intro j hj
      rw [hym]
      exact ScratchInput.installPrefix_outside (by omega)
  · intro x hx hd hr
    obtain ⟨y, hy, hym, hframe⟩ := hdecode a w x
      (by rw [hd]; exact hD)
      (by rw [hr, ← List.length_map (f := Bool.toNat)]; exact hR)
      (by rw [hd, hr]; exact Or.inr hdRaw.le)
      (by rw [hd]; exact hx.1)
    rw [hr] at hym
    rw [hd, hr] at hframe
    refine ⟨y, hy, ?_, ?_⟩
    · intro j hj
      exact hym j (by simpa only [output, List.length_map, Nat.lt_succ_iff] using hj)
    · intro j hj
      have hd' : j < d ∨ d + sd n ≤ j := by omega
      have hr' : j < raw ∨ raw + output.length < j := by omega
      exact (hframe j hd' (by simpa only [output, List.length_map] using hr')).trans (hx.2 j hj)
  · intro x hx hr he hs
    obtain ⟨y, hy, hout, hframe⟩ := heval a.raw (U n) w x (hrawLen a) hs
      (by rw [hr]; exact hR) (by rw [he]; exact hE)
      (by rw [hr, he]; exact Or.inl (show raw + output.length < e by omega))
      (fun j hj => by rw [hr]; exact hx.1 j (Nat.lt_succ_of_le hj))
    rw [he] at hframe
    exact ⟨y, hy, hout, fun j hj => (hframe j (by omega)).trans (hx.2 j hj)⟩

/-- From a fully framed public input at the first address of its reservation, one actual
exact-basis block runs the raw entry calculation. Its cap and its contiguous reservation
are polynomial in the input dimensions. It preserves every caller word outside that region. -/
theorem exists_publicTorusEntry_pipeline :
    ∃ (r : ℕ) (code : ℕ → ℕ → Code .exact r) (out : Fin r) (T S U : ℕ → ℕ),
      PolynomiallyBounded T ∧ PolynomiallyBounded S ∧ PolynomiallyBounded U ∧
      (∀ n, n + 1 ≤ S n) ∧ (∀ start n, (code start n).size = (code 0 0).size) ∧
      ∀ (a : PublicTorusEntry) w start (x : Data r),
        let n := (encPublicTorusEntry a).length
        let input := (encPublicTorusEntry a).map Bool.toNat
        Fits w (start + S n) →
        (∀ j ≤ n, x.mem (start + j) = (Data.init input : Data r).mem j) →
        ∃ y, ExecWithin w (code start n) x y (T n) ∧ y.regs out = a.raw.accepts.toNat ∧
          (encRawTorusEntry a.raw).length ≤ U n ∧
          ∀ j, j < start ∨ start + S n ≤ j → y.mem j = x.mem j := by
  obtain ⟨rd, re, decode, evaluate, out, td, sd, te, se, U, htd, hsd, hte, hse, hU, run⟩ :=
    exists_publicTorusEntry_stages
  let D := rd + 2 + 9
  let E := re + 2 + 8
  let r := 8 + (D + E)
  let bankI : Fin 8 → Fin r := Fin.castAdd (D + E)
  let bankD : Fin D → Fin r := fun j => Fin.natAdd 8 (Fin.castAdd E j)
  let bankE : Fin E → Fin r := fun j => Fin.natAdd 8 (Fin.natAdd D j)
  let dBase := OutputFrame.tapeBank rd ExactMemoryWindow.base
  let dDest := OutputFrame.exportBank rd OutputFrame.dst
  let eSource := torusInstallerBank re ScratchInput.source
  let eDest := torusInstallerBank re ScratchInput.dest
  let eSize := torusInstallerBank re ScratchInput.size
  let S (n : ℕ) := entryReservation n (sd n) (U n) (se (U n))
  let T (n : ℕ) := (3 + (9 * sd n + 5)) + ((2 + td n) + (3 + (9 * se (U n) + 6 + te (U n))))
  let code (start n : ℕ) :=
    let d := entryDecodeBase start n
    let raw := entryRawBase start n (sd n)
    let e := entryEvalBase start n (sd n) (U n)
    ((ScratchInput.fromAddresses start d (sd n)).rename bankI).seq
      ((((setup2 dBase dDest d raw).seq decode).rename bankD).seq
        (((setup3 eSource eDest eSize raw e (se (U n))).seq evaluate).rename bankE))
  refine ⟨r, code, bankE out, T, S, U, ?_, ?_, hU, ?_, ?_, ?_⟩
  · unfold T
    fun_prop
  · unfold S entryReservation
    fun_prop
  · intro n
    dsimp [S, entryReservation]
    omega
  · intro start n
    simp only [code, Code.seq, Program.Code.size, Code.size_rename, ScratchInput.fromAddresses,
      setup2, setup3, Code.op]
  · intro a w start x n input hfit hin
    let d := entryDecodeBase start n
    let raw := entryRawBase start n (sd n)
    let e := entryEvalBase start n (sd n) (U n)
    obtain ⟨hD, hE, hlen, installed, decoded, _, _, install, fill, calcEntry⟩ :=
      run a w start x.mem hfit hin
    change Fits w (d + sd n) at hD
    have hbankI : Function.Injective bankI := Fin.castAdd_injective 8 _
    have hbankD : Function.Injective bankD :=
      (Fin.natAdd_injective (D + E) 8).comp (Fin.castAdd_injective D E)
    have hbankE : Function.Injective bankE :=
      (Fin.natAdd_injective (D + E) 8).comp (Fin.natAdd_injective E D)
    let x₀ := x.comap bankI
    let x₁ := ((x₀.set ScratchInput.source start).set ScratchInput.dest d).set
      ScratchInput.size (sd n)
    have hsetup := exec_setup3 x₀ ScratchInput.source ScratchInput.dest ScratchInput.size
      start d (sd n) (hD.of_le (by unfold d entryDecodeBase; omega))
      (hD.of_le (Nat.le_add_right ..)) (hD.of_le (Nat.le_add_left ..))
    obtain ⟨i, hi, hm⟩ := install x₁ rfl rfl rfl rfl
    obtain ⟨y, hy, hym, _⟩ := ExecWithin.rename_post hbankI
      (show ∃ y, ExecWithin w (ScratchInput.fromAddresses start d (sd n)) x₀ y
        (3 + (9 * sd n + 5)) ∧ installed y.mem from ⟨i, hsetup.seq hi, hm⟩)
    have hdBase : Fits w d := hD.of_le (Nat.le_add_right _ _)
    have hdDest : Fits w raw := hD
    let z := (((y.comap bankD).set dBase d).set dDest raw)
    have hz := exec_setup2 (y.comap bankD) dBase dDest d raw hdBase hdDest
    have hzBase : z.regs dBase = d := by
      have hne : dBase ≠ dDest := by
        intro h
        have hh : rd = rd + 2 + 1 := congrArg Fin.val h
        omega
      simp only [z, Data.set_regs, Function.update_self, Function.update_of_ne hne]
    have hzDest : z.regs dDest = raw := by simp [z]
    obtain ⟨i, hi, hm⟩ := fill z hym hzBase hzDest
    obtain ⟨v, hv, hvm, _⟩ := ExecWithin.rename_post hbankD
      (show ∃ v, ExecWithin w ((setup2 dBase dDest d raw).seq decode) (y.comap bankD) v
        (2 + td n) ∧ decoded v.mem from ⟨i, hz.seq hi, hm⟩)
    have heBase : Fits w e := hE.of_le (Nat.le_add_right _ _)
    let z' := (((v.comap bankE).set eSource raw).set eDest e).set eSize (se (U n))
    have hz' := exec_setup3 (v.comap bankE) eSource eDest eSize raw e (se (U n))
      hdDest heBase (hE.of_le (Nat.le_add_left _ _))
    have hEbank : Function.Injective (torusInstallerBank re) := Fin.natAdd_injective 8 _
    have hNE1 : eSource ≠ eSize := hEbank.ne (by decide)
    have hNE2 : eSource ≠ eDest := hEbank.ne (by decide)
    have hNE3 : eDest ≠ eSize := hEbank.ne (by decide)
    have hZs : z'.regs eSource = raw := by simp [z', hNE1, hNE2]
    have hZd : z'.regs eDest = e := by simp [z', hNE3]
    have hZn : z'.regs eSize = se (U n) := by simp [z']
    obtain ⟨i, hi, hout, hm⟩ := calcEntry z' hvm hZs hZd hZn
    obtain ⟨q, hq, ⟨hout, frame⟩, _⟩ := ExecWithin.rename_post hbankE
      (show ∃ q, ExecWithin w ((setup3 eSource eDest eSize raw e (se (U n))).seq evaluate)
        (v.comap bankE) q (3 + (9 * se (U n) + 6 + te (U n))) ∧
        q.regs out = a.raw.accepts.toNat ∧
        ∀ j, j < start ∨ start + S n ≤ j → q.mem j = x.mem j from ⟨i, hz'.seq hi, hout, hm⟩)
    exact ⟨q, hy.seq (hv.seq hq), hout, hlen, frame⟩

end Cslib.Circuits.Arithmetic.ParseTable

end
