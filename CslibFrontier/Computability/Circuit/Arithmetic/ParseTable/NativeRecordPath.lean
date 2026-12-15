/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeRecordInput
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.RecordGuess

/-!
# Completed native traces of the coefficient verifier

For each linker assignment the fixed native program draws the entire record array, then
runs the deterministic verifier from the same starting registers for every draw. Completed
approvals and rejections have the exact cardinalities of their raw binary fibers. Summing
the accepting counts over linker assignments recovers the wiring polynomial coefficient.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Sections 16 and 19][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.RecordWords.NativeVerifier
open Cslib.WordRAM Cslib.WordRAM.RegisterTrace.BinaryChoice Cslib.WordRAM.GuessFrame

/-- Initial registers are independent of the data later written into the certificate bank. -/
theorem initial_replace_mem (L : Layout) (s n k p : ℕ) (mem mem' : ℕ → ℕ) :
    (⟨(initial L s n k p mem).regs, mem'⟩ : Data 97) = initial L s n k p mem' := by
  have h := congrArg Data.regs (CoefficientQuery.initial_replace_mem L s n k p mem mem')
  apply Data.ext
  · change Fin.append _ (CoefficientQuery.initial L s n k p mem).regs =
      Fin.append _ (CoefficientQuery.initial L s n k p mem').regs
    change (CoefficientQuery.initial L s n k p mem).regs =
      (CoefficientQuery.initial L s n k p mem').regs at h
    rw [h]
    rfl
  · rfl

/-- The public program draws the raw words and then runs the same verifier for every wiring. -/
def program := (PackedWords.checked code).program (PackedWords.checkedOut (13 : Fin 97))

/-- The clock includes word generation, both deterministic checks and the final halt. -/
@[expose] def pathTicks (w s n k p : ℕ) := PackedWords.ticks w (p * k * 6) + ticks s n k p + 1

/-- The process starts from the read-only wiring and query, with a blank certificate bank. -/
def start {w s n k p : ℕ} (words : Fin p → Fin n → Bool) (ν : Param (n * 2) s n →₀ ℕ) :
    Data (97 + 8) :=
  let z : RawCertificate p k w := fun _ _ _ _ => false
  let x := initial (packedLayout s n k p) s n k p (inputMemory (rawWords z) words ν)
  PackedWords.checkedInput w 0 (p * k * 6) x

/-- Count the completed public traces for a single fixed linker assignment. -/
@[expose] noncomputable def traceCount {w s n k p : ℕ} (words : Fin p → Fin n → Bool)
    (ν : Param (n * 2) s n →₀ ℕ) (clock : ℕ) (wanted : Bool) :=
  ∑ slots : Fin clock → Slot w,
    (replay w program clock slots (.running ⟨0, start (w := w) (k := k) words ν⟩)).elim 0
      (fun c => (decide (c.accepts = wanted)).toNat)

open Classical in
/-- Installing guessed records preserves the supplied wires and query. The same verifier
therefore checks a literal wiring and a wiring just produced by the linker. -/
theorem exec_installed {w s n k p : ℕ} (z : RawCertificate p k w)
    (words : Fin p → Fin n → Bool) (ν : Param (n * 2) s n →₀ ℕ) (mem : ℕ → ℕ)
    (hp : Fits w p) (hc : Fits w (space s n k p)) (hn : Fits w n) (hs : Fits w s)
    (hwire : ∀ i j, mem ((packedLayout s n k p).wires + i.val * n + j.val) = (words i j).toNat)
    (hquery : ∀ a, mem ((packedLayout s n k p).query + (counterIndex (n * 2) s n a).val) = ν a) :
    let L := packedLayout s n k p
    let after := installCertificate mem 0 z
    ∃ y, ExecWithin w code ⟨(initial L s n k p mem).regs, after⟩ y (ticks s n k p) ∧
      y.regs 13 = (decide (Matches (rawWords z) words ν)).toNat ∧
      ∀ a, a < L.leaves ∨ space s n k p ≤ a → y.mem a = after a := by
  intro L after
  have keep (i j : ℕ) : after (L.wires + i + j) = mem (L.wires + i + j) :=
    installCertificate_outside mem 0 z (.inr ((Nat.zero_add _).le.trans
      ((Nat.le_add_right _ i).trans (Nat.le_add_right _ j))))
  obtain ⟨y, run, bound, verdict, frame⟩ := exec L (packedLayout_valid hc hp)
    (rawWords z) words ν after hn hs hc (installCertificate_read mem 0 z)
    (fun i j => (keep _ _).trans (hwire i j))
    (fun a => (keep (p * n) _).trans (hquery a))
  refine ⟨y, ?_, ?_, frame⟩
  · rw [initial_replace_mem]
    exact run
  · by_cases ok : Matches (rawWords z) words ν
    · simpa [ok] using verdict.mpr ok
    · have hno := mt verdict.mp ok
      simp [ok]
      omega

/-- Each raw certificate contributes exactly one completed trace, with the requested verdict,
including malformed certificates that halt with zero. The register state is fixed before any
guess, and all query multiplicities fit in machine words. -/
theorem traceCount_eq {w s n k p : ℕ} (words : Fin p → Fin n → Bool)
    (ν : Param (n * 2) s n →₀ ℕ)
    (hp : Fits w p) (hc : Fits w (space s n k p)) (hstride : Fits w (6 * (k + 1)))
    (hs : Fits w s) (hn : Fits w n) (hq : ∀ a, Fits w (ν a)) (clock : ℕ)
    (ht : pathTicks w s n k p ≤ clock) (wanted : Bool) :
    traceCount (w := w) (k := k) words ν clock wanted =
      Nat.card {z : RawCertificate p k w // (Matches (rawWords z) words ν ↔ wanted = true)} := by
  classical
  let L := packedLayout s n k p
  let blank : RawCertificate p k w := fun _ _ _ _ => false
  let mem := inputMemory (rawWords blank) words ν
  let x := initial L s n k p mem
  let accept (z : RawCertificate p k w) := decide (Matches (rawWords z) words ν)
  have h₁ : Fits w 1 := hstride.of_le (by omega)
  have hx : x.Bounded w := initial_bounded blank words ν hp hc hstride hq
  have hh := completed_certificate_count (p := p) (k := k) code (13 : Fin 97) w 0
    (ticks s n k p) clock x accept (records_fit hc) h₁ hx ht
  have complete (z : RawCertificate p k w) : ∃ y,
      ExecWithin w code (⟨x.regs, installCertificate x.mem 0 z⟩ : Data 97) y (ticks s n k p) ∧
        y.regs 13 = (accept z).toNat := by
    obtain ⟨y, run, verdict, _⟩ := exec_installed z words ν mem hp hc hn hs
      (inputMemory_wire _ _ _) (inputMemory_query _ _ _)
    exact ⟨y, run, verdict⟩
  have hcount := hh complete wanted
  refine hcount.trans (Nat.card_congr (Equiv.subtypeEquivRight (fun z => ?_)))
  cases wanted <;> simp [accept]

/-- The true number of completed public traces of the fixed native evaluator, summed over
linker assignments, equals the integer coefficient of the wiring polynomial. -/
theorem coeff_eq_sum_completed {A : Type*} [Fintype A] {w s n p : ℕ}
    (word : A → Fin p → Fin n → Bool) (ν : Param (n * 2) s n →₀ ℕ)
    (hm : n * 2 ≤ 2 ^ w) (_hw : 1 < 2 ^ w) (hn : Fits w n) (hs : Fits w s)
    (hp : Fits w p) (hc : Fits w (space s n (2 * n - 1) p))
    (hstride : Fits w (6 * ((2 * n - 1) + 1)))
    (hq : ∀ a, Fits w (ν a)) (clock : ℕ) (ht : pathTicks w s n (2 * n - 1) p ≤ clock) :
    (wiringPolynomial s word).coeff ν =
      (∑ a, (traceCount (w := w) (k := 2 * n - 1) (word a) ν clock true : ℤ)) := by
  rw [coeff_eq_card_matches w hm hs]
  simp_rw [traceCount_eq _ _ hp hc hstride hs hn hq clock ht true]
  rw [← Nat.cast_sum]
  apply congrArg Nat.cast
  let P := fun a (z : RawCertificate p (2 * n - 1) w) => Matches (rawWords z) (word a) ν
  rw [Nat.card_congr (Equiv.subtypeProdEquivSigmaSubtype P), Nat.card_sigma]
  simp only [P, iff_true]

end Cslib.Circuits.Arithmetic.ParseTable.RecordWords.NativeVerifier
