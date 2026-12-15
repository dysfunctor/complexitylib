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
  have hcap : Fits w (0 + p * k * 6) := hc.of_le (by
    rw [space_eq]
    have hmul := Nat.mul_le_mul_right p (show 6 * k ≤ 7 * k + n by omega)
    rw [show p * k * 6 = 6 * k * p by ring]
    omega)
  have h₁ : Fits w 1 := hstride.of_le (by omega)
  have hx : x.Bounded w := initial_bounded blank words ν hp hc hstride hq
  have hh := completed_certificate_count (p := p) (k := k) code (13 : Fin 97) w 0
    (ticks s n k p) clock x accept hcap h₁ hx ht
  have complete (z : RawCertificate p k w) : ∃ y,
      ExecWithin w code (⟨x.regs, installCertificate x.mem 0 z⟩ : Data 97) y (ticks s n k p) ∧
        y.regs 13 = (accept z).toNat := by
    let mem' := installCertificate x.mem 0 z
    have ext (a : ℕ) (ha : p * k * 6 ≤ a) : mem' a = mem a :=
      installCertificate_outside _ _ _ (Or.inr (by omega))
    have hin (i : Fin p) (j : Fin k) (f : Fin 6) :
        mem' (L.records + i.val * (6 * k) + 6 * j.val + f.val) = rawWords z i j f :=
      installCertificate_read _ 0 z i j f
    have hbits (i : Fin p) (j : Fin n) :
        mem' (L.wires + i.val * n + j.val) = (words i j).toNat := by
      rw [ext _ (by change p * k * 6 ≤ p * k * 6 + _ + _; omega)]
      exact inputMemory_wire _ _ _ _ _
    have hquery (a : Param (n * 2) s n) :
        mem' (L.query + (counterIndex (n * 2) s n a).val) = ν a := by
      rw [ext _ (by change p * k * 6 ≤ p * k * 6 + _ + _; omega)]
      exact inputMemory_query _ _ _ _
    obtain ⟨y, he, hb, hv, _⟩ := exec L (packedLayout_valid hc hp) (rawWords z) words ν
      mem' hn hs hc hin hbits hquery
    have hr := initial_replace_mem L s n k p mem mem'
    refine ⟨y, hr ▸ he, ?_⟩
    by_cases ok : Matches (rawWords z) words ν
    · simpa [accept, ok] using hv.mpr ok
    · have hno := mt hv.mp ok
      simp [accept, ok]
      omega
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
  classical
  rw [coeff_eq_card_bit_records w hm hs]
  simp_rw [traceCount_eq _ _ hp hc hstride hs hn hq clock ht true]
  rw [← Nat.cast_sum]
  apply congrArg Nat.cast
  let P := fun a (z : RawCertificate p (2 * n - 1) w) => Matches (rawWords z) (word a) ν
  have e : {z // Accepts s w word ν z} ≃
      {z : A × RawCertificate p (2 * n - 1) w // P z.1 z.2} :=
    Equiv.subtypeEquivRight fun _ => (matches_iff_accepts _ _ _).symm
  rw [Nat.card_congr (e.trans (Equiv.subtypeProdEquivSigmaSubtype P)), Nat.card_sigma]
  simp only [P, iff_true]

end Cslib.Circuits.Arithmetic.ParseTable.RecordWords.NativeVerifier
