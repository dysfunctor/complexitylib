/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.RecordForest
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.RecordCoefficientQuery

/-!
# An executable verifier for the wiring coefficient

One fixed 97-register program checks arbitrary six-word records. It rejects a malformed
preorder before the leaf and parameter checks can interpret it as a typed row. On a
successful parse the second stage checks the actual signed words and dense exponent query.
The number of binary certificates with an accepting bounded execution is the coefficient
of the wiring polynomial.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 16, Lemma 16.2][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.RecordWords.Traversal.Forest
open Cslib.WordRAM

private abbrev left {r : ℕ} := Fin.castAdd r (n := 25)
private abbrev right {r : ℕ} := Fin.natAdd 25 (m := r)
/-- Run the secondary verifier on successfully parsed arrays, copying its bit to the
preorder verdict register. A failed preorder returns immediately. -/
def thenCheck {r : ℕ} (next : Code .exact r) (v : Fin r) : Code .exact (25 + r) :=
  .seq (check.rename left) (.branch (.eq (left 13) (left 9)) (.op (.copy (left 13) (left 13)))
    (.seq (next.rename right) (.op (.copy (left 13) (right v)))))

/-- The combined register image uses one shared memory and two disjoint register banks. -/
@[expose] def withBank {r : ℕ} (x : Data 25) (regs : Fin r → ℕ) : Data (25 + r) :=
  ⟨Fin.append x.regs regs, x.mem⟩

private theorem first_exec {r w T : ℕ} {x y : Data 25} (regs : Fin r → ℕ)
    (h : ExecWithin w check x y T) :
    ExecWithin w (check.rename left) (withBank x regs) (withBank y regs) T := by
  have eq : (withBank x regs).comap left = x := by
    ext i : 2
    · simp [withBank, left]
    · rfl
  rw [← eq] at h
  have hf : Function.Injective (@left r) := Fin.castAdd_injective _ _
  have hh := h.rename hf
  convert hh using 2
  ext i : 2
  · refine Fin.addCases (m := 25) (n := r) ?_ ?_ i
    · intro j
      change Fin.append y.regs regs (left j) = Function.extend left y.regs _ (left j)
      rw [hf.extend_apply, Fin.append_left]
    · intro j
      change Fin.append y.regs regs (right j) = Function.extend left y.regs _ (right j)
      rw [Function.extend_apply' _ _ _ (by
        rintro ⟨i, hi⟩
        have := congrArg Fin.val hi
        change i.val = 25 + j.val at this
        omega)]
      simp only [withBank, right, Fin.append_right]
  · rfl

/-- A failed preorder returns zero, with the traversal's exact memory frame. -/
theorem thenCheck_reject {r w T : ℕ} (next : Code .exact r) (v : Fin r)
    {x y : Data 25} (regs : Fin r → ℕ) (he : ExecWithin w check x y T)
    (hz : y.regs 9 = 0) (hbad : y.regs 13 = 0) :
    ExecWithin w (thenCheck next v) (withBank x regs) (withBank y regs) (T + 2) := by
  refine (first_exec regs he).seq (ExecWithin.branch_pos ?_ ExecWithin.copy_self)
  change Fin.append y.regs regs (Fin.castAdd r 13) = Fin.append y.regs regs (Fin.castAdd r 9)
  simp [hbad, hz]

/-- On a successful preorder the second verifier receives the traversal's memory and its
own original registers. Its output bit becomes the combined verdict. -/
theorem thenCheck_accept {r w T U : ℕ} {next : Code .exact r} (v : Fin r)
    {x y : Data 25} (regs : Fin r → ℕ) (he : ExecWithin w check x y T)
    (hz : y.regs 9 = 0) (hok : y.regs 13 = 1) {z : Data r}
    (hn : ExecWithin w next ⟨regs, y.mem⟩ z U) :
    ∃ out, ExecWithin w (thenCheck next v) (withBank x regs) out (T + (U + 3)) ∧
      out.regs (Fin.castAdd r 13) = z.regs v ∧ out.mem = z.mem := by
  have eq : (withBank y regs).comap right = (⟨regs, y.mem⟩ : Data r) := by
    ext i : 2
    · simp [withBank, right]
    · rfl
  rw [← eq] at hn
  have hf : Function.Injective (@right r) := Fin.natAdd_injective _ _
  have hh := hn.rename hf
  let a := z.extend right (withBank y regs)
  have hb : ¬(Cond.eq (left 13) (left 9)).Holds (withBank y regs) := by
    change Fin.append y.regs regs (Fin.castAdd r 13) ≠ Fin.append y.regs regs (Fin.castAdd r 9)
    simp [hok, hz]
  have e := (first_exec regs he).seq (ExecWithin.branch_neg
    (pos := .op (.copy (left 13) (left 13))) hb
    (hh.seq (ExecWithin.copy (d := left 13) (s := right v))))
  refine ⟨_, e.mono (by omega), ?_, rfl⟩
  change (a.set (left 13) (a.regs (right v))).regs (left 13) = _
  rw [Data.set_regs_self]
  exact hf.extend_apply _ _ _
end Cslib.Circuits.Arithmetic.ParseTable.RecordWords.Traversal.Forest

namespace Cslib.Circuits.Arithmetic.ParseTable.RecordWords.NativeVerifier

open Cslib.WordRAM Traversal
/-- The record, wiring, query and scratch intervals used by the coefficient stage. -/
abbrev Layout := CoefficientQuery.Layout

/-- The pending stack begins immediately after the shared parameter counters. -/
@[expose] def stackBase (L : Layout) (s n : ℕ) := L.parameters + counterSpan (n * 2) s n

/-- The full verifier checks raw preorders before examining leaf words or parameter counts. -/
def code : Code .exact 97 := Forest.thenCheck CoefficientQuery.code CoefficientQuery.verdict

/-- All inputs of the two stages live in a single physical memory. -/
@[expose] def initial (L : Layout) (s n k p : ℕ) (mem : ℕ → ℕ) : Data 97 :=
  Forest.withBank ((Forest.initial L.records p mem).data (n * 2) s n k (stackBase L s n))
    (CoefficientQuery.initial L s n k p mem).regs

/-- The common clock covers both native stages and the branch that connects their verdicts. -/
@[expose] def ticks (s n k p : ℕ) := (54 * k + 21) * p + 2 + (CoefficientQuery.ticks s n k p + 3)

/-- A physical witness decodes to one matching tree per processor and has the queried
global parameter histogram. -/
@[expose] def Matches {s n k p : ℕ} (raw : Fin p → Fin k → Fin 6 → ℕ)
    (words : Fin p → Fin n → Bool)
    (ν : Param (n * 2) s n →₀ ℕ) : Prop :=
  ∃ rows : Fin p → Fin k → Param (n * 2) s n,
    (∀ i j, encode (rows i j) = raw i j) ∧
    (∀ i, scan [⟨n, Fin.last s⟩] (List.ofFn (rows i)) = some []) ∧
    CoefficientQuery.WiringMatches rows words ∧
      ∑ i, Multiset.toFinsupp (List.ofFn (rows i) : Multiset _) = ν

private theorem unique_rows {p k m s n : ℕ} {a b : Fin p → Fin k → Param m s n}
    (h : ∀ i j, encode (a i j) = encode (b i j)) : a = b := by
  funext i j
  exact Option.some.inj (by simpa only [decode_encode] using congrArg (decode m s n) (h i j))

/-- The native verifier accepts exactly the checked physical record arrays from the coefficient
formula. Every address outside the combined workspace is preserved on either outcome. -/
theorem exec {w s n k p : ℕ} (L : Layout) (h : L.Valid w s n k p)
    (raw : Fin p → Fin k → Fin 6 → ℕ) (words : Fin p → Fin n → Bool)
    (ν : Param (n * 2) s n →₀ ℕ) (mem : ℕ → ℕ) (hn : Fits w n) (hs : Fits w s)
    (hc : Fits w (stackBase L s n + 2 * (1 + k)))
    (hin : ∀ (i : Fin p) (j : Fin k) f,
      mem (L.records + i.val * (6 * k) + 6 * j.val + f.val) = raw i j f)
    (hbits : ∀ (i : Fin p) (j : Fin n), mem (L.wires + i.val * n + j.val) = (words i j).toNat)
    (hq : ∀ a, mem (L.query + (counterIndex (n * 2) s n a).val) = ν a) :
    ∃ out, ExecWithin w code (initial L s n k p mem) out (ticks s n k p) ∧
      out.regs 13 ≤ 1 ∧ (out.regs 13 = 1 ↔ Matches raw words ν) ∧
      ∀ a, a < L.leaves ∨ stackBase L s n + 2 * (1 + k) ≤ a → out.mem a = mem a := by
  have hL : L.leaves ≤ stackBase L s n := by
    have := h.leaves_le
    have := h.addresses_le
    unfold stackBase
    omega
  have hsep : L.records + 6 * k * p ≤ stackBase L s n := by
    rw [Nat.mul_comm (6 * k) p]
    exact h.records_le.trans hL
  obtain ⟨y, ey, hb, hy, hm⟩ := Forest.exec (m := n * 2) raw mem hn hs hin hsep hc
  let regs := (CoefficientQuery.initial L s n k p mem).regs
  let yz := y.data (n * 2) s n k (stackBase L s n)
  have hl (a : ℕ) (ha : a < L.leaves) : y.inner.mem a = mem a := hm a (Or.inl (ha.trans_le hL))
  by_cases ok : y.inner.verdict = 1
  · obtain ⟨rows, enc, parsed⟩ := (scanWords_batch_iff raw).mp (hy.mp ok)
    have hi (i : Fin p) (j : Fin k) (f : Fin 6) :
        y.inner.mem (L.records + i.val * (6 * k) + 6 * j.val + f.val) = encode (rows i j) f := by
      have htop := h.records_le
      have hrow := Nat.mul_le_mul_right (6 * k) (show i.val + 1 ≤ p from i.isLt)
      rw [Nat.succ_mul] at hrow
      have hj := j.isLt
      have hf := f.isLt
      rw [hl _ (by omega), hin, enc]
    have hw' (i : Fin p) (j : Fin n) :
        y.inner.mem (L.wires + i.val * n + j.val) = (words i j).toNat := by
      have hw := h.wires_le
      have hrow := Nat.mul_le_mul_right n (show i.val + 1 ≤ p from i.isLt)
      rw [Nat.succ_mul] at hrow
      have hj := j.isLt
      rw [hl _ (by omega), hbits]
    have hq' (a : Param (n * 2) s n) :
        y.inner.mem (L.query + (counterIndex (n * 2) s n a).val) = ν a := by
      have he := h.query_le
      have hj := (counterIndex (n * 2) s n a).isLt
      rw [hl _ (by omega), hq]
    obtain ⟨z, ez, b, hz, _, _, hf⟩ := CoefficientQuery.exec L h rows words ν _ hi hw' hq'
    rw [← CoefficientQuery.initial_replace_mem L s n k p mem y.inner.mem] at ez
    obtain ⟨out, eout, vout, mout⟩ :=
      Forest.thenCheck_accept CoefficientQuery.verdict regs ey rfl ok ez
    refine ⟨out, eout, vout ▸ b, ?_, ?_⟩
    · change out.regs (Fin.castAdd 72 13) = 1 ↔ _
      rw [vout, hz]
      constructor
      · exact fun hh => ⟨rows, enc, parsed, hh⟩
      · rintro ⟨a, ha, _, h₁, h₂⟩
        obtain rfl := unique_rows (a := a) (b := rows) (fun i j => (ha i j).trans (enc i j).symm)
        exact ⟨h₁, h₂⟩
    · intro a ha
      have h₁ := h.leaves_le
      have h₂ := h.addresses_le
      have hf' := hm a (ha.imp_left (fun lt => lt.trans_le hL))
      unfold stackBase at ha
      exact (congrFun mout a).trans ((hf a (by omega) (by omega) (by omega)).trans hf')
  · have bad : y.inner.verdict = 0 := by omega
    have e := Forest.thenCheck_reject CoefficientQuery.code CoefficientQuery.verdict regs ey rfl bad
    refine ⟨_, e.mono (by unfold ticks; omega), ?_, ?_, fun a ha =>
      hm a (ha.imp_left (fun lt => lt.trans_le hL))⟩
    · change Fin.append yz.regs regs (Fin.castAdd 72 13) ≤ 1
      rw [Fin.append_left]
      exact hb
    · change Fin.append yz.regs regs (Fin.castAdd 72 13) = 1 ↔ _
      rw [Fin.append_left]
      constructor
      · exact fun h => (ok h).elim
      · rintro ⟨rows, enc, parsed, _⟩
        exact hy.mpr ((scanWords_batch_iff raw).mpr ⟨rows, enc, parsed⟩)

/-- Read the six guessed bit words as ordinary machine words in the fixed record order. -/
@[expose] def rawWords {p k w : ℕ} (z : Fin p → Fin k → Fin 6 → BitString w) :=
  fun i j f => (BitString.equivFin w (z i j f)).val

/-- Membership in the checked wiring records, unfolded into the three checks. -/
private theorem mem_checkedRecords_iff {A P : Type*} [Fintype A] [Fintype P] {s n : ℕ}
    (word : A → P → Fin n → Bool) (ν : Param (n * 2) s n →₀ ℕ) (a : A)
    (rows : P → Fin (2 * n - 1) → Param (n * 2) s n) :
    (a, rows) ∈ checkedRecords (fun a i => parseExponent (word a i)) ν ↔
      (∀ i, scan [⟨n, Fin.last s⟩] (List.ofFn (rows i)) = some [] ∧
        inputHistogram (List.ofFn (rows i)) = parseExponent (word a i)) ∧
        ∑ i, Multiset.toFinsupp (List.ofFn (rows i) : Multiset _) = ν := by
  simp only [checkedRecords, Finset.mem_filter, Finset.mem_univ, true_and]

/-- The physical verifier's acceptance predicate is the one used by the exact coefficient count. -/
theorem matches_iff_accepts {A : Type*} [Fintype A] {s n p w : ℕ}
    (word : A → Fin p → Fin n → Bool) (ν : Param (n * 2) s n →₀ ℕ)
    (z : A × (Fin p → Fin (2 * n - 1) → Fin 6 → BitString w)) :
    Matches (rawWords z.2) (word z.1) ν ↔ Accepts s w word ν z := by
  rw [accepts_iff_encoded]
  constructor
  · rintro ⟨rows, enc, parses, hmatch, total⟩
    exact ⟨rows, enc, (mem_checkedRecords_iff _ _ _ _).mpr
      ⟨fun i => ⟨parses i, hmatch i⟩, total⟩⟩
  · rintro ⟨rows, enc, admissible⟩
    obtain ⟨hrow, total⟩ := (mem_checkedRecords_iff _ _ _ _).mp admissible
    exact ⟨rows, enc, fun i => (hrow i).1, fun i => (hrow i).2, total⟩

/-- The coefficient counts exactly the physical witness pairs satisfying the record checks. -/
theorem coeff_eq_card_matches {A : Type*} [Fintype A] {s n p : ℕ} (w : ℕ)
    (hm : n * 2 ≤ 2 ^ w) (hs : s < 2 ^ w) (word : A → Fin p → Fin n → Bool)
    (ν : Param (n * 2) s n →₀ ℕ) :
    (wiringPolynomial s word).coeff ν =
      (Nat.card {z : A × (Fin p → Fin (2 * n - 1) → Fin 6 → BitString w) //
        Matches (rawWords z.2) (word z.1) ν} : ℤ) := by
  rw [coeff_eq_card_bit_records w hm hs]
  exact congrArg Nat.cast (Nat.card_congr (Equiv.subtypeEquivRight fun z =>
    (matches_iff_accepts word ν z).symm))

/-- A bounded native execution whose primary output register is one. -/
@[expose] def Admits (w : ℕ) (x : Data 97) (T : ℕ) : Prop :=
  ∃ y, ExecWithin w code x y T ∧ y.regs 13 = 1

/-- Counting binary witnesses accepted by the same fixed native checker gives the actual
coefficient of the wiring polynomial. The loader contract specifies only the read-only
record words, wiring bits and dense query, with free initial scratch contents. -/
theorem coeff_eq_card_native {A : Type*} [Fintype A] {w n s p : ℕ}
    (L : Layout) (layout : L.Valid w s n (2 * n - 1) p)
    (hm : n * 2 ≤ 2 ^ w) (hs : s < 2 ^ w) (hn : n < 2 ^ w) (_hw : 1 < 2 ^ w)
    (hc : Fits w (stackBase L s n + 2 * (1 + (2 * n - 1))))
    (word : A → Fin p → Fin n → Bool) (ν : Param (n * 2) s n →₀ ℕ)
    (mem : (A × (Fin p → Fin (2 * n - 1) → Fin 6 → BitString w)) → ℕ → ℕ)
    (hin : ∀ z (i : Fin p) (j : Fin (2 * n - 1)) (f : Fin 6),
      mem z (L.records + i.val * (6 * (2 * n - 1)) + 6 * j.val + f.val) = rawWords z.2 i j f)
    (hbits : ∀ z (i : Fin p) (j : Fin n),
      mem z (L.wires + i.val * n + j.val) = (word z.1 i j).toNat)
    (hq : ∀ z a, mem z (L.query + (counterIndex (n * 2) s n a).val) = ν a) :
    (wiringPolynomial s word).coeff ν =
      (Nat.card {z // Admits w (initial L s n (2 * n - 1) p (mem z))
        (ticks s n (2 * n - 1) p)} : ℤ) := by
  rw [coeff_eq_card_matches w hm hs]
  apply congrArg Nat.cast
  apply Nat.card_congr
  refine Equiv.subtypeEquivRight (fun z => ?_)
  obtain ⟨y, ⟨t, ht, e⟩, _, hval, _⟩ := exec L layout (rawWords z.2) (word z.1) ν
    (mem z) hn hs hc (hin z) (hbits z) (hq z)
  rw [← hval]
  constructor
  · exact fun h => ⟨y, ⟨t, ht, e⟩, h⟩
  · rintro ⟨y', ⟨_, _, e'⟩, hy'⟩
    exact (e.unique e').1.symm ▸ hy'

end Cslib.Circuits.Arithmetic.ParseTable.RecordWords.NativeVerifier
