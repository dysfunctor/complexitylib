/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.AdviceRecords
import all CslibFrontier.Computability.WordRAM.Trace.AdviceRecords
import all CslibFrontier.Computability.WordRAM.Trace.RecordGeneration

/-!
# Scalar wire numbering for the public advice and timestamp records
-/

public section

namespace Cslib.WordRAM.Probe.InitialEvents

open Circuits Circuits.Boolean BitonicSort BitString

/-- Number of pins in an unwired memory event. -/
abbrev rawBits (a w : ℕ) : ℕ := a + w + 1

/-- Number of pins in an event after adding address keys, timestamps and initial bits. -/
abbrev eventBits (d a w : ℕ) : ℕ := (a + d) + ((a + (w + w)) + 1)

/-- The address and value words of one indexed public advice write. -/
def adviceWords {a w : ℕ} (advice : List (Fin (2 ^ a) × Fin (2 ^ w))) (i : ℕ) : ℕ × ℕ :=
  ((advice[i]?).map fun p => (p.1.val, p.2.val)).getD (0, 0)

/-- Number the output of a raw probe after padding and the public advice prefix. -/
def rawWire (a w n s pad : ℕ) (advice : ℕ → ℕ × ℕ) (row bit : ℕ) : ℕ :=
  let input := n * rawBits a w
  if row < pad then input
  else if row < pad + s then
    let entry := advice (row - pad)
    input + if bit = 0 then 1
      else if bit ≤ a then (entry.1.testBit (a - bit)).toNat
      else (entry.2.testBit (a + w - bit)).toNat
  else (row - (pad + s)) * rawBits a w + bit

/-- Number a chronological event pin, including constant timestamps and initial contents. -/
def wire (d a w n s pad : ℕ) (advice : ℕ → ℕ × ℕ) (i : ℕ) : ℕ :=
  let row := i / eventBits d a w
  let bit := i % eventBits d a w
  let input := n * rawBits a w
  if bit < a then rawWire a w n s pad advice row (bit + 1)
  else if bit < a + d then input + (row.testBit (d - (bit - a + 1))).toNat
  else if bit - (a + d) < rawBits a w then
    rawWire a w n s pad advice row (bit - (a + d))
  else input

private theorem probe_bit {a w : ℕ} (tag : Bool) (x : Fin (2 ^ a)) (y : Fin (2 ^ w))
    (i : Fin (rawBits a w)) :
    probeBits tag x y i =
      if i.val = 0 then tag
      else if i.val ≤ a then x.val.testBit (a - i.val)
      else y.val.testBit (a + w - i.val) := by
  refine Fin.cases (by rfl) (fun j => ?_) i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · have h : j.val + 1 ≤ a := j.isLt
    simp [probeBits, h, highBits_apply_testBit x.isLt, Fin.val_rev]
  · have h : ¬ a + j.val + 1 ≤ a := by omega
    simp only [probeBits, Fin.cons_succ, Fin.append_right, Fin.val_succ, Fin.val_natAdd, h,
      Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ite_false,
      highBits_apply_testBit y.isLt, Fin.val_rev]
    congr 1
    omega

private theorem prefix_bound {a w n : ℕ} (advice : List (Fin (2 ^ a) × Fin (2 ^ w))) :
    (adviceRows advice n).length = (2 ^ depth advice.length n - (advice.length + n)) +
      advice.length := by
  simp [adviceRows]

private theorem prefix_record {a w n : ℕ} (advice : List (Fin (2 ^ a) × Fin (2 ^ w)))
    (i : Fin (adviceRows advice n).length) (b : Fin (rawBits a w)) :
    (adviceRows advice n).get i b =
      let pad := 2 ^ depth advice.length n - (advice.length + n)
      if i.val < pad then false else
        if b.val = 0 then true
        else if b.val ≤ a then (adviceWords advice (i.val - pad)).1.testBit (a - b.val)
        else (adviceWords advice (i.val - pad)).2.testBit (a + w - b.val) := by
  let pad := 2 ^ depth advice.length n - (advice.length + n)
  have hi : i.val < pad + advice.length := i.isLt.trans_le (prefix_bound advice).le
  change _ = if i.val < pad then false else _
  by_cases hb : i.val < pad
  · rw [ite_eq_left hb]
    change ((List.replicate pad (probeBits false (0 : Fin (2 ^ a)) (0 : Fin (2 ^ w)))) ++
      advice.map (fun e => probeBits true e.1 e.2))[i.val] b = _
    rw [List.getElem_append_left (by simpa only [List.length_replicate] using hb),
      List.getElem_replicate, probe_bit]
    simp
  · rw [ite_eq_right hb]
    let j := i.val - pad
    have hj : j < advice.length := by dsimp only [j]; omega
    have hp : ((List.replicate pad (probeBits false (0 : Fin (2 ^ a)) (0 : Fin (2 ^ w)))) ++
        advice.map (fun e => probeBits true e.1 e.2))[i.val] =
        probeBits true advice[j].1 advice[j].2 := by
      rw [List.getElem_append_right
        (by simpa only [List.length_replicate] using Nat.le_of_not_gt hb)]
      simp only [List.length_replicate, List.getElem_map]
      rfl
    change ((List.replicate pad (probeBits false (0 : Fin (2 ^ a)) (0 : Fin (2 ^ w)))) ++
      advice.map (fun e => probeBits true e.1 e.2))[i.val] b = _
    rw [hp, probe_bit]
    have he : adviceWords advice j = (advice[j].1.val, advice[j].2.val) := by
      simp [adviceWords, hj]
    rw [he]

/-- The initial advice and blank prefix can be indexed from two scalar advice words,
with the following live pin rows retaining their input wire numbers. -/
private theorem rawWire_eq {a w : ℕ} (n : ℕ) (advice : List (Fin (2 ^ a) × Fin (2 ^ w)))
    (row : Fin (2 ^ depth advice.length n)) (bit : Fin (rawBits a w)) :
    let ρ := prefixSources (adviceRows advice n) (prefix_length advice n)
    ((substituteCircuit ρ).outputs (finProdFinEquiv (row, bit))).toNat =
      rawWire a w n advice.length (2 ^ depth advice.length n - (advice.length + n))
        (adviceWords advice) row.val bit.val := by
  intro ρ
  let P := adviceRows advice n
  let pad := 2 ^ depth advice.length n - (advice.length + n)
  have hP : P.length = pad + advice.length := prefix_bound advice
  let H := prefix_length advice n
  let j : Fin (P.length + n) := Fin.cast H.symm row
  have hj : Fin.cast H j = row := Fin.ext rfl
  rw [← hj, toNat_outputs_substituteCircuit]
  change ((prefixSources P H) (finProdFinEquiv (Fin.cast H j, bit))).elim _ _ = _
  simp only [prefixSources, BitString.blocksEquiv_symm_apply, Equiv.symm_apply_apply,
    Function.comp_apply, Fin.cast_cast, Fin.cast_refl, id_eq]
  refine Fin.addCases (fun lo => ?_) (fun hi => ?_) j
  · have hIn : lo.val < pad + advice.length := by rw [← hP]; exact lo.isLt
    have hBit := prefix_record advice lo bit
    change (P.get lo) bit = (if lo.val < pad then false else _) at hBit
    rw [Fin.append_left, Sum.elim_inr]
    change n * rawBits a w + (if P.get lo bit then 1 else 0) =
      rawWire a w n advice.length pad (adviceWords advice) lo.val bit.val
    rw [hBit]
    by_cases hLo : lo.val < pad
    · simp [rawWire, hLo]
    · simp only [rawWire, ite_eq_right hLo, ite_eq_left hIn]
      by_cases hZero : bit.val = 0
      · simp [hZero]
      · simp only [hZero, ite_false]
        by_cases hAddr : bit.val ≤ a
        · simp only [hAddr, ite_true]
          cases ((adviceWords advice (lo.val - pad)).1.testBit (a - bit.val)) <;> rfl
        · simp only [hAddr, ite_false]
          cases ((adviceWords advice (lo.val - pad)).2.testBit (a + w - bit.val)) <;> rfl
  · have hpad : ¬ (Fin.natAdd P.length hi).val < pad := by
      rw [Fin.val_natAdd, hP]
      omega
    have hpre : ¬ (Fin.natAdd P.length hi).val < pad + advice.length := by
      rw [Fin.val_natAdd, hP]
      omega
    simp only [Fin.append_right, Sum.elim_inl, Fin.val_cast, finProdFinEquiv_apply_val]
    change bit.val + rawBits a w * hi.val =
      rawWire a w n advice.length pad (adviceWords advice) (Fin.natAdd P.length hi).val bit.val
    rw [rawWire, ite_eq_right hpad, ite_eq_right hpre]
    simp only [Fin.val_natAdd, hP, Nat.add_sub_cancel_left]
    ac_rfl

/-- The exact input substitution of the public memory checker. -/
def substitution {a w : ℕ} (n : ℕ) (advice : List (Fin (2 ^ a) × Fin (2 ^ w))) :
    Circuit signature (n * rawBits a w)
      (arity (Nat.clog 2 (advice.length + n)) *
        eventBits (Nat.clog 2 (advice.length + n)) a w) :=
  let d := depth advice.length n
  let ρ := prefixSources (adviceRows advice n) (prefix_length advice n)
  substituteCircuit (fun j => (recordSources d a w j).elim ρ Sum.inr)

/-- Composing with the event substitution gives the original public memory checker. -/
theorem substitution_comp {a w : ℕ} (n : ℕ) (advice : List (Fin (2 ^ a) × Fin (2 ^ w))) :
    (traceCheck (Nat.clog 2 (advice.length + n)) a w).comp (substitution n advice) =
      adviceTraceCheck a w n advice := by
  unfold substitution adviceTraceCheck
  rfl

/-- The scalar query gives each output wire of the actual memory input substitution. -/
theorem wire_eq {a w : ℕ} (n : ℕ) (advice : List (Fin (2 ^ a) × Fin (2 ^ w)))
    (i : Fin (arity (Nat.clog 2 (advice.length + n)) *
      eventBits (Nat.clog 2 (advice.length + n)) a w)) :
    let d := Nat.clog 2 (advice.length + n)
    ((substitution n advice).outputs i).toNat =
      wire d a w n advice.length (2 ^ d - (advice.length + n)) (adviceWords advice) i.val := by
  dsimp only
  let d := depth advice.length n
  let ρ := prefixSources (adviceRows advice n) (prefix_length advice n)
  change ((substituteCircuit (fun j => (recordSources d a w j).elim ρ Sum.inr)).outputs i).toNat = _
  rw [routedWire_eq ρ (d := d) i]
  let row := i.val / eventBits d a w
  let bit := i.val % eventBits d a w
  have hStride : 0 < eventBits d a w := Nat.add_pos_right _ (Nat.succ_pos _)
  have hRow : row < 2 ^ d := by
    apply (Nat.div_lt_iff_lt_mul hStride).2
    exact i.isLt.trans_le (Nat.mul_le_mul_right _ (arity_eq_two_pow d).le)
  have get (j : ℕ) (hj : j < rawBits a w) :
      (List.ofFn fun q => ((substituteCircuit ρ).outputs q).toNat).getD
          (j + rawBits a w * row) 0 =
        rawWire a w n advice.length (2 ^ d - (advice.length + n)) (adviceWords advice) row j := by
    let k := finProdFinEquiv (⟨row, hRow⟩, (⟨j, hj⟩ : Fin (rawBits a w)))
    have hk : k.val = j + rawBits a w * row := rfl
    rw [← hk, List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left k.isLt,
      Option.getD_some]
    exact rawWire_eq n advice ⟨row, hRow⟩ ⟨j, hj⟩
  let raw := fun j => rawWire a w n advice.length (2 ^ d - (advice.length + n))
    (adviceWords advice) row j
  let timestamp := row.testBit (d - (bit - a + 1))
  let column := bit - (a + d)
  change (if bit < a then _ else
      if bit < a + d then n * rawBits a w + (if timestamp then 1 else 0) else
      if column < rawBits a w then _ else n * rawBits a w) =
    (if bit < a then raw (bit + 1) else
      if bit < a + d then n * rawBits a w + timestamp.toNat else
      if column < rawBits a w then raw column else n * rawBits a w)
  by_cases hAddr : bit < a
  · rw [ite_eq_left hAddr, ite_eq_left hAddr]
    exact get (bit + 1) (Nat.add_lt_add_right (hAddr.trans_le (Nat.le_add_right _ _)) 1)
  · rw [ite_eq_right hAddr, ite_eq_right hAddr]
    by_cases hTime : bit < a + d
    · rw [ite_eq_left hTime, ite_eq_left hTime]
      cases timestamp <;> rfl
    · rw [ite_eq_right hTime, ite_eq_right hTime]
      by_cases hCol : column < rawBits a w
      · rw [ite_eq_left hCol, ite_eq_left hCol]
        exact get column hCol
      · rw [ite_eq_right hCol, ite_eq_right hCol]

end Cslib.WordRAM.Probe.InitialEvents
