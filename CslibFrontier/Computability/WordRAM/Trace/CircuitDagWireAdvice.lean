/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.CircuitDagWireClock
public import CslibFrontier.Computability.WordRAM.Trace.AdviceRecords
import CslibFrontier.Foundations.Data.List.Lookup
import all CslibFrontier.Computability.WordRAM.Trace.RecordGeneration
import all CslibFrontier.Computability.WordRAM.Trace.AdviceRecords

/-!
# The advice substitution of the memory checker as an arithmetic description

`adviceTraceCheck a w n advice` runs the sorting memory checker `traceCheck` after one
two-constant substitution. That substitution builds every timestamped record from a raw probe row
(`recordSources`: the address twice, the tag, the word, the row number `highBits` and a blank
initial word), where the raw rows are blank padding rows, then one write row per advice entry,
then the live probe rows (`prefixSources (adviceRows advice n)`).

`DagWires.adviceSubstExpr` describes it: `recordExpr` followed (`SubstExpr.bind`) by
`advicePrefixExpr`. The advice entries are read through `SubstExpr.adv` nodes from the lists of
advice addresses and values; `SubstExpr.eval_adv_slice` replaces such a list by a slice of it
around the entries a computation needs.

## Main results

* `Dag.realizes_adviceTraceCheck`: a composition node of `traceCheck` after a substitution node
  storing `adviceSubstExpr` realizes `adviceTraceCheck`.
* `SubstExpr.eval_adv_slice`: advice nodes over a slice agree with advice nodes over the whole
  list at the indices the slice covers.
-/

@[expose] public section

namespace Cslib.Circuits.Boolean.SubstExpr

/-- A low-digit split changes the column within a row but never the row number.
Keeping the two coordinates separate allows repeated splits of a record. -/
theorem eval_cond_add_mul {R c col row : ℕ} {lo hi : SubstExpr} (hcol : col < R) :
    (cond R c lo hi).eval (col + R * row) =
      if col < c then lo.eval (col + R * row) else hi.eval (col - c + R * row) := by
  rw [eval_cond, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hcol]
  split
  · rfl
  · congr 1
    omega

/-- An advice node may read a slice of its word list instead of the whole list, at every
argument whose word index lies in the slice. -/
theorem eval_adv_slice {base len : ℕ} {full : List ℕ} {f : WireExpr} {c : ℕ} {g : WireExpr}
    {j : ℕ} (h₁ : base ≤ f.eval j) (h₂ : f.eval j < base + len) :
    (adv base ((full.drop base).take len) f c g).eval j = (adv 0 full f c g).eval j := by
  rw [eval_adv, eval_adv, Nat.sub_zero,
    List.getD_take_drop full base (by omega : f.eval j - base < len), Nat.add_sub_of_le h₁]

end Cslib.Circuits.Boolean.SubstExpr

namespace Cslib.WordRAM.RegisterTrace.Compiler.DagWires

open Circuits Circuits.Boolean WireExpr

/-- `recordSources d a w`: each timestamped record reads the address, tag and word of its raw
probe row, and gets its row number (`highBits d i`) and a blank initial word as constants. -/
def recordExpr (d a w : ℕ) : SubstExpr :=
  let RW := (a + d) + ((a + (w + w)) + 1)
  let raw := (a + w) + 1
  .cond RW a (.inp (digits RW (affine raw 1) idE))
    (.cond RW d (.bit (divE RW) (d - 1) (modE RW))
      (.cond RW 1 (.inp (digits RW (affine raw 0) (affine 0 0)))
        (.cond RW a (.inp (digits RW (affine raw 1) idE))
          (.cond RW w (.inp (digits RW (affine raw (1 + a)) idE))
            (.const false)))))

/-- The raw rows of `adviceTraceCheck`: `Z` blank read rows, one write row per advice entry with
the bits of its address (from `addrs`) and value (from `vals`), then the live rows. -/
def advicePrefixExpr (a w Z : ℕ) (addrs vals : List ℕ) : SubstExpr :=
  let raw := (a + w) + 1
  .cond 0 ((Z + addrs.length) * raw)
    (.cond 0 (Z * raw) (.const false)
      (.cond raw 1 (.const true)
        (.cond raw a (.adv 0 addrs (divE raw) (a - 1) (modE raw))
          (.adv 0 vals (divE raw) (w - 1) (modE raw)))))
    (.inp idE)

/-- The substitution of `adviceTraceCheck a w n advice`. -/
def adviceSubstExpr {a w : ℕ} (n : ℕ) (advice : List (Fin (2 ^ a) × Fin (2 ^ w))) : SubstExpr :=
  let d := Nat.clog 2 (advice.length + n)
  .bind (recordExpr d a w)
    (advicePrefixExpr a w (2 ^ d - (advice.length + n)) (advice.map (·.1.val))
      (advice.map (·.2.val)))

theorem nondeg_adviceSubstExpr {a w : ℕ} (n : ℕ) (advice : List (Fin (2 ^ a) × Fin (2 ^ w))) :
    (adviceSubstExpr n advice).Nondeg := by
  simp [adviceSubstExpr, recordExpr, advicePrefixExpr, SubstExpr.Nondeg, Nondeg]

private theorem eval_recordExpr (d a w : ℕ) (j : Fin (BitonicSort.arity d *
    ((a + d) + ((a + (w + w)) + 1)))) :
    (recordExpr d a w).eval j = (Probe.recordSources d a w j).map Fin.val id := by
  obtain ⟨⟨i, k⟩, rfl⟩ := finProdFinEquiv.surjective j
  simp only [Probe.recordSources, BitString.blocksEquiv_symm_apply, Equiv.symm_apply_apply,
    Function.comp_apply, Probe.rowSources, Probe.rowFields, finProdFinEquiv_apply_val, recordExpr]
  have hI : ((BitonicSort.finArityEquiv d i : Fin (2 ^ d)) : ℕ) = i := rfl
  have hlt : (i : ℕ) < 2 ^ d := hI ▸ (BitonicSort.finArityEquiv d i).isLt
  refine Fin.addCases (fun k => ?_) (fun k => ?_) k
  · rw [Fin.val_castAdd, Fin.append_left]
    refine Fin.addCases (fun s => ?_) (fun s => ?_) k
    · rw [Fin.val_castAdd, SubstExpr.eval_cond_of_lt s.isLt, Fin.append_left,
        SubstExpr.eval_inp, eval_digits_add_mul (by omega)]
      simp only [eval_affine, Sum.map_inl, finProdFinEquiv_apply_val, Fin.val_succ,
        Fin.val_castAdd, hI]
      congr 1
      ring
    · rw [Fin.val_natAdd, SubstExpr.eval_cond_add (by omega),
        SubstExpr.eval_cond_of_lt s.isLt, Fin.append_right, SubstExpr.eval_bit,
        eval_digits_add_mul (by omega), eval_digits_add_mul (by omega), hI]
      simp [eval_affine, BitString.highBits_apply_testBit hlt, Fin.val_rev, Nat.sub_sub,
        Nat.add_comm]
  rw [Fin.val_natAdd, Fin.append_right, show a + d + (k : ℕ) + (a + d + (a + (w + w) + 1)) * i =
    a + (d + k) + (a + d + (a + (w + w) + 1)) * i by ring, SubstExpr.eval_cond_add (by omega),
    SubstExpr.eval_cond_add (by omega)]
  refine Fin.cases ?_ (fun k => ?_) k
  · rw [Fin.val_zero, SubstExpr.eval_cond_of_lt (by omega), Fin.cons_zero,
      SubstExpr.eval_inp, eval_digits_add_mul (by omega)]
    simp only [eval_affine, Sum.map_inl, finProdFinEquiv_apply_val, Fin.val_zero, hI]
    congr 1
    ring
  rw [Fin.val_succ, show (k : ℕ) + 1 + (a + d + (a + (w + w) + 1)) * i =
    1 + k + (a + d + (a + (w + w) + 1)) * i by ring, SubstExpr.eval_cond_add (by omega),
    Fin.cons_succ]
  refine Fin.addCases (fun s => ?_) (fun t => ?_) k
  · rw [Fin.val_castAdd, SubstExpr.eval_cond_of_lt s.isLt, Fin.append_left,
      SubstExpr.eval_inp, eval_digits_add_mul (by omega)]
    simp only [eval_affine, Sum.map_inl, finProdFinEquiv_apply_val, Fin.val_succ,
      Fin.val_castAdd, hI]
    congr 1
    ring
  rw [Fin.val_natAdd, SubstExpr.eval_cond_add (by omega), Fin.append_right]
  refine Fin.addCases (fun s => ?_) (fun s => ?_) t
  · rw [Fin.val_castAdd, SubstExpr.eval_cond_of_lt s.isLt, Fin.append_left,
      SubstExpr.eval_inp, eval_digits_add_mul (by omega)]
    simp only [eval_affine, Sum.map_inl, finProdFinEquiv_apply_val, Fin.val_succ,
      Fin.val_natAdd, hI]
    congr 1
    ring
  · rw [Fin.val_natAdd, SubstExpr.eval_cond_add (by omega), Fin.append_right]
    rfl

private theorem probeBits_blank {a w : ℕ} (b : Fin ((a + w) + 1)) :
    Probe.probeBits (a := a) (w := w) false 0 0 b = false := by
  refine Fin.cases rfl (fun b => ?_) b
  rw [Probe.probeBits, Fin.cons_succ]
  refine Fin.addCases (fun s => ?_) (fun s => ?_) b
  · rw [Fin.append_left, Fin.val_zero, Probe.highBits_zero]
  · rw [Fin.append_right, Fin.val_zero, Probe.highBits_zero]

private theorem adviceRows_get_of_lt {a w : ℕ} (advice : List (Fin (2 ^ a) × Fin (2 ^ w)))
    (n : ℕ) (i : Fin (Probe.adviceRows advice n).length)
    (h : (i : ℕ) < 2 ^ Probe.depth advice.length n - (advice.length + n)) :
    (Probe.adviceRows advice n).get i = Probe.probeBits false 0 0 := by
  rw [List.get_eq_getElem]
  simp [Probe.adviceRows, h]

private theorem adviceRows_get_of_le {a w : ℕ} (advice : List (Fin (2 ^ a) × Fin (2 ^ w)))
    (n : ℕ) (i : Fin (Probe.adviceRows advice n).length)
    (h : 2 ^ Probe.depth advice.length n - (advice.length + n) ≤ i)
    (hq : (i : ℕ) - (2 ^ Probe.depth advice.length n - (advice.length + n)) < advice.length) :
    (Probe.adviceRows advice n).get i =
      Probe.probeBits true advice[(i : ℕ) - (2 ^ Probe.depth advice.length n -
        (advice.length + n))].1 advice[(i : ℕ) - (2 ^ Probe.depth advice.length n -
        (advice.length + n))].2 := by
  rw [List.get_eq_getElem]
  simp [Probe.adviceRows, List.getElem_append, Nat.not_lt.2 h]

private theorem eval_advicePrefixExpr {a w : ℕ} (advice : List (Fin (2 ^ a) × Fin (2 ^ w)))
    (n : ℕ) (p : Fin (2 ^ Probe.depth advice.length n * ((a + w) + 1))) :
    (advicePrefixExpr a w (2 ^ Probe.depth advice.length n - (advice.length + n))
        (advice.map (·.1.val)) (advice.map (·.2.val))).eval p =
      (Probe.prefixSources (Probe.adviceRows advice n) (Probe.prefix_length advice n) p).map
        Fin.val id := by
  obtain ⟨⟨i, b⟩, rfl⟩ := finProdFinEquiv.surjective p
  simp only [Probe.prefixSources, BitString.blocksEquiv_symm_apply, Equiv.symm_apply_apply,
    Function.comp_apply, finProdFinEquiv_apply_val, advicePrefixExpr, List.length_map]
  have hL : (Probe.adviceRows advice n).length =
      2 ^ Probe.depth advice.length n - (advice.length + n) + advice.length := by
    simp [Probe.adviceRows]
  rw [show (i : ℕ) = (Fin.cast (Probe.prefix_length advice n).symm i : ℕ) from rfl]
  generalize Fin.cast (Probe.prefix_length advice n).symm i = I
  have hget₁ := adviceRows_get_of_lt advice n
  have hget₂ := adviceRows_get_of_le advice n
  generalize 2 ^ Probe.depth advice.length n - (advice.length + n) = Z at hL hget₁ hget₂ ⊢
  refine Fin.addCases (fun i₀ => ?_) (fun i₁ => ?_) I
  swap
  · rw [Fin.append_right, Fin.val_natAdd, show (b : ℕ) + (a + w + 1) *
      ((Probe.adviceRows advice n).length + i₁) = (Z + advice.length) * (a + w + 1) +
        (b + (a + w + 1) * i₁) by rw [hL]; ring, SubstExpr.eval_cond_zero_add]
    simp only [SubstExpr.eval_inp, eval_affine, Sum.map_inl, finProdFinEquiv_apply_val]
    congr 1
    ring
  rw [Fin.append_left, Fin.val_castAdd]
  have hlt : (b : ℕ) + (a + w + 1) * i₀ < (Z + advice.length) * (a + w + 1) :=
    hL ▸ (finProdFinEquiv (i₀, b)).isLt
  rw [SubstExpr.eval_cond_zero_of_lt hlt]
  by_cases hz : (i₀ : ℕ) < Z
  · have hblank : b.val + (a + w + 1) * i₀.val < Z * (a + w + 1) :=
      (finProdFinEquiv ((⟨i₀, hz⟩ : Fin Z), b)).isLt
    rw [SubstExpr.eval_cond_zero_of_lt hblank, hget₁ i₀ hz, probeBits_blank]
    rfl
  have hq : (i₀ : ℕ) - Z < advice.length := by
    have := i₀.isLt
    omega
  rw [hget₂ i₀ (by omega) hq]
  obtain ⟨q, hq'⟩ : ∃ q, (i₀ : ℕ) = Z + q := ⟨_, (Nat.add_sub_cancel' (by omega)).symm⟩
  have hqq : (i₀ : ℕ) - Z = q := by omega
  simp only [hqq]
  rw [show (b : ℕ) + (a + w + 1) * i₀ = Z * (a + w + 1) + (b + (a + w + 1) * q) by
    rw [hq']; ring, SubstExpr.eval_cond_zero_add]
  replace hq : q < advice.length := by omega
  refine Fin.cases ?_ (fun b => ?_) b
  · rw [Fin.val_zero, SubstExpr.eval_cond_of_lt (by omega)]
    rfl
  rw [Fin.val_succ, show (b : ℕ) + 1 + (a + w + 1) * q = 1 + b + (a + w + 1) * q by ring,
    SubstExpr.eval_cond_add (by omega), Probe.probeBits, Fin.cons_succ]
  refine Fin.addCases (fun s => ?_) (fun s => ?_) b
  · rw [Fin.val_castAdd, SubstExpr.eval_cond_of_lt s.isLt, Fin.append_left,
      SubstExpr.eval_adv, eval_digits_add_mul (by omega), eval_digits_add_mul (by omega)]
    simp [eval_affine, BitString.highBits_apply_testBit advice[q].1.isLt, Fin.val_rev,
      Nat.sub_sub, Nat.add_comm, List.getD_eq_getElem?_getD, hq]
  · rw [Fin.val_natAdd, SubstExpr.eval_cond_add (by omega), Fin.append_right,
      SubstExpr.eval_adv, eval_digits_add_mul (by omega), eval_digits_add_mul (by omega)]
    simp [eval_affine, BitString.highBits_apply_testBit advice[q].2.isLt, Fin.val_rev,
      Nat.sub_sub, Nat.add_comm, List.getD_eq_getElem?_getD, hq]

private theorem eval_adviceSubstExpr {a w : ℕ} (advice : List (Fin (2 ^ a) × Fin (2 ^ w)))
    (n : ℕ) (j : Fin (BitonicSort.arity (Probe.depth advice.length n) *
      ((a + Probe.depth advice.length n) + ((a + (w + w)) + 1)))) :
    (adviceSubstExpr n advice).eval j =
      ((Probe.recordSources (Probe.depth advice.length n) a w j).elim
        (Probe.prefixSources (Probe.adviceRows advice n) (Probe.prefix_length advice n))
        Sum.inr).map Fin.val id := by
  have hr := eval_recordExpr (Probe.depth advice.length n) a w j
  have hp := eval_advicePrefixExpr advice n
  change Sum.elim (advicePrefixExpr a w (2 ^ Probe.depth advice.length n -
    (advice.length + n)) (advice.map (·.1.val)) (advice.map (·.2.val))).eval Sum.inr
      ((recordExpr (Probe.depth advice.length n) a w).eval j) = _
  rw [hr]
  rcases Probe.recordSources (Probe.depth advice.length n) a w j with p | b
  · exact hp p
  · rfl

end Cslib.WordRAM.RegisterTrace.Compiler.DagWires

namespace Cslib.Circuits.Boolean.Dag

open WireExpr Cslib.WordRAM RegisterTrace.Compiler.DagWires

variable {F : Type} [DagCodeFamily F] {D : Dag WireExpr SubstExpr F} {i : ℕ}

/-- **The advice memory checker.** A composition node of `traceCheck` after a substitution node
storing `adviceSubstExpr n advice` realizes `adviceTraceCheck a w n advice`. -/
theorem realizes_adviceTraceCheck (hD : D.ChildrenEarlier) {a w n : ℕ}
    (advice : List (Fin (2 ^ a) × Fin (2 ^ w))) {tc s : ℕ}
    (Htc : D.Realizes tc (Probe.traceCheck (Nat.clog 2 (advice.length + n)) a w))
    (hs : D.nodes[s]? = some (.subst (n * ((a + w) + 1))
      (BitonicSort.arity (Nat.clog 2 (advice.length + n)) *
        ((a + Nat.clog 2 (advice.length + n)) + ((a + (w + w)) + 1)))
      (adviceSubstExpr n advice)))
    (h : D.nodes[i]? = some (.comp (n * ((a + w) + 1)) tc s)) :
    D.Realizes i (Probe.adviceTraceCheck a w n advice) :=
  realizes_comp h (hD.lt h (by simp [DagNode.children]))
    (hD.lt h (by simp [DagNode.children])) Htc
    (realizes_subst _ hs fun j => eval_adviceSubstExpr advice n j)

end Cslib.Circuits.Boolean.Dag
