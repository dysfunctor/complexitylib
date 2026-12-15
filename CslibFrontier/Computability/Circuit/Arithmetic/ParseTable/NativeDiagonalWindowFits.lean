/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeDiagonalLayoutBounds
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeLocalWindowGather

/-! # Word-size checks for the diagonal verifier's static tables -/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob

open Turing.MultiTapeTM.Universal
open Cslib.WordRAM Cslib.WordRAM.RegisterTrace
open Cslib.WordRAM.RegisterTrace.Compiler
open Cslib.WordRAM.RegisterTrace.Compiler.PublicCount
open Cslib.WordRAM.RegisterTrace.Jobs
open RecordWords

/-- Read the packed region at its own offsets without first choosing an exterior memory. -/
theorem diagonal_region_read (inp : StaticRegionInput) :
    StaticRegionRead inp (fun i => (packStaticRegion inp).rawWords[i - inp.topPtr]?.getD 0) := by
  apply packStaticRegion_read
  intro k hk
  simp only [Nat.add_sub_cancel_left, List.getElem?_eq_getElem hk, Option.getD_some]

/-- Every table and scratch access during a range computation is within the word bound. -/
theorem diagonal_range_fits (inp : StaticRegionInput) (wc h : ℕ)
    (h24 : 40 ≤ wc)
    (hend : Fits wc (inp.topPtr + (packStaticRegion inp).rawWords.length))
    (hout : Fits wc (inp.outFrame + 8))
    (hbase : Fits wc (2 ^ h * inp.wcfgTemplate.twoLow + inp.wcfgTemplate.twoLow))
    (hfirst : Fits wc (inp.wcfgTemplate.mLit + inp.wcfgTemplate.twoLow + 7))
    (hpow : Fits wc (2 * 2 ^ inp.wcfgTemplate.dSub1))
    (harg : ∀ p ∈ inp.argTbl, Fits wc (p.1 + p.2))
    (hgate : ∀ p ∈ inp.gateTbl, Fits wc (p.1 + p.2))
    (hq : inp.wcfgTemplate.qBase + inp.wcfgTemplate.qSpan ≤ inp.wcfgTemplate.mLit) :
    ∀ ℓ < 2 ^ h, ComputeWindowRanges.FitsSpec wc (inp.topPtr + 48) inp.outFrame ℓ
      (packStaticRegion inp).wcfg inp.argTbl inp.gateTbl := by
  intro ℓ hl
  have rd := diagonal_region_read inp
  have bound : ∀ {x}, Fits wc x → x ≤ 2 ^ wc - 1 := by
    intro x hx
    exact Nat.le_sub_one_of_lt hx
  have hc : Fits wc (2 ^ wc - 1) := Nat.sub_lt (Nat.two_pow_pos _) (by decide)
  refine computeWindowRanges_fitsSpec_of_bounds hc ?_ ?_ (bound hout) ?_
    (bound hfirst) (bound (hend.of_le rd.argTblEnd)) (bound (hend.of_le rd.gateTblEnd))
    (bound hpow) (fun p hp => bound (harg p hp)) (fun p hp => bound (hgate p hp)) ?_
  · have hh := Nat.lt_two_pow_self (n := wc)
    omega
  · exact bound (hend.of_le (le_trans (by omega : inp.topPtr + 48 + 20 ≤ inp.topPtr + 95)
      rd.hdrEnd))
  · exact bound (hbase.of_le (Nat.add_le_add_right
      (Nat.mul_le_mul_right inp.wcfgTemplate.twoLow hl.le) _))
  · exact bound (hfirst.of_le (hq.trans (by omega)))

/-- Doubling a power for the binary search tables still fits the address space. -/
theorem diagonal_clog_fits {wc t len : ℕ} (ht : 2 ≤ t) (hf : Fits wc (4 * (len + t))) :
    let d := Nat.clog 2 (len + t)
    d ≤ wc ∧ Fits wc (2 * 2 ^ (d - 1)) ∧ Fits wc (2 ^ d) := by
  intro d
  have h : len + t < 2 ^ wc := hf.of_le (by omega)
  have hd : d ≤ wc := (Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr h.le
  have h₁ : 2 ^ (d - 1) ≤ len + t := by
    by_cases h0 : d = 0
    · rw [h0]
      simp only [Nat.zero_sub, pow_zero]
      omega
    exact (Nat.pow_lt_of_lt_clog
      (show d - 1 < Nat.clog 2 (len + t) from Nat.sub_lt (Nat.pos_of_ne_zero h0) (by decide))).le
  have h₂ : 2 ^ d ≤ 2 * 2 ^ (d - 1) := by
    rw [← pow_succ']
    exact Nat.pow_le_pow_right (by decide) (by omega)
  exact ⟨hd, hf.of_le (by omega), hf.of_le (by omega)⟩

/-- All words of the concrete window configuration fit, including the offsets into the
augmented DAG and the two binary search tables. -/
theorem diagonal_window_tables
    (emit : EventOutput.Family) (addr : PublicWiring.AddressFamily)
    (sel : PublicWiring.SelectFamily) (cmp : RowAdjacency.Family)
    (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    {r : ℕ} (w n t : ℕ) (p : List (Instruction .exact r)) (s : Registers r)
    (advice : List (Fin (2 ^ ((w + 1) + 1)) × Fin (2 ^ (w + 1))))
    (dst : Fin 23) (checker : Desc) (R sz h low clock mLit pref mBase wc : ℕ)
    (ht : 2 ≤ t) (hn : 24 ≤ n) (hfit : WriterFits r (w + 1) n t)
    (hPack : packedProcessorCount
      (augmentedGraphCircuit emit addr sel cmp family alu w n t p s advice dst hfit)
      (w + 1) n t ≤ R)
    (ha : Fits wc (4 * (advice.length + t)))
    (hpref : Fits wc pref) (hmBase : Fits wc mBase)
    (hRn : Fits wc (R * n + 2)) (hnf : Fits wc n)
    (hhead : (Cslib.Encoding.delimit (eDesc checker)).length ≤ n)
    (hm : mLit = R * (2 * n - 1) * 6 + R * n + counterSpan (n * 2) sz n)
    (hmf : Fits wc mLit) (hpow : Fits wc (2 ^ h * 2 ^ low + 2 ^ low)) :
    let cfg := mkWindowCfg emit addr sel cmp family alu w n t p s.pc dst checker advice.length R
      sz h low clock mLit 0 pref 0 0 mBase
    let args := windowArgTable emit addr sel cmp family alu w n t p s.pc dst advice.length
    let gates := windowGateTable emit addr sel cmp family alu w n t p s.pc dst advice.length
    (∀ x ∈ cfg.toList, Fits wc x) ∧
    (∀ q ∈ args, Fits wc (q.1 + q.2)) ∧ (∀ q ∈ gates, Fits wc (q.1 + q.2)) ∧
    args.length ≤ wc ∧ gates.length ≤ wc ∧ Fits wc (2 * 2 ^ cfg.dSub1) := by
  intro cfg args gates
  obtain ⟨lg, la, hg, har, hgo, hko, hi⟩ := windowTables_bounds emit addr sel cmp family alu
    w n t p s advice dst R ht hn hfit hPack
  obtain ⟨hd, hd₂, hd₁⟩ := diagonal_clog_fits ht ha
  have hf : Fits wc (R * n) := hRn.of_le (by omega)
  refine ⟨?_, fun q hq => hf.of_le (har q hq), fun q hq => hf.of_le (hg q hq),
    la.le.trans ((Nat.sub_le ..).trans hd), lg.le.trans ((Nat.sub_le ..).trans hd), hd₂⟩
  have hz : Fits wc 0 := Nat.two_pow_pos _
  have hpad : Fits wc (2 ^ (h + low) - (mLit + clock)) := by
    rw [pow_add]
    exact hpow.of_le ((Nat.sub_le ..).trans (Nat.le_add_right ..))
  have hdf : Fits wc (Nat.clog 2 (advice.length + t) - 1) :=
    ((Nat.sub_le ..).trans hd).trans_lt Nat.lt_two_pow_self
  dsimp only [cfg, mkWindowCfg]
  simp only [WindowCfg.toList, List.forall_mem_cons]
  exact ⟨hz, hpref, hmf, hpad, hpow.of_le (Nat.le_add_left ..), ha.of_le (by omega),
    hmf.of_le (by omega), hnf, hnf.of_le hhead, hf.of_le hi, hRn.of_le hgo, hf.of_le hko,
    hd₁.of_le (Nat.sub_le ..), hdf, hd₂.of_le (Nat.le_mul_of_pos_left _ (by decide)),
    hz, hz, hmf.of_le (by omega), hmf.of_le (by omega), hmBase, by simp⟩

end Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob
