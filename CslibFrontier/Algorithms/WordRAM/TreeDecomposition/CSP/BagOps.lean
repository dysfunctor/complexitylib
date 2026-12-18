/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.TreeDecomposition.Scan
public import CslibFrontier.Computability.WordRAM.Realization.Structure
import CslibFrontier.Computability.WordRAM.Realization.ArrayScan
import CslibFrontier.Computability.WordRAM.Realization.ForRangeFold
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Tactic.Fits
import CslibFrontier.Tactic.Realize

/-!
# Word-RAM bag inclusion and erasure routines

This module certifies two materialized-bag subroutines used by the CSP dynamic program:

* `subsetBagProg`: tests whether a constraint scope slice is a subset of a bag slice via repeated
  `bagMemProg` calls.
* `eraseBagProg`: allocates `|xs.erase v|` words and copies the bag list omitting the first
  occurrence of `v`.

## Main definitions

* `Cslib.Algorithms.WordRAM.TreeDecomposition.SubsetBagArgs`,
  `Cslib.Algorithms.WordRAM.TreeDecomposition.SubScanState`: loop input and accumulator states.
* `Cslib.Algorithms.WordRAM.TreeDecomposition.subsetBagProg`: scope-inclusion check.
* `Cslib.Algorithms.WordRAM.TreeDecomposition.eraseBagProg`: single-element bag erasure copy.

## Main results

* `Cslib.Algorithms.WordRAM.TreeDecomposition.subsetBagProg_framed`,
  `Cslib.Algorithms.WordRAM.TreeDecomposition.subsetBagProg_spec`,
  `Cslib.Algorithms.WordRAM.TreeDecomposition.subsetBagProg_realizes`: framing, correctness, and
  realization of `subsetBagProg`.
* `Cslib.Algorithms.WordRAM.TreeDecomposition.eraseBagProg_framed`,
  `Cslib.Algorithms.WordRAM.TreeDecomposition.eraseBagProg_spec`,
  `Cslib.Algorithms.WordRAM.TreeDecomposition.eraseBagProg_realizes`: framing, correctness, and
  realization of `eraseBagProg`.
-/

public section

namespace Cslib.Algorithms.WordRAM.TreeDecomposition

open Cslib.Algorithms.Lean.TreeDecomposition
open Cslib.DataStructure
open Cslib.WordRAM
open Cslib.WordRAM.Realization

/-! ### Scope subset test (`subsetBagProg`) and bag erasure (`eraseBagProg`) -/

/-- Register arguments for the linear scope-inclusion test `subsetBagProg`. -/
structure SubsetBagArgs where
  /-- Base memory address of the constraint scope list. -/
  scopePtr : ℕ
  /-- Length of the constraint scope list. -/
  scopeLen : ℕ
  /-- Base memory address of the bag list. -/
  bagPtr : ℕ
  /-- Length of the bag list. -/
  bagLen : ℕ

/-- Faithful four-word encoding of `SubsetBagArgs`. -/
word_enc_structure encSubsetBagArgs : SubsetBagArgs where
  scopePtr : wordWords, scopeLen : wordWords, bagPtr : wordWords, bagLen : wordWords

instance : WordEncoding SubsetBagArgs := ⟨4, encSubsetBagArgs⟩

/-- Loop cursor and accumulator flag used by `subsetBagProg` and constraint scans. -/
structure SubScanState where
  /-- Current memory pointer in the scanned slice. -/
  cur : ℕ
  /-- Boolean-in-`ℕ` accumulator flag (`1` while all entries pass, `0` once falsified). -/
  found : ℕ

/-- Faithful two-word encoding of `SubScanState`. -/
word_enc_structure encSubScanState : SubScanState where
  cur : wordWords, found : wordWords

instance : WordEncoding SubScanState := ⟨2, encSubScanState⟩

private def subsetBagStep (p : ((ℕ × ℕ) × ℕ) × ℕ) : Memory.Prog ℕ := do
  let mem ← bagMemProg ⟨p.2, p.1.1.1, p.1.1.2⟩
  pure (if mem = 1 then p.1.2 else 0)

/-- Decide whether every element of the scope slice appears in the bag slice (`1` iff true). -/
def subsetBagProg (args : SubsetBagArgs) : Memory.Prog ℕ :=
  arrayFoldProg subsetBagStep (args.bagPtr, args.bagLen) args.scopePtr args.scopeLen 1

/-- `subsetBagProg` is read-only and leaves memory unchanged. -/
theorem subsetBagProg_state (args : SubsetBagArgs) (s : Memory.State) :
    (Memory.spec 0).clientState s (subsetBagProg args) = s :=
  arrayFoldProg_state (fun _ _ => by
    dsimp only [subsetBagStep]
    rw [StateTransitionSpec.clientState_bind, bagMemProg_state,
      StateTransitionSpec.clientState_pure])
    (args.bagPtr, args.bagLen) args.scopePtr args.scopeLen 1 s

/-- Framed-triple specification for `subsetBagProg`: read-only scope-inclusion test in
`≤ args.scopeLen * (args.bagLen + 1)` memory operations. -/
theorem subsetBagProg_framed {w : ℕ} (args : SubsetBagArgs)
    {scopeL bagL : List ℕ} {s : Memory.State}
    (hscope : HoldsIn args.scopePtr scopeL s) (hscope_len : scopeL.length = args.scopeLen)
    (hbag : HoldsIn args.bagPtr bagL s) (hbag_len : bagL.length = args.bagLen) :
    Memory.FramedTriple w s (subsetBagProg args) (args.scopeLen * (args.bagLen + 1)) ∅
      fun r t => r = (if decide (scopeL.toFinset ⊆ bagL.toFinset) then 1 else 0) ∧ t = s := by
  have hfold := arrayFoldProg_framed (w := w) (c := args.bagLen) (step := subsetBagStep)
    (env := (args.bagPtr, args.bagLen)) (base := args.scopePtr) (len := args.scopeLen) (init := 1)
    (s := s) (fun k found => found = if ∀ u ∈ scopeL.take k, u ∈ bagL then 1 else 0)
    (hscope_len ▸ hscope.1) (by simp) fun k hk found hfd => by
      have hbm := bagMemProg_framed (w := w) ⟨s.mem (args.scopePtr + k), args.bagPtr, args.bagLen⟩
        hbag hbag_len
      dsimp only [subsetBagStep]
      framed_triple
      rw [hfd, hscope.get k (by omega), List.take_add_one,
        List.getElem?_eq_getElem (by omega), memBag_eq_decide]
      simp only [Option.toList_some, List.forall_mem_append, List.forall_mem_singleton]
      by_cases hu : scopeL[k] ∈ bagL <;> simp [hu]
  exact hfold.mono (Nat.mul_comm _ _).le fun r t ⟨hr, ht⟩ => by
    rw [List.take_of_length_le hscope_len.le] at hr
    exact ⟨by simpa [Finset.subset_iff] using hr, ht⟩

/-- Memory validity, functional correctness, and cost bound for `subsetBagProg`. -/
theorem subsetBagProg_spec {w : ℕ} (args : SubsetBagArgs)
    {scopeL bagL : List ℕ} {s : Memory.State}
    (hscope : HoldsIn args.scopePtr scopeL s) (hscope_len : scopeL.length = args.scopeLen)
    (hbag : HoldsIn args.bagPtr bagL s) (hbag_len : bagL.length = args.bagLen) :
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (subsetBagProg args)) ∧
    (Memory.spec 0).clientState s (subsetBagProg args) = s ∧
    (Memory.spec 0).clientResult s (subsetBagProg args) =
      (if decide (scopeL.toFinset ⊆ bagL.toFinset) then 1 else 0) ∧
    memoryCost (subsetBagProg args) s ≤ args.scopeLen * (args.bagLen + 1) := by
  obtain ⟨hv, hc, -, hr, hst⟩ :=
    framedTriple_iff_realization.mp (subsetBagProg_framed args hscope hscope_len hbag hbag_len)
  exact ⟨hv, hst, hr, hc⟩

/-- Exact-basis Word-RAM realization certificate for `subsetBagProg`. -/
theorem subsetBagProg_realizes :
    Realizes .exact subsetBagProg WordEncoding.encode WordEncoding.encode
      (fun w args _ =>
        Fits w 1 ∧ Fits w (args.scopePtr + args.scopeLen) ∧ Fits w (args.bagPtr + args.bagLen))
      (fun _ _ => 0) := by
  have hstep : Realizes .exact subsetBagStep WordEncoding.encode WordEncoding.encode
      (fun w (((bp, bl), _), _) _ => Fits w 1 ∧ Fits w (bp + bl)) (fun _ _ => 0) := by
    unfold subsetBagStep
    realize [bagMemProg_realizes]
    all_goals first | exact h.1 | exact h.2
  have hfold := realizes_arrayFoldProg (Env := ℕ × ℕ) (Acc := ℕ)
    (pre := fun w ((((bp, bl), scPtr), scLen), _) _ =>
      Fits w 1 ∧ Fits w (scPtr + scLen) ∧ Fits w (bp + bl))
    hstep fun _ _ _ _ _ _ _ ⟨h1, hfit_sc, hfit_bg⟩ =>
      ⟨hfit_sc, fun _ _ => True, trivial, fun _ _ _ _ =>
        ⟨⟨h1, hfit_bg⟩, by
          dsimp only [subsetBagStep]
          rw [StateTransitionSpec.clientState_bind, bagMemProg_state,
            StateTransitionSpec.clientState_pure],
        trivial⟩⟩
  unfold subsetBagProg
  realize [hfold]
  all_goals first | exact h.1 | exact h.2.1 | exact h.2.2

/-! ### Materialized bag erasure (`eraseBagProg`) -/

private def eraseCopyBody (x : ((ℕ × ℕ × ℕ) × ℕ) × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) := do
  let (((target, base, bagPtr), k), (written, skipped)) := x
  let v ← Memory.read (base + k)
  if skipped = 0 ∧ v = target then
    pure (written, 1)
  else do
    Memory.write (bagPtr + written) v
    pure (written + 1, skipped)

private theorem sub_memBag_eq_length_erase {xs : List ℕ} {n target : ℕ} (hlen : xs.length = n) :
    n - (if memBag target xs then 1 else 0) = (xs.erase target).length := by
  subst hlen
  rw [memBag_eq_decide, List.length_erase]
  by_cases hm : target ∈ xs <;> simp [hm]

/-- Allocate and copy a materialized bag with the first occurrence of `args.target` erased. -/
def eraseBagProg (args : BagScanArgs) : Memory.Prog (ℕ × ℕ) := do
  let hasV ← bagMemProg args
  let bagLen := args.len - hasV
  let bagPtr ← Memory.allocDirty bagLen
  let _ ← forRangeFoldProg eraseCopyBody (args.target, args.base, bagPtr) args.len (0, 0)
  pure (bagPtr, bagLen)

/-- Framed-triple specification for `eraseBagProg`: allocates `|(xs.erase args.target)|` words at
`s.frontier`, copies `xs.erase args.target`, and preserves all cells below `s.frontier`. -/
theorem eraseBagProg_framed {w : ℕ} (args : BagScanArgs)
    {xs : List ℕ} {s : Memory.State}
    (hxs : HoldsIn args.base xs s) (hlen : xs.length = args.len)
    (hfit_elems : ∀ u ∈ xs, Fits w u)
    (hfit_fr : Fits w (s.frontier + (xs.erase args.target).length)) :
    let bagLen := (xs.erase args.target).length
    Memory.FramedTriple w s (eraseBagProg args) (3 * args.len + 1) ∅ fun r t =>
      r = (s.frontier, bagLen) ∧ t.frontier = s.frontier + bagLen ∧
      HoldsIn s.frontier (xs.erase args.target) t := by
  intro bagLen
  have hxsf := hxs.1
  have hlen_er : args.len - (if memBag args.target xs then 1 else 0) = bagLen :=
    sub_memBag_eq_length_erase hlen
  have hloop := forRangeFoldProg_framed_triple (s := ⟨s.mem, s.frontier + bagLen⟩)
    (body := eraseCopyBody) (c := 2) (S := Set.Ico s.frontier (s.frontier + bagLen))
    (env := (args.target, args.base, s.frontier)) (n := args.len) (init := (0, 0))
    (Q := fun _ t => t.frontier = s.frontier + bagLen ∧ HoldsIn s.frontier (xs.erase args.target) t)
    (fun k st t => t.frontier = s.frontier + bagLen ∧ ∃ written sk,
      st = (written.length, sk) ∧ (sk = 0 ∨ sk = 1) ∧
      HoldsIn s.frontier written t ∧ written ++
        (if sk = 1 then xs.drop k else (xs.drop k).erase args.target) = xs.erase args.target)
    ⟨rfl, [], 0, rfl, .inl rfl, HoldsIn.nil (by dsimp only; omega), by simp⟩
    (fun k hk st t ⟨htf, written, sk, hst, hsk, hwr, hcat⟩ hmod => by
      subst hst
      have hxk : t.mem (args.base + k) = xs[k] :=
        (hmod.2 _ (by dsimp only; omega) (by region_omega)).trans (hxs.get k (by omega))
      have hfitx : Fits w (t.mem (args.base + k)) := hxk ▸ hfit_elems _ (List.getElem_mem _)
      rw [List.drop_eq_getElem_cons (by omega)] at hcat
      have hstep_cat (hc : ¬(sk = 0 ∧ t.mem (args.base + k) = args.target)) :
          (written ++ [t.mem (args.base + k)]) ++
            (if sk = 1 then xs.drop (k + 1) else (xs.drop (k + 1)).erase args.target) =
          xs.erase args.target := by
        rw [hxk] at hc ⊢
        rcases hsk with rfl | rfl
        · rw [ite_eq_right (by omega), List.erase_cons_tail (by simpa using hc)] at hcat
          simpa using hcat
        · simpa using hcat
      have hlt (hc : ¬(sk = 0 ∧ t.mem (args.base + k) = args.target)) :
          written.length < bagLen := by
        have := congrArg List.length (hstep_cat hc)
        simp only [List.length_append, List.length_cons, List.length_nil] at this
        omega
      unfold eraseCopyBody
      framed_walk
      · rename_i hc
        obtain ⟨rfl, hx⟩ := hc
        exact ⟨htf, written, 1, rfl, .inr rfl, hwr, by simpa [hxk ▸ hx] using hcat⟩
      · rename_i hc
        exact ⟨htf, written ++ [t.mem (args.base + k)], sk, by simp, hsk,
          holdsIn_append_one hwr (by omega), hstep_cat hc⟩)
    fun st t ⟨htf, written, sk, _, _, hwr, hcat⟩ _ => ⟨htf, by
      rw [← hcat, ← hlen, List.drop_length]; split <;> simpa using hwr⟩
  apply Memory.FramedTriple.drop_fresh
  unfold eraseBagProg
  exact Memory.FramedTriple.mono (Memory.FramedTriple.call_eq
    (bagMemProg_framed (w := w) args hxs hlen) (Set.empty_subset _) (by
      dsimp only; rw [hlen_er]
      exact Memory.FramedTriple.allocDirty_bind hfit_fr (Memory.FramedTriple.call (c₂ := 0)
        hloop (by region_omega) fun _ t h _ => Memory.FramedTriple.pure ⟨rfl, h⟩)))
    (by omega) fun _ _ => id

/-- Memory validity, framing, functional correctness, and cost bound for `eraseBagProg`. -/
theorem eraseBagProg_spec {w : ℕ} (args : BagScanArgs)
    {xs : List ℕ} {s : Memory.State}
    (hxs : HoldsIn args.base xs s) (hlen : xs.length = args.len)
    (hfit_elems : ∀ u ∈ xs, Fits w u)
    (hfit_fr : Fits w (s.frontier + (xs.erase args.target).length)) :
    let bagLen := (xs.erase args.target).length
    let s₁ := (Memory.spec 0).clientState s (eraseBagProg args)
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (eraseBagProg args)) ∧
    (Memory.spec 0).clientResult s (eraseBagProg args) = (s.frontier, bagLen) ∧
    s₁.frontier = s.frontier + bagLen ∧
    PreservesBelow s.frontier s s₁ ∧
    HoldsIn s.frontier (xs.erase args.target) s₁ ∧
    memoryCost (eraseBagProg args) s ≤ 3 * args.len + 1 := by
  obtain ⟨hv, hc, hm, hres, hfr, hhold⟩ :=
    framedTriple_iff_realization.mp (eraseBagProg_framed args hxs hlen hfit_elems hfit_fr)
  exact ⟨hv, hres, hfr, ⟨le_rfl, hm.1, fun a ha => hm.2 a ha (Set.notMem_empty a)⟩, hhold, hc⟩

/-- Exact-basis Word-RAM realization certificate for `eraseBagProg`. -/
theorem eraseBagProg_realizes :
    Realizes .exact eraseBagProg WordEncoding.encode WordEncoding.encode
      (fun w args s =>
        Fits w 1 ∧
        ∃ xs,
          HoldsIn args.base xs s ∧
          xs.length = args.len ∧
          args.base + args.len ≤ s.frontier ∧
          (∀ u ∈ xs, Fits w u) ∧
          Fits w (s.frontier + args.len))
      (fun _ _ => 0) := by
  have hbody : Realizes .exact eraseCopyBody WordEncoding.encode WordEncoding.encode
      (fun w (((_, base, bagPtr), k), (wr, _)) _ =>
        Fits w 1 ∧ Fits w (base + k) ∧ Fits w (bagPtr + wr) ∧ Fits w (wr + 1))
      (fun _ _ => 0) := by
    unfold eraseCopyBody
    realize
    all_goals first | exact h.1 | exact h.2.1 | exact h.2.2.1 | exact h.2.2.2
  have hloop := realizes_forRangeFoldProg hbody fun ⟨⟨⟨_, _, _⟩, _⟩, _, _⟩ _ => by
    rw [eraseCopyBody, memoryCost_bind']
    exact Nat.le_add_right 1 _
  unfold eraseBagProg
  realize [bagMemProg_realizes, hloop]
  · exact h.1
  · obtain ⟨_, _, _, _, _, _, hfit_fr⟩ := h
    fits
  · obtain ⟨_, xs, hxs, hlen, _, _, _⟩ := h
    obtain ⟨_, _, hr_bm, _⟩ := bagMemProg_spec (w := w) d hxs hlen
    rw [hr_bm, memBag_eq_decide, ← hlen]
    by_cases hm : d.target ∈ xs
    · simpa only [hm, decide_true, ↓reduceIte] using Nat.succ_le_of_lt (List.length_pos_of_mem hm)
    · simp [hm]
  · obtain ⟨h1, xs, hxs, hlen, hbase_le, _, hfit_fr⟩ := h
    obtain ⟨_, hst_bm, hr_bm, _⟩ := bagMemProg_spec (w := w) d hxs hlen
    rw [hst_bm, hr_bm]
    refine forRangeFoldSafe_of_inv (fun k (st : ℕ × ℕ) _ => st.1 ≤ k) le_rfl
      fun k hk ⟨wr, sk⟩ t hle => by
        dsimp only at hle ⊢
        exact ⟨⟨h1, by fits, by fits, by fits⟩, by
          simp only [eraseCopyBody, clientResult_bind_read]
          split_ifs <;>
            simp only [clientResult_bind_write, StateTransitionSpec.clientResult_pure] <;>
            omega⟩

end Cslib.Algorithms.WordRAM.TreeDecomposition
