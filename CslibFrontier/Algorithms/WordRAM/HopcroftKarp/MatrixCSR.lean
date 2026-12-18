/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.HopcroftKarp.Layout
import CslibFrontier.Algorithms.WordRAM.HopcroftKarp.Internal
import CslibFrontier.Computability.WordRAM.ListArray
import CslibFrontier.Computability.WordRAM.SymbolicExec.ListLoop
import CslibFrontier.Foundations.Data.List.RowMajor

/-!
# Dense and square `0/1`-matrix to CSR conversion for word-RAM Hopcroft–Karp

Converts a row-major `m × r` `0/1` adjacency matrix in word-RAM memory into exact compressed sparse
row (CSR) neighbour arrays (`exactBipAdj`) and initializes the `BaseRegs` workspace pointers in
`O(1 + m + m r)` instructions. Shared by dense Hopcroft–Karp
(`CslibFrontier.Algorithms.WordRAM.HopcroftKarp`) and Dilworth minimum chain cover / maximum
antichain (`CslibFrontier.Algorithms.WordRAM.ChainCover`).

## Main definitions

* `Cslib.Algorithms.WordRAM.HopcroftKarp.buildCSRCode`: scans a row-major `m × r` `0/1` matrix at
  `matBase` into CSR arrays at `bOffReg` and sets up `BaseRegs`.
* `Cslib.Algorithms.WordRAM.HopcroftKarp.matrixSetupCode`: reads header dimensions (`[m, r]` or
  square `[n]`), sets `bOffReg`, and runs `buildCSRCode`.

## Main results

* `Cslib.Algorithms.WordRAM.HopcroftKarp.exec_buildCSRCode`: matrix-to-CSR conversion in
  `O(1 + m + m r)` instructions.
* `Cslib.Algorithms.WordRAM.HopcroftKarp.exec_matrixSetupCode`: shared dense and square poset setup,
  requiring `InputFits w input` and certifying `y.Bounded w`.
-/

public section

namespace Cslib.Algorithms.WordRAM.HopcroftKarp

open Cslib.WordRAM
open Cslib.Algorithms.Lean
open Cslib.Algorithms.Lean.MaxFlow
open Cslib.Algorithms.WordRAM.HopcroftKarp.Reg
open Cslib.Algorithms.WordRAM.HopcroftKarp.Internal

private def buildCSRColBody : Code .standard 34 := ram[
  val ← *qTail;
  qTail ← qTail + one;
  if val = one then [
    addr ← bEdgesReg + rE; *addr ← idx;
    rE ← rE + one
  ] else [ tmp ← zero ];
  idx ← idx + one ]

private def buildCSRRowBody : Code .standard 34 :=
  .seq (ram[ addr ← bOffReg + qHead; *addr ← rE; idx ← #0 ])
    (.seq (.loop (.lt idx rr) buildCSRColBody)
      (ram[ qHead ← qHead + one ]))

/-- Convert a row-major `m × r` `0/1` adjacency matrix stored starting at `matBase` into exact
CSR arrays starting at `bOffReg`, then initialize all `BaseRegs` workspace pointers. -/
def buildCSRCode (matBase : ℕ) : Code .standard 34 :=
  .seq (ram[ bEdgesReg ← bOffReg + rm; bEdgesReg ← bEdgesReg + one;
             rE ← #0; qHead ← #0; qTail ← #matBase ])
    (.seq (.loop (.lt qHead rm) buildCSRRowBody)
      (.seq (ram[ addr ← bOffReg + rm; *addr ← rE ])
        initBaseRegsFromCSR))

/-- The column loop of `buildCSRCode` scans the `r` flags of row `u` from `qTail` on and stores
the neighbours `exactBipAdj G u` from `bEdgesReg + rE` on, leaving memory below unchanged. -/
private theorem exec_buildCSRCol {w m r q e bE : ℕ} (G : Fin m × Fin r → Bool) (u : Fin m)
    (x : Data 34) (hzero : x.regs zero = 0) (hone : x.regs one = 1) (hidx : x.regs idx = 0)
    (hrr : x.regs rr = r) (hq : x.regs qTail = q) (hrE : x.regs rE = e)
    (hbE : x.regs bEdgesReg = bE) (hq_le : q + r ≤ bE + e)
    (hmat : ∀ v : Fin r, x.mem (q + v) = if G (u, v) then 1 else 0)
    (hfit : Fits w (bE + e + r)) :
    ∃ y, ExecWithin w (.loop (.lt idx rr) buildCSRColBody) x y (r * 9 + 2) ∧
      y.regs qTail = q + r ∧ y.regs rE = e + (exactBipAdj G u).length ∧
      Block.HoldsList (bE + e) ((exactBipAdj G u).map Fin.val) y.mem ∧
      ∀ a < bE + e, y.mem a = x.mem a := by
  let pre (t : ℕ) : List (Fin r) := ((List.finRange r).take t).filter fun v => G (u, v)
  have hpre_le (t : ℕ) : (pre t).length ≤ t :=
    (List.length_filter_le _ _).trans (List.length_take_le _ _)
  wram_fold (fun rest z => z.regs idx + rest.length = r ∧ z.regs qTail = q + z.regs idx ∧
      z.regs rE = e + (pre (z.regs idx)).length ∧
      Block.HoldsList (bE + e) ((pre (z.regs idx)).map Fin.val) z.mem ∧
      ∀ a < bE + e, z.mem a = x.mem a)
    over (List.replicate r ()) cost (fun _ => 7)
  case init =>
    rw [hidx]
    exact ⟨by simp, by rw [hq, Nat.add_zero], by rw [hrE]; rfl, Block.holdsList_nil _ _,
      fun _ _ => rfl⟩
  case exit => rintro v m ⟨hk, -⟩; rw [hrr]; omega
  case step =>
    rintro _ as v m ⟨hk, hqv, hrEv, hH, hfr⟩
    have hlt : v idx < r := by omega
    have hpre : pre (v idx + 1) =
        pre (v idx) ++ if G (u, ⟨v idx, hlt⟩) then [⟨v idx, hlt⟩] else [] := by
      simp only [pre, List.take_succ_finRange hlt, List.filter_append]
      split <;> simp_all
    have hcur : m (q + v idx) = if G (u, ⟨v idx, hlt⟩) then 1 else 0 :=
      (hfr _ (by omega)).trans (hmat ⟨v idx, hlt⟩)
    have hpl := hpre_le (v idx)
    refine ⟨by rw [hrr]; omega, ?_⟩
    cases hG : G (u, ⟨v idx, hlt⟩) <;>
      simp only [hG, Bool.false_eq_true, ↓reduceIte, List.append_nil] at hcur hpre
    · wram_exec * [buildCSRColBody, hqv, hcur]
      wram_simp [hpre]
      exact ⟨by omega, by omega, hrEv, hH, hfr⟩
    · wram_exec * [buildCSRColBody, hqv, hrEv, hcur]
      wram_simp [hpre]
      refine ⟨by omega, by omega, by simp; omega, ?_, fun a ha => by wram_simp; exact hfr a ha⟩
      simpa [Nat.add_assoc] using hH.append_one (v idx)
  case post =>
    rintro v m ⟨hk, hqv, hrEv, hH, hfr⟩
    have hfull : pre r = exactBipAdj G u := by
      simp only [pre, exactBipAdj, List.take_of_length_le (List.length_finRange (n := r)).le]
    rw [hk, hfull] at hrEv hH
    exact ⟨by simp, hk ▸ hqv, hrEv, hH, hfr⟩

/-- Conversion to exact CSR and `BaseRegs` setup (`buildCSRCode`) in
`O(1 + m + m r)` instructions. -/
theorem exec_buildCSRCode {w m r matBase bOff : ℕ} (G : Fin m × Fin r → Bool) (x : Data 34)
    (h0 : x.regs zero = 0) (h1 : x.regs one = 1) (h2 : x.regs two = 2)
    (hrm : x.regs rm = m) (hrr : x.regs rr = r) (hbOff : x.regs bOffReg = bOff)
    (hmat_le : matBase + m * r ≤ bOff)
    (hmat : ∀ (u : Fin m) (v : Fin r),
      x.mem (matBase + (u.val * r + v.val)) = if G (u, v) then 1 else 0)
    (hfit : Fits w (bOff + 7 * m + 5 * r + m * r + 8)) :
    let sInst : SparseInstance := ⟨m, r, exactBipAdj G⟩
    ∃ z, ExecWithin w (buildCSRCode matBase) x z (9 * m * r + 8 * m + 25) ∧
      BaseRegs sInst bOff z ∧
      CSRMem sInst bOff z.mem := by
  intro sInst
  have hE_le : sInst.numEdges ≤ m * r := bipAdjSteps_exactBipAdj_le G
  -- The neighbour words of the first `k` rows, stored after the `m + 1` offsets.
  let edges (k : ℕ) : List ℕ :=
    ((List.finRange m).take k).flatMap fun u => (sInst.adj u).map Fin.val
  wram_exec * [buildCSRCode]
  wram_fold (fun rest y => y.regs qHead + rest.length = m ∧
      y.regs qTail = matBase + y.regs qHead * r ∧ y.regs rE = sInst.offset (y.regs qHead) ∧
      Block.HoldsList bOff ((List.range (y.regs qHead)).map sInst.offset) y.mem ∧
      Block.HoldsList (bOff + m + 1) (edges (y.regs qHead)) y.mem ∧
      ∀ a < bOff, y.mem a = x.mem a)
    over (List.replicate m ()) cost (fun _ => 9 * r + 6)
  case init =>
    wram_simp
    exact ⟨by simp, by simp, sInst.offset_zero.symm, Block.holdsList_nil _ _,
      Block.holdsList_nil _ _, fun _ _ => trivial⟩
  case exit => rintro v mem ⟨hk, -⟩; rw [hrm]; omega
  case step =>
    rintro _ as v mem ⟨hk, hqt, hrE', hoff, hed, hfr⟩
    have hlt : v qHead < m := by omega
    have hrow : v qHead * r + r ≤ m * r := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hlt
    have hoff_le := sInst.offset_le_numEdges (v qHead)
    refine ⟨by rw [hrm]; omega, ?_⟩
    wram_exec * [buildCSRRowBody, hrE']
    have hrowMat (c : Fin r) : mem (matBase + v qHead * r + c) =
        if G (⟨v qHead, hlt⟩, c) then 1 else 0 := by
      rw [hfr _ (by have := c.isLt; omega), Nat.add_assoc]; exact hmat ⟨v qHead, hlt⟩ c
    wram_call (exec_buildCSRCol (bE := bOff + m + 1) G ⟨v qHead, hlt⟩ _ ..)
      framed [h0, h1, hrr] with v₁ m₁ ⟨hq₁, hrE₁, hH₁, hfr₁⟩
    wram_exec *
    wram_simp
    simp only [Data.write_mem, Data.set_mem, Data.havoc_mem] at hfr₁
    have hlen : (edges (v qHead)).length = sInst.offset (v qHead) := sInst.length_take_flatEdges _
    have hedges : edges (v qHead + 1) =
        edges (v qHead) ++ (exactBipAdj G ⟨v qHead, hlt⟩).map Fin.val := by
      simp only [edges, List.take_succ_finRange hlt, List.flatMap_append, List.flatMap_cons,
        List.flatMap_nil, List.append_nil]
      rfl
    have hoff' := hoff.append_one (sInst.offset (v qHead))
    rw [List.length_map, List.length_range] at hoff'
    refine ⟨by omega, by rw [hq₁, Nat.succ_mul]; omega, by rw [hrE₁, sInst.offset_succ hlt], ?_,
      ?_, fun a ha => (hfr₁ a (by omega)).trans ?_⟩
    · rw [List.range_succ, List.map_append, List.map_singleton]
      exact hoff'.frame fun a _ h => by
        simp only [List.length_append, List.length_map, List.length_range,
          List.length_singleton] at h
        rw [hfr₁ a (by omega)]
    · rw [hedges]
      refine (hed.frame fun a h1 h2 => ?_).append (hlen ▸ hH₁)
      rw [hfr₁ a (by omega), Function.update_of_ne (by omega)]
    · rw [Function.update_of_ne (by omega)]; exact hfr a ha
  case post =>
    rintro v mem ⟨hk, -, hrE', hoff, hed, hfr⟩
    rw [hk] at hrE' hoff hed
    wram_exec * [hrE']
    have hsm : sInst.m = m := rfl
    have hsr : sInst.r = r := rfl
    have hoffm : sInst.offset m = sInst.numEdges := sInst.offset_m
    wram_call (exec_initBaseRegsFromCSR (bOff := bOff) sInst _ ..)
      framed [h0, h1, h2, hrm, hrr, hbOff, hsm, hsr, hoffm] with v₂ m₂ ⟨hb, rfl⟩
    have hfl : edges m = sInst.flatEdges := by
      simp only [edges, List.take_of_length_le (List.length_finRange (n := m)).le]; rfl
    refine ⟨le_of_eq (by simp only [List.map_replicate, List.sum_replicate, smul_eq_mul]; ring), hb,
      ⟨fun {u} hu => ?_, fun u {i} hi => ?_⟩⟩
    · rcases hu.lt_or_eq with hu | rfl
      · rw [Function.update_of_ne (by omega), hoff.get u (by simpa), List.getElem_map,
          List.getElem_range]
      · rw [Function.update_self, hoffm]
    · have hlt := sInst.offset_add_lt_numEdges u hi
      rw [Function.update_of_ne (by omega),
        hed.get _ (by rw [hfl, sInst.length_flatEdges]; exact hlt)]
      simp only [hfl]
      exact sInst.flatEdges_getElem u hi

/-- Read header dimensions (`m`, and `r` if `isSquare = false` else `r = m`) from input memory,
compute `bOffReg := matBase + m * r` (with `matBase = 2` if `isSquare` else `3`), and convert
the row-major `m × r` `0/1` adjacency matrix starting at `matBase` into exact CSR arrays. -/
def matrixSetupCode (isSquare : Bool) : Code .standard 34 :=
  .seq (ram[ zero ← #0; one ← #1; two ← #2; addr ← #1; rm ← *addr ])
    (.seq (if isSquare then ram[ rr ← rm; val ← rm * rr; bOffReg ← two + val ]
           else ram[ addr ← #2; rr ← *addr; val ← rm * rr;
                     bOffReg ← #3; bOffReg ← bOffReg + val ])
      (buildCSRCode (if isSquare then 2 else 3)))

/-- Shared header-read and matrix-to-CSR conversion for dense (`isSquare = false`, header `[m, r]`)
and square poset (`isSquare = true`, header `[n]`) encodings, requiring `InputFits w input` and
certifying `y.Bounded w`. -/
theorem exec_matrixSetupCode {w m r : ℕ} (isSquare : Bool) (hsq : isSquare = true → m = r)
    (G : Fin m × Fin r → Bool) (input : List ℕ)
    (hin : InputFits w input)
    (hm : (Data.init input : Data 34).mem 1 = m)
    (hr : isSquare = false → (Data.init input : Data 34).mem 2 = r)
    (hmat : ∀ (u : Fin m) (v : Fin r),
      (Data.init input : Data 34).mem ((if isSquare then 2 else 3) + (u.val * r + v.val)) =
        if G (u, v) then 1 else 0)
    (hfit : Fits w ((if isSquare then 2 else 3) + m * r + 7 * m + 5 * r + m * r + 8)) :
    ∃ y, ExecWithin w (matrixSetupCode isSquare) (Data.init input) y
        (9 * m * r + 8 * m + (if isSquare then 33 else 35)) ∧
      y.Bounded w ∧
      BaseRegs ⟨m, r, exactBipAdj G⟩ ((if isSquare then 2 else 3) + m * r) y ∧
      CSRMem ⟨m, r, exactBipAdj G⟩ ((if isSquare then 2 else 3) + m * r) y.mem := by
  refine WP.exists_execWithin (WP.bounded (Data.Bounded.init hin) ?_)
  cases isSquare with
  | true =>
    obtain rfl := hsq rfl
    simp only [matrixSetupCode, ↓reduceIte] at hmat hfit ⊢
    wram_exec * [hm]
    wram_call (exec_buildCSRCode (matBase := 2) (bOff := 2 + m * m) G _ ..) framed
      with v y ⟨hb, hc⟩
    exact fun hbound => ⟨le_rfl, hbound, hb, hc⟩
  | false =>
    simp only [matrixSetupCode, Bool.false_eq_true, ↓reduceIte] at hmat hfit ⊢
    wram_exec * [hm, hr rfl]
    wram_call (exec_buildCSRCode (matBase := 3) (bOff := 3 + m * r) G _ ..) framed
      with v y ⟨hb, hc⟩
    exact fun hbound => ⟨le_rfl, hbound, hb, hc⟩

end Cslib.Algorithms.WordRAM.HopcroftKarp
