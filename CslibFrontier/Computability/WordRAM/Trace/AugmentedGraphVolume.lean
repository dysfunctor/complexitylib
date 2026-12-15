/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.AugmentedPublicGraph
public import CslibFrontier.Computability.WordRAM.Trace.PublicWordBounds
import all CslibFrontier.Computability.WordRAM.Trace.AugmentedPublicGraph
import all CslibFrontier.Computability.WordRAM.Trace.PublicGraph
import all CslibFrontier.Computability.WordRAM.Trace.PublicTightSize
import all CslibFrontier.Computability.WordRAM.Trace.EventOutput

/-!
# Processor volume of the augmented public graph

The original and auxiliary clocks each have a local polynomial per live row.
The command initialization and fixed output reads enlarge one memory sorting
schedule. Their bit and gate costs are charged to the same public row count.
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.PublicCount

open Circuits Circuits.Boolean Jobs Jobs.Writer PublicControl RowAdjacency
open OutputBuses PublicBuses PublicWiring PublicClock EventOutput Probe
open Polynomial

private theorem clockPorts_le (r w k t p advice z : ℕ)
    (hz : sizeWidth r w k t p advice ≤ z) :
    clockWidth (rowWidth r k) (w + 1) t + (t * ((r + 2) * 1) + t * outputWidth w + 1) ≤
      (t + 1) * (z ^ 2 + 3 * z + 1) := by
  unfold sizeWidth at hz
  dsimp only at hz
  have hr : r + 2 ≤ z := by omega
  have hw : w + 1 ≤ z := by omega
  have hk : k ≤ z := by omega
  have he : outputWidth w ≤ z := by
    change ((w + 1) + w) + 1 + 3 ≤ z
    omega
  have hrow : rowWidth r k ≤ z ^ 2 := by
    rw [pow_two]
    exact Nat.mul_le_mul hr hk
  calc
    _ = (t + 1) * rowWidth r k + t * (w + 1) + t * (r + 2) + t * outputWidth w + 1 := by
      change (r + 2) * k + t * ((r + 2) * k) + t * (w + 1) +
        (t * ((r + 2) * 1) + t * outputWidth w + 1) = _
      unfold rowWidth
      ring
    _ ≤ (t + 1) * z ^ 2 + (t + 1) * z + (t + 1) * z + (t + 1) * z + (t + 1) :=
      Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
        (Nat.mul_le_mul_left _ hrow) (Nat.mul_le_mul (by omega) hw))
        (Nat.mul_le_mul (by omega) hr)) (Nat.mul_le_mul (by omega) he)) (by omega)
    _ = _ := by ring

private theorem sorter_le (rows a w z : ℕ) (hrows : 1 ≤ rows)
    (hz : 64 * (a + w + Nat.clog 2 rows + 1) ≤ z) :
    (traceCheck (Nat.clog 2 rows) a w).size ≤ rows * (4 * z ^ 3 + 16 * z + 8) := by
  let d := Nat.clog 2 rows
  let v := (traceCheck d a w).size
  have hd : 2 ^ d ≤ 2 * rows := Nat.pow_clog_le_mul (by decide : 1 < 2) (by omega)
  have hD : d ≤ z := by omega
  have hD' : d + 1 ≤ z := by omega
  have hsortCoef : 6 * (a + d) + 6 * (a + d + (a + (w + w) + 1)) + 2 ≤ z := by omega
  have hadjCoef : 12 * (a + w) + 10 ≤ z := by omega
  calc
    v ≤ 8 * v := by omega
    _ ≤ 2 * (d * (d + 1) * 2 ^ d * (6 * (a + d) + 6 * (a + d + (a + (w + w) + 1)) + 2)) +
      8 * (2 ^ d * (12 * (a + w) + 10)) + 8 := eight_mul_size_traceCheck_le d a w
    _ ≤ 2 * (z * z * (2 * rows) * z) + 8 * (2 * rows * z) + rows * 8 :=
      Nat.add_le_add (Nat.add_le_add
        (Nat.mul_le_mul_left 2 (Nat.mul_le_mul
          (Nat.mul_le_mul (Nat.mul_le_mul hD hD') hd) hsortCoef))
        (Nat.mul_le_mul_left 8 (Nat.mul_le_mul hd hadjCoef)))
        (by omega)
    _ = _ := by ring

private theorem writerClock_le_checked (emit : EventOutput.Family) (addr : AddressFamily)
    (sel : SelectFamily) (cmp : RowAdjacency.Family) (family : PublicControl.Family)
    (alu : ExactArithmetic.Family) (r w n t : ℕ) (dst : Fin 23) :
    (writerClock emit addr sel cmp family alu w n t dst).size ≤
      (graphCircuit emit addr sel cmp family alu w (writerInstructions dst) (writerTicks w n t)
        (writerInitial r w n t) []).size := by
  simp only [graphCircuit, writerClock, checkMemory, Circuit.size_comp, Circuit.size_append,
    Circuit.id, Circuit.size_wiring]
  omega

/-- All clocks and readback rows have a common linear row charge. -/
def augmentedRows (w n t instructions advice writerLength : ℕ) : ℕ :=
  (t + instructions + advice + 1) + (writerTicks w n t + writerLength + 1) +
    (t * 3 + writerTicks w n t + StreamPipeline.bitCount w n t) + 1

/-- The auxiliary clock, three command seeds per original tick, and final reads
cost one rows-polynomial in the word width plus one rounded-chunk overhead. -/
theorem augmentedRows_le (w n t instructions advice writerLength : ℕ) :
    augmentedRows w n t instructions advice writerLength ≤
      (34 * w + 114) * t + 11 * (n / 8) + instructions + advice + writerLength + 25 := by
  have hb : StreamPipeline.bitCount w n t ≤ 2 * (w + 1) * t + n / 8 := by
    unfold StreamPipeline.bitCount processorCount
    exact Nat.div_mul_le_self _ _
  unfold augmentedRows writerTicks
  nlinarith only [hb]

/-- The common local dimension includes both row widths and all three sorting depths. -/
def augmentedSizeWidth (r w n t pc instructions advice writerLength : ℕ) : ℕ :=
  sizeWidth r w (busWidth r w pc t) t instructions advice +
    sizeWidth 40 w (busWidth 40 w 0 (writerTicks w n t)) (writerTicks w n t) writerLength 0 +
      64 * ((w + 1) + w +
        Nat.clog 2 (t * 3 + writerTicks w n t + StreamPipeline.bitCount w n t) + 1)

/-- The full augmented graph and the live private chunk processors fit a fixed local
polynomial times the actual number of original, writer and readback rows. -/
theorem exists_augmentedAllocation_poly (emit : EventOutput.Family) (addr : AddressFamily)
    (sel : SelectFamily) (cmp : RowAdjacency.Family) (family : PublicControl.Family)
    (alu : ExactArithmetic.Family) :
    ∃ Q : Polynomial ℕ, ∀ {r : ℕ} (w n t : ℕ) (p : List (Instruction .exact r))
      (s : Registers r) (advice : List (Fin (2 ^ ((w + 1) + 1)) × Fin (2 ^ (w + 1))))
      (dst : Fin 23) (h : WriterFits r (w + 1) n t), 24 ≤ n →
      let W := w + 1
      let rows := augmentedRows W n t p.length advice.length (writerInstructions dst).length
      let z := augmentedSizeWidth r W n t s.pc p.length advice.length
        (writerInstructions dst).length
      packedProcessorCount (augmentedGraphCircuit emit addr sel cmp family alu w n t p s advice
        dst h) W n t * n ≤ rows * Q.eval z + 49 * n := by
  obtain ⟨P, hP⟩ := exists_publicSize_poly emit addr sel cmp family alu
  refine ⟨C 141 * (C 2 * P + C 4 * X ^ 3 + C 2 * X ^ 2 + C 22 * X + C 19) + C 30 * X,
    fun {r} w n t p s advice dst h hn => ?_⟩
  intro W rows z
  let u := writerTicks W n t
  let l := (writerInstructions dst).length
  let L := StreamPipeline.bitCount W n t
  let a := t + p.length + advice.length + 1
  let b := u + l + 1
  let c := t * 3 + u + L
  let za := sizeWidth r W (busWidth r W s.pc t) t p.length advice.length
  let zb := sizeWidth 40 W (busWidth 40 W 0 u) u l 0
  have hr : rows = a + b + c + 1 := rfl
  have hz : z = za + zb + 64 * ((W + 1) + W + Nat.clog 2 c + 1) := rfl
  have ha : a ≤ rows := by omega
  have hb : b ≤ rows := by omega
  have hc : c ≤ rows := by omega
  have hpos : 1 ≤ rows := by omega
  have hL : L ≤ rows := by dsimp only [c] at hc; omega
  have hta : t + 1 ≤ rows := by dsimp only [a] at ha; omega
  have htb : u + 1 ≤ rows := by dsimp only [b] at hb; omega
  have hza : za ≤ z := by omega
  have hzb : zb ≤ z := by omega
  have hW : W + 1 ≤ z := by omega
  have hA := (clockPorts_le r W (busWidth r W s.pc t) t p.length advice.length z hza).trans
    (Nat.mul_le_mul_right _ hta)
  have hB := (clockPorts_le 40 W (busWidth 40 W 0 u) u l 0 z hzb).trans
    (Nat.mul_le_mul_right _ htb)
  have hC : (traceCheck (Nat.clog 2 c) (W + 1) W).size ≤
      rows * (4 * z ^ 3 + 16 * z + 8) :=
    (sorter_le c (W + 1) W z (by dsimp [c, u, writerTicks]; omega) (by omega)).trans
      (Nat.mul_le_mul_right _ hc)
  let ca := graphCircuit emit addr sel cmp family alu W p t s advice
  let cb := writerClock emit addr sel cmp family alu W n t dst
  have hca : ca.size ≤ rows * P.eval z :=
    (hP W p t s advice).trans (Nat.mul_le_mul ha (P.monotone_eval hza))
  have hcb : cb.size ≤ rows * P.eval z :=
    (writerClock_le_checked emit addr sel cmp family alu r W n t dst).trans
      ((hP W (writerInstructions dst) u (writerInitial r W n t) []).trans
        (Nat.mul_le_mul hb (P.monotone_eval hzb)))
  let G := augmentedGraphCircuit emit addr sel cmp family alu w n t p s advice dst h
  have hg : G.size = ca.size + cb.size + (traceCheck (Nat.clog 2 c) (W + 1) W).size + 6 :=
    size_augmentedGraphCircuit emit addr sel cmp family alu w n t p s advice dst h
  refine (packedProcessorCount_volume G W n t hn).trans ?_
  have hG : let inA := clockWidth (rowWidth r (busWidth r W s.pc t)) (W + 1) t
      let inB := clockWidth (rowWidth 40 (busWidth 40 W 0 u)) (W + 1) u
      let outA := t * ((r + 2) * 1) + t * outputWidth W + 1
      let outB := u * ((40 + 2) * 1) + u * outputWidth W
      (inA + inB + L) + G.size + (outA + outB + L + 1) ≤
        rows * (2 * P.eval z + 4 * z ^ 3 + 2 * z ^ 2 + 22 * z + 19) := by
    dsimp only
    rw [hg]
    nlinarith only [hA, hB, hca, hcb, hC, hL, hpos]
  refine (Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_left 141 hG)
    (show 30 * (W + 1) * t ≤ rows * (30 * z) from by
      calc
        _ ≤ (30 * z) * rows := Nat.mul_le_mul (Nat.mul_le_mul_left _ hW) (by omega)
        _ = _ := Nat.mul_comm ..)) _).trans_eq ?_
  simp only [eval_add, eval_mul, eval_C, eval_X, eval_pow]
  ring

/-- When all charged rows fit the word width, both clock buses and the
enlarged shared sorter use only a linear function of that width. -/
theorem augmentedSizeWidth_le_word (r w n t pc instructions advice writerLength : ℕ)
    (hr : r ≤ w) (hforty : 40 ≤ w) (hpc : Fits w pc)
    (hrows : Fits w (augmentedRows w n t instructions advice writerLength)) :
    augmentedSizeWidth r w n t pc instructions advice writerLength ≤ 2240 * w := by
  let u := writerTicks w n t
  let L := StreamPipeline.bitCount w n t
  let rows := augmentedRows w n t instructions advice writerLength
  have h : rows = (t + instructions + advice + 1) + (u + writerLength + 1) +
      (t * 3 + u + L) + 1 := rfl
  have ha := sizeWidth_le_word r w pc t instructions advice hr hpc
    (hrows.of_le (show t ≤ rows by omega))
    (hrows.of_le (show instructions ≤ rows by omega))
    (hrows.of_le (show advice ≤ rows by omega))
  have hzero : Fits w 0 := Nat.two_pow_pos _
  have hb := sizeWidth_le_word 40 w 0 u writerLength 0 hforty hzero
    (hrows.of_le (show u ≤ rows by omega))
    (hrows.of_le (show writerLength ≤ rows by omega)) hzero
  have hc : Nat.clog 2 (t * 3 + u + L) ≤ w := by
    apply (Nat.clog_le_iff_le_pow (by decide)).2
    exact (show t * 3 + u + L ≤ rows by omega).trans hrows.le
  change sizeWidth r w (busWidth r w pc t) t instructions advice +
    sizeWidth 40 w (busWidth 40 w 0 u) u writerLength 0 +
    64 * ((w + 1) + w + Nat.clog 2 (t * 3 + u + L) + 1) ≤ _
  omega

/-- The processor allocation has a word-only polynomial factor multiplying the short
public clock, its description, and the one-chunk overhead. -/
theorem exists_augmentedAllocation_word (emit : EventOutput.Family) (addr : AddressFamily)
    (sel : SelectFamily) (cmp : RowAdjacency.Family) (family : PublicControl.Family)
    (alu : ExactArithmetic.Family) :
    ∃ Q : Polynomial ℕ, ∀ {r : ℕ} (w n t : ℕ) (p : List (Instruction .exact r))
      (s : Registers r) (advice : List (Fin (2 ^ ((w + 1) + 1)) × Fin (2 ^ (w + 1))))
      (dst : Fin 23) (h : WriterFits r (w + 1) n t),
      let W := w + 1
      24 ≤ n → r ≤ W → 40 ≤ W → Fits W s.pc →
      Fits W (augmentedRows W n t p.length advice.length (writerInstructions dst).length) →
      packedProcessorCount (augmentedGraphCircuit emit addr sel cmp family alu w n t p s advice
        dst h) W n t * n ≤
        ((34 * W + 114) * t + 11 * (n / 8) + p.length + advice.length +
          (writerInstructions dst).length + 25) * Q.eval W + 49 * n := by
  obtain ⟨P, hP⟩ := exists_augmentedAllocation_poly emit addr sel cmp family alu
  refine ⟨P.comp (C 2240 * X), fun {r} w n t p s advice dst h => ?_⟩
  intro W hn hr hforty hpc hrow
  let l := (writerInstructions dst).length
  have hsize := augmentedSizeWidth_le_word r W n t s.pc p.length advice.length l
    hr hforty hpc hrow
  have hrows := augmentedRows_le W n t p.length advice.length l
  rw [eval_comp, eval_mul, eval_C, eval_X]
  exact (hP w n t p s advice dst h hn).trans
    (Nat.add_le_add_right (Nat.mul_le_mul hrows (P.monotone_eval hsize)) _)

end Cslib.WordRAM.RegisterTrace.Compiler.PublicCount
