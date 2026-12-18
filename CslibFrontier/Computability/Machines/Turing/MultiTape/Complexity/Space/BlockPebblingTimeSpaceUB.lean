/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.BlockComputation.DriverCorrect
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigOLe
public import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds
public import Mathlib.Algebra.Order.Floor.Div
import CslibFrontier.Computability.Complexity.Classes.Space.HopcroftPaulValiant
import CslibFrontier.Computability.Machines.Turing.MultiTape.BlockTrace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Bounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.ListSlice
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.NatSize
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.SpaceInTime
import
  CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.QueryMachine.CallBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.ResourceFacts
import CslibFrontier.Computability.Machines.Turing.MultiTape.Run
import CslibFrontier.Foundations.Data.Nat.Log2
import CslibFrontier.Tactic.Space
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Block-pebbling time-to-space simulation for multi-bit transducers

This module extends the Hopcroft–Paul–Valiant [HopcroftPaulValiant1977] descending-DAG pebbling
simulation from Boolean language recognition to **general multi-bit deterministic multi-tape Turing
machine computations (transducers)** `f : α → β` with arbitrary injective input and output encodings
`encIn : α ↪ List Bool`, `encOut : β ↪ List Bool`, arbitrary per-input clocks `t : α → ℕ` (requiring
neither `(encIn a).length ≤ t a` nor time-constructibility), and arbitrary block-schedule parameters
`P : OuterSearch.Parameters`.

## Mathematical architecture

1. **Parameterized `b`-block configuration-graph pebbling envelope (`blockPebblingGuessSpace`,
   `blockPebblingSpace`):** For any guess-to-block schedule `P : OuterSearch.Parameters`, input
   length `N`, and guess `g` with block width `b = P.blockWidth g` and horizon `q = P.horizon g`,
   `blockPebblingGuessSpace P N g` records the three additive space components of simulating a
   deterministic run by pebbling its `b`-block dependency DAG:
   * `(q + 1) ^ 2` bits for Savitch's midpoint stack on `q + 1` block vertices,
   * `((q + 1) / (Nat.log2 (q + 1) + 1) + 1) * (b + Nat.log2 (q + 1) + 1)` bits for the
     Hopcroft–Paul–Valiant pebble table of `O(q / log₂ q)` active `b`-cell window boundary views,
   * `b + Nat.log2 N + 1` bits for local `b`-step interval replay and input-head tracking.
   At any dyadic Hopcroft–Paul–Valiant schedule (`b = 2 ^ (2 * g.size / 3)`,
   `q = g ⌈/⌉ b`, such as `Cslib.Complexity.hpvParameters`), `blockPebblingSpace_dyadic_le` bounds
   the envelope across all `g ≤ H` (`N ≤ H`) by `512 * (H / (Nat.log2 H + 1)) + 512`, strictly
   `o(H)` (`blockPebblingSpace hpvParameters 8 256 < 256`).
2. **Amortized `O(|w| + t)` output-bit probe & virtual-input streaming `QueryMachine`:** An
   arbitrary source transducer `M : MultiTapeTM k Bool Q` may emit up to `t a` output bits—far
   exceeding an `O(t / log₂ t)` workspace budget. Rather than materializing the output on a work
   tape, we construct a `(k + 1)`-work-tape deterministic bit-probe machine running in linear
   `O(|w| + t)` time via an amortized LSB-first binary borrow counter, and drive any
   `ScheduleSearch.Evaluator`
   (`Turing.MultiTapeTM.ComputableInTimeAndSpace.exists_space_of_evaluator`) through a
   virtual-input `QueryMachine` that keeps `encIn a` strictly on the read-only input tape while
   streaming `encOut (f a)` bit by bit onto the write-only output tape. Instantiating with
   `Cslib.Complexity.hpvEvaluator` yields
   `Turing.MultiTapeTM.ComputableInTimeAndSpace.exists_space_blockPebbling` and
   `Turing.MultiTapeTM.ComputableInTimeAndSpace.exists_space_div_log`.

## Scope

* For Boolean decision problems (`DTIME` / `DSPACE`), `Cslib.Complexity.DTIME_subset_DSPACE_sqrt`
  (in `CslibFrontier/Computability/Complexity/Classes/TimeSpace/Williams.lean`) and
  `Cslib.Complexity.DTIME_subset_DSPACE_sqrt_max`,
  `Cslib.Complexity.DTIME_subset_DSPACE_sqrt_of_eventually_le`, and
  `Cslib.Complexity.DTIME_ssubset_DSPACE_of_sqrt` (in
  `CslibFrontier/Computability/Complexity/Classes/TimeSpace/WilliamsSeparation.lean`) prove strictly
  stronger `O(√(t log₂ t))` language inclusions and separations via packed Tree Evaluation
  ([Williams2025]), while `Cslib.Complexity.DTIME_subset_DSPACE_div_log_via_pebbling` (in
  `CslibFrontier/Computability/Complexity/Classes/Space/HopcroftPaulValiant.lean`) establishes the
  pure-pebbling `DTIME ⊆ DSPACE` decision inclusion under `∀ n, n ≤ t n`.
* By contrast, the theorems here give sublinear-in-time `MultiTapeTM` workspace bounds for
  **multi-bit transducers** `f : α → β` (streaming arbitrarily long outputs up to `t a` onto the
  uncharged write-only output tape): an evaluator-generic reduction (`exists_space_of_evaluator`)
  together with TreeEval-free Hopcroft–Paul–Valiant pebbling instantiations (`exists_space_div_log`,
  `ComputableInTimeAndSpaceOfLength.exists_space_div_log`, `ComputableInO.exists_space_div_log`,
  and output-charged `computableInSpace_div_log_of_length_le`).

## Main definitions

* `Turing.MultiTapeTM.blockPebblingGuessSpace`: per-guess `b`-block configuration-graph pebbling and
  compressed `b`-window space functional.
* `Turing.MultiTapeTM.blockPebblingSpace`: worst-case `b`-block pebbling space envelope across time
  guesses up to horizon `H`.

## Main results

* `Turing.MultiTapeTM.blockPebblingSpace_dyadic_le`: under any dyadic Hopcroft–Paul–Valiant
  schedule (`b(g) = 2 ^ (2 * g.size / 3)`, `q(g) = g ⌈/⌉ b(g)`), `blockPebblingSpace` is bounded
  by `512 * (H / (Nat.log2 H + 1)) + 512` whenever `N ≤ H`.
* `Turing.MultiTapeTM.ComputableInTimeAndSpace.exists_space_of_evaluator`: evaluator-generic
  multi-bit transducer simulation on `MultiTapeTM` for any `ScheduleSearch.Evaluator` family.
* `Turing.MultiTapeTM.ComputableInTimeAndSpace.exists_space_blockPebbling`: general multi-bit
  transducer simulation on `MultiTapeTM` within `O(blockPebblingSpace P |x| (32 * max |x| t + 32))`
  work-tape space for any `P : OuterSearch.Parameters`.
* `Turing.MultiTapeTM.ComputableInTimeAndSpace.exists_space_div_log`: Hopcroft–Paul–Valiant
  transducer simulation on `MultiTapeTM` in `O(max |x| t / (log₂ (max |x| t) + 1) + 1)` work-tape
  space, strictly beating `ComputableInTimeAndSpace.exists_space_linear` whenever `|x| ≤ O(t)` as
  `t → ∞`.
* `Turing.MultiTapeTM.ComputableInTimeAndSpaceOfLength.exists_space_div_log`: length-indexed
  counterpart producing a length-indexed halting clock and `O(max n (t n) / (log₂ (...) + 1) + 1)`
  work-tape space.
* `Turing.MultiTapeTM.ComputableInO.exists_space_div_log`: uncharged asymptotic workspace
  `O(max |x| T / (log₂ (max |x| T) + 1))` for arbitrary multi-bit transducers.
* `Turing.MultiTapeTM.ComputableInTimeAndSpace.computableInSpace_div_log_of_length_le`: charged
  `ComputableInSpaceWithOutput` certificate whenever `|encOut (f a)|` is bounded by the `t / log₂ t`
  budget.

## References

* [J. Hopcroft, W. Paul, L. Valiant, *On time versus space*][HopcroftPaulValiant1977].
* [R. R. Williams, *Simulating Time With Square-Root Space*][Williams2025].
-/

public section

namespace Turing.MultiTapeTM

open Cslib.Complexity

/-! ### 1. `b`-block configuration-graph pebbling space functional and dyadic HPV bounds -/

/-- Per-guess `b`-block configuration-graph pebbling space functional for block schedule
`P : MultiTapePTM.BlockComputation.OuterSearch.Parameters`, input length `N`, and time guess `g`:
combines the `(q + 1) ^ 2` Savitch pebbling-walk stack, the `O((q / log₂ q) * (b + log₂ q))`
Hopcroft–Paul–Valiant table of active `b`-cell block boundary views, and `b + log₂ N + 1` local
interval-replay cells, where `b = P.blockWidth g` and `q = P.horizon g`. -/
@[expose] def blockPebblingGuessSpace
    (P : MultiTapePTM.BlockComputation.OuterSearch.Parameters) (N g : ℕ) : ℕ :=
  let b := P.blockWidth g
  let q := P.horizon g
  (q + 1) ^ 2 +
    ((q + 1) / (Nat.log2 (q + 1) + 1) + 1) * (b + Nat.log2 (q + 1) + 1) +
    b + Nat.log2 N + 1

/-- Worst-case `b`-block configuration-graph pebbling space envelope across all increasing time
guesses `g ≤ H` at input length `N`, plus `Nat.log2 H + 1` bits for the binary guess counter. -/
@[expose] def blockPebblingSpace
    (P : MultiTapePTM.BlockComputation.OuterSearch.Parameters) (N H : ℕ) : ℕ :=
  (Finset.range (H + 1)).sup (blockPebblingGuessSpace P N) + Nat.log2 H + 1

/-- Under any dyadic Hopcroft–Paul–Valiant block schedule (`P.blockWidth g = 2 ^ (2 * g.size / 3)`,
`P.horizon g = g ⌈/⌉ P.blockWidth g`, e.g., `Cslib.Complexity.hpvParameters`), the `b`-block
pebbling space envelope is `O(H / (Nat.log2 H + 1) + 1)` whenever `N ≤ H`. -/
theorem blockPebblingSpace_dyadic_le
    {P : MultiTapePTM.BlockComputation.OuterSearch.Parameters}
    (hB : ∀ g, P.blockWidth g = 2 ^ (2 * g.size / 3))
    (hH : ∀ g, P.horizon g = g ⌈/⌉ P.blockWidth g)
    {N H : ℕ} (hNH : N ≤ H) :
    blockPebblingSpace P N H ≤ 512 * (H / (Nat.log2 H + 1)) + 512 := by
  have hlogH : Nat.log2 H + 1 ≤ 4 * (H / (Nat.log2 H + 1)) + 4 := natLog2_add_one_le_div_log2 H
  have hlogN : Nat.log2 N ≤ Nat.log2 H := Nat.log2_mono_le hNH
  have hsup : (Finset.range (H + 1)).sup (blockPebblingGuessSpace P N) ≤
      350 * (H / (Nat.log2 H + 1)) + 500 := by
    refine Finset.sup_le fun g hg => ?_
    have hgH : g ≤ H := Nat.lt_succ_iff.mp (Finset.mem_range.mp hg)
    have hPb : P.blockWidth g = hpvBlockWidth g := by rw [hB g, hpvBlockWidth_eq]
    have hPq : P.horizon g = hpvHorizon g := by rw [hH g, hPb, hpvHorizon_eq]
    have hb := hpvBlockWidth_le_div_log2 g
    have hq_sq := hpvHorizon_add_one_sq_le_div_log2 g
    have hmix := hpvHorizon_div_log2_mul_blockWidth_le g
    set b := hpvBlockWidth g
    set q := hpvHorizon g
    have hdiv_g : g / (Nat.log2 g + 1) ≤ 2 * (H / (Nat.log2 H + 1)) + 2 := div_log2_le_of_le hgH
    have hlog_q : Nat.log2 (q + 1) + 1 ≤ q + 1 := by
      rw [natLog2_add_one_eq_size (Nat.succ_pos q)]
      exact Nat.size_le_self _
    have hq_le_sq : q + 1 ≤ (q + 1) ^ 2 := by nlinarith only
    have hdiv_mul : ((q + 1) / (Nat.log2 (q + 1) + 1)) * (Nat.log2 (q + 1) + 1) ≤ (q + 1) ^ 2 :=
      (Nat.div_mul_le_self _ _).trans hq_le_sq
    have hexpand : ((q + 1) / (Nat.log2 (q + 1) + 1) + 1) * (b + (Nat.log2 (q + 1) + 1)) =
        ((q + 1) / (Nat.log2 (q + 1) + 1)) * b + b +
          ((q + 1) / (Nat.log2 (q + 1) + 1)) * (Nat.log2 (q + 1) + 1) +
          (Nat.log2 (q + 1) + 1) := by ring
    have hlog_q_sq : Nat.log2 (q + 1) + 1 ≤ (q + 1) ^ 2 := hlog_q.trans hq_le_sq
    simp only [blockPebblingGuessSpace, hPb, hPq]
    rw [show b + Nat.log2 (q + 1) + 1 = b + (Nat.log2 (q + 1) + 1) by omega, hexpand]
    dsimp only [b, q] at *
    omega
  unfold blockPebblingSpace
  omega

/-! ### 2. Amortized `O(|w| + T)` LSB-first binary borrow-decrement bit-probe machine -/

/-- LSB-first canonical binary decrement without trailing zeros (`Nat.bits r ↦ Nat.bits (r - 1)`
for `r ≥ 1`). -/
private def decBits : List Bool → List Bool
  | [] => []
  | true :: [] => []
  | true :: b :: tl => false :: b :: tl
  | false :: tl => true :: decBits tl

/-- Number of leading `false` bits flipped by `decBits` before hitting the first `true`. -/
private def borrowLen : List Bool → ℕ
  | false :: tl => borrowLen tl + 1
  | _ => 0

/-- Potential function governing amortized LSB-first binary borrow decrements. -/
private def bitsPhi (l : List Bool) : ℕ :=
  l.count false + 2 * l.length

private theorem bits_ne_nil_of_pos {r : ℕ} (hr : 1 ≤ r) : Nat.bits r ≠ [] := by
  intro h
  have hsz : r.size = 0 := by rw [← Nat.size_eq_bits_len, h]; rfl
  have hpos : 0 < r.size := Nat.size_pos.mpr hr
  omega

private theorem true_mem_bits_of_pos : ∀ r : ℕ, 1 ≤ r → true ∈ Nat.bits r := by
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro hr
    rcases Nat.even_or_odd' r with ⟨m, rfl | rfl⟩
    · have hm : 1 ≤ m := by omega
      rw [Nat.bit0_bits m (by omega)]
      exact List.mem_cons_of_mem false (ih m (by omega) hm)
    · rw [Nat.bit1_bits m]
      exact List.mem_cons_self

private theorem decBits_bits : ∀ r : ℕ, 1 ≤ r → decBits (Nat.bits r) = Nat.bits (r - 1) := by
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro hr
    rcases Nat.even_or_odd' r with ⟨m, rfl | rfl⟩
    · have hm : 1 ≤ m := by omega
      rw [Nat.bit0_bits m (by omega), decBits, ih m (by omega) hm,
        show 2 * m - 1 = 2 * (m - 1) + 1 by omega, Nat.bit1_bits]
    · rcases Nat.eq_zero_or_pos m with rfl | hm
      · rw [show 2 * 0 + 1 = 1 from rfl, Nat.one_bits, decBits, Nat.sub_self, Nat.zero_bits]
      · rw [Nat.bit1_bits m, Nat.add_sub_cancel, Nat.bit0_bits m hm.ne']
        rcases hb : Nat.bits m with _ | ⟨b, tl⟩
        · exact absurd hb (bits_ne_nil_of_pos hm)
        · rfl

private theorem borrowLen_add_bitsPhi_decBits :
    ∀ l : List Bool, true ∈ l → borrowLen l + bitsPhi (decBits l) ≤ bitsPhi l + 1
  | [], h => absurd h List.not_mem_nil
  | true :: [], _ => by simp [borrowLen, decBits, bitsPhi]
  | true :: b :: tl, _ => by simp [borrowLen, decBits, bitsPhi]; omega
  | false :: tl, h => by
    have htl : true ∈ tl := by
      rcases List.mem_cons.mp h with heq | hmem
      · cases heq
      · exact hmem
    have ih := borrowLen_add_bitsPhi_decBits tl htl
    simp only [borrowLen, decBits, bitsPhi, List.count_cons, beq_self_eq_true, ↓reduceIte,
      Bool.true_beq, Bool.false_eq_true, List.length_cons] at ih ⊢
    omega

private theorem bitsPhi_bits_le (j : ℕ) : bitsPhi (Nat.bits j) ≤ 3 * j.size := by
  have hc : (Nat.bits j).count false ≤ (Nat.bits j).length := List.count_le_length
  rw [← Nat.size_eq_bits_len]
  unfold bitsPhi
  omega

/-- Control states of `bitProbeTM M`, simulating `M` on `frame w ++ (mode :: encNat j)` with an
LSB-first binary borrow counter on work tape `Fin.last k`. -/
private inductive ProbeState (Q : Type) where
  | scanEven
  | scanOdd
  | readMode
  | copyBits (mode : Bool)
  | rewindCtr (mode : Bool)
  | rewindIn (mode : Bool)
  | enterSim (mode : Bool)
  | sim (mode : Bool) (q : Q) (atRightBd : Bool)
  | stepRight (mode : Bool) (q : Q) (needDec : Bool)
  | stepLeft (mode : Bool) (q : Q) (needDec : Bool)
  | decScan (mode : Bool) (q : Q) (atRightBd : Bool)
  | decPeek (mode : Bool) (q : Q) (atRightBd : Bool)
  | decWrite (mode : Bool) (q : Q) (atRightBd : Bool) (val : Option Bool)
  | decBack (mode : Bool) (q : Q) (atRightBd : Bool)
  deriving DecidableEq

private def probeStateEquiv (Q : Type) :
    ((Unit ⊕ Unit ⊕ Unit ⊕ Bool ⊕ Bool ⊕ Bool ⊕ Bool) ⊕
     ((Bool × Q × Bool) ⊕ (Bool × Q × Bool) ⊕ (Bool × Q × Bool) ⊕
      (Bool × Q × Bool) ⊕ (Bool × Q × Bool) ⊕ (Bool × Q × Bool × Option Bool) ⊕
      (Bool × Q × Bool))) ≃ ProbeState Q where
  toFun := fun
    | .inl (.inl ()) => .scanEven
    | .inl (.inr (.inl ())) => .scanOdd
    | .inl (.inr (.inr (.inl ()))) => .readMode
    | .inl (.inr (.inr (.inr (.inl m)))) => .copyBits m
    | .inl (.inr (.inr (.inr (.inr (.inl m))))) => .rewindCtr m
    | .inl (.inr (.inr (.inr (.inr (.inr (.inl m)))))) => .rewindIn m
    | .inl (.inr (.inr (.inr (.inr (.inr (.inr m)))))) => .enterSim m
    | .inr (.inl (m, q, b)) => .sim m q b
    | .inr (.inr (.inl (m, q, d))) => .stepRight m q d
    | .inr (.inr (.inr (.inl (m, q, d)))) => .stepLeft m q d
    | .inr (.inr (.inr (.inr (.inl (m, q, b))))) => .decScan m q b
    | .inr (.inr (.inr (.inr (.inr (.inl (m, q, b)))))) => .decPeek m q b
    | .inr (.inr (.inr (.inr (.inr (.inr (.inl (m, q, b, v))))))) => .decWrite m q b v
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (m, q, b))))))) => .decBack m q b
  invFun := fun
    | .scanEven => .inl (.inl ())
    | .scanOdd => .inl (.inr (.inl ()))
    | .readMode => .inl (.inr (.inr (.inl ())))
    | .copyBits m => .inl (.inr (.inr (.inr (.inl m))))
    | .rewindCtr m => .inl (.inr (.inr (.inr (.inr (.inl m)))))
    | .rewindIn m => .inl (.inr (.inr (.inr (.inr (.inr (.inl m))))))
    | .enterSim m => .inl (.inr (.inr (.inr (.inr (.inr (.inr m))))))
    | .sim m q b => .inr (.inl (m, q, b))
    | .stepRight m q d => .inr (.inr (.inl (m, q, d))
      )
    | .stepLeft m q d => .inr (.inr (.inr (.inl (m, q, d))))
    | .decScan m q b => .inr (.inr (.inr (.inr (.inl (m, q, b)))))
    | .decPeek m q b => .inr (.inr (.inr (.inr (.inr (.inl (m, q, b))))))
    | .decWrite m q b v => .inr (.inr (.inr (.inr (.inr (.inr (.inl (m, q, b, v)))))))
    | .decBack m q b => .inr (.inr (.inr (.inr (.inr (.inr (.inr (m, q, b)))))))
  left_inv := by
    rintro ((_ | _ | _ | _ | _ | _ | _) | (_ | _ | _ | _ | _ | _ | _)) <;> rfl
  right_inv := by intro s; cases s <;> rfl

private instance instFiniteProbeState {Q : Type} [Finite Q] : Finite (ProbeState Q) :=
  Finite.of_equiv _ (probeStateEquiv Q)

/-- Virtual input word presented to `bitProbeTM M`: framed `w` followed by `mode` and binary `j`. -/
private def virtWord (w : List Bool) (mode : Bool) (j : ℕ) : List Bool :=
  delimit w ++ (mode :: encNat j)

private def noopWork (k : ℕ) : Fin (k + 1) → Option (Option Bool) × SignType :=
  fun _ => (none, 0)

private def ctrWork {k : ℕ} (wr : Option (Option Bool)) (mv : SignType) :
    Fin (k + 1) → Option (Option Bool) × SignType :=
  Fin.lastCases (wr, mv) (fun _ => (none, 0))

private def simWork {k : ℕ} (wAct : Fin k → Option (Option Bool) × SignType) :
    Fin (k + 1) → Option (Option Bool) × SignType :=
  Fin.lastCases (none, 0) wAct

private def afterMoveState {Q : Type} (mode : Bool) (q' : Q) (atRightBd : Bool)
    (needDec : Bool) : ProbeState Q :=
  if needDec then .decScan mode q' atRightBd else .sim mode q' atRightBd

/-- Transition function of `bitProbeTM M`. -/
private noncomputable def bitProbeTr {k : ℕ} {Q : Type} (M : MultiTapeTM k Bool Q)
    (st : ProbeState Q) (inp : Option Bool) (work : Fin (k + 1) → Option Bool) :
    Action (k + 1) Bool (ProbeState Q) :=
  match st with
  | .scanEven =>
    match inp with
    | some true => ⟨1, noopWork k, none, some .scanOdd⟩
    | _ => ⟨1, noopWork k, none, some .readMode⟩
  | .scanOdd => ⟨1, noopWork k, none, some .scanEven⟩
  | .readMode =>
    let mode := inp.getD false
    ⟨1, noopWork k, none, some (.copyBits mode)⟩
  | .copyBits mode =>
    match inp with
    | some b => ⟨1, ctrWork (some (some b)) 1, none, some (.copyBits mode)⟩
    | none => ⟨0, ctrWork none (-1), none, some (.rewindCtr mode)⟩
  | .rewindCtr mode =>
    match work (Fin.last k) with
    | some _ => ⟨0, ctrWork none (-1), none, some (.rewindCtr mode)⟩
    | none => ⟨-1, ctrWork none 1, none, some (.rewindIn mode)⟩
  | .rewindIn mode =>
    match inp with
    | some _ => ⟨-1, noopWork k, none, some (.rewindIn mode)⟩
    | none => ⟨1, noopWork k, none, some (.enterSim mode)⟩
  | .enterSim mode =>
    if inp == some true then
      ⟨1, noopWork k, none, some (.sim mode M.q₀ false)⟩
    else
      ⟨0, noopWork k, none, some (.sim mode M.q₀ true)⟩
  | .sim mode q atRightBd =>
    let mInp := if atRightBd then none else inp
    let mWork : Fin k → Option Bool := fun i => work (Fin.castSucc i)
    let act := M.tr q mInp mWork
    let ctrZero := (work (Fin.last k)).isNone
    match act.output, ctrZero, act.state with
    | some outBit, true, _ =>
      ⟨0, noopWork k, some (if mode then outBit else true), none⟩
    | _, _, none =>
      ⟨0, noopWork k, some false, none⟩
    | _, _, some q' =>
      let needDec := act.output.isSome
      let wUpd := simWork act.workTapes
      if atRightBd then
        match act.inputTape with
        | .neg => ⟨-1, wUpd, none, some (afterMoveState mode q' false needDec)⟩
        | _ => ⟨0, wUpd, none, some (afterMoveState mode q' true needDec)⟩
      else
        match act.inputTape with
        | .zero => ⟨0, wUpd, none, some (afterMoveState mode q' false needDec)⟩
        | .pos => ⟨1, wUpd, none, some (.stepRight mode q' needDec)⟩
        | .neg =>
          if inp.isNone then
            ⟨0, wUpd, none, some (afterMoveState mode q' false needDec)⟩
          else
            ⟨-1, wUpd, none, some (.stepLeft mode q' needDec)⟩
  | .stepRight mode q' needDec =>
    if inp == some true then
      ⟨1, noopWork k, none, some (afterMoveState mode q' false needDec)⟩
    else
      ⟨0, noopWork k, none, some (afterMoveState mode q' true needDec)⟩
  | .stepLeft mode q' needDec =>
    ⟨-1, noopWork k, none, some (afterMoveState mode q' false needDec)⟩
  | .decScan mode q' atRightBd =>
    match work (Fin.last k) with
    | some false => ⟨0, ctrWork (some (some true)) 1, none, some (.decScan mode q' atRightBd)⟩
    | some true => ⟨0, ctrWork none 1, none, some (.decPeek mode q' atRightBd)⟩
    | none => ⟨0, noopWork k, none, some (.sim mode q' atRightBd)⟩
  | .decPeek mode q' atRightBd =>
    match work (Fin.last k) with
    | none => ⟨0, ctrWork none (-1), none, some (.decWrite mode q' atRightBd none)⟩
    | some _ => ⟨0, ctrWork none (-1), none, some (.decWrite mode q' atRightBd (some false))⟩
  | .decWrite mode q' atRightBd val =>
    ⟨0, ctrWork (some val) (-1), none, some (.decBack mode q' atRightBd)⟩
  | .decBack mode q' atRightBd =>
    match work (Fin.last k) with
    | some _ => ⟨0, ctrWork none (-1), none, some (.decBack mode q' atRightBd)⟩
    | none => ⟨0, ctrWork none 1, none, some (.sim mode q' atRightBd)⟩

/-- Deterministic `(k + 1)`-work-tape output-bit probe machine for `M`. -/
private noncomputable def bitProbeTM {k : ℕ} {Q : Type} (M : MultiTapeTM k Bool Q) :
    MultiTapeTM (k + 1) Bool (ProbeState Q) :=
  ofTr .scanEven (bitProbeTr M)

private theorem length_virtWord (w : List Bool) (mode : Bool) (j : ℕ) :
    (virtWord w mode j).length = 2 * w.length + (encNat j).length + 2 := by
  simp only [virtWord, List.length_append, length_delimit, List.length_cons]
  omega

private theorem virtWord_getElem_even {w : List Bool} {mode : Bool} {j p : ℕ}
    (hp : p < w.length) :
    (virtWord w mode j)[2 * p]'(by rw [length_virtWord]; omega) = true := by
  have h1 : 2 * p < (delimit w).length := by rw [length_delimit]; omega
  simp only [virtWord, List.getElem_append_left h1]
  have h2 := getElem?_delimit_two_mul hp
  rw [List.getElem?_eq_getElem h1] at h2
  exact Option.some.inj h2

private theorem virtWord_getElem_odd {w : List Bool} {mode : Bool} {j p : ℕ}
    (hp : p < w.length) :
    (virtWord w mode j)[2 * p + 1]'(by rw [length_virtWord]; omega) = w[p] := by
  have h1 : 2 * p + 1 < (delimit w).length := by rw [length_delimit]; omega
  simp only [virtWord, List.getElem_append_left h1]
  have h2 := getElem?_delimit_two_mul_add_one hp
  rw [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem hp] at h2
  exact Option.some.inj h2

private theorem virtWord_getElem_term (w : List Bool) (mode : Bool) (j : ℕ) :
    (virtWord w mode j)[2 * w.length]'(by rw [length_virtWord]; omega) = false := by
  have h1 : 2 * w.length < (delimit w).length := by rw [length_delimit]; omega
  simp only [virtWord, List.getElem_append_left h1]
  have h2 := getElem?_delimit_two_mul_length w
  rw [List.getElem?_eq_getElem h1] at h2
  exact Option.some.inj h2

private theorem virtWord_getElem_mode (w : List Bool) (mode : Bool) (j : ℕ) :
    (virtWord w mode j)[2 * w.length + 1]'(by rw [length_virtWord]; omega) = mode := by
  have hlen : (delimit w).length = 2 * w.length + 1 := length_delimit w
  simp only [virtWord]
  rw [List.getElem_append_right (by rw [hlen])]
  simp [hlen]

private theorem virtWord_getElem_bit (w : List Bool) (mode : Bool) (j r : ℕ)
    (hr : r < (encNat j).length) :
    (virtWord w mode j)[2 * w.length + 2 + r]'(by rw [length_virtWord]; omega) =
      (encNat j)[r] := by
  have hlen : (delimit w).length = 2 * w.length + 1 := length_delimit w
  simp only [virtWord]
  rw [List.getElem_append_right (by rw [hlen]; omega)]
  have hidx : 2 * w.length + 2 + r - (delimit w).length = r + 1 := by rw [hlen]; omega
  simp only [hidx, List.getElem_cons_succ]

/-- Tape encoding of an LSB-first bit list `l` at cells `0 .. l.length - 1` (`none` elsewhere). -/
private def ctrTapeOf (l : List Bool) (z : ℤ) : Option Bool :=
  if h : 0 ≤ z ∧ z < (l.length : ℤ) then
    some (l[z.toNat]'(by omega))
  else none

private theorem ctrTapeOf_nil : ctrTapeOf [] = fun _ => none := by
  funext z; unfold ctrTapeOf; simp

private theorem ctrTapeOf_neg {l : List Bool} {z : ℤ} (hz : z < 0) :
    ctrTapeOf l z = none := by
  unfold ctrTapeOf; rw [dite_eq_right (by omega)]

private theorem ctrTapeOf_ge {l : List Bool} {z : ℤ} (hz : (l.length : ℤ) ≤ z) :
    ctrTapeOf l z = none := by
  unfold ctrTapeOf; rw [dite_eq_right (by omega)]

private theorem ctrTapeOf_nat {l : List Bool} {i : ℕ} (hi : i < l.length) :
    ctrTapeOf l (i : ℤ) = some l[i] := by
  unfold ctrTapeOf
  rw [dite_eq_left ⟨Int.natCast_nonneg i, by exact_mod_cast hi⟩]
  simp

private theorem update_ctrTapeOf_take (l : List Bool) {r : ℕ} (hr : r < l.length) :
    Function.update (ctrTapeOf (l.take r)) (r : ℤ) (some l[r]) =
      ctrTapeOf (l.take (r + 1)) := by
  funext z
  have hlen_r : (l.take r).length = r := List.length_take_of_le hr.le
  have hlen_r1 : (l.take (r + 1)).length = r + 1 := List.length_take_of_le (by omega)
  by_cases hzr : z = (r : ℤ)
  · subst hzr
    rw [Function.update_self, ctrTapeOf_nat (by rw [hlen_r1]; omega)]
    simp
  · rw [Function.update_of_ne hzr]
    by_cases h0 : 0 ≤ z ∧ z < (r : ℤ)
    · have hzn : z.toNat < r := by omega
      have hzeq : ((z.toNat : ℕ) : ℤ) = z := Int.toNat_of_nonneg h0.1
      rw [← hzeq, ctrTapeOf_nat (by rw [hlen_r]; exact hzn),
        ctrTapeOf_nat (by rw [hlen_r1]; omega)]
      simp [List.getElem_take]
    · have h0' : ¬(0 ≤ z ∧ z < ((r + 1 : ℕ) : ℤ)) := by omega
      unfold ctrTapeOf
      rw [dite_eq_right (by rw [hlen_r]; exact h0),
        dite_eq_right (by rw [hlen_r1]; exact h0')]

private theorem update_ctrTapeOf_cons (pfx tl : List Bool) (old new : Bool) :
    Function.update (ctrTapeOf (pfx ++ old :: tl)) (pfx.length : ℤ) (some new) =
      ctrTapeOf (pfx ++ new :: tl) := by
  funext z
  have hlen1 : (pfx ++ old :: tl).length = pfx.length + 1 + tl.length := by
    simp only [List.length_append, List.length_cons]; omega
  have hlen2 : (pfx ++ new :: tl).length = pfx.length + 1 + tl.length := by
    simp only [List.length_append, List.length_cons]; omega
  by_cases hz : z = (pfx.length : ℤ)
  · subst hz
    rw [Function.update_self, ctrTapeOf_nat (by rw [hlen2]; omega)]
    congr 1
    rw [List.getElem_append_right le_rfl]
    simp
  · rw [Function.update_of_ne hz]
    by_cases hin : 0 ≤ z ∧ z < ((pfx.length + 1 + tl.length : ℕ) : ℤ)
    · have hzn : z.toNat < pfx.length + 1 + tl.length := by omega
      have hzeq : ((z.toNat : ℕ) : ℤ) = z := Int.toNat_of_nonneg hin.1
      rw [← hzeq, ctrTapeOf_nat (by rw [hlen1]; exact hzn),
        ctrTapeOf_nat (by rw [hlen2]; exact hzn)]
      congr 1
      rcases lt_trichotomy z.toNat pfx.length with hlt | heq | hgt
      · rw [List.getElem_append_left hlt, List.getElem_append_left hlt]
      · exact absurd (heq ▸ hzeq.symm) hz
      · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
        obtain ⟨m, hm⟩ : ∃ m, z.toNat - pfx.length = m + 1 := ⟨z.toNat - pfx.length - 1, by omega⟩
        simp [hm]
    · unfold ctrTapeOf
      rw [dite_eq_right (by rw [hlen1]; exact hin),
        dite_eq_right (by rw [hlen2]; exact hin)]

private theorem update_ctrTapeOf_true_prefix (off : ℕ) (tl : List Bool) :
    Function.update (ctrTapeOf (List.replicate off true ++ false :: tl)) (off : ℤ) (some true) =
      ctrTapeOf (List.replicate (off + 1) true ++ tl) := by
  have h := update_ctrTapeOf_cons (List.replicate off true) tl false true
  rw [List.length_replicate, List.replicate_succ', List.append_assoc, List.singleton_append] at *
  exact h

private theorem update_ctrTapeOf_erase_last (off : ℕ) :
    Function.update (ctrTapeOf (List.replicate off true ++ [true])) (off : ℤ) none =
      ctrTapeOf (List.replicate off true) := by
  funext z
  by_cases hz : z = (off : ℤ)
  · subst hz
    rw [Function.update_self]
    exact (ctrTapeOf_ge (by simp only [List.length_replicate]; omega)).symm
  · rw [Function.update_of_ne hz]
    by_cases hin : 0 ≤ z ∧ z < (off : ℤ)
    · have hzn : z.toNat < off := by omega
      have hzeq : ((z.toNat : ℕ) : ℤ) = z := Int.toNat_of_nonneg hin.1
      rw [← hzeq, ctrTapeOf_nat (by simp; omega), ctrTapeOf_nat (by simp [hzn])]
      congr 1
      exact List.getElem_append_left (by simp [hzn])
    · unfold ctrTapeOf
      rw [dite_eq_right (by simp; omega), dite_eq_right (by simp; omega)]

private theorem update_ctrTapeOf_flip_true (off : ℕ) (b : Bool) (tl : List Bool) :
    Function.update (ctrTapeOf (List.replicate off true ++ true :: b :: tl)) (off : ℤ)
        (some false) =
      ctrTapeOf (List.replicate off true ++ false :: b :: tl) := by
  simpa only [List.length_replicate] using
    update_ctrTapeOf_cons (List.replicate off true) (b :: tl) true false

/-- Physical input-head position on `virtWord w mode j` representing `p_M : Fin (w.length + 2)`. -/
private def physInputPos (N : ℕ) (p_M : Fin (N + 2)) : ℕ :=
  if p_M.val = N + 1 then 2 * N + 1 else 2 * p_M.val

private theorem physInputPos_lt {w : List Bool} {mode : Bool} {j : ℕ}
    (p_M : Fin (w.length + 2)) :
    physInputPos w.length p_M < (virtWord w mode j).length + 2 := by
  have := p_M.isLt
  unfold physInputPos
  rw [length_virtWord]
  split_ifs <;> omega

/-- Phase-2 simulation relation between `c_M : Cfg k Bool Q w` (live in state `q`, with
`c_M.output.length ≤ j`) and `c : Cfg (k + 1) Bool (ProbeState Q) (virtWord w mode j)`. -/
private structure ProbeSimRel {k : ℕ} {Q : Type} {w : List Bool} (mode : Bool) (j : ℕ)
    (c_M : Cfg k Bool Q w) (q : Q)
    (c : Cfg (k + 1) Bool (ProbeState Q) (virtWord w mode j)) : Prop where
  mState : c_M.state = some q
  outLen : c_M.output.length ≤ j
  pState : c.state = some (.sim mode q (decide (c_M.inputPos.val = w.length + 1)))
  inPos : c.inputPos = ⟨physInputPos w.length c_M.inputPos, physInputPos_lt c_M.inputPos⟩
  wTapes : ∀ i : Fin k, c.workTapes (Fin.castSucc i) = c_M.workTapes i
  wPos : ∀ i : Fin k, c.workTapePos (Fin.castSucc i) = c_M.workTapePos i
  ctrTape : c.workTapes (Fin.last k) = ctrTapeOf (Nat.bits (j - c_M.output.length))
  ctrPos : c.workTapePos (Fin.last k) = 0
  pOut : c.output = []

private def probeMkCfg {k : ℕ} {Q : Type} {V : List Bool} (st : ProbeState Q)
    (ip : ℕ) (hip : ip < V.length + 2) (ct : ℤ → Option Bool) (cp : ℤ) :
    Cfg (k + 1) Bool (ProbeState Q) V :=
  { state := some st
    inputPos := ⟨ip, hip⟩
    workTapes := Fin.lastCases ct (fun _ _ => none)
    workTapePos := Fin.lastCases cp (fun _ => 0)
    output := [] }

private theorem apply_noopWork {k : ℕ} {Q : Type} {V : List Bool}
    (c : Cfg (k + 1) Bool (ProbeState Q) V) (inMv : SignType) (out : Option Bool)
    (nxt : Option (ProbeState Q)) :
    (Action.mk inMv (noopWork k) out nxt).apply c =
      { c with
        state := nxt
        inputPos := moveInputPos c.inputPos inMv
        output := c.output ++ out.toList } :=
  Cfg.ext rfl rfl (funext fun _ => by simp [Action.apply, noopWork])
    (funext fun _ => by simp [Action.apply, noopWork]) rfl

private theorem apply_ctrWork {k : ℕ} {Q : Type} {V : List Bool}
    (st : Option (ProbeState Q)) (ip : Fin (V.length + 2))
    (ct : ℤ → Option Bool) (wT : Fin k → ℤ → Option Bool)
    (cp : ℤ) (wP : Fin k → ℤ) (inMv : SignType)
    (wr : Option (Option Bool)) (mv : SignType) (nxt : Option (ProbeState Q)) :
    (Action.mk inMv (ctrWork wr mv) none nxt).apply
        { state := st
          inputPos := ip
          workTapes := Fin.lastCases ct wT
          workTapePos := Fin.lastCases cp wP
          output := [] } =
      { state := nxt
        inputPos := moveInputPos ip inMv
        workTapes := Fin.lastCases (wr.elim ct (Function.update ct cp)) wT
        workTapePos := Fin.lastCases (cp + (mv : ℤ)) wP
        output := [] } := by
  refine Cfg.ext rfl rfl (funext fun t => ?_) (funext fun t => ?_) (by simp [Action.apply])
  · refine Fin.lastCases ?_ (fun _ => by simp [Action.apply, ctrWork]) t
    cases wr <;> simp [Action.apply, ctrWork]
  · refine Fin.lastCases (by simp [Action.apply, ctrWork])
      (fun _ => by simp [Action.apply, ctrWork]) t

private theorem moveInputPos_pos_mk {V : List Bool} {ip : ℕ} (hip : ip < V.length + 2)
    (hne : ip ≠ V.length + 1) :
    moveInputPos (⟨ip, hip⟩ : Fin (V.length + 2)) 1 = ⟨ip + 1, by omega⟩ :=
  moveInputPos_pos_of_ne_right ⟨ip, hip⟩ hne

private theorem moveInputPos_neg_mk {V : List Bool} {ip : ℕ} (hip : ip < V.length + 2)
    (hne : ip ≠ 0) :
    moveInputPos (⟨ip, hip⟩ : Fin (V.length + 2)) (-1) = ⟨ip - 1, by omega⟩ :=
  moveInputPos_neg_of_ne_left ⟨ip, hip⟩ (fun h => hne (congrArg Fin.val h))

/-- Phase 1a–1c of `bitProbeTM`: scans `delimit w`, reads `mode`, and copies `encNat j` onto the
counter work tape `Fin.last k`. -/
private theorem bitProbeTM_phase1_copy {k : ℕ} {Q : Type} (M : MultiTapeTM k Bool Q)
    (w : List Bool) (mode : Bool) (j : ℕ) :
    (bitProbeTM M).runFrom (Cfg.init .scanEven (virtWord w mode j))
        (2 * w.length + 2 + (encNat j).length) =
      probeMkCfg (k := k) (Q := Q) (V := virtWord w mode j) (.copyBits mode)
        (2 * w.length + 3 + (encNat j).length) (by rw [length_virtWord]; omega)
        (ctrTapeOf (encNat j)) ((encNat j).length : ℤ) := by
  set V := virtWord w mode j
  set J := (encNat j).length
  have hVlen : V.length = 2 * w.length + J + 2 := length_virtWord w mode j
  let mk (st : ProbeState Q) (ip : ℕ) (hip : ip < V.length + 2) (ct : ℤ → Option Bool) (cp : ℤ) :=
    probeMkCfg (k := k) (Q := Q) (V := V) st ip hip ct cp
  have hscan : ∀ p (hp : p ≤ w.length),
      (bitProbeTM M).runFrom (Cfg.init .scanEven V) (2 * p) =
        mk .scanEven (2 * p + 1) (by omega) (fun _ => none) 0 := by
    intro p hp
    induction p with
    | zero =>
      change Cfg.init (ProbeState.scanEven : ProbeState Q) V = _
      simp only [Cfg.init, mk, probeMkCfg]
      refine Cfg.ext rfl (Fin.ext rfl) (funext fun t => ?_) (funext fun t => ?_) rfl
      · cases t using Fin.lastCases <;> simp
      · cases t using Fin.lastCases <;> simp
    | succ p ih =>
      have hp_lt : p < w.length := by omega
      have h1 : (bitProbeTM M).runFrom (Cfg.init .scanEven V) (2 * p + 1) =
          mk .scanOdd (2 * p + 2) (by omega) (fun _ => none) 0 := by
        rw [runFrom_succ, ih (by omega), step_of_state rfl]
        have hinp : (mk .scanEven (2 * p + 1) (by omega) (fun _ => none) 0).inputSymbol =
            some true := by
          rw [inputSymbolInner (2 * p) (by simp [mk, probeMkCfg]; omega) (by omega)]
          exact congrArg some (virtWord_getElem_even hp_lt)
        rw [bitProbeTM, tr_ofTr, hinp]
        simp only [bitProbeTr, apply_noopWork, mk, probeMkCfg, Option.toList_none, List.append_nil]
        rw [moveInputPos_pos_mk _ (by omega)]
      conv_lhs => rw [show 2 * (p + 1) = (2 * p + 1) + 1 by omega]
      rw [runFrom_succ, h1, step_of_state rfl]
      simp only [bitProbeTM, tr_ofTr, bitProbeTr, apply_noopWork, mk, probeMkCfg,
        Option.toList_none, List.append_nil]
      rw [moveInputPos_pos_mk _ (by omega)]
      exact Cfg.ext rfl (Fin.ext (by dsimp only; omega)) rfl rfl rfl
  have hmode : (bitProbeTM M).runFrom (Cfg.init .scanEven V) (2 * w.length + 2) =
      mk (.copyBits mode) (2 * w.length + 3) (by omega) (ctrTapeOf ((encNat j).take 0)) 0 := by
    have hterm : (bitProbeTM M).runFrom (Cfg.init .scanEven V) (2 * w.length + 1) =
        mk .readMode (2 * w.length + 2) (by omega) (fun _ => none) 0 := by
      rw [runFrom_succ, hscan w.length le_rfl, step_of_state rfl]
      have hinp : (mk .scanEven (2 * w.length + 1) (by omega) (fun _ => none) 0).inputSymbol =
          some false := by
        rw [inputSymbolInner (2 * w.length) (by simp [mk, probeMkCfg]; omega) (by omega)]
        exact congrArg some (virtWord_getElem_term w mode j)
      rw [bitProbeTM, tr_ofTr, hinp]
      simp only [bitProbeTr, apply_noopWork, mk, probeMkCfg, Option.toList_none, List.append_nil]
      rw [moveInputPos_pos_mk _ (by omega)]
    rw [runFrom_succ, hterm, step_of_state rfl]
    have hinp : (mk .readMode (2 * w.length + 2) (by omega) (fun _ => none) 0).inputSymbol =
        some mode := by
      rw [inputSymbolInner (2 * w.length + 1) (by simp [mk, probeMkCfg]; omega) (by omega)]
      exact congrArg some (virtWord_getElem_mode w mode j)
    rw [bitProbeTM, tr_ofTr, hinp]
    simp only [bitProbeTr, Option.getD_some, apply_noopWork, mk, probeMkCfg, Option.toList_none,
      List.append_nil, List.take_zero, ctrTapeOf_nil]
    rw [moveInputPos_pos_mk _ (by omega)]
  have hcopy : ∀ r (hr : r ≤ J),
      (bitProbeTM M).runFrom (Cfg.init .scanEven V) (2 * w.length + 2 + r) =
        mk (.copyBits mode) (2 * w.length + 3 + r) (by omega)
          (ctrTapeOf ((encNat j).take r)) (r : ℤ) := by
    intro r hr
    induction r with
    | zero => simpa using hmode
    | succ r ih =>
      rw [← Nat.add_assoc, runFrom_succ, ih (by omega), step_of_state rfl]
      have hinp : (mk (.copyBits mode) (2 * w.length + 3 + r) (by omega)
          (ctrTapeOf ((encNat j).take r)) (r : ℤ)).inputSymbol = some (encNat j)[r] := by
        rw [inputSymbolInner (2 * w.length + 2 + r) (by simp [mk, probeMkCfg]; omega) (by omega)]
        exact congrArg some (virtWord_getElem_bit w mode j r (by omega))
      rw [bitProbeTM, tr_ofTr, hinp]
      simp only [bitProbeTr, mk, probeMkCfg, apply_ctrWork, Option.elim_some,
        update_ctrTapeOf_take (encNat j) (by omega : r < J)]
      rw [moveInputPos_pos_mk _ (by omega)]
      refine Cfg.ext rfl (Fin.ext (by dsimp only; omega)) rfl (funext fun t => ?_) rfl
      cases t using Fin.lastCases <;> simp
  have hfin := hcopy J le_rfl
  simpa only [List.take_length, V, J, mk] using hfin

/-- Phase 1d–1f of `bitProbeTM`: rewinds counter and input heads and enters `.sim` satisfying
`ProbeSimRel`. -/
private theorem bitProbeTM_phase1 {k : ℕ} {Q : Type} (M : MultiTapeTM k Bool Q)
    (w : List Bool) (mode : Bool) (j : ℕ) :
    ProbeSimRel mode j (Cfg.init M.q₀ w) M.q₀
      ((bitProbeTM M).runFrom (Cfg.init .scanEven (virtWord w mode j))
        (4 * w.length + 3 * (encNat j).length + 8)) := by
  set V := virtWord w mode j
  set J := (encNat j).length
  have hVlen : V.length = 2 * w.length + J + 2 := length_virtWord w mode j
  let mk (st : ProbeState Q) (ip : ℕ) (hip : ip < V.length + 2) (ct : ℤ → Option Bool) (cp : ℤ) :=
    probeMkCfg (k := k) (Q := Q) (V := V) st ip hip ct cp
  have hrew_ctr : ∀ s ≤ J,
      (bitProbeTM M).runFrom (Cfg.init .scanEven V) (2 * w.length + 2 + J + 1 + s) =
        mk (.rewindCtr mode) (2 * w.length + 3 + J) (by omega) (ctrTapeOf (encNat j))
          (((J - s : ℕ) : ℤ) - 1) := by
    intro s hs
    induction s with
    | zero =>
      simp only [Nat.add_zero, Nat.sub_zero]
      rw [runFrom_succ, bitProbeTM_phase1_copy M w mode j]
      change (bitProbeTM M).step (mk (.copyBits mode) (2 * w.length + 3 + J) (by omega)
        (ctrTapeOf (encNat j)) (J : ℤ)) = _
      rw [step_of_state rfl, bitProbeTM, tr_ofTr,
        inputSymbol_eq_none_of_boundary (.inr (by simp only [mk, probeMkCfg]; omega))]
      simp only [bitProbeTr, mk, probeMkCfg, apply_ctrWork, Option.elim_none, moveInputPos_zero,
        SignType.coe_neg, SignType.coe_one, sub_eq_add_neg]
    | succ s ih =>
      rw [← Nat.add_assoc, runFrom_succ, ih (by omega), step_of_state rfl]
      have hwk : (mk (.rewindCtr mode) (2 * w.length + 3 + J) (by omega) (ctrTapeOf (encNat j))
          (((J - s : ℕ) : ℤ) - 1)).workTapeSymbols (Fin.last k) = some (encNat j)[J - s - 1] := by
        simp only [Cfg.workTapeSymbols, mk, probeMkCfg, Fin.lastCases_last,
          show ((J - s : ℕ) : ℤ) - 1 = ((J - s - 1 : ℕ) : ℤ) by omega]
        exact ctrTapeOf_nat (by omega)
      rw [bitProbeTM, tr_ofTr, bitProbeTr, hwk]
      simp only [mk, probeMkCfg, apply_ctrWork, Option.elim_none, moveInputPos_zero,
        SignType.coe_neg, SignType.coe_one]
      refine Cfg.ext rfl rfl rfl (funext fun t => ?_) rfl
      cases t using Fin.lastCases <;> simp
      omega
  have hrew_in : ∀ s (hs : s ≤ 2 * w.length + 2 + J),
      (bitProbeTM M).runFrom (Cfg.init .scanEven V) (2 * w.length + 2 * J + 4 + s) =
        mk (.rewindIn mode) (2 * w.length + 2 + J - s) (by omega) (ctrTapeOf (encNat j)) 0 := by
    intro s hs
    induction s with
    | zero =>
      simp only [Nat.add_zero, Nat.sub_zero]
      rw [show 2 * w.length + 2 * J + 4 = (2 * w.length + 2 + J + 1 + J) + 1 by omega,
        runFrom_succ, hrew_ctr J le_rfl, step_of_state rfl]
      have hwk : (mk (.rewindCtr mode) (2 * w.length + 3 + J) (by omega) (ctrTapeOf (encNat j))
          (((J - J : ℕ) : ℤ) - 1)).workTapeSymbols (Fin.last k) = none := by
        simp only [Cfg.workTapeSymbols, mk, probeMkCfg, Fin.lastCases_last, Nat.sub_self,
          Nat.cast_zero, zero_sub]
        exact ctrTapeOf_neg (by omega)
      rw [bitProbeTM, tr_ofTr, bitProbeTr, hwk]
      simp only [mk, probeMkCfg, apply_ctrWork, Option.elim_none, Nat.sub_self, Nat.cast_zero,
        zero_sub, SignType.coe_one, neg_add_cancel]
      rw [moveInputPos_neg_mk _ (by omega)]
      exact Cfg.ext rfl (Fin.ext (by dsimp only; omega)) rfl rfl rfl
    | succ s ih =>
      have hidx : 2 * w.length + 2 + J - s - 1 < V.length := by omega
      rw [← Nat.add_assoc, runFrom_succ, ih (by omega), step_of_state rfl, bitProbeTM, tr_ofTr,
        inputSymbolInner (2 * w.length + 2 + J - s - 1) (by simp only [mk, probeMkCfg]; omega) hidx]
      simp only [bitProbeTr, apply_noopWork, mk, probeMkCfg, Option.toList_none, List.append_nil]
      rw [moveInputPos_neg_mk _ (by omega)]
      exact Cfg.ext rfl (Fin.ext (by dsimp only; omega)) rfl rfl rfl
  have henter : (bitProbeTM M).runFrom (Cfg.init .scanEven V) (4 * w.length + 3 * J + 7) =
      mk (.enterSim mode) 1 (by omega) (ctrTapeOf (encNat j)) 0 := by
    rw [show 4 * w.length + 3 * J + 7 = (2 * w.length + 2 * J + 4 + (2 * w.length + 2 + J)) + 1
        by omega,
      runFrom_succ, hrew_in (2 * w.length + 2 + J) le_rfl, step_of_state rfl, bitProbeTM, tr_ofTr,
      inputSymbol_eq_none_of_boundary (.inl (by simp [mk, probeMkCfg]))]
    simp only [bitProbeTr, apply_noopWork, mk, probeMkCfg, Option.toList_none, List.append_nil,
      Nat.sub_self]
    rw [moveInputPos_pos_mk _ (by omega)]
  have hfin : (bitProbeTM M).runFrom (Cfg.init .scanEven V) (4 * w.length + 3 * J + 8) =
      mk (.sim mode M.q₀ (decide (w.length = 0))) (if w.length = 0 then 1 else 2)
        (by split_ifs <;> omega) (ctrTapeOf (encNat j)) 0 := by
    rw [show 4 * w.length + 3 * J + 8 = (4 * w.length + 3 * J + 7) + 1 by omega,
      runFrom_succ, henter, step_of_state rfl, bitProbeTM, tr_ofTr,
      inputSymbolInner 0 (by simp [mk, probeMkCfg]) (by omega)]
    rcases Nat.eq_zero_or_pos w.length with hN0 | hNpos
    · have ht := virtWord_getElem_term w mode j
      rw [show V[0]'(by omega) = false by simpa only [V, show 2 * w.length = 0 by omega] using ht]
      simp only [bitProbeTr, hN0, ↓reduceIte, decide_true,
        show (some false == some true) = false from rfl, Bool.false_eq_true, apply_noopWork, mk,
        probeMkCfg, Option.toList_none, List.append_nil, moveInputPos_zero]
    · rw [show V[0]'(by omega) = true by
        simpa [V] using virtWord_getElem_even (mode := mode) (j := j) hNpos]
      simp only [bitProbeTr, hNpos.ne', ↓reduceIte, decide_false, beq_self_eq_true, apply_noopWork,
        mk, probeMkCfg, Option.toList_none, List.append_nil]
      rw [moveInputPos_pos_mk _ (by omega)]
  rw [hfin]
  have hbd : decide ((Cfg.init (k := k) M.q₀ w).inputPos.val = w.length + 1) =
      decide (w.length = 0) := by
    simp [Cfg.init]
  refine ⟨rfl, by simp, by rw [hbd]; rfl, Fin.ext ?_, fun _ => by simp [mk, probeMkCfg, Cfg.init],
    fun _ => by simp [mk, probeMkCfg, Cfg.init], by simp [mk, probeMkCfg, Cfg.init, encNat_apply],
    by simp [mk, probeMkCfg], rfl⟩
  rcases Nat.eq_zero_or_pos w.length with hN0 | hNpos
  · simp [mk, probeMkCfg, physInputPos, Cfg.init, hN0]
  · simp [mk, probeMkCfg, physInputPos, Cfg.init, hNpos.ne']

/-- Subroutine lemma for `decBack`: rewinds `ctrTape` head from `off - 1` back to `0` across
`off` cells holding `some _` and `none` at `-1`, in `off + 1` steps. -/
private theorem bitProbeTM_decBack {k : ℕ} {Q : Type} (M : MultiTapeTM k Bool Q)
    {V : List Bool} (mode : Bool) (q' : Q) (atRightBd : Bool)
    (ip : Fin (V.length + 2)) (wT : Fin k → ℤ → Option Bool) (wP : Fin k → ℤ)
    (l : List Bool) (off : ℕ) (hoff : off ≤ l.length) :
    (bitProbeTM M).runFrom
      ({ state := some (.decBack mode q' atRightBd)
         inputPos := ip
         workTapes := Fin.lastCases (ctrTapeOf l) wT
         workTapePos := Fin.lastCases ((off : ℤ) - 1) wP
         output := [] } : Cfg (k + 1) Bool (ProbeState Q) V) (off + 1) =
      { state := some (.sim mode q' atRightBd)
        inputPos := ip
        workTapes := Fin.lastCases (ctrTapeOf l) wT
        workTapePos := Fin.lastCases 0 wP
        output := [] } := by
  induction off with
  | zero =>
    let c0 : Cfg (k + 1) Bool (ProbeState Q) V :=
      { state := some (.decBack mode q' atRightBd), inputPos := ip,
        workTapes := Fin.lastCases (ctrTapeOf l) wT,
        workTapePos := Fin.lastCases (((0 : ℕ) : ℤ) - 1) wP, output := [] }
    change (bitProbeTM M).runFrom c0 1 = _
    rw [runFrom_one, step_of_state rfl]
    have hwk : c0.workTapeSymbols (Fin.last k) = none := by
      simp only [c0, Cfg.workTapeSymbols, Fin.lastCases_last, Nat.cast_zero, zero_sub]
      exact ctrTapeOf_neg (by omega)
    rw [bitProbeTM, tr_ofTr, bitProbeTr, hwk]
    simp only [c0, apply_ctrWork, Option.elim_none, moveInputPos_zero, Nat.cast_zero, zero_sub,
      SignType.coe_one, neg_add_cancel]
  | succ off ih =>
    let cs : Cfg (k + 1) Bool (ProbeState Q) V :=
      { state := some (.decBack mode q' atRightBd), inputPos := ip,
        workTapes := Fin.lastCases (ctrTapeOf l) wT,
        workTapePos := Fin.lastCases (((off + 1 : ℕ) : ℤ) - 1) wP, output := [] }
    change (bitProbeTM M).runFrom cs (off + 1 + 1) = _
    rw [show off + 1 + 1 = 1 + (off + 1) by omega, runFrom_add, runFrom_one, step_of_state rfl]
    have hwk : cs.workTapeSymbols (Fin.last k) = some l[off] := by
      simp only [cs, Cfg.workTapeSymbols, Fin.lastCases_last]
      rw [show ((off + 1 : ℕ) : ℤ) - 1 = (off : ℤ) by omega]
      exact ctrTapeOf_nat (by omega)
    rw [bitProbeTM, tr_ofTr, bitProbeTr, hwk]
    simp only [cs, apply_ctrWork, Option.elim_none, moveInputPos_zero, SignType.coe_neg,
      SignType.coe_one]
    rw [show (((off + 1 : ℕ) : ℤ) - 1 + -1) = (off : ℤ) - 1 by omega]
    exact ih (by omega)

/-- Subroutine lemma for `decScan`: decrements `List.replicate off true ++ suffix` (`true ∈ suffix`)
starting at head `off` and returns head to `0` in `off + 2 * borrowLen suffix + 4` steps. -/
private theorem bitProbeTM_decScan {k : ℕ} {Q : Type} (M : MultiTapeTM k Bool Q)
    {V : List Bool} (mode : Bool) (q' : Q) (atRightBd : Bool)
    (ip : Fin (V.length + 2)) (wT : Fin k → ℤ → Option Bool) (wP : Fin k → ℤ) :
    ∀ (suffix : List Bool), true ∈ suffix → ∀ (off : ℕ),
      (bitProbeTM M).runFrom
        ({ state := some (.decScan mode q' atRightBd)
           inputPos := ip
           workTapes := Fin.lastCases (ctrTapeOf (List.replicate off true ++ suffix)) wT
           workTapePos := Fin.lastCases (off : ℤ) wP
           output := [] } : Cfg (k + 1) Bool (ProbeState Q) V) (off + 2 * borrowLen suffix + 4) =
        { state := some (.sim mode q' atRightBd)
          inputPos := ip
          workTapes := Fin.lastCases (ctrTapeOf (List.replicate off true ++ decBits suffix)) wT
          workTapePos := Fin.lastCases 0 wP
          output := [] }
  | [], h, _ => absurd h List.not_mem_nil
  | false :: tl, h, off => by
    have htl : true ∈ tl := by
      rcases List.mem_cons.mp h with heq | hm
      · cases heq
      · exact hm
    let c0 : Cfg (k + 1) Bool (ProbeState Q) V :=
      { state := some (.decScan mode q' atRightBd), inputPos := ip,
        workTapes := Fin.lastCases (ctrTapeOf (List.replicate off true ++ false :: tl)) wT,
        workTapePos := Fin.lastCases (off : ℤ) wP, output := [] }
    have hwk : c0.workTapeSymbols (Fin.last k) = some false := by
      simp only [c0, Cfg.workTapeSymbols, Fin.lastCases_last]
      rw [ctrTapeOf_nat (by simp [List.length_append]), List.getElem_append_right (by simp)]
      simp
    change (bitProbeTM M).runFrom c0 _ = _
    rw [show off + 2 * borrowLen (false :: tl) + 4 = 1 + ((off + 1) + 2 * borrowLen tl + 4) by
        simp [borrowLen]; omega,
      runFrom_add, runFrom_one, step_of_state rfl]
    rw [bitProbeTM, tr_ofTr, bitProbeTr, hwk]
    simp only [c0, apply_ctrWork, Option.elim_some, moveInputPos_zero,
      update_ctrTapeOf_true_prefix, SignType.coe_one, ← Nat.cast_add_one]
    exact (bitProbeTM_decScan M mode q' atRightBd ip wT wP tl htl (off + 1)).trans
      (by rw [List.replicate_succ', List.append_assoc]; rfl)
  | true :: rest, _, off => by
    let l₀ := List.replicate off true ++ true :: rest
    let l₁ := List.replicate off true ++ decBits (true :: rest)
    let val : Option Bool := rest.head?.map fun _ => false
    let c1 : Cfg (k + 1) Bool (ProbeState Q) V :=
      { state := some (.decScan mode q' atRightBd), inputPos := ip,
        workTapes := Fin.lastCases (ctrTapeOf l₀) wT, workTapePos := Fin.lastCases (off : ℤ) wP,
        output := [] }
    let c2 : Cfg (k + 1) Bool (ProbeState Q) V :=
      { state := some (.decPeek mode q' atRightBd), inputPos := ip,
        workTapes := Fin.lastCases (ctrTapeOf l₀) wT,
        workTapePos := Fin.lastCases ((off : ℤ) + 1) wP, output := [] }
    have hwk1 : c1.workTapeSymbols (Fin.last k) = some true := by
      simp only [c1, Cfg.workTapeSymbols, Fin.lastCases_last, l₀]
      rw [ctrTapeOf_nat (by simp [List.length_append]), List.getElem_append_right (by simp)]
      simp
    have hwk2 : c2.workTapeSymbols (Fin.last k) = rest.head? := by
      simp only [c2, Cfg.workTapeSymbols, Fin.lastCases_last, l₀, ← Nat.cast_add_one]
      cases rest with
      | nil => exact ctrTapeOf_ge (by simp)
      | cons b tl =>
        rw [ctrTapeOf_nat (by simp [List.length_append]),
          List.getElem_append_right (by simp)]
        simp
    have hupd : Function.update (ctrTapeOf l₀) (off : ℤ) val = ctrTapeOf l₁ := by
      cases rest with
      | nil => simpa [l₀, l₁, val, decBits] using update_ctrTapeOf_erase_last off
      | cons b tl => simpa [l₀, l₁, val, decBits] using update_ctrTapeOf_flip_true off b tl
    have hstep2 : (bitProbeTM M).step c2 =
        { state := some (.decWrite mode q' atRightBd val), inputPos := ip,
          workTapes := Fin.lastCases (ctrTapeOf l₀) wT,
          workTapePos := Fin.lastCases (off : ℤ) wP, output := [] } := by
      rw [step_of_state rfl, bitProbeTM, tr_ofTr, bitProbeTr, hwk2]
      cases rest <;> simp [c2, val, apply_ctrWork]
    change (bitProbeTM M).runFrom c1 _ = _
    rw [show off + 2 * borrowLen (true :: rest) + 4 = 1 + (1 + (1 + (off + 1))) by
        simp [borrowLen]; omega,
      runFrom_add, runFrom_one, step_of_state rfl, bitProbeTM, tr_ofTr, bitProbeTr, hwk1]
    simp only [c1, apply_ctrWork, Option.elim_none, moveInputPos_zero, SignType.coe_one]
    change (bitProbeTM M).runFrom c2 (1 + (1 + (off + 1))) = _
    rw [runFrom_add, runFrom_one, hstep2, runFrom_add, runFrom_one, step_of_state rfl]
    simp only [bitProbeTM, tr_ofTr, bitProbeTr, apply_ctrWork, Option.elim_some, hupd,
      moveInputPos_zero, SignType.coe_neg, SignType.coe_one, ← sub_eq_add_neg]
    exact bitProbeTM_decBack M mode q' atRightBd ip wT wP l₁ off (by simp [l₁])

private theorem probeSimRel_symbols {k : ℕ} {Q : Type} {w : List Bool} {mode : Bool} {j : ℕ}
    {c_M : Cfg k Bool Q w} {q : Q}
    {c : Cfg (k + 1) Bool (ProbeState Q) (virtWord w mode j)}
    (hrel : ProbeSimRel mode j c_M q c) :
    (if decide (c_M.inputPos.val = w.length + 1) then none else c.inputSymbol) =
      c_M.inputSymbol ∧
    (fun i : Fin k => c.workTapeSymbols (Fin.castSucc i)) = c_M.workTapeSymbols := by
  refine ⟨?_, funext fun i => ?_⟩
  · by_cases hright : c_M.inputPos.val = w.length + 1
    · simp only [hright, decide_true, ↓reduceIte]
      exact (inputSymbol_eq_none_of_boundary (.inr hright)).symm
    · simp only [hright, decide_false, Bool.false_eq_true, ↓reduceIte]
      rcases Nat.eq_zero_or_pos c_M.inputPos.val with hp0 | hppos
      · have hc0 : c.inputPos.val = 0 := by
          rw [hrel.inPos]; simp [physInputPos, hp0]
        rw [inputSymbol_eq_none_of_boundary (.inl hc0),
          inputSymbol_eq_none_of_boundary (.inl hp0)]
      · have hp_lt : c_M.inputPos.val - 1 < w.length := by
          have := c_M.inputPos.isLt; omega
        have hcm : c_M.inputSymbol = some w[c_M.inputPos.val - 1] :=
          inputSymbolInner (c_M.inputPos.val - 1) (by omega) hp_lt
        have hidx_odd : 2 * (c_M.inputPos.val - 1) + 1 < (virtWord w mode j).length := by
          rw [length_virtWord]; omega
        have hcp : c.inputSymbol =
            some (GetElem.getElem (virtWord w mode j) (2 * (c_M.inputPos.val - 1) + 1) hidx_odd) :=
          inputSymbolInner (2 * (c_M.inputPos.val - 1) + 1) (by
            have hc_val : c.inputPos.val = 2 * c_M.inputPos.val := by
              rw [hrel.inPos]; simp [physInputPos, hright]
            omega) hidx_odd
        rw [hcp, hcm]
        exact congrArg some (virtWord_getElem_odd hp_lt)
  · simp only [Cfg.workTapeSymbols, hrel.wTapes i, hrel.wPos i]

/-- Transition evaluation of `bitProbeTr` in state `.sim` under `ProbeSimRel`. -/
private theorem bitProbeTr_sim_eq {k : ℕ} {Q : Type} (M : MultiTapeTM k Bool Q)
    {w : List Bool} {mode : Bool} {j : ℕ} {c_M : Cfg k Bool Q w} {q : Q}
    {c : Cfg (k + 1) Bool (ProbeState Q) (virtWord w mode j)}
    (hrel : ProbeSimRel mode j c_M q c) :
    let act := M.tr q c_M.inputSymbol c_M.workTapeSymbols
    bitProbeTr M (.sim mode q (decide (c_M.inputPos.val = w.length + 1)))
      c.inputSymbol c.workTapeSymbols =
      match act.output, (c.workTapeSymbols (Fin.last k)).isNone, act.state with
      | some outBit, true, _ => ⟨0, noopWork k, some (if mode then outBit else true), none⟩
      | _, _, none => ⟨0, noopWork k, some false, none⟩
      | _, _, some q' =>
        let needDec := act.output.isSome
        let wUpd := simWork act.workTapes
        if decide (c_M.inputPos.val = w.length + 1) then
          match act.inputTape with
          | .neg => ⟨-1, wUpd, none, some (afterMoveState mode q' false needDec)⟩
          | _ => ⟨0, wUpd, none, some (afterMoveState mode q' true needDec)⟩
        else
          match act.inputTape with
          | .zero => ⟨0, wUpd, none, some (afterMoveState mode q' false needDec)⟩
          | .pos => ⟨1, wUpd, none, some (.stepRight mode q' needDec)⟩
          | .neg =>
            if c.inputSymbol.isNone then
              ⟨0, wUpd, none, some (afterMoveState mode q' false needDec)⟩
            else
              ⟨-1, wUpd, none, some (.stepLeft mode q' needDec)⟩ := by
  obtain ⟨hInSym, hWkSym⟩ := probeSimRel_symbols hrel
  unfold bitProbeTr
  simp only [hInSym, hWkSym]

/-- Single-step transition of `bitProbeTM M` from a `.sim` configuration matching `c_M` on a live
non-hitting step of `M`. -/
private theorem bitProbeTM_step_sim_live {k : ℕ} {Q : Type} (M : MultiTapeTM k Bool Q)
    {w : List Bool} {mode : Bool} {j : ℕ} {c_M : Cfg k Bool Q w} {q q' : Q}
    {c : Cfg (k + 1) Bool (ProbeState Q) (virtWord w mode j)}
    (hrel : ProbeSimRel mode j c_M q c)
    (hnot_hit : ¬((M.tr q c_M.inputSymbol c_M.workTapeSymbols).output.isSome = true ∧
      (c.workTapeSymbols (Fin.last k)).isNone = true))
    (hq' : (M.tr q c_M.inputSymbol c_M.workTapeSymbols).state = some q') :
    let act := M.tr q c_M.inputSymbol c_M.workTapeSymbols
    let c_M' := act.apply c_M
    let mv_nxt : SignType × ProbeState Q :=
      if decide (c_M.inputPos.val = w.length + 1) then
        match act.inputTape with
        | .neg => (-1, afterMoveState mode q' false act.output.isSome)
        | _ => (0, afterMoveState mode q' true act.output.isSome)
      else
        match act.inputTape with
        | .zero => (0, afterMoveState mode q' false act.output.isSome)
        | .pos => (1, .stepRight mode q' act.output.isSome)
        | .neg =>
          if c.inputSymbol.isNone then (0, afterMoveState mode q' false act.output.isSome)
          else (-1, .stepLeft mode q' act.output.isSome)
    (bitProbeTM M).step c =
      { state := some mv_nxt.2
        inputPos := moveInputPos c.inputPos mv_nxt.1
        workTapes := Fin.lastCases (ctrTapeOf (Nat.bits (j - c_M.output.length))) c_M'.workTapes
        workTapePos := Fin.lastCases 0 c_M'.workTapePos
        output := [] } := by
  intro act c_M' mv_nxt
  have htr : bitProbeTr M (.sim mode q (decide (c_M.inputPos.val = w.length + 1)))
      c.inputSymbol c.workTapeSymbols =
      ⟨mv_nxt.1, simWork act.workTapes, none, some mv_nxt.2⟩ := by
    have h := bitProbeTr_sim_eq M hrel
    dsimp only at h
    rw [h, hq']
    rcases hout : act.output with _ | ob
    · dsimp only [mv_nxt]
      split_ifs <;> cases act.inputTape <;> simp [act, hout]
    · cases hcz : (c.workTapeSymbols (Fin.last k)).isNone
      · dsimp only [mv_nxt]
        split_ifs <;> cases act.inputTape <;> simp [act, hout]
      · exact absurd ⟨by rw [hout]; rfl, hcz⟩ hnot_hit
  rw [step_of_state hrel.pState]
  simp only [bitProbeTM, tr_ofTr, htr, Action.apply, hrel.pOut, Option.toList_none, List.append_nil]
  refine Cfg.ext rfl rfl (funext fun t => ?_) (funext fun t => ?_) rfl
  · refine Fin.lastCases (by simp [simWork, hrel.ctrTape]) (fun i => ?_) t
    simp only [simWork, Fin.lastCases_castSucc, hrel.wTapes i, hrel.wPos i, c_M', Action.apply]
  · refine Fin.lastCases (by simp [simWork, hrel.ctrPos]) (fun i => ?_) t
    simp only [simWork, Fin.lastCases_castSucc, hrel.wPos i, c_M', Action.apply]

private theorem bitProbeTM_move_step {k : ℕ} {Q : Type} (M : MultiTapeTM k Bool Q)
    {w : List Bool} {mode : Bool} {j : ℕ} {c_M : Cfg k Bool Q w} {q q' : Q}
    {c : Cfg (k + 1) Bool (ProbeState Q) (virtWord w mode j)}
    (hrel : ProbeSimRel mode j c_M q c)
    (hnot_hit : ¬((M.tr q c_M.inputSymbol c_M.workTapeSymbols).output.isSome = true ∧
      (c.workTapeSymbols (Fin.last k)).isNone = true))
    (hq' : (M.tr q c_M.inputSymbol c_M.workTapeSymbols).state = some q') :
    let act := M.tr q c_M.inputSymbol c_M.workTapeSymbols
    let c_M' := act.apply c_M
    let tgt : Cfg (k + 1) Bool (ProbeState Q) (virtWord w mode j) :=
      { state := some (afterMoveState mode q' (decide (c_M'.inputPos.val = w.length + 1))
          act.output.isSome)
        inputPos := ⟨physInputPos w.length c_M'.inputPos, physInputPos_lt c_M'.inputPos⟩
        workTapes := Fin.lastCases (ctrTapeOf (Nat.bits (j - c_M.output.length))) c_M'.workTapes
        workTapePos := Fin.lastCases 0 c_M'.workTapePos
        output := [] }
    ∃ d ≤ 2, (bitProbeTM M).runFrom c d = tgt := by
  intro act c_M' tgt
  have hstep := bitProbeTM_step_sim_live M hrel hnot_hit hq'
  have hvlen := length_virtWord w mode j
  dsimp only at hstep
  have hone (inMv : SignType) (bd' : Bool)
      (hs : (bitProbeTM M).step c = { tgt with
        state := some (afterMoveState mode q' bd' act.output.isSome)
        inputPos := moveInputPos c.inputPos inMv })
      (hbd' : decide (c_M'.inputPos.val = w.length + 1) = bd')
      (hip' : (moveInputPos c.inputPos inMv).val = physInputPos w.length c_M'.inputPos) :
      ∃ d ≤ 2, (bitProbeTM M).runFrom c d = tgt := by
    refine ⟨1, by decide, ?_⟩
    rw [runFrom_one, hs]
    exact Cfg.ext (by simp [tgt, hbd']) (Fin.ext hip') rfl rfl rfl
  have htwo (st1 : ProbeState Q) (midPos : Fin ((virtWord w mode j).length + 2))
      (inMv2 : SignType) (bd' : Bool)
      (hs1 : (bitProbeTM M).step c = { tgt with state := some st1, inputPos := midPos })
      (htr2 : bitProbeTr M st1 (Cfg.inputSymbol { tgt with state := some st1, inputPos := midPos })
        (Cfg.workTapeSymbols { tgt with state := some st1, inputPos := midPos }) =
        ⟨inMv2, noopWork k, none, some (afterMoveState mode q' bd' act.output.isSome)⟩)
      (hbd' : decide (c_M'.inputPos.val = w.length + 1) = bd')
      (hip' : (moveInputPos midPos inMv2).val = physInputPos w.length c_M'.inputPos) :
      ∃ d ≤ 2, (bitProbeTM M).runFrom c d = tgt := by
    refine ⟨2, by decide, ?_⟩
    rw [show (2 : ℕ) = 1 + 1 from rfl, runFrom_add, runFrom_one, runFrom_one, hs1,
      step_of_state rfl, bitProbeTM, tr_ofTr, htr2]
    simp only [apply_noopWork, Option.toList_none, List.append_nil]
    exact Cfg.ext (by simp [tgt, hbd']) (Fin.ext hip') rfl rfl rfl
  by_cases hbd : c_M.inputPos.val = w.length + 1
  · have hc_eq : c.inputPos = ⟨2 * w.length + 1, by omega⟩ :=
      Fin.ext (by simp [hrel.inPos, physInputPos, hbd])
    cases hm : act.inputTape with
    | zero | pos =>
      have hm' : c_M'.inputPos.val = w.length + 1 := by
        simp [c_M', Action.apply, hm, show c_M.inputPos = ⟨w.length + 1, by omega⟩ from Fin.ext hbd,
          moveInputPos_rightBoundary]
      exact hone 0 true (by simpa [tgt, c_M', act, hbd, hm] using hstep) (by simp [hm'])
        (by simp [hc_eq, physInputPos, hm'])
    | neg =>
      have hm' : c_M'.inputPos.val = w.length := by
        simp only [c_M', Action.apply, hm,
          moveInputPos_neg_of_ne_left c_M.inputPos (Fin.ne_of_val_ne (show _ ≠ 0 by omega))]
        omega
      refine hone (-1) false (by simpa [tgt, c_M', act, hbd, hm] using hstep) (by simp [hm']) ?_
      rw [hc_eq, moveInputPos_neg_mk _ (by omega)]
      simp [physInputPos, hm']
  · have hp_le := Nat.le_of_lt_succ (lt_of_le_of_ne (Nat.lt_succ_iff.mp c_M.inputPos.isLt) hbd)
    have hc_eq : c.inputPos = ⟨2 * c_M.inputPos.val, by omega⟩ :=
      Fin.ext (by simp [hrel.inPos, physInputPos, hbd])
    cases hm : act.inputTape with
    | zero =>
      exact hone 0 false (by simpa [tgt, c_M', act, hbd, hm] using hstep)
        (by simp [c_M', Action.apply, hm, hbd]) (by simp [c_M', Action.apply, hm, hrel.inPos])
    | neg =>
      rcases Nat.eq_zero_or_pos c_M.inputPos.val with hp0 | hppos
      · have hm' : c_M'.inputPos.val = 0 := by
          simp [c_M', Action.apply, hm, show c_M.inputPos = 0 from Fin.ext hp0,
            moveInputPos_leftBoundary]
        exact hone 0 false (by simpa [tgt, c_M', act, hbd, hm,
            inputSymbol_eq_none_of_boundary (cfg := c) (.inl (by simp [hc_eq, hp0]))]
            using hstep) (by simp [hm']) (by simp [hc_eq, hp0, physInputPos, hm'])
      · have hcsym := inputSymbolInner (cfg := c) (2 * c_M.inputPos.val - 1)
          (by simp only [hc_eq]; omega) (by omega)
        have hm' : c_M'.inputPos.val = c_M.inputPos.val - 1 := by
          simp only [c_M', Action.apply, hm,
            moveInputPos_neg_of_ne_left c_M.inputPos (Fin.ne_of_val_ne (show _ ≠ 0 by omega))]
        simp only [act, hbd, hm, hcsym, decide_false, Bool.false_eq_true, ↓reduceIte,
          Option.isNone_some] at hstep
        rw [hc_eq, moveInputPos_neg_mk _ (by omega)] at hstep
        refine htwo (.stepLeft mode q' act.output.isSome) _ (-1) false
          (by simpa [tgt, c_M', act] using hstep) rfl (decide_eq_false (by omega)) ?_
        rw [moveInputPos_neg_mk _ (by omega)]
        simp only [physInputPos, hm', ite_eq_right (by omega : c_M.inputPos.val - 1 ≠ w.length + 1)]
        omega
    | pos =>
      have hm' : c_M'.inputPos.val = c_M.inputPos.val + 1 := by
        simp only [c_M', Action.apply, hm, moveInputPos_pos_of_ne_right _ hbd]
      simp only [act, hbd, hm, decide_false, Bool.false_eq_true, ↓reduceIte] at hstep
      rw [hc_eq, moveInputPos_pos_mk _ (by omega)] at hstep
      rcases eq_or_lt_of_le hp_le with hp_eq | hp_lt
      · refine htwo (.stepRight mode q' act.output.isSome) _ 0 true
          (by simpa [tgt, c_M', act] using hstep) ?_ (by simp [hm', hp_eq])
          (by simp [hp_eq, physInputPos, hm'])
        rw [inputSymbolInner (2 * w.length) (by simp [hp_eq, Nat.add_comm]) (by omega),
          virtWord_getElem_term]
        rfl
      · refine htwo (.stepRight mode q' act.output.isSome) _ 1 false
          (by simpa [tgt, c_M', act] using hstep) ?_ (decide_eq_false (by omega)) ?_
        · rw [inputSymbolInner (2 * c_M.inputPos.val) (by simp [Nat.add_comm]) (by omega),
            virtWord_getElem_even hp_lt]
          rfl
        · rw [moveInputPos_pos_mk _ (by omega)]
          simp only [physInputPos, hm',
            ite_eq_right (by omega : c_M.inputPos.val + 1 ≠ w.length + 1)]
          omega

/-- Phase-2 inductive simulation with amortized potential fuel
`10 * s + 2 * bitsPhi (Nat.bits rem)`. -/
private theorem bitProbeTM_phase2 {k : ℕ} {Q : Type} (M : MultiTapeTM k Bool Q)
    (w : List Bool) (mode : Bool) (j : ℕ) (s : ℕ) :
    ∀ (c_M : Cfg k Bool Q w) (q : Q)
      (c : Cfg (k + 1) Bool (ProbeState Q) (virtWord w mode j)),
      ProbeSimRel mode j c_M q c →
      (M.runFrom c_M s).Halted →
      let finalOut := (M.runFrom c_M s).output
      let fuel := 10 * s + 2 * bitsPhi (Nat.bits (j - c_M.output.length))
      ((bitProbeTM M).runFrom c fuel).Halted ∧
        ((bitProbeTM M).runFrom c fuel).output =
          [if mode then finalOut.getD j false else decide (j < finalOut.length)] := by
  induction s with
  | zero =>
    exact fun _ q _ hrel hhalt =>
      absurd hhalt (by simp [runFrom, Cfg.Halted, hrel.mState])
  | succ s ih =>
    intro c_M q c hrel hhalt finalOut fuel
    let act := M.tr q c_M.inputSymbol c_M.workTapeSymbols
    have hrun_M : M.runFrom c_M (s + 1) = M.runFrom (act.apply c_M) s := by
      rw [show s + 1 = 1 + s by omega, runFrom_add, runFrom_one, step_of_state hrel.mState]
    have htr_sim := bitProbeTr_sim_eq M hrel
    dsimp only at htr_sim
    have hcz_iff : (c.workTapeSymbols (Fin.last k)).isNone = true ↔ j - c_M.output.length = 0 := by
      simp only [Cfg.workTapeSymbols, hrel.ctrTape, hrel.ctrPos]
      rcases Nat.eq_zero_or_pos (j - c_M.output.length) with h0 | hpos
      · simp [h0, Nat.zero_bits, ctrTapeOf_nil]
      · rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl,
          ctrTapeOf_nat (List.length_pos_of_ne_nil (bits_ne_nil_of_pos hpos))]
        simp [hpos.ne']
    have hhalt_step (b : Bool)
        (htr : bitProbeTr M (.sim mode q (decide (c_M.inputPos.val = w.length + 1)))
          c.inputSymbol c.workTapeSymbols = ⟨0, noopWork k, some b, none⟩) :
        ((bitProbeTM M).runFrom c fuel).Halted ∧ ((bitProbeTM M).runFrom c fuel).output = [b] := by
      have h1 : (bitProbeTM M).step c = { c with state := none, output := [b] } := by
        rw [step_of_state hrel.pState]
        simp only [bitProbeTM, tr_ofTr, htr, apply_noopWork, moveInputPos_zero, hrel.pOut,
          List.nil_append, Option.toList_some]
      rw [(bitProbeTM M).runFrom_eq_of_halt c (τ := 1) (by dsimp only [fuel]; omega)
        (by rw [runFrom_one, h1]), runFrom_one, h1]
      exact ⟨rfl, rfl⟩
    by_cases hhit : act.output.isSome = true ∧ (c.workTapeSymbols (Fin.last k)).isNone = true
    · obtain ⟨outBit, houtBit⟩ := Option.isSome_iff_exists.mp hhit.1
      have hj_eq : c_M.output.length = j :=
        Nat.le_antisymm hrel.outLen (Nat.sub_eq_zero_iff_le.mp (hcz_iff.mp hhit.2))
      obtain ⟨suf, hsuf, -⟩ := M.exists_output_suffix (act.apply c_M) s
      have hfinalOut : finalOut = c_M.output ++ outBit :: suf := by
        simpa [finalOut, hrun_M, Action.apply, houtBit] using hsuf
      have hget : finalOut.getD j false = outBit := by
        rw [List.getD_eq_getElem?_getD, hfinalOut, List.getElem?_append_right (by omega), hj_eq]
        simp
      simpa only [hget, decide_eq_true (by rw [hfinalOut]; simp [hj_eq] : j < finalOut.length)]
        using hhalt_step _ (by rw [htr_sim, houtBit, hhit.2])
    · have hrem_pos_of_out {ob : Bool} (hout : act.output = some ob) :
          1 ≤ j - c_M.output.length :=
        by_contra fun h0 => hhit ⟨by rw [hout]; rfl, hcz_iff.mpr (by omega)⟩
      rcases hq' : act.state with _ | q'
      · have hlen_le : finalOut.length ≤ j := by
          have hfo : finalOut = c_M.output ++ act.output.toList :=
            (congrArg Cfg.output hrun_M).trans (congrArg Cfg.output
              (M.runFrom_eq_of_halt (act.apply c_M) (Nat.zero_le s) hq'))
          rcases hout : act.output with _ | ob
          · simp [hfo, hout, hrel.outLen]
          · have := hrem_pos_of_out hout
            simp [hfo, hout]
            omega
        have hres := hhalt_step false (by
          rw [htr_sim, hq']
          rcases hout : act.output with _ | ob
          · rfl
          · simp [Bool.eq_false_iff.mpr fun h => hhit ⟨by rw [hout]; rfl, h⟩])
        rw [List.getD_eq_default finalOut false hlen_le, decide_eq_false (by omega)]
        exact ⟨hres.1, by cases mode <;> exact hres.2⟩
      · obtain ⟨d, hd_le, hmv⟩ := bitProbeTM_move_step M hrel hhit hq'
        let c_M' := act.apply c_M
        suffices ∃ t, ProbeSimRel mode j c_M' q' ((bitProbeTM M).runFrom c t) ∧
            t + (10 * s + 2 * bitsPhi (Nat.bits (j - c_M'.output.length))) ≤ fuel by
          obtain ⟨t, hrel', ht⟩ := this
          obtain ⟨hhalt_ih, hout_ih⟩ := ih c_M' q' _ hrel' (hrun_M ▸ hhalt)
          rw [(bitProbeTM M).runFrom_eq_of_halt c ht (by rwa [runFrom_add]), runFrom_add]
          exact ⟨hhalt_ih, by simpa only [finalOut, hrun_M] using hout_ih⟩
        rcases hout : act.output with _ | outBit
        · have hout_eq : c_M'.output = c_M.output := by simp [c_M', Action.apply, hout]
          refine ⟨d, ?_, by dsimp only [fuel]; rw [hout_eq]; omega⟩
          rw [hmv]
          exact ⟨hq', hout_eq ▸ hrel.outLen, by simp [afterMoveState, act, hout, c_M'], rfl,
            fun _ => by simp [c_M', act], fun _ => by simp [c_M', act], by simp [hout_eq],
            by simp, rfl⟩
        · have hrem := hrem_pos_of_out hout
          have hlen' : c_M'.output.length = c_M.output.length + 1 := by
            simp [c_M', Action.apply, hout]
          have hsub : j - c_M'.output.length = j - c_M.output.length - 1 := by omega
          have hdec := bitProbeTM_decScan (V := virtWord w mode j) M mode q'
            (decide (c_M'.inputPos.val = w.length + 1))
            ⟨physInputPos w.length c_M'.inputPos, physInputPos_lt c_M'.inputPos⟩
            c_M'.workTapes c_M'.workTapePos (Nat.bits (j - c_M.output.length))
            (true_mem_bits_of_pos _ hrem) 0
          have hphi := borrowLen_add_bitsPhi_decBits (Nat.bits (j - c_M.output.length))
            (true_mem_bits_of_pos _ hrem)
          simp only [List.replicate_zero, List.nil_append, Nat.cast_zero, zero_add,
            decBits_bits _ hrem, ← hsub] at hdec hphi
          refine ⟨d + (2 * borrowLen (Nat.bits (j - c_M.output.length)) + 4), ?_,
            by dsimp only [fuel] at hphi ⊢; omega⟩
          rw [runFrom_add, hmv, show afterMoveState mode q' _ act.output.isSome =
            .decScan mode q' _ from by rw [hout]; rfl, hdec]
          exact ⟨hq', by omega, rfl, rfl, fun _ => by simp, fun _ => by simp, by simp, by simp, rfl⟩

/-- Exact halting time and single-bit output specification of `bitProbeTM M` on `virtWord w mode j`
for every `w`, `mode`, `j`, and source halting time `T`. -/
private def bitProbeClock (N J T : ℕ) : ℕ :=
  4 * N + 9 * J + 10 * T + 8

private theorem bitProbeTM_spec {k : ℕ} {Q : Type} (M : MultiTapeTM k Bool Q)
    {w : List Bool} {T : ℕ} (hhalt : (M.runFrom (Cfg.init M.q₀ w) T).Halted)
    (mode : Bool) (j : ℕ) :
    let V := virtWord w mode j
    let clk := bitProbeClock w.length (encNat j).length T
    ((bitProbeTM M).runFrom (Cfg.init (bitProbeTM M).q₀ V) clk).Halted ∧
      ((bitProbeTM M).runFrom (Cfg.init (bitProbeTM M).q₀ V) clk).output =
        [if mode then ((M.runFrom (Cfg.init M.q₀ w) T).output).getD j false
          else decide (j < ((M.runFrom (Cfg.init M.q₀ w) T).output).length)] := by
  intro V clk
  have hp1 := bitProbeTM_phase1 M w mode j
  have hp2 := bitProbeTM_phase2 M w mode j T (Cfg.init M.q₀ w) M.q₀ _ hp1 hhalt
  dsimp only at hp2
  simp only [Cfg.init, List.length_nil, Nat.sub_zero] at hp2
  set t1 := 4 * w.length + 3 * (encNat j).length + 8
  set fuel := 10 * T + 2 * bitsPhi (Nat.bits j)
  have hphi : bitsPhi (Nat.bits j) ≤ 3 * (encNat j).length := by
    rw [encNat_apply, Nat.size_eq_bits_len]
    exact bitsPhi_bits_le j
  have hle : t1 + fuel ≤ clk := by
    dsimp only [t1, fuel, clk, bitProbeClock]
    omega
  have hhalt12 : ((bitProbeTM M).runFrom (Cfg.init .scanEven V) (t1 + fuel)).Halted := by
    rw [runFrom_add]; exact hp2.1
  have hq0 : (bitProbeTM M).q₀ = .scanEven := rfl
  rw [hq0, (bitProbeTM M).runFrom_eq_of_halt _ hle hhalt12, runFrom_add]
  exact hp2

/-! ### 3. Virtual-input streaming `QueryMachine` transducer and `exists_space_blockPebbling` -/

section StreamingTransducer

open ComputableInSpaceWithOutput
open MultiTapePTM.BlockComputation

/-- Synthesize the virtual bit of `virtWord w mode j` at index `pos` from `(N, mode, j)` and the
physical query result `physBit = w[pos / 2]?` when `N = w.length`. -/
private def virtBit (N : ℕ) (mode : Bool) (j : ℕ) (pos : ℕ) (physBit : Option Bool) :
    Option Bool :=
  if pos < 2 * N then
    if pos % 2 = 0 then some true else physBit
  else if pos = 2 * N then
    some false
  else if pos = 2 * N + 1 then
    some mode
  else
    let idx := pos - (2 * N + 2)
    if idx < j.size then some ((encNat j).getD idx false) else none

private theorem virtBit_eq_getElem? (w : List Bool) (mode : Bool) (j pos : ℕ) :
    virtBit w.length mode j pos (w[pos / 2]?) = (virtWord w mode j)[pos]? := by
  have hVlen := length_virtWord w mode j
  unfold virtBit
  by_cases hlt : pos < 2 * w.length
  · rw [ite_eq_left hlt]
    have hpos_V : pos < (virtWord w mode j).length := by omega
    have hdiv_lt : pos / 2 < w.length := by omega
    by_cases hmod : pos % 2 = 0
    · rw [ite_eq_left hmod, List.getElem?_eq_getElem hpos_V]
      have hpeq : pos = 2 * (pos / 2) := by omega
      simpa only [← hpeq] using (congrArg some (virtWord_getElem_even (mode := mode) (j := j)
        hdiv_lt)).symm
    · rw [ite_eq_right hmod, List.getElem?_eq_getElem hpos_V, List.getElem?_eq_getElem hdiv_lt]
      have hpeq : pos = 2 * (pos / 2) + 1 := by omega
      simpa only [← hpeq] using (congrArg some (virtWord_getElem_odd (mode := mode) (j := j)
        hdiv_lt)).symm
  · rw [ite_eq_right hlt]
    by_cases heq0 : pos = 2 * w.length
    · subst heq0
      rw [ite_eq_left rfl, List.getElem?_eq_getElem (by omega)]
      exact (congrArg some (virtWord_getElem_term w mode j)).symm
    · rw [ite_eq_right heq0]
      by_cases heq1 : pos = 2 * w.length + 1
      · subst heq1
        rw [ite_eq_left rfl, List.getElem?_eq_getElem (by omega)]
        exact (congrArg some (virtWord_getElem_mode w mode j)).symm
      · rw [ite_eq_right heq1]
        set idx := pos - (2 * w.length + 2)
        have hpos_eq : pos = 2 * w.length + 2 + idx := by omega
        have hj_sz : j.size = (encNat j).length := (length_encNat_eq_size j).symm
        by_cases hidx : idx < j.size
        · rw [ite_eq_left hidx]
          have hidx' : idx < (encNat j).length := hj_sz ▸ hidx
          rw [List.getD_eq_getElem _ _ hidx']
          have hpos_V : pos < (virtWord w mode j).length := by omega
          rw [List.getElem?_eq_getElem hpos_V]
          simpa only [← hpos_eq] using
            (congrArg some (virtWord_getElem_bit w mode j idx hidx')).symm
        · rw [ite_eq_right hidx, List.getElem?_eq_none (by omega)]

private abbrev VirtArgs := ℕ × Bool × ℕ

private noncomputable abbrev encVirtArgs : VirtArgs ↪ List Bool :=
  encProd encNat (encProd encBool encNat)

private abbrev VirtCalleeState (E : ScheduleSearch.Evaluator) :=
  VirtArgs × Driver.State E

private noncomputable abbrev encVirtCallee (E : ScheduleSearch.Evaluator) :
    VirtCalleeState E ↪ List Bool :=
  encProd encVirtArgs (Driver.encState E)

private noncomputable def virtCallee (E : ScheduleSearch.Evaluator) (k' : ℕ)
    (P : OuterSearch.Parameters) : QueryMachine (VirtCalleeState E) where
  init := ((0, false, 0), (Driver.machine E k' P).init)
  query := fun (_, inner) => (Driver.machine E k' P).query inner / 2
  next := fun (((N, mode, j), inner), physBit) =>
    let pos := (Driver.machine E k' P).query inner
    ((N, mode, j), (Driver.machine E k' P).next (inner, virtBit N mode j pos physBit))
  emit _ := []
  halted := fun (_, inner) => (Driver.machine E k' P).halted inner
  finish := fun (_, inner) => (Driver.machine E k' P).finish inner

private theorem virtCallee_runFrom (E : ScheduleSearch.Evaluator) (k' : ℕ)
    (P : OuterSearch.Parameters) (w : List Bool) (mode : Bool) (j : ℕ)
    (s : Driver.State E) (t : ℕ) :
    (virtCallee E k' P).runFrom w ((w.length, mode, j), s) t =
      ((w.length, mode, j), (Driver.machine E k' P).runFrom (virtWord w mode j) s t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [QueryMachine.runFrom_succ, ih, QueryMachine.runFrom_succ]
    unfold QueryMachine.step QueryMachine.read
    dsimp only [virtCallee]
    by_cases hh : (Driver.machine E k' P).halted
        ((Driver.machine E k' P).runFrom (virtWord w mode j) s t) = true
    · simp only [hh, ↓reduceIte]
    · have hh' : (Driver.machine E k' P).halted
          ((Driver.machine E k' P).runFrom (virtWord w mode j) s t) = false :=
        Bool.eq_false_iff.mpr hh
      simp only [hh', Bool.false_eq_true, ↓reduceIte]
      rw [virtBit_eq_getElem?]

private theorem virtCallee_query_inSpace (E : ScheduleSearch.Evaluator) (k' : ℕ)
    (P : OuterSearch.Parameters) :
    ComputableInSpaceWithOutput (virtCallee E k' P).query (encVirtCallee E) encNat
      (fun x => (encVirtCallee E x).length) := by
  have _ := (Driver.machine_linearSpace E k' P).query
  space [virtCallee]

private theorem virtCallee_next_inSpace (E : ScheduleSearch.Evaluator) (k' : ℕ)
    (P : OuterSearch.Parameters) :
    ComputableInSpaceWithOutput (virtCallee E k' P).next
      (QueryMachine.encStateRead (encVirtCallee E)) (encVirtCallee E)
      (fun p => (QueryMachine.encStateRead (encVirtCallee E) p).length) := by
  have _ := (Driver.machine_linearSpace E k' P).query
  have _ := (Driver.machine_linearSpace E k' P).next
  have _ := natSize
  have _ : ComputableInSpaceWithOutput (fun p : VirtCalleeState E × Option Bool => encNat p.1.1.2.2)
      (QueryMachine.encStateRead (encVirtCallee E)) encBits
      (fun p => (QueryMachine.encStateRead (encVirtCallee E) p).length) :=
    budget_comp_linear (of_inO (ComputableInOWithOutput.of_eq (encIn := encNat) (encMid := encBits)
      (f := encNat) fun _ => rfl)) (by space)
  dsimp only [virtCallee, virtBit]
  space

private theorem virtCallee_halted_inSpace (E : ScheduleSearch.Evaluator) (k' : ℕ)
    (P : OuterSearch.Parameters) :
    ComputableInSpaceWithOutput (virtCallee E k' P).halted (encVirtCallee E) encBool
      (fun x => (encVirtCallee E x).length) :=
  (budget_comp_linear (Driver.machine_linearSpace E k' P).halted
    (snd encVirtArgs (Driver.encState E))).of_enc_eq fun _ => rfl

private theorem virtCallee_finish_inSpace (E : ScheduleSearch.Evaluator) (k' : ℕ)
    (P : OuterSearch.Parameters) :
    ComputableInSpaceWithOutput (virtCallee E k' P).finish (encVirtCallee E) encBits
      (fun x => (encVirtCallee E x).length) :=
  (budget_comp_linear (Driver.machine_linearSpace E k' P).finish
    (snd encVirtArgs (Driver.encState E))).of_enc_eq fun _ => rfl

/-- Caller state of the bit-streaming loop: `(N, j, phase, bit)` where `phase = 0` checks
`j < out.length`, `phase = 1` fetches `out[j]`, `phase = 2` emits `[bit]` and increments `j`,
and `phase = 3` is halted. -/
private abbrev StreamCaller := ℕ × ℕ × ℕ × Bool

private noncomputable abbrev encStreamCaller : StreamCaller ↪ List Bool :=
  encProd encNat (encProd encNat (encProd encNat encBool))

private def streamCaller : QueryMachine StreamCaller where
  init := (0, 0, 3, false)
  query _ := 0
  next := fun ((N, j, phase, bit), _) =>
    if phase = 2 then (N, j + 1, 0, false) else (N, j, phase, bit)
  emit := fun ((_, _, phase, bit), _) =>
    if phase = 2 then [bit] else []
  halted := fun (_, _, phase, _) => decide (phase = 3)
  finish _ := []

private noncomputable def streamRequest (E : ScheduleSearch.Evaluator) (k' : ℕ)
    (P : OuterSearch.Parameters) : StreamCaller → Option (VirtCalleeState E) :=
  fun (N, j, phase, _) =>
    if phase = 0 then some ((N, false, j), (Driver.machine E k' P).init)
    else if phase = 1 then some ((N, true, j), (Driver.machine E k' P).init)
    else none

private noncomputable def streamResume (E : ScheduleSearch.Evaluator) (k' : ℕ)
    (P : OuterSearch.Parameters) : StreamCaller → VirtCalleeState E → StreamCaller :=
  fun (N, j, phase, _) (_, inner) =>
    let b := ((Driver.machine E k' P).finish inner).headD false
    if phase = 0 then
      if b then (N, j, 1, false) else (N, j, 3, false)
    else
      (N, j, 2, b)

private noncomputable def streamLoop (E : ScheduleSearch.Evaluator) (k' : ℕ)
    (P : OuterSearch.Parameters) :
    QueryMachine (StreamCaller ⊕ (StreamCaller × VirtCalleeState E)) :=
  streamCaller.withCalls (virtCallee E k' P) (streamRequest E k' P) (streamResume E k' P)

private noncomputable abbrev encStreamLoop (E : ScheduleSearch.Evaluator) :
    (StreamCaller ⊕ (StreamCaller × VirtCalleeState E)) ↪ List Bool :=
  QueryMachine.encWithCalls encStreamCaller (encVirtCallee E)

private theorem streamRequest_inSpace (E : ScheduleSearch.Evaluator) (k' : ℕ)
    (P : OuterSearch.Parameters) :
    ComputableInSpaceWithOutput (streamRequest E k' P) encStreamCaller (encOption (encVirtCallee E))
      (fun s => (encStreamCaller s).length) := by
  space [streamRequest]

private theorem streamResume_inSpace (E : ScheduleSearch.Evaluator) (k' : ℕ)
    (P : OuterSearch.Parameters) :
    ComputableInSpaceWithOutput (fun p : StreamCaller × VirtCalleeState E =>
        streamResume E k' P p.1 p.2)
      (encProd encStreamCaller (encVirtCallee E)) encStreamCaller
      (fun p => (encProd encStreamCaller (encVirtCallee E) p).length) := by
  have hfin := budget_comp_linear (virtCallee_finish_inSpace E k' P)
    (snd encStreamCaller (encVirtCallee E))
  have _ : ComputableInSpaceWithOutput
      (fun p : StreamCaller × VirtCalleeState E =>
        ((Driver.machine E k' P).finish p.2.2).headD false)
      (encProd encStreamCaller (encVirtCallee E)) encBool
      (fun p => (encProd encStreamCaller (encVirtCallee E) p).length) :=
    budget_comp_linear (of_inO (.of_linear (ListEncoding.headD false))) hfin
  space [streamResume]

private theorem streamCaller_next_inSpace :
    ComputableInSpaceWithOutput streamCaller.next (QueryMachine.encStateRead encStreamCaller)
      encStreamCaller (fun p => (QueryMachine.encStateRead encStreamCaller p).length) := by
  space [streamCaller]

private theorem streamCaller_emit_inSpace :
    ComputableInSpaceWithOutput streamCaller.emit (QueryMachine.encStateRead encStreamCaller)
      encBits (fun p => (QueryMachine.encStateRead encStreamCaller p).length) := by
  have _ := of_finite (encIn := encBool) (encB := encBits) (fun b : Bool => [b])
  dsimp only [streamCaller]
  space

private theorem streamCaller_halted_inSpace :
    ComputableInSpaceWithOutput streamCaller.halted encStreamCaller encBool
      (fun s => (encStreamCaller s).length) := by
  space [streamCaller]

/-- Complete streaming query-machine driver: scans `w.length` via `InputLength.machine`, then runs
`streamLoop` from `(w.length, 0, 0, false)`. -/
private abbrev StreamDriverState (E : ScheduleSearch.Evaluator) :=
  QueryMachine.InputLength.State ⊕ (StreamCaller ⊕ (StreamCaller × VirtCalleeState E))

private noncomputable abbrev encStreamDriver (E : ScheduleSearch.Evaluator) :
    StreamDriverState E ↪ List Bool :=
  encSum QueryMachine.InputLength.encState (encStreamLoop E)

private noncomputable def streamDriver (E : ScheduleSearch.Evaluator) (k' : ℕ)
    (P : OuterSearch.Parameters) : QueryMachine (StreamDriverState E) where
  init := .inl QueryMachine.InputLength.machine.init
  query := Sum.elim QueryMachine.InputLength.machine.query (streamLoop E k' P).query
  next := fun (st, sym) => st.elim
    (fun scan => if QueryMachine.InputLength.machine.halted scan then
        .inr (.inl (scan.index, 0, 0, false))
      else .inl (QueryMachine.InputLength.machine.next (scan, sym)))
    (fun active => .inr ((streamLoop E k' P).next (active, sym)))
  emit := fun (st, sym) =>
    st.elim (fun _ => []) (fun active => (streamLoop E k' P).emit (active, sym))
  halted := Sum.elim (fun _ => false) (streamLoop E k' P).halted
  finish _ := []

private theorem streamDriver_query_inSpace (E : ScheduleSearch.Evaluator) (k' : ℕ)
    (P : OuterSearch.Parameters) :
    ComputableInSpaceWithOutput (streamDriver E k' P).query (encStreamDriver E) encNat
      (fun a => (encStreamDriver E a).length) :=
  sumElim QueryMachine.InputLength.query_inSpace
    (QueryMachine.withCalls_query_inSpace streamCaller (virtCallee E k' P)
      (streamRequest E k' P) (streamResume E k' P) encStreamCaller (encVirtCallee E)
      (budget_const 0) (virtCallee_query_inSpace E k' P) (streamRequest_inSpace E k' P))

private theorem streamDriver_next_inSpace (E : ScheduleSearch.Evaluator) (k' : ℕ)
    (P : OuterSearch.Parameters) :
    ComputableInSpaceWithOutput (streamDriver E k' P).next
      (QueryMachine.encStateRead (encStreamDriver E)) (encStreamDriver E)
      (fun a => (QueryMachine.encStateRead (encStreamDriver E) a).length) := by
  have _ := QueryMachine.InputLength.next_inSpace
  have _ := QueryMachine.InputLength.halted_inSpace
  have _ : ComputableInSpaceWithOutput QueryMachine.InputLength.State.index _ _ _ :=
    QueryMachine.InputLength.query_inSpace
  have _ := QueryMachine.withCalls_next_inSpace streamCaller (virtCallee E k' P)
    (streamRequest E k' P) (streamResume E k' P) encStreamCaller (encVirtCallee E)
    streamCaller_next_inSpace (virtCallee_next_inSpace E k' P)
    (virtCallee_halted_inSpace E k' P) (streamRequest_inSpace E k' P)
    (streamResume_inSpace E k' P)
  dsimp only [streamDriver]
  refine sumElimFst
    (f := fun p : QueryMachine.InputLength.State × Option Bool =>
      if QueryMachine.InputLength.machine.halted p.1 then
        Sum.inr (Sum.inl (p.1.index, 0, 0, false))
      else Sum.inl (QueryMachine.InputLength.machine.next p))
    (g := fun p => Sum.inr ((streamLoop E k' P).next p)) ?_ ?_
  · space
  · space

private theorem streamDriver_emit_inSpace (E : ScheduleSearch.Evaluator) (k' : ℕ)
    (P : OuterSearch.Parameters) :
    ComputableInSpaceWithOutput (streamDriver E k' P).emit
      (QueryMachine.encStateRead (encStreamDriver E)) encBits
      (fun a => (QueryMachine.encStateRead (encStreamDriver E) a).length) := by
  have hloop_emit := QueryMachine.withCalls_emit_inSpace streamCaller (virtCallee E k' P)
    (streamRequest E k' P) (streamResume E k' P) encStreamCaller (encVirtCallee E)
    streamCaller_emit_inSpace (streamRequest_inSpace E k' P)
  exact sumElimFst (budget_const []) hloop_emit

private theorem streamDriver_halted_inSpace (E : ScheduleSearch.Evaluator) (k' : ℕ)
    (P : OuterSearch.Parameters) :
    ComputableInSpaceWithOutput (streamDriver E k' P).halted (encStreamDriver E) encBool
      (fun a => (encStreamDriver E a).length) :=
  sumElim (budget_const false)
    (QueryMachine.withCalls_halted_inSpace streamCaller (virtCallee E k' P)
      (streamRequest E k' P) (streamResume E k' P) encStreamCaller (encVirtCallee E)
      streamCaller_halted_inSpace)

private theorem streamDriver_finish_inSpace (E : ScheduleSearch.Evaluator) (k' : ℕ)
    (P : OuterSearch.Parameters) :
    ComputableInSpaceWithOutput (streamDriver E k' P).finish (encStreamDriver E) encBits
      (fun a => (encStreamDriver E a).length) :=
  budget_const []

/-- Raw step-emissions accumulated over `t` clocks from `start` (ignoring `halted` guards, used
when all `i < t` are live). -/
private def emitRaw {σ : Type*} (Q : QueryMachine σ) (w : List Bool) (start : σ) (t : ℕ) :
    List Bool :=
  ((List.range t).map fun i => Q.emit (Q.runFrom w start i, Q.read w (Q.runFrom w start i))).flatten

private theorem emitRaw_add {σ : Type*} (Q : QueryMachine σ) (w : List Bool) (start : σ)
    (a b : ℕ) :
    emitRaw Q w start (a + b) =
      emitRaw Q w start a ++ emitRaw Q w (Q.runFrom w start a) b := by
  unfold emitRaw
  rw [List.range_add, List.map_append, List.flatten_append]
  congr 1
  rw [List.map_map]
  refine congrArg List.flatten (List.map_congr_left fun i _ => ?_)
  simp only [Function.comp_apply, Q.runFrom_add w start a i]

private theorem emitRaw_withCalls_call {σ τ : Type} (M_c : QueryMachine σ) (N_c : QueryMachine τ)
    (req : σ → Option τ) (res : σ → τ → σ) (w : List Bool)
    (s : σ) (start : τ) (T : ℕ)
    (hs : M_c.halted s = false) (hreq : req s = some start)
    (hpre : ∀ i < T, N_c.halted (N_c.runFrom w start i) = false) :
    emitRaw (M_c.withCalls N_c req res) w (.inl s) (T + 2) = [] ∧
      ∀ i < T + 2,
        (M_c.withCalls N_c req res).halted
          ((M_c.withCalls N_c req res).runFrom w (.inl s) i) = false := by
  refine ⟨?_, fun i hi => ?_⟩
  · unfold emitRaw
    suffices ∀ i ∈ List.range (T + 2),
        (M_c.withCalls N_c req res).emit
          ((M_c.withCalls N_c req res).runFrom w (.inl s) i,
            (M_c.withCalls N_c req res).read w
              ((M_c.withCalls N_c req res).runFrom w (.inl s) i)) = [] by
      rw [List.map_congr_left this, List.map_const', List.flatten_replicate_nil]
    intro i hi
    have hi_lt : i < T + 2 := List.mem_range.mp hi
    rcases i with _ | i
    · simp [QueryMachine.withCalls, hreq]
    · rw [show i + 1 = 1 + i by omega, QueryMachine.runFrom_add,
        show (M_c.withCalls N_c req res).runFrom w (.inl s) 1 = .inr (s, start) from
          QueryMachine.withCalls_step_call M_c N_c req res w s start hs hreq,
        QueryMachine.withCalls_runFrom_subroutine_prefix M_c N_c req res w s start i
          (fun m hm => hpre m (by omega))]
      rfl
  · rcases i with _ | i
    · exact hs
    · rw [show i + 1 = 1 + i by omega, QueryMachine.runFrom_add,
        show (M_c.withCalls N_c req res).runFrom w (.inl s) 1 = .inr (s, start) from
          QueryMachine.withCalls_step_call M_c N_c req res w s start hs hreq,
        QueryMachine.withCalls_runFrom_subroutine_prefix M_c N_c req res w s start i
          (fun m hm => hpre m (by omega))]
      rfl

private theorem driver_space_le_blockPebblingSpace (k' K : ℕ)
    (P : OuterSearch.Parameters) (N N_virt T_probe H : ℕ)
    (hNvH : N_virt ≤ H) (hmaxH : max (N_virt + 1) T_probe ≤ H) :
    Driver.space k' (hpvAllowance k' K) P N_virt T_probe ≤
      64 * (k' + 2) * ((K + 1) * (4 * ((k' * 3 + 1) * (2 * (k' * 3 + 1) + 10)) + 12)) *
        blockPebblingSpace P N H := by
  let d := k' * 3 + 1
  let c_peb := d * (2 * d + 10)
  let S_B := blockPebblingSpace P N H
  have hlogH_le : Nat.log2 H + 1 ≤ S_B := by
    dsimp only [S_B, blockPebblingSpace]
    omega
  have hS_pos : 1 ≤ S_B := by omega
  have hNv_log : Nat.log2 N_virt ≤ S_B :=
    (Nat.log2_mono_le hNvH).trans (by omega)
  let X := (K + 1) * (2 * c_peb + 6) * S_B
  have hX : ∀ g ≤ max (N_virt + 1) T_probe,
      hpvAllowance k' K N_virt (P.blockWidth g) (P.horizon g) +
        (P.blockWidth g).size + P.horizon g ≤ X := by
    intro g hg
    have hg_sup : blockPebblingGuessSpace P N g ≤ S_B :=
      (Finset.le_sup (f := blockPebblingGuessSpace P N)
        (Finset.mem_range.mpr (by omega : g < H + 1))).trans
        (by dsimp only [S_B, blockPebblingSpace]; omega)
    set b := P.blockWidth g
    set q := P.horizon g
    change (q + 1) ^ 2 +
        ((q + 1) / (Nat.log2 (q + 1) + 1) + 1) * (b + Nat.log2 (q + 1) + 1) +
        b + Nat.log2 N + 1 ≤ S_B at hg_sup
    have hb_le : b ≤ S_B := by omega
    have hb_sz : b.size ≤ S_B := (Nat.size_le_self b).trans hb_le
    have hq_sq : (q + 1) ^ 2 ≤ S_B := by omega
    have hq_le : q ≤ S_B := (by nlinarith only : q ≤ (q + 1) ^ 2).trans hq_sq
    have hprod_le : ((q + 1) / (Nat.log2 (q + 1) + 1) + 1) * (b + Nat.log2 (q + 1) + 1) ≤ S_B := by
      omega
    have hpeb_le : hpvPebbleBudget d (q + 1) ≤
        2 * c_peb * ((q + 1) / (Nat.log2 (q + 1) + 1) + 1) := by
      have h1 := hpvPebbleBudget_le_mul_div d (q + 1)
      have h2 : 2 * d * (2 * d + 10) * ((q + 1) / (Nat.log2 (q + 1) + 1)) + d * (2 * d + 10) ≤
          2 * (d * (2 * d + 10)) * ((q + 1) / (Nat.log2 (q + 1) + 1) + 1) := by
        ring_nf
        omega
      exact h1.trans h2
    have hpeb_mul : hpvPebbleBudget d (q + 1) * (b + Nat.log2 (q + 1) + 1) ≤ 2 * c_peb * S_B :=
      calc
        hpvPebbleBudget d (q + 1) * (b + Nat.log2 (q + 1) + 1)
            ≤ (2 * c_peb * ((q + 1) / (Nat.log2 (q + 1) + 1) + 1)) *
                (b + Nat.log2 (q + 1) + 1) := Nat.mul_le_mul_right _ hpeb_le
        _ = 2 * c_peb * (((q + 1) / (Nat.log2 (q + 1) + 1) + 1) *
              (b + Nat.log2 (q + 1) + 1)) := by ring
        _ ≤ 2 * c_peb * S_B := Nat.mul_le_mul_left _ hprod_le
    have hall : hpvAllowance k' K N_virt b q ≤ K * ((2 * c_peb + 4) * S_B) := by
      rw [hpvAllowance_eq]
      refine Nat.mul_le_mul_left K ?_
      dsimp only [d] at hpeb_mul
      linarith only [hq_sq, hpeb_mul, hb_le, hNv_log, hS_pos]
    have hK_le : K * ((2 * c_peb + 4) * S_B) ≤ (K + 1) * ((2 * c_peb + 4) * S_B) :=
      Nat.mul_le_mul_right _ (Nat.le_succ K)
    have h2S : b.size + q ≤ (K + 1) * (2 * S_B) :=
      (by omega : b.size + q ≤ 2 * S_B).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos K))
    calc
      hpvAllowance k' K N_virt b q + b.size + q
          ≤ (K + 1) * ((2 * c_peb + 4) * S_B) + (K + 1) * (2 * S_B) := by omega
      _ = X := by dsimp only [X]; ring
  have hdrv := Driver.space_le_of_le k' (hpvAllowance k' K) P N_virt T_probe X hX
  have hNv_sz : N_virt.size ≤ 2 * S_B := by
    rcases Nat.eq_zero_or_pos N_virt with rfl | hpos
    · simp
    · rw [← natLog2_add_one_eq_size hpos]
      omega
  have hmax_sz : (max (N_virt + 1) T_probe).size ≤ 2 * S_B := by
    have hpos : 0 < max (N_virt + 1) T_probe :=
      lt_of_lt_of_le (Nat.succ_pos N_virt) (le_max_left _ _)
    rw [← natLog2_add_one_eq_size hpos]
    have : Nat.log2 (max (N_virt + 1) T_probe) ≤ Nat.log2 H := Nat.log2_mono_le hmaxH
    omega
  have hsum : X + N_virt.size + (max (N_virt + 1) T_probe).size + 1 ≤
      (K + 1) * (4 * c_peb + 12) * S_B := by
    have h6S : 6 * S_B ≤ (K + 1) * (6 * S_B) := Nat.le_mul_of_pos_left _ (Nat.succ_pos K)
    dsimp only [X]
    calc
      (K + 1) * (2 * c_peb + 6) * S_B + N_virt.size + (max (N_virt + 1) T_probe).size + 1
          ≤ (K + 1) * (2 * c_peb + 6) * S_B + (K + 1) * (6 * S_B) := by omega
      _ ≤ (K + 1) * (4 * c_peb + 12) * S_B := by nlinarith only [Nat.zero_le (c_peb * S_B)]
  calc
    Driver.space k' (hpvAllowance k' K) P N_virt T_probe
        ≤ 64 * (k' + 2) * (X + N_virt.size + (max (N_virt + 1) T_probe).size + 1) := hdrv
    _ ≤ 64 * (k' + 2) * ((K + 1) * (4 * c_peb + 12) * S_B) := Nat.mul_le_mul_left _ hsum
    _ = 64 * (k' + 2) * ((K + 1) * (4 * c_peb + 12)) * S_B := by ring

/-- Operational specification of one `(mode, j)` probe call in `streamLoop E k' P`. -/
private theorem streamLoop_call_spec {k : ℕ} {Q : Type} (M : MultiTapeTM k Bool Q)
    (E : ScheduleSearch.Evaluator) (A : ℕ → ℕ → ℕ → ℕ) (P : OuterSearch.Parameters)
    (hE_p : E.Correct (bitProbeTM M) A)
    {w out : List Bool} {T C_drv S_u : ℕ}
    (hhalt_M : (M.runFrom (Cfg.init M.q₀ w) T).Halted)
    (hout_M : (M.runFrom (Cfg.init M.q₀ w) T).output = out)
    (hout_len : out.length ≤ T)
    (hlogH : Nat.log2 (32 * max w.length T + 32) + 1 ≤ S_u)
    (hDrv : ∀ N_virt T_probe,
      N_virt ≤ 32 * max w.length T + 32 →
      max (N_virt + 1) T_probe ≤ 32 * max w.length T + 32 →
      Driver.space (k + 1) A P N_virt T_probe ≤ C_drv * S_u)
    (mode : Bool) (j : ℕ) (hj : j ≤ out.length) (ph : ℕ) (hph : ph = 0 ∨ ph = 1)
    (hm_ph : mode = decide (ph = 1)) :
    ∃ T_c,
      (streamLoop E (k + 1) P).runFrom w (.inl (w.length, j, ph, false)) (T_c + 2) =
        .inl (let b := if mode then out.getD j false else decide (j < out.length);
              if ph = 0 then (if b then (w.length, j, 1, false) else (w.length, j, 3, false))
              else (w.length, j, 2, b)) ∧
      emitRaw (streamLoop E (k + 1) P) w (.inl (w.length, j, ph, false)) (T_c + 2) = [] ∧
      (∀ i < T_c + 2,
        (streamLoop E (k + 1) P).halted
          ((streamLoop E (k + 1) P).runFrom w (.inl (w.length, j, ph, false)) i) = false) ∧
      (∀ i ≤ T_c + 2,
        (encStreamLoop E
          ((streamLoop E (k + 1) P).runFrom w (.inl (w.length, j, ph, false)) i)).length ≤
          (32 * C_drv + 120) * S_u) := by
  set x := max w.length T
  set H := 32 * x + 32
  have hS1 : 1 ≤ S_u := le_trans (Nat.succ_pos _) hlogH
  have hw_le_x : w.length ≤ x := le_max_left _ _
  have hT_le_x : T ≤ x := le_max_right _ _
  have hNw_sz : (encNat w.length).length ≤ S_u :=
    (length_encNat_le_log2 (by omega : w.length ≤ H)).trans hlogH
  have hj_sz : (encNat j).length ≤ S_u :=
    (length_encNat_le_log2 (by omega : j ≤ H)).trans hlogH
  have hj_len_x : (encNat j).length ≤ x + 1 := (length_encNat_le_self j).trans (by omega)
  set V := virtWord w mode j
  set clk := bitProbeClock w.length (encNat j).length T
  obtain ⟨hhalt_probe, hout_probe⟩ := bitProbeTM_spec M hhalt_M mode j
  obtain ⟨T_c, hpre_D, hhalt_D, hout_D, hspace_D⟩ :=
    Driver.exists_first_decision P hE_p V clk hhalt_probe
  have hNV_H : V.length ≤ H := by rw [length_virtWord]; omega
  have hmax_H : max (V.length + 1) clk ≤ H :=
    max_le (by rw [length_virtWord]; omega) (by dsimp only [clk, bitProbeClock]; omega)
  have hdrv_le : Driver.space (k + 1) A P V.length clk ≤ C_drv * S_u :=
    hDrv V.length clk hNV_H hmax_H
  have hreq_eq : streamRequest E (k + 1) P (w.length, j, ph, false) =
      some ((w.length, mode, j), (Driver.machine E (k + 1) P).init) := by
    rcases hph with rfl | rfl <;> simp [streamRequest, hm_ph]
  have hnot_halt_caller : streamCaller.halted (w.length, j, ph, false) = false := by
    rcases hph with rfl | rfl <;> rfl
  have hpre_V : ∀ i < T_c,
      (virtCallee E (k + 1) P).halted
        ((virtCallee E (k + 1) P).runFrom w
          ((w.length, mode, j), (Driver.machine E (k + 1) P).init) i) = false := fun i hi => by
    rw [virtCallee_runFrom]
    exact hpre_D i hi
  have hhalt_V : (virtCallee E (k + 1) P).halted
      ((virtCallee E (k + 1) P).runFrom w
        ((w.length, mode, j), (Driver.machine E (k + 1) P).init) T_c) = true := by
    rw [virtCallee_runFrom]
    exact hhalt_D
  have hfin_ans : ((Driver.machine E (k + 1) P).finish
      ((Driver.machine E (k + 1) P).run V T_c)).headD false =
      (if mode then out.getD j false else decide (j < out.length)) := by
    rw [← (Driver.machine E (k + 1) P).output_eq_finish_of_emit_nil V (fun _ => rfl) T_c,
      hout_D, hout_probe, hout_M]
    cases (if mode then out.getD j false else decide (j < out.length)) <;> rfl
  have hcall_run := QueryMachine.withCalls_runFrom_call streamCaller (virtCallee E (k + 1) P)
    (streamRequest E (k + 1) P) (streamResume E (k + 1) P) w (w.length, j, ph, false)
    ((w.length, mode, j), (Driver.machine E (k + 1) P).init) T_c
    hnot_halt_caller hreq_eq hpre_V hhalt_V
  obtain ⟨hem_nil, hlive_call⟩ := emitRaw_withCalls_call streamCaller (virtCallee E (k + 1) P)
    (streamRequest E (k + 1) P) (streamResume E (k + 1) P) w (w.length, j, ph, false)
    ((w.length, mode, j), (Driver.machine E (k + 1) P).init) T_c
    hnot_halt_caller hreq_eq hpre_V
  have hcaller_len (ph' : ℕ) (hph' : ph' ≤ 3) (bit' : Bool) :
      (encStreamCaller (w.length, j, ph', bit')).length ≤ 14 * S_u := by
    have hph_sz : (encNat ph').length ≤ 2 := by interval_cases ph' <;> decide
    have hb_sz : (encBool bit').length = 1 := by cases bit' <;> rfl
    simp only [encStreamCaller, length_encProd, hb_sz]
    omega
  have hcallee_len (i : ℕ) (hi : i ≤ T_c) :
      (encVirtCallee E ((virtCallee E (k + 1) P).runFrom w
        ((w.length, mode, j), (Driver.machine E (k + 1) P).init) i)).length ≤
        (C_drv + 24) * S_u := by
    rw [virtCallee_runFrom]
    have hd_i := (hspace_D i hi).trans hdrv_le
    have hm_sz : (encBool mode).length = 1 := by cases mode <;> rfl
    simp only [encVirtCallee, encVirtArgs, length_encProd, hm_sz]
    change 2 * (2 * (encNat w.length).length + 1 + (2 * 1 + 1 + (encNat j).length)) + 1 +
        (Driver.encState E ((Driver.machine E (k + 1) P).run V i)).length ≤ _
    nlinarith only [hNw_sz, hj_sz, hd_i, hS1]
  refine ⟨T_c, ?_, hem_nil, hlive_call, fun i hi => ?_⟩
  · change (streamLoop E (k + 1) P).runFrom w _ _ = _ at hcall_run
    rw [hcall_run, virtCallee_runFrom]
    change Sum.inl (streamResume E (k + 1) P (w.length, j, ph, false)
      ((w.length, mode, j), (Driver.machine E (k + 1) P).run V T_c)) = _
    simp only [streamResume, hfin_ans]
  · set res := streamResume E (k + 1) P (w.length, j, ph, false)
      ((virtCallee E (k + 1) P).runFrom w
        ((w.length, mode, j), (Driver.machine E (k + 1) P).init) T_c)
    have hres_len : (encStreamCaller res).length ≤ 14 * S_u := by
      have hres_eq : res = (w.length, j, res.2.2.1, res.2.2.2) := by
        dsimp only [res, streamResume]
        split_ifs <;> rfl
      have hres_ph : res.2.2.1 ≤ 3 := by
        dsimp only [res, streamResume]
        split_ifs <;> simp only <;> omega
      exact hres_eq ▸ hcaller_len res.2.2.1 hres_ph res.2.2.2
    have hbound_call := QueryMachine.withCalls_runFrom_call_encoding_le
      streamCaller (virtCallee E (k + 1) P) (streamRequest E (k + 1) P)
      (streamResume E (k + 1) P) w encStreamCaller (encVirtCallee E)
      hnot_halt_caller hreq_eq hpre_V hhalt_V
      (hcaller_len ph (by rcases hph with rfl | rfl <;> decide) false) hres_len hcallee_len i hi
    change (encStreamLoop E ((streamLoop E (k + 1) P).runFrom w
      (.inl (w.length, j, ph, false)) i)).length ≤ _ at hbound_call
    nlinarith only [hbound_call, hS1, Nat.zero_le (C_drv * S_u)]

/-- Operational specification of `streamLoop E (k + 1) P` streaming `out.drop (out.length - m)`. -/
private theorem streamLoop_run_spec {k : ℕ} {Q : Type} (M : MultiTapeTM k Bool Q)
    (E : ScheduleSearch.Evaluator) (A : ℕ → ℕ → ℕ → ℕ) (P : OuterSearch.Parameters)
    (hE_p : E.Correct (bitProbeTM M) A)
    {w out : List Bool} {T C_drv S_u : ℕ}
    (hhalt_M : (M.runFrom (Cfg.init M.q₀ w) T).Halted)
    (hout_M : (M.runFrom (Cfg.init M.q₀ w) T).output = out)
    (hout_len : out.length ≤ T)
    (hlogH : Nat.log2 (32 * max w.length T + 32) + 1 ≤ S_u)
    (hDrv : ∀ N_virt T_probe,
      N_virt ≤ 32 * max w.length T + 32 →
      max (N_virt + 1) T_probe ≤ 32 * max w.length T + 32 →
      Driver.space (k + 1) A P N_virt T_probe ≤ C_drv * S_u) :
    ∀ m ≤ out.length,
      let j := out.length - m
      ∃ U,
        (streamLoop E (k + 1) P).runFrom w (.inl (w.length, j, 0, false)) U =
          .inl (w.length, out.length, 3, false) ∧
        emitRaw (streamLoop E (k + 1) P) w (.inl (w.length, j, 0, false)) U = out.drop j ∧
        (∀ i < U,
          (streamLoop E (k + 1) P).halted
            ((streamLoop E (k + 1) P).runFrom w (.inl (w.length, j, 0, false)) i) = false) ∧
        (∀ i ≤ U,
          (encStreamLoop E
            ((streamLoop E (k + 1) P).runFrom w (.inl (w.length, j, 0, false)) i)).length ≤
            (32 * C_drv + 120) * S_u) := by
  have hS1 : 1 ≤ S_u := le_trans (Nat.succ_pos _) hlogH
  have hNw_sz : (encNat w.length).length ≤ S_u :=
    (length_encNat_le_log2 (by have := le_max_left w.length T; omega)).trans hlogH
  intro m hm
  induction m with
  | zero =>
    dsimp only
    rw [Nat.sub_zero]
    obtain ⟨T_c, hrun_c, hem_c, hlive_c, hsp_c⟩ := streamLoop_call_spec M E A P hE_p hhalt_M
      hout_M hout_len hlogH hDrv false out.length le_rfl 0 (.inl rfl) rfl
    simp only [lt_irrefl, decide_false, Bool.false_eq_true, ↓reduceIte] at hrun_c
    exact ⟨T_c + 2, hrun_c, by rw [hem_c, List.drop_length], hlive_c, hsp_c⟩
  | succ m ih =>
    dsimp only
    set j := out.length - (m + 1)
    have hj_lt : j < out.length := by omega
    have hj_succ : j + 1 = out.length - m := by omega
    obtain ⟨T0, hrun0, hem0, hlive0, hsp0⟩ := streamLoop_call_spec M E A P hE_p hhalt_M
      hout_M hout_len hlogH hDrv false j hj_lt.le 0 (.inl rfl) rfl
    simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true hj_lt] at hrun0
    obtain ⟨T1, hrun1, hem1, hlive1, hsp1⟩ := streamLoop_call_spec M E A P hE_p hhalt_M
      hout_M hout_len hlogH hDrv true j hj_lt.le 1 (.inr rfl) rfl
    simp only [↓reduceIte, show (1 : ℕ) = 0 ↔ False by decide] at hrun1
    set bit_j := out.getD j false
    have hstep2 : (streamLoop E (k + 1) P).step w (.inl (w.length, j, 2, bit_j)) =
        .inl (w.length, j + 1, 0, false) :=
      QueryMachine.withCalls_step_normal streamCaller (virtCallee E (k + 1) P)
        (streamRequest E (k + 1) P) (streamResume E (k + 1) P) w (w.length, j, 2, bit_j) rfl
    have hsp2 : ∀ i ≤ 1,
        (encStreamLoop E ((streamLoop E (k + 1) P).runFrom w
          (.inl (w.length, j, 2, bit_j)) i)).length ≤ (32 * C_drv + 120) * S_u := by
      intro i hi
      have hT_le : T ≤ max w.length T := le_max_right _ _
      have hj_sz : (encNat j).length ≤ S_u := (length_encNat_le_log2 (by omega)).trans hlogH
      have hj1_sz : (encNat (j + 1)).length ≤ S_u := (length_encNat_le_log2 (by omega)).trans hlogH
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hi with rfl | rfl
      · change (encStreamCaller (w.length, j, 2, bit_j)).length + 1 ≤ _
        have hb : (encBool bit_j).length = 1 := by cases bit_j <;> rfl
        have hp2 : (encNat 2).length = 2 := rfl
        simp only [encStreamCaller, length_encProd, hb, hp2]
        nlinarith only [hNw_sz, hj_sz, hS1]
      · rw [QueryMachine.runFrom_succ, QueryMachine.runFrom_zero, hstep2]
        change (encStreamCaller (w.length, j + 1, 0, false)).length + 1 ≤ _
        have hp0 : (encNat 0).length = 0 := rfl
        have hbf : (encBool false).length = 1 := rfl
        simp only [encStreamCaller, length_encProd, hp0, hbf]
        nlinarith only [hNw_sz, hj1_sz, hS1]
    obtain ⟨U', hrunU, hemU, hliveU, hspU⟩ := ih (by omega)
    rw [← hj_succ] at hrunU hemU hliveU hspU
    let T_round := (T0 + 2) + (T1 + 2) + 1
    have hrun_round : (streamLoop E (k + 1) P).runFrom w (.inl (w.length, j, 0, false)) T_round =
        .inl (w.length, j + 1, 0, false) := by
      dsimp only [T_round]
      rw [QueryMachine.runFrom_add, QueryMachine.runFrom_add, hrun0, hrun1,
        QueryMachine.runFrom_succ, QueryMachine.runFrom_zero, hstep2]
    have hlive_round : ∀ i < T_round,
        (streamLoop E (k + 1) P).halted
          ((streamLoop E (k + 1) P).runFrom w (.inl (w.length, j, 0, false)) i) = false := by
      intro i hi
      by_cases h0 : i < T0 + 2
      · exact hlive0 i h0
      · by_cases h1 : i < (T0 + 2) + (T1 + 2)
        · rw [show i = (T0 + 2) + (i - (T0 + 2)) by omega, QueryMachine.runFrom_add, hrun0]
          exact hlive1 _ (by omega)
        · rw [show i = (T0 + 2) + (T1 + 2) by dsimp only [T_round] at hi; omega,
            QueryMachine.runFrom_add, hrun0, hrun1]
          rfl
    have hsp_round : ∀ i ≤ T_round,
        (encStreamLoop E ((streamLoop E (k + 1) P).runFrom w
          (.inl (w.length, j, 0, false)) i)).length ≤ (32 * C_drv + 120) * S_u :=
      QueryMachine.runFrom_add_encoding_le (encStreamLoop E) _
        (QueryMachine.runFrom_add_encoding_le (encStreamLoop E) _ hsp0 (by rw [hrun0]; exact hsp1))
        (by rw [QueryMachine.runFrom_add, hrun0, hrun1]; exact hsp2)
    refine ⟨T_round + U', ?_, ?_, ?_, ?_⟩
    · rw [QueryMachine.runFrom_add, hrun_round, hrunU]
    · rw [emitRaw_add, hrun_round, hemU]
      have hem_r : emitRaw (streamLoop E (k + 1) P) w (.inl (w.length, j, 0, false)) T_round =
          [bit_j] := by
        dsimp only [T_round]
        rw [emitRaw_add, emitRaw_add, hrun0, QueryMachine.runFrom_add, hrun0, hrun1,
          hem0, hem1, List.nil_append, List.nil_append]
        rfl
      rw [hem_r, List.singleton_append, List.drop_eq_getElem_cons hj_lt]
      dsimp only [bit_j]
      rw [List.getD_eq_getElem _ _ hj_lt]
    · intro i hi
      by_cases hr : i < T_round
      · exact hlive_round i hr
      · rw [show i = T_round + (i - T_round) by omega, QueryMachine.runFrom_add, hrun_round]
        exact hliveU _ (by omega)
    · exact QueryMachine.runFrom_add_encoding_le (encStreamLoop E) _ hsp_round
        (by rw [hrun_round]; exact hspU)

/-- Operational specification of `streamDriver E (k + 1) P`: scans `w.length` then streams `out`. -/
private theorem streamDriver_run_spec {k : ℕ} {Q : Type} (M : MultiTapeTM k Bool Q)
    (E : ScheduleSearch.Evaluator) (A : ℕ → ℕ → ℕ → ℕ) (P : OuterSearch.Parameters)
    (hE_p : E.Correct (bitProbeTM M) A)
    {w out : List Bool} {T C_drv S_u : ℕ}
    (hhalt_M : (M.runFrom (Cfg.init M.q₀ w) T).Halted)
    (hout_M : (M.runFrom (Cfg.init M.q₀ w) T).output = out)
    (hout_len : out.length ≤ T)
    (hlogH : Nat.log2 (32 * max w.length T + 32) + 1 ≤ S_u)
    (hDrv : ∀ N_virt T_probe,
      N_virt ≤ 32 * max w.length T + 32 →
      max (N_virt + 1) T_probe ≤ 32 * max w.length T + 32 →
      Driver.space (k + 1) A P N_virt T_probe ≤ C_drv * S_u) :
    ∃ T_tot,
      (streamDriver E (k + 1) P).halted ((streamDriver E (k + 1) P).run w T_tot) = true ∧
      (∀ i < T_tot,
        (streamDriver E (k + 1) P).halted ((streamDriver E (k + 1) P).run w i) = false) ∧
      out = (streamDriver E (k + 1) P).output w T_tot ∧
      ∀ i ≤ T_tot,
        (encStreamDriver E ((streamDriver E (k + 1) P).run w i)).length ≤
          (64 * C_drv + 256) * S_u := by
  have hS1 : 1 ≤ S_u := le_trans (Nat.succ_pos _) hlogH
  obtain ⟨U, hrunU, hemU, hliveU, hspU⟩ :=
    streamLoop_run_spec M E A P hE_p hhalt_M hout_M hout_len hlogH hDrv out.length le_rfl
  simp only [Nat.sub_self, List.drop_zero] at hrunU hemU hliveU hspU
  have hdrv_scan : ∀ i ≤ w.length + 1,
      (streamDriver E (k + 1) P).run w i = .inl (QueryMachine.InputLength.machine.run w i) := by
    intro i hi
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [QueryMachine.run_succ, ih (by omega), QueryMachine.run_succ]
      simp [QueryMachine.step, QueryMachine.read, streamDriver,
        QueryMachine.InputLength.live w (show i < w.length + 1 by omega)]
  have hdrv_entry : (streamDriver E (k + 1) P).run w (w.length + 2) =
      .inr (.inl (w.length, 0, 0, false)) := by
    rw [show w.length + 2 = (w.length + 1) + 1 by omega, QueryMachine.run_succ,
      hdrv_scan (w.length + 1) le_rfl, QueryMachine.InputLength.run_at_end]
    rfl
  have hdrv_inr : ∀ st t,
      (streamDriver E (k + 1) P).runFrom w (.inr st) t =
        .inr ((streamLoop E (k + 1) P).runFrom w st t) := by
    intro st t
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [QueryMachine.runFrom_succ, ih, QueryMachine.runFrom_succ]
      simp only [QueryMachine.step, QueryMachine.read, streamDriver, Sum.elim_inr]
      split_ifs <;> rfl
  have hdrv_after (t : ℕ) : (streamDriver E (k + 1) P).run w (w.length + 2 + t) =
      .inr ((streamLoop E (k + 1) P).runFrom w (.inl (w.length, 0, 0, false)) t) := by
    change (streamDriver E (k + 1) P).runFrom w (streamDriver E (k + 1) P).init
      (w.length + 2 + t) = _
    rw [QueryMachine.runFrom_add]
    change (streamDriver E (k + 1) P).runFrom w
      ((streamDriver E (k + 1) P).run w (w.length + 2)) t = _
    rw [hdrv_entry, hdrv_inr]
  let T_tot := w.length + 2 + U
  have hlive_tot : ∀ i < T_tot,
      (streamDriver E (k + 1) P).halted ((streamDriver E (k + 1) P).run w i) = false := by
    intro i hi
    by_cases hs : i ≤ w.length + 1
    · rw [hdrv_scan i hs]
      rfl
    · rw [show i = w.length + 2 + (i - (w.length + 2)) by omega, hdrv_after]
      exact hliveU _ (by dsimp only [T_tot] at hi; omega)
  have hout_tot : (streamDriver E (k + 1) P).output w T_tot = out := by
    rw [QueryMachine.output_eq_of_not_halted _ _ hlive_tot]
    change emitRaw (streamDriver E (k + 1) P) w (streamDriver E (k + 1) P).init
        (w.length + 2 + U) ++
      (streamDriver E (k + 1) P).finish ((streamDriver E (k + 1) P).run w T_tot) = _
    rw [show (streamDriver E (k + 1) P).finish _ = [] from rfl, List.append_nil, emitRaw_add]
    have hem_scan : emitRaw (streamDriver E (k + 1) P) w (streamDriver E (k + 1) P).init
        (w.length + 2) = [] := by
      unfold emitRaw
      suffices ∀ i ∈ List.range (w.length + 2),
          (streamDriver E (k + 1) P).emit
            ((streamDriver E (k + 1) P).runFrom w (streamDriver E (k + 1) P).init i,
              (streamDriver E (k + 1) P).read w
                ((streamDriver E (k + 1) P).runFrom w (streamDriver E (k + 1) P).init i)) = [] by
        rw [List.map_congr_left this, List.map_const', List.flatten_replicate_nil]
      intro i hi
      change (streamDriver E (k + 1) P).emit
        ((streamDriver E (k + 1) P).run w i,
          (streamDriver E (k + 1) P).read w ((streamDriver E (k + 1) P).run w i)) = []
      rw [hdrv_scan i (by have := List.mem_range.mp hi; omega)]
      rfl
    have hem_loop : emitRaw (streamDriver E (k + 1) P) w
        ((streamDriver E (k + 1) P).runFrom w (streamDriver E (k + 1) P).init (w.length + 2)) U =
        emitRaw (streamLoop E (k + 1) P) w (.inl (w.length, 0, 0, false)) U := by
      change emitRaw (streamDriver E (k + 1) P) w
        ((streamDriver E (k + 1) P).run w (w.length + 2)) U = _
      rw [hdrv_entry]
      unfold emitRaw
      refine congrArg List.flatten (List.map_congr_left fun i _ => ?_)
      rw [hdrv_inr]
      rfl
    rw [hem_scan, List.nil_append, hem_loop, hemU]
  refine ⟨T_tot, by dsimp only [T_tot]; rw [hdrv_after, hrunU]; rfl, hlive_tot, hout_tot.symm,
    fun i hi => ?_⟩
  by_cases hs : i ≤ w.length + 1
  · rw [hdrv_scan i hs]
    change (QueryMachine.InputLength.encState (QueryMachine.InputLength.machine.run w i)).length + 1
      ≤ _
    have h1 := QueryMachine.InputLength.length_run_le w i
    have hlog_w : Nat.log2 w.length + 1 ≤ S_u :=
      (Nat.succ_le_succ (Nat.log2_mono_le (by have := le_max_left w.length T; omega))).trans hlogH
    nlinarith only [h1, hlog_w, hS1, Nat.zero_le (C_drv * S_u)]
  · rw [show i = w.length + 2 + (i - (w.length + 2)) by omega, hdrv_after]
    change (encStreamLoop E ((streamLoop E (k + 1) P).runFrom w (.inl (w.length, 0, 0, false))
      (i - (w.length + 2)))).length + 1 ≤ _
    have hu_sp := hspU (i - (w.length + 2)) (by dsimp only [T_tot] at hi; omega)
    nlinarith only [hu_sp, hS1]

end StreamingTransducer

open MultiTapePTM.BlockComputation in
/-- **Evaluator-generic block-search simulation of multi-bit deterministic transducers.**
Given any `ComputableInTimeAndSpace f encIn encOut t s`, block-schedule parameters
`P : OuterSearch.Parameters`, and space envelope `S : α → ℕ` that linearly dominates
`Nat.log2 (32 * max |encIn a| (t a) + 32) + 1` and bounds `Driver.space` for a family of
`ScheduleSearch.Evaluator`s on finite-state binary `MultiTapeTM`s, `f` is computable on a binary
finite-state `MultiTapeTM` streaming `encOut (f a)` onto its write-only output tape within `O(S a)`
work-tape cells. -/
theorem ComputableInTimeAndSpace.exists_space_of_evaluator
    (P : MultiTapePTM.BlockComputation.OuterSearch.Parameters)
    {α β : Type*} {f : α → β} {encIn : α ↪ List Bool} {encOut : β ↪ List Bool}
    {t s S : α → ℕ}
    (h : ComputableInTimeAndSpace f encIn encOut t s)
    (hlog : ∃ C_log, ∀ a,
      Nat.log2 (32 * max (encIn a).length (t a) + 32) + 1 ≤ C_log * S a)
    (heval : ∀ (k' : ℕ) (Q' : Type) [Fintype Q'] (M' : MultiTapeTM k' Bool Q'),
      (Q' ≃ Fin (Fintype.card Q')) →
      ∃ (E : MultiTapePTM.BlockComputation.ScheduleSearch.Evaluator)
        (A : ℕ → ℕ → ℕ → ℕ) (C_drv : ℕ),
        E.Correct M' A ∧
        ∀ a N_virt T_probe,
          let H := 32 * max (encIn a).length (t a) + 32
          N_virt ≤ H → max (N_virt + 1) T_probe ≤ H →
            MultiTapePTM.BlockComputation.Driver.space k' A P N_virt T_probe ≤ C_drv * S a) :
    ∃ c : ℕ, ∃ t' : α → ℕ,
      ComputableInTimeAndSpace f encIn encOut t' (fun a => c * S a) := by
  classical
  obtain ⟨C_log, hC_log⟩ := hlog
  obtain ⟨k, Q, hfinQ, M, hM⟩ := h
  let : Finite Q := hfinQ
  let : Fintype (ProbeState Q) := Fintype.ofFinite (ProbeState Q)
  obtain ⟨E, A, C_drv, hE_p, hDrv⟩ :=
    heval (k + 1) (ProbeState Q) (bitProbeTM M) (Fintype.equivFin (ProbeState Q))
  let Input := Set.range encIn
  let inputEnc : Input ↪ List Bool := ⟨Subtype.val, Subtype.val_injective⟩
  let pickA (u : Input) : α := Classical.choose u.property
  have hpick (u : Input) : encIn (pickA u) = u.val := Classical.choose_spec u.property
  let S_target (u : Input) : ℕ := (C_log + 1) * S (pickA u)
  have hrun_u (u : Input) :=
    streamDriver_run_spec (S_u := S_target u) M E A P hE_p
      (by
        have hMa := (hM (pickA u)).runFrom_of_le le_rfl
        simp only [MultiTapeNTM.initCfg] at hMa
        exact hpick u ▸ hMa.1)
      (by
        have hMa := (hM (pickA u)).runFrom_of_le le_rfl
        simp only [MultiTapeNTM.initCfg] at hMa
        rw [← hpick u]
        exact hMa.2)
      (hM (pickA u)).length_output_le
      (by
        have h1 := hC_log (pickA u)
        rw [hpick u] at h1
        exact h1.trans (Nat.mul_le_mul_right _ (Nat.le_succ C_log)))
      (fun N_virt T_probe hNV hmax => by
        have h1 := hDrv (pickA u) N_virt T_probe
        rw [hpick u] at h1
        exact (h1 hNV hmax).trans (Nat.mul_le_mul_left C_drv
          (Nat.le_mul_of_pos_left _ (Nat.succ_pos C_log))))
  choose time_u hhalt_u _ hout_u hsize_u using hrun_u
  have hlog_u (u : Input) : Nat.log2 (inputEnc u).length + 1 ≤ S_target u := by
    have hle : u.val.length ≤ 32 * max (encIn (pickA u)).length (t (pickA u)) + 32 := by
      rw [hpick u]
      have : u.val.length ≤ max u.val.length (t (pickA u)) := le_max_left _ _
      omega
    exact (Nat.succ_le_succ (Nat.log2_mono_le hle)).trans
      ((hC_log (pickA u)).trans (Nat.mul_le_mul_right _ (Nat.le_succ C_log)))
  obtain ⟨simTime, simC, k_sim, Q_sim, hfin_sim, simTM, hsimTM⟩ :=
    (streamDriver E (k + 1) P).computableInSpace (enc := inputEnc) (encOut := encBits)
      (streamDriver_query_inSpace E (k + 1) P) (streamDriver_next_inSpace E (k + 1) P)
      (streamDriver_emit_inSpace E (k + 1) P) (streamDriver_halted_inSpace E (k + 1) P)
      (streamDriver_finish_inSpace E (k + 1) P)
      time_u hhalt_u hout_u S_target hlog_u ⟨64 * C_drv + 256, hsize_u⟩
  refine ⟨simC * (C_log + 1), fun a => simTime ⟨encIn a, ⟨a, rfl⟩⟩,
    k_sim, Q_sim, hfin_sim, simTM, fun a => ?_⟩
  let u_a : Input := ⟨encIn a, ⟨a, rfl⟩⟩
  have hpick_eq : pickA u_a = a := encIn.injective (hpick u_a)
  have hsim_a : simTM.ComputesInTimeAndSpace (encIn a) (encOut (f (pickA u_a)))
      (simTime u_a) (simC * S_target u_a) := hsimTM u_a
  have h_sp : simC * S_target u_a = simC * (C_log + 1) * S a := by
    dsimp only [S_target]
    rw [hpick_eq, Nat.mul_assoc]
  rwa [hpick_eq, h_sp] at hsim_a

/-- **Parameterized `b`-block pebbling simulation of general multi-bit transducers.**
Every deterministic multi-tape Turing machine computation `f : α → β` running in time `t a` (and
arbitrary workspace `s a`) can be simulated by a binary finite-state `MultiTapeTM` streaming
`encOut (f a)` onto its write-only output tape within work-tape space governed by
`blockPebblingSpace P (encIn a).length (32 * max (encIn a).length (t a) + 32)` for any block
schedule `P`. -/
theorem ComputableInTimeAndSpace.exists_space_blockPebbling
    (P : MultiTapePTM.BlockComputation.OuterSearch.Parameters)
    {α β : Type*} {f : α → β} {encIn : α ↪ List Bool} {encOut : β ↪ List Bool}
    {t s : α → ℕ}
    (h : ComputableInTimeAndSpace f encIn encOut t s) :
    ∃ c : ℕ, ∃ t' : α → ℕ,
      ComputableInTimeAndSpace f encIn encOut t'
        fun a => c * blockPebblingSpace P (encIn a).length
          (32 * max (encIn a).length (t a) + 32) := by
  refine h.exists_space_of_evaluator P
    ⟨1, fun a => by unfold blockPebblingSpace; omega⟩
    fun k' Q' _ M' e' => ?_
  obtain ⟨K_p, hE_p⟩ := hpvEvaluator_correct M' e'
  exact ⟨hpvEvaluator M' e', hpvAllowance k' K_p,
    64 * (k' + 2) * ((K_p + 1) * (4 * ((k' * 3 + 1) * (2 * (k' * 3 + 1) + 10)) + 12)),
    hE_p, fun a N_virt T_probe hNV hmax =>
      driver_space_le_blockPebblingSpace k' K_p P (encIn a).length N_virt T_probe _ hNV hmax⟩

/-! ### 4. Headline `MultiTapeTM` transducer bounds -/

/-- **Hopcroft–Paul–Valiant `O(t / log₂ t)` transducer space upper bound on `MultiTapeTM`.**
Every deterministic computation `ComputableInTimeAndSpace f encIn encOut t s` (for arbitrary output
type `β` and encoding `encOut`, without time-constructibility or `|encIn a| ≤ t a`) admits a
`MultiTapeTM` simulator using at most
`O(max |encIn a| (t a) / (Nat.log2 (max |encIn a| (t a)) + 1) + 1)` work-tape cells. Whenever
`|encIn a| ≤ O(t a)` as `t a → ∞`, this workspace is `O(t a / (Nat.log2 (t a) + 1)) = o(t a)`,
strictly beating the linear bound `ComputableInTimeAndSpace.exists_space_linear` (whereas when
`t a = o(|encIn a| / log₂ |encIn a|)`, the input-length scan dominates at
`O(|encIn a| / (Nat.log2 |encIn a| + 1))`). -/
theorem ComputableInTimeAndSpace.exists_space_div_log
    {α β : Type*} {f : α → β} {encIn : α ↪ List Bool} {encOut : β ↪ List Bool}
    {t s : α → ℕ}
    (h : ComputableInTimeAndSpace f encIn encOut t s) :
    ∃ c : ℕ, ∃ t' : α → ℕ,
      ComputableInTimeAndSpace f encIn encOut t'
        fun a => c * (max (encIn a).length (t a) /
          (Nat.log2 (max (encIn a).length (t a)) + 1) + 1) := by
  obtain ⟨c₀, t', hsim⟩ := h.exists_space_blockPebbling hpvParameters
  refine ⟨c₀ * (512 * 64 + 512), t', hsim.mono (fun _ => le_rfl) fun a => ?_⟩
  set x := max (encIn a).length (t a)
  have hNH : (encIn a).length ≤ 32 * x + 32 := by
    have : (encIn a).length ≤ x := le_max_left _ _
    omega
  have hb := blockPebblingSpace_dyadic_le
    (fun g => (hpvParameters_blockWidth g).trans (hpvBlockWidth_eq g))
    (fun g => by rw [hpvParameters_horizon, hpvHorizon_eq, hpvParameters_blockWidth]) hNH
  have haff := div_log2_affine_le 32 32 x
  have hcomb : blockPebblingSpace hpvParameters (encIn a).length (32 * x + 32) ≤
      (512 * 64 + 512) * (x / (Nat.log2 x + 1) + 1) := by
    omega
  exact (Nat.mul_le_mul_left c₀ hcomb).trans_eq (Nat.mul_assoc _ _ _).symm

/-- **Length-indexed Hopcroft–Paul–Valiant transducer space upper bound.**
From a length-indexed time bound `t : ℕ → ℕ`, produces both a length-indexed halting clock
`t' : ℕ → ℕ` and workspace `O(max n (t n) / (Nat.log2 (max n (t n)) + 1) + 1)`. -/
theorem ComputableInTimeAndSpaceOfLength.exists_space_div_log
    {α β : Type*} {f : α → β} {encIn : α ↪ List Bool} {encOut : β ↪ List Bool}
    {t s : ℕ → ℕ}
    (h : ComputableInTimeAndSpaceOfLength f encIn encOut t s) :
    ∃ c : ℕ, ∃ t' : ℕ → ℕ,
      ComputableInTimeAndSpaceOfLength f encIn encOut t'
        fun n => c * (max n (t n) / (Nat.log2 (max n (t n)) + 1) + 1) := by
  obtain ⟨c, t₁, h₁⟩ := ComputableInTimeAndSpace.exists_space_div_log h
  obtain ⟨t', ht'⟩ := ComputableInTimeAndSpace.exists_time_of_length
    (s := fun n => c * (max n (t n) / (Nat.log2 (max n (t n)) + 1) + 1)) h₁
  exact ⟨c, t', ht'⟩

/-- **Uncharged asymptotic `O(T / log₂ T)` workspace for multi-bit transducers.** -/
theorem ComputableInO.exists_space_div_log
    {α β : Type*} {f : α → β} {encIn : α ↪ List Bool} {encOut : β ↪ List Bool}
    {T S : α → ℕ}
    (h : ComputableInO f encIn encOut T S) :
    ∃ T' : α → ℕ,
      ComputableInO f encIn encOut T'
        fun a => max (encIn a).length (T a) /
          (Nat.log2 (max (encIn a).length (T a)) + 1) := by
  obtain ⟨cT, hcT⟩ := h
  obtain ⟨cS, t', hsim⟩ := hcT.exists_space_div_log
  refine ⟨t', ComputableInO.of_bounds hsim (.refl t') ⟨cS * (4 * cT + 5), fun a => ?_⟩⟩
  set x := max (encIn a).length (T a)
  set y := max (encIn a).length (cT * (T a + 1))
  have hy : y ≤ (cT + 1) * x + cT := by
    apply max_le
    · have : (encIn a).length ≤ x := le_max_left _ _
      nlinarith
    · have : T a ≤ x := le_max_right _ _
      nlinarith
  have h1 := div_log2_le_of_le hy
  have h2 := div_log2_affine_le (cT + 1) cT x
  have h3 : y / (Nat.log2 y + 1) + 1 ≤ (4 * cT + 5) * (x / (Nat.log2 x + 1) + 1) := by
    have h0 : 0 ≤ x / (Nat.log2 x + 1) := Nat.zero_le _
    nlinarith
  exact (Nat.mul_le_mul_left cS h3).trans_eq (Nat.mul_assoc _ _ _).symm

/-- **Charged `ComputableInSpaceWithOutput` Hopcroft–Paul–Valiant certificate** whenever the encoded
output
length is itself bounded up to a constant by `max |encIn a| (t a) / (log₂ (...) + 1)`. -/
theorem ComputableInTimeAndSpace.computableInSpace_div_log_of_length_le
    {α β : Type*} {f : α → β} {encIn : α ↪ List Bool} {encOut : β ↪ List Bool}
    {t s : α → ℕ}
    (h : ComputableInTimeAndSpace f encIn encOut t s)
    (hlen : (fun a => (encOut (f a)).length) ≼
      fun a => max (encIn a).length (t a) /
        (Nat.log2 (max (encIn a).length (t a)) + 1)) :
    ComputableInSpaceWithOutput f encIn encOut
      fun a => max (encIn a).length (t a) /
        (Nat.log2 (max (encIn a).length (t a)) + 1) := by
  obtain ⟨T', hbig⟩ := (ComputableInO.of_bounds h (.refl t) (.refl s)).exists_space_div_log
  exact ComputableInSpaceWithOutput.of_inO (hbig.with_output_bound hlen)

end Turing.MultiTapeTM
