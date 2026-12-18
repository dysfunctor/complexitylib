/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Pebbling.Descending
public import CslibFrontier.Computability.Complexity.Classes.Time
public import CslibFrontier.Computability.Complexity.Classes.Space.Basic
public import
  CslibFrontier.Computability.Machines.Turing.MultiTape.BlockComputation.DriverCorrect
public import
  CslibFrontier.Computability.Machines.Turing.MultiTape.BlockComputation.ScheduleSearchCorrect
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pi
public import Mathlib.Algebra.Order.Floor.Div
import CslibFrontier.Computability.Pebbling.HopcroftPaulValiant
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Space.PebblingWords
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Space.SavitchWalk
import
  CslibFrontier.Computability.Machines.Turing.MultiTape.BlockComputation.DriverComputable
import
  CslibFrontier.Computability.Machines.Turing.MultiTape.BlockComputation.QueryReplaySupplierBounds
import
  CslibFrontier.Computability.Machines.Turing.MultiTape.BlockComputation.QueryReplaySupplierTotal
import
  CslibFrontier.Computability.Machines.Turing.MultiTape.BlockComputation.InitialChunkCorrect
import
  CslibFrontier.Computability.Machines.Turing.MultiTape.BlockComputation.ScheduleReadSearchSpace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Pi
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.BitWord
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.ListSlice
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.NatPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.NatSize
import
  CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.QueryMachine.CallBounds
import
  CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.QueryMachine.FirstHalt
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinarySizeFacts
import CslibFrontier.Computability.Machines.Turing.MultiTape.Run
import CslibFrontier.Foundations.Data.List.SortedAssoc
import CslibFrontier.Foundations.Data.Nat.BinarySize
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.NatLog
import CslibFrontier.Tactic.Space
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Time-versus-space via Hopcroft–Paul–Valiant pebbling (`DTIME(t) ⊆ DSPACE(t / log₂ t)`)

This module supplies direct native `MultiTapeTM` consumers of the Hopcroft–Paul–Valiant black
pebbling upper bound [HopcroftPaulValiant1977], connecting `Cslib.Pebbling.HopcroftPaulValiant`,
`Cslib.Pebbling.Descending`, `Cslib.Reachability.Walk`, and `Turing.MultiTapePTM.BlockComputation`:

1. **Integer pebbling budget & descending-DAG evaluator:** `Cslib.Complexity.hpvPebbleBudget` turns
   the real-valued black-pebbling bound of [HopcroftPaulValiant1977] into a pure integer pebble
   budget computable natively in `O(log N)` space, yielding a generic descending-DAG evaluator
   (`Cslib.Complexity.computableInSpace_eval_descending_of_hopcroftPaulValiant`) using Savitch's
   recursive pebbling walk (`Cslib.Reachability.Walk`) [Savitch1970] in space
   `O_d(|p| + N² + (N / (Nat.log2 N + 1)) * (B + Nat.log2 N + 1) + S_g)`.
2. **Classic `t / log₂ t` simulation (`DTIME(t) ⊆ DSPACE(t / log₂ t)`):** Setting dyadic block
   width `b = 2 ^ (2 * T.size / 3)` (`≈ T^(2/3)`) and horizon `q = ⌈T / b⌉` (`≈ T^(1/3)`),
   the evaluator runs on `QueryMachine` over read-only input `w`, replaying checked block intervals
   with `QueryReplay.Supplier.prepareWords` and `hpvPebbleBudget (3 * k + 1) (q + 1)` pebbles.
   Since `(q + 1)² ≤ O(b) ≤ o(T / log₂ T)` and `(q / log₂ q) · b = Θ(T / log₂ T)`, this gives an
   independent, pure-pebbling proof of `DTIME enc t ⊆ DSPACE enc (t / (log₂ t + 1))` for any
   function `t` satisfying `∀ n, n ≤ t n` (`DTIME_subset_DSPACE_div_log_via_pebbling`), without
   time-constructibility or Tree Evaluation (`O(√(t log t))`) machinery.

## Scope

* `Cslib.Complexity.DTIME_subset_DSPACE_sqrt` (in
  `CslibFrontier/Computability/Complexity/Classes/TimeSpace/Williams.lean`) establishes the stronger
  `O(√(t log t))` inclusion via packed Tree Evaluation ([Williams2025]); this module preserves the
  classic Hopcroft–Paul–Valiant pure-pebbling path (`O(t / log₂ t)`) [HopcroftPaulValiant1977] and
  completes the descending-DAG stack (`Descending` / `PebblingWords` / `SavitchWalk`) with native
  `ComputableInSpaceWithOutput` and `MultiTapeTM` theorems.
* Time-constructibility of `t` is not assumed: `BlockComputation.Driver` guesses candidate runtime
  bounds directly from `w.length`.

## Main definitions

* `Cslib.Complexity.hpvPebbleBudget`: pure integer pebble budget for descending DAGs.
* `Cslib.Complexity.hpvBlockWidth`, `Cslib.Complexity.hpvHorizon`,
  `Cslib.Complexity.hpvParameters`: dyadic block width `2 ^ (2 * T.size / 3)` and horizon `⌈T / b⌉`.
* `Cslib.Complexity.hpvEvaluator`: `ScheduleSearch.Evaluator` replaying block intervals along a
  Hopcroft–Paul–Valiant pebbling walk.

## Main results

* `Cslib.Complexity.blackPebblable_descending_hpvPebbleBudget`: every vertex of a descending
  in-degree-`≤ d` DAG is black-pebblable with `hpvPebbleBudget d N` pebbles.
* `Cslib.Complexity.computableInSpace_eval_descending_of_hopcroftPaulValiant`: generic native
  `ComputableInSpaceWithOutput` evaluation of descending DAGs in Hopcroft–Paul–Valiant space.
* `Cslib.Complexity.DTIME_subset_DSPACE_div_log_via_pebbling`: pure-pebbling simulation
  `DTIME enc t ⊆ DSPACE enc (fun n => t n / (Nat.log2 (t n) + 1))` whenever `∀ n, n ≤ t n`.

## References

* [J. Hopcroft, W. Paul, L. Valiant, *On time versus space*][HopcroftPaulValiant1977].
* [W. J. Savitch, *Relationships between nondeterministic and deterministic tape
  complexities*][Savitch1970].
* [R. R. Williams, *Simulating Time With Square-Root Space*][Williams2025].
-/

public section

open Turing Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpaceWithOutput
open Turing.MultiTapePTM.BlockComputation

namespace Cslib.Complexity

open Cslib.Pebbling Cslib.Reachability
open scoped ScheduleSearch ScheduleRead QueryReplay.Assignments QueryReplay.Supplier

attribute [local fun_prop] Descending.budget_diffIndex Descending.budget_getD_diffIndex
  Descending.budget_lookup Descending.budget_erase

@[local fun_prop]
private theorem budget_bitsBne {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {u v : α → List Bool} (hu : ComputableInSpaceWithOutput u encIn encBits Bs)
    (hv : ComputableInSpaceWithOutput v encIn encBits Bs) :
    ComputableInSpaceWithOutput (fun x => u x != v x) encIn encBool Bs :=
  (budget_boolNot (budget_decideEq hu hv)).of_enc_eq fun x =>
    congrArg encBool <| Bool.eq_iff_iff.mpr (by simp [bne])

/-! ### Integer pebbling budget and Hopcroft–Paul–Valiant bridge -/

/-- Pure integer pebble budget matching Hopcroft–Paul–Valiant's `O(d² N / log₂ N)` bound while
staying capped at `N` (`0` when `N < 2` or `d = 0`). -/
def hpvPebbleBudget (d N : ℕ) : ℕ :=
  min N (d * (2 * d + 10) * N / Nat.log2 N)

theorem hpvPebbleBudget_eq (d N : ℕ) :
    hpvPebbleBudget d N = min N (d * (2 * d + 10) * N / Nat.log2 N) := by
  rw [hpvPebbleBudget]

theorem hpvPebbleBudget_le (d N : ℕ) : hpvPebbleBudget d N ≤ N := by
  rw [hpvPebbleBudget_eq]
  exact Nat.min_le_left _ _

theorem hpvPebbleBudget_le_div_log2 (d N : ℕ) :
    hpvPebbleBudget d N ≤ d * (2 * d + 10) * N / Nat.log2 N := by
  rw [hpvPebbleBudget_eq]
  exact Nat.min_le_right _ _

/-- Relating `Nat.log2 N` and `Nat.log2 N + 1`: for every `d` and `N`,
`hpvPebbleBudget d N ≤ 2 * d * (2 * d + 10) * (N / (Nat.log2 N + 1)) + d * (2 * d + 10)`. -/
theorem hpvPebbleBudget_le_mul_div (d N : ℕ) :
    hpvPebbleBudget d N ≤
      2 * d * (2 * d + 10) * (N / (Nat.log2 N + 1)) + d * (2 * d + 10) := by
  rcases lt_or_ge N 2 with hN2 | hN2
  · have hdiv : hpvPebbleBudget d N ≤ 1 := (hpvPebbleBudget_le d N).trans (by omega)
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp [hpvPebbleBudget_eq]
    · have : 1 ≤ d * (2 * d + 10) := Nat.mul_pos hd (by omega)
      omega
  · have hlog_pos : 1 ≤ Nat.log2 N := by
      have := Nat.lt_size.mpr (by omega : 2 ^ 1 ≤ N)
      rw [Nat.log2_eq_size_sub_one]; omega
    set L := Nat.log2 N
    set q := N / (L + 1)
    have hN_le : N ≤ (2 * q + 1) * L := by
      have hdecomp : N = (L + 1) * q + N % (L + 1) := (Nat.div_add_mod N (L + 1)).symm
      have hmod : N % (L + 1) < L + 1 := Nat.mod_lt N (by omega)
      have hmul : (L + 1) * q ≤ (2 * L) * q := Nat.mul_le_mul_right q (by omega)
      linarith only [hdecomp, hmod, hmul]
    have hmul_le : d * (2 * d + 10) * N ≤ L * (d * (2 * d + 10) * (2 * q + 1)) :=
      (Nat.mul_le_mul_left _ hN_le).trans_eq (by ring)
    exact (hpvPebbleBudget_le_div_log2 d N).trans
      ((Nat.div_le_of_le_mul hmul_le).trans_eq (by ring))

/-- `Nat.log2` is natively computable in linear encoded-input space. -/
@[local fun_prop]
private theorem natLog2_inSpace :
    ComputableInSpaceWithOutput Nat.log2 encNat encNat (fun n => (encNat n).length) :=
  (budget_natPred natSize).of_enc_eq fun n => by rw [Nat.log2_eq_size_sub_one]

/-- `hpvPebbleBudget d` is natively computable in linear encoded-input space. -/
@[local fun_prop]
theorem hpvPebbleBudget_inSpace (d : ℕ) :
    ComputableInSpaceWithOutput (hpvPebbleBudget d) encNat encNat (fun N => (encNat N).length) := by
  space [hpvPebbleBudget]

/-- Bridge from Hopcroft–Paul–Valiant's real-valued bound to `BlackPebblable` at integer budget
`hpvPebbleBudget d N` on descending in-degree-`≤ d` DAGs (`1 ≤ d`, `2 ≤ N`). -/
theorem blackPebblable_descending_hpvPebbleBudget {d N : ℕ} (hd1 : 1 ≤ d) (hN : 2 ≤ N)
    {child : ℕ → Fin d → ℕ} (hchild : ∀ i, 0 < i → ∀ a, child i a < i) (v : Fin N) :
    BlackPebblable (Descending.graph child) (hpvPebbleBudget d N) v := by
  have hG := Descending.wellFounded_graph (N := N) child hchild
  have ⟨hfin, hreal⟩ := blackPebblingPrice_hopcroftPaulValiant hG hd1
    (Descending.ncard_graph_adj_le child) (by simpa only [Fintype.card_fin] using hN) v
  rw [Fintype.card_fin] at hreal
  have hcap_enat : blackPebblingPrice (Descending.graph child) v ≤ N := by
    simpa only [Fintype.card_fin] using blackPebblingPrice_le_fintypeCard hG v
  have hcap : (blackPebblingPrice (Descending.graph child) v).toNat ≤ N :=
    ENat.toNat_le_of_le_natCast hcap_enat
  have hlog_pos : 1 ≤ Nat.log2 N := by
    have := Nat.lt_size.mpr (by omega : 2 ^ 1 ≤ N)
    rw [Nat.log2_eq_size_sub_one]
    omega
  have hlog_le : (Nat.log2 N : ℝ) ≤ Real.logb 2 (N : ℝ) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by exact_mod_cast (by omega : 0 < N)),
      Real.rpow_natCast]
    exact_mod_cast Nat.log2_self_le (by omega : N ≠ 0)
  have hlog_rpos : (0 : ℝ) < Nat.log2 N := by exact_mod_cast hlog_pos
  have hdiv_le := div_le_div_of_nonneg_left (a := ((d * (2 * d + 10) * N : ℕ) : ℝ))
    (by exact_mod_cast Nat.zero_le _) hlog_rpos hlog_le
  have hmul_real : (((blackPebblingPrice (Descending.graph child) v).toNat * Nat.log2 N : ℕ) : ℝ) ≤
      ((d * (2 * d + 10) * N : ℕ) : ℝ) := by
    push_cast at hdiv_le ⊢
    exact (le_div_iff₀ hlog_rpos).mp (hreal.trans hdiv_le)
  have hnat_div : (blackPebblingPrice (Descending.graph child) v).toNat ≤
      d * (2 * d + 10) * N / Nat.log2 N :=
    (Nat.le_div_iff_mul_le hlog_pos).mpr (Nat.cast_le.mp hmul_real)
  exact (blackPebblable_blackPebblingPrice hfin).mono (le_min hcap hnat_div)

/-! ### Generic Hopcroft–Paul–Valiant evaluator for descending DAGs -/

private theorem diffIndex_le_length (u v : List Bool) :
    Descending.diffIndex u v ≤ u.length := by
  unfold Descending.diffIndex
  cases hf : (List.range u.length).find? fun i => u.getD i false != v.getD i false with
  | none => exact le_rfl
  | some j => exact (List.mem_range.mp (List.mem_of_find?_eq_some hf)).le

private theorem lookup_eq_of_joint_walk {d : ℕ} (edge : List Bool → List Bool → Bool)
    (child : ℕ → Fin d → ℕ) (gates : ℕ → (Fin d → List Bool) → List Bool)
    (source : List Bool) (pebbles N : ℕ)
    (value : ℕ → List Bool)
    (hchild : ∀ i, 0 < i → ∀ a, child i a < i)
    (hzero : value 0 = source)
    (hsucc : ∀ i, 0 < i → i < N → value i = gates i fun a => value (child i a))
    (edge_eq : edge = wordStep (Descending.ready child) pebbles)
    {v : Fin N}
    (hreach : Reachability.reach edge N N (List.replicate N false)
      (Cslib.BitString.indicatorList {v}) = true) :
    let initS : Walk.State × List (ℕ × List Bool) :=
      ((List.replicate N false, [(Cslib.BitString.indicatorList {v}, N)]), [])
    let stepFn : Walk.State × List (ℕ × List Bool) → Walk.State × List (ℕ × List Bool) :=
      fun (st, tbl) =>
        let st' := Walk.step edge N st
        (st', Descending.tableStep child gates source pebbles st.1 st'.1 tbl)
    (((stepFn^[2 ^ (N + 1) - 1] initS).2).lookup (v : ℕ)) = some (value v) := by
  intro initS stepFn
  let ws : ℕ → List Bool := fun j => ((Walk.step edge N)^[j] initS.1).1
  let ts : ℕ → List (ℕ × List Bool) := fun j => (stepFn^[j] initS).2
  have hfst (j : ℕ) : (stepFn^[j] initS).1 = (Walk.step edge N)^[j] initS.1 :=
    Function.Semiconj.iterate_right (f := Prod.fst) (fun _ => rfl) j initS
  refine Descending.lookup_eq_of_tableStep (s := pebbles) child gates source hchild hzero hsucc
    ws ts (2 ^ (N + 1) - 1)
    (fun j _ => (Walk.width_iterate edge (w := N) (s := initS.1)
      ⟨List.length_replicate, by simp [initS]⟩ j).1)
    rfl (fun j _ => by
      subst edge_eq
      exact (Walk.eq_or_edge_iterate (d := N) List.length_replicate
        (Cslib.BitString.length_indicatorList _) hreach j).imp Eq.symm id)
    rfl (fun j _ => by
      dsimp only [ws, ts]
      rw [Function.iterate_succ_apply']
      dsimp only [stepFn]
      rw [hfst j, Function.iterate_succ_apply'])
    (by dsimp only [ws]; rw [Walk.iterate_step_run])

private theorem holds_joint_walk {d : ℕ} (edge : List Bool → List Bool → Bool)
    (child : ℕ → Fin d → ℕ) (gates : ℕ → (Fin d → List Bool) → List Bool)
    (source : List Bool) (pebbles N : ℕ) (value : ℕ → List Bool)
    (hchild : ∀ i, 0 < i → ∀ a, child i a < i)
    (hzero : value 0 = source)
    (hsucc : ∀ i, 0 < i → i < N → value i = gates i fun a => value (child i a))
    (edge_eq : edge = wordStep (Descending.ready child) pebbles)
    {v : Fin N}
    (hreach : Reachability.reach edge N N (List.replicate N false)
      (Cslib.BitString.indicatorList {v}) = true) (j : ℕ) :
    let initS : Walk.State × List (ℕ × List Bool) :=
      ((List.replicate N false, [(Cslib.BitString.indicatorList {v}, N)]), [])
    let stepFn : Walk.State × List (ℕ × List Bool) → Walk.State × List (ℕ × List Bool) :=
      fun (st, tbl) =>
        let st' := Walk.step edge N st
        (st', Descending.tableStep child gates source pebbles st.1 st'.1 tbl)
    Descending.Holds (N := N) value
      (Cslib.BitString.supportOfList N
        (((Walk.step edge N)^[j]
          (List.replicate N false, [(Cslib.BitString.indicatorList {v}, N)])).1))
      ((stepFn^[j] initS).2) ∧
    ((stepFn^[j] initS).2).length ≤ pebbles := by
  intro initS stepFn
  have hfst (k : ℕ) : (stepFn^[k] initS).1 = (Walk.step edge N)^[k] initS.1 :=
    Function.Semiconj.iterate_right (f := Prod.fst) (fun _ => rfl) k initS
  induction j with
  | zero =>
    exact ⟨by simpa [initS, ← Cslib.BitString.indicatorList_empty] using Descending.holds_nil,
      Nat.zero_le _⟩
  | succ j ih =>
    have hw (k : ℕ) := (Walk.width_iterate edge (w := N) (s := initS.1)
      ⟨List.length_replicate, by simp [initS]⟩ k).1
    have he := (Walk.eq_or_edge_iterate (d := N) (u := List.replicate N false)
      (v := Cslib.BitString.indicatorList {v}) List.length_replicate
      (Cslib.BitString.length_indicatorList _) hreach j).imp Eq.symm id
    subst edge_eq
    have hw2 := hw (j + 1)
    rw [Function.iterate_succ_apply' (Walk.step _ N) j] at hw2 he
    have hstep_snd : (stepFn^[j + 1] initS).2 =
        Descending.tableStep child gates source pebbles (stepFn^[j] initS).1.1
          (Walk.step _ N (stepFn^[j] initS).1).1 (stepFn^[j] initS).2 :=
      congrArg Prod.snd (Function.iterate_succ_apply' stepFn j initS)
    rw [hstep_snd, hfst j, Function.iterate_succ_apply']
    exact ⟨Descending.holds_tableStep_of_wordStep child gates source hchild hzero hsucc
      (hw j) hw2 he ih.1, Descending.length_tableStep_le child gates source ih.2⟩

private theorem length_encTable_bound {N : ℕ} (value : ℕ → List Bool)
    {C : Finset (Fin N)} {tbl : List (ℕ × List Bool)}
    (hholds : Descending.Holds value C tbl) {B : ℕ}
    (hB : ∀ i < N, (value i).length ≤ B) :
    (Descending.encTable tbl).length ≤ tbl.length * (4 * N.size + 2 * B + 3) := by
  refine (length_encList_le (encProd encNat encBits) tbl (b := 2 * N.size + B + 1)
    fun q hq => ?_).trans_eq (by ring)
  obtain ⟨v, _, hv⟩ := (hholds.mem_keys q.1).1 (List.mem_map_of_mem hq)
  have hq1 : (encNat q.1).length ≤ N.size := by
    rw [← hv]
    exact (length_encNat_mono (Nat.le_of_lt v.isLt)).trans (by rw [length_encNat_eq_size])
  have hq2 : q.2.length ≤ B := by rw [hholds.value_eq q hq, ← hv]; exact hB v v.isLt
  enc_len

private abbrev IndState := ℕ × ℕ × List Bool

private noncomputable def encIndState : IndState ↪ List Bool :=
  encProd encNat (encProd encNat encBits)

private def indStep (s : IndState) : IndState :=
  (s.1, s.2.1 + 1, s.2.2 ++ [decide (s.2.1 = s.1)])

private theorem iterate_indStep (t k : ℕ) :
    indStep^[k] (t, 0, []) = (t, k, List.ofFn fun i : Fin k => decide (i.val = t)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, indStep, List.ofFn_succ_last]
    rfl

private theorem indStep_inSpace :
    ComputableInSpaceWithOutput indStep encIndState encIndState (fun s => (encIndState s).length) :=
      by
  space [indStep]

private theorem singletonWord_inSpace :
    ComputableInSpaceWithOutput (fun q : ℕ × ℕ => List.ofFn fun i : Fin q.1 => decide (i.val = q.2))
      (encProd encNat encNat) encBits
      fun q => q.1 + (encProd encNat encNat q).length + 1 := by
  have hbound (q : ℕ × ℕ) (k : ℕ) (hk : k ≤ q.1) :
      (encIndState (indStep^[k] (q.2, 0, []))).length ≤
        3 * (q.1 + (encProd encNat encNat q).length + 1) := by
    have hk_le := length_encNat_mono hk
    enc_len [iterate_indStep, encIndState, List.length_ofFn]
  have hiter := ComputableInSpaceWithOutput.iterate (fst encNat encNat)
    (by space : ComputableInSpaceWithOutput (fun q : ℕ × ℕ => (q.2, 0, ([] : List Bool)))
      (encProd encNat encNat) encIndState fun q => (encProd encNat encNat q).length)
    indStep_inSpace hbound hbound
  refine (hiter.snd'.snd'.weaken (.of_le_linear 12 12 fun q => by enc_len)).of_enc_eq fun q => ?_
  rw [iterate_indStep]

private theorem indicatorSingleton_eq_ofFn {n t : ℕ} (ht : t < n) :
    Cslib.BitString.indicatorList {⟨t, ht⟩} =
      List.ofFn fun i : Fin n => decide (i.val = t) := by
  refine List.ext_getElem (by simp) fun j hj _ => ?_
  simp only [Cslib.BitString.indicatorList, List.getElem_ofFn, Finset.mem_singleton, Fin.ext_iff]

private theorem budget_pi {α Index Value : Type} [Fintype Index]
    {encIn : α ↪ List Bool} {enc : Value ↪ List Bool} {values : α → Index → Value} {Bs : α → ℕ}
    (hIn : (fun a => (encIn a).length) ≼ Bs)
    (hvalues : ∀ i, ComputableInSpaceWithOutput (fun a => values a i) encIn enc Bs) :
    ComputableInSpaceWithOutput values encIn (encPi enc) Bs := by
  classical
  choose T hT using fun i => (hvalues i).exists_inO
  refine (of_inO (ComputableInOWithOutput.pi hT)).weaken (hIn.add ⟨Fintype.card Index, fun a => ?_⟩)
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  exact Nat.mul_le_mul_left _ (Nat.le_succ _)

private theorem lookup_length_le_encTable (t : List (ℕ × List Bool)) (k : ℕ) :
    ((t.lookup k).getD []).length ≤ (Descending.encTable t).length := by
  cases hl : t.lookup k with
  | none => simp
  | some w =>
    have hle : ((encProd encNat encBits) (k, w)).length ≤ (Descending.encTable t).length :=
      length_le_encList_of_mem _ (List.mem_of_lookup_eq_some hl)
    enc_len [Option.getD_some] at hle ⊢

/-- Parameter pair `(input, pebbles)` for descending-DAG pebbling walks. -/
private structure DagParam (α : Type) where
  /-- Outer problem instance. -/
  input : α
  /-- Pebble budget `s`. -/
  pebbles : ℕ

/-- Right-nested `encProd` layout for `DagParam α`: `encProd encP encNat` in field order
`(input, pebbles)`, with `pebbles` in binary (`encNat`). Bit-for-bit identical to the former
private tuple encoding. -/
private enc_structure encDagParam (α : Type) (encP : α ↪ List Bool) : DagParam α where
  input : encP,
  pebbles : encNat

/-- Joint walk-and-table state `(param, width, walk, table)` for descending-DAG evaluation. -/
private structure DagRT (α : Type) where
  /-- Outer instance and pebble budget `(input, pebbles)`. -/
  param : DagParam α
  /-- Number of DAG nodes `N` (encoded in unary). -/
  width : ℕ
  /-- Current Savitch pebbling-walk state. -/
  walk : Walk.State
  /-- Currently pebbled `(vertex, value)` table. -/
  table : List (ℕ × List Bool)

/-- Right-nested `encProd` layout for `DagRT α`:
`encProd (encDagParam α encP) (encProd encUnary (encProd Walk.encState Descending.encTable))` in
field order `(param, width, walk, table)`, with `width` in unary (`encUnary`). Purely private
flattened helper layout; no public encoded words change. -/
private enc_structure encDagRT (α : Type) (encP : α ↪ List Bool) : DagRT α where
  param : (encDagParam α encP),
  width : encUnary,
  walk : Walk.encState,
  table : Descending.encTable

private instance {α : Type} [Inhabited α] : Inhabited (DagRT α) :=
  ⟨⟨⟨default, 0⟩, 0, ([], []), []⟩⟩

/-- Intermediate joint-step pair `(prev, nextWalk)` pairing the pre-step `DagRT` state with the
post-step `Walk.State` produced by `Walk.roundStep`. -/
private structure DagY (α : Type) where
  /-- Pre-step walk-and-table state. -/
  prev : DagRT α
  /-- Next `Walk.State` produced by one Savitch walk step. -/
  nextWalk : Walk.State

/-- Right-nested `encProd` layout for `DagY α`: `encProd (encDagRT α encP) Walk.encState` in field
order `(prev, nextWalk)`. Purely private flattened helper layout; no public encoded words
change. -/
private enc_structure encDagY (α : Type) (encP : α ↪ List Bool) : DagY α where
  prev : (encDagRT α encP),
  nextWalk : Walk.encState

private noncomputable def dagRoundMid {α : Type} (edge : DagParam α → List Bool → List Bool → Bool)
    (x : DagRT α) : DagY α :=
  ⟨x, (Walk.roundStep edge ((x.param, x.width), x.walk)).2⟩

private noncomputable def dagRoundSpace {α : Type} (encP : α ↪ List Bool)
    (Se : DagParam α × List Bool × List Bool → ℕ) (x : DagRT α) : ℕ :=
  (encDagRT α encP x).length + (Walk.topLevel x.walk + 1) * (Walk.topLevel x.walk + x.width + 1) +
    Reachability.edgeMax Se x.param x.width

private noncomputable def dagUpdate {α : Type} {d : ℕ} (child : α → ℕ → Fin d → ℕ)
    (gates : α → ℕ → (Fin d → List Bool) → List Bool) (source : α → List Bool)
    (y : DagY α) : DagRT α :=
  let p := y.prev.param.input
  let s := y.prev.param.pebbles
  let u := y.prev.walk.1
  let v := y.nextWalk.1
  ⟨y.prev.param, y.prev.width, y.nextWalk,
    Descending.tableStep (child p) (gates p) (source p) s u v y.prev.table⟩

private noncomputable def dagJointStep {α : Type} {d : ℕ}
    (edge : DagParam α → List Bool → List Bool → Bool) (child : α → ℕ → Fin d → ℕ)
    (gates : α → ℕ → (Fin d → List Bool) → List Bool) (source : α → List Bool)
    (x : DagRT α) : DagRT α :=
  dagUpdate child gates source (dagRoundMid edge x)

private theorem dagJointStep_eq {α : Type} {d : ℕ}
    (edge : DagParam α → List Bool → List Bool → Bool) (child : α → ℕ → Fin d → ℕ)
    (gates : α → ℕ → (Fin d → List Bool) → List Bool) (source : α → List Bool)
    (param : DagParam α) (width : ℕ) (walk : Walk.State) (tbl : List (ℕ × List Bool)) :
    dagJointStep edge child gates source ⟨param, width, walk, tbl⟩ =
      ⟨param, width, Walk.step (edge param) width walk,
        Descending.tableStep (child param.input) (gates param.input) (source param.input)
          param.pebbles walk.1 (Walk.step (edge param) width walk).1 tbl⟩ := rfl

private theorem dagRoundMid_inSpace {α : Type} {encP : α ↪ List Bool}
    {edge : DagParam α → List Bool → List Bool → Bool}
    {Te Se : DagParam α × List Bool × List Bool → ℕ}
    (hedge : ComputableInOWithOutput (fun (p, u, v) => edge p u v)
      (Reachability.encEdgeArgs (encDagParam α encP)) encBool Te Se) :
    ComputableInSpaceWithOutput (dagRoundMid edge) (encDagRT α encP) (encDagY α encP)
      (dagRoundSpace encP Se) := by
  have hlen : (fun x : DagRT α => (encDagRT α encP x).length) ≼ dagRoundSpace encP Se :=
    .of_le fun x => by simp only [dagRoundSpace]; omega
  have hnext : ComputableInSpaceWithOutput
      (fun x : DagRT α => (Walk.roundStep edge ((x.param, x.width), x.walk)).2)
      (encDagRT α encP) Walk.encState (dagRoundSpace encP Se) :=
    snd' (budget_comp (Walk.computableInSpace_roundStep (encP := encDagParam α encP) hedge)
      (by space) ⟨2, fun x => by
        have hl : (Walk.encRound (encDagParam α encP) ((x.param, x.width), x.walk)).length ≤
            2 * (encDagRT α encP x).length := by
          enc_len [Walk.encRound, encDagRT_apply, encDagRTFields]
        simp only [dagRoundSpace]; omega⟩)
  space [dagRoundMid]

private theorem dagUpdate_inSpace {α : Type} {encP : α ↪ List Bool} {d : ℕ} (hd1 : 1 ≤ d)
    (child : α → ℕ → Fin d → ℕ) (gates : α → ℕ → (Fin d → List Bool) → List Bool)
    (source : α → List Bool) (Sg : α → ℕ)
    (hchild_in : ∀ a, ComputableInSpaceWithOutput (fun q : α × ℕ => child q.1 q.2 a)
      (encProd encP encNat) encNat fun q => (encProd encP encNat q).length + Sg q.1)
    (hsource_in : ComputableInSpaceWithOutput source encP encBits fun p => (encP p).length + Sg p)
    (hgates_in : ComputableInSpaceWithOutput
      (fun q : α × ℕ × (Fin d → List Bool) => gates q.1 q.2.1 q.2.2)
      (encProd encP (encProd encNat (encPi encBits))) encBits
      fun q => (encProd encP (encProd encNat (encPi encBits)) q).length + Sg q.1) :
    ComputableInSpaceWithOutput (dagUpdate child gates source) (encDagY α encP) (encDagRT α encP)
      fun y => (encDagY α encP y).length + Sg y.prev.param.input + 1 := by
  have : Nonempty (Fin d) := ⟨⟨0, hd1⟩⟩
  let Sy : DagY α → ℕ := fun y => (encDagY α encP y).length + Sg y.prev.param.input + 1
  have hIn : (fun y : DagY α => (encDagY α encP y).length) ≼ Sy :=
    .of_le fun _ => by simp only [Sy]; omega
  have hp_len_le (y : DagY α) : (encP y.prev.param.input).length ≤ (encDagY α encP y).length :=
    (encDagParam_input_length_le α encP y.prev.param).trans
      ((encDagRT_param_length_le α encP y.prev).trans (encDagY_prev_length_le α encP y))
  have hi_len_le (y : DagY α) :
      (encNat (Descending.diffIndex y.prev.walk.1 y.nextWalk.1)).length ≤
        (encDagY α encP y).length := by
    have h1 := (length_encNat_mono (diffIndex_le_length y.prev.walk.1 y.nextWalk.1)).trans
      (length_encNat_le_self _)
    have hw_le := (encDagRT_walk_length_le α encP y.prev).trans (encDagY_prev_length_le α encP y)
    enc_len [Walk.encState] at hw_le ⊢
  have hsrc : ComputableInSpaceWithOutput (fun y : DagY α => source y.prev.param.input)
      (encDagY α encP) encBits Sy :=
    budget_comp hsource_in (by space) (.of_le fun y => by
      have := hp_len_le y; simp only [Sy]; omega)
  have hchildVals : ComputableInSpaceWithOutput
      (fun y : DagY α => fun a : Fin d => (y.prev.table.lookup
        (child y.prev.param.input (Descending.diffIndex y.prev.walk.1 y.nextWalk.1) a)).getD [])
      (encDagY α encP) (encPi encBits) Sy :=
    budget_pi hIn fun a => Descending.budget_lookup (by space)
      (budget_comp (hchild_in a)
        (f := fun y : DagY α =>
          (y.prev.param.input, Descending.diffIndex y.prev.walk.1 y.nextWalk.1))
        (by space) ⟨4, fun y => by
          have := hp_len_le y; have := hi_len_le y; enc_len [Sy]⟩)
  have hgates_y : ComputableInSpaceWithOutput
      (fun y : DagY α => gates y.prev.param.input (Descending.diffIndex y.prev.walk.1 y.nextWalk.1)
        fun a => (y.prev.table.lookup (child y.prev.param.input
          (Descending.diffIndex y.prev.walk.1 y.nextWalk.1) a)).getD [])
      (encDagY α encP) encBits Sy := by
    refine budget_comp hgates_in
      (f := fun y : DagY α => (y.prev.param.input, Descending.diffIndex y.prev.walk.1 y.nextWalk.1,
        fun a => (y.prev.table.lookup
          (child y.prev.param.input (Descending.diffIndex y.prev.walk.1 y.nextWalk.1) a)).getD []))
      (by space) ⟨8 * d + 12, fun y => ?_⟩
    have htbl_le : (Descending.encTable y.prev.table).length ≤ (encDagY α encP y).length :=
      (encDagRT_table_length_le α encP y.prev).trans (encDagY_prev_length_le α encP y)
    have hpi_le := length_encPi_le encBits (fun a : Fin d =>
      (y.prev.table.lookup (child y.prev.param.input
        (Descending.diffIndex y.prev.walk.1 y.nextWalk.1) a)).getD [])
      (bound := (Descending.encTable y.prev.table).length) fun _ => lookup_length_le_encTable _ _
    rw [Fintype.card_fin] at hpi_le
    have hmul : d * (2 * (Descending.encTable y.prev.table).length + 1) ≤
        2 * d * (encDagY α encP y).length + d :=
      (Nat.mul_le_mul_left d (show 2 * (Descending.encTable y.prev.table).length + 1 ≤
        2 * (encDagY α encP y).length + 1 by omega)).trans_eq (by ring)
    have h1 := hp_len_le y
    have h2 := hi_len_le y
    simp only [Sy, length_encProd]
    nlinarith only [hpi_le, hmul, h1, h2]
  unfold dagUpdate Descending.tableStep Descending.entry
  rw [show (default : List Bool) = [] from rfl]
  space

private noncomputable def dagEdgeSpace {α : Type} (encP : α ↪ List Bool) (Sg : α → ℕ)
    (q : DagParam α × List Bool × List Bool) : ℕ :=
  (encProd (encDagParam α encP) (encProd encBits encBits) q).length +
    ((encProd (encDagParam α encP) encNat (q.1, Descending.diffIndex q.2.1 q.2.2)).length +
      Sg q.1.input) +
    (encDagParam α encP q.1).length

private noncomputable def dagInit {α : Type} (d : ℕ) (N target : α → ℕ)
    (htarget : ∀ p, target p < N p) (p : α) : DagRT α :=
  ⟨⟨p, hpvPebbleBudget d (N p)⟩, N p,
    (List.replicate (N p) false,
      [(Cslib.BitString.indicatorList {⟨target p, htarget p⟩}, N p)]), []⟩

private theorem dagJointStep_inSpace {α : Type} {encP : α ↪ List Bool} {d : ℕ} (hd1 : 1 ≤ d)
    (child : α → ℕ → Fin d → ℕ) (gates : α → ℕ → (Fin d → List Bool) → List Bool)
    (source : α → List Bool) (Sg : α → ℕ)
    (hchild_in : ∀ a, ComputableInSpaceWithOutput (fun q : α × ℕ => child q.1 q.2 a)
      (encProd encP encNat) encNat fun q => (encProd encP encNat q).length + Sg q.1)
    (hsource_in : ComputableInSpaceWithOutput source encP encBits fun p => (encP p).length + Sg p)
    (hgates_in : ComputableInSpaceWithOutput
      (fun q : α × ℕ × (Fin d → List Bool) => gates q.1 q.2.1 q.2.2)
      (encProd encP (encProd encNat (encPi encBits))) encBits
      fun q => (encProd encP (encProd encNat (encPi encBits)) q).length + Sg q.1) :
    let edge : DagParam α → List Bool → List Bool → Bool := fun q u v =>
      wordStep (Descending.ready (child q.input)) q.pebbles u v
    ComputableInSpaceWithOutput (dagJointStep edge child gates source) (encDagRT α encP)
      (encDagRT α encP)
      fun x => dagRoundSpace encP (dagEdgeSpace encP Sg) x +
        ((encDagY α encP (dagRoundMid edge x)).length + Sg x.param.input + 1) := by
  intro edge
  let encParam := encDagParam α encP
  let Sc : DagParam α × ℕ → ℕ :=
    fun (q, i) => (encProd encParam encNat (q, i)).length + Sg q.input
  have hchild_p : ∀ a : Fin d,
    ComputableInSpaceWithOutput (fun q : DagParam α × ℕ => child q.1.input q.2 a)
      (encProd encParam encNat) encNat Sc := fun a => by
    have hIn : (fun q : DagParam α × ℕ => (encProd encParam encNat q).length) ≼ Sc :=
      .of_le fun ⟨⟨_, _⟩, _⟩ => by simp only [Sc]; omega
    exact budget_comp (hchild_in a) (f := fun q : DagParam α × ℕ => (q.1.input, q.2)) (by space)
      (.of_le fun ⟨⟨p, s⟩, i⟩ => by
        enc_len [Sc, encParam, encDagParam_apply, encDagParamFields])
  obtain ⟨_, hedge⟩ := (Descending.wordStep_inSpace (child := fun q : DagParam α => child q.input)
    (s := DagParam.pebbles) hchild_p (of_inO (encDagParam_pebbles_inO α encP))).exists_inO
  exact (dagUpdate_inSpace hd1 child gates source Sg hchild_in hsource_in hgates_in).comp
    (dagRoundMid_inSpace hedge)

private theorem dagJointStep_iterate_eq {α : Type} {d : ℕ}
    (edge : DagParam α → List Bool → List Bool → Bool) (child : α → ℕ → Fin d → ℕ)
    (gates : α → ℕ → (Fin d → List Bool) → List Bool) (source : α → List Bool)
    (p : α) (pebbles n : ℕ) (w0 : Walk.State) (k : ℕ) :
    let stepFn := dagJointStep edge child gates source
    let initS : DagRT α := ⟨⟨p, pebbles⟩, n, w0, []⟩
    let pairFn : Walk.State × List (ℕ × List Bool) → Walk.State × List (ℕ × List Bool) :=
      fun (st, tbl) =>
        let st' := Walk.step (edge ⟨p, pebbles⟩) n st
        (st', Descending.tableStep (child p) (gates p) (source p) pebbles st.1 st'.1 tbl)
    (stepFn^[k] initS).param = ⟨p, pebbles⟩ ∧
      (stepFn^[k] initS).width = n ∧
      (stepFn^[k] initS).walk = (Walk.step (edge ⟨p, pebbles⟩) n)^[k] w0 ∧
      ((stepFn^[k] initS).walk, (stepFn^[k] initS).table) = pairFn^[k] (w0, []) := by
  intro stepFn initS pairFn
  induction k with
  | zero => exact ⟨rfl, rfl, rfl, rfl⟩
  | succ k ih =>
    rcases hcur : stepFn^[k] initS with ⟨param, width, walk, tbl⟩
    rw [hcur] at ih
    dsimp only at ih
    obtain ⟨rfl, rfl, hwalk, hpair⟩ := ih
    rw [Function.iterate_succ_apply' stepFn, hcur]
    dsimp only [stepFn]
    rw [dagJointStep_eq, Function.iterate_succ_apply' (Walk.step _ _),
      Function.iterate_succ_apply' pairFn, ← hpair, hwalk]
    exact ⟨rfl, rfl, rfl, rfl⟩

private theorem dagJointStep_iterate_state_bound {α : Type} {encP : α ↪ List Bool} {d : ℕ}
    (N target : α → ℕ) (hN : ∀ p, 2 ≤ N p) (htarget : ∀ p, target p < N p)
    (child : α → ℕ → Fin d → ℕ) (hchild : ∀ p i, 0 < i → ∀ a, child p i a < i)
    (gates : α → ℕ → (Fin d → List Bool) → List Bool) (source : α → List Bool)
    (value : α → ℕ → List Bool)
    (hzero : ∀ p, value p 0 = source p)
    (hsucc : ∀ p i, 0 < i → i < N p → value p i = gates p i fun a => value p (child p i a))
    (B Sg : α → ℕ) (hval_len : ∀ p i, i < N p → (value p i).length ≤ B p)
    (p : α)
    (hreach : Reachability.reach (fun u v => wordStep (Descending.ready (child p))
        (hpvPebbleBudget d (N p)) u v) (N p) (N p) (List.replicate (N p) false)
      (Cslib.BitString.indicatorList {⟨target p, htarget p⟩}) = true) (j : ℕ) :
    let edge : DagParam α → List Bool → List Bool → Bool := fun q u v =>
      wordStep (Descending.ready (child q.input)) q.pebbles u v
    let S_out := (encP p).length + (N p) ^ 2 +
      hpvPebbleBudget d (N p) * (B p + Nat.log2 (N p) + 1) + Sg p + 1
    let cur := (dagJointStep edge child gates source)^[j] (dagInit d N target htarget p)
    (encDagRT α encP cur).length ≤ 100 * S_out ∧ Walk.topLevel cur.walk ≤ N p := by
  intro edge S_out cur
  let w0 : Walk.State := (List.replicate (N p) false,
    [(Cslib.BitString.indicatorList {⟨target p, htarget p⟩}, N p)])
  obtain ⟨(hpar : cur.param = _), (hwid : cur.width = _), (hwalk : cur.walk = _),
      (hpair : (cur.walk, cur.table) = _)⟩ :=
    dagJointStep_iterate_eq edge child gates source p (hpvPebbleBudget d (N p)) (N p) w0 j
  have hhw := Walk.width_iterate (edge ⟨p, hpvPebbleBudget d (N p)⟩) (w := N p) (s := w0)
    ⟨List.length_replicate, by simp [w0]⟩ j
  have hhd := Walk.levelsLE_iterate (edge ⟨p, hpvPebbleBudget d (N p)⟩) (N p) (s := w0)
    (Walk.levelsLE_singleton (N p) _) j
  have hsl : (Walk.encState cur.walk).length ≤ 24 * (N p) ^ 2 := by
    have h1 := hwalk.symm ▸ Walk.length_encState_le hhw hhd
    nlinarith only [h1, hN p]
  have hpeb_sz : (encNat (hpvPebbleBudget d (N p))).length ≤ N p :=
    (length_encNat_mono (hpvPebbleBudget_le d (N p))).trans (length_encNat_le_self _)
  have hholds := holds_joint_walk (edge ⟨p, hpvPebbleBudget d (N p)⟩) (child p) (gates p)
    (source p) (hpvPebbleBudget d (N p)) (N p) (value p) (hchild p) (hzero p) (hsucc p)
    rfl hreach j
  have htbl_len : (Descending.encTable cur.table).length ≤
      7 * (hpvPebbleBudget d (N p) * (B p + Nat.log2 (N p) + 1)) := by
    have h1 : (Descending.encTable cur.table).length ≤
        hpvPebbleBudget d (N p) * (4 * (N p).size + 2 * B p + 3) := by
      rw [show cur.table = _ from congrArg Prod.snd hpair]
      exact (length_encTable_bound (value p) hholds.1 (hval_len p)).trans
        (Nat.mul_le_mul_right _ hholds.2)
    have hlogN : (N p).size = Nat.log2 (N p) + 1 := by
      have := Nat.log2_eq_size_sub_one (N p)
      have := Nat.size_pos.mpr (by have := hN p; omega : 0 < N p)
      omega
    rw [hlogN] at h1
    exact h1.trans ((Nat.mul_le_mul_left _
      (show 4 * (Nat.log2 (N p) + 1) + 2 * B p + 3 ≤ 7 * (B p + Nat.log2 (N p) + 1) by omega))
      |>.trans_eq (by ring))
  have hNsq : N p ≤ (N p) ^ 2 := Nat.le_self_pow (by decide) (N p)
  refine ⟨?_, hwalk.symm ▸ Walk.topLevel_le hhd⟩
  simp only [Walk.encState, length_encProd, encBits_apply] at hsl
  enc_len [encDagRT_apply, encDagRTFields, hpar, hwid, encDagParam_apply, encDagParamFields,
    S_out]

/-- Generic Hopcroft–Paul–Valiant native evaluation of a descending in-degree-`≤ d` DAG
with source at `0`, gates at positive indices `i < N p`, values of bit-width at most `B p`,
and gate/child workspace bounded by `(encP p).length + ... + Sg p`.

Time complexity is existentially quantified via Savitch's pebbling walk; space is
`O_d(|p| + (N p)² + hpvPebbleBudget d (N p) * (B p + Nat.log2 (N p) + 1) + Sg p + 1)`. -/
theorem computableInSpace_eval_descending_of_hopcroftPaulValiant
    {α : Type} {encP : α ↪ List Bool} {d : ℕ} (hd1 : 1 ≤ d)
    (N target : α → ℕ) (hN : ∀ p, 2 ≤ N p) (htarget : ∀ p, target p < N p)
    (child : α → ℕ → Fin d → ℕ) (hchild : ∀ p i, 0 < i → ∀ a, child p i a < i)
    (gates : α → ℕ → (Fin d → List Bool) → List Bool) (source : α → List Bool)
    (value : α → ℕ → List Bool)
    (hzero : ∀ p, value p 0 = source p)
    (hsucc : ∀ p i, 0 < i → i < N p → value p i = gates p i fun a => value p (child p i a))
    (B Sg : α → ℕ) (hval_len : ∀ p i, i < N p → (value p i).length ≤ B p)
    (hN_in : ComputableInSpaceWithOutput N encP encNat fun p => (encP p).length + Sg p)
    (htarget_in : ComputableInSpaceWithOutput target encP encNat fun p => (encP p).length + Sg p)
    (hchild_in : ∀ a, ComputableInSpaceWithOutput (fun q : α × ℕ => child q.1 q.2 a)
      (encProd encP encNat) encNat fun q => (encProd encP encNat q).length + Sg q.1)
    (hsource_in : ComputableInSpaceWithOutput source encP encBits fun p => (encP p).length + Sg p)
    (hgates_in : ComputableInSpaceWithOutput
      (fun q : α × ℕ × (Fin d → List Bool) => gates q.1 q.2.1 q.2.2)
      (encProd encP (encProd encNat (encPi encBits))) encBits
      fun q => (encProd encP (encProd encNat (encPi encBits)) q).length + Sg q.1) :
    ComputableInSpaceWithOutput (fun p => value p (target p)) encP encBits
      fun p => (encP p).length + (N p) ^ 2 +
        hpvPebbleBudget d (N p) * (B p + Nat.log2 (N p) + 1) + Sg p + 1 := by
  rcases isEmpty_or_nonempty α with hα | ⟨⟨p₀⟩⟩
  · exact ((const (encB := encBits) []).mono_le (fun p => isEmptyElim p)).of_enc_eq
      fun p => isEmptyElim p
  have : Inhabited α := ⟨p₀⟩
  let edge : DagParam α → List Bool → List Bool → Bool := fun q u v =>
    wordStep (Descending.ready (child q.input)) q.pebbles u v
  let stepFn := dagJointStep edge child gates source
  let S_out : α → ℕ := fun p =>
    (encP p).length + (N p) ^ 2 + hpvPebbleBudget d (N p) * (B p + Nat.log2 (N p) + 1) + Sg p + 1
  have hS_bound (p : α) : (encP p).length + Sg p ≤ S_out p ∧
      N p ≤ S_out p ∧ (encNat (N p)).length ≤ S_out p ∧ (encNat (target p)).length ≤ S_out p ∧
      N p + 1 ≤ S_out p ∧ 2 * N p ≤ (N p) ^ 2 := by
    have := length_encNat_le_self (N p)
    have := length_encNat_mono (htarget p).le
    have : 2 * N p ≤ (N p) ^ 2 := by nlinarith only [hN p]
    dsimp only [S_out]
    omega
  have hIn : (fun p => (encP p).length) ≼ S_out :=
    .of_le fun p => le_trans (Nat.le_add_right _ _) (hS_bound p).1
  have hN_s := hN_in.weaken (.of_le fun p => (hS_bound p).1)
  have htarget_s := htarget_in.weaken (.of_le fun p => (hS_bound p).1)
  have hN_unary_s : ComputableInSpaceWithOutput N encP encUnary S_out :=
    budget_comp (g := fun n : ℕ => n) (of_inO ComputableInOWithOutput.natToUnary) hN_s
      (.of_le fun p => (hS_bound p).2.1)
  have hdst_s : ComputableInSpaceWithOutput
      (fun p => Cslib.BitString.indicatorList {⟨target p, htarget p⟩}) encP encBits S_out :=
    (budget_comp singletonWord_inSpace (budget_prod hN_s htarget_s) ⟨4, fun p => by
      have := hS_bound p
      enc_len⟩).of_enc_eq fun p => by
        rw [indicatorSingleton_eq_ofFn (htarget p)]
  have hinit_s :
    ComputableInSpaceWithOutput (dagInit d N target htarget) encP (encDagRT α encP) S_out := by
    space [dagInit]
  have hreach (p : α) : Reachability.reach (edge ⟨p, hpvPebbleBudget d (N p)⟩) (N p) (N p)
      (List.replicate (N p) false)
      (Cslib.BitString.indicatorList {⟨target p, htarget p⟩}) = true :=
    (Descending.reach_wordStep_ready_iff_blackPebblable (child p)
      fun i hi hiN a => (hchild p i hi a).trans hiN).mpr
      (blackPebblable_descending_hpvPebbleBudget hd1 (hN p) (hchild p) ⟨target p, htarget p⟩)
  have hstate (p : α) (j : ℕ) := dagJointStep_iterate_state_bound (encP := encP) N target hN
    htarget child hchild gates source value hzero hsucc B Sg hval_len p (hreach p) j
  have hedgeMax (p : α) : Reachability.edgeMax (dagEdgeSpace encP Sg)
      ⟨p, hpvPebbleBudget d (N p)⟩ (N p) ≤ 24 * ((encP p).length + (N p) ^ 2 + Sg p + 1) :=
    listMax_le fun u hu => listMax_le fun v hv => by
      have hul : u.length = N p := Cslib.BitString.mem_enumList.mp hu
      have hvl : v.length = N p := Cslib.BitString.mem_enumList.mp hv
      have := ((length_encNat_mono (diffIndex_le_length u v)).trans
        (length_encNat_le_self u.length)).trans_eq hul
      have := (length_encNat_mono (hpvPebbleBudget_le d (N p))).trans (length_encNat_le_self _)
      have := (hS_bound p).2.2.2.2.2
      enc_len [dagEdgeSpace, encDagParam_apply, encDagParamFields, hul, hvl]
  let w0 (p : α) : Walk.State :=
    (List.replicate (N p) false, [(Cslib.BitString.indicatorList {⟨target p, htarget p⟩}, N p)])
  have hiter := ComputableInSpaceWithOutput.iterate (n := fun p => 2 ^ (N p + 1) - 1)
    (budget_natPred (budget_twoPow (budget_natSucc hN_s) (.of_le fun p => (hS_bound p).2.2.2.2.1)))
    hinit_s (dagJointStep_inSpace hd1 child gates source Sg hchild_in hsource_in hgates_in)
    (Q := fun p => 600 * S_out p) (B := fun p => 100 * S_out p)
    (fun p k _ => by
      set cur := stepFn^[k] (dagInit d N target htarget p) with hcur_def
      obtain ⟨hB1, htop⟩ := hstate p k
      have hcur_eq := dagJointStep_iterate_eq edge child gates source p
        (hpvPebbleBudget d (N p)) (N p) (w0 p) k
      have hpar_k : cur.param = ⟨p, hpvPebbleBudget d (N p)⟩ := hcur_eq.1
      have hwid_k : cur.width = N p := hcur_eq.2.1
      have h1 : (stepFn^[k + 1] (dagInit d N target htarget p)).walk =
          (Walk.roundStep edge ((cur.param, cur.width), cur.walk)).2 := by
        rw [Function.iterate_succ_apply', ← hcur_def]
        cases cur
        rfl
      have hr2_le := h1 ▸ (encDagRT_walk_length_le α encP _).trans (hstate p (k + 1)).1
      have htop_mul : (Walk.topLevel cur.walk + 1) * (Walk.topLevel cur.walk + N p + 1) ≤
          6 * (N p) ^ 2 := by nlinarith only [htop, hN p]
      have hemax := hedgeMax p
      dsimp only [dagRoundSpace, dagRoundMid, S_out, edge] at hB1 hr2_le ⊢
      rw [← hcur_def] at hB1
      rw [hpar_k, hwid_k] at hr2_le ⊢
      enc_len [encDagY_apply, encDagYFields] at hr2_le ⊢)
    (fun p k _ => (hstate p k).1)
  refine (Descending.budget_lookup (encDagRT_table_budget α encP (hiter.weaken
    (.of_le_linear 1200 1200 fun p => by
      have := length_encNat_le_of_lt_two_pow
        (Nat.sub_lt (Nat.pow_pos (by decide : 0 < 2)) (by decide : 0 < 1) : 2 ^ (N p + 1) - 1 < _)
      have := (hS_bound p).2.2.2.2.1
      omega))) htarget_s).of_enc_eq fun p => congrArg encBits ?_
  have h2 := congrArg Prod.snd (dagJointStep_iterate_eq edge child gates source p
    (hpvPebbleBudget d (N p)) (N p) (w0 p) (2 ^ (N p + 1) - 1)).2.2.2
  dsimp only [dagInit, w0] at h2 ⊢
  rw [h2, lookup_eq_of_joint_walk (edge ⟨p, hpvPebbleBudget d (N p)⟩) (child p) (gates p)
    (source p) (hpvPebbleBudget d (N p)) (N p) (value p) (hchild p) (hzero p) (hsucc p)
    rfl (hreach p) (v := ⟨target p, htarget p⟩), Option.getD_some]

/-- Corollary of `computableInSpace_eval_descending_of_hopcroftPaulValiant` expanding
`hpvPebbleBudget d (N p)` explicitly in terms of `N p / (Nat.log2 (N p) + 1)`. -/
theorem computableInSpace_eval_descending_of_hopcroftPaulValiant_div_log
    {α : Type} {encP : α ↪ List Bool} {d : ℕ} (hd1 : 1 ≤ d)
    (N target : α → ℕ) (hN : ∀ p, 2 ≤ N p) (htarget : ∀ p, target p < N p)
    (child : α → ℕ → Fin d → ℕ) (hchild : ∀ p i, 0 < i → ∀ a, child p i a < i)
    (gates : α → ℕ → (Fin d → List Bool) → List Bool) (source : α → List Bool)
    (value : α → ℕ → List Bool)
    (hzero : ∀ p, value p 0 = source p)
    (hsucc : ∀ p i, 0 < i → i < N p → value p i = gates p i fun a => value p (child p i a))
    (B Sg : α → ℕ) (hval_len : ∀ p i, i < N p → (value p i).length ≤ B p)
    (hN_in : ComputableInSpaceWithOutput N encP encNat fun p => (encP p).length + Sg p)
    (htarget_in : ComputableInSpaceWithOutput target encP encNat fun p => (encP p).length + Sg p)
    (hchild_in : ∀ a, ComputableInSpaceWithOutput (fun q : α × ℕ => child q.1 q.2 a)
      (encProd encP encNat) encNat fun q => (encProd encP encNat q).length + Sg q.1)
    (hsource_in : ComputableInSpaceWithOutput source encP encBits fun p => (encP p).length + Sg p)
    (hgates_in : ComputableInSpaceWithOutput
      (fun q : α × ℕ × (Fin d → List Bool) => gates q.1 q.2.1 q.2.2)
      (encProd encP (encProd encNat (encPi encBits))) encBits
      fun q => (encProd encP (encProd encNat (encPi encBits)) q).length + Sg q.1) :
    ComputableInSpaceWithOutput (fun p => value p (target p)) encP encBits
      fun p => (encP p).length + (N p) ^ 2 +
        (N p / (Nat.log2 (N p) + 1)) * (B p + Nat.log2 (N p) + 1) +
        B p + Nat.log2 (N p) + Sg p + 1 := by
  refine (computableInSpace_eval_descending_of_hopcroftPaulValiant hd1 N target hN htarget
    child hchild gates source value hzero hsucc B Sg hval_len hN_in htarget_in hchild_in
    hsource_in hgates_in).weaken ⟨2 * d * (2 * d + 10) + 1, fun p => ?_⟩
  let x := N p / (Nat.log2 (N p) + 1)
  let y := B p + Nat.log2 (N p) + 1
  let c := d * (2 * d + 10)
  have hb : hpvPebbleBudget d (N p) * y ≤ (2 * c * x + c) * y := by
    simpa only [c, x, y, Nat.mul_assoc] using
      Nat.mul_le_mul_right y (hpvPebbleBudget_le_mul_div d (N p))
  have hlin : (encP p).length + (N p) ^ 2 + Sg p + 1 ≤
      (2 * c + 1) * ((encP p).length + (N p) ^ 2 + Sg p + 1) :=
    Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have hxy : (2 * c * x + c) * y ≤ (2 * c + 1) * (x * y + y) := by
    have : c * y ≤ (2 * c + 1) * y := Nat.mul_le_mul_right y (by omega)
    have : 2 * c * (x * y) ≤ (2 * c + 1) * (x * y) := Nat.mul_le_mul_right _ (by omega)
    linarith only [‹c * y ≤ _›, ‹2 * c * (x * y) ≤ _›]
  have hfin : (encP p).length + (N p) ^ 2 + hpvPebbleBudget d (N p) * y + Sg p + 1 ≤
      (2 * c + 1) * ((encP p).length + (N p) ^ 2 + x * y + y + Sg p + 1) := by
    linarith only [hb, hlin, hxy]
  exact hfin.trans_eq (by dsimp only [c, x, y]; ring)

/-! ## Dyadic block parameters and `t / log₂ t` arithmetic -/

/-- Dyadic block width `2 ^ (2 * T.size / 3)` (`≈ T ^ (2 / 3)`) for Hopcroft–Paul–Valiant
block simulation. -/
def hpvBlockWidth (T : ℕ) : ℕ := 2 ^ (2 * T.size / 3)

/-- Number of time blocks of width `hpvBlockWidth T` needed to cover `T` steps. -/
def hpvHorizon (T : ℕ) : ℕ := T ⌈/⌉ hpvBlockWidth T

theorem hpvBlockWidth_eq (T : ℕ) : hpvBlockWidth T = 2 ^ (2 * T.size / 3) := by
  rw [hpvBlockWidth]

theorem hpvHorizon_eq (T : ℕ) : hpvHorizon T = T ⌈/⌉ hpvBlockWidth T := by
  rw [hpvHorizon]

/-- The Hopcroft–Paul–Valiant block width is positive even at `T = 0`. -/
theorem hpvBlockWidth_pos (T : ℕ) : 0 < hpvBlockWidth T := by
  rw [hpvBlockWidth_eq]
  exact Nat.pow_pos (by decide)

/-- The selected horizon covers every step of the time guess `T`. -/
theorem hpvCoverage (T : ℕ) : T ≤ hpvHorizon T * hpvBlockWidth T := by
  simpa only [hpvHorizon_eq, smul_eq_mul, Nat.mul_comm] using
    (le_smul_ceilDiv (α := ℕ) (b := T) (hpvBlockWidth_pos T))

/-- Computing `hpvBlockWidth T` takes space linear in the binary encoding of `T`. -/
theorem hpvBlockWidth_inSpace :
    ComputableInSpaceWithOutput hpvBlockWidth encNat encNat (fun T => (encNat T).length) := by
  refine (budget_natPow_variable (budget_const 2) (by space : ComputableInSpaceWithOutput
      (fun T : ℕ => 2 * T.size / 3) encNat encNat fun T => (encNat T).length)
    (.of_le_linear 4 4 fun T => ?_)).of_enc_eq fun T => by rw [hpvBlockWidth_eq]
  have hexp_le : (2 * T.size / 3).size ≤ T.size :=
    (Nat.size_le_size (by omega)).trans (Nat.size_le_self _)
  simp only [show (encNat 2).length = 2 from rfl, length_encNat_eq_size] at hexp_le ⊢
  omega

/-- Computing `hpvHorizon T` takes space linear in the binary encoding of `T`. -/
theorem hpvHorizon_inSpace :
    ComputableInSpaceWithOutput hpvHorizon encNat encNat (fun T => (encNat T).length) := by
  have _ := hpvBlockWidth_inSpace
  exact
    (by space : ComputableInSpaceWithOutput (fun T => (T + hpvBlockWidth T - 1) / hpvBlockWidth T)
    encNat encNat fun T => (encNat T).length).of_enc_eq fun T => by
      rw [hpvHorizon_eq, Nat.ceilDiv_eq_add_pred_div]

/-- Dyadic `T ^ (2 / 3)` block parameters packaged for `BlockComputation.OuterSearch`. -/
def hpvParameters : OuterSearch.Parameters where
  blockWidth := hpvBlockWidth
  horizon := hpvHorizon
  blockWidth_pos := hpvBlockWidth_pos
  coverage := hpvCoverage
  blockWidth_inSpace := hpvBlockWidth_inSpace
  horizon_inSpace := hpvHorizon_inSpace

theorem hpvParameters_blockWidth (T : ℕ) : hpvParameters.blockWidth T = hpvBlockWidth T := by
  rw [hpvParameters]

theorem hpvParameters_horizon (T : ℕ) : hpvParameters.horizon T = hpvHorizon T := by
  rw [hpvParameters]

private theorem two_pow_size_sub_one_le {n : ℕ} (hn : 0 < n) : 2 ^ (n.size - 1) ≤ n :=
  Nat.lt_size.mp (by have := Nat.size_pos.mpr hn; omega)

private theorem le_mul_div_add_of_mul_le {a c n d : ℕ} (hd : 0 < d) (h : a * d ≤ c * n) :
    a ≤ c * (n / d) + c := by
  have hn : n ≤ d * (n / d) + d := by
    have := Nat.div_add_mod n d; have := Nat.mod_lt n hd; omega
  have hmul : a * d ≤ (c * (n / d) + c) * d :=
    h.trans ((Nat.mul_le_mul_left c hn).trans_eq (by ring))
  exact Nat.le_of_mul_le_mul_right hmul hd

/-- For `0 < n`, the binary bit-length `n.size` equals `Nat.log2 n + 1`. -/
theorem natLog2_add_one_eq_size {n : ℕ} (hn : 0 < n) : Nat.log2 n + 1 = n.size := by
  have hs : 1 ≤ n.size := Nat.size_pos.mpr hn
  have hl := Nat.log2_eq_size_sub_one n
  omega

private theorem size_mul_le_two_mul_mul_size {u v : ℕ} (hu : 0 < u) (huv : u ≤ v) :
    u * v.size ≤ 2 * v * u.size := by
  have hv : 0 < v := lt_of_lt_of_le hu huv
  have hm1 : 1 ≤ u.size := Nat.size_pos.mpr hu
  rcases eq_or_lt_of_le (Nat.size_le_size huv) with heq | hlt
  · rw [heq]; exact Nat.mul_le_mul_right _ (by omega)
  · set k' := v.size - u.size - 1
    have hstep : ∀ k : ℕ, u.size + k + 1 ≤ 2 ^ k * (2 * u.size) := fun k => by
      induction k with
      | zero => omega
      | succ k ih =>
        calc
          u.size + (k + 1) + 1 ≤ 2 * (u.size + k + 1) := by omega
          _ ≤ 2 * (2 ^ k * (2 * u.size)) := Nat.mul_le_mul_left 2 ih
          _ = 2 ^ (k + 1) * (2 * u.size) := by ring
    have hpow_eq : 2 ^ u.size * 2 ^ k' = 2 ^ (v.size - 1) := by
      rw [← pow_add, show u.size + k' = v.size - 1 by omega]
    calc
      u * v.size ≤ 2 ^ u.size * (u.size + k' + 1) := by
        rw [show v.size = u.size + k' + 1 by omega]
        exact Nat.mul_le_mul_right _ (Nat.lt_size_self u).le
      _ ≤ 2 ^ u.size * (2 ^ k' * (2 * u.size)) := Nat.mul_le_mul_left _ (hstep k')
      _ = 2 ^ (v.size - 1) * (2 * u.size) := by rw [← Nat.mul_assoc, hpow_eq]
      _ ≤ v * (2 * u.size) := Nat.mul_le_mul_right _ (two_pow_size_sub_one_le hv)
      _ = 2 * v * u.size := by ring

/-- Approximate monotonicity of `u / (Nat.log2 u + 1)` up to a factor of `2` and additive `2`. -/
theorem div_log2_le_of_le {u v : ℕ} (huv : u ≤ v) :
    u / (Nat.log2 u + 1) ≤ 2 * (v / (Nat.log2 v + 1)) + 2 := by
  rcases Nat.eq_zero_or_pos u with rfl | hu
  · simp
  · have hv : 0 < v := lt_of_lt_of_le hu huv
    rw [natLog2_add_one_eq_size hu, natLog2_add_one_eq_size hv]
    have hu_le : u ≤ u.size * (2 * (v / v.size) + 2) :=
      (le_mul_div_add_of_mul_le (c := 2 * u.size) (Nat.size_pos.mpr hv)
        ((size_mul_le_two_mul_mul_size hu huv).trans_eq (by ring))).trans_eq (by ring)
    exact Nat.div_le_of_le_mul hu_le

/-- Logarithmic overhead `Nat.log2 m + 1` is linearly dominated by `m / (Nat.log2 m + 1) + 1`. -/
theorem natLog2_add_one_le_div_log2 (m : ℕ) :
    Nat.log2 m + 1 ≤ 4 * (m / (Nat.log2 m + 1)) + 4 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · rw [natLog2_add_one_eq_size hm]
    by_cases h4 : m.size ≤ 4
    · omega
    · have hsq : ∀ s : ℕ, 5 ≤ s → s ^ 2 ≤ 4 * 2 ^ (s - 1) := fun s hs => by
        induction s with
        | zero => omega
        | succ s ih =>
          rcases eq_or_lt_of_le hs with h5s | hgt
          · have : s = 4 := by omega
            subst this; norm_num
          · have h2s : (s + 1) ^ 2 ≤ 2 * s ^ 2 := by nlinarith only [hgt]
            calc
              (s + 1) ^ 2 ≤ 2 * s ^ 2 := h2s
              _ ≤ 2 * (4 * 2 ^ (s - 1)) := Nat.mul_le_mul_left 2 (ih (by omega))
              _ = 4 * 2 ^ s := by
                rw [show 2 ^ s = 2 * 2 ^ (s - 1) by rw [← pow_succ', Nat.sub_add_cancel (by omega)]]
                ring
      have hmul : m.size * m.size ≤ 4 * m :=
        (by ring : m.size * m.size = m.size ^ 2).le.trans
          ((hsq m.size (by omega)).trans (Nat.mul_le_mul_left 4 (two_pow_size_sub_one_le hm)))
      exact le_mul_div_add_of_mul_le (Nat.size_pos.mpr hm) hmul

/-- Affine scaling bound for `(c * x + d) / (Nat.log2 (c * x + d) + 1)`. -/
theorem div_log2_affine_le (c d x : ℕ) :
    (c * x + d) / (Nat.log2 (c * x + d) + 1) ≤
      c * (x / (Nat.log2 x + 1)) + c + d := by
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · simp only [zero_mul, zero_add]; exact (Nat.div_le_self _ _).trans (by omega)
  · rcases Nat.eq_zero_or_pos x with rfl | hx
    · simp only [mul_zero, zero_add]; exact (Nat.div_le_self _ _).trans (by omega)
    · have hle : x ≤ c * x + d := (Nat.le_mul_of_pos_left x hc).trans (Nat.le_add_right _ _)
      have hlog : Nat.log2 x + 1 ≤ Nat.log2 (c * x + d) + 1 := by
        rw [natLog2_add_one_eq_size hx, natLog2_add_one_eq_size (lt_of_lt_of_le hx hle)]
        exact Nat.size_le_size hle
      set L := Nat.log2 x + 1
      have hL : 1 ≤ L := Nat.succ_pos _
      have hx_le : x ≤ L * (x / L) + L := by
        have := Nat.div_add_mod x L; have := Nat.mod_lt x hL; omega
      have hmul : c * x + d ≤ L * (c * (x / L) + c + d) :=
        (Nat.add_le_add (Nat.mul_le_mul_left c hx_le) (Nat.le_mul_of_pos_right d hL)).trans_eq
          (by ring)
      exact (Nat.div_le_div_left hlog hL).trans (Nat.div_le_of_le_mul hmul)

/-- Dyadic block width `hpvBlockWidth T` is `O(T / (Nat.log2 T + 1) + 1)`. -/
theorem hpvBlockWidth_le_div_log2 (T : ℕ) :
    hpvBlockWidth T ≤ 3 * (T / (Nat.log2 T + 1)) + 3 := by
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · rw [hpvBlockWidth_eq]; decide
  · set u := T.size - 1 - 2 * T.size / 3
    have hmul : hpvBlockWidth T * T.size ≤ 3 * T := by
      rw [hpvBlockWidth_eq]
      calc
        2 ^ (2 * T.size / 3) * T.size ≤ 2 ^ (2 * T.size / 3) * (3 * (u + 1)) :=
          Nat.mul_le_mul_left _ (by omega)
        _ ≤ 2 ^ (2 * T.size / 3) * (3 * 2 ^ u) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 3 Nat.lt_two_pow_self)
        _ = 3 * 2 ^ (T.size - 1) := by
          rw [show T.size - 1 = 2 * T.size / 3 + u by omega, pow_add]; ring
        _ ≤ 3 * T := Nat.mul_le_mul_left 3 (two_pow_size_sub_one_le hT)
    rw [natLog2_add_one_eq_size hT]
    exact le_mul_div_add_of_mul_le (Nat.size_pos.mpr hT) hmul

/-- Squared dyadic block horizon `(hpvHorizon T + 1) ^ 2` is `O(T / (Nat.log2 T + 1) + 1)`. -/
theorem hpvHorizon_add_one_sq_le_div_log2 (T : ℕ) :
    (hpvHorizon T + 1) ^ 2 ≤ 48 * (T / (Nat.log2 T + 1)) + 48 := by
  set b := hpvBlockWidth T
  set m := T.size - 2 * T.size / 3
  have hT_lt : T < b * 2 ^ m := by
    calc
      T < 2 ^ T.size := Nat.lt_size_self T
      _ = b * 2 ^ m := by
        rw [show T.size = 2 * T.size / 3 + m by omega, pow_add]; simp only [b, hpvBlockWidth_eq]
  have hhor_le : hpvHorizon T ≤ 2 ^ m := by
    rw [hpvHorizon_eq, Nat.ceilDiv_eq_add_pred_div]
    change (T + b - 1) / b ≤ 2 ^ m
    exact Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by
      have : 0 < b := hpvBlockWidth_pos T; rw [Nat.mul_succ]; omega))
  have hpow : 2 ^ (2 * m) ≤ 4 * b := by
    have : 2 * m ≤ 2 * T.size / 3 + 2 := by omega
    rw [show b = 2 ^ (2 * T.size / 3) from hpvBlockWidth_eq T]; nat_log
  have hsq : (hpvHorizon T + 1) ^ 2 ≤ 16 * b :=
    calc
      (hpvHorizon T + 1) ^ 2 ≤ (2 * 2 ^ m) ^ 2 :=
        Nat.pow_le_pow_left (by have : 1 ≤ 2 ^ m := Nat.one_le_two_pow; omega) 2
      _ = 4 * 2 ^ (2 * m) := by ring
      _ ≤ 4 * (4 * b) := Nat.mul_le_mul_left 4 hpow
      _ = 16 * b := by ring
  have := hpvBlockWidth_le_div_log2 T
  omega

/-- Product of the Hopcroft–Paul–Valiant pebble factor `(hpvHorizon T + 1) / (log₂ + 1)` and block
width `hpvBlockWidth T` is bounded by `9 * (T / (Nat.log2 T + 1)) + 9`. -/
theorem hpvHorizon_div_log2_mul_blockWidth_le (T : ℕ) :
    ((hpvHorizon T + 1) / (Nat.log2 (hpvHorizon T + 1) + 1)) * hpvBlockWidth T ≤
      9 * (T / (Nat.log2 T + 1)) + 9 := by
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · rw [hpvHorizon_eq, hpvBlockWidth_eq]; decide
  · set b := hpvBlockWidth T
    set q := hpvHorizon T + 1
    set Lq := Nat.log2 q + 1
    have hs : 1 ≤ T.size := Nat.size_pos.mpr hT
    set u := T.size - 1 - 2 * T.size / 3
    have hb_le_T : b ≤ T :=
      ((show b = 2 ^ (2 * T.size / 3) from hpvBlockWidth_eq T).le.trans
        (Nat.pow_le_pow_right (by decide) (by omega))).trans (two_pow_size_sub_one_le hT)
    have hu_le_hor : 2 ^ u ≤ hpvHorizon T :=
      Nat.le_of_mul_le_mul_right (calc
        2 ^ u * b = 2 ^ (T.size - 1) := by
          rw [show b = 2 ^ (2 * T.size / 3) from hpvBlockWidth_eq T, ← pow_add,
            show u + 2 * T.size / 3 = T.size - 1 by omega]
        _ ≤ T := two_pow_size_sub_one_le hT
        _ ≤ hpvHorizon T * b := hpvCoverage T) (hpvBlockWidth_pos T)
    have hs_Lq : T.size ≤ 3 * Lq := by
      have : u + 1 ≤ q.size := Nat.lt_size.mpr (hu_le_hor.trans (Nat.le_succ _))
      rw [show Lq = q.size from natLog2_add_one_eq_size (Nat.succ_pos _)]; omega
    have hqb_le : q * b ≤ 3 * T := by
      have hround : hpvHorizon T * b < T + b := by
        rw [hpvHorizon_eq, Nat.ceilDiv_eq_add_pred_div]
        have := Nat.div_mul_le_self (T + b - 1) b; have := hpvBlockWidth_pos T
        dsimp only [b] at *; omega
      have : q * b = hpvHorizon T * b + b := by simp only [q]; ring
      omega
    have hmul : ((q / Lq) * b) * T.size ≤ 9 * T :=
      calc
        ((q / Lq) * b) * T.size ≤ ((q / Lq) * b) * (3 * Lq) := Nat.mul_le_mul_left _ hs_Lq
        _ = 3 * (((q / Lq) * Lq) * b) := by ring
        _ ≤ 3 * (q * b) := Nat.mul_le_mul_left 3 (Nat.mul_le_mul_right b (Nat.div_mul_le_self _ _))
        _ ≤ 3 * (3 * T) := Nat.mul_le_mul_left 3 hqb_le
        _ = 9 * T := by ring
    rw [natLog2_add_one_eq_size hT]
    exact le_mul_div_add_of_mul_le hs hmul

/-! ## Native `QueryMachine` HPV evaluator over `BlockComputation` -/

private def dagChild (k σ q : ℕ) : ℕ → Fin (k * 3 + 1) → ℕ
  | 0, _ => 0
  | n + 1, a =>
    if n < q then
      Fin.cases n (fun p =>
        let hd := finProdFinEquiv.symm p
        match ScheduleRead.search k (hd.1.val + 1) ⟨σ, n, hd.2.val⟩ with
        | none => 0
        | some j => j + 1) a
    else 0

private theorem dagChild_lt (k σ q i : ℕ) (hi : 0 < i) (a : Fin (k * 3 + 1)) :
    dagChild k σ q i a < i := by
  cases i with
  | zero => omega
  | succ n =>
    simp only [dagChild]
    split_ifs with hn
    · refine Fin.cases (Nat.lt_succ_self n) (fun p => ?_) a
      simp only [Fin.cases_succ]
      set hd := finProdFinEquiv.symm p
      have hspec := ScheduleRead.searchIterate_spec k (hd.1.val + 1) σ n hd.2.val n
      change match ScheduleRead.search k (hd.1.val + 1) ⟨σ, n, hd.2.val⟩ with
        | none => _ | some _ => _ at hspec
      cases hs : ScheduleRead.search k (hd.1.val + 1) ⟨σ, n, hd.2.val⟩ with
      | none => exact Nat.succ_pos n
      | some j =>
        rw [hs] at hspec
        simp only at hspec
        exact Nat.succ_lt_succ hspec.1
    · exact Nat.succ_pos n

private theorem dagChild_eq_blockTree {k q : ℕ} (σ : ℕ) {n : ℕ} (hn : n < q)
    (a : Fin (k * 3 + 1)) :
    dagChild k σ q (n + 1) a =
      MultiTapePTM.BlockComputation.child (MultiTapePTM.scheduleOfNat k q σ)
        (n + 1) a := by
  simp only [dagChild, MultiTapePTM.BlockComputation.child]
  rw [ite_eq_left hn, dite_eq_left hn]
  refine Fin.cases rfl (fun p => ?_) a
  simp only [Fin.cases_succ]
  set hd := finProdFinEquiv.symm p
  have hs := ScheduleRead.search_eq_lastBefore (k := k) (q := q) σ ⟨n, hn⟩ hd.1 hd.2
  change ScheduleRead.search k (hd.1.val + 1) ⟨σ, n, hd.2.val⟩ = _ at hs
  rw [hs]
  cases MultiTapePTM.lastBefore
      (MultiTapePTM.InWindow (MultiTapePTM.scheduleOfNat k q σ)
        hd.1 (MultiTapePTM.portBlock
          (MultiTapePTM.scheduleOfNat k q σ) ⟨n, hn⟩ hd.1 hd.2)) ⟨n, hn⟩ <;> rfl

private theorem dagChild_inSpace (k : ℕ) (a : Fin (k * 3 + 1)) :
    ComputableInSpaceWithOutput (fun p : (ℕ × ℕ × ℕ) × ℕ => dagChild k p.1.1 p.1.2.1 p.2 a)
      (encProd (encProd encNat (encProd encNat encNat)) encNat) encNat
      (fun p => (encProd (encProd encNat (encProd encNat encNat)) encNat p).length) := by
  let E := encProd (encProd encNat (encProd encNat encNat)) encNat
  refine Fin.cases ?_ ?_ a
  · refine (by space : ComputableInSpaceWithOutput
      (fun p : (ℕ × ℕ × ℕ) × ℕ => if p.2 = 0 then 0 else if p.2 - 1 < p.1.2.1 then p.2 - 1 else 0)
      E encNat fun p => (E p).length).of_enc_eq ?_
    rintro ⟨⟨σ, q, peb⟩, _ | n⟩
    · rfl
    · by_cases hn : n < q <;> simp [dagChild, hn]
  · intro p
    set hd := finProdFinEquiv.symm p
    have hval : ComputableInSpaceWithOutput
        (fun x : (ℕ × ℕ × ℕ) × ℕ =>
          (ScheduleRead.search k (hd.1.val + 1) ⟨x.1.1, x.2 - 1, hd.2.val⟩).elim 0 (· + 1))
        E encNat fun x => (E x).length :=
      budget_comp_linear (optionElim (encA := encNat) 0 (by space))
        (budget_comp_linear (ScheduleRead.search_inSpace k (hd.1.val + 1)) (by space))
    refine (by space : ComputableInSpaceWithOutput
      (fun x : (ℕ × ℕ × ℕ) × ℕ =>
        if x.2 = 0 then 0
        else if x.2 - 1 < x.1.2.1 then
          (ScheduleRead.search k (hd.1.val + 1) ⟨x.1.1, x.2 - 1, hd.2.val⟩).elim 0 (· + 1)
        else 0) E encNat fun x => (E x).length).of_enc_eq ?_
    rintro ⟨⟨σ, q, peb⟩, _ | n⟩
    · rfl
    · refine congrArg encNat ?_
      by_cases hn : n < q
      · simp only [dagChild, hn, ↓reduceIte, Fin.cases_succ, Nat.add_sub_cancel,
          Nat.add_one_ne_zero]
        cases ScheduleRead.search k (hd.1.val + 1) ⟨σ, n, hd.2.val⟩ <;> rfl
      · simp [dagChild, hn]

private noncomputable def dagEdge (k : ℕ) : (ℕ × ℕ × ℕ) → List Bool → List Bool → Bool :=
  fun (σ, q, pebbles) u v => wordStep (Descending.ready (dagChild k σ q)) pebbles u v

private noncomputable def dagEvalGate {k s : ℕ} {Q : Type} (M : MultiTapeTM k Bool Q)
    (e : Q ≃ Fin s) (w : List Bool) (N b σ : ℕ) (i : ℕ)
    (inputs : Fin (k * 3 + 1) → List Bool) : List Bool :=
  let words : QueryReplay.Assignments.Words k :=
    { previous := inputs 0
      providers := fun h δ => inputs (Fin.succ (finProdFinEquiv (h, δ))) }
  (QueryReplay.CheckedGate.machine M e).finish
    ((QueryReplay.CheckedGate.machine M e).runFrom w
      (QueryReplay.Supplier.prepareWords e ⟨N, b, σ, i - 1, words⟩) b)

/-- Savitch-walk registers `(cur, next, stepsLeft)` carried inside `HpvState`. -/
private structure HpvWalk where
  /-- Current Savitch pebbling-walk state. -/
  cur : Walk.State
  /-- Pending next walk state (used during phase-1 build and phase-3 gate calls). -/
  next : Walk.State
  /-- Remaining walk steps in phase 2. -/
  stepsLeft : ℕ

/-- Right-nested `encProd` layout for `HpvWalk`:
`encProd Walk.encState (encProd Walk.encState encNat)` in field order `(cur, next, stepsLeft)`,
with `stepsLeft` in binary (`encNat`). Bit-for-bit identical to the former private tuple
encoding. -/
private enc_structure encHpvWalk : HpvWalk where
  cur : Walk.encState,
  next : Walk.encState,
  stepsLeft : encNat

/-- Pebbling workspace registers `(src, tbl, pad)` carried inside `HpvState`. -/
private structure HpvMem where
  /-- Encoded initial block view `src`. -/
  src : List Bool
  /-- Currently pebbled `(vertex, value)` table. -/
  tbl : List (ℕ × List Bool)
  /-- Zero-padding register ensuring `(q + 1)² ≤ |encHpv st|` during phase 2. -/
  pad : List Bool

/-- Right-nested `encProd` layout for `HpvMem`:
`encProd encBits (encProd Descending.encTable encBits)` in field order `(src, tbl, pad)`.
Bit-for-bit identical to the former private tuple encoding. -/
private enc_structure encHpvMem : HpvMem where
  src : encBits,
  tbl : Descending.encTable,
  pad : encBits

/-- Caller state `(args, phase, walk, mem)` of `hpvEvaluator`. -/
private structure HpvState where
  /-- Schedule-search parameters `(N, b, σ, q)`. -/
  args : ScheduleSearch.StartArgs
  /-- Control phase (`0` init, `1` pad/walk setup, `2` walk step, `3` gate call, `4` halted). -/
  phase : ℕ
  /-- Savitch-walk registers `(cur, next, stepsLeft)`. -/
  walk : HpvWalk
  /-- Pebbling workspace registers `(src, tbl, pad)`. -/
  mem : HpvMem

/-- Right-nested `encProd` layout for `HpvState`:
`encProd ScheduleSearch.encStartArgs (encProd encNat (encProd encHpvWalk encHpvMem))` in field
order `(args, phase, walk, mem)`, with `phase` in binary (`encNat`). Bit-for-bit identical to the
former private tuple encoding (preserving `hpvEvaluator.encState` bit-for-bit). -/
private enc_structure encHpv : HpvState where
  args : ScheduleSearch.encStartArgs,
  phase : encNat,
  walk : encHpvWalk,
  mem : encHpvMem

private noncomputable def hpvStartState (a : ScheduleSearch.StartArgs) : HpvState :=
  ⟨a, 0, ⟨([], []), ([], []), 0⟩, ⟨[], [], []⟩⟩

private def hpvStepPhase0 {k s : ℕ} {Q : Type} (M : MultiTapeTM k Bool Q) (e : Q ≃ Fin s)
    (st0 : HpvState) : HpvState :=
  let b := st0.args.blockWidth
  let q := st0.args.horizon
  let src := st0.mem.src
  let tailLen := (k + 1) * b.size + (2 + Encoding.windowBits k b)
  if src.length < tailLen then
    ⟨st0.args, 0, ⟨([], []), ([], []), 0⟩, ⟨false :: src, [], []⟩⟩
  else
    let fullSrc := InitialChunk.headerWord M e ++ src
    if q = 0 then
      ⟨st0.args, 4, ⟨([], []), ([], []), 0⟩, ⟨fullSrc, [(0, fullSrc)], []⟩⟩
    else
      ⟨st0.args, 1, ⟨([], []), ([], []), 1⟩, ⟨fullSrc, [], []⟩⟩

private def hpvStepPhase1 (st0 : HpvState) : HpvState :=
  let q := st0.args.horizon
  let ws := st0.walk.cur
  let nextWs := st0.walk.next
  let stepsLeft := st0.walk.stepsLeft
  if ws.1.length < q + 1 then
    ⟨st0.args, 1,
      ⟨(false :: ws.1, []), (decide (ws.1.length = 0) :: nextWs.1, []), 2 * stepsLeft + 1⟩,
      st0.mem⟩
  else if st0.mem.pad.length < (q + 1) ^ 2 then
    ⟨st0.args, 1, st0.walk, ⟨st0.mem.src, st0.mem.tbl, false :: st0.mem.pad⟩⟩
  else
    ⟨st0.args, 2, ⟨(ws.1, [(nextWs.1, q + 1)]), ([], []), stepsLeft⟩, st0.mem⟩

private def hpvCanStep (st0 : HpvState) : Bool :=
  let q := st0.args.horizon
  let ws := st0.walk.cur
  let pad := st0.mem.pad
  decide (ws.1.length = q + 1) && decide (Walk.topLevel ws ≤ q + 1) &&
    decide ((q + 1) ^ 2 ≤ pad.length)

private def hpvPhase2Finish (k : ℕ) (p : HpvState × Walk.State) : HpvState :=
  let st0 := p.1
  let q := st0.args.horizon
  let ws := st0.walk.cur
  let stepsLeft := st0.walk.stepsLeft
  let src := st0.mem.src
  let tbl := st0.mem.tbl
  let pad := st0.mem.pad
  let ws' := p.2
  let pebbles := hpvPebbleBudget (k * 3 + 1) (q + 1)
  let i := Descending.diffIndex ws.1 ws'.1
  if ws.1 != ws'.1 && !ws.1.getD i false && decide (tbl.length < pebbles) && decide (0 < i) then
    ⟨st0.args, 3, ⟨ws, ws', stepsLeft⟩, st0.mem⟩
  else
    let tbl' :=
      if ws.1 = ws'.1 then tbl
      else if ws.1.getD i false then tbl.filter fun r => r.1 != i
      else if tbl.length < pebbles then (if i = 0 then (0, src) :: tbl else tbl)
      else tbl
    ⟨st0.args, 2, ⟨ws', ([], []), stepsLeft - 1⟩, ⟨src, tbl', pad⟩⟩

private noncomputable def hpvPhase2Prep (k : ℕ) (st0 : HpvState) : HpvState × Walk.State :=
  let σ := st0.args.schedule
  let q := st0.args.horizon
  let pebbles := hpvPebbleBudget (k * 3 + 1) (q + 1)
  (st0, (Walk.roundStep (dagEdge k) (((σ, q, pebbles), q + 1), st0.walk.cur)).2)

private noncomputable def hpvStepPhase2 (k : ℕ) (st0 : HpvState) : HpvState :=
  if st0.walk.stepsLeft = 0 then
    ⟨st0.args, 4, ⟨st0.walk.cur, st0.walk.next, 0⟩, st0.mem⟩
  else if hpvCanStep st0 then
    hpvPhase2Finish k (hpvPhase2Prep k st0)
  else
    st0

private noncomputable def hpvCallerStep {k s : ℕ} {Q : Type} (M : MultiTapeTM k Bool Q)
    (e : Q ≃ Fin s) (st0 : HpvState) : HpvState :=
  if st0.phase = 0 then hpvStepPhase0 M e st0
  else if st0.phase = 1 then hpvStepPhase1 st0
  else if st0.phase = 2 then hpvStepPhase2 k st0
  else st0

private noncomputable def hpvCaller {k s : ℕ} {Q : Type} (M : MultiTapeTM k Bool Q)
    (e : Q ≃ Fin s) : QueryMachine HpvState where
  init := hpvStartState ⟨0, 0, 0, 0⟩
  query _ := 0
  next p := hpvCallerStep M e p.1
  emit _ := []
  halted st0 := decide (st0.phase = 4)
  finish _ := []

private noncomputable def hpvRequest {k s : ℕ} {Q : Type} (e : Q ≃ Fin s) (st0 : HpvState) :
    Option (QueryReplay.CheckedGate.State k Q) :=
  if st0.phase = 3 then
    let N := st0.args.inputLength
    let b := st0.args.blockWidth
    let σ := st0.args.schedule
    let q := st0.args.horizon
    let ws := st0.walk.cur
    let nextWs := st0.walk.next
    let tbl := st0.mem.tbl
    let i := Descending.diffIndex ws.1 nextWs.1
    let words : QueryReplay.Assignments.Words k :=
      { previous := (tbl.lookup (dagChild k σ q i 0)).getD []
        providers := fun h δ =>
          (tbl.lookup (dagChild k σ q i (Fin.succ (finProdFinEquiv (h, δ))))).getD [] }
    some (QueryReplay.Supplier.prepareWords e ⟨N, b, σ, i - 1, words⟩)
  else none

private noncomputable def hpvResume {k s : ℕ} {Q : Type} (M : MultiTapeTM k Bool Q)
    (e : Q ≃ Fin s) (st0 : HpvState) (t : QueryReplay.CheckedGate.State k Q) : HpvState :=
  let i := Descending.diffIndex st0.walk.cur.1 st0.walk.next.1
  let word := (QueryReplay.CheckedGate.machine M e).finish t
  ⟨st0.args, 2, ⟨st0.walk.next, ([], []), st0.walk.stepsLeft - 1⟩,
    ⟨st0.mem.src, (i, word) :: st0.mem.tbl, st0.mem.pad⟩⟩

private theorem hpvStepPhase0_inSpace {k s : ℕ} {Q : Type} (M : MultiTapeTM k Bool Q)
    (e : Q ≃ Fin s) :
    ComputableInSpaceWithOutput (hpvStepPhase0 M e) encHpv encHpv (fun x => (encHpv x).length) := by
  space [hpvStepPhase0, Encoding.windowBits]

private theorem hpvStepPhase1_inSpace :
    ComputableInSpaceWithOutput hpvStepPhase1 encHpv encHpv (fun x => (encHpv x).length) := by
  let S : HpvState → ℕ := fun x => (encHpv x).length
  let S3 : HpvState → ℕ := fun x => S x + (x.args.horizon + 1)
  have hS3 : (fun x : HpvState => (encHpv x).length) ≼ S3 := .of_le fun _ => Nat.le_add_right _ _
  have hq1_u :
    ComputableInSpaceWithOutput (fun x : HpvState => x.args.horizon + 1) encHpv encUnary S3 :=
    budget_comp (g := fun n : ℕ => n) (of_inO ComputableInOWithOutput.natToUnary)
      (f := fun x : HpvState => x.args.horizon + 1) (by space)
      (.of_le fun _ => Nat.le_add_left _ _)
  have hb3 : ComputableInSpaceWithOutput (fun x : HpvState =>
      (⟨x.args, 2, ⟨(x.walk.cur.1, [(x.walk.next.1, x.args.horizon + 1)]), ([], []),
        x.walk.stepsLeft⟩, x.mem⟩ : HpvState)) encHpv encHpv S3 := by space
  have h23 : ComputableInSpaceWithOutput (fun x : HpvState =>
      if x.mem.pad.length < (x.args.horizon + 1) ^ 2 then
        ⟨x.args, 1, x.walk, ⟨x.mem.src, x.mem.tbl, false :: x.mem.pad⟩⟩
      else ⟨x.args, 2, ⟨(x.walk.cur.1, [(x.walk.next.1, x.args.horizon + 1)]), ([], []),
        x.walk.stepsLeft⟩, x.mem⟩) encHpv encHpv S := by
    have hb2 : ComputableInSpaceWithOutput (fun x : HpvState =>
        (⟨x.args, 1, x.walk, ⟨x.mem.src, x.mem.tbl, false :: x.mem.pad⟩⟩ : HpvState))
        encHpv encHpv S := by space
    refine ((by space : ComputableInSpaceWithOutput
      (fun x : HpvState => decide (x.mem.pad.length < (x.args.horizon + 1) ^ 2))
      encHpv encBool S).ite hb2 hb3).weaken ⟨3, fun x => ?_⟩ |>.of_enc_eq fun x => by
        simp only [decide_eq_true_eq]
    dsimp only
    split_ifs with hc
    · omega
    · simp only [decide_eq_true_eq, not_lt] at hc
      have hpad_l : x.mem.pad.length ≤ S x := by
        simpa only [encBits_apply] using
          (encHpvMem_pad_length_le x.mem).trans (encHpv_mem_length_le x)
      have hq1_le : x.args.horizon + 1 ≤ (x.args.horizon + 1) ^ 2 := Nat.le_self_pow (by decide) _
      dsimp only [S3]
      omega
  space [hpvStepPhase1]

private theorem hpvCanStep_inSpace :
    ComputableInSpaceWithOutput hpvCanStep encHpv encBool (fun x => (encHpv x).length) := by
  have _ : ComputableInSpaceWithOutput Walk.topLevel Walk.encState encNat
      (fun ws => (Walk.encState ws).length) :=
    (budget_unaryToNat (by space : ComputableInSpaceWithOutput
      (fun ws : Walk.State => (ws.2.headD ([], 0)).2)
      Walk.encState encUnary fun ws => (Walk.encState ws).length)).of_enc_eq fun ws => by
        rcases ws with ⟨cur, _ | ⟨⟨t, l⟩, rest⟩⟩ <;> rfl
  have _ := @budget_natLe
  space [hpvCanStep]

private theorem hpvPhase2Finish_inSpace (k : ℕ) :
    ComputableInSpaceWithOutput (hpvPhase2Finish k) (encProd encHpv Walk.encState) encHpv
      (fun p => (encProd encHpv Walk.encState p).length) := by
  space [hpvPhase2Finish]

private noncomputable def hpvEdgeBound {k : ℕ} (Se : (ℕ × ℕ × ℕ) × List Bool × List Bool → ℕ)
    (x : HpvState) : ℕ :=
  let σ := x.args.schedule
  let q := x.args.horizon
  let pebbles := hpvPebbleBudget (k * 3 + 1) (q + 1)
  Reachability.edgeMax Se (σ, q, pebbles) (q + 1)

private noncomputable def hpvEdgeSpace : (ℕ × ℕ × ℕ) × List Bool × List Bool → ℕ :=
  let encParam := encProd encNat (encProd encNat encNat)
  fun r =>
    (encProd encParam (encProd encBits encBits) (r.1, r.2.1, r.2.2)).length +
      (encProd encParam encNat (r.1, Descending.diffIndex r.2.1 r.2.2)).length +
      (encParam r.1).length

private noncomputable def hpvRoundSpace (k : ℕ) (x : HpvState) : ℕ :=
  (encHpv x).length +
    (Walk.topLevel x.walk.cur + 1) * (Walk.topLevel x.walk.cur + (x.args.horizon + 1) + 1) +
    hpvEdgeBound (k := k) hpvEdgeSpace x

private theorem hpvPhase2Prep_inSpace (k : ℕ) :
    ComputableInSpaceWithOutput (hpvPhase2Prep k) encHpv (encProd encHpv Walk.encState)
      (hpvRoundSpace k) := by
  let encParam := encProd encNat (encProd encNat encNat)
  obtain ⟨Te, hedge⟩ := (Descending.wordStep_inSpace
    (child := fun p : ℕ × ℕ × ℕ => dagChild k p.1 p.2.1) (s := fun p : ℕ × ℕ × ℕ => p.2.2)
    (dagChild_inSpace k) (snd encNat (encProd encNat encNat)).snd').exists_inO
  have hedge' : ComputableInOWithOutput (fun p => dagEdge k p.1 p.2.1 p.2.2)
      (Reachability.encEdgeArgs encParam) encBool Te hpvEdgeSpace := by
    simpa only [Reachability.encEdgeArgs, dagEdge, hpvEdgeSpace] using hedge
  have hSround_ge : (fun x : HpvState => (encHpv x).length) ≼ hpvRoundSpace k :=
    .of_le fun x => by dsimp only [hpvRoundSpace]; omega
  have hq1_unary :
    ComputableInSpaceWithOutput (fun x : HpvState => x.args.horizon + 1) encHpv encUnary
      (hpvRoundSpace k) :=
    budget_comp (g := fun n : ℕ => n) (of_inO ComputableInOWithOutput.natToUnary)
      (f := fun x : HpvState => x.args.horizon + 1) (by space) (.of_le fun x => by
      have h1 : x.args.horizon + 1 ≤
          (Walk.topLevel x.walk.cur + 1) * (Walk.topLevel x.walk.cur + (x.args.horizon + 1) + 1) :=
        (by omega : x.args.horizon + 1 ≤ _).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
      dsimp only [hpvRoundSpace]; omega)
  have hround_x : ComputableInSpaceWithOutput
      (fun x : HpvState => (Walk.roundStep (dagEdge k)
        (((x.args.schedule, x.args.horizon, hpvPebbleBudget (k * 3 + 1) (x.args.horizon + 1)),
          x.args.horizon + 1), x.walk.cur)).2)
      encHpv Walk.encState (hpvRoundSpace k) :=
    (budget_comp (Walk.computableInSpace_roundStep (encP := encParam) (edge := dagEdge k) hedge')
      (by space) ⟨8, fun x => by
        have hlen : (Walk.encRound encParam
            (((x.args.schedule, x.args.horizon, hpvPebbleBudget (k * 3 + 1) (x.args.horizon + 1)),
              x.args.horizon + 1), x.walk.cur)).length ≤
            6 * (encHpv x).length + 6 * (x.args.horizon + 1) + 6 := by
          have hp_le := (length_encNat_mono (hpvPebbleBudget_le (k * 3 + 1)
            (x.args.horizon + 1))).trans (length_encNat_le_self _)
          have hq_le := length_encNat_add_le x.args.horizon 1
          enc_len [Walk.encRound, encParam, encHpv_apply, encHpvFields,
            ScheduleSearch.encStartArgs_apply, ScheduleSearch.encStartArgsFields, encHpvWalk_apply,
            encHpvWalkFields, encHpvMem_apply, encHpvMemFields]
        have hq_mul : x.args.horizon + 2 ≤
            (Walk.topLevel x.walk.cur + 1) *
              (Walk.topLevel x.walk.cur + (x.args.horizon + 1) + 1) :=
          (by omega : x.args.horizon + 2 ≤ _).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
        dsimp only [hpvRoundSpace, hpvEdgeBound] at hlen hq_mul ⊢
        omega⟩).snd'
  space [hpvPhase2Prep]

private theorem hpvStepPhase2_inSpace (k : ℕ) :
    ComputableInSpaceWithOutput (hpvStepPhase2 k) encHpv encHpv (fun x => (encHpv x).length) := by
  have hcore :
    ComputableInSpaceWithOutput (fun x => hpvPhase2Finish k (hpvPhase2Prep k x)) encHpv encHpv
      (hpvRoundSpace k) :=
    budget_comp_linear (hpvPhase2Finish_inSpace k) (hpvPhase2Prep_inSpace k)
  have hedge_le : ∀ x : HpvState, hpvCanStep x = true →
      hpvRoundSpace k x ≤ 100 * ((encHpv x).length + 1) := fun x hx => by
    simp only [hpvCanStep, Bool.and_eq_true, decide_eq_true_eq] at hx
    rcases hx with ⟨⟨_, htop_le⟩, hpad_le⟩
    set q := x.args.horizon
    have htop_mul : (Walk.topLevel x.walk.cur + 1) * (Walk.topLevel x.walk.cur + (q + 1) + 1) ≤
        6 * (q + 1) ^ 2 := by nlinarith only [htop_le]
    have hpeb_len : (encNat (hpvPebbleBudget (k * 3 + 1) (q + 1))).length ≤ q + 1 :=
      (length_encNat_mono (hpvPebbleBudget_le (k * 3 + 1) (q + 1))).trans (length_encNat_le_self _)
    have hpad_l : (q + 1) ^ 2 ≤ (encHpv x).length :=
      hpad_le.trans (by simpa only [encBits_apply] using
        (encHpvMem_pad_length_le x.mem).trans (encHpv_mem_length_le x))
    have hemax : hpvEdgeBound (k := k) hpvEdgeSpace x ≤ 30 * (encHpv x).length + 30 :=
      listMax_le fun u hu => listMax_le fun v hv => by
        have hul : u.length = q + 1 := Cslib.BitString.mem_enumList.mp hu
        have hvl : v.length = q + 1 := Cslib.BitString.mem_enumList.mp hv
        have hdiff_len : (encNat (Descending.diffIndex u v)).length ≤ q + 1 :=
          (length_encNat_mono (diffIndex_le_length u v)).trans
            (by rw [hul]; exact length_encNat_le_self _)
        have hq_le : q + 1 ≤ (encHpv x).length :=
          (Nat.le_self_pow (by decide : 2 ≠ 0) (q + 1)).trans hpad_l
        have hσ_le := (ScheduleSearch.encStartArgs_schedule_length_le x.args).trans
          (encHpv_args_length_le x)
        have hqenc_le := (ScheduleSearch.encStartArgs_horizon_length_le x.args).trans
          (encHpv_args_length_le x)
        dsimp only [q] at hdiff_len hq_le hpeb_len
        enc_len [hpvEdgeSpace, hul, hvl]
    dsimp only [hpvRoundSpace, q] at htop_mul hpad_l ⊢
    omega
  have hguard_lin : ComputableInSpaceWithOutput
      (fun x : HpvState => if hpvCanStep x then hpvPhase2Finish k (hpvPhase2Prep k x) else x)
      encHpv encHpv (fun x => (encHpv x).length) :=
    (hpvCanStep_inSpace.ite hcore (by space)).weaken ⟨102, fun x => by
      dsimp only; split_ifs with hx
      · have := hedge_le x hx; omega
      · omega⟩
  space [hpvStepPhase2]

private theorem hpvCallerStep_inSpace {k s : ℕ} {Q : Type} (M : MultiTapeTM k Bool Q)
    (e : Q ≃ Fin s) :
    ComputableInSpaceWithOutput (hpvCallerStep M e) encHpv encHpv (fun x => (encHpv x).length) := by
  have _ := hpvStepPhase0_inSpace M e
  have _ := hpvStepPhase1_inSpace
  have _ := hpvStepPhase2_inSpace k
  space [hpvCallerStep]

private theorem hpvRequest_inSpace {k s : ℕ} {Q : Type} [Finite Q] (e : Q ≃ Fin s) :
    ComputableInSpaceWithOutput (hpvRequest (k := k) e) encHpv
      (encOption (QueryReplay.CheckedGate.encState (k := k) (Q := Q)))
      (fun x => (encHpv x).length) := by
  have hlookup (a : Fin (k * 3 + 1)) :
      ComputableInSpaceWithOutput
        (fun x : HpvState =>
          (x.mem.tbl.lookup (dagChild k x.args.schedule x.args.horizon
            (Descending.diffIndex x.walk.cur.1 x.walk.next.1) a)).getD [])
        encHpv encBits (fun x => (encHpv x).length) :=
    Descending.budget_lookup (by space) (budget_comp_linear (dagChild_inSpace k a)
      (f := fun x : HpvState => ((x.args.schedule, x.args.horizon, 0),
        Descending.diffIndex x.walk.cur.1 x.walk.next.1)) (by space))
  have _ := hlookup 0
  have _ : ComputableInSpaceWithOutput
      (fun x : HpvState => fun (h : Fin k) (δ : Fin 3) =>
        (x.mem.tbl.lookup (dagChild k x.args.schedule x.args.horizon
          (Descending.diffIndex x.walk.cur.1 x.walk.next.1)
          (Fin.succ (finProdFinEquiv (h, δ))))).getD [])
      encHpv (QueryReplay.Providers.Labels.encProviderWords (k := k))
      (fun x => (encHpv x).length) :=
    pi_linear fun h => pi_linear fun δ => hlookup (Fin.succ (finProdFinEquiv (h, δ)))
  have _ := QueryReplay.Supplier.prepareWords_inSpace (k := k) e
  space [hpvRequest]

private theorem hpvResume_inSpace {k s : ℕ} {Q : Type} [Finite Q] (M : MultiTapeTM k Bool Q)
    (e : Q ≃ Fin s) :
    ComputableInSpaceWithOutput
      (fun p : HpvState × QueryReplay.CheckedGate.State k Q => hpvResume M e p.1 p.2)
      (encProd encHpv (QueryReplay.CheckedGate.encState (k := k) (Q := Q))) encHpv
      (fun p =>
        (encProd encHpv (QueryReplay.CheckedGate.encState (k := k) (Q := Q)) p).length) := by
  have _ := QueryReplay.CheckedGate.machine_finish_inSpace M e
  space [hpvResume]

open scoped RootDecision in
/-- Hopcroft–Paul–Valiant `ScheduleSearch.Evaluator` replaying block intervals along a Savitch
pebbling walk over checked replay gates on the read-only input. -/
noncomputable def hpvEvaluator {k s : ℕ} {Q : Type} [Finite Q]
    (M : MultiTapeTM k Bool Q) (e : Q ≃ Fin s) : ScheduleSearch.Evaluator where
  State := HpvState ⊕ (HpvState × QueryReplay.CheckedGate.State k Q)
  encState := QueryMachine.encWithCalls encHpv (QueryReplay.CheckedGate.encState (k := k) (Q := Q))
  machine := (hpvCaller M e).withCalls (QueryReplay.CheckedGate.machine M e)
    (hpvRequest e) (hpvResume M e)
  start := fun a => .inl (hpvStartState a)
  outcome := fun (a, st) =>
    Sum.elim
      (fun st0 => RootDecision.classify k e ⟨a.blockWidth, (st0.mem.tbl.lookup a.horizon).getD []⟩)
      (fun _ => none) st
  machine_query_inSpace := QueryMachine.withCalls_query_inSpace (hpvCaller M e)
    (QueryReplay.CheckedGate.machine M e) (hpvRequest e) (hpvResume M e) encHpv
    (QueryReplay.CheckedGate.encState (k := k) (Q := Q)) (budget_const 0)
    (QueryReplay.CheckedGate.machine_query_inSpace M e) (hpvRequest_inSpace e)
  machine_next_inSpace := QueryMachine.withCalls_next_inSpace (hpvCaller M e)
    (QueryReplay.CheckedGate.machine M e) (hpvRequest e) (hpvResume M e) encHpv
    (QueryReplay.CheckedGate.encState (k := k) (Q := Q))
    (by have _ := hpvCallerStep_inSpace M e; space [hpvCaller])
    (QueryReplay.CheckedGate.machine_next_inSpace M e)
    (QueryReplay.CheckedGate.machine_halted_inSpace M e)
    (hpvRequest_inSpace e) (hpvResume_inSpace M e)
  machine_halted_inSpace := QueryMachine.withCalls_halted_inSpace (hpvCaller M e)
    (QueryReplay.CheckedGate.machine M e) (hpvRequest e) (hpvResume M e) encHpv
    (QueryReplay.CheckedGate.encState (k := k) (Q := Q)) (by space [hpvCaller])
  start_inSpace := by space [hpvStartState]
  outcome_inSpace := by
    have _ := RootDecision.classify_inSpace (k := k) e
    space

/-- Per-schedule workspace allowance of `hpvEvaluator`. -/
def hpvAllowance (k K N b q : ℕ) : ℕ :=
  K * ((q + 1) ^ 2 +
    hpvPebbleBudget (k * 3 + 1) (q + 1) * (b + Nat.log2 (q + 1) + 1) +
    b + Nat.log2 N + 1)

theorem hpvAllowance_eq (k K N b q : ℕ) :
    hpvAllowance k K N b q = K * ((q + 1) ^ 2 +
      hpvPebbleBudget (k * 3 + 1) (q + 1) * (b + Nat.log2 (q + 1) + 1) +
      b + Nat.log2 N + 1) := by
  rw [hpvAllowance]

private theorem replicate_append_singleton_eq_ofFn (q : ℕ) :
    List.replicate q false ++ [true] = List.ofFn fun i : Fin (q + 1) => decide (i.val = q) := by
  refine List.ext_getElem (by simp) fun i hi _ => ?_
  simp only [List.length_append, List.length_replicate, List.length_singleton] at hi
  rw [List.getElem_ofFn]
  dsimp only
  by_cases hlt : i < q
  · rw [List.getElem_append_left (by simp [hlt]), List.getElem_replicate]
    exact (decide_eq_false (by omega)).symm
  · have heq : i = q := by omega
    subst heq
    rw [List.getElem_append_right (by simp), List.getElem_singleton]
    simp

private theorem diffIndex_lt_of_ne {u v : List Bool} (huv : u ≠ v) (hlen : u.length = v.length) :
    Descending.diffIndex u v < u.length := by
  unfold Descending.diffIndex
  cases hf : (List.range u.length).find? fun i => u.getD i false != v.getD i false with
  | some j => exact List.mem_range.mp (List.mem_of_find?_eq_some hf)
  | none =>
    exfalso
    apply huv
    refine List.ext_getElem hlen fun j hj _ => ?_
    have hnone := List.find?_eq_none.mp hf j (List.mem_range.mpr hj)
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj,
      List.getElem?_eq_getElem (hlen ▸ hj), Option.getD_some, bne_iff_ne, ne_eq, not_not] at hnone
    exact hnone

private theorem pow_size_le_of_lt_pow {k q σ : ℕ} (hσ : σ < 3 ^ ((k + 1) * q)) :
    (encNat σ).length ≤ 2 * (k + 1) * q := by
  have hlt4 : 3 ^ ((k + 1) * q) ≤ 2 ^ (2 * (k + 1) * q) := by
    have : 2 * ((k + 1) * q) = 2 * (k + 1) * q := by ring
    nat_log
  have hlt2 : σ < 2 ^ (2 * (k + 1) * q) := lt_of_lt_of_le hσ hlt4
  rw [length_encNat_eq_size, Nat.size_le]
  exact hlt2

private theorem context_length_le {k σ n q : ℕ} (hnq : n ≤ q) :
    (QueryReplay.Gate.encContext (k := k)
      ⟨(ScheduleRead.origin k 0 (σ, n)).1,
       (ScheduleRead.origin k 0 (σ, n)).2,
       ScheduleRead.fullrow k (σ, n)⟩).length ≤
      8 * Nat.log2 (q + 1) + 28 * (k + 1) + 32 := by
  have hsz_pos : (encNat (ScheduleRead.origin k 0 (σ, n)).1).length ≤ Nat.log2 (q + 1) + 1 :=
    length_encNat_le_log2
      (((ScheduleRead.iterate_count_le k 0 2 σ n).trans hnq).trans (Nat.le_succ q))
  have hsz_neg : (encNat (ScheduleRead.origin k 0 (σ, n)).2).length ≤ Nat.log2 (q + 1) + 1 :=
    length_encNat_le_log2
      (((ScheduleRead.iterate_count_le k 0 0 σ n).trans hnq).trans (Nat.le_succ q))
  have hrow : (encPi (encFinite SignType) (ScheduleRead.fullrow k (σ, n))).length ≤
      7 * (k + 1) := by
    have hl := length_encPi_le (encFinite SignType) (ScheduleRead.fullrow k (σ, n))
      (bound := Nat.card SignType) fun _ => (length_encFinite_lt _).le
    rw [show Nat.card SignType = 3 by rw [Nat.card_eq_fintype_card]; decide,
      Fintype.card_option, Fintype.card_fin] at hl
    omega
  simp only [QueryReplay.Gate.encContext_apply, QueryReplay.Gate.encContextFields, length_encProd]
  omega

private theorem encHpv_length_le (N b σ q phase : ℕ) (ws nextWs : Walk.State) (stepsLeft : ℕ)
    (src : List Bool) (tbl : List (ℕ × List Bool)) (pad : List Bool) :
    (encHpv ⟨⟨N, b, σ, q⟩, phase, ⟨ws, nextWs, stepsLeft⟩, ⟨src, tbl, pad⟩⟩).length ≤
      32 * ((encNat N).length + (encNat b).length + (encNat σ).length + (encNat q).length +
        (encNat phase).length + (Walk.encState ws).length + (Walk.encState nextWs).length +
        (encNat stepsLeft).length + src.length + (Descending.encTable tbl).length +
        pad.length + 1) := by
  simp only [encHpv_apply, encHpvFields, ScheduleSearch.encStartArgs_apply,
    ScheduleSearch.encStartArgsFields, encHpvWalk_apply, encHpvWalkFields, encHpvMem_apply,
    encHpvMemFields, length_encProd, encBits_apply]
  omega

private abbrev hpvBaseSpace (k N b q : ℕ) : ℕ :=
  (q + 1) ^ 2 + hpvPebbleBudget (k * 3 + 1) (q + 1) * (b + Nat.log2 (q + 1) + 1) +
    b + Nat.log2 N + 1

private abbrev hpvConstW (k s : ℕ) : ℕ :=
  7 * k + (s + 1).size + 8

private noncomputable abbrev hpvConstGate (k : ℕ) (Q : Type) : ℕ :=
  2048 * (k + 1) * (Nat.card (Option Q) + Nat.card OutputSummary + 1) +
    4 * (28 * (k + 1) + 32) + 64

private noncomputable abbrev hpvConstK (k s : ℕ) (Q : Type) : ℕ :=
  10000 * (hpvConstW k s + hpvConstGate k Q + k + 1)

private theorem hpv_width_le (k s b : ℕ) : Encoding.width k s b ≤ hpvConstW k s * (b + 1) := by
  have := Encoding.width_le k s b
  dsimp only [hpvConstW]
  nlinarith only [this]

private theorem length_encState_nil : (Walk.encState (([], []) : Walk.State)).length ≤ 3 := by
  simp only [Walk.encState, length_encProd, encBits_apply, encList_nil, List.length_nil]
  norm_num

private theorem hpv_state_enc_le {k s N b q σ phase steps : ℕ}
    {ws1 ws2 : Walk.State} {src pad : List Bool} {tbl : List (ℕ × List Bool)}
    (hbase : (encNat N).length + (encNat b).length + (encNat σ).length + (encNat q).length ≤
      (2 * (k + 1) + 4) * hpvBaseSpace k N b q)
    (hph : (encNat phase).length ≤ 3)
    (hw1 : (Walk.encState ws1).length ≤ 24 * hpvBaseSpace k N b q)
    (hw2 : (Walk.encState ws2).length ≤ 24 * hpvBaseSpace k N b q)
    (hst : (encNat steps).length ≤ 2 * hpvBaseSpace k N b q)
    (hsrc : src.length ≤ hpvConstW k s * hpvBaseSpace k N b q)
    (htbl : (Descending.encTable tbl).length ≤ 2 * hpvConstW k s * hpvBaseSpace k N b q + 5)
    (hpad : pad.length ≤ hpvBaseSpace k N b q) :
    (encHpv ⟨⟨N, b, σ, q⟩, phase, ⟨ws1, ws2, steps⟩, ⟨src, tbl, pad⟩⟩).length + 1 ≤
      32 * (3 * hpvConstW k s + 2 * (k + 1) + 65) * hpvBaseSpace k N b q := by
  let S := hpvBaseSpace k N b q
  have hS_pos : 1 ≤ S := Nat.le_add_left 1 _
  have henc := encHpv_length_le N b σ q phase ws1 ws2 steps src tbl pad
  rw [mul_assoc 2] at htbl
  have hdist : 32 * (3 * hpvConstW k s + 2 * (k + 1) + 65) * S =
      96 * (hpvConstW k s * S) + 32 * ((2 * (k + 1) + 4) * S) + 1952 * S := by ring
  dsimp only [S] at hS_pos hdist
  linarith only [henc, hbase, hph, hw1, hw2, hst, hsrc, htbl, hpad, hS_pos, hdist]

private theorem hpv_callee_enc_le {k s : ℕ} {Q : Type} [Finite Q]
    (M : MultiTapeTM k Bool Q) (e : Q ≃ Fin s) (w : List Bool) (b : ℕ) [NeZero b]
    (σ i q : ℕ) (words : QueryReplay.Assignments.Words k) (u : ℕ)
    (hiq : i - 1 ≤ q) (hprev : words.previous.length ≤ Encoding.width k s b) :
    (QueryReplay.CheckedGate.encState ((QueryReplay.CheckedGate.machine M e).runFrom w
      (QueryReplay.Supplier.prepareWords e ⟨w.length, b, σ, i - 1, words⟩) u)).length ≤
      (hpvConstW k s + hpvConstGate k Q) * hpvBaseSpace k w.length b q := by
  have hbnd := QueryReplay.Supplier.length_runFrom_prepareWords_le M e w b σ (i - 1) u words
  dsimp only at hbnd
  let C_ctx := 28 * (k + 1) + 32
  let S_base := hpvBaseSpace k w.length b q
  let CardSum := Nat.card (Option Q) + Nat.card OutputSummary + 1
  have hS_pos : 1 ≤ S_base := Nat.le_add_left 1 _
  have hctx : (QueryReplay.Gate.encContext (k := k)
      ⟨(ScheduleRead.origin k 0 (σ, i - 1)).1, (ScheduleRead.origin k 0 (σ, i - 1)).2,
        ScheduleRead.fullrow k (σ, i - 1)⟩).length ≤ 8 * Nat.log2 (q + 1) + C_ctx :=
    context_length_le hiq
  have hprev_le : words.previous.length ≤ hpvConstW k s * S_base :=
    (hprev.trans (hpv_width_le k s b)).trans
      (Nat.mul_le_mul_left _ (by dsimp only [S_base, hpvBaseSpace]; omega))
  have hlog_sq : Nat.log2 (q + 1) ≤ S_base := by
    have := (Nat.log2_le_size (q + 1)).trans ((Nat.size_le_self (q + 1)).trans
      (Nat.le_self_pow (by decide : 2 ≠ 0) (q + 1)))
    dsimp only [S_base, hpvBaseSpace]
    omega
  have hsum_card : b + Nat.log2 w.length + CardSum ≤ 2 * CardSum * S_base := by
    have hs1 : S_base ≤ CardSum * S_base :=
      Nat.le_mul_of_pos_left S_base (Nat.succ_pos (Nat.card (Option Q) + Nat.card OutputSummary))
    have hs2 : CardSum ≤ CardSum * S_base := Nat.le_mul_of_pos_right CardSum hS_pos
    have hbN : b + Nat.log2 w.length + 1 ≤ S_base := by dsimp only [S_base, hpvBaseSpace]; omega
    linarith only [hbN, hs1, hs2]
  have h1024 : 1024 * (k + 1) * (b + Nat.log2 w.length + CardSum) ≤
      2048 * (k + 1) * CardSum * S_base :=
    (Nat.mul_le_mul_left _ hsum_card).trans_eq (by ring)
  have hctx_mul : 2 * C_ctx + 4 ≤ (2 * C_ctx + 4) * S_base := Nat.le_mul_of_pos_right _ hS_pos
  have h16log : 16 * Nat.log2 (q + 1) ≤ 16 * S_base := Nat.mul_le_mul_left 16 hlog_sq
  have hlin : (2 * C_ctx + 4) * S_base + 16 * S_base ≤ (4 * C_ctx + 64) * S_base :=
    (Nat.add_mul (2 * C_ctx + 4) 16 S_base).symm.trans_le
      (Nat.mul_le_mul_right S_base (by omega))
  have hcard_eq : b + Nat.log2 w.length + Nat.card (Option Q) + Nat.card OutputSummary + 1 =
      b + Nat.log2 w.length + CardSum := by dsimp only [CardSum]; ring
  have hgoal_eq : (hpvConstW k s + hpvConstGate k Q) * S_base =
      hpvConstW k s * S_base + 2048 * (k + 1) * CardSum * S_base + (4 * C_ctx + 64) * S_base := by
    dsimp only [hpvConstGate, C_ctx, CardSum]
    ring
  rw [hcard_eq] at hbnd
  change _ ≤ (hpvConstW k s + hpvConstGate k Q) * S_base
  linarith only [hbnd, hctx, hprev_le, h1024, hctx_mul, h16log, hlin, hgoal_eq]

private theorem hpv_step_normal {k s : ℕ} {Q : Type} [Finite Q]
    (M : MultiTapeTM k Bool Q) (e : Q ≃ Fin s) (w : List Bool)
    (args : ScheduleSearch.StartArgs) (phase : ℕ) (wk : HpvWalk) (mem : HpvMem)
    (hlt : phase < 4) (hne3 : phase ≠ 3) :
    (hpvEvaluator M e).machine.step w (Sum.inl ⟨args, phase, wk, mem⟩) =
      Sum.inl (hpvCallerStep M e ⟨args, phase, wk, mem⟩) := by
  have hreq : hpvRequest (k := k) e ⟨args, phase, wk, mem⟩ = none := by
    simp [hpvRequest, hne3]
  have hne4 : phase ≠ 4 := by omega
  have hhal : (hpvCaller M e).halted ⟨args, phase, wk, mem⟩ = false := by
    change decide (phase = 4) = false
    simp [hne4]
  exact (QueryMachine.withCalls_step_normal (hpvCaller M e)
    (QueryReplay.CheckedGate.machine M e) (hpvRequest e) (hpvResume M e) w
    ⟨args, phase, wk, mem⟩ hreq).trans
    (by rw [QueryMachine.step, hhal]; rfl)

private noncomputable abbrev hpvWalkStepFn {k s : ℕ} {Q : Type} (M : MultiTapeTM k Bool Q)
    (e : Q ≃ Fin s) (w : List Bool) (b q σ : ℕ) (fullSrc : List Bool) :
    Walk.State × List (ℕ × List Bool) → Walk.State × List (ℕ × List Bool) :=
  fun (ws, tbl) =>
    let dagN := q + 1
    let pebbles := hpvPebbleBudget (k * 3 + 1) dagN
    let edge := dagEdge k (σ, q, pebbles)
    let gates := dagEvalGate M e w w.length b σ
    let ws' := Walk.step edge dagN ws
    (ws', Descending.tableStep (dagChild k σ q) gates fullSrc pebbles ws.1 ws'.1 tbl)

private noncomputable abbrev hpvMkWalkState {k s : ℕ} {Q : Type} (M : MultiTapeTM k Bool Q)
    (e : Q ≃ Fin s) (w : List Bool) (b q σ : ℕ) (fullSrc : List Bool) (j : ℕ) : HpvState :=
  let dagN := q + 1
  let dst := Cslib.BitString.indicatorList {⟨q, Nat.lt_succ_self q⟩}
  let initS : Walk.State × List (ℕ × List Bool) :=
    ((List.replicate dagN false, [(dst, dagN)]), [])
  let (ws, tbl) := (hpvWalkStepFn M e w b q σ fullSrc)^[j] initS
  ⟨⟨w.length, b, σ, q⟩, 2, ⟨ws, ([], []), (2 ^ (dagN + 1) - 1) - j⟩,
    ⟨fullSrc, tbl, List.replicate (dagN ^ 2) false⟩⟩

private theorem hpv_walk_enc_bound {k s : ℕ}
    (w : List Bool) (b q σ : ℕ) (hq_pos : 0 < q) (fullSrc : List Bool)
    (hfullSrc_len : fullSrc.length = Encoding.width k s b)
    (hbase_step : (encNat w.length).length + (encNat b).length + (encNat σ).length +
      (encNat q).length ≤ (2 * (k + 1) + 4) * hpvBaseSpace k w.length b q)
    (phase steps : ℕ) (ws1 ws2 : Walk.State) (tbl : List (ℕ × List Bool))
    (hph : (encNat phase).length ≤ 3)
    (hw1 : (Walk.encState ws1).length ≤ 6 * (((q + 1) + 1) * ((q + 1) + (q + 1) + 1)))
    (hw2 : (Walk.encState ws2).length ≤ 6 * (((q + 1) + 1) * ((q + 1) + (q + 1) + 1)))
    (htbl : (Descending.encTable tbl).length ≤
      hpvPebbleBudget (k * 3 + 1) (q + 1) *
        (4 * (Nat.log2 (q + 1) + 1) + 2 * Encoding.width k s b + 3))
    (hst : (encNat steps).length ≤ (q + 1) + 1) :
    (encHpv ⟨⟨w.length, b, σ, q⟩, phase, ⟨ws1, ws2, steps⟩,
        ⟨fullSrc, tbl, List.replicate ((q + 1) ^ 2) false⟩⟩).length + 1 ≤
      32 * (3 * hpvConstW k s + 2 * (k + 1) + 65) * hpvBaseSpace k w.length b q := by
  let dagN := q + 1
  let pebbles := hpvPebbleBudget (k * 3 + 1) dagN
  let S_base := hpvBaseSpace k w.length b q
  have hS_q2 : dagN ^ 2 ≤ S_base := by dsimp only [S_base, hpvBaseSpace, dagN]; omega
  have hdag2 : 2 ≤ dagN := by omega
  have hws_bound : 6 * ((dagN + 1) * (dagN + dagN + 1)) ≤ 24 * S_base :=
    (by nlinarith only [hdag2] : 6 * ((dagN + 1) * (dagN + dagN + 1)) ≤ 24 * dagN ^ 2).trans
      (Nat.mul_le_mul_left 24 hS_q2)
  have htbl_bound : (Descending.encTable tbl).length ≤ 2 * hpvConstW k s * S_base + 5 := by
    have hlog1 : 1 ≤ Nat.log2 dagN := by
      have hsz := Nat.lt_size.mpr (by omega : 2 ^ 1 ≤ dagN)
      have := natLog2_add_one_eq_size (by omega : 0 < dagN)
      omega
    have h11 : 4 * (Nat.log2 dagN + 1) + 2 * Encoding.width k s b + 3 ≤
        2 * hpvConstW k s * (b + Nat.log2 dagN + 1) := by
      have hCw8 : 8 ≤ hpvConstW k s := by dsimp only [hpvConstW]; omega
      nlinarith only [hpv_width_le k s b, hCw8, hlog1]
    exact htbl.trans (((Nat.mul_le_mul_left pebbles h11).trans (by
      rw [show pebbles * (2 * hpvConstW k s * (b + Nat.log2 dagN + 1)) =
        2 * hpvConstW k s * (pebbles * (b + Nat.log2 dagN + 1)) by ring]
      exact Nat.mul_le_mul_left _
        (by dsimp only [S_base, hpvBaseSpace, dagN, pebbles]; omega))).trans
      (Nat.le_add_right _ 5))
  exact hpv_state_enc_le hbase_step hph (hw1.trans hws_bound) (hw2.trans hws_bound)
    (hst.trans ((by nlinarith only [hdag2] : dagN + 1 ≤ 2 * dagN ^ 2).trans
      (Nat.mul_le_mul_left 2 hS_q2)))
    (hfullSrc_len ▸ (hpv_width_le k s b).trans
      (Nat.mul_le_mul_left _ (by dsimp only [S_base, hpvBaseSpace]; omega)))
    htbl_bound (by rw [List.length_replicate]; exact hS_q2)

private theorem hpv_walk_step_bounds {k s : ℕ} {Q : Type} (M : MultiTapeTM k Bool Q)
    (e : Q ≃ Fin s) (w : List Bool) (b q σ : ℕ) (fullSrc : List Bool)
    (value : ℕ → List Bool) (hvalue0 : value 0 = fullSrc)
    (hvalueSucc : ∀ i, 0 < i → i < q + 1 →
      value i = dagEvalGate M e w w.length b σ i fun a => value (dagChild k σ q i a))
    (hval_len : ∀ i < q + 1, (value i).length ≤ Encoding.width k s b)
    (hreach : Reachability.reach (dagEdge k (σ, q, hpvPebbleBudget (k * 3 + 1) (q + 1)))
      (q + 1) (q + 1) (List.replicate (q + 1) false)
      (Cslib.BitString.indicatorList {⟨q, Nat.lt_succ_self q⟩}) = true) (j : ℕ) :
    let initS : Walk.State × List (ℕ × List Bool) :=
      ((List.replicate (q + 1) false,
        [(Cslib.BitString.indicatorList {⟨q, Nat.lt_succ_self q⟩}, q + 1)]), [])
    let cur := (hpvWalkStepFn M e w b q σ fullSrc)^[j] initS
    (Walk.encState cur.1).length ≤ 6 * (((q + 1) + 1) * ((q + 1) + (q + 1) + 1)) ∧
    (Descending.encTable cur.2).length ≤ hpvPebbleBudget (k * 3 + 1) (q + 1) *
      (4 * (Nat.log2 (q + 1) + 1) + 2 * Encoding.width k s b + 3) ∧
    (encNat ((2 ^ ((q + 1) + 1) - 1) - j)).length ≤ (q + 1) + 1 ∧
    Descending.Holds value (Cslib.BitString.supportOfList (q + 1) cur.1.1) cur.2 ∧
    cur.1.1.length = q + 1 ∧ Walk.topLevel cur.1 ≤ q + 1 := by
  intro initS cur
  let dagN := q + 1
  let pebbles := hpvPebbleBudget (k * 3 + 1) dagN
  let edge := dagEdge k (σ, q, pebbles)
  have hinitW : Walk.Width dagN initS.1 :=
    ⟨List.length_replicate, by simp [initS, dagN, Cslib.BitString.length_indicatorList]⟩
  have hhw := Walk.width_iterate edge (w := dagN) (s := initS.1) hinitW j
  have hhd := Walk.levelsLE_iterate edge dagN (s := initS.1) (Walk.levelsLE_singleton dagN _) j
  have hfst : cur.1 = (Walk.step edge dagN)^[j] initS.1 :=
    Function.Semiconj.iterate_right (f := Prod.fst) (fun _ => rfl) j initS
  have hholds := holds_joint_walk edge (dagChild k σ q) (dagEvalGate M e w w.length b σ)
    fullSrc pebbles dagN value (dagChild_lt k σ q) hvalue0 hvalueSucc rfl hreach j
  rw [hfst]
  refine ⟨Walk.length_encState_le hhw hhd, ?_,
    length_encNat_le_of_lt_two_pow (lt_of_le_of_lt (Nat.sub_le _ _)
      (Nat.sub_lt (Nat.pow_pos (by decide)) (by decide))),
    hholds.1, hhw.1, Walk.topLevel_le hhd⟩
  rw [natLog2_add_one_eq_size (Nat.succ_pos q)]
  exact (length_encTable_bound value hholds.1 hval_len).trans (Nat.mul_le_mul_right _ hholds.2)

private theorem hpv_walk_mkLen_raw {k s : ℕ} {Q : Type} (M : MultiTapeTM k Bool Q)
    (e : Q ≃ Fin s) (w : List Bool) (b q σ : ℕ) (hq_pos : 0 < q) (fullSrc : List Bool)
    (hfullSrc_len : fullSrc.length = Encoding.width k s b)
    (hbase_step : (encNat w.length).length + (encNat b).length + (encNat σ).length +
      (encNat q).length ≤ (2 * (k + 1) + 4) * hpvBaseSpace k w.length b q)
    (value : ℕ → List Bool) (hvalue0 : value 0 = fullSrc)
    (hvalueSucc : ∀ i, 0 < i → i < q + 1 →
      value i = dagEvalGate M e w w.length b σ i fun a => value (dagChild k σ q i a))
    (hval_len : ∀ i < q + 1, (value i).length ≤ Encoding.width k s b)
    (hreach : Reachability.reach (dagEdge k (σ, q, hpvPebbleBudget (k * 3 + 1) (q + 1)))
      (q + 1) (q + 1) (List.replicate (q + 1) false)
      (Cslib.BitString.indicatorList {⟨q, Nat.lt_succ_self q⟩}) = true)
    (j : ℕ) :
    (encHpv (hpvMkWalkState M e w b q σ fullSrc j)).length + 1 ≤
      32 * (3 * hpvConstW k s + 2 * (k + 1) + 65) * hpvBaseSpace k w.length b q := by
  obtain ⟨hsl, htbl_len, hst_len, _, _, _⟩ :=
    hpv_walk_step_bounds M e w b q σ fullSrc value hvalue0 hvalueSucc hval_len hreach j
  rcases hst : (hpvWalkStepFn M e w b q σ fullSrc)^[j]
      ((List.replicate (q + 1) false,
        [(Cslib.BitString.indicatorList {⟨q, Nat.lt_succ_self q⟩}, q + 1)]), []) with ⟨ws, tbl⟩
  rw [hst] at hsl htbl_len
  dsimp only [hpvMkWalkState]
  rw [hst]
  exact hpv_walk_enc_bound w b q σ hq_pos fullSrc hfullSrc_len hbase_step 2 _ ws ([], [])
    tbl (by decide) hsl (length_encState_nil.trans (by nlinarith only)) htbl_len hst_len

private theorem hpv_enc_le_allowance {k s : ℕ} {Q : Type} {N b q c len : ℕ}
    (hlen : len ≤ c * hpvBaseSpace k N b q) (hc : c ≤ hpvConstK k s Q) :
    len ≤ hpvAllowance k (hpvConstK k s Q) N b q :=
  hlen.trans (Nat.mul_le_mul_right (hpvBaseSpace k N b q) hc)

private def hpvNeedsGate (k q σ : ℕ) (ws : Walk.State) (tbl : List (ℕ × List Bool)) : Prop :=
  let pebbles := hpvPebbleBudget (k * 3 + 1) (q + 1)
  let ws' := Walk.step (dagEdge k (σ, q, pebbles)) (q + 1) ws
  let i := Descending.diffIndex ws.1 ws'.1
  ws.1 ≠ ws'.1 ∧ !ws.1.getD i false ∧ tbl.length < pebbles ∧ 0 < i

private theorem hpv_phase2_step {k s : ℕ} {Q : Type} [Finite Q]
    (M : MultiTapeTM k Bool Q) (e : Q ≃ Fin s) (w : List Bool) (b q σ : ℕ)
    (fullSrc : List Bool) (j : ℕ) (hj : j < 2 ^ (q + 2) - 1)
    (ws : Walk.State) (tbl : List (ℕ × List Bool))
    (hcur : (hpvWalkStepFn M e w b q σ fullSrc)^[j]
      ((List.replicate (q + 1) false,
        [(Cslib.BitString.indicatorList {⟨q, Nat.lt_succ_self q⟩}, q + 1)]), []) = (ws, tbl))
    (hcan : hpvCanStep (hpvMkWalkState M e w b q σ fullSrc j) = true) :
    (hpvEvaluator M e).machine.runFrom w (Sum.inl (hpvMkWalkState M e w b q σ fullSrc j)) 1 =
      Sum.inl (hpvPhase2Finish k (hpvPhase2Prep k
        ⟨⟨w.length, b, σ, q⟩, 2, ⟨ws, ([], []), 2 ^ (q + 1 + 1) - 1 - j⟩,
          ⟨fullSrc, tbl, List.replicate ((q + 1) ^ 2) false⟩⟩)) := by
  have hcan' : hpvCanStep ⟨⟨w.length, b, σ, q⟩, 2, ⟨ws, ([], []), 2 ^ (q + 1 + 1) - 1 - j⟩,
      ⟨fullSrc, tbl, List.replicate ((q + 1) ^ 2) false⟩⟩ = true := by
    simpa only [hpvMkWalkState, hcur] using hcan
  change (hpvEvaluator M e).machine.step w (Sum.inl (hpvMkWalkState M e w b q σ fullSrc j)) = _
  dsimp only [hpvMkWalkState]
  rw [hcur, hpv_step_normal M e w _ 2 _ _ (by decide) (by decide)]
  dsimp only [hpvCallerStep, hpvStepPhase2]
  simp only [show ((2 : ℕ) = 0) = False from by decide, show ((2 : ℕ) = 1) = False from by decide,
    ↓reduceIte, Nat.sub_ne_zero_of_lt hj, hcan']
  rfl

private theorem hpv_walk_step_call {k s : ℕ} {Q : Type} [Finite Q]
    (M : MultiTapeTM k Bool Q) (e : Q ≃ Fin s) (w : List Bool) (b : ℕ) [NeZero b]
    (q σ : ℕ) (hq_pos : 0 < q) (fullSrc : List Bool)
    (hfullSrc_len : fullSrc.length = Encoding.width k s b)
    (hbase_step : (encNat w.length).length + (encNat b).length + (encNat σ).length +
      (encNat q).length ≤ (2 * (k + 1) + 4) * hpvBaseSpace k w.length b q)
    (value : ℕ → List Bool) (hvalue0 : value 0 = fullSrc)
    (hvalueSucc : ∀ i, 0 < i → i < q + 1 →
      value i = dagEvalGate M e w w.length b σ i fun a => value (dagChild k σ q i a))
    (hval_len : ∀ i < q + 1, (value i).length ≤ Encoding.width k s b)
    (hreach : Reachability.reach (dagEdge k (σ, q, hpvPebbleBudget (k * 3 + 1) (q + 1)))
      (q + 1) (q + 1) (List.replicate (q + 1) false)
      (Cslib.BitString.indicatorList {⟨q, Nat.lt_succ_self q⟩}) = true)
    (j : ℕ) (hj : j < 2 ^ (q + 2) - 1)
    (ws : Walk.State) (tbl : List (ℕ × List Bool))
    (hcur : (hpvWalkStepFn M e w b q σ fullSrc)^[j]
      ((List.replicate (q + 1) false,
        [(Cslib.BitString.indicatorList {⟨q, Nat.lt_succ_self q⟩}, q + 1)]), []) = (ws, tbl))
    (hcan : hpvCanStep (hpvMkWalkState M e w b q σ fullSrc j) = true)
    (hcall : hpvNeedsGate k q σ ws tbl) :
    ∃ d, (hpvEvaluator M e).machine.runFrom w
        (Sum.inl (hpvMkWalkState M e w b q σ fullSrc j)) d =
        Sum.inl (hpvMkWalkState M e w b q σ fullSrc (j + 1)) ∧
      ∀ t ≤ d, ((hpvEvaluator M e).encState ((hpvEvaluator M e).machine.runFrom w
        (Sum.inl (hpvMkWalkState M e w b q σ fullSrc j)) t)).length ≤
        hpvAllowance k (hpvConstK k s Q) w.length b q := by
  let pebbles := hpvPebbleBudget (k * 3 + 1) (q + 1)
  let ws' := Walk.step (dagEdge k (σ, q, pebbles)) (q + 1) ws
  let i := Descending.diffIndex ws.1 ws'.1
  let mkWalkState := hpvMkWalkState M e w b q σ fullSrc
  rcases hcall with ⟨hne, hgetf, hlenlt, hipos⟩
  obtain ⟨hws_enc, htbl_len, hst_len, hholds, hws_len, _⟩ :=
    hpv_walk_step_bounds M e w b q σ fullSrc value hvalue0 hvalueSucc hval_len hreach j
  obtain ⟨hws'_enc, _, _, _, hws'_len, _⟩ :=
    hpv_walk_step_bounds M e w b q σ fullSrc value hvalue0 hvalueSucc hval_len hreach (j + 1)
  have hstep_succ : (hpvWalkStepFn M e w b q σ fullSrc)^[j + 1]
      ((List.replicate (q + 1) false,
        [(Cslib.BitString.indicatorList {⟨q, Nat.lt_succ_self q⟩}, q + 1)]), []) =
      (ws', Descending.tableStep (dagChild k σ q) (dagEvalGate M e w w.length b σ)
        fullSrc pebbles ws.1 ws'.1 tbl) := by rw [Function.iterate_succ_apply', hcur]
  rw [hcur] at hws_enc htbl_len hholds hws_len
  rw [hstep_succ] at hws'_enc hws'_len
  have hlt_dagN : i < q + 1 := hws_len ▸ diffIndex_lt_of_ne hne (hws_len.trans hws'_len.symm)
  let s_req : HpvState := ⟨⟨w.length, b, σ, q⟩, 3, ⟨ws, ws', (2 ^ (q + 1 + 1) - 1) - j⟩,
    ⟨fullSrc, tbl, List.replicate ((q + 1) ^ 2) false⟩⟩
  have h1step : (hpvEvaluator M e).machine.runFrom w (Sum.inl (mkWalkState j)) 1 =
      Sum.inl s_req := by
    rw [hpv_phase2_step M e w b q σ fullSrc j hj ws tbl hcur hcan]
    dsimp only [hpvPhase2Finish, hpvPhase2Prep, Walk.roundStep, s_req, pebbles, ws']
    refine congrArg Sum.inl (ite_eq_left ?_)
    simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq]
    exact ⟨⟨⟨hne, hgetf⟩, hlenlt⟩, hipos⟩
  let words : QueryReplay.Assignments.Words k :=
    { previous := (tbl.lookup (dagChild k σ q i 0)).getD []
      providers := fun h δ =>
        (tbl.lookup (dagChild k σ q i (Fin.succ (finProdFinEquiv (h, δ))))).getD [] }
  obtain ⟨T_call, _, hT_halt, hT_pre, hT_state⟩ := QueryMachine.exists_first_halt_le
    (QueryReplay.CheckedGate.machine M e) w _ b
    (QueryReplay.Supplier.halted_runFrom_prepareWords M e w w.length b σ (i - 1) words)
  have hres_eq : hpvResume M e s_req ((QueryReplay.CheckedGate.machine M e).runFrom w
      (QueryReplay.Supplier.prepareWords e ⟨w.length, b, σ, i - 1, words⟩) T_call) =
      mkWalkState (j + 1) := by
    have hget_false : ws.1.getD i false = false := by simpa [i, ws', pebbles] using hgetf
    dsimp only [hpvResume, s_req, mkWalkState, hpvMkWalkState]
    rw [hstep_succ, hT_state]
    dsimp only [pebbles, ws', i] at hne hlenlt hipos hget_false ⊢
    simp only [Descending.tableStep, hne, ↓reduceIte, hget_false, Bool.false_eq_true, hlenlt,
      Descending.entry, hipos.ne',
      show 2 ^ (q + 1 + 1) - 1 - j - 1 = 2 ^ (q + 1 + 1) - 1 - (j + 1) by omega]
    rfl
  have hsreq_enc := hpv_walk_enc_bound w b q σ hq_pos fullSrc hfullSrc_len hbase_step
    3 _ ws ws' tbl (by decide) hws_enc hws'_enc htbl_len hst_len
  have hmk_raw (m : ℕ) := hpv_walk_mkLen_raw M e w b q σ hq_pos fullSrc hfullSrc_len
    hbase_step value hvalue0 hvalueSucc hval_len hreach m
  refine ⟨1 + (T_call + 2), ?_,
    QueryMachine.runFrom_add_encoding_le (hpvEvaluator M e).encState (Sum.inl (mkWalkState j))
      (T := 1) (U := T_call + 2) (fun t ht => ?_) (fun t ht => ?_)⟩
  · rw [QueryMachine.runFrom_add (M := (hpvEvaluator M e).machine)
      (start := (Sum.inl (mkWalkState j) : (hpvEvaluator M e).State)), h1step]
    exact (QueryMachine.withCalls_runFrom_call (hpvCaller M e)
      (QueryReplay.CheckedGate.machine M e) (hpvRequest e) (hpvResume M e) w s_req
      (QueryReplay.Supplier.prepareWords e ⟨w.length, b, σ, i - 1, words⟩) T_call
      rfl (by simp [hpvRequest, s_req, words, i]) hT_pre hT_halt).trans (congrArg Sum.inl hres_eq)
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ht with rfl | rfl
    · exact hpv_enc_le_allowance (hmk_raw j) (by dsimp only [hpvConstK]; omega)
    · rw [h1step]
      exact hpv_enc_le_allowance hsreq_enc (by dsimp only [hpvConstK]; omega)
  · rw [h1step]
    have hprev_len : words.previous.length ≤ Encoding.width k s b := by
      cases hl : tbl.lookup (dagChild k σ q i 0) with
      | none => simp [words, hl]
      | some v =>
        have hmem := List.mem_of_lookup_eq_some hl
        obtain ⟨v_idx, _, hv_idx⟩ := (hholds.mem_keys _).1 (List.mem_map_of_mem hmem)
        have hv_eq : v = value (dagChild k σ q i 0) := hholds.value_eq _ hmem
        simpa [words, hl, hv_eq, hv_idx] using hval_len v_idx v_idx.isLt
    have hcall_enc := QueryMachine.withCalls_runFrom_call_encoding_le (hpvCaller M e)
      (QueryReplay.CheckedGate.machine M e) (hpvRequest e) (hpvResume M e) w encHpv
      (QueryReplay.CheckedGate.encState (k := k) (Q := Q)) (s := s_req)
      (start := QueryReplay.Supplier.prepareWords e ⟨w.length, b, σ, i - 1, words⟩) (T := T_call)
      (C := (encHpv s_req).length + (encHpv (mkWalkState (j + 1))).length)
      (D := (hpvConstW k s + hpvConstGate k Q) * hpvBaseSpace k w.length b q)
      rfl (by simp [hpvRequest, s_req, words, i]) hT_pre hT_halt (by omega) (by rw [hres_eq]; omega)
      (fun u _ => hpv_callee_enc_le M e w b σ i q words u (by omega) hprev_len) t ht
    dsimp only [hpvEvaluator, s_req, mkWalkState] at hcall_enc ⊢
    refine hpv_enc_le_allowance (c := 128 * (3 * hpvConstW k s + 2 * (k + 1) + 65) +
      (hpvConstW k s + hpvConstGate k Q) + 4) (hcall_enc.trans ?_)
      (by dsimp only [hpvConstK]; omega)
    conv_rhs => rw [add_mul, add_mul, show (128 : ℕ) = 4 * 32 from rfl, mul_assoc 4, mul_assoc 4]
    exact le_trans (by linarith only [hsreq_enc, hmk_raw (j + 1)]) (Nat.le_add_right _ _)

private theorem hpv_walk_step_direct {k s : ℕ} {Q : Type} [Finite Q]
    (M : MultiTapeTM k Bool Q) (e : Q ≃ Fin s) (w : List Bool) (b q σ : ℕ)
    (fullSrc : List Bool) (j : ℕ) (hj : j < 2 ^ (q + 2) - 1)
    (ws : Walk.State) (tbl : List (ℕ × List Bool))
    (hcur : (hpvWalkStepFn M e w b q σ fullSrc)^[j]
      ((List.replicate (q + 1) false,
        [(Cslib.BitString.indicatorList {⟨q, Nat.lt_succ_self q⟩}, q + 1)]), []) = (ws, tbl))
    (hcan : hpvCanStep (hpvMkWalkState M e w b q σ fullSrc j) = true)
    (hncall : ¬hpvNeedsGate k q σ ws tbl) :
    (hpvEvaluator M e).machine.runFrom w (Sum.inl (hpvMkWalkState M e w b q σ fullSrc j)) 1 =
      Sum.inl (hpvMkWalkState M e w b q σ fullSrc (j + 1)) := by
  let pebbles := hpvPebbleBudget (k * 3 + 1) (q + 1)
  let ws' := Walk.step (dagEdge k (σ, q, pebbles)) (q + 1) ws
  let i := Descending.diffIndex ws.1 ws'.1
  have hcond : (ws.1 != ws'.1 && !ws.1.getD i false && decide (tbl.length < pebbles) &&
      decide (0 < i)) = false := Bool.eq_false_iff.mpr fun hc => by
    simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hc
    exact hncall ⟨hc.1.1.1, hc.1.1.2, hc.1.2, hc.2⟩
  have hstep_succ : (hpvWalkStepFn M e w b q σ fullSrc)^[j + 1]
      ((List.replicate (q + 1) false,
        [(Cslib.BitString.indicatorList {⟨q, Nat.lt_succ_self q⟩}, q + 1)]), []) =
      (ws', Descending.tableStep (dagChild k σ q) (dagEvalGate M e w w.length b σ)
        fullSrc pebbles ws.1 ws'.1 tbl) := by rw [Function.iterate_succ_apply', hcur]
  have htbl_eq : (if ws.1 = ws'.1 then tbl
      else if ws.1.getD i false then tbl.filter fun r => r.1 != i
      else if tbl.length < pebbles then (if i = 0 then (0, fullSrc) :: tbl else tbl)
      else tbl) =
      Descending.tableStep (dagChild k σ q) (dagEvalGate M e w w.length b σ)
        fullSrc pebbles ws.1 ws'.1 tbl := by
    simp only [Descending.tableStep, Descending.entry, i, pebbles]
    split_ifs with h1 h2 h3 h4
    · rfl
    · rfl
    · rw [h4]
    · exact absurd ⟨h1, by rw [Bool.eq_false_iff.mpr h2]; rfl, h3, Nat.pos_of_ne_zero h4⟩ hncall
    · rfl
  rw [hpv_phase2_step M e w b q σ fullSrc j hj ws tbl hcur hcan]
  dsimp only [hpvPhase2Finish, hpvPhase2Prep, Walk.roundStep, hpvMkWalkState]
  dsimp only [pebbles, ws', i] at hcond htbl_eq hstep_succ
  rw [hstep_succ, ite_eq_right (Bool.eq_false_iff.mp hcond), htbl_eq,
    show 2 ^ (q + 2) - 1 - j - 1 = 2 ^ (q + 2) - 1 - (j + 1) by omega]

private theorem hpv_walk_chain {k s : ℕ} {Q : Type} [Finite Q]
    (M : MultiTapeTM k Bool Q) (e : Q ≃ Fin s) (w : List Bool) (b : ℕ) [NeZero b]
    (q σ : ℕ) (hq_pos : 0 < q) (fullSrc : List Bool)
    (hfullSrc_len : fullSrc.length = Encoding.width k s b)
    (hbase_step : (encNat w.length).length + (encNat b).length + (encNat σ).length +
      (encNat q).length ≤ (2 * (k + 1) + 4) * hpvBaseSpace k w.length b q)
    (value : ℕ → List Bool) (hvalue0 : value 0 = fullSrc)
    (hvalueSucc : ∀ i, 0 < i → i < q + 1 →
      value i = dagEvalGate M e w w.length b σ i fun a => value (dagChild k σ q i a))
    (hval_len : ∀ i < q + 1, (value i).length ≤ Encoding.width k s b)
    (hreach : Reachability.reach (dagEdge k (σ, q, hpvPebbleBudget (k * 3 + 1) (q + 1)))
      (q + 1) (q + 1) (List.replicate (q + 1) false)
      (Cslib.BitString.indicatorList {⟨q, Nat.lt_succ_self q⟩}) = true) :
    ∃ U, (hpvEvaluator M e).machine.runFrom w
        (Sum.inl (hpvMkWalkState M e w b q σ fullSrc 0)) U =
      Sum.inl (hpvMkWalkState M e w b q σ fullSrc (2 ^ ((q + 1) + 1) - 1)) ∧
    ∀ t ≤ U, ((hpvEvaluator M e).encState ((hpvEvaluator M e).machine.runFrom w
        (Sum.inl (hpvMkWalkState M e w b q σ fullSrc 0)) t)).length ≤
      hpvAllowance k (hpvConstK k s Q) w.length b q := by
  let mkWalkState := hpvMkWalkState M e w b q σ fullSrc
  have hmkLen (j : ℕ) : ((hpvEvaluator M e).encState (Sum.inl (mkWalkState j))).length ≤
      hpvAllowance k (hpvConstK k s Q) w.length b q :=
    hpv_enc_le_allowance (hpv_walk_mkLen_raw M e w b q σ hq_pos fullSrc hfullSrc_len
      hbase_step value hvalue0 hvalueSucc hval_len hreach j)
      (by dsimp only [hpvConstK]; omega)
  refine QueryMachine.exists_runFrom_chain_encoding_le (M := (hpvEvaluator M e).machine) (w := w)
    (hpvEvaluator M e).encState (fun j => Sum.inl (mkWalkState j)) (2 ^ (q + 2) - 1) (hmkLen 0)
    fun j hj => ?_
  obtain ⟨_, _, _, _, hws_len, htop_le⟩ :=
    hpv_walk_step_bounds M e w b q σ fullSrc value hvalue0 hvalueSucc hval_len hreach j
  rcases hcur : (hpvWalkStepFn M e w b q σ fullSrc)^[j]
      ((List.replicate (q + 1) false,
        [(Cslib.BitString.indicatorList {⟨q, Nat.lt_succ_self q⟩}, q + 1)]), []) with ⟨ws, tbl⟩
  rw [hcur] at hws_len htop_le
  have hcan : hpvCanStep (mkWalkState j) = true := by
    dsimp only [mkWalkState, hpvMkWalkState]
    rw [hcur]
    simp only [hpvCanStep, Bool.and_eq_true, decide_eq_true_eq, List.length_replicate]
    exact ⟨⟨hws_len, htop_le⟩, le_rfl⟩
  by_cases hcall : hpvNeedsGate k q σ ws tbl
  · exact hpv_walk_step_call M e w b q σ hq_pos fullSrc hfullSrc_len hbase_step
      value hvalue0 hvalueSucc hval_len hreach j hj ws tbl hcur hcan hcall
  · have h1 := hpv_walk_step_direct M e w b q σ fullSrc j hj ws tbl hcur hcan hcall
    refine ⟨1, h1, fun t ht => ?_⟩
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ht with rfl | rfl
    · exact hmkLen j
    · rw [h1]
      exact hmkLen (j + 1)

private theorem length_encTable_singleton (k : ℕ) (v : List Bool) :
    (Descending.encTable [(k, v)]).length ≤ 4 * (encNat k).length + 2 * v.length + 5 := by
  have hl := length_encList_le (encProd encNat encBits) [(k, v)]
    (b := 2 * (encNat k).length + v.length + 1) fun p hp => by
      obtain rfl := List.mem_singleton.mp hp
      simp only [length_encProd, encBits_apply]
      omega
  rw [List.length_singleton, one_mul] at hl
  exact hl.trans (by omega)

private def phase1aNext (j : ℕ) : List Bool :=
  match j with
  | 0 => []
  | k + 1 => List.replicate k false ++ [true]

private theorem hpv_base_args_le {k N b q σ : ℕ} (hσ : σ < 3 ^ ((k + 1) * q)) :
    (encNat N).length + (encNat b).length + (encNat σ).length + (encNat q).length ≤
      (2 * (k + 1) + 4) * hpvBaseSpace k N b q := by
  let S_base := hpvBaseSpace k N b q
  have hN_sz : (encNat N).length ≤ Nat.log2 N + 1 := length_encNat_le_log2 le_rfl
  have hq_sq : q + 1 ≤ (q + 1) ^ 2 := Nat.le_self_pow (by decide) (q + 1)
  have hq_sz : (encNat q).length ≤ (q + 1) ^ 2 :=
    ((length_encNat_mono (Nat.le_succ q)).trans (length_encNat_le_self (q + 1))).trans hq_sq
  have hb_sz : (encNat b).length ≤ b := length_encNat_le_self b
  have hσ_sz : (encNat σ).length ≤ 2 * (k + 1) * q := pow_size_le_of_lt_pow hσ
  have hS_q2 : (q + 1) ^ 2 ≤ S_base := by dsimp only [S_base, hpvBaseSpace]; omega
  have hm_σ : 2 * (k + 1) * q ≤ 2 * (k + 1) * S_base :=
    Nat.mul_le_mul_left (2 * (k + 1)) (by omega)
  have hS_b : b ≤ S_base := by dsimp only [S_base, hpvBaseSpace]; omega
  have hS_N : Nat.log2 N + 1 ≤ S_base := by dsimp only [S_base, hpvBaseSpace]; omega
  have hdist : (2 * (k + 1) + 4) * S_base = 2 * (k + 1) * S_base + 4 * S_base := by ring
  change _ ≤ (2 * (k + 1) + 4) * S_base
  linarith only [hN_sz, hq_sz, hb_sz, hσ_sz, hS_q2, hm_σ, hS_b, hS_N, hdist]

private theorem hpv_phase0_run {k s : ℕ} {Q : Type} [Finite Q]
    (M : MultiTapeTM k Bool Q) (e : Q ≃ Fin s) (w : List Bool) (b : ℕ) [NeZero b] (q σ : ℕ)
    (hbase_step : (encNat w.length).length + (encNat b).length + (encNat σ).length +
      (encNat q).length ≤ (2 * (k + 1) + 4) * hpvBaseSpace k w.length b q) :
    let tailLen := (k + 1) * b.size + (2 + Encoding.windowBits k b)
    let fullSrc := InitialChunk.headerWord M e ++ List.replicate tailLen false
    (hpvEvaluator M e).machine.runFrom w ((hpvEvaluator M e).start ⟨w.length, b, σ, q⟩)
        (tailLen + 1) =
      Sum.inl (if q = 0
        then ⟨⟨w.length, b, σ, q⟩, 4, ⟨([], []), ([], []), 0⟩, ⟨fullSrc, [(0, fullSrc)], []⟩⟩
        else ⟨⟨w.length, b, σ, q⟩, 1, ⟨([], []), ([], []), 1⟩, ⟨fullSrc, [], []⟩⟩) ∧
    ∀ t ≤ tailLen + 1, ((hpvEvaluator M e).encState ((hpvEvaluator M e).machine.runFrom w
      ((hpvEvaluator M e).start ⟨w.length, b, σ, q⟩) t)).length ≤
      hpvAllowance k (hpvConstK k s Q) w.length b q := by
  intro tailLen fullSrc
  have hfullSrc_len : fullSrc.length = Encoding.width k s b := by
    rw [show fullSrc = List.ofFn (Encoding.encode (k := k) (b := b) e
      (some (MultiTapePTM.BlockComputation.initialView (MultiTapePTM.ofDeterministic M) b))) from
        (InitialChunk.encoded_initial_eq M e b).symm, List.length_ofFn]
  have hstep (j : ℕ) (hj : j ≤ tailLen) :
      (hpvEvaluator M e).machine.runFrom w ((hpvEvaluator M e).start ⟨w.length, b, σ, q⟩) j =
        Sum.inl ⟨⟨w.length, b, σ, q⟩, 0, ⟨([], []), ([], []), 0⟩,
          ⟨List.replicate j false, [], []⟩⟩ := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [QueryMachine.runFrom_succ, ih (Nat.le_of_succ_le hj),
        hpv_step_normal M e w _ 0 _ _ (by decide) (by decide)]
      simp only [hpvCallerStep, hpvStepPhase0, ↓reduceIte, List.length_replicate,
        List.replicate_succ]
      rw [ite_eq_left (by omega : j < tailLen)]
  have hend : (hpvEvaluator M e).machine.runFrom w ((hpvEvaluator M e).start ⟨w.length, b, σ, q⟩)
      (tailLen + 1) = Sum.inl (if q = 0
        then ⟨⟨w.length, b, σ, q⟩, 4, ⟨([], []), ([], []), 0⟩, ⟨fullSrc, [(0, fullSrc)], []⟩⟩
        else ⟨⟨w.length, b, σ, q⟩, 1, ⟨([], []), ([], []), 1⟩, ⟨fullSrc, [], []⟩⟩) := by
    rw [QueryMachine.runFrom_succ, hstep tailLen le_rfl,
      hpv_step_normal M e w _ 0 _ _ (by decide) (by decide)]
    simp only [hpvCallerStep, hpvStepPhase0, ↓reduceIte, List.length_replicate]
    rw [ite_eq_right (by omega : ¬ tailLen < tailLen)]
  refine ⟨hend, fun t ht => ?_⟩
  have hS_pos : 1 ≤ hpvBaseSpace k w.length b q := Nat.le_add_left 1 _
  have hsrc_le : Encoding.width k s b ≤ hpvConstW k s * hpvBaseSpace k w.length b q :=
    (hpv_width_le k s b).trans (Nat.mul_le_mul_left _ (by dsimp only [hpvBaseSpace]; omega))
  have hnilW : (Walk.encState (([], []) : Walk.State)).length ≤ 24 * hpvBaseSpace k w.length b q :=
    length_encState_nil.trans (by omega)
  have hnilT : (Descending.encTable []).length ≤
      2 * hpvConstW k s * hpvBaseSpace k w.length b q + 5 := by simp [Descending.encTable]
  rcases lt_or_eq_of_le ht with hlt | rfl
  · have hj : t ≤ tailLen := Nat.lt_succ_iff.mp hlt
    rw [hstep t hj]
    exact hpv_enc_le_allowance (hpv_state_enc_le hbase_step (by decide) hnilW hnilW
      ((show (encNat 0).length = 0 from rfl) ▸ Nat.zero_le _)
      (by
        rw [List.length_replicate]
        exact (hj.trans (by
          rw [← hfullSrc_len, List.length_append, List.length_replicate]
          omega)).trans hsrc_le)
      hnilT (Nat.zero_le _)) (by dsimp only [hpvConstK]; omega)
  · rw [hend]
    split_ifs
    · have htbl0 : (Descending.encTable [(0, fullSrc)]).length ≤
          2 * hpvConstW k s * hpvBaseSpace k w.length b q + 5 := by
        have h := length_encTable_singleton 0 fullSrc
        rw [hfullSrc_len, show (encNat 0).length = 0 from rfl] at h
        have h2 := Nat.mul_le_mul_left 2 hsrc_le
        rw [← mul_assoc] at h2
        omega
      exact hpv_enc_le_allowance (hpv_state_enc_le hbase_step (by decide) hnilW hnilW
        ((show (encNat 0).length = 0 from rfl) ▸ Nat.zero_le _)
        (hfullSrc_len ▸ hsrc_le) htbl0 (Nat.zero_le _)) (by dsimp only [hpvConstK]; omega)
    · exact hpv_enc_le_allowance (hpv_state_enc_le hbase_step (by decide) hnilW hnilW
        (by rw [show (encNat 1).length = 1 from rfl]; omega)
        (hfullSrc_len ▸ hsrc_le) hnilT (Nat.zero_le _)) (by dsimp only [hpvConstK]; omega)

private theorem hpv_phase1_run {k s : ℕ} {Q : Type} [Finite Q]
    (M : MultiTapeTM k Bool Q) (e : Q ≃ Fin s) (w : List Bool) (b q σ : ℕ)
    (fullSrc : List Bool) (hfullSrc_len : fullSrc.length = Encoding.width k s b)
    (hbase_step : (encNat w.length).length + (encNat b).length + (encNat σ).length +
      (encNat q).length ≤ (2 * (k + 1) + 4) * hpvBaseSpace k w.length b q) :
    let start1 : HpvState := ⟨⟨w.length, b, σ, q⟩, 1, ⟨([], []), ([], []), 1⟩, ⟨fullSrc, [], []⟩⟩
    (hpvEvaluator M e).machine.runFrom w (Sum.inl start1) ((q + 1) + (q + 1) ^ 2 + 1) =
      Sum.inl (hpvMkWalkState M e w b q σ fullSrc 0) ∧
    ∀ t ≤ (q + 1) + (q + 1) ^ 2, ((hpvEvaluator M e).encState ((hpvEvaluator M e).machine.runFrom w
      (Sum.inl start1) t)).length ≤ hpvAllowance k (hpvConstK k s Q) w.length b q := by
  intro start1
  let phase1a (j : ℕ) : HpvState :=
    ⟨⟨w.length, b, σ, q⟩, 1, ⟨(List.replicate j false, []), (phase1aNext j, []), 2 ^ (j + 1) - 1⟩,
      ⟨fullSrc, [], []⟩⟩
  have hp1a (j : ℕ) (hj : j ≤ q + 1) :
      (hpvEvaluator M e).machine.runFrom w (Sum.inl start1) j = Sum.inl (phase1a j) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [QueryMachine.runFrom_succ (M := (hpvEvaluator M e).machine)
        (start := (Sum.inl start1 : (hpvEvaluator M e).State)), ih (Nat.le_of_succ_le hj),
        hpv_step_normal M e w _ 1 _ _ (by decide) (by decide)]
      simp only [hpvCallerStep, hpvStepPhase1, phase1a, List.length_replicate, ↓reduceIte]
      rw [ite_eq_left (by omega : j < q + 1)]
      cases j with
      | zero => rfl
      | succ j =>
        have hpow : 2 * (2 ^ (j + 2) - 1) + 1 = 2 ^ (j + 3) - 1 := by
          have : 1 ≤ 2 ^ (j + 2) := Nat.one_le_two_pow
          rw [show 2 ^ (j + 3) = 2 * 2 ^ (j + 2) from pow_succ' 2 (j + 2)]
          omega
        simp only [phase1aNext, List.replicate_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false,
          decide_false, List.cons_append, hpow]
        rfl
  let dst := Cslib.BitString.indicatorList {⟨q, Nat.lt_succ_self q⟩}
  have hdst_eq : phase1aNext (q + 1) = dst := by
    rw [phase1aNext, replicate_append_singleton_eq_ofFn, ← indicatorSingleton_eq_ofFn]
  let phase1b (j : ℕ) : HpvState :=
    ⟨⟨w.length, b, σ, q⟩, 1, ⟨(List.replicate (q + 1) false, []), (dst, []), 2 ^ (q + 2) - 1⟩,
      ⟨fullSrc, [], List.replicate j false⟩⟩
  have hp1b (j : ℕ) (hj : j ≤ (q + 1) ^ 2) :
      (hpvEvaluator M e).machine.runFrom w (Sum.inl start1) ((q + 1) + j) =
        Sum.inl (phase1b j) := by
    induction j with
    | zero =>
      simpa only [Nat.add_zero, phase1a, phase1b, hdst_eq, List.replicate_zero] using
        hp1a (q + 1) le_rfl
    | succ j ih =>
      rw [← Nat.add_assoc, QueryMachine.runFrom_succ (M := (hpvEvaluator M e).machine)
        (start := (Sum.inl start1 : (hpvEvaluator M e).State)), ih (Nat.le_of_succ_le hj),
        hpv_step_normal M e w _ 1 _ _ (by decide) (by decide)]
      simp only [hpvCallerStep, hpvStepPhase1, phase1b, List.length_replicate,
        show ((1 : ℕ) = 0) = False from by decide, Nat.not_lt.mpr le_rfl,
        show j < (q + 1) ^ 2 by omega, ↓reduceIte]
      rfl
  have hwalkEnter : (hpvEvaluator M e).machine.runFrom w (Sum.inl start1)
      ((q + 1) + (q + 1) ^ 2 + 1) = Sum.inl (hpvMkWalkState M e w b q σ fullSrc 0) := by
    rw [QueryMachine.runFrom_succ (M := (hpvEvaluator M e).machine)
      (start := (Sum.inl start1 : (hpvEvaluator M e).State)), hp1b ((q + 1) ^ 2) le_rfl,
      hpv_step_normal M e w _ 1 _ _ (by decide) (by decide)]
    simp only [hpvCallerStep, hpvStepPhase1, List.length_replicate,
      show ((1 : ℕ) = 0) = False from by decide, Nat.not_lt.mpr le_rfl, ↓reduceIte,
      hpvMkWalkState, Function.iterate_zero_apply, Nat.sub_zero]
    rfl
  have hlen_p1 (w1 w2 pad : List Bool) (steps : ℕ) (hw1 : w1.length ≤ q + 1)
      (hw2 : w2.length ≤ q + 1) (hpad : pad.length ≤ (q + 1) ^ 2)
      (hst : (encNat steps).length ≤ q + 2) :
      ((hpvEvaluator M e).encState (Sum.inl
        ⟨⟨w.length, b, σ, q⟩, 1, ⟨(w1, []), (w2, []), steps⟩, ⟨fullSrc, [], pad⟩⟩)).length ≤
        hpvAllowance k (hpvConstK k s Q) w.length b q := by
    have hS_q2 : (q + 1) ^ 2 ≤ hpvBaseSpace k w.length b q := by dsimp only [hpvBaseSpace]; omega
    have hq_sq2 : q + 2 ≤ 2 * hpvBaseSpace k w.length b q :=
      (by nlinarith only : q + 2 ≤ 2 * (q + 1) ^ 2).trans (Nat.mul_le_mul_left 2 hS_q2)
    have hws_enc (u : List Bool) (hu : u.length ≤ q + 1) :
        (Walk.encState (u, [])).length ≤ 24 * hpvBaseSpace k w.length b q := by
      simp only [Walk.encState, length_encProd, encBits_apply, encList_nil, List.length_nil]
      omega
    exact hpv_enc_le_allowance (hpv_state_enc_le hbase_step (by decide)
      (hws_enc w1 hw1) (hws_enc w2 hw2) (hst.trans hq_sq2)
      (hfullSrc_len ▸ (hpv_width_le k s b).trans
        (Nat.mul_le_mul_left _ (by dsimp only [hpvBaseSpace]; omega)))
      (by simp [Descending.encTable]) (hpad.trans hS_q2)) (by dsimp only [hpvConstK]; omega)
  refine ⟨hwalkEnter, fun t ht => ?_⟩
  by_cases h1 : t ≤ q + 1
  · rw [hp1a t h1]
    exact hlen_p1 _ _ _ _ (by simp [h1])
      (by cases t with | zero => simp [phase1aNext] | succ t => simpa [phase1aNext] using h1)
      (by simp) (length_encNat_le_of_lt_two_pow
        (lt_of_lt_of_le (Nat.sub_lt (Nat.pow_pos (by decide)) (by decide))
          (Nat.pow_le_pow_right (by decide) (by omega))))
  · rw [show t = (q + 1) + (t - (q + 1)) by omega, hp1b _ (by omega)]
    exact hlen_p1 _ _ _ _ (by simp) (by simp [dst, Cslib.BitString.length_indicatorList])
      (by simp; omega) (length_encNat_le_of_lt_two_pow
        (Nat.sub_lt (Nat.pow_pos (by decide)) (by decide)))

private theorem hpv_dag_value_spec {k s : ℕ} {Q : Type}
    (M : MultiTapeTM k Bool Q) (e : Q ≃ Fin s) (w : List Bool) (b : ℕ) [NeZero b]
    (q σ : ℕ) (hq_pos : 0 < q) :
    let fullSrc := InitialChunk.headerWord M e ++
      List.replicate ((k + 1) * b.size + (2 + Encoding.windowBits k b)) false
    let value : ℕ → List Bool := fun i => List.ofFn (Encoding.encode (k := k) (b := b) e
      (MultiTapePTM.BlockComputation.value (MultiTapePTM.ofDeterministic M) w b
        (MultiTapePTM.scheduleOfNat k q σ) i))
    value 0 = fullSrc ∧
    (∀ i, 0 < i → i < q + 1 →
      value i = dagEvalGate M e w w.length b σ i fun a => value (dagChild k σ q i a)) ∧
    (∀ i < q + 1, (value i).length ≤ Encoding.width k s b) ∧
    Reachability.reach (dagEdge k (σ, q, hpvPebbleBudget (k * 3 + 1) (q + 1))) (q + 1) (q + 1)
      (List.replicate (q + 1) false)
      (Cslib.BitString.indicatorList {⟨q, Nat.lt_succ_self q⟩}) = true := by
  intro fullSrc value
  refine ⟨?_, ?_, fun i _ => by simp only [value, List.length_ofFn, le_refl], ?_⟩
  · simp only [value, MultiTapePTM.BlockComputation.value]
    exact InitialChunk.encoded_initial_eq M e b
  · intro i hi0 hidag
    rcases Nat.exists_eq_succ_of_ne_zero hi0.ne' with ⟨n, rfl⟩
    rw [Nat.succ_eq_add_one] at hidag ⊢
    have hnq : n < q := by omega
    simp only [dagEvalGate, Nat.add_sub_cancel]
    have hgate := QueryReplay.Supplier.finish_prepareWords_encode M e w b σ ⟨n, hnq⟩
      (MultiTapePTM.BlockComputation.value (MultiTapePTM.ofDeterministic M) w b
        (MultiTapePTM.scheduleOfNat k q σ) (dagChild k σ q (n + 1) 0))
      (fun h δ => MultiTapePTM.BlockComputation.value (MultiTapePTM.ofDeterministic M) w b
        (MultiTapePTM.scheduleOfNat k q σ)
        (dagChild k σ q (n + 1) (Fin.succ (finProdFinEquiv (h, δ)))))
    rw [hgate]
    dsimp only [value]
    congr 2
    have hchild_rw := dagChild_eq_blockTree (k := k) (q := q) σ hnq
    have hint := MultiTapePTM.BlockComputation.intervalGate_value
      (MultiTapePTM.ofDeterministic M) w b (MultiTapePTM.scheduleOfNat k q σ) hnq
    simp only [MultiTapePTM.BlockComputation.intervalGate, dite_eq_left hnq] at hint
    simpa only [hchild_rw] using hint.symm
  · exact (Descending.reach_wordStep_ready_iff_blackPebblable (dagChild k σ q)
      (fun i hi hiN a => (dagChild_lt k σ q i hi a).trans hiN)).mpr
      (blackPebblable_descending_hpvPebbleBudget (by omega) (by omega)
        (dagChild_lt k σ q) ⟨q, Nat.lt_succ_self q⟩)

/-- `hpvEvaluator` correctly decides every in-range movement schedule for `M` within exact
Hopcroft–Paul–Valiant pebbling space `hpvAllowance k K`. -/
theorem hpvEvaluator_correct {k s : ℕ} {Q : Type} [Finite Q]
    (M : MultiTapeTM k Bool Q) (e : Q ≃ Fin s) :
    ∃ K, (hpvEvaluator M e).Correct M (hpvAllowance k K) := by
  classical
  refine ⟨hpvConstK k s Q, fun w b hb q σ hσ => ?_⟩
  let tailLen := (k + 1) * b.size + (2 + Encoding.windowBits k b)
  let fullSrc := InitialChunk.headerWord M e ++ List.replicate tailLen false
  have hfullSrc_len : fullSrc.length = Encoding.width k s b := by
    dsimp only [fullSrc, tailLen]
    rw [← InitialChunk.encoded_initial_eq M e b, List.length_ofFn]
  have hbase_step := hpv_base_args_le (N := w.length) (b := b) hσ
  obtain ⟨hphase0_end, hphase0_len⟩ := hpv_phase0_run M e w b q σ hbase_step
  rcases Nat.eq_zero_or_pos q with rfl | hq_pos
  · refine ⟨tailLen + 1,
      by rw [hphase0_end]; simp [hpvEvaluator, hpvCaller, QueryMachine.withCalls], ?_, hphase0_len⟩
    rw [hphase0_end]
    simp only [↓reduceIte, hpvEvaluator, Sum.elim_inl, List.lookup, BEq.rfl, Option.getD_some]
    rw [← InitialChunk.encoded_initial_eq M e b, RootDecision.classify_ofFn_eq_decision_decode,
      Encoding.decode_encode]
    simpa only [MultiTapePTM.BlockComputation.value, Nat.zero_mul] using
      RootDecision.decision_value_eq_boundary M w b (MultiTapePTM.scheduleOfNat k 0 σ)
  · have hp0_ne : (hpvEvaluator M e).machine.runFrom w
        ((hpvEvaluator M e).start ⟨w.length, b, σ, q⟩) (tailLen + 1) =
        Sum.inl ⟨⟨w.length, b, σ, q⟩, 1, ⟨([], []), ([], []), 1⟩, ⟨fullSrc, [], []⟩⟩ := by
      rw [hphase0_end, ite_eq_right hq_pos.ne']
    obtain ⟨hphase1_end, hphase1_len⟩ :=
      hpv_phase1_run M e w b q σ fullSrc hfullSrc_len hbase_step
    let value : ℕ → List Bool := fun i => List.ofFn (Encoding.encode (k := k) (b := b) e
      (MultiTapePTM.BlockComputation.value (MultiTapePTM.ofDeterministic M) w b
        (MultiTapePTM.scheduleOfNat k q σ) i))
    obtain ⟨hvalue0, hvalueSucc, hval_len, hreach⟩ := hpv_dag_value_spec M e w b q σ hq_pos
    obtain ⟨U, hU_run, hU_bound⟩ := hpv_walk_chain M e w b q σ hq_pos fullSrc hfullSrc_len
      hbase_step value hvalue0 hvalueSucc hval_len hreach
    let endSt := hpvMkWalkState M e w b q σ fullSrc (2 ^ (q + 2) - 1)
    let haltedSt : HpvState := ⟨endSt.args, 4, ⟨endSt.walk.cur, endSt.walk.next, 0⟩, endSt.mem⟩
    have hfin_step : (hpvEvaluator M e).machine.step w (Sum.inl endSt) = Sum.inl haltedSt := by
      rw [hpv_step_normal M e w _ 2 _ _ (by decide) (by decide)]
      simp only [hpvCallerStep, show ((2 : ℕ) = 0) = False from by decide,
        show ((2 : ℕ) = 1) = False from by decide, ↓reduceIte, hpvStepPhase2, endSt, Nat.sub_self,
        haltedSt]
      cases (hpvWalkStepFn M e w b q σ fullSrc)^[2 ^ (q + 2) - 1] _
      rfl
    have hwalkEnter : (hpvEvaluator M e).machine.runFrom w
        ((hpvEvaluator M e).start ⟨w.length, b, σ, q⟩)
        ((tailLen + 1) + ((q + 1) + (q + 1) ^ 2 + 1)) =
        Sum.inl (hpvMkWalkState M e w b q σ fullSrc 0) := by
      rw [QueryMachine.runFrom_add, hp0_ne, hphase1_end]
    have hrun_tot : (hpvEvaluator M e).machine.runFrom w
        ((hpvEvaluator M e).start ⟨w.length, b, σ, q⟩)
        (((tailLen + 1) + ((q + 1) + (q + 1) ^ 2 + 1)) + U + 1) = Sum.inl haltedSt := by
      rw [QueryMachine.runFrom_succ, QueryMachine.runFrom_add, hwalkEnter, hU_run, hfin_step]
    have hmkLen_raw := hpv_walk_mkLen_raw M e w b q σ hq_pos fullSrc hfullSrc_len
      hbase_step value hvalue0 hvalueSucc hval_len hreach
    refine ⟨((tailLen + 1) + ((q + 1) + (q + 1) ^ 2 + 1)) + U + 1, by rw [hrun_tot]; rfl, ?_, ?_⟩
    · rw [hrun_tot]
      have hlookup := lookup_eq_of_joint_walk
        (dagEdge k (σ, q, hpvPebbleBudget (k * 3 + 1) (q + 1))) (dagChild k σ q)
        (dagEvalGate M e w w.length b σ) fullSrc (hpvPebbleBudget (k * 3 + 1) (q + 1)) (q + 1)
        value (dagChild_lt k σ q) hvalue0 hvalueSucc rfl hreach (v := ⟨q, Nat.lt_succ_self q⟩)
      simp only [hpvEvaluator, haltedSt, endSt, Sum.elim_inl, hlookup, Option.getD_some]
      rw [RootDecision.classify_ofFn_eq_decision_decode, Encoding.decode_encode]
      exact RootDecision.decision_value_eq_boundary M w b (MultiTapePTM.scheduleOfNat k q σ)
    · refine QueryMachine.runFrom_add_encoding_le (hpvEvaluator M e).encState _
        (QueryMachine.runFrom_add_encoding_le (hpvEvaluator M e).encState _
          (QueryMachine.runFrom_add_encoding_le (hpvEvaluator M e).encState _ hphase0_len
            fun t ht => by
              rw [hp0_ne]
              rcases lt_or_eq_of_le ht with hlt | rfl
              · exact hphase1_len t (Nat.lt_succ_iff.mp hlt)
              · rw [hphase1_end]
                exact hpv_enc_le_allowance (hmkLen_raw 0) (by dsimp only [hpvConstK]; omega))
          (by rw [hwalkEnter]; exact hU_bound)) fun t ht => ?_
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ht with rfl | rfl
      · rw [QueryMachine.runFrom_zero, QueryMachine.runFrom_add, hwalkEnter, hU_run]
        exact hpv_enc_le_allowance (hmkLen_raw (2 ^ (q + 2) - 1))
          (by dsimp only [hpvConstK]; omega)
      · rw [QueryMachine.runFrom_succ, QueryMachine.runFrom_zero, QueryMachine.runFrom_add,
          hwalkEnter, hU_run, hfin_step]
        have hr := hmkLen_raw (2 ^ (q + 2) - 1)
        have hdiff : (encHpv haltedSt).length ≤ (encHpv endSt).length + 4 := by
          simp only [haltedSt, endSt, hpvMkWalkState, Nat.sub_self, encHpv_apply, encHpvFields,
            length_encProd, show (encNat 4).length = 3 from rfl,
            show (encNat 2).length = 2 from rfl]
          omega
        have hS_pos : 1 ≤ hpvBaseSpace k w.length b q := Nat.le_add_left 1 _
        change (encHpv haltedSt).length + 1 ≤ _
        exact hpv_enc_le_allowance (c := 32 * (3 * hpvConstW k s + 2 * (k + 1) + 65) + 4)
          (by rw [add_mul]; linarith only [hr, hdiff, hS_pos]) (by dsimp only [hpvConstK]; omega)

/-! ## Driver space bound and `DTIME(t) ⊆ DSPACE(t / log₂ t)` via pebbling -/

/-- Per-guess workspace bound for `hpvAllowance` at dyadic parameters `hpvParameters`: for every
guess `g` and input length `N`, the inner driver term is bounded by
`(K + 1) * (165 * c_peb + 120) * (g / (log₂ g + 1) + (log₂ N + 1) + 1)`. -/
private theorem hpvAllowance_guess_le (k K N g : ℕ) :
    let d := k * 3 + 1
    let c_peb := d * (2 * d + 10)
    hpvAllowance k K N (hpvParameters.blockWidth g) (hpvParameters.horizon g) +
        (hpvParameters.blockWidth g).size + hpvParameters.horizon g ≤
      (K + 1) * (165 * c_peb + 120) * (g / (Nat.log2 g + 1) + 1) +
        (K + 1) * (Nat.log2 N + 1) := by
  intro d c_peb
  set b := hpvBlockWidth g
  set q := hpvHorizon g
  set G := g / (Nat.log2 g + 1) + 1
  have hb_div : b ≤ 3 * G := by have := hpvBlockWidth_le_div_log2 g; omega
  have hq_sq : (q + 1) ^ 2 ≤ 48 * G := by have := hpvHorizon_add_one_sq_le_div_log2 g; omega
  have hq_le : q + 1 ≤ (q + 1) ^ 2 := Nat.le_self_pow (by decide) (q + 1)
  have hpeb_log : hpvPebbleBudget d (q + 1) * (Nat.log2 (q + 1) + 1) ≤ 144 * c_peb * G := by
    have hlog_q : Nat.log2 (q + 1) + 1 ≤ q + 1 :=
      (natLog2_add_one_eq_size (Nat.succ_pos q)).symm ▸ Nat.size_le_self _
    calc
      hpvPebbleBudget d (q + 1) * (Nat.log2 (q + 1) + 1)
          ≤ (2 * c_peb * ((q + 1) / (Nat.log2 (q + 1) + 1)) + c_peb) * (Nat.log2 (q + 1) + 1) := by
        simpa only [c_peb, Nat.mul_assoc] using
          Nat.mul_le_mul_right (Nat.log2 (q + 1) + 1) (hpvPebbleBudget_le_mul_div d (q + 1))
      _ = 2 * c_peb * (((q + 1) / (Nat.log2 (q + 1) + 1)) * (Nat.log2 (q + 1) + 1)) +
          c_peb * (Nat.log2 (q + 1) + 1) := by ring
      _ ≤ 2 * c_peb * (q + 1) ^ 2 + c_peb * (q + 1) ^ 2 :=
        Nat.add_le_add (Nat.mul_le_mul_left _ ((Nat.div_mul_le_self _ _).trans hq_le))
          (Nat.mul_le_mul_left _ (hlog_q.trans hq_le))
      _ = 3 * c_peb * (q + 1) ^ 2 := by ring
      _ ≤ 3 * c_peb * (48 * G) := Nat.mul_le_mul_left _ hq_sq
      _ = 144 * c_peb * G := by ring
  have hpeb_b : hpvPebbleBudget d (q + 1) * b ≤ 21 * c_peb * G := by
    have hmix : ((q + 1) / (Nat.log2 (q + 1) + 1)) * b ≤ 9 * G := by
      have := hpvHorizon_div_log2_mul_blockWidth_le g
      omega
    calc
      hpvPebbleBudget d (q + 1) * b ≤
          (2 * c_peb * ((q + 1) / (Nat.log2 (q + 1) + 1)) + c_peb) * b := by
        simpa only [c_peb, Nat.mul_assoc] using
          Nat.mul_le_mul_right b (hpvPebbleBudget_le_mul_div d (q + 1))
      _ = 2 * c_peb * (((q + 1) / (Nat.log2 (q + 1) + 1)) * b) + c_peb * b := by ring
      _ ≤ 2 * c_peb * (9 * G) + c_peb * (3 * G) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ hmix) (Nat.mul_le_mul_left _ hb_div)
      _ = 21 * c_peb * G := by ring
  have hinner : (q + 1) ^ 2 + hpvPebbleBudget d (q + 1) * (b + Nat.log2 (q + 1) + 1) + b + 1 ≤
      (165 * c_peb + 60) * G := by
    have hmul_sum : hpvPebbleBudget d (q + 1) * (b + Nat.log2 (q + 1) + 1) =
        hpvPebbleBudget d (q + 1) * b + hpvPebbleBudget d (q + 1) * (Nat.log2 (q + 1) + 1) := by
      ring
    have hG1 : 1 ≤ G := Nat.succ_pos _
    linarith only [hmul_sum, hq_sq, hb_div, hpeb_b, hpeb_log, hG1]
  rw [hpvParameters_blockWidth, hpvParameters_horizon, hpvAllowance_eq, Nat.add_assoc]
  have hbq : b.size + q ≤ (K + 1) * (60 * G) :=
    (show b.size + q ≤ 60 * G by have := Nat.size_le_self b; omega).trans
      (Nat.le_mul_of_pos_left _ (Nat.succ_pos K))
  have hK_le : K * ((q + 1) ^ 2 + hpvPebbleBudget d (q + 1) * (b + Nat.log2 (q + 1) + 1) +
      b + Nat.log2 N + 1) ≤ (K + 1) * ((165 * c_peb + 60) * G) + (K + 1) * (Nat.log2 N + 1) :=
    (Nat.mul_le_mul (show K ≤ K + 1 by omega)
      (by omega : _ ≤ (165 * c_peb + 60) * G + (Nat.log2 N + 1))).trans_eq (by ring)
  linarith only [hK_le, hbq]

/-- The complete simulation driver with Hopcroft–Paul–Valiant parameters and pebbling evaluator
uses `O(x / (log₂ x + 1))` work-tape space for any affine time bound `c₁ * x + c₂` and input
length `N ≤ x`. -/
theorem hpvDriver_space_le_div_log (k K c₁ c₂ : ℕ) :
    ∃ C, ∀ N x : ℕ, N ≤ x →
      MultiTapePTM.BlockComputation.Driver.space k (hpvAllowance k K) hpvParameters N
          (c₁ * x + c₂) ≤
        C * (x / (Nat.log2 x + 1)) + C := by
  let d := k * 3 + 1
  let c_peb := d * (2 * d + 10)
  let A_coef := 64 * (k + 2) * (K + 1) * (165 * c_peb + 148)
  let c_x := c₁ + 1
  let d_x := c₂ + 1
  refine ⟨A_coef * (2 * c_x + 2 * d_x + 4), fun N x hNx => ?_⟩
  have hmax : max (N + 1) (c₁ * x + c₂) ≤ c_x * x + d_x := by
    have h1 : x ≤ c_x * x := Nat.le_mul_of_pos_left x (Nat.succ_pos c₁)
    have h2 : c₁ * x ≤ c_x * x := Nat.mul_le_mul_right x (Nat.le_succ c₁)
    dsimp only [d_x]
    exact max_le (by omega) (by omega)
  let Y := 2 * c_x * (x / (Nat.log2 x + 1)) + (2 * c_x + 2 * d_x + 4)
  have hguess_Y (g : ℕ) (hg : g ≤ max (N + 1) (c₁ * x + c₂)) :
      g / (Nat.log2 g + 1) + 1 ≤ Y := by
    have hg1 := div_log2_le_of_le (hg.trans hmax)
    have hg2 := div_log2_affine_le c_x d_x x
    dsimp only [Y]
    linarith only [hg1, hg2]
  have hN_Y : Nat.log2 N + 1 ≤ 8 * Y := by
    have h1 := natLog2_add_one_le_div_log2 N
    have h2 := div_log2_le_of_le hNx
    have hQ : 8 * (x / (Nat.log2 x + 1)) ≤ 16 * c_x * (x / (Nat.log2 x + 1)) :=
      Nat.mul_le_mul_right _ (by dsimp only [c_x]; omega)
    have h8Y : 8 * Y = 16 * c_x * (x / (Nat.log2 x + 1)) + 16 * c_x + 16 * d_x + 32 := by
      dsimp only [Y]
      ring
    linarith only [h1, h2, hQ, h8Y, Nat.succ_pos c₁]
  have hN_sz_Y : N.size ≤ 8 * Y :=
    (length_encNat_eq_size N ▸ length_encNat_le_log2 le_rfl).trans hN_Y
  have hmax_Y : (max (N + 1) (c₁ * x + c₂)).size + 1 ≤ 5 * Y := by
    set Mv := max (N + 1) (c₁ * x + c₂)
    rw [← natLog2_add_one_eq_size (lt_of_lt_of_le (Nat.succ_pos N) (le_max_left _ _))]
    have h1 := natLog2_add_one_le_div_log2 Mv
    have h2 := hguess_Y Mv le_rfl
    have hY1 : 1 ≤ Y := by dsimp only [Y]; omega
    linarith only [h1, h2, hY1]
  let X_g := (K + 1) * (165 * c_peb + 128) * Y
  have hdrv := MultiTapePTM.BlockComputation.Driver.space_le_of_le k (hpvAllowance k K)
    hpvParameters N (c₁ * x + c₂) X_g fun g hg => by
      have h1 := hpvAllowance_guess_le k K N g
      have h2 := Nat.mul_le_mul_left ((K + 1) * (165 * c_peb + 120)) (hguess_Y g hg)
      have h3 := Nat.mul_le_mul_left (K + 1) hN_Y
      dsimp only [X_g, c_peb, d] at h1 h2 ⊢
      linarith only [h1, h2, h3]
  have hY_le : Y ≤ (2 * c_x + 2 * d_x + 4) * (x / (Nat.log2 x + 1) + 1) := by
    dsimp only [Y]
    rw [Nat.mul_add_one]
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _
  have hsum : X_g + N.size + (max (N + 1) (c₁ * x + c₂)).size + 1 ≤
      (K + 1) * (165 * c_peb + 148) * Y := by
    have h20 : 20 * Y ≤ (K + 1) * (20 * Y) := Nat.le_mul_of_pos_left (20 * Y) (Nat.succ_pos K)
    dsimp only [X_g]
    linarith only [hN_sz_Y, hmax_Y, h20]
  calc
    MultiTapePTM.BlockComputation.Driver.space k (hpvAllowance k K) hpvParameters N (c₁ * x + c₂)
        ≤ 64 * (k + 2) * (X_g + N.size + (max (N + 1) (c₁ * x + c₂)).size + 1) := hdrv
    _ ≤ 64 * (k + 2) * ((K + 1) * (165 * c_peb + 148) * Y) := Nat.mul_le_mul_left _ hsum
    _ = A_coef * Y := by dsimp only [A_coef, c_peb, d]; ring
    _ ≤ A_coef * ((2 * c_x + 2 * d_x + 4) * (x / (Nat.log2 x + 1) + 1)) :=
      Nat.mul_le_mul_left _ hY_le
    _ = A_coef * (2 * c_x + 2 * d_x + 4) * (x / (Nat.log2 x + 1)) +
        A_coef * (2 * c_x + 2 * d_x + 4) := by ring

/-- Hopcroft–Paul–Valiant deterministic time-to-space inclusion via pure descending-DAG black
pebbling: `DTIME enc t ⊆ DSPACE enc (fun n => t n / (Nat.log2 (t n) + 1))` for every function
`t` satisfying `∀ n, n ≤ t n`, without time-constructibility. -/
theorem DTIME_subset_DSPACE_div_log_via_pebbling {α : Type*} (enc : α ↪ List Bool) (t : ℕ → ℕ)
    (ht : ∀ n, n ≤ t n) :
    DTIME enc t ⊆ DSPACE enc (fun n => t n / (Nat.log2 (t n) + 1)) := by
  classical
  rintro A ⟨c₁, c₂, k, Q, hfin, M, hM⟩
  let : Finite Q := hfin
  let : Fintype Q := Fintype.ofFinite Q
  obtain ⟨K, hE⟩ := hpvEvaluator_correct M (Fintype.equivFin Q)
  obtain ⟨simTime, simFactor, k', Q', hfin', sim, hsim⟩ :=
    Driver.computableInSpace_decision hE hpvParameters
      (⟨Subtype.val, Subtype.val_injective⟩ : Set.range enc ↪ List Bool)
      (fun w => c₁ * t w.val.length + c₂) fun ⟨val, a, ha⟩ => by
        subst ha
        simpa only [Function.Embedding.coeFn_mk, MultiTapeNTM.initCfg] using
          ((hM a).runFrom_of_le le_rfl).1
  obtain ⟨C, hC⟩ := hpvDriver_space_le_div_log k K c₁ c₂
  refine mem_DSPACE_iff.mpr ⟨simFactor * C, simFactor * C, fun a => simTime ⟨enc a, a, rfl⟩,
    k', Q', hfin', sim, fun a => ?_⟩
  obtain ⟨hcomp, htime, hspace⟩ := hsim ⟨enc a, a, rfl⟩
  have hbit : [decide ((M.runFrom (Cfg.init M.q₀ (enc a))
      (c₁ * t (enc a).length + c₂)).output = [true])] = [indicator A a] := by
    rw [show (M.runFrom (Cfg.init M.q₀ (enc a)) (c₁ * t (enc a).length + c₂)).output =
        [indicator A a] from ((hM a).runFrom_of_le le_rfl).2]
    cases indicator A a <;> rfl
  refine ⟨by change sim.Computes (enc a) [indicator A a]; rwa [← hbit], htime, hspace.mono ?_⟩
  have hle := Nat.mul_le_mul_left simFactor (hC (enc a).length (t (enc a).length) (ht _))
  simpa only [Function.Embedding.coeFn_mk, Nat.mul_add, ← Nat.mul_assoc] using hle

end Cslib.Complexity

