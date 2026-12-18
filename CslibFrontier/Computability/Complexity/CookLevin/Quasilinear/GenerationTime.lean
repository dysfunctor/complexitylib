/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Time
public import CslibFrontier.Computability.Complexity.Problems.ThreeSAT
import CslibFrontier.Computability.Complexity.CookLevin.Quasilinear.PolyTime
import CslibFrontier.Computability.Complexity.CookLevin.Quasilinear.TimeBound
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Bool
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.StreamFold
import CslibFrontier.Foundations.Data.List.Blocks
import CslibFrontier.Foundations.Data.Nat.BinarySize
import CslibFrontier.Tactic.NatLog
import CslibFrontier.Tactic.PolyTime

/-!
# Writing the quasi-linear Cook–Levin formula in quasi-linear time

The theorems here are a step after [van Melkebeek, Lemma 2.2][VanMelkebeek2007] for `k = 1`, not
the lemma: its time bound, adapted to the sequential multi-tape machines of this library. The
lemma's machines have random access, and its class of problems is not shown here to be covered.
Its second sentence, that a bit of the formula is computable in time polylogarithmic in `n` and
space `O(log n)`, is not proved either. Both remain open under #4225.

Let `H` be decided in nondeterministic time `O(t n)` on instances whose encoding has length `n`,
let `T = t n + n + 2`, and let `t n` be computable in binary from the instance within time
`O(T log ^ e T)`. Then `H` reduces to `ThreeSAT` by a map computable within time and space
`O(T log ^ d T)`, for some `d`, whose formulas have `O(T log³ T)` clauses and variables
(`Cslib.Complexity.CookLevin.Quasilinear.exists_cnf_quasilinear_of_mem_NTIME`). In particular a
problem in nondeterministic linear time on these machines reduces to `ThreeSAT` in time
`O(n log ^ d n)` (`Cslib.Complexity.CookLevin.Quasilinear.exists_cnf_quasilinear_of_mem_NTIME_id`).

The formula is that of `Cslib.Complexity.CookLevin.Quasilinear.exists_formula_of_mem_NTIME`.
Looking up the input symbol of each clause separately would cost a multi-tape machine time linear
in the instance for each clause. But the clauses that read the input form one stretch, in which each
next block reads the next symbol, so the formula is written in three passes: over a counter before
that stretch, over the instance within it, and over a counter after it. Each pass spends a
polynomial in `log T` on each clause.

## Main results

* `Cslib.Complexity.CookLevin.Quasilinear.exists_cnf_quasilinear_of_mem_NTIME`.
* `Cslib.Complexity.CookLevin.Quasilinear.exists_cnf_quasilinear_of_mem_NTIME_id`.

## References

* [D. van Melkebeek, *A Survey of Lower Bounds for Satisfiability and Related Problems*]
  [VanMelkebeek2007], Lemma 2.2.
-/

namespace Cslib.Complexity.CookLevin.Quasilinear

open Turing Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime Cslib.Logic.PL

/-! ### A stretch of clauses -/

/-- The clauses numbered consecutively from `i`, `w` of them for each bit `b` of `y`, each computed
from its number and `sym b`. -/
private def stretch (F : ℕ → Option Bool → Clause ℕ) (w : ℕ) (sym : Bool → Option Bool) :
    ℕ → List Bool → CNF ℕ
  | _, [] => []
  | i, b :: y => ((List.range w).map fun j => F (i + j) (sym b)) ++ stretch F w sym (i + w) y

private theorem stretch_eq_flatMap (F : ℕ → Option Bool → Clause ℕ) (w : ℕ)
    (sym : Bool → Option Bool) (i : ℕ) (y : List Bool) :
    stretch F w sym i y = (List.range y.length).flatMap fun t =>
      (List.range w).map fun j => F (i + w * t + j) (y[t]?.bind sym) := by
  induction y generalizing i with
  | nil => simp [stretch]
  | cons b y ih =>
    rw [stretch, ih, List.length_cons, List.range_succ_eq_map, List.flatMap_cons,
      List.flatMap_map]
    refine congrArg₂ _ (by simp) (congrArg (fun g => List.flatMap g _) (funext fun t => ?_))
    refine List.map_congr_left fun j _ => ?_
    rw [Nat.succ_eq_add_one, List.getElem?_cons_succ, Nat.mul_add_one]
    congr 1
    omega

/-- One clause for each of `m` numbers from `i`, none reading a symbol. -/
private theorem stretch_one (F : ℕ → Option Bool → Clause ℕ) (i m : ℕ) :
    stretch F 1 (fun _ => none) i (List.replicate m true) =
      (List.range m).map fun t => F (i + t) none := by
  induction m generalizing i with
  | zero => simp [stretch]
  | succ m ih =>
    rw [List.replicate_succ, stretch, ih, List.range_one, List.range_succ_eq_map]
    simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.map_map]
    refine congrArg₂ List.cons rfl (List.map_congr_left fun t _ => ?_)
    rw [Function.comp_apply]
    congr 1
    omega

/-- **The formula in three stretches**: the clauses before those of the input symbols and after
them do not read the word `x`, and block `t` of the clauses of the input symbols reads symbol `t`
only. -/
private theorem formula_eq_stretch (Λ : Layout) (D : MachineData) {x : List Bool}
    (hle : Λ.inSymStart D.pairs.length + 4 * Λ.G D.pairs.length * x.length ≤
      2 ^ Λ.addressBits D.pairs.length) :
    Λ.formula D (x[·]?) =
      stretch (fun i o => Λ.clauseAt D (fun _ => o) i) 1 (fun _ => none) 0
          (List.replicate (Λ.inSymStart D.pairs.length) true) ++
        stretch (fun i o => Λ.clauseAt D (fun _ => o) i) (4 * Λ.G D.pairs.length) some
          (Λ.inSymStart D.pairs.length) x ++
        stretch (fun i o => Λ.clauseAt D (fun _ => o) i) 1 (fun _ => none)
          (Λ.inSymStart D.pairs.length + 4 * Λ.G D.pairs.length * x.length)
          (List.replicate (2 ^ Λ.addressBits D.pairs.length -
            (Λ.inSymStart D.pairs.length + 4 * Λ.G D.pairs.length * x.length)) true) := by
  set P := Λ.inSymStart D.pairs.length with hP
  set w := 4 * Λ.G D.pairs.length with hw
  set m := 2 ^ Λ.addressBits D.pairs.length - (P + w * x.length) with hm
  have hsplit : 2 ^ Λ.addressBits D.pairs.length = P + w * x.length + m := by omega
  have hrange : List.range (w * x.length) =
      (List.range x.length).flatMap fun t => (List.range w).map (w * t + ·) := by
    simpa only [Nat.mul_comm] using (List.flatMap_range_mul x.length w).symm
  rw [stretch_one, stretch_one, stretch_eq_flatMap, Layout.formula, hsplit, List.range_add,
    List.range_add, List.map_append, List.map_append, List.map_map, List.map_map, hrange,
    List.map_flatMap]
  refine congrArg₂ _ (congrArg₂ _ ?_ ?_) ?_
  · refine List.map_congr_left fun i hi => ?_
    rw [Nat.zero_add]
    exact Λ.clauseAt_getElem?_eq_none D (Or.inl (List.mem_range.1 hi))
  · refine List.flatMap_congr fun t _ => ?_
    rw [List.map_map]
    refine List.map_congr_left fun j hj => ?_
    simp only [Function.comp_apply, Option.bind_fun_some, Nat.add_assoc]
    exact Λ.clauseAt_inSymStart_add D _ (List.mem_range.1 hj)
  · refine List.map_congr_left fun i _ => ?_
    exact Λ.clauseAt_getElem?_eq_none D (Or.inr (Nat.le_add_right _ _))

/-! ### The time of a pass -/

/-- Pass state `(kappa, clauseIdx)` tracking bit width `κ` and current clause number `i`. -/
private structure PassState where
  /-- Unary time-index bit width `κ`. -/
  kappa : ℕ
  /-- Binary current clause index `i`. -/
  clauseIdx : ℕ

private enc_structure encPassState : PassState where
  kappa : encUnary,
  clauseIdx : encNat

/-- Input `(state, word)` for writing a stretch of clauses in a single pass. -/
private structure StretchInput where
  /-- Initial bit width and clause index. -/
  state : PassState
  /-- Bit word iterated over during the pass. -/
  word : List Bool

private enc_structure encStretchInput : StretchInput where
  state : encPassState,
  word : (encList encBool)

/-- The state after a bit of the word: the next block starts `w κ` clause numbers later. -/
private def nextState (w : ℕ → ℕ) (q : PassState × Bool) : PassState :=
  ⟨q.1.kappa, q.1.clauseIdx + w q.1.kappa⟩

/-- The block of clauses written for a bit `b`: the `w κ` clauses from number `i`, in the layout
with `κ`. -/
private def block (F : (ℕ × ℕ) × Option Bool → Clause ℕ) (w : ℕ → ℕ) (sym : Bool → Option Bool)
    (q : PassState × Bool) : CNF ℕ :=
  (List.range (w q.1.kappa)).map fun j => F ((q.1.kappa, q.1.clauseIdx + j), sym q.2)

private theorem foldl_nextState (w : ℕ → ℕ) (s : PassState) (y : List Bool) :
    y.foldl (fun s b => nextState w (s, b)) s = ⟨s.kappa, s.clauseIdx + w s.kappa * y.length⟩ := by
  induction y generalizing s with
  | nil => simp
  | cons b y ih =>
    rw [List.foldl_cons, ih, List.length_cons, Nat.mul_add_one]
    exact congrArg (PassState.mk _) (by dsimp only [nextState]; omega)

/-- A stretch of clauses is the stream of the blocks of the bits of the word. -/
private theorem encList_stretch (F : (ℕ × ℕ) × Option Bool → Clause ℕ) (w : ℕ → ℕ)
    (sym : Bool → Option Bool) (s : PassState) (y : List Bool) :
    encList (encClause encNat)
        (stretch (fun i o => F ((s.kappa, i), o)) (w s.kappa) sym s.clauseIdx y) =
      streamEmit (nextState w) (fun q => encList (encClause encNat) (block F w sym q)) s y := by
  induction y generalizing s with
  | nil => rfl
  | cons b y ih =>
    rw [stretch, encList_append]
    exact congrArg _ (ih (nextState w (s, b)))

private theorem polyTime_nextState {w : ℕ → ℕ} (hw : ComputableInPolyTime w encUnary encUnary) :
    ComputableInPolyTime (nextState w) (encProd encPassState encBool) encPassState := by
  polytime [nextState]

private theorem polyTime_block {F : (ℕ × ℕ) × Option Bool → Clause ℕ}
    (hF : ComputableInPolyTime F (encProd (encProd encUnary encNat) (encSilentOption encBool))
      (encClause encNat))
    {w : ℕ → ℕ} (hw : ComputableInPolyTime w encUnary encUnary)
    {sym : Bool → Option Bool} (hsym : ComputableInPolyTime sym encBool (encSilentOption encBool)) :
    ComputableInPolyTime (block F w sym) (encProd encPassState encBool)
      (encList (encClause encNat)) := by
  polytime [block]

/-- The time of a pass over `y` bits with states of length at most `s ≤ 3 M`, from an input of
length at most `4 M + 3 y`, is linear in `y` times a power of `M`. -/
private theorem pass_time_le {M y d l s : ℕ} (hM : 1 ≤ M) (hl : l ≤ 4 * M + 3 * y)
    (hs : s ≤ 3 * M) :
    l + (y + 1) * s ^ d + 1 ≤ (3 ^ d + 12) * ((y + 1) * M ^ (d + 1)) ∧
      s ^ d + 1 ≤ (3 ^ d + 12) * ((y + 1) * M ^ (d + 1)) := by
  set Z := (y + 1) * M ^ (d + 1) with hZ
  have hpow : s ^ d ≤ 3 ^ d * M ^ (d + 1) := by
    refine (Nat.pow_le_pow_left hs d).trans ?_
    rw [Nat.mul_pow]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hM (Nat.le_succ d))
  have hMZ : M ≤ Z := (Nat.le_self_pow (Nat.succ_ne_zero d) M).trans
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  have hyZ : y + 1 ≤ Z := Nat.le_mul_of_pos_right _ (Nat.pow_pos hM)
  have hmul : (y + 1) * s ^ d ≤ 3 ^ d * Z := by
    refine (Nat.mul_le_mul_left _ hpow).trans (le_of_eq ?_)
    rw [hZ]
    ring
  have h3 : (3 ^ d + 12) * Z = 3 ^ d * Z + 12 * Z := by ring
  have := (Nat.le_mul_of_pos_left _ (Nat.succ_pos y)).trans hmul
  omega

/-- **A stretch of clauses is written in time linear in the word times a polynomial** in the number
`κ` of bits of a time and the length of the last clause number, for clauses computed in polynomial
time from `κ`, their number and a symbol. -/
private theorem exists_computableInTimeAndSpace_stretch
    {F : (ℕ × ℕ) × Option Bool → Clause ℕ}
    (hF : ComputableInPolyTime F (encProd (encProd encUnary encNat) (encSilentOption encBool))
      (encClause encNat))
    {w : ℕ → ℕ} (hw : ComputableInPolyTime w encUnary encUnary)
    {sym : Bool → Option Bool} (hsym : ComputableInPolyTime sym encBool (encSilentOption encBool)) :
    ∃ c d, ComputableInTimeAndSpace
      (fun p : StretchInput =>
        stretch (fun i o => F ((p.state.kappa, i), o)) (w p.state.kappa) sym p.state.clauseIdx
          p.word)
      encStretchInput encCNF
      (fun p => c * ((p.word.length + 1) *
        (p.state.kappa + (p.state.clauseIdx + w p.state.kappa * p.word.length).size + 1) ^ d))
      fun p => c * ((p.word.length + 1) *
        (p.state.kappa + (p.state.clauseIdx + w p.state.kappa * p.word.length).size + 1) ^ d) := by
  let I : StretchInput → ℕ := fun p => p.state.clauseIdx + w p.state.kappa * p.word.length
  have hsize (p : StretchInput) {i : ℕ} (hi : i ≤ I p) :
      (encPassState ⟨p.state.kappa, i⟩).length ≤ 2 * p.state.kappa + 1 + (I p).size := by
    rw [encPassState_apply, encPassStateFields, length_encProd]
    simp only [encUnary_apply, List.length_replicate, encNat_apply, Nat.size_eq_bits_len]
    exact Nat.add_le_add_left (Nat.size_le_size hi) _
  obtain ⟨c, d, h⟩ := ComputableInTimeAndSpace.streamFold_pair_list
    (encA := encBool) (encS := encPassState) (encB := encClause encNat)
    (encIn := encStretchInput)
    (g := fun p : StretchInput =>
      stretch (fun i o => F ((p.state.kappa, i), o)) (w p.state.kappa) sym p.state.clauseIdx p.word)
    StretchInput.state StretchInput.word (fun _ => rfl) (polyTime_nextState hw)
    (polyTime_block hF hw hsym)
    (fun p => encList_stretch F w sym p.state p.word)
    (lMax := fun p => 2 * p.state.kappa + 1 + (I p).size + 1)
    (fun p j _ => by
      change (encPassState
        ((p.word.take j).foldl (fun s b => nextState w (s, b)) p.state)).length ≤ _
      rw [foldl_nextState]
      refine (hsize p ?_).trans (Nat.le_succ _)
      exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (List.length_take_le' _ _)) _)
    (fun p j _ => by simp [encBool_apply])
  have hcost (p : StretchInput) :=
    pass_time_le (M := p.state.kappa + (I p).size + 1) (y := p.word.length) (d := d)
      (l := (encStretchInput p).length)
      (s := 2 * p.state.kappa + 1 + (I p).size + 1 + 1) (Nat.succ_pos _)
      (by
        have h1 : (encPassState p.state).length ≤ 2 * p.state.kappa + 1 + (I p).size :=
          hsize p (Nat.le_add_right p.state.clauseIdx _)
        rw [encStretchInput_apply, encStretchInputFields, length_encProd, length_encList_encBool]
        dsimp only
        omega)
      (by omega)
  refine ⟨c * (3 ^ d + 12), d + 1, h.mono (fun p => ?_) fun p => ?_⟩
  all_goals
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (by first | exact (hcost p).1 | exact (hcost p).2)

/-! ### Quasi-linear bounds -/

section

variable {α β γ : Type} {encIn : α ↪ List Bool} {encMid : β ↪ List Bool}
  {encOut : γ ↪ List Bool} {T : α → ℕ}

/-- `f` is computable within time and space `O(T log ^ d T)` for some `d`. -/
private def Quasi (T : α → ℕ) (f : α → β) (encIn : α ↪ List Bool) (encOut : β ↪ List Bool) : Prop :=
  ∃ d, ComputableInOWithOutput f encIn encOut (fun a => T a * Nat.log 2 (T a) ^ d)
    fun a => T a * Nat.log 2 (T a) ^ d

private theorem one_le_log (hT : ∀ a, 2 ≤ T a) (a : α) : 1 ≤ Nat.log 2 (T a) :=
  Nat.log_pos one_lt_two (hT a)

private theorem Quasi.of_le {f : α → β} {U V : α → ℕ}
    (h : ComputableInOWithOutput f encIn encMid U V)
    (C d : ℕ) (hU : ∀ a, U a ≤ C * (T a * Nat.log 2 (T a) ^ d))
    (hV : ∀ a, V a ≤ C * (T a * Nat.log 2 (T a) ^ d)) : Quasi T f encIn encMid :=
  ⟨d, h.mono C (fun a => (hU a).trans (Nat.mul_le_mul_left _ (Nat.le_succ _)))
    fun a => (hV a).trans (Nat.mul_le_mul_left _ (Nat.le_succ _))⟩

/-- A time bound alone gives a quasi-linear bound: a machine uses no more workspace, and writes no
longer a value, than its time allows. -/
private theorem Quasi.of_time {f : α → β} {S : α → ℕ} {d : ℕ}
    (h : ComputableInOWithOutput f encIn encMid (fun a => T a * Nat.log 2 (T a) ^ d) S) :
    Quasi T f encIn encMid := by
  obtain ⟨c, h, -⟩ := h
  obtain ⟨k, hk⟩ := h.exists_space_linear
  refine ⟨d, .of_bounds hk (k * c + c + k) (fun a => ?_) (fun a => ?_) fun a => ?_⟩
  · exact Nat.mul_le_mul_right _ (by omega)
  · rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc]
    exact Nat.add_le_add (Nat.le_add_right _ _) (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  · exact (h.length_le a).trans (Nat.mul_le_mul_right _ (by omega))

private theorem le_quasi (hT : ∀ a, 2 ≤ T a) {d e : ℕ} (h : d ≤ e) (a : α) :
    T a * Nat.log 2 (T a) ^ d ≤ T a * Nat.log 2 (T a) ^ e :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (one_le_log hT a) h)

private theorem Quasi.prod (hT : ∀ a, 2 ≤ T a) {f : α → β} {g : α → γ}
    (hf : Quasi T f encIn encMid) (hg : Quasi T g encIn encOut) :
    Quasi T (fun a => (f a, g a)) encIn (encProd encMid encOut) := by
  obtain ⟨d, hf⟩ := hf
  obtain ⟨e, hg⟩ := hg
  refine .of_le (hf.prod hg) 2 (max d e) (fun a => ?_) fun a => ?_
  all_goals
    have h1 := le_quasi hT (Nat.le_max_left d e) a
    have h2 := le_quasi hT (Nat.le_max_right d e) a
    omega

/-- A map within linear time and space keeps a quasi-linear bound. -/
private theorem Quasi.comp_linear {f : α → β} {g : β → γ} (hf : Quasi T f encIn encMid)
    (hg : ComputableInOWithOutput g encMid encOut (fun b => (encMid b).length)
      fun b => (encMid b).length) : Quasi T (fun a => g (f a)) encIn encOut := by
  obtain ⟨d, hf⟩ := hf
  exact ⟨d, hg.comp_linear hf⟩

/-- A map within time and space `U` keeps a quasi-linear bound, if `U` is quasi-linear on the
values of `f`. -/
private theorem Quasi.comp (hT : ∀ a, 2 ≤ T a) {f : α → β} {g : β → γ} {U : β → ℕ}
    (hf : Quasi T f encIn encMid) (hg : ComputableInOWithOutput g encMid encOut U U) (C e : ℕ)
    (hU : ∀ a, U (f a) ≤ C * (T a * Nat.log 2 (T a) ^ e)) :
    Quasi T (fun a => g (f a)) encIn encOut := by
  obtain ⟨d, hf⟩ := hf
  refine .of_le (hg.comp hf) (C + 1) (max d e) (fun a => ?_) fun a => ?_
  all_goals
    have h1 := le_quasi hT (Nat.le_max_left d e) a
    have h2 := (hU a).trans (Nat.mul_le_mul_left C (le_quasi hT (Nat.le_max_right d e) a))
    rw [Nat.add_one_mul]
    omega

/-- A polynomial-time map keeps a quasi-linear bound, if the values of `f` have polylogarithmic
length. -/
private theorem Quasi.comp_polyTime (hT : ∀ a, 2 ≤ T a) {f : α → β} {g : β → γ}
    (hf : Quasi T f encIn encMid) (hg : ComputableInPolyTime g encMid encOut) (C e : ℕ)
    (hlen : ∀ a, (encMid (f a)).length + 1 ≤ C * Nat.log 2 (T a) ^ e) :
    Quasi T (fun a => g (f a)) encIn encOut := by
  obtain ⟨d, e', hdeg⟩ := hg.exists_degree
  refine hf.comp hT hdeg.inO (C ^ d) (e * d) fun a => ?_
  refine (Nat.pow_le_pow_left (hlen a) d).trans ?_
  rw [Nat.mul_pow, ← pow_mul]
  exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by have := hT a; omega))

/-- **A counter in unary**: from a state and a number in binary to the state and a word of that
length, if the number is at most quasi-linear. -/
private theorem Quasi.replicate (hT : ∀ a, 2 ≤ T a) {σ : Type} {encS : σ ↪ List Bool}
    {s : α → σ} {m : α → ℕ} (h : Quasi T (fun a => (s a, m a)) encIn (encProd encS encNat))
    (C e : ℕ) (hm : ∀ a, m a ≤ C * (T a * Nat.log 2 (T a) ^ e)) :
    Quasi T (fun a => (s a, List.replicate (m a) true)) encIn
      (encProd encS (encList encBool)) := by
  have hs : Quasi T s encIn encS := h.comp_linear (ComputableInOWithOutput.fst encS encNat)
  have hm' : Quasi T m encIn encNat := h.comp_linear (ComputableInOWithOutput.snd encS encNat)
  have hu : Quasi T m encIn encUnary := hm'.comp hT ComputableInOWithOutput.natToUnary C e hm
  have hbits : Quasi T (fun a => List.replicate (m a) true) encIn encBits := by
    obtain ⟨d, hu⟩ := hu
    exact ⟨d, hu.of_enc_eq fun _ => rfl⟩
  exact hs.prod hT (hbits.comp_linear ComputableInDegree.bitsToList.inO_one)

/-- A stretch of clauses is written within a quasi-linear bound, if its start and its word are,
the word has quasi-linear length, and the numbers `κ` and those of the clauses have `O(log T)`
bits. -/
private theorem Quasi.of_stretch (hT : ∀ a, 2 ≤ T a) {F : (ℕ × ℕ) × Option Bool → Clause ℕ}
    (hF : ComputableInPolyTime F (encProd (encProd encUnary encNat) (encSilentOption encBool))
      (encClause encNat))
    {w : ℕ → ℕ} (hw : ComputableInPolyTime w encUnary encUnary)
    {sym : Bool → Option Bool} (hsym : ComputableInPolyTime sym encBool (encSilentOption encBool))
    {κ i : α → ℕ} {y : α → List Bool}
    (h : Quasi T (fun a => ((κ a, i a), y a)) encIn
      (encProd (encProd encUnary encNat) (encList encBool)))
    (C C' : ℕ) (hy : ∀ a, (y a).length + 1 ≤ C * (T a * Nat.log 2 (T a) ^ 3))
    (hbits : ∀ a, κ a + (i a + w (κ a) * (y a).length).size + 1 ≤ C' * Nat.log 2 (T a)) :
    Quasi T (fun a => stretch (fun i o => F ((κ a, i), o)) (w (κ a)) sym (i a) (y a)) encIn
      encCNF := by
  obtain ⟨c, d, hs⟩ := exists_computableInTimeAndSpace_stretch hF hw hsym
  have hst : Quasi T (fun a => StretchInput.mk ⟨κ a, i a⟩ (y a)) encIn encStretchInput :=
    h.comp_linear (ComputableInOWithOutput.of_eq
      (encIn := encProd (encProd encUnary encNat) (encList encBool))
      (encMid := encStretchInput)
      (f := fun ((κ, i), y) => StretchInput.mk ⟨κ, i⟩ y)
      fun ((_, _), _) => rfl)
  refine hst.comp hT (ComputableInOWithOutput.of_bounds hs c
    (fun _ => Nat.mul_le_mul_left _ (Nat.le_succ _))
    (fun _ => Nat.mul_le_mul_left _ (Nat.le_succ _))
    fun p => (hs.length_le p).trans (Nat.mul_le_mul_left _ (Nat.le_succ _)))
    (C * C' ^ d) (3 + d) fun a => ?_
  refine (Nat.mul_le_mul (hy a) (Nat.pow_le_pow_left (hbits a) d)).trans (le_of_eq ?_)
  rw [Nat.mul_pow, pow_add]
  ring

/-! ### The numbers of the formula -/

/-- The number of bits of a time, less one, for the numbers `v = (t n, n)`. -/
private def timeBits (K : ℕ) (v : ℕ × ℕ) : ℕ := max v.1.size (v.2 + 2).size + K

@[local fun_prop]
private theorem polyTime_timeBits (K : ℕ) :
    ComputableInPolyTime (timeBits K) (encProd encNat encNat) encUnary := by
  have := binary_size
  polytime [timeBits]

variable (enc : α ↪ List Bool) (t : ℕ → ℕ)

/-- The numbers `(t n, n)` of an instance whose encoding has length `n`. -/
private def numbers (a : α) : ℕ × ℕ := (t (enc a).length, (enc a).length)

/-- `T = t n + n + 2`, for an instance whose encoding has length `n`. -/
private def scale (a : α) : ℕ := t (enc a).length + (enc a).length + 2

private theorem two_le_scale (a : α) : 2 ≤ scale enc t a := Nat.le_add_left 2 _

private theorem size_scale_le (a : α) : (scale enc t a).size ≤ 2 * Nat.log 2 (scale enc t a) := by
  have := Nat.size_le_log_two_add_one (scale enc t a)
  have := one_le_log (two_le_scale enc t) a
  omega

private theorem quasi_enc : Quasi (scale enc t) (fun a => enc a) enc encBits := by
  refine .of_le (ComputableInOWithOutput.of_eq (encIn := enc) (encMid := encBits) fun _ => rfl) 1 0
    (fun a => ?_) fun a => ?_
  all_goals simp only [scale, pow_zero]; omega

private theorem quasi_numbers
    (ht : Quasi (scale enc t) (fun a => t (enc a).length) enc encNat) :
    Quasi (scale enc t) (numbers enc t) enc (encProd encNat encNat) := by
  have hT := two_le_scale enc t
  have hn : Quasi (scale enc t) (fun a => (enc a).length) enc encNat := by
    refine (quasi_enc enc t).comp hT ComputableInOWithOutput.lengthNat 1 0 fun a => ?_
    simp only [scale, pow_zero]
    omega
  exact ht.prod hT hn

private theorem length_numbers_le (a : α) :
    (encProd encNat encNat (numbers enc t a)).length + 1 ≤ 8 * Nat.log 2 (scale enc t a) ^ 1 := by
  have h1 : (t (enc a).length).size ≤ (scale enc t a).size :=
    Nat.size_le_size (by unfold scale; omega)
  have h2 : (enc a).length.size ≤ (scale enc t a).size :=
    Nat.size_le_size (by unfold scale; omega)
  have := size_scale_le enc t a
  have := one_le_log (two_le_scale enc t) a
  rw [length_encProd, pow_one]
  simp only [numbers, encNat_apply, Nat.size_eq_bits_len]
  omega

/-- The number of bits of a time and the length of a clause number together are `O(log T)`, for
clause numbers `O(T log³ T)`. -/
private theorem timeBits_add_size_le (K c : ℕ) (a : α) {i : ℕ}
    (hi : i ≤ c * (scale enc t a * Nat.log 2 (scale enc t a) ^ 3)) :
    timeBits K (numbers enc t a) + i.size + 1 ≤
      (K + c.size + 12) * Nat.log 2 (scale enc t a) := by
  have hlog := one_le_log (two_le_scale enc t) a
  have hsize := size_scale_le enc t a
  have h1 : max (t (enc a).length).size ((enc a).length + 2).size ≤ (scale enc t a).size :=
    max_le (Nat.size_le_size (by unfold scale; omega)) (Nat.size_le_size (by unfold scale; omega))
  have h2 : i ≤ c * scale enc t a ^ 4 := by
    refine hi.trans (Nat.mul_le_mul_left c ?_)
    rw [pow_succ' (scale enc t a) 3]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.log_le_self _ _) 3)
  have h3 : i.size ≤ c.size + (4 * (scale enc t a).size + 1) :=
    (Nat.size_le_size h2).trans
      ((Nat.size_mul_le _ _).trans (Nat.add_le_add_left (Nat.size_pow_le _ _) _))
  have := Nat.le_mul_of_pos_right K hlog
  have := Nat.le_mul_of_pos_right c.size hlog
  have e : (K + c.size + 12) * Nat.log 2 (scale enc t a) = K * Nat.log 2 (scale enc t a) +
      c.size * Nat.log 2 (scale enc t a) + 12 * Nat.log 2 (scale enc t a) := by ring
  unfold timeBits numbers
  dsimp only
  omega

/-! ### Writing the formula -/

/-- **The clauses that read no symbol are written within a quasi-linear bound**: the `m v` clauses
from number `i v`, for `i` and `m` computed in polynomial time from `v = (t n, n)` with
`i v + m v = O(T log³ T)`. -/
private theorem quasi_counter (K c : ℕ) {F : (ℕ × ℕ) × Option Bool → Clause ℕ}
    (hF : ComputableInPolyTime F (encProd (encProd encUnary encNat) (encSilentOption encBool))
      (encClause encNat))
    (ht : Quasi (scale enc t) (fun a => t (enc a).length) enc encNat)
    {i m : ℕ × ℕ → ℕ} (hi : ComputableInPolyTime i (encProd encNat encNat) encNat)
    (hm : ComputableInPolyTime m (encProd encNat encNat) encNat)
    (hle : ∀ a, i (numbers enc t a) + m (numbers enc t a) ≤
      c * (scale enc t a * Nat.log 2 (scale enc t a) ^ 3)) :
    Quasi (scale enc t) (fun a => stretch (fun j o => F ((timeBits K (numbers enc t a), j), o)) 1
      (fun _ => none) (i (numbers enc t a)) (List.replicate (m (numbers enc t a)) true))
      enc encCNF := by
  have hT := two_le_scale enc t
  have hm' (a : α) : m (numbers enc t a) ≤ c * (scale enc t a * Nat.log 2 (scale enc t a) ^ 3) :=
    (Nat.le_add_left _ _).trans (hle a)
  have h0 : Quasi (scale enc t) (fun a => ((timeBits K (numbers enc t a), i (numbers enc t a)),
      m (numbers enc t a))) enc (encProd (encProd encUnary encNat) encNat) :=
    (quasi_numbers enc t ht).comp_polyTime hT (((polyTime_timeBits K).prod hi).prod hm) 8 1
      (length_numbers_le enc t)
  have hone : ComputableInPolyTime (fun _ : ℕ => 1) encUnary encUnary := const 1
  have hnone : ComputableInPolyTime (fun _ : Bool => (none : Option Bool)) encBool
      (encSilentOption encBool) := const none
  refine (h0.replicate hT c 3 hm').of_stretch hT hF hone hnone (c + 1) (K + c.size + 12)
    (fun a => ?_) fun a => ?_
  · have := hm' a
    have : 0 < scale enc t a * Nat.log 2 (scale enc t a) ^ 3 :=
      Nat.mul_pos (by have := hT a; omega) (Nat.pow_pos (one_le_log hT a))
    rw [List.length_replicate, Nat.add_one_mul]
    omega
  · rw [List.length_replicate, Nat.one_mul]
    exact timeBits_add_size_le enc t K c a (hle a)

/-- **The formula of a layout is written within a quasi-linear bound** if `t n` is, for the layout
whose times have `max (size (t n)) (size (n + 2)) + K + 1` bits, if it has `O(T log³ T)` clauses. -/
private theorem quasi_formula (k S : ℕ) (D : MachineData) (K c : ℕ)
    (hMAXI : ∀ a, (enc a).length ≤ (Layout.mk k S (timeBits K (numbers enc t a))).MAXI)
    (hlen : ∀ a, 2 ^ (Layout.mk k S (timeBits K (numbers enc t a))).addressBits D.pairs.length ≤
      c * (scale enc t a * Nat.log 2 (scale enc t a) ^ 3))
    (ht : Quasi (scale enc t) (fun a => t (enc a).length) enc encNat) :
    Quasi (scale enc t)
      (fun a => (Layout.mk k S (timeBits K (numbers enc t a))).formula D ((enc a)[·]?))
      enc encCNF := by
  have hT := two_le_scale enc t
  -- the first clause of the input symbols, the clauses for each symbol, the first clause after
  -- them, and the number of clauses
  let P : ℕ × ℕ → ℕ := fun v => (Layout.mk k S (timeBits K v)).inSymStart D.pairs.length
  let w : ℕ → ℕ := fun κ => 4 * (Layout.mk k S κ).G D.pairs.length
  let Q : ℕ × ℕ → ℕ := fun v => P v + w (timeBits K v) * v.2
  let L : ℕ × ℕ → ℕ := fun v => 2 ^ (Layout.mk k S (timeBits K v)).addressBits D.pairs.length
  have hQL (a : α) : Q (numbers enc t a) ≤ L (numbers enc t a) :=
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (hMAXI a)) _).trans
      ((Layout.mk k S (timeBits K (numbers enc t a))).inSymStart_add_le D.pairs.length)
  have := Layout.computableInPolyTime_inSymStart k S D.pairs.length
  have := Layout.computableInPolyTime_G k S D.pairs.length
  have hP : ComputableInPolyTime P (encProd encNat encNat) encNat := by polytime
  have hw : ComputableInPolyTime w encUnary encUnary := by polytime
  have hQ : ComputableInPolyTime Q (encProd encNat encNat) encNat := by
    dsimp only [Q]
    polytime
  have hL : ComputableInPolyTime L (encProd encNat encNat) encNat :=
    binary_two_pow.comp (Layout.computableInPolyTime_addressBits k S D.pairs.length
      (polyTime_timeBits K))
  have hF := Layout.computableInPolyTime_clauseAt_symbol k S D
  have hzero : ComputableInPolyTime (fun _ : ℕ × ℕ => 0) (encProd encNat encNat) encNat := const 0
  -- before the clauses of the input symbols
  have hA := quasi_counter enc t K c hF ht hzero hP fun a => by
    rw [Nat.zero_add]
    exact (Nat.le_add_right _ _).trans ((hQL a).trans (hlen a))
  -- after them
  have hC := quasi_counter enc t K c hF ht hQ (binary_sub' hL hQ) fun a =>
    (Nat.add_sub_cancel' (hQL a)).le.trans (hlen a)
  -- the clauses of the input symbols
  have hsome : ComputableInPolyTime (some : Bool → Option Bool) encBool (encSilentOption encBool) :=
    optionSome encBool
  have h0 : Quasi (scale enc t) (fun a => ((timeBits K (numbers enc t a), P (numbers enc t a)),
      enc a)) enc (encProd (encProd encUnary encNat) (encList encBool)) :=
    ((quasi_numbers enc t ht).comp_polyTime hT ((polyTime_timeBits K).prod hP) 8 1
      (length_numbers_le enc t)).prod hT
      ((quasi_enc enc t).comp_linear ComputableInDegree.bitsToList.inO_one)
  have hB := h0.of_stretch hT hF hw hsome 1 (K + c.size + 12)
    (fun a => by
      have h1 : (enc a).length + 1 ≤ scale enc t a := by unfold scale; omega
      rw [Nat.one_mul]
      exact h1.trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (one_le_log hT a))))
    fun a => timeBits_add_size_le enc t K c a ((hQL a).trans (hlen a))
  obtain ⟨dA, hA⟩ := hA
  obtain ⟨dB, hB⟩ := hB
  obtain ⟨dC, hC⟩ := hC
  refine .of_le
    ((ComputableInOWithOutput.listAppend' (ComputableInOWithOutput.listAppend' hA hB) hC).of_enc_eq
    (g := fun a => (Layout.mk k S (timeBits K (numbers enc t a))).formula D ((enc a)[·]?))
    (encC := encCNF) fun a => ?_) 3 (max dA (max dB dC)) (fun a => ?_) fun a => ?_
  · exact congrArg _ (formula_eq_stretch _ D (hQL a))
  all_goals
    have h1 := le_quasi hT (show dA ≤ max dA (max dB dC) by omega) a
    have h2 := le_quasi hT (show dB ≤ max dA (max dB dC) by omega) a
    have h3 := le_quasi hT (show dC ≤ max dA (max dB dC) by omega) a
    omega

end

/-- **The quasi-linear Cook–Levin formula is written in quasi-linear time.** A step after
[van Melkebeek, Lemma 2.2][VanMelkebeek2007] for `k = 1`, not the lemma, whose machines have random
access (see the module docstring). Let `H` be in nondeterministic time `O(t n)` on the multi-tape
machines of this library, let `T = t n + n + 2`, and let `t n` be computable in binary from an
instance whose encoding has length `n` within time `O(T log ^ e T)`. Then `H` reduces to
`ThreeSAT` by a map computable within time and space `O(T log ^ d T)` for some `d`, whose formulas
have clauses of three literals, `O(T log³ T)` clauses and variables. -/
public theorem exists_cnf_quasilinear_of_mem_NTIME {α : Type} {enc : α ↪ List Bool} {t : ℕ → ℕ}
    {H : Set α} (hH : H ∈ Complexity.NTIME enc t) {e : ℕ} {S : α → ℕ}
    (ht : ComputableInOWithOutput (fun a => t (enc a).length) enc encNat
      (fun a => (t (enc a).length + (enc a).length + 2) *
        Nat.log 2 (t (enc a).length + (enc a).length + 2) ^ e) S) :
    ∃ (c d : ℕ) (f : α → CNF ℕ),
      ComputableInOWithOutput f enc encCNF
        (fun a => (t (enc a).length + (enc a).length + 2) *
          Nat.log 2 (t (enc a).length + (enc a).length + 2) ^ d)
        (fun a => (t (enc a).length + (enc a).length + 2) *
          Nat.log 2 (t (enc a).length + (enc a).length + 2) ^ d) ∧
      ∀ a : α,
        let T := t (enc a).length + (enc a).length + 2
        (a ∈ H ↔ f a ∈ ThreeSAT) ∧ (f a).length ≤ c * T * Nat.log 2 T ^ 3 ∧
          (∀ d ∈ f a, ∀ l ∈ d, l.1 < c * T * Nat.log 2 T ^ 3) ∧ ∀ d ∈ f a, d.length = 3 := by
  obtain ⟨k, w, D, K, c, h⟩ := exists_formula_of_mem_NTIME hH
  have hMAXI (a : α) : (enc a).length ≤ (Layout.mk k w (timeBits K (numbers enc t a))).MAXI :=
    (h a).2.1.le.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have hlen (a : α) :
      2 ^ (Layout.mk k w (timeBits K (numbers enc t a))).addressBits D.pairs.length ≤
        c * (scale enc t a * Nat.log 2 (scale enc t a) ^ 3) :=
    (Layout.length_formula _ D ((enc a)[·]?)).symm.trans_le
      ((h a).2.2.1.trans_eq (Nat.mul_assoc _ _ _))
  obtain ⟨d, hd⟩ := quasi_formula enc t k w D K c hMAXI hlen (.of_time ht)
  refine ⟨c, d, _, hd, fun a => ?_⟩
  obtain ⟨hsat, -, hl, hv⟩ := h a
  exact ⟨hsat.trans ⟨fun hs => ⟨fun d hd => (Layout.length_of_mem_formula _ _ _ hd).le, hs⟩,
    And.right⟩, hl, hv, fun d hd => Layout.length_of_mem_formula _ _ _ hd⟩

/-- **Multi-tape nondeterministic linear time reduces to 3SAT in quasi-linear time.** A step after
[van Melkebeek, Lemma 2.2][VanMelkebeek2007] for `k = 1`, not the lemma, whose machines have random
access (see the module docstring): a problem in nondeterministic time `O(n)` on the multi-tape
machines of this library reduces to `ThreeSAT` by a map computable within time and space
`O(n log ^ d n)` for some `d`, whose formulas have clauses of three literals, `O(n log³ n)` clauses
and variables. -/
public theorem exists_cnf_quasilinear_of_mem_NTIME_id {α : Type} {enc : α ↪ List Bool}
    {H : Set α} (hH : H ∈ Complexity.NTIME enc fun n => n) :
    ∃ (c d : ℕ) (f : α → CNF ℕ),
      ComputableInOWithOutput f enc encCNF
        (fun a => ((enc a).length + 2) * Nat.log 2 ((enc a).length + 2) ^ d)
        (fun a => ((enc a).length + 2) * Nat.log 2 ((enc a).length + 2) ^ d) ∧
      ∀ a : α,
        let n := (enc a).length + 2
        (a ∈ H ↔ f a ∈ ThreeSAT) ∧ (f a).length ≤ c * n * Nat.log 2 n ^ 3 ∧
          (∀ d ∈ f a, ∀ l ∈ d, l.1 < c * n * Nat.log 2 n ^ 3) ∧ ∀ d ∈ f a, d.length = 3 := by
  have henc : ComputableInOWithOutput (fun a => enc a) enc encBits (fun a => (enc a).length)
      fun a => (enc a).length := ComputableInOWithOutput.of_eq fun _ => rfl
  have ht : ComputableInOWithOutput (fun a => (enc a).length) enc encNat
      (fun a => ((enc a).length + (enc a).length + 2) *
        Nat.log 2 ((enc a).length + (enc a).length + 2) ^ 0) _ :=
    (ComputableInOWithOutput.lengthNat.comp henc).mono_time 2 fun a =>
      by simp only [pow_zero]; omega
  obtain ⟨c, d, f, hf, h⟩ := exists_cnf_quasilinear_of_mem_NTIME (t := fun n => n) hH ht
  -- `log (2 n + 2) ≤ 2 log (n + 2)`
  have key (n e : ℕ) : (n + n + 2) * Nat.log 2 (n + n + 2) ^ e ≤
      2 ^ (e + 1) * ((n + 2) * Nat.log 2 (n + 2) ^ e) := by
    have h2 : Nat.log 2 (n + n + 2) ≤ 2 * Nat.log 2 (n + 2) := by nat_log
    calc (n + n + 2) * Nat.log 2 (n + n + 2) ^ e
        ≤ (2 * (n + 2)) * (2 * Nat.log 2 (n + 2)) ^ e :=
          Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left h2 e)
      _ = _ := by rw [Nat.mul_pow, pow_succ]; ring
  refine ⟨c * 2 ^ 4, d, f, hf.mono (2 ^ (d + 1))
    (fun a => (key _ d).trans (Nat.mul_le_mul_left _ (Nat.le_succ _)))
    (fun a => (key _ d).trans (Nat.mul_le_mul_left _ (Nat.le_succ _))), fun a => ?_⟩
  intro n
  obtain ⟨hsat, hl, hv, hthree⟩ := h a
  have hc : c * ((enc a).length + (enc a).length + 2) *
      Nat.log 2 ((enc a).length + (enc a).length + 2) ^ 3 ≤ c * 2 ^ 4 * n * Nat.log 2 n ^ 3 := by
    have := Nat.mul_le_mul_left c (key (enc a).length 3)
    refine (Nat.mul_assoc _ _ _).trans_le (this.trans (le_of_eq ?_))
    simp only [n]
    ring
  exact ⟨hsat, hl.trans hc, fun d hd l hl' => (hv d hd l hl').trans_le hc, hthree⟩

end Cslib.Complexity.CookLevin.Quasilinear
