/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public meta import Lean.Elab.Tactic
public import CslibFrontier.Computability.WordRAM.Trace.CircuitDagAugmented
public import CslibFrontier.Computability.Circuit.Boolean.CircuitDagPrevSearch
public import CslibFrontier.Computability.Circuit.Boolean.Encoding
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Inductive
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryLog
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.CourseOfValues
public import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Init
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LinearSpaceArith
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Range
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryTestBit
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ListSum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength

/-!
# Polynomial-time encodings and `WireExpr` evaluators for `AugDag`

This module defines compact binary/unary encodings for `WireExpr`, `SubstExpr`, `AugFamily`,
`AugNode`, `AugDag`, `DagCache`, `ClockLeaves`, `PrevResult`, and `PredStep`, together with
polynomial-time helpers and `WireExpr` evaluators:

* binary arithmetic, list deduplication, binary indexing, `listSum_binary`, `locateBlock`,
  `maxOptList`, `listPrevIdx?`, `argWires`, `dagArity`, and `argSlots`;
* `WireExpr` constructors, `WireExpr.eval`, `WireExpr.rangeBound`, `WireExpr.inputImage`, and
  capped `wireCandsBounded` / `wirePreimagesBounded`.

Node indices and small circuit widths (`k`, `width`, `a`, `w`, `D.nodes.length`) are encoded in
unary (`encUnary`), while wire indices, gate indices, trace lengths, and family counts are encoded
in binary (`encNat`), so all evaluators run in time polynomial in `O(log t + |adviceSlice|)`.
-/

@[expose] public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.DagPolyTime

open Cslib.Algorithms.Lean
open Circuits.Circuit (argSlots)
open Circuits Circuits.Boolean Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open Cslib.WordRAM.RegisterTrace.Compiler
open Cslib.WordRAM.RegisterTrace.Compiler.PairSweep.DescriptorRelocation

/-- Project a polynomial-time computation of a product onto the named fields.
Tuples associate to the right. Use `_` to skip a field, or nest a pattern to open a subtuple. -/
scoped syntax (name := polyFields) "poly_fields " term:max " := " term : tactic

macro_rules
  | `(tactic| poly_fields ⟨$x, $y⟩ := $h) =>
    `(tactic| (have pair := $h
               poly_fields $x := fst' pair
               poly_fields $y := snd' pair))
  | `(tactic| poly_fields ⟨$x, $y, $xs,*⟩ := $h) =>
    `(tactic| poly_fields ⟨$x, ⟨$y, $xs,*⟩⟩ := $h)
  | `(tactic| poly_fields $x:ident := $h) => `(tactic| have $x := $h)
  | `(tactic| poly_fields _ := $_) => `(tactic| skip)

/-- Project the identity computation on the input encoding into its individual fields. -/
scoped macro (name := polyInputFields) "poly_fields " pat:term:max " from " enc:term : tactic =>
  `(tactic| poly_fields $pat := id' (encIn := $enc))

/-- Unfold generated `match` auxiliary definitions in the target into canonical `casesOn` terms so
`*_cases_polyTime` lemmas apply directly without `of_enc_eq` boilerplate. -/
public meta def unfoldMatchesTarget : Lean.Elab.Tactic.TacticM Unit :=
  Lean.Elab.Tactic.withMainContext do
    let env ← Lean.getEnv
    let target ← Lean.Elab.Tactic.getMainTarget
    let target' ← Lean.Meta.deltaExpand target (fun name => Lean.Meta.isMatcherCore env name)
    let target' ← Lean.Core.betaReduce target'
    Lean.Elab.Tactic.replaceMainGoal
      [← (← Lean.Elab.Tactic.getMainGoal).replaceTargetDefEq target']

/-- Tactic wrapper for `unfoldMatchesTarget`. -/
scoped elab "unfold_matches" : tactic => unfoldMatchesTarget

/-- Eliminate a `casesOn` goal using an `enc_inductive`-generated `*_elim_polyTime` theorem,
removing the need for per-inductive `*_cases_polyTime` wrapper lemmas. -/
public meta def polyCasesTarget (elimName : Lean.Name) : Lean.Elab.Tactic.TacticM Unit := do
  Lean.Elab.Tactic.withMainContext do
    let goal ← Lean.Elab.Tactic.getMainGoal
    let target ← Lean.instantiateMVars (← goal.getType)
    unless target.isAppOfArity ``ComputableInPolyTime 5 do
      throwError "poly_cases: expected ComputableInPolyTime goal"
    let tArgs := target.getAppArgs
    let (γ, β, prog, encIn, encOut) := (tArgs[0]!, tArgs[1]!, tArgs[2]!, tArgs[3]!, tArgs[4]!)
    let elimConst ← Lean.mkConstWithLevelParams elimName
    let (mvars, _, elimType) ← Lean.Meta.forallMetaTelescope (← Lean.Meta.inferType elimConst)
    let eArgs := elimType.getAppArgs
    let some indName := (eArgs[0]!).getAppArgs[1]!.constName?
      | throwError "poly_cases: bad eliminator {elimName}"
    let ctors := (← Lean.getConstInfoInduct indName).ctors
    let n := ctors.length
    unless (← Lean.Meta.isDefEq mvars[0]! γ) && (← Lean.Meta.isDefEq mvars[1]! β) &&
        (← Lean.Meta.isDefEq mvars[2]! encIn) && (← Lean.Meta.isDefEq mvars[3]! encOut) do
      throwError "poly_cases: encoding mismatch"
    let (scrutLam, branchLams) ← Lean.Meta.lambdaBoundedTelescope prog 1 fun xs body => do
      let casesName := indName ++ `casesOn
      unless xs.size == 1 && body.isAppOfArity casesName (n + 2) do
        throwError "poly_cases: expected `{casesName}`"
      let x := xs[0]!
      let bArgs := body.getAppArgs
      let scrutLam ← Lean.Meta.mkLambdaFVars #[x] bArgs[1]!
      let mut branches := #[]
      for i in [0:n] do
        let dom := (← Lean.instantiateMVars (← Lean.Meta.inferType mvars[4 + i]!)).bindingDomain!
        let numFields := (← Lean.getConstInfoCtor ctors[i]!).numFields
        let gVal ← Lean.Meta.withLocalDeclD `p dom fun p => do
          let p1 ← Lean.Meta.mkAppM ``Prod.fst #[p]
          let mut cur ← Lean.Meta.mkAppM ``Prod.snd #[p]
          let mut fArgs := #[]
          for k in [0:numFields] do
            if k + 1 == numFields then fArgs := fArgs.push cur
            else
              fArgs := fArgs.push (← Lean.Meta.mkAppM ``Prod.fst #[cur])
              cur ← Lean.Meta.mkAppM ``Prod.snd #[cur]
          Lean.Meta.mkLambdaFVars #[p]
            (← Lean.Core.betaReduce (Lean.mkAppN ((bArgs[2 + i]!).replaceFVar x p1) fArgs))
        branches := branches.push gVal
      return (scrutLam, branches)
    for i in [0:n] do
      unless ← Lean.Meta.isDefEq mvars[4 + i]! branchLams[i]! do
        throwError "poly_cases: branch {i} mismatch"
    let encInd := (eArgs[3]!).getAppArgs.back!
    let ht ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar
      (← Lean.Meta.mkAppM ``ComputableInPolyTime #[scrutLam, encIn, encInd])
    let elimApp := Lean.mkAppN elimConst mvars
    let elimFn := (← Lean.Meta.inferType elimApp).getAppArgs[2]!
    let idProd ← Lean.Meta.mkAppM ``ComputableInPolyTime.prod
      #[← Lean.Meta.mkAppOptM ``ComputableInPolyTime.id' #[γ, encIn], ht]
    let compApp ← Lean.Meta.mkAppM ``ComputableInPolyTime.comp #[elimApp, idProd]
    let compFn := (← Lean.Meta.inferType compApp).getAppArgs[2]!
    let eqTy ← Lean.Meta.withLocalDeclD `x γ fun x => do
      let eq ← Lean.Meta.mkEq
        (← Lean.Meta.mkAppM ``DFunLike.coe #[encOut, Lean.mkApp prog x])
        (← Lean.Meta.mkAppM ``DFunLike.coe #[encOut, Lean.mkApp compFn x])
      Lean.Meta.mkForallFVars #[x] eq
    let heq ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar eqTy
    let (xFVar, g1) ← heq.mvarId!.intro1P
    g1.withContext do
      let xExpr := Lean.mkFVar xFVar
      let scrutAt ← Lean.Core.betaReduce (Lean.mkApp scrutLam xExpr)
      let lhsRed ← Lean.Core.betaReduce (Lean.mkApp prog xExpr)
      let rhsRed ← Lean.Core.betaReduce
        (Lean.mkApp elimFn (← Lean.Meta.mkAppM ``Prod.mk #[xExpr, scrutAt]))
      let g1' ← g1.replaceTargetDefEq
        (← Lean.Meta.mkEq
          (← Lean.Meta.mkAppM ``DFunLike.coe #[encOut, lhsRed])
          (← Lean.Meta.mkAppM ``DFunLike.coe #[encOut, rhsRed]))
      let (fvars, g2) ← g1'.generalize #[{ expr := scrutAt }]
      g2.withContext do
        let subgoals ← g2.cases fvars[0]!
        for sg in subgoals do sg.mvarId.withContext do sg.mvarId.refl
    goal.assign (← Lean.Meta.mkAppM ``ComputableInPolyTime.of_enc_eq #[compApp, heq])
    let hGoals := (mvars.extract (4 + n) (4 + 2 * n)).toList.map (·.mvarId!)
    Lean.Elab.Tactic.replaceMainGoal (ht.mvarId! :: hGoals)

/-- Apply `polyCasesTarget` with an `enc_inductive`-generated `*_elim_polyTime` theorem. -/
scoped elab "poly_cases " elim:ident : tactic => do
  let name ← Lean.resolveGlobalConstNoOverload elim
  polyCasesTarget name

/-- `Nat.size` agrees with binary encoded length, letting `growth_poly` close bit-size bounds. -/
@[growth_poly]
theorem nat_size_eq_encNat_length (n : ℕ) : n.size = (encNat n).length :=
  (length_encNat_eq_size n).symm

/-! ### Section 1: Binary, list, and bisection PolyTime helpers -/

section Helpers

variable {γ α β : Type} {encIn : γ ↪ List Bool} {encA : α ↪ List Bool} {encB : β ↪ List Bool}

/-- Binary equality of computed binary naturals. -/
theorem binary_beq' {a b : γ → ℕ} (ha : ComputableInPolyTime a encIn encNat)
    (hb : ComputableInPolyTime b encIn encNat) :
    ComputableInPolyTime (fun x => a x == b x) encIn encBool :=
  ha.beq hb

/-- Exact `Nat.testBit` with both arguments in binary: returns `false` when `k ≥ n.size`. -/
theorem binary_testBit_binary {n k : γ → ℕ} (hn : ComputableInPolyTime n encIn encNat)
    (hk : ComputableInPolyTime k encIn encNat) :
    ComputableInPolyTime (fun x => (n x).testBit (k x)) encIn encBool :=
  ComputableInPolyTime.binary_testBit_binary hn hk

/-- Optional lookup `l[i]?` in a framed list at a binary index `i`. -/
theorem listGetElem?_binary {l : γ → List α} {i : γ → ℕ}
    (hl : ComputableInPolyTime l encIn (encList encA))
    (hi : ComputableInPolyTime i encIn encNat) :
    ComputableInPolyTime (fun x => (l x)[i x]?) encIn (encOption encA) :=
  listGetElem?_binary_with hl hi

/-- Deduplicate a list of binary naturals in polynomial time. -/
theorem listDedup_polyTime {l : γ → List ℕ}
    (hl : ComputableInPolyTime l encIn (encList encNat)) :
    ComputableInPolyTime (fun x => (l x).dedup) encIn (encList encNat) :=
  hl.dedup

/-- One step of `lowerBound` for segment lookup on the closed interval `[lo, hi]`. -/
private def dagSegStep (S : ℕ → ℕ) (x : ℕ) (lh : ℕ × ℕ) : ℕ × ℕ :=
  if lh.2 ≤ lh.1 then lh
  else if S ((lh.1 + lh.2) / 2 + 1) ≤ x then ((lh.1 + lh.2) / 2 + 1, lh.2)
  else (lh.1, (lh.1 + lh.2) / 2)

private theorem lowerBound_eq_iterate (S : ℕ → ℕ) (x : ℕ) :
    ∀ fuel lo hi, hi < lo + 2 ^ fuel →
      lowerBound (fun j => decide (S (j + 1) ≤ x)) lo hi =
        ((dagSegStep S x)^[fuel] (lo, hi)).1
  | 0, lo, hi, h => by
    rw [pow_zero] at h
    rw [lowerBound, dite_eq_right (by omega)]
    rfl
  | fuel + 1, lo, hi, h => by
    rw [pow_succ] at h
    rw [lowerBound]
    by_cases hle : hi ≤ lo
    · have fixed : dagSegStep S x (lo, hi) = (lo, hi) := ite_eq_left hle
      rw [dite_eq_right (not_lt.mpr hle), Function.iterate_fixed fixed]
    rw [dite_eq_left (lt_of_not_ge hle), Function.iterate_succ_apply,
      dagSegStep, ite_eq_right hle]
    simp only [decide_eq_true_eq]
    split <;> exact lowerBound_eq_iterate S x fuel _ _ (by omega)

/-- `locateBlock` in polynomial time for any binary polynomial-time prefix-sum function `S`. -/
theorem locateBlock_polyTime {π : Type} {encP : π ↪ List Bool}
    {par : γ → π} {k x : γ → ℕ} {S : π → ℕ → ℕ}
    (hpar : ComputableInPolyTime par encIn encP)
    (hk : ComputableInPolyTime k encIn encNat)
    (hx : ComputableInPolyTime x encIn encNat)
    (hS : ComputableInPolyTime (fun p : π × ℕ => S p.1 p.2) (encProd encP encNat) encNat) :
    ComputableInPolyTime (fun a => locateBlock (S (par a)) (k a) (x a)) encIn encNat := by
  have hstep : ComputableInPolyTime
      (fun q : (π × ℕ) × (ℕ × ℕ) => dagSegStep (S q.1.1) q.1.2 q.2)
      (encProd (encProd encP encNat) (encProd encNat encNat)) (encProd encNat encNat) := by
    poly_fields ⟨⟨hparP, hxP⟩, hlo, hhi⟩ from encProd (encProd encP encNat) (encProd encNat encNat)
    have hmid := binary_div' (binary_add' hlo hhi) (const 2)
    have hnext := binary_add' hmid (const 1)
    have hprobe := hS.comp (hparP.prod hnext)
    exact ite_decide (binary_le' hhi hlo) (hlo.prod hhi)
      (ite_decide (binary_le' hprobe hxP) (hnext.prod hhi) (hlo.prod hmid))
  have hfuel : ComputableInPolyTime (fun a => Nat.log 2 (k a) + 1) encIn encUnary :=
    unary_add' (binary_log_two.comp hk) (const 1)
  have hinit : ComputableInPolyTime (fun a => (0, k a - 1)) encIn (encProd encNat encNat) :=
    (const (encOut := encNat) 0).prod (binary_sub' hk (const 1))
  have hiter := (iterateWith_spec (par := fun a => (par a, x a))
    (step := fun p lh => dagSegStep (S p.1) p.2 lh)
    (hpar.prod hx) hfuel hinit hstep
    (fun a _ st => st.1 ≤ k a ∧ st.2 ≤ k a)
    (fun _ => ⟨Nat.zero_le _, Nat.sub_le _ _⟩)
    (fun a _ st _ ⟨h1, h2⟩ => by
      dsimp only [dagSegStep]
      split_ifs <;> exact ⟨by omega, by omega⟩)
    (size := fun a => 3 * (encNat (k a)).length + 1)
    (by have := hk.polyBounded_length; growth_poly)
    (fun a _ st _ ⟨h1, h2⟩ => by
      simp only [length_encProd, length_encNat_eq_size]
      have := Nat.size_le_size h1; have := Nat.size_le_size h2; omega)).1
  refine ((fst encNat encNat).comp hiter).of_enc_eq fun a => ?_
  congr 1
  simpa only [locateBlock, Function.comp_apply] using
    lowerBound_eq_iterate (S (par a)) (x a) (Nat.log 2 (k a) + 1) 0 (k a - 1) (by
      have := Nat.lt_pow_succ_log_self Nat.one_lt_two (k a); omega)

/-- `maxOpt` on `encOption encNat`. -/
theorem maxOpt_polyTime {a b : γ → Option ℕ}
    (ha : ComputableInPolyTime a encIn (encOption encNat))
    (hb : ComputableInPolyTime b encIn (encOption encNat)) :
    ComputableInPolyTime (fun x => maxOpt (a x) (b x)) encIn (encOption encNat) := by
  have h : ComputableInPolyTime
      (fun x => (a x).elim (b x) fun va => (b x).elim (some va) fun vb => some (max va vb))
      encIn (encOption encNat) := by
    refine ha.optionElimWithInput hb ?_
    have hb' := hb.comp (fst encIn encNat)
    refine hb'.optionElimWithInput ((optionSome encNat).comp (snd encIn encNat)) ?_
    exact (optionSome encNat).comp
      (binary_max' ((snd encIn encNat).comp (fst (encProd encIn encNat) encNat)) (snd _ _))
  refine h.of_enc_eq fun x => ?_
  cases a x <;> cases b x <;> rfl

/-- A fold that selects one of its arguments only stores the initial value
or a member of the input list. This covers both ordinary and optional maxima. -/
theorem foldlChoice_polyTime {l : γ → List α} {init : γ → α} {step : α → α → α}
    (hl : ComputableInPolyTime l encIn (encList encA))
    (hinit : ComputableInPolyTime init encIn encA)
    (hstep : ComputableInPolyTime (fun p : α × α => step p.1 p.2) (encProd encA encA) encA)
    (hchoice : ∀ a b, step a b = a ∨ step a b = b) :
    ComputableInPolyTime (fun x => (l x).foldl step (init x)) encIn encA :=
  (foldl_spec hl hinit hstep (fun x _ acc => acc = init x ∨ acc ∈ l x)
    (fun _ => Or.inl rfl)
    (fun _ _ acc v hpre hacc => by
      rcases hchoice acc v with h | h
      · exact h.symm ▸ hacc
      · exact Or.inr (h.symm ▸ hpre.subset (by simp)))
    (hinit.polyBounded_length.add hl.polyBounded_length)
    (fun _ _ acc _ h => by
      rcases h with rfl | hmem
      · exact Nat.le_add_right _ _
      · exact (length_le_encList_of_mem encA hmem).trans (Nat.le_add_left _ _))).1

/-- The optional maximum always selects one of its two inputs. -/
theorem maxOpt_choice (a b : Option ℕ) : maxOpt a b = a ∨ maxOpt a b = b := by
  cases a <;> cases b <;> simp [maxOpt, le_total]

/-- `maxOptList` on `encList (encOption encNat)`. -/
theorem maxOptList_polyTime {l : γ → List (Option ℕ)}
    (hl : ComputableInPolyTime l encIn (encList (encOption encNat))) :
    ComputableInPolyTime (fun x => maxOptList (l x)) encIn (encOption encNat) := by
  have hfold := foldlChoice_polyTime (step := fun acc v => maxOpt v acc)
    (listReverseWithInput hl) (const none) (maxOpt_polyTime (snd _ _) (fst _ _))
    (fun acc v => (maxOpt_choice v acc).symm)
  refine hfold.of_enc_eq fun x => ?_
  rw [List.foldl_reverse]
  congr 1
  induction l x with
  | nil => rfl
  | cons v vs ih => rw [List.foldr_cons, maxOptList, ih]

-- The circuit machine computes the last match by filtering a bounded list of indices.
private theorem prev_eq_last (l : List ℕ) (P : ℕ → Bool) (k : ℕ) :
    listPrevIdx? l P k =
      ((List.range (min k l.length)).filter fun j => (l[j]?).any P).getLast? := by
  apply eq_of_exists_mem_ge_iff
  intro a
  rw [exists_mem_listPrevIdx?_iff]
  let xs := (List.range (min k l.length)).filter fun m => (l[m]?).any P
  have mem (j : ℕ) : j ∈ xs ↔ j < min k l.length ∧ ∃ w, l[j]? = some w ∧ P w = true := by
    simp [xs, Option.any_eq_true]
  constructor
  · rintro ⟨j, haj, hj, w, hw, hP⟩
    have hlt := (List.getElem?_eq_some_iff.mp hw).1
    have hm := (mem j).mpr ⟨lt_min hj hlt, w, hw, hP⟩
    have hs : xs.Pairwise (· ≤ ·) := (List.pairwise_lt_range.filter _).imp Nat.le_of_lt
    exact ⟨_, List.getLast?_eq_some_getLast (List.ne_nil_of_mem hm),
      haj.trans (hs.rel_getLast hm)⟩
  · rintro ⟨i, hi, hai⟩
    obtain ⟨hlt, hit⟩ := (mem i).mp (List.mem_of_getLast? hi)
    exact ⟨i, hai, (lt_min_iff.mp hlt).1, hit⟩

/-- `listPrevIdx? l (P x) k` in polynomial time for any polytime list `l`, predicate `P`, and
binary bound `k`. -/
theorem listPrevIdx_polyTime {l : γ → List ℕ} {P : γ → ℕ → Bool} {k : γ → ℕ}
    (hl : ComputableInPolyTime l encIn (encList encNat))
    (hP : ComputableInPolyTime (fun p : γ × ℕ => P p.1 p.2) (encProd encIn encNat) encBool)
    (hk : ComputableInPolyTime k encIn encNat) :
    ComputableInPolyTime (fun x => listPrevIdx? (l x) (P x) (k x)) encIn (encOption encNat) := by
  have hrange := range_binary' (binary_min_unary' (length_list' hl) hk)
  have hfilt := filterWithInput (test := fun x j => ((l x)[j]?).any (P x)) hrange (by
    poly_fields ⟨hx, hj⟩ from encProd encIn encNat
    have hget := listGetElem?_binary_with (hl.comp hx) hj
    have hany := hget.optionElimWithInput (body := fun (q : γ × ℕ) v => P q.1 v)
      (const (encOut := encBool) false) (hP.comp ((hx.comp (fst _ _)).prod (snd _ _)))
    refine hany.of_enc_eq fun p => ?_
    dsimp only [Function.comp_apply]
    cases (l p.1)[p.2]? <;> rfl)
  have hlast := (ComputableInPolyTime.head? encNat).comp (listReverseWithInput hfilt)
  refine hlast.of_enc_eq fun x => ?_
  simp only [prev_eq_last, Function.comp_apply, List.head?_reverse, Nat.min_comm (k x)]

/-- `argWires` of a raw circuit code in polynomial time. -/
theorem argWires_polyTime {c : γ → RawCode}
    (hc : ComputableInPolyTime c encIn encCode) :
    ComputableInPolyTime (fun x => argWires (c x)) encIn (encList encNat) := by
  unfold argWires
  have hgates : ComputableInPolyTime (fun x => (c x).1) encIn (encList encGate) :=
    (fst _ _).comp hc
  exact flatMapWithInput hgates ((snd encOp (encList encNat)).comp (snd encIn encGate))

/-- `dagArity` of a gate list in polynomial time (unary output, bounded by total code size). -/
theorem dagArity_unary_polyTime {l : γ → List (Circuits.Boolean.Op × List ℕ)}
    (hl : ComputableInPolyTime l encIn (encList encGate)) :
    ComputableInPolyTime (fun x => dagArity (l x)) encIn encUnary :=
  unary_sum.comp ((map (length_list' (snd encOp (encList encNat)))).comp hl)

/-- `argSlots` of a gate list in polynomial time (binary pairs `(g, a)`). -/
theorem argSlots_polyTime {l : γ → List (Circuits.Boolean.Op × List ℕ)}
    (hl : ComputableInPolyTime l encIn (encList encGate)) :
    ComputableInPolyTime (fun x => argSlots (l x)) encIn (encList (encProd encNat encNat)) := by
  have hzip : ComputableInPolyTime (fun x => (l x).zipIdx)
      encIn (encList (encProd encGate encUnary)) := (zipIdx encGate).comp hl
  have hflat : ComputableInPolyTime
      (fun x => (l x).zipIdx.flatMap fun p =>
        (List.range p.1.2.length).map fun a => (p.2, a))
      encIn (encList (encProd encNat encNat)) := by
    refine flatMapWithInput hzip ?_
    poly_fields ⟨_, ⟨_, hwires⟩, hg⟩ from encProd encIn (encProd encGate encUnary)
    refine mapWithInput (range_binary' (length_list' hwires)) ?_
    exact ((unary_to_binary.comp hg).comp (fst _ _)).prod (snd _ _)
  have heq : ∀ (xs : List (Circuits.Boolean.Op × List ℕ)) (off : ℕ),
      (xs.zipIdx off).flatMap (fun p => (List.range p.1.2.length).map fun a => (p.2, a)) =
        (argSlots xs).map (dagSlotShift off) := by
    intro xs
    induction xs with
    | nil => intro off; simp [argSlots]
    | cons x xs ih =>
      intro off
      simp only [List.zipIdx_cons, List.flatMap_cons, argSlots, List.map_append,
        List.map_map, ih (off + 1)]
      congr 1
      · refine List.map_congr_left fun a _ => ?_; simp [dagSlotShift]
      · refine List.map_congr_left fun ⟨i, j⟩ _ => ?_
        change (i + (off + 1), j) = (i + 1 + off, j)
        exact Prod.ext (by dsimp; omega) rfl
  refine hflat.of_enc_eq fun x => ?_
  congr 1
  have h := heq (l x) 0
  have hmap : (argSlots (l x)).map (dagSlotShift 0) = argSlots (l x) := by
    rw [show dagSlotShift 0 = _root_.id from rfl, List.map_id]
  rw [hmap] at h
  exact h.symm

/-- Pair-uncurried `optionElimWithInput` avoiding higher-order unification issues. -/
theorem optionElimPair {opt : γ → Option α} {noneCase : γ → β} {someCase : γ × α → β}
    (ho : ComputableInPolyTime opt encIn (encOption encA))
    (hn : ComputableInPolyTime noneCase encIn encB)
    (hs : ComputableInPolyTime someCase (encProd encIn encA) encB) :
    ComputableInPolyTime (fun x => (opt x).elim (noneCase x) fun a => someCase (x, a))
      encIn encB :=
  ho.optionElimWithInput hn hs

/-- Dispatch polynomial-time computation over `Option` without manual `of_enc_eq` proofs. -/
theorem option_cases_polyTime {o : γ → Option α} {fNone : γ → β} {fSome : γ → α → β}
    (ho : ComputableInPolyTime o encIn (encOption encA))
    (hNone : ComputableInPolyTime fNone encIn encB)
    (hSome : ComputableInPolyTime (fun p : γ × α => fSome p.1 p.2) (encProd encIn encA) encB) :
    ComputableInPolyTime (fun x => Option.casesOn (o x) (fNone x) (fSome x))
      encIn encB :=
  (optionElimPair ho hNone hSome).of_enc_eq fun x => by cases o x <;> rfl

/-- Dispatch polynomial-time computation over `List` without manual `of_enc_eq` proofs. -/
theorem list_cases_polyTime {l : γ → List α} {fNil : γ → β} {fCons : γ → α → List α → β}
    (hl : ComputableInPolyTime l encIn (encList encA))
    (hNil : ComputableInPolyTime fNil encIn encB)
    (hCons : ComputableInPolyTime (fun p : (γ × α) × List α => fCons p.1.1 p.1.2 p.2)
      (encProd (encProd encIn encA) (encList encA)) encB) :
    ComputableInPolyTime (fun x => List.casesOn (l x) (fNil x) (fCons x))
      encIn encB := by
  have h := optionElimPair ((head? encA).comp hl) hNil
    (hCons.comp ((id' (encIn := encProd encIn encA)).prod
      (((listTail encA).comp hl).comp (fst encIn encA))))
  exact h.of_enc_eq fun x => by dsimp only [Function.comp_apply]; cases l x <;> rfl

/-- Dispatch polynomial-time computation over `Sum` without manual `of_enc_eq` proofs. -/
theorem sum_cases_polyTime {δ : Type} {encD : δ ↪ List Bool}
    {s : γ → α ⊕ β} {fInl : γ → α → δ} {fInr : γ → β → δ}
    (hs : ComputableInPolyTime s encIn (encSum encA encB))
    (hInl : ComputableInPolyTime (fun p : γ × α => fInl p.1 p.2) (encProd encIn encA) encD)
    (hInr : ComputableInPolyTime (fun p : γ × β => fInr p.1 p.2) (encProd encIn encB) encD) :
    ComputableInPolyTime (fun x => Sum.casesOn (s x) (fInl x) (fInr x))
      encIn encD :=
  (sumElimWithInput (left := fInl) (right := fInr) hs hInl hInr).of_enc_eq fun x => by
    cases s x <;> rfl

/-- Dispatch polynomial-time computation over unary `Nat` (`0` vs `n + 1`). -/
theorem nat_cases_unary_polyTime {n : γ → ℕ} {fZero : γ → β} {fSucc : γ → ℕ → β}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hZero : ComputableInPolyTime fZero encIn encB)
    (hSucc : ComputableInPolyTime (fun p : γ × ℕ => fSucc p.1 p.2) (encProd encIn encUnary) encB) :
    ComputableInPolyTime (fun x => Nat.casesOn (n x) (fZero x) (fSucc x)) encIn encB := by
  have h := ite_decide (decide_eq' hn (const 0)) hZero
    (hSucc.comp (id'.prod (unary_sub' hn (const 1))))
  exact h.of_enc_eq fun x => by dsimp only [Function.comp_apply]; cases n x <;> simp

/-- Decidable conjunction of two polynomial-time decidable propositions. -/
theorem decide_and_polyTime {P Q : γ → Prop} [∀ x, Decidable (P x)] [∀ x, Decidable (Q x)]
    (hP : ComputableInPolyTime (fun x => decide (P x)) encIn encBool)
    (hQ : ComputableInPolyTime (fun x => decide (Q x)) encIn encBool) :
    ComputableInPolyTime (fun x => decide (P x ∧ Q x)) encIn encBool :=
  (bool_and' hP hQ).of_enc_eq fun x => by simp

/-- Decidable disjunction of two polynomial-time decidable propositions. -/
theorem decide_or_polyTime {P Q : γ → Prop} [∀ x, Decidable (P x)] [∀ x, Decidable (Q x)]
    (hP : ComputableInPolyTime (fun x => decide (P x)) encIn encBool)
    (hQ : ComputableInPolyTime (fun x => decide (Q x)) encIn encBool) :
    ComputableInPolyTime (fun x => decide (P x ∨ Q x)) encIn encBool :=
  (bool_or' hP hQ).of_enc_eq fun x => by simp

/-- Decidable equality of two binary naturals. -/
theorem decide_eq_binary_polyTime {a b : γ → ℕ}
    (ha : ComputableInPolyTime a encIn encNat) (hb : ComputableInPolyTime b encIn encNat) :
    ComputableInPolyTime (fun x => decide (a x = b x)) encIn encBool :=
  (ha.beq hb).of_enc_eq fun x => by congr 1

/-- Pair-uncurried `mapWithInput`. -/
theorem mapPair {xs : γ → List α} {f : γ × α → β}
    (hxs : ComputableInPolyTime xs encIn (encList encA))
    (hf : ComputableInPolyTime f (encProd encIn encA) encB) :
    ComputableInPolyTime (fun x => (xs x).map fun a => f (x, a)) encIn (encList encB) :=
  mapWithInput hxs hf

/-- Pair-uncurried `flatMapWithInput`. -/
theorem flatMapPair {xs : γ → List α} {f : γ × α → List β}
    (hxs : ComputableInPolyTime xs encIn (encList encA))
    (hf : ComputableInPolyTime f (encProd encIn encA) (encList encB)) :
    ComputableInPolyTime (fun x => (xs x).flatMap fun a => f (x, a)) encIn (encList encB) :=
  flatMapWithInput hxs hf

/-- Pair-uncurried `filterWithInput`. -/
theorem filterPair {xs : γ → List α} {p : γ × α → Bool}
    (hxs : ComputableInPolyTime xs encIn (encList encA))
    (hp : ComputableInPolyTime p (encProd encIn encA) encBool) :
    ComputableInPolyTime (fun x => (xs x).filter fun a => p (x, a)) encIn (encList encA) :=
  filterWithInput hxs hp

/-- Concatenate two computed framed lists in polynomial time. -/
theorem append' {a b : γ → List α}
    (ha : ComputableInPolyTime a encIn (encList encA))
    (hb : ComputableInPolyTime b encIn (encList encA)) :
    ComputableInPolyTime (fun x => a x ++ b x) encIn (encList encA) :=
  ha.listAppend' hb

/-- Binary sum of a list of binary naturals in polynomial time. -/
theorem listSum_binary {l : γ → List ℕ}
    (hl : ComputableInPolyTime l encIn (encList encNat)) :
    ComputableInPolyTime (fun x => (l x).sum) encIn encNat :=
  binary_sum.comp hl

/-- `intervalUnion` on binary pairs in polynomial time. -/
theorem intervalUnion_polyTime {a b : γ → ℕ × ℕ}
    (ha : ComputableInPolyTime a encIn (encProd encNat encNat))
    (hb : ComputableInPolyTime b encIn (encProd encNat encNat)) :
    ComputableInPolyTime (fun x => intervalUnion (a x) (b x)) encIn (encProd encNat encNat) := by
  unfold intervalUnion
  exact ite_decide (binary_le' ha.snd' ha.fst') hb
    (ite_decide (binary_le' hb.snd' hb.fst') ha
      ((binary_min' ha.fst' hb.fst').prod (binary_max' ha.snd' hb.snd')))

/-- `shiftInterval` on binary pairs in polynomial time. -/
theorem shiftInterval_polyTime {c : γ → ℕ} {r : γ → ℕ × ℕ}
    (hc : ComputableInPolyTime c encIn encNat)
    (hr : ComputableInPolyTime r encIn (encProd encNat encNat)) :
    ComputableInPolyTime (fun x => shiftInterval (c x) (r x)) encIn (encProd encNat encNat) := by
  unfold shiftInterval
  exact ite_decide (binary_le' hr.snd' hr.fst') (const (0, 0))
    ((binary_add' hc hr.fst').prod (binary_add' hc hr.snd'))

end Helpers

/-! ### Section 2: Compact binary/unary encodings for `AugDag` and expressions -/

/-- Flat preorder token for `WireExpr` carrying its left subtree token count. -/
inductive WireTok where
  | affine (a b : ℕ)
  | digits (R hiSize : ℕ)
  | cond (R c loSize : ℕ)
  | comp (fSize : ℕ)
  | table (l : List ℕ)
  deriving DecidableEq, Inhabited

/-- Encoding of `WireTok`: arithmetic parameters in binary, subtree sizes in unary. -/
enc_inductive eWireTok : WireTok where
  | affine : encNat, encNat
  | digits : encNat, encUnary
  | cond : encNat, encNat, encUnary
  | comp : encUnary
  | table : (encList encNat)

attribute [nolint defsWithUnderscore] eWireTok_toSum eWireTok_elim

/-- Flatten a `WireExpr` to a preorder `List WireTok`. -/
def wireToFlat : WireExpr → List WireTok
  | .affine a b => [.affine a b]
  | .digits R hi lo => .digits R (wireToFlat hi).length :: (wireToFlat hi ++ wireToFlat lo)
  | .cond R c lo hi => .cond R c (wireToFlat lo).length :: (wireToFlat lo ++ wireToFlat hi)
  | .comp f g => .comp (wireToFlat f).length :: (wireToFlat f ++ wireToFlat g)
  | .table l => [.table l]

theorem wireToFlat_injective : Function.Injective wireToFlat := by
  intro f
  induction f with
  | affine _ _ | table _ => intro g hg; cases g <;> simp_all [wireToFlat]
  | digits _ _ _ ih1 ih2 | cond _ _ _ _ ih1 ih2 | comp _ _ ih1 ih2 =>
    intro g hg
    cases g <;> simp only [wireToFlat, List.cons.injEq, reduceCtorEq, false_and] at hg
    first
    | (simp only [WireTok.cond.injEq] at hg
       obtain ⟨⟨rfl, rfl, hlen⟩, happ⟩ := hg
       obtain ⟨h1, h2⟩ := List.append_inj happ hlen; rw [ih1 h1, ih2 h2])
    | (simp only [WireTok.digits.injEq] at hg
       obtain ⟨⟨rfl, hlen⟩, happ⟩ := hg
       obtain ⟨h1, h2⟩ := List.append_inj happ hlen; rw [ih1 h1, ih2 h2])
    | (simp only [WireTok.comp.injEq] at hg
       obtain ⟨hlen, happ⟩ := hg
       obtain ⟨h1, h2⟩ := List.append_inj happ hlen; rw [ih1 h1, ih2 h2])

/-- Compact encoding of `WireExpr` via its flat preorder token list. -/
def eWireExpr : WireExpr ↪ List Bool :=
  ⟨fun f => encList eWireTok (wireToFlat f),
    (encList eWireTok).injective.comp wireToFlat_injective⟩

/-- Flat preorder token for `SubstExpr` carrying its left subtree token count. -/
inductive SubstTok where
  | inp (f : WireExpr)
  | const (b : Bool)
  | bit (f : WireExpr) (c : ℕ) (g : WireExpr)
  | adv (base : ℕ) (slice : List ℕ) (f : WireExpr) (c : ℕ) (g : WireExpr)
  | bitLsb (f g : WireExpr)
  | advLsb (base : ℕ) (slice : List ℕ) (f g : WireExpr)
  | cond (R c loSize : ℕ)
  | bind (sSize : ℕ)
  deriving DecidableEq, Inhabited

/-- Encoding of `SubstTok`: numbers/slices in binary, subtree sizes in unary. -/
enc_inductive eSubstTok : SubstTok where
  | inp : eWireExpr
  | const : encBool
  | bit : eWireExpr, encNat, eWireExpr
  | adv : encNat, (encList encNat), eWireExpr, encNat, eWireExpr
  | bitLsb : eWireExpr, eWireExpr
  | advLsb : encNat, (encList encNat), eWireExpr, eWireExpr
  | cond : encNat, encNat, encUnary
  | bind : encUnary

attribute [nolint defsWithUnderscore] eSubstTok_toSum eSubstTok_elim

/-- Dispatch polynomial-time computation over `SubstTok`. -/
theorem substTok_cases_polyTime {γ β : Type} {encIn : γ ↪ List Bool} {encOut : β ↪ List Bool}
    {t : γ → SubstTok}
    {fInp : γ → WireExpr → β} {fConst : γ → Bool → β}
    {fBit : γ → WireExpr → ℕ → WireExpr → β}
    {fAdv : γ → ℕ → List ℕ → WireExpr → ℕ → WireExpr → β}
    {fBitLsb : γ → WireExpr → WireExpr → β}
    {fAdvLsb : γ → ℕ → List ℕ → WireExpr → WireExpr → β}
    {fCond : γ → ℕ → ℕ → ℕ → β} {fBind : γ → ℕ → β}
    (ht : ComputableInPolyTime t encIn eSubstTok)
    (hInp : ComputableInPolyTime (fun p : γ × WireExpr => fInp p.1 p.2)
      (encProd encIn eWireExpr) encOut)
    (hConst : ComputableInPolyTime (fun p : γ × Bool => fConst p.1 p.2)
      (encProd encIn encBool) encOut)
    (hBit : ComputableInPolyTime (fun p : γ × WireExpr × ℕ × WireExpr =>
      fBit p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encProd encIn (encProd eWireExpr (encProd encNat eWireExpr))) encOut)
    (hAdv : ComputableInPolyTime (fun p : γ × ℕ × List ℕ × WireExpr × ℕ × WireExpr =>
      fAdv p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2)
      (encProd encIn (encProd encNat (encProd (encList encNat)
        (encProd eWireExpr (encProd encNat eWireExpr))))) encOut)
    (hBitLsb : ComputableInPolyTime (fun p : γ × WireExpr × WireExpr => fBitLsb p.1 p.2.1 p.2.2)
      (encProd encIn (encProd eWireExpr eWireExpr)) encOut)
    (hAdvLsb : ComputableInPolyTime (fun p : γ × ℕ × List ℕ × WireExpr × WireExpr =>
      fAdvLsb p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
      (encProd encIn (encProd encNat (encProd (encList encNat)
        (encProd eWireExpr eWireExpr)))) encOut)
    (hCond : ComputableInPolyTime (fun p : γ × ℕ × ℕ × ℕ => fCond p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encProd encIn (encProd encNat (encProd encNat encUnary))) encOut)
    (hBind : ComputableInPolyTime (fun p : γ × ℕ => fBind p.1 p.2)
      (encProd encIn encUnary) encOut) :
    ComputableInPolyTime (fun x => SubstTok.casesOn (t x)
      (fInp x) (fConst x) (fBit x) (fAdv x) (fBitLsb x) (fAdvLsb x) (fCond x) (fBind x))
      encIn encOut :=
  ((eSubstTok_elim_polyTime hInp hConst hBit hAdv hBitLsb hAdvLsb hCond hBind).comp
    (id'.prod ht)).of_enc_eq fun x => by dsimp only [Function.comp_apply]; cases t x <;> rfl

/-- Flatten a `SubstExpr` to a preorder `List SubstTok`. -/
def substToFlat : SubstExpr → List SubstTok
  | .inp f => [.inp f]
  | .const b => [.const b]
  | .bit f c g => [.bit f c g]
  | .adv base sl f c g => [.adv base sl f c g]
  | .bitLsb f g => [.bitLsb f g]
  | .advLsb base sl f g => [.advLsb base sl f g]
  | .cond R c lo hi => .cond R c (substToFlat lo).length :: (substToFlat lo ++ substToFlat hi)
  | .bind s t => .bind (substToFlat s).length :: (substToFlat s ++ substToFlat t)

theorem substToFlat_injective : Function.Injective substToFlat := by
  intro s
  induction s with
  | inp _ | const _ | bit _ _ _ | adv _ _ _ _ _ | bitLsb _ _ | advLsb _ _ _ _ =>
    intro t ht; cases t <;> simp_all [substToFlat]
  | cond _ _ _ _ ih1 ih2 | bind _ _ ih1 ih2 =>
    intro t ht
    cases t <;> simp only [substToFlat, List.cons.injEq, reduceCtorEq, false_and] at ht
    first
    | (simp only [SubstTok.cond.injEq] at ht
       obtain ⟨⟨rfl, rfl, hlen⟩, happ⟩ := ht
       obtain ⟨h1, h2⟩ := List.append_inj happ hlen; rw [ih1 h1, ih2 h2])
    | (simp only [SubstTok.bind.injEq] at ht
       obtain ⟨hlen, happ⟩ := ht
       obtain ⟨h1, h2⟩ := List.append_inj happ hlen; rw [ih1 h1, ih2 h2])

/-- Compact encoding of `SubstExpr` via its flat preorder token list. -/
def eSubstExpr : SubstExpr ↪ List Bool :=
  ⟨fun s => encList eSubstTok (substToFlat s),
    (encList eSubstTok).injective.comp substToFlat_injective⟩

/-- Encoding of `AugFamily`: member counts (`count`, `n`) in binary; small widths (`k`, `width`,
`a`, `w`) in unary. -/
enc_inductive eAugFamily : AugFamily where
  | broadcastSources : encNat, encUnary, encUnary
  | broadcastLinks : encNat, encUnary, encUnary
  | adjacentRow : encNat, encUnary, encUnary

attribute [nolint defsWithUnderscore] eAugFamily_toSum eAugFamily_elim

/-- Monomorphic mirror of `AugNode` so `enc_inductive` applies without type parameters. -/
inductive AugNodeData where
  | leaf (n : ℕ) (code : RawCode)
  | gen (n : ℕ) (fam : AugFamily) (t : ℕ)
  | comp (n d c : ℕ)
  | append (n c d : ℕ)
  | replicate (n k c : ℕ)
  | parallel (n p a b : ℕ)
  | wire (n m : ℕ) (f : WireExpr)
  | subst (n m : ℕ) (ρ : SubstExpr)
  | pi (n k : ℕ) (fam : AugFamily)
  | balanced (n op unit k : ℕ) (fam : AugFamily)
  | propagate (count : ℕ)

/-- Convert `AugNode` to `AugNodeData`. -/
def augNodeToData : AugNode → AugNodeData
  | .leaf n cd => .leaf n cd
  | .gen n fam t => .gen n fam t
  | .comp n d c => .comp n d c
  | .append n c d => .append n c d
  | .replicate n k c => .replicate n k c
  | .parallel n p a b => .parallel n p a b
  | .wire n m f => .wire n m f
  | .subst n m ρ => .subst n m ρ
  | .pi n k fam => .pi n k fam
  | .balanced n op unit k fam => .balanced n op unit k fam
  | .propagate count => .propagate count

/-- Convert `AugNodeData` back to `AugNode`. -/
def augNodeOfData : AugNodeData → AugNode
  | .leaf n cd => .leaf n cd
  | .gen n fam t => .gen n fam t
  | .comp n d c => .comp n d c
  | .append n c d => .append n c d
  | .replicate n k c => .replicate n k c
  | .parallel n p a b => .parallel n p a b
  | .wire n m f => .wire n m f
  | .subst n m ρ => .subst n m ρ
  | .pi n k fam => .pi n k fam
  | .balanced n op unit k fam => .balanced n op unit k fam
  | .propagate count => .propagate count

theorem augNodeToData_injective : Function.Injective augNodeToData := by
  intro x y h; cases x <;> cases y <;> simp_all [augNodeToData]

/-- Encoding of `AugNodeData`: node indices in unary, counts/wires in binary. -/
enc_inductive eAugNodeData : AugNodeData where
  | leaf : encNat, encCode
  | gen : encNat, eAugFamily, encNat
  | comp : encNat, encUnary, encUnary
  | append : encNat, encUnary, encUnary
  | replicate : encNat, encNat, encUnary
  | parallel : encNat, encNat, encUnary, encUnary
  | wire : encNat, encNat, eWireExpr
  | subst : encNat, encNat, eSubstExpr
  | pi : encNat, encNat, eAugFamily
  | balanced : encNat, encUnary, encUnary, encNat, eAugFamily
  | propagate : encNat

attribute [nolint defsWithUnderscore] eAugNodeData_toSum eAugNodeData_elim

/-- Compact encoding of `AugNode`. -/
def eAugNode : AugNode ↪ List Bool :=
  ⟨fun x => eAugNodeData (augNodeToData x), eAugNodeData.injective.comp augNodeToData_injective⟩

/-- Compact encoding of `AugDag`: node list plus unary root index. -/
def eAugDag : AugDag ↪ List Bool :=
  ⟨fun D => encProd (encList eAugNode) encUnary (D.nodes, D.root), by
    rintro ⟨n1, r1⟩ ⟨n2, r2⟩ h
    have hp := (encProd (encList eAugNode) encUnary).injective h
    simp only [Prod.mk.injEq] at hp
    rw [hp.1, hp.2]⟩

/-- Compact encoding of `DagCache`: three lists of binary counts. -/
enc_structure eDagCache : DagCache where
  sizes : (encList encNat), outputs : (encList encNat), arities : (encList encNat)

/-- Compact encoding of `ClockLeaves`. -/
enc_structure eClockLeaves : ClockLeaves where
  addrCode : encCode, familyCode : encCode, aluCode : encCode, allInputsCode : encCode,
  selCode : encCode, cmpCode : encCode, emitCode : encCode, progLen : encUnary,
  opcodes : (encList encNat), argsA : (encList encNat), argsB : (encList encNat),
  argsC : (encList encNat)

/-- Compact encoding of `PrevResult`. -/
enc_inductive ePrevResult : PrevResult where
  | hit : encNat
  | miss
  | unknown

attribute [nolint defsWithUnderscore] ePrevResult_toSum ePrevResult_elim

/-- Compact encoding of `PredStep`: shift offset in binary, node index in unary, optional limit in
binary. -/
enc_inductive ePredStep : PredStep where
  | shift : encNat
  | out : encUnary, (encOption encNat)

attribute [nolint defsWithUnderscore] ePredStep_toSum ePredStep_elim

section Transport

variable {γ : Type} {encIn : γ ↪ List Bool}

theorem wireToFlat_polyTime {f : γ → WireExpr}
    (hf : ComputableInPolyTime f encIn eWireExpr) :
    ComputableInPolyTime (fun x => wireToFlat (f x)) encIn (encList eWireTok) :=
  hf.of_enc_eq fun _ => rfl

theorem of_wireToFlat_polyTime {f : γ → WireExpr}
    (hf : ComputableInPolyTime (fun x => wireToFlat (f x)) encIn (encList eWireTok)) :
    ComputableInPolyTime f encIn eWireExpr :=
  hf.of_enc_eq fun _ => rfl

theorem substToFlat_polyTime {s : γ → SubstExpr}
    (hs : ComputableInPolyTime s encIn eSubstExpr) :
    ComputableInPolyTime (fun x => substToFlat (s x)) encIn (encList eSubstTok) :=
  hs.of_enc_eq fun _ => rfl

theorem of_substToFlat_polyTime {s : γ → SubstExpr}
    (hs : ComputableInPolyTime (fun x => substToFlat (s x)) encIn (encList eSubstTok)) :
    ComputableInPolyTime s encIn eSubstExpr :=
  hs.of_enc_eq fun _ => rfl

theorem augNodeToData_polyTime {n : γ → AugNode}
    (hn : ComputableInPolyTime n encIn eAugNode) :
    ComputableInPolyTime (fun x => augNodeToData (n x)) encIn eAugNodeData :=
  hn.of_enc_eq fun _ => rfl

theorem of_augNodeToData_polyTime {n : γ → AugNode}
    (hn : ComputableInPolyTime (fun x => augNodeToData (n x)) encIn eAugNodeData) :
    ComputableInPolyTime n encIn eAugNode :=
  hn.of_enc_eq fun _ => rfl

theorem augDag_nodes_polyTime {D : γ → AugDag}
    (hD : ComputableInPolyTime D encIn eAugDag) :
    ComputableInPolyTime (fun x => (D x).nodes) encIn (encList eAugNode) :=
  (fst (encList eAugNode) encUnary).comp (hD.of_enc_eq fun _ => rfl)

theorem augDag_root_polyTime {D : γ → AugDag}
    (hD : ComputableInPolyTime D encIn eAugDag) :
    ComputableInPolyTime (fun x => (D x).root) encIn encUnary :=
  (snd (encList eAugNode) encUnary).comp (hD.of_enc_eq fun _ => rfl)

theorem augDag_mk_polyTime {ns : γ → List AugNode} {r : γ → ℕ}
    (hns : ComputableInPolyTime ns encIn (encList eAugNode))
    (hr : ComputableInPolyTime r encIn encUnary) :
    ComputableInPolyTime (fun x => (⟨ns x, r x⟩ : AugDag)) encIn eAugDag :=
  (hns.prod hr).of_enc_eq fun _ => rfl

/-- Dispatch polynomial-time computation over `AugNode`. -/
theorem augNode_cases_polyTime {β : Type} {encOut : β ↪ List Bool}
    {node : γ → AugNode}
    {fLeaf : γ → ℕ → RawCode → β}
    {fGen : γ → ℕ → AugFamily → ℕ → β}
    {fComp : γ → ℕ → ℕ → ℕ → β}
    {fAppend : γ → ℕ → ℕ → ℕ → β}
    {fReplicate : γ → ℕ → ℕ → ℕ → β}
    {fParallel : γ → ℕ → ℕ → ℕ → ℕ → β}
    {fWire : γ → ℕ → ℕ → WireExpr → β}
    {fSubst : γ → ℕ → ℕ → SubstExpr → β}
    {fPi : γ → ℕ → ℕ → AugFamily → β}
    {fBalanced : γ → ℕ → ℕ → ℕ → ℕ → AugFamily → β}
    {fPropagate : γ → ℕ → β}
    (hnode : ComputableInPolyTime node encIn eAugNode)
    (hLeaf : ComputableInPolyTime (fun p : γ × ℕ × RawCode => fLeaf p.1 p.2.1 p.2.2)
      (encProd encIn (encProd encNat encCode)) encOut)
    (hGen : ComputableInPolyTime (fun p : γ × ℕ × AugFamily × ℕ =>
      fGen p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encProd encIn (encProd encNat (encProd eAugFamily encNat))) encOut)
    (hComp : ComputableInPolyTime (fun p : γ × ℕ × ℕ × ℕ => fComp p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encProd encIn (encProd encNat (encProd encUnary encUnary))) encOut)
    (hAppend : ComputableInPolyTime (fun p : γ × ℕ × ℕ × ℕ => fAppend p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encProd encIn (encProd encNat (encProd encUnary encUnary))) encOut)
    (hReplicate : ComputableInPolyTime (fun p : γ × ℕ × ℕ × ℕ =>
      fReplicate p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encProd encIn (encProd encNat (encProd encNat encUnary))) encOut)
    (hParallel : ComputableInPolyTime (fun p : γ × ℕ × ℕ × ℕ × ℕ =>
      fParallel p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
      (encProd encIn (encProd encNat (encProd encNat (encProd encUnary encUnary)))) encOut)
    (hWire : ComputableInPolyTime (fun p : γ × ℕ × ℕ × WireExpr =>
      fWire p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encProd encIn (encProd encNat (encProd encNat eWireExpr))) encOut)
    (hSubst : ComputableInPolyTime (fun p : γ × ℕ × ℕ × SubstExpr =>
      fSubst p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encProd encIn (encProd encNat (encProd encNat eSubstExpr))) encOut)
    (hPi : ComputableInPolyTime (fun p : γ × ℕ × ℕ × AugFamily => fPi p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encProd encIn (encProd encNat (encProd encNat eAugFamily))) encOut)
    (hBalanced : ComputableInPolyTime (fun p : γ × ℕ × ℕ × ℕ × ℕ × AugFamily =>
      fBalanced p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2)
      (encProd encIn (encProd encNat (encProd encUnary (encProd encUnary
        (encProd encNat eAugFamily))))) encOut)
    (hPropagate : ComputableInPolyTime (fun p : γ × ℕ => fPropagate p.1 p.2)
      (encProd encIn encNat) encOut) :
    ComputableInPolyTime (fun x => DagNode.casesOn (node x)
      (fLeaf x) (fGen x) (fComp x) (fAppend x) (fReplicate x) (fParallel x)
      (fWire x) (fSubst x) (fPi x) (fBalanced x) (fPropagate x)) encIn encOut :=
  ((eAugNodeData_elim_polyTime hLeaf hGen hComp hAppend hReplicate hParallel hWire hSubst hPi
    hBalanced hPropagate).comp (id'.prod (augNodeToData_polyTime hnode))).of_enc_eq fun x => by
    dsimp only [Function.comp_apply]; cases node x <;> rfl

end Transport

/-! ### Bit-length and flat-sublist utilities -/

theorem length_encList_le_of_forall {α : Type} (enc : α ↪ List Bool) (l : List α)
    (B : ℕ) (h : ∀ a ∈ l, (enc a).length ≤ B) :
    (encList enc l).length ≤ l.length * (2 * B + 1) :=
  length_encList_le enc l h

/-- Encoding of a `(commands, values)` stack-machine state. -/
abbrev encStackPair {Cmd Val : Type} (encCmd : Cmd ↪ List Bool) (encVal : Val ↪ List Bool) :
    List Cmd × List Val ↪ List Bool :=
  encProd (encList encCmd) (encList encVal)

/-- Bound the encoding of the command and value stacks from their depths and
the maximum encoded width of one entry in each stack. -/
theorem length_encStacks_le {Cmd Val : Type} (encCmd : Cmd ↪ List Bool) (encVal : Val ↪ List Bool)
    (st : List Cmd × List Val) {C V P B : ℕ} (hC : st.1.length ≤ C) (hV : st.2.length ≤ V)
    (hc : ∀ c ∈ st.1, (encCmd c).length ≤ P) (hv : ∀ v ∈ st.2, (encVal v).length ≤ B) :
    (encStackPair encCmd encVal st).length ≤
      2 * (C * (2 * P + 1)) + V * (2 * B + 1) + 1 := by
  have hcs := length_encList_le_of_forall encCmd st.1 P hc
  have hvs := length_encList_le_of_forall encVal st.2 B hv
  rw [length_encProd, Nat.add_right_comm _ 1]
  exact Nat.add_le_add_right
    (Nat.add_le_add (Nat.mul_le_mul_left 2 (hcs.trans (Nat.mul_le_mul_right _ hC)))
      (hvs.trans (Nat.mul_le_mul_right _ hV))) 1

/-- The bound in `length_encStacks_le` is polynomial when both depths and
both entry widths are polynomial. -/
theorem polyBounded_encStacks {α : Type} {size C V P B : α → ℕ}
    (hC : PolyBounded size C) (hV : PolyBounded size V)
    (hP : PolyBounded size P) (hB : PolyBounded size B) :
    PolyBounded size fun x => 2 * (C x * (2 * P x + 1)) + V x * (2 * B x + 1) + 1 := by
  growth_poly

theorem size_add_le_max (a b : ℕ) : (a + b).size ≤ max a.size b.size + 1 :=
  Nat.size_add_le_max a b

theorem size_mul_le (a b : ℕ) : (a * b).size ≤ a.size + b.size :=
  Nat.size_mul_le a b

theorem size_div_le (a b : ℕ) : (a / b).size ≤ a.size :=
  Nat.size_le_size (Nat.div_le_self a b)

theorem size_mod_le (a b : ℕ) : (a % b).size ≤ a.size :=
  Nat.size_le_size (Nat.mod_le a b)

theorem size_sub_le (a b : ℕ) : (a - b).size ≤ a.size :=
  Nat.size_le_size (Nat.sub_le a b)

theorem size_min_le_left (a b : ℕ) : (min a b).size ≤ a.size :=
  Nat.size_le_size (min_le_left a b)

theorem size_min_le_right (a b : ℕ) : (min a b).size ≤ b.size :=
  Nat.size_le_size (min_le_right a b)

theorem listPrevIdx_lt {l : List ℕ} {P : ℕ → Bool} {k j : ℕ}
    (h : listPrevIdx? l P k = some j) : j < k :=
  (listPrevIdx?_eq_some_iff.mp h).1

theorem size_sum_le (l : List ℕ) : l.sum.size ≤ (l.map Nat.size).sum + l.length :=
  (Nat.size_sum_le fun n hn => List.le_sum_of_mem (List.mem_map.2 ⟨n, hn, rfl⟩)).trans
    (Nat.add_le_add_left (Nat.size_le_self l.length) _)

theorem size_getD_le (l : List ℕ) (j : ℕ) :
    (l.getD j j).size ≤ j.size + (l.map Nat.size).sum := by
  rw [List.getD_eq_getElem?_getD]
  cases h : l[j]? with
  | none => simp
  | some v =>
    exact le_trans (List.le_sum_of_mem (List.mem_map.2 ⟨v, List.mem_of_getElem? h, rfl⟩))
      (Nat.le_add_left _ _)

/-- Matching a flattened expression at an offset determines its first token. -/
theorem sub_head {α : Type} {toks rest : List α} {t : α} {pos : ℕ}
    (hsub : ∀ k < (t :: rest).length, toks[pos + k]? = (t :: rest)[k]?) :
    toks[pos]? = some t := by
  simpa using hsub 0 (by simp)

theorem sub_left {α : Type} {toks l₁ l₂ : List α} {t : α} {pos : ℕ}
    (hsub : ∀ k < (t :: (l₁ ++ l₂)).length, toks[pos + k]? = (t :: (l₁ ++ l₂))[k]?) :
    ∀ k < l₁.length, toks[(pos + 1) + k]? = l₁[k]? := by
  intro k hk
  have h1 := hsub (k + 1) (by simp; omega)
  rw [show pos + (k + 1) = (pos + 1) + k by omega] at h1
  rw [h1, List.getElem?_cons_succ, List.getElem?_append_left hk]

theorem sub_right {α : Type} {toks l₁ l₂ : List α} {t : α} {pos : ℕ}
    (hsub : ∀ k < (t :: (l₁ ++ l₂)).length, toks[pos + k]? = (t :: (l₁ ++ l₂))[k]?) :
    ∀ k < l₂.length, toks[(pos + 1 + l₁.length) + k]? = l₂[k]? := by
  intro k hk
  have h1 := hsub (1 + l₁.length + k) (by simp; omega)
  rw [show pos + (1 + l₁.length + k) = (pos + 1 + l₁.length) + k by omega] at h1
  rw [h1, show 1 + l₁.length + k = (l₁.length + k) + 1 by omega, List.getElem?_cons_succ,
    List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]

theorem iterate_fixed {α : Type*} (f : α → α) {x : α} (hf : f x = x) :
    ∀ k, f^[k] x = x :=
  Function.iterate_fixed hf

theorem iterate_add_of_fixed {α : Type*} (f : α → α) {x y : α} {k n : ℕ}
    (hk : f^[k] x = y) (hy : f y = y) (hle : k ≤ n) : f^[n] x = y := by
  rw [← Nat.sub_add_cancel hle, Function.iterate_add_apply, hk]
  exact iterate_fixed f hy (n - k)

theorem wireToFlat_pos (f : WireExpr) : 0 < (wireToFlat f).length := by
  cases f <;> simp [wireToFlat]

/-! ### Section 3: `WireExpr` constructors and polynomial-time evaluators -/

section WireExprCtors

variable {γ : Type} {encIn : γ ↪ List Bool}

theorem wireExpr_affine_polyTime {a b : γ → ℕ}
    (ha : ComputableInPolyTime a encIn encNat) (hb : ComputableInPolyTime b encIn encNat) :
    ComputableInPolyTime (fun x => WireExpr.affine (a x) (b x)) encIn eWireExpr :=
  of_wireToFlat_polyTime (cons' (eWireTok_affine_polyTime ha hb) (const []))

theorem wireExpr_digits_polyTime {R : γ → ℕ} {hi lo : γ → WireExpr}
    (hR : ComputableInPolyTime R encIn encNat)
    (hhi : ComputableInPolyTime hi encIn eWireExpr)
    (hlo : ComputableInPolyTime lo encIn eWireExpr) :
    ComputableInPolyTime (fun x => WireExpr.digits (R x) (hi x) (lo x)) encIn eWireExpr :=
  of_wireToFlat_polyTime (cons'
    (eWireTok_digits_polyTime hR (length_list' (wireToFlat_polyTime hhi)))
    (append' (wireToFlat_polyTime hhi) (wireToFlat_polyTime hlo)))

theorem wireExpr_cond_polyTime {R c : γ → ℕ} {lo hi : γ → WireExpr}
    (hR : ComputableInPolyTime R encIn encNat)
    (hc : ComputableInPolyTime c encIn encNat)
    (hlo : ComputableInPolyTime lo encIn eWireExpr)
    (hhi : ComputableInPolyTime hi encIn eWireExpr) :
    ComputableInPolyTime (fun x => WireExpr.cond (R x) (c x) (lo x) (hi x)) encIn eWireExpr :=
  of_wireToFlat_polyTime (cons' (eWireTok_cond_polyTime hR hc
    (length_list' (wireToFlat_polyTime hlo)))
    (append' (wireToFlat_polyTime hlo) (wireToFlat_polyTime hhi)))

theorem wireExpr_comp_polyTime {f g : γ → WireExpr}
    (hf : ComputableInPolyTime f encIn eWireExpr)
    (hg : ComputableInPolyTime g encIn eWireExpr) :
    ComputableInPolyTime (fun x => WireExpr.comp (f x) (g x)) encIn eWireExpr :=
  of_wireToFlat_polyTime (cons' (eWireTok_comp_polyTime (length_list' (wireToFlat_polyTime hf)))
    (append' (wireToFlat_polyTime hf) (wireToFlat_polyTime hg)))

end WireExprCtors

/-- Bit-size budget for a single `WireTok` (bounded linearly by `|(eWireTok t)|`). -/
private def wireTokBits : WireTok → ℕ
  | .affine a b => a.size + b.size + 3
  | .digits R hiSz => R.size + hiSz + 3
  | .cond R c loSz => R.size + c.size + loSz + 3
  | .comp fSz => fSz + 3
  | .table l => (l.map Nat.size).sum + l.length + 3

private theorem wireTokBits_le_len (t : WireTok) :
    wireTokBits t ≤ (eWireTok t).length + 3 := by
  cases t with
  | table l =>
    have h : (l.map Nat.size).sum = (l.map fun a => a.size).sum := rfl
    enc_len [wireTokBits, eWireTok_apply, eWireTok_toSum, length_encNat_eq_size,
      Cslib.Encoding.length_encList]
  | _ => enc_len [wireTokBits, eWireTok_apply, eWireTok_toSum, length_encNat_eq_size]

private theorem wireTokBits_mem_le {toks : List WireTok} {t : WireTok} (ht : t ∈ toks) :
    wireTokBits t ≤ (encList eWireTok toks).length + 3 :=
  (wireTokBits_le_len t).trans (Nat.add_le_add_right (length_le_encList_of_mem eWireTok ht) 3)

theorem list_length_le_encList {α : Type} (enc : α ↪ List Bool) (l : List α) :
    l.length ≤ (encList enc l).length :=
  length_le_length_encList enc l

/-! #### `WireExpr.eval` stack evaluator -/

/-- Control command for stack evaluation of a flattened `WireExpr`. -/
inductive WEvalCmd where
  | eval (pos j : ℕ)
  | apply (pos : ℕ)
  | add
  deriving DecidableEq, Inhabited

enc_inductive eWEvalCmd : WEvalCmd where
  | eval : encUnary, encNat
  | apply : encUnary
  | add

attribute [nolint defsWithUnderscore] eWEvalCmd_toSum eWEvalCmd_elim

private theorem list_tail_polyTime {γ α : Type} {encIn : γ ↪ List Bool} {encA : α ↪ List Bool}
    {l : γ → List α} (hl : ComputableInPolyTime l encIn (encList encA)) :
    ComputableInPolyTime (fun x => (l x).tail) encIn (encList encA) :=
  (listTail encA).comp hl

private theorem list_getD_self_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {l : γ → List ℕ} {j : γ → ℕ}
    (hl : ComputableInPolyTime l encIn (encList encNat))
    (hj : ComputableInPolyTime j encIn encNat) :
    ComputableInPolyTime (fun x => (l x).getD (j x) (j x)) encIn encNat :=
  (optionGetDWithInput (listGetElem?_binary hl hj) hj).of_enc_eq fun x => by
    simp [List.getD_eq_getElem?_getD]

attribute [local fun_prop] list_tail_polyTime list_getD_self_polyTime binary_beq' listSum_binary
  listTakeWithInput optionGetDWithInput shiftInterval_polyTime intervalUnion_polyTime append'
  decide_and_polyTime decide_or_polyTime decide_eq_binary_polyTime unary_add' unary_sub'
  binary_add' binary_sub' binary_mul' binary_div' binary_mod' binary_lt' binary_le' binary_min'
  binary_max' eWEvalCmd_add_polyTime

/-- One stack-machine step for `WireExpr.eval`. -/
def wEvalStep (toks : List WireTok) (st : List WEvalCmd × List ℕ) : List WEvalCmd × List ℕ :=
  match st.1 with
  | [] => ([], st.2)
  | cmd :: cs =>
    match cmd with
    | .eval pos j =>
      match toks[pos]? with
      | none => (cs, 0 :: st.2)
      | some (.affine a b) => (cs, (a * j + b) :: st.2)
      | some (.table l) => (cs, (l.getD j j) :: st.2)
      | some (.digits R hiSz) =>
        (.eval (pos + 1) (j / R) :: .eval (pos + 1 + hiSz) (j % R) :: .add :: cs, st.2)
      | some (.cond R c loSz) =>
        if j % R < c then (.eval (pos + 1) j :: cs, st.2)
        else (.eval (pos + 1 + loSz) (j - c) :: cs, st.2)
      | some (.comp fSz) => (.eval (pos + 1 + fSz) j :: .apply (pos + 1) :: cs, st.2)
    | .apply pos =>
      match st.2 with
      | v :: vs => (.eval pos v :: cs, vs)
      | [] => (cs, [])
    | .add =>
      match st.2 with
      | [] => (cs, [])
      | v2 :: vs1 =>
        match vs1 with
        | [] => (cs, [v2])
        | v1 :: vs => (cs, (v1 + v2) :: vs)

/-- Stack-machine evaluation of flattened `WireExpr` tokens starting at `pos` on input `j`. -/
def wEvalRun (toks : List WireTok) (pos j : ℕ) : ℕ :=
  (((wEvalStep toks)^[3 * toks.length] ([.eval pos j], [])).2).headD 0

private def wEvalCmdOk (P B : ℕ) : WEvalCmd → Prop
  | .eval pos j => pos ≤ P ∧ j.size ≤ B
  | .apply pos => pos ≤ P
  | .add => True

private theorem length_eWEvalCmd_le {P B : ℕ} {c : WEvalCmd} (hc : wEvalCmdOk P B c) :
    (eWEvalCmd c).length ≤ 2 * P + B + 4 := by
  cases c <;>
    enc_len [wEvalCmdOk, eWEvalCmd_apply, eWEvalCmd_toSum, encUnit_apply,
      length_encNat_eq_size] at hc ⊢

/-- Bounds for a machine with separate command and value stacks. -/
abbrev StackBounds {Cmd Val : Type} (C V : ℕ) (cmd : Cmd → Prop) (val : Val → Prop)
    (st : List Cmd × List Val) : Prop :=
  st.1.length ≤ C ∧ st.2.length ≤ V ∧ (∀ c ∈ st.1, cmd c) ∧ (∀ v ∈ st.2, val v)

/-- To bound one step it suffices to handle the command at the top. The remaining
commands and values already satisfy the enlarged bounds, including after a pop
or a push of one admissible value. The empty command stack is stationary. -/
theorem StackBounds.step {Cmd Val : Type} {C V C' : ℕ}
    {cmd cmd' : Cmd → Prop} {val val' : Val → Prop}
    {st : List Cmd × List Val} {step : List Cmd × List Val → List Cmd × List Val}
    (h : StackBounds C V cmd val st) (room : C ≤ C')
    (hc : ∀ c, cmd c → cmd' c) (hv : ∀ v, val v → val' v)
    (idle : ∀ vs, step ([], vs) = ([], vs))
    (run : ∀ c (rest : List Cmd) (vs : List Val), cmd c → rest.length + 1 ≤ C → vs.length ≤ V →
      (∀ d ∈ rest, cmd' d) → (∀ v ∈ vs, val v) → (∀ v ∈ vs, val' v) →
      StackBounds C' (V + 1) cmd' val' (rest, vs) →
      (∀ v, val' v → StackBounds C' (V + 1) cmd' val' (rest, v :: vs)) →
      StackBounds C' (V + 1) cmd' val' (step (c :: rest, vs))) :
    StackBounds C' (V + 1) cmd' val' (step st) := by
  rcases st with ⟨cs, vs⟩
  obtain ⟨hC, hV, hcs, hvs⟩ := h
  dsimp only at hC hV hcs hvs
  have hvs' : ∀ v ∈ vs, val' v := fun v h => hv v (hvs v h)
  cases cs with
  | nil =>
    rw [idle]
    exact ⟨Nat.zero_le _, hV.trans (Nat.le_succ _), by simp, hvs'⟩
  | cons c rest =>
    obtain ⟨hcmd, htail⟩ := List.forall_mem_cons.mp hcs
    have hrest : ∀ d ∈ rest, cmd' d := fun d h => hc d (htail d h)
    have hlen := (Nat.le_succ rest.length).trans (hC.trans room)
    refine run c rest vs hcmd hC hV hrest hvs hvs' ?_ ?_
    · exact ⟨hlen, hV.trans (Nat.le_succ _), hrest, hvs'⟩
    · exact fun v h => ⟨hlen, Nat.succ_le_succ hV, hrest, List.forall_mem_cons.mpr ⟨h, hvs'⟩⟩

/-- Push a list of admissible commands onto `rest` without changing the value stack. -/
theorem StackBounds.pushCmds {Cmd Val : Type} {C C' V : ℕ} {cmd' : Cmd → Prop} {val' : Val → Prop}
    {cmds rest : List Cmd} {vs : List Val}
    (hC : rest.length + 1 ≤ C) (hroom : C + cmds.length ≤ C' + 1) (hV : vs.length ≤ V)
    (hcmds : ∀ c ∈ cmds, cmd' c) (hrest : ∀ d ∈ rest, cmd' d) (hvs' : ∀ v ∈ vs, val' v) :
    StackBounds C' (V + 1) cmd' val' (cmds ++ rest, vs) :=
  ⟨by rw [List.length_append]; omega, hV.trans (Nat.le_succ _),
    List.forall_mem_append.mpr ⟨hcmds, hrest⟩, hvs'⟩

/-- Pop the top value `v` (if any) and push command `mk v` onto `rest`. -/
theorem StackBounds.applyTop {Cmd Val : Type} {C C' V : ℕ} {cmd' : Cmd → Prop}
    {val val' : Val → Prop} {rest : List Cmd} {vs : List Val} (mk : Val → Cmd)
    (step : List Val → List Cmd × List Val)
    (hC : rest.length + 1 ≤ C) (hroom : C ≤ C') (hV : vs.length ≤ V)
    (hrest : ∀ d ∈ rest, cmd' d) (hvs : ∀ v ∈ vs, val v) (hvs' : ∀ v ∈ vs, val' v)
    (hmk : ∀ v, val v → cmd' (mk v))
    (hstep : ∀ l, step l = List.casesOn l (rest, []) fun v l' => (mk v :: rest, l') :=
      by rintro (_ | _) <;> rfl) :
    StackBounds C' (V + 1) cmd' val' (step vs) := by
  rw [hstep]
  cases vs with
  | nil => exact ⟨by dsimp only; omega, by dsimp only; omega, hrest, hvs'⟩
  | cons v vs' =>
    rw [List.length_cons] at hV
    exact ⟨by dsimp only; simp only [List.length_cons]; omega, by dsimp only; omega,
      List.forall_mem_cons.mpr ⟨hmk v (hvs v List.mem_cons_self), hrest⟩,
      (List.forall_mem_cons.mp hvs').2⟩

/-- Apply a unary operation `f` to the top of the value stack. -/
theorem StackBounds.unVal {Cmd Val : Type} {C C' V : ℕ} {cmd' : Cmd → Prop}
    {val val' : Val → Prop} {rest : List Cmd} {vs : List Val} (f : Val → Val)
    (step : List Val → List Cmd × List Val)
    (hC : rest.length + 1 ≤ C) (hroom : C ≤ C') (hV : vs.length ≤ V)
    (hrest : ∀ d ∈ rest, cmd' d) (hvs : ∀ v ∈ vs, val v) (hvs' : ∀ v ∈ vs, val' v)
    (hf : ∀ v, val v → val' (f v))
    (hstep : ∀ l, step l = List.casesOn l (rest, []) fun v l' => (rest, f v :: l') :=
      by rintro (_ | _) <;> rfl) :
    StackBounds C' (V + 1) cmd' val' (step vs) := by
  rw [hstep]
  cases vs with
  | nil => exact ⟨by dsimp only; omega, by dsimp only; omega, hrest, hvs'⟩
  | cons v vs' =>
    rw [List.length_cons] at hV
    exact ⟨by dsimp only; omega, by dsimp only; simp only [List.length_cons]; omega, hrest,
      List.forall_mem_cons.mpr ⟨hf v (hvs v List.mem_cons_self), (List.forall_mem_cons.mp hvs').2⟩⟩

/-- Combine the top two values on the value stack via `f`. -/
theorem StackBounds.binVal {Cmd Val : Type} {C C' V : ℕ} {cmd' : Cmd → Prop}
    {val val' : Val → Prop} {rest : List Cmd} {vs : List Val} (f : Val → Val → Val)
    (step : List Val → List Cmd × List Val)
    (hC : rest.length + 1 ≤ C) (hroom : C ≤ C') (hV : vs.length ≤ V)
    (hrest : ∀ d ∈ rest, cmd' d) (hvs : ∀ v ∈ vs, val v) (hvs' : ∀ v ∈ vs, val' v)
    (hf : ∀ a b, val a → val b → val' (f a b))
    (hstep : ∀ l, step l = List.casesOn l (rest, []) (fun b l1 =>
      List.casesOn l1 (rest, [b]) fun a l' => (rest, f a b :: l')) :=
      by rintro (_ | ⟨_, _ | _⟩) <;> rfl) :
    StackBounds C' (V + 1) cmd' val' (step vs) := by
  rw [hstep]
  rcases vs with _ | ⟨b, _ | ⟨a, vs'⟩⟩
  · exact ⟨by dsimp only; omega, by dsimp only; omega, hrest, hvs'⟩
  · exact ⟨by dsimp only; omega, by dsimp only; omega, hrest, hvs'⟩
  · simp only [List.length_cons] at hV
    simp only [List.forall_mem_cons] at hvs hvs'
    exact ⟨by dsimp only; omega, by dsimp only; simp only [List.length_cons]; omega, hrest,
      List.forall_mem_cons.mpr ⟨hf a b hvs.2.1 hvs.1, hvs'.2.2⟩⟩

private def wEvalStateOk (C V P B : ℕ) (st : List WEvalCmd × List ℕ) : Prop :=
  StackBounds C V (wEvalCmdOk P B) (fun v => v.size ≤ B) st

private theorem wEvalStep_ok (toks : List WireTok) {C V P B : ℕ}
    {st : List WEvalCmd × List ℕ} (h : wEvalStateOk C V P B st) :
    let M := (encList eWireTok toks).length + 4
    wEvalStateOk (C + 2) (V + 1) (P + M) (B + M) (wEvalStep toks st) := by
  dsimp only
  set M := (encList eWireTok toks).length + 4
  refine StackBounds.step (step := wEvalStep toks) h (Nat.le_add_right ..) ?_
    (fun _ h => h.trans (Nat.le_add_right ..)) (fun _ => rfl) ?_
  · intro c hc; cases c <;> simp only [wEvalCmdOk] at hc ⊢ <;> omega
  · intro cmd rest vs hcmd hC hV hrest hvs hvs' _ push
    cases cmd with
    | eval pos j =>
      simp only [wEvalCmdOk] at hcmd
      simp only [wEvalStep]
      cases htok : toks[pos]? with
      | none => exact push 0 (by simp)
      | some tok =>
        have htb := wireTokBits_mem_le (List.mem_of_getElem? htok)
        cases tok with
        | affine a b =>
          simp only [wireTokBits] at htb
          have := size_add_le_max (a * j) b; have := size_mul_le a j
          exact push _ (by omega)
        | table l =>
          simp only [wireTokBits] at htb; have := size_getD_le l j
          exact push _ (by omega)
        | digits R hiSz =>
          simp only [wireTokBits] at htb
          have := size_div_le j R; have := size_mod_le j R
          refine StackBounds.pushCmds (cmds := [_, _, _]) hC (by simp) hV ?_ hrest hvs'
          simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true,
            wEvalCmdOk]
          exact ⟨⟨by omega, by omega⟩, by omega, by omega⟩
        | cond R c loSz =>
          simp only [wireTokBits] at htb; have := size_sub_le j c
          dsimp only; split_ifs <;>
            (refine StackBounds.pushCmds (cmds := [_]) hC (by simp) hV ?_ hrest hvs'
             simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
               and_true, wEvalCmdOk]
             exact ⟨by omega, by omega⟩)
        | comp fSz =>
          simp only [wireTokBits] at htb
          refine StackBounds.pushCmds (cmds := [_, _]) hC (by simp) hV ?_ hrest hvs'
          simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true,
            wEvalCmdOk]
          exact ⟨⟨by omega, by omega⟩, by omega⟩
    | apply pos =>
      simp only [wEvalCmdOk] at hcmd
      exact StackBounds.applyTop (WEvalCmd.eval pos)
        (fun l => wEvalStep toks (.apply pos :: rest, l)) hC (Nat.le_add_right ..) hV
        hrest hvs hvs' fun v hv => ⟨by omega, by omega⟩
    | add =>
      exact StackBounds.binVal (· + ·) (fun l => wEvalStep toks (.add :: rest, l))
        hC (Nat.le_add_right ..) hV hrest hvs hvs'
        fun a b ha hb => by have := size_add_le_max a b; omega

private theorem wEvalStep_polyTime :
    ComputableInPolyTime (fun q : List WireTok × (List WEvalCmd × List ℕ) => wEvalStep q.1 q.2)
      (encProd (encList eWireTok) (encProd (encList eWEvalCmd) (encList encNat)))
      (encProd (encList eWEvalCmd) (encList encNat)) := by
  unfold wEvalStep
  unfold_matches
  repeat' (first
    | apply list_cases_polyTime
    | poly_cases eWEvalCmd_elim_polyTime
    | apply option_cases_polyTime
    | poly_cases eWireTok_elim_polyTime
    | polytime)

/-- The natural-valued result grows by at most the per-step width allowance. -/
theorem StackBounds.headD_size_le {Cmd : Type} (cmd : ℕ → ℕ → Cmd → Prop)
    (step : List Cmd × List ℕ → List Cmd × List ℕ) (growth L M : ℕ)
    {start : Cmd} {p b : ℕ} (init : cmd p b start)
    (preserve : ∀ {C V P B st}, StackBounds C V (cmd P B) (fun v => v.size ≤ B) st →
      StackBounds (C + growth) (V + 1) (cmd (P + L) (B + M)) (fun v => v.size ≤ B + M) (step st))
    (k : ℕ) : ((step^[k] ([start], [])).2.headD 0).size ≤ b + k * M := by
  have hiter : StackBounds (1 + growth * k) k (cmd (p + k * L) (b + k * M))
      (fun v => v.size ≤ b + k * M) (step^[k] ([start], [])) := by
    induction k with
    | zero => simp [StackBounds, init]
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      simpa only [Nat.mul_succ, Nat.succ_mul, Nat.add_assoc] using preserve ih
  cases hv : (step^[k] ([start], [])).2 with
  | nil => simp
  | cons v vs => exact hiter.2.2.2 v (by simp [hv])

/-- A binary result has polynomially bounded bit length. -/
theorem polyBounded_natSize {α : Type} {encIn : α ↪ List Bool} {f : α → ℕ}
    (hf : ComputableInPolyTime f encIn encNat) :
    PolyBounded (fun q => (encIn q).length) (fun q => (f q).size) := by
  simpa only [length_encNat_eq_size] using hf.polyBounded_length

/-- Stack machines whose positions and widths grow by fixed amounts per step.
Unary step counts give a polynomial bound at the actual stopping time. The
command encoding depends on both position and value width. The value encoding
can be scalar or a pair of binary endpoints. -/
theorem boundedStackRun_polyTime {α Par Cmd Val : Type} {encIn : α ↪ List Bool}
    {encPar : Par ↪ List Bool} {encCmd : Cmd ↪ List Bool} {encVal : Val ↪ List Bool}
    {par : α → Par} {steps : α → ℕ} {start : α → Cmd}
    (step : Par → List Cmd × List Val → List Cmd × List Val)
    (hpar : ComputableInPolyTime par encIn encPar)
    (hsteps : ComputableInPolyTime steps encIn encUnary)
    (hstart : ComputableInPolyTime start encIn encCmd)
    (advance : ComputableInPolyTime (fun q : Par × List Cmd × List Val => step q.1 q.2)
      (encProd encPar (encStackPair encCmd encVal)) (encStackPair encCmd encVal))
    (cmd : α → ℕ → ℕ → Cmd → Prop) (val : ℕ → Val → Prop)
    (fallback : Val) (growth cmdWidth : ℕ) {valWidth valOverhead : ℕ}
    {p b L M extra : α → ℕ}
    (hp : PolyBounded (fun q => (encIn q).length) p)
    (hb : PolyBounded (fun q => (encIn q).length) b)
    (hL : PolyBounded (fun q => (encIn q).length) L)
    (hM : PolyBounded (fun q => (encIn q).length) M)
    (he : PolyBounded (fun q => (encIn q).length) extra)
    (init : ∀ q, cmd q (p q) (b q) (start q))
    (length : ∀ q {P B c}, cmd q P B c → (encCmd c).length ≤ 2 * P + cmdWidth * B + extra q)
    (valLength : ∀ {B v}, val B v → (encVal v).length ≤ valWidth * B + valOverhead)
    (preserve : ∀ q {C V P B st},
      StackBounds C V (cmd q P B) (val B) st →
      StackBounds (C + growth) (V + 1) (cmd q (P + L q) (B + M q))
        (val (B + M q)) (step (par q) st)) :
    ComputableInPolyTime
      (fun q => (((step (par q))^[steps q] ([start q], [])).2).headD fallback)
      encIn encVal := by
  have hinit := (cons' hstart (const [])).prod (const (encOut := encList encVal) [])
  have hT := hsteps.polyBounded
  have hP := hp.add (hT.mul hL)
  have hB := hb.add (hT.mul hM)
  have hiter := (iterateWith_spec (step := step) hpar hsteps hinit advance
    (fun q s st =>
      let B := b q + s * M q
      StackBounds (1 + growth * s) s (cmd q (p q + s * L q) B) (val B) st)
    (fun q => by simp [StackBounds, init])
    (fun q s st _ hok => by
      dsimp only at hok ⊢
      simpa only [Nat.mul_succ, Nat.succ_mul, Nat.add_assoc] using preserve q hok)
    (polyBounded_encStacks (.add (.const 1) (.mul (.const growth) hT)) hT
      (.add (.add (.mul (.const 2) hP) (.mul (.const cmdWidth) hB)) he)
      (.add (.mul (.const valWidth) hB) (.const valOverhead)))
    (fun q s st hs hok => by
      dsimp only at hok ⊢
      have hpos := Nat.add_le_add_left (Nat.mul_le_mul_right (L q) hs) (p q)
      have hval := Nat.add_le_add_left (Nat.mul_le_mul_right (M q) hs) (b q)
      have hC := hok.1.trans (Nat.add_le_add_left (Nat.mul_le_mul_left growth hs) 1)
      refine length_encStacks_le encCmd encVal st hC (hok.2.1.trans hs) ?_ ?_
      · intro c hc
        exact (length q (hok.2.2.1 c hc)).trans (Nat.add_le_add_right
          (Nat.add_le_add (Nat.mul_le_mul_left _ hpos) (Nat.mul_le_mul_left _ hval)) _)
      · intro v hv
        exact (valLength (hok.2.2.2 v hv)).trans
          (Nat.add_le_add_right (Nat.mul_le_mul_left _ hval) _))).1
  exact (headD (encA := encVal) (encL := encList encVal) fallback).comp (snd' hiter)

/-- The interval machines bound each binary endpoint separately. -/
theorem intervalValueLength {B : ℕ} {v : ℕ × ℕ} (hv : v.1.size ≤ B ∧ v.2.size ≤ B) :
    (encProd encNat encNat v).length ≤ 3 * B + 1 := by
  rw [length_encProd, length_encNat_eq_size, length_encNat_eq_size]
  omega

/-- Evaluation and range computation take three machine steps per token. The command
stack grows by at most `growth` per step. A step advances the position bound by the
padded token length and the value bound by a polynomial cost in that length. -/
theorem stackRun_polyTime {Tok Cmd Val : Type} (encTok : Tok ↪ List Bool)
    (encCmd : Cmd ↪ List Bool) (encVal : Val ↪ List Bool) (fallback : Val)
    (eval : ℕ → ℕ → Cmd) (step : List Tok → List Cmd × List Val → List Cmd × List Val)
    (cmd : ℕ → ℕ → Cmd → Prop) (val : ℕ → Val → Prop) (growth padding overhead : ℕ)
    (cost : ℕ → ℕ) (hcost : PolyBounded id cost)
    (init : ∀ p j : ℕ, cmd p j.size (eval p j))
    (cmdLength : ∀ {P B c}, cmd P B c → (encCmd c).length ≤ 2 * P + B + overhead)
    (valLength : ∀ {B v}, val B v → (encVal v).length ≤ B + 2)
    (preserve : ∀ toks {C V P B st}, StackBounds C V (cmd P B) (val B) st →
      let L := (encList encTok toks).length + padding
      let M := cost L
      StackBounds (C + growth) (V + 1) (cmd (P + L) (B + M)) (val (B + M)) (step toks st))
    (mk : ComputableInPolyTime (fun q : ℕ × ℕ => eval q.1 q.2) (encProd encUnary encNat) encCmd)
    (advance : ComputableInPolyTime (fun q : List Tok × List Cmd × List Val => step q.1 q.2)
      (encProd (encList encTok) (encStackPair encCmd encVal)) (encStackPair encCmd encVal)) :
    ComputableInPolyTime (fun q : (List Tok × ℕ) × ℕ =>
      (((step q.1.1)^[3 * q.1.1.length] ([eval q.1.2 q.2], [])).2).headD fallback)
      (encProd (encProd (encList encTok) encUnary) encNat) encVal := by
  poly_fields ⟨⟨htoks, hpos⟩, hj⟩ from encProd (encProd (encList encTok) encUnary) encNat
  have hsteps := unary_mul.comp ((const 3).prod ((length_list encTok).comp htoks))
  have hL := htoks.polyBounded_length.add (.const padding)
  refine boundedStackRun_polyTime step htoks hsteps (mk.comp (hpos.prod hj)) advance
    (fun _ => cmd) val fallback growth 1 (valWidth := 1) (valOverhead := 2)
    hpos.polyBounded (polyBounded_natSize hj)
    hL (hcost.comp hL) (.const overhead) (fun q => init q.1.2 q.2) ?_ ?_
    (fun q => preserve q.1.1)
  · intro _ P B c hc
    simpa only [one_mul] using cmdLength hc
  · intro B v hv
    simpa only [one_mul] using valLength hv

/-- Encoding of `((toks, pos), j)` inputs to wire-expression stack runs. -/
abbrev encWireRunPar : (List WireTok × ℕ) × ℕ ↪ List Bool :=
  encProd (encProd (encList eWireTok) encUnary) encNat

theorem wEvalRun_polyTime :
    ComputableInPolyTime (fun q : (List WireTok × ℕ) × ℕ => wEvalRun q.1.1 q.1.2 q.2)
      encWireRunPar encNat := by
  exact stackRun_polyTime eWireTok eWEvalCmd encNat 0 WEvalCmd.eval wEvalStep wEvalCmdOk
    (fun B v => v.size ≤ B) 2 4 4 id .self (fun _ _ => ⟨le_rfl, le_rfl⟩)
    length_eWEvalCmd_le (by intros; rw [length_encNat_eq_size]; omega) wEvalStep_ok
    (eWEvalCmd_eval_polyTime (fst _ _) (snd _ _)) wEvalStep_polyTime

@[local fun_prop]
private theorem wEvalRun_polyTime' {γ : Type} {encIn : γ ↪ List Bool}
    {toks : γ → List WireTok} {pos j : γ → ℕ}
    (ht : ComputableInPolyTime toks encIn (encList eWireTok))
    (hp : ComputableInPolyTime pos encIn encUnary)
    (hj : ComputableInPolyTime j encIn encNat) :
    ComputableInPolyTime (fun x => wEvalRun (toks x) (pos x) (j x)) encIn encNat :=
  wEvalRun_polyTime.comp ((ht.prod hp).prod hj)

private theorem wEvalStep_run (toks : List WireTok) (pos : ℕ) (f : WireExpr)
    (hsub : ∀ k < (wireToFlat f).length, toks[pos + k]? = (wireToFlat f)[k]?)
    (j : ℕ) (cs : List WEvalCmd) (vs : List ℕ) :
    ∃ steps ≤ 3 * (wireToFlat f).length,
      (wEvalStep toks)^[steps] (.eval pos j :: cs, vs) = (cs, f.eval j :: vs) := by
  induction f generalizing pos j cs vs with
  | affine _ _ | table _ =>
    refine ⟨1, by simp [wireToFlat], ?_⟩
    simp [wEvalStep, sub_head hsub, WireExpr.eval]
  | digits R hi lo ihHi ihLo =>
    have h0 := sub_head hsub
    obtain ⟨s1, hs1, hr1⟩ := ihHi (pos + 1) (sub_left hsub) (j / R)
      (.eval (pos + 1 + (wireToFlat hi).length) (j % R) :: .add :: cs) vs
    obtain ⟨s2, hs2, hr2⟩ := ihLo (pos + 1 + (wireToFlat hi).length) (sub_right hsub) (j % R)
      (.add :: cs) (hi.eval (j / R) :: vs)
    refine ⟨1 + (s2 + (s1 + 1)), by simp [wireToFlat]; omega, ?_⟩
    simp only [Function.iterate_add_apply, Function.iterate_one, wEvalStep, h0]
    rw [hr1, hr2]
    simp [WireExpr.eval]
  | cond R c lo hi ihLo ihHi =>
    have h0 := sub_head hsub
    by_cases hc : j % R < c
    · obtain ⟨s1, hs1, hr1⟩ := ihLo (pos + 1) (sub_left hsub) j cs vs
      refine ⟨s1 + 1, by simp [wireToFlat]; omega, ?_⟩
      rw [Function.iterate_add_apply, Function.iterate_one]
      simp only [wEvalStep, h0, ite_eq_left hc, WireExpr.eval]
      exact hr1
    · obtain ⟨s2, hs2, hr2⟩ := ihHi (pos + 1 + (wireToFlat lo).length) (sub_right hsub) (j - c)
        cs vs
      refine ⟨s2 + 1, by simp [wireToFlat]; omega, ?_⟩
      rw [Function.iterate_add_apply, Function.iterate_one]
      simp only [wEvalStep, h0, ite_eq_right hc, WireExpr.eval]
      exact hr2
  | comp f g ihF ihG =>
    have h0 := sub_head hsub
    obtain ⟨s1, hs1, hr1⟩ := ihG (pos + 1 + (wireToFlat f).length) (sub_right hsub) j
      (.apply (pos + 1) :: cs) vs
    obtain ⟨s2, hs2, hr2⟩ := ihF (pos + 1) (sub_left hsub) (g.eval j) cs vs
    refine ⟨s2 + (1 + (s1 + 1)), by simp [wireToFlat]; omega, ?_⟩
    simp only [Function.iterate_add_apply, Function.iterate_one, wEvalStep, h0]
    rw [hr1]
    exact hr2

theorem wEvalRun_eq (toks : List WireTok) (pos : ℕ) (f : WireExpr)
    (hsub : ∀ k < (wireToFlat f).length, toks[pos + k]? = (wireToFlat f)[k]?)
    (hlen : (wireToFlat f).length ≤ toks.length) (j : ℕ) :
    wEvalRun toks pos j = f.eval j := by
  obtain ⟨steps, hsteps, hrun⟩ := wEvalStep_run toks pos f hsub j [] []
  have hfin := iterate_add_of_fixed (wEvalStep toks) hrun rfl (by omega : steps ≤ 3 * toks.length)
  simp [wEvalRun, hfin]

theorem wireExpr_eval_polyTime {γ : Type} {encIn : γ ↪ List Bool} {f : γ → WireExpr} {j : γ → ℕ}
    (hf : ComputableInPolyTime f encIn eWireExpr)
    (hj : ComputableInPolyTime j encIn encNat) :
    ComputableInPolyTime (fun x => (f x).eval (j x)) encIn encNat := by
  have h := wEvalRun_polyTime.comp (((wireToFlat_polyTime hf).prod (const 0)).prod hj)
  refine h.of_enc_eq fun x => ?_
  congr 1
  exact (wEvalRun_eq (wireToFlat (f x)) 0 (f x) (fun k _ => by simp) le_rfl (j x)).symm

/-! #### `WireExpr.rangeBound` stack evaluator -/

/-- Control command for stack evaluation of `WireExpr.rangeBound`. -/
inductive WRangeCmd where
  | eval (pos n : ℕ)
  | apply (pos : ℕ)
  | add
  | maxOp
  deriving DecidableEq, Inhabited

enc_inductive eWRangeCmd : WRangeCmd where
  | eval : encUnary, encNat
  | apply : encUnary
  | add
  | maxOp

attribute [nolint defsWithUnderscore] eWRangeCmd_toSum eWRangeCmd_elim

attribute [local fun_prop] eWRangeCmd_add_polyTime eWRangeCmd_maxOp_polyTime

/-- One stack-machine step for `WireExpr.rangeBound`. -/
def wRangeStep (toks : List WireTok) (st : List WRangeCmd × List ℕ) : List WRangeCmd × List ℕ :=
  match st.1 with
  | [] => ([], st.2)
  | cmd :: cs =>
    match cmd with
    | .eval pos n =>
      match toks[pos]? with
      | none => (cs, 0 :: st.2)
      | some (.affine a b) => (cs, (a * n + b + 1) :: st.2)
      | some (.table l) => (cs, (l.sum + n + 1) :: st.2)
      | some (.digits R hiSz) =>
        (.eval (pos + 1) n :: .eval (pos + 1 + hiSz) (max R n) :: .add :: cs, st.2)
      | some (.cond _ _ loSz) =>
        (.eval (pos + 1) n :: .eval (pos + 1 + loSz) n :: .maxOp :: cs, st.2)
      | some (.comp fSz) => (.eval (pos + 1 + fSz) n :: .apply (pos + 1) :: cs, st.2)
    | .apply pos =>
      match st.2 with
      | [] => (cs, [])
      | v :: vs => (.eval pos v :: cs, vs)
    | .add =>
      match st.2 with
      | [] => (cs, [])
      | v2 :: vs1 =>
        match vs1 with
        | [] => (cs, [v2])
        | v1 :: vs => (cs, (v1 + v2) :: vs)
    | .maxOp =>
      match st.2 with
      | [] => (cs, [])
      | v2 :: vs1 =>
        match vs1 with
        | [] => (cs, [v2])
        | v1 :: vs => (cs, (max v1 v2) :: vs)

/-- Stack-machine evaluation of `WireExpr.rangeBound` on flattened tokens starting at `pos`. -/
def wRangeRun (toks : List WireTok) (pos n : ℕ) : ℕ :=
  (((wRangeStep toks)^[3 * toks.length] ([.eval pos n], [])).2).headD 0

private def wRangeCmdOk (P B : ℕ) : WRangeCmd → Prop
  | .eval pos n => pos ≤ P ∧ n.size ≤ B
  | .apply pos => pos ≤ P
  | .add | .maxOp => True

private theorem length_eWRangeCmd_le {P B : ℕ} {c : WRangeCmd} (hc : wRangeCmdOk P B c) :
    (eWRangeCmd c).length ≤ 2 * P + B + 5 := by
  cases c <;>
    enc_len [wRangeCmdOk, eWRangeCmd_apply, eWRangeCmd_toSum, encUnit_apply,
      length_encNat_eq_size] at hc ⊢

private def wRangeStateOk (C V P B : ℕ) (st : List WRangeCmd × List ℕ) : Prop :=
  StackBounds C V (wRangeCmdOk P B) (fun v => v.size ≤ B) st

private theorem wRangeStep_ok (toks : List WireTok) {C V P B : ℕ}
    {st : List WRangeCmd × List ℕ} (h : wRangeStateOk C V P B st) :
    let M := (encList eWireTok toks).length + 6
    wRangeStateOk (C + 2) (V + 1) (P + M) (B + M) (wRangeStep toks st) := by
  dsimp only
  set M := (encList eWireTok toks).length + 6
  refine StackBounds.step (step := wRangeStep toks) h (Nat.le_add_right ..) ?_
    (fun _ h => h.trans (Nat.le_add_right ..)) (fun _ => rfl) ?_
  · intro c hc; cases c <;> simp only [wRangeCmdOk] at hc ⊢ <;> omega
  · intro cmd rest vs hcmd hC hV hrest hvs hvs' _ push
    cases cmd with
    | eval pos j =>
      simp only [wRangeCmdOk] at hcmd
      simp only [wRangeStep]
      cases htok : toks[pos]? with
      | none => exact push 0 (by simp)
      | some tok =>
        have htb := wireTokBits_mem_le (List.mem_of_getElem? htok)
        cases tok with
        | affine a b =>
          simp only [wireTokBits] at htb
          have := size_add_le_max (a * j + b) 1; have := size_add_le_max (a * j) b
          have := size_mul_le a j; have : (1 : ℕ).size = 1 := by decide
          exact push _ (by omega)
        | table l =>
          simp only [wireTokBits] at htb
          have := size_add_le_max (l.sum + j) 1; have := size_add_le_max l.sum j
          have := size_sum_le l; have : (1 : ℕ).size = 1 := by decide
          exact push _ (by omega)
        | digits R hiSz =>
          simp only [wireTokBits] at htb
          have hmax : (max R j).size ≤ B + M := by
            rcases max_cases R j with ⟨hm, _⟩ | ⟨hm, _⟩ <;> rw [hm] <;> omega
          refine StackBounds.pushCmds (cmds := [_, _, _]) hC (by simp) hV ?_ hrest hvs'
          simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true,
            wRangeCmdOk]
          exact ⟨⟨by omega, by omega⟩, by omega, hmax⟩
        | cond _ _ loSz =>
          simp only [wireTokBits] at htb
          refine StackBounds.pushCmds (cmds := [_, _, _]) hC (by simp) hV ?_ hrest hvs'
          simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true,
            wRangeCmdOk]
          exact ⟨⟨by omega, by omega⟩, by omega, by omega⟩
        | comp fSz =>
          simp only [wireTokBits] at htb
          refine StackBounds.pushCmds (cmds := [_, _]) hC (by simp) hV ?_ hrest hvs'
          simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true,
            wRangeCmdOk]
          exact ⟨⟨by omega, by omega⟩, by omega⟩
    | apply pos =>
      simp only [wRangeCmdOk] at hcmd
      exact StackBounds.applyTop (WRangeCmd.eval pos)
        (fun l => wRangeStep toks (.apply pos :: rest, l)) hC (Nat.le_add_right ..) hV
        hrest hvs hvs' fun v hv => ⟨by omega, by omega⟩
    | add =>
      exact StackBounds.binVal (· + ·) (fun l => wRangeStep toks (.add :: rest, l))
        hC (Nat.le_add_right ..) hV hrest hvs hvs'
        fun a b ha hb => by have := size_add_le_max a b; omega
    | maxOp =>
      exact StackBounds.binVal max (fun l => wRangeStep toks (.maxOp :: rest, l))
        hC (Nat.le_add_right ..) hV hrest hvs hvs'
        fun a b ha hb => by
          have := size_add_le_max a b
          have := Nat.size_le_size (show max a b ≤ a + b by omega); omega

private theorem wRangeRun_size_le (toks : List WireTok) (pos n : ℕ) :
    (wRangeRun toks pos n).size ≤
      n.size + 3 * toks.length * ((encList eWireTok toks).length + 6) :=
  StackBounds.headD_size_le wRangeCmdOk (wRangeStep toks) 2 _ _
    (show wRangeCmdOk pos n.size (.eval pos n) from ⟨le_rfl, le_rfl⟩) (wRangeStep_ok toks) _

private theorem wRangeStep_polyTime :
    ComputableInPolyTime (fun q : List WireTok × (List WRangeCmd × List ℕ) => wRangeStep q.1 q.2)
      (encProd (encList eWireTok) (encProd (encList eWRangeCmd) (encList encNat)))
      (encProd (encList eWRangeCmd) (encList encNat)) := by
  unfold wRangeStep
  unfold_matches
  repeat' (first
    | apply list_cases_polyTime
    | poly_cases eWRangeCmd_elim_polyTime
    | apply option_cases_polyTime
    | poly_cases eWireTok_elim_polyTime
    | polytime)

theorem wRangeRun_polyTime :
    ComputableInPolyTime (fun q : (List WireTok × ℕ) × ℕ => wRangeRun q.1.1 q.1.2 q.2)
      encWireRunPar encNat := by
  exact stackRun_polyTime eWireTok eWRangeCmd encNat 0 WRangeCmd.eval wRangeStep wRangeCmdOk
    (fun B v => v.size ≤ B) 2 6 5 id .self (fun _ _ => ⟨le_rfl, le_rfl⟩)
    length_eWRangeCmd_le (by intros; rw [length_encNat_eq_size]; omega) wRangeStep_ok
    (eWRangeCmd_eval_polyTime (fst _ _) (snd _ _)) wRangeStep_polyTime

@[local fun_prop]
private theorem wRangeRun_polyTime' {γ : Type} {encIn : γ ↪ List Bool}
    {toks : γ → List WireTok} {pos n : γ → ℕ}
    (ht : ComputableInPolyTime toks encIn (encList eWireTok))
    (hp : ComputableInPolyTime pos encIn encUnary)
    (hn : ComputableInPolyTime n encIn encNat) :
    ComputableInPolyTime (fun x => wRangeRun (toks x) (pos x) (n x)) encIn encNat :=
  wRangeRun_polyTime.comp ((ht.prod hp).prod hn)

private theorem wRangeStep_run (toks : List WireTok) (pos : ℕ) (f : WireExpr)
    (hsub : ∀ k < (wireToFlat f).length, toks[pos + k]? = (wireToFlat f)[k]?)
    (n : ℕ) (cs : List WRangeCmd) (vs : List ℕ) :
    ∃ steps ≤ 3 * (wireToFlat f).length,
      (wRangeStep toks)^[steps] (.eval pos n :: cs, vs) = (cs, f.rangeBound n :: vs) := by
  induction f generalizing pos n cs vs with
  | affine _ _ | table _ =>
    refine ⟨1, by simp [wireToFlat], ?_⟩
    simp [wRangeStep, sub_head hsub, WireExpr.rangeBound]
  | digits R hi lo ihHi ihLo =>
    have h0 := sub_head hsub
    obtain ⟨s1, hs1, hr1⟩ := ihHi (pos + 1) (sub_left hsub) n
      (.eval (pos + 1 + (wireToFlat hi).length) (max R n) :: .add :: cs) vs
    obtain ⟨s2, hs2, hr2⟩ := ihLo (pos + 1 + (wireToFlat hi).length) (sub_right hsub) (max R n)
      (.add :: cs) (hi.rangeBound n :: vs)
    refine ⟨1 + (s2 + (s1 + 1)), by simp [wireToFlat]; omega, ?_⟩
    simp only [Function.iterate_add_apply, Function.iterate_one, wRangeStep, h0]
    rw [hr1, hr2]
    simp [WireExpr.rangeBound]
  | cond R c lo hi ihLo ihHi =>
    have h0 := sub_head hsub
    obtain ⟨s1, hs1, hr1⟩ := ihLo (pos + 1) (sub_left hsub) n
      (.eval (pos + 1 + (wireToFlat lo).length) n :: .maxOp :: cs) vs
    obtain ⟨s2, hs2, hr2⟩ := ihHi (pos + 1 + (wireToFlat lo).length) (sub_right hsub) n
      (.maxOp :: cs) (lo.rangeBound n :: vs)
    refine ⟨1 + (s2 + (s1 + 1)), by simp [wireToFlat]; omega, ?_⟩
    simp only [Function.iterate_add_apply, Function.iterate_one, wRangeStep, h0]
    rw [hr1, hr2]
    simp [WireExpr.rangeBound]
  | comp f g ihF ihG =>
    have h0 := sub_head hsub
    obtain ⟨s1, hs1, hr1⟩ := ihG (pos + 1 + (wireToFlat f).length) (sub_right hsub) n
      (.apply (pos + 1) :: cs) vs
    obtain ⟨s2, hs2, hr2⟩ := ihF (pos + 1) (sub_left hsub) (g.rangeBound n) cs vs
    refine ⟨s2 + (1 + (s1 + 1)), by simp [wireToFlat]; omega, ?_⟩
    simp only [Function.iterate_add_apply, Function.iterate_one, wRangeStep, h0]
    rw [hr1]
    exact hr2

theorem wRangeRun_eq (toks : List WireTok) (pos : ℕ) (f : WireExpr)
    (hsub : ∀ k < (wireToFlat f).length, toks[pos + k]? = (wireToFlat f)[k]?)
    (hlen : (wireToFlat f).length ≤ toks.length) (n : ℕ) :
    wRangeRun toks pos n = f.rangeBound n := by
  obtain ⟨steps, hsteps, hrun⟩ := wRangeStep_run toks pos f hsub n [] []
  have hfin := iterate_add_of_fixed (wRangeStep toks) hrun rfl (by omega : steps ≤ 3 * toks.length)
  simp [wRangeRun, hfin]

theorem wireExpr_rangeBound_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → WireExpr} {n : γ → ℕ}
    (hf : ComputableInPolyTime f encIn eWireExpr)
    (hn : ComputableInPolyTime n encIn encNat) :
    ComputableInPolyTime (fun x => (f x).rangeBound (n x)) encIn encNat := by
  have h := wRangeRun_polyTime.comp (((wireToFlat_polyTime hf).prod (const 0)).prod hn)
  refine h.of_enc_eq fun x => ?_
  congr 1
  exact (wRangeRun_eq (wireToFlat (f x)) 0 (f x) (fun k _ => by simp) le_rfl (n x)).symm

/-! #### `WireExpr.inputImage` stack evaluator -/

/-- Control command for stack evaluation of `WireExpr.inputImage`. -/
inductive WImgCmd where
  | eval (pos m : ℕ)
  | shift (c : ℕ)
  | union
  deriving DecidableEq, Inhabited

enc_inductive eWImgCmd : WImgCmd where
  | eval : encUnary, encNat
  | shift : encNat
  | union

attribute [nolint defsWithUnderscore] eWImgCmd_toSum eWImgCmd_elim

attribute [local fun_prop] eWImgCmd_union_polyTime

/-- One stack-machine step for `WireExpr.inputImage`. -/
def wImgStep (toks : List WireTok) (lo hi : ℕ) (st : List WImgCmd × List (ℕ × ℕ)) :
    List WImgCmd × List (ℕ × ℕ) :=
  match st.1 with
  | [] => ([], st.2)
  | cmd :: cs =>
    match cmd with
    | .eval pos m =>
      match toks[pos]? with
      | none => (cs, (if hi ≤ lo then (0, 0) else (0, m)) :: st.2)
      | some tok =>
        match tok with
        | .affine a b =>
          (cs, (if hi ≤ lo then (0, 0)
            else if a = 0 then (if lo ≤ b ∧ b < hi then (0, m) else (0, 0))
            else if hi ≤ b then (0, 0)
            else ((lo - b) / a, min m ((hi - b + a - 1) / a))) :: st.2)
        | .digits R hiSz =>
          match toks[pos + 1]? with
          | none => (cs, (if hi ≤ lo then (0, 0) else (0, m)) :: st.2)
          | some tok1 =>
            match tok1 with
            | .affine a b =>
              (cs, (if hi ≤ lo then (0, 0)
                else if R = 0 ∨ a = 0 then (0, m)
                else if hi ≤ b then (0, 0)
                else
                  ((lo - (b + wRangeRun toks (pos + 1 + hiSz) R)) / a * R,
                    min m ((hi - b + a - 1) / a * R))) :: st.2)
            | .digits _ _ => (cs, (if hi ≤ lo then (0, 0) else (0, m)) :: st.2)
            | .cond _ _ _ => (cs, (if hi ≤ lo then (0, 0) else (0, m)) :: st.2)
            | .comp _ => (cs, (if hi ≤ lo then (0, 0) else (0, m)) :: st.2)
            | .table _ => (cs, (if hi ≤ lo then (0, 0) else (0, m)) :: st.2)
        | .cond R c loSz =>
          if R = 0 then
            (.eval (pos + 1) (min c m) :: .eval (pos + 1 + loSz) (m - c) :: .shift c ::
              .union :: cs, st.2)
          else (cs, (if hi ≤ lo then (0, 0) else (0, m)) :: st.2)
        | .comp _ => (cs, (if hi ≤ lo then (0, 0) else (0, m)) :: st.2)
        | .table _ => (cs, (if hi ≤ lo then (0, 0) else (0, m)) :: st.2)
    | .shift c =>
      match st.2 with
      | [] => (cs, [])
      | r :: vs => (cs, shiftInterval c r :: vs)
    | .union =>
      match st.2 with
      | [] => (cs, [])
      | r2 :: vs1 =>
        match vs1 with
        | [] => (cs, [r2])
        | r1 :: vs => (cs, intervalUnion r1 r2 :: vs)

/-- Stack-machine evaluation of `WireExpr.inputImage` on flattened tokens starting at `pos`. -/
def wImgRun (toks : List WireTok) (pos m lo hi : ℕ) : ℕ × ℕ :=
  (((wImgStep toks lo hi)^[3 * toks.length] ([.eval pos m], [])).2).headD (0, 0)

private def wImgCmdOk (P B : ℕ) : WImgCmd → Prop
  | .eval pos m => pos ≤ P ∧ m.size ≤ B
  | .shift c => c.size ≤ B
  | .union => True

private theorem length_eWImgCmd_le {P B : ℕ} {c : WImgCmd} (hc : wImgCmdOk P B c) :
    (eWImgCmd c).length ≤ 2 * P + B + 5 := by
  cases c <;>
    enc_len [wImgCmdOk, eWImgCmd_apply, eWImgCmd_toSum, encUnit_apply,
      length_encNat_eq_size] at hc ⊢

/-- Shifting a nonempty interval adds at most one bit to the larger operand width.
Empty intervals are sent to zero. -/
theorem size_shiftInterval_le (c : ℕ) (r : ℕ × ℕ) :
    (shiftInterval c r).1.size ≤ max c.size r.1.size + 1 ∧
    (shiftInterval c r).2.size ≤ max c.size r.2.size + 1 := by
  unfold shiftInterval
  split
  · simp
  · exact ⟨size_add_le_max _ _, size_add_le_max _ _⟩

/-- Each endpoint of the enclosing interval fits in the larger of the two
corresponding input widths, including when one input is empty. -/
theorem size_intervalUnion_le (a b : ℕ × ℕ) :
    (intervalUnion a b).1.size ≤ max a.1.size b.1.size ∧
    (intervalUnion a b).2.size ≤ max a.2.size b.2.size := by
  unfold intervalUnion
  split_ifs
  · exact ⟨le_max_right _ _, le_max_right _ _⟩
  · exact ⟨le_max_left _ _, le_max_left _ _⟩
  · exact ⟨(Nat.size_le_size (min_le_left _ _)).trans (le_max_left _ _),
      (Monotone.map_max (f := Nat.size) fun _ _ => Nat.size_le_size).le⟩

private def wImgStateOk (C V P B : ℕ) (st : List WImgCmd × List (ℕ × ℕ)) : Prop :=
  StackBounds C V (wImgCmdOk P B) (fun r => r.1.size ≤ B ∧ r.2.size ≤ B) st

private theorem wImgStep_ok (toks : List WireTok) (lo hi : ℕ) {C V P B : ℕ}
    {st : List WImgCmd × List (ℕ × ℕ)} (h : wImgStateOk C V P B st) :
    let M := (encList eWireTok toks).length + lo.size + hi.size + 6
    wImgStateOk (C + 3) (V + 1) (P + M) (B + M) (wImgStep toks lo hi st) := by
  dsimp only
  set M := (encList eWireTok toks).length + lo.size + hi.size + 6
  refine StackBounds.step (step := wImgStep toks lo hi) h (Nat.le_add_right ..) ?_
    (fun _ h => ⟨h.1.trans (Nat.le_add_right ..), h.2.trans (Nat.le_add_right ..)⟩)
    (fun _ => rfl) ?_
  · intro c hc; cases c <;> simp only [wImgCmdOk] at hc ⊢ <;> omega
  · intro cmd rest vs hcmd hC hV hrest hvs hvs' _ push
    cases cmd with
    | eval pos m =>
      simp only [wImgCmdOk] at hcmd
      simp only [wImgStep]
      have htriv := push (if hi ≤ lo then (0, 0) else (0, m))
        (by split <;> simp only [Nat.size_zero] <;> omega)
      cases htok : toks[pos]? with
      | none => exact htriv
      | some tok =>
        have htb := wireTokBits_mem_le (List.mem_of_getElem? htok)
        cases tok with
        | affine a b =>
          dsimp only; apply push
          split_ifs <;> first
          | exact ⟨by simp only [Nat.size_zero]; omega, by simp only [Nat.size_zero]; omega⟩
          | exact ⟨((size_div_le _ _).trans (size_sub_le _ _)).trans (by omega),
              (size_min_le_left _ _).trans (by omega)⟩
        | digits R hiSz =>
          simp only [wireTokBits] at htb; dsimp only
          cases htok1 : toks[pos + 1]? with
          | none => exact htriv
          | some tok1 =>
            cases tok1 with
            | affine a b =>
              dsimp only; apply push
              split_ifs <;> first
              | exact ⟨by simp only [Nat.size_zero]; omega, by simp only [Nat.size_zero]; omega⟩
              | (have := (size_div_le (lo - (b + wRangeRun toks (pos + 1 + hiSz) R)) a).trans
                   (size_sub_le lo _)
                 have := size_mul_le ((lo - (b + wRangeRun toks (pos + 1 + hiSz) R)) / a) R
                 exact ⟨by dsimp only; omega, (size_min_le_left _ _).trans (by omega)⟩)
            | _ => exact htriv
        | cond R c loSz =>
          simp only [wireTokBits] at htb; dsimp only
          split
          · have := size_min_le_right c m; have := size_sub_le m c
            refine StackBounds.pushCmds (cmds := [_, _, _, _]) hC (by simp) hV ?_ hrest hvs'
            simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
              and_true, wImgCmdOk]
            exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, by omega⟩
          · exact htriv
        | comp _ | table _ => exact htriv
    | shift c =>
      simp only [wImgCmdOk] at hcmd
      exact StackBounds.unVal (shiftInterval c) (fun l => wImgStep toks lo hi (.shift c :: rest, l))
        hC (Nat.le_add_right ..) hV hrest hvs hvs'
        fun r hr => by have := size_shiftInterval_le c r; exact ⟨by omega, by omega⟩
    | union =>
      exact StackBounds.binVal intervalUnion (fun l => wImgStep toks lo hi (.union :: rest, l))
        hC (Nat.le_add_right ..) hV hrest hvs hvs'
        fun a b ha hb => by have := size_intervalUnion_le a b; exact ⟨by omega, by omega⟩

private theorem wImgStep_polyTime :
    ComputableInPolyTime
      (fun q : (List WireTok × (ℕ × ℕ)) × (List WImgCmd × List (ℕ × ℕ)) =>
        wImgStep q.1.1 q.1.2.1 q.1.2.2 q.2)
      (encProd (encProd (encList eWireTok) (encProd encNat encNat))
        (encProd (encList eWImgCmd) (encList (encProd encNat encNat))))
      (encProd (encList eWImgCmd) (encList (encProd encNat encNat))) := by
  unfold wImgStep
  unfold_matches
  repeat' (first
    | apply list_cases_polyTime
    | poly_cases eWImgCmd_elim_polyTime
    | apply option_cases_polyTime
    | poly_cases eWireTok_elim_polyTime
    | polytime)

theorem wImgRun_polyTime :
    ComputableInPolyTime
      (fun q : ((List WireTok × ℕ) × ℕ) × (ℕ × ℕ) =>
        wImgRun q.1.1.1 q.1.1.2 q.1.2 q.2.1 q.2.2)
      (encProd encWireRunPar (encProd encNat encNat))
      (encProd encNat encNat) := by
  let encProdN := encProd encNat encNat
  let encQ := encProd (encProd (encProd (encList eWireTok) encUnary) encNat) encProdN
  poly_fields ⟨⟨⟨htoks, hpos⟩, hm⟩, hlo, hhi⟩ from encQ
  have hsteps := unary_mul.comp ((const 3).prod ((length_list eWireTok).comp htoks))
  have hL := ((htoks.polyBounded_length.add (polyBounded_natSize hlo)).add
    (polyBounded_natSize hhi)).add (.const 6)
  refine boundedStackRun_polyTime (fun p : List WireTok × ℕ × ℕ => wImgStep p.1 p.2.1 p.2.2)
    (htoks.prod (snd _ _)) hsteps (eWImgCmd_eval_polyTime hpos hm) wImgStep_polyTime
    (fun _ => wImgCmdOk)
    (fun B v => v.1.size ≤ B ∧ v.2.size ≤ B) (0, 0) 3 1
    hpos.polyBounded (polyBounded_natSize hm) hL hL (.const 5)
    (fun _ => ⟨le_rfl, le_rfl⟩) ?_ intervalValueLength (fun q => wImgStep_ok q.1.1.1 q.2.1 q.2.2)
  intro _ P B c hc
  simpa only [one_mul] using length_eWImgCmd_le hc

private theorem wImgStep_run (toks : List WireTok) (pos : ℕ) (f : WireExpr)
    (hsub : ∀ k < (wireToFlat f).length, toks[pos + k]? = (wireToFlat f)[k]?)
    (hlen : (wireToFlat f).length ≤ toks.length) (m lo hi : ℕ)
    (cs : List WImgCmd) (vs : List (ℕ × ℕ)) :
    ∃ steps ≤ 3 * (wireToFlat f).length,
      (wImgStep toks lo hi)^[steps] (.eval pos m :: cs, vs) = (cs, f.inputImage m lo hi :: vs) := by
  induction f generalizing pos m cs vs with
  | affine _ _ | table _ =>
    refine ⟨1, by simp [wireToFlat], ?_⟩
    simp [wImgStep, sub_head hsub, WireExpr.inputImage]
  | comp f g _ _ =>
    refine ⟨1, by simp [wireToFlat]; omega, ?_⟩
    simp [wImgStep, sub_head hsub, WireExpr.inputImage]
  | digits R hiE loE _ _ =>
    refine ⟨1, by simp [wireToFlat]; omega, ?_⟩
    have h0 := sub_head hsub
    have h1 := sub_left hsub 0 (wireToFlat_pos hiE)
    simp only [Nat.add_zero] at h1
    cases hiE with
    | affine a b =>
      simp only [wireToFlat, List.getElem?_cons_zero] at h1
      have hloSub := sub_right hsub
      have hloLen : (wireToFlat loE).length ≤ toks.length := by
        simp only [wireToFlat, List.length_cons, List.length_append] at hlen; omega
      have hrb := wRangeRun_eq toks (pos + 1 + (wireToFlat (WireExpr.affine a b)).length) loE
        hloSub hloLen R
      simp only [Function.iterate_one, wImgStep, h0, h1, hrb, WireExpr.inputImage]
    | digits _ _ _ | cond _ _ _ _ | comp _ _ | table _ =>
      simp only [wireToFlat, List.getElem?_cons_zero] at h1
      simp [wImgStep, h0, h1, WireExpr.inputImage]
  | cond R c loE hiE ihLo ihHi =>
    have h0 := sub_head hsub
    cases R with
    | zero =>
      simp only [wireToFlat, List.length_cons, List.length_append] at hlen
      obtain ⟨s1, hs1, hr1⟩ := ihLo (pos + 1) (sub_left hsub) (by omega) (min c m)
        (.eval (pos + 1 + (wireToFlat loE).length) (m - c) :: .shift c :: .union :: cs) vs
      obtain ⟨s2, hs2, hr2⟩ := ihHi (pos + 1 + (wireToFlat loE).length) (sub_right hsub) (by omega)
        (m - c) (.shift c :: .union :: cs) (loE.inputImage (min c m) lo hi :: vs)
      refine ⟨1 + (1 + (s2 + (s1 + 1))), by simp [wireToFlat]; omega, ?_⟩
      simp only [Function.iterate_add_apply, Function.iterate_one, wImgStep, h0, ↓reduceIte]
      rw [hr1, hr2]
      simp [WireExpr.inputImage]
    | succ R =>
      refine ⟨1, by simp [wireToFlat]; omega, ?_⟩
      simp [wImgStep, h0, WireExpr.inputImage]

theorem wImgRun_eq (toks : List WireTok) (pos : ℕ) (f : WireExpr)
    (hsub : ∀ k < (wireToFlat f).length, toks[pos + k]? = (wireToFlat f)[k]?)
    (hlen : (wireToFlat f).length ≤ toks.length) (m lo hi : ℕ) :
    wImgRun toks pos m lo hi = f.inputImage m lo hi := by
  obtain ⟨steps, hsteps, hrun⟩ := wImgStep_run toks pos f hsub hlen m lo hi [] []
  have hfin := iterate_add_of_fixed (wImgStep toks lo hi) hrun rfl
    (by omega : steps ≤ 3 * toks.length)
  simp [wImgRun, hfin]

theorem wireExpr_inputImage_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → WireExpr} {m lo hi : γ → ℕ}
    (hf : ComputableInPolyTime f encIn eWireExpr)
    (hm : ComputableInPolyTime m encIn encNat)
    (hlo : ComputableInPolyTime lo encIn encNat)
    (hhi : ComputableInPolyTime hi encIn encNat) :
    ComputableInPolyTime (fun x => (f x).inputImage (m x) (lo x) (hi x))
      encIn (encProd encNat encNat) := by
  have h := wImgRun_polyTime.comp
    ((((wireToFlat_polyTime hf).prod (const 0)).prod hm).prod (hlo.prod hhi))
  refine h.of_enc_eq fun x => ?_
  congr 1
  exact (wImgRun_eq (wireToFlat (f x)) 0 (f x) (fun k _ => by simp) le_rfl (m x) (lo x) (hi x)).symm

/-! #### `WireExpr.candsBounded` and `WireExpr.preimagesBounded` -/

/-- Control command for capped stack enumeration of `WireExpr.cands`. -/
inductive WCandCmd where
  | cands (pos y n : ℕ)
  | mapMulAdd (R s : ℕ)
  | mapAdd (c : ℕ)
  | append
  | flatMap (pos n : ℕ)
  deriving DecidableEq, Inhabited

enc_inductive eWCandCmd : WCandCmd where
  | cands : encUnary, encNat, encNat
  | mapMulAdd : encNat, encNat
  | mapAdd : encNat
  | append
  | flatMap : encUnary, encNat

attribute [nolint defsWithUnderscore] eWCandCmd_toSum eWCandCmd_elim

attribute [local fun_prop] eWCandCmd_append_polyTime

/-- One stack-machine step for capped `WireExpr.cands`. -/
def wCandStep (toks : List WireTok) (cap : ℕ) (st : List WCandCmd × List (List ℕ)) :
    List WCandCmd × List (List ℕ) :=
  match st.1 with
  | [] => ([], st.2)
  | cmd :: cs =>
    match cmd with
    | .cands pos y n =>
      match toks[pos]? with
      | none => (cs, [] :: st.2)
      | some tok =>
        match tok with
        | .affine a b =>
          (cs, (if a = 0 then []
            else if b ≤ y ∧ (y - b) % a = 0 then [(y - b) / a].take cap
            else []) :: st.2)
        | .table l =>
          (cs, (((List.range l.length).filter (fun i => l.getD i i == y) ++ [y]).take cap) :: st.2)
        | .digits R hiSz =>
          if R = 0 then
            (.cands (pos + 1 + hiSz) (y - wEvalRun toks (pos + 1) 0) n :: cs, st.2)
          else if cap < R then (cs, [] :: st.2)
          else
            (((List.range (min cap R)).flatMap fun s =>
              [.cands (pos + 1) (y - wEvalRun toks (pos + 1 + hiSz) s) n,
                .mapMulAdd R s, .append]) ++ cs, [] :: st.2)
        | .cond _ c loSz =>
          (.cands (pos + 1) y n :: .cands (pos + 1 + loSz) y n :: .mapAdd c :: .append :: cs, st.2)
        | .comp fSz =>
          (.cands (pos + 1) y (wRangeRun toks (pos + 1 + fSz) n) ::
            .flatMap (pos + 1 + fSz) n :: cs, st.2)
    | .mapMulAdd R s =>
      match st.2 with
      | [] => (cs, [])
      | xs :: vs => (cs, (xs.map (· * R + s)).take cap :: vs)
    | .mapAdd c =>
      match st.2 with
      | [] => (cs, [])
      | xs :: vs => (cs, (xs.map (· + c)).take cap :: vs)
    | .append =>
      match st.2 with
      | [] => (cs, [])
      | r :: vs1 =>
        match vs1 with
        | [] => (cs, [r])
        | l :: vs => (cs, (l ++ r).take cap :: vs)
    | .flatMap pos n =>
      match st.2 with
      | [] => (cs, [])
      | zs :: vs =>
        (((zs.take cap).flatMap fun z => [.cands pos z n, .append]) ++ cs, [] :: vs)

/-- Capped stack enumeration of candidate preimages for flattened `WireExpr` tokens. -/
def wCandRun (toks : List WireTok) (pos cap y n : ℕ) : List ℕ :=
  (((wCandStep toks cap)^[4 * toks.length * (cap + 1)] ([.cands pos y n], [])).2).headD []

/-- Capped candidate preimages of `WireExpr` (equals `f.cands y n` when
`f.Nondeg ∧ f.fanout ≤ cap`). -/
def wireCandsBounded (f : WireExpr) (cap y n : ℕ) : List ℕ :=
  wCandRun (wireToFlat f) 0 cap y n

/-- Capped exact preimages of `WireExpr` (equals `f.preimages y n` when
`f.Nondeg ∧ f.fanout ≤ cap`). -/
def wirePreimagesBounded (f : WireExpr) (cap y n : ℕ) : List ℕ :=
  ((wireCandsBounded f cap y n).filter fun j => decide (j < n ∧ f.eval j = y)).dedup

-- Candidate widths depend on y. The larger growth of the range parameter n
-- only matters for the state encoding, so keep these two bounds separate.
private def wCandCmdBound (L cap P Y N : ℕ) : WCandCmd → Prop
  | .cands pos y n => pos ≤ P ∧ y.size ≤ Y ∧ n.size ≤ N
  | .mapMulAdd R s => R.size ≤ L ∧ s.size ≤ cap
  | .mapAdd c => c.size ≤ L
  | .append => True
  | .flatMap pos n => pos ≤ P ∧ n.size ≤ N

private theorem length_eWCandCmd_le {L cap P Y N : ℕ} {c : WCandCmd}
    (hc : wCandCmdBound L cap P Y N c) :
    (eWCandCmd c).length ≤ 2 * P + 2 * Y + N + (2 * L + cap + 8) := by
  cases c <;>
    enc_len [wCandCmdBound, eWCandCmd_apply, eWCandCmd_toSum, encUnit_apply,
      length_encNat_eq_size] at hc ⊢

private def wCandBound (L cap C V P Y N : ℕ) (st : List WCandCmd × List (List ℕ)) : Prop :=
  StackBounds C V (wCandCmdBound L cap P Y N) (fun xs => xs.length ≤ cap ∧ ∀ v ∈ xs, v.size ≤ Y) st

private theorem wCandBound.step (toks : List WireTok) (cap : ℕ) {C V P Y N : ℕ}
    {st : List WCandCmd × List (List ℕ)}
    (h : wCandBound ((encList eWireTok toks).length + 6) cap C V P Y N st) :
    let L := (encList eWireTok toks).length + 6
    let My := L + cap + 4
    let Mn := 3 * L * L + cap + 4
    wCandBound L cap (C + (3 * cap + 3)) (V + 1) (P + L) (Y + My) (N + Mn)
      (wCandStep toks cap st) := by
  dsimp only
  set L := (encList eWireTok toks).length + 6
  set My := L + cap + 4
  set Mn := 3 * L * L + cap + 4
  have hlenToks : toks.length ≤ L := (list_length_le_encList eWireTok toks).trans (by omega)
  refine StackBounds.step (step := wCandStep toks cap) h (Nat.le_add_right ..) ?_
    (fun _ h => ⟨h.1, fun v hv => (h.2 v hv).trans (Nat.le_add_right ..)⟩) (fun _ => rfl) ?_
  · intro c hc; cases c <;> simp only [wCandCmdBound] at hc ⊢ <;> omega
  · intro cmd rest vs hcmd hC hV hrest hvs hvs' pop push
    have mapTop (cmd0 : WCandCmd) (f : ℕ → ℕ)
        (hf : ∀ u : ℕ, u.size ≤ Y → (f u).size ≤ Y + My)
        (hstep : ∀ l, wCandStep toks cap (cmd0 :: rest, l) =
          List.casesOn l (rest, []) fun xs l' => (rest, (xs.map f).take cap :: l')) :
        wCandBound L cap (C + (3 * cap + 3)) (V + 1) (P + L) (Y + My) (N + Mn)
          (wCandStep toks cap (cmd0 :: rest, vs)) :=
      StackBounds.unVal (fun xs => (xs.map f).take cap)
        (fun l => wCandStep toks cap (cmd0 :: rest, l)) hC (Nat.le_add_right ..) hV
        hrest hvs hvs'
        (fun xs hxs => ⟨by simp, fun v hv => by
          obtain ⟨u, hu, rfl⟩ := List.mem_map.mp (List.mem_of_mem_take hv)
          exact hf u (hxs.2 u hu)⟩) hstep
    cases cmd with
    | cands pos y n =>
      simp only [wCandCmdBound] at hcmd
      simp only [wCandStep]
      cases htok : toks[pos]? with
      | none => exact push [] (by simp)
      | some tok =>
        have htb := wireTokBits_mem_le (List.mem_of_getElem? htok)
        cases tok with
        | affine a b =>
          dsimp only; split_ifs
          · exact push [] (by simp)
          · refine push _ ⟨by simp, fun v hv => ?_⟩
            obtain rfl := List.mem_singleton.mp (List.mem_of_mem_take hv)
            exact ((size_div_le _ _).trans (size_sub_le _ _)).trans (by omega)
          · exact push [] (by simp)
        | table l =>
          simp only [wireTokBits] at htb
          refine push _ ⟨by simp, fun v hv => ?_⟩
          have hv' := List.mem_of_mem_take hv
          simp only [List.mem_append, List.mem_filter, List.mem_range, List.mem_singleton] at hv'
          rcases hv' with ⟨hlt, _⟩ | rfl
          · exact (Nat.size_le_self v).trans (by omega)
          · omega
        | digits R hiSz =>
          simp only [wireTokBits] at htb; dsimp only
          split_ifs
          · have := size_sub_le y (wEvalRun toks (pos + 1) 0)
            refine StackBounds.pushCmds (cmds := [_]) hC (by simp) hV ?_ hrest hvs'
            simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
              and_true, wCandCmdBound]
            exact ⟨by omega, by omega, by omega⟩
          · exact push [] (by simp)
          · refine ⟨?_, by simp only [List.length_cons]; omega,
              List.forall_mem_append.mpr ⟨?_, hrest⟩, List.forall_mem_cons.mpr ⟨by simp, hvs'⟩⟩
            · simp only [List.length_append, List.length_flatMap, List.length_cons,
                List.length_nil, List.map_const', List.sum_replicate, smul_eq_mul,
                List.length_range]; omega
            · intro cm hcm
              obtain ⟨s, hs, hcm⟩ := List.mem_flatMap.mp hcm
              have := List.mem_range.mp hs; have := Nat.size_le_self s
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hcm
              rcases hcm with rfl | rfl | rfl
              · exact ⟨by omega, (size_sub_le _ _).trans (by omega), by omega⟩
              · exact ⟨by omega, by omega⟩
              · trivial
        | cond _ c loSz =>
          simp only [wireTokBits] at htb
          refine StackBounds.pushCmds (cmds := [_, _, _, _]) hC (by simp) hV ?_ hrest hvs'
          simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true,
            wCandCmdBound]
          exact ⟨⟨by omega, by omega, by omega⟩, ⟨by omega, by omega, by omega⟩, by omega⟩
        | comp fSz =>
          simp only [wireTokBits] at htb
          have hrb : (wRangeRun toks (pos + 1 + fSz) n).size ≤ n.size + 3 * toks.length * L :=
            wRangeRun_size_le toks (pos + 1 + fSz) n
          have hmul : 3 * toks.length * L ≤ 3 * L * L :=
            Nat.mul_le_mul_right L (Nat.mul_le_mul_left 3 hlenToks)
          refine StackBounds.pushCmds (cmds := [_, _]) hC (by simp) hV ?_ hrest hvs'
          simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true,
            wCandCmdBound]
          exact ⟨⟨by omega, by omega, by omega⟩, ⟨by omega, by omega⟩⟩
    | mapMulAdd R s =>
      simp only [wCandCmdBound] at hcmd
      exact mapTop (.mapMulAdd R s) (· * R + s) (fun u hu => by
        have := size_mul_le u R; exact (size_add_le_max (u * R) s).trans (by omega))
        (by rintro (_ | _) <;> rfl)
    | mapAdd c =>
      simp only [wCandCmdBound] at hcmd
      exact mapTop (.mapAdd c) (· + c) (fun u hu => (size_add_le_max u c).trans (by omega))
        (by rintro (_ | _) <;> rfl)
    | append =>
      exact StackBounds.binVal (fun l r => (l ++ r).take cap)
        (fun l => wCandStep toks cap (.append :: rest, l)) hC (Nat.le_add_right ..) hV
        hrest hvs hvs' fun l r hl hr => ⟨by simp, fun v hv =>
          ((List.mem_append.mp (List.mem_of_mem_take hv)).elim (hl.2 v) (hr.2 v)).trans
            (Nat.le_add_right ..)⟩
    | flatMap pos n =>
      simp only [wCandCmdBound] at hcmd
      cases vs with
      | nil => exact pop
      | cons zs vs' =>
        rw [List.length_cons] at hV; simp only [wCandStep]
        refine ⟨?_, by simp only [List.length_cons]; omega,
          List.forall_mem_append.mpr ⟨?_, hrest⟩,
          List.forall_mem_cons.mpr ⟨by simp, (List.forall_mem_cons.mp hvs').2⟩⟩
        · simp only [List.length_append, List.length_flatMap, List.length_cons, List.length_nil,
            List.map_const', List.sum_replicate, smul_eq_mul, List.length_take]; omega
        · intro cm hcm
          obtain ⟨z, hz, hcm⟩ := List.mem_flatMap.mp hcm
          have := (hvs zs List.mem_cons_self).2 z (List.mem_of_mem_take hz)
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hcm
          rcases hcm with rfl | rfl
          · exact ⟨by omega, by omega, by omega⟩
          · trivial

private theorem wCandStep_polyTime :
    ComputableInPolyTime
      (fun q : (List WireTok × ℕ) × (List WCandCmd × List (List ℕ)) => wCandStep q.1.1 q.1.2 q.2)
      (encProd (encProd (encList eWireTok) encUnary)
        (encProd (encList eWCandCmd) (encList (encList encNat))))
      (encProd (encList eWCandCmd) (encList (encList encNat))) := by
  unfold wCandStep
  unfold_matches
  repeat' (first
    | apply list_cases_polyTime
    | poly_cases eWCandCmd_elim_polyTime
    | apply option_cases_polyTime
    | poly_cases eWireTok_elim_polyTime
    | polytime
    | apply prod
    | apply cons'
    | apply listTakeWithInput
    | apply append'
    | apply filterWithInput (encA := encNat)
    | exact range_binary' (length_list' (by polytime)))

/-- A capped candidate machine tracks three widths. Only the target width `Y`
contributes to the returned values. The range width `N` can grow faster, and
is needed to bound the internal command encoding. -/
theorem candidateStack_spec {α Par Cmd : Type} {encIn : α ↪ List Bool}
    {encPar : Par ↪ List Bool} {encCmd : Cmd ↪ List Bool}
    {par : α → Par} {steps : α → ℕ} {start : α → Cmd}
    (step : Par → List Cmd × List (List ℕ) → List Cmd × List (List ℕ))
    (hpar : ComputableInPolyTime par encIn encPar)
    (hsteps : ComputableInPolyTime steps encIn encUnary)
    (hstart : ComputableInPolyTime start encIn encCmd)
    (advance : ComputableInPolyTime (fun q : Par × List Cmd × List (List ℕ) => step q.1 q.2)
      (encProd encPar (encProd (encList encCmd) (encList (encList encNat))))
      (encProd (encList encCmd) (encList (encList encNat))))
    (cmd : α → ℕ → ℕ → ℕ → Cmd → Prop)
    {p y n cap L My Mn growth extra : α → ℕ}
    (hp : PolyBounded (fun q => (encIn q).length) p)
    (hy : PolyBounded (fun q => (encIn q).length) y)
    (hn : PolyBounded (fun q => (encIn q).length) n)
    (hcap : PolyBounded (fun q => (encIn q).length) cap)
    (hL : PolyBounded (fun q => (encIn q).length) L)
    (hMy : PolyBounded (fun q => (encIn q).length) My)
    (hMn : PolyBounded (fun q => (encIn q).length) Mn)
    (hg : PolyBounded (fun q => (encIn q).length) growth)
    (he : PolyBounded (fun q => (encIn q).length) extra)
    (init : ∀ q, cmd q (p q) (y q) (n q) (start q))
    (length : ∀ q {P Y N c}, cmd q P Y N c → (encCmd c).length ≤ 2 * P + 2 * Y + N + extra q)
    (preserve : ∀ q {C V P Y N st},
      StackBounds C V (cmd q P Y N)
        (fun xs : List ℕ => xs.length ≤ cap q ∧ ∀ v ∈ xs, v.size ≤ Y) st →
      StackBounds (C + growth q) (V + 1) (cmd q (P + L q) (Y + My q) (N + Mn q))
        (fun xs => xs.length ≤ cap q ∧ ∀ v ∈ xs, v.size ≤ Y + My q) (step (par q) st)) :
    let result := fun q => (((step (par q))^[steps q] ([start q], [])).2).headD []
    ComputableInPolyTime result encIn (encList encNat) ∧
      ∀ q, (result q).length ≤ cap q ∧ ∀ v ∈ result q, v.size ≤ y q + steps q * My q := by
  let encLN := encList encNat
  have hinit := (cons' hstart (const [])).prod (const (encOut := encList encLN) [])
  have hT := hsteps.polyBounded
  have hP := hp.add (hT.mul hL)
  have hY := hy.add (hT.mul hMy)
  have hN := hn.add (hT.mul hMn)
  have hiter := iterateWith_spec (step := step) hpar hsteps hinit advance
    (fun q s st =>
      let Y := y q + s * My q
      StackBounds (1 + s * growth q) s (cmd q (p q + s * L q) Y (n q + s * Mn q))
        (fun xs => xs.length ≤ cap q ∧ ∀ v ∈ xs, v.size ≤ Y) st)
    (fun q => by simp [StackBounds, init])
    (fun q s st _ hok => by
      dsimp only at hok ⊢
      simpa only [Nat.succ_mul, Nat.add_assoc] using preserve q hok)
    (polyBounded_encStacks (.add (.const 1) (hT.mul hg)) hT
      (.add (.add (.add (.mul (.const 2) hP) (.mul (.const 2) hY)) hN) he)
      (hcap.mul (.add (.mul (.const 2) hY) (.const 1))))
    (fun q s st hs hok => by
      dsimp only at hok ⊢
      have hpos := Nat.add_le_add_left (Nat.mul_le_mul_right (L q) hs) (p q)
      have hval := Nat.add_le_add_left (Nat.mul_le_mul_right (My q) hs) (y q)
      have hlast := Nat.add_le_add_left (Nat.mul_le_mul_right (Mn q) hs) (n q)
      have hC := hok.1.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hs) 1)
      refine length_encStacks_le encCmd encLN st hC (hok.2.1.trans hs) ?_ ?_
      · exact fun c hc => (length q (hok.2.2.1 c hc)).trans (by omega)
      · intro xs hxs
        obtain ⟨hlen, hmem⟩ := hok.2.2.2 xs hxs
        have hl := length_encList_le_of_forall encNat xs (y q + steps q * My q)
          (fun v hv => by rw [length_encNat_eq_size]; exact (hmem v hv).trans hval)
        exact hl.trans (Nat.mul_le_mul_right _ hlen))
  refine ⟨(headD (encA := encLN) (encL := encList encLN) []).comp (snd' hiter.1), ?_⟩
  intro q
  dsimp only
  cases h : ((step (par q))^[steps q] ([start q], [])).2 with
  | nil => simp
  | cons xs vs => exact (hiter.2 q).2.2.2 xs (by simp [h])

private theorem wCandRun_spec :
    ComputableInPolyTime
      (fun q : ((List WireTok × ℕ) × ℕ) × (ℕ × ℕ) =>
        wCandRun q.1.1.1 q.1.1.2 q.1.2 q.2.1 q.2.2)
      (encProd (encProd (encProd (encList eWireTok) encUnary) encUnary) (encProd encNat encNat))
      (encList encNat) ∧
      ∀ toks pos cap y n,
        let L := (encList eWireTok toks).length + 6
        let xs := wCandRun toks pos cap y n
        xs.length ≤ cap ∧ ∀ v ∈ xs,
          v.size ≤ y.size + 4 * toks.length * (cap + 1) * (L + cap + 4) := by
  let encQ := encProd (encProd (encProd (encList eWireTok) encUnary) encUnary)
    (encProd encNat encNat)
  poly_fields ⟨⟨⟨htoks, hpos⟩, hcap⟩, hy, hn⟩ from encQ
  have hlen := (length_list eWireTok).comp htoks
  have hsteps := unary_mul.comp
    ((unary_mul.comp ((const 4).prod hlen)).prod (unary_add' hcap (const 1)))
  have hL := htoks.polyBounded_length.add (.const 6)
  have hK := hcap.polyBounded
  have hspec := candidateStack_spec (fun p : List WireTok × ℕ => wCandStep p.1 p.2)
    (htoks.prod hcap) hsteps (eWCandCmd_cands_polyTime hpos hy hn) wCandStep_polyTime
    (fun q => wCandCmdBound ((encList eWireTok q.1.1.1).length + 6) q.1.2)
    hpos.polyBounded (polyBounded_natSize hy) (polyBounded_natSize hn) hK hL
    (by growth_poly) (by growth_poly) (by growth_poly) (by growth_poly)
    (fun _ => ⟨le_rfl, le_rfl, le_rfl⟩)
    (fun _ => length_eWCandCmd_le) (fun q => wCandBound.step q.1.1.1 q.1.2)
  exact ⟨hspec.1, fun toks pos cap y n => hspec.2 (((toks, pos), cap), y, n)⟩

theorem wCandRun_polyTime :
    ComputableInPolyTime
      (fun q : ((List WireTok × ℕ) × ℕ) × (ℕ × ℕ) =>
        wCandRun q.1.1.1 q.1.1.2 q.1.2 q.2.1 q.2.2)
      (encProd (encProd (encProd (encList eWireTok) encUnary) encUnary) (encProd encNat encNat))
      (encList encNat) :=
  wCandRun_spec.1

theorem wireFanout_pos (f : WireExpr) : 1 ≤ f.fanout := by
  induction f with
  | affine _ _ => simp [WireExpr.fanout]
  | table _ => simp [WireExpr.fanout]
  | digits R hi lo ihHi ihLo =>
    simp only [WireExpr.fanout]
    split_ifs with hR
    · exact ihLo
    · exact Nat.mul_pos (Nat.pos_of_ne_zero hR) ihHi
  | cond _ _ lo hi ihLo ihHi => simp only [WireExpr.fanout]; omega
  | comp f g ihF ihG => exact Nat.mul_pos ihF ihG

/-- Run a `flatMap` of command sequences accumulating a capped list on top of the value stack. -/
theorem stackRun_flatMap {Cmd α : Type*} {β : Type}
    (step : List Cmd × List (List β) → List Cmd × List (List β)) (cap : ℕ)
    (xs : List α) (mkCmd : α → List Cmd) (val : α → List β) (cost : ℕ)
    (hstep : ∀ a ∈ xs, ∀ (cs : List Cmd) (acc : List β) (vs : List (List β)),
      (acc ++ val a).length ≤ cap →
      ∃ s ≤ cost, step^[s] (mkCmd a ++ cs, acc :: vs) = (cs, (acc ++ val a) :: vs)) :
    ∀ (cs : List Cmd) (acc : List β) (vs : List (List β)),
      (acc ++ xs.flatMap val).length ≤ cap →
      ∃ s ≤ xs.length * cost,
        step^[s] (xs.flatMap mkCmd ++ cs, acc :: vs) = (cs, (acc ++ xs.flatMap val) :: vs) := by
  induction xs with
  | nil => intro cs acc vs _; exact ⟨0, by simp, by simp⟩
  | cons a tl ih =>
    intro cs acc vs hcap
    rw [List.flatMap_cons, List.append_assoc]
    obtain ⟨s1, hs1, hr1⟩ := hstep a List.mem_cons_self (tl.flatMap mkCmd ++ cs) acc vs
      (by simp only [List.length_append, List.flatMap_cons] at hcap ⊢; omega)
    obtain ⟨s2, hs2, hr2⟩ := ih (fun b hb => hstep b (List.mem_cons_of_mem a hb)) cs (acc ++ val a)
      vs (by simpa only [List.append_assoc, List.flatMap_cons] using hcap)
    refine ⟨s2 + s1, by rw [List.length_cons, Nat.succ_mul]; omega, ?_⟩
    rw [Function.iterate_add_apply, hr1, hr2, List.flatMap_cons, List.append_assoc]

private theorem wCandStep_run (toks : List WireTok) (pos cap : ℕ) (f : WireExpr)
    (hsub : ∀ k < (wireToFlat f).length, toks[pos + k]? = (wireToFlat f)[k]?)
    (hlen : (wireToFlat f).length ≤ toks.length)
    (hnd : f.Nondeg) (hcap : f.fanout ≤ cap) (y n : ℕ)
    (cs : List WCandCmd) (vs : List (List ℕ)) :
    ∃ steps ≤ 4 * (wireToFlat f).length * f.fanout,
      (wCandStep toks cap)^[steps] (.cands pos y n :: cs, vs) = (cs, f.cands y n :: vs) := by
  induction f generalizing pos y n cs vs with
  | affine a b =>
    have ha : a ≠ 0 := by simp [WireExpr.Nondeg] at hnd; omega
    have h0 := sub_head hsub
    refine ⟨1, by simp [wireToFlat, WireExpr.fanout], ?_⟩
    simp only [Function.iterate_one, wCandStep, h0, ite_eq_right ha, WireExpr.cands]
    split_ifs
    · have h1 : 1 ≤ cap := by simpa [WireExpr.fanout] using hcap
      simp [List.take_of_length_le (show [(y - b) / a].length ≤ cap by simp; omega)]
    · rfl
  | table l =>
    have h0 := sub_head hsub
    refine ⟨1, by simp only [wireToFlat, List.length_singleton, WireExpr.fanout]; omega, ?_⟩
    simp only [Function.iterate_one, wCandStep, h0, WireExpr.cands]
    congr 2
    have hlenC : ((List.range l.length).filter (fun i => l.getD i i == y) ++ [y]).length ≤ cap := by
      simp only [List.length_append, List.length_singleton]
      have hf : ((List.range l.length).filter (fun i => l.getD i i == y)).length ≤ l.length :=
        (List.length_filter_le _ _).trans (by simp)
      simp only [WireExpr.fanout] at hcap; omega
    rw [List.take_of_length_le hlenC]
    congr 1
  | digits R hi lo ihHi ihLo =>
    have h0 := sub_head hsub
    simp only [wireToFlat, List.length_cons, List.length_append] at hlen
    have hhiLen : (wireToFlat hi).length ≤ toks.length := by omega
    have hloLen : (wireToFlat lo).length ≤ toks.length := by omega
    by_cases hR : R = 0
    · subst hR
      have hloNd : lo.Nondeg := hnd.1 rfl
      have hloCap : lo.fanout ≤ cap := by simpa [WireExpr.fanout] using hcap
      have hev0 := wEvalRun_eq toks (pos + 1) hi (sub_left hsub) hhiLen 0
      obtain ⟨s1, hs1, hr1⟩ := ihLo (pos + 1 + (wireToFlat hi).length) (sub_right hsub) hloLen
        hloNd hloCap (y - hi.eval 0) n cs vs
      refine ⟨s1 + 1, ?_, ?_⟩
      · have := wireFanout_pos lo
        simp only [wireToFlat, List.length_cons, List.length_append, WireExpr.fanout, ↓reduceIte]
        nlinarith
      · rw [Function.iterate_add_apply, Function.iterate_one]
        simp only [wCandStep, h0, ↓reduceIte, hev0, WireExpr.cands]
        exact hr1
    · have hhiNd : hi.Nondeg := hnd.2 hR
      have hhiFan : 1 ≤ hi.fanout := wireFanout_pos hi
      have hRpos : 1 ≤ R := Nat.pos_of_ne_zero hR
      have hfanEq : (WireExpr.digits R hi lo).fanout = R * hi.fanout := by
        simp [WireExpr.fanout, hR]
      rw [hfanEq] at hcap
      have hRle : R ≤ cap := le_trans (Nat.le_mul_of_pos_right R hhiFan) hcap
      have hhiCap : hi.fanout ≤ cap := le_trans (Nat.le_mul_of_pos_left _ hRpos) hcap
      have hmin : min cap R = R := Nat.min_eq_right hRle
      have hitem : ∀ s ∈ List.range R,
          ∀ (cs' : List WCandCmd) (acc : List ℕ) (vs' : List (List ℕ)),
          (acc ++ (hi.cands (y - lo.eval s) n).map (· * R + s)).length ≤ cap →
          ∃ st ≤ 4 * (wireToFlat hi).length * hi.fanout + 2,
            (wCandStep toks cap)^[st]
              ([.cands (pos + 1) (y - wEvalRun toks (pos + 1 + (wireToFlat hi).length) s) n,
                .mapMulAdd R s, .append] ++ cs', acc :: vs') =
              (cs', (acc ++ (hi.cands (y - lo.eval s) n).map (· * R + s)) :: vs') := by
        intro s _ cs' acc vs' hacc
        have hevs := wEvalRun_eq toks (pos + 1 + (wireToFlat hi).length) lo (sub_right hsub)
          hloLen s
        obtain ⟨s1, hs1, hr1⟩ := ihHi (pos + 1) (sub_left hsub) hhiLen hhiNd hhiCap
          (y - lo.eval s) n (.mapMulAdd R s :: .append :: cs') (acc :: vs')
        refine ⟨1 + (1 + s1), by omega, ?_⟩
        simp only [Function.iterate_add_apply, List.cons_append, List.nil_append, hevs]
        rw [hr1]
        have hlen1 : ((hi.cands (y - lo.eval s) n).map (· * R + s)).length ≤ cap := by
          simp only [List.length_append] at hacc; omega
        simp only [Function.iterate_one, wCandStep, List.take_of_length_le hlen1,
          List.take_of_length_le hacc]
      have htotCap : ([] ++ (List.range R).flatMap fun s =>
          (hi.cands (y - lo.eval s) n).map (· * R + s)).length ≤ cap := by
        simp only [List.nil_append]
        have := (WireExpr.digits R hi lo).length_cands_le hnd y n
        simpa [WireExpr.cands, WireExpr.fanout, hR] using this.trans (by rw [hfanEq]; exact hcap)
      obtain ⟨sL, hsL, hrL⟩ := stackRun_flatMap (wCandStep toks cap) cap (List.range R)
        (fun s => [.cands (pos + 1) (y - wEvalRun toks (pos + 1 + (wireToFlat hi).length) s) n,
          .mapMulAdd R s, .append])
        (fun s => (hi.cands (y - lo.eval s) n).map (· * R + s))
        (4 * (wireToFlat hi).length * hi.fanout + 2) hitem cs [] vs htotCap
      refine ⟨sL + 1, ?_, ?_⟩
      · rw [List.length_range] at hsL
        have hloPos := wireToFlat_pos lo
        simp only [wireToFlat, List.length_cons, List.length_append, hfanEq]
        nlinarith
      · rw [Function.iterate_add_apply, Function.iterate_one]
        simp only [wCandStep, h0, ite_eq_right hR, ite_eq_right (show ¬ cap < R by omega), hmin]
        rw [hrL]
        simp [WireExpr.cands, hR]
  | cond R c lo hi ihLo ihHi =>
    have h0 := sub_head hsub
    simp only [wireToFlat, List.length_cons, List.length_append] at hlen
    have hloCap : lo.fanout ≤ cap := by simp only [WireExpr.fanout] at hcap; omega
    have hhiCap : hi.fanout ≤ cap := by simp only [WireExpr.fanout] at hcap; omega
    obtain ⟨s1, hs1, hr1⟩ := ihLo (pos + 1) (sub_left hsub) (by omega) hnd.1 hloCap y n
      (.cands (pos + 1 + (wireToFlat lo).length) y n :: .mapAdd c :: .append :: cs) vs
    obtain ⟨s2, hs2, hr2⟩ := ihHi (pos + 1 + (wireToFlat lo).length) (sub_right hsub) (by omega)
      hnd.2 hhiCap y n (.mapAdd c :: .append :: cs) (lo.cands y n :: vs)
    have hlenHi : ((hi.cands y n).map (· + c)).length ≤ cap := by
      rw [List.length_map]; exact (hi.length_cands_le hnd.2 y n).trans hhiCap
    have hlenBoth : (lo.cands y n ++ (hi.cands y n).map (· + c)).length ≤ cap := by
      have := (WireExpr.cond R c lo hi).length_cands_le hnd y n
      simpa [WireExpr.cands] using this.trans hcap
    refine ⟨1 + (1 + (s2 + (s1 + 1))), ?_, ?_⟩
    · have h1 := wireFanout_pos lo
      have h2 := wireFanout_pos hi
      have h3 := wireToFlat_pos lo
      have h4 := wireToFlat_pos hi
      simp only [wireToFlat, List.length_cons, List.length_append, WireExpr.fanout]
      nlinarith
    · simp only [Function.iterate_add_apply, Function.iterate_one, wCandStep, h0]
      rw [hr1, hr2]
      simp only [List.take_of_length_le hlenHi, List.take_of_length_le hlenBoth, WireExpr.cands]
  | comp f g ihF ihG =>
    have h0 := sub_head hsub
    simp only [wireToFlat, List.length_cons, List.length_append] at hlen
    have hgLen : (wireToFlat g).length ≤ toks.length := by omega
    have hfFan := wireFanout_pos f
    have hgFan := wireFanout_pos g
    have hfCap : f.fanout ≤ cap :=
      le_trans (Nat.le_mul_of_pos_right f.fanout hgFan) (by simpa [WireExpr.fanout] using hcap)
    have hgCap : g.fanout ≤ cap :=
      le_trans (Nat.le_mul_of_pos_left g.fanout hfFan) (by simpa [WireExpr.fanout] using hcap)
    have hgn := wRangeRun_eq toks (pos + 1 + (wireToFlat f).length) g (sub_right hsub) hgLen n
    obtain ⟨s1, hs1, hr1⟩ := ihF (pos + 1) (sub_left hsub) (by omega) hnd.1 hfCap y (g.rangeBound n)
      (.flatMap (pos + 1 + (wireToFlat f).length) n :: cs) vs
    set zs := f.cands y (g.rangeBound n)
    have hzsLen : zs.length ≤ f.fanout := f.length_cands_le hnd.1 y (g.rangeBound n)
    have hzsCap : zs.length ≤ cap := hzsLen.trans hfCap
    have hitem : ∀ z ∈ zs, ∀ (cs' : List WCandCmd) (acc : List ℕ) (vs' : List (List ℕ)),
        (acc ++ g.cands z n).length ≤ cap →
        ∃ st ≤ 4 * (wireToFlat g).length * g.fanout + 1,
          (wCandStep toks cap)^[st]
            ([.cands (pos + 1 + (wireToFlat f).length) z n, .append] ++ cs', acc :: vs') =
            (cs', (acc ++ g.cands z n) :: vs') := by
      intro z _ cs' acc vs' hacc
      obtain ⟨sg, hsg, hrg⟩ := ihG (pos + 1 + (wireToFlat f).length) (sub_right hsub) hgLen
        hnd.2 hgCap z n (.append :: cs') (acc :: vs')
      refine ⟨1 + sg, by omega, ?_⟩
      rw [Function.iterate_add_apply]
      simp only [List.cons_append, List.nil_append]
      rw [hrg]
      simp only [Function.iterate_one, wCandStep, List.take_of_length_le hacc]
    have htotCap : ([] ++ zs.flatMap fun z => g.cands z n).length ≤ cap := by
      simp only [List.nil_append]
      have := (WireExpr.comp f g).length_cands_le hnd y n
      simpa [WireExpr.cands, zs] using this.trans hcap
    obtain ⟨s2, hs2, hr2⟩ := stackRun_flatMap (wCandStep toks cap) cap zs
      (fun z => [.cands (pos + 1 + (wireToFlat f).length) z n, .append])
      (fun z => g.cands z n) (4 * (wireToFlat g).length * g.fanout + 1) hitem cs [] vs htotCap
    refine ⟨s2 + (1 + (s1 + 1)), ?_, ?_⟩
    · have hfPos := wireToFlat_pos f
      have hgPos := wireToFlat_pos g
      have hs2' : s2 ≤ f.fanout * (4 * (wireToFlat g).length * g.fanout + 1) :=
        hs2.trans (Nat.mul_le_mul_right _ hzsLen)
      have hmul1 : 4 * (wireToFlat f).length * f.fanout ≤
          4 * (wireToFlat f).length * (f.fanout * g.fanout) :=
        Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ hgFan)
      have hfg : f.fanout ≤ f.fanout * g.fanout := Nat.le_mul_of_pos_right _ hgFan
      simp only [wireToFlat, List.length_cons, List.length_append, WireExpr.fanout]
      nlinarith
    · simp only [Function.iterate_add_apply, Function.iterate_one, wCandStep, h0, hgn]
      rw [hr1]
      simp only [List.take_of_length_le hzsCap]
      rw [hr2]
      simp [WireExpr.cands, zs]

theorem wCandRun_eq (toks : List WireTok) (pos cap : ℕ) (f : WireExpr)
    (hsub : ∀ k < (wireToFlat f).length, toks[pos + k]? = (wireToFlat f)[k]?)
    (hlen : (wireToFlat f).length ≤ toks.length)
    (hnd : f.Nondeg) (hcap : f.fanout ≤ cap) (y n : ℕ) :
    wCandRun toks pos cap y n = f.cands y n := by
  obtain ⟨steps, hsteps, hrun⟩ := wCandStep_run toks pos cap f hsub hlen hnd hcap y n [] []
  have hle : steps ≤ 4 * toks.length * (cap + 1) :=
    hsteps.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 4 hlen) (by omega))
  have hfin := iterate_add_of_fixed (wCandStep toks cap) hrun rfl hle
  simp [wCandRun, hfin]

theorem wireCandsBounded_eq {f : WireExpr} (hnd : f.Nondeg) {cap : ℕ} (hcap : f.fanout ≤ cap)
    (y n : ℕ) : wireCandsBounded f cap y n = f.cands y n :=
  wCandRun_eq (wireToFlat f) 0 cap f (fun k _ => by simp) le_rfl hnd hcap y n

theorem wirePreimagesBounded_eq {f : WireExpr} (hnd : f.Nondeg) {cap : ℕ} (hcap : f.fanout ≤ cap)
    (y n : ℕ) : wirePreimagesBounded f cap y n = f.preimages y n := by
  simp only [wirePreimagesBounded, WireExpr.preimages, wireCandsBounded_eq hnd hcap]

theorem wireCandsBounded_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → WireExpr} {cap y n : γ → ℕ}
    (hf : ComputableInPolyTime f encIn eWireExpr)
    (hcap : ComputableInPolyTime cap encIn encUnary)
    (hy : ComputableInPolyTime y encIn encNat)
    (hn : ComputableInPolyTime n encIn encNat) :
    ComputableInPolyTime (fun x => wireCandsBounded (f x) (cap x) (y x) (n x))
      encIn (encList encNat) :=
  wCandRun_polyTime.comp ((((wireToFlat_polyTime hf).prod (const 0)).prod hcap).prod (hy.prod hn))

theorem wirePreimagesBounded_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → WireExpr} {cap y n : γ → ℕ}
    (hf : ComputableInPolyTime f encIn eWireExpr)
    (hcap : ComputableInPolyTime cap encIn encUnary)
    (hy : ComputableInPolyTime y encIn encNat)
    (hn : ComputableInPolyTime n encIn encNat) :
    ComputableInPolyTime (fun x => wirePreimagesBounded (f x) (cap x) (y x) (n x))
      encIn (encList encNat) := by
  unfold wirePreimagesBounded
  refine listDedup_polyTime (filterWithInput (wireCandsBounded_polyTime hf hcap hy hn) ?_)
  poly_fields ⟨h1, hj⟩ from encProd encIn encNat
  exact (bool_and' (binary_lt' hj (hn.comp h1))
    (binary_beq' (wireExpr_eval_polyTime (hf.comp h1) hj) (hy.comp h1))).of_enc_eq fun _ => by
      congr 1

theorem wireEval_size_le (f : WireExpr) (j : ℕ) :
    (f.eval j).size ≤ j.size + 3 * (eWireExpr f).length * ((eWireExpr f).length + 4) := by
  rw [← wEvalRun_eq (wireToFlat f) 0 f (fun k _ => by simp) le_rfl j]
  have h := StackBounds.headD_size_le wEvalCmdOk (wEvalStep (wireToFlat f)) 2 _ _
    (show wEvalCmdOk 0 j.size (.eval 0 j) from ⟨le_rfl, le_rfl⟩)
    (wEvalStep_ok (wireToFlat f)) (3 * (wireToFlat f).length)
  have hlen := list_length_le_encList eWireTok (wireToFlat f)
  dsimp only [eWireExpr, Function.Embedding.coeFn_mk]
  exact h.trans (by gcongr)

theorem wireRangeBound_size_le (f : WireExpr) (n : ℕ) :
    (f.rangeBound n).size ≤ n.size + 3 * (eWireExpr f).length * ((eWireExpr f).length + 6) := by
  rw [← wRangeRun_eq (wireToFlat f) 0 f (fun k _ => by simp) le_rfl n]
  have h := wRangeRun_size_le (wireToFlat f) 0 n
  have hlen := list_length_le_encList eWireTok (wireToFlat f)
  dsimp only [eWireExpr, Function.Embedding.coeFn_mk]
  exact h.trans (by gcongr)

/-- Only the lower endpoint and the expression encoding contribute to the width of
the returned lower endpoint. The domain width bounds the upper endpoint separately. -/
theorem wireInputImage_endpoints_le (f : WireExpr) (m lo hi : ℕ) :
    (f.inputImage m lo hi).1.size ≤ lo.size + (eWireExpr f).length ∧
    (f.inputImage m lo hi).2 ≤ m := by
  induction f generalizing m with
  | affine a b =>
    simp only [WireExpr.inputImage]
    split_ifs <;> first
    | exact ⟨by simp only [Nat.size_zero]; omega, by omega⟩
    | exact ⟨(((size_div_le _ _).trans (size_sub_le _ _)).trans (Nat.le_add_right _ _)),
        min_le_left _ _⟩
  | digits R hiE loE _ _ =>
    cases hiE with
    | affine a b =>
      simp only [WireExpr.inputImage]
      split_ifs <;> first
      | exact ⟨by simp only [Nat.size_zero]; omega, by omega⟩
      | (have := (size_div_le (lo - (b + loE.rangeBound R)) a).trans (size_sub_le lo _)
         have := size_mul_le ((lo - (b + loE.rangeBound R)) / a) R
         have htb := wireTokBits_mem_le (toks := wireToFlat (WireExpr.digits R (.affine a b) loE))
           (t := .digits R (wireToFlat (.affine a b)).length) (by simp [wireToFlat])
         simp only [wireTokBits] at htb
         exact ⟨by change ((lo - (b + loE.rangeBound R)) / a * R).size ≤
           lo.size + (encList eWireTok _).length; omega, min_le_left _ _⟩)
    | _ => simp only [WireExpr.inputImage]; split_ifs <;> exact ⟨by simp, by omega⟩
  | cond R c loE hiE ihLo ihHi =>
    cases R with
    | zero =>
      simp only [WireExpr.inputImage]
      obtain ⟨hlo1, hlo2⟩ := ihLo (min c m)
      obtain ⟨hhi1, hhi2⟩ := ihHi (m - c)
      have hc := wireTokBits_le_len (.cond 0 c (wireToFlat loE).length)
      simp only [wireTokBits] at hc
      have hlen : c.size + (eWireExpr loE).length + (eWireExpr hiE).length + 1 ≤
          (eWireExpr (.cond 0 c loE hiE)).length := by
        enc_len [eWireExpr, Function.Embedding.coeFn_mk, wireToFlat, encList_append]
      constructor
      · have hshift := (size_shiftInterval_le c (hiE.inputImage (m - c) lo hi)).1
        exact (size_intervalUnion_le _ _).1.trans (by omega)
      · unfold intervalUnion shiftInterval; split_ifs <;> omega
    | succ _ => simp only [WireExpr.inputImage]; split_ifs <;> exact ⟨by simp, by omega⟩
  | comp _ _ _ _ | table _ =>
    simp only [WireExpr.inputImage]; split_ifs <;> exact ⟨by simp, by omega⟩

theorem wireCandsBounded_ok (f : WireExpr) (cap y n : ℕ) :
    let L := (eWireExpr f).length + 6
    let My := L + cap + 4
    (wireCandsBounded f cap y n).length ≤ cap ∧
    ∀ v ∈ wireCandsBounded f cap y n,
      v.size ≤ y.size + 4 * (eWireExpr f).length * (cap + 1) * My := by
  obtain ⟨hcap, hmem⟩ := wCandRun_spec.2 (wireToFlat f) 0 cap y n
  have hlen := list_length_le_encList eWireTok (wireToFlat f)
  have hsteps := Nat.mul_le_mul_right (cap + 1) (Nat.mul_le_mul_left 4 hlen)
  exact ⟨hcap, fun v hv => (hmem v hv).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ hsteps) _)⟩

end Cslib.WordRAM.RegisterTrace.Compiler.DagPolyTime
