/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.CircuitDagPrevPolyTime
public import CslibFrontier.Computability.WordRAM.Trace.CircuitDagUpstream
public import CslibFrontier.Computability.WordRAM.Trace.CircuitDagSliceLocality
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Range
import all CslibFrontier.Computability.WordRAM.Trace.CircuitDagBuildPolyTime
import all CslibFrontier.Computability.WordRAM.Trace.CircuitDagQueryPolyTime
import all CslibFrontier.Computability.WordRAM.Trace.CircuitDagPrevPolyTime
import CslibFrontier.Tactic.EncLen

/-!
# Polynomial-time previous-consumer queries on a circuit DAG

`argPrevStep` implements the mutually recursive queries `Dag.argPrevDesc` and
`dagBalArgPrev` with one continuation stack. The predicate-search budget is fixed at four.
The proof of `argPrevBounded_eq` tracks the answer, the remaining budget and the stack
at return. Each unit of budget pays for at most `4 * cap + 5` steps. The machine is
stationary once the stack is empty, so the clock can run to its full bound.

The second section derives the consumer, upstream, terminal-port and pair-word queries.
It proves that the sliced oracles agree with the corresponding queries on the augmented
graph and its circuit.
-/

@[expose] public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.DagPolyTime

open Circuits Circuits.Boolean Circuits.Boolean.WireExpr Circuits.Boolean.Dag
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open Cslib.WordRAM Cslib.WordRAM.RegisterTrace.Compiler
open Cslib.WordRAM.RegisterTrace.Compiler.PairSweep.DescriptorRelocation
open Jobs PublicCount Jobs.Writer

/-! ### Section 1: Unified `argPrevBounded` continuation machine at fixed budget `4` -/

section ArgPrevBounded

/-- Continuations for the unified `argPrevDesc` / `dagBalArgPrev` machine at budget `4`. -/
inductive ArgPrevCont where
  | shift (off : ℕ)
  | appFallback (fuel c w Ac : ℕ)
  | compList (fuel c d w Ac lim : ℕ) (acc : PrevResult) (os : List ℕ)
  | balOpList (balNode fuel balFuel lo len w k : ℕ) (ts : List ℕ)
      (mode aL aR sL op : ℕ) (acc : PrevResult) (os : List ℕ)
  | balLeftFallback (balNode fuel balFuel lo mid w aL : ℕ) (ts : List ℕ)
  deriving DecidableEq, Inhabited

/-- Compact encoding of `ArgPrevCont`. -/
enc_inductive eArgPrevCont : ArgPrevCont where
  | shift : encNat
  | appFallback : encUnary, encUnary, encNat, encNat
  | compList : encUnary, encUnary, encUnary, encNat, encNat, encNat, ePrevResult, (encList encNat)
  | balOpList : encUnary, encUnary, encUnary, encNat, encNat, encNat, encNat, (encList encNat),
      encUnary, encNat, encNat, encNat, encUnary, ePrevResult, (encList encNat)
  | balLeftFallback : encUnary, encUnary, encUnary, encNat, encNat, encNat, encNat, (encList encNat)

attribute [nolint defsWithUnderscore] eArgPrevCont_toSum eArgPrevCont_elim

/-- Machine state for `argPrevBounded` at fixed fallback budget `4`. -/
inductive ArgPrevState where
  | call (fuel rem i w k : ℕ) (ks : List ArgPrevCont)
  | balCall (balNode fuel balFuel rem lo len w k : ℕ) (ts : List ℕ) (ks : List ArgPrevCont)
  | ret (val : PrevResult) (rem : ℕ) (ks : List ArgPrevCont)
  deriving DecidableEq, Inhabited

/-- Compact encoding of `ArgPrevState`. -/
enc_inductive eArgPrevState : ArgPrevState where
  | call : encUnary, encUnary, encUnary, encNat, encNat, (encList eArgPrevCont)
  | balCall : encUnary, encUnary, encUnary, encUnary, encNat, encNat, encNat, encNat,
      (encList encNat), (encList eArgPrevCont)
  | ret : ePrevResult, encUnary, (encList eArgPrevCont)

attribute [nolint defsWithUnderscore] eArgPrevState_toSum eArgPrevState_elim

/-- Parameter bundle `((D, K), (AG, outSteps, cap, preSteps))` for `argPrevStep`. -/
abbrev ArgPrevPar := (AugDag × DagCache) × (List Bool × ℕ × ℕ × ℕ)

/-- Compact encoding of `ArgPrevPar`. -/
def eArgPrevPar : ArgPrevPar ↪ List Bool :=
  encProd (encProd eAugDag eDagCache)
    (encProd (encList encBool) (encProd encUnary (encProd encUnary encUnary)))

private theorem prevResult_max_assoc (a b c : PrevResult) :
    (a.max b).max c = a.max (b.max c) := by
  cases a <;> cases b <;> cases c <;> simp [PrevResult.max, Nat.max_assoc]

private theorem prevResult_max_miss_left (a : PrevResult) : PrevResult.miss.max a = a := by
  cases a <;> rfl

private theorem prevResult_max_miss_right (a : PrevResult) : a.max PrevResult.miss = a := by
  cases a <;> rfl

private theorem size_mod_le (a b : ℕ) : (a % b).size ≤ a.size :=
  Nat.size_le_size (Nat.mod_le a b)

/-- Bounded helper for `dagBalArgPrev` output-preimage list `os` on `[lo, lo + len)`. -/
def balOutPreList (D : AugDag) (K : DagCache) (outSteps cap f balNode bf lo len target : ℕ)
    (oLen off : ℕ) : List ℕ :=
  (((List.range (min cap oLen)).filter fun o =>
    dagBalOutBounded D K outSteps f balNode bf lo len o == some target)).map (off + ·)

private theorem balOutPreList_length_le (D : AugDag) (K : DagCache)
    (outSteps cap f balNode bf lo len target oLen off : ℕ) :
    (balOutPreList D K outSteps cap f balNode bf lo len target oLen off).length ≤ cap := by
  unfold balOutPreList
  rw [List.length_map]
  exact (List.length_filter_le _ _).trans (by simp)

private theorem balOutPreList_mem_lt {D : AugDag} {K : DagCache}
    {outSteps cap f balNode bf lo len target oLen off u : ℕ}
    (h : u ∈ balOutPreList D K outSteps cap f balNode bf lo len target oLen off) :
    u < off + cap := by
  unfold balOutPreList at h
  rw [List.mem_map] at h
  rcases h with ⟨o, ho, rfl⟩
  rw [List.mem_filter, List.mem_range] at ho
  omega

private theorem balOutPreList_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {D : γ → AugDag} {K : γ → DagCache}
    {outSteps cap f balNode bf : γ → ℕ} {lo len target oLen off : γ → ℕ}
    (hD : ComputableInPolyTime D encIn eAugDag)
    (hK : ComputableInPolyTime K encIn eDagCache)
    (hOS : ComputableInPolyTime outSteps encIn encUnary)
    (hcap : ComputableInPolyTime cap encIn encUnary)
    (hf : ComputableInPolyTime f encIn encUnary)
    (hbal : ComputableInPolyTime balNode encIn encUnary)
    (hbf : ComputableInPolyTime bf encIn encUnary)
    (hlo : ComputableInPolyTime lo encIn encNat)
    (hlen : ComputableInPolyTime len encIn encNat)
    (htg : ComputableInPolyTime target encIn encNat)
    (hoLen : ComputableInPolyTime oLen encIn encNat)
    (hoff : ComputableInPolyTime off encIn encNat) :
    ComputableInPolyTime
      (fun x => balOutPreList (D x) (K x) (outSteps x) (cap x) (f x) (balNode x) (bf x)
        (lo x) (len x) (target x) (oLen x) (off x))
      encIn (encList encNat) := by
  unfold balOutPreList
  have hmin : ComputableInPolyTime (fun x => min (cap x) (oLen x)) encIn encUnary :=
    binary_min_unary' hcap hoLen
  have hrng' : ComputableInPolyTime (fun x => List.range (min (cap x) (oLen x))) encIn
      (encList encNat) :=
    range_binary.comp hmin
  have hfilt : ComputableInPolyTime
      (fun x => (List.range (min (cap x) (oLen x))).filter fun o =>
        dagBalOutBounded (D x) (K x) (outSteps x) (f x) (balNode x) (bf x)
          (lo x) (len x) o == some (target x))
      encIn (encList encNat) := by
    refine filterWithInput hrng' (test := fun x o =>
        dagBalOutBounded (D x) (K x) (outSteps x) (f x) (balNode x) (bf x)
          (lo x) (len x) o == some (target x)) ?_
    poly_fields ⟨hp, ho⟩ from encProd encIn encNat
    have hout := dagBalOutBounded_polyTime (hD.comp hp) (hK.comp hp) (hOS.comp hp)
      (hf.comp hp) (hbal.comp hp) (hbf.comp hp) (hlo.comp hp) (hlen.comp hp) ho
    exact optionNat_beq_some_polyTime hout (htg.comp hp)
  refine mapWithInput hfilt (f := fun x o => off x + o) ?_
  exact binary_add' (hoff.comp (fst encIn encNat)) (snd encIn encNat)

/-- Return a hit at the enclosing node's offset, preserve an unknown result, and
retry the left child only after a definite miss. -/
def ArgPrevState.resume (val : PrevResult) (off rem : ℕ) (ks : List ArgPrevCont)
    (retry : ArgPrevState) : ArgPrevState :=
  match val with
  | .hit j => .ret (.hit (off + j)) rem ks
  | .unknown => .ret .unknown rem ks
  | .miss => retry

/-- One step of the unified `argPrevBounded` continuation machine at fixed budget `4`. -/
def argPrevStep (par : ArgPrevPar) : ArgPrevState → ArgPrevState
  | .ret val rem [] => .ret val rem []
  | .ret val rem (k0 :: ks) =>
    match k0 with
    | .shift off => .ret (val.shift off) rem ks
    | .appFallback fuel c w Ac =>
      .resume val Ac rem ks (.call fuel rem c w Ac ks)
    | .compList fuel c d w Ac lim acc os =>
      let acc' := acc.max val
      match os with
      | o' :: os' => .call fuel rem d o' lim (.compList fuel c d w Ac lim acc' os' :: ks)
      | [] => .resume acc' Ac rem ks (.call fuel rem c w Ac ks)
    | .balOpList balNode fuel balFuel lo len w k ts mode aL aR sL op acc os =>
      let acc' := acc.max val
      match os with
      | o' :: os' =>
        .call fuel rem op o' (k - (aL + aR))
          (.balOpList balNode fuel balFuel lo len w k ts mode aL aR sL op acc' os' :: ks)
      | [] =>
        .resume acc' (aL + aR) rem ks <|
          let mid := len / 2
          let lenR := len - mid
          if mode = 0 then
            if k ≤ aL then .ret .miss rem ks
            else .balCall balNode fuel balFuel rem (lo + mid) lenR (w - sL) (min aR (k - aL)) ts
              (.shift aL :: ks)
          else if mode = 1 then
            .balCall balNode fuel balFuel rem lo mid w (min k aL) ts ks
          else
            if k ≤ aL then .balCall balNode fuel balFuel rem lo mid w k ts ks
            else .balCall balNode fuel balFuel rem (lo + mid) lenR w (min aR (k - aL)) ts
              (.balLeftFallback balNode fuel balFuel lo mid w aL ts :: ks)
    | .balLeftFallback balNode fuel balFuel lo mid w aL ts =>
      .resume val aL rem ks (.balCall balNode fuel balFuel rem lo mid w aL ts ks)
  | .call 0 rem _ _ _ ks => .ret .unknown rem ks
  | .call (_ + 1) 0 _ _ _ ks => .ret .unknown 0 ks
  | .call (f + 1) (r + 1) i w k ks =>
    let D := (Prod.fst ∘ Prod.fst) par
    let K := (Prod.snd ∘ Prod.fst) par
    let AG := (Prod.fst ∘ Prod.snd) par
    let outSteps := (Prod.fst ∘ Prod.snd ∘ Prod.snd) par
    let cap := (Prod.fst ∘ Prod.snd ∘ Prod.snd ∘ Prod.snd) par
    let preSteps := (Prod.snd ∘ Prod.snd ∘ Prod.snd ∘ Prod.snd) par
    if k = 0 then .ret .miss r ks
    else match D.nodes[i]? with
    | none | some (.wire ..) | some (.subst ..) => .ret .miss r ks
    | some (.leaf _ cd) =>
      .ret (PrevResult.ofOption (listPrevIdx (argWires cd) (· == w) k)) r ks
    | some (.gen _ fam t) =>
      .ret (PrevResult.ofOption (listPrevIdx (argWires (DagCodeFamily.member fam t)) (· == w) k))
        r ks
    | some (.propagate count) => .ret (PrevResult.ofOption (dagPropagatePrev count w k)) r ks
    | some (.append n c d) =>
      let Ac := K.arity c
      let sc := K.size c
      if n ≤ w ∧ w < n + sc then .call f r c w (min k Ac) ks
      else if n + sc ≤ w then
        if k ≤ Ac then .ret .miss r ks
        else .call f r d (w - sc) (k - Ac) (.shift Ac :: ks)
      else
        if k ≤ Ac then .call f r c w k ks
        else .call f r d w (k - Ac) (.appFallback f c w Ac :: ks)
    | some (.parallel n p a b) =>
      let Aa := K.arity a
      let sa := K.size a
      if w < n then .call f r a w (min k Aa) ks
      else if w < n + p then
        if k ≤ Aa then .ret .miss r ks
        else .call f r b (w - n) (k - Aa) (.shift Aa :: ks)
      else if w < n + p + sa then .call f r a (w - p) (min k Aa) ks
      else
        if k ≤ Aa then .ret .miss r ks
        else .call f r b (w - n - sa) (k - Aa) (.shift Aa :: ks)
    | some (.replicate n m c) =>
      let Ac := K.arity c
      let sc := K.size c
      if Ac = 0 ∨ m = 0 then .ret .miss r ks
      else if w < m * n then
        if n = 0 then .ret .miss r ks
        else
          let q := w / n
          let u := w % n
          if k ≤ q * Ac then .ret .miss r ks
          else .call f r c u (min Ac (k - q * Ac)) (.shift (q * Ac) :: ks)
      else
        if sc = 0 then .ret .miss r ks
        else
          let q := (w - m * n) / sc
          let u := n + (w - m * n) % sc
          if m ≤ q ∨ k ≤ q * Ac then .ret .miss r ks
          else .call f r c u (min Ac (k - q * Ac)) (.shift (q * Ac) :: ks)
    | some (.pi n m fam) =>
      if n ≤ w then
        let g := w - n
        if g < fam.sizeSum m then
          let t := dagLocate fam.sizeSum m g
          let aOff := fam.aritySum t
          let sOff := fam.sizeSum t
          if k ≤ aOff then .ret .miss r ks
          else
            let mem := DagCodeFamily.member fam t
            let lim := min (dagArity mem.1) (k - aOff)
            .ret (PrevResult.ofOption
              ((listPrevIdx (argWires mem) (· == w - sOff) lim).map (aOff + ·))) r ks
        else .ret .miss r ks
      else
        let ts := (augFamilyInputMembersBounded fam n m w).filter (· < m)
        let res := maxOptList (ts.map fun t =>
          let aOff := fam.aritySum t
          if k ≤ aOff then none
          else
            let mem := DagCodeFamily.member fam t
            (listPrevIdx (argWires mem) (· == w) (min (dagArity mem.1) (k - aOff))).map
              (aOff + ·))
        .ret (PrevResult.ofOption res) r ks
    | some (.comp n d c) =>
      let Ac := K.arity c
      let sc := K.size c
      let oc := K.outputCount c
      if n + sc ≤ w then
        if k ≤ Ac then .ret .miss r ks
        else .call f r d (oc + (w - (n + sc))) (k - Ac) (.shift Ac :: ks)
      else if k ≤ Ac then .call f r c w k ks
      else
        match outPreimagesBounded D K AG outSteps cap preSteps f c w with
        | some (some []) => .call f r c w Ac ks
        | some (some (o0 :: os')) =>
          let wcap := preWireCap D K f w
          if (o0 :: os').length ≤ cap ∧ (o0 :: os').all (fun o => decide (o ≤ wcap)) then
            .call f r d o0 (k - Ac) (.compList f c d w Ac (k - Ac) .miss os' :: ks)
          else .ret .unknown r ks
        | some none =>
          let sup := D.outSupportDesc K f c w
          let pred := argPrevPredBounded 4 D K AG outSteps D.nodes.length f d [.out c none] w
            sup.1 sup.2 (k - Ac)
          .resume pred Ac r ks (.call f r c w Ac ks)
        | none => .ret .unknown r ks
    | some (.balanced n _ unit m fam) =>
      if m = 0 then .call f r unit w k ks
      else
        let ts := if w < n then (augFamilyInputMembersBounded fam n m w).filter (· < m) else []
        .balCall i f (dagBalFuel m) r 0 m w k ts ks
  | .balCall _ _ 0 rem _ _ _ _ _ ks => .ret .unknown rem ks
  | .balCall _ _ (_ + 1) 0 _ _ _ _ _ ks => .ret .unknown 0 ks
  | .balCall balNode fuel (bf + 1) (r + 1) lo len w k ts ks =>
    let D := (Prod.fst ∘ Prod.fst) par
    let K := (Prod.snd ∘ Prod.fst) par
    let outSteps := (Prod.fst ∘ Prod.snd ∘ Prod.snd) par
    let cap := (Prod.fst ∘ Prod.snd ∘ Prod.snd ∘ Prod.snd) par
    if k = 0 then .ret .miss r ks
    else match D.nodes[balNode]? with
    | some (.balanced n op _ _ fam) =>
      if len ≤ 1 then
        .ret (PrevResult.ofOption
          (listPrevIdx (argWires (DagCodeFamily.member fam lo)) (· == w) k))
          r ks
      else
        let mid := len / 2
        let lenR := len - mid
        let sop := K.size op
        let oop := K.outputCount op
        let aop := K.arity op
        let sL := dagBalSize sop fam lo mid
        let sR := dagBalSize sop fam (lo + mid) lenR
        let oL := dagBalOutputs oop fam lo mid
        let oR := dagBalOutputs oop fam (lo + mid) lenR
        let aL := dagBalArity aop fam lo mid
        let aR := dagBalArity aop fam (lo + mid) lenR
        if n + sL + sR ≤ w then
          if k ≤ aL + aR then .ret .miss r ks
          else .call fuel r op (oL + oR + (w - (n + sL + sR))) (k - (aL + aR))
            (.shift (aL + aR) :: ks)
        else if n + sL ≤ w then
          if oR ≤ cap then
            let os := if k ≤ aL + aR then []
              else balOutPreList D K outSteps cap D.nodes.length balNode bf (lo + mid) lenR
                (w - sL) oR oL
            match os with
            | [] =>
              .ret .miss r
                (.balOpList balNode fuel bf lo len w k ts 0 aL aR sL op .miss [] :: ks)
            | o0 :: os' =>
              .call fuel r op o0 (k - (aL + aR))
                (.balOpList balNode fuel bf lo len w k ts 0 aL aR sL op .miss os' :: ks)
          else .ret .unknown r ks
        else if n ≤ w then
          if oL ≤ cap then
            let os := if k ≤ aL + aR then []
              else balOutPreList D K outSteps cap D.nodes.length balNode bf lo mid w oL 0
            match os with
            | [] =>
              .ret .miss r
                (.balOpList balNode fuel bf lo len w k ts 1 aL aR sL op .miss [] :: ks)
            | o0 :: os' =>
              .call fuel r op o0 (k - (aL + aR))
                (.balOpList balNode fuel bf lo len w k ts 1 aL aR sL op .miss os' :: ks)
          else .ret .unknown r ks
        else
          if !(ts.any fun t => decide (lo ≤ t ∧ t < lo + len)) then .ret .miss r ks
          else if oL ≤ cap ∧ oR ≤ cap then
            let os := if k ≤ aL + aR then []
              else
                balOutPreList D K outSteps cap D.nodes.length balNode bf lo mid w oL 0 ++
                balOutPreList D K outSteps cap D.nodes.length balNode bf (lo + mid) lenR w oR oL
            match os with
            | [] =>
              .ret .miss r
                (.balOpList balNode fuel bf lo len w k ts 2 aL aR sL op .miss [] :: ks)
            | o0 :: os' =>
              .call fuel r op o0 (k - (aL + aR))
                (.balOpList balNode fuel bf lo len w k ts 2 aL aR sL op .miss os' :: ks)
          else .ret .unknown r ks
    | _ => .ret .unknown r ks

/-- Step-bounded `argPrevDesc` evaluator at fixed fallback budget `4`. -/
def argPrevBounded (D : AugDag) (K : DagCache) (AG : List Bool)
    (outSteps cap preSteps fuel rem i w k : ℕ) : PrevResult :=
  let par : ArgPrevPar := ((D, K), (AG, outSteps, cap, preSteps))
  let steps := (4 * cap + 5) * rem + 1
  match (argPrevStep par)^[steps] (.call fuel rem i w k []) with
  | .ret val _ [] => val
  | _ => .unknown

/-! #### Exact agreement of `argPrevBounded` with `Dag.argPrevDesc` at budget `4` -/

/-- One recursive query returns to the original stack. The time allowance is proportional
to the decrease of the remaining query budget, with one final step. -/
private abbrev Returns (par : ArgPrevPar) (S rem : ℕ) (ks : List ArgPrevCont)
    (start : ArgPrevState) (answer : PrevResult × ℕ) (extra : ℕ := 1) : Prop :=
  answer.2 ≤ rem ∧ ∃ s ≤ S * (rem - answer.2) + extra,
    (argPrevStep par)^[s] start = .ret answer.1 answer.2 ks

section

variable {par : ArgPrevPar} {S r : ℕ} {ks : List ArgPrevCont} {start child : ArgPrevState}
  {answer : PrevResult × ℕ}

private theorem Returns.done {v : PrevResult} (step : argPrevStep par start = .ret v r ks) :
    Returns par S (r + 1) ks start (v, r) :=
  ⟨Nat.le_succ _, 1, Nat.le_add_left _ _, step⟩

private theorem Returns.call {cost : ℕ} (run : Returns par S r ks child answer cost)
    (room : cost ≤ S)
    (step : argPrevStep par start = child) : Returns par S (r + 1) ks start answer := by
  obtain ⟨le, s, time, eq⟩ := run
  refine ⟨le.trans (Nat.le_succ _), s + 1, ?_, ?_⟩
  · rw [Nat.succ_sub le, Nat.mul_succ]
    omega
  · rw [Function.iterate_succ_apply, step, eq]

private theorem Returns.shift {off : ℕ} (room : 2 ≤ S)
    (run : Returns par S r (.shift off :: ks) child answer)
    (step : argPrevStep par start = child) :
    Returns par S (r + 1) ks start (answer.1.shift off, answer.2) := by
  obtain ⟨le, s, time, eq⟩ := run
  refine ⟨le.trans (Nat.le_succ _), s + 2, ?_, ?_⟩
  · dsimp only
    rw [Nat.succ_sub le, Nat.mul_succ]
    omega
  · rw [Function.iterate_succ_apply, step, Function.iterate_succ_apply', eq]
    rfl

/-- Both kinds of fallback first run the right child. Only a miss visits the left child. -/
private theorem Returns.fallback {off : ℕ} {frame : ArgPrevCont}
    {next : ℕ → ArgPrevState} {left : ℕ → PrevResult × ℕ}
    (right : Returns par S r (frame :: ks) start answer)
    (onMiss : ∀ rem, Returns par S rem ks (next rem) (left rem))
    (pop : ∀ v rem, argPrevStep par (.ret v rem (frame :: ks)) =
      .resume v off rem ks (next rem)) :
    Returns par S r ks start
      (match (generalizing := false) answer with
      | (.hit j, rem) => (.hit (off + j), rem)
      | (.unknown, rem) => (.unknown, rem)
      | (.miss, rem) => left rem) 4 := by
  obtain ⟨v, rem⟩ := answer
  obtain ⟨le, s, time, run⟩ := right
  dsimp only at le time run
  cases v with
  | hit j | unknown =>
    refine ⟨le, s + 1, ?_, ?_⟩
    · dsimp only
      omega
    · rw [Function.iterate_succ_apply', run, pop]; rfl
  | miss =>
    obtain ⟨le', t, time', run'⟩ := onMiss rem
    refine ⟨le'.trans le, t + (s + 1), ?_, ?_⟩
    · dsimp only
      have eq : S * (r - rem) + S * (rem - (left rem).2) = S * (r - (left rem).2) := by
        rw [← Nat.mul_add, show r - rem + (rem - (left rem).2) = r - (left rem).2 by omega]
      omega
    · rw [Function.iterate_add_apply, Function.iterate_succ_apply', run, pop]
      exact run'

end

/-- A list frame accumulates the largest answer across its output candidates.
A hit shifts by the caller's offset, and only a miss runs the fallback. -/
private def finishCandidates (off : ℕ) (fallback : ℕ → PrevResult × ℕ)
    (val : PrevResult) (rem : ℕ) : PrevResult × ℕ :=
  match val with
  | .hit j => (.hit (off + j), rem)
  | .unknown => (.unknown, rem)
  | .miss => fallback rem

/-- The composition and balanced-node frames have the same traversal. A frame costs two
steps per candidate, with at most five additional steps for the last return and fallback. -/
private theorem Returns.candidates {par : ArgPrevPar}
    {S fuel node lim off : ℕ} {query : ℕ → ℕ → PrevResult × ℕ}
    {fallback : ℕ → PrevResult × ℕ} (frame : PrevResult → List ℕ → ArgPrevCont)
    (advance : ∀ val acc rem o os ks, argPrevStep par (.ret val rem (frame acc (o :: os) :: ks)) =
      .call fuel rem node o lim (frame (acc.max val) os :: ks))
    (finish : ∀ val acc rem ks, argPrevStep par (.ret val rem (frame acc [] :: ks)) =
      .resume (acc.max val) off rem ks (argPrevStep par (.ret .miss rem (frame .miss [] :: ks))))
    (call : ∀ rem o ks, Returns par S rem ks (.call fuel rem node o lim ks) (query rem o))
    (miss : ∀ rem ks, Returns par S rem ks
      (argPrevStep par (.ret .miss rem (frame .miss [] :: ks))) (fallback rem) 4) :
    ∀ (os : List ℕ) (acc val : PrevResult) (rem : ℕ) (ks : List ArgPrevCont),
      let res := argPrevList query rem os
      Returns par S rem ks (.ret val rem (frame acc os :: ks))
        (finishCandidates off fallback ((acc.max val).max res.1) res.2) (2 * os.length + 5) := by
  intro os
  induction os with
  | nil =>
    intro acc val rem ks
    dsimp only [argPrevList, List.length_nil]
    rw [prevResult_max_miss_right]
    cases h : acc.max val with
    | hit j | unknown =>
      refine ⟨le_rfl, 1, by omega, ?_⟩
      rw [Function.iterate_one, finish, h]
      rfl
    | miss =>
      obtain ⟨le, s, time, run⟩ := miss rem ks
      change Returns _ _ _ _ _ (fallback rem) _
      refine ⟨le, s + 1, by omega, ?_⟩
      rw [Function.iterate_succ_apply, finish, h]
      exact run
  | cons o os ih =>
    intro acc val rem ks
    obtain ⟨le, s, time, run⟩ := call rem o (frame (acc.max val) os :: ks)
    have rest := ih (acc.max val) (query rem o).1 (query rem o).2 ks
    dsimp only at rest
    rw [prevResult_max_assoc] at rest
    obtain ⟨le', t, time', run'⟩ := rest
    dsimp only [argPrevList, List.length_cons]
    refine ⟨le'.trans le, t + s + 1, ?_, ?_⟩
    · have add (a b c : ℕ) (hab : a ≤ b) (hbc : b ≤ c) :
          S * (c - b) + S * (b - a) = S * (c - a) := by
        rw [← Nat.mul_add, show c - b + (b - a) = c - a by omega]
      have := add _ _ _ le' le
      omega
    · rw [Function.iterate_succ_apply, advance, Function.iterate_add_apply, run, run']

/-- The caller may either enter the frame or execute its first step directly. A return
with the extra frame can never be the final return to the original stack. -/
private theorem Returns.enter {par : ArgPrevPar} {S r cost : ℕ} {ks : List ArgPrevCont}
    {start : ArgPrevState} {answer : PrevResult × ℕ} {frame : ArgPrevCont}
    (run : Returns par S r ks (.ret .miss r (frame :: ks)) answer cost)
    (room : cost ≤ S)
    (entry : argPrevStep par start = .ret .miss r (frame :: ks) ∨
      argPrevStep par start = argPrevStep par (.ret .miss r (frame :: ks))) :
    Returns par S (r + 1) ks start answer := by
  obtain ⟨le, s, bound, run⟩ := run
  have budget : S * (r + 1 - answer.2) = S * (r - answer.2) + S := by
    rw [Nat.succ_sub le, Nat.mul_succ]
  refine ⟨le.trans (Nat.le_succ _), ?_⟩
  rcases entry with step | step
  · exact ⟨s + 1, by omega, by rw [Function.iterate_succ_apply, step, run]⟩
  · cases s with
    | zero =>
      simp only [Function.iterate_zero_apply, ArgPrevState.ret.injEq] at run
      have := congrArg List.length run.2.2
      simp at this
    | succ s =>
      refine ⟨s + 1, by omega, ?_⟩
      rw [Function.iterate_succ_apply] at run ⊢
      rw [step, run]

/-- Start a list traversal with an empty accumulator. -/
private theorem Returns.search {par : ArgPrevPar} {S r off : ℕ} {ks : List ArgPrevCont}
    {start : ArgPrevState} {frame : PrevResult → List ℕ → ArgPrevCont}
    {fallback : ℕ → PrevResult × ℕ} {query : ℕ → ℕ → PrevResult × ℕ} {os : List ℕ}
    (run : let res := argPrevList query r os
           Returns par S r ks (.ret .miss r (frame .miss os :: ks))
             (finishCandidates off fallback ((PrevResult.miss.max .miss).max res.1) res.2)
             (2 * os.length + 5))
    (room : 2 * os.length + 5 ≤ S)
    (first : argPrevStep par start = .ret .miss r (frame .miss os :: ks) ∨
      argPrevStep par start = argPrevStep par (.ret .miss r (frame .miss os :: ks))) :
    Returns par S (r + 1) ks start
      (match argPrevList query r os with
      | (.hit j, rem) => (.hit (off + j), rem)
      | (.unknown, rem) => (.unknown, rem)
      | (.miss, rem) => fallback rem) := by
  have h := Returns.enter run room first
  simp only [prevResult_max_miss_left] at h
  generalize argPrevList query r os = ans at h ⊢
  rcases ans with ⟨_ | _ | _, _⟩ <;> exact h

private theorem bal_dagBalOutputs_eq {D : AugDag} (hB : D.WiresBounded)
    {K : DagCache} (hK : K.Valid D) {balNode n op unit m lo len : ℕ} {fam : AugFamily}
    (hbal : D.nodes[balNode]? = some (.balanced n op unit m fam))
    (_hlen : 1 ≤ len) (hlo : lo + len ≤ m) :
    dagBalOutputs (K.outputCount op) fam lo len = K.outputCount op := by
  have hfamB := (hB.2.2.2.2.2.1 balNode n op unit m fam hbal).2.2
  unfold dagBalOutputs
  by_cases h1 : len = 1
  · simp only [h1, ↓reduceIte]
    have hlt : lo < m := by omega
    rw [DagCodeFamilySums.memberOutputSum_eq, DagCodeFamilySums.memberOutputSum_eq,
      Dag.dagPrefix_succ, Nat.add_sub_cancel_left, (hfamB lo hlt).2, (hK op).2.1]
  · simp only [h1, ↓reduceIte]

private theorem argPrevList_skip (skip : Prop) [Decidable skip]
    (f : ℕ → ℕ → PrevResult × ℕ) (r : ℕ) (os : List ℕ) :
    (if skip then (.miss, r) else argPrevList f r os) =
      argPrevList f r (if skip then [] else os) := by
  split <;> rfl

/-- A balanced search starts its list of candidate outputs in one step. For a nonempty
list this is also the first step of the list machine, so we can reuse its entire run. -/
private theorem argPrevStep_balList_start {par : ArgPrevPar}
    {fOp : ℕ → ℕ → PrevResult × ℕ} {fFall : ℕ → PrevResult × ℕ}
    {S balNode fuel balFuel lo len w k mode aL aR sL op : ℕ} {ts : List ℕ}
    (hOpCall : ∀ rem o ks,
      let r := fOp rem o
      r.2 ≤ rem ∧ ∃ s ≤ S * (rem - r.2) + 1,
        (argPrevStep par)^[s] (.call fuel rem op o (k - (aL + aR)) ks) = .ret r.1 r.2 ks)
    (hFallCall : ∀ rem ks,
      let r := fFall rem
      r.2 ≤ rem ∧ ∃ s ≤ S * (rem - r.2) + 4,
        (argPrevStep par)^[s]
          (argPrevStep par (.ret .miss rem
            (.balOpList balNode fuel balFuel lo len w k ts mode aL aR sL op .miss [] :: ks))) =
          .ret r.1 r.2 ks)
    (os : List ℕ) (r : ℕ) (ks : List ArgPrevCont)
    {start : ArgPrevState}
    (first : argPrevStep par start = match os with
      | [] => .ret .miss r
          (.balOpList balNode fuel balFuel lo len w k ts mode aL aR sL op .miss [] :: ks)
      | o :: tail => .call fuel r op o (k - (aL + aR))
          (.balOpList balNode fuel balFuel lo len w k ts mode aL aR sL op .miss tail :: ks))
    (room : 2 * os.length + 5 ≤ S) :
    let target : PrevResult × ℕ := match argPrevList fOp r os with
      | (.hit j, rem) => (.hit (aL + aR + j), rem)
      | (.unknown, rem) => (.unknown, rem)
      | (.miss, rem) => fFall rem
    target.2 ≤ r + 1 ∧ ∃ s ≤ S * (r + 1 - target.2) + 1,
      (argPrevStep par)^[s] start = .ret target.1 target.2 ks := by
  let frame := ArgPrevCont.balOpList balNode fuel balFuel lo len w k ts mode aL aR sL op
  have run := Returns.candidates (par := par) (S := S) (query := fOp) (fallback := fFall)
    (off := aL + aR) (lim := k - (aL + aR)) (fuel := fuel) (node := op)
    frame (by intros; rfl) (by intros; rfl) hOpCall hFallCall os .miss .miss r ks
  refine Returns.search (frame := frame) run room ?_
  rw [first]
  cases os with
  | nil => exact Or.inl rfl
  | cons => exact Or.inr rfl

private theorem argPrevStep_balCall_exact {D : AugDag} (hD : D.ChildrenEarlier)
    (hB : D.WiresBounded)
    {K : DagCache} (hK : K.Valid D) {outSteps cap preSteps : ℕ}
    (hAll : AllNodesOk D K D.nodes.length outSteps cap preSteps)
    (hFam : AllNodesFamOk D K cap)
    {fuel balNode n op unit m : ℕ} {fam : AugFamily}
    (hbal : D.nodes[balNode]? = some (.balanced n op unit m fam))
    (hbalLt : balNode < D.nodes.length) (hopLt : op < fuel) (hfLen : fuel ≤ D.nodes.length)
    (hmPos : 0 < m)
    {ts : List ℕ}
    (hOpCall : ∀ rem u lim ks,
      let r := D.argPrevDesc K D.allGates D.nodes.length 4 fuel rem op u lim
      r.2 ≤ rem ∧ ∃ s ≤ (4 * cap + 5) * (rem - r.2) + 1,
        (argPrevStep ((D, K), (D.allGates, outSteps, cap, preSteps)))^[s]
          (.call fuel rem op u lim ks) = .ret r.1 r.2 ks) :
    let par : ArgPrevPar := ((D, K), (D.allGates, outSteps, cap, preSteps))
    let S := 4 * cap + 5
    ∀ bf rem lo len w k ks,
      1 ≤ len → lo + len ≤ m → 2 * len ≤ 2 ^ bf → bf ≤ dagBalFuel m →
      let target := dagBalArgPrev n fam (K.size op) (K.outputCount op) (K.arity op)
        (D.outDesc K D.nodes.length op)
        (fun r u lim => D.argPrevDesc K D.allGates D.nodes.length 4 fuel r op u lim)
        ts bf rem lo len w k
      target.2 ≤ rem ∧ ∃ s ≤ S * (rem - target.2) + 1,
        (argPrevStep par)^[s] (.balCall balNode fuel bf rem lo len w k ts ks) =
          .ret target.1 target.2 ks := by
  dsimp only
  set par : ArgPrevPar := ((D, K), (D.allGates, outSteps, cap, preSteps))
  set S := 4 * cap + 5
  have hOS : dagOutSteps D balNode ≤ outSteps := (hAll balNode hbalLt).1
  have hOopCap : K.outputCount op ≤ cap := by
    have hok := hFam balNode hbalLt _ hbal
    rcases hok.2 with hm0 | hle
    · omega
    · exact hle
  intro bf
  induction bf with
  | zero =>
    intro rem lo len w k ks _ _ _ _
    refine ⟨le_rfl, 1, by omega, ?_⟩
    rw [Function.iterate_one]; rfl
  | succ bf ih =>
    intro rem lo len w k ks hlen hlo hpow hbfLe
    cases rem with
    | zero =>
      refine ⟨le_rfl, 1, by omega, ?_⟩
      rw [Function.iterate_one]; rfl
    | succ r =>
      by_cases hk0 : k = 0
      · simp only [dagBalArgPrev, ite_eq_left hk0]
        refine ⟨by omega, 1, by omega, ?_⟩
        rw [Function.iterate_one]
        simp [argPrevStep, hk0]
      · by_cases hlen1 : len ≤ 1
        · simp only [dagBalArgPrev, ite_eq_right hk0, ite_eq_left hlen1]
          refine ⟨by omega, 1, by omega, ?_⟩
          rw [Function.iterate_one]
          simp [argPrevStep, par, hk0, hbal, hlen1]
        · set mid := len / 2
          set lenR := len - mid
          set sL := dagBalSize (K.size op) fam lo mid
          set sR := dagBalSize (K.size op) fam (lo + mid) lenR
          set oL := dagBalOutputs (K.outputCount op) fam lo mid
          set oR := dagBalOutputs (K.outputCount op) fam (lo + mid) lenR
          set aL := dagBalArity (K.arity op) fam lo mid
          set aR := dagBalArity (K.arity op) fam (lo + mid) lenR
          have hmidPos : 1 ≤ mid := by omega
          have hlenRPos : 1 ≤ lenR := by omega
          obtain ⟨hpowL, hpowR⟩ := dag_halves_le (by omega : 2 ≤ len) hpow
          have hoLCap : oL ≤ cap := by
            dsimp only [oL]; rw [bal_dagBalOutputs_eq hB hK hbal hmidPos (by omega)]; exact hOopCap
          have hoRCap : oR ≤ cap := by
            dsimp only [oR]
            rw [bal_dagBalOutputs_eq hB hK hbal hlenRPos (by omega)]; exact hOopCap
          have pre (start size count off : ℕ) (positive : 1 ≤ size)
              (fits : start + size ≤ m) (small : 2 * size ≤ 2 ^ bf) (bounded : count ≤ cap)
              (tg : ℕ) :
              balOutPreList D K outSteps cap D.nodes.length balNode bf start size tg count off =
              ((List.range count).filter fun o =>
                dagBalOut n fam (K.size op) (K.outputCount op) (D.outDesc K D.nodes.length op)
                  bf start size o == some tg).map (off + ·) := by
            unfold balOutPreList
            rw [Nat.min_eq_right bounded]
            congr 1
            refine List.filter_congr fun o _ => ?_
            rw [dagBalOutBounded_eq hD hB hK hbal hbalLt (by omega) le_rfl positive fits small
              (by omega) hOS]
          have hPreL := pre lo mid oL 0 hmidPos (by omega) hpowL hoLCap
          have hPreR := pre (lo + mid) lenR oR oL hlenRPos (by omega) hpowR hoRCap
          simp only [Nat.zero_add, List.map_id'] at hPreL
          -- A failed list search resumes in one of three modes, with four steps to spare.
          let resume := fun mode rem stk => argPrevStep par (.ret .miss rem
            (.balOpList balNode fuel bf lo len w k ts mode aL aR sL op .miss [] :: stk))
          let child := dagBalArgPrev n fam (K.size op) (K.outputCount op) (K.arity op)
            (D.outDesc K D.nodes.length op)
            (fun r u lim => D.argPrevDesc K D.allGates D.nodes.length 4 fuel r op u lim) ts bf
          have left := fun rem lim stk =>
            ih rem lo mid w lim stk hmidPos (by omega) hpowL (by omega)
          have right := fun rem u stk =>
            ih rem (lo + mid) lenR u (min aR (k - aL)) stk hlenRPos (by omega) hpowR (by omega)
          generalize hnext : argPrevStep par (.balCall balNode fuel (bf + 1) (r + 1)
            lo len w k ts ks) = next
          have step := hnext.symm
          simp only [argPrevStep, Function.comp_apply, par, hbal, dagBalArgPrev, ite_eq_right hk0,
            ite_eq_right hlen1]
            at step ⊢
          by_cases h1 : n + sL + sR ≤ w
          · rw [ite_eq_left h1] at step ⊢
            by_cases hkA : k ≤ aL + aR
            · rw [ite_eq_left hkA] at step ⊢
              exact Returns.done (hnext.trans step)
            · rw [ite_eq_right hkA] at step ⊢
              exact Returns.shift (by omega) (hOpCall r _ _ _) (hnext.trans step)
          · rw [ite_eq_right h1] at step ⊢
            by_cases h2 : n + sL ≤ w
            · set os := if k ≤ aL + aR then []
                else balOutPreList D K outSteps cap D.nodes.length balNode bf (lo + mid) lenR
                  (w - sL) oR oL
              have hosLen : os.length ≤ cap := by
                dsimp only [os]; split_ifs
                · simp
                · exact balOutPreList_length_le ..
              have hFall : ∀ rem stk, Returns par S rem stk (resume 0 rem stk)
                  (if k ≤ aL then (.miss, rem) else
                    let ans := child rem (lo + mid) lenR (w - sL) (min aR (k - aL))
                    (ans.1.shift aL, ans.2)) 4 := by
                intro rem stk
                by_cases hkL : k ≤ aL
                · rw [ite_eq_left hkL]
                  exact ⟨le_rfl, 0, Nat.zero_le _, by
                    simp [resume, argPrevStep, ArgPrevState.resume, PrevResult.max, hkL]⟩
                · rw [ite_eq_right hkL]
                  obtain ⟨le, steps, time, run⟩ := right rem (w - sL) (.shift aL :: stk)
                  refine ⟨le, steps + 1, ?_, ?_⟩
                  · dsimp only [child]
                    omega
                  · rw [Function.iterate_succ_apply']
                    simp only [resume, argPrevStep, ArgPrevState.resume, prevResult_max_miss_left,
                      hkL, ↓reduceIte, mid, lenR] at run ⊢
                    rw [run]
              rw [ite_eq_left h2] at step ⊢
              rw [← hPreR (w - sL), argPrevList_skip]
              refine argPrevStep_balList_start (S := S)
                (fOp := fun r1 u => D.argPrevDesc K D.allGates D.nodes.length 4 fuel r1 op u
                  (k - (aL + aR)))
                (fun r1 o ks1 => hOpCall r1 o (k - (aL + aR)) ks1) hFall os r ks ?_ (by omega)
              rw [ite_eq_left hoRCap] at step
              exact hnext.trans step
            · rw [ite_eq_right h2] at step ⊢
              by_cases h3 : n ≤ w
              · set os := if k ≤ aL + aR then []
                  else balOutPreList D K outSteps cap D.nodes.length balNode bf lo mid w oL 0
                have hosLen : os.length ≤ cap := by
                  dsimp only [os]; split_ifs
                  · simp
                  · exact balOutPreList_length_le ..
                have hFall : ∀ rem stk, Returns par S rem stk (resume 1 rem stk)
                    (child rem lo mid w (min k aL)) 4 := by
                  intro rem stk
                  obtain ⟨le, steps, time, run⟩ := left rem (min k aL) stk
                  exact ⟨le, steps, time.trans (Nat.add_le_add_left (by decide : 1 ≤ 4) _), run⟩
                rw [ite_eq_left h3] at step ⊢
                rw [← hPreL w, argPrevList_skip]
                refine argPrevStep_balList_start (S := S)
                  (fOp := fun r1 u => D.argPrevDesc K D.allGates D.nodes.length 4 fuel r1 op u
                    (k - (aL + aR)))
                  (fun r1 o ks1 => hOpCall r1 o (k - (aL + aR)) ks1) hFall os r ks ?_ (by omega)
                rw [ite_eq_left hoLCap] at step
                exact hnext.trans step
              · rw [ite_eq_right h3] at step ⊢
                by_cases hts : (!(ts.any fun t => decide (lo ≤ t ∧ t < lo + len))) = true
                · rw [ite_eq_left hts] at step ⊢
                  exact Returns.done (hnext.trans step)
                · set os := if k ≤ aL + aR then []
                    else
                      balOutPreList D K outSteps cap D.nodes.length balNode bf lo mid w oL 0 ++
                      balOutPreList D K outSteps cap D.nodes.length balNode bf (lo + mid) lenR w oR
                        oL
                  have hosLen : os.length ≤ 2 * cap := by
                    dsimp only [os]; split_ifs
                    · simp
                    · rw [List.length_append]
                      have := balOutPreList_length_le D K outSteps cap D.nodes.length balNode bf
                        lo mid w oL 0
                      have := balOutPreList_length_le D K outSteps cap D.nodes.length balNode bf
                        (lo + mid) lenR w oR oL
                      omega
                  have hFall : ∀ rem stk, Returns par S rem stk (resume 2 rem stk)
                      (if k ≤ aL then child rem lo mid w k else
                        match child rem (lo + mid) lenR w (min aR (k - aL)) with
                        | (.hit j, rem2) => (.hit (aL + j), rem2)
                        | (.unknown, rem2) => (.unknown, rem2)
                        | (.miss, rem2) => child rem2 lo mid w aL) 4 := by
                    intro rem stk
                    by_cases hkL : k ≤ aL
                    · rw [ite_eq_left hkL]
                      obtain ⟨le, steps, time, run⟩ := left rem k stk
                      refine ⟨le, steps, time.trans (Nat.add_le_add_left (by decide : 1 ≤ 4) _), ?_⟩
                      simpa [resume, argPrevStep, ArgPrevState.resume, prevResult_max_miss_left,
                        hkL, mid] using run
                    · rw [ite_eq_right hkL]
                      have search := Returns.fallback (off := aL)
                        (right rem w (.balLeftFallback balNode fuel bf lo mid w aL ts :: stk))
                        (fun rem => left rem aL stk) (by intros; rfl)
                      simpa only [resume, argPrevStep, ArgPrevState.resume, Nat.reduceEqDiff,
                        prevResult_max_miss_left, ↓reduceIte, hkL, mid, lenR] using search
                  rw [ite_eq_right hts] at step ⊢
                  rw [← hPreL w, ← hPreR w, argPrevList_skip]
                  refine argPrevStep_balList_start (S := S)
                    (fOp := fun r1 u => D.argPrevDesc K D.allGates D.nodes.length 4 fuel r1 op u
                      (k - (aL + aR)))
                    (fun r1 o ks1 => hOpCall r1 o (k - (aL + aR)) ks1) hFall os r ks ?_ (by omega)
                  rw [ite_eq_left (And.intro hoLCap hoRCap)] at step
                  exact hnext.trans step

private theorem argPrevStep_call_exact {D : AugDag} (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    {K : DagCache} (hK : K.Valid D) {outSteps cap preSteps : ℕ}
    (hAll : AllNodesOk D K D.nodes.length outSteps cap preSteps)
    (hFam : AllNodesFamOk D K cap) :
    let par : ArgPrevPar := ((D, K), (D.allGates, outSteps, cap, preSteps))
    let S := 4 * cap + 5
    ∀ fuel rem i w k ks,
      fuel ≤ D.nodes.length → (fuel = 0 ∨ i < fuel) →
      let target := D.argPrevDesc K D.allGates D.nodes.length 4 fuel rem i w k
      target.2 ≤ rem ∧ ∃ s ≤ S * (rem - target.2) + 1,
        (argPrevStep par)^[s] (.call fuel rem i w k ks) = .ret target.1 target.2 ks := by
  dsimp only
  set par : ArgPrevPar := ((D, K), (D.allGates, outSteps, cap, preSteps))
  set S := 4 * cap + 5
  have room : 2 ≤ S := by omega
  intro fuel
  induction fuel with
  | zero =>
    intro rem i w k ks _ _
    refine ⟨le_rfl, 1, by omega, ?_⟩
    rw [Function.iterate_one]; rfl
  | succ f ih =>
    intro rem i w k ks hfLen hif
    have hiD : i < D.nodes.length := by omega
    cases rem with
    | zero =>
      refine ⟨le_rfl, 1, by omega, ?_⟩
      rw [Function.iterate_one]; rfl
    | succ r =>
      by_cases hk0 : k = 0
      · simp only [Dag.argPrevDesc, ite_eq_left hk0]
        refine Returns.done ?_
        simp [argPrevStep, hk0]
      · cases hx : D.nodes[i]? with
        | none =>
          simp only [Dag.argPrevDesc, ite_eq_right hk0, hx]
          refine Returns.done ?_
          simp [argPrevStep, par, hk0, hx]
        | some node =>
          have hch : ∀ j ∈ node.children, j < f := fun j hj => by
            have := hD.lt hx hj; omega
          -- Keep the step equation so we can split the machine and its specification together.
          generalize hnext : argPrevStep par (.call (f + 1) (r + 1) i w k ks) = next
          have step := hnext.symm
          cases node <;>
            simp only [Dag.argPrevDesc, argPrevStep, Function.comp_apply, par, ite_eq_right hk0,
              hx] at step ⊢
          case wire | subst | leaf | gen | propagate =>
            exact Returns.done (hnext.trans step)
          case pi n m fam =>
            have hvb : augFamilyValidBounds fam n m := hFam i hiD _ hx
            simp only [augFamilyInputMembersBounded_eq hvb,
              DagCodeFamilySums.memberSizeSum, DagCodeFamilySums.memberAritySum] at step ⊢
            split_ifs at step ⊢ <;> exact Returns.done (hnext.trans step)
          case append n c d =>
            have hc := hch c (by simp [DagNode.children])
            have hd := hch d (by simp [DagNode.children])
            split_ifs at step ⊢
            · exact Returns.call (ih r c _ _ ks (by omega) (Or.inr hc)) (by omega)
                (hnext.trans step)
            · exact Returns.done (hnext.trans step)
            · exact Returns.shift room (ih r d _ _ _ (by omega) (Or.inr hd)) (hnext.trans step)
            · exact Returns.call (ih r c _ _ ks (by omega) (Or.inr hc)) (by omega)
                (hnext.trans step)
            · have right := ih r d w (k - K.arity c) (.appFallback f c w (K.arity c) :: ks)
                (by omega) (Or.inr hd)
              have left := fun rem => ih rem c w (K.arity c) ks (by omega) (Or.inr hc)
              have search := Returns.fallback (off := K.arity c) right left (by intros; rfl)
              exact Returns.call search (by omega) (hnext.trans step)
          case parallel n p a b =>
            have ha := hch a (by simp [DagNode.children])
            have hb := hch b (by simp [DagNode.children])
            split_ifs at step ⊢ <;> first
              | exact Returns.done (hnext.trans step)
              | exact Returns.call (ih r a _ _ ks (by omega) (Or.inr ha)) (by omega)
                  (hnext.trans step)
              | exact Returns.shift room (ih r b _ _ _ (by omega) (Or.inr hb)) (hnext.trans step)
          case replicate n m c =>
            have hc := hch c (by simp [DagNode.children])
            split_ifs at step ⊢ <;> first
              | exact Returns.done (hnext.trans step)
              | exact Returns.shift room (ih r c _ _ _ (by omega) (Or.inr hc)) (hnext.trans step)
          case comp n d c =>
            have hc := hch c (by simp [DagNode.children])
            have hd := hch d (by simp [DagNode.children])
            set Ac := K.arity c
            split_ifs at step ⊢
            · exact Returns.done (hnext.trans step)
            · exact Returns.shift room (ih r d _ _ _ (by omega) (Or.inr hd)) (hnext.trans step)
            · exact Returns.call (ih r c _ _ ks (by omega) (Or.inr hc)) (by omega)
                (hnext.trans step)
            · have hcLtD : c < D.nodes.length := by omega
              have hExecC := (hAll c hcLtD).2
              have hPreEq : outPreimagesBounded D K D.allGates outSteps cap preSteps f c w =
                  some (D.outPreimagesDesc K D.allGates f c w) :=
                outPreimagesBounded_eq hExecC hc (by omega)
              rw [hPreEq] at step
              cases hpre : D.outPreimagesDesc K D.allGates f c w with
              | none =>
                have hPredEq : argPrevPredBounded 4 D K D.allGates outSteps D.nodes.length f d
                    [.out c none] w (D.outSupportDesc K f c w).1 (D.outSupportDesc K f c w).2
                    (k - Ac) =
                    D.argPrevPredDesc K D.allGates D.nodes.length f 4 d [.out c none] w
                      (D.outSupportDesc K f c w).1 (D.outSupportDesc K f c w).2 (k - Ac) :=
                  argPrevPredBounded_eq hD hB hK (fun j hj => (hAll j hj).1) rfl (by omega)
                    (Or.inr hd)
                    (by intro s hs; rw [List.mem_singleton] at hs; subst hs; exact hcLtD)
                simp only [hpre, hPredEq] at step
                dsimp only
                cases hpd : D.argPrevPredDesc K D.allGates D.nodes.length f 4 d [.out c none] w
                    (D.outSupportDesc K f c w).1 (D.outSupportDesc K f c w).2 (k - Ac) with
                | hit j | unknown =>
                  rw [hpd] at step
                  exact Returns.done (hnext.trans step)
                | miss =>
                  rw [hpd] at step
                  exact Returns.call (ih r c w Ac ks (by omega) (Or.inr hc)) (by omega)
                    (hnext.trans step)
              | some os =>
                have hosLen : os.length ≤ cap := by
                  have h := hExecC f w (preWireCap D K f w) [] hc (by omega)
                    (by unfold preWireCap; omega) (by unfold preWireCap; omega)
                  rw [hpre] at h; exact h.1
                have hosCap : ∀ o ∈ os, o ≤ preWireCap D K f w := by
                  intro o ho
                  have hspec := (outPreimagesDesc_spec hD hB hK f c hc w os hpre o).1 ho
                  have hlt : o < (D.code c).2.length := by
                    by_contra hge
                    rw [List.getElem?_eq_none (by omega)] at hspec; exact hge hspec.1
                  rw [← (hK c).2.1] at hlt
                  have cap := dagWireCap_outputCount_lt (D := D) (K := K) (j := c)
                  unfold preWireCap
                  omega
                let frame := ArgPrevCont.compList f c d w Ac (k - Ac)
                let query := fun r1 o => D.argPrevDesc K D.allGates D.nodes.length 4 f
                  r1 d o (k - Ac)
                let fallback := fun r1 =>
                  D.argPrevDesc K D.allGates D.nodes.length 4 f r1 c w Ac
                have miss : ∀ rem ks, Returns par S rem ks
                    (argPrevStep par (.ret .miss rem (frame .miss [] :: ks)))
                    (fallback rem) 4 := by
                  intro rem stk
                  obtain ⟨le, s, time, run⟩ := ih rem c w Ac stk (by omega) (Or.inr hc)
                  exact ⟨le, s, time.trans (Nat.add_le_add_left (by decide : 1 ≤ 4) _), run⟩
                have run := Returns.candidates (par := par) (S := S)
                  (query := query) (fallback := fallback) (off := Ac) (lim := k - Ac)
                  (fuel := f) (node := d) frame (by intros; rfl) (by intros; rfl)
                  (fun r o stk => ih r d o (k - Ac) stk (by omega) (Or.inr hd)) miss
                  os .miss .miss r ks
                have hguard : os.length ≤ cap ∧ os.all (fun o =>
                    decide (o ≤ preWireCap D K f w)) = true :=
                  ⟨hosLen, List.all_eq_true.2 fun o ho => decide_eq_true (hosCap o ho)⟩
                have first : argPrevStep par (.call (f + 1) (r + 1) i w k ks) =
                    argPrevStep par (.ret .miss r (frame .miss os :: ks)) := by
                  refine hnext.trans (step.trans ?_)
                  simp only [hpre, argPrevStep]
                  cases os <;> simp only [frame, ArgPrevState.resume, prevResult_max_miss_left,
                    ite_eq_left hguard]
                have search := Returns.search (frame := frame) run (by omega) (Or.inr first)
                cases os <;> exact search
          case balanced n op unit m fam =>
            have hop := hch op (by simp [DagNode.children])
            have hunit := hch unit (by simp [DagNode.children])
            by_cases hm0 : m = 0
            · simp only [ite_eq_left hm0] at step ⊢
              exact Returns.call (ih r unit w k ks (by omega) (Or.inr hunit)) (by omega)
                (hnext.trans step)
            · have hvb : augFamilyValidBounds fam n m := (hFam i hiD _ hx).1
              simp only [ite_eq_right hm0, augFamilyInputMembersBounded_eq hvb] at step ⊢
              exact Returns.call
                (argPrevStep_balCall_exact hD hB hK hAll hFam hx hiD
                  hop (by omega) (by omega)
                  (fun r1 u lim ks1 => ih r1 op u lim ks1 (by omega) (Or.inr hop))
                  (dagBalFuel m) r 0 m w k ks (by omega) (by omega)
                  (two_mul_le_two_pow_dagBalFuel m) le_rfl) (by omega) (hnext.trans step)

/-- Exact agreement of `argPrevBounded` with `(D.argPrevDesc K D.allGates D.nodes.length 4 ...).1`
under `AllNodesOk` and `AllNodesFamOk`. -/
theorem argPrevBounded_eq {D : AugDag} (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    {K : DagCache} (hK : K.Valid D) {outSteps cap preSteps fuel rem i w k : ℕ}
    (hAll : AllNodesOk D K D.nodes.length outSteps cap preSteps)
    (hFam : AllNodesFamOk D K cap)
    (hfLen : fuel ≤ D.nodes.length) (hif : fuel = 0 ∨ i < fuel) :
    argPrevBounded D K D.allGates outSteps cap preSteps fuel rem i w k =
      (D.argPrevDesc K D.allGates D.nodes.length 4 fuel rem i w k).1 := by
  unfold argPrevBounded
  dsimp only
  obtain ⟨_, s, hs, hrun⟩ :=
    argPrevStep_call_exact hD hB hK hAll hFam fuel rem i w k [] hfLen hif
  have hsteps : s ≤ (4 * cap + 5) * rem + 1 :=
    hs.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) _)
  rw [iterate_add_of_fixed _ hrun rfl hsteps]

/-! #### Polynomial-time computability of `argPrevStep` and `argPrevBounded` -/

/-- Testing the head and tail dispatches exactly the same way as matching on the candidates. -/
private theorem dispatch_eq_match (bn fuel bf r lo len w k : ℕ) (ts : List ℕ)
    (mode aL aR sL op : ℕ) (ks : List ArgPrevCont) (os : List ℕ) :
    (if os.isEmpty then ArgPrevState.ret .miss r
       (.balOpList bn fuel bf lo len w k ts mode aL aR sL op .miss [] :: ks)
     else .call fuel r op (os.headD 0) (k - (aL + aR))
       (.balOpList bn fuel bf lo len w k ts mode aL aR sL op .miss os.tail :: ks)) =
    match os with
    | [] => ArgPrevState.ret .miss r
        (.balOpList bn fuel bf lo len w k ts mode aL aR sL op .miss [] :: ks)
    | o :: tail => .call fuel r op o (k - (aL + aR))
        (.balOpList bn fuel bf lo len w k ts mode aL aR sL op .miss tail :: ks) := by
  cases os <;> rfl

private theorem resume_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {val : γ → PrevResult} {off rem : γ → ℕ} {ks : γ → List ArgPrevCont}
    {retry : γ → ArgPrevState}
    (hv : ComputableInPolyTime val encIn ePrevResult)
    (ho : ComputableInPolyTime off encIn encNat) (hr : ComputableInPolyTime rem encIn encUnary)
    (hk : ComputableInPolyTime ks encIn (encList eArgPrevCont))
    (hf : ComputableInPolyTime retry encIn eArgPrevState) :
    ComputableInPolyTime (fun x => ArgPrevState.resume (val x) (off x) (rem x) (ks x) (retry x))
      encIn eArgPrevState := by
  have h := (ePrevResult_elim_polyTime
    (eArgPrevState_ret_polyTime
      (ePrevResult_hit_polyTime (binary_add' (ho.comp (fst encIn encNat)) (snd encIn encNat)))
      (hr.comp (fst encIn encNat)) (hk.comp (fst encIn encNat)))
    (hf.comp (fst encIn encUnit))
    ((eArgPrevState_ret_polyTime (const (encOut := ePrevResult) .unknown)
      hr hk).comp (fst encIn encUnit))).comp (id'.prod hv)
  refine h.of_enc_eq fun x => ?_
  cases hval : val x <;> simp [hval, ArgPrevState.resume, ePrevResult_elim, ePrevResult_toSum]

private theorem augDag_nodeCount_polyTime {γ : Type} {encIn : γ ↪ List Bool} {D : γ → AugDag}
    (hD : ComputableInPolyTime D encIn eAugDag) :
    ComputableInPolyTime (fun x => (D x).nodes.length) encIn encUnary :=
  (ComputableInPolyTime.length eAugNode (encL := encList eAugNode)).comp
    (augDag_nodes_polyTime hD)

/-- Search the argument wires of one explicit code, including a generated family member. -/
private theorem wirePrev_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {code : γ → RawCode} {w k : γ → ℕ}
    (hc : ComputableInPolyTime code encIn encCode)
    (hw : ComputableInPolyTime w encIn encNat) (hk : ComputableInPolyTime k encIn encNat) :
    ComputableInPolyTime (fun x => listPrevIdx (argWires (code x)) (· == w x) (k x))
      encIn (encOption encNat) :=
  listPrevIdx_polyTime (P := fun x u => u == w x) (argWires_polyTime hc)
    (binary_beq' (snd _ _) (hw.comp (fst _ _))) hk

/-- Restrict the predecessor search to one member and translate its answer back to the
argument numbering of the family. -/
private theorem memberPrev_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {code : γ → RawCode} {w k off : γ → ℕ}
    (hc : ComputableInPolyTime code encIn encCode)
    (hw : ComputableInPolyTime w encIn encNat) (hk : ComputableInPolyTime k encIn encNat)
    (hoff : ComputableInPolyTime off encIn encNat) :
    ComputableInPolyTime (fun x => (listPrevIdx (argWires (code x)) (· == w x)
      (min (dagArity (code x).1) (k x - off x))).map (off x + ·)) encIn (encOption encNat) := by
  have ha := unary_to_binary.comp (dagArity_unary_polyTime (fst' hc))
  have hprev := wirePrev_polyTime hc hw (binary_min' ha (binary_sub' hk hoff))
  exact optionMapPair hprev (binary_add' (hoff.comp (fst _ _)) (snd _ _))

-- A propagation block picks a candidate before testing the search cutoff.
private theorem dagPropagatePrev_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {count w k : γ → ℕ} (hcnt : ComputableInPolyTime count encIn encNat)
    (hw : ComputableInPolyTime w encIn encNat) (hk : ComputableInPolyTime k encIn encNat) :
    ComputableInPolyTime (fun x => dagPropagatePrev (count x) (w x) (k x))
      encIn (encOption encNat) := by
  have h2c := binary_mul' (const 2) hcnt
  have h4c := binary_mul' (const 4) hcnt
  have hd0 := binary_sub' hw h2c
  have hpair := binary_mul' (const 4) (binary_div' hd0 (const 2))
  have hcand := ite_decide (binary_lt' hw hcnt)
    ((optionSome encNat).comp (binary_add' (binary_mul' (const 4) hw) (const 2)))
    (ite_decide (binary_lt' hw h2c)
      ((optionSome encNat).comp (binary_mul' (const 4) (binary_sub' hw hcnt)))
      (ite_decide (binary_lt' hw h4c)
        (ite_decide (binary_beq' (binary_mod' hd0 (const 2)) (const 0))
          ((optionSome encNat).comp (binary_add' hpair (const 1)))
          ((optionSome encNat).comp (binary_add' hpair (const 3))))
        (const (encOut := encOption encNat) none)))
  have hres := optionElimPair hcand (const (encOut := encOption encNat) none)
    (ite_decide (binary_lt' (snd _ _) (binary_min' (hk.comp (fst _ _))
        (h4c.comp (fst _ _))))
      ((optionSome encNat).comp (snd _ _)) (const (encOut := encOption encNat) none))
  refine hres.of_enc_eq fun x => ?_
  simp only [dagPropagatePrev, Function.comp_apply]
  cases (if w x < count x then _ else _) <;> rfl

private abbrev encArgCall :=
  encProd eArgPrevPar (encProd encUnary (encProd encUnary (encProd encUnary
    (encProd encNat (encProd encNat (encList eArgPrevCont))))))

/-- Dispatch an ordinary predecessor query on the descriptor of its DAG node. -/
private theorem argPrevStep_call_polyTime :
    ComputableInPolyTime (fun p : ArgPrevPar ×
        (ℕ × ℕ × ℕ × ℕ × ℕ × List ArgPrevCont) =>
      let (f, r, i, w, k, ks) := p.2
      argPrevStep p.1 (.call f r i w k ks))
      encArgCall eArgPrevState := by
  poly_fields ⟨⟨⟨hD1, hK1⟩, _⟩, hf, hr, hi, _, hk, hks⟩ from encArgCall
  have hf' := unary_sub' hf (const 1)
  have hr' := unary_sub' hr (const 1)
  have hget := ComputableInPolyTime.getElem? (encA := eAugNode) (augDag_nodes_polyTime hD1) hi
  have hmiss := eArgPrevState_ret_polyTime (const (encOut := ePrevResult) .miss) hr' hks
  have hunk := eArgPrevState_ret_polyTime (const (encOut := ePrevResult) .unknown) hr' hks
  let encN := encProd encArgCall eAugNode
  poly_fields ⟨hp2, hnd⟩ from encN
  have hK2 := hK1.comp hp2
  have hf2 := hf'.comp hp2
  have hr2 := hr'.comp hp2
  poly_fields ⟨_, _, _, hi2, hw2, hk2, hks2⟩ := hp2
  have hmiss2 := hmiss.comp hp2
  have hunk2 := hunk.comp hp2
  have helim := (eAugNodeData_elim_polyTime
      -- 1. leaf (n, cd)
      (by
        poly_fields ⟨hp3, _, hcd⟩ from encProd encN (encProd encNat encCode)
        have hlp := wirePrev_polyTime hcd (hw2.comp hp3) (hk2.comp hp3)
        exact eArgPrevState_ret_polyTime (prevResult_ofOption_polyTime hlp) (hr2.comp hp3)
          (hks2.comp hp3))
      -- 2. gen (n, fam, t)
      (by
        poly_fields ⟨hp3, _, hfam, ht⟩ from
          encProd encN (encProd encNat (encProd eAugFamily encNat))
        have hcd := augFamily_memberCode_polyTime hfam ht
        have hlp := wirePrev_polyTime hcd (hw2.comp hp3) (hk2.comp hp3)
        exact eArgPrevState_ret_polyTime (prevResult_ofOption_polyTime hlp) (hr2.comp hp3)
          (hks2.comp hp3))
      -- 3. comp (n, d, c)
      (by
        let encCmp := encProd encN (encProd encNat (encProd encUnary encUnary))
        poly_fields ⟨hp3, hn, hd, hc⟩ from encCmp
        poly_fields ⟨⟨⟨hD3, hK3⟩, hAG3, hOS3, hcap3, hPS3⟩, _, _, _, hw3, hk3, hks3⟩ :=
          hp2.comp hp3
        have hf3 := hf2.comp hp3
        have hr3 := hr2.comp hp3
        have hAc := dagCache_arity_polyTime hK3 hc
        have hsc := dagCache_size_polyTime hK3 hc
        have hoc := dagCache_outputCount_polyTime hK3 hc
        have hbr1 := ite_decide (binary_le' hk3 hAc) (hmiss2.comp hp3)
          (eArgPrevState_call_polyTime hf3 hr3 hd
            (binary_add' hoc (binary_sub' hw3 (binary_add' hn hsc)))
            (binary_sub' hk3 hAc) (cons' (eArgPrevCont_shift_polyTime hAc) hks3))
        have hbr2 := eArgPrevState_call_polyTime hf3 hr3 hc hw3 hk3 hks3
        have hpre := outPreimagesBounded_polyTime hD3 hK3 hAG3 hOS3 hcap3 hPS3 hf3 hc hw3
        have hsup := outSupportDesc_polyTime hD3 hK3 hf3 hc hw3
        have hlenD := augDag_nodeCount_polyTime hD3
        have hpred := argPrevPredBounded_polyTime 4 hD3 hK3 hAG3 hOS3 hlenD hf3 hd
          (cons' (ePredStep_out_polyTime hc (const (encOut := encOption encNat) none))
            (const (encOut := encList ePredStep) []))
          hw3 (fst' hsup) (snd' hsup) (binary_sub' hk3 hAc)
        have hretry := eArgPrevState_call_polyTime hf3 hr3 hc hw3 hAc hks3
        have hSomeNone := resume_polyTime hpred hAc hr3 hks3 hretry
        poly_fields ⟨hq, hos⟩ from encProd encCmp (encList encNat)
        have hwcap := preWireCap_polyTime (hD3.comp hq) (hK3.comp hq) (hf3.comp hq)
          (hw3.comp hq)
        have hlenOs : ComputableInPolyTime (fun p => p.2.length)
            (encProd encCmp (encList encNat)) encUnary := by fun_prop
        have hall : ComputableInPolyTime
            (fun p => p.2.all fun o => decide (o ≤ preWireCap p.1.1.1.1.1.1
              p.1.1.1.1.1.2 (p.1.1.1.2.1 - 1) p.1.1.1.2.2.2.2.1))
            (encProd encCmp (encList encNat)) encBool :=
          allWithInput hos (binary_le' (snd _ _) (hwcap.comp (fst _ _)))
        have hguard := bool_and' (unary_le' hlenOs (hcap3.comp hq)) hall
        have ho0 := listHeadDWithInput hos (const 0)
        have hos' := (listTail encNat).comp hos
        have hconsBr := hguard.ite
          (eArgPrevState_call_polyTime (hf3.comp hq) (hr3.comp hq) (hd.comp hq) ho0
            (binary_sub' (hk3.comp hq) (hAc.comp hq))
            (cons' (eArgPrevCont_compList_polyTime (hf3.comp hq) (hc.comp hq) (hd.comp hq)
              (hw3.comp hq) (hAc.comp hq) (binary_sub' (hk3.comp hq) (hAc.comp hq))
              (const (encOut := ePrevResult) .miss) hos') (hks3.comp hq)))
          ((hunk2.comp hp3).comp hq)
        have hSomeSome := ((listIsEmpty' encNat).comp hos).ite (hretry.comp hq) hconsBr
        have hSome := optionElimPair (snd encCmp (encOption (encList encNat)))
          (hSomeNone.comp (fst encCmp (encOption (encList encNat))))
          (hSomeSome.comp (((fst encCmp (encOption (encList encNat))).comp
            (fst _ _)).prod (snd _ _)))
        have hbr3 := optionElimPair hpre (hunk2.comp hp3) hSome
        exact ite_decide (binary_le' (binary_add' hn hsc) hw3) hbr1
          (ite_decide (binary_le' hk3 hAc) hbr2 hbr3))
      -- 4. append (n, c, d)
      (by
        poly_fields ⟨hp3, hn, hc, hd⟩ from
          encProd encN (encProd encNat (encProd encUnary encUnary))
        have hAc := dagCache_arity_polyTime (hK2.comp hp3) hc
        have hsc := dagCache_size_polyTime (hK2.comp hp3) hc
        have hw3 := hw2.comp hp3; have hk3 := hk2.comp hp3
        have hf3 := hf2.comp hp3; have hr3 := hr2.comp hp3; have hks3 := hks2.comp hp3
        have hbr1 := eArgPrevState_call_polyTime hf3 hr3 hc hw3 (binary_min' hk3 hAc) hks3
        have hbr2 := ite_decide (binary_le' hk3 hAc) (hmiss2.comp hp3)
          (eArgPrevState_call_polyTime hf3 hr3 hd (binary_sub' hw3 hsc) (binary_sub' hk3 hAc)
            (cons' (eArgPrevCont_shift_polyTime hAc) hks3))
        have hbr3 := ite_decide (binary_le' hk3 hAc)
          (eArgPrevState_call_polyTime hf3 hr3 hc hw3 hk3 hks3)
          (eArgPrevState_call_polyTime hf3 hr3 hd hw3 (binary_sub' hk3 hAc)
            (cons' (eArgPrevCont_appFallback_polyTime hf3 hc hw3 hAc) hks3))
        exact (bool_and' (binary_le' hn hw3) (binary_lt' hw3 (binary_add' hn hsc))).ite
          hbr1 (ite_decide (binary_le' (binary_add' hn hsc) hw3) hbr2 hbr3))
      -- 5. replicate (n, m, c)
      (by
        poly_fields ⟨hp3, hn, hm, hc⟩ from encProd encN (encProd encNat (encProd encNat encUnary))
        have hAc := dagCache_arity_polyTime (hK2.comp hp3) hc
        have hsc := dagCache_size_polyTime (hK2.comp hp3) hc
        have hf3 := hf2.comp hp3; have hr3 := hr2.comp hp3
        have hw3 := hw2.comp hp3; have hk3 := hk2.comp hp3; have hks3 := hks2.comp hp3
        have hq1 := binary_div' hw3 hn; have hu1 := binary_mod' hw3 hn
        have hbr1 := ite_decide (binary_beq' hn (const 0)) (hmiss2.comp hp3)
          (ite_decide (binary_le' hk3 (binary_mul' hq1 hAc)) (hmiss2.comp hp3)
            (eArgPrevState_call_polyTime hf3 hr3 hc hu1
              (binary_min' hAc (binary_sub' hk3 (binary_mul' hq1 hAc)))
              (cons' (eArgPrevCont_shift_polyTime (binary_mul' hq1 hAc)) hks3)))
        have hq2 := binary_div' (binary_sub' hw3 (binary_mul' hm hn)) hsc
        have hu2 := binary_add' hn (binary_mod' (binary_sub' hw3 (binary_mul' hm hn)) hsc)
        have hbr2 := ite_decide (binary_beq' hsc (const 0)) (hmiss2.comp hp3)
          ((bool_or' (binary_le' hm hq2) (binary_le' hk3 (binary_mul' hq2 hAc))).ite
            (hmiss2.comp hp3)
            (eArgPrevState_call_polyTime hf3 hr3 hc hu2
              (binary_min' hAc (binary_sub' hk3 (binary_mul' hq2 hAc)))
              (cons' (eArgPrevCont_shift_polyTime (binary_mul' hq2 hAc)) hks3)))
        exact (bool_or' (binary_beq' hAc (const 0)) (binary_beq' hm (const 0))).ite
          (hmiss2.comp hp3)
          (ite_decide (binary_lt' hw3 (binary_mul' hm hn)) hbr1 hbr2))
      -- 6. parallel (n, p, a, b)
      (by
        poly_fields ⟨hp3, hn, hp, ha, hb⟩ from
          encProd encN (encProd encNat (encProd encNat (encProd encUnary encUnary)))
        have hAa := dagCache_arity_polyTime (hK2.comp hp3) ha
        have hsa := dagCache_size_polyTime (hK2.comp hp3) ha
        have hw3 := hw2.comp hp3; have hk3 := hk2.comp hp3
        have hf3 := hf2.comp hp3; have hr3 := hr2.comp hp3; have hks3 := hks2.comp hp3
        have hbr1 := eArgPrevState_call_polyTime hf3 hr3 ha hw3 (binary_min' hk3 hAa) hks3
        have hbr2 := ite_decide (binary_le' hk3 hAa) (hmiss2.comp hp3)
          (eArgPrevState_call_polyTime hf3 hr3 hb (binary_sub' hw3 hn) (binary_sub' hk3 hAa)
            (cons' (eArgPrevCont_shift_polyTime hAa) hks3))
        have hbr3 := eArgPrevState_call_polyTime hf3 hr3 ha (binary_sub' hw3 hp)
          (binary_min' hk3 hAa) hks3
        have hbr4 := ite_decide (binary_le' hk3 hAa) (hmiss2.comp hp3)
          (eArgPrevState_call_polyTime hf3 hr3 hb (binary_sub' (binary_sub' hw3 hn) hsa)
            (binary_sub' hk3 hAa) (cons' (eArgPrevCont_shift_polyTime hAa) hks3))
        exact ite_decide (binary_lt' hw3 hn) hbr1
          (ite_decide (binary_lt' hw3 (binary_add' hn hp)) hbr2
            (ite_decide (binary_lt' hw3 (binary_add' (binary_add' hn hp) hsa)) hbr3 hbr4)))
      -- 7. wire
      (hmiss2.comp (fst encN _))
      -- 8. subst
      (hmiss2.comp (fst encN _))
      -- 9. pi (n, m, fam)
      (by
        let encPi := encProd encN (encProd encNat (encProd encNat eAugFamily))
        poly_fields ⟨hp3, hn, hm, hfam⟩ from encPi
        poly_fields ⟨_, _, _, _, hw3, hk3, hks3⟩ := hp2.comp hp3
        have hr3 := hr2.comp hp3
        have hg := binary_sub' hw3 hn
        have ht := dagLocate_polyTime hfam hm hg
          (augFamily_sizeSum_polyTime (fst eAugFamily encNat) (snd eAugFamily encNat))
        have haOff := augFamily_aritySum_polyTime hfam ht
        have hsOff := augFamily_sizeSum_polyTime hfam ht
        have hmem := augFamily_memberCode_polyTime hfam ht
        have hmap1 := memberPrev_polyTime hmem (binary_sub' hw3 hsOff) hk3 haOff
        have hbr1 := ite_decide (binary_lt' hg (augFamily_sizeSum_polyTime hfam hm))
          (ite_decide (binary_le' hk3 haOff) (hmiss2.comp hp3)
            (eArgPrevState_ret_polyTime (prevResult_ofOption_polyTime hmap1) hr3 hks3))
          (hmiss2.comp hp3)
        have htsRaw := augFamily_inputMembersBounded_polyTime hfam hn hm hw3
        have hts := filterWithInput htsRaw (test := fun q t => decide (t < q.2.2.1))
          (binary_lt' (snd encPi encNat) (hm.comp (fst encPi encNat)))
        have hmapTs : ComputableInPolyTime
            (fun q => ((augFamilyInputMembersBounded q.2.2.2 q.2.1 q.2.2.1
                q.1.1.2.2.2.2.1).filter (· < q.2.2.1)).map fun t =>
              let aOff := q.2.2.2.aritySum t
              if q.1.1.2.2.2.2.2.1 ≤ aOff then none
              else
                let mem := DagCodeFamily.member q.2.2.2 t
                (listPrevIdx (argWires mem) (· == q.1.1.2.2.2.2.1)
                  (min (dagArity mem.1) (q.1.1.2.2.2.2.2.1 - aOff))).map (aOff + ·))
            encPi (encList (encOption encNat)) := by
          refine mapWithInput hts ?_
          poly_fields ⟨hq, ht'⟩ from encProd encPi encNat
          have haOff' := augFamily_aritySum_polyTime (hfam.comp hq) ht'
          have hmem' := augFamily_memberCode_polyTime (hfam.comp hq) ht'
          have hsh' := memberPrev_polyTime hmem' (hw3.comp hq) (hk3.comp hq) haOff'
          exact ite_decide (binary_le' (hk3.comp hq) haOff')
            (const (encOut := encOption encNat) none) hsh'
        have hbr2 := eArgPrevState_ret_polyTime
          (prevResult_ofOption_polyTime (maxOptList_polyTime hmapTs)) hr3 hks3
        exact ite_decide (binary_le' hn hw3) hbr1 hbr2)
      -- balanced (n, op, unit, m, fam)
      (by
        let encBal := encProd encN
          (encProd encNat (encProd encUnary (encProd encUnary (encProd encNat eAugFamily))))
        poly_fields ⟨hp3, hn, _, hunit, hm, hfam⟩ from encBal
        have hf3 := hf2.comp hp3; have hr3 := hr2.comp hp3; have hi3 := hi2.comp hp3
        have hw3 := hw2.comp hp3; have hk3 := hk2.comp hp3; have hks3 := hks2.comp hp3
        have htsRaw := augFamily_inputMembersBounded_polyTime hfam hn hm hw3
        have htsFilt := filterWithInput htsRaw (test := fun q t => decide (t < q.2.2.2.2.1))
          (binary_lt' (snd encBal encNat) (hm.comp (fst encBal encNat)))
        have hts := ite_decide (binary_lt' hw3 hn) htsFilt (const [])
        exact ite_decide (binary_beq' hm (const 0))
          (eArgPrevState_call_polyTime hf3 hr3 hunit hw3 hk3 hks3)
          (eArgPrevState_balCall_polyTime hi3 hf3 (dagBalFuel_polyTime hm) hr3
            (const 0) hm hw3 hk3 hts hks3))
      -- propagate (count)
      (by
        poly_fields ⟨hp3, hcnt⟩ from encProd encN encNat
        have hp := dagPropagatePrev_polyTime hcnt (hw2.comp hp3) (hk2.comp hp3)
        exact eArgPrevState_ret_polyTime (prevResult_ofOption_polyTime hp)
          (hr2.comp hp3) (hks2.comp hp3))).comp
      (id'.prod (augNodeToData_polyTime hnd))
  have hnodeCase := optionElimPair hget hmiss helim
  have hfull := ite_decide (prev_unary_isZero hf)
    (eArgPrevState_ret_polyTime (const (encOut := ePrevResult) .unknown) hr hks)
    (ite_decide (prev_unary_isZero hr)
      (eArgPrevState_ret_polyTime (const (encOut := ePrevResult) .unknown) (const 0) hks)
      (ite_decide (binary_beq' hk (const 0)) hmiss hnodeCase))
  refine hfull.of_enc_eq fun p => ?_
  apply congrArg eArgPrevState
  rcases p with ⟨par, ⟨f, r, i, w, k, ks⟩⟩
  cases f with
  | zero => rfl
  | succ f' =>
    cases r with
    | zero => rfl
    | succ r' =>
      simp only [argPrevStep, Function.comp_apply, Nat.succ_ne_zero, ↓reduceIte,
        Nat.add_sub_cancel, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
      cases par.1.1.nodes[i]? with
      | none => rfl
      | some node =>
        cases node with
        | comp n d c =>
          simp only [Option.elim_some, augNodeToData, eAugNodeData_elim, eAugNodeData_toSum,
            Sum.elim_inl, Sum.elim_inr]
          cases outPreimagesBounded par.1.1 par.1.2 par.2.1 par.2.2.1 par.2.2.2.1 par.2.2.2.2
              f' c w with
          | none => rfl
          | some pre =>
            cases pre with
            | some os => cases os <;> rfl
            | none => rfl
        | _ => rfl

private abbrev encArgBal :=
  encProd eArgPrevPar
    (encProd encUnary (encProd encUnary (encProd encUnary (encProd encUnary
      (encProd encNat (encProd encNat (encProd encNat (encProd encNat
        (encProd (encList encNat) (encList eArgPrevCont))))))))))

/-- Read a balanced node and dispatch to its left child, right child or operator. -/
private theorem argPrevStep_balCall_polyTime :
    ComputableInPolyTime (fun p : ArgPrevPar ×
        (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ArgPrevCont) =>
      let (bn, f, bf, r, lo, len, w, k, ts, ks) := p.2
      argPrevStep p.1 (.balCall bn f bf r lo len w k ts ks))
      encArgBal eArgPrevState := by
  poly_fields ⟨⟨⟨hD1, _⟩, _⟩, hbn, _, hbf, hr, _, _, _, hk, _, hks⟩ from encArgBal
  have hbf' := unary_sub' hbf (const 1)
  have hr' := unary_sub' hr (const 1)
  have hget := ComputableInPolyTime.getElem? (encA := eAugNode) (augDag_nodes_polyTime hD1) hbn
  have hmiss := eArgPrevState_ret_polyTime (const (encOut := ePrevResult) .miss) hr' hks
  have hunk := eArgPrevState_ret_polyTime (const (encOut := ePrevResult) .unknown) hr' hks
  let encN := encProd encArgBal eAugNode
  poly_fields ⟨hp2, hnd⟩ from encN
  have hbal := eAugNodeData_balanced_payload?_polyTime.comp (augNodeToData_polyTime hnd)
  have hunk2 := hunk.comp hp2
  have helim := optionElimPair hbal hunk2 (by
      let encBD := encProd encN
        (encProd encNat (encProd encUnary (encProd encUnary (encProd encNat eAugFamily))))
      poly_fields ⟨hp3, hn, hop, _, _, hfam⟩ from encBD
      have hcall := hp2.comp hp3
      poly_fields ⟨⟨⟨hD3, hK3⟩, _, hOS3, hcap3, _⟩, hbn3, hf3, _, _,
        hlo3, hlen3, hw3, hk3, hts3, hks3⟩ := hcall
      have hbf3 := hbf'.comp hcall
      have hr3 := hr'.comp hcall
      have hlenD := augDag_nodeCount_polyTime hD3
      have hmem := augFamily_memberCode_polyTime hfam hlo3
      have hlp1 := wirePrev_polyTime hmem hw3 hk3
      have hbaseBr := eArgPrevState_ret_polyTime (prevResult_ofOption_polyTime hlp1) hr3 hks3
      have hmid := binary_div' hlen3 (const 2)
      have hlenR := binary_sub' hlen3 hmid
      have hloR := binary_add' hlo3 hmid
      have hsop := dagCache_size_polyTime hK3 hop
      have hoop := dagCache_outputCount_polyTime hK3 hop
      have haop := dagCache_arity_polyTime hK3 hop
      have hsL := dagBalSize_polyTime hsop hfam hlo3 hmid
      have hsR := dagBalSize_polyTime hsop hfam hloR hlenR
      have hoL := dagBalOutputs_polyTime hoop hfam hlo3 hmid
      have hoR := dagBalOutputs_polyTime hoop hfam hloR hlenR
      have haL := dagBalArity_polyTime haop hfam hlo3 hmid
      have haR := dagBalArity_polyTime haop hfam hloR hlenR
      have haLR := binary_add' haL haR
      have hcapB := unary_to_binary.comp hcap3
      have hbr1 := ite_decide (binary_le' hk3 haLR) (hmiss.comp hcall)
        (eArgPrevState_call_polyTime hf3 hr3 hop
          (binary_add' (binary_add' hoL hoR)
            (binary_sub' hw3 (binary_add' (binary_add' hn hsL) hsR)))
          (binary_sub' hk3 haLR) (cons' (eArgPrevCont_shift_polyTime haLR) hks3))
      let mkDisp (mVal : ℕ) {fOs : _}
          (hos : ComputableInPolyTime fOs encBD (encList encNat)) :=
        ((listIsEmpty' encNat).comp hos).ite
          (eArgPrevState_ret_polyTime (const (encOut := ePrevResult) .miss) hr3
            (cons' (eArgPrevCont_balOpList_polyTime hbn3 hf3 hbf3 hlo3 hlen3 hw3 hk3 hts3
              (const mVal) haL haR hsL hop (const (encOut := ePrevResult) .miss) (const []))
              hks3))
          (eArgPrevState_call_polyTime hf3 hr3 hop (listHeadDWithInput hos (const 0))
            (binary_sub' hk3 haLR)
            (cons' (eArgPrevCont_balOpList_polyTime hbn3 hf3 hbf3 hlo3 hlen3 hw3 hk3 hts3
              (const mVal) haL haR hsL hop (const (encOut := ePrevResult) .miss)
              ((listTail encNat).comp hos)) hks3))
      have hos0 := ite_decide (binary_le' hk3 haLR) (const [])
        (balOutPreList_polyTime hD3 hK3 hOS3 hcap3 hlenD hbn3 hbf3 hloR hlenR
          (binary_sub' hw3 hsL) hoR hoL)
      have hbr2 := ite_decide (binary_le' hoR hcapB) (mkDisp 0 hos0) (hunk2.comp hp3)
      have hos1 := ite_decide (binary_le' hk3 haLR) (const [])
        (balOutPreList_polyTime hD3 hK3 hOS3 hcap3 hlenD hbn3 hbf3 hlo3 hmid hw3 hoL (const 0))
      have hbr3 := ite_decide (binary_le' hoL hcapB) (mkDisp 1 hos1) (hunk2.comp hp3)
      have htsAny : ComputableInPolyTime
          (fun q => q.1.1.2.2.2.2.2.2.2.2.2.1.any fun t =>
            decide (q.1.1.2.2.2.2.2.1 ≤ t ∧ t < q.1.1.2.2.2.2.2.1 + q.1.1.2.2.2.2.2.2.1))
          encBD encBool :=
        anyWithInput hts3 (bool_and' (binary_le' (hlo3.comp (fst _ _)) (snd _ _))
          (binary_lt' (snd _ _) (binary_add' (hlo3.comp (fst _ _)) (hlen3.comp (fst _ _)))))
      have hos2 := ite_decide (binary_le' hk3 haLR) (const [])
        (append'
          (balOutPreList_polyTime hD3 hK3 hOS3 hcap3 hlenD hbn3 hbf3 hlo3 hmid hw3 hoL (const 0))
          (balOutPreList_polyTime hD3 hK3 hOS3 hcap3 hlenD hbn3 hbf3 hloR hlenR hw3 hoR hoL))
      have hbr4 := (bool_not.comp htsAny).ite (hmiss.comp hcall)
        ((bool_and' (binary_le' hoL hcapB) (binary_le' hoR hcapB)).ite
          (mkDisp 2 hos2) (hunk2.comp hp3))
      exact ite_decide (binary_le' hlen3 (const 1)) hbaseBr
        (ite_decide (binary_le' (binary_add' (binary_add' hn hsL) hsR) hw3) hbr1
          (ite_decide (binary_le' (binary_add' hn hsL) hw3) hbr2
            (ite_decide (binary_le' hn hw3) hbr3 hbr4))))
  have hnodeCase := optionElimPair hget hunk helim
  have hfull := ite_decide (prev_unary_isZero hbf)
    (eArgPrevState_ret_polyTime (const (encOut := ePrevResult) .unknown) hr hks)
    (ite_decide (prev_unary_isZero hr)
      (eArgPrevState_ret_polyTime (const (encOut := ePrevResult) .unknown) (const 0) hks)
      (ite_decide (binary_beq' hk (const 0)) hmiss hnodeCase))
  refine hfull.of_enc_eq fun p => ?_
  apply congrArg eArgPrevState
  rcases p with ⟨par, ⟨bn, f, bf, r, lo, len, w, k, ts, ks⟩⟩
  cases bf with
  | zero => rfl
  | succ bf' =>
    cases r with
    | zero => rfl
    | succ r' =>
      simp only [argPrevStep, Function.comp_apply, Nat.succ_ne_zero, ↓reduceIte,
        Nat.add_sub_cancel, Bool.and_eq_true, decide_eq_true_eq]
      cases par.1.1.nodes[bn]? with
      | none => rfl
      | some node =>
        cases node with
        | balanced _ _ _ _ _ =>
          simp only [Option.elim_some, augNodeToData, eAugNodeData_balanced_payload?,
            dispatch_eq_match]
          rfl
        | _ => rfl

private abbrev encArgRet :=
  encProd eArgPrevPar (encProd ePrevResult (encProd encUnary (encList eArgPrevCont)))

/-- Resume the pending continuation, if any, using the result of a child query. -/
private theorem argPrevStep_ret_polyTime :
    ComputableInPolyTime (fun p : ArgPrevPar × (PrevResult × ℕ × List ArgPrevCont) =>
      let (val, rem, ks) := p.2
      argPrevStep p.1 (.ret val rem ks))
      encArgRet eArgPrevState := by
  poly_fields ⟨_, hval, hrem, hks⟩ from encArgRet
  have hnilBr := eArgPrevState_ret_polyTime hval hrem (const [])
  have hk0 := listHeadDWithInput hks (const (.shift 0))
  have htl := (listTail eArgPrevCont).comp hks
  have hconsBr := (eArgPrevCont_elim_polyTime
    -- shift off
    (eArgPrevState_ret_polyTime
      (prevResult_shift_polyTime (snd encArgRet encNat) (hval.comp (fst encArgRet encNat)))
      (hrem.comp (fst encArgRet encNat)) (htl.comp (fst encArgRet encNat)))
    -- appFallback (fuel, c, w, Ac)
    (by
      let encA := encProd encArgRet (encProd encUnary (encProd encUnary (encProd encNat encNat)))
      poly_fields ⟨hp, hf, hc, hw, hAc⟩ from encA
      have hrem' := hrem.comp hp
      have htl' := htl.comp hp
      exact resume_polyTime (hval.comp hp) hAc hrem' htl'
        (eArgPrevState_call_polyTime hf hrem' hc hw hAc htl'))
    -- compList (fuel, c, d, w, Ac, lim, acc, os)
    (by
      let encCL := encProd encArgRet (encProd encUnary (encProd encUnary (encProd encUnary
        (encProd encNat (encProd encNat (encProd encNat
          (encProd ePrevResult (encList encNat))))))))
      poly_fields ⟨hp, hf, hc, hdN, hw, hAc, hlim, hacc, hos⟩ from encCL
      have hacc' := prevResult_max_polyTime hacc (hval.comp hp)
      have hrem' := hrem.comp hp; have htl' := htl.comp hp
      have hdone := resume_polyTime hacc' hAc hrem' htl'
        (eArgPrevState_call_polyTime hf hrem' hc hw hAc htl')
      have hmore := eArgPrevState_call_polyTime hf hrem' hdN
        (listHeadDWithInput hos (const 0)) hlim
        (cons' (eArgPrevCont_compList_polyTime hf hc hdN hw hAc hlim hacc'
          ((listTail encNat).comp hos)) htl')
      exact ((listIsEmpty' encNat).comp hos).ite hdone hmore)
    -- balOpList
    (by
      let encBO := encProd encArgRet (encProd encUnary (encProd encUnary (encProd encUnary
        (encProd encNat (encProd encNat (encProd encNat (encProd encNat
          (encProd (encList encNat) (encProd encUnary (encProd encNat (encProd encNat
            (encProd encNat (encProd encUnary (encProd ePrevResult (encList encNat)))))))))))))))
      poly_fields ⟨hp, hbn, hf, hbf, hlo, hlen, hw, hk, hts, hmode, haL, haR,
        hsL, hop, hacc, hos⟩ from encBO
      have hacc' := prevResult_max_polyTime hacc (hval.comp hp)
      have hrem' := hrem.comp hp; have htl' := htl.comp hp
      have haLR := binary_add' haL haR
      have hmid := binary_div' hlen (const 2)
      have hlenR := binary_sub' hlen hmid
      have hmissBr := ite_decide (prev_unary_isZero hmode)
        (ite_decide (binary_le' hk haL)
          (eArgPrevState_ret_polyTime (const (encOut := ePrevResult) .miss) hrem' htl')
          (eArgPrevState_balCall_polyTime hbn hf hbf hrem' (binary_add' hlo hmid) hlenR
            (binary_sub' hw hsL) (binary_min' haR (binary_sub' hk haL)) hts
            (cons' (eArgPrevCont_shift_polyTime haL) htl')))
        (ite_decide (binary_beq' (unary_to_binary.comp hmode) (const 1))
          (eArgPrevState_balCall_polyTime hbn hf hbf hrem' hlo hmid hw (binary_min' hk haL)
            hts htl')
          (ite_decide (binary_le' hk haL)
            (eArgPrevState_balCall_polyTime hbn hf hbf hrem' hlo hmid hw hk hts htl')
            (eArgPrevState_balCall_polyTime hbn hf hbf hrem' (binary_add' hlo hmid) hlenR hw
              (binary_min' haR (binary_sub' hk haL)) hts
              (cons' (eArgPrevCont_balLeftFallback_polyTime hbn hf hbf hlo hmid hw haL hts)
                htl'))))
      have hdone := resume_polyTime hacc' haLR hrem' htl' hmissBr
      have hmore := eArgPrevState_call_polyTime hf hrem' hop (listHeadDWithInput hos (const 0))
        (binary_sub' hk haLR)
        (cons' (eArgPrevCont_balOpList_polyTime hbn hf hbf hlo hlen hw hk hts hmode haL haR
          hsL hop hacc' ((listTail encNat).comp hos)) htl')
      exact ((listIsEmpty' encNat).comp hos).ite hdone hmore)
    -- balLeftFallback
    (by
      let encBL := encProd encArgRet (encProd encUnary (encProd encUnary (encProd encUnary
        (encProd encNat (encProd encNat (encProd encNat (encProd encNat (encList encNat))))))))
      poly_fields ⟨hp, hbn, hf, hbf, hlo, hmid, hw, haL, hts⟩ from encBL
      have hrem' := hrem.comp hp
      have htl' := htl.comp hp
      exact resume_polyTime (hval.comp hp) haL hrem' htl'
        (eArgPrevState_balCall_polyTime hbn hf hbf hrem' hlo hmid hw haL hts htl'))).comp
      (id'.prod hk0)
  exact (((listIsEmpty' eArgPrevCont).comp hks).ite hnilBr hconsBr).of_enc_eq fun p => by
    apply congrArg eArgPrevState
    rcases p with ⟨par, ⟨val, rem, ks⟩⟩
    cases ks with
    | nil => rfl
    | cons k0 ks' =>
      simp only [Function.comp_apply, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
        List.headD_cons, List.tail_cons, argPrevStep]
      cases k0 with
      | compList _ _ _ _ _ _ _ os | balOpList _ _ _ _ _ _ _ _ _ _ _ _ _ _ os =>
        cases os <;> rfl
      | _ => rfl

private theorem argPrevStep_polyTime :
    ComputableInPolyTime (fun p : ArgPrevPar × ArgPrevState => argPrevStep p.1 p.2)
      (encProd eArgPrevPar eArgPrevState) eArgPrevState := by
  have hall := eArgPrevState_elim_polyTime argPrevStep_call_polyTime
    argPrevStep_balCall_polyTime argPrevStep_ret_polyTime
  exact hall.of_enc_eq fun p => by
    apply congrArg eArgPrevState
    rcases p with ⟨par, st⟩
    cases st <;> rfl

/-- Only a successful predecessor search carries a binary payload. -/
private abbrev ResultBound (B : ℕ) (val : PrevResult) : Prop :=
  match val with
  | .hit j => j.size ≤ B
  | _ => True

private theorem ResultBound.mono {B C : ℕ} {val : PrevResult}
    (h : ResultBound B val) (le : B ≤ C) : ResultBound C val := by
  cases val with
  | hit _ => exact Nat.le_trans h le
  | miss | unknown => trivial

private theorem ResultBound.max {B : ℕ} {a b : PrevResult}
    (ha : ResultBound B a) (hb : ResultBound B b) : ResultBound B (a.max b) := by
  have pick : a.max b = a ∨ a.max b = b := by
    cases a <;> cases b <;> simp [PrevResult.max]
    omega
  rcases pick with h | h
  · exact h.symm ▸ ha
  · exact h.symm ▸ hb

private theorem ResultBound.lookup {B k : ℕ} {l : List ℕ} {P : ℕ → Bool}
    (h : k.size ≤ B) : ResultBound B (PrevResult.ofOption (listPrevIdx l P k)) := by
  cases e : listPrevIdx l P k with
  | none => trivial
  | some _ => exact (Nat.size_le_size (listPrevIdx_lt e).le).trans h

private theorem maxOptList_mem {l : List (Option ℕ)} {j : ℕ} (h : maxOptList l = some j) :
    some j ∈ l := by
  have pick (a b : Option ℕ) : maxOpt a b = a ∨ maxOpt a b = b := by
    cases a <;> cases b <;> simp [maxOpt]
    omega
  induction l with
  | nil => cases h
  | cons a l ih =>
    rw [maxOptList] at h
    rcases pick a (maxOptList l) with eq | eq
    · exact List.mem_cons.mpr (.inl (h.symm.trans eq))
    · exact List.mem_cons_of_mem _ (ih (eq.symm.trans h))

/-- Size bound invariant for `ArgPrevCont`. -/
private def argContOk (U B cap : ℕ) : ArgPrevCont → Prop
  | .shift off => off.size ≤ B
  | .appFallback fuel c w Ac => fuel ≤ U ∧ c ≤ U ∧ w.size ≤ B ∧ Ac.size ≤ B
  | .compList fuel c d w Ac lim acc os =>
    fuel ≤ U ∧ c ≤ U ∧ d ≤ U ∧ w.size ≤ B ∧ Ac.size ≤ B ∧ lim.size ≤ B ∧
    ResultBound B acc ∧
    os.length ≤ 2 * cap ∧ ∀ o ∈ os, o.size ≤ B
  | .balOpList balNode fuel balFuel lo len w k ts mode aL aR sL op acc os =>
    balNode ≤ U ∧ fuel ≤ U ∧ balFuel ≤ U ∧ (lo + len).size ≤ U ∧ w.size ≤ B ∧
    k.size ≤ B ∧ ts.length ≤ U ∧ (∀ t ∈ ts, t.size ≤ B) ∧ mode ≤ 2 ∧
    aL.size ≤ B ∧ aR.size ≤ B ∧ sL.size ≤ B ∧ op ≤ U ∧
    ResultBound B acc ∧
    os.length ≤ 2 * cap ∧ ∀ o ∈ os, o.size ≤ B
  | .balLeftFallback balNode fuel balFuel lo mid w aL ts =>
    balNode ≤ U ∧ fuel ≤ U ∧ balFuel ≤ U ∧ (lo + mid).size ≤ U ∧ w.size ≤ B ∧
    aL.size ≤ B ∧ ts.length ≤ U ∧ ∀ t ∈ ts, t.size ≤ B

private theorem argContOk_mono {U B₁ B₂ cap : ℕ} (hB : B₁ ≤ B₂) {k0 : ArgPrevCont}
    (h : argContOk U B₁ cap k0) : argContOk U B₂ cap k0 := by
  cases k0 <;> simp only [argContOk] at h ⊢ <;> grind only [→ ResultBound.mono]

private theorem ResultBound.length {B : ℕ} {r : PrevResult} (hr : ResultBound B r) :
    (ePrevResult r).length ≤ B + 4 := by
  cases r <;> simp only [ResultBound] at hr <;>
    enc_len [ePrevResult_apply, ePrevResult_toSum, encUnit_apply, length_encNat_eq_size]

/-- Pairing the list once or twice scales its encoded length by two or four. -/
private theorem length_argList_le {xs : List ℕ} {M B : ℕ} (r : ℕ) (hl : xs.length ≤ M)
    (hall : ∀ x ∈ xs, x.size ≤ B) :
    r * (encList encNat xs).length ≤ 2 * r * M * (B + 1) := by
  have h := length_encList_le_of_forall encNat xs B (fun x hx => by
    simpa only [length_encNat_eq_size] using hall x hx)
  have bound : (encList encNat xs).length ≤ M * (2 * (B + 1)) :=
    h.trans (Nat.mul_le_mul hl (by omega))
  exact (Nat.mul_le_mul_left r bound).trans_eq (by ring)

private theorem length_eArgPrevCont_le {U B cap : ℕ} {k0 : ArgPrevCont}
    (h : argContOk U B cap k0) :
    (eArgPrevCont k0).length ≤ 64 * U + 64 * B + 8 * U * (B + 1) + 16 * cap * (B + 1) + 80 := by
  cases k0 with
  | shift off =>
    simp only [argContOk] at h
    enc_len [eArgPrevCont_apply, eArgPrevCont_toSum, length_encNat_eq_size]
  | appFallback fuel c w Ac =>
    rcases h with ⟨h1, h2, h3, h4⟩
    enc_len [eArgPrevCont_apply, eArgPrevCont_toSum, length_encNat_eq_size]
  | compList fuel c d w Ac lim acc os =>
    rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    have haccL := h7.length
    have hosL : 4 * (encList encNat os).length ≤ 16 * cap * (B + 1) :=
      (length_argList_le 4 h8 h9).trans_eq (by ring)
    enc_len [eArgPrevCont_apply, eArgPrevCont_toSum, length_encNat_eq_size]
  | balOpList balNode fuel balFuel lo len w k ts mode aL aR sL op acc os =>
    rcases h with ⟨h1, h2, h3, h4, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩
    have hloU : lo.size ≤ U := (Nat.size_le_size (Nat.le_add_right lo len)).trans h4
    have hlenU : len.size ≤ U := (Nat.size_le_size (Nat.le_add_left len lo)).trans h4
    have htsL : 4 * (encList encNat ts).length ≤ 8 * U * (B + 1) := length_argList_le 4 h8 h9
    have haccL := h15.length
    have hosL : 4 * (encList encNat os).length ≤ 16 * cap * (B + 1) :=
      (length_argList_le 4 h16 h17).trans_eq (by ring)
    enc_len [eArgPrevCont_apply, eArgPrevCont_toSum, length_encNat_eq_size]
  | balLeftFallback balNode fuel balFuel lo mid w aL ts =>
    rcases h with ⟨h1, h2, h3, h4, h6, h7, h8, h9⟩
    have hloU : lo.size ≤ U := (Nat.size_le_size (Nat.le_add_right lo mid)).trans h4
    have hmidU : mid.size ≤ U := (Nat.size_le_size (Nat.le_add_left mid lo)).trans h4
    have htsL : 4 * (encList encNat ts).length ≤ 8 * U * (B + 1) := length_argList_le 4 h8 h9
    enc_len [eArgPrevCont_apply, eArgPrevCont_toSum, length_encNat_eq_size]

/-- After `s` steps at most `s` continuations have been pushed, and each fits the current
binary size allowance. -/
private structure ArgStackBound (s U B cap : ℕ) (ks : List ArgPrevCont) : Prop where
  depth : ks.length ≤ s
  frame : ∀ k ∈ ks, argContOk U (B + 2 * s) cap k

private theorem ArgStackBound.next {s U B cap : ℕ} {ks : List ArgPrevCont}
    (h : ArgStackBound s U B cap ks) : ArgStackBound (s + 1) U B cap ks :=
  ⟨h.depth.trans (Nat.le_succ _), fun k hk => argContOk_mono (by omega) (h.frame k hk)⟩

private theorem ArgStackBound.push {s U B cap : ℕ} {ks : List ArgPrevCont} {k : ArgPrevCont}
    (h : ArgStackBound s U B cap ks) (ok : argContOk U (B + 2 * (s + 1)) cap k) :
    ArgStackBound (s + 1) U B cap (k :: ks) :=
  ⟨Nat.succ_le_succ h.depth, List.forall_mem_cons.mpr ⟨ok, h.next.frame⟩⟩

/-- Invariant for `ArgPrevState` after `s` iterations of `argPrevStep`. -/
private def argStateOk (s U B cap : ℕ) : ArgPrevState → Prop
  | .call fuel rem i w k ks =>
    fuel ≤ U ∧ rem ≤ U ∧ i ≤ U ∧ w.size ≤ B + 2 * s ∧ k.size ≤ B + 2 * s ∧
    ArgStackBound s U B cap ks
  | .balCall balNode fuel balFuel rem lo len w k ts ks =>
    balNode ≤ U ∧ fuel ≤ U ∧ balFuel ≤ U ∧ rem ≤ U ∧
    (lo + len).size ≤ U ∧ w.size ≤ B + 2 * s ∧ k.size ≤ B + 2 * s ∧
    ts.length ≤ U ∧ (∀ t ∈ ts, t.size ≤ B + 2 * s) ∧
    ArgStackBound s U B cap ks
  | .ret val rem ks =>
    ResultBound (B + 2 * s) val ∧
    rem ≤ U ∧ ArgStackBound s U B cap ks

private theorem length_augFamilyInputMembersBounded_le (fam : AugFamily) (n m w : ℕ) :
    (augFamilyInputMembersBounded fam n m w).length ≤ (eAugFamily fam).length + 2 := by
  cases fam with
  | broadcastSources count k width =>
    unfold augFamilyInputMembersBounded
    dsimp only
    split_ifs
    · simp
    · simp only [List.length_map, List.length_range]
      have hw : width ≤ (eAugFamily (.broadcastSources count k width)).length := by
        enc_len [eAugFamily_apply, eAugFamily_toSum]
      omega
    · simp
    · simp
  | broadcastLinks count k width =>
    unfold augFamilyInputMembersBounded; dsimp only; split_ifs <;> simp
  | adjacentRow n' a w' =>
    unfold augFamilyInputMembersBounded; dsimp only; split_ifs <;> simp

private theorem size_dagBal_le {D : AugDag} {K : DagCache} {balNode n op unit m lo len : ℕ}
    {fam : AugFamily} (hbal : D.nodes[balNode]? = some (.balanced n op unit m fam)) :
    let B0 := (encList eAugNode D.nodes).length + (eDagCache K).length + 20
    (dagBalSize (K.size op) fam lo len).size ≤ lo.size + len.size + B0 ∧
    (dagBalOutputs (K.outputCount op) fam lo len).size ≤ lo.size + len.size + B0 ∧
    (dagBalArity (K.arity op) fam lo len).size ≤ lo.size + len.size + B0 := by
  have hfields := (payload_le_length_eAugNode _).trans
    (length_le_encList_of_mem eAugNode (List.mem_of_getElem? hbal))
  dsimp only at hfields
  have hsums := size_augFamily_sums_le fam (lo + len)
  -- Size and arity both accumulate the family contribution over the interval
  -- and one copy of the operator contribution for each internal node.
  have total {x z : ℕ} (y : ℕ) (hx : x.size ≤ (lo + len).size + (eAugFamily fam).length + 10)
      (hz : z.size ≤ (eDagCache K).length) :
      (x - y + (len - 1) * z).size ≤ lo.size + len.size +
        ((encList eAugNode D.nodes).length + (eDagCache K).length + 20) := by
    have := size_add_le_max lo len
    have := size_sub_le x y
    have := size_sub_le len 1
    have := size_mul_le (len - 1) z
    have := size_add_le_max (x - y) ((len - 1) * z)
    omega
  refine ⟨total _ hsums.1 (size_dagCache_size_le K op), ?_,
    total _ hsums.2.2 (size_dagCache_arity_le K op)⟩
  unfold dagBalOutputs
  simp only [DagCodeFamilySums.memberOutputSum]
  split_ifs
  · have := size_sub_le (fam.outputSum (lo + 1)) (fam.outputSum lo)
    have := (size_augFamily_sums_le fam (lo + 1)).2.1
    have := size_add_le_max lo 1
    have := Nat.size_one
    omega
  · have := size_dagCache_outputCount_le K op
    omega

-- Keep the three state transitions separate so that the return proof is independent
-- of the input DAG and its encoding bounds.
section StepBounds

variable {D : AugDag} {K : DagCache} {AG : List Bool} {outSteps cap preSteps s U B : ℕ}

private theorem argStateOk.ret_step {val : PrevResult} {rem : ℕ} {ks : List ArgPrevCont}
    (hok : argStateOk s U B cap (.ret val rem ks)) :
    argStateOk (s + 1) U B cap (argPrevStep ((D, K), AG, outSteps, cap, preSteps)
      (.ret val rem ks)) := by
  obtain ⟨hval, hrem, stack⟩ := hok
  have grow : B + 2 * s ≤ B + 2 * (s + 1) := by omega
  cases ks with
  | nil => exact ⟨hval.mono grow, hrem, stack.next⟩
  | cons k0 ks' =>
    obtain ⟨hk0Ok, htail⟩ := List.forall_mem_cons.mp stack.frame
    have rest : ArgStackBound s U B cap ks' :=
      ⟨(Nat.le_succ _).trans stack.depth, htail⟩
    -- Both explicit shifts and successful fallbacks add the enclosing offset.
    have finish {v : PrevResult} {off : ℕ}
        (hv : ResultBound (B + 2 * s) v) (hoff : off.size ≤ B + 2 * s + 1) :
        argStateOk (s + 1) U B cap (.ret (v.shift off) rem ks') := by
      refine ⟨?_, hrem, rest.next⟩
      cases v with
      | hit j =>
        refine (size_add_le_max off j).trans ?_
        rw [Nat.mul_succ, ← Nat.add_assoc]
        exact Nat.succ_le_succ (max_le hoff (Nat.le_succ_of_le hv))
      | miss | unknown => trivial
    have resume {v : PrevResult} {off : ℕ} {retry : ArgPrevState}
        (hv : ResultBound (B + 2 * s) v) (hoff : off.size ≤ B + 2 * s + 1)
        (hr : argStateOk (s + 1) U B cap retry) :
        argStateOk (s + 1) U B cap (.resume v off rem ks' retry) := by
      cases v with
      | hit _ | unknown => exact finish hv hoff
      | miss => exact hr
    cases k0 with
    | shift off => exact finish hval (Nat.le_succ_of_le hk0Ok)
    | appFallback fuel c w Ac =>
      rcases hk0Ok with ⟨hfU, hcU, hwSz, hAcSz⟩
      refine resume hval (Nat.le_succ_of_le hAcSz) ?_
      exact ⟨hfU, hrem, hcU, hwSz.trans grow, hAcSz.trans grow, rest.next⟩
    | compList fuel c d w Ac lim acc os =>
      rcases hk0Ok with ⟨hfU, hcU, hdU, hwSz, hAcSz, hlimSz, haccSz, hosLen, hosSz⟩
      have hacc' := ResultBound.max haccSz hval
      cases os with
      | cons o' os' =>
        refine ⟨hfU, hrem, hdU, (hosSz o' List.mem_cons_self).trans grow, hlimSz.trans grow,
          rest.push ?_⟩
        exact ⟨hfU, hcU, hdU, hwSz.trans grow, hAcSz.trans grow, hlimSz.trans grow,
          hacc'.mono grow, (Nat.le_succ _).trans hosLen,
          fun o ho => (hosSz o (List.mem_cons_of_mem _ ho)).trans grow⟩
      | nil =>
        refine resume hacc' (Nat.le_succ_of_le hAcSz) ?_
        exact ⟨hfU, hrem, hcU, hwSz.trans grow, hAcSz.trans grow, rest.next⟩
    | balOpList balNode fuel balFuel lo len w k ts mode aL aR sL op acc os =>
      rcases hk0Ok with ⟨hbnU, hfU, hbfU, hloLenU, hwSz, hkSz, htsLen, htsSz, hmode,
        haLSz, haRSz, hsLSz, hopU, haccSz, hosLen, hosSz⟩
      have hacc' := ResultBound.max haccSz hval
      have htsSz' : ∀ t ∈ ts, t.size ≤ B + 2 * (s + 1) := fun t ht => (htsSz t ht).trans grow
      cases os with
      | cons o' os' =>
        refine ⟨hfU, hrem, hopU, (hosSz o' List.mem_cons_self).trans grow,
          (size_sub_le k _).trans (hkSz.trans grow), rest.push ?_⟩
        exact ⟨hbnU, hfU, hbfU, hloLenU, hwSz.trans grow, hkSz.trans grow, htsLen, htsSz',
          hmode, haLSz.trans grow, haRSz.trans grow, hsLSz.trans grow, hopU, hacc'.mono grow,
          (Nat.le_succ _).trans hosLen,
          fun o ho => (hosSz o (List.mem_cons_of_mem _ ho)).trans grow⟩
      | nil =>
        refine resume hacc' ((size_add_le_max aL aR).trans
          (Nat.succ_le_succ (max_le haLSz haRSz))) ?_
        have hL : (lo + len / 2).size ≤ U :=
          (Nat.size_le_size (Nat.add_le_add_left (Nat.div_le_self _ _) _)).trans hloLenU
        have hR : (lo + len / 2 + (len - len / 2)).size ≤ U := by
          rw [Nat.add_assoc, Nat.add_sub_of_le (Nat.div_le_self _ _)]
          exact hloLenU
        have left {lim : ℕ} (hl : lim ≤ k) :
            argStateOk (s + 1) U B cap
              (.balCall balNode fuel balFuel rem lo (len / 2) w lim ts ks') :=
          ⟨hbnU, hfU, hbfU, hrem, hL, hwSz.trans grow,
            (Nat.size_le_size hl).trans (hkSz.trans grow), htsLen, htsSz', rest.next⟩
        have right {u : ℕ} {frame : ArgPrevCont} (hu : u ≤ w)
            (hf : argContOk U (B + 2 * (s + 1)) cap frame) :
            argStateOk (s + 1) U B cap
              (.balCall balNode fuel balFuel rem (lo + len / 2) (len - len / 2) u
                (min aR (k - aL)) ts (frame :: ks')) :=
          ⟨hbnU, hfU, hbfU, hrem, hR, (Nat.size_le_size hu).trans (hwSz.trans grow),
            (size_min_le_left aR _).trans (haRSz.trans grow), htsLen, htsSz', rest.push hf⟩
        split_ifs
        · exact ⟨trivial, hrem, rest.next⟩
        · exact right (Nat.sub_le _ _) (haLSz.trans grow)
        · exact left (min_le_left _ _)
        · exact left le_rfl
        · exact right le_rfl
            ⟨hbnU, hfU, hbfU, hL, hwSz.trans grow, haLSz.trans grow, htsLen, htsSz'⟩
    | balLeftFallback balNode fuel balFuel lo mid w aL ts =>
      rcases hk0Ok with ⟨hbnU, hfU, hbfU, hloMidU, hwSz, haLSz, htsLen, htsSz⟩
      refine resume hval (Nat.le_succ_of_le haLSz) ?_
      exact ⟨hbnU, hfU, hbfU, hrem, hloMidU, hwSz.trans grow, haLSz.trans grow, htsLen,
        fun t ht => (htsSz t ht).trans grow, rest.next⟩

variable (hU : (encList eAugNode D.nodes).length + 4 ≤ U)
    (hB : 4 * U + 4 * (encList eAugNode D.nodes).length + 4 * (eDagCache K).length +
      2 * (dagWireCap D K).size + 2 * cap + 40 ≤ B)

include hU hB

private theorem argStateOk.call_step {fuel rem i w k : ℕ} {ks : List ArgPrevCont}
    (hok : argStateOk s U B cap (.call fuel rem i w k ks)) :
    argStateOk (s + 1) U B cap (argPrevStep ((D, K), AG, outSteps, cap, preSteps)
      (.call fuel rem i w k ks)) := by
  rcases hok with ⟨hfl, hrem, hiU, hwSz, hkSz, stack⟩
  cases fuel with
  | zero => exact ⟨trivial, hrem, stack.next⟩
  | succ f =>
    cases rem with
    | zero => exact ⟨trivial, Nat.zero_le _, stack.next⟩
    | succ r =>
      have fuelBound := Nat.le_of_succ_le hfl
      have remBound := Nat.le_of_succ_le hrem
      have miss : argStateOk (s + 1) U B cap (.ret .miss r ks) :=
        ⟨trivial, remBound, stack.next⟩
      have unknown : argStateOk (s + 1) U B cap (.ret .unknown r ks) :=
        ⟨trivial, remBound, stack.next⟩
      have grow : B + 2 * s ≤ B + 2 * (s + 1) := by omega
      have hw := hwSz.trans grow
      have hk := hkSz.trans grow
      have child {j u lim : ℕ} (hj : j ≤ U) (hu : u ≤ w) (hl : lim ≤ k) :
          argStateOk (s + 1) U B cap (.call f r j u lim ks) :=
        ⟨fuelBound, remBound, hj, (Nat.size_le_size hu).trans hw,
          (Nat.size_le_size hl).trans hk, stack.next⟩
      -- A shifted call is made only when its offset is below the search limit.
      have shifted {j u lim off : ℕ} (hj : j ≤ U) (hu : u.size ≤ B + 2 * (s + 1))
          (hl : lim ≤ k - off) (hoff : ¬k ≤ off) :
          argStateOk (s + 1) U B cap (.call f r j u lim (.shift off :: ks)) :=
        ⟨fuelBound, remBound, hj, hu, (Nat.size_le_size (hl.trans (Nat.sub_le _ _))).trans hk,
          stack.push ((Nat.size_le_size (Nat.le_of_not_ge hoff)).trans hk)⟩
      dsimp only [argPrevStep, Function.comp_apply]
      by_cases hk0 : k = 0
      · rw [ite_eq_left hk0]
        exact miss
      · rw [ite_eq_right hk0]
        cases hx : D.nodes[i]? with
        | none => exact miss
        | some node =>
          have hfields := (payload_le_length_eAugNode _).trans
            (length_le_encList_of_mem eAugNode (List.mem_of_getElem? hx))
          cases node with
          | wire _ _ _ | subst _ _ _ => exact miss
          | leaf _ _ | gen _ _ _ =>
            exact ⟨ResultBound.lookup hk, remBound, stack.next⟩
          | propagate count =>
            dsimp only
            rw [← listPrevIdx_dagPropagateCode]
            exact ⟨ResultBound.lookup hk, remBound, stack.next⟩
          | append n c d =>
            dsimp only at hfields
            have hc : c ≤ U := by omega
            have hd : d ≤ U := by omega
            dsimp only
            split_ifs with _ _ hlim hfallback
            · exact child hc le_rfl (min_le_left _ _)
            · exact miss
            · exact shifted hd ((size_sub_le w _).trans hw) le_rfl hlim
            · exact child hc le_rfl le_rfl
            · exact ⟨fuelBound, remBound, hd, hw, (size_sub_le k _).trans hk,
                stack.push ⟨fuelBound, hc, hw,
                  (Nat.size_le_size (Nat.le_of_not_ge hfallback)).trans hk⟩⟩
          | parallel n p a b =>
            dsimp only at hfields
            have ha : a ≤ U := by omega
            have hb : b ≤ U := by omega
            dsimp only
            split_ifs with _ _ hlim _ hright
            · exact child ha le_rfl (min_le_left _ _)
            · exact miss
            · exact shifted hb ((size_sub_le w _).trans hw) le_rfl hlim
            · exact child ha (Nat.sub_le _ _) (min_le_left _ _)
            · exact miss
            · exact shifted hb ((size_sub_le _ _).trans ((size_sub_le w _).trans hw))
                le_rfl hright
          | replicate n m c =>
            dsimp only at hfields
            have hc : c ≤ U := by omega
            dsimp only
            split_ifs with _ _ _ hlim _ hgate
            · exact miss
            · exact miss
            · exact miss
            · exact shifted hc ((size_mod_le w n).trans hw) (min_le_right _ _) hlim
            · exact miss
            · exact miss
            · have := size_add_le_max n ((w - m * n) % K.size c)
              have := (size_mod_le (w - m * n) (K.size c)).trans (size_sub_le w (m * n))
              exact shifted hc (by omega) (min_le_right _ _) (not_or.mp hgate).2
          | pi n m fam =>
            have below {l : List ℕ} {P : ℕ → Bool} {off len v : ℕ}
                (found : (listPrevIdx l P (min len (k - off))).map (off + ·) = some v) :
                v < k := by
              obtain ⟨j, hit, rfl⟩ := Option.map_eq_some_iff.mp found
              have := (listPrevIdx_lt hit).trans_le (Nat.min_le_right _ _)
              omega
            dsimp only
            split_ifs
            · exact miss
            · refine ⟨?_, remBound, stack.next⟩
              cases hit : Option.map _ _ with
              | none => trivial
              | some v => exact (Nat.size_le_size (below hit).le).trans hk
            · exact miss
            · refine ⟨?_, remBound, stack.next⟩
              cases hmx : maxOptList _ with
              | none => trivial
              | some v =>
                obtain ⟨t, _, hv⟩ := List.mem_map.mp (maxOptList_mem hmx)
                split at hv
                · cases hv
                · exact (Nat.size_le_size (below hv).le).trans hk
          | comp n d c =>
            dsimp only at hfields
            have hdU : d ≤ U := by omega
            have hcU : c ≤ U := by omega
            have hocSz := size_dagCache_outputCount_le K c
            dsimp only
            by_cases h1 : n + K.size c ≤ w
            · rw [ite_eq_left h1]
              split
              · exact miss
              · have := size_add_le_max (K.outputCount c) (w - (n + K.size c))
                have := size_sub_le w (n + K.size c)
                exact shifted hdU (by omega) le_rfl (by assumption)
            · rw [ite_eq_right h1]
              by_cases hkA : k ≤ K.arity c
              · rw [ite_eq_left hkA]
                exact child hcU le_rfl le_rfl
              · rw [ite_eq_right hkA]
                have hAc : K.arity c ≤ k := Nat.le_of_not_ge hkA
                have fallback := child hcU le_rfl hAc
                cases outPreimagesBounded D K AG outSteps cap preSteps f c w with
                | none => exact unknown
                | some v =>
                  cases v with
                  | none =>
                    dsimp only
                    cases hpd : argPrevPredBounded 4 D K AG outSteps
                        D.nodes.length f d [.out c none] w
                        (D.outSupportDesc K f c w).1
                        (D.outSupportDesc K f c w).2 (k - K.arity c) with
                    | hit j =>
                      have hlt := argPrevPredBounded_hit_lt hpd
                      have hsz := Nat.size_le_size (show K.arity c + j ≤ k by omega)
                      exact ⟨hsz.trans hk, remBound, stack.next⟩
                    | unknown => exact unknown
                    | miss => exact fallback
                  | some os =>
                    cases os with
                    | nil => exact fallback
                    | cons o0 os' =>
                      dsimp only
                      by_cases hg : (o0 :: os').length ≤ cap ∧
                          (o0 :: os').all (fun o =>
                            decide (o ≤ preWireCap D K f w)) = true
                      · rw [ite_eq_left hg]
                        have hwcSz :
                            (preWireCap D K f w).size ≤ B + 2 * (s + 1) := by
                          unfold preWireCap
                          have hmaxOut : (K.outputs.foldl max 0).size ≤
                              (eDagCache K).length := by
                            refine (size_foldl_max_le K.outputs).trans ?_
                            enc_len [eDagCache_apply]
                          have hmul := size_mul_le f (K.outputs.foldl max 0)
                          have hfSz := (Nat.size_le_self f).trans fuelBound
                          have hadd1 := size_add_le_max (dagWireCap D K) w
                          have hadd2 := size_add_le_max (dagWireCap D K + w)
                            (f * K.outputs.foldl max 0)
                          omega
                        have hallSz : ∀ o ∈ o0 :: os', o.size ≤ B + 2 * (s + 1) := by
                          intro o ho
                          have hle := of_decide_eq_true (List.all_eq_true.1 hg.2 o ho)
                          exact (Nat.size_le_size hle).trans hwcSz
                        have hlim := (size_sub_le k (K.arity c)).trans hk
                        refine ⟨fuelBound, remBound, hdU, hallSz o0 List.mem_cons_self,
                          hlim, stack.push ?_⟩
                        exact ⟨fuelBound, hcU, hdU, hw, (Nat.size_le_size hAc).trans hk, hlim,
                          trivial, by simp at hg; omega,
                          fun o ho => hallSz o (List.mem_cons_of_mem _ ho)⟩
                      · rw [ite_eq_right hg]; exact unknown
          | balanced n op unit m fam =>
            dsimp only at hfields
            have hunitU : unit ≤ U := by omega
            dsimp only
            by_cases hm0 : m = 0
            · rw [ite_eq_left hm0]
              exact child hunitU le_rfl le_rfl
            · rw [ite_eq_right hm0]
              have hbfU := (dagBalFuel_le_size_add_two m).trans (show m.size + 2 ≤ U by omega)
              have htsLen : (if w < n then
                  (augFamilyInputMembersBounded fam n m w).filter (· < m) else []).length ≤ U
                  := by
                  split_ifs
                  · exact (List.length_filter_le _ _).trans
                      ((length_augFamilyInputMembersBounded_le fam n m w).trans (by omega))
                  · simp
              have htsSz : ∀ t ∈ (if w < n then
                  (augFamilyInputMembersBounded fam n m w).filter (· < m) else []),
                  t.size ≤ B + 2 * (s + 1) := by
                intro t ht
                split_ifs at ht
                · rw [List.mem_filter, decide_eq_true_eq] at ht
                  exact (Nat.size_le_size ht.2.le).trans (by omega)
                · simp at ht
              exact ⟨hiU, fuelBound, hbfU, remBound, by simp; omega, hw, hk, htsLen, htsSz,
                stack.next⟩

private theorem argStateOk.balCall_step {balNode fuel balFuel rem lo len w k : ℕ}
    {ts : List ℕ} {ks : List ArgPrevCont}
    (hok : argStateOk s U B cap (.balCall balNode fuel balFuel rem lo len w k ts ks)) :
    argStateOk (s + 1) U B cap (argPrevStep ((D, K), AG, outSteps, cap, preSteps)
      (.balCall balNode fuel balFuel rem lo len w k ts ks)) := by
  rcases hok with ⟨hbnU, hfU, hbfU, hrem, hloLenU, hwSz, hkSz, htsLen, htsSz, stack⟩
  have grow : B + 2 * s ≤ B + 2 * (s + 1) := by omega
  have hw := hwSz.trans grow
  have hk := hkSz.trans grow
  have htsSz' : ∀ t ∈ ts, t.size ≤ B + 2 * (s + 1) :=
    fun t ht => (htsSz t ht).trans grow
  cases balFuel with
  | zero => exact ⟨trivial, hrem, stack.next⟩
  | succ bf =>
    cases rem with
    | zero => exact ⟨trivial, Nat.zero_le _, stack.next⟩
    | succ r =>
      have remBound := Nat.le_of_succ_le hrem
      have unknown : argStateOk (s + 1) U B cap (.ret .unknown r ks) :=
        ⟨trivial, remBound, stack.next⟩
      have miss : argStateOk (s + 1) U B cap (.ret .miss r ks) :=
        ⟨trivial, remBound, stack.next⟩
      dsimp only [argPrevStep, Function.comp_apply]
      by_cases hk0 : k = 0
      · rw [ite_eq_left hk0]; exact miss
      · rw [ite_eq_right hk0]
        cases hbal : D.nodes[balNode]? with
        | none => exact unknown
        | some node =>
          have hfields := (payload_le_length_eAugNode _).trans
            (length_le_encList_of_mem eAugNode (List.mem_of_getElem? hbal))
          cases node with
          | balanced n op unit m fam =>
            dsimp only at hfields
            dsimp only
            by_cases hlen1 : len ≤ 1
            · rw [ite_eq_left hlen1]
              exact ⟨ResultBound.lookup hk, remBound, stack.next⟩
            · rw [ite_eq_right hlen1]
              have hopU : op ≤ U := by omega
              set mid := len / 2
              set lenR := len - mid
              set sL := dagBalSize (K.size op) fam lo mid
              set sR := dagBalSize (K.size op) fam (lo + mid) lenR
              set oL := dagBalOutputs (K.outputCount op) fam lo mid
              set oR := dagBalOutputs (K.outputCount op) fam (lo + mid) lenR
              set aL := dagBalArity (K.arity op) fam lo mid
              set aR := dagBalArity (K.arity op) fam (lo + mid) lenR
              have halfBound (base length : ℕ) (hle : base + length ≤ lo + len) :
                  (dagBalSize (K.size op) fam base length).size ≤ B + 2 * s ∧
                  (dagBalOutputs (K.outputCount op) fam base length).size ≤ B + 2 * s ∧
                  (dagBalArity (K.arity op) fam base length).size ≤ B + 2 * s := by
                have start := (Nat.size_le_size ((Nat.le_add_right _ _).trans hle)).trans hloLenU
                have count := (Nat.size_le_size ((Nat.le_add_left _ _).trans hle)).trans hloLenU
                have bounds := size_dagBal_le (K := K) hbal (lo := base) (len := length)
                have cost : base.size + length.size +
                    ((encList eAugNode D.nodes).length + (eDagCache K).length + 20) ≤ B + 2 * s :=
                  by omega
                exact ⟨bounds.1.trans cost, bounds.2.1.trans cost, bounds.2.2.trans cost⟩
              obtain ⟨hsLSz, hoLSz, haLSz⟩ := halfBound lo mid (by omega)
              obtain ⟨_, hoRSz, haRSz⟩ := halfBound (lo + mid) lenR (by omega)
              have sum {x y : ℕ} (hx : x.size ≤ B + 2 * s) (hy : y.size ≤ B + 2 * s) :
                  (x + y).size ≤ B + 2 * s + 1 :=
                (size_add_le_max x y).trans (Nat.succ_le_succ (max_le hx hy))
              have addOne : B + 2 * s + 1 ≤ B + 2 * (s + 1) := by omega
              have haLRSz : (aL + aR).size ≤ B + 2 * (s + 1) :=
                (sum haLSz haRSz).trans addOne
              -- Both halves enumerate at most cap candidates. The right
              -- half shifts its indices by the number of left outputs.
              have half (base length target count offset : ℕ) (hoff : offset ≤ oL) :
                  let os := balOutPreList D K outSteps cap D.nodes.length
                    balNode bf base length target count offset
                  os.length ≤ cap ∧ ∀ o ∈ os, o.size ≤ B + 2 * (s + 1) := by
                refine ⟨balOutPreList_length_le .., ?_⟩
                intro o ho
                have := balOutPreList_mem_lt ho
                have hcap : cap.size ≤ B + 2 * s := (Nat.size_le_self cap).trans (by omega)
                exact (Nat.size_le_size (show o ≤ oL + cap by omega)).trans
                  ((sum hoLSz hcap).trans addOne)
              have left := half lo mid w oL 0 (Nat.zero_le _)
              have right (target : ℕ) := half (lo + mid) lenR target oR oL le_rfl
              have mkDispOk : ∀ (mVal : ℕ) (os : List ℕ),
                  mVal ≤ 2 → os.length ≤ 2 * cap →
                  (∀ o ∈ os, o.size ≤ B + 2 * (s + 1)) →
                  argStateOk (s + 1) U B cap
                    (match (if k ≤ aL + aR then [] else os) with
                    | [] => .ret .miss r
                        (.balOpList balNode fuel bf lo len w k ts mVal aL aR sL op .miss [] :: ks)
                    | o0 :: os' => .call fuel r op o0 (k - (aL + aR))
                        (.balOpList balNode fuel bf lo len w k ts mVal aL aR sL op .miss os' ::
                          ks)) := by
                intro mVal os hmVal hosLen hosSz
                generalize he : (if k ≤ aL + aR then [] else os) = active
                have hsub : List.Sublist active os := by
                  rw [← he]
                  split <;> simp
                have frame {tail : List ℕ} (ht : List.Sublist tail os) :
                    argContOk U (B + 2 * (s + 1)) cap
                      (.balOpList balNode fuel bf lo len w k ts mVal aL aR sL op .miss tail) :=
                  ⟨hbnU, hfU, Nat.le_of_succ_le hbfU, hloLenU, hw, hk, htsLen, htsSz', hmVal,
                    haLSz.trans grow, haRSz.trans grow, hsLSz.trans grow, hopU, trivial,
                    ht.length_le.trans hosLen,
                    fun o ho => hosSz o (ht.subset ho)⟩
                cases active with
                | nil =>
                  exact ⟨trivial, remBound, stack.push (frame hsub)⟩
                | cons o os' =>
                  have htail := (List.sublist_cons_self o os').trans hsub
                  exact ⟨hfU, remBound, hopU, hosSz o (hsub.subset List.mem_cons_self),
                    (size_sub_le k _).trans hk, stack.push (frame htail)⟩
              by_cases h1 : n + sL + sR ≤ w
              · rw [ite_eq_left h1]
                by_cases hkA : k ≤ aL + aR
                · rw [ite_eq_left hkA]; exact miss
                · rw [ite_eq_right hkA]
                  have hu := (size_sub_le w (n + sL + sR)).trans hwSz
                  have hw' : (oL + oR + (w - (n + sL + sR))).size ≤ B + 2 * (s + 1) := by
                    refine (size_add_le_max _ _).trans ?_
                    rw [Nat.mul_succ, ← Nat.add_assoc]
                    exact Nat.succ_le_succ (max_le (sum hoLSz hoRSz) (Nat.le_succ_of_le hu))
                  exact ⟨hfU, remBound, hopU, hw', (size_sub_le k _).trans hk,
                    stack.push haLRSz⟩
              · rw [ite_eq_right h1]
                by_cases h2 : n + sL ≤ w
                · rw [ite_eq_left h2]
                  split
                  · obtain ⟨hlen, hsize⟩ := right (w - sL)
                    exact mkDispOk 0 _ (by omega) (hlen.trans (by omega)) hsize
                  · exact unknown
                · rw [ite_eq_right h2]
                  by_cases h3 : n ≤ w
                  · rw [ite_eq_left h3]
                    split
                    · exact mkDispOk 1 _ (by omega) (left.1.trans (by omega)) left.2
                    · exact unknown
                  · rw [ite_eq_right h3]
                    split
                    · exact miss
                    · split
                      · refine mkDispOk 2 _ (by omega) ?_ ?_
                        · rw [List.length_append, two_mul]
                          exact Nat.add_le_add left.1 (right w).1
                        · exact List.forall_mem_append.mpr ⟨left.2, (right w).2⟩
                      · exact unknown
          | _ => exact unknown

end StepBounds

private theorem argPrevStep_ok {par : ArgPrevPar} {s U B : ℕ}
    (hU : (encList eAugNode par.1.1.nodes).length + 4 ≤ U)
    (hB : 4 * U + 4 * (encList eAugNode par.1.1.nodes).length + 4 * (eDagCache par.1.2).length +
      2 * (dagWireCap par.1.1 par.1.2).size + 2 * par.2.2.2.1 + 40 ≤ B)
    {st : ArgPrevState} (hok : argStateOk s U B par.2.2.2.1 st) :
    argStateOk (s + 1) U B par.2.2.2.1 (argPrevStep par st) := by
  obtain ⟨⟨D, K⟩, AG, outSteps, cap, preSteps⟩ := par
  dsimp only at hU hB hok ⊢
  cases st with
  | ret => exact hok.ret_step
  | call => exact argStateOk.call_step hU hB hok
  | balCall => exact argStateOk.balCall_step hU hB hok

private theorem length_eArgPrevState_le {s U B cap : ℕ} {st : ArgPrevState}
    (hok : argStateOk s U B cap st) :
    (eArgPrevState st).length ≤
      32 * U + 32 * (B + 2 * s) + 4 * U * (B + 2 * s + 1) +
        s * (128 * U + 128 * (B + 2 * s) + 16 * U * (B + 2 * s + 1) +
          32 * cap * (B + 2 * s + 1) + 162) + 40 := by
  have hKsL : ∀ (ks : List ArgPrevCont), ArgStackBound s U B cap ks →
      (encList eArgPrevCont ks).length ≤
        s * (128 * U + 128 * (B + 2 * s) + 16 * U * (B + 2 * s + 1) +
          32 * cap * (B + 2 * s + 1) + 162) := by
    rintro ks ⟨hlen, hall⟩
    have h1 := length_encList_le_of_forall eArgPrevCont ks
      (64 * U + 64 * (B + 2 * s) + 8 * U * (B + 2 * s + 1) + 16 * cap * (B + 2 * s + 1) + 80)
      (fun k0 hk0 => length_eArgPrevCont_le (hall k0 hk0))
    refine h1.trans (Nat.mul_le_mul hlen ?_)
    ring_nf
    omega
  cases st with
  | call fuel rem i w k ks =>
    rcases hok with ⟨h1, h2, h3, h4, h5, stack⟩
    have hkl := hKsL ks stack
    enc_len [eArgPrevState_apply, eArgPrevState_toSum, length_encNat_eq_size]
  | balCall balNode fuel balFuel rem lo len w k ts ks =>
    rcases hok with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, stack⟩
    have hloU : lo.size ≤ U := (Nat.size_le_size (Nat.le_add_right lo len)).trans h5
    have hlenU : len.size ≤ U := (Nat.size_le_size (Nat.le_add_left len lo)).trans h5
    have htsL : 2 * (encList encNat ts).length ≤ 4 * U * (B + 2 * s + 1) :=
      length_argList_le 2 h8 h9
    have hkl := hKsL ks stack
    enc_len [eArgPrevState_apply, eArgPrevState_toSum, length_encNat_eq_size]
  | ret val rem ks =>
    rcases hok with ⟨h1, h2, stack⟩
    have hvalL := h1.length
    have hkl := hKsL ks stack
    enc_len [eArgPrevState_apply, eArgPrevState_toSum]

/-- Polynomial-time computability of `argPrevBounded` at fixed fallback budget `4`. -/
theorem argPrevBounded_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {D : γ → AugDag} {K : γ → DagCache} {AG : γ → List Bool}
    {outSteps cap preSteps fuel rem i : γ → ℕ} {w k : γ → ℕ}
    (hD : ComputableInPolyTime D encIn eAugDag)
    (hK : ComputableInPolyTime K encIn eDagCache)
    (hAG : ComputableInPolyTime AG encIn (encList encBool))
    (hOS : ComputableInPolyTime outSteps encIn encUnary)
    (hcap : ComputableInPolyTime cap encIn encUnary)
    (hPS : ComputableInPolyTime preSteps encIn encUnary)
    (hfuel : ComputableInPolyTime fuel encIn encUnary)
    (hrem : ComputableInPolyTime rem encIn encUnary)
    (hi : ComputableInPolyTime i encIn encUnary)
    (hw : ComputableInPolyTime w encIn encNat)
    (hk : ComputableInPolyTime k encIn encNat) :
    ComputableInPolyTime
      (fun x => argPrevBounded (D x) (K x) (AG x) (outSteps x) (cap x) (preSteps x)
        (fuel x) (rem x) (i x) (w x) (k x))
      encIn ePrevResult := by
  have hpar : ComputableInPolyTime
      (fun x => ((D x, K x), (AG x, outSteps x, cap x, preSteps x))) encIn eArgPrevPar :=
    (hD.prod hK).prod (hAG.prod (hOS.prod (hcap.prod hPS)))
  have hst0 := eArgPrevState_call_polyTime hfuel hrem hi hw hk
    (const (encOut := encList eArgPrevCont) [])
  have hT := unary_add' (unary_mul' (unary_add' (unary_mul' (const 4) hcap) (const 5)) hrem)
    (const 1)
  let U : γ → ℕ := fun x =>
    (encList eAugNode (D x).nodes).length + fuel x + rem x + i x + 4
  let B : γ → ℕ := fun x =>
    4 * U x + 4 * (encList eAugNode (D x).nodes).length + 4 * (eDagCache (K x)).length +
      2 * (dagWireCap (D x) (K x)).size + 2 * cap x + (w x).size + (k x).size + 40
  let T : γ → ℕ := fun x => (4 * cap x + 5) * rem x + 1
  have hiter : ComputableInPolyTime
      (fun x => (argPrevStep ((D x, K x), (AG x, outSteps x, cap x, preSteps x)))^[T x]
        (.call (fuel x) (rem x) (i x) (w x) (k x) []))
      encIn eArgPrevState :=
    (iterateWith_spec (step := argPrevStep) hpar hT hst0 argPrevStep_polyTime
      (fun x s st => argStateOk s (U x) (B x) (cap x) st)
      (fun x => ⟨by dsimp only [U]; omega, by dsimp only [U]; omega, by dsimp only [U]; omega,
        by dsimp only [B]; omega, by dsimp only [B]; omega, by simp, by simp⟩)
      (fun x s st _ hok =>
        argPrevStep_ok (by dsimp only [U]; omega) (by dsimp only [B]; omega) hok)
      (size := fun x =>
        32 * U x + 32 * (B x + 2 * T x) + 4 * U x * (B x + 2 * T x + 1) +
          T x * (128 * U x + 128 * (B x + 2 * T x) + 16 * U x * (B x + 2 * T x + 1) +
            32 * cap x * (B x + 2 * T x + 1) + 162) + 40)
      (by
        have hNodesPB := (augDag_nodes_polyTime hD).polyBounded_length
        have hKPB := hK.polyBounded_length
        have hWCPB := (binary_size.comp (dagWireCap_polyTime hD hK)).polyBounded
        have hcapPB := hcap.polyBounded
        have hfPB := hfuel.polyBounded
        have hrPB := hrem.polyBounded
        have hiPB := hi.polyBounded
        have hwPB := (binary_size.comp hw).polyBounded
        have hkPB := (binary_size.comp hk).polyBounded
        have hUPB : PolyBounded (fun x => (encIn x).length) U :=
          (((hNodesPB.add hfPB).add hrPB).add hiPB).add (PolyBounded.const 4)
        have hBPB : PolyBounded (fun x => (encIn x).length) B :=
          ((((((((PolyBounded.const 4).mul hUPB).add ((PolyBounded.const 4).mul hNodesPB)).add
            ((PolyBounded.const 4).mul hKPB)).add ((PolyBounded.const 2).mul hWCPB)).add
            ((PolyBounded.const 2).mul hcapPB)).add hwPB).add hkPB).add (PolyBounded.const 40)
        have hTPB : PolyBounded (fun x => (encIn x).length) T :=
          ((((PolyBounded.const 4).mul hcapPB).add (PolyBounded.const 5)).mul hrPB).add
            (PolyBounded.const 1)
        have hBT := hBPB.add ((PolyBounded.const 2).mul hTPB)
        have hBT1 := hBT.add (PolyBounded.const 1)
        exact (((((PolyBounded.const 32).mul hUPB).add ((PolyBounded.const 32).mul hBT)).add
          (((PolyBounded.const 4).mul hUPB).mul hBT1)).add
          (hTPB.mul ((((((PolyBounded.const 128).mul hUPB).add
            ((PolyBounded.const 128).mul hBT)).add
            (((PolyBounded.const 16).mul hUPB).mul hBT1)).add
            (((PolyBounded.const 32).mul hcapPB).mul hBT1)).add (PolyBounded.const 162)))).add
          (PolyBounded.const 40))
      (fun x s st hs hok => by
        have hle := length_eArgPrevState_le hok
        have hsT : s ≤ T x := hs
        have hB1 : B x + 2 * s + 1 ≤ B x + 2 * T x + 1 := by omega
        have hM1 : 4 * U x * (B x + 2 * s + 1) ≤ 4 * U x * (B x + 2 * T x + 1) :=
          Nat.mul_le_mul_left _ hB1
        have hM2 : 16 * U x * (B x + 2 * s + 1) ≤ 16 * U x * (B x + 2 * T x + 1) :=
          Nat.mul_le_mul_left _ hB1
        have hM3 : 32 * cap x * (B x + 2 * s + 1) ≤ 32 * cap x * (B x + 2 * T x + 1) :=
          Nat.mul_le_mul_left _ hB1
        have hM4 : s * (128 * U x + 128 * (B x + 2 * s) + 16 * U x * (B x + 2 * s + 1) +
              32 * cap x * (B x + 2 * s + 1) + 162) ≤
            T x * (128 * U x + 128 * (B x + 2 * T x) + 16 * U x * (B x + 2 * T x + 1) +
              32 * cap x * (B x + 2 * T x + 1) + 162) :=
          Nat.mul_le_mul hsT (by omega)
        omega)).1
  have hres := (eArgPrevState_elim_polyTime
    (const (encOut := ePrevResult) .unknown)
    (const (encOut := ePrevResult) .unknown)
    (by
      have hrp := snd encIn (encProd ePrevResult (encProd encUnary (encList eArgPrevCont)))
      exact ((listIsEmpty' eArgPrevCont).comp (snd' (snd' hrp))).ite (fst' hrp)
        (const (encOut := ePrevResult) .unknown))).comp (id'.prod hiter)
  refine hres.of_enc_eq fun x => ?_
  apply congrArg ePrevResult
  dsimp only [Function.comp_apply, argPrevBounded]
  cases (argPrevStep ((D x, K x), (AG x, outSteps x, cap x, preSteps x)))^[T x]
      (.call (fuel x) (rem x) (i x) (w x) (k x) []) with
  | call _ _ _ _ _ _ => rfl
  | balCall _ _ _ _ _ _ _ _ _ _ => rfl
  | ret val rem' ks => cases ks <;> simp [eArgPrevState_elim, eArgPrevState_toSum]

end ArgPrevBounded

/-! ### Section 2: Top-level consumer, upstream, terminal-port, and pair-word oracles -/

section TopLevelOracles

/-- Polynomial-time bounded evaluator for `Dag.prevConsumerWith` at fixed fallback budget `4`. -/
def prevConsumerBounded (D : AugDag) (K : DagCache) (AG : List Bool)
    (outSteps cap preSteps rem i w k : ℕ) : PrevResult :=
  let fuel := D.nodes.length
  let Ai := K.arity i
  let Oi := K.outputCount i
  if k ≤ Ai then argPrevBounded D K AG outSteps cap preSteps fuel rem i w k
  else
    let limOut := min (k - Ai) Oi
    if limOut = 0 then argPrevBounded D K AG outSteps cap preSteps fuel rem i w Ai
    else match outPreimagesBounded D K AG outSteps cap preSteps fuel i w with
      | some (some os) =>
        match maxOptList ((os.filter fun o => decide (o < limOut)).map some) with
        | some o => .hit (Ai + o)
        | none => argPrevBounded D K AG outSteps cap preSteps fuel rem i w Ai
      | _ => .unknown

theorem prevConsumerBounded_eq {D : AugDag} (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    {K : DagCache} (hK : K.Valid D) {outSteps cap preSteps rem i w k : ℕ}
    (hAll : AllNodesOk D K D.nodes.length outSteps cap preSteps)
    (hFam : AllNodesFamOk D K cap) (hi : i < D.nodes.length) :
    prevConsumerBounded D K D.allGates outSteps cap preSteps rem i w k =
      (D.prevConsumerWith K D.allGates 4 rem i w k).1 := by
  unfold prevConsumerBounded Dag.prevConsumerWith
  dsimp only
  by_cases hk : k ≤ K.arity i
  · rw [ite_eq_left hk, ite_eq_left hk]
    exact argPrevBounded_eq hD hB hK hAll hFam le_rfl (Or.inr hi)
  · rw [ite_eq_right hk, ite_eq_right hk]
    by_cases hlim : min (k - K.arity i) (K.outputCount i) = 0
    · rw [ite_eq_left hlim, ite_eq_left hlim]
      exact argPrevBounded_eq hD hB hK hAll hFam le_rfl (Or.inr hi)
    · rw [ite_eq_right hlim, ite_eq_right hlim]
      rw [outPreimagesBounded_eq (hAll i hi).2 hi le_rfl]
      cases D.outPreimagesDesc K D.allGates D.nodes.length i w with
      | none => rfl
      | some os =>
        dsimp only
        cases maxOptList ((os.filter fun o =>
            decide (o < min (k - K.arity i) (K.outputCount i))).map some) with
        | some o => rfl
        | none => exact argPrevBounded_eq hD hB hK hAll hFam le_rfl (Or.inr hi)

theorem prevConsumerBounded_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {D : γ → AugDag} {K : γ → DagCache} {AG : γ → List Bool}
    {outSteps cap preSteps rem i : γ → ℕ} {w k : γ → ℕ}
    (hD : ComputableInPolyTime D encIn eAugDag)
    (hK : ComputableInPolyTime K encIn eDagCache)
    (hAG : ComputableInPolyTime AG encIn (encList encBool))
    (hOS : ComputableInPolyTime outSteps encIn encUnary)
    (hcap : ComputableInPolyTime cap encIn encUnary)
    (hPS : ComputableInPolyTime preSteps encIn encUnary)
    (hrem : ComputableInPolyTime rem encIn encUnary)
    (hi : ComputableInPolyTime i encIn encUnary)
    (hw : ComputableInPolyTime w encIn encNat)
    (hk : ComputableInPolyTime k encIn encNat) :
    ComputableInPolyTime
      (fun x => prevConsumerBounded (D x) (K x) (AG x) (outSteps x) (cap x) (preSteps x)
        (rem x) (i x) (w x) (k x))
      encIn ePrevResult := by
  have hfuel := augDag_nodeCount_polyTime hD
  have hAi := dagCache_arity_polyTime hK hi
  have hOi := dagCache_outputCount_polyTime hK hi
  have hlim := binary_min' (binary_sub' hk hAi) hOi
  have hargK := argPrevBounded_polyTime hD hK hAG hOS hcap hPS hfuel hrem hi hw hk
  have hargA := argPrevBounded_polyTime hD hK hAG hOS hcap hPS hfuel hrem hi hw hAi
  have hpre := outPreimagesBounded_polyTime hD hK hAG hOS hcap hPS hfuel hi hw
  have hSomeSome : ComputableInPolyTime
      (fun p : γ × List ℕ =>
        match maxOptList ((p.2.filter fun o =>
            decide (o < min (k p.1 - (K p.1).arity (i p.1))
              ((K p.1).outputCount (i p.1)))).map some) with
        | some o => PrevResult.hit ((K p.1).arity (i p.1) + o)
        | none => argPrevBounded (D p.1) (K p.1) (AG p.1) (outSteps p.1) (cap p.1) (preSteps p.1)
            (D p.1).nodes.length (rem p.1) (i p.1) (w p.1) ((K p.1).arity (i p.1)))
      (encProd encIn (encList encNat)) ePrevResult := by
    poly_fields ⟨hx, hos⟩ from encProd encIn (encList encNat)
    have hfilt := filterWithInput hos
      (test := fun p o => decide (o < min (k p.1 - (K p.1).arity (i p.1))
        ((K p.1).outputCount (i p.1))))
      (binary_lt' (snd _ _) (hlim.comp (hx.comp (fst _ _))))
    have hmap := mapWithInput hfilt (f := fun _ o => some o)
      ((optionSome encNat).comp (snd (encProd encIn (encList encNat)) encNat))
    have hmax := maxOptList_polyTime hmap
    exact (optionElimPair hmax (hargA.comp hx)
      (ePrevResult_hit_polyTime (binary_add' (hAi.comp (hx.comp (fst _ _))) (snd _ _)))).of_enc_eq
      fun p => by
        apply congrArg ePrevResult
        cases maxOptList ((p.2.filter fun o =>
            decide (o < min (k p.1 - (K p.1).arity (i p.1))
              ((K p.1).outputCount (i p.1)))).map some) <;> rfl
  have hSome := optionElimPair (snd encIn (encOption (encList encNat)))
    (const (encOut := ePrevResult) .unknown)
    (hSomeSome.comp ((fst encIn (encOption (encList encNat))).comp (fst _ _) |>.prod (snd _ _)))
  have hPreBr := optionElimPair hpre (const (encOut := ePrevResult) .unknown) hSome
  have hfull := ite_decide (binary_le' hk hAi) hargK
    (ite_decide (binary_beq' hlim (const 0)) hargA hPreBr)
  refine hfull.of_enc_eq fun x => ?_
  apply congrArg ePrevResult
  unfold prevConsumerBounded
  dsimp only [Function.comp_apply]
  by_cases h1 : k x ≤ (K x).arity (i x)
  · simp [h1]
  · simp only [h1, ↓reduceIte]
    by_cases h2 : min (k x - (K x).arity (i x)) ((K x).outputCount (i x)) = 0
    · simp [h2]
    · simp only [h2, ↓reduceIte]
      cases outPreimagesBounded (D x) (K x) (AG x) (outSteps x) (cap x) (preSteps x)
          (D x).nodes.length (i x) (w x) with
      | none => rfl
      | some v => cases v <;> rfl

/-- Polynomial-time bounded evaluator for `Dag.upstreamWith` at fixed fallback budget `4`. -/
def upstreamBounded (D : AugDag) (K : DagCache) (AG : List Bool)
    (outSteps cap preSteps rem i wireCount w k : ℕ) : Option ℕ :=
  match prevConsumerBounded D K AG outSteps cap preSteps rem i w k with
  | .hit j => some (3 * (wireCount + j) + 2)
  | .miss => some (3 * w + 2)
  | .unknown => none

theorem upstreamBounded_eq {D : AugDag} (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    {K : DagCache} (hK : K.Valid D) {outSteps cap preSteps rem i wireCount w k : ℕ}
    (hAll : AllNodesOk D K D.nodes.length outSteps cap preSteps)
    (hFam : AllNodesFamOk D K cap) (hi : i < D.nodes.length) :
    upstreamBounded D K D.allGates outSteps cap preSteps rem i wireCount w k =
      (D.upstreamWith K D.allGates 4 rem i wireCount w k).1 := by
  unfold upstreamBounded Dag.upstreamWith
  rw [prevConsumerBounded_eq hD hB hK hAll hFam hi]
  dsimp only
  cases (D.prevConsumerWith K D.allGates 4 rem i w k).1 <;> rfl

theorem upstreamBounded_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {D : γ → AugDag} {K : γ → DagCache} {AG : γ → List Bool}
    {outSteps cap preSteps rem i : γ → ℕ} {wireCount w k : γ → ℕ}
    (hD : ComputableInPolyTime D encIn eAugDag)
    (hK : ComputableInPolyTime K encIn eDagCache)
    (hAG : ComputableInPolyTime AG encIn (encList encBool))
    (hOS : ComputableInPolyTime outSteps encIn encUnary)
    (hcap : ComputableInPolyTime cap encIn encUnary)
    (hPS : ComputableInPolyTime preSteps encIn encUnary)
    (hrem : ComputableInPolyTime rem encIn encUnary)
    (hi : ComputableInPolyTime i encIn encUnary)
    (hwc : ComputableInPolyTime wireCount encIn encNat)
    (hw : ComputableInPolyTime w encIn encNat)
    (hk : ComputableInPolyTime k encIn encNat) :
    ComputableInPolyTime
      (fun x => upstreamBounded (D x) (K x) (AG x) (outSteps x) (cap x) (preSteps x)
        (rem x) (i x) (wireCount x) (w x) (k x))
      encIn (encOption encNat) := by
  have hpc := prevConsumerBounded_polyTime hD hK hAG hOS hcap hPS hrem hi hw hk
  have hres := (ePrevResult_elim_polyTime
    ((optionSome encNat).comp (binary_add' (binary_mul' (const 3)
      (binary_add' (hwc.comp (fst encIn encNat)) (snd encIn encNat))) (const 2)))
    ((optionSome encNat).comp (binary_add' (binary_mul' (const 3)
      (hw.comp (fst encIn encUnit))) (const 2)))
    (const (encOut := encOption encNat) none)).comp (id'.prod hpc)
  refine hres.of_enc_eq fun x => ?_
  apply congrArg (encOption encNat)
  unfold upstreamBounded
  dsimp only [Function.comp_apply]
  cases prevConsumerBounded (D x) (K x) (AG x) (outSteps x) (cap x) (preSteps x)
      (rem x) (i x) (w x) (k x) <;>
    simp [ePrevResult_elim, ePrevResult_toSum]

/-- Polynomial-time bounded evaluator for `Dag.terminalPortWith` at fixed fallback budget `4`. -/
def terminalPortBounded (D : AugDag) (K : DagCache) (AG : List Bool)
    (outSteps cap preSteps rem i wireCount w : ℕ) : Option ℕ :=
  upstreamBounded D K AG outSteps cap preSteps rem i wireCount w (K.arity i + K.outputCount i)

theorem terminalPortBounded_eq {D : AugDag} (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    {K : DagCache} (hK : K.Valid D) {outSteps cap preSteps rem i wireCount w : ℕ}
    (hAll : AllNodesOk D K D.nodes.length outSteps cap preSteps)
    (hFam : AllNodesFamOk D K cap) (hi : i < D.nodes.length) :
    terminalPortBounded D K D.allGates outSteps cap preSteps rem i wireCount w =
      (D.terminalPortWith K D.allGates 4 rem i wireCount w).1 :=
  upstreamBounded_eq hD hB hK hAll hFam hi

theorem terminalPortBounded_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {D : γ → AugDag} {K : γ → DagCache} {AG : γ → List Bool}
    {outSteps cap preSteps rem i : γ → ℕ} {wireCount w : γ → ℕ}
    (hD : ComputableInPolyTime D encIn eAugDag)
    (hK : ComputableInPolyTime K encIn eDagCache)
    (hAG : ComputableInPolyTime AG encIn (encList encBool))
    (hOS : ComputableInPolyTime outSteps encIn encUnary)
    (hcap : ComputableInPolyTime cap encIn encUnary)
    (hPS : ComputableInPolyTime preSteps encIn encUnary)
    (hrem : ComputableInPolyTime rem encIn encUnary)
    (hi : ComputableInPolyTime i encIn encUnary)
    (hwc : ComputableInPolyTime wireCount encIn encNat)
    (hw : ComputableInPolyTime w encIn encNat) :
    ComputableInPolyTime
      (fun x => terminalPortBounded (D x) (K x) (AG x) (outSteps x) (cap x) (preSteps x)
        (rem x) (i x) (wireCount x) (w x))
      encIn (encOption encNat) :=
  upstreamBounded_polyTime hD hK hAG hOS hcap hPS hrem hi hwc hw
    (binary_add' (dagCache_arity_polyTime hK hi) (dagCache_outputCount_polyTime hK hi))

/-- Encoding of a 4-tuple of binary `ℕ` words for `pairWordsBounded`. -/
abbrev ePairWords4 : (ℕ × ℕ × ℕ × ℕ) ↪ List Bool :=
  encProd encNat (encProd encNat (encProd encNat encNat))

/-- Polynomial-time bounded evaluator for `Dag.pairWordsWith` at fixed fallback budget `4`,
returning the four words as a flat 4-tuple `(u, 3 * v, 3 * v + 1, owner)`. -/
def pairWordsBounded (D : AugDag) (K : DagCache) (AG : List Bool)
    (outSteps cap preSteps rem n i wireCount k : ℕ) : Option (ℕ × ℕ × ℕ × ℕ) :=
  let fuel := D.nodes.length
  let Ai := K.arity i
  let Oi := K.outputCount i
  let Si := K.size i
  if k < Ai then
    match D.argDesc K fuel i k with
    | none => none
    | some (g, a) =>
      match (gateDescBounded D K outSteps fuel i g).bind fun x => x.2[a]? with
      | none => none
      | some w =>
        match upstreamBounded D K AG outSteps cap preSteps rem i wireCount w k with
        | none => none
        | some u =>
          let vertex := wireCount + k
          some (u, 3 * vertex, 3 * vertex + 1, 3 * (n + g) + a)
  else if k - Ai < Oi then
    let o := k - Ai
    match outDescBounded D K outSteps fuel i o with
    | some (some w) =>
      match upstreamBounded D K AG outSteps cap preSteps rem i wireCount w k with
      | none => none
      | some u =>
        let vertex := wireCount + k
        some (u, 3 * vertex, 3 * vertex + 1, 3 * (n + Si + o))
    | _ => none
  else none

theorem pairWordsBounded_eq {D : AugDag} (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    {K : DagCache} (hK : K.Valid D) {outSteps cap preSteps rem n i wireCount k : ℕ}
    (hAll : AllNodesOk D K D.nodes.length outSteps cap preSteps)
    (hFam : AllNodesFamOk D K cap) (hi : i < D.nodes.length) :
    pairWordsBounded D K D.allGates outSteps cap preSteps rem n i wireCount k =
      (D.pairWordsWith K D.allGates 4 rem n i wireCount k).1.map fun v =>
        (v 0, v 1, v 2, v 3) := by
  unfold pairWordsBounded Dag.pairWordsWith dagCat
  dsimp only
  have hOS : dagOutSteps D i ≤ outSteps := (hAll i hi).1
  by_cases hkA : k < K.arity i
  case' pos =>
    rw [ite_eq_left hkA, ite_eq_left hkA]
    rcases D.argDesc K D.nodes.length i k with _ | ⟨g, a⟩
    · rfl
    dsimp only [Option.map_some]
    rw [gateDescBounded_eq hD hB hK hi hi hOS]
    cases (D.gateDesc K D.nodes.length i g).bind fun x => x.2[a]?
    · rfl
  case' neg =>
    rw [ite_eq_right hkA, ite_eq_right hkA]
    by_cases hkO : k - K.arity i < K.outputCount i
    case neg =>
      rw [ite_eq_right hkO, ite_eq_right hkO]
      rfl
    rw [ite_eq_left hkO, ite_eq_left hkO]
    dsimp only
    rw [outDescBounded_eq hD hB hK hi hi hOS]
    cases D.outDesc K D.nodes.length i (k - K.arity i)
    · rfl
  -- Both queries now have a wire and use the same upstream search.
  all_goals
    rename_i w
    dsimp only
    rw [upstreamBounded_eq hD hB hK hAll hFam hi]
    cases (D.upstreamWith K D.allGates 4 rem i wireCount w k).1 with
    | none => rfl
    | some u => simp [PairSweep.dagConsumerOwner]

theorem pairWordsBounded_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {D : γ → AugDag} {K : γ → DagCache} {AG : γ → List Bool}
    {outSteps cap preSteps rem i : γ → ℕ} {n wireCount k : γ → ℕ}
    (hD : ComputableInPolyTime D encIn eAugDag)
    (hK : ComputableInPolyTime K encIn eDagCache)
    (hAG : ComputableInPolyTime AG encIn (encList encBool))
    (hOS : ComputableInPolyTime outSteps encIn encUnary)
    (hcap : ComputableInPolyTime cap encIn encUnary)
    (hPS : ComputableInPolyTime preSteps encIn encUnary)
    (hrem : ComputableInPolyTime rem encIn encUnary)
    (hn : ComputableInPolyTime n encIn encNat)
    (hi : ComputableInPolyTime i encIn encUnary)
    (hwc : ComputableInPolyTime wireCount encIn encNat)
    (hk : ComputableInPolyTime k encIn encNat) :
    ComputableInPolyTime
      (fun x => pairWordsBounded (D x) (K x) (AG x) (outSteps x) (cap x) (preSteps x)
        (rem x) (n x) (i x) (wireCount x) (k x))
      encIn (encOption ePairWords4) := by
  have hfuel := augDag_nodeCount_polyTime hD
  have hAi := dagCache_arity_polyTime hK hi
  have hOi := dagCache_outputCount_polyTime hK hi
  have hSi := dagCache_size_polyTime hK hi
  -- Branch 1: k < Ai
  have hBr1 : ComputableInPolyTime
      (fun x =>
        match (D x).argDesc (K x) (D x).nodes.length (i x) (k x) with
        | none => none
        | some (g, a) =>
          match (gateDescBounded (D x) (K x) (outSteps x) (D x).nodes.length (i x) g).bind
              fun y => y.2[a]? with
          | none => none
          | some w =>
            match upstreamBounded (D x) (K x) (AG x) (outSteps x) (cap x) (preSteps x)
                (rem x) (i x) (wireCount x) w (k x) with
            | none => none
            | some u =>
              let vertex := wireCount x + k x
              some (u, 3 * vertex, 3 * vertex + 1, 3 * (n x + g) + a))
      encIn (encOption ePairWords4) := by
    have harg := argDesc_polyTime hD hK hfuel hi hk
    let encGA := encProd encIn (encProd encNat encNat)
    poly_fields ⟨hx, hg, ha⟩ from encGA
    have hgate := gateDescBounded_polyTime (hD.comp hx) (hK.comp hx) (hOS.comp hx)
      (hfuel.comp hx) (hi.comp hx) hg
    have hwire : ComputableInPolyTime
        (fun p : γ × (ℕ × ℕ) =>
          (gateDescBounded (D p.1) (K p.1) (outSteps p.1) (D p.1).nodes.length (i p.1) p.2.1).bind
            fun y => y.2[p.2.2]?)
        encGA (encOption encNat) := by
      let encG := encProd encGA encGate
      poly_fields ⟨hp, _, hl⟩ from encG
      have hlenL : ComputableInPolyTime (fun q => q.2.2.length) encG encUnary := by fun_prop
      have ha' := ha.comp hp
      have hgetU : ComputableInPolyTime (fun q => q.2.2[min q.2.2.length (q.1.2.2)]?)
          encG (encOption encNat) := by
        have hmin := binary_min_unary' hlenL ha'
        fun_prop
      have hbody : ComputableInPolyTime (fun q => q.2.2[q.1.2.2]?) encG (encOption encNat) :=
        (ite_decide (binary_lt' ha' (unary_to_binary.comp hlenL))
          hgetU (const (encOut := encOption encNat) none)).of_enc_eq fun q => by
          apply congrArg (encOption encNat)
          by_cases hlt : q.1.2.2 < q.2.2.length
          · simp [hlt, Nat.min_eq_right hlt.le]
          · simp [hlt]
      exact (optionElimPair hgate (const (encOut := encOption encNat) none) hbody).of_enc_eq
        fun p => by
          apply congrArg (encOption encNat)
          cases hg1 : gateDescBounded (D p.1) (K p.1) (outSteps p.1) (D p.1).nodes.length (i p.1)
              p.2.1 <;> simp [hg1]
    have hup := optionElimPair hwire (const (encOut := encOption ePairWords4) none)
      (by
        let encW := encProd encGA encNat
        poly_fields ⟨hp, hw⟩ from encW
        have hu := upstreamBounded_polyTime (hD.comp (hx.comp hp)) (hK.comp (hx.comp hp))
          (hAG.comp (hx.comp hp)) (hOS.comp (hx.comp hp)) (hcap.comp (hx.comp hp))
          (hPS.comp (hx.comp hp)) (hrem.comp (hx.comp hp)) (hi.comp (hx.comp hp))
          (hwc.comp (hx.comp hp)) hw (hk.comp (hx.comp hp))
        have hmk := optionElimPair hu (const (encOut := encOption ePairWords4) none)
          (by
            poly_fields ⟨hq, huV⟩ from encProd encW encNat
            have hv := binary_add' (hwc.comp (hx.comp (hp.comp hq)))
              (hk.comp (hx.comp (hp.comp hq)))
            have h3v := binary_mul' (const 3) hv
            have hown := binary_add'
              (binary_mul' (const 3) (binary_add' (hn.comp (hx.comp (hp.comp hq)))
                (hg.comp (hp.comp hq))))
              (ha.comp (hp.comp hq))
            exact (optionSome ePairWords4).comp
              (huV.prod (h3v.prod ((binary_add' h3v (const 1)).prod hown))))
        exact hmk)
    exact (optionElimPair harg (const (encOut := encOption ePairWords4) none) hup).of_enc_eq
      fun x => by
        apply congrArg (encOption ePairWords4)
        cases h1 : (D x).argDesc (K x) (D x).nodes.length (i x) (k x) with
        | none => rfl
        | some ga =>
          dsimp only [Function.comp_apply, Option.elim_some]
          cases h2 : (gateDescBounded (D x) (K x) (outSteps x) (D x).nodes.length (i x) ga.1).bind
              fun y => y.2[ga.2]? with
          | none => rfl
          | some w =>
            dsimp only [Function.comp_apply, Option.elim_some]
            cases h3 : upstreamBounded (D x) (K x) (AG x) (outSteps x) (cap x) (preSteps x)
                (rem x) (i x) (wireCount x) w (k x) <;> simp
  -- Branch 2: k - Ai < Oi
  have hBr2 : ComputableInPolyTime
      (fun x =>
        let o := k x - (K x).arity (i x)
        match outDescBounded (D x) (K x) (outSteps x) (D x).nodes.length (i x) o with
        | some (some w) =>
          match upstreamBounded (D x) (K x) (AG x) (outSteps x) (cap x) (preSteps x)
              (rem x) (i x) (wireCount x) w (k x) with
          | none => none
          | some u =>
            let vertex := wireCount x + k x
            some (u, 3 * vertex, 3 * vertex + 1, 3 * (n x + (K x).size (i x) + o))
        | _ => none)
      encIn (encOption ePairWords4) := by
    have ho := binary_sub' hk hAi
    have hout := outDescBounded_polyTime hD hK hOS hfuel hi ho
    have hSomeW : ComputableInPolyTime
        (fun p : γ × ℕ =>
          match upstreamBounded (D p.1) (K p.1) (AG p.1) (outSteps p.1) (cap p.1) (preSteps p.1)
              (rem p.1) (i p.1) (wireCount p.1) p.2 (k p.1) with
          | none => none
          | some u =>
            let vertex := wireCount p.1 + k p.1
            some (u, 3 * vertex, 3 * vertex + 1,
              3 * (n p.1 + (K p.1).size (i p.1) + (k p.1 - (K p.1).arity (i p.1)))))
        (encProd encIn encNat) (encOption ePairWords4) := by
      let encW := encProd encIn encNat
      poly_fields ⟨hx, hw⟩ from encW
      have hu := upstreamBounded_polyTime (hD.comp hx) (hK.comp hx) (hAG.comp hx) (hOS.comp hx)
        (hcap.comp hx) (hPS.comp hx) (hrem.comp hx) (hi.comp hx) (hwc.comp hx) hw (hk.comp hx)
      exact (optionElimPair hu (const (encOut := encOption ePairWords4) none)
        (by
          poly_fields ⟨hq, huV⟩ from encProd encW encNat
          have hv := binary_add' (hwc.comp (hx.comp hq)) (hk.comp (hx.comp hq))
          have h3v := binary_mul' (const 3) hv
          have hown := binary_mul' (const 3)
            (binary_add' (binary_add' (hn.comp (hx.comp hq)) (hSi.comp (hx.comp hq)))
              (ho.comp (hx.comp hq)))
          exact (optionSome ePairWords4).comp
            (huV.prod (h3v.prod ((binary_add' h3v (const 1)).prod hown))))).of_enc_eq fun p => by
          apply congrArg (encOption ePairWords4)
          cases h1 : upstreamBounded (D p.1) (K p.1) (AG p.1) (outSteps p.1) (cap p.1)
              (preSteps p.1) (rem p.1) (i p.1) (wireCount p.1) p.2 (k p.1) <;>
            simp [h1]
    have hInner := optionElimPair (snd encIn (encOption encNat))
      (const (encOut := encOption ePairWords4) none)
      (hSomeW.comp ((fst encIn (encOption encNat)).comp (fst _ _) |>.prod (snd _ _)))
    have hres := optionElimPair hout (const (encOut := encOption ePairWords4) none) hInner
    exact hres.of_enc_eq fun x => by
      apply congrArg (encOption ePairWords4)
      cases h1 : outDescBounded (D x) (K x) (outSteps x) (D x).nodes.length (i x)
          (k x - (K x).arity (i x)) with
      | none => simp [h1]
      | some v =>
        dsimp only [Function.comp_apply, Option.elim_some]
        cases v with
        | none => simp [h1]
        | some w => simp [h1]
  have hfull := ite_decide (binary_lt' hk hAi) hBr1
    (ite_decide (binary_lt' (binary_sub' hk hAi) hOi) hBr2
      (const (encOut := encOption ePairWords4) none))
  refine hfull.of_enc_eq fun x => ?_
  apply congrArg (encOption ePairWords4)
  unfold pairWordsBounded; dsimp only [Function.comp_apply]
  by_cases h1 : k x < (K x).arity (i x)
  · simp [h1]
  · simp only [h1, ↓reduceIte]
    by_cases h2 : k x - (K x).arity (i x) < (K x).outputCount (i x)
    · simp only [h2, ↓reduceIte]; rfl
    · simp [h2]

/-! #### End-to-end polynomial-time sliced oracles on `augmentedDagSlice` -/

/-- End-to-end polynomial-time `outDesc` oracle on `augmentedDagSlice`. -/
def augSliceOutDesc (emit : EventOutput.Family) (addr : PublicWiring.AddressFamily)
    (sel : PublicWiring.SelectFamily) (cmp : RowAdjacency.Family)
    (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    {r : ℕ} (w n t : ℕ) (p : List (Instruction .exact r)) (pc : ℕ) (dst : Fin 23)
    (adviceLen base : ℕ) (addrsSlice valsSlice : List ℕ) (o : ℕ) : Option ℕ :=
  let W := w + 1
  let origL := ClockLeaves.ofFamilies emit addr sel cmp family alu W
    (RowAdjacency.busWidth r W pc t) p
  let writL := ClockLeaves.ofFamilies emit addr sel cmp family alu W
    (RowAdjacency.busWidth 40 W 0 (PublicCount.writerTicks W n t)) (writerInstructions dst)
  let D := augmentedDagSlice emit addr sel cmp family alu w n t p pc dst adviceLen base
    addrsSlice valsSlice
  (outDescBounded D D.cache (augOutSteps origL writL w n t adviceLen) D.nodes.length D.root o).join

theorem augSliceOutDesc_polyTime (emit : EventOutput.Family) (addr : PublicWiring.AddressFamily)
    (sel : PublicWiring.SelectFamily) (cmp : RowAdjacency.Family)
    (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    {r : ℕ} (p : List (Instruction .exact r)) (dst : Fin 23)
    {γ : Type} {encIn : γ ↪ List Bool}
    {w n t pc adviceLen base o : γ → ℕ} {addrs vals : γ → List ℕ}
    (hw : ComputableInPolyTime w encIn encUnary)
    (hn : ComputableInPolyTime n encIn encNat)
    (ht : ComputableInPolyTime t encIn encNat)
    (hpc : ComputableInPolyTime pc encIn encNat)
    (hadv : ComputableInPolyTime adviceLen encIn encNat)
    (hbase : ComputableInPolyTime base encIn encNat)
    (haddrs : ComputableInPolyTime addrs encIn (encList encNat))
    (hvals : ComputableInPolyTime vals encIn (encList encNat))
    (ho : ComputableInPolyTime o encIn encNat) :
    ComputableInPolyTime
      (fun x => augSliceOutDesc emit addr sel cmp family alu (w x) (n x) (t x) p (pc x) dst
        (adviceLen x) (base x) (addrs x) (vals x) (o x))
      encIn (encOption encNat) := by
  unfold augSliceOutDesc
  obtain ⟨horig, hwrit⟩ :=
    augmentedClockLeaves_polyTime emit addr sel cmp family alu p dst hw hn ht hpc
  have hD := augmentedDagSlice_polyTime emit addr sel cmp family alu p dst hw hn ht hpc hadv hbase
    haddrs hvals
  have hK := dag_cache_polyTime hD
  have hOS := augOutSteps_polyTime horig hwrit hw hn ht hadv
  have hlen := augDag_nodeCount_polyTime hD
  have hout := outDescBounded_polyTime hD hK hOS hlen (augDag_root_polyTime hD) ho
  exact (optionElimPair hout (const (encOut := encOption encNat) none)
    (snd encIn (encOption encNat))).of_enc_eq fun x => by
      apply congrArg (encOption encNat)
      dsimp only [Function.comp_apply]
      cases outDescBounded _ _ _ _ _ _ <;> simp

theorem augSliceOutDesc_eq_empty_slice (emit : EventOutput.Family)
    (addr : PublicWiring.AddressFamily) (sel : PublicWiring.SelectFamily)
    (cmp : RowAdjacency.Family) (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    {r : ℕ} (w n t : ℕ) (p : List (Instruction .exact r)) (s : Registers r)
    (advice : List (Fin (2 ^ ((w + 1) + 1)) × Fin (2 ^ (w + 1))))
    (dst : Fin 23) (hr : 1 ≤ r) (ht : 2 ≤ t) (hfit : WriterFits r (w + 1) n t) (o : ℕ) :
    let D := augmentedDag emit addr sel cmp family alu w n t p s advice dst
    augSliceOutDesc emit addr sel cmp family alu w n t p s.pc dst advice.length 0 [] [] o =
      D.outDesc D.cache D.nodes.length D.root o := by
  dsimp only [augSliceOutDesc]
  set D0 := augmentedDagSlice emit addr sel cmp family alu w n t p s.pc dst advice.length 0 [] []
  have hV := augmentedDagSlice_valid emit addr sel cmp family alu w n t p s.pc dst hfit
    advice.length 0 [] []
  have hAll := buildAugmentedGraphRaw_all_bounds hr ht hV.1 hV.2.1 (Dag.cache_valid _) rfl
  rw [outDescBounded_eq hV.1 hV.2.1 (Dag.cache_valid _) hV.2.2.1 hV.2.2.1
    (hAll D0.root hV.2.2.1).1, Option.join_some]
  exact augmentedDag_outDesc_eq_empty_slice emit addr sel cmp family alu w n t p s advice dst ht
    hfit o

/-- End-to-end polynomial-time `gateDesc` oracle on `augmentedDagSlice`. -/
def augSliceGateDesc (emit : EventOutput.Family) (addr : PublicWiring.AddressFamily)
    (sel : PublicWiring.SelectFamily) (cmp : RowAdjacency.Family)
    (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    {r : ℕ} (w n t : ℕ) (p : List (Instruction .exact r)) (pc : ℕ) (dst : Fin 23)
    (adviceLen base : ℕ) (addrsSlice valsSlice : List ℕ) (g : ℕ) :
    Option (Circuits.Boolean.Op × List ℕ) :=
  let W := w + 1
  let origL := ClockLeaves.ofFamilies emit addr sel cmp family alu W
    (RowAdjacency.busWidth r W pc t) p
  let writL := ClockLeaves.ofFamilies emit addr sel cmp family alu W
    (RowAdjacency.busWidth 40 W 0 (PublicCount.writerTicks W n t)) (writerInstructions dst)
  let D := augmentedDagSlice emit addr sel cmp family alu w n t p pc dst adviceLen base
    addrsSlice valsSlice
  gateDescBounded D D.cache (augOutSteps origL writL w n t adviceLen) D.nodes.length D.root g

theorem augSliceGateDesc_polyTime (emit : EventOutput.Family) (addr : PublicWiring.AddressFamily)
    (sel : PublicWiring.SelectFamily) (cmp : RowAdjacency.Family)
    (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    {r : ℕ} (p : List (Instruction .exact r)) (dst : Fin 23)
    {γ : Type} {encIn : γ ↪ List Bool}
    {w n t pc adviceLen base g : γ → ℕ} {addrs vals : γ → List ℕ}
    (hw : ComputableInPolyTime w encIn encUnary)
    (hn : ComputableInPolyTime n encIn encNat)
    (ht : ComputableInPolyTime t encIn encNat)
    (hpc : ComputableInPolyTime pc encIn encNat)
    (hadv : ComputableInPolyTime adviceLen encIn encNat)
    (hbase : ComputableInPolyTime base encIn encNat)
    (haddrs : ComputableInPolyTime addrs encIn (encList encNat))
    (hvals : ComputableInPolyTime vals encIn (encList encNat))
    (hg : ComputableInPolyTime g encIn encNat) :
    ComputableInPolyTime
      (fun x => augSliceGateDesc emit addr sel cmp family alu (w x) (n x) (t x) p (pc x) dst
        (adviceLen x) (base x) (addrs x) (vals x) (g x))
      encIn (encOption encGate) := by
  unfold augSliceGateDesc
  obtain ⟨horig, hwrit⟩ :=
    augmentedClockLeaves_polyTime emit addr sel cmp family alu p dst hw hn ht hpc
  have hD := augmentedDagSlice_polyTime emit addr sel cmp family alu p dst hw hn ht hpc hadv hbase
    haddrs hvals
  have hK := dag_cache_polyTime hD
  have hOS := augOutSteps_polyTime horig hwrit hw hn ht hadv
  have hlen := augDag_nodeCount_polyTime hD
  exact gateDescBounded_polyTime hD hK hOS hlen (augDag_root_polyTime hD) hg

theorem augSliceGateDesc_eq_slice (emit : EventOutput.Family)
    (addr : PublicWiring.AddressFamily) (sel : PublicWiring.SelectFamily)
    (cmp : RowAdjacency.Family) (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    {r : ℕ} (w n t : ℕ) (p : List (Instruction .exact r)) (s : Registers r)
    (advice : List (Fin (2 ^ ((w + 1) + 1)) × Fin (2 ^ (w + 1))))
    (dst : Fin 23) (hr : 1 ≤ r) (ht : 2 ≤ t) (hfit : WriterFits r (w + 1) n t)
    (gLo cnt g : ℕ) (hg1 : gLo ≤ g) (hg2 : g < gLo + cnt) :
    let D0 := augmentedDagSlice emit addr sel cmp family alu w n t p s.pc dst advice.length 0 [] []
    let range :=
      adviceGateSliceRange D0 D0.cache (augmentedDagAdviceSubIdx t p) advice.length t gLo cnt
    let D := augmentedDag emit addr sel cmp family alu w n t p s advice dst
    augSliceGateDesc emit addr sel cmp family alu w n t p s.pc dst advice.length range.1
        (((advice.map (·.1.val)).drop range.1).take range.2)
        (((advice.map (·.2.val)).drop range.1).take range.2) g =
      D.gateDesc D.cache D.nodes.length D.root g := by
  dsimp only [augSliceGateDesc]
  set D0 := augmentedDagSlice emit addr sel cmp family alu w n t p s.pc dst advice.length 0 [] []
  set range :=
    adviceGateSliceRange D0 D0.cache (augmentedDagAdviceSubIdx t p) advice.length t gLo cnt
  set D1 := augmentedDagSlice emit addr sel cmp family alu w n t p s.pc dst advice.length range.1
    (((advice.map (·.1.val)).drop range.1).take range.2)
    (((advice.map (·.2.val)).drop range.1).take range.2)
  have hV := augmentedDagSlice_valid emit addr sel cmp family alu w n t p s.pc dst hfit
    advice.length range.1 (((advice.map (·.1.val)).drop range.1).take range.2)
    (((advice.map (·.2.val)).drop range.1).take range.2)
  have hAll := buildAugmentedGraphRaw_all_bounds hr ht hV.1 hV.2.1 (Dag.cache_valid _) rfl
  rw [gateDescBounded_eq hV.1 hV.2.1 (Dag.cache_valid _) hV.2.2.1 hV.2.2.1
    (hAll D1.root hV.2.2.1).1]
  exact augmentedDag_gateDesc_eq_slice emit addr sel cmp family alu w n t p s advice dst ht hfit
    gLo cnt g hg1 hg2

/-- End-to-end polynomial-time `terminalPort` oracle on `augmentedDagSlice`. -/
def augSliceTerminalPort (emit : EventOutput.Family) (addr : PublicWiring.AddressFamily)
    (sel : PublicWiring.SelectFamily) (cmp : RowAdjacency.Family)
    (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    {r : ℕ} (w n t : ℕ) (p : List (Instruction .exact r)) (pc : ℕ) (dst : Fin 23)
    (adviceLen base : ℕ) (addrsSlice valsSlice : List ℕ) (wireCount wire : ℕ) : Option ℕ :=
  let W := w + 1
  let origL := ClockLeaves.ofFamilies emit addr sel cmp family alu W
    (RowAdjacency.busWidth r W pc t) p
  let writL := ClockLeaves.ofFamilies emit addr sel cmp family alu W
    (RowAdjacency.busWidth 40 W 0 (PublicCount.writerTicks W n t)) (writerInstructions dst)
  let D := augmentedDagSlice emit addr sel cmp family alu w n t p pc dst adviceLen base
    addrsSlice valsSlice
  terminalPortBounded D D.cache D.allGates
    (augOutSteps origL writL w n t adviceLen)
    (augPreCap origL writL r w n t pc adviceLen)
    (augPreSteps origL writL r w n t pc adviceLen)
    (augRemBound origL writL r w n t pc adviceLen)
    D.root wireCount wire

theorem augSliceTerminalPort_polyTime (emit : EventOutput.Family)
    (addr : PublicWiring.AddressFamily) (sel : PublicWiring.SelectFamily)
    (cmp : RowAdjacency.Family) (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    {r : ℕ} (p : List (Instruction .exact r)) (dst : Fin 23)
    {γ : Type} {encIn : γ ↪ List Bool}
    {w n t pc adviceLen base wireCount wire : γ → ℕ} {addrs vals : γ → List ℕ}
    (hw : ComputableInPolyTime w encIn encUnary)
    (hn : ComputableInPolyTime n encIn encNat)
    (ht : ComputableInPolyTime t encIn encNat)
    (hpc : ComputableInPolyTime pc encIn encNat)
    (hadv : ComputableInPolyTime adviceLen encIn encNat)
    (hbase : ComputableInPolyTime base encIn encNat)
    (haddrs : ComputableInPolyTime addrs encIn (encList encNat))
    (hvals : ComputableInPolyTime vals encIn (encList encNat))
    (hwc : ComputableInPolyTime wireCount encIn encNat)
    (hwire : ComputableInPolyTime wire encIn encNat) :
    ComputableInPolyTime
      (fun x => augSliceTerminalPort emit addr sel cmp family alu (w x) (n x) (t x) p (pc x) dst
        (adviceLen x) (base x) (addrs x) (vals x) (wireCount x) (wire x))
      encIn (encOption encNat) := by
  unfold augSliceTerminalPort
  obtain ⟨horig, hwrit⟩ :=
    augmentedClockLeaves_polyTime emit addr sel cmp family alu p dst hw hn ht hpc
  have hD := augmentedDagSlice_polyTime emit addr sel cmp family alu p dst hw hn ht hpc hadv hbase
    haddrs hvals
  exact terminalPortBounded_polyTime hD (dag_cache_polyTime hD) (dag_allGates_polyTime hD)
    (augOutSteps_polyTime horig hwrit hw hn ht hadv)
    (augPreCap_polyTime horig hwrit (const r) hw hn ht hpc hadv)
    (augPreSteps_polyTime horig hwrit (const r) hw hn ht hpc hadv)
    (augRemBound_polyTime horig hwrit (const r) hw hn ht hpc hadv)
    (augDag_root_polyTime hD) hwc hwire

theorem augSliceTerminalPort_eq_empty_slice (emit : EventOutput.Family)
    (addr : PublicWiring.AddressFamily) (sel : PublicWiring.SelectFamily)
    (cmp : RowAdjacency.Family) (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    {r : ℕ} (w n t : ℕ) (p : List (Instruction .exact r)) (s : Registers r)
    (advice : List (Fin (2 ^ ((w + 1) + 1)) × Fin (2 ^ (w + 1))))
    (dst : Fin 23) (hr : 1 ≤ r) (ht : 2 ≤ t) (hfit : WriterFits r (w + 1) n t)
    {L : PairSweep.Layout}
    (hcount : L.count = (PairSweep.orderedConsumers
      (augmentedGraphCircuit emit addr sel cmp family alu w n t p s advice dst hfit)).length)
    (rest : ℕ → ℕ) (wire : ℕ) :
    augSliceTerminalPort emit addr sel cmp family alu w n t p s.pc dst advice.length 0 [] []
        L.wireCount wire =
      some (PairSweep.upstream L (PairSweep.circuitConsumerMemory
        (augmentedGraphCircuit emit addr sel cmp family alu w n t p s advice dst hfit) L
        ((finCongr hcount).trans (PairSweep.consumerOrder _)) rest) wire L.count) := by
  dsimp only [augSliceTerminalPort]
  set D0 := augmentedDagSlice emit addr sel cmp family alu w n t p s.pc dst advice.length 0 [] []
  have hV := augmentedDagSlice_valid emit addr sel cmp family alu w n t p s.pc dst hfit
    advice.length 0 [] []
  have hAll := buildAugmentedGraphRaw_all_bounds hr ht hV.1 hV.2.1 (Dag.cache_valid _) rfl
  have hcapPos : 1 ≤ augPreCap
      (ClockLeaves.ofFamilies emit addr sel cmp family alu (w + 1)
        (RowAdjacency.busWidth r (w + 1) s.pc t) p)
      (ClockLeaves.ofFamilies emit addr sel cmp family alu (w + 1)
        (RowAdjacency.busWidth 40 (w + 1) 0 (PublicCount.writerTicks (w + 1) n t))
        (writerInstructions dst))
      r w n t s.pc advice.length := by
    unfold augPreCap; dsimp only; omega
  have hFam := buildAugmentedGraphRaw_fam_ok rfl hV.1 (Dag.cache_valid _) hcapPos
  rw [terminalPortBounded_eq hV.1 hV.2.1 (Dag.cache_valid _) hAll hFam hV.2.2.1]
  exact augmentedDag_terminalPort_eq_empty_slice emit addr sel cmp family alu w n t p s advice dst
    hr ht hfit hcount rest le_rfl

/-- End-to-end polynomial-time `pairWords` oracle on `augmentedDagSlice`. -/
def augSlicePairWords (emit : EventOutput.Family) (addr : PublicWiring.AddressFamily)
    (sel : PublicWiring.SelectFamily) (cmp : RowAdjacency.Family)
    (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    {r : ℕ} (w n t : ℕ) (p : List (Instruction .exact r)) (pc : ℕ) (dst : Fin 23)
    (adviceLen base : ℕ) (addrsSlice valsSlice : List ℕ) (inp wireCount k : ℕ) :
    Option (ℕ × ℕ × ℕ × ℕ) :=
  let W := w + 1
  let origL := ClockLeaves.ofFamilies emit addr sel cmp family alu W
    (RowAdjacency.busWidth r W pc t) p
  let writL := ClockLeaves.ofFamilies emit addr sel cmp family alu W
    (RowAdjacency.busWidth 40 W 0 (PublicCount.writerTicks W n t)) (writerInstructions dst)
  let D := augmentedDagSlice emit addr sel cmp family alu w n t p pc dst adviceLen base
    addrsSlice valsSlice
  pairWordsBounded D D.cache D.allGates
    (augOutSteps origL writL w n t adviceLen)
    (augPreCap origL writL r w n t pc adviceLen)
    (augPreSteps origL writL r w n t pc adviceLen)
    (augRemBound origL writL r w n t pc adviceLen)
    inp D.root wireCount k

theorem augSlicePairWords_polyTime (emit : EventOutput.Family)
    (addr : PublicWiring.AddressFamily) (sel : PublicWiring.SelectFamily)
    (cmp : RowAdjacency.Family) (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    {r : ℕ} (p : List (Instruction .exact r)) (dst : Fin 23)
    {γ : Type} {encIn : γ ↪ List Bool}
    {w n t pc adviceLen base inp wireCount k : γ → ℕ} {addrs vals : γ → List ℕ}
    (hw : ComputableInPolyTime w encIn encUnary)
    (hn : ComputableInPolyTime n encIn encNat)
    (ht : ComputableInPolyTime t encIn encNat)
    (hpc : ComputableInPolyTime pc encIn encNat)
    (hadv : ComputableInPolyTime adviceLen encIn encNat)
    (hbase : ComputableInPolyTime base encIn encNat)
    (haddrs : ComputableInPolyTime addrs encIn (encList encNat))
    (hvals : ComputableInPolyTime vals encIn (encList encNat))
    (hinp : ComputableInPolyTime inp encIn encNat)
    (hwc : ComputableInPolyTime wireCount encIn encNat)
    (hk : ComputableInPolyTime k encIn encNat) :
    ComputableInPolyTime
      (fun x => augSlicePairWords emit addr sel cmp family alu (w x) (n x) (t x) p (pc x) dst
        (adviceLen x) (base x) (addrs x) (vals x) (inp x) (wireCount x) (k x))
      encIn (encOption ePairWords4) := by
  unfold augSlicePairWords
  obtain ⟨horig, hwrit⟩ :=
    augmentedClockLeaves_polyTime emit addr sel cmp family alu p dst hw hn ht hpc
  have hD := augmentedDagSlice_polyTime emit addr sel cmp family alu p dst hw hn ht hpc hadv hbase
    haddrs hvals
  exact pairWordsBounded_polyTime hD (dag_cache_polyTime hD) (dag_allGates_polyTime hD)
    (augOutSteps_polyTime horig hwrit hw hn ht hadv)
    (augPreCap_polyTime horig hwrit (const r) hw hn ht hpc hadv)
    (augPreSteps_polyTime horig hwrit (const r) hw hn ht hpc hadv)
    (augRemBound_polyTime horig hwrit (const r) hw hn ht hpc hadv)
    hinp (augDag_root_polyTime hD) hwc hk

theorem augSlicePairWords_eq_slice (emit : EventOutput.Family)
    (addr : PublicWiring.AddressFamily) (sel : PublicWiring.SelectFamily)
    (cmp : RowAdjacency.Family) (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    {r : ℕ} (w n t : ℕ) (p : List (Instruction .exact r)) (s : Registers r)
    (advice : List (Fin (2 ^ ((w + 1) + 1)) × Fin (2 ^ (w + 1))))
    (dst : Fin 23) (hr : 1 ≤ r) (ht : 2 ≤ t) (hfit : WriterFits r (w + 1) n t)
    {L : PairSweep.Layout}
    (hcount : L.count = (PairSweep.orderedConsumers
      (augmentedGraphCircuit emit addr sel cmp family alu w n t p s advice dst hfit)).length)
    (rest : ℕ → ℕ) {kLo cnt k : ℕ} (hk1 : kLo ≤ k) (hk2 : k < kLo + cnt)
    (hk : k < L.count) :
    let D0 := augmentedDagSlice emit addr sel cmp family alu w n t p s.pc dst advice.length 0 [] []
    let range :=
      adviceLinkSliceRange D0 D0.cache (augmentedDagAdviceSubIdx t p) advice.length t kLo cnt
    let inp := (PublicClock.clockWidth (OutputBuses.rowWidth r (RowAdjacency.busWidth r (w + 1)
      s.pc t)) ((w + 1) + 1) t + PublicClock.clockWidth (OutputBuses.rowWidth 40
      (RowAdjacency.busWidth 40 (w + 1) 0 (PublicCount.writerTicks (w + 1) n t))) ((w + 1) + 1)
      (PublicCount.writerTicks (w + 1) n t)) + Jobs.Writer.StreamPipeline.bitCount (w + 1) n t
    let vec := PairSweep.pairWords L (PairSweep.circuitConsumerMemory
      (augmentedGraphCircuit emit addr sel cmp family alu w n t p s advice dst hfit) L
      ((finCongr hcount).trans (PairSweep.consumerOrder _)) rest) k
    augSlicePairWords emit addr sel cmp family alu w n t p s.pc dst advice.length range.1
        (((advice.map (·.1.val)).drop range.1).take range.2)
        (((advice.map (·.2.val)).drop range.1).take range.2) inp L.wireCount k =
      some (vec 0, vec 1, vec 2, vec 3) := by
  dsimp only [augSlicePairWords]
  set D0 := augmentedDagSlice emit addr sel cmp family alu w n t p s.pc dst advice.length 0 [] []
  set range :=
    adviceLinkSliceRange D0 D0.cache (augmentedDagAdviceSubIdx t p) advice.length t kLo cnt
  set D1 := augmentedDagSlice emit addr sel cmp family alu w n t p s.pc dst advice.length range.1
    (((advice.map (·.1.val)).drop range.1).take range.2)
    (((advice.map (·.2.val)).drop range.1).take range.2)
  have hV := augmentedDagSlice_valid emit addr sel cmp family alu w n t p s.pc dst hfit
    advice.length range.1 (((advice.map (·.1.val)).drop range.1).take range.2)
    (((advice.map (·.2.val)).drop range.1).take range.2)
  have hAll := buildAugmentedGraphRaw_all_bounds hr ht hV.1 hV.2.1 (Dag.cache_valid _) rfl
  have hcapPos : 1 ≤ augPreCap
      (ClockLeaves.ofFamilies emit addr sel cmp family alu (w + 1)
        (RowAdjacency.busWidth r (w + 1) s.pc t) p)
      (ClockLeaves.ofFamilies emit addr sel cmp family alu (w + 1)
        (RowAdjacency.busWidth 40 (w + 1) 0 (PublicCount.writerTicks (w + 1) n t))
        (writerInstructions dst))
      r w n t s.pc advice.length := by
    unfold augPreCap; dsimp only; omega
  have hFam := buildAugmentedGraphRaw_fam_ok rfl hV.1 (Dag.cache_valid _) hcapPos
  rw [pairWordsBounded_eq hV.1 hV.2.1 (Dag.cache_valid _) hAll hFam hV.2.2.1]
  rw [augmentedDag_pairWords_eq_slice emit addr sel cmp family alu w n t p s advice dst hr ht hfit
    hcount rest hk1 hk2 hk le_rfl]
  rfl

end TopLevelOracles

end Cslib.WordRAM.RegisterTrace.Compiler.DagPolyTime
