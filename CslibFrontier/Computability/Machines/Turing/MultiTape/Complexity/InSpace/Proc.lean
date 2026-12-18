/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Script
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.RawProc
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Cases
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunProp
import CslibFrontier.Tactic.EncLen

/-!
# Procedures

A procedure of a recursion with calls: its frames, the answer on a frame and a returned value, in
linear space, and the script that it follows. Procedures are composed in sequence and by loops.
At the boundary of two parts they make an empty request, so that the answer of a composed procedure
is that of one of its parts.

## Main definitions

* `Turing.MultiTapeTM.Proc`: procedures, with an underlying `RawProc` (`Proc.raw`).
* `Turing.MultiTapeTM.Proc.ask`, `Turing.MultiTapeTM.Proc.seq`, `Turing.MultiTapeTM.Proc.loop`,
  `Turing.MultiTapeTM.Proc.forRange`, `Turing.MultiTapeTM.Proc.forDown`: a request, sequence and
  loops.
* `Turing.MultiTapeTM.Proc.map`, `Turing.MultiTapeTM.Proc.comap`,
  `Turing.MultiTapeTM.Proc.mapAsk`: change of the result, the parameters and the requests.

## Main results

* `Turing.MultiTapeTM.Proc.run_seqScript`, `Turing.MultiTapeTM.Proc.run_forRange`,
  `Turing.MultiTapeTM.Proc.run_forDown`: the runs of composed procedures.
* `Turing.MultiTapeTM.Proc.saves_seq`, `Turing.MultiTapeTM.Proc.saves_loop`,
  `Turing.MultiTapeTM.Proc.saves_forRange_cases`, `Turing.MultiTapeTM.Proc.saves_forDown_cases`: the
  length of the frames that a composed procedure saves.
-/

public section

namespace Turing.MultiTapeTM

open ComputableInSpaceWithOutput

/-- A procedure with parameters `Par`, requests `Q`, answers `β` and results `R`. -/
structure Proc {Par Q β R : Type} (encP : Par ↪ List Bool) (encQ : Q ↪ List Bool)
    (encB : β ↪ List Bool) (encR : R ↪ List Bool) extends raw : RawProc encP encQ encB encR where
  /-- The script. -/
  script : Par → Script Q β R
  /-- The results that are possible, for any answers. -/
  Res : Par → R → Prop
  follows : ∀ p, Script.Follows (fun c => view (p, c)) (Saves p) (script p) (start p, none)
  all : ∀ p, (script p).All (Res p)

/-- The parameters of a round of a loop: those of the loop, framed, its result so far, framed, and
an item. -/
abbrev encRound {Par R ι : Type} (encP : Par ↪ List Bool) (encR : R ↪ List Bool)
    (encI : ι ↪ List Bool) : Par × R × ι ↪ List Bool :=
  encProd encP (encProd encR encI)

section Raw

variable {Par Q β R σ : Type} {encP : Par ↪ List Bool} {encQ : Q ↪ List Bool}
  {encB : β ↪ List Bool} {encR : R ↪ List Bool}

/-- **The run of a procedure** is that of its script. -/
theorem Proc.runsTo_raw (p : Proc encP encQ encB encR) (x : Par) (oracle : Q → σ → β × σ) (s : σ) :
    p.raw.RunsTo x oracle (p.start x, none) s ((p.script x).run oracle s) := by
  have h {q : Script Q β R} {c : p.Z × Option β}
      (hf : Script.Follows (fun c => p.view (x, c)) (p.Saves x) q c) (s : σ) :
      p.raw.RunsTo x oracle c s (q.run oracle s) := by
    induction q generalizing c s with
    | pure r => exact .ret hf
    | liftBind q next ih =>
      obtain ⟨z, hz, hok, hnext⟩ := hf
      exact .ask hz hok (ih _ (hnext _) _)
  exact h (p.follows x) s

end Raw

namespace Proc

variable {Par Q β R R' ι : Type} {encP : Par ↪ List Bool} {encQ : Q ↪ List Bool}
  {encB : β ↪ List Bool} {encR : R ↪ List Bool} {encR' : R' ↪ List Bool} {encI : ι ↪ List Bool}

/-- A request, and a function of the answer. -/
@[expose] def ask (q : Par → Q) (f : Par × β → R)
    (hq : ComputableInSpaceWithOutput q encP encQ fun p => (encP p).length)
    (hf : ComputableInSpaceWithOutput f (encProd encP encB) encR fun p =>
      (encProd encP encB p).length) :
    Proc encP encQ encB encR where
  Z := Unit
  enc := encUnit
  start _ := ()
  view := fun (p, _, o) => o.elim (.inl ((), q p)) fun b => .inr (f (p, b))
  script p := .ask (q p) fun b => .ret (f (p, b))
  Saves p _ q' := q' = q p
  Res p r := ∃ b, r = f (p, b)
  start_space := budget_const ()
  view_space := by
    have h := optionElimSnd (encE := encSum (encProd encUnit encQ) encR)
      (f := fun p => Sum.inl ((), q p)) (g := fun p : Par × β => Sum.inr (f p))
      (budget_sumInl (budget_prod (budget_const ()) hq)) (budget_sumInr hf)
    exact budget_comp_linear h (budget_prod (fst encP (encProd encUnit (encSilentOption encB)))
      (snd encP (encProd encUnit (encSilentOption encB))).snd')
  follows p := ⟨(), rfl, rfl, fun _ => rfl⟩
  all _ b := ⟨b, rfl⟩

/-- The script of two procedures in sequence. -/
@[expose] def seqScript (noop : Q) (p : Script Q β R) (k : R → Script Q β R') : Script Q β R' :=
  p.bind fun r => Script.ask noop fun _ => k r

section Seq

variable (p : Proc encP encQ encB encR) (k : Proc (encProd encP encR) encQ encB encR') (noop : Q)

/-- The answer of a sequence in its first part. -/
@[expose] def seqFst : ((p.Z × Q) ⊕ R) → ((p.Z ⊕ R × Option k.Z) × Q) ⊕ R' :=
  Sum.elim (fun q => .inl (.inl q.1, q.2)) fun r => .inl (.inr (r, none), noop)

/-- The answer of a sequence in its second part. -/
@[expose] def seqSnd (p : Proc encP encQ encB encR) (k : Proc (encProd encP encR) encQ encB encR')
    (q : R × ((k.Z × Q) ⊕ R')) : ((p.Z ⊕ R × Option k.Z) × Q) ⊕ R' :=
  q.2.elim (fun q' => .inl (.inr (q.1, some q'.1), q'.2)) .inr

/-- The answer of a sequence. -/
@[expose] def seqView : Par × ((p.Z ⊕ R × Option k.Z) × Option β) →
    ((p.Z ⊕ R × Option k.Z) × Q) ⊕ R' :=
  fun (x, z, o) => z.elim (fun z => seqFst p k noop (p.view (x, (z, o)))) fun y =>
    seqSnd p k (y.1, k.raw.again (x, y.1) y.2 o)

/-- The frames that a sequence saves. -/
@[expose] def SeqSaves (p : Proc encP encQ encB encR) (k : Proc (encProd encP encR) encQ encB encR')
    (noop : Q) (x : Par) (z : p.Z ⊕ R × Option k.Z) (q : Q) : Prop :=
  z.elim (fun z => p.Saves x z q) fun y => p.Res x y.1 ∧
    ((y.2 = none ∧ q = noop) ∨ ∃ z, y.2 = some z ∧ k.Saves (x, y.1) z q)

private theorem seq_view_space :
    ComputableInSpaceWithOutput (seqView p k noop)
      (encProcViewInput encP (encSum p.enc (encProd encR (encSilentOption k.enc))) encB)
      (encProcViewOutput (encSum p.enc (encProd encR (encSilentOption k.enc))) encQ encR')
      fun q => (encProcViewInput encP (encSum p.enc (encProd encR (encSilentOption k.enc)))
        encB q).length := by
  have h₁ : ComputableInSpaceWithOutput (seqFst p k noop) (encSum (encProd p.enc encQ) encR)
      (encSum (encProd (encSum p.enc (encProd encR (encSilentOption k.enc))) encQ) encR')
      fun q => (encSum (encProd p.enc encQ) encR q).length :=
    sumElim (budget_sumInl (budget_prod (budget_sumInl (fst p.enc encQ)) (snd p.enc encQ)))
      (budget_sumInl (budget_prod (budget_sumInr (budget_prod (budget_id (.refl _))
        (budget_const none))) (budget_const noop)))
  have h₂ :
    ComputableInSpaceWithOutput (seqSnd p k) (encProd encR (encSum (encProd k.enc encQ) encR'))
      (encSum (encProd (encSum p.enc (encProd encR (encSilentOption k.enc))) encQ) encR')
      fun q => (encProd encR (encSum (encProd k.enc encQ) encR') q).length := by
    have hr := fst encR (encProd k.enc encQ)
    have hq := snd encR (encProd k.enc encQ)
    exact sumElimSnd (budget_sumInl (budget_prod (budget_sumInr (budget_prod hr
      (budget_optionSome hq.fst'))) hq.snd')) (budget_sumInr (snd encR encR'))
  have hc := fst (encProd encP (encSilentOption encB)) p.enc
  have hb₁ := budget_comp_linear h₁ (budget_comp_linear p.view_space (budget_prod hc.fst'
    (budget_prod (snd (encProd encP (encSilentOption encB)) p.enc) hc.snd')))
  have hd := fst (encProd encP (encSilentOption encB)) (encProd encR (encSilentOption k.enc))
  have hy := snd (encProd encP (encSilentOption encB)) (encProd encR (encSilentOption k.enc))
  have hb₂ := budget_comp_linear h₂ (budget_prod hy.fst' (budget_comp_linear k.raw.again_space
    (budget_prod (budget_prod (budget_prod hd.fst' hy.fst') hd.snd') hy.snd')))
  have hx := fst encP (encProd (encSum p.enc (encProd encR (encSilentOption k.enc)))
    (encSilentOption encB))
  have hz := snd encP (encProd (encSum p.enc (encProd encR (encSilentOption k.enc)))
    (encSilentOption encB))
  have h := budget_comp_linear (sumElimSnd hb₁ hb₂)
    (budget_prod (budget_prod hx hz.snd') hz.fst')
  exact h

private theorem seq_follows (x : Par) :
    Script.Follows (fun c => seqView p k noop (x, c)) (SeqSaves p k noop x)
      (seqScript noop (p.script x) fun r => k.script (x, r)) (.inl (p.start x), none) := by
  have hk (r : R) (hr : p.Res x r) (b : β) : Script.Follows (fun c => seqView p k noop (x, c))
      (SeqSaves p k noop x) (k.script (x, r)) (.inr (r, none), some b) := by
    rw [← PFunctor.FreeM.bind_pure (k.script (x, r))]
    refine Script.Follows.bind (fun c c' => ∃ o b, c' = (.inr (r, o), b) ∧
      c = o.elim (k.start (x, r), none) fun z => (z, b)) ?_ ?_ (k.all (x, r))
      ⟨none, some b, rfl, rfl⟩ (k.follows (x, r))
    · rintro _ _ z q ⟨o, b, rfl, rfl⟩ hz hS
      refine ⟨.inr (r, some z), ?_, ⟨hr, .inr ⟨z, rfl, hS⟩⟩, fun b => ⟨some z, some b, rfl, rfl⟩⟩
      simp only [seqView, Sum.elim_inr, seqSnd, RawProc.again_eq, hz, Sum.elim_inl]
    · rintro _ _ v ⟨o, b, rfl, rfl⟩ - hv
      change seqView p k noop (x, .inr (r, o), b) = .inr v
      simp only [seqView, Sum.elim_inr, seqSnd, RawProc.again_eq, hv]
  refine Script.Follows.bind (fun c c' => c' = (.inl c.1, c.2)) ?_ ?_ (p.all x) rfl (p.follows x)
  · rintro c _ z q rfl hz hS
    refine ⟨.inl z, ?_, hS, fun b => rfl⟩
    simp only [seqView, Sum.elim_inl, seqFst, hz]
  · rintro c _ r rfl hr hv
    refine ⟨.inr (r, none), ?_, ⟨hr, .inl ⟨rfl, rfl⟩⟩, hk r hr⟩
    simp only [seqView, Sum.elim_inl, seqFst, hv, Sum.elim_inr]

/-- Two procedures in sequence. -/
@[expose] def seq : Proc encP encQ encB encR' where
  Z := p.Z ⊕ R × Option k.Z
  enc := encSum p.enc (encProd encR (encSilentOption k.enc))
  start x := .inl (p.start x)
  view := seqView p k noop
  script x := seqScript noop (p.script x) fun r => k.script (x, r)
  Saves := SeqSaves p k noop
  Res x r' := ∃ r, p.Res x r ∧ k.Res (x, r) r'
  start_space := budget_sumInl p.start_space
  view_space := by exact seq_view_space p k noop
  follows := by exact seq_follows p k noop
  all x := (p.all x).bind fun r hr _ => (k.all (x, r)).mono fun r' hr' => ⟨r, hr, hr'⟩

end Seq

/-! ### Change of the result, the parameters and the requests -/

section Map

/-- A function of the result. -/
@[expose] def map (p : Proc encP encQ encB encR) (f : Par × R → R')
    (hf : ComputableInSpaceWithOutput f (encProd encP encR) encR' fun q =>
      (encProd encP encR q).length) :
    Proc encP encQ encB encR' where
  Z := p.Z
  enc := p.enc
  start := p.start
  view x := (p.view x).elim .inl fun r => .inr (f (x.1, r))
  script x := (p.script x).bind fun r => Script.ret (f (x, r))
  Saves := p.Saves
  Res x r' := ∃ r, p.Res x r ∧ r' = f (x, r)
  start_space := p.start_space
  view_space := by
    have h := sumElimSnd (encE := encSum (encProd p.enc encQ) encR')
      (f := fun q : Par × (p.Z × Q) => Sum.inl q.2) (g := fun q : Par × R => Sum.inr (f q))
      (budget_sumInl (snd encP (encProd p.enc encQ))) (budget_sumInr hf)
    exact budget_comp_linear h (budget_prod (fst encP (encProd p.enc (encSilentOption encB)))
        p.view_space)
  follows x := by
    refine Script.Follows.bind Eq ?_ ?_ (p.all x) rfl (p.follows x)
    · rintro c _ z q rfl hz hS
      exact ⟨z, by simp only [hz, Sum.elim_inl], hS, fun _ => rfl⟩
    · rintro c _ r rfl - hv
      change (p.view (x, c)).elim _ _ = _
      simp only [hv, Sum.elim_inr]
  all x := (p.all x).bind fun r hr => ⟨r, hr, rfl⟩

/-- A function of the parameters. -/
@[expose] def comap {Par' : Type} {encP' : Par' ↪ List Bool} (p : Proc encP encQ encB encR)
    (f : Par' → Par) (hf : ComputableInSpaceWithOutput f encP' encP fun x => (encP' x).length) :
    Proc encP' encQ encB encR where
  Z := p.Z
  enc := p.enc
  start x := p.start (f x)
  view x := p.view (f x.1, x.2)
  script x := p.script (f x)
  Saves x := p.Saves (f x)
  Res x := p.Res (f x)
  start_space := budget_comp_linear p.start_space hf
  view_space := budget_comp_linear p.view_space (budget_prod
    (budget_comp_linear hf (fst encP' (encProd p.enc (encSilentOption encB))))
    (snd encP' (encProd p.enc (encSilentOption encB))))
  follows x := p.follows (f x)
  all x := p.all (f x)

/-- A function of the requests. -/
@[expose] def mapAsk {Q' : Type} {encQ' : Q' ↪ List Bool} (p : Proc encP encQ encB encR)
    (f : Par × Q → Q')
    (hf : ComputableInSpaceWithOutput f (encProd encP encQ) encQ' fun q =>
      (encProd encP encQ q).length) :
    Proc encP encQ' encB encR where
  Z := p.Z
  enc := p.enc
  start := p.start
  view x := (p.view x).map (Prod.map id fun q => f (x.1, q)) id
  script x := (p.script x).mapAsk fun q => f (x, q)
  Saves x z q' := ∃ q, p.Saves x z q ∧ q' = f (x, q)
  Res := p.Res
  start_space := p.start_space
  view_space := by
    have hx := fst encP (encProd p.enc encQ)
    have hq := snd encP (encProd p.enc encQ)
    have h := sumElimSnd (encE := encSum (encProd p.enc encQ') encR)
      (f := fun q : Par × (p.Z × Q) => Sum.inl (q.2.1, f (q.1, q.2.2)))
      (g := fun q : Par × R => Sum.inr q.2)
      (budget_sumInl (budget_prod hq.fst' (budget_comp_linear hf (budget_prod hx hq.snd'))))
      (budget_sumInr (snd encP encR))
    exact budget_comp_linear h (budget_prod (fst encP (encProd p.enc (encSilentOption encB)))
        p.view_space)
  follows x := (p.follows x).mapAsk (f := fun q => f (x, q))
  all x := (p.all x).mapAsk

end Map

/-! ### Loops -/

/-- The script of a loop: the rounds of a list, with an empty request between two of them. -/
@[expose] def loopScript (noop : Q) (p : R → ι → Script Q β R) : R → List ι → Script Q β R
  | r, [] => .ret r
  | r, [i] => p r i
  | r, i :: j :: L => seqScript noop (p r i) fun r' => loopScript noop p r' (j :: L)

section Loop

variable (p : Proc (encRound encP encR encI) encQ encB encR) (noop : Q)
  (next : Par × ι → Option ι)

/-- The answer of a loop, from that of a round. -/
@[expose] def loopAns (p : Proc (encRound encP encR encI) encQ encB encR) (noop : Q)
    (next : Par × ι → Option ι) : (Par × R × ι) × ((p.Z × Q) ⊕ R) →
      (Option ((R × ι) × Option p.Z) × Q) ⊕ R :=
  fun ((x, ri), a) => a.elim (fun (z, q) => .inl (some (ri, some z), q)) fun r =>
    (next (x, ri.2)).elim (.inr r) fun j => .inl (some ((r, j), none), noop)

private theorem loopAns_space
    (hnext : ComputableInSpaceWithOutput next (encProd encP encI) (encSilentOption encI)
      fun x => (encProd encP encI x).length) :
    ComputableInSpaceWithOutput (loopAns p noop next)
      (encProd (encRound encP encR encI) (encSum (encProd p.enc encQ) encR))
      (encSum
        (encProd (encSilentOption (encProd (encProd encR encI) (encSilentOption p.enc))) encQ) encR)
      fun q => (encProd (encRound encP encR encI) (encSum (encProd p.enc encQ) encR)
        q).length := by
  have hc := fst (encRound encP encR encI) (encProd p.enc encQ)
  have hq := snd (encRound encP encR encI) (encProd p.enc encQ)
  have h₁ := budget_sumInl (encC := encR) (budget_prod (budget_optionSome (budget_prod hc.snd'
    (budget_optionSome hq.fst'))) hq.snd')
  have hd := fst (encRound encP encR encI) encR
  have hr := snd (encRound encP encR encI) encR
  have h := optionElimSnd (encP := encR) (encA := encI)
    (encE := encSum
      (encProd (encSilentOption (encProd (encProd encR encI) (encSilentOption p.enc))) encQ) encR)
    (f := fun r => Sum.inr r) (g := fun q : R × ι => Sum.inl (some (q, none), noop))
    (budget_sumInr (budget_id (.refl _)))
    (budget_sumInl (budget_prod (budget_optionSome (budget_prod (budget_id (.refl _))
      (budget_const none))) (budget_const noop)))
  have h₂ := budget_comp_linear h (budget_prod hr
    (budget_comp_linear hnext (budget_prod hd.fst' hd.snd'.snd')))
  exact sumElimSnd h₁ h₂

/-- The answer of a loop. -/
@[expose] def loopView (init : Par → R) :
    Par × (Option ((R × ι) × Option p.Z) × Option β) → (Option ((R × ι) × Option p.Z) × Q) ⊕ R :=
  fun (x, z, o) => z.elim (.inr (init x)) fun (ri, z) =>
    loopAns p noop next ((x, ri), p.raw.again (x, ri) z o)

/-- The frames that a loop saves. -/
@[expose] def LoopSaves (p : Proc (encRound encP encR encI) encQ encB encR) (noop : Q)
    (items : Par → List ι) (Inv : Par → Option ι → R → Prop) (x : Par)
    (z : Option ((R × ι) × Option p.Z)) (q : Q) : Prop :=
  ∃ r i o, z = some ((r, i), o) ∧ i ∈ items x ∧ Inv x (some i) r ∧
    ((o = none ∧ q = noop) ∨ ∃ z', o = some z' ∧ p.Saves (x, r, i) z' q)

private theorem loop_start_space (init : Par → R) (first : Par → Option ι)
    (hinit : ComputableInSpaceWithOutput init encP encR fun x => (encP x).length)
    (hfirst : ComputableInSpaceWithOutput first encP (encSilentOption encI) fun x =>
      (encP x).length) :
    ComputableInSpaceWithOutput (fun x => (first x).map fun i => ((init x, i), (none : Option p.Z)))
      encP (encSilentOption (encProd (encProd encR encI) (encSilentOption p.enc)))
      fun x => (encP x).length := by
  have h := optionElimSnd (encP := encP) (encA := encI)
    (encE := encSilentOption (encProd (encProd encR encI) (encSilentOption p.enc)))
    (f := fun _ => none) (g := fun q : Par × ι => some ((init q.1, q.2), none))
    (budget_const none) (budget_optionSome (budget_prod (budget_prod
      (budget_comp_linear hinit (fst encP encI)) (snd encP encI)) (budget_const none)))
  refine (budget_comp_linear h (budget_prod (budget_id (.refl _)) hfirst)).of_enc_eq fun x => ?_
  dsimp only
  cases first x <;> rfl

private theorem loop_view_space (init : Par → R)
    (hinit : ComputableInSpaceWithOutput init encP encR fun x => (encP x).length)
    (hnext : ComputableInSpaceWithOutput next (encProd encP encI) (encSilentOption encI)
      fun x => (encProd encP encI x).length) :
    ComputableInSpaceWithOutput (loopView p noop next init)
      (encProcViewInput encP
        (encSilentOption (encProd (encProd encR encI) (encSilentOption p.enc))) encB)
      (encProcViewOutput
        (encSilentOption (encProd (encProd encR encI) (encSilentOption p.enc))) encQ encR)
      fun q => (encProcViewInput encP
        (encSilentOption (encProd (encProd encR encI) (encSilentOption p.enc))) encB q).length := by
  have hl := p.loopAns_space noop next hnext
  have hx := fst encP (encSilentOption encB)
  have h₀ := budget_sumInr (encB := encProd (encSilentOption (encProd (encProd encR encI)
    (encSilentOption p.enc))) encQ) (budget_comp_linear hinit hx)
  have hc := fst (encProd encP (encSilentOption encB)) (encProd (encProd encR encI)
    (encSilentOption p.enc))
  have hy := snd (encProd encP (encSilentOption encB)) (encProd (encProd encR encI)
    (encSilentOption p.enc))
  have hxi := budget_prod hc.fst' hy.fst'
  have h₁ := budget_comp_linear hl (budget_prod hxi (budget_comp_linear p.raw.again_space
    (budget_prod (budget_prod hxi hc.snd') hy.snd')))
  have hx' := fst encP (encProd (encSilentOption (encProd (encProd encR encI)
    (encSilentOption p.enc)))
    (encSilentOption encB))
  have hz := snd encP (encProd (encSilentOption (encProd (encProd encR encI)
    (encSilentOption p.enc)))
    (encSilentOption encB))
  have h := budget_comp_linear (optionElimSnd h₀ h₁)
    (budget_prod (budget_prod hx' hz.snd') hz.fst')
  exact h

private theorem loop_follows (init : Par → R) (first : Par → Option ι) (items : Par → List ι)
    (hf : ∀ x, first x = (items x).head?)
    (hn : ∀ x L i L', items x = L ++ i :: L' → next (x, i) = L'.head?)
    (Inv : Par → Option ι → R → Prop) (hI : ∀ x, Inv x (items x).head? (init x))
    (hs : ∀ x L i L' r r', items x = L ++ i :: L' → Inv x (some i) r → p.Res (x, r, i) r' →
      Inv x L'.head? r') (x : Par) :
    Script.Follows (fun c => loopView p noop next init (x, c)) (LoopSaves p noop items Inv x)
      (loopScript noop (fun r i => p.script (x, r, i)) (init x) (items x))
      ((first x).map fun i => ((init x, i), none), none) := by
  have hall (L : List ι) : ∀ L₀, items x = L₀ ++ L → L ≠ [] → ∀ r b, Inv x L.head? r →
      Script.Follows (fun c => loopView p noop next init (x, c)) (LoopSaves p noop items Inv x)
        (loopScript noop (fun r i => p.script (x, r, i)) r L)
        (L.head?.map fun j => ((r, j), none), b) := by
    induction L with
    | nil => exact fun _ _ h => absurd rfl h
    | cons i L ih =>
      intro L₀ hL₀ _ r b hr
      have hi := hn x L₀ i L hL₀
      have hview {c : Option p.Z × Option β} {v} (hv : p.view ((x, r, i), c.1.elim
          (p.start (x, r, i), none) fun z => (z, c.2)) = v) :
          loopView p noop next init (x, some ((r, i), c.1), c.2) =
            loopAns p noop next ((x, r, i), v) := by
        rw [← hv, ← RawProc.again_eq]
        rfl
      have hround {k : R → Script Q β R} (hk : ∀ c v, p.Res (x, r, i) v →
          loopView p noop next init (x, c) = loopAns p noop next ((x, r, i), .inr v) →
          Script.Follows (fun c => loopView p noop next init (x, c))
            (LoopSaves p noop items Inv x) (k v) c) :
          Script.Follows (fun c => loopView p noop next init (x, c))
            (LoopSaves p noop items Inv x) ((p.script (x, r, i)).bind k)
            (some ((r, i), none), b) := by
        refine Script.Follows.bind (fun c c' => ∃ o b, c' = (some ((r, i), o), b) ∧
          c = o.elim (p.start (x, r, i), none) fun z => (z, b)) ?_ ?_ (p.all (x, r, i))
          ⟨none, b, rfl, rfl⟩ (p.follows (x, r, i))
        · rintro _ _ z q ⟨o, b, rfl, rfl⟩ hz hS
          exact ⟨some ((r, i), some z), hview (c := (o, b)) hz,
            ⟨r, i, _, rfl, by simp [hL₀], hr, .inr ⟨z, rfl, hS⟩⟩,
            fun b => ⟨some z, some b, rfl, rfl⟩⟩
        · rintro _ _ v ⟨o, b, rfl, rfl⟩ hv hv'
          exact hk _ v hv (hview (c := (o, b)) hv')
      rcases L with _ | ⟨j, L⟩
      · have h := hround (k := Script.ret) fun c v _ hv =>
          (show loopView p noop next init (x, c) = .inr v from hv.trans (by simp [loopAns, hi]))
        rw [show (p.script (x, r, i)).bind Script.ret = p.script (x, r, i) from
          PFunctor.FreeM.bind_pure _] at h
        exact h
      · refine hround fun c v hv hv' => ⟨some ((v, j), none), hv'.trans (by simp [loopAns, hi]),
          ⟨v, j, _, rfl, by simp [hL₀], hs x L₀ i _ r v hL₀ hr hv, .inl ⟨rfl, rfl⟩⟩, fun b => ?_⟩
        exact ih (L₀ ++ [i]) (by simp [hL₀]) (by simp) v (some b) (hs x L₀ i _ r v hL₀ hr hv)
  rw [hf]
  rcases hL : items x with _ | ⟨i, L⟩
  · rfl
  · exact hall (i :: L) [] hL (by simp) (init x) none (hL ▸ hI x)

private theorem loop_all (init : Par → R) (items : Par → List ι)
    (Inv : Par → Option ι → R → Prop) (hI : ∀ x, Inv x (items x).head? (init x))
    (hs : ∀ x L i L' r r', items x = L ++ i :: L' → Inv x (some i) r → p.Res (x, r, i) r' →
      Inv x L'.head? r') (x : Par) :
    (loopScript noop (fun r i => p.script (x, r, i)) (init x) (items x)).All (Inv x none) := by
  have hall (L : List ι) : ∀ L₀, items x = L₀ ++ L → ∀ r, Inv x L.head? r →
      (loopScript noop (fun r i => p.script (x, r, i)) r L).All (Inv x none) := by
    induction L with
    | nil => exact fun _ _ r hr => hr
    | cons i L ih =>
      intro L₀ hL₀ r hr
      have hp := (p.all (x, r, i)).mono fun r' => hs x L₀ i L r r' hL₀ hr
      rcases L with _ | ⟨j, L⟩
      · exact hp
      · exact hp.bind fun r' hr' _ => ih (L₀ ++ [i]) (by simp [hL₀]) r' hr'
  exact hall _ [] rfl _ (hI x)

/-- **A loop.** The rounds are those of the list `items x`, which `first` and `next` enumerate. -/
@[expose] def loop (init : Par → R) (first : Par → Option ι) (items : Par → List ι)
    (hinit : ComputableInSpaceWithOutput init encP encR fun x => (encP x).length)
    (hfirst : ComputableInSpaceWithOutput first encP (encSilentOption encI) fun x =>
      (encP x).length)
    (hnext : ComputableInSpaceWithOutput next (encProd encP encI) (encSilentOption encI)
      fun x => (encProd encP encI x).length)
    (hf : ∀ x, first x = (items x).head?)
    (hn : ∀ x L i L', items x = L ++ i :: L' → next (x, i) = L'.head?) (Inv : Par → Option ι → R →
      Prop)
    (hI : ∀ x, Inv x (items x).head? (init x))
    (hs : ∀ x L i L' r r', items x = L ++ i :: L' → Inv x (some i) r → p.Res (x, r, i) r' →
      Inv x L'.head? r') :
    Proc encP encQ encB encR where
  Z := Option ((R × ι) × Option p.Z)
  enc := encSilentOption (encProd (encProd encR encI) (encSilentOption p.enc))
  start x := (first x).map fun i => ((init x, i), none)
  view := loopView p noop next init
  script x := loopScript noop (fun r i => p.script (x, r, i)) (init x) (items x)
  Res x r := Inv x none r
  Saves := LoopSaves p noop items Inv
  start_space := by exact loop_start_space p init first hinit hfirst
  view_space := by exact loop_view_space p noop next init hinit hnext
  follows := by exact loop_follows p noop next init first items hf hn Inv hI hs
  all := by exact loop_all p noop init items Inv hI hs

private theorem of_range'_eq {a n : ℕ} {L : List ℕ} {i : ℕ} {L' : List ℕ}
    (h : List.range' a n = L ++ i :: L') :
    ∃ m, L' = List.range' (i + 1) m ∧ i + m + 1 = a + n ∧ a ≤ i := by
  obtain ⟨k, hk, -, hi⟩ := List.range'_eq_append_iff.1 h
  obtain ⟨rfl, hn, rfl⟩ := List.range'_eq_cons_iff.1 hi.symm
  exact ⟨_, rfl, by omega, by omega⟩

/-- **A loop over a range** of numbers. -/
@[expose] def forRange (p : Proc (encRound encP encR encNat) encQ encB encR) (noop : Q)
    (init : Par → R) (lo hi : Par → ℕ)
    (hinit : ComputableInSpaceWithOutput init encP encR fun x => (encP x).length)
    (hlo : ComputableInSpaceWithOutput lo encP encNat fun x => (encP x).length)
    (hhi : ComputableInSpaceWithOutput hi encP encNat fun x => (encP x).length)
      (Inv : Par → ℕ → R → Prop)
    (hI : ∀ x, Inv x (lo x) (init x))
    (hs : ∀ x r i r', lo x ≤ i → i < hi x → Inv x i r → p.Res (x, r, i) r' → Inv x (i + 1) r') :
    Proc encP encQ encB encR :=
  p.loop noop (fun q => if q.2 + 1 < hi q.1 then some (q.2 + 1) else none) init
    (fun x => if lo x < hi x then some (lo x) else none) (fun x => List.range' (lo x) (hi x - lo x))
    hinit
    ((budget_ite (budget_natLt hlo hhi) (budget_optionSome hlo) (budget_const none)).of_enc_eq
      fun x => by simp)
    (by
      have hi' := snd encP encNat
      have hh := budget_comp_linear hhi (fst encP encNat)
      exact (budget_ite (budget_natLt (budget_natSucc hi') hh)
        (budget_optionSome (budget_natSucc hi')) (budget_const none)).of_enc_eq fun x => by simp)
    (fun x => by
      rcases h : hi x - lo x with _ | n
      · rw [ite_eq_right (by omega)]; rfl
      · rw [ite_eq_left (by omega)]; rfl)
    (fun x L i L' h => by
      obtain ⟨m, rfl, hm, hlo⟩ := of_range'_eq h
      rcases m with _ | m
      · rw [ite_eq_right (by dsimp only; omega)]; rfl
      · rw [ite_eq_left (by dsimp only; omega)]; rfl)
    (fun x o => Inv x (o.getD (max (lo x) (hi x))))
    (fun x => by
      rcases h : hi x - lo x with _ | n
      · have : max (lo x) (hi x) = lo x := by omega
        simpa [this] using hI x
      · simpa [List.range'_succ] using hI x)
    (fun x L i L' r r' h hr hr' => by
      obtain ⟨m, rfl, hm, hlo⟩ := of_range'_eq h
      have hnext : (List.range' (i + 1) m).head?.getD (max (lo x) (hi x)) = i + 1 := by
        rcases m with _ | m
        · simp only [List.range'_zero, List.head?_nil, Option.getD_none]; omega
        · rfl
      rw [hnext]
      exact hs x r i r' hlo (by omega) hr hr')

private theorem of_reverse_range_eq {n : ℕ} {L : List ℕ} {i : ℕ} {L' : List ℕ}
    (h : (List.range n).reverse = L ++ i :: L') : L' = (List.range i).reverse ∧ i < n := by
  have h' : List.range' 0 n = L'.reverse ++ i :: L.reverse := by
    rw [← List.range_eq_range', ← List.reverse_reverse (List.range n), h]
    simp
  obtain ⟨m, -, hm, -⟩ := of_range'_eq h'
  obtain ⟨k, hk, hL, hi⟩ := List.range'_eq_append_iff.1 h'
  obtain ⟨rfl, -, -⟩ := List.range'_eq_cons_iff.1 hi.symm
  refine ⟨?_, by omega⟩
  rw [← List.reverse_reverse L', hL, List.range_eq_range', Nat.zero_add, Nat.mul_one]

/-- **A loop over the numbers below a bound**, the largest first. -/
@[expose] def forDown (p : Proc (encRound encP encR encNat) encQ encB encR) (noop : Q)
    (init : Par → R) (hi : Par → ℕ)
    (hinit : ComputableInSpaceWithOutput init encP encR fun x => (encP x).length)
    (hhi : ComputableInSpaceWithOutput hi encP encNat fun x => (encP x).length)
      (Inv : Par → ℕ → R → Prop)
    (hI : ∀ x, Inv x (hi x) (init x))
    (hs : ∀ x r i r', i < hi x → Inv x (i + 1) r → p.Res (x, r, i) r' → Inv x i r') :
    Proc encP encQ encB encR :=
  p.loop noop (fun q => if q.2 = 0 then none else some (q.2 - 1)) init
    (fun x => if hi x = 0 then none else some (hi x - 1)) (fun x => (List.range (hi x)).reverse)
    hinit
    ((budget_ite (budget_natIsZero hhi) (budget_const none)
      (budget_optionSome (budget_natPred hhi))).of_enc_eq fun x => by simp)
    ((budget_ite (budget_natIsZero (snd encP encNat)) (budget_const none)
      (budget_optionSome (budget_natPred (snd encP encNat)))).of_enc_eq fun x => by simp)
    (fun x => by
      rcases hi x with _ | n
      · rfl
      · simp [List.range_succ])
    (fun x L i L' h => by
      obtain ⟨rfl, -⟩ := of_reverse_range_eq h
      rcases i with _ | i
      · rfl
      · simp [List.range_succ])
    (fun x o => Inv x (o.elim 0 (· + 1)))
    (fun x => by
      have h := hI x
      revert h
      rcases hi x with _ | n
      · exact fun h => h
      · intro h
        simpa [List.range_succ] using h)
    (fun x L i L' r r' h hr hr' => by
      obtain ⟨rfl, hlt⟩ := of_reverse_range_eq h
      have hnext : (List.range i).reverse.head?.elim 0 (· + 1) = i := by
        rcases i with _ | i
        · rfl
        · simp [List.range_succ]
      rw [hnext]
      exact hs x r i r' hlt hr hr')

end Loop

/-! ### The saved frames of loops -/

section Saves

variable {p : Proc (encRound encP encR encNat) encQ encB encR} {noop q : Q}
  {init : Par → R} {lo hi : Par → ℕ}
  {hinit : ComputableInSpaceWithOutput init encP encR fun x => (encP x).length}
  {hlo : ComputableInSpaceWithOutput lo encP encNat fun x => (encP x).length}
  {hhi : ComputableInSpaceWithOutput hi encP encNat fun x => (encP x).length}
    {Inv : Par → ℕ → R → Prop}

/-- A frame that a loop saves: between two rounds, or at a request of a round. -/
theorem saves_loop {p : Proc (encRound encP encR encI) encQ encB encR} {noop q : Q}
    {items : Par → List ι} {Inv : Par → Option ι → R → Prop} {x : Par}
    {z : Option ((R × ι) × Option p.Z)} (h : LoopSaves p noop items Inv x z q) :
    ∃ r i, i ∈ items x ∧ Inv x (some i) r ∧
      ((q = noop ∧
        (encSilentOption (encProd (encProd encR encI) (encSilentOption p.enc)) z).length =
          4 * (encR r).length + 2 * (encI i).length + 4) ∨
      ∃ z', p.Saves (x, r, i) z' q ∧
        (encSilentOption (encProd (encProd encR encI) (encSilentOption p.enc)) z).length =
          4 * (encR r).length + 2 * (encI i).length + (p.enc z').length + 5) := by
  obtain ⟨r, i, o, rfl, hy, hr, h⟩ := h
  have hlen : (encSilentOption (encProd (encProd encR encI) (encSilentOption p.enc))
      (some ((r, i), o))).length = 4 * (encR r).length + 2 * (encI i).length +
        (encSilentOption p.enc o).length + 4 := by
    enc_len
  refine ⟨r, i, hy, hr, ?_⟩
  rcases h with ⟨rfl, rfl⟩ | ⟨z', rfl, h⟩
  · exact .inl ⟨rfl, hlen⟩
  · exact .inr ⟨z', h, hlen.trans (by enc_len)⟩

/-- A frame that a loop over a range saves: between two rounds, or at a request of a round. -/
theorem saves_forRange_cases {hI : ∀ x, Inv x (lo x) (init x)}
    {hs : ∀ x r i r', lo x ≤ i → i < hi x → Inv x i r → p.Res (x, r, i) r' → Inv x (i + 1) r'}
    {x : Par} {z : (p.forRange noop init lo hi hinit hlo hhi Inv hI hs).Z}
    (h : (p.forRange noop init lo hi hinit hlo hhi Inv hI hs).Saves x z q) :
    ∃ r i, lo x ≤ i ∧ i < hi x ∧ Inv x i r ∧
      ((q = noop ∧ ((p.forRange noop init lo hi hinit hlo hhi Inv hI hs).enc z).length =
        4 * (encR r).length + 2 * (encNat i).length + 4) ∨
      ∃ z', p.Saves (x, r, i) z' q ∧
        ((p.forRange noop init lo hi hinit hlo hhi Inv hI hs).enc z).length =
          4 * (encR r).length + 2 * (encNat i).length + (p.enc z').length + 5) := by
  obtain ⟨r, i, hy, hr, h⟩ := saves_loop (p := p) (noop := noop) (z := z)
    (items := fun x => List.range' (lo x) (hi x - lo x))
    (Inv := fun x o => Inv x (o.getD (max (lo x) (hi x)))) h
  have hmem : lo x ≤ i ∧ i < lo x + (hi x - lo x) := List.mem_range'_1.1 hy
  exact ⟨r, i, hmem.1, by omega, hr, h⟩

/-- A frame that a loop over a range saves at a request of a round. -/
theorem saves_forRange {hI : ∀ x, Inv x (lo x) (init x)}
    {hs : ∀ x r i r', lo x ≤ i → i < hi x → Inv x i r → p.Res (x, r, i) r' → Inv x (i + 1) r'}
    {x : Par} {z : (p.forRange noop init lo hi hinit hlo hhi Inv hI hs).Z}
    (h : (p.forRange noop init lo hi hinit hlo hhi Inv hI hs).Saves x z q) (hq : q ≠ noop) :
    ∃ r i z', lo x ≤ i ∧ i < hi x ∧ Inv x i r ∧ p.Saves (x, r, i) z' q ∧
      ((p.forRange noop init lo hi hinit hlo hhi Inv hI hs).enc z).length =
        4 * (encR r).length + 2 * (encNat i).length + (p.enc z').length + 5 := by
  obtain ⟨r, i, h₁, h₂, h₃, ⟨h, -⟩ | ⟨z', h, hz⟩⟩ := saves_forRange_cases h
  · exact absurd h hq
  · exact ⟨r, i, z', h₁, h₂, h₃, h, hz⟩

/-- A frame that a descending loop saves: between two rounds, or at a request of a round. -/
theorem saves_forDown_cases {hI : ∀ x, Inv x (hi x) (init x)}
    {hs : ∀ x r i r', i < hi x → Inv x (i + 1) r → p.Res (x, r, i) r' → Inv x i r'}
    {x : Par} {z : (p.forDown noop init hi hinit hhi Inv hI hs).Z}
    (h : (p.forDown noop init hi hinit hhi Inv hI hs).Saves x z q) :
    ∃ r i, i < hi x ∧ Inv x (i + 1) r ∧
      ((q = noop ∧ ((p.forDown noop init hi hinit hhi Inv hI hs).enc z).length =
        4 * (encR r).length + 2 * (encNat i).length + 4) ∨
      ∃ z', p.Saves (x, r, i) z' q ∧
        ((p.forDown noop init hi hinit hhi Inv hI hs).enc z).length =
          4 * (encR r).length + 2 * (encNat i).length + (p.enc z').length + 5) := by
  obtain ⟨r, i, hi, hr, h⟩ := saves_loop (p := p) (noop := noop) (z := z)
    (items := fun x => (List.range (hi x)).reverse) (Inv := fun x o => Inv x (o.elim 0 (· + 1))) h
  exact ⟨r, i, by simpa using hi, hr, h⟩

/-- A frame that a descending loop saves at a request of a round. -/
theorem saves_forDown {hI : ∀ x, Inv x (hi x) (init x)}
    {hs : ∀ x r i r', i < hi x → Inv x (i + 1) r → p.Res (x, r, i) r' → Inv x i r'}
    {x : Par} {z : (p.forDown noop init hi hinit hhi Inv hI hs).Z}
    (h : (p.forDown noop init hi hinit hhi Inv hI hs).Saves x z q) (hq : q ≠ noop) :
    ∃ r i z', i < hi x ∧ Inv x (i + 1) r ∧ p.Saves (x, r, i) z' q ∧
      ((p.forDown noop init hi hinit hhi Inv hI hs).enc z).length =
        4 * (encR r).length + 2 * (encNat i).length + (p.enc z').length + 5 := by
  obtain ⟨r, i, h₁, h₂, ⟨h, -⟩ | ⟨z', h, hz⟩⟩ := saves_forDown_cases h
  · exact absurd h hq
  · exact ⟨r, i, z', h₁, h₂, h, hz⟩

/-- A frame that a sequence saves: one of the first part, or at the boundary, or one of the second
part with the result of the first. -/
theorem saves_seq {p : Proc encP encQ encB encR} {k : Proc (encProd encP encR) encQ encB encR'}
    {noop q : Q} {x : Par} {z : (p.seq k noop).Z} (h : (p.seq k noop).Saves x z q) :
    (∃ z', p.Saves x z' q ∧ ((p.seq k noop).enc z).length = (p.enc z').length + 1) ∨
    ∃ r, p.Res x r ∧
      ((q = noop ∧ ((p.seq k noop).enc z).length = 2 * (encR r).length + 2) ∨
      ∃ z', k.Saves (x, r) z' q ∧
        ((p.seq k noop).enc z).length = 2 * (encR r).length + (k.enc z').length + 3) := by
  rcases z with z | ⟨r, o⟩
  · exact .inl ⟨z, h, by
      change (encSum p.enc (encProd encR (encSilentOption k.enc)) (.inl z)).length = _
      rw [encSum_inl, List.length_cons]⟩
  · obtain ⟨hr, h⟩ := h
    have hlen : (encSum p.enc (encProd encR (encSilentOption k.enc)) (.inr (r, o))).length =
        2 * (encR r).length + (encSilentOption k.enc o).length + 2 := by
      enc_len
    refine .inr ⟨r, hr, ?_⟩
    rcases h with ⟨h₁, rfl⟩ | ⟨z', h₁, h⟩
    · obtain rfl : o = none := h₁
      exact .inl ⟨rfl, hlen⟩
    · obtain rfl : o = some z' := h₁
      exact .inr ⟨z', h, hlen.trans (by enc_len)⟩

end Saves

/-! ### The scripts of composed procedures -/

theorem script_map (p : Proc encP encQ encB encR) (f : Par × R → R')
    (hf : ComputableInSpaceWithOutput f (encProd encP encR) encR' fun q =>
      (encProd encP encR q).length)
    (x : Par) : (p.map f hf).script x = (p.script x).bind fun r => Script.ret (f (x, r)) := rfl

theorem script_seq (p : Proc encP encQ encB encR) (k : Proc (encProd encP encR) encQ encB encR')
    (noop : Q) (x : Par) :
    (p.seq k noop).script x = seqScript noop (p.script x) fun r => k.script (x, r) := rfl

theorem script_comap {Par' : Type} {encP' : Par' ↪ List Bool} (p : Proc encP encQ encB encR)
    (f : Par' → Par) (hf : ComputableInSpaceWithOutput f encP' encP fun x => (encP' x).length)
      (x : Par') :
    (p.comap f hf).script x = p.script (f x) := rfl

/-! ### The runs of composed scripts -/

section Run

variable {σ : Type} {oracle : Q → σ → β × σ} {noop : Q}

theorem run_ask (q : Par → Q) (f : Par × β → R)
    (hq : ComputableInSpaceWithOutput q encP encQ fun p => (encP p).length)
    (hf : ComputableInSpaceWithOutput f (encProd encP encB) encR fun p =>
      (encProd encP encB p).length)
    (x : Par) (s : σ) : ((ask q f hq hf).script x).run oracle s =
      (f (x, (oracle (q x) s).1), (oracle (q x) s).2) := rfl

theorem run_seqScript (p : Script Q β R) (k : R → Script Q β R') {s s' : σ} {r : R}
    (hp : p.run oracle s = (r, s')) (hn : (oracle noop s').2 = s') :
    (seqScript noop p k).run oracle s = (k r).run oracle s' := by
  rw [seqScript, Script.run_bind, hp]
  rw [Script.run_ask, hn]

theorem run_mapAsk {Q' : Type} (f : Q → Q') {oracle' : Q' → σ → β × σ} (p : Script Q β R)
    (h : ∀ q s, oracle' (f q) s = oracle q s) (s : σ) :
    (p.mapAsk f).run oracle' s = p.run oracle s := by
  obtain rfl : oracle = fun q => oracle' (f q) := funext fun q => funext fun s => (h q s).symm
  exact congrFun (PFunctor.FreeM.liftM_comp (m := StateM σ) p _ _) s

/-- The run of a loop whose rounds restore the state. -/
theorem run_loopScript {p : R → ι → Script Q β R} {g : R → ι → R} {s : σ}
    (hn : (oracle noop s).2 = s) (L : List ι)
    (hp : ∀ r, ∀ i ∈ L, (p r i).run oracle s = (g r i, s)) (r : R) :
    (loopScript noop p r L).run oracle s = (L.foldl g r, s) := by
  induction L generalizing r with
  | nil => rfl
  | cons i L ih =>
    have hi := hp r i List.mem_cons_self
    rcases L with _ | ⟨j, L⟩
    · exact hi
    · rw [loopScript, run_seqScript _ _ hi hn, ih fun r i hi => hp r i (List.mem_cons_of_mem _ hi)]
      rfl

/-- The run of a loop over a range whose rounds restore the state. -/
theorem run_forRange {p : Proc (encRound encP encR encNat) encQ encB encR}
    {init : Par → R} {lo hi : Par → ℕ}
    {hinit : ComputableInSpaceWithOutput init encP encR fun x => (encP x).length}
    {hlo : ComputableInSpaceWithOutput lo encP encNat fun x => (encP x).length}
    {hhi : ComputableInSpaceWithOutput hi encP encNat fun x => (encP x).length}
      {Inv : Par → ℕ → R → Prop}
    {hI : ∀ x, Inv x (lo x) (init x)}
    {hs : ∀ x r i r', lo x ≤ i → i < hi x → Inv x i r → p.Res (x, r, i) r' → Inv x (i + 1) r'}
    {g : R → ℕ → R} {s : σ} (hn : (oracle noop s).2 = s) (x : Par)
    (hp : ∀ r i, lo x ≤ i → i < hi x → (p.script (x, r, i)).run oracle s = (g r i, s)) :
    ((p.forRange noop init lo hi hinit hlo hhi Inv hI hs).script x).run oracle s =
      ((List.range' (lo x) (hi x - lo x)).foldl g (init x), s) :=
  run_loopScript hn _ (fun r i hi => by
    have hi' := List.mem_range'_1.1 hi
    exact hp r i hi'.1 (by omega)) _

/-- The run of a descending loop whose rounds restore the state. -/
theorem run_forDown {p : Proc (encRound encP encR encNat) encQ encB encR}
    {init : Par → R} {hi : Par → ℕ}
    {hinit : ComputableInSpaceWithOutput init encP encR fun x => (encP x).length}
    {hhi : ComputableInSpaceWithOutput hi encP encNat fun x => (encP x).length}
      {Inv : Par → ℕ → R → Prop}
    {hI : ∀ x, Inv x (hi x) (init x)}
    {hs : ∀ x r i r', i < hi x → Inv x (i + 1) r → p.Res (x, r, i) r' → Inv x i r'}
    {g : R → ℕ → R} {s : σ} (hn : (oracle noop s).2 = s) (x : Par)
    (hp : ∀ r i, i < hi x → (p.script (x, r, i)).run oracle s = (g r i, s)) :
    ((p.forDown noop init hi hinit hhi Inv hI hs).script x).run oracle s =
      ((List.range (hi x)).reverse.foldl g (init x), s) :=
  run_loopScript hn _ (fun r i hi => hp r i (by simpa using hi)) _

end Run

end Proc

end Turing.MultiTapeTM
