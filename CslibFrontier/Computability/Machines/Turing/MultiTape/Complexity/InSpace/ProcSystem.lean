/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FiniteSigma
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Proc
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Cases
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Context
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunProp
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Tactic.EncLen

/-!
# Systems of procedures

Finitely many procedures that call each other, as one recursion. A frame holds the request that it
answers and the frame of the procedure of this request. The parameters of a procedure are not
stored: they are computed from the request, the waiting frames and the input. A leaf reads the
state as well and may change it. So only what the procedures save at their requests is charged along
a chain of calls.

To evaluate a system, one gives an answer for every request and shows that its procedure runs
with these answers (`ProcSystem.calls_raw`). A procedure with a script can use the script itself
as the run witness (`ProcSystem.calls_proc`).

## Main definitions

* `Turing.MultiTapeTM.ProcSystem`: systems of procedures.
* `Turing.MultiTapeTM.ProcSystem.body`: the body of the recursion.

## Main results

* `Turing.MultiTapeTM.ProcSystem.calls_leaf`, `Turing.MultiTapeTM.ProcSystem.calls_raw`, and
  `Turing.MultiTapeTM.ProcSystem.calls_proc`: the runs of a request.
* `Turing.MultiTapeTM.ProcSystem.computableInSpace_with_answers`: the value of a system in
  small space, with an input-dependent bound on its answers.
* `Turing.MultiTapeTM.ProcSystem.computableInSpace`: the same with a fixed answer-size bound.
-/

public section

namespace Turing.MultiTapeTM

open ComputableInSpaceWithOutput Cslib.Encoding

/-- A system of procedures. The kind of a request is a procedure, or a *leaf*, which answers at once
and may change the state. The parameters of a request are computed from the waiting frames and the
input; a leaf also reads the state. -/
structure ProcSystem {α Par Req β σ : Type} (encA : α ↪ List Bool) (encPar : Par ↪ List Bool)
    (encReq : Req ↪ List Bool) (encB : β ↪ List Bool) (encS : σ ↪ List Bool) where
  /-- The kinds of procedures. -/
  κ : Type
  finite : Finite κ
  /-- The kind of a request; a request without a kind is a leaf. -/
  kind : Req → Option κ
  /-- The procedures. -/
  proc : κ → RawProc encPar encReq encB encB
  /-- The answers of the leaves. -/
  leaf : (((Req × List (Req × Option (Σ k, (proc k).Z))) × σ) × α) → β × σ
  /-- The parameters of a request above waiting frames. -/
  par : (Req × List (Req × Option (Σ k, (proc k).Z))) × α → Par
  kind_space : ComputableInSpaceWithOutput kind encReq (encSilentOption (encFinite _)) fun q =>
    (encReq q).length
  leaf_space : ComputableInSpaceWithOutput leaf
    (encProd (encProd (encProd encReq (encList (encProd encReq (encSilentOption
      (encSigma (encFinite _) fun k => (proc k).enc))))) encS) encA) (encProd encB encS) fun x =>
        (encProd (encProd encReq (encList (encProd encReq (encSilentOption
          (encSigma (encFinite _) fun k => (proc k).enc))))) encS x.1).length +
            Nat.log2 (encA x.2).length
  par_space : ComputableInSpaceWithOutput par
    (encProd (encProd encReq (encList (encProd encReq (encSilentOption
      (encSigma (encFinite _) fun k => (proc k).enc))))) encA) encPar fun x =>
        (encProd encReq (encList (encProd encReq (encSilentOption
          (encSigma (encFinite _) fun k => (proc k).enc)))) x.1).length + Nat.log2 (encA x.2).length

namespace ProcSystem

variable {α Par Req β σ : Type} {encA : α ↪ List Bool} {encPar : Par ↪ List Bool}
  {encReq : Req ↪ List Bool} {encB : β ↪ List Bool} {encS : σ ↪ List Bool}
  (P : ProcSystem encA encPar encReq encB encS)

/-- The frames: a request, and the frame of its procedure unless it has not started. -/
abbrev Frame : Type := Req × Option (Σ k, (P.proc k).Z)

/-- The encoding of the frames of the procedures. -/
noncomputable abbrev encZ : (Σ k, (P.proc k).Z) ↪ List Bool :=
  let _ := P.finite
  encSigma (encFinite _) fun k => (P.proc k).enc

/-- The encoding of the frames. -/
noncomputable abbrev encFrame : P.Frame ↪ List Bool :=
  let _ := P.finite
  encProd encReq (encSilentOption P.encZ)

/-- The answer of a procedure, as that of the system. -/
private def wrap (q : Req) (k : P.κ) :
    (((P.proc k).Z × Req) ⊕ β) → (P.Frame × P.Frame) ⊕ β :=
  Sum.map (fun x => ((q, some ⟨k, x.1⟩), (x.2, none))) id

/-- What a procedure computes from: the parameters and the request, its saved frame and returned
value, and the state. -/
private structure Data (P : ProcSystem encA encPar encReq encB encS) where
  /-- Procedure parameters computed from the request, waiting frames, and input. -/
  par : Par
  /-- Request currently in control. -/
  req : Req
  /-- Saved procedure frame, if the procedure has already started. -/
  saved : Option (Σ k, (P.proc k).Z)
  /-- Returned value from a completed child request, if any. -/
  ret : Option β
  /-- Current shared mutable state. -/
  state : σ

/-- The answer of a procedure from the data. -/
private noncomputable def ansProc (k : P.κ) (d : Data P) : ((P.Frame × P.Frame) ⊕ β) × σ :=
  (P.wrap d.req k ((P.proc k).again d.par (d.saved.bind (untag k)) d.ret), d.state)

/-- The answer of a frame in control, for a kind of its request. -/
private noncomputable def ans (t : Option P.κ) :
    (((P.Frame × Option β) × List P.Frame) × σ) × α → ((P.Frame × P.Frame) ⊕ β) × σ :=
  fun ((((qz, o), l), s), a) => t.elim
    (let (v, s') := P.leaf (((qz.1, l), s), a); (.inr v, s'))
    fun k => P.ansProc k ⟨P.par ((qz.1, l), a), qz.1, qz.2, o, s⟩

/-- The body of the recursion. -/
noncomputable def body (x : (((P.Frame × Option β) × List P.Frame) × σ) × α) :
    ((P.Frame × P.Frame) ⊕ β) × σ :=
  let ((((qz, _), _), _), _) := x
  P.ans (P.kind qz.1) x

variable {P} {W n : ℕ} {a : α} {l : List P.Frame}

/-- **A leaf** answers at once. -/
theorem calls_leaf {q : Req} (hq : P.kind q = none) {s : σ}
    (hf : (P.encFrame (q, none)).length ≤ W) (hs : (encS s).length ≤ W)
    (AnswerOk : β → Prop := fun _ => True) (hanswer : AnswerOk (P.leaf (((q, l), s), a)).1 :=
      by trivial) :
    Calls P.body P.encFrame encS a W l (((q, none), none), s) n
      (P.leaf (((q, l), s), a)) AnswerOk := by
  refine .ret ?_ hf hs hanswer
  simp only [body, ans, hq, Option.elim_none]

/-- **A request is answered by the run of its procedure**, if its requests are answered by `oracle`.
Only the frames that the procedure saves have to be short. The answer of a request may depend on
the request and the state, and not on the frame that waits. -/
theorem calls_raw {q : Req} {k : P.κ} (hq : P.kind q = some k) {p : Par} {Inv : σ → Prop}
    {AnswerOk : β → Prop}
    {oracle : Req → σ → β × σ} (hp : P.par ((q, l), a) = p) {s : σ} {t : β × σ}
    (hrun : (P.proc k).RunsTo p oracle ((P.proc k).start p, none) s t)
    (hlen₀ : (P.encFrame (q, none)).length ≤ W)
    (hlen : ∀ z q', (P.proc k).Saves p z q' → (P.encFrame (q, some ⟨k, z⟩)).length ≤ W)
    (hS : ∀ s, Inv s → (encS s).length ≤ W)
    (hchild : ∀ z q' s, (P.proc k).Saves p z q' → Inv s → Inv (oracle q' s).2 ∧
      ∃ n₁, (P.encFrame (q, some ⟨k, z⟩)).length + 1 + n₁ ≤ n ∧
        Calls P.body P.encFrame encS a W ((q, some ⟨k, z⟩) :: l) (((q', none), none), s) n₁
          (oracle q' s) AnswerOk)
    (hs : Inv s) (hanswer : AnswerOk t.1) :
    Calls P.body P.encFrame encS a W l (((q, none), none), s) n t AnswerOk := by
  have hbody (z : Option (Σ k, (P.proc k).Z)) (o : Option β) (c : (P.proc k).Z × Option β)
      (hz : z.bind (untag k) = some c.1 ∧ o = c.2 ∨ z = none ∧ c = ((P.proc k).start p, none))
      (s : σ) (hs : Inv s) : P.body ((((((q, z) : P.Frame), o), l), s), a) =
        (((P.proc k).view (p, c)).map (fun q' => (((q, some ⟨k, q'.1⟩) : P.Frame),
          ((q'.2, none) : P.Frame))) id, s) := by
    rcases hz with ⟨hz, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [body, ans, ansProc, hq, Option.elim_some, hp, RawProc.again_eq, hz, wrap]
    · simp only [body, ans, ansProc, hq, Option.elim_some, hp, RawProc.again_eq,
        Option.bind_none, Option.elim_none, wrap]
  exact hrun.calls (body := P.body) (encF := P.encFrame) (encS := encS)
    (frame := fun z => (q, some ⟨k, z⟩)) (child := fun q' => (q', none)) (c₀ := ((q, none), none))
    (hbody _ _ _ (.inr ⟨rfl, rfl⟩))
    (fun c => hbody _ _ c (.inl ⟨by rw [Option.bind_some, untag_mk], rfl⟩))
    hlen₀ hlen hS AnswerOk hchild hs hanswer

/-- **A request is answered by the run of the script of its procedure**, if this is the procedure
`p₀`. -/
theorem calls_proc {q : Req} {k : P.κ} (hq : P.kind q = some k) {p : Par} {Inv : σ → Prop}
    {oracle : Req → σ → β × σ} (hp : P.par ((q, l), a) = p)
    {p₀ : Proc encPar encReq encB encB} (hk : P.proc k = p₀.raw)
    (hlen₀ : (P.encFrame (q, none)).length ≤ W)
    (hlen : ∀ z q', (P.proc k).Saves p z q' → (P.encFrame (q, some ⟨k, z⟩)).length ≤ W)
    (hS : ∀ s, Inv s → (encS s).length ≤ W)
    (hchild : ∀ z q' s, (P.proc k).Saves p z q' → Inv s → Inv (oracle q' s).2 ∧
      ∃ n₁, (P.encFrame (q, some ⟨k, z⟩)).length + 1 + n₁ ≤ n ∧
        Calls P.body P.encFrame encS a W ((q, some ⟨k, z⟩) :: l) (((q', none), none), s) n₁
          (oracle q' s))
    {s : σ} (hs : Inv s) :
    Calls P.body P.encFrame encS a W l (((q, none), none), s) n ((p₀.script p).run oracle s) :=
  calls_raw hq hp (hk ▸ p₀.runsTo_raw p oracle s) hlen₀ hlen hS hchild hs trivial

/-! ### The space of the body -/

noncomputable section Space

/-- Purely private right-nested `encProd` layout of `Data P`:
`(par, (req, (saved, (ret, state))))` encoded with `encPar`, `encReq`, `encSilentOption P.encZ`,
`encSilentOption encB`, and `encS`. -/
private enc_structure encData (P : ProcSystem encA encPar encReq encB encS) : Data P where
  par : encPar, req : encReq, saved : (encSilentOption P.encZ),
  ret : (encSilentOption encB), state : encS

variable (P)

/-- The encoding of the answers. -/
private abbrev encAns : ((P.Frame × P.Frame) ⊕ β) × σ ↪ List Bool :=
  encProd (encSum (encProd P.encFrame P.encFrame) encB) encS

private theorem ansProc_space (k : P.κ) :
    ComputableInSpaceWithOutput (P.ansProc k) P.encData P.encAns
    fun x => (P.encData x).length := by
  let _ := P.finite
  have hid := budget_id (enc := P.encData) (.refl _)
  have hu : ComputableInSpaceWithOutput (fun z : Option (Σ k, (P.proc k).Z) => z.bind (untag k))
      (encSilentOption P.encZ) (encSilentOption (P.proc k).enc)
      fun z => (encSilentOption P.encZ z).length := by
    have h := optionElim (encA := P.encZ) (encE := encSilentOption (P.proc
      k).enc)
      none (budget_untag (fun k => (P.proc k).enc) k (budget_id (.refl _)))
    exact h.of_enc_eq fun z => by cases z <;> rfl
  have hag := budget_comp_linear (P.proc k).again_space
    (budget_prod (budget_prod (P.encData_par_budget hid) (P.encData_ret_budget hid))
      (budget_comp_linear hu (P.encData_saved_budget hid)))
  have hwrap :
    ComputableInSpaceWithOutput (fun y : Req × (((P.proc k).Z × Req) ⊕ β) => P.wrap y.1 k y.2)
      (encProd encReq (encSum (encProd (P.proc k).enc encReq) encB))
      (encSum (encProd P.encFrame P.encFrame) encB)
      fun y => (encProd encReq (encSum (encProd (P.proc k).enc encReq) encB) y).length := by
    have hq := fst encReq (encProd (P.proc k).enc encReq)
    have hy := snd encReq (encProd (P.proc k).enc encReq)
    have h₁ : ComputableInSpaceWithOutput (fun y : Req × ((P.proc k).Z × Req) =>
        (Sum.inl (((y.1, some ⟨k, y.2.1⟩) : P.Frame), ((y.2.2, none) : P.Frame)) :
          (P.Frame × P.Frame) ⊕ β)) (encProd encReq (encProd (P.proc k).enc encReq))
        (encSum (encProd P.encFrame P.encFrame) encB)
        fun y => (encProd encReq (encProd (P.proc k).enc encReq) y).length :=
      budget_sumInl (budget_prod (budget_prod hq (budget_optionSome
        (budget_tag (fun k => (P.proc k).enc) k hy.fst')))
        (budget_prod hy.snd' (budget_const none)))
    have h₂ := budget_sumInr (encB := encProd P.encFrame P.encFrame) (snd encReq encB)
    refine (sumElimSnd h₁ h₂).of_enc_eq fun y => ?_
    obtain ⟨q, y | v⟩ := y <;> rfl
  exact budget_prod (budget_comp_linear hwrap (budget_prod (P.encData_req_budget hid) hag))
    (P.encData_state_budget hid)

private theorem length_req_le (q : Req) (z : Option (Σ k, (P.proc k).Z)) :
    (encReq q).length ≤ (P.encFrame (q, z)).length := by
  let _ := P.finite
  change _ ≤ (encProd encReq (encSilentOption P.encZ) (q, z)).length
  enc_len

section Regs

variable (encF : P.Frame ↪ List Bool)

/-- The request and the waiting frames, from the registers. -/
private theorem reqs_space (hF : encF = P.encFrame) : ComputableInLogSpace
    (fun y : ((P.Frame × Option β) × List P.Frame) × σ => ((y.1.1.1.1, y.1.2) :
      Req × List P.Frame))
    (encProd (encProd (encProd encF (encSilentOption encB)) (encList encF)) encS)
    (encProd encReq (encList encF)) := by
  have hq : ComputableInLogSpace (fun y : P.Frame => y.1) encF encReq := by
    rw [hF]
    exact .fst encReq (encSilentOption P.encZ)
  have h₁ := ComputableInLogSpace.fst
    (encProd (encProd encF (encSilentOption encB)) (encList encF)) encS
  exact .pair (hq.comp' ((ComputableInLogSpace.fst encF (encSilentOption encB)).comp'
    ((ComputableInLogSpace.fst _ _).comp' h₁))) ((ComputableInLogSpace.snd _ _).comp' h₁)

/-- The parameters, next to the registers. -/
private theorem par_regs_space (hF : encF = P.encFrame) :
    ComputableInSpaceWithOutput (fun x : ((((P.Frame × Option β) × List P.Frame) × σ) × α) =>
      P.par ((x.1.1.1.1.1, x.1.1.2), x.2))
      (encProd (encProd (encProd (encProd encF (encSilentOption encB)) (encList encF)) encS) encA)
      encPar
      fun x => (encProd (encProd (encProd encF (encSilentOption encB)) (encList encF)) encS
        x.1).length +
        Nat.log2 (encA x.2).length := by
  let _ := P.finite
  have hpar :
    ComputableInSpaceWithOutput P.par (encProd (encProd encReq (encList encF)) encA) encPar fun x =>
      (encProd encReq (encList encF) x.1).length + Nat.log2 (encA x.2).length := by
    rw [hF]
    exact P.par_space
  refine budget_subst (f := fun x : ((((P.Frame × Option β) × List P.Frame) × σ) × α) =>
    ((x.1.1.1.1.1, x.1.1.2) : Req × List P.Frame)) hpar
    ((P.reqs_space encF hF).comp' (.fst _ encA)) (.of_le fun _ => le_rfl) (.of_le fun x => ?_)
  obtain ⟨⟨⟨⟨⟨q, z⟩, o⟩, l⟩, s⟩, a⟩ := x
  have h := hF ▸ P.length_req_le q z
  enc_len

/-- The answer of a leaf, next to the registers. -/
private theorem leaf_regs_space (hF : encF = P.encFrame) :
    ComputableInSpaceWithOutput (fun x : ((((P.Frame × Option β) × List P.Frame) × σ) × α) =>
      P.leaf (((x.1.1.1.1.1, x.1.1.2), x.1.2), x.2))
      (encProd (encProd (encProd (encProd encF (encSilentOption encB)) (encList encF)) encS) encA)
      (encProd encB encS)
      fun x => (encProd (encProd (encProd encF (encSilentOption encB)) (encList encF)) encS
        x.1).length +
        Nat.log2 (encA x.2).length := by
  let _ := P.finite
  have hleaf : ComputableInSpaceWithOutput P.leaf
      (encProd (encProd (encProd encReq (encList encF)) encS) encA) (encProd encB encS) fun x =>
        (encProd (encProd encReq (encList encF)) encS x.1).length + Nat.log2 (encA x.2).length := by
    rw [hF]
    exact P.leaf_space
  refine budget_subst (f := fun x : ((((P.Frame × Option β) × List P.Frame) × σ) × α) =>
    (((x.1.1.1.1.1, x.1.1.2), x.1.2) : (Req × List P.Frame) × σ)) hleaf
    ((ComputableInLogSpace.pair (P.reqs_space encF hF) (.snd _ encS)).comp' (.fst _ encA))
    (.of_le fun _ => le_rfl) (.of_le fun x => ?_)
  obtain ⟨⟨⟨⟨⟨q, z⟩, o⟩, l⟩, s⟩, a⟩ := x
  have h := hF ▸ P.length_req_le q z
  enc_len

end Regs

/-- **The body** works in space linear in what it reads, and logarithmic in the input. -/
private theorem body_space : ComputableInSpaceWithOutput P.body
    (encProd
      (encProd (encProd (encProd P.encFrame (encSilentOption encB)) (encList P.encFrame)) encS)
      encA)
    P.encAns fun x => (encProd (encProd (encProd P.encFrame (encSilentOption encB))
      (encList P.encFrame)) encS x.1).length + Nat.log2 (encA x.2).length := by
  let _ := P.finite
  have hreg := budget_registers (encR := encProd (encProd (encProd P.encFrame
    (encSilentOption encB))
    (encList P.encFrame)) encS) (encA := encA) (Bs := fun x => (encProd (encProd (encProd P.encFrame
      (encSilentOption encB)) (encList P.encFrame)) encS x.1).length + Nat.log2 (encA x.2).length)
    (.of_le fun _ => le_rfl)
  have hf := hreg.fst'.fst'.fst'
  have hl := hreg.fst'.snd'
  have hleaf := P.leaf_regs_space (encB := encB) P.encFrame rfl
  have hpar := P.par_regs_space (encB := encB) (encS := encS) P.encFrame rfl
  have hdata := P.encData_mk_budget hpar hf.fst' hf.snd' hreg.fst'.fst'.snd' hreg.snd'
  have hans (t : Option P.κ) : ComputableInSpaceWithOutput (P.ans t)
      (encProd
        (encProd (encProd (encProd P.encFrame (encSilentOption encB)) (encList P.encFrame)) encS)
        encA) P.encAns fun x => (encProd (encProd (encProd P.encFrame (encSilentOption encB))
          (encList P.encFrame)) encS x.1).length + Nat.log2 (encA x.2).length := by
    cases t with
    | none => exact budget_prod (budget_sumInr hleaf.fst') hleaf.snd'
    | some k =>
      have h := budget_comp_linear (P.ansProc_space k) hdata
      exact h
  have hk := budget_comp_linear P.kind_space hf.fst'
  have h := finite_cases (Tag := Option P.κ) (tagEncoding := encSilentOption (encFinite P.κ))
    (branch := P.ans) (output := P.encAns) hk hans
  exact h

end Space

/-- **The value of a system of procedures.** If the frames in control and the states have length at
most `W`, and the saved frames along any chain of calls have cost at most `B`, then the space is
`O(S + W + B + b + log n)`, where `S` is that of the first request. The answer bound `b`
only applies to values admitted by the run predicate. See
`Turing.MultiTapeTM.ComputableInSpaceWithOutput.recWithCalls`. -/
theorem computableInSpace_with_answers (P : ProcSystem encA encPar encReq encB encS)
    {init : α → Req × σ}
    {f : α → β × σ} {S W B b : α → ℕ} {AnswerOk : α → β → Prop}
    (hinit : ComputableInSpaceWithOutput init encA (encProd encReq encS) S)
    (hb : ∀ a v, AnswerOk a v → (encB v).length ≤ b a)
    (h : ∀ a, Calls P.body P.encFrame encS a (W a) [] ((((init a).1, none), none), (init a).2) (B a)
      (f a) (AnswerOk a)) :
    ComputableInSpaceWithOutput f encA (encProd encB encS)
      fun a => S a + W a + B a + b a + Nat.log2 (encA a).length := by
  let _ := P.finite
  have hinit' :
    ComputableInSpaceWithOutput (fun a => ((((init a).1, none) : P.Frame), (init a).2)) encA
      (encProd P.encFrame encS) S :=
    budget_prod (budget_prod hinit.fst' (budget_const none)) hinit.snd'
  exact ComputableInSpaceWithOutput.recWithCalls hinit' P.body_space hb h

/-- A fixed bound on all answer words is absorbed into the space constant. -/
theorem computableInSpace (P : ProcSystem encA encPar encReq encB encS) {init : α → Req × σ}
    {f : α → β × σ} {S W B : α → ℕ} {b : ℕ}
    (hinit : ComputableInSpaceWithOutput init encA (encProd encReq encS) S)
    (hb : ∀ v : β, (encB v).length ≤ b)
    (h : ∀ a, Calls P.body P.encFrame encS a (W a) [] ((((init a).1, none), none), (init a).2) (B a)
      (f a)) :
    ComputableInSpaceWithOutput f encA (encProd encB encS)
      fun a => S a + W a + B a + Nat.log2 (encA a).length := by
  refine (P.computableInSpace_with_answers hinit (b := fun _ => b)
    (fun _ v _ => hb v) h).weaken ⟨b + 1, fun a => ?_⟩
  have h₁ : b ≤ b * (S a + W a + B a + Nat.log2 (encA a).length + 1) :=
    Nat.le_mul_of_pos_right _ (by omega)
  dsimp only
  rw [Nat.add_mul, Nat.one_mul]
  omega

end ProcSystem

end Turing.MultiTapeTM
