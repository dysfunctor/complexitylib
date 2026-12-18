/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.UniformDepth
public import CslibFrontier.Computability.Complexity.Classes.LogCFL

import Cslib.Computability.Machines.Turing.MultiTape.ConfigBound
import CslibFrontier.Computability.Circuit.Boolean.Unbounded.Encoding
import CslibFrontier.Computability.Circuit.Boolean.UniformNC.LogCFL
import CslibFrontier.Computability.Circuit.Depth
import CslibFrontier.Computability.Circuit.Encoding.Basic
import CslibFrontier.Computability.Circuit.Encoding.Evaluation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Combinators.MultiPass
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.NatSize
import CslibFrontier.Tactic.Space
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Composition.Recompute
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Composition.SmallSpace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.HaltingTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.InputLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.NondeterministicQueryMachine.Recompute
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.PushdownPassCompiler
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Words
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Split
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.HaltsAt
import CslibFrontier.Computability.Machines.Turing.MultiTape.Tactic.Step
import CslibFrontier.Foundations.Data.List.Countdown
import CslibFrontier.Foundations.Data.Nat.BinarySize
import CslibFrontier.Foundations.Data.Nat.Doubling
import CslibFrontier.Foundations.Data.Nat.Log
import CslibFrontier.Tactic.EncLen

/-!
# Venkateswaran's theorem: `LogCFL = L`-uniform `SAC¹`

H. Venkateswaran ([Venkateswaran1991]) characterized `LogCFL` (defined in
`CslibFrontier.Computability.Complexity.Classes.LogCFL` via Sudborough's `AuxPDA(O(log n), poly)`
characterization [Sudborough1978], cf. [Vollmer1999]) as the class of languages decided
by `L`-uniform polynomial-size, `O(log n)`-depth semi-unbounded fan-in negation-normal Boolean
circuits (`LogspaceUniformSAC 1`), refining the `L`-uniform `LogCFL ⊆ LogspaceUniformAC 1` and
`LogCFL ⊆ LogspaceUniformNC 2` inclusions of
`CslibFrontier.Computability.Circuit.Boolean.UniformNC.LogCFL` into the exact chain
`NL ⊆ LogCFL = LogspaceUniformSAC 1 ⊆ LogspaceUniformAC 1 ⊆ LogspaceUniformNC 2`
[Vollmer1999].

## Mathematical faithfulness

In `Unbounded.signature`, allowing `.not` gates above unbounded `.or` gates would simulate
unbounded `.and` gates via De Morgan's law (`¬(⋁_i ¬x_i) = ⋀_i x_i`), collapsing
`LogspaceUniformSAC 1` to `LogspaceUniformAC 1`. Accordingly, `Circuit.IsSemiUnboundedNNF` enforces
BOTH:
1. every `.and m` gate has fan-in `m ≤ 2`, and
2. every `.not` gate reads an input wire `.input i` directly (negation-normal form with negations
   solely at the leaves).

## Main definitions

* `Cslib.Circuits.Circuit.IsSemiUnboundedNNF`: semi-unbounded negation-normal form for circuits
  over `Unbounded.signature`.
* `Cslib.Circuits.Boolean.LogspaceUniformSAC`: `L`-uniform `SACⁱ`, `O((⌊log₂ n⌋ + 1) ^ i)`-depth
  semi-unbounded NNF circuits (`Unbounded.encCircuit 1`; polynomial size follows from logspace
  uniformity).

## Main results

* `Cslib.Circuits.Boolean.LogspaceUniformSAC_subset_LogspaceUniformAC`:
  `LogspaceUniformSAC i ⊆ LogspaceUniformAC i`.
* `Cslib.Circuits.Boolean.LogCFL_eq_LogspaceUniformSAC_one`:
  `LogCFL encBits = LogspaceUniformSAC 1`.
* `Cslib.Circuits.Boolean.NL_subset_LogspaceUniformSAC_one`:
  `NL encBits ⊆ LogspaceUniformSAC 1`.

## References

* [H. Venkateswaran, *Properties that characterize LOGCFL*, J. Comput. Syst. Sci. 43(2):380–404,
  1991][Venkateswaran1991]
* [I. H. Sudborough, *On the tape complexity of deterministic context-free languages*,
  JACM 25(3):405–414, 1978][Sudborough1978]
* [H. Vollmer, *Introduction to Circuit Complexity*][Vollmer1999]
-/

namespace Cslib.Circuits.Boolean

open Cslib.Circuits Cslib.Complexity
open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeTM.ComputableInSpaceWithOutput

/-! ### 1. Semi-unbounded negation-normal circuits and `L`-uniform `SACⁱ` -/

/-- A circuit over `Unbounded.signature` is in *semi-unbounded negation-normal form* when every
conjunction has fan-in at most `2` and every negation reads an input wire directly (so negations
never appear above unbounded disjunctions). -/
@[expose] public def _root_.Cslib.Circuits.Circuit.IsSemiUnboundedNNF {n o : ℕ}
    (C : Circuit Unbounded.signature n o) : Prop :=
  ∀ k : Fin C.size,
    match (C.program.lines k).op with
    | .and m => m ≤ 2
    | .not => ∀ a, ∃ i : Fin n, (C.program.lines k).wires a = .input i
    | .or _ => True

/-- **`L`-uniform `SACⁱ`**: `O((⌊log₂ n⌋ + 1) ^ i)`-depth semi-unbounded negation-normal
circuits whose binary circuit description `1^n ↦ ⟨n, C n⟩` is computable in deterministic
logarithmic space (`Circuit.IsLogspaceUniform Unbounded.encOp`, which automatically implies
polynomial size via `Circuit.IsLogspaceUniform.polynomiallyBounded_size`)
[Venkateswaran1991], [Vollmer1999]. -/
@[expose] public def LogspaceUniformSAC (i : ℕ) : Set (Language Bool) :=
  {L | ∃ (C : ∀ n, Circuit Unbounded.signature n 1),
    Circuit.IsLogspaceUniform Unbounded.encOp C ∧
    ∃ c, ∀ n, (C n).IsSemiUnboundedNNF ∧
      (C n).Computes Unbounded.interpretation (single (L.slice n)) ∧
      (C n).depth ≤ c * (Nat.log 2 n + 1) ^ i}

/-- **`L`-uniform `SACⁱ ⊆ ACⁱ`**: forgetting the semi-unbounded NNF restriction embeds
`LogspaceUniformSAC i` directly into `LogspaceUniformAC i`. -/
public theorem LogspaceUniformSAC_subset_LogspaceUniformAC (i : ℕ) :
    LogspaceUniformSAC i ⊆ LogspaceUniformAC i := by
  rintro L ⟨C, hgen, c, hC⟩
  exact ⟨C, hgen, c, fun n => ⟨(hC n).2.1, (hC n).2.2⟩⟩

/-! ### 2. Upper bound `LogCFL ⊆ L`-uniform `SAC¹` -/

/-- **Venkateswaran (1991), upper bound (`LogCFL ⊆ L`-uniform `SAC¹`)**
([Venkateswaran1991], [Vollmer1999]): every language decided by
a logarithmic-space, polynomial-time `AuxPDA` is decided by an `L`-uniform family of
polynomial-size, `O(log n)`-depth semi-unbounded negation-normal circuits. -/
private theorem LogCFL_subset_LogspaceUniformSAC_one : LogCFL encBits ⊆ LogspaceUniformSAC 1 := by
  intro L hL
  obtain ⟨C, hgen, c, hC⟩ := BalancedContraction.exists_logSpace_semiUnbounded_of_mem_LogCFL hL
  exact ⟨C, hgen, c, fun n =>
    ⟨(hC n).1, (hC n).2.1, by simpa only [pow_one] using (hC n).2.2⟩⟩

/-- **`NL ⊆ L`-uniform `SAC¹`**: composing `NL ⊆ LogCFL` with `LogCFL ⊆ LogspaceUniformSAC 1`. -/
public theorem NL_subset_LogspaceUniformSAC_one : NL encBits ⊆ LogspaceUniformSAC 1 :=
  NL_subset_LogCFL.trans LogCFL_subset_LogspaceUniformSAC_one

/-! ### 3. Compiling logarithmic-space pushdown query machines to native `AuxPDA` -/

section PushdownCompiler

open _root_.Turing.MultiTapeTM.Universal _root_.Turing.QueryMachine.Simulation

/-- Four-symbol pushdown stack alphabet for proof-tree evaluation (`0`, `1`, mid-frame separator,
bottom-of-frame separator). -/
private inductive EvalStackSym where
  | zero
  | one
  | mid
  | sep
  deriving DecidableEq

private instance : Fintype EvalStackSym where
  elems := {.zero, .one, .mid, .sep}
  complete x := by cases x <;> simp

/-- Next control/stack action emitted by a deterministic pass of a pushdown query machine. -/
private inductive PdaNext where
  | halt
  | stay
  | pop
  | push (sym : EvalStackSym)
  deriving DecidableEq

private instance : Fintype PdaNext where
  elems := {.halt, .stay, .pop, .push .zero, .push .one, .push .mid, .push .sep}
  complete x := by rcases x with _ | _ | _ | (_ | _ | _ | _) <;> simp

/-- 2-bit-maximum flag word written onto tape `C` to instruct the native `AuxPDA` dispatcher. -/
private def pdaFlagWord : PdaNext → List Bool
  | .halt => []
  | .stay => [false]
  | .pop => [true]
  | .push .sep => [false, false]
  | .push .mid => [false, true]
  | .push .zero => [true, false]
  | .push .one => [true, true]

/-- Decode the 2-cell prefix `(cell 0 = some b0, cell 1 = b1)` of `pdaFlagWord` back into
`PdaNext`. -/
private def decodePdaNext (b0 : Bool) (b1 : Option Bool) : PdaNext :=
  match b0, b1 with
  | false, none => .stay
  | true, none => .pop
  | false, some false => .push .sep
  | false, some true => .push .mid
  | true, some false => .push .zero
  | true, some true => .push .one

private theorem pdaFlagWord_length_le (a : PdaNext) : (pdaFlagWord a).length ≤ 2 := by
  rcases a with _ | _ | _ | (_ | _ | _ | _) <;> decide

/-- Apply a `PdaNext` stack effect to an abstract stack list. -/
private def pdaApplyStack : PdaNext → List EvalStackSym → List EvalStackSym
  | .halt, st => st
  | .stay, st => st
  | .pop, st => st.tail
  | .push sym, st => sym :: st

private def pdaNextToNat : PdaNext → ℕ
  | .halt => 0
  | .stay => 1
  | .pop => 2
  | .push .sep => 3
  | .push .mid => 4
  | .push .zero => 5
  | .push .one => 6

private theorem pdaNextToNat_injective : Function.Injective pdaNextToNat := by
  rintro (_ | _ | _ | (_ | _ | _ | _)) (_ | _ | _ | (_ | _ | _ | _)) h <;>
    simp only [pdaNextToNat] at h <;> first | rfl | omega

private def encPdaNext : PdaNext ↪ List Bool :=
  ⟨fun a => encNat (pdaNextToNat a), encNat.injective.comp pdaNextToNat_injective⟩

/-- A binary-choice pushdown query machine over abstract states `σ` and stack alphabet
`EvalStackSym`: each pass reads the queried input bit, the top stack symbol, and one
nondeterministic choice bit, produces the next state `s'`, and executes `pdaNext s'` on the stack
(halting when `pdaNext s' = .halt`). -/
private structure PushdownQueryMachine (σ : Type) where
  init : σ
  query : σ → ℕ
  next : σ × Option Bool × Option EvalStackSym × Bool → σ
  pdaNext : σ → PdaNext
  accept : σ → Bool

namespace PushdownQueryMachine

variable {σ : Type} (M : PushdownQueryMachine σ)

private def halted (s : σ) : Bool := decide (M.pdaNext s = PdaNext.halt)

private def toQM (top : Option EvalStackSym) (choice : Bool) : QueryMachine σ where
  init := M.init
  query := M.query
  next p := M.next (p.1, p.2, top, choice)
  emit _ := []
  halted := M.halted
  finish s := [M.accept s]

private def step (input : List Bool) (s : σ) (st : List EvalStackSym) (choice : Bool) :
    σ × List EvalStackSym :=
  if M.halted s then (s, st)
  else
    let s' := M.next (s, input[M.query s]?, st.head?, choice)
    (s', pdaApplyStack (M.pdaNext s') st)

private def replay (input : List Bool) :
    List Bool → σ → List EvalStackSym → σ × List EvalStackSym
  | [], s, st => (s, st)
  | b :: bs, s, st =>
    let r := M.step input s st b
    replay input bs r.1 r.2

private def Reachable (input : List Bool) (start : σ) (s : σ) (st : List EvalStackSym) : Prop :=
  ∃ cs, M.replay input cs start [] = (s, st)

private def Accepts (input : List Bool) (start : σ) : Prop :=
  ∃ cs, M.halted (M.replay input cs start []).1 = true ∧
    M.accept (M.replay input cs start []).1 = true

private def HaltsWithin (input : List Bool) (start : σ) (t : ℕ) : Prop :=
  ∀ cs : List Bool, cs.length = t → M.halted (M.replay input cs start []).1 = true

private def ValidPop (input : List Bool) (start : σ) : Prop :=
  ∀ s st, M.Reachable input start s st → M.halted s = false → ∀ b,
    M.pdaNext (M.next (s, input[M.query s]?, st.head?, b)) = PdaNext.pop → st ≠ []

private theorem replay_nil (input : List Bool) (s : σ) (st : List EvalStackSym) :
    M.replay input [] s st = (s, st) := rfl

private theorem replay_cons (input : List Bool) (b : Bool) (bs : List Bool) (s : σ)
    (st : List EvalStackSym) :
    M.replay input (b :: bs) s st =
      M.replay input bs (M.step input s st b).1 (M.step input s st b).2 := rfl

private theorem replay_append (input : List Bool) (cs₁ cs₂ : List Bool) (s : σ)
    (st : List EvalStackSym) :
    M.replay input (cs₁ ++ cs₂) s st =
      M.replay input cs₂ (M.replay input cs₁ s st).1 (M.replay input cs₁ s st).2 := by
  induction cs₁ generalizing s st with
  | nil => rfl
  | cons b cs₁ ih => exact ih _ _

private theorem replay_of_halted (input : List Bool) {s : σ} (h : M.halted s = true)
    (st : List EvalStackSym) (cs : List Bool) :
    M.replay input cs s st = (s, st) := by
  induction cs with
  | nil => rfl
  | cons b cs ih => simp only [replay, step, h, ↓reduceIte, ih]

private theorem reachable_init (input : List Bool) (start : σ) :
    M.Reachable input start start [] := ⟨[], rfl⟩

private theorem reachable_step {input : List Bool} {start s : σ} {st : List EvalStackSym}
    (hr : M.Reachable input start s st) (b : Bool) :
    M.Reachable input start (M.step input s st b).1 (M.step input s st b).2 := by
  obtain ⟨cs, hcs⟩ := hr
  exact ⟨cs ++ [b], by rw [M.replay_append, hcs]; rfl⟩

private theorem step_of_live {input : List Bool} {s : σ} {st : List EvalStackSym} {b : Bool}
    (hlive : M.halted s = false) :
    M.step input s st b =
      (M.next (s, input[M.query s]?, st.head?, b),
        pdaApplyStack (M.pdaNext (M.next (s, input[M.query s]?, st.head?, b))) st) := by
  simp only [PushdownQueryMachine.step, hlive, Bool.false_eq_true, ↓reduceIte]

private theorem reachable_next {input : List Bool} {start s : σ} {st : List EvalStackSym}
    (hr : M.Reachable input start s st) (hlive : M.halted s = false) (b : Bool) :
    M.Reachable input start (M.next (s, input[M.query s]?, st.head?, b))
      (pdaApplyStack (M.pdaNext (M.next (s, input[M.query s]?, st.head?, b))) st) := by
  simpa only [M.step_of_live hlive] using M.reachable_step hr b

end PushdownQueryMachine

/-! #### Native `AuxPDA` control loop with 2-cell flag dispatch -/

private inductive PdaState (SI : Type) (SP : Option EvalStackSym → Bool → Type) (SF : Type) where
  | init (q : SI)
  | choose
  | pass (top : Option EvalStackSym) (choice : Bool) (q : SP top choice)
  | check0
  | check1 (b0 : Bool)
  | finish (q : SF)

private instance {SI SF : Type} {SP : Option EvalStackSym → Bool → Type}
    [Finite SI] [∀ t b, Finite (SP t b)] [Finite SF] :
    Finite (PdaState SI SP SF) :=
  Finite.of_injective
    (fun q : PdaState SI SP SF => match q with
      | .init q => (Sum.inl q :
          SI ⊕ (Unit ⊕ ((Σ p : Option EvalStackSym × Bool, SP p.1 p.2) ⊕
            (Unit ⊕ (Bool ⊕ SF)))))
      | .choose => .inr (.inl ())
      | .pass t b q => .inr (.inr (.inl ⟨(t, b), q⟩))
      | .check0 => .inr (.inr (.inr (.inl ())))
      | .check1 b0 => .inr (.inr (.inr (.inr (.inl b0))))
      | .finish q => .inr (.inr (.inr (.inr (.inr q)))))
    (fun q q' h => by
      cases q <;> cases q' <;>
        simp only [Sum.inl.injEq, Sum.inr.injEq, Sigma.mk.inj_iff, Prod.mk.injEq,
          reduceCtorEq] at h <;> try rfl
      · exact congrArg PdaState.init h
      · rcases h with ⟨⟨rfl, rfl⟩, hq⟩
        exact congrArg (PdaState.pass _ _) (eq_of_heq hq)
      · exact congrArg PdaState.check1 h
      · exact congrArg PdaState.finish h)

section NativePda

variable {k : ℕ} {SI SF : Type} {SP : Option EvalStackSym → Bool → Type}
  (I : MultiTapeTM k Bool SI)
  (P : (t : Option EvalStackSym) → (b : Bool) → MultiTapeTM k Bool (SP t b))
  (F : MultiTapeTM k Bool SF) (C : Fin k)

private def pdaRelabel {S S' : Type} (φ : Option S → Option S') (a : Turing.Action k Bool S) :
    AuxPDA.Action k Bool EvalStackSym S' :=
  ⟨⟨a.inputTape, a.workTapes, a.output, φ a.state⟩, .stay⟩

private def pdaMoveTape (move : SignType) (q : Option (PdaState SI SP SF))
    (sop : AuxPDA.StackOp EvalStackSym) :
    AuxPDA.Action k Bool EvalStackSym (PdaState SI SP SF) :=
  ⟨⟨0, Function.update (fun _ => (none, 0)) C (none, move), none, q⟩, sop⟩

private def pdaInitMap : Option SI → Option (PdaState SI SP SF) :=
  fun q => some (q.elim .check0 .init)

private def pdaPassMap (t : Option EvalStackSym) (b : Bool) :
    Option (SP t b) → Option (PdaState SI SP SF) :=
  fun q => some (q.elim .check0 (.pass t b))

private def pdaFinishMap : Option SF → Option (PdaState SI SP SF) :=
  Option.map .finish

/-- Native `AuxPDA` running deterministic `I`, then nondeterministic stack-aware passes `P top b`
with 2-cell flag dispatch on tape `C`, and deterministic finalizer `F`. -/
private def pdaMachine : AuxPDA k Bool EvalStackSym (PdaState SI SP SF) where
  q₀ := .init I.q₀
  Tr q inp work top act :=
    match q with
    | .init qI => act = pdaRelabel pdaInitMap (I.tr qI inp work)
    | .choose => ∃ b : Bool,
        act = ⟨⟨0, fun _ => (none, 0), none, some (.pass top b (P top b).q₀)⟩, .stay⟩
    | .pass t b qP => act = pdaRelabel (pdaPassMap t b) ((P t b).tr qP inp work)
    | .check0 =>
      match work C with
      | none => act = ⟨⟨0, fun _ => (none, 0), none, some (.finish F.q₀)⟩, .stay⟩
      | some b0 => act = pdaMoveTape C .pos (some (.check1 b0)) .stay
    | .check1 b0 =>
      match decodePdaNext b0 (work C) with
      | .halt => act = pdaMoveTape C .neg (some (.finish F.q₀)) .stay
      | .stay => act = pdaMoveTape C .neg (some .choose) .stay
      | .pop =>
        if top.isSome then act = pdaMoveTape C .neg (some .choose) .pop
        else act = pdaMoveTape C .neg (some (.finish F.q₀)) .stay
      | .push sym => act = pdaMoveTape C .neg (some .choose) (.push sym)
    | .finish qF => act = pdaRelabel pdaFinishMap (F.tr qF inp work)

private theorem pdaStep_relabel_iff {S : Type} {input : List Bool} {D : MultiTapeTM k Bool S}
    {φ : Option S → Option (PdaState SI SP SF)} {c : Turing.Cfg k Bool S input}
    {st : List EvalStackSym} {c' : AuxPDA.Cfg k Bool EvalStackSym (PdaState SI SP SF) input}
    {q : S} {q' : PdaState SI SP SF} (hq : c.state = some q) (hφ : φ (some q) = some q')
    (htr : ∀ act, (pdaMachine I P F C).Tr q' c.inputSymbol c.workTapeSymbols st.head? act ↔
      act = pdaRelabel φ (D.tr q c.inputSymbol c.workTapeSymbols)) :
    (pdaMachine I P F C).Step ⟨c.mapState φ, st⟩ c' ↔ c' = ⟨(D.step c).mapState φ, st⟩ := by
  simp only [AuxPDA.Step, Cfg.mapState, hq, hφ, AuxPDA.Action.apply?_eq_some_iff]
  constructor
  · rintro ⟨act, hact, st', hst, rfl⟩
    obtain rfl := (htr act).mp hact
    simp only [pdaRelabel, AuxPDA.StackOp.apply?_stay, Option.some.injEq] at hst
    subst hst; congr 1; rw [MultiTapeTM.step_of_state hq]; rfl
  · rintro rfl
    refine ⟨pdaRelabel φ (D.tr q c.inputSymbol c.workTapeSymbols), (htr _).mpr rfl, st, rfl, ?_⟩
    congr 1; rw [MultiTapeTM.step_of_state hq]; rfl

private theorem pdaStep_init_iff {input : List Bool} (c : Turing.Cfg k Bool SI input)
    (h : ¬c.Halted) (st : List EvalStackSym)
    (c' : AuxPDA.Cfg k Bool EvalStackSym (PdaState SI SP SF) input) :
    (pdaMachine I P F C).Step ⟨c.mapState pdaInitMap, st⟩ c' ↔
      c' = ⟨(I.step c).mapState pdaInitMap, st⟩ := by
  obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.mp h
  exact pdaStep_relabel_iff I P F C hq rfl fun _ => Iff.rfl

private theorem pdaStep_pass_iff {input : List Bool} (t : Option EvalStackSym) (b : Bool)
    (c : Turing.Cfg k Bool (SP t b) input) (h : ¬c.Halted) (st : List EvalStackSym)
    (c' : AuxPDA.Cfg k Bool EvalStackSym (PdaState SI SP SF) input) :
    (pdaMachine I P F C).Step ⟨c.mapState (pdaPassMap t b), st⟩ c' ↔
      c' = ⟨((P t b).step c).mapState (pdaPassMap t b), st⟩ := by
  obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.mp h
  exact pdaStep_relabel_iff I P F C hq rfl fun _ => Iff.rfl

private theorem pdaStep_finish_iff {input : List Bool} (c : Turing.Cfg k Bool SF input)
    (h : ¬c.Halted) (st : List EvalStackSym)
    (c' : AuxPDA.Cfg k Bool EvalStackSym (PdaState SI SP SF) input) :
    (pdaMachine I P F C).Step ⟨c.mapState pdaFinishMap, st⟩ c' ↔
      c' = ⟨(F.step c).mapState pdaFinishMap, st⟩ := by
  obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.mp h
  exact pdaStep_relabel_iff I P F C hq rfl fun _ => Iff.rfl

private theorem pdaStep_choose_iff {input : List Bool} (ws : Fin k → List Bool) (out : List Bool)
    (st : List EvalStackSym)
    (c' : AuxPDA.Cfg k Bool EvalStackSym (PdaState SI SP SF) input) :
    (pdaMachine I P F C).Step ⟨wordsCfg input (some .choose) ws out, st⟩ c' ↔
      ∃ b : Bool, c' = ⟨wordsCfg input (some (.pass st.head? b (P st.head? b).q₀)) ws out, st⟩ := by
  simp only [AuxPDA.Step, pdaMachine, AuxPDA.Cfg.topSym, wordsCfg, AuxPDA.Action.apply?_eq_some_iff]
  constructor
  · rintro ⟨act, ⟨b, rfl⟩, st', hst, rfl⟩
    simp only [AuxPDA.StackOp.apply?_stay, Option.some.injEq] at hst
    subst hst
    refine ⟨b, AuxPDA.Cfg.ext ?_ rfl⟩
    tm_step []
  · rintro ⟨b, rfl⟩
    refine ⟨_, ⟨b, rfl⟩, st, rfl, AuxPDA.Cfg.ext ?_ rfl⟩
    tm_step []

private theorem pdaStep_check0_nil_iff {input : List Bool} {ws : Fin k → List Bool}
    (out : List Bool) (st : List EvalStackSym) (hC : ws C = [])
    (c' : AuxPDA.Cfg k Bool EvalStackSym (PdaState SI SP SF) input) :
    (pdaMachine I P F C).Step ⟨wordsCfg input (some .check0) ws out, st⟩ c' ↔
      c' = ⟨wordsCfg input (some (.finish F.q₀)) ws out, st⟩ := by
  have hsym : (wordsCfg input (some (.check0 : PdaState SI SP SF)) ws out).workTapeSymbols C =
      none := by
    simp [Cfg.workTapeSymbols, wordsCfg, tapeOfList_zero, hC]
  simp only [AuxPDA.Step, pdaMachine, hsym, AuxPDA.Action.apply?_eq_some_iff]
  constructor
  · rintro ⟨act, rfl, st', hst, rfl⟩
    simp only [AuxPDA.StackOp.apply?_stay, Option.some.injEq] at hst
    subst hst
    refine AuxPDA.Cfg.ext ?_ rfl
    tm_step []
  · rintro rfl
    refine ⟨_, rfl, st, rfl, AuxPDA.Cfg.ext ?_ rfl⟩
    tm_step []

private def shiftedCfg {input : List Bool} (ws : Fin k → List Bool) (out : List Bool) (b0 : Bool) :
    Turing.Cfg k Bool (PdaState SI SP SF) input :=
  { wordsCfg input (some (.check1 b0)) ws out with
    workTapePos := Function.update (fun _ => 0) C 1 }

private theorem pdaMoveTape_apply_workPos {input : List Bool} {ws : Fin k → List Bool}
    {out : List Bool} {q q' : Option (PdaState SI SP SF)} {p₁ p₂ : Fin k → ℤ}
    (move : SignType) (sop : AuxPDA.StackOp EvalStackSym)
    (hpos : ∀ j, p₁ j + (if j = C then (move : ℤ) else 0) = p₂ j) :
    (pdaMoveTape (SI := SI) (SP := SP) (SF := SF) C move q' sop).tape.apply
        { wordsCfg input q ws out with workTapePos := p₁ } =
      { wordsCfg input q' ws out with workTapePos := p₂ } := by
  refine Turing.Cfg.ext rfl rfl (funext fun j => ?_) (funext fun j => ?_)
    (by simp [Turing.Action.apply, pdaMoveTape, wordsCfg])
  · simp only [Turing.Action.apply, pdaMoveTape, wordsCfg]
    by_cases hj : j = C <;> simp [hj]
  · by_cases h : j = C <;> simpa [Turing.Action.apply, pdaMoveTape, wordsCfg, h] using hpos j

private theorem pdaStep_check0_cons_iff {input : List Bool} {ws : Fin k → List Bool}
    (out : List Bool) (st : List EvalStackSym) {b0 : Bool} {rest : List Bool}
    (hC : ws C = b0 :: rest)
    (c' : AuxPDA.Cfg k Bool EvalStackSym (PdaState SI SP SF) input) :
    (pdaMachine I P F C).Step ⟨wordsCfg input (some .check0) ws out, st⟩ c' ↔
      c' = ⟨shiftedCfg C ws out b0, st⟩ := by
  have hsym : (wordsCfg input (some (.check0 : PdaState SI SP SF)) ws out).workTapeSymbols C =
      some b0 := by
    simp [Cfg.workTapeSymbols, wordsCfg, tapeOfList_zero, hC]
  have happ : (pdaMoveTape (SI := SI) (SP := SP) (SF := SF) C .pos (some (.check1 b0))
      .stay).tape.apply (wordsCfg input (some .check0) ws out) = shiftedCfg C ws out b0 :=
    pdaMoveTape_apply_workPos (SI := SI) (SP := SP) (SF := SF) C .pos .stay fun j => by
      by_cases hj : j = C <;> simp [hj]
  simp only [AuxPDA.Step, pdaMachine, hsym, AuxPDA.Action.apply?_eq_some_iff]
  constructor
  · rintro ⟨act, rfl, st', hst, rfl⟩
    simp only [pdaMoveTape, AuxPDA.StackOp.apply?_stay, Option.some.injEq] at hst
    exact AuxPDA.Cfg.ext happ hst.symm
  · rintro rfl
    exact ⟨_, rfl, st, rfl, AuxPDA.Cfg.ext happ.symm rfl⟩

private theorem pdaStep_check1_iff {input : List Bool} {ws : Fin k → List Bool} (out : List Bool)
    (st : List EvalStackSym) {act : PdaNext} {b0 : Bool} {rest : List Bool}
    (hact : act ≠ .halt) (hC : ws C = pdaFlagWord act) (hcons : ws C = b0 :: rest)
    (hpop : act = .pop → st ≠ [])
    (c' : AuxPDA.Cfg k Bool EvalStackSym (PdaState SI SP SF) input) :
    (pdaMachine I P F C).Step ⟨shiftedCfg C ws out b0, st⟩ c' ↔
      c' = ⟨wordsCfg input (some .choose) ws out, pdaApplyStack act st⟩ := by
  have hst_eq : (shiftedCfg (SI := SI) (SP := SP) (SF := SF) C ws out b0 (input := input)).state =
      some (.check1 b0) := rfl
  have hdec : decodePdaNext b0 ((shiftedCfg (SI := SI) (SP := SP) (SF := SF) C ws out b0
      (input := input)).workTapeSymbols C) = act := by
    have h1 : (shiftedCfg (SI := SI) (SP := SP) (SF := SF) C ws out b0
        (input := input)).workTapeSymbols C = rest.head? := by
      simp only [Cfg.workTapeSymbols, shiftedCfg, wordsCfg, Function.update_self,
        tapeOfList, hcons]
      cases rest <;> rfl
    rw [h1]
    rcases act with _ | _ | _ | (_ | _ | _ | _)
    · exact absurd rfl hact
    all_goals
      simp only [pdaFlagWord] at hC
      rw [hC] at hcons
      cases hcons
      rfl
  have hback : ∀ (sop : AuxPDA.StackOp EvalStackSym),
      (pdaMoveTape (SI := SI) (SP := SP) (SF := SF) C .neg (some .choose) sop).tape.apply
        (shiftedCfg C ws out b0 (input := input)) = wordsCfg input (some .choose) ws out :=
    fun sop => pdaMoveTape_apply_workPos (SI := SI) (SP := SP) (SF := SF) C .neg sop fun j => by
      by_cases hj : j = C <;> simp [hj]
  rw [AuxPDA.Step, hst_eq]
  simp only [pdaMachine, hdec, AuxPDA.Action.apply?_eq_some_iff]
  rcases act with _ | _ | _ | sym
  · exact absurd rfl hact
  · constructor
    · rintro ⟨a, rfl, st', hst, rfl⟩
      simp only [pdaMoveTape, AuxPDA.StackOp.apply?_stay, Option.some.injEq] at hst
      exact AuxPDA.Cfg.ext (hback .stay) hst.symm
    · rintro rfl
      exact ⟨_, rfl, st, rfl, AuxPDA.Cfg.ext (hback .stay).symm rfl⟩
  · have hne : st ≠ [] := hpop rfl
    cases st with
    | nil => exact absurd rfl hne
    | cons sym tail =>
      simp only [AuxPDA.Cfg.topSym, List.head?_cons, Option.isSome_some, ↓reduceIte]
      constructor
      · rintro ⟨a, rfl, st', hst, rfl⟩
        simp only [pdaMoveTape, AuxPDA.StackOp.apply?_pop_cons, Option.some.injEq] at hst
        exact AuxPDA.Cfg.ext (hback .pop) hst.symm
      · rintro rfl
        exact ⟨_, rfl, tail, rfl, AuxPDA.Cfg.ext (hback .pop).symm rfl⟩
  · constructor
    · rintro ⟨a, rfl, st', hst, rfl⟩
      simp only [pdaMoveTape, AuxPDA.StackOp.apply?_push, Option.some.injEq] at hst
      exact AuxPDA.Cfg.ext (hback (.push sym)) hst.symm
    · rintro rfl
      exact ⟨_, rfl, sym :: st, rfl, AuxPDA.Cfg.ext (hback (.push sym)).symm rfl⟩

private theorem pda_step_zero {input : List Bool} {p : (pdaMachine I P F C).RunPath input}
    {c : AuxPDA.Cfg k Bool EvalStackSym (PdaState SI SP SF) input}
    (hhead : p.head = c) (hpos : 0 < p.length) :
    (pdaMachine I P F C).Step c (p ⟨1, by omega⟩) := by
  have hs : (pdaMachine I P F C).Step p.head (p ⟨1, by omega⟩) := p.step ⟨0, hpos⟩
  rwa [hhead] at hs

private theorem pda_step_one {input : List Bool} {p : (pdaMachine I P F C).RunPath input}
    {c : AuxPDA.Cfg k Bool EvalStackSym (PdaState SI SP SF) input}
    (hgt : 1 < p.length) (h1 : p ⟨1, by omega⟩ = c) :
    (pdaMachine I P F C).Step c (p ⟨2, by omega⟩) := by
  have hs : (pdaMachine I P F C).Step (p ⟨1, by omega⟩) (p ⟨2, by omega⟩) := p.step ⟨1, hgt⟩
  rwa [h1] at hs

private theorem pda_follows_routine {S : Type} {input : List Bool}
    {D : MultiTapeTM k Bool S} (φ : Option S → Option (PdaState SI SP SF))
    (hstep : ∀ c : Turing.Cfg k Bool S input, ¬c.Halted → ∀ st c',
      (pdaMachine I P F C).Step ⟨c.mapState φ, st⟩ c' ↔ c' = ⟨(D.step c).mapState φ, st⟩)
    (p : (pdaMachine I P F C).RunPath input) (q : RelSeries (D.runningStepRel input))
    (st : List EvalStackSym) (hhead : p.head = ⟨q.head.mapState φ, st⟩)
    (n : ℕ) (hn : n < p.length + 1) (hq : n < q.length + 1) :
    p ⟨n, hn⟩ = ⟨(q ⟨n, hq⟩).mapState φ, st⟩ := by
  induction n with
  | zero => exact hhead
  | succ n ih =>
    have hsource := q.step ⟨n, by omega⟩
    have hp : (pdaMachine I P F C).Step (p ⟨n, by omega⟩) (p ⟨n + 1, hn⟩) := p.step ⟨n, by omega⟩
    rw [ih (by omega) (by omega)] at hp
    have heq := (hstep _ hsource.1 st _).mp hp
    rw [MultiTapeTM.step_iff.mp hsource.2] at heq
    exact heq

private theorem pda_follows_last {S : Type} {input : List Bool}
    {D : MultiTapeTM k Bool S} (φ : Option S → Option (PdaState SI SP SF))
    (hstep : ∀ c : Turing.Cfg k Bool S input, ¬c.Halted → ∀ st c',
      (pdaMachine I P F C).Step ⟨c.mapState φ, st⟩ c' ↔ c' = ⟨(D.step c).mapState φ, st⟩)
    (p : (pdaMachine I P F C).RunPath input) (q : RelSeries (D.runningStepRel input))
    (st : List EvalStackSym) (hhead : p.head = ⟨q.head.mapState φ, st⟩)
    {ws' : Fin k → List Bool} {e : List Bool} (hlast : q.last = wordsCfg input none ws' e)
    (hq : q.length < p.length + 1) :
    p ⟨q.length, hq⟩ = ⟨wordsCfg input (φ none) ws' e, st⟩ := by
  have h := pda_follows_routine I P F C φ hstep p q st hhead q.length hq (Nat.lt_succ_self _)
  change p ⟨q.length, hq⟩ = ⟨q.last.mapState φ, st⟩ at h
  simpa [hlast] using h

private theorem pdaFlagWord_ne_nil {act : PdaNext} (h : act ≠ .halt) :
    ∃ b0 rest, pdaFlagWord act = b0 :: rest := by
  rcases act with _ | _ | _ | (_ | _ | _ | _)
  · exact absurd rfl h
  all_goals exact ⟨_, _, rfl⟩

private theorem running_of_transforms {S : Type} {D : MultiTapeTM k Bool S}
    {Ppre : List Bool → (Fin k → List Bool) → Prop}
    {Ppost : List Bool → (Fin k → List Bool) → (Fin k → List Bool) → List Bool → Prop}
    {t s : ℕ} (ht : TransformsTapes D Ppre Ppost t s)
    {input : List Bool} {ws : Fin k → List Bool} (out : List Bool) (hpre : Ppre input ws) :
    ∃ ws' e, Ppost input ws ws' e ∧
      ∃ q : RelSeries (D.runningStepRel input),
        q.head = wordsCfg input (some D.q₀) ws out ∧
        q.last = wordsCfg input none ws' (out ++ e) ∧
        (∀ c ∈ q, ∀ j, c.workTapePos j ∈ window s) := by
  obtain ⟨ws', e, hpost, q₀, hqhead, hqlast, _, hspace⟩ := ht input ws out hpre
  obtain ⟨q, hhead', hlast', _, hmem⟩ := q₀.exists_running (by rw [hqlast]; rfl)
  have hwin := MultiTapeNTM.RunPath.inWindow_of_space_le (p := q₀) (by simp [hqhead]) hspace
  exact ⟨ws', e, hpost, q, hhead'.trans hqhead, hlast'.trans hqlast,
    fun c hc j => hwin c (hmem c hc) j⟩

private theorem pda_lift_routine {S : Type} {input : List Bool} {st : List EvalStackSym}
    {D : MultiTapeTM k Bool S} (φ : Option S → Option (PdaState SI SP SF))
    (hstep : ∀ c : Turing.Cfg k Bool S input, ¬c.Halted →
      (pdaMachine I P F C).Step ⟨c.mapState φ, st⟩ ⟨(D.step c).mapState φ, st⟩)
    (q : RelSeries (D.runningStepRel input)) :
    ∃ p : (pdaMachine I P F C).RunPath input,
      p.head = ⟨q.head.mapState φ, st⟩ ∧ p.last = ⟨q.last.mapState φ, st⟩ := by
  refine ⟨⟨q.length, fun i => ⟨(q i).mapState φ, st⟩, fun i => ?_⟩, rfl, rfl⟩
  have hs := q.step i
  rw [show q i.succ = D.step (q i.castSucc) from (MultiTapeTM.step_iff.mp hs.2).symm]
  exact hstep _ hs.1

private theorem mem_window_mono {a b : ℕ} (h : a ≤ b) {z : ℤ} (hz : z ∈ window a) :
    z ∈ window b :=
  mem_window.mpr ((mem_window.mp hz).trans (by exact_mod_cast h))

private theorem pdaRunPath_space_le_of_inWindow {input : List Bool}
    {p : (pdaMachine I P F C).RunPath input} {s : ℕ}
    (hwin : ∀ c ∈ p, ∀ i : Fin k, c.tapes.workTapePos i ∈ window s) :
    p.space ≤ k * (2 * s + 1) := by
  calc p.space = ∑ i : Fin k, (p.visitedByTapeHead i).card := rfl
    _ ≤ ∑ _i : Fin k, (window s).card := Finset.sum_le_sum fun i _ =>
        Finset.card_le_card fun z hz => by
          obtain ⟨c, hc, rfl⟩ := (AuxPDA.RunPath.mem_visitedByTapeHead p).mp hz
          exact hwin c hc i
    _ = k * (2 * s + 1) := by simp [card_window]

private theorem pda_inWindow_of_drop {input : List Bool}
    (p : (pdaMachine I P F C).RunPath input) (cut : Fin (p.length + 1)) {s : ℕ}
    (hpre : ∀ j : Fin (p.length + 1), j.val < cut.val → ∀ i, (p j).tapes.workTapePos i ∈ window s)
    (htail : ∀ c ∈ p.drop cut, ∀ i, c.tapes.workTapePos i ∈ window s) :
    ∀ c ∈ p, ∀ i, c.tapes.workTapePos i ∈ window s := by
  rintro _ ⟨j, rfl⟩ i
  by_cases hj : j.val < cut.val
  · exact hpre j hj i
  · have hidx : j.val - cut.val < (p.drop cut).length + 1 := by
      simp only [RelSeries.drop_length]; omega
    simpa [RelSeries.drop, Nat.sub_add_cancel (Nat.not_lt.mp hj)] using
      htail _ ⟨⟨j.val - cut.val, hidx⟩, rfl⟩ i

private theorem runningPath_storage_fitsIn {S : Type} {D : MultiTapeTM k Bool S}
    {input : List Bool} {ws : Fin k → List Bool} {out : List Bool} {s W : ℕ}
    (q : RelSeries (D.runningStepRel input))
    (hhead : q.head = wordsCfg input (some D.q₀) ws out)
    (hws : ∀ j, (ws j).length ≤ W)
    (hwin : ∀ c ∈ q, ∀ j, c.workTapePos j ∈ window s) :
    ∀ i : Fin (q.length + 1), (q i).storage.FitsIn (fun _ => max s W) := by
  set M := max s W
  intro ⟨i, hi⟩
  induction i with
  | zero =>
    have h0 : q ⟨0, hi⟩ = wordsCfg input (some D.q₀) ws out := hhead
    rw [h0]
    refine ⟨fun j => by simp [Cfg.storage, wordsCfg], fun j z hz => ?_⟩
    simp only [Cfg.storage, wordsCfg, tapeOfList] at hz
    cases z with
    | ofNat m =>
      have hlt : m < (ws j).length := by
        by_contra hge
        exact hz (List.getElem?_eq_none (Nat.not_lt.mp hge))
      have := hws j
      change m ≤ M
      omega
    | negSucc m => exact absurd rfl hz
  | succ i ih =>
    have hprev := ih (by omega)
    have hstep := (q.step ⟨i, by omega⟩).2
    have hpos := hwin _ ⟨⟨i + 1, hi⟩, rfl⟩
    have hposPrev := hwin _ ⟨⟨i, by omega⟩, rfl⟩
    refine ⟨fun j => ?_, fun j z hz => ?_⟩
    · have hp := mem_window.mp (hpos j)
      change ((q ⟨i + 1, hi⟩).workTapePos j).natAbs ≤ M
      omega
    · by_cases hzeq : z = (q ⟨i, by omega⟩).workTapePos j
      · have hp := mem_window.mp (hposPrev j)
        omega
      · have hsame := MultiTapeNTM.Step.workTapes_eq_of_ne (ntm := D.toMultiTapeNTM) hstep hzeq
        refine hprev.cell_le j z ?_
        change (q (⟨i, by omega⟩ : Fin q.length).castSucc).workTapes j z ≠ none
        rw [← hsame]
        exact hz

private theorem multiTapeTM_runFrom_core_eq {S : Type} (D : MultiTapeTM k Bool S)
    {input : List Bool} {c₁ c₂ : Turing.Cfg k Bool S input} (hc : c₁.core = c₂.core) (m : ℕ) :
    (D.runFrom c₁ m).core = (D.runFrom c₂ m).core := by
  have hstep : ∀ a₁ a₂ : Turing.Cfg k Bool S input,
      a₁.core = a₂.core → (D.step a₁).core = (D.step a₂).core := by
    intro a₁ a₂ ha
    have hip : a₁.inputPos = a₂.inputPos := congrArg Prod.fst ha
    have hst : a₁.storage = a₂.storage := congrArg Prod.snd ha
    have hs : a₁.state = a₂.state := congrArg Storage.state hst
    have hwt : a₁.workTapes = a₂.workTapes := congrArg Storage.workTapes hst
    have hwp : a₁.workTapePos = a₂.workTapePos := congrArg Storage.workTapePos hst
    have hsym : a₁.inputSymbol = a₂.inputSymbol := by simp [Cfg.inputSymbol, hip]
    have hwsym : a₁.workTapeSymbols = a₂.workTapeSymbols := by
      funext j
      simp [Cfg.workTapeSymbols, hwt, hwp]
    cases hq : a₁.state with
    | none =>
      have hq2 : a₂.state = none := hs.symm.trans hq
      rw [MultiTapeTM.step_of_halt hq, MultiTapeTM.step_of_halt hq2]
      exact ha
    | some qs =>
      have hq2 : a₂.state = some qs := hs.symm.trans hq
      rw [MultiTapeTM.step_of_state hq, MultiTapeTM.step_of_state hq2, hsym, hwsym]
      ext <;> simp [Turing.Action.apply, Cfg.core, Cfg.storage, hip, hwt, hwp]
  induction m with
  | zero => exact hc
  | succ m ih =>
    rw [MultiTapeTM.runFrom_succ, MultiTapeTM.runFrom_succ]
    exact hstep _ _ ih

/-- Deterministic running-path length bound from `ConfigBound`: any halting running path of a
deterministic `MultiTapeTM` whose initial work tapes have length `≤ W` and whose heads stay in
`window s` takes at most `(input.length + 2) * storageBound Bool S k (k * max s W)` steps. -/
private theorem runningPath_length_le_storageBound {S : Type} [Fintype S]
    {D : MultiTapeTM k Bool S} {input : List Bool} {ws : Fin k → List Bool} {out : List Bool}
    {s W : ℕ} (q : RelSeries (D.runningStepRel input))
    (hhead : q.head = wordsCfg input (some D.q₀) ws out)
    (hhalt : q.last.Halted)
    (hws : ∀ j, (ws j).length ≤ W)
    (hwin : ∀ c ∈ q, ∀ j, c.workTapePos j ∈ window s) :
    q.length ≤ (input.length + 2) * storageBound Bool S k (k * max s W) := by
  set M := max s W
  have hfits := runningPath_storage_fitsIn q hhead hws hwin
  have hrun_eq : ∀ i (hi : i < q.length + 1), q ⟨i, hi⟩ = D.runFrom q.head i := by
    intro i hi
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [MultiTapeTM.runFrom_succ, ← ih (by omega)]
      exact (MultiTapeTM.step_iff.mp (q.step ⟨i, by omega⟩).2).symm
  let f : Fin q.length → Fin (input.length + 2) × BoundedStorage Bool S (fun _ => M) :=
    fun i => ((q i.castSucc).inputPos, (q i.castSucc).storage.toBounded (fun _ => M))
  have hno_lt : ∀ i j : Fin q.length, f i = f j → i.val < j.val → False := by
    intro i j hij hlt
    have hf1 : (q i.castSucc).inputPos = (q j.castSucc).inputPos := congrArg Prod.fst hij
    have hcore_eq : (q i.castSucc).core = (q j.castSucc).core :=
      Prod.ext hf1
        (Storage.toBounded_injOn (fun _ => M) (hfits i.castSucc) (hfits j.castSucc)
          (congrArg Prod.snd hij))
    set d := j.val - i.val
    have hd_pos : 0 < d := by omega
    have hcycle : ∀ r : ℕ, (D.runFrom (q i.castSucc) r).core =
        (D.runFrom (q i.castSucc) (r % d)).core := by
      intro r
      induction r using Nat.strong_induction_on with
      | ind r ih =>
        by_cases hlt_d : r < d
        · rw [Nat.mod_eq_of_lt hlt_d]
        · have hsub : r = d + (r - d) := by omega
          have hstep_d : D.runFrom (q i.castSucc) d = q j.castSucc := by
            change D.runFrom (q ⟨i.val, by omega⟩) d = q ⟨j.val, by omega⟩
            rw [hrun_eq i.val (by omega), hrun_eq j.val (by omega), ← MultiTapeTM.runFrom_add]
            congr 1
            omega
          rw [hsub, MultiTapeTM.runFrom_add, hstep_d,
            multiTapeTM_runFrom_core_eq D hcore_eq.symm (r - d), ih (r - d) (by omega),
            Nat.add_mod_left]
    have hlast_run : q.last = D.runFrom (q i.castSucc) (q.length - i.val) := by
      change q ⟨q.length, Nat.lt_succ_self _⟩ = D.runFrom (q ⟨i.val, by omega⟩) (q.length - i.val)
      rw [hrun_eq q.length (Nat.lt_succ_self _), hrun_eq i.val (by omega),
        ← MultiTapeTM.runFrom_add]
      congr 1
      omega
    have hrem_lt : (q.length - i.val) % d < d := Nat.mod_lt _ hd_pos
    have hrem_cfg : D.runFrom (q i.castSucc) ((q.length - i.val) % d) =
        q ⟨i.val + (q.length - i.val) % d, by omega⟩ := by
      change D.runFrom (q ⟨i.val, by omega⟩) _ = _
      rw [hrun_eq i.val (by omega), hrun_eq (i.val + (q.length - i.val) % d) (by omega),
        ← MultiTapeTM.runFrom_add]
    have hst_eq : q.last.state = (q ⟨i.val + (q.length - i.val) % d, by omega⟩).state := by
      have hc := hcycle (q.length - i.val)
      rw [← hlast_run, hrem_cfg] at hc
      exact congrArg (fun p => p.2.state) hc
    exact (q.step ⟨i.val + (q.length - i.val) % d, by omega⟩).1 (hst_eq.symm.trans hhalt)
  have hinj : Function.Injective f := by
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
    · exact hno_lt i j hij hlt
    · exact hno_lt j i hij.symm hgt
  have hcard := Fintype.card_le_of_injective f hinj
  rw [Fintype.card_fin, Fintype.card_prod, Fintype.card_fin] at hcard
  have hcb : Fintype.card (BoundedStorage Bool S (fun _ : Fin k => M)) ≤
      storageBound Bool S k (k * M) :=
    card_boundedStorage_le (by simp [Finset.sum_const])
  exact hcard.trans (Nat.mul_le_mul_left _ hcb)

private theorem runningPath_length_le_mul_storageBound {S : Type} [Fintype S]
    {D : MultiTapeTM k Bool S} {input : List Bool} {ws : Fin k → List Bool} {out : List Bool}
    {s W M : ℕ} (q : RelSeries (D.runningStepRel input))
    (hhead : q.head = wordsCfg input (some D.q₀) ws out) (hhalt : q.last.Halted)
    (hws : ∀ j, (ws j).length ≤ W) (hwin : ∀ c ∈ q, ∀ j, c.workTapePos j ∈ window s)
    (hM : max s W ≤ M) :
    q.length ≤ (input.length + 2) * storageBound Bool S k (k * M) := by
  have hsb := runningPath_length_le_storageBound q hhead hhalt hws hwin
  have hsb' : storageBound Bool S k (k * max s W) ≤ storageBound Bool S k (k * M) := by
    unfold storageBound; gcongr
  exact hsb.trans (Nat.mul_le_mul_left _ hsb')

/-- Concrete native `AuxPDA` routines for a `PushdownQueryMachine`, compiled via `passTM`. -/
private structure PdaRoutines {α σ : Type} (M : PushdownQueryMachine σ) (start : α → σ)
    (enc : α ↪ List Bool) (S : α → ℕ) where
  k : ℕ
  SI : Type
  SP : Option EvalStackSym → Bool → Type
  SF : Type
  finiteI : Finite SI
  finiteP : ∀ t b, Finite (SP t b)
  finiteF : Finite SF
  I : MultiTapeTM k Bool SI
  P : (t : Option EvalStackSym) → (b : Bool) → MultiTapeTM k Bool (SP t b)
  F : MultiTapeTM k Bool SF
  C : Fin k
  boundary : σ → List Bool → (Fin k → List Bool)
  boundary_flag : ∀ s fl, boundary s fl C = fl
  c : ℕ
  wordBound : ∀ a s st fl, (M.Reachable (enc a) (start a) s st) → fl.length ≤ 2 →
    ∀ j, (boundary s fl j).length ≤ c * S a
  initial_spec : ∀ a, ∃ t, TransformsTapes I
    (fun inp ws => inp = enc a ∧ ws = fun _ => [])
    (fun _ _ ws' e => ws' = boundary (start a) (pdaFlagWord (M.pdaNext (start a))) ∧ e = [])
    t (c * S a)
  pass_spec : ∀ a s st, M.Reachable (enc a) (start a) s st → M.halted s = false →
    ∀ choice fl, fl.length ≤ 2 → ∃ t, TransformsTapes (P st.head? choice)
      (fun inp ws => inp = enc a ∧ ws = boundary s fl)
      (fun _ _ ws' e =>
        let s' := M.next (s, (enc a)[M.query s]?, st.head?, choice)
        ws' = boundary s' (pdaFlagWord (M.pdaNext s')) ∧ e = []) t (c * S a)
  final_spec : ∀ a s st, M.Reachable (enc a) (start a) s st → ∀ fl, fl.length ≤ 2 → ∃ t,
    TransformsTapes F (fun inp ws => inp = enc a ∧ ws = boundary s fl)
      (fun _ _ _ e => e = [M.accept s]) t (c * S a)

namespace PdaRoutines

variable {α σ : Type} {M : PushdownQueryMachine σ} {start : α → σ}
  {enc : α ↪ List Bool} {S : α → ℕ} (R : PdaRoutines M start enc S)

private abbrev machine : AuxPDA R.k Bool EvalStackSym (PdaState R.SI R.SP R.SF) :=
  pdaMachine R.I R.P R.F R.C

private theorem follows_init_last {input : List Bool} (p : R.machine.RunPath input)
    (q : RelSeries (R.I.runningStepRel input)) (st : List EvalStackSym)
    (hhead : p.head = ⟨q.head.mapState pdaInitMap, st⟩)
    {ws' : Fin R.k → List Bool} {e : List Bool} (hlast : q.last = wordsCfg input none ws' e)
    (hq : q.length < p.length + 1) :
    p ⟨q.length, hq⟩ = ⟨wordsCfg input (some .check0) ws' e, st⟩ :=
  pda_follows_last R.I R.P R.F R.C pdaInitMap (pdaStep_init_iff R.I R.P R.F R.C)
    p q st hhead hlast hq

private theorem follows_pass_last {input : List Bool} (t : Option EvalStackSym) (b : Bool)
    (p : R.machine.RunPath input) (q : RelSeries ((R.P t b).runningStepRel input))
    (st : List EvalStackSym) (hhead : p.head = ⟨q.head.mapState (pdaPassMap t b), st⟩)
    {ws' : Fin R.k → List Bool} {e : List Bool} (hlast : q.last = wordsCfg input none ws' e)
    (hq : q.length < p.length + 1) :
    p ⟨q.length, hq⟩ = ⟨wordsCfg input (some .check0) ws' e, st⟩ :=
  pda_follows_last R.I R.P R.F R.C (pdaPassMap t b) (pdaStep_pass_iff R.I R.P R.F R.C t b)
    p q st hhead hlast hq

private theorem follows_finish_last {input : List Bool} (p : R.machine.RunPath input)
    (q : RelSeries (R.F.runningStepRel input)) (st : List EvalStackSym)
    (hhead : p.head = ⟨q.head.mapState pdaFinishMap, st⟩)
    {ws' : Fin R.k → List Bool} {e : List Bool} (hlast : q.last = wordsCfg input none ws' e)
    (hq : q.length < p.length + 1) :
    p ⟨q.length, hq⟩ = ⟨wordsCfg input none ws' e, st⟩ :=
  pda_follows_last R.I R.P R.F R.C pdaFinishMap (pdaStep_finish_iff R.I R.P R.F R.C)
    p q st hhead hlast hq

private theorem finish_inWindow {a : α} {s : σ} {st : List EvalStackSym} {fl : List Bool}
    (hr : M.Reachable (enc a) (start a) s st) (hfl : fl.length ≤ 2) {out : List Bool}
    (p : R.machine.RunPath (enc a))
    (hhead : p.head = ⟨wordsCfg (enc a) (some (.finish R.F.q₀)) (R.boundary s fl) out, st⟩) :
    ∀ c ∈ p, ∀ i, c.tapes.workTapePos i ∈ window (max (R.c * S a) 1) := by
  obtain ⟨t, ht⟩ := R.final_spec a s st hr fl hfl
  obtain ⟨ws', e, _, q, hqhead, hqlast, hwin⟩ := running_of_transforms ht out ⟨rfl, rfl⟩
  have hmap : p.head = ⟨q.head.mapState pdaFinishMap, st⟩ :=
    hhead.trans (by simp [hqhead, mapState_wordsCfg, pdaFinishMap])
  rintro _ ⟨n, rfl⟩ i
  by_cases hn : n.val ≤ q.length
  · rw [pda_follows_routine R.I R.P R.F R.C pdaFinishMap (pdaStep_finish_iff R.I R.P R.F R.C)
      p q st hmap n n.isLt (by omega)]
    exact mem_window_mono (le_max_left _ _) (hwin _ ⟨_, rfl⟩ i)
  · have hq : q.length < p.length + 1 := by omega
    have hfinal := R.follows_finish_last p q st hmap hqlast hq
    have hhalt : (p ⟨q.length, hq⟩).Halted := by rw [hfinal]; rfl
    have heq : p n = p ⟨q.length, hq⟩ :=
      AuxPDA.RunPath.last_eq_of_halted (p.take n) ⟨q.length, by simp only [RelSeries.take]; omega⟩
        (show ((p.take n) ⟨q.length, by simp only [RelSeries.take]; omega⟩).Halted from hhalt)
    simp [heq, hfinal, mem_window]

private theorem zero_inWindow {a : α} (p₀ : R.machine.RunPath (enc a))
    {q ws out st} (hz : p₀.length = 0)
    (hhead : p₀.head = ⟨wordsCfg (enc a) q ws out, st⟩) :
    ∀ c ∈ p₀, ∀ i, c.tapes.workTapePos i ∈ window (max (R.c * S a) 1) := by
  rintro _ ⟨j, rfl⟩ i
  have hj0 : j = 0 := Fin.ext (by omega)
  subst hj0
  rw [show p₀ 0 = p₀.head from rfl, hhead]
  simp [mem_window]

private theorem check0_cons_inWindow {a : α} (p₂ : R.machine.RunPath (enc a)) (s' : σ)
    (st : List EvalStackSym) (out : List Bool) (act : PdaNext) (b0 : Bool) (rest : List Bool)
    (hact : act ≠ .halt) (hfw : pdaFlagWord act = b0 :: rest) (hpop : act = .pop → st ≠ [])
    (hp₂head : p₂.head =
      ⟨wordsCfg (enc a) (some .check0) (R.boundary s' (pdaFlagWord act)) out, st⟩)
    (hcont : ∀ (h2 : 2 < p₂.length + 1),
      (p₂.drop ⟨2, h2⟩).head =
        ⟨wordsCfg (enc a) (some .choose) (R.boundary s' (pdaFlagWord act)) out,
          pdaApplyStack act st⟩ →
      ∀ c ∈ p₂.drop ⟨2, h2⟩, ∀ i, c.tapes.workTapePos i ∈ window (max (R.c * S a) 1)) :
    ∀ c ∈ p₂, ∀ i, c.tapes.workTapePos i ∈ window (max (R.c * S a) 1) := by
  by_cases hz : p₂.length = 0
  · exact R.zero_inWindow p₂ hz hp₂head
  have hst1 := (pdaStep_check0_cons_iff R.I R.P R.F R.C out st
    (by rw [R.boundary_flag, hfw]) _).mp (pda_step_zero R.I R.P R.F R.C hp₂head (by omega))
  have h01 : ∀ (j : Fin (p₂.length + 1)), j.val < 2 →
      ∀ i, (p₂ j).tapes.workTapePos i ∈ window (max (R.c * S a) 1) := by
    intro j hj i
    rcases (by omega : j.val = 0 ∨ j.val = 1) with h0 | h1'
    · have : j = 0 := Fin.ext h0
      subst this
      rw [show p₂ 0 = p₂.head from rfl, hp₂head]
      simp [mem_window]
    · have : j = ⟨1, by omega⟩ := Fin.ext h1'
      rw [this, hst1]
      simp only [shiftedCfg, wordsCfg, mem_window]
      by_cases hiC : i = R.C <;> simp [hiC]
  by_cases hlen1 : p₂.length = 1
  · rintro _ ⟨j, rfl⟩ i
    exact h01 j (by omega) i
  · have hst2 := (pdaStep_check1_iff R.I R.P R.F R.C out st hact (R.boundary_flag _ _)
      (by rw [R.boundary_flag, hfw]) hpop _).mp
      (pda_step_one R.I R.P R.F R.C (by omega) hst1)
    exact pda_inWindow_of_drop R.I R.P R.F R.C p₂ ⟨2, by omega⟩ h01
      (hcont (by omega) (by simpa using hst2))

private theorem choose_inWindow (a : α) (hvp : M.ValidPop (enc a) (start a)) :
    ∀ n, ∀ (p : R.machine.RunPath (enc a)), p.length = n →
      ∀ s st fl out, M.Reachable (enc a) (start a) s st → M.halted s = false → fl.length ≤ 2 →
        p.head = ⟨wordsCfg (enc a) (some .choose) (R.boundary s fl) out, st⟩ →
        ∀ c ∈ p, ∀ i, c.tapes.workTapePos i ∈ window (max (R.c * S a) 1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro p hlen s st fl out hr hlive hfl hhead
    by_cases hz : p.length = 0
    · exact R.zero_inWindow p hz hhead
    have h1 : 1 < p.length + 1 := by omega
    obtain ⟨b, hb⟩ := (pdaStep_choose_iff R.I R.P R.F R.C _ _ _ _).mp
      (pda_step_zero R.I R.P R.F R.C hhead (by omega))
    let p₁ := p.drop ⟨1, h1⟩
    obtain ⟨t, ht⟩ := R.pass_spec a s st hr hlive b fl hfl
    obtain ⟨ws', e, ⟨hws', he⟩, q, hqhead, hqlast, hwin⟩ :=
      running_of_transforms ht out ⟨rfl, rfl⟩
    have hmap : p₁.head = ⟨q.head.mapState (pdaPassMap st.head? b), st⟩ := by
      change p ⟨1, h1⟩ = _
      exact hb.trans (by simp [hqhead, mapState_wordsCfg, pdaPassMap])
    have hpre (j : ℕ) (hj : j < p.length + 1) (hj' : j ≤ q.length + 1) :
        ∀ i, (p ⟨j, hj⟩).tapes.workTapePos i ∈ window (max (R.c * S a) 1) := by
      cases j with
      | zero =>
        intro i
        change p.head.tapes.workTapePos i ∈ window _
        simp [hhead, mem_window]
      | succ j =>
        have heq := pda_follows_routine R.I R.P R.F R.C (pdaPassMap st.head? b)
          (pdaStep_pass_iff R.I R.P R.F R.C st.head? b) p₁ q st hmap j
          (by simp only [p₁, RelSeries.drop_length]; omega) (Nat.lt_of_succ_le hj')
        intro i
        change (p₁ ⟨j, by simp only [p₁, RelSeries.drop_length]; omega⟩).tapes.workTapePos i ∈
          window _
        rw [heq]
        exact mem_window_mono (le_max_left _ _) (hwin _ ⟨_, rfl⟩ i)
    by_cases hshort : p.length ≤ q.length + 1
    · rintro _ ⟨j, rfl⟩ i
      exact hpre j j.isLt (by omega) i
    have hcut : q.length + 1 < p.length + 1 := by omega
    have hcfg : p ⟨q.length + 1, hcut⟩ =
        ⟨wordsCfg (enc a) (some .check0) ws' (out ++ e), st⟩ :=
      R.follows_pass_last st.head? b p₁ q st hmap hqlast
        (by simp only [p₁, RelSeries.drop_length]; omega)
    let s' := M.next (s, (enc a)[M.query s]?, st.head?, b)
    have htail : ∀ c ∈ p.drop ⟨q.length + 1, hcut⟩,
        ∀ i, c.tapes.workTapePos i ∈ window (max (R.c * S a) 1) := by
      let p₂ := p.drop ⟨q.length + 1, hcut⟩
      change ∀ c ∈ p₂, ∀ i, c.tapes.workTapePos i ∈ window _
      have hp₂head : p₂.head = ⟨wordsCfg (enc a) (some .check0)
          (R.boundary s' (pdaFlagWord (M.pdaNext s'))) out, st⟩ := by
        simpa [p₂, hws', he] using hcfg
      have hr' : M.Reachable (enc a) (start a) s' (pdaApplyStack (M.pdaNext s') st) :=
        M.reachable_next hr hlive b
      by_cases hhalt' : M.pdaNext s' = .halt
      · by_cases hz2 : p₂.length = 0
        · exact R.zero_inWindow p₂ hz2 hp₂head
        have hst1 := (pdaStep_check0_nil_iff R.I R.P R.F R.C out st
          (by rw [R.boundary_flag, hhalt']; rfl) _).mp
          (pda_step_zero R.I R.P R.F R.C hp₂head (by omega))
        exact pda_inWindow_of_drop R.I R.P R.F R.C p₂ ⟨1, by omega⟩
          (fun j hj i => by
            have hj0 : j = 0 := Fin.ext (by simpa using hj)
            subst hj0
            rw [show p₂ 0 = p₂.head from rfl, hp₂head]
            simp [mem_window])
          (R.finish_inWindow (by simpa [hhalt', pdaApplyStack] using hr')
            (pdaFlagWord_length_le _) (p₂.drop ⟨1, by omega⟩) (by simpa [hhalt'] using hst1))
      · obtain ⟨b0, rest, hfw⟩ := pdaFlagWord_ne_nil hhalt'
        exact R.check0_cons_inWindow p₂ s' st out (M.pdaNext s') b0 rest hhalt' hfw
          (hvp s st hr hlive b) hp₂head fun h2 hhead2 =>
            ih (p₂.drop ⟨2, h2⟩).length (by simp only [p₂, RelSeries.drop_length]; omega) _ rfl
              s' (pdaApplyStack (M.pdaNext s') st) (pdaFlagWord (M.pdaNext s')) out
              hr' (by simp [PushdownQueryMachine.halted, hhalt'])
              (pdaFlagWord_length_le _) hhead2
    exact pda_inWindow_of_drop R.I R.P R.F R.C p ⟨q.length + 1, hcut⟩
      (fun j hj i => hpre j j.isLt (by dsimp at hj; omega) i) htail

private theorem runsInSpace (a : α) (hinit : M.pdaNext (start a) = .stay)
    (hvp : M.ValidPop (enc a) (start a)) :
    R.machine.RunsInSpace (enc a) (R.k * (2 * max (R.c * S a) 1 + 1)) := by
  intro p
  obtain ⟨tI, hI⟩ := R.initial_spec a
  obtain ⟨ws, e, ⟨rfl, rfl⟩, q, hqhead, hqlast, hwin⟩ := running_of_transforms hI [] ⟨rfl, rfl⟩
  have hmap : p.toRunPath.head = ⟨q.head.mapState pdaInitMap, []⟩ := by
    rw [p.head_eq, hqhead, mapState_wordsCfg]
    simp [AuxPDA.initCfg, AuxPDA.Cfg.init, pdaMachine, pdaInitMap, wordsCfg]
  have hpre (j : Fin (p.toRunPath.length + 1)) (hj : j.val ≤ q.length) :
      ∀ i, (p.toRunPath j).tapes.workTapePos i ∈ window (max (R.c * S a) 1) := fun i => by
    rw [pda_follows_routine R.I R.P R.F R.C pdaInitMap (pdaStep_init_iff R.I R.P R.F R.C)
      p.toRunPath q [] hmap j j.isLt (by omega)]
    exact mem_window_mono (le_max_left _ _) (hwin _ ⟨_, rfl⟩ i)
  refine pdaRunPath_space_le_of_inWindow R.I R.P R.F R.C ?_
  by_cases hq : q.length < p.toRunPath.length + 1
  · have hcfg := R.follows_init_last p.toRunPath q [] hmap hqlast hq
    refine pda_inWindow_of_drop R.I R.P R.F R.C p.toRunPath ⟨q.length, hq⟩
      (fun j hj => hpre j hj.le) ?_
    let p₁ := p.toRunPath.drop ⟨q.length, hq⟩
    exact R.check0_cons_inWindow p₁ (start a) [] [] .stay false [] (by decide) rfl
      (fun h => by cases h) (by simpa [p₁, hinit] using hcfg) fun h2 hhead2 =>
        R.choose_inWindow a hvp (p₁.drop ⟨2, h2⟩).length _ rfl (start a) [] [false] []
          (M.reachable_init _ _) (by simp [PushdownQueryMachine.halted, hinit]) (by decide)
          (by simpa [pdaFlagWord, pdaApplyStack] using hhead2)
  · rintro _ ⟨j, rfl⟩ i
    exact hpre j (by omega) i

/-- Uniform step bound for any deterministic routine (`I`, `P top b`, `F`) of `R` on an input of
length `n` and workspace bound `s`. -/
private noncomputable def stepBound (n s : ℕ) : ℕ :=
  letI := @Fintype.ofFinite R.SI R.finiteI
  letI := @Fintype.ofFinite R.SF R.finiteF
  letI : ∀ t b, Fintype (R.SP t b) := fun t b => @Fintype.ofFinite (R.SP t b) (R.finiteP t b)
  (n + 2) * max (storageBound Bool R.SI R.k (R.k * max s 1))
    (max (storageBound Bool R.SF R.k (R.k * max s 1))
      (Finset.univ.sup fun p : Option EvalStackSym × Bool =>
        storageBound Bool (R.SP p.1 p.2) R.k (R.k * max s 1)))

private theorem polyBounded_stepBound {cS : ℕ}
    (hS : ∀ a, S a ≤ cS * (Nat.log2 (enc a).length + 1)) :
    PolyBounded (fun a => (enc a).length) (fun a => R.stepBound (enc a).length (R.c * S a)) := by
  classical
  let := @Fintype.ofFinite R.SI R.finiteI
  let := @Fintype.ofFinite R.SF R.finiteF
  let : ∀ t b, Fintype (R.SP t b) := fun t b => @Fintype.ofFinite (R.SP t b) (R.finiteP t b)
  let Bmax := max (storageBoundBase Bool R.SI R.k)
    (max (storageBoundBase Bool R.SF R.k)
      (Finset.univ.sup fun p : Option EvalStackSym × Bool =>
        storageBoundBase Bool (R.SP p.1 p.2) R.k))
  let E := storageBoundExp Bool R.k * (R.k * (R.c * cS + 1))
  refine PolyBounded.of_forall_le (2 * Bmax * 2 ^ E) (E + 1) fun a => ?_
  have hlog : R.k * max (R.c * S a) 1 ≤ R.k * (R.c * cS + 1) * (Nat.log2 (enc a).length + 1) := by
    have hs := hS a
    have hL : 1 ≤ Nat.log2 (enc a).length + 1 := Nat.succ_pos _
    have hmax : max (R.c * S a) 1 ≤ (R.c * cS + 1) * (Nat.log2 (enc a).length + 1) := by
      apply max_le
      · calc R.c * S a ≤ R.c * (cS * (Nat.log2 (enc a).length + 1)) := Nat.mul_le_mul_left _ hs
          _ = (R.c * cS) * (Nat.log2 (enc a).length + 1) := by ring
          _ ≤ (R.c * cS + 1) * (Nat.log2 (enc a).length + 1) :=
              Nat.mul_le_mul_right _ (Nat.le_succ _)
      · nlinarith
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left R.k hmax
  have hpow : 2 ^ (storageBoundExp Bool R.k * (R.k * max (R.c * S a) 1)) ≤
      2 ^ E * ((enc a).length + 1) ^ E := by
    calc 2 ^ (storageBoundExp Bool R.k * (R.k * max (R.c * S a) 1))
        ≤ 2 ^ (storageBoundExp Bool R.k * (R.k * (R.c * cS + 1) * (Nat.log2 (enc a).length + 1))) :=
          Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hlog)
      _ = (2 ^ (Nat.log2 (enc a).length + 1)) ^ E := by
          rw [← pow_mul]; congr 1; dsimp only [E]; ring
      _ ≤ (2 * ((enc a).length + 1)) ^ E := Nat.pow_le_pow_left (Nat.two_pow_log2_succ_le _) E
      _ = 2 ^ E * ((enc a).length + 1) ^ E := mul_pow ..
  have hsb : max (storageBound Bool R.SI R.k (R.k * max (R.c * S a) 1))
      (max (storageBound Bool R.SF R.k (R.k * max (R.c * S a) 1))
        (Finset.univ.sup fun p : Option EvalStackSym × Bool =>
          storageBound Bool (R.SP p.1 p.2) R.k (R.k * max (R.c * S a) 1))) ≤
      Bmax * (2 ^ E * ((enc a).length + 1) ^ E) := by
    refine max_le ?_ (max_le ?_ (Finset.sup_le fun p _ => ?_))
    · exact (storageBound_le_base_mul_pow _).trans
        (Nat.mul_le_mul (le_max_left _ _) hpow)
    · exact (storageBound_le_base_mul_pow _).trans
        (Nat.mul_le_mul ((le_max_left _ _).trans (le_max_right _ _)) hpow)
    · exact (storageBound_le_base_mul_pow _).trans
        (Nat.mul_le_mul ((Finset.le_sup (f := fun p : Option EvalStackSym × Bool =>
          storageBoundBase Bool (R.SP p.1 p.2) R.k) (Finset.mem_univ p)).trans
          ((le_max_right _ _).trans (le_max_right _ _))) hpow)
  have hn2 : (enc a).length + 2 ≤ 2 * ((enc a).length + 1) := by omega
  calc R.stepBound (enc a).length (R.c * S a)
      ≤ 2 * ((enc a).length + 1) * (Bmax * (2 ^ E * ((enc a).length + 1) ^ E)) :=
        Nat.mul_le_mul hn2 hsb
    _ = 2 * Bmax * 2 ^ E * ((enc a).length + 1) ^ (E + 1) := by rw [pow_succ]; ring

private theorem finish_halts (a : α) {s : σ} {st : List EvalStackSym} {fl out : List Bool}
    (hr : M.Reachable (enc a) (start a) s st) (hfl : fl.length ≤ 2)
    (p : R.machine.RunPath (enc a))
    (hhead : p.head = ⟨wordsCfg (enc a) (some (.finish R.F.q₀)) (R.boundary s fl) out, st⟩)
    (hlen : R.stepBound (enc a).length (R.c * S a) ≤ p.length) : p.last.Halted := by
  let := @Fintype.ofFinite R.SI R.finiteI
  let := @Fintype.ofFinite R.SF R.finiteF
  let : ∀ t b, Fintype (R.SP t b) := fun t b => @Fintype.ofFinite (R.SP t b) (R.finiteP t b)
  obtain ⟨tF, htF⟩ := R.final_spec a s st hr fl hfl
  obtain ⟨ws', e, _, q, hqhead, hqlast, hwin⟩ := running_of_transforms htF out ⟨rfl, rfl⟩
  have hqle : q.length ≤ R.stepBound (enc a).length (R.c * S a) :=
    (runningPath_length_le_mul_storageBound q hqhead (by rw [hqlast]; rfl)
      (R.wordBound a s st fl hr hfl) hwin (by omega)).trans
      (Nat.mul_le_mul_left _ ((le_max_left _ _).trans (le_max_right _ _)))
  have hmap : p.head = ⟨q.head.mapState pdaFinishMap, st⟩ :=
    hhead.trans (by simp [hqhead, mapState_wordsCfg, pdaFinishMap])
  have heq := R.follows_finish_last p q st hmap hqlast (by omega)
  have hh : (p ⟨q.length, by omega⟩).Halted := by rw [heq]; rfl
  exact (AuxPDA.RunPath.last_eq_of_halted p ⟨q.length, by omega⟩ hh) ▸ hh

private theorem choose_halts (a : α) (hvp : M.ValidPop (enc a) (start a)) :
    ∀ rem, ∀ s st fl out,
      M.Reachable (enc a) (start a) s st → M.halted s = false → fl.length ≤ 2 →
      (∀ cs : List Bool, cs.length = rem → M.halted (M.replay (enc a) cs s st).1 = true) →
      ∀ p : R.machine.RunPath (enc a),
        p.head = ⟨wordsCfg (enc a) (some .choose) (R.boundary s fl) out, st⟩ →
        (rem + 1) * (R.stepBound (enc a).length (R.c * S a) + 3) +
          R.stepBound (enc a).length (R.c * S a) ≤ p.length → p.last.Halted := by
  let := @Fintype.ofFinite R.SI R.finiteI
  let := @Fintype.ofFinite R.SF R.finiteF
  let : ∀ t b, Fintype (R.SP t b) := fun t b => @Fintype.ofFinite (R.SP t b) (R.finiteP t b)
  set T := R.stepBound (enc a).length (R.c * S a)
  intro rem
  induction rem with
  | zero =>
    intro s st fl out _ hlive _ hrem
    have := hrem [] rfl
    rw [PushdownQueryMachine.replay_nil, hlive] at this
    exact absurd this (by decide)
  | succ rem ih =>
    intro s st fl out hr hlive hfl hrem p hhead hlen
    have hmul_rem : (rem + 1 + 1) * (T + 3) = (rem + 1) * (T + 3) + (T + 3) := by ring
    have h1 : 1 < p.length + 1 := by omega
    obtain ⟨b, hb⟩ := (pdaStep_choose_iff R.I R.P R.F R.C _ _ _ _).mp
      (pda_step_zero R.I R.P R.F R.C hhead (by omega))
    let p₁ := p.drop ⟨1, h1⟩
    obtain ⟨tP, htP⟩ := R.pass_spec a s st hr hlive b fl hfl
    obtain ⟨ws', e, ⟨hws', he⟩, q, hqhead, hqlast, hwin⟩ :=
      running_of_transforms htP out ⟨rfl, rfl⟩
    have hqle : q.length ≤ T := by
      have hsup := Finset.le_sup (f := fun pr : Option EvalStackSym × Bool =>
        storageBound Bool (R.SP pr.1 pr.2) R.k (R.k * max (R.c * S a) 1))
        (Finset.mem_univ (st.head?, b))
      exact (runningPath_length_le_mul_storageBound q hqhead (by rw [hqlast]; rfl)
        (R.wordBound a s st fl hr hfl) hwin (by omega)).trans
        (Nat.mul_le_mul_left _ (hsup.trans ((le_max_right _ _).trans (le_max_right _ _))))
    have hmap : p₁.head = ⟨q.head.mapState (pdaPassMap st.head? b), st⟩ := by
      change p ⟨1, h1⟩ = _
      exact hb.trans (by simp [hqhead, mapState_wordsCfg, pdaPassMap])
    have hcut : q.length + 1 < p.length + 1 := by omega
    have hcfg : p ⟨q.length + 1, hcut⟩ =
        ⟨wordsCfg (enc a) (some .check0) ws' (out ++ e), st⟩ :=
      R.follows_pass_last st.head? b p₁ q st hmap hqlast
        (by simp only [p₁, RelSeries.drop_length]; omega)
    let p₂ := p.drop ⟨q.length + 1, hcut⟩
    let s' := M.next (s, (enc a)[M.query s]?, st.head?, b)
    have hp₂head : p₂.head = ⟨wordsCfg (enc a) (some .check0)
        (R.boundary s' (pdaFlagWord (M.pdaNext s'))) out, st⟩ := by
      simpa [p₂, hws', he] using hcfg
    have hp₂len : (rem + 1) * (T + 3) + T + 2 ≤ p₂.length := by
      simp only [p₂, RelSeries.drop_length]
      omega
    have hp₂step0 := pda_step_zero R.I R.P R.F R.C hp₂head (by omega)
    have hstep_eq : M.step (enc a) s st b = (s', pdaApplyStack (M.pdaNext s') st) :=
      M.step_of_live hlive
    have hr' : M.Reachable (enc a) (start a) s' (pdaApplyStack (M.pdaNext s') st) :=
      M.reachable_next hr hlive b
    by_cases hhalt' : M.pdaNext s' = .halt
    · have hst1 := (pdaStep_check0_nil_iff R.I R.P R.F R.C out st
        (by rw [R.boundary_flag, hhalt']; rfl) _).mp hp₂step0
      have hlast := R.finish_halts a (by simpa [hhalt', pdaApplyStack] using hr')
        (pdaFlagWord_length_le _) (p₂.drop ⟨1, by omega⟩) (by simpa [hhalt'] using hst1)
        (by simp only [RelSeries.drop_length]; omega)
      simpa [p₂] using hlast
    · obtain ⟨b0, rest, hfw⟩ := pdaFlagWord_ne_nil hhalt'
      have hst1 := (pdaStep_check0_cons_iff R.I R.P R.F R.C out st
        (by rw [R.boundary_flag, hfw]) _).mp hp₂step0
      have hst2 := (pdaStep_check1_iff R.I R.P R.F R.C out st hhalt' (R.boundary_flag _ _)
        (by rw [R.boundary_flag, hfw]) (hvp s st hr hlive b) _).mp
        (pda_step_one R.I R.P R.F R.C (by omega) hst1)
      have hrem' : ∀ cs : List Bool, cs.length = rem →
          M.halted (M.replay (enc a) cs s' (pdaApplyStack (M.pdaNext s') st)).1 = true := by
        intro cs hcs
        simpa only [PushdownQueryMachine.replay_cons, hstep_eq] using hrem (b :: cs) (by simp [hcs])
      have hlast := ih s' (pdaApplyStack (M.pdaNext s') st) (pdaFlagWord (M.pdaNext s')) out
        hr' (by simp [PushdownQueryMachine.halted, hhalt']) (pdaFlagWord_length_le _) hrem'
        (p₂.drop ⟨2, by omega⟩) (by simpa using hst2) (by simp only [RelSeries.drop_length]; omega)
      simpa [p₂] using hlast

/-- Explicit all-branches polynomial native clock from an abstract all-branches clock `T_abs`. -/
private theorem runsInTime (a : α) (hinit : M.pdaNext (start a) = .stay)
    (hvp : M.ValidPop (enc a) (start a)) {T_abs : ℕ}
    (hhalt : M.HaltsWithin (enc a) (start a) T_abs) :
    R.machine.RunsInTime (enc a)
      (R.stepBound (enc a).length (R.c * S a) + 2 +
        (T_abs + 1) * (R.stepBound (enc a).length (R.c * S a) + 3) +
        R.stepBound (enc a).length (R.c * S a)) := by
  let := @Fintype.ofFinite R.SI R.finiteI
  let := @Fintype.ofFinite R.SF R.finiteF
  let : ∀ t b, Fintype (R.SP t b) := fun t b => @Fintype.ofFinite (R.SP t b) (R.finiteP t b)
  set T := R.stepBound (enc a).length (R.c * S a)
  intro p hp
  obtain ⟨tI, hI⟩ := R.initial_spec a
  obtain ⟨ws, e, ⟨rfl, rfl⟩, q, hqhead, hqlast, hwin⟩ := running_of_transforms hI [] ⟨rfl, rfl⟩
  have hqle : q.length ≤ T :=
    (runningPath_length_le_mul_storageBound (W := 0) q hqhead (by rw [hqlast]; rfl)
      (fun _ => le_rfl) hwin (max_le_max_left _ (Nat.zero_le 1))).trans
      (Nat.mul_le_mul_left _ (le_max_left _ _))
  have hmap : p.toRunPath.head = ⟨q.head.mapState pdaInitMap, []⟩ := by
    rw [p.head_eq, hqhead, mapState_wordsCfg]
    simp [AuxPDA.initCfg, AuxPDA.Cfg.init, pdaMachine, pdaInitMap, wordsCfg]
  have hplen : T + 2 + (T_abs + 1) * (T + 3) + T ≤ p.toRunPath.length := hp
  have hcfg := R.follows_init_last p.toRunPath q [] hmap hqlast (by omega)
  let p₁ := p.toRunPath.drop ⟨q.length, by omega⟩
  have hp₁len : 2 + (T_abs + 1) * (T + 3) + T ≤ p₁.length := by
    simp only [p₁, RelSeries.drop_length]
    omega
  have hp₁head : p₁.head = ⟨wordsCfg (enc a) (some .check0)
      (R.boundary (start a) [false]) [], []⟩ := by
    simpa [p₁, hinit, pdaFlagWord] using hcfg
  have hst1 := (pdaStep_check0_cons_iff R.I R.P R.F R.C [] []
    (by rw [R.boundary_flag]) _).mp (pda_step_zero R.I R.P R.F R.C hp₁head (by omega))
  have hst2 := (pdaStep_check1_iff (act := .stay) R.I R.P R.F R.C [] [] (by decide)
    (by rw [R.boundary_flag]; rfl) (R.boundary_flag _ _) (fun h => by cases h) _).mp
    (pda_step_one R.I R.P R.F R.C (by omega) hst1)
  have hlast := R.choose_halts a hvp T_abs (start a) [] [false] [] (M.reachable_init _ _)
    (by simp [PushdownQueryMachine.halted, hinit]) (by decide) hhalt (p₁.drop ⟨2, by omega⟩)
    (by simpa [pdaApplyStack] using hst2) (by
      simp only [RelSeries.drop_length]
      dsimp only [T] at hp₁len
      omega)
  simpa [p₁] using hlast

private theorem finish_output (a : α) {s : σ} {st : List EvalStackSym} {fl out : List Bool}
    (hr : M.Reachable (enc a) (start a) s st) (hfl : fl.length ≤ 2)
    (p : R.machine.RunPath (enc a))
    (hhead : p.head = ⟨wordsCfg (enc a) (some (.finish R.F.q₀)) (R.boundary s fl) out, st⟩)
    (hhalt : p.last.Halted) : p.last.tapes.output = out ++ [M.accept s] := by
  obtain ⟨tF, htF⟩ := R.final_spec a s st hr fl hfl
  obtain ⟨ws', e, he, q, hqhead, hqlast, _⟩ := running_of_transforms htF out ⟨rfl, rfl⟩
  have hmap : p.head = ⟨q.head.mapState pdaFinishMap, st⟩ :=
    hhead.trans (by simp [hqhead, mapState_wordsCfg, pdaFinishMap])
  by_cases hshort : p.length < q.length
  · have h := pda_follows_routine R.I R.P R.F R.C pdaFinishMap
      (pdaStep_finish_iff R.I R.P R.F R.C) p q st hmap p.length (Nat.lt_succ_self _) (by omega)
    change p.last = ⟨(q ⟨p.length, by omega⟩).mapState pdaFinishMap, st⟩ at h
    have hh : (q ⟨p.length, by omega⟩).Halted := by
      have hst : p.last.tapes.state = none := hhalt
      rw [h] at hst
      exact Option.map_eq_none_iff.mp hst
    exact absurd hh (q.step ⟨p.length, hshort⟩).1
  · have hq : q.length < p.length + 1 := by omega
    have heq := R.follows_finish_last p q st hmap hqlast hq
    rw [AuxPDA.RunPath.last_eq_of_halted p _ (by rw [heq]; rfl), heq, he]
    rfl

private theorem pos_of_some {a : α} (p₂ : R.machine.RunPath (enc a)) {q ws out st}
    (hh : p₂.head = ⟨wordsCfg (enc a) (some q) ws out, st⟩) (hlt : p₂.last.Halted) :
    0 < p₂.length :=
  RelSeries.length_pos_of_nontrivial
    ⟨_, p₂.head_mem, _, p₂.last_mem, fun h => by rw [← h, hh] at hlt; cases hlt⟩

private theorem gt_one_of_shifted {a : α} (p₂ : R.machine.RunPath (enc a)) {ws out b0 st}
    (hpos : 0 < p₂.length) (hlt : p₂.last.Halted)
    (h1 : p₂ ⟨1, by omega⟩ = ⟨shiftedCfg R.C ws out b0, st⟩) : 1 < p₂.length := by
  by_contra hle
  have hlen1 : p₂.length = 1 := by omega
  have : p₂.last = p₂ ⟨1, by omega⟩ := congrArg p₂ (Fin.ext hlen1)
  rw [this, h1] at hlt
  cases hlt

private theorem choose_sound (a : α) (hvp : M.ValidPop (enc a) (start a)) :
    ∀ n, ∀ (p : R.machine.RunPath (enc a)), p.length = n →
      ∀ s st fl out, M.Reachable (enc a) (start a) s st → M.halted s = false → fl.length ≤ 2 →
        p.head = ⟨wordsCfg (enc a) (some .choose) (R.boundary s fl) out, st⟩ →
        p.last.Halted →
        ∃ cs : List Bool,
          M.halted (M.replay (enc a) cs s st).1 = true ∧
          p.last.tapes.output = out ++ [M.accept (M.replay (enc a) cs s st).1] := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro p hlen s st fl out hr hlive hfl hhead hhalt
    have hpos := R.pos_of_some p hhead hhalt
    obtain ⟨b, hb⟩ := (pdaStep_choose_iff R.I R.P R.F R.C _ _ _ _).mp
      (pda_step_zero R.I R.P R.F R.C hhead hpos)
    let p₁ := p.drop ⟨1, by omega⟩
    obtain ⟨tP, htP⟩ := R.pass_spec a s st hr hlive b fl hfl
    obtain ⟨ws', e, ⟨hws', he⟩, q, hqhead, hqlast, _⟩ := running_of_transforms htP out ⟨rfl, rfl⟩
    have hmap : p₁.head = ⟨q.head.mapState (pdaPassMap st.head? b), st⟩ := by
      change p ⟨1, by omega⟩ = _
      exact hb.trans (by simp [hqhead, mapState_wordsCfg, pdaPassMap])
    have hlong : q.length + 1 < p.length := by
      by_contra hshort
      have hq : p₁.length < q.length + 1 := by
        simp only [p₁, RelSeries.drop_length]
        omega
      have h := pda_follows_routine R.I R.P R.F R.C (pdaPassMap st.head? b)
        (pdaStep_pass_iff R.I R.P R.F R.C st.head? b) p₁ q st hmap p₁.length
        (Nat.lt_succ_self _) hq
      change p₁.last = ⟨(q ⟨p₁.length, hq⟩).mapState (pdaPassMap st.head? b), st⟩ at h
      have hh : p₁.last.Halted := by simpa [p₁] using hhalt
      rw [h] at hh
      cases hst : (q ⟨p₁.length, hq⟩).state <;>
        simp [AuxPDA.Cfg.Halted, Turing.Cfg.Halted, Cfg.mapState, pdaPassMap, hst] at hh
    have hcfg : p ⟨q.length + 1, by omega⟩ =
        ⟨wordsCfg (enc a) (some .check0) ws' (out ++ e), st⟩ :=
      R.follows_pass_last st.head? b p₁ q st hmap hqlast
        (by simp only [p₁, RelSeries.drop_length]; omega)
    let p₂ := p.drop ⟨q.length + 1, by omega⟩
    let s' := M.next (s, (enc a)[M.query s]?, st.head?, b)
    have hp₂head : p₂.head = ⟨wordsCfg (enc a) (some .check0)
        (R.boundary s' (pdaFlagWord (M.pdaNext s'))) out, st⟩ := by
      simpa [p₂, hws', he] using hcfg
    have hp₂halt : p₂.last.Halted := by simpa [p₂] using hhalt
    have hp₂pos := R.pos_of_some p₂ hp₂head hp₂halt
    have hp₂step0 := pda_step_zero R.I R.P R.F R.C hp₂head hp₂pos
    have hstep_eq : M.step (enc a) s st b = (s', pdaApplyStack (M.pdaNext s') st) :=
      M.step_of_live hlive
    have hr' : M.Reachable (enc a) (start a) s' (pdaApplyStack (M.pdaNext s') st) :=
      M.reachable_next hr hlive b
    by_cases hhalt' : M.pdaNext s' = .halt
    · have hst1 := (pdaStep_check0_nil_iff R.I R.P R.F R.C out st
        (by rw [R.boundary_flag, hhalt']; rfl) _).mp hp₂step0
      have hout := R.finish_output a (by simpa [hhalt', pdaApplyStack] using hr')
        (pdaFlagWord_length_le _) (p₂.drop ⟨1, by omega⟩) (by simpa [hhalt'] using hst1)
        (by simpa using hp₂halt)
      refine ⟨[b], ?_, ?_⟩
      · simp [PushdownQueryMachine.replay_cons, PushdownQueryMachine.replay_nil, hstep_eq,
          PushdownQueryMachine.halted, hhalt']
      · simpa [p₂, PushdownQueryMachine.replay_cons, PushdownQueryMachine.replay_nil,
          hstep_eq] using hout
    · obtain ⟨b0, rest, hfw⟩ := pdaFlagWord_ne_nil hhalt'
      have hst1 := (pdaStep_check0_cons_iff R.I R.P R.F R.C out st
        (by rw [R.boundary_flag, hfw]) _).mp hp₂step0
      have hp₂gt1 := R.gt_one_of_shifted p₂ hp₂pos hp₂halt hst1
      have hst2 := (pdaStep_check1_iff R.I R.P R.F R.C out st hhalt'
        (R.boundary_flag _ _) (by rw [R.boundary_flag, hfw]) (hvp s st hr hlive b) _).mp
        (pda_step_one R.I R.P R.F R.C hp₂gt1 hst1)
      obtain ⟨cs, hhcs, houtcs⟩ := ih (p₂.drop ⟨2, by omega⟩).length
        (by simp only [p₂, RelSeries.drop_length]; omega) _ rfl
        s' (pdaApplyStack (M.pdaNext s') st) (pdaFlagWord (M.pdaNext s')) out
        hr' (by simp [PushdownQueryMachine.halted, hhalt']) (pdaFlagWord_length_le _)
        (by simpa using hst2) (by simpa using hp₂halt)
      exact ⟨b :: cs, by simpa [PushdownQueryMachine.replay_cons, hstep_eq] using hhcs,
        by simpa [p₂, PushdownQueryMachine.replay_cons, hstep_eq] using houtcs⟩

private theorem choose_complete (a : α) (hvp : M.ValidPop (enc a) (start a)) :
    ∀ cs : List Bool, ∀ s st fl,
      M.Reachable (enc a) (start a) s st → M.halted s = false → fl.length ≤ 2 →
      M.halted (M.replay (enc a) cs s st).1 = true →
      ∃ p : R.machine.RunPath (enc a),
        p.head = ⟨wordsCfg (enc a) (some .choose) (R.boundary s fl) [], st⟩ ∧
        p.last.Halted ∧ p.last.tapes.output = [M.accept (M.replay (enc a) cs s st).1] := by
  intro cs
  induction cs with
  | nil =>
    intro s st fl _ hlive _ hh
    rw [PushdownQueryMachine.replay_nil, hlive] at hh
    exact absurd hh (by decide)
  | cons b cs ih =>
    intro s st fl hr hlive hfl hh
    obtain ⟨tP, htP⟩ := R.pass_spec a s st hr hlive b fl hfl
    obtain ⟨ws', e, ⟨hws', he⟩, q₀, hqhead, hqlast, _, _⟩ := htP _ _ [] ⟨rfl, rfl⟩
    obtain ⟨q, hhead', hlast', _, _⟩ := q₀.exists_running (by rw [hqlast]; rfl)
    obtain ⟨pPass, hpPhead, hpPlast⟩ := pda_lift_routine R.I R.P R.F R.C
      (pdaPassMap st.head? b)
      (fun c hc => (pdaStep_pass_iff R.I R.P R.F R.C st.head? b c hc st _).mpr rfl) q
    have hch : R.machine.Step ⟨wordsCfg (enc a) (some .choose) (R.boundary s fl) [], st⟩
        ⟨wordsCfg (enc a) (some (.pass st.head? b (R.P st.head? b).q₀)) (R.boundary s fl) [],
          st⟩ :=
      (pdaStep_choose_iff R.I R.P R.F R.C _ _ _ _).mpr ⟨b, rfl⟩
    let pCh : R.machine.RunPath (enc a) :=
      (RelSeries.singleton (R.machine.stepRel (enc a))
        ⟨wordsCfg (enc a) (some .choose) (R.boundary s fl) [], st⟩).snoc _ hch
    have hjoin1 : pCh.last = pPass.head := by
      rw [show pCh.last = _ from RelSeries.last_snoc _ _ _, hpPhead, hhead', hqhead,
        mapState_wordsCfg]
      rfl
    let pStep := pCh.smash pPass hjoin1
    have hpStep_head : pStep.head =
        ⟨wordsCfg (enc a) (some .choose) (R.boundary s fl) [], st⟩ :=
      (RelSeries.head_smash hjoin1).trans
        (RelSeries.head_snoc (RelSeries.singleton _ _) _ hch)
    let s' := M.next (s, (enc a)[M.query s]?, st.head?, b)
    have hpStep_last : pStep.last = ⟨wordsCfg (enc a) (some .check0)
        (R.boundary s' (pdaFlagWord (M.pdaNext s'))) [], st⟩ := by
      rw [RelSeries.last_smash, hpPlast, hlast', hqlast]
      simp [pdaPassMap, hws', he, s']
    have hstep_eq : M.step (enc a) s st b = (s', pdaApplyStack (M.pdaNext s') st) :=
      M.step_of_live hlive
    have hr' : M.Reachable (enc a) (start a) s' (pdaApplyStack (M.pdaNext s') st) :=
      M.reachable_next hr hlive b
    by_cases hhalt' : M.pdaNext s' = .halt
    · have hchk : R.machine.Step pStep.last ⟨wordsCfg (enc a) (some (.finish R.F.q₀))
          (R.boundary s' (pdaFlagWord (M.pdaNext s'))) [], st⟩ := by
        rw [hpStep_last]
        exact (pdaStep_check0_nil_iff R.I R.P R.F R.C [] st
          (by rw [R.boundary_flag, hhalt']; rfl) _).mpr rfl
      obtain ⟨tF, htF⟩ := R.final_spec a s' st
        (by simpa [hhalt', pdaApplyStack] using hr') _ (pdaFlagWord_length_le _)
      obtain ⟨wsF, eF, heF, qF₀, hqFhead, hqFlast, _, _⟩ := htF _ _ [] ⟨rfl, rfl⟩
      obtain ⟨qF, hFhead', hFlast', _, _⟩ := qF₀.exists_running (by rw [hqFlast]; rfl)
      obtain ⟨pFin, hpFhead, hpFlast⟩ := pda_lift_routine R.I R.P R.F R.C pdaFinishMap
        (fun c hc => (pdaStep_finish_iff R.I R.P R.F R.C c hc st _).mpr rfl) qF
      have hjoin2 : (pStep.snoc _ hchk).last = pFin.head := by
        rw [RelSeries.last_snoc, hpFhead, hFhead', hqFhead, mapState_wordsCfg]
        rfl
      refine ⟨(pStep.snoc _ hchk).smash pFin hjoin2, ?_, ?_, ?_⟩
      · rw [RelSeries.head_smash, RelSeries.head_snoc, hpStep_head]
      · rw [RelSeries.last_smash, hpFlast, hFlast', hqFlast]
        simp [AuxPDA.Cfg.Halted, Cfg.mapState, pdaFinishMap]
      · have hrep : M.replay (enc a) (b :: cs) s st = (s', st) := by
          rw [PushdownQueryMachine.replay_cons, hstep_eq, hhalt', pdaApplyStack,
            M.replay_of_halted _ (by simp [PushdownQueryMachine.halted, hhalt'])]
        rw [RelSeries.last_smash, hpFlast, hFlast', hqFlast, hrep]
        simp [pdaFinishMap, heF]
    · obtain ⟨b0, rest, hfw⟩ := pdaFlagWord_ne_nil hhalt'
      have hchk0 : R.machine.Step pStep.last
          ⟨shiftedCfg R.C (R.boundary s' (pdaFlagWord (M.pdaNext s'))) [] b0, st⟩ := by
        rw [hpStep_last]
        exact (pdaStep_check0_cons_iff R.I R.P R.F R.C [] st
          (by rw [R.boundary_flag, hfw]) _).mpr rfl
      have hchk1 : R.machine.Step (pStep.snoc _ hchk0).last
          ⟨wordsCfg (enc a) (some .choose) (R.boundary s' (pdaFlagWord (M.pdaNext s'))) [],
            pdaApplyStack (M.pdaNext s') st⟩ := by
        rw [RelSeries.last_snoc]
        exact (pdaStep_check1_iff R.I R.P R.F R.C [] st hhalt' (R.boundary_flag _ _)
          (by rw [R.boundary_flag, hfw]) (hvp s st hr hlive b) _).mpr rfl
      obtain ⟨pRest, hpRhead, hpRhalt, hpRout⟩ := ih s' (pdaApplyStack (M.pdaNext s') st)
        (pdaFlagWord (M.pdaNext s')) hr' (by simp [PushdownQueryMachine.halted, hhalt'])
        (pdaFlagWord_length_le _) (by simpa [PushdownQueryMachine.replay_cons, hstep_eq] using hh)
      let pPre := (pStep.snoc _ hchk0).snoc _ hchk1
      have hjoinR : pPre.last = pRest.head := by rw [RelSeries.last_snoc, hpRhead]
      refine ⟨pPre.smash pRest hjoinR, ?_, ?_, ?_⟩
      · rw [RelSeries.head_smash, RelSeries.head_snoc, RelSeries.head_snoc, hpStep_head]
      · rw [RelSeries.last_smash]
        exact hpRhalt
      · rw [RelSeries.last_smash]
        simpa [PushdownQueryMachine.replay_cons, hstep_eq] using hpRout

/-- Exact acceptance equivalence between the compiled native `AuxPDA` and the abstract
`PushdownQueryMachine`. -/
private theorem accepts_iff (a : α) (hinit : M.pdaNext (start a) = .stay)
    (hvp : M.ValidPop (enc a) (start a)) :
    R.machine.Accepts (enc a) ↔ M.Accepts (enc a) (start a) := by
  constructor
  · rintro ⟨p, hhalt, hout⟩
    obtain ⟨tI, hI⟩ := R.initial_spec a
    obtain ⟨ws, e, ⟨rfl, rfl⟩, q, hqhead, hqlast, _⟩ := running_of_transforms hI [] ⟨rfl, rfl⟩
    have hmap : p.toRunPath.head = ⟨q.head.mapState pdaInitMap, []⟩ := by
      rw [p.head_eq, hqhead, mapState_wordsCfg]
      simp [AuxPDA.initCfg, AuxPDA.Cfg.init, pdaMachine, pdaInitMap, wordsCfg]
    have hlong : q.length < p.toRunPath.length := by
      by_contra hshort
      have h := pda_follows_routine R.I R.P R.F R.C pdaInitMap (pdaStep_init_iff R.I R.P R.F R.C)
        p.toRunPath q [] hmap p.toRunPath.length (Nat.lt_succ_self _) (by omega)
      change p.last = ⟨(q ⟨p.toRunPath.length, by omega⟩).mapState pdaInitMap, []⟩ at h
      rw [h] at hhalt
      cases hst : (q ⟨p.toRunPath.length, by omega⟩).state <;>
        simp [AuxPDA.Cfg.Halted, Turing.Cfg.Halted, Cfg.mapState, pdaInitMap, hst] at hhalt
    have hcfg := R.follows_init_last p.toRunPath q [] hmap hqlast (by omega)
    let p₁ := p.toRunPath.drop ⟨q.length, by omega⟩
    have hp₁head : p₁.head = ⟨wordsCfg (enc a) (some .check0)
        (R.boundary (start a) [false]) [], []⟩ := by
      simpa [p₁, hinit, pdaFlagWord] using hcfg
    have hp₁halt : p₁.last.Halted := by simpa [p₁] using hhalt
    have hp₁pos := R.pos_of_some p₁ hp₁head hp₁halt
    have hst1 := (pdaStep_check0_cons_iff R.I R.P R.F R.C [] []
      (by rw [R.boundary_flag]) _).mp (pda_step_zero R.I R.P R.F R.C hp₁head hp₁pos)
    have hp₁gt1 := R.gt_one_of_shifted p₁ hp₁pos hp₁halt hst1
    have hst2 := (pdaStep_check1_iff (act := .stay) R.I R.P R.F R.C [] [] (by decide)
      (by rw [R.boundary_flag]; rfl) (R.boundary_flag _ _) (fun h => by cases h) _).mp
      (pda_step_one R.I R.P R.F R.C hp₁gt1 hst1)
    obtain ⟨cs, hhcs, houtcs⟩ := R.choose_sound a hvp (p₁.drop ⟨2, by omega⟩).length _ rfl
      (start a) [] [false] [] (M.reachable_init _ _)
      (by simp [PushdownQueryMachine.halted, hinit]) (by decide)
      (by simpa [pdaApplyStack] using hst2) (by simpa using hp₁halt)
    have hlast_out : p.last.tapes.output = [M.accept (M.replay (enc a) cs (start a) []).1] := by
      simpa [p₁] using houtcs
    rw [hout] at hlast_out
    exact ⟨cs, hhcs, (List.cons.inj hlast_out).1.symm⟩
  · rintro ⟨cs, hhcs, hacc⟩
    obtain ⟨tI, hI⟩ := R.initial_spec a
    obtain ⟨wsI, eI, ⟨rfl, rfl⟩, qI₀, hqIhead, hqIlast, _, _⟩ := hI _ _ [] ⟨rfl, rfl⟩
    obtain ⟨qI, hIhead', hIlast', _, _⟩ := qI₀.exists_running (by rw [hqIlast]; rfl)
    obtain ⟨pInit, hpIhead, hpIlast⟩ := pda_lift_routine R.I R.P R.F R.C pdaInitMap
      (fun c hc => (pdaStep_init_iff R.I R.P R.F R.C c hc [] _).mpr rfl) qI
    have hpIlast' : pInit.last = ⟨wordsCfg (enc a) (some .check0)
        (R.boundary (start a) [false]) [], []⟩ := by
      simpa [hIlast', hqIlast, pdaInitMap, hinit, pdaFlagWord] using hpIlast
    have hchk0 : R.machine.Step pInit.last
        ⟨shiftedCfg R.C (R.boundary (start a) [false]) [] false, []⟩ := by
      rw [hpIlast']
      exact (pdaStep_check0_cons_iff R.I R.P R.F R.C [] [] (by rw [R.boundary_flag]) _).mpr rfl
    have hchk1 : R.machine.Step (pInit.snoc _ hchk0).last
        ⟨wordsCfg (enc a) (some .choose) (R.boundary (start a) [false]) [], []⟩ := by
      rw [RelSeries.last_snoc]
      exact (pdaStep_check1_iff (act := .stay) R.I R.P R.F R.C [] [] (by decide)
        (by rw [R.boundary_flag]; rfl) (R.boundary_flag _ _) (fun h => by cases h) _).mpr rfl
    obtain ⟨pRest, hpRhead, hpRhalt, hpRout⟩ := R.choose_complete a hvp cs (start a) [] [false]
      (M.reachable_init _ _) (by simp [PushdownQueryMachine.halted, hinit]) (by decide) hhcs
    let pPre := (pInit.snoc _ hchk0).snoc _ hchk1
    have hjoinR : pPre.last = pRest.head := by rw [RelSeries.last_snoc, hpRhead]
    refine ⟨⟨pPre.smash pRest hjoinR, ?_⟩, ?_, ?_⟩
    · rw [RelSeries.head_smash, RelSeries.head_snoc, RelSeries.head_snoc, hpIhead, hIhead',
        hqIhead, mapState_wordsCfg]
      simp [AuxPDA.initCfg, AuxPDA.Cfg.init, pdaMachine, pdaInitMap, wordsCfg]
    · rw [RelSeries.last_smash]
      exact hpRhalt
    · rw [RelSeries.last_smash]
      simpa [hacc] using hpRout

end PdaRoutines

end NativePda

/-- Compile a `PushdownQueryMachine` with linear-space callbacks and a logspace start state into
concrete native `PdaRoutines` via `PushdownPassCompiler`. -/
private theorem exists_pdaRoutines {α σ : Type} {enc : α ↪ List Bool} {encS : σ ↪ List Bool}
    (M : PushdownQueryMachine σ)
    (hquery : ComputableInSpaceWithOutput M.query encS encNat fun s => (encS s).length)
    (hnext : ∀ (top : Option EvalStackSym) (b : Bool),
      ComputableInSpaceWithOutput (fun p : σ × Option Bool => M.next (p.1, p.2, top, b))
        (encProd encS (encOption encBool)) encS
        fun p => (encProd encS (encOption encBool) p).length)
    (hpdaNext : ComputableInSpaceWithOutput M.pdaNext encS encPdaNext fun s => (encS s).length)
    (haccept : ComputableInSpaceWithOutput M.accept encS encBool fun s => (encS s).length)
    (start : α → σ) (S : α → ℕ) (hlog : ∀ a, Nat.log2 (enc a).length + 1 ≤ S a)
    (hstart : ComputableInSpaceWithOutput start enc encS S)
    (hsize : ∃ c, ∀ a s st, M.Reachable (enc a) (start a) s st → (encS s).length ≤ c * S a) :
    Nonempty (PdaRoutines M start enc S) := by
  classical
  obtain ⟨cS, hS⟩ := hsize
  have hhalted : ComputableInSpaceWithOutput M.halted encS encBool fun s => (encS s).length := by
    space [PushdownQueryMachine.halted]
  have hflag : ComputableInSpaceWithOutput (fun p : PassState σ => pdaFlagWord (M.pdaNext p.state))
      (encPass encS) encBits fun p => (encPass encS p).length := by
    space
  let spec : Turing.QueryMachine.PassMachineSpec (Option EvalStackSym × Bool) enc encS start S := {
    qm₀ := M.toQM none false
    qm := fun p => M.toQM p.1 p.2
    nextState := fun a s p => M.next (s, (enc a)[M.query s]?, p.1, p.2)
    flagWord := fun s => pdaFlagWord (M.pdaNext s)
    acc := M.accept
    flagBound := 2
    hflagBound := by decide
    hflag_len := fun s => pdaFlagWord_length_le (M.pdaNext s)
    hqm₀_finish := fun _ => rfl
    hend := fun a s p hlive => by
      have hlive' : M.halted s = false := by simpa [PushdownQueryMachine.toQM] using hlive
      rw [QueryMachine.Simulation.streamState_passNext_length]
      simp [QueryMachine.Simulation.passEnd, QueryMachine.read, PushdownQueryMachine.toQM, hlive']
    hpassNext := QueryMachine.Simulation.passNext_inSpace (M' := M.toQM none false) hquery
    hpassEnd := fun p =>
      QueryMachine.Simulation.passEnd_inSpace (M' := M.toQM p.1 p.2) (hnext p.1 p.2) hhalted
    hflag
    hpassFinish := QueryMachine.Simulation.passFinish_inSpace (M' := M.toQM none false)
      (haccept.of_enc_eq fun _ => rfl)
    hstart }
  obtain ⟨C⟩ := Turing.QueryMachine.compile_pushdownPassTMs spec hlog cS
  let : Finite C.SI := C.finiteI
  let : ∀ p, Finite (C.SP p) := C.finiteP
  let : Finite C.SF := C.finiteF
  let B (s : σ) (fl : List Bool) :=
    passTapes C.V C.C (delimit (encPass encS (⟨s, 0, none⟩ : PassState σ))) fl
  exact ⟨{
    k := C.k, SI := C.SI, SP := fun t b => C.SP (t, b), SF := C.SF
    finiteI := inferInstance
    finiteP := fun t b => inferInstance
    finiteF := inferInstance
    I := C.I, P := fun t b => C.P (t, b), F := C.F, C := C.C
    boundary := B
    boundary_flag := fun s fl => by simp [B, passTapes]
    c := C.c
    wordBound := fun a s st fl hr hfl j => C.wordBound (hS a s st hr) fl hfl j
    initial_spec := fun a => C.initial_spec a (hS a (start a) [] (M.reachable_init _ _))
    pass_spec := fun a s st hr hlive b fl hfl =>
      C.pass_spec a s (st.head?, b) (hS a s st hr) (hS a _ _ (M.reachable_next hr hlive b))
        hlive fl hfl
    final_spec := fun a s st hr fl hfl => C.final_spec a s (hS a s st hr) fl hfl }⟩

/-! #### Recomputing a logspace-produced input for a `PushdownQueryMachine` -/

private structure RecomputePdaState (σ : Type) where
  inner : σ
  cfg : SCfg
  count : ℕ
  found : Bool
  pending : PdaNext

private enc_structure eRecomputePda (σ : Type) (encS : σ ↪ List Bool) : RecomputePdaState σ where
  inner : encS, cfg : eCfg, count : encNat, found : encBool, pending : encPdaNext

private def recomputePdaStart {σ : Type} (M : PushdownQueryMachine σ) (d : Desc) (s : σ) :
    RecomputePdaState σ :=
  ⟨s, Universal.init d, M.query s + 1, false, M.pdaNext s⟩

private def RecomputePdaState.answer {σ : Type} (s : RecomputePdaState σ) : Option Bool :=
  if s.count = 0 then some s.found else none

private def recomputePdaNext {σ : Type} (M : PushdownQueryMachine σ) (d : Desc)
    (p : RecomputePdaState σ × Option Bool × Option EvalStackSym × Bool) :
    RecomputePdaState σ :=
  let ⟨s, read, top, choice⟩ := p
  if s.cfg.state.isSome then
    let stepRes := stepWith d s.cfg (nuSym s.cfg.inputPos read)
    let ticked := NondeterministicQueryMachine.tickOpt (s.count, s.found) stepRes.2
    ⟨s.inner, stepRes.1, ticked.1, ticked.2, .stay⟩
  else
    recomputePdaStart M d (M.next (s.inner, s.answer, top, choice))

private def recomputePda {σ : Type} (M : PushdownQueryMachine σ) (d : Desc) :
    PushdownQueryMachine (RecomputePdaState σ) where
  init := recomputePdaStart M d M.init
  query s := s.cfg.inputPos - 1
  next := recomputePdaNext M d
  pdaNext s := s.pending
  accept s := M.accept s.inner

private def recomputePdaAt {σ : Type} (M : PushdownQueryMachine σ) (d : Desc) (x : List Bool)
    (m : σ) (r : ℕ) : RecomputePdaState σ :=
  let em := NondeterministicQueryMachine.emitted d x r
  let tk := em.foldl NondeterministicQueryMachine.tick (M.query m + 1, false)
  ⟨m, Universal.run d (x.map eBit) r, tk.1, tk.2, if r = 0 then M.pdaNext m else .stay⟩

private theorem recomputePdaAt_answer {σ : Type} (M : PushdownQueryMachine σ) (d : Desc)
    {x y : List Bool} {u : ℕ}
    (hy : NondeterministicQueryMachine.emitted d x u = y.map eBit) (m : σ) :
    (recomputePdaAt M d x m u).answer = y[M.query m]? := by
  simp only [RecomputePdaState.answer, recomputePdaAt, hy]
  unfold NondeterministicQueryMachine.tick
  rw [List.foldl_countdown (fun n => decide (n ≠ 0)) _ _ _ 0]
  simp only [show 0 < M.query m + 1 by omega, true_and, List.length_map, Nat.add_sub_cancel]
  by_cases hq : M.query m < y.length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hq]
    simp only [show M.query m + 1 - y.length = 0 by omega,
      show M.query m + 1 ≤ y.length by omega, ↓reduceIte, Option.map_some, Option.getD_some]
    cases y[M.query m] <;> rfl
  · rw [List.getElem?_eq_none (by omega)]
    simp only [show M.query m + 1 - y.length ≠ 0 by omega, ↓reduceIte]

private theorem recomputePda_eval_step {σ : Type} (M : PushdownQueryMachine σ) (d : Desc)
    {x y : List Bool} {u : ℕ}
    (hhalt : ∀ r, (Universal.run d (x.map eBit) r).state = none ↔ u ≤ r)
    (hy : NondeterministicQueryMachine.emitted d x u = y.map eBit) :
    (∀ m st r, M.halted m = false → r < u → ∀ b,
      (recomputePda M d).step x (recomputePdaAt M d x m r) st b =
        (recomputePdaAt M d x m (r + 1), st)) ∧
    (∀ m st, M.halted m = false → ∀ b,
      (recomputePda M d).step x (recomputePdaAt M d x m u) st b =
        let r' := M.step y m st b
        (recomputePdaAt M d x r'.1 0, r'.2)) := by
  have hnu : ∀ cfg : SCfg,
      nuSym cfg.inputPos x[cfg.inputPos - 1]? = inputSymbol (x.map eBit) cfg.inputPos := by
    intro cfg
    simp only [nuSym, inputSymbol]
    split_ifs with h
    · rfl
    · rw [← List.map_drop, List.head?_map, List.head?_drop]
  have htick : ∀ (p : ℕ × Bool) (o : Option ℕ),
      o.toList.foldl NondeterministicQueryMachine.tick p =
        NondeterministicQueryMachine.tickOpt p o := fun p o => by cases o <;> rfl
  constructor
  · intro m st r hm hr b
    have hlive : (recomputePda M d).halted (recomputePdaAt M d x m r) = false := by
      unfold PushdownQueryMachine.halted recomputePda recomputePdaAt
      split_ifs with h0
      · exact hm
      · rfl
    have hrun : (Universal.run d (x.map eBit) r).state.isSome = true := by
      rw [Option.isSome_iff_ne_none, ne_eq, hhalt]
      omega
    rw [PushdownQueryMachine.step, hlive]
    simp only [Bool.false_eq_true, ↓reduceIte, recomputePda, recomputePdaNext, recomputePdaAt,
      hrun, hnu, ← step_eq_stepWith, pdaApplyStack]
    refine Prod.ext ?_ rfl
    simp only [Universal.run_succ, NondeterministicQueryMachine.emitted,
      List.range_succ, List.map_append, List.flatten_append, List.foldl_append, List.map_cons,
      List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil, htick,
      Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
  · intro m st hm b
    have hlive : (recomputePda M d).halted (recomputePdaAt M d x m u) = false := by
      unfold PushdownQueryMachine.halted recomputePda recomputePdaAt
      split_ifs with h0
      · exact hm
      · rfl
    have hrun : (recomputePdaAt M d x m u).cfg.state.isSome = false := by
      change (Universal.run d (x.map eBit) u).state.isSome = false
      rw [Bool.eq_false_iff, ne_eq, Option.isSome_iff_ne_none, not_not, hhalt]
    rw [PushdownQueryMachine.step, hlive, PushdownQueryMachine.step, hm]
    simp only [Bool.false_eq_true, ↓reduceIte, recomputePda, recomputePdaNext, hrun,
      recomputePdaAt_answer M d hy m]
    simp only [recomputePdaStart, recomputePdaAt, NondeterministicQueryMachine.emitted,
      List.range_zero, List.map_nil, List.flatten_nil, List.foldl_nil, ↓reduceIte, Universal.run]
    rfl

private theorem recomputePda_replay_inv {σ : Type} (M : PushdownQueryMachine σ) (d : Desc)
    {x y : List Bool} {u : ℕ} (s0 : σ)
    (hhalt : ∀ r, (Universal.run d (x.map eBit) r).state = none ↔ u ≤ r)
    (hy : NondeterministicQueryMachine.emitted d x u = y.map eBit) :
    ∀ (cs' cs : List Bool) (r : ℕ), r ≤ u →
      (M.halted (M.replay y cs s0 []).1 = true → r = 0) →
      let base := M.replay y cs s0 []
      ∃ cs₂ r₂, r₂ ≤ u ∧
        (M.halted (M.replay y cs₂ s0 []).1 = true → r₂ = 0) ∧
        (M.halted (M.replay y cs₂ s0 []).1 = true ∨
          r₂ + (u + 1) * cs₂.length = r + (u + 1) * cs.length + cs'.length) ∧
        (recomputePda M d).replay x cs' (recomputePdaAt M d x base.1 r) base.2 =
          let nxt := M.replay y cs₂ s0 []
          (recomputePdaAt M d x nxt.1 r₂, nxt.2) := by
  intro cs'
  induction cs' with
  | nil =>
    intro cs r hr hr0
    exact ⟨cs, r, hr, hr0, Or.inr (by simp), rfl⟩
  | cons b cs' ih =>
    intro cs r hr hr0
    dsimp only
    set base := M.replay y cs s0 []
    cases hm : M.halted base.1
    · rcases Nat.lt_or_ge r u with hlt | hge
      · obtain ⟨cs₂, r₂, hr₂, hr₂0, hstep, heq⟩ := ih cs (r + 1) (by omega)
          (fun h => by rw [hm] at h; cases h)
        refine ⟨cs₂, r₂, hr₂, hr₂0, hstep.imp_right fun h => ?_, ?_⟩
        · simp only [List.length_cons] at h ⊢
          omega
        · rw [PushdownQueryMachine.replay_cons,
            (recomputePda_eval_step M d hhalt hy).1 base.1 base.2 r hm hlt b]
          exact heq
      · obtain rfl : r = u := by omega
        have hrep1 : M.replay y (cs ++ [b]) s0 [] = M.step y base.1 base.2 b := by
          rw [M.replay_append]
          rfl
        obtain ⟨cs₂, r₂, hr₂, hr₂0, hstep, heq⟩ := ih (cs ++ [b]) 0 (Nat.zero_le _) (fun _ => rfl)
        refine ⟨cs₂, r₂, hr₂, hr₂0, hstep.imp_right fun h => ?_, ?_⟩
        · simp only [List.length_append, List.length_cons, List.length_nil] at h ⊢
          nlinarith
        · rw [PushdownQueryMachine.replay_cons,
            (recomputePda_eval_step M d hhalt hy).2 base.1 base.2 hm b]
          simpa [hrep1] using heq
    · have hr_zero : r = 0 := hr0 hm
      subst hr_zero
      have hhalt_rec : (recomputePda M d).halted (recomputePdaAt M d x base.1 0) = true := by
        simpa only [PushdownQueryMachine.halted, recomputePda, recomputePdaAt, ↓reduceIte] using hm
      refine ⟨cs, 0, Nat.zero_le _, fun _ => rfl, Or.inl hm, ?_⟩
      exact (recomputePda M d).replay_of_halted x hhalt_rec _ _

private theorem recomputePda_replay_block {σ : Type} (M : PushdownQueryMachine σ) (d : Desc)
    {x y : List Bool} {u : ℕ}
    (hhalt : ∀ r, (Universal.run d (x.map eBit) r).state = none ↔ u ≤ r)
    (hy : NondeterministicQueryMachine.emitted d x u = y.map eBit)
    (bs : List Bool) (m : σ) (st : List EvalStackSym) :
    (recomputePda M d).replay x (bs.flatMap fun c => List.replicate u false ++ [c])
      (recomputePdaAt M d x m 0) st =
    let nxt := M.replay y bs m st
    (recomputePdaAt M d x nxt.1 0, nxt.2) := by
  induction bs generalizing m st with
  | nil => rfl
  | cons c bs ih =>
    rw [List.flatMap_cons, (recomputePda M d).replay_append]
    cases hm : M.halted m
    · have hpre : ∀ i ≤ u, (recomputePda M d).replay x (List.replicate i false)
          (recomputePdaAt M d x m 0) st = (recomputePdaAt M d x m i, st) := by
        intro i
        induction i with
        | zero => intro _; rfl
        | succ i ihi =>
          intro hi
          rw [List.replicate_succ', (recomputePda M d).replay_append, ihi (by omega)]
          exact (recomputePda_eval_step M d hhalt hy).1 m st i hm (by omega) false
      rw [(recomputePda M d).replay_append, hpre u le_rfl]
      have hlast := (recomputePda_eval_step M d hhalt hy).2 m st hm c
      rw [PushdownQueryMachine.replay_cons, PushdownQueryMachine.replay_nil, hlast]
      exact ih _ _
    · have hhalt_rec : (recomputePda M d).halted (recomputePdaAt M d x m 0) = true := by
        simpa only [PushdownQueryMachine.halted, recomputePda, recomputePdaAt, ↓reduceIte] using hm
      rw [(recomputePda M d).replay_of_halted x hhalt_rec,
        (recomputePda M d).replay_of_halted x hhalt_rec, M.replay_of_halted _ hm]

private theorem recomputePda_next_inSpace {σ : Type} {encS : σ ↪ List Bool}
    (M : PushdownQueryMachine σ) (d : Desc)
    (hquery : ComputableInSpaceWithOutput M.query encS encNat fun s => (encS s).length)
    (hnext : ∀ (top : Option EvalStackSym) (b : Bool),
      ComputableInSpaceWithOutput (fun p : σ × Option Bool => M.next (p.1, p.2, top, b))
        (encProd encS (encOption encBool)) encS
        fun p => (encProd encS (encOption encBool) p).length)
    (hpdaNext : ComputableInSpaceWithOutput M.pdaNext encS encPdaNext fun s => (encS s).length)
    (top : Option EvalStackSym) (b : Bool) :
    ComputableInSpaceWithOutput (fun p : RecomputePdaState σ × Option Bool =>
        (recomputePda M d).next (p.1, p.2, top, b))
      (encProd (eRecomputePda σ encS) (encOption encBool)) (eRecomputePda σ encS)
      fun p => (encProd (eRecomputePda σ encS) (encOption encBool) p).length := by
  have hp := fst (eRecomputePda σ encS) (encOption encBool)
  have hinner := eRecomputePda_inner_budget σ encS hp
  have hcfg := eRecomputePda_cfg_budget σ encS hp
  have hcount := eRecomputePda_count_budget σ encS hp
  have hfound := eRecomputePda_found_budget σ encS hp
  have hans : ComputableInSpaceWithOutput (fun q : RecomputePdaState σ × Option Bool => q.1.answer)
      (encProd (eRecomputePda σ encS) (encOption encBool)) (encOption encBool)
      (fun q => (encProd (eRecomputePda σ encS) (encOption encBool) q).length) := by
    space [RecomputePdaState.answer]
  have hm := budget_comp_linear (hnext top b) (budget_prod hinner hans)
  have hstep := budget_comp_linear (of_inO stepWith_inO)
    (budget_prod (budget_prod (budget_const d) hcfg)
      (nuSym_budget (eCfg_inputPos_budget hcfg) (snd (eRecomputePda σ encS) (encOption encBool))))
  have hnz : ComputableInSpaceWithOutput (fun q : RecomputePdaState σ × Option Bool =>
      decide ((stepWith d q.1.cfg (nuSym q.1.cfg.inputPos q.2)).2 ≠ some 0)) _ encBool _ :=
    (budget_boolNot (budget_comp_linear (of_inO (ComputableInOWithOutput.eq eSym))
      (budget_prod hstep.snd' (budget_const (some 0))))).of_enc_eq fun _ => by simp
  have htick : ComputableInSpaceWithOutput (fun q : RecomputePdaState σ × Option Bool =>
      NondeterministicQueryMachine.tickOpt (q.1.count, q.1.found)
        (stepWith d q.1.cfg (nuSym q.1.cfg.inputPos q.2)).2)
      _ (encProd encNat encBool) _ :=
    (budget_ite (budget_optionIsSome hstep.snd')
      (budget_prod (budget_natPred hcount) (budget_ite (budget_natEq hcount (budget_const 1))
        hnz hfound)) (budget_prod hcount hfound)).of_enc_eq fun q => by
      cases (stepWith d q.1.cfg (nuSym q.1.cfg.inputPos q.2)).2 <;>
        simp [NondeterministicQueryMachine.tickOpt, NondeterministicQueryMachine.tick]
  have hbr1 := eRecomputePda_mk_budget σ encS hinner hstep.fst' htick.fst' htick.snd'
    (budget_const (encB := encPdaNext) .stay)
  have hbr2 := eRecomputePda_mk_budget σ encS hm (budget_const (Universal.init d))
    (budget_natSucc (budget_comp_linear hquery hm)) (budget_const false)
    (budget_comp_linear hpdaNext hm)
  exact (budget_ite (budget_optionIsSome (eCfg_state_budget hcfg)) hbr1 hbr2).of_enc_eq
    fun _ => rfl

private theorem recomputePda_size_le {σ : Type} {encS : σ ↪ List Bool}
    (M : PushdownQueryMachine σ) (d : Desc) {y : List Bool → List Bool} {u : List Bool → ℕ}
    (start : List Bool → σ) {cf cS cq : ℕ}
    (hhalt_d : ∀ x r, (Universal.run d (x.map eBit) r).state = none ↔ u x ≤ r)
    (hy : ∀ x, NondeterministicQueryMachine.emitted d x (u x) = (y x).map eBit)
    (hcfg_le : ∀ x r, r ≤ u x →
      (eCfg (Universal.run d (x.map eBit) r)).length ≤
        (12 * descLen d + 40) *
          (cf * (Nat.log2 x.length + 1) + (encNat (x.length + 1)).length + 1))
    (hS : ∀ x s st, M.Reachable (y x) (start x) s st →
      (encS s).length ≤ cS * (Nat.log2 x.length + 1))
    (hcq : ∀ s, (encNat (M.query s)).length ≤ cq * ((encS s).length + 1)) :
    ∃ cR, ∀ x rs st,
      (recomputePda M d).Reachable x (recomputePdaStart M d (start x)) rs st →
      (eRecomputePda σ encS rs).length ≤ cR * (Nat.log2 x.length + 1) := by
  set K := 12 * descLen d + 40
  refine ⟨2 * cS + 2 * K * (cf + 3) + 2 * cq * (cS + 1) + 24, fun x rs st ⟨cs', hcs'⟩ => ?_⟩
  obtain ⟨cs, r, hr, -, -, heq⟩ :=
    recomputePda_replay_inv M d (start x) (hhalt_d x) (hy x) cs' [] 0 (Nat.zero_le _) (fun _ => rfl)
  rw [M.replay_nil] at heq
  rw [show recomputePdaStart M d (start x) = recomputePdaAt M d x (start x) 0 from rfl,
    heq] at hcs'
  have hrs : rs = recomputePdaAt M d x (M.replay (y x) cs (start x) []).1 r :=
    (Prod.mk.inj hcs').1.symm
  rw [hrs]
  set nxt := M.replay (y x) cs (start x) []
  have hm := hS x nxt.1 nxt.2 ⟨cs, rfl⟩
  have hc_le : ((NondeterministicQueryMachine.emitted d x r).foldl
      NondeterministicQueryMachine.tick (M.query nxt.1 + 1, false)).1 ≤ M.query nxt.1 + 1 := by
    unfold NondeterministicQueryMachine.tick
    rw [List.foldl_countdown (fun n => decide (n ≠ 0)) _ _ _ 0]
    omega
  have hcfg := hcfg_le x r hr
  have hq := hcq nxt.1
  have hq1 : (encNat (M.query nxt.1 + 1)).length ≤ (encNat (M.query nxt.1)).length + 1 :=
    length_encNat_add_le _ 1
  have hn : (encNat (x.length + 1)).length ≤ Nat.log2 x.length + 2 :=
    length_encNat_le_log2_add_two le_rfl
  have hpend : (encPdaNext (if r = 0 then M.pdaNext nxt.1 else .stay)).length ≤ 3 := by
    have : ∀ a : PdaNext, (encPdaNext a).length ≤ 3 := by
      rintro (_ | _ | _ | (_ | _ | _ | _)) <;> decide
    exact this _
  have hL : 1 ≤ Nat.log2 x.length + 1 := Nat.succ_pos _
  have h1 : cf * (Nat.log2 x.length + 1) + (encNat (x.length + 1)).length + 1 ≤
      (cf + 3) * (Nat.log2 x.length + 1) := by nlinarith
  have h2 : (eCfg (Universal.run d (x.map eBit) r)).length ≤
      K * ((cf + 3) * (Nat.log2 x.length + 1)) := hcfg.trans (Nat.mul_le_mul_left K h1)
  have h3 : cq * ((encS nxt.1).length + 1) ≤ cq * (cS * (Nat.log2 x.length + 1) +
      (Nat.log2 x.length + 1)) := Nat.mul_le_mul_left cq (by omega)
  have hlen_rec : (eRecomputePda σ encS (recomputePdaAt M d x nxt.1 r)).length ≤
      2 * (encS nxt.1).length + 2 * (eCfg (Universal.run d (x.map eBit) r)).length +
        2 * (encNat (M.query nxt.1 + 1)).length + 12 := by
    have hcnt_len := length_encNat_mono hc_le
    enc_len [eRecomputePda_apply, eRecomputePdaFields, recomputePdaAt]
  nlinarith

private theorem recomputePda_validPop {σ : Type} (M : PushdownQueryMachine σ) (d : Desc)
    {x y : List Bool} {u : ℕ} (s0 : σ)
    (hhalt_d : ∀ r, (Universal.run d (x.map eBit) r).state = none ↔ u ≤ r)
    (hy : NondeterministicQueryMachine.emitted d x u = y.map eBit)
    (hvp : M.ValidPop y s0) :
    (recomputePda M d).ValidPop x (recomputePdaStart M d s0) := by
  intro rs st ⟨cs', hcs'⟩ hlive b hpop
  obtain ⟨cs, r, hr, hr0, -, heq⟩ :=
    recomputePda_replay_inv M d s0 hhalt_d hy cs' [] 0 (Nat.zero_le _) (fun _ => rfl)
  rw [M.replay_nil] at heq
  rw [show recomputePdaStart M d s0 = recomputePdaAt M d x s0 0 from rfl, heq] at hcs'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hcs'
  set nxt := M.replay y cs s0 []
  by_cases hlt : r < u
  · have hrun : (recomputePdaAt M d x nxt.1 r).cfg.state.isSome = true := by
      change (Universal.run d (x.map eBit) r).state.isSome = true
      rw [Option.isSome_iff_ne_none, ne_eq, hhalt_d]
      omega
    simp [recomputePda, recomputePdaNext, hrun] at hpop
  · have hreq : r = u := by omega
    rw [hreq] at hlive hr0 hpop
    have hrun : (recomputePdaAt M d x nxt.1 u).cfg.state.isSome = false := by
      change (Universal.run d (x.map eBit) u).state.isSome = false
      rw [Bool.eq_false_iff, ne_eq, Option.isSome_iff_ne_none, not_not, hhalt_d]
    have hmn : M.halted nxt.1 = false := by
      cases hm : M.halted nxt.1
      · rfl
      · exfalso
        have h0 : u = 0 := hr0 hm
        rw [h0] at hlive
        simp only [PushdownQueryMachine.halted, recomputePda, recomputePdaAt, ↓reduceIte] at hlive
        exact Bool.false_ne_true (hlive.symm.trans hm)
    simp only [recomputePda, recomputePdaNext, hrun, Bool.false_eq_true, ↓reduceIte,
      recomputePdaStart, recomputePdaAt_answer M d hy nxt.1] at hpop
    exact hvp nxt.1 nxt.2 ⟨cs, rfl⟩ hmn b hpop

private theorem recomputePda_accepts_iff {σ : Type} (M : PushdownQueryMachine σ) (d : Desc)
    {x y : List Bool} {u : ℕ} (s0 : σ)
    (hhalt_d : ∀ r, (Universal.run d (x.map eBit) r).state = none ↔ u ≤ r)
    (hy : NondeterministicQueryMachine.emitted d x u = y.map eBit) :
    (recomputePda M d).Accepts x (recomputePdaStart M d s0) ↔ M.Accepts y s0 := by
  constructor
  · rintro ⟨cs', hh, ha⟩
    obtain ⟨cs, r, -, -, -, heq⟩ := recomputePda_replay_inv M d s0 hhalt_d hy
      cs' [] 0 (Nat.zero_le _) (fun _ => rfl)
    rw [M.replay_nil] at heq
    rw [show recomputePdaStart M d s0 = recomputePdaAt M d x s0 0 from rfl, heq] at hh ha
    dsimp only at hh ha
    have hmh : M.halted (M.replay y cs s0 []).1 = true := by
      unfold PushdownQueryMachine.halted recomputePda recomputePdaAt at hh
      by_cases h0 : r = 0
      · simp only [h0, ↓reduceIte] at hh
        exact hh
      · simp only [h0, ↓reduceIte] at hh
        exact absurd hh (by decide)
    exact ⟨cs, hmh, ha⟩
  · rintro ⟨cs, hh, ha⟩
    refine ⟨cs.flatMap fun c => List.replicate u false ++ [c], ?_, ?_⟩
    · rw [show recomputePdaStart M d s0 = recomputePdaAt M d x s0 0 from rfl,
        recomputePda_replay_block M d hhalt_d hy]
      simpa only [PushdownQueryMachine.halted, recomputePda, recomputePdaAt, ↓reduceIte] using hh
    · rw [show recomputePdaStart M d s0 = recomputePdaAt M d x s0 0 from rfl,
        recomputePda_replay_block M d hhalt_d hy]
      exact ha

/-- **End-to-end `PushdownQueryMachine` + logspace input recomputation → `LogCFL`**: if `f` is
computable in logspace and `M` decides a predicate on `encB (f x)` in logarithmic state size and
polynomial all-branches abstract time (never underflowing the stack), then the pulled-back language
belongs to `LogCFL encBits`. -/
private theorem mem_LogCFL_of_pushdownQueryMachine_recompute {β σ : Type}
    {encB : β ↪ List Bool} {encS : σ ↪ List Bool}
    (M : PushdownQueryMachine σ)
    (hquery : ComputableInSpaceWithOutput M.query encS encNat fun s => (encS s).length)
    (hnext : ∀ (top : Option EvalStackSym) (b : Bool),
      ComputableInSpaceWithOutput (fun p : σ × Option Bool => M.next (p.1, p.2, top, b))
        (encProd encS (encOption encBool)) encS
        fun p => (encProd encS (encOption encBool) p).length)
    (hpdaNext : ComputableInSpaceWithOutput M.pdaNext encS encPdaNext fun s => (encS s).length)
    (haccept : ComputableInSpaceWithOutput M.accept encS encBool fun s => (encS s).length)
    {f : List Bool → β} (hf : ComputableInLogSpace f encBits encB)
    (start : List Bool → σ)
    (hstart : ComputableInSpaceWithOutput start encBits encS fun x => Nat.log2 x.length + 1)
    (hinit : ∀ x, M.pdaNext (start x) = .stay)
    (hvp : ∀ x, M.ValidPop (encB (f x)) (start x))
    (hsize : ∃ c, ∀ x s st, M.Reachable (encB (f x)) (start x) s st →
      (encS s).length ≤ c * (Nat.log2 x.length + 1))
    {T_abs : List Bool → ℕ} (hpolyT : PolyBounded List.length T_abs)
    (hhalt_abs : ∀ x, M.HaltsWithin (encB (f x)) (start x) (T_abs x)) :
    {x : List Bool | M.Accepts (encB (f x)) (start x)} ∈ LogCFL encBits := by
  classical
  obtain ⟨t, cf, kf, Sf, hfinSf, tm, htm⟩ := hf
  let := Fintype.ofFinite Sf
  obtain ⟨ef, hef⟩ := Countable.exists_injective_nat Sf
  set d := desc ⟨ef, hef⟩ eBit tm
  choose u hu_le hu using fun x => exists_haltsAt_of_runsInTime (htm x).2.1
  have hhalt_d (x : List Bool) := run_desc_halted ⟨ef, hef⟩ tm x (hu x)
  have hy (x : List Bool) :
      NondeterministicQueryMachine.emitted d x (u x) = (encB (f x)).map eBit :=
    (congrArg Prod.fst (simulate_eq d _ (u x))).symm.trans
      (simulate_desc_output ⟨ef, hef⟩ tm x (htm x).1 (hu x))
  obtain ⟨d_u, hd_u⟩ :=
    MultiTapeNTM.exists_runsInTime_polynomial_of_runsInSpace_log tm.toMultiTapeNTM cf
  have hu_poly (x : List Bool) : u x ≤ polyClock d_u x.length := by
    have hrt : tm.toMultiTapeNTM.RunsInTime x (polyClock d_u x.length) :=
      hd_u (htm x).2.2 (htm x).2.1
    by_contra hgt
    have hrun := (hu x).not_halted (show polyClock d_u x.length < u x by omega)
    let p : tm.toMultiTapeNTM.ComputationPath x :=
      ⟨⟨polyClock d_u x.length, fun i => tm.runFrom (tm.initCfg x) i.val,
        fun i => by simp [MultiTapeTM.step_iff, MultiTapeTM.runFrom_succ]⟩, rfl⟩
    exact hrun (hrt p (by simp [p, MultiTapeNTM.ComputationPath.time, MultiTapeNTM.RunPath.time]))
  obtain ⟨cS, hS⟩ := hsize
  obtain ⟨cq, hcq⟩ := hquery.length_le
  have hrec_size := recomputePda_size_le M d start hhalt_d hy
    (fun x r hr => (length_eCfg_le_cfgSpace d _ hr).trans
      (cfgSpace_desc_le ⟨ef, hef⟩ tm x (htm x).2.2 (u x))) hS hcq
  obtain ⟨R⟩ := exists_pdaRoutines (recomputePda M d)
    (by space [recomputePda])
    (recomputePda_next_inSpace M d hquery hnext hpdaNext)
    (by space [recomputePda])
    (by space [recomputePda])
    (fun x => recomputePdaStart M d (start x)) (fun x => Nat.log2 x.length + 1) (fun _ => le_rfl)
    (by space [recomputePdaStart]) hrec_size
  have hrec_vp (x : List Bool) := recomputePda_validPop M d (start x) (hhalt_d x) (hy x) (hvp x)
  have hrec_halts (x : List Bool) :
      (recomputePda M d).HaltsWithin x (recomputePdaStart M d (start x))
        ((polyClock d_u x.length + 1) * T_abs x) := by
    intro cs' hlen'
    obtain ⟨cs, r, hr, hr0, hcnt, heq⟩ := recomputePda_replay_inv M d (start x) (hhalt_d x) (hy x)
      cs' [] 0 (Nat.zero_le _) (fun _ => rfl)
    rw [M.replay_nil] at heq
    rw [show recomputePdaStart M d (start x) = recomputePdaAt M d x (start x) 0 from rfl, heq]
    have hmh : M.halted (M.replay (encB (f x)) cs (start x) []).1 = true := by
      rcases hcnt with hh | hstep
      · exact hh
      · have hle : T_abs x ≤ cs.length := by
          have hu1 := hu_poly x
          simp only [List.length_nil, Nat.mul_zero, Nat.zero_add] at hstep
          nlinarith
        have htake : cs = cs.take (T_abs x) ++ cs.drop (T_abs x) := (List.take_append_drop _ _).symm
        have hhT := hhalt_abs x (cs.take (T_abs x)) (List.length_take_of_le hle)
        rw [htake, M.replay_append, M.replay_of_halted _ hhT]
        exact hhT
    rw [hr0 hmh]
    simpa only [PushdownQueryMachine.halted, recomputePda, recomputePdaAt, ↓reduceIte] using hmh
  have hrec_acc (x : List Bool) :=
    recomputePda_accepts_iff M d (start x) (hhalt_d x) (hy x)
  have hpolyStep := R.polyBounded_stepBound (cS := 1) fun _ => by simp
  have hpolyClock : PolyBounded (fun x : List Bool => x.length) (fun x => polyClock d_u x.length) :=
    PolyBounded.of_forall_le (2 * 2 ^ d_u) d_u fun _ => by
      simp only [polyClock, mul_pow]
      rw [← mul_assoc]
  have hpolyTotal := ((hpolyStep.add (.const 2)).add
    ((((hpolyClock.add (.const 1)).mul hpolyT).add (.const 1)).mul
      (hpolyStep.add (.const 3)))).add hpolyStep
  refine ⟨R.k, EvalStackSym, PdaState R.SI R.SP R.SF, inferInstance,
    @instFinitePdaState R.SI R.SF R.SP R.finiteI R.finiteP R.finiteF, R.machine,
    R.k * (2 * (R.c + 1) + 1), _, hpolyTotal, fun x => ?_⟩
  refine ⟨(R.runsInSpace x (hinit x) (hrec_vp x)).mono ?_,
    R.runsInTime x (hinit x) (hrec_vp x) (hrec_halts x),
    (hrec_acc x).symm.trans (R.accepts_iff x (hinit x) (hrec_vp x)).symm⟩
  have hL : 1 ≤ Nat.log2 x.length + 1 := Nat.succ_pos _
  have hmax : max (R.c * (Nat.log2 x.length + 1)) 1 ≤ (R.c + 1) * (Nat.log2 x.length + 1) := by
    apply max_le <;> nlinarith
  have h2 : 2 * max (R.c * (Nat.log2 x.length + 1)) 1 + 1 ≤
      (2 * (R.c + 1) + 1) * (Nat.log2 x.length + 1) := by nlinarith
  calc R.k * (2 * max (R.c * (Nat.log2 x.length + 1)) 1 + 1)
      ≤ R.k * ((2 * (R.c + 1) + 1) * (Nat.log2 x.length + 1)) := Nat.mul_le_mul_left _ h2
    _ = R.k * (2 * (R.c + 1) + 1) * (Nat.log2 x.length + 1) := by ring

end PushdownCompiler

/-! ### 4. Proof-tree `AuxPDA` evaluator and `L`-uniform `SAC¹ ⊆ LogCFL` -/

section SacEval

/-! #### 4.1. State record, transition table, and linear-space certificates -/

private structure SacEvalState where
  phase : ℕ
  n : ℕ
  pos : ℕ
  base : ℕ
  cnt : ℕ
  acc : ℕ
  pow2 : ℕ
  curWire : ℕ
  remDepth : ℕ
  pushWire : ℕ
  pushDepth : ℕ
  pending : PdaNext
  accFlag : Bool

private enc_structure eSacEval : SacEvalState where
  phase : encNat, n : encNat, pos : encNat, base : encNat, cnt : encNat,
  acc : encNat, pow2 : encNat, curWire : encNat, remDepth : encNat,
  pushWire : encNat, pushDepth : encNat, pending : encPdaNext, accFlag : encBool

private def sacGateBit (n base q : ℕ) : ℕ :=
  4 * n + 2 + 2 * base + 4 * q + 3

private def sacHalt (s : SacEvalState) (acc : Bool) : SacEvalState :=
  { s with pending := .halt, accFlag := acc }

private def sacPop (s : SacEvalState) : SacEvalState :=
  ⟨13, s.n, 0, 0, 0, 0, 1, 0, 0, 0, 0, .stay, false⟩

private def sacPhaseQuery : ℕ → SacEvalState → ℕ
  | 0, s => 4 * s.n + 2 + 2 * s.pos
  | 1, s => s.pos
  | 2, s => s.pos
  | 3, s => 2 * s.curWire + 1
  | 4, s => 4 * s.n + 2 + 2 * s.pos + 1
  | 5, s => sacGateBit s.n s.base s.pos
  | 6, s => sacGateBit s.n s.base s.pos
  | 7, s => sacGateBit s.n s.base s.pos
  | 8, s => 2 * s.curWire + 1
  | 10, s => sacGateBit s.n s.base s.pos
  | _, _ => 0

private def sacEvalQuery (s : SacEvalState) : ℕ :=
  sacPhaseQuery ((List.range 11).getD s.phase 11) s

private def sacPhaseStep : ℕ → SacEvalState → Option Bool → Option EvalStackSym → Bool →
    SacEvalState
  | 0, s, read, _, _ =>
    if read = some true then { s with pos := s.pos + 1, pending := .stay }
    else if read = some false then
      ⟨1, s.n, 4 * s.n + 2 + 2 * s.pos + 1, s.base, s.cnt, 0, 1, s.curWire, s.remDepth,
        s.pushWire, s.pushDepth, .stay, s.accFlag⟩
    else sacHalt s false
  | 1, s, read, _, _ =>
    if read = some true then { s with phase := 2, pos := s.pos + 1, pending := .stay }
    else if read = some false then
      ⟨3, s.n, 0, 0, 0, 0, 1, s.acc, s.remDepth, 0, 0, .stay, false⟩
    else sacHalt s false
  | 2, s, read, _, _ =>
    if read = some true then
      ⟨1, s.n, s.pos + 1, s.base, s.cnt, s.acc + s.pow2, 2 * s.pow2, s.curWire, s.remDepth,
        s.pushWire, s.pushDepth, .stay, s.accFlag⟩
    else if read = some false then
      ⟨1, s.n, s.pos + 1, s.base, s.cnt, s.acc, 2 * s.pow2, s.curWire, s.remDepth,
        s.pushWire, s.pushDepth, .stay, s.accFlag⟩
    else sacHalt s false
  | 3, s, read, _, _ =>
    if s.curWire < s.n then
      if read = some true then sacPop s else sacHalt s false
    else if s.remDepth = 0 then sacHalt s false
    else ⟨4, s.n, 0, 0, 0, 0, 1, s.curWire, s.remDepth, 0, 0, .stay, false⟩
  | 4, s, read, _, _ =>
    if s.cnt = s.curWire - s.n then
      ⟨5, s.n, 0, s.pos, 0, 0, 1, s.curWire, s.remDepth, 0, 0, .stay, false⟩
    else if read = some true then { s with pos := s.pos + 2, pending := .stay }
    else if read = some false then { s with pos := s.pos + 1, cnt := s.cnt + 1, pending := .stay }
    else sacHalt s false
  | 5, s, read, _, _ =>
    if read = some true then { s with pos := s.pos + 2, cnt := s.cnt + 1, pending := .stay }
    else if read = some false then
      if s.cnt = 0 then
        ⟨6, s.n, s.pos + 1, s.base, 0, 0, 1, s.curWire, s.remDepth, s.pushWire, s.pushDepth,
          .stay, s.accFlag⟩
      else if s.cnt = 1 then sacPop s
      else if s.cnt = 3 then
        ⟨6, s.n, s.pos + 1, s.base, 1, 0, 1, s.curWire, s.remDepth, s.pushWire, s.pushDepth,
          .stay, s.accFlag⟩
      else if s.cnt = 5 then
        ⟨6, s.n, s.pos + 1, s.base, 2, 0, 1, s.curWire, s.remDepth, s.pushWire, s.pushDepth,
          .stay, s.accFlag⟩
      else if !(s.cnt < 4) && s.cnt % 2 = 0 then
        ⟨9, s.n, s.pos + 1, s.base, (s.cnt - 2) / 2, 0, 1, s.curWire, s.remDepth, s.pushWire,
          s.pushDepth, .stay, s.accFlag⟩
      else sacHalt s false
    else sacHalt s false
  | 6, s, read, _, _ =>
    if read = some true then { s with phase := 7, pos := s.pos + 1, pending := .stay }
    else if read = some false then
      if s.cnt = 0 then ⟨8, s.n, 0, 0, 0, 0, 1, s.acc, s.remDepth, 0, 0, .stay, false⟩
      else if s.cnt = 1 then ⟨3, s.n, 0, 0, 0, 0, 1, s.acc, s.remDepth - 1, 0, 0, .stay, false⟩
      else if s.cnt = 2 then
        ⟨6, s.n, s.pos + 1, s.base, 3, 0, 1, s.acc, s.remDepth, s.pushWire, s.pushDepth,
          .stay, s.accFlag⟩
      else if s.cnt = 3 then
        ⟨11, s.n, 0, 0, 0, 0, 1, s.curWire, s.remDepth - 1, s.acc, s.remDepth - 1, .push .sep,
          false⟩
      else sacHalt s false
    else sacHalt s false
  | 7, s, read, _, _ =>
    if read = some true then
      ⟨6, s.n, s.pos + 1, s.base, s.cnt, s.acc + s.pow2, 2 * s.pow2, s.curWire, s.remDepth,
        s.pushWire, s.pushDepth, .stay, s.accFlag⟩
    else if read = some false then
      ⟨6, s.n, s.pos + 1, s.base, s.cnt, s.acc, 2 * s.pow2, s.curWire, s.remDepth,
        s.pushWire, s.pushDepth, .stay, s.accFlag⟩
    else sacHalt s false
  | 8, s, read, _, _ =>
    if s.curWire < s.n then
      if read = some false then sacPop s else sacHalt s false
    else sacHalt s false
  | 9, s, _, _, choice =>
    if s.cnt = 0 then sacHalt s false
    else if s.cnt = 1 || choice then
      ⟨6, s.n, s.pos, s.base, 1, 0, 1, s.curWire, s.remDepth, s.pushWire, s.pushDepth,
        .stay, s.accFlag⟩
    else { s with phase := 10, pending := .stay }
  | 10, s, read, _, _ =>
    if read = some true then { s with pos := s.pos + 2, pending := .stay }
    else if read = some false then
      ⟨9, s.n, s.pos + 1, s.base, s.cnt - 1, s.acc, s.pow2, s.curWire, s.remDepth, s.pushWire,
        s.pushDepth, .stay, s.accFlag⟩
    else sacHalt s false
  | 11, s, _, _, _ =>
    if s.pushDepth = 0 then { s with phase := 12, pending := .push .mid }
    else
      ⟨s.phase, s.n, s.pos, s.base, s.cnt, s.acc, s.pow2, s.curWire, s.remDepth, s.pushWire,
        s.pushDepth / 2, if s.pushDepth % 2 = 1 then .push .one else .push .zero, s.accFlag⟩
  | 12, s, _, _, _ =>
    if s.pushWire = 0 then ⟨3, s.n, 0, 0, 0, 0, 1, s.curWire, s.remDepth, 0, 0, .stay, false⟩
    else
      ⟨s.phase, s.n, s.pos, s.base, s.cnt, s.acc, s.pow2, s.curWire, s.remDepth,
        s.pushWire / 2, s.pushDepth, if s.pushWire % 2 = 1 then .push .one else .push .zero,
        s.accFlag⟩
  | 13, s, _, top, _ =>
    match top with
    | none => sacHalt s true
    | some .zero => { s with curWire := 2 * s.curWire, pending := .pop }
    | some .one => { s with curWire := 2 * s.curWire + 1, pending := .pop }
    | some .mid => { s with phase := 14, pending := .pop }
    | some .sep => sacHalt s false
  | 14, s, _, top, _ =>
    match top with
    | some .zero => { s with remDepth := 2 * s.remDepth, pending := .pop }
    | some .one => { s with remDepth := 2 * s.remDepth + 1, pending := .pop }
    | some .sep => ⟨3, s.n, 0, 0, 0, 0, 1, s.curWire, s.remDepth, 0, 0, .pop, false⟩
    | _ => sacHalt s false
  | _, s, _, _, _ => sacHalt s false

private def sacEvalNext (p : SacEvalState × Option Bool × Option EvalStackSym × Bool) :
    SacEvalState :=
  sacPhaseStep ((List.range 15).getD p.1.phase 15) p.1 p.2.1 p.2.2.1 p.2.2.2

private def sacEvalStart (c : ℕ) (x : List Bool) : SacEvalState :=
  ⟨0, x.length, 0, 0, 0, 0, 1, 0, c * (Nat.size x.length + 1), 0, 0, .stay, false⟩

private def sacEvalMachine : PushdownQueryMachine SacEvalState where
  init := sacEvalStart 0 []
  query := sacEvalQuery
  next := sacEvalNext
  pdaNext s := s.pending
  accept s := s.accFlag

private theorem sacEval_validPop (input : List Bool) (start : SacEvalState) :
    sacEvalMachine.ValidPop input start := by
  intro s st _ _ b hpop
  have hne : ∀ k (read : Option Bool) (top : Option EvalStackSym),
      (sacPhaseStep k s read top b).pending = .pop → top.isSome := by
    intro k read top h
    match k with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 =>
      simp only [sacPhaseStep] at h
      split_ifs at h <;> simp [sacHalt, sacPop] at h
    | 13 =>
      cases top with
      | none => simp [sacPhaseStep, sacHalt] at h
      | some _ => rfl
    | 14 =>
      cases top with
      | none => simp [sacPhaseStep, sacHalt] at h
      | some _ => rfl
    | _ + 15 => simp [sacPhaseStep, sacHalt] at h
  have hsome := hne _ _ _ hpop
  cases st with
  | nil => simp at hsome
  | cons _ _ => exact List.cons_ne_nil _ _

private theorem sacEvalQuery_inSpace :
    ComputableInSpaceWithOutput sacEvalMachine.query eSacEval encNat fun s => (eSacEval s).length :=
      by
  refine dispatch (List.range 11) 11 sacPhaseQuery (fun k hk => ?_) (by space)
  have hle : k ≤ 11 := by
    simp only [List.mem_cons, List.mem_range] at hk
    omega
  change ComputableInSpaceWithOutput (fun s => sacPhaseQuery k s) _ _ _
  interval_cases k <;> simp only [sacPhaseQuery, sacGateBit] <;> space

private theorem sacPhaseStep_inSpace {k : ℕ} (hk : k ≤ 15) (top : Option EvalStackSym)
    (choice : Bool) :
    ComputableInSpaceWithOutput
      (fun p : SacEvalState × Option Bool => sacPhaseStep k p.1 p.2 top choice)
      (encProd eSacEval (encOption encBool)) eSacEval
      fun p => (encProd eSacEval (encOption encBool) p).length := by
  by_cases hk13 : k < 13
  · interval_cases k <;> simp only [sacPhaseStep, sacHalt, sacPop] <;> space
  · by_cases hk15 : k < 15
    · interval_cases k <;> cases top with
      | none =>
        simp only [sacPhaseStep, sacHalt]
        space
      | some sym => cases sym <;> simp only [sacPhaseStep, sacHalt] <;> space
    · obtain rfl : k = 15 := by omega
      simp only [sacPhaseStep, sacHalt]
      space

private theorem sacEvalNext_inSpace (top : Option EvalStackSym) (b : Bool) :
    ComputableInSpaceWithOutput
      (fun p : SacEvalState × Option Bool => sacEvalMachine.next (p.1, p.2, top, b))
      (encProd eSacEval (encOption encBool)) eSacEval
      fun p => (encProd eSacEval (encOption encBool) p).length :=
  dispatch (List.range 15) 15
    (fun k (p : SacEvalState × Option Bool) => sacPhaseStep k p.1 p.2 top b)
    (fun _ hk => sacPhaseStep_inSpace (by simp only [List.mem_cons, List.mem_range] at hk; omega)
      top b) (by space)

private theorem sacEvalStart_inSpace (c : ℕ) :
    ComputableInSpaceWithOutput (sacEvalStart c) encBits eSacEval fun x => Nat.log2 x.length + 1 :=
      by
  have : ComputableInSpaceWithOutput (fun x : List Bool => x.length) encBits encNat
      fun x => Nat.log2 x.length + 1 := inputLength_inSpace encBits
  space [sacEvalStart]

private def SacBounded (B : ℕ) (s : SacEvalState) : Prop :=
  s.phase ≤ B ∧ s.n ≤ B ∧ s.pos ≤ B ∧ s.base ≤ B ∧ s.cnt ≤ B ∧ s.acc ≤ B ∧
    s.pow2 ≤ B ∧ s.curWire ≤ B ∧ s.remDepth ≤ B ∧ s.pushWire ≤ B ∧ s.pushDepth ≤ B

private theorem sacBounded_mk {B ph n pos base cnt acc pow2 cw rd pw pd : ℕ}
    {pend : PdaNext} {af : Bool}
    (h1 : ph ≤ B := by omega) (h2 : n ≤ B := by omega) (h3 : pos ≤ B := by omega)
    (h4 : base ≤ B := by omega) (h5 : cnt ≤ B := by omega) (h6 : acc ≤ B := by omega)
    (h7 : pow2 ≤ B := by omega) (h8 : cw ≤ B := by omega) (h9 : rd ≤ B := by omega)
    (h10 : pw ≤ B := by omega) (h11 : pd ≤ B := by omega) :
    SacBounded B ⟨ph, n, pos, base, cnt, acc, pow2, cw, rd, pw, pd, pend, af⟩ :=
  ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩

private theorem sacBounded_sacHalt {B : ℕ} {s : SacEvalState} {af : Bool} (h : SacBounded B s) :
    SacBounded B (sacHalt s af) := h

private theorem length_eSacEval_le {B : ℕ} {s : SacEvalState} (h : SacBounded B s) :
    (eSacEval s).length ≤ 22 * (encNat B).length + 20 := by
  have h1 := length_encNat_mono h.1
  have h2 := length_encNat_mono h.2.1
  have h3 := length_encNat_mono h.2.2.1
  have h4 := length_encNat_mono h.2.2.2.1
  have h5 := length_encNat_mono h.2.2.2.2.1
  have h6 := length_encNat_mono h.2.2.2.2.2.1
  have h7 := length_encNat_mono h.2.2.2.2.2.2.1
  have h8 := length_encNat_mono h.2.2.2.2.2.2.2.1
  have h9 := length_encNat_mono h.2.2.2.2.2.2.2.2.1
  have h10 := length_encNat_mono h.2.2.2.2.2.2.2.2.2.1
  have h11 := length_encNat_mono h.2.2.2.2.2.2.2.2.2.2
  have hp : (encPdaNext s.pending).length ≤ 3 := by
    rcases s.pending with _ | _ | _ | (_ | _ | _ | _) <;> decide
  enc_len [eSacEval_apply, eSacEvalFields]

/-! #### 4.2. Bit layout of `(x, ⟨n, C n⟩)` and stack encoding -/

private def sacInput {n : ℕ} (x : List Bool) (C : Circuit Unbounded.signature n 1) : List Bool :=
  encProd encBits (Unbounded.encCircuit 1) (x, ⟨n, C⟩)

private def gatesBits {n : ℕ} (C : Circuit Unbounded.signature n 1) : List Bool :=
  encList (Circuit.encGate Unbounded.encOp) C.code.1

private theorem sacInput_size_le {x : List Bool} {C : Circuit Unbounded.signature x.length 1} :
    C.size ≤ (sacInput x C).length := by
  have h1 := Circuit.size_le_length_encCircuit Unbounded.encOp
    (⟨x.length, C⟩ : Σ n, Circuit Unbounded.signature n 1)
  change C.size ≤ (Unbounded.encCircuit 1 ⟨x.length, C⟩).length at h1
  enc_len [sacInput]

private theorem sacInput_eq {n : ℕ} (x : List Bool) (C : Circuit Unbounded.signature n 1) :
    sacInput x C =
      delimit x ++ delimit (encUnary n) ++ delimit (gatesBits C) ++
        delimit (encNat (C.outputs 0).toNat) := by
  have hcode2 : C.code.2 = [(C.outputs 0).toNat] := by
    simp [Circuit.code, List.ofFn_succ]
  simp only [sacInput, Unbounded.encCircuit, Circuit.encCircuit_apply, Circuit.encCode,
    encProd_apply, encBits_apply, gatesBits, hcode2, encList_cons, encList_nil, List.append_nil,
    List.append_assoc]

private theorem getElem?_append_frame_even (u w v : List Bool) {i : ℕ} (hi : i < w.length) :
    (u ++ delimit w ++ v)[u.length + 2 * i]? = some true := by
  rw [List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    List.getElem?_append_left (by enc_len), getElem?_delimit_two_mul hi]

private theorem getElem?_append_frame_odd (u w v : List Bool) {i : ℕ} (hi : i < w.length) :
    (u ++ delimit w ++ v)[u.length + 2 * i + 1]? = some w[i] := by
  rw [List.append_assoc, Nat.add_assoc, List.getElem?_append_right (by omega),
    Nat.add_sub_cancel_left, List.getElem?_append_left (by enc_len),
    getElem?_delimit_two_mul_add_one hi, List.getElem?_eq_getElem hi]

private theorem getElem?_append_frame_end (u w v : List Bool) :
    (u ++ delimit w ++ v)[u.length + 2 * w.length]? = some false := by
  rw [List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    List.getElem?_append_left (by enc_len),
    getElem?_delimit_two_mul_length]

private theorem sacInput_inputBit {x : List Bool} {C : Circuit Unbounded.signature x.length 1}
    {i : ℕ} (hi : i < x.length) :
    (sacInput x C)[2 * i + 1]? = some x[i] := by
  rw [sacInput_eq, List.append_assoc, List.append_assoc,
    List.getElem?_append_left (by enc_len),
    getElem?_delimit_two_mul_add_one hi, List.getElem?_eq_getElem hi]

private theorem sacInput_gatesPrefix_length (x : List Bool) :
    (delimit x ++ delimit (encUnary x.length)).length = 4 * x.length + 2 := by
  enc_len

private theorem sacInput_outPrefix_length (x : List Bool)
    (C : Circuit Unbounded.signature x.length 1) :
    (delimit x ++ delimit (encUnary x.length) ++ delimit (gatesBits C)).length =
      4 * x.length + 2 + 2 * (gatesBits C).length + 1 := by
  enc_len [sacInput_gatesPrefix_length]

private theorem sacInput_gates_length_le (x : List Bool)
    (C : Circuit Unbounded.signature x.length 1) :
    4 * x.length + 2 + 2 * (gatesBits C).length + 1 ≤ (sacInput x C).length := by
  rw [sacInput_eq, List.length_append, sacInput_outPrefix_length]; omega

private theorem sacInput_wire_le {x : List Bool} {C : Circuit Unbounded.signature x.length 1}
    {k : ℕ} (hk : k < C.size) : x.length + k ≤ 2 * (sacInput x C).length := by
  have h1 := sacInput_gates_length_le x C
  have h2 : C.size ≤ (sacInput x C).length := sacInput_size_le
  omega

private theorem sacInput_gatesFlag {x : List Bool} {C : Circuit Unbounded.signature x.length 1}
    {p : ℕ} (hp : p < (gatesBits C).length) :
    (sacInput x C)[4 * x.length + 2 + 2 * p]? = some true := by
  rw [sacInput_eq, ← sacInput_gatesPrefix_length x]
  exact getElem?_append_frame_even _ _ _ hp

private theorem sacInput_gatesBit {x : List Bool} {C : Circuit Unbounded.signature x.length 1}
    {p : ℕ} (hp : p < (gatesBits C).length) :
    (sacInput x C)[4 * x.length + 2 + 2 * p + 1]? = some (gatesBits C)[p] := by
  rw [sacInput_eq, ← sacInput_gatesPrefix_length x]
  exact getElem?_append_frame_odd _ _ _ hp

private theorem sacInput_gatesEnd {x : List Bool} {C : Circuit Unbounded.signature x.length 1} :
    (sacInput x C)[4 * x.length + 2 + 2 * (gatesBits C).length]? = some false := by
  rw [sacInput_eq, ← sacInput_gatesPrefix_length x]
  exact getElem?_append_frame_end _ _ _

private theorem sacInput_outFlag {x : List Bool} {C : Circuit Unbounded.signature x.length 1}
    {j : ℕ} (hj : j < (encNat (C.outputs 0).toNat).length) :
    (sacInput x C)[4 * x.length + 2 + 2 * (gatesBits C).length + 1 + 2 * j]? = some true := by
  rw [sacInput_eq, ← sacInput_outPrefix_length x C]
  simpa only [List.append_nil] using getElem?_append_frame_even _ _ [] hj

private theorem sacInput_outBit {x : List Bool} {C : Circuit Unbounded.signature x.length 1}
    {j : ℕ} (hj : j < (encNat (C.outputs 0).toNat).length) :
    (sacInput x C)[4 * x.length + 2 + 2 * (gatesBits C).length + 1 + 2 * j + 1]? =
      some (encNat (C.outputs 0).toNat)[j] := by
  rw [sacInput_eq, ← sacInput_outPrefix_length x C]
  simpa only [List.append_nil] using getElem?_append_frame_odd _ _ [] hj

private theorem sacInput_outEnd {x : List Bool} {C : Circuit Unbounded.signature x.length 1} :
    (sacInput x C)[4 * x.length + 2 + 2 * (gatesBits C).length + 1 +
      2 * (encNat (C.outputs 0).toNat).length]? = some false := by
  rw [sacInput_eq, ← sacInput_outPrefix_length x C]
  simpa only [List.append_nil] using getElem?_append_frame_end _ _ []

private def gateOff {n : ℕ} (C : Circuit Unbounded.signature n 1) (k : ℕ) : ℕ :=
  (encList (Circuit.encGate Unbounded.encOp) (C.code.1.take k)).length

private theorem gateOff_zero {n : ℕ} (C : Circuit Unbounded.signature n 1) : gateOff C 0 = 0 := rfl

private theorem gateOff_succ {n : ℕ} (C : Circuit Unbounded.signature n 1) {k : ℕ}
    (hk : k < C.size) :
    gateOff C (k + 1) =
      gateOff C k +
        (2 * (Circuit.encGate Unbounded.encOp (C.code.1[k]'(C.length_code_fst ▸ hk))).length +
          1) := by
  have hlt : k < C.code.1.length := C.length_code_fst.symm ▸ hk
  simp only [gateOff, List.take_succ_eq_append_getElem hlt, encList_append, encList_cons,
    encList_nil, List.append_nil, List.length_append, length_delimit]

private theorem gateOff_le {n : ℕ} (C : Circuit Unbounded.signature n 1) {k : ℕ}
    (_hk : k ≤ C.size) : gateOff C k ≤ (gatesBits C).length := by
  have h : C.code.1 = C.code.1.take k ++ C.code.1.drop k := (List.take_append_drop k _).symm
  have hlen : (gatesBits C).length =
      gateOff C k + (encList (Circuit.encGate Unbounded.encOp) (C.code.1.drop k)).length := by
    dsimp only [gatesBits, gateOff]
    conv_lhs => rw [h]
    rw [encList_append, List.length_append]
  omega

private theorem sacInput_gateFrameFlag {x : List Bool} {C : Circuit Unbounded.signature x.length 1}
    {k : ℕ} (hk : k < C.size) {q : ℕ}
    (hq : q < (Circuit.encGate Unbounded.encOp (C.code.1[k]'(C.length_code_fst ▸ hk))).length) :
    (sacInput x C)[4 * x.length + 2 + 2 * (gateOff C k + 2 * q) + 1]? = some true := by
  have hlt : k < C.code.1.length := C.length_code_fst.symm ▸ hk
  have hp : gateOff C k + 2 * q < (gatesBits C).length := by
    have h1 := gateOff_succ C hk
    have h2 := gateOff_le C (by omega : k + 1 ≤ C.size)
    omega
  rw [sacInput_gatesBit hp]
  have hgb : (gatesBits C)[gateOff C k + 2 * q]? = some true := by
    dsimp only [gatesBits, gateOff]
    rw [encList_split_at _ _ hlt]
    exact getElem?_append_frame_even _ _ _ hq
  rw [List.getElem?_eq_getElem hp] at hgb
  exact hgb

private theorem sacInput_gateFrameEnd {x : List Bool} {C : Circuit Unbounded.signature x.length 1}
    {k : ℕ} (hk : k < C.size) :
    (sacInput x C)[4 * x.length + 2 +
      2 * (gateOff C k + 2 * (Circuit.encGate Unbounded.encOp
        (C.code.1[k]'(C.length_code_fst ▸ hk))).length) + 1]? = some false := by
  have hlt : k < C.code.1.length := C.length_code_fst.symm ▸ hk
  have hp : gateOff C k + 2 * (Circuit.encGate Unbounded.encOp C.code.1[k]).length <
      (gatesBits C).length := by
    have h1 := gateOff_succ C hk
    have h2 := gateOff_le C (by omega : k + 1 ≤ C.size)
    omega
  rw [sacInput_gatesBit hp]
  have hgb : (gatesBits C)[gateOff C k +
      2 * (Circuit.encGate Unbounded.encOp C.code.1[k]).length]? = some false := by
    dsimp only [gatesBits, gateOff]
    rw [encList_split_at _ _ hlt]
    exact getElem?_append_frame_end _ _ _
  rw [List.getElem?_eq_getElem hp] at hgb
  exact hgb

private theorem sacInput_gateBit {x : List Bool} {C : Circuit Unbounded.signature x.length 1}
    {k : ℕ} (hk : k < C.size) {q : ℕ}
    (hq : q < (Circuit.encGate Unbounded.encOp (C.code.1[k]'(C.length_code_fst ▸ hk))).length) :
    (sacInput x C)[sacGateBit x.length (gateOff C k) q]? =
      some (Circuit.encGate Unbounded.encOp (C.code.1[k]'(C.length_code_fst ▸ hk)))[q] := by
  have hlt : k < C.code.1.length := C.length_code_fst.symm ▸ hk
  have hp : gateOff C k + 2 * q + 1 < (gatesBits C).length := by
    have h1 := gateOff_succ C hk
    have h2 := gateOff_le C (by omega : k + 1 ≤ C.size)
    omega
  have hidx : sacGateBit x.length (gateOff C k) q =
      4 * x.length + 2 + 2 * (gateOff C k + 2 * q + 1) + 1 := by
    dsimp only [sacGateBit]; omega
  rw [hidx, sacInput_gatesBit hp]
  have hgb : (gatesBits C)[gateOff C k + 2 * q + 1]? =
      some (Circuit.encGate Unbounded.encOp C.code.1[k])[q] := by
    dsimp only [gatesBits, gateOff]
    rw [encList_split_at _ _ hlt]
    exact getElem?_append_frame_odd _ _ _ hq
  rw [List.getElem?_eq_getElem hp] at hgb
  exact hgb

private theorem sacInput_opTrue {x : List Bool} {C : Circuit Unbounded.signature x.length 1}
    {k : ℕ} (hk : k < C.size) {j : ℕ}
    (hj : j < (C.code.1[k]'(C.length_code_fst ▸ hk)).1.toNat) :
    (sacInput x C)[sacGateBit x.length (gateOff C k) (2 * j)]? = some true := by
  have hlt : k < C.code.1.length := C.length_code_fst.symm ▸ hk
  have hq : 2 * j < (Circuit.encGate Unbounded.encOp C.code.1[k]).length := by
    enc_len [Circuit.encGate, Unbounded.encOp, Function.Embedding.coeFn_mk]
  rw [sacInput_gateBit hk hq]
  have h : (Circuit.encGate Unbounded.encOp C.code.1[k])[2 * j]? = some true := by
    simp only [Circuit.encGate, encProd_apply, Unbounded.encOp, Function.Embedding.coeFn_mk]
    rw [List.getElem?_append_left (by enc_len),
      getElem?_delimit_two_mul (by simp only [encUnary_apply, List.length_replicate]; exact hj)]
  rw [List.getElem?_eq_getElem hq] at h
  exact h

private theorem sacInput_opFalse {x : List Bool} {C : Circuit Unbounded.signature x.length 1}
    {k : ℕ} (hk : k < C.size) :
    (sacInput x C)[sacGateBit x.length (gateOff C k)
      (2 * (C.code.1[k]'(C.length_code_fst ▸ hk)).1.toNat)]? = some false := by
  have hlt : k < C.code.1.length := C.length_code_fst.symm ▸ hk
  have hq : 2 * C.code.1[k].1.toNat < (Circuit.encGate Unbounded.encOp C.code.1[k]).length := by
    enc_len [Circuit.encGate, Unbounded.encOp, Function.Embedding.coeFn_mk]
  rw [sacInput_gateBit hk hq]
  have h : (Circuit.encGate Unbounded.encOp C.code.1[k])[2 * C.code.1[k].1.toNat]? =
      some false := by
    simp only [Circuit.encGate, encProd_apply, Unbounded.encOp, Function.Embedding.coeFn_mk]
    rw [List.getElem?_append_left (by enc_len)]
    simpa only [encUnary_apply, List.length_replicate] using
      getElem?_delimit_two_mul_length (encUnary C.code.1[k].1.toNat)
  rw [List.getElem?_eq_getElem hq] at h
  exact h

private def wireOff (g : Unbounded.Op × List ℕ) (r : ℕ) : ℕ :=
  2 * g.1.toNat + 1 + (encList encNat (g.2.take r)).length

private theorem wireOff_zero (g : Unbounded.Op × List ℕ) :
    wireOff g 0 = 2 * g.1.toNat + 1 := by simp [wireOff]

private theorem wireOff_succ (g : Unbounded.Op × List ℕ) {r : ℕ} (hr : r < g.2.length) :
    wireOff g (r + 1) = wireOff g r + (2 * (encNat g.2[r]).length + 1) := by
  enc_len [wireOff, List.take_succ_eq_append_getElem hr, encList_append, List.append_nil]

private theorem wireOff_le (g : Unbounded.Op × List ℕ) {r : ℕ} (_hr : r ≤ g.2.length) :
    wireOff g r ≤ (Circuit.encGate Unbounded.encOp g).length := by
  have h : g.2 = g.2.take r ++ g.2.drop r := (List.take_append_drop r g.2).symm
  have hlen : (Circuit.encGate Unbounded.encOp g).length =
      wireOff g r + (encList encNat (g.2.drop r)).length := by
    simp only [Circuit.encGate, encProd_apply, Unbounded.encOp, Function.Embedding.coeFn_mk,
      wireOff, List.length_append, length_delimit, encUnary_apply, List.length_replicate]
    conv_lhs => rw [h]
    rw [encList_append, List.length_append]; omega
  omega

private theorem gateOff_encGate_le {n : ℕ} (C : Circuit Unbounded.signature n 1) {k : ℕ}
    (hk : k < C.size) :
    gateOff C k +
        2 * (Circuit.encGate Unbounded.encOp (C.code.1[k]'(C.length_code_fst ▸ hk))).length + 1 ≤
      (gatesBits C).length := by
  have h1 := gateOff_succ C hk
  have h2 := gateOff_le C (by omega : k + 1 ≤ C.size)
  omega

private theorem encOp_length_le_encGate (g : Unbounded.Op × List ℕ) :
    2 * g.1.toNat + 1 ≤ (Circuit.encGate Unbounded.encOp g).length := by
  enc_len [Circuit.encGate, Unbounded.encOp, Function.Embedding.coeFn_mk]

private theorem two_mul_encNat_child_le_encGate (g : Unbounded.Op × List ℕ) {r : ℕ}
    (hr : r < g.2.length) :
    2 * (encNat g.2[r]).length + 1 ≤ (Circuit.encGate Unbounded.encOp g).length := by
  have h1 := wireOff_succ g hr
  have h2 := wireOff_le g (by omega : r + 1 ≤ g.2.length)
  omega

private theorem wireOff_mono (g : Unbounded.Op × List ℕ) {a b : ℕ} (hab : a ≤ b)
    (hb : b ≤ g.2.length) : wireOff g a ≤ wireOff g b := by
  induction b with
  | zero =>
    obtain rfl : a = 0 := by omega
    exact le_rfl
  | succ b ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · have := wireOff_succ g (by omega : b < g.2.length)
      have := ih (by omega) (by omega); omega

private theorem sacInput_gateWire_getElem? {x : List Bool}
    {C : Circuit Unbounded.signature x.length 1} {k r d : ℕ} (hk : k < C.size)
    (hr : r < (C.code.1[k]'(C.length_code_fst ▸ hk)).2.length)
    (hd : d < 2 * (encNat (C.code.1[k]'(C.length_code_fst ▸ hk)).2[r]).length + 1) :
    let g := C.code.1[k]'(C.length_code_fst ▸ hk)
    (sacInput x C)[sacGateBit x.length (gateOff C k) (wireOff g r + d)]? =
      (delimit (encNat g.2[r]))[d]? := by
  intro g
  have hr' : r < g.2.length := hr
  have hd' : d < 2 * (encNat g.2[r]).length + 1 := hd
  have hq : wireOff g r + d < (Circuit.encGate Unbounded.encOp g).length := by
    have h1 := wireOff_succ g hr'; have h2 := wireOff_le g (by omega : r + 1 ≤ g.2.length); omega
  rw [sacInput_gateBit hk hq]
  have hpre : (delimit (Unbounded.encOp g.1) ++ encList encNat (g.2.take r)).length =
      wireOff g r := by
    simp only [List.length_append, length_delimit, Unbounded.encOp, Function.Embedding.coeFn_mk,
      encUnary_apply, List.length_replicate, wireOff]
  have h : (Circuit.encGate Unbounded.encOp g)[wireOff g r + d]? =
      (delimit (encNat g.2[r]))[d]? := by
    simp only [Circuit.encGate, encProd_apply]
    rw [encList_split_at encNat g.2 hr', ← List.append_assoc, ← List.append_assoc, ← hpre,
      List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
      List.getElem?_append_left (by enc_len)]
  rw [List.getElem?_eq_getElem hq] at h
  exact h

private theorem sacInput_wireFlag {x : List Bool} {C : Circuit Unbounded.signature x.length 1}
    {k : ℕ} (hk : k < C.size) {r : ℕ} (hr : r < (C.code.1[k]'(C.length_code_fst ▸ hk)).2.length)
    {j : ℕ} (hj : j < (encNat (C.code.1[k]'(C.length_code_fst ▸ hk)).2[r]).length) :
    (sacInput x C)[sacGateBit x.length (gateOff C k)
      (wireOff (C.code.1[k]'(C.length_code_fst ▸ hk)) r + 2 * j)]? = some true := by
  rw [sacInput_gateWire_getElem? hk hr (by omega), getElem?_delimit_two_mul hj]

private theorem sacInput_wireBit {x : List Bool} {C : Circuit Unbounded.signature x.length 1}
    {k : ℕ} (hk : k < C.size) {r : ℕ} (hr : r < (C.code.1[k]'(C.length_code_fst ▸ hk)).2.length)
    {j : ℕ} (hj : j < (encNat (C.code.1[k]'(C.length_code_fst ▸ hk)).2[r]).length) :
    (sacInput x C)[sacGateBit x.length (gateOff C k)
      (wireOff (C.code.1[k]'(C.length_code_fst ▸ hk)) r + 2 * j + 1)]? =
      some (encNat (C.code.1[k]'(C.length_code_fst ▸ hk)).2[r])[j] := by
  rw [Nat.add_assoc, sacInput_gateWire_getElem? hk hr (by omega),
    getElem?_delimit_two_mul_add_one hj, List.getElem?_eq_getElem hj]

private theorem sacInput_wireEnd {x : List Bool} {C : Circuit Unbounded.signature x.length 1}
    {k : ℕ} (hk : k < C.size) {r : ℕ} (hr : r < (C.code.1[k]'(C.length_code_fst ▸ hk)).2.length) :
    (sacInput x C)[sacGateBit x.length (gateOff C k)
      (wireOff (C.code.1[k]'(C.length_code_fst ▸ hk)) r +
        2 * (encNat (C.code.1[k]'(C.length_code_fst ▸ hk)).2[r]).length)]? = some false := by
  rw [sacInput_gateWire_getElem? hk hr (by omega), getElem?_delimit_two_mul_length]

private def natValBits : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * natValBits bs

private theorem natValBits_take_succ (bs : List Bool) {j : ℕ} (hj : j < bs.length) :
    natValBits (bs.take (j + 1)) = natValBits (bs.take j) + (if bs[j] then 2 ^ j else 0) := by
  induction bs generalizing j with
  | nil => simp at hj
  | cons b bs ih =>
    cases j with
    | zero => simp [natValBits]
    | succ j =>
      have hj' : j < bs.length := Nat.lt_of_succ_lt_succ hj
      simp only [List.take_succ_cons, natValBits, List.getElem_cons_succ, ih hj', pow_succ]
      cases bs[j]
      · simp
      · simp; omega

private theorem natValBits_bits (m : ℕ) : natValBits m.bits = m := by
  induction m using Nat.binaryRec with
  | zero => rfl
  | bit b m ih =>
    rcases b with _ | _
    · rcases Nat.eq_zero_or_pos m with rfl | hm
      · rfl
      · simp [Nat.bit0_bits m hm.ne', natValBits, ih]
    · simp [natValBits, ih]; omega

private theorem natValBits_take_le (bs : List Bool) (j : ℕ) :
    natValBits (bs.take j) ≤ natValBits bs := by
  induction bs generalizing j with
  | nil => simp [natValBits]
  | cons b bs ih =>
    cases j with
    | zero => simp [natValBits]
    | succ j =>
      have h := ih j
      simp only [List.take_succ_cons, natValBits]
      omega

private theorem nat_size_succ_eq (m : ℕ) : Nat.size (m + 1) = Nat.size ((m + 1) / 2) + 1 := by
  have h1 : Nat.size (m + 1) ≤ Nat.size ((m + 1) / 2) + 1 := by
    rw [Nat.size_le, pow_succ']
    have hlt := Nat.lt_size_self ((m + 1) / 2)
    omega
  have h2 : Nat.size ((m + 1) / 2) + 1 ≤ Nat.size (m + 1) := by
    have hpos : 0 < Nat.size (m + 1) := Nat.size_pos.mpr (Nat.succ_pos m)
    have hsub : Nat.size ((m + 1) / 2) ≤ Nat.size (m + 1) - 1 := by
      rw [Nat.size_le]
      have hlt := Nat.lt_size_self (m + 1)
      have hpow : 2 ^ Nat.size (m + 1) = 2 * 2 ^ (Nat.size (m + 1) - 1) := by
        conv_lhs => rw [show Nat.size (m + 1) = (Nat.size (m + 1) - 1) + 1 by omega, pow_succ']
      omega
    omega
  omega

private theorem list_take_split_add {α : Type*} (l : List α) {a b : ℕ} (h : a ≤ b) :
    l.take b = l.take a ++ (l.drop a).take (b - a) := by
  rw [← List.take_append_drop a (l.take b), List.take_take, Nat.min_eq_left h, List.drop_take]

private theorem list_take_split {α : Type*} (l : List α) {a b : ℕ} (h : a + 1 + b ≤ l.length) :
    l.take (a + 1 + b) = l.take a ++ l[a]'(by omega) :: (l.drop (a + 1)).take b := by
  have h1 : l.take (a + 1 + b) = (l.take (a + 1 + b)).take a ++
      (l.take (a + 1 + b))[a]'(by simp; omega) :: (l.take (a + 1 + b)).drop (a + 1) := by
    rw [← List.drop_eq_getElem_cons (by simp; omega), List.take_append_drop]
  rw [h1, List.take_take, Nat.min_eq_left (by omega), List.getElem_take, List.drop_take,
    Nat.add_sub_cancel_left]

private def natStackBits : ℕ → List EvalStackSym
  | 0 => []
  | n + 1 => natStackBits ((n + 1) / 2) ++ [if (n + 1) % 2 = 1 then .one else .zero]

private theorem length_natStackBits (m : ℕ) : (natStackBits m).length = Nat.size m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    cases m with
    | zero => simp [natStackBits]
    | succ m =>
      have hdiv : (m + 1) / 2 < m + 1 := Nat.div_lt_self (Nat.succ_pos m) (by decide)
      rw [natStackBits, List.length_append, List.length_singleton, ih _ hdiv, ← nat_size_succ_eq]

private def frameStack : List (ℕ × ℕ) → List EvalStackSym
  | [] => []
  | (w, d) :: rest => natStackBits w ++ [.mid] ++ natStackBits d ++ [.sep] ++ frameStack rest

private def stackPot : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (_, d) :: rest => (2 ^ (d + 1) - 1) + stackPot rest

private def evalPot (d : ℕ) (obs : List (ℕ × ℕ)) : ℕ :=
  (2 ^ (d + 1) - 1) + stackPot obs

private theorem evalPot_pop_lt (d w' d' : ℕ) (obs' : List (ℕ × ℕ)) :
    evalPot d' obs' < evalPot d ((w', d') :: obs') := by
  have h2 : 2 ≤ 2 ^ (d + 1) := by
    simpa using Nat.pow_le_pow_right (show 1 ≤ 2 by decide) (Nat.succ_pos d)
  simp only [evalPot, stackPot]; omega

private theorem evalPot_dec_lt {d : ℕ} (hd0 : d ≠ 0) (obs : List (ℕ × ℕ)) :
    evalPot (d - 1) obs < evalPot d obs := by
  have hpow : 2 ^ (d - 1 + 1) < 2 ^ (d + 1) := Nat.pow_lt_pow_right (by decide) (by omega)
  have hpos : 1 ≤ 2 ^ (d - 1 + 1) := Nat.one_le_two_pow
  simp only [evalPot]; omega

private theorem evalPot_split_lt {d : ℕ} (hd0 : d ≠ 0) (w1 : ℕ) (obs : List (ℕ × ℕ)) :
    evalPot (d - 1) ((w1, d - 1) :: obs) < evalPot d obs := by
  have hpow : 2 ^ (d + 1) = 2 ^ (d - 1 + 1) + 2 ^ (d - 1 + 1) := by
    rw [show d + 1 = (d - 1 + 1) + 1 by omega, pow_succ, Nat.mul_two]
  have hpos : 1 ≤ 2 ^ (d - 1 + 1) := Nat.one_le_two_pow
  simp only [evalPot, stackPot]; omega

/-! #### 4.3. Micro-loop replay lemmas for `sacEvalMachine` -/

private theorem replay_of_steps {σ : Type} {M : PushdownQueryMachine σ} {input : List Bool}
    {f : ℕ → σ × List EvalStackSym} {L : ℕ}
    (hstep : ∀ i < L, ∀ b, M.step input (f i).1 (f i).2 b = f (i + 1)) :
    ∀ cs : List Bool, cs.length ≤ L → M.replay input cs (f 0).1 (f 0).2 = f cs.length := by
  intro cs hcs
  induction cs using List.reverseRecOn with
  | nil => rfl
  | append_singleton cs b ih =>
    have hlt : cs.length < L := by
      simp only [List.length_append, List.length_singleton] at hcs; omega
    rw [M.replay_append, ih hlt.le, PushdownQueryMachine.replay_cons,
      PushdownQueryMachine.replay_nil]
    simpa only [List.length_append, List.length_singleton] using hstep cs.length hlt b

private theorem two_pow_le_of_le_size {j w : ℕ} (hj : j ≤ (encNat w).length) :
    2 ^ j ≤ 2 * (w + 1) := by
  rw [encNat_apply, Nat.size_eq_bits_len] at hj
  exact ((Nat.pow_le_pow_right (by decide) hj).trans (Nat.two_pow_size_le w)).trans (by omega)

private theorem sacReadBits_bounds (w k : ℕ) (hk : k ≤ (encNat w).length) :
    natValBits ((encNat w).take k) ≤ w ∧ 2 ^ k ≤ 2 * (w + 1) :=
  ⟨(natValBits_take_le (encNat w) k).trans_eq (natValBits_bits w), two_pow_le_of_le_size hk⟩

private theorem replay_of_steps_spec {y : List Bool} {L B : ℕ}
    {f : ℕ → SacEvalState × List EvalStackSym} {s0 sEnd : SacEvalState}
    {st0 stEnd : List EvalStackSym}
    (hstep : ∀ i < L, ∀ b, sacEvalMachine.step y (f i).1 (f i).2 b = f (i + 1))
    (hf0 : f 0 = (s0, st0)) (hfL : f L = (sEnd, stEnd))
    (hbd : ∀ i ≤ L, SacBounded B (f i).1) :
    (∀ cs : List Bool, cs.length = L → sacEvalMachine.replay y cs s0 st0 = (sEnd, stEnd)) ∧
    (∀ cs : List Bool, cs.length ≤ L → SacBounded B (sacEvalMachine.replay y cs s0 st0).1) := by
  have hrep := replay_of_steps hstep
  refine ⟨fun cs hcs => ?_, fun cs hcs => ?_⟩
  · rw [show s0 = (f 0).1 from by simp [hf0], show st0 = (f 0).2 from by simp [hf0],
      hrep cs hcs.le, hcs, hfL]
  · rw [show s0 = (f 0).1 from by simp [hf0], show st0 = (f 0).2 from by simp [hf0], hrep cs hcs]
    exact hbd cs.length hcs

private theorem sacEval_step_of_lt {input : List Bool} {s : SacEvalState}
    {st : List EvalStackSym} {b : Bool} (hp : s.pending ≠ .halt) (hph : s.phase < 15) :
    sacEvalMachine.step input s st b =
      let s' := sacPhaseStep s.phase s input[sacEvalQuery s]? st.head? b
      (s', pdaApplyStack s'.pending st) := by
  have hlive : sacEvalMachine.halted s = false := decide_eq_false hp
  have hget : (List.range 15).getD s.phase 15 = s.phase := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_range hph]; rfl
  rw [PushdownQueryMachine.step, hlive]
  simp only [Bool.false_eq_true, ↓reduceIte, sacEvalMachine, sacEvalNext, hget]

private theorem sacEvalQuery_of_lt {s : SacEvalState} (hph : s.phase < 11) :
    sacEvalQuery s = sacPhaseQuery s.phase s := by
  have hget : (List.range 11).getD s.phase 11 = s.phase := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_range hph]; rfl
  simp only [sacEvalQuery, hget]

private theorem sacReplay_zero {y : List Bool} {B : ℕ} {s0 : SacEvalState}
    {st0 : List EvalStackSym} (hbd0 : SacBounded B s0) :
    (∀ cs', cs'.length = 0 → sacEvalMachine.replay y cs' s0 st0 = (s0, st0)) ∧
    (∀ cs', cs'.length ≤ 0 → SacBounded B (sacEvalMachine.replay y cs' s0 st0).1) :=
  ⟨fun cs' h => by rw [List.eq_nil_of_length_eq_zero h, PushdownQueryMachine.replay_nil],
   fun cs' h => by
    rw [List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero h), PushdownQueryMachine.replay_nil]
    exact hbd0⟩

private theorem sacReplay_append {y : List Bool} {B L₁ L₂ : ℕ}
    {s0 s1 s2 : SacEvalState} {st0 st1 st2 : List EvalStackSym}
    (h1_eq : ∀ cs', cs'.length = L₁ → sacEvalMachine.replay y cs' s0 st0 = (s1, st1))
    (h1_bd : ∀ cs', cs'.length ≤ L₁ → SacBounded B (sacEvalMachine.replay y cs' s0 st0).1)
    (h2_eq : ∀ cs', cs'.length = L₂ → sacEvalMachine.replay y cs' s1 st1 = (s2, st2))
    (h2_bd : ∀ cs', cs'.length ≤ L₂ → SacBounded B (sacEvalMachine.replay y cs' s1 st1).1) :
    (∀ cs', cs'.length = L₁ + L₂ → sacEvalMachine.replay y cs' s0 st0 = (s2, st2)) ∧
    (∀ cs', cs'.length ≤ L₁ + L₂ → SacBounded B (sacEvalMachine.replay y cs' s0 st0).1) := by
  refine ⟨fun cs' hcs' => ?_, fun cs' hcs' => ?_⟩
  · rw [← List.take_append_drop L₁ cs', sacEvalMachine.replay_append,
      h1_eq _ (List.length_take_of_le (by omega)),
      h2_eq _ (by simp only [List.length_drop]; omega)]
  · by_cases h1 : cs'.length ≤ L₁
    · exact h1_bd cs' h1
    · rw [← List.take_append_drop L₁ cs', sacEvalMachine.replay_append,
        h1_eq _ (List.length_take_of_le (by omega))]
      exact h2_bd _ (by simp only [List.length_drop]; omega)

private theorem sacReplay_snoc_step {y : List Bool} {B L : ℕ} {s0 sMid sEnd : SacEvalState}
    {st0 stMid stEnd : List EvalStackSym}
    (hpre_eq : ∀ cs', cs'.length = L → sacEvalMachine.replay y cs' s0 st0 = (sMid, stMid))
    (hpre_bd : ∀ cs', cs'.length ≤ L → SacBounded B (sacEvalMachine.replay y cs' s0 st0).1)
    (hstep : ∀ b, sacEvalMachine.step y sMid stMid b = (sEnd, stEnd))
    (hbdEnd : SacBounded B sEnd) :
    (∀ cs', cs'.length = L + 1 → sacEvalMachine.replay y cs' s0 st0 = (sEnd, stEnd)) ∧
    (∀ cs', cs'.length ≤ L + 1 → SacBounded B (sacEvalMachine.replay y cs' s0 st0).1) := by
  have heq : ∀ cs', cs'.length = L + 1 → sacEvalMachine.replay y cs' s0 st0 = (sEnd, stEnd) := by
    intro cs' hcs'
    rw [← List.take_append_drop L cs', sacEvalMachine.replay_append,
      hpre_eq _ (List.length_take_of_le (by omega))]
    rcases List.length_eq_one_iff.mp (show (cs'.drop L).length = 1 by
      simp only [List.length_drop]; omega) with ⟨b, hb⟩
    rw [hb, PushdownQueryMachine.replay_cons, PushdownQueryMachine.replay_nil, hstep b]
  refine ⟨heq, fun cs' hcs' => ?_⟩
  by_cases h1 : cs'.length ≤ L
  · exact hpre_bd cs' h1
  · rw [heq cs' (by omega)]
    exact hbdEnd

private theorem sacReplay_pre_step_read_step {y : List Bool} {B Lpre Lr : ℕ}
    {s0 s5 s6 s6' sEnd : SacEvalState} {st : List EvalStackSym}
    (hpre_eq : ∀ cs', cs'.length = Lpre → sacEvalMachine.replay y cs' s0 st = (s5, st))
    (hpre_bd : ∀ cs', cs'.length ≤ Lpre → SacBounded B (sacEvalMachine.replay y cs' s0 st).1)
    (hstep56 : ∀ b, sacEvalMachine.step y s5 st b = (s6, st))
    (hread_eq : ∀ cs', cs'.length = Lr → sacEvalMachine.replay y cs' s6 st = (s6', st))
    (hread_bd : ∀ cs', cs'.length ≤ Lr → SacBounded B (sacEvalMachine.replay y cs' s6 st).1)
    (hstep_end : ∀ b, sacEvalMachine.step y s6' st b = (sEnd, st))
    (hbdEnd : SacBounded B sEnd) :
    (∀ cs', cs'.length = Lpre + 1 + Lr + 1 → sacEvalMachine.replay y cs' s0 st = (sEnd, st)) ∧
    (∀ cs', cs'.length ≤ Lpre + 1 + Lr + 1 →
      SacBounded B (sacEvalMachine.replay y cs' s0 st).1) := by
  obtain ⟨h1_eq, h1_bd⟩ := sacReplay_snoc_step hpre_eq hpre_bd hstep56 (hread_bd [] (Nat.zero_le _))
  obtain ⟨h2_eq, h2_bd⟩ := sacReplay_append h1_eq h1_bd hread_eq hread_bd
  exact sacReplay_snoc_step h2_eq h2_bd hstep_end hbdEnd

private theorem replay_scanGatesLen {x : List Bool} {C : Circuit Unbounded.signature x.length 1}
    {rd B : ℕ} (hB : 4 * (sacInput x C).length + rd + 20 ≤ B) :
    let y := sacInput x C
    let G := gatesBits C
    let s0 : SacEvalState := ⟨0, x.length, 0, 0, 0, 0, 1, 0, rd, 0, 0, .stay, false⟩
    let s1 : SacEvalState :=
      ⟨1, x.length, 4 * x.length + 2 + 2 * G.length + 1, 0, 0, 0, 1, 0, rd, 0, 0, .stay, false⟩
    (∀ cs : List Bool, cs.length = G.length + 1 → sacEvalMachine.replay y cs s0 [] = (s1, [])) ∧
    (∀ cs : List Bool, cs.length ≤ G.length + 1 →
      SacBounded B (sacEvalMachine.replay y cs s0 []).1) := by
  intro y G s0 s1
  have hB' : 4 * y.length + rd + 20 ≤ B := hB
  have hlenY : 4 * x.length + 2 + 2 * G.length + 1 ≤ y.length := sacInput_gates_length_le x C
  let f (i : ℕ) : SacEvalState × List EvalStackSym :=
    if i ≤ G.length then
      (⟨0, x.length, i, 0, 0, 0, 1, 0, rd, 0, 0, .stay, false⟩, [])
    else (s1, [])
  have hstep : ∀ i < G.length + 1, ∀ b, sacEvalMachine.step y (f i).1 (f i).2 b = f (i + 1) := by
    intro i hi b
    have hle : i ≤ G.length := by omega
    simp only [f, hle, ↓reduceIte]
    rw [sacEval_step_of_lt (by simp) (by simp), sacEvalQuery_of_lt (by simp)]
    by_cases hlt : i < G.length
    · have hflag : y[4 * x.length + 2 + 2 * i]? = some true := sacInput_gatesFlag hlt
      have hle' : i + 1 ≤ G.length := by omega
      simp only [sacPhaseQuery, hflag, sacPhaseStep, ↓reduceIte, pdaApplyStack, hle']
    · obtain rfl : i = G.length := by omega
      have hend : y[4 * x.length + 2 + 2 * G.length]? = some false := sacInput_gatesEnd
      have hgt : ¬G.length + 1 ≤ G.length := by omega
      simp only [sacPhaseQuery, hend, sacPhaseStep, Option.some.injEq, Bool.false_eq_true,
        ↓reduceIte, pdaApplyStack, hgt, s1]
  refine replay_of_steps_spec hstep (by simp [f, s0]) (by simp [f]) fun i hi => ?_
  dsimp only [f, s1]
  split_ifs <;> exact sacBounded_mk

private theorem replay_readOut {x : List Bool} {C : Circuit Unbounded.signature x.length 1}
    {rd B : ℕ} (hB : 4 * (sacInput x C).length + rd + 20 ≤ B) :
    let y := sacInput x C
    let G := gatesBits C
    let w := (C.outputs 0).toNat
    let s1 : SacEvalState :=
      ⟨1, x.length, 4 * x.length + 2 + 2 * G.length + 1, 0, 0, 0, 1, 0, rd, 0, 0, .stay, false⟩
    let s3 : SacEvalState := ⟨3, x.length, 0, 0, 0, 0, 1, w, rd, 0, 0, .stay, false⟩
    (∀ cs : List Bool, cs.length = 2 * (encNat w).length + 1 →
      sacEvalMachine.replay y cs s1 [] = (s3, [])) ∧
    (∀ cs : List Bool, cs.length ≤ 2 * (encNat w).length + 1 →
      SacBounded B (sacEvalMachine.replay y cs s1 []).1) := by
  intro y G w s1 s3
  have hB' : 4 * y.length + rd + 20 ≤ B := hB
  set outStart := 4 * x.length + 2 + 2 * G.length + 1
  set bs := encNat w
  have hlenY : outStart + 2 * bs.length + 1 ≤ y.length := by
    enc_len [y, sacInput_eq, outStart, G, bs, w]
  have hw_lt : w < x.length + C.size := Wire.toNat_lt _
  have hx_le : x.length ≤ y.length := by dsimp only [outStart] at hlenY; omega
  have hsize_le : C.size ≤ y.length := sacInput_size_le
  have hw_le : w ≤ 2 * y.length := by omega
  let f (i : ℕ) : SacEvalState × List EvalStackSym :=
    if i ≤ 2 * bs.length then
      if i % 2 = 0 then
        (⟨1, x.length, outStart + i, 0, 0, natValBits (bs.take (i / 2)), 2 ^ (i / 2), 0, rd, 0, 0,
          .stay, false⟩, [])
      else
        (⟨2, x.length, outStart + i, 0, 0, natValBits (bs.take (i / 2)), 2 ^ (i / 2), 0, rd, 0, 0,
          .stay, false⟩, [])
    else (s3, [])
  have hstep : ∀ i < 2 * bs.length + 1, ∀ b,
      sacEvalMachine.step y (f i).1 (f i).2 b = f (i + 1) := by
    intro i hi b
    have hle : i ≤ 2 * bs.length := by omega
    simp only [f, hle, ↓reduceIte]
    rcases Nat.mod_two_eq_zero_or_one i with hmod | hmod
    · simp only [hmod, ↓reduceIte]
      rw [sacEval_step_of_lt (by simp) (by simp), sacEvalQuery_of_lt (by simp)]
      by_cases hlt : i < 2 * bs.length
      · have hj : i / 2 < bs.length := by omega
        have heq : outStart + i = outStart + 2 * (i / 2) := by omega
        have hfl : y[outStart + i]? = some true := by rw [heq]; exact sacInput_outFlag hj
        have hle' : i + 1 ≤ 2 * bs.length := by omega
        have hmod' : (i + 1) % 2 ≠ 0 := by omega
        have hdiv : (i + 1) / 2 = i / 2 := by omega
        simp only [sacPhaseQuery, hfl, sacPhaseStep, ↓reduceIte, pdaApplyStack, hle', hmod', hdiv,
          Nat.add_assoc]
      · obtain rfl : i = 2 * bs.length := by omega
        have hend : y[outStart + 2 * bs.length]? = some false := sacInput_outEnd
        have hgt : ¬2 * bs.length + 1 ≤ 2 * bs.length := by omega
        have hval : natValBits (bs.take (2 * bs.length / 2)) = w := by
          rw [Nat.mul_div_right _ (by decide), List.take_length]; exact natValBits_bits w
        simp only [sacPhaseQuery, hend, sacPhaseStep, Option.some.injEq, Bool.false_eq_true,
          ↓reduceIte, pdaApplyStack, hgt, hval, s3]
    · simp only [hmod, show ¬(1 : ℕ) = 0 by decide, ↓reduceIte]
      rw [sacEval_step_of_lt (by simp) (by simp), sacEvalQuery_of_lt (by simp)]
      have hj : i / 2 < bs.length := by omega
      have heq : outStart + i = outStart + 2 * (i / 2) + 1 := by omega
      have hbit : y[outStart + i]? = some bs[i / 2] := by rw [heq]; exact sacInput_outBit hj
      have hle' : i + 1 ≤ 2 * bs.length := by omega
      have hmod' : (i + 1) % 2 = 0 := by omega
      have hdiv : (i + 1) / 2 = i / 2 + 1 := by omega
      have hpow : 2 * 2 ^ (i / 2) = 2 ^ (i / 2 + 1) := by rw [pow_succ']
      simp only [sacPhaseQuery, hbit, sacPhaseStep, pdaApplyStack, hle', hmod', hdiv, Nat.add_assoc]
      cases hbv : bs[i / 2] <;>
        simp only [hbv, ↓reduceIte, Option.some.injEq, Bool.false_eq_true, hpow,
          natValBits_take_succ bs hj, Nat.add_zero]
  refine replay_of_steps_spec hstep (by simp [f, s1, outStart, natValBits]) (by simp [f])
    fun i hi => ?_
  dsimp only [f, s3]
  by_cases h1 : i ≤ 2 * bs.length
  · obtain ⟨hacc, hpow⟩ := sacReadBits_bounds w (i / 2) (by dsimp only [bs] at *; omega)
    dsimp only [bs] at *
    simp only [h1, ↓reduceIte]
    split_ifs <;> exact sacBounded_mk
  · simp only [h1, ↓reduceIte]
    exact sacBounded_mk

private theorem replay_seekGate {x : List Bool} {C : Circuit Unbounded.signature x.length 1}
    {k rd B : ℕ} (hk : k < C.size) (hB : 4 * (sacInput x C).length + rd + 20 ≤ B)
    (st : List EvalStackSym) :
    let y := sacInput x C
    let s4 : SacEvalState := ⟨4, x.length, 0, 0, 0, 0, 1, x.length + k, rd, 0, 0, .stay, false⟩
    let s5 : SacEvalState :=
      ⟨5, x.length, 0, gateOff C k, 0, 0, 1, x.length + k, rd, 0, 0, .stay, false⟩
    ∃ L ≤ (gatesBits C).length + 1,
      (∀ cs : List Bool, cs.length = L → sacEvalMachine.replay y cs s4 st = (s5, st)) ∧
      (∀ cs : List Bool, cs.length ≤ L → SacBounded B (sacEvalMachine.replay y cs s4 st).1) := by
  intro y s4 s5
  have hB' : 4 * y.length + rd + 20 ≤ B := hB
  have hlenY : 4 * x.length + 2 + 2 * (gatesBits C).length + 1 ≤ y.length :=
    sacInput_gates_length_le x C
  have hsize_le : C.size ≤ y.length := sacInput_size_le
  have hskip : ∀ j ≤ k, ∃ L ≤ gateOff C j,
      (∀ cs : List Bool, cs.length = L →
        sacEvalMachine.replay y cs s4 st =
          (⟨4, x.length, gateOff C j, 0, j, 0, 1, x.length + k, rd, 0, 0, .stay, false⟩, st)) ∧
      (∀ cs : List Bool, cs.length ≤ L → SacBounded B (sacEvalMachine.replay y cs s4 st).1) := by
    intro j hj
    induction j with
    | zero =>
      refine ⟨0, Nat.zero_le _, ?_⟩
      simpa only [gateOff_zero] using sacReplay_zero (y := y) (st0 := st)
        (s0 := s4) (B := B) sacBounded_mk
    | succ j ih =>
      obtain ⟨L₁, hL₁, hrep₁, hbd₁⟩ := ih (by omega)
      have hj_lt : j < C.size := by omega
      have hlt : j < C.code.1.length := C.length_code_fst.symm ▸ hj_lt
      set eLen := (Circuit.encGate Unbounded.encOp C.code.1[j]).length
      let f (i : ℕ) : SacEvalState × List EvalStackSym :=
        if i ≤ eLen then
          (⟨4, x.length, gateOff C j + 2 * i, 0, j, 0, 1, x.length + k, rd, 0, 0, .stay, false⟩, st)
        else
          (⟨4, x.length, gateOff C (j + 1), 0, j + 1, 0, 1, x.length + k, rd, 0, 0, .stay, false⟩,
            st)
      have hstep : ∀ i < eLen + 1, ∀ b, sacEvalMachine.step y (f i).1 (f i).2 b = f (i + 1) := by
        intro i hi b
        have hle : i ≤ eLen := by omega
        have hne : j ≠ x.length + k - x.length := by omega
        simp only [f, hle, ↓reduceIte]
        rw [sacEval_step_of_lt (by simp) (by simp), sacEvalQuery_of_lt (by simp)]
        by_cases hq : i < eLen
        · have hfl : y[4 * x.length + 2 + 2 * (gateOff C j + 2 * i) + 1]? = some true :=
            sacInput_gateFrameFlag hj_lt hq
          have hle' : i + 1 ≤ eLen := by omega
          simp only [sacPhaseQuery, hfl, sacPhaseStep, hne, ↓reduceIte, pdaApplyStack, hle']
          congr 2
        · obtain rfl : i = eLen := by omega
          have hend : y[4 * x.length + 2 + 2 * (gateOff C j + 2 * eLen) + 1]? = some false :=
            sacInput_gateFrameEnd hj_lt
          have hgt : ¬eLen + 1 ≤ eLen := by omega
          have hsucc : gateOff C (j + 1) = gateOff C j + (2 * eLen + 1) := gateOff_succ C hj_lt
          simp only [sacPhaseQuery, hend, sacPhaseStep, hne, Option.some.injEq, Bool.false_eq_true,
            ↓reduceIte, pdaApplyStack, hgt]
          congr 2; omega
      have hsucc : gateOff C (j + 1) = gateOff C j + (2 * eLen + 1) := gateOff_succ C hj_lt
      have hgo_le : gateOff C (j + 1) ≤ (gatesBits C).length := gateOff_le C (by omega)
      obtain ⟨h2_eq, h2_bd⟩ := replay_of_steps_spec (B := B) hstep
        (s0 := ⟨4, x.length, gateOff C j, 0, j, 0, 1, x.length + k, rd, 0, 0, .stay, false⟩)
        (st0 := st)
        (sEnd := ⟨4, x.length, gateOff C (j + 1), 0, j + 1, 0, 1, x.length + k, rd, 0, 0,
          .stay, false⟩) (stEnd := st)
        (by simp [f]) (by simp [f]) fun i hi => by
          dsimp only [f]
          split_ifs <;> exact sacBounded_mk
      exact ⟨L₁ + (eLen + 1), by omega, sacReplay_append hrep₁ hbd₁ h2_eq h2_bd⟩
  obtain ⟨L₁, hL₁, hrep₁, hbd₁⟩ := hskip k le_rfl
  have hgo_le : gateOff C k ≤ (gatesBits C).length := gateOff_le C hk.le
  refine ⟨L₁ + 1, by omega, sacReplay_snoc_step hrep₁ hbd₁ (sEnd := s5) (fun _ => by
    rw [sacEval_step_of_lt (by simp) (by simp)]
    simp only [sacPhaseStep, Nat.add_sub_cancel_left, ↓reduceIte, pdaApplyStack, s5])
    sacBounded_mk⟩

private theorem replay_readOp {x : List Bool} {C : Circuit Unbounded.signature x.length 1}
    {k rd B : ℕ} (hk : k < C.size) (hB : 4 * (sacInput x C).length + rd + 20 ≤ B)
    (st : List EvalStackSym) :
    let y := sacInput x C
    let g := C.code.1[k]'(C.length_code_fst ▸ hk)
    let s5 : SacEvalState :=
      ⟨5, x.length, 0, gateOff C k, 0, 0, 1, x.length + k, rd, 0, 0, .stay, false⟩
    let sMid : SacEvalState :=
      ⟨5, x.length, 2 * g.1.toNat, gateOff C k, g.1.toNat, 0, 1, x.length + k, rd, 0, 0, .stay,
        false⟩
    (∀ cs : List Bool, cs.length = g.1.toNat → sacEvalMachine.replay y cs s5 st = (sMid, st)) ∧
    (∀ cs : List Bool, cs.length ≤ g.1.toNat →
      SacBounded B (sacEvalMachine.replay y cs s5 st).1) := by
  intro y g s5 sMid
  have hB' : 4 * y.length + rd + 20 ≤ B := hB
  have hlenY := sacInput_gates_length_le x C
  have hsize_le : C.size ≤ y.length := sacInput_size_le
  have hgo_le := gateOff_encGate_le C hk
  have hop_le := encOp_length_le_encGate g
  let f (i : ℕ) : SacEvalState × List EvalStackSym :=
    (⟨5, x.length, 2 * i, gateOff C k, i, 0, 1, x.length + k, rd, 0, 0, .stay, false⟩, st)
  have hstep : ∀ i < g.1.toNat, ∀ b, sacEvalMachine.step y (f i).1 (f i).2 b = f (i + 1) := by
    intro i hi b
    dsimp only [f]
    rw [sacEval_step_of_lt (by simp) (by simp), sacEvalQuery_of_lt (by simp)]
    have htr : y[sacGateBit x.length (gateOff C k) (2 * i)]? = some true :=
      sacInput_opTrue hk hi
    simp only [sacPhaseQuery, htr, sacPhaseStep, ↓reduceIte, pdaApplyStack]
    congr 2
  refine replay_of_steps_spec hstep rfl rfl fun i hi => ?_
  dsimp only [f, y, g] at *
  exact sacBounded_mk

private theorem replay_readGateWire {x : List Bool} {C : Circuit Unbounded.signature x.length 1}
    {k r mode cw rd B : ℕ} (hk : k < C.size)
    (hr : r < (C.code.1[k]'(C.length_code_fst ▸ hk)).2.length)
    (hmode : mode ≤ 3) (hcw : cw ≤ 2 * (sacInput x C).length)
    (hB : 4 * (sacInput x C).length + rd + 20 ≤ B) (st : List EvalStackSym) :
    let y := sacInput x C
    let g := C.code.1[k]'(C.length_code_fst ▸ hk)
    let w := g.2[r]
    let sStart : SacEvalState :=
      ⟨6, x.length, wireOff g r, gateOff C k, mode, 0, 1, cw, rd, 0, 0, .stay, false⟩
    let sEnd : SacEvalState :=
      ⟨6, x.length, wireOff g r + 2 * (encNat w).length, gateOff C k, mode, w,
        2 ^ (encNat w).length, cw, rd, 0, 0, .stay, false⟩
    (∀ cs : List Bool, cs.length = 2 * (encNat w).length →
      sacEvalMachine.replay y cs sStart st = (sEnd, st)) ∧
    (∀ cs : List Bool, cs.length ≤ 2 * (encNat w).length →
      SacBounded B (sacEvalMachine.replay y cs sStart st).1) := by
  intro y g w sStart sEnd
  have hB' : 4 * y.length + rd + 20 ≤ B := hB
  have hcw' : cw ≤ 2 * y.length := hcw
  set bs := encNat w
  have hlenY : 4 * x.length + 2 + 2 * (gatesBits C).length + 1 ≤ y.length :=
    sacInput_gates_length_le x C
  have hsize_le : C.size ≤ y.length := sacInput_size_le
  have hgo_le : gateOff C k + 2 * (Circuit.encGate Unbounded.encOp g).length + 1 ≤
      (gatesBits C).length := gateOff_encGate_le C hk
  have hr' : r < g.2.length := hr
  have hwo_le : wireOff g r + 2 * bs.length + 1 ≤ (Circuit.encGate Unbounded.encOp g).length := by
    have h1 : wireOff g (r + 1) = wireOff g r + (2 * bs.length + 1) := wireOff_succ g hr'
    have h2 := wireOff_le g (by omega : r + 1 ≤ g.2.length); omega
  have hcode : Program.IsCodeFrom Unbounded.signature x.length 0 C.code.1 :=
    Program.isSome_ofCode_iff.mp (by rw [Circuit.code, Program.ofCode_code]; rfl)
  have hw_lt : w < x.length + k := by
    have hget := hcode.getElem k (C.length_code_fst.symm ▸ hk)
    have hmem := List.getElem_mem hr
    have := hget.2 w hmem; omega
  have hw_le : w ≤ 2 * y.length := by omega
  let f (i : ℕ) : SacEvalState × List EvalStackSym :=
    if i % 2 = 0 then
      (⟨6, x.length, wireOff g r + i, gateOff C k, mode, natValBits (bs.take (i / 2)),
        2 ^ (i / 2), cw, rd, 0, 0, .stay, false⟩, st)
    else
      (⟨7, x.length, wireOff g r + i, gateOff C k, mode, natValBits (bs.take (i / 2)),
        2 ^ (i / 2), cw, rd, 0, 0, .stay, false⟩, st)
  have hstep : ∀ i < 2 * bs.length, ∀ b, sacEvalMachine.step y (f i).1 (f i).2 b = f (i + 1) := by
    intro i hi b
    dsimp only [f]
    rcases Nat.mod_two_eq_zero_or_one i with hmod | hmod
    · simp only [hmod, ↓reduceIte]
      rw [sacEval_step_of_lt (by simp) (by simp), sacEvalQuery_of_lt (by simp)]
      have hj : i / 2 < bs.length := by omega
      have heq : wireOff g r + i = wireOff g r + 2 * (i / 2) := by omega
      have hfl : y[sacGateBit x.length (gateOff C k) (wireOff g r + i)]? = some true := by
        rw [heq]; exact sacInput_wireFlag hk hr hj
      have hmod' : (i + 1) % 2 ≠ 0 := by omega
      have hdiv : (i + 1) / 2 = i / 2 := by omega
      simp only [sacPhaseQuery, hfl, sacPhaseStep, ↓reduceIte, pdaApplyStack, hmod', hdiv,
        Nat.add_assoc]
    · simp only [hmod, show ¬(1 : ℕ) = 0 by decide, ↓reduceIte]
      rw [sacEval_step_of_lt (by simp) (by simp), sacEvalQuery_of_lt (by simp)]
      have hj : i / 2 < bs.length := by omega
      have heq : wireOff g r + i = wireOff g r + 2 * (i / 2) + 1 := by omega
      have hbit : y[sacGateBit x.length (gateOff C k) (wireOff g r + i)]? = some bs[i / 2] := by
        rw [heq]; exact sacInput_wireBit hk hr hj
      have hmod' : (i + 1) % 2 = 0 := by omega
      have hdiv : (i + 1) / 2 = i / 2 + 1 := by omega
      have hpow : 2 * 2 ^ (i / 2) = 2 ^ (i / 2 + 1) := by rw [pow_succ']
      simp only [sacPhaseQuery, hbit, sacPhaseStep, pdaApplyStack, hmod', hdiv, Nat.add_assoc]
      cases hbv : bs[i / 2] <;>
        simp only [hbv, ↓reduceIte, Option.some.injEq, Bool.false_eq_true, hpow,
          natValBits_take_succ bs hj, Nat.add_zero]
  have hfEnd : f (2 * bs.length) = (sEnd, st) := by
    have hdiv : 2 * bs.length / 2 = bs.length := Nat.mul_div_right bs.length (by decide)
    have hval : natValBits (bs.take bs.length) = w := by
      rw [List.take_length]; exact natValBits_bits w
    dsimp only [f, sEnd]
    simp only [Nat.mul_mod_right, ↓reduceIte, hdiv, hval]
    rfl
  refine replay_of_steps_spec hstep (by simp [f, sStart, natValBits]) hfEnd fun i hi => ?_
  obtain ⟨hacc, hpow⟩ := sacReadBits_bounds w (i / 2) (by dsimp only [bs] at *; omega)
  dsimp only [f, y, g, bs] at *
  split_ifs <;> exact sacBounded_mk

private theorem replay_orSkipWire {x : List Bool} {C : Circuit Unbounded.signature x.length 1}
    {k r rem cw rd B : ℕ} (hk : k < C.size)
    (hr : r < (C.code.1[k]'(C.length_code_fst ▸ hk)).2.length)
    (hrem : rem ≤ (C.code.1[k]'(C.length_code_fst ▸ hk)).2.length)
    (hcw : cw ≤ 2 * (sacInput x C).length)
    (hB : 4 * (sacInput x C).length + rd + 20 ≤ B) (st : List EvalStackSym) :
    let y := sacInput x C
    let g := C.code.1[k]'(C.length_code_fst ▸ hk)
    let w := g.2[r]
    let s10 : SacEvalState :=
      ⟨10, x.length, wireOff g r, gateOff C k, rem, 0, 1, cw, rd, 0, 0, .stay, false⟩
    let s9 : SacEvalState :=
      ⟨9, x.length, wireOff g (r + 1), gateOff C k, rem - 1, 0, 1, cw, rd, 0, 0, .stay, false⟩
    (∀ cs : List Bool, cs.length = (encNat w).length + 1 →
      sacEvalMachine.replay y cs s10 st = (s9, st)) ∧
    (∀ cs : List Bool, cs.length ≤ (encNat w).length + 1 →
      SacBounded B (sacEvalMachine.replay y cs s10 st).1) := by
  intro y g w s10 s9
  have hB' : 4 * y.length + rd + 20 ≤ B := hB
  have hcw' : cw ≤ 2 * y.length := hcw
  set bs := encNat w
  have hlenY := sacInput_gates_length_le x C
  have hgo_le := gateOff_encGate_le C hk
  have hr' : r < g.2.length := hr
  have hrem' : rem ≤ g.2.length := hrem
  have hwo_le : wireOff g (r + 1) ≤ (Circuit.encGate Unbounded.encOp g).length :=
    wireOff_le g (by omega)
  have hwo_succ : wireOff g (r + 1) = wireOff g r + (2 * bs.length + 1) := wireOff_succ g hr'
  have hrem_le : g.2.length ≤ (Circuit.encGate Unbounded.encOp g).length := by
    have h1 := SizedListEncoding.length_le (encA := encNat) (encL := encList encNat) g.2
    enc_len [Circuit.encGate]
  let f (i : ℕ) : SacEvalState × List EvalStackSym :=
    if i ≤ bs.length then
      (⟨10, x.length, wireOff g r + 2 * i, gateOff C k, rem, 0, 1, cw, rd, 0, 0, .stay, false⟩, st)
    else (s9, st)
  have hstep : ∀ i < bs.length + 1, ∀ b, sacEvalMachine.step y (f i).1 (f i).2 b = f (i + 1) := by
    intro i hi b
    have hle : i ≤ bs.length := by omega
    simp only [f, hle, ↓reduceIte]
    rw [sacEval_step_of_lt (by simp) (by simp), sacEvalQuery_of_lt (by simp)]
    by_cases hlt : i < bs.length
    · have hfl : y[sacGateBit x.length (gateOff C k) (wireOff g r + 2 * i)]? = some true :=
        sacInput_wireFlag hk hr hlt
      have hle' : i + 1 ≤ bs.length := by omega
      simp only [sacPhaseQuery, hfl, sacPhaseStep, ↓reduceIte, pdaApplyStack, hle']
      congr 2
    · obtain rfl : i = bs.length := by omega
      have hend : y[sacGateBit x.length (gateOff C k) (wireOff g r + 2 * bs.length)]? =
          some false := sacInput_wireEnd hk hr
      have hgt : ¬bs.length + 1 ≤ bs.length := by omega
      simp only [sacPhaseQuery, hend, sacPhaseStep, Option.some.injEq, Bool.false_eq_true,
        ↓reduceIte, pdaApplyStack, hgt, s9]
      congr 2; omega
  refine replay_of_steps_spec hstep (by simp [f, s10]) (by simp [f]) fun i hi => ?_
  dsimp only [f, s9, y, g] at *
  split_ifs <;> exact sacBounded_mk

private theorem replay_pushBits_gen (input : List Bool) (B : ℕ)
    (mkState : ℕ → PdaNext → SacEvalState) (sEnd : SacEvalState) (endPfx : List EvalStackSym)
    (hbd_end : SacBounded B sEnd)
    (hbd_mid : ∀ m pend, m ≤ B → SacBounded B (mkState m pend))
    (hstep0 : ∀ st pend, pend ≠ .halt → ∀ b,
      sacEvalMachine.step input (mkState 0 pend) st b = (sEnd, endPfx ++ st))
    (hstepS : ∀ m st pend, pend ≠ .halt → ∀ b,
      let sym : EvalStackSym := if (m + 1) % 2 = 1 then .one else .zero
      sacEvalMachine.step input (mkState (m + 1) pend) st b =
        (mkState ((m + 1) / 2) (.push sym), sym :: st)) :
    ∀ (m : ℕ) (st : List EvalStackSym) (_hm : m ≤ B) (pend : PdaNext) (_hp : pend ≠ .halt),
      (∀ cs : List Bool, cs.length = Nat.size m + 1 →
        sacEvalMachine.replay input cs (mkState m pend) st =
          (sEnd, endPfx ++ natStackBits m ++ st)) ∧
      (∀ cs : List Bool, cs.length ≤ Nat.size m + 1 →
        SacBounded B (sacEvalMachine.replay input cs (mkState m pend) st).1) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro st hm pend hp
    cases m with
    | zero =>
      refine ⟨fun cs hcs => ?_, fun cs hcs => ?_⟩
      · rcases List.length_eq_one_iff.mp (by simpa using hcs) with ⟨b, rfl⟩
        rw [PushdownQueryMachine.replay_cons, PushdownQueryMachine.replay_nil, hstep0 st pend hp b]
        simp only [natStackBits, List.append_nil]
      · cases cs with
        | nil =>
          rw [PushdownQueryMachine.replay_nil]
          exact hbd_mid 0 pend hm
        | cons b cs =>
          have hnil : cs = [] := List.eq_nil_of_length_eq_zero
            (by simp only [List.length_cons, Nat.size_zero, zero_add] at hcs; omega)
          subst hnil
          rw [PushdownQueryMachine.replay_cons, PushdownQueryMachine.replay_nil,
            hstep0 st pend hp b]
          exact hbd_end
    | succ m =>
      have hdiv_lt : (m + 1) / 2 < m + 1 := Nat.div_lt_self (Nat.succ_pos m) (by decide)
      have hsz : Nat.size (m + 1) = Nat.size ((m + 1) / 2) + 1 := nat_size_succ_eq m
      let sym : EvalStackSym := if (m + 1) % 2 = 1 then .one else .zero
      obtain ⟨hih_eq, hih_bd⟩ := ih ((m + 1) / 2) hdiv_lt (sym :: st) (by omega) (.push sym)
        (by simp)
      refine ⟨fun cs hcs => ?_, fun cs hcs => ?_⟩
      · cases cs with
        | nil => simp at hcs
        | cons b cs =>
          rw [PushdownQueryMachine.replay_cons, hstepS m st pend hp b,
            hih_eq cs (by simp only [List.length_cons, hsz] at hcs; omega)]
          simp only [natStackBits, sym, List.append_assoc, List.cons_append, List.nil_append]
      · cases cs with
        | nil =>
          rw [PushdownQueryMachine.replay_nil]
          exact hbd_mid (m + 1) pend hm
        | cons b cs =>
          rw [PushdownQueryMachine.replay_cons, hstepS m st pend hp b]
          exact hih_bd cs (by simp only [List.length_cons, hsz] at hcs; omega)

private theorem replay_pushDepth (input : List Bool) (n cw rd pw B : ℕ)
    (hB : 14 ≤ B ∧ n ≤ B ∧ cw ≤ B ∧ rd ≤ B ∧ pw ≤ B) :
    ∀ (m : ℕ) (st : List EvalStackSym) (_hm : m ≤ B) (pend : PdaNext) (_hp : pend ≠ .halt),
      let s0 : SacEvalState := ⟨11, n, 0, 0, 0, 0, 1, cw, rd, pw, m, pend, false⟩
      let s1 : SacEvalState := ⟨12, n, 0, 0, 0, 0, 1, cw, rd, pw, 0, .push .mid, false⟩
      (∀ cs : List Bool, cs.length = Nat.size m + 1 →
        sacEvalMachine.replay input cs s0 st = (s1, .mid :: natStackBits m ++ st)) ∧
      (∀ cs : List Bool, cs.length ≤ Nat.size m + 1 →
        SacBounded B (sacEvalMachine.replay input cs s0 st).1) :=
  replay_pushBits_gen input B
    (fun m pend => ⟨11, n, 0, 0, 0, 0, 1, cw, rd, pw, m, pend, false⟩)
    ⟨12, n, 0, 0, 0, 0, 1, cw, rd, pw, 0, .push .mid, false⟩ [.mid]
    sacBounded_mk (fun _ _ _ => sacBounded_mk)
    (fun _ _ hp _ => by
      rw [sacEval_step_of_lt hp (by simp)]
      simp [sacPhaseStep, pdaApplyStack])
    (fun m _ _ hp _ => by
      rw [sacEval_step_of_lt hp (by simp)]
      have hne : m + 1 ≠ 0 := Nat.succ_ne_zero m
      simp only [sacPhaseStep, hne, ↓reduceIte]; split_ifs <;> rfl)

private theorem replay_pushWire (input : List Bool) (n cw rd B : ℕ)
    (hB : 14 ≤ B ∧ n ≤ B ∧ cw ≤ B ∧ rd ≤ B) :
    ∀ (m : ℕ) (st : List EvalStackSym) (_hm : m ≤ B) (pend : PdaNext) (_hp : pend ≠ .halt),
      let s0 : SacEvalState := ⟨12, n, 0, 0, 0, 0, 1, cw, rd, m, 0, pend, false⟩
      let s1 : SacEvalState := ⟨3, n, 0, 0, 0, 0, 1, cw, rd, 0, 0, .stay, false⟩
      (∀ cs : List Bool, cs.length = Nat.size m + 1 →
        sacEvalMachine.replay input cs s0 st = (s1, natStackBits m ++ st)) ∧
      (∀ cs : List Bool, cs.length ≤ Nat.size m + 1 →
        SacBounded B (sacEvalMachine.replay input cs s0 st).1) :=
  replay_pushBits_gen input B
    (fun m pend => ⟨12, n, 0, 0, 0, 0, 1, cw, rd, m, 0, pend, false⟩)
    ⟨3, n, 0, 0, 0, 0, 1, cw, rd, 0, 0, .stay, false⟩ []
    sacBounded_mk (fun _ _ _ => sacBounded_mk)
    (fun _ _ hp _ => by
      rw [sacEval_step_of_lt hp (by simp)]
      simp [sacPhaseStep, pdaApplyStack])
    (fun m _ _ hp _ => by
      rw [sacEval_step_of_lt hp (by simp)]
      have hne : m + 1 ≠ 0 := Nat.succ_ne_zero m
      simp only [sacPhaseStep, hne, ↓reduceIte]; split_ifs <;> rfl)

private def isBitSym : EvalStackSym → Prop
  | .zero => True
  | .one => True
  | _ => False

private def foldStackBits (acc : ℕ) : List EvalStackSym → ℕ
  | [] => acc
  | .zero :: l => foldStackBits (2 * acc) l
  | .one :: l => foldStackBits (2 * acc + 1) l
  | _ :: _ => acc

private theorem foldStackBits_append (acc : ℕ) {l₁ l₂ : List EvalStackSym}
    (hl₁ : ∀ s ∈ l₁, isBitSym s) :
    foldStackBits acc (l₁ ++ l₂) = foldStackBits (foldStackBits acc l₁) l₂ := by
  induction l₁ generalizing acc with
  | nil => rfl
  | cons s l₁ ih =>
    have hs : isBitSym s := hl₁ s (by simp)
    have hl : ∀ t ∈ l₁, isBitSym t := fun t ht => hl₁ t (by simp [ht])
    cases s with
    | zero => exact ih (2 * acc) hl
    | one => exact ih (2 * acc + 1) hl
    | mid | sep => exact hs.elim

private theorem natStackBits_isBitSym (m : ℕ) : ∀ s ∈ natStackBits m, isBitSym s := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    cases m with
    | zero => simp [natStackBits]
    | succ m =>
      have hdiv : (m + 1) / 2 < m + 1 := Nat.div_lt_self (Nat.succ_pos m) (by decide)
      intro s hs
      rw [natStackBits, List.mem_append, List.mem_singleton] at hs
      rcases hs with h | rfl
      · exact ih _ hdiv s h
      · split_ifs <;> trivial

private theorem foldStackBits_natStackBits (m : ℕ) : foldStackBits 0 (natStackBits m) = m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    cases m with
    | zero => simp [natStackBits, foldStackBits]
    | succ m =>
      have hdiv : (m + 1) / 2 < m + 1 := Nat.div_lt_self (Nat.succ_pos m) (by decide)
      rw [natStackBits, foldStackBits_append 0 (natStackBits_isBitSym _), ih _ hdiv]
      split_ifs with h <;> simp [foldStackBits] <;> omega

private theorem le_foldStackBits (acc : ℕ) {l : List EvalStackSym} (hl : ∀ s ∈ l, isBitSym s) :
    acc ≤ foldStackBits acc l := by
  induction l generalizing acc with
  | nil => exact le_rfl
  | cons s l ih =>
    have hs := hl s (by simp)
    have hl' : ∀ t ∈ l, isBitSym t := fun t ht => hl t (by simp [ht])
    cases s with
    | zero => exact (by omega : acc ≤ 2 * acc).trans (ih (2 * acc) hl')
    | one => exact (by omega : acc ≤ 2 * acc + 1).trans (ih (2 * acc + 1) hl')
    | mid | sep => exact hs.elim

private theorem replay_popBits_gen (input : List Bool) (B : ℕ) (sepSym : EvalStackSym)
    (mkState : ℕ → PdaNext → SacEvalState) (mkEnd : ℕ → SacEvalState)
    (hbd_mid : ∀ acc pend, acc ≤ B → SacBounded B (mkState acc pend))
    (hbd_end : ∀ acc, acc ≤ B → SacBounded B (mkEnd acc))
    (hph : ∀ acc pend, (mkState acc pend).phase < 15)
    (hpend_mk : ∀ acc pend, (mkState acc pend).pending = pend)
    (hpend_mid : ∀ acc, (mkState acc .pop).pending = .pop)
    (hpend_end : ∀ acc, (mkEnd acc).pending = .pop)
    (hstep_nil : ∀ acc pend b,
      sacPhaseStep (mkState acc pend).phase (mkState acc pend)
        input[sacEvalQuery (mkState acc pend)]? (some sepSym) b = mkEnd acc)
    (hstep_zero : ∀ acc pend b,
      sacPhaseStep (mkState acc pend).phase (mkState acc pend)
        input[sacEvalQuery (mkState acc pend)]? (some .zero) b = mkState (2 * acc) .pop)
    (hstep_one : ∀ acc pend b,
      sacPhaseStep (mkState acc pend).phase (mkState acc pend)
        input[sacEvalQuery (mkState acc pend)]? (some .one) b = mkState (2 * acc + 1) .pop)
    (l rest : List EvalStackSym) (hl : ∀ s ∈ l, isBitSym s) :
    ∀ (acc : ℕ) (pend : PdaNext) (_hp : pend ≠ .halt), foldStackBits acc l ≤ B →
      (∀ cs : List Bool, cs.length = l.length + 1 →
        sacEvalMachine.replay input cs (mkState acc pend) (l ++ sepSym :: rest) =
          (mkEnd (foldStackBits acc l), rest)) ∧
      (∀ cs : List Bool, cs.length ≤ l.length + 1 →
        SacBounded B
          (sacEvalMachine.replay input cs (mkState acc pend) (l ++ sepSym :: rest)).1) := by
  have hpopStep : ∀ acc pend sym s' st b, pend ≠ .halt →
      sacPhaseStep (mkState acc pend).phase (mkState acc pend)
        input[sacEvalQuery (mkState acc pend)]? (some sym) b = s' →
      s'.pending = .pop → sacEvalMachine.step input (mkState acc pend) (sym :: st) b = (s', st) :=
    fun acc pend sym s' st b hp hs hp' => by
      rw [sacEval_step_of_lt ((hpend_mk acc pend).symm ▸ hp) (hph acc pend)]
      simp [hs, hp', pdaApplyStack]
  induction l with
  | nil =>
    intro acc pend hp hacc
    have hacc' : acc ≤ B := by simpa only [foldStackBits] using hacc
    refine ⟨fun cs hcs => ?_, fun cs hcs => ?_⟩
    · rcases List.length_eq_one_iff.mp (by simpa using hcs) with ⟨b, rfl⟩
      rw [PushdownQueryMachine.replay_cons, PushdownQueryMachine.replay_nil, List.nil_append,
        hpopStep acc pend sepSym _ rest b hp (hstep_nil acc pend b) (hpend_end acc)]
      rfl
    · cases cs with
      | nil => rw [PushdownQueryMachine.replay_nil]; exact hbd_mid acc pend hacc'
      | cons b cs =>
        have hnil : cs = [] := List.eq_nil_of_length_eq_zero
          (by simp only [List.length_cons, List.length_nil, zero_add] at hcs; omega)
        subst hnil
        rw [PushdownQueryMachine.replay_cons, PushdownQueryMachine.replay_nil, List.nil_append,
          hpopStep acc pend sepSym _ rest b hp (hstep_nil acc pend b) (hpend_end acc)]
        exact hbd_end acc hacc'
  | cons sym l ih =>
    intro acc pend hp hacc
    have hsym := hl sym (by simp)
    have hl' : ∀ t ∈ l, isBitSym t := fun t ht => hl t (by simp [ht])
    have hacc_le : acc ≤ B := (le_foldStackBits acc hl).trans hacc
    have hbit : ∀ (acc' : ℕ), foldStackBits acc (sym :: l) = foldStackBits acc' l →
        (∀ b, sacPhaseStep (mkState acc pend).phase (mkState acc pend)
          input[sacEvalQuery (mkState acc pend)]? (some sym) b = mkState acc' .pop) →
        (∀ cs : List Bool, cs.length = (sym :: l).length + 1 →
          sacEvalMachine.replay input cs (mkState acc pend) ((sym :: l) ++ sepSym :: rest) =
            (mkEnd (foldStackBits acc (sym :: l)), rest)) ∧
        (∀ cs : List Bool, cs.length ≤ (sym :: l).length + 1 →
          SacBounded B
            (sacEvalMachine.replay input cs (mkState acc pend)
              ((sym :: l) ++ sepSym :: rest)).1) := by
      intro acc' hfold hstep1
      have hst : ∀ b, sacEvalMachine.step input (mkState acc pend)
          ((sym :: l) ++ sepSym :: rest) b = (mkState acc' .pop, l ++ sepSym :: rest) :=
        fun b => hpopStep acc pend sym _ _ b hp (hstep1 b) (hpend_mid acc')
      obtain ⟨hih_eq, hih_bd⟩ := ih hl' acc' .pop (by decide) (hfold ▸ hacc)
      refine ⟨fun cs hcs => ?_, fun cs hcs => ?_⟩
      · cases cs with
        | nil => simp at hcs
        | cons b cs =>
          rw [PushdownQueryMachine.replay_cons, hst b, hfold]
          exact hih_eq cs (by simp only [List.length_cons] at hcs ⊢; omega)
      · cases cs with
        | nil => rw [PushdownQueryMachine.replay_nil]; exact hbd_mid acc pend hacc_le
        | cons b cs =>
          rw [PushdownQueryMachine.replay_cons, hst b]
          exact hih_bd cs (by simp only [List.length_cons] at hcs ⊢; omega)
    cases sym with
    | zero => exact hbit (2 * acc) rfl (hstep_zero acc pend)
    | one => exact hbit (2 * acc + 1) rfl (hstep_one acc pend)
    | mid | sep => exact hsym.elim

private theorem replay_popBits_wire (input : List Bool) (n B : ℕ) (hB : 14 ≤ B ∧ n ≤ B)
    (l rest : List EvalStackSym) (hl : ∀ s ∈ l, isBitSym s) :
    ∀ (acc : ℕ) (pend : PdaNext) (_hp : pend ≠ .halt), foldStackBits acc l ≤ B →
      let s0 : SacEvalState := ⟨13, n, 0, 0, 0, 0, 1, acc, 0, 0, 0, pend, false⟩
      let s1 : SacEvalState :=
        ⟨14, n, 0, 0, 0, 0, 1, foldStackBits acc l, 0, 0, 0, .pop, false⟩
      (∀ cs : List Bool, cs.length = l.length + 1 →
        sacEvalMachine.replay input cs s0 (l ++ .mid :: rest) = (s1, rest)) ∧
      (∀ cs : List Bool, cs.length ≤ l.length + 1 →
        SacBounded B (sacEvalMachine.replay input cs s0 (l ++ .mid :: rest)).1) :=
  replay_popBits_gen input B .mid
    (fun acc pend => ⟨13, n, 0, 0, 0, 0, 1, acc, 0, 0, 0, pend, false⟩)
    (fun acc => ⟨14, n, 0, 0, 0, 0, 1, acc, 0, 0, 0, .pop, false⟩)
    (fun _ _ _ => sacBounded_mk) (fun _ _ => sacBounded_mk)
    (fun _ _ => by simp) (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) l rest hl

private theorem replay_popBits_depth (input : List Bool) (n cw B : ℕ)
    (hB : 14 ≤ B ∧ n ≤ B ∧ cw ≤ B) (l rest : List EvalStackSym) (hl : ∀ s ∈ l, isBitSym s) :
    ∀ (acc : ℕ) (pend : PdaNext) (_hp : pend ≠ .halt), foldStackBits acc l ≤ B →
      let s0 : SacEvalState := ⟨14, n, 0, 0, 0, 0, 1, cw, acc, 0, 0, pend, false⟩
      let s1 : SacEvalState :=
        ⟨3, n, 0, 0, 0, 0, 1, cw, foldStackBits acc l, 0, 0, .pop, false⟩
      (∀ cs : List Bool, cs.length = l.length + 1 →
        sacEvalMachine.replay input cs s0 (l ++ .sep :: rest) = (s1, rest)) ∧
      (∀ cs : List Bool, cs.length ≤ l.length + 1 →
        SacBounded B (sacEvalMachine.replay input cs s0 (l ++ .sep :: rest)).1) :=
  replay_popBits_gen input B .sep
    (fun acc pend => ⟨14, n, 0, 0, 0, 0, 1, cw, acc, 0, 0, pend, false⟩)
    (fun acc => ⟨3, n, 0, 0, 0, 0, 1, cw, acc, 0, 0, .pop, false⟩)
    (fun _ _ _ => sacBounded_mk) (fun _ _ => sacBounded_mk)
    (fun _ _ => by simp) (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) l rest hl

private theorem replay_popFrame (input : List Bool) (n w d B : ℕ)
    (hB : 14 ≤ B ∧ n ≤ B ∧ w ≤ B ∧ d ≤ B) (rest : List EvalStackSym) :
    let sPop : SacEvalState := ⟨13, n, 0, 0, 0, 0, 1, 0, 0, 0, 0, .stay, false⟩
    let sEval : SacEvalState := ⟨3, n, 0, 0, 0, 0, 1, w, d, 0, 0, .pop, false⟩
    let st := natStackBits w ++ [.mid] ++ natStackBits d ++ [.sep] ++ rest
    (∀ cs : List Bool, cs.length = Nat.size w + Nat.size d + 2 →
      sacEvalMachine.replay input cs sPop st = (sEval, rest)) ∧
    (∀ cs : List Bool, cs.length ≤ Nat.size w + Nat.size d + 2 →
      SacBounded B (sacEvalMachine.replay input cs sPop st).1) := by
  intro sPop sEval st
  have hst1 : st = natStackBits w ++ .mid :: (natStackBits d ++ .sep :: rest) := by
    simp only [st, List.append_assoc, List.cons_append, List.nil_append]
  have hw_eq := foldStackBits_natStackBits w
  have hd_eq := foldStackBits_natStackBits d
  have hlw := length_natStackBits w
  have hld := length_natStackBits d
  obtain ⟨h1_eq, h1_bd⟩ := replay_popBits_wire input n B ⟨hB.1, hB.2.1⟩ (natStackBits w)
    (natStackBits d ++ .sep :: rest) (natStackBits_isBitSym w) 0 .stay (by decide) (by omega)
  obtain ⟨h2_eq, h2_bd⟩ := replay_popBits_depth input n w B ⟨hB.1, hB.2.1, hB.2.2.1⟩
    (natStackBits d) rest (natStackBits_isBitSym d) 0 .pop (by decide) (by omega)
  rw [hw_eq] at h1_eq
  rw [hd_eq] at h2_eq
  rw [hlw] at h1_eq h1_bd
  rw [hld] at h2_eq h2_bd
  rw [hst1, show Nat.size w + Nat.size d + 2 = (Nat.size w + 1) + (Nat.size d + 1) by omega]
  exact sacReplay_append h1_eq h1_bd h2_eq h2_bd

/-! #### 4.4. Circuit semantics, `orChoose`, macro-step transition, and potential induction -/

private def sacEvalState (n w d : ℕ) (pend : PdaNext) : SacEvalState :=
  ⟨3, n, 0, 0, 0, 0, 1, w, d, 0, 0, pend, false⟩

private def sacWireVal {n : ℕ} (C : Circuit Unbounded.signature n 1) (x : List Bool) (w : ℕ) :
    Bool :=
  (evalCode Unbounded.interpretation false x C.code.1).getD w false

private def sacWireDepth {n : ℕ} (C : Circuit Unbounded.signature n 1) (w : ℕ) : ℕ :=
  if h : w < n + C.size then C.program.wireDepths (Wire.ofNat w h) else 0

private theorem sacWireVal_input {x : List Bool} {C : Circuit Unbounded.signature x.length 1}
    {w : ℕ} (hw : w < x.length) :
    sacWireVal C x w = x[w] := by
  rw [sacWireVal, getD_evalCode_of_lt _ _ _ _ hw, List.getD_eq_getElem _ _ hw]

private theorem sacCode_getElem {n : ℕ} (C : Circuit Unbounded.signature n 1) {k : ℕ}
    (hk : k < C.size) :
    C.code.1[k]'(C.length_code_fst ▸ hk) = (C.program.lines ⟨k, hk⟩).code := by
  have h := Program.code_eq_ofFn_lines C.program
  have hget : C.program.code[k]'(C.program.length_code.symm ▸ hk) =
      (C.program.lines ⟨k, hk⟩).code := by
    simp [h]
  exact hget

private theorem sacGate_length_snd {n : ℕ} (C : Circuit Unbounded.signature n 1) {k : ℕ}
    (hk : k < C.size) :
    (C.code.1[k]'(C.length_code_fst ▸ hk)).2.length =
      Unbounded.signature.Arity (C.code.1[k]'(C.length_code_fst ▸ hk)).1 := by
  simp [sacCode_getElem C hk]

private theorem sacWireDepth_output_le {n : ℕ} (C : Circuit Unbounded.signature n 1) :
    sacWireDepth C (C.outputs 0).toNat ≤ C.depth := by
  rw [sacWireDepth, dite_eq_left (Wire.toNat_lt _), Wire.ofNat_toNat]
  change C.program.wireDepths (C.outputs 0) ≤
    Fin.foldl 1 (fun acc j => max acc (C.program.wireDepths (C.outputs j))) 0
  rw [Fin.foldl_max_eq_max_sup, Nat.zero_max]
  exact Finset.le_sup (f := fun j => C.program.wireDepths (C.outputs j)) (Finset.mem_univ 0)

private theorem sacWireDepth_gate_pos {n : ℕ} (C : Circuit Unbounded.signature n 1) {k : ℕ}
    (hk : k < C.size) :
    0 < sacWireDepth C (n + k) := by
  have hlt : n + k < n + C.size := by omega
  rw [sacWireDepth, dite_eq_left hlt]
  have hof : Wire.ofNat (n + k) hlt = (Wire.gate ⟨k, hk⟩ : Wire n C.size) := by
    have h := Wire.ofNat_toNat (Wire.gate ⟨k, hk⟩ : Wire n C.size)
    simpa only [Wire.toNat_gate] using h
  rw [hof]
  exact C.program.depths_pos ⟨k, hk⟩

private theorem sacWireDepth_child_lt {n : ℕ} (C : Circuit Unbounded.signature n 1) {k : ℕ}
    (hk : k < C.size) {r : ℕ} (hr : r < (C.code.1[k]'(C.length_code_fst ▸ hk)).2.length) :
    let w := (C.code.1[k]'(C.length_code_fst ▸ hk)).2[r]
    w < n + C.size ∧ sacWireDepth C w < sacWireDepth C (n + k) := by
  have hline := sacCode_getElem C hk
  have har : r < Unbounded.signature.Arity (C.program.lines ⟨k, hk⟩).op := by
    simpa only [hline, Line.length_code_snd] using hr
  have hw_eq : (C.code.1[k]'(C.length_code_fst ▸ hk)).2[r] =
      ((C.program.lines ⟨k, hk⟩).wires ⟨r, har⟩).toNat := by
    simp only [hline, Line.code, List.getElem_ofFn]
  have hw_lt : (C.code.1[k]'(C.length_code_fst ▸ hk)).2[r] < n + C.size := by
    rw [hw_eq]; exact Wire.toNat_lt _
  refine ⟨hw_lt, ?_⟩
  have hlt : n + k < n + C.size := by omega
  rw [sacWireDepth, dite_eq_left hw_lt, sacWireDepth, dite_eq_left hlt]
  have hofG : Wire.ofNat (n + k) hlt = (Wire.gate ⟨k, hk⟩ : Wire n C.size) := by
    have h := Wire.ofNat_toNat (Wire.gate ⟨k, hk⟩ : Wire n C.size)
    simpa only [Wire.toNat_gate] using h
  have hofC : Wire.ofNat (C.code.1[k]'(C.length_code_fst ▸ hk)).2[r] hw_lt =
      (C.program.lines ⟨k, hk⟩).wires ⟨r, har⟩ := by
    simp only [hw_eq, Wire.ofNat_toNat]
  rw [hofG, hofC]
  exact C.program.wireDepths_lines_lt ⟨k, hk⟩ ⟨r, har⟩

private theorem sacWireVal_gate {x : List Bool} {C : Circuit Unbounded.signature x.length 1}
    {k : ℕ} (hk : k < C.size) :
    let g := C.code.1[k]'(C.length_code_fst ▸ hk)
    sacWireVal C x (x.length + k) =
      Unbounded.interpretation g.1 fun a => g.2[a.val]?.elim false (sacWireVal C x) := by
  have hcode : Program.IsCodeFrom Unbounded.signature x.length 0 C.code.1 :=
    Program.isSome_ofCode_iff.mp (by rw [Circuit.code, Program.ofCode_code]; rfl)
  have hlt : k < C.code.1.length := C.length_code_fst.symm ▸ hk
  exact getD_evalCode Unbounded.interpretation false x hcode (List.getElem?_eq_getElem hlt)

private theorem sacWireVal_gate_not {x : List Bool} {C : Circuit Unbounded.signature x.length 1}
    {k wi : ℕ} (hk : k < C.size)
    (hop : (C.code.1[k]'(C.length_code_fst ▸ hk)).1 = .not)
    (h0 : (C.code.1[k]'(C.length_code_fst ▸ hk)).2[0]? = some wi) :
    sacWireVal C x (x.length + k) = !sacWireVal C x wi := by
  have h := sacWireVal_gate (x := x) (C := C) hk
  dsimp only at h
  rw [h]
  generalize hg : C.code.1[k]'(C.length_code_fst ▸ hk) = g at hop h0 ⊢
  rcases g with ⟨op, ws⟩
  dsimp only at hop h0 ⊢
  cases hop
  simp [h0]

private theorem sacWireVal_gate_and {x : List Bool} {C : Circuit Unbounded.signature x.length 1}
    {k m : ℕ} (hk : k < C.size)
    (hop : (C.code.1[k]'(C.length_code_fst ▸ hk)).1 = .and m) :
    sacWireVal C x (x.length + k) = true ↔
      ∀ r < m, (C.code.1[k]'(C.length_code_fst ▸ hk)).2[r]?.elim false (sacWireVal C x) = true := by
  have h := sacWireVal_gate (x := x) (C := C) hk
  dsimp only at h
  rw [h]
  generalize hg : C.code.1[k]'(C.length_code_fst ▸ hk) = g at hop ⊢
  rcases g with ⟨op, ws⟩
  dsimp only at hop ⊢
  cases hop
  simp only [Unbounded.interpretation_and, decide_eq_true_eq]
  exact ⟨fun H r hr => H ⟨r, hr⟩, fun H a => H a.val a.isLt⟩

private theorem sacWireVal_gate_or {x : List Bool} {C : Circuit Unbounded.signature x.length 1}
    {k m : ℕ} (hk : k < C.size)
    (hop : (C.code.1[k]'(C.length_code_fst ▸ hk)).1 = .or m) :
    sacWireVal C x (x.length + k) = true ↔
      ∃ r < m, (C.code.1[k]'(C.length_code_fst ▸ hk)).2[r]?.elim false (sacWireVal C x) = true := by
  have h := sacWireVal_gate (x := x) (C := C) hk
  dsimp only at h
  rw [h]
  generalize hg : C.code.1[k]'(C.length_code_fst ▸ hk) = g at hop ⊢
  rcases g with ⟨op, ws⟩
  dsimp only at hop ⊢
  cases hop
  simp only [Unbounded.interpretation_or, decide_eq_true_eq]
  exact ⟨fun ⟨a, ha⟩ => ⟨a.val, a.isLt, ha⟩, fun ⟨r, hr, h⟩ => ⟨⟨r, hr⟩, h⟩⟩

private theorem sacEval_step_phase6_core {x : List Bool}
    {C : Circuit Unbounded.signature x.length 1} {k r mode cw rd : ℕ} (hk : k < C.size)
    (hr : r < (C.code.1[k]'(C.length_code_fst ▸ hk)).2.length)
    (st : List EvalStackSym) (b : Bool) :
    let g := C.code.1[k]'(C.length_code_fst ▸ hk)
    let w := g.2[r]'hr
    let s6 : SacEvalState :=
      ⟨6, x.length, wireOff g r + 2 * (encNat w).length, gateOff C k, mode, w,
        2 ^ (encNat w).length, cw, rd, 0, 0, .stay, false⟩
    sacEvalMachine.step (sacInput x C) s6 st b =
      let s' := sacPhaseStep 6 s6 (some false) st.head? b
      (s', pdaApplyStack s'.pending st) := by
  intro g w s6
  rw [sacEval_step_of_lt (by simp [s6]) (by simp [s6]), sacEvalQuery_of_lt (by simp [s6])]
  simp only [s6, sacPhaseQuery, g, w, sacInput_wireEnd (x := x) hk hr]

private theorem sacEval_step_phase6_mode0 {x : List Bool}
    {C : Circuit Unbounded.signature x.length 1} {k r cw rd : ℕ} (hk : k < C.size)
    (hr : r < (C.code.1[k]'(C.length_code_fst ▸ hk)).2.length)
    (st : List EvalStackSym) (b : Bool) :
    sacEvalMachine.step (sacInput x C)
      ⟨6, x.length,
        wireOff (C.code.1[k]'(C.length_code_fst ▸ hk)) r +
          2 * (encNat ((C.code.1[k]'(C.length_code_fst ▸ hk)).2[r]'hr)).length,
        gateOff C k, 0, (C.code.1[k]'(C.length_code_fst ▸ hk)).2[r]'hr,
        2 ^ (encNat ((C.code.1[k]'(C.length_code_fst ▸ hk)).2[r]'hr)).length,
        cw, rd, 0, 0, .stay, false⟩ st b =
      (⟨8, x.length, 0, 0, 0, 0, 1, (C.code.1[k]'(C.length_code_fst ▸ hk)).2[r]'hr, rd, 0, 0,
        .stay, false⟩, st) := by
  rw [sacEval_step_phase6_core (mode := 0) hk hr st b]
  rfl

private theorem sacEval_step_phase6_mode1 {x : List Bool}
    {C : Circuit Unbounded.signature x.length 1} {k r cw rd : ℕ} (hk : k < C.size)
    (hr : r < (C.code.1[k]'(C.length_code_fst ▸ hk)).2.length)
    (st : List EvalStackSym) (b : Bool) :
    sacEvalMachine.step (sacInput x C)
      ⟨6, x.length,
        wireOff (C.code.1[k]'(C.length_code_fst ▸ hk)) r +
          2 * (encNat ((C.code.1[k]'(C.length_code_fst ▸ hk)).2[r]'hr)).length,
        gateOff C k, 1, (C.code.1[k]'(C.length_code_fst ▸ hk)).2[r]'hr,
        2 ^ (encNat ((C.code.1[k]'(C.length_code_fst ▸ hk)).2[r]'hr)).length,
        cw, rd, 0, 0, .stay, false⟩ st b =
      (sacEvalState x.length ((C.code.1[k]'(C.length_code_fst ▸ hk)).2[r]'hr) (rd - 1) .stay,
        st) := by
  rw [sacEval_step_phase6_core (mode := 1) hk hr st b]
  rfl

private theorem sacEval_step_phase6_mode2 {x : List Bool}
    {C : Circuit Unbounded.signature x.length 1} {k r cw rd : ℕ} (hk : k < C.size)
    (hr : r < (C.code.1[k]'(C.length_code_fst ▸ hk)).2.length)
    (st : List EvalStackSym) (b : Bool) :
    sacEvalMachine.step (sacInput x C)
      ⟨6, x.length,
        wireOff (C.code.1[k]'(C.length_code_fst ▸ hk)) r +
          2 * (encNat ((C.code.1[k]'(C.length_code_fst ▸ hk)).2[r]'hr)).length,
        gateOff C k, 2, (C.code.1[k]'(C.length_code_fst ▸ hk)).2[r]'hr,
        2 ^ (encNat ((C.code.1[k]'(C.length_code_fst ▸ hk)).2[r]'hr)).length,
        cw, rd, 0, 0, .stay, false⟩ st b =
      (⟨6, x.length, wireOff (C.code.1[k]'(C.length_code_fst ▸ hk)) (r + 1), gateOff C k, 3, 0, 1,
        (C.code.1[k]'(C.length_code_fst ▸ hk)).2[r]'hr, rd, 0, 0, .stay, false⟩, st) := by
  rw [sacEval_step_phase6_core (mode := 2) hk hr st b]
  simp only [sacPhaseStep, Option.some.injEq, Bool.false_eq_true, ↓reduceIte, pdaApplyStack,
    wireOff_succ _ hr, Nat.add_assoc]
  rfl

private theorem sacEval_step_phase6_mode3 {x : List Bool}
    {C : Circuit Unbounded.signature x.length 1} {k r cw rd : ℕ} (hk : k < C.size)
    (hr : r < (C.code.1[k]'(C.length_code_fst ▸ hk)).2.length)
    (st : List EvalStackSym) (b : Bool) :
    sacEvalMachine.step (sacInput x C)
      ⟨6, x.length,
        wireOff (C.code.1[k]'(C.length_code_fst ▸ hk)) r +
          2 * (encNat ((C.code.1[k]'(C.length_code_fst ▸ hk)).2[r]'hr)).length,
        gateOff C k, 3, (C.code.1[k]'(C.length_code_fst ▸ hk)).2[r]'hr,
        2 ^ (encNat ((C.code.1[k]'(C.length_code_fst ▸ hk)).2[r]'hr)).length,
        cw, rd, 0, 0, .stay, false⟩ st b =
      (⟨11, x.length, 0, 0, 0, 0, 1, cw, rd - 1, (C.code.1[k]'(C.length_code_fst ▸ hk)).2[r]'hr,
        rd - 1, .push .sep, false⟩, .sep :: st) := by
  rw [sacEval_step_phase6_core (mode := 3) hk hr st b]
  rfl

private theorem replay_orChoose_pick {x : List Bool} {C : Circuit Unbounded.signature x.length 1}
    {k m rd B r : ℕ} (hk : k < C.size)
    (hop : (C.code.1[k]'(C.length_code_fst ▸ hk)).1 = .or m) (hr : r < m)
    (hB : 4 * (sacInput x C).length + rd + 20 ≤ B) (st : List EvalStackSym)
    (b : Bool) (cs' : List Bool) (hpick : m - r = 1 ∨ b = true) :
    let y := sacInput x C
    let g := C.code.1[k]'(C.length_code_fst ▸ hk)
    let s9 : SacEvalState :=
      ⟨9, x.length, wireOff g r, gateOff C k, m - r, 0, 1, x.length + k, rd, 0, 0, .stay, false⟩
    have hlen_g2 : g.2.length = m := by rw [sacGate_length_snd C hk, hop]
    (SacBounded B (sacEvalMachine.replay y (b :: cs') s9 st).1 ∧
        (b :: cs').length < 2 * (wireOff g m - wireOff g r) + 4) ∨
    ∃ (len : ℕ),
      len ≤ (b :: cs').length ∧ len ≤ 2 * (wireOff g (r + 1) - wireOff g r) + 4 ∧
      (∀ j ≤ len, SacBounded B (sacEvalMachine.replay y ((b :: cs').take j) s9 st).1) ∧
      sacEvalMachine.replay y ((b :: cs').take len) s9 st =
        (sacEvalState x.length (g.2[r]'(hlen_g2 ▸ hr)) (rd - 1) .stay, st) := by
  intro y g s9 hlen_g2
  have hB' : 4 * y.length + rd + 20 ≤ B := hB
  have hlenY := sacInput_gates_length_le x C
  have hsize_le : C.size ≤ y.length := sacInput_size_le
  have hgo_le := gateOff_encGate_le C hk
  have hm_le : m ≤ (Circuit.encGate Unbounded.encOp g).length := by
    have h1 := SizedListEncoding.length_le (encA := encNat) (encL := encList encNat) g.2
    enc_len [Circuit.encGate]
  have hwo_r := wireOff_le g (by omega : r ≤ g.2.length)
  have hwo_succ := wireOff_succ g (by omega : r < g.2.length)
  have hwo_m := wireOff_mono g (by omega : r + 1 ≤ m) (by omega)
  have hcw_le := sacInput_wire_le (x := x) hk
  have hbd9 : SacBounded B s9 := by
    dsimp only [s9, y, g] at *
    exact sacBounded_mk
  have hne0 : m - r ≠ 0 := by omega
  have hstep0 : sacEvalMachine.step y s9 st b =
      (⟨6, x.length, wireOff g r, gateOff C k, 1, 0, 1, x.length + k, rd, 0, 0, .stay,
        false⟩, st) := by
    rw [sacEval_step_of_lt (by simp [s9]) (by simp [s9])]
    have hcond : (decide (m - r = 1) || b) = true := by rcases hpick with h | h <;> simp [h]
    simp only [sacPhaseStep, s9, hne0, ↓reduceIte, hcond, pdaApplyStack]
  have hr_c : r < (C.code.1[k]'(C.length_code_fst ▸ hk)).2.length := by
    simpa [g] using (by omega : r < g.2.length)
  obtain ⟨hread_eq, hread_bd⟩ := replay_readGateWire (C := C) hk hr_c
    (mode := 1) (by decide) (cw := x.length + k) (sacInput_wire_le hk) hB st
  set w := g.2[r]'(hlen_g2 ▸ hr)
  set Lr := 2 * (encNat w).length
  by_cases hshort : cs'.length ≤ Lr
  · refine Or.inl ⟨?_, by simp only [List.length_cons]; omega⟩
    rw [PushdownQueryMachine.replay_cons, hstep0]
    exact hread_bd cs' hshort
  · have hpick_end : sacEvalMachine.replay y (b :: cs'.take (Lr + 1)) s9 st =
        (sacEvalState x.length w (rd - 1) .stay, st) := by
      have htk : cs'.take (Lr + 1) = cs'.take Lr ++ [cs'[Lr]'(by omega)] :=
        List.take_succ_eq_append_getElem (by omega)
      rw [PushdownQueryMachine.replay_cons, hstep0, htk]
      dsimp only [y]
      rw [sacEvalMachine.replay_append, hread_eq _ (List.length_take_of_le (by omega)),
        PushdownQueryMachine.replay_cons, PushdownQueryMachine.replay_nil]
      rw [sacEval_step_phase6_mode1 hk hr_c st _]
    refine Or.inr ⟨Lr + 2, by simp only [List.length_cons]; omega, by omega, ?_, by
      simpa only [show Lr + 2 = (Lr + 1) + 1 by omega, List.take_succ_cons] using hpick_end⟩
    intro j hj
    cases j with
    | zero => simpa [PushdownQueryMachine.replay_nil] using hbd9
    | succ j =>
      by_cases hj' : j ≤ Lr
      · rw [List.take_succ_cons, PushdownQueryMachine.replay_cons, hstep0]
        exact hread_bd (cs'.take j) (by simp only [List.length_take]; omega)
      · obtain rfl : j = Lr + 1 := by omega
        rw [List.take_succ_cons, hpick_end]
        have hw_lt := (sacWireDepth_child_lt C hk hr_c).1
        dsimp only [sacEvalState, w, g] at *
        exact sacBounded_mk

private theorem replay_orChoose_all {x : List Bool} {C : Circuit Unbounded.signature x.length 1}
    {k m rd B : ℕ} (hk : k < C.size)
    (hop : (C.code.1[k]'(C.length_code_fst ▸ hk)).1 = .or m)
    (hB : 4 * (sacInput x C).length + rd + 20 ≤ B) (st : List EvalStackSym) :
    let y := sacInput x C
    let g := C.code.1[k]'(C.length_code_fst ▸ hk)
    ∀ (r : ℕ) (_hr : r < m) (cs : List Bool),
      let s9 : SacEvalState :=
        ⟨9, x.length, wireOff g r, gateOff C k, m - r, 0, 1, x.length + k, rd, 0, 0, .stay, false⟩
      (SacBounded B (sacEvalMachine.replay y cs s9 st).1 ∧
          cs.length < 2 * (wireOff g m - wireOff g r) + 4) ∨
      ∃ (r' : ℕ) (_hr' : r' < m) (_hle : r ≤ r') (len : ℕ),
        len ≤ cs.length ∧ len ≤ 2 * (wireOff g (r' + 1) - wireOff g r) + 4 ∧
        (∀ j ≤ len, SacBounded B (sacEvalMachine.replay y (cs.take j) s9 st).1) ∧
        sacEvalMachine.replay y (cs.take len) s9 st =
          (sacEvalState x.length (g.2[r']'(by
            rw [sacGate_length_snd C hk, hop]
            exact _hr')) (rd - 1) .stay, st) := by
  intro y g
  have hB' : 4 * y.length + rd + 20 ≤ B := hB
  have hlenY := sacInput_gates_length_le x C
  have hsize_le : C.size ≤ y.length := sacInput_size_le
  have hgo_le := gateOff_encGate_le C hk
  have hlen_g2 : g.2.length = m := by rw [sacGate_length_snd C hk, hop]
  have hm_le : m ≤ (Circuit.encGate Unbounded.encOp g).length := by
    have h1 := SizedListEncoding.length_le (encA := encNat) (encL := encList encNat) g.2
    enc_len [Circuit.encGate]
  have hmain : ∀ rem, ∀ (r : ℕ) (hrem : m - r = rem) (hr : r < m) (cs : List Bool),
      let s9 : SacEvalState :=
        ⟨9, x.length, wireOff g r, gateOff C k, m - r, 0, 1, x.length + k, rd, 0, 0, .stay, false⟩
      (SacBounded B (sacEvalMachine.replay y cs s9 st).1 ∧
          cs.length < 2 * (wireOff g m - wireOff g r) + 4) ∨
      ∃ (r' : ℕ) (hr' : r' < m) (_hle : r ≤ r') (len : ℕ),
        len ≤ cs.length ∧ len ≤ 2 * (wireOff g (r' + 1) - wireOff g r) + 4 ∧
        (∀ j ≤ len, SacBounded B (sacEvalMachine.replay y (cs.take j) s9 st).1) ∧
        sacEvalMachine.replay y (cs.take len) s9 st =
          (sacEvalState x.length (g.2[r']'(by omega)) (rd - 1) .stay, st) := by
    intro rem
    induction rem with
    | zero => intro r hrem hr; omega
    | succ rem ih =>
      intro r hrem hr cs s9
      have hwo_r := wireOff_le g (by omega : r ≤ g.2.length)
      have hwo_succ := wireOff_succ g (by omega : r < g.2.length)
      have hwo_m := wireOff_mono g (by omega : r + 1 ≤ m) (by omega)
      have hcw_le := sacInput_wire_le (x := x) hk
      have hbd9 : SacBounded B s9 := by
        dsimp only [s9, y, g] at *
        exact sacBounded_mk
      cases cs with
      | nil =>
        refine Or.inl ⟨by simpa [PushdownQueryMachine.replay_nil] using hbd9,
          by simp only [List.length_nil]; omega⟩
      | cons b cs' =>
        by_cases hpick : m - r = 1 ∨ b = true
        · rcases replay_orChoose_pick hk hop hr hB st b cs' hpick with h | ⟨len, h1, h2, h3, h4⟩
          · exact Or.inl h
          · exact Or.inr ⟨r, hr, le_rfl, len, h1, h2, h3, h4⟩
        · have hne0 : m - r ≠ 0 := by omega
          have hne1 : m - r ≠ 1 := fun h => hpick (Or.inl h)
          have hbf : b = false := by cases b; exacts [rfl, absurd (Or.inr rfl) hpick]
          have hstep0 : sacEvalMachine.step y s9 st b =
              (⟨10, x.length, wireOff g r, gateOff C k, m - r, 0, 1, x.length + k, rd, 0, 0,
                .stay, false⟩, st) := by
            rw [sacEval_step_of_lt (by simp [s9]) (by simp [s9])]
            simp [sacPhaseStep, s9, hne0, hne1, hbf, pdaApplyStack]
          have hr_c : r < (C.code.1[k]'(C.length_code_fst ▸ hk)).2.length := by
            simpa [g] using (by omega : r < g.2.length)
          obtain ⟨hskip_eq, hskip_bd⟩ := replay_orSkipWire (C := C) hk hr_c
            (rem := m - r) (by dsimp only [g] at hlen_g2; omega)
            (cw := x.length + k) (sacInput_wire_le hk) hB st
          set w := g.2[r]'(by omega)
          set Ls := (encNat w).length + 1
          by_cases hshort : cs'.length ≤ Ls
          · refine Or.inl ⟨?_, by simp only [List.length_cons]; dsimp only [Ls] at *; omega⟩
            rw [PushdownQueryMachine.replay_cons, hstep0]
            exact hskip_bd cs' hshort
          · have hsub : m - r - 1 = m - (r + 1) := by omega
            rcases ih (r + 1) (by omega) (by omega) (cs'.drop Ls) with ⟨hbd_t, hlen_t⟩ |
              ⟨r', hr', hr'_ge, len', hlen'_le, hlen'_bd, hbd_t, heq_t⟩
            · refine Or.inl ⟨?_, by
                simp only [List.length_cons, List.length_drop] at hlen_t ⊢
                dsimp only [Ls] at *
                omega⟩
              rw [PushdownQueryMachine.replay_cons, hstep0, ← List.take_append_drop Ls cs',
                sacEvalMachine.replay_append, hskip_eq _ (List.length_take_of_le (by omega))]
              simpa only [hsub] using hbd_t
            · have hwo_r' := wireOff_mono g (by omega : r + 1 ≤ r' + 1) (by omega)
              refine Or.inr ⟨r', hr', by omega, 1 + Ls + len',
                by simp only [List.length_cons, List.length_drop] at hlen'_le ⊢; omega,
                by dsimp only [Ls] at *; omega, ?_, ?_⟩
              · intro j hj
                cases j with
                | zero => simpa [PushdownQueryMachine.replay_nil] using hbd9
                | succ j =>
                  rw [List.take_succ_cons, PushdownQueryMachine.replay_cons, hstep0]
                  by_cases hj' : j ≤ Ls
                  · exact hskip_bd (cs'.take j) (by simp only [List.length_take]; omega)
                  · rw [list_take_split_add cs' (by omega : Ls ≤ j), sacEvalMachine.replay_append,
                      hskip_eq _ (List.length_take_of_le (by omega))]
                    simpa only [hsub] using hbd_t (j - Ls) (by omega)
              · rw [show 1 + Ls + len' = (Ls + len') + 1 by omega, List.take_succ_cons,
                  PushdownQueryMachine.replay_cons, hstep0,
                  list_take_split_add cs' (by omega : Ls ≤ Ls + len'),
                  Nat.add_sub_cancel_left, sacEvalMachine.replay_append,
                  hskip_eq _ (List.length_take_of_le (by omega))]
                simpa only [hsub] using heq_t
  exact fun r hr cs => hmain (m - r) r rfl hr cs

private theorem replay_orChoose_exists {x : List Bool} {C : Circuit Unbounded.signature x.length 1}
    {k m rd B : ℕ} (hk : k < C.size)
    (hop : (C.code.1[k]'(C.length_code_fst ▸ hk)).1 = .or m)
    (hB : 4 * (sacInput x C).length + rd + 20 ≤ B) (st : List EvalStackSym) :
    let y := sacInput x C
    let g := C.code.1[k]'(C.length_code_fst ▸ hk)
    ∀ (r r' : ℕ) (_hr : r ≤ r') (_hr' : r' < m),
      let s9 : SacEvalState :=
        ⟨9, x.length, wireOff g r, gateOff C k, m - r, 0, 1, x.length + k, rd, 0, 0, .stay, false⟩
      ∃ cs : List Bool,
        sacEvalMachine.replay y cs s9 st =
          (sacEvalState x.length (g.2[r']'(by
            rw [sacGate_length_snd C hk, hop]
            exact _hr')) (rd - 1) .stay, st) := by
  intro y g r r' hle hr'
  have hcw_le : x.length + k ≤ 2 * (sacInput x C).length := sacInput_wire_le hk
  have hlen_g2 : g.2.length = m := by rw [sacGate_length_snd C hk, hop]
  induction hdiff : r' - r generalizing r with
  | zero =>
    obtain rfl : r = r' := by omega
    have hr_c : r < (C.code.1[k]'(C.length_code_fst ▸ hk)).2.length := by
      simpa [g] using (by omega : r < g.2.length)
    set w := g.2[r]'(by omega)
    set Lr := 2 * (encNat w).length
    obtain ⟨hread_eq, -⟩ := replay_readGateWire (C := C) hk hr_c
      (mode := 1) (by decide) (cw := x.length + k) hcw_le hB st
    refine ⟨true :: List.replicate (Lr + 1) false, ?_⟩
    rw [PushdownQueryMachine.replay_cons]
    have hstep0 : sacEvalMachine.step y
        ⟨9, x.length, wireOff g r, gateOff C k, m - r, 0, 1, x.length + k, rd, 0, 0, .stay, false⟩
        st true =
        (⟨6, x.length, wireOff g r, gateOff C k, 1, 0, 1, x.length + k, rd, 0, 0, .stay, false⟩,
          st) := by
      rw [sacEval_step_of_lt (by simp) (by simp)]
      have hne0 : m - r ≠ 0 := by omega
      simp [sacPhaseStep, hne0, pdaApplyStack]
    rw [hstep0, List.replicate_succ', sacEvalMachine.replay_append]
    dsimp only [y]
    rw [hread_eq _ (List.length_replicate), PushdownQueryMachine.replay_cons,
      PushdownQueryMachine.replay_nil]
    rw [sacEval_step_phase6_mode1 hk hr_c st _]
  | succ d ih =>
    have hne0 : m - r ≠ 0 := by omega
    have hne1 : m - r ≠ 1 := by omega
    obtain ⟨cs_rest, hcs_rest⟩ := ih (r + 1) (by omega) (by omega)
    have hr_c : r < (C.code.1[k]'(C.length_code_fst ▸ hk)).2.length := by
      simpa [g] using (by omega : r < g.2.length)
    obtain ⟨hskip_eq, -⟩ := replay_orSkipWire (C := C) hk hr_c
      (rem := m - r) (by dsimp only [g] at hlen_g2; omega) (cw := x.length + k) hcw_le hB st
    set Ls := (encNat (g.2[r]'(by omega))).length + 1
    refine ⟨false :: (List.replicate Ls false ++ cs_rest), ?_⟩
    rw [PushdownQueryMachine.replay_cons]
    have hstep0 : sacEvalMachine.step y
        ⟨9, x.length, wireOff g r, gateOff C k, m - r, 0, 1, x.length + k, rd, 0, 0, .stay, false⟩
        st false =
        (⟨10, x.length, wireOff g r, gateOff C k, m - r, 0, 1, x.length + k, rd, 0, 0, .stay,
          false⟩, st) := by
      rw [sacEval_step_of_lt (by simp) (by simp)]
      simp [sacPhaseStep, hne0, hne1, pdaApplyStack]
    rw [hstep0, sacEvalMachine.replay_append, hskip_eq _ (List.length_replicate)]
    simpa only [show m - r - 1 = m - (r + 1) by omega] using hcs_rest

/-- Result classification for one macro-step of `sacEvalMachine` from
`(sacEvalState x.length w d pend, frameStack obs)`. -/
private def SacMacroResult {x : List Bool} (C : Circuit Unbounded.signature x.length 1)
    (D₀ w d : ℕ) (obs : List (ℕ × ℕ)) (pend : PdaNext) (cs : List Bool) : Prop :=
  let y := sacInput x C
  let B := 4 * y.length + 2 * D₀ + 20
  let s0 := sacEvalState x.length w d pend
  let st := frameStack obs
  let res := sacEvalMachine.replay y cs s0 st
  (SacBounded B res.1 ∧ cs.length < B) ∨
  (SacBounded B res.1 ∧ sacEvalMachine.halted res.1 = true ∧
    sacEvalMachine.accept res.1 = false) ∨
  (SacBounded B res.1 ∧ sacEvalMachine.halted res.1 = true ∧
    sacEvalMachine.accept res.1 = true ∧ sacWireVal C x w = true ∧ obs = []) ∨
  (∃ (len : ℕ) (w' d' : ℕ) (obs' : List (ℕ × ℕ)) (pend' : PdaNext),
    len ≤ cs.length ∧ len ≤ B ∧ pend' ≠ .halt ∧
    w' < x.length + C.size ∧ d' ≤ D₀ ∧
    (∀ o ∈ obs', o.1 < x.length + C.size ∧ o.2 ≤ D₀) ∧
    evalPot d' obs' < evalPot d obs ∧
    ((sacWireVal C x w' = true ∧ ∀ o ∈ obs', sacWireVal C x o.1 = true) →
      sacWireVal C x w = true ∧ ∀ o ∈ obs, sacWireVal C x o.1 = true) ∧
    (∀ j ≤ len, SacBounded B (sacEvalMachine.replay y (cs.take j) s0 st).1) ∧
    sacEvalMachine.replay y (cs.take len) s0 st =
      (sacEvalState x.length w' d' pend', frameStack obs'))

private structure SacGatePre {x : List Bool} (C : Circuit Unbounded.signature x.length 1)
    (D₀ w d k Lseek : ℕ) (obs : List (ℕ × ℕ)) (pend : PdaNext) (hk : k < C.size) : Prop where
  hwk : w = x.length + k
  hd : d ≤ D₀
  hobs : ∀ o ∈ obs, o.1 < x.length + C.size ∧ o.2 ≤ D₀
  hLseek : Lseek ≤ (gatesBits C).length + 1
  hpre_eq : ∀ cs', cs'.length = 1 + Lseek + (C.code.1[k]'(C.length_code_fst ▸ hk)).1.toNat →
    sacEvalMachine.replay (sacInput x C) cs' (sacEvalState x.length w d pend) (frameStack obs) =
      (⟨5, x.length, 2 * (C.code.1[k]'(C.length_code_fst ▸ hk)).1.toNat, gateOff C k,
        (C.code.1[k]'(C.length_code_fst ▸ hk)).1.toNat, 0, 1, x.length + k, d, 0, 0, .stay,
        false⟩, frameStack obs)
  hpre_bd : ∀ cs', cs'.length ≤ 1 + Lseek + (C.code.1[k]'(C.length_code_fst ▸ hk)).1.toNat →
    SacBounded (4 * (sacInput x C).length + 2 * D₀ + 20)
      (sacEvalMachine.replay (sacInput x C) cs' (sacEvalState x.length w d pend)
        (frameStack obs)).1

private theorem sacMacro_handleNext {x : List Bool} {C : Circuit Unbounded.signature x.length 1}
    {D₀ w d len w' d' : ℕ} {obs obs' : List (ℕ × ℕ)} {pend pend' : PdaNext} {cs : List Bool}
    (hlen_B : len ≤ 4 * (sacInput x C).length + 2 * D₀ + 20)
    (hw' : w' < x.length + C.size) (hd' : d' ≤ D₀)
    (hobs' : ∀ o ∈ obs', o.1 < x.length + C.size ∧ o.2 ≤ D₀)
    (hpot : evalPot d' obs' < evalPot d obs)
    (himp : (sacWireVal C x w' = true ∧ ∀ o ∈ obs', sacWireVal C x o.1 = true) →
      sacWireVal C x w = true ∧ ∀ o ∈ obs, sacWireVal C x o.1 = true)
    (hrun_eq : ∀ cs', cs'.length = len →
      sacEvalMachine.replay (sacInput x C) cs' (sacEvalState x.length w d pend) (frameStack obs) =
        (sacEvalState x.length w' d' pend', frameStack obs'))
    (hrun_bd : ∀ cs', cs'.length ≤ len →
      SacBounded (4 * (sacInput x C).length + 2 * D₀ + 20)
        (sacEvalMachine.replay (sacInput x C) cs' (sacEvalState x.length w d pend)
          (frameStack obs)).1)
    (hpend' : pend' ≠ .halt := by decide) :
    SacMacroResult C D₀ w d obs pend cs := by
  dsimp only [SacMacroResult]
  by_cases hshort : cs.length < len
  · exact Or.inl ⟨hrun_bd cs hshort.le, by omega⟩
  · exact Or.inr (Or.inr (Or.inr ⟨len, w', d', obs', pend', by omega, hlen_B, hpend',
      hw', hd', hobs', hpot, himp,
      fun j hj => hrun_bd (cs.take j) (by simp only [List.length_take]; omega),
      hrun_eq _ (List.length_take_of_le (by omega))⟩))

private theorem sacMacro_snoc_pop {x : List Bool} {C : Circuit Unbounded.signature x.length 1}
    {D₀ w d L : ℕ} {obs : List (ℕ × ℕ)} {pend : PdaNext} {cs : List Bool} {sMid : SacEvalState}
    (hobs : ∀ o ∈ obs, o.1 < x.length + C.size ∧ o.2 ≤ D₀)
    (hval : sacWireVal C x w = true)
    (hL : L + 1 + 2 * (sacInput x C).length + D₀ + 10 ≤ 4 * (sacInput x C).length + 2 * D₀ + 20)
    (hpre_eq : ∀ cs', cs'.length = L →
      sacEvalMachine.replay (sacInput x C) cs' (sacEvalState x.length w d pend) (frameStack obs) =
        (sMid, frameStack obs))
    (hpre_bd : ∀ cs', cs'.length ≤ L →
      SacBounded (4 * (sacInput x C).length + 2 * D₀ + 20)
        (sacEvalMachine.replay (sacInput x C) cs' (sacEvalState x.length w d pend)
          (frameStack obs)).1)
    (hstep : ∀ b, sacEvalMachine.step (sacInput x C) sMid (frameStack obs) b =
      (sacPop sMid, frameStack obs))
    (hbdMid : SacBounded (4 * (sacInput x C).length + 2 * D₀ + 20) sMid)
    (hn : sMid.n = x.length := by rfl) :
    SacMacroResult C D₀ w d obs pend cs := by
  dsimp only [SacMacroResult]
  set y := sacInput x C
  set B := 4 * y.length + 2 * D₀ + 20
  set s0 := sacEvalState x.length w d pend
  set st := frameStack obs
  have hlenY : 4 * x.length + 2 + 2 * (gatesBits C).length + 1 ≤ y.length :=
    sacInput_gates_length_le x C
  have hsize_le : C.size ≤ y.length := sacInput_size_le
  have hpopEq : sacPop sMid = ⟨13, x.length, 0, 0, 0, 0, 1, 0, 0, 0, 0, .stay, false⟩ := by
    simp only [sacPop, hn]
  obtain ⟨hpop_eq, hpop_bd⟩ := sacReplay_snoc_step hpre_eq hpre_bd hstep
    (sacBounded_mk (h2 := hbdMid.2.1))
  rw [hpopEq] at hpop_eq
  by_cases hshort : cs.length ≤ L + 1
  · exact Or.inl ⟨hpop_bd cs hshort, by omega⟩
  · cases obs with
    | nil =>
      have hres : sacEvalMachine.replay y cs s0 st =
          (sacHalt ⟨13, x.length, 0, 0, 0, 0, 1, 0, 0, 0, 0, .stay, false⟩ true, []) := by
        rw [show cs = cs.take (L + 1) ++ cs[L + 1]'(by omega) :: cs.drop (L + 1 + 1) by
          rw [← List.drop_eq_getElem_cons (by omega), List.take_append_drop]]
        rw [sacEvalMachine.replay_append, hpop_eq _ (List.length_take_of_le (by omega)),
          PushdownQueryMachine.replay_cons, sacEval_step_of_lt (by simp) (by simp)]
        simp only [st, frameStack, List.head?_nil, sacPhaseStep, sacHalt, pdaApplyStack]
        exact sacEvalMachine.replay_of_halted y
          (by simp [PushdownQueryMachine.halted, sacEvalMachine]) _ _
      refine Or.inr (Or.inr (Or.inl ⟨?_, ?_, ?_, hval, rfl⟩))
      · rw [hres]
        exact sacBounded_sacHalt sacBounded_mk
      · rw [hres]
        rfl
      · rw [hres]
        rfl
    | cons o obs' =>
      rcases o with ⟨w', d'⟩
      have ho := hobs (w', d') (by simp)
      have hobs' : ∀ o ∈ obs', o.1 < x.length + C.size ∧ o.2 ≤ D₀ :=
        fun o ho' => hobs o (by simp [ho'])
      have hsz_w' := Nat.size_le_self w'
      have hsz_d' := Nat.size_le_self d'
      obtain ⟨hf_eq, hf_bd⟩ := replay_popFrame y x.length w' d' B
        ⟨by omega, by omega, by omega, by omega⟩ (frameStack obs')
      obtain ⟨hrun_eq, hrun_bd⟩ := sacReplay_append hpop_eq hpop_bd hf_eq hf_bd
      exact sacMacro_handleNext (by
          dsimp only [B, y] at *
          omega) ho.1 ho.2 hobs'
        (evalPot_pop_lt d w' d' obs')
        (fun ⟨hw', hall⟩ => ⟨hval, fun o ho' => by
          rcases List.mem_cons.mp ho' with rfl | hm
          · exact hw'
          · exact hall o hm⟩)
        hrun_eq hrun_bd

private theorem sacMacro_snoc_reject {x : List Bool} {C : Circuit Unbounded.signature x.length 1}
    {D₀ w d L : ℕ} {obs : List (ℕ × ℕ)} {pend : PdaNext} {cs : List Bool} {sMid : SacEvalState}
    (hL : L + 3 ≤ 4 * (sacInput x C).length + 2 * D₀ + 20)
    (hpre_eq : ∀ cs', cs'.length = L →
      sacEvalMachine.replay (sacInput x C) cs' (sacEvalState x.length w d pend) (frameStack obs) =
        (sMid, frameStack obs))
    (hpre_bd : ∀ cs', cs'.length ≤ L →
      SacBounded (4 * (sacInput x C).length + 2 * D₀ + 20)
        (sacEvalMachine.replay (sacInput x C) cs' (sacEvalState x.length w d pend)
          (frameStack obs)).1)
    (hstep : ∀ b, sacEvalMachine.step (sacInput x C) sMid (frameStack obs) b =
      (sacHalt sMid false, frameStack obs))
    (hbdMid : SacBounded (4 * (sacInput x C).length + 2 * D₀ + 20) sMid) :
    SacMacroResult C D₀ w d obs pend cs := by
  have hbdH := sacBounded_sacHalt (af := false) hbdMid
  obtain ⟨hhalt_eq, hhalt_bd⟩ := sacReplay_snoc_step hpre_eq hpre_bd hstep hbdH
  dsimp only [SacMacroResult]
  by_cases hshort : cs.length < L + 1
  · exact Or.inl ⟨hhalt_bd cs hshort.le, by omega⟩
  · have hres : sacEvalMachine.replay (sacInput x C) cs (sacEvalState x.length w d pend)
        (frameStack obs) = (sacHalt sMid false, frameStack obs) := by
      rw [← List.take_append_drop (L + 1) cs, sacEvalMachine.replay_append,
        hhalt_eq _ (List.length_take_of_le (by omega)), sacEvalMachine.replay_of_halted _ rfl]
    exact Or.inr (Or.inl ⟨hres ▸ hbdH, hres ▸ rfl, hres ▸ rfl⟩)

private theorem isSemiUnboundedNNF_not_child_lt {n : ℕ} {C : Circuit Unbounded.signature n 1}
    (hnnf : C.IsSemiUnboundedNNF) {k : ℕ} (hk : k < C.size)
    (hop : (C.code.1[k]'(C.length_code_fst ▸ hk)).1 = .not) :
    let g := C.code.1[k]'(C.length_code_fst ▸ hk)
    g.2.length = 1 ∧ ∃ h0 : 0 < g.2.length, g.2[0]'h0 < n := by
  intro g
  have hline := sacCode_getElem C hk
  have hnnf_k := hnnf ⟨k, hk⟩
  have hop_line : (C.program.lines ⟨k, hk⟩).op = .not := by simpa [g, hline] using hop
  have hlen1 : g.2.length = 1 := by simp [g, hline, hop_line]
  refine ⟨hlen1, by omega, ?_⟩
  have hwi_eq : g.2[0]'(by omega) =
      ((C.program.lines ⟨k, hk⟩).wires ⟨0, by simp [hop_line]⟩).toNat := by
    simp [g, hline, Line.code]
  rw [hwi_eq]
  generalize hln : C.program.lines ⟨k, hk⟩ = line at hop_line hnnf_k ⊢
  rcases line with ⟨op, wires⟩
  cases hop_line
  obtain ⟨i, hi⟩ := hnnf_k ⟨0, by simp⟩
  rw [hi, Wire.toNat_input]
  exact i.isLt

private theorem isSemiUnboundedNNF_and_le_two {n : ℕ} {C : Circuit Unbounded.signature n 1}
    (hnnf : C.IsSemiUnboundedNNF) {k m : ℕ} (hk : k < C.size)
    (hop : (C.code.1[k]'(C.length_code_fst ▸ hk)).1 = .and m) : m ≤ 2 := by
  have hline := sacCode_getElem C hk
  have hnnf_k := hnnf ⟨k, hk⟩
  have hop_line : (C.program.lines ⟨k, hk⟩).op = .and m := by simpa [hline] using hop
  generalize hln : C.program.lines ⟨k, hk⟩ = line at hop_line hnnf_k
  rcases line with ⟨op, wires⟩
  cases hop_line
  exact hnnf_k

private theorem sacEval_step_phase5_read {x : List Bool}
    {C : Circuit Unbounded.signature x.length 1} {k d mode : ℕ} (hk : k < C.size)
    (st : List EvalStackSym) (b : Bool)
    (hmode : let g := C.code.1[k]'(C.length_code_fst ▸ hk)
      (g.1 = .not ∧ mode = 0) ∨ (g.1 = .and 1 ∧ mode = 1) ∨ (g.1 = .and 2 ∧ mode = 2)) :
    let g := C.code.1[k]'(C.length_code_fst ▸ hk)
    sacEvalMachine.step (sacInput x C)
        ⟨5, x.length, 2 * g.1.toNat, gateOff C k, g.1.toNat, 0, 1, x.length + k, d, 0, 0,
          .stay, false⟩ st b =
      (⟨6, x.length, wireOff g 0, gateOff C k, mode, 0, 1, x.length + k, d, 0, 0,
        .stay, false⟩, st) := by
  intro g
  have hof_y : (sacInput x C)[sacGateBit x.length (gateOff C k) (2 * g.1.toNat)]? = some false :=
    sacInput_opFalse hk
  rw [sacEval_step_of_lt (by simp) (by simp), sacEvalQuery_of_lt (by simp)]
  simp only [sacPhaseQuery, hof_y]
  rcases hmode with ⟨hop, rfl⟩ | ⟨hop, rfl⟩ | ⟨hop, rfl⟩ <;>
    simp [sacPhaseStep, g, hop, Unbounded.Op.toNat, pdaApplyStack, wireOff_zero]

private theorem sacEval_step_phase5_or {x : List Bool}
    {C : Circuit Unbounded.signature x.length 1} {k m d : ℕ} (hk : k < C.size)
    (hop : (C.code.1[k]'(C.length_code_fst ▸ hk)).1 = .or m) (hm : 1 ≤ m)
    (st : List EvalStackSym) (b : Bool) :
    let g := C.code.1[k]'(C.length_code_fst ▸ hk)
    sacEvalMachine.step (sacInput x C)
        ⟨5, x.length, 2 * g.1.toNat, gateOff C k, g.1.toNat, 0, 1, x.length + k, d, 0, 0,
          .stay, false⟩ st b =
      (⟨9, x.length, wireOff g 0, gateOff C k, m - 0, 0, 1, x.length + k, d, 0, 0,
        .stay, false⟩, st) := by
  intro g
  have hof_y : (sacInput x C)[sacGateBit x.length (gateOff C k) (2 * g.1.toNat)]? = some false :=
    sacInput_opFalse hk
  have htoNat : g.1.toNat = 2 * m + 2 := by simp [g, hop, Unbounded.Op.toNat]
  rw [sacEval_step_of_lt (by simp) (by simp), sacEvalQuery_of_lt (by simp)]
  have hcond : (!(2 * m + 2 < 4) && (2 * m + 2) % 2 = 0) = true := by
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
    omega
  have hdiv : (2 * m + 2 - 2) / 2 = m - 0 := by omega
  have hne0 : 2 * m + 2 ≠ 0 := by omega
  have hne1 : 2 * m + 2 ≠ 1 := by omega
  have hne3 : 2 * m + 2 ≠ 3 := by omega
  have hne5 : 2 * m + 2 ≠ 5 := by omega
  simp only [sacPhaseQuery, hof_y]
  simp only [sacPhaseStep, Option.some.injEq, Bool.false_eq_true, ↓reduceIte, htoNat,
    hne0, hne1, hne3, hne5, hcond, hdiv, pdaApplyStack, wireOff_zero]

private theorem sacMacroStep_not {x : List Bool} {C : Circuit Unbounded.signature x.length 1}
    (hnnf : C.IsSemiUnboundedNNF) {D₀ w d k Lseek : ℕ} {obs : List (ℕ × ℕ)} {pend : PdaNext}
    {cs : List Bool} (hk : k < C.size) (hpre : SacGatePre C D₀ w d k Lseek obs pend hk)
    (hop : (C.code.1[k]'(C.length_code_fst ▸ hk)).1 = .not) :
    SacMacroResult C D₀ w d obs pend cs := by
  obtain ⟨hwk, hd, hobs, hLseek, hpre_eq, hpre_bd⟩ := hpre
  set B := 4 * (sacInput x C).length + 2 * D₀ + 20
  set st := frameStack obs
  set g := C.code.1[k]'(C.length_code_fst ▸ hk)
  set Lpre := 1 + Lseek + g.1.toNat
  have hlenY := sacInput_gates_length_le x C
  have hgo_le := gateOff_encGate_le C hk
  have htoNat : g.1.toNat = 0 := by simp [hop, Unbounded.Op.toNat]
  obtain ⟨_, hr0_c, hwi_lt⟩ := isSemiUnboundedNNF_not_child_lt hnnf hk hop
  set wi := g.2[0]'hr0_c
  have hval_not : sacWireVal C x w = !x[wi] := by
    rw [hwk, sacWireVal_gate_not hk hop (List.getElem?_eq_getElem hr0_c),
      sacWireVal_input hwi_lt]
  obtain ⟨hread_eq, hread_bd⟩ := replay_readGateWire (C := C) hk hr0_c (mode := 0) (by decide)
    (cw := x.length + k) (rd := d) (B := B) (sacInput_wire_le hk) (by dsimp only [B]; omega) st
  set Lr := 2 * (encNat wi).length
  have hLr_le := two_mul_encNat_child_le_encGate g hr0_c
  dsimp only [g] at hLr_le
  have hbd8 : SacBounded B ⟨8, x.length, 0, 0, 0, 0, 1, wi, d, 0, 0, .stay, false⟩ := sacBounded_mk
  obtain ⟨hpre8_eq, hpre8_bd⟩ := sacReplay_pre_step_read_step (y := sacInput x C) hpre_eq hpre_bd
    (sacEval_step_phase5_read (x := x) (d := d) (mode := 0) hk st · (Or.inl ⟨hop, rfl⟩))
    hread_eq hread_bd (sacEval_step_phase6_mode0 hk hr0_c st) hbd8
  have hwi_y : (sacInput x C)[2 * wi + 1]? = some x[wi] := sacInput_inputBit hwi_lt
  cases hbx : x[wi]
  · rw [hbx] at hwi_y
    exact sacMacro_snoc_pop hobs (by rw [hval_not, hbx]; rfl)
      (by dsimp only [Lpre, Lr, wi, g] at *; omega)
      hpre8_eq hpre8_bd (fun _ => by
        rw [sacEval_step_of_lt (by simp) (by simp), sacEvalQuery_of_lt (by simp)]
        simp [sacPhaseQuery, hwi_y, sacPhaseStep, hwi_lt, sacPop, pdaApplyStack, wi, g]) hbd8
  · rw [hbx] at hwi_y
    exact sacMacro_snoc_reject (by dsimp only [Lpre, Lr, wi, g] at *; omega) hpre8_eq hpre8_bd
      (fun _ => by
        rw [sacEval_step_of_lt (by simp) (by simp), sacEvalQuery_of_lt (by simp)]
        simp [sacPhaseQuery, hwi_y, sacPhaseStep, hwi_lt, sacHalt, pdaApplyStack, wi, g]) hbd8

private theorem sacMacroStep_and2 {x : List Bool} {C : Circuit Unbounded.signature x.length 1}
    {D₀ w d k Lseek : ℕ} {obs : List (ℕ × ℕ)} {pend : PdaNext} {cs : List Bool}
    (hk : k < C.size) (hd0 : d ≠ 0) (hpre : SacGatePre C D₀ w d k Lseek obs pend hk)
    (hop : (C.code.1[k]'(C.length_code_fst ▸ hk)).1 = .and 2) :
    SacMacroResult C D₀ w d obs pend cs := by
  obtain ⟨hwk, hd, hobs, hLseek, hpre_eq, hpre_bd⟩ := hpre
  set B := 4 * (sacInput x C).length + 2 * D₀ + 20
  set st := frameStack obs
  set g := C.code.1[k]'(C.length_code_fst ▸ hk)
  set Lpre := 1 + Lseek + g.1.toNat
  have hlenY := sacInput_gates_length_le x C
  have hsize_le : C.size ≤ (sacInput x C).length := sacInput_size_le
  have hB_rd : 4 * (sacInput x C).length + d + 20 ≤ B := by dsimp only [B]; omega
  have hgo_le := gateOff_encGate_le C hk
  have hlen2 : g.2.length = 2 := by rw [sacGate_length_snd C hk, hop]
  have htoNat : g.1.toNat = 5 := by simp [hop, Unbounded.Op.toNat]
  have hr0_c : 0 < g.2.length := by omega
  have hr1_c : 1 < g.2.length := by omega
  set w0 := g.2[0]'hr0_c
  set w1 := g.2[1]'hr1_c
  have hw0_lt : w0 < x.length + C.size := (sacWireDepth_child_lt C hk hr0_c).1
  have hw1_lt : w1 < x.length + C.size := (sacWireDepth_child_lt C hk hr1_c).1
  obtain ⟨hr0_eq, hr0_bd⟩ := replay_readGateWire (C := C) hk hr0_c
    (mode := 2) (by decide) (cw := x.length + k) (sacInput_wire_le hk) hB_rd st
  obtain ⟨hr1_eq, hr1_bd⟩ := replay_readGateWire (C := C) hk hr1_c
    (mode := 3) (by decide) (cw := w0) (by omega) hB_rd st
  obtain ⟨hpd_eq, hpd_bd⟩ := replay_pushDepth (sacInput x C) x.length w0 (d - 1) w1 B
    ⟨by omega, by omega, by omega, by omega, by omega⟩
    (d - 1) (.sep :: st) (by omega) (.push .sep) (by decide)
  obtain ⟨hpw_eq, hpw_bd⟩ := replay_pushWire (sacInput x C) x.length w0 (d - 1) B
    ⟨by omega, by omega, by omega, by omega⟩
    w1 (.mid :: natStackBits (d - 1) ++ .sep :: st) (by omega) (.push .mid) (by decide)
  set Lr0 := 2 * (encNat w0).length
  set Lr1 := 2 * (encNat w1).length
  have hwo1 : wireOff g 1 = wireOff g 0 + (Lr0 + 1) := wireOff_succ g hr0_c
  have hwo2 : wireOff g 2 = wireOff g 1 + (Lr1 + 1) := wireOff_succ g hr1_c
  have hwo_le := wireOff_le g (by omega : 2 ≤ g.2.length)
  dsimp only [g, Lr0, Lr1, w0, w1] at hwo1 hwo2 hwo_le
  have hsz_w1 := Nat.size_le_self w1
  have hsz_d1 := Nat.size_le_self (d - 1)
  obtain ⟨hA_eq, hA_bd⟩ := sacReplay_pre_step_read_step (y := sacInput x C) hpre_eq hpre_bd
    (sacEval_step_phase5_read (x := x) (d := d) (mode := 2) hk st · (Or.inr (Or.inr ⟨hop, rfl⟩)))
    hr0_eq hr0_bd (sacEval_step_phase6_mode2 hk hr0_c st) (by
      dsimp only [w0, g] at *
      rw [Nat.zero_add]
      exact sacBounded_mk)
  obtain ⟨hA1_eq, hA1_bd⟩ := sacReplay_append hA_eq hA_bd hr1_eq hr1_bd
  obtain ⟨hB_eq, hB_bd⟩ := sacReplay_snoc_step hA1_eq hA1_bd
    (sacEval_step_phase6_mode3 hk hr1_c st) (by
      dsimp only [w0, w1, g] at *
      exact sacBounded_mk)
  obtain ⟨hPd_eq, hPd_bd⟩ := sacReplay_append hB_eq hB_bd hpd_eq hpd_bd
  obtain ⟨hC_eq, hC_bd⟩ := sacReplay_append hPd_eq hPd_bd hpw_eq hpw_bd
  refine sacMacro_handleNext (by
      dsimp only [Lpre, Lr0, Lr1, w0, w1, g] at *
      omega) hw0_lt (by omega)
    (fun o ho => by
      rcases List.mem_cons.mp ho with rfl | hm
      · exact ⟨hw1_lt, by omega⟩
      · exact hobs o hm)
    (evalPot_split_lt hd0 w1 obs) ?_
    (fun cs' hcs' => by
      simpa only [sacEvalState, frameStack, st, List.append_assoc, List.cons_append,
        List.nil_append] using hC_eq cs' hcs')
    hC_bd
  rintro ⟨hw0, hall⟩
  refine ⟨?_, fun o ho => hall o (by simp [ho])⟩
  rw [hwk, sacWireVal_gate_and hk hop]
  intro r hr
  rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl
  · simpa only [g, List.getElem?_eq_getElem hr0_c, Option.elim_some] using hw0
  · simpa only [g, List.getElem?_eq_getElem hr1_c, Option.elim_some] using
      hall (w1, d - 1) (by simp)

private theorem sacMacroStep_and {x : List Bool} {C : Circuit Unbounded.signature x.length 1}
    (hnnf : C.IsSemiUnboundedNNF) {D₀ w d k m Lseek : ℕ} {obs : List (ℕ × ℕ)} {pend : PdaNext}
    {cs : List Bool} (hk : k < C.size) (hd0 : d ≠ 0)
    (hpre : SacGatePre C D₀ w d k Lseek obs pend hk)
    (hop : (C.code.1[k]'(C.length_code_fst ▸ hk)).1 = .and m) :
    SacMacroResult C D₀ w d obs pend cs := by
  obtain ⟨hwk, hd, hobs, hLseek, hpre_eq, hpre_bd⟩ := hpre
  set B := 4 * (sacInput x C).length + 2 * D₀ + 20
  set st := frameStack obs
  set g := C.code.1[k]'(C.length_code_fst ▸ hk)
  set Lpre := 1 + Lseek + g.1.toNat
  have hlenY := sacInput_gates_length_le x C
  have hsize_le : C.size ≤ (sacInput x C).length := sacInput_size_le
  have hB_rd : 4 * (sacInput x C).length + d + 20 ≤ B := by dsimp only [B]; omega
  have hgo_le := gateOff_encGate_le C hk
  have hof_y := sacInput_opFalse (x := x) hk
  have hm_le2 := isSemiUnboundedNNF_and_le_two hnnf hk hop
  have hlen_m : g.2.length = m := by rw [sacGate_length_snd C hk, hop]
  have htoNat : g.1.toNat = 2 * m + 1 := by simp [hop, Unbounded.Op.toNat]
  match m, hm_le2, hlen_m, htoNat, hop with
  | 0, _, _, htoNat, hop =>
    exact sacMacro_snoc_pop hobs
      (by rw [hwk, sacWireVal_gate_and hk hop]; intro r hr; omega)
      (by dsimp only [Lpre] at *; omega) hpre_eq hpre_bd (fun _ => by
        rw [sacEval_step_of_lt (by simp) (by simp), sacEvalQuery_of_lt (by simp)]
        dsimp only [g] at htoNat ⊢
        simp only [sacPhaseQuery, hof_y]
        simp [sacPhaseStep, htoNat, sacPop, pdaApplyStack])
      sacBounded_mk
  | 1, _, hlen1, _, hop =>
    have hr0_c : 0 < g.2.length := by omega
    set w0 := g.2[0]'hr0_c
    have hw0_lt := (sacWireDepth_child_lt C hk hr0_c).1
    obtain ⟨hread_eq, hread_bd⟩ := replay_readGateWire (C := C) hk hr0_c
      (mode := 1) (by decide) (cw := x.length + k) (sacInput_wire_le hk) hB_rd st
    set Lr := 2 * (encNat w0).length
    have hLr_le := two_mul_encNat_child_le_encGate g hr0_c
    dsimp only [g] at hLr_le
    obtain ⟨hrun_end, hrun_bd⟩ := sacReplay_pre_step_read_step (y := sacInput x C) hpre_eq hpre_bd
      (sacEval_step_phase5_read (x := x) (d := d) (mode := 1) hk st · (Or.inr (Or.inl ⟨hop, rfl⟩)))
      hread_eq hread_bd (sacEval_step_phase6_mode1 hk hr0_c st)
      (by dsimp only [sacEvalState, w0, g] at *; exact sacBounded_mk)
    refine sacMacro_handleNext (by dsimp only [Lpre, Lr, w0, g] at *; omega) hw0_lt (by omega)
      hobs (evalPot_dec_lt hd0 obs) ?_ hrun_end hrun_bd
    rintro ⟨hw0, ho⟩
    refine ⟨?_, ho⟩
    rw [hwk, sacWireVal_gate_and hk hop]
    intro r hr
    obtain rfl : r = 0 := by omega
    simpa only [g, List.getElem?_eq_getElem hr0_c, Option.elim_some] using hw0
  | 2, _, _, _, hop =>
    exact sacMacroStep_and2 hk hd0 ⟨hwk, hd, hobs, hLseek, hpre_eq, hpre_bd⟩ hop

private theorem sacMacroStep_or {x : List Bool} {C : Circuit Unbounded.signature x.length 1}
    {D₀ w d k m Lseek : ℕ} {obs : List (ℕ × ℕ)} {pend : PdaNext} {cs : List Bool}
    (hk : k < C.size) (hd0 : d ≠ 0) (hpre : SacGatePre C D₀ w d k Lseek obs pend hk)
    (hop : (C.code.1[k]'(C.length_code_fst ▸ hk)).1 = .or m) :
    SacMacroResult C D₀ w d obs pend cs := by
  obtain ⟨hwk, hd, hobs, hLseek, hpre_eq, hpre_bd⟩ := hpre
  set g := C.code.1[k]'(C.length_code_fst ▸ hk)
  set Lpre := 1 + Lseek + g.1.toNat
  have hlenY := sacInput_gates_length_le x C
  have hsize_le : C.size ≤ (sacInput x C).length := sacInput_size_le
  have hgo_le := gateOff_encGate_le C hk
  have hop_le := encOp_length_le_encGate g
  have hof_y := sacInput_opFalse (x := x) hk
  have hlen_m : g.2.length = m := by rw [sacGate_length_snd C hk, hop]
  have htoNat : g.1.toNat = 2 * m + 2 := by simp [hop, Unbounded.Op.toNat]
  cases m with
  | zero =>
    exact sacMacro_snoc_reject (by dsimp only [Lpre, g] at *; omega) hpre_eq hpre_bd (fun _ => by
      rw [sacEval_step_of_lt (by simp) (by simp), sacEvalQuery_of_lt (by simp)]
      dsimp only [g] at htoNat ⊢
      simp only [sacPhaseQuery, hof_y]
      simp [sacPhaseStep, htoNat, sacHalt, pdaApplyStack]) sacBounded_mk
  | succ m' =>
    set m := m' + 1
    have hstep59 (b : Bool) := sacEval_step_phase5_or (x := x) (d := d) hk hop (Nat.succ_pos m')
      (frameStack obs) b
    dsimp only [SacMacroResult]
    by_cases hshort : cs.length ≤ Lpre
    · exact Or.inl ⟨hpre_bd cs hshort, by dsimp only [Lpre, g] at *; omega⟩
    · have hor := replay_orChoose_all (C := C) hk hop
        (rd := d) (B := 4 * (sacInput x C).length + 2 * D₀ + 20) (by omega) (frameStack obs)
        0 (Nat.succ_pos m') (cs.drop (Lpre + 1))
      have hwo_m := wireOff_le g (by omega : m ≤ g.2.length)
      rcases hor with ⟨hbd_or, hlen_or⟩ |
        ⟨r', hr', _, len', hlen'_le, hlen'_bd, hbd_or, heq_or⟩
      · refine Or.inl ⟨?_, by
          simp only [List.length_drop] at hlen_or
          dsimp only [Lpre, g] at *
          omega⟩
        rw [show cs = cs.take Lpre ++ cs[Lpre]'(by omega) :: cs.drop (Lpre + 1) by
          rw [← List.drop_eq_getElem_cons (by omega), List.take_append_drop],
          sacEvalMachine.replay_append, hpre_eq _ (List.length_take_of_le (by omega)),
          PushdownQueryMachine.replay_cons, hstep59 _]
        exact hbd_or
      · have hwo_r' := wireOff_le g (by omega : r' + 1 ≤ g.2.length)
        have hr'_c : r' < (C.code.1[k]'(C.length_code_fst ▸ hk)).2.length := by
          simpa [g] using (by omega : r' < g.2.length)
        have hwr'_lt := (sacWireDepth_child_lt C hk hr'_c).1
        have hval_imp : sacWireVal C x (g.2[r']'(by omega)) = true → sacWireVal C x w = true := by
          intro hwr'
          rw [hwk, sacWireVal_gate_or hk hop]
          refine ⟨r', hr', ?_⟩
          have hget : g.2[r']? = some (g.2[r']'(by omega)) := List.getElem?_eq_getElem (by omega)
          simpa only [g, hget, Option.elim_some] using hwr'
        refine Or.inr (Or.inr (Or.inr ⟨Lpre + 1 + len', g.2[r']'(by omega), d - 1, obs, .stay,
          by simp only [List.length_drop] at hlen'_le; omega,
          by dsimp only [Lpre, g] at *; omega, by decide, hwr'_lt,
          by omega, hobs, evalPot_dec_lt hd0 obs, fun ⟨hw', ho⟩ => ⟨hval_imp hw', ho⟩, ?_, ?_⟩))
        · intro j hj
          by_cases h1 : j ≤ Lpre
          · exact hpre_bd (cs.take j) (by simp only [List.length_take]; omega)
          · rw [show j = Lpre + 1 + (j - (Lpre + 1)) by omega,
              list_take_split cs (by simp only [List.length_drop] at hlen'_le; omega),
              sacEvalMachine.replay_append, hpre_eq _ (List.length_take_of_le (by omega)),
              PushdownQueryMachine.replay_cons, hstep59 _]
            exact hbd_or (j - (Lpre + 1)) (by omega)
        · rw [list_take_split cs (by simp only [List.length_drop] at hlen'_le; omega),
            sacEvalMachine.replay_append, hpre_eq _ (List.length_take_of_le (by omega)),
            PushdownQueryMachine.replay_cons, hstep59 _]
          exact heq_or

/-- Single macro-step classification from `(sacEvalState x.length w d pend, frameStack obs)`:
every choice sequence either stays bounded within `< B_step` steps, halts cleanly (accepting iff
leaf-true with empty stack), or reaches a valid next obligation configuration with strictly smaller
potential `evalPot`. -/
private theorem sacMacroStep_all {x : List Bool} {C : Circuit Unbounded.signature x.length 1}
    (hnnf : C.IsSemiUnboundedNNF) {D₀ w d : ℕ} {obs : List (ℕ × ℕ)} {pend : PdaNext}
    (hpend : pend ≠ .halt) (hw : w < x.length + C.size) (hd : d ≤ D₀)
    (hobs : ∀ o ∈ obs, o.1 < x.length + C.size ∧ o.2 ≤ D₀) (cs : List Bool) :
    SacMacroResult C D₀ w d obs pend cs := by
  set y := sacInput x C
  set B := 4 * y.length + 2 * D₀ + 20
  set s0 := sacEvalState x.length w d pend
  set st := frameStack obs
  have hlenY := sacInput_gates_length_le x C
  have hsize_le : C.size ≤ y.length := sacInput_size_le
  have hB_rd : 4 * (sacInput x C).length + d + 20 ≤ B := by dsimp only [B, y]; omega
  have hbd0 : SacBounded B s0 := by
    dsimp only [s0, sacEvalState, B, y] at *
    exact sacBounded_mk
  obtain ⟨h0_eq, h0_bd⟩ := sacReplay_zero (y := y) (st0 := st) hbd0
  by_cases hwin : w < x.length
  · have hbit_y : (sacInput x C)[2 * w + 1]? = some x[w] := sacInput_inputBit hwin
    cases hbit : x[w]
    · rw [hbit] at hbit_y
      exact sacMacro_snoc_reject (by omega) h0_eq h0_bd (fun _ => by
        rw [sacEval_step_of_lt hpend (by simp [s0, sacEvalState]),
          sacEvalQuery_of_lt (by simp [s0, sacEvalState])]
        simp [s0, sacEvalState, sacPhaseQuery, hbit_y, sacPhaseStep, hwin, sacHalt,
          pdaApplyStack]) hbd0
    · rw [hbit] at hbit_y
      exact sacMacro_snoc_pop hobs (by rw [sacWireVal_input hwin, hbit]) (by omega)
        h0_eq h0_bd (fun _ => by
          rw [sacEval_step_of_lt hpend (by simp [s0, sacEvalState]),
            sacEvalQuery_of_lt (by simp [s0, sacEvalState])]
          simp [s0, sacEvalState, sacPhaseQuery, hbit_y, sacPhaseStep, hwin, sacPop,
            pdaApplyStack]) hbd0
  · by_cases hd0 : d = 0
    · exact sacMacro_snoc_reject (by omega) h0_eq h0_bd (fun _ => by
        rw [sacEval_step_of_lt hpend (by simp [s0, sacEvalState])]
        simp [s0, sacEvalState, sacPhaseStep, hwin, hd0, sacHalt, pdaApplyStack]) hbd0
    · set k := w - x.length
      have hk : k < C.size := by omega
      have hwk : w = x.length + k := by omega
      set g := C.code.1[k]'(C.length_code_fst ▸ hk)
      have hstep34 (b : Bool) : sacEvalMachine.step y s0 st b =
          (⟨4, x.length, 0, 0, 0, 0, 1, x.length + k, d, 0, 0, .stay, false⟩, st) := by
        rw [sacEval_step_of_lt hpend (by simp [s0, sacEvalState])]
        simp [sacEvalState, sacPhaseStep, hd0, hwk, pdaApplyStack, s0]
      obtain ⟨Lseek, hLseek_le, hseek_eq, hseek_bd⟩ := replay_seekGate (C := C) hk hB_rd st
      obtain ⟨hop_eq, hop_bd⟩ := replay_readOp (C := C) hk hB_rd st
      obtain ⟨h34_eq, h34_bd⟩ :=
        sacReplay_snoc_step h0_eq h0_bd hstep34 (hseek_bd [] (Nat.zero_le _))
      obtain ⟨hseek'_eq, hseek'_bd⟩ := sacReplay_append h34_eq h34_bd hseek_eq hseek_bd
      obtain ⟨hpre_eq, hpre_bd⟩ := sacReplay_append hseek'_eq hseek'_bd hop_eq hop_bd
      have hpre : SacGatePre C D₀ w d k Lseek obs pend hk :=
        ⟨hwk, hd, hobs, hLseek_le, hpre_eq, hpre_bd⟩
      cases hop : g.1 with
      | not => exact sacMacroStep_not hnnf hk hpre hop
      | and m => exact sacMacroStep_and hnnf hk hd0 hpre hop
      | or m => exact sacMacroStep_or hk hd0 hpre hop

private theorem sacEval_all_branches {x : List Bool} {C : Circuit Unbounded.signature x.length 1}
    (hnnf : C.IsSemiUnboundedNNF) {D₀ : ℕ} :
    let y := sacInput x C
    let B := 4 * y.length + 2 * D₀ + 20
    ∀ (pot : ℕ) (w d : ℕ) (obs : List (ℕ × ℕ)) (pend : PdaNext),
      evalPot d obs = pot → pend ≠ .halt → w < x.length + C.size → d ≤ D₀ →
      (∀ o ∈ obs, o.1 < x.length + C.size ∧ o.2 ≤ D₀) →
      ∀ cs : List Bool,
        let res := sacEvalMachine.replay y cs (sacEvalState x.length w d pend) (frameStack obs)
        SacBounded B res.1 ∧
        ((pot + 1) * B ≤ cs.length → sacEvalMachine.halted res.1 = true) ∧
        (sacEvalMachine.halted res.1 = true → sacEvalMachine.accept res.1 = true →
          sacWireVal C x w = true ∧ ∀ o ∈ obs, sacWireVal C x o.1 = true) := by
  intro y B pot
  have hB_pos : 0 < B := by dsimp only [B]; omega
  induction pot using Nat.strong_induction_on with
  | ind pot ih =>
    intro w d obs pend hpot hpend hw hd hobs cs
    have hbd_halt : SacBounded B (sacEvalMachine.replay y cs (sacEvalState x.length w d pend)
          (frameStack obs)).1 ∧
        ((pot + 1) * B ≤ cs.length →
          sacEvalMachine.halted (sacEvalMachine.replay y cs (sacEvalState x.length w d pend)
            (frameStack obs)).1 = true) := by
      have hm := sacMacroStep_all hnnf (D₀ := D₀) hpend hw hd hobs cs
      dsimp only [SacMacroResult] at hm
      rcases hm with ⟨hbd, hshort⟩ | ⟨hbd, hh, _⟩ | ⟨hbd, hh, _, _, _⟩ |
        ⟨len, w', d', obs', pend', hlen_le, hlen_B, hpend', hw', hd', hobs', hpot_lt, _,
          _, heq_pre⟩
      · exact ⟨hbd, fun hge => by
          have : B ≤ (pot + 1) * B := Nat.le_mul_of_pos_left B (Nat.succ_pos pot)
          dsimp only [B, y] at this hge; omega⟩
      · exact ⟨hbd, fun _ => hh⟩
      · exact ⟨hbd, fun _ => hh⟩
      · have hmul : (evalPot d' obs' + 1) * B + B ≤ (pot + 1) * B := by
          have : evalPot d' obs' + 1 + 1 ≤ pot + 1 := by omega
          calc (evalPot d' obs' + 1) * B + B = (evalPot d' obs' + 1 + 1) * B := by ring
            _ ≤ (pot + 1) * B := Nat.mul_le_mul_right B this
        obtain ⟨hbd', hhalt', -⟩ := ih (evalPot d' obs') (by omega) w' d' obs' pend' rfl
          hpend' hw' hd' hobs' (cs.drop len)
        have hsplit : sacEvalMachine.replay y cs (sacEvalState x.length w d pend) (frameStack obs) =
            sacEvalMachine.replay y (cs.drop len) (sacEvalState x.length w' d' pend')
              (frameStack obs') := by
          conv_lhs => rw [← List.take_append_drop len cs]
          rw [sacEvalMachine.replay_append]
          exact congrArg (fun p => sacEvalMachine.replay y (cs.drop len) p.1 p.2) heq_pre
        rw [hsplit]
        have hlen_B' : len ≤ B := hlen_B
        exact ⟨hbd', fun hge => hhalt' (by simp only [List.length_drop]; omega)⟩
    refine ⟨hbd_halt.1, hbd_halt.2, fun hh ha => ?_⟩
    set csExt := cs ++ List.replicate B false
    have hext : sacEvalMachine.replay y csExt (sacEvalState x.length w d pend) (frameStack obs) =
        sacEvalMachine.replay y cs (sacEvalState x.length w d pend) (frameStack obs) := by
      rw [sacEvalMachine.replay_append, sacEvalMachine.replay_of_halted y hh]
    have hlenExt : B ≤ csExt.length := by
      simp only [csExt, List.length_append, List.length_replicate]; omega
    have hm := sacMacroStep_all hnnf (D₀ := D₀) hpend hw hd hobs csExt
    dsimp only [SacMacroResult] at hm
    rcases hm with ⟨_, hshort⟩ | ⟨_, _, haF⟩ | ⟨_, _, _, hval, hnil⟩ |
      ⟨len, w', d', obs', pend', hlen_le, _, hpend', hw', hd', hobs', hpot_lt, hval_imp,
        _, heq_pre⟩
    · dsimp only [B, y] at hlenExt hshort; omega
    · rw [hext] at haF; exact absurd (haF.symm.trans ha) (by decide)
    · exact ⟨hval, by simp [hnil]⟩
    · have hsplit : sacEvalMachine.replay y (csExt.drop len) (sacEvalState x.length w' d' pend')
          (frameStack obs') =
          sacEvalMachine.replay y cs (sacEvalState x.length w d pend) (frameStack obs) := by
        rw [← hext]
        conv_rhs => rw [← List.take_append_drop len csExt]
        rw [sacEvalMachine.replay_append]
        exact (congrArg (fun p => sacEvalMachine.replay y (csExt.drop len) p.1 p.2) heq_pre).symm
      obtain ⟨-, -, hsound'⟩ := ih (evalPot d' obs') (by omega) w' d' obs' pend' rfl
        hpend' hw' hd' hobs' (csExt.drop len)
      rw [hsplit] at hsound'
      exact hval_imp (hsound' hh ha)

private theorem sacEval_complete_not_step {x : List Bool}
    {C : Circuit Unbounded.signature x.length 1} (hnnf : C.IsSemiUnboundedNNF) {k d : ℕ}
    (hk : k < C.size) (hop : (C.code.1[k]'(C.length_code_fst ▸ hk)).1 = .not)
    (hval : sacWireVal C x (x.length + k) = true) (st : List EvalStackSym) :
    let g := C.code.1[k]'(C.length_code_fst ▸ hk)
    ∃ csMid : List Bool,
      sacEvalMachine.replay (sacInput x C) csMid
        ⟨5, x.length, 2 * g.1.toNat, gateOff C k, g.1.toNat, 0, 1, x.length + k, d, 0, 0,
          .stay, false⟩ st =
        (⟨13, x.length, 0, 0, 0, 0, 1, 0, 0, 0, 0, .stay, false⟩, st) := by
  intro g
  obtain ⟨_, hr0_c, hwi_lt⟩ := isSemiUnboundedNNF_not_child_lt hnnf hk hop
  set wi := g.2[0]'hr0_c
  have hbx : x[wi] = false := by
    rw [sacWireVal_gate_not hk hop (List.getElem?_eq_getElem hr0_c),
      sacWireVal_input hwi_lt, Bool.not_eq_true'] at hval
    exact hval
  have hwi_y : (sacInput x C)[2 * wi + 1]? = some false := by
    rw [← hbx]
    exact sacInput_inputBit hwi_lt
  obtain ⟨hread_eq, -⟩ := replay_readGateWire (C := C) hk hr0_c
    (mode := 0) (by decide) (cw := x.length + k) (sacInput_wire_le hk) le_rfl st
  refine ⟨false :: (List.replicate (2 * (encNat wi).length) false ++ [false, false]), ?_⟩
  rw [PushdownQueryMachine.replay_cons,
    sacEval_step_phase5_read (x := x) (d := d) (mode := 0) hk st false (Or.inl ⟨hop, rfl⟩),
    sacEvalMachine.replay_append, hread_eq _ List.length_replicate,
    PushdownQueryMachine.replay_cons, sacEval_step_phase6_mode0 hk hr0_c st false,
    PushdownQueryMachine.replay_cons, PushdownQueryMachine.replay_nil,
    sacEval_step_of_lt (by simp) (by simp), sacEvalQuery_of_lt (by simp)]
  simp [sacPhaseQuery, hwi_y, sacPhaseStep, hwi_lt, sacPop, pdaApplyStack, wi, g]

private theorem sacEval_complete_and1_step {x : List Bool}
    {C : Circuit Unbounded.signature x.length 1} {k d : ℕ} (hk : k < C.size)
    (hop : (C.code.1[k]'(C.length_code_fst ▸ hk)).1 = .and 1)
    (hr0_c : 0 < (C.code.1[k]'(C.length_code_fst ▸ hk)).2.length) (st : List EvalStackSym) :
    let g := C.code.1[k]'(C.length_code_fst ▸ hk)
    ∃ csMid : List Bool,
      sacEvalMachine.replay (sacInput x C) csMid
        ⟨5, x.length, 2 * g.1.toNat, gateOff C k, g.1.toNat, 0, 1, x.length + k, d, 0, 0,
          .stay, false⟩ st =
        (sacEvalState x.length (g.2[0]'hr0_c) (d - 1) .stay, st) := by
  intro g
  set w0 := g.2[0]'hr0_c
  obtain ⟨hread_eq, -⟩ := replay_readGateWire (C := C) hk hr0_c
    (mode := 1) (by decide) (cw := x.length + k) (sacInput_wire_le hk) le_rfl st
  refine ⟨false :: (List.replicate (2 * (encNat w0).length) false ++ [false]), ?_⟩
  rw [PushdownQueryMachine.replay_cons,
    sacEval_step_phase5_read (x := x) (d := d) (mode := 1) hk st false
      (Or.inr (Or.inl ⟨hop, rfl⟩)),
    sacEvalMachine.replay_append, hread_eq _ List.length_replicate,
    PushdownQueryMachine.replay_cons, PushdownQueryMachine.replay_nil]
  rw [sacEval_step_phase6_mode1 hk hr0_c st false]

private theorem sacEval_complete_and2_step {x : List Bool}
    {C : Circuit Unbounded.signature x.length 1} {k d : ℕ} (hk : k < C.size)
    (hop : (C.code.1[k]'(C.length_code_fst ▸ hk)).1 = .and 2)
    (hr0_c : 0 < (C.code.1[k]'(C.length_code_fst ▸ hk)).2.length)
    (hr1_c : 1 < (C.code.1[k]'(C.length_code_fst ▸ hk)).2.length) (obs : List (ℕ × ℕ)) :
    let g := C.code.1[k]'(C.length_code_fst ▸ hk)
    ∃ csMid : List Bool,
      sacEvalMachine.replay (sacInput x C) csMid
        ⟨5, x.length, 2 * g.1.toNat, gateOff C k, g.1.toNat, 0, 1, x.length + k, d, 0, 0,
          .stay, false⟩ (frameStack obs) =
        (sacEvalState x.length (g.2[0]'hr0_c) (d - 1) .stay,
          frameStack ((g.2[1]'hr1_c, d - 1) :: obs)) := by
  intro g
  set w0 := g.2[0]'hr0_c
  set w1 := g.2[1]'hr1_c
  set B := 4 * (sacInput x C).length + 2 * d + 20
  have hlenY := sacInput_gates_length_le x C
  have hsize_le : C.size ≤ (sacInput x C).length := sacInput_size_le
  have hw0_lt : w0 < x.length + C.size := (sacWireDepth_child_lt C hk hr0_c).1
  have hw1_lt : w1 < x.length + C.size := (sacWireDepth_child_lt C hk hr1_c).1
  have hB_rd : 4 * (sacInput x C).length + d + 20 ≤ B := by dsimp only [B]; omega
  obtain ⟨hr0_eq, -⟩ := replay_readGateWire (C := C) hk hr0_c
    (mode := 2) (by decide) (cw := x.length + k) (sacInput_wire_le hk) hB_rd (frameStack obs)
  obtain ⟨hr1_eq, -⟩ := replay_readGateWire (C := C) hk hr1_c
    (mode := 3) (by decide) (cw := w0) (by omega) hB_rd (frameStack obs)
  obtain ⟨hpd_eq, -⟩ := replay_pushDepth (sacInput x C) x.length w0 (d - 1) w1 B
    ⟨by omega, by omega, by omega, by omega, by omega⟩
    (d - 1) (.sep :: frameStack obs) (by omega) (.push .sep) (by decide)
  obtain ⟨hpw_eq, -⟩ := replay_pushWire (sacInput x C) x.length w0 (d - 1) B
    ⟨by omega, by omega, by omega, by omega⟩ w1
    (.mid :: natStackBits (d - 1) ++ .sep :: frameStack obs) (by omega) (.push .mid) (by decide)
  refine ⟨false :: (List.replicate (2 * (encNat w0).length) false ++
    false :: (List.replicate (2 * (encNat w1).length) false ++
    false :: (List.replicate (Nat.size (d - 1) + 1) false ++
    List.replicate (Nat.size w1 + 1) false))), ?_⟩
  rw [PushdownQueryMachine.replay_cons,
    sacEval_step_phase5_read (x := x) (d := d) (mode := 2) hk (frameStack obs) false
      (Or.inr (Or.inr ⟨hop, rfl⟩)),
    sacEvalMachine.replay_append, hr0_eq _ List.length_replicate,
    PushdownQueryMachine.replay_cons, sacEval_step_phase6_mode2 hk hr0_c _ false,
    sacEvalMachine.replay_append, hr1_eq _ List.length_replicate,
    PushdownQueryMachine.replay_cons, sacEval_step_phase6_mode3 hk hr1_c _ false,
    sacEvalMachine.replay_append, hpd_eq _ List.length_replicate,
    hpw_eq _ List.length_replicate]
  simp only [sacEvalState, frameStack, List.append_assoc, List.cons_append, List.nil_append]

private theorem sacEval_complete_gate_pre {x : List Bool}
    {C : Circuit Unbounded.signature x.length 1} {k d : ℕ} {pend : PdaNext} (hk : k < C.size)
    (hpend : pend ≠ .halt) (hd0 : d ≠ 0) (st : List EvalStackSym) :
    let g := C.code.1[k]'(C.length_code_fst ▸ hk)
    ∃ csPre : List Bool,
      sacEvalMachine.replay (sacInput x C) csPre (sacEvalState x.length (x.length + k) d pend) st =
        (⟨5, x.length, 2 * g.1.toNat, gateOff C k, g.1.toNat, 0, 1, x.length + k, d, 0, 0,
          .stay, false⟩, st) := by
  intro g
  obtain ⟨Lseek, -, hseek_eq, -⟩ := replay_seekGate (C := C) hk le_rfl st
  obtain ⟨hop_eq, -⟩ := replay_readOp (C := C) hk le_rfl st
  refine ⟨false :: (List.replicate Lseek false ++ List.replicate g.1.toNat false), ?_⟩
  rw [PushdownQueryMachine.replay_cons, sacEval_step_of_lt hpend (by simp [sacEvalState])]
  simp only [sacEvalState, sacPhaseStep, show ¬ x.length + k < x.length by omega, hd0, ↓reduceIte,
    pdaApplyStack]
  rw [sacEvalMachine.replay_append, hseek_eq _ List.length_replicate,
    hop_eq _ List.length_replicate]

private theorem sacEval_complete_or_step {x : List Bool}
    {C : Circuit Unbounded.signature x.length 1} {k m d r' : ℕ} (hk : k < C.size)
    (hop : (C.code.1[k]'(C.length_code_fst ▸ hk)).1 = .or m)
    (hr' : r' < m) (hr'_c : r' < (C.code.1[k]'(C.length_code_fst ▸ hk)).2.length)
    (st : List EvalStackSym) :
    let g := C.code.1[k]'(C.length_code_fst ▸ hk)
    ∃ csMid : List Bool,
      sacEvalMachine.replay (sacInput x C) csMid
        ⟨5, x.length, 2 * g.1.toNat, gateOff C k, g.1.toNat, 0, 1, x.length + k, d, 0, 0,
          .stay, false⟩ st =
        (sacEvalState x.length (g.2[r']'hr'_c) (d - 1) .stay, st) := by
  intro g
  obtain ⟨csOr, hcsOr⟩ := replay_orChoose_exists (C := C) hk hop le_rfl st 0 r' (Nat.zero_le _) hr'
  refine ⟨false :: csOr, ?_⟩
  rw [PushdownQueryMachine.replay_cons, sacEval_step_phase5_or (x := x) (d := d) hk hop
    (by omega) st false, hcsOr]

private theorem sacEval_complete_and0_step {x : List Bool}
    {C : Circuit Unbounded.signature x.length 1} {k d : ℕ} (hk : k < C.size)
    (hop : (C.code.1[k]'(C.length_code_fst ▸ hk)).1 = .and 0) (st : List EvalStackSym) :
    let g := C.code.1[k]'(C.length_code_fst ▸ hk)
    sacEvalMachine.step (sacInput x C)
      ⟨5, x.length, 2 * g.1.toNat, gateOff C k, g.1.toNat, 0, 1, x.length + k, d, 0, 0,
        .stay, false⟩ st false =
      (⟨13, x.length, 0, 0, 0, 0, 1, 0, 0, 0, 0, .stay, false⟩, st) := by
  intro g
  have hof_y := sacInput_opFalse (x := x) hk
  rw [sacEval_step_of_lt (by simp) (by simp), sacEvalQuery_of_lt (by simp)]
  simp only [sacPhaseQuery, g, hof_y]
  simp [sacPhaseStep, hop, Unbounded.Op.toNat, sacPop, pdaApplyStack]

private theorem sacEval_complete_finishPop {x : List Bool}
    {C : Circuit Unbounded.signature x.length 1} {D₀ d : ℕ} {obs : List (ℕ × ℕ)}
    (hobs : ∀ o ∈ obs, o.1 < x.length + C.size ∧ o.2 ≤ D₀ ∧
      sacWireVal C x o.1 = true ∧ sacWireDepth C o.1 ≤ o.2)
    (hrec : ∀ (w' d' : ℕ) (obs' : List (ℕ × ℕ)),
      evalPot d' obs' < evalPot d obs → w' < x.length + C.size → d' ≤ D₀ →
      sacWireVal C x w' = true → sacWireDepth C w' ≤ d' →
      (∀ o ∈ obs', o.1 < x.length + C.size ∧ o.2 ≤ D₀ ∧
        sacWireVal C x o.1 = true ∧ sacWireDepth C o.1 ≤ o.2) →
      ∃ cs : List Bool,
        sacEvalMachine.halted
          (sacEvalMachine.replay (sacInput x C) cs
            (sacEvalState x.length w' d' .pop) (frameStack obs')).1 = true ∧
        sacEvalMachine.accept
          (sacEvalMachine.replay (sacInput x C) cs
            (sacEvalState x.length w' d' .pop) (frameStack obs')).1 = true) :
    ∃ cs : List Bool,
      sacEvalMachine.halted (sacEvalMachine.replay (sacInput x C) cs
        ⟨13, x.length, 0, 0, 0, 0, 1, 0, 0, 0, 0, .stay, false⟩ (frameStack obs)).1 = true ∧
      sacEvalMachine.accept (sacEvalMachine.replay (sacInput x C) cs
        ⟨13, x.length, 0, 0, 0, 0, 1, 0, 0, 0, 0, .stay, false⟩ (frameStack obs)).1 = true := by
  cases obs with
  | nil =>
    refine ⟨[false], ?_, ?_⟩ <;>
      · rw [PushdownQueryMachine.replay_cons, PushdownQueryMachine.replay_nil,
          sacEval_step_of_lt (by simp) (by simp)]
        rfl
  | cons o obs' =>
    rcases o with ⟨w', d'⟩
    have ho := hobs (w', d') (by simp)
    have hlenY := sacInput_gates_length_le x C
    have hsize_le : C.size ≤ (sacInput x C).length := sacInput_size_le
    obtain ⟨hpop_eq, -⟩ := replay_popFrame (sacInput x C) x.length w' d'
      (4 * (sacInput x C).length + 2 * D₀ + 20)
      ⟨by omega, by omega, by omega, by omega⟩ (frameStack obs')
    obtain ⟨cs', hh', ha'⟩ := hrec w' d' obs' (evalPot_pop_lt d w' d' obs')
      ho.1 ho.2.1 ho.2.2.1 ho.2.2.2 (fun o ho' => hobs o (by simp [ho']))
    refine ⟨List.replicate (Nat.size w' + Nat.size d' + 2) false ++ cs', ?_, ?_⟩ <;>
      · simp only [frameStack]
        rwa [sacEvalMachine.replay_append, hpop_eq _ List.length_replicate]

/-- Completeness of `sacEvalMachine` from any valid obligation configuration whose wires all
evaluate to `true` within their respective depth budgets. -/
private theorem sacEval_complete {x : List Bool} {C : Circuit Unbounded.signature x.length 1}
    (hnnf : C.IsSemiUnboundedNNF) {D₀ : ℕ} :
    let y := sacInput x C
    ∀ (pot : ℕ) (w d : ℕ) (obs : List (ℕ × ℕ)) (pend : PdaNext),
      evalPot d obs = pot → pend ≠ .halt → w < x.length + C.size → d ≤ D₀ →
      sacWireVal C x w = true → sacWireDepth C w ≤ d →
      (∀ o ∈ obs, o.1 < x.length + C.size ∧ o.2 ≤ D₀ ∧
        sacWireVal C x o.1 = true ∧ sacWireDepth C o.1 ≤ o.2) →
      ∃ cs : List Bool,
        sacEvalMachine.halted
          (sacEvalMachine.replay y cs (sacEvalState x.length w d pend) (frameStack obs)).1 = true ∧
        sacEvalMachine.accept
          (sacEvalMachine.replay y cs (sacEvalState x.length w d pend) (frameStack obs)).1 =
          true := by
  intro y pot
  induction pot using Nat.strong_induction_on with
  | ind pot ih =>
    intro w d obs pend hpot hpend hw hd hval hdep hobs
    have finishPop := sacEval_complete_finishPop (x := x) (C := C) (D₀ := D₀) (d := d) hobs
      fun w' d' obs' hlt hw' hd' hv' hdp' ho' =>
        ih (evalPot d' obs') (hpot ▸ hlt) w' d' obs' .pop rfl (by decide) hw' hd' hv' hdp' ho'
    by_cases hwin : w < x.length
    · have hbit_y : y[2 * w + 1]? = some true := by
        rw [← (by rwa [← sacWireVal_input (C := C) hwin] : x[w] = true)]
        exact sacInput_inputBit hwin
      obtain ⟨csP, hhP, haP⟩ := finishPop
      refine ⟨false :: csP, ?_, ?_⟩ <;>
        · rw [PushdownQueryMachine.replay_cons, sacEval_step_of_lt hpend (by simp [sacEvalState]),
            sacEvalQuery_of_lt (by simp [sacEvalState])]
          simpa [sacEvalState, sacPhaseQuery, hbit_y, sacPhaseStep, hwin,
            sacPop, pdaApplyStack] using ‹_›
    · set k := w - x.length
      have hk : k < C.size := by omega
      have hwk : w = x.length + k := by omega
      have hd0 : d ≠ 0 := by have := sacWireDepth_gate_pos C hk; rw [← hwk] at this; omega
      set g := C.code.1[k]'(C.length_code_fst ▸ hk)
      obtain ⟨csPre, hpre⟩ := sacEval_complete_gate_pre (x := x) (C := C) (d := d) hk hpend hd0
        (frameStack obs)
      have hg2_len : g.2.length = Unbounded.signature.Arity g.1 := sacGate_length_snd C hk
      cases hop_eq' : g.1 with
      | not =>
        obtain ⟨csMid, hmid⟩ :=
          sacEval_complete_not_step hnnf hk hop_eq' (hwk ▸ hval) (frameStack obs)
        obtain ⟨csP, hhP, haP⟩ := finishPop
        refine ⟨csPre ++ csMid ++ csP, ?_, ?_⟩ <;>
          rwa [hwk, sacEvalMachine.replay_append, sacEvalMachine.replay_append, hpre, hmid]
      | and m =>
        have hm_le2 := isSemiUnboundedNNF_and_le_two hnnf hk hop_eq'
        have hlen_m : g.2.length = m := by simpa [hop_eq'] using hg2_len
        have hand_child (r : ℕ) (hr : r < m) (hrm : r < g.2.length) :
            sacWireVal C x (g.2[r]'hrm) = true ∧ sacWireDepth C (g.2[r]'hrm) ≤ d - 1 := by
          have hlt_d := (sacWireDepth_child_lt C hk hrm).2
          rw [hwk, sacWireVal_gate_and hk hop_eq'] at hval
          exact ⟨by simpa only [g, List.getElem?_eq_getElem hrm, Option.elim_some] using hval r hr,
            by rw [← hwk] at hlt_d; dsimp only [g]; omega⟩
        match m, hm_le2, hlen_m, hop_eq' with
        | 0, _, _, hop_eq' =>
          obtain ⟨csP, hhP, haP⟩ := finishPop
          refine ⟨csPre ++ false :: csP, ?_, ?_⟩ <;>
            rwa [hwk, sacEvalMachine.replay_append, hpre, PushdownQueryMachine.replay_cons,
              sacEval_complete_and0_step (d := d) hk hop_eq' (frameStack obs)]
        | 1, _, hlen1, hop_eq' =>
          have hr0_c : 0 < g.2.length := by omega
          obtain ⟨hw0_val, hw0_dep⟩ := hand_child 0 (by omega) hr0_c
          obtain ⟨csMid, hmid⟩ := sacEval_complete_and1_step hk hop_eq' hr0_c (frameStack obs)
          obtain ⟨cs', hh', ha'⟩ := ih (evalPot (d - 1) obs) (hpot ▸ evalPot_dec_lt hd0 obs)
            (g.2[0]'hr0_c) (d - 1) obs .stay rfl (by decide)
            (sacWireDepth_child_lt C hk hr0_c).1 (by omega) hw0_val hw0_dep hobs
          refine ⟨csPre ++ csMid ++ cs', ?_, ?_⟩ <;>
            rwa [hwk, sacEvalMachine.replay_append, sacEvalMachine.replay_append, hpre, hmid]
        | 2, _, hlen2, hop_eq' =>
          have hr0_c : 0 < g.2.length := by omega
          have hr1_c : 1 < g.2.length := by omega
          obtain ⟨hw0_val, hw0_dep⟩ := hand_child 0 (by omega) hr0_c
          obtain ⟨hw1_val, hw1_dep⟩ := hand_child 1 (by omega) hr1_c
          obtain ⟨csMid, hmid⟩ := sacEval_complete_and2_step hk hop_eq' hr0_c hr1_c obs
          obtain ⟨cs', hh', ha'⟩ := ih (evalPot (d - 1) ((g.2[1]'hr1_c, d - 1) :: obs))
            (hpot ▸ evalPot_split_lt hd0 (g.2[1]'hr1_c) obs) (g.2[0]'hr0_c) (d - 1)
            ((g.2[1]'hr1_c, d - 1) :: obs) .stay rfl (by decide)
            (sacWireDepth_child_lt C hk hr0_c).1 (by omega) hw0_val hw0_dep
            (fun o ho => by
              rcases List.mem_cons.mp ho with rfl | hm
              · exact ⟨(sacWireDepth_child_lt C hk hr1_c).1, by omega, hw1_val, hw1_dep⟩
              · exact hobs o hm)
          refine ⟨csPre ++ csMid ++ cs', ?_, ?_⟩ <;>
            rwa [hwk, sacEvalMachine.replay_append, sacEvalMachine.replay_append, hpre, hmid]
      | or m =>
        have hlen_m : g.2.length = m := by simpa [hop_eq'] using hg2_len
        rw [hwk, sacWireVal_gate_or hk hop_eq'] at hval
        obtain ⟨r', hr', hr'_val⟩ := hval
        have hr'_c : r' < g.2.length := by omega
        have hchild := sacWireDepth_child_lt C hk hr'_c
        obtain ⟨csMid, hmid⟩ := sacEval_complete_or_step hk hop_eq' hr' hr'_c (frameStack obs)
        obtain ⟨cs', hh', ha'⟩ := ih (evalPot (d - 1) obs) (hpot ▸ evalPot_dec_lt hd0 obs)
          (g.2[r']'hr'_c) (d - 1) obs .stay rfl (by decide) hchild.1 (by omega)
          (by simpa only [g, List.getElem?_eq_getElem hr'_c, Option.elim_some] using hr'_val)
          (by have hlt_d := hchild.2; rw [← hwk] at hlt_d; dsimp only [g]; omega) hobs
        refine ⟨csPre ++ csMid ++ cs', ?_, ?_⟩ <;>
          rwa [hwk, sacEvalMachine.replay_append, sacEvalMachine.replay_append, hpre, hmid]

/-! #### 4.5. Main theorem: `L`-uniform `SAC¹ ⊆ LogCFL` -/

private theorem sacEval_poly_bounds {C : ∀ n, Circuit Unbounded.signature n 1} {c : ℕ}
    (hylen : PolyBounded List.length fun x : List Bool => (sacInput x (C x.length)).length) :
    let D₀ (x : List Bool) := c * (Nat.size x.length + 1)
    let B (x : List Bool) := 4 * (sacInput x (C x.length)).length + 2 * D₀ x + 20
    (∀ x, (C x.length).depth ≤ c * (Nat.log 2 x.length + 1) → (C x.length).depth ≤ D₀ x) ∧
    PolyBounded List.length B ∧
    PolyBounded List.length (fun x => 2 ^ (D₀ x + 1) + 2) := by
  intro D₀ B
  obtain ⟨Cy, dy, hyl⟩ := hylen.exists_le
  have hD0_le (x : List Bool) : D₀ x ≤ c * (x.length + 2) :=
    Nat.mul_le_mul_left c (by have := Nat.size_le_self x.length; omega)
  refine ⟨fun x hd => ?_, ?_, ?_⟩
  · have hlog_sz : Nat.log 2 x.length ≤ Nat.size x.length := by
      cases h : x.length with
      | zero => simp
      | succ m =>
        have hlt : 2 ^ Nat.log 2 (m + 1) < 2 ^ Nat.size (m + 1) :=
          (Nat.pow_log_le_self 2 (Nat.succ_ne_zero m)).trans_lt (Nat.lt_size_self (m + 1))
        exact ((Nat.pow_lt_pow_iff_right (by decide)).mp hlt).le
    exact hd.trans (Nat.mul_le_mul_left c (Nat.add_le_add_right hlog_sz 1))
  · refine PolyBounded.of_forall_le (4 * Cy + 4 * c + 40) (dy + 1) fun x => ?_
    have hy := hyl x
    have hpow1 : (x.length + 1) ^ dy ≤ (x.length + 1) ^ (dy + 1) :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_succ dy)
    have hpow2 : x.length + 1 ≤ (x.length + 1) ^ (dy + 1) := by
      simpa only [pow_one] using Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.succ_pos dy)
    have h1 : 1 ≤ (x.length + 1) ^ (dy + 1) := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have hd := hD0_le x
    have hmul_cy : Cy * (x.length + 1) ^ dy ≤ Cy * (x.length + 1) ^ (dy + 1) :=
      Nat.mul_le_mul_left Cy hpow1
    have hmul_c : c * (x.length + 2) ≤ 2 * c * (x.length + 1) ^ (dy + 1) := by
      calc c * (x.length + 2) ≤ c * (2 * (x.length + 1) ^ (dy + 1)) :=
            Nat.mul_le_mul_left c (by omega)
        _ = 2 * c * (x.length + 1) ^ (dy + 1) := by ring
    dsimp only [B]
    nlinarith
  · refine PolyBounded.of_forall_le (2 ^ (2 * c + 1) + 2) c fun x => ?_
    have hsz : Nat.size x.length ≤ Nat.log2 x.length + 1 := by
      rw [Nat.log2_eq_log_two]
      exact Nat.size_le_log_two_add_one x.length
    have hexp : D₀ x + 1 ≤ c * (Nat.log2 x.length + 2) + 1 := by
      dsimp only [D₀]
      nlinarith
    have hpow : 2 ^ (D₀ x + 1) ≤ 2 ^ (2 * c + 1) * (x.length + 1) ^ c := by
      calc 2 ^ (D₀ x + 1)
          ≤ 2 ^ (c * (Nat.log2 x.length + 2) + 1) := Nat.pow_le_pow_right (by decide) hexp
        _ = 2 ^ (c + 1) * (2 ^ (Nat.log2 x.length + 1)) ^ c := by
            rw [← pow_mul, ← pow_add]
            congr 1
            ring
        _ ≤ 2 ^ (c + 1) * (2 * (x.length + 1)) ^ c :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.two_pow_log2_succ_le _) c)
        _ = 2 ^ (2 * c + 1) * (x.length + 1) ^ c := by
            rw [mul_pow, ← mul_assoc, ← pow_add]
            congr 2
            ring
    have h1 : 1 ≤ (x.length + 1) ^ c := Nat.one_le_pow _ _ (Nat.succ_pos _)
    nlinarith

private theorem sacEval_startup_replay {x : List Bool} {C : Circuit Unbounded.signature x.length 1}
    {c : ℕ} :
    let D₀ := c * (Nat.size x.length + 1)
    let B := 4 * (sacInput x C).length + 2 * D₀ + 20
    let Lstart := (gatesBits C).length + 1 + (2 * (encNat (C.outputs 0).toNat).length + 1)
    Lstart ≤ B ∧
    (∀ cs : List Bool, cs.length = Lstart →
      sacEvalMachine.replay (sacInput x C) cs (sacEvalStart c x) [] =
        (sacEvalState x.length (C.outputs 0).toNat D₀ .stay, [])) ∧
    (∀ cs : List Bool, cs.length ≤ Lstart →
      SacBounded B (sacEvalMachine.replay (sacInput x C) cs (sacEvalStart c x) []).1) := by
  intro D₀ B Lstart
  have hB_rd : 4 * (sacInput x C).length + D₀ + 20 ≤ B := by dsimp only [B]; omega
  obtain ⟨h1_eq, h1_bd⟩ := replay_scanGatesLen (C := C) (rd := D₀) hB_rd
  obtain ⟨h2_eq, h2_bd⟩ := replay_readOut (C := C) (rd := D₀) hB_rd
  have hLstart : Lstart ≤ B := by
    have hlenY : 4 * x.length + 2 + 2 * (gatesBits C).length + 1 +
        2 * (encNat (C.outputs 0).toNat).length + 1 = (sacInput x C).length := by
      enc_len [sacInput_eq, gatesBits]
    dsimp only [Lstart, B]
    omega
  exact ⟨hLstart, sacReplay_append h1_eq h1_bd h2_eq h2_bd⟩

private theorem sacEval_accepts_iff {x : List Bool} {C : Circuit Unbounded.signature x.length 1}
    {c : ℕ} (hnnf : C.IsSemiUnboundedNNF) (hdep : C.depth ≤ c * (Nat.size x.length + 1)) :
    sacEvalMachine.Accepts (sacInput x C) (sacEvalStart c x) ↔
      sacWireVal C x (C.outputs 0).toNat = true := by
  set D₀ := c * (Nat.size x.length + 1)
  set B := 4 * (sacInput x C).length + 2 * D₀ + 20
  set Lstart := (gatesBits C).length + 1 + (2 * (encNat (C.outputs 0).toNat).length + 1)
  obtain ⟨hLstart, hstart_eq, -⟩ := sacEval_startup_replay (x := x) (C := C) (c := c)
  constructor
  · rintro ⟨cs, hh, ha⟩
    set csExt := cs ++ List.replicate B false
    have hext : sacEvalMachine.replay (sacInput x C) csExt (sacEvalStart c x) [] =
        sacEvalMachine.replay (sacInput x C) cs (sacEvalStart c x) [] := by
      rw [sacEvalMachine.replay_append, sacEvalMachine.replay_of_halted _ hh]
    have hge : Lstart ≤ csExt.length := by
      simp only [csExt, List.length_append, List.length_replicate]
      omega
    rw [← hext, ← List.take_append_drop Lstart csExt, sacEvalMachine.replay_append,
      hstart_eq _ (List.length_take_of_le hge)] at hh ha
    exact ((sacEval_all_branches hnnf (D₀ := D₀) (evalPot D₀ []) (C.outputs 0).toNat D₀ [] .stay
      rfl (by decide) (Wire.toNat_lt _) le_rfl (by simp) (csExt.drop Lstart)).2.2 hh ha).1
  · intro hval
    obtain ⟨cs', hh', ha'⟩ := sacEval_complete hnnf (D₀ := D₀) (evalPot D₀ [])
      (C.outputs 0).toNat D₀ [] .stay rfl (by decide) (Wire.toNat_lt _) le_rfl hval
      ((sacWireDepth_output_le _).trans hdep) (by simp)
    refine ⟨List.replicate Lstart false ++ cs', ?_, ?_⟩ <;>
      rwa [sacEvalMachine.replay_append, hstart_eq _ List.length_replicate]

/-- **Venkateswaran (1991), lower bound (`L`-uniform `SAC¹ ⊆ LogCFL`)**
([Venkateswaran1991], [Vollmer1999]): every language decided by
an `L`-uniform family of polynomial-size, `O(log n)`-depth semi-unbounded negation-normal circuits
is decided by a logarithmic-space, polynomial-time `AuxPDA` (hence lies in `LogCFL encBits`). -/
private theorem LogspaceUniformSAC_one_subset_LogCFL : LogspaceUniformSAC 1 ⊆ LogCFL encBits := by
  rintro L ⟨C, hgen, c, hC⟩
  let f : List Bool → List Bool × Σ n, Circuit Unbounded.signature n 1 :=
    fun x => (x, ⟨x.length, C x.length⟩)
  have hlenUnary : ComputableInLogSpace (fun x : List Bool => x.length) encBits encUnary :=
    (ComputableInLogSpace.bitsMap (fun _ => true)).congr fun x => by
      simp [encUnary_apply, encBits_apply]
  have hf : ComputableInLogSpace f encBits (encProd encBits (Unbounded.encCircuit 1)) :=
    ComputableInLogSpace.pair .id (hgen.comp hlenUnary)
  let D₀ (x : List Bool) : ℕ := c * (Nat.size x.length + 1)
  let B (x : List Bool) : ℕ := 4 * (sacInput x (C x.length)).length + 2 * D₀ x + 20
  obtain ⟨hdepth_le, hB_poly, h2pow_poly⟩ :=
    sacEval_poly_bounds (C := C) (c := c) hf.polyBounded_length
  have hsize : ∃ cS, ∀ x s st,
      sacEvalMachine.Reachable (encProd encBits (Unbounded.encCircuit 1) (f x))
        (sacEvalStart c x) s st → (eSacEval s).length ≤ cS * (Nat.log2 x.length + 1) := by
    obtain ⟨CB, dB, hB_le⟩ := hB_poly.exists_le
    refine ⟨22 * (Nat.size (CB + 1) + dB) + 20, fun x s st ⟨cs, hcs⟩ => ?_⟩
    obtain ⟨-, hstart_eq, hstart_bd⟩ := sacEval_startup_replay (x := x) (C := C x.length) (c := c)
    set Lstart :=
      (gatesBits (C x.length)).length + 1 + (2 * (encNat ((C x.length).outputs 0).toNat).length + 1)
    have hbd : SacBounded (B x) s := by
      have hrs : s = (sacEvalMachine.replay (sacInput x (C x.length)) cs (sacEvalStart c x) []).1 :=
        (Prod.mk.inj hcs).1.symm
      rw [hrs]
      by_cases hle : cs.length ≤ Lstart
      · exact hstart_bd cs hle
      · rw [← List.take_append_drop Lstart cs, sacEvalMachine.replay_append,
          hstart_eq _ (List.length_take_of_le (by omega))]
        exact (sacEval_all_branches (hC x.length).1 (D₀ := D₀ x)
          (evalPot (D₀ x) []) ((C x.length).outputs 0).toNat (D₀ x) [] .stay rfl (by decide)
          (Wire.toNat_lt _) le_rfl (by simp) (cs.drop Lstart)).1
    have hlen_s := length_eSacEval_le hbd
    have hlen_B : (encNat (B x)).length ≤ (Nat.size (CB + 1) + dB) * (Nat.log2 x.length + 1) := by
      rw [encNat_apply, Nat.size_eq_bits_len, Nat.size_le]
      have hpos : 0 < (x.length + 1) ^ dB := Nat.pow_pos (Nat.succ_pos _)
      have hn : (x.length + 1) ^ dB ≤ 2 ^ (dB * (Nat.log2 x.length + 1)) := by
        rw [mul_comm, pow_mul]
        exact Nat.pow_le_pow_left Nat.lt_log2_self dB
      calc B x ≤ CB * (x.length + 1) ^ dB := hB_le x
        _ < (CB + 1) * (x.length + 1) ^ dB := by nlinarith
        _ < 2 ^ Nat.size (CB + 1) * 2 ^ (dB * (Nat.log2 x.length + 1)) :=
            Nat.mul_lt_mul_of_lt_of_le (Nat.lt_size_self _) hn (Nat.two_pow_pos _)
        _ = 2 ^ (Nat.size (CB + 1) + dB * (Nat.log2 x.length + 1)) := (pow_add ..).symm
        _ ≤ 2 ^ ((Nat.size (CB + 1) + dB) * (Nat.log2 x.length + 1)) :=
            Nat.pow_le_pow_right (by decide) (by nlinarith [Nat.succ_pos (Nat.log2 x.length)])
    have hL : 1 ≤ Nat.log2 x.length + 1 := Nat.succ_pos _
    nlinarith
  let T_abs (x : List Bool) : ℕ := (2 ^ (D₀ x + 1) + 2) * B x
  have hhalt_abs (x : List Bool) :
      sacEvalMachine.HaltsWithin (encProd encBits (Unbounded.encCircuit 1) (f x))
        (sacEvalStart c x) (T_abs x) := by
    intro cs hcs
    obtain ⟨hLstart, hstart_eq, -⟩ := sacEval_startup_replay (x := x) (C := C x.length) (c := c)
    set Lstart :=
      (gatesBits (C x.length)).length + 1 + (2 * (encNat ((C x.length).outputs 0).toNat).length + 1)
    change Lstart ≤ B x at hLstart
    have hBpos : 0 < B x := by dsimp only [B]; omega
    have hpow_pos : 1 ≤ 2 ^ (D₀ x + 1) := Nat.one_le_two_pow
    have hge : Lstart ≤ cs.length := by dsimp only [T_abs] at hcs; nlinarith
    change sacEvalMachine.halted (sacEvalMachine.replay (sacInput x (C x.length)) cs
      (sacEvalStart c x) []).1 = true
    rw [← List.take_append_drop Lstart cs, sacEvalMachine.replay_append,
      hstart_eq _ (List.length_take_of_le hge)]
    refine (sacEval_all_branches (hC x.length).1 (D₀ := D₀ x)
      (evalPot (D₀ x) []) ((C x.length).outputs 0).toNat (D₀ x) [] .stay rfl (by decide)
      (Wire.toNat_lt _) le_rfl (by simp) (cs.drop Lstart)).2.1 ?_
    have hev : evalPot (D₀ x) [] + 1 ≤ 2 ^ (D₀ x + 1) + 1 := by
      simp only [evalPot, stackPot, Nat.add_zero]
      omega
    have hBx : B x = 4 * (sacInput x (C x.length)).length + 2 * D₀ x + 20 := rfl
    simp only [List.length_drop, hcs, T_abs, ← hBx]
    have hmul : (evalPot (D₀ x) [] + 1) * B x + B x ≤ (2 ^ (D₀ x + 1) + 2) * B x := by
      calc (evalPot (D₀ x) [] + 1) * B x + B x = (evalPot (D₀ x) [] + 1 + 1) * B x := by ring
        _ ≤ (2 ^ (D₀ x + 1) + 2) * B x := Nat.mul_le_mul_right (B x) (by omega)
    omega
  have hlang : {x : List Bool | sacEvalMachine.Accepts
      (encProd encBits (Unbounded.encCircuit 1) (f x)) (sacEvalStart c x)} = L := by
    ext x
    have hdep : (C x.length).depth ≤ D₀ x :=
      hdepth_le x (by simpa only [pow_one] using (hC x.length).2.2)
    change sacEvalMachine.Accepts (sacInput x (C x.length)) (sacEvalStart c x) ↔ x ∈ L
    rw [sacEval_accepts_iff (hC x.length).1 hdep]
    let bx : BitString x.length := fun i => x[i.val]
    have hof : List.ofFn bx = x := List.ofFn_getElem
    have hcomp := congrFun ((hC x.length).2.1 bx) 0
    rw [Circuit.eval_eq_getD (C x.length) Unbounded.interpretation false bx 0, hof] at hcomp
    change sacWireVal (C x.length) x ((C x.length).outputs 0).toNat = L.slice x.length bx at hcomp
    rw [hcomp, Language.slice_eq_true_iff, hof]
  rw [← hlang]
  have hid : ComputableInSpaceWithOutput (fun s : SacEvalState => s) eSacEval eSacEval
      fun s => (eSacEval s).length := of_inO (ComputableInOWithOutput.of_eq fun _ => rfl)
  exact mem_LogCFL_of_pushdownQueryMachine_recompute sacEvalMachine sacEvalQuery_inSpace
    sacEvalNext_inSpace (eSacEval_pending_budget hid) (eSacEval_accFlag_budget hid)
    hf (sacEvalStart c) (sacEvalStart_inSpace c) (fun _ => rfl)
    (fun x => sacEval_validPop _ _) hsize (h2pow_poly.mul hB_poly) hhalt_abs

end SacEval

/-! ### 5. Venkateswaran's characterization: `LogCFL = L`-uniform `SAC¹` -/

/-- **Venkateswaran's theorem (`LogCFL = L`-uniform `SAC¹`)**
([Venkateswaran1991], [Vollmer1999]): a Boolean language is
decided by a logarithmic-space, polynomial-time `AuxPDA` (`LogCFL encBits`) if and only if it is
decided by an `L`-uniform family of polynomial-size, `O(log n)`-depth semi-unbounded
negation-normal circuits (`LogspaceUniformSAC 1`). -/
public theorem LogCFL_eq_LogspaceUniformSAC_one : LogCFL encBits = LogspaceUniformSAC 1 :=
  Set.Subset.antisymm LogCFL_subset_LogspaceUniformSAC_one LogspaceUniformSAC_one_subset_LogCFL

end Cslib.Circuits.Boolean
