/-
Copyright (c) 2026 Samuel Schlesinger, Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Context
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FrameRecursion
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Bool
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.Space

/-!
# Evaluating a game of single-bit moves within linear space

A game of single-bit moves is given by three tests on the list of moves played so far, most recent
first: whether the play has ended (`L`), the value of an ended play (`V`), and whether the
existential player moves next (`P`). Its value (`Cslib.Complexity.BitGame.value`) is evaluated
depth first, as a recursion with readable waiting frames
(`Turing.MultiTapeTM.ComputableInSpaceWithOutput.recWithRuns`). A waiting frame is the move whose
value it
waits for, so the waiting frames are the position. A returned value that decides the position is
its value; otherwise the second move is tried.

When every play ends within `m` moves, the recursion has depth `m`. So a multi-tape machine
evaluates the game within space linear in `m` and in the space of the tests, and logarithmic in the
length of the instance (`Turing.MultiTapeTM.ComputableInSpaceWithOutput.bitGame_value`). The bound
`m` need
not be computable. This is the evaluation behind the inclusion of alternating time in deterministic
space [Chandra, Kozen and Stockmeyer, Section 3][ChandraKozenStockmeyer1981]
[Sipser, Theorem 10.21][Sipser2013]. `Cslib.Complexity.GameTree` evaluates the numerical game
trees of interactive proofs instead, to a fixed depth.

## Main definitions

* `Cslib.Complexity.BitGame.value`: the value of a game, with fuel.

## Main results

* `Cslib.Complexity.BitGame.value_eq_of_le`: more fuel does not change the value once every play
  has ended.
* `Turing.MultiTapeTM.ComputableInSpaceWithOutput.bitGame_value`: a game is evaluated within space
  linear in the length of the plays and the space of the tests, and logarithmic in that of the
  instance.

## References

* [A. K. Chandra, D. C. Kozen, L. J. Stockmeyer, *Alternation*][ChandraKozenStockmeyer1981]
* [M. Sipser, *Introduction to the Theory of Computation*][Sipser2013]
-/

public section

namespace Cslib.Complexity.BitGame

variable (L V P : List Bool → Bool)

/-- The value of the game from the reversed moves `u`, with fuel `r`. -/
@[expose] def value : ℕ → List Bool → Bool
  | 0, u => V u
  | r + 1, u => if L u then V u else if P u then value r (false :: u) || value r (true :: u)
    else value r (false :: u) && value r (true :: u)

variable {L V P}

/-- More fuel does not change the value once every play of the fuel's length ends. -/
theorem value_eq_of_le {r r' : ℕ} (hr : r ≤ r') (u : List Bool)
    (hL : ∀ v : List Bool, v.length = r → L (v ++ u)) : value L V P r' u = value L V P r u := by
  induction r generalizing r' u with
  | zero =>
    have := hL [] rfl
    cases r' <;> simp_all [value]
  | succ r ih =>
    obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ r' by omega)
    by_cases hu : L u
    · simp [value, hu]
    have h₀ := ih (r' := r') (by omega) (false :: u) fun v hv => by
      simpa using hL (v ++ [false]) (by simp [hv])
    have h₁ := ih (r' := r') (by omega) (true :: u) fun v hv => by
      simpa using hL (v ++ [true]) (by simp [hv])
    simp only [value, hu, h₀, h₁]

end Cslib.Complexity.BitGame

namespace Turing.MultiTapeTM.ComputableInSpaceWithOutput

open Cslib.Complexity BigOLe

variable {α : Type} {encIn : α ↪ List Bool}

/-- Active frame of the bit-game recursion: current move bit and optional returned child value. -/
private structure GameFrame where
  /-- Move bit currently being tried. -/
  move : Bool
  /-- Value returned by the last child call, if any. -/
  ret : Option Bool

private enc_structure encGameFrame : GameFrame logspace where
  move : encBool,
  ret : (encSilentOption encBool)

/-- Active frame paired with the reversed list of waiting moves played so far. -/
private structure GameStack where
  /-- Current frame in control. -/
  frame : GameFrame
  /-- Waiting moves (reversed play history). -/
  moves : List Bool

private enc_structure encGameStack : GameStack logspace where
  frame : encGameFrame,
  moves : (encList encBool)

/-- Stored registers of the bit-game recursion: call stack paired with the trivial unit state. -/
private structure GameReg where
  /-- Current frame and waiting move history. -/
  stack : GameStack
  /-- Trivial recursion state. -/
  unit : Unit

private enc_structure encGameReg : GameReg logspace where
  stack : encGameStack,
  unit : encUnit

private def gameRegOfTuple : (((Bool × Option Bool) × List Bool) × Unit) → GameReg
  | (((m, r), u), v) => ⟨⟨⟨m, r⟩, u⟩, v⟩

/-- Structured body of the bit-game recursion operating on `GameReg × α`. -/
private def gameBodyStruct (L V P : α × List Bool → Bool) (p : GameReg × α) :
    ((Bool × Bool) ⊕ Bool) × Unit :=
  if p.1.stack.frame.ret.isSome then
    if p.1.stack.frame.move == false && p.1.stack.frame.ret.getD false != P (p.2, p.1.stack.moves)
    then
      (.inl (true, false), ())
    else (.inr (p.1.stack.frame.ret.getD false), ())
  else if L (p.2, p.1.stack.moves) then (.inr (V (p.2, p.1.stack.moves)), ())
  else (.inl (false, false), ())

/-- The evaluation of a game as a recursion. A waiting frame is the move whose value it waits for,
so the waiting frames are the position. A value that decides the position is returned, and
otherwise the second move is tried. -/
private def gameBody (L V P : α × List Bool → Bool)
    (p : (((Bool × Option Bool) × List Bool) × Unit) × α) : ((Bool × Bool) ⊕ Bool) × Unit :=
  gameBodyStruct L V P (gameRegOfTuple p.1, p.2)

private abbrev encGame : ((Bool × Option Bool) × List Bool) × Unit ↪ List Bool :=
  encProd (encProd (encProd encBool (encSilentOption encBool)) (encList encBool)) encUnit

private theorem encGame_eq_encGameReg (r : ((Bool × Option Bool) × List Bool) × Unit) :
    encGame r = encGameReg (gameRegOfTuple r) := by
  obtain ⟨⟨⟨m, ret⟩, u⟩, v⟩ := r
  simp only [encGame, gameRegOfTuple, encGameReg_apply, encGameRegFields, encGameStack_apply,
    encGameStackFields, encGameFrame_apply, encGameFrameFields, encProd_apply]

private theorem gameBodyStruct_inSpace {L V P : α × List Bool → Bool} {SL SV SP : α × List Bool → ℕ}
    (hL : ComputableInSpaceWithOutput L (encProd encIn encBits) encBool SL)
    (hV : ComputableInSpaceWithOutput V (encProd encIn encBits) encBool SV)
    (hP : ComputableInSpaceWithOutput P (encProd encIn encBits) encBool SP) :
    ComputableInSpaceWithOutput (gameBodyStruct L V P) (encProd encGameReg encIn)
      (encProd (encSum (encProd encBool encBool) encBool) encUnit) fun p =>
        (encGameReg p.1).length + Nat.log2 (encIn p.2).length + (SL (p.2, p.1.stack.moves) +
          SV (p.2, p.1.stack.moves) + SP (p.2, p.1.stack.moves)) := by
  set Bs : GameReg × α → ℕ := fun p =>
    (encGameReg p.1).length + Nat.log2 (encIn p.2).length + (SL (p.2, p.1.stack.moves) +
      SV (p.2, p.1.stack.moves) + SP (p.2, p.1.stack.moves)) with hBs
  have hctx : CoversContext encGameReg encIn Bs := .of_le fun p => by dsimp only [Bs]; omega
  have hr := budget_registers hctx
  have hpos : ComputableInLogSpace
      (fun p : GameReg × α => (p.2, p.1.stack.moves))
      (encProd encGameReg encIn) (encProd encIn encBits) :=
    .pair (.snd encGameReg encIn) (ComputableInLogSpace.listToBits.comp'
      (encGameStack_moves_logSpace.comp'
        (encGameReg_stack_logSpace.comp' (.fst encGameReg encIn))))
  have htest {Q : α × List Bool → Bool} {SQ : α × List Bool → ℕ}
      (hQ : ComputableInSpaceWithOutput Q (encProd encIn encBits) encBool SQ)
      (hle : ∀ q, SQ q ≤ SL q + SV q + SP q) :
      ComputableInSpaceWithOutput (fun p : GameReg × α => Q (p.2, p.1.stack.moves))
        (encProd encGameReg encIn) encBool Bs :=
    (hQ.comp_logSpace hpos).weaken (.add (.of_le fun p => by
      have := hle (p.2, p.1.stack.moves)
      dsimp only [Bs]
      omega) (BigOLe.trans ⟨3, fun p => by
        have := log2_length_encProd_le encGameReg encIn p
        dsimp only
        omega⟩ hctx))
  have hLx := htest hL fun q => by omega
  have hVx := htest hV fun q => by omega
  have hPx := htest hP fun q => by omega
  have _ := budget_finite (encC := encBool)
    (fun (move, ret, player) => (move == false) && (ret != player))
    (by space : ComputableInSpaceWithOutput (fun p : GameReg × α =>
      (p.1.stack.frame.move, p.1.stack.frame.ret.getD false, P (p.2, p.1.stack.moves)))
      (encProd encGameReg encIn) (encProd encBool (encProd encBool encBool)) Bs)
  space [gameBodyStruct]

private theorem gameBody_inSpace {L V P : α × List Bool → Bool} {SL SV SP : α × List Bool → ℕ}
    (hL : ComputableInSpaceWithOutput L (encProd encIn encBits) encBool SL)
    (hV : ComputableInSpaceWithOutput V (encProd encIn encBits) encBool SV)
    (hP : ComputableInSpaceWithOutput P (encProd encIn encBits) encBool SP) :
    ComputableInSpaceWithOutput (gameBody L V P) (encProd encGame encIn)
      (encProd (encSum (encProd encBool encBool) encBool) encUnit) fun p =>
        (encGame p.1).length + Nat.log2 (encIn p.2).length +
          (SL (p.2, (gameRegOfTuple p.1).stack.moves) +
            SV (p.2, (gameRegOfTuple p.1).stack.moves) +
            SP (p.2, (gameRegOfTuple p.1).stack.moves)) := by
  have henc (p : (((Bool × Option Bool) × List Bool) × Unit) × α) :
      encProd encGame encIn p = encProd encGameReg encIn (gameRegOfTuple p.1, p.2) := by
    rw [encProd_apply, encGame_eq_encGameReg]
    rfl
  have h := ComputableInSpaceWithOutput.of_encIn_eq (encIn' := encProd encGame encIn)
    (fun p => (gameRegOfTuple p.1, p.2)) (gameBodyStruct_inSpace hL hV hP) henc
  exact h.mono_le fun p => by
    rw [encGame_eq_encGameReg]

/-- **A game of single-bit moves is evaluated within space linear in its depth.** If every play of
an instance `x` ends, by the leaf test `L`, within `m x` moves, and the leaf test, the value `V` of
the leaves and the player `P` of the positions are computable within the space `Q x` on reversed
move lists of at most `m x` moves, then the value of the game is computable within the space
`O(log |x| + m x + Q x)`. The bound `m x` need not be computable. -/
theorem bitGame_value {L V P : α × List Bool → Bool} {SL SV SP : α × List Bool → ℕ}
    (hL : ComputableInSpaceWithOutput L (encProd encIn encBits) encBool SL)
    (hV : ComputableInSpaceWithOutput V (encProd encIn encBits) encBool SV)
    (hP : ComputableInSpaceWithOutput P (encProd encIn encBits) encBool SP) {m Q : α → ℕ}
    (hleaf : ∀ x u, u.length = m x → L (x, u) = true)
    (hspace : ∀ x u, u.length ≤ m x → SL (x, u) + SV (x, u) + SP (x, u) ≤ Q x) :
    ComputableInSpaceWithOutput
      (fun x => BitGame.value (fun u => L (x, u)) (fun u => V (x, u)) (fun u => P (x, u))
        (m x) [])
      encIn encBool fun x => Nat.log2 (encIn x).length + m x + Q x := by
  let T (p : (((Bool × Option Bool) × List Bool) × Unit) × α) : ℕ :=
    (encGame p.1).length + Nat.log2 (encIn p.2).length +
      (SL (p.2, (gameRegOfTuple p.1).stack.moves) +
        SV (p.2, (gameRegOfTuple p.1).stack.moves) +
        SP (p.2, (gameRegOfTuple p.1).stack.moves))
  have hfit (x : α) (u : List Bool) (hu : u.length ≤ m x) (c : Bool × Option Bool) (r : ℕ) :
      T (((c, u), ()), x) ≤ 8 * m x + 40 + Nat.log2 (encIn x).length + Q x + 2 * r +
        CallStack.cost encBool u := by
    have h := hspace x u hu
    obtain ⟨b, _ | v⟩ := c <;>
      enc_len [T, gameRegOfTuple, length_encList_encBool, encUnit_apply]
  -- a position with `r` moves left
  have hruns (x : α) (r : ℕ) : ∀ u : List Bool, u.length + r = m x →
      Runs (gameBody L V P) T encBool x u ((false, none), ())
        (8 * m x + 40 + Nat.log2 (encIn x).length + Q x + 2 * r)
        (BitGame.value (fun u => L (x, u)) (fun u => V (x, u)) (fun u => P (x, u)) r u, ()) := by
    induction r with
    | zero =>
      intro u hu
      have hf := hfit x u (by omega) (false, none) 0
      exact .ret (by simp [gameBody, gameBodyStruct, gameRegOfTuple, hleaf x u (by omega),
        BitGame.value]) hf
    | succ r ih =>
      intro u hu
      have hf (c : Bool × Option Bool) := hfit x u (by omega) c (r + 1)
      rw [BitGame.value]
      by_cases hL' : L (x, u) = true
      · rw [ite_eq_left hL']
        exact .ret (by simp [gameBody, gameBodyStruct, gameRegOfTuple, hL']) (hf _)
      · rw [ite_eq_right hL']
        have h₀ := ih (false :: u) (by rw [List.length_cons]; omega)
        have h₁ := ih (true :: u) (by rw [List.length_cons]; omega)
        refine .call (saved := false) (child := false) (s' := ())
          (by simp [gameBody, gameBodyStruct, gameRegOfTuple, hL']) (hf _) h₀ ?_ (by enc_len) le_rfl
        generalize BitGame.value (fun u => L (x, u)) (fun u => V (x, u)) (fun u => P (x, u)) r
          (false :: u) = v₀ at *
        generalize BitGame.value (fun u => L (x, u)) (fun u => V (x, u)) (fun u => P (x, u)) r
          (true :: u) = v₁ at *
        by_cases hv : v₀ = P (x, u)
        · refine .ret ?_ (hf _)
          subst hv
          cases hP' : P (x, u) <;> simp [gameBody, gameBodyStruct, gameRegOfTuple, hP']
        · refine .call (saved := true) (child := false) (s' := ())
            (by simp [gameBody, gameBodyStruct, gameRegOfTuple, hv])
            (hf _) h₁ (.ret ?_ (hf _)) (by enc_len) le_rfl
          cases hP' : P (x, u) <;> cases v₀ <;>
            simp_all [gameBody, gameBodyStruct, gameRegOfTuple]
  refine ((recWithRuns (S := fun _ => 0) (budget_const (false, ())) (gameBody_inSpace hL hV hP)
    (fun x => hruns x (m x) [] (by simp))).fst').weaken ⟨50, fun x => ?_⟩
  dsimp only
  omega

end Turing.MultiTapeTM.ComputableInSpaceWithOutput
