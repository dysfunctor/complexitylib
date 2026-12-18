/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.Alternation.Space
public import CslibFrontier.Computability.Complexity.Classes.AuxPDASpace.Basic
import CslibFrontier.Computability.Machines.AuxPDA.SurfaceRadix
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.NatSize
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.AlternatingQueryMachine.Compiler
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.InputLength
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.Space

/-!
# Cook's upper bound: logspace `AuxPDA` recognizers lie in `AL`

Proves the upper bound of Cook's theorem [Cook1971]: every language recognized by a logarithmic-
space auxiliary pushdown automaton (even without a halting bound on non-accepting branches) lies
in alternating logspace `AL`, and hence in `P` via `AL_subset_P`.

## Proof overview

1. By `Turing.AuxPDA.SurfaceRadix.auxPDA_accepts_iff_exists_packedRealTree`, acceptance of a
   space-`O(log n)` `AuxPDA` reduces to the existence of a realizability tree `RealTree` on the
   `S = surfBound = poly(n)` packed surface configurations.
2. A finite fixed-point argument (`nonempty_realTree_iff_realizableInRounds`) shows that `S²`
   rounds of monotone closure over `Fin S × Fin S` already reach the least fixed point of
   `RealTree`.
3. An `O(log n)`-bit `AlternatingQueryMachine` (`cookMachine`) plays the `S²`-round realizability
   game (`pushPop` existentially, `trans` universally), placing every logspace `AuxPDA` recognizer
   in `AL`.

## Main results

* `Cslib.Complexity.mem_AL_of_auxPDA_recognizesInSpace`: every logspace `AuxPDA` recognizer
  (halting not required) lies in `AL`.

## Implementation notes

* The reachable-state invariant `CookInv` is modeled as a `Prop`-valued `structure` with named
  fields rather than a nested conjunction, and `cookRank` provides a strict decreasing measure
  proving uniform halting of `cookMachine`.
* Helper abbreviations (`cookS`, `cookQueryIdx`, `cookAcceptSurf`, `cookStay`, `cookPushPop`)
  carry `M` so `k`, `StackSym`, and `State` are inferred automatically and all statements remain
  free of `let` bindings.

## References

* [S. A. Cook, *Characterizations of Pushdown Machines in Terms of Time-Bounded Computers*,
  JACM 18(1), 1971][Cook1971]
* [A. K. Chandra, D. C. Kozen, L. J. Stockmeyer, *Alternation*][ChandraKozenStockmeyer1981]
-/

public section

namespace Cslib.Complexity

open _root_.Turing _root_.Turing.AuxPDA _root_.Turing.AuxPDA.SurfaceRadix
  _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeTM.ComputableInSpaceWithOutput
open Cslib.Circuits Cslib.Circuits.Boolean

/-! ### 1. Finite fixed-point closure for `RealTree` -/

/-- `r`-round monotone closure of `RealTree` on a finite vertex type `V`. -/
private def RealizableInRounds {V : Type*} (stay : V → V → Prop)
    (pp : V → V → V → V → Prop) : ℕ → V → V → Prop
  | 0, u, v => u = v ∨ stay u v
  | r + 1, u, v =>
      RealizableInRounds stay pp r u v ∨
      (∃ u' v', pp u u' v' v ∧ RealizableInRounds stay pp r u' v') ∨
      (∃ m, RealizableInRounds stay pp r u m ∧ RealizableInRounds stay pp r m v)

private theorem realizableInRounds_mono {V : Type*} {stay : V → V → Prop}
    {pp : V → V → V → V → Prop} {r : ℕ} {u v : V}
    (h : RealizableInRounds stay pp r u v) : RealizableInRounds stay pp (r + 1) u v :=
  Or.inl h

private theorem realizableInRounds_zero_le {V : Type*} {stay : V → V → Prop}
    {pp : V → V → V → V → Prop} {u v : V} (m : ℕ)
    (h0 : RealizableInRounds stay pp 0 u v) : RealizableInRounds stay pp m u v := by
  induction m with
  | zero => exact h0
  | succ m ih => exact realizableInRounds_mono ih

private theorem realizableInRounds_to_realTree {V : Type*} {stay : V → V → Prop}
    {pp : V → V → V → V → Prop} {r : ℕ} {u v : V}
    (h : RealizableInRounds stay pp r u v) : Nonempty (RealTree stay pp u v) := by
  induction r generalizing u v with
  | zero =>
    rcases h with rfl | hstay
    · exact ⟨.refl u⟩
    · exact ⟨.stay hstay⟩
  | succ r ih =>
    rcases h with h | ⟨u', v', hpp, hsub⟩ | ⟨m, h₁, h₂⟩
    · exact ih h
    · obtain ⟨T⟩ := ih hsub
      exact ⟨.pushPop hpp T⟩
    · obtain ⟨T₁⟩ := ih h₁
      obtain ⟨T₂⟩ := ih h₂
      exact ⟨.trans T₁ T₂⟩

/-- **Finite fixed-point theorem for realizability trees**: over any finite vertex type `V`, a
pair `(u, v)` has a `RealTree` (of arbitrary size) iff it appears within `|V|²` monotone rounds. -/
private theorem nonempty_realTree_iff_realizableInRounds {V : Type*} [Fintype V]
    {stay : V → V → Prop} {pp : V → V → V → V → Prop} {u v : V} :
    Nonempty (RealTree stay pp u v) ↔
      RealizableInRounds stay pp (Fintype.card V * Fintype.card V) u v := by
  classical
  refine ⟨fun ⟨T⟩ => ?_, realizableInRounds_to_realTree⟩
  let P (r : ℕ) : Finset (V × V) :=
    Finset.univ.filter fun p => RealizableInRounds stay pp r p.1 p.2
  have hsub (r : ℕ) : P r ⊆ P (r + 1) := fun p hp => by
    simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact realizableInRounds_mono hp
  have hfix_step (r : ℕ) (heq : P r = P (r + 1)) :
      ∀ a b, RealizableInRounds stay pp (r + 1) a b ↔ RealizableInRounds stay pp r a b := by
    intro a b
    have hmem : (a, b) ∈ P (r + 1) ↔ (a, b) ∈ P r := by rw [heq]
    simpa only [P, Finset.mem_filter, Finset.mem_univ, true_and] using hmem
  -- Once two consecutive rounds agree, all subsequent rounds stabilize.
  have hfix_propagate (r : ℕ) (heq : P r = P (r + 1)) : P (r + 1) = P (r + 2) := by
    ext ⟨a, b⟩
    simp only [P, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · exact realizableInRounds_mono
    · intro h
      have hs := hfix_step r heq
      rcases h with h | ⟨u', v', hpp, hsub'⟩ | ⟨m, h₁, h₂⟩
      · exact h
      · exact Or.inr (Or.inl ⟨u', v', hpp, (hs u' v').1 hsub'⟩)
      · exact Or.inr (Or.inr ⟨m, (hs a m).1 h₁, (hs m b).1 h₂⟩)
  -- Since `|V × V| = |V|²`, strict growth cannot persist past round `|V|²`.
  have hclosed : P (Fintype.card V * Fintype.card V) =
      P (Fintype.card V * Fintype.card V + 1) := by
    by_contra hne
    have hstrict : ∀ j ≤ Fintype.card V * Fintype.card V, (P j).card < (P (j + 1)).card := by
      intro j hj
      apply Finset.card_lt_card
      refine Finset.ssubset_iff_subset_ne.2 ⟨hsub j, fun heq => hne ?_⟩
      have hprop : ∀ m, P (j + m) = P (j + m + 1) := by
        intro m
        induction m with
        | zero => simpa using heq
        | succ m ihm => exact hfix_propagate (j + m) ihm
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hj
      simpa only [hm] using hprop m
    have hcard_ge : ∀ j ≤ Fintype.card V * Fintype.card V + 1, j ≤ (P j).card := by
      intro j
      induction j with
      | zero =>
        intro _
        exact Nat.zero_le _
      | succ j ih =>
        intro hj
        have h1 := ih (by omega)
        have h2 := hstrict j (by omega)
        omega
    have hbig := hcard_ge (Fintype.card V * Fintype.card V + 1) le_rfl
    have hle : (P (Fintype.card V * Fintype.card V + 1)).card ≤
        Fintype.card V * Fintype.card V := by
      calc (P (Fintype.card V * Fintype.card V + 1)).card
          ≤ Fintype.card (V × V) := Finset.card_le_univ _
        _ = Fintype.card V * Fintype.card V := Fintype.card_prod V V
    omega
  -- By induction on `T`, every `RealTree` is realized at the fixed point `|V|²`.
  have hstep := hfix_step (Fintype.card V * Fintype.card V) hclosed
  have hbase : ∀ a b, (a = b ∨ stay a b) →
      RealizableInRounds stay pp (Fintype.card V * Fintype.card V) a b :=
    fun _ _ hab => realizableInRounds_zero_le _ hab
  have htree : ∀ {a b}, RealTree stay pp a b →
      RealizableInRounds stay pp (Fintype.card V * Fintype.card V) a b := by
    intro a b T'
    induction T' with
    | refl a => exact hbase a a (Or.inl rfl)
    | stay hs => exact hbase _ _ (Or.inr hs)
    | pushPop hpp _ ih => exact (hstep _ _).1 (Or.inr (Or.inl ⟨_, _, hpp, ih⟩))
    | trans _ _ ihl ihr => exact (hstep _ _).1 (Or.inr (Or.inr ⟨_, ihl, ihr⟩))
  exact htree T

/-! ### 2. Alternating logspace realizability game -/

/-- Phases of the alternating logspace realizability game for an `AuxPDA`. -/
private inductive CookGamePhase where
  | guessAcc
  | dispatch
  | guessU'
  | guessV'
  | checkPP
  | guessM
  | splitTrans
  | done (ans : Bool)
  deriving DecidableEq

private instance : Fintype CookGamePhase where
  elems := {.guessAcc, .dispatch, .guessU', .guessV', .checkPP, .guessM, .splitTrans,
    .done false, .done true}
  complete x := by cases x with | done b => cases b <;> simp | _ => simp

/-- Abstract state of the alternating logspace realizability game (`O(log n)` bits). -/
private structure CookGameState where
  n : ℕ
  r : ℕ
  u : ℕ
  v : ℕ
  acc1 : ℕ
  acc2 : ℕ
  bitsLeft : ℕ
  phase : CookGamePhase
  savedBit : Bool

noncomputable section

private enc_structure encCookGameState : CookGameState where
  n : encNat, r : encNat, u : encNat, v : encNat, acc1 : encNat, acc2 : encNat,
  bitsLeft : encNat, phase : (encFinite CookGamePhase), savedBit : encBool

end

attribute [local fun_prop] encCookGameState_mk_budget encCookGameState_n_budget
  encCookGameState_r_budget encCookGameState_u_budget encCookGameState_v_budget
  encCookGameState_acc1_budget encCookGameState_acc2_budget encCookGameState_bitsLeft_budget
  encCookGameState_phase_budget encCookGameState_savedBit_budget

section CookGame

variable {k : ℕ} {StackSym State : Type} [Fintype StackSym] [Fintype State]

private noncomputable abbrev cookS (_ : AuxPDA k Bool StackSym State) (c n : ℕ) : ℕ :=
  surfBound k (Fintype.card (Option State)) (Fintype.card StackSym) n (c * (Nat.log2 n + 1))

private noncomputable abbrev cookQueryIdx (_ : AuxPDA k Bool StackSym State) (c n u : ℕ) : ℕ :=
  surfQueryIdx (k := k) (StackSym := StackSym) (State' := Option State) n (c * (Nat.log2 n + 1)) u

private noncomputable abbrev cookAcceptSurf (_ : AuxPDA k Bool StackSym State) (c n u : ℕ) : Bool :=
  acceptSurfBool (k := k) (StackSym := StackSym) (State' := Option State)
    n (c * (Nat.log2 n + 1)) u

variable (M : AuxPDA k Bool StackSym State) (c : ℕ)

private abbrev cookStay (w : List Bool) (a b : Fin (cookS M c w.length)) : Prop :=
  staySurfBool M.withEmptyStackHalt w.length (c * (Nat.log2 w.length + 1)) a.val b.val
    (w.getD (cookQueryIdx M c w.length a.val) false) = true

private abbrev cookPushPop (w : List Bool) (a a' b' b : Fin (cookS M c w.length)) : Prop :=
  pushPopSurfBool M.withEmptyStackHalt w.length (c * (Nat.log2 w.length + 1))
    a.val a'.val b'.val b.val
    (w.getD (cookQueryIdx M c w.length a.val) false)
    (w.getD (cookQueryIdx M c w.length b'.val) false) = true

private noncomputable def cookQuery (st : CookGameState) : ℕ :=
  match st.phase with
  | .dispatch => cookQueryIdx M c st.n st.u
  | .checkPP => cookQueryIdx M c st.n st.acc2
  | _ => 0

private def cookHalted (st : CookGameState) : Bool :=
  match st.phase with
  | .done _ => true
  | _ => false

private def cookAccept (st : CookGameState) : Bool :=
  match st.phase with
  | .done true => true
  | _ => false

private def cookUniversal (st : CookGameState) : Bool :=
  match st.phase with
  | .splitTrans => true
  | _ => false

private noncomputable def cookNext : CookGameState × Option Bool × Bool → CookGameState
  | (st, r, ch) =>
    let bIn := r.getD false
    let s := c * (Nat.log2 st.n + 1)
    let S := cookS M c st.n
    let B := Nat.size S
    let M' := M.withEmptyStackHalt
    match st.phase with
    | .guessAcc =>
      if st.bitsLeft = 0 then
        if st.acc1 < S ∧ cookAcceptSurf M c st.n st.acc1 then
          { st with
            r := S * S
            u := startSurfID M' st.n s
            v := st.acc1
            acc1 := 0
            acc2 := 0
            bitsLeft := 0
            phase := .dispatch
            savedBit := false }
        else
          { st with phase := .done false }
      else
        { st with acc1 := 2 * st.acc1 + ch.toNat, bitsLeft := st.bitsLeft - 1 }
    | .dispatch =>
      if st.u = st.v ∨ staySurfBool M' st.n s st.u st.v bIn then
        { st with phase := .done true }
      else if st.r = 0 then
        { st with phase := .done false }
      else if !ch then
        { st with
          r := st.r - 1
          acc1 := 0
          acc2 := 0
          bitsLeft := B
          phase := .guessU'
          savedBit := bIn }
      else
        { st with
          r := st.r - 1
          acc1 := 0
          acc2 := 0
          bitsLeft := B
          phase := .guessM
          savedBit := false }
    | .guessU' =>
      if st.bitsLeft = 0 then
        { st with acc2 := 0, bitsLeft := B, phase := .guessV' }
      else
        { st with acc1 := 2 * st.acc1 + ch.toNat, bitsLeft := st.bitsLeft - 1 }
    | .guessV' =>
      if st.bitsLeft = 0 then
        { st with phase := .checkPP }
      else
        { st with acc2 := 2 * st.acc2 + ch.toNat, bitsLeft := st.bitsLeft - 1 }
    | .checkPP =>
      if st.acc1 < S ∧ st.acc2 < S ∧
          pushPopSurfBool M' st.n s st.u st.acc1 st.acc2 st.v st.savedBit bIn then
        { st with
          u := st.acc1
          v := st.acc2
          acc1 := 0
          acc2 := 0
          bitsLeft := 0
          phase := .dispatch
          savedBit := false }
      else
        { st with phase := .done false }
    | .guessM =>
      if st.bitsLeft = 0 then
        if st.acc1 < S then
          { st with phase := .splitTrans }
        else
          { st with phase := .done false }
      else
        { st with acc1 := 2 * st.acc1 + ch.toNat, bitsLeft := st.bitsLeft - 1 }
    | .splitTrans =>
      if !ch then
        { st with
          v := st.acc1
          acc1 := 0
          acc2 := 0
          bitsLeft := 0
          phase := .dispatch
          savedBit := false }
      else
        { st with
          u := st.acc1
          acc1 := 0
          acc2 := 0
          bitsLeft := 0
          phase := .dispatch
          savedBit := false }
    | .done ans => { st with phase := .done ans }

private noncomputable def cookStart (n : ℕ) : CookGameState where
  n := n
  r := 0
  u := 0
  v := 0
  acc1 := 0
  acc2 := 0
  bitsLeft := Nat.size (cookS M c n)
  phase := .guessAcc
  savedBit := false

private noncomputable def cookMachine : AlternatingQueryMachine CookGameState where
  init := cookStart M c 0
  query := cookQuery M c
  next := cookNext M c
  halted := cookHalted
  accept := cookAccept
  universal := cookUniversal

private theorem cookMachine_halted (st : CookGameState) :
    (cookMachine M c).halted st = cookHalted st := rfl

private theorem cookMachine_accept (st : CookGameState) :
    (cookMachine M c).accept st = cookAccept st := rfl

private theorem cookMachine_next (p : CookGameState × Option Bool × Bool) :
    (cookMachine M c).next p = cookNext M c p := rfl

private theorem cookMachine_step_of_halted {w : List Bool} {st : CookGameState} {ch : Bool}
    (hdone : cookHalted st = true) :
    (cookMachine M c).step w st ch = st := by
  simp [NondeterministicQueryMachine.step, cookMachine, hdone]

private theorem cookMachine_step_of_not_halted {w : List Bool} {st : CookGameState} {ch : Bool}
    (hlive : cookHalted st = false) :
    (cookMachine M c).step w st ch = cookNext M c (st, w[cookQuery M c st]?, ch) := by
  simp only [NondeterministicQueryMachine.step, NondeterministicQueryMachine.read,
    cookMachine, hlive, Bool.false_eq_true, ↓reduceIte]

private noncomputable def cookRank (st : CookGameState) : ℕ :=
  let S := cookS M c st.n
  let B := Nat.size S
  let C := 2 * B + 5
  match st.phase with
  | .done _ => 0
  | .dispatch => st.r * C + 1
  | .checkPP => st.r * C + 2
  | .splitTrans => st.r * C + 2
  | .guessV' => st.r * C + 3 + st.bitsLeft
  | .guessM => st.r * C + 3 + st.bitsLeft
  | .guessU' => st.r * C + B + 4 + st.bitsLeft
  | .guessAcc => (S * S) * C + 2 + st.bitsLeft

/-! ### 3. State invariant and halting rank -/

/-- Invariant bounding every reachable state of `cookMachine` on inputs of length `n`. -/
private structure CookInv (n : ℕ) (st : CookGameState) : Prop where
  /-- The stored input length matches `n`. -/
  n_eq : st.n = n
  /-- Remaining round budget is at most `S²`. -/
  rounds_le : st.r ≤ cookS M c n * cookS M c n
  /-- Source surface index lies in `Fin S`. -/
  u_lt : st.u < cookS M c n
  /-- Target surface index lies in `Fin S`. -/
  v_lt : st.v < cookS M c n
  /-- Remaining bits to guess are at most `Nat.size S`. -/
  bitsLeft_le : st.bitsLeft ≤ Nat.size (cookS M c n)
  /-- First accumulator fits in `Nat.size S` bits. -/
  acc1_lt : st.acc1 < 2 ^ Nat.size (cookS M c n)
  /-- Second accumulator fits in `Nat.size S` bits. -/
  acc2_lt : st.acc2 < 2 ^ Nat.size (cookS M c n)
  /-- In phases shifting bits into `acc1`, `acc1` fits in the already-shifted width. -/
  acc1_guess_lt : (st.phase = .guessAcc ∨ st.phase = .guessU' ∨ st.phase = .guessM) →
    st.acc1 < 2 ^ (Nat.size (cookS M c n) - st.bitsLeft)
  /-- In `.guessV'`, `acc2` fits in the already-shifted width. -/
  acc2_guess_lt : st.phase = .guessV' →
    st.acc2 < 2 ^ (Nat.size (cookS M c n) - st.bitsLeft)
  /-- In `.splitTrans`, the guessed midpoint `acc1` lies in `Fin S`. -/
  acc1_split_lt : st.phase = .splitTrans → st.acc1 < cookS M c n

private theorem cookInv_start (n : ℕ) : CookInv M c n (cookStart M c n) where
  n_eq := rfl
  rounds_le := Nat.zero_le _
  u_lt := surfBound_pos ..
  v_lt := surfBound_pos ..
  bitsLeft_le := le_rfl
  acc1_lt := Nat.two_pow_pos _
  acc2_lt := Nat.two_pow_pos _
  acc1_guess_lt _ := by simp only [cookStart, Nat.sub_self, pow_zero, Nat.one_pos]
  acc2_guess_lt h := by cases h
  acc1_split_lt h := by cases h

private theorem cookInv_mk_done {n : ℕ} {st : CookGameState}
    (hinv : CookInv M c n st) (ans : Bool) :
    CookInv M c n { st with phase := .done ans } ∧
    (cookHalted st = false →
      cookRank M c { st with phase := .done ans } < cookRank M c st) := by
  refine ⟨{
    n_eq := hinv.n_eq
    rounds_le := hinv.rounds_le
    u_lt := hinv.u_lt
    v_lt := hinv.v_lt
    bitsLeft_le := hinv.bitsLeft_le
    acc1_lt := hinv.acc1_lt
    acc2_lt := hinv.acc2_lt
    acc1_guess_lt := fun h => by rcases h with h | h | h <;> cases h
    acc2_guess_lt := fun h => by cases h
    acc1_split_lt := fun h => by cases h
  }, fun hlive => ?_⟩
  cases hp : st.phase <;> simp [cookHalted, cookRank, hp] at hlive ⊢

private theorem cookInv_mk_dispatch {n r' u' v' : ℕ}
    (hr' : r' ≤ cookS M c n * cookS M c n)
    (hu' : u' < cookS M c n) (hv' : v' < cookS M c n) :
    CookInv M c n
      { n, r := r', u := u', v := v', acc1 := 0, acc2 := 0, bitsLeft := 0,
        phase := .dispatch, savedBit := false } where
  n_eq := rfl
  rounds_le := hr'
  u_lt := hu'
  v_lt := hv'
  bitsLeft_le := Nat.zero_le _
  acc1_lt := Nat.two_pow_pos _
  acc2_lt := Nat.two_pow_pos _
  acc1_guess_lt h := by rcases h with h | h | h <;> cases h
  acc2_guess_lt h := by cases h
  acc1_split_lt h := by cases h

private theorem cookStep_shift_bound {B a bl : ℕ} (ch : Bool) (hbl_pos : 0 < bl) (hbl_le : bl ≤ B)
    (ha : a < 2 ^ (B - bl)) : 2 * a + ch.toNat < 2 ^ (B - (bl - 1)) := by
  have hsub : B - (bl - 1) = (B - bl) + 1 := by omega
  have hpow : 2 ^ (B - (bl - 1)) = 2 * 2 ^ (B - bl) := by
    rw [hsub, pow_succ']
  have hch : ch.toNat ≤ 1 := by cases ch <;> decide
  omega

private theorem cookInv_shift_acc1 {n : ℕ} {st : CookGameState}
    (hinv : CookInv M c n st)
    (hp : st.phase = .guessAcc ∨ st.phase = .guessU' ∨ st.phase = .guessM)
    (hbl0 : st.bitsLeft ≠ 0) (ch : Bool) :
    CookInv M c n { st with acc1 := 2 * st.acc1 + ch.toNat, bitsLeft := st.bitsLeft - 1 } ∧
    (cookHalted st = false →
      cookRank M c { st with acc1 := 2 * st.acc1 + ch.toNat, bitsLeft := st.bitsLeft - 1 } <
        cookRank M c st) := by
  have h1 := cookStep_shift_bound ch (by omega) hinv.bitsLeft_le (hinv.acc1_guess_lt hp)
  refine ⟨{
    n_eq := hinv.n_eq
    rounds_le := hinv.rounds_le
    u_lt := hinv.u_lt
    v_lt := hinv.v_lt
    bitsLeft_le := (Nat.sub_le _ _).trans hinv.bitsLeft_le
    acc1_lt := h1.trans_le (Nat.pow_le_pow_right two_pos (Nat.sub_le _ _))
    acc2_lt := hinv.acc2_lt
    acc1_guess_lt := fun _ => h1
    acc2_guess_lt := fun h => by rcases hp with h' | h' | h' <;> simp [h'] at h
    acc1_split_lt := fun h => by rcases hp with h' | h' | h' <;> simp [h'] at h
  }, fun _ => ?_⟩
  rcases hp with h | h | h
  · simp only [cookRank, h, hinv.n_eq]
    omega
  · simp only [cookRank, h, hinv.n_eq]
    omega
  · simp only [cookRank, h, hinv.n_eq]
    omega

private theorem cookInv_shift_acc2 {n : ℕ} {st : CookGameState}
    (hinv : CookInv M c n st) (hp : st.phase = .guessV') (hbl0 : st.bitsLeft ≠ 0) (ch : Bool) :
    CookInv M c n { st with acc2 := 2 * st.acc2 + ch.toNat, bitsLeft := st.bitsLeft - 1 } ∧
    (cookHalted st = false →
      cookRank M c { st with acc2 := 2 * st.acc2 + ch.toNat, bitsLeft := st.bitsLeft - 1 } <
        cookRank M c st) := by
  have h2 := cookStep_shift_bound ch (by omega) hinv.bitsLeft_le (hinv.acc2_guess_lt hp)
  refine ⟨{
    n_eq := hinv.n_eq
    rounds_le := hinv.rounds_le
    u_lt := hinv.u_lt
    v_lt := hinv.v_lt
    bitsLeft_le := (Nat.sub_le _ _).trans hinv.bitsLeft_le
    acc1_lt := hinv.acc1_lt
    acc2_lt := h2.trans_le (Nat.pow_le_pow_right two_pos (Nat.sub_le _ _))
    acc1_guess_lt := fun h => by rcases h with h | h | h <;> simp [hp] at h
    acc2_guess_lt := fun _ => h2
    acc1_split_lt := fun h => by simp [hp] at h
  }, fun _ => ?_⟩
  simp only [cookRank, hp, hinv.n_eq]
  omega

private theorem cookInv_dispatch_branch {n : ℕ} {st : CookGameState}
    (hinv : CookInv M c n st) (hp : st.phase = .dispatch) (hr0 : st.r ≠ 0)
    (ph : CookGamePhase) (sb : Bool) (hph : ph = .guessU' ∨ ph = .guessM) :
    CookInv M c n
      { n, r := st.r - 1, u := st.u, v := st.v, acc1 := 0, acc2 := 0,
        bitsLeft := Nat.size (cookS M c n), phase := ph, savedBit := sb } ∧
    (cookHalted st = false →
      cookRank M c
        { n, r := st.r - 1, u := st.u, v := st.v, acc1 := 0, acc2 := 0,
          bitsLeft := Nat.size (cookS M c n), phase := ph, savedBit := sb } <
        cookRank M c st) := by
  refine ⟨{
    n_eq := rfl
    rounds_le := (Nat.sub_le _ _).trans hinv.rounds_le
    u_lt := hinv.u_lt
    v_lt := hinv.v_lt
    bitsLeft_le := le_rfl
    acc1_lt := Nat.two_pow_pos _
    acc2_lt := Nat.two_pow_pos _
    acc1_guess_lt := fun _ => by simp
    acc2_guess_lt := fun h => by rcases hph with rfl | rfl <;> cases h
    acc1_split_lt := fun h => by rcases hph with rfl | rfl <;> cases h
  }, fun _ => ?_⟩
  set B := Nat.size (cookS M c n)
  have hr_eq : st.r = (st.r - 1) + 1 := by omega
  have hmul : ((st.r - 1) + 1) * (2 * B + 5) = (st.r - 1) * (2 * B + 5) + (2 * B + 5) := by ring
  dsimp only [B] at hmul
  rcases hph with rfl | rfl
  · simp only [cookRank, hp, hinv.n_eq]
    conv_rhs => rw [hr_eq]
    dsimp only [B]
    omega
  · simp only [cookRank, hp, hinv.n_eq]
    conv_rhs => rw [hr_eq]
    dsimp only [B]
    omega

private theorem cookStep_preserves {w : List Bool} {st : CookGameState}
    (hinv : CookInv M c w.length st) (ch : Bool) :
    CookInv M c w.length ((cookMachine M c).step w st ch) ∧
    (cookHalted st = false →
      cookRank M c ((cookMachine M c).step w st ch) < cookRank M c st) := by
  have hn := hinv.n_eq
  by_cases hdone : cookHalted st = true
  · rw [cookMachine_step_of_halted M c hdone]
    refine ⟨hinv, fun h => ?_⟩
    rw [hdone] at h
    cases h
  · have hlive : cookHalted st = false := Bool.eq_false_iff.2 hdone
    rw [cookMachine_step_of_not_halted M c hlive]
    dsimp only [cookNext]
    -- Dispatch by game phase; each live transition either halts or drops `cookRank`.
    cases hp : st.phase with
    | done _ => simp [cookHalted, hp] at hlive
    | dispatch =>
      rw [hn]
      dsimp only
      by_cases hstay : st.u = st.v ∨
          staySurfBool M.withEmptyStackHalt w.length (c * (Nat.log2 w.length + 1)) st.u st.v
            (w[cookQuery M c st]?.getD false) = true
      · simp only [hstay, ↓reduceIte]
        simpa [hn] using cookInv_mk_done M c hinv true
      · simp only [hstay, ↓reduceIte]
        by_cases hr0 : st.r = 0
        · simp only [hr0, ↓reduceIte]
          simpa [hn, hr0] using cookInv_mk_done M c hinv false
        · simp only [hr0, ↓reduceIte]
          cases ch
          · simpa only [Bool.not_false, ↓reduceIte] using
              cookInv_dispatch_branch M c hinv hp hr0 .guessU' _ (Or.inl rfl)
          · simpa only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] using
              cookInv_dispatch_branch M c hinv hp hr0 .guessM false (Or.inr rfl)
    | guessAcc =>
      rw [hn]
      dsimp only
      by_cases hbl0 : st.bitsLeft = 0
      · simp only [hbl0, ↓reduceIte]
        by_cases hcond : st.acc1 < cookS M c w.length ∧
            cookAcceptSurf M c w.length st.acc1 = true
        · simp only [hcond, and_self, ↓reduceIte]
          refine ⟨cookInv_mk_dispatch M c le_rfl (startSurfID_lt _ _ _) hcond.1, fun _ => ?_⟩
          simp only [cookRank, hp, hbl0, hn]
          omega
        · simp only [hcond, ↓reduceIte]
          simpa [hn, hbl0] using cookInv_mk_done M c hinv false
      · simpa only [hbl0, ↓reduceIte, hn, hp] using
          cookInv_shift_acc1 M c hinv (Or.inl hp) hbl0 ch
    | guessU' =>
      rw [hn]
      dsimp only
      by_cases hbl0 : st.bitsLeft = 0
      · simp only [hbl0, ↓reduceIte]
        refine ⟨⟨rfl, hinv.rounds_le, hinv.u_lt, hinv.v_lt, le_rfl, hinv.acc1_lt,
          Nat.two_pow_pos _, (fun h => by rcases h with h | h | h <;> cases h),
          (fun _ => by simp), (fun h => by cases h)⟩, fun _ => ?_⟩
        simp only [cookRank, hp, hbl0, hn]
        omega
      · simpa only [hbl0, ↓reduceIte, hn, hp] using
          cookInv_shift_acc1 M c hinv (Or.inr (Or.inl hp)) hbl0 ch
    | guessV' =>
      rw [hn]
      dsimp only
      by_cases hbl0 : st.bitsLeft = 0
      · simp only [hbl0, ↓reduceIte]
        refine ⟨⟨rfl, hinv.rounds_le, hinv.u_lt, hinv.v_lt, Nat.zero_le _, hinv.acc1_lt,
          hinv.acc2_lt, (fun h => by rcases h with h | h | h <;> cases h),
          (fun h => by cases h), (fun h => by cases h)⟩, fun _ => ?_⟩
        simp only [cookRank, hp, hbl0, hn]
        omega
      · simpa only [hbl0, ↓reduceIte, hn, hp] using cookInv_shift_acc2 M c hinv hp hbl0 ch
    | guessM =>
      rw [hn]
      dsimp only
      by_cases hbl0 : st.bitsLeft = 0
      · simp only [hbl0, ↓reduceIte]
        by_cases hlt : st.acc1 < cookS M c w.length
        · simp only [hlt, ↓reduceIte]
          refine ⟨⟨rfl, hinv.rounds_le, hinv.u_lt, hinv.v_lt, Nat.zero_le _, hinv.acc1_lt,
            hinv.acc2_lt, (fun h => by rcases h with h | h | h <;> cases h),
            (fun h => by cases h), (fun _ => hlt)⟩, fun _ => ?_⟩
          simp only [cookRank, hp, hbl0, hn]
          omega
        · simp only [hlt, ↓reduceIte]
          simpa [hn, hbl0] using cookInv_mk_done M c hinv false
      · simpa only [hbl0, ↓reduceIte, hn, hp] using
          cookInv_shift_acc1 M c hinv (Or.inr (Or.inr hp)) hbl0 ch
    | checkPP =>
      rw [hn]
      dsimp only
      by_cases hcond : st.acc1 < cookS M c w.length ∧
          st.acc2 < cookS M c w.length ∧
          pushPopSurfBool M.withEmptyStackHalt w.length (c * (Nat.log2 w.length + 1))
            st.u st.acc1 st.acc2 st.v st.savedBit
            (w[cookQuery M c st]?.getD false) = true
      · obtain ⟨ha1, ha2, hpp⟩ := hcond
        simp only [ha1, ha2, hpp, and_self, ↓reduceIte]
        refine ⟨cookInv_mk_dispatch M c hinv.rounds_le ha1 ha2, fun _ => ?_⟩
        simp only [cookRank, hp, hn]
        omega
      · simp only [hcond, ↓reduceIte]
        simpa [hn] using cookInv_mk_done M c hinv false
    | splitTrans =>
      rw [hn]
      dsimp only
      have hm := hinv.acc1_split_lt hp
      cases ch
      · simp only [Bool.not_false, ↓reduceIte]
        refine ⟨cookInv_mk_dispatch M c hinv.rounds_le hinv.u_lt hm, fun _ => ?_⟩
        simp only [cookRank, hp, hn]
        omega
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        refine ⟨cookInv_mk_dispatch M c hinv.rounds_le hm hinv.v_lt, fun _ => ?_⟩
        simp only [cookRank, hp, hn]
        omega

private theorem cookReplay_inv_and_rank {w : List Bool} (choices : List Bool) (st : CookGameState)
    (hinv : CookInv M c w.length st) :
    CookInv M c w.length ((cookMachine M c).replay w choices st) ∧
    (cookRank M c st ≤ choices.length →
      cookHalted ((cookMachine M c).replay w choices st) = true) := by
  induction choices generalizing st with
  | nil =>
    refine ⟨hinv, fun h0 => ?_⟩
    cases hp : st.phase <;> simp [cookRank, cookHalted, hp] at h0 ⊢
  | cons ch rest ih =>
    obtain ⟨hstep_inv, hstep_rank⟩ := cookStep_preserves M c hinv ch
    obtain ⟨hinv', hhalt'⟩ := ih _ hstep_inv
    refine ⟨hinv', fun hle => ?_⟩
    cases hhh : cookHalted st with
    | true =>
      rw [NondeterministicQueryMachine.replay_of_halted _ _ hhh]
      exact hhh
    | false =>
      have hdec := hstep_rank hhh
      simp only [List.length_cons] at hle
      exact hhalt' (by omega)

/-! ### 4. Acceptance equivalence between `cookMachine` and `RealizableInRounds` -/

/-- Any natural number `< S` is represented by a bit word of length `Nat.size S`. -/
private theorem exists_binaryWord_of_lt {S x : ℕ} (hx : x < S) :
    ∃ bs : List Bool, bs.length = Nat.size S ∧
      bs.foldl (fun v b => 2 * v + b.toNat) 0 = x :=
  ⟨Cslib.BitString.binaryWord (Nat.size S) x,
    Cslib.BitString.length_binaryWord (lt_trans hx (Nat.lt_size_self S)),
    Cslib.BitString.binaryValue_binaryWord _ _⟩

/-- Exact existential bit-guessing equivalence for any phase that shifts `bl` bits into a field. -/
private theorem acceptsFrom_guessLoop {w : List Bool}
    (mk : ℕ → ℕ → CookGameState)
    (hlive : ∀ acc bl, (cookMachine M c).halted (mk acc bl) = false)
    (hex : ∀ acc bl, (cookMachine M c).universal (mk acc bl) = false)
    (hstep : ∀ acc bl (ch : Bool),
      (cookMachine M c).step w (mk acc (bl + 1)) ch = mk (2 * acc + ch.toNat) bl) :
    ∀ bl acc,
      (cookMachine M c).AcceptsFrom w (mk acc bl) ↔
        ∃ bs : List Bool, bs.length = bl ∧
          (cookMachine M c).AcceptsFrom w (mk (bs.foldl (fun v b => 2 * v + b.toNat) acc) 0) := by
  intro bl
  induction bl with
  | zero =>
    intro acc
    refine ⟨fun h => ⟨[], rfl, h⟩, fun ⟨bs, hlen, h⟩ => ?_⟩
    obtain rfl : bs = [] := List.length_eq_zero_iff.mp hlen
    exact h
  | succ bl ih =>
    intro acc
    rw [AlternatingQueryMachine.acceptsFrom_iff, hlive, hex]
    simp only [Bool.false_eq_true, ↓reduceIte, hstep]
    constructor
    · rintro ⟨ch, hch⟩
      obtain ⟨bs, hlen, hacc⟩ := (ih _).1 hch
      exact ⟨ch :: bs, by simp [hlen], hacc⟩
    · rintro ⟨bs, hlen, hacc⟩
      cases bs with
      | nil => simp at hlen
      | cons ch rest =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
        exact ⟨ch, (ih _).2 ⟨rest, hlen, hacc⟩⟩

private theorem acceptsFrom_cookMachine_done {w : List Bool}
    (n r' u' v' a1 a2 bl : ℕ) (ans sb : Bool) :
    (cookMachine M c).AcceptsFrom w ⟨n, r', u', v', a1, a2, bl, .done ans, sb⟩ ↔ ans = true := by
  rw [AlternatingQueryMachine.acceptsFrom_iff]
  cases ans <;> simp [cookMachine_halted, cookMachine_accept, cookHalted, cookAccept]

private theorem acceptsFrom_cookMachine_existential {w : List Bool} {st : CookGameState}
    (hlive : cookHalted st = false) (hex : cookUniversal st = false) :
    (cookMachine M c).AcceptsFrom w st ↔
      ∃ ch, (cookMachine M c).AcceptsFrom w (cookNext M c (st, w[cookQuery M c st]?, ch)) := by
  rw [AlternatingQueryMachine.acceptsFrom_iff]
  simp [cookMachine, hlive, hex, NondeterministicQueryMachine.step,
    NondeterministicQueryMachine.read]

private theorem acceptsFrom_cookMachine_universal {w : List Bool} {st : CookGameState}
    (hlive : cookHalted st = false) (huniv : cookUniversal st = true) :
    (cookMachine M c).AcceptsFrom w st ↔
      ∀ ch, (cookMachine M c).AcceptsFrom w (cookNext M c (st, w[cookQuery M c st]?, ch)) := by
  rw [AlternatingQueryMachine.acceptsFrom_iff]
  simp [cookMachine, hlive, huniv, NondeterministicQueryMachine.step,
    NondeterministicQueryMachine.read]

/-- Sub-automaton specification for the `.guessU' → .guessV' → .checkPP` branch of `cookMachine`. -/
private theorem acceptsFrom_cookMachine_pushPop {w : List Bool} {r : ℕ}
    {P : Fin (cookS M c w.length) → Fin (cookS M c w.length) → Prop}
    (hdisp : ∀ a b, (cookMachine M c).AcceptsFrom w
      ⟨w.length, r, a.val, b.val, 0, 0, 0, .dispatch, false⟩ ↔ P a b)
    (u v : Fin (cookS M c w.length)) :
    (cookMachine M c).AcceptsFrom w
      ⟨w.length, r, u.val, v.val, 0, 0, Nat.size (cookS M c w.length), .guessU',
        w.getD (cookQueryIdx M c w.length u.val) false⟩ ↔
      ∃ u' v' : Fin (cookS M c w.length), cookPushPop M c w u u' v' v ∧ P u' v' := by
  let S := cookS M c w.length
  let b1 := w.getD (cookQueryIdx M c w.length u.val) false
  have hgetD (q : ℕ) : w[q]?.getD false = w.getD q false := (List.getD_eq_getElem?_getD ..).symm
  -- Step 1: guess the `Nat.size S` bits of `u'`.
  rw [acceptsFrom_guessLoop M c (w := w)
    (fun acc bl => ⟨w.length, r, u.val, v.val, acc, 0, bl, .guessU', b1⟩)
    (fun _ _ => rfl) (fun _ _ => rfl)
    (fun acc bl ch => by
      simp [NondeterministicQueryMachine.step, cookMachine_halted, cookMachine_next,
        cookHalted, cookNext])
    (Nat.size S) 0]
  -- Step 2: transition from `.guessU'` to `.guessV'` and guess the bits of `v'`.
  have hgv (a1 : ℕ) :
      (cookMachine M c).AcceptsFrom w ⟨w.length, r, u.val, v.val, a1, 0, 0, .guessU', b1⟩ ↔
        ∃ bs2 : List Bool, bs2.length = Nat.size S ∧
          (cookMachine M c).AcceptsFrom w
            ⟨w.length, r, u.val, v.val, a1, bs2.foldl (fun v b => 2 * v + b.toNat) 0, 0,
              .guessV', b1⟩ := by
    rw [acceptsFrom_cookMachine_existential M c rfl rfl]
    simp only [cookNext, ↓reduceIte, exists_const]
    exact acceptsFrom_guessLoop M c (w := w)
      (fun acc bl => ⟨w.length, r, u.val, v.val, a1, acc, bl, .guessV', b1⟩)
      (fun _ _ => rfl) (fun _ _ => rfl)
      (fun acc bl ch => by
        simp [NondeterministicQueryMachine.step, cookMachine_halted, cookMachine_next,
          cookHalted, cookNext])
      (Nat.size S) 0
  -- Step 3: enter `.checkPP`, verify `pushPopSurfBool`, and return to `.dispatch`.
  have hchk (a1 a2 : ℕ) :
      (cookMachine M c).AcceptsFrom w ⟨w.length, r, u.val, v.val, a1, a2, 0, .guessV', b1⟩ ↔
        ∃ (h1 : a1 < S) (h2 : a2 < S),
          cookPushPop M c w u ⟨a1, h1⟩ ⟨a2, h2⟩ v ∧ P ⟨a1, h1⟩ ⟨a2, h2⟩ := by
    rw [acceptsFrom_cookMachine_existential M c rfl rfl]
    simp only [cookNext, ↓reduceIte, exists_const]
    rw [acceptsFrom_cookMachine_existential M c rfl rfl]
    simp only [cookQuery, cookNext, hgetD, exists_const]
    by_cases hc : a1 < cookS M c w.length ∧ a2 < cookS M c w.length ∧
        pushPopSurfBool M.withEmptyStackHalt w.length (c * (Nat.log2 w.length + 1))
          u.val a1 a2 v.val b1 (w.getD (cookQueryIdx M c w.length a2) false) = true
    · obtain ⟨h1, h2, hpp⟩ := hc
      simp only [h1, h2, hpp, and_self, ↓reduceIte]
      rw [hdisp ⟨a1, h1⟩ ⟨a2, h2⟩]
      exact ⟨fun h => ⟨h1, h2, hpp, h⟩, fun ⟨_, _, _, h⟩ => h⟩
    · simp only [hc, ↓reduceIte, acceptsFrom_cookMachine_done]
      exact ⟨(fun h => by cases h), fun ⟨h1, h2, hpp', _⟩ => False.elim (hc ⟨h1, h2, hpp'⟩)⟩
  constructor
  · rintro ⟨bs1, -, h1⟩
    obtain ⟨bs2, -, h2⟩ := (hgv _).1 h1
    obtain ⟨hu', hv', hpp', hsub⟩ := (hchk _ _).1 h2
    exact ⟨⟨Cslib.BitString.binaryValue bs1, hu'⟩, ⟨Cslib.BitString.binaryValue bs2, hv'⟩,
      hpp', hsub⟩
  · rintro ⟨u', v', hpp', hsub⟩
    obtain ⟨bs1, hl1, hf1⟩ := exists_binaryWord_of_lt u'.isLt
    obtain ⟨bs2, hl2, hf2⟩ := exists_binaryWord_of_lt v'.isLt
    refine ⟨bs1, hl1, (hgv _).2 ⟨bs2, hl2, (hchk _ _).2 ?_⟩⟩
    exact ⟨hf1 ▸ u'.isLt, hf2 ▸ v'.isLt, by simpa only [hf1, hf2] using hpp',
      by simpa only [hf1, hf2] using hsub⟩

/-- Sub-automaton specification for the `.guessM → .splitTrans` branch of `cookMachine`. -/
private theorem acceptsFrom_cookMachine_trans {w : List Bool} {r : ℕ}
    {P : Fin (cookS M c w.length) → Fin (cookS M c w.length) → Prop}
    (hdisp : ∀ a b, (cookMachine M c).AcceptsFrom w
      ⟨w.length, r, a.val, b.val, 0, 0, 0, .dispatch, false⟩ ↔ P a b)
    (u v : Fin (cookS M c w.length)) :
    (cookMachine M c).AcceptsFrom w
      ⟨w.length, r, u.val, v.val, 0, 0, Nat.size (cookS M c w.length), .guessM, false⟩ ↔
      ∃ m : Fin (cookS M c w.length), P u m ∧ P m v := by
  let S := cookS M c w.length
  rw [acceptsFrom_guessLoop M c (w := w)
    (fun acc bl => ⟨w.length, r, u.val, v.val, acc, 0, bl, .guessM, false⟩)
    (fun _ _ => rfl) (fun _ _ => rfl)
    (fun acc bl ch => by
      simp [NondeterministicQueryMachine.step, cookMachine_halted, cookMachine_next,
        cookHalted, cookNext])
    (Nat.size S) 0]
  have hsp (a1 : ℕ) :
      (cookMachine M c).AcceptsFrom w ⟨w.length, r, u.val, v.val, a1, 0, 0, .guessM, false⟩ ↔
        ∃ h1 : a1 < S, P u ⟨a1, h1⟩ ∧ P ⟨a1, h1⟩ v := by
    rw [acceptsFrom_cookMachine_existential M c rfl rfl]
    simp only [cookNext, ↓reduceIte, exists_const]
    by_cases h1 : a1 < cookS M c w.length
    · simp only [h1, ↓reduceIte]
      rw [acceptsFrom_cookMachine_universal M c rfl rfl]
      simp only [cookNext, Bool.forall_bool, Bool.not_false, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte]
      rw [hdisp u ⟨a1, h1⟩, hdisp ⟨a1, h1⟩ v]
      exact ⟨fun h => ⟨h1, h⟩, fun ⟨_, h⟩ => h⟩
    · simp only [h1, ↓reduceIte, acceptsFrom_cookMachine_done]
      exact ⟨(fun h => by cases h), fun ⟨h1', _⟩ => False.elim (h1 h1')⟩
  constructor
  · rintro ⟨bs, -, h1⟩
    obtain ⟨hm, hl, hr'⟩ := (hsp _).1 h1
    exact ⟨⟨Cslib.BitString.binaryValue bs, hm⟩, hl, hr'⟩
  · rintro ⟨m, hl, hr'⟩
    obtain ⟨bs, hlen, hfb⟩ := exists_binaryWord_of_lt m.isLt
    exact ⟨bs, hlen, (hsp _).2 ⟨hfb ▸ m.isLt, by simpa only [hfb] using hl,
      by simpa only [hfb] using hr'⟩⟩

private theorem acceptsFrom_cookMachine_dispatch_iff {w : List Bool} (r : ℕ)
    (u v : Fin (cookS M c w.length)) :
    (cookMachine M c).AcceptsFrom w
      ⟨w.length, r, u.val, v.val, 0, 0, 0, .dispatch, false⟩ ↔
      RealizableInRounds (cookStay M c w) (cookPushPop M c w) r u v := by
  have hgetD (q : ℕ) : w[q]?.getD false = w.getD q false := (List.getD_eq_getElem?_getD ..).symm
  have hdisp_base (r' : ℕ) (a b : Fin (cookS M c w.length))
      (hbase : a.val = b.val ∨ cookStay M c w a b) :
      (cookMachine M c).AcceptsFrom w ⟨w.length, r', a.val, b.val, 0, 0, 0, .dispatch, false⟩ := by
    rw [acceptsFrom_cookMachine_existential M c rfl rfl]
    simp only [cookQuery, cookNext, hgetD, hbase, ↓reduceIte, exists_const,
      acceptsFrom_cookMachine_done]
  induction r generalizing u v with
  | zero =>
    by_cases hbase : u.val = v.val ∨ cookStay M c w u v
    · exact ⟨fun _ => hbase.imp Fin.ext id, fun _ => hdisp_base 0 u v hbase⟩
    · rw [acceptsFrom_cookMachine_existential M c rfl rfl]
      simp only [cookQuery, cookNext, hgetD, hbase, ↓reduceIte, exists_const,
        acceptsFrom_cookMachine_done, Bool.false_eq_true, false_iff, RealizableInRounds]
      rintro (rfl | hs)
      · exact hbase (Or.inl rfl)
      · exact hbase (Or.inr hs)
  | succ r ih =>
    by_cases hbase : u.val = v.val ∨ cookStay M c w u v
    · exact ⟨fun _ => realizableInRounds_zero_le (r + 1) (hbase.imp Fin.ext id),
        fun _ => hdisp_base (r + 1) u v hbase⟩
    · rw [acceptsFrom_cookMachine_existential M c rfl rfl]
      simp only [cookQuery, cookNext, hgetD, hbase, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero,
        and_false, Nat.add_sub_cancel, Bool.exists_bool, Bool.not_false, Bool.not_true,
        Bool.false_eq_true]
      -- Existential choice splits into the `.guessU'` (push-pop) and `.guessM` (trans) branches.
      rw [acceptsFrom_cookMachine_pushPop M c ih u v, acceptsFrom_cookMachine_trans M c ih u v]
      constructor
      · rintro (h | h)
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
      · rintro (hprev | hpp' | htr')
        · exact Or.inr ⟨u, realizableInRounds_zero_le r (Or.inl rfl), hprev⟩
        · exact Or.inl hpp'
        · exact Or.inr htr'

private theorem acceptsFrom_cookMachine_iff {w : List Bool}
    (hs : M.RunsInSpace w (c * (Nat.log2 w.length + 1))) :
    M.Accepts w ↔ (cookMachine M c).AcceptsFrom w (cookStart M c w.length) := by
  set S := cookS M c w.length
  set M' := M.withEmptyStackHalt
  set s := c * (Nat.log2 w.length + 1)
  have hrt := auxPDA_accepts_iff_exists_packedRealTree M w hs
  dsimp only at hrt
  rw [hrt]
  -- Guess the target accepting surface configuration in `.guessAcc`.
  have hga := acceptsFrom_guessLoop M c (w := w)
    (fun acc bl => ⟨w.length, 0, 0, 0, acc, 0, bl, .guessAcc, false⟩)
    (fun _ _ => rfl) (fun _ _ => rfl)
    (fun acc bl ch => by
      simp [NondeterministicQueryMachine.step, cookMachine, cookHalted, cookNext])
    (Nat.size S) 0
  have hchk (a1 : ℕ) :
      (cookMachine M c).AcceptsFrom w ⟨w.length, 0, 0, 0, a1, 0, 0, .guessAcc, false⟩ ↔
        ∃ h1 : a1 < S, cookAcceptSurf M c w.length a1 = true ∧
          Nonempty (RealTree (cookStay M c w) (cookPushPop M c w)
            (⟨startSurfID M' w.length s, startSurfID_lt M' w.length s⟩ : Fin S)
            (⟨a1, h1⟩ : Fin S)) := by
    rw [acceptsFrom_cookMachine_existential M c rfl rfl]
    simp only [cookNext, ↓reduceIte, exists_const]
    by_cases hc : a1 < cookS M c w.length ∧ cookAcceptSurf M c w.length a1 = true
    · obtain ⟨h1, hacc⟩ := hc
      split_ifs with hif
      · rw [acceptsFrom_cookMachine_dispatch_iff M c (S * S)
          ⟨startSurfID M' w.length s, startSurfID_lt M' w.length s⟩ ⟨a1, h1⟩]
        have hcard : Fintype.card (Fin S) * Fintype.card (Fin S) = S * S := by simp
        rw [← hcard, ← nonempty_realTree_iff_realizableInRounds]
        exact ⟨fun h => ⟨h1, hacc, h⟩, fun ⟨_, _, h⟩ => h⟩
      · exact absurd ⟨h1, hacc⟩ hif
    · simp only [hc, ↓reduceIte, acceptsFrom_cookMachine_done]
      exact ⟨(fun h => by cases h), fun ⟨h1, hacc, _⟩ => False.elim (hc ⟨h1, hacc⟩)⟩
  change _ ↔ (cookMachine M c).AcceptsFrom w
    ⟨w.length, 0, 0, 0, 0, 0, Nat.size S, .guessAcc, false⟩
  rw [hga]
  constructor
  · rintro ⟨v, hacc, hT⟩
    obtain ⟨bs, hlen, hfb⟩ := exists_binaryWord_of_lt v.isLt
    refine ⟨bs, hlen, (hchk _).2 ⟨hfb ▸ v.isLt, by simpa only [hfb] using hacc, ?_⟩⟩
    simpa only [hfb] using hT
  · rintro ⟨bs, -, h1⟩
    obtain ⟨hv, hacc, hT⟩ := (hchk _).1 h1
    exact ⟨⟨Cslib.BitString.binaryValue bs, hv⟩, hacc, hT⟩

/-! ### 5. Logspace computability of `cookMachine` components -/

private theorem cookQuery_inSpace :
    ComputableInSpaceWithOutput (cookMachine M c).query encCookGameState encNat
      fun st => (encCookGameState st).length := by
  have hid := budget_id (enc := encCookGameState) (.refl _)
  have hn := encCookGameState_n_budget hid
  have := surfQueryIdx_inSpace (k := k) (StackSym := StackSym) (State' := Option State) c hn
    (encCookGameState_u_budget hid)
  have := surfQueryIdx_inSpace (k := k) (StackSym := StackSym) (State' := Option State) c hn
    (encCookGameState_acc2_budget hid)
  clear hid hn
  refine (ComputableInSpaceWithOutput.finite_cases (input := encCookGameState)
    (tag := fun st : CookGameState => st.phase) (by space)
    (branch := fun ph st => cookQuery M c { st with phase := ph }) fun ph => ?_).of_enc_eq
      fun _ => rfl
  cases ph <;> dsimp only [cookQuery, cookQueryIdx] <;> space

private theorem cookHalted_inSpace :
    ComputableInSpaceWithOutput (cookMachine M c).halted encCookGameState encBool
      fun st => (encCookGameState st).length := by
  have hph := encCookGameState_phase_budget (budget_id (enc := encCookGameState) (.refl _))
  exact (budget_finite (encC := encBool) (fun p : CookGamePhase => match p with
    | .done _ => true | _ => false) hph).of_enc_eq fun _ => rfl

private theorem cookAccept_inSpace :
    ComputableInSpaceWithOutput (cookMachine M c).accept encCookGameState encBool
      fun st => (encCookGameState st).length := by
  have hph := encCookGameState_phase_budget (budget_id (enc := encCookGameState) (.refl _))
  exact (budget_finite (encC := encBool) (fun p : CookGamePhase => match p with
    | .done true => true | _ => false) hph).of_enc_eq fun _ => rfl

private theorem cookUniversal_inSpace :
    ComputableInSpaceWithOutput (cookMachine M c).universal encCookGameState encBool
      fun st => (encCookGameState st).length := by
  have hph := encCookGameState_phase_budget (budget_id (enc := encCookGameState) (.refl _))
  exact (budget_finite (encC := encBool) (fun p : CookGamePhase => match p with
    | .splitTrans => true | _ => false) hph).of_enc_eq fun _ => rfl

private theorem cookNext_inSpace :
    ComputableInSpaceWithOutput (cookMachine M c).next
      (encProd encCookGameState NondeterministicQueryMachine.encReadChoice) encCookGameState
      fun p => (encProd encCookGameState NondeterministicQueryMachine.encReadChoice p).length := by
  let E := encProd encCookGameState NondeterministicQueryMachine.encReadChoice
  have hst :=
    ComputableInSpaceWithOutput.fst encCookGameState NondeterministicQueryMachine.encReadChoice
  have hn := encCookGameState_n_budget hst
  have hu := encCookGameState_u_budget hst
  have hv := encCookGameState_v_budget hst
  have ha1 := encCookGameState_acc1_budget hst
  have ha2 := encCookGameState_acc2_budget hst
  have := surfBound_inSpace k (Fintype.card (Option State)) (Fintype.card StackSym) c hn
  have := startSurfID_inSpace M.withEmptyStackHalt c hn
  have := acceptSurfBool_inSpace (k := k) (StackSym := StackSym) (State' := Option State) c hn ha1
  have hbIn : ComputableInSpaceWithOutput (fun ⟨_, r, _⟩ => r.getD false)
      E encBool fun p => (E p).length := by space
  have hstay : ComputableInSpaceWithOutput (fun ⟨st, r, _⟩ =>
      staySurfBool M.withEmptyStackHalt st.n (c * (Nat.log2 st.n + 1))
        st.u st.v (r.getD false)) E encBool fun p => (E p).length :=
    (budget_ite hbIn (staySurfBool_inSpace M.withEmptyStackHalt c true hn hu hv)
      (staySurfBool_inSpace M.withEmptyStackHalt c false hn hu hv)).of_enc_eq fun ⟨_, r, _⟩ => by
        cases r with
        | none => rfl
        | some b => cases b <;> rfl
  have hpp : ComputableInSpaceWithOutput (fun ⟨st, r, _⟩ =>
      pushPopSurfBool M.withEmptyStackHalt st.n (c * (Nat.log2 st.n + 1))
        st.u st.acc1 st.acc2 st.v st.savedBit (r.getD false))
      E encBool fun p => (E p).length :=
    (budget_ite
      (by space : ComputableInSpaceWithOutput (fun p : CookGameState × Option Bool × Bool =>
        p.1.savedBit) E encBool fun p => (E p).length)
      (budget_ite hbIn (pushPopSurfBool_inSpace M.withEmptyStackHalt c true true hn hu ha1 ha2 hv)
        (pushPopSurfBool_inSpace M.withEmptyStackHalt c true false hn hu ha1 ha2 hv))
      (budget_ite hbIn (pushPopSurfBool_inSpace M.withEmptyStackHalt c false true hn hu ha1 ha2 hv)
        (pushPopSurfBool_inSpace M.withEmptyStackHalt c false false hn hu ha1 ha2 hv))).of_enc_eq
      fun ⟨st, r, _⟩ => by
        dsimp only
        cases st.savedBit <;> cases r with
        | none => rfl
        | some b => cases b <;> rfl
  clear hst hn hu hv ha1 ha2 hbIn
  refine (ComputableInSpaceWithOutput.finite_cases (input := E)
    (tag := fun p : CookGameState × Option Bool × Bool => p.1.phase) (by space)
    (branch := fun ph p => cookNext M c ({ p.1 with phase := ph }, p.2))
    fun ph => ?_).of_enc_eq fun _ => rfl
  cases ph <;> dsimp only [cookNext, cookS, cookAcceptSurf] <;> space

private theorem cookStart_inSpace {α : Type} (enc : α ↪ List Bool) :
    ComputableInSpaceWithOutput (fun a => cookStart M c (enc a).length)
      enc encCookGameState (fun a => Nat.log2 (enc a).length + 1) := by
  have hn := inputLength_inSpace enc
  have := surfBound_inSpace k (Fintype.card (Option State)) (Fintype.card StackSym) c hn
  space [cookStart, cookS]

end CookGame

/-! ### 6. Main upper bound: `AuxPDA` logspace recognizers lie in `AL` -/

/-- **Every logarithmic-space `AuxPDA` recognizer lies in `AL`** (even without a halting
assumption on non-accepting branches): `S²`-round finite realizability closure on the `poly(n)`
packed surface configurations is played by an `O(log n)`-bit `AlternatingQueryMachine`. -/
theorem mem_AL_of_auxPDA_recognizesInSpace {α : Type} {enc : α ↪ List Bool}
    {k : ℕ} {StackSym State : Type} [Finite StackSym] [Finite State]
    {M : AuxPDA k Bool StackSym State} {A : Set α} {c : ℕ}
    (h : M.RecognizesInSpace enc A fun a => c * (Nat.log2 (enc a).length + 1)) :
    A ∈ AL enc := by
  classical
  let := Fintype.ofFinite StackSym
  let := Fintype.ofFinite State
  obtain ⟨K, hK⟩ := size_poly_le_mul_log
    (polynomiallyBounded_surfBound k (Fintype.card (Option State)) (Fintype.card StackSym) c)
  -- Every reachable `CookGameState` has `O(log n)` encoded bit length.
  have hsize : ∃ C, ∀ a (choices : List Bool),
      (encCookGameState ((cookMachine M c).replay (enc a) choices
        (cookStart M c (enc a).length))).length ≤
        C * (Nat.log2 (enc a).length + 1) := by
    obtain ⟨cPh, hcPh⟩ : ∃ cPh, ∀ p : CookGamePhase, (encFinite CookGamePhase p).length ≤ cPh :=
      ⟨Finset.univ.sup fun p => (encFinite CookGamePhase p).length,
        fun p => Finset.le_sup (f := fun p => (encFinite CookGamePhase p).length)
          (Finset.mem_univ p)⟩
    refine ⟨100 * (K + 2) + 4 * cPh + 64, fun a choices => ?_⟩
    obtain ⟨hinv, -⟩ := cookReplay_inv_and_rank M c choices _ (cookInv_start M c (enc a).length)
    set st := (cookMachine M c).replay (enc a) choices (cookStart M c (enc a).length)
    set n := (enc a).length
    set S := cookS M c n
    set L := Nat.log2 n + 1
    have hL : 1 ≤ L := Nat.succ_pos _
    have hB_le : Nat.size S ≤ K * L := by
      have h1 := hK n
      rwa [← Nat.log2_eq_log_two] at h1
    have hsz_n : (encNat st.n).length ≤ L := by
      rw [hinv.n_eq, encNat_apply, Nat.size_eq_bits_len, Nat.size_le]
      exact Nat.lt_log2_self
    have hsz_u : (encNat st.u).length ≤ K * L := by
      rw [encNat_apply, Nat.size_eq_bits_len]
      exact (Nat.size_le_size hinv.u_lt.le).trans hB_le
    have hsz_v : (encNat st.v).length ≤ K * L := by
      rw [encNat_apply, Nat.size_eq_bits_len]
      exact (Nat.size_le_size hinv.v_lt.le).trans hB_le
    have hsz_a1 : (encNat st.acc1).length ≤ K * L := by
      rw [encNat_apply, Nat.size_eq_bits_len]
      exact (Nat.size_le.mpr hinv.acc1_lt).trans hB_le
    have hsz_a2 : (encNat st.acc2).length ≤ K * L := by
      rw [encNat_apply, Nat.size_eq_bits_len]
      exact (Nat.size_le.mpr hinv.acc2_lt).trans hB_le
    have hsz_bl : (encNat st.bitsLeft).length ≤ K * L := by
      rw [encNat_apply, Nat.size_eq_bits_len]
      exact ((Nat.size_le.mpr Nat.lt_two_pow_self).trans hinv.bitsLeft_le).trans hB_le
    have hsz_r : (encNat st.r).length ≤ 2 * (K * L) := by
      rw [encNat_apply, Nat.size_eq_bits_len, Nat.size_le]
      have hlt : S * S < 2 ^ (2 * Nat.size S) := by
        rw [Nat.two_mul, pow_add]
        exact Nat.mul_lt_mul'' (Nat.lt_size_self S) (Nat.lt_size_self S)
      exact (lt_of_le_of_lt hinv.rounds_le hlt).trans_le (Nat.pow_le_pow_right two_pos (by omega))
    have hph_len := hcPh st.phase
    have hlin : 2 * L + 2 * (2 * (K * L)) + 10 * (K * L) + 2 * cPh + 16 ≤
        (100 * (K + 2) + 4 * cPh + 64) * L := by nlinarith
    enc_len [encCookGameState_apply, encBool_apply, List.length_singleton]
  -- Compile `cookMachine` into an alternating logspace machine.
  exact AlternatingQueryMachine.exists_decidesInSpace (cookMachine M c)
    (cookQuery_inSpace M c) (cookNext_inSpace M c) (cookHalted_inSpace M c)
    (cookAccept_inSpace M c) (cookUniversal_inSpace M c)
    (fun a => cookStart M c (enc a).length)
    (fun a => cookRank M c (cookStart M c (enc a).length))
    (fun a choices hlen => (cookReplay_inv_and_rank M c choices _
      (cookInv_start M c (enc a).length)).2 hlen)
    (fun a => (h a).2.trans (acceptsFrom_cookMachine_iff M c (h a).1))
    (fun a => Nat.log2 (enc a).length + 1) (fun _ => le_rfl)
    (cookStart_inSpace M c enc) hsize

end Cslib.Complexity
