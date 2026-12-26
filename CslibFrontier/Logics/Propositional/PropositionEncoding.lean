/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
public import CslibFrontier.Logics.Propositional.CNF.Encoding
public import CslibFrontier.Logics.Propositional.Semantics
public import CslibFrontier.Logics.Propositional.TseitinCNF
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.PolyTime

/-!
# Postfix (RPN) encoding and polynomial-time operations on `Proposition ℕ`

This module defines a Reverse Polish Notation (RPN) bit-string encoding
`Cslib.Logic.PL.encProposition` for `Cslib.Logic.PL.Proposition ℕ`, together with a total
polynomial-time stack-machine decoder (`Cslib.Logic.PL.propositionDecoder`), additive bit-length
bounds (`F.size ≤ (encProposition F).length ≤ (2 * B + 7) * F.size` when every atom `v ∈ F.atoms`
has `(encNat v).length ≤ B`), and polynomial-time constructors, atom listing, and subformula
projections (`Proposition.atomVal`, `Proposition.leftSub`, `Proposition.rightSub`).

Unlike nested tree framing (which would double bit-length at every level of formula depth),
encoding a formula as the framed list of its RPN tokens keeps encoded bit-length strictly additive
across subformulas, enabling polynomial-time Frege and Extended Frege proof verification in
`CslibFrontier.Logics.Propositional.ExtendedFrege.CookReckhow`.

## Main definitions

* `Cslib.Logic.PL.encProposition`, `Cslib.Logic.PL.propositionDecoder`: RPN bit-string encoding and
  total polynomial-time decoder for `Proposition ℕ`.
* `Cslib.Logic.PL.Proposition.atomVal`, `Cslib.Logic.PL.Proposition.leftSub`,
  `Cslib.Logic.PL.Proposition.rightSub`: total atom-index and binary subformula projections.
* `Cslib.Logic.PL.cnfToProposition`: semantics-preserving embedding `CNF ℕ → Proposition ℕ`.

## Main results

* `Cslib.Logic.PL.Proposition.size_le_length_encProposition`,
  `Cslib.Logic.PL.length_encProposition_le_of_atoms`: lower and upper bit-length bounds in terms of
  formula symbol size.
* `Cslib.Logic.PL.Proposition.computableInPolyTime_atom`,
  `Cslib.Logic.PL.Proposition.computableInPolyTime_and`,
  `Cslib.Logic.PL.Proposition.computableInPolyTime_or`,
  `Cslib.Logic.PL.Proposition.computableInPolyTime_imp`,
  `Cslib.Logic.PL.Proposition.computableInPolyTime_atoms`,
  `Cslib.Logic.PL.Proposition.computableInPolyTime_atomVal`,
  `Cslib.Logic.PL.Proposition.computableInPolyTime_leftSub`,
  `Cslib.Logic.PL.Proposition.computableInPolyTime_rightSub`,
  `Cslib.Logic.PL.Proposition.computableInPolyTime_eval`: polynomial-time constructors,
  atom extraction, subformula projections, and Boolean evaluation under `encProposition`.
* `Cslib.Logic.PL.eval_cnfToProposition`, `Cslib.Logic.PL.computableInPolyTime_cnfToProposition`:
  semantic preservation and polynomial-time computability of `cnfToProposition`.
-/

public section

namespace Cslib.Logic.PL

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-! ### Connective and token encodings -/

/-- Connective tags for RPN serialization of `Proposition`. -/
private inductive PropConn : Type
  | falsum
  | and
  | or
  | imp
  deriving DecidableEq

private instance : Fintype PropConn :=
  ⟨{.falsum, .and, .or, .imp}, fun c => by cases c <;> simp⟩

private instance : Finite PropConn := Finite.of_fintype PropConn

private def propConnToSum : PropConn → Bool ⊕ Bool
  | .falsum => .inl false
  | .and => .inl true
  | .or => .inr false
  | .imp => .inr true

private def propConnOfSum : Bool ⊕ Bool → PropConn
  | .inl false => .falsum
  | .inl true => .and
  | .inr false => .or
  | .inr true => .imp

private theorem propConnOfSum_toSum (c : PropConn) : propConnOfSum (propConnToSum c) = c := by
  cases c <;> rfl

private theorem propConnToSum_ofSum (s : Bool ⊕ Bool) : propConnToSum (propConnOfSum s) = s := by
  rcases s with (_ | _) | (_ | _) <;> rfl

private def encPropConn : PropConn ↪ List Bool :=
  ⟨fun c => encSum encBool encBool (propConnToSum c), fun _ _ h => by
    simpa [propConnOfSum_toSum] using
      congrArg propConnOfSum ((encSum encBool encBool).injective h)⟩

private def propConnDecoder : Decoder encPropConn :=
  (Decoder.sum .bool .bool).map propConnOfSum propConnToSum propConnOfSum_toSum
    fun s => congrArg (encSum encBool encBool) (propConnToSum_ofSum s)

/-- Single token in the postfix (RPN) representation of a `Proposition ℕ`. -/
private inductive PropToken : Type
  | atom (v : ℕ)
  | conn (c : PropConn)
  deriving DecidableEq

private def propTokenToSum : PropToken → ℕ ⊕ PropConn
  | .atom v => .inl v
  | .conn c => .inr c

private def propTokenOfSum : ℕ ⊕ PropConn → PropToken
  | .inl v => .atom v
  | .inr c => .conn c

private theorem propTokenOfSum_toSum (t : PropToken) : propTokenOfSum (propTokenToSum t) = t := by
  cases t <;> rfl

private theorem propTokenToSum_ofSum (s : ℕ ⊕ PropConn) :
    propTokenToSum (propTokenOfSum s) = s := by
  cases s <;> rfl

private def encPropToken : PropToken ↪ List Bool :=
  ⟨fun t => encSum encNat encPropConn (propTokenToSum t), fun _ _ h => by
    simpa [propTokenOfSum_toSum] using
      congrArg propTokenOfSum ((encSum encNat encPropConn).injective h)⟩

private def propTokenDecoder : Decoder encPropToken :=
  (Decoder.sum .nat propConnDecoder).map propTokenOfSum propTokenToSum propTokenOfSum_toSum
    fun s => congrArg (encSum encNat encPropConn) (propTokenToSum_ofSum s)

private theorem length_encPropToken_atom (v : ℕ) :
    (encPropToken (.atom v)).length = (encNat v).length + 1 := rfl

private theorem length_encPropToken_conn (c : PropConn) :
    (encPropToken (.conn c)).length = 3 := by
  cases c <;> rfl

@[fun_prop]
private theorem computableInPolyTime_propToken_toSum :
    ComputableInPolyTime propTokenToSum encPropToken (encSum encNat encPropConn) :=
  ComputableInPolyTime.of_eq fun _ => rfl

@[fun_prop]
private theorem computableInPolyTime_propToken_atom :
    ComputableInPolyTime PropToken.atom encNat encPropToken :=
  (sumInl encNat encPropConn).of_enc_eq fun _ => rfl

@[fun_prop]
private theorem computableInPolyTime_propToken_conn :
    ComputableInPolyTime PropToken.conn encPropConn encPropToken :=
  ComputableInPolyTime.of_finite _

/-! ### RPN serialization, stack machine, and `encProposition` -/

/-- Postfix (RPN) token list of a propositional formula. -/
private def toRPN : Proposition ℕ → List PropToken
  | .atom v => [.atom v]
  | .falsum => [.conn .falsum]
  | .and A B => toRPN A ++ toRPN B ++ [.conn .and]
  | .or A B => toRPN A ++ toRPN B ++ [.conn .or]
  | .imp A B => toRPN A ++ toRPN B ++ [.conn .imp]

private theorem length_toRPN (F : Proposition ℕ) : (toRPN F).length = F.size := by
  induction F with
  | atom _ | falsum => rfl
  | and A B ihA ihB | or A B ihA ihB | imp A B ihA ihB =>
    simp only [toRPN, Proposition.size, List.length_append, List.length_cons, List.length_nil,
      ihA, ihB]

private def applyConn (c : PropConn) (stk : List (Proposition ℕ)) : List (Proposition ℕ) :=
  match c with
  | .falsum => .falsum :: stk
  | .and =>
    match stk with
    | B :: A :: rest => .and A B :: rest
    | _ => stk
  | .or =>
    match stk with
    | B :: A :: rest => .or A B :: rest
    | _ => stk
  | .imp =>
    match stk with
    | B :: A :: rest => .imp A B :: rest
    | _ => stk

private def evalRPNStep (stk : List (Proposition ℕ)) : PropToken → List (Proposition ℕ)
  | .atom v => .atom v :: stk
  | .conn c => applyConn c stk

private def evalRPNStack (ts : List PropToken) : List (Proposition ℕ) :=
  ts.foldl evalRPNStep []

private def evalRPN (ts : List PropToken) : Proposition ℕ :=
  (evalRPNStack ts).headD .falsum

private theorem foldl_evalRPNStep_toRPN (F : Proposition ℕ) (stk : List (Proposition ℕ)) :
    (toRPN F).foldl evalRPNStep stk = F :: stk := by
  induction F generalizing stk with
  | atom _ | falsum => rfl
  | and A B ihA ihB | or A B ihA ihB | imp A B ihA ihB =>
    simp only [toRPN, List.foldl_append, ihA, ihB, List.foldl_cons, List.foldl_nil,
      evalRPNStep, applyConn]

private theorem evalRPN_toRPN (F : Proposition ℕ) : evalRPN (toRPN F) = F := by
  simp only [evalRPN, evalRPNStack, foldl_evalRPNStep_toRPN, List.headD_cons]

private theorem toRPN_injective : Function.Injective toRPN :=
  Function.LeftInverse.injective evalRPN_toRPN

/-- Postfix (Reverse Polish Notation) bit-string encoding of `Proposition ℕ`: each formula is
encoded as the framed list of its RPN tokens, keeping encoded bit-length additive across
subformulas. -/
def encProposition : Proposition ℕ ↪ List Bool :=
  ⟨fun F => encList encPropToken (toRPN F),
    fun _ _ h => toRPN_injective ((encList encPropToken).injective h)⟩

private theorem encProposition_apply (F : Proposition ℕ) :
    encProposition F = encList encPropToken (toRPN F) := rfl

private theorem length_encProposition_conn_singleton (c : PropConn) :
    (encList encPropToken [.conn c]).length = 7 := by
  simp only [encList_cons, encList_nil, List.append_nil, length_delimit, length_encPropToken_conn]

/-- Encoded bit-length of `⊥` under `encProposition`. -/
theorem length_encProposition_falsum :
    (encProposition .falsum).length = 7 :=
  length_encProposition_conn_singleton .falsum

/-- Encoded bit-length of `.atom v` under `encProposition`. -/
theorem length_encProposition_atom (v : ℕ) :
    (encProposition (.atom v)).length = 2 * (encNat v).length + 3 := by
  simp only [encProposition_apply, toRPN, encList_cons, encList_nil, List.append_nil,
    length_delimit, length_encPropToken_atom]
  omega

private theorem length_encProposition_bin (A B : Proposition ℕ) (c : PropConn) :
    (encList encPropToken (toRPN A ++ toRPN B ++ [.conn c])).length =
      (encProposition A).length + (encProposition B).length + 7 := by
  simp only [encProposition_apply, encList_append, List.length_append,
    length_encProposition_conn_singleton]

/-- Encoded bit-length of `A ∧ B` under `encProposition`. -/
theorem length_encProposition_and (A B : Proposition ℕ) :
    (encProposition (.and A B)).length =
      (encProposition A).length + (encProposition B).length + 7 :=
  length_encProposition_bin A B .and

/-- Encoded bit-length of `A ∨ B` under `encProposition`. -/
theorem length_encProposition_or (A B : Proposition ℕ) :
    (encProposition (.or A B)).length =
      (encProposition A).length + (encProposition B).length + 7 :=
  length_encProposition_bin A B .or

/-- Encoded bit-length of `A → B` under `encProposition`. -/
theorem length_encProposition_imp (A B : Proposition ℕ) :
    (encProposition (.imp A B)).length =
      (encProposition A).length + (encProposition B).length + 7 :=
  length_encProposition_bin A B .imp

/-- Every proposition has symbol size at most the bit-length of its `encProposition` encoding. -/
theorem Proposition.size_le_length_encProposition (F : Proposition ℕ) :
    F.size ≤ (encProposition F).length :=
  length_toRPN F ▸ length_le_length_encList encPropToken (toRPN F)

/-- Upper bound on the encoded bit-length of a proposition in terms of its size and atom
encoding bound. -/
theorem length_encProposition_le_of_atoms {F : Proposition ℕ} {B : ℕ}
    (hB : ∀ v ∈ F.atoms, (encNat v).length ≤ B) :
    (encProposition F).length ≤ (2 * B + 7) * F.size := by
  induction F with
  | atom v =>
    have := hB v List.mem_cons_self
    grind [length_encProposition_atom, Proposition.size]
  | falsum => simp [length_encProposition_falsum, Proposition.size]
  | and A₁ A₂ ih₁ ih₂ | or A₁ A₂ ih₁ ih₂ | imp A₁ A₂ ih₁ ih₂ =>
    have := ih₁ fun v hv => hB v (List.mem_append_left _ hv)
    have := ih₂ fun v hv => hB v (List.mem_append_right _ hv)
    simp only [length_encProposition_and, length_encProposition_or, length_encProposition_imp,
      Proposition.size, Nat.mul_add, Nat.mul_one]
    omega

/-! ### Polynomial-time constructors, decoder, atom listing, and subformula projections -/

@[fun_prop]
private theorem computableInPolyTime_toRPN :
    ComputableInPolyTime toRPN encProposition (encList encPropToken) :=
  ComputableInPolyTime.of_eq fun _ => rfl

/-- Constructing an atomic proposition from a binary variable index is polynomial-time. -/
@[fun_prop]
theorem Proposition.computableInPolyTime_atom :
    ComputableInPolyTime (Proposition.atom (Atom := ℕ)) encNat encProposition :=
  (by polytime : ComputableInPolyTime (fun v => [PropToken.atom v]) encNat
    (encList encPropToken)).of_enc_eq fun _ => rfl

/-- Constructing an atomic proposition from a computed binary variable index is polynomial-time. -/
@[fun_prop]
theorem Proposition.computableInPolyTime_atom' {α : Type} {input : α ↪ List Bool}
    {v : α → ℕ} (hv : ComputableInPolyTime v input encNat) :
    ComputableInPolyTime (fun x => Proposition.atom (v x)) input encProposition :=
  Proposition.computableInPolyTime_atom.comp hv

/-- Constructing a conjunction of two propositions is polynomial-time. -/
@[fun_prop]
theorem Proposition.computableInPolyTime_and :
    ComputableInPolyTime (fun p : Proposition ℕ × Proposition ℕ => Proposition.and p.1 p.2)
      (encProd encProposition encProposition) encProposition :=
  (by polytime : ComputableInPolyTime
    (fun p : Proposition ℕ × Proposition ℕ => toRPN p.1 ++ toRPN p.2 ++ [.conn .and])
    (encProd encProposition encProposition) (encList encPropToken)).of_enc_eq fun _ => rfl

/-- Constructing a conjunction of two computed propositions is polynomial-time. -/
@[fun_prop]
theorem Proposition.computableInPolyTime_and' {α : Type} {input : α ↪ List Bool}
    {f g : α → Proposition ℕ}
    (hf : ComputableInPolyTime f input encProposition)
    (hg : ComputableInPolyTime g input encProposition) :
    ComputableInPolyTime (fun x => Proposition.and (f x) (g x)) input encProposition :=
  Proposition.computableInPolyTime_and.comp (hf.prod hg)

/-- Constructing a disjunction of two propositions is polynomial-time. -/
@[fun_prop]
theorem Proposition.computableInPolyTime_or :
    ComputableInPolyTime (fun p : Proposition ℕ × Proposition ℕ => Proposition.or p.1 p.2)
      (encProd encProposition encProposition) encProposition :=
  (by polytime : ComputableInPolyTime
    (fun p : Proposition ℕ × Proposition ℕ => toRPN p.1 ++ toRPN p.2 ++ [.conn .or])
    (encProd encProposition encProposition) (encList encPropToken)).of_enc_eq fun _ => rfl

/-- Constructing a disjunction of two computed propositions is polynomial-time. -/
@[fun_prop]
theorem Proposition.computableInPolyTime_or' {α : Type} {input : α ↪ List Bool}
    {f g : α → Proposition ℕ}
    (hf : ComputableInPolyTime f input encProposition)
    (hg : ComputableInPolyTime g input encProposition) :
    ComputableInPolyTime (fun x => Proposition.or (f x) (g x)) input encProposition :=
  Proposition.computableInPolyTime_or.comp (hf.prod hg)

/-- Constructing an implication of two propositions is polynomial-time. -/
@[fun_prop]
theorem Proposition.computableInPolyTime_imp :
    ComputableInPolyTime (fun p : Proposition ℕ × Proposition ℕ => Proposition.imp p.1 p.2)
      (encProd encProposition encProposition) encProposition :=
  (by polytime : ComputableInPolyTime
    (fun p : Proposition ℕ × Proposition ℕ => toRPN p.1 ++ toRPN p.2 ++ [.conn .imp])
    (encProd encProposition encProposition) (encList encPropToken)).of_enc_eq fun _ => rfl

/-- Constructing an implication of two computed propositions is polynomial-time. -/
@[fun_prop]
theorem Proposition.computableInPolyTime_imp' {α : Type} {input : α ↪ List Bool}
    {f g : α → Proposition ℕ}
    (hf : ComputableInPolyTime f input encProposition)
    (hg : ComputableInPolyTime g input encProposition) :
    ComputableInPolyTime (fun x => Proposition.imp (f x) (g x)) input encProposition :=
  Proposition.computableInPolyTime_imp.comp (hf.prod hg)

private def applyBinaryStack (op : Proposition ℕ → Proposition ℕ → Proposition ℕ)
    (stk : List (Proposition ℕ)) : List (Proposition ℕ) :=
  if stk.isEmpty || stk.tail.isEmpty then
    stk
  else
    op (stk.tail.headD .falsum) (stk.headD .falsum) :: stk.tail.tail

private theorem applyConn_eq (c : PropConn) (stk : List (Proposition ℕ)) :
    applyConn c stk =
      if decide (c = .falsum) then .falsum :: stk
      else if decide (c = .and) then applyBinaryStack Proposition.and stk
      else if decide (c = .or) then applyBinaryStack Proposition.or stk
      else applyBinaryStack Proposition.imp stk := by
  cases c <;> rcases stk with _ | ⟨B, _ | ⟨A, rest⟩⟩ <;> rfl

@[fun_prop]
private theorem computableInPolyTime_applyConn :
    ComputableInPolyTime (fun p : PropConn × List (Proposition ℕ) => applyConn p.1 p.2)
      (encProd encPropConn (encList encProposition)) (encList encProposition) := by
  rw [show (fun p : PropConn × List (Proposition ℕ) => applyConn p.1 p.2) = fun p =>
      if decide (p.1 = .falsum) then .falsum :: p.2
      else if decide (p.1 = .and) then applyBinaryStack Proposition.and p.2
      else if decide (p.1 = .or) then applyBinaryStack Proposition.or p.2
      else applyBinaryStack Proposition.imp p.2 from funext fun ⟨c, stk⟩ => applyConn_eq c stk]
  unfold applyBinaryStack
  polytime

@[fun_prop]
private theorem computableInPolyTime_evalRPNStep :
    ComputableInPolyTime (fun p : List (Proposition ℕ) × PropToken => evalRPNStep p.1 p.2)
      (encProd (encList encProposition) encPropToken) (encList encProposition) := by
  rw [show (fun p : List (Proposition ℕ) × PropToken => evalRPNStep p.1 p.2) =
      fun p => (propTokenToSum p.2).elim (fun v => Proposition.atom v :: p.1)
        (fun c => applyConn c p.1) from funext fun ⟨_, tok⟩ => by cases tok <;> rfl]
  exact sumElimWithInput (by polytime) (by polytime) (by polytime)

private theorem length_evalRPNStep_le {ts : List PropToken} (stk : List (Proposition ℕ))
    {tok : PropToken} (htok : tok ∈ ts) :
    (encList encProposition (evalRPNStep stk tok)).length ≤
      (encList encProposition stk).length + (4 * (encList encPropToken ts).length + 15) := by
  cases tok with
  | atom v =>
    have := length_le_encList_of_mem encPropToken htok
    simp only [evalRPNStep, encList_cons, length_delimit, length_encProposition_atom,
      List.length_append, length_encPropToken_atom] at this ⊢
    omega
  | conn c =>
    cases c with
    | falsum =>
      simp only [evalRPNStep, applyConn, encList_cons, length_delimit, length_encProposition_falsum,
        List.length_append]
      omega
    | and | or | imp =>
      match stk with
      | [] | [_] => exact Nat.le_add_right _ _
      | _ :: _ :: _ =>
        simp only [evalRPNStep, applyConn, encList_cons, length_delimit, List.length_append,
          length_encProposition_and, length_encProposition_or, length_encProposition_imp]
        omega

@[fun_prop]
private theorem computableInPolyTime_evalRPNStack :
    ComputableInPolyTime evalRPNStack (encList encPropToken) (encList encProposition) := by
  refine foldlWithInput_of_bounded_growth (encIn := encList encPropToken)
    (encA := encPropToken) (encL := encList encPropToken) (encB := encList encProposition)
    (list := id) (init := fun _ => []) (step := fun _ stk tok => evalRPNStep stk tok)
    (by polytime) ⟨by polytime, by polytime, inferInstance, inferInstance⟩
    (growth := fun ts => 4 * (encList encPropToken ts).length + 15)
    ⟨by growth_poly, fun _ stk _ htok => length_evalRPNStep_le stk htok⟩

private theorem computableInPolyTime_evalRPN :
    ComputableInPolyTime evalRPN (encList encPropToken) encProposition :=
  (headD Proposition.falsum).comp computableInPolyTime_evalRPNStack

/-- Total polynomial-time decoder for `encProposition`, evaluating any decoded RPN token sequence on
the formula stack machine with fallback `⊥`. -/
def propositionDecoder : Decoder encProposition where
  decode w := evalRPN ((Decoder.list propTokenDecoder).decode w)
  decode_enc F := by
    change evalRPN ((Decoder.list propTokenDecoder).decode (encList encPropToken (toRPN F))) = F
    rw [(Decoder.list propTokenDecoder).decode_enc, evalRPN_toRPN]
  computable :=
    (computableInPolyTime_evalRPN.comp
      (Decoder.list propTokenDecoder).computableInPolyTime).exists_degree

private def tokenVars : PropToken → List ℕ
  | .atom v => [v]
  | .conn _ => []

private theorem atoms_eq_flatMap_toRPN (F : Proposition ℕ) :
    F.atoms = (toRPN F).flatMap tokenVars := by
  induction F with
  | atom _ | falsum => rfl
  | and _ _ ihA ihB | or _ _ ihA ihB | imp _ _ ihA ihB =>
    simp [Proposition.atoms, toRPN, tokenVars, ihA, ihB]

private theorem computableInPolyTime_tokenVars :
    ComputableInPolyTime tokenVars encPropToken (encList encNat) := by
  rw [show tokenVars = fun t => (propTokenToSum t).elim (fun v => [v]) (fun _ => []) from
    funext fun t => by cases t <;> rfl]
  exact sumElimWithInput computableInPolyTime_propToken_toSum (by fun_prop) (const [])

/-- Listing all atom occurrences of a `Proposition ℕ` is polynomial-time. -/
@[fun_prop]
theorem Proposition.computableInPolyTime_atoms :
    ComputableInPolyTime (Proposition.atoms (Atom := ℕ)) encProposition (encList encNat) := by
  rw [funext atoms_eq_flatMap_toRPN]
  exact flatMapWithInput computableInPolyTime_toRPN
    (computableInPolyTime_tokenVars.comp (snd encProposition encPropToken))

/-- Extracts the variable index of an atomic proposition, returning `0` on non-atoms. -/
@[expose] def Proposition.atomVal : Proposition ℕ → ℕ
  | .atom v => v
  | _ => 0

private theorem atomVal_eq (F : Proposition ℕ) :
    F.atomVal =
      (propTokenToSum ((toRPN F).reverse.headD (.conn .falsum))).elim id (fun _ => 0) := by
  cases F <;> simp [toRPN, Proposition.atomVal, propTokenToSum]

/-- Extracting the variable index of an atomic proposition is polynomial-time. -/
@[fun_prop]
theorem Proposition.computableInPolyTime_atomVal :
    ComputableInPolyTime Proposition.atomVal encProposition encNat := by
  rw [funext atomVal_eq]
  exact sumElimWithInput (by polytime) (by polytime) (by polytime)

/-- Extracts the left immediate subformula of a binary proposition (`∧`, `∨`, `→`), returning `⊥`
on atoms and `⊥`. -/
@[expose] def Proposition.leftSub : Proposition ℕ → Proposition ℕ
  | .and A _ | .or A _ | .imp A _ => A
  | _ => .falsum

/-- Extracts the right immediate subformula of a binary proposition (`∧`, `∨`, `→`), returning `⊥`
on atoms and `⊥`. -/
@[expose] def Proposition.rightSub : Proposition ℕ → Proposition ℕ
  | .and _ B | .or _ B | .imp _ B => B
  | _ => .falsum

private def subStack (F : Proposition ℕ) : List (Proposition ℕ) :=
  evalRPNStack (toRPN F).reverse.tail.reverse

private theorem subStack_eq (F : Proposition ℕ) :
    (F.leftSub, F.rightSub) = ((subStack F).tail.headD .falsum, (subStack F).headD .falsum) := by
  cases F with
  | atom _ | falsum => rfl
  | and _ _ | or _ _ | imp _ _ =>
    simp [Proposition.leftSub, Proposition.rightSub, subStack, toRPN, evalRPNStack,
      foldl_evalRPNStep_toRPN]

@[fun_prop]
private theorem computableInPolyTime_subStack :
    ComputableInPolyTime subStack encProposition (encList encProposition) := by
  polytime [subStack]

/-- Extracting the left subformula of a proposition is polynomial-time. -/
@[fun_prop]
theorem Proposition.computableInPolyTime_leftSub :
    ComputableInPolyTime Proposition.leftSub encProposition encProposition := by
  rw [show Proposition.leftSub = fun F => (subStack F).tail.headD .falsum from
    funext fun F => congrArg Prod.fst (subStack_eq F)]
  polytime

/-- Extracting the right subformula of a proposition is polynomial-time. -/
@[fun_prop]
theorem Proposition.computableInPolyTime_rightSub :
    ComputableInPolyTime Proposition.rightSub encProposition encProposition := by
  rw [show Proposition.rightSub = fun F => (subStack F).headD .falsum from
    funext fun F => congrArg Prod.snd (subStack_eq F)]
  polytime

/-! ### Polynomial-time Boolean evaluation -/

private def applyConnBool (c : PropConn) (stk : List Bool) : List Bool :=
  match c with
  | .falsum => false :: stk
  | .and => (stk.tail.headD false && stk.headD false) :: stk.tail.tail
  | .or => (stk.tail.headD false || stk.headD false) :: stk.tail.tail
  | .imp => (!stk.tail.headD false || stk.headD false) :: stk.tail.tail

private def evalBoolStep (v : ℕ → Bool) (stk : List Bool) : PropToken → List Bool
  | .atom x => v x :: stk
  | .conn c => applyConnBool c stk

private theorem foldl_evalBoolStep_toRPN (v : ℕ → Bool) (F : Proposition ℕ) (stk : List Bool) :
    (toRPN F).foldl (evalBoolStep v) stk = F.eval v :: stk := by
  induction F generalizing stk with
  | atom _ | falsum => rfl
  | and A B ihA ihB | or A B ihA ihB | imp A B ihA ihB =>
    simp only [toRPN, List.foldl_append, ihA, ihB, List.foldl_cons, List.foldl_nil,
      evalBoolStep, applyConnBool, List.headD_cons, List.tail_cons,
      Proposition.eval_and_bool, Proposition.eval_or_bool, Proposition.eval_imp_bool]

private theorem applyConnBool_eq (c : PropConn) (stk : List Bool) :
    applyConnBool c stk =
      if decide (c = .falsum) then false :: stk
      else if decide (c = .and) then (stk.tail.headD false && stk.headD false) :: stk.tail.tail
      else if decide (c = .or) then (stk.tail.headD false || stk.headD false) :: stk.tail.tail
      else (!stk.tail.headD false || stk.headD false) :: stk.tail.tail := by
  cases c <;> rfl

@[fun_prop]
private theorem computableInPolyTime_applyConnBool :
    ComputableInPolyTime (fun p : PropConn × List Bool => applyConnBool p.1 p.2)
      (encProd encPropConn encBits) encBits := by
  rw [show (fun p : PropConn × List Bool => applyConnBool p.1 p.2) = fun p =>
      if decide (p.1 = .falsum) then false :: p.2
      else if decide (p.1 = .and) then
        (p.2.tail.headD false && p.2.headD false) :: p.2.tail.tail
      else if decide (p.1 = .or) then
        (p.2.tail.headD false || p.2.headD false) :: p.2.tail.tail
      else (!p.2.tail.headD false || p.2.headD false) :: p.2.tail.tail from
    funext fun ⟨c, stk⟩ => applyConnBool_eq c stk]
  polytime

private theorem length_evalBoolStep_le (v : ℕ → Bool) (stk : List Bool) (tok : PropToken) :
    (encBits (evalBoolStep v stk tok)).length ≤ (encBits stk).length + 1 := by
  cases tok with
  | atom _ => simp [evalBoolStep, encBits_apply]
  | conn c =>
    cases c <;> simp only [evalBoolStep, applyConnBool, encBits_apply, List.length_cons,
      List.length_tail] <;> omega

/-- Evaluating a computed `Proposition ℕ` under any polynomial-time variable assignment is
computable in polynomial time on multi-tape Turing machines under `encProposition`. -/
@[fun_prop]
theorem Proposition.computableInPolyTime_eval {α : Type} {input : α ↪ List Bool}
    {σ : α → ℕ → Bool} {F : α → Proposition ℕ}
    (hF : ComputableInPolyTime F input encProposition)
    (hσ : ComputableInPolyTime (fun p : α × ℕ => σ p.1 p.2) (encProd input encNat) encBool) :
    ComputableInPolyTime (fun a => (F a).eval (σ a)) input encBool := by
  have hstep : ComputableInPolyTime
      (fun p : (α × List Bool) × PropToken => evalBoolStep (σ p.1.1) p.1.2 p.2)
      (encProd (encProd input encBits) encPropToken) encBits := by
    rw [show (fun p : (α × List Bool) × PropToken => evalBoolStep (σ p.1.1) p.1.2 p.2) =
        fun p => (propTokenToSum p.2).elim (fun x => σ p.1.1 x :: p.1.2)
          (fun c => applyConnBool c p.1.2) from
      funext fun ⟨_, tok⟩ => by cases tok <;> rfl]
    have _ := hσ.comp (by polytime : ComputableInPolyTime
      (fun q : ((α × List Bool) × PropToken) × ℕ => (q.1.1.1, q.2))
      (encProd (encProd (encProd input encBits) encPropToken) encNat) (encProd input encNat))
    exact sumElimWithInput (by polytime) (by polytime) (by polytime)
  have hfold : ComputableInPolyTime
      (fun a => (toRPN (F a)).foldl (evalBoolStep (σ a)) []) input encBits :=
    foldlWithInput_of_bounded_growth (encIn := input) (encA := encPropToken)
      (encL := encList encPropToken) (encB := encBits)
      (list := fun a => toRPN (F a)) (init := fun _ => [])
      (step := fun a stk tok => evalBoolStep (σ a) stk tok)
      (const []) ⟨by polytime, hstep, inferInstance, inferInstance⟩
      (growth := fun _ => 1) ⟨.const 1, fun a stk tok _ => length_evalBoolStep_le (σ a) stk tok⟩
  rw [show (fun a => (F a).eval (σ a)) = fun a =>
      ((toRPN (F a)).foldl (evalBoolStep (σ a)) []).headD false from
    funext fun a => by simp only [foldl_evalBoolStep_toRPN, List.headD_cons]]
  polytime

/-! ### Semantics-preserving polynomial-time embedding `CNF ℕ → Proposition ℕ` -/

private def literalToProposition (l : Literal ℕ) : Proposition ℕ :=
  if l.2 then .atom l.1 else .imp (.atom l.1) .falsum

private def clauseToProposition (c : Clause ℕ) : Proposition ℕ :=
  c.foldl (fun acc l => .or acc (literalToProposition l)) .falsum

/-- Convert a CNF formula into an equivalent propositional formula `Proposition ℕ`. -/
def cnfToProposition (φ : CNF ℕ) : Proposition ℕ :=
  φ.foldl (fun acc c => .and acc (clauseToProposition c)) (.imp .falsum .falsum)

private theorem eval_literalToProposition (ω : ℕ → Bool) (l : Literal ℕ) :
    (literalToProposition l).eval ω = l.eval ω := by
  rcases l with ⟨v, _ | _⟩ <;> simp [literalToProposition]

private theorem eval_clauseToProposition (ω : ℕ → Bool) (c : Clause ℕ) :
    (clauseToProposition c).eval ω = c.eval ω := by
  have hgen (init : Proposition ℕ) :
      (c.foldl (fun acc l => .or acc (literalToProposition l)) init).eval ω =
        (init.eval ω || c.eval ω) := by
    induction c generalizing init with
    | nil => simp [Clause.eval]
    | cons l tl ih =>
      simp [List.foldl_cons, ih, Clause.eval, eval_literalToProposition, Bool.or_assoc]
  simpa [clauseToProposition] using hgen .falsum

/-- `cnfToProposition` preserves Boolean evaluation identically on every assignment. -/
@[simp]
theorem eval_cnfToProposition (ω : ℕ → Bool) (φ : CNF ℕ) :
    (cnfToProposition φ).eval ω = φ.eval ω := by
  have hgen (init : Proposition ℕ) :
      (φ.foldl (fun acc c => .and acc (clauseToProposition c)) init).eval ω =
        (init.eval ω && φ.eval ω) := by
    induction φ generalizing init with
    | nil => simp [CNF.eval]
    | cons c tl ih =>
      simp [List.foldl_cons, ih, CNF.eval, eval_clauseToProposition, Bool.and_assoc]
  simpa [cnfToProposition] using hgen (.imp .falsum .falsum)

private theorem length_encProposition_literalToProposition (l : Literal ℕ) :
    (encProposition (literalToProposition l)).length ≤ (encProd encNat encBool l).length + 15 := by
  rcases l with ⟨v, _ | _⟩
  · simp only [literalToProposition, Bool.false_eq_true, ↓reduceIte, length_encProposition_imp,
      length_encProposition_atom, length_encProposition_falsum, length_encProd]
    have hb : (encBool false).length = 1 := rfl
    omega
  · simp only [literalToProposition, ↓reduceIte, length_encProposition_atom, length_encProd]
    have hb : (encBool true).length = 1 := rfl
    omega

private theorem length_encProposition_clauseToProposition (c : Clause ℕ) :
    (encProposition (clauseToProposition c)).length ≤ 23 * (encClause encNat c).length + 7 := by
  have hgen (init : Proposition ℕ) :
      (encProposition (c.foldl (fun acc l => .or acc (literalToProposition l)) init)).length ≤
        (encProposition init).length + 23 * (encList (encProd encNat encBool) c).length := by
    induction c generalizing init with
    | nil => simp
    | cons l tl ih =>
      have hl := length_encProposition_literalToProposition l
      have hstep := ih (.or init (literalToProposition l))
      simp only [List.foldl_cons, length_encProposition_or, encList_cons, List.length_append,
        length_delimit] at hstep ⊢
      omega
  have h := hgen .falsum
  rw [length_encProposition_falsum] at h
  exact h.trans (by change _ ≤ 23 * (encList (encProd encNat encBool) c).length + 7; omega)

private theorem computableInPolyTime_clauseToProposition :
    ComputableInPolyTime clauseToProposition (encClause encNat) encProposition := by
  have hstep : ComputableInPolyTime
      (fun q : (Clause ℕ × Proposition ℕ) × Literal ℕ =>
        Proposition.or q.1.2 (literalToProposition q.2))
      (encProd (encProd (encClause encNat) encProposition) (encProd encNat encBool))
      encProposition := by
    unfold literalToProposition
    polytime
  exact foldlWithInput_of_bounded_growth (encIn := encList (encProd encNat encBool))
    (encA := encProd encNat encBool) (encL := encList (encProd encNat encBool))
    (encB := encProposition)
    (list := id) (init := fun _ => .falsum)
    (step := fun _ acc l => .or acc (literalToProposition l))
    (by polytime) ⟨by polytime, hstep, inferInstance, inferInstance⟩
    (growth := fun c => (encList (encProd encNat encBool) c).length + 22)
    ⟨by growth_poly, fun c acc l hl => by
      have h1 := length_encProposition_literalToProposition l
      have h2 := length_le_encList_of_mem (encProd encNat encBool) hl
      rw [length_encProposition_or]
      dsimp only [id_eq] at h2 ⊢
      omega⟩

/-- Converting a CNF formula to an equivalent `Proposition ℕ` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_cnfToProposition :
    ComputableInPolyTime cnfToProposition (encCNFOver encNat) encProposition := by
  have _ := computableInPolyTime_clauseToProposition
  have hstep : ComputableInPolyTime
      (fun q : (CNF ℕ × Proposition ℕ) × Clause ℕ =>
        Proposition.and q.1.2 (clauseToProposition q.2))
      (encProd (encProd (encList (encClause encNat)) encProposition) (encClause encNat))
      encProposition := by
    polytime
  exact foldlWithInput_of_bounded_growth (encIn := encList (encClause encNat))
    (encA := encClause encNat) (encL := encList (encClause encNat)) (encB := encProposition)
    (list := id) (init := fun _ => .imp .falsum .falsum)
    (step := fun _ acc c => .and acc (clauseToProposition c))
    (by polytime) ⟨by polytime, hstep, inferInstance, inferInstance⟩
    (growth := fun φ => 23 * (encList (encClause encNat) φ).length + 14)
    ⟨by growth_poly, fun φ acc c hc => by
      have h1 := length_encProposition_clauseToProposition c
      have h2 := length_le_encList_of_mem (encClause encNat) hc
      rw [length_encProposition_and]
      dsimp only [id_eq] at h2 ⊢
      omega⟩

end Cslib.Logic.PL
