/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.ProcSystem
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.BitWord
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Cases
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Context
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunProp
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunPropFinite

/-!
# Tests for procedures

The sum of the first `n` answers, as a procedure with a loop and as a system, and the value of a
complete binary tree of `nand` gates, as a system of one procedure and a leaf. A raw procedure
repeats a request until its reply is true. A child call returns a binary word of
input-dependent length to its waiting caller.
-/

public section

namespace CslibFrontierTests.Procedures

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpaceWithOutput

/-! ### Registers -/

section Registers

variable {Req : Type} {enc : Req ↪ List Bool} {F : Type} {encF : F ↪ List Bool}

/-- The request in control, from the registers of the parameters. -/
theorem request_space : ComputableInSpaceWithOutput (fun x : (Req × List F) × ℕ => x.1.1)
    (encProd (encProd enc (encList encF)) encUnary) enc fun x =>
      (encProd enc (encList encF) x.1).length + Nat.log2 (encUnary x.2).length := by
  have h := budget_registers (encA := encUnary) (encR := encProd enc (encList encF))
    (Bs := fun x => (encProd enc (encList encF) x.1).length + Nat.log2 (encUnary x.2).length)
    (.of_le fun _ => le_rfl)
  exact h.fst'

/-- The request in control and the state, from the registers of a leaf. -/
theorem leafRegs_space : ComputableInSpaceWithOutput
    (fun x : ((Req × List F) × Unit) × ℕ => (x.1.1.1, x.1.2))
    (encProd (encProd (encProd enc (encList encF)) encUnit) encUnary) (encProd enc encUnit) fun x =>
      (encProd (encProd enc (encList encF)) encUnit x.1).length +
        Nat.log2 (encUnary x.2).length := by
  have h := budget_registers (encA := encUnary) (encR := encProd (encProd enc (encList encF))
    encUnit) (Bs := fun x => (encProd (encProd enc (encList encF)) encUnit x.1).length +
      Nat.log2 (encUnary x.2).length) (.of_le fun _ => le_rfl)
  exact budget_prod h.fst'.fst' h.snd'

end Registers

/-! ### A loop -/

/-- The encoding of the requests: an index, or no request. -/
noncomputable abbrev encQ : Option ℕ ↪ List Bool := encSilentOption encNat

/-- A round: ask for a number, and add it. -/
noncomputable def round : Proc (encProd encNat (encProd encNat encNat)) encQ encNat encNat :=
  Proc.ask (fun (_, _, i) => some i) (fun ((_, r, _), v) => r + v)
    (budget_optionSome (snd encNat (encProd encNat encNat)).snd')
    (budget_natAdd (fst (encProd encNat (encProd encNat encNat)) encNat).snd'.fst' (snd _ _))

/-- The sum of the first `n` answers. -/
noncomputable def sum : Proc encNat encQ encNat encNat :=
  round.forRange none (fun _ => 0) (fun _ => 0) (fun n => n) (budget_const 0) (budget_const 0)
    (budget_id (.refl _)) (fun _ _ _ => True) (fun _ => trivial) (fun _ _ _ _ _ _ _ _ => trivial)

/-- The run of the procedure. -/
theorem run_sum (x : ℕ → ℕ) (n : ℕ) :
    ((sum.script n).run (fun q s => (q.elim 0 x, s)) ()).1 = ∑ i ∈ Finset.range n, x i := by
  rw [sum, Proc.run_forRange (g := fun r i => r + x i) rfl n fun r i _ _ => rfl]
  have h (k : ℕ) : (List.range' 0 k).foldl (fun r i => r + x i) 0 =
      ∑ i ∈ Finset.range k, x i := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [List.range'_concat, List.foldl_append, ih, Finset.sum_range_succ]
      simp
  simpa using h n

/-- A frame that is saved at a request holds the index and a partial sum. -/
theorem length_sum {n i : ℕ} {z : sum.Z} (h : sum.Saves n z (some i)) :
    ∃ r, i < n ∧ (sum.enc z).length = 4 * (encNat r).length + 2 * (encNat i).length + 5 := by
  obtain ⟨r, j, z', -, hj, -, h, hz⟩ := Proc.saves_forRange h (by simp)
  obtain rfl : i = j := by
    have h' : some i = some j := h
    simpa using h'
  exact ⟨r, hj, hz⟩

/-- The requests of the system of the loop: a bound of a sum, or the index of a summand. -/
abbrev encB : Bool × ℕ ↪ List Bool := encProd encBool encNat

/-- The round of the loop: add a summand. -/
noncomputable def addRound : Proc (encProd encB (encProd encNat encNat)) encB encNat encNat :=
  Proc.ask (fun (_, _, i) => (false, i)) (fun ((_, r, _), v) => (r + v) % 3)
    (budget_prod (budget_const false) (snd encB (encProd encNat encNat)).snd')
    (budget_natMod (budget_natAdd (fst (encProd encB (encProd encNat encNat)) encNat).snd'.fst'
      (snd _ _)) (budget_const 3))

/-- The remainder of a sum modulo three, with a loop. -/
noncomputable def residue : Proc encB encB encNat encNat :=
  addRound.forRange (false, 0) (fun _ => 0) (fun _ => 0) (fun q => q.2)
    (budget_const 0) (budget_const 0) (snd encBool encNat) (fun _ _ r => r < 3)
    (fun _ => by norm_num) (fun _ _ _ _ _ _ _ h => by
      obtain ⟨v, rfl⟩ := h
      exact Nat.mod_lt _ (by norm_num))

/-- The system of the loop: a summand is the remainder of its index modulo two. -/
@[expose] noncomputable def residues : ProcSystem encUnary encB encB encNat encUnit where
  κ := Unit
  finite := inferInstance
  kind q := if q.1 then some () else none
  proc _ := residue.raw
  leaf := fun (((q, _), s), _) => (q.2 % 2, s)
  par := fun ((q, _), _) => q
  kind_space := budget_ite (encB := encSilentOption (encFinite Unit)) (fst encBool encNat)
    (budget_const (some ())) (budget_const none)
  leaf_space := budget_prod (budget_natMod leafRegs_space.fst'.snd' (budget_const 2))
    leafRegs_space.snd'
  par_space := request_space

/-- A frame that the loop saves holds a remainder and an index below the bound. -/
theorem length_residue {n : ℕ} {z : residue.Z} {q : Bool × ℕ} (h : residue.Saves (true, n) z q) :
    (∃ i ≤ n, q = (false, i)) ∧ (residue.enc z).length ≤ 2 * (encNat n).length + 20 := by
  obtain ⟨r, i, -, hi, hr, h⟩ := Proc.saves_forRange_cases h
  have hin : i ≤ n := Nat.le_of_lt hi
  have hi' := length_encNat_mono hin
  have hr' : (encNat r).length ≤ 2 := by
    rw [length_encNat_eq_size]
    exact Nat.size_le.2 (lt_trans hr (by norm_num))
  rcases h with ⟨hq, h⟩ | ⟨z', h', h⟩
  · exact ⟨⟨0, Nat.zero_le _, hq⟩, h.le.trans (by omega)⟩
  · have hz : (addRound.enc z').length = 0 := rfl
    exact ⟨⟨i, hin, h'⟩, h.le.trans (by omega)⟩

/-- The length of the frames of the system of the loop. -/
theorem length_residues {b : Bool} {n : ℕ} (z : Option (Σ _ : Unit, residue.Z)) {m : ℕ}
    (hz : ∀ u z', z = some ⟨u, z'⟩ → (residue.enc z').length ≤ m) :
    (encProd encB (encSilentOption (Cslib.Encoding.encSigma (encFinite Unit) fun _ => residue.enc))
      ((b, n), z)).length ≤ 2 * (encNat n).length + m + 20 := by
  have hb : (encBool b).length = 1 := by cases b <;> rfl
  have ho : (encSilentOption (Cslib.Encoding.encSigma (encFinite Unit) fun _ => residue.enc)
      z).length ≤ m + 10 := by
    rcases z with _ | ⟨u, z⟩
    · simp [encSilentOption_none]
    · have h₄ := length_encFinite_lt u
      rw [Nat.card_eq_one_iff_unique.2 ⟨inferInstance, inferInstance⟩] at h₄
      have h₅ : (Cslib.Encoding.encSigma (encFinite Unit) (fun _ => residue.enc) ⟨u, z⟩).length =
        2 * (encFinite Unit u).length + 1 + (residue.enc z).length :=
          Cslib.Encoding.length_encSigma ..
      have := hz u z rfl
      rw [encSilentOption_some, List.length_cons, h₅]
      omega
  rw [length_encProd, length_encProd]
  dsimp only
  omega

/-- **The run of the loop in the system.** The type of its frames is infinite, and only those that
are saved have to be short. -/
theorem calls_residues (n : ℕ) : Calls residues.body residues.encFrame encUnit n
    (4 * (encNat n).length + 40) [] ((((true, n), none), none), ()) (4 * (encNat n).length + 41)
      ((residue.script (true, n)).run (fun q s => (q.2 % 2, s)) ()) := by
  refine residues.calls_proc (q := (true, n)) (k := ()) (p := (true, n)) (Inv := fun _ => True)
    rfl rfl (p₀ := residue) rfl ((length_residues none (m := 0) (by simp)).trans (by omega))
    (fun z q' hz => ?_) (fun _ _ => Nat.zero_le _) (fun z q' s hz _ => ⟨trivial, 0, ?_, ?_⟩) trivial
  · exact (length_residues (some ⟨(), z⟩) (m := 2 * (encNat n).length + 20) (by
      rintro u z' ⟨⟩
      exact (length_residue hz).2)).trans (by omega)
  · have h := length_residues (b := true) (n := n) (some ⟨(), z⟩)
      (m := 2 * (encNat n).length + 20) (by
        rintro u z' ⟨⟩
        exact (length_residue hz).2)
    have h' : (residues.encFrame ((true, n), some ⟨(), z⟩)).length ≤ _ := h
    omega
  · obtain ⟨⟨i, hi, rfl⟩, -⟩ := length_residue hz
    have hi' := length_encNat_mono hi
    exact residues.calls_leaf (q := (false, i)) rfl
      ((length_residues none (m := 0) (by simp)).trans (by omega)) (Nat.zero_le _)

/-! ### A recursion -/

/-- The requests: a level and the index of a gate at this level. -/
abbrev Req : Type := ℕ × ℕ

/-- The encoding of the requests. -/
abbrev encReq : Req ↪ List Bool := encProd encNat encNat

/-- The value of a gate. The inputs are the parities of their indices. -/
@[expose] def tree : ℕ → ℕ → Bool
  | 0, i => decide (i % 2 = 1)
  | l + 1, i => !(tree l (2 * i) && tree l (2 * i + 1))

/-- The first operand of a gate. -/
@[expose] noncomputable def first : Proc encReq encReq encBool encBool :=
  Proc.ask (fun (l, i) => (l - 1, 2 * i)) (fun x => x.2)
    (by
      have hl := budget_natSub (fst encNat encNat) (budget_const 1)
      have hi := budget_natMul (budget_const 2) (snd encNat encNat)
      exact budget_prod hl hi)
    (snd encReq encBool)

/-- The value of a gate from its first operand. -/
@[expose] noncomputable def second : Proc (encProd encReq encBool) encReq encBool encBool :=
  Proc.ask (fun ((l, i), _) => (l - 1, 2 * i + 1)) (fun ((_, b), b') => !(b && b'))
    (by
      have hq := fst encReq encBool
      exact budget_prod (budget_natSub hq.fst' (budget_const 1))
        (budget_natAdd (budget_natMul (budget_const 2) hq.snd') (budget_const 1)))
    (by
      have hb := (fst (encProd encReq encBool) encBool).snd'
      exact budget_boolNot (budget_boolAnd hb (snd _ _)))

/-- The value of a gate from those of its operands. -/
@[expose] noncomputable def gate : Proc encReq encReq encBool encBool := first.seq second (0, 0)

/-- The system of the gates; an input is a leaf. -/
@[expose] noncomputable def gates : ProcSystem encUnary encReq encReq encBool encUnit where
  κ := Unit
  finite := inferInstance
  kind q := if q.1 = 0 then none else some ()
  proc _ := gate.raw
  leaf := fun (((q, _), s), _) => (decide (q.2 % 2 = 1), s)
  par := fun ((q, _), _) => q
  kind_space := by
    have h := budget_ite (budget_natIsZero (fst encNat encNat))
      (budget_const (encB := encSilentOption (encFinite Unit)) none) (budget_const (some ()))
    exact h.of_enc_eq fun q => by simp
  leaf_space := budget_prod (budget_natEq (budget_natMod leafRegs_space.fst'.snd' (budget_const 2))
    (budget_const 1)) leafRegs_space.snd'
  par_space := request_space

/-- The encoding of the frames of the gates. -/
noncomputable abbrev encZ : (Σ _ : Unit, gate.Z) ↪ List Bool :=
  Cslib.Encoding.encSigma (encFinite Unit) fun _ => gate.enc

theorem length_gate (z : gate.Z) : (gate.enc z).length ≤ 10 := by
  change Unit ⊕ Bool × Option Unit at z
  change (encSum encUnit (encProd encBool (encSilentOption encUnit)) z).length ≤ 10
  rcases z with z | ⟨b, _ | z⟩ <;>
    simp [encSum_inl, encSum_inr, encSilentOption_some, encSilentOption_none]

/-- The length of the frames of the depth `D`. -/
theorem length_frame {D n i : ℕ} (hn : n ≤ D) (hi : i < 2 ^ D) (z : Option (Σ _ : Unit, gate.Z)) :
    (encProd encReq (encSilentOption encZ) ((n, i), z)).length ≤ 6 * D + 30 := by
  have h₁ : (encNat n).length ≤ D := (length_encNat_le_self n).trans hn
  have h₂ : (encNat i).length ≤ D := by
    rw [length_encNat_eq_size]
    exact Nat.size_le.2 hi
  have hz : (encSilentOption encZ z).length ≤ 25 := by
    rcases z with _ | ⟨u, z⟩
    · simp [encSilentOption_none]
    · have h₃ := length_gate z
      have h₄ := length_encFinite_lt u
      rw [Nat.card_eq_one_iff_unique.2 ⟨inferInstance, inferInstance⟩] at h₄
      have h₅ : (encZ ⟨u, z⟩).length = 2 * (encFinite Unit u).length + 1 + (gate.enc z).length :=
        Cslib.Encoding.length_encSigma ..
      rw [encSilentOption_some, List.length_cons, h₅]
      omega
  rw [length_encProd, length_encProd]
  dsimp only
  omega

/-- The script of a gate. -/
theorem run_gate (n i : ℕ) : (gate.script (n + 1, i)).run (fun q s => (tree q.1 q.2, s)) () =
    (tree (n + 1) i, ()) := rfl

/-- The frames of a gate make the requests of its operands, and an empty one. -/
theorem saves_gate {n i : ℕ} {z : gate.Z} {q : Req} (h : gate.Saves (n + 1, i) z q) :
    q = (n, 2 * i) ∨ q = (n, 2 * i + 1) ∨ q = (0, 0) := by
  rcases z with z | ⟨b, z⟩
  · exact .inl h
  · obtain ⟨-, ⟨-, h⟩ | ⟨z, -, h⟩⟩ := h
    · exact .inr (.inr h)
    · exact .inr (.inl h)

/-- **The run of a gate.** -/
theorem calls_tree (D : ℕ) : ∀ (n i : ℕ) (l : List gates.Frame), n ≤ D → i < 2 ^ (D - n) →
    Calls gates.body gates.encFrame encUnit D (6 * D + 30) l ((((n, i), none), none), ())
      (n * (6 * D + 31)) (tree n i, ()) := by
  intro n
  induction n with
  | zero =>
    intro i l _ hi
    exact gates.calls_leaf (q := (0, i)) rfl
      (length_frame (Nat.zero_le _) (by simpa using hi) none) (Nat.zero_le _)
  | succ n ih =>
    intro i l hn hi
    have hD : i < 2 ^ D := hi.trans_le (Nat.pow_le_pow_right two_pos (by omega))
    have hpow : 2 ^ (D - n) = 2 ^ (D - (n + 1)) * 2 := by
      rw [← pow_succ]; congr 1; omega
    rw [← run_gate]
    refine gates.calls_proc (q := (n + 1, i)) (k := ()) (p := (n + 1, i)) (Inv := fun _ => True)
      (oracle := fun q s => (tree q.1 q.2, s)) rfl rfl (p₀ := gate) rfl
      (length_frame hn hD none) (fun z _ _ => length_frame hn hD (some ⟨(), z⟩))
      (fun _ _ => Nat.zero_le _) ?_ trivial
    intro z q' s hz _
    refine ⟨trivial, n * (6 * D + 31), ?_, ?_⟩
    · have h : (gates.encFrame ((n + 1, i), some ⟨(), z⟩)).length ≤ _ :=
        length_frame hn hD (some ⟨(), z⟩)
      rw [Nat.add_mul]
      omega
    · rcases saves_gate hz with rfl | rfl | rfl
      · exact ih _ _ (by omega) (by omega)
      · exact ih _ _ (by omega) (by omega)
      · exact (gates.calls_leaf (q := (0, 0)) rfl
          (length_frame (Nat.zero_le _) (by positivity) none) (Nat.zero_le _))

/-- **The value of a tree** of depth `n` in quadratic space. -/
theorem tree_space :
    ComputableInSpaceWithOutput (fun n => (tree n 0, ())) encUnary (encProd encBool encUnit)
    fun n => n + (6 * n + 30) + n * (6 * n + 31) + Nat.log2 (encUnary n).length := by
  have hinit : ComputableInSpaceWithOutput (fun n : ℕ => (((n, 0) : Req), ())) encUnary
      (encProd encReq encUnit) fun n => n :=
    budget_prod (budget_prod (budget_unaryToNat ((budget_id (.refl _)).mono_le fun n => by simp))
      (budget_const 0)) (budget_const ())
  exact gates.computableInSpace (init := fun n => ((n, 0), ())) (W := fun n => 6 * n + 30)
    (B := fun n => n * (6 * n + 31)) (b := 1) hinit (fun v => by cases v <;> rfl)
    fun n => calls_tree n n 0 [] le_rfl (by positivity)

private noncomputable def awaitTrue : RawProc encUnit encUnit encBool encBool where
  Z := Unit
  enc := encUnit
  start _ := ()
  view x := if x.2.2.getD false then .inr true else .inl ((), ())
  Saves _ _ _ := True
  start_space := budget_const ()
  view_space := of_finite _

-- The first reply can be false, so the procedure makes a second request.
example : awaitTrue.RunsTo () (fun _ (n : ℕ) => (decide (0 < n), n + 1))
    ((), none) 0 (true, 2) := by
  refine .ask (z := ()) (q := ()) rfl trivial ?_
  refine .ask (z := ()) (q := ()) rfl trivial ?_
  exact .ret rfl

section VariableAnswers

private abbrev encNatFrame := encProd encBool encNat
private abbrev encNatControl := encProd encNatFrame (encSilentOption encNat)
private abbrev encNatRegs :=
  encProd (encProd encNatControl (encList encNatFrame)) encUnit
private abbrev encNatResult :=
  encProd (encSum (encProd encNatFrame encNatFrame) encNat) encUnit

private def numericBody :
    ((((Bool × ℕ) × Option ℕ) × List (Bool × ℕ)) × Unit) × ℕ →
      (((Bool × ℕ) × (Bool × ℕ)) ⊕ ℕ) × Unit
  | (((((flag, n), answer), _), _), _) =>
    let value := if flag then
      answer.elim (Sum.inl ((true, n), (false, n))) Sum.inr
    else .inr n
    (value, ())

private theorem numericBody_space :
    ComputableInSpaceWithOutput numericBody (encProd encNatRegs encNat) encNatResult
      fun (reg, a) => (encNatRegs reg).length + Nat.log2 (encNat a).length := by
  have hr := budget_registers (encR := encNatRegs) (encA := encNat) (.refl _)
  have hc := hr.fst'.fst'
  have hf := hc.fst'
  have hv := hf.snd'
  have ho := hc.snd'
  have hcall := budget_sumInl (encC := encNat)
    (budget_prod hf (budget_prod (budget_const (encB := encBool) false) hv))
  have hresume := budget_sumInr (encB := encProd encNatFrame encNatFrame)
    (budget_optionGetD 0 ho)
  have hreturn := budget_sumInr (encB := encProd encNatFrame encNatFrame) hv
  refine (budget_prod (budget_ite hf.fst' (budget_ite (budget_optionIsSome ho) hresume hcall)
    hreturn) (budget_const (encB := encUnit) ())).of_enc_eq ?_
  rintro ⟨⟨⟨⟨⟨flag, n⟩, answer⟩, _⟩, _⟩, _⟩
  cases flag <;> cases answer <;> rfl

private theorem numericCalls (n : ℕ) : Calls numericBody encNatFrame encUnit n
    (3 + (encNat n).length) [] (((true, n), none), ()) (4 + (encNat n).length) (n, ())
    (fun v => v = n) := by
  have hf (flag : Bool) : (encNatFrame (flag, n)).length ≤ 3 + (encNat n).length := by
    simp [encNatFrame, encBool_apply]
    omega
  refine .call (r₁ := (n, ())) (n₁ := 0) (n₂ := 0) rfl (hf true) (Nat.zero_le _)
    (.ret rfl (hf false) (Nat.zero_le _) rfl) (.ret rfl (hf true) (Nat.zero_le _) rfl) ?_
    (Nat.zero_le _)
  have := hf true
  omega

-- A child can return a binary word of input-dependent length, and its caller reads that answer.
example : ComputableInSpaceWithOutput (fun n => (n, ())) encNat (encProd encNat encUnit)
    fun n => 4 * (encNat n).length + 7 + Nat.log2 (encNat n).length := by
  have hi :
    ComputableInSpaceWithOutput (fun n => ((true, n), ())) encNat (encProd encNatFrame encUnit)
      fun n => (encNat n).length :=
    budget_prod (budget_prod (budget_const true) (budget_id (.refl _))) (budget_const ())
  have h := recWithCalls (b := fun n => (encNat n).length) hi numericBody_space
    (fun a v (h : v = a) => h ▸ le_rfl) numericCalls
  exact h.mono_le fun _ => by omega

end VariableAnswers

end CslibFrontierTests.Procedures
