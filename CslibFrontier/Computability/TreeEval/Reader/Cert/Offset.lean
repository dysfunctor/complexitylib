/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.TreeEval.Reader.Encode
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpaceLib
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatPower
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.Space
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Bool

/-!
# Offsets of nodes within linear work space

The offset of the node at a path is a fold over the path from the root: a step adds the length of
a table and, to the right child, the length of the body of the left one. With the lengths computed
by iteration, and the path read off the stack, it is computable within work space linear in
the encoded stack, the height and the value length.

## Main results

* `Cslib.TreeEval.Reader.foldl_pathStep`: the offset as a fold over the path.
* `Cslib.TreeEval.Reader.pathOffset_inSpace`: the offset within linear work space.
-/

@[expose] public section

namespace Cslib.TreeEval

namespace Reader

open Turing MultiTapeTM ComputableInSpaceWithOutput Iter

private theorem bodyLength_add_tableLength_le (ℓ d : ℕ) :
    bodyLength ℓ d + tableLength ℓ ≤ 2 ^ d * (ℓ + tableLength ℓ) := by
  induction d with
  | zero => simp [bodyLength]
  | succ d ih => rw [bodyLength, pow_succ]; nlinarith

/-! ### Folding over the path -/

/-- A step of the offset along a path from the root, on the height left and the sum. -/
def pathStep (ℓ : ℕ) (s : ℕ × ℕ) (b : Bool) : ℕ × ℕ :=
  if s.1 = 0 then s else (s.1 - 1, s.2 + tableLength ℓ + if b then bodyLength ℓ (s.1 - 1) else 0)

/-- **The offset as a fold over the path**: folding `pathStep ℓ` over `P` from the height `d` and
the sum `acc` gives the height `d - P.length` and the sum `acc + pathOffset ℓ d P`. -/
theorem foldl_pathStep (ℓ : ℕ) (P : List Bool) :
    ∀ d acc, P.foldl (pathStep ℓ) (d, acc) = (d - P.length, acc + pathOffset ℓ d P) := by
  induction P with
  | nil => intro d acc; simp [pathOffset]
  | cons b P ih =>
    intro d acc
    rcases d with _ | d
    · rw [List.foldl_cons, pathStep]
      simp only [↓reduceIte, ih]
      cases P <;> simp [pathOffset]
    · rw [List.foldl_cons, pathStep]
      simp only [show d + 1 ≠ 0 by omega, ↓reduceIte, ih]
      simp only [Nat.add_sub_cancel, pathOffset, List.length_cons, Prod.mk.injEq]
      constructor <;> omega

theorem path_eq_reverse (st : List Frame) : path st = (st.map Frame.dir).reverse := by
  induction st with
  | nil => rfl
  | cons fr st ih => simp [path_cons, ih]

theorem foldl_cons_dir (st : List Frame) (acc : List Bool) :
    st.foldl (fun acc fr => fr.dir :: acc) acc = (st.map Frame.dir).reverse ++ acc := by
  induction st generalizing acc with
  | nil => rfl
  | cons fr st ih => simp [ih]

private theorem pathOffset_le_bodyLength (ℓ : ℕ) (P : List Bool) :
    ∀ d, pathOffset ℓ d P ≤ bodyLength ℓ d := by
  induction P with
  | nil => intro d; simp [pathOffset]
  | cons b P ih =>
    intro d
    rcases d with _ | d
    · simp [pathOffset]
    · simp only [pathOffset, bodyLength]
      have := ih d
      split_ifs <;> omega

/-! ### Certificates -/


private theorem length_encNat_pow_four (k : ℕ) : (encNat (4 ^ k)).length ≤ 2 * k + 1 := by
  have h : 4 ^ k = 2 ^ (2 * k) := by rw [pow_mul]; norm_num
  rw [length_encNat_eq_size]
  refine Nat.size_le.mpr ?_
  rw [h]
  exact Nat.pow_lt_pow_right (by norm_num) (by omega)

theorem length_tableLength_le (ℓ : ℕ) : (encNat (tableLength ℓ)).length ≤ 3 * ℓ + 1 := by
  have h₁ := length_encNat_mul_le (4 ^ ℓ) ℓ
  have h₂ := length_encNat_pow_four ℓ
  have h₃ := length_encNat_le_self ℓ
  rw [tableLength]; omega

/-- **The length of a table**, `4^ℓ * ℓ` from `ℓ`. -/
theorem tableLength_inSpace :
    ComputableInSpaceWithOutput tableLength encNat encNat fun ℓ => 4096 * (ℓ + 1) := by
  have hl : (fun ℓ => (encNat ℓ).length) ≼ fun ℓ => 1024 * (ℓ + 1) :=
    .of_le fun ℓ => by have := length_encNat_le_self ℓ; omega
  have hid := budget_id hl
  have hstep : ComputableInSpaceWithOutput (fun x : ℕ => x * 4) encNat encNat
      fun x => 64 * ((encNat x).length + 1) := by
    have : (fun x => (encNat x).length) ≼ fun x => 64 * ((encNat x).length + 1) :=
      .of_le fun _ => by omega
    space
  have h := iterate (n := fun ℓ : ℕ => ℓ) hid
    (budget_const (Bs := fun ℓ => (encNat ℓ).length) (encB := encNat) 1) hstep
    (Q := fun ℓ => 64 * (2 * ℓ + 2)) (B := fun ℓ => 2 * ℓ + 1)
    (fun ℓ k hk => by rw [mul_right_iterate_apply_one]; have := length_encNat_pow_four k; omega)
    (fun ℓ k hk => by rw [mul_right_iterate_apply_one]; have := length_encNat_pow_four k; omega)
  have hl' : (fun ℓ => 1024 * (ℓ + 1)) ≼ fun ℓ => 4096 * (ℓ + 1) := .of_le fun _ => by omega
  refine (budget_comp_lin natMul (linear_mul _) (budget_prod (h.mono_le fun ℓ => ?_)
    (hid.weaken hl'))).of_enc_eq fun ℓ => by rw [mul_right_iterate_apply_one]; rfl
  have := length_encNat_le_self ℓ; omega

private theorem length_bodyLength_le (ℓ k : ℕ) :
    (encNat (bodyLength ℓ k)).length ≤ k + 4 * ℓ + 4 := by
  have h₁ := length_encNat_mono
    ((Nat.le_add_right _ _).trans (bodyLength_add_tableLength_le ℓ k))
  have h₂ := length_encNat_mul_le (2 ^ k) (ℓ + tableLength ℓ)
  have h₃ := length_encNat_two_pow k
  have h₄ := length_encNat_add_le_add ℓ (tableLength ℓ)
  have h₅ := length_tableLength_le ℓ
  have h₆ := length_encNat_le_self ℓ
  omega

/-- A step of the lengths of bodies, on `(G, b)`. -/
private def bodyStep (q : ℕ × ℕ) : ℕ × ℕ := (q.1, q.1 + 2 * q.2)

private theorem iterate_bodyStep (ℓ k : ℕ) :
    bodyStep^[k] (tableLength ℓ, ℓ) = (tableLength ℓ, bodyLength ℓ k) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih]; rfl

/-- **The length of the body of a subtree**, `bodyLength ℓ e` from `(ℓ, e)`. -/
private theorem bodyLength_inSpace :
    ComputableInSpaceWithOutput (fun q : ℕ × ℕ => bodyLength q.1 q.2) (encProd encNat encNat) encNat
      fun q => 65536 * (q.1 + q.2 + 1) := by
  have hl : (fun q => (encProd encNat encNat q).length) ≼ fun q => 4096 * (q.1 + q.2 + 1) :=
    .of_le fun q => by
      have := length_encNat_le_self q.1
      have := length_encNat_le_self q.2
      enc_len
  have hstep : ComputableInSpaceWithOutput bodyStep (encProd encNat encNat) (encProd encNat encNat)
      fun q => 64 * ((encProd encNat encNat q).length + 1) := by
    have hl₀ : (fun q => (encProd encNat encNat q).length) ≼
        fun q => 64 * ((encProd encNat encNat q).length + 1) := .of_le fun _ => by omega
    space [bodyStep]
  have hG := budget_comp tableLength_inSpace ((fst encNat encNat).weaken hl)
    (.of_le_linear 1 0 fun q => by omega)
  have hinit := budget_prod hG ((fst encNat encNat).weaken hl)
  have hlen (q : ℕ × ℕ) (k : ℕ) (hk : k ≤ q.2) :
      (encProd encNat encNat (bodyStep^[k] (tableLength q.1, q.1))).length ≤
        16 * (q.1 + q.2 + 1) := by
    rw [iterate_bodyStep, length_encProd]
    have := length_tableLength_le q.1
    have := length_bodyLength_le q.1 k
    dsimp only
    omega
  have h := iterate (n := fun q : ℕ × ℕ => q.2) ((snd encNat encNat).weaken hl) hinit hstep
    (Q := fun q => 64 * (16 * (q.1 + q.2 + 1) + 1)) (B := fun q => 16 * (q.1 + q.2 + 1))
    (fun q k hk => by have := hlen q k hk; omega) hlen
  refine (snd' h).mono_le (fun q => ?_) |>.of_enc_eq fun q => by rw [iterate_bodyStep]
  have := length_encNat_le_self q.2
  omega

/-! ### Frames -/

/-- The encoding of tuples of frames. -/
abbrev encFrameTuple : ℕ × Fin 4 × Bool × Fin 3 ↪ List Bool :=
  encProd encNat (encFinEnum (Fin 4 × Bool × Fin 3))

theorem encFrame_apply (fr : Frame) : encFrame fr = encFrameTuple (Frame.equiv fr) := rfl

/-- **A function of the finite fields of a frame.** -/
theorem frameFinite_inSpace {β : Type} {encB : β ↪ List Bool} (g : Fin 4 × Bool × Fin 3 → β) :
    ComputableInSpaceWithOutput (fun fr : Frame => g (Frame.equiv fr).2) encFrame encB
      fun fr => (encFrame fr).length :=
  (budget_finite (encC := encB) g (snd encNat (encFinEnum (Fin 4 × Bool × Fin 3)))).of_encIn_eq
    Frame.equiv fun _ => rfl

/-- The round of a frame. -/
theorem round_inSpace :
    ComputableInSpaceWithOutput (fun fr : Frame => fr.round) encFrame encNat
      fun fr => (encFrame fr).length :=
  (fst encNat (encFinEnum (Fin 4 × Bool × Fin 3))).of_encIn_eq Frame.equiv fun _ => rfl

/-! ### The offset of the node at the path of a stack -/

private theorem three_mul_length_le (st : List Frame) : 3 * st.length ≤
    (encList encFrame st).length := by
  induction st with
  | nil => simp
  | cons fr st ih =>
    have : 1 ≤ (encFrame fr).length := by enc_len [encFrame_apply]
    rw [length_encList] at ih ⊢
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    omega

theorem dirs_inSpace :
    ComputableInSpaceWithOutput (fun st : List Frame => st.foldl (fun acc fr => fr.dir :: acc) [])
      (encList encFrame) (encList encBool) fun st => 64 * ((encList encFrame st).length + 1) := by
  have hstep : ComputableInSpaceWithOutput (fun q : List Bool × Frame => q.2.dir :: q.1)
      (encProd (encList encBool) encFrame) (encList encBool)
      fun q => 2 * ((encProd (encList encBool) encFrame q).length + 1) := by
    have : ComputableInSpaceWithOutput Frame.dir encFrame encBool fun fr => (encFrame fr).length :=
      frameFinite_inSpace fun y => y.1.val % 2 == 1
    space
  have hlen (st : List Frame) (i : ℕ) :
      (encList encBool ((st.take i).foldl (fun acc fr => fr.dir :: acc) [])).length ≤
        (encList encFrame st).length := by
    rw [foldl_cons_dir, List.append_nil, length_encList_reverse, length_encList_encBool,
      List.length_map]
    exact (Nat.mul_le_mul_left 3 (List.length_take_le' i st)).trans (three_mul_length_le st)
  have h := foldl (encL := encList encFrame) (list := fun st : List Frame => st)
    (init := fun _ => ([] : List Bool)) (step := fun acc fr => fr.dir :: acc)
    (of_inO (ComputableInOWithOutput.of_eq (f := id) fun _ => rfl))
    (budget_const (Bs := fun st => (encList encFrame st).length) []) hstep
    (Q := fun st => 2 * (3 * (encList encFrame st).length + 2))
    (B := fun st => (encList encFrame st).length)
    (fun st i hi => by
      have h₁ := hlen st i
      have h₂ := length_le_encList_of_mem encFrame (List.getElem_mem hi)
      enc_len)
    (fun st i _ => hlen st i)
  exact h.mono_le fun st => by omega

/-- A step of the offset along a path, with the value length in the state. -/
private def pathStep' (q : ℕ × ℕ × ℕ) (b : Bool) : ℕ × ℕ × ℕ := (q.1, pathStep q.1 q.2 b)

private theorem foldl_pathStep' (ℓ : ℕ) (P : List Bool) (s : ℕ × ℕ) :
    P.foldl pathStep' (ℓ, s) = (ℓ, P.foldl (pathStep ℓ) s) := by
  induction P generalizing s with
  | nil => rfl
  | cons b P ih => rw [List.foldl_cons, List.foldl_cons, pathStep', ih]

/-- Step accumulator `(valLen, height, acc)` for folding a TreeEval path offset. -/
private structure PathStepState where
  /-- Encoded value bit-length `ℓ`. -/
  valLen : ℕ
  /-- Remaining subtree height `d`. -/
  height : ℕ
  /-- Accumulated bit offset along the path prefix. -/
  acc : ℕ

/-- Private right-nested `encProd` framing for `PathStepState`: binary `valLen`, `height`, and
`acc` (`encNat`) in field order, matching `encNat3` bit-for-bit. -/
private enc_structure encPathStepState : PathStepState where
  valLen : encNat, height : encNat, acc : encNat

private theorem pathStep'_inSpace :
    ComputableInSpaceWithOutput (fun q : (ℕ × ℕ × ℕ) × Bool => pathStep' q.1 q.2)
      (encProd encNat3 encBool) encNat3
      fun q => 2 ^ 20 * (q.1.1 + q.1.2.1 + (encProd encNat3 encBool q).length + 1) := by
  let encIn := encProd encPathStepState encBool
  let Bs (q : PathStepState × Bool) :=
    2 ^ 20 * (q.1.valLen + q.1.height + (encIn q).length + 1)
  have hl : (fun q => (encIn q).length) ≼ Bs := .of_le fun _ => by dsimp only [Bs]; omega
  have hG := budget_comp tableLength_inSpace (f := fun q : PathStepState × Bool => q.1.valLen)
    (Bs := Bs) (by space) (.of_le_linear 1 0 fun q => by dsimp only [Bs]; omega)
  have hB := budget_comp bodyLength_inSpace
    (f := fun q : PathStepState × Bool => (q.1.valLen, q.1.height - 1)) (Bs := Bs) (by space)
    (.of_le_linear 1 0 fun q => by dsimp only [Bs]; omega)
  have hstruct : ComputableInSpaceWithOutput
      (fun q : PathStepState × Bool => pathStep' (q.1.valLen, q.1.height, q.1.acc) q.2)
      encIn encNat3 Bs := by
    space [pathStep', pathStep]
  exact hstruct.of_encIn_eq (encIn' := encProd encNat3 encBool)
    (fun q : (ℕ × ℕ × ℕ) × Bool => ((⟨q.1.1, q.1.2.1, q.1.2.2⟩ : PathStepState), q.2))
    fun _ => rfl

private theorem length_pathOffset_le (ℓ d : ℕ) (P : List Bool) :
    (encNat (pathOffset ℓ d P)).length ≤ d + 4 * ℓ + 4 :=
  (length_encNat_mono (pathOffset_le_bodyLength ℓ P d)).trans
    (length_bodyLength_le ℓ d)

/-- Parameter pair `(valLen, height)` for computing a TreeEval node offset from a path. -/
private structure PathOffsetParams where
  /-- Encoded value bit-length `ℓ`. -/
  valLen : ℕ
  /-- Tree height `d`. -/
  height : ℕ

/-- Private right-nested `encProd` framing for `PathOffsetParams`: binary `valLen` and `height`
(`encNat`) in field order, matching `encProd encNat encNat` bit-for-bit. -/
private enc_structure encPathOffsetParams : PathOffsetParams where
  valLen : encNat, height : encNat

/-- **The offset of the node at a path**, `pathOffset ℓ d P` from `((ℓ, d), P)`. -/
theorem pathOffset_inSpace :
    ComputableInSpaceWithOutput (fun q : (ℕ × ℕ) × List Bool => pathOffset q.1.1 q.1.2 q.2)
      (encProd (encProd encNat encNat) (encList encBool)) encNat
      fun q => 2 ^ 30 * (q.1.1 + q.1.2 +
        (encProd (encProd encNat encNat) (encList encBool) q).length + 1) := by
  let encIn := encProd encPathOffsetParams (encList encBool)
  let Bs (q : PathOffsetParams × List Bool) :=
    2 ^ 22 * (q.1.valLen + q.1.height + (encIn q).length + 1)
  have hl : (fun q => (encIn q).length) ≼ Bs := .of_le fun _ => by dsimp only [Bs]; omega
  have hinit : ComputableInSpaceWithOutput
      (fun q : PathOffsetParams × List Bool => (q.1.valLen, q.1.height, 0))
      encIn encNat3 Bs := by space
  have hstate (q : PathOffsetParams × List Bool) (j : ℕ) :
      (encNat3 ((q.2.take j).foldl pathStep' (q.1.valLen, q.1.height, 0))).length ≤
        8 * (q.1.valLen + q.1.height + 1) := by
    rw [foldl_pathStep', foldl_pathStep]
    have h₁ := length_pathOffset_le q.1.valLen q.1.height (q.2.take j)
    have h₂ := length_encNat_le_self q.1.valLen
    have h₃ := length_encNat_le_self (q.1.height - (q.2.take j).length)
    enc_len [zero_add] at *
  have h := foldl (encL := encList encBool) (list := fun q : PathOffsetParams × List Bool => q.2)
    (step := pathStep') (by space) hinit
    pathStep'_inSpace
    (Q := fun q => 2 ^ 20 * (q.1.valLen + q.1.height + 2 * (8 * (q.1.valLen + q.1.height + 1)) +
      4 + 1))
    (B := fun q => 8 * (q.1.valLen + q.1.height + 1))
    (fun q i hi => by
      have h₁ := hstate q i
      rw [foldl_pathStep', foldl_pathStep] at h₁ ⊢
      enc_len at h₁ ⊢)
    (fun q i _ => hstate q i)
  have hstruct : ComputableInSpaceWithOutput
      (fun q : PathOffsetParams × List Bool => pathOffset q.1.valLen q.1.height q.2)
      encIn encNat fun q => 2 ^ 30 * (q.1.valLen + q.1.height + (encIn q).length + 1) := by
    refine (snd' (snd' h)).mono_le (fun q => ?_) |>.of_enc_eq fun q => by
      rw [foldl_pathStep', foldl_pathStep, zero_add]
    have := length_encNat_le_self q.1.valLen
    dsimp only [Bs, encIn]
    enc_len [encPathOffsetParams_apply, encPathOffsetParamsFields] at *
  exact hstruct.of_encIn_eq (encIn' := encProd (encProd encNat encNat) (encList encBool))
    (fun q : (ℕ × ℕ) × List Bool => ((⟨q.1.1, q.1.2⟩ : PathOffsetParams), q.2))
    fun _ => rfl

end Reader

end Cslib.TreeEval
