/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.TreeEval.Ary.Packed.RawController
public import CslibFrontier.Computability.TreeEval.Reader.Cert.Residue
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Foundations.Data.List.Fold
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.Space

/-!
# Native streamed updates of the flat register bank

Indexed bank updates are streamed with a binary index and an output prefix. No list of indices
is materialized. The budget charges the possible field width of every output cell; the raw
controller's padding guard will bound that charge by the already encoded input bank.
-/

public section

namespace Cslib.TreeEval.Ary.Packed.RawController

open Turing MultiTapeTM ComputableInSpaceWithOutput Reader

/-- Runtime scalar parameters for one bank update: field modulus, register width, target register,
and scalar multiplier. -/
@[ext]
structure BankParams where
  /-- Field modulus `p`. -/
  modulus : ℕ
  /-- Register width (chunks per register) `r`. -/
  width : ℕ
  /-- Target register index `t`. -/
  target : ℕ
  /-- Scalar multiplier or coefficient `c`. -/
  coeff : ℕ

/-- Binary scalar bank-update parameters `(modulus, width, target, coeff)`, framing the first
three fields. -/
enc_structure encBankParams : BankParams where
  modulus : encNat, width : encNat, target : encNat, coeff : encNat

private structure BankPar where
  params : BankParams
  values : List ℕ
  useValues : Bool
  subtract : Bool

private enc_structure encBankPar : BankPar where
  params : encBankParams, values : (encList encNat), useValues : encBool, subtract : encBool

private abbrev encBankAcc : (ℕ × List ℕ) ↪ List Bool := encProd encNat (encList encNat)

private def bankCell (q : BankPar) (k v : ℕ) : ℕ :=
  if q.params.modulus = 0 then v else
    if k / q.params.width = q.params.target then
      q.params.modulus + if q.useValues then
        addMod q.params.modulus v (if q.subtract then
          negMod q.params.modulus
            (mulMod q.params.modulus q.params.coeff (q.values.getD (k % q.params.width) 0))
        else mulMod q.params.modulus q.params.coeff (q.values.getD (k % q.params.width) 0))
      else mulMod q.params.modulus q.params.coeff v
    else v

private def bankFoldStep (q : BankPar) (st : ℕ × List ℕ) (v : ℕ) : ℕ × List ℕ :=
  (st.1 + 1, st.2 ++ [bankCell q st.1 v])

private theorem foldl_bankFoldStep (q : BankPar) (l : List ℕ) (j : ℕ) (out : List ℕ) :
    l.foldl (bankFoldStep q) (j, out) =
      (j + l.length, out ++ l.mapIdx (fun k v => bankCell q (j + k) v)) := by
  induction l generalizing j out with
  | nil => simp
  | cons a l ih =>
    rw [List.foldl_cons, bankFoldStep, ih]
    simp only [List.length_cons, List.mapIdx_cons, Nat.add_right_comm j 1,
      List.append_assoc, List.singleton_append]
    congr 1

private theorem bankCell_length (q : BankPar) (k v : ℕ) :
    (encNat (bankCell q k v)).length ≤ (encNat v).length +
      2 * (encNat q.params.modulus).length + 1 := by
  by_cases hp : q.params.modulus = 0
  · simp [bankCell, hp]
  by_cases hk : k / q.params.width = q.params.target
  · have hres : bankCell q k v < q.params.modulus + q.params.modulus := by
      simp only [bankCell, hp, ↓reduceIte, hk]
      split_ifs <;> simp only [addMod, mulMod] <;>
        exact Nat.add_lt_add_left (Nat.mod_lt _ (Nat.pos_of_ne_zero hp)) _
    have hb := length_encNat_mono hres.le
    have ha := length_encNat_add_le_add q.params.modulus q.params.modulus
    omega
  · simp only [bankCell, hp, hk, ↓reduceIte]
    omega

private theorem length_bankMap (q : BankPar) (l : List ℕ) (j : ℕ) :
    (encList encNat (l.mapIdx (fun k v => bankCell q (j + k) v))).length ≤
      (encList encNat l).length + l.length * (4 * (encNat q.params.modulus).length + 2) := by
  induction l generalizing j with
  | nil => simp
  | cons v l ih =>
    have hc := bankCell_length q j v
    have ht := ih (j + 1)
    simp only [Nat.add_assoc, Nat.add_comm 1] at ht
    simp only [List.mapIdx_cons, encList_cons, List.length_append,
      length_delimit, List.length_cons, Nat.add_zero]
    nlinarith

attribute [local fun_prop] addMod_inSpace mulMod_inSpace negMod_inSpace

private theorem bankFoldStep_inSpace :
    ComputableInSpaceWithOutput (fun a : (BankPar × (ℕ × List ℕ)) × ℕ =>
      bankFoldStep a.1.1 a.1.2 a.2)
      (encProd (encProd encBankPar encBankAcc) encNat) encBankAcc
      (fun a => (encProd (encProd encBankPar encBankAcc) encNat a).length) := by
  space [bankFoldStep, bankCell]

/-- A streamed indexed update charges only the input and the possible field width per cell.
The zero-modulus branch retains the input bank, so malformed parameters do not expand cells. -/
private def bankUpdateSpace (q : BankPar × List ℕ) : ℕ :=
  (encProd encBankPar (encList encNat) q).length +
    q.2.length * ((encNat q.1.params.modulus).length + 1) + 1

private theorem bankMap_inSpace :
    ComputableInSpaceWithOutput (fun q : BankPar × List ℕ => q.2.mapIdx (bankCell q.1))
      (encProd encBankPar (encList encNat)) (encList encNat) bankUpdateSpace := by
  let encIn := encProd encBankPar (encList encNat)
  have hpar := fst encBankPar (encList encNat)
  have hlist := snd encBankPar (encList encNat)
  have hinit : ComputableInSpaceWithOutput (fun _ : BankPar × List ℕ => (0, ([] : List ℕ)))
      encIn encBankAcc (fun q => (encIn q).length) := budget_const (0, [])
  have hstate (q : BankPar × List ℕ) (i : ℕ) (hi : i ≤ q.2.length) :
      (encBankAcc ((q.2.take i).foldl (bankFoldStep q.1) (0, []))).length ≤
        16 * bankUpdateSpace q := by
    rw [foldl_bankFoldStep]
    have hc := length_encNat_le_self (q.2.take i).length
    have hl := length_bankMap q.1 (q.2.take i) 0
    have htake := length_encList_sublist encNat (List.take_sublist i q.2)
    have hn := length_le_length_encList encNat q.2
    have hmul := Nat.mul_le_mul_right (4 * (encNat q.1.params.modulus).length + 2)
      (List.length_take_le i q.2)
    simp only [Nat.zero_add, List.nil_append, encBankAcc, length_encProd] at *
    dsimp only [bankUpdateSpace]
    simp only [length_encProd]
    nlinarith
  have hspace (q : BankPar × List ℕ) (i : ℕ) (hi : i < q.2.length) :
      (encProd (encProd encBankPar encBankAcc) encNat
        ((q.1, (q.2.take i).foldl (bankFoldStep q.1) (0, [])), q.2[i])).length ≤
          128 * bankUpdateSpace q := by
    have hs := hstate q i hi.le
    have hv := length_le_encList_of_mem encNat (List.getElem_mem hi)
    change (encNat q.2[i]).length ≤ (encList encNat q.2).length at hv
    simp only [length_encProd]
    dsimp only [bankUpdateSpace] at hs ⊢
    enc_len at hs ⊢
  have hfold :=
    ComputableInSpaceWithOutput.foldlWith hpar hlist hinit bankFoldStep_inSpace hspace hstate
  refine (snd' hfold).weaken ?_ |>.of_enc_eq ?_
  · refine .of_le_linear 256 256 fun q => ?_
    have hb : (encIn q).length ≤ bankUpdateSpace q := by
      dsimp only [bankUpdateSpace, encIn]
      omega
    have hp := length_le_encProd_left encBankPar (encList encNat) q
    have hl := length_le_encProd_right encBankPar (encList encNat) q
    dsimp only [encIn] at hb ⊢
    omega
  · intro q
    rw [foldl_bankFoldStep]
    simp only [Nat.zero_add, List.nil_append]

/-- Padding each cell by the modulus pays its field width in the actual bank encoding. -/
theorem padded_width_le_encoding (p : ℕ) (bank : List ℕ)
    (hpad : ∀ v ∈ bank, p ≤ v) :
    bank.length * (encNat p).length ≤ (encList encNat bank).length := by
  induction bank with
  | nil => simp
  | cons v bank ih =>
    have hv := length_encNat_mono (hpad v List.mem_cons_self)
    have ht := ih (fun v hv => hpad v (List.mem_cons_of_mem _ hv))
    simp only [List.length_cons, encList_cons, List.length_append, length_delimit]
    nlinarith

private def paddingStep (p : ℕ) (good : Bool) (v : ℕ) : Bool :=
  good && decide (p ≤ v)

private theorem padding_inSpace :
    ComputableInSpaceWithOutput (fun q : BankPar × List ℕ =>
      q.2.all (fun v => decide (q.1.params.modulus ≤ v)))
      (encProd encBankPar (encList encNat)) encBool
      (fun q => (encProd encBankPar (encList encNat) q).length) := by
  let encIn := encProd encBankPar (encList encNat)
  have hpar := encBankParams_modulus_budget
    (encBankPar_params_budget (fst encBankPar (encList encNat)))
  have hlist := snd encBankPar (encList encNat)
  have hinit : ComputableInSpaceWithOutput (fun _ : BankPar × List ℕ => true) encIn encBool
      (fun q => (encIn q).length) := budget_const true
  have hstep : ComputableInSpaceWithOutput
      (fun q : (ℕ × Bool) × ℕ => paddingStep q.1.1 q.1.2 q.2)
      (encProd (encProd encNat encBool) encNat) encBool
      (fun q => (encProd (encProd encNat encBool) encNat q).length) := by space [paddingStep]
  have hp (q : BankPar × List ℕ) : (encNat q.1.params.modulus).length ≤ (encIn q).length :=
    (encBankParams_modulus_length_le q.1.params).trans
      ((encBankPar_params_length_le q.1).trans (length_le_encProd_left encBankPar _ q))
  have hl (q : BankPar × List ℕ) : (encList encNat q.2).length ≤ (encIn q).length :=
    length_le_encProd_right encBankPar (encList encNat) q
  have hspace (q : BankPar × List ℕ) (i : ℕ) (hi : i < q.2.length) :
      (encProd (encProd encNat encBool) encNat
        ((q.1.params.modulus, (q.2.take i).foldl (paddingStep q.1.params.modulus) true),
          q.2[i])).length ≤ 8 * ((encIn q).length + 1) := by
    have hv := length_le_encList_of_mem encNat (List.getElem_mem hi)
    have hb := hp q
    have hc := hl q
    enc_len [List.length_singleton]
  have hstate (q : BankPar × List ℕ) (i : ℕ) (hi : i ≤ q.2.length) :
      (encBool ((q.2.take i).foldl (paddingStep q.1.params.modulus) true)).length ≤ 1 := by simp
  have hfold := ComputableInSpaceWithOutput.foldlWith hpar hlist hinit hstep hspace hstate
  refine hfold.weaken ?_ |>.of_enc_eq ?_
  · refine .of_le_linear 32 32 fun q => ?_
    have hb := hp q
    have hc := hl q
    dsimp only [encIn] at hb hc ⊢
    omega
  · intro q
    unfold paddingStep
    simpa only [Bool.true_and] using congrArg encBool
      (foldl_and_eq_and_all (fun v => decide (q.1.params.modulus ≤ v)) q.2 true).symm

private def checkedBankMap (q : BankPar × List ℕ) : List ℕ :=
  if q.2.all (fun v => decide (q.1.params.modulus ≤ v)) then q.2.mapIdx (bankCell q.1) else q.2

private theorem checkedBankMap_inSpace :
    ComputableInSpaceWithOutput checkedBankMap (encProd encBankPar (encList encNat))
      (encList encNat)
      (fun q => (encProd encBankPar (encList encNat) q).length) := by
  have h := padding_inSpace.ite bankMap_inSpace (snd encBankPar (encList encNat))
  refine h.weaken ?_ |>.of_enc_eq fun _ => rfl
  refine .of_le_linear 8 8 fun q => ?_
  have hl := length_le_encProd_right encBankPar (encList encNat) q
  have hn := length_le_length_encList encNat q.2
  cases hc : q.2.all (fun v => decide (q.1.params.modulus ≤ v)) with
  | false => simp only [Bool.false_eq_true, ↓reduceIte]; omega
  | true =>
    have hw := padded_width_le_encoding q.1.params.modulus q.2
      (fun v hv => of_decide_eq_true (List.all_eq_true.mp hc v hv))
    simp only [↓reduceIte]
    dsimp only [bankUpdateSpace]
    nlinarith

/-- Runtime scalar parameters and flat register bank for a checked scale operation. -/
@[ext]
structure BankArgs where
  /-- Scalar bank-update parameters `(modulus, width, target, coeff)`. -/
  params : BankParams
  /-- Flat padded register bank. -/
  bank : List ℕ

/-- Binary encoding of one scalar bank-update request: framed scalar parameters followed by the
unframed register bank. -/
enc_structure encBankArgs : BankArgs where
  params : encBankParams, bank : (encList encNat)

/-- Runtime scalar parameters, returned vector, and flat register bank for a checked additive or
subtractive bank update. -/
@[ext]
structure VectorBankArgs where
  /-- Scalar bank-update parameters `(modulus, width, target, coeff)`. -/
  params : BankParams
  /-- Returned register values to add or subtract. -/
  values : List ℕ
  /-- Flat padded register bank. -/
  bank : List ℕ

/-- Binary encoding of one returned-vector bank-update request: framed scalar parameters, framed
value vector, and unframed register bank. -/
enc_structure encVectorBankArgs : VectorBankArgs where
  params : encBankParams, values : (encList encNat), bank : (encList encNat)

/-- Check the width charge before scaling. Invalid storage or a zero modulus is unchanged. -/
@[expose] def checkedScaleBank (q : BankArgs) : List ℕ :=
  if q.bank.all (fun v => decide (q.params.modulus ≤ v)) then
    if q.params.modulus = 0 then q.bank
    else scaleBank q.params.modulus q.params.width q.params.target q.params.coeff q.bank
  else q.bank

/-- Check the width charge before adding a returned vector. -/
@[expose] def checkedAddBank (q : VectorBankArgs) : List ℕ :=
  if q.bank.all (fun v => decide (q.params.modulus ≤ v)) then
    if q.params.modulus = 0 then q.bank
    else addBank q.params.modulus q.params.width q.params.target q.params.coeff q.values q.bank
  else q.bank

/-- Check the width charge before subtracting a returned vector. -/
@[expose] def checkedSubBank (q : VectorBankArgs) : List ℕ :=
  if q.bank.all (fun v => decide (q.params.modulus ≤ v)) then
    if q.params.modulus = 0 then q.bank
    else subBank q.params.modulus q.params.width q.params.target q.params.coeff q.values q.bank
  else q.bank

private theorem mapIdx_identity (bank : List ℕ) : bank.mapIdx (fun _ v => v) = bank := by
  apply List.ext_getElem (by simp)
  intro i h₁ h₂
  simp

private theorem mapIdx_bankCell (q : BankPar) (bank : List ℕ) :
    bank.mapIdx (bankCell q) = bank.mapIdx (fun k v =>
      if q.params.modulus = 0 then v else
        if k / q.params.width = q.params.target then
          q.params.modulus + if q.useValues then
            addMod q.params.modulus v (if q.subtract then
              negMod q.params.modulus
                (mulMod q.params.modulus q.params.coeff (q.values.getD (k % q.params.width) 0))
            else mulMod q.params.modulus q.params.coeff (q.values.getD (k % q.params.width) 0))
          else mulMod q.params.modulus q.params.coeff v
        else v) := rfl

/-- Scaling uses native space linear in the encoded arguments, including small zero cells. -/
theorem checkedScaleBank_inSpace :
    ComputableInSpaceWithOutput checkedScaleBank encBankArgs (encList encNat)
      (fun q => (encBankArgs q).length) := by
  refine (budget_comp_linear checkedBankMap_inSpace
    (by space :
      ComputableInSpaceWithOutput (fun q : BankArgs => (⟨q.params, [], false, false⟩, q.bank))
      encBankArgs (encProd encBankPar (encList encNat))
      (fun q => (encBankArgs q).length))).of_enc_eq ?_
  rintro ⟨⟨p, r, t, a⟩, bank⟩
  by_cases hpad : bank.all (fun v => decide (p ≤ v)) = true <;> by_cases hp : p = 0 <;>
    simp [checkedBankMap, mapIdx_bankCell, checkedScaleBank, hpad, hp, mapIdx_identity, scaleBank]

private theorem vectorBank_inSpace (subtract : Bool) :
    ComputableInSpaceWithOutput (fun q : VectorBankArgs =>
      checkedBankMap (⟨q.params, q.values, true, subtract⟩, q.bank))
      encVectorBankArgs (encList encNat) (fun q => (encVectorBankArgs q).length) :=
  budget_comp_linear checkedBankMap_inSpace (by space)

/-- Adding a returned vector has a uniform native linear-space certificate. -/
theorem checkedAddBank_inSpace :
    ComputableInSpaceWithOutput checkedAddBank encVectorBankArgs (encList encNat)
      (fun q => (encVectorBankArgs q).length) := by
  refine (vectorBank_inSpace false).of_enc_eq ?_
  rintro ⟨⟨p, r, t, c⟩, values, bank⟩
  by_cases hpad : bank.all (fun v => decide (p ≤ v)) = true <;> by_cases hp : p = 0 <;>
    simp [checkedBankMap, mapIdx_bankCell, checkedAddBank, hpad, hp, mapIdx_identity, addBank]

/-- Subtracting returned gate values has a uniform native linear-space certificate. -/
theorem checkedSubBank_inSpace :
    ComputableInSpaceWithOutput checkedSubBank encVectorBankArgs (encList encNat)
      (fun q => (encVectorBankArgs q).length) := by
  refine (vectorBank_inSpace true).of_enc_eq ?_
  rintro ⟨⟨p, r, t, c⟩, values, bank⟩
  by_cases hpad : bank.all (fun v => decide (p ≤ v)) = true <;> by_cases hp : p = 0 <;>
    simp [checkedBankMap, mapIdx_bankCell, checkedSubBank, hpad, hp, mapIdx_identity, subBank]

/-- On the actual controller's valid bank the checked scale is its original scale. -/
theorem checkedScaleBank_eq (p d r t a : ℕ) (bank : List ℕ)
    (hbank : validBank p d r bank = true) :
    checkedScaleBank ⟨⟨p, r, t, a⟩, bank⟩ = scaleBank p r t a bank := by
  obtain ⟨hp, _, hpad⟩ := (validBank_eq_true p d r bank).mp hbank
  simp [checkedScaleBank, List.all_eq_true.mpr fun v hv => decide_eq_true (hpad v hv),
    Nat.ne_zero_of_lt hp]

/-- On a valid bank the checked additive update is the actual controller update. -/
theorem checkedAddBank_eq (p d r t c : ℕ) (values bank : List ℕ)
    (hbank : validBank p d r bank = true) :
    checkedAddBank ⟨⟨p, r, t, c⟩, values, bank⟩ = addBank p r t c values bank := by
  obtain ⟨hp, _, hpad⟩ := (validBank_eq_true p d r bank).mp hbank
  simp [checkedAddBank, List.all_eq_true.mpr fun v hv => decide_eq_true (hpad v hv),
    Nat.ne_zero_of_lt hp]

/-- On a valid bank the checked subtractive update is the actual controller update. -/
theorem checkedSubBank_eq (p d r t c : ℕ) (values bank : List ℕ)
    (hbank : validBank p d r bank = true) :
    checkedSubBank ⟨⟨p, r, t, c⟩, values, bank⟩ = subBank p r t c values bank := by
  obtain ⟨hp, _, hpad⟩ := (validBank_eq_true p d r bank).mp hbank
  simp [checkedSubBank, List.all_eq_true.mpr fun v hv => decide_eq_true (hpad v hv),
    Nat.ne_zero_of_lt hp]

/-- The per-cell padding check is itself uniformly native in the binary modulus and bank. -/
theorem bankPadding_inSpace :
    ComputableInSpaceWithOutput (fun q : ℕ × List ℕ => q.2.all (fun v => decide (q.1 ≤ v)))
      (encProd encNat (encList encNat)) encBool
      (fun q => (encProd encNat (encList encNat) q).length) :=
  (budget_comp_linear padding_inSpace
    (by space :
      ComputableInSpaceWithOutput (fun q : ℕ × List ℕ => (⟨⟨q.1, 0, 0, 0⟩, [], false, false⟩, q.2))
      (encProd encNat (encList encNat)) (encProd encBankPar (encList encNat))
      (fun q => (encProd encNat (encList encNat) q).length))).of_enc_eq fun _ => rfl

end Cslib.TreeEval.Ary.Packed.RawController
