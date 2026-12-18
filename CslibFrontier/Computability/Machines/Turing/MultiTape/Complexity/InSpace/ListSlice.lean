/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpaceLib
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunProp
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.NatPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.NatSize
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Quantitative
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.Bounds
import Mathlib.Data.List.GetD
import CslibFrontier.Foundations.Data.Nat.Bits
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible

/-!
# Native reversal and binary slicing of framed lists

Reversal and taking or dropping a binary-counted prefix use space linear in the actual encoded
list and counter. Every intermediate list is a prefix, suffix or reversal of stored input data;
large binary counts never cause a list of that length to be allocated.

## Main results

* `Turing.MultiTapeTM.ComputableInSpaceWithOutput.listReverse`: reverse a framed list.
* `Turing.MultiTapeTM.ComputableInSpaceWithOutput.listDrop`, `.listTake`: slice with a binary
  counter.
* `Turing.MultiTapeTM.ComputableInSpaceWithOutput.bitsDrop`, `.bitsGetD`, `.bitsReverse`: the same
  for a
  plain bit word, and reading one of its bits.
* `Turing.MultiTapeTM.ComputableInSpaceWithOutput.natShiftRight`: right shift by a binary offset.
* `Turing.MultiTapeTM.ComputableInSpaceWithOutput.budget_natModTwoPow`: keep a binary-counted number
  of low bits.
* `Turing.MultiTapeTM.ComputableInSpaceWithOutput.budget_listDrop`, `.budget_listTake`,
  `.budget_bitsLength`, `.budget_bitsGetD`, `.budget_bitsReverse`: `@[fun_prop]` rules for framed
  list slicing and plain bit-word length, indexing and reversal within a fixed budget.
-/

public section

namespace Turing.MultiTapeTM.ComputableInSpaceWithOutput

/-- Reverse a framed list in native space linear in its actual encoded storage. -/
theorem listReverse {α : Type} (enc : α ↪ List Bool) :
    ComputableInSpaceWithOutput List.reverse (encList enc) (encList enc)
      (fun l => (encList enc l).length) := by
  have hstate (l : List α) (i : ℕ) (_hi : i ≤ l.length) :
      (encList enc ((l.take i).foldl (fun acc a => a :: acc) [])).length ≤
        (encList enc l).length := by
    rw [List.foldl_flip_cons_eq_append', List.append_nil, length_encList_reverse]
    exact length_encList_take_le enc l i
  have hspace (l : List α) (i : ℕ) (hi : i < l.length) :
      (encProd (encList enc) enc
        ((l.take i).foldl (fun acc a => a :: acc) [], l[i])).length ≤
          4 * ((encList enc l).length + 1) := by
    have ha := length_le_encList_of_mem enc (List.getElem_mem hi)
    have hs := hstate l i hi.le
    enc_len
  have hfold := ComputableInSpaceWithOutput.foldl (encL := encList enc)
    (of_inO ComputableInDegree.id'.inO_one)
    (budget_const (Bs := fun l => (encList enc l).length) ([] : List α))
    (budget_cons (snd (encList enc) enc) (fst (encList enc) enc)) hspace hstate
  refine hfold.weaken (.of_le_linear 8 8 fun _ => by omega) |>.of_enc_eq fun l => ?_
  simp only [List.foldl_flip_cons_eq_append', List.append_nil]

/-- Drop a binary-counted prefix without allocating storage according to its numeric length. -/
theorem listDrop {α : Type} (enc : α ↪ List Bool) :
    ComputableInSpaceWithOutput (fun q : List α × ℕ => q.1.drop q.2)
      (encProd (encList enc) encNat) (encList enc)
      (fun q => (encProd (encList enc) encNat q).length) := by
  have htail : ComputableInSpaceWithOutput List.tail (encList enc) (encList enc)
      (fun l => (encList enc l).length) :=
    of_inO (.of_linear (ListEncoding.tail (enc₁ := enc)))
  have hlen (q : List α × ℕ) (k : ℕ) :
      (encList enc (List.tail^[k] q.1)).length ≤ (encList enc q.1).length := by
    rw [List.tail_iterate]
    rw [← q.1.take_append_drop k, encList_append, List.length_append]
    simp
  have h := iterate (snd (encList enc) encNat) (fst (encList enc) encNat) htail
    (Q := fun q => (encList enc q.1).length) (B := fun q => (encList enc q.1).length)
    (fun q k _ => hlen q k) (fun q k _ => hlen q k)
  refine h.weaken (.of_le_linear 8 8 fun q => ?_) |>.of_enc_eq ?_
  · enc_len
  · intro q
    rw [List.tail_iterate]

/-- Take a binary-counted prefix using space linear in the actual framed list and counter. -/
theorem listTake {α : Type} (enc : α ↪ List Bool) :
    ComputableInSpaceWithOutput (fun q : List α × ℕ => q.1.take q.2)
      (encProd (encList enc) encNat) (encList enc)
      (fun q => (encProd (encList enc) encNat q).length) := by
  have hl := fst (encList enc) encNat
  have hn := snd (encList enc) encNat
  have hrev := budget_comp_linear (listReverse enc) hl
  have hlen := budget_length hl
  have hcount := budget_natSub hlen hn
  have hdrop := budget_comp_linear (listDrop enc) (budget_prod hrev hcount)
  refine (budget_comp_linear (listReverse enc) hdrop).of_enc_eq ?_
  intro q
  rw [← List.reverse_take, List.reverse_reverse]

/-- Drop a binary-counted prefix of a bit word in space linear in the word and counter. -/
theorem bitsDrop : ComputableInSpaceWithOutput (fun p : List Bool × ℕ => p.1.drop p.2)
    (encProd encBits encNat) encBits (fun p => (encProd encBits encNat p).length) := by
  have htail : ComputableInSpaceWithOutput List.tail encBits encBits (fun w => w.length) :=
    of_inO (.of_linear (ListEncoding.tail encBool))
  have h := iterate (snd encBits encNat) (fst encBits encNat) htail
    (Q := fun p => p.1.length) (B := fun p => p.1.length)
    (fun p i _ => by simp [List.tail_iterate]) (fun p i _ => by simp [List.tail_iterate])
  refine h.weaken (.of_le_linear 8 8 fun p => ?_) |>.of_enc_eq ?_
  · enc_len
  · intro p
    rw [List.tail_iterate]

/-- Right shift a binary natural in space linear in the value and the binary offset.
The drop count is capped at the value's bit length. The suffix is already the canonical
encoding, including the empty word for zero. -/
theorem natShiftRight : ComputableInSpaceWithOutput (fun p : ℕ × ℕ => p.1 >>> p.2)
    (encProd encNat encNat) encNat (fun p => (encProd encNat encNat p).length) := by
  have hv := fst encNat encNat
  have ho := snd encNat encNat
  have hw := budget_comp_linear natSize hv
  have hbits := hv.of_enc_eq (encC := encBits) (g := fun p => p.1.bits) (fun _ => rfl)
  have hcount := budget_natMin ho hw
  refine (budget_comp_linear bitsDrop (budget_prod hbits hcount)).of_enc_eq fun p => ?_
  change (p.1 >>> p.2).bits = p.1.bits.drop (min p.2 p.1.size)
  rw [Nat.bits_shiftRight, ← Nat.size_eq_bits_len]
  exact List.drop_eq_drop_min

/-- Keep the low `d` bits of a binary natural within the budget of the two arguments.
Capping `d` at the actual binary length of the value bounds the temporary modulus. -/
theorem budget_natModTwoPow {α : Type} {encIn : α ↪ List Bool} {B : α → ℕ}
    {z d : α → ℕ} (hz : ComputableInSpaceWithOutput z encIn encNat B)
    (hd : ComputableInSpaceWithOutput d encIn encNat B) :
    ComputableInSpaceWithOutput (fun x => z x % 2 ^ d x) encIn encNat B := by
  have hc := budget_natMin hd (budget_comp_linear natSize hz)
  have hb : (fun x => min (d x) (z x).size) ≼ fun x => (encNat (z x)).length :=
    .of_le fun x => (min_le_right ..).trans_eq (length_encNat_eq_size _).symm
  have hp := budget_twoPow hc (hb.trans hz.length_le)
  refine (budget_natMod hz hp).of_enc_eq fun x => ?_
  rcases le_total (d x) (z x).size with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h, Nat.mod_eq_of_lt (Nat.lt_size_self _),
      Nat.mod_eq_of_lt ((Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right two_pos h))]

/-- Read the bit of a bit word at a binary index, or `fallback` beyond its end, in space linear in
the word and index. -/
theorem bitsGetD (fallback : Bool) : ComputableInSpaceWithOutput
    (fun p : List Bool × ℕ => p.1.getD p.2 fallback) (encProd encBits encNat) encBool
    (fun p => (encProd encBits encNat p).length) := by
  have hhead : ComputableInSpaceWithOutput (fun w : List Bool => w.headD fallback) encBits encBool
      (fun w => w.length) := of_inO (.of_linear (ListEncoding.headD fallback))
  -- Check the length before dropping, since an out-of-range binary index can be very large.
  have hlen := budget_comp_linear (of_inO ComputableInOWithOutput.lengthNat) (fst encBits encNat)
  have hin := budget_natLt (snd encBits encNat) hlen
  have hread := budget_comp_linear hhead bitsDrop
  refine (budget_ite hin hread (budget_const fallback)).of_enc_eq fun p => ?_
  simp only [List.getD_eq_getElem?_getD, List.headD_eq_head?_getD, List.head?_drop,
    decide_eq_true_eq]
  split_ifs with hi
  · rfl
  · rw [List.getElem?_eq_none (Nat.le_of_not_gt hi)]
    rfl

/-- Dropping a binary-counted prefix of a framed list within the budget. -/
@[fun_prop]
theorem budget_listDrop {α β : Type} {encIn : α ↪ List Bool} {enc : β ↪ List Bool} {Bs : α → ℕ}
    {l : α → List β} {n : α → ℕ}
    (hl : ComputableInSpaceWithOutput l encIn (encList enc) Bs)
      (hn : ComputableInSpaceWithOutput n encIn encNat Bs) :
    ComputableInSpaceWithOutput (fun x => (l x).drop (n x)) encIn (encList enc) Bs :=
  budget_comp_linear (listDrop enc) (budget_prod hl hn)

/-- Taking a binary-counted prefix of a framed list within the budget. -/
@[fun_prop]
theorem budget_listTake {α β : Type} {encIn : α ↪ List Bool} {enc : β ↪ List Bool} {Bs : α → ℕ}
    {l : α → List β} {n : α → ℕ}
    (hl : ComputableInSpaceWithOutput l encIn (encList enc) Bs)
      (hn : ComputableInSpaceWithOutput n encIn encNat Bs) :
    ComputableInSpaceWithOutput (fun x => (l x).take (n x)) encIn (encList enc) Bs :=
  budget_comp_linear (listTake enc) (budget_prod hl hn)

/-- Length of a bit word as a binary natural, within the budget. -/
@[fun_prop high]
theorem budget_bitsLength {α : Type*} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {w : α → List Bool} (hw : ComputableInSpaceWithOutput w encIn encBits Bs) :
    ComputableInSpaceWithOutput (fun x => (w x).length) encIn encNat Bs :=
  budget_comp_linear ((of_inO ComputableInOWithOutput.lengthNat).of_enc_eq fun _ => rfl) hw

/-- Reading a bit of a bit word at a binary index within the budget. -/
@[fun_prop]
theorem budget_bitsGetD {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    (fallback : Bool) {w : α → List Bool} {i : α → ℕ}
    (hw : ComputableInSpaceWithOutput w encIn encBits Bs)
      (hi : ComputableInSpaceWithOutput i encIn encNat Bs) :
    ComputableInSpaceWithOutput (fun x => (w x).getD (i x) fallback) encIn encBool Bs :=
  budget_comp_linear (bitsGetD fallback) (budget_prod hw hi)

/-- Reverse a bit word in space linear in its length. -/
theorem bitsReverse :
    ComputableInSpaceWithOutput List.reverse encBits encBits (fun w => w.length) :=
  of_inO ComputableInDegree.bitsReverse.inO_one

/-- Reversing a bit word within the budget. -/
@[fun_prop]
theorem budget_bitsReverse {α : Type*} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {w : α → List Bool} (hw : ComputableInSpaceWithOutput w encIn encBits Bs) :
    ComputableInSpaceWithOutput (fun x => (w x).reverse) encIn encBits Bs :=
  budget_comp_linear bitsReverse hw

end Turing.MultiTapeTM.ComputableInSpaceWithOutput
