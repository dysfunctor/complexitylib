/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.TreeEval.Ary.Packed.RawControllerEncoding
public import CslibFrontier.Computability.TreeEval.Ary.Packed.RawControllerSpace
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Cases
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.ListSlice
import Mathlib.Data.List.GetD
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.Space

/-!
# Native local computation of the uniform raw controller

All counters and arithmetic parameters are binary and runtime values. The bank updates use the
streamed checked native operations. Gate points use cyclic bank slices, so zero register width
never materializes a list of fan-in-many empty registers. The executable padding guard rejects
malformed storage before requesting data or transforming the bank.

## Main results

* `need_inSpace`: construct one request in native linear space.
* `step_inSpace`: apply one returned reply and retain the runtime parameter header.
* `halted_inSpace`: test completion or reject malformed storage.
* `point_getD`, `length_point`: the cyclic slices contain exactly the designated child registers.
-/

public section

namespace Cslib.TreeEval.Ary.Packed.RawController

open Turing MultiTapeTM ComputableInSpaceWithOutput Reader

/-- An external node or gate-extension reply: framed binary `tag` followed by `values`. -/
enc_structure encReply : Reply where
  tag : encNat, values : (encList encNat)

/-- Request `tag`, `path`, child-register `point`, and first output `chunk`, framing the first
three fields. -/
enc_structure encNeed : Need where
  tag : encNat, path : (encList encNat), point : (encList encNat), chunk : encNat

/-- Runtime parameters and state, together with one returned reply. -/
abbrev encStepArgs : ((Params × State) × Reply) ↪ List Bool :=
  encProd encFullState encReply

/-- The bank point is computed with binary slicing counters and linear retained output. -/
theorem point_inSpace :
    ComputableInSpaceWithOutput (fun q : (ℕ × ℕ × ℕ) × List ℕ =>
      point q.1.1 q.1.2.1 q.1.2.2 q.2)
      (encProd encNat3 (encList encNat)) (encList encNat)
      (fun q => (encProd encNat3 (encList encNat) q).length) := by
  space [point]

private theorem path_encoding_le (st : List Frame) :
    (encList encNat (path st)).length ≤ (encList encFrame st).length := by
  induction st with
  | nil => simp [path]
  | cons fr st ih =>
    have hp : path (fr :: st) = path st ++ [fr.child] := by simp [path]
    rw [hp, encList_append, List.length_append]
    enc_len [encList_cons, encList_nil, List.append_nil, encFrame_apply, encFrameFields]
      at ih ⊢

private theorem path_inSpace :
    ComputableInSpaceWithOutput path (encList encFrame) (encList encNat)
      (fun st => (encList encFrame st).length) := by
  have hstep : ComputableInSpaceWithOutput (fun q : List ℕ × Frame => q.2.child :: q.1)
      (encProd (encList encNat) encFrame) (encList encNat)
      (fun q => (encProd (encList encNat) encFrame q).length) := by space
  have hstate (st : List Frame) (i : ℕ) (_hi : i ≤ st.length) :
      (encList encNat ((st.take i).foldl (fun acc fr => fr.child :: acc) [])).length ≤
        (encList encFrame st).length := by
    have hpath := path_encoding_le (st.take i)
    simp only [List.foldl_flip_cons_eq_append, List.append_nil, path] at hpath ⊢
    simpa only [List.map_reverse] using hpath.trans (length_encList_take_le encFrame st i)
  have hspace (st : List Frame) (i : ℕ) (hi : i < st.length) :
      (encProd (encList encNat) encFrame
        ((st.take i).foldl (fun acc fr => fr.child :: acc) [], st[i])).length ≤
          4 * ((encList encFrame st).length + 1) := by
    have hf := length_le_encList_of_mem encFrame (List.getElem_mem hi)
    have hs := hstate st i hi.le
    enc_len at hf hs ⊢
  have hfold := ComputableInSpaceWithOutput.foldl (budget_id (enc := encList encFrame) (.refl _))
    (budget_const (Bs := fun st => (encList encFrame st).length) []) hstep hspace hstate
  refine hfold.weaken (.of_le_linear 8 8 fun _ => by omega) |>.of_enc_eq ?_
  intro st
  simp [List.foldl_flip_cons_eq_append, path]

/-- The executable shape and padding guard has a uniform native certificate. -/
theorem validBank_inSpace :
    ComputableInSpaceWithOutput
      (fun q : Params × State => validBank q.1.modulus q.1.fanIn q.1.width q.2.bank)
      encFullState encBool (fun q => (encFullState q).length) := by
  have := budget_comp_linear bankPadding_inSpace
    (by space : ComputableInSpaceWithOutput (fun q : Params × State => (q.1.modulus, q.2.bank))
      encFullState (encProd encNat (encList encNat)) _)
  space [validBank]

private theorem needCore_inSpace :
    ComputableInSpaceWithOutput (fun q : Params × State => needCore q.1.fanIn q.1.width q.2)
      encFullState (encSilentOption encNeed) (fun q => (encFullState q).length) := by
  have := path_inSpace
  have := budget_comp_linear point_inSpace
    (by space : ComputableInSpaceWithOutput (fun q : Params × State =>
      ((q.1.fanIn, q.1.width, (q.2.stack.headD ⟨0, 0, false, 0, 0⟩).target), q.2.bank))
      encFullState (encProd encNat3 (encList encNat)) _)
  have hraw : ComputableInSpaceWithOutput (fun q : Params × State =>
      if q.2.mode.isSome then some ⟨0, path q.2.stack, [], 0⟩
      else if q.2.stack.isEmpty then none
      else if (q.2.stack.headD ⟨0, 0, false, 0, 0⟩).undo ||
          decide ((q.2.stack.headD ⟨0, 0, false, 0, 0⟩).child + 1 < q.1.fanIn) then none
      else some ⟨1, path q.2.stack.tail,
        point q.1.fanIn q.1.width (q.2.stack.headD ⟨0, 0, false, 0, 0⟩).target q.2.bank, 0⟩)
      encFullState (encSilentOption encNeed) (fun q => (encFullState q).length) := by
    space
  refine hraw.of_enc_eq ?_
  rintro ⟨⟨p, d, r⟩, bank, stack, mode⟩
  rcases mode with _ | ct
  · rcases stack with _ | ⟨fr, st⟩ <;> simp [needCore]
  · simp [needCore]

/-- Requests have a native certificate linear in the actual encoded runtime state. -/
theorem need_inSpace :
    ComputableInSpaceWithOutput (fun q : Params × State => need q.1.modulus q.1.fanIn q.1.width q.2)
      encFullState (encSilentOption encNeed) (fun q => (encFullState q).length) :=
  (budget_ite validBank_inSpace needCore_inSpace
    (budget_const none)).of_enc_eq fun _ => rfl

attribute [local fun_prop] checkedScaleBank_inSpace checkedAddBank_inSpace checkedSubBank_inSpace
  unitInv_inSpace

private def checkedBeginRound (p d r round c t : ℕ) (bank : List ℕ)
    (stack : List Frame) : State :=
  ⟨checkedScaleBank ⟨⟨p, r, reg d t 0, round + 1⟩, bank⟩,
    ⟨round, 0, false, c, t⟩ :: stack, some (1, reg d t 0)⟩

@[local fun_prop]
private theorem beginRound_budget {α : Type} {encIn : α ↪ List Bool} {S : α → ℕ}
    {p d r round c t : α → ℕ} {bank : α → List ℕ} {stack : α → List Frame}
    (hp : ComputableInSpaceWithOutput p encIn encNat S)
      (hd : ComputableInSpaceWithOutput d encIn encNat S)
    (hr : ComputableInSpaceWithOutput r encIn encNat S)
      (hi : ComputableInSpaceWithOutput round encIn encNat S)
    (hc : ComputableInSpaceWithOutput c encIn encNat S)
      (ht : ComputableInSpaceWithOutput t encIn encNat S)
    (hb : ComputableInSpaceWithOutput bank encIn (encList encNat) S)
    (hs : ComputableInSpaceWithOutput stack encIn (encList encFrame) S) :
    ComputableInSpaceWithOutput (fun a => checkedBeginRound (p a) (d a) (r a) (round a) (c a) (t a)
      (bank a) (stack a)) encIn encState S := by
  space [checkedBeginRound, reg]

private def checkedCall (p d r : ℕ) (reply : Reply) (bank : List ℕ) (stack : List Frame)
    (c t : ℕ) : State :=
  if reply.tag = 1 then ⟨checkedAddBank ⟨⟨p, r, t, c⟩, reply.values, bank⟩, stack, none⟩
  else if reply.tag = 2 then
    if p - 1 = 0 then ⟨bank, stack, none⟩ else checkedBeginRound p d r 0 c t bank stack
  else ⟨bank, stack, none⟩

private theorem call_budget {α : Type} {encIn : α ↪ List Bool} {S : α → ℕ}
    {p d r c t : α → ℕ} {reply : α → Reply} {bank : α → List ℕ} {stack : α → List Frame}
    (hp : ComputableInSpaceWithOutput p encIn encNat S)
      (hd : ComputableInSpaceWithOutput d encIn encNat S)
    (hr : ComputableInSpaceWithOutput r encIn encNat S)
      (hc : ComputableInSpaceWithOutput c encIn encNat S)
    (ht : ComputableInSpaceWithOutput t encIn encNat S)
      (hrep : ComputableInSpaceWithOutput reply encIn encReply S)
    (hb : ComputableInSpaceWithOutput bank encIn (encList encNat) S)
    (hs : ComputableInSpaceWithOutput stack encIn (encList encFrame) S) :
    ComputableInSpaceWithOutput (fun a => checkedCall (p a) (d a) (r a) (reply a)
      (bank a) (stack a) (c a) (t a)) encIn encState S := by
  space [checkedCall]

private def checkedReturn (p d r : ℕ) (reply : Reply) (bank : List ℕ) (fr : Frame)
    (st : List Frame) : State :=
  if fr.undo then
    let scaled := checkedScaleBank ⟨⟨p, r, reg d fr.target fr.child,
      unitInv p fr.round⟩, bank⟩
    if fr.child + 1 < d then
      ⟨scaled, ⟨fr.round, fr.child + 1, true, fr.coeff, fr.target⟩ :: st,
        some (p - 1, reg d fr.target (fr.child + 1))⟩
    else if fr.round + 1 < p - 1 then
      checkedBeginRound p d r (fr.round + 1) fr.coeff fr.target scaled st
    else ⟨scaled, st, none⟩
  else
    if fr.child + 1 < d then
      ⟨checkedScaleBank ⟨⟨p, r, reg d fr.target (fr.child + 1), fr.round + 1⟩, bank⟩,
        ⟨fr.round, fr.child + 1, false, fr.coeff, fr.target⟩ :: st,
        some (1, reg d fr.target (fr.child + 1))⟩
    else
      ⟨checkedSubBank ⟨⟨p, r, fr.target, fr.coeff⟩, reply.values, bank⟩,
        ⟨fr.round, 0, true, fr.coeff, fr.target⟩ :: st,
        some (p - 1, reg d fr.target 0)⟩

private theorem return_budget {α : Type} {encIn : α ↪ List Bool} {S : α → ℕ}
    {p d r : α → ℕ} {reply : α → Reply} {bank : α → List ℕ}
    {fr : α → Frame} {st : α → List Frame}
    (hp : ComputableInSpaceWithOutput p encIn encNat S)
      (hd : ComputableInSpaceWithOutput d encIn encNat S)
    (hr : ComputableInSpaceWithOutput r encIn encNat S)
    (hrep : ComputableInSpaceWithOutput reply encIn encReply S)
    (hb : ComputableInSpaceWithOutput bank encIn (encList encNat) S)
    (hf : ComputableInSpaceWithOutput fr encIn encFrame S)
    (hs : ComputableInSpaceWithOutput st encIn (encList encFrame) S) :
    ComputableInSpaceWithOutput (fun a => checkedReturn (p a) (d a) (r a) (reply a)
      (bank a) (fr a) (st a)) encIn encState S := by
  space [checkedReturn, reg]

private def checkedStepCore (par : Params) (reply : Reply) (q : State) : State :=
  q.mode.elim
    (if q.stack.isEmpty then q else
      checkedReturn par.modulus par.fanIn par.width reply q.bank
        (q.stack.headD ⟨0, 0, false, 0, 0⟩) q.stack.tail)
    (fun ct => checkedCall par.modulus par.fanIn par.width reply q.bank q.stack ct.1 ct.2)

private theorem checkedStepCore_inSpace :
    ComputableInSpaceWithOutput
      (fun a : (Params × State) × Reply => checkedStepCore a.1.1 a.2 a.1.2)
      encStepArgs encState (fun a => (encStepArgs a).length) := by
  have hret := return_budget (encIn := encStepArgs) (S := fun a => (encStepArgs a).length)
    (p := fun a => a.1.1.modulus) (d := fun a => a.1.1.fanIn) (r := fun a => a.1.1.width)
    (reply := fun a => a.2) (bank := fun a => a.1.2.bank)
    (fr := fun a => a.1.2.stack.headD ⟨0, 0, false, 0, 0⟩) (st := fun a => a.1.2.stack.tail)
    (by space) (by space) (by space) (by space) (by space) (by space) (by space)
  have hcall := call_budget (encIn := encProd encStepArgs (encProd encNat encNat))
    (S := fun a => (encProd encStepArgs (encProd encNat encNat) a).length)
    (p := fun a => a.1.1.1.modulus) (d := fun a => a.1.1.1.fanIn) (r := fun a => a.1.1.1.width)
    (c := fun a => a.2.1) (t := fun a => a.2.2) (reply := fun a => a.1.2)
    (bank := fun a => a.1.1.2.bank) (stack := fun a => a.1.1.2.stack)
    (by space) (by space) (by space) (by space) (by space) (by space) (by space) (by space)
  exact (linear_optionElim
    (o := fun a : (Params × State) × Reply => a.1.2.mode) (by space)
    (budget_ite (c := fun a : (Params × State) × Reply => a.1.2.stack.isEmpty) (by space)
      (f := fun a : (Params × State) × Reply => a.1.2) (by space) hret)
    (g := fun a ct => checkedCall a.1.1.modulus a.1.1.fanIn a.1.1.width a.2 a.1.2.bank
      a.1.2.stack ct.1 ct.2)
    hcall).of_enc_eq fun a => by
      cases hm : a.1.2.mode <;> simp [checkedStepCore, hm]

private theorem checkedBeginRound_eq (p d r round c t : ℕ) (bank : List ℕ)
    (st : List Frame) (hbank : validBank p d r bank = true) :
    checkedBeginRound p d r round c t bank st =
      beginRound p d r round c t bank st := by
  simp only [checkedBeginRound, beginRound, checkedScaleBank_eq p d r _ _ bank hbank]

private theorem checkedStepCore_eq (p d r : ℕ) (reply : Reply) (q : State)
    (hbank : validBank p d r q.bank = true) :
    checkedStepCore ⟨p, d, r⟩ reply q = stepCore p d r reply q := by
  rcases q with ⟨bank, stack, mode⟩
  rcases mode with _ | ⟨c, t⟩
  · rcases stack with _ | ⟨⟨round, child, undo, c, t⟩, st⟩
    · rfl
    · simp only [checkedStepCore, Option.elim_none, List.isEmpty_cons, Bool.false_eq_true,
        ↓reduceIte, List.headD_cons, List.tail_cons, checkedReturn, stepCore]
      cases undo
      · by_cases hj : child + 1 < d <;>
          simp [hj, checkedScaleBank_eq p d r _ _ bank hbank,
            checkedSubBank_eq p d r _ _ _ bank hbank]
      · simp only [↓reduceIte, checkedScaleBank_eq p d r _ _ bank hbank]
        have hscaled := validBank_scaleBank p d r (reg d t child) (unitInv p round) bank hbank
        split_ifs <;>
          first
          | exact checkedBeginRound_eq p d r (round + 1) c t _ st hscaled
          | rfl
  · simp only [checkedStepCore, Option.elim_some, checkedCall, stepCore]
    split_ifs <;>
      first
      | exact checkedBeginRound_eq p d r 0 c t bank stack hbank
      | simp [checkedAddBank_eq p d r _ _ _ bank hbank]

/-- One returned reply advances the actual raw controller in native linear work space. -/
theorem stepState_inSpace :
    ComputableInSpaceWithOutput (fun a : (Params × State) × Reply =>
      step a.1.1.modulus a.1.1.fanIn a.1.1.width a.2 a.1.2)
      encStepArgs encState (fun a => (encStepArgs a).length) := by
  have hfull := fst encFullState encReply
  have hq := snd' hfull
  have hguard := budget_comp_linear validBank_inSpace hfull
  refine (budget_ite hguard checkedStepCore_inSpace hq).of_enc_eq ?_
  rintro ⟨⟨⟨p, d, r⟩, q⟩, reply⟩
  by_cases h : validBank p d r q.bank = true <;> simp [step, h, checkedStepCore_eq]

/-- The runtime parameter header is retained beside the updated raw state. -/
theorem step_inSpace :
    ComputableInSpaceWithOutput (fun a : (Params × State) × Reply =>
      (a.1.1, step a.1.1.modulus a.1.1.fanIn a.1.1.width a.2 a.1.2))
      encStepArgs encFullState (fun a => (encStepArgs a).length) :=
  budget_prod (fst' (fst encFullState encReply)) stepState_inSpace

/-- The caller halts at an empty-stack return, and rejects malformed storage immediately. -/
theorem halted_inSpace :
    ComputableInSpaceWithOutput (fun q : Params × State =>
      !validBank q.1.modulus q.1.fanIn q.1.width q.2.bank || (q.2.mode.isNone && q.2.stack.isEmpty))
      encFullState encBool (fun q => (encFullState q).length) := by
  have := validBank_inSpace
  space

/-- A valid bank request retains exactly the child registers and omits the target. -/
theorem length_point {d r : ℕ} (bank : List ℕ) (hlen : bank.length = (d + 1) * r)
    (t : Fin (d + 1)) : (point d r t bank).length = d * r := by
  simp only [point, Nat.mod_eq_of_lt t.isLt, List.length_append, List.length_drop,
    List.length_take, hlen]
  rw [Nat.min_eq_left (Nat.mul_le_mul_right r t.isLt.le), ← Nat.sub_mul, ← Nat.add_mul]
  exact congrArg (· * r) (by omega)

/-- Every coordinate of a cyclic bank slice is the existing child's designated register. -/
theorem point_getD {d r : ℕ} (bank : List ℕ) (hlen : bank.length = (d + 1) * r)
    (t : Fin (d + 1)) (j : Fin d) (i : Fin r) :
    (point d r t bank).getD (index r j i) 0 =
      bank.getD (index r (reg d t j) i) 0 := by
  have htail : (bank.drop ((t.val + 1) * r)).length = (d - t.val) * r := by
    rw [List.length_drop, hlen, ← Nat.sub_mul]
    exact congrArg (· * r) (by omega)
  rw [point, Nat.mod_eq_of_lt t.isLt]
  by_cases hj : j.val < d - t.val
  · have hpos : index r j i < (bank.drop ((t.val + 1) * r)).length := by
      rw [htail]
      calc
        index r j i < (j.val + 1) * r := by unfold index; nlinarith [i.isLt]
        _ ≤ (d - t.val) * r := Nat.mul_le_mul_right r (Nat.succ_le_of_lt hj)
    have hreg : reg d t j = t.val + (j.val + 1) := Nat.mod_eq_of_lt (by omega)
    have hindex : (t.val + 1) * r + index r j i = index r (reg d t j) i := by
      unfold index
      rw [hreg]; ring
    rw [List.getD_append _ _ 0 _ hpos]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_drop, hindex]
  · have hjsmall : j.val - (d - t.val) < t.val := by omega
    have hpos : index r (j.val - (d - t.val)) i < t.val * r := by
      calc
        index r (j.val - (d - t.val)) i < (j.val - (d - t.val) + 1) * r := by
          unfold index
          nlinarith [i.isLt]
        _ ≤ t.val * r := Nat.mul_le_mul_right r (Nat.succ_le_of_lt hjsmall)
    have hindex : index r j i = (d - t.val) * r + index r (j.val - (d - t.val)) i := by
      have hsplit : j.val = (d - t.val) + (j.val - (d - t.val)) := by omega
      calc
        index r j i = i.val + r * ((d - t.val) + (j.val - (d - t.val))) := by rw [← hsplit]; rfl
        _ = _ := by unfold index; ring
    have hright : (bank.drop ((t.val + 1) * r)).length ≤ index r j i := by
      rw [htail, hindex]; omega
    have hreg : reg d t j = j.val - (d - t.val) := by
      have hsum : t.val + (j.val + 1) = (d + 1) + (j.val - (d - t.val)) := by omega
      rw [reg, hsum, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    rw [List.getD_append_right _ _ 0 _ hright, htail, hindex, Nat.add_sub_cancel_left]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hpos, hreg]

/-- The requested raw point has exactly the field coordinates consumed by the existing gate
extension. Modulus-offset padding contributes zero in the field. -/
theorem point_toRegs {p d r : ℕ} (bank : List ℕ) (hlen : bank.length = (d + 1) * r)
    (t : Fin (d + 1)) (j : Fin d) (i : Fin r) :
    ((point d r t bank).getD (index r j i) 0 : ZMod p) =
      toRegs p d r bank (Ary.reg t j) i := by
  rw [point_getD bank hlen, reg_eq]
  rfl

end Cslib.TreeEval.Ary.Packed.RawController
