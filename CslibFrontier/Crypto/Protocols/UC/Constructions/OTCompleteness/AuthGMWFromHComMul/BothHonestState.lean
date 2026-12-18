/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComMul.Sim
public import Mathlib.Data.Fintype.Pi

/-!
# Both-Honest Kernel State and Invariant for `authGMW2Protocol`

Internal coupling kernel, slot-decoding helpers, ideal-state invariant, and frame-preservation
lemmas supporting the both-honest (`0 ∉ C ∧ 1 ∉ C`) simulation of `authGMW2Protocol` in this
library's call-bounded, static-corruption, pull-based UC port model (adapting [Canetti2020],
Section 4). The full both-honest execution equality, single-corrupt regimes (`C = {0}`, `{1}`),
full `Realizes`, and honest-run completeness are not proved in the library yet and are tracked by
#1212.

## Main definitions

* `Cslib.Crypto.Protocols.UC.AuthGMW2BH.Coins`, `mkReal`, `kernel`: uniform coin space
  `Fin (6 * c + 1) → Bool` and deterministic reconstruction map from ideal states and coins to real
  states.
* `Cslib.Crypto.Protocols.UC.AuthGMW2BH.Inv`, `StepOK`: both-honest ideal-state invariant (with
  unified slot-occupancy and multiplication-request tables plus an acyclic topological depth witness
  bounded by `readyCard`) and single-step kernel-intertwining predicate.

## Main results

* `Cslib.Crypto.Protocols.UC.AuthGMW2BH.Inv.init`, `Inv.mkReal_update_unused`,
  `Inv.mkHM_congr_party`, `Inv.of_setMul`, `Inv.of_same_wire`, `Inv.of_upd_wire`: initialization,
  unused-coin independence, and reusable invariant-frame lemmas.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.UC.AuthGMW2BH

open Cslib.Probability

/-! ### Coin space, unified slot/session decoding, and kernel map -/

/-- Uniform hidden-coin table indexing one share/pad bit per `fHComMul` multiplication session. -/
abbrev Coins (c : ℕ) : Type := Fin (6 * c + 1) → Bool

/-- Read coin `mId` from `ω`, defaulting to `false` out of range. -/
def coinAt {c : ℕ} (ω : Coins c) (mId : ℕ) : Bool :=
  if h : mId < 6 * c + 1 then ω ⟨mId, h⟩ else false

theorem coinAt_update_self {c mId : ℕ} (ω : Coins c) (hm : mId < 6 * c + 1) (u : Bool) :
    coinAt (Function.update ω ⟨mId, hm⟩ u) mId = u := by
  simp [coinAt, hm]

theorem coinAt_update_ne {c mId m : ℕ} (ω : Coins c) (hm : mId < 6 * c + 1) (u : Bool)
    (hne : m ≠ mId) : coinAt (Function.update ω ⟨mId, hm⟩ u) m = coinAt ω m := by
  dsimp only [coinAt]
  split_ifs with h
  · have hne' : (⟨m, h⟩ : Fin (6 * c + 1)) ≠ ⟨mId, hm⟩ := fun e => hne (Fin.mk.inj e)
    exact Function.update_of_ne hne' u ω
  · rfl

/-- Commitment slot receiving both parties' output shares for multiplication session `mId`. -/
def mulOutSlot (mId : ℕ) : ℕ := 6 * (mId / 4) + 3 + mId % 4

theorem mulOutSlot_ab (w : ℕ) : mulOutSlot (agmwMulAB w) = agmwSlotMulAB w := by
  dsimp only [mulOutSlot, agmwMulAB, agmwSlotMulAB]
  omega

theorem mulOutSlot_ba (w : ℕ) : mulOutSlot (agmwMulBA w) = agmwSlotMulBA w := by
  dsimp only [mulOutSlot, agmwMulBA, agmwSlotMulBA]
  omega

theorem mulOutSlot_pad (w : ℕ) (r : Fin 2) : mulOutSlot (agmwMulPad w r) = agmwSlotPad w r := by
  have := r.isLt
  dsimp only [mulOutSlot, agmwMulPad, agmwSlotPad]
  omega

theorem mulOutSlot_inj {m₁ m₂ : ℕ} : mulOutSlot m₁ = mulOutSlot m₂ ↔ m₁ = m₂ := by
  dsimp only [mulOutSlot]
  omega

theorem mulOutSlot_ne_zero (m : ℕ) : mulOutSlot m ≠ agmwSlotZero := by
  dsimp only [mulOutSlot, agmwSlotZero, ne_eq]
  omega

theorem mulOutSlot_ne_share (m w : ℕ) : mulOutSlot m ≠ agmwSlotShare w := by
  dsimp only [mulOutSlot, agmwSlotShare, ne_eq]
  omega

theorem mulOutSlot_ne_locAnd (m w : ℕ) : mulOutSlot m ≠ agmwSlotLocAnd w := by
  dsimp only [mulOutSlot, agmwSlotLocAnd, ne_eq]
  omega

theorem slot_cases (id : ℕ) :
    id = agmwSlotZero ∨ (∃ w, id = agmwSlotShare w) ∨ (∃ w, id = agmwSlotLocAnd w) ∨
      (∃ m, id = mulOutSlot m) := by
  by_cases h0 : id = 0
  · exact Or.inl h0
  · by_cases h1 : (id - 1) % 6 = 0
    · exact Or.inr (Or.inl ⟨(id - 1) / 6, by
        dsimp only [agmwSlotShare]
        omega⟩)
    · by_cases h2 : (id - 1) % 6 = 1
      · exact Or.inr (Or.inr (Or.inl ⟨(id - 1) / 6, by
          dsimp only [agmwSlotLocAnd]
          omega⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨4 * ((id - 1) / 6) + ((id - 1) % 6 - 2), by
          dsimp only [mulOutSlot]
          omega⟩))

theorem mul_cases (mId : ℕ) :
    (∃ w, mId = agmwMulAB w) ∨ (∃ w, mId = agmwMulBA w) ∨ (∃ w r, mId = agmwMulPad w r) := by
  rcases (show mId % 4 = 0 ∨ mId % 4 = 1 ∨ mId % 4 = 2 ∨ mId % 4 = 3 by omega) with h | h | h | h
  · exact Or.inl ⟨mId / 4, by
      dsimp only [agmwMulAB]
      omega⟩
  · exact Or.inr (Or.inl ⟨mId / 4, by
      dsimp only [agmwMulBA]
      omega⟩)
  · exact Or.inr (Or.inr ⟨mId / 4, 0, by
      dsimp only [agmwMulPad]
      omega⟩)
  · exact Or.inr (Or.inr ⟨mId / 4, 1, by
      dsimp only [agmwMulPad]
      omega⟩)

/-- Whether party state `p` has started an AND gate on wire `w`. -/
def isStartedAnd (p : AGMWPartyState) (w : ℕ) : Bool :=
  p.started w && ((p.wireCmd w).bind agmwAsAnd).isSome

/-- Expected commitment-slot occupancy of bank `i` in a both-honest shadow state. -/
def slotOcc (pt : Fin 2 → AGMWPartyState) (hm : HComMulState) (i : Fin 2) (id : ℕ) : Bool :=
  if id = 0 then (pt i).zeroCommitted
  else
    let w := (id - 1) / 6
    match (id - 1) % 6 with
    | 0 => (pt i).shareCommitted w
    | 1 => isStartedAnd (pt i) w
    | t => (hm.mulSlots (4 * w + (t - 2))).outCommitted i

/-- Expected `fHComMul` request of honest party state `p` at session `mId`. -/
def mulReq (p : AGMWPartyState) (mId : ℕ) : Option MulSpec :=
  let w := mId / 4
  match mId % 4 with
  | 0 => if p.started w then ((p.wireCmd w).bind agmwAsAnd).map fun q => agmwSpecAB w q.1 q.2
         else none
  | 1 => if p.started w then ((p.wireCmd w).bind agmwAsAnd).map fun q => agmwSpecBA w q.1 q.2
         else none
  | 2 => if p.openStarted w 0 then some (agmwSpecPad w 0) else none
  | _ => if p.openStarted w 1 then some (agmwSpecPad w 1) else none

/-- One-gate additive share reconstruction for party `i` from input values, coins, and ready-wire
shares `acc`. -/
def evalShareI (iv : ℕ → Fin 2 → Option Bool) (f : ℕ → Bool) (acc : ℕ → Bool × Bool)
    (i : Fin 2) (w : ℕ) (op : AuthGMWWireOp 2) : Bool :=
  match agmwAsAnd op with
  | none => agmwLocalShare i (fun u => iv u i) (fun u => agmwPickShare i (acc u)) w op
  | some (w₁, w₂) =>
    let a := acc w₁; let b := acc w₂
    let u1 := f (agmwMulAB w); let u2 := f (agmwMulBA w)
    if i = 0 then (a.1 && b.1) ^^ u1 ^^ u2
    else (a.2 && b.2) ^^ (u1 ^^ (a.1 && b.2)) ^^ (u2 ^^ (b.1 && a.2))

/-- Wire operation assigned to wire `w` once ready (read from party `0`'s shadow state). -/
def readyOp (pt : Fin 2 → AGMWPartyState) (w : ℕ) : Option (AuthGMWWireOp 2) :=
  if (pt 0).ready w then (pt 0).wireCmd w else none

/-- Fuel-bounded DAG evaluation of both parties' additive shares on ready wires. -/
def readySharesFuel (iv : ℕ → Fin 2 → Option Bool) (rOp : ℕ → Option (AuthGMWWireOp 2))
    (f : ℕ → Bool) : ℕ → ℕ → Bool × Bool
  | 0, _ => (false, false)
  | k + 1, w =>
    match rOp w with
    | none => (false, false)
    | some op =>
      let a := readySharesFuel iv rOp f k
      (evalShareI iv f a 0 w op, evalShareI iv f a 1 w op)

/-- Reconstructed additive-share pair table for all ready wires at fuel `c`. -/
def bhAcc (c : ℕ) (pt : Fin 2 → AGMWPartyState) (iv : ℕ → Fin 2 → Option Bool)
    (f : ℕ → Bool) : ℕ → Bool × Bool :=
  readySharesFuel iv (readyOp pt) f c

/-- Reconstructed local additive share of party `i` on wire `w`. -/
def bhShare (c : ℕ) (pt : Fin 2 → AGMWPartyState) (iv : ℕ → Fin 2 → Option Bool)
    (f : ℕ → Bool) (i : Fin 2) (w : ℕ) : Bool :=
  if (pt i).shareCommitted w then
    match (pt i).wireCmd w with
    | some op => evalShareI iv f (bhAcc c pt iv f) i w op
    | none => false
  else false

/-- Reconstructed `0 × 0` opening pad for `(w, r)`: fixed to `share_s(w) ^^ d` once `sendOpen` has
published `d`, and otherwise equal to the fresh coin `f (agmwMulPad w r)`. -/
def bhPad (c : ℕ) (sS : AGMWSimState) (iv : ℕ → Fin 2 → Option Bool) (f : ℕ → Bool)
    (w : ℕ) (r : Fin 2) : Bool :=
  let s : Fin 2 := 1 - r
  if (sS.party s).openSent w r then
    bhShare c sS.party iv f s w ^^ ((agmwBank sS.hm s).opened (agmwLinOpen w r)).getD false
  else f (agmwMulPad w r)

/-- Reconstructed `fHComMul` share pair for multiplication session `mId`. -/
def bhMulShares (c : ℕ) (sS : AGMWSimState) (iv : ℕ → Fin 2 → Option Bool) (f : ℕ → Bool)
    (mId : ℕ) : Bool × Bool :=
  let w := mId / 4
  let a := bhAcc c sS.party iv f
  match mId % 4 with
  | 0 | 1 =>
    let u := f mId
    match (sS.hm.mulSlots mId).req 0 with
    | some sp => (u, u ^^ ((a ((sp.idA - 1) / 6)).1 && (a ((sp.idB - 1) / 6)).2))
    | none => (u, u)
  | 2 => let p := bhPad c sS iv f w 0; (p, p)
  | _ => let p := bhPad c sS iv f w 1; (p, p)

/-- Reconstructed committed bit of party `i` at slot `id`. -/
def bhSlotBit (c : ℕ) (sS : AGMWSimState) (iv : ℕ → Fin 2 → Option Bool) (f : ℕ → Bool)
    (i : Fin 2) (id : ℕ) : Bool :=
  if id = 0 then false
  else
    let w := (id - 1) / 6
    match (id - 1) % 6 with
    | 0 => bhShare c sS.party iv f i w
    | 1 =>
      match (sS.party i).wireCmd w with
      | some (.gate (.and w₁ w₂)) =>
        agmwPickShare i (bhAcc c sS.party iv f w₁) && agmwPickShare i (bhAcc c sS.party iv f w₂)
      | _ => false
    | t => agmwPickShare i (bhMulShares c sS iv f (4 * w + (t - 2)))

/-- Reconstructed per-party real state from shadow party state `pt`, ideal state `sF`, and coins. -/
def mkParty (c : ℕ) (pt : Fin 2 → AGMWPartyState) (sF : AuthGMWState 2) (f : ℕ → Bool) :
    Fin 2 → AGMWPartyState := fun i =>
  { pt i with
    wireCmd := fun w => sF.wireCmd w i
    inputVal := fun w => sF.inputVal w i
    openVote := fun w r => sF.openVote w r i
    share := bhShare c pt sF.inputVal f i
    opened := fun w => if sF.opened w i then sF.wires w else none }

/-- Reconstructed real `HComMulState` from `sS`, ideal input values `iv`, and coins `f`. -/
def mkHM (c : ℕ) (sS : AGMWSimState) (iv : ℕ → Fin 2 → Option Bool) (f : ℕ → Bool) :
    HComMulState :=
  { corrupt := sS.hm.corrupt
    hcomAnd :=
      { hcom := { bank := fun i =>
          { agmwBank sS.hm i with
            bits := fun id => if ((agmwBank sS.hm i).bits id).isSome then
              some (bhSlotBit c sS iv f i id) else none } }
        andSlots := sS.hm.hcomAnd.andSlots }
    mulSlots := fun mId =>
      { sS.hm.mulSlots mId with
        shares := if (sS.hm.mulSlots mId).shares.isSome then
          some (bhMulShares c sS iv f mId) else none } }

/-- Reconstructed full real state for ideal state `sI` and coin table `ω`. -/
def mkReal (c : ℕ) (sI : AGMWIdealState) (ω : Coins c) : AGMWRealState :=
  (mkParty c sI.1.party sI.2 (coinAt ω), mkHM c sI.1 sI.2.inputVal (coinAt ω))

/-- Both-honest coupling kernel mapping an ideal state to the pushforward of uniform coins. -/
noncomputable def kernel (c : ℕ) (sI : AGMWIdealState) : PMF AGMWRealState :=
  (PMF.uniformOfFintype (Coins c)).map (mkReal c sI)

/-- Number of ready wires in `Fin c` (read from party `0`'s shadow state). -/
def readyCard (c : ℕ) (pt : Fin 2 → AGMWPartyState) : ℕ :=
  (Finset.univ.filter fun u : Fin c => (pt 0).ready u.val).card

/-! ### Decoding and `mkHM` projection lemmas -/

theorem slotOcc_zero (pt : Fin 2 → AGMWPartyState) (hm : HComMulState) (i : Fin 2) :
    slotOcc pt hm i agmwSlotZero = (pt i).zeroCommitted := rfl

theorem slotOcc_share (pt : Fin 2 → AGMWPartyState) (hm : HComMulState) (i : Fin 2) (w : ℕ) :
    slotOcc pt hm i (agmwSlotShare w) = (pt i).shareCommitted w := by
  have h1 : agmwSlotShare w ≠ 0 := by
    dsimp only [agmwSlotShare]
    omega
  have h2 : (agmwSlotShare w - 1) / 6 = w := by
    dsimp only [agmwSlotShare]
    omega
  have h3 : (agmwSlotShare w - 1) % 6 = 0 := by
    dsimp only [agmwSlotShare]
    omega
  simp [slotOcc, h1, h2, h3]

theorem slotOcc_locAnd (pt : Fin 2 → AGMWPartyState) (hm : HComMulState) (i : Fin 2) (w : ℕ) :
    slotOcc pt hm i (agmwSlotLocAnd w) = isStartedAnd (pt i) w := by
  have h1 : agmwSlotLocAnd w ≠ 0 := by
    dsimp only [agmwSlotLocAnd]
    omega
  have h2 : (agmwSlotLocAnd w - 1) / 6 = w := by
    dsimp only [agmwSlotLocAnd]
    omega
  have h3 : (agmwSlotLocAnd w - 1) % 6 = 1 := by
    dsimp only [agmwSlotLocAnd]
    omega
  simp [slotOcc, h1, h2, h3]

private theorem mulOutSlot_div_mod (m : ℕ) :
    mulOutSlot m ≠ 0 ∧ (mulOutSlot m - 1) / 6 = m / 4 ∧
      (mulOutSlot m - 1) % 6 = m % 4 + 2 ∧ 4 * (m / 4) + m % 4 = m := by
  dsimp only [mulOutSlot]
  omega

private theorem mulPad_div_mod (w : ℕ) (r : Fin 2) :
    agmwMulPad w r / 4 = w ∧ agmwMulPad w r % 4 = 2 + r.val := by
  have := r.isLt
  dsimp only [agmwMulPad]
  omega

theorem slotOcc_mulOut (pt : Fin 2 → AGMWPartyState) (hm : HComMulState) (i : Fin 2) (m : ℕ) :
    slotOcc pt hm i (mulOutSlot m) = (hm.mulSlots m).outCommitted i := by
  obtain ⟨h1, h2, h3, h4⟩ := mulOutSlot_div_mod m
  simp only [slotOcc, h1, ↓reduceIte, h2, h3, Nat.add_sub_cancel, h4]

theorem mulReq_ab (p : AGMWPartyState) (w : ℕ) :
    mulReq p (agmwMulAB w) =
      if p.started w then ((p.wireCmd w).bind agmwAsAnd).map fun q => agmwSpecAB w q.1 q.2
      else none := by
  have h1 : agmwMulAB w / 4 = w := by
    dsimp only [agmwMulAB]
    omega
  have h2 : agmwMulAB w % 4 = 0 := by
    dsimp only [agmwMulAB]
    omega
  simp [mulReq, h1, h2]

theorem mulReq_ba (p : AGMWPartyState) (w : ℕ) :
    mulReq p (agmwMulBA w) =
      if p.started w then ((p.wireCmd w).bind agmwAsAnd).map fun q => agmwSpecBA w q.1 q.2
      else none := by
  have h1 : agmwMulBA w / 4 = w := by
    dsimp only [agmwMulBA]
    omega
  have h2 : agmwMulBA w % 4 = 1 := by
    dsimp only [agmwMulBA]
    omega
  simp [mulReq, h1, h2]

theorem mulReq_pad (p : AGMWPartyState) (w : ℕ) (r : Fin 2) :
    mulReq p (agmwMulPad w r) =
      if p.openStarted w r then some (agmwSpecPad w r) else none := by
  obtain ⟨h1, h2⟩ := mulPad_div_mod w r
  dsimp only [mulReq]
  rw [h1, h2]
  fin_cases r <;> rfl

theorem mulReq_outSlot {p : AGMWPartyState} {m : ℕ} {sp : MulSpec} (h : mulReq p m = some sp) :
    sp.idU = mulOutSlot m ∧ sp.idV = mulOutSlot m := by
  rcases mul_cases m with ⟨w, rfl⟩ | ⟨w, rfl⟩ | ⟨w, r, rfl⟩
  · rw [mulReq_ab] at h
    split_ifs at h
    rw [Option.map_eq_some_iff] at h
    obtain ⟨_, _, rfl⟩ := h
    simp [mulOutSlot_ab, agmwSpecAB]
  · rw [mulReq_ba] at h
    split_ifs at h
    rw [Option.map_eq_some_iff] at h
    obtain ⟨_, _, rfl⟩ := h
    simp [mulOutSlot_ba, agmwSpecBA]
  · rw [mulReq_pad] at h
    split_ifs at h
    cases h
    simp [mulOutSlot_pad, agmwSpecPad]

theorem bhSlotBit_zero (c : ℕ) (sS : AGMWSimState) (iv : ℕ → Fin 2 → Option Bool)
    (f : ℕ → Bool) (i : Fin 2) : bhSlotBit c sS iv f i agmwSlotZero = false := rfl

theorem bhSlotBit_share (c : ℕ) (sS : AGMWSimState) (iv : ℕ → Fin 2 → Option Bool)
    (f : ℕ → Bool) (i : Fin 2) (w : ℕ) :
    bhSlotBit c sS iv f i (agmwSlotShare w) = bhShare c sS.party iv f i w := by
  have h1 : agmwSlotShare w ≠ 0 := by
    dsimp only [agmwSlotShare]
    omega
  have h2 : (agmwSlotShare w - 1) / 6 = w := by
    dsimp only [agmwSlotShare]
    omega
  have h3 : (agmwSlotShare w - 1) % 6 = 0 := by
    dsimp only [agmwSlotShare]
    omega
  simp [bhSlotBit, h1, h2, h3]

theorem bhSlotBit_locAnd (c : ℕ) (sS : AGMWSimState) (iv : ℕ → Fin 2 → Option Bool)
    (f : ℕ → Bool) (i : Fin 2) (w : ℕ) :
    bhSlotBit c sS iv f i (agmwSlotLocAnd w) =
      match (sS.party i).wireCmd w with
      | some (.gate (.and w₁ w₂)) =>
        agmwPickShare i (bhAcc c sS.party iv f w₁) && agmwPickShare i (bhAcc c sS.party iv f w₂)
      | _ => false := by
  have h1 : agmwSlotLocAnd w ≠ 0 := by
    dsimp only [agmwSlotLocAnd]
    omega
  have h2 : (agmwSlotLocAnd w - 1) / 6 = w := by
    dsimp only [agmwSlotLocAnd]
    omega
  have h3 : (agmwSlotLocAnd w - 1) % 6 = 1 := by
    dsimp only [agmwSlotLocAnd]
    omega
  simp [bhSlotBit, h1, h2, h3]

theorem bhSlotBit_mulOut (c : ℕ) (sS : AGMWSimState) (iv : ℕ → Fin 2 → Option Bool)
    (f : ℕ → Bool) (i : Fin 2) (m : ℕ) :
    bhSlotBit c sS iv f i (mulOutSlot m) = agmwPickShare i (bhMulShares c sS iv f m) := by
  obtain ⟨h1, h2, h3, h4⟩ := mulOutSlot_div_mod m
  simp only [bhSlotBit, h1, ↓reduceIte, h2, h3, Nat.add_sub_cancel, h4]

theorem bhMulShares_cross (c : ℕ) (sS : AGMWSimState) (iv : ℕ → Fin 2 → Option Bool)
    (f : ℕ → Bool) {m a b : ℕ} {sp : MulSpec} (hm : m % 4 = 0 ∨ m % 4 = 1)
    (hr : (sS.hm.mulSlots m).req 0 = some sp)
    (ha : sp.idA = agmwSlotShare a) (hb : sp.idB = agmwSlotShare b) :
    bhMulShares c sS iv f m =
      (f m, f m ^^ ((bhAcc c sS.party iv f a).1 && (bhAcc c sS.party iv f b).2)) := by
  have h1 : (agmwSlotShare a - 1) / 6 = a := by
    dsimp only [agmwSlotShare]
    omega
  have h2 : (agmwSlotShare b - 1) / 6 = b := by
    dsimp only [agmwSlotShare]
    omega
  rcases hm with hm | hm <;> simp [bhMulShares, hm, hr, ha, hb, h1, h2]

theorem bhMulShares_pad (c : ℕ) (sS : AGMWSimState) (iv : ℕ → Fin 2 → Option Bool)
    (f : ℕ → Bool) (w : ℕ) (r : Fin 2) :
    bhMulShares c sS iv f (agmwMulPad w r) = (bhPad c sS iv f w r, bhPad c sS iv f w r) := by
  obtain ⟨h1, h2⟩ := mulPad_div_mod w r
  dsimp only [bhMulShares]
  rw [h1, h2]
  fin_cases r <;> rfl

theorem mkHM_cap (c : ℕ) (sS : AGMWSimState) (iv : ℕ → Fin 2 → Option Bool) (f : ℕ → Bool) :
    (mkHM c sS iv f).cap = sS.hm.cap := rfl

theorem mkHM_corrupt (c : ℕ) (sS : AGMWSimState) (iv : ℕ → Fin 2 → Option Bool) (f : ℕ → Bool) :
    (mkHM c sS iv f).corrupt = sS.hm.corrupt := rfl

theorem mkHM_bits (c : ℕ) (sS : AGMWSimState) (iv : ℕ → Fin 2 → Option Bool) (f : ℕ → Bool)
    (i : Fin 2) (id : ℕ) :
    (agmwBank (mkHM c sS iv f) i).bits id =
      if ((agmwBank sS.hm i).bits id).isSome then some (bhSlotBit c sS iv f i id) else none := rfl

theorem mkHM_bits_raw (c : ℕ) (sS : AGMWSimState) (iv : ℕ → Fin 2 → Option Bool) (f : ℕ → Bool)
    (i : Fin 2) (id : ℕ) :
    ((mkHM c sS iv f).hcomAnd.hcom.bank i).bits id =
      if ((agmwBank sS.hm i).bits id).isSome then some (bhSlotBit c sS iv f i id) else none := rfl

theorem mkHM_req (c : ℕ) (sS : AGMWSimState) (iv : ℕ → Fin 2 → Option Bool) (f : ℕ → Bool)
    (m : ℕ) : ((mkHM c sS iv f).mulSlots m).req = (sS.hm.mulSlots m).req := rfl

theorem mkHM_shares (c : ℕ) (sS : AGMWSimState) (iv : ℕ → Fin 2 → Option Bool) (f : ℕ → Bool)
    (m : ℕ) : ((mkHM c sS iv f).mulSlots m).shares =
      if (sS.hm.mulSlots m).shares.isSome then some (bhMulShares c sS iv f m) else none := rfl

theorem mkHM_out (c : ℕ) (sS : AGMWSimState) (iv : ℕ → Fin 2 → Option Bool) (f : ℕ → Bool)
    (m : ℕ) : ((mkHM c sS iv f).mulSlots m).outCommitted = (sS.hm.mulSlots m).outCommitted := rfl

theorem mkHM_deliv (c : ℕ) (sS : AGMWSimState) (iv : ℕ → Fin 2 → Option Bool) (f : ℕ → Bool)
    (m : ℕ) : ((mkHM c sS iv f).mulSlots m).delivered = (sS.hm.mulSlots m).delivered := rfl

theorem mkHM_abort (c : ℕ) (sS : AGMWSimState) (iv : ℕ → Fin 2 → Option Bool) (f : ℕ → Bool)
    (m : ℕ) : ((mkHM c sS iv f).mulSlots m).aborted = (sS.hm.mulSlots m).aborted := rfl

theorem mkHM_pubEq (c : ℕ) (sS : AGMWSimState) (iv : ℕ → Fin 2 → Option Bool) (f : ℕ → Bool) :
    AGMWMulPubEq (mkHM c sS iv f) sS.hm :=
  ⟨rfl, fun i => ⟨rfl, fun id => by
      rw [mkHM_bits]
      cases (agmwBank sS.hm i).bits id <;> simp,
    rfl, rfl, rfl, rfl⟩,
   rfl, fun _ => rfl, fun m => by
      rw [mkHM_shares]
      cases (sS.hm.mulSlots m).shares <;> simp,
   fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

theorem mkHM_extractMulShare_none {c : ℕ} {sS : AGMWSimState} {iv : ℕ → Fin 2 → Option Bool}
    (f : ℕ → Bool) {i : Fin 2} {m : ℕ}
    (h : agmwExtractMulShare (sS.hm.stepInput i (.queryMul m)).1 = none) :
    agmwExtractMulShare ((mkHM c sS iv f).stepInput i (.queryMul m)).1 = none := by
  have his := (mkHM_pubEq c sS iv f).extractMulShare_isSome i m
  rw [h, Option.isSome_none, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at his
  exact his

theorem mkHM_extractMulShare_some {c : ℕ} {sS : AGMWSimState} {iv : ℕ → Fin 2 → Option Bool}
    (f : ℕ → Bool) {i : Fin 2} {m : ℕ} (hlt : m < sS.hm.cap)
    (hd : (sS.hm.mulSlots m).delivered i = true) (hs : (sS.hm.mulSlots m).shares.isSome = true) :
    agmwExtractMulShare ((mkHM c sS iv f).stepInput i (.queryMul m)).1 =
      some (agmwPickShare i (bhMulShares c sS iv f m)) := by
  simp [HComMulState.stepInput, mkHM_cap, mkHM_deliv, mkHM_shares, hlt, hd, hs,
    agmwExtractMulShare, agmwPickShare]

theorem hm_ext {h₁ h₂ : HComMulState} (hc : h₁.corrupt = h₂.corrupt)
    (hb : ∀ i, agmwBank h₁ i = agmwBank h₂ i)
    (ha : h₁.hcomAnd.andSlots = h₂.hcomAnd.andSlots)
    (hm : ∀ m, h₁.mulSlots m = h₂.mulSlots m) : h₁ = h₂ := by
  rcases h₁ with ⟨c1, ⟨⟨b1⟩, a1⟩, m1⟩
  rcases h₂ with ⟨c2, ⟨⟨b2⟩, a2⟩, m2⟩
  have hb' : b1 = b2 := funext hb
  have hm' : m1 = m2 := funext hm
  subst hc
  subst hb'
  subst ha
  subst hm'
  rfl

private theorem mkHM_congr_bits_mul {c : ℕ} {sS₁ sS₂ : AGMWSimState}
    {iv₁ iv₂ : ℕ → Fin 2 → Option Bool} {f₁ f₂ : ℕ → Bool} (hhm : sS₁.hm = sS₂.hm)
    (hbit : ∀ i id, ((agmwBank sS₁.hm i).bits id).isSome = true →
      bhSlotBit c sS₁ iv₁ f₁ i id = bhSlotBit c sS₂ iv₂ f₂ i id)
    (hmul : ∀ m, (sS₁.hm.mulSlots m).shares.isSome = true →
      bhMulShares c sS₁ iv₁ f₁ m = bhMulShares c sS₂ iv₂ f₂ m) :
    mkHM c sS₁ iv₁ f₁ = mkHM c sS₂ iv₂ f₂ := by
  refine hm_ext (by simp [mkHM, hhm]) (fun i => ?_) (by simp [mkHM, hhm]) (fun m => ?_)
  · refine HComState.ext (by simp [mkHM, agmwBank, hhm]) (funext fun id => ?_)
      (by simp [mkHM, agmwBank, hhm]) (by simp [mkHM, agmwBank, hhm])
      (by simp [mkHM, agmwBank, hhm]) (by simp [mkHM, agmwBank, hhm])
    rw [mkHM_bits, mkHM_bits, ← hhm]
    by_cases hs : ((agmwBank sS₁.hm i).bits id).isSome = true
    · simp only [ite_eq_left hs, hbit i id hs]
    · simp only [ite_eq_right hs]
  · dsimp only [mkHM]
    rw [← hhm]
    congr 1
    by_cases hs : (sS₁.hm.mulSlots m).shares.isSome = true
    · simp only [ite_eq_left hs, hmul m hs]
    · simp only [ite_eq_right hs]

/-! ### `readySharesFuel` congruence and stability -/

theorem evalShareI_congr {iv₁ iv₂ : ℕ → Fin 2 → Option Bool} {f₁ f₂ : ℕ → Bool}
    {a₁ a₂ : ℕ → Bool × Bool} {i : Fin 2} {w : ℕ} {op : AuthGMWWireOp 2}
    (hiv : iv₁ w i = iv₂ w i) (ha : ∀ u ∈ op.deps, a₁ u = a₂ u)
    (hf : (agmwAsAnd op).isSome = true →
      f₁ (agmwMulAB w) = f₂ (agmwMulAB w) ∧ f₁ (agmwMulBA w) = f₂ (agmwMulBA w)) :
    evalShareI iv₁ f₁ a₁ i w op = evalShareI iv₂ f₂ a₂ i w op := by
  cases op with
  | input _ => simp [evalShareI, agmwAsAnd, agmwLocalShare, hiv]
  | gate g =>
    cases g with
    | const _ => rfl
    | not w₁ =>
      simp [evalShareI, agmwAsAnd, agmwLocalShare, ha w₁ (by simp [AuthGMWWireOp.deps])]
    | xor w₁ w₂ =>
      simp [evalShareI, agmwAsAnd, agmwLocalShare, ha w₁ (by simp [AuthGMWWireOp.deps]),
        ha w₂ (by simp [AuthGMWWireOp.deps])]
    | and w₁ w₂ =>
      obtain ⟨hf1, hf2⟩ := hf rfl
      simp [evalShareI, agmwAsAnd, ha w₁ (by simp [AuthGMWWireOp.deps]),
        ha w₂ (by simp [AuthGMWWireOp.deps]), hf1, hf2]

theorem readySharesFuel_congr {iv₁ iv₂ : ℕ → Fin 2 → Option Bool}
    {rOp₁ rOp₂ : ℕ → Option (AuthGMWWireOp 2)} {f₁ f₂ : ℕ → Bool} (hr : rOp₁ = rOp₂)
    (hiv : ∀ w i, (rOp₁ w).isSome = true → iv₁ w i = iv₂ w i)
    (hf : ∀ w op, rOp₁ w = some op → (agmwAsAnd op).isSome = true →
      f₁ (agmwMulAB w) = f₂ (agmwMulAB w) ∧ f₁ (agmwMulBA w) = f₂ (agmwMulBA w)) :
    ∀ k w, readySharesFuel iv₁ rOp₁ f₁ k w = readySharesFuel iv₂ rOp₂ f₂ k w := by
  subst hr
  intro k
  induction k with
  | zero =>
    intro _
    rfl
  | succ k ih =>
    intro w
    dsimp only [readySharesFuel]
    cases hw : rOp₁ w with
    | none => rfl
    | some op =>
      have his : (rOp₁ w).isSome = true := by simp [hw]
      exact Prod.ext (evalShareI_congr (hiv w 0 his) (fun u _ => ih u) (hf w op hw))
        (evalShareI_congr (hiv w 1 his) (fun u _ => ih u) (hf w op hw))

private theorem readySharesFuel_stable {iv : ℕ → Fin 2 → Option Bool}
    {rOp : ℕ → Option (AuthGMWWireOp 2)} {f : ℕ → Bool} {depth : ℕ → ℕ}
    (hd : ∀ w op, rOp w = some op → ∀ u ∈ op.deps, depth u < depth w) :
    ∀ k₁ k₂ w, depth w < k₁ → depth w < k₂ →
      readySharesFuel iv rOp f k₁ w = readySharesFuel iv rOp f k₂ w := by
  intro k₁
  induction k₁ with
  | zero =>
    intro _ _ h
    omega
  | succ k₁ ih =>
    intro k₂ w h1 h2
    cases k₂ with
    | zero => omega
    | succ k₂ =>
      dsimp only [readySharesFuel]
      cases hw : rOp w with
      | none => rfl
      | some op =>
        have hstep : ∀ u ∈ op.deps,
            readySharesFuel iv rOp f k₁ u = readySharesFuel iv rOp f k₂ u := fun u hu =>
          ih k₂ u (by
            have := hd w op hw u hu
            omega) (by
            have := hd w op hw u hu
            omega)
        exact Prod.ext (evalShareI_congr rfl hstep fun _ => ⟨rfl, rfl⟩)
          (evalShareI_congr rfl hstep fun _ => ⟨rfl, rfl⟩)

theorem readySharesFuel_update_of_isSome {iv : ℕ → Fin 2 → Option Bool}
    {rOp : ℕ → Option (AuthGMWWireOp 2)} {f : ℕ → Bool} {w₀ : ℕ} {op₀ : AuthGMWWireOp 2}
    (hnone : rOp w₀ = none)
    (hclosed : ∀ w op, rOp w = some op → ∀ u ∈ op.deps, (rOp u).isSome = true) :
    ∀ k w, (rOp w).isSome = true →
      readySharesFuel iv (Function.update rOp w₀ (some op₀)) f k w =
        readySharesFuel iv rOp f k w := by
  intro k
  induction k with
  | zero =>
    intro _ _
    rfl
  | succ k ih =>
    intro w hw
    have hne : w ≠ w₀ := fun e => by
      rw [e, hnone] at hw
      cases hw
    dsimp only [readySharesFuel]
    rw [Function.update_of_ne hne]
    cases hop : rOp w with
    | none => rfl
    | some op =>
      have hstep : ∀ u ∈ op.deps,
          readySharesFuel iv (Function.update rOp w₀ (some op₀)) f k u =
            readySharesFuel iv rOp f k u := fun u hu => ih u (hclosed w op hop u hu)
      exact Prod.ext (evalShareI_congr rfl hstep fun _ => ⟨rfl, rfl⟩)
        (evalShareI_congr rfl hstep fun _ => ⟨rfl, rfl⟩)

theorem bhAcc_update_pad {c : ℕ} (pt : Fin 2 → AGMWPartyState) (iv : ℕ → Fin 2 → Option Bool)
    (ω : Coins c) {w : ℕ} (r : Fin 2) (hm : agmwMulPad w r < 6 * c + 1) (u : Bool) :
    bhAcc c pt iv (coinAt (Function.update ω ⟨agmwMulPad w r, hm⟩ u)) =
      bhAcc c pt iv (coinAt ω) := by
  funext w'
  refine readySharesFuel_congr rfl (fun _ _ _ => rfl) (fun w'' _ _ _ => ?_) c w'
  have := r.isLt
  exact ⟨coinAt_update_ne ω hm u (by
      dsimp only [agmwMulAB, agmwMulPad]
      omega),
    coinAt_update_ne ω hm u (by
      dsimp only [agmwMulBA, agmwMulPad]
      omega)⟩

theorem bhShare_update_pad {c : ℕ} (pt : Fin 2 → AGMWPartyState) (iv : ℕ → Fin 2 → Option Bool)
    (ω : Coins c) {w : ℕ} (r : Fin 2) (hm : agmwMulPad w r < 6 * c + 1) (u : Bool)
    (i : Fin 2) (w' : ℕ) :
    bhShare c pt iv (coinAt (Function.update ω ⟨agmwMulPad w r, hm⟩ u)) i w' =
      bhShare c pt iv (coinAt ω) i w' := by
  dsimp only [bhShare]
  rw [bhAcc_update_pad]
  by_cases hsc : (pt i).shareCommitted w' = true
  · simp only [ite_eq_left hsc]
    cases (pt i).wireCmd w' with
    | none => rfl
    | some op =>
      have := r.isLt
      exact evalShareI_congr rfl (fun _ _ => rfl) fun _ =>
        ⟨coinAt_update_ne ω hm u (by
            dsimp only [agmwMulAB, agmwMulPad]
            omega),
         coinAt_update_ne ω hm u (by
            dsimp only [agmwMulBA, agmwMulPad]
            omega)⟩
  · simp only [ite_eq_right hsc]

/-! ### `mkHM` update commutativity and `HComMulState` bank helpers -/

theorem bhMul_slot_congr_hm {c : ℕ} {sS : AGMWSimState} {hm' : HComMulState}
    {iv : ℕ → Fin 2 → Option Bool} {f : ℕ → Bool}
    (hop : ∀ s w r, (agmwBank hm' s).opened (agmwLinOpen w r) =
      (agmwBank sS.hm s).opened (agmwLinOpen w r))
    (hreq : ∀ m, (hm'.mulSlots m).req 0 = (sS.hm.mulSlots m).req 0) :
    (∀ m, bhMulShares c { sS with hm := hm' } iv f m = bhMulShares c sS iv f m) ∧
      (∀ k id, bhSlotBit c { sS with hm := hm' } iv f k id = bhSlotBit c sS iv f k id) := by
  have hpad : ∀ w r, bhPad c { sS with hm := hm' } iv f w r = bhPad c sS iv f w r := fun w r => by
    dsimp only [bhPad]
    rw [hop]
  have hmul : ∀ m, bhMulShares c { sS with hm := hm' } iv f m = bhMulShares c sS iv f m :=
    fun m => by
      dsimp only [bhMulShares]
      simp only [hpad, hreq]
  exact ⟨hmul, fun k id => by
    dsimp only [bhSlotBit]
    simp only [hmul]⟩

theorem bank_bits_false_set {hm : HComMulState}
    (h : ∀ k id b, (agmwBank hm k).bits id = some b → b = false) (i : Fin 2) (id₀ : ℕ) :
    ∀ k id b, (agmwBank (hm.setBankBit i id₀ false) k).bits id = some b → b = false := by
  intro k id b hb
  by_cases hk : k = i
  · subst hk
    simp only [agmwBank, HComMulState.setBankBit, Function.update_self] at hb
    by_cases he : id = id₀
    · subst he
      simp only [Function.update_self, Option.some.injEq] at hb
      exact hb.symm
    · simp only [Function.update_of_ne he] at hb
      exact h k id b hb
  · simp only [agmwBank, HComMulState.setBankBit, Function.update_of_ne hk] at hb
    exact h k id b hb

theorem bank_cap_set {hm : HComMulState} (i k : Fin 2) (id : ℕ) (b : Bool) :
    (agmwBank (hm.setBankBit i id b) k).cap = (agmwBank hm k).cap := by
  by_cases hk : k = i <;> simp [agmwBank, HComMulState.setBankBit, hk]

theorem bank_bits_set_isSome (hm : HComMulState) (i k : Fin 2) (id₀ id : ℕ) (b : Bool) :
    ((agmwBank (hm.setBankBit i id₀ b) k).bits id).isSome =
      if k = i ∧ id = id₀ then true else ((agmwBank hm k).bits id).isSome := by
  by_cases hk : k = i <;> by_cases he : id = id₀ <;>
    simp [agmwBank, HComMulState.setBankBit, hk, he]

theorem bank_opened_set (hm : HComMulState) (i k : Fin 2) (id₀ : ℕ) (b : Bool) :
    (agmwBank (hm.setBankBit i id₀ b) k).opened = (agmwBank hm k).opened := by
  by_cases hk : k = i <;> simp [agmwBank, HComMulState.setBankBit, hk]

theorem bank_setOpened_bits (hm : HComMulState) (i k : Fin 2) (ids : List ℕ) (v : Bool) :
    (agmwBank (agmwSetBankOpened hm i ids v) k).bits = (agmwBank hm k).bits := by
  by_cases hk : k = i <;> simp [agmwBank, agmwSetBankOpened, hk]

theorem bank_setOpened_cap (hm : HComMulState) (i k : Fin 2) (ids : List ℕ) (v : Bool) :
    (agmwBank (agmwSetBankOpened hm i ids v) k).cap = (agmwBank hm k).cap := by
  by_cases hk : k = i <;> simp [agmwBank, agmwSetBankOpened, hk]

theorem bank_setOpened_ne (hm : HComMulState) (i k : Fin 2) {ids ids' : List ℕ} (v : Bool)
    (hne : ids' ≠ ids) :
    (agmwBank (agmwSetBankOpened hm i ids v) k).opened ids' = (agmwBank hm k).opened ids' := by
  by_cases hk : k = i <;> simp [agmwBank, agmwSetBankOpened, hk, hne]

theorem mkHM_setBankBit {c : ℕ} {sS : AGMWSimState} {iv : ℕ → Fin 2 → Option Bool}
    {f : ℕ → Bool} {i : Fin 2} {id : ℕ} {b : Bool} (hbit : bhSlotBit c sS iv f i id = b) :
    (mkHM c sS iv f).setBankBit i id b =
      mkHM c { sS with hm := sS.hm.setBankBit i id false } iv f := by
  obtain ⟨hmul, hsb⟩ := bhMul_slot_congr_hm (c := c) (sS := sS) (iv := iv) (f := f)
    (hm' := sS.hm.setBankBit i id false) (fun s _ _ => by rw [bank_opened_set]) (fun _ => rfl)
  refine hm_ext rfl (fun k => ?_) rfl (fun m => by
    simp only [mkHM, hmul]
    rfl)
  by_cases hk : k = i
  · subst hk
    refine HComState.ext (by simp [mkHM, agmwBank, HComMulState.setBankBit]) (funext fun id' => ?_)
      (by simp [mkHM, agmwBank, HComMulState.setBankBit])
      (by simp [mkHM, agmwBank, HComMulState.setBankBit])
      (by simp [mkHM, agmwBank, HComMulState.setBankBit])
      (by simp [mkHM, agmwBank, HComMulState.setBankBit])
    by_cases he : id' = id
    · subst he
      simp only [mkHM, hsb]
      simp [agmwBank, HComMulState.setBankBit, hbit]
    · simp only [mkHM, hsb]
      simp only [agmwBank, HComMulState.setBankBit, Function.update_self, Function.update_of_ne he]
      exact if_congr Iff.rfl rfl rfl
  · simp only [mkHM, hsb]
    simp only [agmwBank, HComMulState.setBankBit, Function.update_of_ne hk]
    congr 1

theorem mkHM_setOpened_ne {c : ℕ} {sS : AGMWSimState} {iv : ℕ → Fin 2 → Option Bool}
    {f : ℕ → Bool} {i : Fin 2} {ids : List ℕ} {v : Bool} (hne : ∀ w r, ids ≠ agmwLinOpen w r) :
    agmwSetBankOpened (mkHM c sS iv f) i ids v =
      mkHM c { sS with hm := agmwSetBankOpened sS.hm i ids v } iv f := by
  obtain ⟨hmul, hsb⟩ := bhMul_slot_congr_hm (c := c) (sS := sS) (iv := iv) (f := f)
    (hm' := agmwSetBankOpened sS.hm i ids v)
    (fun s w r => bank_setOpened_ne sS.hm i s v (hne w r).symm) (fun _ => rfl)
  refine hm_ext rfl (fun k => ?_) rfl (fun m => by
    simp only [mkHM, hmul]
    rfl)
  by_cases hk : k = i
  · subst hk
    simp only [mkHM, hsb]
    simp only [agmwBank, agmwSetBankOpened, Function.update_self]
    congr 1
  · simp only [mkHM, hsb]
    simp only [agmwBank, agmwSetBankOpened, Function.update_of_ne hk]
    congr 1

theorem mkHM_simProveAnd (c : ℕ) (sS : AGMWSimState) (iv : ℕ → Fin 2 → Option Bool)
    (f : ℕ → Bool) (i : Fin 2) (a b d : ℕ) :
    agmwSimProveAnd i a b d (mkHM c sS iv f) =
      mkHM c { sS with hm := agmwSimProveAnd i a b d sS.hm } iv f := by
  dsimp only [agmwSimProveAnd]
  change (if sS.hm.hcomAnd.andSlots i d = .idle then _ else _) = _
  split_ifs <;> rfl

theorem mkHM_setMul_same_req (c : ℕ) (sS : AGMWSimState) (iv : ℕ → Fin 2 → Option Bool)
    (f : ℕ → Bool) (mId : ℕ) (sl : MulSlot) (hreq : sl.req 0 = (sS.hm.mulSlots mId).req 0) :
    (mkHM c sS iv f).setMul mId
        { sl with shares := if sl.shares.isSome then some (bhMulShares c sS iv f mId) else none } =
      mkHM c { sS with hm := sS.hm.setMul mId sl } iv f := by
  obtain ⟨hmul, hsb⟩ := bhMul_slot_congr_hm (c := c) (sS := sS) (iv := iv) (f := f)
    (hm' := sS.hm.setMul mId sl) (fun _ _ _ => rfl) (fun m => by
      by_cases hm : m = mId <;> simp [HComMulState.setMul, hm, hreq])
  refine hm_ext rfl (fun k => by
      simp only [mkHM, hsb]
      rfl)
    rfl fun m => by
      by_cases hm : m = mId <;> (
        simp only [mkHM, hmul]
        simp [HComMulState.setMul, hm])

theorem mkHM_reqMul {c : ℕ} {sS : AGMWSimState} {iv : ℕ → Fin 2 → Option Bool} {f : ℕ → Bool}
    {i : Fin 2} {mId : ℕ} {sp : MulSpec}
    (hsh_none : (sS.hm.mulSlots mId).shares = none)
    (hout_none : ∀ k, (agmwBank sS.hm k).bits (mulOutSlot mId) = none) :
    ((mkHM c sS iv f).stepInput i (.reqMul mId sp)).2 =
      mkHM c { sS with hm := (sS.hm.stepInput i (.reqMul mId sp)).2 } iv f := by
  dsimp only [HComMulState.stepInput]
  rw [mkHM_cap, mkHM_req]
  by_cases hg : (decide (mId < sS.hm.cap) && sp.inBounds sS.hm.cap &&
      ((sS.hm.mulSlots mId).req i).isNone) = true
  · simp only [ite_eq_left hg]
    set sl := { sS.hm.mulSlots mId with
      req := Function.update (sS.hm.mulSlots mId).req i (some sp) }
    have hmul_ne : ∀ m, m ≠ mId →
        bhMulShares c { sS with hm := sS.hm.setMul mId sl } iv f m =
          bhMulShares c sS iv f m := fun m hne => by
      dsimp only [bhMulShares, HComMulState.setMul]
      simp only [Function.update_of_ne hne]
      rfl
    refine hm_ext rfl (fun k => ?_) rfl (fun m => ?_)
    · refine HComState.ext rfl (funext fun id => ?_) rfl rfl rfl rfl
      change (agmwBank (mkHM c sS iv f) k).bits id =
        (agmwBank (mkHM c { sS with hm := sS.hm.setMul mId sl } iv f) k).bits id
      rw [mkHM_bits, mkHM_bits]
      change (if ((agmwBank sS.hm k).bits id).isSome then _ else _) =
        (if ((agmwBank sS.hm k).bits id).isSome then _ else _)
      by_cases hs : ((agmwBank sS.hm k).bits id).isSome = true
      · simp only [ite_eq_left hs, Option.some.injEq]
        rcases slot_cases id with rfl | ⟨w, rfl⟩ | ⟨w, rfl⟩ | ⟨m, rfl⟩
        · rfl
        · rw [bhSlotBit_share, bhSlotBit_share]
        · rw [bhSlotBit_locAnd, bhSlotBit_locAnd]
        · rw [bhSlotBit_mulOut, bhSlotBit_mulOut,
            hmul_ne m (fun e => by
              rw [e, hout_none k] at hs
              cases hs)]
      · simp only [ite_eq_right hs]
    · by_cases hm : m = mId
      · subst hm
        simp [mkHM, HComMulState.setMul, sl, hsh_none]
      · simp only [mkHM, hmul_ne m hm]
        simp [HComMulState.setMul, hm]
  · simp only [ite_eq_right hg]

theorem mkHM_congr_same_wire {c : ℕ} {pt₁ pt₂ : Fin 2 → AGMWPartyState} {hm : HComMulState}
    {iv : ℕ → Fin 2 → Option Bool} {f : ℕ → Bool}
    (hcmd : ∀ k, (pt₁ k).wireCmd = (pt₂ k).wireCmd)
    (hsc : ∀ k, (pt₁ k).shareCommitted = (pt₂ k).shareCommitted)
    (hrd : (pt₁ 0).ready = (pt₂ 0).ready)
    (hos : ∀ k, (pt₁ k).openSent = (pt₂ k).openSent) :
    (∀ k, bhShare c pt₁ iv f k = bhShare c pt₂ iv f k) ∧
      mkHM c ⟨pt₁, hm⟩ iv f = mkHM c ⟨pt₂, hm⟩ iv f := by
  have hro : readyOp pt₁ = readyOp pt₂ := by
    funext w
    simp [readyOp, hrd, hcmd 0]
  have hacc : bhAcc c pt₁ iv f = bhAcc c pt₂ iv f := by
    dsimp only [bhAcc]
    rw [hro]
  have hsh : ∀ k, bhShare c pt₁ iv f k = bhShare c pt₂ iv f k := fun k => by
    funext w
    simp [bhShare, hsc k, hcmd k, hacc]
  have hpad : ∀ w r, bhPad c ⟨pt₁, hm⟩ iv f w r = bhPad c ⟨pt₂, hm⟩ iv f w r := fun w r => by
    simp [bhPad, hos, hsh]
  have hmul : ∀ m, bhMulShares c ⟨pt₁, hm⟩ iv f m = bhMulShares c ⟨pt₂, hm⟩ iv f m := fun m => by
    dsimp only [bhMulShares]
    simp only [hacc, hpad]
  exact ⟨hsh, mkHM_congr_bits_mul rfl
    (fun k id _ => by
      dsimp only [bhSlotBit]
      simp only [hsh, hcmd, hacc, hmul])
    (fun m _ => hmul m)⟩

/-! ### Both-honest ideal-state invariant `Inv` -/

/-- Both-honest invariant on ideal execution states `(sS, sF)`. -/
structure Inv (c : ℕ) (C : Finset (Fin 2)) (sI : AGMWIdealState) : Prop where
  /-- Shadow `fHComMul` corruption set equals `C`. -/
  hm_corrupt : sI.1.hm.corrupt = C
  /-- Both shadow banks have capacity `6 * c + 1`. -/
  hm_cap : ∀ i, (agmwBank sI.1.hm i).cap = 6 * c + 1
  /-- Every committed bit in the shadow `fHComMul` is dummy `false`. -/
  hm_bits_false : ∀ i id b, (agmwBank sI.1.hm i).bits id = some b → b = false
  /-- Every computed share pair in the shadow `fHComMul` is dummy `(false, false)`. -/
  hm_shares_false : ∀ m uv, (sI.1.hm.mulSlots m).shares = some uv → uv = (false, false)
  /-- Ideal `fAuthGMW` capacity equals `c`. -/
  f_cap : sI.2.cap = c
  /-- Every owner-submitted input command has a stored input bit. -/
  f_inVal_some : ∀ i w, sI.2.wireCmd w i = some (.input i) → (sI.2.inputVal w i).isSome = true
  /-- Shadow readiness matches ideal `wires` occupancy for both parties. -/
  f_ready : ∀ i w, (sI.1.party i).ready w = (sI.2.wires w).isSome
  /-- Shadow `opened` occupancy matches ideal `opened` flags. -/
  f_opened : ∀ i w, ((sI.1.party i).opened w).isSome = sI.2.opened w i
  /-- Every ideally opened wire has been delivered. -/
  f_opened_wire : ∀ i w, sI.2.opened w i = true → (sI.2.wires w).isSome = true
  /-- Shadow abort flag matches ideal abort flag. -/
  f_aborted : ∀ i, (sI.1.party i).aborted = sI.2.aborted
  /-- Every ready wire has matching shadow commands and evaluates to its stored ideal bit. -/
  f_ready_eval : ∀ w, (sI.1.party 0).ready w = true →
    ∃ op v, (sI.1.party 0).wireCmd w = some op ∧ (sI.1.party 1).wireCmd w = some op ∧
      sI.2.wires w = some v ∧ sI.2.evalWireOp w op = some v
  /-- Ready wires are in bounds and have committed shares. -/
  p_ready_lt : ∀ i w, (sI.1.party i).ready w = true →
    w < c ∧ (sI.1.party i).shareCommitted w = true
  /-- Share-committed wires have been started. -/
  p_shCom_started : ∀ i w, (sI.1.party i).shareCommitted w = true → (sI.1.party i).started w = true
  /-- Started wires record the ideal wire command and have ready dependencies. -/
  p_started_cmd : ∀ i w, (sI.1.party i).started w = true →
    ∃ op, (sI.1.party i).wireCmd w = some op ∧ sI.2.wireCmd w i = some op ∧
      ∀ u ∈ op.deps, (sI.1.party 0).ready u = true
  /-- Share-committed AND wires have both cross-term shares delivered to party `i`. -/
  p_shCom_and : ∀ i w, (sI.1.party i).shareCommitted w = true →
    ((sI.1.party i).wireCmd w |>.bind agmwAsAnd).isSome = true →
    (sI.1.hm.mulSlots (agmwMulAB w)).delivered i = true ∧
      (sI.1.hm.mulSlots (agmwMulBA w)).delivered i = true
  /-- Started openings come from ready wires with an ideal open vote and committed zero slot. -/
  p_openStarted : ∀ i w r, (sI.1.party i).openStarted w r = true →
    (sI.1.party i).ready w = true ∧ sI.2.openVote w r i = true ∧
      (sI.1.party i).zeroCommitted = true
  /-- Sent openings are by sender `1 - r`, started, and follow delivery of the pad share. -/
  p_openSent : ∀ i w r, (sI.1.party i).openSent w r = true →
    i = 1 - r ∧ (sI.1.party i).openStarted w r = true ∧
      (sI.1.hm.mulSlots (agmwMulPad w r)).delivered i = true
  /-- Padded-share linear opening occupancy equals `openSent`. -/
  p_openLin : ∀ i w r, ((agmwBank sI.1.hm i).opened (agmwLinOpen w r)).isSome =
    (sI.1.party i).openSent w r
  /-- Unified commitment-slot occupancy table. -/
  b_occ : ∀ i id, ((agmwBank sI.1.hm i).bits id).isSome = slotOcc sI.1.party sI.1.hm i id
  /-- Unified multiplication-request table. -/
  m_req : ∀ i m, (sI.1.hm.mulSlots m).req i = mulReq (sI.1.party i) m
  /-- Computed multiplication slots have matching requests from both parties. -/
  m_shares_req : ∀ m, (sI.1.hm.mulSlots m).shares.isSome = true →
    ∃ sp, (sI.1.hm.mulSlots m).req 0 = some sp ∧ (sI.1.hm.mulSlots m).req 1 = some sp
  /-- Committed multiplication outputs imply computed shares. -/
  m_out_shares : ∀ m i, (sI.1.hm.mulSlots m).outCommitted i = true →
    (sI.1.hm.mulSlots m).shares.isSome = true
  /-- Delivered multiplication shares imply both parties' outputs are committed. -/
  m_deliv_out : ∀ m i, (sI.1.hm.mulSlots m).delivered i = true →
    (sI.1.hm.mulSlots m).outCommitted 0 = true ∧ (sI.1.hm.mulSlots m).outCommitted 1 = true
  /-- Acyclic topological depth witness bounded by `readyCard c sI.1.party`. -/
  dag : ∃ depth : ℕ → ℕ,
    (∀ w, (sI.1.party 0).ready w = true → depth w < readyCard c sI.1.party) ∧
    (∀ w op, readyOp sI.1.party w = some op → ∀ u ∈ op.deps, depth u < depth w)

theorem Inv.init (c : ℕ) (C : Finset (Fin 2)) :
    Inv c C (AGMWSimState.init c C, { cap := c }) :=
  { hm_corrupt := rfl, hm_cap := fun _ => rfl
    hm_bits_false := by simp [AGMWSimState.init, agmwBank, HComMulState.init, HComAndState.init,
      HCom2State.init]
    hm_shares_false := by simp [AGMWSimState.init, HComMulState.init]
    f_cap := rfl, f_inVal_some := by simp, f_ready := fun _ _ => rfl
    f_opened := fun _ _ => rfl, f_opened_wire := by simp, f_aborted := fun _ => rfl
    f_ready_eval := by simp [AGMWSimState.init]
    p_ready_lt := by simp [AGMWSimState.init], p_shCom_started := by simp [AGMWSimState.init]
    p_started_cmd := by simp [AGMWSimState.init], p_shCom_and := by simp [AGMWSimState.init]
    p_openStarted := by simp [AGMWSimState.init], p_openSent := by simp [AGMWSimState.init]
    p_openLin := fun _ _ _ => rfl
    b_occ := fun i id => by
      rcases slot_cases id with rfl | ⟨w, rfl⟩ | ⟨w, rfl⟩ | ⟨m, rfl⟩
      · rfl
      · rw [slotOcc_share]
        rfl
      · rw [slotOcc_locAnd]
        rfl
      · rw [slotOcc_mulOut]
        rfl
    m_req := fun i m => by
      rcases mul_cases m with ⟨w, rfl⟩ | ⟨w, rfl⟩ | ⟨w, r, rfl⟩
      · rw [mulReq_ab]
        rfl
      · rw [mulReq_ba]
        rfl
      · rw [mulReq_pad]
        rfl
    m_shares_req := by simp [AGMWSimState.init, HComMulState.init]
    m_out_shares := by simp [AGMWSimState.init, HComMulState.init]
    m_deliv_out := by simp [AGMWSimState.init, HComMulState.init]
    dag := ⟨fun _ => 0, by simp [AGMWSimState.init], by simp [readyOp, AGMWSimState.init]⟩ }

/-! ### Derived properties of `Inv` -/

section Derived

variable {c : ℕ} {C : Finset (Fin 2)} {sI : AGMWIdealState}

theorem Inv.b_zero (hI : Inv c C sI) (i : Fin 2) :
    ((agmwBank sI.1.hm i).bits agmwSlotZero).isSome = (sI.1.party i).zeroCommitted :=
  hI.b_occ i agmwSlotZero

theorem Inv.b_share (hI : Inv c C sI) (i : Fin 2) (w : ℕ) :
    ((agmwBank sI.1.hm i).bits (agmwSlotShare w)).isSome = (sI.1.party i).shareCommitted w :=
  (hI.b_occ i _).trans (slotOcc_share ..)

theorem Inv.b_locAnd (hI : Inv c C sI) (i : Fin 2) (w : ℕ) :
    ((agmwBank sI.1.hm i).bits (agmwSlotLocAnd w)).isSome = isStartedAnd (sI.1.party i) w :=
  (hI.b_occ i _).trans (slotOcc_locAnd ..)

theorem Inv.b_mulOut (hI : Inv c C sI) (i : Fin 2) (m : ℕ) :
    ((agmwBank sI.1.hm i).bits (mulOutSlot m)).isSome = (sI.1.hm.mulSlots m).outCommitted i :=
  (hI.b_occ i _).trans (slotOcc_mulOut ..)

theorem Inv.m_req_ab (hI : Inv c C sI) (i : Fin 2) (w : ℕ) :
    (sI.1.hm.mulSlots (agmwMulAB w)).req i =
      if (sI.1.party i).started w then
        ((sI.1.party i).wireCmd w |>.bind agmwAsAnd).map fun q => agmwSpecAB w q.1 q.2
      else none :=
  (hI.m_req i _).trans (mulReq_ab ..)

theorem Inv.m_req_ba (hI : Inv c C sI) (i : Fin 2) (w : ℕ) :
    (sI.1.hm.mulSlots (agmwMulBA w)).req i =
      if (sI.1.party i).started w then
        ((sI.1.party i).wireCmd w |>.bind agmwAsAnd).map fun q => agmwSpecBA w q.1 q.2
      else none :=
  (hI.m_req i _).trans (mulReq_ba ..)

theorem Inv.m_req_pad (hI : Inv c C sI) (i : Fin 2) (w : ℕ) (r : Fin 2) :
    (sI.1.hm.mulSlots (agmwMulPad w r)).req i =
      if (sI.1.party i).openStarted w r then some (agmwSpecPad w r) else none :=
  (hI.m_req i _).trans (mulReq_pad ..)

theorem Inv.shares_none_of_req_none (hI : Inv c C sI) {i : Fin 2} {m : ℕ}
    (hr : (sI.1.hm.mulSlots m).req i = none) : (sI.1.hm.mulSlots m).shares = none := by
  cases hs : (sI.1.hm.mulSlots m).shares with
  | none => rfl
  | some _ =>
    obtain ⟨_, r0, r1⟩ := hI.m_shares_req m (by simp [hs])
    fin_cases i <;> simp_all

theorem Inv.out_none_of_shares_none (hI : Inv c C sI) {m : ℕ}
    (hs : (sI.1.hm.mulSlots m).shares = none) (k : Fin 2) :
    (agmwBank sI.1.hm k).bits (mulOutSlot m) = none := by
  cases hb : (agmwBank sI.1.hm k).bits (mulOutSlot m) with
  | none => rfl
  | some _ =>
    have ho : (sI.1.hm.mulSlots m).outCommitted k = true := by
      rw [← hI.b_mulOut k m, hb]
      rfl
    have := hI.m_out_shares m k ho
    rw [hs] at this
    cases this

theorem Inv.req0_cross_deps (hI : Inv c C sI) {m : ℕ} {sp : MulSpec}
    (hm : m % 4 = 0 ∨ m % 4 = 1) (hr0 : (sI.1.hm.mulSlots m).req 0 = some sp) :
    ∃ a b, sp.idA = agmwSlotShare a ∧ sp.idB = agmwSlotShare b ∧
      (sI.1.party 0).ready a = true ∧ (sI.1.party 0).ready b = true := by
  have h0 := (hI.m_req 0 m).symm.trans hr0
  dsimp only [mulReq] at h0
  rcases hm with hm | hm <;> simp only [hm] at h0 <;>
    (split_ifs at h0 with hst
     obtain ⟨op, hc, _, hd⟩ := hI.p_started_cmd 0 (m / 4) hst
     rw [hc, Option.bind_some, Option.map_eq_some_iff] at h0
     obtain ⟨⟨w₁, w₂⟩, ha, rfl⟩ := h0
     have hop := agmwAsAnd_eq_some_iff.mp ha
     subst hop)
  · exact ⟨w₁, w₂, rfl, rfl, hd w₁ (by simp [AuthGMWWireOp.deps]),
      hd w₂ (by simp [AuthGMWWireOp.deps])⟩
  · exact ⟨w₂, w₁, rfl, rfl, hd w₂ (by simp [AuthGMWWireOp.deps]),
      hd w₁ (by simp [AuthGMWWireOp.deps])⟩

theorem Inv.ready_eq (hI : Inv c C sI) (i : Fin 2) (w : ℕ) :
    (sI.1.party i).ready w = (sI.1.party 0).ready w :=
  (hI.f_ready i w).trans (hI.f_ready 0 w).symm

theorem Inv.not_shCom_of_not_started (hI : Inv c C sI) {i : Fin 2} {w : ℕ}
    (hns : (sI.1.party i).started w = false) : (sI.1.party i).shareCommitted w = false := by
  cases h : (sI.1.party i).shareCommitted w with
  | false => rfl
  | true =>
    have := hI.p_shCom_started i w h
    rw [hns] at this
    cases this

theorem Inv.not_ready0_of_not_shCom (hI : Inv c C sI) {i : Fin 2} {w : ℕ}
    (hnsc : (sI.1.party i).shareCommitted w = false) : (sI.1.party 0).ready w = false := by
  cases h : (sI.1.party 0).ready w with
  | false => rfl
  | true =>
    have := (hI.p_ready_lt i w ((hI.ready_eq i w).trans h)).2
    rw [hnsc] at this
    cases this

theorem Inv.readyOp_isSome (hI : Inv c C sI) (w : ℕ) :
    (readyOp sI.1.party w).isSome = (sI.1.party 0).ready w := by
  dsimp only [readyOp]
  cases hr : (sI.1.party 0).ready w with
  | false => simp
  | true =>
    obtain ⟨op, _, hc0, _⟩ := hI.f_ready_eval w hr
    simp [hc0]

theorem Inv.readyOp_closed (hI : Inv c C sI) {w : ℕ} {op : AuthGMWWireOp 2}
    (h : readyOp sI.1.party w = some op) :
    ∀ u ∈ op.deps, (readyOp sI.1.party u).isSome = true := by
  dsimp only [readyOp] at h
  split_ifs at h with hr
  obtain ⟨op', hc', _, hd⟩ := hI.p_started_cmd 0 w (hI.p_shCom_started 0 w (hI.p_ready_lt 0 w hr).2)
  rw [h] at hc'
  cases hc'
  intro u hu
  rw [hI.readyOp_isSome]
  exact hd u hu

private theorem Inv.acc_eq_eval (hI : Inv c C sI) (f : ℕ → Bool) {w : ℕ} {op : AuthGMWWireOp 2}
    (hr : (sI.1.party 0).ready w = true) (hc0 : (sI.1.party 0).wireCmd w = some op) :
    bhAcc c sI.1.party sI.2.inputVal f w =
      (evalShareI sI.2.inputVal f (bhAcc c sI.1.party sI.2.inputVal f) 0 w op,
       evalShareI sI.2.inputVal f (bhAcc c sI.1.party sI.2.inputVal f) 1 w op) := by
  obtain ⟨depth, hlt, hd⟩ := hI.dag
  have hrc : readyCard c sI.1.party ≤ c := (Finset.card_filter_le _ _).trans (by simp)
  have hdw : depth w < c := (hlt w hr).trans_le hrc
  cases c with
  | zero => omega
  | succ k =>
    have hro : readyOp sI.1.party w = some op := by simp [readyOp, hr, hc0]
    have hstep : ∀ u ∈ op.deps,
        readySharesFuel sI.2.inputVal (readyOp sI.1.party) f k u =
          readySharesFuel sI.2.inputVal (readyOp sI.1.party) f (k + 1) u := fun u hu =>
      readySharesFuel_stable hd k (k + 1) u
        (by
          have := hd w op hro u hu
          omega) (by
          have := hd w op hro u hu
          omega)
    dsimp only [bhAcc, readySharesFuel]
    rw [hro]
    exact Prod.ext (evalShareI_congr rfl hstep fun _ => ⟨rfl, rfl⟩)
      (evalShareI_congr rfl hstep fun _ => ⟨rfl, rfl⟩)

theorem Inv.share_of_ready (hI : Inv c C sI) (f : ℕ → Bool) (i : Fin 2) {w : ℕ}
    (hr : (sI.1.party 0).ready w = true) :
    bhShare c sI.1.party sI.2.inputVal f i w =
      agmwPickShare i (bhAcc c sI.1.party sI.2.inputVal f w) := by
  obtain ⟨op, _, hc0, hc1, _⟩ := hI.f_ready_eval w hr
  have hsc := (hI.p_ready_lt i w ((hI.ready_eq i w).trans hr)).2
  simp only [bhShare, hsc, ↓reduceIte]
  rw [hI.acc_eq_eval f hr hc0]
  fin_cases i <;> simp [hc0, hc1, agmwPickShare]

theorem Inv.mkReal_update_unused (hI : Inv c C sI) (ω : Coins c) {mId : ℕ}
    (hm : mId < 6 * c + 1) (u : Bool) (hnone : (sI.1.hm.mulSlots mId).shares = none) :
    mkReal c sI (Function.update ω ⟨mId, hm⟩ u) = mkReal c sI ω := by
  set f' := coinAt (Function.update ω ⟨mId, hm⟩ u)
  set f := coinAt ω
  have hne_and : ∀ i w op, (sI.1.party i).shareCommitted w = true →
      (sI.1.party i).wireCmd w = some op → (agmwAsAnd op).isSome = true →
      f' (agmwMulAB w) = f (agmwMulAB w) ∧ f' (agmwMulBA w) = f (agmwMulBA w) := by
    intro i w op hsc hc ha
    obtain ⟨d1, d2⟩ := hI.p_shCom_and i w hsc (by simp [hc, ha])
    have s1 := hI.m_out_shares _ 0 (hI.m_deliv_out _ i d1).1
    have s2 := hI.m_out_shares _ 0 (hI.m_deliv_out _ i d2).1
    exact ⟨coinAt_update_ne ω hm u (fun e => by
        rw [e, hnone] at s1
        cases s1),
      coinAt_update_ne ω hm u (fun e => by
        rw [e, hnone] at s2
        cases s2)⟩
  have hacc : bhAcc c sI.1.party sI.2.inputVal f' = bhAcc c sI.1.party sI.2.inputVal f := by
    funext w
    refine readySharesFuel_congr rfl (fun _ _ _ => rfl) (fun w' op hro ha => ?_) c w
    dsimp only [readyOp] at hro
    split_ifs at hro with hr
    exact hne_and 0 w' op (hI.p_ready_lt 0 w' hr).2 hro ha
  have hsh : ∀ i w, bhShare c sI.1.party sI.2.inputVal f' i w =
      bhShare c sI.1.party sI.2.inputVal f i w := fun i w => by
    dsimp only [bhShare]
    rw [hacc]
    by_cases hsc : (sI.1.party i).shareCommitted w = true
    · simp only [ite_eq_left hsc]
      cases hc : (sI.1.party i).wireCmd w with
      | none => rfl
      | some op => exact evalShareI_congr rfl (fun _ _ => rfl) (hne_and i w op hsc hc)
    · simp only [ite_eq_right hsc]
  have hmul : ∀ m, (sI.1.hm.mulSlots m).shares.isSome = true →
      bhMulShares c sI.1 sI.2.inputVal f' m = bhMulShares c sI.1 sI.2.inputVal f m := fun m hs => by
    have hne : m ≠ mId := fun e => by
      rw [e, hnone] at hs
      cases hs
    rcases mul_cases m with ⟨w, rfl⟩ | ⟨w, rfl⟩ | ⟨w, r, rfl⟩
    · have hm0 : agmwMulAB w % 4 = 0 := by
        dsimp only [agmwMulAB]
        omega
      simp [bhMulShares, hm0, hacc, coinAt_update_ne ω hm u hne, f', f]
    · have hm1 : agmwMulBA w % 4 = 1 := by
        dsimp only [agmwMulBA]
        omega
      simp [bhMulShares, hm1, hacc, coinAt_update_ne ω hm u hne, f', f]
    · rw [bhMulShares_pad, bhMulShares_pad]
      have hp : bhPad c sI.1 sI.2.inputVal f' w r = bhPad c sI.1 sI.2.inputVal f w r := by
        dsimp only [bhPad]
        rw [hsh, show f' (agmwMulPad w r) = f (agmwMulPad w r) from coinAt_update_ne ω hm u hne]
      rw [hp]
  refine Prod.ext (funext fun i => by
      dsimp only [mkReal, mkParty]
      congr 1
      exact funext (hsh i))
    (mkHM_congr_bits_mul rfl (fun i id hb => ?_) hmul)
  rcases slot_cases id with rfl | ⟨w, rfl⟩ | ⟨w, rfl⟩ | ⟨m, rfl⟩
  · rfl
  · rw [bhSlotBit_share, bhSlotBit_share, hsh]
  · rw [bhSlotBit_locAnd, bhSlotBit_locAnd, hacc]
  · rw [bhSlotBit_mulOut, bhSlotBit_mulOut, hmul m (hI.m_out_shares m i (hI.b_mulOut i m ▸ hb))]

theorem Inv.mkHM_congr_party {sS sS' : AGMWSimState} {sF : AuthGMWState 2}
    {iv' : ℕ → Fin 2 → Option Bool} (hI : Inv c C (sS, sF)) (f : ℕ → Bool)
    (hhm : sS'.hm = sS.hm)
    (hacc : ∀ u, (sS.party 0).ready u = true →
      bhAcc c sS'.party iv' f u = bhAcc c sS.party sF.inputVal f u)
    (hsh : ∀ i w, (sS.party i).shareCommitted w = true →
      bhShare c sS'.party iv' f i w = bhShare c sS.party sF.inputVal f i w)
    (hcmd : ∀ i w, (sS.party i).started w = true → (sS'.party i).wireCmd w = (sS.party i).wireCmd w)
    (hos : ∀ i w r, (sS'.party i).openSent w r = (sS.party i).openSent w r) :
    mkHM c sS' iv' f = mkHM c sS sF.inputVal f := by
  have hpad : ∀ w r, bhPad c sS' iv' f w r = bhPad c sS sF.inputVal f w r := fun w r => by
    dsimp only [bhPad]
    rw [hos, hhm]
    by_cases ho : (sS.party (1 - r)).openSent w r = true
    · simp only [ite_eq_left ho]
      have hr := (hI.p_openStarted (1 - r) w r (hI.p_openSent _ w r ho).2.1).1
      rw [hsh _ w (hI.p_ready_lt _ w hr).2]
    · simp only [ite_eq_right ho]
  have hmul : ∀ m, (sS.hm.mulSlots m).shares.isSome = true →
      bhMulShares c sS' iv' f m = bhMulShares c sS sF.inputVal f m := fun m hs => by
    obtain ⟨sp, hr0, _⟩ := hI.m_shares_req m hs
    have hr0' : (sS'.hm.mulSlots m).req 0 = some sp := hhm ▸ hr0
    by_cases hcr : m % 4 = 0 ∨ m % 4 = 1
    · obtain ⟨a, b, ha, hb, hra, hrb⟩ := hI.req0_cross_deps hcr hr0
      rw [bhMulShares_cross c sS' iv' f hcr hr0' ha hb,
        bhMulShares_cross c sS sF.inputVal f hcr hr0 ha hb, hacc a hra, hacc b hrb]
    · rcases mul_cases m with ⟨w, rfl⟩ | ⟨w, rfl⟩ | ⟨w, r, rfl⟩
      · exact (hcr (Or.inl (by
          dsimp only [agmwMulAB]
          omega))).elim
      · exact (hcr (Or.inr (by
          dsimp only [agmwMulBA]
          omega))).elim
      · rw [bhMulShares_pad, bhMulShares_pad, hpad]
  refine (mkHM_congr_bits_mul hhm.symm (fun i id hb => ?_) (fun m hs => (hmul m hs).symm)).symm
  symm
  rcases slot_cases id with rfl | ⟨w, rfl⟩ | ⟨w, rfl⟩ | ⟨m, rfl⟩
  · rfl
  · rw [bhSlotBit_share, bhSlotBit_share, hsh i w (hI.b_share i w ▸ hb)]
  · have hia : isStartedAnd (sS.party i) w = true := hI.b_locAnd i w ▸ hb
    have hst := (Bool.and_eq_true _ _ ▸ hia).1
    rw [bhSlotBit_locAnd, bhSlotBit_locAnd, hcmd i w hst]
    obtain ⟨op, hc, _, hd⟩ := hI.p_started_cmd i w hst
    rw [hc]
    rcases op with _ | (_ | _ | _ | ⟨w₁, w₂⟩) <;> dsimp only
    rw [hacc w₁ (hd w₁ (by simp [AuthGMWWireOp.deps])),
      hacc w₂ (hd w₂ (by simp [AuthGMWWireOp.deps]))]
  · rw [bhSlotBit_mulOut, bhSlotBit_mulOut, hmul m (hI.m_out_shares m i (hI.b_mulOut i m ▸ hb))]

/-! ### Reusable `Inv` frame-preservation builders -/

private theorem Inv.dag_congr (hI : Inv c C sI) {pt' : Fin 2 → AGMWPartyState}
    (hrd : (pt' 0).ready = (sI.1.party 0).ready) (hro : readyOp pt' = readyOp sI.1.party) :
    ∃ depth : ℕ → ℕ,
      (∀ w, (pt' 0).ready w = true → depth w < readyCard c pt') ∧
      (∀ w op, readyOp pt' w = some op → ∀ u ∈ op.deps, depth u < depth w) := by
  obtain ⟨d, h1, h2⟩ := hI.dag
  have hrc : readyCard c pt' = readyCard c sI.1.party := by
    dsimp only [readyCard]
    rw [hrd]
  exact ⟨d, fun w hr => hrc ▸ h1 w (hrd ▸ hr), fun w op h => h2 w op (hro ▸ h)⟩

theorem Inv.of_setMul {sS : AGMWSimState} {sF : AuthGMWState 2} (hI : Inv c C (sS, sF))
    (mId : ℕ) (sl : MulSlot)
    (hreq : sl.req = (sS.hm.mulSlots mId).req)
    (hout : sl.outCommitted = (sS.hm.mulSlots mId).outCommitted)
    (hdel_mono : ∀ k, (sS.hm.mulSlots mId).delivered k = true → sl.delivered k = true)
    (hsh_false : ∀ uv, sl.shares = some uv → uv = (false, false))
    (hsh_req : sl.shares.isSome = true → ∃ sp, sl.req 0 = some sp ∧ sl.req 1 = some sp)
    (hout_sh : ∀ k, sl.outCommitted k = true → sl.shares.isSome = true)
    (hdel_out : ∀ k, sl.delivered k = true → sl.outCommitted 0 = true ∧ sl.outCommitted 1 = true) :
    Inv c C ({ sS with hm := sS.hm.setMul mId sl }, sF) := by
  have hd : ∀ m k, (sS.hm.mulSlots m).delivered k = true →
      ((sS.hm.setMul mId sl).mulSlots m).delivered k = true := fun m k h => by
    by_cases hm : m = mId
    · subst hm
      simpa [HComMulState.setMul] using hdel_mono k h
    · simpa [HComMulState.setMul, hm] using h
  refine { hI with
    hm_shares_false := fun m uv hs => by
      by_cases hm : m = mId
      · subst hm
        exact hsh_false uv (by simpa [HComMulState.setMul] using hs)
      · exact hI.hm_shares_false m uv (by simpa [HComMulState.setMul, hm] using hs)
    p_shCom_and := fun k w hs ha =>
      ⟨hd _ k (hI.p_shCom_and k w hs ha).1, hd _ k (hI.p_shCom_and k w hs ha).2⟩
    p_openSent := fun k w r ho => by
      obtain ⟨a, b, d⟩ := hI.p_openSent k w r ho
      exact ⟨a, b, hd _ k d⟩
    b_occ := fun k id => by
      change ((agmwBank sS.hm k).bits id).isSome = _
      rw [hI.b_occ k id]
      dsimp only [slotOcc]
      have ho : ∀ m, ((sS.hm.setMul mId sl).mulSlots m).outCommitted =
          (sS.hm.mulSlots m).outCommitted := fun m => by
        by_cases hm : m = mId <;> simp [HComMulState.setMul, hm, hout]
      simp only [ho]
    m_req := fun k m => by
      by_cases hm : m = mId
      · subst hm
        simp only [HComMulState.setMul, Function.update_self, hreq]
        exact hI.m_req k _
      · simp only [HComMulState.setMul, Function.update_of_ne hm]
        exact hI.m_req k m
    m_shares_req := fun m hs => by
      by_cases hm : m = mId
      · subst hm
        simpa [HComMulState.setMul] using
          hsh_req (by simpa [HComMulState.setMul] using hs)
      · simpa [HComMulState.setMul, hm] using
          hI.m_shares_req m (by simpa [HComMulState.setMul, hm] using hs)
    m_out_shares := fun m k ho => by
      by_cases hm : m = mId
      · subst hm
        simpa [HComMulState.setMul] using
          hout_sh k (by simpa [HComMulState.setMul] using ho)
      · simpa [HComMulState.setMul, hm] using
          hI.m_out_shares m k (by simpa [HComMulState.setMul, hm] using ho)
    m_deliv_out := fun m k hd' => by
      by_cases hm : m = mId
      · subst hm
        simpa [HComMulState.setMul] using
          hdel_out k (by simpa [HComMulState.setMul] using hd')
      · simpa [HComMulState.setMul, hm] using
          hI.m_deliv_out m k (by simpa [HComMulState.setMul, hm] using hd') }

theorem Inv.of_same_wire {sS sS' : AGMWSimState} {sF sF' : AuthGMWState 2}
    (hI : Inv c C (sS, sF))
    (hcor : sS'.hm.corrupt = sS.hm.corrupt)
    (hcap : ∀ k, (agmwBank sS'.hm k).cap = 6 * c + 1)
    (hbf : ∀ k id b, (agmwBank sS'.hm k).bits id = some b → b = false)
    (hf_cap : sF'.cap = sF.cap) (hf_cmd : sF'.wireCmd = sF.wireCmd)
    (hf_iv : sF'.inputVal = sF.inputVal) (hf_w : sF'.wires = sF.wires)
    (hf_ov : sF'.openVote = sF.openVote)
    (hcmd : ∀ k, (sS'.party k).wireCmd = (sS.party k).wireCmd)
    (hst : ∀ k, (sS'.party k).started = (sS.party k).started)
    (hsc : ∀ k, (sS'.party k).shareCommitted = (sS.party k).shareCommitted)
    (hrd : ∀ k, (sS'.party k).ready = (sS.party k).ready)
    (hms : ∀ m, (sS'.hm.mulSlots m).shares = (sS.hm.mulSlots m).shares ∧
      (sS'.hm.mulSlots m).outCommitted = (sS.hm.mulSlots m).outCommitted ∧
      (sS'.hm.mulSlots m).delivered = (sS.hm.mulSlots m).delivered)
    (hf_op : ∀ k w, ((sS'.party k).opened w).isSome = sF'.opened w k)
    (hf_opw : ∀ k w, sF'.opened w k = true → (sF'.wires w).isSome = true)
    (hf_ab : ∀ k, (sS'.party k).aborted = sF'.aborted)
    (hp_os : ∀ k w r, (sS'.party k).openStarted w r = true →
      (sS.party k).ready w = true ∧ sF.openVote w r k = true ∧
        (sS'.party k).zeroCommitted = true)
    (hp_sent : ∀ k w r, (sS'.party k).openSent w r = true →
      k = 1 - r ∧ (sS'.party k).openStarted w r = true ∧
        (sS.hm.mulSlots (agmwMulPad w r)).delivered k = true)
    (hp_ol : ∀ k w r, ((agmwBank sS'.hm k).opened (agmwLinOpen w r)).isSome =
      (sS'.party k).openSent w r)
    (hb_occ : ∀ k id, ((agmwBank sS'.hm k).bits id).isSome = slotOcc sS'.party sS'.hm k id)
    (hm_req : ∀ k m, (sS'.hm.mulSlots m).req k = mulReq (sS'.party k) m)
    (hm_sr : ∀ m, (sS.hm.mulSlots m).shares.isSome = true →
      ∃ sp, (sS'.hm.mulSlots m).req 0 = some sp ∧ (sS'.hm.mulSlots m).req 1 = some sp) :
    Inv c C (sS', sF') :=
  { hm_corrupt := hcor.trans hI.hm_corrupt, hm_cap := hcap, hm_bits_false := hbf
    hm_shares_false := fun m uv hs => hI.hm_shares_false m uv ((hms m).1 ▸ hs)
    f_cap := hf_cap.trans hI.f_cap
    f_inVal_some := fun k w h => by
      rw [hf_iv]
      exact hI.f_inVal_some k w (hf_cmd ▸ h)
    f_ready := fun k w => by
      rw [hrd k, hf_w]
      exact hI.f_ready k w
    f_opened := hf_op, f_opened_wire := hf_opw, f_aborted := hf_ab
    f_ready_eval := fun w hr => by
      obtain ⟨op, v, c0, c1, hv, hev⟩ := hI.f_ready_eval w (hrd 0 ▸ hr)
      refine ⟨op, v, by rwa [hcmd 0], by rwa [hcmd 1], by rwa [hf_w], ?_⟩
      rcases op with _ | (_ | _ | _ | _) <;>
        simpa [AuthGMWState.evalWireOp, hf_iv, hf_w] using hev
    p_ready_lt := fun k w hr => by
      rw [hsc k]
      exact hI.p_ready_lt k w (hrd k ▸ hr)
    p_shCom_started := fun k w hs => by
      rw [hst k]
      exact hI.p_shCom_started k w (hsc k ▸ hs)
    p_started_cmd := fun k w hs => by
      rw [hcmd k, hf_cmd, hrd 0]
      exact hI.p_started_cmd k w (hst k ▸ hs)
    p_shCom_and := fun k w hs ha => by
      rw [(hms _).2.2, (hms _).2.2]
      exact hI.p_shCom_and k w (hsc k ▸ hs) (hcmd k ▸ ha)
    p_openStarted := fun k w r ho => by
      rw [hrd k, hf_ov]
      exact hp_os k w r ho
    p_openSent := fun k w r ho => by
      rw [(hms _).2.2]
      exact hp_sent k w r ho
    p_openLin := hp_ol, b_occ := hb_occ, m_req := hm_req
    m_shares_req := fun m hs => hm_sr m ((hms m).1 ▸ hs)
    m_out_shares := fun m k ho => by
      rw [(hms m).1]
      exact hI.m_out_shares m k ((hms m).2.1 ▸ ho)
    m_deliv_out := fun m k hd => by
      rw [(hms m).2.1]
      exact hI.m_deliv_out m k ((hms m).2.2 ▸ hd)
    dag := hI.dag_congr (hrd 0) (funext fun w => by simp [readyOp, hrd 0, hcmd 0]) }

theorem Inv.of_upd_wire {sS : AGMWSimState} {sF : AuthGMWState 2} (hI : Inv c C (sS, sF))
    {i : Fin 2} {p' : AGMWPartyState} {hm' : HComMulState} {w : ℕ}
    (hnr0 : (sS.party 0).ready w = false)
    (hcor : hm'.corrupt = sS.hm.corrupt)
    (hcap : ∀ k, (agmwBank hm' k).cap = 6 * c + 1)
    (hbf : ∀ k id b, (agmwBank hm' k).bits id = some b → b = false)
    (hol : ∀ k w' r, (agmwBank hm' k).opened (agmwLinOpen w' r) =
      (agmwBank sS.hm k).opened (agmwLinOpen w' r))
    (hms : ∀ m, (hm'.mulSlots m).shares = (sS.hm.mulSlots m).shares ∧
      (hm'.mulSlots m).outCommitted = (sS.hm.mulSlots m).outCommitted ∧
      (hm'.mulSlots m).delivered = (sS.hm.mulSlots m).delivered)
    (hrd : p'.ready = (sS.party i).ready) (hop : p'.opened = (sS.party i).opened)
    (hab : p'.aborted = (sS.party i).aborted) (hz : p'.zeroCommitted = (sS.party i).zeroCommitted)
    (hos : p'.openStarted = (sS.party i).openStarted)
    (hsent : p'.openSent = (sS.party i).openSent)
    (hcmd_ne : ∀ w', w' ≠ w → p'.wireCmd w' = (sS.party i).wireCmd w')
    (hst_ne : ∀ w', w' ≠ w → p'.started w' = (sS.party i).started w')
    (hsc_ne : ∀ w', w' ≠ w → p'.shareCommitted w' = (sS.party i).shareCommitted w')
    (hw_sc_st : p'.shareCommitted w = true → p'.started w = true)
    (hw_st_cmd : p'.started w = true → ∃ op, p'.wireCmd w = some op ∧
      sF.wireCmd w i = some op ∧ ∀ u ∈ op.deps, (sS.party 0).ready u = true)
    (hw_sc_and : p'.shareCommitted w = true → ((p'.wireCmd w).bind agmwAsAnd).isSome = true →
      (sS.hm.mulSlots (agmwMulAB w)).delivered i = true ∧
        (sS.hm.mulSlots (agmwMulBA w)).delivered i = true)
    (hb_occ : ∀ k id, ((agmwBank hm' k).bits id).isSome =
      slotOcc (Function.update sS.party i p') hm' k id)
    (hm_req : ∀ k m, (hm'.mulSlots m).req k = mulReq (Function.update sS.party i p' k) m)
    (hm_sr : ∀ m, (sS.hm.mulSlots m).shares.isSome = true →
      ∃ sp, (hm'.mulSlots m).req 0 = some sp ∧ (hm'.mulSlots m).req 1 = some sp) :
    Inv c C (⟨Function.update sS.party i p', hm'⟩, sF) := by
  let pt' := Function.update sS.party i p'
  have upd_field {β : Type} (g : AGMWPartyState → β) (h : g p' = g (sS.party i)) (k : Fin 2) :
      g (pt' k) = g (sS.party k) := by
    by_cases hk : k = i <;> simp [pt', hk, h]
  have u_rd := upd_field AGMWPartyState.ready hrd
  have u_op := upd_field AGMWPartyState.opened hop
  have u_ab := upd_field AGMWPartyState.aborted hab
  have u_z := upd_field AGMWPartyState.zeroCommitted hz
  have u_os := upd_field AGMWPartyState.openStarted hos
  have u_sn := upd_field AGMWPartyState.openSent hsent
  have u_cmd_ne : ∀ k w', w' ≠ w → (pt' k).wireCmd w' = (sS.party k).wireCmd w' := fun k w' h => by
    by_cases hk : k = i <;> simp [pt', hk, hcmd_ne w' h]
  have hro : readyOp pt' = readyOp sS.party := funext fun w' => by
    dsimp only [readyOp]
    rw [u_rd 0]
    rcases eq_or_ne w' w with rfl | hw'
    · simp [hnr0]
    · rw [u_cmd_ne 0 w' hw']
  refine
    { hm_corrupt := hcor.trans hI.hm_corrupt, hm_cap := hcap, hm_bits_false := hbf
      hm_shares_false := fun m uv hs => hI.hm_shares_false m uv ((hms m).1 ▸ hs)
      f_cap := hI.f_cap, f_inVal_some := hI.f_inVal_some
      f_ready := fun k w' => u_rd k ▸ hI.f_ready k w'
      f_opened := fun k w' => u_op k ▸ hI.f_opened k w'
      f_opened_wire := hI.f_opened_wire
      f_aborted := fun k => u_ab k ▸ hI.f_aborted k
      f_ready_eval := fun w' hr => by
        have hr0 : (sS.party 0).ready w' = true := u_rd 0 ▸ hr
        have hw' : w' ≠ w := fun e => by
          rw [e, hnr0] at hr0
          cases hr0
        change ∃ op v, (pt' 0).wireCmd w' = some op ∧ (pt' 1).wireCmd w' = some op ∧ _
        rw [u_cmd_ne 0 w' hw', u_cmd_ne 1 w' hw']
        exact hI.f_ready_eval w' hr0
      p_ready_lt := fun k w' hr => by
        have hrk : (sS.party k).ready w' = true := u_rd k ▸ hr
        have hw' : w' ≠ w := fun e => by
          rw [e, hI.ready_eq, hnr0] at hrk
          cases hrk
        by_cases hk : k = i <;>
          simpa [Function.update, hk, hsc_ne w' hw'] using hI.p_ready_lt k w' hrk
      p_shCom_started := fun k w' hs => by
        rcases eq_or_ne k i with rfl | hk
        · rcases eq_or_ne w' w with rfl | hw'
          · simpa using hw_sc_st (by simpa using hs)
          · simpa [hst_ne w' hw'] using hI.p_shCom_started k w' (by simpa [hsc_ne w' hw'] using hs)
        · simpa [hk] using hI.p_shCom_started k w' (by simpa [hk] using hs)
      p_started_cmd := fun k w' hs => by
        change ∃ op, (pt' k).wireCmd w' = some op ∧ sF.wireCmd w' k = some op ∧
          ∀ u ∈ op.deps, (pt' 0).ready u = true
        rw [u_rd 0]
        rcases eq_or_ne k i with rfl | hk
        · rcases eq_or_ne w' w with rfl | hw'
          · simpa [pt'] using hw_st_cmd (by simpa [pt'] using hs)
          · simpa [pt', hcmd_ne w' hw'] using
              hI.p_started_cmd k w' (by simpa [pt', hst_ne w' hw'] using hs)
        · simpa [pt', hk] using hI.p_started_cmd k w' (by simpa [pt', hk] using hs)
      p_shCom_and := fun k w' hs ha => by
        dsimp only at hs ha ⊢
        rw [(hms _).2.2, (hms _).2.2]
        rcases eq_or_ne k i with rfl | hk
        · rcases eq_or_ne w' w with rfl | hw'
          · exact hw_sc_and (by simpa using hs) (by simpa using ha)
          · exact hI.p_shCom_and k w' (by simpa [hsc_ne w' hw'] using hs)
              (by simpa [hcmd_ne w' hw'] using ha)
        · exact hI.p_shCom_and k w' (by simpa [hk] using hs) (by simpa [hk] using ha)
      p_openStarted := fun k w' r ho => by
        change (pt' k).ready w' = true ∧ _ ∧ (pt' k).zeroCommitted = true
        rw [u_rd k, u_z k]
        exact hI.p_openStarted k w' r (u_os k ▸ ho)
      p_openSent := fun k w' r ho => by
        change k = 1 - r ∧ (pt' k).openStarted w' r = true ∧ (hm'.mulSlots _).delivered k = true
        rw [u_os k, (hms _).2.2]
        exact hI.p_openSent k w' r (u_sn k ▸ ho)
      p_openLin := fun k w' r => by
        change ((agmwBank hm' k).opened _).isSome = (pt' k).openSent w' r
        rw [hol, u_sn k]
        exact hI.p_openLin k w' r
      b_occ := hb_occ, m_req := hm_req
      m_shares_req := fun m hs => hm_sr m ((hms m).1 ▸ hs)
      m_out_shares := fun m k ho => by
        rw [(hms m).1]
        exact hI.m_out_shares m k ((hms m).2.1 ▸ ho)
      m_deliv_out := fun m k hd => by
        rw [(hms m).2.1]
        exact hI.m_deliv_out m k ((hms m).2.2 ▸ hd)
      dag := hI.dag_congr (u_rd 0) hro }

end Derived

/-! ### Single-step kernel-intertwining predicate and deterministic constructors -/

/-- Single-step kernel-intertwining and invariant-preservation obligation at query `q` and ideal
state `sI`. -/
def StepOK (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (q : (Fin 2 × AuthGMWInput 2) ⊕ AGMWRealQ) (sI : AGMWIdealState) : Prop :=
  ((kernel (cap κ) sI).bind (fun t => Machine.closeEval
      (((corruptRouter C (authGMW2Protocol cap κ C)).handle q).run t)) =
    (Machine.closeEval
      (((execMachine (fAuthGMW 2 cap).toProtocol (authGMW2Sim cap) κ C).handle q).run sI)).bind
      fun y => (kernel (cap κ) y.2).map (y.1, ·)) ∧
  (∀ y ∈ (Machine.closeEval
      (((execMachine (fAuthGMW 2 cap).toProtocol (authGMW2Sim cap) κ C).handle q).run sI)).support,
    Inv (cap κ) C y.2)

theorem stepOK_det {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {q : (Fin 2 × AuthGMWInput 2) ⊕ AGMWRealQ} {sI sI' : AGMWIdealState}
    {r : execSpec 2 (AuthGMWInput 2) AuthGMWOutput AGMWRealQ AGMWRealR q}
    (hId : Machine.closeEval
      (((execMachine (fAuthGMW 2 cap).toProtocol (authGMW2Sim cap) κ C).handle q).run sI) =
      PMF.pure (r, sI'))
    (hR : ∀ ω : Coins (cap κ), Machine.closeEval
      (((corruptRouter C (authGMW2Protocol cap κ C)).handle q).run (mkReal (cap κ) sI ω)) =
      PMF.pure (r, mkReal (cap κ) sI' ω))
    (hInv' : Inv (cap κ) C sI') : StepOK cap κ C q sI := by
  constructor
  · have hl := (PMF.bind_map (PMF.uniformOfFintype (Coins (cap κ))) (mkReal (cap κ) sI)
      (fun t => Machine.closeEval
        (((corruptRouter C (authGMW2Protocol cap κ C)).handle q).run t))).trans
      (congrArg (PMF.bind _) (funext hR))
    have hr := (congrFun (congrArg PMF.bind hId)
      (fun y => (kernel (cap κ) y.2).map (y.1, ·))).trans (PMF.pure_bind _ _)
    refine hl.trans (hr.trans ?_).symm
    dsimp only [kernel]
    exact (PMF.map_comp _ _ _).trans rfl
  · intro y hy
    let y' : _ × AGMWIdealState := y
    have hy' : y' ∈ (PMF.pure (r, sI')).support := hId ▸ hy
    rw [PMF.support_pure, Set.mem_singleton_iff] at hy'
    exact (congrArg Prod.snd hy').symm ▸ hInv'

theorem stepOK_net_det {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {q : AGMWNetQ} {sS sS' : AGMWSimState} {sF sF' : AuthGMWState 2}
    (hrun : agmwSimRun cap C (agmwSimNet (cap κ) C q sS) sF = PMF.pure (sS', sF'))
    (hR : ∀ ω : Coins (cap κ),
      agmwRealNetStep (cap κ) C q (mkParty (cap κ) sS.party sF (coinAt ω))
        (mkHM (cap κ) sS sF.inputVal (coinAt ω)) = mkReal (cap κ) (sS', sF') ω)
    (hInv' : Inv (cap κ) C (sS', sF')) :
    StepOK cap κ C (.inr (.inr (.inl q))) (sS, sF) :=
  stepOK_det (r := .inr (.inl .ack))
    ((closeEval_authGMW2Ideal_net cap κ C q sS sF).trans (by rw [hrun, PMF.pure_map]))
    (fun ω => (closeEval_authGMW2Real_net cap κ C q _ _).trans (by rw [hR ω]))
    hInv'

theorem stepOK_back_det {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {bq : HComMulBackdoor} {sS : AGMWSimState} {sF : AuthGMWState 2}
    (hR : ∀ ω : Coins (cap κ), (mkHM (cap κ) sS sF.inputVal (coinAt ω)).stepBackdoor bq =
      pure ((agmwSimStepBackdoor bq sS.hm).1,
        mkHM (cap κ) { sS with hm := (agmwSimStepBackdoor bq sS.hm).2 } sF.inputVal (coinAt ω)))
    (hInv' : Inv (cap κ) C ({ sS with hm := (agmwSimStepBackdoor bq sS.hm).2 }, sF)) :
    StepOK cap κ C (.inr (.inr (.inr (.inr bq)))) (sS, sF) :=
  stepOK_det (r := .inr (.inr (.inr (agmwSimStepBackdoor bq sS.hm).1)))
    ((closeEval_authGMW2Ideal_subNet cap κ C (.inr bq) sS sF).trans (by
      dsimp only [routedPure]
      rfl))
    (fun ω => (closeEval_authGMW2Real_subNet_inr cap κ C bq _ _).trans (by
      rw [hR ω, ProbComp.eval_pure, PMF.pure_map]
      rfl))
    hInv'

theorem stepOK_back_noop {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {bq : HComMulBackdoor} {sS : AGMWSimState} {sF : AuthGMWState 2}
    (hI : Inv (cap κ) C (sS, sF))
    (hS : agmwSimStepBackdoor bq sS.hm = (.ack, sS.hm))
    (hR : ∀ ω : Coins (cap κ), (mkHM (cap κ) sS sF.inputVal (coinAt ω)).stepBackdoor bq =
      pure (.ack, mkHM (cap κ) sS sF.inputVal (coinAt ω))) :
    StepOK cap κ C (.inr (.inr (.inr (.inr bq)))) (sS, sF) :=
  stepOK_back_det (fun ω => by
      rw [hS]
      exact hR ω)
    (by
      rw [hS]
      exact hI)

end Cslib.Crypto.Protocols.UC.AuthGMW2BH
