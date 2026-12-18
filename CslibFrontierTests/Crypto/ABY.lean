/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.MPC.ABY
import CslibFrontier.Crypto.Protocols.MPC.ABY.Concrete
import CslibFrontier.Crypto.Protocols.MPC.GMW.OTBridge
import CslibFrontier.Crypto.Protocols.MPC.WorldPerturbation

/-!
# Concrete and Boundary Tests for ABY 2PC Share Conversions

Concrete evaluations and non-vacuity boundary witnesses for `Cslib.Crypto.Protocols.MPC.ABY`:

1. **Concrete `k = 4` (`ZMod 16`), `x = 11` (`1011₂`, LSB-first `![true, true, false, true]`):**
   verifies `BitString.equivZModPow2`, `a2y`, `a2b`, `y2b`, explicit `b2a` `batchOTAnswer` trace
   (`![14, 12, 15, 3]`), `b2a` output shares `(15, 12)` summing to `11`, `y2a`, `y2aViaB2A`,
   and `b2y`.
2. **`PointPermute.decodeWord` concrete evaluation (`κ = 1`, `BitString 2` keys):** directly
   evaluates `PointPermute.decodeWord` on a 4-wire `YShare 4 (BitString 2)` encoding `1011₂`.
3. **Negative and boundary witnesses:**
   - Corrupted `YShare` fails `YShare.Valid` (`badYShare_not_valid`).
   - `k = 0` (`ZMod 1`, `BitString 0`) and `k = 1` (`ZMod 2`, `BitString 1`) concrete checks for
     `b2a` and `a2y`, plus concrete support witnesses for `b2aProtocol 0`, `b2aProtocol 4`, and
     `y2aViaB2AProtocol 4 (ZMod 16)`.
4. **Concrete security, perturbation, and sharpness checks (`ABY.Concrete`):**
   non-vacuous `example` witnesses for
   `b2yComposeSeqBatchOT_indistinguishableWithin_of_statistical` (via `mappedOT`),
   `b2a_worldPerturbed_indistinguishableWithin` paired with `closeTo_batchOTWorld_noisyZero`,
   `b2y_leakyOT_empty_indistinguishableWithin`, exact breaks `advantage_b2y_leakyOT_eq`,
   `advantage_unmaskedB2A_eq` (with concrete `Game.IndistinguishableWithin.not_of_lt` refutations),
   `advantage_b2a_noisyZero_eq`, and `y2b_flipYShareBit0_error`.
-/

namespace CslibFrontierTests.Crypto.ABY

open Cslib Cslib.Circuits.Boolean Cslib.Crypto Cslib.Crypto.Garbling Cslib.Crypto.Protocols.MPC
open Cslib.Crypto.Protocols.MPC.ABY Cslib.Probability
open scoped NNReal ENNReal

public section

section ConcreteWitnessK4

/-- Target 4-bit vector for `x = 11` (`1011₂`, LSB first). -/
@[expose] def x11Bits : BitString 4 := ![true, true, false, true]

/-- Concrete arithmetic share `(7, 4)` of `x = 11` in `ZMod 16` (`k = 4`). -/
@[expose] def witnessAShare : AShare 4 where
  share0 := (7 : ZMod 16)
  share1 := (4 : ZMod 16)

/-- Concrete garbler wire keys and permutation bits for `k = 4` (`L = ZMod 16`). -/
@[expose] def witnessGarbler : YGarblerShare 4 (ZMod 16) where
  key j b := if b then (j.val + 5 : ZMod 16) else (j.val + 1 : ZMod 16)
  perm := ![true, false, true, false]

/-- Concrete `P₀` OT masking coins `r = ![3, 6, 1, 5]` in `ZMod 16` for `b2a`. -/
@[expose] def witnessOTCoins : Fin 4 → ZMod 16 := ![3, 6, 1, 5]

/-- Concrete `Y2A` additive mask `r = 9` in `ZMod 16`. -/
@[expose] def witnessY2AMask : ZMod 16 := 9

/-- Concrete `k = 4`, `x = 11` witness verifying `BitString.equivZModPow2`, `a2y`, `a2b`, `y2b`,
the exact `batchOTAnswer` trace `![14, 12, 15, 3]`, `b2a`, `y2a`, and `y2aViaB2A`. -/
theorem witness_k4_x11 :
    let y := a2y witnessAShare witnessGarbler
    let b := y2b y
    let otQuery : (s : Fin 2) → (batchOTSpec 4 (ZMod 16)).Query () s :=
      Fin.cases (fun j c => b2aBitOffer 4 j (b.share0 j) (witnessOTCoins j) c) (fun _ => b.share1)
    let otAns : Fin 4 → ZMod 16 := batchOTAnswer otQuery 1
    let aOut := b2a 4 b witnessOTCoins
    witnessAShare.secret = (11 : ZMod 16) ∧
      (BitString.equivZModPow2 4).symm (11 : ZMod 16) = x11Bits ∧
      y.Valid x11Bits ∧
      b.secret = x11Bits ∧
      (a2b witnessAShare witnessGarbler).secret = x11Bits ∧
      otAns = ![14, 12, 15, 3] ∧
      aOut = ⟨(15 : ZMod 16), (12 : ZMod 16)⟩ ∧
      aOut.secret = (11 : ZMod 16) ∧
      (y2b (a2y aOut witnessGarbler)).secret = x11Bits ∧
      (y2a 4 y witnessY2AMask).secret = (11 : ZMod 16) ∧
      (y2aViaB2A 4 y witnessOTCoins).secret = (11 : ZMod 16) := by
  have hx : (BitString.equivZModPow2 4).symm witnessAShare.secret = x11Bits := by
    ext j
    fin_cases j <;> decide
  have hy : (a2y witnessAShare witnessGarbler).Valid x11Bits :=
    hx ▸ a2y_correct witnessAShare witnessGarbler
  have hb : (y2b (a2y witnessAShare witnessGarbler)).secret = x11Bits := y2b_correct hy
  refine ⟨by decide, hx, hy, hb, hb, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext j
    fin_cases j <;> decide
  · refine AShare.ext (by decide) (by decide)
  · decide
  · ext j
    fin_cases j <;> decide
  · decide
  · decide

/-- Concrete garbler with `BitString 2` keys (`κ = 1`) for testing `PointPermute.decodeWord`. -/
@[expose] def witnessBitStringGarbler : YGarblerShare 4 (BitString 2) where
  key j b := ![b, j.val % 2 == 1]
  perm := ![true, false, true, false]

/-- Concrete evaluation of `PointPermute.decodeWord` on `a2y witnessAShare witnessBitStringGarbler`
decodes the exact 4-bit list `[true, true, false, true]` (`x = 11`). -/
theorem witness_decodeWord_k4_x11 :
    let y := a2y witnessAShare witnessBitStringGarbler
    PointPermute.decodeWord (List.ofFn y.garbler.perm)
        (List.ofFn fun j => labelBits (y.active j)).flatten =
      some [true, true, false, true] := by
  dsimp only
  rw [y2b_decodeWord_eq]
  have hb : (y2b (a2y witnessAShare witnessBitStringGarbler)).secret = x11Bits := by
    rw [y2b_correct (a2y_correct witnessAShare witnessBitStringGarbler)]
    ext j
    fin_cases j <;> decide
  rw [hb]
  decide

end ConcreteWitnessK4

section NegativeAndBoundary

/-- Corrupted `YShare` obtained by flipping wire `0`'s active colour bit. -/
@[expose] def badYShare : YShare 4 (ZMod 16) where
  garbler := witnessGarbler
  active j :=
    let lbl := (a2y witnessAShare witnessGarbler).active j
    if j = 0 then (lbl.1, !lbl.2) else lbl

/-- Flipping wire `0`'s active colour bit violates `YShare.Valid x11Bits` and changes the decoded
secret. -/
theorem badYShare_not_valid :
    ¬ badYShare.Valid x11Bits ∧ badYShare.secret ≠ x11Bits := by
  have hbad : badYShare = flipYShareBit0 (a2y witnessAShare witnessGarbler) := by
    dsimp only [badYShare, flipYShareBit0]
    congr 1
    funext j
    by_cases hj : j = 0
    · subst hj
      rfl
    · simp [hj]
  have hy : (a2y witnessAShare witnessGarbler).Valid x11Bits := by
    have hx : (BitString.equivZModPow2 4).symm witnessAShare.secret = x11Bits := by
      ext j
      fin_cases j <;> decide
    exact hx ▸ a2y_correct witnessAShare witnessGarbler
  have hneq : badYShare.secret 0 ≠ x11Bits 0 := by decide
  exact ⟨hbad ▸ (y2b_flipYShareBit0_error x11Bits _ hy).1, fun heq => hneq (congrFun heq 0)⟩

/-- Boundary `k = 0` (`ZMod 1`) concrete support execution of `b2aProtocol 0`: outputs sum to
`0 : ZMod 1`. -/
theorem witness_b2aProtocol_k0 :
    ∃ res ∈ ((b2aProtocol 0).evalWith (batchOTWorld 0 (ZMod 1)) (fun _ => Fin.elim0)).support,
      res.2 0 + res.2 1 = (0 : ZMod 1) := by
  obtain ⟨res, hres⟩ :=
    PMF.support_nonempty ((b2aProtocol 0).evalWith (batchOTWorld 0 (ZMod 1)) (fun _ => Fin.elim0))
  refine ⟨res, hres, ?_⟩
  rw [b2aProtocol_correct 0 _ hres]
  decide

/-- Boundary `k = 1` (`ZMod 2`) concrete `b2a` and `a2y` evaluation on bit `true`. -/
theorem witness_k1_true :
    let b : BShare 1 := ⟨![true], ![false]⟩
    let r : Fin 1 → ZMod 2 := ![1]
    let g : YGarblerShare 1 Bool := ⟨fun _ x => x, ![true]⟩
    (b2a 1 b r).secret = (1 : ZMod 2) ∧
      (b2y b g).Valid ![true] ∧
      (a2b (b2a 1 b r) g).secret = ![true] := by
  refine ⟨by decide, ?_, ?_⟩
  · intro j
    fin_cases j
    decide
  · ext j
    fin_cases j
    decide

/-- End-to-end support execution witness for `b2aProtocol 4` on `b = y2b (a2y witnessAShare ...)`:
every supported run outputs arithmetic shares summing to `11 : ZMod 16`. -/
theorem witness_b2aProtocol_k4 :
    let b := y2b (a2y witnessAShare witnessGarbler)
    let x : Fin 2 → BitString 4 := Fin.cases b.share0 (fun _ => b.share1)
    ∃ res ∈ ((b2aProtocol 4).evalWith (batchOTWorld 4 (ZMod 16)) x).support,
      res.2 0 + res.2 1 = (11 : ZMod 16) := by
  let b := y2b (a2y witnessAShare witnessGarbler)
  let x : Fin 2 → BitString 4 := Fin.cases b.share0 (fun _ => b.share1)
  obtain ⟨res, hres⟩ :=
    PMF.support_nonempty ((b2aProtocol 4).evalWith (batchOTWorld 4 (ZMod 16)) x)
  refine ⟨res, hres, ?_⟩
  rw [b2aProtocol_correct 4 x hres]
  have hsec : x 0 + x 1 = (BitString.equivZModPow2 4).symm witnessAShare.secret := by
    change b.secret = _
    exact y2b_correct (a2y_correct witnessAShare witnessGarbler)
  rw [hsec, Equiv.apply_symm_apply]
  decide

/-- End-to-end support execution witness for the interactive `Y2A = B2A ∘ Y2B` protocol
`y2aViaB2AProtocol 4 (ZMod 16)` on `y = a2y witnessAShare witnessGarbler`: outputs sum to
`11 : ZMod 16`. -/
theorem witness_y2aViaB2AProtocol_k4 :
    let y := a2y witnessAShare witnessGarbler
    let x : (i : Fin 2) → YaoPartyType 4 (ZMod 16) i := Fin.cases y.garbler (fun _ => y.active)
    ∃ res ∈ ((y2aViaB2AProtocol 4 (ZMod 16)).evalWith (batchOTWorld 4 (ZMod 16)) x).support,
      res.2 0 + res.2 1 = (11 : ZMod 16) := by
  let y := a2y witnessAShare witnessGarbler
  let x : (i : Fin 2) → YaoPartyType 4 (ZMod 16) i := Fin.cases y.garbler (fun _ => y.active)
  obtain ⟨res, hres⟩ :=
    PMF.support_nonempty ((y2aViaB2AProtocol 4 (ZMod 16)).evalWith (batchOTWorld 4 (ZMod 16)) x)
  refine ⟨res, hres, ?_⟩
  rw [y2aViaB2AProtocol_correct 4 (ZMod 16) y _ (a2y_correct witnessAShare witnessGarbler) hres,
    Equiv.apply_symm_apply]
  decide

/-- End-to-end external-`module` support execution witness for garbled-circuit `A2Y`, `A2B`, and
`k`-OT `Y2A` over `MPC.Yao` at both `k = 0` and `k = 4` (`x = 11`). -/
private example :
    let F0 : Bool → Slot (rippleAddCircuit 0).topology → Bool × Bool := fun k _ => (k, false)
    let FY0 : Bool → Slot (y2aAdderCircuit 0).topology → Bool × Bool := fun k _ => (k, false)
    let F4 : Bool → Slot (rippleAddCircuit 4).topology → Bool × Bool := fun k _ => (k, false)
    let FY4 : ZMod 16 → Slot (y2aAdderCircuit 4).topology → ZMod 16 × Bool :=
      fun k _ => (k, false)
    let a0 : AShare 0 := ⟨0, 0⟩
    let x0 : Fin 2 → ZMod 1 := Fin.cases a0.share0 (fun _ => a0.share1)
    let y0 : YShare 0 Bool := ⟨⟨Fin.elim0, Fin.elim0⟩, Fin.elim0⟩
    let yIn0 : (i : Fin 2) → YaoPartyType 0 Bool i := Fin.cases y0.garbler (fun _ => y0.active)
    let x4 : Fin 2 → ZMod 16 := Fin.cases witnessAShare.share0 (fun _ => witnessAShare.share1)
    let y4 := a2y witnessAShare witnessGarbler
    let yIn4 : (i : Fin 2) → YaoPartyType 4 (ZMod 16) i := Fin.cases y4.garbler (fun _ => y4.active)
    (∃ res ∈ ((a2yProtocol 0 F0 id).evalWith (batchOTWorld 0 (Bool × Bool)) x0).support,
        (⟨res.2 0, res.2 1⟩ : YShare 0 Bool).Valid Fin.elim0) ∧
    (∃ res ∈ ((a2bProtocol 0 F0 id).evalWith (batchOTWorld 0 (Bool × Bool)) x0).support,
        res.2 0 + res.2 1 = Fin.elim0) ∧
    (∃ res ∈ ((y2aGarbledProtocol 0 FY0 id).evalWith
        (batchOTWorld 0 (Bool × Bool)) yIn0).support,
        res.2 0 + res.2 1 = (0 : ZMod 1)) ∧
    (∃ res ∈ ((a2yProtocol 4 F4 id).evalWith (batchOTWorld 4 (Bool × Bool)) x4).support,
        (⟨res.2 0, res.2 1⟩ : YShare 4 Bool).Valid x11Bits) ∧
    (∃ res ∈ ((a2bProtocol 4 F4 id).evalWith (batchOTWorld 4 (Bool × Bool)) x4).support,
        res.2 0 + res.2 1 = x11Bits) ∧
    (∃ res ∈ ((y2aGarbledProtocol 4 FY4 id).evalWith
        (batchOTWorld 4 (ZMod 16 × Bool)) yIn4).support,
        res.2 0 + res.2 1 = (11 : ZMod 16)) := by
  intro F0 FY0 F4 FY4 a0 x0 y0 yIn0 x4 y4 yIn4
  have h0 : (BitString.equivZModPow2 0).symm a0.secret = Fin.elim0 := funext fun j => j.elim0
  have hx : (BitString.equivZModPow2 4).symm witnessAShare.secret = x11Bits := by
    ext j
    fin_cases j <;> decide
  obtain ⟨r0a, hr0a⟩ := PMF.support_nonempty
    ((a2yProtocol 0 F0 id).evalWith (batchOTWorld 0 (Bool × Bool)) x0)
  obtain ⟨r0b, hr0b⟩ := PMF.support_nonempty
    ((a2bProtocol 0 F0 id).evalWith (batchOTWorld 0 (Bool × Bool)) x0)
  obtain ⟨r0y, hr0y⟩ := PMF.support_nonempty
    ((y2aGarbledProtocol 0 FY0 id).evalWith (batchOTWorld 0 (Bool × Bool)) yIn0)
  obtain ⟨r1, hr1⟩ := PMF.support_nonempty
    ((a2yProtocol 4 F4 id).evalWith (batchOTWorld 4 (Bool × Bool)) x4)
  obtain ⟨r2, hr2⟩ := PMF.support_nonempty
    ((a2bProtocol 4 F4 id).evalWith (batchOTWorld 4 (Bool × Bool)) x4)
  obtain ⟨r3, hr3⟩ := PMF.support_nonempty
    ((y2aGarbledProtocol 4 FY4 id).evalWith (batchOTWorld 4 (ZMod 16 × Bool)) yIn4)
  refine ⟨⟨r0a, hr0a, h0 ▸ a2yProtocol_correct 0 F0 id a0 hr0a⟩,
    ⟨r0b, hr0b, h0 ▸ a2bProtocol_correct 0 F0 id a0 hr0b⟩,
    ⟨r0y, hr0y, ?_⟩,
    ⟨r1, hr1, hx ▸ a2yProtocol_correct 4 F4 id witnessAShare hr1⟩,
    ⟨r2, hr2, hx ▸ a2bProtocol_correct 4 F4 id witnessAShare hr2⟩,
    ⟨r3, hr3, ?_⟩⟩
  · rw [y2aGarbledProtocol_correct 0 FY0 id y0 Fin.elim0 (fun j => j.elim0) hr0y]
    decide
  · rw [y2aGarbledProtocol_correct 4 FY4 id y4 _ (a2y_correct witnessAShare witnessGarbler) hr3,
      Equiv.apply_symm_apply]
    decide

end NegativeAndBoundary

end

section ConcreteSecurityAndSeparations

example (x : (n : ℕ) → (i : Fin 2) → BitString 2) :
    let M := BitString 2 × Bool
    let noisySingleOTWorld : MultiOracleWorld (otSpec M) := fun _ q => do
      let fail ← (fun u : Fin 4 => decide (u.val < 1)) <$> ProbComp.unifFin 3
      pure (if fail then fun s => Fin.cases (motive := fun s => (otSpec M).Answer () s)
        () (fun _ => (fun _ => false, false)) s else otOutputs q)
    Game.IndistinguishableWithin
      (composeIdealGame (fun _ => b2yProtocol 2 (BitString 2))
        (fun _ => b2yFunctionality 2 (BitString 2)) (fun _ => {1})
        (fun _ J => b2ySim 2 (BitString 2) J)
        (fun _ _ J => composeSim (seqBatchOT 2 M) (seqBatchOTSim 2 M J)
          (fun _ => mappedOTSim id)) x)
      (composeRealGame (fun _ => b2yProtocol 2 (BitString 2)) (fun _ => noisySingleOTWorld)
        (fun _ _ => (seqBatchOT 2 M).compose fun _ => mappedOT id id) (fun _ => {1}) x)
      (fun _ (_ : Unit) _ => True) (fun _ _ => ((2 : ℕ) : ℝ≥0) * (1 / 4 : ℝ≥0)) := by
  intro M noisySingleOTWorld
  refine b2yComposeSeqBatchOT_indistinguishableWithin_of_statistical (fun _ => 2)
    (fun _ => BitString 2) (fun _ => noisySingleOTWorld) (fun _ => mappedOT id id)
    (fun _ => mappedOTSim id) {1} x (fun _ => 1 / 4) (fun _ q d => ?_)
    (fun _ (_ : Unit) _ => True)
  have h0 : semiHonestAdvantage (mappedOT id id) (otWorld M) (otFunctionality M) {1}
      (mappedOTSim id {1}) q d = 0 :=
    (perfectSemiHonestPrivate_mappedOT id id fun _ => rfl).semiHonestAdvantage_eq_zero {1} q d
  have hclose : ∀ op q', CloseTo (ProbComp.eval (otWorld M op q'))
      (ProbComp.eval (noisySingleOTWorld op q')) ((1 / 4 : ℝ≥0) : ℝ≥0∞) := by
    intro _ q'
    have hc : CloseTo ((PMF.uniformOfFintype (Fin 4)).map fun u : Fin 4 => decide (u.val < 1))
        (PMF.pure false) ((1 / 4 : ℝ≥0) : ℝ≥0∞) := by
      rw [closeTo_pure_iff]
      have hcompl : ({false}ᶜ : Set Bool) = {true} := by ext b; cases b <;> simp
      rw [hcompl, PMF.toOuterMeasure_apply_singleton, uniformFin_decide_lt]
      norm_num
    have hmap := (hc.map fun fail : Bool => if fail then
        fun s => Fin.cases (motive := fun s => (otSpec M).Answer () s)
          () (fun _ => (fun _ => false, false)) s
      else otOutputs q').symm
    rw [PMF.pure_map, PMF.map_comp, ← PMF.bind_pure_comp] at hmap
    simpa only [otWorld, otFunctionality, Functionality.ofDeterministic, noisySingleOTWorld,
      ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_unifFin, ProbComp.eval_pure,
      PMF.bind_map, Function.comp_def, Bool.false_eq_true, ↓reduceIte] using hmap
  have hle := semiHonestAdvantage_le_add_mul_of_oracleCloseTo (mappedOT id id) (otWorld M)
    noisySingleOTWorld (otFunctionality M) {1} (mappedOTSim id {1}) q d hclose
  have hr : (seqBatchOTSchedule 1 M).oracleRounds = 1 := rfl
  exact hle.trans_eq (by rw [h0, hr, Nat.cast_one, one_mul, zero_add])

example (x : (n : ℕ) → (i : Fin 2) → BitString 2) :
    Game.IndistinguishableWithin
      (composeOuterIdealGame (fun _ => b2aFunctionality 2) (fun _ => {1})
        (fun _ => b2aSim 2 {1}) x)
      (composeOuterRealGame (fun _ => b2aProtocol 2)
        (fun _ => noisyZeroBatchOTWorld 2 (ZMod (2 ^ 2)) 1 3) (fun _ => {1}) x)
      (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 4 : ℝ≥0)) := by
  refine b2a_worldPerturbed_indistinguishableWithin (fun _ => 2)
    (fun _ => noisyZeroBatchOTWorld 2 (ZMod (2 ^ 2)) 1 3) (fun _ => (1 / 4 : ℝ≥0))
    (fun _ q => ?_) {1} x (fun _ (_ : Unit) _ => True)
  have hc := closeTo_batchOTWorld_noisyZero 2 (ZMod (2 ^ 2)) 1 3 q
  convert hc using 1
  rw [ENNReal.coe_div (by norm_num)]
  norm_num

example
    (S : CoalitionSimulator
      (Schedule.compose
        (fun _ => Schedule.compose (fun _ => [Round.message (spec := noOracleSpec) 0 1
          ((BitString 2 × Bool) × BitString 2 × Bool)])
          (seqBatchOTSchedule 2 (BitString 2 × Bool)))
        (b2ySchedule 2 (BitString 2)))
      (fun _ => BitString 2)
      (Schedule.ComposedCoins
        (fun _ => Schedule.ComposedCoins (fun _ _ => Unit) (fun _ => Unit)
          (seqBatchOTSchedule 2 (BitString 2 × Bool)))
        (TwoPartyCoins (YGarblerShare 2 (BitString 2))) (b2ySchedule 2 (BitString 2)))
      (YaoPartyType 2 (BitString 2)) {1}) :
    semiHonestAdvantage (b2yLeakyProtocol 1 2) noOracleWorld (b2yFunctionality 2 (BitString 2))
        {1} S 0 (b2yLeakyDist 1 2) = (3 / 4 : ℝ≥0) ∧
      ¬ Game.IndistinguishableWithin
          (fun (D : ℕ → _ → ProbComp Bool) n =>
            ProbComp.eval (idealJoint (b2yFunctionality 2 (BitString 2)) {1} S 0 >>= D n))
          (fun (D : ℕ → _ → ProbComp Bool) n =>
            ((b2yLeakyProtocol 1 2).realJoint noOracleWorld {1} 0).bind fun r =>
              ProbComp.eval (D n r))
          (fun _ (_ : Unit) D => D 0 = b2yLeakyDist 1 2) (fun _ _ => (1 / 2 : ℝ≥0)) := by
  have hadv : semiHonestAdvantage (b2yLeakyProtocol 1 2) noOracleWorld
      (b2yFunctionality 2 (BitString 2)) {1} S 0 (b2yLeakyDist 1 2) = (3 / 4 : ℝ≥0) := by
    rw [advantage_b2y_leakyOT_eq 1 2 S]
    apply NNReal.coe_injective
    rw [NNReal.coe_sub (by rw [← NNReal.coe_le_coe]; push_cast; norm_num)]
    push_cast; norm_num
  refine ⟨hadv, Game.IndistinguishableWithin.not_of_lt 0 () (fun _ => b2yLeakyDist 1 2) rfl ?_⟩
  change (1 / 2 : ℝ≥0) < semiHonestAdvantage (b2yLeakyProtocol 1 2) noOracleWorld
    (b2yFunctionality 2 (BitString 2)) {1} S 0 (b2yLeakyDist 1 2)
  rw [hadv]
  norm_num

example :
    let S : CoalitionSimulator (b2aSchedule 2) (fun _ => BitString 2) (fun _ => Unit)
        (fun _ => ZMod (2 ^ 2)) ∅ := fun _ _ => pure fun i =>
      (Finset.notMem_empty i.val i.property).elim
    semiHonestAdvantage (unmaskedB2AProtocol 2) (batchOTWorld 2 (ZMod (2 ^ 2)))
        (b2aFunctionality 2) ∅ S 0 (unmaskedB2ADist 2 ∅) = (3 / 4 : ℝ≥0) ∧
      ¬ Game.IndistinguishableWithin
          (fun (D : ℕ → _ → ProbComp Bool) n =>
            ProbComp.eval (idealJoint (b2aFunctionality 2) ∅ S 0 >>= D n))
          (fun (D : ℕ → _ → ProbComp Bool) n =>
            ((unmaskedB2AProtocol 2).realJoint (batchOTWorld 2 (ZMod (2 ^ 2))) ∅ 0).bind
              fun r => ProbComp.eval (D n r))
          (fun _ (_ : Unit) D => D 0 = unmaskedB2ADist 2 ∅) (fun _ _ => (1 / 2 : ℝ≥0)) := by
  intro S
  have hadv : semiHonestAdvantage (unmaskedB2AProtocol 2) (batchOTWorld 2 (ZMod (2 ^ 2)))
      (b2aFunctionality 2) ∅ S 0 (unmaskedB2ADist 2 ∅) = (3 / 4 : ℝ≥0) := by
    rw [advantage_unmaskedB2A_eq 2 ∅ 0 S]
    apply NNReal.coe_injective
    rw [NNReal.coe_sub (by rw [← NNReal.coe_le_coe]; push_cast; norm_num)]
    push_cast; norm_num
  refine ⟨hadv, Game.IndistinguishableWithin.not_of_lt 0 () (fun _ => unmaskedB2ADist 2 ∅) rfl ?_⟩
  change (1 / 2 : ℝ≥0) < semiHonestAdvantage (unmaskedB2AProtocol 2) (batchOTWorld 2 (ZMod (2 ^ 2)))
    (b2aFunctionality 2) ∅ S 0 (unmaskedB2ADist 2 ∅)
  rw [hadv]
  norm_num

example :
    semiHonestAdvantage (b2aProtocol 2) (noisyZeroBatchOTWorld 2 (ZMod (2 ^ 2)) 1 3)
        (b2aFunctionality 2) {1} (b2aSim 2 {1}) (fun _ _ => false) (b2aNoisyDist 2 {1}) =
      (3 / 16 : ℝ≥0) := by
  rw [advantage_b2a_noisyZero_eq 2 1 3 (by decide) {1} (b2aSim 2 {1})]
  apply NNReal.coe_injective
  rw [NNReal.coe_mul, NNReal.coe_sub (by rw [← NNReal.coe_le_coe]; push_cast; norm_num)]
  push_cast
  norm_num

example (S₂ : (n : ℕ) → (J : Finset (Fin 2)) →
      CoalitionSimulator
        [Round.message (spec := noOracleSpec) 0 1 ((BitString 2 × Bool) × BitString 2 × Bool)]
        (OTIn (BitString 2 × Bool)) (fun _ => Unit) (OTOut (BitString 2 × Bool)) J)
    (x : ℕ → (i : Fin 2) → BitString 2) :
    Game.IndistinguishableWithin
      (composeIdealGame (fun _ => b2yProtocol 2 (BitString 2))
        (fun _ => b2yFunctionality 2 (BitString 2)) (fun _ => ∅)
        (fun _ J => b2ySim 2 (BitString 2) J)
        (fun n _ J => composeSim (seqBatchOT 2 (BitString 2 × Bool))
          (seqBatchOTSim 2 (BitString 2 × Bool) J) (fun _ => S₂ n)) x)
      (composeRealGame (fun _ => b2yProtocol 2 (BitString 2)) (fun _ => noOracleWorld)
        (fun _ _ => (seqBatchOT 2 (BitString 2 × Bool)).compose fun _ =>
          leakyOTSub (BitString 2 × Bool))
        (fun _ => ∅) x)
      (fun _ (_ : Unit) _ => True) (fun _ _ => 0) :=
  b2y_leakyOT_empty_indistinguishableWithin 1 2 S₂ x (fun _ _ _ => True)

example :
    ((y2bProtocol 4 (ZMod 16)).evalWith noOracleWorld
        (Fin.cases (motive := fun i => YaoPartyType 4 (ZMod 16) i)
          (flipYShareBit0 (a2y witnessAShare witnessGarbler)).garbler
          (fun _ => (flipYShareBit0 (a2y witnessAShare witnessGarbler)).active))).map
        (fun res => decide (res.2 0 + res.2 1 = x11Bits)) =
      PMF.pure false := by
  have hy : (a2y witnessAShare witnessGarbler).Valid x11Bits := by
    have hx : (BitString.equivZModPow2 4).symm witnessAShare.secret = x11Bits := by
      ext j
      fin_cases j <;> decide
    exact hx ▸ a2y_correct witnessAShare witnessGarbler
  exact (y2b_flipYShareBit0_error x11Bits _ hy).2

end ConcreteSecurityAndSeparations

end CslibFrontierTests.Crypto.ABY
