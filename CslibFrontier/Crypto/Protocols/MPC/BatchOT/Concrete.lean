/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.MPC.BatchOT.Sequential
public import CslibFrontier.Crypto.Protocols.MPC.Composition.Concrete
import CslibFrontier.Tactic.Negligible

/-!
# Concrete security and sequential composition bounds for batched oblivious transfer

This module lifts the per-instance semi-honest privacy and sequential-composition bounds of
`CslibFrontier/Crypto/Protocols/MPC/BatchOT/Sequential.lean` to resource-indexed
`Cslib.Crypto.Game.IndistinguishableWithin`:

## Main definitions

* `Cslib.Crypto.Protocols.MPC.seqBatchOTRealGame`,
  `Cslib.Crypto.Protocols.MPC.seqBatchOTIdealGame`: real and simulated distinguishing games for
  `seqBatchOT (k n) (M n)` in `otWorld (M n)`.
* `Cslib.Crypto.Protocols.MPC.seqBatchOTComposeRealGame`,
  `Cslib.Crypto.Protocols.MPC.seqBatchOTComposeIdealGame`: real and simulated distinguishing games
  for `(seqBatchOT (k n) (M n)).compose fun _ => Sub n`.

## Main results

* `Cslib.Crypto.Protocols.MPC.seqBatchOT_indistinguishableWithin`: `seqBatchOT (k n) (M n)`
  achieves exact `0` distinguishing advantage against `batchOTFunctionality` and `seqBatchOTSim`
  over arbitrary `{Resource, Within}` in the ideal single-OT world `otWorld (M n)`.
* `Cslib.Crypto.Protocols.MPC.seqBatchOTCompose_indistinguishableWithin_of_statistical`: when
  every single-OT test against `Sub n` has advantage at most `ε n`, substituting `Sub n` yields
  `Game.IndistinguishableWithin` advantage at most `(k n : ℝ≥0) * ε n` over arbitrary
  `{Resource, Within}`.
* `Cslib.Crypto.Protocols.MPC.semiHonestAdvantage_compose_seqBatchOT_compose_le`,
  `Cslib.Crypto.Protocols.MPC.composeSeqBatchOT_indistinguishableWithin_of_statistical`,
  `Cslib.Crypto.Protocols.MPC.negligible_composeSeqBatchOT_of_statistical`: fixed-coalition
  `(k : ℝ≥0) * εOT` transfer and pointwise `Negligible` recovery (under `PolynomiallyBounded k`,
  `Negligible εOT`, uncertified `ProbComp` simulators `#5293`, and unbounded statistical tests)
  through any one-round `batchOTSpec` outer protocol satisfying `PerfectSemiHonestPrivate`.
-/

public section

namespace Cslib.Crypto.Protocols.MPC

open Cslib Cslib.Crypto
open _root_.Cslib.Crypto.Protocols.MPC.Composition
open scoped ENNReal NNReal

/-! ### 1. Ideal-world `seqBatchOT` privacy -/

/-- Real joint view-and-output distinguishing game of `seqBatchOT (k n) (M n)` in
`otWorld (M n)`. -/
@[expose] noncomputable def seqBatchOTRealGame (k : ℕ → ℕ) (M : ℕ → Type) (I : Finset (Fin 2))
    (x : (n : ℕ) → (i : Fin 2) → (batchOTSpec (k n) (M n)).Query () i)
    (D : (n : ℕ) →
      ((i : I) → PartyView ((batchOTSpec (k n) (M n)).Query ()) (fun _ => Unit)
        (seqBatchOTSchedule (k n) (M n)) i) ×
      ((i : Fin 2) → (batchOTSpec (k n) (M n)).Answer () i) → ProbComp Bool)
    (n : ℕ) : Game :=
  ((seqBatchOT (k n) (M n)).realJoint (otWorld (M n)) I (x n)).bind fun r => ProbComp.eval (D n r)

/-- Ideal joint view-and-output distinguishing game of `batchOTFunctionality (k n) (M n)` with
`seqBatchOTSim (k n) (M n) I`. -/
@[expose] noncomputable def seqBatchOTIdealGame (k : ℕ → ℕ) (M : ℕ → Type) (I : Finset (Fin 2))
    (x : (n : ℕ) → (i : Fin 2) → (batchOTSpec (k n) (M n)).Query () i)
    (D : (n : ℕ) →
      ((i : I) → PartyView ((batchOTSpec (k n) (M n)).Query ()) (fun _ => Unit)
        (seqBatchOTSchedule (k n) (M n)) i) ×
      ((i : Fin 2) → (batchOTSpec (k n) (M n)).Answer () i) → ProbComp Bool)
    (n : ℕ) : Game :=
  (ProbComp.eval (idealJoint (batchOTFunctionality (k n) (M n)) I
    (seqBatchOTSim (k n) (M n) I) (x n))).bind fun r => ProbComp.eval (D n r)

/-- **Unconditional `seqBatchOT` privacy (`Game.IndistinguishableWithin`, `0` error)**: in the
single-transfer hybrid world `otWorld (M n)`, `seqBatchOT (k n) (M n)` is concretely
`0`-indistinguishable from `batchOTFunctionality (k n) (M n)` with `seqBatchOTSim` over arbitrary
`{Resource, Within}`. -/
theorem seqBatchOT_indistinguishableWithin {Resource : Type*} (k : ℕ → ℕ) (M : ℕ → Type)
    (I : Finset (Fin 2))
    (x : (n : ℕ) → (i : Fin 2) → (batchOTSpec (k n) (M n)).Query () i)
    (Within : ℕ → Resource →
      ((n : ℕ) → ((i : I) → PartyView ((batchOTSpec (k n) (M n)).Query ()) (fun _ => Unit)
          (seqBatchOTSchedule (k n) (M n)) i) ×
        ((i : Fin 2) → (batchOTSpec (k n) (M n)).Answer () i) → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin (seqBatchOTIdealGame k M I x) (seqBatchOTRealGame k M I x)
      Within (fun _ _ => 0) := by
  intro n _ D _
  rw [seqBatchOTIdealGame, seqBatchOTRealGame,
    perfectSemiHonestPrivate_seqBatchOT (k n) (M n) I (x n), Game.advantage_self]

/-! ### 2. Statistical single-transfer substitution -/

/-- Real joint distinguishing game of `(seqBatchOT (k n) (M n)).compose fun _ => Sub n`. -/
@[expose] noncomputable def seqBatchOTComposeRealGame {spec₂ : ℕ → MultiOracleSpec}
    {sc₂ : (n : ℕ) → Schedule 2 (spec₂ n)} {Coins₂ : (n : ℕ) → Fin 2 → Type}
    (k : ℕ → ℕ) (M : ℕ → Type) (W₂ : (n : ℕ) → MultiOracleWorld (spec₂ n))
    (Sub : (n : ℕ) → Protocol 2 (spec₂ n) (sc₂ n) (OTIn (M n)) (Coins₂ n) (OTOut (M n)))
    (I : Finset (Fin 2)) (x : (n : ℕ) → (i : Fin 2) → (batchOTSpec (k n) (M n)).Query () i)
    (D : (n : ℕ) → ((i : I) → PartyView ((batchOTSpec (k n) (M n)).Query ())
        (Schedule.ComposedCoins (fun _ => Coins₂ n) (fun _ => Unit)
          (seqBatchOTSchedule (k n) (M n)))
        (Schedule.compose (fun _ => sc₂ n) (seqBatchOTSchedule (k n) (M n))) i) ×
      ((i : Fin 2) → (batchOTSpec (k n) (M n)).Answer () i) → ProbComp Bool)
    (n : ℕ) : Game :=
  (((seqBatchOT (k n) (M n)).compose fun _ => Sub n).realJoint (W₂ n) I (x n)).bind fun r =>
    ProbComp.eval (D n r)

/-- Ideal joint distinguishing game for `(seqBatchOT (k n) (M n)).compose fun _ => Sub n` with
`composeSim`. -/
@[expose] noncomputable def seqBatchOTComposeIdealGame {spec₂ : ℕ → MultiOracleSpec}
    {sc₂ : (n : ℕ) → Schedule 2 (spec₂ n)} {Coins₂ : (n : ℕ) → Fin 2 → Type}
    (k : ℕ → ℕ) (M : ℕ → Type)
    (S₂ : (n : ℕ) → (J : Finset (Fin 2)) →
      CoalitionSimulator (sc₂ n) (OTIn (M n)) (Coins₂ n) (OTOut (M n)) J)
    (I : Finset (Fin 2)) (x : (n : ℕ) → (i : Fin 2) → (batchOTSpec (k n) (M n)).Query () i)
    (D : (n : ℕ) → ((i : I) → PartyView ((batchOTSpec (k n) (M n)).Query ())
        (Schedule.ComposedCoins (fun _ => Coins₂ n) (fun _ => Unit)
          (seqBatchOTSchedule (k n) (M n)))
        (Schedule.compose (fun _ => sc₂ n) (seqBatchOTSchedule (k n) (M n))) i) ×
      ((i : Fin 2) → (batchOTSpec (k n) (M n)).Answer () i) → ProbComp Bool)
    (n : ℕ) : Game :=
  (ProbComp.eval (idealJoint (batchOTFunctionality (k n) (M n)) I
    (composeSim (seqBatchOT (k n) (M n)) (seqBatchOTSim (k n) (M n) I) (fun _ => S₂ n))
    (x n))).bind fun r => ProbComp.eval (D n r)

/-- **Unconditional `k * ε` substitution for statistically secure single transfers**: when every
test against `Sub n` has semi-honest advantage at most `ε n`, `(seqBatchOT (k n) (M n)).compose`
has `Game.IndistinguishableWithin` advantage at most `(k n : ℝ≥0) * ε n` over arbitrary
`{Resource, Within}`. -/
theorem seqBatchOTCompose_indistinguishableWithin_of_statistical
    {Resource : Type*} {spec₂ : ℕ → MultiOracleSpec}
    {sc₂ : (n : ℕ) → Schedule 2 (spec₂ n)} {Coins₂ : (n : ℕ) → Fin 2 → Type}
    (k : ℕ → ℕ) (M : ℕ → Type) (W₂ : (n : ℕ) → MultiOracleWorld (spec₂ n))
    (Sub : (n : ℕ) → Protocol 2 (spec₂ n) (sc₂ n) (OTIn (M n)) (Coins₂ n) (OTOut (M n)))
    (S₂ : (n : ℕ) → (J : Finset (Fin 2)) →
      CoalitionSimulator (sc₂ n) (OTIn (M n)) (Coins₂ n) (OTOut (M n)) J)
    (I : Finset (Fin 2)) (x : (n : ℕ) → (i : Fin 2) → (batchOTSpec (k n) (M n)).Query () i)
    (ε : ℕ → ℝ≥0)
    (hε : ∀ n q d,
      semiHonestAdvantage (Sub n) (W₂ n) (otFunctionality (M n)) I (S₂ n I) q d ≤ ε n)
    (Within : ℕ → Resource →
      ((n : ℕ) → ((i : I) → PartyView ((batchOTSpec (k n) (M n)).Query ())
          (Schedule.ComposedCoins (fun _ => Coins₂ n) (fun _ => Unit)
            (seqBatchOTSchedule (k n) (M n)))
          (Schedule.compose (fun _ => sc₂ n) (seqBatchOTSchedule (k n) (M n))) i) ×
        ((i : Fin 2) → (batchOTSpec (k n) (M n)).Answer () i) → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin (seqBatchOTComposeIdealGame k M S₂ I x)
      (seqBatchOTComposeRealGame k M W₂ Sub I x) Within (fun n _ => (k n : ℝ≥0) * ε n) := by
  intro n _ D _
  have hle := semiHonestAdvantage_seqBatchOT_compose_le_mul (k n) (M n) (W₂ n) (Sub n) (S₂ n) I
    (ε n) (fun q d => ENNReal.coe_le_coe.mpr (hε n q d)) (x n) (D n)
  rw [seqBatchOTComposeIdealGame, seqBatchOTComposeRealGame, ← ProbComp.eval_bind]
  change semiHonestAdvantage ((seqBatchOT (k n) (M n)).compose fun _ => Sub n) (W₂ n)
    (batchOTFunctionality (k n) (M n)) I
    (composeSim (seqBatchOT (k n) (M n)) (seqBatchOTSim (k n) (M n) I) fun _ => S₂ n)
    (x n) (D n) ≤ (k n : ℝ≥0) * ε n
  exact ENNReal.coe_le_coe.mp (by simpa only [ENNReal.coe_mul, ENNReal.coe_natCast] using hle)

/-! ### 3. Fixed-coalition composition through a one-round `batchOTSpec` outer protocol -/

/-- **Fixed-coalition `k * εOT` bound through a one-round `batchOTSpec` outer protocol:** for any
two-party protocol `P` making a single full-party `batchOTSpec k M` oracle call that is perfectly
semi-honest private in `batchOTWorld k M` (`hP`), and any single-OT subprotocol `Sub` achieving
statistical (unbounded-distinguisher) privacy `εOT` at the **fixed** coalition `I` (with uncertified
`ProbComp` simulator `S₂`), composing `P` with `(seqBatchOT k M).compose fun _ => Sub` incurs
semi-honest advantage at most `(k : ℝ≥0) * εOT` at `I`. -/
theorem semiHonestAdvantage_compose_seqBatchOT_compose_le
    {spec₂ : MultiOracleSpec} {sc₂ : Schedule 2 spec₂} {In Coins₁ Coins₂ Out : Fin 2 → Type}
    (k : ℕ) (M : Type)
    (P : Protocol 2 (batchOTSpec k M)
      [Round.oracle (spec := batchOTSpec k M) () (Function.Embedding.refl (Fin 2))]
      In Coins₁ Out)
    (W₂ : MultiOracleWorld spec₂) (f : Functionality 2 In Out)
    (S₁ : (J : Finset (Fin 2)) →
      CoalitionSimulator
        [Round.oracle (spec := batchOTSpec k M) () (Function.Embedding.refl (Fin 2))]
        In Coins₁ Out J)
    (hP : PerfectSemiHonestPrivate P (batchOTWorld k M) f S₁)
    (Sub : Protocol 2 spec₂ sc₂ (OTIn M) Coins₂ (OTOut M))
    (S₂ : (J : Finset (Fin 2)) → CoalitionSimulator sc₂ (OTIn M) Coins₂ (OTOut M) J)
    (I : Finset (Fin 2)) (εOT : ℝ≥0)
    (hSub : ∀ q d, semiHonestAdvantage Sub W₂ (otFunctionality M) I (S₂ I) q d ≤ εOT)
    (x : (i : Fin 2) → In i)
    (D : ((i : I) → PartyView In
        (Schedule.ComposedCoins (fun _ => Schedule.ComposedCoins (fun _ => Coins₂) (fun _ => Unit)
          (seqBatchOTSchedule k M)) Coins₁
          [Round.oracle (spec := batchOTSpec k M) () (Function.Embedding.refl (Fin 2))])
        (Schedule.compose (fun _ => Schedule.compose (fun _ => sc₂) (seqBatchOTSchedule k M))
          [Round.oracle (spec := batchOTSpec k M) () (Function.Embedding.refl (Fin 2))]) i) ×
      ((i : Fin 2) → Out i) → ProbComp Bool) :
    semiHonestAdvantage
        (P.compose fun _ => (seqBatchOT k M).compose fun _ => Sub) W₂ f I
        (composeSim P (S₁ I) fun _ J =>
          composeSim (seqBatchOT k M) (seqBatchOTSim k M J) (fun _ => S₂))
        x D ≤ (k : ℝ≥0) * εOT := by
  rw [← ENNReal.coe_le_coe, ENNReal.coe_mul, ENNReal.coe_natCast]
  refine (semiHonestAdvantage_compose_le_replacementBound P (batchOTWorld k M) W₂
    f I (S₁ I) _ _ x D).trans ?_
  rw [hP.semiHonestAdvantage_eq_zero I x _, ENNReal.coe_zero, zero_add]
  have hsteps : ∀ (c₁ : (i : Fin 2) → Coins₁ i)
      (D' : ((i : I) → Schedule.SubCoins
          (fun _ => Schedule.ComposedCoins (fun _ => Coins₂) (fun _ => Unit)
            (seqBatchOTSchedule k M))
          [Round.oracle (spec := batchOTSpec k M) () (Function.Embedding.refl (Fin 2))] i.val ×
        Schedule.Received (Schedule.compose (fun _ => Schedule.compose (fun _ => sc₂)
          (seqBatchOTSchedule k M))
          [Round.oracle (spec := batchOTSpec k M) () (Function.Embedding.refl (Fin 2))]) i.val) ×
        ((i : Fin 2) → Out i) → ProbComp Bool),
      replacementBound (batchOTWorld k M) W₂
        (fun _ => (seqBatchOT k M).compose fun _ => Sub)
        (fun _ J => composeSim (seqBatchOT k M) (seqBatchOTSim k M J) (fun _ => S₂))
        I P.steps (fun i => (x i, c₁ i)) D' ≤ (k : ℝ≥0∞) * εOT := by
    have hmul : ∀ (J : Finset (Fin 2)) (_hJ : J = I)
        (q : (i : Fin 2) → (batchOTSpec k M).Query () i)
        (d : ((i : J) → PartyView ((batchOTSpec k M).Query ())
            (Schedule.ComposedCoins (fun _ => Coins₂) (fun _ => Unit)
              (seqBatchOTSchedule k M))
            (Schedule.compose (fun _ => sc₂) (seqBatchOTSchedule k M)) i) ×
          ((i : Fin 2) → (batchOTSpec k M).Answer () i) → ProbComp Bool),
        (semiHonestAdvantage ((seqBatchOT k M).compose fun _ => Sub) W₂
          (batchOTFunctionality k M) J
          (composeSim (seqBatchOT k M) (seqBatchOTSim k M J) (fun _ => S₂))
          q d : ℝ≥0∞) ≤ (k : ℝ≥0∞) * εOT := by
      rintro J rfl q d
      exact semiHonestAdvantage_seqBatchOT_compose_le_mul k M W₂ Sub S₂ J
        εOT (fun q' d' => ENNReal.coe_le_coe.mpr (hSub q' d')) q d
    intro c₁ D'
    match P.steps with
    | .oracle query (.done output) =>
      rw [replacementBound.eq_def]
      dsimp only
      simp_rw [replacementBound.eq_def]
      simp only [mul_zero, tsum_zero, add_zero]
      have hbw : batchOTWorld k M () = batchOTFunctionality k M := funext fun _ => rfl
      rw [hbw]
      exact hmul _ (subCoalition_refl I) _ _
  calc ∑' c₁, ProbComp.eval (OracleComp.pi P.sampleCoins) c₁ *
        replacementBound (batchOTWorld k M) W₂ _ _ I P.steps _ _
      ≤ ∑' c₁, ProbComp.eval (OracleComp.pi P.sampleCoins) c₁ * ((k : ℝ≥0∞) * εOT) :=
        tsum_le_tsum fun c₁ => mul_le_mul' le_rfl (hsteps c₁ _)
    _ = (k : ℝ≥0∞) * εOT := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-- **Family-level `Game.IndistinguishableWithin` transfer through a one-round `batchOTSpec` outer
protocol:** lifts `semiHonestAdvantage_compose_seqBatchOT_compose_le` to `(k n : ℝ≥0) * εOT n`
concrete indistinguishability over arbitrary `{Resource, Within}` when `Sub n` is statistically
`εOT n`-private at the fixed coalition `I` (with uncertified `ProbComp` simulator `S₂`). -/
theorem composeSeqBatchOT_indistinguishableWithin_of_statistical
    {Resource : Type*} {spec₂ : ℕ → MultiOracleSpec}
    {sc₂ : (n : ℕ) → Schedule 2 (spec₂ n)} {In Coins₁ Coins₂ Out : ℕ → Fin 2 → Type}
    (k : ℕ → ℕ) (M : ℕ → Type)
    (P : (n : ℕ) → Protocol 2 (batchOTSpec (k n) (M n))
      [Round.oracle (spec := batchOTSpec (k n) (M n)) () (Function.Embedding.refl (Fin 2))]
      (In n) (Coins₁ n) (Out n))
    (W₂ : (n : ℕ) → MultiOracleWorld (spec₂ n))
    (f : (n : ℕ) → Functionality 2 (In n) (Out n))
    (S₁ : (n : ℕ) → (J : Finset (Fin 2)) →
      CoalitionSimulator
        [Round.oracle (spec := batchOTSpec (k n) (M n)) () (Function.Embedding.refl (Fin 2))]
        (In n) (Coins₁ n) (Out n) J)
    (hP : ∀ n, PerfectSemiHonestPrivate (P n) (batchOTWorld (k n) (M n)) (f n) (S₁ n))
    (Sub : (n : ℕ) → Protocol 2 (spec₂ n) (sc₂ n) (OTIn (M n)) (Coins₂ n) (OTOut (M n)))
    (S₂ : (n : ℕ) → (J : Finset (Fin 2)) →
      CoalitionSimulator (sc₂ n) (OTIn (M n)) (Coins₂ n) (OTOut (M n)) J)
    (I : Finset (Fin 2)) (x : (n : ℕ) → (i : Fin 2) → In n i) (εOT : ℕ → ℝ≥0)
    (hSub : ∀ n q d,
      semiHonestAdvantage (Sub n) (W₂ n) (otFunctionality (M n)) I (S₂ n I) q d ≤ εOT n)
    (Within : ℕ → Resource → _ → Prop) :
    Game.IndistinguishableWithin
      (composeIdealGame P f (fun _ => I) S₁
        (fun n _ J => composeSim (seqBatchOT (k n) (M n)) (seqBatchOTSim (k n) (M n) J)
          (fun _ => S₂ n)) x)
      (composeRealGame P W₂ (fun n _ => (seqBatchOT (k n) (M n)).compose fun _ => Sub n)
        (fun _ => I) x)
      Within (fun n _ => (k n : ℝ≥0) * εOT n) := fun n _ D _ =>
  semiHonestAdvantage_compose_seqBatchOT_compose_le (k n) (M n) (P n) (W₂ n) (f n) (S₁ n) (hP n)
    (Sub n) (S₂ n) I (εOT n) (hSub n) (x n) (D n)

/-- **Pointwise `Negligible` recovery through a one-round `batchOTSpec` outer protocol:** under
`PolynomiallyBounded k`, `Negligible εOT`, and statistical (unbounded-distinguisher) single-OT
privacy `hSub` at the fixed coalition `I` (with uncertified `ProbComp` simulator `S₂`, `#5293`),
composing any perfectly semi-honest private one-round `batchOTSpec` protocol `P` with
`seqBatchOT` and `Sub` has pointwise `Negligible` `semiHonestAdvantage` (statistical security, not
computational `ProtocolFamily.SemiHonestSecure`). -/
theorem negligible_composeSeqBatchOT_of_statistical
    {spec₂ : ℕ → MultiOracleSpec} {sc₂ : (n : ℕ) → Schedule 2 (spec₂ n)}
    {In Coins₁ Coins₂ Out : ℕ → Fin 2 → Type}
    (k : ℕ → ℕ) (M : ℕ → Type)
    (P : (n : ℕ) → Protocol 2 (batchOTSpec (k n) (M n))
      [Round.oracle (spec := batchOTSpec (k n) (M n)) () (Function.Embedding.refl (Fin 2))]
      (In n) (Coins₁ n) (Out n))
    (W₂ : (n : ℕ) → MultiOracleWorld (spec₂ n))
    (f : (n : ℕ) → Functionality 2 (In n) (Out n))
    (S₁ : (n : ℕ) → (J : Finset (Fin 2)) →
      CoalitionSimulator
        [Round.oracle (spec := batchOTSpec (k n) (M n)) () (Function.Embedding.refl (Fin 2))]
        (In n) (Coins₁ n) (Out n) J)
    (hP : ∀ n, PerfectSemiHonestPrivate (P n) (batchOTWorld (k n) (M n)) (f n) (S₁ n))
    (Sub : (n : ℕ) → Protocol 2 (spec₂ n) (sc₂ n) (OTIn (M n)) (Coins₂ n) (OTOut (M n)))
    (S₂ : (n : ℕ) → (J : Finset (Fin 2)) →
      CoalitionSimulator (sc₂ n) (OTIn (M n)) (Coins₂ n) (OTOut (M n)) J)
    (I : Finset (Fin 2)) (x : (n : ℕ) → (i : Fin 2) → In n i) (εOT : ℕ → ℝ≥0)
    (hk : PolynomiallyBounded k) (hε : Negligible εOT)
    (hSub : ∀ n q d,
      semiHonestAdvantage (Sub n) (W₂ n) (otFunctionality (M n)) I (S₂ n I) q d ≤ εOT n)
    (D : (n : ℕ) → _) :
    Negligible fun n =>
      semiHonestAdvantage
        ((P n).compose fun _ => (seqBatchOT (k n) (M n)).compose fun _ => Sub n)
        (W₂ n) (f n) I
        (composeSim (P n) (S₁ n I) fun _ J =>
          composeSim (seqBatchOT (k n) (M n)) (seqBatchOTSim (k n) (M n) J) (fun _ => S₂ n))
        (x n) (D n) := by
  have hbound : ∀ n, semiHonestAdvantage _ _ _ _ _ (x n) (D n) ≤ (k n : ℝ≥0) * εOT n := fun n =>
    semiHonestAdvantage_compose_seqBatchOT_compose_le (k n) (M n) (P n) (W₂ n) (f n) (S₁ n) (hP n)
      (Sub n) (S₂ n) I (εOT n) (hSub n) (x n) (D n)
  negligible using hbound

end Cslib.Crypto.Protocols.MPC
