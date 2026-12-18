/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.MPC.ABY.OTConversions
public import CslibFrontier.Crypto.Protocols.MPC.ABY.RippleCircuit
public import CslibFrontier.Crypto.Protocols.MPC.MapOutput
public import CslibFrontier.Crypto.Protocols.MPC.Yao.ShareOutput
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.UniformRelabel

/-!
# ABY garbled-circuit share conversions (`A2Y`, `A2B`, and `k`-OT `Y2A`) over `MPC.Yao`

Per-instance fixed-`k` steps instantiating garbled-circuit two-party share conversions after
Demmler, Schneider, and Zohner [DemmlerSchneiderZohner2015] (NDSS 2015, Sections IV-C, IV-D, and
IV-F, pp. 7–8; addresses #13261) over `CslibFrontier.Crypto.Protocols.MPC.Yao` and
`CslibFrontier.Crypto.Protocols.MPC.Yao.ShareOutput` using the explicit Kolesnikov–Schneider
ripple-carry adder circuits in `CslibFrontier.Crypto.Protocols.MPC.ABY.RippleCircuit`:

1. **Garbled-circuit Arithmetic-to-Yao (`a2yProtocol`, step toward Section IV-C, p. 7):** in
   `batchOTWorld k (K × Bool)`, parties convert additive shares `(x₀, x₁) : ZMod (2 ^ k)` to a
   `YShare k K` by wrapping `yaoShareProtocol` on `rippleAddCircuit k` with `Protocol.mapInput`
   (reusing `YGarblerShare k K` directly as party `0`'s output).
   - Output validity (`a2yProtocol_correct`): every run yields a valid `YShare k K` encoding
     `(BitString.equivZModPow2 k).symm (a.secret)`.
   - Perfect garbler privacy (`idealJoint_a2y_garbler`, `semiHonestAdvantage_a2y_garbler`): exact
     advantage `0` against a corrupted garbler `{0}`.
2. **Garbled-circuit Arithmetic-to-Boolean (`a2bProtocol = Y2B ∘ A2Y`, step toward Section IV-D,
   p. 7):** post-composes `y2bLocalMap k K` onto `a2yProtocol` via `Protocol.mapOutput` with zero
   additional communication.
   - Output correctness (`a2bProtocol_correct`): every run outputs Boolean shares XORing to
     `(BitString.equivZModPow2 k).symm (a.secret)`.
   - Perfect garbler privacy (`idealJoint_a2b_garbler`, `semiHonestAdvantage_a2b_garbler`): exact
     advantage `0` against `{0}`.
3. **`Y2B` + garbled-`B2A` (`k`-OT) Yao-to-Arithmetic (`y2aGarbledProtocol`, step toward
   Section IV-F, p. 8):** rather than DSZ15 §IV-F's 0-OT wire-key-reuse subtraction circuit, this
   realizes `y2aViaB2AFunctionality` by decoding `YShare` colour bits and running standard decoding
   Yao (`MPC.Yao.yaoProtocol`) on `y2aAdderCircuit k` in `batchOTWorld k (K × Bool)`: `P₀` samples a
   uniform additive mask `r : ZMod (2 ^ k)`, feeds
   `(g.perm, (BitString.equivZModPow2 k).symm r)` alongside `P₁`'s `k` active colour bits via `k`
   OTs, and parties output `(-r, equivZModPow2 k eval)`.
   - Output correctness (`y2aGarbledProtocol_correct`): on any valid `YShare k K` encoding `x`,
     outputs sum to `BitString.equivZModPow2 k x`.
   - Perfect garbler privacy (`idealJoint_y2aGarbled_garbler`,
     `semiHonestAdvantage_y2aGarbled_garbler`): exact advantage `0` against `{0}`.

## Scope and modeling simplifications

* **Single-instance hybrid protocols (deferred evaluator PRF reductions and asymptotic headlines):**
  like `MPC.Yao` and `MPC.Yao.ShareOutput`, all three protocols work in `batchOTWorld k (K × Bool)`
  for fixed `k`, `F`, and `tw` with no `PseudorandomFunction` assumption, asymptotic security
  parameter, OT-extension instantiation, or PPT simulator/reduction certification (tracked in
  #13261 and #5293); evaluator simulators and computational PRF-reduction privacy bounds against
  `{1}` are split out to follow-up work under #13261 and #5293. No `register_result` entry is
  claimed until an asymptotic PPT/PRF family lands.
* **`Y2B` + garbled-`B2A` (`k`-OT) realization in `y2aGarbledProtocol` vs.
  [DemmlerSchneiderZohner2015] §IV-F (p. 8):** `y2aGarbledProtocol` computes `(-r, x + r)` over
  `y2aAdderCircuit k` (using `k` uniform 5-gate adder stages = `k` AND gates rather than `k - 1`
  from omitting the unused MSB carry-out in stage `k - 1`) and transfers `P₁`'s `k` colour bits
  through `batchOTWorld k (K × Bool)` inside `MPC.Yao`, rather than reusing `P₁`'s existing
  `YShare` wire keys with `0` OTs on a subtraction circuit `(r, x - r)`.
* **Independent wire keys:** wire labels use independent per-wire keys `(key w false, key w true)`
  with point-and-permute colour bits (matching `Cslib.Crypto.Garbling` and DSZ15 §III-C1, p. 6),
  not Free-XOR correlated offsets.

## Main definitions

* `Cslib.Crypto.Protocols.MPC.ABY.a2yInputEnc`,
  `Cslib.Crypto.Protocols.MPC.ABY.a2yFunctionality`, `Cslib.Crypto.Protocols.MPC.ABY.a2yProtocol`,
  `Cslib.Crypto.Protocols.MPC.ABY.a2yGarblerSim`: garbled-circuit `A2Y`.
* `Cslib.Crypto.Protocols.MPC.ABY.a2bFunctionality`, `Cslib.Crypto.Protocols.MPC.ABY.a2bProtocol`,
  `Cslib.Crypto.Protocols.MPC.ABY.a2bGarblerSim`: garbled-circuit `A2B = Y2B ∘ A2Y`.
* `Cslib.Crypto.Protocols.MPC.ABY.y2aCircuitIn`,
  `Cslib.Crypto.Protocols.MPC.ABY.y2aGarbledProtocol`,
  `Cslib.Crypto.Protocols.MPC.ABY.y2aGarbledGarblerSim`: `k`-OT garbled-circuit `Y2A` over
  `MPC.Yao` realizing `y2aViaB2AFunctionality` (reusing `TwoPartyCoins` from `ABY.Basic`).

## Main results

* `Cslib.Crypto.Protocols.MPC.ABY.a2yProtocol_correct`,
  `Cslib.Crypto.Protocols.MPC.ABY.idealJoint_a2y_garbler`,
  `Cslib.Crypto.Protocols.MPC.ABY.semiHonestAdvantage_a2y_garbler`: `A2Y` correctness and exact
  garbler privacy.
* `Cslib.Crypto.Protocols.MPC.ABY.a2bProtocol_correct`,
  `Cslib.Crypto.Protocols.MPC.ABY.idealJoint_a2b_garbler`,
  `Cslib.Crypto.Protocols.MPC.ABY.semiHonestAdvantage_a2b_garbler`: `A2B` correctness and exact
  garbler privacy.
* `Cslib.Crypto.Protocols.MPC.ABY.y2aGarbledProtocol_correct`,
  `Cslib.Crypto.Protocols.MPC.ABY.idealJoint_y2aGarbled_garbler`,
  `Cslib.Crypto.Protocols.MPC.ABY.semiHonestAdvantage_y2aGarbled_garbler`: `k`-OT garbled-circuit
  `Y2A` correctness and exact garbler privacy.

## References

* [D. Demmler, T. Schneider, and M. Zohner, *ABY – A Framework for Efficient Mixed-Protocol
  Secure Two-Party Computation*][DemmlerSchneiderZohner2015], NDSS 2015, Sections IV-C, IV-D, and
  IV-F (pp. 7–8).
* [V. Kolesnikov and T. Schneider, *Improved Garbled Circuit: Free XOR Gates and
  Applications*][KolesnikovSchneider2008], ICALP 2008, Section 4 ("Integer Adder and Multiplier",
  pp. 10–11, Fig. 3 of the author's copy; LNCS 5126, pp. 486–498).
* [M. Bellare, V. T. Hoang, and P. Rogaway, *Foundations of Garbled
  Circuits*][BellareHoangRogaway2012], CCS 2012.
-/

public section

namespace Cslib.Crypto.Protocols.MPC.ABY

open Cslib Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean Cslib.Crypto.Garbling
  Cslib.Crypto.Protocols.MPC Cslib.Probability

private theorem evalWith_mapInput {m : ℕ} {spec : MultiOracleSpec} {sc : Schedule m spec}
    {In In' Coins Out : Fin m → Type} (enc : (i : Fin m) → In i → In' i)
    (P : Protocol m spec sc In' Coins Out) (W : MultiOracleWorld spec) (x : (i : Fin m) → In i) :
    (P.mapInput enc).evalWith W x =
      (P.evalWith W (fun i => enc i (x i))).map fun res =>
        (fun i => ⟨x i, (res.1 i).coins, (res.1 i).received⟩, res.2) := by
  simp only [Protocol.evalWith_eq, Protocol.outputOfView, Protocol.mapInput,
    Steps.evalWith_mapState, Steps.outputAt_mapState, PMF.map_bind, PMF.map_comp]
  rfl

private theorem realJoint_mapInput {m : ℕ} {spec : MultiOracleSpec} {sc : Schedule m spec}
    {In In' Coins Out : Fin m → Type} (enc : (i : Fin m) → In i → In' i)
    (P : Protocol m spec sc In' Coins Out) (W : MultiOracleWorld spec) (I : Finset (Fin m))
    (x : (i : Fin m) → In i) :
    (P.mapInput enc).realJoint W I x =
      (P.realJoint W I (fun i => enc i (x i))).map fun res =>
        (fun i : I => ⟨x i.val, (res.1 i).coins, (res.1 i).received⟩, res.2) := by
  simp only [Protocol.realJoint, evalWith_mapInput, PMF.map_comp]
  rfl

private def yGarblerShareEquiv (k : ℕ) (K : Type) :
    YGarblerShare k K ≃ ((Fin k → Bool → K) × BitString k) where
  toFun g := (g.key, g.perm)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-! ### Section 1: Garbled-Circuit `A2Y` (Step toward DSZ15 §IV-C) -/

section A2Y

variable {K T : Type}

/-- Local bit-decomposition input encoding for `A2Y` and `A2B`: maps each party's `ZMod (2 ^ k)`
additive share to its `BitString k` input to `rippleAddCircuit k`. -/
@[expose] def a2yInputEnc (k : ℕ) (i : Fin 2) (a : ZMod (2 ^ k)) : YaoIn k k i :=
  Fin.cases (motive := fun i => YaoIn k k i)
    ((BitString.equivZModPow2 k).symm a) (fun _ => (BitString.equivZModPow2 k).symm a) i

/-- Ideal randomized `A2Y` functionality ([DemmlerSchneiderZohner2015], Section IV-C, p. 7):
samples fresh uniform garbler material `g : YGarblerShare k K` for `P₀` and delivers the active
output labels encoding `(BitString.equivZModPow2 k).symm (x 0 + x 1)` to `P₁`. -/
@[expose] noncomputable def a2yFunctionality (k : ℕ) (K : Type) [Fintype K] [Nonempty K] :
    Functionality 2 (fun _ => ZMod (2 ^ k)) (YaoPartyType k K) :=
  fun x => do
    let g ← ProbComp.uniform (YGarblerShare k K)
    let s := (BitString.equivZModPow2 k).symm (x 0 + x 1)
    return Fin.cases (motive := fun i => YaoPartyType k K i) g (fun _ j => g.label j (s j))

/-- Garbled-circuit ABY `A2Y` protocol ([DemmlerSchneiderZohner2015], Section IV-C, p. 7) in
`batchOTWorld k (K × Bool)`: runs share-output Yao (`yaoShareProtocol`) on `rippleAddCircuit k`
with local input bit-decomposition. -/
@[expose] noncomputable def a2yProtocol (k : ℕ) [AddCommGroup K] [Fintype K]
    (F : K → T → K × Bool) (tw : Slot (rippleAddCircuit k).topology → T) :
    Protocol 2 (batchOTSpec k (K × Bool)) (yaoShareSchedule (rippleAddCircuit k) K)
      (fun _ => ZMod (2 ^ k)) (YaoCoins (rippleAddCircuit k) K) (YaoPartyType k K) :=
  (yaoShareProtocol (rippleAddCircuit k) (fullInterpretation (k := 2)) F tw).mapInput
    (a2yInputEnc k)

/-- Semi-honest garbler simulator for `a2yProtocol`. -/
@[expose] noncomputable def a2yGarblerSim (k : ℕ) (K : Type) [Fintype K] [Nonempty K] :
    CoalitionSimulator (yaoShareSchedule (rippleAddCircuit k) K) (fun _ => ZMod (2 ^ k))
      (YaoCoins (rippleAddCircuit k) K) (YaoPartyType k K) {0} :=
  fun xI yI => do
    let v ← yaoShareGarblerSim (rippleAddCircuit k) K
      (fun i => a2yInputEnc k i.val (xI i)) yI
    return fun i => ⟨xI i, (v i).coins, (v i).received⟩

private theorem eval_rippleAddCircuit_a2yInput (k : ℕ) (x : Fin 2 → ZMod (2 ^ k)) :
    (rippleAddCircuit k).eval (fullInterpretation (k := 2))
        (yaoInput fun i => a2yInputEnc k i (x i)) =
      (BitString.equivZModPow2 k).symm (x 0 + x 1) := by
  change (rippleAddCircuit k).eval (fullInterpretation (k := 2))
      (Fin.append ((BitString.equivZModPow2 k).symm (x 0))
        ((BitString.equivZModPow2 k).symm (x 1))) = _
  rw [eval_rippleAddCircuit, rippleAdd_equivZModPow2_symm]

private theorem eval_a2yFunctionality (k : ℕ) (K : Type) [Fintype K] [Nonempty K]
    (x : Fin 2 → ZMod (2 ^ k)) :
    ProbComp.eval (a2yFunctionality k K x) =
      ProbComp.eval (yaoShareFunctionality (rippleAddCircuit k) (fullInterpretation (k := 2))
        (fun i => a2yInputEnc k i (x i))) := by
  simp only [a2yFunctionality, yaoShareFunctionality, eval_rippleAddCircuit_a2yInput]
  rfl

/-- Correctness of garbled-circuit `A2Y`: every execution of `a2yProtocol` on arithmetic share
`a : AShare k` outputs a valid `YShare k K` encoding `(BitString.equivZModPow2 k).symm a.secret`. -/
theorem a2yProtocol_correct (k : ℕ) [AddCommGroup K] [Fintype K]
    (F : K → T → K × Bool) (tw : Slot (rippleAddCircuit k).topology → T) (a : AShare k)
    {res : ((i : Fin 2) → PartyView (fun _ => ZMod (2 ^ k)) (YaoCoins (rippleAddCircuit k) K)
        (yaoShareSchedule (rippleAddCircuit k) K) i) ×
      ((i : Fin 2) → YaoPartyType k K i)}
    (hres : res ∈ ((a2yProtocol k F tw).evalWith (batchOTWorld k (K × Bool))
      (Fin.cases a.share0 (fun _ => a.share1))).support) :
    (⟨res.2 0, res.2 1⟩ : YShare k K).Valid ((BitString.equivZModPow2 k).symm a.secret) := by
  rw [a2yProtocol, evalWith_mapInput, PMF.mem_support_map_iff] at hres
  obtain ⟨r, hr, rfl⟩ := hres
  have hout := yaoShare_output_of_mem_support (rippleAddCircuit k) (fullInterpretation (k := 2))
    F tw _ hr
  intro j
  change r.2 1 j = (r.2 0).label j _
  rw [hout, eval_rippleAddCircuit_a2yInput]
  rfl

/-- Perfect garbler privacy of garbled-circuit `A2Y`: the ideal joint distribution with
`a2yGarblerSim` equals the real joint distribution of `a2yProtocol` identically. -/
theorem idealJoint_a2y_garbler (k : ℕ) [AddCommGroup K] [Fintype K]
    (F : K → T → K × Bool) (tw : Slot (rippleAddCircuit k).topology → T)
    (x : Fin 2 → ZMod (2 ^ k)) :
    ProbComp.eval (idealJoint (a2yFunctionality k K) {0} (a2yGarblerSim k K) x) =
      (a2yProtocol k F tw).realJoint (batchOTWorld k (K × Bool)) {0} x := by
  have h := congrArg (PMF.map fun res :
      ((i : ({0} : Finset (Fin 2))) → PartyView (YaoIn k k) (YaoCoins (rippleAddCircuit k) K)
        (yaoShareSchedule (rippleAddCircuit k) K) i) ×
      ((i : Fin 2) → YaoShareOut k K i) =>
    (fun i : ({0} : Finset (Fin 2)) =>
        (⟨x i.val, (res.1 i).coins, (res.1 i).received⟩ :
          PartyView (fun _ => ZMod (2 ^ k)) (YaoCoins (rippleAddCircuit k) K)
            (yaoShareSchedule (rippleAddCircuit k) K) i),
      res.2))
    (idealJoint_yaoShare_garbler (rippleAddCircuit k) (injective_outputs_rippleAddCircuit k)
      (fullInterpretation (k := 2)) F tw (fun i => a2yInputEnc k i (x i)))
  rw [a2yProtocol, realJoint_mapInput, ← h]
  simp only [idealJoint, a2yGarblerSim, pmf_norm, eval_a2yFunctionality, Finset.restrict_def]

/-- Corrupted garbler advantage is zero against every distinguisher in `a2yProtocol`. -/
theorem semiHonestAdvantage_a2y_garbler (k : ℕ) [AddCommGroup K] [Fintype K]
    (F : K → T → K × Bool) (tw : Slot (rippleAddCircuit k).topology → T)
    (x : Fin 2 → ZMod (2 ^ k))
    (D : ((i : ({0} : Finset (Fin 2))) →
        PartyView (fun _ => ZMod (2 ^ k)) (YaoCoins (rippleAddCircuit k) K)
          (yaoShareSchedule (rippleAddCircuit k) K) i) ×
      ((i : Fin 2) → YaoPartyType k K i) → ProbComp Bool) :
    semiHonestAdvantage (a2yProtocol k F tw) (batchOTWorld k (K × Bool))
      (a2yFunctionality k K) {0} (a2yGarblerSim k K) x D = 0 :=
  (semiHonestAdvantage_eq_zero_iff _ _ _ _ _ x).mpr (idealJoint_a2y_garbler k F tw x) D

end A2Y

/-! ### Section 2: Garbled-Circuit `A2B = Y2B ∘ A2Y` (Step toward DSZ15 §IV-D) -/

section A2B

variable {K T : Type}

/-- Ideal randomized `A2B` functionality ([DemmlerSchneiderZohner2015], Section IV-D, p. 7):
outputs fresh uniform Boolean XOR shares of `(BitString.equivZModPow2 k).symm (x 0 + x 1)`. -/
@[expose] noncomputable def a2bFunctionality (k : ℕ) :
    Functionality 2 (fun _ => ZMod (2 ^ k)) (fun _ => BitString k) :=
  fun x => ProbComp.sampleAdditiveShares 2 ((BitString.equivZModPow2 k).symm (x 0 + x 1))

/-- Garbled-circuit ABY `A2B = Y2B ∘ A2Y` protocol ([DemmlerSchneiderZohner2015], Section IV-D,
p. 7) in `batchOTWorld k (K × Bool)`: post-composes `y2bLocalMap k K` onto `a2yProtocol` with zero
additional communication. -/
@[expose] noncomputable def a2bProtocol (k : ℕ) [AddCommGroup K] [Fintype K]
    (F : K → T → K × Bool) (tw : Slot (rippleAddCircuit k).topology → T) :
    Protocol 2 (batchOTSpec k (K × Bool)) (yaoShareSchedule (rippleAddCircuit k) K)
      (fun _ => ZMod (2 ^ k)) (YaoCoins (rippleAddCircuit k) K) (fun _ => BitString k) :=
  (a2yProtocol k F tw).mapOutput (y2bLocalMap k K)

/-- Semi-honest garbler simulator for `a2bProtocol`: samples fresh uniform output keys alongside
the garbler's Boolean share `y₀` and delegates to `a2yGarblerSim`. -/
@[expose] noncomputable def a2bGarblerSim (k : ℕ) (K : Type) [Fintype K] [Nonempty K] :
    CoalitionSimulator (yaoShareSchedule (rippleAddCircuit k) K) (fun _ => ZMod (2 ^ k))
      (YaoCoins (rippleAddCircuit k) K) (fun _ => BitString k) {0} :=
  fun xI yI => do
    let gKey ← ProbComp.uniform (Fin k → Bool → K)
    a2yGarblerSim k K xI fun i =>
      Fin.cases (motive := fun j => j ∈ ({0} : Finset (Fin 2)) → YaoPartyType k K j)
        (fun h => ⟨gKey, yI ⟨0, h⟩⟩)
        (fun j h => absurd (Finset.mem_singleton.mp h) (Fin.succ_ne_zero j))
        i.val i.property

/-- Correctness of garbled-circuit `A2B`: every execution of `a2bProtocol` on arithmetic share
`a : AShare k` outputs Boolean shares summing (XORing) to
`(BitString.equivZModPow2 k).symm a.secret`. -/
theorem a2bProtocol_correct (k : ℕ) [AddCommGroup K] [Fintype K]
    (F : K → T → K × Bool) (tw : Slot (rippleAddCircuit k).topology → T) (a : AShare k)
    {res : ((i : Fin 2) → PartyView (fun _ => ZMod (2 ^ k)) (YaoCoins (rippleAddCircuit k) K)
        (yaoShareSchedule (rippleAddCircuit k) K) i) × (Fin 2 → BitString k)}
    (hres : res ∈ ((a2bProtocol k F tw).evalWith (batchOTWorld k (K × Bool))
      (Fin.cases a.share0 (fun _ => a.share1))).support) :
    res.2 0 + res.2 1 = (BitString.equivZModPow2 k).symm a.secret := by
  rw [a2bProtocol, Protocol.evalWith_mapOutput, PMF.mem_support_map_iff] at hres
  obtain ⟨r, hr, rfl⟩ := hres
  exact y2b_correct (a2yProtocol_correct k F tw a hr)

private theorem y2bLocalMap_a2yOut (k : ℕ) (K : Type) (g : YGarblerShare k K) (s : BitString k) :
    (fun i => y2bLocalMap k K i
        (Fin.cases (motive := YaoPartyType k K) g (fun _ j => g.label j (s j)) i)) =
      Fin.cases (motive := fun _ => BitString k) g.perm (fun _ => s - g.perm) := by
  funext i
  fin_cases i <;> rfl

/-- Perfect garbler privacy of garbled-circuit `A2B`: the ideal joint distribution with
`a2bGarblerSim` equals the real joint distribution of `a2bProtocol` identically. -/
theorem idealJoint_a2b_garbler (k : ℕ) [AddCommGroup K] [Fintype K]
    (F : K → T → K × Bool) (tw : Slot (rippleAddCircuit k).topology → T)
    (x : Fin 2 → ZMod (2 ^ k)) :
    ProbComp.eval (idealJoint (a2bFunctionality k) {0} (a2bGarblerSim k K) x) =
      (a2bProtocol k F tw).realJoint (batchOTWorld k (K × Bool)) {0} x := by
  rw [a2bProtocol, Protocol.realJoint_mapOutput, ← idealJoint_a2y_garbler k F tw x]
  let s := (BitString.equivZModPow2 k).symm (x 0 + x 1)
  simp only [idealJoint, a2bFunctionality, a2bGarblerSim, a2yFunctionality,
    ProbComp.eval_sampleAdditiveShares_two, pmf_norm, ProbComp.eval_uniform]
  rw [PMF.bind_comm]
  symm
  relabel_uniform (yGarblerShareEquiv k K) with g
  have hsim : (fun i : ({0} : Finset (Fin 2)) =>
      Fin.cases (motive := fun j => j ∈ ({0} : Finset (Fin 2)) → YaoPartyType k K j)
        (fun _ => ⟨g.key, g.perm⟩)
        (fun j h => absurd (Finset.mem_singleton.mp h) (Fin.succ_ne_zero j)) i.val i.property) =
      fun i : ({0} : Finset (Fin 2)) =>
        Fin.cases (motive := YaoPartyType k K) g (fun _ j => g.label j (s j)) i.val :=
    funext fun ⟨i, hi⟩ => by
      obtain rfl := Finset.mem_singleton.mp hi
      rfl
  dsimp only [yGarblerShareEquiv, Equiv.coe_fn_mk, Finset.restrict_def, Fin.cases_zero]
  simp only [y2bLocalMap_a2yOut, hsim, s]

/-- Corrupted garbler advantage is zero against every distinguisher in `a2bProtocol`. -/
theorem semiHonestAdvantage_a2b_garbler (k : ℕ) [AddCommGroup K] [Fintype K]
    (F : K → T → K × Bool) (tw : Slot (rippleAddCircuit k).topology → T)
    (x : Fin 2 → ZMod (2 ^ k))
    (D : ((i : ({0} : Finset (Fin 2))) →
        PartyView (fun _ => ZMod (2 ^ k)) (YaoCoins (rippleAddCircuit k) K)
          (yaoShareSchedule (rippleAddCircuit k) K) i) ×
      (Fin 2 → BitString k) → ProbComp Bool) :
    semiHonestAdvantage (a2bProtocol k F tw) (batchOTWorld k (K × Bool))
      (a2bFunctionality k) {0} (a2bGarblerSim k K) x D = 0 :=
  (semiHonestAdvantage_eq_zero_iff _ _ _ _ _ x).mpr (idealJoint_a2b_garbler k F tw x) D

end A2B

/-! ### Section 3: `Y2B` + Garbled-`B2A` (`k`-OT) `Y2A` over `MPC.Yao` (Step toward DSZ15 §IV-F) -/

section Y2AGarbled

variable {K T : Type}

/-- Local `y2aAdderCircuit k` inputs induced by `YaoPartyType k K` and `P₀`'s additive mask `r`:
`P₀` supplies `Fin.append (x 0).perm ((BitString.equivZModPow2 k).symm r)` and `P₁` supplies its
active colour bits `fun j => (x 1 j).2`. -/
@[expose] def y2aCircuitIn {k : ℕ} {K : Type} (x : (i : Fin 2) → YaoPartyType k K i)
    (r : ZMod (2 ^ k)) : (i : Fin 2) → YaoIn (k + k) k i :=
  Fin.cases (motive := fun i => YaoIn (k + k) k i)
    (Fin.append (x 0).perm ((BitString.equivZModPow2 k).symm r)) (fun _ j => (x 1 j).2)

/-- `Y2B` + garbled-`B2A` (`k`-OT) garbled-circuit `Y2A` protocol over `MPC.Yao` (step toward
[DemmlerSchneiderZohner2015], Section IV-F, p. 8: computes sign-flipped `(-r, x + r)` over
`y2aAdderCircuit k` and transfers `P₁`'s `k` colour bits via `batchOTWorld k (K × Bool)` rather
than DSZ15 §IV-F's 0-OT wire-key-reuse subtraction circuit). -/
@[expose] noncomputable def y2aGarbledProtocol (k : ℕ) [AddCommGroup K] [Fintype K]
    (F : K → T → K × Bool) (tw : Slot (y2aAdderCircuit k).topology → T) :
    Protocol 2 (batchOTSpec k (K × Bool)) (yaoSchedule (y2aAdderCircuit k) K)
      (YaoPartyType k K) (TwoPartyCoins (ZMod (2 ^ k) × GarblerCoins (y2aAdderCircuit k) K))
      (fun _ => ZMod (2 ^ k)) where
  sampleCoins i :=
    Fin.cases (motive := fun i =>
        ProbComp (TwoPartyCoins (ZMod (2 ^ k) × GarblerCoins (y2aAdderCircuit k) K) i))
      (do
        let r ← ProbComp.uniform (ZMod (2 ^ k))
        let c ← sampleGarblerCoins (y2aAdderCircuit k) K
        pure (r, c))
      (fun _ => pure ()) i
  steps :=
    .message (fun ((g, (r, c)) : YGarblerShare k K ×
          (ZMod (2 ^ k) × GarblerCoins (y2aAdderCircuit k) K)) =>
        yaoSend (y2aAdderCircuit k) (fullInterpretation (k := 2)) F tw
          (Fin.append g.perm ((BitString.equivZModPow2 k).symm r), c))
      (.oracle (fun s st => Fin.cases
          (motive := fun s =>
            (YaoPartyType k K s ×
              TwoPartyCoins (ZMod (2 ^ k) × GarblerCoins (y2aAdderCircuit k) K) s) ×
            (Round.message (spec := batchOTSpec k (K × Bool)) 0 1
              (YaoMessage (k + k) (y2aAdderCircuit k).topology K)).Received s →
            (batchOTSpec k (K × Bool)).Query () s)
          (fun ((g, (r, c)), msg) =>
            yaoQuery (y2aAdderCircuit k) (fullInterpretation (k := 2)) F tw 0
              ((Fin.append g.perm ((BitString.equivZModPow2 k).symm r), c), msg))
          (fun _ ((act, _), _) j => (act j).2) s st)
        (.done fun i st => Fin.cases
          (motive := fun i =>
            ((YaoPartyType k K i ×
                TwoPartyCoins (ZMod (2 ^ k) × GarblerCoins (y2aAdderCircuit k) K) i) ×
              (Round.message (spec := batchOTSpec k (K × Bool)) 0 1
                (YaoMessage (k + k) (y2aAdderCircuit k).topology K)).Received i) ×
              (Round.oracle (spec := batchOTSpec k (K × Bool)) ()
                (Function.Embedding.refl (Fin 2))).Received i → ZMod (2 ^ k))
          (fun (((_, (r, _)), _), _) => -r)
          (fun j ((_, msg), ot) => BitString.equivZModPow2 k
            (yaoDecode F tw (msg (Fin.fin_one_eq_zero j ▸ rfl))
              (ot 1 (Fin.fin_one_eq_zero j ▸ rfl)))) i st))

/-- Semi-honest garbler simulator for `y2aGarbledProtocol`: recovers `r = -y₀`, samples fresh
garbler coins for `y2aAdderCircuit k`, and constructs `P₀`'s view (receiving nothing). -/
@[expose] noncomputable def y2aGarbledGarblerSim (k : ℕ) (K : Type) [Fintype K] [Nonempty K] :
    CoalitionSimulator (yaoSchedule (y2aAdderCircuit k) K) (YaoPartyType k K)
      (TwoPartyCoins (ZMod (2 ^ k) × GarblerCoins (y2aAdderCircuit k) K))
      (fun _ => ZMod (2 ^ k)) {0} :=
  fun xI yI => do
    let c ← sampleGarblerCoins (y2aAdderCircuit k) K
    let g := xI ⟨0, Finset.mem_singleton_self 0⟩
    let r := -yI ⟨0, Finset.mem_singleton_self 0⟩
    let gv := garblerView (y2aAdderCircuit k)
      (Fin.append g.perm ((BitString.equivZModPow2 k).symm r)) c
    return singletonView ⟨g, (r, c), gv.received⟩

private theorem eval_y2aAdderCircuit_in {k : ℕ} {K : Type}
    (x : (i : Fin 2) → YaoPartyType k K i) (r : ZMod (2 ^ k)) :
    (y2aAdderCircuit k).eval (fullInterpretation (k := 2)) (yaoInput (y2aCircuitIn x r)) =
      (BitString.equivZModPow2 k).symm
        (BitString.equivZModPow2 k (y2bLocalMap k K 0 (x 0) + y2bLocalMap k K 1 (x 1)) + r) := by
  change (y2aAdderCircuit k).eval (fullInterpretation (k := 2))
      (Fin.append (Fin.append (x 0).perm ((BitString.equivZModPow2 k).symm r))
        (fun j => (x 1 j).2)) = _
  rw [eval_y2aAdderCircuit]
  apply (BitString.equivZModPow2 k).injective
  rw [equivZModPow2_rippleAdd, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  rfl

private theorem evalWith_y2aGarbled (k : ℕ) [AddCommGroup K] [Fintype K]
    (F : K → T → K × Bool) (tw : Slot (y2aAdderCircuit k).topology → T)
    (x : (i : Fin 2) → YaoPartyType k K i) :
    (y2aGarbledProtocol k F tw).evalWith (batchOTWorld k (K × Bool)) x =
      (PMF.uniformOfFintype (ZMod (2 ^ k))).bind fun r =>
        ((yaoProtocol (y2aAdderCircuit k) (fullInterpretation (k := 2)) F tw).evalWith
          (batchOTWorld k (K × Bool)) (y2aCircuitIn x r)).map fun res =>
          (fun i => Fin.cases
              (motive := fun i => PartyView (YaoPartyType k K)
                (TwoPartyCoins (ZMod (2 ^ k) × GarblerCoins (y2aAdderCircuit k) K))
                (yaoSchedule (y2aAdderCircuit k) K) i)
              ⟨x 0, (r, (res.1 0).coins), (res.1 0).received⟩
              (fun j => ⟨x j.succ, (), (res.1 j.succ).received⟩) i,
            Fin.cases (-r) (fun _ => BitString.equivZModPow2 k (res.2 1))) := by
  have hpi : ProbComp.eval (OracleComp.pi (y2aGarbledProtocol k F tw).sampleCoins) =
      (PMF.uniformOfFintype (ZMod (2 ^ k))).bind fun r =>
        (ProbComp.eval (OracleComp.pi (yaoProtocol (y2aAdderCircuit k)
          (fullInterpretation (k := 2)) F tw).sampleCoins)).map fun cs =>
          twoPartyCoinsOf (C := ZMod (2 ^ k) × GarblerCoins (y2aAdderCircuit k) K) (r, cs 0) := by
    have hs0 : (y2aGarbledProtocol k F tw).sampleCoins 0 = (do
        let r ← ProbComp.uniform (ZMod (2 ^ k))
        let c ← sampleGarblerCoins (y2aAdderCircuit k) K
        pure (r, c)) := rfl
    have hs1 : ProbComp.eval ((y2aGarbledProtocol k F tw).sampleCoins (Fin.succ 0)) =
        PMF.pure (() : TwoPartyCoins (ZMod (2 ^ k) × GarblerCoins (y2aAdderCircuit k) K)
          (Fin.succ 0)) := rfl
    rw [eval_pi_yaoSampleCoins]
    simp only [OracleComp.pi_succ, OracleComp.pi_zero, ProbComp.eval_bind, ProbComp.eval_map,
      ProbComp.eval_pure, hs0, hs1]
    erw [PMF.pure_bind]
    simp only [pmf_norm, ProbComp.eval_uniform]
    refine congrArg (PMF.bind _) (funext fun r => ?_)
    rw [← PMF.bind_pure_comp]
    refine congrArg (PMF.bind _) (funext fun c => ?_)
    erw [ProbComp.eval_pure, PMF.pure_bind]
    exact congrArg PMF.pure (funext fun i => by fin_cases i <;> rfl)
  rw [Protocol.evalWith_eq, hpi, PMF.bind_bind]
  refine congrArg (PMF.bind _) (funext fun r => ?_)
  rw [Protocol.evalWith_eq, PMF.bind_map, PMF.map_bind]
  refine congrArg (PMF.bind _) (funext fun cs => ?_)
  dsimp only [Function.comp_def]
  have hsteps : (y2aGarbledProtocol k F tw).steps.evalWith (batchOTWorld k (K × Bool))
      (fun i => (x i, twoPartyCoinsOf
        (C := ZMod (2 ^ k) × GarblerCoins (y2aAdderCircuit k) K) (r, cs 0) i)) =
      (yaoProtocol (y2aAdderCircuit k) (fullInterpretation (k := 2)) F tw).steps.evalWith
        (batchOTWorld k (K × Bool)) (fun i => (y2aCircuitIn x r i, cs i)) := by
    refine ((Steps.evalWith_message _ _ _ _).trans
      ((congrArg (PMF.map _) (Steps.evalWith_oracle _ _ _ _)).trans ?_)).trans
      ((Steps.evalWith_message _ _ _ _).trans
        ((congrArg (PMF.map _) (Steps.evalWith_oracle _ _ _ _)).trans (by
          simp only [pmf_norm, Steps.evalWith_done, batchOTWorld]
          rfl))).symm
    simp only [pmf_norm, Steps.evalWith_done, batchOTWorld]
    refine congrArg PMF.pure (funext fun i => Prod.ext rfl (Prod.ext ?_ rfl))
    dsimp only
    refine congrArg (fun f => Round.deliverOracle (spec := batchOTSpec k (K × Bool))
      (op := ()) (Function.Embedding.refl (Fin 2)) (batchOTAnswer f) i)
      (funext fun s => by fin_cases s <;> rfl)
  rw [hsteps, PMF.map_comp]
  refine congrArg (PMF.map · _) (funext fun recv =>
    Prod.ext (funext fun i => by fin_cases i <;> rfl) (funext fun i => ?_))
  dsimp only [Protocol.outputOfView, y2aGarbledProtocol, yaoProtocol, Steps.outputAt, yaoOutput]
  fin_cases i <;> rfl

/-- Correctness of `k`-OT garbled-circuit `Y2A`: on any valid `YShare k K` encoding `x`, every
execution of `y2aGarbledProtocol` outputs additive shares summing to
`BitString.equivZModPow2 k x`. -/
theorem y2aGarbledProtocol_correct (k : ℕ) [AddCommGroup K] [Fintype K]
    (F : K → T → K × Bool) (tw : Slot (y2aAdderCircuit k).topology → T) (y : YShare k K)
    (x : BitString k) (hv : y.Valid x)
    {res : ((i : Fin 2) → PartyView (YaoPartyType k K)
        (TwoPartyCoins (ZMod (2 ^ k) × GarblerCoins (y2aAdderCircuit k) K))
        (yaoSchedule (y2aAdderCircuit k) K) i) × (Fin 2 → ZMod (2 ^ k))}
    (hres : res ∈ ((y2aGarbledProtocol k F tw).evalWith (batchOTWorld k (K × Bool))
      (Fin.cases (motive := YaoPartyType k K) y.garbler (fun _ => y.active))).support) :
    res.2 0 + res.2 1 = BitString.equivZModPow2 k x := by
  let xIn : (i : Fin 2) → YaoPartyType k K i :=
    Fin.cases (motive := YaoPartyType k K) y.garbler (fun _ => y.active)
  rw [show (Fin.cases (motive := YaoPartyType k K) y.garbler (fun _ => y.active)) = xIn from rfl,
    evalWith_y2aGarbled, PMF.mem_support_bind_iff] at hres
  obtain ⟨r, -, hr⟩ := hres
  rw [PMF.mem_support_map_iff] at hr
  obtain ⟨w, hw, rfl⟩ := hr
  have hout := yao_output_of_mem_support (y2aAdderCircuit k) (fullInterpretation (k := 2))
    F tw (y2aCircuitIn xIn r) hw
  have h0 : Fin.cases (motive := fun _ : Fin 2 => ZMod (2 ^ k)) (-r)
      (fun _ => BitString.equivZModPow2 k (w.2 1)) 0 = -r := rfl
  have h1 : Fin.cases (motive := fun _ : Fin 2 => ZMod (2 ^ k)) (-r)
      (fun _ => BitString.equivZModPow2 k (w.2 1)) 1 = BitString.equivZModPow2 k (w.2 1) := rfl
  dsimp only
  rw [h0, h1, hout]
  change -r + BitString.equivZModPow2 k
      ((y2aAdderCircuit k).eval (fullInterpretation (k := 2)) (yaoInput (y2aCircuitIn xIn r))) = _
  rw [eval_y2aAdderCircuit_in, Equiv.apply_symm_apply, add_comm _ r, neg_add_cancel_left]
  exact congrArg (BitString.equivZModPow2 k) (y2b_correct hv)

/-- Perfect garbler privacy of `k`-OT garbled-circuit `Y2A`: the ideal joint distribution with
`y2aGarbledGarblerSim` equals the real joint distribution of `y2aGarbledProtocol` identically. -/
theorem idealJoint_y2aGarbled_garbler (k : ℕ) [AddCommGroup K] [Fintype K]
    (F : K → T → K × Bool) (tw : Slot (y2aAdderCircuit k).topology → T)
    (x : (i : Fin 2) → YaoPartyType k K i) :
    ProbComp.eval (idealJoint (y2aViaB2AFunctionality k K) {0} (y2aGarbledGarblerSim k K) x) =
      (y2aGarbledProtocol k F tw).realJoint (batchOTWorld k (K × Bool)) {0} x := by
  let target := BitString.equivZModPow2 k (y2bLocalMap k K 0 (x 0) + y2bLocalMap k K 1 (x 1))
  have hreal : (y2aGarbledProtocol k F tw).realJoint (batchOTWorld k (K × Bool)) {0} x =
      (PMF.uniformOfFintype (ZMod (2 ^ k))).bind fun r =>
        (ProbComp.eval (sampleGarblerCoins (y2aAdderCircuit k) K)).map fun c =>
          (singletonView ⟨x 0, (r, c),
              (garblerView (y2aAdderCircuit k) (y2aCircuitIn x r 0) c).received⟩,
            Fin.cases (-r) (fun _ => target + r)) := by
    rw [Protocol.realJoint, evalWith_y2aGarbled, PMF.map_bind]
    refine congrArg (PMF.bind _) (funext fun r => ?_)
    have hyao := congrArg (PMF.map fun res :
        ((i : ({0} : Finset (Fin 2))) → PartyView (YaoIn (k + k) k) (YaoCoins (y2aAdderCircuit k) K)
          (yaoSchedule (y2aAdderCircuit k) K) i) ×
        ((i : Fin 2) → YaoOut k i) =>
      (singletonView (⟨x 0, (r, (res.1 ⟨0, Finset.mem_singleton_self 0⟩).coins),
          (res.1 ⟨0, Finset.mem_singleton_self 0⟩).received⟩ :
            PartyView (YaoPartyType k K)
              (TwoPartyCoins (ZMod (2 ^ k) × GarblerCoins (y2aAdderCircuit k) K))
              (yaoSchedule (y2aAdderCircuit k) K) 0),
        Fin.cases (motive := fun _ : Fin 2 => ZMod (2 ^ k)) (-r)
          (fun _ => BitString.equivZModPow2 k (res.2 1))))
      (realJoint_yao_garbler (y2aAdderCircuit k) (fullInterpretation (k := 2)) F tw
        (y2aCircuitIn x r))
    rw [Protocol.realJoint, PMF.map_comp] at hyao
    rw [PMF.map_comp]
    refine Eq.trans ?_ (hyao.trans ?_)
    · refine congrArg (PMF.map · _) (funext fun w => Prod.ext (funext fun ⟨i, hi⟩ => ?_) rfl)
      obtain rfl := Finset.mem_singleton.mp hi
      rfl
    · rw [PMF.map_comp]
      refine congrArg (PMF.map · _) (funext fun c => Prod.ext rfl (funext fun i => ?_))
      fin_cases i
      · rfl
      · change BitString.equivZModPow2 k
            ((y2aAdderCircuit k).eval (fullInterpretation (k := 2))
              (yaoInput (y2aCircuitIn x r))) = target + r
        rw [eval_y2aAdderCircuit_in, Equiv.apply_symm_apply]
  rw [hreal, eval_idealJoint, y2aViaB2AFunctionality, b2aFunctionality,
    ProbComp.eval_sampleAdditiveShares_two]
  simp only [y2aGarbledGarblerSim, pmf_norm]
  relabel_uniform (Equiv.neg (ZMod (2 ^ k))) with u₀
  refine congrArg (PMF.map · _) (funext fun c => ?_)
  refine Prod.ext (congrArg singletonView (PartyView.ext rfl rfl ?_)) (funext fun i => ?_)
  · rfl
  · fin_cases i
    · change u₀ = -(-u₀)
      exact (neg_neg u₀).symm
    · change target - u₀ = target + (-u₀)
      exact sub_eq_add_neg target u₀

/-- Corrupted garbler advantage is zero against every distinguisher in `y2aGarbledProtocol`. -/
theorem semiHonestAdvantage_y2aGarbled_garbler (k : ℕ) [AddCommGroup K] [Fintype K]
    (F : K → T → K × Bool) (tw : Slot (y2aAdderCircuit k).topology → T)
    (x : (i : Fin 2) → YaoPartyType k K i)
    (D : ((i : ({0} : Finset (Fin 2))) →
        PartyView (YaoPartyType k K)
          (TwoPartyCoins (ZMod (2 ^ k) × GarblerCoins (y2aAdderCircuit k) K))
          (yaoSchedule (y2aAdderCircuit k) K) i) ×
      (Fin 2 → ZMod (2 ^ k)) → ProbComp Bool) :
    semiHonestAdvantage (y2aGarbledProtocol k F tw) (batchOTWorld k (K × Bool))
      (y2aViaB2AFunctionality k K) {0} (y2aGarbledGarblerSim k K) x D = 0 :=
  (semiHonestAdvantage_eq_zero_iff _ _ _ _ _ x).mpr (idealJoint_y2aGarbled_garbler k F tw x) D

end Y2AGarbled

end Cslib.Crypto.Protocols.MPC.ABY
