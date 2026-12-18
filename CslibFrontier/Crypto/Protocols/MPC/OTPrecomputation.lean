/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.MPC.BatchOT
public import CslibFrontier.Crypto.Protocols.MPC.RandomOT
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Tactic.UniformRelabel

/-!
# Static Semi-Honest Batched Oblivious Transfer from Ideal Random-OT

This module formalizes the static semi-honest batched 1-out-of-2 oblivious transfer construction
from ideal Random-OT over any finite additive group `R` (`[AddGroup R]`), realizing
`batchOTFunctionality` (from `CslibFrontier.Crypto.Protocols.MPC.BatchOT`, [Goldreich2004],
Section 7.3.2, Eq. 7.20, p. 640) via one inputless call to the shared ideal Random-OT
correlation `randomOTSpec k R` / `randomOTWorld k R` (`CslibFrontier.Crypto.Protocols.MPC.RandomOT`)
followed by two online messages:

1. **Shared Ideal Random-OT (`randomOTSpec`, `randomOTAnswer`, `randomOTWorld`,
   `eval_randomOTWorld`):** imported from `CslibFrontier.Crypto.Protocols.MPC.RandomOT`, giving
   sender pairs `r : Fin k → Bool → R` to slot `0` and `(b, fun j => r j (b j))` to slot `1`.
2. **Static Semi-Honest Protocol (`otPrecompSchedule`, `otPrecompProtocol`, `otPrecompSim`,
   `perfectSemiHonestPrivate_otPrecomp`):** adapts the bit masking equations of [Beaver1995]
   (Section 3.2, Fig. 3, p. 104) to any finite `[AddGroup R]`, using one call to
   `randomOTSpec k R` plus two online messages (`d j = c j ^^ b j` from receiver `1 → 0`, and
   `u j bit = m j bit + r j (bit ^^ d j)` from sender `0 → 1`). [Beaver1995], Theorem 3 (p. 104)
   and Sections 2.2–2.3 (pp. 100–101), treat adaptive corruptions (including protocol deviations)
   where inputs arrive after precomputation and remain open; here both parties' inputs are fixed at
   execution start, the inputless ideal correlation oracle is invoked first, and
   `perfectSemiHonestPrivate_otPrecomp` proves static semi-honest privacy against all 4 static
   coalitions `I`.

## Scope

`PerfectSemiHonestPrivate` establishes exact `PMF` equality of joint coalition views and outputs in
the ideal-correlation hybrid model (`randomOTWorld k R`) with unrestricted `ProbComp` simulators and
no polynomial-time simulator certificate (matching `Beaver.lean` and `OTMultiplication.lean`, and
differing from computational security in [Goldreich2004], Definitions 7.2.1 and 7.5.1).

## Main definitions

* `Cslib.Crypto.Protocols.MPC.otPrecompSchedule`, `Cslib.Crypto.Protocols.MPC.otPrecompMaskChoice`,
  `Cslib.Crypto.Protocols.MPC.otPrecompMaskPayload`, `Cslib.Crypto.Protocols.MPC.otPrecompRecover`,
  `Cslib.Crypto.Protocols.MPC.otPrecompProtocol`, `Cslib.Crypto.Protocols.MPC.otPrecompView0`,
  `Cslib.Crypto.Protocols.MPC.otPrecompView1`, `Cslib.Crypto.Protocols.MPC.otPrecompViews`,
  `Cslib.Crypto.Protocols.MPC.otPrecompSim`: static semi-honest batched OT construction from
  ideal Random-OT, party views, and 4-coalition simulator.

## Main results

* `Cslib.Crypto.Protocols.MPC.otPrecompRecover_eq`: algebraic correctness of online un-masking.
* `Cslib.Crypto.Protocols.MPC.evalWith_otPrecompProtocol_of_world`: evaluation formula of
  `otPrecompProtocol k R` in an arbitrary `MultiOracleWorld (randomOTSpec k R)`.
* `Cslib.Crypto.Protocols.MPC.output_otPrecompProtocol_of_mem_support`,
  `Cslib.Crypto.Protocols.MPC.perfectSemiHonestPrivate_otPrecomp`: output correctness and full
  4-coalition static perfect semi-honest privacy of `otPrecompProtocol k R`.

## References

* [D. Beaver, *Precomputing Oblivious Transfer*][Beaver1995], Section 3.2, Fig. 3 (p. 104);
  Theorem 3 (p. 104) and Sections 2.2–2.3 (pp. 100–101) adaptive security remain open.
* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Section 7.2.2.1 (Definition 7.2.1, pp. 620–622), Section 7.3.2 (Eq. 7.20, p. 640), and
  Section 7.5.1.2 (Definition 7.5.1, pp. 696–697).
-/

public section

namespace Cslib.Crypto.Protocols.MPC

open Cslib.Probability Cslib.ProbComp

/-! ### 1. Static Semi-Honest Batched OT Construction -/

/-- Communication schedule for the static semi-honest batched OT construction: one call to
`randomOTSpec k R`, followed by masked choice bits `d` (`1 → 0`) and masked payload pairs `u`
(`0 → 1`). -/
@[expose, reducible] def otPrecompSchedule (k : ℕ) (R : Type) : Schedule 2 (randomOTSpec k R) :=
  [.oracle () (Function.Embedding.refl (Fin 2)),
   .message 1 0 (Fin k → Bool),
   .message 0 1 (Fin k → Bool → R)]

/-- Receiver's round-1 masked choice bits `d j = c j ^^ b j`. -/
@[expose] def otPrecompMaskChoice {k : ℕ} (c b : Fin k → Bool) : Fin k → Bool :=
  fun j => c j ^^ b j

/-- Sender's round-2 masked message pairs `u j bit = m j bit + r j (bit ^^ d j)`. -/
@[expose] def otPrecompMaskPayload {k : ℕ} {R : Type} [Add R]
    (m r : Fin k → Bool → R) (d : Fin k → Bool) : Fin k → Bool → R :=
  fun j bit => m j bit + r j (bit ^^ d j)

/-- Receiver's local output recovery `u j (c j) - rb j`. -/
@[expose] def otPrecompRecover {k : ℕ} {R : Type} [Sub R]
    (u : Fin k → Bool → R) (c : Fin k → Bool) (rb : Fin k → R) : Fin k → R :=
  fun j => u j (c j) - rb j

/-- Exact algebraic correctness of the online un-masking step. -/
theorem otPrecompRecover_eq {k : ℕ} {R : Type} [AddGroup R]
    (m r : Fin k → Bool → R) (c b : Fin k → Bool) :
    otPrecompRecover (otPrecompMaskPayload m r (otPrecompMaskChoice c b)) c
        (fun j => r j (b j)) =
      fun j => m j (c j) := by
  ext j
  simp only [otPrecompRecover, otPrecompMaskPayload, otPrecompMaskChoice, ← Bool.xor_assoc,
    Bool.xor_self, Bool.false_xor, add_sub_cancel_right]

private def otPrecompSteps (k : ℕ) (R : Type) [AddGroup R] :
    Steps (fun i => (batchOTSpec k R).Query () i × Unit)
      ((batchOTSpec k R).Answer ()) (otPrecompSchedule k R) :=
  .oracle (fun _ _ => ()) <|
  .message (fun st₁ =>
    let ((c, _), r₀Recv) := st₁
    let (b, _) := r₀Recv 1 rfl
    otPrecompMaskChoice c b) <|
  .message (fun st₀ =>
    let (((m, _), r₀Recv), dRecv) := st₀
    let r := r₀Recv 0 rfl
    let d := dRecv rfl
    otPrecompMaskPayload m r d) <|
  .done fun i =>
    match i with
    | ⟨0, _⟩ => fun _ => ()
    | ⟨1, _⟩ => fun st₁ =>
        let ((((c, _), r₀Recv), _), uRecv) := st₁
        let (_, rb) := r₀Recv 1 rfl
        let u := uRecv rfl
        otPrecompRecover u c rb

/-- Static semi-honest 2-party batched OT protocol realizing `batchOTFunctionality k R` in
`randomOTWorld k R`. -/
def otPrecompProtocol (k : ℕ) (R : Type) [AddGroup R] :
    Protocol 2 (randomOTSpec k R) (otPrecompSchedule k R)
      ((batchOTSpec k R).Query ()) (fun _ => Unit) ((batchOTSpec k R).Answer ()) where
  sampleCoins _ := pure ()
  steps := otPrecompSteps k R

/-- `otPrecompProtocol k R` draws no private coins (`sampleCoins i = pure ()`). -/
@[simp] theorem otPrecompProtocol_sampleCoins (k : ℕ) (R : Type) [AddGroup R] (i : Fin 2) :
    (otPrecompProtocol k R).sampleCoins i = pure () := by
  dsimp only [otPrecompProtocol]

/-- Sender (`0`) online transcript view in `otPrecompProtocol`. -/
@[expose] def otPrecompView0 {k : ℕ} {R : Type}
    (m r : Fin k → Bool → R) (d : Fin k → Bool) :
    PartyView ((batchOTSpec k R).Query ()) (fun _ => Unit) (otPrecompSchedule k R) 0 where
  input := m
  coins := ()
  received :=
    (Round.receivedOracleRefl (spec := randomOTSpec k R) (op := ()) 0 r,
     (Round.deliverMessage (spec := randomOTSpec k R) (sender := 1) (receiver := 0) d 0,
      (fun h => by simp at h, ())))

/-- Receiver (`1`) online transcript view in `otPrecompProtocol`. -/
@[expose] def otPrecompView1 {k : ℕ} {R : Type}
    (c b : Fin k → Bool) (rb : Fin k → R) (u : Fin k → Bool → R) :
    PartyView ((batchOTSpec k R).Query ()) (fun _ => Unit) (otPrecompSchedule k R) 1 where
  input := c
  coins := ()
  received :=
    (Round.receivedOracleRefl (spec := randomOTSpec k R) (op := ()) 1 (b, rb),
     (fun h => by simp at h,
      (Round.deliverMessage (spec := randomOTSpec k R) (sender := 0) (receiver := 1) u 1, ())))

/-- Combined online party views for `otPrecompProtocol k R`. -/
@[expose] def otPrecompViews {k : ℕ} {R : Type} [AddGroup R]
    (m : Fin k → Bool → R) (c : Fin k → Bool) (r : Fin k → Bool → R) (b : Fin k → Bool) :
    (i : Fin 2) → PartyView ((batchOTSpec k R).Query ()) (fun _ => Unit) (otPrecompSchedule k R) i
  | ⟨0, _⟩ => otPrecompView0 m r (otPrecompMaskChoice c b)
  | ⟨1, _⟩ => otPrecompView1 c b (fun j => r j (b j))
      (otPrecompMaskPayload m r (otPrecompMaskChoice c b))

/-- Exact execution law of `otPrecompProtocol k R` in an arbitrary `MultiOracleWorld
(randomOTSpec k R)` (including biased or compromised Random-OT worlds). -/
theorem evalWith_otPrecompProtocol_of_world (k : ℕ) (R : Type) [AddGroup R]
    (W : MultiOracleWorld (randomOTSpec k R))
    (x : (i : Fin 2) → (batchOTSpec k R).Query () i) :
    (otPrecompProtocol k R).evalWith W x =
      (ProbComp.eval (W () fun _ => ())).map fun ans =>
        (fun i => match i with
          | ⟨0, _⟩ => otPrecompView0 (x 0) (ans 0) (otPrecompMaskChoice (x 1) (ans 1).1)
          | ⟨1, _⟩ => otPrecompView1 (x 1) (ans 1).1 (ans 1).2
              (otPrecompMaskPayload (x 0) (ans 0) (otPrecompMaskChoice (x 1) (ans 1).1)),
         fun i => match i with
          | ⟨0, _⟩ => ()
          | ⟨1, _⟩ => otPrecompRecover
              (otPrecompMaskPayload (x 0) (ans 0) (otPrecompMaskChoice (x 1) (ans 1).1))
              (x 1) (ans 1).2) := by
  rw [Protocol.evalWith_eq]
  change (ProbComp.eval (OracleComp.pi (fun _ : Fin 2 => (pure () : ProbComp Unit)))).bind _ = _
  rw [ProbComp.eval_pi_pure, PMF.pure_bind]
  dsimp only [otPrecompProtocol, otPrecompSteps]
  rw [Steps.evalWith_oracle]
  simp only [Steps.evalWith_message, Steps.evalWith_done, PMF.map_bind, PMF.pure_map]
  refine congrArg (PMF.bind _) (funext fun ans => congrArg PMF.pure (Prod.ext ?_ ?_))
  · refine funext fun i => ?_
    fin_cases i <;> refine PartyView.ext rfl rfl ?_
    · refine Prod.ext (Round.deliverOracle_refl_eq (spec := randomOTSpec k R) (op := ()) ans 0) ?_
      refine Prod.ext rfl (Prod.ext (Round.received_message_eq_of_ne (by decide) _ _) rfl)
    · refine Prod.ext (Round.deliverOracle_refl_eq (spec := randomOTSpec k R) (op := ()) ans 1) ?_
      refine Prod.ext (Round.received_message_eq_of_ne (by decide) _ _) (Prod.ext rfl rfl)
  · refine funext fun i => ?_
    fin_cases i <;> rfl

private theorem evalWith_otPrecompProtocol (k : ℕ) (R : Type)
    [AddGroup R] [Fintype R]
    (x : (i : Fin 2) → (batchOTSpec k R).Query () i) :
    (otPrecompProtocol k R).evalWith (randomOTWorld k R) x =
      (PMF.uniformOfFintype ((Fin k → Bool → R) × (Fin k → Bool))).map fun (r, b) =>
        (otPrecompViews (x 0) (x 1) r b, batchOTAnswer x) := by
  rw [evalWith_otPrecompProtocol_of_world, eval_randomOTWorld, randomOTDist, PMF.map_comp]
  refine PMF.map_congr_on_support _ _ _ fun ⟨r, b⟩ _ => Prod.ext (funext fun i => ?_) ?_
  · fin_cases i <;> rfl
  · refine funext fun i => ?_
    fin_cases i
    · rfl
    · exact otPrecompRecover_eq (x 0) r (x 1) b

/-- Output correctness of `otPrecompProtocol k R`: every execution in the support returns
`batchOTAnswer x`. -/
theorem output_otPrecompProtocol_of_mem_support (k : ℕ) (R : Type)
    [AddGroup R] [Fintype R]
    (x : (i : Fin 2) → (batchOTSpec k R).Query () i)
    {res : ((i : Fin 2) →
        PartyView ((batchOTSpec k R).Query ()) (fun _ => Unit) (otPrecompSchedule k R) i) ×
      ((i : Fin 2) → (batchOTSpec k R).Answer () i)}
    (hres : res ∈ ((otPrecompProtocol k R).evalWith (randomOTWorld k R) x).support) :
    res.snd = batchOTAnswer x := by
  rw [evalWith_otPrecompProtocol, PMF.mem_support_map_iff] at hres
  obtain ⟨_, _, rfl⟩ := hres
  rfl

/-- Static coalition simulator for `otPrecompProtocol k R`:
- `∅`: empty coalition view.
- `{0}`: draws fresh uniform `(r, d)`.
- `{1}`: draws fresh uniform `(b, rb, rnot)` and simulates `u` matching output `z` on `c` and
  `rnot` on `!c`.
- `{0, 1}`: draws fresh uniform `(r, b)` and runs the deterministic interaction on both inputs. -/
@[expose] noncomputable def otPrecompSim (k : ℕ) (R : Type) [AddGroup R] [Fintype R]
    (I : Finset (Fin 2)) :
    CoalitionSimulator (otPrecompSchedule k R)
      ((batchOTSpec k R).Query ()) (fun _ => Unit) ((batchOTSpec k R).Answer ()) I :=
  fun xI yI =>
    if h0 : (0 : Fin 2) ∈ I then
      if h1 : (1 : Fin 2) ∈ I then do
        let r ← ProbComp.uniform (Fin k → Bool → R)
        let b ← ProbComp.uniform (Fin k → Bool)
        return fun i => otPrecompViews (xI ⟨0, h0⟩) (xI ⟨1, h1⟩) r b i.val
      else do
        let r ← ProbComp.uniform (Fin k → Bool → R)
        let d ← ProbComp.uniform (Fin k → Bool)
        let m : Fin k → Bool → R := xI ⟨0, h0⟩
        return fun i =>
          match i with
          | ⟨⟨0, _⟩, _⟩ => otPrecompView0 m r d
          | ⟨⟨1, _⟩, hi1⟩ => absurd hi1 h1
    else
      if h1 : (1 : Fin 2) ∈ I then do
        let b ← ProbComp.uniform (Fin k → Bool)
        let rb ← ProbComp.uniform (Fin k → R)
        let rnot ← ProbComp.uniform (Fin k → R)
        let c : Fin k → Bool := xI ⟨1, h1⟩
        let z : Fin k → R := yI ⟨1, h1⟩
        let u : Fin k → Bool → R := fun j bit => if bit = c j then z j + rb j else rnot j
        return fun i =>
          match i with
          | ⟨⟨0, _⟩, hi0⟩ => absurd hi0 h0
          | ⟨⟨1, _⟩, _⟩ => otPrecompView1 c b rb u
      else
        pure fun i =>
          match i with
          | ⟨⟨0, _⟩, hi0⟩ => absurd hi0 h0
          | ⟨⟨1, _⟩, hi1⟩ => absurd hi1 h1

/-- Full 4-coalition static perfect semi-honest privacy of `otPrecompProtocol k R` in
`randomOTWorld k R` realizing `batchOTFunctionality k R`. -/
theorem perfectSemiHonestPrivate_otPrecomp (k : ℕ) (R : Type) [AddGroup R] [Fintype R] :
    PerfectSemiHonestPrivate (otPrecompProtocol k R) (randomOTWorld k R)
      (batchOTFunctionality k R) (otPrecompSim k R) := by
  refine perfectSemiHonestPrivate_of_deterministic _ _ _ _ ?_
    (output_otPrecompProtocol_of_mem_support k R)
  intro I x
  by_cases h0 : (0 : Fin 2) ∈ I <;> by_cases h1 : (1 : Fin 2) ∈ I
  · rw [evalWith_otPrecompProtocol, PMF.map_comp]
    simp only [otPrecompSim, h0, ↓reduceDIte, h1, pmf_norm, bind_pure_comp,
      ProbComp.eval_uniform, PMF.uniformOfFintype_bind_map]
    refine PMF.map_congr_on_support _ _ _ fun ⟨r, b⟩ _ => funext fun ⟨i, _⟩ => ?_
    fin_cases i <;> rfl
  · rw [evalWith_otPrecompProtocol, PMF.map_comp]
    simp only [otPrecompSim, h0, ↓reduceDIte, h1, pmf_norm, bind_pure_comp,
      ProbComp.eval_uniform, PMF.uniformOfFintype_bind_map]
    relabel_uniform ← ((Equiv.refl _).prodCongr (Equiv.addLeft (x 1 : Fin k → Bool))) with p
    funext ⟨i, hi⟩
    fin_cases i
    · rfl
    · exact absurd hi h1
  · let e := ((randomOTSplitEquiv k R).trans (Equiv.prodAssoc _ _ _)).trans
      ((Equiv.refl _).prodCongr
        ((Equiv.refl _).prodCongr (Equiv.addLeft fun j => x 0 j (!(x 1 j)))))
    rw [evalWith_otPrecompProtocol, PMF.map_comp]
    simp only [otPrecompSim, h0, ↓reduceDIte, h1, pmf_norm, bind_pure_comp,
      ProbComp.eval_uniform, PMF.uniformOfFintype_bind_map]
    relabel_uniform ← e with p
    funext ⟨i, hi⟩
    fin_cases i
    · exact absurd hi h0
    · dsimp only [Finset.restrict, e, randomOTSplitEquiv, Equiv.trans_apply,
        Equiv.prodAssoc_apply, Equiv.prodCongr_apply, Equiv.refl_apply, Equiv.coe_addLeft,
        batchOTAnswer]
      congr 1
      ext j bit
      by_cases hbit : bit = x 1 j
      · simp only [hbit, ↓reduceIte, otPrecompMaskPayload, otPrecompMaskChoice, ← Bool.xor_assoc,
          Bool.xor_self, Bool.false_xor]
        rfl
      · have hnot : bit = !(x 1 j) := Bool.eq_not_of_ne hbit
        simp only [hnot, Bool.not_ne_self, ↓reduceIte, otPrecompMaskPayload, otPrecompMaskChoice,
          ← Bool.xor_assoc, Bool.not_xor_self, Bool.true_xor]
        rfl
  · rw [evalWith_otPrecompProtocol, PMF.map_comp]
    simp only [otPrecompSim, h0, ↓reduceDIte, h1, ProbComp.eval_pure]
    rw [← PMF.map_const (PMF.uniformOfFintype ((Fin k → Bool → R) × (Fin k → Bool))) _]
    refine PMF.map_congr_on_support _ _ _ fun _ _ => funext fun ⟨i, hi⟩ => ?_
    fin_cases i
    · exact absurd hi h0
    · exact absurd hi h1

end Cslib.Crypto.Protocols.MPC
