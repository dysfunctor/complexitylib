/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.Hofmeister.Encoding
public import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.Hofmeister.SinglePrime
public import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.Hofmeister.Compiler
public import CslibFrontier.Computability.Circuit.SatCount
public import CslibFrontier.Computability.Complexity.Problems.CircuitSAT
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
import CslibFrontier.Computability.Circuit.Encoding.PolyTime
import CslibFrontier.Computability.Circuit.Simps
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime
import CslibFrontier.Foundations.Data.Nat.Asymptotics
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# `P`-Uniform Depth-`d` Hofmeister Weight Reduction (`THR^d ⊆ MAJ^{d+1}`) and SAT/CAPP Transfers

This umbrella module re-exports the decomposed single-prime Hofmeister weight-reduction compiler
(`Hofmeister.Encoding`, `Hofmeister.SinglePrime`, `Hofmeister.Compiler`) and establishes the
resulting `P`-uniform depth-hierarchy inclusions and white-box SAT / CAPP transfers
([GoldmannHastadRazborov1992], Theorem 1; [Hofmeister1996], Theorem 2):

1. **`P`-uniform depth hierarchy:** `PUniformIntThrDepth`, `PUniformMajDepth`, and
   `PUniformExtMajDepth`, together with the exact `+1`-depth uniform inclusions
   `PUniformIntThrDepth_subset_PUniformMajDepth_succ` and
   `PUniformIntThrDepth_subset_PUniformExtMajDepth_succ`.
2. **Exact `+1`-depth white-box SAT and CAPP transfers:** `lift_superpoly_savings_via_polytime`,
   `exists_intThrDepthSAT_of_majDepthSuccSAT`, and `exists_intThrDepthCAPP_of_majDepthSuccCAPP`,
   lifting superpolynomial-savings SAT and additive-`ε` CAPP algorithms from unweighted `MAJ^{d+1}`
   (`Unbounded.encExtCircuit 1`) to arbitrary binary-encoded depth-`d` `IntThreshold` circuits
   (`encIntThresholdCircuit 1`).

## Main definitions

* `Cslib.Circuits.Boolean.WeightedThreshold.PUniformIntThrDepth`,
  `Cslib.Circuits.Boolean.WeightedThreshold.PUniformMajDepth`,
  `Cslib.Circuits.Boolean.WeightedThreshold.PUniformExtMajDepth`: `P`-uniform constant-depth
  weighted and unweighted threshold circuit classes.
* `Cslib.Circuits.Boolean.WeightedThreshold.circuitAcceptProb`: exact rational acceptance
  probability of a single-output Boolean circuit.
* `Cslib.Circuits.Boolean.WeightedThreshold.HasSuperpolyMajDepthSATDecider`,
  `Cslib.Circuits.Boolean.WeightedThreshold.HasSuperpolyIntThrDepthSATDecider`:
  superpolynomial-savings white-box SAT hypotheses at fixed depth `d`.
* `Cslib.Circuits.Boolean.WeightedThreshold.HasMajDepthCAPP`,
  `Cslib.Circuits.Boolean.WeightedThreshold.HasIntThrDepthCAPP`:
  superpolynomial-savings deterministic white-box CAPP hypotheses at fixed depth `d`.

## Main results

* `Cslib.Circuits.Boolean.WeightedThreshold.PUniformIntThrDepth_subset_PUniformMajDepth_succ`,
  `Cslib.Circuits.Boolean.WeightedThreshold.PUniformIntThrDepth_subset_PUniformExtMajDepth_succ`:
  `P`-uniform `THR^d ⊆ MAJ^{d+1}` inclusions.
* `Cslib.Circuits.Boolean.WeightedThreshold.lift_superpoly_savings_via_polytime`: generic
  polynomial-time reduction transfer for superpolynomial-savings algorithms.
* `Cslib.Circuits.Boolean.WeightedThreshold.exists_intThrDepthSAT_of_majDepthSuccSAT`,
  `Cslib.Circuits.Boolean.WeightedThreshold.exists_intThrDepthCAPP_of_majDepthSuccCAPP`:
  exact `+1`-depth white-box SAT and CAPP transfers from `MAJ^{d+1}` to `THR^d`.

## References

* [M. Goldmann, J. Håstad, A. A. Razborov, *Majority Gates vs. General Weighted Threshold
  Gates*][GoldmannHastadRazborov1992]
* [T. Hofmeister, *A Note on the Simulation of Exponential Threshold Weights*][Hofmeister1996]
-/

public section

namespace Cslib.Circuits.Boolean.WeightedThreshold

open Turing.MultiTapeTM Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity

/-! ### 1. `P`-uniform depth hierarchy -/

/-- `P`-uniform depth-`d` binary-encoded integer-weight threshold circuits (`P`-uniform `THR^d`). -/
@[expose] def PUniformIntThrDepth (d : ℕ) : Set (Language Bool) :=
  {L | ∃ C : ∀ n, Circuit IntThreshold.signature n 1,
    ComputableInPolyTime (fun n => (⟨n, C n⟩ : Σ n, Circuit IntThreshold.signature n 1))
      encUnary (encIntThresholdCircuit 1) ∧
    ∀ n, (C n).Computes IntThreshold.interpretation (single (L.slice n)) ∧ (C n).depth ≤ d}

/-- `P`-uniform depth-`d` unweighted `Threshold` circuits (`P`-uniform `MAJ^d`). -/
@[expose] def PUniformMajDepth (d : ℕ) : Set (Language Bool) :=
  {L | ∃ C : ∀ n, Circuit Threshold.signature n 1,
    ComputableInPolyTime (fun n => (⟨n, C n⟩ : Σ n, Circuit Threshold.signature n 1))
      encUnary (encThresholdCircuit 1) ∧
    ∀ n, (C n).Computes Threshold.interpretation (single (L.slice n)) ∧
      (C n).depthWith Threshold.thresholdCost ≤ d ∧ (C n).depth ≤ d + 1}

/-- `P`-uniform majority-depth-`d` circuits over `Unbounded.extSignature` (`majority`). -/
@[expose] def PUniformExtMajDepth (d : ℕ) : Set (Language Bool) :=
  {L | ∃ C : ∀ n, Circuit Unbounded.extSignature n 1,
    ComputableInPolyTime (fun n => (⟨n, C n⟩ : Σ n, Circuit Unbounded.extSignature n 1))
      encUnary (Unbounded.encExtCircuit 1) ∧
    ∀ n, (C n).Computes (Unbounded.extInterpretation majority) (single (L.slice n)) ∧
      (C n).depthWith majorityCost ≤ d ∧ (C n).depth ≤ 2 * (d + 1)}

/-- **`P`-uniform `IntThrDepth d ⊆ P`-uniform `MajDepth (d + 1)`**: executable single-prime
Hofmeister compilation upgrades non-uniform `THR^d ⊆ MAJ^{d+1}` to `P`-uniformity. -/
theorem PUniformIntThrDepth_subset_PUniformMajDepth_succ (d : ℕ) :
    PUniformIntThrDepth d ⊆ PUniformMajDepth (d + 1) := by
  rintro L ⟨C, hC_poly, hC_spec⟩
  refine ⟨fun n => (compileIntThrDepth d ⟨n, C n⟩).snd,
    (computableInPolyTime_compileIntThrDepth d).comp hC_poly, fun n => ?_⟩
  refine ⟨fun x => ?_, thresholdDepth_compileIntThrDepth_le d ⟨n, C n⟩,
    depth_compileIntThrDepth_le d ⟨n, C n⟩⟩
  exact (congrFun (eval_compileIntThrDepth ⟨n, C n⟩ (hC_spec n).2) x).trans ((hC_spec n).1 x)

/-- **`P`-uniform `IntThrDepth d ⊆ P`-uniform `ExtMajDepth (d + 1)`** on
`Unbounded.encExtCircuit 1`. -/
theorem PUniformIntThrDepth_subset_PUniformExtMajDepth_succ (d : ℕ) :
    PUniformIntThrDepth d ⊆ PUniformExtMajDepth (d + 1) := by
  rintro L ⟨C, hC_poly, hC_spec⟩
  refine ⟨fun n => (compileIntThrDepthMajority d ⟨n, C n⟩).snd,
    (computableInPolyTime_compileIntThrDepthMajority d).comp hC_poly, fun n => ?_⟩
  refine ⟨fun x => ?_, majorityDepth_compileIntThrDepthMajority_le d ⟨n, C n⟩,
    depth_compileIntThrDepthMajority_le d ⟨n, C n⟩⟩
  exact (congrFun (eval_compileIntThrDepthMajority ⟨n, C n⟩ (hC_spec n).2) x).trans
    ((hC_spec n).1 x)

/-! ### 2. Exact `+1`-depth white-box SAT and CAPP transfers -/

/-- Exact rational acceptance probability of a single-output circuit over `(σ, I)`. -/
@[expose] def circuitAcceptProb {σ : Signature} (I : Interpretation σ Bool)
    (c : Σ n, Circuit σ n 1) : ℚ :=
  (c.snd.satCount I : ℚ) / ((2 ^ c.fst : ℕ) : ℚ)

/-- Superpolynomial-savings exact SAT hypothesis for unweighted `MAJ^d` circuits
(`Unbounded.encExtCircuit 1` of `majorityCost`-depth `≤ d` and raw depth `≤ 2 * (d + 1)`). -/
@[expose] def HasSuperpolyMajDepthSATDecider (d : ℕ) : Prop :=
  ∀ a k : ℕ, ∃ (n₀ : ℕ)
    (decideSAT : (Σ n, Circuit Unbounded.extSignature n 1) → Bool)
    (T S : (Σ n, Circuit Unbounded.extSignature n 1) → ℕ),
    ComputableInOWithOutput decideSAT (Unbounded.encExtCircuit 1) encBool T S ∧
    (∀ c, n₀ ≤ c.fst → c.snd.depthWith majorityCost ≤ d → c.snd.depth ≤ 2 * (d + 1) →
      (Unbounded.encExtCircuit 1 c).length ≤ (c.fst + 1) ^ a →
      (decideSAT c = true ↔ c ∈ SignatureCircuitSAT (Unbounded.extInterpretation majority))) ∧
    ∃ M : ℕ, ∀ c, n₀ ≤ c.fst → c.snd.depthWith majorityCost ≤ d → c.snd.depth ≤ 2 * (d + 1) →
      (Unbounded.encExtCircuit 1 c).length ≤ (c.fst + 1) ^ a →
      T c ≤ M * (2 ^ c.fst / (c.fst + 1) ^ k) + M

/-- Superpolynomial-savings exact SAT hypothesis for binary-encoded depth-`d` `IntThreshold`
circuits (`encIntThresholdCircuit 1`). -/
@[expose] def HasSuperpolyIntThrDepthSATDecider (d : ℕ) : Prop :=
  ∀ a k : ℕ, ∃ (n₀ : ℕ)
    (decideSAT : (Σ n, Circuit IntThreshold.signature n 1) → Bool)
    (T S : (Σ n, Circuit IntThreshold.signature n 1) → ℕ),
    ComputableInOWithOutput decideSAT (encIntThresholdCircuit 1) encBool T S ∧
    (∀ c, n₀ ≤ c.fst → c.snd.depth ≤ d →
      (encIntThresholdCircuit 1 c).length ≤ (c.fst + 1) ^ a →
      (decideSAT c = true ↔ c ∈ SignatureCircuitSAT IntThreshold.interpretation)) ∧
    ∃ M : ℕ, ∀ c, n₀ ≤ c.fst → c.snd.depth ≤ d →
      (encIntThresholdCircuit 1 c).length ≤ (c.fst + 1) ^ a →
      T c ≤ M * (2 ^ c.fst / (c.fst + 1) ^ k) + M

private theorem exists_poly_le_two_pow_div (C r k : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, C * (n + 1) ^ r ≤ 2 ^ n / (n + 1) ^ k := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (Nat.eventually_mul_add_one_pow_le_pow C (r + k) one_lt_two)
  refine ⟨N, fun n hn => (Nat.le_div_iff_mul_le (Nat.pow_pos (Nat.succ_pos n))).mpr ?_⟩
  rw [mul_assoc, ← pow_add]
  exact hN n hn

private theorem poly_bound_of_enc_pow {c e a : ℕ} :
    ∃ (n₁ a' : ℕ), ∀ n ≥ n₁, ∀ L ≤ (n + 1) ^ a, c * (L + 1) ^ e ≤ (n + 1) ^ a' := by
  refine ⟨max 1 c, e * (a + 1) + 1, fun n hn L hL => ?_⟩
  have hL1 : L + 1 ≤ (n + 1) ^ (a + 1) := by
    have hpos : 1 ≤ (n + 1) ^ a := Nat.one_le_pow a _ (Nat.succ_pos n)
    calc L + 1 ≤ 2 * (n + 1) ^ a := by omega
      _ ≤ (n + 1) * (n + 1) ^ a := Nat.mul_le_mul_right _ (by omega)
      _ = (n + 1) ^ (a + 1) := (pow_succ' _ _).symm
  calc c * (L + 1) ^ e
      ≤ (n + 1) * ((n + 1) ^ (a + 1)) ^ e :=
        Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left hL1 e)
    _ = (n + 1) ^ (e * (a + 1) + 1) := by rw [← pow_mul, mul_comm (a + 1) e, ← pow_succ']

/-- Pull back a superpolynomial-savings algorithm across any size-preserving polynomial-time
reduction `f`. -/
theorem lift_superpoly_savings_via_polytime
    {α β γ : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool} {encG : γ ↪ List Bool}
    {sizeA : α → ℕ} {sizeB : β → ℕ} {P : α → Prop} {Q : β → Prop}
    {SpecA : α → γ → Prop} {SpecB : β → γ → Prop} {f : α → β}
    (hf : ComputableInPolyTime f encA encB) (hsz : ∀ x, sizeB (f x) = sizeA x)
    (hPQ : ∀ x, P x → Q (f x)) (hSpec : ∀ x y, P x → SpecB (f x) y → SpecA x y)
    (hTarget : ∀ a' k : ℕ, ∃ (n₀ : ℕ) (alg : β → γ) (T S : β → ℕ),
      ComputableInOWithOutput alg encB encG T S ∧
      (∀ b, n₀ ≤ sizeB b → Q b → (encB b).length ≤ (sizeB b + 1) ^ a' → SpecB b (alg b)) ∧
      ∃ M : ℕ, ∀ b, n₀ ≤ sizeB b → Q b → (encB b).length ≤ (sizeB b + 1) ^ a' →
        T b ≤ M * (2 ^ sizeB b / (sizeB b + 1) ^ k) + M) :
    ∀ a k : ℕ, ∃ (n₀ : ℕ) (alg : α → γ) (T S : α → ℕ),
      ComputableInOWithOutput alg encA encG T S ∧
      (∀ x, n₀ ≤ sizeA x → P x → (encA x).length ≤ (sizeA x + 1) ^ a → SpecA x (alg x)) ∧
      ∃ M : ℕ, ∀ x, n₀ ≤ sizeA x → P x → (encA x).length ≤ (sizeA x + 1) ^ a →
        T x ≤ M * (2 ^ sizeA x / (sizeA x + 1) ^ k) + M := by
  intro a k
  obtain ⟨T_c, S_c, hTc_poly, _, hcompO⟩ := hf.exists_computableInO
  obtain ⟨cL, eL, hlen⟩ := hf.polyBounded_length.exists_le
  obtain ⟨cT, eT, hTc⟩ := hTc_poly.exists_le
  obtain ⟨n₁, a', ha'⟩ := poly_bound_of_enc_pow (c := cL) (e := eL) (a := a)
  obtain ⟨n₂, rT, hrT⟩ := poly_bound_of_enc_pow (c := cT) (e := eT) (a := a)
  obtain ⟨n₃, hdom⟩ := exists_poly_le_two_pow_div 1 rT k
  obtain ⟨n₀, algB, T_b, S_b, hBO, hBSpec, M_b, hTb⟩ := hTarget a' k
  refine ⟨max n₀ (max n₁ (max n₂ n₃)), algB ∘ f,
    fun x => T_c x + T_b (f x), fun x => S_c x + S_b (f x),
    hBO.comp hcompO, ?_, M_b + 1, ?_⟩
  · intro x hn hP hlen_x
    have hlen_out : (encB (f x)).length ≤ (sizeB (f x) + 1) ^ a' := by
      rw [hsz x]
      exact (hlen x).trans (ha' (sizeA x) (by omega) _ hlen_x)
    exact hSpec x (algB (f x)) hP
      (hBSpec (f x) (by rw [hsz x]; omega) (hPQ x hP) hlen_out)
  · intro x hn hP hlen_x
    have hlen_out : (encB (f x)).length ≤ (sizeB (f x) + 1) ^ a' := by
      rw [hsz x]
      exact (hlen x).trans (ha' (sizeA x) (by omega) _ hlen_x)
    have hT1 : T_c x ≤ 2 ^ sizeA x / (sizeA x + 1) ^ k :=
      ((hTc x).trans (hrT (sizeA x) (by omega) _ hlen_x)).trans
        (by simpa using hdom (sizeA x) (by omega))
    have hT2 := hTb (f x) (by rw [hsz x]; omega) (hPQ x hP) hlen_out
    rw [hsz x] at hT2
    calc T_c x + T_b (f x)
        ≤ 2 ^ sizeA x / (sizeA x + 1) ^ k + (M_b * (2 ^ sizeA x / (sizeA x + 1) ^ k) + M_b) :=
          Nat.add_le_add hT1 hT2
      _ ≤ (M_b + 1) * (2 ^ sizeA x / (sizeA x + 1) ^ k) + (M_b + 1) := by
          rw [Nat.add_mul, one_mul]
          omega

/-- **Exact `+1`-depth white-box SAT reduction (`IntThreshold^d ≤_poly MAJ^{d+1}`):**
superpolynomial-savings SAT on unweighted `MAJ^{d+1}` circuits yields superpolynomial-savings SAT
on arbitrary binary-encoded depth-`d` integer-weight threshold circuits. -/
theorem exists_intThrDepthSAT_of_majDepthSuccSAT (d : ℕ)
    (hMaj : HasSuperpolyMajDepthSATDecider (d + 1)) :
    HasSuperpolyIntThrDepthSATDecider d :=
  lift_superpoly_savings_via_polytime
    (sizeA := Sigma.fst) (sizeB := Sigma.fst)
    (P := fun c => c.snd.depth ≤ d)
    (Q := fun b => b.snd.depthWith majorityCost ≤ d + 1 ∧ b.snd.depth ≤ 2 * (d + 1 + 1))
    (SpecA := fun c res => res = true ↔ c ∈ SignatureCircuitSAT IntThreshold.interpretation)
    (SpecB := fun b res =>
      res = true ↔ b ∈ SignatureCircuitSAT (Unbounded.extInterpretation majority))
    (computableInPolyTime_compileIntThrDepthMajority d) (fun _ => rfl)
    (fun c _ => ⟨majorityDepth_compileIntThrDepthMajority_le d c,
      depth_compileIntThrDepthMajority_le d c⟩)
    (fun ⟨n, C⟩ res hd hsat => by
      simp only [hsat, mem_SignatureCircuitSAT]
      have heval := eval_compileIntThrDepthMajority ⟨n, C⟩ hd
      exact ⟨fun ⟨x, hx⟩ => ⟨x, (congrFun (congrFun heval x) 0).symm.trans hx⟩,
        fun ⟨x, hx⟩ => ⟨x, (congrFun (congrFun heval x) 0).trans hx⟩⟩)
    (fun a' k => by
      obtain ⟨n₀, dec, T, S, hO, hSp, M, hT⟩ := hMaj a' k
      exact ⟨n₀, dec, T, S, hO, fun b hn hQ hl => hSp b hn hQ.1 hQ.2 hl,
        M, fun b hn hQ hl => hT b hn hQ.1 hQ.2 hl⟩)

/-- Superpolynomial-savings deterministic white-box CAPP hypothesis for unweighted `MAJ^d`
circuits with additive error `ε n`. -/
@[expose] def HasMajDepthCAPP (d : ℕ) (ε : ℕ → ℚ) : Prop :=
  ∀ a k : ℕ, ∃ (n₀ : ℕ)
    (approxCAPP : (Σ n, Circuit Unbounded.extSignature n 1) → ℚ)
    (T S : (Σ n, Circuit Unbounded.extSignature n 1) → ℕ),
    ComputableInOWithOutput approxCAPP (Unbounded.encExtCircuit 1) encRat T S ∧
    (∀ c, n₀ ≤ c.fst → c.snd.depthWith majorityCost ≤ d → c.snd.depth ≤ 2 * (d + 1) →
      (Unbounded.encExtCircuit 1 c).length ≤ (c.fst + 1) ^ a →
      |approxCAPP c - circuitAcceptProb (Unbounded.extInterpretation majority) c| ≤ ε c.fst) ∧
    ∃ M : ℕ, ∀ c, n₀ ≤ c.fst → c.snd.depthWith majorityCost ≤ d → c.snd.depth ≤ 2 * (d + 1) →
      (Unbounded.encExtCircuit 1 c).length ≤ (c.fst + 1) ^ a →
      T c ≤ M * (2 ^ c.fst / (c.fst + 1) ^ k) + M

/-- Superpolynomial-savings deterministic white-box CAPP hypothesis for binary-encoded depth-`d`
`IntThreshold` circuits with additive error `ε n`. -/
@[expose] def HasIntThrDepthCAPP (d : ℕ) (ε : ℕ → ℚ) : Prop :=
  ∀ a k : ℕ, ∃ (n₀ : ℕ)
    (approxCAPP : (Σ n, Circuit IntThreshold.signature n 1) → ℚ)
    (T S : (Σ n, Circuit IntThreshold.signature n 1) → ℕ),
    ComputableInOWithOutput approxCAPP (encIntThresholdCircuit 1) encRat T S ∧
    (∀ c, n₀ ≤ c.fst → c.snd.depth ≤ d →
      (encIntThresholdCircuit 1 c).length ≤ (c.fst + 1) ^ a →
      |approxCAPP c - circuitAcceptProb IntThreshold.interpretation c| ≤ ε c.fst) ∧
    ∃ M : ℕ, ∀ c, n₀ ≤ c.fst → c.snd.depth ≤ d →
      (encIntThresholdCircuit 1 c).length ≤ (c.fst + 1) ^ a →
      T c ≤ M * (2 ^ c.fst / (c.fst + 1) ^ k) + M

/-- **Exact `+1`-depth white-box CAPP reduction (`IntThreshold^d ≤_poly MAJ^{d+1}`):**
deterministic white-box CAPP on unweighted `MAJ^{d+1}` circuits yields deterministic white-box CAPP
with identical additive error `ε` on arbitrary binary-encoded depth-`d` integer-weight threshold
circuits. -/
theorem exists_intThrDepthCAPP_of_majDepthSuccCAPP (d : ℕ) (ε : ℕ → ℚ)
    (hMaj : HasMajDepthCAPP (d + 1) ε) :
    HasIntThrDepthCAPP d ε :=
  lift_superpoly_savings_via_polytime
    (sizeA := Sigma.fst) (sizeB := Sigma.fst)
    (P := fun c => c.snd.depth ≤ d)
    (Q := fun b => b.snd.depthWith majorityCost ≤ d + 1 ∧ b.snd.depth ≤ 2 * (d + 1 + 1))
    (SpecA := fun c res => |res - circuitAcceptProb IntThreshold.interpretation c| ≤ ε c.fst)
    (SpecB := fun b res =>
      |res - circuitAcceptProb (Unbounded.extInterpretation majority) b| ≤ ε b.fst)
    (computableInPolyTime_compileIntThrDepthMajority d) (fun _ => rfl)
    (fun c _ => ⟨majorityDepth_compileIntThrDepthMajority_le d c,
      depth_compileIntThrDepthMajority_le d c⟩)
    (fun ⟨n, C⟩ res hd hacc => by
      have hprob :
          circuitAcceptProb (Unbounded.extInterpretation majority)
              (compileIntThrDepthMajority d ⟨n, C⟩) =
            circuitAcceptProb IntThreshold.interpretation ⟨n, C⟩ := by
        unfold circuitAcceptProb Circuit.satCount
        have heval := eval_compileIntThrDepthMajority ⟨n, C⟩ hd
        dsimp only [compileIntThrDepthMajority, thresholdToMajoritySigma,
          compileIntThrDepth] at heval ⊢
        congr 2
        exact congrArg Finset.card (Finset.filter_congr fun x _ =>
          Iff.of_eq (congrArg (· = true) (congrFun (congrFun heval x) 0)))
      rw [hprob] at hacc
      exact hacc)
    (fun a' k => by
      obtain ⟨n₀, approx, T, S, hO, hSp, M, hT⟩ := hMaj a' k
      exact ⟨n₀, approx, T, S, hO, fun b hn hQ hl => hSp b hn hQ.1 hQ.2 hl,
        M, fun b hn hQ hl => hT b hn hQ.1 hQ.2 hl⟩)

/-! ### 3. Inline boundary and non-vacuity witnesses -/

section NonVacuityAndBoundaryWitnesses

-- Boundary checks for `compileIntThrDepth` (`k = 0`, `B = 0`, exact tie `sum = bias` vs
-- `sum > bias`, and 4-bit exponential-weight binary comparison) and `encThresholdOp` /
-- `encIntThresholdOp` distinctness.
private example :
    let nullTrue : Σ n, Circuit IntThreshold.signature n 1 :=
      ⟨0, Circuit.oneGate (σ := IntThreshold.signature) ⟨0, Fin.elim0, -1⟩ Fin.elim0⟩
    let nullFalse : Σ n, Circuit IntThreshold.signature n 1 :=
      ⟨0, Circuit.oneGate (σ := IntThreshold.signature) ⟨0, Fin.elim0, 0⟩ Fin.elim0⟩
    let zeroWt : Σ n, Circuit IntThreshold.signature n 1 :=
      ⟨2, Circuit.oneGate (σ := IntThreshold.signature) ⟨2, fun _ => 0, 0⟩ id⟩
    let tieOp : IntThreshold.Op := ⟨2, fun i => if i.val = 0 then 3 else -2, 1⟩
    let tieCirc : Σ n, Circuit IntThreshold.signature n 1 :=
      ⟨2, Circuit.oneGate (σ := IntThreshold.signature) tieOp id⟩
    let cmp4Op : IntThreshold.Op :=
      ⟨8, fun i => if i.val < 4 then (2 : ℤ) ^ i.val else -((2 : ℤ) ^ (i.val - 4)), 0⟩
    let cmp4Circ : Σ n, Circuit IntThreshold.signature n 1 :=
      ⟨8, Circuit.oneGate (σ := IntThreshold.signature) cmp4Op id⟩
    (compileIntThrDepth 1 nullTrue).snd.eval Threshold.interpretation Fin.elim0 0 = true ∧
    (compileIntThrDepth 1 nullFalse).snd.eval Threshold.interpretation Fin.elim0 0 = false ∧
    (compileIntThrDepth 1 zeroWt).snd.eval Threshold.interpretation (fun _ => true) 0 = false ∧
    (compileIntThrDepth 1 tieCirc).snd.eval Threshold.interpretation (fun _ => true) 0 = false ∧
    (compileIntThrDepth 1 tieCirc).snd.eval Threshold.interpretation (fun i => i.val = 0) 0 =
      true ∧
    (compileIntThrDepth 1 cmp4Circ).snd.eval Threshold.interpretation
        (fun i => i.val = 3 || (4 ≤ i.val && i.val < 7)) 0 = true ∧
    (compileIntThrDepth 1 cmp4Circ).snd.eval Threshold.interpretation
        (fun i => i.val < 3 || i.val = 7) 0 = false ∧
    encThresholdOp .not ≠ encThresholdOp (.threshold 0 0) ∧
    encIntThresholdOp ⟨0, Fin.elim0, -1⟩ ≠ encIntThresholdOp ⟨0, Fin.elim0, 0⟩ := by
  dsimp only
  have h1 := congrFun (congrFun (eval_compileIntThrDepth (d := 1)
    ⟨0, Circuit.oneGate (σ := IntThreshold.signature) ⟨0, Fin.elim0, -1⟩ Fin.elim0⟩
    (by decide)) Fin.elim0) 0
  have h2 := congrFun (congrFun (eval_compileIntThrDepth (d := 1)
    ⟨0, Circuit.oneGate (σ := IntThreshold.signature) ⟨0, Fin.elim0, 0⟩ Fin.elim0⟩
    (by decide)) Fin.elim0) 0
  have h3 := congrFun (congrFun (eval_compileIntThrDepth (d := 1)
    ⟨2, Circuit.oneGate (σ := IntThreshold.signature) ⟨2, fun _ => 0, 0⟩ id⟩
    (by decide)) (fun _ => true)) 0
  have h4 := congrFun (congrFun (eval_compileIntThrDepth (d := 1)
    ⟨2, Circuit.oneGate (σ := IntThreshold.signature)
      ⟨2, fun i => if i.val = 0 then 3 else -2, 1⟩ id⟩
    (by decide)) (fun _ => true)) 0
  have h5 := congrFun (congrFun (eval_compileIntThrDepth (d := 1)
    ⟨2, Circuit.oneGate (σ := IntThreshold.signature)
      ⟨2, fun i => if i.val = 0 then 3 else -2, 1⟩ id⟩
    (by decide)) (fun i => i.val = 0)) 0
  have h6 := congrFun (congrFun (eval_compileIntThrDepth (d := 1)
    ⟨8, Circuit.oneGate (σ := IntThreshold.signature)
      ⟨8, fun i => if i.val < 4 then (2 : ℤ) ^ i.val else -((2 : ℤ) ^ (i.val - 4)), 0⟩ id⟩
    (by decide)) (fun i => i.val = 3 || (4 ≤ i.val && i.val < 7))) 0
  have h7 := congrFun (congrFun (eval_compileIntThrDepth (d := 1)
    ⟨8, Circuit.oneGate (σ := IntThreshold.signature)
      ⟨8, fun i => if i.val < 4 then (2 : ℤ) ^ i.val else -((2 : ℤ) ^ (i.val - 4)), 0⟩ id⟩
    (by decide)) (fun i => i.val < 3 || i.val = 7)) 0
  refine ⟨by rw [h1]; decide, by rw [h2]; decide, by rw [h3]; decide, by rw [h4]; decide,
    by rw [h5]; decide, by rw [h6]; decide, by rw [h7]; decide, ?_, ?_⟩
  · intro heq
    cases encThresholdOp.injective heq
  · intro heq
    have := congrArg IntThreshold.Op.bias (encIntThresholdOp.injective heq)
    dsimp only at this
    omega

-- Depth-2 `THR ∘ THR` with negative weights at layer 2 compiled to `MAJ^3` (both `true` and
-- `false` inputs, plus depth bounds) and tight `signed_perturbation_threshold_iff` boundary check
-- at `t = 2 * W * E + 1 = 9`.
private example :
    let g0 : Circuit IntThreshold.signature 2 1 :=
      Circuit.oneGate (σ := IntThreshold.signature)
        ⟨2, fun i => if i.val = 0 then 3 else -2, 1⟩ id
    let g1 : Circuit IntThreshold.signature 2 1 :=
      Circuit.oneGate (σ := IntThreshold.signature) ⟨2, fun _ => 2, 2⟩ id
    let top : Circuit IntThreshold.signature 2 1 :=
      Circuit.oneGate (σ := IntThreshold.signature)
        ⟨2, fun i => if i.val = 0 then 2 else -3, 1⟩ id
    let negL2 : Σ n, Circuit IntThreshold.signature n 1 := ⟨2, top.comp (g0.append g1)⟩
    (compileIntThrDepthMajority 2 negL2).snd.eval
      (Unbounded.extInterpretation majority) (fun i => i.val = 0) 0 = true ∧
    (compileIntThrDepthMajority 2 negL2).snd.eval
      (Unbounded.extInterpretation majority) (fun _ => true) 0 = false ∧
    (compileIntThrDepthMajority 2 negL2).snd.depthWith majorityCost ≤ 3 ∧
    (compileIntThrDepth 2 negL2).snd.depthWith Threshold.thresholdCost ≤ 3 ∧
    (compileIntThrDepth 2 negL2).snd.depth ≤ 4 ∧
    (((9 : ℤ) * 2 - (2 : ℤ) * 2 ≤
        ∑ i : Fin 2, (if i.val = 0 then (2 : ℤ) else -3) * (if i.val = 0 then (11 : ℤ) else 0)) ↔
      (2 ≤ ∑ i : Fin 2,
        (if i.val = 0 then (2 : ℤ) else -3) * ((decide (i.val = 0)).toNat : ℤ))) := by
  dsimp only
  set g0 : Circuit IntThreshold.signature 2 1 :=
    Circuit.oneGate (σ := IntThreshold.signature) ⟨2, fun i => if i.val = 0 then 3 else -2, 1⟩ id
  set g1 : Circuit IntThreshold.signature 2 1 :=
    Circuit.oneGate (σ := IntThreshold.signature) ⟨2, fun _ => 2, 2⟩ id
  set top : Circuit IntThreshold.signature 2 1 :=
    Circuit.oneGate (σ := IntThreshold.signature) ⟨2, fun i => if i.val = 0 then 2 else -3, 1⟩ id
  set negL2 : Σ n, Circuit IntThreshold.signature n 1 := ⟨2, top.comp (g0.append g1)⟩
  have hdep : negL2.snd.depth ≤ 2 := by
    have h1 := Circuit.depth_comp_le top (g0.append g1)
    have h2 := Circuit.depth_append_le g0 g1
    have hd0 : top.depth = 1 := Circuit.depth_oneGate _ _
    have hd1 : g0.depth = 1 := Circuit.depth_oneGate _ _
    have hd2 : g1.depth = 1 := Circuit.depth_oneGate _ _
    dsimp only [negL2]
    omega
  have he1 := congrFun (congrFun (eval_compileIntThrDepthMajority (d := 2) negL2 hdep)
    (fun i => i.val = 0)) 0
  have he2 := congrFun (congrFun (eval_compileIntThrDepthMajority (d := 2) negL2 hdep)
    (fun _ => true)) 0
  refine ⟨by rw [he1]; decide, by rw [he2]; decide,
    majorityDepth_compileIntThrDepthMajority_le 2 negL2,
    thresholdDepth_compileIntThrDepth_le 2 negL2,
    depth_compileIntThrDepth_le 2 negL2, ?_⟩
  exact signed_perturbation_threshold_iff (k := 2) (t := 9) (W := 2) (E := 2)
    (α := fun i => if i.val = 0 then 2 else -3) (θ := 2)
    (y := fun i => decide (i.val = 0)) (z := fun i => if i.val = 0 then 11 else 0)
    (perturbed := fun i => decide (i.val = 0)) (by decide) (by decide)
    (fun i => by fin_cases i <;> decide)

-- Non-vacuity witness for all three new admitted uniform circuit classes (`PUniformIntThrDepth`,
-- `PUniformMajDepth`, `PUniformExtMajDepth`): the input-reading language `OR_n = {w | true ∈ w}`
-- (containing `[false, true]` and excluding `[]`) lies in `PUniformIntThrDepth 1`, hence in
-- `PUniformMajDepth 2` and `PUniformExtMajDepth 2`.
private example :
    let nonEmptyOr : Language Bool := {w | true ∈ w}
    [false, true] ∈ nonEmptyOr ∧ [] ∉ nonEmptyOr ∧
    nonEmptyOr ∈ PUniformIntThrDepth 1 ∧
    nonEmptyOr ∈ PUniformMajDepth 2 ∧
    nonEmptyOr ∈ PUniformExtMajDepth 2 := by
  dsimp only
  let nonEmptyOr : Language Bool := {w | true ∈ w}
  let orExt (n : ℕ) : Circuit Unbounded.extSignature n 1 :=
    Circuit.oneGate (σ := Unbounded.extSignature) (.ac (.or n)) id
  have hcode_or (n : ℕ) : (orExt n).code = ([(.ac (.or n), List.range n)], [n]) := by
    apply Prod.ext
    · change Program.code (σ := Unbounded.extSignature)
        (Program.empty.gate ⟨Unbounded.ExtOp.ac (.or n), fun a => Wire.input a⟩) = _
      rw [Program.code_gate, Program.code_empty, List.nil_append]
      congr 1
      refine Prod.ext rfl (List.ext_getElem (by simp [Line.code]) fun i _ _ => by
        simp [Line.code, Wire.toNat_input])
    · change List.ofFn (fun _ : Fin 1 => (Wire.gate (0 : Fin 1) : Wire n 1).toNat) = [n]
      rw [List.ofFn_succ, List.ofFn_zero]
      simp [Wire.toNat]
  have hcpt_or : ComputableInPolyTime
      (fun n : ℕ => (⟨n, orExt n⟩ : Σ n, Circuit Unbounded.extSignature n 1))
      encUnary (Unbounded.encExtCircuit 1) := by
    open ComputableInPolyTime in
    have hrange : ComputableInPolyTime List.range encUnary (encList encNat) :=
      ((map unary_to_binary).comp range).of_enc_eq fun n => by simp
    have hgate : ComputableInPolyTime (fun n : ℕ => (Unbounded.ExtOp.ac (.or n), List.range n))
        encUnary (Circuit.encGate Unbounded.encExtOp) :=
      Unbounded.computableInPolyTime_extOr.prod hrange
    have hcode : ComputableInPolyTime
        (fun n : ℕ => (n, ([((Unbounded.ExtOp.ac (.or n)), List.range n)], [n])))
        encUnary (encProd encUnary (Circuit.encCode Unbounded.encExtOp)) :=
      id'.prod ((cons' hgate (const [])).prod (cons' unary_to_binary (const [])))
    exact hcode.of_enc_eq fun n => by
      rw [Unbounded.encExtCircuit, Circuit.encCircuit_apply, hcode_or]
  have hmem : nonEmptyOr ∈ PUniformIntThrDepth 1 := by
    refine ⟨fun n => extToIntThresholdCircuit (orExt n),
      computableInPolyTime_extToIntThresholdSigma.comp hcpt_or, fun n => ⟨fun x => ?_, ?_⟩⟩
    · funext o
      rw [Subsingleton.elim o 0,
        congrFun (congrFun (eval_extToIntThresholdCircuit (orExt n)) x) 0]
      dsimp only [orExt]
      rw [Circuit.eval_oneGate]
      change decide (∃ i : Fin n, x i = true) = single (nonEmptyOr.slice n) x 0
      rw [single_apply, Bool.eq_iff_iff, decide_eq_true_eq, Language.slice_eq_true_iff]
      change (∃ i : Fin n, x i = true) ↔ true ∈ List.ofFn x
      rw [List.mem_ofFn]
    · rw [depth_extToIntThresholdCircuit]
      simp [orExt]
  exact ⟨by change true ∈ [false, true]; decide, by change ¬ (true ∈ ([] : List Bool)); decide,
    hmem, PUniformIntThrDepth_subset_PUniformMajDepth_succ 1 hmem,
    PUniformIntThrDepth_subset_PUniformExtMajDepth_succ 1 hmem⟩

private theorem polyTime_le_superpoly_div {σ : Signature} {encIn : (Σ n, Circuit σ n 1) ↪ List Bool}
    {T : (Σ n, Circuit σ n 1) → ℕ} (hT_poly : PolyBounded (fun c => (encIn c).length) T) (a k : ℕ) :
    ∃ n₀, ∀ c : Σ n, Circuit σ n 1, n₀ ≤ c.fst → (encIn c).length ≤ (c.fst + 1) ^ a →
      T c ≤ 1 * (2 ^ c.fst / (c.fst + 1) ^ k) + 1 := by
  obtain ⟨cT, eT, hTc⟩ := hT_poly.exists_le
  obtain ⟨N, hN⟩ := exists_poly_le_two_pow_div cT (eT * (a + 1)) k
  refine ⟨max 1 N, fun c hn hlen => ?_⟩
  have hL1 : (encIn c).length + 1 ≤ (c.fst + 1) ^ (a + 1) := by
    have hpos : 1 ≤ (c.fst + 1) ^ a := Nat.one_le_pow a _ (Nat.succ_pos c.fst)
    calc (encIn c).length + 1 ≤ 2 * (c.fst + 1) ^ a := by omega
      _ ≤ (c.fst + 1) * (c.fst + 1) ^ a := Nat.mul_le_mul_right _ (by omega)
      _ = (c.fst + 1) ^ (a + 1) := (pow_succ' _ _).symm
  have hstep : T c ≤ cT * (c.fst + 1) ^ (eT * (a + 1)) :=
    (hTc c).trans <| (Nat.mul_le_mul_left cT (Nat.pow_le_pow_left hL1 eT)).trans_eq
      (by rw [← pow_mul, mul_comm (a + 1) eT])
  rw [one_mul]
  exact (hstep.trans (hN c.fst (le_trans (le_max_right 1 N) hn))).trans (Nat.le_succ _)

private theorem outputs_eq_input_of_depth_zero {σ : Signature} {n : ℕ}
    (C : Circuit σ n 1) (hd : C.depth ≤ 0) : ∃ i : Fin n, C.outputs 0 = .input i := by
  cases hout : C.outputs 0 with
  | input i => exact ⟨i, rfl⟩
  | gate g =>
    have hpos : ∀ {m : ℕ} (p : Program σ n m) (j : Fin m), 0 < p.wireDepthsWith 1 (.gate j) := by
      intro m p
      induction p with
      | empty => intro j; exact Fin.elim0 j
      | gate p line ih =>
        refine Fin.lastCases ?_ fun k =>
          Program.wireDepthsWith_gate_castSucc 1 p line (.gate k) ▸ ih k
        rw [Program.wireDepthsWith_gateWire, Program.depthsWith_gate_last]
        exact Nat.lt_of_lt_of_le Nat.zero_lt_one (line.cost_le_depthWith 1 _)
    have hle := (C.wireDepthsWith_outputs_le_depthWith 1 0).trans_eq C.depthWith_one
    have := hpos C.program g
    rw [hout] at hle
    omega

private theorem circuitAcceptProb_eq_half_of_proj {σ : Signature} {I : Interpretation σ Bool}
    {n : ℕ} {C : Circuit σ n 1} {i : Fin n} {b : Bool}
    (h : ∀ x : BitString n, C.eval I x 0 = true ↔ x i = b) :
    circuitAcceptProb I ⟨n, C⟩ = 1 / 2 := by
  unfold circuitAcceptProb Circuit.satCount
  have hfilt : (Finset.univ.filter fun x : BitString n => C.eval I x 0 = true) =
      Finset.univ.filter fun x : BitString n => x i = b :=
    Finset.filter_congr fun x _ => h x
  rw [hfilt]
  let S := Finset.univ.filter fun x : BitString n => x i = b
  let T := Finset.univ.filter fun x : BitString n => x i = !b
  have hcardST : S.card = T.card := by
    refine Finset.card_bij (fun x _ => Function.update x i (!x i)) ?_ ?_ ?_
    · intro x hx
      simp only [S, T, Finset.mem_filter, Finset.mem_univ, true_and, Function.update_self] at hx ⊢
      rw [hx]
    · intro x₁ _ x₂ _ hEq
      funext j
      by_cases hj : j = i
      · subst hj
        have := congrFun hEq j
        simp only [Function.update_self, Bool.not_inj_iff] at this
        exact this
      · simpa only [Function.update_of_ne hj] using congrFun hEq j
    · intro y hy
      refine ⟨Function.update y i (!y i), ?_, ?_⟩
      · simp only [S, T, Finset.mem_filter, Finset.mem_univ, true_and, Function.update_self] at hy ⊢
        rw [hy, Bool.not_not]
      · funext j
        by_cases hj : j = i
        · subst hj
          simp [Function.update_self]
        · simp [Function.update_of_ne hj]
  have hsum : S.card + T.card = 2 ^ n := by
    have hdisj : Disjoint S T := Finset.disjoint_filter.mpr fun x _ h1 h2 => by
      rw [h1] at h2
      cases b <;> cases h2
    rw [← Finset.card_union_of_disjoint hdisj]
    have hunion : S ∪ T = Finset.univ := by
      ext x
      simp only [S, T, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      cases x i <;> cases b <;> simp
    rw [hunion, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have h2 : (2 : ℚ) * (S.card : ℚ) = ((2 ^ n : ℕ) : ℚ) := by
    exact_mod_cast (by omega : 2 * S.card = 2 ^ n)
  have hpos : ((2 ^ n : ℕ) : ℚ) ≠ 0 := by positivity
  field_simp [hpos]
  linarith

-- Non-vacuity witnesses for `circuitAcceptProb` (strictly interior value `1 / 4`),
-- `HasSuperpolyIntThrDepthSATDecider 0`, and exact (`ε = 0`) `HasIntThrDepthCAPP 0 (fun _ => 0)`.
private example :
    circuitAcceptProb IntThreshold.interpretation
      ⟨2, Circuit.oneGate (σ := IntThreshold.signature)
        ⟨2, fun i => if i.val = 0 then 3 else -2, 1⟩ id⟩ = 1 / 4 ∧
    HasSuperpolyIntThrDepthSATDecider 0 ∧
    HasIntThrDepthCAPP 0 (fun _ => 0) := by
  have hprob : circuitAcceptProb IntThreshold.interpretation
      ⟨2, Circuit.oneGate (σ := IntThreshold.signature)
        ⟨2, fun i => if i.val = 0 then 3 else -2, 1⟩ id⟩ = 1 / 4 := by
    unfold circuitAcceptProb Circuit.satCount
    rw [show (Finset.univ.filter fun x : BitString 2 =>
        (Circuit.oneGate (σ := IntThreshold.signature)
          ⟨2, fun i => if i.val = 0 then 3 else -2, 1⟩ id).eval
          IntThreshold.interpretation x 0 = true).card = 1 by decide]
    norm_num
  have hsat0 : HasSuperpolyIntThrDepthSATDecider 0 := fun a k => by
    obtain ⟨T, S, hT_poly, -, hO⟩ := (ComputableInPolyTime.const
      (encIn := encIntThresholdCircuit 1) (encOut := encBool) true).exists_computableInO
    obtain ⟨n₀, hdom⟩ := polyTime_le_superpoly_div hT_poly a k
    refine ⟨n₀, fun _ => true, T, S, hO, fun ⟨n, C⟩ _ hdep _ => ?_, 1,
      fun c hn _ hlen => hdom c hn hlen⟩
    obtain ⟨i, hi⟩ := outputs_eq_input_of_depth_zero C hdep
    simp only [true_iff, mem_SignatureCircuitSAT]
    refine ⟨fun _ => true, ?_⟩
    change Wire.elim (fun _ => true) (C.program.eval IntThreshold.interpretation _) (C.outputs 0) =
      true
    rw [hi]
    rfl
  have hcapp0 : HasIntThrDepthCAPP 0 (fun _ => 0) := fun a k => by
    obtain ⟨T, S, hT_poly, -, hO⟩ := (ComputableInPolyTime.const
      (encIn := encIntThresholdCircuit 1) (encOut := encRat) (1 / 2 : ℚ)).exists_computableInO
    obtain ⟨n₀, hdom⟩ := polyTime_le_superpoly_div hT_poly a k
    refine ⟨n₀, fun _ => (1 / 2 : ℚ), T, S, hO, fun ⟨n, C⟩ _ hdep _ => ?_, 1,
      fun c hn _ hlen => hdom c hn hlen⟩
    obtain ⟨i, hi⟩ := outputs_eq_input_of_depth_zero C hdep
    have hp : circuitAcceptProb IntThreshold.interpretation ⟨n, C⟩ = 1 / 2 :=
      circuitAcceptProb_eq_half_of_proj (i := i) (b := true) fun x => by
        change Wire.elim x (C.program.eval IntThreshold.interpretation x) (C.outputs 0) = true ↔ _
        rw [hi]
        rfl
    rw [hp, sub_self, abs_zero]
  exact ⟨hprob, hsat0, hcapp0⟩

/-- Single step of the zero-`majorityCost` evaluator (negates on `.not`, emits `1` on `and 0`
and `0` on `or 0`). -/
private def zeroMajStep (p : List Bool × (Unbounded.ExtOp × List ℕ)) : List Bool :=
  let opNum := p.2.1.toNat
  p.1 ++ [if opNum = 0 then !(p.1.getD (p.2.2.getD 0 0) false) else decide (opNum = 1)]

private theorem zeroMaj_prog_spec {n g : ℕ} (p : Program Unbounded.extSignature n g)
    (w : Wire n g) (hw0 : p.wireDepthsWith majorityCost w = 0) :
    ((∀ x, Wire.elim x (p.eval (Unbounded.extInterpretation majority) x) w = false) ∨
     (∀ x, Wire.elim x (p.eval (Unbounded.extInterpretation majority) x) w = true) ∨
     (∃ i : Fin n, ∀ x, Wire.elim x (p.eval (Unbounded.extInterpretation majority) x) w = x i) ∨
     (∃ i : Fin n, ∀ x, Wire.elim x (p.eval (Unbounded.extInterpretation majority) x) w = !x i)) ∧
    ∀ b : Bool,
      (p.code.foldl (fun acc row => zeroMajStep (acc, row)) (List.replicate n b)).getD w.toNat
        false = Wire.elim (fun _ => b) (p.eval (Unbounded.extInterpretation majority) fun _ => b)
        w := by
  have hlen : ∀ (gs : List (Unbounded.ExtOp × List ℕ)) (init : List Bool),
      (gs.foldl (fun acc row => zeroMajStep (acc, row)) init).length = init.length + gs.length := by
    intro gs
    induction gs with
    | nil => intro init; simp
    | cons row rest ih =>
      intro init
      rw [List.foldl_cons, ih, zeroMajStep, List.length_append]
      simp only [List.length_cons, List.length_nil]
      omega
  induction p with
  | empty =>
    cases w with
    | input i =>
      exact ⟨Or.inr (Or.inr (Or.inl ⟨i, fun _ => rfl⟩)), fun b => by
        simp [Program.code_empty, Wire.toNat_input, List.getD_eq_getElem?_getD, i.isLt]⟩
    | gate j => exact Fin.elim0 j
  | gate p line ih =>
    rename_i m_g
    have htr_app (b : Bool) : (p.gate line).code.foldl (fun acc row => zeroMajStep (acc, row))
        (List.replicate n b) =
        zeroMajStep (p.code.foldl (fun acc row => zeroMajStep (acc, row)) (List.replicate n b),
          line.code) := by
      simp [Program.code_gate, List.foldl_append]
    have hlen_p (b : Bool) : (p.code.foldl (fun acc row => zeroMajStep (acc, row))
        (List.replicate n b)).length = n + m_g := by
      rw [hlen, List.length_replicate, Program.length_code]
    cases w with
    | input i =>
      have hprev := ih (.input i) (by simp [Program.wireDepthsWith])
      refine ⟨hprev.1, fun b => ?_⟩
      rw [htr_app, zeroMajStep, List.getD_append _ _ _ _ (by rw [hlen_p, Wire.toNat_input]; omega)]
      exact hprev.2 b
    | gate j =>
      revert hw0
      refine Fin.lastCases (fun hw0 => ?_) (fun k hw0 => ?_) j
      · rw [Program.wireDepthsWith_gateWire, Program.depthsWith_gate_last] at hw0
        have hcost0 :=
          Nat.eq_zero_of_le_zero ((line.cost_le_depthWith majorityCost _).trans hw0.le)
        have harg0 (a : Fin (Unbounded.extSignature.Arity line.op)) :
            p.wireDepthsWith majorityCost (line.wires a) = 0 := by
          have := line.wireDepth_add_le_depthWith majorityCost
            (p.wireDepthsWith majorityCost) a
          omega
        have hlast (b : Bool) :
            ((p.gate line).code.foldl (fun acc row => zeroMajStep (acc, row))
              (List.replicate n b)).getD (Wire.gate (Fin.last m_g) : Wire n (m_g + 1)).toNat false =
            if line.op.toNat = 0 then
              !((p.code.foldl (fun acc row => zeroMajStep (acc, row))
                (List.replicate n b)).getD (line.code.2.getD 0 0) false)
            else decide (line.op.toNat = 1) := by
          rw [htr_app, zeroMajStep, Wire.toNat_gate, Fin.val_last,
            List.getD_append_right _ _ _ _ (by rw [hlen_p]), hlen_p, Nat.sub_self,
            List.getD_cons_zero]
          rfl
        rcases line with ⟨(_ | k | k) | k, wires⟩
        · obtain ⟨hclass, htr⟩ := ih (wires 0) (harg0 0)
          refine ⟨?_, fun b => ?_⟩
          · rcases hclass with h | h | ⟨i, h⟩ | ⟨i, h⟩
            · exact Or.inr (Or.inl fun x => by simp [Program.eval_gate_last, Line.eval, h x])
            · exact Or.inl fun x => by simp [Program.eval_gate_last, Line.eval, h x]
            · exact Or.inr (Or.inr (Or.inr ⟨i, fun x => by
                simp [Program.eval_gate_last, Line.eval, h x]⟩))
            · exact Or.inr (Or.inr (Or.inl ⟨i, fun x => by
                simp [Program.eval_gate_last, Line.eval, h x]⟩))
          · rw [hlast b]
            have ha0 : (Line.code (σ := Unbounded.extSignature) ⟨.ac .not, wires⟩).2.getD 0 0 =
                (wires 0).toNat := by simp [Line.code, List.getD_eq_getElem?_getD]
            simp only [Unbounded.ExtOp.toNat, ↓reduceIte, ha0, htr b]
            simp [Program.eval_gate_last, Line.eval]
        · cases k with
          | zero =>
            exact ⟨Or.inr (Or.inl fun _ => by simp [Program.eval_gate_last, Line.eval]), fun b => by
              rw [hlast b]; simp [Program.eval_gate_last, Line.eval, Unbounded.ExtOp.toNat]⟩
          | succ _ => simp [majorityCost] at hcost0
        · cases k with
          | zero =>
            exact ⟨Or.inl fun _ => by simp [Program.eval_gate_last, Line.eval], fun b => by
              rw [hlast b]; simp [Program.eval_gate_last, Line.eval, Unbounded.ExtOp.toNat]⟩
          | succ _ => simp [majorityCost] at hcost0
        · simp [majorityCost] at hcost0
      · have hprev := ih (.gate k) (by simpa [Program.wireDepthsWith, Program.depthsWith] using hw0)
        refine ⟨by simpa [Program.eval_gate_castSucc] using hprev.1, fun b => ?_⟩
        rw [htr_app, zeroMajStep, List.getD_append _ _ _ _
          (by rw [hlen_p, Wire.toNat_gate, Fin.val_castSucc]; omega)]
        simpa [Program.eval_gate_castSucc, Wire.toNat_gate] using hprev.2 b

private def zeroMajEvalConst (b : Bool) (c : Σ n, Circuit Unbounded.extSignature n 1) : Bool :=
  (c.snd.code.1.foldl (fun acc row => zeroMajStep (acc, row))
    (List.replicate c.fst b)).getD (c.snd.code.2.getD 0 0) false

private theorem cpt_zeroMajEvalConst (b : Bool) :
    ComputableInPolyTime (zeroMajEvalConst b) (Unbounded.encExtCircuit 1) encBool := by
  open ComputableInPolyTime in
  have hstep_pt : ComputableInPolyTime zeroMajStep
      (encProd (encList encBool) (Circuit.encGate Unbounded.encExtOp)) (encList encBool) := by
    let encS := encProd (encList encBool) (Circuit.encGate Unbounded.encExtOp)
    have hsnd := snd (encList encBool) (Circuit.encGate Unbounded.encExtOp)
    have _ : ComputableInPolyTime (fun p : List Bool × (Unbounded.ExtOp × List ℕ) => p.2.1.toNat)
        encS encUnary := Unbounded.computableInPolyTime_extOp_toNat.comp hsnd.fst'
    have harg0 := listGetD_binary (encA := encNat) 0 hsnd.snd' (const 0)
    have _ : ComputableInPolyTime
        (fun p : List Bool × (Unbounded.ExtOp × List ℕ) => p.1.getD (p.2.2.getD 0 0) false)
        encS encBool := listGetD_binary (encA := encBool) false (fst _ _) harg0
    polytime [zeroMajStep]
  have hac := Circuit.computableInPolyTime_arity_code (σ := Unbounded.extSignature)
    Unbounded.encExtOp 1
  have htr : ComputableInPolyTime
      (fun c : Σ n, Circuit Unbounded.extSignature n 1 =>
        c.snd.code.1.foldl (fun acc row => zeroMajStep (acc, row)) (List.replicate c.fst b))
      (Unbounded.encExtCircuit 1) (encList encBool) :=
    foldl_of_bounded_growth hac.snd'.fst' (replicate hac.fst' (const b)) hstep_pt
      (growth := 3) fun _ _ => by enc_len [zeroMajStep, encList_append]
  exact listGetD_binary (encA := encBool) false htr
    (listGetD_binary (encA := encNat) 0 hac.snd'.snd' (const 0))

private theorem zeroMajEvalConst_eq {n : ℕ} (C : Circuit Unbounded.extSignature n 1)
    (hdep : C.depthWith majorityCost ≤ 0) (b : Bool) :
    zeroMajEvalConst b ⟨n, C⟩ =
      C.eval (Unbounded.extInterpretation majority) (fun _ => b) 0 := by
  have htr := (zeroMaj_prog_spec C.program (C.outputs 0)
    (Nat.eq_zero_of_le_zero ((C.wireDepthsWith_outputs_le_depthWith majorityCost 0).trans
      hdep))).2 b
  dsimp only [zeroMajEvalConst]
  rw [show C.code.2.getD 0 0 = (C.outputs 0).toNat by
    simp [Circuit.code, List.getD_eq_getElem?_getD]]
  exact htr

-- Non-vacuity witness for `HasSuperpolyMajDepthSATDecider 0` via the input-reading polynomial-time
-- zero-cost evaluator.
private example : HasSuperpolyMajDepthSATDecider 0 := by
  let dec0 (c : Σ n, Circuit Unbounded.extSignature n 1) : Bool :=
    zeroMajEvalConst false c || zeroMajEvalConst true c
  have hdec0_pt : ComputableInPolyTime dec0 (Unbounded.encExtCircuit 1) encBool :=
    (cpt_zeroMajEvalConst false).bool_or' (cpt_zeroMajEvalConst true)
  intro a k
  obtain ⟨T, S, hT_poly, -, hO⟩ := hdec0_pt.exists_computableInO
  obtain ⟨n₀, hdom⟩ := polyTime_le_superpoly_div hT_poly a k
  refine ⟨n₀, dec0, T, S, hO, fun ⟨n, C⟩ _ hdep _ _ => ?_, 1,
    fun c hn _ _ hlen => hdom c hn hlen⟩
  have hclass := (zeroMaj_prog_spec C.program (C.outputs 0)
    (Nat.eq_zero_of_le_zero ((C.wireDepthsWith_outputs_le_depthWith majorityCost 0).trans
      hdep))).1
  simp only [dec0, zeroMajEvalConst_eq C hdep, Bool.or_eq_true, mem_SignatureCircuitSAT]
  refine ⟨fun h => h.elim (fun hf => ⟨fun _ => false, hf⟩) (fun ht => ⟨fun _ => true, ht⟩), ?_⟩
  rintro ⟨x, hx⟩
  rcases hclass with hf | ht | ⟨i, hi⟩ | ⟨i, hi⟩
  · simp only [Circuit.eval, Program.trace, Function.comp_apply, hf x] at hx
    exact False.elim (Bool.false_ne_true hx)
  · exact Or.inr (ht (fun _ => true))
  · exact Or.inr (hi (fun _ => true))
  · exact Or.inl (hi (fun _ => false))

-- Exact (`ε = 0`) non-vacuity witness for `HasMajDepthCAPP 0 (fun _ => 0)` via the input-reading
-- polynomial-time zero-cost evaluator (returning `0`, `1 / 2`, or `1` exactly).
private example : HasMajDepthCAPP 0 (fun _ => 0) := by
  open ComputableInPolyTime in
  let capp0 (c : Σ n, Circuit Unbounded.extSignature n 1) : ℚ :=
    if zeroMajEvalConst false c then
      if zeroMajEvalConst true c then 1 else 1 / 2
    else
      if zeroMajEvalConst true c then 1 / 2 else 0
  have hcapp0_pt : ComputableInPolyTime capp0 (Unbounded.encExtCircuit 1) encRat :=
    (cpt_zeroMajEvalConst false).ite'
      ((cpt_zeroMajEvalConst true).ite' (const 1) (const (1 / 2)))
      ((cpt_zeroMajEvalConst true).ite' (const (1 / 2)) (const 0))
  intro a k
  obtain ⟨T, S, hT_poly, -, hO⟩ := hcapp0_pt.exists_computableInO
  obtain ⟨n₀, hdom⟩ := polyTime_le_superpoly_div hT_poly a k
  refine ⟨n₀, capp0, T, S, hO, fun ⟨n, C⟩ _ hdep _ _ => ?_, 1,
    fun c hn _ _ hlen => hdom c hn hlen⟩
  have hclass := (zeroMaj_prog_spec C.program (C.outputs 0)
    (Nat.eq_zero_of_le_zero ((C.wireDepthsWith_outputs_le_depthWith majorityCost 0).trans
      hdep))).1
  have heq : capp0 ⟨n, C⟩ = circuitAcceptProb (Unbounded.extInterpretation majority) ⟨n, C⟩ := by
    dsimp only [capp0]
    rw [zeroMajEvalConst_eq C hdep false, zeroMajEvalConst_eq C hdep true]
    rcases hclass with hf | ht | ⟨i, hi⟩ | ⟨i, hi⟩
    · have hc : ∀ x, C.eval (Unbounded.extInterpretation majority) x 0 = false := hf
      simp [hc, circuitAcceptProb, Circuit.satCount]
    · have hc : ∀ x, C.eval (Unbounded.extInterpretation majority) x 0 = true := ht
      simp [hc, circuitAcceptProb, Circuit.satCount]
    · have hc : ∀ x, C.eval (Unbounded.extInterpretation majority) x 0 = x i := hi
      rw [hc, hc, circuitAcceptProb_eq_half_of_proj (i := i) (b := true) (fun x => by simp [hc])]
      simp
    · have hc : ∀ x, C.eval (Unbounded.extInterpretation majority) x 0 = !x i := hi
      rw [hc, hc, circuitAcceptProb_eq_half_of_proj (i := i) (b := false) (fun x => by simp [hc])]
      simp
  rw [heq, sub_self, abs_zero]

end NonVacuityAndBoundaryWitnesses

end Cslib.Circuits.Boolean.WeightedThreshold
