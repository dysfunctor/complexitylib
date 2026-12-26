/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.LinearAlgebra.PositiveRealCertificate
public import CslibFrontier.Languages.Electrical.SparseDecoupling
import CslibFrontier.Foundations.Analysis.ODE.PolytopicLyapunov

/-!
# Circuits with one clamp: any two trajectories approach each other exponentially

An amplifier whose output reaches its supply rails, or a node with a limiter, is modelled here as a
linear netlist with one extra branch, the **clamp**, whose current `g t v` is a nondecreasing
function of its voltage `v`. A certificate proves **pairwise exponential convergence**: any two
trajectories with the same law and the same input approach each other exponentially, however far
apart they start and whatever nondecreasing law the clamp follows. Both may keep moving for ever, if
the input or the law varies in time. A linear stability certificate says nothing of this kind, since
it holds only while the clamp carries no current.

## The model

* **The clamped netlist** (`Cslib.Electrical.Netlist.withClamp`) is `c` with a current source from
  node `p` to node `q`, driven by a new input port. `Netlist.IsClampedTrajectoryOn` feeds this port
  the current `g t (φ_p - φ_q)`, so its trajectories obey the Kirchhoff semantics of
  `CslibFrontier.Languages.Electrical.LinearCircuit` with the clamp current in the node equations.
  The augmentation is meant for a **well-formed** `c` (`Netlist.check`): then no source of `c`
  refers to the port `c.inputs`, which is the clamp's. A source of `c` with that dangling reference
  would read the clamp current after the augmentation, so the checker requires `c.check` as well as
  that of `c.withClamp p q`.
* **The law** may be any `g : ℝ → ℝ → ℝ` with `g t` nondecreasing for each `t ≥ 0`: rails at any
  voltages, soft or steep, varying in time, or no clamp at all (`g = 0`). It need not be
  continuous.
* **No wind-up.** The clamp current is a function of the time and of the present voltage of the
  clamp alone: it has no state. It limits that voltage only as far as the law is steep. An amplifier
  whose internal state runs on while its output is stuck (integrator wind-up, delayed overload
  recovery), a slew-rate limit and a second clipping stage are different models, and nothing is
  claimed about them; for some of them the statement is false.
* **The clamped node needs no capacitor.** The voltage of the clamp is then an algebraic function
  of the state and of the clamp's own current, `φ_q - φ_p = C x + D w` with `D ≥ 0` the resistance
  that the clamp sees at once. The certificate covers this feedthrough.

## The certificate

The index-one decoupling of the modified nodal equations of `c.withClamp p q` gives the circuit
seen by the clamp, `x' = A x + B w`, `y = C x + D w`, from the clamp current `w` to
`y = φ_q - φ_p`. The difference of two trajectories solves it with `w` the difference of the clamp
currents, and monotonicity of the law gives `w y ≤ 0`: the clamp never supplies energy to the
difference. A positive-real certificate for the system with `A + α` in place of `A`
(`Cslib.LinearAlgebra.RatLTI.positiveRealRows`) then makes a storage `xᵀ P x` decay at the rate
`2 α` (`Cslib.ForMathlib.LTISystem.dotProduct_mulVec_le_exp_of_positiveReal`). Everything in the
certificate is untrusted, and the kernel checks it (`Cslib.Electrical.ClampCert.check`).

A rejected certificate says nothing about the circuit. Some circuits that settle have no such
certificate: it requires the circuit without the clamp to be stable and passive at the clamp.

## Scope of the conclusion

`Netlist.SettlesWithClamp` is about trajectories on `[0, ∞)` that are **given**. This module does
not prove that a trajectory exists from a given start; for a discontinuous law none may. The
distance is measured in the capacitor charges and inductor fluxes (`Netlist.stored`). Taking one
of the two trajectories constant gives convergence to a steady state, if there is one.

## Main definitions

* `Cslib.Electrical.Netlist.withClamp`, `Cslib.Electrical.Netlist.IsClampedTrajectoryOn`.
* `Cslib.Electrical.Netlist.SettlesWithClamp`: the conclusion.
* `Cslib.Electrical.ClampCert`, `Cslib.Electrical.ClampCert.check`: the certificate.

## Main results

* `Cslib.Electrical.ClampCert.settlesWithClamp_of_check`: an accepted certificate proves pairwise
  exponential convergence at its rate, which is positive.
-/

public section

open Set Matrix Mathlib.Tactic.Matrix Cslib.LinearAlgebra

namespace Cslib.Electrical

namespace Netlist

variable (c : Netlist) (p q : ℕ)

/-- The netlist `c` with a clamp branch from node `p` to node `q`: a current source driven by a
new input port, numbered `c.inputs`. For a well-formed `c` (`Netlist.check`) no source of `c` uses
that number, so the branches of `c` keep their meaning. -/
@[expose] def withClamp : Netlist where
  nodes := c.nodes
  inputs := c.inputs + 1
  branches := c.branches ++ [⟨p, q, .currentSource 0 (some c.inputs)⟩]

/-- **Trajectories of a clamped circuit.** The clamp from `p` to `q` carries the current
`g t (φ_p - φ_q)` at time `t`; the input ports of `c` have the signals `u`. The current of the
clamp is the last entry of `i`. This is a clamp model: it has no internal state that winds up. -/
@[expose] def IsClampedTrajectoryOn (g : ℝ → ℝ → ℝ) (u : ℝ → Fin c.inputs → ℝ)
    (φ : ℝ → Fin c.nodes → ℝ) (i : ℝ → Fin (c.withClamp p q).branches.length → ℝ)
    (s : Set ℝ) : Prop :=
  (c.withClamp p q).IsTrajectoryOn
    (fun t => Fin.snoc (u t) (g t (potential (φ t) p - potential (φ t) q))) φ i s

/-- **Pairwise exponential convergence of the clamped circuit, at the rate `α > 0`**: with one
constant `M` for every clamp law `g`, nondecreasing at each time, and every input `u`, any two
trajectories on `[0, ∞)` with the same law and input approach each other, in all capacitor charges
and inductor fluxes, at least as fast as `M exp (-α t)` times their distance at time `0`. The
trajectories are given: that one exists from every start is not part of this statement. -/
@[expose] def SettlesWithClamp (α : ℝ) : Prop :=
  0 < α ∧ ∃ M : ℝ, ∀ g : ℝ → ℝ → ℝ, (∀ t ≥ 0, Monotone (g t)) → ∀ u φ i φ' i',
    c.IsClampedTrajectoryOn p q g u φ i (Ici 0) → c.IsClampedTrajectoryOn p q g u φ' i' (Ici 0) →
    ∀ t ≥ 0, ‖WithLp.toLp 2 ((c.withClamp p q).stored (φ t) (i t) -
        (c.withClamp p q).stored (φ' t) (i' t))‖ ≤
      M * Real.exp (-(α * t)) * ‖WithLp.toLp 2 ((c.withClamp p q).stored (φ 0) (i 0) -
        (c.withClamp p q).stored (φ' 0) (i' 0))‖

end Netlist

/-- An untrusted certificate of `Netlist.SettlesWithClamp`. -/
structure ClampCert where
  /-- The index-one decoupling of the modified nodal equations of the clamped circuit. -/
  dec : SparseDecouplingCert
  /-- The input data of its realization. -/
  real : SparseRealizationCert
  /-- The rate `α`. -/
  rate : ℚ
  /-- The storage matrix `P`, with witnesses for `P ≻ 0` and for the matrix inequality. -/
  storage : PositiveRealCert

namespace ClampCert

variable (cert : ClampCert) (c : Netlist) (p q : ℕ)

/-- The circuit seen by the clamp, from the clamp current to `φ_q - φ_p`, with the state matrix
shifted by the rate. -/
@[expose] def model : RatLTI cert.dec.k 1 1 :=
  let H := (c.withClamp p q).probeSparse [.voltage q p]
  { A := shiftRows cert.dec.k (-cert.rate) cert.dec.A
    B := (List.range cert.dec.k).map fun i => [sparseGet (cert.real.B.getD i []) c.inputs]
    C := [(List.range cert.dec.k).map fun j =>
      sparseGet ((SparseRealizationCert.outputRows cert.dec H).getD 0 []) j]
    D := [[sparseGet ((cert.real.feedthroughRows cert.dec H).getD 0 []) c.inputs]] }

/-- Whether `cert` is accepted for the circuit `c` clamped from node `p` to node `q`. Both `c` and
the clamped netlist must be well formed: the check of the latter alone would let a source of `c`
refer to the new input port. -/
@[expose] def check : Bool :=
  let c' := c.withClamp p q
  c.check && c'.check && cert.dec.check c'.size c'.eSparse c'.fSparse &&
    cert.real.check cert.dec c'.size c'.eSparse c'.fSparse c'.gSparse && 0 < cert.rate &&
    cert.storage.storage.checkPosDef cert.dec.k cert.storage.P &&
    cert.storage.lmi.checkPosSemidef (cert.dec.k + 1)
      ((cert.model c p q).positiveRealRows cert.storage.P)

variable {cert c p q}

private theorem mulVec_single_last {k m : ℕ} (M : List (List (ℕ × ℚ))) (w : ℝ) :
    realOfSparse k (m + 1) M *ᵥ Pi.single (Fin.last m) w =
      realOfRows k 1 ((List.range k).map fun i => [sparseGet (M.getD i []) m]) *ᵥ
        fun _ => w := by
  rw [Matrix.mulVec_single]
  ext i
  simp [mulVec, dotProduct, ofSparse_apply, realOfRows, ofLists_apply, ofList_apply]

/-- The system of `model`, without the shift. -/
private noncomputable def system (cert : ClampCert) (c : Netlist) (p q : ℕ) :
    LTISystem (Fin cert.dec.k) (Fin 1) (Fin 1) :=
  { (cert.model c p q).toSystem with A := realOfRows cert.dec.k cert.dec.k cert.dec.A }

private theorem toSystem_model :
    (cert.model c p q).toSystem =
      { cert.system c p q with A := (cert.system c p q).A + (cert.rate : ℝ) • 1 } := by
  simp only [system, RatLTI.toSystem, model, ofLists_shiftRows]
  congr 1
  rw [map_ratCast_sub_smul_one, Rat.cast_neg, neg_smul, sub_neg_eq_add]

private theorem norm_append_zero {m k : ℕ} (v : Fin k → ℝ) :
    ‖WithLp.toLp 2 (Fin.append (0 : Fin m → ℝ) v)‖ = ‖WithLp.toLp 2 v‖ := by
  simp [EuclideanSpace.norm_eq, Fin.sum_univ_add]

/-- The norm of half the difference of the charges and fluxes, read from the equations. -/
private theorem norm_E_half_sub (φ φ' : Fin c.nodes → ℝ) (i i' : Fin c.branches.length → ℝ) :
    ‖WithLp.toLp 2 (c.mna.E *ᵥ ((2⁻¹ : ℝ) • (Fin.append φ i - Fin.append φ' i')))‖ =
      2⁻¹ * ‖WithLp.toLp 2 (c.stored φ i - c.stored φ' i')‖ := by
  rw [mulVec_smul, mulVec_sub, Netlist.mna_E_mulVec_append, Netlist.mna_E_mulVec_append,
    WithLp.toLp_smul, norm_smul, Real.norm_of_nonneg (by norm_num),
    ← norm_append_zero (m := c.nodes) (c.stored φ i - _)]
  refine congrArg (2⁻¹ * ‖WithLp.toLp 2 ·‖)
    (funext ((Fin.forall_fin_add _).2 ⟨fun k => ?_, fun b => ?_⟩)) <;> simp

/-- Half the difference of the output `φ_q - φ_p`. -/
private theorem probe_half_sub (φ φ' : Fin c.nodes → ℝ) (i i' : Fin c.branches.length → ℝ) :
    realOfRows 1 c.size (c.probeRows [.voltage q p]) *ᵥ
        ((2⁻¹ : ℝ) • (Fin.append φ i - Fin.append φ' i')) =
      fun _ => 2⁻¹ * ((potential φ' p - potential φ' q) - (potential φ p - potential φ q)) := by
  have h (φ : Fin c.nodes → ℝ) (i) := c.probeRows_mulVec [.voltage q p] φ i
  simp only [List.length_singleton] at h
  rw [mulVec_smul, mulVec_sub, h, h]
  funext o
  simp [Probe.eval, Fin.eq_zero o]
  ring

private theorem snoc_sub_snoc {m : ℕ} (v : Fin m → ℝ) (a b : ℝ) :
    (2⁻¹ : ℝ) • ((Fin.snoc v a : Fin (m + 1) → ℝ) - Fin.snoc v b) =
      Pi.single (Fin.last m) (2⁻¹ * (a - b)) := by
  refine funext fun j => Fin.lastCases ?_ (fun j => ?_) j <;> simp

/-- **Half the difference `δ` of two clamped trajectories**: it solves the equations without
constant sources, with half the difference of the clamp currents as its only input. -/
private theorem exists_half_sub (hc : (c.withClamp p q).check = true) {g : ℝ → ℝ → ℝ}
    {u : ℝ → Fin c.inputs → ℝ} {φ φ' : ℝ → Fin c.nodes → ℝ}
    {i i' : ℝ → Fin (c.withClamp p q).branches.length → ℝ}
    (h : c.IsClampedTrajectoryOn p q g u φ i (Ici 0))
    (h' : c.IsClampedTrajectoryOn p q g u φ' i' (Ici 0)) :
    ∃ δ : ℝ → Fin (c.withClamp p q).size → ℝ,
      (c.withClamp p q).mna.deviation.IsSolutionOn (fun t => Pi.single (Fin.last c.inputs)
        (2⁻¹ * (g t (potential (φ t) p - potential (φ t) q) -
          g t (potential (φ' t) p - potential (φ' t) q)))) δ (Ici 0) ∧
      (∀ t, ‖WithLp.toLp 2 ((c.withClamp p q).mna.E *ᵥ δ t)‖ =
        2⁻¹ * ‖WithLp.toLp 2 ((c.withClamp p q).stored (φ t) (i t) -
          (c.withClamp p q).stored (φ' t) (i' t))‖) ∧
      ∀ t, realOfRows 1 (c.withClamp p q).size
          ((c.withClamp p q).probeRows [.voltage q p]) *ᵥ δ t =
        fun _ => 2⁻¹ * ((potential (φ' t) p - potential (φ' t) q) -
          (potential (φ t) p - potential (φ t) q)) := by
  have H := (h.isSolutionOn hc).half_sub (h'.isSolutionOn hc)
  exact ⟨_, (funext fun t => snoc_sub_snoc (u t) _ _) ▸ H,
    fun t => norm_E_half_sub (c := c.withClamp p q) (φ t) (φ' t) (i t) (i' t),
    fun t => probe_half_sub (c := c.withClamp p q) (φ t) (φ' t) (i t) (i' t)⟩

/-- **The decoupling of an accepted certificate**: the realization of the clamped circuit from the
clamp current to `φ_q - φ_p` is `system`. -/
private theorem exists_decoupling (h : cert.check c p q = true) :
    ∃ D : (c.withClamp p q).mna.IndexOneDecoupling (Fin cert.dec.k) (Fin cert.dec.r),
      D.A = (cert.system c p q).A ∧
      (∀ w, D.B *ᵥ Pi.single (Fin.last c.inputs) w = (cert.system c p q).B *ᵥ fun _ => w) ∧
      realOfRows 1 (c.withClamp p q).size ((c.withClamp p q).probeRows [.voltage q p]) * D.Q₁ =
        (cert.system c p q).C ∧
      ∀ w, -(realOfRows 1 (c.withClamp p q).size ((c.withClamp p q).probeRows [.voltage q p]) *
          D.Q₂ * D.P₂ * (c.withClamp p q).mna.G) *ᵥ Pi.single (Fin.last c.inputs) w =
        (cert.system c p q).D *ᵥ fun _ => w := by
  simp only [check, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨-, -⟩, hd⟩, he⟩, -⟩, -⟩, -⟩ := h
  have hS := SparseRealizationCert.realization_toDecoupling Netlist.mna_E_eq Netlist.mna_F_eq
    Netlist.mna_G_eq hd he 1 ((c.withClamp p q).probeSparse [.voltage q p])
  rw [Netlist.probeSparse, realOfSparse_sparseOfRows] at hS
  have hA := congrArg LTISystem.A hS
  have hB := congrArg LTISystem.B hS
  have hC := congrArg LTISystem.C hS
  have hD := congrArg LTISystem.D hS
  refine ⟨_, hA, fun w => (congrArg (· *ᵥ _) hB).trans (mulVec_single_last _ _), hC.trans ?_,
    fun w => (congrArg (· *ᵥ _) hD).trans (mulVec_single_last _ _)⟩
  ext a b
  simp [system, model, RatLTI.toSystem, ofSparse_apply, ofLists_apply, ofList_apply,
    Netlist.probeSparse, Fin.eq_zero a]

/-- The system seen by the clamp describes every solution without constant sources whose only
input is the clamp current `w`. -/
private theorem isSolutionOn_system (h : cert.check c p q = true) :
    ∃ D : (c.withClamp p q).mna.IndexOneDecoupling (Fin cert.dec.k) (Fin cert.dec.r),
      ∀ {w : ℝ → ℝ} {δ : ℝ → Fin (c.withClamp p q).size → ℝ},
        (c.withClamp p q).mna.deviation.IsSolutionOn
          (fun t => Pi.single (Fin.last c.inputs) (w t)) δ (Ici 0) →
        (cert.system c p q).IsSolutionOn (fun t _ => w t) (fun t => D.Q₁' *ᵥ δ t) (Ici 0) ∧
          ∀ t ≥ 0, realOfRows 1 (c.withClamp p q).size
              ((c.withClamp p q).probeRows [.voltage q p]) *ᵥ δ t =
            (cert.system c p q).C *ᵥ (D.Q₁' *ᵥ δ t) + (cert.system c p q).D *ᵥ fun _ => w t := by
  obtain ⟨D, hA, hB, hC, hD⟩ := exists_decoupling h
  refine ⟨D, fun {w δ} hδ => ?_⟩
  have h₀ : (c.withClamp p q).mna.deviation.IsEquilibrium 0 := by
    simp [DescriptorSystem.IsEquilibrium, DescriptorSystem.deviation]
  obtain ⟨hr, hx⟩ := (D.deviation.isSolutionOn_iff_realization (realOfRows 1
    (c.withClamp p q).size ((c.withClamp p q).probeRows [.voltage q p])) h₀
    (uniqueDiffOn_Ici 0)).1 hδ
  refine ⟨fun t ht => ?_, fun t ht => ?_⟩
  · have := hx t ht
    simp only [sub_zero] at this
    exact this.congr_deriv (congrArg₂ (· + ·) (congrArg (· *ᵥ _) hA) (hB _))
  · have := D.deviation.output_eq (realOfRows 1 (c.withClamp p q).size
      ((c.withClamp p q).probeRows [.voltage q p])) (hr t ht)
    simp only [sub_zero, mulVec_zero] at this
    exact this.trans (congrArg₂ (· + ·) (congrArg (· *ᵥ _) hC) (hD _))

/-- Half the clamp current difference times the output `φ_q - φ_p` is never positive. -/
private theorem power_nonpos {g : ℝ → ℝ} (hg : Monotone g) (a b : ℝ) :
    2⁻¹ * (g a - g b) * (2⁻¹ * (b - a)) ≤ 0 := by
  rcases le_total a b with hab | hab
  · exact mul_nonpos_of_nonpos_of_nonneg (by linarith [hg hab]) (by linarith)
  · exact mul_nonpos_of_nonneg_of_nonpos (by linarith [hg hab]) (by linarith)

/-- **An accepted certificate proves pairwise exponential convergence** at its rate: any two given
trajectories with the same nondecreasing clamp law and the same input approach each other
exponentially, wherever they start. Clamp model, without wind-up. -/
theorem settlesWithClamp_of_check (h : cert.check c p q = true) :
    c.SettlesWithClamp p q cert.rate := by
  obtain ⟨D, hD⟩ := isSolutionOn_system h
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨-, hc⟩, -⟩, -⟩, hα⟩, hP⟩, hM⟩ := h
  refine ⟨Rat.cast_pos.2 hα, ?_⟩
  obtain ⟨M, hM0, hMP⟩ := Cslib.ForMathlib.Matrix.exists_norm_le_exp_of_dotProduct_mulVec_le
    (cert.storage.storage.posDef_of_checkPosDef hP)
  have hR := (cert.storage.lmi.posSemidef_of_checkPosSemidef hM).submatrix finSumFinEquiv
  rw [RatLTI.map_ofLists_positiveRealRows, toSystem_model] at hR
  obtain ⟨K₁, hK₁, hE⟩ := exists_pos_forall_div_le_norm ((c.withClamp p q).mna.E * D.Q₁)
  obtain ⟨K₂, hK₂, hX⟩ := exists_pos_forall_div_le_norm D.P₁
  refine ⟨K₁ * M * K₂, fun g hg u φ i φ' i' hφ hφ' t ht => ?_⟩
  obtain ⟨δ, hδ, hN, hv⟩ := exists_half_sub hc hφ hφ'
  obtain ⟨hx, hy⟩ := hD hδ
  have hV := Cslib.ForMathlib.LTISystem.dotProduct_mulVec_le_exp_of_positiveReal hR hx
    (fun τ hτ => by
      rw [← hy τ hτ, hv]
      simpa [dotProduct] using power_nonpos (hg τ hτ) _ _) ht
  have h₁ := (div_le_iff₀ hK₁).1 (hE (D.Q₁' *ᵥ δ t) _ (by
    rw [mulVec_mulVec, ← D.E_eq_mul_Q₁_mul_Q₁', hN]))
  have h₂ := (div_le_iff₀ hK₂).1 (hX ((c.withClamp p q).mna.E *ᵥ δ 0) _ (by
    rw [mulVec_mulVec, D.P₁_mul_E]))
  rw [hN] at h₂
  have h₃ := hMP _ _ _ _ hV
  have h₄ := mul_le_mul_of_nonneg_left h₂ (mul_nonneg hM0 (Real.exp_pos (-(cert.rate * t))).le)
  linarith [mul_le_mul_of_nonneg_right (h₃.trans h₄) hK₁.le]

end ClampCert

end Cslib.Electrical
