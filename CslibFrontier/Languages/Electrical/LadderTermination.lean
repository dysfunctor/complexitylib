/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Electrical.PhasorCircuit
import CslibFrontier.Languages.Electrical.LosslessTwoPort

/-!
# The equal-termination obstruction for even-order LC low-pass ladders (series inductor first)

A **low-pass LC ladder** (`Cslib.Electrical.Netlist.lowPassLadder`) of `m` sections has rail
nodes `1, …, m + 1`; section `j` is a series inductor from rail node `j + 1` to `j + 2` followed
by a shunt capacitor from node `j + 2` to the ground. Its ports are `(1, 0)` and `(m + 1, 0)`
(`Netlist.ladderPorts`). This is the ladder `L₁, C₁, L₂, C₂, …` of an even-order low-pass filter
whose first element is a series inductor. Odd-order ladders and ladders that start with a shunt
capacitor are not covered (the latter is the dual case, with the roles of the terminations
exchanged; cslib-community/cslib-frontier#11877).

At DC (`s = 0`) the inductors have no voltage and the capacitors carry no current, so the ladder
is a direct connection (`Netlist.lowPassLadder_dc`): `V₀ = V₁` and `J₀ + J₁ = 0`, the latter from
KCL at the ground node (`Netlist.sum_incidence_zero_mul` of
`CslibFrontier.Languages.Electrical.PhasorCircuit`). Between a source `E` with internal
resistance `R_S` and a load `R_L` it follows that `|E|² = (R_S + R_L)² |J₁|²`
(`Netlist.lowPassLadder_norm_sq_dc`): the transducer gain at DC is
`G_T (0) = 4 R_S R_L / (R_S + R_L)²`, which is `1` exactly when `R_S = R_L`.

**The obstruction.** An even-order Chebyshev or elliptic low-pass response has its passband
minimum at DC, `G_T (0) = 1 / (1 + ε²) < 1`. So no equally terminated such ladder has
that response; the classical fix is unequal terminations with `4 R_S R_L / (R_S + R_L)² =
1 / (1 + ε²)`. As a negative certificate: `Netlist.ladderDCRefutes R_S R_L g` checks
`g (R_S + R_L)² < 4 R_S R_L` by rational arithmetic, and then no DC solution of any such ladder
between `R_S` and `R_L` has transducer gain at most `g`
(`Netlist.not_transducerGain_le_of_ladderDCRefutes`). With
`CslibFrontier.Languages.Electrical.LosslessTwoPort` (`G_T ≤ 1` at every frequency), for equal
terminations DC is a global maximum of the transmission (`Netlist.lowPassLadder_dc_max`).

These theorems are an unregistered milestone step toward cslib-community/cslib-frontier#11877,
after [Daniels1974] §16.3, which states the DC loss for any lossless low-pass coupling network;
here the network is this ladder. They are registered as that result by a later change, once a
non-author has checked them against the book.

## Main definitions

* `Cslib.Electrical.Netlist.LadderSection`, `Cslib.Electrical.Netlist.ladderBranch`,
  `Cslib.Electrical.Netlist.lowPassLadder`,
  `Cslib.Electrical.Netlist.ladderPorts`, `Cslib.Electrical.Netlist.ladderDCRefutes`.

## Main results

* `Cslib.Electrical.Netlist.lowPassLadder_dc`, `Cslib.Electrical.Netlist.lowPassLadder_norm_sq_dc`.
* `Cslib.Electrical.Netlist.not_transducerGain_le_of_ladderDCRefutes`,
  `Cslib.Electrical.Netlist.lowPassLadder_dc_max`.

## References

* [Daniels1974], §16.3, pp. 296–297: for a lossless low-pass coupling network the DC loss is
  `10 log ((R₁ + R₂)² / (4 R₁ R₂))` "because inductors behave as short circuits, and capacitors as
  open circuits", so an even-order Chebyshev or elliptic filter "cannot have the source
  resistance equal to the load"; end of Ch. 3 (p. 41): an even-order Chebyshev low-pass filter has
  DC loss equal to the passband ripple. Checked against the book.
-/

public section

open Complex

namespace Cslib.Electrical

/-! ### Low-pass ladders -/

namespace Netlist

/-- One section of a low-pass ladder: a series inductance followed by a shunt capacitance. -/
structure LadderSection where
  /-- The series inductance `L`. -/
  inductance : ℚ
  /-- The shunt capacitance `C`. -/
  capacitance : ℚ

/-- Branch `b` of a low-pass ladder with sections `(L j, C j)`: for `b = 2 j` the series inductor
`L j` from rail node `j + 1` to rail node `j + 2`, for `b = 2 j + 1` the shunt capacitor `C j`
from rail node `j + 2` to the ground. -/
@[expose] def ladderBranch (secs : List LadderSection) (b : ℕ) : Branch :=
  if b % 2 = 0 then ⟨b / 2 + 1, b / 2 + 2, .inductor (secs.getD (b / 2) ⟨0, 0⟩).inductance⟩
  else ⟨b / 2 + 2, 0, .capacitor (secs.getD (b / 2) ⟨0, 0⟩).capacitance⟩

/-- The **low-pass LC ladder** `L₁, C₁, L₂, C₂, …`: rail nodes `1, …, m + 1` for `m` sections,
each a series inductor followed by a shunt capacitor. Its input port is `(1, 0)` and its output
port `(m + 1, 0)` (`ladderPorts`). -/
@[expose] def lowPassLadder (secs : List LadderSection) : Netlist where
  nodes := secs.length + 1
  inputs := 0
  branches := List.ofFn fun b : Fin (2 * secs.length) => ladderBranch secs b

/-- The input port `(1, 0)` and the output port `(m + 1, 0)` of a ladder of `m` sections. -/
@[expose] def ladderPorts (secs : List LadderSection) : Fin 2 → Port :=
  ![⟨1, 0⟩, ⟨secs.length + 1, 0⟩]

variable {c : Netlist} {n : ℕ} {ports : Fin n → Port}

private theorem IsPhasor.law_inner {s : ℂ} {φ : Fin (c.withPorts ports).nodes → ℂ}
    {i : Fin (c.withPorts ports).branches.length → ℂ} (h : (c.withPorts ports).IsPhasor s 0 φ i)
    (b : Fin c.branches.length) :
    (c.branches.get b).elem.PhasorLaw s
      (potential φ (c.branches.get b).pos - potential φ (c.branches.get b).neg)
      (i ⟨b, lt_length_withPorts _ b⟩) φ (0 : Fin (c.withPorts ports).inputs → ℂ) := by
  have hl := h.law ⟨b, lt_length_withPorts _ b⟩
  rwa [branchVoltage, get_withPorts_left _ b.isLt] at hl

variable {secs : List LadderSection}

private theorem length_lowPassLadder : (lowPassLadder secs).branches.length = 2 * secs.length := by
  simp [lowPassLadder]

private theorem get_lowPassLadder (b : Fin (lowPassLadder secs).branches.length) :
    (lowPassLadder secs).branches.get b = ladderBranch secs b := by
  exact List.get_ofFn (fun b : Fin (2 * secs.length) => ladderBranch secs b) b

/-- At DC the inductor laws make all rail potentials equal. -/
private theorem rail_potential
    {φ : Fin ((lowPassLadder secs).withPorts (ladderPorts secs)).nodes → ℂ}
    {i : Fin ((lowPassLadder secs).withPorts (ladderPorts secs)).branches.length → ℂ}
    (hφ : ((lowPassLadder secs).withPorts (ladderPorts secs)).IsPhasor 0 0 φ i) :
    ∀ j ≤ secs.length, potential φ (j + 1) = potential φ 1 := by
  intro j hj
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [← ih (by omega)]
    have hj' : 2 * j < (lowPassLadder secs).branches.length := by
      rw [length_lowPassLadder]
      omega
    have hl := hφ.law_inner ⟨2 * j, hj'⟩
    rw [get_lowPassLadder] at hl
    simp only [ladderBranch, Nat.mul_mod_right, ↓reduceIte, Element.PhasorLaw, zero_mul,
      Nat.mul_div_cancel_left _ two_pos] at hl
    linear_combination -hl

/-- Every branch of the driven ladder names an existing node. -/
private theorem ladder_nodes_le
    (b : Fin ((lowPassLadder secs).withPorts (ladderPorts secs)).branches.length) :
    (((lowPassLadder secs).withPorts (ladderPorts secs)).branches.get b).pos ≤
        ((lowPassLadder secs).withPorts (ladderPorts secs)).nodes ∧
      (((lowPassLadder secs).withPorts (ladderPorts secs)).branches.get b).neg ≤
        ((lowPassLadder secs).withPorts (ladderPorts secs)).nodes := by
  obtain ⟨b, hb⟩ := b
  rcases Nat.lt_or_ge b (lowPassLadder secs).branches.length with hb' | hb'
  · rw [get_withPorts_left _ hb', get_lowPassLadder]
    have h2 := hb'
    rw [length_lowPassLadder] at h2
    simp only [ladderBranch, withPorts, lowPassLadder]
    split_ifs <;> simp <;> omega
  · obtain ⟨k, rfl⟩ : ∃ k, b = (lowPassLadder secs).branches.length + k :=
      ⟨b - (lowPassLadder secs).branches.length, by omega⟩
    have hk : k < 2 := by
      rw [length_withPorts] at hb
      omega
    rw [get_withPorts_right _ ⟨k, hk⟩]
    interval_cases k <;> simp [ladderPorts, withPorts, lowPassLadder]

/-- At DC no ladder branch carries current into the ground: the inductors avoid it and the
capacitors carry no current. -/
private theorem ladder_ground_term
    {φ : Fin ((lowPassLadder secs).withPorts (ladderPorts secs)).nodes → ℂ}
    {i : Fin ((lowPassLadder secs).withPorts (ladderPorts secs)).branches.length → ℂ}
    (hφ : ((lowPassLadder secs).withPorts (ladderPorts secs)).IsPhasor 0 0 φ i)
    (b : Fin (lowPassLadder secs).branches.length) :
    (((lowPassLadder secs).withPorts (ladderPorts secs)).branches.get
        ⟨b, lt_length_withPorts _ b⟩).incidence 0 *
      i ⟨b, lt_length_withPorts _ b⟩ = (0 : ℂ) := by
  have hl := hφ.law_inner b
  rw [get_withPorts_left _ b.isLt, get_lowPassLadder]
  rw [get_lowPassLadder] at hl
  simp only [ladderBranch] at hl ⊢
  split_ifs at hl ⊢
  · simp [Branch.incidence]
  · simp only [Element.PhasorLaw, zero_mul] at hl
    rw [hl, mul_zero]

/-- **A series-inductor-first even-order LC low-pass ladder is a direct connection at DC.** Every
phasor port behaviour of `lowPassLadder secs` at `s = 0` has equal port voltages, `V₀ = V₁`, and
the current entering the input port leaves at the output port, `J₀ + J₁ = 0`: the inductors have no
voltage and the capacitors carry no current. -/
theorem lowPassLadder_dc {V J : Fin 2 → ℂ}
    (h : (lowPassLadder secs).PhasorPortBehavior (ladderPorts secs) 0 V J) :
    V 0 = V 1 ∧ J 0 + J 1 = 0 := by
  obtain ⟨φ, i, hφ, hV⟩ := h
  have hg := sum_incidence_zero_mul ladder_nodes_le hφ.kcl
  rw [sum_withPorts] at hg
  have hip : ∀ k : Fin 2, i ⟨(lowPassLadder secs).branches.length + k,
      add_lt_length_withPorts _ k⟩ = J k := by
    intro k
    have hl := hφ.law ⟨(lowPassLadder secs).branches.length + k, add_lt_length_withPorts _ k⟩
    rw [get_withPorts_right] at hl
    simp only [Element.PhasorLaw, Rat.cast_one, one_mul] at hl
    rw [hl, (hV k).2]
    simp [potential]
  simp only [ladder_ground_term hφ, Finset.sum_const_zero, zero_add, Fin.sum_univ_two] at hg
  rw [get_withPorts_right, get_withPorts_right, hip, hip] at hg
  have h0 := (hV 0).1
  have h1 := (hV 1).1
  rw [show (ladderPorts secs 0).pos = 1 from rfl, show (ladderPorts secs 0).neg = 0 from rfl]
    at h0
  rw [show (ladderPorts secs 1).pos = secs.length + 1 from rfl,
    show (ladderPorts secs 1).neg = 0 from rfl] at h1
  refine ⟨?_, ?_⟩
  · rw [h0, h1, rail_potential hφ secs.length le_rfl]
  · simpa [Branch.incidence, ladderPorts] using hg

/-- **Transmission of a terminated ladder at DC.** Unregistered step toward #11877, after
[Daniels1974] §16.3 (DC loss of a lossless low-pass coupling network). Driven at its input by a
source `E` with internal resistance `R_S` and loaded at its output by `R_L`, every DC phasor
solution has `|E|² = (R_S + R_L)² |J₁|²`: the transducer gain `4 R_S R_L |J₁|² / |E|²` is
`4 R_S R_L / (R_S + R_L)²`, which is `1` exactly for equal terminations. -/
theorem lowPassLadder_norm_sq_dc {V J : Fin 2 → ℂ}
    (h : (lowPassLadder secs).PhasorPortBehavior (ladderPorts secs) 0 V J) {E : ℂ} {RS RL : ℝ}
    (hS : V 0 = E - RS * J 0) (hL : V 1 = -(RL * J 1)) :
    ‖E‖ ^ 2 = (RS + RL) ^ 2 * ‖J 1‖ ^ 2 := by
  obtain ⟨hv, hj⟩ := lowPassLadder_dc h
  have hE : E = -((RS + RL : ℝ) : ℂ) * J 1 := by
    have : J 0 = -J 1 := by linear_combination hj
    rw [this] at hS
    push_cast
    linear_combination hv - hS + hL
  rw [hE, norm_mul, norm_neg, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs]

/-- The **DC check** of a transducer-gain requirement `G_T (0) ≤ g` for a ladder between `R_S`
and `R_L`: `g (R_S + R_L)² < 4 R_S R_L`. -/
@[expose] def ladderDCRefutes (RS RL g : ℚ) : Bool :=
  decide (g * (RS + RL) ^ 2 < 4 * RS * RL)

/-- **The equal-termination obstruction, as a negative certificate.** Unregistered step toward
#11877, after [Daniels1974] §16.3 and Ch. 3, p. 41. If `ladderDCRefutes` accepts
`R_S, R_L, g`, then no DC phasor solution of any ladder `lowPassLadder` (even order, series
inductor first) between `R_S` and `R_L`, driven by `E ≠ 0`, has transducer gain at most `g`
(`4 R_S R_L |J₁|² ≤ g |E|²`). For equal terminations the check accepts every `g < 1`: an even-order
Chebyshev or elliptic response, which requires the loss `1 + ε²` at DC (`g = 1 / (1 + ε²)`), has no
equally terminated realization as such a ladder. -/
theorem not_transducerGain_le_of_ladderDCRefutes {RS RL g : ℚ}
    (hchk : ladderDCRefutes RS RL g = true) {V J : Fin 2 → ℂ}
    (h : (lowPassLadder secs).PhasorPortBehavior (ladderPorts secs) 0 V J) {E : ℂ}
    (hE : E ≠ 0) (hS : V 0 = E - (RS : ℝ) * J 0) (hL : V 1 = -((RL : ℝ) * J 1)) :
    ¬ 4 * (RS : ℝ) * RL * ‖J 1‖ ^ 2 ≤ g * ‖E‖ ^ 2 := by
  have hn := lowPassLadder_norm_sq_dc h hS hL
  have hchk' : (g : ℝ) * (RS + RL) ^ 2 < 4 * RS * RL := by
    simp only [ladderDCRefutes, decide_eq_true_eq] at hchk
    exact_mod_cast hchk
  have hJ : 0 < ‖J 1‖ ^ 2 := by
    have : 0 < ‖E‖ ^ 2 := by positivity
    rcases (sq_nonneg ‖J 1‖).lt_or_eq with h' | h'
    · exact h'
    · rw [← h', mul_zero] at hn
      linarith
  rw [hn]
  intro hle
  nlinarith

/-- **For equal terminations, DC is the transmission maximum of `lowPassLadder`.** Between equal
resistances `R`, every DC solution of a series-inductor-first even-order LC low-pass ladder
transmits the available power, `4 R² |J₁ (0)|² = |E|²`, and at every frequency `ω` no solution
transmits more, `4 R² |J₁ (ω)|² ≤ |E|²` (from `Netlist.PhasorPortBehavior.powerBalance`). -/
theorem lowPassLadder_dc_max (hc : (lowPassLadder secs).isLC = true) {R : ℝ} {E : ℂ}
    {V J : Fin 2 → ℂ} (h : (lowPassLadder secs).PhasorPortBehavior (ladderPorts secs) 0 V J)
    (hS : V 0 = E - R * J 0) (hL : V 1 = -(R * J 1)) {ω : ℝ} {V' J' : Fin 2 → ℂ}
    (h' : (lowPassLadder secs).PhasorPortBehavior (ladderPorts secs) (ω * I) V' J')
    (hS' : V' 0 = E - R * J' 0) (hL' : V' 1 = -(R * J' 1)) :
    4 * R * R * ‖J 1‖ ^ 2 = ‖E‖ ^ 2 ∧ 4 * R * R * ‖J' 1‖ ^ 2 ≤ ‖E‖ ^ 2 := by
  refine ⟨?_, ?_⟩
  · rw [lowPassLadder_norm_sq_dc h hS hL]
    ring
  · have := h'.powerBalance hc hS' hL'
    nlinarith [sq_nonneg ‖E - 2 * R * J' 0‖]

/-! ### Witnesses -/

/-- One section (`1 H`, `1 F`) between `1 Ω` terminations, driven by `E = 2`, has the DC solution
`J₀ = 1`, `J₁ = -1`, `V₀ = V₁ = 1`: the DC hypotheses are satisfiable. -/
private example :
    (lowPassLadder [⟨1, 1⟩]).PhasorPortBehavior (ladderPorts [⟨1, 1⟩]) 0 ![1, 1] ![1, -1] := by
  refine ⟨![1, 1, 1, -1], ![1, 0, 1, -1], ⟨fun k => ?_, fun b => ?_⟩, fun k => ?_⟩
  · have hsum (f : Fin ((lowPassLadder [⟨1, 1⟩]).withPorts
        (ladderPorts [⟨1, 1⟩])).branches.length → ℂ) :
        ∑ b, f b = f (0 : Fin 4) + f (1 : Fin 4) + f (2 : Fin 4) + f (3 : Fin 4) :=
      Fin.sum_univ_four f
    fin_cases k <;> rw [hsum] <;>
      simp +decide [lowPassLadder, ladderBranch, ladderPorts, Branch.incidence, portNode]
  · fin_cases b
    · change (1 : ℂ) - 1 = 0 * ((1 : ℚ) : ℂ) * 1
      push_cast
      ring
    · change (0 : ℂ) = 0 * ((1 : ℚ) : ℂ) * (1 - 0)
      push_cast
      ring
    · change (1 : ℂ) = ((1 : ℚ) : ℂ) * (1 - 0)
      push_cast
      ring
    · change (-1 : ℂ) = ((1 : ℚ) : ℂ) * (-1 - 0)
      push_cast
      ring
  · fin_cases k
    · change (1 : ℂ) = 1 - 0 ∧ (1 : ℂ) = 1
      norm_num
    · change (1 : ℂ) = 1 - 0 ∧ (-1 : ℂ) = -1
      norm_num

/-- A second-order Chebyshev response with `ε² = 1/4` (about `0.97 dB` of ripple) needs
`G_T (0) = 4/5`; no DC solution of a series-inductor-first even-order LC low-pass ladder between
equal `1 Ω` terminations has it. -/
private example {secs : List LadderSection} {V J : Fin 2 → ℂ}
    (h : (lowPassLadder secs).PhasorPortBehavior (ladderPorts secs) 0 V J) {E : ℂ} (hE : E ≠ 0)
    (hS : V 0 = E - ((1 : ℚ) : ℝ) * J 0) (hL : V 1 = -(((1 : ℚ) : ℝ) * J 1)) :
    ¬ 4 * ((1 : ℚ) : ℝ) * ((1 : ℚ) : ℝ) * ‖J 1‖ ^ 2 ≤ ((4 / 5 : ℚ) : ℝ) * ‖E‖ ^ 2 :=
  not_transducerGain_le_of_ladderDCRefutes (by decide +kernel) h hE hS hL

/-- The hypotheses of `not_transducerGain_le_of_ladderDCRefutes` are jointly satisfiable: for the
one-section ladder above, `E = 2`, `R_S = R_L = 1`, the DC solution `V = (1, 1)`, `J = (1, -1)`
satisfies the terminations, `E ≠ 0`, and the ladder is lossless. -/
private example : (lowPassLadder [⟨1, 1⟩]).isLC = true ∧
    (![1, 1] : Fin 2 → ℂ) 0 = 2 - ((1 : ℚ) : ℝ) * (![1, -1] : Fin 2 → ℂ) 0 ∧
    (![1, 1] : Fin 2 → ℂ) 1 = -(((1 : ℚ) : ℝ) * (![1, -1] : Fin 2 → ℂ) 1) ∧ (2 : ℂ) ≠ 0 :=
  ⟨by decide, by norm_num, by norm_num, two_ne_zero⟩

end Netlist

end Cslib.Electrical
