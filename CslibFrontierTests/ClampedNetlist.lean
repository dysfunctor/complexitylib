/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests of the certificates for circuits with one clamp)

import CslibFrontier.Languages.Electrical.ClampedNetlist
import CslibFrontier.Languages.Electrical.NetlistText
import CslibFrontier.Tactic.DecideParse
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Tests for circuits with one clamp

The circuits and their values are invented. Each is read from netlist text, and its certificate, the
output of an untrusted generator, is checked by the kernel (`decide +kernel`).

* **A two-stage amplifier** (`ampText`, three capacitors, negative feedback through a filter) whose
  output is clamped: any two trajectories with the same input approach each other at `400` per
  second. The rate is low because a clamp that holds the output opens the feedback loop, and the
  first stage alone has a time constant of 1 ms.
* **A clamp at a node without a capacitor** (`rcText`), where the clamp voltage depends on the clamp
  current at once. The circuit has trajectories: with a 1 kΩ resistor as the clamp,
  `rc_trajectory` is one that is not constant.
* **Rejections**: a wrong storage matrix, two changed rates (`0`, and one above that of the
  unclamped circuit) with the old witnesses, and a certificate for another node.
* **The new input port** (`dangling`): a netlist with a source that refers to an input port it does
  not have. The clamp's port would take that number, so the netlist is rejected, although its
  clamped version is well formed and every other condition of the certificate holds.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.ClampedNetlist

open Set Cslib.LinearAlgebra Cslib.Electrical Cslib.Electrical.Text

/-! ### A two-stage amplifier with a clamped output -/

/-- Two transconductance stages; the output is fed back through a 1 kΩ, 1 nF filter. -/
def ampText : String := "Two-stage amplifier with filtered feedback
Vin in 0 dc 0 ac 1
G1 0 a in fb 1m
R1 a 0 100k
C1 a 0 10n
G2 0 out a 0 1m
R2 out 0 2k
C2 out 0 100p
Rf out fb 1k
Cf fb 0 1n
.end
"

/-- The netlist of `ampText`: the nodes are `in`, `a`, `fb`, `out`. -/
def amp : Netlist where
  nodes := 4
  inputs := 1
  branches := [⟨1, 0, .voltageSource 0 (some 0)⟩, ⟨0, 2, .vccs (1 / 1000) 1 3⟩,
    ⟨2, 0, .resistor 100000⟩, ⟨2, 0, .capacitor (1 / 100000000)⟩, ⟨0, 4, .vccs (1 / 1000) 2 0⟩,
    ⟨4, 0, .resistor 2000⟩, ⟨4, 0, .capacitor (1 / 10000000000)⟩, ⟨4, 3, .resistor 1000⟩,
    ⟨3, 0, .capacitor (1 / 1000000000)⟩]

example : parse ampText = .ok ⟨amp, [], ["in", "a", "fb", "out"].map String.toList,
    ["Vin", "G1", "R1", "C1", "G2", "R2", "C2", "Rf", "Cf"].map String.toList⟩ := by decide_parse

/-- The certificate for a clamp from `out` to the ground. -/
def ampCert : ClampCert where
  dec := {
    k := 3
    r := 11
    T := [[(7, 1)], [(12, 1)], [(10, 1)], [(0, 1)], [(1, 1)], [(2, 1)], [(3, 1)], [(4, 1)],
      [(5, 1)], [(8, 1)], [(13, 1)], [(11, 1)], [(9, 1)], [(6, 1)]]
    Tᵢ := [[(3, 1)], [(4, 1)], [(5, 1)], [(6, 1)], [(7, 1)], [(8, 1)], [(13, 1)], [(0, 1)],
      [(9, 1)], [(12, 1)], [(2, 1)], [(11, 1)], [(1, 1)], [(10, 1)]]
    U := [[(7, 1)], [(0, 1)], [(1, 1)], [(2, 1)], [(3, 1)], [(8, 1)], [(13, 1)], [(4, 1)],
      [(9, 1)], [(12, 1)], [(6, 1)], [(11, 1)], [(5, 1)], [(10, 1)]]
    Uᵢ := [[(1, 1)], [(2, 1)], [(3, 1)], [(4, 1)], [(7, 1)], [(12, 1)], [(10, 1)], [(0, 1)],
      [(5, 1)], [(8, 1)], [(13, 1)], [(11, 1)], [(9, 1)], [(6, 1)]]
    LE := [[(0, 1)], [(1, 1)], [(2, 1)]]
    UE := [[(0, 1 / 100000000)], [(1, 1 / 1000000000)], [(2, 1 / 10000000000)]]
    LF := [[(0, 1)], [(1, 1)], [(2, 1)], [(3, 1)], [(4, 1)], [(4, -1 / 1000), (5, 1)], [(6, 1)],
      [(7, 1)], [(8, 1)], [(9, 1)], [(10, 1)]]
    UF := [[(0, -1)], [(1, -1), (5, 1), (10, -1)], [(2, -1), (8, 1)],
      [(3, -1), (6, 1), (7, -1), (8, -1), (9, -1)], [(4, -1)], [(5, -1)], [(6, -1)], [(7, -1)],
      [(8, -1000)], [(9, -2000)], [(10, -100000)]]
    K := [[], [(0, 1 / 100000), (1, 1 / 1000)], [(1, 1 / 1000), (2, -1 / 1000)],
      [(0, -1 / 1000), (1, -1 / 1000), (2, 3 / 2000)], [], [(1, 1 / 1000)], [(0, -1 / 1000)], [],
      [(1, 1 / 1000), (2, -1 / 1000)], [(2, -1 / 2000)], [(0, -1 / 100000)]]
    A := [[-1000, -100000, 0], [0, -1000000, 1000000], [10000000, 10000000, -15000000]] }
  real := {
    W := [[], [(0, -1 / 1000)], [], [(1, 1)], [(0, -1)], [(0, -1 / 1000)], [], [(1, -1)], [], [],
      []]
    B := [[(0, 100000)], [], [(1, -10000000000)]] }
  rate := 400
  storage := {
    P := [[5 / 536870912, -1 / 1073741824, 0], [-1 / 1073741824, 11 / 4294967296, 0],
      [0, 0, 1 / 10000000000]]
    storage := ⟨[[1], [-1 / 10, 1], [0, 0, 1]],
      [5 / 536870912, 53 / 21474836480, 1 / 10000000000]⟩
    lmi := ⟨[[1], [-1 / 60, 1], [-96018 / 15625, -3585910176 / 4966684375, 1], [0, 0, 0, 1]],
      [375 / 33554432, 7946695 / 1610612736, 30962130799843 / 5207946035200000000, 0]⟩ }

theorem ampCert_check : ampCert.check amp 4 0 = true := by decide +kernel

/-- **Pairwise exponential convergence of the amplifier** at `400` per second, whatever
nondecreasing law the clamp at its output follows. -/
theorem amp_settles : amp.SettlesWithClamp 4 0 400 := by
  simpa [ampCert] using ClampCert.settlesWithClamp_of_check ampCert_check

/-- A storage matrix with one wrong entry is rejected. -/
example : ({ ampCert with storage := { ampCert.storage with
    P := [[5 / 536870912, 0, 0], [0, 11 / 4294967296, 0], [0, 0, 1 / 10000000000]] } } :
    ClampCert).check amp 4 0 = false := by decide +kernel

/-- The certificate for a clamp at `out` is rejected for a clamp at `fb`. -/
example : ampCert.check amp 3 0 = false := by decide +kernel

/-! ### A clamp at a node without a capacitor -/

/-- Two 1 kΩ resistors in series from the source to a 1 nF capacitor; the clamp is at `m`. -/
def rcText : String := "Filter with a node without a capacitor
Vin in 0 dc 0 ac 1
R1 in m 1k
R2 m out 1k
C1 out 0 1n
.end
"

/-- The netlist of `rcText`: the nodes are `in`, `m`, `out`. -/
def rc : Netlist where
  nodes := 3
  inputs := 1
  branches := [⟨1, 0, .voltageSource 0 (some 0)⟩, ⟨1, 2, .resistor 1000⟩, ⟨2, 3, .resistor 1000⟩,
    ⟨3, 0, .capacitor (1 / 1000000000)⟩]

example : parse rcText = .ok ⟨rc, [], ["in", "m", "out"].map String.toList,
    ["Vin", "R1", "R2", "C1"].map String.toList⟩ := by
  decide_parse

/-- The certificate for a clamp from `m` to the ground. -/
def rcCert : ClampCert where
  dec := {
    k := 1
    r := 7
    T := [[(6, 1)], [(0, 1)], [(2, 1)], [(3, 1)], [(7, 1)], [(1, 1)], [(4, 1)], [(5, 1)]]
    Tᵢ := [[(1, 1)], [(5, 1)], [(2, 1)], [(3, 1)], [(6, 1)], [(7, 1)], [(0, 1)], [(4, 1)]]
    U := [[(3, 1)], [(6, 1)], [(0, 1)], [(1, 1)], [(5, 1)], [(7, 1)], [(2, 1)], [(4, 1)]]
    Uᵢ := [[(2, 1)], [(3, 1)], [(6, 1)], [(0, 1)], [(7, 1)], [(4, 1)], [(1, 1)], [(5, 1)]]
    LE := [[(0, 1)]]
    UE := [[(0, 1 / 1000000000)]]
    LF := [[(0, 1)], [(1, 1)], [(2, 1)], [(3, 1)], [(3, 1), (4, 1)],
      [(2, -1), (4, -1000), (5, 1)], [(5, -1), (6, 1)]]
    UF := [[(0, -1), (4, -1)], [(1, -1), (6, 1)], [(2, -1)], [(3, -1)], [(4, 1), (6, -1)],
      [(5, -1), (6, -1000)], [(6, -2000)]]
    K := [[(0, -1 / 2000)], [(0, 1 / 2000)], [], [], [(0, 1 / 2000)], [(0, -1 / 2)],
      [(0, 1 / 2000)]]
    A := [[-500000]] }
  real := {
    W := [[(0, 1 / 2000), (1, 1 / 2)], [(0, -1 / 2000), (1, 1 / 2)], [(0, -1)], [(1, -1)],
      [(0, -1 / 2000), (1, -1 / 2)], [(0, -1 / 2), (1, 500)], [(0, -1 / 2000), (1, 1 / 2)]]
    B := [[(0, 500000), (1, -500000000)]] }
  rate := 200000
  storage := {
    P := [[33 / 17179869184]]
    storage := ⟨[[1]], [33 / 17179869184]⟩
    lmi := ⟨[[1], [123594772 / 309375, 1]],
      [309375 / 268435456, 4235721970891751 / 5190451200000]⟩ }

theorem rcCert_check : rcCert.check rc 2 0 = true := by decide +kernel

theorem rc_settles : rc.SettlesWithClamp 2 0 200000 := by
  simpa [rcCert] using ClampCert.settlesWithClamp_of_check rcCert_check

/-- The witnesses for another rate: `0`, and one above the `500000` per second of the circuit
without the clamp. -/
example : ({ rcCert with rate := 0 } : ClampCert).check rc 2 0 = false := by decide +kernel
example : ({ rcCert with rate := 600000 } : ClampCert).check rc 2 0 = false := by decide +kernel

/-- **A trajectory that is not constant**: with a 1 kΩ resistor as the clamp and the source at zero,
the capacitor discharges from 3 V with `1500` ns as its time constant. -/
theorem rc_trajectory : rc.IsClampedTrajectoryOn 2 0 (fun _ v => v / 1000) 0
    (fun t => ![0, Real.exp (-(2000000 / 3 * t)), 3 * Real.exp (-(2000000 / 3 * t))])
    (fun t => ![Real.exp (-(2000000 / 3 * t)) / 1000, -Real.exp (-(2000000 / 3 * t)) / 1000,
      -2 * Real.exp (-(2000000 / 3 * t)) / 1000, -2 * Real.exp (-(2000000 / 3 * t)) / 1000,
      Real.exp (-(2000000 / 3 * t)) / 1000]) (Ici 0) := by
  constructor
  · intro t _ k
    refine (Fin.sum_univ_five _).trans ?_
    fin_cases k <;> simp [rc, Netlist.withClamp, Branch.incidence] <;> ring
  · intro t _ b
    have h := (((hasDerivAt_id t).const_mul (2000000 / 3 : ℝ)).fun_neg.exp.const_mul 3)
    have h' := (h.congr_deriv (show _ = -(2 * Real.exp (-(2000000 / 3 * t))) / 1000 * 1000000000 by
      simp only [id]; ring)).hasDerivWithinAt (s := Ici 0)
    fin_cases b
    · simp [rc, Netlist.withClamp, Element.Law, potential, inputValue, Fin.snoc]
    · simp [rc, Netlist.withClamp, Element.Law, potential]
      ring
    · simp [rc, Netlist.withClamp, Element.Law, potential]
      ring
    · simpa [rc, Netlist.withClamp, Element.Law, potential] using h'
    · simp [rc, Netlist.withClamp, Element.Law, potential, inputValue, Fin.snoc]

/-! ### A dangling input reference -/

/-- `1 Ω` and `1 F` in parallel with a source that refers to the input port `0`. The netlist
declares no input ports. -/
def dangling : Netlist where
  nodes := 1
  inputs := 0
  branches := [⟨1, 0, .resistor 1⟩, ⟨1, 0, .capacitor 1⟩, ⟨1, 0, .currentSource 0 (some 0)⟩]

/-- A certificate for `dangling` with the clamp at its node, where both sources carry the clamp
current: the input matrix of the reduced system is `-2`, not `-1`. -/
def danglingCert : ClampCert where
  dec := {
    k := 1
    r := 4
    T := [[(2, 1)], [(0, 1)], [(1, 1)], [(3, 1)], [(4, 1)]]
    Tᵢ := [[(1, 1)], [(2, 1)], [(0, 1)], [(3, 1)], [(4, 1)]]
    U := [[(0, 1)], [(2, 1)], [(1, 1)], [(3, 1)], [(4, 1)]]
    Uᵢ := [[(0, 1)], [(2, 1)], [(1, 1)], [(3, 1)], [(4, 1)]]
    LE := [[(0, 1)]]
    UE := [[(0, 1)]]
    LF := [[(0, 1)], [(1, 1)], [(2, 1)], [(3, 1)]]
    UF := [[(0, -1), (1, -1), (2, -1), (3, -1)], [(1, -1)], [(2, -1)], [(3, -1)]]
    K := [[(0, 1)], [(0, -1)], [], []]
    A := [[-1]] }
  real := { W := [[(0, 2)], [], [(0, -1)], [(0, -1)]], B := [[(0, -2)]] }
  rate := 2 / 5
  storage := ⟨[[1 / 2]], ⟨[[1]], [1 / 2]⟩, ⟨[[1], [0, 1]], [3 / 5, 0]⟩⟩

/-- Only the check of `dangling` itself fails: the clamped netlist, the decoupling, its input data
and the matrix conditions pass. -/
example : let c := dangling.withClamp 1 0
    (dangling.check, c.check, danglingCert.dec.check c.size c.eSparse c.fSparse,
      danglingCert.real.check danglingCert.dec c.size c.eSparse c.fSparse c.gSparse,
      danglingCert.storage.storage.checkPosDef 1 danglingCert.storage.P,
      danglingCert.storage.lmi.checkPosSemidef 2
        ((danglingCert.model dangling 1 0).positiveRealRows danglingCert.storage.P)) =
      (false, true, true, true, true, true) := by decide +kernel

example : danglingCert.check dangling 1 0 = false := by decide +kernel

end CslibFrontierTests.ClampedNetlist
