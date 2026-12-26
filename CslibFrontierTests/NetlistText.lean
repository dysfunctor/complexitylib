/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.Control.Except
import CslibFrontier.Languages.Electrical.NetlistCertificate
import CslibFrontier.Languages.Electrical.PencilTransferFunction
import CslibFrontier.Tactic.DecideParse
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import CslibFrontier.Languages.Electrical.NetlistPrint
import CslibFrontier.Languages.Electrical.NetlistEdit
import CslibFrontier.Languages.Electrical.NetlistDecomposition

/-! # Tests for netlist text, printing, editing, subcircuits, and decomposition -/

set_option linter.privateModule false

namespace CslibFrontierTests.NetlistText

open Set Matrix Mathlib.Tactic.Matrix Cslib.LinearAlgebra Cslib.Electrical Cslib.Electrical.Text

/-- The message of a rejected text. -/
def errorOf : Except String ParsedNetlist → Option String
  | .ok _ => none
  | .error e => some e

/-! ### RC low-pass filter -/

/-- An RC low-pass filter, with node names of the form a schematic editor writes. -/
def rcText : String := ".title RC low-pass filter
* a comment line
V1 /in 0 dc 0 ac 1
R1 /in /out 1k
C1 /out 0 1u
.probe v /out
.end
"

/-- The netlist that `rcText` describes. -/
abbrev rcParsed : ParsedNetlist where
  netlist := { nodes := 2, inputs := 1
               branches := [⟨1, 0, .voltageSource 0 (some 0)⟩, ⟨1, 2, .resistor 1000⟩,
                 ⟨2, 0, .capacitor (1/1000000)⟩] }
  probes := [.voltage 2 0]
  nodeNames := ["/in".toList, "/out".toList]
  branchNames := ["V1".toList, "R1".toList, "C1".toList]

/-- **The reading of the text.** -/
theorem rcText_parse : parse rcText = .ok rcParsed := by
  decide_parse

/-- The certificate of `rcText`. -/
def rcCert : NetlistCert where
  dec := {
    k := 1
    r := 4
    T := [[(4, 1)], [(0, 1)], [(1, 1)], [(3, 1)], [(2, 1)]]
    Tᵢ := [[(1, 1)], [(2, 1)], [(4, 1)], [(3, 1)], [(0, 1)]]
    U := [[(4, 1)], [(0, 1)], [(1, 1)], [(3, 1)], [(2, 1)]]
    Uᵢ := [[(1, 1)], [(2, 1)], [(4, 1)], [(3, 1)], [(0, 1)]]
    LE := [[(0, 1)]]
    UE := [[(0, (1/1000000 : ℚ))]]
    LF := [[(0, 1)], [(1, 1)], [(2, 1)], [(3, 1)]]
    UF := [[(0, (-1)), (2, (-1))], [(1, (-1)), (2, 1)], [(2, (-1000)), (3, 1)], [(3, (-1))]]
    K := [[(0, (-1/1000 : ℚ))], [(0, (1/1000 : ℚ))], [(0, (1/1000 : ℚ))], []]
    A := [[-1000]] }
  real := { W := [[(0, (1/1000 : ℚ))], [(0, (-1/1000 : ℚ))], [(0, (-1/1000 : ℚ))], [(0, (-1))]]
            B := [[(0, 1000)]] }
  z₀ := [0, 0, 0, 0, 0]
  P := [[(1/2000 : ℚ)]]
  lyap := ⟨⟨[[1]], [(1/2000 : ℚ)]⟩, ⟨[[1]], [1]⟩⟩

/-- **The certificate is accepted against the text.** -/
theorem rcText_check : checkText rcText rcCert = true := by decide +kernel

/-- The end-to-end guarantee for the circuit described by `rcText`. -/
example := exists_parse_of_checkText rcText_check

/-- The certificate is accepted for the netlist that `rcText` describes. -/
theorem rcCert_check : rcCert.check rcParsed.netlist = true := by
  simpa only [checkText, rcText_parse] using rcText_check

/-- **The transfer function from the pencil.** On the closed right half-plane, the pencil
`s E - F` of the circuit described by `rcText` is invertible and the checked realization has the
transfer function `H (s E - F)⁻¹ G` of the modified nodal equations. -/
example {s : ℂ} (hs : 0 ≤ s.re) := NetlistCert.transferFunction_eq rcCert_check rcParsed.probes hs

/-! ### The impulse response of the RC filter described by the text -/

/-- The computed output rows of the realization of `rcText`: `C = 1`, `D = 0`. -/
theorem rc_outputRows :
    eqSparse (SparseRealizationCert.outputRows rcCert.dec
        (rcParsed.netlist.probeSparse rcParsed.probes)) [[(0, 1)]] = true ∧
      eqSparse (rcCert.real.feedthroughRows rcCert.dec
        (rcParsed.netlist.probeSparse rcParsed.probes)) [] = true := by
  decide +kernel

/-- **The checked realization of the RC filter** described by `rcText`: `A = -1000`,
`B = 1000`, `C = 1`, `D = 0`. -/
theorem rc_realization :
    rcParsed.netlist.sparseRealization rcCert.dec rcCert.real rcParsed.probes =
      ⟨of fun _ _ => -1000, of fun _ _ => 1000, of fun _ _ => 1, 0⟩ := by
  have hk : rcCert.dec.k = 1 := rfl
  have h0 : ∀ j : Fin rcCert.dec.k, j.val = 0 := fun j => by have := j.is_lt; omega
  simp only [Netlist.sparseRealization, realOfSparse_eq_of_eqSparse rc_outputRows.1,
    realOfSparse_eq_of_eqSparse rc_outputRows.2]
  congr 1 <;> ext i j
  · simp only [realOfRows, map_apply, of_apply, ofLists_apply, ofList_apply, h0]
    norm_num [rcCert]
  · simp only [realOfSparse, map_apply, ofSparse_apply, of_apply, h0]
    simp [rcCert, sparseGet_cons]
  · simp [ofSparse_apply, sparseGet_cons, h0]
  · simp [ofSparse_apply]

/-- **The impulse response of the RC filter** described by `rcText`:
`h t = 1000 e^{-1000 t}` for `t ≥ 0`, with no direct feedthrough. -/
theorem rc_responseKernel {t : ℝ} (ht : 0 ≤ t) :
    (rcParsed.netlist.sparseRealization rcCert.dec rcCert.real rcParsed.probes).responseKernel t
      = of fun _ _ => 1000 * Real.exp (-1000 * t) := by
  have hk : Fintype.card (Fin rcCert.dec.k) = 1 := rfl
  rw [rc_realization, LTISystem.responseKernel_eq_of_hasDerivWithinAt
    (X := fun τ => of fun _ _ => 1000 * Real.exp (-1000 * τ)) _ _ ht]
  · ext o j
    simp [Matrix.mul_apply, hk]
  · intro j τ _
    refine (hasDerivAt_pi.2 fun l => ?_).hasDerivWithinAt
    have h := ((hasDerivAt_id τ).const_mul (-1000)).exp.const_mul 1000
    simp only [id, mul_one] at h
    convert h using 1
    · funext y
      simp
    · rw [show ∀ v : Fin rcCert.dec.k → ℝ, ((of fun _ _ => (-1000 : ℝ)) *ᵥ v) l =
        ∑ x, -1000 * v x from fun v => rfl]
      simp only [of_apply, transpose_apply, Finset.sum_const, Finset.card_univ, hk, one_smul]
      ring
  · ext i j
    simp

/-- **The zero-state response of the circuit described by `rcText`**, from the acceptance of
its certificate against the text: for every input `u` continuous on `[0, ∞)` and every
trajectory whose capacitor starts uncharged, the output voltage `v(/out)` is
`∫₀ᵗ 1000 e^{-1000 (t - s)} u s ds`. -/
example {u : ℝ → Fin rcParsed.netlist.inputs → ℝ} (hu : ContinuousOn u (Ici 0))
    {φ : ℝ → Fin rcParsed.netlist.nodes → ℝ} {i : ℝ → Fin rcParsed.netlist.branches.length → ℝ}
    (h : rcParsed.netlist.IsTrajectoryOn u φ i (Ici 0)) (h₀ : φ 0 1 = 0) {t : ℝ}
    (ht : 0 ≤ t) :
    (fun o => (rcParsed.probes.get o).eval (φ t) (i t)) =
      ∫ s in 0..t, (of fun _ _ => 1000 * Real.exp (-1000 * (t - s)) :
        Matrix (Fin 1) (Fin 1) ℝ) *ᵥ u s := by
  have g := guarantee_of_checkText_of_parse rcText_parse rcText_check
  have hx : realOfSparse rcCert.dec.k rcParsed.netlist.size rcCert.dec.Uᵢ *ᵥ
      (Fin.append (φ 0) (i 0) - realOfList rcParsed.netlist.size rcCert.z₀) = 0 := by
    funext l
    have hl : l.val = 0 := by have := l.is_lt; change _ < 1 at this; omega
    simp only [mulVec, dotProduct, realOfSparse, map_apply, ofSparse_apply, Pi.zero_apply]
    rw [Finset.sum_eq_single (⟨1, by decide⟩ : Fin rcParsed.netlist.size)]
    · simp [rcCert, hl, sparseGet_cons, Fin.append, Fin.addCases, h₀, realOfList,
        ofList_apply, Netlist.size]
    · intro j _ hj
      have hj' : j.val ≠ 1 := fun h => hj (Fin.ext h)
      simp [rcCert, hl, sparseGet_cons, Ne.symm hj']
    · simp
  have := g.2.2.2 u hu φ i h hx t ht
  have hz : (fun o => (rcParsed.probes.get o).eval
      (fun j => realOfList rcParsed.netlist.size rcCert.z₀ (Fin.castAdd _ j))
      (fun b => realOfList rcParsed.netlist.size rcCert.z₀ (Fin.natAdd _ b))) = 0 := by
    funext o
    fin_cases o
    simp [rcCert, Probe.eval, potential, realOfList, ofList_apply, Netlist.size]
  rw [hz, sub_zero, rc_realization, zero_mulVec, zero_add] at this
  rw [this]
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [Set.uIcc_of_le ht] at hs
  rw [← rc_realization, rc_responseKernel (sub_nonneg.2 hs.2)]
  rfl

/-! ### RLC low-pass filter -/

/-- An RLC low-pass filter with node names of the form a schematic editor writes. -/
def lpText : String := ".title RLC low-pass filter
V1 /in 0 dc 0 ac 1
R1 /in Net-_R1-Pad2_ 1k
L1 Net-_R1-Pad2_ /out 10m
C1 /out 0 100n
.probe v /out 0
.probe i L1
.end
"

/-- The certificate of `lpText`. -/
def lpCert : NetlistCert where
  dec := {
    k := 2
    r := 5
    T := [[(5, 1)], [(6, 1)], [(0, 1)], [(1, 1)], [(2, 1)], [(3, 1)], [(4, 1)]]
    Tᵢ := [[(2, 1)], [(3, 1)], [(4, 1)], [(5, 1)], [(6, 1)], [(0, 1)], [(1, 1)]]
    U := [[(5, 1)], [(6, 1)], [(1, 1)], [(2, 1)], [(3, 1)], [(0, 1)], [(4, 1)]]
    Uᵢ := [[(5, 1)], [(2, 1)], [(3, 1)], [(4, 1)], [(6, 1)], [(0, 1)], [(1, 1)]]
    LE := [[(0, 1)], [(1, 1)]]
    UE := [[(0, (1/100 : ℚ))], [(1, (1/10000000 : ℚ))]]
    LF := [[(0, 1)], [(1, 1)], [(2, 1)], [(3, 1)], [(1, (-1000)), (3, (-1)), (4, 1)]]
    UF := [[(0, (-1)), (1, (-1))], [(1, 1)], [(2, (-1))], [(3, (-1))], [(4, (-1))]]
    K := [[(0, 1)], [(0, (-1))], [(0, (-1))], [], [(0, 1000)]]
    A := [[-100000, -100], [10000000, 0]] }
  real := { W := [[], [], [], [(0, (-1))], [(0, (-1))]], B := [[(0, 100)], []] }
  z₀ := [0, 0, 0, 0, 0, 0, 0]
  P := [[(1/2 : ℚ), (2621/524288 : ℚ)], [(2621/524288 : ℚ),
    (3691/67108864 : ℚ)]]
  lyap := ⟨⟨[[1], [(2621/262144 : ℚ), 1]], [(1/2 : ℚ),
    (689527/137438953472 : ℚ)]⟩,
  ⟨[[1], [(-1799/352000 : ℚ), 1]], [(34375/2048 : ℚ), (7377499599/7381975040 : ℚ)]⟩⟩

/-- **The certificate is accepted against the text.** -/
theorem lpText_check : checkText lpText lpCert = true := by decide +kernel

/-- The end-to-end guarantee for the circuit described by `lpText`. -/
example := exists_parse_of_checkText lpText_check

/-! ### Rejections -/

/-- Another resistance: the certificate is not accepted. -/
example : checkText ".title RC low-pass filter
V1 /in 0 dc 0 ac 1
R1 /in /out 2k
C1 /out 0 1u
.probe v /out
.end
" rcCert = false := by decide +kernel

/-- Another node for the capacitor: the certificate is not accepted. -/
example : checkText ".title RC low-pass filter
V1 /in 0 dc 0 ac 1
R1 /in /out 1k
C1 /in 0 1u
.probe v /out
.end
" rcCert = false := by decide +kernel

/-- A removed line: the certificate is not accepted. -/
example : checkText ".title RC low-pass filter
V1 /in 0 dc 0 ac 1
C1 /out 0 1u
.probe v /out
.end
" rcCert = false := by decide +kernel

/-- A corrupted certificate: another reduced state matrix. -/
example : checkText rcText { rcCert with dec := { rcCert.dec with A := [[-999]] } } = false := by
  decide +kernel

/-- A corrupted certificate: another input matrix. -/
example : checkText rcText { rcCert with real := { rcCert.real with B := [[(0, 999)]] } } =
    false := by
  decide +kernel

/-- Unsupported elements, directives and syntax are rejected by the reader. -/
example : errorOf (parse "t\nD1 a 0 dmod\n.end\n") = some "unsupported element: D1" := by
  decide +kernel
example : errorOf (parse "t\nX1 a 0 opamp\n.end\n") = some "unsupported element: X1" := by
  decide +kernel
example : errorOf (parse "t\n.include models.lib\n.end\n") =
    some "unsupported directive: .include" := by
  decide +kernel
example : errorOf (parse "t\n.model dmod D\n.end\n") = some "unsupported directive: .model" := by
  decide +kernel
example : errorOf (parse "t\nR1 a 0 1k\n+ 2k\n.end\n") = some "unsupported element: +" := by
  decide +kernel
example : errorOf (parse "t\nR1 a GND 1k\n.end\n") = some "malformed nodes" := by decide +kernel
example : errorOf (parse "t\nR1 a 0 1k\nR2 A 0 1k\n.end\n")
    = some "node names that differ only in case" := by
  decide +kernel
example : errorOf (parse "t\nR1 a 0 1k\nr1 a 0 1k\n.end\n") = some "duplicate element names" := by
  decide +kernel
example : errorOf (parse "t\nR1 a 0 1kOhm\n.end\n") = some "malformed value: 1kOhm" := by
  decide +kernel
example : errorOf (parse "t\nV1 a 0 sin(0 1 1k)\n.end\n") = some "malformed source" := by
  decide +kernel
example : errorOf (parse "t\nV1 a 0 ac 2\n.end\n")
    = some "unsupported source: only `ac 1` input ports" := by
  decide +kernel
example : errorOf (parse "t\nV1 a 0 ac 1 90\n.end\n") = some "malformed source" := by
  decide +kernel
example : errorOf (parse "t\n.probe v b\nR1 a 0 1k\n.end\n") = some "probe of an unknown node" := by
  decide +kernel

/-! ### The boundaries of the grammar -/

/-- Accepted: comment lines (also indented), blank lines, trailing blanks, `\r\n` line ends, an
upper-case `.END`, blank lines after it, and a text ending without a newline. -/
example :
    (parse "t\r\n* comment\r\n  * indented comment\r\n\r\nR1 a 0 1k \t\r\n.END\r\n \n").toOption =
      (parse "t\nR1 a 0 1k\n.end").toOption := by
  decide +kernel
example : (parse "t\nR1 a 0 1k\n.end").toOption.isSome = true := by decide +kernel

/-- The first line is the title whatever it contains: here the netlist is empty. -/
example : (parse "R1 a 0 1k\n.end\n").toOption =
    some ⟨⟨0, 0, []⟩, [], [], []⟩ := by
  decide +kernel

/-- Rejected: no `.end` line (also for the empty text, whose only line is its title). -/
example : errorOf (parse "") = some "missing .end" := by decide +kernel
example : errorOf (parse ".end\n") = some "missing .end" := by decide +kernel
example : errorOf (parse "t\nR1 a 0 1k\n") = some "missing .end" := by decide +kernel

/-- Rejected: a `.end` line with more words, and nonblank lines after `.end`, including
comments and a second `.end`: nothing after the terminator is silently dropped. -/
example : errorOf (parse "t\nR1 a 0 1k\n.end junk\n") = some "malformed .end" := by
  decide +kernel
example : errorOf (parse "t\nR1 a 0 1k\n.end\nR2 a 0 1k\n") = some "text after .end" := by
  decide +kernel
example : errorOf (parse "t\nR1 a 0 1k\n.end\n* comment\n") = some "text after .end" := by
  decide +kernel
example : errorOf (parse "t\nR1 a 0 1k\n.end\n.end\n") = some "text after .end" := by
  decide +kernel

/-- Rejected: end-of-line comments, names with `~` or `//`, a `.title` line after the first,
`dc` without a value, and ngspice's own `.probe` syntax. -/
example : errorOf (parse "t\nR1 a 0 1k $ comment\n.end\n") = some "malformed element" := by
  decide +kernel
example : errorOf (parse "t\nR1 a 0 1k ; comment\n.end\n") = some "malformed element" := by
  decide +kernel
example : errorOf (parse "t\nR1 a //b 1k\n.end\n") = some "malformed nodes" := by
  decide +kernel
example : errorOf (parse "t\nR1 a ~b 1k\n.end\n") = some "malformed nodes" := by
  decide +kernel
example : errorOf (parse "t\nR1//x a 0 1k\n.end\n") = some "malformed name" := by
  decide +kernel
example : errorOf (parse "t\n.title other\n.end\n") = some "unsupported directive: .title" := by
  decide +kernel
example : errorOf (parse "t\nV1 a 0 dc\n.end\n") = some "malformed source" := by
  decide +kernel
example : errorOf (parse "t\nR1 a 0 1k\n.probe v(a)\n.end\n") = some "malformed probe" := by
  decide +kernel
example : errorOf (parse "t\nR1 a 0 1k\n.probe I(R1)\n.end\n") = some "malformed probe" := by
  decide +kernel

/-- Values: suffixes, exponents and fractions are exact; `1F` is `10⁻¹⁵`, as in SPICE. -/
example : (["4.7k", "2.5e-3meg", "100n", "1F", "-3", "1.5e2", "1e2k", "+0.25"].map
    fun s => value? s.toList) =
    [some 4700, some 2500, some (1/10000000), some (1/1000000000000000), some (-3), some 150,
      some 100000, some (1/4)] := by
  decide +kernel

/-- Values: a dot needs digits on both sides, an exponent needs digits, and suffixes other than
those of the grammar (`mil`, `a`) and units after a value are rejected. -/
example : (["1.e2", "1.", ".5", "1e", "1e+", "1mil", "1a", "1kOhm", "1..5", ""].map
    fun s => value? s.toList) = List.replicate 10 none := by
  decide +kernel

/-- Values: zero mantissas short-circuit to `some 0` across arbitrarily large exponents after
validating digits and scale suffixes, while malformed zero-mantissa literals are still rejected. -/
example :
    (["0", "-0", "+0.0", "0e0", "0e1", "0e40000000", "-0.000e40000000k", "+0.0e-40000000f"].map
      fun s => value? s.toList) = List.replicate 8 (some 0) ∧
    (["0e", "0e+", "0.e40000000", ".0e40000000", "0e40000000bad"].map
      fun s => value? s.toList) = List.replicate 5 none := by
  decide +kernel

end CslibFrontierTests.NetlistText

namespace CslibFrontierTests.NetlistPrint

open Cslib.Electrical Cslib.Electrical.Text CslibFrontierTests.NetlistText

theorem rcParsed_isPrintable : rcParsed.isPrintable = true := by decide +kernel

/-- The printed text of the RC filter. -/
example : print rcParsed = ".title netlist
V1 /in 0 dc 0 ac
R1 /in /out 1000
C1 /out 0 1e-6
.probe v /out 0
.end
" := by decide +kernel

/-- The round trip by evaluation. -/
example : parse (print rcParsed) = .ok rcParsed := by
  decide_parse

theorem rcPrint_check : checkText (print rcParsed) rcCert = true := by decide +kernel

/-- **The guarantee for the RC netlist itself**, from its printed text. -/
example : rcCert.Guarantee rcParsed :=
  guarantee_of_checkText_print rcParsed_isPrintable rcPrint_check

/-! ### Values -/

example : decExp 1000000000 = some 9 := by decide +kernel
example : decExp (2 ^ 64) = some 64 ∧ decExp (10 ^ 30) = some 30 ∧
    decExp (2 ^ 100 * 5 ^ 3) = some 100 ∧ decExp 3 = none ∧ decExp (10 ^ 9 * 7) = none := by
  decide +kernel

/-- A nanofarad value is written as `1e-9` and read back. -/
example : printValue (1 / 1000000000) = "1e-9".toList := by decide +kernel
example : value? (printValue (1 / 1000000000)) = some (1 / 1000000000) :=
  value?_printValue (by decide +kernel)

/-- The RC filter with `C = 1 nF`, printed and read back. -/
abbrev rcNano : ParsedNetlist := { rcParsed with netlist := { rcParsed.netlist with
    branches := [⟨1, 0, .voltageSource 0 (some 0)⟩, ⟨1, 2, .resistor 1000⟩,
      ⟨2, 0, .capacitor (1/1000000000)⟩] } }

theorem rcNano_isPrintable : rcNano.isPrintable = true := by decide +kernel

example : print rcNano = ".title netlist
V1 /in 0 dc 0 ac
R1 /in /out 1000
C1 /out 0 1e-9
.probe v /out 0
.end
" := by decide +kernel

example : parse (print rcNano) = .ok rcNano := by
  decide_parse

/-! ### Outside the normal form -/

/-- Not printable: node `2` appears before node `1`. -/
example : ({ rcParsed with netlist := { rcParsed.netlist with
    branches := [⟨2, 0, .voltageSource 0 (some 0)⟩, ⟨2, 1, .resistor 1000⟩,
      ⟨1, 0, .capacitor (1/1000000)⟩] } } : ParsedNetlist).isPrintable = false := by
  decide +kernel

/-- Not printable: `1/3` has no decimal expansion. -/
example : ({ rcParsed with netlist := { rcParsed.netlist with
    branches := [⟨1, 0, .voltageSource 0 (some 0)⟩, ⟨1, 2, .resistor (1/3)⟩,
      ⟨2, 0, .capacitor (1/1000000)⟩] } } : ParsedNetlist).isPrintable = false := by
  decide +kernel

/-- Not printable: the resistor is named `C2`. -/
example : ({ rcParsed with branchNames := ["V1".toList, "C2".toList, "C1".toList] } :
    ParsedNetlist).isPrintable = false := by
  decide +kernel

end CslibFrontierTests.NetlistPrint

namespace CslibFrontierTests.NetlistEdit

open Cslib.Electrical Cslib.Electrical.Text CslibFrontierTests.NetlistText

/-! ### Opening and shorting -/

example : (Edit.open "C1".toList).text rcParsed = ".title netlist
V1 /in 0 dc 0 ac
R1 /in /out 1000
.probe v /out 0
.end
" := by decide +kernel

/-- The netlist read from the RC filter with `C1` open. -/
abbrev rcOpen : ParsedNetlist where
  netlist := { nodes := 2, inputs := 1
               branches := [⟨1, 0, .voltageSource 0 (some 0)⟩, ⟨1, 2, .resistor 1000⟩] }
  probes := [.voltage 2 0]
  nodeNames := ["/in".toList, "/out".toList]
  branchNames := ["V1".toList, "R1".toList]

theorem rcOpen_parse : parse ((Edit.open "C1".toList).text rcParsed) = .ok rcOpen :=
  Except.toOption_eq_some_iff.mp (by decide +kernel)

/-- The lines of the netlist read from the edited text are the edited lines. -/
example : toCards rcOpen = (Edit.open "C1".toList).apply (toCards rcParsed) :=
  (Edit.toCards_of_parse_text (by decide +kernel) rcOpen_parse).1

example : (Edit.short "R1".toList).text rcParsed = ".title netlist
V1 /in 0 dc 0 ac
C1 /in 0 1e-6
.probe v /in 0
.end
" := by decide +kernel

/-- Shorting a branch to the ground renames its other terminal to `0`. -/
example : (Edit.short "C1".toList).text rcParsed = ".title netlist
V1 /in 0 dc 0 ac
R1 /in 0 1000
.probe v 0 0
.end
" := by decide +kernel

/-! ### Changing a value -/

/-- `R1 = 2 kΩ`. -/
def rc2k : Edit := .setValue "R1".toList 2000

example : rc2k.text rcParsed = ".title netlist
V1 /in 0 dc 0 ac
R1 /in /out 2000
C1 /out 0 1e-6
.probe v /out 0
.end
" := by decide +kernel

/-- The certificate of the RC filter with `R1 = 2 kΩ` (from an untrusted generator). -/
def rc2kCert : NetlistCert where
  dec := {
    k := 1
    r := 4
    T := [[(4, 1)], [(0, 1)], [(1, 1)], [(3, 1)], [(2, 1)]]
    Tᵢ := [[(1, 1)], [(2, 1)], [(4, 1)], [(3, 1)], [(0, 1)]]
    U := [[(4, 1)], [(0, 1)], [(1, 1)], [(3, 1)], [(2, 1)]]
    Uᵢ := [[(1, 1)], [(2, 1)], [(4, 1)], [(3, 1)], [(0, 1)]]
    LE := [[(0, 1)]]
    UE := [[(0, (1/1000000 : ℚ))]]
    LF := [[(0, 1)], [(1, 1)], [(2, 1)], [(3, 1)]]
    UF := [[(0, (-1)), (2, (-1))], [(1, (-1)), (2, 1)], [(2, (-2000)), (3, 1)], [(3, (-1))]]
    K := [[(0, (-1/2000 : ℚ))], [(0, (1/2000 : ℚ))], [(0, (1/2000 : ℚ))], []]
    A := [[-500]] }
  real := { W := [[(0, (1/2000 : ℚ))], [(0, (-1/2000 : ℚ))], [(0, (-1/2000 : ℚ))], [(0, (-1))]]
            B := [[(0, 500)]] }
  z₀ := [0, 0, 0, 0, 0]
  P := [[(8589935/8589934592 : ℚ)]]
  lyap := ⟨⟨[[1]], [(8589935/8589934592 : ℚ)]⟩,
    ⟨[[1]], [(1073741875/1073741824 : ℚ)]⟩⟩

/-- The certificate is accepted against the edited text. -/
theorem rc2k_check : checkText (rc2k.text rcParsed) rc2kCert = true := by decide +kernel

/-- The edited circuit has the guarantee of `checkText`. -/
example : ∃ P, parse (rc2k.text rcParsed) = .ok P ∧ rc2kCert.Guarantee P :=
  exists_parse_of_checkText rc2k_check

/-- The original certificate is rejected against the edited text (the time constant changed). -/
example : checkText (rc2k.text rcParsed) rcCert = false := by decide +kernel

/-- `R1 = -1 Ω`: the text is read, but the netlist is not well formed. -/
abbrev rcNeg : ParsedNetlist where
  netlist := { nodes := 2, inputs := 1
               branches := [⟨1, 0, .voltageSource 0 (some 0)⟩, ⟨1, 2, .resistor (-1)⟩,
                 ⟨2, 0, .capacitor (1 / 1000000)⟩] }
  probes := [.voltage 2 0]
  nodeNames := ["/in".toList, "/out".toList]
  branchNames := ["V1".toList, "R1".toList, "C1".toList]

theorem rcNeg_parse : parse ((Edit.setValue "R1".toList (-1)).text rcParsed) = .ok rcNeg :=
  Except.toOption_eq_some_iff.mp (by decide +kernel)

/-- **`checkText` rejects the edited text with every certificate.** -/
example (cert : NetlistCert) :
    checkText ((Edit.setValue "R1".toList (-1)).text rcParsed) cert = false :=
  checkText_eq_false_of_check rcNeg_parse (by decide +kernel) cert

/-! ### Replacing an element line and bypassing a stage -/

example : (Edit.replace "C1".toList (.element "L1".toList ["/out".toList, ['0']] (1 / 1000)
    false)).text rcParsed = ".title netlist
V1 /in 0 dc 0 ac
R1 /in /out 1000
L1 /out 0 1e-3
.probe v /out 0
.end
" := by decide +kernel

/-- Bypassing the stage `R1`, `C1` wires `/out` to `/in`. -/
example : (Edit.bypass ["R1".toList, "C1".toList] "/in".toList "/out".toList).text rcParsed =
    ".title netlist
V1 /in 0 dc 0 ac
.probe v /in 0
.end
" := by decide +kernel

/-! ### Names -/

example : (Edit.open "C1".toList).Names (toCards rcParsed) = true := by decide +kernel
example : (Edit.open "C9".toList).Names (toCards rcParsed) = false := by decide +kernel

end CslibFrontierTests.NetlistEdit

namespace CslibFrontierTests.NetlistDecomposition

open Cslib.Electrical Cslib.Electrical.Text CslibFrontierTests.NetlistText

/-! ### RC low-pass filter -/

/-- The source and resistor of the RC filter, on the nodes `/in` and `/out`, with terminal
`/out`. -/
def rcSource : DecompositionPart where
  netlist := { nodes := 2, inputs := 1
               branches := [⟨1, 0, .voltageSource 0 (some 0)⟩, ⟨1, 2, .resistor 1000⟩] }
  terminals := [2]
  nodeMap := [1, 2]
  inputMap := [0]
  branchMap := [0, 1]

/-- The capacitor of the RC filter, on the node `/out`, which is its terminal. -/
def rcLoad : DecompositionPart where
  netlist := { nodes := 1, inputs := 0, branches := [⟨1, 0, .capacitor (1/1000000)⟩] }
  terminals := [1]
  nodeMap := [2]
  inputMap := []
  branchMap := [2]

/-- A decomposition of the RC filter, with the probe `v(/out)` read in the capacitor's part. -/
def rcDec : Decomposition where
  parts := [rcSource, rcLoad]
  probes := [⟨1, .voltage 1 0⟩]

/-- The decomposition is accepted for the netlist read from `rcText`. -/
theorem rcDec_check : rcDec.check rcParsed = true := by decide +kernel

/-- The decomposition is accepted for the netlist read from `rcText`, through the reading
`rcText_parse`. -/
example : (parse rcText).toOption.map (rcDec.check ·) = some true := by
  rw [rcText_parse]
  exact congrArg some rcDec_check

/-- The trajectories of the RC filter are the joins of its two parts. -/
example (u : ℝ → Fin 1 → ℝ) (Φ : ℝ → Fin 2 → ℝ) (I : ℝ → Fin 3 → ℝ) (s : Set ℝ) :
    rcParsed.netlist.IsTrajectoryOn u Φ I s ↔
      IsJoinOn rcDec.part 2 u Φ (rcDec.restrictPot Φ) (rcDec.restrictCur I) s :=
  Decomposition.isTrajectoryOn_iff_isJoinOn rcDec_check

/-- The probe may equally be read in the first part, where `/out` is local node `2`. -/
example : ({ rcDec with probes := [⟨0, .voltage 2 0⟩] } : Decomposition).check rcParsed = true := by
  decide +kernel

/-! ### RLC low-pass filter -/

/-- The inductor and capacitor of the RLC filter, on `Net-_R1-Pad2_` and `/out`, with terminal
`Net-_R1-Pad2_`. -/
def lpLoad : DecompositionPart where
  netlist := { nodes := 2, inputs := 0
               branches := [⟨1, 2, .inductor (1/100)⟩, ⟨2, 0, .capacitor (1/10000000)⟩] }
  terminals := [1]
  nodeMap := [2, 3]
  inputMap := []
  branchMap := [2, 3]

/-- A decomposition of the RLC filter: the source and resistor form the same part `rcSource` as in
the RC filter, on `/in` and `Net-_R1-Pad2_` with terminal `Net-_R1-Pad2_`. Both probes (`v(/out)`
and the current of `L1`) are read in the second part. -/
def lpDec : Decomposition where
  parts := [rcSource, lpLoad]
  probes := [⟨1, .voltage 2 0⟩, ⟨1, .current 0⟩]

/-- The decomposition is accepted for the netlist read from `lpText`. -/
theorem lpDec_check : (parse lpText).toOption.map (lpDec.check ·) = some true := by decide +kernel

/-! ### Rejections, with their messages -/

/-- A missing branch: the capacitor is left out. -/
example : Decomposition.validate rcParsed
    { rcDec with parts := [rcSource, { rcLoad with
        netlist := { rcLoad.netlist with branches := [] }, branchMap := [] }] } =
    some "missing branch C1" := by decide +kernel

/-- A duplicated branch: the source appears twice in the first part. -/
example : Decomposition.validate rcParsed
    { rcDec with parts := [{ rcSource with
        netlist := { rcSource.netlist with branches := rcSource.netlist.branches ++
          [⟨1, 0, .voltageSource 0 (some 0)⟩] }, branchMap := [0, 1, 0] }, rcLoad] } =
    some "duplicated branch V1" := by decide +kernel

/-- A non-injective node map. -/
example : Decomposition.validate rcParsed
    { rcDec with parts := [{ rcSource with nodeMap := [1, 1] }, rcLoad] } =
    some "part 0: node map is not injective" := by decide +kernel

/-- An undeclared shared node: `/out` is used by both parts but is not a terminal of the
first. -/
example : Decomposition.validate rcParsed
    { rcDec with parts := [{ rcSource with terminals := [] }, rcLoad] } =
    some "shared node /out is not a terminal of part 0" := by decide +kernel

/-- A non-terminal node used by two parts: `/out` is a terminal of neither. -/
example : Decomposition.validate rcParsed
    { rcDec with parts := [{ rcSource with terminals := [] }, { rcLoad with terminals := [] }] } =
    some "non-terminal node used by two parts: /out" := by decide +kernel

/-- A local branch that refers to a missing local node: the capacitor's ground terminal `0`
becomes `2`, beyond the part's single node. Without the well-formedness check of the part, the
renaming would send `2` to the ground and the branch would be accepted. -/
example : Decomposition.validate rcParsed
    { rcDec with parts := [rcSource, { rcLoad with
        netlist := { rcLoad.netlist with branches := [⟨1, 2, .capacitor (1/1000000)⟩] } }] } =
    some "part 1: a branch refers to a missing local node or input, or has a \
      nonpositive value" := by
  decide +kernel

/-- An input map that sends the source's port beyond the inputs of the netlist. -/
example : Decomposition.validate rcParsed
    { rcDec with parts := [{ rcSource with inputMap := [1] }, rcLoad] } =
    some "part 0: input map sends a port out of range" := by decide +kernel

/-- A probe assigned to a part that does not contain it: `v(/out)` is not the current of the
capacitor. -/
example : Decomposition.validate rcParsed { rcDec with probes := [⟨1, .current 0⟩] } =
    some "probe 0 is not in part 1" := by decide +kernel

/-- A current probe on a branch that its part does not have: the capacitor's part has one branch,
and the renaming alone would read branch `5` as the global branch `0`, the probe of `N`. -/
example : Decomposition.validate { rcParsed with probes := [.current 0] }
    { rcDec with probes := [⟨1, .current 5⟩] } = some "probe 0 is not in part 1" := by
  decide +kernel

/-! ### Scaling: one growing part -/

/-- An RC ladder of `n` sections: a source on node `1`, and for each section `k` a resistor from
node `k + 1` to node `k + 2` and a capacitor from node `k + 2` to the ground. Names are left
empty: they are used only in messages. -/
def ladder (n : ℕ) : ParsedNetlist where
  netlist := { nodes := n + 1, inputs := 1
               branches := ⟨1, 0, .voltageSource 0 (some 0)⟩ :: (List.range n).flatMap fun k =>
                 [⟨k + 1, k + 2, .resistor 1000⟩, ⟨k + 2, 0, .capacitor 1⟩] }
  probes := [.voltage (n + 1) 0]
  nodeNames := []
  branchNames := []

/-- The whole ladder as a single part, with every node a terminal, listed in decreasing order. -/
def ladderPart (n : ℕ) : DecompositionPart where
  netlist := (ladder n).netlist
  terminals := (List.range (n + 1)).reverse.map (· + 1)
  nodeMap := (List.range (n + 1)).map (· + 1)
  inputMap := [0]
  branchMap := List.range (2 * n + 1)

/-- The decomposition of the ladder into its single part. -/
def ladderDec (n : ℕ) : Decomposition where
  parts := [ladderPart n]
  probes := [⟨0, .voltage (n + 1) 0⟩]

/-- A ladder of `200` sections (`401` branches, `201` nodes and terminals) in one part. -/
example : (ladderDec 200).check (ladder 200) = true := by decide +kernel

end CslibFrontierTests.NetlistDecomposition
