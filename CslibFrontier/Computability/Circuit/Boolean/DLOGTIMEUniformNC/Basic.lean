/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.UniformAC0
public import CslibFrontier.Computability.Circuit.Boolean.UniformDepth
public import CslibFrontier.Computability.Circuit.Boolean.UniformTC0
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure

import CslibFrontier.Computability.Circuit.Encoding.LogSpace
import CslibFrontier.Computability.Circuit.FanIn
import CslibFrontier.Computability.Circuit.Topology
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.Linear
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FindCode
import CslibFrontier.Tactic.Degree
import CslibFrontier.Tactic.Space
import Mathlib.Tactic.IntervalCases

/-!
# Ruzzo `U_E` `DLOGTIME`-uniform `NC`, `AC`, `AC[q]`, and `TC` hierarchies

This module generalizes `DLOGTIMEUniformAC0` (`UniformAC0.lean`) and `DLOGTIMEUniformTC0`
(`UniformTC0.lean`) to arbitrary polylogarithmic depth exponents `i : ℕ` via the parametric class
`DLOGTIMEUniformDCL` over the library's canonical binary direct connection encoding
`encTC0DCLQuery`, defines Ruzzo's extended-connection (`U_E`) `DLOGTIME`-uniform `NCⁱ` hierarchy
(`NCECLQuery`, `extendedConnectionLanguage`, `DLOGTIMEUniformNC`) over the De Morgan basis
(informal attribution after [Ruzzo1981], [BarringtonImmermanStraubing1990], and [Vollmer1999];
full texts not inspected locally and section/definition locators not verified), establishes the
uniform basis embeddings (`DLOGTIMEUniformNC i ⊆ DLOGTIMEUniformAC i ⊆ DLOGTIMEUniformTC i` and
`DLOGTIMEUniformACMod q i`), and proves that every `DLOGTIME`-uniform class embeds into the
corresponding `L`-uniform class (`DLOGTIMEUniformNC i ⊆ LogspaceUniformNC i`,
`DLOGTIMEUniformAC i ⊆ LogspaceUniformAC i`, `DLOGTIMEUniformACMod q i ⊆ LogspaceUniformACMod q i`,
`DLOGTIMEUniformTC i ⊆ LogspaceUniformTC i`) via
`Circuit.computableInLogSpace_encCircuit_of_unaryOp_slots`.

## Main definitions

* `Cslib.Circuits.Boolean.DLOGTIMEUniformDCL`: parametric `DLOGTIME`-uniform polylogarithmic-depth
  class over binary direct connection queries `encTC0DCLQuery`.
* `Cslib.Circuits.Boolean.DLOGTIMEUniformAC`, `DLOGTIMEUniformACMod`, `DLOGTIMEUniformTC`:
  `DLOGTIME`-uniform `ACⁱ`, `ACⁱ[q]`, and `TCⁱ`.
* `Cslib.Circuits.Boolean.childWire`, `Cslib.Circuits.Boolean.walkWire`: single-step and
  path-indexed ancestor navigation in a fan-in-2 De Morgan circuit.
* `Cslib.Circuits.Boolean.NCECLQuery`, `Cslib.Circuits.Boolean.encNCECLQuery`,
  `Cslib.Circuits.Boolean.extendedConnectionLanguage`: Ruzzo `U_E` binary extended-connection
  query structure and language.
* `Cslib.Circuits.Boolean.DLOGTIMEUniformNC`: Ruzzo `U_E` `DLOGTIME`-uniform `NCⁱ`.

## Main results

* `Cslib.Circuits.Boolean.DLOGTIMEUniformDCL.mono`,
  `Cslib.Circuits.Boolean.DLOGTIMEUniformDCL.subset_polylogDepth`,
  `Cslib.Circuits.Boolean.DLOGTIMEUniformNC_mono`,
  `Cslib.Circuits.Boolean.DLOGTIMEUniformNC_subset_NC`: depth monotonicity and non-uniform
  inclusions.
* `Cslib.Circuits.Boolean.DLOGTIMEUniformAC_zero`, `DLOGTIMEUniformTC_zero`: exact coincidence
  with `DLOGTIMEUniformAC0` and `DLOGTIMEUniformTC0`.
* `Cslib.Circuits.Boolean.parity_mem_DLOGTIMEUniformACMod_two_zero`,
  `Cslib.Circuits.Boolean.headD_mem_DLOGTIMEUniformNC_zero`: concrete input-reading non-vacuity
  witnesses.
* `Cslib.Circuits.Boolean.DLOGTIMEUniformNC_subset_DLOGTIMEUniformAC`,
  `DLOGTIMEUniformAC_subset_DLOGTIMEUniformTC`,
  `DLOGTIMEUniformAC_subset_DLOGTIMEUniformACMod`: uniform basis embeddings.
* `Cslib.Circuits.Boolean.DLOGTIMEUniformNC_subset_LogspaceUniformNC`,
  `DLOGTIMEUniformAC_subset_LogspaceUniformAC`,
  `DLOGTIMEUniformACMod_subset_LogspaceUniformACMod`,
  `DLOGTIMEUniformTC_subset_LogspaceUniformTC`: `DLOGTIME`-uniformity implies `L`-uniformity.

## References

* [W. L. Ruzzo, *On Uniform Circuit Complexity*, JCSS 22(3):365–383][Ruzzo1981]
  (not inspected locally; section/definition locators not verified)
* [D. A. M. Barrington, N. Immerman, H. Straubing, *On Uniformity within NC¹*]
  [BarringtonImmermanStraubing1990]
  (not inspected locally; section/definition locators not verified)
* [H. Vollmer, *Introduction to Circuit Complexity*][Vollmer1999]
  (not inspected locally; section/definition locators not verified)
-/

public section

namespace Cslib.Circuits.Boolean

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity
open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeTM.ComputableInSpaceWithOutput

/-! ### Part 1: Parametric `DLOGTIME`-uniform `ACⁱ`, `ACⁱ[q]`, and `TCⁱ` -/

/-- Parametric **`DLOGTIME`-uniform polylogarithmic-depth circuit class** over a signature `σ`,
interpretation `I`, and binary direct-connection language `dcl`: polynomial gate count and fan-in,
depth `O((⌊log₂ n⌋ + 1) ^ i)`, and `dcl C ∈ DTIME encTC0DCLQuery id`. -/
@[expose] def DLOGTIMEUniformDCL {σ : Signature} (I : Interpretation σ Bool)
    (dcl : (∀ n, Circuit σ n 1) → Set TC0DCLQuery) (i : ℕ) : Set (Language Bool) :=
  {L | ∃ (C : ∀ n, Circuit σ n 1) (d : ℕ) (s : ℕ → ℕ),
    PolynomiallyBounded s ∧
    dcl C ∈ Complexity.DTIME encTC0DCLQuery id ∧
    ∀ n, (C n).Computes I (single (L.slice n)) ∧
      (C n).depth ≤ d * (Nat.log 2 n + 1) ^ i ∧ (C n).size ≤ s n ∧ (C n).FanInAtMost (s n)}

/-- `DLOGTIMEUniformDCL` is monotone in the depth exponent. -/
theorem DLOGTIMEUniformDCL.mono {σ : Signature} {I : Interpretation σ Bool}
    {dcl : (∀ n, Circuit σ n 1) → Set TC0DCLQuery} {i j : ℕ} (hij : i ≤ j) :
    DLOGTIMEUniformDCL I dcl i ⊆ DLOGTIMEUniformDCL I dcl j := by
  rintro L ⟨C, d, s, hs, hDCL, hC⟩
  exact ⟨C, d, s, hs, hDCL, fun n => ⟨(hC n).1,
    (hC n).2.1.trans (Nat.mul_le_mul_left d (Nat.pow_le_pow_right (by omega) hij)),
    (hC n).2.2.1, (hC n).2.2.2⟩⟩

/-- Forgetting `DLOGTIME` uniformity and fan-in yields `PolylogDepth`. -/
theorem DLOGTIMEUniformDCL.subset_polylogDepth {σ : Signature} {I : Interpretation σ Bool}
    {dcl : (∀ n, Circuit σ n 1) → Set TC0DCLQuery} (i : ℕ) :
    DLOGTIMEUniformDCL I dcl i ⊆ PolylogDepth I i := by
  rintro L ⟨C, d, s, hs, -, hC⟩
  exact PolylogDepth.mem_iff.2 ⟨d, s, hs, fun n => ⟨C n, (hC n).1, (hC n).2.1, (hC n).2.2.1⟩⟩

/-- **`DLOGTIME`-uniform `ACⁱ`** (after [BarringtonImmermanStraubing1990], [Vollmer1999];
locators not verified): polynomial-size/fan-in, `O((⌊log₂ n⌋ + 1) ^ i)`-depth single-output
`Unbounded.signature` circuit families whose binary direct connection language lies in
`Complexity.DTIME encTC0DCLQuery id`. -/
@[expose] def DLOGTIMEUniformAC (i : ℕ) : Set (Language Bool) :=
  DLOGTIMEUniformDCL Unbounded.interpretation ac0DirectConnectionLanguage i

/-- **`DLOGTIME`-uniform `ACⁱ[q]`**: polynomial-size/fan-in, `O((⌊log₂ n⌋ + 1) ^ i)`-depth
single-output `Unbounded.extSignature` circuit families (interpreted with `modGate q`) whose binary
direct connection language lies in `Complexity.DTIME encTC0DCLQuery id`.
(Note: moduli `q = 0` and `q = 1` are degenerate under `modGate q`; the intended modular-counting
regime is `q ≥ 2`.) -/
@[expose] def DLOGTIMEUniformACMod (q i : ℕ) : Set (Language Bool) :=
  DLOGTIMEUniformDCL (Unbounded.extInterpretation (modGate q)) directConnectionLanguage i

/-- **`DLOGTIME`-uniform `TCⁱ`** (after [BarringtonImmermanStraubing1990], [Vollmer1999];
locators not verified): polynomial-size/fan-in, `O((⌊log₂ n⌋ + 1) ^ i)`-depth single-output
`Unbounded.extSignature` circuit families (interpreted with `majority`) whose binary direct
connection language lies in `Complexity.DTIME encTC0DCLQuery id`. -/
@[expose] def DLOGTIMEUniformTC (i : ℕ) : Set (Language Bool) :=
  DLOGTIMEUniformDCL (Unbounded.extInterpretation majority) directConnectionLanguage i

/-- `DLOGTIMEUniformAC 0` coincides with `DLOGTIMEUniformAC0`. -/
theorem DLOGTIMEUniformAC_zero : DLOGTIMEUniformAC 0 = DLOGTIMEUniformAC0 := by
  ext L
  simp [DLOGTIMEUniformAC, DLOGTIMEUniformDCL, DLOGTIMEUniformAC0]

/-- `DLOGTIMEUniformTC 0` coincides with `DLOGTIMEUniformTC0`. -/
theorem DLOGTIMEUniformTC_zero : DLOGTIMEUniformTC 0 = DLOGTIMEUniformTC0 := by
  ext L
  simp [DLOGTIMEUniformTC, DLOGTIMEUniformDCL, DLOGTIMEUniformTC0]

private theorem DLOGTIMEUniformAC_subset_ext (g : ∀ m, BooleanFunction m) (i : ℕ) :
    DLOGTIMEUniformAC i ⊆
      DLOGTIMEUniformDCL (Unbounded.extInterpretation g) directConnectionLanguage i := by
  rintro L ⟨C, d, s, hs, hDCL, hC⟩
  refine ⟨fun n => (C n).mapOp Unbounded.toExt, d, s, hs,
    by rwa [directConnectionLanguage_mapOp_toExt], fun n => ⟨(hC n).1.mapOp, ?_, ?_, ?_⟩⟩
  · simpa only [Circuit.depth_mapOp] using (hC n).2.1
  · simpa only [Circuit.size_mapOp] using (hC n).2.2.1
  · simpa only [Circuit.fanInAtMost_mapOp] using (hC n).2.2.2

/-- **`DLOGTIME`-uniform `ACⁱ ⊆ TCⁱ`**. -/
theorem DLOGTIMEUniformAC_subset_DLOGTIMEUniformTC (i : ℕ) :
    DLOGTIMEUniformAC i ⊆ DLOGTIMEUniformTC i :=
  DLOGTIMEUniformAC_subset_ext majority i

/-- **`DLOGTIME`-uniform `ACⁱ ⊆ ACⁱ[q]`**. -/
theorem DLOGTIMEUniformAC_subset_DLOGTIMEUniformACMod (q i : ℕ) :
    DLOGTIMEUniformAC i ⊆ DLOGTIMEUniformACMod q i :=
  DLOGTIMEUniformAC_subset_ext (modGate q) i

/-- **Parity lies in `DLOGTIME`-uniform `AC⁰[2]`**: a single `MOD_2` gate of fan-in `n`, reusing
`directConnectionLanguage_oneGate_mem_DTIME` directly. -/
theorem parity_mem_DLOGTIMEUniformACMod_two_zero :
    Language.ofSlices parity ∈ DLOGTIMEUniformACMod 2 0 := by
  let C' : ∀ n, Circuit Unbounded.extSignature n 1 :=
    fun n => Circuit.oneGate (σ := Unbounded.extSignature) (.gate n) id
  refine ⟨C', 1, fun n => n + 1, by fun_prop, directConnectionLanguage_oneGate_mem_DTIME,
    fun n => ?_⟩
  refine ⟨fun x => funext fun _ => ?_, by simpa only [pow_zero, mul_one] using
    (Circuit.depth_oneGate (σ := Unbounded.extSignature) (.gate n) id).le, by simp [C'], ?_⟩
  · rw [Language.slice_ofSlices]
    exact congrFun (modGate_two_eq_parity n) x
  · simp only [C', Circuit.oneGate, Circuit.FanInAtMost, Program.FanInAtMost,
      Unbounded.ExtOp.arity]
    exact ⟨trivial, Nat.le_succ n⟩

/-! ### Part 2: Ruzzo `U_E` `DLOGTIME`-uniform `NCⁱ` -/

/-- One-step child navigation in a fan-in-2 De Morgan circuit: from gate wire `w = n + g`
(`g < C.size`), `dir = false` selects child `0` (for `.not`, `.and`, `.or`) and `dir = true`
selects child `1` (for `.and`, `.or`). Input wires, constants, and out-of-range wires yield `none`.
-/
@[expose] def childWire {n : ℕ} (C : Circuit signature n 1) (w : ℕ) (dir : Bool) : Option ℕ :=
  if h : n ≤ w ∧ w - n < C.size then
    let line := C.program.lines ⟨w - n, h.2⟩
    if hj : dir.toNat < signature.Arity line.op then
      some (line.wires ⟨dir.toNat, hj⟩).toNat
    else none
  else none

/-- Every wire returned by `childWire C w dir` is strictly smaller than `w` (topological order)
and strictly smaller than `n + C.size`. -/
theorem childWire_lt {n : ℕ} (C : Circuit signature n 1) {w u : ℕ} {dir : Bool}
    (h : childWire C w dir = some u) : u < w ∧ u < n + C.size := by
  unfold childWire at h
  split at h
  · rename_i hw
    dsimp only at h
    by_cases hj : dir.toNat < signature.Arity ((C.program.lines ⟨w - n, hw.2⟩).op)
    · simp only [hj, ↓reduceDIte, Option.some.injEq] at h
      subst h
      have hlt := ((C.program.lines ⟨w - n, hw.2⟩).wires ⟨dir.toNat, hj⟩).toNat_lt
      have htopo : ((C.program.lines ⟨w - n, hw.2⟩).wires ⟨dir.toNat, hj⟩).toNat < w := by
        have hord := C.isOrdered_topology ⟨w - n, hw.2⟩ ⟨dir.toNat, hj⟩
        simp only [Circuit.topology, Wire.toNat_gate] at hord
        omega
      exact ⟨htopo, hlt⟩
    · simp only [hj, ↓reduceDIte, reduceCtorEq] at h
  · cases h

private theorem childWire_add_left {n : ℕ} (C : Circuit signature n 1) {g : ℕ} (hg : g < C.size)
    (dir : Bool) (hj : dir.toNat < signature.Arity ((C.program.lines ⟨g, hg⟩).op)) :
    childWire C (n + g) dir = some (((C.program.lines ⟨g, hg⟩).wires ⟨dir.toNat, hj⟩).toNat) := by
  have haux : ∀ m (hm : m = g) (hm' : m < C.size),
      (if hj' : dir.toNat < signature.Arity ((C.program.lines ⟨m, hm'⟩).op) then
        some (((C.program.lines ⟨m, hm'⟩).wires ⟨dir.toNat, hj'⟩).toNat) else none) =
      some (((C.program.lines ⟨g, hg⟩).wires ⟨dir.toNat, hj⟩).toNat) := by
    rintro _ rfl _
    simp only [hj, ↓reduceDIte]
  unfold childWire
  split
  · rename_i hpair
    exact haux (n + g - n) (Nat.add_sub_cancel_left n g) hpair.2
  · rename_i hnot
    exact absurd ⟨Nat.le_add_right n g, by omega⟩ hnot

private theorem childWire_add_left_none {n : ℕ} (C : Circuit signature n 1) {g : ℕ}
    (dir : Bool)
    (h : ∀ hg : g < C.size, ¬ dir.toNat < signature.Arity ((C.program.lines ⟨g, hg⟩).op)) :
    childWire C (n + g) dir = none := by
  have haux : ∀ m (hm : m = g) (hm' : m < C.size),
      (if hj' : dir.toNat < signature.Arity ((C.program.lines ⟨m, hm'⟩).op) then
        some (((C.program.lines ⟨m, hm'⟩).wires ⟨dir.toNat, hj'⟩).toNat) else none) = none := by
    rintro _ rfl hm'
    simp only [h hm', ↓reduceDIte]
  unfold childWire
  split
  · rename_i hpair
    exact haux (n + g - n) (Nat.add_sub_cancel_left n g) hpair.2
  · rfl

/-- Path-indexed ancestor navigation in a fan-in-2 De Morgan circuit: follows `path` from wire `w`
(`false` = child `0`, `true` = child `1`), returning `some w` on `[]` whenever `w < n + C.size`. -/
@[expose] def walkWire {n : ℕ} (C : Circuit signature n 1) : ℕ → List Bool → Option ℕ
  | w, [] => if w < n + C.size then some w else none
  | w, dir :: rest => (childWire C w dir).bind fun w' => walkWire C w' rest

/-- Walking an empty path from wire `w` returns `some w` iff `w < n + C.size`. -/
@[simp] theorem walkWire_nil {n : ℕ} (C : Circuit signature n 1) (w : ℕ) :
    walkWire C w [] = if w < n + C.size then some w else none := rfl

/-- Walking a nonempty path `dir :: rest` steps once with `childWire` and continues along `rest`. -/
@[simp] theorem walkWire_cons {n : ℕ} (C : Circuit signature n 1) (w : ℕ) (dir : Bool)
    (rest : List Bool) :
    walkWire C w (dir :: rest) = (childWire C w dir).bind fun w' => walkWire C w' rest := rfl

/-- Every wire returned by `walkWire C w p` is strictly smaller than `n + C.size`. -/
theorem walkWire_lt {n : ℕ} (C : Circuit signature n 1) {w y : ℕ} {p : List Bool}
    (h : walkWire C w p = some y) : y < n + C.size := by
  induction p generalizing w with
  | nil =>
    simp only [walkWire_nil] at h
    split_ifs at h with hw
    · injection h with hy
      exact hy ▸ hw
  | cons dir rest ih =>
    simp only [walkWire_cons] at h
    cases hc : childWire C w dir with
    | none => simp [hc] at h
    | some w' =>
      rw [hc, Option.bind_some] at h
      exact ih h

/-- Walking a concatenated path `p₁ ++ p₂` is equivalent to walking `p₁` then `p₂`. -/
theorem walkWire_append {n : ℕ} (C : Circuit signature n 1) (w : ℕ) (p₁ p₂ : List Bool) :
    walkWire C w (p₁ ++ p₂) = (walkWire C w p₁).bind fun u => walkWire C u p₂ := by
  induction p₁ generalizing w with
  | nil =>
    simp only [List.nil_append, walkWire_nil]
    by_cases hw : w < n + C.size
    · simp only [hw, ↓reduceIte, Option.bind_some]
    · simp only [hw, ↓reduceIte, Option.bind_none]
      cases p₂ with
      | nil => simp only [walkWire_nil, hw, ↓reduceIte]
      | cons dir rest =>
        have hnone : childWire C w dir = none := by
          unfold childWire
          have hnot : ¬ (n ≤ w ∧ w - n < C.size) := by omega
          simp only [hnot, ↓reduceDIte]
        simp only [walkWire_cons, hnone, Option.bind_none]
  | cons dir rest ih =>
    simp only [List.cons_append, walkWire_cons]
    cases hc : childWire C w dir with
    | none => simp only [Option.bind_none]
    | some w' => simp only [Option.bind_some, ih w']

private theorem walkWire_singleton_add_left {n : ℕ} (C : Circuit signature n 1) (g : ℕ)
    (dir : Bool) (v : ℕ) :
    walkWire C (n + g) [dir] = some v ↔
      ∃ (hg : g < C.size) (hj : dir.toNat < signature.Arity (C.program.lines ⟨g, hg⟩).op),
        ((C.program.lines ⟨g, hg⟩).wires ⟨dir.toNat, hj⟩).toNat = v := by
  by_cases hg : g < C.size
  · by_cases hj : dir.toNat < signature.Arity (C.program.lines ⟨g, hg⟩).op
    · rw [walkWire_cons, childWire_add_left C hg dir hj, Option.bind_some, walkWire_nil]
      simp only [Wire.toNat_lt, ↓reduceIte, Option.some.injEq]
      exact ⟨fun hw => ⟨hg, hj, hw⟩, fun ⟨_, _, hw⟩ => hw⟩
    · rw [walkWire_cons, childWire_add_left_none C dir fun _ => hj, Option.bind_none]
      exact ⟨(fun h => by cases h), fun ⟨_, hj', _⟩ => absurd hj' hj⟩
  · rw [walkWire_cons, childWire_add_left_none C dir fun hg' => absurd hg' hg, Option.bind_none]
    exact ⟨(fun h => by cases h), fun ⟨hg', _, _⟩ => absurd hg' hg⟩

/-- A query to the Ruzzo `U_E` extended connection language (`ECL`) of a single-output fan-in-2
De Morgan circuit family (after [Ruzzo1981], [Vollmer1999]; locators not verified). All numeric
fields are encoded in **binary** (`encNat`), and `path` is a binary ancestor path of length
`O(log n)`:

* `tag = 0` (output wire): `gate = ((C inputLen).outputs 0).toNat`, `path = []`, `target = 0`.
* `tag = 1` (gate op): `gate < (C inputLen).size`, `path = []`, `target = Op.toNat op(gate)`.
* `tag = 2` (extended ancestor): `path.length ≤ pathBound inputLen` and
  `walkWire (C inputLen) gate path = some target`.
* `tag ≥ 3`: rejected. -/
structure NCECLQuery where
  /-- Query selector (`0` = output wire, `1` = gate op code, `2` = extended ancestor), in binary. -/
  tag : ℕ
  /-- Circuit input length `n`, in binary (`encNat`). -/
  inputLen : ℕ
  /-- Wire index (for `tag ∈ {0, 2}`) or gate index `g` (for `tag = 1`), in binary (`encNat`). -/
  gate : ℕ
  /-- Bounded ancestor path (`false` = child `0`, `true` = child `1`), in raw bits (`encBits`). -/
  path : List Bool
  /-- Target output/op/ancestor value `y`, in binary (`encNat`). -/
  target : ℕ
  deriving DecidableEq, Repr

/-- Binary encoding of `NCECLQuery`: every numeric field in binary (`encNat`) and `path` in raw
bits (`encBits`), framed by `enc_structure`. -/
enc_structure encNCECLQuery : NCECLQuery where
  tag : encNat,
  inputLen : encNat,
  gate : encNat,
  path : encBits,
  target : encNat

/-- **Ruzzo `U_E` extended connection language (`ECL`)** of a single-output De Morgan circuit family
with path-length horizon `pathBound : ℕ → ℕ` (after [Ruzzo1981], [Vollmer1999]; locators not
verified). -/
@[expose] def extendedConnectionLanguage (C : ∀ n, Circuit signature n 1) (pathBound : ℕ → ℕ) :
    Set NCECLQuery :=
  {q | match q.tag with
    | 0 => q.gate = ((C q.inputLen).outputs 0).toNat ∧ q.path = [] ∧ q.target = 0
    | 1 => ∃ hg : q.gate < (C q.inputLen).size,
        q.path = [] ∧
        (((C q.inputLen).program.lines ⟨q.gate, hg⟩).op).toNat = q.target
    | 2 => q.path.length ≤ pathBound q.inputLen ∧
        walkWire (C q.inputLen) q.gate q.path = some q.target
    | _ => False}

/-- **Ruzzo `U_E` `DLOGTIME`-uniform `NCⁱ`** (after [Ruzzo1981], [Vollmer1999]; locators not
verified): languages over `Bool` decided by a family of single-output fan-in-2 De Morgan circuits
of polynomial size `s n`, depth `O((⌊log₂ n⌋ + 1) ^ i)`, and extended connection language up to
path horizon `c_path * (⌊log₂ n⌋ + 1) ≥ Nat.size (s n) + 1` decidable in deterministic linear time
`DTIME encNCECLQuery id`. -/
@[expose] def DLOGTIMEUniformNC (i : ℕ) : Set (Language Bool) :=
  {L | ∃ (C : ∀ n, Circuit signature n 1) (d c_path : ℕ) (s : ℕ → ℕ),
    PolynomiallyBounded s ∧
    (∀ n, Nat.size (s n) + 1 ≤ c_path * (Nat.log 2 n + 1)) ∧
    extendedConnectionLanguage C (fun n => c_path * (Nat.log 2 n + 1)) ∈
      Complexity.DTIME encNCECLQuery id ∧
    ∀ n, (C n).Computes interpretation (single (L.slice n)) ∧
      (C n).depth ≤ d * (Nat.log 2 n + 1) ^ i ∧ (C n).size ≤ s n}

/-- `DLOGTIMEUniformNC` is monotone in the depth exponent. -/
theorem DLOGTIMEUniformNC_mono {i j : ℕ} (hij : i ≤ j) :
    DLOGTIMEUniformNC i ⊆ DLOGTIMEUniformNC j := by
  rintro L ⟨C, d, cp, s, hs, hcp, hECL, hC⟩
  exact ⟨C, d, cp, s, hs, hcp, hECL, fun n => ⟨(hC n).1,
    (hC n).2.1.trans (Nat.mul_le_mul_left d (Nat.pow_le_pow_right (by omega) hij)), (hC n).2.2⟩⟩

/-- **`DLOGTIME`-uniform `NCⁱ ⊆ NCⁱ`**. -/
theorem DLOGTIMEUniformNC_subset_NC (i : ℕ) : DLOGTIMEUniformNC i ⊆ NC i := by
  rintro L ⟨C, d, cp, s, hs, -, -, hC⟩
  exact PolylogDepth.mem_iff.2 ⟨d, s, hs, fun n => ⟨C n, (hC n).1, (hC n).2.1, (hC n).2.2⟩⟩

private def headDNC0Circuit : ∀ n, Circuit signature n 1
  | 0 => Circuit.oneGate (σ := signature) (.const false) Fin.elim0
  | m + 1 => Circuit.oneGate (σ := signature) .and (fun _ => ⟨0, Nat.zero_lt_succ m⟩)

private def headDNC0Dec (q : NCECLQuery) : Bool :=
  if decide (q.tag = 0) then
    decide (q.gate = q.inputLen) && decide (q.path.length = 0) && decide (q.target = 0)
  else if decide (q.tag = 1) then
    decide (q.gate = 0) && decide (q.path.length = 0) &&
      ((decide (q.inputLen = 0) && decide (q.target = 0)) ||
       (decide (0 < q.inputLen) && decide (q.target = 3)))
  else if decide (q.tag = 2) then
    (decide (q.path.length = 0) && decide (q.gate < q.inputLen + 1) &&
      decide (q.target = q.gate)) ||
    (decide (q.path.length = 1) && decide (0 < q.inputLen) &&
      decide (q.gate = q.inputLen) && decide (q.target = 0))
  else false

private theorem headDNC0Circuit_ecl_eq :
    extendedConnectionLanguage headDNC0Circuit (fun n => 2 * (Nat.log 2 n + 1)) =
      {q | headDNC0Dec q = true} := by
  have hC_size (n : ℕ) : (headDNC0Circuit n).size = 1 := by cases n <;> rfl
  have hC_child (n g : ℕ) (dir : Bool) :
      childWire (headDNC0Circuit n) g dir = if 0 < n ∧ g = n then some 0 else none := by
    cases n with
    | zero =>
      simp only [Nat.lt_irrefl, false_and, ↓reduceIte, childWire, hC_size]
      split_ifs with h1 h2
      · obtain rfl : g = 0 := by omega
        exact absurd h2 (by cases dir <;> exact Nat.not_lt_zero _)
      · rfl
      · rfl
    | succ m =>
      by_cases hgm : g = m + 1
      · subst hgm
        have hcw := childWire_add_left (headDNC0Circuit (m + 1)) (g := 0) Nat.zero_lt_one dir
          (by cases dir <;> [exact Nat.zero_lt_two; exact Nat.one_lt_two])
        simpa only [Nat.add_zero, Nat.zero_lt_succ, and_self, ↓reduceIte] using
          (hcw.trans rfl : childWire (headDNC0Circuit (m + 1)) (m + 1 + 0) dir = some 0)
      · rw [ite_eq_right (by omega), childWire, dite_eq_right (by simp only [hC_size]; omega)]
  ext ⟨tag, n, g, path, y⟩
  simp only [extendedConnectionLanguage, Set.mem_ofPred_eq, headDNC0Dec]
  match tag with
  | 0 =>
    have hC_out : ((headDNC0Circuit n).outputs 0).toNat = n := by
      cases n <;> simp [headDNC0Circuit, Circuit.oneGate, Wire.toNat_gate]
    simp [hC_out, and_assoc]
  | 1 =>
    simp only [Nat.one_ne_zero, decide_false, Bool.false_eq_true, ↓reduceIte, decide_true,
      Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.length_eq_zero_iff]
    by_cases hg : g = 0
    · subst hg
      have hop0 : (((headDNC0Circuit n).program.lines ⟨0, by rw [hC_size]; decide⟩).op).toNat =
          if n = 0 then 0 else 3 := by cases n <;> rfl
      cases n <;> simp [hop0, hC_size, eq_comm]
    · simp [hg, show ¬ g < (headDNC0Circuit n).size by rw [hC_size]; omega]
  | 2 =>
    simp only [Nat.reduceEqDiff, decide_false, Bool.false_eq_true, ↓reduceIte, decide_true,
      Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    rcases path with _ | ⟨d₁, _ | ⟨d₂, rest⟩⟩
    · simp [walkWire_nil, hC_size, eq_comm]
    · simp only [List.length_singleton, Nat.one_ne_zero, false_and, true_and, false_or,
        show 1 ≤ 2 * (Nat.log 2 n + 1) by omega, walkWire_cons, hC_child]
      by_cases h : 0 < n ∧ g = n
      · simp [h, hC_size, eq_comm]
      · simp only [h, ↓reduceIte, Option.bind_none, reduceCtorEq, false_iff]
        tauto
    · simp only [List.length_cons, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, false_and,
        Nat.succ_inj, or_self, iff_false, not_and, walkWire_cons, hC_child]
      intro _
      split_ifs <;> simp [show ¬ (0 < n ∧ 0 = n) by omega]
  | tag + 3 =>
    simp

/-- **First-bit language lies in `DLOGTIME`-uniform `NC⁰`**: concrete input-reading non-vacuity
witness for `DLOGTIMEUniformNC 0`. At length `0` the single gate is `.const false`; at length
`m + 1` the single gate is `.and` on `(input 0, input 0)`, so the circuit reads input bit `0`
(`[] ∉ L`, `[false] ∉ L`, `[true] ∈ L`) and its Ruzzo `U_E` extended connection language is
decidable in strict linear time `DTIME encNCECLQuery id`. -/
theorem headD_mem_DLOGTIMEUniformNC_zero :
    ({w : List Bool | w.headD false = true} : Language Bool) ∈ DLOGTIMEUniformNC 0 := by
  have hlenP : ComputableInDegree (fun q : NCECLQuery => q.path.length)
      encNCECLQuery encNat 1 1 :=
    ((ComputableInOWithOutput.lengthNat.computableInDegree DegreeBounded.self DegreeBounded.self
      le_rfl).comp
      (by degree)).mono (by decide) (by decide)
  have hdec : ComputableInDegree headDNC0Dec encNCECLQuery encBool 1 1 := by
    degree [headDNC0Dec]
  have hECL : extendedConnectionLanguage headDNC0Circuit (fun n => 2 * (Nat.log 2 n + 1)) ∈
      Complexity.DTIME encNCECLQuery id := by
    rw [headDNC0Circuit_ecl_eq]
    exact Complexity.setOf_mem_DTIME_of_computableInO hdec.inO_one fun _ => le_rfl
  refine ⟨headDNC0Circuit, 1, 2, fun _ => 1, by fun_prop, fun n => by
    change Nat.size 1 + 1 ≤ 2 * (Nat.log 2 n + 1)
    have : Nat.size 1 = 1 := by decide
    omega, hECL, fun n => ⟨fun x => funext fun j => ?_, ?_, by cases n <;> rfl⟩⟩
  · fin_cases j
    cases n <;>
      simp only [headDNC0Circuit, Circuit.eval_oneGate, interpretation, single, Bool.and_self] <;>
      rw [Bool.eq_iff_iff, Language.slice_eq_true_iff
        (L := ({w : List Bool | w.headD false = true} : Language Bool))]
    · change false = true ↔ (List.ofFn x).headD false = true
      simp
    · change x 0 = true ↔ (List.ofFn x).headD false = true
      simp
  · cases n <;> simpa only [headDNC0Circuit, pow_zero, mul_one] using
      (Circuit.depth_oneGate (σ := signature) _ _).le

/-! ### Part 3: `DLOGTIMEUniformNC i ⊆ DLOGTIMEUniformAC i` -/

private theorem computableInDegree_of_mem_DTIME_id {α : Type} {enc : α ↪ List Bool} {A : Set α}
    (hA : A ∈ Complexity.DTIME enc id) :
    ComputableInDegree (MultiTapeTM.indicator A) enc encBool 1 1 :=
  (Complexity.computableInO_indicator_of_mem_DTIME hA).computableInDegree
    DegreeBounded.self DegreeBounded.self le_rfl

/-- **`DLOGTIME`-uniform `NCⁱ ⊆ ACⁱ`**: translating a fan-in-2 De Morgan circuit family via
`Unbounded.deMorganToUnbounded` reduces its binary `AC` direct connection language in linear time
to length-`≤ 1` queries of its Ruzzo `U_E` extended connection language. -/
theorem DLOGTIMEUniformNC_subset_DLOGTIMEUniformAC (i : ℕ) :
    DLOGTIMEUniformNC i ⊆ DLOGTIMEUniformAC i := by
  rintro L ⟨C, d, cp, s, hs, hcp, hECL, hC⟩
  have hECL_deg := computableInDegree_of_mem_DTIME_id hECL
  let indE := MultiTapeTM.indicator (extendedConnectionLanguage C fun n => cp * (Nat.log 2 n + 1))
  let decAC : TC0DCLQuery → Bool := fun q =>
    if decide (q.tag = 0) then
      decide (q.arg1 = 0) && decide (q.arg2 = 0) && indE ⟨0, q.inputLen, q.arg0, [], 0⟩
    else if decide (q.tag = 1) then
      decide (q.arg2 = 0) &&
        ((decide (q.arg1 = 0) && indE ⟨1, q.inputLen, q.arg0, [], 2⟩) ||
         (decide (q.arg1 = 1) &&
            (indE ⟨1, q.inputLen, q.arg0, [], 1⟩ || indE ⟨1, q.inputLen, q.arg0, [], 3⟩)) ||
         (decide (q.arg1 = 2) &&
            (indE ⟨1, q.inputLen, q.arg0, [], 0⟩ || indE ⟨1, q.inputLen, q.arg0, [], 4⟩)))
    else if decide (q.tag = 2) then
      (decide (q.arg1 = 0) && indE ⟨2, q.inputLen, q.inputLen + q.arg0, [false], q.arg2⟩) ||
      (decide (q.arg1 = 1) && indE ⟨2, q.inputLen, q.inputLen + q.arg0, [true], q.arg2⟩)
    else false
  have hdecAC : ComputableInDegree decAC encTC0DCLQuery encBool 1 1 := by degree [decAC]
  have hDCL_eq :
      ac0DirectConnectionLanguage (fun n => (C n).mapOp Unbounded.deMorganToUnbounded) =
        {q | decAC q = true} := by
    ext ⟨tag, n, a0, a1, a2⟩
    have h1_le : 1 ≤ cp * (Nat.log 2 n + 1) := by have := hcp n; omega
    have hind (q' : NCECLQuery) :
        indE q' = true ↔ q' ∈ extendedConnectionLanguage C (fun m => cp * (Nat.log 2 m + 1)) :=
      indicator_eq_true_iff
    simp only [ac0DirectConnectionLanguage, Set.mem_ofPred_eq, decAC]
    match tag with
    | 0 =>
      simp only [decide_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, hind,
        extendedConnectionLanguage, Set.mem_ofPred_eq, Circuit.mapOp_outputs, and_true]
      tauto
    | 1 =>
      have hop (op : Op) :
          (AC0GateKind.ofOp (Unbounded.deMorganToUnbounded op)).toNat = a1 ↔
            (a1 = 0 ∧ op.toNat = 2) ∨ (a1 = 1 ∧ (op.toNat = 1 ∨ op.toNat = 3)) ∨
            (a1 = 2 ∧ (op.toNat = 0 ∨ op.toNat = 4)) := by
        rcases op with (_ | _) | _ | _ | _ <;>
          simp [Unbounded.deMorganToUnbounded, AC0GateKind.ofOp, AC0GateKind.toNat, Op.toNat,
            eq_comm] <;> rfl
      simp only [Nat.one_ne_zero, decide_false, Bool.false_eq_true, ↓reduceIte, decide_true,
        Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, hind, extendedConnectionLanguage,
        Set.mem_ofPred_eq, Circuit.size_mapOp, Circuit.mapOp_program, Program.lines_mapOp,
        Line.mapOp_op, hop, true_and]
      refine ⟨fun ⟨hg, h, ha2⟩ => ⟨ha2, ?_⟩, fun ⟨ha2, h⟩ => ?_⟩
      · rcases h with ⟨h1, h2⟩ | ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩ <;> simp [h1, h2, hg]
      · rcases h with ((⟨h1, hg, h2⟩ | ⟨h1, ⟨hg, h2⟩ | ⟨hg, h2⟩⟩) |
            ⟨h1, ⟨hg, h2⟩ | ⟨hg, h2⟩⟩) <;>
          exact ⟨hg, by simp [h1, h2], ha2⟩
    | 2 =>
      simp only [Nat.reduceEqDiff, decide_false, Bool.false_eq_true, ↓reduceIte, decide_true,
        Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, hind, extendedConnectionLanguage,
        Set.mem_ofPred_eq, Circuit.size_mapOp, Circuit.mapOp_program, List.length_singleton]
      rw [walkWire_singleton_add_left, walkWire_singleton_add_left]
      constructor
      · rintro ⟨hg, hj, hw⟩
        obtain ⟨hj', hw'⟩ := (exists_wires_mapOp Unbounded.deMorganToUnbounded
          (C n).program ⟨a0, hg⟩ a1 a2).mp ⟨hj, hw⟩
        have := Boolean.arity_le_two ((C n).program.lines ⟨a0, hg⟩).op
        rcases (by omega : a1 = 0 ∨ a1 = 1) with rfl | rfl
        · exact Or.inl ⟨rfl, h1_le, hg, hj', hw'⟩
        · exact Or.inr ⟨rfl, h1_le, hg, hj', hw'⟩
      · rintro (⟨rfl, _, hg, hj, hw⟩ | ⟨rfl, _, hg, hj, hw⟩) <;>
          exact ⟨hg, (exists_wires_mapOp Unbounded.deMorganToUnbounded
            (C n).program ⟨a0, hg⟩ _ a2).mpr ⟨hj, hw⟩⟩
    | tag + 3 => simp
  refine ⟨fun n => (C n).mapOp Unbounded.deMorganToUnbounded, d, fun n => s n + 2,
    by fun_prop, ?_, fun n => ?_⟩
  · rw [hDCL_eq]
    exact Complexity.setOf_mem_DTIME_of_computableInO hdecAC.inO_one fun _ => le_rfl
  · refine ⟨(hC n).1.mapOp, by simpa only [Circuit.depth_mapOp] using (hC n).2.1,
      by simp only [Circuit.size_mapOp]; have := (hC n).2.2; omega, ?_⟩
    exact Circuit.FanInAtMost.mono
      ((Circuit.fanInAtMost_mapOp (c := C n) (φ := Unbounded.deMorganToUnbounded) (r := 2)).mpr
        (Circuit.fanInAtMost_of_arity_le Boolean.arity_le_two (C n))) (by dsimp only; omega)

/-! ### Part 4: `DLOGTIME`-uniformity implies `L`-uniformity -/

private theorem findCode_eq_some_of_first {p : ℕ → Bool} {B k : ℕ}
    (hk : k < B) (hpre : ∀ j < k, p j = false) (ht : p k = true) :
    Cslib.findCode p 0 B = some k := by
  rw [Cslib.findCode_eq, List.find?_eq_some_iff_getElem]
  exact ⟨ht, k, by simpa using hk, by simp, fun j hj => by
    simpa [List.getElem_range'] using hpre j hj⟩

private theorem findCode_eq_some_of_iff {p : ℕ → Bool} {B k : ℕ}
    (hk : k < B) (hiff : ∀ j, p j = true ↔ j = k) :
    Cslib.findCode p 0 B = some k :=
  findCode_eq_some_of_first hk
    (fun j hj => Bool.eq_false_iff.mpr fun h => Nat.ne_of_lt hj ((hiff j).mp h))
    ((hiff k).mpr rfl)

private theorem findCode_not_eq_some {p : ℕ → Bool} {B N : ℕ}
    (hNB : N ≤ B) (hiff : ∀ j, p j = true ↔ j < N) :
    (Cslib.findCode (fun j => !p j) 0 (B + 1)).getD 0 = N := by
  rw [findCode_eq_some_of_first (Nat.lt_succ_of_le hNB)
    (fun j hj => by simp [(hiff j).mpr hj])
    (by simp [Bool.eq_false_iff.mpr fun h => lt_irrefl _ ((hiff N).mp h)])]
  rfl

private theorem findCode_zero_inSpace {α : Type} {enc : α ↪ List Bool}
    {p : α → ℕ → Bool} {B : α → ℕ}
    (hp : ComputableInSpaceWithOutput (fun q : α × ℕ => p q.1 q.2) (encProd enc encNat) encBool
      fun q => (encProd enc encNat q).length)
    (hB : ComputableInSpaceWithOutput B enc encNat fun a => (enc a).length) :
    ComputableInSpaceWithOutput (fun a => Cslib.findCode (p a) 0 (B a)) enc (encSilentOption encNat)
      fun a => (enc a).length :=
  budget_comp_linear (ComputableInSpaceWithOutput.findCode hp)
    (by space : ComputableInSpaceWithOutput (fun a => (a, 0, B a)) enc
      (encProd enc (encProd encNat encNat)) fun a => (enc a).length)

private def ncHasGate (indE : NCECLQuery → Bool) (n g : ℕ) : Bool :=
  indE ⟨1, n, g, [], 0⟩ || indE ⟨1, n, g, [], 1⟩ || indE ⟨1, n, g, [], 2⟩ ||
  indE ⟨1, n, g, [], 3⟩ || indE ⟨1, n, g, [], 4⟩

private def ncNumG (indE : NCECLQuery → Bool) (A e n : ℕ) : ℕ :=
  (Cslib.findCode (fun g => !ncHasGate indE n g) 0 (A * (n + 1) ^ e + 1)).getD 0

private def ncOutW (indE : NCECLQuery → Bool) (A e n : ℕ) : ℕ :=
  (Cslib.findCode (fun w => indE ⟨0, n, w, [], 0⟩) 0 (n + A * (n + 1) ^ e)).getD 0

private def ncOpNum (indE : NCECLQuery → Bool) (n g : ℕ) : ℕ :=
  if indE ⟨1, n, g, [], 0⟩ then 0
  else if indE ⟨1, n, g, [], 1⟩ then 1
  else if indE ⟨1, n, g, [], 2⟩ then 2
  else if indE ⟨1, n, g, [], 3⟩ then 3
  else 4

private def ncChild (indE : NCECLQuery → Bool) (n g j : ℕ) : ℕ :=
  (Cslib.findCode (fun v => indE ⟨2, n, n + g, [decide (j = 1)], v⟩) 0 (n + g)).getD 0

/-- **`DLOGTIME`-uniform `NCⁱ ⊆ L`-uniform `NCⁱ`**: simulates the `DTIME id` extended-connection
decider in `O(log n)` workspace via `ComputableInSpaceWithOutput.findCode` and emits `encCircuit 1`
via
`Circuit.computableInLogSpace_encCircuit_of_unaryOp_slots`. -/
theorem DLOGTIMEUniformNC_subset_LogspaceUniformNC (i : ℕ) :
    DLOGTIMEUniformNC i ⊆ LogspaceUniformNC i := by
  rintro L ⟨C, d, cp, s, hs, hcp, hECL, hC⟩
  obtain ⟨A, e, hAe⟩ := polynomiallyBounded_iff_le.mp hs
  have hsz_le (n : ℕ) : (C n).size ≤ A * (n + 1) ^ e := ((hC n).2.2).trans (hAe n)
  let indE := MultiTapeTM.indicator (extendedConnectionLanguage C fun n => cp * (Nat.log 2 n + 1))
  have hindE :=
    ComputableInSpaceWithOutput.of_inO (Complexity.computableInO_indicator_of_mem_DTIME hECL)
  have hind_iff (q : NCECLQuery) :
      indE q = true ↔ q ∈ extendedConnectionLanguage C (fun n => cp * (Nat.log 2 n + 1)) :=
    indicator_eq_true_iff
  have hhasGate_iff (n g : ℕ) : ncHasGate indE n g = true ↔ g < (C n).size := by
    simp only [ncHasGate, Bool.or_eq_true, hind_iff, extendedConnectionLanguage]
    refine ⟨by rintro ((((⟨hg, -⟩ | ⟨hg, -⟩) | ⟨hg, -⟩) | ⟨hg, -⟩) | ⟨hg, -⟩) <;> exact hg,
      fun hg => ?_⟩
    rcases hop : ((C n).program.lines ⟨g, hg⟩).op with (_ | _) | _ | _ | _ <;>
      simp [hop, Op.toNat, hg]
  have hnumG_eq (n : ℕ) : (C n).size = ncNumG indE A e n :=
    (findCode_not_eq_some (hsz_le n) (hhasGate_iff n)).symm
  have houtW_eq (n : ℕ) : ((C n).outputs 0).toNat = ncOutW indE A e n := by
    have hlt := lt_of_lt_of_le ((C n).outputs 0).toNat_lt (Nat.add_le_add_left (hsz_le n) n)
    rw [ncOutW, findCode_eq_some_of_iff hlt fun w => by
      simp [hind_iff, extendedConnectionLanguage]]
    rfl
  have hop_eq (n : ℕ) (g : Fin (C n).size) :
      ncOpNum indE n g.val = ((C n).program.lines g).op.toNat := by
    have hop_iff (k : ℕ) : indE ⟨1, n, g.val, [], k⟩ = true ↔
        ((C n).program.lines g).op.toNat = k := by
      rw [hind_iff]; exact ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨g.isLt, rfl, h⟩⟩
    dsimp only [ncOpNum]
    rcases h : ((C n).program.lines g).op with (_ | _) | _ | _ | _ <;> simp [hop_iff, h, Op.toNat]
  let ncArity (n g : ℕ) : ℕ :=
    if ncOpNum indE n g ≤ 1 then 0 else if ncOpNum indE n g = 2 then 1 else 2
  have hnumG_sp : ComputableInSpaceWithOutput (ncNumG indE A e) encNat encNat fun n =>
    (encNat n).length := by
    have := findCode_zero_inSpace (p := fun n g => !ncHasGate indE n g)
      (B := fun n => A * (n + 1) ^ e + 1) (by space [ncHasGate]) (by space)
    space [ncNumG]
  have houtW_sp : ComputableInSpaceWithOutput (ncOutW indE A e) encNat encNat fun n =>
    (encNat n).length := by
    have := findCode_zero_inSpace (p := fun n w => indE ⟨0, n, w, [], 0⟩)
      (B := fun n => n + A * (n + 1) ^ e) (by space) (by space)
    space [ncOutW]
  have hchild_sp : ComputableInSpaceWithOutput (fun p : (ℕ × ℕ) × ℕ => ncChild indE p.1.1 p.1.2 p.2)
      (encProd (encProd encNat encNat) encNat) encNat
      fun p => (encProd (encProd encNat encNat) encNat p).length := by
    have := findCode_zero_inSpace (enc := encProd (encProd encNat encNat) encNat)
      (p := fun (p : (ℕ × ℕ) × ℕ) v => indE ⟨2, p.1.1, p.1.1 + p.1.2, [decide (p.2 = 1)], v⟩)
      (B := fun p => p.1.1 + p.1.2) (by space) (by space)
    space [ncChild]
  have hgen := Circuit.computableInLogSpace_encCircuit_of_unaryOp_slots Boolean.encOp C
    (ncNumG indE A e) (fun _ => 8) (ncOutW indE A e) (ncOpNum indE) ncArity (ncChild indE)
    ((show PolynomiallyBounded fun n => A * (n + 1) ^ e by fun_prop).mono_of_le fun n => by
      rw [← hnumG_eq]; exact hsz_le n)
    (by fun_prop) hnumG_eq houtW_eq
    (fun n g => by rw [hop_eq n g]; rfl)
    (fun n g => by
      dsimp only [ncArity]; rw [hop_eq n g]
      rcases ((C n).program.lines g).op with (_ | _) | _ | _ | _ <;> rfl)
    (fun n g j => by
      have h1_le : 1 ≤ cp * (Nat.log 2 n + 1) := by have := hcp n; omega
      have hj_le : j.val < 2 := lt_of_lt_of_le j.isLt (Boolean.arity_le_two _)
      have hdir : (decide (j.val = 1)).toNat = j.val := by
        rcases (by omega : j.val = 0 ∨ j.val = 1) with h | h <;> simp [h]
      have hj' : (decide (j.val = 1)).toNat < signature.Arity ((C n).program.lines g).op :=
        hdir.symm ▸ j.isLt
      set u := (((C n).program.lines g).wires j).toNat
      have hu_eq : (((C n).program.lines g).wires ⟨(decide (j.val = 1)).toNat, hj'⟩).toNat = u := by
        congr 2; exact Fin.ext hdir
      have hult : u < n + g.val :=
        hu_eq ▸ (childWire_lt (C n) (childWire_add_left (C n) g.isLt _ hj')).1
      rw [ncChild, findCode_eq_some_of_iff hult fun v => by
        rw [hind_iff]
        change [decide (j.val = 1)].length ≤ cp * (Nat.log 2 n + 1) ∧
          walkWire (C n) (n + g.val) [decide (j.val = 1)] = some v ↔ v = u
        rw [walkWire_singleton_add_left, List.length_singleton]
        exact ⟨fun ⟨_, _, _, hw⟩ => hw.symm.trans hu_eq,
          fun h => ⟨h1_le, g.isLt, hj', hu_eq.trans h.symm⟩⟩]
      rfl)
    (fun n g _ => by dsimp only [ncOpNum, ncArity]; split_ifs <;> omega)
    hnumG_sp (budget_const 8) houtW_sp (by space [ncOpNum]) (by space [ncArity, ncOpNum]) hchild_sp
  exact ⟨C, hgen, d, fun n => ⟨(hC n).1, (hC n).2.1⟩⟩

/-! #### Shared `DLOGTIME`-to-`L` emitter for `AC`, `AC[q]`, and `TC` -/

private def dclHasGate (isExt : Bool) (decDCL : TC0DCLQuery → Bool) (n g : ℕ) : Bool :=
  decDCL ⟨1, n, g, 0, 0⟩ || decDCL ⟨1, n, g, 1, 0⟩ || decDCL ⟨1, n, g, 2, 0⟩ ||
  (isExt && decDCL ⟨1, n, g, 3, 0⟩)

private def dclNumG (isExt : Bool) (decDCL : TC0DCLQuery → Bool) (bound : ℕ → ℕ) (n : ℕ) : ℕ :=
  (Cslib.findCode (fun g => !dclHasGate isExt decDCL n g) 0 (bound n + 1)).getD 0

private def dclOutW (decDCL : TC0DCLQuery → Bool) (bound : ℕ → ℕ) (n : ℕ) : ℕ :=
  (Cslib.findCode (fun w => decDCL ⟨0, n, w, 0, 0⟩) 0 (n + bound n)).getD 0

private def dclChildOpt (decDCL : TC0DCLQuery → Bool) (n g j : ℕ) : Option ℕ :=
  Cslib.findCode (fun v => decDCL ⟨2, n, g, j, v⟩) 0 (n + g)

private def dclArity (decDCL : TC0DCLQuery → Bool) (bound : ℕ → ℕ) (n g : ℕ) : ℕ :=
  (Cslib.findCode (fun j => (dclChildOpt decDCL n g j).isNone) 0 (bound n + 1)).getD 0

private def dclOpNum (isExt : Bool) (decDCL : TC0DCLQuery → Bool) (n g ar : ℕ) : ℕ :=
  if decDCL ⟨1, n, g, 0, 0⟩ then 0
  else if isExt then
    if decDCL ⟨1, n, g, 1, 0⟩ then 3 * ar + 1
    else if decDCL ⟨1, n, g, 2, 0⟩ then 3 * ar + 2
    else 3 * ar + 3
  else
    if decDCL ⟨1, n, g, 1, 0⟩ then 2 * ar + 1 else 2 * ar + 2

private theorem dcl_queries_correct {σ : Signature} (encOp : σ.Op ↪ List Bool)
    (isExt : Bool) (C : ∀ n, Circuit σ n 1) (decDCL : TC0DCLQuery → Bool) (bound : ℕ → ℕ)
    (n : ℕ) (hsz : (C n).size ≤ bound n) (hfan : (C n).FanInAtMost (bound n))
    (hout_spec : ∀ w, decDCL ⟨0, n, w, 0, 0⟩ = true ↔ w = ((C n).outputs 0).toNat)
    (hkind_spec : ∀ g k, k < (if isExt then 4 else 3) → decDCL ⟨1, n, g, k, 0⟩ = true →
      ∃ hg : g < (C n).size,
        let op := ((C n).program.lines ⟨g, hg⟩).op
        encOp op = encUnary
          (if k = 0 then 0 else if isExt then 3 * σ.Arity op + k else 2 * σ.Arity op + k))
    (hkind_ex : ∀ g, g < (C n).size →
      ∃ k < (if isExt then 4 else 3), decDCL ⟨1, n, g, k, 0⟩ = true)
    (hwire_spec : ∀ g j v, decDCL ⟨2, n, g, j, v⟩ = true ↔
      ∃ (hg : g < (C n).size) (hj : j < σ.Arity ((C n).program.lines ⟨g, hg⟩).op),
        (((C n).program.lines ⟨g, hg⟩).wires ⟨j, hj⟩).toNat = v) :
    dclNumG isExt decDCL bound n = (C n).size ∧
    dclOutW decDCL bound n = ((C n).outputs 0).toNat ∧
    (∀ (g : Fin (C n).size) (j : ℕ),
      dclChildOpt decDCL n g.val j =
        if hj : j < σ.Arity ((C n).program.lines g).op then
          some (((C n).program.lines g).wires ⟨j, hj⟩).toNat
        else none) ∧
    (∀ (g : Fin (C n).size),
      dclArity decDCL bound n g.val = σ.Arity ((C n).program.lines g).op) ∧
    (∀ (g : Fin (C n).size),
      encOp ((C n).program.lines g).op =
        encUnary (dclOpNum isExt decDCL n g.val (σ.Arity ((C n).program.lines g).op))) := by
  have hhas_iff (g : ℕ) : dclHasGate isExt decDCL n g = true ↔ g < (C n).size := by
    simp only [dclHasGate, Bool.or_eq_true, Bool.and_eq_true]
    refine ⟨?_, fun hg => ?_⟩
    · rintro (((h | h) | h) | ⟨hext, h⟩)
      · exact (hkind_spec g 0 (by cases isExt <;> decide) h).1
      · exact (hkind_spec g 1 (by cases isExt <;> decide) h).1
      · exact (hkind_spec g 2 (by cases isExt <;> decide) h).1
      · exact (hkind_spec g 3 (by simp [hext]) h).1
    · obtain ⟨k, hk_lt, hk⟩ := hkind_ex g hg
      cases isExt <;> simp only [Bool.false_eq_true, ↓reduceIte] at hk_lt <;>
        interval_cases k <;> simp [hk]
  have hchild_eq (g : Fin (C n).size) (j : ℕ) :
      dclChildOpt decDCL n g.val j =
        if hj : j < σ.Arity ((C n).program.lines g).op then
          some (((C n).program.lines g).wires ⟨j, hj⟩).toNat
        else none := by
    dsimp only [dclChildOpt]
    split_ifs with hj
    · set u := (((C n).program.lines g).wires ⟨j, hj⟩).toNat
      have hult : u < n + g.val := by
        simpa only [u, Circuit.topology, Wire.toNat_gate] using (C n).isOrdered_topology g ⟨j, hj⟩
      exact findCode_eq_some_of_iff hult fun v =>
        ⟨fun hv => ((hwire_spec g.val j v).mp hv).2.2.symm,
          fun hv => (hwire_spec g.val j v).mpr ⟨g.isLt, hj, hv.symm⟩⟩
    · rw [Cslib.findCode_eq, List.find?_eq_none]
      exact fun v _ hv => hj ((hwire_spec g.val j v).mp hv).2.1
  refine ⟨findCode_not_eq_some hsz hhas_iff, ?_, hchild_eq, fun g => ?_, fun g => ?_⟩
  · have hlt := lt_of_lt_of_le ((C n).outputs 0).toNat_lt (Nat.add_le_add_left hsz n)
    rw [dclOutW, findCode_eq_some_of_iff hlt hout_spec]; rfl
  · rw [dclArity, findCode_eq_some_of_first (Nat.lt_succ_of_le (Program.fanInAtMost_iff.mp hfan g))
      (fun j hj => by simp [hchild_eq g j, hj]) (by simp [hchild_eq g _])]
    rfl
  · obtain ⟨k, hk_lt, hk⟩ := hkind_ex g.val g.isLt
    have hof (k : ℕ) (h1 : k < if isExt then 4 else 3) (h2 : decDCL ⟨1, n, g.val, k, 0⟩ = true) :=
      (hkind_spec g.val k h1 h2).2
    cases isExt <;> simp only [dclOpNum, Bool.false_eq_true, ↓reduceIte] at hk_lt hof ⊢
    · split_ifs with h0 h1
      · simpa using hof 0 (by decide) h0
      · simpa using hof 1 (by decide) h1
      · interval_cases k <;>
          first | exact absurd hk h0 | exact absurd hk h1 | simpa using hof 2 (by decide) hk
    · split_ifs with h0 h1 h2
      · simpa using hof 0 (by decide) h0
      · simpa using hof 1 (by decide) h1
      · simpa using hof 2 (by decide) h2
      · interval_cases k <;>
          first | exact absurd hk h0 | exact absurd hk h1 | exact absurd hk h2 |
            simpa using hof 3 (by decide) hk

/-- Unified `DLOGTIME`-to-`L`-uniform circuit emitter covering `Unbounded.encOp` (`isExt = false`)
and `Unbounded.encExtOp` (`isExt = true`) via
`Circuit.computableInLogSpace_encCircuit_of_unaryOp_slots`. -/
private theorem computableInLogSpace_of_dcl {σ : Signature} (encOp : σ.Op ↪ List Bool)
    (isExt : Bool) (C : ∀ n, Circuit σ n 1) (decDCL : TC0DCLQuery → Bool) (A e : ℕ)
    (hdec_sp : ComputableInSpaceWithOutput decDCL encTC0DCLQuery encBool
      fun q => (encTC0DCLQuery q).length)
    (hsz : ∀ n, (C n).size ≤ A * (n + 1) ^ e)
    (hfan : ∀ n, (C n).FanInAtMost (A * (n + 1) ^ e))
    (hout_spec : ∀ n w, decDCL ⟨0, n, w, 0, 0⟩ = true ↔ w = ((C n).outputs 0).toNat)
    (hkind_spec : ∀ n g k,
      k < (if isExt then 4 else 3) → decDCL ⟨1, n, g, k, 0⟩ = true →
        ∃ hg : g < (C n).size,
          let op := ((C n).program.lines ⟨g, hg⟩).op
          encOp op = encUnary
            (if k = 0 then 0 else if isExt then 3 * σ.Arity op + k else 2 * σ.Arity op + k))
    (hkind_ex : ∀ n g, g < (C n).size →
      ∃ k < (if isExt then 4 else 3), decDCL ⟨1, n, g, k, 0⟩ = true)
    (hwire_spec : ∀ n g j v, decDCL ⟨2, n, g, j, v⟩ = true ↔
      ∃ (hg : g < (C n).size) (hj : j < σ.Arity ((C n).program.lines ⟨g, hg⟩).op),
        (((C n).program.lines ⟨g, hg⟩).wires ⟨j, hj⟩).toNat = v) :
    ComputableInLogSpace (fun n => (⟨n, C n⟩ : Σ n, Circuit σ n 1))
      encUnary (Circuit.encCircuit encOp 1) := by
  let bound (n : ℕ) : ℕ := A * (n + 1) ^ e
  have hq (n : ℕ) := dcl_queries_correct encOp isExt C decDCL bound n (hsz n) (hfan n)
    (hout_spec n) (hkind_spec n) (hkind_ex n) (hwire_spec n)
  have hchild_sp :
    ComputableInSpaceWithOutput (fun p : (ℕ × ℕ) × ℕ => dclChildOpt decDCL p.1.1 p.1.2 p.2)
      (encProd (encProd encNat encNat) encNat) (encSilentOption encNat)
      fun p => (encProd (encProd encNat encNat) encNat p).length :=
    findCode_zero_inSpace (p := fun (p : (ℕ × ℕ) × ℕ) v => decDCL ⟨2, p.1.1, p.1.2, p.2, v⟩)
      (B := fun p => p.1.1 + p.1.2) (by space) (by space)
  have hnumG_sp : ComputableInSpaceWithOutput (dclNumG isExt decDCL bound) encNat encNat
      fun n => (encNat n).length := by
    have := findCode_zero_inSpace (p := fun n g => !dclHasGate isExt decDCL n g)
      (B := fun n => bound n + 1) (by space [dclHasGate]) (by space [bound])
    space [dclNumG, bound]
  have houtW_sp : ComputableInSpaceWithOutput (dclOutW decDCL bound) encNat encNat
      fun n => (encNat n).length := by
    have := findCode_zero_inSpace (p := fun n w => decDCL ⟨0, n, w, 0, 0⟩)
      (B := fun n => n + bound n) (by space) (by space [bound])
    space [dclOutW, bound]
  have harity_sp : ComputableInSpaceWithOutput (fun p : ℕ × ℕ => dclArity decDCL bound p.1 p.2)
      (encProd encNat encNat) encNat fun p => (encProd encNat encNat p).length := by
    have := findCode_zero_inSpace
      (p := fun (p : ℕ × ℕ) j => (dclChildOpt decDCL p.1 p.2 j).isNone)
      (B := fun p => bound p.1 + 1) (by space) (by space [bound])
    space [dclArity, bound]
  exact Circuit.computableInLogSpace_encCircuit_of_unaryOp_slots encOp C
    (dclNumG isExt decDCL bound) (fun n => 4 * bound n + 5) (dclOutW decDCL bound)
    (fun n g => dclOpNum isExt decDCL n g (dclArity decDCL bound n g))
    (dclArity decDCL bound) (fun n g j => (dclChildOpt decDCL n g j).getD 0)
    ((show PolynomiallyBounded bound by dsimp only [bound]; fun_prop).mono_of_le fun n => by
      rw [(hq n).1]; exact hsz n)
    (by dsimp only [bound]; fun_prop)
    (fun n => (hq n).1.symm) (fun n => (hq n).2.1.symm)
    (fun n g => by rw [(hq n).2.2.2.1 g]; exact (hq n).2.2.2.2 g)
    (fun n g => ((hq n).2.2.2.1 g).symm)
    (fun n g j => by simp [(hq n).2.2.1 g j.val, j.isLt])
    (fun n g hg => by
      have hg' : g < (C n).size := (hq n).1 ▸ hg
      have har := (hq n).2.2.2.1 ⟨g, hg'⟩
      have hfb : σ.Arity ((C n).program.lines ⟨g, hg'⟩).op ≤ bound n :=
        Program.fanInAtMost_iff.mp (hfan n) ⟨g, hg'⟩
      dsimp only [dclOpNum]; rw [har]; split_ifs <;> omega)
    hnumG_sp (by space [bound]) houtW_sp (by space [dclOpNum]) harity_sp (by space)

/-- **`DLOGTIME`-uniform `ACⁱ ⊆ L`-uniform `ACⁱ`**. -/
theorem DLOGTIMEUniformAC_subset_LogspaceUniformAC (i : ℕ) :
    DLOGTIMEUniformAC i ⊆ LogspaceUniformAC i := by
  rintro L ⟨C, d, s, hs, hDCL, hC⟩
  obtain ⟨A, e, hAe⟩ := polynomiallyBounded_iff_le.mp hs
  have hk_spec (n g k : ℕ) (_ : k < (if false then 4 else 3))
      (h : MultiTapeTM.indicator (ac0DirectConnectionLanguage C) ⟨1, n, g, k, 0⟩ = true) :
      ∃ hg : g < (C n).size,
        let op := ((C n).program.lines ⟨g, hg⟩).op
        Unbounded.encOp op = encUnary (if k = 0 then 0 else 2 * op.arity + k) := by
    rw [indicator_eq_true_iff] at h
    obtain ⟨hg, hkn, -⟩ := h
    refine ⟨hg, ?_⟩
    cases hop : ((C n).program.lines ⟨g, hg⟩).op <;>
      (have hk' : k = (AC0GateKind.ofOp ((C n).program.lines ⟨g, hg⟩).op).toNat := hkn.symm
       simp only [hop, AC0GateKind.ofOp, AC0GateKind.toNat] at hk'; subst hk'; rfl)
  have hgen := computableInLogSpace_of_dcl Unbounded.encOp false C
    (MultiTapeTM.indicator (ac0DirectConnectionLanguage C)) A e
    (ComputableInSpaceWithOutput.of_inO (Complexity.computableInO_indicator_of_mem_DTIME hDCL))
    (fun n => (hC n).2.2.1.trans (hAe n))
    (fun n => Circuit.FanInAtMost.mono (hC n).2.2.2 (hAe n))
    (fun n w => by rw [indicator_eq_true_iff]; simp [ac0DirectConnectionLanguage])
    hk_spec
    (fun n g hg => by
      refine ⟨(AC0GateKind.ofOp ((C n).program.lines ⟨g, hg⟩).op).toNat, ?_, ?_⟩
      · cases ((C n).program.lines ⟨g, hg⟩).op <;> simp [AC0GateKind.ofOp, AC0GateKind.toNat]
      · rw [indicator_eq_true_iff]
        exact ⟨hg, rfl, rfl⟩)
    (fun n g j v => by rw [indicator_eq_true_iff]; rfl)
  exact ⟨C, hgen, d, fun n => ⟨(hC n).1, (hC n).2.1⟩⟩

private theorem computableInLogSpace_of_extDCL (C : ∀ n, Circuit Unbounded.extSignature n 1)
    {s : ℕ → ℕ} (hs : PolynomiallyBounded s)
    (hDCL : directConnectionLanguage C ∈ Complexity.DTIME encTC0DCLQuery id)
    (hsz : ∀ n, (C n).size ≤ s n) (hfan : ∀ n, (C n).FanInAtMost (s n)) :
    ComputableInLogSpace (fun n => (⟨n, C n⟩ : Σ n, Circuit Unbounded.extSignature n 1))
      encUnary (Unbounded.encExtCircuit 1) := by
  obtain ⟨A, e, hAe⟩ := polynomiallyBounded_iff_le.mp hs
  refine computableInLogSpace_of_dcl (σ := Unbounded.extSignature) Unbounded.encExtOp true C
    (MultiTapeTM.indicator (directConnectionLanguage C)) A e
    (ComputableInSpaceWithOutput.of_inO (Complexity.computableInO_indicator_of_mem_DTIME hDCL))
    (fun n => (hsz n).trans (hAe n))
    (fun n => Circuit.FanInAtMost.mono (hfan n) (hAe n))
    (fun n w => by rw [indicator_eq_true_iff]; simp [directConnectionLanguage])
    (fun n g k _ h => by
      rw [indicator_eq_true_iff] at h
      obtain ⟨hg, hkn, -⟩ := h
      refine ⟨hg, ?_⟩
      rcases hop : ((C n).program.lines ⟨g, hg⟩).op with (_ | m | m) | m <;>
        (have hk' : k = (TC0GateKind.ofExtOp ((C n).program.lines ⟨g, hg⟩).op).toNat := hkn.symm
         simp only [hop, TC0GateKind.ofExtOp, TC0GateKind.toNat] at hk'; subst hk'; rfl))
    (fun n g hg => by
      refine ⟨(TC0GateKind.ofExtOp ((C n).program.lines ⟨g, hg⟩).op).toNat, ?_, ?_⟩
      · rcases ((C n).program.lines ⟨g, hg⟩).op with (_ | m | m) | m <;>
          simp [TC0GateKind.ofExtOp, TC0GateKind.toNat]
      · rw [indicator_eq_true_iff]
        exact ⟨hg, rfl, rfl⟩)
    (fun n g j v => by
      rw [indicator_eq_true_iff]; simp only [directConnectionLanguage, Set.mem_ofPred_eq])

/-- **`DLOGTIME`-uniform `ACⁱ[q] ⊆ L`-uniform `ACⁱ[q]`**. -/
theorem DLOGTIMEUniformACMod_subset_LogspaceUniformACMod (q i : ℕ) :
    DLOGTIMEUniformACMod q i ⊆ LogspaceUniformACMod q i := by
  rintro L ⟨C, d, s, hs, hDCL, hC⟩
  have hgen := computableInLogSpace_of_extDCL C hs hDCL (fun n => (hC n).2.2.1)
    (fun n => (hC n).2.2.2)
  exact ⟨C, hgen, d, fun n => ⟨(hC n).1, (hC n).2.1⟩⟩

/-- **`DLOGTIME`-uniform `TCⁱ ⊆ L`-uniform `TCⁱ`**. -/
theorem DLOGTIMEUniformTC_subset_LogspaceUniformTC (i : ℕ) :
    DLOGTIMEUniformTC i ⊆ LogspaceUniformTC i := by
  rintro L ⟨C, d, s, hs, hDCL, hC⟩
  have hgen := computableInLogSpace_of_extDCL C hs hDCL (fun n => (hC n).2.2.1)
    (fun n => (hC n).2.2.2)
  exact ⟨C, hgen, d, fun n => ⟨(hC n).1, (hC n).2.1⟩⟩

end Cslib.Circuits.Boolean
