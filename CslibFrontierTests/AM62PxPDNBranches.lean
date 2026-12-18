/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests)

-- `import all` reads the module's private band definitions `band₁`–`band₃` and the branch
-- values of `pdnGroups` and `lumpGroups`, which it has no public section to export.
import all CslibFrontierTests.AM62PxPDN
import CslibFrontier.Languages.Electrical.LosslessBank
import CslibFrontier.Languages.Electrical.FosterReactance

/-! # Branch certificates of the AM62Px power-delivery network

The second part of the pilot #9376 (milestone 2): impedance and admittance enclosures of each
branch of the AM62Px `VDD_CORE` network of `CslibFrontierTests.AM62PxPDN`, on bands covering
`[0, 50 MHz]` and beyond, with the signs of the reactance, and Foster's check on the lossless
idealization of the network. The branch models are those of `pdnGroups` (SPRAC76H, Table 7-9 and
p. 12, with the assumptions stated in `CslibFrontierTests.AM62PxPDN`):

| branch | `R` | intrinsic `L` | loop inductance | `C` |
|---|---|---|---|---|
| VRM and static path | `5 mΩ` | `2.3 nH` | | |
| `0.1 µF` part | `40 mΩ` | `0.5 nH` | `[0, 1.5 nH]` | `0.09 µF` |
| `1 µF` part | `20 mΩ` | `0.6 nH` | `[0, 1.5 nH]` | `0.9 µF` |
| `2.2 µF` part | `15 mΩ` | `0.8 nH` | `[0, 1.5 nH]` | `1.98 µF` |
| `10 µF` part | `10 mΩ` | `1 nH` | `[0, 1.5 nH]` | `9 µF` |

The loop inductance is any real number of `[0, 1.5 nH]` (notes 2 and 8 of Table 7-9), so each
capacitor part is the box `Cslib.Electrical.RLCBox` with `L ∈ [ESL, ESL + 1.5 nH]`. At the top of
the range the part is the block `seriesRLC` of `pdnGroups`, the realization's own branch
(`parts_eq_pdnGroups`).

## Enclosures (`Cslib.Electrical.RLCBox.impedance_holds`)

On the bands `band₁`, `band₂`, `band₃` of the module `AM62PxPDN` (`0–1 MHz`, `1–20 MHz`,
`20–50 MHz`, widened to rational edges in rad/s) and `bandHi` (`ω ≥ 3.1416 · 10⁸ rad/s`, above
`50 MHz`), the tables `vrmTable`, `p100nTable`, `p1uTable`, `p2u2Table` and `p10uTable` state
impedance bounds (resistance, reactance, modulus) and admittance bounds (conductance,
susceptance, modulus) rounded outward to three digits. `table_check` checks by `decide +kernel`
that the closed-form bounds of `Cslib.Electrical.SeriesBranchBounds`, and the admittance bounds
`ImmittanceBounds.inv` derives from them, cover these. The guarantees:

* `vrm_bounds`, `cap_bounds`: for every element value of the box and every `ω > 0` of the band.
* `cap_block_bounds`: the same bounds for the driving-point impedance and admittance of the
  blocks `seriesRLC` of `pdnGroups` (loop inductance `1.5 nH`).

On `band₁` the impedance of a capacitor part has no upper bound (it has a pole at `ω = 0`) and
the admittance no lower bound. On a band that contains a self-resonance for some loop inductance
the admittance bounds are wide: the reactance can vanish there, and `|Y| ≤ 1 / ESR` is all that
remains. Resolving the anti-resonances for the composed target (milestone 3) needs finer bands.

## Signs (`cap_capacitive`, `cap_inductive`)

The self-resonance `1 / √(L C)` of each part moves with the loop inductance. For every loop
inductance in `[0, 1.5 nH]`, each part is capacitive (`X < 0`) for `0 < ω ≤ ω_c` and inductive
(`X > 0`) for `ω ≥ ω_i` (`signTable`, in rad/s):

| part | `ω_c` | `ω_i` | self-resonance over the range |
|---|---|---|---|
| `0.1 µF` | `7.45 · 10⁷` (`11.86 MHz`) | `1.491 · 10⁸` (`23.73 MHz`) | `11.86–23.73 MHz` |
| `1 µF` | `2.3 · 10⁷` (`3.66 MHz`) | `4.304 · 10⁷` (`6.85 MHz`) | `3.66–6.85 MHz` |
| `2.2 µF` | `1.481 · 10⁷` (`2.36 MHz`) | `2.513 · 10⁷` (`4.00 MHz`) | `2.36–4.00 MHz` |
| `10 µF` | `6.666 · 10⁶` (`1.061 MHz`) | `1.055 · 10⁷` (`1.68 MHz`) | `1.06–1.68 MHz` |

The VRM path is inductive on every band (`vrm_bounds`, reactance at least `0`).

## Foster's check on the lossless idealization (`lossless_antiresonance`)

With every resistance set to `0` (ESR, `R_eff` and the VRM's), the lumped network of `lumpGroups`
is the parallel bank `losslessBank` of the inductor `2.3 nH` and four series L–C branches
(`losslessBank_eq_lumpGroups`). Its
susceptance has poles at `ω = 0` and at the self-resonances `ω_k² = 1 / (L_k C_k)` of the four
groups, at `1.06`, `2.36`, `3.66` and `11.86 MHz`; the parts of a group share their resonance, so
the per-part bank has the same poles. By Foster's monotonicity
(`Cslib.Electrical.strictMonoOn_bankSusceptance`) each gap between consecutive poles holds exactly
one anti-resonance, a pole of the reactance, and `fosterGaps` places them in certified brackets
(rad/s):

| gap | bracket | frequency |
|---|---|---|
| `(0, 1.06 MHz)` | `[3.260, 3.261] · 10⁶` | `0.519 MHz` |
| `(1.06, 2.36 MHz)` | `[9.619, 9.620] · 10⁶` | `1.531 MHz` |
| `(2.36, 3.66 MHz)` | `[1.550, 1.551] · 10⁷` | `2.467–2.468 MHz` |
| `(3.66, 11.86 MHz)` | `[6.688, 6.689] · 10⁷` | `10.645 MHz` |

Above `11.86 MHz` the bank is inductive and has no anti-resonance (`lossless_inductive_above`).
So the reactance's zeros (the self-resonances) and poles (the anti-resonances) alternate, from
the pole of the admittance at `0` to the last self-resonance. These are where the lossy network's
`|Z|` peaks; the composed target of milestone 3 should resolve them with band edges near them.
`lossless_admittance` ties the bank's susceptance to the branch blocks `seriesRL 0 L` and
`seriesRLC 0 L C` (the blocks of `lumpGroups` with zero resistance).

## No lossless realization of the network's impedance (`lump_impedance_not_lc`)

A client of `CslibFrontier.Languages.Electrical.FosterReactance` (#11877, milestone 6). The
lumped network `lumpText` has the checked realization `lumpLTI`, and
`Cslib.Electrical.portAdmittance lumpLTI` is its driving-point admittance `Y` as an exact rational
function; its inverse is the driving-point impedance (`Cslib.Electrical.drivingPointImpedance_eq`).
The Foster witness `.realPart 10⁶` (at `ω = 10⁶ rad/s`, about `159 kHz`) has `Re Z (i ω) ≠ 0`, so
no netlist of capacitors and inductors, of any topology, realizes this impedance: whatever
circuit has it needs resistance. The certified target (`|Z| ≤ 10.7 mΩ` on `0–1 MHz`,
`lump_band1`, and the other bands) is a bound rather than an impedance, and Foster's theorem alone
does not refute it for LC networks; for this design's lossless idealization the anti-resonances
above are where `|Z|` is unbounded.

## Kernel cost

Measured on this file with one thread, before `lump_impedance_not_lc` was added (not
re-measured): about 0.65 s of kernel type checking in all, no single
`decide +kernel` check above 0.5 s, and about 5 s and 1.7 GB for the file. The enclosures need no
Sturm check: `table_check` and `signTable_check` are rational arithmetic on the closed-form
bounds.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.AM62PxPDNBranches

open Set Complex Cslib.LinearAlgebra Cslib.Electrical CslibFrontierTests.AM62PxPDN

/-! ### The branches -/

/-- The band above `50 MHz` (above `band₃`, in rad/s). -/
def bandHi : FreqBand := ⟨314160000, none⟩

/-- The VRM and static path of `pdnGroups`: `R = 5 mΩ` (`RVRM + REFF`), `L = 2.3 nH`. -/
def vrmBox : RLBox := ⟨1 / 200, 1 / 200, 23 / 10000000000, 23 / 10000000000⟩

/-- The loop inductance bound `1.5 nH` (Table 7-9, notes 2 and 8). -/
def loopMax : ℚ := 3 / 2000000000

/-- A capacitor part with ESR `R`, intrinsic ESL `esl` and capacitance `C`, with the loop
inductance anywhere in `[0, loopMax]`. -/
def partBox (R esl C : ℚ) : RLCBox := ⟨⟨R, R, esl, esl + loopMax⟩, C, C⟩

/-- The `0.1 µF` part: `40 mΩ`, `0.5 nH`, `0.09 µF` (derated). -/
def p100n : RLCBox := partBox (1 / 25) (1 / 2000000000) (9 / 100000000)

/-- The `1 µF` part: `20 mΩ`, `0.6 nH`, `0.9 µF` (derated). -/
def p1u : RLCBox := partBox (1 / 50) (3 / 5000000000) (9 / 10000000)

/-- The `2.2 µF` part: `15 mΩ`, `0.8 nH`, `1.98 µF` (derated). -/
def p2u2 : RLCBox := partBox (3 / 200) (1 / 1250000000) (99 / 50000000)

/-- The `10 µF` part: `10 mΩ`, `1 nH`, `9 µF` (derated). -/
def p10u : RLCBox := partBox (1 / 100) (1 / 1000000000) (9 / 1000000)

/-- The number of states and the rows `[A, B, C, D]` of a one-port model. -/
def rows {k : ℕ} (G : RatLTI k 1 1) : ℕ × List (List (List ℚ)) := (k, [G.A, G.B, G.C, G.D])

/-- **The blocks of `pdnGroups`** are the VRM path `seriesRL R L` of `vrmBox` and, at the top of
the loop-inductance range, the blocks `seriesRLC R (ESL + 1.5 nH) C` of the parts, in the order
`2.2 µF`, VRM, `1 µF`, `0.1 µF`, `10 µF`. -/
theorem parts_eq_pdnGroups :
    pdnGroups.map (fun g => rows g.model) =
      [rows (seriesRLC p2u2.R₁ p2u2.L₂ p2u2.C₁), rows (seriesRL vrmBox.R₁ vrmBox.L₁),
        rows (seriesRLC p1u.R₁ p1u.L₂ p1u.C₁), rows (seriesRLC p100n.R₁ p100n.L₂ p100n.C₁),
        rows (seriesRLC p10u.R₁ p10u.L₂ p10u.C₁)] := by
  decide +kernel

/-! ### Enclosures -/

/-- A row of an enclosure table: a band and the bounds of the impedance and of the admittance on
it. -/
structure BranchEntry where
  /-- The band. -/
  band : FreqBand
  /-- The impedance bounds. -/
  z : ImmittanceBounds
  /-- The admittance bounds. -/
  y : ImmittanceBounds

/-- The VRM path on the four bands: the bands, then the impedance and admittance bounds. -/
def vrmTable : List BranchEntry := [
  ⟨band₁,
    ⟨some (1/200), some (1/200), some 0, some (29/2000),
      some (499/100000), some (153/10000)⟩,
    ⟨some (213/10), some (201), some (-201), some 0,
      some (653/10), some (201)⟩⟩,
  ⟨band₂,
    ⟨some (1/200), some (1/200), some (9/625), some (29/100),
      some (19/1250), some (29/100)⟩,
    ⟨some (299/5000), some (107/5), some (-327/5), some (-43/250),
      some (69/20), some (327/5)⟩⟩,
  ⟨band₃,
    ⟨some (1/200), some (1/200), some (289/1000), some (723/1000),
      some (289/1000), some (723/1000)⟩,
    ⟨some (957/100000), some (599/10000), some (-173/50), some (-553/1000),
      some (69/50), some (173/50)⟩⟩,
  ⟨bandHi,
    ⟨some (1/200), some (1/200), some (361/500), none,
      some (361/500), none⟩,
    ⟨some 0, some (479/50000), some (-139/100), some 0,
      some 0, some (139/100)⟩⟩]

/-- The part `p100n` on the four bands, for every loop inductance in `[0, 1.5 nH]`. -/
def p100nTable : List BranchEntry := [
  ⟨band₁,
    ⟨some (1/25), some (1/25), none, some (-7/4),
      some (7/4), none⟩,
    ⟨some 0, some (13/1000), some 0, some (57/100),
      some 0, some (57/100)⟩⟩,
  ⟨band₂,
    ⟨some (1/25), some (1/25), some (-177/100), some (163/1000),
      some (399/10000), some (177/100)⟩,
    ⟨some (8/625), some (251/10), some (-251/10), some (251/10),
      some (283/500), some (251/10)⟩⟩,
  ⟨band₃,
    ⟨some (1/25), some (1/25), some (-16/625), some (593/1000),
      some (399/10000), some (119/200)⟩,
    ⟨some (113/1000), some (251/10), some (-251/10), some (16),
      some (42/25), some (251/10)⟩⟩,
  ⟨bandHi,
    ⟨some (1/25), some (1/25), some (121/1000), none,
      some (16/125), none⟩,
    ⟨some 0, some (61/25), some (-781/100), some 0,
      some 0, some (781/100)⟩⟩]

/-- The part `p1u` on the four bands, for every loop inductance in `[0, 1.5 nH]`. -/
def p1uTable : List BranchEntry := [
  ⟨band₁,
    ⟨some (1/50), some (1/50), none, some (-163/1000),
      some (41/250), none⟩,
    ⟨some 0, some (92/125), some 0, some (607/100),
      some 0, some (607/100)⟩⟩,
  ⟨band₂,
    ⟨some (1/50), some (1/50), some (-87/500), some (32/125),
      some (199/10000), some (32/125)⟩,
    ⟨some (61/200), some (501/10), some (-501/10), some (501/10),
      some (39/10), some (501/10)⟩⟩,
  ⟨band₃,
    ⟨some (1/50), some (1/50), some (133/2000), some (657/1000),
      some (347/5000), some (657/1000)⟩,
    ⟨some (29/625), some (83/20), some (-72/5), some (-77/500),
      some (38/25), some (72/5)⟩⟩,
  ⟨bandHi,
    ⟨some (1/50), some (1/50), some (23/125), none,
      some (93/500), none⟩,
    ⟨some 0, some (289/500), some (-269/50), some 0,
      some 0, some (269/50)⟩⟩]

/-- The part `p2u2` on the four bands, for every loop inductance in `[0, 1.5 nH]`. -/
def p2u2Table : List BranchEntry := [
  ⟨band₁,
    ⟨some (3/200), some (3/200), none, some (-659/10000),
      some (169/2500), none⟩,
    ⟨some 0, some (329/100), some 0, some (74/5),
      some 0, some (74/5)⟩⟩,
  ⟨band₂,
    ⟨some (3/200), some (3/200), some (-377/5000), some (143/500),
      some (149/10000), some (143/500)⟩,
    ⟨some (23/125), some (667/10), some (-667/10), some (667/10),
      some (7/2), some (667/10)⟩⟩,
  ⟨band₃,
    ⟨some (3/200), some (3/200), some (193/2000), some (721/1000),
      some (61/625), some (361/500)⟩,
    ⟨some (18/625), some (79/50), some (-103/10), some (-37/200),
      some (69/50), some (103/10)⟩⟩,
  ⟨bandHi,
    ⟨some (3/200), some (3/200), some (249/1000), none,
      some (1/4), none⟩,
    ⟨some 0, some (6/25), some (-4), some 0,
      some 0, some (4)⟩⟩]

/-- The part `p10u` on the four bands, for every loop inductance in `[0, 1.5 nH]`. -/
def p10uTable : List BranchEntry := [
  ⟨band₁,
    ⟨some (1/100), some (1/100), none, some (-197/100000),
      some (101/10000), none⟩,
    ⟨some 0, some (963/10), some 0, some (491/5),
      some 0, some (491/5)⟩⟩,
  ⟨band₂,
    ⟨some (1/100), some (1/100), some (-23/2000), some (157/500),
      some (999/100000), some (157/500)⟩,
    ⟨some (101/1000), some (101), some (-101), some (101),
      some (319/100), some (101)⟩⟩,
  ⟨band₃,
    ⟨some (1/100), some (1/100), some (31/250), some (393/500),
      some (1/8), some (393/500)⟩,
    ⟨some (81/5000), some (639/1000), some (-799/100), some (-101/500),
      some (127/100), some (799/100)⟩⟩,
  ⟨bandHi,
    ⟨some (1/100), some (1/100), some (313/1000), none,
      some (313/1000), none⟩,
    ⟨some 0, some (51/500), some (-319/100), some 0,
      some 0, some (319/100)⟩⟩]

/-- The capacitor parts with their tables. -/
def capTables : List (RLCBox × List BranchEntry) :=
  [(p100n, p100nTable), (p1u, p1uTable), (p2u2, p2u2Table), (p10u, p10uTable)]

/-- **The tables are covered by the closed-form bounds**: valid boxes, VRM bands with `0 ≤ lo`,
and the computed impedance bounds and their reciprocals `inv` cover each row. -/
theorem table_check :
    vrmBox.valid = true ∧
      vrmTable.all (fun e => decide (0 ≤ e.band.lo) &&
        (vrmBox.impedanceBounds e.band).covers e.z &&
        (vrmBox.impedanceBounds e.band).inv.covers e.y) = true ∧
      capTables.all (fun t => t.1.valid && t.2.all fun e =>
        (t.1.impedanceBounds e.band).covers e.z &&
        (t.1.impedanceBounds e.band).inv.covers e.y) = true := by
  decide +kernel

/-- **The VRM path's enclosures**: on each band of `vrmTable`, at every `ω ≥ 0`, the impedance
`5 mΩ + i ω 2.3 nH` and its admittance satisfy the row's bounds. -/
theorem vrm_bounds {e : BranchEntry} (he : e ∈ vrmTable) {ω : ℝ} (h0 : 0 ≤ ω)
    (hω : e.band.Mem ω) :
    e.z.Holds (seriesRLImpedance (1 / 200) (23 / 10000000000) (ω * I)) ∧
      e.y.Holds (seriesRLImpedance (1 / 200) (23 / 10000000000) (ω * I))⁻¹ := by
  obtain ⟨hv, ht, -⟩ := table_check
  rw [List.all_eq_true] at ht
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
  obtain ⟨⟨hlo, hz⟩, hy⟩ := ht e he
  have hm : vrmBox.Mem (1 / 200) (23 / 10000000000) := by
    simp only [RLBox.Mem, vrmBox]; norm_num
  have h := RLBox.impedance_holds hv hlo (by exact_mod_cast hm) h0 hω
  exact ⟨h.mono hz, h.inv.mono hy⟩

/-- **The capacitor parts' enclosures**: for each part `P` with its table, each row, every element
value of the box (in particular every loop inductance in `[0, 1.5 nH]`) and every `ω > 0` of the
row's band, the impedance and the admittance of the part satisfy the row's bounds. -/
theorem cap_bounds {P : RLCBox} {t : List BranchEntry} (hP : (P, t) ∈ capTables)
    {e : BranchEntry} (he : e ∈ t) {R L C : ℝ} (hm : P.Mem R L C) {ω : ℝ} (h0 : 0 < ω)
    (hω : e.band.Mem ω) :
    e.z.Holds (seriesRLCImpedance R L C (ω * I)) ∧
      e.y.Holds (seriesRLCImpedance R L C (ω * I))⁻¹ := by
  obtain ⟨-, -, ht⟩ := table_check
  rw [List.all_eq_true] at ht
  have h1 := ht _ hP
  simp only [Bool.and_eq_true, List.all_eq_true] at h1
  obtain ⟨hv, hrows⟩ := h1
  obtain ⟨hz, hy⟩ := hrows e he
  have h := RLCBox.impedance_holds hv hm h0 hω
  exact ⟨h.mono hz, h.inv.mono hy⟩

/-- A part's box contains its element values with any loop inductance `ℓ ∈ [0, 1.5 nH]`. -/
theorem mem_partBox {R esl C : ℚ} {ℓ : ℝ} (hℓ : ℓ ∈ Icc (0 : ℝ) (3 / 2000000000)) :
    (partBox R esl C).Mem R (esl + ℓ) C := by
  obtain ⟨h1, h2⟩ := hℓ
  refine ⟨⟨⟨le_rfl, le_rfl⟩, ⟨by simp only [partBox]; linarith, ?_⟩⟩, ⟨le_rfl, le_rfl⟩⟩
  simp only [partBox, loopMax]
  push_cast
  linarith

/-- **The blocks of the realization**: for each part, the driving-point impedance and admittance of
its block `seriesRLC R (ESL + 1.5 nH) C` in `pdnGroups` satisfy the bounds of its table. -/
theorem cap_block_bounds {P : RLCBox} {t : List BranchEntry} (hP : (P, t) ∈ capTables)
    {e : BranchEntry} (he : e ∈ t) {ω : ℝ} (h0 : 0 < ω) (hω : e.band.Mem ω) :
    e.z.Holds (drivingPointImpedance (seriesRLC P.R₁ P.L₂ P.C₁).toSystem (ω * I)) ∧
      e.y.Holds (drivingPointAdmittance (seriesRLC P.R₁ P.L₂ P.C₁).toSystem (ω * I)) := by
  have hpos : 0 < P.R₁ ∧ 0 < P.L₂ ∧ 0 < P.C₁ ∧ P.R₁ = P.R₂ ∧ P.C₁ = P.C₂ ∧ P.L₁ ≤ P.L₂ := by
    simp only [capTables, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hP
    rcases hP with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide +kernel
  obtain ⟨hRpos, hL, hC, hR, hC', hLL⟩ := hpos
  have hs : (ω : ℂ) * I ≠ 0 := mul_ne_zero (by exact_mod_cast h0.ne') I_ne_zero
  have hpole : (P.L₂ : ℂ) * P.C₁ * ((ω : ℂ) * I) ^ 2 + P.R₁ * P.C₁ * ((ω : ℂ) * I) + 1 ≠ 0 := by
    intro h0'
    have him := congrArg Complex.im h0'
    simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.one_im, Complex.zero_im, sq, Complex.ratCast_re,
      Complex.ratCast_im, mul_zero, mul_one, zero_mul, sub_zero, add_zero, zero_add] at him
    have hpos_im : (0 : ℝ) < P.R₁ * P.C₁ * ω :=
      mul_pos (mul_pos (by exact_mod_cast hRpos) (by exact_mod_cast hC)) h0
    linarith
  have hm : P.Mem P.R₁ P.L₂ P.C₁ := by
    refine ⟨⟨⟨le_rfl, by rw [hR]⟩, ⟨by exact_mod_cast hLL, le_rfl⟩⟩, ⟨le_rfl, by rw [hC']⟩⟩
  rw [drivingPointImpedance_seriesRLC _ _ _ hL.ne' hC.ne' hs hpole,
    drivingPointAdmittance_seriesRLC _ _ _ hL.ne' hC.ne' hs hpole]
  exact cap_bounds hP he hm h0 hω

/-! ### Signs -/

/-- Per part: below `ω_c` capacitive, above `ω_i` inductive, for every loop inductance. -/
structure SignEntry where
  /-- The part. -/
  part : RLCBox
  /-- The highest frequency checked capacitive. -/
  ωc : ℚ
  /-- The lowest frequency checked inductive. -/
  ωi : ℚ

/-- The sign brackets of the four parts, in rad/s. -/
def signTable : List SignEntry :=
  [⟨p100n, 74500000, 149100000⟩, ⟨p1u, 23000000, 43040000⟩, ⟨p2u2, 14810000, 25130000⟩,
    ⟨p10u, 6666000, 10550000⟩]

/-- The sign checks: a negative upper reactance bound on `[0, ω_c]` and a positive lower one on
`[ω_i, ∞)`. -/
theorem signTable_check :
    signTable.all (fun s => s.part.valid &&
      (s.part.impedanceBounds ⟨0, some s.ωc⟩).imHi.any (· < 0) &&
      (s.part.impedanceBounds ⟨s.ωi, none⟩).imLo.any (0 < ·)) = true := by
  decide +kernel

/-- **Capacitive below `ω_c`**: for each part of `signTable`, every element value of its box
(every loop inductance in `[0, 1.5 nH]`) and every `0 < ω ≤ ω_c`, the reactance is negative. -/
theorem cap_capacitive {s : SignEntry} (hs : s ∈ signTable) {R L C : ℝ} (hm : s.part.Mem R L C)
    {ω : ℝ} (h0 : 0 < ω) (hω : ω ≤ s.ωc) : (seriesRLCImpedance R L C (ω * I)).im < 0 := by
  have h := List.all_eq_true.1 signTable_check s hs
  simp only [Bool.and_eq_true, Option.any_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hv, x, hx, hx0⟩, -⟩ := h
  have hB : (⟨0, some s.ωc⟩ : FreqBand).Mem ω := ⟨by simp, fun b hb => by
    simp only [Option.mem_def, Option.some.injEq] at hb; subst hb; rwa [abs_of_pos h0]⟩
  obtain ⟨-, -, -, h4, -⟩ := RLCBox.impedance_holds hv hm h0 hB
  exact (h4 x hx).trans_lt (by exact_mod_cast hx0)

/-- **Inductive above `ω_i`**: for each part of `signTable`, every element value of its box and
every `ω ≥ ω_i`, the reactance is positive. -/
theorem cap_inductive {s : SignEntry} (hs : s ∈ signTable) {R L C : ℝ} (hm : s.part.Mem R L C)
    {ω : ℝ} (hω : s.ωi ≤ ω) : 0 < (seriesRLCImpedance R L C (ω * I)).im := by
  have h := List.all_eq_true.1 signTable_check s hs
  simp only [Bool.and_eq_true, Option.any_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hv, -⟩, x, hx, hx0⟩ := h
  have hpos : (0 : ℚ) < s.ωi := by
    by_contra hn
    simp [RLCBox.impedanceBounds, RLCBox.reactanceLo, hn] at hx
  have h0 : 0 < ω := lt_of_lt_of_le (by exact_mod_cast hpos) hω
  have hB : (⟨s.ωi, none⟩ : FreqBand).Mem ω := ⟨by rwa [abs_of_pos h0], by simp⟩
  obtain ⟨-, -, h3, -⟩ := RLCBox.impedance_holds hv hm h0 hB
  exact (by exact_mod_cast hx0 : (0 : ℝ) < x).trans_le (h3 x hx)

/-! ### Foster's check on the lossless network -/

/-- The lossless idealization of the lumped network `lumpGroups`: the VRM path's `2.3 nH`, and the
four capacitor groups `10 µF`, `2.2 µF`, `1 µF` and `0.1 µF` as series L–C branches, all
resistances `0`. -/
def losslessBank : List LosslessBranch :=
  [.inductor (23 / 10000000000), .seriesLC (1 / 800000000) (9 / 500000),
    .seriesLC (23 / 10000000000) (99 / 50000000), .seriesLC (21 / 160000000000) (9 / 625000),
    .seriesLC (1 / 2500000000) (9 / 20000000)]

/-- The block of a lossless branch with the resistance `R` restored: `seriesRL R L` or
`seriesRLC R L C`. -/
def withR (R : ℚ) : LosslessBranch → ℕ × List (List (List ℚ))
  | .inductor L => rows (seriesRL R L)
  | .seriesLC L C => rows (seriesRLC R L C)

/-- **`losslessBank` is `lumpGroups` with zero resistance**: the blocks of `lumpGroups` are the
branches of `losslessBank`, reordered, with their resistances restored. -/
theorem losslessBank_eq_lumpGroups :
    lumpGroups.map (fun g => rows g.model) =
      [(3 / 200, 2), (1 / 200, 0), (1 / 800, 3), (1 / 125, 4), (1 / 200, 1)].map
        (fun (p : ℚ × ℕ) => withR p.1 (losslessBank.getD p.2 (.inductor 0))) ∧
      [2, 0, 3, 4, 1].Perm (List.range losslessBank.length) := by
  decide +kernel

/-- The squared self-resonances `1 / (L C)` of the four groups, increasing, in rad²/s². -/
def poles : List ℚ :=
  [400000000000000 / 9, 500000000000000000 / 2277, 100000000000000000 / 189,
    50000000000000000 / 9]

/-- A gap between consecutive squared poles and a bracket `[a, b]` of its anti-resonance. -/
structure FosterGap where
  /-- The lower squared pole. -/
  uLo : ℚ
  /-- The upper squared pole. -/
  uHi : ℚ
  /-- The lower end of the bracket. -/
  a : ℚ
  /-- The upper end of the bracket. -/
  b : ℚ

/-- The four gaps `(0, ω₁²)`, `(ω₁², ω₂²)`, `(ω₂², ω₃²)`, `(ω₃², ω₄²)` with their brackets. -/
def fosterGaps : List FosterGap :=
  [⟨0, 400000000000000 / 9, 3260000, 3261000⟩,
    ⟨400000000000000 / 9, 500000000000000000 / 2277, 9619000, 9620000⟩,
    ⟨500000000000000000 / 2277, 100000000000000000 / 189, 15500000, 15510000⟩,
    ⟨100000000000000000 / 189, 50000000000000000 / 9, 66880000, 66890000⟩]

/-- **The Foster check**: `poles` are the resonances `1 / (L C)` of the series branches, in
increasing order; the gaps run from `0` through consecutive poles; each bracket is accepted; and
above the last pole no branch has a pole. -/
theorem foster_check :
    poles = (losslessBank.filterMap fun
      | .seriesLC L C => some (1 / (L * C))
      | .inductor _ => none) ∧
      poles.Pairwise (· < ·) ∧
      fosterGaps.map (·.uLo) = 0 :: poles.dropLast ∧ fosterGaps.map (·.uHi) = poles ∧
      fosterGaps.all (fun g => bracketOk losslessBank g.uLo (some g.uHi) g.a g.b) = true ∧
      losslessBank.all (·.gapOk (50000000000000000 / 9) none) = true := by
  decide +kernel

/-- **One anti-resonance per gap**: in each gap of `fosterGaps`, the susceptance of the lossless
network has exactly one zero `ν`, an anti-resonance, inside the bracket `(a, b)`; the network is
inductive (`B < 0`) below it in the gap and capacitive above. -/
theorem lossless_antiresonance {g : FosterGap} (hg : g ∈ fosterGaps) :
    ∃ ν : ℝ, (g.a : ℝ) < ν ∧ ν < g.b ∧ ν ∈ gapSet g.uLo (some g.uHi) ∧
      bankSusceptance losslessBank ν = 0 ∧
      ∀ ω ∈ gapSet g.uLo (some g.uHi), (bankSusceptance losslessBank ω < 0 ↔ ω < ν) ∧
        (0 < bankSusceptance losslessBank ω ↔ ν < ω) := by
  obtain ⟨-, -, -, -, h, -⟩ := foster_check
  exact exists_antiresonance (List.all_eq_true.1 h g hg)

/-- **No anti-resonance above the last self-resonance** (`11.86 MHz`): the lossless network is
inductive there. -/
theorem lossless_inductive_above :
    ∀ ω ∈ gapSet (50000000000000000 / 9) none, bankSusceptance losslessBank ω < 0 := by
  obtain ⟨-, -, -, -, -, h⟩ := foster_check
  exact bankSusceptance_neg (by simp [losslessBank]) h

/-- **The susceptance is that of the branch blocks**: at every `ω > 0` away from the four
self-resonance poles (`ω² ∉ poles`), the admittances of the blocks `seriesRL 0 L` and
`seriesRLC 0 L C` (the blocks of `lumpGroups` with zero resistance) add up to `i B (ω)`. -/
theorem lossless_admittance {ω : ℝ} (h0 : 0 < ω) (hpole : ∀ u ∈ poles, ω ^ 2 ≠ (u : ℝ)) :
    drivingPointAdmittance (seriesRL 0 (23 / 10000000000)).toSystem (ω * I) +
      drivingPointAdmittance (seriesRLC 0 (1 / 800000000) (9 / 500000)).toSystem (ω * I) +
      drivingPointAdmittance (seriesRLC 0 (23 / 10000000000) (99 / 50000000)).toSystem (ω * I) +
      drivingPointAdmittance (seriesRLC 0 (21 / 160000000000) (9 / 625000)).toSystem (ω * I) +
      drivingPointAdmittance (seriesRLC 0 (1 / 2500000000) (9 / 20000000)).toSystem (ω * I) =
      bankSusceptance losslessBank ω * I := by
  have hs : (ω : ℂ) * I ≠ 0 := mul_ne_zero (by exact_mod_cast h0.ne') I_ne_zero
  have hRL : ((23 / 10000000000 : ℚ) : ℂ) * ((ω : ℂ) * I) + ((0 : ℚ) : ℂ) ≠ 0 := by
    rw [Rat.cast_zero, add_zero]
    exact mul_ne_zero (by norm_num) hs
  have hsq : ((ω : ℂ) * I) ^ 2 = -((ω ^ 2 : ℝ) : ℂ) := by
    rw [mul_pow, Complex.I_sq]
    push_cast
    ring
  have hbr (L C : ℚ) (hL : L ≠ 0) (hC : C ≠ 0) (hne : ω ^ 2 ≠ ((1 / (L * C) : ℚ) : ℝ)) :
      drivingPointAdmittance (seriesRLC 0 L C).toSystem (ω * I) =
        (LosslessBranch.seriesLC L C).susceptance ω * I := by
    have hL' : (L : ℝ) ≠ 0 := by exact_mod_cast hL
    have hC' : (C : ℝ) ≠ 0 := by exact_mod_cast hC
    have h1 : (1 : ℝ) - (L : ℝ) * C * ω ^ 2 ≠ 0 := by
      intro hEq
      apply hne
      push_cast
      rw [eq_div_iff (mul_ne_zero hL' hC')]
      linarith
    have hp : (L : ℂ) * C * ((ω : ℂ) * I) ^ 2 + ((0 : ℚ) : ℂ) * C * ((ω : ℂ) * I) + 1 ≠ 0 := by
      rw [hsq, Rat.cast_zero, zero_mul, zero_mul, add_zero]
      have heq : (L : ℂ) * C * -((ω ^ 2 : ℝ) : ℂ) + 1 = ((1 - (L : ℝ) * C * ω ^ 2 : ℝ) : ℂ) := by
        push_cast
        ring
      rw [heq]
      exact_mod_cast h1
    have hZ : (LosslessBranch.seriesLC L C).impedance ((ω : ℂ) * I) ≠ 0 := by
      rw [LosslessBranch.impedance, seriesRLCImpedance_mul_I _ _ hC' h0.ne']
      intro hEq
      have him := congrArg Complex.im hEq
      simp only [Complex.zero_im] at him
      have hCω : (C : ℝ) * ω ≠ 0 := mul_ne_zero hC' h0.ne'
      have h2 := congrArg (· * ((C : ℝ) * ω)) him
      simp only [sub_mul, div_mul_cancel₀ _ hCω, zero_mul] at h2
      exact h1 (by nlinarith)
    rw [drivingPointAdmittance_seriesRLC _ _ _ hL hC hs hp]
    simpa [LosslessBranch.impedance] using LosslessBranch.inv_impedance_mul_I
      (b := .seriesLC L C) (by simp [LosslessBranch.capNonzero, hC]) h0.ne' hZ
  have hZ1 : (LosslessBranch.inductor (23 / 10000000000)).impedance ((ω : ℂ) * I) ≠ 0 := by
    rw [LosslessBranch.impedance, seriesRLImpedance_mul_I]
    intro hEq
    have him := congrArg Complex.im hEq
    simp only [Complex.zero_im] at him
    have : (0 : ℝ) < (23 / 10000000000 : ℚ) * ω := by positivity
    linarith
  have e1 := LosslessBranch.inv_impedance_mul_I (b := .inductor (23 / 10000000000)) rfl h0.ne' hZ1
  simp only [LosslessBranch.impedance] at e1
  have hne_of (L C u : ℚ) (hu : u ∈ poles) (heq : (1 / (L * C) : ℚ) = u) :
      ω ^ 2 ≠ ((1 / (L * C) : ℚ) : ℝ) := heq ▸ hpole u hu
  rw [drivingPointAdmittance_seriesRL _ _ (by norm_num) hRL, Rat.cast_zero, e1,
    hbr (1 / 800000000) (9 / 500000) (by norm_num) (by norm_num)
      (hne_of _ _ (400000000000000 / 9) (by simp [poles]) (by norm_num)),
    hbr (23 / 10000000000) (99 / 50000000) (by norm_num) (by norm_num)
      (hne_of _ _ (500000000000000000 / 2277) (by simp [poles]) (by norm_num)),
    hbr (21 / 160000000000) (9 / 625000) (by norm_num) (by norm_num)
      (hne_of _ _ (100000000000000000 / 189) (by simp [poles]) (by norm_num)),
    hbr (1 / 2500000000) (9 / 20000000) (by norm_num) (by norm_num)
      (hne_of _ _ (50000000000000000 / 9) (by simp [poles]) (by norm_num))]
  simp only [bankSusceptance, losslessBank, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil]
  push_cast
  ring

/-! ### No lossless realization -/

/-- **No lossless netlist has the impedance of the lumped AM62Px PDN**: its real part at
`ω = 10⁶ rad/s` is not `0`. -/
theorem lump_impedance_not_lc {c : Netlist} (hc : c.isLC = true) (p : Port) :
    ¬ c.RealizesImpedance p (portAdmittance lumpLTI)⁻¹ :=
  Netlist.not_realizesImpedance_of_fosterRefutes (w := .realPart 1000000) (by decide +kernel) hc p

end CslibFrontierTests.AM62PxPDNBranches
