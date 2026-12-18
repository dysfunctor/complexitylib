/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.TFNP.Oracle.EgidyGlasserPleyer.Codeword
public import CslibFrontier.Computability.Complexity.Classes.TFNP.Oracle.EgidyGlasserPleyer.Machines
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Part

/-!
# Valid and safe triples of the Egidy–Glaßer–Pleyer oracle construction

The oracle construction of Egidy, Glaßer and Pleyer [EgidyGlasserPleyer2026] builds its oracle as
the limit of *valid triples* `(w, ϱ, Δ)`: a partial oracle `w`, defined on all words up to a stage,
together with two partial maps from machine indices to search lengths. `ϱ(j)` is the length from
which on `w` must answer the codewords `code(j, u)` truthfully, by a first bit of an accepting path
of `N_j(u)`; `Δ(i)` is the length `n` at which `w` has defeated the transducer `F_i`, by answering
*no* to its output on `0^n`. A valid triple is *safe* when every valid extension of it can be
extended by one more stage, with any prescribed pattern of words of the search length between.

## Definitions

* `requiredCodewords ϱ`: the set `R_ϱ` [EgidyGlasserPleyer2026, Definition 22].
* `EncodesAt w v`: condition V1d at `v`, `w(v) ∈ β^w(j, u)` for `v = code(j, u) ∈ dom w`. The
  source's condition V1 at `v`, "one of V1a–1d holds", is `v ∈ R_ϱ → EncodesAt w v`: V1a–1c
  together say `v ∉ R_ϱ`.
* `Diagonalizes w i n`: condition V5 for `Δ(i) = n`.
* `domLength w`: `‖w‖`, the least `n` exceeding the length of every word of `dom w`. For
  `dom w = Σ≤s` it is `s + 1`, the length of the source's word encoding of `w`
  [EgidyGlasserPleyer2026, Observation 27].
* `Triple`, its extension order (`≤`), `Triple.Valid` (Definition 22) and `Triple.Safe`
  (Definition 30).
* `initialTriple`: the triple `(0^7, ∅, ∅)` of Claim 28, whose oracle is defined exactly on
  `Σ≤s_0 = Σ≤2`, answering *no*; `0^7` is the source's word encoding of that oracle.

The source's maps `ϱ, Δ : ℕ⁺ → D` are partial maps `ℕ → Part ℕ`, whose pointwise order is the
extension of partial maps; validity asks that their domains lie in `ℕ⁺` and their values in `D`.
The source's `⊒p` (extension with a strictly larger oracle) is not needed separately: the
extensions asked for in the definition of safety and produced by Claims 33 and 34 have strictly
larger domains, and Claims 33 and 34 state `w ≠ w'`.

## Main results

* `isDefinite_verifierPath`: Claim 17. `acceptingPaths_eq_of_eqOn`, `firstBits_eq_of_eqOn`:
  Observation 18, for oracles agreeing below the length of a codeword.
* `Triple.Valid.withRho`, `Triple.Valid.withDelta`: Observations 23 and 24, as the statement that
  only V1 (with the conditions on `ϱ`) and V5 (with the conditions on `Δ`) need checking when `ϱ`,
  respectively `Δ`, changes.
* `Triple.Valid.encodesAt_of_extends`: Claim 25. `Diagonalizes.of_extends`: Claim 26.
* `Triple.Valid.domLength_eq`, `Triple.Valid.domLength_mem`: Observation 27.
* `valid_initialTriple`, `safe_initialTriple`: Claims 28 and 31.
* `Triple.Valid.exists_mem_acceptingPaths`: Claim 29.
* `Triple.Safe.of_le`: Claim 32. `Triple.Valid.valid_of_eqOn`: Claim 33.
* `Triple.Safe.exists_eq_false`: Claim 34. The source extends `w` directly to stage `s_k` by
  "Definition 30"; safety gives one stage at a time, so the extension is built by induction
  (`Triple.Safe.exists_le_dom_eq`).
* `Triple.Valid.withDelta_of_le`, `Triple.Safe.withDelta`: Claims 35 and 36.
* `Triple.Valid.withRho_of_le`, `Triple.Valid.withRho_of_encodesAt`: Claims 37 and 38.
* `Triple.Safe.exists_acceptingPaths_eq_empty`: Claim 39. Its assumption (4) is taken over the
  codewords `code(j, u)` in *C_j*, as the source's proof uses it, not over all of `C`. Its
  conclusion is stated as: some valid extension `(w', ϱ, Δ)` has a word `u` with `code(j, u)` in
  `dom w'` and `α^{w''}(j, u) = ∅` for every extension `w''` of `w'`; with `w'' = ofSet A` this
  says that *N_j^A* rejects `u` for every language `A` extending `w'`.

## References

* [F. Egidy, C. Glaßer, L. Pleyer, *Relativization Barrier for the Q versus Q′ Question*,
  arXiv:2612.11447v1][EgidyGlasserPleyer2026]
-/

public section

namespace Cslib.Complexity.EgidyGlasserPleyer

open OracleComp PartialOracle

/-! ### Stages -/

/-- Stages are strictly increasing. -/
theorem stage_strictMono : StrictMono stage := fun _ _ h =>
  Nat.pow_lt_pow_right (by norm_num) (Nat.pow_lt_pow_right (by norm_num) h)

/-- A stage in `(s_k, s_{k+1}]` is `s_{k+1}`. -/
theorem eq_stage_of_mem_stages {k n : ℕ} (hn : n ∈ stages) (h₁ : stage k < n)
    (h₂ : n ≤ stage (k + 1)) : n = stage (k + 1) := by
  obtain ⟨m, rfl⟩ := hn
  have := stage_strictMono.lt_iff_lt.1 h₁
  have := stage_strictMono.le_iff_le.1 h₂
  rw [show m = k + 1 by omega]

/-- A search length in `(s_k, s_{k+1}]` is `d_k`. -/
theorem eq_of_mem_searchLengths {k n : ℕ} (hn : n ∈ searchLengths) (h₁ : stage k < n)
    (h₂ : n ≤ stage (k + 1)) : n = stage k + 1 := by
  obtain ⟨m, rfl⟩ := hn
  have := stage_strictMono.le_iff_le.1 (Nat.lt_succ_iff.1 h₁)
  have := stage_strictMono.lt_iff_lt.1 (Nat.lt_of_succ_le h₂)
  rw [show m = k by omega]

/-- Every length beyond `s_m` lies in `(s_k, s_{k+1}]` for some `k ≥ m`. -/
private theorem exists_stage_lt_le {m n : ℕ} (h : stage m < n) :
    ∃ k, m ≤ k ∧ stage k < n ∧ n ≤ stage (k + 1) := by
  obtain ⟨⟨K, hKeq⟩, hK⟩ := (isLeast_stageCeil n).1
  rw [← hKeq] at hK
  have hmK : m < K := stage_strictMono.lt_iff_lt.1 (h.trans_le hK)
  refine ⟨K - 1, by omega, lt_of_not_ge fun h' => ?_, by rwa [Nat.sub_add_cancel (by omega)]⟩
  have := (isLeast_stageCeil n).2 ⟨⟨K - 1, rfl⟩, h'⟩
  rw [← hKeq] at this
  have := stage_strictMono.le_iff_le.1 this
  omega

/-! ### Oracles defined up to a length -/

/-- `‖w‖`: the least `n` exceeding the length of every word of `dom w`. For `dom w = Σ≤s` it is
`s + 1` (`domLength_eq`), the length of the word `0^{s+1}` that represents the number
`|w| = 2^{s+1} - 1` [EgidyGlasserPleyer2026, Observation 27]. It is `⊤` when the lengths of
the words of `dom w` are unbounded. -/
@[expose] noncomputable def domLength (w : PartialOracle) : ℕ∞ :=
  ⨅ (n : ℕ) (_ : ∀ v ∈ w.dom, v.length < n), (n : ℕ∞)

theorem domLength_eq {w : PartialOracle} {s : ℕ} (h : w.dom = {v | v.length ≤ s}) :
    domLength w = (s + 1 : ℕ) := by
  refine le_antisymm (iInf₂_le _ fun v hv => ?_) (le_iInf₂ fun n hn => ?_)
  · rw [h] at hv; exact Nat.lt_succ_of_le hv
  · exact Nat.cast_le.2 (by simpa using hn (List.replicate s false) (by rw [h]; simp))

private theorem le_of_dom_eq {w w' : PartialOracle} {a b : ℕ} (hw : w.dom = {v | v.length ≤ a})
    (hw' : w'.dom = {v | v.length ≤ b}) (h : w.dom ⊆ w'.dom) : a ≤ b := by
  have : List.replicate a false ∈ w'.dom := h (by rw [hw]; simp)
  simpa [hw'] using this

private theorem ne_of_dom_eq {w w' : PartialOracle} {a b : ℕ} (hw : w.dom = {v | v.length ≤ a})
    (hw' : w'.dom = {v | v.length ≤ b}) (h : a < b) : w ≠ w' := by
  rintro rfl
  exact absurd (le_of_dom_eq hw' hw (le_refl _)) (by omega)

/-- A proper extension of an oracle defined up to `a` that is defined up to `b` has `a < b`. -/
private theorem lt_of_extends {w w' : PartialOracle} {a b : ℕ} (hw : w.dom = {v | v.length ≤ a})
    (hw' : w'.dom = {v | v.length ≤ b}) (hext : w.Extends w') (hne : w ≠ w') : a < b := by
  rcases (le_of_dom_eq hw hw' hext.dom_subset).lt_or_eq with h | rfl
  · exact h
  · exact absurd (hext.eq_of_dom_subset (by rw [hw, hw'])) hne

/-- An extension of an oracle defined up to `s` agrees with it on `Σ≤n` for `n ≤ s`. -/
private theorem eqOn_of_extends {w w' : PartialOracle} {s n : ℕ}
    (hdom : w.dom = {x | x.length ≤ s}) (hext : w.Extends w') (hn : n ≤ s) :
    Set.EqOn w w' {x | x.length ≤ n} := fun x hx =>
  (extends_iff_eqOn.mp hext (show x ∈ w.dom by rw [hdom]; exact le_trans hx hn)).symm

private theorem eq_none_of_not_mem_dom {w : PartialOracle} {v : List Bool} (h : v ∉ w.dom) :
    w v = none :=
  Option.not_isSome_iff_eq_none.mp h

/-! ### Claim 17 and Observation 18 -/

/-- **Claim 17** [EgidyGlasserPleyer2026]: if `dom w ⊇ Σ<|code(i, u)|`, every path of `N_i^w(u)`
is definite. -/
theorem isDefinite_verifierPath {w : PartialOracle} {i : ℕ} {u y : List Bool}
    (hdom : ∀ v : List Bool, v.length < (code i u).length → v ∈ w.dom)
    (hy : y.length = certLength i u.length) : w.IsDefinite (verifierPath i u y) := fun q hq =>
  hdom _ ((length_le_of_mem_queriesWith_verifierPath _ hy q hq).trans_lt
    (timeBound_lt_length_code i u))

/-- **Observation 18** [EgidyGlasserPleyer2026], for `α`: partial oracles that agree on
`Σ<|code(j, u)|` have the same accepting paths of `N_j(u)`. -/
theorem acceptingPaths_eq_of_eqOn {w w' : PartialOracle} {j : ℕ} {u : List Bool}
    (h : Set.EqOn w w' {v | v.length < (code j u).length}) :
    acceptingPaths w.toSet j u = acceptingPaths w'.toSet j u := by
  ext y
  refine and_congr_right fun hy => ?_
  rw [(interpret_congr_of_eqOn (w := w) (w' := w') (verifierPath j u y) fun q hq =>
    (h ((length_le_of_mem_queriesWith_verifierPath _ hy q hq).trans_lt
      (timeBound_lt_length_code j u))).symm).1]

/-- **Observation 18** [EgidyGlasserPleyer2026], for `β`. -/
theorem firstBits_eq_of_eqOn {w w' : PartialOracle} {j : ℕ} {u : List Bool}
    (h : Set.EqOn w w' {v | v.length < (code j u).length}) :
    firstBits w.toSet j u = firstBits w'.toSet j u := by
  rw [firstBits, firstBits, acceptingPaths_eq_of_eqOn h]

/-! ### The conditions of validity -/

/-- The set `R_ϱ` of codewords `code(j, u)` with `j ∈ dom ϱ` and `|code(j, u)| ≥ ϱ(j)`, on which a
valid oracle must answer truthfully [EgidyGlasserPleyer2026, Definition 22]. -/
@[expose] def requiredCodewords (ϱ : ℕ → Part ℕ) : Set (List Bool) :=
  {v | ∃ j u r, v = code j u ∧ r ∈ ϱ j ∧ r ≤ v.length}

/-- Condition V1d of [EgidyGlasserPleyer2026, Definition 22] at `v`: if `v = code(j, u)` is in
`dom w`, then `w(v) ∈ β^w(j, u)`. -/
@[expose] def EncodesAt (w : PartialOracle) (v : List Bool) : Prop :=
  ∀ j u, v = code j u → ∀ b, w v = some b → b ∈ firstBits w.toSet j u

/-- Condition V5 of [EgidyGlasserPleyer2026, Definition 22] for `Δ(i) = n`: the run of `F_i^w` on
`0^n` is definite, and `w` answers its output *no*. -/
@[expose] def Diagonalizes (w : PartialOracle) (i n : ℕ) : Prop :=
  w.IsDefinite (transducer i (List.replicate n false)) ∧
    w (interpret (m := Id) (languageOracle w.toSet) (transducer i (List.replicate n false))) =
      some false

theorem requiredCodewords_mono {ϱ ϱ' : ℕ → Part ℕ} (h : ϱ ≤ ϱ') :
    requiredCodewords ϱ ⊆ requiredCodewords ϱ' := fun _ ⟨j, u, r, hv, hr, hle⟩ =>
  ⟨j, u, r, hv, h j r hr, hle⟩

theorem encodesAt_of_eq_none {w : PartialOracle} {v : List Bool} (h : w v = none) :
    EncodesAt w v := fun _ _ _ b hb => by simp [h] at hb

/-- `EncodesAt` at `v` depends only on the answers on `Σ<|v|` and at `v`. -/
theorem encodesAt_congr {w w' : PartialOracle} {v : List Bool}
    (h : Set.EqOn w w' {x | x.length < v.length}) (hv : w v = w' v) :
    EncodesAt w v ↔ EncodesAt w' v := by
  refine forall_congr' fun j => forall_congr' fun u => forall_congr' fun hvc => ?_
  subst hvc
  rw [hv, firstBits_eq_of_eqOn h]

/-- **Claim 26** [EgidyGlasserPleyer2026]: V5 is kept under extension. -/
theorem Diagonalizes.of_extends {w w' : PartialOracle} {i n : ℕ} (h : Diagonalizes w i n)
    (hext : w.Extends w') : Diagonalizes w' i n := by
  refine ⟨h.1.of_extends hext, ?_⟩
  rw [(h.1.interpret_eq_of_extends hext).1]
  exact hext h.2

/-! ### Triples -/

/-- A triple `(w, ϱ, Δ)` of [EgidyGlasserPleyer2026, Definition 22]: a partial oracle, the lengths
`ϱ(j)` from which the codewords of `N_j` must be answered truthfully, and the lengths `Δ(i)` at
which `F_i` has been diagonalized against. -/
structure Triple where
  /-- The partial oracle `w`. -/
  oracle : PartialOracle
  /-- `ϱ`: `ϱ(j)` is the length from which the codewords of `N_j` are answered truthfully. -/
  rho : ℕ → Part ℕ
  /-- `Δ`: `F_i` is diagonalized against on the input `0^{Δ(i)}`. -/
  delta : ℕ → Part ℕ

namespace Triple

/-- The extension order `(w, ϱ, Δ) ⊑ (w', ϱ', Δ')` of [EgidyGlasserPleyer2026, Definition 22]:
`w ⊑ w'`, `ϱ ⊆ ϱ'` and `Δ ⊆ Δ'`. -/
instance : PartialOrder Triple where
  le t t' := t.oracle.Extends t'.oracle ∧ t.rho ≤ t'.rho ∧ t.delta ≤ t'.delta
  le_refl t := ⟨.refl _, le_rfl, le_rfl⟩
  le_trans _ _ _ := fun ⟨ho, hr, hd⟩ ⟨ho', hr', hd'⟩ => ⟨ho.trans ho', hr.trans hr', hd.trans hd'⟩
  le_antisymm := by
    rintro ⟨w, r, d⟩ ⟨w', r', d'⟩ ⟨ho, hr, hd⟩ ⟨ho', hr', hd'⟩
    obtain rfl : w = w' := ho.antisymm ho'
    obtain rfl : r = r' := le_antisymm hr hr'
    obtain rfl : d = d' := le_antisymm hd hd'
    rfl

theorem extends_of_le {t t' : Triple} (h : t ≤ t') : t.oracle.Extends t'.oracle := h.1

theorem le_of_extends {t t' : Triple} (h : t.oracle.Extends t'.oracle) (hr : t.rho = t'.rho)
    (hd : t.delta = t'.delta) : t ≤ t' :=
  ⟨h, hr ▸ le_rfl, hd ▸ le_rfl⟩

/-- A *valid* triple [EgidyGlasserPleyer2026, Definition 22]. -/
structure Valid (t : Triple) : Prop where
  /-- `ϱ : ℕ⁺ → D`. -/
  rho_mem : ∀ ⦃j r⦄, r ∈ t.rho j → 1 ≤ j ∧ r ∈ searchLengths
  /-- `Δ : ℕ⁺ → D`. -/
  delta_mem : ∀ ⦃i n⦄, n ∈ t.delta i → 1 ≤ i ∧ n ∈ searchLengths
  /-- V1: on `R_ϱ`, the oracle answers codewords truthfully. -/
  encodesAt : ∀ v ∈ requiredCodewords t.rho, EncodesAt t.oracle v
  /-- V2: the oracle answers *yes* only at lengths in `S ∪ D`. -/
  length_mem : ∀ ⦃v⦄, t.oracle v = some true → v.length ∈ stages ∪ searchLengths
  /-- V3: the oracle is defined exactly on `Σ≤s` for a stage `s`. -/
  dom_eq : ∃ i, t.oracle.dom = {v | v.length ≤ stage i}
  /-- V4: every search space below `‖w‖` contains a word answered *yes*. -/
  exists_mem_searchSpace : ∀ d ∈ searchLengths, (d : ℕ∞) < domLength t.oracle →
    ∃ u ∈ searchSpace d, t.oracle u = some true
  /-- V5: `F_i` is diagonalized against on `0^{Δ(i)}`. -/
  diagonalizes : ∀ ⦃i n⦄, n ∈ t.delta i → Diagonalizes t.oracle i n

namespace Valid

variable {t : Triple}

/-- **Observation 23** [EgidyGlasserPleyer2026]: V2–V5 do not depend on `ϱ`, so changing `ϱ` needs
only V1 and the conditions on `ϱ`. -/
theorem withRho (ht : t.Valid) {ϱ : ℕ → Part ℕ}
    (hmem : ∀ ⦃j r⦄, r ∈ ϱ j → 1 ≤ j ∧ r ∈ searchLengths)
    (henc : ∀ v ∈ requiredCodewords ϱ, EncodesAt t.oracle v) : ({ t with rho := ϱ }).Valid :=
  ⟨hmem, ht.delta_mem, henc, ht.length_mem, ht.dom_eq, ht.exists_mem_searchSpace,
    ht.diagonalizes⟩

/-- **Observation 24** [EgidyGlasserPleyer2026]: V1–V4 do not depend on `Δ`, so changing `Δ` needs
only V5 and the conditions on `Δ`. -/
theorem withDelta (ht : t.Valid) {Δ : ℕ → Part ℕ}
    (hmem : ∀ ⦃i n⦄, n ∈ Δ i → 1 ≤ i ∧ n ∈ searchLengths)
    (hdiag : ∀ ⦃i n⦄, n ∈ Δ i → Diagonalizes t.oracle i n) : ({ t with delta := Δ }).Valid :=
  ⟨ht.rho_mem, hmem, ht.encodesAt, ht.length_mem, ht.dom_eq, ht.exists_mem_searchSpace, hdiag⟩

/-- **Claim 25** [EgidyGlasserPleyer2026]: V1 at the words of `dom w` holds for every extension of
`w`. -/
theorem encodesAt_of_extends (ht : t.Valid) {w' : PartialOracle} (hext : t.oracle.Extends w')
    {v : List Bool} (hR : v ∈ requiredCodewords t.rho) (hv : v ∈ t.oracle.dom) :
    EncodesAt w' v := by
  obtain ⟨i, hdom⟩ := ht.dom_eq
  have h := eqOn_of_extends (n := v.length) hdom hext (by rw [hdom] at hv; exact hv)
  exact (encodesAt_congr
    (fun x (hx : x.length < v.length) => h (show x.length ≤ v.length from hx.le))
    (h (show v.length ≤ v.length from le_rfl))).1 (ht.encodesAt v hR)

/-- **Observation 27** [EgidyGlasserPleyer2026]: `‖w‖ = s + 1` for `dom w = Σ≤s`. -/
theorem domLength_eq (ht : t.Valid) : ∃ i, t.oracle.dom = {v | v.length ≤ stage i} ∧
    domLength t.oracle = (stage i + 1 : ℕ) := by
  obtain ⟨i, h⟩ := ht.dom_eq
  exact ⟨i, h, EgidyGlasserPleyer.domLength_eq h⟩

/-- **Observation 27** [EgidyGlasserPleyer2026]: `‖w‖ ∈ D`; in particular `‖w‖` is finite. -/
theorem domLength_mem (ht : t.Valid) : (domLength t.oracle).toNat ∈ searchLengths := by
  obtain ⟨i, -, h⟩ := ht.domLength_eq
  exact ⟨i, by rw [h, ENat.toNat_natCast]⟩

/-- **Claim 29** [EgidyGlasserPleyer2026]: at a codeword `code(i, v) ∈ R_ϱ ∩ dom w`, some accepting
path of `N_i^w(v)` starts with the bit `w(code(i, v))`. -/
theorem exists_mem_acceptingPaths (ht : t.Valid) {i : ℕ} {v : List Bool} {b : Bool}
    (hb : t.oracle (code i v) = some b) (hR : code i v ∈ requiredCodewords t.rho) :
    ∃ a ∈ acceptingPaths t.oracle.toSet i v, a.head? = some b :=
  ht.encodesAt _ hR i v rfl b hb

/-- The accepting paths of `N_j^w(u)` for a codeword `code(j, u) ∈ dom w` do not change under
extension, by Claim 17 [EgidyGlasserPleyer2026, end of the proof of Claim 39]. -/
theorem acceptingPaths_eq_of_extends (ht : t.Valid) {j : ℕ} {u : List Bool}
    (hu : code j u ∈ t.oracle.dom) {w' : PartialOracle} (hext : t.oracle.Extends w') :
    acceptingPaths w'.toSet j u = acceptingPaths t.oracle.toSet j u := by
  obtain ⟨i, hdom⟩ := ht.dom_eq
  have h := eqOn_of_extends (n := (code j u).length) hdom hext (by rw [hdom] at hu; exact hu)
  exact (acceptingPaths_eq_of_eqOn fun x (hx : x.length < (code j u).length) =>
    h (show x.length ≤ (code j u).length from hx.le)).symm

/-- **Claim 35** [EgidyGlasserPleyer2026]: restricting `Δ` keeps validity. -/
theorem withDelta_of_le (ht : t.Valid) {Δ : ℕ → Part ℕ} (h : Δ ≤ t.delta) :
    ({ t with delta := Δ }).Valid :=
  ht.withDelta (fun _ _ hn => ht.delta_mem (h _ _ hn)) fun _ _ hn => ht.diagonalizes (h _ _ hn)

/-- **Claim 37** [EgidyGlasserPleyer2026]: restricting `ϱ` keeps validity. -/
theorem withRho_of_le (ht : t.Valid) {ϱ : ℕ → Part ℕ} (h : ϱ ≤ t.rho) :
    ({ t with rho := ϱ }).Valid :=
  ht.withRho (fun _ _ hr => ht.rho_mem (h _ _ hr)) fun v hv =>
    ht.encodesAt v (requiredCodewords_mono h hv)

/-- **Claim 38** [EgidyGlasserPleyer2026]: changing `ϱ` keeps validity when V1d holds on the new
words of `R_ϱ`. The source assumes that the new `ϱ` extends the old one; the proof does not need
it. -/
theorem withRho_of_encodesAt (ht : t.Valid) {ϱ : ℕ → Part ℕ}
    (hmem : ∀ ⦃j r⦄, r ∈ ϱ j → 1 ≤ j ∧ r ∈ searchLengths)
    (henc : ∀ v ∈ requiredCodewords ϱ, v ∉ requiredCodewords t.rho → EncodesAt t.oracle v) :
    ({ t with rho := ϱ }).Valid :=
  ht.withRho hmem fun v hv => by
    by_cases hv' : v ∈ requiredCodewords t.rho
    · exact ht.encodesAt v hv'
    · exact henc v hv hv'

end Valid

end Triple

/-! ### Claim 28: the initial triple -/

/-- The oracle `0^7` of [EgidyGlasserPleyer2026, Claim 28]: defined exactly on `Σ≤s_0 = Σ≤2`,
answering *no*. -/
@[expose] def initialOracle : PartialOracle := fun v =>
  if v.length ≤ stage 0 then some false else none

/-- The triple `(0^7, ∅, ∅)` of [EgidyGlasserPleyer2026, Claim 28]. -/
@[expose] def initialTriple : Triple := ⟨initialOracle, fun _ => Part.none, fun _ => Part.none⟩

theorem dom_initialOracle : initialOracle.dom = {v | v.length ≤ stage 0} := by
  ext v
  by_cases h : v.length ≤ stage 0 <;> simp [initialOracle, h]

/-- **Claim 28** [EgidyGlasserPleyer2026]: `(0^7, ∅, ∅)` is valid. -/
theorem valid_initialTriple : initialTriple.Valid where
  rho_mem _ _ h := absurd h (Part.notMem_none _)
  delta_mem _ _ h := absurd h (Part.notMem_none _)
  encodesAt := fun _ ⟨_, _, _, _, h, _⟩ => absurd h (Part.notMem_none _)
  length_mem v h := by
    simp only [initialTriple, initialOracle] at h
    split_ifs at h
    simp at h
  dom_eq := ⟨0, dom_initialOracle⟩
  exists_mem_searchSpace := by
    rintro _ ⟨k, rfl⟩ h
    rw [initialTriple, EgidyGlasserPleyer.domLength_eq dom_initialOracle, Nat.cast_lt] at h
    exact absurd (stage_strictMono.monotone (Nat.zero_le k)) (by simp only at h; omega)
  diagonalizes _ _ h := absurd h (Part.notMem_none _)

namespace Triple

/-! ### Claim 33 -/

section Claim33

variable {t : Triple} {w' ŵ : PartialOracle} {i : ℕ}

private theorem encodesAt_of_eqOn_stage (ht' : ({ t with oracle := w' }).Valid)
    (hdom' : w'.dom = {v | v.length ≤ stage i}) (hdom : ŵ.dom = w'.dom)
    (heq : Set.EqOn ŵ w' {v | v.length < stage i})
    (henc : ∀ v : List Bool, v.length = stage i → ŵ v ≠ w' v →
      v ∈ requiredCodewords t.rho → EncodesAt ŵ v)
    (v : List Bool) (hR : v ∈ requiredCodewords t.rho) : EncodesAt ŵ v := by
  by_cases hv : v ∈ ŵ.dom
  · have hle : v.length ≤ stage i := by rw [hdom, hdom'] at hv; exact hv
    by_cases hne : ŵ v = w' v
    · exact (encodesAt_congr (w := ŵ) (w' := w') (fun x hx => heq (lt_of_lt_of_le hx hle)) hne).2
        (ht'.encodesAt v hR)
    · refine henc v (le_antisymm hle (not_lt.1 fun hlt => hne (heq hlt))) hne hR
  · exact encodesAt_of_eq_none (eq_none_of_not_mem_dom hv)

private theorem exists_mem_searchSpace_of_eqOn (ht' : ({ t with oracle := w' }).Valid)
    (hdom' : w'.dom = {v | v.length ≤ stage i}) (hdom : ŵ.dom = w'.dom)
    (heq : Set.EqOn ŵ w' {v | v.length < stage i}) (d : ℕ) (hd : d ∈ searchLengths)
    (hlt : d < domLength ŵ) : ∃ u ∈ searchSpace d, ŵ u = some true := by
  rw [domLength, hdom, ← domLength, EgidyGlasserPleyer.domLength_eq hdom', Nat.cast_lt] at hlt
  have hne : d ≠ stage i := fun h =>
    Set.disjoint_left.1 disjoint_stages_searchLengths ⟨i, h.symm⟩ hd
  have hlt' : (d : ℕ∞) < domLength w' := by
    rw [EgidyGlasserPleyer.domLength_eq hdom', Nat.cast_lt]; exact hlt
  obtain ⟨u, hu, hu'⟩ := ht'.exists_mem_searchSpace d hd hlt'
  refine ⟨u, hu, ?_⟩
  rw [heq (show u.length < stage i by rw [length_eq_of_mem_searchSpace hu]; omega)]
  exact hu'

/-- **Claim 33** [EgidyGlasserPleyer2026]: let `(w', ϱ, Δ)` be a valid proper extension of the
valid `(w, ϱ, Δ)`, with `dom w' = Σ≤s_i`. Changing `w'` only at words of length `s_i`, and only
where V1 holds for the result, gives a valid proper extension of `(w, ϱ, Δ)`. -/
theorem Valid.valid_of_eqOn (ht : t.Valid) (ht' : ({ t with oracle := w' }).Valid)
    (hle : t ≤ { t with oracle := w' }) (hne : t.oracle ≠ w')
    (hdom' : w'.dom = {v | v.length ≤ stage i}) (hdom : ŵ.dom = w'.dom)
    (heq : Set.EqOn ŵ w' {v | v.length < stage i})
    (henc : ∀ v : List Bool, v.length = stage i → ŵ v ≠ w' v →
      v ∈ requiredCodewords t.rho → EncodesAt ŵ v) :
    ({ t with oracle := ŵ }).Valid ∧ t ≤ { t with oracle := ŵ } ∧ t.oracle ≠ ŵ := by
  obtain ⟨m, hdomw⟩ := ht.dom_eq
  have hext : t.oracle.Extends w' := extends_of_le hle
  have hmi := stage_strictMono.lt_iff_lt.1 (lt_of_extends hdomw hdom' hext hne)
  have hext' : t.oracle.Extends ŵ := extends_iff_eqOn.2 fun v hv => by
    have hv' : v.length < stage i := by
      rw [hdomw] at hv; exact lt_of_le_of_lt hv (stage_strictMono hmi)
    rw [heq hv', extends_iff_eqOn.1 hext (show v ∈ t.oracle.dom from hv)]
  refine ⟨⟨ht'.rho_mem, ht'.delta_mem, encodesAt_of_eqOn_stage ht' hdom' hdom heq henc,
    fun v hv => ?_, ⟨i, hdom.trans hdom'⟩, exists_mem_searchSpace_of_eqOn ht' hdom' hdom heq,
    fun _ _ hn => (ht.diagonalizes hn).of_extends hext'⟩, le_of_extends hext' rfl rfl,
    ne_of_dom_eq hdomw (hdom.trans hdom') (stage_strictMono hmi)⟩
  dsimp only at hv
  have hle : v.length ≤ stage i := by
    have : v ∈ ŵ.dom := by simp [hv]
    rw [hdom, hdom'] at this; exact this
  rcases hle.lt_or_eq with hlt | heq'
  · exact ht'.length_mem (show w' v = some true by rw [← heq hlt, hv])
  · exact Or.inl ⟨i, heq'.symm⟩

end Claim33

/-! ### Safe triples -/

/-- A *safe* triple [EgidyGlasserPleyer2026, Definition 30]: a valid triple such that every valid
extension `(w', ϱ, Δ)` with `dom w' = Σ≤s_i` and every `W ⊆ Σ^{d_i}` meeting the search space
`S_{d_i}` have a valid extension `(w'', ϱ, Δ)` with `dom w'' = Σ≤s_{i+1}` whose words of length
`d_i` answered *yes* are exactly those of `W`. -/
structure Safe (t : Triple) : Prop extends t.Valid where
  /-- Every valid extension can be extended by one stage, with any admissible `W`. -/
  extend : ∀ (w' : PartialOracle) (i : ℕ), ({ t with oracle := w' }).Valid →
    t ≤ { t with oracle := w' } → w'.dom = {v | v.length ≤ stage i} →
    ∀ W ⊆ {v : List Bool | v.length = stage i + 1}, (W ∩ searchSpace (stage i + 1)).Nonempty →
    ∃ w'' : PartialOracle, ({ t with oracle := w'' }).Valid ∧
      ({ t with oracle := w' } : Triple) ≤ { t with oracle := w'' } ∧
      w''.dom = {v | v.length ≤ stage (i + 1)} ∧
      ∀ v : List Bool, v.length = stage i + 1 → (w'' v = some true ↔ v ∈ W)

namespace Safe

variable {t : Triple}

/-- **Claim 32** [EgidyGlasserPleyer2026]: every valid extension of a safe triple with the same `ϱ`
and `Δ` is safe. -/
theorem of_le (ht : t.Safe) {w' : PartialOracle} (hv : ({ t with oracle := w' }).Valid)
    (hle : t ≤ { t with oracle := w' }) : ({ t with oracle := w' }).Safe :=
  ⟨hv, fun w'' i hv' hle' hdom W hW hne =>
    ht.extend w'' i hv' (le_trans hle hle') hdom W hW hne⟩

/-- Safety extends a triple stage by stage: a safe triple with `dom w = Σ≤s_m` has a valid
extension `(w', ϱ, Δ)` with `dom w' = Σ≤s_k` for every `k ≥ m`. -/
theorem exists_le_dom_eq (ht : t.Safe) {m k : ℕ} (hdom : t.oracle.dom = {v | v.length ≤ stage m})
    (hmk : m ≤ k) : ∃ w' : PartialOracle, ({ t with oracle := w' }).Valid ∧
      t ≤ { t with oracle := w' } ∧ w'.dom = {v | v.length ≤ stage k} := by
  induction k, hmk using Nat.le_induction with
  | base => exact ⟨t.oracle, ht.toValid, le_rfl, hdom⟩
  | succ k _ ih =>
    obtain ⟨w', hv, hle, hdom'⟩ := ih
    obtain ⟨u, hu⟩ := Set.nonempty_of_ncard_ne_zero
      (s := searchSpace (stage k + 1))
      (by have := three_le_ncard_searchSpace (d := stage k + 1) ⟨k, rfl⟩; omega)
    obtain ⟨w'', hv', hle', hdom'', -⟩ := ht.extend w' k hv hle hdom' (searchSpace (stage k + 1))
      (fun _ => length_eq_of_mem_searchSpace) ⟨u, hu, hu⟩
    exact ⟨w'', hv', le_trans hle hle', hdom''⟩

/-- The oracle of Claim 34: `w₁`, answering *no* at the words of length `s` outside `R_ϱ`. -/
private noncomputable def falseOutside (w : PartialOracle) (ϱ : ℕ → Part ℕ) (s : ℕ) :
    PartialOracle :=
  open Classical in fun x => if x.length = s ∧ x ∉ requiredCodewords ϱ then some false else w x

/-- **Claim 34** [EgidyGlasserPleyer2026]: a word `u ∉ dom w` outside `R_ϱ` is answered *no* by
some valid proper extension of a safe triple. -/
theorem exists_eq_false (ht : t.Safe) {u : List Bool} (hu : u ∉ t.oracle.dom)
    (hR : u ∉ requiredCodewords t.rho) : ∃ w' : PartialOracle, ({ t with oracle := w' }).Valid ∧
      t ≤ { t with oracle := w' } ∧ t.oracle ≠ w' ∧ w' u = some false := by
  classical
  obtain ⟨m, hdom⟩ := ht.dom_eq
  obtain ⟨k, hmk, hk, hk'⟩ := exists_stage_lt_le (m := m) (n := u.length)
    (lt_of_not_ge fun h => hu (by rw [hdom]; exact h))
  obtain ⟨ŵ, hv, hle, hdomŵ⟩ := ht.exists_le_dom_eq hdom hmk
  obtain ⟨v, hvS, hvu⟩ := Set.exists_ne_of_one_lt_ncard (s := searchSpace (stage k + 1))
    (by have := three_le_ncard_searchSpace (d := stage k + 1) ⟨k, rfl⟩; omega) u
  obtain ⟨w₁, hv₁, hle', hdom₁, hW⟩ := ht.extend ŵ k hv hle hdomŵ {v}
    (by simpa using length_eq_of_mem_searchSpace hvS) ⟨v, rfl, hvS⟩
  have hlt := (stage_strictMono.monotone hmk).trans_lt (stage_strictMono k.lt_succ_self)
  have hle₁t : t ≤ { t with oracle := w₁ } := le_trans hle hle'
  have hdomeq : (falseOutside w₁ t.rho (stage (k + 1))).dom = w₁.dom := by
    ext x
    by_cases hx : x.length = stage (k + 1) ∧ x ∉ requiredCodewords t.rho
    · simp only [mem_dom, falseOutside, ite_eq_left hx, Option.isSome_some, true_iff]
      exact (show x ∈ w₁.dom by rw [hdom₁]; exact hx.1.le)
    · simp only [mem_dom, falseOutside, ite_eq_right hx]
  obtain ⟨hvalid, hle'', hne⟩ := ht.toValid.valid_of_eqOn hv₁ hle₁t
    (ne_of_dom_eq hdom hdom₁ hlt) hdom₁ hdomeq
    (fun x hx => by simp [falseOutside, show x.length ≠ stage (k + 1) from hx.ne])
    (fun x _ hne hxR => absurd hxR (by
      by_contra hxR'
      exact hne (by simp [falseOutside, hxR'])))
  refine ⟨_, hvalid, hle'', hne, ?_⟩
  by_cases hus : u.length = stage (k + 1)
  · simp [falseOutside, hus, hR]
  rw [show falseOutside w₁ t.rho (stage (k + 1)) u = w₁ u by simp [falseOutside, hus]]
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp
    (show u ∈ w₁.dom by rw [hdom₁]; exact hk')
  rw [hb]
  cases b
  · rfl
  rcases hv₁.length_mem hb with hS | hD
  · exact absurd (eq_stage_of_mem_stages hS hk hk') hus
  · exact absurd ((hW u (eq_of_mem_searchLengths hD hk hk')).1 hb) hvu.symm

/-- **Claim 36** [EgidyGlasserPleyer2026]: extending `Δ` keeps safety when it keeps validity. -/
theorem withDelta (ht : t.Safe) {Δ : ℕ → Part ℕ} (hv : ({ t with delta := Δ }).Valid)
    (hle : t.delta ≤ Δ) : ({ t with delta := Δ }).Safe := by
  refine ⟨hv, fun w' i hv' hle' hdom W hW hne => ?_⟩
  have hext := extends_of_le hle'
  obtain ⟨w'', hv'', hle'', hdom'', hW''⟩ :=
    ht.extend w' i (hv'.withDelta_of_le hle) (le_of_extends hext rfl rfl) hdom W hW hne
  have hext'' : w'.Extends w'' := extends_of_le hle''
  refine ⟨w'', hv''.withDelta hv.delta_mem fun _ _ hn => ?_, le_of_extends hext'' rfl rfl,
    hdom'', hW''⟩
  exact (hv.diagonalizes hn).of_extends (hext.trans hext'')

end Safe

end Triple

/-! ### Claim 31 -/

/-- The extension of Claim 31: `w`, answering the remaining words of `Σ≤s` by membership in `W`. -/
private noncomputable def extendBy (w : PartialOracle) (s : ℕ) (W : Set (List Bool)) :
    PartialOracle :=
  open Classical in
  fun v => if v ∈ w.dom then w v else if v.length ≤ s then some (decide (v ∈ W)) else none

private theorem valid_extendBy {w : PartialOracle} {i : ℕ}
    (hv : (⟨w, fun _ => Part.none, fun _ => Part.none⟩ : Triple).Valid)
    (hdom : w.dom = {v | v.length ≤ stage i}) {W : Set (List Bool)}
    (hW : W ⊆ {v : List Bool | v.length = stage i + 1})
    (hne : (W ∩ searchSpace (stage i + 1)).Nonempty) :
    (⟨extendBy w (stage (i + 1)) W, fun _ => Part.none, fun _ => Part.none⟩ : Triple).Valid ∧
      (extendBy w (stage (i + 1)) W).dom = {v | v.length ≤ stage (i + 1)} := by
  classical
  have hdom' : (extendBy w (stage (i + 1)) W).dom = {v | v.length ≤ stage (i + 1)} := by
    ext v
    by_cases hv : v ∈ w.dom
    · have hl : v.length ≤ stage (i + 1) := by
        rw [hdom] at hv; exact hv.trans (stage_strictMono i.lt_succ_self).le
      rw [mem_dom] at hv
      simp [extendBy, hv, hl]
    · rw [mem_dom] at hv
      by_cases hl : v.length ≤ stage (i + 1) <;> simp [extendBy, hv, hl]
  have hnot : ∀ v : List Bool, stage i < v.length → v ∉ w.dom := fun v hv h => by
    rw [hdom] at h; exact absurd h (not_le.2 hv)
  refine ⟨⟨fun _ _ h => absurd h (Part.notMem_none _), fun _ _ h => absurd h (Part.notMem_none _),
    fun _ ⟨_, _, _, _, h, _⟩ => absurd h (Part.notMem_none _), fun v h => ?_, ⟨i + 1, hdom'⟩,
    fun d hd hlt => ?_, fun _ _ h => absurd h (Part.notMem_none _)⟩, hdom'⟩
  · by_cases hv' : v ∈ w.dom
    · simp only [extendBy, ite_eq_left hv'] at h; exact hv.length_mem h
    · simp only [extendBy, ite_eq_right hv'] at h
      split_ifs at h
      simp only [Option.some.injEq, decide_eq_true_eq] at h
      exact Or.inr ⟨i, (hW h).symm⟩
  · rw [EgidyGlasserPleyer.domLength_eq hdom', Nat.cast_lt] at hlt
    by_cases hd' : (d : ℕ∞) < domLength w
    · obtain ⟨u, hu, hu'⟩ := hv.exists_mem_searchSpace d hd hd'
      dsimp only at hu'
      exact ⟨u, hu, by simp [extendBy, show u ∈ w.dom by simp [hu'], hu']⟩
    · rw [EgidyGlasserPleyer.domLength_eq hdom, Nat.cast_lt] at hd'
      obtain rfl := eq_of_mem_searchLengths (k := i) hd (by omega) (by omega)
      obtain ⟨u, huW, huS⟩ := hne
      have hlen := length_eq_of_mem_searchSpace huS
      refine ⟨u, huS, ?_⟩
      simp [extendBy, hnot u (by omega), hlen, huW,
        (stage_add_one_lt_stage_succ i).le]

/-- **Claim 31** [EgidyGlasserPleyer2026]: `(0^7, ∅, ∅)` is safe. -/
theorem safe_initialTriple : initialTriple.Safe := by
  classical
  refine ⟨valid_initialTriple, fun w' i hv _ hdom W hW hne => ?_⟩
  obtain ⟨hv', hdom'⟩ := valid_extendBy hv hdom hW hne
  refine ⟨_, hv', Triple.le_of_extends (fun v b h => ?_) rfl rfl, hdom', fun v hv => ?_⟩
  · dsimp only at h
    simp [extendBy, h]
  · have : v ∉ w'.dom := fun h => by rw [hdom] at h; simp only [Set.mem_ofPred_eq] at h; omega
    simp [extendBy, this, hv, (stage_add_one_lt_stage_succ i).le]

namespace Triple

/-! ### Claim 39 -/

section Claim39

variable {t : Triple} {j : ℕ}

/-- `ϱ ∪ {j ↦ r}` for `j ∉ dom ϱ`. -/
private theorem le_update {ϱ : ℕ → Part ℕ} (hj : ¬ (ϱ j).Dom) (r : ℕ) :
    ϱ ≤ Function.update ϱ j (Part.some r) := fun j' r' hr' => by
  have : j' ≠ j := fun h => hj (Part.dom_iff_mem.2 ⟨r', h ▸ hr'⟩)
  rwa [Function.update_of_ne this]

/-- A word of `R_{ϱ ∪ {j ↦ r}} \ R_ϱ` is a codeword `code(j, u)` of length at least `r`. -/
private theorem exists_of_mem_requiredCodewords_update {ϱ : ℕ → Part ℕ} {r : ℕ} {v : List Bool}
    (hv : v ∈ requiredCodewords (Function.update ϱ j (Part.some r)))
    (hv' : v ∉ requiredCodewords ϱ) : ∃ u, v = code j u ∧ r ≤ v.length := by
  obtain ⟨j', u, r', rfl, hr', hle⟩ := hv
  by_cases h : j' = j
  · subst h
    rw [Function.update_self, Part.mem_some_iff] at hr'
    exact ⟨u, rfl, hr' ▸ hle⟩
  · rw [Function.update_of_ne h] at hr'
    exact absurd ⟨j', u, r', rfl, hr', hle⟩ hv'

/-- The first part of the proof of Claim 39: `(w, ϱ ∪ {j ↦ ‖w‖}, Δ)` is valid. -/
private theorem Valid.valid_update (ht : t.Valid) (hj : 1 ≤ j) (hjρ : ¬ (t.rho j).Dom) :
    ({ t with rho := Function.update t.rho j (Part.some (domLength t.oracle).toNat) }).Valid := by
  refine ht.withRho_of_encodesAt (fun j' r hr => ?_) fun v hv hv' => ?_
  · by_cases h : j' = j
    · subst h
      rw [Function.update_self, Part.mem_some_iff] at hr
      exact ⟨hj, hr ▸ ht.domLength_mem⟩
    · rw [Function.update_of_ne h] at hr; exact ht.rho_mem hr
  · obtain ⟨u, -, hle⟩ := exists_of_mem_requiredCodewords_update hv hv'
    obtain ⟨i, hdom, hlen⟩ := ht.domLength_eq
    rw [hlen, ENat.toNat_natCast] at hle
    refine encodesAt_of_eq_none (eq_none_of_not_mem_dom fun h => ?_)
    rw [hdom] at h; simp only [Set.mem_ofPred_eq] at h; omega

/-- The oracle `ŵ` of Claim 39: `w'`, answering the codewords `code(j, u)` of length `s` by the
least first bit of an accepting path of `N_j^{w'}(u)`. -/
private noncomputable def leastBits (w' : PartialOracle) (j s : ℕ) : PartialOracle :=
  open Classical in fun v => if v.length = s ∧ v ∈ codewordsFor j then
    some (decide (false ∉ firstBits w'.toSet j (codeArgs v).2)) else w' v

/-- The least first bit is a first bit, when there is an accepting path. -/
private theorem decide_mem_firstBits {A : Set (List Bool)} {u : List Bool}
    [Decidable (false ∉ firstBits A j u)] (h : (acceptingPaths A j u).Nonempty) :
    decide (false ∉ firstBits A j u) ∈ firstBits A j u := by
  by_cases hf : false ∈ firstBits A j u
  · simp [hf]
  · obtain ⟨y, hy⟩ := h
    obtain ⟨b, hb⟩ : ∃ b, y.head? = some b := by
      cases y with
      | nil => simp [acceptingPaths, Set.mem_ofPred_eq] at hy
               have := one_le_certLength j u.length; omega
      | cons b _ => exact ⟨b, rfl⟩
    cases b
    · exact absurd ⟨y, hy, hb⟩ hf
    · rw [show decide (false ∉ firstBits A j u) = true by simp [hf]]
      exact ⟨y, hy, hb⟩

/-- `ŵ` answers the codewords `code(j, u)` of length `s_{i+1}` truthfully, given accepting paths
there. -/
private theorem encodesAt_leastBits {w' : PartialOracle} {s : ℕ}
    (hα : ∀ u, (code j u).length = s → (acceptingPaths w'.toSet j u).Nonempty)
    {v : List Bool} (hv : v.length = s ∧ v ∈ codewordsFor j) : EncodesAt (leastBits w' j s) v := by
  classical
  obtain ⟨hs, u, rfl⟩ := hv
  intro j' u' h b hb
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (code_injective (a₁ := (j, u)) (a₂ := (j', u')) h)
  have heq : Set.EqOn (leastBits w' j s) w' {x | x.length < (code j u).length} := fun x hx => by
    simp [leastBits, show x.length ≠ s by simp only [Set.mem_ofPred_eq] at hx; omega]
  rw [firstBits_eq_of_eqOn heq]
  simp only [leastBits, hs, true_and, show code j u ∈ codewordsFor j from ⟨u, rfl⟩, ite_true,
    codeArgs_code, Option.some.injEq] at hb
  exact hb ▸ decide_mem_firstBits (hα u hs)

/-- The safety part of the proof of Claim 39, under its assumption (4) on `C_j`. -/
private theorem Safe.extend_update (ht : t.Safe) (hj : 1 ≤ j) (hjρ : ¬ (t.rho j).Dom)
    (h4 : ∀ w' : PartialOracle, ({ t with oracle := w' }).Valid → t ≤ { t with oracle := w' } →
      ∀ u, code j u ∈ w'.dom → (acceptingPaths w'.toSet j u).Nonempty) :
    ({ t with rho := Function.update t.rho j (Part.some (domLength t.oracle).toNat) }).Safe := by
  classical
  set ϱ' := Function.update t.rho j (Part.some (domLength t.oracle).toNat)
  refine ⟨ht.toValid.valid_update hj hjρ, fun w₁ i hv₁ hle₁ hdom W hW hne => ?_⟩
  have hρ := le_update hjρ (domLength t.oracle).toNat
  have hv₁ρ : ({ t with oracle := w₁ }).Valid := hv₁.withRho_of_le hρ
  have hext₁ := extends_of_le hle₁
  obtain ⟨w', hv', hle', hdom', hW'⟩ := ht.extend w₁ i hv₁ρ
    (le_of_extends hext₁ rfl rfl) hdom W hW hne
  have hext' := extends_of_le hle'
  have hα : ∀ u, (code j u).length = stage (i + 1) → (acceptingPaths w'.toSet j u).Nonempty :=
    fun u hu => h4 w' hv' (le_of_extends (hext₁.trans hext') rfl rfl) u
      (by rw [hdom']; exact hu.le)
  set ŵ := leastBits w' j (stage (i + 1))
  have hdomŵ : ŵ.dom = w'.dom := by
    ext x
    by_cases hx : x.length = stage (i + 1) ∧ x ∈ codewordsFor j
    · simp only [ŵ, mem_dom, leastBits, ite_eq_left hx, Option.isSome_some, true_iff]
      exact (show x ∈ w'.dom by rw [hdom']; exact hx.1.le)
    · simp only [ŵ, mem_dom, leastBits, ite_eq_right hx]
  have heq : Set.EqOn ŵ w' {v | v.length < stage (i + 1)} := fun x hx => by
    simp [ŵ, leastBits, show x.length ≠ stage (i + 1) from hx.ne]
  obtain ⟨hvŵ, hleŵ, -⟩ := hv₁ρ.valid_of_eqOn hv' (le_of_extends hext' rfl rfl)
    (ne_of_dom_eq hdom hdom' (stage_strictMono i.lt_succ_self)) hdom' hdomŵ heq
    fun v _ hne _ => encodesAt_leastBits hα (by by_contra h; exact hne (by simp [ŵ, leastBits, h]))
  have hextŵ : w₁.Extends ŵ := extends_of_le hleŵ
  refine ⟨ŵ, hvŵ.withRho_of_encodesAt hv₁.rho_mem fun v hv hv' => ?_, le_of_extends hextŵ rfl rfl,
    hdomŵ.trans hdom', fun v hv => ?_⟩
  · obtain ⟨u, rfl, -⟩ := exists_of_mem_requiredCodewords_update hv hv'
    by_cases hdw₁ : code j u ∈ w₁.dom
    · exact hv₁.encodesAt_of_extends hextŵ hv hdw₁
    by_cases hdŵ : code j u ∈ ŵ.dom
    · refine encodesAt_leastBits hα ⟨eq_stage_of_mem_stages (length_code_mem_stages j u) ?_ ?_,
        u, rfl⟩
      · exact lt_of_not_ge fun h => hdw₁ (by rw [hdom]; exact h)
      · have := hdŵ; rw [hdomŵ, hdom'] at this; exact this
    · exact encodesAt_of_eq_none (eq_none_of_not_mem_dom hdŵ)
  · rw [heq (show v.length < stage (i + 1) by rw [hv]; exact stage_add_one_lt_stage_succ i)]
    exact hW' v hv

/-- **Claim 39** [EgidyGlasserPleyer2026], with assumption (4) taken over `C_j`: let `(w, ϱ, Δ)` be
safe and `j ∈ ℕ⁺ \ dom ϱ`. If `(w, ϱ ∪ {j ↦ ‖w‖}, Δ)` is not safe, some valid extension
`(w', ϱ, Δ)` has a word `u` with `code(j, u) ∈ dom w'` such that `N_j(u)` has no accepting path
relative to any extension `w''` of `w'`; in particular (`w'' = ofSet A`), `N_j^A` rejects `u` for
every language `A` extending `w'`. -/
theorem Safe.exists_acceptingPaths_eq_empty (ht : t.Safe) (hj : 1 ≤ j) (hjρ : ¬ (t.rho j).Dom)
    (hns : ¬ ({ t with
      rho := Function.update t.rho j (Part.some (domLength t.oracle).toNat) }).Safe) :
    ∃ w' : PartialOracle, ({ t with oracle := w' }).Valid ∧ t ≤ { t with oracle := w' } ∧
      ∃ u, code j u ∈ w'.dom ∧
        ∀ w'' : PartialOracle, w'.Extends w'' → acceptingPaths w''.toSet j u = ∅ := by
  by_contra hcon
  refine hns (ht.extend_update hj hjρ fun w' hv hle u hu => ?_)
  rw [← Set.ne_empty_iff_nonempty]
  intro hempty
  exact hcon ⟨w', hv, hle, u, hu, fun w'' hext => (hv.acceptingPaths_eq_of_extends hu hext).trans
    hempty⟩

end Claim39

end Triple

end Cslib.Complexity.EgidyGlasserPleyer
