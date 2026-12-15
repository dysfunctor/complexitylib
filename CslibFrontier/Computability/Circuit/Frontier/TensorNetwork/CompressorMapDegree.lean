/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.PortRefreshConversion
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.ShrinkGridNetwork
public import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Data.Finsupp.Weight

/-!
# Polynomial degrees of the map entries in a compressor step

A successful selector reads one base parameter per copy. Keeping those parameters
as indeterminates gives a monomial whose total degree is the copy count, even when
the same base parameter is read repeatedly. The zero polynomial represents a
rejected selector. Evaluation at the fixed table recovers the physical map entry.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.Compressor

open MvPolynomial

/-- A checked parameter expression either rejects or uses exactly one parameter per copy. -/
def IsCopyMonomial {I : Type} (copies : ℕ) (p : MvPolynomial I ℤ) : Prop :=
  p = 0 ∨ ∃ d : I →₀ ℕ, p = monomial d 1 ∧ p.totalDegree = copies

/-- A product of the selected parameters is a monomial of degree equal to the copy count. -/
theorem isCopyMonomial_prod {I : Type} {u : ℕ} (label : Fin u → I) :
    IsCopyMonomial u (∏ i, X (label i)) := by
  classical
  let d : I →₀ ℕ := ∑ i, Finsupp.single (label i) 1
  have hm : (monomial d 1 : MvPolynomial I ℤ) = ∏ i, X (label i) :=
    monomial_sum_one Finset.univ (fun i => Finsupp.single (label i) 1)
  refine Or.inr ⟨d, hm.symm, ?_⟩
  rw [← hm, totalDegree_monomial d one_ne_zero]
  change Finsupp.degree d = u
  simp [d, map_sum]

/-- A rejected or accepted map entry always has degree at most the copy count. -/
theorem IsCopyMonomial.degree_le {I : Type} {u : ℕ} {p : MvPolynomial I ℤ}
    (h : IsCopyMonomial u p) : p.totalDegree ≤ u := by
  rcases h with rfl | ⟨_, _, h⟩
  · simp
  · exact h.le

end Cslib.Circuits.Frontier.Compressor

namespace Cslib.Circuits.Frontier.ShrinkPacking.ShrinkGrid

open SixPartyLayout Finset MvPolynomial Compressor

variable {K : Type} (S : ShrinkGrid K)

/-- Parameters in the six-party map's fixed grid direction. -/
abbrev PartyParameters (z : Demand → Fin (S.resolution + 1)) :=
  EntryIndex (S.shape z).width (fun e => S.power * (z e).val)

variable {u : ℕ} (old : Demand → ℕ) (z : Demand → Fin (S.resolution + 1))
  (fits : ∀ p, targetWidth old p ≤ ∑ _ : Fin u, targetWidth (fun e => S.power * (z e).val) p)
  (payload : PayloadVector u (S.shape z).bound) (p : Party) (x : BitString (targetWidth old p))
  (bits : SourceFields (fun e => u * S.power + (payload e).val) p)

/-- The literal parameter expression of the actual shrinking map at fixed arguments. -/
noncomputable def partyEntryPolynomial : MvPolynomial (S.PartyParameters z) ℤ :=
  evalEntry X (S.partyEntryLabels old z fits payload p x bits)

/-- A successful shrinking map entry has degree equal to the number of grid copies. -/
theorem partyEntryPolynomial_monomial :
    IsCopyMonomial u (S.partyEntryPolynomial old z fits payload p x bits) := by
  unfold partyEntryPolynomial evalEntry
  cases S.partyEntryLabels old z fits payload p x bits with
  | none => exact Or.inl rfl
  | some labels => exact isCopyMonomial_prod labels

variable [Field K]

/-- Specializing the base parameters gives the original selector-checked shrinking entry. -/
theorem eval_partyEntryPolynomial :
    (S.partyEntryPolynomial old z fits payload p x bits).eval₂ (Int.castRingHom K) (S.scalar z) =
      S.partyEntry old z fits payload p x bits := by
  change MvPolynomial.eval₂Hom (Int.castRingHom K) (S.scalar z) _ = _
  unfold partyEntryPolynomial partyEntry evalEntry
  cases S.partyEntryLabels old z fits payload p x bits <;>
    simp only [Option.elim, map_zero, map_prod, MvPolynomial.eval₂Hom_X']

end Cslib.Circuits.Frontier.ShrinkPacking.ShrinkGrid

namespace Cslib.RotationMap.RefreshTable

open PartyTensor Circuits.Frontier.SixPartyLayout Circuits.Frontier.Compressor MvPolynomial
open Circuits.Frontier.PortRefresh

variable {V D K : Type} [Fintype V] [DecidableEq V] [Fintype D]
  {G : RotationMap V D} {base : RefreshTie V → ℕ} (S : RefreshTable G base K)

/-- A parameter labels one base-table entry, including its actual incident and demand fields. -/
structure PortParameter where
  /-- The selected base term. -/
  term : Fin S.count
  /-- The port at which the table is evaluated. -/
  port : V
  /-- The incident demand bits. -/
  demand : WireEnds tieSrc tieDst base port
  /-- The selected incident supply bits. -/
  supply : (e : G.PortArcs port) → BitString (S.width term e.val)

variable (i₀ : D) {u s : ℕ} (old : RefreshTie V → ℕ)
  (payload : V × D → ℕ) (y : (v : V) → WireEnds tieSrc tieDst old v)
  (v : V) (bits : (e : G.PortArcs v) → BitString (u * s + payload e.val))

/-- Decode the selected refresh coordinates in copy order from the actual incident words. -/
def portParameterLabels : Option (Fin u → S.PortParameter) :=
  let fields (e : G.PortArcs v) := (SelectorField.equivBits u s (payload e.val)).symm (bits e)
  (G.readPortSelectors i₀ S.width payload v fields).map fun seq i =>
    ⟨seq.val i, v, demandSlice (u := u) tieSrc tieDst old base y i v,
      fun e => sliceAtWidth (fun j => S.width (seq.val j) e.val)
        (congrFun seq.property e.val) (fields e).bits i⟩

/-- The same instance specialized to a single local exterior word. -/
def portParameterLabelsAt (exterior : WireEnds tieSrc tieDst old v) :
    Option (Fin u → S.PortParameter) :=
  let atPort (j : V) : WireEnds tieSrc tieDst old j :=
    if h : v = j then h ▸ exterior else fun _ _ _ => false
  S.portParameterLabels i₀ old payload atPort v bits

/-- The admitted labels evaluate to precisely the installed grouped map. -/
theorem eval_portParameterLabels [Field K] :
    (S.portParameterLabels i₀ old payload y v bits).elim 0
      (fun bs => ∏ i, S.entry (bs i).term (bs i).port (bs i).demand (bs i).supply) =
    G.portMap (u := u) (s := s) i₀ S.width payload
      (fun i k j z => S.entry k j (demandSlice (u := u) tieSrc tieDst old base y i j) z)
      v bits := by
  unfold portParameterLabels portMap
  dsimp only
  split <;> (rename_i selected; rw [selected]; rfl)

/-- The literal parameter expression of the local refresh map at fixed arguments. -/
noncomputable def portEntryPolynomial : MvPolynomial S.PortParameter ℤ :=
  G.portMap (u := u) (s := s) i₀ S.width payload
    (fun i k j z => X ⟨k, j, demandSlice (u := u) tieSrc tieDst old base y i j, z⟩) v bits

/-- A successful refresh map entry has degree equal to the number of grid copies. -/
theorem portEntryPolynomial_monomial :
    IsCopyMonomial u (S.portEntryPolynomial i₀ old payload y v bits) := by
  unfold portEntryPolynomial portMap
  dsimp only
  split
  · exact Or.inl rfl
  · exact isCopyMonomial_prod _

/-- Specializing the base parameters gives the actual local map in the grouped contraction. -/
theorem eval_portEntryPolynomial [Field K] :
    (S.portEntryPolynomial i₀ old payload y v bits).eval₂ (Int.castRingHom K)
      (fun a => S.entry a.term a.port a.demand a.supply) =
    G.portMap (u := u) (s := s) i₀ S.width payload
      (fun i k j z => S.entry k j (demandSlice (u := u) tieSrc tieDst old base y i j) z)
      v bits := by
  change MvPolynomial.eval₂Hom (Int.castRingHom K) _ _ = _
  unfold portEntryPolynomial portMap
  dsimp only
  split <;> simp only [map_zero, map_prod, MvPolynomial.eval₂Hom_X']

/-- Restrict the parameter expression to the exterior argument at its own port. -/
noncomputable def portEntryPolynomialAt (exterior : WireEnds tieSrc tieDst old v) :
    MvPolynomial S.PortParameter ℤ :=
  let atPort (j : V) : WireEnds tieSrc tieDst old j :=
    if h : v = j then h ▸ exterior else fun _ _ _ => false
  S.portEntryPolynomial i₀ old payload atPort v bits

/-- The local version also reads exactly one parameter per accepted copy. -/
theorem portEntryPolynomialAt_monomial (exterior : WireEnds tieSrc tieDst old v) :
    IsCopyMonomial u (S.portEntryPolynomialAt i₀ old payload v bits exterior) :=
  S.portEntryPolynomial_monomial i₀ old payload _ v bits

end Cslib.RotationMap.RefreshTable
