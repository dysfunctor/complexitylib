/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.SpanProgram.Composition
public import CslibFrontier.Computability.Circuit.SpanProgram.Dual
public import CslibFrontier.Crypto.Protocols.MPC.CDM

/-!
# Converse `Q2` Multiplicative Monotone Span Program Construction for CDM

This module formalizes the converse Cramer–Damgård–Maurer `Q2` multiplicative monotone span program
doubling theorem (after Cramer, Damgård, and Maurer, EUROCRYPT 2000; completing the `Q2` converse
item tracked in #5829), building on `CslibFrontier.Computability.Circuit.SpanProgram.Dual`:

1. **Dual access structure (`dual_accessStructure`):** bridges `MonotoneSpanProgram.dual` from
   `SpanProgram.Dual` to `(P.dual hU).accessStructure = P.accessStructure.dual`.
2. **Converse `Q2` doubling and `Q2` characterization:** when `P.accessStructure.IsQ2`,
   `P.Accepts Finset.univ` holds automatically and `P.dual` only accepts coalitions already accepted
   by `P`. Taking `multiplicativeMSP P hQ2 := P.or (P.dual _)` together with the cross-block
   inner-product recombination `multiplicativeRecombination P hQ2` preserves the access structure
   (`multiplicativeMSP_accessStructure`), has size `2 * P.size`
   (`multiplicativeMSP_size`), and is multiplicative (`isMultiplicative_multiplicativeMSP`).
   Combined with `IsMultiplicative.isQ2`, this characterizes `Q2` among access structures computed
   by monotone span programs (`isQ2_iff_exists_multiplicative`).
3. **Protocol wiring:** instantiates `CDM.mulProtocol` on `multiplicativeMSP P hQ2` and
   `multiplicativeRecombination P hQ2`, proving multiplication correctness for `P`-accepted
   coalitions (`output_mulProtocol_multiplicativeMSP_eq_linearShare_mul`,
   `linearReconstruct_output_mulProtocol_multiplicativeMSP_eq_mul`) and view-only privacy for
   `P`-rejected coalitions (`map_restrict_evalWith_mulProtocol_multiplicativeMSP`,
   `bind_map_restrict_evalWith_mulProtocol_multiplicativeMSP_eq`).

## Main definitions

* `Cslib.Crypto.Protocols.MPC.CDM.multiplicativeMSP`,
  `Cslib.Crypto.Protocols.MPC.CDM.multiplicativeRecombination`: the `Q2` doubling construction and
  its cross-block product recombination.

## Main results

* `Cslib.Circuits.MonotoneSpanProgram.dual_accessStructure`: `(P.dual hU).accessStructure` equals
  `P.accessStructure.dual`.
* `Cslib.Crypto.Protocols.MPC.CDM.accepts_univ_of_isQ2`,
  `Cslib.Crypto.Protocols.MPC.CDM.multiplicativeMSP_rowDim`,
  `Cslib.Crypto.Protocols.MPC.CDM.multiplicativeMSP_size`,
  `Cslib.Crypto.Protocols.MPC.CDM.multiplicativeMSP_accepts_iff`,
  `Cslib.Crypto.Protocols.MPC.CDM.multiplicativeMSP_accessStructure`,
  `Cslib.Crypto.Protocols.MPC.CDM.isMultiplicative_multiplicativeMSP`: interface and
  multiplicativity of the doubled span program.
* `Cslib.Crypto.Protocols.MPC.CDM.exists_multiplicative_of_isQ2`,
  `Cslib.Crypto.Protocols.MPC.CDM.isQ2_iff_exists_multiplicative`: converse `Q2` doubling theorem
  (`≤ 2 * P.size`) and `Q2` characterization.
* `Cslib.Crypto.Protocols.MPC.CDM.output_mulProtocol_multiplicativeMSP_eq_linearShare_mul`,
  `Cslib.Crypto.Protocols.MPC.CDM.linearReconstruct_output_mulProtocol_multiplicativeMSP_eq_mul`,
  `Cslib.Crypto.Protocols.MPC.CDM.map_restrict_evalWith_mulProtocol_multiplicativeMSP`,
  `Cslib.Crypto.Protocols.MPC.CDM.bind_map_restrict_evalWith_mulProtocol_multiplicativeMSP_eq`:
  multiplication gate correctness and view-only privacy over `P`-authorized and unauthorized
  coalitions.

## Scope

* Standalone formalization after Cramer, Damgård, and Maurer (EUROCRYPT 2000); no primary-source
  statement numbers or page locators are verified or cited here, and this module does not register
  a cited result in `CslibFrontierResults/` (#5829).
* `multiplicativeMSP` is `noncomputable` (wrapping `MonotoneSpanProgram.dual`) over arbitrary fields
  `[Field F]` and finite party types `[Fintype Party]`.
* The `Q3` strongly multiplicative converse, active security, and joint view-and-output privacy with
  PPT simulators remain open in #5829 and #5293.

## References

* R. Cramer, I. Damgård, and U. Maurer, "General Secure Multi-Party Computation from any Linear
  Secret-Sharing Scheme", EUROCRYPT 2000 (background only; no locators verified here).
-/

public section

open scoped Matrix

namespace Cslib.Circuits.MonotoneSpanProgram

/-- `P.dual hU` recognizes `P.accessStructure.dual`. -/
@[simp]
theorem dual_accessStructure {F Party : Type*} [Field F] [Fintype Party] [DecidableEq Party]
    (P : MonotoneSpanProgram F Party) (hU : P.Accepts Finset.univ) :
    (P.dual hU).accessStructure = P.accessStructure.dual := by
  ext s
  rw [accessStructure_authorized_iff, dual_accepts_iff P hU s,
    Cslib.Crypto.Protocols.SecretSharing.AccessStructure.dual_authorized_iff,
    Finset.compl_eq_univ_sdiff]
  rfl

end Cslib.Circuits.MonotoneSpanProgram

namespace Cslib.Crypto.Protocols.MPC.CDM

open Cslib.Circuits Cslib.Probability Cslib.ProbComp Cslib.Crypto.Protocols.SecretSharing
open Matrix

section ConverseQ2

variable {F Party : Type*} [Field F] [Fintype Party]

/-- Every monotone span program whose access structure is `Q2` accepts `Finset.univ`. -/
theorem accepts_univ_of_isQ2 {P : MonotoneSpanProgram F Party}
    (hQ2 : P.accessStructure.IsQ2) : P.Accepts Finset.univ := by
  classical
  have h := (Cslib.Crypto.Protocols.SecretSharing.AccessStructure.isQ2_iff_compl
    P.accessStructure).mp hQ2 ∅ P.not_accepts_empty
  rw [Finset.compl_empty] at h
  exact (MonotoneSpanProgram.accessStructure_authorized_iff P Finset.univ).mp h

/-- **Cramer–Damgård–Maurer `Q2` doubling construction:** given a monotone span program `P`
recognizing a `Q2` access structure, `multiplicativeMSP P hQ2` is `P.or (P.dual _)`, preserving
acceptance and doubling the size to `2 * P.size`. -/
@[expose] noncomputable def multiplicativeMSP (P : MonotoneSpanProgram F Party)
    (hQ2 : P.accessStructure.IsQ2) : MonotoneSpanProgram F Party :=
  P.or (P.dual (accepts_univ_of_isQ2 hQ2))

/-- Cross-block inner-product recombination for `multiplicativeMSP P hQ2`: pairs row `r` of party
`i`'s `P`-block with row `r` of party `i`'s `P.dual`-block. -/
@[expose] noncomputable def multiplicativeRecombination (P : MonotoneSpanProgram F Party)
    (hQ2 : P.accessStructure.IsQ2) : ProductRecombination (multiplicativeMSP P hQ2) :=
  fun _i r c =>
    match finSumFinEquiv.symm r, finSumFinEquiv.symm c with
    | Sum.inl r₁, Sum.inr r₂ => if r₁.val = r₂.val then 1 else 0
    | _, _ => 0

/-- `multiplicativeMSP P hQ2` doubles each party's row dimension: `2 * P.rowDim i`. -/
@[simp]
theorem multiplicativeMSP_rowDim (P : MonotoneSpanProgram F Party)
    (hQ2 : P.accessStructure.IsQ2) (i : Party) :
    (multiplicativeMSP P hQ2).rowDim i = 2 * P.rowDim i := by
  change P.rowDim i + (P.dual (accepts_univ_of_isQ2 hQ2)).rowDim i = _
  rw [MonotoneSpanProgram.dual_rowDim, two_mul]

/-- `multiplicativeMSP P hQ2` has total size `2 * P.size`. -/
@[simp]
theorem multiplicativeMSP_size (P : MonotoneSpanProgram F Party)
    (hQ2 : P.accessStructure.IsQ2) :
    (multiplicativeMSP P hQ2).size = 2 * P.size := by
  simp only [MonotoneSpanProgram.size, multiplicativeMSP_rowDim, ← Finset.mul_sum]

/-- `multiplicativeMSP P hQ2` accepts the exact same coalitions as `P`. -/
@[simp]
theorem multiplicativeMSP_accepts_iff (P : MonotoneSpanProgram F Party)
    (hQ2 : P.accessStructure.IsQ2) (s : Finset Party) :
    (multiplicativeMSP P hQ2).Accepts s ↔ P.Accepts s := by
  classical
  rw [multiplicativeMSP, MonotoneSpanProgram.or_accepts_iff, MonotoneSpanProgram.dual_accepts_iff]
  refine ⟨fun h => h.elim id fun hc => ?_, Or.inl⟩
  by_contra hs
  exact hc ((Cslib.Crypto.Protocols.SecretSharing.AccessStructure.isQ2_iff_compl
    P.accessStructure).mp hQ2 s hs)

/-- `multiplicativeMSP P hQ2` recognizes the same access structure as `P`. -/
@[simp]
theorem multiplicativeMSP_accessStructure (P : MonotoneSpanProgram F Party)
    (hQ2 : P.accessStructure.IsQ2) :
    (multiplicativeMSP P hQ2).accessStructure = P.accessStructure := by
  ext s
  exact multiplicativeMSP_accepts_iff P hQ2 s

omit [Field F] in
private theorem or_vec_split {m₁ m₂ : ℕ} (x : Fin ((m₁ + m₂) + 1) → F) :
    x = Fin.cons (x 0)
      (Fin.append (fun j : Fin m₁ => Fin.tail x (Fin.castAdd m₂ j))
        (fun j : Fin m₂ => Fin.tail x (Fin.natAdd m₁ j))) := by
  ext k
  induction k using Fin.cases with
  | zero => simp
  | succ j =>
    refine Fin.addCases (fun j₁ => ?_) (fun j₂ => ?_) j
    · simp [Fin.tail]
    · simp [Fin.tail]

private theorem multiplicativeRecombination_inr (P : MonotoneSpanProgram F Party)
    (hQ2 : P.accessStructure.IsQ2) (i : Party)
    (r₂ : Fin ((P.dual (accepts_univ_of_isQ2 hQ2)).rowDim i))
    (c : Fin ((multiplicativeMSP P hQ2).rowDim i)) :
    multiplicativeRecombination P hQ2 i (finSumFinEquiv (Sum.inr r₂)) c = 0 := by
  dsimp only [multiplicativeRecombination]
  rw [Equiv.symm_apply_apply]

private theorem multiplicativeRecombination_inl_inl (P : MonotoneSpanProgram F Party)
    (hQ2 : P.accessStructure.IsQ2) (i : Party) (r₁ c₁ : Fin (P.rowDim i)) :
    multiplicativeRecombination P hQ2 i (finSumFinEquiv (Sum.inl r₁))
        (finSumFinEquiv (Sum.inl c₁)) = 0 := by
  dsimp only [multiplicativeRecombination]
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]

private theorem multiplicativeRecombination_inl_inr (P : MonotoneSpanProgram F Party)
    (hQ2 : P.accessStructure.IsQ2) (i : Party)
    (r₁ : Fin (P.rowDim i)) (c₂ : Fin ((P.dual (accepts_univ_of_isQ2 hQ2)).rowDim i)) :
    multiplicativeRecombination P hQ2 i (finSumFinEquiv (Sum.inl r₁))
        (finSumFinEquiv (Sum.inr c₂)) =
      if r₁.val = c₂.val then 1 else 0 := by
  dsimp only [multiplicativeRecombination]
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]

private theorem localProduct_multiplicativeRecombination (P : MonotoneSpanProgram F Party)
    (hQ2 : P.accessStructure.IsQ2) (i : Party)
    (u v : LinearShare (multiplicativeMSP P hQ2) i) :
    localProduct (multiplicativeMSP P hQ2) (multiplicativeRecombination P hQ2) i u v =
      (fun r : Fin (P.rowDim i) => u (finSumFinEquiv (Sum.inl r))) ⬝ᵥ
        (fun r : Fin ((P.dual (accepts_univ_of_isQ2 hQ2)).rowDim i) =>
          v (finSumFinEquiv (Sum.inr r))) := by
  dsimp only [localProduct] at *
  change ∑ r : Fin (P.rowDim i + (P.dual (accepts_univ_of_isQ2 hQ2)).rowDim i),
      u r * ((multiplicativeRecombination P hQ2 i) *ᵥ v) r = _
  rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
  have hzero_r : ∀ r₂ : Fin ((P.dual (accepts_univ_of_isQ2 hQ2)).rowDim i),
      u (finSumFinEquiv (Sum.inr r₂)) *
          ((multiplicativeRecombination P hQ2 i) *ᵥ v) (finSumFinEquiv (Sum.inr r₂)) = 0 := by
    intro r₂
    have hm : ((multiplicativeRecombination P hQ2 i) *ᵥ v) (finSumFinEquiv (Sum.inr r₂)) = 0 := by
      simp only [Matrix.mulVec, dotProduct]
      exact Finset.sum_eq_zero fun c _ => by
        rw [multiplicativeRecombination_inr, zero_mul]
    rw [hm, mul_zero]
  rw [Finset.sum_eq_zero (fun r₂ _ => hzero_r r₂), add_zero]
  refine Finset.sum_congr rfl fun r₁ _ => ?_
  congr 1
  change ∑ c : Fin (P.rowDim i + (P.dual (accepts_univ_of_isQ2 hQ2)).rowDim i),
      multiplicativeRecombination P hQ2 i (finSumFinEquiv (Sum.inl r₁)) c * v c = _
  rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
  have hl :
      ∑ c₁ : Fin (P.rowDim i),
          multiplicativeRecombination P hQ2 i (finSumFinEquiv (Sum.inl r₁))
              (finSumFinEquiv (Sum.inl c₁)) *
            v (finSumFinEquiv (Sum.inl c₁)) = 0 :=
    Finset.sum_eq_zero fun c₁ _ => by rw [multiplicativeRecombination_inl_inl, zero_mul]
  rw [hl, zero_add]
  let r₁' : Fin ((P.dual (accepts_univ_of_isQ2 hQ2)).rowDim i) := ⟨r₁.val, r₁.isLt⟩
  rw [Finset.sum_eq_single r₁']
  · rw [multiplicativeRecombination_inl_inr]
    simp [r₁']
  · intro c₂ _ hc₂
    have hne : r₁.val ≠ c₂.val := fun h => hc₂ (Fin.ext h.symm)
    rw [multiplicativeRecombination_inl_inr]
    simp [hne]
  · exact fun h => absurd (Finset.mem_univ r₁') h

/-- `multiplicativeMSP P hQ2` is multiplicative under `multiplicativeRecombination P hQ2`. -/
theorem isMultiplicative_multiplicativeMSP (P : MonotoneSpanProgram F Party)
    (hQ2 : P.accessStructure.IsQ2) :
    IsMultiplicative (multiplicativeMSP P hQ2) (multiplicativeRecombination P hQ2) := by
  intro x y
  let x₁ : Fin P.tailDim → F := fun j => Fin.tail x (Fin.castAdd _ j)
  let x₂ : Fin (P.dual (accepts_univ_of_isQ2 hQ2)).tailDim → F :=
    fun j => Fin.tail x (Fin.natAdd _ j)
  let y₁ : Fin P.tailDim → F := fun j => Fin.tail y (Fin.castAdd _ j)
  let y₂ : Fin (P.dual (accepts_univ_of_isQ2 hQ2)).tailDim → F :=
    fun j => Fin.tail y (Fin.natAdd _ j)
  have hx : x = Fin.cons (x 0) (Fin.append x₁ x₂) := or_vec_split x
  have hy : y = Fin.cons (y 0) (Fin.append y₁ y₂) := or_vec_split y
  calc
    ∑ i : Party,
        localProduct (multiplicativeMSP P hQ2) (multiplicativeRecombination P hQ2) i
          ((multiplicativeMSP P hQ2).matrix i *ᵥ x)
          ((multiplicativeMSP P hQ2).matrix i *ᵥ y)
      = ∑ i : Party,
          (P.matrix i *ᵥ Fin.cons (x 0) x₁) ⬝ᵥ
            ((P.dual (accepts_univ_of_isQ2 hQ2)).matrix i *ᵥ Fin.cons (y 0) y₂) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [localProduct_multiplicativeRecombination]
          congr 1
          · funext r₁
            conv_lhs => rw [hx]
            exact MonotoneSpanProgram.or_mulVec_inl P (P.dual (accepts_univ_of_isQ2 hQ2)) i
              (x 0) x₁ x₂ r₁
          · funext r₂
            conv_lhs => rw [hy]
            exact MonotoneSpanProgram.or_mulVec_inr P (P.dual (accepts_univ_of_isQ2 hQ2)) i
              (y 0) y₁ y₂ r₂
    _ = x 0 * y 0 := by
          simpa using MonotoneSpanProgram.sum_dotProduct_mulVec_dual P (accepts_univ_of_isQ2 hQ2)
            (Fin.cons (x 0) x₁) (Fin.cons (y 0) y₂)

/-- **Cramer–Damgård–Maurer converse `Q2` theorem:** every monotone span program `P` whose
access structure is `Q2` admits a multiplicative monotone span program recognizing the same
access structure with size at most `2 * P.size`. -/
theorem exists_multiplicative_of_isQ2 (P : MonotoneSpanProgram F Party)
    (hQ2 : P.accessStructure.IsQ2) :
    ∃ (P' : MonotoneSpanProgram F Party) (ρ : ProductRecombination P'),
      P'.accessStructure = P.accessStructure ∧ P'.size ≤ 2 * P.size ∧ IsMultiplicative P' ρ :=
  ⟨multiplicativeMSP P hQ2, multiplicativeRecombination P hQ2,
    multiplicativeMSP_accessStructure P hQ2,
    (multiplicativeMSP_size P hQ2).le,
    isMultiplicative_multiplicativeMSP P hQ2⟩

/-- **`Q2` characterization of multiplicative linear secret sharing:** for any access structure `A`
computed by a monotone span program over `F`, `A` is `Q2` iff `A` admits a multiplicative monotone
span program over `F`. -/
theorem isQ2_iff_exists_multiplicative
    {A : Cslib.Crypto.Protocols.SecretSharing.AccessStructure Party}
    (hA : ∃ P : MonotoneSpanProgram F Party, P.accessStructure = A) :
    A.IsQ2 ↔
      ∃ (P' : MonotoneSpanProgram F Party) (ρ : ProductRecombination P'),
        P'.accessStructure = A ∧ IsMultiplicative P' ρ := by
  constructor
  · intro hQ2
    obtain ⟨P, rfl⟩ := hA
    obtain ⟨P', ρ, hacc, _, hmul⟩ := exists_multiplicative_of_isQ2 P hQ2
    exact ⟨P', ρ, hacc, hmul⟩
  · rintro ⟨P', ρ, rfl, hmul⟩
    exact hmul.isQ2

end ConverseQ2

section ProtocolWiring

variable {F : Type} [Field F] [Fintype F] {m : ℕ}

/-- Output correctness of `mulProtocol` instantiated with `multiplicativeMSP P hQ2`: every
supported execution on sharings of `a` and `b` produces a sharing of `a * b` under the sum of the
fresh keys. -/
theorem output_mulProtocol_multiplicativeMSP_eq_linearShare_mul
    (P : MonotoneSpanProgram F (Fin m)) (hQ2 : P.accessStructure.IsQ2)
    (k₁ k₂ : LinearKey (multiplicativeMSP P hQ2)) (a b : F)
    {res : ((i : Fin m) → PartyView (MulInput (multiplicativeMSP P hQ2))
        (fun _ => LinearKey (multiplicativeMSP P hQ2))
        (allToAllSchedule m (spec := noOracleSpec) (SubShares (multiplicativeMSP P hQ2))) i) ×
      ((i : Fin m) → LinearShare (multiplicativeMSP P hQ2) i)}
    (hres : res ∈ ((mulProtocol (multiplicativeMSP P hQ2)
        (multiplicativeRecombination P hQ2)).evalWith noOracleWorld
        (fun i => (linearShare (multiplicativeMSP P hQ2) k₁ a i,
          linearShare (multiplicativeMSP P hQ2) k₂ b i))).support) :
    res.snd = fun i =>
      linearShare (multiplicativeMSP P hQ2) (∑ s, (res.fst s).coins) (a * b) i :=
  output_mulProtocol_eq_linearShare_mul (multiplicativeMSP P hQ2)
    (isMultiplicative_multiplicativeMSP P hQ2) k₁ k₂ a b hres

/-- Reconstruction correctness of `mulProtocol` on `multiplicativeMSP P hQ2`: every coalition `s`
accepted by the original program `P` reconstructs `a * b` from the gate outputs. -/
theorem linearReconstruct_output_mulProtocol_multiplicativeMSP_eq_mul
    (P : MonotoneSpanProgram F (Fin m)) (hQ2 : P.accessStructure.IsQ2)
    (k₁ k₂ : LinearKey (multiplicativeMSP P hQ2)) (a b : F)
    {res : ((i : Fin m) → PartyView (MulInput (multiplicativeMSP P hQ2))
        (fun _ => LinearKey (multiplicativeMSP P hQ2))
        (allToAllSchedule m (spec := noOracleSpec) (SubShares (multiplicativeMSP P hQ2))) i) ×
      ((i : Fin m) → LinearShare (multiplicativeMSP P hQ2) i)}
    (hres : res ∈ ((mulProtocol (multiplicativeMSP P hQ2)
        (multiplicativeRecombination P hQ2)).evalWith noOracleWorld
        (fun i => (linearShare (multiplicativeMSP P hQ2) k₁ a i,
          linearShare (multiplicativeMSP P hQ2) k₂ b i))).support)
    {s : Finset (Fin m)} (hs : P.Accepts s) :
    linearReconstruct (multiplicativeMSP P hQ2) s (fun i => res.snd i.val) = a * b :=
  linearReconstruct_output_mulProtocol_eq_mul (multiplicativeMSP P hQ2)
    (isMultiplicative_multiplicativeMSP P hQ2) k₁ k₂ a b hres
    ((multiplicativeMSP_accepts_iff P hQ2 s).mpr hs)

/-- View-only privacy of `mulProtocol` on `multiplicativeMSP P hQ2`: every coalition `I` rejected
by `P` has restricted views identically distributed to `mulViewSim` run on `I`'s inputs alone. -/
theorem map_restrict_evalWith_mulProtocol_multiplicativeMSP
    (P : MonotoneSpanProgram F (Fin m)) (hQ2 : P.accessStructure.IsQ2)
    {I : Finset (Fin m)} (hI : ¬ P.Accepts I)
    (uv : (i : Fin m) → MulInput (multiplicativeMSP P hQ2) i) :
    ((mulProtocol (multiplicativeMSP P hQ2)
        (multiplicativeRecombination P hQ2)).evalWith noOracleWorld uv).map
        (fun r => I.restrict r.fst) =
      ProbComp.eval (mulViewSim (multiplicativeMSP P hQ2)
        (multiplicativeRecombination P hQ2) I (I.restrict uv)) :=
  map_restrict_evalWith_mulProtocol (multiplicativeMSP P hQ2)
    (multiplicativeRecombination P hQ2)
    ((multiplicativeMSP_accepts_iff P hQ2 I).not.mpr hI) uv

/-- Fresh-sharing view-only privacy of `mulProtocol` on `multiplicativeMSP P hQ2`: for any
coalition `I` rejected by `P`, coalition `I`'s views on fresh sharings of `(a, b)` and `(a', b')`
are identically distributed. -/
theorem bind_map_restrict_evalWith_mulProtocol_multiplicativeMSP_eq
    (P : MonotoneSpanProgram F (Fin m)) (hQ2 : P.accessStructure.IsQ2)
    {I : Finset (Fin m)} (hI : ¬ P.Accepts I) (a b a' b' : F) :
    ((PMF.uniformOfFintype (LinearKey (multiplicativeMSP P hQ2) ×
          LinearKey (multiplicativeMSP P hQ2))).bind fun k =>
        ((mulProtocol (multiplicativeMSP P hQ2)
            (multiplicativeRecombination P hQ2)).evalWith noOracleWorld
          (fun i => (linearShare (multiplicativeMSP P hQ2) k.fst a i,
            linearShare (multiplicativeMSP P hQ2) k.snd b i))).map
          (fun r => I.restrict r.fst)) =
      (PMF.uniformOfFintype (LinearKey (multiplicativeMSP P hQ2) ×
          LinearKey (multiplicativeMSP P hQ2))).bind fun k =>
        ((mulProtocol (multiplicativeMSP P hQ2)
            (multiplicativeRecombination P hQ2)).evalWith noOracleWorld
          (fun i => (linearShare (multiplicativeMSP P hQ2) k.fst a' i,
            linearShare (multiplicativeMSP P hQ2) k.snd b' i))).map
          (fun r => I.restrict r.fst) :=
  bind_map_restrict_evalWith_mulProtocol_eq (multiplicativeMSP P hQ2)
    (multiplicativeRecombination P hQ2)
    ((multiplicativeMSP_accepts_iff P hQ2 I).not.mpr hI) a b a' b'

end ProtocolWiring

end Cslib.Crypto.Protocols.MPC.CDM
