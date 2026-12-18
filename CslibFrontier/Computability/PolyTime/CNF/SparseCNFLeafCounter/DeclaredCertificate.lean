/-
Copyright (c) 2026 Anton Kovsharov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Kovsharov, Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PolyTime.CNF.SparseCNFLeafCounter.Semantics
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.PolyTime.CNF.DeclaredInput
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.RealizePPT

/-!
# Native resource certificates for `sparseCNFDeclaredCounter`

This module builds the uniform multi-tape Turing-machine resource certificate
`sparseCNFDeclaredCertificate` for the Section 6.3 declared-range sparse `k`-CNF model counter
from [OpenAI, *The Exponential Time Hypothesis is False*][OpenAI2026ETH] (eq. (6.4), p. 43), and
proves its global polynomial workspace bound and split time bound relative to a polynomial-system
counter `cPoly` satisfying `ValidPolyTimeBound`.

## Main definitions

* `Cslib.Complexity.SparseCNFLeafCounter.sparseCNFTimeBound`: split Section 6.3 runtime envelope.
* `Cslib.Complexity.SparseCNFLeafCounter.ValidPolyTimeBound`: runtime contract on `cPoly` for
  compiled sparse systems encountered on the fast path.
* `Cslib.Complexity.SparseCNFLeafCounter.sparseCNFDeclaredCertificate`: native resource certificate
  for `sparseCNFDeclaredCounter`.

## Main results

* `Cslib.Complexity.SparseCNFLeafCounter.polyBounded_sparseCNFDeclaredCertificate_space`:
  polynomial workspace preservation.
* `Cslib.Complexity.SparseCNFLeafCounter.exists_sparseCNFDeclaredCertificate_bounds`:
  explicit certificate-level workspace and split-time bounds.
* `Cslib.Complexity.SparseCNFLeafCounter.computableInO_sparseCNFDeclaredCounter`:
  split `ComputableInOWithOutput` time and polynomial-workspace theorem.

## References

* [OpenAI, *The Exponential Time Hypothesis is False*][OpenAI2026ETH], §6.3, eq. (6.4), p. 43.
-/

public section

namespace Cslib.Complexity.SparseCNFLeafCounter

open Finset Cslib.BitString Cslib.GenericRAM Cslib.GenericRAM.ExhaustiveCountFallback
open Cslib.Logic.PL Cslib.Logic.PL.CNF Cslib.Logic.PL.CNF.GreedyContext
open Cslib.Complexity.InitialTestsSearch Turing.MultiTapeTM ComputableInPolyTime

private abbrev encCandCtx := encProd encUnary encCNF
private abbrev encCandIn := encProd encCandCtx (encList encBits)

variable {P : Type} {encP : P ↪ List Bool} {NOf BOf : P → ℕ}
  {polyCounter : ℕ × List (List (List ℕ)) → ℕ}

/-! ### 1. Runtime Envelope and Polynomial-System Contract -/

/-- Split Section 6.3 runtime upper bound: `poly L` outside `entersSparseFastPath`, and initial
Tanner search plus `(3 * N + 1) * ((2 * m) ^ P + 1)` candidate system evaluations inside. -/
@[expose] def sparseCNFTimeBound (encP : P ↪ List Bool) (NOf BOf : P → ℕ) (k N₀ : ℕ)
    (poly qInit : ℕ → ℕ) (R : P × CNF ℕ → ℕ) (x : P × CNF ℕ) : ℕ :=
  let L := (encProd encP encCNF x).length; let N := NOf x.1; let B := BOf x.1; let m := x.2.length
  if entersSparseFastPath k N₀ N B x.2 then
    poly L + 2 ^ qInit (B + Nat.log 2 (m + 2)) +
      (3 * N + 1) * (candidateTupleCount m (greedyRowListLength B m) + 1) * (poly L + R x)
  else poly L

/-- Hypothesis bounding `cPoly.time (NOf x.1, sys) ≤ R x` on every compiled sparse system of at
most `6 * NOf x.1` equations and polynomial encoded length produced on the Section 6.3 fast path. -/
@[expose] def ValidPolyTimeBound (encP : P ↪ List Bool) (NOf BOf : P → ℕ) (k N₀ : ℕ)
    {polyCounter : ℕ × List (List (List ℕ)) → ℕ}
    (cPoly : NativeCertificate polyCounter (encProd encUnary encSparseSystem) encNat)
    (polySys : ℕ → ℕ) (R : P × CNF ℕ → ℕ) : Prop :=
  ∀ x : P × CNF ℕ, entersSparseFastPath k N₀ (NOf x.1) (BOf x.1) x.2 = true →
    ∀ sys : List (List (List ℕ)),
      IsCompiledSparseSystem k (NOf x.1) (6 * NOf x.1)
        (initialRowWeightBound (BOf x.1) x.2.length * 2 ^ k) sys →
      (encProd encUnary (encList (encList (encList encNat))) (NOf x.1, sys)).length ≤
        polySys (encProd encP encCNF x).length →
      cPoly.time (NOf x.1, sys) ≤ R x

/-! ### 2. Internal Component Certificates and Guards -/

private theorem polyBounded_comp_space {α β γ : Type} {ei : α ↪ List Bool} {em : β ↪ List Bool}
    {eo : γ ↪ List Bool} {f : α → β} {g : β → γ} (d : NativeCertificate g em eo)
    (c : NativeCertificate f ei em) (hd : PolyBounded (fun b => (em b).length) d.space)
    (hc : PolyBounded (fun a => (ei a).length) c.space) :
    PolyBounded (fun a => (ei a).length) (d.comp c).space :=
  hc.add (hd.comp (NativeCertificate.polyBounded_length_of_space (c := c) hc))

private theorem polyBounded_prod_space {α β γ : Type} {ei : α ↪ List Bool} {em : β ↪ List Bool}
    {eo : γ ↪ List Bool} {f : α → β} {g : α → γ} (c : NativeCertificate f ei em)
    (d : NativeCertificate g ei eo) (hc : PolyBounded (fun a => (ei a).length) c.space)
    (hd : PolyBounded (fun a => (ei a).length) d.space) :
    PolyBounded (fun a => (ei a).length) (c.prod d).space := hc.add hd

private theorem polyBounded_pair_len {α β : Type} {ei : α ↪ List Bool} {eo : β ↪ List Bool}
    {f : α → β} (hf : PolyBounded (fun a => (ei a).length) (fun a => (eo (f a)).length)) :
    PolyBounded (fun a => (ei a).length) (fun a => (encProd ei eo (a, f a)).length) := by
  growth_poly

private abbrev toSysInput (k : ℕ) (q : (ℕ × CNF ℕ) × List (List Bool)) :
    ℕ × List (List (List ℕ)) := (q.1.1, compileParitySystemBounded k q.1.2 q.2)

private theorem computableInPolyTime_toSysInput (k : ℕ) :
    ComputableInPolyTime (toSysInput k) encCandIn (encProd encUnary encSparseSystem) := by
  have := computableInPolyTime_compileParitySystemBounded k (encRow := encBits)
  realize_ppt [toSysInput, encCandIn, encCandCtx]

private theorem computableInPolyTime_rowLenGuard :
    ComputableInPolyTime (fun q : (ℕ × CNF ℕ) × List (List Bool) => decide (q.2.length ≤ 6 * q.1.1))
      encCandIn encBool := by
  polytime [encCandIn, encCandCtx]

private noncomputable def compiledRowCertificate (k : ℕ)
    (cPoly : NativeCertificate polyCounter (encProd encUnary encSparseSystem) encNat) :
    NativeCertificate (compiledRowCounter k polyCounter) encCandIn encNat :=
  guardedTargetOfPolyTime computableInPolyTime_rowLenGuard
    (cPoly.comp (NativeCertificate.ofPolyTime (computableInPolyTime_toSysInput k)))
    (NativeCertificate.const 0)
    (fun _ h => by simp only [Function.comp_apply, toSysInput, compiledRowCounter, h, ↓reduceIte])
    (fun _ h => by simp only [compiledRowCounter, h, Bool.false_eq_true, ↓reduceIte])

private theorem polyBounded_compiledRowCertificate_space (k : ℕ)
    (cPoly : NativeCertificate polyCounter (encProd encUnary encSparseSystem) encNat)
    (hSpace : PolyBounded (fun y => (encProd encUnary encSparseSystem y).length) cPoly.space) :
    PolyBounded (fun q => (encCandIn q).length) (compiledRowCertificate k cPoly).space :=
  polyBounded_branch_space _ _ _
    (NativeCertificate.ofPolyTime_isPolynomial computableInPolyTime_rowLenGuard).2
    (polyBounded_comp_space cPoly (NativeCertificate.ofPolyTime (computableInPolyTime_toSysInput k))
      hSpace (NativeCertificate.ofPolyTime_isPolynomial (computableInPolyTime_toSysInput k)).2)
    PolyBounded.self

private noncomputable def greedyCellTime (k : ℕ)
    (cPoly : NativeCertificate polyCounter (encProd encUnary encSparseSystem) encNat)
    (a : (ℕ × CNF ℕ) × ℕ × ℕ × ℕ × List (List Bool)) (i j : ℕ) : ℕ :=
  (compiledRowCertificate k cPoly).time (a.1,
    greedyParityRowsAt (fun r => compiledRowCounter k polyCounter (a.1, r))
      a.2.2.1 a.2.2.2.1 a.2.2.2.2 i ++
      [materializeTestRow a.2.2.1 (decodeTestTuple a.2.2.1 a.2.2.2.1 j)])

private noncomputable def greedyMaxCellTime (k : ℕ)
    (cPoly : NativeCertificate polyCounter (encProd encUnary encSparseSystem) encNat)
    (a : (ℕ × CNF ℕ) × ℕ × ℕ × ℕ × List (List Bool)) : ℕ :=
  listMax (fun i => listMax (greedyCellTime k cPoly a i)
    (List.range (candidateTupleCount a.2.2.1 a.2.2.2.1 + 1))) (List.range (3 * a.2.1 + 1))

private theorem le_greedyMaxCellTime (k : ℕ)
    (cPoly : NativeCertificate polyCounter (encProd encUnary encSparseSystem) encNat)
    (a : (ℕ × CNF ℕ) × ℕ × ℕ × ℕ × List (List Bool)) {i j : ℕ}
    (hi : i ≤ 3 * a.2.1) (hj : j ≤ candidateTupleCount a.2.2.1 a.2.2.2.1) :
    greedyCellTime k cPoly a i j ≤ greedyMaxCellTime k cPoly a :=
  (le_listMax (f := greedyCellTime k cPoly a i) (List.mem_range.mpr (by omega))).trans
    (le_listMax (f := fun i' => listMax (greedyCellTime k cPoly a i')
      (List.range (candidateTupleCount a.2.2.1 a.2.2.2.1 + 1))) (List.mem_range.mpr (by omega)))

open Classical in
private noncomputable def greedyBoundedCertificate (k : ℕ)
    (cPoly : NativeCertificate polyCounter (encProd encUnary encSparseSystem) encNat) :
    NativeCertificate
      (fun a : (ℕ × CNF ℕ) × ℕ × ℕ × ℕ × List (List Bool) =>
        greedyParityRows (fun r => compiledRowCounter k polyCounter (a.1, r))
          a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2)
      (encGreedyInput encCandCtx) (encList encBits) :=
  let cCand := compiledRowCertificate k cPoly
  if h : PolyBounded (fun y => (encProd encUnary encSparseSystem y).length) cPoly.space then
    let hG := computableInO_greedy cCand (polyBounded_compiledRowCertificate_space k cPoly h)
      (greedyMaxCellTime k cPoly) (fun a _ hi _ hj => le_greedyMaxCellTime k cPoly a hi hj)
    ⟨fun a => (3 * a.2.1 + 1) * (candidateTupleCount a.2.2.1 a.2.2.2.1 + 1) *
        (hG.choose (encGreedyInput encCandCtx a).length + greedyMaxCellTime k cPoly a),
      fun a => hG.choose (encGreedyInput encCandCtx a).length, hG.choose_spec.2⟩
  else greedyCertificate cCand

private theorem polyBounded_greedyBoundedCertificate_space (k : ℕ)
    (cPoly : NativeCertificate polyCounter (encProd encUnary encSparseSystem) encNat)
    (hSpace : PolyBounded (fun y => (encProd encUnary encSparseSystem y).length) cPoly.space) :
    PolyBounded (fun a => (encGreedyInput encCandCtx a).length)
      (greedyBoundedCertificate k cPoly).space := by
  let hG := computableInO_greedy (compiledRowCertificate k cPoly)
    (polyBounded_compiledRowCertificate_space k cPoly hSpace) (greedyMaxCellTime k cPoly)
    (fun a _ hi _ hj => le_greedyMaxCellTime k cPoly a hi hj)
  have heq : (greedyBoundedCertificate k cPoly).space =
      fun a => hG.choose (encGreedyInput encCandCtx a).length := by
    unfold greedyBoundedCertificate; simp only [hSpace, ↓reduceDIte]
  rw [heq]; exact PolyBounded.of_polynomiallyBounded _ hG.choose_spec.1

private theorem computableInPolyTime_isEmptyCNF :
    ComputableInPolyTime (fun x : P × CNF ℕ => x.2.isEmpty) (encProd encP encCNF) encBool :=
  (decide_eq' (snd encP encCNF) (.const [])).of_enc_eq
    fun x => congrArg encBool (by cases x.2 <;> rfl)

private theorem computableInPolyTime_hasEmptyClause :
    ComputableInPolyTime (fun x : P × CNF ℕ => hasEmptyClause x.2)
      (encProd encP encCNF) encBool :=
  anyWithInput (snd encP encCNF)
    ((decide_eq' (snd (encProd encP encCNF) _) (.const [])).of_enc_eq
      fun p => congrArg encBool (by cases p.2 <;> rfl))

private theorem computableInPolyTime_twoPowN (hNOf : ComputableInPolyTime NOf encP encUnary) :
    ComputableInPolyTime (fun x : P × CNF ℕ => 2 ^ NOf x.1) (encProd encP encCNF) encNat :=
  binary_two_pow.comp' (hNOf.comp' (fst encP encCNF))

private theorem computableInPolyTime_baseGuard (k : ℕ)
    (hNOf : ComputableInPolyTime NOf encP encUnary) :
    ComputableInPolyTime (fun x : P × CNF ℕ =>
      validDeclaredInput k (NOf x.1) x.2 && !x.2.isEmpty && !hasEmptyClause x.2)
      (encProd encP encCNF) encBool :=
  ((computableInPolyTime_validDeclaredInput k hNOf).bool_and'
    (bool_not.comp' (computableInPolyTime_isEmptyCNF (encP := encP)))).bool_and'
    (bool_not.comp' (computableInPolyTime_hasEmptyClause (encP := encP)))

private theorem computableInPolyTime_entersSparseFastPath (k N₀ : ℕ)
    (hNOf : ComputableInPolyTime NOf encP encUnary)
    (hBOf : ComputableInPolyTime BOf encP encUnary) :
    ComputableInPolyTime
      (fun x : P × CNF ℕ => entersSparseFastPath k N₀ (NOf x.1) (BOf x.1) x.2)
      (encProd encP encCNF) encBool := by
  have hN := hNOf.comp' (fst encP encCNF)
  have hB := hBOf.comp' (fst encP encCNF)
  have hm := SAT.computableInPolyTime_length (snd encP encCNF)
  exact ((computableInPolyTime_baseGuard k hNOf).bool_and'
    (bool_not.comp' (unary_lt' hN (.const N₀)))).bool_and' (unary_le' hm (unary_mul' hB hN))

private def nonExhGuard {P : Type*} (NOf : P → ℕ) (k N₀ : ℕ) (x : P × CNF ℕ) : Bool :=
  !(validDeclaredInput k (NOf x.1) x.2 && !x.2.isEmpty && !hasEmptyClause x.2 &&
    decide (NOf x.1 < N₀))

private def nonExhDirect {P : Type*} (NOf : P → ℕ) (k : ℕ) (x : P × CNF ℕ) : ℕ :=
  if validDeclaredInput k (NOf x.1) x.2 && x.2.isEmpty then 2 ^ NOf x.1 else 0

private def sparseCNFNonFastFallback {P : Type*} (NOf : P → ℕ) (k N₀ : ℕ) (x : P × CNF ℕ) : ℕ :=
  if nonExhGuard NOf k N₀ x then nonExhDirect NOf k x else countCNFExhaustive (NOf x.1, x.2)

private theorem computableInPolyTime_nonExhGuard (k N₀ : ℕ)
    (hNOf : ComputableInPolyTime NOf encP encUnary) :
    ComputableInPolyTime (nonExhGuard NOf k N₀) (encProd encP encCNF) encBool :=
  bool_not.comp' ((computableInPolyTime_baseGuard k hNOf).bool_and'
    (unary_lt' (hNOf.comp' (fst encP encCNF)) (.const N₀)))

private theorem computableInPolyTime_nonExhDirect (k : ℕ)
    (hNOf : ComputableInPolyTime NOf encP encUnary) :
    ComputableInPolyTime (nonExhDirect NOf k) (encProd encP encCNF) encNat :=
  ((computableInPolyTime_validDeclaredInput k hNOf).bool_and'
    (computableInPolyTime_isEmptyCNF (encP := encP))).ite'
    (computableInPolyTime_twoPowN hNOf) (.const 0)

private theorem computableInPolyTime_exhInput (hNOf : ComputableInPolyTime NOf encP encUnary) :
    ComputableInPolyTime (fun x : P × CNF ℕ => (NOf x.1, x.2))
      (encProd encP encCNF) (encProd encUnary encCNF) :=
  (hNOf.comp' (fst encP encCNF)).prod (snd encP encCNF)

private noncomputable def nonFastFallbackCertificate (k N₀ : ℕ)
    (hNOf : ComputableInPolyTime NOf encP encUnary) :
    NativeCertificate (sparseCNFNonFastFallback NOf k N₀) (encProd encP encCNF) encNat :=
  NativeCertificate.branch
    (NativeCertificate.ofPolyTime (computableInPolyTime_nonExhGuard k N₀ hNOf))
    (NativeCertificate.ofPolyTime (computableInPolyTime_nonExhDirect k hNOf))
    (countCNFExhaustiveCertificate.comp
      (NativeCertificate.ofPolyTime (computableInPolyTime_exhInput hNOf)))

private theorem isPolynomial_nonFastFallbackCertificate (k N₀ : ℕ)
    (hNOf : ComputableInPolyTime NOf encP encUnary) :
    (nonFastFallbackCertificate k N₀ hNOf).IsPolynomial := by
  have hDir := NativeCertificate.ofPolyTime_isPolynomial (computableInPolyTime_nonExhDirect k hNOf)
  have hExhIn := NativeCertificate.ofPolyTime_isPolynomial (computableInPolyTime_exhInput hNOf)
  have hExhLen := (computableInPolyTime_exhInput hNOf).polyBounded_length
  have hExhSpace := polyBounded_comp_space countCNFExhaustiveCertificate
    (NativeCertificate.ofPolyTime (computableInPolyTime_exhInput hNOf))
    polyBounded_countCNFExhaustive_space hExhIn.2
  obtain ⟨P_ex, Q_ex, hP_ex, hQ_ex, hExhT⟩ := exists_countCNFExhaustive_time_le
  obtain ⟨hSpace, C, d, hTime⟩ := exists_branch_time_le_of_finite_threshold
    (μ := fun x : P × CNF ℕ => NOf x.1) (N₀ := N₀) (P_ex := fun x => P_ex (NOf x.1, x.2))
    (Q_ex := fun x => (NativeCertificate.ofPolyTime (computableInPolyTime_exhInput hNOf)).time x +
      Q_ex (NOf x.1, x.2))
    (NativeCertificate.ofPolyTime (computableInPolyTime_nonExhGuard k N₀ hNOf))
    (NativeCertificate.ofPolyTime (computableInPolyTime_nonExhDirect k hNOf))
    (countCNFExhaustiveCertificate.comp
      (NativeCertificate.ofPolyTime (computableInPolyTime_exhInput hNOf)))
    (NativeCertificate.ofPolyTime_isPolynomial (computableInPolyTime_nonExhGuard k N₀ hNOf))
    hDir.2 hExhSpace
    (fun _ h => by
      simp only [nonExhGuard, Bool.not_eq_false', Bool.and_eq_true, decide_eq_true_eq] at h
      exact h.2)
    (hP_ex.comp hExhLen) (hExhIn.1.add (hQ_ex.comp hExhLen))
    (fun x _ => by
      have ht := hExhT (NOf x.1, x.2)
      simp only [NativeCertificate.comp_time]; dsimp only at ht ⊢; omega)
  refine ⟨(hDir.1.add (PolyBounded.of_forall_le C d fun _ => le_rfl)).mono fun x => ?_, hSpace⟩
  have hx := hTime x; dsimp only [nonFastFallbackCertificate] at hx ⊢; split_ifs at hx <;> omega

private theorem computableInPolyTime_mbPair (hBOf : ComputableInPolyTime BOf encP encUnary) :
    ComputableInPolyTime (fun x : P × CNF ℕ => (x.2.length, BOf x.1))
      (encProd encP encCNF) (encProd encUnary encUnary) :=
  (SAT.computableInPolyTime_length (snd encP encCNF)).prod (hBOf.comp' (fst encP encCNF))

private def assembleGreedyInput (NOf BOf : P → ℕ) (y : (P × CNF ℕ) × List (List Bool)) :
    (ℕ × CNF ℕ) × ℕ × ℕ × ℕ × List (List Bool) :=
  ((NOf y.1.1, y.1.2), NOf y.1.1, y.1.2.length, greedyRowListLength (BOf y.1.1) y.1.2.length, y.2)

private theorem computableInPolyTime_assembleGreedyInput
    (hNOf : ComputableInPolyTime NOf encP encUnary)
    (hBOf : ComputableInPolyTime BOf encP encUnary) :
    ComputableInPolyTime (assembleGreedyInput NOf BOf)
      (encProd (encProd encP encCNF) (encList encBits)) (encGreedyInput encCandCtx) := by
  have hfst := fst (encProd encP encCNF) (encList encBits)
  have hp := hfst.fst'; have hψ := hfst.snd'
  have hN := hNOf.comp' hp; have hm := SAT.computableInPolyTime_length hψ
  exact (hN.prod hψ).prod (hN.prod (hm.prod
    ((greedyRowListLength_polyTime hm (hBOf.comp' hp)).prod
      (snd (encProd encP encCNF) (encList encBits)))))

private def assembleFinalCand (NOf : P → ℕ) (y : (P × CNF ℕ) × List (List Bool)) :
    (ℕ × CNF ℕ) × List (List Bool) := ((NOf y.1.1, y.1.2), y.2)

private theorem computableInPolyTime_assembleFinalCand
    (hNOf : ComputableInPolyTime NOf encP encUnary) :
    ComputableInPolyTime (assembleFinalCand NOf)
      (encProd (encProd encP encCNF) (encList encBits)) encCandIn := by
  polytime [assembleFinalCand, encCandIn, encCandCtx]

private def capByTwoPow (NOf : P → ℕ) (y : (P × CNF ℕ) × ℕ) : ℕ := min (2 ^ NOf y.1.1) y.2

private theorem computableInPolyTime_capByTwoPow
    (hNOf : ComputableInPolyTime NOf encP encUnary) :
    ComputableInPolyTime (capByTwoPow NOf) (encProd (encProd encP encCNF) encNat) encNat := by
  have h2pow := (computableInPolyTime_twoPowN hNOf).comp' (fst (encProd encP encCNF) encNat)
  have hres := snd (encProd encP encCNF) encNat
  refine ((binary_le' h2pow hres).ite' h2pow hres).of_enc_eq fun y => congrArg encNat ?_
  by_cases h : 2 ^ NOf y.1.1 ≤ y.2 <;> simp [capByTwoPow, h, Nat.le_of_not_le]

private noncomputable def initRowsCertificate (hBOf : ComputableInPolyTime BOf encP encUnary) :
    NativeCertificate (fun x : P × CNF ℕ => initialTestsRows x.2.length (BOf x.1))
      (encProd encP encCNF) (encList encBits) :=
  let cMB : NativeCertificate (fun p : ℕ × ℕ => initialTestsRows p.1 p.2)
      (encProd encUnary encUnary) (encList encBits) :=
    ⟨fun p => 2 ^ initialTestsRows_computableInO.choose (p.2 + Nat.log 2 (p.1 + 2)),
      fun p => initialTestsRows_computableInO.choose_spec.choose (p.1 + p.2),
      initialTestsRows_computableInO.choose_spec.choose_spec.2.2⟩
  (cMB.comp (NativeCertificate.ofPolyTime (computableInPolyTime_mbPair hBOf))).congr fun _ => rfl

private theorem polyBounded_initRowsCertificate_space
    (hBOf : ComputableInPolyTime BOf encP encUnary) :
    PolyBounded (fun x : P × CNF ℕ => (encProd encP encCNF x).length)
      (initRowsCertificate hBOf).space := by
  have hc := NativeCertificate.ofPolyTime_isPolynomial (computableInPolyTime_mbPair hBOf)
  have hsum : PolyBounded (fun p : ℕ × ℕ => (encProd encUnary encUnary p).length)
      (fun p => p.1 + p.2) := by growth_poly
  exact hc.2.add (((PolyBounded.of_polynomiallyBounded id
    initialTestsRows_computableInO.choose_spec.choose_spec.2.1).comp hsum).comp
    (computableInPolyTime_mbPair hBOf).polyBounded_length)

private noncomputable def cIdPair (encP : P ↪ List Bool) :
    NativeCertificate (fun x : P × CNF ℕ => x) (encProd encP encCNF) (encProd encP encCNF) :=
  NativeCertificate.linear (ComputableInOWithOutput.of_linear (.of_eq fun _ => rfl))

private noncomputable def withInputPost {β γ : Type} {em : β ↪ List Bool} {eo : γ ↪ List Bool}
    {f : P × CNF ℕ → β} {g : (P × CNF ℕ) × β → γ}
    (c : NativeCertificate f (encProd encP encCNF) em)
    (hg : ComputableInPolyTime g (encProd (encProd encP encCNF) em) eo) :
    NativeCertificate (fun x => g (x, f x)) (encProd encP encCNF) eo :=
  ((NativeCertificate.ofPolyTime hg).comp ((cIdPair encP).prod c)).congr fun _ => rfl

private theorem polyBounded_withInputPost_space {β γ : Type} {em : β ↪ List Bool}
    {eo : γ ↪ List Bool} {f : P × CNF ℕ → β} {g : (P × CNF ℕ) × β → γ}
    (c : NativeCertificate f (encProd encP encCNF) em)
    (hg : ComputableInPolyTime g (encProd (encProd encP encCNF) em) eo)
    (hs : PolyBounded (fun x => (encProd encP encCNF x).length) c.space) :
    PolyBounded (fun x => (encProd encP encCNF x).length)
      (withInputPost (encP := encP) c hg).space :=
  polyBounded_comp_space _ _ (NativeCertificate.ofPolyTime_isPolynomial hg).2
    (polyBounded_prod_space _ _ PolyBounded.self hs)

private theorem exists_withInputPost_time {β γ : Type} {em : β ↪ List Bool}
    {eo : γ ↪ List Bool} {f : P × CNF ℕ → β} {g : (P × CNF ℕ) × β → γ}
    (c : NativeCertificate f (encProd encP encCNF) em)
    (hg : ComputableInPolyTime g (encProd (encProd encP encCNF) em) eo)
    (hs : PolyBounded (fun x => (encProd encP encCNF x).length) c.space) :
    ∃ p : ℕ → ℕ, Cslib.PolynomiallyBounded p ∧
      ∀ x, (withInputPost (encP := encP) c hg).time x ≤
        c.time x + p (encProd encP encCNF x).length := by
  have hplen := polyBounded_pair_len (NativeCertificate.polyBounded_length_of_space (c := c) hs)
  obtain ⟨pG, hpG, _, hG⟩ := exists_mono_poly
    ((NativeCertificate.ofPolyTime_isPolynomial hg).1.comp hplen)
  refine ⟨fun L => L + pG L, Cslib.PolynomiallyBounded.id.add hpG, fun x => ?_⟩
  have hx : (NativeCertificate.ofPolyTime hg).time (x, f x) ≤ pG (encProd encP encCNF x).length :=
    hG x
  change (encProd encP encCNF x).length + c.time x +
    (NativeCertificate.ofPolyTime hg).time (x, f x) ≤
    c.time x + ((encProd encP encCNF x).length + pG (encProd encP encCNF x).length); omega

private noncomputable def fastPathGreedyInCert
    (hNOf : ComputableInPolyTime NOf encP encUnary)
    (hBOf : ComputableInPolyTime BOf encP encUnary) :=
  withInputPost (initRowsCertificate (encP := encP) hBOf)
    (computableInPolyTime_assembleGreedyInput hNOf hBOf)

private noncomputable def fastPathFinalCandCert (k : ℕ)
    (hNOf : ComputableInPolyTime NOf encP encUnary) (hBOf : ComputableInPolyTime BOf encP encUnary)
    (cPoly : NativeCertificate polyCounter (encProd encUnary encSparseSystem) encNat) :=
  withInputPost ((greedyBoundedCertificate k cPoly).comp (fastPathGreedyInCert hNOf hBOf))
    (computableInPolyTime_assembleFinalCand hNOf)

private noncomputable def fastPathCertificate (k : ℕ)
    (hNOf : ComputableInPolyTime NOf encP encUnary) (hBOf : ComputableInPolyTime BOf encP encUnary)
    (cPoly : NativeCertificate polyCounter (encProd encUnary encSparseSystem) encNat) :
    NativeCertificate (fun x : P × CNF ℕ => sparseCNFFastPath k (NOf x.1) (BOf x.1) polyCounter x.2)
      (encProd encP encCNF) encNat :=
  (withInputPost ((compiledRowCertificate k cPoly).comp (fastPathFinalCandCert k hNOf hBOf cPoly))
    (computableInPolyTime_capByTwoPow hNOf)).congr fun x => by
    dsimp only [Function.comp_apply, capByTwoPow, assembleFinalCand, assembleGreedyInput,
      sparseCNFFastPath]

private theorem polyBounded_fastPathGreedyInCert_space
    (hNOf : ComputableInPolyTime NOf encP encUnary)
    (hBOf : ComputableInPolyTime BOf encP encUnary) :
    PolyBounded (fun x : P × CNF ℕ => (encProd encP encCNF x).length)
      (fastPathGreedyInCert hNOf hBOf).space :=
  polyBounded_withInputPost_space _ _ (polyBounded_initRowsCertificate_space (encP := encP) hBOf)

private theorem polyBounded_fastPathFinalCandCert_space (k : ℕ)
    (hNOf : ComputableInPolyTime NOf encP encUnary) (hBOf : ComputableInPolyTime BOf encP encUnary)
    (cPoly : NativeCertificate polyCounter (encProd encUnary encSparseSystem) encNat)
    (hSpace : PolyBounded (fun y => (encProd encUnary encSparseSystem y).length) cPoly.space) :
    PolyBounded (fun x : P × CNF ℕ => (encProd encP encCNF x).length)
      (fastPathFinalCandCert k hNOf hBOf cPoly).space :=
  polyBounded_withInputPost_space _ _ (polyBounded_comp_space _ _
    (polyBounded_greedyBoundedCertificate_space k cPoly hSpace)
    (polyBounded_fastPathGreedyInCert_space hNOf hBOf))

private theorem polyBounded_fastPathCertificate_space (k : ℕ)
    (hNOf : ComputableInPolyTime NOf encP encUnary) (hBOf : ComputableInPolyTime BOf encP encUnary)
    (cPoly : NativeCertificate polyCounter (encProd encUnary encSparseSystem) encNat)
    (hSpace : PolyBounded (fun y => (encProd encUnary encSparseSystem y).length) cPoly.space) :
    PolyBounded (fun x : P × CNF ℕ => (encProd encP encCNF x).length)
      (fastPathCertificate k hNOf hBOf cPoly).space :=
  polyBounded_withInputPost_space _ _ (polyBounded_comp_space _ _
    (polyBounded_compiledRowCertificate_space k cPoly hSpace)
    (polyBounded_fastPathFinalCandCert_space k hNOf hBOf cPoly hSpace))

private theorem fastPath_agrees {k N₀ : ℕ} (x : P × CNF ℕ)
    (h : entersSparseFastPath k N₀ (NOf x.1) (BOf x.1) x.2 = true) :
    sparseCNFFastPath k (NOf x.1) (BOf x.1) polyCounter x.2 =
      sparseCNFDeclaredCounter NOf BOf k N₀ polyCounter x := by
  obtain ⟨hv, he, hnil, hge, hmB⟩ := entersSparseFastPath_eq_true_iff.mp h
  simp only [sparseCNFDeclaredCounter, hv, he, hnil, decide_eq_false (not_lt.mpr hge),
    decide_eq_true hmB, Bool.false_eq_true, ↓reduceIte]

private theorem nonFastFallback_agrees {k N₀ : ℕ} (x : P × CNF ℕ)
    (h : entersSparseFastPath k N₀ (NOf x.1) (BOf x.1) x.2 = false) :
    sparseCNFNonFastFallback NOf k N₀ x = sparseCNFDeclaredCounter NOf BOf k N₀ polyCounter x := by
  unfold entersSparseFastPath sparseCNFNonFastFallback nonExhGuard nonExhDirect
    sparseCNFDeclaredCounter at *
  dsimp only at *
  cases hv : validDeclaredInput k (NOf x.1) x.2
  · simp only [Bool.false_and, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
  · cases he : x.2.isEmpty
    · cases hnil : hasEmptyClause x.2
      · cases hlt : decide (NOf x.1 < N₀)
        · cases hmB : decide (x.2.length ≤ BOf x.1 * NOf x.1) <;>
            simp [hv, he, hnil, hlt, hmB] at h ⊢
        · simp only [Bool.true_and, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      · simp only [Bool.true_and, Bool.not_false, Bool.not_true, Bool.false_and,
          Bool.false_eq_true, ↓reduceIte]
    · simp only [Bool.true_and, Bool.not_true, Bool.false_and, Bool.not_false, ↓reduceIte]

/-! ### 3. Declared-Counter Certificate and Split Time / Space Bounds -/

/-- **Native resource certificate for `sparseCNFDeclaredCounter`.** -/
noncomputable def sparseCNFDeclaredCertificate (k N₀ : ℕ)
    (hNOf : ComputableInPolyTime NOf encP encUnary) (hBOf : ComputableInPolyTime BOf encP encUnary)
    {polyCounter : ℕ × List (List (List ℕ)) → ℕ}
    (cPoly : NativeCertificate polyCounter (encProd encUnary encSparseSystem) encNat) :
    NativeCertificate (sparseCNFDeclaredCounter NOf BOf k N₀ polyCounter)
      (encProd encP encCNF) encNat :=
  guardedTargetOfPolyTime (computableInPolyTime_entersSparseFastPath k N₀ hNOf hBOf)
    (fastPathCertificate k hNOf hBOf cPoly) (nonFastFallbackCertificate k N₀ hNOf)
    fastPath_agrees nonFastFallback_agrees

/-- **Polynomial workspace of `sparseCNFDeclaredCertificate`.** -/
theorem polyBounded_sparseCNFDeclaredCertificate_space (k N₀ : ℕ)
    (hNOf : ComputableInPolyTime NOf encP encUnary) (hBOf : ComputableInPolyTime BOf encP encUnary)
    {polyCounter : ℕ × List (List (List ℕ)) → ℕ}
    (cPoly : NativeCertificate polyCounter (encProd encUnary encSparseSystem) encNat)
    (hSpace : PolyBounded (fun y => (encProd encUnary encSparseSystem y).length) cPoly.space) :
    PolyBounded (fun x : P × CNF ℕ => (encProd encP encCNF x).length)
      (sparseCNFDeclaredCertificate k N₀ hNOf hBOf cPoly).space := by
  unfold sparseCNFDeclaredCertificate
  exact polyBounded_branch_space _ _ _
    (NativeCertificate.ofPolyTime_isPolynomial
      (computableInPolyTime_entersSparseFastPath k N₀ hNOf hBOf)).2
    (polyBounded_fastPathCertificate_space k hNOf hBOf cPoly hSpace)
    (isPolynomial_nonFastFallbackCertificate k N₀ hNOf).2

private theorem exists_compiledRowCertificate_bounds (k N₀ : ℕ)
    (hNOf : ComputableInPolyTime NOf encP encUnary)
    (cPoly : NativeCertificate polyCounter (encProd encUnary encSparseSystem) encNat) :
    ∃ pCandOver polySys : ℕ → ℕ,
      Cslib.PolynomiallyBounded pCandOver ∧ Cslib.PolynomiallyBounded polySys ∧
      ∀ R, ValidPolyTimeBound encP NOf BOf k N₀ cPoly polySys R → ∀ x : P × CNF ℕ,
        entersSparseFastPath k N₀ (NOf x.1) (BOf x.1) x.2 = true →
        ∀ rows : List (List Bool), rows.length ≤ 7 * NOf x.1 →
          (∀ r ∈ rows, r.length = x.2.length ∧
            r.count true ≤ initialRowWeightBound (BOf x.1) x.2.length) →
          (compiledRowCertificate k cPoly).time ((NOf x.1, x.2), rows) ≤
            pCandOver (encProd encP encCNF x).length + R x := by
  obtain ⟨pRowG, hpRowG, hmRowG, hRowG⟩ := exists_mono_poly
    (NativeCertificate.ofPolyTime_isPolynomial computableInPolyTime_rowLenGuard).1
  obtain ⟨pToSys, hpToSys, hmToSys, hToSys⟩ := exists_mono_poly
    (NativeCertificate.ofPolyTime_isPolynomial (computableInPolyTime_toSysInput k)).1
  obtain ⟨pSysLen, hpSysLen, hmSysLen, hSysLen⟩ := exists_mono_poly
    (computableInPolyTime_toSysInput k).polyBounded_length
  obtain ⟨pNLen, hpNLen, _, hNLen⟩ := exists_mono_poly
    ((hNOf.comp' (fst encP encCNF)).polyBounded_length)
  let candInBound (L : ℕ) : ℕ := 2 * (2 * pNLen L + L + 2) + (7 * pNLen L) * (2 * L + 1) + 2
  have hcandInBound_poly : Cslib.PolynomiallyBounded candInBound := by growth_poly
  let polySys (L : ℕ) : ℕ := pSysLen (candInBound L)
  let pCandOver (L : ℕ) : ℕ := pRowG (candInBound L) + pToSys (candInBound L) + candInBound L
  refine ⟨pCandOver, polySys,
    ((hpRowG.comp hcandInBound_poly).add (hpToSys.comp hcandInBound_poly)).add hcandInBound_poly,
    hpSysLen.comp hcandInBound_poly, fun R hR x hfast rows hrlen hrprops => ?_⟩
  set L := (encProd encP encCNF x).length
  obtain ⟨hw, hsub⟩ :=
    validDeclaredInput_eq_true_iff.mp (entersSparseFastPath_eq_true_iff.mp hfast).1
  have hN_le : NOf x.1 ≤ pNLen L := by
    simpa only [encUnary_apply, List.length_replicate] using hNLen x
  have hψ_le : (encCNF x.2).length ≤ L := by enc_len [L]
  have hm_le : x.2.length ≤ L :=
    (SizedListEncoding.length_le (encL := encList _) (encList (encProd encNat encBool)) x.2).trans
      hψ_le
  have hr_enc : (encList encBits rows).length ≤ (7 * pNLen L) * (2 * L + 1) :=
    (length_encList_le encBits rows (b := L) fun r hr => by
      simpa only [encBits_apply, (hrprops r hr).1] using hm_le).trans
      (Nat.mul_le_mul_right (2 * L + 1) (hrlen.trans (Nat.mul_le_mul_left 7 hN_le)))
  have hcin : (encCandIn ((NOf x.1, x.2), rows)).length ≤ candInBound L := by
    enc_len [encCandIn, encCandCtx, candInBound]
  have hrg := (hRowG ((NOf x.1, x.2), rows)).trans (hmRowG hcin)
  unfold compiledRowCertificate guardedTargetOfPolyTime; rw [guardedTargetCertificate_time]
  by_cases h6 : rows.length ≤ 6 * NOf x.1
  · simp only [decide_eq_true h6, ↓reduceIte, NativeCertificate.comp_time]
    have hts := (hToSys ((NOf x.1, x.2), rows)).trans (hmToSys hcin)
    have hsys_len := (hSysLen ((NOf x.1, x.2), rows)).trans (hmSysLen hcin)
    have his := isCompiledSparseSystem_compileParitySystemBounded hw hsub h6
      fun r hr => (hrprops r hr).2
    exact (Nat.add_le_add hrg (Nat.add_le_add hts (hR x hfast _ his hsys_len))).trans
      (by dsimp only [pCandOver]; omega)
  · simp only [decide_eq_false h6, Bool.false_eq_true, ↓reduceIte, NativeCertificate.const_time]
    dsimp only [pCandOver]; omega

/-- **Explicit certificate-level workspace and split-time bounds for
`sparseCNFDeclaredCertificate`.** -/
theorem exists_sparseCNFDeclaredCertificate_bounds (k N₀ : ℕ)
    (hNOf : ComputableInPolyTime NOf encP encUnary) (hBOf : ComputableInPolyTime BOf encP encUnary)
    {polyCounter : ℕ × List (List (List ℕ)) → ℕ}
    (cPoly : NativeCertificate polyCounter (encProd encUnary encSparseSystem) encNat)
    (hSpace : PolyBounded (fun y => (encProd encUnary encSparseSystem y).length) cPoly.space) :
    ∃ poly qInit polySys : ℕ → ℕ,
      Cslib.PolynomiallyBounded poly ∧ Cslib.PolynomiallyBounded qInit ∧
      Cslib.PolynomiallyBounded polySys ∧
      (∀ x, (sparseCNFDeclaredCertificate k N₀ hNOf hBOf cPoly).space x ≤
        poly (encProd encP encCNF x).length) ∧
      ∀ R, ValidPolyTimeBound encP NOf BOf k N₀ cPoly polySys R → ∀ x,
        (sparseCNFDeclaredCertificate k N₀ hNOf hBOf cPoly).time x ≤
          2 * (sparseCNFTimeBound encP NOf BOf k N₀ poly qInit R x + 1) := by
  obtain ⟨pCandOver, polySys, hpCandOver, hpolySys, hCandT⟩ :=
    exists_compiledRowCertificate_bounds (BOf := BOf) k N₀ hNOf cPoly
  have hGreedyInSpace := polyBounded_fastPathGreedyInCert_space hNOf hBOf
  have hCandSpace := polyBounded_compiledRowCertificate_space k cPoly hSpace
  let hG := computableInO_greedy (compiledRowCertificate k cPoly) hCandSpace
    (greedyMaxCellTime k cPoly) (fun a _ hi _ hj => le_greedyMaxCellTime k cPoly a hi hj)
  obtain ⟨pBase, hpBase, _, hBase⟩ := exists_mono_poly <|
    ((((polyBounded_sparseCNFDeclaredCertificate_space k N₀ hNOf hBOf cPoly hSpace).add
      (NativeCertificate.ofPolyTime_isPolynomial
        (computableInPolyTime_entersSparseFastPath k N₀ hNOf hBOf)).1).add
      (isPolynomial_nonFastFallbackCertificate k N₀ hNOf).1).add
      (NativeCertificate.ofPolyTime_isPolynomial (computableInPolyTime_mbPair hBOf)).1).add
      ((PolyBounded.of_polynomiallyBounded id hG.choose_spec.1).comp
        (NativeCertificate.polyBounded_length_of_space (c := fastPathGreedyInCert hNOf hBOf)
          hGreedyInSpace))
  obtain ⟨pAsmG, hpAsmG, hAsmG⟩ := exists_withInputPost_time
    (initRowsCertificate (encP := encP) hBOf) (computableInPolyTime_assembleGreedyInput hNOf hBOf)
    (polyBounded_initRowsCertificate_space (encP := encP) hBOf)
  obtain ⟨pAsmF, hpAsmF, hAsmF⟩ := exists_withInputPost_time
    ((greedyBoundedCertificate k cPoly).comp (fastPathGreedyInCert hNOf hBOf))
    (computableInPolyTime_assembleFinalCand hNOf)
    (polyBounded_comp_space _ _ (polyBounded_greedyBoundedCertificate_space k cPoly hSpace)
      hGreedyInSpace)
  obtain ⟨pCap, hpCap, hCap⟩ := exists_withInputPost_time
    ((compiledRowCertificate k cPoly).comp (fastPathFinalCandCert k hNOf hBOf cPoly))
    (computableInPolyTime_capByTwoPow hNOf)
    (polyBounded_comp_space _ _ hCandSpace
      (polyBounded_fastPathFinalCandCert_space k hNOf hBOf cPoly hSpace))
  let qInit := initialTestsRows_computableInO.choose
  let poly (L : ℕ) : ℕ := pBase L + pAsmG L + pAsmF L + pCap L + pCandOver L
  refine ⟨poly, qInit, polySys, by growth_poly,
    initialTestsRows_computableInO.choose_spec.choose_spec.1, hpolySys,
    fun x => by
      have := hBase x
      dsimp only [poly]; omega,
    fun R hR x => ?_⟩
  have hb := hBase x
  unfold sparseCNFDeclaredCertificate guardedTargetOfPolyTime sparseCNFTimeBound
  rw [guardedTargetCertificate_time]
  cases hfast : entersSparseFastPath k N₀ (NOf x.1) (BOf x.1) x.2
  · simp only [hfast, Bool.false_eq_true, ↓reduceIte]
    dsimp only [poly]; omega
  · simp only [hfast, ↓reduceIte]
    obtain ⟨hv, he, hnil, _, hmB⟩ := entersSparseFastPath_eq_true_iff.mp hfast
    obtain ⟨hN1, _⟩ := one_le_of_validDeclaredInput hv he hnil
    obtain ⟨hinit_len, hinit_rows, _⟩ := initialTestsRows_spec hN1 (by grind : 1 ≤ BOf x.1) hmB
    let gIn := assembleGreedyInput NOf BOf (x, initialTestsRows x.2.length (BOf x.1))
    let rowsAt := greedyParityRowsAt
      (fun r => compiledRowCounter k polyCounter ((NOf x.1, x.2), r))
      x.2.length (greedyRowListLength (BOf x.1) x.2.length)
      (initialTestsRows x.2.length (BOf x.1))
    have hP_le := greedyRowListLength_le_initialRowWeightBound (BOf x.1) x.2.length
    have hrows_inv : ∀ i r, r ∈ rowsAt i →
        r.length = x.2.length ∧ r.count true ≤ initialRowWeightBound (BOf x.1) x.2.length :=
      fun _ r hr => (mem_greedyParityRowsAt _ hr).elim (hinit_rows r) fun h =>
        ⟨h.1, h.2.trans hP_le⟩
    have hmax_cell : greedyMaxCellTime k cPoly gIn ≤
        pCandOver (encProd encP encCNF x).length + R x :=
      listMax_le fun i hi => listMax_le fun _ _ => hCandT R hR x hfast _
        (by
          have := List.mem_range.mp hi
          dsimp only [gIn, assembleGreedyInput] at this ⊢
          rw [List.length_append, List.length_singleton, length_greedyParityRowsAt]
          omega)
        fun r hr => (List.mem_append.mp hr).elim (hrows_inv i r) fun hc => by
          rw [List.mem_singleton.mp hc]
          exact ⟨length_materializeTestRow _ _,
            (count_true_materializeTestRow_decodeTestTuple_le _ _ _).trans hP_le⟩
    let finalRows := rowsAt (3 * NOf x.1)
    have hfinal_cand_t : (compiledRowCertificate k cPoly).time ((NOf x.1, x.2), finalRows) ≤
        pCandOver (encProd encP encCNF x).length + R x :=
      hCandT R hR x hfast finalRows
        (by
          dsimp only [finalRows]
          rw [length_greedyParityRowsAt]
          omega)
        (hrows_inv _)
    let K := (3 * NOf x.1 + 1) *
      (candidateTupleCount x.2.length (greedyRowListLength (BOf x.1) x.2.length) + 1)
    have hgreedy_t : (greedyBoundedCertificate k cPoly).time gIn ≤
        K * (poly (encProd encP encCNF x).length + R x) := by
      simp only [greedyBoundedCertificate, hSpace, ↓reduceDIte]
      exact Nat.mul_le_mul_left K (by dsimp only [id, gIn, poly] at hb hmax_cell ⊢; omega)
    have hfinal_absorb : (compiledRowCertificate k cPoly).time ((NOf x.1, x.2), finalRows) ≤
        K * (poly (encProd encP encCNF x).length + R x) :=
      (hfinal_cand_t.trans (by dsimp only [poly]; omega)).trans
        (Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)))
    have hA := hAsmG x
    have hF := hAsmF x
    have hC := hCap x
    simp only [fastPathCertificate, fastPathFinalCandCert, fastPathGreedyInCert,
      NativeCertificate.comp_time] at hA hF hC ⊢
    change _ + (withInputPost _ _).time x ≤ _
    dsimp only [K, poly, gIn, finalRows, rowsAt, assembleGreedyInput, assembleFinalCand,
      greedyParityRows, Function.comp_apply] at hA hF hC hgreedy_t hfinal_absorb ⊢
    have hinit_eq : (initRowsCertificate (encP := encP) hBOf).time x =
        (NativeCertificate.ofPolyTime (computableInPolyTime_mbPair hBOf)).time x +
          2 ^ qInit (BOf x.1 + Nat.log 2 (x.2.length + 2)) := rfl
    rw [hinit_eq] at hA
    omega

/-- **Split `ComputableInOWithOutput` time and polynomial-workspace bound for
`sparseCNFDeclaredCounter`.** -/
theorem computableInO_sparseCNFDeclaredCounter (k N₀ : ℕ)
    (hNOf : ComputableInPolyTime NOf encP encUnary) (hBOf : ComputableInPolyTime BOf encP encUnary)
    {polyCounter : ℕ × List (List (List ℕ)) → ℕ}
    (cPoly : NativeCertificate polyCounter (encProd encUnary encSparseSystem) encNat)
    (hSpace : PolyBounded (fun y => (encProd encUnary encSparseSystem y).length) cPoly.space) :
    ∃ poly qInit polySys : ℕ → ℕ, Cslib.PolynomiallyBounded poly ∧
      Cslib.PolynomiallyBounded qInit ∧ Cslib.PolynomiallyBounded polySys ∧
      ∀ R, ValidPolyTimeBound encP NOf BOf k N₀ cPoly polySys R →
        ComputableInOWithOutput (sparseCNFDeclaredCounter NOf BOf k N₀ polyCounter)
          (encProd encP encCNF) encNat (sparseCNFTimeBound encP NOf BOf k N₀ poly qInit R)
          (fun x => poly (encProd encP encCNF x).length) := by
  obtain ⟨poly, qInit, polySys, hpoly, hqInit, hpolySys, hS, hT⟩ :=
    exists_sparseCNFDeclaredCertificate_bounds k N₀ hNOf hBOf cPoly hSpace
  exact ⟨poly, qInit, polySys, hpoly, hqInit, hpolySys, fun R hR =>
    (sparseCNFDeclaredCertificate k N₀ hNOf hBOf cPoly).computes.mono 2 (hT R hR) fun x =>
      (hS x).trans (by omega)⟩

end Cslib.Complexity.SparseCNFLeafCounter
