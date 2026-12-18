/-
Copyright (c) 2026 Abhradeep Thakurta, Daniel M. Roy. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhradeep Thakurta, Daniel M. Roy
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.FreeMonoid.Basic
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Clean Non-Commutative Catalytic Powering: Model and Specification

Defines the algebraic register-program model for clean non-commutative catalytic powering
(Mertz, *Bull. EATCS* 141 / *ECCC* TR23-179, 2023, Open Problem 15; Buhrman, Cleve, Koucký, Loff,
and Speelman, *STOC* 2014; Alekseev, Filmus, Mertz, Smal, and Vinciguerra, *MFCS* 2025):

## Main definitions
- `FreeAlg K m`: the free associative unital `K`-algebra `K⟨X, τ_0, τ_1, …, τ_m⟩`, with
  total word length `wordLen`, augmentation powers `InAugPow` / `ModAugEq`, and the `X`-free
  pure-`τ` subalgebra `IsPureTau`.
- `RegInstr`, `RegProg`, `RegProg.numCalls`, `RegProg.IsUnitCall`, `RegProg.IsPassive`:
  register programs interleaving arbitrary finite-degree non-commutative polynomial shears
  `R_dst ← R_dst + p(R_{≠ dst})` (allowing nonzero scalar constants) with scalar-weighted oracle
  calls `R_dst ← R_dst + λ • X`. Coefficients lie in the commutative ring `K`, which acts centrally;
  Mertz's Definition 4 (TR23-179, p. 17) does not impose this restriction.
- `evalProgInAlg`, `evalProgFree`, `CleanlyComputesPowFree`, `CleanlyComputesPowInAlg`,
  `CleanlyComputesPowUpperTri`: operational semantics and clean `X^k` computation in `FreeAlg K m`,
  in any associative unital `K`-algebra `A`, and on upper-triangular matrices over `K`.
-/

public section

noncomputable section

namespace Cslib.Catalytic.NoncommPowering

/-- Generator alphabet `{X, τ_0, …, τ_m}`: `none` is input `X`, `some j` is initial `τ_j`. -/
abbrev Sym (m : ℕ) : Type := Option (Fin (m + 1))

/-- Multiplicative monoid of finite words (monomials) over `{X, τ_0, …, τ_m}`. -/
abbrev Word (m : ℕ) : Type := FreeMonoid (Sym m)

/-- Free associative unital `K`-algebra `K⟨X, τ_0, …, τ_m⟩`. -/
abbrev FreeAlg (K : Type*) [CommRing K] (m : ℕ) : Type _ := MonoidAlgebra K (Word m)

/-- Non-commuting input generator `X ∈ FreeAlg K m`. -/
@[expose] def genX (K : Type*) [CommRing K] (m : ℕ) : FreeAlg K m :=
  MonoidAlgebra.of K (Word m) (FreeMonoid.of none)

/-- Initial register generator `τ_j ∈ FreeAlg K m` (`j = 0` is output `R_0`, `j.succ` are work). -/
@[expose] def genTau (K : Type*) [CommRing K] {m : ℕ} (j : Fin (m + 1)) : FreeAlg K m :=
  MonoidAlgebra.of K (Word m) (FreeMonoid.of (some j))

/-- Total word length `|w|` of a monomial `w ∈ Word m`. -/
@[expose] def wordLen {m : ℕ} (w : Word m) : ℕ := w.toList.length

/-- Membership in the `q`-th power `𝔪^q` of the augmentation ideal (supported on `|w| ≥ q`). -/
@[expose] def InAugPow {K : Type*} [CommRing K] {m : ℕ} (q : ℕ) (P : FreeAlg K m) : Prop :=
  ∀ w : Word m, wordLen w < q → P.coeff w = 0

/-- Congruence `A ≡ B (mod 𝔪^q)` in `FreeAlg K m`. -/
@[expose] def ModAugEq {K : Type*} [CommRing K] {m : ℕ} (q : ℕ) (A B : FreeAlg K m) : Prop :=
  InAugPow q (A - B)

/-- Membership in the `X`-free subalgebra `K⟨τ_0, …, τ_m⟩ ⊂ FreeAlg K m`. -/
@[expose] def IsPureTau {K : Type*} [CommRing K] {m : ℕ} (P : FreeAlg K m) : Prop :=
  ∀ w ∈ P.coeff.support, (none : Sym m) ∉ FreeMonoid.toList w

/-- Register indices distinct from target register `dst` (`{0, …, m} \ {dst}`). -/
abbrev OtherReg (m : ℕ) (dst : Fin (m + 1)) : Type := { j : Fin (m + 1) // j ≠ dst }

/-- Non-commutative polynomial `p ∈ K⟨y_{j ≠ dst}⟩` of arbitrary finite degree (with constants). -/
abbrev ShearPoly (K : Type*) [CommRing K] (m : ℕ) (dst : Fin (m + 1)) : Type _ :=
  MonoidAlgebra K (FreeMonoid (OtherReg m dst))

/-- Evaluates `p ∈ K⟨y_{j ≠ dst}⟩` on the current register state `regs : Fin (m + 1) → A` in any
    associative unital `K`-algebra `A`. -/
@[expose] def evalShearInAlg {K A : Type*} [CommRing K] [Ring A] [Algebra K A] {m : ℕ}
    {dst : Fin (m + 1)} (p : ShearPoly K m dst) (regs : Fin (m + 1) → A) : A :=
  MonoidAlgebra.lift K A (FreeMonoid (OtherReg m dst)) (FreeMonoid.lift fun u => regs u.val) p

/-- Single register-program instruction: either an `X`-free polynomial shear on `R_dst`
    or a `λ`-weighted oracle call `R_dst ← R_dst + λ • X`. -/
inductive RegInstr (K : Type*) [CommRing K] (m : ℕ) : Type _ where
  | shear (dst : Fin (m + 1)) (poly : ShearPoly K m dst) : RegInstr K m
  | call (dst : Fin (m + 1)) (lam : K) : RegInstr K m

/-- Finite register program over `K` on `m + 1` registers `(R_0, R_1, …, R_m)`. -/
abbrev RegProg (K : Type*) [CommRing K] (m : ℕ) : Type _ := List (RegInstr K m)

/-- Boolean indicator of whether instruction `I` is an oracle call to `X`. -/
@[expose] def RegInstr.isCall {K : Type*} [CommRing K] {m : ℕ} : RegInstr K m → Bool
  | .shear _ _ => false
  | .call _ _ => true

/-- Total number `C` of oracle calls to `X` executed by `P`. -/
@[expose] def RegProg.numCalls {K : Type*} [CommRing K] {m : ℕ} (P : RegProg K m) : ℕ :=
  (P.filter fun I => I.isCall).length

/-- Predicate that every oracle call in `P` has unit scalar weight `λ ∈ {+1, -1}`. -/
@[expose] def RegProg.IsUnitCall {K : Type*} [CommRing K] {m : ℕ} (P : RegProg K m) : Prop :=
  ∀ I ∈ P, match I with
    | .shear _ _ => True
    | .call _ lam => lam = 1 ∨ lam = -1

/-- Predicate that output register `R_0` (`0 : Fin (m + 1)`) never appears on the right-hand side
    of any shear polynomial (`passive-output` register program). -/
@[expose] def RegProg.IsPassive {K : Type*} [CommRing K] {m : ℕ} (P : RegProg K m) : Prop :=
  ∀ I ∈ P, match I with
    | .shear _ poly => ∀ w ∈ poly.coeff.support, ∀ u ∈ FreeMonoid.toList w, u.val ≠ 0
    | .call _ _ => True

/-- Executes one instruction `I` from register state `regs : Fin (m + 1) → A` on input `x : A`. -/
@[expose] def evalInstrInAlg {K A : Type*} [CommRing K] [Ring A] [Algebra K A] {m : ℕ}
    (x : A) (I : RegInstr K m) (regs : Fin (m + 1) → A) : Fin (m + 1) → A :=
  match I with
  | .shear dst poly => Function.update regs dst (regs dst + evalShearInAlg poly regs)
  | .call dst lam   => Function.update regs dst (regs dst + lam • x)

/-- Executes program `P` sequentially from initial register state `regs` on input `x : A`. -/
@[expose] def evalProgInAlg {K A : Type*} [CommRing K] [Ring A] [Algebra K A] {m : ℕ}
    (x : A) (P : RegProg K m) (regs : Fin (m + 1) → A) : Fin (m + 1) → A :=
  P.foldl (fun st I => evalInstrInAlg x I st) regs

/-- Canonical symbolic initial register assignment `(τ_0, τ_1, …, τ_m)` in `FreeAlg K m`. -/
@[expose] def initRegsFree (K : Type*) [CommRing K] (m : ℕ) : Fin (m + 1) → FreeAlg K m := genTau K

/-- Symbolic final register tuple produced by `P` in `FreeAlg K m`. -/
@[expose] def evalProgFree {K : Type*} [CommRing K] {m : ℕ} (P : RegProg K m) :
    Fin (m + 1) → FreeAlg K m :=
  evalProgInAlg (genX K m) P (initRegsFree K m)

/-- `P` cleanly computes `X^k` identically in `FreeAlg K m = K⟨X, τ_0, …, τ_m⟩`. -/
@[expose] def CleanlyComputesPowFree {K : Type*} [CommRing K] {m : ℕ} (P : RegProg K m)
    (k : ℕ) : Prop :=
  evalProgFree P 0 = genTau K 0 + (genX K m) ^ k ∧
    ∀ j : Fin m, evalProgFree P j.succ = genTau K j.succ

/-- `P` cleanly computes `x^k` for every input `x` and initial state `tau` in `K`-algebra `A`. -/
@[expose] def CleanlyComputesPowInAlg {K : Type*} [CommRing K] (A : Type*) [Ring A] [Algebra K A]
    {m : ℕ} (P : RegProg K m) (k : ℕ) : Prop :=
  ∀ (x : A) (tau : Fin (m + 1) → A),
    evalProgInAlg x P tau 0 = tau 0 + x ^ k ∧
      ∀ j : Fin m, evalProgInAlg x P tau j.succ = tau j.succ

/-- `P` cleanly computes `x^k` on all upper-triangular `(N × N)` matrices over `K`. -/
@[expose] def CleanlyComputesPowUpperTri {K : Type*} [CommRing K] {m : ℕ}
    (P : RegProg K m) (N k : ℕ) : Prop :=
  ∀ (x : Matrix (Fin N) (Fin N) K) (tau : Fin (m + 1) → Matrix (Fin N) (Fin N) K),
    x.IsUpperTriangular → (∀ i, (tau i).IsUpperTriangular) →
      evalProgInAlg x P tau 0 = tau 0 + x ^ k ∧
        ∀ j : Fin m, evalProgInAlg x P tau j.succ = tau j.succ

end Cslib.Catalytic.NoncommPowering

end

end
