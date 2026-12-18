/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa, Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Primitives.Garbling.Basic
public import CslibFrontier.Crypto.Protocols.MPC.Basic
public import CslibFrontier.Crypto.Protocols.MPC.TwoParty
public import CslibFrontier.Foundations.Data.BitString.ZModPow2
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Uniform

/-!
# ABY two-party sharing types

Foundational definitions for the ABY mixed-protocol two-party computation framework of Demmler,
Schneider, and Zohner [DemmlerSchneiderZohner2015] (NDSS 2015, Sections III–IV, pp. 5–8):

* **ABY two-party sharing structures (`AShare`, `BShare`, `YGarblerShare`, `YShare`):**
  - `AShare k` (Section III-A1, p. 5): additive shares `(share0, share1)` over `ZMod (2 ^ k)` with
    secret `share0 + share1`.
  - `BShare k` (Section III-B1, p. 6): XOR shares `(share0, share1)` in `BitString k` with secret
    `share0 + share1` (coordinatewise XOR via `BooleanRing Bool`).
  - `YShare k L` (Section III-C1, p. 6): point-and-permute Yao sharing where party `0` (garbler)
    holds independent per-wire keys and permutation bits (`YGarblerShare k L`) and party `1`
    (evaluator) holds `k` active labels `(key, colour) : L × Bool`, decoding via
    `Cslib.Crypto.Garbling.decode` (`YShare.secret`, `YShare.secret_of_valid`). Over uniform
    garbler material, the evaluator's active labels are uniform and independent of the secret
    (`activeLabels_uniform`).
* **Two-party coin helper (`TwoPartyCoins`, `twoPartyCoinsOf`, `sampleTwoPartyCoins`):** packages
  uniform coins for party `0` and trivial `Unit` coins for party `1`, shared by the ABY
  conversion protocols.

## Main definitions

* `Cslib.Crypto.Protocols.MPC.ABY.AShare`, `Cslib.Crypto.Protocols.MPC.ABY.AShare.secret`,
  `Cslib.Crypto.Protocols.MPC.ABY.BShare`, `Cslib.Crypto.Protocols.MPC.ABY.BShare.secret`,
  `Cslib.Crypto.Protocols.MPC.ABY.YGarblerShare`,
  `Cslib.Crypto.Protocols.MPC.ABY.YGarblerShare.label`,
  `Cslib.Crypto.Protocols.MPC.ABY.YShare`, `Cslib.Crypto.Protocols.MPC.ABY.YShare.Valid`,
  `Cslib.Crypto.Protocols.MPC.ABY.YShare.secret`: ABY two-party sharing types.
* `Cslib.Crypto.Protocols.MPC.ABY.TwoPartyCoins`,
  `Cslib.Crypto.Protocols.MPC.ABY.twoPartyCoinsOf`,
  `Cslib.Crypto.Protocols.MPC.ABY.sampleTwoPartyCoins`,
  `Cslib.Crypto.Protocols.MPC.ABY.YaoPartyType`: protocol typing and coin helpers.

## Main results

* `Cslib.Crypto.Protocols.MPC.ABY.YShare.secret_of_valid`,
  `Cslib.Crypto.Protocols.MPC.ABY.activeLabels_uniform`: Yao colour-bit decoding and active-label
  uniformity.

## References

* [D. Demmler, T. Schneider, and M. Zohner, *ABY – A Framework for Efficient Mixed-Protocol
  Secure Two-Party Computation*][DemmlerSchneiderZohner2015], NDSS 2015, Section III (pp. 5–6).
-/

public section

namespace Cslib.Crypto.Protocols.MPC.ABY

open Cslib Cslib.Crypto.Garbling Cslib.Crypto.Protocols.MPC Cslib.Probability

/-! ### ABY Two-Party Sharing Types (`AShare`, `BShare`, `YShare`) -/

/-- Two-party ABY Arithmetic sharing over `ZMod (2 ^ k)` ([DemmlerSchneiderZohner2015],
Section III-A1, p. 5): `P₀` holds `share0`, `P₁` holds `share1`, and the secret is
`share0 + share1`. -/
@[ext] structure AShare (k : ℕ) where
  /-- Party `0`'s additive share. -/
  share0 : ZMod (2 ^ k)
  /-- Party `1`'s additive share. -/
  share1 : ZMod (2 ^ k)
  deriving DecidableEq

/-- Reconstructed secret `a.share0 + a.share1` of a two-party arithmetic share `AShare k`. -/
@[expose] def AShare.secret {k : ℕ} (a : AShare k) : ZMod (2 ^ k) :=
  a.share0 + a.share1

/-- Two-party ABY Boolean sharing of `k` bits ([DemmlerSchneiderZohner2015], Section III-B1, p. 6):
`P₀` holds `share0`, `P₁` holds `share1`, and the secret is `share0 + share1` (coordinatewise XOR).
-/
@[ext] structure BShare (k : ℕ) where
  /-- Party `0`'s Boolean share. -/
  share0 : BitString k
  /-- Party `1`'s Boolean share. -/
  share1 : BitString k
  deriving DecidableEq

/-- Reconstructed secret `b.share0 + b.share1` of a two-party Boolean share `BShare k`. -/
@[expose] def BShare.secret {k : ℕ} (b : BShare k) : BitString k :=
  b.share0 + b.share1

/-- Garbler (`P₀`) component of a two-party ABY Yao sharing on `k` wires with key space `L`
([DemmlerSchneiderZohner2015], Section III-C1, p. 6, instantiated with independent per-wire keys
and point-and-permute colour bits): for each wire `j : Fin k`, wire keys `key j b` and colour
permutation bit `perm j`. -/
@[ext] structure YGarblerShare (k : ℕ) (L : Type) where
  /-- Wire key for wire `j` and semantic bit `b`. -/
  key : Fin k → Bool → L
  /-- Point-and-permute colour permutation bit for wire `j`. -/
  perm : BitString k

/-- Point-and-permute wire label `(g.key j b, b + g.perm j)` for wire `j` and semantic bit `b`. -/
@[expose] def YGarblerShare.label {k : ℕ} {L : Type}
    (g : YGarblerShare k L) (j : Fin k) (b : Bool) : L × Bool :=
  (g.key j b, b + g.perm j)

noncomputable instance instFintypeYGarblerShare (k : ℕ) (L : Type) [Fintype L] :
    Fintype (YGarblerShare k L) :=
  Fintype.ofEquiv ((Fin k → Bool → L) × BitString k)
    { toFun p := ⟨p.1, p.2⟩
      invFun g := (g.key, g.perm)
      left_inv _ := rfl
      right_inv _ := rfl }

instance instNonemptyYGarblerShare (k : ℕ) (L : Type) [Nonempty L] :
    Nonempty (YGarblerShare k L) :=
  ⟨⟨fun _ _ => Classical.arbitrary L, fun _ => false⟩⟩

/-- Two-party ABY Yao sharing on `k` wires: `P₀` holds garbler keys and permutation bits `garbler`,
and `P₁` holds the `k` active point-and-permute wire labels `active`. -/
@[ext] structure YShare (k : ℕ) (L : Type) where
  /-- Garbler (`P₀`) wire keys and permutation bits. -/
  garbler : YGarblerShare k L
  /-- Evaluator (`P₁`) active wire labels `(key, colour)`. -/
  active : Fin k → L × Bool

/-- Validity invariant of a `YShare k L` encoding `x : BitString k`: each active wire label equals
the garbler's wire label `y.garbler.label j (x j)`. -/
@[expose] def YShare.Valid {k : ℕ} {L : Type} (y : YShare k L) (x : BitString k) : Prop :=
  ∀ j : Fin k, y.active j = y.garbler.label j (x j)

/-- Semantic bit vector decoded from `P₀`'s permutation bits and `P₁`'s active colour bits via
`Cslib.Crypto.Garbling.decode`. -/
@[expose] def YShare.secret {k : ℕ} {L : Type} (y : YShare k L) : BitString k :=
  Garbling.decode y.garbler.perm y.active

/-- On any valid `YShare k L` encoding `x`, colour-bit decoding recovers `x` exactly. -/
theorem YShare.secret_of_valid {k : ℕ} {L : Type} {y : YShare k L} {x : BitString k}
    (hv : y.Valid x) : y.secret = x := by
  ext j
  simp only [YShare.secret, Garbling.decode, hv j, YGarblerShare.label]
  cases y.garbler.perm j <;> cases x j <;> rfl

/-- Over uniform garbler keys and permutation bits, the evaluator's active labels are uniformly
distributed on `Fin k → L × Bool` and statistically independent of `x`. -/
theorem activeLabels_uniform {k : ℕ} {L : Type} [Fintype L] [Nonempty L] (x : BitString k) :
    (PMF.uniformOfFintype (YGarblerShare k L)).map (fun g j => g.label j (x j)) =
      PMF.uniformOfFintype (Fin k → L × Bool) := by
  classical
  let e : YGarblerShare k L ≃ ((Fin k → L × Bool) × (Fin k → L)) :=
    { toFun g := (fun j => g.label j (x j), fun j => g.key j (!(x j)))
      invFun p :=
        { key j b := if b = x j then (p.1 j).1 else p.2 j
          perm j := (p.1 j).2 + x j }
      left_inv g := by
        ext j b
        · simp only [YGarblerShare.label]
          cases hxj : x j <;> cases b <;> rfl
        · simp only [YGarblerShare.label]
          cases g.perm j <;> cases x j <;> rfl
      right_inv p := by
        refine Prod.ext (funext fun j => Prod.ext ?_ ?_) (funext fun j => ?_)
        · simp only [YGarblerShare.label, ↓reduceIte]
        · simp only [YGarblerShare.label]
          cases (p.1 j).2 <;> cases x j <;> rfl
        · cases hxj : x j <;> simp [hxj] }
  have hcomp : (fun g : YGarblerShare k L => fun j => g.label j (x j)) = Prod.fst ∘ e := rfl
  rw [hcomp, ← PMF.map_comp, PMF.uniformOfFintype_map_equiv e, PMF.uniformOfFintype_prod_map_fst]

/-! ### Shared Two-Party Protocol Typing and Coin Helpers -/

/-- Per-party view of a `YShare k L`: party `0` holds `YGarblerShare k L` and party `1` holds
active wire labels `Fin k → L × Bool`. -/
@[expose, reducible] def YaoPartyType (k : ℕ) (L : Type) : Fin 2 → Type :=
  TwoPartyFamily (YGarblerShare k L) (Fin k → L × Bool)

/-- Standard two-party coin family: party `0` draws from `C` and party `1` uses `Unit`. -/
@[expose, reducible] def TwoPartyCoins (C : Type) : Fin 2 → Type :=
  TwoPartyFamily C Unit

/-- Package party `0`'s coin `c₀ : C` and party `1`'s trivial coin `()` into `TwoPartyCoins C`. -/
@[expose] def twoPartyCoinsOf {C : Type} (c₀ : C) (i : Fin 2) : TwoPartyCoins C i :=
  twoPartyTuple c₀ () i

/-- Standard two-party coin sampler: `P₀` samples uniformly from `C`, `P₁` uses `()`. -/
@[expose] noncomputable def sampleTwoPartyCoins (C : Type) [Fintype C] [Nonempty C] (i : Fin 2) :
    ProbComp (TwoPartyCoins C i) :=
  Fin.cases (ProbComp.uniform C) (fun _ => pure ()) i

/-- Evaluating the product coin sampler `OracleComp.pi (sampleTwoPartyCoins C)` is pushing the
uniform distribution on `C` forward along `twoPartyCoinsOf`. -/
theorem eval_pi_sampleTwoPartyCoins {C : Type} [Fintype C] [Nonempty C] :
    ProbComp.eval (OracleComp.pi (sampleTwoPartyCoins C)) =
      (PMF.uniformOfFintype C).map twoPartyCoinsOf := by
  have hs0 : ProbComp.eval (sampleTwoPartyCoins C 0) = PMF.uniformOfFintype C :=
    ProbComp.eval_uniform (α := C)
  have hs1 : ProbComp.eval (sampleTwoPartyCoins C (Fin.succ 0)) =
      PMF.pure (() : TwoPartyCoins C (Fin.succ 0)) := rfl
  simp only [OracleComp.pi_succ, OracleComp.pi_zero, pmf_norm, hs0, hs1, ← PMF.bind_pure_comp]
  refine congrArg (PMF.bind (PMF.uniformOfFintype C)) (funext fun c => ?_)
  erw [PMF.pure_bind]
  simp only [pmf_norm]
  exact congrArg PMF.pure
    (funext (β := TwoPartyCoins C) fun i => match i with | 0 => rfl | 1 => rfl)

end Cslib.Crypto.Protocols.MPC.ABY
