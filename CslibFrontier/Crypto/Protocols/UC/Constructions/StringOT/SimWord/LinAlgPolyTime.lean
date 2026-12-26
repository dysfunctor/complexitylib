/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Crypto.Protocols.UC.Constructions.StringOT.SimWord.LinAlg
public import CslibFrontier.Crypto.Protocols.UC.GF2AffineCodec
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString.Dot
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Prefix
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Uniform Polynomial-Time Certificates for `StringOT` 𝔽₂ Row Reduction

Proves uniform multi-tape Turing-machine `ComputableInPolyTime` certificates for every computable
𝔽₂ linear-algebra and fiber-completion primitive in `Constructions.StringOT.SimWord.LinAlg`
(`reduceStep`, `reduceEq`, `elimCol`, `firstTrueIdx`, `insertEq`, `rref`, `branchMatBit`,
`branchMaskedRow`, `branchEqs`, `isSurjWord`, `completeAff`, and `completeFib`).

## Encodings

* `encPivotEq`: encodes `PivotEq` as `(col, row, rhs)` under `(encUnary, encBits, encBool)`.
* `encRrefState`: encodes `RrefState` as `(pivots, consistent)` under
  `(encList encPivotEq, encBool)`.
* Revealed-coordinate association lists `rev : List (ℕ × Bool)` are encoded under
  `encList (encProd encNat encBool)` matching `StringOTSimWordState`, augmented `𝔽₂` equation lists
  reuse `encGF2AffineEqs` (`UC.GF2AffineCodec`), and matrix dimensions `l, M, N` and column/row
  indices use `encUnary`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.StringOTSimWord.Internal.encPivotEq`,
  `Cslib.Crypto.Protocols.UC.StringOTSimWord.Internal.encRrefState`: framed encodings for RREF
  accumulators.

## Main results

* `Cslib.Crypto.Protocols.UC.StringOTSimWord.Internal.computable_rref`: uniform polynomial-time
  RREF certificate over arbitrary augmented 𝔽₂ equation lists.
* `Cslib.Crypto.Protocols.UC.StringOTSimWord.Internal.computable_branchEqs`,
  `computable_isSurjWord`, `computable_completeAff`, `computable_completeFib`: uniform
  polynomial-time `StringOT` branch-equation, surjectivity-test, and affine/fiber completion
  certificates.
-/

public section

namespace Cslib.Crypto.Protocols.UC.StringOTSimWord.Internal

open Turing.MultiTapeTM

/-! ### Encodings for `PivotEq` and `RrefState` -/

/-- Framed binary encoding of `PivotEq` as `(col, row, rhs)` with unary pivot column `col`, raw
bit-list `row`, and bit `rhs`. -/
enc_structure encPivotEq : PivotEq where
  col : encUnary, row : encBits, rhs : encBool

/-- Framed binary encoding of `RrefState` as `(pivots, consistent)` with framed pivot list
`encList encPivotEq` and consistency bit `encBool`. -/
enc_structure encRrefState : RrefState where
  pivots : (encList encPivotEq), consistent : encBool

/-- Framing abbreviation for revealed-coordinate association lists `List (ℕ × Bool)` with binary
keys (`encNat`) and Boolean values (`encBool`). -/
abbrev encRevList : List (ℕ × Bool) ↪ List Bool :=
  encList (encProd encNat encBool)

/-! ### Local length and lookup helpers -/

attribute [local fun_prop] ComputableInPolyTime.bitsGetDWithInput

@[local fun_prop] private theorem computable_zipXor {α : Type} {ea : α ↪ List Bool}
    {xs ys : α → List Bool}
    (hxs : ComputableInPolyTime xs ea encBits) (hys : ComputableInPolyTime ys ea encBits) :
    ComputableInPolyTime (fun a => (xs a).zipWith Bool.xor (ys a)) ea encBits :=
  ComputableInPolyTime.bitsZipWithInput Bool.xor hxs hys

@[local fun_prop] private theorem computable_revLookup_u {α : Type} {ea : α ↪ List Bool}
    {rev : α → List (ℕ × Bool)} {i : α → ℕ}
    (hrev : ComputableInPolyTime rev ea encRevList)
    (hi : ComputableInPolyTime i ea encUnary) :
    ComputableInPolyTime (fun a => (rev a).lookup (i a)) ea (encSilentOption encBool) :=
  ComputableInPolyTime.listLookup_with hrev (ComputableInPolyTime.unary_to_binary.comp hi)

private theorem length_reduceStep_le (acc : List Bool × Bool) (p : PivotEq) :
    (reduceStep acc p).1.length ≤ acc.1.length := by
  dsimp only [reduceStep]
  split_ifs
  · simp
  · exact le_rfl

private theorem length_reduceEq_le (pivots : List PivotEq) (row : List Bool) (rhs : Bool) :
    (reduceEq pivots row rhs).1.length ≤ row.length := by
  induction pivots generalizing row rhs with
  | nil => exact le_rfl
  | cons p tl ih =>
    exact (ih _ _).trans (length_reduceStep_le (row, rhs) p)

private theorem length_encPivotEq (p : PivotEq) :
    (encPivotEq p).length = 2 * p.col + 2 * p.row.length + 3 := by
  enc_len [encPivotEq_apply]

private theorem length_encRrefState (st : RrefState) :
    (encRrefState st).length = 2 * (encList encPivotEq st.pivots).length + 2 := by
  enc_len [encRrefState_apply]

private theorem firstTrueIdx_lt_of_some {row : List Bool} {c : ℕ}
    (h : firstTrueIdx row = some c) : c < row.length := by
  dsimp only [firstTrueIdx] at h
  split_ifs at h with hlt
  · injection h with hc
    omega

private theorem foldl_insertEq_bounds {B : ℕ} (xs : List (List Bool × Bool)) (st : RrefState)
    (hxs : ∀ eq ∈ xs, eq.1.length ≤ B)
    (hst : ∀ p ∈ st.pivots, p.col ≤ B ∧ p.row.length ≤ B) :
    (xs.foldl insertEq st).pivots.length ≤ st.pivots.length + xs.length ∧
      ∀ p ∈ (xs.foldl insertEq st).pivots, p.col ≤ B ∧ p.row.length ≤ B := by
  induction xs generalizing st with
  | nil => exact ⟨by simp, hst⟩
  | cons eq tl ih =>
    have hred : (reduceEq st.pivots eq.1 eq.2).1.length ≤ B :=
      (length_reduceEq_le st.pivots eq.1 eq.2).trans (hxs eq List.mem_cons_self)
    have hstep : (insertEq st eq).pivots.length ≤ st.pivots.length + 1 ∧
        ∀ p ∈ (insertEq st eq).pivots, p.col ≤ B ∧ p.row.length ≤ B := by
      dsimp only [insertEq]
      cases hf : firstTrueIdx (reduceEq st.pivots eq.1 eq.2).1 with
      | none => split_ifs <;> exact ⟨Nat.le_succ _, hst⟩
      | some c =>
        refine ⟨by simp, fun p hp => ?_⟩
        rcases List.mem_cons.mp hp with rfl | hp
        · exact ⟨(firstTrueIdx_lt_of_some hf).le.trans hred, hred⟩
        · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
          obtain ⟨hqc, hqr⟩ := hst q hq
          dsimp only [elimCol]
          split_ifs <;> exact ⟨hqc, by simp [hqr]⟩
    obtain ⟨hl2, hb2⟩ := ih (insertEq st eq)
      (fun e he => hxs e (List.mem_cons_of_mem _ he)) hstep.2
    refine ⟨?_, hb2⟩
    simp only [List.foldl_cons, List.length_cons]
    omega

/-! ### RREF polynomial-time certificates -/

@[local fun_prop] private theorem computable_reduceStep :
    ComputableInPolyTime (fun p : (List Bool × Bool) × PivotEq => reduceStep p.1 p.2)
      (encProd (encProd encBits encBool) encPivotEq) (encProd encBits encBool) := by
  realize_ppt [reduceStep]

@[local fun_prop] private theorem computable_reduceEq :
    ComputableInPolyTime
      (fun p : List PivotEq × (List Bool × Bool) => reduceEq p.1 p.2.1 p.2.2)
      (encProd (encList encPivotEq) (encProd encBits encBool)) (encProd encBits encBool) :=
  ComputableInPolyTime.foldl_inv (encA := encPivotEq) (encB := encProd encBits encBool)
    (list := Prod.fst) (init := Prod.snd) (step := reduceStep)
    (by realize_ppt) (by realize_ppt) computable_reduceStep
    (fun p acc => acc.1.length ≤ p.2.1.length) (fun _ => le_rfl)
    (fun _ acc q _ h => (length_reduceStep_le acc q).trans h)
    (size := fun p => 2 * p.2.1.length + 2)
    (by
      have hlen : PolyBounded
          (fun p : List PivotEq × (List Bool × Bool) =>
            (encProd (encList encPivotEq) (encProd encBits encBool) p).length) (·.2.1.length) :=
        PolyBounded.self.mono fun p => by enc_len
      growth_poly [hlen])
    fun _ acc h => by enc_len

@[local fun_prop] private theorem computable_elimCol :
    ComputableInPolyTime
      (fun p : ((ℕ × List Bool × Bool) × PivotEq) => elimCol p.1.1 p.1.2.1 p.1.2.2 p.2)
      (encProd (encProd encUnary (encProd encBits encBool)) encPivotEq) encPivotEq := by
  realize_ppt [elimCol]

@[local fun_prop] private theorem computable_firstTrueIdx :
    ComputableInPolyTime firstTrueIdx encBits (encSilentOption encUnary) := by
  have hf : ComputableInPolyTime (fun row : List Bool => row.findIdx id) encBits encUnary :=
    ComputableInPolyTime.findIdxWithInput ComputableInPolyTime.bitsToList (by realize_ppt)
  realize_ppt [firstTrueIdx]

@[local fun_prop] private theorem computable_insertEq :
    ComputableInPolyTime (fun p : RrefState × (List Bool × Bool) => insertEq p.1 p.2)
      (encProd encRrefState (encProd encBits encBool)) encRrefState := by
  let encIn := encProd encRrefState (encProd encBits encBool)
  have hred : ComputableInPolyTime
      (fun p : RrefState × (List Bool × Bool) => reduceEq p.1.pivots p.2.1 p.2.2)
      encIn (encProd encBits encBool) := by
    realize_ppt [encIn]
  have hsome : ComputableInPolyTime
      (fun q : ((RrefState × (List Bool × Bool)) × (List Bool × Bool)) × ℕ =>
        RrefState.mk
          (⟨q.2, q.1.2.1, q.1.2.2⟩ :: q.1.1.1.pivots.map (elimCol q.2 q.1.2.1 q.1.2.2))
          q.1.1.1.consistent)
      (encProd (encProd encIn (encProd encBits encBool)) encUnary) encRrefState := by
    have hmap : ComputableInPolyTime
        (fun q : ((RrefState × (List Bool × Bool)) × (List Bool × Bool)) × ℕ =>
          q.1.1.1.pivots.map (elimCol q.2 q.1.2.1 q.1.2.2))
        (encProd (encProd encIn (encProd encBits encBool)) encUnary) (encList encPivotEq) :=
      ComputableInPolyTime.mapWithInput
        (encIn := encProd (encProd encIn (encProd encBits encBool)) encUnary)
        (encA := encPivotEq) (encB := encPivotEq) (list := fun q => q.1.1.1.pivots)
        (f := fun q p => elimCol q.2 q.1.2.1 q.1.2.2 p)
        (by realize_ppt [encIn]) (by realize_ppt [encIn])
    realize_ppt [encIn]
  have hbody := ComputableInPolyTime.optionElimWithInput
    (body := fun (z : (RrefState × (List Bool × Bool)) × (List Bool × Bool)) (c : ℕ) =>
      RrefState.mk
        (⟨c, z.2.1, z.2.2⟩ :: z.1.1.pivots.map (elimCol c z.2.1 z.2.2))
        z.1.1.consistent)
    (computable_firstTrueIdx.comp (by realize_ppt [encIn] : ComputableInPolyTime
      (fun z : (RrefState × (List Bool × Bool)) × (List Bool × Bool) => z.2.1)
      (encProd encIn (encProd encBits encBool)) encBits))
    (by realize_ppt [encIn] : ComputableInPolyTime
      (fun z : (RrefState × (List Bool × Bool)) × (List Bool × Bool) =>
        if z.2.2 then { z.1.1 with consistent := false } else z.1.1)
      (encProd encIn (encProd encBits encBool)) encRrefState)
    hsome
  exact (hbody.comp (ComputableInPolyTime.id'.prod hred)).of_enc_eq fun ⟨st, eq⟩ => by
    dsimp only [Function.comp_apply, insertEq]
    cases firstTrueIdx (reduceEq st.pivots eq.1 eq.2).1 <;> rfl

/-- `rref` is computable in polynomial time over arbitrary lists of augmented 𝔽₂ equations. -/
@[fun_prop] theorem computable_rref :
    ComputableInPolyTime rref encGF2AffineEqs encRrefState := by
  let B (eqs : List (List Bool × Bool)) : ℕ := (encGF2AffineEqs eqs).length
  refine ComputableInPolyTime.foldl' (encA := encProd encBits encBool) (encB := encRrefState)
    (list := id) (init := fun _ => ({} : RrefState)) (step := insertEq)
    ComputableInPolyTime.id' (ComputableInPolyTime.const ({} : RrefState)) computable_insertEq
    (B := fun eqs => 2 * (B eqs * (8 * B eqs + 7)) + 2)
    (by
      dsimp only [B]
      growth_poly) fun eqs i hi => ?_
  have hmem : ∀ eq ∈ eqs.take i, eq.1.length ≤ B eqs := fun eq heq => by
    have h1 : (encProd encBits encBool eq).length ≤ B eqs :=
      (List.single_le_sum (fun _ _ => Nat.zero_le _) _
        (List.mem_map.mpr ⟨eq, List.mem_of_mem_take heq, rfl⟩)).trans
        (sum_length_le_length_encList _ _)
    have h2 : eq.1.length ≤ (encProd encBits encBool eq).length := by enc_len
    exact h2.trans h1
  obtain ⟨hplen, hpbd⟩ := foldl_insertEq_bounds (eqs.take i) {} hmem (fun _ h => nomatch h)
  simp only [List.length_nil, zero_add] at hplen
  have htake : (eqs.take i).length ≤ B eqs :=
    ((List.length_take_le' i eqs).trans (length_le_length_encList (encProd encBits encBool) eqs))
  have hlist : (encList encPivotEq ((eqs.take i).foldl insertEq {}).pivots).length ≤
      B eqs * (8 * B eqs + 7) := by
    have h := length_encList_le_mul encPivotEq (b := 4 * B eqs + 3) (hplen.trans htake)
      fun p hp => by
        obtain ⟨hcol, hrow⟩ := hpbd p hp
        rw [length_encPivotEq]
        omega
    have hmul : 2 * (4 * B eqs + 3) + 1 = 8 * B eqs + 7 := by omega
    rwa [hmul] at h
  dsimp only [id]
  rw [length_encRrefState]
  omega

/-! ### `StringOT` branch matrix, surjectivity test, and completion certificates -/

@[local fun_prop] private theorem computable_branchMatBit {α : Type} {ea : α ↪ List Bool}
    {b : α → Bool} {l M j i : α → ℕ} {seed : α → List Bool}
    (hb : ComputableInPolyTime b ea encBool)
    (hl : ComputableInPolyTime l ea encUnary)
    (hM : ComputableInPolyTime M ea encUnary)
    (hseed : ComputableInPolyTime seed ea encBits)
    (hj : ComputableInPolyTime j ea encUnary)
    (hi : ComputableInPolyTime i ea encUnary) :
    ComputableInPolyTime (fun a => branchMatBit (b a) (l a) (M a) (seed a) (j a) (i a))
      ea encBool := by
  realize_ppt [branchMatBit]

@[local fun_prop] private theorem computable_branchMaskedRow {α : Type} {ea : α ↪ List Bool}
    {b : α → Bool} {l M j : α → ℕ} {seed : α → List Bool} {rev : α → List (ℕ × Bool)}
    (hb : ComputableInPolyTime b ea encBool)
    (hl : ComputableInPolyTime l ea encUnary)
    (hM : ComputableInPolyTime M ea encUnary)
    (hseed : ComputableInPolyTime seed ea encBits)
    (hrev : ComputableInPolyTime rev ea encRevList)
    (hj : ComputableInPolyTime j ea encUnary) :
    ComputableInPolyTime (fun a => branchMaskedRow (b a) (l a) (M a) (seed a) (rev a) (j a))
      ea encBits := by
  refine ComputableInPolyTime.mapToBitsWithInput
    (ComputableInPolyTime.range.comp (by realize_ppt)) ?_
  realize_ppt

/-- `branchEqs` is computable in polynomial time. -/
@[fun_prop] theorem computable_branchEqs {α : Type} {ea : α ↪ List Bool}
    {b : α → Bool} {l M : α → ℕ} {seed ct msg : α → List Bool} {rev : α → List (ℕ × Bool)}
    (hb : ComputableInPolyTime b ea encBool)
    (hl : ComputableInPolyTime l ea encUnary)
    (hM : ComputableInPolyTime M ea encUnary)
    (hseed : ComputableInPolyTime seed ea encBits)
    (hct : ComputableInPolyTime ct ea encBits)
    (hmsg : ComputableInPolyTime msg ea encBits)
    (hrev : ComputableInPolyTime rev ea encRevList) :
    ComputableInPolyTime
      (fun a => branchEqs (b a) (l a) (M a) (seed a) (ct a) (msg a) (rev a))
      ea encGF2AffineEqs := by
  have hvalS : ComputableInPolyTime
      (fun a => (List.range (2 * l a + M a)).map fun i => ((rev a).lookup i).getD false)
      ea encBits :=
    ComputableInPolyTime.mapToBitsWithInput
      (ComputableInPolyTime.range.comp (by realize_ppt)) (by realize_ppt)
  have hfull : ComputableInPolyTime
      (fun p : α × ℕ => (List.range (2 * l p.1 + M p.1)).map fun i =>
        branchMatBit (b p.1) (l p.1) (M p.1) (seed p.1) p.2 i)
      (encProd ea encUnary) encBits :=
    ComputableInPolyTime.mapToBitsWithInput
      (ComputableInPolyTime.range.comp (by realize_ppt)) (by realize_ppt)
  refine ComputableInPolyTime.mapWithInput
    (ComputableInPolyTime.range.comp hl) ?_
  realize_ppt

/-- `isSurjWord` is computable in polynomial time. -/
@[fun_prop] theorem computable_isSurjWord {α : Type} {ea : α ↪ List Bool}
    {b : α → Bool} {l M : α → ℕ} {seed : α → List Bool} {rev : α → List (ℕ × Bool)}
    (hb : ComputableInPolyTime b ea encBool)
    (hl : ComputableInPolyTime l ea encUnary)
    (hM : ComputableInPolyTime M ea encUnary)
    (hseed : ComputableInPolyTime seed ea encBits)
    (hrev : ComputableInPolyTime rev ea encRevList) :
    ComputableInPolyTime (fun a => isSurjWord (b a) (l a) (M a) (seed a) (rev a))
      ea encBool := by
  have heqs : ComputableInPolyTime
      (fun a => (List.range (l a)).map fun j =>
        (branchMaskedRow (b a) (l a) (M a) (seed a) (rev a) j, false))
      ea encGF2AffineEqs :=
    ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hl) (by realize_ppt)
  have hlen : ComputableInPolyTime
      (fun a => (rref ((List.range (l a)).map fun j =>
        (branchMaskedRow (b a) (l a) (M a) (seed a) (rev a) j, false))).pivots.length)
      ea encUnary :=
    (ComputableInPolyTime.length_list encPivotEq).comp
      (encRrefState_pivots_polyTime (computable_rref.comp heqs))
  realize_ppt [isSurjWord]

/-- `completeAff` is computable in polynomial time. -/
@[fun_prop] theorem computable_completeAff {α : Type} {ea : α ↪ List Bool}
    {N : α → ℕ} {rev : α → List (ℕ × Bool)} {u : α → List Bool}
    (hN : ComputableInPolyTime N ea encUnary)
    (hrev : ComputableInPolyTime rev ea encRevList)
    (hu : ComputableInPolyTime u ea encBits) :
    ComputableInPolyTime (fun a => completeAff (N a) (rev a) (u a)) ea encBits :=
  ComputableInPolyTime.mapToBitsWithInput (ComputableInPolyTime.range.comp hN) (by realize_ppt)

/-- `completeFib` is computable in polynomial time. -/
@[fun_prop] theorem computable_completeFib {α : Type} {ea : α ↪ List Bool}
    {N : α → ℕ} {rev : α → List (ℕ × Bool)} {pivots : α → List PivotEq} {u : α → List Bool}
    (hN : ComputableInPolyTime N ea encUnary)
    (hrev : ComputableInPolyTime rev ea encRevList)
    (hpivots : ComputableInPolyTime pivots ea (encList encPivotEq))
    (hu : ComputableInPolyTime u ea encBits) :
    ComputableInPolyTime (fun a => completeFib (N a) (rev a) (pivots a) (u a)) ea encBits := by
  have hfind : ComputableInPolyTime
      (fun q : α × ℕ => (pivots q.1).find? fun p => p.col == q.2)
      (encProd ea encUnary) (encSilentOption encPivotEq) :=
    ComputableInPolyTime.findWithInput (hpivots.comp (.fst _ _)) (by realize_ppt)
  have hnone : ComputableInPolyTime
      (fun q : α × ℕ =>
        Option.elim ((pivots q.1).find? fun p => p.col == q.2)
          ((u q.1).getD q.2 false)
          fun p => p.rhs ^^ Cslib.BitString.listDot p.row (u q.1) ^^ (u q.1).getD q.2 false)
      (encProd ea encUnary) encBool :=
    ComputableInPolyTime.optionElimWithInput hfind (by realize_ppt) (by realize_ppt)
  have hcell : ComputableInPolyTime
      (fun q : α × ℕ =>
        Option.elim ((rev q.1).lookup q.2)
          (Option.elim ((pivots q.1).find? fun p => p.col == q.2)
            ((u q.1).getD q.2 false)
            fun p => p.rhs ^^ Cslib.BitString.listDot p.row (u q.1) ^^ (u q.1).getD q.2 false)
          fun b => b)
      (encProd ea encUnary) encBool :=
    ComputableInPolyTime.optionElimWithInput (by realize_ppt) hnone
      (ComputableInPolyTime.snd _ _)
  refine (ComputableInPolyTime.mapToBitsWithInput
    (f := fun a i =>
      Option.elim ((rev a).lookup i)
        (Option.elim ((pivots a).find? fun p => p.col == i)
          ((u a).getD i false)
          fun p => p.rhs ^^ Cslib.BitString.listDot p.row (u a) ^^ (u a).getD i false)
        fun b => b)
    (ComputableInPolyTime.range.comp hN) hcell).of_enc_eq fun a => ?_
  congr 1
  refine List.map_congr_left fun i _ => ?_
  cases (rev a).lookup i with
  | some _ => rfl
  | none =>
    cases (pivots a).find? fun p => p.col == i <;> rfl

end Cslib.Crypto.Protocols.UC.StringOTSimWord.Internal

end
