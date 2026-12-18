/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.StreamFold
public import CslibFrontier.Init
import Cslib.Computability.Machines.Turing.MultiTape.Combinators.AlmostConstant
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.StreamFold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.NativeCompiler.StreamFold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.Tidy.Basic
import CslibFrontier.Tactic.EncLen
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Single-pass streaming fold, list fold, and stream-run utilities

Wraps `ComputableTidilyInTimeAndSpace.streamFold_pair_sum` into a `ComputableInOWithOutput`
certificate for
folding a polynomial-time transition `next : σ × α → σ` over a framed pair `(init, elems)` and
applying a polynomial-time finalizer `finish : σ → ω` to the final state without copying `elems`,
in time `O((|elems| + 1) * (lMax + 1) ^ D)` and space `O((lMax + 1) ^ D)`. Also provides
streaming summation `streamSum` over framed binary naturals, `streamRun`, `streamRun_streamEmit`,
`streamState_inv_exact`, the generic `ComputableInOWithOutput.listFoldl` specialization, symmetric
weakening
`ComputableInOWithOutput.weaken_same`, linear-time bit-to-nat list conversion
`ComputableInOWithOutput.bitsToNats`, and
polynomial scaling helper `pow_scale_le_of_pos`.

## Main results

* `Turing.MultiTapeTM.ComputableInOWithOutput.streamFold_pair_final`: single-pass
  `ComputableInOWithOutput` streaming
  `foldl` returning `finish (p.2.foldl (fun s a => next (s, a)) p.1)`.
* `Turing.MultiTapeTM.ComputableInOWithOutput.streamSum`: single-pass `ComputableInOWithOutput`
  streaming `List.sum`
  over framed binary naturals.
* `Turing.MultiTapeTM.ComputableInOWithOutput.listFoldl`: single-pass `ComputableInOWithOutput`
  `List.foldl` with
  prefix state-size and element-size accounting.
* `Turing.MultiTapeTM.ComputableInOWithOutput.weaken_same`: symmetric time/space weakening.
* `Turing.MultiTapeTM.ComputableInOWithOutput.bitsToNats`: linear-time `List.map Bool.toNat`.
* `Turing.MultiTapeTM.streamRun`, `.streamRun_streamEmit`, `.streamState_inv_exact`: functional
  list-emitting stream runner and exact-step invariant induction over `streamState`.
* `Turing.MultiTapeTM.pow_scale_le_of_pos`: polynomial-power scaling helper.
-/

public section

namespace Turing.MultiTapeTM.ComputableInOWithOutput

open Encodings Internal.NativeCompiler

/-- Single-pass linear-in-length `ComputableInOWithOutput` streaming `foldl` returning `finish` of
the final
state, with polynomial-time `next` and `finish` and uniform element/state size bound `lMax`. -/
theorem streamFold_pair_final {α σ ω : Type}
    {encA : α ↪ List Bool} {encS : σ ↪ List Bool} {encOut : ω ↪ List Bool}
    {next : σ × α → σ} {finish : σ → ω}
    (hnext : ComputableInPolyTime next (encProd encS encA) encS)
    (hfinish : ComputableInPolyTime finish encS encOut)
    {lMax : σ × List α → ℕ}
    (hS : ∀ p j, j ≤ p.2.length → (encS (streamState p.1 next p.2 j)).length ≤ lMax p)
    (hA : ∀ p j (hj : j < p.2.length), (encA p.2[j]).length ≤ lMax p) :
    ∃ D : ℕ,
      ComputableInOWithOutput
      (fun p : σ × List α => finish (p.2.foldl (fun s a => next (s, a)) p.1))
      (encProd encS (encList encA)) encOut
      (fun p => (p.2.length + 1) * (lMax p + 1) ^ D)
      (fun p => (lMax p + 1) ^ D) := by
  obtain ⟨cn, dn, _, _, _, tmn, htn⟩ := Internal.NormalForm.polyTime hnext
  obtain ⟨cf, df, _, _, _, tmf, htf⟩ := Internal.NormalForm.polyTime hfinish
  obtain ⟨ce, he⟩ := computableInTimeAndSpace_of_const
    (encIn := encProd encS encA) (encOut := encUnit) ()
  let d := max dn df + 1
  let K := 3 ^ d * (cn + 2 * ce + 1) + 6
  have hstep_pow (p : σ × List α) (j : ℕ) (hj : j < p.2.length) :
      cn * ((encProd encS encA (streamState p.1 next p.2 j, p.2[j])).length + 1) ^ dn ≤
        cn * (3 ^ d * (lMax p + 1) ^ d) := by
    have hs0 := hS p j hj.le
    have ha := hA p j hj
    have hlen_p : (encProd encS encA (streamState p.1 next p.2 j, p.2[j])).length + 1 ≤
        3 * (lMax p + 1) := by enc_len
    exact Nat.mul_le_mul_left _
      ((Nat.pow_le_pow_left hlen_p dn).trans
        ((Nat.pow_le_pow_right (by omega) (by omega)).trans_eq (Nat.mul_pow _ _ _)))
  obtain ⟨c, hc⟩ := ComputableInTimeAndSpace.streamFold_pair_sum
    (g := fun p : σ × List α => finish (p.2.foldl (fun s a => next (s, a)) p.1))
    (encIn := encProd encS (encList encA)) (encOut := encOut) (encE := encUnit) (encF := encOut)
    frameValueReader
    (fun a => delimit (encA a)) (fun a => delimit_ne_nil (encA a))
    (fun a rest => read_frameValueReader (encA a) rest)
    Prod.fst Prod.snd (fun p => by rw [encProd_apply]; rfl)
    (ComputableTidilyInTimeAndSpace.computableInTimeAndSpace ⟨_, _, inferInstance, tmn, htn⟩)
    he
    (ComputableTidilyInTimeAndSpace.computableInTimeAndSpace ⟨_, _, inferInstance, tmf, htf⟩)
    (fun p => by
      simp only [encUnit_apply, streamEmit_const_nil, List.nil_append, streamState,
        List.take_length])
    (roundCost := fun p _ => K * (lMax p + 1) ^ d)
    (sMax := fun p => K * (lMax p + 1) ^ d)
    (lMax := lMax)
    (fun p j hj => by
      have h1 := hstep_pow p j hj
      have hl1 : lMax p + 1 ≤ (lMax p + 1) ^ d := Nat.le_self_pow (by omega) _
      have hpow1 : 1 ≤ (lMax p + 1) ^ d := Nat.one_le_pow _ _ (Nat.succ_pos _)
      have h3ge : 3 ≤ 3 ^ d := Nat.le_self_pow (by omega) 3
      have h3mul : 3 * (lMax p + 1) ^ d ≤ 3 ^ d * (lMax p + 1) ^ d :=
        Nat.mul_le_mul_right _ h3ge
      have hce_le : 2 * ce ≤ 3 ^ d * (2 * ce) * (lMax p + 1) ^ d := by
        calc 2 * ce = 1 * (2 * ce) * 1 := by ring
          _ ≤ 3 ^ d * (2 * ce) * (lMax p + 1) ^ d :=
            Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) hpow1
      have h6_le : 6 ≤ 6 * (lMax p + 1) ^ d := Nat.le_mul_of_pos_right 6 hpow1
      dsimp only [K]
      linarith [hS p j hj.le, hS p (j + 1) hj, hA p j hj, h1, hl1, h3mul, hce_le, h6_le])
    (fun p j hj => by
      have h1 := hstep_pow p j hj
      calc cn * ((encProd encS encA (streamState p.1 next p.2 j, p.2[j])).length + 1) ^ dn + 0
          ≤ cn * (3 ^ d * (lMax p + 1) ^ d) := by simpa only [Nat.add_zero] using h1
        _ = (3 ^ d * cn) * (lMax p + 1) ^ d := by ring
        _ ≤ K * (lMax p + 1) ^ d := by
            refine Nat.mul_le_mul_right _ ?_
            dsimp only [K]
            have : 3 ^ d * cn ≤ 3 ^ d * (cn + 2 * ce + 1) := Nat.mul_le_mul_left _ (by omega)
            omega)
    hS hA
  obtain ⟨cfo, dfo, hcfo⟩ := hfinish.polyBounded_length.exists_le
  set D := max d dfo + 1
  have hEncIn (p : σ × List α) :
      (encProd encS (encList encA) p).length ≤ 3 * (p.2.length + 1) * (lMax p + 1) := by
    have hL : (encList encA p.2).length ≤ p.2.length * (2 * lMax p + 1) := by
      have hmem : ∀ a ∈ p.2, (encA a).length ≤ lMax p := by
        intro a ha
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ha
        exact hA p j hj
      exact length_encList_le encA p.2 hmem
    have hS0 : (encS p.1).length ≤ lMax p := hS p 0 (Nat.zero_le _)
    simp only [length_encProd]
    nlinarith
  have hfin_pow (p : σ × List α) :
      ((encS (streamState p.1 next p.2 p.2.length)).length + 1) ^ df ≤ (lMax p + 1) ^ D :=
    (Nat.pow_le_pow_left (Nat.add_le_add_right (hS p p.2.length le_rfl) 1) df).trans
      (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega))
  have hfin_out (p : σ × List α) :
      (encOut (finish (p.2.foldl (fun s a => next (s, a)) p.1))).length ≤
        cfo * (lMax p + 1) ^ D := by
    have hs := hS p p.2.length le_rfl
    simp only [streamState, List.take_length] at hs
    exact (hcfo _).trans (Nat.mul_le_mul_left cfo
      ((Nat.pow_le_pow_left (Nat.add_le_add_right hs 1) dfo).trans
        (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega))))
  refine ⟨D, ComputableInOWithOutput.of_bounds hc
    (c * (cf + K + 6) + cfo + 1) (fun p => ?_) (fun p => ?_) (fun p => ?_)⟩
  · simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
    have h1 : lMax p + 1 ≤ (lMax p + 1) ^ D := Nat.le_self_pow (by omega) _
    have h2 : (lMax p + 1) ^ d ≤ (lMax p + 1) ^ D :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)
    have h3 := hfin_pow p
    have h4 : cf * ((encS (streamState p.1 next p.2 p.2.length)).length + 1) ^ df ≤
        cf * ((p.2.length + 1) * (lMax p + 1) ^ D) :=
      (Nat.mul_le_mul_left cf h3).trans
        (Nat.mul_le_mul_left cf (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
    have h5 : (encProd encS (encList encA) p).length ≤
        3 * ((p.2.length + 1) * (lMax p + 1) ^ D) := by
      calc (encProd encS (encList encA) p).length
          ≤ 3 * (p.2.length + 1) * (lMax p + 1) := hEncIn p
        _ = 3 * ((p.2.length + 1) * (lMax p + 1)) := by ring
        _ ≤ 3 * ((p.2.length + 1) * (lMax p + 1) ^ D) :=
            Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left _ h1)
    have h6 : p.2.length * (K * (lMax p + 1) ^ d) ≤ K * ((p.2.length + 1) * (lMax p + 1) ^ D) := by
      calc p.2.length * (K * (lMax p + 1) ^ d)
          = K * (p.2.length * (lMax p + 1) ^ d) := by ring
        _ ≤ K * ((p.2.length + 1) * (lMax p + 1) ^ D) :=
            Nat.mul_le_mul_left K (Nat.mul_le_mul (Nat.le_succ _) h2)
    have h7 : lMax p + 1 ≤ (p.2.length + 1) * (lMax p + 1) ^ D :=
      h1.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    have h8 :
        cf * ((encS (streamState p.1 next p.2 p.2.length)).length + 1) ^ df +
          (encProd encS (encList encA) p).length + p.2.length * (K * (lMax p + 1) ^ d) +
          lMax p + 1 ≤ (cf + K + 6) * ((p.2.length + 1) * (lMax p + 1) ^ D + 1) := by
      nlinarith
    calc c * _ ≤ c * ((cf + K + 6) * ((p.2.length + 1) * (lMax p + 1) ^ D + 1)) :=
          Nat.mul_le_mul_left c h8
      _ = (c * (cf + K + 6)) * ((p.2.length + 1) * (lMax p + 1) ^ D + 1) := by ring
      _ ≤ (c * (cf + K + 6) + cfo + 1) * ((p.2.length + 1) * (lMax p + 1) ^ D + 1) :=
          Nat.mul_le_mul_right _ (by omega)
  · have h1 : lMax p + 1 ≤ (lMax p + 1) ^ D := Nat.le_self_pow (by omega) _
    have h2 : (lMax p + 1) ^ d ≤ (lMax p + 1) ^ D :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)
    have h3 := hfin_pow p
    have h8 : cf * ((encS (streamState p.1 next p.2 p.2.length)).length + 1) ^ df +
        K * (lMax p + 1) ^ d + lMax p + 1 ≤ (cf + K + 6) * ((lMax p + 1) ^ D + 1) := by
      nlinarith
    calc c * _ ≤ c * ((cf + K + 6) * ((lMax p + 1) ^ D + 1)) := Nat.mul_le_mul_left c h8
      _ = (c * (cf + K + 6)) * ((lMax p + 1) ^ D + 1) := by ring
      _ ≤ (c * (cf + K + 6) + cfo + 1) * ((lMax p + 1) ^ D + 1) :=
          Nat.mul_le_mul_right _ (by omega)
  · exact (hfin_out p).trans (Nat.mul_le_mul (by omega) (Nat.le_succ _))

private theorem foldl_add_eq (xs : List ℕ) (a : ℕ) : xs.foldl (· + ·) a = a + xs.sum := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih => simp only [List.foldl_cons, List.sum_cons, ih]; omega

/-- Single-pass streaming `List.sum` over framed binary naturals, in time
`O(|encList encNat L| + (|L| + 1) * (|L|.size + maxElemLen + 1) ^ D)` and space
`O(|encList encNat L| + (|L|.size + maxElemLen + 1) ^ D)`. -/
theorem streamSum :
    ∃ D : ℕ, ComputableInOWithOutput List.sum (encList encNat) encNat
      (fun L => (encList encNat L).length +
        (L.length + 1) * (L.length.size + listMax (fun x => (encNat x).length) L + 1) ^ D)
      (fun L => (encList encNat L).length +
        (L.length.size + listMax (fun x => (encNat x).length) L + 1) ^ D) := by
  let lMax : ℕ × List ℕ → ℕ := fun p =>
    (encNat p.1).length + p.2.length.size + listMax (fun x => (encNat x).length) p.2
  have hS : ∀ p : ℕ × List ℕ, ∀ j ≤ p.2.length,
      (encNat (streamState p.1 (fun q => q.1 + q.2) p.2 j)).length ≤ lMax p + 1 := by
    intro p j _
    have hval : streamState p.1 (fun q => q.1 + q.2) p.2 j = p.1 + (p.2.take j).sum :=
      foldl_add_eq (p.2.take j) p.1
    have htake : (p.2.take j).sum ≤ p.2.sum := by
      conv_rhs => rw [← List.take_append_drop j p.2, List.sum_append]
      exact Nat.le_add_right _ _
    have hsum_sz : p.2.sum.size ≤ listMax (fun x => (encNat x).length) p.2 + p.2.length.size :=
      Nat.size_sum_le fun x hx => by
        have h := le_listMax (f := fun x => (encNat x).length) hx
        rwa [encNat_apply, Nat.size_eq_bits_len] at h
    rw [hval, encNat_apply, Nat.size_eq_bits_len]
    have h1 := (Nat.size_add_le p.1 (p.2.take j).sum).trans
      (Nat.add_le_add_right (Nat.add_le_add_left (Nat.size_le_size htake) _) 1)
    have hp1 : p.1.size = (encNat p.1).length := by rw [encNat_apply, Nat.size_eq_bits_len]
    dsimp only [lMax]; omega
  obtain ⟨D, hfold⟩ := streamFold_pair_final
    (next := fun q : ℕ × ℕ => q.1 + q.2) (finish := id)
    ComputableInPolyTime.binary_add ComputableInPolyTime.id' (lMax := fun p => lMax p + 1) hS
    fun p j hj => by
      have := le_listMax (f := fun x => (encNat x).length) (List.getElem_mem hj)
      dsimp only [lMax]; omega
  have hcomp :=
    (hfold.comp ((ComputableInOWithOutput.constZero (0 : ℕ)).prod ComputableInOWithOutput.id'))
    |>.of_enc_eq fun L => congrArg encNat (by simpa using (foldl_add_eq L 0).symm)
  have hpow (L : List ℕ) : (lMax (0, L) + 1 + 1) ^ D ≤
      2 ^ D * (L.length.size + listMax (fun x => (encNat x).length) L + 1) ^ D := by
    have h0 : (encNat 0).length = 0 := by simp [encNat_apply]
    have hle : lMax (0, L) + 1 + 1 ≤
        2 * (L.length.size + listMax (fun x => (encNat x).length) L + 1) := by
      dsimp only [lMax]; rw [h0]; omega
    exact (Nat.pow_le_pow_left hle D).trans_eq (Nat.mul_pow _ _ _)
  refine ⟨D, hcomp.weaken ?_ ?_⟩
  · refine BigOLe.add ⟨2, fun L => by dsimp only; omega⟩
      ⟨2 ^ D, fun L => (Nat.mul_le_mul_left _ (hpow L)).trans <| by
        rw [← Nat.mul_assoc, Nat.mul_comm (L.length + 1), Nat.mul_assoc]
        exact Nat.mul_le_mul_left _ ((Nat.le_add_left _ _).trans (Nat.le_succ _))⟩
  · refine BigOLe.add ⟨1, fun L => by dsimp only; omega⟩
      ⟨2 ^ D, fun L => (hpow L).trans
        (Nat.mul_le_mul_left _ ((Nat.le_add_left _ _).trans (Nat.le_succ _)))⟩

/-- Symmetric time/space weakening for `ComputableInOWithOutput`. -/
theorem weaken_same {α β : Type*} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {f : α → β} {T T' : α → ℕ} (h : ComputableInOWithOutput f encA encB T T) (c : ℕ)
    (hb : ∀ a, T a ≤ c * (T' a + 1)) : ComputableInOWithOutput f encA encB T' T' :=
  h.weaken ⟨c, hb⟩ ⟨c, hb⟩

/-- Generic single-pass `List.foldl` in `ComputableInOWithOutput` with prefix state-size and
element-size
accounting, derived directly from `streamFold_pair_final`. -/
theorem listFoldl {α σ : Type} {encA : α ↪ List Bool} {encS : σ ↪ List Bool}
    (step : σ × α → σ) (hstep : ComputableInPolyTime step (encProd encS encA) encS) :
    ∃ d : ℕ, ComputableInOWithOutput
      (fun q : σ × List α => q.2.foldl (fun s a => step (s, a)) q.1)
      (encProd encS (encList encA)) encS
      (fun q => (encProd encS (encList encA) q).length +
        (q.2.length + 1) *
          (listMax (fun j => (encS ((q.2.take j).foldl (fun s a => step (s, a)) q.1)).length)
            (List.range (q.2.length + 1)) +
           listMax (fun a => (encA a).length) q.2 + 1) ^ d)
      (fun q => (encProd encS (encList encA) q).length +
        (q.2.length + 1) *
          (listMax (fun j => (encS ((q.2.take j).foldl (fun s a => step (s, a)) q.1)).length)
            (List.range (q.2.length + 1)) +
           listMax (fun a => (encA a).length) q.2 + 1) ^ d) := by
  obtain ⟨D, hsf⟩ := streamFold_pair_final (encA := encA) (encS := encS) (encOut := encS)
    (lMax := fun q =>
      listMax (fun j => (encS (streamState q.1 step q.2 j)).length)
        (List.range (q.2.length + 1)) +
      listMax (fun a => (encA a).length) q.2)
    hstep ComputableInPolyTime.id'
    (fun q j hj => (le_listMax (f := fun k => (encS (streamState q.1 step q.2 k)).length)
      (List.mem_range.mpr (by omega : j < q.2.length + 1))).trans (Nat.le_add_right _ _))
    (fun q j hj => (le_listMax (f := fun a => (encA a).length)
      (List.getElem_mem hj)).trans (Nat.le_add_left _ _))
  refine ⟨D, hsf.mono 1 (fun q => ?_) (fun q => ?_)⟩
  · simp only [streamState, one_mul]
    exact (Nat.le_add_left _ _).trans (Nat.le_succ _)
  · simp only [streamState, one_mul]
    exact ((Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans (Nat.le_add_left _ _)).trans
      (Nat.le_succ _)

private def bitsDoubleTrueT : Transducer Bool Unit :=
  ⟨(), fun _ b => ((), if b then [true, true] else [false]), fun _ => [],
    fun _ b => by cases b <;> simp, fun _ => by simp⟩

private def closeTruePairsT : Transducer Bool Bool :=
  ⟨false, fun q b => if q then (false, if b then [true, false] else [false])
    else if b then (true, [true]) else (false, [false]), fun _ => [],
    fun q b => by cases q <;> cases b <;> simp, fun _ => by simp⟩

private theorem closeTruePairsT_bitsDoubleTrueT (bs : List Bool) :
    closeTruePairsT.run false (bitsDoubleTrueT.run () bs) = encList encNat (bs.map Bool.toNat) := by
  induction bs with
  | nil => rfl
  | cons b t ih =>
    cases b <;> simp only [bitsDoubleTrueT, Transducer.run_cons, Bool.false_eq_true,
      ↓reduceIte, List.cons_append, List.nil_append, closeTruePairsT, List.map_cons,
      encList_cons, Bool.toNat_false, Bool.toNat_true]
    · exact congrArg (false :: ·) ih
    · exact congrArg (fun rest => true :: true :: false :: rest) ih

/-- Converting `bs : List Bool` to `bs.map Bool.toNat` runs in linear `MultiTapeTM` time and
space (avoiding the quadratic cost of a naive fold). -/
theorem bitsToNats :
    ComputableInOWithOutput (fun bs : List Bool => bs.map Bool.toNat) encBits (encList encNat)
      (fun bs => bs.length) (fun bs => bs.length) :=
  (((ComputableInDegree.of_transducer closeTruePairsT (encIn := encBits) (encMid := encBits)
    fun _ => rfl).comp (ComputableInDegree.of_transducer bitsDoubleTrueT (encIn := encBits)
    (encMid := encBits) fun _ => rfl)).of_enc_eq (encOut := encList encNat)
    (g := fun bs : List Bool => bs.map Bool.toNat)
    fun bs => (closeTruePairsT_bitsDoubleTrueT bs).symm).inO_one

end Turing.MultiTapeTM.ComputableInOWithOutput

namespace Turing.MultiTapeTM

/-- Monotonicity bound `x ≤ c * y → x ^ d ≤ c ^ D * y ^ D` for `1 ≤ c, y` and `d ≤ D`. -/
theorem pow_scale_le_of_pos {c d D x y : ℕ} (hc : 1 ≤ c) (hy : 1 ≤ y) (hd : d ≤ D)
    (hxy : x ≤ c * y) : x ^ d ≤ c ^ D * y ^ D := by
  calc x ^ d ≤ (c * y) ^ d := Nat.pow_le_pow_left hxy d
    _ = c ^ d * y ^ d := Nat.mul_pow _ _ _
    _ ≤ c ^ D * y ^ D :=
        Nat.mul_le_mul (Nat.pow_le_pow_right hc hd) (Nat.pow_le_pow_right hy hd)

/-- Folded list-emitting stream runner. -/
@[expose] def streamRun {σ α β : Type*} (next : σ × α → σ) (emit : σ × α → List β) :
    σ → List α → List β
  | _, [] => []
  | st, o :: t => emit (st, o) ++ streamRun next emit (next (st, o)) t

/-- Encoded output of `streamRun` equals `streamEmit`. -/
theorem streamRun_streamEmit {σ α β : Type*} (encB : β ↪ List Bool)
    (next : σ × α → σ) (emit : σ × α → List β) (st : σ) (xs : List α) :
    encList encB (streamRun next emit st xs) =
      streamEmit next (fun q => encList encB (emit q)) st xs := by
  induction xs generalizing st with
  | nil => rfl
  | cons o t ih => rw [streamRun, streamEmit, encList_append, ih]

/-- Exact-step invariant induction over `streamState`. -/
theorem streamState_inv_exact {σ α : Type*} {P : σ → ℕ → Prop} {Q : α → Prop}
    {next : σ × α → σ} {s : σ} {xs : List α} (h0 : P s 0) (hQ : ∀ a ∈ xs, Q a)
    (hstep : ∀ t a k, P t k → Q a → P (next (t, a)) (k + 1)) (j : ℕ) :
    P (streamState s next xs j) (min j xs.length) := by
  have hrec : ∀ (l : List α) (t : σ) (k : ℕ), P t k → (∀ a ∈ l, Q a) →
      P (l.foldl (fun a b => next (a, b)) t) (k + l.length) := by
    intro l
    induction l with
    | nil => exact fun _ _ h _ => h
    | cons a t ih =>
      intro s k hs hl
      rw [List.foldl_cons, List.length_cons, show k + (t.length + 1) = k + 1 + t.length by omega]
      exact ih _ _ (hstep s a k hs (hl a (List.mem_cons_self ..)))
        fun x hx => hl x (List.mem_cons_of_mem _ hx)
  unfold streamState
  simpa only [List.length_take, Nat.zero_add] using
    hrec (xs.take j) s 0 h0 fun a ha => hQ a (List.mem_of_mem_take ha)

end Turing.MultiTapeTM
