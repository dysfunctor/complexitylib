/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Words
public import Mathlib.Data.Nat.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Unary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FramePrefix
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.StoredLoop
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Composition.SmallSpace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolySpace.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Foundations.Data.Nat.BinarySize
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.Space

/-!
# Streaming a list of values at successive indices

A logspace machine can stream the outputs of a binary-indexed computation when
its parameters fit on the work tape. The last two results bound the space needed
to supply a unary parameter from a binary input.

## Main results

* `ComputableInLogSpace.flatMap_range` emits word chunks indexed by a compact parameter and a
  binary counter.
* `ComputableInLogSpace.toUnary_of_polyBounded` expands a binary result of polynomial value on
  the write-only output tape.
* `ComputableInLogSpace.inSpace_of_unary` evaluates a logspace computation with a unary first
  parameter directly on its binary encoding in work space
  `O(n.size + (e x).length.log2 + (encOut (f (n, x))).length)`.
* `ComputableInLogSpace.binaryParameter` evaluates a predicate with a unary first parameter
  directly on its binary encoding in polynomial space.
-/

public section

namespace Turing.MultiTapeTM

open ComputableInSpaceWithOutput

private def countdown : QueryMachine ℕ where
  init := 0
  query _ := 0
  next p := p.1 - 1
  emit _ := [true]
  halted n := decide (n = 0)
  finish _ := []

private theorem countdown_run (w : List Bool) (n i : ℕ) :
    countdown.runFrom w n i = n - i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [QueryMachine.runFrom_succ, ih]
    simp only [QueryMachine.step, countdown, decide_eq_true_eq]
    split <;> omega

/-- Binary-to-unary conversion can emit its entire output with workspace linear in the
number of binary input digits. -/
theorem exists_computableInTimeAndSpace_natToUnary :
    ∃ t c, ComputableInTimeAndSpace id encNat encUnary t fun n => c * ((encNat n).length + 1) := by
  have : (fun n => (encNat n).length) ≼ fun n => (encNat n).length + 1 :=
    .of_le fun _ => Nat.le_succ _
  obtain ⟨t, c, h⟩ := countdown.computableInSpaceFrom (encS := encNat) (enc := encNat)
    (encOut := encUnary) (f := id) (start := id)
    (by space [countdown]) (by space [countdown])
    (by space [countdown]) (by space [countdown]) (by space [countdown]) id
    (fun n => (encNat n).length + 1) (by space)
    (fun n => by
      change decide (countdown.runFrom (encNat n) n n = 0) = true
      simp [countdown_run])
    (fun n => by
      change encUnary n = _
      rw [QueryMachine.outputFrom, QueryMachine.output]
      change encUnary n = ((List.range n).map fun i =>
        if countdown.halted (countdown.runFrom _ n i) then [] else [true]).flatten ++ []
      have hr (i : ℕ) (hi : i ∈ List.range n) :
          (if countdown.halted (countdown.runFrom (encNat n) n i) then [] else [true]) =
            [true] := by
        change (if decide (countdown.runFrom (encNat n) n i = 0) then [] else [true]) = [true]
        simp [countdown_run, Nat.ne_of_gt (Nat.sub_pos_of_lt (List.mem_range.mp hi))]
      rw [List.map_congr_left hr]
      simp [encUnary_apply])
    (fun n => by have := Nat.log2_le_self (encNat n).length; omega)
    ⟨1, fun n i _ => by
      simp only [id_eq, countdown_run, one_mul, encNat_apply, Nat.size_eq_bits_len]
      exact (Nat.size_le_size (Nat.sub_le n i)).trans (Nat.le_succ _)⟩
  exact ⟨t, c, h⟩

/-- A binary natural with polynomially bounded value can be emitted in unary within logarithmic
workspace on the original input. -/
theorem ComputableInLogSpace.toUnary_of_polyBounded {α : Type} {enc : α ↪ List Bool} {f : α → ℕ}
    (hf : ComputableInLogSpace f enc encNat) (hb : PolyBounded (fun a => (enc a).length) f) :
    ComputableInLogSpace f enc encUnary := by
  obtain ⟨t, c, hconv⟩ := exists_computableInTimeAndSpace_natToUnary
  obtain ⟨A, D, h⟩ := hb.exists_le
  apply hf.comp_of_workSpace hconv
  refine ⟨c * (A.size + 2 * D + 2), fun a => ?_⟩
  have hlen := length_encNat_le_of_le_mul_pow (h a)
  rw [Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  rw [show A.size + 2 * D + 2 = (A.size + 2 * D + 1) + 1 by omega, Nat.add_one_mul]
  omega

private def bumpIndex {σ : Type} (p : σ × ℕ) := (p.1, p.2 + 1)

private theorem iterate_bumpIndex {σ : Type} (p : σ × ℕ) (i : ℕ) :
    bumpIndex^[i] p = (p.1, p.2 + i) := by
  induction i with
  | zero => simp
  | succ i ih => rw [Function.iterate_succ_apply', ih]; simp [bumpIndex, Nat.add_assoc]

/-- Stream the outputs of a binary-indexed computation on consecutive inputs. The initial state
contains its fixed parameter and starting index in binary. Only the round count is in unary.
The output can be longer than the working space of the emission procedure. -/
private theorem ComputableInTimeAndSpace.flatMap_range_binaryIndex {σ : Type} {enc : σ ↪ List Bool}
    {emit : σ × ℕ → List Bool} {t : σ × ℕ → ℕ} {c : ℕ}
    (he : ComputableInTimeAndSpace emit (encProd enc encNat) encBits t
      (fun p => c * ((encProd enc encNat p).length + 1))) :
    ∃ u C, ComputableInTimeAndSpace
      (fun p : (σ × ℕ) × ℕ => (List.range p.2).flatMap fun i => emit (p.1.1, p.1.2 + i))
      (encProd (encProd enc encNat) encUnary) encBits u
      (fun p => C * ((enc p.1.1).length + (encNat (p.1.2 + p.2)).length + 1)) := by
  let S (p : (σ × ℕ) × ℕ) := (enc p.1.1).length + (encNat (p.1.2 + p.2)).length + 1
  have hS (p : (σ × ℕ) × ℕ) (i : ℕ) (hi : i ≤ p.2) :
      (encProd enc encNat (bumpIndex^[i] p.1)).length + 1 ≤ 2 * S p := by
    rw [iterate_bumpIndex, length_encProd]
    have hlen : (encNat (p.1.2 + i)).length ≤ (encNat (p.1.2 + p.2)).length := by
      simp only [encNat_apply, Nat.size_eq_bits_len]
      exact Nat.size_le_size (by omega)
    dsimp only [S]
    omega
  have hn : ComputableInSpaceWithOutput (@bumpIndex σ) (encProd enc encNat) (encProd enc encNat)
      (fun p => (encProd enc encNat p).length) := by space [bumpIndex]
  obtain ⟨tn, cn, hn, _⟩ := hn
  have hf : ComputableInSpaceWithOutput (fun _ : σ × ℕ => ([] : List Bool)) (encProd enc encNat)
      encBits (fun _ => 0) := constZero []
  obtain ⟨tf, cf, hf, _⟩ := hf
  obtain ⟨C, h⟩ := ComputableInTimeAndSpace.iterate_unary_stream_sum hn he hf
    (R := fun p i => tn (bumpIndex^[i] p.1) + t (bumpIndex^[i] p.1) +
      (encProd enc encNat (bumpIndex^[i] p.1)).length +
      (encProd enc encNat (bumpIndex^[i + 1] p.1)).length + 1)
    (Q := fun p => (cn + c) * (2 * S p)) (B := fun p => 2 * S p)
    (fun _ _ _ => le_rfl)
    (fun p i hi => by
      rw [← Nat.add_mul]
      exact Nat.mul_le_mul_left _ (hS p i hi.le))
    (fun p i hi => (Nat.le_succ _).trans (hS p i hi))
  simp only [iterate_bumpIndex, List.append_nil, ← List.flatMap_def] at h
  refine ⟨_, C * (cf + 2 * (cn + c) + 3), h.mono (fun _ => le_rfl) fun p => ?_⟩
  change C * (cf * (0 + 1) + (cn + c) * (2 * S p) + 2 * S p + 1) ≤
    C * (cf + 2 * (cn + c) + 3) * S p
  have hs : 1 ≤ S p := by simp [S]
  rw [Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  nlinarith

/-- Tabulate a binary-indexed emitter in logspace. The parameter carried between emissions
fits in logarithmic space, and each round may write a word longer than its own workspace.
The count is supplied in unary by a logspace computation. -/
theorem ComputableInLogSpace.flatMap_range {α σ : Type} {encIn : α ↪ List Bool}
    {enc : σ ↪ List Bool} {params : α → σ} {count : α → ℕ} {emit : σ × ℕ → List Bool}
    {t : σ × ℕ → ℕ} {c : ℕ}
    (hp : ComputableInSpaceWithOutput params encIn enc (fun a => Nat.log2 (encIn a).length))
    (hr : ComputableInLogSpace count encIn encUnary)
    (he : ComputableInTimeAndSpace emit (encProd enc encNat) encBits t
      (fun p => c * ((encProd enc encNat p).length + 1))) :
    ComputableInLogSpace (fun a => (List.range (count a)).flatMap fun i => emit (params a, i))
      encIn encBits := by
  have hpf : ComputableInLogSpace params encIn enc := hp.computableInSpace
  obtain ⟨_, cp, -, hplen⟩ := hp
  have hargs := ComputableInLogSpace.pair (ComputableInLogSpace.pair hpf
    (ComputableInLogSpace.const (encMid := encNat) 0)) hr
  obtain ⟨_, cr, _, hb⟩ := hr.unaryToBinary_inSpace
  obtain ⟨u, C, hu⟩ := he.flatMap_range_binaryIndex
  have h := hargs.comp_of_workSpace hu ⟨C * (cp + cr + 1), fun a => by
    dsimp only
    rw [Nat.zero_add, Nat.mul_assoc]
    apply Nat.mul_le_mul_left
    have h₁ := hplen a
    dsimp only at h₁
    have h₂ := hb a
    dsimp only at h₂
    rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
    omega⟩
  exact h.congr_fun fun _ => by simp

private theorem length_encNat_two_mul_add_le (n L : ℕ) :
    (encNat (2 * n + L + 2)).length ≤ n.size + L.log2 + 2 := by
  apply length_encNat_le_of_lt_two_pow
  have hn : n < 2 ^ n.size := Nat.lt_size_self n
  have hL : L < 2 ^ (L.log2 + 1) := Nat.lt_log2_self
  have h1 : 2 ^ (n.size + 1) ≤ 2 ^ (n.size + L.log2 + 1) :=
    Nat.pow_le_pow_right two_pos (by omega)
  have h2 : 2 ^ (L.log2 + 1) ≤ 2 ^ (n.size + L.log2 + 1) :=
    Nat.pow_le_pow_right two_pos (by omega)
  rw [pow_succ, Nat.mul_comm] at h1
  rw [show n.size + L.log2 + 2 = (n.size + L.log2 + 1) + 1 by omega, pow_succ]
  omega

private theorem log2_encProd_unary_le {σ : Type} (e : σ ↪ List Bool) (p : ℕ × σ) :
    (encNat ((encProd encUnary e p).length + 1)).length ≤ p.1.size + (e p.2).length.log2 + 2 := by
  have hlen : (encProd encUnary e p).length + 1 = 2 * p.1 + (e p.2).length + 2 := by enc_len
  rw [hlen]
  exact length_encNat_two_mul_add_le p.1 (e p.2).length

private theorem log2_encProd_nat_le {σ : Type} (e : σ ↪ List Bool) (p : ℕ × σ) :
    (encNat ((encProd encNat e p).length + 1)).length ≤ 2 * p.1.size + (e p.2).length.log2 + 4 := by
  have h1 := length_encNat_le_log2_add_two (j := (encProd encNat e p).length + 1) le_rfl
  have h2 := log2_length_encProd_le encNat e p
  rw [length_encNat_eq_size] at h2
  omega

private theorem expandUnaryPrefix_inBigO {σ : Type} (e : σ ↪ List Bool) :
    ∃ tL, ComputableInO Prod.fst (encProd encNat e) (encDelimited encUnary) tL
      (fun p => p.1.size + (e p.2).length.log2) := by
  obtain ⟨_, c1, hnat⟩ := exists_computableInTimeAndSpace_natToUnary
  obtain ⟨_, c2, hdelim⟩ :=
    ComputableInLogSpace.of_delimit (encIn := encUnary) (encOut := encDelimited encUnary)
      (f := id) fun _ => rfl
  obtain ⟨c3, hnatDelim⟩ := hnat.comp_space hdelim
  have hnatDelim' := hnatDelim.mono (fun _ => le_rfl)
    (s' := fun n => c3 * (c1 + c2 + 5) * (n.size + 1)) fun n => by
      have hlog : (encUnary n).length.log2 ≤ n.size := by
        simpa only [encUnary_apply, List.length_replicate] using Nat.log2_le_size n
      have hs1 := length_encNat_le_self (n.size + 1)
      have hs2 : (encNat ((encUnary n).length + 1)).length ≤ n.size + 1 := by
        simpa only [encUnary_apply, List.length_replicate] using
          length_encNat_le_of_lt_two_pow (a := n + 1) (p := n.size + 1) (by
            have := Nat.lt_size_self n
            rw [pow_succ]
            omega)
      dsimp only [id_eq]
      rw [length_encNat_eq_size n, Nat.mul_assoc]
      refine Nat.mul_le_mul_left c3 ?_
      generalize n.size = s at *
      nlinarith
  have hfst := ComputableInTimeAndSpace.framedPrefix (α := ℕ × σ) Prod.fst
    (encProd encNat e) encNat (fun p => e p.2) fun _ => rfl
  obtain ⟨c4, hleft⟩ := hfst.comp_space hnatDelim'
  set C1 := c3 * (c1 + c2 + 5)
  refine ⟨_, ComputableInO.of_bounds hleft (.refl _)
    (S := fun p : ℕ × σ => p.1.size + (e p.2).length.log2) ⟨c4 * (C1 + 7), fun p => by
      have h1 := log2_encProd_nat_le e p
      have h2 : (encNat ((encNat p.1).length + 1)).length ≤ p.1.size + 1 :=
        (length_encNat_mono (by rw [length_encNat_eq_size])).trans (length_encNat_le_self _)
      dsimp only [Function.comp_apply]
      rw [Nat.mul_assoc c4 (C1 + 7)]
      refine Nat.mul_le_mul_left c4 ?_
      generalize p.1.size = s at *
      generalize (e p.2).length.log2 = l at *
      nlinarith⟩⟩

/-- **Sharp binary-parameter space theorem** (generalizing `ComputableInLogSpace.binaryParameter`):
a logspace computation whose first argument is encoded in unary runs on the binary first argument
in work space `O(n.size + (e x).length.log2 + (encOut (f (n, x))).length)` without materializing
`1^n` or copying `e x` onto a work tape. -/
theorem ComputableInLogSpace.inSpace_of_unary {σ β : Type} {e : σ ↪ List Bool}
    {encOut : β ↪ List Bool} {f : ℕ × σ → β}
    (hf : ComputableInLogSpace f (encProd encUnary e) encOut) :
    ComputableInSpaceWithOutput f (encProd encNat e) encOut
      (fun p => p.1.size + (e p.2).length.log2 + (encOut (f p)).length) := by
  obtain ⟨_, hleftB⟩ := expandUnaryPrefix_inBigO e
  obtain ⟨tR, cR, hright⟩ := ComputableInLogSpace.snd encNat e
  have hrightB : ComputableInO Prod.snd (encProd encNat e) e tR
      (fun p => p.1.size + (e p.2).length.log2) := by
    refine ⟨3 * cR + 1, hright.mono (fun p => by nlinarith) fun p => ?_⟩
    have h1 := log2_length_encProd_le encNat e p
    rw [length_encNat_eq_size] at h1
    dsimp only
    nlinarith
  obtain ⟨cE, hexp⟩ :=
    hleftB.append hrightB (g := _root_.id) (encOut := encProd encUnary e) fun _ => rfl
  obtain ⟨tf, cf, hfm⟩ := hf
  obtain ⟨c5, hcomp⟩ := hexp.comp_space hfm
  let K := max (c5 * (2 * cE + cf * 2 + 8)) 1
  refine ⟨_, K, hcomp.mono (fun _ => le_rfl) fun p => ?_, fun p => ?_⟩
  · have h1 := log2_encProd_nat_le e p
    have h2 := log2_encProd_unary_le e p
    have h3 : (encProd encUnary e p).length.log2 + 1 ≤ p.1.size + (e p.2).length.log2 + 2 :=
      (log2_succ_le_length_encNat _).trans h2
    dsimp only [Function.comp_apply, id_eq]
    refine (Nat.mul_le_mul_left c5 ?_).trans
      ((Nat.mul_assoc ..).ge.trans (Nat.mul_le_mul_right _ (le_max_left _ _)))
    generalize p.1.size = s at *
    generalize (e p.2).length.log2 = l at *
    generalize (encOut (f p)).length = o at *
    nlinarith
  · have hK : 1 ≤ K := le_max_right _ _
    dsimp only
    nlinarith

/-- A logspace decision procedure on a unary size parameter and an arbitrary encoded query
can be run in polynomial space when the size parameter is supplied in binary, as an immediate
consequence of `ComputableInLogSpace.inSpace_of_unary`. -/
theorem ComputableInLogSpace.binaryParameter {σ : Type} {e : σ ↪ List Bool}
    {f : ℕ × σ → Bool} (hf : ComputableInLogSpace f (encProd encUnary e) encBool) :
    ComputableInPolySpace f (encProd encNat e) encBool :=
  ComputableInPolySpace.of_inSpace ⟨fun n => n, by fun_prop, fun p => by
    have := Nat.log2_le_self (e p.2).length
    simp only [length_encProd, length_encNat_eq_size, encBool_apply, List.length_singleton]
    omega⟩ hf.inSpace_of_unary

end Turing.MultiTapeTM
