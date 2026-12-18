/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpaceLib
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import Mathlib.Data.ZMod.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinarySizeFacts
import CslibFrontier.Foundations.Data.List.Fold
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.Space
import Mathlib.Data.List.GetD
import Mathlib.Data.List.OfFn

/-!
# Canonical field coordinates from padded register points

The raw evaluator stores each register coordinate with modulus padding. Reducing the actual
stored point modulo that modulus gives the canonical unsigned coordinates used by the gate
interpolation specification. Reduction preserves list length and never enlarges a cell encoding.
-/

public section

namespace Turing.MultiTapePTM.BlockComputation.NormalizePoint

open MultiTapeTM MultiTapeTM.ComputableInSpaceWithOutput

/-- Reduce every explicitly stored coordinate to its canonical residue. -/
@[expose] def normalize (p : ℕ) (point : List ℕ) : List ℕ := point.map (fun v => v % p)

/-- Modulus and actual stored point. -/
structure Args where
  /-- Field modulus used to reduce each coordinate. -/
  modulus : ℕ
  /-- Stored list of padded register coordinates. -/
  point : List ℕ

/-- Frame the binary modulus before the binary-encoded coordinate list. -/
enc_structure encArgs : Args where
  modulus : encNat,
  point : (encList encNat)

/-- Canonicalization preserves the actual number of point coordinates. -/
theorem length_normalize (p : ℕ) (point : List ℕ) :
    (normalize p point).length = point.length := List.length_map ..

/-- Coordinate lookup commutes with normalization, with zero as the missing-coordinate value. -/
theorem getD_normalize (p : ℕ) (point : List ℕ) (i : ℕ) :
    (normalize p point).getD i 0 = point.getD i 0 % p := by
  simpa only [normalize, Nat.zero_mod] using
    (List.getD_map point 0 (n := i) (fun v => v % p))

/-- Normalization does not change the field point, including missing coordinates. -/
theorem getD_normalize_cast (p : ℕ) (point : List ℕ) (i : ℕ) :
    ((normalize p point).getD i 0 : ZMod p) = (point.getD i 0 : ZMod p) := by
  rw [getD_normalize, ZMod.natCast_mod]

/-- The evaluator's padded coordinates reduce to their canonical unsigned field values. -/
theorem normalize_ofFn {p n : ℕ} (hp : 0 < p) (x : Fin n → ZMod p) :
    normalize p (List.ofFn (fun i => p + (x i).val)) =
      List.ofFn (fun i => (x i).val) := by
  have : NeZero p := ⟨hp.ne'⟩
  simp only [normalize, List.map_ofFn]
  congr 1
  funext i
  change (p + (x i).val) % p = (x i).val
  rw [Nat.add_mod_left, Nat.mod_eq_of_lt (ZMod.val_lt (x i))]

private theorem length_enc_normalize_le (p : ℕ) (point : List ℕ) :
    (encList encNat (normalize p point)).length ≤ (encList encNat point).length := by
  apply length_encList_map_le encNat encNat
  intro v _hv
  exact length_encNat_mono (Nat.mod_le v p)

/-- Native reduction uses space linear in actual modulus and point storage. -/
theorem normalize_inSpace :
    ComputableInSpaceWithOutput (fun a : Args => normalize a.modulus a.point) encArgs
      (encList encNat)
      (fun a => (encArgs a).length) := by
  have hstates (a : Args) (i : ℕ) (_hi : i ≤ a.point.length) :
      (encList encNat ((a.point.take i).foldl (fun acc v => acc ++ [v % a.modulus]) [])).length ≤
        (encArgs a).length := by
    rw [List.foldl_append_singleton_eq_append_map, List.nil_append]
    change (encList encNat (normalize a.modulus (a.point.take i))).length ≤ _
    have hn := length_enc_normalize_le a.modulus (a.point.take i)
    have ht := length_encList_take_le encNat a.point i
    enc_len [encArgs_apply, encArgsFields]
  have hspace (a : Args) (i : ℕ) (hi : i < a.point.length) :
      (encProd (encProd encNat (encList encNat)) encNat
        ((a.modulus, (a.point.take i).foldl (fun acc v => acc ++ [v % a.modulus]) []),
          a.point[i])).length ≤
          16 * ((encArgs a).length + 1) := by
    have hs := hstates a i hi.le
    have hv := length_le_encList_of_mem encNat (List.getElem_mem hi)
    enc_len [encArgs_apply, encArgsFields] at *
  have hfold := ComputableInSpaceWithOutput.foldlWith
    (encIn := encArgs) (encP := encNat) (encA := encNat) (encL := encList encNat)
    (encB := encList encNat) (par := fun a : Args => a.modulus) (list := fun a : Args => a.point)
    (init := fun _ : Args => ([] : List ℕ))
    (step := fun p acc v => acc ++ [v % p])
    (Sp := fun a => (encArgs a).length) (Sl := fun a => (encArgs a).length)
    (Si := fun a => (encArgs a).length)
    (Q := fun a => 16 * ((encArgs a).length + 1)) (B := fun a => (encArgs a).length)
    (by space) (by space) (by space) (by space) hspace hstates
  refine hfold.weaken (.of_le_linear 100 100 fun a => by enc_len [encArgs_apply, encArgsFields])
    |>.of_enc_eq ?_
  intro a
  simp only [List.foldl_append_singleton_eq_append_map, List.nil_append, normalize]

end Turing.MultiTapePTM.BlockComputation.NormalizePoint
