/-
Copyright (c) 2026 Abhradeep Thakurta, Daniel M. Roy. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhradeep Thakurta, Daniel M. Roy
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Fin.Tuple.Basic

/-!
# Binary Reflected Gray Code

Defines the `d`-bit Binary Reflected Gray Code `grayCode d` as an explicit list of `2^d`
bit-vectors `Fin d → Bool` and proves its combinatorial properties without any algebra imports:
- Length and positivity (`grayCode_length`, `grayCode_pos`),
- Duplicate-freeness and index injectivity (`grayCode_nodup`, `grayCode_getElem_inj`),
- Initial all-`false` codeword (`grayCode_zero`) and non-zero witness at positive indices
  (`grayCode_nonzero_at_pos`),
- Single-coordinate `±1` step transitions (`grayCode_step_diff`).
-/

public section

namespace Cslib.Catalytic.NoncommPowering

/-- `d`-bit Binary Reflected Gray Code as an explicit list of `2^d` bit-vectors `Fin d → Bool`. -/
@[expose] def grayCode : (d : ℕ) → List (Fin d → Bool)
  | 0 => [Fin.elim0]
  | d + 1 =>
    (grayCode d).map (Fin.cons (α := fun _ => Bool) false) ++
      (grayCode d).reverse.map (Fin.cons (α := fun _ => Bool) true)

/-- The `d`-bit Binary Reflected Gray Code has exactly `2^d` codewords. -/
lemma grayCode_length : ∀ d : ℕ, (grayCode d).length = 2 ^ d
  | 0 => rfl
  | d + 1 => by
    simp only [grayCode, List.length_append, List.length_map, List.length_reverse,
      grayCode_length d, Nat.pow_succ, Nat.mul_two]

/-- The `d`-bit Binary Reflected Gray Code is always nonempty. -/
lemma grayCode_pos (d : ℕ) : 0 < (grayCode d).length :=
  grayCode_length d ▸ Nat.two_pow_pos d

/-- All `2^d` codewords of `grayCode d` are pairwise distinct. -/
lemma grayCode_nodup : ∀ d : ℕ, (grayCode d).Nodup
  | 0 => List.nodup_singleton _
  | d + 1 => by
    have hinj (b : Bool) :
        Function.Injective (Fin.cons (n := d) (α := fun _ => Bool) b) :=
      fun _ _ h => funext fun i => by simpa using congrFun h i.succ
    rw [grayCode, List.nodup_append]
    refine ⟨(grayCode_nodup d).map (hinj false),
      (List.nodup_reverse.mpr (grayCode_nodup d)).map (hinj true), ?_⟩
    intro _ hx _ hy hxy
    rcases List.mem_map.mp hx with ⟨_, _, rfl⟩
    rcases List.mem_map.mp hy with ⟨_, _, rfl⟩
    exact absurd (congrFun hxy 0) (by simp)

/-- Left-half lookup in `grayCode (d + 1)`: indices `< (grayCode d).length` prepend `false`. -/
private lemma grayCode_succ_getElem_left {d u : ℕ} (hu : u < (grayCode d).length)
    (hu' : u < (grayCode (d + 1)).length) :
    (grayCode (d + 1))[u]'hu' = Fin.cons (α := fun _ => Bool) false ((grayCode d)[u]'hu) := by
  simp only [grayCode]
  rw [List.getElem_append_left (by simpa using hu), List.getElem_map]

/-- Right-half lookup in `grayCode (d + 1)`: indices `≥ (grayCode d).length` prepend `true` to the
    reflected codeword. -/
private lemma grayCode_succ_getElem_right {d u : ℕ} (hge : (grayCode d).length ≤ u)
    (hu' : u < (grayCode (d + 1)).length) :
    (grayCode (d + 1))[u]'hu' =
      Fin.cons (α := fun _ => Bool) true
        ((grayCode d)[(grayCode d).length - 1 - (u - (grayCode d).length)]'(by
          simp only [grayCode, List.length_append, List.length_map, List.length_reverse] at hu'
          omega)) := by
  simp only [grayCode]
  rw [List.getElem_append_right (by simpa using hge), List.getElem_map, List.getElem_reverse]
  simp only [List.length_map]

/-- The initial codeword `(grayCode d)[0]` is the all-`false` bit-vector. -/
lemma grayCode_zero : ∀ d : ℕ, (grayCode d)[0]'(grayCode_pos d) = fun _ => false
  | 0 => funext fun i => Fin.elim0 i
  | d + 1 => by
    rw [grayCode_succ_getElem_left (grayCode_pos d) (grayCode_pos (d + 1)), grayCode_zero d]
    exact funext <| Fin.cases rfl fun _ => rfl

/-- Distinct indices in `grayCode d` yield distinct bit-vectors. -/
lemma grayCode_getElem_inj {d u v : ℕ} (hu : u < (grayCode d).length)
    (hv : v < (grayCode d).length)
    (heq : (grayCode d)[u]'hu = (grayCode d)[v]'hv) : u = v :=
  ((grayCode_nodup d).getElem_inj_iff).mp heq

/-- Adjacent codewords in `grayCode d` differ in exactly one coordinate, by `±1`. -/
lemma grayCode_step_diff : ∀ (d : ℕ) (u : ℕ) (hu : u + 1 < (grayCode d).length),
    ∃ (j₀ : Fin d) (σ : ℤ), (σ = 1 ∨ σ = -1) ∧
      ∀ j : Fin d,
        ((Bool.toNat (((grayCode d)[u + 1]'hu) j) : ℕ) : ℤ) =
          ((Bool.toNat (((grayCode d)[u]'(Nat.lt_of_succ_lt hu)) j) : ℕ) : ℤ) +
            if j = j₀ then σ else 0
  | 0, _, hu => absurd hu (by simp [grayCode_length])
  | d + 1, u, hu => by
    have hlen : (grayCode (d + 1)).length = (grayCode d).length + (grayCode d).length := by
      simp [grayCode]
    by_cases hu1 : u + 1 < (grayCode d).length
    · obtain ⟨j₀, σ, hσ, hj⟩ := grayCode_step_diff d u hu1
      refine ⟨j₀.succ, σ, hσ, fun j => ?_⟩
      rw [grayCode_succ_getElem_left hu1 hu,
        grayCode_succ_getElem_left (Nat.lt_of_succ_lt hu1) (Nat.lt_of_succ_lt hu)]
      cases j using Fin.cases with
      | zero => simp [(Fin.succ_ne_zero j₀).symm]
      | succ i => simpa [Fin.succ_inj] using hj i
    · by_cases hueq : u + 1 = (grayCode d).length
      · refine ⟨0, 1, Or.inl rfl, fun j => ?_⟩
        rw [grayCode_succ_getElem_right (by omega) hu,
          grayCode_succ_getElem_left (by omega) (Nat.lt_of_succ_lt hu)]
        have hidx : (grayCode d).length - 1 - (u + 1 - (grayCode d).length) = u := by omega
        cases j using Fin.cases <;> simp [hidx, Fin.succ_ne_zero]
      · let v := (grayCode d).length - 1 - (u + 1 - (grayCode d).length)
        obtain ⟨j₀, σ, hσ, hj⟩ := grayCode_step_diff d v (by omega)
        refine ⟨j₀.succ, -σ,
          hσ.elim (fun h => Or.inr (by simp [h])) (fun h => Or.inl (by simp [h])), fun j => ?_⟩
        rw [grayCode_succ_getElem_right (by omega) hu,
          grayCode_succ_getElem_right (by omega) (Nat.lt_of_succ_lt hu)]
        have hsucc : (grayCode d).length - 1 - (u - (grayCode d).length) = v + 1 := by omega
        cases j using Fin.cases with
        | zero => simp [(Fin.succ_ne_zero j₀).symm]
        | succ i =>
          have hi := hj i
          have hcurr : (grayCode d).length - 1 - (u + 1 - (grayCode d).length) = v := rfl
          simp only [hsucc, hcurr, Fin.cons_succ, Fin.succ_inj]
          split_ifs at hi ⊢ <;> omega

/-- Every codeword at a positive index `k ≥ 1` has at least one `true` coordinate. -/
lemma grayCode_nonzero_at_pos {d k : ℕ} (hk1 : 1 ≤ k) (hk_lt : k < (grayCode d).length) :
    ∃ j₁ : Fin d, ((grayCode d)[k]'hk_lt) j₁ = true := by
  by_contra hall
  have heq : (grayCode d)[k]'hk_lt = (grayCode d)[0]'(grayCode_pos d) := by
    rw [grayCode_zero]
    exact funext fun j => Bool.eq_false_iff.mpr fun h => hall ⟨j, h⟩
  exact absurd (grayCode_getElem_inj hk_lt (grayCode_pos d) heq) (by omega)

end Cslib.Catalytic.NoncommPowering

end
