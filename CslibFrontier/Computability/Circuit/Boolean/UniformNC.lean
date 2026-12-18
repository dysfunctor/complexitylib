/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.UniformDepth
public import CslibFrontier.Computability.Complexity.Classes.Space.PolyLog
import CslibFrontier.Computability.Circuit.Boolean.EncodingSize
import CslibFrontier.Computability.Circuit.Boolean.UniformNC.EvalSpace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Composition.Recompute
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Composition.SmallSpace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Unary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Words
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength

/-!
# Uniform `NC`, Borodin's simulation, and separation from linear space and `PSPACE`

This module builds on the canonical logspace-uniform `NCⁱ` class
`Cslib.Circuits.Boolean.LogspaceUniformNC` (from
`CslibFrontier.Computability.Circuit.Boolean.UniformDepth`) and its polylogarithmic-space
generalization `Cslib.Circuits.Boolean.PolyLUniformNC`, proves Borodin's depth-to-space simulation
theorem [Borodin1977] using `Cslib.Circuits.Boolean.computableInSpace_evalCircuit_depth`, and
derives the unconditional strict separation of uniform `NC` from linear deterministic space
`DSPACE (n)` and `PSPACE` [AroraBarak09] [Vollmer1999].

## Main definitions

* `Cslib.Circuits.Boolean.LogspaceUniformNCAll`: the union `⋃ i, LogspaceUniformNC i` of
  logspace-uniform `NCⁱ` over all polylogarithmic depth exponents.
* `Cslib.Circuits.Boolean.PolyLUniformNC`: `PolyL`-uniform `NCⁱ`, relaxing uniformity to
  deterministic space `O((log₂ n)^k + 1)` for some `k` while retaining explicit polynomial size.
* `Cslib.Circuits.Boolean.PolyLUniformNCAll`: the union `⋃ i, PolyLUniformNC i`.

## Main results

* `Cslib.Circuits.Boolean.PolyLUniformNC_mono`,
  `PolyLUniformNC_subset_NC`, `LogspaceUniformNC_subset_PolyLUniformNC`,
  `LogspaceUniformNCAll_subset_PolyLUniformNCAll`: basic monotonicity and class inclusions.
* `Cslib.Circuits.Boolean.LogspaceUniformNC_zero_subset_L`,
  `Cslib.Circuits.Boolean.LogspaceUniformNC_one_subset_L`,
  `Cslib.Circuits.Boolean.LogspaceUniformNC_subset_DSPACE_log2_pow`: **Borodin's simulation**
  [Borodin1977]: `L`-uniform `NC⁰ ⊆ L`, `L`-uniform `NC¹ ⊆ L`, and `L`-uniform
  `NCⁱ ⊆ DSPACE((log₂ n)^i)` for every `i ≥ 1`.
* `Cslib.Circuits.Boolean.LogspaceUniformNCAll_subset_PolyL`,
  `Cslib.Circuits.Boolean.PolyLUniformNC_subset_PolyL`,
  `Cslib.Circuits.Boolean.PolyLUniformNCAll_subset_PolyL`: both `L`-uniform and `PolyL`-uniform
  `NC` lie in `PolyL`.
* `Cslib.Circuits.Boolean.LogspaceUniformNCAll_ssubset_DSPACE_id`,
  `Cslib.Circuits.Boolean.LogspaceUniformNCAll_ssubset_PSPACE`,
  `Cslib.Circuits.Boolean.PolyLUniformNCAll_ssubset_DSPACE_id`,
  `Cslib.Circuits.Boolean.PolyLUniformNCAll_ssubset_PSPACE`: strict separations of uniform `NC`
  from linear deterministic space and `PSPACE`.

## References

* [A. Borodin, *On Relating Time and Space to Size and Depth*][Borodin1977]
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09]
* [H. Vollmer, *Introduction to Circuit Complexity*][Vollmer1999]
-/

@[expose] public section

namespace Cslib.Circuits.Boolean

open Cslib.Complexity Turing.MultiTapeTM

/-! ### Uniform `NC` classes -/

/-- **`PolyL`-uniform `NCⁱ`**: languages over `Bool` decided by a family of polynomial-size,
`O((⌊log₂ n⌋ + 1) ^ i)`-depth De Morgan circuits whose description `1^n ↦ ⟨n, C n⟩` is computable
in deterministic polylogarithmic space `O((log₂ n) ^ k + 1)` for some `k`. -/
def PolyLUniformNC (i : ℕ) : Set (Language Bool) :=
  {L | ∃ (C : ∀ n, Circuit signature n 1) (c k c_u : ℕ) (s t : ℕ → ℕ),
    PolynomiallyBounded s ∧
    ComputableInTimeAndSpace (fun n => (⟨n, C n⟩ : Σ n, Circuit signature n 1))
      encUnary (encCircuit 1) t (fun n => c_u * (Nat.log2 n ^ k + 1)) ∧
    ∀ n, (C n).Computes interpretation (single (L.slice n)) ∧
      (C n).depth ≤ c * (Nat.log 2 n + 1) ^ i ∧ (C n).size ≤ s n}

/-- **Logspace-uniform `NC`**: the union `⋃ i, LogspaceUniformNC i` over all polylogarithmic depth
exponents [AroraBarak09] [Vollmer1999]. -/
def LogspaceUniformNCAll : Set (Language Bool) :=
  ⋃ i : ℕ, LogspaceUniformNC i

/-- **`PolyL`-uniform `NC`**: the union `⋃ i, PolyLUniformNC i` over all polylogarithmic depth
exponents. -/
def PolyLUniformNCAll : Set (Language Bool) :=
  ⋃ i : ℕ, PolyLUniformNC i

/-- Membership characterization for `LogspaceUniformNCAll`. -/
theorem mem_LogspaceUniformNCAll {L : Language Bool} :
    L ∈ LogspaceUniformNCAll ↔ ∃ i : ℕ, L ∈ LogspaceUniformNC i :=
  Set.mem_iUnion

/-- Membership characterization for `PolyLUniformNCAll`. -/
theorem mem_PolyLUniformNCAll {L : Language Bool} :
    L ∈ PolyLUniformNCAll ↔ ∃ i : ℕ, L ∈ PolyLUniformNC i :=
  Set.mem_iUnion

/-- `PolyLUniformNC` is monotone in the depth exponent. -/
theorem PolyLUniformNC_mono {i j : ℕ} (hij : i ≤ j) : PolyLUniformNC i ⊆ PolyLUniformNC j := by
  rintro L ⟨C, c, k, c_u, s, t, hs, hgen, hC⟩
  exact ⟨C, c, k, c_u, s, t, hs, hgen, fun n => ⟨(hC n).1,
    (hC n).2.1.trans (Nat.mul_le_mul_left c (Nat.pow_le_pow_right (by omega) hij)), (hC n).2.2⟩⟩

/-- **`PolyL`-uniform `NCⁱ ⊆ NCⁱ`**. -/
theorem PolyLUniformNC_subset_NC (i : ℕ) : PolyLUniformNC i ⊆ NC i := by
  rintro L ⟨C, c, k, c_u, s, t, hs, -, hC⟩
  exact PolylogDepth.mem_iff.2 ⟨c, s, hs, fun n => ⟨C n, (hC n).1, (hC n).2.1, (hC n).2.2⟩⟩

/-- Every logspace-uniform `NCⁱ` language is `PolyL`-uniform `NCⁱ` (at space exponent `k = 1`). -/
theorem LogspaceUniformNC_subset_PolyLUniformNC (i : ℕ) :
    LogspaceUniformNC i ⊆ PolyLUniformNC i := by
  rintro L ⟨C, hgen, c, hC⟩
  have hsize : PolynomiallyBounded fun n => (C n).size := hgen.polynomiallyBounded_size
  obtain ⟨t, c_u, hts⟩ := hgen
  refine ⟨C, c, 1, c_u, fun n => (C n).size, t, hsize, ?_, fun n => ⟨(hC n).1, (hC n).2, le_rfl⟩⟩
  exact hts.mono (fun _ => le_rfl) fun n => by
    simp only [encUnary_apply, List.length_replicate, pow_one, le_rfl]

/-- **Logspace-uniform `NC ⊆ PolyL`-uniform `NC`**. -/
theorem LogspaceUniformNCAll_subset_PolyLUniformNCAll :
    LogspaceUniformNCAll ⊆ PolyLUniformNCAll :=
  Set.iUnion_mono LogspaceUniformNC_subset_PolyLUniformNC

/-! ### Auxiliary bounds for Borodin's simulation -/

/-- Evaluating a circuit family deciding `L`'s slices via `evalCircuitOnBits` decides `L`. -/
private theorem evalCircuitOnBits_mem_iff {L : Language Bool}
    {C : ∀ n, Circuit signature n 1}
    (hC : ∀ n, (C n).Computes interpretation (single (L.slice n))) (x : List Bool) :
    x ∈ L ↔ evalCircuitOnBits (x, ⟨x.length, C x.length⟩) = true := by
  unfold evalCircuitOnBits
  simp only [↓reduceDIte]
  have hev := congrFun (hC x.length (fun i : Fin x.length => x[i.val])) 0
  simp only [single] at hev
  rw [hev, Language.slice_eq_true_iff, List.ofFn_getElem]

/-- `(a + 1) ^ i ≤ 2 ^ i * (a ^ i + 1)` for all `a, i : ℕ`. -/
private theorem add_one_pow_le_two_pow_mul (a i : ℕ) :
    (a + 1) ^ i ≤ 2 ^ i * (a ^ i + 1) := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp only [zero_add, one_pow]
    exact (Nat.one_le_two_pow (n := i)).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  · have h2 : (a + 1) ^ i ≤ (2 * a) ^ i := Nat.pow_le_pow_left (by omega) i
    rw [mul_pow] at h2
    nlinarith [Nat.one_le_two_pow (n := i)]

/-- A polynomial-size circuit family yields polynomially long encoded pairs
`encProd encBits (encCircuit 1) (x, ⟨x.length, C x.length⟩)`. -/
private theorem exists_polyBound_encProd_circuit (C : ∀ n, Circuit signature n 1) {s : ℕ → ℕ}
    (hs : PolynomiallyBounded s) (hsize : ∀ n, (C n).size ≤ s n) :
    ∃ A d, ∀ x : List Bool,
      (encProd encBits (encCircuit 1) (x, ⟨x.length, C x.length⟩)).length ≤
        A * (x.length + 1) ^ d := by
  obtain ⟨E, hE, hE_le⟩ :=
    exists_polynomiallyBounded_length_encCircuit 1 (q := id) (by fun_prop) hs
  have hp : PolynomiallyBounded fun n => 2 * n + 1 + E n := by fun_prop
  obtain ⟨A, d, hAd⟩ := polynomiallyBounded_iff_le.mp hp
  refine ⟨A, d, fun x => ?_⟩
  rw [length_encProd, encBits_apply]
  exact (Nat.add_le_add_left (hE_le x.length ⟨x.length, C x.length⟩ le_rfl (hsize x.length))
    _).trans (hAd x.length)

/-! ### Borodin's depth-to-space simulation -/

/-- **Borodin's simulation for logspace-uniform `NCⁱ`** [Borodin1977]: for every `i ≥ 1`, every
logspace-uniform `NCⁱ` language is decidable in deterministic space `O((log₂ n) ^ i)`. -/
theorem LogspaceUniformNC_subset_DSPACE_log2_pow {i : ℕ} (hi : 1 ≤ i) :
    LogspaceUniformNC i ⊆ DSPACE encBits fun n => Nat.log2 n ^ i := by
  rintro L ⟨C, hgen, c, hC⟩
  have hpair : ComputableInLogSpace
      (fun x : List Bool => (x, (⟨x.length, C x.length⟩ : Σ n, Circuit signature n 1)))
      encBits (encProd encBits (encCircuit 1)) :=
    ComputableInLogSpace.pair ComputableInLogSpace.id
      (hgen.comp ComputableInLogSpace.bitsLength)
  obtain ⟨A, d, hpairLen⟩ := hpair.polyBounded_length.exists_le
  obtain ⟨t, ce, heval, -⟩ := computableInSpace_evalCircuit_depth.comp_logSpace hpair
  set K := Nat.size (A + 1) + 2 * d + 1
  have hspace (x : List Bool) :
      ce * (((C x.length).depth +
        Nat.log2 (encProd encBits (encCircuit 1) (x, ⟨x.length, C x.length⟩)).length +
        Nat.log2 (encBits x).length) + 1) ≤
      ce * (c * 2 ^ i + K + 1) * Nat.log2 (encBits x).length ^ i +
        ce * (c * 2 ^ i + K + 1 + 1) := by
    have hdepth : (C x.length).depth ≤ c * (2 ^ i * (Nat.log2 x.length ^ i + 1)) := by
      have h1 : (C x.length).depth ≤ c * (Nat.log 2 x.length + 1) ^ i := (hC x.length).2
      rw [← Nat.log2_eq_log_two] at h1
      exact h1.trans (Nat.mul_le_mul_left c (add_one_pow_le_two_pow_mul (Nat.log2 x.length) i))
    have hlogPair : Nat.log2 (encProd encBits (encCircuit 1) (x, ⟨x.length, C x.length⟩)).length ≤
        K * (Nat.log2 x.length + 1) := by
      have hlen := hpairLen x
      simp only [encBits_apply] at hlen
      have hsucc : (encProd encBits (encCircuit 1) (x, ⟨x.length, C x.length⟩)).length + 1 ≤
          (A + 1) * (x.length + 1) ^ d := by
        nlinarith [Nat.pow_pos (a := x.length + 1) (n := d) (Nat.succ_pos _)]
      exact (Nat.le_succ _).trans ((log2_succ_le_length_encNat _).trans
        (length_encNat_le_of_le_mul_pow hsucc))
    have hlog_pow : Nat.log2 x.length ≤ Nat.log2 x.length ^ i :=
      Nat.le_self_pow (by omega) (Nat.log2 x.length)
    simp only [encBits_apply]
    generalize Nat.log2 x.length = L0 at hdepth hlogPair hlog_pow ⊢
    generalize (C x.length).depth = D at hdepth ⊢
    generalize Nat.log2 (encProd encBits (encCircuit 1)
      (x, ⟨x.length, C x.length⟩)).length = P at hlogPair ⊢
    have hinner : D + P + L0 + 1 ≤
        (c * 2 ^ i + K + 1) * L0 ^ i + (c * 2 ^ i + K + 1 + 1) := by
      nlinarith
    have := Nat.mul_le_mul_left ce hinner
    linarith
  exact mem_DSPACE_iff.mpr ⟨ce * (c * 2 ^ i + K + 1), ce * (c * 2 ^ i + K + 1 + 1), t,
    decidableInTimeAndSpace_iff.mpr
      ⟨fun x => evalCircuitOnBits (x, ⟨x.length, C x.length⟩),
        heval.mono (fun _ => le_rfl) hspace,
        fun x => evalCircuitOnBits_mem_iff (fun n => (hC n).1) x⟩⟩

/-- **Borodin's simulation for logspace-uniform `NC¹`** [Borodin1977]:
logspace-uniform `NC¹ ⊆ L`. -/
theorem LogspaceUniformNC_one_subset_L : LogspaceUniformNC 1 ⊆ L encBits := fun A hA => by
  have h : (A : Set (List Bool)) ∈ DSPACE encBits fun n => Nat.log2 n ^ 1 :=
    LogspaceUniformNC_subset_DSPACE_log2_pow le_rfl hA
  have h' : (A : Set (List Bool)) ∈ DSPACE encBits Nat.log2 := by
    convert h using 2
    funext n
    exact (pow_one _).symm
  exact mem_L_iff_mem_DSPACE.mpr h'

/-- **Logspace-uniform `NC⁰ ⊆ L`**. -/
theorem LogspaceUniformNC_zero_subset_L : LogspaceUniformNC 0 ⊆ L encBits :=
  (LogspaceUniformDepthClass.mono_depth fun _ =>
    Nat.pow_le_pow_right (by omega) (Nat.zero_le 1)).trans LogspaceUniformNC_one_subset_L

/-- **Logspace-uniform `NC ⊆ PolyL`**: every logspace-uniform `NCⁱ` language is decidable in
deterministic polylogarithmic space. -/
theorem LogspaceUniformNCAll_subset_PolyL : LogspaceUniformNCAll ⊆ PolyL encBits := by
  rintro L hL
  obtain ⟨i, hi⟩ := mem_LogspaceUniformNCAll.mp hL
  exact DSPACE_log2_pow_subset_PolyL (max i 1)
    (LogspaceUniformNC_subset_DSPACE_log2_pow (le_max_right i 1)
      (LogspaceUniformDepthClass.mono_depth
        (fun _ => Nat.pow_le_pow_right (by omega) (le_max_left i 1)) hi))

/-- `a ^ m ≤ a ^ n + 1` whenever `m ≤ n`, covering the `a = 0, m = 0, n ≥ 1` edge case. -/
private theorem pow_le_pow_add_one {a m n : ℕ} (h : m ≤ n) : a ^ m ≤ a ^ n + 1 := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · cases m <;> simp
  · exact (Nat.pow_le_pow_right ha h).trans (Nat.le_succ _)

private theorem polyLUniformNC_pair_space (C : ∀ n, Circuit signature n 1) {k c_u : ℕ}
    {t_gen : ℕ → ℕ}
    (hgen : ComputableInTimeAndSpace (fun n => (⟨n, C n⟩ : Σ n, Circuit signature n 1))
      encUnary (encCircuit 1) t_gen (fun n => c_u * (Nat.log2 n ^ k + 1))) :
    ∃ t_p s_p,
      ComputableInTimeAndSpace
        (fun x : List Bool => (x, (⟨x.length, C x.length⟩ : Σ n, Circuit signature n 1)))
        encBits (encProd encBits (encCircuit 1)) t_p s_p ∧
      ∃ C_p, ∀ x : List Bool, s_p x ≤ C_p * (Nat.log2 x.length ^ max k 1 + 1) := by
  obtain ⟨t_len, c_len, hlen⟩ := ComputableInLogSpace.bitsLength
  obtain ⟨c₁, hgenX⟩ := hlen.comp_space hgen
  obtain ⟨t_fr, c_fr, hfr⟩ := ComputableInLogSpace.of_delimit (encIn := encBits)
    (encOut := encDelimited encBits) (f := fun x : List Bool => x) fun _ => rfl
  set e := max k 1
  have he1 : 1 ≤ e := le_max_right k 1
  have hek : k ≤ e := le_max_left k 1
  have hfr_bigO : ComputableInO (fun x : List Bool => x) encBits (encDelimited encBits)
      t_fr (fun x => Nat.log2 x.length ^ e) :=
    ComputableInO.of_bounds hfr (.refl _) ⟨c_fr, fun x => by
      simp only [encBits_apply]
      have hlog_e : Nat.log2 x.length ≤ Nat.log2 x.length ^ e :=
        Nat.le_self_pow (by omega) (Nat.log2 x.length)
      nlinarith⟩
  have hgen_bigO : ComputableInO
      (fun x : List Bool => (⟨x.length, C x.length⟩ : Σ n, Circuit signature n 1))
      encBits (encCircuit 1) _ (fun x => Nat.log2 x.length ^ e) :=
    ComputableInO.of_bounds hgenX (.refl _) ⟨c₁ * (c_len + 2 * c_u + 5), fun x => by
      simp only [encBits_apply, encUnary_apply, List.length_replicate]
      have hlog_e : Nat.log2 x.length ≤ Nat.log2 x.length ^ e :=
        Nat.le_self_pow (by omega) (Nat.log2 x.length)
      have hlog_k : Nat.log2 x.length ^ k ≤ Nat.log2 x.length ^ e + 1 := pow_le_pow_add_one hek
      have hlen_nat : (encNat (x.length + 1)).length ≤ 2 * (Nat.log2 x.length + 1) := by
        have := length_encNat_le_log2_add_two (j := x.length + 1) (N := x.length) le_rfl
        omega
      have hinner : c_len * (Nat.log2 x.length + 1) + c_u * (Nat.log2 x.length ^ k + 1) +
          (encNat (x.length + 1)).length + (encNat (x.length + 1)).length + 1 ≤
          (c_len + 2 * c_u + 5) * (Nat.log2 x.length ^ e + 1) := by
        nlinarith
      have hmul := Nat.mul_le_mul_left c₁ hinner
      linarith⟩
  obtain ⟨c_p, hts⟩ := hfr_bigO.append hgen_bigO
    (encOut := encProd encBits (encCircuit 1))
    (g := fun x : List Bool => (x, (⟨x.length, C x.length⟩ : Σ n, Circuit signature n 1)))
    (fun _ => rfl)
  exact ⟨_, _, hts, 2 * c_p, fun x => by dsimp only; nlinarith⟩

private theorem polyLUniformNC_eval_space_bound (C : ∀ n, Circuit signature n 1)
    {i c k A d C_p c_e c₂ : ℕ} {s_p : List Bool → ℕ}
    (hdepth_le : ∀ n, (C n).depth ≤ c * (Nat.log 2 n + 1) ^ i)
    (hpairLen : ∀ x : List Bool,
      (encProd encBits (encCircuit 1) (x, ⟨x.length, C x.length⟩)).length ≤
        A * (x.length + 1) ^ d)
    (hsp : ∀ x : List Bool, s_p x ≤ C_p * (Nat.log2 x.length ^ max k 1 + 1)) (x : List Bool) :
    let E := max (max k i) 1
    let K := Nat.size (A + 1) + 2 * d + 1
    c₂ * (s_p x + c_e * ((C x.length).depth +
        Nat.log2 (encProd encBits (encCircuit 1) (x, ⟨x.length, C x.length⟩)).length + 1) +
      (encNat ((encBits x).length + 1)).length +
      (encNat ((encProd encBits (encCircuit 1) (x, ⟨x.length, C x.length⟩)).length + 1)).length +
      1) ≤
    c₂ * (C_p + c_e * (c * 2 ^ i + K) + 2 + K + 1) * Nat.log2 (encBits x).length ^ E +
      c₂ * (2 * C_p + c_e * (2 * (c * 2 ^ i) + K + 1) + 2 + K + 1) := by
  dsimp only
  set E := max (max k i) 1
  set K := Nat.size (A + 1) + 2 * d + 1
  have hE1 : 1 ≤ E := le_max_right _ _
  have hEk : max k 1 ≤ E := by omega
  have hEi : i ≤ E := le_trans (le_max_right k i) (le_max_left _ _)
  simp only [encBits_apply]
  have hsp_x := hsp x
  have hpow_k : Nat.log2 x.length ^ max k 1 ≤ Nat.log2 x.length ^ E + 1 := pow_le_pow_add_one hEk
  have hpow_i : Nat.log2 x.length ^ i ≤ Nat.log2 x.length ^ E + 1 := pow_le_pow_add_one hEi
  have hlog_E : Nat.log2 x.length ≤ Nat.log2 x.length ^ E :=
    Nat.le_self_pow (by omega) (Nat.log2 x.length)
  have hdepth : (C x.length).depth ≤ c * (2 ^ i * (Nat.log2 x.length ^ i + 1)) := by
    have h1 := hdepth_le x.length
    rw [← Nat.log2_eq_log_two] at h1
    exact h1.trans (Nat.mul_le_mul_left c (add_one_pow_le_two_pow_mul (Nat.log2 x.length) i))
  have hlen_in : (encNat (x.length + 1)).length ≤ 2 * (Nat.log2 x.length + 1) := by
    have := length_encNat_le_log2_add_two (j := x.length + 1) (N := x.length) le_rfl
    omega
  have hlen_mid :
      (encNat ((encProd encBits (encCircuit 1) (x, ⟨x.length, C x.length⟩)).length + 1)).length ≤
      K * (Nat.log2 x.length + 1) := by
    have hsucc : (encProd encBits (encCircuit 1) (x, ⟨x.length, C x.length⟩)).length + 1 ≤
        (A + 1) * (x.length + 1) ^ d := by
      have := hpairLen x
      nlinarith [Nat.pow_pos (a := x.length + 1) (n := d) (Nat.succ_pos _)]
    exact length_encNat_le_of_le_mul_pow hsucc
  have hlog_mid :
      Nat.log2 (encProd encBits (encCircuit 1) (x, ⟨x.length, C x.length⟩)).length ≤
      K * (Nat.log2 x.length + 1) :=
    (Nat.le_succ _).trans ((log2_succ_le_length_encNat _).trans hlen_mid)
  have hsp_E : s_p x ≤ C_p * Nat.log2 x.length ^ E + 2 * C_p := by nlinarith
  have hdepth_E : (C x.length).depth ≤ c * 2 ^ i * Nat.log2 x.length ^ E + 2 * (c * 2 ^ i) := by
    have hmul := Nat.mul_le_mul_left (c * 2 ^ i) (Nat.add_le_add_right hpow_i 1)
    have hrew : c * (2 ^ i * (Nat.log2 x.length ^ i + 1)) =
        c * 2 ^ i * (Nat.log2 x.length ^ i + 1) := by ring
    linarith
  have hce := Nat.mul_le_mul_left c_e (show (C x.length).depth +
      Nat.log2 (encProd encBits (encCircuit 1) (x, ⟨x.length, C x.length⟩)).length + 1 ≤
      (c * 2 ^ i + K) * Nat.log2 x.length ^ E + (2 * (c * 2 ^ i) + K + 1) by nlinarith)
  have hinner : s_p x + c_e * ((C x.length).depth +
        Nat.log2 (encProd encBits (encCircuit 1) (x, ⟨x.length, C x.length⟩)).length + 1) +
      (encNat (x.length + 1)).length +
      (encNat ((encProd encBits (encCircuit 1) (x, ⟨x.length, C x.length⟩)).length + 1)).length +
      1 ≤
      (C_p + c_e * (c * 2 ^ i + K) + 2 + K + 1) * Nat.log2 x.length ^ E +
        (2 * C_p + c_e * (2 * (c * 2 ^ i) + K + 1) + 2 + K + 1) := by
    nlinarith
  have := Nat.mul_le_mul_left c₂ hinner
  linarith

/-- **`PolyL`-uniform `NCⁱ ⊆ PolyL`**: even when circuit descriptions are computed in
polylogarithmic space `O((log₂ n)^k)` (with polynomial circuit size), recomputing the description
on the fly inside Borodin's depth-space evaluator keeps total space polylogarithmic. -/
theorem PolyLUniformNC_subset_PolyL (i : ℕ) : PolyLUniformNC i ⊆ PolyL encBits := by
  rintro L ⟨C, c, k, c_u, s, t_gen, hs, hgen, hC⟩
  obtain ⟨t_p, s_p, hpairTS, C_p, hsp⟩ := polyLUniformNC_pair_space C hgen
  obtain ⟨t_e, c_e, heval, -⟩ := computableInSpace_evalCircuit_depth
  obtain ⟨c₂, hcomp⟩ := hpairTS.comp_space heval
  obtain ⟨A, d, hpairLen⟩ := exists_polyBound_encProd_circuit C hs fun n => (hC n).2.2
  set E := max (max k i) 1
  set K := Nat.size (A + 1) + 2 * d + 1
  refine DSPACE_log2_pow_subset_PolyL E (mem_DSPACE_iff.mpr
    ⟨c₂ * (C_p + c_e * (c * 2 ^ i + K) + 2 + K + 1),
      c₂ * (2 * C_p + c_e * (2 * (c * 2 ^ i) + K + 1) + 2 + K + 1), _,
      decidableInTimeAndSpace_iff.mpr
        ⟨fun x => evalCircuitOnBits (x, ⟨x.length, C x.length⟩),
          hcomp.mono (fun _ => le_rfl)
            (polyLUniformNC_eval_space_bound C (fun n => (hC n).2.1) hpairLen hsp),
          fun x => evalCircuitOnBits_mem_iff (fun n => (hC n).1) x⟩⟩)

/-- **`PolyL`-uniform `NC ⊆ PolyL`**. -/
theorem PolyLUniformNCAll_subset_PolyL : PolyLUniformNCAll ⊆ PolyL encBits :=
  Set.iUnion_subset PolyLUniformNC_subset_PolyL

/-! ### Strict separations from linear space and `PSPACE` -/

/-- **Logspace-uniform `NC ⊊ DSPACE (n)`**: deterministic linear space strictly contains
logspace-uniform `NC` (via Borodin's simulation `LogspaceUniformNCAll ⊆ PolyL` and
`PolyL ⊂ DSPACE (n)`). -/
theorem LogspaceUniformNCAll_ssubset_DSPACE_id : LogspaceUniformNCAll ⊂ DSPACE encBits id :=
  Set.ssubset_of_subset_of_ssubset LogspaceUniformNCAll_subset_PolyL PolyL_ssubset_DSPACE_id

/-- **Logspace-uniform `NC ⊊ PSPACE`**: deterministic polynomial space strictly contains
logspace-uniform `NC` [AroraBarak09] [Borodin1977]. -/
theorem LogspaceUniformNCAll_ssubset_PSPACE : LogspaceUniformNCAll ⊂ PSPACE encBits :=
  Set.ssubset_of_subset_of_ssubset LogspaceUniformNCAll_subset_PolyL PolyL_ssubset_PSPACE

/-- **`PolyL`-uniform `NC ⊊ DSPACE (n)`**: deterministic linear space strictly contains
`PolyL`-uniform `NC`. -/
theorem PolyLUniformNCAll_ssubset_DSPACE_id : PolyLUniformNCAll ⊂ DSPACE encBits id :=
  Set.ssubset_of_subset_of_ssubset PolyLUniformNCAll_subset_PolyL PolyL_ssubset_DSPACE_id

/-- **`PolyL`-uniform `NC ⊊ PSPACE`**: deterministic polynomial space strictly contains
`PolyL`-uniform `NC`. -/
theorem PolyLUniformNCAll_ssubset_PSPACE : PolyLUniformNCAll ⊂ PSPACE encBits :=
  Set.ssubset_of_subset_of_ssubset PolyLUniformNCAll_subset_PolyL PolyL_ssubset_PSPACE

end Cslib.Circuits.Boolean
