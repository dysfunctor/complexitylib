/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeLinkedClock

/-!
# Native coefficient extraction from a diagram

The initial memory contains the endpoint tape, literals and dense monomial query. The
program consumes the endpoint tape before reusing its storage for the random records.
At the larger border clock the number of accepting executions is exactly the coefficient.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Sections 16 and 19][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.RecordWords.NativeLinked
open Cslib.WordRAM Cslib.WordRAM.RegisterTrace.Compiler LinkerWords NativeVerifier Filter Real

section Image

variable {p n links s : ℕ} (w k : ℕ) (endpoint : Fin links × Fin 2 → Slot p n)
  (literal : Slot p n → Bool) (ν : Param (n * 2) s n →₀ ℕ)

/-- Place two endpoint pairs per link over the blank record fields. Allowing repeated endpoints
also covers the self-links used for free exterior sites. -/
@[expose] def diagramImage (a : ℕ) : ℕ :=
  if h : a / 4 < links then
    let u : Fin links × Fin 2 := (⟨a / 4, h⟩, ⟨(a / 2) % 2, Nat.mod_lt _ (by decide)⟩)
    if a % 2 = 0 then (endpoint u).1.val else (endpoint u).2.val
  else
    let blank : RawCertificate p k w := fun _ _ _ _ => false
    inputMemory (rawWords blank) (fun i j => literal (i, j)) ν a

/-- The low bit of an address selects the processor or the offset of the endpoint. -/
theorem diagramImage.coordinate (u : Fin links × Fin 2) (i : Fin 2) :
    diagramImage w k endpoint literal ν (0 + 4 * u.1.val + 2 * u.2.val + i.val) =
      if i.val = 0 then (endpoint u).1.val else (endpoint u).2.val := by
  let a := 0 + 4 * u.1.val + 2 * u.2.val + i.val
  have h₁ : a / 4 = u.1.val := by dsimp only [a]; omega
  have h₂ : (a / 2) % 2 = u.2.val := by dsimp only [a]; omega
  have hi : a % 2 = i.val := by dsimp only [a]; omega
  change diagramImage w k endpoint literal ν a = _
  simp [diagramImage, h₁, h₂, hi, u.1.isLt]

/-- Beyond the endpoint records the original verifier image is unchanged. -/
theorem diagramImage.rest (a : ℕ) (ha : 4 * links ≤ a) :
    diagramImage w k endpoint literal ν a =
      inputMemory (rawWords (fun _ _ _ _ => false : RawCertificate p k w))
        (fun i j => literal (i, j)) ν a := by
  rw [diagramImage, dite_eq_right (show ¬ a / 4 < links by omega)]

/-- The endpoint coordinates fit in the same word width as the rest of the image. -/
theorem diagramImage.fits (hp : Fits w p) (hn : Fits w n)
    (hc : Fits w (space s n k p)) (hstride : Fits w (6 * (k + 1)))
    (hq : ∀ a, Fits w (ν a)) (a : ℕ) : Fits w (diagramImage w k endpoint literal ν a) := by
  unfold diagramImage
  split
  · split
    · exact hp.of_le (endpoint _).1.isLt.le
    · exact hn.of_le (endpoint _).2.isLt.le
  · exact (initial_bounded _ _ _ hp hc hstride hq).2 a

/-- Once the record area covers the endpoint tape, wires read the original template. -/
theorem diagramImage.wire (hk : 4 * links ≤ p * k * 6) (i : Fin p) (j : Fin n) :
    diagramImage w k endpoint literal ν (p * k * 6 + i.val * n + j.val) =
      (literal (i, j)).toNat := by
  rw [diagramImage.rest w k endpoint literal ν _ (by omega)]
  exact inputMemory_wire _ _ _ _ _

/-- The packed query follows the unaltered template. -/
theorem diagramImage.query (hk : 4 * links ≤ p * k * 6) (x : Param (n * 2) s n) :
    diagramImage w k endpoint literal ν
      (p * k * 6 + p * n + (counterIndex (n * 2) s n x).val) = ν x := by
  rw [diagramImage.rest w k endpoint literal ν _ (by omega)]
  exact inputMemory_query _ _ _ _

/-- The diagram leaves all addresses above the query untouched. -/
theorem diagramImage.zero (hk : 4 * links ≤ p * k * 6) (a : ℕ)
    (ha : p * k * 6 + (p * n + counterSpan (n * 2) s n) ≤ a) :
    diagramImage w k endpoint literal ν a = 0 := by
  rw [diagramImage.rest w k endpoint literal ν _ (by omega)]
  exact inputMemory_of_cells_le _ _ _ _ ha

end Image

/-- The physical initial image for a diagram. The first four words of each pair in the
certificate workspace carry its two endpoint coordinates until the random records overwrite
them. The input, query and remaining scratch use the contiguous verifier layout. -/
@[expose] def diagramInput {p n links s : ℕ} (w k : ℕ) (D : Diagram p n links)
    (ν : Param (n * 2) s n →₀ ℕ) (a : ℕ) : ℕ :=
  diagramImage w k D.endpoint D.literal ν a

private theorem diagramInput_tape {p n links s : ℕ} (w k : ℕ) (D : Diagram p n links)
    (ν : Param (n * 2) s n →₀ ℕ) : EndpointTape D 0 (diagramInput w k D ν) :=
  ⟨fun u => diagramImage.coordinate w k D.endpoint D.literal ν u 0,
    fun u => diagramImage.coordinate w k D.endpoint D.literal ν u 1⟩

/-- All words of the canonical endpoint, literal, query and workspace image fit. -/
theorem diagramInput_fits {w s n p links k : ℕ} (D : Diagram p n links)
    (ν : Param (n * 2) s n →₀ ℕ) (hp : Fits w p) (hn : Fits w n)
    (hc : Fits w (space s n k p)) (hstride : Fits w (6 * (k + 1)))
    (hq : ∀ a, Fits w (ν a)) (a : ℕ) : Fits w (diagramInput w k D ν a) :=
  diagramImage.fits w k D.endpoint D.literal ν hp hn hc hstride hq a

/-- The actual packed program counts the coefficient from a completely specified diagram
image, under numerical width and clock bounds and a word-sized query. -/
theorem coeff_eq_diagram_count {w s n p links : ℕ} (D : Diagram p n links)
    (ν : Param (n * 2) s n →₀ ℕ) (hnpos : 0 < n)
    (hfit : Fits w (space s n (2 * n - 1) p + p * (2 * n - 1) + p + 6 * ((2 * n - 1) + 1)
      + s + 2 * n + 2))
    (hq : ∀ a, Fits w (ν a)) (clock : ℕ)
    (ht : pathTicks w s n (2 * n - 1) p links ≤ clock) :
    (wiringPolynomial s (word D)).coeff ν = (traceCount w s n (2 * n - 1) p links 0 clock
      (diagramInput w (2 * n - 1) D ν) true : ℤ) := by
  let k := 2 * n - 1
  let mem := diagramInput w k D ν
  change Fits w (space s n k p + p * k + p + 6 * (k + 1) + s + 2 * n + 2) at hfit
  have hp : Fits w p := hfit.of_le (by omega)
  have hc : Fits w (space s n k p) := hfit.of_le (by omega)
  have hstride : Fits w (6 * (k + 1)) := hfit.of_le (by omega)
  have hs : Fits w s := hfit.of_le (by omega)
  have hn : Fits w n := hfit.of_le (by omega)
  have h₁ : Fits w 1 := hfit.of_le (by omega)
  have h₂ : Fits w (n * 2) := hfit.of_le (by omega)
  have hsplt := endpoint_tape_le D hnpos
  have hx := diagramInput_fits D ν hp hn hc hstride hq
  apply coeff_eq_completed D ν mem 0 clock h₂.le h₁ hp hc hstride hs hn hq hx
    (diagramInput_tape _ _ _ _) ((Nat.zero_add _).le.trans hsplt) ?_ ?_ ht
  · exact fun a _ => diagramImage.wire w k D.endpoint D.literal ν hsplt a.1 a.2
  · exact diagramImage.query w k D.endpoint D.literal ν hsplt

/-- Uniform native coefficient extraction at any clock covering the required work. For every
well-formed diagram in the reservation and every degree-bounded query, the canonical
initial memory and the fixed program give its coefficient as one completed-trace count. -/
theorem exists_border_coefficient_evaluator {b : ℝ} (hb : 0 < b) (processors : ℕ → ℕ)
    (hp : PolynomiallyBounded processors) : ∃ ρ : ℝ, 0 < ρ ∧ ρ < b ∧
      ∀ σ : ℝ, 0 < σ → σ < ρ → ∀ aux : ℕ → ℕ, PolynomiallyBounded aux →
        ∀ᶠ n : ℕ in atTop,
          let R := 2 ^ ⌈(n : ℝ) ^ ρ⌉₊
          let w := ⌈20 * logb 2 ((n : ℝ) * (R : ℕ))⌉₊
          let s := ⌊(2 : ℝ) ^ ((n : ℝ) ^ σ)⌋₊
          let k := 2 * n - 1
          let need := ⌈(R : ℝ) * (n : ℝ) ^ (1 + b)⌉₊ - aux (s + n + w)
          ∀ p ≤ R * processors w, ∀ {links : ℕ} (D : Diagram p n links)
            (ν : Param (n * 2) s n →₀ ℕ), (∀ a, ν a ≤ p * k) →
            ∀ clock ≥ need, (wiringPolynomial s (word D)).coeff ν =
              (traceCount w s n k p links 0 clock (diagramInput w k D ν) true : ℤ) := by
  obtain ⟨ρ, pos, small, H⟩ := exists_linked_large_clock hb processors hp
  refine ⟨ρ, pos, small, fun σ hs hσ aux haux => ?_⟩
  filter_upwards [H σ hs hσ aux haux, eventually_ge_atTop 1] with n H hn
  intro R w s k need p hproc links D ν hq clock hclock
  obtain ⟨ht, hf⟩ := H p hproc D
  change pathTicks w s n k p links + aux (s + n + w) ≤ ⌈(R : ℝ) * (n : ℝ) ^ (1 + b)⌉₊ at ht
  change Fits w (space s n k p + p * k + p + 6 * (k + 1) + s + 2 * n + 2) at hf
  apply coeff_eq_diagram_count D ν hn hf (fun a => hf.of_le ((hq a).trans (by omega)))
  exact (Nat.le_sub_of_add_le ht).trans hclock

/-- The processor reservation and native coefficient identity for every diagram charged
to the live rows of the shorter computation. -/
abbrev ShortVolumeEvaluator (b ρ : ℝ) (cost : ℕ → ℕ) (extra : ℕ) : Prop :=
  ∀ σ : ℝ, 0 < σ → σ < ρ → ∀ aux : ℕ → ℕ, PolynomiallyBounded aux →
        ∀ᶠ n : ℕ in atTop,
          let R := 2 ^ ⌈(n : ℝ) ^ ρ⌉₊
          let w := ⌈20 * logb 2 ((n : ℝ) * (R : ℕ))⌉₊
          let s := ⌊(2 : ℝ) ^ ((n : ℝ) ^ σ)⌋₊
          let k := 2 * n - 1
          let small := ⌊(R : ℝ) * (n : ℝ) ^ (1 - b)⌋₊
          let large := ⌈(R : ℝ) * (n : ℝ) ^ (1 + b)⌉₊
          ∀ rows ≤ 2 * small, ∀ {p : ℕ}, p * n ≤ rows * cost w + extra * n →
            p ≤ R ∧ ∀ {links : ℕ} (D : Diagram p n links),
              ∀ ν : Param (n * 2) s n →₀ ℕ, (∀ a, ν a ≤ p * k) →
                (wiringPolynomial s (word D)).coeff ν =
                  (traceCount w s n k p links 0 (large - aux (s + n + w))
                    (diagramInput w k D ν) true : ℤ)

/-- One reservation exponent works on both sides of the construction. A diagram whose
processor volume is bounded by the short computation's live rows fits the reservation,
and its actual coefficient executes at the larger clock with the same word width. -/
theorem exists_short_volume_evaluator_below {b limit : ℝ} (hb : 0 < b) (hlimit : 0 < limit)
    (cost : ℕ → ℕ) (hcost : PolynomiallyBounded cost) (extra : ℕ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < min b limit ∧ ShortVolumeEvaluator b ρ cost extra := by
  obtain ⟨η, hη, width⟩ := exists_word_cost_threshold hb
    (show PolynomiallyBounded (fun x => 4 * cost x) by fun_prop)
  let b' := min (min b limit) η
  obtain ⟨ρ, hρ, hρb, run⟩ := exists_border_coefficient_evaluator
    (show 0 < b' from lt_min (lt_min hb hlimit) hη) (fun _ => 1) (by fun_prop)
  refine ⟨ρ, hρ, hρb.trans_le (min_le_left ..), fun σ hs hσ aux ha => ?_⟩
  have hres := eventually_border_resource_le hs hσ
    (w := fun _ => 0) (p := fun _ => extra) (by fun_prop) (by fun_prop) 2
  filter_upwards [run σ hs hσ aux ha, width ρ hρ (hρb.trans_le (min_le_right ..)),
    hres, eventually_ge_atTop 1] with n hrun hwidth he hn
  intro R w s k small large rows hrows p hvol
  change ((4 * cost w : ℕ) : ℝ) ≤ (n : ℝ) ^ b at hwidth
  have hp : p ≤ R := processors_le_of_short_volume hn hrows (by simpa using hwidth) he hvol
  refine ⟨hp, fun D ν hq => ?_⟩
  apply hrun p (by simpa using hp) D ν hq
  apply Nat.sub_le_sub_right
  apply Nat.ceil_mono
  gcongr
  · exact_mod_cast hn
  · exact le_trans (min_le_left ..) (min_le_left ..)

/-- A common reservation exponent suffices for the short diagram's processor count and
the larger-clock coefficient evaluation. -/
theorem exists_short_volume_evaluator {b : ℝ} (hb : 0 < b) (cost : ℕ → ℕ)
    (hcost : PolynomiallyBounded cost) (extra : ℕ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < b ∧ ShortVolumeEvaluator b ρ cost extra := by
  simpa only [min_self] using exists_short_volume_evaluator_below hb hb cost hcost extra

end Cslib.Circuits.Arithmetic.ParseTable.RecordWords.NativeLinked
