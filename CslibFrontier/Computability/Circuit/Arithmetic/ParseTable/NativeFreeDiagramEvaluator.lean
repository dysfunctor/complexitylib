/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.LinkerWords.FreeDiagram
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeWiringClaimEvaluation
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeLocalLiteralWindow
public import CslibFrontier.Computability.WordRAM.Trace.VerifierDiagramMain
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeLinkedRecordPath
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeRecordInput
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.PhysicalCoefficient
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeWiringClaimEvaluation
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.SignedWiring
import all CslibFrontier.Computability.WordRAM.Trace.JobChunks
import all CslibFrontier.Computability.WordRAM.Trace.VerifierDiagramRows

/-!
# Native coefficient extraction for a diagram with free exterior sites

Appending one self-link record `(site k, site k)` per free exterior site to the endpoint tape of
the unchanged 115-register coefficient program (`RecordWords.NativeLinked.program`) sums the
wiring-polynomial coefficient over all link and exterior assignments inside a single run of the
exact same `paddedButterflyPhysicalNetwork`.

Because the free exterior bits are sampled by the linker loop rather than baked into the literal
template, the initial memory `freeDiagramInput w k F ν` and its literal advice do not depend on
any exterior assignment `τ`.
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.RecordWords.NativeLinked

open Cslib.WordRAM Cslib.WordRAM.GuessFrame Cslib.WordRAM.RegisterTrace BinaryChoice
open Cslib.WordRAM.RegisterTrace.Compiler LinkerWords NativeVerifier Butterfly Butterfly.Clock
open Cslib.Circuits.Frontier.ShrinkPacking BinaryLane CompressorClaims
open Cslib.Probability Filter Real

section Input

variable {p n links free s : ℕ} (w k : ℕ) (F : FreeDiagram p n links free)
  (ν : Param (n * 2) s n →₀ ℕ)

/-- The canonical initial memory for a `FreeDiagram`: ordinary link endpoints in `[0, 4*links)`,
self-linked exterior site coordinates in `[4*links, 4*(links+free))`, blanks up to `p * k * 6`,
the unperturbed template literals in `[p*k*6, p*k*6 + p*n)`, and the dense monomial query `ν`. -/
@[expose] def freeDiagramInput (a : ℕ) : ℕ :=
  if h : a / 4 < links + free then
    let u : Fin (links + free) × Fin 2 := (⟨a / 4, h⟩, ⟨(a / 2) % 2, Nat.mod_lt _ (by decide)⟩)
    if a % 2 = 0 then (F.endpointSlot u).1.val else (F.endpointSlot u).2.val
  else
    let blank : RawCertificate p k w := fun _ _ _ _ => false
    inputMemory (rawWords blank) (fun i j => F.diagram.literal (i, j)) ν a

theorem freeDiagramInput_tape : F.EndpointTape 0 (freeDiagramInput w k F ν) := by
  constructor <;> intro u
  · let a := 0 + 4 * u.1.val + 2 * u.2.val
    have h₁ : a / 4 = u.1.val := by dsimp [a]; have := u.2.isLt; omega
    have h₂ : (a / 2) % 2 = u.2.val := by dsimp [a]; have := u.2.isLt; omega
    have he : a % 2 = 0 := by dsimp [a]; omega
    change freeDiagramInput w k F ν a = _
    simp [freeDiagramInput, h₁, h₂, he, u.1.isLt]
  · let a := 0 + 4 * u.1.val + 2 * u.2.val + 1
    have h₁ : a / 4 = u.1.val := by dsimp [a]; have := u.2.isLt; omega
    have h₂ : (a / 2) % 2 = u.2.val := by dsimp [a]; have := u.2.isLt; omega
    have he : a % 2 ≠ 0 := by dsimp [a]; omega
    change freeDiagramInput w k F ν a = _
    simp [freeDiagramInput, h₁, h₂, he, u.1.isLt]

theorem freeDiagramInput_of_div_lt_links (a : ℕ) (ha : a / 4 < links) :
    freeDiagramInput w k F ν a =
      let u : Fin links × Fin 2 := (⟨a / 4, ha⟩, ⟨(a / 2) % 2, Nat.mod_lt _ (by decide)⟩)
      if a % 2 = 0 then (F.diagram.endpoint u).1.val else (F.diagram.endpoint u).2.val := by
  have hlt : a / 4 < links + free := by omega
  have hcast : (⟨a / 4, hlt⟩ : Fin (links + free)) = Fin.castAdd free ⟨a / 4, ha⟩ := rfl
  simp only [freeDiagramInput, hlt, ↓reduceDIte, hcast, FreeDiagram.endpointSlot_castAdd]

theorem freeDiagramInput_of_div_site (a : ℕ) (hlo : links ≤ a / 4) (hhi : a / 4 < links + free) :
    freeDiagramInput w k F ν a =
      let site := F.site ⟨a / 4 - links, by omega⟩
      if a % 2 = 0 then site.1.val else site.2.val := by
  have hnat : (⟨a / 4, hhi⟩ : Fin (links + free)) = Fin.natAdd links ⟨a / 4 - links, by omega⟩ := by
    ext; dsimp; omega
  simp only [freeDiagramInput, hhi, ↓reduceDIte, hnat, FreeDiagram.endpointSlot_natAdd]

theorem freeDiagramInput_rest (a : ℕ) (ha : 4 * (links + free) ≤ a) :
    freeDiagramInput w k F ν a =
      inputMemory (rawWords (fun _ _ _ _ => false : RawCertificate p k w))
        (fun i j => F.diagram.literal (i, j)) ν a := by
  have h : ¬ a / 4 < links + free := by omega
  simp only [freeDiagramInput, h, ↓reduceDIte]

theorem freeDiagramInput_blank (a : ℕ) (ha : 4 * (links + free) ≤ a) (hb : a < p * k * 6) :
    freeDiagramInput w k F ν a = 0 := by
  rw [freeDiagramInput_rest w k F ν a ha]
  have hc : a < p * k * 6 + (p * n + counterSpan (n * 2) s n) := by omega
  unfold inputMemory
  simp only [hc, ↓reduceDIte]
  have he : (⟨a, hc⟩ : Fin (p * k * 6 + (p * n + counterSpan (n * 2) s n))) =
      Fin.castAdd (p * n + counterSpan (n * 2) s n) (⟨a, hb⟩ : Fin (p * k * 6)) := rfl
  unfold image
  rw [he, Fin.append_left]
  simp [rawWords]

theorem freeDiagramInput_literal (hk : 4 * (links + free) ≤ p * k * 6) (i : Fin p) (j : Fin n) :
    freeDiagramInput w k F ν (p * k * 6 + i.val * n + j.val) =
      (F.diagram.literal (i, j)).toNat := by
  rw [freeDiagramInput_rest w k F ν _ (by omega)]
  exact inputMemory_wire _ (fun i j => F.diagram.literal (i, j)) ν i j

theorem freeDiagramInput_query (hk : 4 * (links + free) ≤ p * k * 6) (x : Param (n * 2) s n) :
    freeDiagramInput w k F ν (p * k * 6 + p * n + (counterIndex (n * 2) s n x).val) = ν x := by
  rw [freeDiagramInput_rest w k F ν _ (by omega)]
  exact inputMemory_query _ (fun i j => F.diagram.literal (i, j)) ν x

theorem freeDiagramInput_of_cells_le (hk : 4 * (links + free) ≤ p * k * 6) (a : ℕ)
    (ha : p * k * 6 + (p * n + counterSpan (n * 2) s n) ≤ a) :
    freeDiagramInput w k F ν a = 0 := by
  rw [freeDiagramInput_rest w k F ν _ (by omega)]
  have hn : ¬ a < cells s n k p := by unfold cells; omega
  simp only [inputMemory, hn, ↓reduceDIte]

theorem freeDiagramInput_fits (hp : Fits w p) (hn : Fits w n)
    (hc : Fits w (space s n k p)) (hstride : Fits w (6 * (k + 1)))
    (hq : ∀ a, Fits w (ν a)) (a : ℕ) : Fits w (freeDiagramInput w k F ν a) := by
  unfold freeDiagramInput
  split
  · split
    · exact hp.of_le (Nat.le_of_lt (F.endpointSlot _).1.isLt)
    · exact hn.of_le (Nat.le_of_lt (F.endpointSlot _).2.isLt)
  · exact (initial_bounded _ _ _ hp hc hstride hq).2 a

end Input

section Evaluation

/-- Completed native traces of the unchanged 115-register program on a `FreeDiagram` count all
matching `(link-and-exterior bits, raw certificate)` pairs. -/
theorem free_traceCount_eq {w s n k p links free : ℕ} (F : FreeDiagram p n links free)
    (ν : Param (n * 2) s n →₀ ℕ) (mem : ℕ → ℕ) (src clock : ℕ)
    (hp : Fits w p) (hc : Fits w (space s n k p)) (hstride : Fits w (6 * (k + 1)))
    (hs : Fits w s) (hn : Fits w n) (hq : ∀ a, Fits w (ν a)) (hmem : ∀ j, Fits w (mem j))
    (htape : F.EndpointTape src mem)
    (hsep : src + 4 * (links + free) ≤ (packedLayout s n k p).wires)
    (hlit : F.LiteralTape (packedLayout s n k p).wires mem)
    (hquery : ∀ a, mem ((packedLayout s n k p).query + (counterIndex (n * 2) s n a).val) = ν a)
    (ht : pathTicks w s n k p (links + free) ≤ clock) (wanted : Bool) :
    traceCount w s n k p (links + free) src clock mem wanted = Nat.card
      {ab : BitString (links + free) × RawCertificate p k w //
        Matches (rawWords ab.2) (F.word ab.1) ν ↔ wanted = true} := by
  classical
  let e := certificateEquiv p k w
  let accept (bits : BitString (links + free)) (z : Fin (p * k * 6) → BitString w) :=
    decide (Matches (rawWords (e z)) (F.word bits) ν)
  have hcard : Fintype.card (Fin (p * k * 6) → BitString w) = 2 ^ (w * (p * k * 6)) := by
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, pow_mul]
  have hclock : LinkerWords.ticks (links + free) +
      (PackedWords.ticks w (p * k * 6) + NativeVerifier.ticks s n k p) + 1 ≤ clock := by
    unfold pathTicks NativeVerifier.pathTicks at ht
    omega
  have hx := tailInput_bounded ν mem hp hc hstride hq hmem
  have hh := F.linked_completed_count tailCode tailOut w src (packedLayout s n k p).wires
    (PackedWords.ticks w (p * k * 6) + NativeVerifier.ticks s n k p) (w * (p * k * 6))
    (w * (p * k * 6)) clock (tailInput w s n k p mem) accept hcard hsep (wire_end_fit hc) hn
    (hstride.of_le (by omega)) hx htape hclock
    (fun bits => by
      obtain ⟨he, hd⟩ := suffix_exec ν mem (F.word bits) F.endpointSlot hn hs hp hc
        (F.install_word _ mem hlit bits) (F.install_unlinked _ mem bits) hquery
      exact ⟨he.mono (fun _ h => h.1) le_rfl le_rfl, hd⟩) wanted
  unfold traceCount program start
  rw [hh]
  apply Nat.card_congr
  refine ((Equiv.refl _).prodCongr e).subtypeEquiv (fun z => ?_)
  cases wanted <;> simp [accept]

/-- The combined wiring-polynomial coefficient over all link and free-exterior assignments equals
the completed-trace count of the unchanged 115-register program. -/
theorem free_coeff_eq_diagram_count {w s n p links free : ℕ} (F : FreeDiagram p n links free)
    (ν : Param (n * 2) s n →₀ ℕ) (hnpos : 0 < n)
    (hfit : Fits w (space s n (2 * n - 1) p + p * (2 * n - 1) + p + 6 * ((2 * n - 1) + 1)
      + s + 2 * n + 2))
    (hq : ∀ a, Fits w (ν a)) (clock : ℕ)
    (ht : pathTicks w s n (2 * n - 1) p (links + free) ≤ clock) :
    (wiringPolynomial s F.word).coeff ν =
      (traceCount w s n (2 * n - 1) p (links + free) 0 clock
        (freeDiagramInput w (2 * n - 1) F ν) true : ℤ) := by
  classical
  let k := 2 * n - 1
  let L := packedLayout s n k p
  let mem := freeDiagramInput w k F ν
  change Fits w (space s n k p + p * k + p + 6 * (k + 1) + s + 2 * n + 2) at hfit
  have hp : Fits w p := hfit.of_le (by omega)
  have hc : Fits w (space s n k p) := hfit.of_le (by omega)
  have hstride : Fits w (6 * (k + 1)) := hfit.of_le (by omega)
  have hs : Fits w s := hfit.of_le (by omega)
  have hn : Fits w n := hfit.of_le (by omega)
  have h₁ : Fits w 1 := hfit.of_le (by omega)
  have h₂ : Fits w (n * 2) := hfit.of_le (by omega)
  have hsplt : 4 * (links + free) ≤ L.wires := F.endpoint_tape_le hnpos
  have hx := freeDiagramInput_fits w k F ν hp hn hc hstride hq
  rw [free_traceCount_eq F ν mem 0 clock hp hc hstride hs hn hq hx
      (freeDiagramInput_tape w k F ν) (by simpa using hsplt) ?_ ?_ ht true,
    coeff_eq_card_bit_records w h₂.le hs]
  · apply congrArg Nat.cast
    apply Nat.card_congr
    apply Equiv.subtypeEquivRight
    intro ab
    simp only [iff_true]
    exact (matches_iff_accepts _ _ _).symm
  · intro a _
    dsimp only [mem]
    rw [freeDiagramInput_rest w k F ν (address L.wires a) (by unfold address; omega)]
    exact inputMemory_wire _ _ _ _ _
  · intro a
    have hqbase : (packedLayout s n k p).wires ≤ (packedLayout s n k p).query :=
      Nat.le_add_right _ _
    dsimp only [mem]
    rw [freeDiagramInput_rest w k F ν _ (by
      change 4 * (links + free) ≤ (packedLayout s n k p).wires at hsplt
      omega)]
    exact inputMemory_query _ _ _ _

/-- The combined `FreeDiagram` wiring records have the same cardinality as the `(τ, β)` sigma
family of `assignedDiagram`. -/
theorem card_wiringRecords_freeWord {p n links free s : ℕ} (F : FreeDiagram p n links free)
    (ν : Param (n * 2) s n →₀ ℕ) :
    (wiringRecords s F.word ν).card =
      (wiringRecords s
        (fun a : (Σ _ : BitString free, BitString links) =>
          LinkerWords.word (ExteriorChoices.assignedDiagram F.diagram F.site a.1) a.2)
        ν).card := by
  classical
  let e : (Σ _ : BitString free, BitString links) ≃ BitString (links + free) :=
    ((Equiv.sigmaEquivProd _ _).trans (Equiv.prodComm _ _)).trans (Fin.appendEquiv links free)
  have heq (a : Σ _ : BitString free, BitString links) :
      F.word (e a) =
        LinkerWords.word (ExteriorChoices.assignedDiagram F.diagram F.site a.1) a.2 := by
    exact F.word_append a.2 a.1
  let eProd := (e.symm).prodCongr (Equiv.refl (Fin p → Fin (2 * n - 1) → Param (n * 2) s n))
  refine Finset.card_bij (fun x _ => eProd x) ?_ ?_ ?_
  · intro ⟨bits, rows⟩ hx
    simp only [wiringRecords, checkedRecords, Finset.mem_filter, Finset.mem_univ, true_and]
      at hx ⊢
    simp only [eProd, Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply]
    rw [← heq (e.symm bits), Equiv.apply_symm_apply]
    exact hx
  · intro x _ y _ h
    exact eProd.injective h
  · intro ⟨a, rows⟩ ha
    refine ⟨(e a, rows), ?_, ?_⟩
    · simp only [wiringRecords, checkedRecords, Finset.mem_filter, Finset.mem_univ, true_and]
        at ha ⊢
      simpa only [heq] using ha
    · simp [eProd]

/-- The `FreeDiagram` wiring-polynomial coefficient equals the sum of coefficients over all
exterior assignments `τ`. -/
theorem coeff_wiringPolynomial_freeWord {p n links free s : ℕ} (F : FreeDiagram p n links free)
    (ν : Param (n * 2) s n →₀ ℕ) :
    (wiringPolynomial s F.word).coeff ν =
      ∑ τ : BitString free,
        (wiringPolynomial s
          (LinkerWords.word (ExteriorChoices.assignedDiagram F.diagram F.site τ))).coeff ν := by
  classical
  let e : BitString free × BitString links ≃ BitString (links + free) :=
    (Equiv.prodComm _ _).trans (Fin.appendEquiv links free)
  have hpoly : wiringPolynomial s F.word =
      ∑ τ : BitString free,
        wiringPolynomial s
          (LinkerWords.word (ExteriorChoices.assignedDiagram F.diagram F.site τ)) := by
    unfold wiringPolynomial
    rw [← Fintype.sum_equiv e (fun ab : BitString free × BitString links =>
        ∏ i, coord (n * 2) s n (parseExponent
          (LinkerWords.word (ExteriorChoices.assignedDiagram F.diagram F.site ab.1) ab.2 i)))]
    · rw [Fintype.sum_prod_type]
    · intro ab
      change ∏ i, coord (n * 2) s n
          (parseExponent (LinkerWords.word (ExteriorChoices.assignedDiagram F.diagram F.site ab.1)
            ab.2 i)) =
        ∏ i, coord (n * 2) s n (parseExponent (F.word (Fin.append ab.2 ab.1) i))
      rw [F.word_append]
  rw [hpoly, MvPolynomial.coeff_sum]

end Evaluation

section Clock

/-- Adding up to `p * n` links and self-links still stays within the doubled-processor verifier
budget, so all existing border-clock asymptotics carry over unchanged. -/
theorem free_pathTicks_le_double {p n links free : ℕ} (F : FreeDiagram p n links free)
    (w s k : ℕ) :
    pathTicks w s n k p (links + free) ≤ NativeVerifier.pathTicks w s n k (2 * p) + 2 := by
  have hl := Nat.mul_le_mul_left 20 F.links_add_free_le
  unfold pathTicks LinkerWords.ticks NativeVerifier.pathTicks PackedWords.ticks
  rw [ticks_eq, ticks_eq]
  have a := Nat.zero_le ((7 * w + 9) * (p * k * 6))
  have b := Nat.zero_le (104 * k * p)
  have c := Nat.zero_le (2 * n * p)
  nlinarith only [hl, a, b, c, Nat.zero_le (60 * p)]

/-- Border clock and word width theorem for `FreeDiagram`s. -/
theorem exists_free_linked_large_clock {b : ℝ} (hb : 0 < b) (processors : ℕ → ℕ)
    (hp : PolynomiallyBounded processors) : ∃ ρ : ℝ, 0 < ρ ∧ ρ < b ∧
      ∀ σ : ℝ, 0 < σ → σ < ρ → ∀ aux : ℕ → ℕ, PolynomiallyBounded aux →
        ∀ᶠ n : ℕ in atTop,
          let R := 2 ^ ⌈(n : ℝ) ^ ρ⌉₊
          let w := ⌈20 * logb 2 ((n : ℝ) * (R : ℕ))⌉₊
          let s := ⌊(2 : ℝ) ^ ((n : ℝ) ^ σ)⌋₊
          let k := 2 * n - 1
          ∀ p ≤ R * processors w, ∀ {links free : ℕ}, FreeDiagram p n links free →
            pathTicks w s n k p (links + free) + aux (s + n + w) ≤ ⌈(R : ℝ) * (n : ℝ) ^ (1 + b)⌉₊ ∧
            Fits w (space s n k p + p * k + p + 6 * (k + 1) + s + 2 * n + 2) := by
  obtain ⟨ρ, pos, small, H⟩ :=
    exists_large_clock_with_width hb (fun x => 2 * processors x) (by fun_prop)
  refine ⟨ρ, pos, small, fun σ hs hσ aux haux => ?_⟩
  filter_upwards [H σ hs hσ (fun M => aux M + 2) (by fun_prop)] with n ht
  let R : ℕ := 2 ^ ⌈(n : ℝ) ^ ρ⌉₊
  let w := ⌈20 * logb 2 ((n : ℝ) * R)⌉₊
  let s := ⌊(2 : ℝ) ^ ((n : ℝ) ^ σ)⌋₊
  let k := 2 * n - 1
  change ∀ p ≤ R * processors w, ∀ {links free : ℕ}, FreeDiagram p n links free → _ ∧ _
  intro p hp links free F
  have hproc : 2 * p ≤ R * (2 * processors w) := by
    rw [show R * (2 * processors w) = 2 * (R * processors w) by ring]
    omega
  obtain ⟨hc, hw⟩ := ht (2 * p) hproc
  have he := free_pathTicks_le_double F w s k
  change NativeVerifier.pathTicks w s n k (2 * p) + (aux (s + n + w) + 2) ≤ _ at hc
  change pathTicks w s n k p (links + free) + aux (s + n + w) ≤ _ ∧ Fits w _
  refine ⟨by omega, hw.of_le ?_⟩
  change space s n k p + p * k + p + 6 * (k + 1) + s + 2 * n + 2 ≤
    space s n k (2 * p) + (2 * p) * k + 2 * p + 6 * (k + 1) + s + 2 * n + 2
  simp only [space_eq]
  gcongr <;> omega

end Clock

section Butterfly

theorem freeDiagram_start_bounded {w s n p links free : ℕ} (F : FreeDiagram p n links free)
    (ν : Param (n * 2) s n →₀ ℕ) (hnpos : 0 < n)
    (hf : Fits w (space s n (2 * n - 1) p + p * (2 * n - 1) + p +
      6 * ((2 * n - 1) + 1) + s + 2 * n + 2)) (hq : ∀ a, Fits w (ν a)) :
    (start w s n (2 * n - 1) p (links + free) 0
      (freeDiagramInput w (2 * n - 1) F ν)).Bounded w := by
  let k := 2 * n - 1
  have hc : Fits w (space s n k p) := hf.of_le (by dsimp [k]; omega)
  have hn : Fits w n := hf.of_le (by omega)
  have hp : Fits w p := hf.of_le (by omega)
  have hstride : Fits w (6 * (k + 1)) := hf.of_le (by dsimp [k]; omega)
  apply linkedInput_bounded (p := p) 0 _
  · change 0 + 4 * (links + free) ≤ p * (2 * n - 1) * 6
    simpa only [Nat.zero_add] using F.endpoint_tape_le hnpos
  · exact wire_end_fit hc
  · exact hn
  · exact hf.of_le (by omega)
  · exact tailInput_bounded ν _ hp hc hstride hq
      (freeDiagramInput_fits w k F ν hp hn hc hstride hq)

theorem freeDiagram_zero_after {p n links free s : ℕ} (w : ℕ) (F : FreeDiagram p n links free)
    (ν : Param (n * 2) s n →₀ ℕ) (hn : 0 < n) {a : ℕ}
    (ha : adviceLength s n (2 * n - 1) p ≤ a) :
    (start w s n (2 * n - 1) p (links + free) 0
      (freeDiagramInput w (2 * n - 1) F ν)).mem a = 0 := by
  change freeDiagramInput w (2 * n - 1) F ν a = 0
  have he := F.endpoint_tape_le hn
  have hi : ¬ a / 4 < links + free := by unfold adviceLength at ha; omega
  simp only [freeDiagramInput, hi, ↓reduceDIte, inputMemory]
  exact dite_eq_right (Nat.not_lt.mpr ha)

/-- Literal initialization for the unchanged 115-register program on a `FreeDiagram`. -/
theorem exists_freeDiagram_advice {w s n p links free : ℕ} (F : FreeDiagram p n links free)
    (ν : Param (n * 2) s n →₀ ℕ) (hn : 0 < n)
    (hf : Fits w (space s n (2 * n - 1) p + p * (2 * n - 1) + p +
      6 * ((2 * n - 1) + 1) + s + 2 * n + 2)) (hq : ∀ a, Fits w (ν a))
    (clock low : ℕ) (ht : pathTicks w s n (2 * n - 1) p (links + free) ≤ clock) :
    let x := start w s n (2 * n - 1) p (links + free) 0 (freeDiagramInput w (2 * n - 1) F ν)
    ∃ advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w)),
      advice.length = adviceLength s n (2 * n - 1) p ∧ advice.length ≤ clock ∧
      (∀ e ∈ advice, e.1.val < 2 ^ w) ∧ Probe.adviceMemory advice = x.mem ∧
      let high := laneBits (advice.length + clock) low
      advice.length + clock ≤ 2 ^ (high + low) ∧ 2 ^ (high + low) ≤ 4 * max clock (2 ^ low) := by
  intro x
  let m := adviceLength s n (2 * n - 1) p
  have ⟨hs, hclock⟩ := adviceLength_bounds w s n (2 * n - 1) p (links + free)
  have hm : m ≤ 2 ^ w := (hf.of_le (by dsimp [m]; omega) : Fits w m).le
  have hb := (freeDiagram_start_bounded F ν hn hf hq).2
  exact exists_literalAdvice hm (hclock.trans ht) low hb fun _ => freeDiagram_zero_after w F ν hn

/-- The padded butterfly physical network of the unchanged 115-register program for a
`FreeDiagram`. -/
noncomputable def freeCoefficientClock {w s n p links free high low degree : ℕ} {R : Type}
    [CommSemiring R] (F : FreeDiagram p n links free) (ν : Param (n * 2) s n →₀ ℕ)
    (hh : 2 ≤ high) (hd : 2 ≤ degree) (clock : ℕ)
    (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w)))
    (cap : advice.length + clock ≤ 2 ^ (high + low))
    (cmp : RowAdjacency.Family) (control : PublicControl.Family) (alu : ExactArithmetic.Family) :
    (paddedButterflyLevel hh degree).Network R :=
  let x := start w s n (2 * n - 1) p (links + free) 0 (freeDiagramInput w (2 * n - 1) F ν)
  let row := PublicBuses.initialRow (RowAdjacency.busWidth 115 w 0 clock)
    (⟨0, x.regs⟩ : Registers 115)
  paddedButterflyPhysicalNetwork hh hd (Clock.literals high low clock advice)
    (Clock.length_literals advice cap) cmp control alu (Memory.ordinary program) row
    (fun a => (BucketTerminal.haltOne a : R))

/-- The combined wiring-polynomial coefficient (equivalently, the sum over all exterior
assignments `τ`), reduced in `R`, equals the value of `freeCoefficientClock`. -/
theorem free_coeff_cast_eq_coefficientClock {w s n p links free high low degree : ℕ} {R : Type}
    [CommRing R] (F : FreeDiagram p n links free) (ν : Param (n * 2) s n →₀ ℕ)
    (hn : 0 < n) (hh : 2 ≤ high) (hd : 2 ≤ degree) (hop : Fits w operandBound)
    (hf : Fits w (space s n (2 * n - 1) p + p * (2 * n - 1) + p +
      6 * ((2 * n - 1) + 1) + s + 2 * n + 2)) (hq : ∀ a, Fits w (ν a))
    (clock : ℕ) (ht : pathTicks w s n (2 * n - 1) p (links + free) ≤ clock)
    (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w))) (ha : ∀ e ∈ advice, e.1.val < 2 ^ w)
    (cap : advice.length + clock ≤ 2 ^ (high + low))
    (hm : Probe.adviceMemory advice =
      (start w s n (2 * n - 1) p (links + free) 0 (freeDiagramInput w (2 * n - 1) F ν)).mem)
    (cmp : RowAdjacency.Family) (control : PublicControl.Family) (alu : ExactArithmetic.Family) :
    ((wiringPolynomial s F.word).coeff ν : R) =
      (freeCoefficientClock F ν hh hd clock advice cap cmp control alu).value := by
  let x := start w s n (2 * n - 1) p (links + free) 0 (freeDiagramInput w (2 * n - 1) F ν)
  let regs : Registers 115 := ⟨0, x.regs⟩
  let emit := Classical.choice EventOutput.exists_family
  let addr := Classical.choice PublicWiring.exists_address
  let sel := Classical.choice PublicWiring.exists_select
  have hhigh : 0 < high := (by decide : 0 < 2).trans_le hh
  have hb := freeDiagram_start_bounded F ν hn hf hq
  have live : clock ≤ 2 ^ (high + low) := by omega
  have hcount : (wiringPolynomial s F.word).coeff ν =
      ((∑ xs : Fin clock → BinaryChoice.Slot w, Butterfly.Memory.pathWeight high low w clock
        (Butterfly.Memory.ordinary program) regs x.mem Butterfly.Memory.accepts xs : ℕ) : ℤ) := by
    rw [free_coeff_eq_diagram_count F ν hn hf hq clock ht]
    apply congrArg Nat.cast
    unfold traceCount
    apply Finset.sum_congr rfl
    intro xs _
    rw [Butterfly.Memory.ordinary_path hhigh w clock program x xs live hb]
    cases replay w program clock xs (.running ⟨0, x⟩) with
    | none => rfl
    | some y => cases h : y.accepts <;> simp [h]
  have hsum := Butterfly.Memory.sum_native hhigh w clock (Butterfly.Memory.ordinary program)
    regs x.mem Butterfly.Memory.accepts live hb
  have red := Clock.contraction_paths hhigh emit addr sel cmp control alu w _ (operands_fit hop)
    clock regs hb.1 advice ha cap (fun a => (BucketTerminal.haltOne a : R))
  rw [hcount, Int.cast_natCast, hsum, freeCoefficientClock, paddedButterflyPhysicalNetwork_value]
  dsimp only [x, regs] at red ⊢
  rw [red, hm, Nat.cast_list_sum, List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a _
  cases a with
  | none => simp
  | some cfg =>
    cases cfg with
    | mk u cmds => cases u <;> rfl

/-- Selected-claim evaluation directly for `freeCoefficientClock`, with no exterior-bit sum. -/
theorem free_coeff_cast_eq_selectedClaimValues
    {w s n p links free high low degree k digits : ℕ}
    {R Tape I : Type} [CommRing R] [Fintype Tape] [Fintype I]
    {V E : I → Type} [∀ a, Fintype (V a)] [∀ a, Fintype (E a)]
    [∀ a, DecidableEq (V a)] [∀ a, DecidableEq (E a)]
    {src dst : (a : I) → E a → V a} (terminal : (a : I) → WidthNetwork (src a) (dst a) R)
    {Witness : (a : I) → V a → Type} [∀ a v, Finite (Witness a v)]
    (decoder : SelectionDecoder Tape I) (scalar : Fin k → R)
    (test : (a : I) → ((e : E a) → BitString ((terminal a).width e)) →
      (v : V a) → Witness a v → Option (Claim k digits))
    (F : FreeDiagram p n links free) (ν : Param (n * 2) s n →₀ ℕ)
    (hn : 0 < n) (hh : 2 ≤ high) (hd : 2 ≤ degree) (hop : Fits w operandBound)
    (hf : Fits w (space s n (2 * n - 1) p + p * (2 * n - 1) + p +
      6 * ((2 * n - 1) + 1) + s + 2 * n + 2)) (hq : ∀ a, Fits w (ν a))
    (clock : ℕ) (ht : pathTicks w s n (2 * n - 1) p (links + free) ≤ clock)
    (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w))) (ha : ∀ e ∈ advice, e.1.val < 2 ^ w)
    (cap : advice.length + clock ≤ 2 ^ (high + low))
    (hm : Probe.adviceMemory advice =
      (start w s n (2 * n - 1) p (links + free) 0 (freeDiagramInput w (2 * n - 1) F ν)).mem)
    (cmp : RowAdjacency.Family) (control : PublicControl.Family) (alu : ExactArithmetic.Family)
    (split : (freeCoefficientClock F ν hh hd clock advice cap cmp control alu).value =
      ∑ a, (terminal a).value)
    (localValue : ∀ a bits v, (terminal a).tensor v bits = ∑ claim : Claim k digits,
      (multiplicity (test a bits v) claim : R) * ∏ i, scalar i ^ (claim i).val) :
    ((wiringPolynomial s F.word).coeff ν : R) =
      ∑ tape, (decoder.read tape).elim 0 (fun a => (terminal a).claimValue scalar (test a)) := by
  rw [free_coeff_cast_eq_coefficientClock F ν hn hh hd hop hf hq clock ht advice ha cap hm
    cmp control alu, split, decoder.sum_read]
  apply Finset.sum_congr rfl
  intro tape _
  cases decoder.read tape with
  | none => rfl
  | some a => exact (terminal a).value_eq_claimValue scalar (test a) (localValue a)

end Butterfly

end Cslib.Circuits.Arithmetic.ParseTable.RecordWords.NativeLinked

namespace Cslib.WordRAM.Probe.NativeTraceCheck

open Circuits Circuits.Boolean Turing.MultiTapeTM Turing.MultiTapeTM.Universal
open RegisterTrace RegisterTrace.Jobs RegisterTrace.Jobs.Writer
open RegisterTrace.Compiler RegisterTrace.Compiler.PairSweep RegisterTrace.Compiler.VerifierDiagram
open RegisterTrace.Compiler.PublicCount
open RegisterTrace.Compiler.RowAdjacency RegisterTrace.Compiler.PublicBuses
open RegisterTrace.Compiler.EventOutput RegisterTrace.Compiler.PublicClock
open RegisterTrace.Compiler.OutputBuses RegisterTrace.Compiler.PublicWiring
open RegisterTrace.Compiler.LinkerWords
open Circuits.Arithmetic.ParseTable Circuits.Arithmetic.ParseTable.RecordWords
open Circuits.Arithmetic.ParseTable.RecordWords.NativeLinked
open RegisterTrace.Compiler.Butterfly RegisterTrace.Compiler.Butterfly.Clock

/-- The augmented verifier diagram packaged as a `FreeDiagram`: the pinned rectangle diagram plus
its disjoint free exterior sites, with no exterior bit assignment `τ`. -/
noncomputable def augmentedFreeDiagram (emit : EventOutput.Family) (addr : AddressFamily)
    (sel : SelectFamily) (cmp : RowAdjacency.Family) (family : PublicControl.Family)
    (alu : ExactArithmetic.Family) {r : ℕ} (w n t : ℕ) (p : List (Instruction .exact r))
    (s : Registers r) (advice : List (Fin (2 ^ ((w + 1) + 1)) × Fin (2 ^ (w + 1))))
    (dst : Fin 23) (h : WriterFits r (w + 1) n t) (checker processor : Desc)
    (src R : ℕ) (hn : 4096 ≤ n) (hh : 2 * ((delimit (eDesc checker)).length + 1) ≤ n)
    (hp : 16 * (eDesc processor).length + 64 ≤ n) (description : ℕ → ℕ)
    (hcap : (rectangle (augmentedGraphCircuit emit addr sel cmp family alu w n t p s advice dst h)
      checker processor src n R).checkerCount + processorCount (w + 1) n t ≤ R) :
    let C := augmentedGraphCircuit emit addr sel cmp family alu w n t p s advice dst h
    let spec := augmentedExteriorSpec w n t s
    let N := nativeLayout C (rectangle C checker processor src n R).circuitBase
    let inputs :=
      clockWidth (rowWidth r (busWidth r (w + 1) s.pc t)) ((w + 1) + 1) t +
      clockWidth (rowWidth 40 (busWidth 40 (w + 1) 0 (writerTicks (w + 1) n t))) ((w + 1) + 1)
        (writerTicks (w + 1) n t) +
      StreamPipeline.bitCount (w + 1) n t
    FreeDiagram R n
      (2 * (consumerLayout C N.consumers).count + processorCount (w + 1) n t * (n / 8))
      (Fintype.card (spec.Site (inputs + C.size))) where
  diagram :=
    let C := augmentedGraphCircuit emit addr sel cmp family alu w n t p s advice dst h
    let spec := augmentedExteriorSpec w n t s
    let hR := (Nat.le_add_right ..).trans hcap
    pinnedDiagram
      (rectangleDiagram C checker processor src n R (processorCount (w + 1) n t) hn hh hp
        (augmentedReadOutputIndex r (w + 1) n t)
        (augmentedReadOutputIndex_injective r (w + 1) n t) description hcap)
      (rectanglePin spec (by omega) hh hR)
  site :=
    let C := augmentedGraphCircuit emit addr sel cmp family alu w n t p s advice dst h
    let spec := augmentedExteriorSpec w n t s
    let hR := (Nat.le_add_right ..).trans hcap
    (Fintype.equivFin (spec.Site (_ + C.size))).symm.toEmbedding.trans
      (rectangleExteriorSites spec (by omega) hh description hR)
  disjoint := by
    intro i u heq
    have hnot := augmentedExteriorSites_not_linked emit addr sel cmp family alu w n t p s advice
      dst h checker processor src R hn hh hp description hcap ((Fintype.equivFin _).symm i)
    exact hnot ⟨u, heq.symm⟩

/-- Every wiring-record coefficient of the padded augmented verifier family equals, modulo two,
the single `freeCoefficientClock` value of `augmentedFreeDiagram` (no `τ` sum needed). -/
theorem card_wiringRecords_padDiagramFamily_eq_freeCoefficientClock_mod_two
    (emit : EventOutput.Family) (addr : AddressFamily) (sel : SelectFamily)
    (cmp : RowAdjacency.Family) (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    {r : ℕ} (w n t : ℕ) (p : List (Instruction .exact r)) (s : Registers r)
    (adviceV : List (Fin (2 ^ ((w + 1) + 1)) × Fin (2 ^ (w + 1))))
    (dst : Fin 23) (h : WriterFits r (w + 1) n t) (checker processor : Desc)
    (src R : ℕ) (hn : 4096 ≤ n) (hh : 2 * ((delimit (eDesc checker)).length + 1) ≤ n)
    (hp : 16 * (eDesc processor).length + 64 ≤ n) (description : ℕ → ℕ) :
    let C := augmentedGraphCircuit emit addr sel cmp family alu w n t p s adviceV dst h
    let spec := augmentedExteriorSpec w n t s
    let N := nativeLayout C (rectangle C checker processor src n R).circuitBase
    let links := 2 * (consumerLayout C N.consumers).count + processorCount (w + 1) n t * (n / 8)
    let free := Fintype.card (spec.Site (_ + C.size))
    ∀ (hcap : (rectangle C checker processor src n R).checkerCount +
        processorCount (w + 1) n t ≤ R)
      (m : ℕ) (hm : free + links ≤ m) (w0 : Fin R → Fin n → Bool)
      {wc sz high low degree : ℕ} (ν : Param (n * 2) sz n →₀ ℕ)
      (hhigh : 2 ≤ high) (hdeg : 2 ≤ degree),
      Fits wc operandBound →
      Fits wc (NativeVerifier.space sz n (2 * n - 1) R + R * (2 * n - 1) + R +
        6 * ((2 * n - 1) + 1) + sz + 2 * n + 2) →
      (∀ a, Fits wc (ν a)) →
      ∀ (clock : ℕ), pathTicks wc sz n (2 * n - 1) R (links + free) ≤ clock →
      ∀ (adviceC : List (Fin (2 ^ (wc + 1)) × Fin (2 ^ wc))),
      (∀ e ∈ adviceC, e.1.val < 2 ^ wc) →
      ∀ (cap : adviceC.length + clock ≤ 2 ^ (high + low)),
      let F := augmentedFreeDiagram emit addr sel cmp family alu w n t p s adviceV dst h
        checker processor src R hn hh hp description hcap
      Probe.adviceMemory adviceC =
        (start wc sz n (2 * n - 1) R (links + free) 0 (freeDiagramInput wc (2 * n - 1) F ν)).mem →
      ∀ (cmpC : RowAdjacency.Family) (controlC : PublicControl.Family)
        (aluC : ExactArithmetic.Family),
      let Dg := verifierDiagram spec hn hh hp
        (augmentedReadOutputIndex r (w + 1) n t) (augmentedReadOutputIndex_injective r (w + 1) n t)
        description hcap
      ((wiringRecords sz (padDiagramFamily Dg hm w0) ν).card : ZMod 2) =
        (freeCoefficientClock (R := ZMod 2) F ν hhigh hdeg clock adviceC cap
          cmpC controlC aluC).value := by
  intro C spec N links free hcap m hm w0 wc sz high low degree ν hhigh hdeg hop hf hq clock ht
    adviceC ha cap F hmem cmpC controlC aluC Dg
  have hpos : 0 < n / 8 := Nat.div_pos (by omega) (by decide)
  have hcount : 0 < processorCount (w + 1) n t := by
    unfold processorCount
    exact Nat.div_pos (Nat.le_add_left _ _) hpos
  have hL : 1 ≤ links := by
    have := Nat.mul_pos hcount hpos
    dsimp [links]
    omega
  rw [card_wiringRecords_padDiagramFamily_mod_two Dg (le_add_left hL) hm w0 sz ν]
  have hrec := card_wiringRecords_freeWord F ν
  rw [← free_coeff_cast_eq_coefficientClock (R := ZMod 2) F ν (by omega) hhigh hdeg hop hf hq
    clock ht adviceC ha cap hmem cmpC controlC aluC, wiringPolynomial,
    coeff_contraction_eq_card_records, Int.cast_natCast, hrec]
  unfold Dg verifierDiagram F augmentedFreeDiagram
  rfl

end Cslib.WordRAM.Probe.NativeTraceCheck

end
