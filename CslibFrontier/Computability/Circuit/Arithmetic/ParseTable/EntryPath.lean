/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.EntryPipeline
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.PublicTorusPins
public import CslibFrontier.Computability.WordRAM.Randomized.GuessFrame.Pipeline
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Uniform

/-!
# The native torus entry acceptance law

A precompiled mixed template reads shared caller words and draws independent binary words.
Its deterministic continuation performs the entry comparison inside the same reservation.
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable

open Cslib.WordRAM Cslib.Probability Turing.MultiTapeTM
open Cslib.WordRAM.RegisterTrace.BinaryChoice

/-- The mixed frame writer followed by the checked exact native calculation has the
Boolean law induced by its independent ordered guesses. Every copied word comes from the
caller's prefix. Both parts together preserve every cell outside the entry reservation. -/
theorem exists_publicTorusEntry_path :
    ∃ (r : ℕ) (code : List GuessFrame.Pin → ℕ → Code .exact (r + 4)) (out : Fin (r + 4))
        (T S : ℕ → ℕ),
      PolynomiallyBounded T ∧ PolynomiallyBounded S ∧ (∀ n, n + 1 ≤ S n) ∧
      (∀ pins start, (code pins start).size ≤ 4 * pins.length + (code [] 0).size) ∧
      ∀ (pins : List GuessFrame.Pin)
        (entry : (Fin (GuessFrame.choiceCount pins) → Fin 2) → PublicTorusEntry)
        (w start : ℕ) (x : Data (r + 4)),
        let n := pins.length
        Fits w (start + S n) →
        (∀ p, GuessFrame.Pin.read p ∈ pins → p < start) →
        (∀ bits, GuessFrame.wordsOfPins pins (List.ofFn bits) x.mem =
          (encPublicTorusEntry (entry bits)).map Bool.toNat) →
        ExecRandLaw w (code pins start) x
          (fun y => ∀ j, j < start ∨ start + S n ≤ j → y.mem j = x.mem j)
          (T n) (GuessFrame.choiceCount pins) (fun y => decide (y.regs out = 1))
          ((PMF.uniformOfFintype (Fin (GuessFrame.choiceCount pins) → Fin 2)).map
            fun bits => (entry bits).raw.accepts) ∧
        AtDepth (GuessFrame.choiceCount pins) (codeComp w (code pins start) x) := by
  apply exists_mixedFrameBool_path encPublicTorusEntry (fun a => a.raw.accepts)
  obtain ⟨r, code, out, T, S, _, hT, hS, _, hSmin, hSize, hRun⟩ :=
    exists_publicTorusEntry_pipeline
  refine ⟨r, code, out, T, S, hT, hS, hSmin, hSize, ?_⟩
  intro a w start x input n hfit hmem
  obtain ⟨y, hy, hOut, _, hKeep⟩ := hRun a w start x hfit hmem
  exact ⟨y, hy, hOut, hKeep⟩

/-- With distinct labels for the fresh guess bits, the symbolic torus layout itself supplies
all the serialization premises of the native path from the compressor's shared prefix. -/
theorem exists_publicTorusEntry_layout_path :
    ∃ (r : ℕ) (code : List GuessFrame.Pin → ℕ → Code .exact (r + 4)) (out : Fin (r + 4))
        (T S : ℕ → ℕ),
      PolynomiallyBounded T ∧ PolynomiallyBounded S ∧ (∀ n, n + 1 ≤ S n) ∧
      (∀ pins start, (code pins start).size ≤ 4 * pins.length + (code [] 0).size) ∧
      ∀ {σ : Type} (layout : PublicTorusLayout σ) (fixed : PublicTorusEntry)
        (source : σ → GuessFrame.Pin) (v : σ → Bool) (w start : ℕ) (x : Data (r + 4)),
        let pins := layout.nativePins fixed source
        let n := pins.length
        let Bits := Fin (GuessFrame.choiceCount pins) → Fin 2
        Fits w (start + S n) →
        (∀ label p, source label = .read p → p < start) →
        (∀ label, match source label with
          | .literal b => v label = b
          | .read p => x.mem p = (v label).toNat
          | .choose => True) →
        (layout.choiceLabels fixed source).Nodup →
        ∃ assign : Bits → σ → Bool,
          (∀ bits label, source label ≠ .choose → assign bits label = v label) ∧
          (∀ bits, layout.choices fixed source (assign bits) = List.ofFn bits) ∧
          ExecRandLaw w (code pins start) x
            (fun y => ∀ j, j < start ∨ start + S n ≤ j → y.mem j = x.mem j)
            (T n) (GuessFrame.choiceCount pins) (fun y => decide (y.regs out = 1))
            ((PMF.uniformOfFintype Bits).map
              fun bits => (layout.read fixed (assign bits)).raw.accepts) ∧
          AtDepth (GuessFrame.choiceCount pins) (codeComp w (code pins start) x) := by
  classical
  obtain ⟨r, code, out, T, S, hT, hS, hSmin, hSize, hRun⟩ := exists_publicTorusEntry_path
  refine ⟨r, code, out, T, S, hT, hS, hSmin, hSize, ?_⟩
  intro σ layout fixed source v w start x pins n Bits hfit hread hmem hnd
  choose assign hkeep hchoices using layout.exists_choice_assignment fixed source v hnd
  refine ⟨assign, hkeep, hchoices, hRun pins (fun bits => layout.read fixed (assign bits))
    w start x hfit ?_ ?_⟩
  · intro p hp
    change GuessFrame.Pin.read p ∈
      (layout.pins fixed).map (Sum.elim source GuessFrame.Pin.literal) at hp
    obtain ⟨s, _, hs⟩ := List.mem_map.mp hp
    cases s with
    | inl l => exact hread l p hs
    | inr b => cases hs
  · intro bits
    rw [← hchoices bits]
    apply layout.wordsOfPins_eq
    intro label
    have hv := hmem label
    cases hs : source label with
    | literal b =>
      rw [hkeep bits label (by simp [hs])]
      simpa only [hs] using hv
    | read p =>
      rw [hkeep bits label (by simp [hs])]
      simpa only [hs] using hv
    | choose => trivial

/-- The entry read from the caller's boxed words and the ordered geometric guess bits. -/
@[expose] def TorusEntryAddresses.entry {c I M A : ℕ} (addr : TorusEntryAddresses c I M A)
    (axis : Fin c → PublicTorusAxis) (fixed : PublicTorusEntry) (b k : ℕ) (read : ℕ → Bool)
    (bits : Fin (c * (b * k) + k) → Fin 2) : PublicTorusEntry :=
  (addr.layout axis b k).read fixed
    (Sum.elim read fun s => decide ((bits ((torusDrawOrder c b k).symm s)).val = 1))

/-- The native entry accepts according to the rectangular torus guess box and the final
comparison guess. The compressor may supply arbitrary remaining words outside the reservation. -/
theorem exists_publicTorusEntry_address_path :
    ∃ (r : ℕ) (code : List GuessFrame.Pin → ℕ → Code .exact (r + 4)) (out : Fin (r + 4))
        (T S : ℕ → ℕ),
      PolynomiallyBounded T ∧ PolynomiallyBounded S ∧ (∀ n, n + 1 ≤ S n) ∧
      (∀ pins start, (code pins start).size ≤ 4 * pins.length + (code [] 0).size) ∧
      ∀ {c I M A : ℕ} (addr : TorusEntryAddresses c I M A) (axis : Fin c → PublicTorusAxis)
        (fixed : PublicTorusEntry) (b k w start : ℕ) (x : Data (r + 4)) (read : ℕ → Bool),
        let pins := (addr.layout axis b k).nativePins fixed torusReadOrDraw
        let n := pins.length
        Fits w (start + S n) →
        (∀ p, GuessFrame.Pin.read p ∈ pins → p < start ∧ x.mem p = (read p).toNat) →
        ExecRandLaw w (code pins start) x
          (fun y => ∀ j, j < start ∨ start + S n ≤ j → y.mem j = x.mem j)
          (T n) (c * (b * k) + k) (fun y => decide (y.regs out = 1))
          ((PMF.uniformOfFintype (Fin (c * (b * k) + k) → Fin 2)).map
            fun bits => (addr.entry axis fixed b k read bits).raw.accepts) ∧
        AtDepth (c * (b * k) + k) (codeComp w (code pins start) x) := by
  obtain ⟨r, code, out, T, S, hT, hS, hSmin, hSize, hRun⟩ := exists_publicTorusEntry_path
  refine ⟨r, code, out, T, S, hT, hS, hSmin, hSize, ?_⟩
  intro c I M A addr axis fixed b k w start x read pins n hfit hread
  let layout := addr.layout axis b k
  let R := c * (b * k) + k
  have hLen : GuessFrame.choiceCount pins = R := addr.choiceCount_layout axis fixed b k
  let e := Equiv.arrowCongr (finCongr hLen) (Equiv.refl (Fin 2))
  let entry := addr.entry axis fixed b k read
  have hw (bits : Fin (GuessFrame.choiceCount pins) → Fin 2) :
      GuessFrame.wordsOfPins pins (List.ofFn bits) x.mem =
        (encPublicTorusEntry (entry (e bits))).map Bool.toNat := by
    let v : ℕ ⊕ TorusDrawBit c b k → Bool := Sum.elim read
      (fun s => decide (((e bits) ((torusDrawOrder c b k).symm s)).val = 1))
    have hList : List.ofFn (e bits) = List.ofFn bits := (List.ofFn_congr hLen bits).symm
    have hChoice := addr.choices_layout axis fixed b k v (e bits) (by
      intro j
      simp only [v, Sum.elim_inr, Equiv.symm_apply_apply])
    rw [← hList, ← hChoice]
    apply layout.wordsOfPins_eq_of_mem
    intro label hl
    cases label with
    | inr bit => trivial
    | inl p =>
      have hp : GuessFrame.Pin.read p ∈ pins := List.mem_map.mpr ⟨.inl (.inl p), hl, rfl⟩
      exact (hread p hp).2
  have h := hRun pins (entry ∘ e) w start x hfit (fun p hp => (hread p hp).1) hw
  have hlaw : (PMF.uniformOfFintype (Fin (GuessFrame.choiceCount pins) → Fin 2)).map
      (fun bits => (entry (e bits)).raw.accepts) =
      (PMF.uniformOfFintype (Fin R → Fin 2)).map (fun bits => (entry bits).raw.accepts) := by
    rw [← PMF.uniformOfFintype_map_equiv e, PMF.map_comp]
    rfl
  have hLaw := h.1.congr_law hlaw
  exact ⟨by simpa only [hLen] using hLaw, by simpa only [hLen] using h.2⟩

/-- The native Boolean law recovers the number of accepted binary words when multiplied
by the size of the full guess box. An equivalence can identify those words with the
Cartier entry choices supplied by the algebraic evaluator theorem. -/
theorem uniformEntry_accept_mass {n : ℕ} (entry : (Fin n → Fin 2) → PublicTorusEntry)
    {α : Type*} [Fintype α] (e : {bits // (entry bits).raw.accepts = true} ≃ α) :
    ((PMF.uniformOfFintype (Fin n → Fin 2)).map (fun bits => (entry bits).raw.accepts)) true =
      (Fintype.card α : ENNReal) / 2 ^ n := by
  rw [PMF.uniformOfFintype_map_apply, Nat.card_eq_fintype_card, Fintype.card_congr e]
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]

end Cslib.Circuits.Arithmetic.ParseTable

end
