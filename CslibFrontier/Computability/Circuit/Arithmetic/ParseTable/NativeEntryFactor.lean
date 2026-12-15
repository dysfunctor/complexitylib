/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.RawColumn
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.TorusEntryCount
import CslibFrontier.Computability.WordRAM.FlatEndpoint

/-!
# The unweighted native entry factor

At any sufficiently large public clock, the native entry block has one completed
trace per Cartier choice. Ordinary instruction slots, load claims, and the halted
suffix use the unique consistent padding.
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable

open FiniteField.Laurent

open Cslib.WordRAM Cslib.WordRAM.RegisterTrace.BinaryChoice
open Cslib.BitString Cslib.Probability CartierRow Turing.MultiTapeTM

/-- The Boolean terminal observation for an isolated entry calculation. -/
@[expose] def entryAccepted {r : ℕ} : RandCfg r → Bool
  | .halted v _ => decide (v = 1)
  | _ => false

/-- The integer count of verified native public traces that halt with entry acceptance. -/
@[expose] def completedEntryCount {r : ℕ} (w t : ℕ) (p : WordRAM.Program .exact r)
    (x : Data r) : ℕ :=
  ∑ slots : Fin t → Slot w,
    (replay w p t slots (.running ⟨0, x⟩)).elim 0 (fun c => (entryAccepted c).toNat)

/-- A single accepting choice of all public slots for the compiled entry factor. -/
abbrev CompletedEntryChoice {r : ℕ} (w t : ℕ) (p : WordRAM.Program .exact r)
    (x : Data r) :=
  {slots : Fin t → Slot w //
    ((replay w p t slots (.running ⟨0, x⟩)).map entryAccepted).getD false = true}

/-- The accepted public slots carry no weights and give the integer completed trace count. -/
theorem card_completedEntryChoice {r : ℕ} (w t : ℕ) (p : WordRAM.Program .exact r)
    (x : Data r) : Nat.card (CompletedEntryChoice w t p x) = completedEntryCount w t p x := by
  classical
  rw [CompletedEntryChoice, Nat.card_eq_fintype_card, Fintype.card_subtype, completedEntryCount]
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro slots _
  cases replay w p t slots (.running ⟨0, x⟩) with
  | none => simp
  | some y => cases hy : entryAccepted y <;> simp [hy]

private theorem sum_toNat_eq_count {α : Type*} (xs : List α) (f : α → Bool) :
    (xs.map (fun a => (f a).toNat)).sum = (xs.map f).count true := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : f x <;> simp [h, ih, Nat.add_comm]

/-- The checked public slot count equals the expanded list count of successful native runs. -/
theorem completedEntryCount_eq {r : ℕ} {w t : ℕ} {p : WordRAM.Program .exact r} {x : Data r}
    (hx : x.Bounded w) :
    completedEntryCount w t p x =
      ((paths w p t (.running ⟨0, x⟩)).map entryAccepted).count true := by
  rw [completedEntryCount, sum_replay w p t (.running ⟨0, x⟩) hx, sum_toNat_eq_count]

variable {ι k : Type*} [Fintype ι] [DecidableEq ι] [Field k] [Finite k] {p a b : ℕ}
  [Fact p.Prime] [CharP k p] [Algebra (ZMod p) k]

/-- The Cartier entry factor is the unweighted count of the fully checked, padded public
traces of the compiled native program. -/
theorem exists_completed_torusEntry_cartier_path :
    ∃ (r : ℕ) (program : List GuessFrame.Pin → ℕ → WordRAM.Program .exact (r + 4)) (T L : ℕ → ℕ),
      PolynomiallyBounded T ∧ PolynomiallyBounded L ∧ (∀ n, n + 1 ≤ L n) ∧
      (∀ pins start, (program pins start).length ≤ 4 * pins.length + (program [] 0).length) ∧
      ∀ {ι k : Type*} [Fintype ι] [DecidableEq ι] [Field k] [Finite k] {p a b : ℕ}
        [Fact p.Prime] [CharP k p] [Algebra (ZMod p) k] {c I M : ℕ}
        (addr : TorusEntryAddresses c I M (Nat.clog 2 a)) (e : Option ι ≃ Fin c)
        (B : Module.Basis (Fin a) (ZMod p) k) (u S H W : ℕ)
        (V : Module.Basis (Fin b) (ZMod p) (EvaluationField k p ((p ^ u - 1) * S)))
        (g : ι → MvPolynomial (Option ι) k) (i j : Index ι (Fin a) H) (μ : Option ι → ℕ)
        (code : List (ArithOp ℕ × List ℕ) × List ℕ) (read : ℕ → Bool)
        (w start t : ℕ) (x : Data (r + 4)),
        let fixed := publicTorusEntryOfGuesses e B u S H W I M V i j μ
          (fun _ _ _ => false) code (fun _ => false)
        let axis := torusEntryAxis (k := k) (p := p) e u S H I M i j μ
        let s := Nat.clog 2 p
        let pins := (addr.layout axis b s).nativePins fixed torusReadOrDraw
        let n := pins.length
        addr.Reads axis fixed read → 2 * H < 2 ^ I → (∀ l, μ l < 2 ^ M) →
        (∀ z guess, (rawTorusEntryOfIndices e B u S H W V i j μ z code guess).accepts =
          decide (guess < polynomialEntryThreshold B u S H g (fun l => (μ l : ℤ)) i j z)) →
        Fits w (start + L n) → x.Bounded w → T n ≤ t →
        (∀ z, GuessFrame.Pin.read z ∈ pins → z < start ∧ x.mem z = (read z).toNat) →
        completedEntryCount w t (program pins start) x =
          Nat.card (BinaryPolynomialEntryChoices B u S H V g (fun l => (μ l : ℤ)) i j) := by
  obtain ⟨r, code, out, T, L, hT, hL, hLmin, hSize, hRun⟩ :=
    exists_torusEntry_cartier_path
  refine ⟨r, fun pins start => (code pins start).program out,
    fun n => T n + 1, L, by fun_prop, hL, hLmin, ?_, ?_⟩
  · intro pins start
    simpa only [Code.length_program, Nat.add_assoc] using Nat.add_le_add_right (hSize pins start) 1
  intro ι k _ _ _ _ p a b _ _ _ c I M addr e B u S H W V g i j μ circuit read w start t x
    fixed axis s pins n hRead hI hM hCircuit hFit hx ht hMem
  obtain ⟨law, hLaw, hDepth, hTrue⟩ :=
    hRun addr e B u S H W V g i j μ circuit read w start x hRead hI hM hCircuit hFit hMem
  have hCount := hLaw.program_count hDepth out ht entryAccepted (by intro y _; rfl) true
  rw [hTrue, ENNReal.div_mul_cancel (by simp) (by simp)] at hCount
  rw [completedEntryCount_eq hx]
  exact_mod_cast hCount

/-- Size of a public frame from the box and field dimensions and the encoded circuit size. -/
@[expose] def torusEntryFrameBound
    (prime baseDim auxDim axes powers coord monomial box circuit : ℕ) : ℕ :=
  let P := Nat.clog 2 prime
  let C := auxDim * (2 * P + 1)
  let A := axes * (2 * (box + 4 * coord + 2 * monomial + C + 1) + 1)
  11 + 3 * P + 2 * powers + 2 * A + 2 * C + 4 * (baseDim * (2 * C + 1)) +
    4 * Nat.clog 2 baseDim + 2 * circuit

/-- A single compiled program and clock suffice for a whole Cartesian box of entries.
The box coordinates are supplied in the packed prefix. The program, clock and scratch
bounds depend only on the advice dimensions, including the common circuit's code length. -/
theorem exists_fixed_completed_torusEntry :
    ∃ overhead C d : ℕ,
      ∀ {ι k : Type*} [Fintype ι] [DecidableEq ι] [Field k] [Finite k]
        {p a b : ℕ} [Fact p.Prime] [CharP k p] [Algebra (ZMod p) k] {c : ℕ}
        (e : Option ι ≃ Fin c) (B : Module.Basis (Fin a) (ZMod p) k) (u S H W I M L base : ℕ)
        (V : Module.Basis (Fin b) (ZMod p) (EvaluationField k p ((p ^ u - 1) * S)))
        (g : ι → MvPolynomial (Option ι) k) (_seed : Index ι (Fin a) H)
        (code : List (ArithOp ℕ × List ℕ) × List ℕ),
        2 * H < 2 ^ I → L < 2 ^ M →
        (∀ (i j : Index ι (Fin a) H) μ z guess,
          (rawTorusEntryOfIndices e B u S H W V i j μ z code guess).accepts =
            decide (guess < polynomialEntryThreshold B u S H g (fun l => (μ l : ℤ)) i j z)) →
        let q := p ^ u
        let units := Nat.card (EvaluationField k p ((q - 1) * S))ˣ
        let box := 13 * (Nat.clog 2 (q + (q - 1) * S + units + 2 * H + L) + 1) + 6
        let nMax := torusEntryFrameBound p a b c W I M box
          (Circuit.encCode (ArithOp.encoding encNat) code).length
        let start := base + 2 * Nat.clog 2 a + c * (2 * I + M)
        let addr := TorusEntryAddresses.packed c I M (Nat.clog 2 a) base
        ∃ (r : ℕ) (program : WordRAM.Program .exact r) (clock span : ℕ),
          program.length ≤ overhead + 4 * nMax ∧ clock ≤ C * (nMax + 1) ^ d ∧
          span ≤ C * (nMax + 1) ^ d ∧
          ∀ (i j : Index ι (Fin a) H) (μ : Option ι → ℕ) (read : ℕ → Bool)
            (w t : ℕ) (x : Data r),
            let fixed := publicTorusEntryOfGuesses e B u S H W I M V i j μ
              (fun _ _ _ => false) code (fun _ => false)
            let axis := torusEntryAxis (k := k) (p := p) e u S H I M i j μ
            let pins := (addr.layout axis b (Nat.clog 2 p)).nativePins fixed torusReadOrDraw
            (∀ l, μ l ≤ L) → addr.Reads axis fixed read → x.Bounded w →
            Fits w (start + span) → clock ≤ t →
            (∀ z, GuessFrame.Pin.read z ∈ pins → x.mem z = (read z).toNat) →
            Nat.card (CompletedEntryChoice w t program x) =
              Nat.card (BinaryPolynomialEntryChoices B u S H V g (fun l => (μ l : ℤ)) i j) := by
  obtain ⟨r, compile, T, U, hT, hU, _, hSize, hRun⟩ :=
    exists_completed_torusEntry_cartier_path
  obtain ⟨C, d, hbound⟩ := exists_timeSpace_bound hT hU
  refine ⟨(compile [] 0).length, C, d, ?_⟩
  intro ι k _ _ _ _ p a b _ _ _ c e B u S H W I M L base V g seed code hI hL hCode
    q units box nMax start addr
  let makePins (i j : Index ι (Fin a) H) (μ : Option ι → ℕ) :=
    let fixed := publicTorusEntryOfGuesses e B u S H W I M V i j μ
      (fun _ _ _ => false) code (fun _ => false)
    let axis := torusEntryAxis (k := k) (p := p) e u S H I M i j μ
    (addr.layout axis b (Nat.clog 2 p)).nativePins fixed torusReadOrDraw
  let pins₀ := makePins seed seed (fun _ => 0)
  let n₀ := pins₀.length
  have hn : n₀ ≤ nMax := by
    change (makePins seed seed (fun _ => 0)).length ≤ nMax
    rw [addr.nativePins_length_eq e B u S H W V seed seed (fun _ => 0) code
      (fun _ _ _ => false) (fun _ => false)]
    apply length_publicTorusEntryOfGuesses_le (Q := box)
    intro l
    exact length_entryCoordinateOfIndices_le q S units H L seed seed
      (fun _ => 0) (fun _ => Nat.zero_le _) l
  obtain ⟨ht, hu⟩ := hbound hn
  refine ⟨r + 4, compile pins₀ start, T n₀, U n₀, ?_, ht, hu, ?_⟩
  · have h := hSize pins₀ start
    omega
  intro i j μ read w t x fixed axis pins hμ hRead hx hFit hClock hMem
  have hPins : pins = pins₀ := addr.nativePins_eq e B u S H W V code i j seed seed μ (fun _ => 0)
  have hFit' : Fits w (start + U pins.length) := by rwa [hPins]
  have hClock' : T pins.length ≤ t := by rwa [hPins]
  have hMem' (z) (hz : GuessFrame.Pin.read z ∈ pins) : z < start ∧ x.mem z = (read z).toNat :=
    ⟨(TorusEntryAddresses.packed_read_bounds base z axis fixed hz).2, hMem z hz⟩
  have h := hRun addr e B u S H W V g i j μ code read w start t x hRead hI
    (fun l => (hμ l).trans_lt hL) (hCode i j μ) hFit' hx hClock' hMem'
  rw [card_completedEntryChoice, ← hPins]
  exact h

end Cslib.Circuits.Arithmetic.ParseTable

end
