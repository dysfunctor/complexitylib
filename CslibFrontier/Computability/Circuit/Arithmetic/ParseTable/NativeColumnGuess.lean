/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.BinaryColumn
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeBoundaryDescription
public import CslibFrontier.Computability.WordRAM.BoundedWordScan
public import CslibFrontier.Computability.WordRAM.Randomized.GuessFrame.PackedWords.Checked
import CslibFrontier.Computability.WordRAM.ExactNotation
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import Mathlib.Tactic.FinCases

/-!
# Native validation of the Section 19 column guesses

The source index and its dense exponent are guessed in a consecutive native
word array. Three scans check the time coordinate, basis index and remaining
coordinates. A fourth uses a remaining budget to check the total degree.
-/

@[expose] public section

namespace Cslib.Circuits.Arithmetic.ParseTable.NativeColumnGuess

open Cslib.WordRAM CartierRow Cslib.WordRAM.GuessFrame
open Cslib.WordRAM.ArrayCopySum (wordSum)
open scoped BigOperators

/-- The actual packed row followed by its dense exponent. -/
def words (h : ℕ) : ℕ := h + 2 + h

/-- The physical checks on both components of the active guess. -/
def Valid (h b H L base : ℕ) (mem : ℕ → ℕ) : Prop :=
  ValidIndexWords h b H (fun j => mem (base + j.val)) ∧
    wordSum mem (base + (h + 2)) h ≤ L

/-- The four disjoint scan register banks. -/
def bank (stage : Fin 4) (j : Fin 8) : Fin 32 := finProdFinEquiv (stage, j)

/-- A scan bank is injective. -/
theorem bank_injective (stage : Fin 4) : (bank stage).Injective :=
  fun _ _ h => congrArg Prod.snd (finProdFinEquiv.injective h)

private theorem bank_ne {stage next : Fin 4} (h : stage ≠ next) (i j : Fin 8) :
    bank stage i ≠ bank next j :=
  fun he => h (congrArg Prod.fst (finProdFinEquiv.injective he))

/-- Result register of the complete native checker. -/
abbrev verdict : Fin 32 := bank 0 BoundedWordScan.Reg.verdict

/-- Combine the four Boolean registers into the exported verdict. -/
def finish : Code .exact 32 :=
  .seq (.op (.exactBin .and verdict verdict (bank 1 BoundedWordScan.Reg.verdict)))
    (.seq (.op (.exactBin .and verdict verdict (bank 2 BoundedWordScan.Reg.verdict)))
      (.op (.exactBin .and verdict verdict (bank 3 BoundedWordScan.Reg.verdict))))

/-- The fixed program checking all row fields followed by the degree budget. -/
def code : Code .exact 32 :=
  .seq (BoundedWordScan.boundCode.rename (bank 0))
    (.seq (BoundedWordScan.boundCode.rename (bank 1))
      (.seq (BoundedWordScan.boundCode.rename (bank 2))
        (.seq (BoundedWordScan.sumCode.rename (bank 3)) finish)))

/-- The four initial bank states for the shifted time exponent, basis index,
ordinary coordinates, and dense exponent. -/
def stages (h b H L base : ℕ) (mem : ℕ → ℕ) : Fin 4 → Data 8 := ![
  BoundedWordScan.initial base 1 (2 * H) mem,
  BoundedWordScan.initial (base + 1) 1 (b - 1) mem,
  BoundedWordScan.initial (base + 2) h H mem,
  BoundedWordScan.initial (base + (h + 2)) h L mem ]

/-- Initialize the checker from the public bounds and the physical guess base. -/
def initial (h b H L base : ℕ) (mem : ℕ → ℕ) : Data 32 :=
  ⟨fun j => let pos := (finProdFinEquiv : Fin 4 × Fin 8 ≃ Fin 32).symm j
    (stages h b H L base mem pos.1).regs pos.2, mem⟩

/-- Deterministic read and verification ticks. -/
def ticks (h : ℕ) : ℕ := 17 * h + 39

private theorem scan_initial_bounded {w base count limit : ℕ} (mem : ℕ → ℕ)
    (hspan : Fits w (base + count)) (hlimit : Fits w limit) (hmem : ∀ j, Fits w (mem j)) :
    (BoundedWordScan.initial base count limit mem).Bounded w :=
  BoundedWordScan.initial_bounded mem (hspan.of_le (Nat.le_add_right base count))
    (hspan.of_le (Nat.le_add_left count base)) hlimit hmem

private theorem initial_view (h b H L base : ℕ) (mem : ℕ → ℕ) (stage : Fin 4) :
    (initial h b H L base mem).comap (bank stage) = stages h b H L base mem stage :=
  Data.ext (funext fun _ => by simp only [Data.comap_regs, initial, bank, Equiv.symm_apply_apply])
    (by fin_cases stage <;> rfl)

/-- The initialized bounds and every address of the guess fit the machine width. -/
theorem initial_bounded {w h b H L base : ℕ} (mem : ℕ → ℕ)
    (hw : Fits w (base + words h)) (hH : Fits w (2 * H)) (hb : b ≤ 2 ^ w)
    (hbpos : 0 < b) (hL : Fits w L) (hm : ∀ j, Fits w (mem j)) :
    (initial h b H L base mem).Bounded w := by
  have hbase (st : Fin 4) : (stages h b H L base mem st).Bounded w := by
    unfold words at hw
    fin_cases st
    · exact scan_initial_bounded mem (hw.of_le (by omega)) hH hm
    · exact scan_initial_bounded mem (hw.of_le (by omega))
        (by change b - 1 < _; omega) hm
    · exact scan_initial_bounded mem (hw.of_le (by omega)) (hH.of_le (by omega)) hm
    · exact scan_initial_bounded mem (by simpa only [Nat.add_assoc] using hw) hL hm
  refine ⟨fun j => ?_, hm⟩
  let pos := (finProdFinEquiv : Fin 4 × Fin 8 ≃ Fin 32).symm j
  exact (hbase pos.1).1 pos.2

private theorem rename_scan {w T : ℕ} {c : Code .exact 8} {x : Data 32} {q : Fin 4}
    {P : ℕ → Prop} (h : ∃ y, ExecWithin w c (x.comap (bank q)) y T ∧ y.mem = x.mem ∧
      P (y.regs BoundedWordScan.Reg.verdict)) :
    ∃ z, ExecWithin w (c.rename (bank q)) x z T ∧ z.mem = x.mem ∧
      P (z.regs (bank q BoundedWordScan.Reg.verdict)) ∧
      ∀ q' ≠ q, z.comap (bank q') = x.comap (bank q') := by
  obtain ⟨z, hz, ⟨hm, hp⟩, hf⟩ := ExecWithin.rename_post (x := x)
    (Q := fun y => y.mem = x.mem ∧ P (y.regs BoundedWordScan.Reg.verdict)) (bank_injective q) h
  exact ⟨z, hz, hm, hp, fun q' hne =>
    Data.ext (funext fun j => hf _ fun i => bank_ne hne.symm i j) hm⟩

open Classical in
private theorem bound_bank {w base count limit : ℕ} (x : Data 32) (q : Fin 4)
    (hview : x.comap (bank q) = BoundedWordScan.initial base count limit x.mem)
    (hspan : Fits w (base + count)) (hlimit : Fits w limit) (hmem : ∀ j, Fits w (x.mem j))
    (h1 : Fits w 1) :
    ∃ z, ExecWithin w (BoundedWordScan.boundCode.rename (bank q)) x z (7 * count + 5) ∧
      z.mem = x.mem ∧ z.regs (bank q BoundedWordScan.Reg.verdict) =
        (decide (∀ j < count, x.mem (base + j) ≤ limit)).toNat ∧
      ∀ q' ≠ q, z.comap (bank q') = x.comap (bank q') := by
  obtain ⟨y, hy, hm, -, -, -, hv, -⟩ := BoundedWordScan.bound_exec (x.comap (bank q))
    (by rw [hview]; rfl) (by rw [hview]; rfl) (by rw [hview]; rfl)
    hspan hlimit (fun _ _ => hmem _) h1
  exact rename_scan (P := fun v => v = _) ⟨y, hy, hm, hv⟩

open Classical in
private theorem sum_bank {w base count limit : ℕ} (x : Data 32) (q : Fin 4)
    (hview : x.comap (bank q) = BoundedWordScan.initial base count limit x.mem)
    (hspan : Fits w (base + count)) (hL : Fits w limit) (hmem : ∀ j, Fits w (x.mem j))
    (h1 : Fits w 1) :
    ∃ z, ExecWithin w (BoundedWordScan.sumCode.rename (bank q)) x z (8 * count + 5) ∧
      z.mem = x.mem ∧ z.regs (bank q BoundedWordScan.Reg.verdict) =
        (decide (wordSum x.mem base count ≤ limit)).toNat ∧
      ∀ q' ≠ q, z.comap (bank q') = x.comap (bank q') := by
  obtain ⟨y, hy, hm, -, -, -, hv, -⟩ := BoundedWordScan.sum_exec_remaining (x.comap (bank q))
    (by rw [hview]; rfl) (by rw [hview]; rfl) (by rw [hview]; rfl)
    hspan hL (fun _ _ => hmem _) h1
  exact rename_scan (P := fun v => v = _) ⟨y, hy, hm, hv⟩

private theorem bool_and (a b : Bool) : a.toNat &&& b.toNat = (a && b).toNat := by
  cases a <;> cases b <;> rfl

private theorem finish_exec {w : ℕ} (x : Data 32) (a b c d : Bool) (h1 : Fits w 1)
    (ha : x.regs (bank 0 BoundedWordScan.Reg.verdict) = a.toNat)
    (hb : x.regs (bank 1 BoundedWordScan.Reg.verdict) = b.toNat)
    (hc : x.regs (bank 2 BoundedWordScan.Reg.verdict) = c.toNat)
    (hd : x.regs (bank 3 BoundedWordScan.Reg.verdict) = d.toNat) :
    ∃ y, ExecWithin w finish x y 3 ∧ y.mem = x.mem ∧
      y.regs verdict = (a && b && c && d).toNat := by
  have fit (e : Bool) : Fits w e.toNat := h1.of_le (Bool.toNat_le e)
  wram_exec [finish, ha, hb, hc, hd, bool_and, fit]
  wram_simp

private theorem decide_conj (a b : Prop) [Decidable a] [Decidable b] [Decidable (a ∧ b)] :
    decide (a ∧ b) = (decide a && decide b) := by
  by_cases ha : a <;> by_cases hb : b <;> simp [ha, hb]

open Classical in
/-- The native verifier completes even for invalid raw words, changes no memory, and
returns exactly the physical validity predicate. -/
theorem exec {w h b H L base : ℕ} (mem : ℕ → ℕ) (hFit : Fits w (base + words h))
    (hB : 0 < b) (hL : Fits w L) (h1 : Fits w 1) (hH : Fits w (2 * H)) (hb : b ≤ 2 ^ w)
    (hMem : ∀ j, Fits w (mem j)) :
    ∃ y, ExecWithin w code (initial h b H L base mem) y (ticks h) ∧
      y.mem = mem ∧ y.regs verdict = (decide (Valid h b H L base mem)).toNat := by
  let x := initial h b H L base mem
  have hs : Fits w (base + (h + 2) + h) := by simpa only [words, Nat.add_assoc] using hFit
  have view := initial_view h b H L base mem
  obtain ⟨y₀, he₀, hm₀, hv₀, hf₀⟩ :=
    bound_bank x 0 (view 0) (hs.of_le (by omega)) hH hMem h1
  have hm₀' : y₀.mem = mem := hm₀
  obtain ⟨y₁, he₁, hm₁, hv₁, hf₁⟩ := bound_bank y₀ 1
    ((hf₀ 1 (by decide)).trans (by rw [hm₀']; exact view 1))
    (hs.of_le (by omega)) (by change b - 1 < 2 ^ w; omega) (hm₀'.symm ▸ hMem) h1
  have hm₁' : y₁.mem = mem := hm₁.trans hm₀'
  obtain ⟨y₂, he₂, hm₂, hv₂, hf₂⟩ := bound_bank y₁ 2
    ((hf₁ 2 (by decide)).trans ((hf₀ 2 (by decide)).trans (by rw [hm₁']; exact view 2)))
    (hs.of_le (by omega)) (hH.of_le (by omega)) (hm₁'.symm ▸ hMem) h1
  have hm₂' : y₂.mem = mem := hm₂.trans hm₁'
  obtain ⟨y₃, he₃, hm₃, hv₃, hf₃⟩ := sum_bank y₂ 3
    ((hf₂ 3 (by decide)).trans ((hf₁ 3 (by decide)).trans
      ((hf₀ 3 (by decide)).trans (by rw [hm₂']; exact view 3))))
    hs hL (hm₂'.symm ▸ hMem) h1
  let r := BoundedWordScan.Reg.verdict
  have keep {a b : Data 32} {q : Fin 4} (h : a.comap (bank q) = b.comap (bank q)) :
      a.regs (bank q r) = b.regs (bank q r) := congrArg (·.regs r) h
  have ht : y₃.regs (bank 0 r) = (decide (mem base ≤ 2 * H)).toNat := by
    rw [keep (hf₃ 0 (by decide)), keep (hf₂ 0 (by decide)), keep (hf₁ 0 (by decide))]
    simpa only [show x.mem = mem from rfl, Nat.lt_one_iff, forall_eq, Nat.add_zero] using hv₀
  have hb : y₃.regs (bank 1 r) = (decide (mem (base + 1) < b)).toNat := by
    rw [keep (hf₃ 1 (by decide)), keep (hf₂ 1 (by decide))]
    simpa only [hm₀', Nat.lt_one_iff, forall_eq, Nat.add_zero,
      show mem (base + 1) ≤ b - 1 ↔ mem (base + 1) < b by omega] using hv₁
  have hc : y₃.regs (bank 2 r) = (decide (∀ j : Fin h, mem (base + 2 + j.val) ≤ H)).toNat := by
    rw [keep (hf₃ 2 (by decide))]
    simpa only [hm₁', Fin.forall_iff] using hv₂
  have hd : y₃.regs (bank 3 r) = (decide (wordSum mem (base + (h + 2)) h ≤ L)).toNat := by
    simpa only [hm₂'] using hv₃
  obtain ⟨y, hy, hm, hv⟩ := finish_exec y₃ _ _ _ _ h1 ht hb hc hd
  refine ⟨y, (he₀.seq (he₁.seq (he₂.seq (he₃.seq hy)))).mono (by unfold ticks; omega),
    hm.trans (hm₃.trans hm₂'), ?_⟩
  have hValid : Valid h b H L base mem ↔
      (mem base ≤ 2 * H ∧ mem (base + 1) < b ∧
        ∀ j : Fin h, mem (base + 2 + j.val) ≤ H) ∧
        wordSum mem (base + (h + 2)) h ≤ L := by
    simp only [Valid, ValidIndexWords, Fin.val_zero, Nat.add_zero, Fin.val_succ,
      Nat.add_comm, Nat.add_left_comm]
  rw [hv, hValid]
  simp only [decide_conj, Bool.and_assoc]

/-- The guessed words are materialized in one physical interval. -/
abbrev Raw (w h : ℕ) := Fin (words h) → Cslib.BitString w

/-- The first portion of the raw frame contains the shifted boundary index. -/
def rawIndex {w h : ℕ} (raw : Raw w h) (j : Fin (h + 2)) : Cslib.BitString w :=
  raw (Fin.castAdd h j)

/-- The second portion of the raw frame contains the dense exponent. -/
def rawExponents {w h : ℕ} (raw : Raw w h) (j : Fin h) : Cslib.BitString w :=
  raw (Fin.natAdd (h + 2) j)

/-- The two canonical guess ranges expressed on the raw binary words. -/
def RawValid {w h : ℕ} (b H L : ℕ) (raw : Raw w h) : Prop :=
  ValidIndexWords h b H (fun j => (Cslib.BitString.equivFin w (rawIndex raw j)).val) ∧
    ValidExponentBits L w (rawExponents raw)

instance {w h b H L : ℕ} (raw : Raw w h) : Decidable (RawValid b H L raw) := by
  unfold RawValid
  infer_instance

/-- Packing the guesses does not alter either validity condition. -/
theorem valid_install {w h b H L : ℕ} (mem : ℕ → ℕ) (base : ℕ) (raw : Raw w h) :
    Valid h b H L base (PackedWords.install mem base raw) ↔ RawValid b H L raw := by
  have row : (fun j : Fin (h + 2) => PackedWords.install mem base raw (base + j.val)) =
      (fun j => (Cslib.BitString.equivFin w (rawIndex raw j)).val) :=
    funext fun j => PackedWords.install_read mem base raw (Fin.castAdd h j)
  have degree : wordSum (PackedWords.install mem base raw) (base + (h + 2)) h =
      ∑ j : Fin h, (Cslib.BitString.equivFin w (rawExponents raw j)).val := by
    rw [wordSum, ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun j _ => by
      simpa only [Nat.add_assoc, Fin.val_natAdd, rawExponents] using
        PackedWords.install_read mem base raw (Fin.natAdd (h + 2) j)
  simp only [Valid, RawValid, ValidExponentBits, row, degree]

/-- Each accepted raw array uniquely encodes a valid matrix index and a degree-bounded vector. -/
def choicesEquiv {ι : Type*} [Fintype ι] [DecidableEq ι] {w h b H L : ℕ}
    (param : ι ≃ Fin h) (hH : 2 * H < 2 ^ w) (hb : b ≤ 2 ^ w) (hL : L < 2 ^ w) :
    {raw : Raw w h // RawValid b H L raw} ≃
      Index ι (Fin b) H × {m : Fin h → Fin (L + 1) // InDegree m} := by
  let I := {bits : Fin (h + 2) → Cslib.BitString w //
    ValidIndexWords h b H (fun j => (Cslib.BitString.equivFin w (bits j)).val)}
  let E := {bits : Fin h → Cslib.BitString w // ValidExponentBits L w bits}
  let split : {raw : Raw w h // RawValid b H L raw} ≃ I × E :=
    { toFun := fun raw => (⟨rawIndex raw.val, raw.property.1⟩,
        ⟨rawExponents raw.val, raw.property.2⟩)
      invFun := fun pair => ⟨Fin.addCases pair.1.val pair.2.val, by
        constructor
        · simpa only [rawIndex, Fin.addCases_left] using pair.1.property
        · simpa only [ValidExponentBits, rawExponents, Fin.addCases_right] using pair.2.property⟩
      left_inv := fun raw => Subtype.ext (funext fun j =>
        Fin.addCases (m := h + 2) (n := h)
          (fun _ => by simp only [Fin.addCases_left, rawIndex])
          (fun _ => by simp only [Fin.addCases_right, rawExponents]) j)
      right_inv := fun _ => Prod.ext
        (Subtype.ext (funext fun _ => by simp only [rawIndex, Fin.addCases_left]))
        (Subtype.ext (funext fun _ => by simp only [rawExponents, Fin.addCases_right])) }
  exact split.trans ((indexBitsEquiv param (Equiv.refl _) w hH hb).symm.prodCongr
    (exponentBitsEquiv L w hL).symm)

/-- Replacing memory does not affect the checker's initialized register bank. -/
theorem initial_replace_mem (h b H L base : ℕ) (before after : ℕ → ℕ) :
    (⟨(initial h b H L base before).regs, after⟩ : Data 32) = initial h b H L base after := by
  refine Data.ext (funext fun j => ?_) rfl
  dsimp only [initial]
  rcases (finProdFinEquiv : Fin 4 × Fin 8 ≃ Fin 32).symm j with ⟨q, k⟩
  fin_cases q <;> rfl

end Cslib.Circuits.Arithmetic.ParseTable.NativeColumnGuess

end
