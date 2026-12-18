/-
Copyright (c) 2026 Ryan Anderson, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryan Anderson, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.Refuter4n.InputLayout
public import CslibFrontier.Algorithms.WordRAM.Refuter4n.PackedCandidates
import CslibFrontier.Algorithms.WordRAM.Refuter4n.PackedCode
import CslibFrontier.Foundations.Data.Nat.Bitwise.Projection
import CslibFrontier.Foundations.Data.BitString.Binary
import Mathlib.Data.List.GetD
import CslibFrontier.Computability.WordRAM.Notation -- shake: keep
import CslibFrontier.Computability.WordRAM.SymbolicExec.Havoc
import CslibFrontier.Tactic.NatLog
import Mathlib.Algebra.Order.Ring.GeomSum

/-!
# Word-RAM code for one candidate of the packed `4n - 9d` refuter

The final search of the refuter of issue `#4322` (Milestone 4) tries `2 ^ d` candidate points.
`candidateCode` is one fixed standard-basis Word-RAM program (uniform across all `n` and `d`) for
one of them: from the family of the terminal state in six registers (`FamilyWords`), the dimension
`d` in `SReg.dim`, `2 ^ d` in `SReg.limit`, and the index of the candidate in `SReg.index`, it
computes the packed point and the value of the input circuit at that point. Its execution theorem
`exec_candidateCode` is stated in the library's Word-RAM cost model (`Cslib.WordRAM.ExecWithin`:
every instruction is charged). The evaluator of the hard function is not called here, and no
running time is claimed for the refuter as a whole.

**Registers.** The code runs on `48` registers. The step programs of the refuter use the first
`32`; the registers `SReg` from `32` on hold the family and the state of the search, so a call of
a step program in the first `32` registers keeps them. Four of the first `32` keep the sizes of
the memory image (`SReg.numIn`, `SReg.argN`, `SReg.base`, `SReg.numE`, the registers `Reg.numIn`,
`Reg.argN`, `Reg.base`, `Reg.numE` of the step programs).

**The point.** The assignment word of the index is `FamilyWords.assign`: one scan of the `N`
names for the free parameters (`freeScan`), then at most two pins, each one parity of `N + 1`
bits (`pinWord`). The point word is `pCandidateWord`: one parity per row of the parameter map.
No value of an auxiliary variable is computed, and no memory cell is written.

**The circuit.** The circuit is evaluated on one word of wire values: bit `t` is the value of the
wire number `t` (`Wire.toNat`, inputs first), so the point word is the start and line `j` sets
bit `n + j`. A line is read from its three input words; its value is a bit of its truth table,
or its constant. The word has `n + C.size` bits, which fit at the admitted widths
(`FitsWidth`). No memory cell is written.

## Main definitions

* `Cslib.Algorithms.WordRAM.Refuter4n.SReg.Kept`: the registers a routine of the search keeps
  unless it names them. The registers of the search from `32` on (`SReg.free` to `SReg.dim`) and
  the four registers of the image (`SReg.numIn`, `SReg.argN`, `SReg.base`, `SReg.numE`) are the
  abbreviations of the namespace `SReg`.
* `Cslib.Algorithms.WordRAM.Refuter4n.candidateCode`: the program of one candidate.
* `Cslib.Algorithms.WordRAM.Refuter4n.pointTime`, `circuitEvalTime`: its instruction bounds.

## Main results

* `Cslib.Algorithms.WordRAM.Refuter4n.exec_candidateCode`: `candidateCode` leaves the point
  word and the value of the circuit, within `pointTime N n + circuitEvalTime C.size`
  instructions, and keeps the memory and the registers of the search.
-/

public section

namespace Cslib.Algorithms.WordRAM.Refuter4n

open Cslib.WordRAM Cslib.Circuits Cslib.Circuits.Boolean.AffineDisperser4n
open Cslib.Circuits.Boolean.SemiCircuit

variable {n : ℕ}

/-! ### Registers -/

namespace SReg

/-- The number of parameter rows (`Reg.numIn`). -/
abbrev numIn : Fin 48 := 18
/-- The name bound (`Reg.argN`). -/
abbrev argN : Fin 48 := 27
/-- The base address of the image (`Reg.base`). -/
abbrev base : Fin 48 := 28
/-- The number of equation words (`Reg.numE`). -/
abbrev numE : Fin 48 := 29
/-- The mask of the free parameters. -/
abbrev free : Fin 48 := 32
/-- The bias mask. -/
abbrev fixed : Fin 48 := 33
/-- The mask of the first pin. -/
abbrev pin₁ : Fin 48 := 34
/-- The row of the first pin. -/
abbrev row₁ : Fin 48 := 35
/-- The mask of the second pin. -/
abbrev pin₂ : Fin 48 := 36
/-- The row of the second pin. -/
abbrev row₂ : Fin 48 := 37
/-- The index of the candidate. -/
abbrev index : Fin 48 := 39
/-- The number `2 ^ d` of candidates. -/
abbrev limit : Fin 48 := 40
/-- The point word of the candidate. -/
abbrev point : Fin 48 := 43
/-- The value of the circuit at the candidate. -/
abbrev value : Fin 48 := 44
/-- The target dimension `d`. -/
abbrev dim : Fin 48 := 46

end SReg

/-! ### Parity -/

/-- The word whose parity is taken (consumed). -/
private abbrev pX : Fin 48 := 0
/-- The index of the parity loop. -/
private abbrev pK : Fin 48 := 1
/-- The number of bits. -/
private abbrev pLim : Fin 48 := 2
/-- The accumulator and the result. -/
private abbrev pA : Fin 48 := 3
/-- The constant `1`. -/
private abbrev pOne : Fin 48 := 4

/-- The parity of the low `pLim` bits of `pX`, into `pA` (`exec_parityCode`). -/
private def parityCode : Code .standard 48 :=
  .seq (ram[ pA ← #0; pK ← #0 ])
    (.seq (.loop (.lt pK pLim) (ram[ pA ← pA ^^^ pX; pX ← pX >>> pOne; pK ← pK + pOne ]))
      (ram[ pA ← pA &&& pOne ]))

private theorem foldl_xor_lt {w X : ℕ} (hX : X < 2 ^ w) (k : ℕ) :
    (List.range k).foldl (fun a j => a ^^^ (X >>> j)) 0 < 2 ^ w := by
  induction k with
  | zero => exact Nat.two_pow_pos w
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact Nat.xor_lt_two_pow ih ((Nat.shiftRight_le _ _).trans_lt hX)

/-- **Parity.** With a word `X` in `pX`, the number `K` of bits in `pLim` and `1` in `pOne`,
`parityCode` leaves `parityWord K X` in `pA` within `5 K + 5` instructions, at every width at
which `X` and `K` fit. It keeps the memory and every register other than `pX`, `pK` and `pA`. -/
private theorem exec_parityCode {w K X : ℕ} (x : Data 48) (hX : x.regs pX = X)
    (hK : x.regs pLim = K)
    (hone : x.regs pOne = 1) (hfX : Fits w X) (hfK : Fits w K) (hf1 : Fits w 1) :
    ∃ y, ExecWithin w parityCode x y (5 * K + 5) ∧ y.mem = x.mem ∧
      y.regs pA = parityWord K X ∧
      ∀ i : Fin 48, i ≠ pX → i ≠ pK → i ≠ pA → y.regs i = x.regs i := by
  have hpres : ∀ i : Fin 48, i ≠ pX → i ≠ pK → i ≠ pA → parityCode.Preserves i := by decide
  obtain ⟨y, hy, hm, ha⟩ : ∃ y, ExecWithin w parityCode x y (5 * K + 5) ∧ y.mem = x.mem ∧
      y.regs pA = parityWord K X := by
    wram_exec * [parityCode]
    wram_loop_count
      (fun k z => z.mem = x.mem ∧ z.regs pA = (List.range k).foldl (fun a j => a ^^^ (X >>> j)) 0 ∧
        z.regs pX = X >>> k) limit K cost 3 [hK, hX]
    · exact ⟨rfl, rfl⟩
    · intro k hk v m hidx ⟨hm, hA, hx⟩
      subst hm
      have f₁ := foldl_xor_lt hfX (k + 1)
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil] at f₁
      wram_exec * [hidx, hA, hx, hone]
      refine ⟨by wram_simp, by wram_simp, ?_, by wram_simp; rw [← Nat.shiftRight_add]⟩
      wram_simp
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    · intro v m hidx ⟨hm, hA, hx⟩
      subst hm
      wram_exec * [hidx, hA, hone]
      exact ⟨by wram_simp, by wram_simp [parityWord]⟩
  exact ⟨y, hy, hm, ha, fun i h₁ h₂ h₃ => hy.regs_eq (hpres i h₁ h₂ h₃)⟩

/-! ### The free parameters -/

/-- The name scanned. -/
private abbrev fX : Fin 48 := 5
/-- The word of the free parameters so far. -/
private abbrev fW : Fin 48 := 6
/-- The index bits not read yet. -/
private abbrev fY : Fin 48 := 7
/-- Whether the name is a free parameter. -/
private abbrev fH : Fin 48 := 8
/-- A scratch register. -/
private abbrev fT : Fin 48 := 9
/-- The constant `d - 1`. -/
private abbrev fDm1 : Fin 48 := 10
/-- The constant `2 ^ d - 1`. -/
private abbrev fMask : Fin 48 := 11

/-- `freeStep` with shifts and bitwise operations, as `freeBody` computes it. -/
private theorem freeStep_words {d Y : ℕ} (F W x : ℕ) (hY : Y < 2 ^ d) :
    freeStep d F (W, Y) x =
      (W ||| ((Y >>> (d - 1)) &&& ((F >>> x) &&& 1)) <<< x,
        (Y <<< ((F >>> x) &&& 1)) &&& (2 ^ d - 1)) := by
  rw [Nat.shiftRight_and_one, freeStep, Nat.and_two_pow_sub_one_eq_mod]
  cases hb : F.testBit x
  · simp [Nat.mod_eq_of_lt hY]
  · simp only [↓reduceIte, Bool.toNat_true, Nat.shiftRight_and_one, Nat.shiftLeft_eq, pow_one,
      Nat.mul_comm Y 2]
    cases Y.testBit (d - 1) <;> simp

private theorem foldl_freeStep_lt {N d F i : ℕ} (hi : i < 2 ^ d) {k : ℕ} (hk : k ≤ N) :
    ((List.range k).foldl (freeStep d F) (0, i)).1 < 2 ^ N ∧
      ((List.range k).foldl (freeStep d F) (0, i)).2 < 2 ^ d := by
  induction k with
  | zero => exact ⟨Nat.two_pow_pos N, hi⟩
  | succ k ih =>
    obtain ⟨h₁, h₂⟩ := ih (by omega)
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    refine ⟨?_, freeStep_snd_lt h₂ k⟩
    rcases hs : (List.range k).foldl (freeStep d F) (0, i) with ⟨W, Y⟩
    rw [hs] at h₁
    rw [freeStep]
    split_ifs
    · exact Nat.or_lt_two_pow h₁ (Nat.pow_lt_pow_right (by decide) (by omega))
    · simpa using h₁
    · exact h₁

open SReg in
/-- One name of the scan of the free parameters (`freeStep_words`). -/
private def freeBody : Code .standard 48 := ram[
  fH ← free >>> fX; fH ← fH &&& pOne; fT ← fY >>> fDm1; fT ← fT &&& fH; fT ← fT <<< fX;
  fW ← fW ||| fT; fY ← fY <<< fH; fY ← fY &&& fMask; fX ← fX + pOne ]

/-- The scan of the free parameters: `freeBody` for each name below `SReg.argN`
(`exec_freeLoop`). -/
private def freeLoop : Code .standard 48 := .loop (.lt fX SReg.argN) freeBody

/-- **The scan of the free parameters.** With the mask `F` in `SReg.free`, the bound `N` in
`SReg.argN`, the constants `1`, `d - 1` and `2 ^ d - 1`, and an index `i < 2 ^ d` in `fY`, the
scan `freeLoop` leaves `freeScan N d F i` in `fW` within `11 N + 2` instructions. -/
private theorem exec_freeLoop {w N d F i : ℕ} (x : Data 48) (hN : x.regs SReg.argN = N)
    (hF : x.regs SReg.free = F) (h1 : x.regs pOne = 1) (hd : x.regs fDm1 = d - 1)
    (hm : x.regs fMask = 2 ^ d - 1) (hx : x.regs fX = 0) (hW : x.regs fW = 0)
    (hY : x.regs fY = i) (hi : i < 2 ^ d) (hdw : d < w) (hw : N + 2 ≤ w) (hFw : F < 2 ^ w) :
    ∃ y, ExecWithin w freeLoop x y (N * 11 + 2) ∧ y.mem = x.mem ∧
      y.regs fW = freeScan N d F i ∧
      ∀ j : Fin 48, j ≠ fH → j ≠ fT → j ≠ fW → j ≠ fY → j ≠ fX → y.regs j = x.regs j := by
  have hNw : (2 : ℕ) ^ N ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (by omega)
  have hdw2 : (2 : ℕ) ^ (d + 1) ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (by omega)
  have hf1 : Fits w 1 := Nat.one_lt_two_pow (by omega)
  have hpres : ∀ j : Fin 48, j ≠ fH → j ≠ fT → j ≠ fW → j ≠ fY → j ≠ fX → freeLoop.Preserves j := by
    decide
  obtain ⟨y, hy, hmy, hWy⟩ : ∃ y, ExecWithin w freeLoop x y (N * 11 + 2) ∧ y.mem = x.mem ∧
      y.regs fW = freeScan N d F i := by
    wram_loop_count
      (fun k z => z.mem = x.mem ∧ z.regs fW = ((List.range k).foldl (freeStep d F) (0, i)).1 ∧
        z.regs fY = ((List.range k).foldl (freeStep d F) (0, i)).2) limit N cost 9 [hx, hW, hY]
    · exact ⟨rfl, rfl⟩
    · intro k hlt v m hk ⟨hmz, hWz, hYz⟩
      subst hmz
      obtain ⟨b₁, b₂⟩ := foldl_freeStep_lt (N := N) (F := F) hi (Nat.le_of_lt hlt)
      obtain ⟨c₁, c₂⟩ := foldl_freeStep_lt (N := N) (F := F) hi (Nat.succ_le_of_lt hlt)
      have hstep : (List.range (k + 1)).foldl (freeStep d F) (0, i) =
          freeStep d F ((List.range k).foldl (freeStep d F) (0, i)) k := by
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [hstep] at c₁ c₂
      rcases hs : (List.range k).foldl (freeStep d F) (0, i) with ⟨W, Y⟩
      rw [hs] at hWz hYz b₁ b₂ c₁ c₂ hstep
      rw [freeStep_words F W k b₂] at c₁ c₂ hstep
      have hNw' : N < 2 ^ w := Nat.lt_of_lt_of_le Nat.lt_two_pow_self hNw
      have hH : (F >>> k) &&& 1 ≤ 1 := Nat.and_le_right
      have hT : (Y >>> (d - 1)) &&& ((F >>> k) &&& 1) ≤ 1 := Nat.and_le_right.trans hH
      have f₅ : Fits w (((Y >>> (d - 1)) &&& ((F >>> k) &&& 1)) <<< k) := by
        rw [Fits, Nat.shiftLeft_eq]
        nat_log
      have f₆ : Fits w (W ||| ((Y >>> (d - 1)) &&& ((F >>> k) &&& 1)) <<< k) := c₁.trans_le hNw
      have f₇ : Fits w (Y <<< ((F >>> k) &&& 1)) := by
        rw [Fits, Nat.shiftLeft_eq]
        nat_log
      wram_exec * [freeBody, hF, h1, hd, hm, hk, hWz, hYz]
      exact ⟨by wram_simp, by wram_simp, by wram_simp [hstep], by wram_simp [hstep]⟩
    · intro v m hk ⟨hmz, hWz, _⟩
      exact ⟨by omega, hmz, by rw [hWz, freeScan]⟩
  exact ⟨y, hy, hmy, hWy, fun j h₁ h₂ h₃ h₄ h₅ => hy.regs_eq (hpres j h₁ h₂ h₃ h₄ h₅)⟩

/-! ### The assignment word -/

/-- The word at which rows are evaluated, with bit `N` set. -/
private abbrev fS : Fin 48 := 12
/-- The base word. -/
private abbrev fV : Fin 48 := 13
/-- A scratch register. -/
private abbrev fU : Fin 48 := 17

/-- A parameter row of the point loop. -/
private abbrev gR : Fin 48 := 16

/-- The parity of a row masked with the word in `fS`, into `pA` (`exec_rowParityCode`): a pin and
a row of the point word. -/
private def rowParityCode (row : Fin 48) : Code .standard 48 :=
  .seq (ram[ pX ← row &&& fS ]) parityCode

/-- **A masked row.** With the word `S` in `fS`, a row `r` in `row` (a pin row or `gR`), `N + 1`
in `pLim` and `1` in `pOne`, `rowParityCode row` leaves `parityWord (N + 1) (r &&& S)` in `pA`
within `5 N + 11` instructions, keeping the memory and every register but `pX`, `pK`, `pA`. -/
private theorem exec_rowParityCode {w N S r : ℕ} {row : Fin 48}
    (hrow : row = SReg.row₁ ∨ row = SReg.row₂ ∨ row = gR) (x : Data 48) (hS : x.regs fS = S)
    (hr : x.regs row = r) (hK : x.regs pLim = N + 1) (h1 : x.regs pOne = 1) (hw : N + 2 ≤ w)
    (hfS : S < 2 ^ w) :
    ∃ y, ExecWithin w (rowParityCode row) x y (5 * N + 11) ∧ y.mem = x.mem ∧
      y.regs pA = parityWord (N + 1) (r &&& S) ∧
      ∀ j : Fin 48, j ≠ pX → j ≠ pK → j ≠ pA → y.regs j = x.regs j := by
  have f₀ : Fits w (r &&& S) := Nat.lt_of_le_of_lt Nat.and_le_right hfS
  obtain ⟨y₁, e₁, m₁, X₁, r₁⟩ : ∃ y, ExecWithin w (ram[ pX ← row &&& fS ] :
      Code .standard 48) x y 1 ∧ y.mem = x.mem ∧ y.regs pX = r &&& S ∧
      ∀ j : Fin 48, j ≠ pX → y.regs j = x.regs j := by
    rcases hrow with rfl | rfl | rfl
    all_goals
      wram_exec * [hS, hr]
      exact ⟨rfl, by wram_simp, fun j h₁ => by
        wram_simp⟩
  have := fits_self w
  obtain ⟨y₂, e₂, m₂, A₂, r₂⟩ := exec_parityCode y₁ X₁ (by regs_frame) (by regs_frame) f₀
    (by fits) (Nat.one_lt_two_pow (by omega))
  exact ⟨y₂, (e₁.seq e₂).mono (by omega), by rw [m₂, m₁], A₂,
    fun j h₁ h₂ h₃ => by rw [r₂ j h₁ h₂ h₃, r₁ j h₁]⟩

/-- One pin: the name of the mask `pin` in `fH` is set to the parity of `row &&& fS`. -/
private def pinCode (pin row : Fin 48) : Code .standard 48 :=
  .seq (rowParityCode row) (ram[ fT ← pA * pin; fU ← fH &&& pin; fH ← fH ^^^ fU; fH ← fH ||| fT ])

/-- **One pin.** With the word `S` in `fS`, the word `V` in `fH`, the mask `m` and the row `r` of
the pin, `N + 1` in `pLim` and `1` in `pOne`, `pinCode` leaves
`andNot V m ||| parityWord (N + 1) (r &&& S) * m` in `fH` within `5 N + 15` instructions. -/
private theorem exec_pinCode {w N S V m r : ℕ} {pin row : Fin 48}
    (hreg : (pin = SReg.pin₁ ∧ row = SReg.row₁) ∨ (pin = SReg.pin₂ ∧ row = SReg.row₂))
    (x : Data 48) (hS : x.regs fS = S) (hV : x.regs fH = V) (hm : x.regs pin = m)
    (hr : x.regs row = r) (hK : x.regs pLim = N + 1) (h1 : x.regs pOne = 1)
    (hw : N + 2 ≤ w) (hfS : S < 2 ^ w) (hfV : V < 2 ^ w) (hfm : m < 2 ^ w) :
    ∃ y, ExecWithin w (pinCode pin row) x y (5 * N + 15) ∧ y.mem = x.mem ∧
      y.regs fH = andNot V m ||| parityWord (N + 1) (r &&& S) * m ∧
      ∀ j : Fin 48, j ≠ pX → j ≠ pK → j ≠ pA → j ≠ fT → j ≠ fU → j ≠ fH →
        y.regs j = x.regs j := by
  obtain ⟨y₂, e₂, m₂, A₂, r₂⟩ := exec_rowParityCode
    (hreg.elim (fun h => .inl h.2) (fun h => .inr (.inl h.2))) x hS hr hK h1 hw hfS
  -- `pin` is a register argument, so the frame of `exec_rowParityCode` needs its three premises
  -- explicitly; they hold for both pins
  have hpin : pin ≠ pX ∧ pin ≠ pK ∧ pin ≠ pA := by
    rcases hreg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hV₂ : y₂.regs fH = V := by regs_frame
  have hm₂ : y₂.regs pin = m := (r₂ pin hpin.1 hpin.2.1 hpin.2.2).trans hm
  have hpar : parityWord (N + 1) (r &&& S) ≤ 1 := parityWord_le _ _
  have g₁ : Fits w (parityWord (N + 1) (r &&& S) * m) :=
    Nat.lt_of_le_of_lt ((Nat.mul_le_mul_right _ hpar).trans (Nat.one_mul _).le) hfm
  obtain ⟨y₃, e₃, m₃, H₃, r₃⟩ : ∃ y, ExecWithin w (ram[ fT ← pA * pin; fU ← fH &&& pin;
      fH ← fH ^^^ fU; fH ← fH ||| fT ] : Code .standard 48) y₂ y 4 ∧ y.mem = y₂.mem ∧
      y.regs fH = andNot V m ||| parityWord (N + 1) (r &&& S) * m ∧
      ∀ j : Fin 48, j ≠ fT → j ≠ fU → j ≠ fH → y.regs j = y₂.regs j := by
    rcases hreg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    all_goals
      wram_exec * [A₂, hV₂, hm₂]
      exact ⟨rfl, by wram_simp; rfl, fun j h₁ h₂ h₃ => by
        wram_simp⟩
  exact ⟨y₃, (e₂.seq e₃).mono (by omega), by rw [m₃, m₂], H₃,
    fun j h₁ h₂ h₃ h₄ h₅ h₆ => by rw [r₃ j h₄ h₅ h₆, r₂ j h₁ h₂ h₃]⟩

private theorem pinWord_lt {N base V pin row : ℕ} (hV : V < 2 ^ N) (hp : pin < 2 ^ N) :
    pinWord N base V pin row < 2 ^ N :=
  Nat.or_lt_two_pow (andNot_lt pin hV) (Nat.lt_of_le_of_lt
    ((Nat.mul_le_mul_right _ (parityWord_le _ _)).trans (Nat.one_mul _).le) hp)

open SReg in
/-- The constants of a candidate, and the start of the scan of the free parameters. -/
private def candInit : Code .standard 48 := ram[
  pOne ← #1; fDm1 ← dim - pOne; fMask ← limit - pOne; pLim ← argN + pOne; fX ← #0; fW ← #0;
  fY ← index ]

open SReg in
/-- The base word, and the word at which the pins are evaluated. -/
private def candMid : Code .standard 48 := ram[
  fV ← fixed ||| fW; fS ← pOne <<< argN; fS ← fV ||| fS; fH ← fV ]

/-- The assignment word of the candidate `SReg.index`, into `fH` (`exec_assignCode`). -/
private def assignCode : Code .standard 48 :=
  .seq candInit (.seq freeLoop
    (.seq candMid (.seq (pinCode SReg.pin₂ SReg.row₂) (pinCode SReg.pin₁ SReg.row₁))))

/-- **The assignment word.** With the family `W` in its six registers, the name bound `N` in
`SReg.argN`, the dimension `d` in `SReg.dim`, `2 ^ d` in `SReg.limit`, and an index `i < 2 ^ d` in
`SReg.index`, `assignCode` leaves `W.assign N d i` in `fH` within `21 N + 43` instructions, and
`1` and `N + 1` in `pOne` and `pLim`. It keeps the memory and every register from `18` on. -/
private theorem exec_assignCode (d : ℕ) {w N i : ℕ} {W : FamilyWords} (x : Data 48)
    (hN : x.regs SReg.argN = N) (hfree : x.regs SReg.free = W.free)
    (hfixed : x.regs SReg.fixed = W.fixed) (hp₁ : x.regs SReg.pin₁ = W.pin₁)
    (hr₁ : x.regs SReg.row₁ = W.row₁) (hp₂ : x.regs SReg.pin₂ = W.pin₂)
    (hr₂ : x.regs SReg.row₂ = W.row₂) (hidx : x.regs SReg.index = i)
    (hdim : x.regs SReg.dim = d) (hlim : x.regs SReg.limit = 2 ^ d) (hi : i < 2 ^ d)
    (hdw : d < w) (hw : N + 2 ≤ w) (lfree : W.free < 2 ^ N) (lfixed : W.fixed < 2 ^ N)
    (lp₁ : W.pin₁ < 2 ^ N) (lp₂ : W.pin₂ < 2 ^ N) :
    ∃ y, ExecWithin w assignCode x y (21 * N + 43) ∧ y.mem = x.mem ∧
      y.regs fH = W.assign N d i ∧ W.assign N d i < 2 ^ N ∧ y.regs pOne = 1 ∧
      y.regs pLim = N + 1 ∧ ∀ j : Fin 48, 18 ≤ j.val → y.regs j = x.regs j := by
  have hNw : (2 : ℕ) ^ N ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (by omega)
  have hNw1 : (2 : ℕ) ^ (N + 1) ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (by omega)
  have hdw2 : (2 : ℕ) ^ d < 2 ^ w := Nat.pow_lt_pow_right (by decide) hdw
  -- the constants
  obtain ⟨y₁, e₁, m₁, o₁, d₁, k₁, l₁, x₁, w₁, i₁⟩ : ∃ y, ExecWithin w candInit x y 7 ∧
      y.mem = x.mem ∧ y.regs pOne = 1 ∧ y.regs fDm1 = d - 1 ∧ y.regs fMask = 2 ^ d - 1 ∧
      y.regs pLim = N + 1 ∧ y.regs fX = 0 ∧ y.regs fW = 0 ∧ y.regs fY = i := by
    have hdw' : d < 2 ^ w := Nat.lt_of_lt_of_le Nat.lt_two_pow_self hdw2.le
    have hNw' : N + 1 < 2 ^ w := Nat.lt_of_lt_of_le Nat.lt_two_pow_self hNw1
    wram_exec * [candInit, hN, hidx, hdim, hlim]
    exact ⟨rfl, by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
      by wram_simp, by wram_simp⟩
  have hc : ∀ j : Fin 48, 12 ≤ j.val → candInit.Preserves j := by decide
  have r₁ : ∀ j : Fin 48, 12 ≤ j.val → y₁.regs j = x.regs j := fun j hj => e₁.regs_eq (hc j hj)
  -- the free parameters
  obtain ⟨y₂, e₂, m₂, W₂, r₂⟩ := exec_freeLoop (w := w) (N := N) (d := d) (F := W.free) (i := i)
    y₁ (by regs_frame) (by regs_frame) o₁ d₁ k₁ x₁ w₁ i₁ hi hdw hw
    (lfree.trans_le hNw)
  have hbase : W.fixed ||| freeScan N d W.free i < 2 ^ N := by
    refine Nat.or_lt_two_pow lfixed ?_
    rw [freeScan]
    exact (foldl_freeStep_lt hi le_rfl).1
  -- the base word
  obtain ⟨y₃, e₃, m₃, S₃, H₃, r₃⟩ : ∃ y, ExecWithin w candMid y₂ y 4 ∧ y.mem = y₂.mem ∧
      y.regs fS = W.base N d i ||| 2 ^ N ∧ y.regs fH = W.base N d i ∧
      ∀ j : Fin 48, j ≠ fV → j ≠ fS → j ≠ fH → y.regs j = y₂.regs j := by
    have kfix : y₂.regs SReg.fixed = W.fixed := by regs_frame
    have kN : y₂.regs SReg.argN = N := by regs_frame
    have k1 : y₂.regs pOne = 1 := by regs_frame
    wram_exec * [candMid, kfix, kN, k1, W₂]
    exact ⟨rfl, by wram_simp; rw [Nat.one_shiftLeft]; rfl, by wram_simp; rfl,
      fun j h₁ h₂ h₃ => by
        wram_simp⟩
  have hbase' : W.base N d i < 2 ^ N := hbase
  have o₃ : y₃.regs pOne = 1 := by regs_frame
  have l₃ : y₃.regs pLim = N + 1 := by regs_frame
  -- the second pin, then the first
  obtain ⟨y₄, e₄, m₄, H₄, r₄⟩ := exec_pinCode (w := w) (N := N) (.inr ⟨rfl, rfl⟩) y₃ S₃ H₃
    (by regs_frame) (by regs_frame) l₃ o₃ hw (by fits)
    (hbase'.trans_le hNw) (lp₂.trans_le hNw)
  have hV₄ : pinWord N (W.base N d i) (W.base N d i) W.pin₂ W.row₂ < 2 ^ N :=
    pinWord_lt hbase' lp₂
  obtain ⟨y₅, e₅, m₅, H₅, r₅⟩ := exec_pinCode (w := w) (N := N) (.inl ⟨rfl, rfl⟩) y₄
    (by regs_frame) H₄ (by regs_frame) (by regs_frame) (by regs_frame) (by regs_frame)
    hw (by fits) (hV₄.trans_le hNw) (lp₁.trans_le hNw)
  have hc' : ∀ j : Fin 48, 18 ≤ j.val → assignCode.Preserves j := by decide
  have e := e₁.seq (e₂.seq (e₃.seq (e₄.seq e₅)))
  exact ⟨y₅, e.mono (by omega), by rw [m₅, m₄, m₃, m₂, m₁], H₅, pinWord_lt hV₄ lp₁,
    by regs_frame, by regs_frame, fun j hj => e.regs_eq (hc' j hj)⟩

/-! ### The point word -/

/-- The row index of the point loop. -/
private abbrev gI : Fin 48 := 14
/-- The address of a parameter row. -/
private abbrev gAd : Fin 48 := 15

open SReg in
/-- The word at which the parameter rows are evaluated, the address of the first row, and the
empty point word. -/
private def pointInit : Code .standard 48 := ram[
  fS ← pOne <<< argN; fS ← fH ||| fS; gAd ← argN + argN; gAd ← gAd + argN; fT ← #5;
  gAd ← gAd + fT; gAd ← base + gAd; gAd ← gAd + numE; gI ← #0; point ← #0 ]

open SReg in
/-- One row of the parameter map: its value at the assignment word, into bit `gI` of the point
word. -/
private def pointBody : Code .standard 48 :=
  .seq (ram[ gR ← *gAd ])
    (.seq (rowParityCode gR) (ram[ pA ← pA <<< gI; point ← point + pA; gAd ← gAd + pOne;
      gI ← gI + pOne ]))

/-- The point word of the assignment word in `fH`, into `SReg.point` (`exec_pointCode`). -/
private def pointCode : Code .standard 48 :=
  .seq pointInit (.loop (.lt gI SReg.numIn) pointBody)

/-- **The point word.** With an assignment word `A < 2 ^ N` in `fH`, on the image of `P`,
`pointCode` leaves `pCandidateWord N P A` in `SReg.point` within `n (5 N + 18) + 12`
instructions. It keeps the memory and every register from `18` on other than `SReg.point`. -/
private theorem exec_pointCode {w b N E n A : ℕ} {P : PackedState} (x : Data 48)
    (hb : x.regs SReg.base = b) (hN : x.regs SReg.argN = N) (hE : x.regs SReg.numE = E)
    (hn : x.regs SReg.numIn = n) (hA : x.regs fH = A) (h1 : x.regs pOne = 1)
    (hK : x.regs pLim = N + 1) (hw : N + 2 ≤ w) (hnN : n ≤ N) (hAN : A < 2 ^ N)
    (haddr : Fits w (b + 5 + 3 * N + E + n)) (hI : Stored ⟨b, N, E, n⟩ P x.mem)
    (hP : CodeOK N E n P) :
    ∃ y, ExecWithin w pointCode x y (n * (5 * N + 18) + 12) ∧ y.mem = x.mem ∧
      y.regs SReg.point = pCandidateWord N P A ∧ y.regs pOne = 1 ∧
      ∀ j : Fin 48, 18 ≤ j.val → j ≠ SReg.point → y.regs j = x.regs j := by
  have hNw1 : (2 : ℕ) ^ (N + 1) ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (by omega)
  have hnw : (2 : ℕ) ^ n ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (by omega)
  have hSlt : A ||| 2 ^ N < 2 ^ w :=
    (Nat.or_lt_two_pow (hAN.trans (Nat.pow_lt_pow_right (by decide) (by omega)))
      (Nat.pow_lt_pow_right (by decide) (by omega))).trans_le hNw1
  have hAw : Fits w A := hAN.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  obtain ⟨R, hR⟩ : ∃ R, R = b + (N + N + N + 5) + E := ⟨_, rfl⟩
  let val (k : ℕ) : Bool := rowEval N (P.phiRows.getD k 0) A.testBit
  -- the program writes no register from `18` on other than the point word, nor `pOne`
  have hpres : ∀ j : Fin 48, 18 ≤ j.val → j ≠ SReg.point → pointCode.Preserves j := by decide
  obtain ⟨y, hy, hmy, hpy⟩ : ∃ y, ExecWithin w pointCode x y (n * (5 * N + 18) + 12) ∧
      y.mem = x.mem ∧ y.regs SReg.point = pCandidateWord N P A := by
    wram_exec * [pointCode, pointInit, hb, hN, hE, hA, h1]
    wram_loop_count
      (fun k z => z.mem = x.mem ∧ z.regs SReg.point = ∑ i ∈ Finset.range k, (val i).toNat * 2 ^ i ∧
        z.regs gAd = R + k) limit n cost (5 * N + 16) [hn]
    · exact ⟨rfl, by omega⟩
    · intro k hk v m hidx ⟨hm, hp, ha⟩
      subst hm
      have hrow : x.mem (R + k) = P.phiRows.getD k 0 := by
        rw [hR, show b + (N + N + N + 5) + E + k = b + 5 + 3 * N + E + k by omega]
        exact hI.phiRow (by rw [hP.phiRows_length]; exact hk)
      wram_exec * [pointBody, ha, hrow]
      wram_call (exec_rowParityCode (.inr (.inr rfl)) _ (S := A ||| 2 ^ N)
        (r := P.phiRows.getD k 0) _ _ _ _ hw hSlt) framed [Nat.one_shiftLeft, hK, h1]
        with v' m' ⟨hm', hA', -⟩
      rw [parityWord_row] at hA'
      have hsum : ∑ i ∈ Finset.range (k + 1), (val i).toNat * 2 ^ i < 2 ^ (k + 1) :=
        (Finset.sum_le_sum fun i _ =>
          mul_le_of_le_one_left (Nat.zero_le _) (Bool.toNat_le _)).trans_lt
          (Nat.geomSum_lt le_rfl fun i hi => Finset.mem_range.1 hi)
      rw [Finset.sum_range_succ] at hsum
      have hk1 : (2 : ℕ) ^ (k + 1) ≤ 2 ^ w :=
        (Nat.pow_le_pow_right (by decide) (Nat.succ_le_of_lt hk)).trans hnw
      have hsh : (val k).toNat <<< k = (val k).toNat * 2 ^ k := Nat.shiftLeft_eq _ _
      wram_exec * [hA', hidx, hp, ha, h1]
      refine ⟨by wram_simp, by wram_simp [hm'], by wram_simp; rw [Finset.sum_range_succ, hsh],
        by wram_simp; omega⟩
    · intro v m hidx ⟨hm, hp, ha⟩
      refine ⟨?_, hm, by rw [hp, pCandidateWord, hP.phiRows_length]⟩
      have : n * (5 * N + 16 + 2) = n * (5 * N + 18) := rfl
      omega
  exact ⟨y, hy, hmy, hpy, (hy.regs_eq (by decide)).trans h1,
    fun j hj hp => hy.regs_eq (hpres j hj hp)⟩

/-! ### The circuit on a word of wire values

The circuit is evaluated on one word: bit `t` is the value of the wire number `t`, inputs first
(`Wire.toNat`), so the point word is the start, and line `j` sets bit `n + j`. -/

/-- The value of the line `t` on the word `X` of wire values: bit `2 a + b` of the truth table for
the values `a`, `b` of its operands, or the constant of a constant line (tag `16 + c`). -/
private def lineBit (X : ℕ) (t : LineWords) : ℕ :=
  ((t.tag >>> (((X >>> t.left) &&& 1) + ((X >>> t.left) &&& 1) + ((X >>> t.right) &&& 1))) |||
    ((t.tag >>> 4) &&& t.tag)) &&& 1

/-- The word of wire values after the first `j` lines of `L`, from the point word `x`. -/
private def circuitWord (n : ℕ) (L : List LineWords) (x j : ℕ) : ℕ :=
  (List.range j).foldl (fun X k => X ||| lineBit X (L.getD k ⟨0, 0, 0⟩) <<< (n + k)) x

private theorem circuitWord_succ (n : ℕ) (L : List LineWords) (x j : ℕ) :
    circuitWord n L x (j + 1) = circuitWord n L x j |||
      lineBit (circuitWord n L x j) (L.getD j ⟨0, 0, 0⟩) <<< (n + j) := by
  rw [circuitWord, List.range_succ, List.foldl_append]
  rfl

private theorem lineBit_le (X : ℕ) (t : LineWords) : lineBit X t ≤ 1 :=
  Nat.and_le_right

private theorem lineBit_shiftLeft_lt (X : ℕ) (t : LineWords) (k : ℕ) :
    lineBit X t <<< k < 2 ^ (k + 1) := by
  rw [Nat.shiftLeft_eq]
  exact Nat.lt_of_le_of_lt ((Nat.mul_le_mul_right _ (lineBit_le X t)).trans (Nat.one_mul _).le)
    (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self k))

private theorem circuitWord_lt {n x : ℕ} (hx : x < 2 ^ n) (L : List LineWords) :
    ∀ j, circuitWord n L x j < 2 ^ (n + j)
  | 0 => hx
  | j + 1 => by
    rw [circuitWord_succ]
    exact Nat.or_lt_two_pow ((circuitWord_lt hx L j).trans
      (Nat.pow_lt_pow_right (by decide) (by omega))) (lineBit_shiftLeft_lt _ _ _)

private theorem circuitWord_append (n : ℕ) (L L₂ : List LineWords) (x : ℕ) :
    ∀ j ≤ L.length, circuitWord n (L ++ L₂) x j = circuitWord n L x j
  | 0, _ => rfl
  | j + 1, h => by
    rw [circuitWord_succ, circuitWord_succ, circuitWord_append n L L₂ x j (by omega),
      List.getD_append _ _ _ _ (by omega)]

/-- The value of a line on a word that holds the values of the wires. -/
private theorem lineBit_lineWords {g : ℕ} (line : Line (fullSignature 2 Bool) n g) (X : ℕ)
    (x : BitString n) (gates : Fin g → Bool)
    (hX : ∀ w : Wire n g, X.testBit w.toNat = Wire.elim x gates w) :
    lineBit X (lineWords line) = (line.eval fullInterpretation x gates).toNat := by
  rcases line with ⟨op | c, w⟩
  · rw [lineWords_fn]
    have htt := ttOf_lt fun a b => op ![a, b]
    have h4 : (ttOf fun a b => op ![a, b]) >>> 4 = 0 := by
      rw [Nat.shiftRight_eq_div_pow]
      exact Nat.div_eq_of_lt htt
    have hidx : ∀ a b : Bool, a.toNat + a.toNat + b.toNat = idx a b := fun a b => by
      rw [idx]
      omega
    simp only [lineBit, Nat.shiftRight_and_one, hX, h4, Nat.zero_and, Nat.or_zero, hidx,
      testBit_ttOf]
    congr 1
    change op _ = op _
    congr 1
    funext k
    fin_cases k <;> rfl
  · rw [lineWords_con]
    simp only [lineBit, Nat.shiftRight_and_one]
    cases c <;> cases X.testBit 0 <;> rfl

/-- **The circuit on words, by lines.** After the lines of a program, the word of wire values
holds the point at the bits below `n` and the value of gate `j` at bit `n + j`. -/
private theorem circuitWord_program :
    ∀ {g : ℕ} (p : Program (fullSignature 2 Bool) n g) (x : BitString n),
      (∀ t : Fin n, (circuitWord n (progWords p) (pointWord x) g).testBit t = x t) ∧
      ∀ j : Fin g, (circuitWord n (progWords p) (pointWord x) g).testBit (n + j) =
        p.eval fullInterpretation x j
  | _, .empty, x => ⟨fun t => Cslib.BitString.testBit_equivFin x t, fun j => j.elim0⟩
  | _, @Program.gate _ _ g p line, x => by
    obtain ⟨h₁, h₂⟩ := circuitWord_program p x
    have hl := length_progWords p
    have hlt := circuitWord_lt (n := n) (Cslib.BitString.equivFin n x).isLt (progWords p) g
    rw [progWords_gate, circuitWord_succ, circuitWord_append _ _ _ _ g hl.ge,
      List.getD_append_right _ _ _ _ hl.le, hl, Nat.sub_self, List.getD_cons_zero]
    have hbit := lineBit_lineWords line (circuitWord n (progWords p) (pointWord x) g) x
      (p.eval fullInterpretation x) fun w => by
        cases w with
        | input i => simpa using h₁ i
        | gate j => simpa using h₂ j
    rw [hbit]
    refine ⟨fun t => ?_, fun j => ?_⟩
    · rw [Nat.testBit_or, Nat.testBit_shiftLeft, h₁,
        decide_eq_false (by have := t.isLt; omega), Bool.false_and, Bool.or_false]
    · refine Fin.lastCases ?_ (fun j => ?_) j
      · rw [Program.eval_gate_last, Fin.val_last, Nat.testBit_or, Nat.testBit_shiftLeft,
          Nat.testBit_lt_two_pow hlt, Bool.false_or, decide_eq_true (le_refl _), Bool.true_and,
          Nat.sub_self]
        cases line.eval fullInterpretation x (p.eval fullInterpretation x) <;> rfl
      · rw [Program.eval_gate_castSucc, Fin.val_castSucc, Nat.testBit_or, Nat.testBit_shiftLeft,
          h₂, decide_eq_false (by have := j.isLt; omega), Bool.false_and, Bool.or_false]

/-- **The circuit on words.** The bit of the output wire, after all lines, is the value of the
circuit. -/
private theorem circuitWord_circuit (C : Circuit (fullSignature 2 Bool) n 1) (x : BitString n) :
    (circuitWord n (progWords C.program) (pointWord x) C.size >>> (C.outputs 0).toNat) &&& 1 =
      (C.eval fullInterpretation x 0).toNat := by
  obtain ⟨h₁, h₂⟩ := circuitWord_program C.program x
  rw [Nat.shiftRight_and_one]
  congr 1
  change _ = Wire.elim x (C.program.eval fullInterpretation x) (C.outputs 0)
  cases C.outputs 0 with
  | input i => simpa using h₁ i
  | gate j => simpa using h₂ j

/-- The line index. -/
private abbrev cJ : Fin 48 := 19
/-- The number of lines. -/
private abbrev cS : Fin 48 := 20
/-- The address of the next input word. -/
private abbrev cAd : Fin 48 := 21
/-- The tag of the line. -/
private abbrev cTag : Fin 48 := 22
/-- The first operand word. -/
private abbrev cL : Fin 48 := 23
/-- The second operand word. -/
private abbrev cR : Fin 48 := 24
/-- A scratch register. -/
private abbrev cA : Fin 48 := 25
/-- A scratch register. -/
private abbrev cB : Fin 48 := 26
/-- The constant `4`. -/
private abbrev cFour : Fin 48 := 30

open SReg in
/-- The point word as the word of wire values, the number of lines and the first line. -/
private def circInit : Code .standard 48 := ram[
  value ← point; cAd ← #2; cS ← *cAd; cAd ← #3; cJ ← #0; cFour ← #4 ]

open SReg in
/-- One line: its three words, its value `lineBit`, into bit `n + cJ`. -/
private def circBody : Code .standard 48 := ram[
  cTag ← *cAd; cAd ← cAd + pOne; cL ← *cAd; cAd ← cAd + pOne; cR ← *cAd; cAd ← cAd + pOne;
  cA ← value >>> cL; cA ← cA &&& pOne; cB ← value >>> cR; cB ← cB &&& pOne; cA ← cA + cA;
  cA ← cA + cB; cA ← cTag >>> cA; cB ← cTag >>> cFour; cB ← cB &&& cTag; cA ← cA ||| cB;
  cA ← cA &&& pOne; cB ← numIn + cJ; cA ← cA <<< cB; value ← value ||| cA; cJ ← cJ + pOne ]

open SReg in
/-- The bit of the output wire. -/
private def circFin : Code .standard 48 := ram[
  cTag ← *cAd; value ← value >>> cTag; value ← value &&& pOne ]

/-- The value of the circuit of the input at the point word `SReg.point`, into `SReg.value`
(`exec_circuitCode`). -/
private def circuitCode : Code .standard 48 :=
  .seq circInit (.seq (.loop (.lt cJ cS) circBody) circFin)

/-- The registers that the code of the search keeps unless it names them: those from `32` on (the
family and the state of the search) and the four registers of the image. -/
abbrev SReg.Kept (j : Fin 48) : Prop :=
  32 ≤ j.val ∨ j.val = 18 ∨ j.val = 27 ∨ j.val = 28 ∨ j.val = 29

/-- **The circuit on the memory.** With the lines `L` of the input in the cells from `3` on, their
number `s` in cell `2` and the number `o` of the output wire after them, a point word
`pt < 2 ^ n` in `SReg.point`, `circuitCode` leaves bit `o` of `circuitWord n L pt s` in
`SReg.value` within `23 s + 11` instructions. -/
private theorem exec_circuitCode {w n s o pt : ℕ} (L : List LineWords) (x : Data 48)
    (hn : x.regs SReg.numIn = n) (hpt : x.regs SReg.point = pt) (h1 : x.regs pOne = 1)
    (hs : x.mem 2 = s)
    (hlines : ∀ j < s, x.mem (3 + 3 * j) = (L.getD j ⟨0, 0, 0⟩).tag ∧
      x.mem (3 + 3 * j + 1) = (L.getD j ⟨0, 0, 0⟩).left ∧
      x.mem (3 + 3 * j + 1 + 1) = (L.getD j ⟨0, 0, 0⟩).right)
    (ho : x.mem (3 + 3 * s) = o) (hw : n + s + 2 ≤ w) (h3 : 3 ≤ w) (haddr : Fits w (4 + 3 * s))
    (htag : ∀ j < s, Fits w (L.getD j ⟨0, 0, 0⟩).tag) (hpn : pt < 2 ^ n) :
    ∃ y, ExecWithin w circuitCode x y (23 * s + 11) ∧ y.mem = x.mem ∧
      y.regs SReg.value = (circuitWord n L pt s >>> o) &&& 1 ∧
      ∀ j : Fin 48, SReg.Kept j → j ≠ SReg.value → y.regs j = x.regs j := by
  have hnsw : (2 : ℕ) ^ (n + s) ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (by omega)
  have h8 : (8 : ℕ) ≤ 2 ^ w := Nat.pow_le_pow_right (n := 2) (by decide) h3
  have hw2 : w < 2 ^ w := Nat.lt_two_pow_self
  have hXlt : ∀ k ≤ s, circuitWord n L pt k < 2 ^ w := fun k hk =>
    (circuitWord_lt hpn L k).trans_le ((Nat.pow_le_pow_right (by decide) (by omega)).trans hnsw)
  -- the program writes no register of `SReg.Kept` other than the value
  have hpres : ∀ j : Fin 48, SReg.Kept j → j ≠ SReg.value → circuitCode.Preserves j := by decide
  obtain ⟨y, hy, hmy, hvy⟩ : ∃ y, ExecWithin w circuitCode x y (23 * s + 11) ∧ y.mem = x.mem ∧
      y.regs SReg.value = (circuitWord n L pt s >>> o) &&& 1 := by
    wram_exec * [circuitCode, circInit, hpt, hs]
    wram_loop_count
      (fun k z => z.mem = x.mem ∧ z.regs SReg.value = circuitWord n L pt k ∧
        z.regs cAd = 3 + 3 * k) limit s cost 21
    · exact rfl
    · intro k hk v m hidx ⟨hm, hv, ha⟩
      subst hm
      obtain ⟨t₁, t₂, t₃⟩ := hlines k hk
      have hstep := circuitWord_succ n L pt k
      generalize hX : circuitWord n L pt k = X at hv hstep
      generalize ht : L.getD k ⟨0, 0, 0⟩ = t at t₁ t₂ t₃ hstep
      have hXw : X < 2 ^ w := hX ▸ hXlt k hk.le
      have htg : Fits w t.tag := ht ▸ htag k hk
      have hX' : X ||| lineBit X t <<< (n + k) < 2 ^ w := hstep ▸ hXlt (k + 1) hk
      rw [lineBit] at hX'
      have f₁ : Fits w ((((t.tag >>> (((X >>> t.left) &&& 1) + ((X >>> t.left) &&& 1) +
          ((X >>> t.right) &&& 1))) ||| ((t.tag >>> 4) &&& t.tag)) &&& 1) <<< (n + k)) :=
        (lineBit_shiftLeft_lt X t (n + k)).trans_le
          ((Nat.pow_le_pow_right (by decide) (by omega)).trans hnsw)
      wram_exec * [circBody, hidx, hv, ha, t₁, t₂, t₃, hn, h1]
      refine ⟨by wram_simp, by wram_simp, ?_, by wram_simp; omega⟩
      wram_simp
      rw [hstep, lineBit]
    · intro v m hidx ⟨hm, hv, ha⟩
      subst hm
      have hXs : Fits w (circuitWord n L pt s) := hXlt s le_rfl
      wram_exec * [circFin, hidx, hv, ha, ho, h1]
      exact ⟨by wram_simp, by wram_simp⟩
  exact ⟨y, hy, hmy, hvy, fun j hj hv => hy.regs_eq (hpres j hj hv)⟩

/-! ### One candidate -/

/-- **The code of one candidate.** One uniform standard-basis program reading the family from its
six registers, the dimension `d` from `SReg.dim`, `2 ^ d` from `SReg.limit`, and the candidate
index from `SReg.index`: computes the assignment word, the point word into `SReg.point`, and the
value of the circuit of the input at that point into `SReg.value`. -/
def candidateCode : Code .standard 48 :=
  .seq assignCode (.seq pointCode circuitCode)

/-- The instruction bound of the point word of one candidate, in the library's Word-RAM cost
model: the scan of the `N` names for the free parameters, two pins, and `n` rows of the parameter
map, each a parity of `N + 1` bits. -/
@[expose] def pointTime (N n : ℕ) : ℕ := 21 * N + 43 + (n * (5 * N + 18) + 12)

/-- The instruction bound of one evaluation of a circuit with `s` lines on a point word. -/
@[expose] def circuitEvalTime (s : ℕ) : ℕ := 23 * s + 11

/-- **One candidate.** Let the memory hold the image of `P` at the addresses of `layout C` and the
input `encode C` below it, the four registers of the image their values, the six registers of the
family the words `W` (masks below `2 ^ N`), `SReg.dim` the dimension `d`, `SReg.limit` the count
`2 ^ d`, and `SReg.index` an index `i < 2 ^ d`, and let `p` be a point whose word is the point word
of the assignment word of `W` at `i`. Then, at every admitted width `w > d`, `candidateCode` leaves
`pointWord p` in `SReg.point` and the value of `C` at `p` in `SReg.value` within
`pointTime N n + circuitEvalTime C.size` instructions, in the library's Word-RAM cost model. It
keeps the memory, the registers from `32` on other than these two, and the four registers of the
image. -/
theorem exec_candidateCode (d : ℕ) (C : Circuit (fullSignature 2 Bool) n 1) {w i : ℕ}
    {P : PackedState} {W : FamilyWords} (x : Data 48) (p : BitString n) (hw : FitsWidth C w)
    (hdw : d < w) (hi : i < 2 ^ d) (hb : x.regs SReg.base = (layout C).base)
    (hN : x.regs SReg.argN = nameBound C) (hE : x.regs SReg.numE = eqnBound C)
    (hn : x.regs SReg.numIn = n) (hfree : x.regs SReg.free = W.free)
    (hfixed : x.regs SReg.fixed = W.fixed) (hp₁ : x.regs SReg.pin₁ = W.pin₁)
    (hr₁ : x.regs SReg.row₁ = W.row₁) (hp₂ : x.regs SReg.pin₂ = W.pin₂)
    (hr₂ : x.regs SReg.row₂ = W.row₂) (hidx : x.regs SReg.index = i)
    (hdim : x.regs SReg.dim = d) (hlim : x.regs SReg.limit = 2 ^ d)
    (lfree : W.free < 2 ^ nameBound C) (lfixed : W.fixed < 2 ^ nameBound C)
    (lp₁ : W.pin₁ < 2 ^ nameBound C) (lp₂ : W.pin₂ < 2 ^ nameBound C)
    (hI : Stored (layout C) P x.mem)
    (hP : CodeOK (nameBound C) (eqnBound C) n P)
    (hin : ∀ a < (layout C).base, x.mem a = (Data.init (encode C) : Data 48).mem a)
    (hp : pCandidateWord (nameBound C) P (W.assign (nameBound C) d i) = pointWord p) :
    ∃ y, ExecWithin w candidateCode x y
        (pointTime (nameBound C) n + circuitEvalTime C.size) ∧ y.mem = x.mem ∧
      y.regs SReg.point = pointWord p ∧
      y.regs SReg.value = (C.eval fullInterpretation p 0).toNat ∧
      ∀ j : Fin 48, SReg.Kept j → j ≠ SReg.point → j ≠ SReg.value → y.regs j = x.regs j := by
  have hWE := fits_workEnd C hw
  obtain ⟨hwN, hw7⟩ := hw
  have hNn : nameBound C = n + C.size := rfl
  have hbase : (layout C).base = 4 + 3 * C.size := rfl
  have hwe : workEnd C = (layout C).base + 5 + 5 * nameBound C + eqnBound C + n + C.size := rfl
  rw [hwe] at hWE
  obtain ⟨ilines, iout⟩ := init_encode_lines (r := 48) C
  obtain ⟨-, i₂, -⟩ := init_encode_header (r := 48) C
  -- the assignment word
  obtain ⟨y₁, e₁, m₁, A₁, lA, o₁, l₁, r₁⟩ := exec_assignCode d (w := w) (N := nameBound C)
    (i := i) (W := W) x hN hfree hfixed hp₁ hr₁ hp₂ hr₂ hidx hdim hlim hi hdw hwN lfree lfixed lp₁
    lp₂
  -- the point word
  obtain ⟨y₂, e₂, m₂, P₂, k1, r₂⟩ := exec_pointCode (w := w) (P := P) y₁
    (by regs_frame) (by regs_frame) (by regs_frame) (by regs_frame) A₁ o₁ l₁ hwN (by omega) lA
    (by fits) (m₁ ▸ hI) hP
  rw [hp] at P₂
  -- the circuit
  obtain ⟨y₃, e₃, m₃, V₃, r₃⟩ := exec_circuitCode (w := w) (n := n) (s := C.size)
    (o := (C.outputs 0).toNat) (pt := pointWord p) (progWords C.program) y₂
    (by regs_frame) P₂ k1
    (by rw [m₂, m₁, hin 2 (by omega), i₂])
    (fun j hj => by
      obtain ⟨h0, h1, h2⟩ := ilines j hj
      rw [m₂, m₁, hin _ (by omega), hin _ (by omega), hin _ (by omega)]
      exact ⟨h0, h1, h2⟩)
    (by rw [m₂, m₁, hin _ (by omega), iout]) (by omega) (by omega) (by fits)
    (fun j hj => by
      have hl := length_progWords C.program
      have := (mem_progWords C.program _ (List.getD_eq_getElem (progWords C.program) ⟨0, 0, 0⟩
        (hl.symm ▸ hj) ▸ List.getElem_mem (hl.symm ▸ hj))).1
      exact Nat.lt_of_lt_of_le (by omega : _ < 128) (Nat.pow_le_pow_right (n := 2) (by decide) hw7))
    (Cslib.BitString.equivFin n p).isLt
  rw [circuitWord_circuit] at V₃
  have hc : ∀ j : Fin 48, SReg.Kept j → j ≠ SReg.point → j ≠ SReg.value →
      candidateCode.Preserves j := by decide
  have e := e₁.seq (e₂.seq e₃)
  exact ⟨y₃, e.mono (by simp only [pointTime, circuitEvalTime]; omega), by rw [m₃, m₂, m₁],
    by regs_frame, V₃, fun j hj hp' hv => e.regs_eq (hc j hj hp' hv)⟩

end Cslib.Algorithms.WordRAM.Refuter4n
