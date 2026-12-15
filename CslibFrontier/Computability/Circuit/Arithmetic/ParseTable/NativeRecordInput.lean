/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeRecordVerifier

/-!
# The packed coefficient-verifier input

The records, signed wiring bits and dense exponent query occupy three consecutive read-only
regions. The verifier uses their sizes to locate its scratch memory. This layout realizes
the coefficient-counting API with a concrete input image and gives exact clock and space
formulas for the native checker.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 16, Lemma 16.2][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.RecordWords.NativeVerifier
open Cslib.WordRAM Traversal

/-- A contiguous allocation for all read-only inputs, followed by the reusable leaf bank,
address stream, shared parameter bank and the preorder stack. -/
@[expose] def packedLayout (s n k p : ℕ) : Layout :=
  let wires := (p * k) * 6
  let query := wires + p * n
  let leaves := query + counterSpan (n * 2) s n
  let addresses := leaves + n * 2
  ⟨0, wires, query, leaves, addresses, addresses + p * k⟩

/-- Total number of memory cells, including the largest pending stack. -/
@[expose] def space (s n k p : ℕ) := stackBase (packedLayout s n k p) s n + 2 * (1 + k)

/-- The wire array ends at the dense query, before all the scratch regions. -/
theorem packedLayout_query_le_space (s n k p : ℕ) :
    (packedLayout s n k p).query ≤ space s n k p := by
  dsimp only [space, stackBase, packedLayout]
  omega

/-- The guessed words occupy the initial segment before the wires. -/
theorem records_fit {w s n k p : ℕ} (h : Fits w (space s n k p)) :
    Fits w (0 + p * k * 6) :=
  h.of_le ((Nat.zero_add _).le.trans
    ((Nat.le_add_right _ (p * n)).trans (packedLayout_query_le_space s n k p)))

/-- The packed layout satisfies the native checker's separation and capacity bounds. -/
theorem packedLayout_valid {s n k p w : ℕ} (h : Fits w (space s n k p)) (hp : Fits w p) :
    (packedLayout s n k p).Valid w s n k p := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hp⟩
  · change 0 + p * (6 * k) ≤ p * k * 6 + p * n + _
    rw [Nat.mul_comm 6 k, ← Nat.mul_assoc, Nat.zero_add]
    omega
  · exact Nat.le_add_right _ _
  · exact le_rfl
  · exact le_rfl
  · exact le_rfl
  · exact h.of_le (Nat.le_add_right _ _)

private abbrev cells (s n k p : ℕ) := p * k * 6 + (p * n + counterSpan (n * 2) s n)

private def image {s n k p : ℕ} (rows : Fin p → Fin k → Fin 6 → ℕ)
    (words : Fin p → Fin n → Bool) (ν : Param (n * 2) s n →₀ ℕ) :
    Fin (cells s n k p) → ℕ :=
  Fin.append (fun j : Fin ((p * k) * 6) =>
    let (row, f) := finProdFinEquiv.symm j
    let (i, k) := finProdFinEquiv.symm row
    rows i k f) (Fin.append (fun j : Fin (p * n) =>
      let (i, k) := finProdFinEquiv.symm j
      (words i k).toNat) (fun j => ν ((counterIndex (n * 2) s n).symm j)))

/-- The concrete initial memory stores six words per guessed record, one bit per signed
wiring position, and one target multiplicity per parameter in mixed-radix order. -/
def inputMemory {s n k p : ℕ} (rows : Fin p → Fin k → Fin 6 → ℕ)
    (words : Fin p → Fin n → Bool) (ν : Param (n * 2) s n →₀ ℕ) (a : ℕ) : ℕ :=
  if h : a < cells s n k p then image rows words ν ⟨a, h⟩ else 0

private theorem read_image {s n k p : ℕ} (rows : Fin p → Fin k → Fin 6 → ℕ)
    (words : Fin p → Fin n → Bool) (ν : Param (n * 2) s n →₀ ℕ)
    (j : Fin (cells s n k p)) :
    inputMemory rows words ν j.val = image rows words ν j := by simp [inputMemory, j.isLt]

/-- Until the record area is populated, every certificate field reads as zero. -/
theorem inputMemory_blank {s n k p w : ℕ} (words : Fin p → Fin n → Bool)
    (ν : Param (n * 2) s n →₀ ℕ) (a : ℕ) (ha : a < p * k * 6) :
    inputMemory (rawWords (p := p) (k := k) (w := w) fun _ _ _ _ => false) words ν a = 0 := by
  let i : Fin (p * k * 6) := ⟨a, ha⟩
  change inputMemory _ words ν (Fin.castAdd (p * n + counterSpan (n * 2) s n) i).val = 0
  rw [read_image, image, Fin.append_left]
  simp [rawWords]

/-- The region beyond the packed query is untouched. -/
theorem inputMemory_of_cells_le {s n k p : ℕ} (rows : Fin p → Fin k → Fin 6 → ℕ)
    (words : Fin p → Fin n → Bool) (ν : Param (n * 2) s n →₀ ℕ) (a : ℕ)
    (ha : p * k * 6 + (p * n + counterSpan (n * 2) s n) ≤ a) :
    inputMemory rows words ν a = 0 := by
  rw [inputMemory, dite_eq_right (Nat.not_lt.mpr ha)]

/-- Read one field of one processor's raw certificate. -/
theorem inputMemory_record {s n k p : ℕ} (rows : Fin p → Fin k → Fin 6 → ℕ)
    (words : Fin p → Fin n → Bool) (ν : Param (n * 2) s n →₀ ℕ)
    (i : Fin p) (j : Fin k) (f : Fin 6) :
    inputMemory rows words ν
      ((packedLayout s n k p).records + i.val * (6 * k) + 6 * j.val + f.val) =
      rows i j f := by
  let pos := finProdFinEquiv (finProdFinEquiv (i, j), f)
  have he : (packedLayout s n k p).records + i.val * (6 * k) + 6 * j.val + f.val = pos.val := by
    simp only [packedLayout, pos, finProdFinEquiv, Equiv.coe_fn_mk]
    ring
  rw [he, ← Fin.val_castAdd (m := p * n + counterSpan (n * 2) s n) pos, read_image]
  simp only [image, Fin.append_left, pos, Equiv.symm_apply_apply]

/-- Read one signed wiring bit of one processor. -/
theorem inputMemory_wire {s n k p : ℕ} (rows : Fin p → Fin k → Fin 6 → ℕ)
    (words : Fin p → Fin n → Bool) (ν : Param (n * 2) s n →₀ ℕ) (i : Fin p) (j : Fin n) :
    inputMemory rows words ν ((packedLayout s n k p).wires + i.val * n + j.val) =
      (words i j).toNat := by
  let pos := finProdFinEquiv (i, j)
  let ix := Fin.natAdd (p * k * 6) (Fin.castAdd (counterSpan (n * 2) s n) pos)
  have he : (packedLayout s n k p).wires + i.val * n + j.val = ix.val := by
    simp only [packedLayout, ix, pos, finProdFinEquiv, Fin.val_natAdd, Fin.val_castAdd,
      Equiv.coe_fn_mk]
    ring
  rw [he, read_image]
  simp only [ix, image, Fin.append_left, Fin.append_right, pos, Equiv.symm_apply_apply]

/-- Read the target exponent of one parameter. -/
theorem inputMemory_query {s n k p : ℕ} (rows : Fin p → Fin k → Fin 6 → ℕ)
    (words : Fin p → Fin n → Bool) (ν : Param (n * 2) s n →₀ ℕ) (a : Param (n * 2) s n) :
    inputMemory rows words ν ((packedLayout s n k p).query + (counterIndex (n * 2) s n a).val) =
      ν a := by
  let ix := Fin.natAdd (p * k * 6) (Fin.natAdd (p * n) (counterIndex (n * 2) s n a))
  rw [show (packedLayout s n k p).query + (counterIndex (n * 2) s n a).val = ix.val by
    change _ + _ + _ = _ + (_ + _); omega, read_image]
  simp [ix, image, Fin.append_right]

/-- With the contiguous input image, counting the raw binary certificates accepted by the
fixed verifier needs only numerical width and workspace bounds. -/
theorem coeff_eq_card_packed {A : Type*} [Fintype A] {w n s p : ℕ}
    (hm : n * 2 ≤ 2 ^ w) (hs : s < 2 ^ w) (hn : n < 2 ^ w) (hw : 1 < 2 ^ w)
    (hp : Fits w p) (hc : Fits w (space s n (2 * n - 1) p))
    (word : A → Fin p → Fin n → Bool) (ν : Param (n * 2) s n →₀ ℕ) :
    (wiringPolynomial s word).coeff ν =
      (Nat.card {z : A × (Fin p → Fin (2 * n - 1) → Fin 6 → BitString w) //
        Admits w (initial (packedLayout s n (2 * n - 1) p) s n (2 * n - 1) p
          (inputMemory (rawWords z.2) (word z.1) ν)) (ticks s n (2 * n - 1) p)} : ℤ) :=
  coeff_eq_card_native _ (packedLayout_valid hc hp) hm hs hn hw hc _ _ _
    (fun _ => inputMemory_record _ _ _) (fun _ => inputMemory_wire _ _ _)
    (fun _ => inputMemory_query _ _ _)

/-- Exact number of memory cells in the contiguous layout. -/
theorem space_eq (s n k p : ℕ) :
    space s n k p = (7 * k + n) * p + 2 * counterSpan (n * 2) s n + 2 * n + 2 * (1 + k) := by
  unfold space stackBase packedLayout
  dsimp only
  ring

/-- The actual clock is linear in the number of processor records plus one dense parameter scan. -/
theorem ticks_eq (s n k p : ℕ) :
    ticks s n k p = (104 * k + 22 * n + 60) * p + 14 * counterSpan (n * 2) s n + 16 := by
  unfold ticks CoefficientQuery.ticks LeafBatch.ticks
  ring

/-- For the actual certificate length, the processor-dependent part of the clock costs at
most `230 * n + 60` ticks per processor. -/
theorem ticks_parse_le (s n p : ℕ) :
    ticks s n (2 * n - 1) p ≤ (230 * n + 60) * p + 14 * counterSpan (n * 2) s n + 16 := by
  rw [ticks_eq]
  gcongr
  omega

/-- For the same certificate, the processor-dependent part of the memory uses at most
fifteen cells per input position per processor. -/
theorem space_parse_le (s n p : ℕ) :
    space s n (2 * n - 1) p ≤ (15 * n) * p + 2 * counterSpan (n * 2) s n + 6 * n + 2 := by
  rw [space_eq]
  have hp := Nat.mul_le_mul_right p (show 7 * (2 * n - 1) + n ≤ 15 * n by omega)
  omega

private theorem inputMemory_fits {s n k p w : ℕ} (z : Fin p → Fin k → Fin 6 → BitString w)
    (words : Fin p → Fin n → Bool) (ν : Param (n * 2) s n →₀ ℕ) (hw : Fits w 1)
    (hq : ∀ a, Fits w (ν a)) (a : ℕ) : Fits w (inputMemory (rawWords z) words ν a) := by
  unfold inputMemory
  split
  · rename_i ha
    let ix : Fin (cells s n k p) := ⟨a, ha⟩
    change Fits w (image (rawWords z) words ν ix)
    refine Fin.addCases (m := p * k * 6) (n := p * n + counterSpan (n * 2) s n)
      (motive := fun j => Fits w (image (rawWords z) words ν j)) ?_ ?_ ix
    · intro j
      simp only [image, Fin.append_left]
      exact (BitString.equivFin w _).isLt
    · intro j
      refine Fin.addCases (m := p * n) (n := counterSpan (n * 2) s n) ?_ ?_ j
      · intro q
        simp only [image, Fin.append_right, Fin.append_left]
        exact hw.of_le (Bool.toNat_le _)
      · intro q
        simp only [image, Fin.append_right]
        exact hq _
  · exact fits_zero _

/-- Every register and memory cell of the packed verifier is a machine word when the
processor count, workspace, stride, and target multiplicities fit. The other cells are zero. -/
theorem initial_bounded {s n k p w : ℕ} (z : Fin p → Fin k → Fin 6 → BitString w)
    (words : Fin p → Fin n → Bool) (ν : Param (n * 2) s n →₀ ℕ)
    (hp : Fits w p) (hc : Fits w (space s n k p)) (hstride : Fits w (6 * (k + 1)))
    (hq : ∀ a, Fits w (ν a)) :
    (initial (packedLayout s n k p) s n k p (inputMemory (rawWords z) words ν)).Bounded w := by
  let L := packedLayout s n k p
  let mem := inputMemory (rawWords z) words ν
  have h := packedLayout_valid hc hp
  have h6 : Fits w 6 := hstride.of_le (by omega)
  have hone : Fits w 1 := h6.of_le (by decide)
  have hstr : Fits w (6 * k) := hstride.of_le (by omega)
  have hstack : Fits w (stackBase L s n) := h.end_fits
  have hspan := hstack.of_le (Nat.le_add_left (counterSpan (n * 2) s n) L.parameters)
  have hleaf := hspan.of_le (Nat.le_add_right ((s + 1) * (n * 2)) _)
  have hm := hleaf.of_le (Nat.le_mul_of_pos_left (n * 2) (Nat.succ_pos s))
  have htail := hspan.of_le (Nat.le_add_left
    ((s + 1) * ((n + 1) * ((n + 1) * ((s + 1) * (s + 1))))) ((s + 1) * (n * 2)))
  have hs := htail.of_le (Nat.le_mul_of_pos_right (s + 1) (by positivity))
  have hn := htail.of_le ((Nat.le_mul_of_pos_right (n + 1) (by positivity)).trans
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos s)))
  have hk : Fits w k := hstr.of_le (by omega)
  have htwo : Fits w 2 := h6.of_le (by decide)
  have hz := fits_zero w
  refine ⟨fun i => ?_, inputMemory_fits z words ν hone hq⟩
  refine Fin.addCases (m := 25) (n := 72)
    (motive := fun i => Fits w ((initial L s n k p mem).regs i)) ?_ ?_ i
  · intro j
    simp only [initial, Forest.withBank, Fin.append_left]
    fin_cases j <;> first
      | exact hz
      | exact hone
      | exact htwo
      | exact hm
      | exact hs
      | exact hn
      | exact hstr
      | exact hp
      | exact hstack
      | exact hk
  · intro j
    simp only [initial, Forest.withBank, Fin.append_right]
    exact CoefficientQuery.initial_fits L h mem hstr h6 j

end Cslib.Circuits.Arithmetic.ParseTable.RecordWords.NativeVerifier
