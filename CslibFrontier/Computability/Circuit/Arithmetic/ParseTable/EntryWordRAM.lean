/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.EntryCircuit
public import CslibFrontier.Computability.WordRAM.AdditiveExact
public import CslibFrontier.Computability.WordRAM.Trace.InstructionFetch
import CslibFrontier.Foundations.Data.List.FoldMax
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatPower
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength

/-!
# Exact WordRAM for the initialized torus-entry comparison

The register machine receives framed prime-field coordinates, the shared circuit
code, a projection row and one comparison guess. The addressed work-tape bound
and the number of executed native instructions are polynomial in the encoded
input length.
-/

public section

namespace Cslib.Circuits.Arithmetic

open FiniteField.Laurent

open Turing.MultiTapeTM Cslib.Encoding Cslib.WordRAM

/-- The initial RAM input for one modular circuit comparison. -/
def modularComparisonWords (p : ℕ) (inputs : List ℕ)
    (code : List (ArithOp ℕ × List ℕ) × List ℕ) (row : List ℕ) (guess : ℕ) : List ℕ :=
  ((encProd encProjectedModularEvalArgs encNat) (((p, inputs, code), row), guess)).map Bool.toNat

/-- The framed initializer has linear length in the code and the total bits of its residue words. -/
theorem length_modularComparisonWords_le (p : ℕ) (inputs : List ℕ)
    (code : List (ArithOp ℕ × List ℕ) × List ℕ) (row : List ℕ) (guess : ℕ)
    (hinputs : ∀ a ∈ inputs, a < p) (hrow : ∀ a ∈ row, a < p) (hguess : guess < p) :
    let P := Nat.clog 2 p
    (modularComparisonWords p inputs code row guess).length ≤
      19 + 9 * P + (8 * inputs.length + 2 * row.length) * (2 * P + 1) +
        4 * (Circuit.encCode (ArithOp.encoding encNat) code).length := by
  intro P
  have hp : p ≤ 2 ^ P := Nat.le_pow_clog Nat.one_lt_two p
  have hi := length_encList_le encNat inputs
    (fun a ha => length_encNat_le_of_lt_two_pow ((hinputs a ha).trans_le hp))
  have hr := length_encList_le encNat row
    (fun a ha => length_encNat_le_of_lt_two_pow ((hrow a ha).trans_le hp))
  have hpn := length_encNat_le_of_le_two_pow hp
  have hgn := length_encNat_le_of_lt_two_pow (hguess.trans_le hp)
  unfold modularComparisonWords encProjectedModularEvalArgs encModularEvalArgs
  simp only [List.length_map, length_encProd, Nat.add_mul, Nat.mul_assoc]
  omega

/-- A single polynomial bounds both time and workspace on all inputs up to
the public length limit. Neither resource function needs to be monotone. -/
theorem exists_timeSpace_bound {T S : ℕ → ℕ} (hT : PolynomiallyBounded T)
    (hS : PolynomiallyBounded S) :
    ∃ c d : ℕ, ∀ {n limit : ℕ}, n ≤ limit →
      T n ≤ c * (limit + 1) ^ d ∧ S n ≤ c * (limit + 1) ^ d := by
  obtain ⟨c, d, h⟩ := polynomiallyBounded_iff_le.mp (hT.max hS)
  exact ⟨c, d, fun {n limit} hn => max_le_iff.mp
    ((h n).trans (Nat.mul_le_mul_left c (Nat.pow_le_pow_left (Nat.succ_le_succ hn) d)))⟩

/-- The exact-basis comparison machine has one program and polynomial address and tick budgets. -/
theorem exists_modularComparison_wordRAM :
    ∃ (r : ℕ) (proc : WordRAM.Program .exact r) (T D : ℕ → ℕ),
      PolynomiallyBounded T ∧ PolynomiallyBounded D ∧
      ∀ (p : ℕ) (inputs : List ℕ) (code : List (ArithOp ℕ × List ℕ) × List ℕ)
        (row : List ℕ) (guess L w : ℕ),
        (modularComparisonWords p inputs code row guess).length ≤ L →
        1 < w → D L < 2 ^ w →
        ∃ ticks ≤ T L, Executes w proc (.init (modularComparisonWords p inputs code row guess))
          (decide (guess < projectedModularEval ((p, inputs, code), row))).toNat ticks := by
  obtain ⟨r, proc, T, D, hT, hD, he⟩ :=
    computableInPolyTime_acceptsProjectedModularEval.exists_exactWordRAM_bool
  obtain ⟨c, d, hbound⟩ := exists_timeSpace_bound hT hD
  let limit := fun n : ℕ => c * (n + 1) ^ d
  have hlimit : PolynomiallyBounded limit := .of_forall_le c d fun _ => le_rfl
  refine ⟨r, proc, limit, limit, hlimit, hlimit, ?_⟩
  intro p inputs code row guess L w hL _ hb
  have hlength : ((encProd encProjectedModularEvalArgs encNat)
      (((p, inputs, code), row), guess)).length ≤ L := by
    simpa only [modularComparisonWords, List.length_map] using hL
  obtain ⟨ht, hd⟩ := hbound hlength
  obtain ⟨ticks, hticks, hrun⟩ := he (((p, inputs, code), row), guess) w (hd.trans_lt hb)
  exact ⟨ticks, hticks.trans ht, hrun⟩

section PublicInstructionTable

open WordRAM.RegisterTrace Jobs Compiler

/-- The largest operand in a precompiled exact program's public instruction rows. -/
def nativeProgramOperandBound {r : ℕ} (proc : WordRAM.Program .exact r) : ℕ :=
  (proc.map fun i =>
    let f := fields (some (Instruction.native i))
    max f.a (max f.b f.c)).foldl max 0

/-- The public trace uses the same program under the native instruction tag, with all
three instruction fields fitting once the fixed operand bound fits. -/
theorem nativeProgram_to_public {r w : ℕ} (proc : WordRAM.Program .exact r)
    (hw : Fits w (nativeProgramOperandBound proc)) :
    let pub := proc.map Instruction.native
    erase pub = proc ∧
      ∀ pc : ℕ, let f := fields pub[pc]?; Fits w f.a ∧ Fits w f.b ∧ Fits w f.c := by
  intro pub
  constructor
  · apply List.ext_getElem?
    intro pc
    by_cases hi : pc < proc.length
    · simp [pub, getElem?_erase, List.getElem?_eq_getElem hi]
    · simp [pub, getElem?_erase, List.getElem?_eq_none (Nat.le_of_not_gt hi)]
  · intro pc f
    by_cases hi : pc < proc.length
    · let g := fields (some (Instruction.native proc[pc]))
      have hf : f = g := by
        simp only [f, pub, List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some, g]
      have hmax : max g.a (max g.b g.c) ≤ nativeProgramOperandBound proc :=
        List.mem_le_foldl_max (List.mem_map.mpr ⟨proc[pc], List.getElem_mem hi, rfl⟩)
      have ha := (le_max_left g.a (max g.b g.c)).trans hmax
      have hb := (le_max_left g.b g.c).trans ((le_max_right _ _).trans hmax)
      have hc := (le_max_right g.b g.c).trans ((le_max_right _ _).trans hmax)
      rw [hf]
      exact ⟨ha.trans_lt hw, hb.trans_lt hw, hc.trans_lt hw⟩
    · have hf : f = fields (none : Option (Instruction .exact r)) := by
        simp [f, pub, List.getElem?_eq_none (Nat.le_of_not_gt hi)]
      rw [hf]
      exact ⟨Nat.two_pow_pos _, Nat.two_pow_pos _, Nat.two_pow_pos _⟩

end PublicInstructionTable

namespace ParseTable

open CartierRow MvPolynomial

variable {k : Type*} [Field k] [Finite k] {p a b : ℕ} [Fact p.Prime] [CharP k p]
  [Algebra (ZMod p) k]

/-- Source and projection advice in two row-major tables. Their row index is a base-field
basis index and their column index is an auxiliary-field basis index. -/
noncomputable def torusBasisWords (B : Module.Basis (Fin a) (ZMod p) k) (U : ℕ)
    (V : Module.Basis (Fin b) (ZMod p) (EvaluationField k p U)) : List ℕ × List ℕ :=
  (List.ofFn (fun j : Fin (a * b) =>
      (V.equivFun (algebraMap k (EvaluationField k p U) (B (finProdFinEquiv.symm j).1))
        (finProdFinEquiv.symm j).2).val),
    List.ofFn (fun j : Fin (a * b) =>
      (extendCoordinate U (B.coord (finProdFinEquiv.symm j).1) (V (finProdFinEquiv.symm j).2)).val))

/-- Each table occupies exactly the product of the two basis dimensions. -/
theorem torusBasisWords_lengths (B : Module.Basis (Fin a) (ZMod p) k) (U : ℕ)
    (V : Module.Basis (Fin b) (ZMod p) (EvaluationField k p U)) :
    (torusBasisWords B U V).1.length = a * b ∧ (torusBasisWords B U V).2.length = a * b := by
  simp [torusBasisWords]

/-- Lookup at the same row-major address reads the source and projection coordinates. -/
theorem torusBasisWords_lookup (B : Module.Basis (Fin a) (ZMod p) k) (U : ℕ)
    (V : Module.Basis (Fin b) (ZMod p) (EvaluationField k p U)) (i : Fin a) (j : Fin b) :
    let j₀ := (finProdFinEquiv (i, j) : Fin (a * b)).val
    ((torusBasisWords B U V).1.getD j₀ 0, (torusBasisWords B U V).2.getD j₀ 0) =
      ((V.equivFun (algebraMap k (EvaluationField k p U) (B i)) j).val,
        (extendCoordinate U (B.coord i) (V j)).val) := by
  intro j₀
  have hj : j₀ < a * b := (finProdFinEquiv (i, j)).isLt
  simp only [torusBasisWords, List.getD, List.getElem?_ofFn, dite_eq_left hj, Option.getD_some]
  change ((V.equivFun (algebraMap k (EvaluationField k p U)
      (B (finProdFinEquiv.symm (finProdFinEquiv (i, j))).1))
        (finProdFinEquiv.symm (finProdFinEquiv (i, j))).2).val,
    (extendCoordinate U (B.coord (finProdFinEquiv.symm (finProdFinEquiv (i, j))).1)
      (V (finProdFinEquiv.symm (finProdFinEquiv (i, j))).2)).val) = _
  rw [Equiv.symm_apply_apply]


/-- Every stored basis coordinate fits in a prime-field word. -/
theorem torusBasisWords_fits (B : Module.Basis (Fin a) (ZMod p) k) (U : ℕ)
    (V : Module.Basis (Fin b) (ZMod p) (EvaluationField k p U)) :
    (∀ x ∈ (torusBasisWords B U V).1, x < p) ∧
      (∀ x ∈ (torusBasisWords B U V).2, x < p) := by
  constructor <;> intro x hx <;>
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx <;> exact ZMod.val_lt _


/-- The basis advice fits in the same binary residue bound as the evaluator inputs. -/
theorem length_encTorusBasisWords_le (B : Module.Basis (Fin a) (ZMod p) k) (U : ℕ)
    (V : Module.Basis (Fin b) (ZMod p) (EvaluationField k p U)) :
    ((encProd (encList encNat) (encList encNat)) (torusBasisWords B U V)).length ≤
      3 * (a * b) * (2 * Nat.clog 2 p + 1) + 1 := by
  have hp := Nat.le_pow_clog Nat.one_lt_two p
  obtain ⟨h₁, h₂⟩ := torusBasisWords_fits B U V
  obtain ⟨hl₁, hl₂⟩ := torusBasisWords_lengths B U V
  have hleft := length_encList_le encNat (torusBasisWords B U V).1
    (fun x hx => length_encNat_le_of_lt_two_pow ((h₁ x hx).trans_le hp))
  have hright := length_encList_le encNat (torusBasisWords B U V).2
    (fun x hx => length_encNat_le_of_lt_two_pow ((h₂ x hx).trans_le hp))
  rw [hl₁] at hleft
  rw [hl₂] at hright
  rw [length_encProd, Nat.mul_assoc]
  omega

/-- A source row initializes exactly the prescribed embedded base-field basis value. -/
theorem torusBasisWords_source (B : Module.Basis (Fin a) (ZMod p) k) (U : ℕ)
    (V : Module.Basis (Fin b) (ZMod p) (EvaluationField k p U)) (i : Fin a) :
    V.equivFun.symm (fun j : Fin b =>
      (((torusBasisWords B U V).1.getD (finProdFinEquiv (i, j)).val 0 : ℕ) : ZMod p)) =
      algebraMap k (EvaluationField k p U) (B i) := by
  apply V.equivFun.injective
  rw [LinearEquiv.apply_symm_apply]
  funext j
  have hs : (torusBasisWords B U V).1.getD (finProdFinEquiv (i, j)).val 0 =
      (V.equivFun (algebraMap k (EvaluationField k p U) (B i)) j).val :=
    congrArg Prod.fst (torusBasisWords_lookup B U V i j)
  rw [hs, ZMod.natCast_zmod_val]

variable {m n s : ℕ} [Fintype (DegreeIndex m n)]

/-- Initialized graph-entry queries run on one exact-basis processor. Both the code and the
processor are independent of the queried index, torus point and comparison guess.
The projection row is read from the same basis table for every query. -/
theorem exists_graph_torus_entry_wordRAM {N W : ℕ} (B : Module.Basis (Fin a) (ZMod p) k)
    (u S H : ℕ) (r : Param m s n → GraphCutAdvice (Param m s n) k)
    (chart : Option (Param m s n)) (v : Param m s n → k)
    (V : Module.Basis (Fin b) (ZMod p) (EvaluationField k p ((p ^ u - 1) * S)))
    (point : Option (Param m s n) → Fin N) (digits : Option (Param m s n) → Fin W → Fin N)
    (source : Fin N) :
    let g (l : Param m s n) := (r l).equation chart l (v l)
    let U := (p ^ u - 1) * S
    let E := EvaluationField k p U
    let h := Fintype.card (Param m s n)
    let A := 2 + m + n * ((s + 1) * (2 * m + 3 * n * (s + 1) ^ 2)) + (3 * h + 12)
    let G := (6 + h * (A + 1) + (binaryPowerCircuit (1 : E) (p ^ u - 1)).size +
      (h + 1) * (4 * W + 4)) * (b * (1 + 4 * b ^ 2))
    let X := Nat.clog 2 (N * b + G + 1)
    let P := Nat.clog 2 p
    let C := 2 * (G * (2 * (2 * (P + 2) + 1 + 2 * (2 * X + 1)) + 1)) + 1 + b * (2 * X + 1)
    let L := 19 + 9 * P + (8 * (N * b) + 2 * b) * (2 * P + 1) + 4 * C
    ∃ (d : ℕ) (proc : WordRAM.Program .exact d) (T D : ℕ → ℕ)
      (code : List (ArithOp ℕ × List ℕ) × List ℕ),
      PolynomiallyBounded T ∧ PolynomiallyBounded D ∧
      (Circuit.encCode (ArithOp.encoding encNat) code).length ≤ C ∧
      ∀ (i j : Index (Param m s n) (Fin a) H) (μ : Option (Param m s n) → ℤ)
        (z : Option (Param m s n) → Eˣ) (bits : Option (Param m s n) → Cslib.BitString W)
        (x : Fin N → E) (guess w : ℕ),
        EntryInBox (p ^ u) S i.1.val μ j.1.val →
        (∀ l, (Cslib.BitString.equivFin W (bits l)).val =
          Nat.card Eˣ - (readExponent (p ^ u) (j.1.val - μ) l - i.1.val l).toNat) →
        (∀ l, x (point l) = ↑(z l)) →
        (∀ l e, x (digits l e) = Cslib.BitString.bitVal E (bits l e)) →
        x source = algebraMap k E (B i.2) →
        guess < p → 1 < w → D L < 2 ^ w →
        let inputs := List.ofFn (fun l : Fin (N * b) =>
          (V.equivFun (x (finProdFinEquiv.symm l).1) (finProdFinEquiv.symm l).2).val)
        let row := List.ofFn (fun l : Fin b =>
          (torusBasisWords B U V).2.getD (finProdFinEquiv (j.2, l)).val 0)
        ∃ ticks ≤ T L, Executes w proc (.init (modularComparisonWords p inputs code row guess))
          (decide (guess < polynomialEntryThreshold B u S H g μ i j z)).toNat ticks := by
  intro g U E h A G X P C L
  obtain ⟨size, hsize, code, hcode, he⟩ :=
    exists_graph_torus_entry_code B u S H r chart v V point digits source
  have hg : size * (b * (1 + 4 * b ^ 2)) ≤ G := Nat.mul_le_mul_right _ hsize
  have hx : Nat.clog 2 (N * b + size * (b * (1 + 4 * b ^ 2)) + 1) ≤ X :=
    Nat.clog_mono_right 2 (by omega)
  have hc : (Circuit.encCode (ArithOp.encoding encNat) code).length ≤ C :=
    hcode.trans (by
      change _ ≤ 2 * (G * (2 * (2 * (P + 2) + 1 + 2 * (2 * X + 1)) + 1)) + 1 +
        b * (2 * X + 1)
      gcongr)
  obtain ⟨d, proc, T, D, hT, hD, hp⟩ := exists_modularComparison_wordRAM
  refine ⟨d, proc, T, D, code, hT, hD, hc, ?_⟩
  intro i j μ z bits x guess w hbox hbits hpoint hdigit hsource hguess hw hDfit inputs row
  have hrow : row = List.ofFn (fun l => (extendCoordinate U (B.coord j.2) (V l)).val) := by
    unfold row
    congr 1
    funext l
    exact congrArg Prod.snd (torusBasisWords_lookup B U V j.2 l)
  have hval : projectedModularEval ((p, inputs, code), row) =
      polynomialEntryThreshold B u S H g μ i j z := by
    rw [hrow]
    exact he i j μ z bits x hbox hbits hpoint hdigit hsource
  have hinit : (modularComparisonWords p inputs code row guess).length ≤ L := by
    have hinputs' : ∀ x ∈ inputs, x < p := by
      intro y hy
      obtain ⟨l, rfl⟩ := List.mem_ofFn.mp hy
      exact ZMod.val_lt _
    have hrow' : ∀ x ∈ row, x < p := by
      rw [hrow]
      intro y hy
      obtain ⟨l, rfl⟩ := List.mem_ofFn.mp hy
      exact ZMod.val_lt _
    refine (length_modularComparisonWords_le p inputs code row guess hinputs' hrow' hguess).trans ?_
    simp only [inputs, row, L, P, List.length_ofFn]
    omega
  obtain ⟨ticks, hticks, hex⟩ := hp p inputs code row guess L w hinit hw hDfit
  exact ⟨ticks, hticks, hval ▸ hex⟩

end ParseTable

end Cslib.Circuits.Arithmetic

end
