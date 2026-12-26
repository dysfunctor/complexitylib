/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.TwoSAT.Defs
public import CslibFrontier.Computability.WordRAM.ListOutput
public import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Algorithms.WordRAM.DFS.Programs
import CslibFrontier.Algorithms.WordRAM.TwoSAT.ClauseCheck
import CslibFrontier.Algorithms.WordRAM.TwoSAT.Extract
import CslibFrontier.Algorithms.WordRAM.TwoSAT.ImplCSR
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import CslibFrontier.Foundations.Data.List.Fold
import CslibFrontier.Tactic.UpdateSimp
import Mathlib.Data.List.GetD

/-!
# End-to-end linear-time Word-RAM 2-SAT solver (`solver`, `program`)

Proves input-fit and output-decoding specifications (`Instance.inputFits_encode`,
`decodeAnswer_answerWords`, `answerWords_eq_nil_iff`, `eval_of_decodeAnswer_eq_some`) and combines
clause validation, CSR implication-graph construction, Kosaraju SCC indexing, and witness extraction
into `solver` and `program`, proving `O(n + |φ|)` execution (`solver_spec`, `program_spec`,
`computesListInTime_program`), width-independence, and determinism.
-/

public section

namespace Cslib.Algorithms.WordRAM.TwoSAT

open Cslib.Logic.PL Cslib.WordRAM
open Cslib.Algorithms.Lean.DFS Cslib.Algorithms.Lean.TwoSAT
open Cslib.Algorithms.WordRAM.ClauseCode
open Reg Cslib.Algorithms.WordRAM.DFS Cslib.Algorithms.WordRAM.DFS.Reg

attribute [local wram_arith] Instance.wordBound Instance.outAddrBase Instance.workBase kOffAddr
  kEdgeAddr kRevOffAddr kRevEdgeAddr kCurAddr kVisAddr kOrdAddr kStkAddr kCompAddr kTopAddr

namespace Instance

/-- Every word of `G.encode`, together with its length, fits in any word width admitting
`G.wordBound`. -/
theorem inputFits_encode (G : Instance) {w : ℕ} (hfit : Fits w G.wordBound) :
    InputFits w G.encode := by
  have := G.encode_length
  refine ⟨by wram_omega, fun v hv => ?_⟩
  simp only [encode, List.mem_cons, List.mem_flatMap, encodeClauseBy, List.mem_map] at hv
  rcases hv with rfl | rfl | ⟨c, hc, rfl | ⟨ℓ, _, rfl⟩⟩
  · wram_omega
  · wram_omega
  · have : c.length ≤ G.totalLits := List.le_sum_of_mem (List.mem_map_of_mem hc)
    wram_omega
  · have := ℓ.1.isLt
    have := Bool.toNat_le ℓ.2
    unfold litCodeBy
    wram_omega

end Instance

/-- Decoding `answerWords G` recovers `TwoSAT.solveFin G.n G.φ` losslessly. -/
@[simp]
theorem decodeAnswer_answerWords (G : Instance) :
    decodeAnswer G (answerWords G) = solveFin G.n G.φ := by
  unfold answerWords
  cases h : solveFin G.n G.φ with
  | none => rfl
  | some σ =>
    have hall :
        (((List.finRange G.n).map fun v => (σ v).toNat).all fun b => b == 0 || b == 1) = true := by
      rw [List.all_map, List.all_eq_true]
      intro v _
      dsimp only [Function.comp]
      cases σ v <;> rfl
    simp only [encodeAssignment, decodeAnswer, List.length_map, List.length_finRange,
      beq_self_eq_true, hall, Bool.and_self, ↓reduceIte, Option.some.injEq]
    funext v
    have hv : v.val < ((List.finRange G.n).map fun u => (σ u).toNat).length := by
      simp only [List.length_map, List.length_finRange]
      exact v.isLt
    rw [List.getD_eq_getElem _ 0 hv]
    cases hσ : σ v <;> simp [hσ]

/-- `answerWords G` is empty if and only if `G.φ` is either not width-at-most-`2` or
unsatisfiable. -/
theorem answerWords_eq_nil_iff (G : Instance) :
    answerWords G = [] ↔ ¬ ((∀ c ∈ G.φ, c.length ≤ 2) ∧ G.φ.Satisfiable) := by
  rw [← isSome_solveFin_iff, answerWords]
  cases solveFin G.n G.φ <;> simp [encodeAssignment]

/-- Any assignment decoded from `answerWords G` witnesses width `≤ 2` and satisfies `G.φ`. -/
theorem eval_of_decodeAnswer_eq_some {G : Instance} {σ : Fin G.n → Bool}
    (h : decodeAnswer G (answerWords G) = some σ) :
    (∀ c ∈ G.φ, c.length ≤ 2) ∧ G.φ.eval σ = true := by
  exact solveFin_eq_some (decodeAnswer_answerWords G ▸ h)

/-- Structured standard-basis Word-RAM solver for 2-SAT. -/
def solver : Code .standard 28 :=
  headerSetupCode.seq
    (checkClausesCode.seq
      (.branch (.eq compIdxReg cOne)
        (.branch (.eq nv cZero)
          (ram[ *outBase ← cOne; addr ← outBase + cOne; *addr ← cOne ])
          (setupWorkRegsCode.seq
            (buildImplCSRCode.seq
              (sccIndexCode.seq extractAssignmentCode))))
        (ram[ *outBase ← cZero ])))

/-- Flat standard-basis Word-RAM 2-SAT program returning `answerWords G` via `ExecutesList`. -/
def program : Program .standard 28 := solver.program outBase

/-- Structured execution of `solver` computes `answerWords G` at `outAddrBase` within
`512 * (G.n + G.φ.length + 1) - 1` instructions. -/
theorem solver_spec (G : Instance) {w : ℕ} (hfit : Fits w G.wordBound) :
    ∃ y, ExecWithin w solver (Data.init G.encode) y (512 * (G.n + G.φ.length + 1) - 1) ∧
      y.regs outBase = G.outAddrBase ∧ outputList y.mem (y.regs outBase) = answerWords G := by
  have hm1 : (Data.init G.encode : Data 28).mem 1 = G.n := rfl
  have hm2 : (Data.init G.encode : Data 28).mem 2 = G.φ.length := rfl
  have hge := G.encode_length
  have hlen_enc : 3 + (G.φ.flatMap (encodeClauseBy Fin.val)).length = G.encode.length + 1 := by
    simp only [Instance.encode, List.length_cons]; omega
  have hob : G.encode.length + 1 = G.outAddrBase := rfl
  wram_exec * [solver, headerSetupCode, checkClausesCode, Data.init_regs, Data.init_mem_zero, hm1,
    hm2, hob]
  wram_call (checkClausesLoop_spec G hfit G.φ 0 3 true) [hlen_enc, clauseMemAt_init G]
    with s₂ ⟨hs₂_mem, hs₂_ok, hs₂_fr⟩
  replace hs₂_ok : s₂.regs compIdxReg = (checkClauses G.φ).toNat := hs₂_ok
  cases hchk : checkClauses G.φ <;> rw [hchk] at hs₂_ok
  · -- Invalid clause width: return `[]`
    wram_exec * [hs₂_fr, hs₂_ok]
    wram_simp [hs₂_fr]
    simp [outputList, answerWords, solveFin, solve, hchk]
  -- Valid 2-CNF: every clause has `1 ≤ length ≤ 2`
  obtain ⟨hw_φ, hnil_φ⟩ := (checkClauses_eq_true_iff G.φ).1 hchk
  have hcs_φ : ∀ c ∈ G.φ, 1 ≤ c.length ∧ c.length ≤ 2 := fun c hc =>
    ⟨List.length_pos_of_ne_nil fun h => hnil_φ (h ▸ hc), hw_φ c hc⟩
  by_cases hn0 : G.n = 0
  · -- `G.n = 0`: `G.φ = []`, `answerWords G = [1]`
    have hφ_nil : G.φ = [] := List.eq_nil_iff_forall_not_mem.2 fun c hc => by
      obtain ⟨ℓ, -⟩ := List.exists_mem_of_length_pos (hcs_φ c hc).1
      have := ℓ.1.isLt
      omega
    have hans : answerWords G = [1] := match G, hn0, hφ_nil with | ⟨0, []⟩, rfl, rfl => rfl
    wram_exec * [hs₂_fr, hs₂_ok, hn0]
    wram_simp [hs₂_fr]
    rw [hans]
    simp [outputList]
  -- `0 < G.n`: full Kosaraju + witness extraction
  wram_exec * [setupWorkRegsCode, hs₂_fr, hs₂_ok, hn0]
  wram_call (buildImplCSRCode_spec G hfit hcs_φ) [hs₂_mem ▸ clauseMemAt_init G]
    with s₄ ⟨hs₄_csr, -, hs₄_fr⟩
  wram_call (sccIndexCode_spec (by omega : 0 < 2 * G.n) G.adjFin G.workBase (2 * G.φ.length)
    (csrOffset_adjFin_le G) (by wram_omega)
    (hcsr := hs₄_csr)) [hs₄_fr] with s₇ ⟨hs₇_comp, -, hs₇_fr⟩
  case hregs => constructor <;> wram_simp [hs₄_fr, hs₂_fr] <;> wram_omega
  set compIdx := indexComponents (sccs (implicationAdj G.φ) (literalList (List.finRange G.n)))
  have hs₇_comp' (u : Fin (2 * G.n)) :
      s₇.mem (kCompAddr G.workBase (2 * G.n) (2 * G.φ.length) + u.val) =
        compIdx ((litEquiv G.n).symm u) :=
    (hs₇_comp u).trans (by simpa using G.indexComponents_adjFin ((litEquiv G.n).symm u))
  wram_exec * [extractAssignmentCode, hs₇_fr, hs₄_fr, hs₂_fr]
  wram_call (extractVarLoop_spec G hfit compIdx (List.finRange G.n) 0 true _ (by simp)
    (fun q _ => by simp)) [hs₇_comp']
    with s₈ ⟨hs₈_ob, hs₈_nv, hs₈_0, hs₈_1, hs₈_ok, hs₈_bits⟩
  cases hok_all : (List.finRange G.n).foldl
    (fun acc v => acc && decide (compIdx (v, true) ≠ compIdx (v, false))) true <;>
    rw [hok_all] at hs₈_ok
  · have hans : answerWords G = [] := by
      dsimp only [answerWords, solveFin, solve, extractAssignment]
      rw [hchk, hok_all]; rfl
    wram_exec * [hs₈_ok, hs₈_0, hs₈_1, hs₈_ob, List.length_finRange]
    wram_simp [hs₈_ob]
    simp [outputList, hans]
  have hdist_all : ∀ v : Fin G.n, compIdx (v, true) ≠ compIdx (v, false) := by
    rw [foldl_and_eq_and_all, Bool.true_and, List.all_eq_true] at hok_all
    exact fun v => of_decide_eq_true (hok_all v (List.mem_finRange v))
  have hans : answerWords G =
      1 :: (List.finRange G.n).map
        (fun v => (decide (compIdx (v, false) < compIdx (v, true))).toNat) := by
    simp [answerWords, solveFin, solve, extractAssignment, encodeAssignment, compIdx, hchk,
      hdist_all]
  wram_exec * [hs₈_ok, hs₈_1, hs₈_ob, hs₈_nv, List.length_finRange]
  wram_simp [hs₈_ob]
  rw [outputList_eq_iff, hans]
  refine ⟨by simp, fun ⟨i, hi⟩ => ?_⟩
  rcases i with _ | q
  · simp [Block.read]
  · have hq : q < G.n := by simpa using hi
    rw [Block.read, show G.outAddrBase + 1 + (q + 1) = G.outAddrBase + 2 + q by omega]
    update_simp
    simpa using hs₈_bits ⟨q, hq⟩ (hdist_all ⟨q, hq⟩)

/-- **Linear-time 2-SAT on the word RAM (`O(n + |φ|)`).** At every word width `w` with
`Fits w G.wordBound`, `program` halts within `512 * (G.n + G.φ.length + 1)` instructions and
outputs `answerWords G`: `[]` if `G.φ` is either not a 2-CNF or unsatisfiable, and
`1 :: [(σ 0).toNat, …, (σ (n - 1)).toNat]` for the canonical satisfying assignment `σ`
otherwise. -/
theorem program_spec (G : Instance) {w : ℕ} (hfit : Fits w G.wordBound) :
    ∃ steps ≤ 512 * (G.n + G.φ.length + 1),
      ExecutesList w program (State.init G.encode) (answerWords G) steps := by
  obtain ⟨y, ⟨steps, hsteps, hexec⟩, hyout, hylist⟩ := solver_spec G hfit
  have hlen := length_answerWords_le G
  have := G.encode_length
  refine ⟨steps + 1, by omega, hylist ▸ hexec.executesList outBase ?_⟩
  rw [hylist, hyout]
  wram_omega

/-- Fixed-program `Program.ComputesListInTime` certificate for Word-RAM 2-SAT. -/
theorem computesListInTime_program :
    program.ComputesListInTime (fun _ G => G.encode)
      (fun G _ => 512 * (G.n + G.φ.length + 1))
      (fun G w => Fits w G.wordBound)
      answerWords := by
  intro G w hfit _
  exact (program_spec G hfit).imp fun _ ⟨hle, hex⟩ => ⟨hex, hle⟩

/-- `program` does not read the word width (`width%`). -/
theorem not_readsWidth_program : ¬ program.ReadsWidth := by
  apply Code.not_readsWidth_program
  simp [solver, Code.ReadsWidth, Op.ReadsWidth, Op.bin,
    not_readsWidth_headerSetupCode, not_readsWidth_checkClausesCode,
    not_readsWidth_setupWorkRegsCode, not_readsWidth_buildImplCSRCode,
    not_readsWidth_sccIndexCode, not_readsWidth_extractAssignmentCode]

/-- `program` is deterministic (`rand`-free). -/
theorem isRandFree_program : program.IsRandFree := by
  rw [program, Code.isRandFree_program]
  simp only [solver, Code.IsRandFree,
    isRandFree_headerSetupCode, isRandFree_checkClausesCode,
    isRandFree_setupWorkRegsCode, isRandFree_buildImplCSRCode,
    isRandFree_sccIndexCode, isRandFree_extractAssignmentCode, and_self]

end Cslib.Algorithms.WordRAM.TwoSAT
