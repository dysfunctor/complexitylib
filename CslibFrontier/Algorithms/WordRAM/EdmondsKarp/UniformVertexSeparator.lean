/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Lean.MaxFlow.VertexSeparator
public import CslibFrontier.Algorithms.WordRAM.EdmondsKarp.Core
public import CslibFrontier.Algorithms.WordRAM.Karger.Contract
import CslibFrontier.Algorithms.WordRAM.EdmondsKarp.Bounds
import CslibFrontier.Algorithms.WordRAM.EdmondsKarp.Spec
import CslibFrontier.Computability.WordRAM.InputArray
import CslibFrontier.Computability.WordRAM.Realization.ForRange
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Computability.WordRAM.Realization.Program.Standard
import CslibFrontier.Foundations.Data.List.RowMajor
import CslibFrontier.Tactic.Realize
import CslibFrontier.Tactic.UpdateSimp
import CslibFrontier.Tactic.ValidProg
import CslibFrontier.Tactic.WramOmega
import Mathlib.Tactic.Linarith

/-!
# Uniform Word-RAM program for minimum vertex separators

Uniform `Basis.exact` flat program and `O((n + 1) ^ 5)` runtime bound for minimum vertex
separators with side-labelling certificates (`exists_minSeparator_program`) by vertex splitting and
reduction to `ekProg`.

## Main definitions

* `Cslib.Algorithms.WordRAM.EdmondsKarp.encodeBoolVec`, `encodeSepInput`, `sepOutAddr`,
  `sepSideAddr`: input encoding and output separator/side-labelling addresses.

## Main results

* `Cslib.Algorithms.WordRAM.EdmondsKarp.exists_minSeparator_program`: uniform `O((n + 1) ^ 5)`
  Word-RAM minimum vertex separator program.

## References

* [Menger1927]
-/

public section

namespace Cslib.Algorithms.WordRAM.EdmondsKarp

open Cslib.Algorithms.Lean.MaxFlow Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.Algorithms.WordRAM.Karger
open Cslib.ForMathlib.SimpleGraph (IsSeparator)

/-! ### Uniform minimum vertex separator by vertex splitting -/

section UniformVertexSeparator

/-- Encode a Boolean vector of length `n` as `n` words (`1` for `true`, `0` for `false`). -/
@[expose] def encodeBoolVec {n : ℕ} (v : Vector Bool n) : List ℕ :=
  (List.finRange n).map fun i => if vget v i then 1 else 0

/-- Word-RAM input for minimum vertex separator: `n :: (encodeBoolVec Z ++ encodeBoolVec A ++
encodeBoolVec B ++ flattenMatrix (fun u v => if G.Adj u v then 1 else 0))`. Address `1` stores `n`;
`2 + v` stores `Z[v]`; `2 + n + v` stores `A[v]`; `2 + 2 * n + v` stores `B[v]`; and
`2 + 3 * n + u * n + v` stores `G.Adj u v`. -/
@[expose] def encodeSepInput {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (Z A B : Vector Bool n) : List ℕ :=
  n :: (encodeBoolVec Z ++ encodeBoolVec A ++ encodeBoolVec B ++
    flattenMatrix (fun u v : Fin n => if G.Adj u v then 1 else 0))

private abbrev sepNodes (n : ℕ) : ℕ := n + n + 2
private abbrev sepMatBase (n : ℕ) : ℕ := 2 + 3 * n + n * n
private abbrev sepScrBase (n : ℕ) : ℕ :=
  sepMatBase n + sepNodes n * sepNodes n
private abbrev sepOutBase (n : ℕ) : ℕ :=
  sepScrBase n + ekScratch (sepNodes n)
private abbrev sepSideBase (n : ℕ) : ℕ := sepOutBase n + n
private abbrev sepScratch (n : ℕ) : ℕ :=
  sepNodes n * sepNodes n + ekScratch (sepNodes n) + n + n

/-- Output address of the separator indicator for `v` (`1` iff `v ∈ out.sep`). -/
@[expose, scoped grind =] def sepOutAddr (n v : ℕ) : ℕ :=
  2 + 3 * n + n * n + 2 * ((n + n + 2) * (n + n + 2)) + 2 * (n + n + 2) + v

/-- Output address of the side-labelling indicator for `v` (`1` iff `vget out.side v = true`). -/
@[expose, scoped grind =] def sepSideAddr (n v : ℕ) : ℕ :=
  2 + 3 * n + n * n + 2 * ((n + n + 2) * (n + n + 2)) + 2 * (n + n + 2) + n + v

private abbrev sepWorkspace (n : ℕ) : ℕ :=
  2 + 3 * n + n * n + 2 * ((n + n + 2) * (n + n + 2)) + 2 * (n + n + 2) + n + n

attribute [local wram_arith] sepWorkspace sepScratch sepOutAddr sepSideAddr sepSideBase sepOutBase
  sepScrBase sepMatBase sepNodes ekScratch ekBound CtxFits

@[local simp]
private theorem length_encodeBoolVec {n : ℕ} (v : Vector Bool n) :
    (encodeBoolVec v).length = n := by
  simp [encodeBoolVec]

@[local simp]
private theorem getElem_encodeBoolVec {n : ℕ} (v : Vector Bool n) (i : Fin n) :
    (encodeBoolVec v)[i.val]'((length_encodeBoolVec v).symm ▸ i.isLt) =
      if vget v i then 1 else 0 := by
  simp [encodeBoolVec]

@[local simp]
private theorem length_encodeSepInput {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (Z A B : Vector Bool n) :
    (encodeSepInput G Z A B).length = 1 + 3 * n + n * n := by
  simp only [encodeSepInput, List.length_cons, List.length_append, length_encodeBoolVec,
    length_flattenMatrix]
  omega

private theorem sepInit_mem_Z {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (Z A B : Vector Bool n) (v : Fin n) :
    (Memory.State.init (encodeSepInput G Z A B)).mem (2 + v.val) =
      if vget Z v then 1 else 0 :=
  (Data.init_mem_slice (r := 0) (encodeSepInput G Z A B) [n] (encodeBoolVec Z)
    (encodeBoolVec A ++ encodeBoolVec B ++
      flattenMatrix (fun u w : Fin n => if G.Adj u w then 1 else 0))
    (i := v.val) (by simp [encodeSepInput, List.append_assoc]) (by simp)).trans
    (getElem_encodeBoolVec Z v)

private theorem sepInit_mem_A {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (Z A B : Vector Bool n) (v : Fin n) :
    (Memory.State.init (encodeSepInput G Z A B)).mem (2 + n + v.val) =
      if vget A v then 1 else 0 :=
  (Data.init_mem_slice (r := 0) (encodeSepInput G Z A B) (n :: encodeBoolVec Z) (encodeBoolVec A)
    (encodeBoolVec B ++ flattenMatrix (fun u w : Fin n => if G.Adj u w then 1 else 0))
    (i := v.val) (by simp [encodeSepInput, List.append_assoc]) (by simp)).trans
    (getElem_encodeBoolVec A v)

private theorem sepInit_mem_B {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (Z A B : Vector Bool n) (v : Fin n) :
    (Memory.State.init (encodeSepInput G Z A B)).mem (2 + 2 * n + v.val) =
      if vget B v then 1 else 0 :=
  (Data.init_mem_slice (r := 0) (encodeSepInput G Z A B)
    (n :: (encodeBoolVec Z ++ encodeBoolVec A)) (encodeBoolVec B)
    (flattenMatrix (fun u w : Fin n => if G.Adj u w then 1 else 0))
    (i := v.val) (by simp [encodeSepInput, List.append_assoc]) (by simp)).trans
    (getElem_encodeBoolVec B v)

private theorem sepInit_mem_edge {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (Z A B : Vector Bool n) (u v : Fin n) :
    (Memory.State.init (encodeSepInput G Z A B)).mem (2 + 3 * n + u.val * n + v.val) =
      if G.Adj u v then 1 else 0 :=
  (Data.init_mem_slice (r := 0) (encodeSepInput G Z A B)
    (n :: (encodeBoolVec Z ++ encodeBoolVec A ++ encodeBoolVec B))
    (flattenMatrix (fun a b : Fin n => if G.Adj a b then 1 else 0)) []
    (i := u.val * n + v.val) (by simp [encodeSepInput, List.append_assoc])
    (by
      rw [length_flattenMatrix]
      exact List.mul_add_lt_sq u.isLt v.isLt)).trans
    (getElem_flattenMatrix (fun a b : Fin n => if G.Adj a b then 1 else 0) u v)

private theorem inputFits_encodeSepInput {n w : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (Z A B : Vector Bool n) (hw : Fits w (sepWorkspace n)) :
    InputFits w (encodeSepInput G Z A B) := by
  have h1 : Fits w 1 := by wram_omega
  have hbv : ∀ (v : Vector Bool n) x, x ∈ encodeBoolVec v → Fits w x := by
    intro v x hx
    simp only [encodeBoolVec, List.mem_map] at hx
    obtain ⟨_, _, rfl⟩ := hx
    split_ifs
    · exact h1
    · exact fits_zero w
  refine ⟨by
      rw [length_encodeSepInput]
      wram_omega,
    fun x hx => ?_⟩
  simp only [encodeSepInput, List.mem_cons, List.mem_append] at hx
  rcases hx with rfl | (((hx | hx) | hx) | hx)
  · wram_omega
  · exact hbv Z x hx
  · exact hbv A x hx
  · exact hbv B x hx
  · obtain ⟨u, v, rfl⟩ := mem_flattenMatrix_iff.mp hx
    split_ifs
    · exact h1
    · exact fits_zero w

private def sepVertBody (d : ℕ × ℕ) : Memory.Prog Unit := do
  let (n, v) := d
  let nv := sepNodes n
  let z ← Memory.read (2 + v)
  let a ← Memory.read (2 + n + v)
  let b ← Memory.read (2 + 2 * n + v)
  let capA := if a = 0 then 0 else n + 1
  let capB := if b = 0 then 0 else n + 1
  let capZ := if z = 0 then 1 else 0
  Memory.write (sepMatBase n + (v + 2)) capA
  Memory.write (sepMatBase n + (v + n + 2) * nv + 1) capB
  Memory.write (sepMatBase n + (v + 2) * nv + (v + n + 2)) capZ

private def sepEdgeInnerBody (d : (ℕ × ℕ) × ℕ) : Memory.Prog Unit := do
  let ((n, u), v) := d
  let nv := sepNodes n
  let e ← Memory.read (2 + 3 * n + u * n + v)
  let cap := if e = 0 then 0 else n + 1
  Memory.write (sepMatBase n + (u + n + 2) * nv + (v + 2)) cap

private def sepEdgeOuterBody (d : ℕ × ℕ) : Memory.Prog Unit := do
  let (n, u) := d
  let _ ← Memory.read 0
  forRangeProg sepEdgeInnerBody (n, u) n

private def sepExtractBody (d : ℕ × ℕ) : Memory.Prog Unit := do
  let (n, v) := d
  let nv := sepNodes n
  let z ← Memory.read (2 + v)
  let din ← Memory.read (sepScrBase n + nv * nv + (v + 2))
  let dout ← Memory.read (sepScrBase n + nv * nv + (v + n + 2))
  let inSep := if z = 0 ∧ din < nv ∧ nv ≤ dout then 1 else 0
  let inSide := if dout < nv then 1 else 0
  Memory.write (sepOutBase n + v) inSep
  Memory.write (sepSideBase n + v) inSide

private def sepBuildProg (n : ℕ) : Memory.Prog Unit := do
  fillConstProg (sepMatBase n) 0 (sepNodes n * sepNodes n)
  forRangeProg sepVertBody n n
  forRangeProg sepEdgeOuterBody n n

private def sepMain (n : ℕ) : Memory.Prog ℕ := do
  let nv := sepNodes n
  let _ ← Memory.alloc (sepScratch n)
  sepBuildProg n
  let res ← ekProg (⟨nv, sepMatBase n, sepScrBase n, n + 1⟩, (0, 1))
  forRangeProg sepExtractBody n n
  pure res

private def sepProg (_ : Unit) : Memory.Prog ℕ := do
  let n ← Memory.read 1
  sepMain n

private theorem realizes_sepRange {body : ℕ × ℕ → Memory.Prog Unit}
    (hbody : Realizes .exact body WordEncoding.encode WordEncoding.encode
      (fun w (n, i) _ => Fits w (sepWorkspace n) ∧ i < n) (fun _ _ => 0))
    (hcost : ∀ d s, 1 ≤ memoryCost (body d) s) :
    Realizes .exact (fun (n, cnt) => forRangeProg body n cnt)
      WordEncoding.encode WordEncoding.encode
      (fun w (n, cnt) _ => cnt = n ∧ Fits w (sepWorkspace n)) (fun _ _ => 0) :=
  realizes_forRangeProg_stateless hbody hcost
    fun _ _ _ _ _ ⟨hcnt, hw⟩ _ hi _ => ⟨hw, hcnt ▸ hi⟩

private theorem sepEdgeOuterLoop_realizes :
    Realizes .exact (fun (n, cnt) => forRangeProg sepEdgeOuterBody n cnt)
      WordEncoding.encode WordEncoding.encode
      (fun w (n, cnt) _ => cnt = n ∧ Fits w (sepWorkspace n)) (fun _ _ => 0) := by
  have hinnerBody : Realizes .exact sepEdgeInnerBody WordEncoding.encode WordEncoding.encode
      (fun w ((n, u), v) _ => Fits w (sepWorkspace n) ∧ u < n ∧ v < n) (fun _ _ => 0) := by
    unfold sepEdgeInnerBody
    realize
    all_goals
      obtain ⟨hw, hu, hv⟩ := h
      have h1 : d.1.2 * d.1.1 + d.2 < d.1.1 * d.1.1 := List.mul_add_lt_sq hu hv
      have h2 : (d.1.2 + d.1.1 + 2) * (d.1.1 + d.1.1 + 2) + (d.2 + 2) <
          (d.1.1 + d.1.1 + 2) * (d.1.1 + d.1.1 + 2) := List.mul_add_lt_sq (by omega) (by omega)
      wram_omega
  have hinnerLoop : Realizes .exact (fun (d, cnt) => forRangeProg sepEdgeInnerBody d cnt)
      WordEncoding.encode WordEncoding.encode
      (fun w ((n, u), cnt) _ => cnt = n ∧ u < n ∧ Fits w (sepWorkspace n)) (fun _ _ => 0) :=
    realizes_forRangeProg_stateless hinnerBody
      (fun _ _ => by prog_cost [sepEdgeInnerBody])
      fun _ _ _ _ _ ⟨hcnt, hu, hw⟩ _ hv _ => ⟨hw, hu, hcnt ▸ hv⟩
  refine realizes_sepRange (by
      unfold sepEdgeOuterBody
      realize [hinnerLoop]
      all_goals
        obtain ⟨hw, hu⟩ := h
        first | exact hu | exact hw)
    (fun _ _ => by prog_cost [sepEdgeOuterBody])

private theorem sepMain_realizes :
    Realizes .exact sepMain (WordEncoding.encode (α := ℕ)) (WordEncoding.encode (α := ℕ))
      (fun w n _ => Fits w (sepWorkspace n) ∧ Fits w (ekBound (n + n + 2) (n + 1)))
      (fun _ _ => 0) := by
  have hvertLoop := realizes_sepRange (body := sepVertBody)
    (by
      unfold sepVertBody
      realize
      all_goals
        obtain ⟨hw, hv⟩ := h
        have h1 : (d.2 + d.1 + 2) * (d.1 + d.1 + 2) + 1 <
            (d.1 + d.1 + 2) * (d.1 + d.1 + 2) := List.mul_add_lt_sq (by omega) (by omega)
        have h2 : (d.2 + 2) * (d.1 + d.1 + 2) + (d.2 + d.1 + 2) <
            (d.1 + d.1 + 2) * (d.1 + d.1 + 2) := List.mul_add_lt_sq (by omega) (by omega)
        wram_omega)
    (fun _ _ => by prog_cost [sepVertBody])
  have hexLoop := realizes_sepRange (body := sepExtractBody)
    (by
      unfold sepExtractBody
      realize
      all_goals
        obtain ⟨hw, hv⟩ := h
        wram_omega)
    (fun _ _ => by prog_cost [sepExtractBody])
  unfold sepMain sepBuildProg
  realize [realizes_fillConstProg_of_fits, hvertLoop, sepEdgeOuterLoop_realizes,
    ekProg_realizes, hexLoop]
  all_goals
    obtain ⟨hw, hwB⟩ := h
    first | exact hw | wram_omega

private theorem sepProg_realizes :
    Realizes .exact sepProg (WordEncoding.encode (α := Unit)) (WordEncoding.encode (α := ℕ))
      (fun w _ st => Fits w (sepWorkspace (st.mem 1)) ∧
        Fits w (ekBound (st.mem 1 + st.mem 1 + 2) (st.mem 1 + 1))) (fun _ _ => 0) := by
  unfold sepProg
  realize [sepMain_realizes]
  all_goals
    obtain ⟨hw, hwB⟩ := h
    wram_omega

private theorem sepCost_le (n : ℕ) :
    ((sepNodes n * sepNodes n + 6 * n + (1 + 2 * n) * n) +
      (ekCost (sepNodes n) + (5 * n + 0))) + (sepScratch n + 1) ≤ 5200 * (n + 1) ^ 5 := by
  set k := n + 1 with hk
  have hek := Internal.ekCost_three_mul_le (nv := sepNodes n) (k := k) (by wram_omega)
  dsimp only [sepScratch, sepNodes, ekScratch]
  have hk2 : k ^ 2 ≤ k ^ 5 := Nat.pow_le_pow_right (by omega) (by decide)
  have hk1 : 1 ≤ k ^ 5 := Nat.one_le_pow _ _ (by omega)
  have hn2 : n * n ≤ k ^ 2 := by
    rw [hk]
    nlinarith
  have hnv2 : (n + n + 2) * (n + n + 2) ≤ 9 * k ^ 2 := by
    rw [hk]
    nlinarith
  nlinarith

@[local grind =]
private def sepCapF (n : ℕ) (st : Memory.State) (kA kB kZ ku kv x y : ℕ) : ℕ :=
  if x = 0 ∧ 2 ≤ y ∧ y < kA + 2 then if st.mem (2 + n + (y - 2)) = 0 then 0 else n + 1
  else if n + 2 ≤ x ∧ x < kB + n + 2 ∧ y = 1 then
    if st.mem (2 + 2 * n + (x - n - 2)) = 0 then 0 else n + 1
  else if 2 ≤ x ∧ x < kZ + 2 ∧ y = x + n then if st.mem (2 + (x - 2)) = 0 then 1 else 0
  else if (n + 2 ≤ x ∧ x < ku + n + 2 ∧ 2 ≤ y ∧ y < n + 2) ∨
      (x = ku + n + 2 ∧ 2 ≤ y ∧ y < kv + 2) then
    if st.mem (2 + 3 * n + (x - n - 2) * n + (y - 2)) = 0 then 0 else n + 1
  else 0

private abbrev SepMatInv (n : ℕ) (st : Memory.State) (f : ℕ → ℕ → ℕ) (t : Memory.State) : Prop :=
  t.frontier = st.frontier ∧
    ∀ x y : Fin (sepNodes n), t.mem (sepMatBase n + x.val * sepNodes n + y.val) = f x.val y.val

private theorem sepCapF_eq_vertexSplitNetwork_cap {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (Z A B : Vector Bool n) {st : Memory.State}
    (hZ : ∀ v : Fin n, st.mem (2 + v.val) = if vget Z v then 1 else 0)
    (hA : ∀ v : Fin n, st.mem (2 + n + v.val) = if vget A v then 1 else 0)
    (hB : ∀ v : Fin n, st.mem (2 + 2 * n + v.val) = if vget B v then 1 else 0)
    (hG : ∀ u v : Fin n, st.mem (2 + 3 * n + u.val * n + v.val) = if G.Adj u v then 1 else 0)
    (x y : Fin (sepNodes n)) :
    sepCapF n st n n n n 0 x.val y.val =
      ((vertexSplitNetwork G Z A B).reindex (SplitNode.equivFin n)).cap x y := by
  have hx_eq := ((SplitNode.equivFin n).apply_symm_apply x).symm
  have hy_eq := ((SplitNode.equivFin n).apply_symm_apply y).symm
  change _ = (vertexSplitNetwork G Z A B).cap ((SplitNode.equivFin n).symm x)
    ((SplitNode.equivFin n).symm y)
  generalize (SplitNode.equivFin n).symm x = sx at hx_eq
  generalize (SplitNode.equivFin n).symm y = sy at hy_eq
  have hxval : x.val = (SplitNode.equivFin n sx).val := congrArg Fin.val hx_eq
  have hyval : y.val = (SplitNode.equivFin n sy).val := congrArg Fin.val hy_eq
  cases sx <;> cases sy <;>
    simp only [SplitNode.equivFin, Equiv.coe_fn_mk, SplitNode.toFin, vertexSplitNetwork,
      vertexSplitCap] at hxval hyval ⊢
  all_goals grind

private theorem sepVertLoop_spec {w n : ℕ} {st t1 : Memory.State}
    (hfr : sepWorkspace n ≤ st.frontier) (hw : Fits w (sepWorkspace n))
    (hI1 : SepMatInv n st (sepCapF n st 0 0 0 0 0) t1)
    (hm1 : Memory.Modifies (Set.Ico (sepMatBase n) (sepScrBase n)) st t1) :
    Memory.FramedTriple w t1 (forRangeProg sepVertBody n n) (6 * n)
      (Set.Ico (sepMatBase n) (sepScrBase n))
      (fun () t => SepMatInv n st (sepCapF n st n n n 0 0) t) :=
  forRangeProg_framed_triple (fun k t => SepMatInv n st (sepCapF n st k k k 0 0) t) hI1
    (fun k hk t ⟨ht_fr, ht_mat⟩ hmod => by
      have hlo : ∀ a < sepMatBase n, t.mem a = st.mem a := fun a ha =>
        (hm1.trans hmod).2 a (by wram_omega) (by region_omega)
      have h1 : (k + n + 2) * sepNodes n + 1 < sepNodes n * sepNodes n :=
        List.mul_add_lt_sq (by wram_omega) (by wram_omega)
      have h2 : (k + 2) * sepNodes n + (k + n + 2) < sepNodes n * sepNodes n :=
        List.mul_add_lt_sq (by wram_omega) (by wram_omega)
      have h3 : k + 2 < sepNodes n * sepNodes n :=
        Nat.lt_of_lt_of_le (by wram_omega) (Nat.le_mul_self _)
      have hfitA : Fits w (if t.mem (2 + n + k) = 0 then 0 else n + 1) := by
        split_ifs <;> wram_omega
      have hfitB : Fits w (if t.mem (2 + 2 * n + k) = 0 then 0 else n + 1) := by
        split_ifs <;> wram_omega
      have hfitZ : Fits w (if t.mem (2 + k) = 0 then 1 else 0) := by
        split_ifs <;> wram_omega
      rw [sepVertBody]
      framed_triple
      refine ⟨ht_fr, ?_⟩
      rw [hlo (2 + k) (by wram_omega), hlo (2 + n + k) (by wram_omega),
        hlo (2 + 2 * n + k) (by wram_omega)]
      have hA' := Internal.rowMajor_update_eq (a := 0) (b := k + 2)
        (v := if st.mem (2 + n + k) = 0 then 0 else n + 1) (by wram_omega) ht_mat
        (f' := sepCapF n st (k + 1) k k 0 0) (fun x y _ _ => by grind)
      rw [Nat.zero_mul, Nat.add_zero] at hA'
      have hB' := Internal.rowMajor_update_eq (a := k + n + 2) (b := 1)
        (v := if st.mem (2 + 2 * n + k) = 0 then 0 else n + 1) (by wram_omega) hA'
        (f' := sepCapF n st (k + 1) (k + 1) k 0 0) (fun x y _ _ => by grind)
      exact Internal.rowMajor_update_eq (a := k + 2) (b := k + n + 2) (by wram_omega) hB'
        (f' := sepCapF n st (k + 1) (k + 1) (k + 1) 0 0) (fun x y _ _ => by grind))
    fun _ h _ => h

private theorem sepEdgeLoop_spec {w n : ℕ} {st t2 : Memory.State}
    (hfr : sepWorkspace n ≤ st.frontier) (hw : Fits w (sepWorkspace n))
    (hI2 : SepMatInv n st (sepCapF n st n n n 0 0) t2)
    (hm2 : Memory.Modifies (Set.Ico (sepMatBase n) (sepScrBase n)) st t2) :
    Memory.FramedTriple w t2 (forRangeProg sepEdgeOuterBody n n) ((1 + 2 * n) * n)
      (Set.Ico (sepMatBase n) (sepScrBase n))
      (fun () t => SepMatInv n st (sepCapF n st n n n n 0) t) :=
  forRangeProg_framed_triple (fun ku t => SepMatInv n st (sepCapF n st n n n ku 0) t) hI2
    (fun ku hku t ⟨ht_fr, ht_mat⟩ hmod_o => by
      have hmod_all := hm2.trans hmod_o
      have hinner : Memory.FramedTriple w t (forRangeProg sepEdgeInnerBody (n, ku) n) (2 * n)
          (Set.Ico (sepMatBase n) (sepScrBase n))
          (fun () t' => SepMatInv n st (sepCapF n st n n n (ku + 1) 0) t') :=
        forRangeProg_framed_triple (fun kv t' => SepMatInv n st (sepCapF n st n n n ku kv) t')
          ⟨ht_fr, ht_mat⟩
          (fun kv hkv t' ⟨ht'_fr, ht'_mat⟩ hmod_i => by
            have hlt : ku * n + kv < n * n := List.mul_add_lt_sq hku hkv
            have hsq : (ku + n + 2) * sepNodes n + (kv + 2) < sepNodes n * sepNodes n :=
              List.mul_add_lt_sq (by wram_omega) (by wram_omega)
            have he : t'.mem (2 + 3 * n + ku * n + kv) = st.mem (2 + 3 * n + ku * n + kv) :=
              (hmod_all.trans hmod_i).2 _ (by wram_omega) (by region_omega)
            have hfit : Fits w (if t'.mem (2 + 3 * n + ku * n + kv) = 0 then 0 else n + 1) := by
              split_ifs <;> wram_omega
            rw [sepEdgeInnerBody]
            framed_triple
            refine ⟨ht'_fr, ?_⟩
            rw [he]
            exact Internal.rowMajor_update_eq (a := ku + n + 2) (b := kv + 2)
              (by wram_omega) ht'_mat fun x y _ _ => by
                by_cases hxy : x = ku + n + 2 ∧ y = kv + 2
                · obtain ⟨rfl, rfl⟩ := hxy
                  have hsub : ku + n + 2 - n - 2 = ku := by omega
                  have hsub2 : kv + 2 - 2 = kv := by omega
                  rw [ite_eq_left ⟨rfl, rfl⟩]
                  symm
                  simp only [sepCapF, hsub, hsub2]
                  rw [ite_eq_right (by omega), ite_eq_right (by omega),
                    ite_eq_right (by omega), ite_eq_left (Or.inr ⟨trivial, by omega, by omega⟩)]
                · rw [ite_eq_right hxy]
                  simp only [sepCapF]
                  exact if_congr Iff.rfl rfl (if_congr Iff.rfl rfl
                    (if_congr Iff.rfl rfl (if_congr (by grind) rfl rfl))))
          fun _ ⟨ht'_fr, ht'_mat⟩ _ => ⟨ht'_fr, fun x y => (ht'_mat x y).trans (by
            simp only [sepCapF]
            exact if_congr Iff.rfl rfl (if_congr Iff.rfl rfl
              (if_congr Iff.rfl rfl (if_congr (by grind) rfl rfl))))⟩
      rw [sepEdgeOuterBody]
      framed_triple)
    fun _ h _ => h

private theorem sepBuild_spec {w n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (Z A B : Vector Bool n) {st : Memory.State}
    (hwf : Memory.WellFormed w st) (hfr : sepWorkspace n ≤ st.frontier)
    (hw : Fits w (sepWorkspace n))
    (hZ : ∀ v : Fin n, st.mem (2 + v.val) = if vget Z v then 1 else 0)
    (hA : ∀ v : Fin n, st.mem (2 + n + v.val) = if vget A v then 1 else 0)
    (hB : ∀ v : Fin n, st.mem (2 + 2 * n + v.val) = if vget B v then 1 else 0)
    (hG : ∀ u v : Fin n, st.mem (2 + 3 * n + u.val * n + v.val) = if G.Adj u v then 1 else 0) :
    Memory.FramedTriple w st (sepBuildProg n)
      (sepNodes n * sepNodes n + 6 * n + (1 + 2 * n) * n)
      (Set.Ico (sepMatBase n) (sepScrBase n))
      fun () st3 => st3.frontier = st.frontier ∧
        ∀ x y : Fin (sepNodes n),
          st3.mem (sepMatBase n + x.val * sepNodes n + y.val) =
            ((vertexSplitNetwork G Z A B).reindex (SplitNode.equivFin n)).cap x y := by
  let S := Set.Ico (sepMatBase n) (sepScrBase n)
  have h1_ft : Memory.FramedTriple w st
      (fillConstProg (sepMatBase n) 0 (sepNodes n * sepNodes n))
      (sepNodes n * sepNodes n) S (fun () t => SepMatInv n st (sepCapF n st 0 0 0 0 0) t) :=
    (fillConstProg_spec hwf (fits_zero w) (by wram_omega) (by wram_omega)).mono le_rfl
      fun () t ⟨ht_fr, _, hzero⟩ => ⟨ht_fr, fun x y => by
        rw [Nat.add_assoc, hzero _ (List.mul_add_lt_sq x.isLt y.isLt)]
        grind⟩
  rw [sepBuildProg]
  refine (h1_ft.call subset_rfl fun () t1 h1 hm1 =>
    (sepVertLoop_spec hfr hw h1 hm1).call subset_rfl fun () t2 h2 hm2 =>
      sepEdgeLoop_spec hfr hw h2 (hm1.trans hm2)).mono (by omega) fun () st3 ⟨hst3_fr, hmat3⟩ =>
    ⟨hst3_fr, fun x y =>
      (hmat3 x y).trans (sepCapF_eq_vertexSplitNetwork_cap G Z A B hZ hA hB hG x y)⟩

private theorem sepExtract_spec {w n : ℕ} {st : Memory.State}
    (hfr : sepWorkspace n ≤ st.frontier) (hw : Fits w (sepWorkspace n)) :
    Memory.FramedTriple w st (forRangeProg sepExtractBody n n) (5 * n)
      (Set.Ico (sepOutBase n) (sepSideBase n + n))
      fun () st' =>
        (∀ v : Fin n, st'.mem (sepOutBase n + v.val) =
          if st.mem (2 + v.val) = 0 ∧
             st.mem (sepScrBase n + sepNodes n * sepNodes n + (v.val + 2)) < sepNodes n ∧
             sepNodes n ≤ st.mem (sepScrBase n + sepNodes n * sepNodes n + (v.val + n + 2))
          then 1 else 0) ∧
        (∀ v : Fin n, st'.mem (sepSideBase n + v.val) =
          if st.mem (sepScrBase n + sepNodes n * sepNodes n + (v.val + n + 2)) < sepNodes n
          then 1 else 0) :=
  forRangeProg_framed_triple
    (fun k t => t.frontier = st.frontier ∧
      (∀ v : Fin n, v.val < k → t.mem (sepOutBase n + v.val) =
        if st.mem (2 + v.val) = 0 ∧
           st.mem (sepScrBase n + sepNodes n * sepNodes n + (v.val + 2)) < sepNodes n ∧
           sepNodes n ≤ st.mem (sepScrBase n + sepNodes n * sepNodes n + (v.val + n + 2))
        then 1 else 0) ∧
      (∀ v : Fin n, v.val < k → t.mem (sepSideBase n + v.val) =
        if st.mem (sepScrBase n + sepNodes n * sepNodes n + (v.val + n + 2)) < sepNodes n
        then 1 else 0))
    ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _)⟩
    (fun k hk t ⟨ht_fr, hout, hside⟩ hmod => by
      have hz : t.mem (2 + k) = st.mem (2 + k) := hmod.2 _ (by wram_omega) (by region_omega)
      have hdin : t.mem (sepScrBase n + sepNodes n * sepNodes n + (k + 2)) =
          st.mem (sepScrBase n + sepNodes n * sepNodes n + (k + 2)) :=
        hmod.2 _ (by wram_omega) (by region_omega)
      have hdout : t.mem (sepScrBase n + sepNodes n * sepNodes n + (k + n + 2)) =
          st.mem (sepScrBase n + sepNodes n * sepNodes n + (k + n + 2)) :=
        hmod.2 _ (by wram_omega) (by region_omega)
      have hfit1 : Fits w (if t.mem (2 + k) = 0 ∧
          t.mem (sepScrBase n + sepNodes n * sepNodes n + (k + 2)) < sepNodes n ∧
          sepNodes n ≤ t.mem (sepScrBase n + sepNodes n * sepNodes n + (k + n + 2))
          then 1 else 0) := by split_ifs <;> wram_omega
      have hfit2 : Fits w (if t.mem (sepScrBase n + sepNodes n * sepNodes n + (k + n + 2)) <
          sepNodes n then 1 else 0) := by split_ifs <;> wram_omega
      rw [sepExtractBody]
      framed_triple
      refine ⟨ht_fr, fun v hv => ?_, fun v hv => ?_⟩
      · rcases eq_or_ne v.val k with hvk | hne
        · rw [hvk]
          update_simp
          rw [hz, hdin, hdout]
        · update_simp [v.isLt] using hout v (by omega)
      · rcases eq_or_ne v.val k with hvk | hne
        · rw [hvk]
          update_simp
          rw [hdout]
        · update_simp [v.isLt] using hside v (by omega))
    fun _ ⟨_, hout, hside⟩ _ => ⟨fun v => hout v v.isLt, fun v => hside v v.isLt⟩

private theorem sepOut_mem_decode {n : ℕ} (Z : Vector Bool n) {st4 st5 : Memory.State}
    (hZ4 : ∀ v : Fin n, st4.mem (2 + v.val) = if vget Z v then 1 else 0)
    (hOut_mem : ∀ v : Fin n, st5.mem (sepOutBase n + v.val) =
      if st4.mem (2 + v.val) = 0 ∧
         st4.mem (sepScrBase n + sepNodes n * sepNodes n + (v.val + 2)) < sepNodes n ∧
         sepNodes n ≤ st4.mem (sepScrBase n + sepNodes n * sepNodes n + (v.val + n + 2))
      then 1 else 0)
    (hSide_mem : ∀ v : Fin n, st5.mem (sepSideBase n + v.val) =
      if st4.mem (sepScrBase n + sepNodes n * sepNodes n + (v.val + n + 2)) < sepNodes n
      then 1 else 0) :
    let CFin : Finset (Fin (sepNodes n)) := Finset.univ.filter fun x =>
      st4.mem (distAddr ⟨sepNodes n, sepMatBase n, sepScrBase n, n + 1⟩ x.val) < sepNodes n
    let out := separatorOfCut Z (Network.cutOfReindex (SplitNode.equivFin n) CFin)
    (∀ v : Fin n, st5.mem (sepOutAddr n v.val) = if v ∈ out.sep then 1 else 0) ∧
      (∀ v : Fin n, st5.mem (sepSideAddr n v.val) = if vget out.side v then 1 else 0) := by
  intro CFin out
  set S : Finset (SplitNode n) := Network.cutOfReindex (SplitNode.equivFin n) CFin
  refine ⟨fun v => ?_, fun v => ?_⟩
  · rw [show sepOutAddr n v.val = sepOutBase n + v.val by grind, hOut_mem v]
    have hin_iff : st4.mem (sepScrBase n + sepNodes n * sepNodes n + (v.val + 2)) < sepNodes n ↔
        SplitNode.inV v ∈ S := by
      change st4.mem (distAddr ⟨sepNodes n, sepMatBase n, sepScrBase n, n + 1⟩
        (SplitNode.equivFin n (.inV v)).val) < sepNodes n ↔ _
      simp [S, Network.cutOfReindex, CFin]
    have hout_iff :
        sepNodes n ≤ st4.mem (sepScrBase n + sepNodes n * sepNodes n + (v.val + n + 2)) ↔
          SplitNode.outV v ∉ S := by
      change sepNodes n ≤ st4.mem (distAddr ⟨sepNodes n, sepMatBase n, sepScrBase n, n + 1⟩
        (SplitNode.equivFin n (.outV v)).val) ↔ _
      simp [S, Network.cutOfReindex, CFin]
    have hZ_iff : st4.mem (2 + v.val) = 0 ↔ vget Z v = false := by
      rw [hZ4 v]
      cases vget Z v <;> simp
    have hmem_sep : v ∈ out.sep ↔
        vget Z v = false ∧ SplitNode.inV v ∈ S ∧ SplitNode.outV v ∉ S := by
      simp only [out, S, separatorOfCut, List.mem_filter, List.mem_finRange, true_and,
        Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, and_assoc]
    exact if_congr ((and_congr hZ_iff (and_congr hin_iff hout_iff)).trans hmem_sep.symm) rfl rfl
  · rw [show sepSideAddr n v.val = sepSideBase n + v.val by grind, hSide_mem v]
    have hout_iff : st4.mem (sepScrBase n + sepNodes n * sepNodes n + (v.val + n + 2)) <
        sepNodes n ↔ vget out.side v = true := by
      change st4.mem (distAddr ⟨sepNodes n, sepMatBase n, sepScrBase n, n + 1⟩
        (SplitNode.equivFin n (.outV v)).val) < sepNodes n ↔ _
      simp [out, separatorOfCut, vget, Network.cutOfReindex, CFin]
    exact if_congr hout_iff rfl rfl

private theorem sepMain_framed {w n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (Z A B : Vector Bool n) (hw : Fits w (sepWorkspace n))
    (hwB : Fits w (ekBound (sepNodes n) (n + 1))) :
    let st := Memory.State.init (encodeSepInput G Z A B)
    Memory.FramedTriple w st (sepMain n) (5200 * (n + 1) ^ 5) Set.univ fun res st' =>
      ∃ S : Finset (SplitNode n),
        (vertexSplitNetwork G Z A B).IsMinCut S ∧
        res = (separatorOfCut Z S).sep.length ∧
        (∀ v : Fin n, st'.mem (sepOutAddr n v.val) =
          if v ∈ (separatorOfCut Z S).sep then 1 else 0) ∧
        (∀ v : Fin n, st'.mem (sepSideAddr n v.val) =
          if vget (separatorOfCut Z S).side v then 1 else 0) := by
  set st := Memory.State.init (encodeSepInput G Z A B)
  have hfr : st.frontier = 2 + 3 * n + n * n := by
    simp only [st, Memory.State.init, length_encodeSepInput]
    omega
  have hwf : Memory.WellFormed w st := Memory.wellFormed_init (inputFits_encodeSepInput G Z A B hw)
    (by
      rw [length_encodeSepInput]
      wram_omega)
  rw [sepMain]
  refine (Memory.FramedTriple.alloc_bind (by wram_omega) ?_).mono (sepCost_le n) fun _ _ => id
  set st0 : Memory.State := ⟨clear st.mem st.frontier (sepScratch n), st.frontier + sepScratch n⟩
  have hwf0 : Memory.WellFormed w st0 :=
    hwf.step (o := .alloc (sepScratch n)) (show Fits w (st.frontier + sepScratch n) by wram_omega)
  have hfr0 : sepWorkspace n ≤ st0.frontier := by
    change sepWorkspace n ≤ st.frontier + sepScratch n
    wram_omega
  have hlo0 : ∀ a < sepMatBase n, st0.mem a = st.mem a := fun a ha =>
    clear_of_not_owns fun h => by
      have := h.1
      wram_omega
  have hZ0 : ∀ v : Fin n, st0.mem (2 + v.val) = if vget Z v then 1 else 0 := fun v =>
    (hlo0 _ (by wram_omega [v.isLt])).trans (sepInit_mem_Z G Z A B v)
  have hA0 : ∀ v : Fin n, st0.mem (2 + n + v.val) = if vget A v then 1 else 0 := fun v =>
    (hlo0 _ (by wram_omega [v.isLt])).trans (sepInit_mem_A G Z A B v)
  have hB0 : ∀ v : Fin n, st0.mem (2 + 2 * n + v.val) = if vget B v then 1 else 0 := fun v =>
    (hlo0 _ (by wram_omega [v.isLt])).trans (sepInit_mem_B G Z A B v)
  have hG0 : ∀ u v : Fin n,
      st0.mem (2 + 3 * n + u.val * n + v.val) = if G.Adj u v then 1 else 0 := fun u v =>
    (hlo0 _ (by
      have := List.mul_add_lt_sq u.isLt v.isLt
      wram_omega)).trans (sepInit_mem_edge G Z A B u v)
  have hbuild := sepBuild_spec G Z A B hwf0 hfr0 hw hZ0 hA0 hB0 hG0
  obtain ⟨_, st3, -, hst3_eq, hbuild_eq, hmod_b, hfr3_eq, hmat3⟩ := hbuild.exists_eq
  refine hbuild_eq.call_eq (Set.subset_univ _) ?_
  have hfr3 : sepWorkspace n ≤ st3.frontier := hfr3_eq.symm ▸ hfr0
  have hwf3 : Memory.WellFormed w st3 :=
    hst3_eq ▸ wellFormed_clientState hwf0 hbuild.validHistory
  set NFin := (vertexSplitNetwork G Z A B).reindex (SplitNode.equivFin n)
  have hcap_le : ∀ x y : Fin (sepNodes n), NFin.cap x y ≤ n + 1 := fun x y => by
    change vertexSplitCap G Z A B ((SplitNode.equivFin n).symm x)
      ((SplitNode.equivFin n).symm y) ≤ n + 1
    cases (SplitNode.equivFin n).symm x <;> cases (SplitNode.equivFin n).symm y <;>
      simp only [vertexSplitCap] <;> first | omega | (split_ifs <;> omega)
  have hEk := ekProg_framedTriple (w := w) (mb := sepMatBase n) (sb := sepScrBase n) (B := n + 1)
    NFin ((SplitNode.equivFin n).injective.ne (by simp [vertexSplitNetwork])) hcap_le
    ⟨by wram_omega, by wram_omega, hwB⟩ hwf3 (by wram_omega) hmat3
  rw [show NFin.s.val = 0 from rfl, show NFin.t.val = 1 from rfl] at hEk
  refine hEk.call (Set.subset_univ _) fun res st4 ⟨_, _, _, _, hminFin, _, _, hres_ek⟩ hmod_ek => ?_
  obtain ⟨_, st5, -, -, hex_eq, -, hOut_mem, hSide_mem⟩ :=
    (sepExtract_spec (hfr3.trans hmod_ek.1) hw).exists_eq
  framed_triple
  set CFin : Finset (Fin (sepNodes n)) := Finset.univ.filter fun x =>
    st4.mem (distAddr ⟨sepNodes n, sepMatBase n, sepScrBase n, n + 1⟩ x.val) < sepNodes n
  set S : Finset (SplitNode n) := Network.cutOfReindex (SplitNode.equivFin n) CFin
  have hS_min : (vertexSplitNetwork G Z A B).IsMinCut S :=
    Network.isMinCut_cutOfReindex (SplitNode.equivFin n) hminFin
  have hZ4 : ∀ v : Fin n, st4.mem (2 + v.val) = if vget Z v then 1 else 0 := fun v => by
    rw [hmod_ek.2 _ (by wram_omega [v.isLt]) (by region_omega),
      hmod_b.2 _ (by wram_omega [v.isLt]) (by region_omega)]
    exact hZ0 v
  obtain ⟨hout_dec, hside_dec⟩ := sepOut_mem_decode Z hZ4 hOut_mem hSide_mem
  refine ⟨S, hS_min, ?_, hout_dec, hside_dec⟩
  rw [hres_ek, ← Network.cutCapacity_cutOfReindex (SplitNode.equivFin n),
    separatorOfCut_length_sep_eq_cutCapacity hS_min]

/-- **Minimum vertex separator by vertex splitting on the Word-RAM:** one uniform flat program over
`Basis.exact` that, on `encodeSepInput G Z A B` for any `G : SimpleGraph (Fin n)` and `Z A B :
Vector Bool n`, halts within `C * (n + 1) ^ 5` instructions at every word width fitting
`ekBound (n + n + 2) (n + 1)`. It returns the minimum separator size `out.sep.length`, stores the
`0`/`1` separator indicator at `sepOutAddr`, and stores the side labelling certificate `out.side` at
`sepSideAddr`. -/
theorem exists_minSeparator_program :
    ∃ (R C pc : ℕ), 0 < C ∧ ∃ prog : Program .exact R,
      ∀ {n w : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (Z A B : Vector Bool n),
        Fits w (ekBound (n + n + 2) (n + 1)) →
        ∃ (y : Data R) (steps res : ℕ) (out : SeparatorOutput n),
          Runs w prog (State.init (encodeSepInput G Z A B)) ⟨pc, y⟩ steps ∧
          step w prog ⟨pc, y⟩ = .halt res ∧
          steps + 1 ≤ C * (n + 1) ^ 5 ∧
          out.sep.Nodup ∧
          (∀ v ∈ out.sep, vget Z v = false) ∧
          IsSeparator G {v | vget A v = true} {v | vget B v = true}
            ({v | vget Z v = true} ∪ {v | v ∈ out.sep}) ∧
          (∀ Y : Finset (Fin n),
            IsSeparator G {v | vget A v = true} {v | vget B v = true}
              ({v | vget Z v = true} ∪ ↑Y) → out.sep.length ≤ Y.card) ∧
          (∀ {u v : Fin n}, G.Adj u v → vget Z u = false → vget Z v = false →
            u ∉ out.sep → v ∉ out.sep → vget out.side u = vget out.side v) ∧
          (∀ {v : Fin n}, vget A v = true → vget Z v = false → v ∉ out.sep →
            vget out.side v = true) ∧
          (∀ {v : Fin n}, vget B v = true → vget out.side v = false) ∧
          res = out.sep.length ∧
          (∀ v : Fin n, y.mem (sepOutAddr n v.val) = if v ∈ out.sep then 1 else 0) ∧
          (∀ v : Fin n, y.mem (sepSideAddr n v.val) = if vget out.side v then 1 else 0) := by
  obtain ⟨R, C₀, pc, prog, _, _, hprog⟩ :=
    sepProg_realizes.exists_standard_init_program_state_from_words 0
  refine ⟨R, 5203 * C₀ + 1, pc, by omega, prog, ?_⟩
  intro n w G _ Z A B hwB
  have hw : Fits w (sepWorkspace n) := hwB.of_le (by
    dsimp only [sepWorkspace, ekBound]
    nlinarith)
  set st := Memory.State.init (encodeSepInput G Z A B)
  have hfr : st.frontier = 2 + 3 * n + n * n := by
    simp only [st, Memory.State.init, length_encodeSepInput]
    omega
  have h1 : st.mem 1 = n := by simp [st, Memory.State.init, encodeSepInput]
  have hlen : Fits w ((encodeSepInput G Z A B).length + 1) := by
    rw [length_encodeSepInput]
    wram_omega
  obtain ⟨hvh_m, hmc_m, -, S, hS_min, hres_main, hout_mem, hside_mem⟩ :=
    framedTriple_iff_realization.mp (sepMain_framed G Z A B hw hwB)
  have hvh : (Memory.spec w).ValidHistory st ((Memory.spec w).clientHistory st (sepProg ())) := by
    rw [sepProg]
    exact validHistory_read_bind (by omega) (h1.symm ▸ hvh_m)
  obtain ⟨y, steps, hruns, hhalt, hmem, _, hbound⟩ :=
    hprog w () (encodeSepInput G Z A B) (fun j => Fin.elim0 j) (Nat.zero_le _) hlen
      (inputFits_encodeSepInput G Z A B hw) ⟨h1.symm ▸ hw, h1.symm ▸ hwB⟩ hvh
  rw [clientState_width w, sepProg, clientState_bind_read, h1] at hmem
  rw [clientResult_width w, sepProg, clientResult_bind_read, h1] at hhalt
  have hymem : y.mem = ((Memory.spec 0).clientState st (sepMain n)).mem :=
    congrArg Memory.State.mem hmem
  have hmc_st : memoryCost (sepMain n) st ≤ 5200 * (n + 1) ^ 5 := hmc_m
  have hmc : memoryCost (sepProg ()) st ≤ 5202 * (n + 1) ^ 5 := by
    have : 1 ≤ (n + 1) ^ 5 := Nat.one_le_pow _ _ (by omega)
    prog_cost [sepProg, clientResult_read, StateTransitionSpec.clientState, runClient_read, h1]
  exact ⟨y, steps, (Memory.spec 0).clientResult st (sepMain n), separatorOfCut Z S, hruns, hhalt,
    Internal.step_bound_of_cost_le (Nat.one_le_pow _ _ (by omega))
      (by simpa only [Nat.add_zero] using hbound) hmc (by omega),
    separatorOfCut_nodup_sep Z S,
    fun v hv => separatorOfCut_vget_eq_false_of_mem_sep hv,
    separatorOfCut_isSeparator hS_min,
    fun Y hY => separatorOfCut_length_sep_le hS_min hY,
    fun huv hu hv hus hvs => separatorOfCut_side_eq_of_adj hS_min huv hu hv hus hvs,
    fun hA hZ hvs => separatorOfCut_side_eq_true hS_min hA hZ hvs,
    fun hB => separatorOfCut_side_eq_false hS_min hB,
    hres_main,
    fun v => hymem.symm ▸ hout_mem v,
    fun v => hymem.symm ▸ hside_mem v⟩

end UniformVertexSeparator

end Cslib.Algorithms.WordRAM.EdmondsKarp
