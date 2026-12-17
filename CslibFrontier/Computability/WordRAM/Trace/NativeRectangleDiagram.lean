/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.AugmentedExteriorLinks
import all CslibFrontier.Computability.WordRAM.Trace.ChunkProcessor
public import CslibFrontier.Computability.WordRAM.Trace.PreparedPublicRectangle
public import CslibFrontier.Computability.WordRAM.Trace.NativeRectangleBoundary
import all CslibFrontier.Computability.WordRAM.Trace.AugmentedExteriorLinks
import all CslibFrontier.Computability.WordRAM.Trace.NativePublicGraph
import all CslibFrontier.Computability.WordRAM.Trace.NativeRectangleBoundary
import all CslibFrontier.Computability.WordRAM.Trace.NativeRectangleLinker
import all CslibFrontier.Computability.WordRAM.Trace.PackedExteriorLinks
import all CslibFrontier.Computability.WordRAM.Trace.PackedPublicCount
import all CslibFrontier.Computability.WordRAM.Trace.PublicStreamPipeline
import all CslibFrontier.Computability.WordRAM.Trace.PreparedGraphCheckers
import all CslibFrontier.Computability.WordRAM.Trace.PreparedNativeGraph
import Mathlib.Data.Fin.Embedding
import Mathlib.Tactic.FinCases

/-! # The compiler's consecutive internal and stream links form one physical diagram -/

public section

namespace Cslib.WordRAM.Probe.NativeTraceCheck

open Circuits Circuits.Boolean RegisterTrace.Jobs RegisterTrace.Jobs.CheckerPins
open Turing.MultiTapeTM Turing.MultiTapeTM.Universal
open Cslib.Probability RegisterTrace RegisterTrace.BinaryChoice RegisterTrace.Jobs.Writer
open RegisterTrace.Compiler RegisterTrace.Compiler.PairSweep RegisterTrace.Compiler.PublicCount
open RegisterTrace.Compiler.PublicWiring RegisterTrace.Compiler.RowAdjacency
open RegisterTrace.Compiler.PublicControl RegisterTrace.Compiler.EventOutput
open scoped Nat

private def appendEndpoints {a b : ℕ} {β : Type*} (left : (Fin a × Fin 2) ↪ β)
    (right : (Fin b × Fin 2) ↪ β) (h : ∀ l r, left l ≠ right r) :
    (Fin (a + b) × Fin 2) ↪ β :=
  let order := (Equiv.prodCongr finSumFinEquiv.symm (Equiv.refl (Fin 2))).trans
    (Equiv.sumProdDistrib (Fin a) (Fin b) (Fin 2))
  order.toEmbedding.trans
    ⟨Sum.elim left right, by
      rintro (x | x) (y | y) he
      · exact congrArg Sum.inl (left.injective he)
      · exact (h x y he).elim
      · exact (h y x he.symm).elim
      · exact congrArg Sum.inr (right.injective he)⟩

private theorem appendEndpoints_left {a b : ℕ} {β : Type*} (left : (Fin a × Fin 2) ↪ β)
    (right : (Fin b × Fin 2) ↪ β) (h : ∀ l r, left l ≠ right r) (i : Fin a) (j : Fin 2) :
    appendEndpoints left right h (Fin.castAdd b i, j) = left (i, j) := by
  change Sum.elim left right (Equiv.sumProdDistrib (Fin a) (Fin b) (Fin 2)
    (finSumFinEquiv.symm (Fin.castAdd b i), j)) = _
  rw [finSumFinEquiv_symm_apply_castAdd]
  rfl

private theorem appendEndpoints_right {a b : ℕ} {β : Type*} (left : (Fin a × Fin 2) ↪ β)
    (right : (Fin b × Fin 2) ↪ β) (h : ∀ l r, left l ≠ right r) (i : Fin b) (j : Fin 2) :
    appendEndpoints left right h (Fin.natAdd a i, j) = right (i, j) := by
  change Sum.elim left right (Equiv.sumProdDistrib (Fin a) (Fin b) (Fin 2)
    (finSumFinEquiv.symm (Fin.natAdd a i), j)) = _
  rw [finSumFinEquiv_symm_apply_natAdd]
  rfl

private def rectangleLiteral {p n : ℕ} (checker processor : Desc) (k ops tags : ℕ)
    {a o : ℕ} (C : Circuit signature a o) (s : LinkerWords.Slot p n) : Bool :=
  if s.1.val < k then
    checkerLiteral C checker n ops tags (s.1.val, s.2.val)
  else (((processorSlots processor n).map
    (Sum.elim id (fun _ => false)))[s.2.val]?).getD false

private theorem finalStreamBounds {a o : ℕ} (C : Circuit signature a o)
    (checker processor : Desc) (n base count : ℕ) (hn : 4096 ≤ n)
    (hh : 2 * ((delimit (eDesc checker)).length + 1) ≤ n)
    (hp : 16 * (eDesc processor).length + 64 ≤ n)
    (pins : Fin (count * (n / 8)) → Fin o) (i : Fin (count * (n / 8))) :
    let L := consumerLayout C base
    let k := (L.wireCount + L.count) ⌈/⌉ (n / 24)
    let e := finalStreamLink C checker processor n base count (by omega) hh pins i
    e.sourceProcessor < k ∧ k ≤ e.privateProcessor ∧ e.privateProcessor < k + count ∧
      e.sourceSlot < n ∧ e.privateSlot < n :=
  exteriorLink_bounds C checker processor n base count hn hh hp (pins i)
    (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2

private def streamEndpoints {a o : ℕ} (C : Circuit signature a o)
    (checker processor : Desc) (n base count R : ℕ) (hn : 4096 ≤ n)
    (hh : 2 * ((delimit (eDesc checker)).length + 1) ≤ n)
    (hp : 16 * (eDesc processor).length + 64 ≤ n)
    (pins : Fin (count * (n / 8)) → Fin o) (hpin : Function.Injective pins)
    (hcap : ((consumerLayout C base).wireCount + (consumerLayout C base).count) ⌈/⌉
      (n / 24) + count ≤ R) :
    (Fin (count * (n / 8)) × Fin 2) ↪ LinkerWords.Slot R n := by
  let E := finalStreamLink C checker processor n base count (by omega) hh pins
  let b := finalStreamBounds C checker processor n base count hn hh hp pins
  let source i : LinkerWords.Slot R n :=
    (⟨(E i).sourceProcessor, (b i).1.trans_le ((Nat.le_add_right ..).trans hcap)⟩,
      ⟨(E i).sourceSlot, (b i).2.2.2.1⟩)
  let target i : LinkerWords.Slot R n :=
    (⟨(E i).privateProcessor, (b i).2.2.1.trans_le hcap⟩, ⟨(E i).privateSlot, (b i).2.2.2.2⟩)
  refine ⟨fun (i, j) => if j = 0 then source i else target i, ?_⟩
  rintro ⟨i, j⟩ ⟨i', j'⟩ h
  fin_cases j <;> fin_cases j'
  · have hsource := finalStreamLink_sources_injective C checker processor n base count
      (by omega) hh pins hpin
    change source i = source i' at h
    have hi : i = i' := hsource (congrArg (fun q : LinkerWords.Slot R n => (q.1.val, q.2.val)) h)
    exact Prod.ext hi rfl
  · have he := congrArg (fun q : LinkerWords.Slot R n => q.1.val) h
    change (E i).sourceProcessor = (E i').privateProcessor at he
    exact ((b i).1.not_ge (he ▸ (b i').2.1)).elim
  · have he := congrArg (fun q : LinkerWords.Slot R n => q.1.val) h
    change (E i).privateProcessor = (E i').sourceProcessor at he
    exact ((b i').1.not_ge (he.symm ▸ (b i).2.1)).elim
  · have htarget := finalStreamLink_targets_injective C checker processor n base count
      (by omega) hh pins
    change target i = target i' at h
    have hi : i = i' := htarget (congrArg (fun q : LinkerWords.Slot R n => (q.1.val, q.2.val)) h)
    exact Prod.ext hi rfl

private def liftSlots {p R n : ℕ} (h : p ≤ R) :
    LinkerWords.Slot p n ↪ LinkerWords.Slot R n :=
  (Fin.castLEEmb h).prodMap (Function.Embedding.refl _)

/-- The compiled wiring uses the same checker coordinates and includes every reserved private
row. Its original internal links precede the links to the private payloads. -/
def rectangleDiagram {a o : ℕ} (C : Circuit signature a o)
    (checker processor : Desc) (src n R count : ℕ) (hn : 4096 ≤ n)
    (hh : 2 * ((delimit (eDesc checker)).length + 1) ≤ n)
    (hp : 16 * (eDesc processor).length + 64 ≤ n)
    (pins : Fin (count * (n / 8)) → Fin o) (hpin : Function.Injective pins)
    (description : ℕ → ℕ)
    (hcap : (rectangle C checker processor src n R).checkerCount + count ≤ R) :
    let J := rectangle C checker processor src n R
    let N := nativeLayout C J.circuitBase
    LinkerWords.Diagram R n (2 * (consumerLayout C N.consumers).count + count * (n / 8)) := by
  dsimp only
  let J := rectangle C checker processor src n R
  let N := nativeLayout C J.circuitBase
  have hR : J.checkerCount ≤ R := (Nat.le_add_right ..).trans hcap
  let D := writtenCheckerDiagram C checker processor src n R (by omega) hh description
  let left := D.endpoint.trans (liftSlots hR)
  let right := streamEndpoints C checker processor n N.consumers count R
    hn hh hp pins hpin hcap
  refine ⟨appendEndpoints left right ?_, rectangleLiteral checker processor J.checkerCount
    N.opcodes N.tags C⟩
  intro x y he
  have hrow := (D.endpoint x).1.isLt
  obtain ⟨i, j⟩ := y
  let E := finalStreamLink C checker processor n N.consumers count (by omega) hh pins
  fin_cases j
  · have h := checkerBoundary_not_linked C checker processor src n R (by omega) hh description
      (.inr (pins i))
    have hcoords : liftSlots hR (checkerBoundary C checker processor src n R
        (by omega) hh (.inr (pins i))) = right (i, 0) := by
      apply Prod.ext <;> apply Fin.ext <;> rfl
    apply h
    refine ⟨x, (liftSlots hR).injective ?_⟩
    exact he.trans hcoords.symm
  · have hb := (finalStreamBounds C checker processor n N.consumers count hn hh hp pins i).2.1
    have hpos := congrArg (fun s : LinkerWords.Slot R n => s.1.val) he
    change (D.endpoint x).1.val = (E i).privateProcessor at hpos
    exact hrow.not_ge (hpos ▸ hb)

end Cslib.WordRAM.Probe.NativeTraceCheck

end
