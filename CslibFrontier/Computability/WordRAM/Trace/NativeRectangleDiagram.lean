/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.NativeAugmentedStreamTape
public import CslibFrontier.Computability.WordRAM.Trace.NativeRectangleBoundary
import all CslibFrontier.Computability.WordRAM.Trace.AugmentedExteriorLinks
import all CslibFrontier.Computability.WordRAM.Trace.NativePublicGraph
import all CslibFrontier.Computability.WordRAM.Trace.NativeRectangleBoundary
import all CslibFrontier.Computability.WordRAM.Trace.NativeRectangleLinker
import all CslibFrontier.Computability.WordRAM.Trace.NativeStreamLinks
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

/-- The two physical segments of the emitted pair tape and the full processor rectangle
are the exact native linker inputs for the combined diagram. -/
theorem WrittenRectangle.fullTapes {a o : ℕ} {C : Circuit signature a o}
    {checker processor : Desc} {src n R count : ℕ}
    (hn : 4096 ≤ n) {hh : 2 * ((delimit (eDesc checker)).length + 1) ≤ n}
    (hp : 16 * (eDesc processor).length + 64 ≤ n)
    (pins : Fin (count * (n / 8)) → Fin o) (hpin : Function.Injective pins)
    {description mem : ℕ → ℕ}
    (hcap : (rectangle C checker processor src n R).checkerCount + count ≤ R)
    (hw : WrittenRectangle C checker processor src n R (by omega) hh description mem) :
    let J := rectangle C checker processor src n R
    let N := nativeLayout C J.circuitBase
    let links := finalStreamLink C checker processor n N.consumers count (by omega) hh pins
    let D := rectangleDiagram C checker processor src n R count hn hh hp pins hpin description hcap
    (∀ (i : Fin (count * (n / 8))) (j : Fin 4),
      mem (N.tags + 4 * i.val + j.val) = ExteriorWrite.linkWords (links i) j) →
    LinkerWords.EndpointTape D N.pairs mem ∧ LinkerWords.LiteralTape D J.checkerBase mem := by
  intro J N links D hTail
  let ℓ := 2 * (consumerLayout C N.consumers).count
  let b := count * (n / 8)
  let A := writtenCheckerDiagram C checker processor src n R (by omega) hh description
  have hR : J.checkerCount ≤ R := (Nat.le_add_right ..).trans hcap
  let left := A.endpoint.trans (liftSlots hR)
  let right := streamEndpoints C checker processor n N.consumers count R hn hh hp pins hpin hcap
  have htags : N.tags = N.pairs + 4 * ℓ := by
    change N.pairs + 8 * (consumerLayout C N.consumers).count =
      N.pairs + 4 * (2 * (consumerLayout C N.consumers).count)
    omega
  have hHead : LinkerWords.EndpointTape A N.pairs mem := hw.linkerTapes.1
  have ht (i : Fin (ℓ + b)) (j : Fin 2) :
      mem (N.pairs + 4 * i.val + 2 * j.val) = (D.endpoint (i, j)).1.val ∧
        mem (N.pairs + 4 * i.val + 2 * j.val + 1) = (D.endpoint (i, j)).2.val := by
    induction i using Fin.addCases with
    | left i =>
      have hendpoint : D.endpoint (Fin.castAdd b i, j) = left (i, j) := by
        dsimp only [D, rectangleDiagram, id_eq]
        rw [appendEndpoints_left]
      rw [hendpoint]
      exact ⟨hHead.processor (i, j), hHead.slot (i, j)⟩
    | right i =>
      have hendpoint : D.endpoint (Fin.natAdd ℓ i, j) = right (i, j) := by
        dsimp only [D, rectangleDiagram, id_eq]
        rw [appendEndpoints_right]
      rw [hendpoint]
      have haddr : N.pairs + 4 * (Fin.natAdd ℓ i).val + 2 * j.val =
          N.tags + 4 * i.val + 2 * j.val := by
        change N.pairs + 4 * (ℓ + i.val) + 2 * j.val =
          N.tags + 4 * i.val + 2 * j.val
        omega
      rw [haddr]
      fin_cases j
      · exact ⟨hTail i 0, hTail i 1⟩
      · exact ⟨hTail i 2, hTail i 3⟩
  refine ⟨⟨fun u => (ht u.1 u.2).1, fun u => (ht u.1 u.2).2⟩, ?_⟩
  intro s _
  change mem (J.checkerBase + s.1.val * n + s.2.val) =
    (rectangleLiteral checker processor J.checkerCount N.opcodes N.tags C s).toNat
  unfold rectangleLiteral
  by_cases hs : s.1.val < J.checkerCount
  · rw [ite_eq_left hs]
    exact hw.checkerWord (⟨s.1.val, hs⟩ : Fin J.checkerCount) s.2
  · rw [ite_eq_right hs]
    let q : Fin J.privateCount := ⟨s.1.val - J.checkerCount, by
      have h := s.1.isLt
      change s.1.val - J.checkerCount < R - J.checkerCount
      omega⟩
    have hq : J.checkerCount + q.val = s.1.val := by dsimp [q]; omega
    have ha : J.checkerBase + s.1.val * n + s.2.val = J.privateBase + q.val * n + s.2.val := by
      change J.checkerBase + s.1.val * n + s.2.val =
        J.checkerBase + J.checkerCount * n + q.val * n + s.2.val
      have hm := congrArg (fun i : ℕ => i * n) hq
      change (J.checkerCount + q.val) * n = s.1.val * n at hm
      rw [Nat.add_mul] at hm
      omega
    rw [ha]
    exact hw.privateWords q s.2

/-- Append the actual stream tape and then run the single linker on the entire
physical rectangle. Its observation includes every private and padding row and its
binary depth is exactly the number of internal and stream links. -/
theorem augmentedRectangle_fullLinker_exec (emit : EventOutput.Family) (addr : AddressFamily)
    (sel : SelectFamily) (cmp : RowAdjacency.Family) (family : PublicControl.Family)
    (alu : ExactArithmetic.Family) {r : ℕ} (W start R w n t : ℕ)
    (p : List (Instruction .exact r)) (s : Registers r)
    (advice : List (Fin (2 ^ ((w + 1) + 1)) × Fin (2 ^ (w + 1)))) (dst : Fin 23)
    (h : WriterFits r (w + 1) n t) (checker processor : Desc) (description mem : ℕ → ℕ)
    (hn : 4096 ≤ n) (hh : 2 * ((delimit (eDesc checker)).length + 1) ≤ n)
    (hp : 16 * (eDesc processor).length + 64 ≤ n) (hwidth : Fits W n) :
    let u := writerTicks (w + 1) n t
    let b := StreamPipeline.bitCount (w + 1) n t
    let C := augmentedGraphCircuit emit addr sel cmp family alu w n t p s advice dst h
    let J := rectangle C checker processor start n R
    let N := nativeLayout C J.circuitBase
    let count := processorCount (w + 1) n t
    let pins := augmentedReadOutputIndex r (w + 1) n t
    let firstPin := (t * ((r + 2) * 1) + t * outputWidth (w + 1) + 1) +
      (u * ((40 + 2) * 1) + u * outputWidth (w + 1))
    let L := ExteriorWrite.batchLayout C checker processor n N.consumers count N.tags firstPin
    let links := 2 * (consumerLayout C N.consumers).count + b
    ∀ hcap : J.checkerCount + count ≤ R,
    let D := rectangleDiagram C checker processor start n R count hn hh hp pins
      (augmentedReadOutputIndex_injective r (w + 1) n t) description hcap
    Fits W (J.checkerBase + R * n) →
    WrittenRectangle C checker processor start n R (by omega) hh description mem →
    ∃ y, ExecWithin W ExteriorWrite.batchCode (ExteriorWrite.batchInitial L mem) y (41 * b + 2) ∧
      LinkerWords.EndpointTape D N.pairs y.mem ∧ LinkerWords.LiteralTape D J.checkerBase y.mem ∧
      let I := LinkerWords.initial N.pairs links J.checkerBase n y.mem
      ExecRandLaw W LinkerWords.code I
        (fun out => ∀ a, a ∉ Set.range (LinkerWords.address J.checkerBase ∘ D.endpoint) →
          out.mem a = y.mem a)
        (LinkerWords.ticks links) links
        (fun out (i : Fin R) (j : Fin n) =>
          decide (out.mem (LinkerWords.address J.checkerBase (i, j)) = 1))
        ((PMF.uniformOfFintype (BitString links)).map (LinkerWords.word D)) ∧
      AtDepth links (codeComp W LinkerWords.code I) := by
  intro u b C J N count pins firstPin L links hcap D hfit hw
  obtain ⟨y, hy, hRect, htail⟩ := streamLinksAfterRectangle_exec emit addr sel cmp family alu
    W start R w n t p s advice dst h checker processor description mem hn hh hp hwidth hcap hfit hw
  obtain ⟨htape, hlit⟩ := hRect.fullTapes hn hp pins
    (augmentedReadOutputIndex_injective r (w + 1) n t) hcap htail
  have hsep : N.pairs + 4 * links ≤ J.checkerBase := by
    have h := augmentedGraph_streamLinks_fit emit addr sel cmp family alu w n t p s advice dst h
      J.circuitBase
    change N.pairs + 8 * (consumerLayout C N.consumers).count + 4 * b ≤ N.pins at h
    change N.pairs + 4 * (2 * (consumerLayout C N.consumers).count + b) ≤ N.pins
    omega
  obtain ⟨he, hd⟩ := LinkerWords.exec D W N.pairs J.checkerBase y.mem hsep hfit htape
  let read (mem : ℕ → ℕ) (i : Fin R) (j : Fin n) :=
    decide (mem (LinkerWords.address J.checkerBase (i, j)) = 1)
  refine ⟨y, hy, htape, hlit, (he.map read).congr_law ?_, hd⟩
  rw [PMF.map_comp]
  apply congrArg ((PMF.uniformOfFintype (BitString links)).map)
  funext bits i j
  change decide (LinkerWords.install D J.checkerBase y.mem bits
    (LinkerWords.address J.checkerBase (i, j)) = 1) = LinkerWords.word D bits i j
  rw [LinkerWords.install_word _ _ _ hlit]
  cases LinkerWords.word D bits i j <;> rfl

end Cslib.WordRAM.Probe.NativeTraceCheck

end
