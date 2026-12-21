/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeArcKeyCache
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeOrderedBundleTable
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeArcSort
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeArcRecord
import CslibFrontier.Computability.WordRAM.Call
import Cslib.Foundations.Data.Fin.Tuple

/-!
# Constructing the ordered shrinking fibers directly from graph memory

Run the graph enumerator and native stable counting sort, compute the comparison
keys in the same heap, then scatter the original ordinals by their physical
ranks. The final memory contains the ordered thick wires followed by the CD
motifs of each bundle.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeOrdered

open WordRAM ShrinkVertexStep

/-- Consecutive programs using disjoint register banks and one mutable memory. -/
def followedBy {R S : ℕ} (p : Code .exact R) (q : Code .exact S) : Code .exact (R + S) :=
  .seq (p.rename (Fin.castAdd S)) (q.rename (Fin.natAdd R))

/-- Prepare two register banks with the first program's input memory. -/
def banks {R S : ℕ} (x : Data R) (regs : Fin S → ℕ) : Data (R + S) :=
  ⟨Fin.append x.regs regs, x.mem⟩

/-- Two banks of bounded register words remain bounded when concatenated. -/
theorem fits_append {w R S : ℕ} {xs : Fin R → ℕ} {ys : Fin S → ℕ}
    (left : ∀ i, Fits w (xs i)) (right : ∀ i, Fits w (ys i)) :
    ∀ i, Fits w (Fin.append xs ys i) :=
  Fin.addCases (fun i => by simpa only [Fin.append_left] using left i)
    (fun i => by simpa only [Fin.append_right] using right i)

/-- A program can run in the low register bank while the high bank keeps its parameters. -/
theorem banks_exec {R S w t : ℕ} {p : Code .exact R} {x y : Data R}
    (h : ExecWithin w p x y t) (regs : Fin S → ℕ) :
    ExecWithin w (p.rename (Fin.castAdd S)) (banks x regs) (banks y regs) t := by
  let lo : Fin R ↪ Fin (R + S) := Fin.castAddEmb S
  let start := banks x regs
  have view : start.comap lo = x := Data.ext (funext fun i => Fin.append_left _ _ i) rfl
  have out : y.extend lo start = banks y regs := by
    refine Data.ext (funext fun i => ?_) rfl
    refine Fin.addCases (fun a => ?_) (fun b => ?_) i
    · exact (congrFun (congrArg Data.regs (Data.comap_extend lo.injective y start)) a).trans
        (Fin.append_left _ _ a).symm
    · exact (Data.extend_regs_of_forall_ne y start _ (fun j => Fin.castAdd_ne_natAdd j b)).trans
        ((Fin.append_right x.regs regs b).trans (Fin.append_right y.regs regs b).symm)
  exact out ▸ (view.symm ▸ h).rename lo.injective

/-- Execute the two passes, retaining the first pass's output registers. -/
theorem followedBy_exec_banks {R S w T U : ℕ} {p : Code .exact R} {q : Code .exact S}
    {x y : Data R} {regs : Fin S → ℕ} {z : Data S} (h₁ : ExecWithin w p x y T)
    (h₂ : ExecWithin w q ⟨regs, y.mem⟩ z U) :
    ∃ last, ExecWithin w (followedBy p q) (banks x regs) last (T + U) ∧
      last.comap (Fin.natAdd R) = z ∧ (last.comap (Fin.castAdd S)).regs = y.regs := by
  let high : Fin S ↪ Fin (R + S) := Fin.natAddEmb R
  let next := banks y regs
  have view : next.comap high = ⟨regs, y.mem⟩ :=
    Data.ext (funext fun i => Fin.append_right _ _ i) rfl
  refine ⟨_, (banks_exec h₁ regs).seq ((view.symm ▸ h₂).rename high.injective),
    Data.comap_extend high.injective z next, funext fun i => ?_⟩
  change (z.extend high next).regs (i.castAdd S) = y.regs i
  exact (Data.extend_regs_of_forall_ne z next _ (fun j =>
    (Fin.castAdd_ne_natAdd i j).symm)).trans (Fin.append_left ..)

/-- The high bank and shared memory give the result of the second pass. -/
theorem followedBy_exec_view {R S w T U : ℕ} {p : Code .exact R} {q : Code .exact S}
    {x y : Data R} {regs : Fin S → ℕ} {z : Data S} (h₁ : ExecWithin w p x y T)
    (h₂ : ExecWithin w q ⟨regs, y.mem⟩ z U) :
    ∃ last, ExecWithin w (followedBy p q) (banks x regs) last (T + U) ∧
      last.comap (Fin.natAdd R) = z := by
  obtain ⟨last, run, view, _⟩ := followedBy_exec_banks h₁ h₂
  exact ⟨last, run, view⟩

/-- Compose two banked programs and recover the second program's registers and memory. -/
theorem followedBy_exec_right {R S w T U : ℕ} {p : Code .exact R} {q : Code .exact S}
    {x y : Data R} {regs : Fin S → ℕ} {z : Data S} (h₁ : ExecWithin w p x y T)
    (h₂ : ExecWithin w q ⟨regs, y.mem⟩ z U) :
    ∃ last, ExecWithin w (followedBy p q) (banks x regs) last (T + U) ∧
      (∀ i, last.regs (Fin.natAdd R i) = z.regs i) ∧ last.mem = z.mem := by
  obtain ⟨last, run, view⟩ := followedBy_exec_view h₁ h₂
  exact ⟨last, run, congrFun (congrArg Data.regs view), congrArg Data.mem view⟩

/-- Compose two banked programs when only the final memory is needed. -/
theorem followedBy_exec {R S w T U : ℕ} {p : Code .exact R} {q : Code .exact S}
    {x y : Data R} {regs : Fin S → ℕ} {z : Data S} (h₁ : ExecWithin w p x y T)
    (h₂ : ExecWithin w q ⟨regs, y.mem⟩ z U) :
    ∃ last, ExecWithin w (followedBy p q) (banks x regs) last (T + U) ∧ last.mem = z.mem := by
  obtain ⟨last, run, _, memory⟩ := followedBy_exec_right h₁ h₂
  exact ⟨last, run, memory⟩

/-- Registers used by the gather, score cache, and ordered scatter. -/
abbrev Registers (k : ℕ) := NativeKeySort.Registers 34 k + 34 + 21

/-- Only five arguments of the ordered scatter need initialization. -/
def scatterRegs (table cache len total output : ℕ) : Fin 21 → ℕ :=
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, table, cache, len, total, output, 0, 0, 0, 0, 0, 0]

/-- Public address and size arguments of the three passes, with the actual input graph memory. -/
def initial (k : ℕ) (T : Tables) (n j r base : ℕ) (mem : ℕ → ℕ) : Data (Registers k) :=
  let src := arcCount n j r
  let dst := bundleCount n j r
  let table := base + 2 * src + dst
  let cache := table + 2 * src
  let start := NativeArc.initial T j r 0 src base mem
  let gather := NativeKeySort.initial k src dst base start
  banks (banks gather (NativeArc.initial T j r 0 src cache mem).regs)
    (scatterRegs table cache (bundleStride j) src (cache + src))

/-- A fixed native program materializes the weighted order from four graph arrays alone.
The quadratic dependence on one bundle's bounded size contributes a single factor of
the stride to the total arc count. -/
theorem exists_builder : ∃ (k C : ℕ) (program : Code .exact (Registers k)),
    ∀ {n j r out w base : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
      {B : Level (n * 2 ^ tagBits (2 ^ j)) out r} (T : Tables) (step : ShrinkVertexStep A B)
      (mem : ℕ → ℕ),
      let src := arcCount n j r
      let dst := bundleCount n j r
      let len := bundleStride j
      let output := base + 2 * src + dst + 2 * src + src
      (∀ z, Fits w (mem z)) → T.Allocated n (2 ^ j) base → T.Holds step mem →
      Fits w (2 ^ shrinkBits j r) → Fits w (output + src) →
      ∃ y, ExecWithin w program (initial k T n j r base mem) y
          (C * (src + dst + 1) + (59 * src + 2) + ((13 * len + 24) * src + 5)) ∧
        (∀ z < base, y.mem z = mem z) ∧
        ∀ (v : Fin dst) (h : Fin len), y.mem (output + (v.val * len + h.val)) =
          (step.orderedAt v h).val.val := by
  obtain ⟨k,C,sort,sorting⟩ := NativeArcSort.exists_builder
  refine ⟨k, C, followedBy (followedBy sort NativeKeyCache.scan) code, ?_⟩
  intro n j r out w base A B T step mem src dst len output hm alloc graph span fit
  let table := base + 2 * src + dst
  let cache := table + 2 * src
  have endFit : Fits w (cache + src + src) := fit
  have before : base ≤ cache := by dsimp [cache, table]; omega
  have room := endFit.of_le (show cache ≤ _ by omega)
  have enough := endFit.of_le (show 2 * src ≤ _ by omega)
  obtain ⟨a, runA, atTable, _, frameA, _, lists⟩ := sorting T step mem hm alloc graph span room
  have old := graph.of_agree alloc (fun z hz => frameA z (.inl hz))
  have allocated := alloc.mono before
  let middle := NativeArc.initial T j r 0 src cache a.mem
  obtain ⟨b, runB, _, cached, frameB⟩ := NativeKeyCache.scan_exec step middle rfl
    (NativeArcRows.initial_layout T j r src cache a.mem) allocated old
      enough (endFit.of_le (by omega))
  let regs := (NativeArc.initial T j r 0 src cache mem).regs
  have stage : ExecWithin w NativeKeyCache.scan ⟨regs, a.mem⟩ b (59 * src + 2) := runB
  obtain ⟨combined, first, same⟩ := followedBy_exec runA stage
  let args := scatterRegs table cache len src output
  let last : Data 21 := ⟨args, combined.mem⟩
  have total : dst * len = src := bundle_table_size n j r
  have bits := Nat.one_le_two_pow (n := j)
  have two : Fits w 2 := span.of_le ((show 2 ≤ shrinkBits j r by unfold shrinkBits; omega).trans
    Nat.lt_two_pow_self.le)
  have records (v : Fin dst) (h : Fin len) : last.mem (table + 2 * (v.val * len + h.val) + 1) =
      (sourceAt step.arcGroup step.card_arcGroup v h).val.val := by
    have bound : v.val * len + len ≤ src := by
      simpa only [← total, Nat.succ_mul] using Nat.mul_le_mul_right len v.isLt
    have lt : table + 2 * (v.val * len + h.val) + 1 < cache := by
      have hh : h.val < len := h.isLt
      dsimp only [cache]; omega
    apply (congrFun same _).trans ((frameB _ (.inl lt)).trans ?_)
    change a.mem (table + 2 * (v.val * len + h.val) + 1) = _
    rw [← (show a.regs NativeKeySort.output = table from atTable)]
    exact lists v h
  have key (u : Fin src) : last.mem (cache + u.val) = step.recordComparison (step.arcGroup u) u :=
    (congrFun same _).trans (cached u)
  have scatter :=  exec step (w := w) (table := table) (cache := cache) (base := output) last
  dsimp only at scatter
  change dst * len = src at total
  change Fits w (output + src) at endFit
  have lenEq : bundleCount n j r * bundleStride j = src := total
  rw [lenEq] at scatter
  obtain ⟨z, runC, values, keep⟩ := scatter rfl rfl rfl rfl rfl records key
    (by change cache ≤ cache + src; omega) (by exact le_rfl) endFit two
  obtain ⟨y, run, ym⟩ := followedBy_exec first runC
  refine ⟨y, run, ?_, fun v h => (congrFun ym _).trans (values v h)⟩
  intro k hk
  have oldCache : k < cache := hk.trans_le before
  have oldOut : k < output := oldCache.trans_le (Nat.le_add_right cache src)
  exact (congrFun ym _).trans ((keep k (.inl oldOut)).trans ((congrFun same k).trans
    ((frameB k (.inl oldCache)).trans (frameA k (.inl hk)))))

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeOrdered

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock

open WordRAM

/-- A bounded banked input supplies a bounded state to its first program. -/
theorem bounded_left {r s w : ℕ} {x : Data r} {values : Fin s → ℕ}
    (fit : (NativeOrdered.banks x values).Bounded w) : x.Bounded w :=
  ⟨fun i => (Fin.append_left x.regs values i) ▸ fit.1 (Fin.castAdd s i), fit.2⟩

/-- The remaining registers stay bounded when the first program returns bounded memory. -/
theorem bounded_right {r s w : ℕ} {x : Data r} {values : Fin s → ℕ} {mem : ℕ → ℕ}
    (fit : (NativeOrdered.banks x values).Bounded w) (memory : ∀ a, Fits w (mem a)) :
    (⟨values, mem⟩ : Data s).Bounded w :=
  ⟨fun i => show Fits w (values i) from
    (Fin.append_right x.regs values i) ▸ fit.1 (Fin.natAdd r i), memory⟩

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock
