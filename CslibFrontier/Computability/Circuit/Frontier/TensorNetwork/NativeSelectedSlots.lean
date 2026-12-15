/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeSlotTable
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeCutTable
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeSelectedLayout
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeOrderedAssembly
import CslibFrontier.Computability.WordRAM.Call
import Cslib.Foundations.Data.Fin.Tuple

/-!
# Branching from the computed layout to the shrinking child's physical rows

Both branch register banks depend only on the public dimensions and addresses.
The preceding computation supplies the layout flag and widths. It retains its registers
while the selected pass builds the slot table on the same memory.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeSelectedSlots

open WordRAM ShrinkVertexStep Geometry SixPartyLayout

private abbrev low {k : ℕ} (s : ℕ) : Fin k → Fin (k + (s + s)) := Fin.castAdd (s + s)
private def branchBank (k s : ℕ) (flag : Bool) : Fin s → Fin (k + (s + s)) :=
  match flag with
  | false => fun i => Fin.natAdd k (Fin.castAdd s i)
  | true => fun i => Fin.natAdd k (Fin.natAdd s i)

/-- Execute a prefix and use its Boolean result to select public registers for the next pass. -/
def dispatch {k s : ℕ} (p : Code .exact k) (result : Fin k)
    (q : Code .exact s) (zero : Fin s) : Code .exact (k + (s + s)) :=
  .seq (p.rename (low s)) (.branch (.lt (branchBank k s false zero) (low s result))
    (q.rename (branchBank k s true))
    (q.rename (branchBank k s false)))

/-- Dispatch runs the selected branch on the shared memory and preserves the low bank. -/
theorem dispatch_exec {k s w t u : ℕ} {p : Code .exact k} {q : Code .exact s}
    (result : Fin k) (zero : Fin s) (args : Bool → Fin s → ℕ) (isZero : args false zero = 0)
    {x y : Data k} (run : ExecWithin w p x y t)
    (flag : Bool) (picked : y.regs result = flag.toNat) (Q : (ℕ → ℕ) → Prop)
    (scan : ∃ z, ExecWithin w q ⟨args flag, y.mem⟩ z u ∧ Q z.mem) :
    ∃ z, ExecWithin w (dispatch p result q zero)
        (NativeOrdered.banks x (Fin.append (args false) (args true))) z (t + (u + 2)) ∧
      Q z.mem ∧ ∀ i : Fin k, z.regs (Fin.castAdd (s + s) i) = y.regs i := by
  let regs := Fin.append (args false) (args true)
  let next := NativeOrdered.banks y regs
  have same (i : Fin k) : next.regs (low s i) = y.regs i := Fin.append_left ..
  have banks (b : Bool) (i : Fin s) : next.regs (branchBank k s b i) = args b i := by
    cases b <;> simp only [branchBank, next, NativeOrdered.banks, regs,
      Fin.append_right, Fin.append_left]
  have zeroEq : next.regs (branchBank k s false zero) = 0 := (banks false zero).trans isZero
  have view : next.comap (branchBank k s flag) =
      ⟨args flag, y.mem⟩ :=
    Data.ext (funext (banks flag)) rfl
  have inj : (branchBank k s flag).Injective := by
    cases flag
    · exact (Fin.natAdd_injective ..).comp (Fin.castAdd_injective ..)
    · exact (Fin.natAdd_injective ..).comp (Fin.natAdd_injective ..)
  obtain ⟨z, exec, good, keep⟩ :=
    ExecWithin.rename_post (Q := fun z => Q z.mem) inj (view.symm ▸ scan)
  have bit := (same result).trans picked
  refine ⟨z, (NativeOrdered.banks_exec run regs).seq ?_, good,
    fun i => (keep (low s i) ?_).trans (same i)⟩
  · cases flag
    · apply exec.branch_neg
      change ¬ next.regs _ < next.regs _
      rw [zeroEq, bit]; decide
    · apply (exec.branch_pos ?_).mono (by omega)
      change next.regs _ < next.regs _
      rw [zeroEq, bit]; decide
  · intro a
    cases flag <;> exact (Fin.castAdd_ne_natAdd i _).symm

private def params (n j r out wb table dst : ℕ) : Fin 78 → ℕ :=
  Fin.append (NativeSlotTable.arguments n j r out false wb table dst)
    (NativeSlotTable.arguments n j r out true wb table dst)

/-- Append public count installation and the two-way dispatch to a layout-producing program. -/
def code {k : ℕ} (p : Code .exact k) (result : Fin k) (d out : ℕ) :
    Code .exact ((k + 3) + 78) :=
  dispatch (NativeOrdered.followedBy p (NativeCutTable.code d out)) (Fin.castAdd 3 result)
    NativeSlotTable.code 38

/-- The dispatcher starts with both publicly determined branch configurations. -/
def initial {k : ℕ} (x : Data k) (n j r out wb table dst : ℕ) : Data ((k + 3) + 78) :=
  NativeOrdered.banks (NativeOrdered.banks x (![table, 1, 0] : Fin 3 → ℕ))
    (params n j r out wb table dst)

variable {n j r out : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
    {B : Level (n * 2 ^ tagBits (2 ^ j)) out r} (step : ShrinkVertexStep A B)

local notation "M" => bundleCount n j r * (3 * quarter (2 ^ j))
local notation "V" => n * 2 ^ tagBits (2 ^ j) * 2 ^ r
local notation "S" => (M * (∑ c, cutCounts (2 ^ j) out step.layout c) +
  V * (out - physicalDegree (2 ^ j) out step.layout))

/-- A computed layout flag and its physical width tape feed the selected slot table.
Both public subdivision tables are installed by the program. -/
theorem exec {K : Type} [CommSemiring K] (N : A.Network K)
    (term : step.geometry.PackedTerm (step.inputNetwork N) step.layout out
      (cyclicTag (tagNumbers (tagBits (2 ^ j)))))
    {k w t wb table dst : ℕ} {p : Code .exact k} (result : Fin k) {x y : Data k}
    (run : ExecWithin w p x y t) (picked : y.regs result = step.layout.toNat)
    (supply : ∀ (i : Fin M) (c : Fin 8), y.mem (wb + (i.val * 8 + c.val)) =
      term.width (step.motifAt i) (NativeAdmission.supplyOrder c))
    (before : wb + M * 8 ≤ table) (scratch : table + 16 ≤ dst) (room : Fits w (dst + S * 6))
    (degree : Fits w out)
    (width : ∀ a e, Fits w (term.width a e)) :
    ∃ z, ExecWithin w (code p result (2 ^ j) out) (initial x n j r out wb table dst) z
        (t + (106 * S + 56)) ∧
      (∀ a (c : Fin 6), z.mem (dst + (step.slotRow.symm a).val * 6 + c.val) =
        NativeSlotRecord.fields step term.width a c) ∧
      (∀ k, (k < table ∨ table + 16 ≤ k) → (k < dst ∨ dst + S * 6 ≤ k) →
        z.mem k = y.mem k) ∧ ∀ i, z.regs (Fin.castAdd 78 (Fin.castAdd 3 i)) = y.regs i := by
  let regs : Fin 3 → ℕ := ![table, 1, 0]
  let prep : Data 3 := ⟨regs, y.mem⟩
  have space := room.of_le (scratch.trans (Nat.le_add_right ..))
  obtain ⟨a, put, counts, frame⟩ := NativeCutTable.exec (w := w) (Nat.two_pow_pos j) prep
    (out := out) rfl rfl space degree
  obtain ⟨b, both, right, left⟩ := NativeOrdered.followedBy_exec_banks (regs := regs) run put
  have data : b.mem = a.mem := congrArg Data.mem right
  have flag := (congrFun left result).trans picked
  have keep (k) (hk : k < table ∨ table + 16 ≤ k) : b.mem k = y.mem k :=
    (congrFun data k).trans (frame k hk)
  have supply' (i : Fin M) (c : Fin 8) := (keep (wb + (i.val * 8 + c.val)) (.inl
    (by have := i.isLt; have := c.isLt; omega))).trans (supply i c)
  have last : table + step.layout.toNat * 8 + 8 ≤ dst := by
    cases step.layout <;> simp <;> omega
  have stride : Fits w (∑ c, cutCounts (2 ^ j) out step.layout c) := by
    apply degree.of_le
    unfold cutCounts
    rw [NativeAdmission.supplyOrder.sum_comp]
    exact sum_keptCount_le_out (Nat.two_pow_pos j) out step.layout
  obtain ⟨s, visit, slots, old⟩ := NativeSlotTable.exec step N term b.mem supply'
    (fun c => (congrFun data _).trans (counts step.layout c)) (before.trans (by omega))
    last room stride width
  let Q (m : ℕ → ℕ) := (∀ a (c : Fin 6), m (dst + (step.slotRow.symm a).val * 6 + c.val) =
      NativeSlotRecord.fields step term.width a c) ∧
    ∀ k, (k < table ∨ table + 16 ≤ k) → (k < dst ∨ dst + S * 6 ≤ k) → m k = y.mem k
  obtain ⟨z, done, ⟨rows, prior⟩, held⟩ := dispatch_exec
    (Fin.castAdd 3 result) 38 (fun b => NativeSlotTable.arguments n j r out b wb table dst)
    rfl both step.layout flag Q ⟨s, visit, slots, fun k hk hs => (old k hs).trans (keep k hk)⟩
  exact ⟨z, done.mono (by omega), rows, prior, fun i => (held _).trans (congrFun left i)⟩

/-- An admitted child runs directly from the raw width words emitted by graph admission.
The execution computes the layout, installs the public counts and builds all physical rows. -/
theorem accepted_exec {K I : Type} [Field K] {gridData : ShrinkGrid K} (N : A.Network K)
    (term : step.geometry.PackedTerm (step.inputNetwork N) step.layout out
      (cyclicTag (tagNumbers (tagBits (2 ^ j)))))
    (grid : gridData.SelectedGridTerm (step.inputNetwork N) term)
    (selected : step.layout = cheaperLayout term.width)
    {k w t R wb table dst : ℕ} (bounded : ∀ e, N.width e ≤ R)
    (idx : gridData.GuessIndex M I) (child : I) (words : Fin M → Fin 8 → ℕ)
    (matchesRows : ∀ i, (idx.rows child i).val = words i)
    (physical : ∀ i, let a := step.motifAt i
      term.order.demandAt (step.inputNetwork N).width a = idx.demand i ∧
      grid.direction a = idx.direction i ∧ ∀ e, ((grid.choice a).val e).val =
        (idx.rows child i).val (NativeAdmission.supplyOrder.symm e))
    {p : Code .exact k} {x y : Data k} (run : ExecWithin w p x y t)
    (tape : ∀ (i : Fin M) (c : Fin 8),
      let u := gridCopies (idx.demand i) gridData.resolution gridData.power
      y.mem (wb + i.val * 8 + c.val) = u * gridData.power +
        if words i c ≤ u * (gridData.shape (idx.direction i)).bound then words i c else 0)
    (before : wb + M * 8 ≤ table) (scratch : table + 16 ≤ dst) (room : Fits w (dst + S * 6))
    (degree : Fits w out)
    (big : Fits w 20) (scores : Fits w (M * (41 * ((R + 1) * gridData.fieldFactor) ^ 2)))
    (fields : Fits w ((R + 1) * gridData.fieldFactor)) :
    let pre := NativeOrdered.followedBy p NativeLayout.code
    let regs : Fin 10 → ℕ := ![wb, M, 0, 0, 0, 0, 0, 0, 0, 0]
    ∃ z, ExecWithin w (code pre (Fin.natAdd k NativeLayout.result) (2 ^ j) out)
        (initial (NativeOrdered.banks x regs) n j r out wb table dst) z
        (t + 51 * M + 106 * S + 65) ∧
      (∀ a (c : Fin 6), z.mem (dst + (step.slotRow.symm a).val * 6 + c.val) =
        NativeSlotRecord.fields step term.width a c) ∧
      (∀ k, (k < table ∨ table + 16 ≤ k) → (k < dst ∨ dst + S * 6 ≤ k) →
        z.mem k = y.mem k) ∧
      z.regs (Fin.castAdd 78 (Fin.castAdd 3 (Fin.natAdd k NativeLayout.result))) =
        step.layout.toNat ∧
      ∀ i, z.regs (Fin.castAdd 78 (Fin.castAdd 3 (Fin.castAdd 10 i))) = y.regs i := by
  intro pre regs
  have access := room.of_le (show wb + M * 8 ≤ dst + S * 6 by omega)
  obtain ⟨b, calcLayout, data, held, answer⟩ := NativeGraphAdmission.selected_layout_exec step N
    term grid selected bounded idx child words matchesRows physical run tape access big scores
  have rows (i : Fin M) (c : Fin 8) : b.mem (wb + (i.val * 8 + c.val)) =
      term.width (step.motifAt i) (NativeAdmission.supplyOrder c) := by
    obtain ⟨demand, _, payload⟩ := physical i
    rw [data, ← Nat.add_assoc, tape]
    exact NativeGraphAdmission.accepted_width step N term grid idx child i _ c _ (matchesRows i)
      demand payload
  have widths (a) (e) : Fits w (term.width a e) := by
    apply fields.of_le
    rw [grid.width_eq]
    exact gridData.supplyField_le term.order (step.inputNetwork N).width (fun arc => bounded _)
      a (grid.direction a) e (grid.choice a)
  obtain ⟨z, done, written, frame, keep⟩ := exec step N term (Fin.natAdd k NativeLayout.result)
    calcLayout answer rows before scratch room degree widths
  exact ⟨z, done.mono (by omega), written,
    fun k a b => (frame k a b).trans (congrFun data k),
    (keep _).trans answer,
    fun i => (keep (Fin.castAdd 10 i)).trans (held i)⟩

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeSelectedSlots
