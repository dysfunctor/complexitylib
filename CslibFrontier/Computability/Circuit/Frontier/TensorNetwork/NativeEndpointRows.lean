/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeSlotEndpoint
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeKeySort
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeKeyRows
import CslibFrontier.Computability.WordRAM.RegisterCopy
import CslibFrontier.Computability.WordRAM.PreservesMask
import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.SymbolicExec
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePlacementOwner

/-!
# Grouping the actual child arcs by both physical endpoints

For either orientation a linear native pass emits each arc's numbered endpoint and original
scratch ordinal. Each position has exactly the child degree many entries, so the existing
native counting sort produces a fixed-stride list at every position.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeEndpointRows

open WordRAM ShrinkVertexStep Geometry SixPartyLayout

private abbrev bank : Fin 33 → Fin 57 := Fin.castAdd 24
private abbrev low : Fin 15 → Fin 57 := Fin.castAdd 42
private abbrev saved (h : Fin 15) : Fin 57 := Fin.natAdd 33 (Fin.castAdd 9 h)
private abbrev desc : Fin 57 := 18
private abbrev slotPtr : Fin 57 := 32
private abbrev answer : Fin 57 := 17
private abbrev ix : Fin 57 := 48
private abbrev count : Fin 57 := 49
private abbrev slots : Fin 57 := 50
private abbrev descriptors : Fin 57 := 51
private abbrev dest : Fin 57 := 52
private abbrev one : Fin 57 := 53
private abbrev two : Fin 57 := 54
private abbrev six : Fin 57 := 55
private abbrev ptr : Fin 57 := 56

private def copy : Code .exact 57 := copyBank saved low ptr
private def setup : Code .exact 57 :=
  ram_exact[slotPtr ← ix * six; slotPtr ← slots + slotPtr; desc ← descriptors]
private def store : Code .exact 57 :=
  ram_exact[ptr ← two * ix; ptr ← dest + ptr; *ptr ← answer; ptr ← ptr + one;
    *ptr ← ix; ix ← ix + one]
private def emit (outgoing : Bool) : Code .exact 57 :=
  .seq copy (.seq setup (.seq ((NativeSlotEndpoint.code outgoing).rename bank) store))

/-- Emit the two-word (position, scratch ordinal) records consumed by counting sort. -/
def scan (outgoing : Bool) : Code .exact 57 := .loop (.lt ix count) (emit outgoing)

variable {n j r out : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
    {B : Level (n * 2 ^ tagBits (2 ^ j)) out r} (step : ShrinkVertexStep A B)
local notation "M" => bundleCount n j r * (3 * quarter (2 ^ j))
local notation "V" => (n * 2 ^ tagBits (2 ^ j) * 2 ^ r)
local notation "S" => (M * (∑ c, cutCounts (2 ^ j) out step.layout c) +
  V * (out - physicalDegree (2 ^ j) out step.layout))
local notation "pad" => cyclicTag (tagNumbers (tagBits (2 ^ j)))

/-- Key of a child arc in the actual orientation-specific grouping. -/
@[expose] def key (outgoing : Bool) (i : Fin S) : Fin V :=
  step.slotPositionNumber (step.geometry.paddedEnd pad step.layout outgoing (step.slotRow i))

/-- Every outgoing or incoming group contains exactly the child degree many scratch rows. -/
theorem regular (outgoing : Bool) (v : Fin V) :
    Nat.card {i // key step outgoing i = v} = out := by
  let endp := step.geometry.paddedEnd (out := out) pad step.layout outgoing
  let eqv : {i // key step outgoing i = v} ≃
      {a // endp a = step.slotPositionNumber.symm v} :=
    Equiv.subtypeEquiv step.slotRow (fun _ => step.slotPositionNumber.eq_symm_apply.symm)
  exact (Nat.card_congr eqv).trans
    (step.geometry.card_paddedEnd pad step.layout outgoing out
      (step.slotPositionNumber.symm v))

/-- The endpoint bank takes the computed layout bit, the arc count and the physical addresses. -/
@[expose] def publicInitial (T : Tables) (j r : ℕ) (flag : Bool) (arcs slotBase descBase base : ℕ)
    (mem : ℕ → ℕ) : Data 57 :=
  let args := (NativeOwner.queryInitial T j r flag 0 mem).regs
  let controls : Fin 9 → ℕ := ![0, arcs, slotBase, descBase, base, 1, 2, 6, 0]
  ⟨Fin.append (fun _ : Fin 33 => 0) (Fin.append (fun h : Fin 15 =>
    args (Fin.castAdd 3 h)) controls), mem⟩

/-- Initial endpoint bank specialized to the selected step and its dense scratch enumeration. -/
@[expose] def initial (T : Tables) (slotBase descBase base : ℕ) (mem : ℕ → ℕ) : Data 57 :=
  publicInitial T j r step.layout S slotBase descBase base mem

/-- The emitter constructs each position key by executing the endpoint query on the actual
stored slot row. The original graph, CD descriptors and six-word rows are all framed. -/
theorem scan_exec {w slotBase descBase base : ℕ} (T : Tables) (outgoing : Bool)
    (width : step.geometry.Motif → Supply → ℕ) (mem : ℕ → ℕ)
    (stored : ∀ (i : Fin S) (c : Fin 6), mem (slotBase + i.val * 6 + c.val) =
      NativeSlotRecord.fields step width (step.slotRow i) c)
    (motifs : ∀ i : Fin M, mem (descBase + i.val * 4 + 2) =
      (arcNumber n _ _ (step.motifArc (step.motifAt i))).val)
    (alloc : T.Allocated n (2 ^ j) base) (graph : T.Holds step mem)
    (slotEnd : slotBase + S * 6 ≤ base) (descEnd : descBase + M * 4 ≤ base)
    (space : Fits w (base + 2 * S)) (oldArcs : Fits w (arcCount n j r))
    (oldNodes : Fits w (n * 2 ^ shrinkBits j r)) (childNodes : Fits w V) :
    let x := initial step T slotBase descBase base mem
    ∃ y, ExecWithin w (scan outgoing) x y (111 * S + 2) ∧ y.regs 48 = S ∧
      Realization.HoldsRecords 2 base (rows (key step outgoing)) y.mem ∧
      ∀ k, k < base ∨ base + 2 * S ≤ k → y.mem k = mem k := by
  intro x
  let C (z : Data 57) := ∀ k : Fin 57, 33 ≤ k.val → k.val ≠ 48 → k.val < 56 →
    z.regs k = x.regs k
  apply scanKeyRows ix count (emit outgoing) (key step outgoing) C x rfl (fun _ _ _ _ => rfl)
    (fun z hz => hz count (by decide) (by decide) (by decide))
  intro v i idx cfg frame
  have before (k) (h : k < base) : v.mem k = mem k := frame _ h
  obtain ⟨a, cp, am, lowArgs, untouched⟩ := copyBank_exec (B := .exact) saved low ptr
    (Fin.castAdd_injective 15 42) (fun h k he => by
      have v := congrArg Fin.val he; change 33 + h.val = k.val at v; omega) w v
  have cpHigh (k : Fin 57) (h : 33 ≤ k.val) : a.regs k = v.regs k :=
    untouched _ (fun l he => by have v := congrArg Fin.val he; change l.val = k.val at v; omega)
  have arg (k : Fin 57) (h : 33 ≤ k.val) (ne : k.val ≠ 48) (lt : k.val < 56) :=
    (cpHigh k h).trans (cfg k h ne lt)
  have sixAt : a.regs six = 6 := arg _ (by decide) (by decide) (by decide)
  have slotsAt : a.regs slots = slotBase := arg _ (by decide) (by decide) (by decide)
  have descAt : a.regs descriptors = descBase := arg _ (by decide) (by decide) (by decide)
  let p := slotBase + i.val * 6
  have rowSpace := space.of_le (show p + 6 ≤ base + 2 * S by
    dsimp [p]; have := i.isLt; omega)
  have offsetFit := rowSpace.of_le (show i.val * 6 ≤ p + 6 by dsimp [p]; omega)
  have rowFit := rowSpace.of_le (Nat.le_add_right p 6)
  obtain ⟨b, setupRun, bm, rowAt, descriptorAt⟩ : ∃ b, ExecWithin w setup a b 3 ∧
      b.mem = a.mem ∧ b.regs slotPtr = p ∧ b.regs desc = descBase := by
    wram_exec [setup, (cpHigh ix (by decide)).trans idx, sixAt, slotsAt, descAt, offsetFit, rowFit]
    exact ⟨rfl, rfl, rfl⟩
  have below (z) (h : z < base) : b.mem z = mem z :=
    (congrFun bm _).trans ((congrFun am _).trans (before _ h))
  have ready : NativeOwner.QueryReady T j r step.layout 0
      ((b.comap bank).comap (Fin.castAdd 15)) := by
    intro h hh
    let k : Fin 15 := ⟨h.val, hh⟩
    have copied := lowArgs k
    have eq : (Fin.castAdd 3 k : Fin 18) = h := Fin.ext rfl
    have input : x.regs (saved k) = (NativeOwner.queryInitial T j r step.layout 0 mem).regs h := by
      simp only [x, initial, publicInitial, saved, Fin.append_right, Fin.append_left, eq]
    have sv := cfg (saved k) (by change 33 ≤ 33 + k.val; omega)
      (by change 33 + k.val ≠ 48; have := k.isLt; omega)
      (by change 33 + k.val < 56; have := k.isLt; omega)
    have kept := setupRun.regs_eq (Code.preserves_of_preservesAllPred
      (P := fun q => q.val < 15) (by decide) (low k) k.isLt)
    exact kept.trans (copied.trans (sv.trans input))
  have vrows (c : Fin 6) : b.mem (p + c.val) =
      NativeSlotRecord.fields step width (step.slotRow i) c :=
    (below _ (by dsimp [p]; have := i.isLt; have := c.isLt; omega)).trans (stored i c)
  have vdesc (j : Fin M) := (below (descBase + j.val * 4 + 2)
    (by have := j.isLt; omega)).trans (motifs j)
  have vg := T.holds_of_agree step alloc graph below
  have query := NativeSlotEndpoint.exec T step outgoing width (step.slotRow i) (b.comap bank)
    rowAt descriptorAt ready vrows vdesc alloc vg (space.of_le (Nat.le_add_right ..)) rowSpace
    (space.of_le (descEnd.trans (Nat.le_add_right ..))) oldArcs oldNodes childNodes
  obtain ⟨u, called, ⟨um, keyWord⟩, leave⟩ :=
    ExecWithin.rename_post (Fin.castAdd_injective 33 24) query
  have stable (k : Fin 57) (h : 33 ≤ k.val) : u.regs k = v.regs k :=
    (leave k (fun j he => by have v := congrArg Fin.val he; change j.val = k.val at v; omega)).trans
      ((setupRun.regs_eq (Code.preserves_of_preservesAllPred (P := fun q => 33 ≤ q.val)
        (by decide) k h)).trans (cpHigh k h))
  have baseAt : u.regs dest = base := (stable _ (by decide)).trans
    (cfg _ (by decide) (by decide) (by decide))
  have oneAt : u.regs one = 1 :=
    (stable _ (by decide)).trans (cfg _ (by decide) (by decide) (by decide))
  have twoAt : u.regs two = 2 :=
    (stable _ (by decide)).trans (cfg _ (by decide) (by decide) (by decide))
  have cur := (stable ix (by decide)).trans idx
  have doubled := space.of_le (show 2 * i.val ≤ base + 2 * S by have := i.isLt; omega)
  have loc := space.of_le (show base + 2 * i.val ≤ base + 2 * S by have := i.isLt; omega)
  have nxt := space.of_le (show base + 2 * i.val + 1 ≤ base + 2 * S by have := i.isLt; omega)
  have inc := space.of_le (show i.val + 1 ≤ base + 2 * S by have := i.isLt; omega)
  change u.regs answer = (key step outgoing i).val at keyWord
  obtain ⟨y, run, idx', write⟩ : ∃ y, ExecWithin w store u y 6 ∧ y.regs ix = i.val + 1 ∧
      y.mem = Function.update (Function.update u.mem (base + 2 * i.val) (key step outgoing i).val)
        (base + 2 * i.val + 1) i.val := by
    wram_exec [store, cur, oneAt, twoAt, baseAt, keyWord, doubled, loc, nxt, inc]
    exact ⟨rfl, rfl⟩
  refine ⟨y, cp.seq (setupRun.seq (called.seq run)), idx', ?_, ?_⟩
  · intro k hk hne hlt
    exact (run.regs_eq (Code.preserves_of_preservesAllPred
      (P := fun k => 33 ≤ k.val ∧ k.val ≠ 48 ∧ k.val < 56) (by decide) k ⟨hk,hne,hlt⟩)).trans
      ((stable k hk).trans (cfg k hk hne hlt))
  · rw [write, show u.mem = v.mem from um.trans (bm.trans am)]

/-- The gather also retains each scratch arc's physical endpoint for the full dart address pass. -/
theorem exists_gather_with_keys (outgoing : Bool) :
    ∃ (k C : ℕ) (program : Code .exact (NativeKeySort.Registers 57 k)),
    ∀ {n j r out w slotBase descBase base : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
      {B : Level (n * 2 ^ tagBits (2 ^ j)) out r} (step : ShrinkVertexStep A B)
      (T : Tables) (width : step.geometry.Motif → Supply → ℕ) (mem : ℕ → ℕ),
      let m := bundleCount n j r * (3 * quarter (2 ^ j))
      let v := n * 2 ^ tagBits (2 ^ j) * 2 ^ r
      let arcs := m * (∑ c, cutCounts (2 ^ j) out step.layout c) +
        v * (out - physicalDegree (2 ^ j) out step.layout)
      let start := initial step T slotBase descBase base mem
      start.Bounded w →
      (∀ (i : Fin arcs) (c : Fin 6), mem (slotBase + i.val * 6 + c.val) =
        NativeSlotRecord.fields step width (step.slotRow i) c) →
      (∀ i : Fin m, mem (descBase + i.val * 4 + 2) = (arcNumber n _ _
        (step.motifArc (step.motifAt i))).val) →
      T.Allocated n (2 ^ j) base → T.Holds step mem →
      slotBase + arcs * 6 ≤ base → descBase + m * 4 ≤ base →
      Fits w (base + 2 * arcs + v + 2 * arcs) → Fits w 2 →
      Fits w (arcCount n j r) → Fits w (n * 2 ^ shrinkBits j r) → Fits w v →
      ∃ y, ExecWithin w program (NativeKeySort.initial k arcs v base start) y
          (C * (arcs + v + 1)) ∧ (∀ a < base, y.mem a = mem a) ∧
        (∀ i : Fin arcs, y.mem (base + 2 * i.val) = (key step outgoing i).val) ∧
        ∀ (pos : Fin v) (h : Fin out),
          y.mem (base + 2 * arcs + v + 2 * (pos.val * out + h.val) + 1) =
          (sourceAt (key step outgoing) (regular step outgoing) pos h).val.val := by
  obtain ⟨k, C, program, build⟩ := NativeKeySort.exists_builder_with_keys (scan outgoing) 111
  refine ⟨k, C, program, ?_⟩
  intro n j r out w slotBase descBase base A B step T width mem m v arcs start bounded
    data ids alloc graph slotEnd descEnd room twoFit oldArcs oldNodes childNodes
  obtain ⟨y, rowsRun, _, keys, frame⟩ := scan_exec step T outgoing width mem data ids alloc graph
    slotEnd descEnd (room.of_le (show base + 2 * arcs ≤ base + 2 * arcs + v + 2 * arcs by omega))
    oldArcs oldNodes childNodes
  obtain ⟨z, run, atOut, _, old, keysAt, list⟩ := build (key step outgoing) (regular step outgoing)
    start bounded twoFit room ⟨y, rowsRun, keys, frame⟩
  exact ⟨z, run, old, keysAt, fun pos h => by simpa only [atOut] using list pos h⟩

/-- One fixed program materializes a fixed-stride endpoint group for every child position.
The second word of each grouped entry is the ordinal in the complete six-word slot array. -/
theorem exists_gather (outgoing : Bool) :
    ∃ (k C : ℕ) (program : Code .exact (NativeKeySort.Registers 57 k)),
    ∀ {n j r out w slotBase descBase base : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
      {B : Level (n * 2 ^ tagBits (2 ^ j)) out r} (step : ShrinkVertexStep A B)
      (T : Tables) (width : step.geometry.Motif → Supply → ℕ) (mem : ℕ → ℕ),
      let m := bundleCount n j r * (3 * quarter (2 ^ j))
      let v := n * 2 ^ tagBits (2 ^ j) * 2 ^ r
      let arcs := m * (∑ c, cutCounts (2 ^ j) out step.layout c) +
        v * (out - physicalDegree (2 ^ j) out step.layout)
      let start := initial step T slotBase descBase base mem
      start.Bounded w →
      (∀ (i : Fin arcs) (c : Fin 6), mem (slotBase + i.val * 6 + c.val) =
        NativeSlotRecord.fields step width (step.slotRow i) c) →
      (∀ i : Fin m, mem (descBase + i.val * 4 + 2) = (arcNumber n _ _
        (step.motifArc (step.motifAt i))).val) →
      T.Allocated n (2 ^ j) base → T.Holds step mem →
      slotBase + arcs * 6 ≤ base → descBase + m * 4 ≤ base →
      Fits w (base + 2 * arcs + v + 2 * arcs) → Fits w 2 →
      Fits w (arcCount n j r) → Fits w (n * 2 ^ shrinkBits j r) → Fits w v →
      ∃ y, ExecWithin w program (NativeKeySort.initial k arcs v base start) y
          (C * (arcs + v + 1)) ∧ (∀ a < base, y.mem a = mem a) ∧
        ∀ (pos : Fin v) (h : Fin out),
          y.mem (base + 2 * arcs + v + 2 * (pos.val * out + h.val) + 1) =
          (sourceAt (key step outgoing) (regular step outgoing) pos h).val.val := by
  obtain ⟨k, C, p, gather⟩ := exists_gather_with_keys outgoing
  refine ⟨k, C, p, ?_⟩
  intro n j r out w slotBase descBase base A B step T width mem m v arcs start bounded
    data ids alloc graph slotEnd descEnd room twoFit oldArcs oldNodes childNodes
  obtain ⟨y, run, frame, _, grouped⟩ := gather step T width mem bounded data ids alloc graph
    slotEnd descEnd room twoFit oldArcs oldNodes childNodes
  exact ⟨y, run, frame, grouped⟩

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeEndpointRows
