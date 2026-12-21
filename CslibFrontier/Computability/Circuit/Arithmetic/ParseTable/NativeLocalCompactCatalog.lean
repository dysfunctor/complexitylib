/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeLocalCompactDecode
import CslibFrontier.Foundations.Data.List.RowMajor
import Mathlib.Data.List.GetD

/-!
# Fixed compressor catalog and compact register builder

This module supplies the compressor-dependent `O_T(1)` `Recipe.CompactCatalog` and the prefix-stable
register-builder combinators used by `NativeLocalCompactCompile.lean` to compile an iteration orbit
into a `W`-free `Recipe.CompactHead`.

## Main definitions

* `Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.compactCatalog`: the fixed `O_T(1)` catalog
  of shrinking and refresh grid shapes and scalar tables for a compressor `T : BlockTables K D`,
  matching the incident/tie/direction orders of `laneOrders canonicalOrders`.
* Register builders: prefix-monotone append helpers for
  `List CompactReg` preserving exactness (`RegsExact`), structural bounds (`CompactReg.Bounded`),
  and previously emitted register values.

## Main results

* `lookup_numberedCatalog_shrink`, `lookup_numberedCatalog_refresh`: exact catalog lookup.
* `compactMapSpec_materialize_eq`: a `CompactMapSpec` materializes to `ShrinkVertexStep.mapSpecOf`.
* `compactCopyMapSpec_materialize_eq`: a `CompactCopyMapSpec` materializes to
  `RefreshNumbering.refreshMapSpecOf`.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking

/-! ### Prefix-stable compact register builder -/

namespace Recipe

open SixPartyLayout

/-- Maximum of two naturals via `listMax`. -/
@[simp] theorem listMax_pair (a b : ℕ) : listMax [a, b] = max a b := by
  simp [listMax]

/-- `listMax` over a list equals `0` on `[]` and commutes with `cons`. -/
theorem listMax_foldl_eq (acc : ℕ) (xs : List ℕ) :
    xs.foldl max acc = max acc (listMax xs) := by
  simpa only [listMax, Nat.max_zero] using
    List.foldl_assoc (op := max) (l := xs) (a₁ := acc) (a₂ := 0)

@[simp] theorem listMax_cons (a : ℕ) (xs : List ℕ) :
    listMax (a :: xs) = max a (listMax xs) := by
  simpa [listMax] using listMax_foldl_eq a xs

theorem le_listMax_of_mem {xs : List ℕ} {x : ℕ} (hx : x ∈ xs) : x ≤ listMax xs :=
  List.le_max_of_mem (List.mem_cons_of_mem 0 hx)

/-- `listMax` over a complete enumeration of a finite type equals `Finset.univ.sup`. -/
theorem listMax_map_eq_sup {α : Type*} [Fintype α] {l : List α} (hl : ∀ a : α, a ∈ l)
    (f : α → ℕ) : listMax (l.map f) = Finset.univ.sup f := by
  apply le_antisymm
  · refine listMax_le_of_forall fun y hy => ?_
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hy
    exact Finset.le_sup (f := f) (Finset.mem_univ a)
  · refine Finset.sup_le fun a _ => ?_
    exact le_listMax_of_mem (List.mem_map_of_mem (hl a))

/-- A sum instruction over a finite vector of registers adds their represented values. -/
theorem CompactReg.evalRaw_sum_ofFn {n : ℕ} {input : List Bool} {rs : List ℕ}
    {reg val : Fin n → ℕ} (h : ∀ i, rs.getD (reg i) 0 = val i) :
    (CompactReg.sum (List.ofFn reg)).evalRaw input rs = ∑ i, val i := by
  simp only [CompactReg.evalRaw, List.map_ofFn, List.sum_ofFn, Function.comp_apply]
  exact Finset.sum_congr rfl fun i _ => h i

/-- If `prog` is a prefix of `progFull`, every earlier register `k < prog.length` keeps its
value. -/
theorem getD_runCompactRegs_of_prefix {bound : ℕ} {input : List Bool}
    {prog progFull : List CompactReg} (hp : prog <+: progFull) {k : ℕ} (hk : k < prog.length) :
    (runCompactRegs bound input progFull).getD k 0 =
      (runCompactRegs bound input prog).getD k 0 := by
  obtain ⟨rest, rfl⟩ := hp
  have htake : (prog ++ rest).take prog.length = prog := by
    rw [List.take_append_of_le_length le_rfl, List.take_length]
  rw [← getD_runCompactRegs_take bound input (prog ++ rest) hk, htake]

/-- Extending a compact program preserves a register's index, its value and its bound. -/
theorem bounded_register_of_prefix {bound : ℕ} {input : List Bool}
    {prog progFull : List CompactReg} (hp : prog <+: progFull) {k v limit : ℕ}
    (h : k < prog.length ∧ (runCompactRegs bound input prog).getD k 0 = v ∧ v ≤ limit) :
    k < progFull.length ∧ (runCompactRegs bound input progFull).getD k 0 = v ∧ v ≤ limit :=
  ⟨h.1.trans_le hp.length_le, (getD_runCompactRegs_of_prefix hp h.1).trans h.2.1, h.2.2⟩

/-- An instruction in an appended batch may use the values of any register in the
original program. Its index is the old length plus its position in the batch. -/
theorem getD_runCompactRegs_append_at {bound : ℕ} {input : List Bool}
    {prog batch : List CompactReg} {i v : ℕ} (hi : i < batch.length)
    (hval : ∀ rs : List ℕ,
      (∀ k < prog.length, rs.getD k 0 = (runCompactRegs bound input prog).getD k 0) →
      batch[i].evalRaw input rs = v)
    (hle : v ≤ bound) :
    (runCompactRegs bound input (prog ++ batch)).getD (prog.length + i) 0 = v := by
  have hlt : prog.length + i < (prog ++ batch).length := by simpa using hi
  have pref : prog <+: (prog ++ batch).take (prog.length + i) :=
    List.prefix_take_iff.mpr ⟨List.prefix_append .., Nat.le_add_right ..⟩
  rw [getD_runCompactRegs bound input _ hlt,
    List.getElem_append_right (Nat.le_add_right prog.length i)]
  simp only [Nat.add_sub_cancel_left]
  rw [hval _ (fun k hk => getD_runCompactRegs_of_prefix pref hk), min_eq_right hle]

/-- Reading a register emitted with uncapped value `v ≤ bound` returns `v`. -/
theorem getD_runCompactRegs_append_last {bound : ℕ} {input : List Bool}
    {prog : List CompactReg} {g : CompactReg} {v : ℕ}
    (hv : g.evalRaw input (runCompactRegs bound input prog) = v) (hle : v ≤ bound) :
    (runCompactRegs bound input (prog ++ [g])).getD prog.length 0 = v := by
  rw [runCompactRegs_concat, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by simp), length_runCompactRegs, Nat.sub_self]
  simp [hv, min_eq_right hle]

theorem getD_runCompactRegs_le (bound : ℕ) (input : List Bool) (prog : List CompactReg) (r : ℕ) :
    (runCompactRegs bound input prog).getD r 0 ≤ bound := by
  by_cases hr : r < prog.length
  · rw [getD_runCompactRegs bound input prog hr]
    exact min_le_left ..
  · rw [List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (by rw [length_runCompactRegs]; omega)]
    exact Nat.zero_le bound

/-- `regVal` of a register computed by `runCompactRegs` always equals `getD`. -/
theorem regVal_runCompactRegs (bound : ℕ) (input : List Bool) (prog : List CompactReg) (r : ℕ) :
    regVal bound (runCompactRegs bound input prog) r =
      (runCompactRegs bound input prog).getD r 0 :=
  min_eq_right (getD_runCompactRegs_le bound input prog r)

/-- Materializing a register in any extension reads its value in the original program.
The interpreter already caps each register, so the caller needs no second size bound. -/
theorem regVal_runCompactRegs_of_prefix {bound : ℕ} {input : List Bool}
    {prog progFull : List CompactReg} (hp : prog <+: progFull) {k v : ℕ} (hk : k < prog.length)
    (hv : (runCompactRegs bound input prog).getD k 0 = v) :
    regVal bound (runCompactRegs bound input progFull) k = v :=
  (regVal_runCompactRegs ..).trans ((getD_runCompactRegs_of_prefix hp hk).trans hv)

/-- Append one instruction to a compact register program, returning its register index and the
extended program. -/
def emitReg (prog : List CompactReg) (g : CompactReg) : ℕ × List CompactReg :=
  (prog.length, prog ++ [g])

theorem emitReg_prefix (prog : List CompactReg) (g : CompactReg) :
    prog <+: (emitReg prog g).2 :=
  List.prefix_append prog [g]

theorem emitReg_lt (prog : List CompactReg) (g : CompactReg) :
    (emitReg prog g).1 < (emitReg prog g).2.length := by
  simp [emitReg]

theorem getD_ofFn {α : Type*} {n i : ℕ} (f : Fin n → α) (d : α) (h : i < n) :
    (List.ofFn f).getD i d = f ⟨i, h⟩ := by
  rw [List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact h), List.getElem_ofFn]

/-- Register `r` is in bounds in `prog` and holds value `v` under `runCompactRegs`. -/
def RegHolds (bound : ℕ) (input : List Bool) (prog : List CompactReg) (r v : ℕ) : Prop :=
  r < prog.length ∧ (runCompactRegs bound input prog).getD r 0 = v

namespace RegHolds

variable {bound : ℕ} {input : List Bool} {prog prog' : List CompactReg} {r v : ℕ}

theorem mono (hp : prog <+: prog') (h : RegHolds bound input prog r v) :
    RegHolds bound input prog' r v :=
  ⟨h.1.trans_le hp.length_le, (getD_runCompactRegs_of_prefix hp h.1).trans h.2⟩

theorem getD (hp : prog <+: prog') (h : RegHolds bound input prog r v) :
    (runCompactRegs bound input prog').getD r 0 = v :=
  (h.mono hp).2

theorem regVal (hp : prog <+: prog') (h : RegHolds bound input prog r v) :
    Recipe.regVal bound (runCompactRegs bound input prog') r = v :=
  regVal_runCompactRegs_of_prefix hp h.1 h.2

theorem of_emitReg {g : CompactReg}
    (hv : g.evalRaw input (runCompactRegs bound input prog) = v) (hle : v ≤ bound) :
    RegHolds bound input (emitReg prog g).2 (emitReg prog g).1 v :=
  ⟨emitReg_lt prog g, getD_runCompactRegs_append_last hv hle⟩

theorem emitReg_const (hle : v ≤ bound) :
    RegHolds bound input (emitReg prog (.const v)).2 (emitReg prog (.const v)).1 v :=
  .of_emitReg rfl hle

theorem emitReg_sum_ofFn {n : ℕ} {reg val : Fin n → ℕ}
    (h : ∀ i, RegHolds bound input prog (reg i) (val i)) (hle : ∑ i, val i ≤ bound) :
    RegHolds bound input (emitReg prog (.sum (List.ofFn reg))).2
      (emitReg prog (.sum (List.ofFn reg))).1 (∑ i, val i) :=
  .of_emitReg (CompactReg.evalRaw_sum_ofFn fun i => (h i).2) hle

theorem emitReg_sum_pair {r₁ r₂ v₁ v₂ : ℕ}
    (h₁ : RegHolds bound input prog r₁ v₁) (h₂ : RegHolds bound input prog r₂ v₂)
    (hle : v₁ + v₂ ≤ bound) :
    RegHolds bound input (emitReg prog (.sum [r₁, r₂])).2
      (emitReg prog (.sum [r₁, r₂])).1 (v₁ + v₂) :=
  .of_emitReg (by simp only [CompactReg.evalRaw, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Nat.add_zero, h₁.2, h₂.2]) hle

theorem emitReg_balanced {p i : ℕ} (h : RegHolds bound input prog r v)
    (hle : v / p + (if i < v % p then 1 else 0) ≤ bound) :
    RegHolds bound input (emitReg prog (.balanced r p i)).2
      (emitReg prog (.balanced r p i)).1 (v / p + if i < v % p then 1 else 0) :=
  .of_emitReg (by simp only [CompactReg.evalRaw, h.2]) hle

theorem emitReg_linear {m a vm va c : ℕ}
    (hm : RegHolds bound input prog m vm) (ha : RegHolds bound input prog a va)
    (hle : vm * c + va ≤ bound) :
    RegHolds bound input (emitReg prog (.linear m c a)).2
      (emitReg prog (.linear m c a)).1 (vm * c + va) :=
  .of_emitReg (by simp only [CompactReg.evalRaw, hm.2, ha.2]) hle

theorem emitReg_gridCopies_pair {r₁ r₂ v₁ v₂ d : ℕ}
    (h₁ : RegHolds bound input prog r₁ v₁) (h₂ : RegHolds bound input prog r₂ v₂)
    (hle : max v₁ v₂ / d + 1 ≤ bound) :
    RegHolds bound input (emitReg prog (.gridCopies [r₁, r₂] d)).2
      (emitReg prog (.gridCopies [r₁, r₂] d)).1 (max v₁ v₂ / d + 1) :=
  .of_emitReg (by simp only [CompactReg.evalRaw, List.map_cons, List.map_nil, listMax_pair,
    h₁.2, h₂.2]) hle

end RegHolds

/-! ### Compact postfix flattening of `LocalData` -/

end Recipe

/-! ### Fixed `O_T(1)` compressor catalog -/

namespace BinaryLane

open Recipe Geometry SixPartyLayout PortRefresh RotationMap
open SixPartyLayout.NativeShrinkLookupBatch

/-- Numeric tag of each six-party role. -/
def partyIdx : Party → ℕ
  | .a => 0
  | .b => 1
  | .c => 2
  | .d => 3
  | .m => 4
  | .n => 5

theorem partyIdx_injective : Function.Injective partyIdx := by
  intro p₁ p₂ h
  cases p₁ <;> cases p₂ <;> simp [partyIdx] at h ⊢

/-- Explicit enumeration of all dense ties at port exponent `p`. -/
def tieEnum (p : ℕ) : List (RefreshTie (Fin (2 ^ p))) :=
  (List.finRange 2).flatMap fun t =>
    (List.finRange (2 ^ p)).flatMap fun j =>
      (List.finRange (2 ^ p)).map fun k => (t, j, k)

theorem mem_tieEnum (p : ℕ) (a : RefreshTie (Fin (2 ^ p))) : a ∈ tieEnum p := by
  rcases a with ⟨t, j, k⟩
  simp [tieEnum, List.mem_flatMap, List.mem_map, List.mem_finRange]

open Classical in
/-- Canonical incident-supply order for a six-party role, matching `laneOrders canonicalOrders`. -/
noncomputable def canonicalInc (p : Party) : Fin (Nat.card (Incident p)) ≃ Incident p :=
  (Finite.equivFin (Incident p)).symm

open Classical in
/-- Canonical incident-expander-arc order at a refresh port, matching
`laneOrders canonicalOrders`. -/
noncomputable def canonicalRefreshInc {K D : Type} [Fintype D] (T : BlockTables K D)
    (portIdx : Fin (2 ^ T.port)) :
    Fin (Nat.card (T.graph.PortArcs portIdx)) ≃ T.graph.PortArcs portIdx :=
  (Finite.equivFin (T.graph.PortArcs portIdx)).symm

open Classical in
/-- Canonical tie-end order at a refresh port, matching `laneOrders canonicalOrders`. -/
noncomputable def canonicalRefreshTies (p : ℕ) (portIdx : Fin (2 ^ p)) :
    Fin (Nat.card (RefreshNumbering.TieEnd portIdx)) ≃ RefreshNumbering.TieEnd portIdx :=
  (Finite.equivFin (RefreshNumbering.TieEnd portIdx)).symm

open Classical in
/-- Canonical expander-direction order, matching `laneOrders canonicalOrders`. -/
noncomputable def canonicalDirs (D : Type) [Fintype D] : D ≃ Fin (Nat.card D) :=
  Finite.equivFin D

/-- Catalog lookup key for a shrinking map at `(p, z)`. -/
def shrinkCatalogKey {res : ℕ} (p : Party) (z : Demand → Fin (res + 1)) : List ℕ :=
  [partyIdx p, (z .ab).val, (z .cd).val]

theorem shrinkCatalogKey_injective {res : ℕ} :
    Function.Injective (fun x : Party × (Demand → Fin (res + 1)) => shrinkCatalogKey x.1 x.2) := by
  rintro ⟨p₁, z₁⟩ ⟨p₂, z₂⟩ h
  simp only [shrinkCatalogKey, List.cons.injEq, and_true] at h
  obtain ⟨hp, hab, hcd⟩ := h
  refine Prod.ext (partyIdx_injective hp) (funext fun e => ?_)
  cases e
  · exact Fin.ext hab
  · exact Fin.ext hcd

/-- Fixed catalog entry for a shrinking map at `(p, z)`. -/
noncomputable def shrinkCatalogEntry {K : Type} (label : K → ℕ)
    (S : ShrinkGrid K) (p : Party)
    (z : Demand → Fin (S.resolution + 1)) : ShrinkCatalogEntry where
  headerBits := S.power
  selectors := (S.shape z).count
  widths := List.ofFn fun i => List.ofFn fun sel => (S.shape z).width sel (canonicalInc p i)
  checkWidths := ShrinkVertexStep.allSupplies.map fun e =>
    List.ofFn fun sel => (S.shape z).width sel e
  chunk := targetWidth (fun e => S.power * (z e).val) p
  table := ShrinkVertexStep.shrinkCatalog S z p (canonicalInc p)
    label

/-- Catalog lookup key for a refresh map at `(portIdx, z)`. -/
def refreshCatalogKey {res : ℕ} (p : ℕ) (portIdx : Fin (2 ^ p))
    (z : RefreshTie (Fin (2 ^ p)) → Fin (res + 1)) : List ℕ :=
  portIdx.val :: (tieEnum p).map fun a => (z a).val

theorem refreshCatalogKey_injective {res : ℕ} (p : ℕ) :
    Function.Injective (fun x : Fin (2 ^ p) × (RefreshTie (Fin (2 ^ p)) → Fin (res + 1)) =>
      refreshCatalogKey p x.1 x.2) := by
  rintro ⟨i₁, z₁⟩ ⟨i₂, z₂⟩ h
  simp only [refreshCatalogKey, List.cons.injEq] at h
  obtain ⟨hi, hz⟩ := h
  refine Prod.ext (Fin.ext hi) (funext fun a => Fin.ext ?_)
  exact List.map_inj_left.mp hz a (mem_tieEnum p a)

/-- Fixed catalog entry for a refresh map at `(portIdx, z)`. -/
noncomputable def refreshCatalogEntry {K D : Type} [Fintype D] (label : K → ℕ)
    (T : BlockTables K D) (portIdx : Fin (2 ^ T.port))
    (z : RefreshTie (Fin (2 ^ T.port)) → Fin (T.resolution + 1)) : RefreshCatalogEntry where
  headerBits := T.power
  selectors := (T.table z).count
  widths := List.ofFn fun i => List.ofFn fun sel =>
    (T.table z).width sel (canonicalRefreshInc T portIdx i).val
  baseWidths := List.ofFn fun q => T.power * (z (canonicalRefreshTies T.port portIdx q).1).val
  checkWidths := (List.finRange (2 ^ T.port)).flatMap fun a =>
    List.ofFn fun d : Fin (Nat.card D) =>
      List.ofFn fun sel => (T.table z).width sel (a, (canonicalDirs D).symm d)
  table := RefreshNumbering.refreshCatalog (T.table z) portIdx (canonicalRefreshInc T portIdx)
    (canonicalRefreshTies T.port portIdx) label

open Classical in
/-- **The fixed `O_T(1)` compact catalog of a compressor `T`.** -/
noncomputable def numberedCatalog {K D : Type} [Fintype D] (label : K → ℕ)
    (T : BlockTables K D) : CompactCatalog where
  shrink := Recipe.realized (fun _ : Party × (Demand → Fin (T.grid.resolution + 1)) => True)
    (fun x => shrinkCatalogKey x.1 x.2) (fun x => shrinkCatalogEntry label T.grid x.1 x.2)
  refresh := Recipe.realized
    (fun _ : Fin (2 ^ T.port) × (RefreshTie (Fin (2 ^ T.port)) → Fin (T.resolution + 1)) => True)
    (fun x => refreshCatalogKey T.port x.1 x.2) (fun x => refreshCatalogEntry label T x.1 x.2)

/-- The catalog with the scalar numbering shared by all stages of the compiler. -/
noncomputable abbrev compactCatalog {K D : Type} [ScalarIndex K] [Fintype D]
    (T : BlockTables K D) : CompactCatalog :=
  numberedCatalog (fun k => (ScalarIndex.number k).val) T

theorem lookup_numberedCatalog_shrink {K D : Type} [Fintype D] (label : K → ℕ)
    (T : BlockTables K D) (p : Party) (z : Demand → Fin (T.grid.resolution + 1)) :
    (numberedCatalog label T).shrink.lookup (shrinkCatalogKey p z) =
      some (shrinkCatalogEntry label T.grid p z) := by
  classical
  refine Recipe.lookup_realized (P := fun _ => True)
    (key := fun x => shrinkCatalogKey x.1 x.2)
    (fun _ _ _ _ hk => congrArg (fun q => shrinkCatalogEntry label T.grid q.1 q.2)
      (shrinkCatalogKey_injective hk))
    (j := (p, z)) trivial

theorem lookup_numberedCatalog_refresh {K D : Type} [Fintype D] (label : K → ℕ)
    (T : BlockTables K D) (portIdx : Fin (2 ^ T.port))
    (z : RefreshTie (Fin (2 ^ T.port)) → Fin (T.resolution + 1)) :
    (numberedCatalog label T).refresh.lookup (refreshCatalogKey T.port portIdx z) =
      some (refreshCatalogEntry label T portIdx z) := by
  classical
  refine Recipe.lookup_realized (P := fun _ => True)
    (key := fun x => refreshCatalogKey T.port x.1 x.2)
    (fun _ _ _ _ hk => congrArg (fun q => refreshCatalogEntry label T q.1 q.2)
      (refreshCatalogKey_injective T.port hk))
    (j := (portIdx, z)) trivial

/-! ### Agreement between `CompactMapSpec.materialize` and `ShrinkVertexStep.mapSpec` -/

/-- A compact shrinking map specification materializes to `ShrinkVertexStep.mapSpec` under
`laneOrders canonicalOrders` and any compatible scalar bank. -/
theorem compactMapSpec_materialize_eq {K D : Type} [Field K] [Fintype D]
    {num : ℕ} {scalar : Fin num → K}
    (label : K → ℕ) (hlabel : ∀ i, label (scalar i) = i.val)
    (T : BlockTables K D) {n j r out : ℕ}
    {A : Level n (2 ^ j) (shrinkBits j r)} {B : Level (n * 2 ^ tagBits (2 ^ j)) out r}
    (step : ShrinkVertexStep A B) (N : A.Network K)
    (term : step.geometry.PackedTerm (step.inputNetwork N) step.layout out
      (cyclicTag (BitString.zmodEquivFin (tagBits (2 ^ j)))))
    (grid : T.grid.SelectedGridTerm (step.inputNetwork N) term)
    (v : Fin (n * 2 ^ tagBits (2 ^ j)) × BitString r)
    (bank : (step.preparedTerm N term T.grid grid).ScalarBank v scalar)
    (m : step.geometry.LocalMap step.layout (step.outputNumbering.nodes.symm v))
    (bound : ℕ) (regs : List ℕ) (cm : CompactMapSpec)
    (hparty : cm.partyIdx = partyIdx m.party)
    (hcopies : regVal bound regs cm.copiesReg =
      gridCopies (term.order.demandAt (step.inputNetwork N).width m.motif)
        T.grid.resolution T.grid.power)
    (hdirs : cm.dirRegs.map (regs.getD · 0) =
      [(grid.direction m.motif .ab).val, (grid.direction m.motif .cd).val])
    (hanchor : cm.anchor =
      ((((laneOrders canonicalOrders).shrink step v).inc m.party).symm (anchor m.party)).val)
    (hsupply : cm.supply = List.ofFn fun i =>
      (((laneOrders canonicalOrders).shrink step v).order
        (step.partyKey v m (.inr (.inr (.inl
          (((laneOrders canonicalOrders).shrink step v).inc m.party i)))))).val)
    (hdemand : cm.demand =
      (((laneOrders canonicalOrders).shrink step v).order
        (step.partyKey v m (.inr (.inl ())))).val)
    (hchecks : cm.checkRegs.length = ShrinkVertexStep.allSupplies.length ∧
      ∀ (i : ℕ) (hi : i < ShrinkVertexStep.allSupplies.length),
        regVal bound regs (cm.checkRegs.getD i 0) =
          ((grid.choice m.motif).val ShrinkVertexStep.allSupplies[i]).val) :
    cm.materialize (numberedCatalog label T) bound regs =
      step.mapSpec N term T.grid grid v ((laneOrders canonicalOrders).shrink step v) bank m := by
  let O := (laneOrders canonicalOrders).shrink step v
  have hspec := step.mapSpec_eq_mapSpecOf T.grid v O m N term grid
    label
    hlabel bank
    (gridCopies (term.order.demandAt (step.inputNetwork N).width m.motif)
      T.grid.resolution T.grid.power)
    (grid.direction m.motif) (fun e => ((grid.choice m.motif).val e).val)
    rfl rfl (fun _ => rfl)
  rw [hspec]
  unfold CompactMapSpec.materialize ShrinkVertexStep.mapSpecOf
  have hkey : cm.partyIdx :: cm.dirRegs.map (regs.getD · 0) =
      shrinkCatalogKey m.party (grid.direction m.motif) := by
    rw [hparty, hdirs]; rfl
  simp only [hkey, lookup_numberedCatalog_shrink, Option.getD_some, shrinkCatalogEntry]
  rw [hcopies, hanchor, hsupply, hdemand]
  congr 1
  · refine List.ext_getElem (by simp) fun i hi₁ hi₂ => ?_
    have hi : i < ShrinkVertexStep.allSupplies.length := by simpa using hi₂
    simp only [List.getElem_map, List.getElem_range]
    refine Prod.ext ?_ (hchecks.2 i hi)
    rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map]

/-! ### Agreement between `CompactCopyMapSpec.materialize` and `RefreshNumbering.mapSpec` -/

private theorem refreshTable_count_widthRow_of_heq {D K : Type} {p : ℕ}
    {ports : RotationMap (Fin (2 ^ p)) D} {b₁ b₂ : RefreshTie (Fin (2 ^ p)) → ℕ}
    (hb : b₁ = b₂) {R₁ : RefreshTable ports b₁ K} {R₂ : RefreshTable ports b₂ K}
    (hR : HEq R₁ R₂) :
    R₁.count = R₂.count ∧ ∀ e : Fin (2 ^ p) × D,
      (List.ofFn fun sel => R₁.width sel e) = (List.ofFn fun sel => R₂.width sel e) := by
  subst hb
  cases hR
  exact ⟨rfl, fun _ => rfl⟩

/-- A compact refresh map specification materializes to `RefreshNumbering.mapSpec` under
`laneOrders canonicalOrders` and any compatible scalar bank. -/
theorem compactCopyMapSpec_materialize_eq {K D : Type} [Field K] [Fintype D]
    {num : ℕ} {scalar : Fin num → K}
    (label : K → ℕ) (hlabel : ∀ i, label (scalar i) = i.val)
    (T : BlockTables K D) {n r : ℕ}
    (L : Level n (2 ^ T.port) (T.port + r)) (N : L.Network K)
    (hn : 2 ≤ 2 ^ T.port) (nl : ∀ j i, T.graph.neighbor j i ≠ j)
    (v : Fin (n * 2 ^ T.port) × BitString r)
    (term : (RefreshNumbering.plan L N).PortTerm (G := T.graph) (K := K))
    (indexed : term.IndexedPayload (2 ^ T.degrees.headD T.port) T.resolution T.power
      T.portRate T.portCharge)
    {dir : Fin n × BitString r → RefreshTie (Fin (2 ^ T.port)) → Fin (T.resolution + 1)}
    (fg : term.FollowsGrid T.slot₀ T.table dir)
    (bank : (RefreshNumbering.preparedTerm (hn := hn) (nl := nl) (slots := T.slots)
      term).ScalarBank v scalar)
    (bound : ℕ) (regs : List ℕ) (cm : CompactCopyMapSpec)
    (hport : cm.portIdx = (finProdFinEquiv.symm v.1).2.val)
    (hcopies : regVal bound regs cm.copiesReg =
      (term.template (Equiv.symm (Numbering.nodes
        (RefreshNumbering.output L T.graph hn nl T.slots)) v).1).copies)
    (hdirs : cm.dirRegs.map (regs.getD · 0) =
      (tieEnum T.port).map fun a =>
        (dir (Equiv.symm (Numbering.nodes
          (RefreshNumbering.output L T.graph hn nl T.slots)) v).1 a).val)
    (hanchor : cm.anchor =
      (((laneOrders canonicalOrders).refresh T.graph
          (2 ^ T.degrees.headD T.port - (1 + Fintype.card D)) v).inc.symm
        ⟨((finProdFinEquiv.symm v.1).2, T.slot₀), Or.inl rfl⟩).val)
    (hsupply : cm.supply = List.ofFn fun i =>
      (((laneOrders canonicalOrders).refresh T.graph
          (2 ^ T.degrees.headD T.port - (1 + Fintype.card D)) v).order
        (RefreshNumbering.arcKey T.graph v
          (((laneOrders canonicalOrders).refresh T.graph
            (2 ^ T.degrees.headD T.port - (1 + Fintype.card D)) v).inc i))).val)
    (hpay : cm.payloadRegs.length = 2 ^ T.port * Nat.card D ∧
      ∀ (a : Fin (2 ^ T.port)) (d : Fin (Nat.card D)),
        regVal bound regs (cm.payloadRegs.getD (a.val * Nat.card D + d.val) 0) =
          (term.template (Equiv.symm (Numbering.nodes
            (RefreshNumbering.output L T.graph hn nl T.slots)) v).1).payload
            (a, (canonicalDirs D).symm d))
    (htieFields : cm.tieFields = List.ofFn fun q =>
      (((laneOrders canonicalOrders).refresh T.graph
          (2 ^ T.degrees.headD T.port - (1 + Fintype.card D)) v).order
        (RefreshNumbering.tieKey T.graph v
          (((laneOrders canonicalOrders).refresh T.graph
            (2 ^ T.degrees.headD T.port - (1 + Fintype.card D)) v).ties q))).val)
    (htieWidths : cm.tieWidthRegs.length =
        Nat.card (RefreshNumbering.TieEnd (finProdFinEquiv.symm v.1).2) ∧
      ∀ q : Fin (Nat.card (RefreshNumbering.TieEnd (finProdFinEquiv.symm v.1).2)),
        regVal bound regs (cm.tieWidthRegs.getD q.val 0) =
          (RefreshNumbering.plan L N).blockWidth
            (Equiv.symm (Numbering.nodes
              (RefreshNumbering.output L T.graph hn nl T.slots)) v).1
            (canonicalRefreshTies T.port (finProdFinEquiv.symm v.1).2 q).1) :
    cm.materialize (numberedCatalog label T) bound regs =
      RefreshNumbering.mapSpec L N T.graph hn nl T.slots v term
        ((laneOrders canonicalOrders).refresh T.graph
          (2 ^ T.degrees.headD T.port - (1 + Fintype.card D)) v) bank := by
  let O := (laneOrders canonicalOrders).refresh T.graph
    (2 ^ T.degrees.headD T.port - (1 + Fintype.card D)) v
  let here := Equiv.symm (Numbering.nodes (RefreshNumbering.output L T.graph hn nl T.slots)) v
  let portIdx := (finProdFinEquiv.symm v.1).2
  let z := dir here.1
  have hspec := RefreshNumbering.mapSpec_eq_refreshMapSpecOf L N T.graph hn nl T.slots v term O
    label hlabel bank
  rw [hspec]
  unfold CompactCopyMapSpec.materialize RefreshNumbering.refreshMapSpecOf
  have hkey : cm.portIdx :: cm.dirRegs.map (regs.getD · 0) =
      refreshCatalogKey T.port portIdx z := by
    rw [hport, hdirs]; rfl
  simp only [hkey, lookup_numberedCatalog_refresh, Option.getD_some, refreshCatalogEntry]
  have hheader : T.power = (term.template here.1).headerWidth := indexed.header_eq here.1
  have hanc : (term.template here.1).anchor = T.slot₀ := fg.anchor here.1
  have hbase : (term.template here.1).base = fun a => T.power * (z a).val := fg.base here.1
  have htable_heq : HEq (term.template here.1).table (T.table z) := fg.table_eq here.1
  obtain ⟨hcount, hwidthRow⟩ := refreshTable_count_widthRow_of_heq hbase.symm htable_heq.symm
  congr 1
  case e_anchor =>
    exact hanchor.trans (congrArg (fun x => (O.inc.symm x).val)
      (Subtype.ext (Prod.ext rfl hanc.symm)))
  case e_widths => exact congrArg List.ofFn (funext fun i => hwidthRow (O.inc i).val)
  case e_table => exact RefreshNumbering.refreshCatalog_heq _ _ _ hbase.symm htable_heq.symm _
  case e_checks =>
    unfold RefreshNumbering.refreshChecksOf
    congr 1
    simp only [List.flatMap_ofFn_prod, List.length_ofFn]
    refine List.ext_getElem (by rw [List.length_map, List.length_range, List.length_ofFn]; rfl)
      fun i hi _ => ?_
    rw [List.length_map, List.length_range] at hi
    let p : Fin (2 ^ T.port * Nat.card D) := ⟨i, hi⟩
    let ad := finProdFinEquiv.symm p
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, getD_ofFn _ _ hi]
    refine Prod.ext (hwidthRow (ad.1, (canonicalDirs D).symm ad.2)) ?_
    have hidx : ad.1.val * Nat.card D + ad.2.val = i := by
      simpa only [finProdFinEquiv_apply_val, Nat.mul_comm, Nat.add_comm] using
        congrArg Fin.val (finProdFinEquiv.apply_symm_apply p)
    have hcell := hpay.2 ad.1 ad.2; rw [hidx] at hcell; exact hcell
  case e_demand =>
    rw [hcopies]
    refine List.map_congr_left fun i _ => ?_
    unfold CompactCopyMapSpec.demandCopy RefreshNumbering.refreshDemandOf
    congr 1
    rw [htieFields, List.length_ofFn]
    refine List.ext_getElem (by rw [List.length_map, List.length_range, List.length_ofFn])
      fun q hq _ => ?_
    rw [List.length_map, List.length_range] at hq
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    rw [getD_ofFn _ _ hq, getD_ofFn (n := Nat.card _) _ _ hq, htieWidths.2 ⟨q, hq⟩,
      congrFun hbase (O.ties ⟨q, hq⟩).1]
    rfl

end BinaryLane

end Cslib.Circuits.Frontier.ShrinkPacking

end
