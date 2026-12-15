/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeLocalCompactQuantities
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryConeLocalityHaloSize

/-!
# Batch compact register emission, encoding bounds, and identity leaf compiler

This module provides:

1. `Recipe.emitFinRegs`: flat batch register emission with one-line prefix, length, boundedness,
   and soundness lemmas.
2. `Recipe.CompactOp.Bounded` and `Recipe.length_eCompactOp_le`: uniform polynomial encoding-length
   bounds on every `CompactOp` constructor.
3. `CompactReg.Bounded` preservation for all quantity and departure emitters of
   `NativeLocalCompactQuantities` (`compileQuantities_bounded`, `appendDepartureWidths_bounded`).
4. `BinaryLane.compileIdentityLeaf`: the 1-register identity leaf compiler and its soundness.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking

open SixPartyLayout Geometry PortRefresh RotationMap
open Turing Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

namespace Recipe

/-! ### Batch register emission (`emitFinRegs`) -/

/-- Append `m` register instructions `f 0, …, f (m - 1)` to `prog`, returning the index map
`i ↦ prog.length + i.val` and the extended program. -/
def emitFinRegs {m : ℕ} (f : Fin m → CompactReg) (prog : List CompactReg) :
    (Fin m → ℕ) × List CompactReg :=
  (fun i => prog.length + i.val, prog ++ List.ofFn f)

theorem emitFinRegs_prefix {m : ℕ} (f : Fin m → CompactReg) (prog : List CompactReg) :
    prog <+: (emitFinRegs f prog).2 :=
  List.prefix_append prog _

theorem emitFinRegs_length {m : ℕ} (f : Fin m → CompactReg) (prog : List CompactReg) :
    (emitFinRegs f prog).2.length = prog.length + m := by
  simp [emitFinRegs]

theorem emitFinRegs_lt {m : ℕ} (f : Fin m → CompactReg) (prog : List CompactReg) (i : Fin m) :
    (emitFinRegs f prog).1 i < (emitFinRegs f prog).2.length := by
  simp [emitFinRegs, i.isLt]

/-- Work backwards from a bound on the final program. Each batch supplies both a length
bound for the preceding program and bounds on all the indices it allocated. -/
theorem emitFinRegs_le_of_length_le {m M : ℕ} {f : Fin m → CompactReg} {prog : List CompactReg}
    (h : (emitFinRegs f prog).2.length ≤ M) :
    prog.length ≤ M ∧ ∀ i, (emitFinRegs f prog).1 i ≤ M :=
  ⟨(emitFinRegs_prefix ..).length_le.trans h, fun i => (emitFinRegs_lt _ _ i).le.trans h⟩

theorem emitFinRegs_bounded {m M L B : ℕ} (f : Fin m → CompactReg) (prog : List CompactReg)
    (hp : ∀ g ∈ prog, g.Bounded M L B) (hf : ∀ i, (f i).Bounded M L B) :
    ∀ g ∈ (emitFinRegs f prog).2, g.Bounded M L B := by
  intro g hg
  rcases List.mem_append.mp hg with h | h
  · exact hp g h
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp h
    exact hf i

/-- Read a single instruction of a batch. Only its own evaluation and bound are needed. -/
theorem getD_runCompactRegs_emitFinRegs_at {m bound : ℕ} {input : List Bool}
    {prog : List CompactReg} (f : Fin m → CompactReg) (i : Fin m) {val : ℕ}
    (hval : ∀ rs : List ℕ,
      (∀ k < prog.length, rs.getD k 0 = (runCompactRegs bound input prog).getD k 0) →
      (f i).evalRaw input rs = val)
    (hle : val ≤ bound) :
    (runCompactRegs bound input (emitFinRegs f prog).2).getD ((emitFinRegs f prog).1 i) 0 =
      val := by
  have hlt : prog.length + i.val < (prog ++ List.ofFn f).length := by simp [i.isLt]
  change (runCompactRegs bound input (prog ++ List.ofFn f)).getD (prog.length + i.val) 0 = val
  rw [getD_runCompactRegs bound input _ hlt]
  have hget : (prog ++ List.ofFn f)[prog.length + i.val]'hlt = f i := by
    rw [List.getElem_append_right (Nat.le_add_right prog.length i.val)]
    simp
  rw [hget]
  have hpref : prog <+: (prog ++ List.ofFn f).take (prog.length + i.val) := by
    refine ⟨(List.ofFn f).take i.val, ?_⟩
    simp [List.take_append]
  have heq : (f i).evalRaw input
      (runCompactRegs bound input ((prog ++ List.ofFn f).take (prog.length + i.val))) = val :=
    hval _ fun k hk => getD_runCompactRegs_of_prefix hpref hk
  rw [heq, min_eq_right hle]

theorem getD_runCompactRegs_emitFinRegs {m bound : ℕ} {input : List Bool}
    {prog : List CompactReg} (f : Fin m → CompactReg) (val : Fin m → ℕ)
    (hval : ∀ (i : Fin m) (rs : List ℕ),
      (∀ k < prog.length, rs.getD k 0 = (runCompactRegs bound input prog).getD k 0) →
      (f i).evalRaw input rs = val i)
    (hle : ∀ i, val i ≤ bound) (i : Fin m) :
    (runCompactRegs bound input (emitFinRegs f prog).2).getD ((emitFinRegs f prog).1 i) 0 =
      val i :=
  getD_runCompactRegs_emitFinRegs_at f i (hval i) (hle i)

/-- Summing preceding width registers computes each field's offset.
A bound on the entire payload suffices for every prefix. -/
theorem getD_runCompactRegs_offsets {n bound : ℕ} {input : List Bool} {prog : List CompactReg}
    (reg width : Fin n → ℕ)
    (hw : ∀ i, reg i < prog.length ∧ (runCompactRegs bound input prog).getD (reg i) 0 = width i)
    (hsum : ∑ i, width i ≤ bound) :
    let result := emitFinRegs (fun i : Fin n =>
      .sum (List.ofFn fun j : Fin i.val => reg (Fin.castLE i.isLt.le j))) prog
    ∀ i, (runCompactRegs bound input result.2).getD (result.1 i) 0 =
      Packing.offset width id i := by
  refine getD_runCompactRegs_emitFinRegs _ _ ?_ fun i =>
    ((Nat.le_add_right ..).trans (Packing.offset_add_le_sum _ id i)).trans hsum
  intro i rs hrs
  simp only [CompactReg.evalRaw, List.map_ofFn, List.sum_ofFn, Function.comp_apply]
  rw [Packing.offset_id_eq_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h := hw (Fin.castLE i.isLt.le j)
  exact (hrs _ h.1).trans h.2

/-- `emitReg` preserves `CompactReg.Bounded`. -/
theorem emitReg_bounded {M L B : ℕ} {prog : List CompactReg} {g : CompactReg}
    (hp : ∀ r ∈ prog, r.Bounded M L B) (hg : g.Bounded M L B) :
    ∀ r ∈ (emitReg prog g).2, r.Bounded M L B := by
  intro r hr
  rcases List.mem_append.mp hr with h | h
  · exact hp r h
  · rcases List.mem_singleton.mp h with rfl
    exact hg

theorem emitBalancedOffset_bounded {M L B : ℕ} {prog : List CompactReg} {r parts idx : ℕ}
    (hp : ∀ g ∈ prog, g.Bounded M L B) (hr : r ≤ M) (hparts : parts ≤ M)
    (hidx : idx ≤ M) (hidxL : idx ≤ L) (hprogM : prog.length + idx ≤ M) :
    ∀ g ∈ (emitBalancedOffset prog r parts idx).2, g.Bounded M L B := by
  unfold emitBalancedOffset
  refine emitReg_bounded ?_ ?_
  · intro g hg
    rcases List.mem_append.mp hg with h | h
    · exact hp g h
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp h
      have hjlt : j < idx := List.mem_range.mp hj
      exact ⟨hr, hparts, hjlt.le.trans hidx⟩
  · refine ⟨by simp [hidxL], ?_⟩
    intro x hx
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
    have hjlt : j < idx := List.mem_range.mp hj
    omega

/-! ### Uniform `CompactOp.Bounded` and encoding-length bounds -/

/-- Every structural natural in a `CompactPiece` is at most `M` and its field list has length
at most `L`. -/
def CompactPiece.Bounded (M L : ℕ) : CompactPiece → Prop
  | .hid s w => s ≤ M ∧ w ≤ M
  | .recv s w => s ≤ M ∧ w ≤ M
  | .zero w => w ≤ M
  | .slice fs s w => fs.length ≤ L ∧ (∀ f ∈ fs, f ≤ M) ∧ s ≤ M ∧ w ≤ M

/-- Every natural in a `CompactMapSpec` is at most `M` and every list has length at most `L`. -/
def CompactMapSpec.Bounded (M L : ℕ) (m : CompactMapSpec) : Prop :=
  m.partyIdx ≤ M ∧ m.copiesReg ≤ M ∧ m.dirRegs.length ≤ L ∧ (∀ r ∈ m.dirRegs, r ≤ M) ∧
    m.anchor ≤ M ∧ m.supply.length ≤ L ∧ (∀ s ∈ m.supply, s ≤ M) ∧
    m.checkRegs.length ≤ L ∧ (∀ c ∈ m.checkRegs, c ≤ M) ∧ m.demand ≤ M

/-- Every natural in a `CompactStageSpec` is at most `M` and every list has length at most `L`. -/
def CompactStageSpec.Bounded (M L : ℕ) (s : CompactStageSpec) : Prop :=
  s.hiddenReg ≤ M ∧
    s.fieldSpecs.length ≤ L ∧
    (∀ ps ∈ s.fieldSpecs, ps.length ≤ L ∧ ∀ p ∈ ps, p.Bounded M L) ∧
    s.maps.length ≤ L ∧ (∀ m ∈ s.maps, m.Bounded M L) ∧
    s.oldOut.length ≤ L ∧
    (∀ ps ∈ s.oldOut, ps.length ≤ L ∧ ∀ p ∈ ps, p.Bounded M L)

/-- Every natural in a `CompactCopyMapSpec` is at most `M` and every list has length at most `L`. -/
def CompactCopyMapSpec.Bounded (M L : ℕ) (m : CompactCopyMapSpec) : Prop :=
  m.portIdx ≤ M ∧ m.copiesReg ≤ M ∧ m.dirRegs.length ≤ L ∧ (∀ r ∈ m.dirRegs, r ≤ M) ∧
    m.anchor ≤ M ∧ m.supply.length ≤ L ∧ (∀ s ∈ m.supply, s ≤ M) ∧
    m.payloadRegs.length ≤ L ∧ (∀ r ∈ m.payloadRegs, r ≤ M) ∧
    m.tieFields.length ≤ L ∧ (∀ f ∈ m.tieFields, f ≤ M) ∧
    m.tieWidthRegs.length ≤ L ∧ (∀ r ∈ m.tieWidthRegs, r ≤ M)

/-- Every natural in a `CompactCopyStageSpec` is at most `M` and every list has length at most
`L`. -/
def CompactCopyStageSpec.Bounded (M L : ℕ) (s : CompactCopyStageSpec) : Prop :=
  s.hiddenReg ≤ M ∧
    s.fieldSpecs.length ≤ L ∧
    (∀ ps ∈ s.fieldSpecs, ps.length ≤ L ∧ ∀ p ∈ ps, p.Bounded M L) ∧
    s.maps.length ≤ L ∧ (∀ m ∈ s.maps, m.Bounded M L) ∧
    s.oldOut.length ≤ L ∧
    (∀ ps ∈ s.oldOut, ps.length ≤ L ∧ ∀ p ∈ ps, p.Bounded M L)

/-- Every natural in a `LocalRecipe.Route` is at most `M` and every list has length at most `L`. -/
def RouteBounded (M L : ℕ) (r : LocalRecipe.Route) : Prop :=
  r.fields.length ≤ L ∧
    (∀ x ∈ r.fields, match x with
      | .inl i => i ≤ M
      | .inr (a, b) => a ≤ M ∧ b ≤ M) ∧
    r.old.length ≤ L ∧
    (∀ p ∈ r.old, p.1 ≤ M ∧ p.2 ≤ M)

/-- Every natural in a `CompactOp` is at most `M` and every list has length at most `L`. -/
def CompactOp.Bounded (M L : ℕ) : CompactOp → Prop
  | .shrink s => s.Bounded M L
  | .refresh s => s.Bounded M L
  | .identity f w => f ≤ M ∧ w ≤ M
  | .rekey r => r.length ≤ L ∧ ∀ o ∈ r, ∀ x, o = some x → x ≤ M
  | .append low r => low ≤ M ∧ RouteBounded M L r

theorem CompactPiece.Bounded.mono {M M' L L' : ℕ} {p : CompactPiece}
    (hp : p.Bounded M L) (hM : M ≤ M') (hL : L ≤ L') : p.Bounded M' L' := by
  cases p with
  | hid s w => exact ⟨hp.1.trans hM, hp.2.trans hM⟩
  | recv s w => exact ⟨hp.1.trans hM, hp.2.trans hM⟩
  | zero w => exact hp.trans hM
  | slice fs s w =>
    exact ⟨hp.1.trans hL, fun f hf => (hp.2.1 f hf).trans hM, hp.2.2.1.trans hM, hp.2.2.2.trans hM⟩

theorem CompactMapSpec.Bounded.mono {M M' L L' : ℕ} {m : CompactMapSpec}
    (hm : m.Bounded M L) (hM : M ≤ M') (hL : L ≤ L') : m.Bounded M' L' :=
  ⟨hm.1.trans hM, hm.2.1.trans hM, hm.2.2.1.trans hL, fun r hr => (hm.2.2.2.1 r hr).trans hM,
    hm.2.2.2.2.1.trans hM, hm.2.2.2.2.2.1.trans hL,
    fun s hs => (hm.2.2.2.2.2.2.1 s hs).trans hM, hm.2.2.2.2.2.2.2.1.trans hL,
    fun c hc => (hm.2.2.2.2.2.2.2.2.1 c hc).trans hM, hm.2.2.2.2.2.2.2.2.2.trans hM⟩

theorem CompactStageSpec.Bounded.mono {M M' L L' : ℕ} {s : CompactStageSpec}
    (hs : s.Bounded M L) (hM : M ≤ M') (hL : L ≤ L') : s.Bounded M' L' :=
  ⟨hs.1.trans hM, hs.2.1.trans hL,
    fun ps hps => ⟨(hs.2.2.1 ps hps).1.trans hL, fun p hp => ((hs.2.2.1 ps hps).2 p hp).mono hM hL⟩,
    hs.2.2.2.1.trans hL, fun m hm => (hs.2.2.2.2.1 m hm).mono hM hL,
    hs.2.2.2.2.2.1.trans hL,
    fun ps hps => ⟨(hs.2.2.2.2.2.2 ps hps).1.trans hL,
      fun p hp => ((hs.2.2.2.2.2.2 ps hps).2 p hp).mono hM hL⟩⟩

theorem CompactCopyMapSpec.Bounded.mono {M M' L L' : ℕ} {m : CompactCopyMapSpec}
    (hm : m.Bounded M L) (hM : M ≤ M') (hL : L ≤ L') : m.Bounded M' L' :=
  ⟨hm.1.trans hM, hm.2.1.trans hM, hm.2.2.1.trans hL, fun r hr => (hm.2.2.2.1 r hr).trans hM,
    hm.2.2.2.2.1.trans hM, hm.2.2.2.2.2.1.trans hL,
    fun s hs => (hm.2.2.2.2.2.2.1 s hs).trans hM, hm.2.2.2.2.2.2.2.1.trans hL,
    fun r hr => (hm.2.2.2.2.2.2.2.2.1 r hr).trans hM, hm.2.2.2.2.2.2.2.2.2.1.trans hL,
    fun f hf => (hm.2.2.2.2.2.2.2.2.2.2.1 f hf).trans hM, hm.2.2.2.2.2.2.2.2.2.2.2.1.trans hL,
    fun r hr => (hm.2.2.2.2.2.2.2.2.2.2.2.2 r hr).trans hM⟩

theorem CompactCopyStageSpec.Bounded.mono {M M' L L' : ℕ} {s : CompactCopyStageSpec}
    (hs : s.Bounded M L) (hM : M ≤ M') (hL : L ≤ L') : s.Bounded M' L' :=
  ⟨hs.1.trans hM, hs.2.1.trans hL,
    fun ps hps => ⟨(hs.2.2.1 ps hps).1.trans hL, fun p hp => ((hs.2.2.1 ps hps).2 p hp).mono hM hL⟩,
    hs.2.2.2.1.trans hL, fun m hm => (hs.2.2.2.2.1 m hm).mono hM hL,
    hs.2.2.2.2.2.1.trans hL,
    fun ps hps => ⟨(hs.2.2.2.2.2.2 ps hps).1.trans hL,
      fun p hp => ((hs.2.2.2.2.2.2 ps hps).2 p hp).mono hM hL⟩⟩

theorem RouteBounded.mono {M M' L L' : ℕ} {r : LocalRecipe.Route}
    (hr : RouteBounded M L r) (hM : M ≤ M') (hL : L ≤ L') : RouteBounded M' L' r :=
  ⟨hr.1.trans hL, fun x hx => by
      have h := hr.2.1 x hx
      cases x with
      | inl i => exact h.trans hM
      | inr p => exact ⟨h.1.trans hM, h.2.trans hM⟩,
    hr.2.2.1.trans hL, fun p hp => ⟨(hr.2.2.2 p hp).1.trans hM, (hr.2.2.2 p hp).2.trans hM⟩⟩

theorem CompactOp.Bounded.mono {M M' L L' : ℕ} {op : CompactOp}
    (hop : op.Bounded M L) (hM : M ≤ M') (hL : L ≤ L') : op.Bounded M' L' := by
  cases op with
  | shrink s => exact CompactStageSpec.Bounded.mono hop hM hL
  | refresh s => exact CompactCopyStageSpec.Bounded.mono hop hM hL
  | identity f w => exact ⟨hop.1.trans hM, hop.2.trans hM⟩
  | rekey r => exact ⟨hop.1.trans hL, fun o ho x hx => (hop.2 o ho x hx).trans hM⟩
  | append low r => exact ⟨hop.1.trans hM, RouteBounded.mono hop.2 hM hL⟩

private theorem length_encList_encUnary_le {M L : ℕ} {l : List ℕ}
    (hl : l.length ≤ L) (hm : ∀ x ∈ l, x ≤ M) :
    (encList encUnary l).length ≤ L * (2 * M + 1) :=
  (length_encList_le_mul encUnary l (b := M) (by simpa [encUnary_apply] using hm)).trans
    (Nat.mul_le_mul_right _ hl)

theorem length_eCompactPiece_le {M L : ℕ} {p : CompactPiece} (hp : p.Bounded M L) :
    (eCompactPiece p).length ≤ 2 * (L * (2 * M + 1)) + 4 * M + 10 := by
  cases p <;>
    simp only [CompactPiece.Bounded, eCompactPiece_apply, eCompactPiece_toSum, encSum,
      Function.Embedding.coeFn_mk, Sum.elim_inl, Sum.elim_inr, List.length_cons,
      length_encProd, encUnary_apply, List.length_replicate] at hp ⊢
  case' slice => have := length_encList_encUnary_le hp.1 hp.2.1
  all_goals omega

theorem length_eCompactMapSpec_le {M L : ℕ} {m : CompactMapSpec} (hm : m.Bounded M L) :
    (eCompactMapSpec m).length ≤ 100 * (L + 1) * (M + 1) := by
  rcases hm with ⟨hp, hc, hdL, hdM, ha, hsL, hsM, hckL, hckM, hdem⟩
  have h1 := length_encList_encUnary_le hdL hdM
  have h2 := length_encList_encUnary_le hsL hsM
  have h3 := length_encList_encUnary_le hckL hckM
  simp only [eCompactMapSpec_apply, length_encProd, encUnary_apply, List.length_replicate]
  nlinarith

theorem length_eCompactCopyMapSpec_le {M L : ℕ} {m : CompactCopyMapSpec} (hm : m.Bounded M L) :
    (eCompactCopyMapSpec m).length ≤ 100 * (L + 1) * (M + 1) := by
  rcases hm with ⟨hp, hc, hdL, hdM, ha, hsL, hsM, hpayL, hpayM, htfL, htfM, htwL, htwM⟩
  have h1 := length_encList_encUnary_le hdL hdM
  have h2 := length_encList_encUnary_le hsL hsM
  have h3 := length_encList_encUnary_le hpayL hpayM
  have h4 := length_encList_encUnary_le htfL htfM
  have h5 := length_encList_encUnary_le htwL htwM
  simp only [eCompactCopyMapSpec_apply, length_encProd, encUnary_apply, List.length_replicate]
  nlinarith

private theorem length_encList_pieces_le {M L : ℕ} {pss : List (List CompactPiece)}
    (hL : pss.length ≤ L) (hmem : ∀ ps ∈ pss, ps.length ≤ L ∧ ∀ p ∈ ps, p.Bounded M L) :
    (encList (encList eCompactPiece) pss).length ≤
      100 * (L + 1) ^ 3 * (M + 1) := by
  have hpiece_le : 2 * (L * (2 * M + 1)) + 4 * M + 10 ≤ 10 * (L + 1) * (M + 1) := by nlinarith
  have hinner : ∀ ps ∈ pss, (encList eCompactPiece ps).length ≤ 30 * (L + 1) ^ 2 * (M + 1) := by
    intro ps hps
    have h1 := (length_encList_le_mul eCompactPiece ps (b := 10 * (L + 1) * (M + 1))
      fun p hp => (length_eCompactPiece_le ((hmem ps hps).2 p hp)).trans hpiece_le).trans
      (Nat.mul_le_mul_right _ (hmem ps hps).1)
    have h2 : L * (2 * (10 * (L + 1) * (M + 1)) + 1) ≤ 30 * (L + 1) ^ 2 * (M + 1) := by
      calc L * (2 * (10 * (L + 1) * (M + 1)) + 1)
          ≤ (L + 1) * (30 * (L + 1) * (M + 1)) := by
            refine Nat.mul_le_mul (Nat.le_succ L) ?_
            nlinarith
        _ = 30 * (L + 1) ^ 2 * (M + 1) := by ring
    exact h1.trans h2
  have houter := (length_encList_le_mul (encList eCompactPiece) pss hinner).trans
    (Nat.mul_le_mul_right _ hL)
  refine houter.trans ?_
  calc L * (2 * (30 * (L + 1) ^ 2 * (M + 1)) + 1)
      ≤ (L + 1) * (100 * (L + 1) ^ 2 * (M + 1)) := by
        refine Nat.mul_le_mul (Nat.le_succ L) ?_
        have hsq : 1 ≤ (L + 1) ^ 2 * (M + 1) :=
          Nat.mul_pos (pow_pos (Nat.succ_pos L) 2) (Nat.succ_pos M)
        nlinarith
    _ = 100 * (L + 1) ^ 3 * (M + 1) := by ring

/-- Uniform polynomial upper bound on `(eCompactOp op).length` for any `(M, L)`-bounded
`CompactOp`. -/
def compactOpEncBound (M L : ℕ) : ℕ :=
  2000 * (L + 1) ^ 3 * (M + 1)

theorem length_eCompactOp_le {M L : ℕ} {op : CompactOp} (hop : op.Bounded M L) :
    (eCompactOp op).length ≤ compactOpEncBound M L := by
  unfold compactOpEncBound
  have h1 : 1 ≤ (L + 1) ^ 3 * (M + 1) :=
    Nat.mul_pos (pow_pos (Nat.succ_pos L) 3) (Nat.succ_pos M)
  have hM1 : M + 1 ≤ (L + 1) ^ 3 * (M + 1) :=
    Nat.le_mul_of_pos_left _ (pow_pos (Nat.succ_pos L) 3)
  have listBound {n b : ℕ} (k : ℕ) (hn : n ≤ L * (2 * b + 1))
      (hb : 2 * b + 1 ≤ k * (L + 1) * (M + 1)) :
      n ≤ k * (L + 1) ^ 3 * (M + 1) := by
    have hl : L ≤ (L + 1) ^ 2 := by nlinarith
    exact hn.trans ((Nat.mul_le_mul hl hb).trans_eq (by ring))
  cases op with
  | shrink s =>
    rcases hop with ⟨hhid, hfL, hfm, hmL, hmm, hoL, hom⟩
    have hf := length_encList_pieces_le hfL hfm
    have ho := length_encList_pieces_le hoL hom
    have hmaps_raw := (length_encList_le_mul eCompactMapSpec s.maps
      (fun m hm => length_eCompactMapSpec_le (hmm m hm))).trans (Nat.mul_le_mul_right _ hmL)
    have hmaps := listBound 300 hmaps_raw (by nlinarith)
    simp only [eCompactOp_apply, eCompactOp_toSum, encSum, Function.Embedding.coeFn_mk,
      Sum.elim_inl, List.length_cons, eCompactStageSpec_apply, length_encProd, encUnary_apply,
      List.length_replicate]
    nlinarith
  | refresh s =>
    rcases hop with ⟨hhid, hfL, hfm, hmL, hmm, hoL, hom⟩
    have hf := length_encList_pieces_le hfL hfm
    have ho := length_encList_pieces_le hoL hom
    have hmaps_raw := (length_encList_le_mul eCompactCopyMapSpec s.maps
      (fun m hm => length_eCompactCopyMapSpec_le (hmm m hm))).trans (Nat.mul_le_mul_right _ hmL)
    have hmaps := listBound 300 hmaps_raw (by nlinarith)
    simp only [eCompactOp_apply, eCompactOp_toSum, encSum, Function.Embedding.coeFn_mk,
      Sum.elim_inl, Sum.elim_inr, List.length_cons, eCompactCopyStageSpec_apply, length_encProd,
      encUnary_apply, List.length_replicate]
    nlinarith
  | identity f w =>
    rcases hop with ⟨hf, hw⟩
    simp only [eCompactOp_apply, eCompactOp_toSum, encSum, Function.Embedding.coeFn_mk,
      Sum.elim_inl, Sum.elim_inr, List.length_cons, length_encProd, encUnary_apply,
      List.length_replicate]
    nlinarith
  | rekey r =>
    rcases hop with ⟨hrL, hrm⟩
    have hr := (length_encList_le_mul (encOption encUnary) r (b := M + 1) fun o ho => by
      cases o with
      | none => simp [encOption]
      | some x =>
        have hx := hrm (some x) ho x rfl
        simp only [encOption, Function.Embedding.coeFn_mk, Option.elim_some, List.length_cons,
          encUnary_apply, List.length_replicate]
        omega).trans (Nat.mul_le_mul_right _ hrL)
    have hr' := listBound 3 hr (by nlinarith)
    simp only [eCompactOp_apply, eCompactOp_toSum, encSum, Function.Embedding.coeFn_mk,
      Sum.elim_inl, Sum.elim_inr, List.length_cons]
    nlinarith
  | append low r =>
    rcases hop with ⟨hlow, hfL, hfm, hoL, hom⟩
    have hf := (length_encList_le_mul (encSum encUnary (encProd encUnary encUnary)) r.fields
      (b := 3 * M + 2) fun x hx => by
        have h := hfm x hx
        cases x with
        | inl i =>
          simp only [encSum, Function.Embedding.coeFn_mk, Sum.elim_inl, List.length_cons,
            encUnary_apply, List.length_replicate]
          omega
        | inr p =>
          simp only [encSum, Function.Embedding.coeFn_mk, Sum.elim_inr, List.length_cons,
            length_encProd, encUnary_apply, List.length_replicate]
          omega).trans (Nat.mul_le_mul_right _ hfL)
    have ho := (length_encList_le_mul (encProd encUnary encUnary) r.old
      (b := 3 * M + 1) fun p hp => by
        have h := hom p hp
        simp only [length_encProd, encUnary_apply, List.length_replicate]
        omega).trans (Nat.mul_le_mul_right _ hoL)
    have hf' := listBound 10 hf (by nlinarith)
    have ho' := listBound 10 ho (by nlinarith)
    have hroute : (eRoute r).length ≤ 30 * (L + 1) ^ 3 * (M + 1) + 1 := by
      rw [eRoute_apply, length_encProd]
      dsimp only [LocalRecipe.Route.tuple]
      nlinarith
    simp only [eCompactOp_apply, eCompactOp_toSum, encSum, Function.Embedding.coeFn_mk,
      Sum.elim_inr, List.length_cons, length_encProd, encUnary_apply, List.length_replicate]
    nlinarith

end Recipe

/-! ### `CompactReg.Bounded` for quantity and departure emitters -/

namespace BinaryLane

open Recipe NativeOwnerSchedule PlacementTable.NativeBlock BlockTables

/-- Uniform upper bound on `keptCount (2 ^ j) out first e` over all layouts and supplies. -/
def maxKeptCount (j out : ℕ) : ℕ :=
  Finset.univ.sup fun p : Bool × Supply => keptCount (2 ^ j) out p.1 p.2

theorem keptCount_le_maxKeptCount (j out : ℕ) (first : Bool) (e : Supply) :
    keptCount (2 ^ j) out first e ≤ maxKeptCount j out :=
  Finset.le_sup (f := fun p : Bool × Supply => keptCount (2 ^ j) out p.1 p.2)
    (Finset.mem_univ (first, e))

/-- Uniform upper bound on `maxKeptCount j (2 ^ js.headD port)` over a degree list. -/
def maxStageKept (port : ℕ) : List ℕ → ℕ
  | [] => 0
  | j :: js => max (maxKeptCount j (2 ^ js.headD port)) (maxStageKept port js)

theorem emitMotifDemand_bounded {n j r out : ℕ}
    {A : Level n (2 ^ j) (shrinkBits j r)} {B : Level (n * 2 ^ tagBits (2 ^ j)) out r}
    (step : ShrinkVertexStep A B) (res power : ℕ) (m : step.geometry.Motif)
    (inReg : Arc n (2 ^ j) (shrinkBits j r) → ℕ) (prog : List CompactReg) {M L B_bits : ℕ}
    (hp : ∀ g ∈ prog, g.Bounded M L B_bits)
    (hin : ∀ a, inReg a ≤ M)
    (hL : max (quarter (2 ^ j)) 2 ≤ L)
    (hM : max (prog.length + 5) (max (3 * quarter (2 ^ j)) (res * power)) ≤ M) :
    ∀ g ∈ (step.emitMotifDemand res power m inReg prog).prog, g.Bounded M L B_bits := by
  unfold ShrinkVertexStep.emitMotifDemand
  dsimp only
  refine emitReg_bounded (emitReg_bounded (emitReg_bounded hp ?_) ?_) ?_
  · refine ⟨by simp; omega, fun x hx => ?_⟩
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    exact hin _
  · exact ⟨by simp [emitReg]; omega, by omega,
      (((ShrinkVertexStep.relativeBundleOrder step.geometry).motifOrder.symm m).2.isLt.le).trans
        (by omega)⟩
  · refine ⟨by simp; omega, fun x hx => ?_, by rw [Nat.mul_comm]; omega⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · simp [emitReg]; omega
    · exact hin _

theorem emitArcWidth_bounded {n j r out : ℕ}
    {A : Level n (2 ^ j) (shrinkBits j r)} {B : Level (n * 2 ^ tagBits (2 ^ j)) out r}
    (step : ShrinkVertexStep A B) (res power : ℕ)
    (arc : Arc (n * 2 ^ tagBits (2 ^ j)) out r)
    (inReg : Arc n (2 ^ j) (shrinkBits j r) → ℕ)
    (payReg : step.geometry.Motif → Supply → ℕ)
    (prog : List CompactReg) {M L B_bits : ℕ}
    (hp : ∀ g ∈ prog, g.Bounded M L B_bits)
    (hin : ∀ a, inReg a ≤ M) (hpay : ∀ m e, payReg m e ≤ M)
    (hL : max (quarter (2 ^ j)) 2 ≤ L)
    (hM : max (prog.length + 7)
      (max (3 * quarter (2 ^ j)) (max (res * power)
        (max power (maxKeptCount j out)))) ≤ M) :
    ∀ g ∈ (step.emitArcWidth res power arc inReg payReg prog).2, g.Bounded M L B_bits := by
  unfold ShrinkVertexStep.emitArcWidth
  cases step.outputNumbering.edges.symm arc with
  | inr _ => exact emitReg_bounded hp (Nat.zero_le _)
  | inl p =>
    rcases p with ⟨e, m, idx⟩
    dsimp only
    have hd_len := step.emitMotifDemand_length res power m inReg prog
    have hd_bd : ∀ g ∈ (step.emitMotifDemand res power m inReg prog).prog,
        g.Bounded M L B_bits :=
      emitMotifDemand_bounded step res power m inReg prog hp hin hL (by omega)
    have hcop_lt : (step.emitMotifDemand res power m inReg prog).copiesReg = prog.length + 2 := by
      simp [ShrinkVertexStep.emitMotifDemand, emitReg]
    have hkept : keptCount (2 ^ j) out step.layout e ≤ maxKeptCount j out :=
      keptCount_le_maxKeptCount j out step.layout e
    refine emitReg_bounded (emitReg_bounded hd_bd ?_) ?_
    · exact ⟨by omega, by omega, hpay m e⟩
    · refine ⟨by simp [emitReg]; omega, by omega, ?_⟩
      exact (idx.isLt.le).trans (hkept.trans (by omega))

theorem emitRegionCopies_bounded {n p r : ℕ} (L_lvl : Level n (2 ^ p) (p + r))
    (res power : ℕ) (y : Fin n × BitString r)
    (midReg : Arc n (2 ^ p) (p + r) → ℕ) (prog : List CompactReg) {M L B_bits : ℕ}
    (hp : ∀ g ∈ prog, g.Bounded M L B_bits) (hmid : ∀ a, midReg a ≤ M)
    (hL : (tieEnum p).length ≤ L) (hM : res * power ≤ M) :
    ∀ g ∈ (RefreshNumbering.emitRegionCopies L_lvl res power y midReg prog).2,
      g.Bounded M L B_bits := by
  unfold RefreshNumbering.emitRegionCopies
  refine emitReg_bounded hp ⟨by simp [hL], ?_, by rw [Nat.mul_comm]; exact hM⟩
  intro x hx
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
  exact hmid _

theorem emitRestoredArcWidth_bounded {D : Type} [Fintype D] {n p r d₀ pad : ℕ}
    (L_lvl : Level n (2 ^ p) (p + r)) (ports : RotationMap (Fin (2 ^ p)) D)
    (hn : 2 ≤ 2 ^ p) (nl : ∀ v i, ports.neighbor v i ≠ v) (slots : Slot D pad ≃ Fin d₀)
    (res power : ℕ) (arc : Arc (n * 2 ^ p) d₀ r)
    (midReg : Arc n (2 ^ p) (p + r) → ℕ)
    (refWordReg : (Fin n × BitString r) → Fin (2 ^ p) → D → ℕ)
    (prog : List CompactReg) {M L B_bits : ℕ}
    (hp : ∀ g ∈ prog, g.Bounded M L B_bits)
    (hmid : ∀ a, midReg a ≤ M) (href : ∀ y k d, refWordReg y k d ≤ M)
    (hL : max (2 ^ p) (tieEnum p).length ≤ L)
    (hM : max (prog.length + 2) (max (res * power) power) ≤ M) :
    ∀ g ∈ (RefreshNumbering.emitRestoredArcWidth L_lvl ports hn nl slots res power arc
      midReg refWordReg prog).2, g.Bounded M L B_bits := by
  unfold RefreshNumbering.emitRestoredArcWidth
  cases (RefreshNumbering.output L_lvl ports hn nl slots).edges.symm arc with
  | mk vp s =>
    rcases vp with ⟨y, portIdx⟩
    rcases s with ⟨⟩ | dir | pad
    · refine emitReg_bounded hp ⟨by simp; omega, fun x hx => ?_⟩
      obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hx
      exact hmid _
    · dsimp only
      have h1 := emitRegionCopies_bounded L_lvl res power y midReg prog hp hmid (by omega)
        (by omega)
      refine emitReg_bounded h1 ⟨?_, by omega, href y portIdx dir⟩
      simp [RefreshNumbering.emitRegionCopies, emitReg]; omega
    · exact emitReg_bounded hp (Nat.zero_le _)

section QtyBounded

variable {K D : Type} [Field K] [Fintype D] [DecidableEq D] (T : BlockTables K D)

/-- Uniform constant bounding non-register structural naturals in `CompactReg` instructions emitted
by `compileQuantities` and `appendDepartureWidths`. -/
def qtyConstBound : ℕ :=
  max (3 * maxStageDeg T.port T.degrees)
    (max (T.grid.resolution * T.grid.power + T.grid.power)
      (max (T.resolution * T.power + T.power)
        (max (maxStageKept T.port T.degrees)
          (2 * maxStageDeg T.port T.degrees + T.degree + 8))))

/-- Uniform constant bounding list lengths (other than `.word` positions) in `CompactReg`
instructions emitted by `compileQuantities` and `appendDepartureWidths`. -/
def qtyListBound : ℕ :=
  max (maxStageDeg T.port T.degrees) (max (tieEnum T.port).length (max (2 ^ T.port) 2))

omit [Field K] in
theorem emitShrinkHistoryWidth_bounded {S : ShrinkGrid K} {port suffix : ℕ} :
    ∀ {js : List ℕ} {n : ℕ}
      {A : Level n (2 ^ js.headD port) (laneBits port suffix js)}
      {C : Level (beforeRefresh js n) (2 ^ port) (port + suffix)}
      (hist : ShrinkVertexHistory port suffix js A C)
      (s a : ℕ) (wReg : ℕ → ℕ → ℕ)
      (rowReg : Fin (guessRows port suffix js n) → Fin 8 → ℕ)
      (prog : List CompactReg) {M L B_bits : ℕ}
      (_ : ∀ g ∈ prog, g.Bounded M L B_bits)
      (_ : ∀ s' a', wReg s' a' ≤ M) (_ : ∀ i c, rowReg i c ≤ M)
      (_ : max (maxStageDeg port js) 2 ≤ L)
      (_ : max (prog.length + 7)
        (max (3 * maxStageDeg port js) (max (S.resolution * S.power)
          (max S.power (maxStageKept port js)))) ≤ M),
      ∀ g ∈ (emitShrinkHistoryWidth hist S.resolution S.power s a wReg rowReg prog).2,
        g.Bounded M L B_bits
  | [], _, _, _, .nil _, _, _, _, _, prog, _, _, _, hp, _, _, _, _ =>
    emitReg_bounded hp (Nat.zero_le _)
  | j :: js, n, _, _, .cons step rest, 0, a, wReg, rowReg, prog, M, L, B_bits,
      hp, hw, hrow, hL, hM => by
    change ∀ g ∈ (match decodeArc (n * 2 ^ tagBits (2 ^ j)) (2 ^ js.headD port)
        (laneBits port suffix js) a with
      | none => emitReg prog (.const 0)
      | some arc => step.emitArcWidth S.resolution S.power arc
          (fun a' => wReg 0 (ShrinkVertexStep.arcNumber _ _ _ a'))
          (fun m sup => rowReg (Fin.castAdd (guessRows port suffix js _) (step.motifAt.symm m))
            (NativeAdmission.supplyOrder.symm sup)) prog).2, g.Bounded M L B_bits
    cases decodeArc (n * 2 ^ tagBits (2 ^ j)) (2 ^ js.headD port) (laneBits port suffix js) a with
    | none => exact emitReg_bounded hp (Nat.zero_le _)
    | some arc =>
      have hq : quarter (2 ^ j) ≤ maxStageDeg port (j :: js) :=
        quarter_head_le_maxStageDeg port j js
      have hkp : maxKeptCount j (2 ^ js.headD port) ≤ maxStageKept port (j :: js) := le_max_left ..
      exact emitArcWidth_bounded step S.resolution S.power arc _ _ prog hp
        (fun _ => hw _ _) (fun _ _ => hrow _ _) (by omega) (by omega)
  | j :: js, n, _, _, .cons step rest, s + 1, a, wReg, rowReg, prog, M, L, B_bits,
      hp, hw, hrow, hL, hM => by
    have htail := maxStageDeg_tail_le port j js
    have hktail : maxStageKept port js ≤ maxStageKept port (j :: js) := le_max_right ..
    exact emitShrinkHistoryWidth_bounded rest s a _ _ prog hp
      (fun _ _ => hw _ _) (fun _ _ => hrow _ _) (by omega) (by omega)

theorem VertexIteration.emitPosWidth_bounded {T : BlockTables K D} (v : T.Valid)
    (e : D ≃ Fin (Fintype.card D)) {r : ℕ} :
    ∀ {k n : ℕ} {L_lvl : Level n T.degree (T.inputLanes r k)}
      {F : Level (T.outputBases k n) T.degree r}
      (history : VertexIteration T r k L_lvl F)
      (b s a : ℕ) (qMap : T.HaloQuantity r k n → ℕ) (prog : List CompactReg)
      {M L B_bits : ℕ}
      (_ : ∀ g ∈ prog, g.Bounded M L B_bits)
      (_ : ∀ q, qMap q ≤ M)
      (_ : qtyListBound T ≤ L)
      (_ : max (prog.length + 7) (qtyConstBound T) ≤ M),
      ∀ g ∈ (history.emitPosWidth v e b s a qMap prog).2, g.Bounded M L B_bits
  | 0, _, _, _, .nil _, _, _, _, _, prog, _, _, _, hp, _, _, _ =>
    emitReg_bounded hp (Nat.zero_le _)
  | _ + 1, _, _, _, .cons _ _, 0, 0, _, _, prog, _, _, _, hp, _, _, _ =>
    emitReg_bounded hp (Nat.zero_le _)
  | k + 1, n, _, _, .cons block _, 0, s + 1, a, qMap, prog, M, L, B_bits,
      hp, hq, hL, hM => by
    have hL' : max (maxStageDeg T.port T.degrees) 2 ≤ L := by
      have : qtyListBound T = max (maxStageDeg T.port T.degrees)
          (max (tieEnum T.port).length (max (2 ^ T.port) 2)) := rfl
      omega
    have hM' : max (prog.length + 7)
        (max (3 * maxStageDeg T.port T.degrees) (max (T.grid.resolution * T.grid.power)
          (max T.grid.power (maxStageKept T.port T.degrees)))) ≤ M := by
      have : qtyConstBound T = max (3 * maxStageDeg T.port T.degrees)
          (max (T.grid.resolution * T.grid.power + T.grid.power)
            (max (T.resolution * T.power + T.power)
              (max (maxStageKept T.port T.degrees)
                (2 * maxStageDeg T.port T.degrees + T.degree + 8)))) := rfl
      omega
    exact emitShrinkHistoryWidth_bounded (S := T.grid) block.shrinking s a _ _ prog hp
      (fun _ _ => hq _) (fun _ _ => hq _) hL' hM'
  | k + 1, n, _, _, .cons block rest, b + 1, s, a, qMap, prog, M, L, B_bits,
      hp, hq, hL, hM => by
    by_cases hbs : b = 0 ∧ s = 0
    · obtain ⟨rfl, rfl⟩ := hbs
      change ∀ g ∈ (match decodeArc (T.nextBases n) T.degree (T.inputLanes r k) a with
        | none => emitReg prog (.const 0)
        | some arc => RefreshNumbering.emitRestoredArcWidth block.middle T.graph v.portOrder
            v.loopless T.slots T.resolution T.power arc
            (fun a' => qMap (.width 0 T.degrees.length (ShrinkVertexStep.arcNumber _ _ _ a')))
            (fun y portIdx dir =>
              qMap (.word (.inl (refreshWord e (T.inputLanes r k) n y portIdx dir))))
            prog).2, g.Bounded M L B_bits
      cases decodeArc (T.nextBases n) T.degree (T.inputLanes r k) a with
      | none => exact emitReg_bounded hp (Nat.zero_le _)
      | some arc =>
        have hL' : max (2 ^ T.port) (tieEnum T.port).length ≤ L := by
          have : qtyListBound T = max (maxStageDeg T.port T.degrees)
              (max (tieEnum T.port).length (max (2 ^ T.port) 2)) := rfl
          omega
        have hM' : max (prog.length + 2) (max (T.resolution * T.power) T.power) ≤ M := by
          have : qtyConstBound T = max (3 * maxStageDeg T.port T.degrees)
              (max (T.grid.resolution * T.grid.power + T.grid.power)
                (max (T.resolution * T.power + T.power)
                  (max (maxStageKept T.port T.degrees)
                    (2 * maxStageDeg T.port T.degrees + T.degree + 8)))) := rfl
          omega
        exact emitRestoredArcWidth_bounded block.middle T.graph v.portOrder v.loopless T.slots
          T.resolution T.power arc _ _ prog hp (fun _ => hq _) (fun _ _ _ => hq _) hL' hM'
    · change ∀ g ∈ (if b = 0 ∧ s = 0 then _ else
          rest.emitPosWidth v e b s a (fun q => qMap q.lift) prog).2, g.Bounded M L B_bits
      rw [ite_eq_right hbs]
      exact VertexIteration.emitPosWidth_bounded v e rest b s a _ prog hp
        (fun _ => hq _) hL hM

theorem VertexIteration.compileQuantities_bounded {T : BlockTables K D} (v : T.Valid)
    (e : D ≃ Fin (Fintype.card D)) {r k n W Wd : ℕ}
    {L_lvl : Level n T.degree (T.inputLanes r k)}
    {F : Level (T.outputBases k n) T.degree r}
    (history : VertexIteration T r k L_lvl F) (N : L_lvl.Network K)
    (hW : ∀ a, N.width a ≤ W) (x : Fin (T.outputBases k n) × BitString r)
    {M L B_bits : ℕ}
    (hM : max ((history.compileQuantities v e N Wd x).1.length + 7)
      (max (unionLength v e L_lvl Wd x) (qtyConstBound T)) ≤ M)
    (hL : max (stageBits T Wd + k * growthBits T) (qtyListBound T) ≤ L)
    (hB : W.size ≤ B_bits) :
    (∀ q, (history.compileQuantities v e N Wd x).2 q ≤
      (history.compileQuantities v e N Wd x).1.length) ∧
    ∀ g ∈ (history.compileQuantities v e N Wd x).1, g.Bounded M L B_bits := by
  classical
  have hstep : ∀ (qs : List (T.HaloQuantity r k n)) (prog : List CompactReg)
      (qMap : T.HaloQuantity r k n → ℕ),
      (∀ q, qMap q ≤ prog.length) →
      (∀ g ∈ prog, g.Bounded M L B_bits) →
      (history.compileQuantityList v e N Wd x qs prog qMap).1.length + 7 ≤ M →
      let res := history.compileQuantityList v e N Wd x qs prog qMap
      (∀ q, res.2 q ≤ res.1.length) ∧ ∀ g ∈ res.1, g.Bounded M L B_bits := by
    intro qs
    induction qs with
    | nil =>
      intro prog qMap hq hp _
      exact ⟨hq, hp⟩
    | cons q qs ih =>
      intro prog qMap hq hp hlen
      set r1 := history.emitQuantity v e N Wd x q qMap prog
      have hpref1 : prog <+: r1.2 := history.emitQuantity_prefix v e N Wd x q qMap prog
      have hpref2 : r1.2 <+:
          (history.compileQuantityList v e N Wd x qs r1.2
            (fun q' => if q' = q then r1.1 else qMap q')).1 :=
        history.compileQuantityList_prefix v e N Wd x qs _ _
      have hlt1 : r1.1 < r1.2.length := history.emitQuantity_lt v e N Wd x q qMap prog
      have hlen_cons : (history.compileQuantityList v e N Wd x qs r1.2
          (fun q' => if q' = q then r1.1 else qMap q')).1.length + 7 ≤ M := hlen
      have hlen1 : prog.length + 7 ≤ M := by
        have := hpref1.length_le.trans hpref2.length_le
        omega
      have hbd1 : ∀ g ∈ r1.2, g.Bounded M L B_bits := by
        cases q with
        | word w =>
          refine emitReg_bounded hp ⟨(length_wordPos_le v e L_lvl Wd x w).trans (by omega), ?_⟩
          intro i hi
          obtain ⟨p, _, rfl⟩ := List.mem_map.mp hi
          exact (unionIndex_le v e L_lvl Wd x p).trans (by omega)
        | width b s a =>
          by_cases hbs : b = 0 ∧ s = 0
          · obtain ⟨rfl, rfl⟩ := hbs
            change ∀ g ∈ (emitReg prog (.const (widthNum N a))).2, g.Bounded M L B_bits
            refine emitReg_bounded hp ?_
            unfold CompactReg.Bounded widthNum
            cases decodeArc _ _ _ a with
            | none => exact Nat.zero_le _
            | some arc => exact (Nat.size_le_size (hW arc)).trans hB
          · cases b with
            | zero =>
              cases s with
              | zero => exact absurd ⟨rfl, rfl⟩ hbs
              | succ s' =>
                exact VertexIteration.emitPosWidth_bounded v e history 0 (s' + 1) a qMap prog hp
                  (fun q' => (hq q').trans (by omega)) (by omega) (by omega)
            | succ b' =>
              exact VertexIteration.emitPosWidth_bounded v e history (b' + 1) s a qMap prog hp
                (fun q' => (hq q').trans (by omega)) (by omega) (by omega)
      refine ih r1.2 (fun q' => if q' = q then r1.1 else qMap q') (fun q' => ?_) hbd1 hlen_cons
      split_ifs
      · exact hlt1.le
      · exact (hq q').trans hpref1.length_le
  exact hstep (history.quantities v e ∅ {x}) [.const 0] (fun _ => 0)
    (fun _ => Nat.zero_le _)
    (fun g hg => by rcases List.mem_singleton.mp hg with rfl; exact Nat.zero_le _)
    ((Nat.le_max_left _ _).trans hM)

theorem VertexIteration.appendDepartureWidths_bounded {T : BlockTables K D} (v : T.Valid)
    (e : D ≃ Fin (Fintype.card D)) {r k n W : ℕ}
    {L_lvl : Level n T.degree (T.inputLanes r k)}
    {F : Level (T.outputBases k n) T.degree r}
    (history : VertexIteration T r k L_lvl F) (N : L_lvl.Network K)
    (hW : ∀ a, N.width a ≤ W) (x : Fin (T.outputBases k n) × BitString r)
    (qMap : T.HaloQuantity r k n → ℕ) (prog : List CompactReg)
    {M L B_bits : ℕ}
    (hp : ∀ g ∈ prog, g.Bounded M L B_bits)
    (hq : ∀ q, qMap q ≤ M)
    (hL : max 1 (qtyListBound T) ≤ L)
    (hM : max ((history.appendDepartureWidths v e N x qMap prog).length + 7)
      (qtyConstBound T) ≤ M)
    (hB : W.size ≤ B_bits) :
    ∀ g ∈ history.appendDepartureWidths v e N x qMap prog, g.Bounded M L B_bits := by
  have hemit_bd : ∀ (d : Fin T.degree) (p : List CompactReg),
      (∀ g ∈ p, g.Bounded M L B_bits) → p.length + 7 ≤ M →
      ∀ g ∈ (history.emitDepartureArc v e N x qMap d p).2, g.Bounded M L B_bits := by
    intro d p hpp hplen
    cases history with
    | nil _ =>
      exact emitReg_bounded hpp ((Nat.size_le_size (hW ((x.1, d), x.2))).trans hB)
    | cons block rest =>
      exact VertexIteration.emitPosWidth_bounded v e (.cons block rest) _ 0 _ qMap p hpp hq
        (by omega) (by omega)
  have hfold : ∀ (ds : List (Fin T.degree)) (p : List CompactReg) (rs : List ℕ),
      (∀ g ∈ p, g.Bounded M L B_bits) →
      (∀ r' ∈ rs, r' ≤ M) →
      (ds.foldl (fun acc d =>
        let r := history.emitDepartureArc v e N x qMap d acc.1
        (r.2, acc.2 ++ [r.1])) (p, rs)).1.length + 7 ≤ M →
      (∀ g ∈ (ds.foldl (fun acc d =>
        let r := history.emitDepartureArc v e N x qMap d acc.1
        (r.2, acc.2 ++ [r.1])) (p, rs)).1, g.Bounded M L B_bits) ∧
      (∀ r' ∈ (ds.foldl (fun acc d =>
        let r := history.emitDepartureArc v e N x qMap d acc.1
        (r.2, acc.2 ++ [r.1])) (p, rs)).2, r' ≤ M) := by
    intro ds
    induction ds with
    | nil => intro p rs hpp hrs _; exact ⟨hpp, hrs⟩
    | cons d ds ih =>
      intro p rs hpp hrs hlen
      have hpref1 : p <+: (history.emitDepartureArc v e N x qMap d p).2 := by
        cases history with
        | nil _ => exact emitReg_prefix ..
        | cons _ _ => exact VertexIteration.emitPosWidth_prefix ..
      have hlt1 : (history.emitDepartureArc v e N x qMap d p).1 <
          (history.emitDepartureArc v e N x qMap d p).2.length := by
        cases history with
        | nil _ => exact emitReg_lt ..
        | cons _ _ => exact VertexIteration.emitPosWidth_lt ..
      have hpref2 : ∀ (l : List (Fin T.degree)) (q : List CompactReg) (acc : List ℕ),
          q <+: (l.foldl (fun a d' =>
            let r := history.emitDepartureArc v e N x qMap d' a.1
            (r.2, a.2 ++ [r.1])) (q, acc)).1 := by
        intro l
        induction l with
        | nil => intro q acc; exact List.prefix_refl q
        | cons d' l' ihl =>
          intro q acc
          have h1 : q <+: (history.emitDepartureArc v e N x qMap d' q).2 := by
            cases history with
            | nil _ => exact emitReg_prefix ..
            | cons _ _ => exact VertexIteration.emitPosWidth_prefix ..
          exact h1.trans (ihl _ _)
      have hlen1 : (history.emitDepartureArc v e N x qMap d p).2.length + 7 ≤ M := by
        have h2 := (hpref2 ds (history.emitDepartureArc v e N x qMap d p).2
          (rs ++ [(history.emitDepartureArc v e N x qMap d p).1])).length_le
        dsimp only [List.foldl_cons] at hlen h2
        omega
      have hbd1 := hemit_bd d p hpp (by have := hpref1.length_le; omega)
      refine ih _ (rs ++ [(history.emitDepartureArc v e N x qMap d p).1]) hbd1 (fun r' hr' => ?_)
        hlen
      rcases List.mem_append.mp hr' with h | h
      · exact hrs r' h
      · rcases List.mem_singleton.mp h with rfl
        omega
  unfold VertexIteration.appendDepartureWidths
  dsimp only
  set step := (List.finRange T.degree).foldl (fun acc d =>
    let r := history.emitDepartureArc v e N x qMap d acc.1
    (r.2, acc.2 ++ [r.1])) (prog, [])
  have hstepLen : step.1.length + 7 ≤ M := by
    have h1 : step.1.length ≤
        (history.appendDepartureWidths v e N x qMap prog).length := by
      unfold VertexIteration.appendDepartureWidths; simp [step]
    omega
  obtain ⟨hbd_s, hrs_s⟩ :=
    hfold (List.finRange T.degree) prog [] hp (fun _ h => by cases h) hstepLen
  intro g hg
  rcases List.mem_append.mp hg with h | h
  · exact hbd_s g h
  · obtain ⟨r', hr', rfl⟩ := List.mem_map.mp h
    exact ⟨by simp; omega, fun x hx => by
      rcases List.mem_singleton.mp hx with rfl
      exact hrs_s x hr'⟩

end QtyBounded

/-! ### Identity leaf compiler -/

/-- Compile an identity leaf `(fields, width)` by summing the `2 * d` half-wire registers. -/
def compileIdentityLeaf {d : ℕ} (fields : ℕ) (wReg : Fin (d + d) → ℕ)
    (prog : List CompactReg) : CompactOp × List CompactReg :=
  let (rSum, p1) := emitReg prog (.sum (List.ofFn wReg))
  (.identity fields rSum, p1)

theorem compileIdentityLeaf_prefix {d : ℕ} (fields : ℕ) (wReg : Fin (d + d) → ℕ)
    (prog : List CompactReg) :
    prog <+: (compileIdentityLeaf fields wReg prog).2 :=
  emitReg_prefix ..

theorem compileIdentityLeaf_length {d : ℕ} (fields : ℕ) (wReg : Fin (d + d) → ℕ)
    (prog : List CompactReg) :
    (compileIdentityLeaf fields wReg prog).2.length = prog.length + 1 := by
  simp [compileIdentityLeaf, emitReg]

theorem compileIdentityLeaf_bounded {d M L B_bits : ℕ} (fields : ℕ) (wReg : Fin (d + d) → ℕ)
    (prog : List CompactReg) (hp : ∀ g ∈ prog, g.Bounded M L B_bits)
    (hw : ∀ i, wReg i ≤ M) (hf : fields ≤ M) (hL : d + d ≤ L) (hM : prog.length ≤ M) :
    (∀ g ∈ (compileIdentityLeaf fields wReg prog).2, g.Bounded M L B_bits) ∧
      (compileIdentityLeaf fields wReg prog).1.Bounded M L := by
  refine ⟨emitReg_bounded hp ⟨by simp [hL], fun r hr => ?_⟩, hf, hM⟩
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr
  exact hw i

theorem compileIdentityLeaf_sound {K : Type} [Field K] {n d r : ℕ}
    (cat : CompactCatalog) (A : Level n d r) (N : A.Network K)
    (v : NumberedPosition n r) (fields : ℕ) (wReg : Fin (d + d) → ℕ)
    {bound : ℕ} {input : List Bool} {prog prog' : List CompactReg}
    (hpref : (compileIdentityLeaf fields wReg prog).2 <+: prog')
    (hw : ∀ i, wReg i < prog.length ∧
      (runCompactRegs bound input prog).getD (wReg i) 0 = levelRecWidth A v N.width i)
    (hbd : ∑ i, levelRecWidth A v N.width i ≤ bound) :
    ((compileIdentityLeaf fields wReg prog).1.materialize cat bound
        (runCompactRegs bound input prog')).Yields (runCompactRegs bound input prog')
      (LocalRecipe.identity fields (∑ i, levelRecWidth A v N.width i)) := by
  have heval : (CompactReg.sum (List.ofFn wReg)).evalRaw input
      (runCompactRegs bound input prog) = ∑ i, levelRecWidth A v N.width i := by
    simp only [CompactReg.evalRaw, List.map_ofFn, List.sum_ofFn, Function.comp_apply]
    exact Finset.sum_congr rfl fun i _ => (hw i).2
  have hr : (runCompactRegs bound input (compileIdentityLeaf fields wReg prog).2).getD
      prog.length 0 = ∑ i, levelRecWidth A v N.width i :=
    getD_runCompactRegs_append_last heval hbd
  have hlt : prog.length < (compileIdentityLeaf fields wReg prog).2.length := emitReg_lt ..
  have hval := regVal_runCompactRegs_of_prefix hpref hlt hr
  intro stack
  simp only [compileIdentityLeaf, emitReg, CompactOp.materialize, TOp.step, hval]
  rfl

end BinaryLane

end Cslib.Circuits.Frontier.ShrinkPacking
