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

/-- Inside an appended batch, a register written by any prefix still has its original value. -/
theorem getD_of_prefix_agreement {bound k val : ℕ} {input : List Bool} {rs : List ℕ}
    {prog prefixProg : List CompactReg}
    (agree : ∀ i < prog.length, rs.getD i 0 = (runCompactRegs bound input prog).getD i 0)
    (hp : prefixProg <+: prog) (hk : k < prefixProg.length)
    (hv : (runCompactRegs bound input prefixProg).getD k 0 = val) :
    rs.getD k 0 = val :=
  (agree _ (hk.trans_le hp.length_le)).trans ((getD_runCompactRegs_of_prefix hp hk).trans hv)

/-- Read a single instruction of a batch. Only its own evaluation and bound are needed. -/
theorem getD_runCompactRegs_emitFinRegs_at {m bound : ℕ} {input : List Bool}
    {prog : List CompactReg} (f : Fin m → CompactReg) (i : Fin m) {val : ℕ}
    (hval : ∀ rs : List ℕ,
      (∀ k < prog.length, rs.getD k 0 = (runCompactRegs bound input prog).getD k 0) →
      (f i).evalRaw input rs = val)
    (hle : val ≤ bound) :
    (runCompactRegs bound input (emitFinRegs f prog).2).getD ((emitFinRegs f prog).1 i) 0 =
      val := by
  change (runCompactRegs bound input (prog ++ List.ofFn f)).getD (prog.length + i.val) 0 = val
  refine getD_runCompactRegs_append_at (by simp) ?_ hle
  intro rs agree
  simpa using hval rs agree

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
  rw [Packing.offset_id_eq_sum]
  refine CompactReg.evalRaw_sum_ofFn fun j => ?_
  have h := hw (Fin.castLE i.isLt.le j)
  exact (hrs _ h.1).trans h.2

/-- Offsets relative to an earlier base register, requested in an arbitrary point order.
The stored base and the individual widths may come from different program prefixes. -/
theorem getD_runCompactRegs_offsetsFrom {n bound base : ℕ} {input : List Bool}
    {prog pBase pWidth : List CompactReg} (start : ℕ) (reg width : Fin n → ℕ)
    (order : Fin n → Fin n) (hb : pBase <+: prog) (hp : pWidth <+: prog)
    (hlt : start < pBase.length) (hbase : (runCompactRegs bound input pBase).getD start 0 = base)
    (hw : ∀ i, reg i < pWidth.length ∧
      (runCompactRegs bound input pWidth).getD (reg i) 0 = width i)
    (hsum : base + ∑ i, width i ≤ bound) :
    let result := emitFinRegs (fun i : Fin n =>
      .sum (start :: List.ofFn fun j : Fin (order i).val =>
        reg (Fin.castLE (order i).isLt.le j))) prog
    ∀ i, (runCompactRegs bound input result.2).getD (result.1 i) 0 =
      base + Packing.offset width id (order i) := by
  refine getD_runCompactRegs_emitFinRegs _ _ ?_ fun i =>
    (Nat.add_le_add_left ((Nat.le_add_right ..).trans
      (Packing.offset_add_le_sum _ id (order i))) base).trans hsum
  intro i rs hrs
  have read (j) := getD_of_prefix_agreement hrs hp (hw j).1 (hw j).2
  rw [Packing.offset_id_eq_sum]
  simp only [CompactReg.evalRaw, List.map_cons, List.sum_cons]
  rw [getD_of_prefix_agreement hrs hb hlt hbase]
  exact congrArg (base + ·) (CompactReg.evalRaw_sum_ofFn (input := input)
    (fun j : Fin (order i).val => read (Fin.castLE (order i).isLt.le j)))

/-- `emitReg` preserves `CompactReg.Bounded`. -/
theorem emitReg_bounded {M L B : ℕ} {prog : List CompactReg} {g : CompactReg}
    (hp : ∀ r ∈ prog, r.Bounded M L B) (hg : g.Bounded M L B) :
    ∀ r ∈ (emitReg prog g).2, r.Bounded M L B := by
  intro r hr
  rcases List.mem_append.mp hr with h | h
  · exact hp r h
  · rcases List.mem_singleton.mp h with rfl; exact hg

theorem CompactReg.Bounded.sum_ofFn {m M L B : ℕ} {f : Fin m → ℕ}
    (hm : m ≤ L) (hf : ∀ i, f i ≤ M) : (CompactReg.sum (List.ofFn f)).Bounded M L B :=
  ⟨by simp [hm], List.forall_mem_ofFn_iff.mpr hf⟩

theorem CompactReg.Bounded.sum_cons_ofFn {m M L B a : ℕ} {f : Fin m → ℕ}
    (hm : m + 1 ≤ L) (ha : a ≤ M) (hf : ∀ i, f i ≤ M) :
    (CompactReg.sum (a :: List.ofFn f)).Bounded M L B :=
  ⟨by simp [hm], List.forall_mem_cons.mpr ⟨ha, List.forall_mem_ofFn_iff.mpr hf⟩⟩

theorem CompactReg.Bounded.sum_pair {M L B a b : ℕ} (hL : 2 ≤ L) (ha : a ≤ M) (hb : b ≤ M) :
    (CompactReg.sum [a, b]).Bounded M L B :=
  ⟨by simp [hL], by simp [ha, hb]⟩

namespace RegHolds

variable {bound : ℕ} {input : List Bool} {prog : List CompactReg}

theorem of_emitFinRegs {m : ℕ} (f : Fin m → CompactReg) (val : Fin m → ℕ)
    (hval : ∀ (i : Fin m) (rs : List ℕ),
      (∀ k < prog.length, rs.getD k 0 = (runCompactRegs bound input prog).getD k 0) →
      (f i).evalRaw input rs = val i)
    (hle : ∀ i, val i ≤ bound) (i : Fin m) :
    RegHolds bound input (emitFinRegs f prog).2 ((emitFinRegs f prog).1 i) (val i) :=
  ⟨emitFinRegs_lt f prog i, getD_runCompactRegs_emitFinRegs f val hval hle i⟩

theorem emitFinRegs_sum_ofFn {m k : ℕ} {reg val : Fin m → Fin k → ℕ}
    (h : ∀ i j, RegHolds bound input prog (reg i j) (val i j))
    (hle : ∀ i, ∑ j, val i j ≤ bound) (i : Fin m) :
    let res := emitFinRegs (fun i => .sum (List.ofFn (reg i))) prog
    RegHolds bound input res.2 (res.1 i) (∑ j, val i j) :=
  .of_emitFinRegs _ _ (fun i _ hrs =>
    CompactReg.evalRaw_sum_ofFn fun j => (hrs _ (h i j).1).trans (h i j).2) hle i

theorem emitFinRegs_balanced {m : ℕ} {reg val p idx : Fin m → ℕ}
    (h : ∀ i, RegHolds bound input prog (reg i) (val i))
    (hle : ∀ i, val i / p i + (if idx i < val i % p i then 1 else 0) ≤ bound) (i : Fin m) :
    let res := emitFinRegs (fun i => .balanced (reg i) (p i) (idx i)) prog
    RegHolds bound input res.2 (res.1 i) (val i / p i + if idx i < val i % p i then 1 else 0) :=
  .of_emitFinRegs _ _ (fun i _ hrs => by
    simp only [CompactReg.evalRaw, (hrs _ (h i).1).trans (h i).2]) hle i

theorem emitFinRegs_gridCopies_pair {m : ℕ} {r₁ r₂ v₁ v₂ : Fin m → ℕ} {d : ℕ}
    (h₁ : ∀ i, RegHolds bound input prog (r₁ i) (v₁ i))
    (h₂ : ∀ i, RegHolds bound input prog (r₂ i) (v₂ i))
    (hle : ∀ i, max (v₁ i) (v₂ i) / d + 1 ≤ bound) (i : Fin m) :
    let res := emitFinRegs (fun i => .gridCopies [r₁ i, r₂ i] d) prog
    RegHolds bound input res.2 (res.1 i) (max (v₁ i) (v₂ i) / d + 1) :=
  .of_emitFinRegs _ _ (fun i _ hrs => by
    simp only [CompactReg.evalRaw, List.map_cons, List.map_nil, listMax_pair,
      (hrs _ (h₁ i).1).trans (h₁ i).2, (hrs _ (h₂ i).1).trans (h₂ i).2]) hle i

theorem emitFinRegs_gridDir {m : ℕ} {rv rc vv vc : Fin m → ℕ} {p : ℕ}
    (hv : ∀ i, RegHolds bound input prog (rv i) (vv i))
    (hc : ∀ i, RegHolds bound input prog (rc i) (vc i))
    (hle : ∀ i, vv i / (vc i * p) + 1 ≤ bound) (i : Fin m) :
    let res := emitFinRegs (fun i => .gridDir (rv i) (rc i) p) prog
    RegHolds bound input res.2 (res.1 i) (vv i / (vc i * p) + 1) :=
  .of_emitFinRegs _ _ (fun i _ hrs => by
    simp only [CompactReg.evalRaw, (hrs _ (hv i).1).trans (hv i).2,
      (hrs _ (hc i).1).trans (hc i).2]) hle i

theorem emitFinRegs_linear {m : ℕ} {rm ra vm va c : Fin m → ℕ}
    (hm : ∀ i, RegHolds bound input prog (rm i) (vm i))
    (ha : ∀ i, RegHolds bound input prog (ra i) (va i))
    (hle : ∀ i, vm i * c i + va i ≤ bound) (i : Fin m) :
    let res := emitFinRegs (fun i => .linear (rm i) (c i) (ra i)) prog
    RegHolds bound input res.2 (res.1 i) (vm i * c i + va i) :=
  .of_emitFinRegs _ _ (fun i _ hrs => by
    simp only [CompactReg.evalRaw, (hrs _ (hm i).1).trans (hm i).2,
      (hrs _ (ha i).1).trans (ha i).2]) hle i

theorem emitFinRegs_mul {m : ℕ} {ra rb va vb : Fin m → ℕ}
    (ha : ∀ i, RegHolds bound input prog (ra i) (va i))
    (hb : ∀ i, RegHolds bound input prog (rb i) (vb i))
    (hle : ∀ i, va i * vb i ≤ bound) (i : Fin m) :
    let res := emitFinRegs (fun i => .mul (ra i) (rb i)) prog
    RegHolds bound input res.2 (res.1 i) (va i * vb i) :=
  .of_emitFinRegs _ _ (fun i _ hrs => by
    simp only [CompactReg.evalRaw, (hrs _ (ha i).1).trans (ha i).2,
      (hrs _ (hb i).1).trans (hb i).2]) hle i

theorem emitFinRegs_sub {m : ℕ} {ra rb va vb : Fin m → ℕ}
    (ha : ∀ i, RegHolds bound input prog (ra i) (va i))
    (hb : ∀ i, RegHolds bound input prog (rb i) (vb i))
    (hle : ∀ i, va i - vb i ≤ bound) (i : Fin m) :
    let res := emitFinRegs (fun i => .sub (ra i) (rb i)) prog
    RegHolds bound input res.2 (res.1 i) (va i - vb i) :=
  .of_emitFinRegs _ _ (fun i _ hrs => by
    simp only [CompactReg.evalRaw, (hrs _ (ha i).1).trans (ha i).2,
      (hrs _ (hb i).1).trans (hb i).2]) hle i

end RegHolds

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
    (encList (encList eCompactPiece) pss).length ≤ 100 * (L + 1) ^ 3 * (M + 1) := by
  have h1 : 1 ≤ (L + 1) * (M + 1) := Nat.mul_pos (Nat.succ_pos L) (Nat.succ_pos M)
  have hinner : ∀ ps ∈ pss, (encList eCompactPiece ps).length ≤ 30 * (L + 1) ^ 2 * (M + 1) :=
    fun ps hps =>
      ((length_encList_le_mul eCompactPiece ps (b := 10 * (L + 1) * (M + 1)) fun p hp =>
        (length_eCompactPiece_le ((hmem ps hps).2 p hp)).trans (by nlinarith)).trans
        (Nat.mul_le_mul_right _ (hmem ps hps).1)).trans
        ((Nat.mul_le_mul (Nat.le_add_right L 1) (by nlinarith :
          2 * (10 * (L + 1) * (M + 1)) + 1 ≤ 30 * (L + 1) * (M + 1))).trans_eq (by ring))
  have hsq : 1 ≤ (L + 1) ^ 2 * (M + 1) :=
    Nat.mul_pos (pow_pos (Nat.succ_pos L) 2) (Nat.succ_pos M)
  exact ((length_encList_le_mul (encList eCompactPiece) pss hinner).trans
    (Nat.mul_le_mul_right _ hL)).trans
    ((Nat.mul_le_mul (Nat.le_add_right L 1) (by nlinarith :
      2 * (30 * (L + 1) ^ 2 * (M + 1)) + 1 ≤ 100 * (L + 1) ^ 2 * (M + 1))).trans_eq (by ring))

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
      (hb : 2 * b + 1 ≤ k * (L + 1) * (M + 1)) : n ≤ k * (L + 1) ^ 3 * (M + 1) :=
    hn.trans ((Nat.mul_le_mul (by nlinarith : L ≤ (L + 1) ^ 2) hb).trans_eq (by ring))
  cases op <;>
    simp only [CompactOp.Bounded, eCompactOp_apply, eCompactOp_toSum, encSum,
      Function.Embedding.coeFn_mk, Sum.elim_inl, Sum.elim_inr, List.length_cons,
      eCompactStageSpec_apply, eCompactCopyStageSpec_apply, eRoute_apply, LocalRecipe.Route.tuple,
      length_encProd, encUnary_apply, List.length_replicate] at hop ⊢
  case shrink s =>
    rcases hop with ⟨hhid, hfL, hfm, hmL, hmm, hoL, hom⟩
    have hf := length_encList_pieces_le hfL hfm
    have ho := length_encList_pieces_le hoL hom
    have hm := listBound 300 ((length_encList_le_mul eCompactMapSpec s.maps
      fun m hm => length_eCompactMapSpec_le (hmm m hm)).trans (Nat.mul_le_mul_right _ hmL))
      (by nlinarith)
    nlinarith
  case refresh s =>
    rcases hop with ⟨hhid, hfL, hfm, hmL, hmm, hoL, hom⟩
    have hf := length_encList_pieces_le hfL hfm
    have ho := length_encList_pieces_le hoL hom
    have hm := listBound 300 ((length_encList_le_mul eCompactCopyMapSpec s.maps
      fun m hm => length_eCompactCopyMapSpec_le (hmm m hm)).trans (Nat.mul_le_mul_right _ hmL))
      (by nlinarith)
    nlinarith
  case identity f w => nlinarith
  case rekey r =>
    have hr := listBound 3 ((length_encList_le_mul (encOption encUnary) r (b := M + 1)
      fun o ho => by
      cases o with
      | none => simp [encOption]
      | some x =>
        have := hop.2 (some x) ho x rfl
        simp only [encOption, Function.Embedding.coeFn_mk, Option.elim_some, List.length_cons,
          encUnary_apply, List.length_replicate]; omega).trans (Nat.mul_le_mul_right _ hop.1))
      (by nlinarith)
    nlinarith
  case append low r =>
    rcases hop with ⟨hlow, hfL, hfm, hoL, hom⟩
    have hf := listBound 10 ((length_encList_le_mul (encSum encUnary (encProd encUnary encUnary))
      r.fields (b := 3 * M + 2) fun x hx => by
        have := hfm x hx
        cases x <;> simp only [encSum, Function.Embedding.coeFn_mk, Sum.elim_inl, Sum.elim_inr,
          List.length_cons, length_encProd, encUnary_apply, List.length_replicate] <;> omega).trans
      (Nat.mul_le_mul_right _ hfL)) (by nlinarith)
    have ho := listBound 10 ((length_encList_le_mul (encProd encUnary encUnary) r.old
      (b := 3 * M + 1) fun p hp => by
        have := hom p hp
        simp only [length_encProd, encUnary_apply, List.length_replicate]; omega).trans
      (Nat.mul_le_mul_right _ hoL)) (by nlinarith)
    simp only [encSum, encUnary_apply] at hf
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
  unfold ShrinkVertexStep.emitMotifDemand; dsimp only
  refine emitReg_bounded (emitReg_bounded (emitReg_bounded hp
    (.sum_ofFn (by omega) fun _ => hin _))
    ⟨by simp [emitReg]; omega, by omega,
      (((ShrinkVertexStep.relativeBundleOrder step.geometry).motifOrder.symm m).2.isLt.le).trans
        (by omega)⟩)
    ⟨by simp; omega,
      List.forall_mem_cons.mpr ⟨by simp [emitReg]; omega, List.forall_mem_singleton.mpr (hin _)⟩,
      by rw [Nat.mul_comm]; omega⟩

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
    rcases p with ⟨e, m, idx⟩; dsimp only
    have hd_len := step.emitMotifDemand_length res power m inReg prog
    have hcop_lt : (step.emitMotifDemand res power m inReg prog).copiesReg = prog.length + 2 := by
      simp [ShrinkVertexStep.emitMotifDemand, emitReg]
    have hkept := keptCount_le_maxKeptCount j out step.layout e
    exact emitReg_bounded (emitReg_bounded
      (emitMotifDemand_bounded step res power m inReg prog hp hin hL (by omega))
      ⟨by omega, by omega, hpay m e⟩)
      ⟨by simp [emitReg]; omega, by omega, idx.isLt.le.trans (hkept.trans (by omega))⟩

theorem emitRegionCopies_bounded {n p r : ℕ} (L_lvl : Level n (2 ^ p) (p + r))
    (res power : ℕ) (y : Fin n × BitString r)
    (midReg : Arc n (2 ^ p) (p + r) → ℕ) (prog : List CompactReg) {M L B_bits : ℕ}
    (hp : ∀ g ∈ prog, g.Bounded M L B_bits) (hmid : ∀ a, midReg a ≤ M)
    (hL : (tieEnum p).length ≤ L) (hM : res * power ≤ M) :
    ∀ g ∈ (RefreshNumbering.emitRegionCopies L_lvl res power y midReg prog).2,
      g.Bounded M L B_bits :=
  emitReg_bounded hp ⟨by simp [hL], List.forall_mem_map.mpr fun _ _ => hmid _,
    by rw [Nat.mul_comm]; exact hM⟩

theorem emitRestoredArcWidth_bounded {D : Type} {n p r d₀ pad : ℕ}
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
  rcases (RefreshNumbering.output L_lvl ports hn nl slots).edges.symm arc with
    ⟨⟨y, portIdx⟩, ⟨⟩ | dir | _⟩
  · exact emitReg_bounded hp (.sum_ofFn (by omega) fun _ => hmid _)
  · exact emitReg_bounded
      (emitRegionCopies_bounded L_lvl res power y midReg prog hp hmid (by omega) (by omega))
      ⟨by omega, by omega, href y portIdx dir⟩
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
  | [], _, _, _, .nil _, _, _, _, _, _, _, _, _, hp, _, _, _, _ =>
      emitReg_bounded hp (Nat.zero_le _)
  | j :: js, n, _, _, .cons step _, 0, a, wReg, rowReg, prog, M, L, B_bits, hp, hw, hrow, hL,
      hM => by
    change ∀ g ∈ (match decodeArc (n * 2 ^ tagBits (2 ^ j)) (2 ^ js.headD port)
        (laneBits port suffix js) a with
      | none => emitReg prog (.const 0)
      | some arc => step.emitArcWidth S.resolution S.power arc
          (fun a' => wReg 0 (ShrinkVertexStep.arcNumber _ _ _ a'))
          (fun m sup => rowReg (Fin.castAdd (guessRows port suffix js _)
            (step.motifAt.symm m)) (supplyOrder.symm sup)) prog).2, g.Bounded M L B_bits
    cases decodeArc (n * 2 ^ tagBits (2 ^ j)) (2 ^ js.headD port) (laneBits port suffix js) a with
    | none => exact emitReg_bounded hp (Nat.zero_le _)
    | some arc =>
      have := quarter_head_le_maxStageDeg port j js
      have : maxKeptCount j (2 ^ js.headD port) ≤ maxStageKept port (j :: js) := le_max_left ..
      exact emitArcWidth_bounded step S.resolution S.power arc _ _ prog hp
        (fun _ => hw _ _) (fun _ _ => hrow _ _) (by omega) (by omega)
  | j :: js, _, _, _, .cons _ rest, s + 1, a, _, _, prog, _, _, _, hp, hw, hrow, hL, hM => by
    have := maxStageDeg_tail_le port j js
    have : maxStageKept port js ≤ maxStageKept port (j :: js) := le_max_right ..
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
  | 0, _, _, _, .nil _, _, _, _, _, _, _, _, _, hp, _, _, _ => emitReg_bounded hp (Nat.zero_le _)
  | _ + 1, _, _, _, .cons _ _, 0, 0, _, _, _, _, _, _, hp, _, _, _ =>
    emitReg_bounded hp (Nat.zero_le _)
  | _ + 1, _, _, _, .cons block _, 0, s + 1, a, _, prog, _, _, _, hp, hq, hL, hM => by
    unfold qtyListBound at hL; unfold qtyConstBound at hM
    exact emitShrinkHistoryWidth_bounded (S := T.grid) block.shrinking s a _ _ prog hp
      (fun _ _ => hq _) (fun _ _ => hq _) (by omega) (by omega)
  | k + 1, n, _, _, .cons block rest, b + 1, s, a, qMap, prog, M, L, B_bits, hp, hq, hL, hM => by
    change ∀ g ∈ (if b = 0 ∧ s = 0 then
        match decodeArc (T.nextBases n) T.degree (T.inputLanes r k) a with
        | none => emitReg prog (.const 0)
        | some arc => RefreshNumbering.emitRestoredArcWidth block.middle T.graph v.portOrder
            v.loopless T.slots T.resolution T.power arc
            (fun a' => qMap (.width 0 T.degrees.length (ShrinkVertexStep.arcNumber _ _ _ a')))
            (fun y portIdx dir =>
              qMap (.word (.inl (refreshWord e (T.inputLanes r k) n y portIdx dir)))) prog
      else VertexIteration.emitPosWidth v e rest b s a (fun q' => qMap q'.lift) prog).2,
      g.Bounded M L B_bits
    by_cases hbs : b = 0 ∧ s = 0
    · obtain ⟨rfl, rfl⟩ := hbs
      simp only [and_self, ite_true]
      cases decodeArc (T.nextBases n) T.degree (T.inputLanes r k) a with
      | none => exact emitReg_bounded hp (Nat.zero_le _)
      | some arc =>
        unfold qtyListBound at hL; unfold qtyConstBound at hM
        exact emitRestoredArcWidth_bounded block.middle T.graph v.portOrder v.loopless T.slots
          T.resolution T.power arc _ _ prog hp (fun _ => hq _) (fun _ _ _ => hq _) (by omega)
          (by omega)
    · rw [ite_eq_right hbs]
      exact VertexIteration.emitPosWidth_bounded v e rest b s a _ prog hp (fun _ => hq _) hL hM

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
    intro qs; induction qs with
    | nil => exact fun _ _ hq hp _ => ⟨hq, hp⟩
    | cons q qs ih =>
      intro prog qMap hq hp hlen
      set r1 := history.emitQuantity v e N Wd x q qMap prog
      let qMap1 := fun p => @ite _ (p = q) (Classical.propDecidable _) r1.1 (qMap p)
      have hpref1 := history.emitQuantity_prefix v e N Wd x q qMap prog
      have hpref2 := history.compileQuantityList_prefix v e N Wd x qs r1.2 qMap1
      have hlt1 := history.emitQuantity_lt v e N Wd x q qMap prog
      have hlen1 : prog.length + 7 ≤ M := by
        have hlen' : (history.compileQuantityList v e N Wd x qs r1.2 qMap1).1.length + 7 ≤ M :=
          hlen
        have := hpref1.length_le.trans hpref2.length_le; omega
      have hbd1 : ∀ g ∈ r1.2, g.Bounded M L B_bits := by
        cases q with
        | word w =>
          exact emitReg_bounded hp ⟨(length_wordPos_le v e L_lvl Wd x w).trans (by omega),
            List.forall_mem_map.mpr fun p _ => (unionIndex_le v e L_lvl Wd x p).trans (by omega)⟩
        | width b s a =>
          by_cases hbs : b = 0 ∧ s = 0
          · obtain ⟨rfl, rfl⟩ := hbs
            refine emitReg_bounded hp ?_
            unfold CompactReg.Bounded widthNum
            cases decodeArc _ _ _ a with
            | none => exact Nat.zero_le _
            | some arc => exact (Nat.size_le_size (hW arc)).trans hB
          · dsimp only [r1]
            rw [history.emitQuantity_width_of_ne v e N Wd x a hbs]
            exact VertexIteration.emitPosWidth_bounded v e history b s a qMap prog hp
              (fun q' => (hq q').trans (by omega)) (by omega) (by omega)
      refine ih r1.2 qMap1 (fun q' => ?_) hbd1 hlen
      by_cases hq' : q' = q
      · simp only [qMap1, hq', ite_true]; exact hlt1.le
      · simp only [qMap1, ite_eq_right hq']; exact (hq q').trans hpref1.length_le
  exact hstep (history.quantities v e ∅ {x}) [.const 0] (fun _ => 0) (fun _ => Nat.zero_le _)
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
  have hemit_bd (d : Fin T.degree) (p : List CompactReg) (hpp : ∀ g ∈ p, g.Bounded M L B_bits)
      (hplen : p.length + 7 ≤ M) :
      ∀ g ∈ (history.emitDepartureArc v e N x qMap d p).2, g.Bounded M L B_bits := by
    cases history with
    | nil _ => exact emitReg_bounded hpp ((Nat.size_le_size (hW ((x.1, d), x.2))).trans hB)
    | cons block rest =>
      exact VertexIteration.emitPosWidth_bounded v e (.cons block rest) _ 0 _ qMap p hpp hq
        (by omega) (by omega)
  have hfold : ∀ (ds : List (Fin T.degree)) (p : List CompactReg),
      (∀ g ∈ p, g.Bounded M L B_bits) →
      let step := history.emitDepartureArcs v e N x qMap ds p
      step.1.length + 7 ≤ M →
      (∀ g ∈ step.1, g.Bounded M L B_bits) ∧ ∀ r ∈ step.2, r ≤ M := by
    intro ds; induction ds with
    | nil => exact fun p hp _ => ⟨hp, fun _ h => nomatch h⟩
    | cons d ds ih =>
      intro p hpp; rw [VertexIteration.emitDepartureArcs_cons]; dsimp only; intro hlen
      let head := history.emitDepartureArc v e N x qMap d p
      obtain ⟨first, valid, _⟩ := history.emitDepartureArc_spec v e N x qMap d p
      obtain ⟨tail, _, _⟩ := history.emitDepartureArcs_spec v e N x qMap ds head.2
      have room := (Nat.add_le_add_right tail.length_le 7).trans hlen
      obtain ⟨bounded, small⟩ := ih head.2
        (hemit_bd d p hpp ((Nat.add_le_add_right first.length_le 7).trans room)) hlen
      exact ⟨bounded, List.forall_mem_cons.mpr
        ⟨valid.le.trans ((Nat.le_add_right _ 7).trans room), small⟩⟩
  let step := history.emitDepartureArcs v e N x qMap (List.finRange T.degree) prog
  obtain ⟨hbd_s, hrs_s⟩ := hfold (List.finRange T.degree) prog hp
    ((Nat.add_le_add_right (List.prefix_append step.1 _).length_le 7).trans
      ((le_max_left ..).trans hM))
  unfold VertexIteration.appendDepartureWidths; dsimp only
  intro g hg
  rcases List.mem_append.mp hg with h | h
  · exact hbd_s g h
  · obtain ⟨r', hr', rfl⟩ := List.mem_map.mp h
    exact ⟨by simp; omega, by simp [hrs_s r' hr']⟩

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
      (compileIdentityLeaf fields wReg prog).1.Bounded M L :=
  ⟨emitReg_bounded hp (.sum_ofFn hL hw), hf, hM⟩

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
  have hr : (runCompactRegs bound input (compileIdentityLeaf fields wReg prog).2).getD
      prog.length 0 = ∑ i, levelRecWidth A v N.width i :=
    getD_runCompactRegs_append_last (CompactReg.evalRaw_sum_ofFn fun i => (hw i).2) hbd
  have hlt : prog.length < (compileIdentityLeaf fields wReg prog).2.length := emitReg_lt ..
  have hval := regVal_runCompactRegs_of_prefix hpref hlt hr
  intro stack
  simp only [compileIdentityLeaf, emitReg, CompactOp.materialize, TOp.step, hval]
  rfl

end BinaryLane

end Cslib.Circuits.Frontier.ShrinkPacking
