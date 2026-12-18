/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.TimeSpace.WordRAMTISP.Defs
public import CslibFrontier.Computability.WordRAM.NondetTuring
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.StreamFoldFinal
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Flat Additive Word-RAM Instructions, Sparse Snapshots, and Quasilinear Fold Primitives

Provides register-count-independent flat representations of additive word-RAM instructions
(`FlatAddInstr`) and sparse memory snapshots (`FlatSnap`, `FlatSparseSnap`), structural lemmas on
strictly sorted write tables (`writesStrictlySorted`), and shared quasilinear Turing-machine
building blocks (`comp_of_pow_budget`, `listFoldl_inO_of_width`, `checkWritesWF`) used by both
the snapshot decoder and the block-transition decider.

## Main definitions

* `Cslib.WordRAM.FlatAddInstr`, `Cslib.WordRAM.instrToFlat`, `Cslib.WordRAM.progToFlat`:
  register-independent 4-word representation of additive word-RAM programs.
* `Cslib.WordRAM.FlatSnap`, `Cslib.WordRAM.FlatSparseSnap`: list-based snapshot records with
  `enc_structure` encodings and round-trip conversions `toRAMSparse` / `ofRAMSparse`.
* `Cslib.WordRAM.maxProgPC`: static upper bound on reachable program counters.
* `Cslib.WordRAM.checkWritesWF`: single-pass Boolean checker for strict address sorting and
  `w`-bit word bounds on a write list.

## Main results

* `Cslib.WordRAM.toRAMSparse_ofRAMSparse`, `Cslib.WordRAM.ofRAMSparse_toRAMSparse`: round-trip
  identities between `FlatSparseSnap` and `RAMSparseSnapshot r`.
* `Cslib.WordRAM.next_pc_le_maxProgPC`: every continuing step lands at `pc ≤ maxProgPC`.
* `Cslib.WordRAM.applyWrites_eq_of_strictlySorted`: lookup formula for strictly sorted write lists.
* `Cslib.WordRAM.listSet_polyTime`: `List.set` at a binary index is computable in polynomial time.
* `Cslib.WordRAM.checkWritesWF_iff`, `Cslib.WordRAM.computableInO_checkWritesWF`: exact
  specification and linear-times-polylog Turing-machine complexity of `checkWritesWF`.

## Implementation notes

* `checkWritesWF` threads a small `WritesWFState` structure (rather than a nested tuple) through
  `List.foldl`, avoiding positional projection chains in its `enc_structure` complexity proof.
* `comp_of_pow_budget` and `listFoldl_inO_of_width` factor the repeated power-budget scaling
  arithmetic shared across `SnapDecoder`, `BlockStep`, and `BlockQueryComp`.
-/

public section

namespace Cslib.WordRAM

open _root_.Turing _root_.Turing.MultiTapeTM
open _root_.Turing.MultiTapeTM.ComputableInOWithOutput (weaken_same)

private abbrev TMCompO {γ β : Type*} (f : γ → β) (encA : γ ↪ List Bool) (encB : β ↪ List Bool)
    (T S : γ → ℕ) : Prop := MultiTapeTM.ComputableInOWithOutput f encA encB T S

private abbrev TMPoly {γ β : Type*} (f : γ → β) (encA : γ ↪ List Bool) (encB : β ↪ List Bool) :
    Prop := MultiTapeTM.ComputableInPolyTime f encA encB

/-! ### 1. Flat additive instructions and flat sparse snapshots -/

/-- Universal 4-word representation of an additive word-RAM instruction, independent of the
register count `r`:
`0`: `const`, `1`: `copy`, `2`: `add`, `3`: `sub`, `4`: `load`, `5`: `store`, `6`: `jump`,
`7`: `branch eq`, `8`: `branch lt`, `9`: `halt`, `10`: `fault`/`rand`. -/
structure FlatAddInstr where
  /-- Instruction opcode tag (`0`..`10`). -/
  tag : ℕ
  /-- First operand (destination register, address register, or jump target). -/
  a : ℕ
  /-- Second operand (immediate value, source register, or comparison register). -/
  b : ℕ
  /-- Third operand (second ALU source register or branch target PC). -/
  c : ℕ
  deriving DecidableEq

/-- Framed tuple encoding of `FlatAddInstr`. -/
enc_structure encFlatAddInstr : FlatAddInstr where
  tag : encNat, a : encNat, b : encNat, c : encNat

/-- Sentinel faulting `FlatAddInstr` (tag `10`). -/
@[expose] def faultFlatInstr : FlatAddInstr := ⟨10, 0, 0, 0⟩

/-- Encode an additive Word RAM instruction as a `FlatAddInstr`. -/
@[expose] def instrToFlat {r : ℕ} : Instr .additive r → FlatAddInstr
  | .op (.const d v) => ⟨0, d.val, v, 0⟩
  | .op (.copy d s) => ⟨1, d.val, s.val, 0⟩
  | .op (.alu f d args) =>
    let i0 : Fin (Basis.additive.Arity f) := Fin.cast (additiveOp_arity f).symm 0
    let i1 : Fin (Basis.additive.Arity f) := Fin.cast (additiveOp_arity f).symm 1
    if f.val = .bin .add then ⟨2, d.val, (args i0).val, (args i1).val⟩
    else ⟨3, d.val, (args i0).val, (args i1).val⟩
  | .op (.load d a) => ⟨4, d.val, a.val, 0⟩
  | .op (.store a s) => ⟨5, a.val, s.val, 0⟩
  | .jump t => ⟨6, t, 0, 0⟩
  | .branch (.eq i j) t => ⟨7, i.val, j.val, t⟩
  | .branch (.lt i j) t => ⟨8, i.val, j.val, t⟩
  | .halt i => ⟨9, i.val, 0, 0⟩
  | .rand _ _ => faultFlatInstr

/-- Encode an additive Word RAM program as a list of `FlatAddInstr`. -/
@[expose] def progToFlat {r : ℕ} (p : Program .additive r) : List FlatAddInstr :=
  p.map instrToFlat

/-- Register-and-PC snapshot with register values stored as a list (independent of `r`). -/
structure FlatSnap where
  /-- Program counter. -/
  pc : ℕ
  /-- Register file stored as a list of words. -/
  regs : List ℕ
  deriving DecidableEq

/-- Framed tuple encoding of `FlatSnap`. -/
enc_structure encFlatSnap : FlatSnap where
  pc : encNat, regs : (encList encNat)

/-- Sparse memory snapshot with register values stored as a list (independent of `r`). -/
structure FlatSparseSnap where
  /-- Program counter. -/
  pc : ℕ
  /-- Register file stored as a list of words. -/
  regs : List ℕ
  /-- Strictly sorted list of written `(addr, val)` memory entries. -/
  writes : List RAMWriteEntry
  deriving DecidableEq

/-- Framed tuple encoding of `FlatSparseSnap`. -/
enc_structure encFlatSparseSnap : FlatSparseSnap where
  pc : encNat, regs : (encList encNat), writes : (encList encRAMWriteEntry)

/-- Initial flat sparse snapshot for an `r`-register program. -/
@[expose] def flatInitSparseSnap (r : ℕ) : FlatSparseSnap := ⟨0, List.replicate r 0, []⟩

/-- Convert a `FlatSparseSnap` to a `RAMSparseSnapshot r`. -/
@[expose] def FlatSparseSnap.toRAMSparse (r : ℕ) (s : FlatSparseSnap) : RAMSparseSnapshot r :=
  ⟨s.pc, fun i => s.regs.getD i.val 0, s.writes⟩

/-- Convert a `RAMSparseSnapshot r` to a `FlatSparseSnap`. -/
@[expose] def FlatSparseSnap.ofRAMSparse {r : ℕ} (s : RAMSparseSnapshot r) : FlatSparseSnap :=
  ⟨s.pc, List.ofFn s.regs, s.writes⟩

/-- `toRAMSparse` is left inverse to `ofRAMSparse`. -/
theorem toRAMSparse_ofRAMSparse {r : ℕ} (s : RAMSparseSnapshot r) :
    (FlatSparseSnap.ofRAMSparse s).toRAMSparse r = s := by
  rcases s with ⟨pc, regs, writes⟩
  simp only [FlatSparseSnap.ofRAMSparse, FlatSparseSnap.toRAMSparse, RAMSparseSnapshot.mk.injEq,
    true_and, and_true]
  funext i
  simp [List.getD_eq_getElem?_getD, i.isLt]

/-- `ofRAMSparse` is left inverse to `toRAMSparse` on length-`r` lists. -/
theorem ofRAMSparse_toRAMSparse {r : ℕ} {s : FlatSparseSnap} (h : s.regs.length = r) :
    FlatSparseSnap.ofRAMSparse (s.toRAMSparse r) = s := by
  rcases s with ⟨pc, regs, writes⟩
  simp only [FlatSparseSnap.ofRAMSparse, FlatSparseSnap.toRAMSparse, FlatSparseSnap.mk.injEq,
    true_and, and_true]
  apply List.ext_getElem (by simp [h])
  intro j hj _
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : j < regs.length)]

/-- Maximum jump/branch target PC referenced by a `FlatAddInstr`. -/
@[expose] def instrMaxPC (ins : FlatAddInstr) : ℕ :=
  if ins.tag == 6 then ins.a else if ins.tag == 7 || ins.tag == 8 then ins.c else 0

/-- Upper bound on all reachable PCs of a flat additive program. -/
@[expose] def maxProgPC (prog : List FlatAddInstr) : ℕ :=
  prog.length + listMax instrMaxPC prog

/-- Any continuing step lands at a PC at most `maxProgPC`. -/
theorem next_pc_le_maxProgPC {r w : ℕ} {p : Program .additive r} {u t : State r}
    (h : Next w p u t) : t.pc ≤ maxProgPC (progToFlat p) := by
  unfold Next step at h
  cases hp : p[u.pc]? with
  | none => simp [hp] at h
  | some ins =>
    rw [hp] at h
    have hlt : u.pc < p.length := (List.getElem?_eq_some_iff.mp hp).1
    have hmem : instrToFlat ins ∈ progToFlat p :=
      List.mem_map.mpr ⟨ins, List.mem_of_getElem? hp, rfl⟩
    have hlen : (progToFlat p).length = p.length := List.length_map _
    have hle_max : instrMaxPC (instrToFlat ins) ≤ listMax instrMaxPC (progToFlat p) :=
      le_listMax hmem
    unfold maxProgPC
    rw [hlen]
    cases ins with
    | op o =>
      cases ho : o.eval w u.data with
      | none => simp [ho] at h
      | some d =>
        dsimp only at h
        rw [ho] at h
        cases h
        dsimp only
        omega
    | jump target =>
      cases h
      simp only [instrToFlat, instrMaxPC, beq_self_eq_true, ↓reduceIte] at hle_max
      dsimp only
      omega
    | branch c target =>
      cases h
      have hmc : instrMaxPC (instrToFlat (.branch c target)) = target := by
        cases c <;> simp [instrToFlat, instrMaxPC]
      rw [hmc] at hle_max
      dsimp only
      split_ifs <;> omega
    | halt _ | rand _ _ => simp at h

/-- Encoded `FlatSnap` length is at most `additiveTraceSnapBound`. -/
theorem length_encFlatSnap_le {maxPC r w : ℕ} (snap : FlatSnap)
    (hpc : snap.pc ≤ maxPC) (hlen : snap.regs.length = r) (hregs : ∀ v ∈ snap.regs, v < 2 ^ w) :
    (encFlatSnap snap).length ≤ additiveTraceSnapBound maxPC r w := by
  have hpc_len : (encNat snap.pc).length ≤ Nat.size maxPC := by
    rw [encNat_apply, Nat.size_eq_bits_len]
    exact Nat.size_le_size hpc
  have hregs_len : (encList encNat snap.regs).length ≤ r * (2 * w + 1) := by
    rw [← hlen]
    exact length_encList_le encNat snap.regs fun v hv => length_encNat_le_of_lt_two_pow (hregs v hv)
  rw [encFlatSnap_apply, encFlatSnapFields, length_encProd]
  dsimp only [additiveTraceSnapBound]
  omega

/-- Encoded `RAMWriteEntry` length is at most `3 * w + 1`. -/
theorem length_encRAMWriteEntry_le (w : ℕ) (e : RAMWriteEntry)
    (ha : Fits w e.addr) (hv : Fits w e.val) :
    (encRAMWriteEntry e).length ≤ 3 * w + 1 := by
  rw [encRAMWriteEntry_apply, encRAMWriteEntryFields, length_encProd]
  dsimp only
  have := length_encNat_le_of_lt_two_pow ha
  have := length_encNat_le_of_lt_two_pow hv
  omega

/-! ### 2. Strictly sorted write lists -/

/-- Tail and strict-ordering properties of `writesStrictlySorted`. -/
theorem writesStrictlySorted_tail {e : RAMWriteEntry} {rest : List RAMWriteEntry}
    (h : RAMSparseSnapshot.writesStrictlySorted (e :: rest) = true) :
    RAMSparseSnapshot.writesStrictlySorted rest = true ∧
      ∀ e' ∈ rest, e.addr < e'.addr := by
  induction rest generalizing e with
  | nil => exact ⟨rfl, fun _ hmem => by simp at hmem⟩
  | cons e2 t ih =>
    simp only [RAMSparseSnapshot.writesStrictlySorted, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hsort, hlt⟩ := ih h.2
    refine ⟨h.2, fun e' he' => ?_⟩
    rcases List.mem_cons.mp he' with rfl | ht
    · exact h.1
    · exact h.1.trans (hlt e' ht)

/-- `applyWrites` lookup formula for strictly sorted writes. -/
theorem applyWrites_eq_of_strictlySorted (base : ℕ → ℕ) :
    ∀ (ws : List RAMWriteEntry), RAMSparseSnapshot.writesStrictlySorted ws = true →
      ∀ a : ℕ,
        RAMSparseSnapshot.applyWrites base ws a =
          match ws.find? (fun e => decide (e.addr = a)) with
          | some e => e.val
          | none => base a
  | [], _, _ => rfl
  | e :: rest, hsort, a => by
    obtain ⟨hrest_sort, hlt⟩ := writesStrictlySorted_tail hsort
    rw [RAMSparseSnapshot.applyWrites, applyWrites_eq_of_strictlySorted _ rest hrest_sort a,
      List.find?_cons]
    by_cases hea : e.addr = a
    · subst hea
      have hnone : rest.find? (fun x => decide (x.addr = e.addr)) = none := by
        rw [List.find?_eq_none]
        intro x hx
        have := hlt x hx
        simp [show x.addr ≠ e.addr by omega]
      simp [hnone]
    · simp only [hea, decide_false, Function.update_of_ne (Ne.symm hea)]

/-- Strictly sorted write entries have pairwise distinct addresses. -/
theorem nodup_map_addr_of_strictlySorted (ws : List RAMWriteEntry)
    (hsort : RAMSparseSnapshot.writesStrictlySorted ws = true) :
    (ws.map RAMWriteEntry.addr).Nodup := by
  induction ws with
  | nil => simp
  | cons a t ih =>
    obtain ⟨ht, hlt⟩ := writesStrictlySorted_tail hsort
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih ht⟩
    rw [List.mem_map]
    rintro ⟨e, he, hea⟩
    have := hlt e he
    omega

/-- Strict sorting of write entries depends only on the sequence of addresses. -/
theorem writesStrictlySorted_of_map_addr_eq {ws₁ ws₂ : List RAMWriteEntry}
    (heq : ws₁.map RAMWriteEntry.addr = ws₂.map RAMWriteEntry.addr)
    (hsort : RAMSparseSnapshot.writesStrictlySorted ws₂ = true) :
    RAMSparseSnapshot.writesStrictlySorted ws₁ = true := by
  induction ws₁ generalizing ws₂ with
  | nil => rfl
  | cons a t ih =>
    cases ws₂ with
    | nil => simp at heq
    | cons a' t' =>
      simp only [List.map_cons, List.cons.injEq] at heq
      cases t with
      | nil => rfl
      | cons b rest =>
        cases t' with
        | nil => simp at heq
        | cons b' rest' =>
          simp only [List.map_cons, List.cons.injEq] at heq hsort
          obtain ⟨ha, hb, ht⟩ := heq
          simp only [RAMSparseSnapshot.writesStrictlySorted, Bool.and_eq_true,
            decide_eq_true_eq] at hsort ⊢
          exact ⟨ha.symm ▸ hb.symm ▸ hsort.1, ih (by simp [hb, ht]) hsort.2⟩

/-! ### 3. Shared quasilinear Turing-machine building blocks -/

/-- `List.set` on `List ℕ` at a binary index is computable in polynomial time. -/
theorem listSet_polyTime :
    MultiTapeTM.ComputableInPolyTime (fun (xs, idx, val) => xs.set idx val)
      (encProd (encList encNat) (encProd encNat encNat)) (encList encNat) := by
  open MultiTapeTM.ComputableInPolyTime in
  let encIn := encProd (encList encNat) (encProd encNat encNat)
  have hxs := fst (encList encNat) (encProd encNat encNat)
  have hidx := (fst encNat encNat).comp (snd (encList encNat) (encProd encNat encNat))
  have hval := (snd encNat encNat).comp (snd (encList encNat) (encProd encNat encNat))
  have hzip : TMPoly (fun (xs, _, _) => xs.zipIdx 0) encIn
      (encList (encProd encNat encUnary)) :=
    (zipIdx encNat).comp hxs
  have hbody : TMPoly
      (fun ((_, idx, val), (elem, pos)) => if pos == idx then val else elem)
      (encProd encIn (encProd encNat encUnary)) encNat := by
    have hq := fst encIn (encProd encNat encUnary)
    have hp := snd encIn (encProd encNat encUnary)
    exact (beq (unary_to_binary.comp ((snd encNat encUnary).comp hp)) (hidx.comp hq)).ite'
      (hval.comp hq) ((fst encNat encUnary).comp hp)
  have hset : TMPoly
      (fun (xs, idx, val) => (xs.zipIdx 0).map fun (elem, pos) => if pos == idx then val else elem)
      encIn (encList encNat) :=
    mapWithInput hzip hbody
  refine hset.of_enc_eq fun ⟨xs, idx, val⟩ => congrArg (encList encNat) ?_
  apply List.ext_getElem (by simp)
  intro j hj _
  simp only [List.getElem_map, List.getElem_zipIdx, Nat.zero_add, List.getElem_set]
  by_cases hji : j = idx
  · subst hji
    simp
  · simp [hji, Ne.symm hji]

/-- Unified composition-scaling lemma for quasilinear budgets `T D a`: composes
`hf : ComputableInOWithOutput f encA encB T_f T_f` with
`hg : ComputableInOWithOutput g encG encA (T D) (T D)` when
`T_f (g a)` is bounded by `e_f a + c_n * (len a + 1) * (w_f a) ^ d`, with
`e_f a ≤ K_l * T D' a + c_l` and `w_f a ≤ C * W a`. -/
theorem comp_of_pow_budget {γ α β : Type}
    {encG : γ ↪ List Bool} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {f : α → β} {g : γ → α} {T : ℕ → γ → ℕ} {T_f : α → ℕ} {len W e_f w_f : γ → ℕ}
    {D d D' C c_n K_l c_l : ℕ}
    (hC : 1 ≤ C) (hW : ∀ a, 1 ≤ W a) (hdD' : d ≤ D')
    (hT_mono : ∀ a, T D a ≤ T D' a)
    (hpow_T : ∀ a, (len a + 1) * (W a) ^ D' ≤ T D' a)
    (hf : MultiTapeTM.ComputableInOWithOutput f encA encB T_f T_f)
    (hg : MultiTapeTM.ComputableInOWithOutput g encG encA (T D) (T D))
    (hTf : ∀ a, T_f (g a) ≤ e_f a + c_n * (len a + 1) * (w_f a) ^ d)
    (he_f : ∀ a, e_f a ≤ K_l * T D' a + c_l)
    (hw_f : ∀ a, w_f a ≤ C * W a) :
    MultiTapeTM.ComputableInOWithOutput (fun a => f (g a)) encG encB (T D') (T D') := by
  refine weaken_same (T' := T D') (hf.comp hg)
    (K_l + c_n * C ^ D' + c_l + 4) fun a => ?_
  have h1 := hT_mono a
  have h2 := he_f a
  have h3 := hTf a
  have h4 : (w_f a) ^ d ≤ C ^ D' * (W a) ^ D' :=
    pow_scale_le_of_pos hC (hW a) hdD' (hw_f a)
  have h5 : c_n * (len a + 1) * (w_f a) ^ d ≤ c_n * C ^ D' * T D' a :=
    calc c_n * (len a + 1) * (w_f a) ^ d
        ≤ c_n * (len a + 1) * (C ^ D' * (W a) ^ D') := Nat.mul_le_mul_left _ h4
      _ = c_n * C ^ D' * ((len a + 1) * (W a) ^ D') := by ring
      _ ≤ c_n * C ^ D' * T D' a := Nat.mul_le_mul_left _ (hpow_T a)
  have h6 : (K_l + c_n * C ^ D' + c_l + 4) * (T D' a + 1) =
      K_l * T D' a + c_n * C ^ D' * T D' a + c_l * T D' a + 4 * T D' a +
      K_l + c_n * C ^ D' + c_l + 4 := by ring
  omega

/-- Bound the encoded length of a list using `listMax`. -/
theorem length_encList_le_of_listMax {α : Type} (encA : α ↪ List Bool) (l : List α)
    {b : ℕ} (hb : listMax (fun a => (encA a).length) l ≤ b) :
    (encList encA l).length ≤ l.length * (2 * b + 1) :=
  length_encList_le encA l fun _ ha => (le_listMax (f := fun a => (encA a).length) ha).trans hb

/-- The maximum encoded element length is at most the encoded list length. -/
theorem listMax_enc_le_encList {α : Type} (encA : α ↪ List Bool) (xs : List α) :
    listMax (fun a => (encA a).length) xs ≤ (encList encA xs).length := by
  refine listMax_le fun a ha => ?_
  induction xs with
  | nil => simp at ha
  | cons b t ih =>
    rw [encList_cons, List.length_append, length_delimit]
    rcases List.mem_cons.mp ha with rfl | ht
    · omega
    · have := ih ht
      omega

/-- Shared single-pass `List.foldl` complexity wrapper parameterized by a per-element/state width
bound `W q` and linear state-encoding factor `C_st`. -/
theorem listFoldl_inO_of_width {γ α σ : Type}
    {encG : γ ↪ List Bool} {encA : α ↪ List Bool} {encS : σ ↪ List Bool}
    (init : γ → σ) (xs : γ → List α) (step : σ × α → σ) (W : γ → ℕ)
    (hinit : MultiTapeTM.ComputableInOWithOutput init encG encS
      (fun q => (encG q).length + (W q) ^ 2) (fun q => (encG q).length + (W q) ^ 2))
    (hxs : MultiTapeTM.ComputableInOWithOutput xs encG (encList encA)
      (fun q => (encG q).length) (fun q => (encG q).length))
    (hstep : MultiTapeTM.ComputableInPolyTime step (encProd encS encA) encS)
    (C_st : ℕ) (hW_pos : ∀ q, 1 ≤ W q)
    (hM_le : ∀ q, listMax (fun a => (encA a).length) (xs q) ≤ W q)
    (hxs_le : ∀ q, (encList encA (xs q)).length ≤ (encG q).length)
    (hst_bd : ∀ q (l : List α), l.length ≤ (xs q).length →
      (∀ a ∈ l, (encA a).length ≤ listMax (fun a => (encA a).length) (xs q)) →
      (encS (l.foldl (fun s a => step (s, a)) (init q))).length ≤ C_st * W q) :
    ∃ d : ℕ, 2 ≤ d ∧
      MultiTapeTM.ComputableInOWithOutput
        (fun q => (xs q).foldl (fun s a => step (s, a)) (init q)) encG encS
        (fun q => (encG q).length + ((xs q).length + 1) * (W q) ^ d)
        (fun q => (encG q).length + ((xs q).length + 1) * (W q) ^ d) := by
  obtain ⟨df, hf⟩ :=
    MultiTapeTM.ComputableInOWithOutput.listFoldl (encA := encA) (encS := encS) step hstep
  let D := df + 2
  let T (k : ℕ) (q : γ) : ℕ := (encG q).length + ((xs q).length + 1) * (W q) ^ k
  have hprod : TMCompO (fun q => (init q, xs q)) encG (encProd encS (encList encA)) (T 2) (T 2) :=
    weaken_same (T' := T 2) (hinit.prod hxs) 2 fun q => by
      have hle : (W q) ^ 2 ≤ ((xs q).length + 1) * (W q) ^ 2 :=
        Nat.le_mul_of_pos_left ((W q) ^ 2) (Nat.succ_pos (xs q).length)
      dsimp only [T]
      omega
  refine ⟨D, by omega, comp_of_pow_budget (T := T) (len := fun q => (xs q).length) (W := W)
    (d := df) (D' := D) (C := C_st + 2) (c_n := 1) (K_l := 2 * C_st + 1) (c_l := 1)
    (by omega) hW_pos (Nat.le_add_right df 2)
    (fun q => Nat.add_le_add_left
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (hW_pos q) (Nat.le_add_left 2 df))) _)
    (fun _ => Nat.le_add_left _ _) hf hprod
    (fun _ => by
      simp only [one_mul]
      exact le_rfl) (fun q => ?_) (fun q => ?_)⟩
  · have hinit_len : (encS (init q)).length ≤ C_st * W q := by
      simpa only [List.foldl_nil] using hst_bd q [] (Nat.zero_le _) (fun _ h => by cases h)
    have hW_T : W q ≤ T D q :=
      ((Nat.le_self_pow (Nat.succ_ne_zero (df + 1)) (W q)).trans
        (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))).trans (Nat.le_add_left _ _)
    have h1 := Nat.mul_le_mul_left (2 * C_st) hW_T
    have h2 : (2 * C_st + 1) * T D q = 2 * C_st * T D q + T D q := by ring
    have h3 : (encG q).length ≤ T D q := Nat.le_add_right _ _
    have := hxs_le q
    rw [length_encProd]
    dsimp only
    nlinarith
  · have hmax_st : listMax (fun j =>
        (encS (((xs q).take j).foldl (fun s a => step (s, a)) (init q))).length)
        (List.range ((xs q).length + 1)) ≤ C_st * W q :=
      listMax_le fun j _ => hst_bd q _ (by simp) fun a ha =>
        le_listMax (f := fun a => (encA a).length) (List.mem_of_mem_take ha)
    have := hW_pos q
    have := hM_le q
    nlinarith

/-- Equivalence between `prefilterFrames` on `encList encA L` and elementwise encoded-length bounds
when `L.length ≤ maxCount`. -/
theorem prefilterFrames_encList_iff {α : Type} (encA : α ↪ List Bool)
    {maxBits maxCount : ℕ} (L : List α) (hlen : L.length ≤ maxCount) :
    prefilterFrames maxBits maxCount (encList encA L) = true ↔
      ∀ a ∈ L, (encA a).length ≤ maxBits := by
  constructor
  · intro h a ha
    obtain ⟨_, h2⟩ := prefilterFrames_sound h
    rw [frames_encList] at h2
    exact h2 (encA a) (List.mem_map.mpr ⟨a, ha, rfl⟩)
  · intro hall
    rw [MultiTapeTM.encList_eq_encList_bits_map encA L]
    exact prefilterFrames_encList (L.map encA) (by simpa using hlen) fun u hu => by
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hu
      exact hall a ha

/-- Linear-time `List.all id` on `List Bool`. -/
theorem computableInO_listAllTrue :
    MultiTapeTM.ComputableInOWithOutput (fun l : List Bool => l.all id) (encList encBool) encBool
      (fun l => (encList encBool l).length) (fun l => (encList encBool l).length) := by
  have hfold_eq : ∀ (b : Bool) (l : List Bool),
      l.foldl (fun s a => s && a) b = (b && l.all id) := by
    intro b l
    induction l generalizing b with
    | nil => simp
    | cons a t ih =>
      rw [List.foldl_cons, List.all_cons, ih]
      cases b <;> cases a <;> simp
  obtain ⟨d, _, hfold⟩ := listFoldl_inO_of_width (encG := encList encBool) (encA := encBool)
    (encS := encBool) (fun _ => true) id (fun p : Bool × Bool => p.1 && p.2) (fun _ => 2)
    (weaken_same (MultiTapeTM.ComputableInOWithOutput.const true) 1 fun _ => by omega)
    (MultiTapeTM.ComputableInOWithOutput.of_eq fun _ => rfl)
      (MultiTapeTM.ComputableInPolyTime.of_finite _)
    1 (fun _ => by decide) (fun l => listMax_le fun _ _ => encBool_length_le_two _)
    (fun _ => le_rfl) fun _ _ _ _ => (encBool_length_le_two _).trans (by decide)
  exact weaken_same
    (hfold.of_enc_eq fun l => congrArg encBool (by
      rw [hfold_eq]
      simp))
    (2 ^ d + 2) fun l => by
      dsimp only [id]
      have := length_le_length_encList encBool l
      have := Nat.one_le_pow d 2 (by decide)
      nlinarith

/-! ### 4. Single-pass write-table well-formedness checker (`checkWritesWF`) -/

section CheckWritesWF

/-- Fold accumulator for `checkWritesWF`. -/
private structure WritesWFState where
  ok : Bool
  hasPrev : Bool
  prevAddr : ℕ
  w : ℕ
  deriving DecidableEq

private instance : Inhabited WritesWFState := ⟨⟨false, false, 0, 0⟩⟩

private instance : Inhabited RAMWriteEntry := ⟨⟨0, 0⟩⟩

private enc_structure encWritesWFState : WritesWFState where
  ok : encBool, hasPrev : encBool, prevAddr : encNat, w : encNat

/-- Single-element fold step checking strict sorting and `Fits w`. -/
private def writesWFStep (st : WritesWFState) (e : RAMWriteEntry) : WritesWFState :=
  let ok' := st.ok && (!st.hasPrev || decide (st.prevAddr < e.addr)) &&
    decide (Fits st.w e.addr) && decide (Fits st.w e.val)
  ⟨ok', true, e.addr, st.w⟩

/-- Boolean checker for `writesStrictlySorted` and `Fits w` bounds on a write list. -/
def checkWritesWF (w : ℕ) (ws : List RAMWriteEntry) : Bool :=
  (ws.foldl writesWFStep ⟨true, false, 0, w⟩).ok

private theorem writesWFStep_foldl_iff (w : ℕ) :
    ∀ (l : List RAMWriteEntry) (ok hasPrev : Bool) (prevAddr : ℕ),
      (l.foldl writesWFStep ⟨ok, hasPrev, prevAddr, w⟩).ok = true ↔
        ok = true ∧
        (hasPrev = true → ∀ e ∈ l, prevAddr < e.addr) ∧
        RAMSparseSnapshot.writesStrictlySorted l = true ∧
        (∀ e ∈ l, Fits w e.addr) ∧
        (∀ e ∈ l, Fits w e.val)
  | [], ok, hasPrev, prevAddr => by
    simp [RAMSparseSnapshot.writesStrictlySorted]
  | a :: rest, ok, hasPrev, prevAddr => by
    rw [List.foldl_cons, writesWFStep, writesWFStep_foldl_iff w rest]
    constructor
    · rintro ⟨hok', hlt_rest, hsort_rest, haddr_rest, hval_rest⟩
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
        decide_eq_true_eq] at hok'
      obtain ⟨⟨⟨hok, hprev⟩, ha_fit⟩, hv_fit⟩ := hok'
      refine ⟨hok, fun hp e he => ?_, ?_, fun e he => ?_, fun e he => ?_⟩
      · have ha_lt : prevAddr < a.addr := by
          rcases hprev with hne | hlt
          · simp [hp] at hne
          · exact hlt
        rcases List.mem_cons.mp he with rfl | hmem
        · exact ha_lt
        · exact ha_lt.trans (hlt_rest rfl e hmem)
      · cases rest with
        | nil => rfl
        | cons b t =>
          simp only [RAMSparseSnapshot.writesStrictlySorted, Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨hlt_rest rfl b List.mem_cons_self, hsort_rest⟩
      · rcases List.mem_cons.mp he with rfl | hmem
        · exact ha_fit
        · exact haddr_rest e hmem
      · rcases List.mem_cons.mp he with rfl | hmem
        · exact hv_fit
        · exact hval_rest e hmem
    · rintro ⟨hok, hprev, hsort, haddr, hval⟩
      have ha_addr := haddr a List.mem_cons_self
      have ha_val := hval a List.mem_cons_self
      have hprev_b : (!hasPrev || decide (prevAddr < a.addr)) = true := by
        cases hasPrev
        · rfl
        · simp [hprev rfl a List.mem_cons_self]
      have hsort_tail := writesStrictlySorted_tail hsort
      refine ⟨by simp [hok, hprev_b, ha_addr, ha_val],
        fun _ e he => hsort_tail.2 e he, hsort_tail.1,
        fun e he => haddr e (List.mem_cons_of_mem a he),
        fun e he => hval e (List.mem_cons_of_mem a he)⟩

/-- Exact specification of `checkWritesWF`. -/
theorem checkWritesWF_iff (w : ℕ) (ws : List RAMWriteEntry) :
    checkWritesWF w ws = true ↔
      RAMSparseSnapshot.writesStrictlySorted ws = true ∧
      (∀ e ∈ ws, Fits w e.addr) ∧
      (∀ e ∈ ws, Fits w e.val) := by
  simpa only [checkWritesWF, Bool.false_eq_true, false_implies, true_and] using
    writesWFStep_foldl_iff w ws true false 0

private theorem writesWFStep_polyTime :
    TMPoly (fun p : WritesWFState × RAMWriteEntry => writesWFStep p.1 p.2)
      (encProd encWritesWFState encRAMWriteEntry) encWritesWFState := by
  open MultiTapeTM.ComputableInPolyTime in
  have hst := fst encWritesWFState encRAMWriteEntry
  have he := snd encWritesWFState encRAMWriteEntry
  have hok := encWritesWFState_ok_polyTime hst
  have hhp := encWritesWFState_hasPrev_polyTime hst
  have hpa := encWritesWFState_prevAddr_polyTime hst
  have hw := encWritesWFState_w_polyTime hst
  have hea := encRAMWriteEntry_addr_polyTime he
  have hev := encRAMWriteEntry_val_polyTime he
  have hok' := bool_and' (bool_and' (bool_and' hok (bool_or' (bool_not.comp hhp)
    (binary_lt' hpa hea))) (nat_fits_polyTime hw hea)) (nat_fits_polyTime hw hev)
  exact encWritesWFState_mk_polyTime hok' (const true) hea hw

private theorem writesWFStep_foldl_bound (w M : ℕ) :
    ∀ (xs : List RAMWriteEntry) (ok hp : Bool) (pa : ℕ),
      (encNat pa).length ≤ M → (∀ e ∈ xs, (encRAMWriteEntry e).length ≤ M) →
      (encNat (xs.foldl writesWFStep ⟨ok, hp, pa, w⟩).prevAddr).length ≤ M ∧
      (xs.foldl writesWFStep ⟨ok, hp, pa, w⟩).w = w
  | [], _, _, _, hpa, _ => ⟨hpa, rfl⟩
  | e :: t, ok, hp, _, _, hxs => by
    rw [List.foldl_cons, writesWFStep]
    have he : (encNat e.addr).length ≤ M := by
      have := hxs e List.mem_cons_self
      rw [encRAMWriteEntry_apply, encRAMWriteEntryFields, length_encProd] at this
      dsimp only at this
      omega
    exact writesWFStep_foldl_bound w M t _ true e.addr he fun x hx =>
      hxs x (List.mem_cons_of_mem _ hx)

/-- Linear-times-polylog `checkWritesWF` on `(w, ws)`. -/
theorem computableInO_checkWritesWF :
    ∃ d : ℕ,
      MultiTapeTM.ComputableInOWithOutput (fun q : ℕ × List RAMWriteEntry => checkWritesWF q.1 q.2)
      (encProd encNat (encList encRAMWriteEntry)) encBool
      (fun q => (encProd encNat (encList encRAMWriteEntry) q).length +
        (q.2.length + 1) * (q.1.size + listMax (fun e => (encRAMWriteEntry e).length) q.2 + 1) ^ d)
      (fun q => (encProd encNat (encList encRAMWriteEntry) q).length +
        (q.2.length + 1) * (q.1.size + listMax (fun e =>
          (encRAMWriteEntry e).length) q.2 + 1) ^ d) := by
  let encIn := encProd encNat (encList encRAMWriteEntry)
  let W (q : ℕ × List RAMWriteEntry) : ℕ :=
    q.1.size + listMax (fun e => (encRAMWriteEntry e).length) q.2 + 1
  have hinit0 : TMCompO (fun q : ℕ × List RAMWriteEntry => (⟨true, false, 0, q.1⟩ : WritesWFState))
      encIn encWritesWFState (fun q => (encIn q).length) (fun q => (encIn q).length) :=
    weaken_same (T' := fun q => (encIn q).length)
      (encWritesWFState_mk_inO (MultiTapeTM.ComputableInOWithOutput.const true)
        (MultiTapeTM.ComputableInOWithOutput.const false)
          (MultiTapeTM.ComputableInOWithOutput.const 0)
        (MultiTapeTM.ComputableInOWithOutput.fst encNat _))
      16 fun _ => by
        dsimp only [encIn]
        omega
  obtain ⟨d, _, hfold⟩ := listFoldl_inO_of_width (encG := encIn) (encA := encRAMWriteEntry)
    (encS := encWritesWFState) (fun q => ⟨true, false, 0, q.1⟩) Prod.snd
    (fun p => writesWFStep p.1 p.2) W
    (weaken_same hinit0 1 fun _ => by omega) (MultiTapeTM.ComputableInOWithOutput.snd encNat _)
    writesWFStep_polyTime 24
    (fun q => by
      dsimp only [W]
      omega)
    (fun q => by
      dsimp only [W]
      omega)
    (fun q => by
      dsimp only [encIn]
      rw [length_encProd]
      omega) fun q l _ hl => by
    set M := listMax (fun e => (encRAMWriteEntry e).length) q.2
    obtain ⟨hpa, hwq⟩ := writesWFStep_foldl_bound q.1 M l true false 0 (by simp [encNat_apply]) hl
    set sf := l.foldl writesWFStep ⟨true, false, 0, q.1⟩
    rw [encWritesWFState_apply, encWritesWFStateFields,
      length_encProd, length_encProd, length_encProd]
    have h1 := encBool_length_le_two sf.ok
    have h2 := encBool_length_le_two sf.hasPrev
    have h3 : (encNat sf.w).length = q.1.size := by
      rw [hwq, encNat_apply, Nat.size_eq_bits_len]
    dsimp only [W]
    omega
  exact ⟨d, (encWritesWFState_ok_inO.comp_linear hfold).of_enc_eq fun _ => rfl⟩

end CheckWritesWF

end Cslib.WordRAM
