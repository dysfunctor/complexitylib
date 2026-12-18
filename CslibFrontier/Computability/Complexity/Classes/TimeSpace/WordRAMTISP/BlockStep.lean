/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.TimeSpace.WordRAMTISP.FlatSnap
public import CslibFrontier.Computability.Complexity.Classes.TimeSpace.WordRAMTISP.BlockLang
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.StreamBatch
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.StreamFoldFinal
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Single-Step Block Simulator and Quasilinear Step Complexity for `RAMBlockLang`

Defines the single-pass table lookup helpers (`memTableLookup`, `prefixLookup`), the block
simulator state (`BlockSimState`) and single-step transition function (`blockSimCore`,
`blockSimStep`), and proves that `blockSimStep prog` is computable on a multi-tape Turing machine
in time and space `O(|st| + (|inputPrefix| + |memTable| + 1) * (simWidth st) ^ d)`.

## Main definitions

* `Cslib.WordRAM.memTableLookup`, `Cslib.WordRAM.prefixLookup`: single-pass `List.foldl` memory
  table and read-only input-prefix lookups.
* `Cslib.WordRAM.BlockSimState`, `Cslib.WordRAM.encBlockSimState`: state maintained across
  single-step simulation of `RAMBlockLang`.
* `Cslib.WordRAM.BlockCoreOut`, `Cslib.WordRAM.blockSimCore`, `Cslib.WordRAM.blockSimStep`:
  pure register/PC step core and full single-step simulator updating `memTable` on `store`.
* `Cslib.WordRAM.simWidth`, `Cslib.WordRAM.simT`, `Cslib.WordRAM.SimComp`: single-step width
  measure and quasilinear complexity budget for `BlockSimState`.

## Main results

* `Cslib.WordRAM.memTableLookup_eq_of_strictlySorted`, `Cslib.WordRAM.prefixLookup_eq`:
  correctness of the single-pass table and prefix lookups.
* `Cslib.WordRAM.computableInO_blockSimStep`: `blockSimStep prog` runs in `SimComp` budget.

## Implementation notes

* Internal polynomial-time sub-computations (`prefixLookup`, `blockSimCore`, instruction operand
  extraction) use small dedicated `enc_structure` records (`PrefixLookupState`, `BlockCoreIn`,
  `BlockCoreOut`, `BlockOperands`) so every projection is named rather than a nested `.1.2` chain.
-/

public section

namespace Cslib.WordRAM

open _root_.Turing _root_.Turing.MultiTapeTM
open _root_.Turing.MultiTapeTM.ComputableInOWithOutput (weaken_same)

private abbrev TMCompO {γ β : Type*} (f : γ → β) (encA : γ ↪ List Bool) (encB : β ↪ List Bool)
    (T S : γ → ℕ) : Prop := MultiTapeTM.ComputableInOWithOutput f encA encB T S

private abbrev TMPoly {γ β : Type*} (f : γ → β) (encA : γ ↪ List Bool) (encB : β ↪ List Bool) :
    Prop := MultiTapeTM.ComputableInPolyTime f encA encB

private instance : Inhabited RAMWriteEntry := ⟨⟨0, 0⟩⟩

/-! ### 1. Single-pass write-table and input-prefix lookups -/

section Lookups

/-- Single-pass `List.foldl` lookup of `target` in a sparse write table. -/
@[expose] def memTableLookup (target : ℕ) (ws : List RAMWriteEntry) : Option ℕ :=
  (ws.foldl (fun (st : ℕ × Option ℕ) (e : RAMWriteEntry) =>
    if e.addr == st.1 then (st.1, some e.val) else st) (target, none)).2

private theorem memTableLookup_foldl_eq (target : ℕ) :
    ∀ (l : List RAMWriteEntry) (acc : Option ℕ),
      RAMSparseSnapshot.writesStrictlySorted l = true →
      (l.foldl (fun (st : ℕ × Option ℕ) (e : RAMWriteEntry) =>
        if e.addr == st.1 then (st.1, some e.val) else st) (target, acc)).2 =
      ((l.find? fun e => decide (e.addr = target)).map RAMWriteEntry.val).or acc
  | [], _, _ => by simp
  | e :: t, acc, hso => by
    obtain ⟨ht_sort, hlt⟩ := writesStrictlySorted_tail hso
    rw [List.foldl_cons, List.find?_cons]
    by_cases hea : e.addr = target
    · subst hea
      have hbeq : (e.addr == e.addr) = true := beq_self_eq_true _
      have hnone : t.find? (fun x => decide (x.addr = e.addr)) = none := by
        rw [List.find?_eq_none]
        intro x hx
        have := hlt x hx
        simp [show x.addr ≠ e.addr by omega]
      simp only [hbeq, ↓reduceIte, decide_true, Option.map_some, Option.some_or]
      rw [memTableLookup_foldl_eq e.addr t (some e.val) ht_sort, hnone]
      rfl
    · have hbeq : (e.addr == target) = false := beq_eq_false_iff_ne.2 hea
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, decide_eq_false hea]
      exact memTableLookup_foldl_eq target t acc ht_sort

/-- On a strictly sorted write table, `memTableLookup` matches `List.find?`. -/
theorem memTableLookup_eq_of_strictlySorted (target : ℕ) (ws : List RAMWriteEntry)
    (hsort : RAMSparseSnapshot.writesStrictlySorted ws = true) :
    memTableLookup target ws =
      (ws.find? fun e => decide (e.addr = target)).map RAMWriteEntry.val := by
  simpa only [memTableLookup, Option.or_none] using memTableLookup_foldl_eq target ws none hsort

private theorem memTableLookup_foldl_inv (target M : ℕ) (xs : List RAMWriteEntry)
    (acc : Option ℕ) (hacc : (encOption encNat acc).length ≤ M + 1)
    (hxs : ∀ e ∈ xs, (encRAMWriteEntry e).length ≤ M) :
    (xs.foldl (fun (st : ℕ × Option ℕ) (e : RAMWriteEntry) =>
      if e.addr == st.1 then (st.1, some e.val) else st) (target, acc)).1 = target ∧
    (encOption encNat (xs.foldl (fun (st : ℕ × Option ℕ) (e : RAMWriteEntry) =>
      if e.addr == st.1 then (st.1, some e.val) else st) (target, acc)).2).length ≤ M + 1 := by
  induction xs generalizing acc with
  | nil => exact ⟨rfl, hacc⟩
  | cons e t ih =>
    rw [List.foldl_cons]
    split_ifs
    · have hv : (encOption encNat (some e.val)).length ≤ M + 1 := by
        have := hxs e List.mem_cons_self
        rw [encRAMWriteEntry_apply, encRAMWriteEntryFields, length_encProd] at this
        dsimp only at this
        enc_len
      exact ih (some e.val) hv fun x hx => hxs x (List.mem_cons_of_mem _ hx)
    · exact ih acc hacc fun x hx => hxs x (List.mem_cons_of_mem _ hx)

private theorem computableInO_memTableLookup :
    ∃ d : ℕ, TMCompO (fun q : ℕ × List RAMWriteEntry => memTableLookup q.1 q.2)
      (encProd encNat (encList encRAMWriteEntry)) (encOption encNat)
      (fun q => (encProd encNat (encList encRAMWriteEntry) q).length +
        (q.2.length + 1) * (q.1.size + listMax (fun e => (encRAMWriteEntry e).length) q.2 + 1) ^ d)
      (fun q => (encProd encNat (encList encRAMWriteEntry) q).length +
        (q.2.length + 1) * (q.1.size + listMax (fun e =>
          (encRAMWriteEntry e).length) q.2 + 1) ^ d) := by
  let encSt := encProd encNat (encOption encNat)
  let step : (ℕ × Option ℕ) × RAMWriteEntry → ℕ × Option ℕ :=
    fun (st, e) => if e.addr == st.1 then (st.1, some e.val) else st
  have hstep : TMPoly step (encProd encSt encRAMWriteEntry) encSt := by
    open MultiTapeTM.ComputableInPolyTime in
    have hs := fst encSt encRAMWriteEntry
    have he := snd encSt encRAMWriteEntry
    have ht := (fst encNat (encOption encNat)).comp hs
    have ha := encRAMWriteEntry_addr_polyTime he
    have hv := encRAMWriteEntry_val_polyTime he
    exact ((beq ha ht).ite' (ht.prod ((optionSome encNat).comp hv)) hs).of_enc_eq fun _ => rfl
  let encIn := encProd encNat (encList encRAMWriteEntry)
  let W (q : ℕ × List RAMWriteEntry) : ℕ :=
    q.1.size + listMax (fun e => (encRAMWriteEntry e).length) q.2 + 1
  have hinit0 : TMCompO (fun q : ℕ × List RAMWriteEntry => (q.1, (none : Option ℕ)))
      encIn encSt (fun q => (encIn q).length) (fun q => (encIn q).length) :=
    weaken_same (T' := fun q => (encIn q).length)
      ((MultiTapeTM.ComputableInOWithOutput.fst encNat _).prod
        (MultiTapeTM.ComputableInOWithOutput.const none))
      8 fun _ => by
        dsimp only [encIn]
        omega
  obtain ⟨d, _, hfold⟩ := listFoldl_inO_of_width (encG := encIn) (encA := encRAMWriteEntry)
    (encS := encSt) (fun q => (q.1, none)) Prod.snd step W
    (weaken_same hinit0 1 fun _ => by omega) (MultiTapeTM.ComputableInOWithOutput.snd encNat _)
    hstep 8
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
    obtain ⟨h1, h2⟩ := memTableLookup_foldl_inv q.1
      (listMax (fun e => (encRAMWriteEntry e).length) q.2) l none (by simp [encOption_none]) hl
    dsimp only [encSt, step]
    rw [length_encProd, h1, encNat_apply, Nat.size_eq_bits_len]
    dsimp only [W]
    omega
  exact ⟨d, ((MultiTapeTM.ComputableInOWithOutput.snd encNat (encOption encNat)).comp_linear
    hfold).of_enc_eq fun _ => rfl⟩

/-- Fold state for `prefixLookup`: current index, target index, and captured value. -/
private structure PrefixLookupState where
  idx : ℕ
  target : ℕ
  val : ℕ
  deriving DecidableEq

private instance : Inhabited PrefixLookupState := ⟨⟨0, 0, 0⟩⟩

private enc_structure encPrefixLookupState : PrefixLookupState where
  idx : encNat, target : encNat, val : encNat

/-- Input record for `prefixLookup`. -/
private structure PrefixLookupQuery where
  totalLen : ℕ
  addr : ℕ
  pref : List ℕ
  deriving DecidableEq

private enc_structure encPrefixLookupQuery : PrefixLookupQuery where
  totalLen : encNat, addr : encNat, pref : (encList encNat)

private def prefixLookupStep (p : PrefixLookupState × ℕ) : PrefixLookupState :=
  ⟨p.1.idx + 1, p.1.target, if p.1.idx == p.1.target then p.2 else p.1.val⟩

/-- Single-pass `List.foldl` implementation of `RAMSparseSnapshot.initMemOfPrefix`. -/
def prefixLookup (totalLen : ℕ) (pref : List ℕ) (addr : ℕ) : ℕ :=
  if addr == 0 then totalLen
  else (pref.foldl (fun st x => prefixLookupStep (st, x)) ⟨0, addr - 1, 0⟩).val

private theorem prefixLookup_foldl_eq :
    ∀ (l : List ℕ) (i t v : ℕ),
      (l.foldl (fun st x => prefixLookupStep (st, x)) ⟨i, t, v⟩).val =
        if i ≤ t then l.getD (t - i) v else v
  | [], i, t, v => by split_ifs <;> simp
  | x :: rest, i, t, v => by
    rw [List.foldl_cons, prefixLookupStep, prefixLookup_foldl_eq rest]
    by_cases hit : i = t
    · subst hit
      have hnot : ¬ (i + 1 ≤ i) := by omega
      simp [hnot]
    · have hbeq : (i == t) = false := beq_eq_false_iff_ne.2 hit
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      by_cases hle : i ≤ t
      · have hle' : i + 1 ≤ t := by omega
        have hsub : t - i = (t - (i + 1)) + 1 := by omega
        simp [hle, hle', hsub]
      · have hnot : ¬ (i + 1 ≤ t) := by omega
        simp [hle, hnot]

/-- `prefixLookup` agrees with `RAMSparseSnapshot.initMemOfPrefix` everywhere. -/
theorem prefixLookup_eq (totalLen : ℕ) (pref : List ℕ) (addr : ℕ) :
    prefixLookup totalLen pref addr = RAMSparseSnapshot.initMemOfPrefix totalLen pref addr := by
  cases addr with
  | zero => simp [prefixLookup, RAMSparseSnapshot.initMemOfPrefix]
  | succ j =>
    have hne : (j + 1 == 0) = false := beq_eq_false_iff_ne.2 (Nat.succ_ne_zero j)
    simp only [prefixLookup, hne, Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel,
      RAMSparseSnapshot.initMemOfPrefix]
    rw [prefixLookup_foldl_eq pref 0 j 0]
    simp

private theorem prefixLookup_foldl_bound (target M : ℕ) :
    ∀ (xs : List ℕ) (i v : ℕ), (encNat v).length ≤ M →
      (∀ x ∈ xs, (encNat x).length ≤ M) →
      (xs.foldl (fun s x => prefixLookupStep (s, x)) ⟨i, target, v⟩).idx = i + xs.length ∧
      (xs.foldl (fun s x => prefixLookupStep (s, x)) ⟨i, target, v⟩).target = target ∧
      (encNat (xs.foldl (fun s x => prefixLookupStep (s, x)) ⟨i, target, v⟩).val).length ≤ M
  | [], i, v, hv, _ => ⟨by simp, rfl, hv⟩
  | x :: t, i, v, hv, hxs => by
    rw [List.foldl_cons, prefixLookupStep]
    have hv' : (encNat (if (i == target) = true then x else v)).length ≤ M := by
      split_ifs
      · exact hxs x List.mem_cons_self
      · exact hv
    obtain ⟨a1, a2, a3⟩ := prefixLookup_foldl_bound target M t (i + 1) _ hv' fun y hy =>
      hxs y (List.mem_cons_of_mem _ hy)
    refine ⟨?_, a2, a3⟩
    simp only [List.length_cons]
    omega

private theorem computableInO_prefixLookup :
    ∃ d : ℕ, TMCompO (fun q : PrefixLookupQuery => prefixLookup q.totalLen q.pref q.addr)
      encPrefixLookupQuery encNat
      (fun q => (encPrefixLookupQuery q).length +
        (q.pref.length + 1) *
          (q.totalLen.size + q.addr.size + q.pref.length.size +
            listMax (fun v => (encNat v).length) q.pref + 1) ^ d)
      (fun q => (encPrefixLookupQuery q).length +
        (q.pref.length + 1) *
          (q.totalLen.size + q.addr.size + q.pref.length.size +
            listMax (fun v => (encNat v).length) q.pref + 1) ^ d) := by
  have hstep :
      TMPoly prefixLookupStep (encProd encPrefixLookupState encNat) encPrefixLookupState := by
    open MultiTapeTM.ComputableInPolyTime in
    have hs := fst encPrefixLookupState encNat
    have hx := snd encPrefixLookupState encNat
    have hi := encPrefixLookupState_idx_polyTime hs
    have ht := encPrefixLookupState_target_polyTime hs
    have hv := encPrefixLookupState_val_polyTime hs
    exact encPrefixLookupState_mk_polyTime (binary_add' hi (const 1)) ht ((beq hi ht).ite' hx hv)
  let W (q : PrefixLookupQuery) : ℕ :=
    q.totalLen.size + q.addr.size + q.pref.length.size +
      listMax (fun v => (encNat v).length) q.pref + 1
  have htot := encPrefixLookupQuery_totalLen_inO
  have hadr := encPrefixLookupQuery_addr_inO
  have hpref := encPrefixLookupQuery_pref_inO
  have hisZero : TMCompO (fun q : PrefixLookupQuery => q.addr == 0) encPrefixLookupQuery encBool
      (fun q => (encPrefixLookupQuery q).length) (fun q => (encPrefixLookupQuery q).length) :=
    (MultiTapeTM.ComputableInOWithOutput.natIsZero.comp_linear hadr).of_enc_eq fun _ =>
      congrArg encBool (by
        rw [Bool.eq_iff_iff]
        simp)
  have hzero : TMCompO (fun _ : PrefixLookupQuery => (0 : ℕ)) encPrefixLookupQuery encNat
      (fun q => (encPrefixLookupQuery q).length) (fun q => (encPrefixLookupQuery q).length) :=
    MultiTapeTM.ComputableInOWithOutput.const 0
  have hpred0 := MultiTapeTM.ComputableInOWithOutput.natPred.mono_le (fun _ => le_rfl)
    fun _ => Nat.le_self_pow two_ne_zero _
  have hinit : TMCompO (fun q : PrefixLookupQuery => (⟨0, q.addr - 1, 0⟩ : PrefixLookupState))
      encPrefixLookupQuery encPrefixLookupState
      (fun q => (encPrefixLookupQuery q).length + (W q) ^ 2)
      (fun q => (encPrefixLookupQuery q).length + (W q) ^ 2) :=
    (weaken_same (T' := fun q => (encPrefixLookupQuery q).length + (W q) ^ 2)
      (encPrefixLookupState_mk_inO hzero (hpred0.comp hadr) hzero) 16 fun q => by
        have hle : (encNat q.addr).length + 1 ≤ 2 * W q := by
          rw [encNat_apply, Nat.size_eq_bits_len]
          dsimp only [W]
          omega
        have := (Nat.pow_le_pow_left hle 2).trans_eq (mul_pow 2 (W q) 2)
        omega).of_enc_eq fun _ => rfl
  obtain ⟨d, _, hfold⟩ := listFoldl_inO_of_width (encG := encPrefixLookupQuery) (encA := encNat)
    (encS := encPrefixLookupState) (fun q => ⟨0, q.addr - 1, 0⟩) PrefixLookupQuery.pref
    prefixLookupStep W hinit hpref hstep 16
    (fun q => by
      dsimp only [W]
      omega)
    (fun q => by
      dsimp only [W]
      omega)
    (fun q => encPrefixLookupQuery_pref_length_le q) fun q l hl_len hl => by
    set M := listMax (fun v => (encNat v).length) q.pref
    obtain ⟨h1, h2, h3⟩ :=
      prefixLookup_foldl_bound (q.addr - 1) M l 0 0 (by simp [encNat_apply]) hl
    rw [encPrefixLookupState_apply, encPrefixLookupStateFields, length_encProd, length_encProd]
    dsimp only
    rw [h1, h2, Nat.zero_add, encNat_apply, Nat.size_eq_bits_len, encNat_apply,
      Nat.size_eq_bits_len]
    have := Nat.size_le_size hl_len
    have := Nat.size_le_size (Nat.sub_le q.addr 1)
    dsimp only [W]
    omega
  have hval := encPrefixLookupState_val_inO.comp_linear hfold
  refine ⟨d, (weaken_same (T' := fun q => (encPrefixLookupQuery q).length +
      (q.pref.length + 1) * (W q) ^ d)
    (hisZero.ite htot hval) 8 fun q => by
      split_ifs <;> omega).of_enc_eq fun _ => rfl⟩

end Lookups

/-! ### 2. `BlockSimState`, single-step transition, and `SimComp` combinators -/

/-- State maintained across single-step simulation of `RAMBlockLang`. -/
structure BlockSimState where
  /-- Whether all simulated steps so far succeeded within the word width and write set. -/
  ok : Bool
  /-- Word width `w`. -/
  w : ℕ
  /-- Logical input length stored at `mem[0]`. -/
  inputTotalLen : ℕ
  /-- Explicit nonzero prefix of input words. -/
  inputPrefix : List ℕ
  /-- Current program counter. -/
  pc : ℕ
  /-- Current register file stored as a list. -/
  regs : List ℕ
  /-- Current sparse write table (addresses matching `endSnap.writes`). -/
  memTable : List RAMWriteEntry
  deriving DecidableEq

instance : Inhabited BlockSimState := ⟨⟨false, 0, 0, [], 0, [], []⟩⟩

/-- Framed tuple encoding of `BlockSimState`. -/
enc_structure encBlockSimState : BlockSimState where
  ok : encBool, w : encNat, inputTotalLen : encNat, inputPrefix : (encList encNat),
  pc : encNat, regs : (encList encNat), memTable : (encList encRAMWriteEntry)

/-- Pure register-and-PC output of one step of `blockSimCore`. -/
structure BlockCoreOut where
  /-- Updated validity flag. -/
  ok : Bool
  /-- Updated program counter. -/
  pc : ℕ
  /-- Updated register file. -/
  regs : List ℕ
  deriving DecidableEq

private enc_structure encBlockCoreOut : BlockCoreOut where
  ok : encBool, pc : encNat, regs : (encList encNat)

/-- Pure register/PC transition core of `blockSimStep`, parameterized by the precomputed memory
load value `lookVal` and store-membership flag `hasStore`. -/
@[expose] def blockSimCore (prog : List FlatAddInstr) (st : BlockSimState)
    (lookVal : ℕ) (hasStore : Bool) : BlockCoreOut :=
  if !st.ok then ⟨false, st.pc, st.regs⟩
  else
    let ins := prog.getD st.pc faultFlatInstr
    let va := st.regs.getD ins.a 0
    let vb := st.regs.getD ins.b 0
    let vc := st.regs.getD ins.c 0
    match ins.tag with
    | 0 =>
      if decide (Fits st.w ins.b) then ⟨true, st.pc + 1, st.regs.set ins.a ins.b⟩
      else ⟨false, st.pc, st.regs⟩
    | 1 => ⟨true, st.pc + 1, st.regs.set ins.a vb⟩
    | 2 =>
      if decide (Fits st.w (vb + vc)) then
        ⟨true, st.pc + 1, st.regs.set ins.a (vb + vc)⟩
      else ⟨false, st.pc, st.regs⟩
    | 3 => ⟨true, st.pc + 1, st.regs.set ins.a (vb - vc)⟩
    | 4 => ⟨true, st.pc + 1, st.regs.set ins.a lookVal⟩
    | 5 =>
      if hasStore then ⟨true, st.pc + 1, st.regs⟩
      else ⟨false, st.pc, st.regs⟩
    | 6 => ⟨true, ins.a, st.regs⟩
    | 7 => ⟨true, if va == vb then ins.c else st.pc + 1, st.regs⟩
    | 8 => ⟨true, if decide (va < vb) then ins.c else st.pc + 1, st.regs⟩
    | _ => ⟨false, st.pc, st.regs⟩

/-- Single-step block simulator on a flat additive word-RAM program `prog`. -/
@[expose] def blockSimStep (prog : List FlatAddInstr) (st : BlockSimState) : BlockSimState :=
  let ins := prog.getD st.pc faultFlatInstr
  let va := st.regs.getD ins.a 0
  let vb := st.regs.getD ins.b 0
  let lookVal :=
      (memTableLookup vb st.memTable).getD (prefixLookup st.inputTotalLen st.inputPrefix vb)
  let hasStore := (memTableLookup va st.memTable).isSome
  let core := blockSimCore prog st lookVal hasStore
  let updMem :=
    if st.ok && (ins.tag == 5) && hasStore then
      st.memTable.map fun e => if e.addr == va then ⟨e.addr, vb⟩ else e
    else st.memTable
  ⟨core.ok, st.w, st.inputTotalLen, st.inputPrefix, core.pc, core.regs, updMem⟩

/-- Single-step width measure for `BlockSimState` (independent of `inputPrefix` and `memTable`
list lengths). -/
@[expose] def simWidth (st : BlockSimState) : ℕ :=
  st.w.size + st.inputTotalLen.size + st.pc.size + (encList encNat st.regs).length +
    st.inputPrefix.length.size + listMax (fun v => (encNat v).length) st.inputPrefix +
    listMax (fun e => (encRAMWriteEntry e).length) st.memTable + 1

/-- Quasilinear single-step time/space bound for `blockSimStep`. -/
abbrev simT (D : ℕ) (st : BlockSimState) : ℕ :=
  (encBlockSimState st).length +
    (st.inputPrefix.length + st.memTable.length + 1) * (simWidth st) ^ D

/-- Shorthand for `MultiTapeTM.ComputableInOWithOutput` under `encBlockSimState` and `simT`. -/
abbrev SimComp {β : Type} (f : BlockSimState → β) (encB : β ↪ List Bool) (D : ℕ) : Prop :=
  MultiTapeTM.ComputableInOWithOutput f encBlockSimState encB (simT D) (simT D)

/-! ### 3. Quasilinear complexity of `blockSimStep` -/

section BlockStepComplexity

/-- Input record for polynomial-time evaluation of `blockSimCore`. -/
private structure BlockCoreIn where
  ok : Bool
  w : ℕ
  pc : ℕ
  regs : List ℕ
  lookVal : ℕ
  hasStore : Bool
  deriving DecidableEq

private enc_structure encBlockCoreIn : BlockCoreIn where
  ok : encBool, w : encNat, pc : encNat, regs : (encList encNat),
  lookVal : encNat, hasStore : encBool

/-- Decoded current instruction tag and first two register operands. -/
private structure BlockOperands where
  tag : ℕ
  va : ℕ
  vb : ℕ
  deriving DecidableEq

private enc_structure encBlockOperands : BlockOperands where
  tag : encNat, va : encNat, vb : encNat

private def blockSimOperands (prog : List FlatAddInstr) (st : BlockSimState) : BlockOperands :=
  let ins := prog.getD st.pc faultFlatInstr
  ⟨ins.tag, st.regs.getD ins.a 0, st.regs.getD ins.b 0⟩

private def blockSimUpdMem (prog : List FlatAddInstr) (st : BlockSimState) : List RAMWriteEntry :=
  let ins := prog.getD st.pc faultFlatInstr
  st.memTable.map fun e =>
    if e.addr == st.regs.getD ins.a 0 then ⟨e.addr, st.regs.getD ins.b 0⟩ else e

private theorem progGetD_polyTime (prog : List FlatAddInstr) :
    TMPoly (fun pc : ℕ => prog.getD pc faultFlatInstr) encNat encFlatAddInstr := by
  open MultiTapeTM.ComputableInPolyTime in
  exact listGetD_binary (encA := encFlatAddInstr) (encL := encList encFlatAddInstr)
    faultFlatInstr (const prog) id'

private theorem tagDispatch_eq {α : Type} (b : Bool) (t : ℕ)
    (a0 a1 a2 a3 a4 a5 a6 a7 a8 af : α) :
    (if !b then af else
      match t with
      | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | 4 => a4
      | 5 => a5 | 6 => a6 | 7 => a7 | 8 => a8 | _ => af) =
    if (!b) = true then af else
      if (t == 0) = true then a0 else if (t == 1) = true then a1 else
      if (t == 2) = true then a2 else if (t == 3) = true then a3 else
      if (t == 4) = true then a4 else if (t == 5) = true then a5 else
      if (t == 6) = true then a6 else if (t == 7) = true then a7 else
      if (t == 8) = true then a8 else af := by
  cases b
  · rfl
  · rcases t with _ | _ | _ | _ | _ | _ | _ | _ | _ | n
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · simp

private theorem blockSimCore_polyTime (prog : List FlatAddInstr) :
    TMPoly (fun q : BlockCoreIn =>
      blockSimCore prog ⟨q.ok, q.w, 0, [], q.pc, q.regs, []⟩ q.lookVal q.hasStore)
      encBlockCoreIn encBlockCoreOut := by
  open MultiTapeTM.ComputableInPolyTime in
  have hok := encBlockCoreIn_ok_polyTime id'
  have hw := encBlockCoreIn_w_polyTime id'
  have hpc := encBlockCoreIn_pc_polyTime id'
  have hregs := encBlockCoreIn_regs_polyTime id'
  have hlook := encBlockCoreIn_lookVal_polyTime id'
  have hhas := encBlockCoreIn_hasStore_polyTime id'
  have hins := (progGetD_polyTime prog).comp hpc
  have htag := encFlatAddInstr_tag_polyTime hins
  have ha := encFlatAddInstr_a_polyTime hins
  have hb := encFlatAddInstr_b_polyTime hins
  have hc := encFlatAddInstr_c_polyTime hins
  have hva := listGetD_binary (encA := encNat) (encL := encList encNat) 0 hregs ha
  have hvb := listGetD_binary (encA := encNat) (encL := encList encNat) 0 hregs hb
  have hvc := listGetD_binary (encA := encNat) (encL := encList encNat) 0 hregs hc
  have hpc1 := binary_add' hpc (const 1)
  have hF : TMPoly (fun _ : BlockCoreIn => false) encBlockCoreIn encBool := const false
  have hT : TMPoly (fun _ : BlockCoreIn => true) encBlockCoreIn encBool := const true
  have hfail := encBlockCoreOut_mk_polyTime hF hpc hregs
  have h0 := (nat_fits_polyTime hw hb).ite'
    (encBlockCoreOut_mk_polyTime hT hpc1 (listSet_polyTime.comp (hregs.prod (ha.prod hb)))) hfail
  have h1 := encBlockCoreOut_mk_polyTime hT hpc1 (listSet_polyTime.comp (hregs.prod (ha.prod hvb)))
  have hadd := binary_add' hvb hvc
  have h2 := (nat_fits_polyTime hw hadd).ite'
    (encBlockCoreOut_mk_polyTime hT hpc1 (listSet_polyTime.comp (hregs.prod (ha.prod hadd)))) hfail
  have hsub := binary_sub' hvb hvc
  have h3 := encBlockCoreOut_mk_polyTime hT hpc1 (listSet_polyTime.comp (hregs.prod (ha.prod hsub)))
  have h4 := encBlockCoreOut_mk_polyTime hT hpc1
    (listSet_polyTime.comp (hregs.prod (ha.prod hlook)))
  have h5 := hhas.ite' (encBlockCoreOut_mk_polyTime hT hpc1 hregs) hfail
  have h6 := encBlockCoreOut_mk_polyTime hT ha hregs
  have h7 := encBlockCoreOut_mk_polyTime hT ((beq hva hvb).ite' hc hpc1) hregs
  have h8 := encBlockCoreOut_mk_polyTime hT ((binary_lt' hva hvb).ite' hc hpc1) hregs
  have hbody := (beq htag (const 0)).ite' h0 <|
    (beq htag (const 1)).ite' h1 <|
    (beq htag (const 2)).ite' h2 <|
    (beq htag (const 3)).ite' h3 <|
    (beq htag (const 4)).ite' h4 <|
    (beq htag (const 5)).ite' h5 <|
    (beq htag (const 6)).ite' h6 <|
    (beq htag (const 7)).ite' h7 <|
    (beq htag (const 8)).ite' h8 hfail
  exact ((bool_not.comp hok).ite' hfail hbody).of_enc_eq fun q => congrArg encBlockCoreOut (by
    dsimp only [Function.comp_apply, blockSimCore]
    exact tagDispatch_eq q.ok (prog.getD q.pc faultFlatInstr).tag _ _ _ _ _ _ _ _ _ _)

private theorem simWidth_pos (st : BlockSimState) : 1 ≤ simWidth st := by
  unfold simWidth
  omega

private theorem simT_mono {d D : ℕ} (h : d ≤ D) (st : BlockSimState) : simT d st ≤ simT D st :=
  Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (simWidth_pos st) h)) _

private theorem sim_of_lin {β : Type} {encB : β ↪ List Bool} {f : BlockSimState → β} {D : ℕ}
    (hf : TMCompO f encBlockSimState encB
      (fun st => (encBlockSimState st).length) (fun st => (encBlockSimState st).length)) :
    SimComp f encB D :=
  weaken_same hf 1 fun _ => by
    dsimp only [simT]
    omega

private theorem sim_lift {β : Type} {encB : β ↪ List Bool} {f : BlockSimState → β} {d D : ℕ}
    (h : d ≤ D) (hf : SimComp f encB d) : SimComp f encB D :=
  weaken_same hf 1 fun st => by
    have := simT_mono h st
    omega

private theorem sim_prod {β γ : Type} {encB : β ↪ List Bool} {encC : γ ↪ List Bool}
    {f : BlockSimState → β} {g : BlockSimState → γ} {D : ℕ}
    (hf : SimComp f encB D) (hg : SimComp g encC D) :
    SimComp (fun st => (f st, g st)) (encProd encB encC) D :=
  weaken_same (hf.prod hg) 4 fun _ => by omega

private theorem sim_ite {β : Type} {encB : β ↪ List Bool}
    {c : BlockSimState → Bool} {f g : BlockSimState → β} {D : ℕ}
    (hc : SimComp c encBool D) (hf : SimComp f encB D) (hg : SimComp g encB D) :
    SimComp (fun st => if c st then f st else g st) encB D :=
  weaken_same (hc.ite hf hg) 8 fun st => by
    dsimp only [simT]
    split_ifs <;> omega

private theorem sim_and {f g : BlockSimState → Bool} {D : ℕ}
    (hf : SimComp f encBool D) (hg : SimComp g encBool D) :
    SimComp (fun st => f st && g st) encBool D :=
  ((ComputableInDegree.of_finite (encIn := encProd encBool encBool) (encMid := encBool)
    fun p : Bool × Bool => p.1 && p.2).inO_one.comp_linear (sim_prod hf hg)).of_enc_eq fun _ => rfl

private theorem sim_comp_pow {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {f : α → β} {g : BlockSimState → α} {T_f : α → ℕ} {w_f : BlockSimState → ℕ}
    {D d D' C K_w c_l : ℕ}
    (hD' : 1 ≤ D') (hC : 1 ≤ C) (hDD' : D ≤ D') (hdD' : d ≤ D')
    (hf : TMCompO f encA encB T_f T_f) (hg : SimComp g encA D)
    (hTf : ∀ st, T_f (g st) ≤
      (encA (g st)).length + (st.inputPrefix.length + st.memTable.length + 1) * (w_f st) ^ d)
    (hlen : ∀ st, (encA (g st)).length ≤ K_w * simWidth st + (encBlockSimState st).length + c_l)
    (hw_f : ∀ st, w_f st ≤ C * simWidth st) :
    SimComp (fun st => f (g st)) encB D' :=
  comp_of_pow_budget (T := simT) (len := fun st => st.inputPrefix.length + st.memTable.length)
    (W := simWidth) (c_n := 1) (K_l := K_w + 1) (c_l := c_l)
    hC simWidth_pos hdD' (simT_mono hDD') (fun _ => Nat.le_add_left _ _) hf hg
    (by simpa only [one_mul] using hTf)
    (fun st => by
      have h1 := hlen st
      have hW_T : simWidth st ≤ simT D' st :=
        ((Nat.le_self_pow (by omega : D' ≠ 0) _).trans
          (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))).trans (Nat.le_add_left _ _)
      have h2 := Nat.mul_le_mul_left K_w hW_T
      have h3 : (encBlockSimState st).length ≤ simT D' st := Nat.le_add_right _ _
      have h4 : (K_w + 1) * simT D' st = K_w * simT D' st + simT D' st := by ring
      omega)
    hw_f

private theorem sim_poly_of_W {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {g : BlockSimState → α} {h : α → β} {D K : ℕ}
    (hg : SimComp g encA D) (hK : 1 ≤ K) (hbd : ∀ st, (encA (g st)).length + 1 ≤ K * simWidth st)
    (hh : TMPoly h encA encB) :
    ∃ d, SimComp (fun st => h (g st)) encB (max D d) := by
  obtain ⟨d, _, hdeg⟩ := hh.exists_degree
  refine ⟨d, comp_of_pow_budget (T := simT)
    (len := fun st => st.inputPrefix.length + st.memTable.length) (W := simWidth)
    (e_f := fun _ => 0) (w_f := fun st => (encA (g st)).length + 1)
    (C := K) (c_n := 1) (K_l := 0) (c_l := 0)
    hK simWidth_pos (le_max_right D d) (simT_mono (le_max_left D d))
    (fun _ => Nat.le_add_left _ _) hdeg.inO hg (fun st => ?_) (fun _ => Nat.zero_le _) hbd⟩
  have hle : ((encA (g st)).length + 1) ^ d ≤
      (st.inputPrefix.length + st.memTable.length + 1) * ((encA (g st)).length + 1) ^ d :=
    Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  simpa only [zero_add, one_mul] using hle

private theorem blockSim_small_inO (prog : List FlatAddInstr) :
    ∃ D K : ℕ, 2 ≤ D ∧ 1 ≤ K ∧
      SimComp (blockSimOperands prog) encBlockOperands D ∧
      ∀ st : BlockSimState,
        (encNat (blockSimOperands prog st).tag).length +
          (encNat (blockSimOperands prog st).va).length +
          (encNat (blockSimOperands prog st).vb).length ≤ K * simWidth st := by
  have hsmall_poly : TMPoly (fun p : ℕ × List ℕ =>
      let ins := prog.getD p.1 faultFlatInstr
      (⟨ins.tag, p.2.getD ins.a 0, p.2.getD ins.b 0⟩ : BlockOperands))
      (encProd encNat (encList encNat)) encBlockOperands := by
    open MultiTapeTM.ComputableInPolyTime in
    have hp := fst encNat (encList encNat)
    have hr := snd encNat (encList encNat)
    have hins := (progGetD_polyTime prog).comp hp
    exact encBlockOperands_mk_polyTime
      (encFlatAddInstr_tag_polyTime hins)
      (listGetD_binary (encA := encNat) (encL := encList encNat) 0 hr
        (encFlatAddInstr_a_polyTime hins))
      (listGetD_binary (encA := encNat) (encL := encList encNat) 0 hr
        (encFlatAddInstr_b_polyTime hins))
  obtain ⟨d, hsm⟩ := sim_poly_of_W (D := 2) (K := 4)
    (sim_prod (sim_of_lin encBlockSimState_pc_inO) (sim_of_lin encBlockSimState_regs_inO))
    (by decide) (fun st => by
      rw [length_encProd, encNat_apply, Nat.size_eq_bits_len]
      dsimp only [simWidth]
      omega) hsmall_poly
  let K_prog := max (listMax (fun ins => (encNat ins.tag).length) prog) 8 + 4
  refine ⟨max 2 d, K_prog + 4, le_max_left _ _, by omega, hsm.of_enc_eq fun _ => rfl, fun st => ?_⟩
  dsimp only [blockSimOperands]
  set ins := prog.getD st.pc faultFlatInstr
  have ht_l : (encNat ins.tag).length ≤ K_prog := by
    dsimp only [ins]
    rw [List.getD_eq_getElem?_getD]
    cases hget : prog[st.pc]? with
    | none =>
      simp only [Option.getD_none, faultFlatInstr]
      have : (encNat 10).length = 4 := by decide
      dsimp only [K_prog]
      omega
    | some e =>
      simp only [Option.getD_some]
      have h1 := le_listMax (f := fun ins => (encNat ins.tag).length) (List.mem_of_getElem? hget)
      dsimp only [K_prog]
      omega
  have hget_le : ∀ idx : ℕ, (encNat (st.regs.getD idx 0)).length ≤
      (encList encNat st.regs).length := fun idx => by
    rw [List.getD_eq_getElem?_getD]
    cases hg : st.regs[idx]? with
    | none => simp [encNat_apply]
    | some v =>
      simp only [Option.getD_some]
      exact (le_listMax (f := fun v => (encNat v).length) (List.mem_of_getElem? hg)).trans
        (listMax_enc_le_encList encNat st.regs)
  have h1 := hget_le ins.a
  have h2 := hget_le ins.b
  have hW_reg : (encList encNat st.regs).length ≤ simWidth st := by
    unfold simWidth
    omega
  have hKP : K_prog ≤ K_prog * simWidth st := Nat.le_mul_of_pos_right _ (simWidth_pos st)
  have hexp : (K_prog + 4) * simWidth st = K_prog * simWidth st + 4 * simWidth st := by ring
  omega

private theorem blockSim_memLookup_inO {D K : ℕ} (hD : 2 ≤ D) {key : BlockSimState → ℕ}
    (hkey : SimComp key encNat D) (hbd : ∀ st, (encNat (key st)).length ≤ K * simWidth st) :
    ∃ D', D ≤ D' ∧
      SimComp (fun st => memTableLookup (key st) st.memTable) (encOption encNat) D' := by
  obtain ⟨d_ml, hml⟩ := computableInO_memTableLookup
  refine ⟨max D d_ml, le_max_left _ _, sim_comp_pow
    (f := fun p : ℕ × List RAMWriteEntry => memTableLookup p.1 p.2)
    (C := K + 2) (K_w := 2 * K) (c_l := 1)
    (by omega) (by omega) le_rfl (le_max_right D d_ml) hml
    (sim_prod (sim_lift (le_max_left D d_ml) hkey) (sim_of_lin encBlockSimState_memTable_inO))
    (fun st => Nat.add_le_add_left (Nat.mul_le_mul_right _ (by
      dsimp only
      omega)) _)
    (fun st => by
      rw [length_encProd]
      dsimp only
      have := encBlockSimState_memTable_length_le st
      have := hbd st
      nlinarith)
    (fun st => by
      have hkey_sz : (key st).size ≤ K * simWidth st := by
        rw [← Nat.size_eq_bits_len, ← encNat_apply]
        exact hbd st
      have hlm : listMax (fun e => (encRAMWriteEntry e).length) st.memTable ≤ simWidth st := by
        unfold simWidth
        omega
      nlinarith [simWidth_pos st])⟩

private theorem blockSim_prefixLookup_inO {D K : ℕ} (hD : 2 ≤ D) {key : BlockSimState → ℕ}
    (hkey : SimComp key encNat D) (hbd : ∀ st, (encNat (key st)).length ≤ K * simWidth st) :
    ∃ D', D ≤ D' ∧
      SimComp (fun st => prefixLookup st.inputTotalLen st.inputPrefix (key st)) encNat D' := by
  obtain ⟨d_pl, hpl⟩ := computableInO_prefixLookup
  let D' := max D d_pl
  have hq : SimComp (fun st => (⟨st.inputTotalLen, key st, st.inputPrefix⟩ : PrefixLookupQuery))
      encPrefixLookupQuery D' :=
    weaken_same (T' := simT D')
      (encPrefixLookupQuery_mk_inO (sim_of_lin (D := D') encBlockSimState_inputTotalLen_inO)
        (sim_lift (D := D') (le_max_left D d_pl) hkey)
        (sim_of_lin (D := D') encBlockSimState_inputPrefix_inO))
      8 fun _ => by omega
  refine ⟨D', le_max_left _ _, sim_comp_pow (C := K + 2) (K_w := 2 * K + 4) (c_l := 4)
    ((by omega : 1 ≤ D).trans (le_max_left D d_pl))
    (by omega) le_rfl (le_max_right D d_pl) hpl hq
    (fun st => Nat.add_le_add_left (Nat.mul_le_mul_right _ (by
      dsimp only
      omega)) _)
    (fun st => by
      rw [encPrefixLookupQuery_apply, encPrefixLookupQueryFields, length_encProd, length_encProd]
      dsimp only
      rw [encNat_apply, Nat.size_eq_bits_len]
      have := encBlockSimState_inputPrefix_length_le st
      have := hbd st
      have : st.inputTotalLen.size ≤ simWidth st := by
        unfold simWidth
        omega
      nlinarith)
    (fun st => by
      dsimp only
      have hkey_sz : (key st).size ≤ K * simWidth st := by
        rw [← Nat.size_eq_bits_len, ← encNat_apply]
        exact hbd st
      have hrest : st.inputTotalLen.size + st.inputPrefix.length.size +
          listMax (fun v => (encNat v).length) st.inputPrefix + 1 ≤ simWidth st := by
        unfold simWidth
        omega
      nlinarith [simWidth_pos st])⟩

private theorem blockSim_memTableLookup_len_le (st : BlockSimState) (key : ℕ) :
    (encOption encNat (memTableLookup key st.memTable)).length ≤ simWidth st :=
  ((memTableLookup_foldl_inv key (listMax (fun e => (encRAMWriteEntry e).length) st.memTable)
      st.memTable none (by simp [encOption_none]) fun e he =>
        le_listMax (f := fun e => (encRAMWriteEntry e).length) he).2).trans (by
      unfold simWidth
      omega)

private theorem blockSim_updMem_inO (prog : List FlatAddInstr) {D0 K_sm : ℕ}
    (h2_D0 : 2 ≤ D0) (hK1 : 1 ≤ K_sm)
    (hvab : SimComp (fun st =>
      ((blockSimOperands prog st).va, (blockSimOperands prog st).vb)) (encProd encNat encNat) D0)
    (hKsm : ∀ st : BlockSimState,
      (encNat (blockSimOperands prog st).tag).length +
        (encNat (blockSimOperands prog st).va).length +
        (encNat (blockSimOperands prog st).vb).length ≤ K_sm * simWidth st) :
    ∃ D, D0 ≤ D ∧ SimComp (blockSimUpdMem prog) (encList encRAMWriteEntry) D := by
  have hupdStep : TMPoly (fun ((k, v), e) =>
      if e.addr == k then (⟨e.addr, v⟩ : RAMWriteEntry) else e)
      (encProd (encProd encNat encNat) encRAMWriteEntry) encRAMWriteEntry := by
    open MultiTapeTM.ComputableInPolyTime in
    have hkv := fst (encProd encNat encNat) encRAMWriteEntry
    have he := snd (encProd encNat encNat) encRAMWriteEntry
    have ha := encRAMWriteEntry_addr_polyTime he
    exact (beq ha ((fst encNat encNat).comp hkv)).ite'
      (encRAMWriteEntry_mk_polyTime ha ((snd encNat encNat).comp hkv)) he
  obtain ⟨d_upd, hupdMap⟩ := computableInO_streamMapWith _ hupdStep
  have hkv : ∀ st : BlockSimState,
      (encProd encNat encNat
        ((blockSimOperands prog st).va, (blockSimOperands prog st).vb)).length ≤
        2 * (K_sm * simWidth st) + 1 := fun st => by
    rw [length_encProd]
    dsimp only
    have := hKsm st
    omega
  refine ⟨max D0 d_upd, le_max_left _ _, (sim_comp_pow (C := 4 * K_sm + 4) (K_w := 4 * K_sm)
    (c_l := 4) (by omega) (by omega) le_rfl (le_max_right D0 d_upd) hupdMap
    (sim_prod (sim_lift (le_max_left D0 d_upd) hvab) (sim_of_lin encBlockSimState_memTable_inO))
    (fun st => Nat.add_le_add_left (Nat.mul_le_mul_right _ (by
      dsimp only
      omega)) _)
    (fun st => by
      rw [length_encProd]
      dsimp only
      have := encBlockSimState_memTable_length_le st
      have := hkv st
      nlinarith)
    (fun st => by
      dsimp only
      have hlm : listMax (fun e => (encRAMWriteEntry e).length) st.memTable ≤ simWidth st := by
        unfold simWidth
        omega
      have := hkv st
      nlinarith [simWidth_pos st])).of_enc_eq fun _ => rfl⟩

private theorem blockSim_lookVal_len_le (st : BlockSimState) (key : ℕ) :
    (encNat ((memTableLookup key st.memTable).getD
      (prefixLookup st.inputTotalLen st.inputPrefix key))).length ≤ simWidth st := by
  have hml := blockSim_memTableLookup_len_le st key
  cases hopt : memTableLookup key st.memTable with
  | some v =>
    simp only [Option.getD_some]
    rw [hopt, encOption_some, List.length_cons] at hml
    omega
  | none =>
    simp only [Option.getD_none, prefixLookup_eq]
    cases key with
    | zero =>
      simp only [RAMSparseSnapshot.initMemOfPrefix, encNat_apply, Nat.size_eq_bits_len]
      unfold simWidth
      omega
    | succ j =>
      simp only [RAMSparseSnapshot.initMemOfPrefix, List.getD_eq_getElem?_getD]
      cases hg : st.inputPrefix[j]? with
      | none => simp [encNat_apply]
      | some v =>
        simp only [Option.getD_some]
        exact (le_listMax (f := fun v => (encNat v).length) (List.mem_of_getElem? hg)).trans (by
          unfold simWidth
          omega)

/-- Single-step block simulation `blockSimStep prog` is computable in quasilinear `SimComp` time
and space. -/
theorem computableInO_blockSimStep (prog : List FlatAddInstr) :
    ∃ d : ℕ, SimComp (blockSimStep prog) encBlockSimState d := by
  -- Phase 1: Decode current instruction operands and perform table/prefix lookups.
  obtain ⟨D0, K_sm, h2_D0, hK1, hsm, hKsm⟩ := blockSim_small_inO prog
  have htag := encBlockOperands_tag_inO.comp_linear hsm
  have hva := encBlockOperands_va_inO.comp_linear hsm
  have hvb := encBlockOperands_vb_inO.comp_linear hsm
  have hvab := sim_prod hva hvb
  obtain ⟨D1, _, hlookMem⟩ := blockSim_memLookup_inO (K := K_sm) h2_D0 hvb
    fun st => (Nat.le_add_left _ _).trans (hKsm st)
  obtain ⟨D2, _, hlookPref⟩ := blockSim_prefixLookup_inO (K := K_sm) h2_D0 hvb
    fun st => (Nat.le_add_left _ _).trans (hKsm st)
  obtain ⟨D3, _, hstoreLook⟩ := blockSim_memLookup_inO (K := K_sm) h2_D0 hva
    fun st => ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)).trans (hKsm st)
  let D4 := max (max D1 D2) D3
  have hlookMem4 : SimComp _ (encOption encNat) D4 :=
    sim_lift (le_trans (le_max_left _ _) (le_max_left _ _)) hlookMem
  have hlookVal : SimComp (fun st =>
      (memTableLookup (blockSimOperands prog st).vb st.memTable).getD
        (prefixLookup st.inputTotalLen st.inputPrefix (blockSimOperands prog st).vb)) encNat D4 :=
    (sim_ite ((ComputableInDegree.isSome encNat).inO_one.comp_linear hlookMem4)
      ((ComputableInDegree.getD (enc₁ := encNat) (enc := encOption encNat) 0).inO_one.comp_linear
        hlookMem4) (sim_lift (le_trans (le_max_right _ _) (le_max_left _ _)) hlookPref)).of_enc_eq
      fun st => congrArg encNat (by
        dsimp only [Function.comp_apply]
        have hopt (o : Option ℕ) (d : ℕ) : o.getD d = if o.isSome = true then o.getD 0 else d := by
          cases o <;> rfl
        exact hopt _ _)
  have hhasStore := (ComputableInDegree.isSome encNat).inO_one.comp_linear
    (sim_lift (D := D4) (le_max_right _ _) hstoreLook)
  -- Phase 2: Evaluate `blockSimCore` and conditional `memTable` update.
  have hcoreIn : SimComp (fun st =>
      (⟨st.ok, st.w, st.pc, st.regs,
        (memTableLookup (blockSimOperands prog st).vb st.memTable).getD
          (prefixLookup st.inputTotalLen st.inputPrefix (blockSimOperands prog st).vb),
        (memTableLookup (blockSimOperands prog st).va st.memTable).isSome⟩ : BlockCoreIn))
      encBlockCoreIn D4 :=
    weaken_same (T' := simT D4)
      (encBlockCoreIn_mk_inO (sim_of_lin (D := D4) encBlockSimState_ok_inO)
        (sim_of_lin (D := D4) encBlockSimState_w_inO)
        (sim_of_lin (D := D4) encBlockSimState_pc_inO)
        (sim_of_lin (D := D4) encBlockSimState_regs_inO) hlookVal hhasStore)
      8 fun _ => by omega
  obtain ⟨d_core, hcore⟩ := sim_poly_of_W (K := 32) hcoreIn (by decide) (fun st => by
    rw [encBlockCoreIn_apply, encBlockCoreInFields, length_encProd, length_encProd,
      length_encProd, length_encProd, length_encProd]
    dsimp only [Function.comp_apply, blockSimOperands]
    have := encBool_length_le_two st.ok
    have := encBool_length_le_two
      (memTableLookup (st.regs.getD (prog.getD st.pc faultFlatInstr).a 0) st.memTable).isSome
    have := blockSim_lookVal_len_le st (st.regs.getD (prog.getD st.pc faultFlatInstr).b 0)
    rw [encNat_apply, Nat.size_eq_bits_len, encNat_apply, Nat.size_eq_bits_len]
    unfold simWidth at *
    omega) (blockSimCore_polyTime prog)
  obtain ⟨D_upd, _, hupdCall0⟩ := blockSim_updMem_inO prog h2_D0 hK1 hvab hKsm
  obtain ⟨d_t5, ht5⟩ := sim_poly_of_W (K := K_sm + 1) htag (by omega)
    (fun st => by
      dsimp only [Function.comp_apply]
      have := hKsm st
      have := simWidth_pos st
      nlinarith)
    (by polytime : MultiTapeTM.ComputableInPolyTime (fun x : ℕ => x == 5) encNat encBool)
  -- Phase 3: Reassemble the next `BlockSimState`.
  let D := max (max D4 d_core) (max D_upd (max D0 d_t5))
  have hcore_D : SimComp _ encBlockCoreOut D := sim_lift (D := D) (le_max_left _ _) hcore
  have hcondUpd : SimComp _ encBool D := sim_and
    (sim_and (sim_of_lin encBlockSimState_ok_inO)
      (sim_lift (D := D) (le_trans (le_max_right _ _) (le_max_right _ _)) ht5))
    (sim_lift (D := D) (le_trans (le_max_left _ _) (le_max_left _ _)) hhasStore)
  have hupdMem := sim_ite hcondUpd
    (sim_lift (D := D) (le_trans (le_max_left _ _) (le_max_right _ _)) hupdCall0)
    (sim_of_lin (D := D) encBlockSimState_memTable_inO)
  have hres := encBlockSimState_mk_inO
    (encBlockCoreOut_ok_inO.comp_linear hcore_D)
    (sim_of_lin (D := D) encBlockSimState_w_inO)
    (sim_of_lin (D := D) encBlockSimState_inputTotalLen_inO)
    (sim_of_lin (D := D) encBlockSimState_inputPrefix_inO)
    (encBlockCoreOut_pc_inO.comp_linear hcore_D)
    (encBlockCoreOut_regs_inO.comp_linear hcore_D)
    hupdMem
  exact ⟨D, (weaken_same hres 16 fun _ => by omega).of_enc_eq fun st =>
    congrArg encBlockSimState (by
      dsimp only [Function.comp_apply, blockSimStep, blockSimOperands, blockSimUpdMem]
      rfl)⟩

end BlockStepComplexity

end Cslib.WordRAM
