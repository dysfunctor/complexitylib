/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeLocalCompactCompile
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeFreeDiagramWindow
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeDirectoryReceivedTape
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativePolyTimeProcessor
public import CslibFrontier.Computability.WordRAM.Trace.JobSegmentIssuer
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option

/-!
# Fixed private polynomial-time processor for compact local jobs

This module packages the full local verdict of a compressed butterfly terminal vertex into a
single fixed-before-`n` private signed processor (`exists_localProcessor`):

* `LocalJobBase` stores the `(lam, b)`-dependent static job prefix (`root`, binary `clockBin`
  and `capBin`, unary `qDir`, `CompactHead`, `OwnerConsts`, and owner `seeds`).
* `LocalJobLane` stores the `(b, s)`-dependent lane data (`shift` and optional binary-`count`
  `FreeWindowParams` for cursor-zero owners). Encoding `FreeWindowParams.count` in binary
  (`eFreeWindowParamsBin`) and lifting it inside the private processor via `cappedValue 10`
  keeps every cursor-zero bucket's header `O(w)` bits so the sum over all `2 ^ h` buckets fits
  well beneath `small`.
* `eLocalJob` matches `SegmentIssuer.Segments.bits` bit-for-bit (`localJobSegments_bits`), so
  the public segment issuer emits valid encoded `LocalJob` words directly.
* `DirectoryTape.parseBlocks` is certified polynomial-time for any fixed block count `k` by
  capping each slice length by the remaining buffer length (`parseBlocks_polyTime`).
* `exists_localProcessor` applies `exists_processor_of_polyTime` once, before `n`, `ε`, `ρ`, or
  `m` are chosen, producing a single fixed `(c_loc, d_loc, P_loc)`.
-/

@[expose] public section

namespace Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob

open Turing Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime Universal
open Cslib.WordRAM Cslib.WordRAM.RegisterTrace Cslib.WordRAM.RegisterTrace.BinaryChoice
open Cslib.WordRAM.RegisterTrace.Compiler
open Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.NativeWeightedBucket
open Cslib.WordRAM.RegisterTrace.Jobs
open Cslib.WordRAM.Probe.NativeTraceCheck
open Cslib.Circuits.Frontier.ShrinkPacking
open Cslib.Circuits.Frontier.ShrinkPacking.Recipe
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane

/-! ### Binary-count encoding of `FreeWindowParams` -/

/-- Binary-`count` encoding of `FreeWindowParams`, avoiding `2 ^ low` unary bits per bucket. -/
enc_structure eFreeWindowParamsBin : FreeWindowParams where
  w : encUnary, n : encNat, t : encNat, pc : encNat, origStartRow : (encList encNat),
  adviceLen : encNat, R : encNat, sz : encNat, wc : encUnary, first : encNat, count : encNat,
  baseL : encNat, addrsL : (encList encNat), valsL : (encList encNat),
  baseG : encNat, addrsG : (encList encNat), valsG : (encList encNat),
  querySlice : (encList encNat)

/-- Replace `x.count` with `cappedValue 10 root x.count` so unary decoding stays polynomial-time
in `root` while remaining exact whenever `x.count ≤ root ^ 10`. -/
def capWindowCount (root : ℕ) (x : FreeWindowParams) : FreeWindowParams :=
  { x with count := cappedValue 10 root x.count }

theorem capWindowCount_eq {root : ℕ} {x : FreeWindowParams} (h : x.count ≤ root ^ 10) :
    capWindowCount root x = x := by
  cases x
  simp only [capWindowCount, cappedValue_eq h]

theorem computableInPolyTime_capWindowCount :
    ComputableInPolyTime (fun p : ℕ × FreeWindowParams => capWindowCount p.1 p.2)
      (encProd encUnary eFreeWindowParamsBin) eFreeWindowParams := by
  have hroot := fst encUnary eFreeWindowParamsBin
  have hx := snd encUnary eFreeWindowParamsBin
  exact eFreeWindowParams_mk_polyTime
    (eFreeWindowParamsBin_w_polyTime hx)
    (eFreeWindowParamsBin_n_polyTime hx)
    (eFreeWindowParamsBin_t_polyTime hx)
    (eFreeWindowParamsBin_pc_polyTime hx)
    (eFreeWindowParamsBin_origStartRow_polyTime hx)
    (eFreeWindowParamsBin_adviceLen_polyTime hx)
    (eFreeWindowParamsBin_R_polyTime hx)
    (eFreeWindowParamsBin_sz_polyTime hx)
    (eFreeWindowParamsBin_wc_polyTime hx)
    (eFreeWindowParamsBin_first_polyTime hx)
    (cappedValue_polyTime 10 hroot (eFreeWindowParamsBin_count_polyTime hx))
    (eFreeWindowParamsBin_baseL_polyTime hx)
    (eFreeWindowParamsBin_addrsL_polyTime hx)
    (eFreeWindowParamsBin_valsL_polyTime hx)
    (eFreeWindowParamsBin_baseG_polyTime hx)
    (eFreeWindowParamsBin_addrsG_polyTime hx)
    (eFreeWindowParamsBin_valsG_polyTime hx)
    (eFreeWindowParamsBin_querySlice_polyTime hx)

/-- Evaluate an optional cursor-zero literal window, returning `[]` for non-cursor-zero owners. -/
def evalOptionWindowLits (emit : EventOutput.Family) (addr : PublicWiring.AddressFamily)
    (sel : PublicWiring.SelectFamily) (cmp : RowAdjacency.Family)
    (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    {r : ℕ} (p : List (Instruction .exact r)) (dst : Fin 23) (checkerHdr procHdr : List Bool)
    (root : ℕ) (ox : Option FreeWindowParams) : List Bool :=
  ox.elim [] fun x =>
    augmentedBucketLiterals emit addr sel cmp family alu p dst checkerHdr procHdr
      (capWindowCount root x)

theorem computableInPolyTime_evalOptionWindowLits (emit : EventOutput.Family)
    (addr : PublicWiring.AddressFamily) (sel : PublicWiring.SelectFamily)
    (cmp : RowAdjacency.Family) (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    {r : ℕ} (p : List (Instruction .exact r)) (dst : Fin 23) :
    ComputableInPolyTime
      (fun q : ((List Bool × List Bool) × ℕ) × Option FreeWindowParams =>
        evalOptionWindowLits emit addr sel cmp family alu p dst q.1.1.1 q.1.1.2 q.1.2 q.2)
      (encProd (encProd (encProd encBits encBits) encUnary) (encOption eFreeWindowParamsBin))
      encBits := by
  let encH := encProd encBits encBits
  let encHR := encProd encH encUnary
  let encIn := encProd encHR (encOption eFreeWindowParamsBin)
  unfold evalOptionWindowLits
  refine (snd encHR (encOption eFreeWindowParamsBin)).optionElimWithInput (const []) ?_
  have hhdr : ComputableInPolyTime
      (fun q : (((List Bool × List Bool) × ℕ) × Option FreeWindowParams) × FreeWindowParams =>
        q.1.1.1)
      (encProd encIn eFreeWindowParamsBin) encH :=
    (fst encIn eFreeWindowParamsBin).fst'.fst'
  have harg : ComputableInPolyTime
      (fun q : (((List Bool × List Bool) × ℕ) × Option FreeWindowParams) × FreeWindowParams =>
        (q.1.1.2, q.2))
      (encProd encIn eFreeWindowParamsBin) (encProd encUnary eFreeWindowParamsBin) :=
    (fst encIn eFreeWindowParamsBin).fst'.snd'.prod (snd encIn eFreeWindowParamsBin)
  exact ((augmentedBucketLiterals_polyTime emit addr sel cmp family alu p dst).comp
    (hhdr.prod (computableInPolyTime_capWindowCount.comp harg))).of_enc_eq fun _ => rfl

/-! ### Local job structure, encoding, and `SegmentIssuer` agreement -/

/-- The `(lam, b)`-dependent static prefix of a local job, shared across the entire lane orbit. -/
structure LocalJobBase where
  root : ℕ
  clockBin : ℕ
  capBin : ℕ
  qDir : ℕ
  head : CompactHead
  consts : OwnerConsts
  checkerHdr : List Bool
  procHdr : List Bool
  seeds : List (ℕ × List Bool)
  deriving DecidableEq, Repr

enc_structure eLocalJobBase : LocalJobBase where
  root : encUnary, clockBin : encNat, capBin : encNat, qDir : encUnary,
  head : eCompactHead, consts : eOwnerConsts, checkerHdr : encBits, procHdr : encBits,
  seeds : (encList (encProd encNat encBits))

/-- The `(b, s)`-dependent lane data of a local job. -/
structure LocalJobLane where
  shift : List Bool
  windowParams : List (Option FreeWindowParams)

enc_structure eLocalJobLane : LocalJobLane where
  shift : encBits, windowParams : (encList (encOption eFreeWindowParamsBin))

/-- Static portion of a local job (`LocalJobBase × LocalJobLane`). -/
abbrev LocalJobStatic := LocalJobBase × LocalJobLane

/-- Encoding of `LocalJobStatic`. -/
abbrev eLocalJobStatic : LocalJobStatic ↪ List Bool :=
  encProd eLocalJobBase eLocalJobLane

/-- Full local job matching the exact wire format of `SegmentIssuer.Segments.bits`. -/
abbrev LocalJob :=
  LocalJobStatic × ((List ℕ × (List ℕ × Unit)) × (List Bool × Unit))

/-- Encoding of `LocalJob` whose bits equal `(localJobSegments ...).bits` identically. -/
abbrev eLocalJob : LocalJob ↪ List Bool :=
  encProd eLocalJobStatic
    (encProd
      (encProd (encList encNat) (encProd (encList encNat) encUnit))
      (encProd encBits encUnit))

/-- Construct a `LocalJob` from its five logical components. -/
def mkLocalJob (base : LocalJobBase) (lane : LocalJobLane) (claims haloWords : List ℕ)
    (recv : List Bool) : LocalJob :=
  ((base, lane), ((claims, (haloWords, ())), (recv, ())))

/-- The six `SegmentIssuer` segments that emit `eLocalJob (mkLocalJob base lane ...)`. -/
def localJobSegments (st : LocalJobStatic) (claims haloWords : List ℕ) (recv : List Bool) :
    SegmentIssuer.Segments where
  pre := Cslib.Encoding.delimit (eLocalJobStatic st)
  claims := claims
  mid := [true, false]
  adm := haloWords
  post := [true, false, false]
  recv := recv

private theorem delimit_eq_tagged (u : List Bool) :
    Cslib.Encoding.delimit u = SegmentIssuer.tagged u ++ [false] := by
  simp [Cslib.Encoding.delimit, SegmentIssuer.tagged]

private theorem tagged_append (u v : List Bool) :
    SegmentIssuer.tagged (u ++ v) = SegmentIssuer.tagged u ++ SegmentIssuer.tagged v := by
  simp [SegmentIssuer.tagged]

private theorem tagged_three (u : List Bool) :
    SegmentIssuer.tagged (SegmentIssuer.tagged (SegmentIssuer.tagged u)) =
      u.flatMap fun b => List.replicate 7 true ++ [b] := by
  induction u with
  | nil => rfl
  | cons b u ih =>
    rw [show b :: u = [b] ++ u from rfl, tagged_append, tagged_append, tagged_append, ih]
    rfl

private theorem tagged_tagged_encList_encNat (l : List ℕ) :
    SegmentIssuer.tagged (SegmentIssuer.tagged (encList encNat l)) =
      SegmentIssuer.numbersBits l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [show x :: l = [x] ++ l from rfl, encList_append, tagged_append, tagged_append, ih]
    change _ = SegmentIssuer.numberBits x ++ SegmentIssuer.numbersBits l
    congr 1
    simp only [encList_cons, encList_nil, List.append_nil, delimit_eq_tagged,
      tagged_append, tagged_three, SegmentIssuer.numberBits, SegmentIssuer.digitBits,
      encNat_apply]
    rfl

/-- **`SegmentIssuer` emits `eLocalJob` bit-for-bit.** -/
theorem localJobSegments_bits (st : LocalJobStatic) (claims haloWords : List ℕ)
    (recv : List Bool) :
    (localJobSegments st claims haloWords recv).bits =
      eLocalJob (st, ((claims, (haloWords, ())), (recv, ()))) := by
  simp only [SegmentIssuer.Segments.bits, localJobSegments, eLocalJob, encProd_apply,
    encBits_apply, encUnit_apply, List.append_nil, ← tagged_tagged_encList_encNat]
  simp only [delimit_eq_tagged, tagged_append, List.append_assoc]
  rfl

/-! ### Polynomial-time directory block parsing -/

private theorem list_take_min_length {α : Type*} (l : List α) (m : ℕ) :
    l.take (min l.length m) = l.take m := by
  rcases le_total l.length m with h | h
  · rw [min_eq_left h, List.take_length, List.take_of_length_le h]
  · rw [min_eq_right h]

private theorem list_drop_min_length {α : Type*} (l : List α) (m : ℕ) :
    l.drop (min l.length m) = l.drop m := by
  rcases le_total l.length m with h | h
  · rw [min_eq_left h, List.drop_length, List.drop_of_length_le h]
  · rw [min_eq_right h]

/-- Parsing a fixed number `k` of directory-encoded blocks is polynomial-time in unary `q` and
the raw received list, without exponential blowup on adversarial width words. -/
theorem parseBlocks_polyTime (k : ℕ) :
    ComputableInPolyTime (fun p : ℕ × List Bool => DirectoryTape.parseBlocks p.1 k p.2)
      (encProd encUnary encBits) (encList (encProd encBits encBits)) := by
  induction k with
  | zero => exact const []
  | succ k ih =>
    have hq := fst encUnary encBits
    have hl := snd encUnary encBits
    have hdir := bitsTakeWithInput hl hq
    have hrest := bitsDropWithInput hl hq
    have hlen := binary_min_unary' (length_bits_comp hrest) (lsbValue_polyTime hdir)
    have hslice := bitsTakeWithInput hrest hlen
    have hnext := bitsDropWithInput hrest hlen
    have htail := ih.comp (hq.prod hnext)
    have hcons := (cons (encProd encBits encBits)).comp ((hdir.prod hslice).prod htail)
    refine hcons.of_enc_eq fun p => ?_
    apply congrArg (encList (encProd encBits encBits))
    simp only [Function.comp_apply, DirectoryTape.parseBlocks, list_take_min_length,
      list_drop_min_length]

/-! ### Local job length, verdict, and fixed private processor -/

/-- Witness length of a local job, computed in unary from `root` and binary `capBin`. -/
def localJobLen (j : LocalJob) : ℕ :=
  cappedValue 10 j.1.1.root j.1.1.capBin

theorem computableInPolyTime_localJobLen :
    ComputableInPolyTime localJobLen eLocalJob encUnary := by
  have hbase := (fst eLocalJobStatic
    (encProd (encProd (encList encNat) (encProd (encList encNat) encUnit))
      (encProd encBits encUnit))).fst'
  exact cappedValue_polyTime 10 (eLocalJobBase_root_polyTime hbase)
    (eLocalJobBase_capBin_polyTime hbase)

/-- Check that the first `d` parsed directory blocks carry the departure widths computed in the
final `d` registers of `runCompactRegs`. -/
def departureWidthsOK (d progLen : ℕ) (regs : List ℕ)
    (blocks : List (List Bool × List Bool)) : Bool :=
  (List.finRange d).all fun k =>
    BitString.lsbValue (blocks.getD k.val ([], [])).1 == regs.getD (progLen - d + k.val) 0

/-- **Full local job verdict**: checks departure widths against the compact register trace, then
runs compact decoding, literal-window evaluation, owner-plan verification at the root clock, and
`recipeVerdict` at the root-capped witness width. -/
noncomputable def localJobVerdict (cat : CompactCatalog) (d : ℕ) (bucket relay : Desc)
    (emit : EventOutput.Family) (addr : PublicWiring.AddressFamily)
    (sel : PublicWiring.SelectFamily) (cmp : RowAdjacency.Family)
    (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    {r : ℕ} (p : List (Instruction .exact r)) (dst : Fin 23)
    (input : LocalJob × List Bool) : Bool :=
  let j := input.1
  let base := j.1.1
  let lane := j.1.2
  let claims := j.2.1.1
  let haloWords := j.2.1.2.1
  let recv := j.2.2.1
  let witness := input.2
  let halo := haloWords.map fun x => decide (x ≠ 0)
  let regs := runCompactRegs (base.root ^ 10) halo base.head.1
  let blocks := DirectoryTape.parseBlocks base.qDir (d + d) recv
  let depOK := departureWidthsOK d base.head.1.length regs blocks
  let recSlices := (blocks.map Prod.snd).flatten
  let R := decodeCompactRecipe cat base.root base.head halo
  let lits := lane.windowParams.map
    (evalOptionWindowLits emit addr sel cmp family alu p dst base.checkerHdr base.procHdr
      base.root)
  let plan := ownerPlan base.consts R base.seeds lane.shift lits
  depOK &&
    recipeVerdict R (ownerVerdictRoot bucket relay base.clockBin base.root plan)
      (cappedValue 10 base.root base.capBin) claims recSlices witness

theorem computableInPolyTime_localJobVerdict (cat : CompactCatalog) (d : ℕ) (bucket relay : Desc)
    (emit : EventOutput.Family) (addr : PublicWiring.AddressFamily)
    (sel : PublicWiring.SelectFamily) (cmp : RowAdjacency.Family)
    (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    {r : ℕ} (p : List (Instruction .exact r)) (dst : Fin 23) :
    ComputableInPolyTime
      (localJobVerdict cat d bucket relay emit addr sel cmp family alu p dst)
      (encProd eLocalJob encBits) encBool := by
  let encIn := encProd eLocalJob encBits
  have hj := fst eLocalJob encBits
  have hw := snd eLocalJob encBits
  have hbase := hj.fst'.fst'
  have hlane := hj.fst'.snd'
  have hclaims := hj.snd'.fst'.fst'
  have hhaloWords := hj.snd'.fst'.snd'.fst'
  have hrecv := hj.snd'.snd'.fst'
  have hroot := eLocalJobBase_root_polyTime hbase
  have hclockBin := eLocalJobBase_clockBin_polyTime hbase
  have hcapBin := eLocalJobBase_capBin_polyTime hbase
  have hqDir := eLocalJobBase_qDir_polyTime hbase
  have hhead := eLocalJobBase_head_polyTime hbase
  have hconsts := eLocalJobBase_consts_polyTime hbase
  have hchkHdr := eLocalJobBase_checkerHdr_polyTime hbase
  have hprocHdr := eLocalJobBase_procHdr_polyTime hbase
  have hseeds := eLocalJobBase_seeds_polyTime hbase
  have hshift := eLocalJobLane_shift_polyTime hlane
  have hwinParams := eLocalJobLane_windowParams_polyTime hlane
  have hhalo : ComputableInPolyTime
      (fun x : LocalJob × List Bool => x.1.2.1.2.1.map fun w => decide (w ≠ 0))
      encIn encBits :=
    mapToBitsWithInput hhaloWords (decide_ne (snd encIn encNat) (const 0))
  have hbound : ComputableInPolyTime (fun x : LocalJob × List Bool => x.1.1.1.root ^ 10)
      encIn encUnary :=
    (unary_pow 10).comp hroot
  have hregs : ComputableInPolyTime
      (fun x : LocalJob × List Bool =>
        runCompactRegs (x.1.1.1.root ^ 10) (x.1.2.1.2.1.map fun w => decide (w ≠ 0))
          x.1.1.1.head.1)
      encIn (encList encNat) :=
    computableInPolyTime_runCompactRegs.comp ((hbound.prod hhalo).prod hhead.fst')
  have hblocks : ComputableInPolyTime
      (fun x : LocalJob × List Bool => DirectoryTape.parseBlocks x.1.1.1.qDir (d + d) x.1.2.2.1)
      encIn (encList (encProd encBits encBits)) :=
    (parseBlocks_polyTime (d + d)).comp (hqDir.prod hrecv)
  have hprogLen : ComputableInPolyTime (fun x : LocalJob × List Bool => x.1.1.1.head.1.length)
      encIn encUnary :=
    (length eCompactReg).comp hhead.fst'
  have hdepOK : ComputableInPolyTime
      (fun x : LocalJob × List Bool =>
        departureWidthsOK d x.1.1.1.head.1.length
          (runCompactRegs (x.1.1.1.root ^ 10) (x.1.2.1.2.1.map fun w => decide (w ≠ 0))
            x.1.1.1.head.1)
          (DirectoryTape.parseBlocks x.1.1.1.qDir (d + d) x.1.2.2.1))
      encIn encBool := by
    unfold departureWidthsOK
    refine allConst (List.finRange d) fun k _ => ?_
    have hblk := listGetDWithInput hblocks (const k.val) ([], [])
    have hval := lsbValue_polyTime hblk.fst'
    have hreg := listGetDWithInput hregs
      (unary_add' (unary_sub' hprogLen (const d)) (const k.val)) 0
    have heq := decide_eq' hval hreg
    refine heq.of_enc_eq fun x => ?_
    apply congrArg encBool
    exact Bool.eq_iff_iff.mpr (by simp [beq_iff_eq])
  have hrecSlices : ComputableInPolyTime
      (fun x : LocalJob × List Bool =>
        ((DirectoryTape.parseBlocks x.1.1.1.qDir (d + d) x.1.2.2.1).map Prod.snd).flatten)
      encIn encBits :=
    bitsFlatten ((map (snd encBits encBits)).comp hblocks)
  have hlits : ComputableInPolyTime
      (fun x : LocalJob × List Bool =>
        x.1.1.2.windowParams.map
          (evalOptionWindowLits emit addr sel cmp family alu p dst x.1.1.1.checkerHdr
            x.1.1.1.procHdr x.1.1.1.root))
      encIn (encList encBits) :=
    mapWithInput hwinParams
      ((computableInPolyTime_evalOptionWindowLits emit addr sel cmp family alu p dst).comp
        ((((hchkHdr.prod hprocHdr).prod hroot).comp (fst encIn _)).prod (snd encIn _)))
  have hcore := (computableInPolyTime_compactLocalVerdict cat bucket relay).comp
    (((hroot.prod (hclockBin.prod hcapBin)).prod
      ((hhead.prod hhalo).prod
        ((hclaims.prod hrecSlices).prod
          (hconsts.prod (hseeds.prod (hshift.prod hlits)))))).prod hw)
  exact bool_and' hdepOK hcore

/-- **One fixed-before-`n` private signed processor** for the full compact local job verdict. -/
theorem exists_localProcessor (cat : CompactCatalog) (d : ℕ) (bucket relay : Desc)
    (emit : EventOutput.Family) (addr : PublicWiring.AddressFamily)
    (sel : PublicWiring.SelectFamily) (cmp : RowAdjacency.Family)
    (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    {r : ℕ} (p : List (Instruction .exact r)) (dst : Fin 23) :
    ∃ (c_loc d_loc : ℕ) (P_loc : Desc), Signed.valid P_loc ∧ ∀ (j : LocalJob) (n : ℕ),
      c_loc * ((eLocalJob j).length + localJobLen j + 1) ^ d_loc ≤ n ^ 20 →
        privateWeight n P_loc [eLocalJob j] =
          (Nat.card {g : BitString (localJobLen j) //
            localJobVerdict cat d bucket relay emit addr sel cmp family alu p dst
              (j, List.ofFn g) = true} : ℤ) :=
  exists_processor_of_polyTime eLocalJob localJobLen computableInPolyTime_localJobLen
    (localJobVerdict cat d bucket relay emit addr sel cmp family alu p dst)
    (computableInPolyTime_localJobVerdict cat d bucket relay emit addr sel cmp family alu p dst)

/-! ### Encoding-length upper bounds for `LocalJob` -/

private theorem length_encList_encNat_le {l : List ℕ} {B : ℕ} (hB : ∀ x ∈ l, x.size ≤ B) :
    (encList encNat l).length ≤ l.length * (2 * B + 1) := by
  refine length_encList_le_mul encNat l fun x hx => ?_
  simpa only [encNat_apply, Nat.size_eq_bits_len] using hB x hx

/-- Upper bound on the encoded length of a binary-`count` `FreeWindowParams`. -/
theorem length_eFreeWindowParamsBin_le (x : FreeWindowParams) {B : ℕ}
    (hSc : x.n.size ≤ B ∧ x.t.size ≤ B ∧ x.pc.size ≤ B ∧ x.adviceLen.size ≤ B ∧ x.R.size ≤ B ∧
      x.sz.size ≤ B ∧ x.first.size ≤ B ∧ x.count.size ≤ B ∧ x.baseL.size ≤ B ∧ x.baseG.size ≤ B)
    (hRow : ∀ v ∈ x.origStartRow, v.size ≤ B)
    (hAL : ∀ v ∈ x.addrsL, v.size ≤ B) (hVL : ∀ v ∈ x.valsL, v.size ≤ B)
    (hAG : ∀ v ∈ x.addrsG, v.size ≤ B) (hVG : ∀ v ∈ x.valsG, v.size ≤ B)
    (hQ : ∀ v ∈ x.querySlice, v.size ≤ B) :
    (eFreeWindowParamsBin x).length ≤
      2 * x.w + 2 * x.wc + 20 * B + 20 +
        2 * ((x.origStartRow.length + x.addrsL.length + x.valsL.length +
          x.addrsG.length + x.valsG.length + x.querySlice.length) * (2 * B + 1)) := by
  rcases hSc with ⟨hn, ht, hpc, hadv, hR, hsz, hfirst, hcnt, hbL, hbG⟩
  have h1 := length_encList_encNat_le hRow
  have h2 := length_encList_encNat_le hAL
  have h3 := length_encList_encNat_le hVL
  have h4 := length_encList_encNat_le hAG
  have h5 := length_encList_encNat_le hVG
  have h6 := length_encList_encNat_le hQ
  simp only [eFreeWindowParamsBin_apply, length_encProd, encUnary_apply, List.length_replicate,
    encNat_apply, Nat.size_eq_bits_len, Nat.add_mul, ← Nat.add_assoc]
  omega

/-- Upper bound on the encoded length of `LocalJobBase`. -/
theorem length_eLocalJobBase_le (b : LocalJobBase) {B_cur B_lane : ℕ}
    (hCur : ∀ s ∈ b.seeds, s.1.size ≤ B_cur)
    (hLane : ∀ s ∈ b.seeds, s.2.length ≤ B_lane) :
    (eLocalJobBase b).length ≤
      2 * b.root + 2 * b.clockBin.size + 2 * b.capBin.size + 2 * b.qDir +
        2 * (eCompactHead b.head).length + 2 * (eOwnerConsts b.consts).length +
        2 * b.checkerHdr.length + 2 * b.procHdr.length +
        b.seeds.length * (2 * (2 * B_cur + 1 + B_lane) + 1) + 8 := by
  have hseeds : (encList (encProd encNat encBits) b.seeds).length ≤
      b.seeds.length * (2 * (2 * B_cur + 1 + B_lane) + 1) := by
    refine length_encList_le_mul (encProd encNat encBits) b.seeds fun s hs => ?_
    have hc := hCur s hs
    have hl := hLane s hs
    simp only [length_encProd, encNat_apply, encBits_apply, Nat.size_eq_bits_len]
    omega
  simp only [eLocalJobBase_apply, length_encProd, encUnary_apply, List.length_replicate,
    encNat_apply, encBits_apply, Nat.size_eq_bits_len]
  omega

/-- Upper bound on the encoded length of `LocalJobLane`. -/
theorem length_eLocalJobLane_le (l : LocalJobLane) {W_win : ℕ}
    (hWin : ∀ ox ∈ l.windowParams, match ox with
      | none => True
      | some x => (eFreeWindowParamsBin x).length ≤ W_win) :
    (eLocalJobLane l).length ≤
      2 * l.shift.length + 1 + l.windowParams.length * (2 * (W_win + 1) + 1) := by
  have hws : (encList (encOption eFreeWindowParamsBin) l.windowParams).length ≤
      l.windowParams.length * (2 * (W_win + 1) + 1) := by
    refine length_encList_le_mul (encOption eFreeWindowParamsBin) l.windowParams fun ox hox => ?_
    cases ox with
    | none => simp [encOption_none]
    | some x =>
      rw [encOption_some, List.length_cons]
      exact Nat.succ_le_succ (hWin (some x) hox)
  simp only [eLocalJobLane_apply, length_encProd, encBits_apply]
  omega

/-- Upper bound on the encoded length of a full `LocalJob`. -/
theorem length_eLocalJob_le (base : LocalJobBase) (lane : LocalJobLane)
    (claims haloWords : List ℕ) (recv : List Bool) {B_claim B_halo : ℕ}
    (hClaim : ∀ x ∈ claims, x.size ≤ B_claim)
    (hHalo : ∀ x ∈ haloWords, x.size ≤ B_halo) :
    (eLocalJob (mkLocalJob base lane claims haloWords recv)).length ≤
      4 * (eLocalJobBase base).length + 2 * (eLocalJobLane lane).length +
        4 * (claims.length * (2 * B_claim + 1)) +
        4 * (haloWords.length * (2 * B_halo + 1)) +
        2 * recv.length + 10 := by
  have hc := length_encList_encNat_le hClaim
  have hh := length_encList_encNat_le hHalo
  simp only [mkLocalJob, eLocalJob, eLocalJobStatic, length_encProd, encBits_apply,
    encUnit_apply, List.length_nil]
  omega

end Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob

end
