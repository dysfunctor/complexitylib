/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.WordRAM.AddressSpace.Pack
import CslibFrontier.Computability.WordRAM.AddressSpace.DataStructure

/-!
Boundary witnesses for `CslibFrontier.Computability.WordRAM.AddressSpace.Call`,
`CslibFrontier.Computability.WordRAM.AddressSpace.Pack`, and
`CslibFrontier.Computability.WordRAM.AddressSpace.DataStructure`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.WordRAMAddressSpaceCall

open Cslib.WordRAM (Basis Cond Fits AddressSpaceMode AddressSpaceSig AddressSpaceStore AddressSpace)
open Cslib.WordRAM.AddressSpace
open Cslib.WordRAM.RegisterReduce (exactAdditiveSimAdditive exactAdditiveSimExact)

private def addOp : Basis.additive.Op := ⟨.bin .add, by decide⟩

private def subOp : Basis.additive.Op := ⟨.bin .sub, by decide⟩

/-! ## Single-caller-address-space multi-slice subroutine call witness -/

private inductive SlicePort where
  | inp
  | inpAlias
  | out
  | tail
  deriving DecidableEq

private def sliceSig : AddressSpaceSig SlicePort
  | .inp => .readOnly
  | .inpAlias => .readOnly
  | .out => .readWrite .fixed
  | .tail => .readWrite .full

private def singleSig : AddressSpaceSig Unit := fun _ => .readWrite .full

private def sliceAdapters : ∀ i, AddressSpaceAdapter singleSig (sliceSig i) .additive 10
  | .inp => AddressSpaceAdapter.fixedSlice () .readOnly (by decide) (by decide)
      exactAdditiveSimAdditive 3 4 8 (by decide) (by decide)
  | .inpAlias => AddressSpaceAdapter.fixedSlice () .readOnly (by decide) (by decide)
      exactAdditiveSimAdditive 3 4 8 (by decide) (by decide)
  | .out => AddressSpaceAdapter.fixedSlice () (.readWrite .fixed) (by decide) (by decide)
      exactAdditiveSimAdditive 5 6 8 (by decide) (by decide)
  | .tail => AddressSpaceAdapter.tailSlice () (.readWrite .full) (by decide)
      exactAdditiveSimAdditive 7 8 (by decide)

private def sliceRegMap : Fin 3 → Fin 10 := fun i => ⟨i.val, by omega⟩

private def sliceCallee : Program sliceSig .additive 3 :=
  [ .op (.grow 0 .tail rfl)
  , .op (.load 1 .inp 0)
  , .op (.store .tail rfl 0 1)
  , .op (.const 2 1)
  , .op (.load 1 .inpAlias 2)
  , .op (.load 2 .tail 0)
  , .op (.alu addOp 1 ![2, 1])
  , .op (.store .out rfl 0 1)
  , .op (.shrink .tail rfl)
  , .halt
  ]

private theorem sliceCallee_halts {s : AddressSpaceStore SlicePort}
    (hw : ∀ i, (s i).width = 8) (hinp : (s .inp).frontier = 2)
    (halias : s .inpAlias = s .inp) (hout : (s .out).frontier = 1)
    (htail : (s .tail).frontier = 0)
    (h0 : (s .inp).mem 0 = 12) (h1 : (s .inp).mem 1 = 30) :
    HaltsPeak 8 sliceCallee (.init s)
      (fun fin peak => (fin .out).read? 0 = some 42 ∧ (fin .tail).frontier = 0 ∧ peak .tail ≤ 1)
      10 := by
  let d0 := (Data.init (r := 3) s).setAddressSpace .tail
    ⟨(s .tail).width, (s .tail).frontier + 1, Function.update (s .tail).mem (s .tail).frontier 0⟩
    |>.set 0 (s .tail).frontier
  refine .op (x := d0) rfl
    (by simp [d0, Op.eval, State.init, Data.init, AddressSpace.push?, htail, Fits]) ?_
  have hr0 : (s .inp).read? 0 = some 12 := by simp [AddressSpace.read?, hinp, h0]
  have hr1 : (s .inpAlias).read? 1 = some 30 := by simp [halias, AddressSpace.read?, hinp, h1]
  let t₂ : AddressSpace :=
    ⟨(s .tail).width, 1, Function.update (Function.update (s .tail).mem 0 0) 0 12⟩
  have hwTail : (⟨(s .tail).width, (s .tail).frontier + 1,
      Function.update (s .tail).mem (s .tail).frontier 0⟩ : AddressSpace).write? 0 12 =
      some t₂ := by
    simp [AddressSpace.write?, htail, hw .tail, Fits, t₂]
  let tOut : AddressSpace := ⟨(s .out).width, 1, Function.update (s .out).mem 0 42⟩
  have hwOut : (s .out).write? 0 42 = some tOut := by
    simp [AddressSpace.write?, hout, hw .out, Fits, tOut]
  let t₃ : AddressSpace := ⟨(s .tail).width, 0, Function.update t₂.mem 0 0⟩
  have hpop : t₂.pop? = some t₃ := by simp [AddressSpace.pop?, t₂, t₃]
  refine .op (x := d0.set 1 12) rfl
    (by simp [d0, Op.eval, Data.init, Data.set, Data.setAddressSpace, htail, hr0, Data.put,
      Fits]) ?_
  let d1 := (d0.set 1 12).setAddressSpace .tail t₂
  refine .op (x := d1) rfl
    (by
      have hst : ((d0.set 1 12).addressSpaces .tail).write? ((d0.set 1 12).regs 0)
          ((d0.set 1 12).regs 1) = some t₂ := by
        simpa [d0, State.init, Data.init, Data.set, Data.setAddressSpace, htail] using hwTail
      simpa [d1, Op.eval] using congrArg (Option.map ((d0.set 1 12).setAddressSpace .tail)) hst) ?_
  let d2 := d1.set 2 1
  refine .op (x := d2) rfl (by simp [d2, Op.eval, Data.put, Fits]) ?_
  let d3 := d2.set 1 30
  refine .op (x := d3) rfl
    (by simp [d3, d2, d1, d0, Op.eval, Data.init, Data.set, Data.setAddressSpace, hr1, Data.put,
      Fits]) ?_
  let d4 := d3.set 2 12
  refine .op (x := d4) rfl (by simp [d4, d3, d2, d1, d0, Op.eval, Data.init, Data.set,
    Data.setAddressSpace, htail, AddressSpace.read?, t₂, Data.put, Fits]) ?_
  let d5 := d4.set 1 42
  refine .op (x := d5) rfl (by simp [d5, d4, d3, d2, d1, d0, Op.eval, addOp, Basis.additive,
    Basis.restrict, Cslib.WordRAM.StandardOp.eval, Data.set, Data.put, Fits]) ?_
  let d6 := d5.setAddressSpace .out tOut
  refine .op (x := d6) rfl
    (by simp [d6, d5, d4, d3, d2, d1, d0, Op.eval, Data.init, Data.set, Data.setAddressSpace, htail,
      hwOut]) ?_
  let d7 := d6.setAddressSpace .tail t₃
  refine .op (x := d7) rfl (by simp [d7, d6, d5, d4, d3, d2, d1, Op.eval, Data.set,
    Data.setAddressSpace, hpop]) ?_
  exact .halt rfl ⟨by simp [d7, d6, Data.setAddressSpace, AddressSpace.read?, tOut],
    by simp [d7, Data.setAddressSpace, t₃],
    by
      dsimp only [d7, d6, d5, d4, d3, d2, d1, d0, State.init, Data.init, Data.set,
        Data.setAddressSpace, t₃, t₂]
      simp [htail]⟩

private def sliceCallerAddressSpace : AddressSpace := AddressSpace.ofList 8 [91, 12, 30, 92, 0, 93]

private def sliceCallerRegs : Fin 10 → ℕ := ![77, 88, 99, 1, 2, 4, 1, 6, 55, 123]

private def sliceCaller : Program singleSig .additive 10 :=
  compileCall sliceAdapters sliceRegMap sliceCallee 0 ++ [.halt]

private theorem sliceAdapters_valid : AdaptersValid sliceAdapters sliceRegMap sliceCallerRegs := by
  refine ⟨fun a b h => Fin.ext (by simpa [sliceRegMap] using h), ?_, ?_, ?_, ?_⟩
  · exact fun i c => by cases i <;> fin_cases c <;> simp [sliceAdapters,
      AddressSpaceAdapter.fixedSlice, AddressSpaceAdapter.tailSlice, sliceRegMap]
  · exact fun i c => by cases i <;> fin_cases c <;> simp [sliceAdapters,
      AddressSpaceAdapter.fixedSlice, AddressSpaceAdapter.tailSlice, sliceRegMap]
  · exact fun i j r hr => by
      cases i <;> cases j <;> simp only [sliceAdapters, AddressSpaceAdapter.fixedSlice,
        AddressSpaceAdapter.tailSlice, Set.mem_insert_iff, Set.mem_singleton_iff] at hr ⊢ <;>
        rcases hr with rfl | rfl <;> decide
  · exact fun i j hij hwi _ idx ⟨hi, hj⟩ => by
      cases i <;> cases j <;> simp [sliceSig, AddressSpaceMode.canWrite, sliceAdapters,
        AddressSpaceAdapter.fixedSlice, AddressSpaceAdapter.tailSlice, sliceCallerRegs]
        at hij hwi hi hj <;> omega

example {callerPost : AddressSpaceStore Unit → Prop}
    (hdone : ∀ y : Data Unit 10,
      (y.addressSpaces ()).Bounded → (y.addressSpaces ()).frontier = 6 →
      (y.addressSpaces ()).read? 4 = some 42 → (y.addressSpaces ()).mem 0 = 91 →
      (y.addressSpaces ()).mem 3 = 92 → (y.addressSpaces ()).mem 5 = 93 → y.regs 9 = 123 →
      callerPost y.addressSpaces) :
    HaltsPeak 8 sliceCaller ⟨0, ⟨sliceCallerRegs, fun _ => sliceCallerAddressSpace⟩⟩
      (fun fin peak => callerPost fin ∧ peak () ≤ 7) (3 + 3 * 10 + 1) := by
  let x : Data Unit 10 := ⟨sliceCallerRegs, fun _ => sliceCallerAddressSpace⟩
  have hinv : ∀ i, (sliceAdapters i).inv x := by
    intro i
    cases i <;> simp [sliceAdapters, AddressSpaceAdapter.fixedSlice,
      AddressSpaceAdapter.tailSlice, x, sliceCallerRegs, sliceCallerAddressSpace,
      AddressSpace.ofList]
  have hcal := sliceCallee_halts (s := fun i => (sliceAdapters i).view x)
    (fun i => by cases i <;> rfl) (by decide) rfl (by decide) (by decide) (by decide) (by decide)
  have hhead : ∀ (fin : AddressSpaceStore SlicePort) (pk : SlicePort → ℕ),
      ((fin .out).read? 0 = some 42 ∧ (fin .tail).frontier = 0 ∧ pk .tail ≤ 1) →
      ((fin .out).read? 0 = some 42 ∧ (fin .tail).frontier = 0 ∧ pk .tail ≤ 1) ∧
        ∀ i, (sliceAdapters i).headroom 8 x.regs (pk i) := by
    intro fin pk ⟨ho, htf, hp⟩
    refine ⟨⟨ho, htf, hp⟩, fun i => ?_⟩
    cases i <;> simp [sliceAdapters, AddressSpaceAdapter.fixedSlice,
      AddressSpaceAdapter.tailSlice, x, sliceCallerRegs, Fits]
    omega
  refine compileCall_sound sliceAdapters sliceRegMap (dilation := 3) (by decide)
    (fun i => by cases i <;> decide) sliceAdapters_valid hinv ⟨[], [.halt], rfl, rfl⟩
    (hcal.mono hhead le_rfl)
    fun y _ callPeak ⟨hout, htailFin, htailPeak⟩ _ hframe hpeak =>
      .halt (by simp [sliceCaller]) ?_
  have huniq : ∀ j, j ≠ .tail → (sliceAdapters j).target = () →
      (sliceSig j).canGrow = false ∧ (sliceSig j).canShrink = false := by
    intro j hj _
    cases j <;> simp_all [sliceSig, AddressSpaceMode.canGrow, AddressSpaceMode.canShrink]
  have hpeakLe : callPeak () ≤ 7 := by
    have hp := hpeak.unique_peak_le (t := ()) (i := .tail) rfl huniq
    change callPeak () ≤ 6 + (_ - 0) at hp
    omega
  have hfrontEq : (y.addressSpaces ()).frontier = 6 := by
    have hd := hpeak.unique_frontier_delta (t := ()) (i := .tail) rfl huniq
    change (y.addressSpaces ()).frontier + 0 = 6 + ((sliceAdapters .tail).view y).frontier at hd
    dsimp only at htailFin
    omega
  have hbdY : (y.addressSpaces ()).Bounded :=
    hframe.bounded () (AddressSpace.bounded_ofList_iff.mpr (by decide))
  have hreg (r : Fin 10) (hr : 3 ≤ r.val) (h8 : r ≠ 8) : y.regs r = sliceCallerRegs r :=
    hframe.regs_eq r (fun ⟨c, hc⟩ => by fin_cases c <;> simp [← hc, sliceRegMap] at hr)
      (fun i => by cases i <;> simp [sliceAdapters, AddressSpaceAdapter.fixedSlice,
        AddressSpaceAdapter.tailSlice, h8])
  have hread4 : (y.addressSpaces ()).mem 4 = 42 := by
    dsimp only [sliceAdapters, AddressSpaceAdapter.fixedSlice] at hout
    rw [hreg 5 (by decide) (by decide), hreg 6 (by decide) (by decide),
      AddressSpace.read?_slice (by decide)] at hout
    exact (AddressSpace.read?_eq_some.mp hout).2
  have hun : ∀ idx, idx ≠ 4 → idx < 6 →
      (y.addressSpaces ()).mem idx = sliceCallerAddressSpace.mem idx :=
    fun idx h4 h6 => hframe.unowned_mem_eq () idx fun i hwi _ hown => by
      cases i <;> simp [sliceSig, AddressSpaceMode.canWrite, sliceAdapters,
        AddressSpaceAdapter.fixedSlice, AddressSpaceAdapter.tailSlice, sliceCallerRegs]
        at hwi hown <;> omega
  exact ⟨hdone y hbdY hfrontEq (AddressSpace.read?_eq_some.mpr ⟨by omega, hread4⟩)
      (hun 0 (by decide) (by decide)) (hun 3 (by decide) (by decide))
      (hun 5 (by decide) (by decide)) (hreg 9 (by decide) (by decide)),
    Nat.max_le.mpr ⟨hpeakLe, hfrontEq.le.trans (by decide)⟩⟩

/-! ## Tail-slice underflow and fixed-slice bounds-check fault witnesses -/

example :
    let prog := ((sliceAdapters .tail).shrink rfl).assemble 0
    let x : Data Unit 10 := ⟨sliceCallerRegs, fun _ => sliceCallerAddressSpace⟩
    let x₁ := x.set 8 6
    step 8 prog ⟨0, x⟩ = .next ⟨1, x₁⟩ ∧
      step 8 prog ⟨1, x₁⟩ = .next ⟨2, x₁⟩ ∧
      step 8 prog ⟨2, x₁⟩ = .fault := by
  have h := tailSlice_shrink_underflow (w := 8) (target := ()) (m := .readWrite .full)
    (σ_p := singleSig) (by decide) rfl exactAdditiveSimAdditive (base := (7 : Fin 10))
    (tmp := (8 : Fin 10))
    (by decide) (caller := ((sliceAdapters .tail).shrink rfl).assemble 0) (pc := 0)
    (x := ⟨sliceCallerRegs, fun _ => sliceCallerAddressSpace⟩) ⟨[], [], rfl, by simp⟩ (by decide)
  refine h.resolve_left ?_
  simp [sliceAdapters, AddressSpaceAdapter.tailSlice, Code.assemble, Cslib.Program.Code.assemble,
    Atom.toInstr, step, Op.eval, Data.put, sliceCallerAddressSpace,
    AddressSpace.ofList, Fits]

example :
    let prog := ((sliceAdapters .inp).load 0 4).assemble 0
    let x : Data Unit 10 := ⟨sliceCallerRegs, fun _ => sliceCallerAddressSpace⟩
    let x₁ := x.set 8 6
    step 8 prog ⟨0, x⟩ = .next ⟨1, x⟩ ∧
      step 8 prog ⟨1, x⟩ = .next ⟨2, x₁⟩ ∧
      step 8 prog ⟨2, x₁⟩ = .fault := by
  obtain ⟨hs0, hrest⟩ := fixedSlice_load_oob (w := 8) (target := ()) (m := .readOnly)
    (σ_p := singleSig) (by decide) (by decide) exactAdditiveSimAdditive (base := (3 : Fin 10))
    (len := (4 : Fin 10))
    (tmp := (8 : Fin 10)) (d := (0 : Fin 10)) (a := (4 : Fin 10)) (by decide) (by decide)
    (caller := ((sliceAdapters .inp).load 0 4).assemble 0) (pc := 0)
    (x := ⟨sliceCallerRegs, fun _ => sliceCallerAddressSpace⟩) ⟨[], [], rfl, by simp⟩ le_rfl
  refine ⟨hs0, hrest.resolve_left ?_⟩
  simp [sliceAdapters, AddressSpaceAdapter.fixedSlice, Code.assemble, Cslib.Program.Code.assemble,
    Atom.toInstr, step, Op.eval, Data.put, sliceCallerAddressSpace,
    AddressSpace.ofList, Fits]

example :
    let adapters : ∀ _ : Unit, AddressSpaceAdapter singleSig .readOnly .additive 2 :=
      fun _ => AddressSpaceAdapter.passthrough () .readOnly (by decide) .additive 2
    let callee : Program (fun _ : Unit => .readOnly) .additive 1 := [.op (.load 0 () 0), .halt]
    let compiled := compileCall adapters (fun _ => (0 : Fin 2)) callee 0
    compiled.length = 4 ∧
      HaltsPeak 8 (compiled ++ [.halt]) ⟨0, ⟨![9, 7], fun _ => AddressSpace.ofList 8 [42]⟩⟩
        (fun fin peak => (fin ()).read? 0 = some 42 ∧ peak () = 1) (1 + 1 * 2 + 1) := by
  let adapters : ∀ _ : Unit, AddressSpaceAdapter singleSig .readOnly .additive 2 :=
    fun _ => AddressSpaceAdapter.passthrough () .readOnly (by decide) .additive 2
  let regMap : Fin 1 → Fin 2 := fun _ => 0
  let callee : Program (fun _ : Unit => .readOnly) .additive 1 := [.op (.load 0 () 0), .halt]
  refine ⟨by
    rw [length_compileCall]
    rfl, ?_⟩
  have hvalid : AdaptersValid adapters regMap ![9, 7] :=
    ⟨fun a b _ => Subsingleton.elim a b, fun _ _ h => h, fun _ _ h => h,
      fun _ _ _ h => h.elim, fun _ _ h => absurd rfl h⟩
  have hcallee : HaltsPeak 8 callee (.init fun _ => AddressSpace.ofList 8 [42])
      (fun _ _ => True ∧ ∀ _ : Unit, True) 2 :=
    .op (x := (Data.init (r := 1) fun _ => AddressSpace.ofList 8 [42]).set 0 42) rfl
      (by simp [State.init, Data.init, Op.eval, AddressSpace.ofList, AddressSpace.read?, Data.put,
        Fits])
      (.halt rfl ⟨trivial, fun _ => trivial⟩)
  refine compileCall_sound adapters regMap (dilation := 1) le_rfl (fun _ => le_rfl) hvalid
    (fun _ => trivial) ⟨[], [.halt], rfl, rfl⟩ hcallee fun y _ _ _ _ hframe hpeak =>
      .halt (by simp [adapters, regMap]) ?_
  refine ⟨?_, ?_⟩
  · rw [hframe.untouched_addressSpaces () (fun _ hw => by cases hw)]
    decide
  · dsimp only
    rw [Nat.max_eq_left (hpeak.bounds ()).2, hpeak.nonGrow_eq () (fun _ _ => rfl)]
    rfl

/-! ## Concrete resizable three-address-space dynamic stack witness -/

private abbrev stackSig : AddressSpaceSig ThreeAddressSpacePort :=
  ThreeAddressSpaceSig (.readWrite .full) .fixed

private def pushCode : Code stackSig .additive 3 :=
  .seq (.op (.const 1 1)) <|
  .seq (.op (.load 1 ThreeAddressSpacePort.input 1)) <|
  .seq (.op (.grow 0 ThreeAddressSpacePort.state rfl)) <|
  .op (.store ThreeAddressSpacePort.state rfl 0 1)

private def popCode : Code stackSig .additive 3 :=
  .seq (.op (.addressSpaceLen 0 ThreeAddressSpacePort.state)) <|
  .seq (.op (.const 1 1)) <|
  .seq (.op (.alu subOp 0 ![0, 1])) <|
  .seq (.op (.load 1 ThreeAddressSpacePort.state 0)) <|
  .seq (.op (.store ThreeAddressSpacePort.output rfl 2 1)) <|
  .op (.shrink ThreeAddressSpacePort.state rfl)

private def stackCode : Code stackSig .additive 3 :=
  .seq (.op (.load 0 ThreeAddressSpacePort.input 2)) <|
  .branch (.eq 0 2) pushCode popCode

private def stackSpec :=
  threeAddressSpaceSpec (.readWrite .full) .fixed (fun st => st.frontier = 0)
    (fun st inp out =>
      st.width = 8 ∧ inp.width = 8 ∧ out.width = 8 ∧
        ((inp.read? 0 = some 0 ∧ 2 ≤ inp.frontier ∧ st.frontier + 1 < 256) ∨
         (inp.read? 0 = some 1 ∧ 1 ≤ st.frontier ∧ st.frontier < 256 ∧ 1 ≤ out.frontier)))
    (fun st inp _ st' out' =>
      st'.width = 8 ∧
        (inp.read? 0 = some 0 → st'.toList = st.toList ++ [inp.mem 1]) ∧
        (inp.read? 0 = some 1 →
          st'.toList = st.toList.dropLast ∧ out'.read? 0 = some (st.mem (st.frontier - 1))))

private theorem seqOp {ι : Type*} [DecidableEq ι] {σ : AddressSpaceSig ι} {B : Basis} {r w n : ℕ}
    {o : Op σ B r} {c : Code σ B r} {x y : Data ι r} {post : Data ι r → Prop}
    (ho : o.eval w x = some y) (hc : CodeExec w c y post n) :
    CodeExec w (.seq (.op o) c) x post (1 + n) :=
  CodeExecPeak.seq (mid := fun y' _ => y' = y) (post := fun z _ => post z)
    (CodeExecPeak.op ho rfl) fun y' _ hy => by
      subst hy
      exact hc

private theorem stackPush_sound {s : AddressSpaceStore ThreeAddressSpacePort} (hb : s.Bounded)
    (hsw : (s ThreeAddressSpacePort.state).width = 8)
    (hiw : (s ThreeAddressSpacePort.input).width = 8)
    (htag : (s ThreeAddressSpacePort.input).read? 0 = some 0)
    (hlen : 2 ≤ (s ThreeAddressSpacePort.input).frontier)
    (hcap : (s ThreeAddressSpacePort.state).frontier + 1 < 256) :
    Halts 8 stackCode.program (.init s)
      ((stackSpec.toProblemSpec fun _ => True).post s) 10 := by
  have hvalFit : (s ThreeAddressSpacePort.input).mem 1 < 256 := by
    simpa [Fits, hiw] using (hb ThreeAddressSpacePort.input).1 1 (by omega)
  let x1 := (Data.init (r := 3) s).set 0 0
  let x2 := x1.set 1 1
  let x3 := x2.set 1 ((s ThreeAddressSpacePort.input).mem 1)
  have hload : (Op.load (σ := stackSig) (B := .additive) 0 ThreeAddressSpacePort.input 2).eval 8
      (.init s) = some x1 := by
    simp [Op.eval, Data.init, htag, Data.put, Fits, x1]
  have hexec : CodeExec 8 stackCode (.init s)
      (fun y => (stackSpec.toProblemSpec fun _ => True).post s y.addressSpaces) 6 := by
    refine seqOp (n := 5) hload
      (CodeExecPeak.branch_pos (by simp [x1, Data.init, Data.set, Cond.Holds]) ?_)
    apply seqOp (y := x2) (n := 3)
    · simp [x2, Op.eval, Data.put, Fits]
    apply seqOp (y := x3) (n := 2)
    · simp [x3, x2, x1, Op.eval, Data.init, Data.set, AddressSpace.read?,
        show 1 < (s ThreeAddressSpacePort.input).frontier by omega, Data.put, Fits, hvalFit]
    let t₁' : AddressSpace :=
      ⟨(s ThreeAddressSpacePort.state).width, (s ThreeAddressSpacePort.state).frontier + 1,
        Function.update (s ThreeAddressSpacePort.state).mem
          (s ThreeAddressSpacePort.state).frontier 0⟩
    apply seqOp (y := (x3.setAddressSpace ThreeAddressSpacePort.state t₁').set 0
      (s ThreeAddressSpacePort.state).frontier) (n := 1)
    · simp [x3, x2, x1, t₁', Op.eval, Data.init, Data.set, AddressSpace.push?, Fits, hcap]
    let t₂ : AddressSpace :=
      ⟨(s ThreeAddressSpacePort.state).width, (s ThreeAddressSpacePort.state).frontier + 1,
        Function.update t₁'.mem (s ThreeAddressSpacePort.state).frontier
          ((s ThreeAddressSpacePort.input).mem 1)⟩
    refine CodeExecPeak.op (y := ((x3.setAddressSpace ThreeAddressSpacePort.state t₁').set 0
      (s ThreeAddressSpacePort.state).frontier).setAddressSpace ThreeAddressSpacePort.state t₂)
      (by simp [x3, x2, x1, Op.eval, Data.init, Data.set, Data.setAddressSpace,
        AddressSpace.write?, hsw, Fits, hvalFit, t₁', t₂])
      ⟨trivial, by simpa [dsState, Data.setAddressSpace, t₂] using hsw, fun _ => ?_,
        fun h => by simp [dsInput, htag] at h⟩
    apply List.ext_getElem
    · simp [dsState, Data.setAddressSpace, t₂]
    · intro i h₁ _
      simp only [dsState, dsInput, Data.setAddressSpace, Function.update_self,
        AddressSpace.getElem_toList, t₂, t₁'] at h₁ ⊢
      rcases eq_or_ne i (s ThreeAddressSpacePort.state).frontier with rfl | hne
      · simp
      · have hilt : i < (s ThreeAddressSpacePort.state).toList.length := by
          simp only [AddressSpace.length_toList] at h₁ ⊢
          omega
        rw [Function.update_of_ne hne, Function.update_of_ne hne, List.getElem_append_left hilt,
          AddressSpace.getElem_toList]
  exact hexec.program_halts.mono (fun _ _ ⟨_, h1, h2⟩ => h1 ▸ h2) (by omega)

private theorem stackPop_sound {s : AddressSpaceStore ThreeAddressSpacePort} (hb : s.Bounded)
    (hsw : (s ThreeAddressSpacePort.state).width = 8)
    (how : (s ThreeAddressSpacePort.output).width = 8)
    (htag : (s ThreeAddressSpacePort.input).read? 0 = some 1)
    (hne : 1 ≤ (s ThreeAddressSpacePort.state).frontier)
    (hcap : (s ThreeAddressSpacePort.state).frontier < 256)
    (hout : 1 ≤ (s ThreeAddressSpacePort.output).frontier) :
    Halts 8 stackCode.program (.init s)
      ((stackSpec.toProblemSpec fun _ => True).post s) 10 := by
  have htopFit :
      (s ThreeAddressSpacePort.state).mem ((s ThreeAddressSpacePort.state).frontier - 1) < 256 := by
    simpa [Fits, hsw] using (hb ThreeAddressSpacePort.state).1 _ (by omega)
  let f := (s ThreeAddressSpacePort.state).frontier
  let top := (s ThreeAddressSpacePort.state).mem (f - 1)
  let x1 := (Data.init (r := 3) s).set 0 1
  let x2 := x1.set 0 f
  let x3 := x2.set 1 1
  let x4 := x3.set 0 (f - 1)
  let x5 := x4.set 1 top
  let tOut : AddressSpace :=
    ⟨(s ThreeAddressSpacePort.output).width, (s ThreeAddressSpacePort.output).frontier,
      Function.update (s ThreeAddressSpacePort.output).mem 0 top⟩
  let x6 := x5.setAddressSpace ThreeAddressSpacePort.output tOut
  let tSt : AddressSpace := ⟨(s ThreeAddressSpacePort.state).width, f - 1,
    Function.update (s ThreeAddressSpacePort.state).mem (f - 1) 0⟩
  have hload : (Op.load (σ := stackSig) (B := .additive) 0 ThreeAddressSpacePort.input 2).eval 8
      (.init s) = some x1 := by
    simp [Op.eval, Data.init, htag, Data.put, Fits, x1]
  have hexec : CodeExec 8 stackCode (.init s)
      (fun y => (stackSpec.toProblemSpec fun _ => True).post s y.addressSpaces) 9 := by
    refine seqOp (n := 8) hload
      (CodeExecPeak.branch_neg (by simp [x1, Data.init, Data.set, Cond.Holds]) ?_)
    apply seqOp (y := x2) (n := 5)
    · simp [x2, x1, f, Op.eval, Data.init, Data.set, Data.put, Fits, hcap]
    apply seqOp (y := x3) (n := 4)
    · simp [x3, Op.eval, Data.put, Fits]
    apply seqOp (y := x4) (n := 3)
    · simp [x4, x3, x2, Op.eval, subOp, Basis.additive, Basis.restrict,
        Cslib.WordRAM.StandardOp.eval, Data.set, Data.put, Fits, show f - 1 < 256 by omega]
    apply seqOp (y := x5) (n := 2)
    · simp [x5, x4, x3, x2, x1, top, f, Op.eval, Data.init, Data.set, AddressSpace.read?,
        show f - 1 < f by omega, Data.put, Fits, htopFit]
    apply seqOp (y := x6) (n := 1)
    · simp [x6, x5, x4, x3, x2, x1, tOut, top, f, Op.eval, Data.init, Data.set, AddressSpace.write?,
        show 0 < (s ThreeAddressSpacePort.output).frontier by omega, how, Fits, htopFit]
    refine CodeExecPeak.op (y := x6.setAddressSpace ThreeAddressSpacePort.state tSt)
      (by simp [x6, x5, x4, x3, x2, x1, tSt, f, Op.eval, Data.init, Data.set, Data.setAddressSpace,
        AddressSpace.pop?, hne])
      ⟨trivial, by simpa [dsState, Data.setAddressSpace, tSt] using hsw,
        fun h => by simp [dsInput, htag] at h, fun _ => ⟨?_, ?_⟩⟩
    · apply List.ext_getElem
      · simp [dsState, Data.setAddressSpace, tSt, f]
      · intro i h₁ _
        simp only [dsState, Data.setAddressSpace, Function.update_self, AddressSpace.length_toList,
          AddressSpace.getElem_toList, List.getElem_dropLast, tSt, f] at h₁ ⊢
        rw [Function.update_of_ne (by omega)]
    · simp [dsState, dsOutput, x6, Data.setAddressSpace, AddressSpace.read?,
        show 0 < (s ThreeAddressSpacePort.output).frontier by omega, tOut, top, f]
  exact hexec.program_halts.mono (fun _ _ ⟨_, h1, h2⟩ => h1 ▸ h2) le_rfl

private def stackImpl : DataStructureImpl (fun _ : Unit => .readWrite .full)
    (fun _ : Unit => .fixed) .additive 3 8 stackSpec where
  inv _ := True
  init_inv _ _ _ := trivial
  opProg := stackCode.program
  opTime _ := 10
  op_sound s hb hpre := by
    obtain ⟨_, hsw, hiw, how, hcase⟩ := hpre
    rcases hcase with ⟨htag, hlen, hcap⟩ | ⟨htag, hne, hcap, hout⟩
    · exact stackPush_sound hb hsw hiw htag hlen hcap
    · exact stackPop_sound hb hsw how htag hne hcap hout

private def pushCall (v : ℕ) : AddressSpaceStore Unit × AddressSpaceStore Unit :=
  (fun _ => AddressSpace.ofList 8 [0, v], fun _ => AddressSpace.ofList 8 [0])

private def popCall : AddressSpaceStore Unit × AddressSpaceStore Unit :=
  (fun _ => AddressSpace.ofList 8 [1], fun _ => AddressSpace.ofList 8 [0])

example :
    RunSeq 8 stackImpl.opProg stackImpl.opTime (fun _ => AddressSpace.empty 8)
      [pushCall 10, pushCall 25, popCall]
      (fun stFin outs => (stFin ()).toList = [10] ∧
        ∃ o₁ o₂ o₃, outs = [o₁, o₂, o₃] ∧ (o₃ ()).read? 0 = some 25) := by
  have hbEmpty : AddressSpaceStore.Bounded (fun _ : Unit => AddressSpace.empty 8) :=
    fun _ => AddressSpace.bounded_empty 8
  have hcalls : stackSpec.CallsValid stackImpl.inv (fun _ => AddressSpace.empty 8)
      [pushCall 10, pushCall 25, popCall] := by
    refine ⟨fun _ => AddressSpace.bounded_ofList_iff.mpr (by decide),
      fun _ => AddressSpace.bounded_ofList_iff.mpr (by decide),
      ⟨rfl, rfl, rfl, Or.inl ⟨rfl, by decide, by decide⟩⟩, ?_⟩
    intro st₁ _ _ _ _ ⟨hw₁, hpush₁, _⟩
    have hl₁ : (st₁ ()).toList = [10] := by
      simpa [AddressSpace.empty, AddressSpace.toList, pushCall, AddressSpace.ofList] using
        hpush₁ rfl
    have hf₁ : (st₁ ()).frontier = 1 := by
      simpa [AddressSpace.length_toList] using congrArg List.length hl₁
    refine ⟨fun _ => AddressSpace.bounded_ofList_iff.mpr (by decide),
      fun _ => AddressSpace.bounded_ofList_iff.mpr (by decide),
      ⟨hw₁, rfl, rfl, Or.inl ⟨rfl, by decide, by omega⟩⟩, ?_⟩
    intro st₂ _ _ _ _ ⟨hw₂, hpush₂, _⟩
    have hl₂ : (st₂ ()).toList = [10, 25] := by
      simpa [hl₁, pushCall, AddressSpace.ofList] using hpush₂ rfl
    have hf₂ : (st₂ ()).frontier = 2 := by
      simpa [AddressSpace.length_toList] using congrArg List.length hl₂
    exact ⟨fun _ => AddressSpace.bounded_ofList_iff.mpr (by decide),
      fun _ => AddressSpace.bounded_ofList_iff.mpr (by decide),
      ⟨hw₂, rfl, rfl, Or.inr ⟨rfl, by omega, by omega, by decide⟩⟩, fun _ _ _ _ _ _ => trivial⟩
  refine RunSeq.mono
    (stackImpl.runSeq hbEmpty (stackImpl.init_inv _ hbEmpty rfl)
      [pushCall 10, pushCall 25, popCall] hcalls) ?_ fun _ => le_rfl
  intro stFin outs ⟨_, _, htr⟩
  rcases outs with _ | ⟨o₁, _ | ⟨o₂, _ | ⟨o₃, _ | _⟩⟩⟩
  · cases htr
  · cases htr with | intro _ h => cases h.2
  · cases htr with | intro _ h => cases h.2 with | intro _ h2 => cases h2.2
  · obtain ⟨st₁, ⟨_, hp₁, _⟩, st₂, ⟨_, hp₂, _⟩, st₃, ⟨_, _, hpop⟩, rfl, _⟩ := htr
    have hl₁ : (st₁ ()).toList = [10] := by
      simpa [AddressSpace.empty, AddressSpace.toList, pushCall, AddressSpace.ofList] using hp₁ rfl
    have hl₂ : (st₂ ()).toList = [10, 25] := by
      simpa [hl₁, pushCall, AddressSpace.ofList] using hp₂ rfl
    have hf₂ : (st₂ ()).frontier = 2 := by
      simpa [AddressSpace.length_toList] using congrArg List.length hl₂
    obtain ⟨hdrop, hread⟩ := hpop rfl
    have hmem1 : (st₂ ()).mem 1 = 25 := by
      have := congrArg (fun l => l[1]?) hl₂
      simpa [hf₂] using this
    exact ⟨by simpa [hl₂] using hdrop, o₁, o₂, o₃, rfl, by simpa [hf₂, hmem1] using hread⟩
  · cases htr with
    | intro _ h => cases h.2 with
      | intro _ h2 => cases h2.2 with
        | intro _ h3 => cases h3.2.2

example :
    let init := threeAddressSpaceStore (AddressSpace.ofList 8 [10]) (AddressSpace.ofList 8 [1])
      (AddressSpace.ofList 8 [0])
    RunSeq 8 stackImpl.opProg stackImpl.opTime (dsState init) [pushCall 7]
      (fun stFin _ => (stFin ()).toList = [10, 7]) := by
  let init := threeAddressSpaceStore (AddressSpace.ofList 8 [10]) (AddressSpace.ofList 8 [1])
    (AddressSpace.ofList 8 [0])
  have hbInit : (dsState init).Bounded := fun _ => AddressSpace.bounded_ofList_iff.mpr (by decide)
  have hcall : stackSpec.CallsValid stackImpl.inv (dsState init) [pushCall 7] :=
    ⟨fun _ => AddressSpace.bounded_ofList_iff.mpr (by decide),
      fun _ => AddressSpace.bounded_ofList_iff.mpr (by decide),
      ⟨rfl, rfl, rfl, Or.inl ⟨rfl, by decide, by decide⟩⟩, fun _ _ _ _ _ _ => trivial⟩
  refine (stackImpl.runSeq hbInit trivial [pushCall 7] hcall).mono
    (fun stFin outs ⟨_, _, htr⟩ => ?_) fun _ => le_rfl
  rcases outs with _ | ⟨_, _ | _⟩
  · cases htr
  · obtain ⟨_, ⟨_, hp, _⟩, rfl, _⟩ := htr
    simpa [init, threeAddressSpaceStore, pushCall, AddressSpace.toList, AddressSpace.ofList] using
      hp rfl
  · obtain ⟨_, _, _, hnil⟩ := htr
    cases hnil

/-! ## Static read-only query and randomized lift witnesses -/

private def lenQueryCode : Code (ThreeAddressSpaceSig .readOnly .fixed) .additive 2 :=
  .seq (.op (.addressSpaceLen 1 ThreeAddressSpacePort.state))
    (.op (.store ThreeAddressSpacePort.output rfl 0 1))

private def lenQuerySpec (m : AddressSpaceMode) :=
  threeAddressSpaceSpec m .fixed (fun _ => True)
    (fun st _ out => st.frontier < 256 ∧ 1 ≤ out.frontier ∧ 8 ≤ out.width)
    (fun st _ _ st' out' => st' = st ∧ out'.read? 0 = some st.frontier)

private def lenQueryImpl : DataStructureImpl (fun _ : Unit => .readOnly)
    (fun _ : Unit => .fixed) .additive 2 8 (lenQuerySpec .readOnly) where
  inv _ := True
  init_inv _ _ _ := trivial
  opProg := lenQueryCode.program
  opTime _ := 3
  op_sound s _ hpre := by
    obtain ⟨_, hfit, hout, how⟩ := hpre
    have hfitOut :
        Fits (s ThreeAddressSpacePort.output).width (s ThreeAddressSpacePort.state).frontier :=
      lt_of_lt_of_le hfit (Nat.pow_le_pow_right Nat.two_pos how)
    let x1 := (Data.init (r := 2) s).set 1 (s ThreeAddressSpacePort.state).frontier
    let tOut : AddressSpace :=
      ⟨(s ThreeAddressSpacePort.output).width, (s ThreeAddressSpacePort.output).frontier,
        Function.update (s ThreeAddressSpacePort.output).mem 0
          (s ThreeAddressSpacePort.state).frontier⟩
    have hlenEv : (Op.addressSpaceLen (σ := ThreeAddressSpaceSig .readOnly .fixed)
        (B := .additive) 1 ThreeAddressSpacePort.state).eval 8 (.init s) = some x1 :=
      Data.put_eq_some.mpr ⟨hfit, rfl⟩
    have hwriteEv :
        (s ThreeAddressSpacePort.output).write? 0 (s ThreeAddressSpacePort.state).frontier =
          some tOut := AddressSpace.write?_eq_some.mpr ⟨hout, hfitOut, rfl⟩
    have hstEv : (Op.store (σ := ThreeAddressSpaceSig .readOnly .fixed) (B := .additive)
        ThreeAddressSpacePort.output rfl 0 1).eval 8 x1 =
        some (x1.setAddressSpace ThreeAddressSpacePort.output tOut) := by
      simp [x1, Op.eval, Data.init, Data.set, hwriteEv]
    have hexec : CodeExec 8 lenQueryCode (.init s)
        (fun y => ((lenQuerySpec .readOnly).toProblemSpec fun _ => True).post s y.addressSpaces)
        2 :=
      seqOp hlenEv (CodeExecPeak.op hstEv
        ⟨trivial, by simp [dsState, Data.setAddressSpace, x1, Data.set, Data.init], by
          change ((x1.setAddressSpace ThreeAddressSpacePort.output tOut).addressSpaces
            ThreeAddressSpacePort.output).read? 0 =
            some (s ThreeAddressSpacePort.state).frontier
          simpa [Data.setAddressSpace] using AddressSpace.read?_write?_self hwriteEv⟩)
    exact hexec.program_halts.mono (fun _ _ ⟨_, h1, h2⟩ => h1 ▸ h2) le_rfl

private def lenQueryOnResizable : DataStructureImpl (fun _ : Unit => .readWrite .full)
    (fun _ : Unit => .fixed) .additive 2 8 (lenQuerySpec (.readWrite .full)) :=
  lenQueryImpl.weakenState fun _ => by decide +revert

example :
    lenQueryOnResizable.opProg.SolvesAt 8
      ((lenQuerySpec (.readWrite .full)).toProblemSpec fun _ => True) (fun _ => 3) :=
  lenQueryOnResizable.op_sound

example :
    stackImpl.toRand.opProg.SolvesRandAt 8
      (stackSpec.toProblemSpec fun _ => True) (fun _ => 10) :=
  stackImpl.toRand.op_sound

/-! ## Structured adapter lowering and header-at-cell-0 packing witnesses -/

private theorem seqOpPeak {ι : Type*} [DecidableEq ι] {σ : AddressSpaceSig ι} {B : Basis}
    {r w n : ℕ} {o : Op σ B r} {c : Code σ B r} {x y : Data ι r} {bound : ι → ℕ}
    {post : Data ι r → Prop} (ho : o.eval w x = some y)
    (hx : ∀ t, (x.addressSpaces t).frontier ≤ bound t)
    (hy : ∀ t, (y.addressSpaces t).frontier ≤ bound t)
    (hc : CodeExecPeak w c y (fun z pk => post z ∧ ∀ t, pk t ≤ bound t) n) :
    CodeExecPeak w (.seq (.op o) c) x (fun z pk => post z ∧ ∀ t, pk t ≤ bound t) (1 + n) :=
  CodeExecPeak.seq (mid := fun y' pk => y' = y ∧ ∀ t, pk t ≤ bound t)
    (.op ho ⟨rfl, fun t => max_le (hx t) (hy t)⟩) fun _ _ ⟨h1, h2⟩ =>
      h1 ▸ hc.mono (fun _ _ ⟨hp, h3⟩ => ⟨hp, fun t => max_le (h2 t) (h3 t)⟩) le_rfl

private def concatTwoSig (mHost : AddressSpaceMode) : AddressSpaceSig Bool
  | true => mHost
  | false => .readWrite .fixed

/-- Register layout with `k = 1`, `r_c = 2`, and `r_p = 8 > r_c + 4`, leaving `6` and `7` free. -/
private def concatTestRegs : PackRegs 1 2 8 where
  slot := Fin.castAdd 2
  slot_inj := Fin.castAdd_injective 6 2

private def concatTestPre : AddressSpace := AddressSpace.ofList 8 [11, 22]
private def concatTestTail : AddressSpace := AddressSpace.ofList 8 [33]
private def concatTestOther : AddressSpace := AddressSpace.ofList 8 [55]

private def concatTestSt₁ : AddressSpaceStore (Fin 1 ⊕ Bool)
  | .inl _ => concatTestPre
  | .inr true => concatTestTail
  | .inr false => concatTestOther

private def concatTestSt₂ : AddressSpaceStore Bool :=
  fun b => if b then packBank (fun _ : Fin 1 => concatTestPre) concatTestTail else concatTestOther

private theorem concatTest_not_mem_slot {r : Fin 8} (hr : 6 ≤ r.val) :
    r ∉ Set.range concatTestRegs.slot := by
  rintro ⟨s, hs⟩
  have h := congrArg Fin.val hs
  simp only [concatTestRegs, Fin.val_castAdd] at h
  omega

private theorem concatTest_host_facts :
    (concatTestSt₂ true).Bounded ∧
      HasPackHeader (fun _ : Fin 1 => 2) (concatTestSt₂ true) ∧
      (∀ j : Fin 1, (concatTestSt₂ true).slice (packOffset (fun _ : Fin 1 => 2) j.val) 2 =
        concatTestSt₁ (.inl j)) ∧
      (concatTestSt₂ true).slice 3 ((concatTestSt₂ true).frontier - 3) =
        concatTestSt₁ (.inr true) ∧
      (∀ i : Bool, i ≠ true → concatTestSt₂ i = concatTestSt₁ (.inr i)) := by
  have hpre : concatTestPre.Bounded := AddressSpace.bounded_ofList_iff.mpr (by decide)
  have htail : concatTestTail.Bounded := AddressSpace.bounded_ofList_iff.mpr (by decide)
  refine ⟨htail.packBank (fun _ => hpre.1) (fun _ => by decide),
    hasPackHeader_packBank (fun _ : Fin 1 => concatTestPre) concatTestTail,
    fun ⟨0, _⟩ => slice_packBank_prefix (fun _ : Fin 1 => concatTestPre) 0 rfl hpre.2,
    slice_packBank_tail (fun _ : Fin 1 => concatTestPre) htail.2,
    by rintro (_ | _) h <;> first | rfl | exact (h rfl).elim⟩

-- `adapterMacro` over `Basis.exact`: `SubprogSim` at nonzero `pc₂`, `IsSingleRand`,
-- `¬ReadsWidth`, and `SubprogSim.compStrictRight` with an upstream `SubprogSim` at `code.size`.
example :
    let ad : ∀ i, AddressSpaceAdapter singleSig (singleSig i) .exact 4 :=
      fun _ => .passthrough () (.readWrite .full) le_rfl .exact 4
    let rm : Fin 2 → Fin 4 := fun i => ⟨i.val + 1, by omega⟩
    let code : Code singleSig .exact 2 := .seq (.op (.const 1 3)) (.rand 0 1)
    let lowered := (adapterMacro ad rm).compileCode code
    let p₂ : Program singleSig .exact 4 := [.op (.const 0 0)] ++ lowered.assemble 1 ++ [.halt]
    let x₁ : Data Unit 2 := ⟨![5, 6], fun _ => AddressSpace.ofList 8 [7]⟩
    let x₂ : Data Unit 4 := ⟨![9, 5, 6, 9], fun _ => AddressSpace.ofList 8 [7]⟩
    ¬lowered.ReadsWidth ∧
      ∃ S : SubprogSim 8 8 code.program p₂ (1 + lowered.size),
        S.c = 1 ∧ S.q = 0 ∧ S.cExit = 0 ∧ S.IsSingleRand ∧ S.Rel ⟨0, x₁⟩ ⟨1, x₂⟩ ∧
        ∀ (S₁ : SubprogSim 8 8 code.program code.program code.size),
          ∃ S₁₂ : SubprogSim 8 8 code.program p₂ (1 + lowered.size),
            S₁₂.q = S₁.q ∧ S₁₂.cExit = S₁.cExit := by
  intro ad rm code lowered p₂ x₁ x₂
  have hv : AdaptersValid ad rm x₂.regs :=
    ⟨fun _ _ h => Fin.ext (Nat.add_right_cancel (Fin.mk.inj h)), fun _ _ => False.elim,
      fun _ _ => False.elim, fun _ _ _ => False.elim, fun _ _ h => absurd rfl h⟩
  have hpm : ∀ {u₁ u₂}, AdapterRel ad rm x₂ u₁ u₂ →
      (fun t => (u₂.addressSpaces t).frontier) ≤ id (fun i => (u₁.addressSpaces i).frontier) :=
    fun hr t => (congrArg AddressSpace.frontier (hr.views_eq t)).le
  have hp₂ : Cslib.Program.Contains p₂ 1 (lowered.assemble 1) :=
    ⟨[.op (.const 0 0)], [.halt], rfl, rfl⟩
  have hrel : AdapterRel ad rm x₂ x₁ x₂ :=
    AdapterRel.entry (by decide) (fun _ => rfl) (fun _ => trivial)
  let MS := adapterMacroSound ad rm x₂ 8 1 le_rfl (fun _ => le_rfl) hv id monotone_id hpm
  let S := MS.toSubprogSim hp₂ (fun _ _ => trivial) (fun _ _ _ => trivial)
  have hnw : ¬lowered.ReadsWidth :=
    adapterMacro_compileCode_not_readsWidth rm
      (fun _ => AddressSpaceAdapter.passthrough_notReadsWidth ..)
      (by simp [code, Code.readsWidth_seq, Code.readsWidth_op, Code.readsWidth_rand, Op.ReadsWidth])
  refine ⟨hnw, S, rfl, rfl, rfl,
    MS.toSubprogSim_isSingleRand hp₂ (fun _ _ => trivial) (fun _ _ _ => trivial)
      (adapterMacro_singleRand ad rm le_rfl hv hpm),
    MS.blockRel_entry hrel, fun S₁ => ⟨S₁.compStrictRight S rfl (by simp [Code.program]), rfl,
      show 1 * S₁.cExit + 0 = S₁.cExit by omega⟩⟩

-- `packWithHeader` (`k = 1`) witness with `.readOnly` prefix and `.readWrite .full` tail over
-- `Basis.exact` and `r_p = 8 > r_c + 4`: reads `pre[0] = 11`, grows `tail`, and appends `11`.
example :
    let σ := concatTwoSig (.readWrite .full)
    let code : Code (Sum.elim (fun _ : Fin 1 => .readOnly) σ) .exact 2 :=
      .seq (.op (.load 1 (.inl 0) 0)) <|
      .seq (.op (.grow 0 (.inr true) rfl)) <|
      .op (.store (.inr true) rfl 0 1)
    let wrapped := packWithHeader true (fun _ => .readOnly) (fun _ => by decide)
      (fun _ => by decide) exactAdditiveSimExact concatTestRegs code
    ¬wrapped.ReadsWidth ∧
      ∃ W : WrappedSim 8 8 code.program wrapped.program (.init concatTestSt₁) (.init concatTestSt₂),
        W.cPre = 3 ∧ W.sim.c = 3 ∧ W.sim.q = 0 ∧ W.sim.cHalt = 1 ∧ W.sim.IsSingleRand ∧
        HaltsPeak 8 wrapped.program (.init concatTestSt₂)
          (fun fin pk =>
            HasPackHeader (fun _ : Fin 1 => 2) (fin true) ∧
            (fin true).slice 1 2 = concatTestPre ∧
            AddressSpace.dropBank 3 (fin true) = AddressSpace.ofList 8 [33, 11] ∧
            fin true = packBank (fun _ : Fin 1 => concatTestPre) (AddressSpace.ofList 8 [33, 11]) ∧
            fin false = concatTestOther ∧ pk true ≤ 5 ∧ pk false ≤ 1) 13 := by
  intro σ code wrapped
  obtain ⟨hbd, hhdr, hpre, htail, hother⟩ := concatTest_host_facts
  let W := packWithHeaderWrappedSim 8 (fun _ => 2) true (fun _ => .readOnly) (fun _ => by decide)
    (fun _ => by decide) exactAdditiveSimExact concatTestRegs code hhdr (by decide) hpre htail
    hother
  let bd : Fin 1 ⊕ Bool → ℕ :=
    fun p => match p with | .inl _ => 2 | .inr true => 2 | .inr false => 1
  let x₀ : Data (Fin 1 ⊕ Bool) 2 := .init concatTestSt₁
  let x₁ := x₀.set 1 11
  let tGrow : AddressSpace := ⟨8, 2, Function.update concatTestTail.mem 1 0⟩
  let x₂ := (x₁.setAddressSpace (.inr true) tGrow).set 0 1
  let tFin : AddressSpace := ⟨8, 2, Function.update tGrow.mem 1 11⟩
  have htFin : tFin = AddressSpace.ofList 8 [33, 11] := by
    refine AddressSpace.ext rfl rfl (funext fun i => ?_)
    rcases i with _ | _ | i <;> simp [tFin, tGrow, concatTestTail, AddressSpace.ofList]
  have h1 : (Op.load (σ := Sum.elim (fun _ : Fin 1 => .readOnly) σ) (B := .exact)
      1 (.inl 0) 0).eval 8 x₀ = some x₁ := rfl
  have h2 : (Op.grow (σ := Sum.elim (fun _ : Fin 1 => .readOnly) σ) (B := .exact)
      0 (.inr true) rfl).eval 8 x₁ = some x₂ := rfl
  have h3 : (Op.store (σ := Sum.elim (fun _ : Fin 1 => .readOnly) σ) (B := .exact)
      (.inr true) rfl 0 1).eval 8 x₂ = some (x₂.setAddressSpace (.inr true) tFin) := rfl
  have hex : CodeExecPeak 8 code x₀
      (fun z pk => (z.addressSpaces (.inr true) = AddressSpace.ofList 8 [33, 11] ∧
        z.addressSpaces (.inr false) = concatTestOther) ∧ ∀ p, pk p ≤ bd p) 3 :=
    seqOpPeak h1 (Sum.rec (by decide) (by decide)) (Sum.rec (by decide) (by decide))
      (seqOpPeak h2 (Sum.rec (by decide) (by decide)) (Sum.rec (by decide) (by decide))
        (.op h3 ⟨⟨by simpa [Data.setAddressSpace] using htFin, rfl⟩,
          Sum.rec (by decide) (by decide)⟩))
  have hh : HaltsPeak 8 code.program (.init concatTestSt₁)
      (fun fin pk => fin (.inr true) = AddressSpace.ofList 8 [33, 11] ∧
        fin (.inr false) = concatTestOther ∧ ∀ p, pk p ≤ bd p) 4 :=
    hex.program_halts.mono (fun _ _ ⟨_, h1, ⟨ha, hb⟩, hc⟩ => h1 ▸ ⟨ha, hb, hc⟩) le_rfl
  refine ⟨packWithHeader_not_readsWidth true (fun _ => .readOnly) (fun _ => by decide)
      (fun _ => by decide) exactAdditiveSimExact concatTestRegs (by simp only [code,
        Code.readsWidth_seq, Code.readsWidth_op, Op.ReadsWidth, or_self, not_false_eq_true]),
    W, rfl, rfl, rfl, rfl,
    packWithHeader_isSingleRand 8 (fun _ => 2) true (fun _ => .readOnly) (fun _ => by decide)
      (fun _ => by decide) exactAdditiveSimExact concatTestRegs code hhdr (by decide) hpre htail
      hother,
    (W.haltsPeak (T := 3) hh fun _ _ ⟨_, _, hp⟩ => by
      have hb : _ ≤ 2 := hp (.inr true)
      change 1 + 2 + _ < 2 ^ 8
      omega).mono ?_ le_rfl⟩
  rintro fin pk ⟨fin₁, pk₁, ⟨ht1, hf1, hpk1⟩, hexit, hpk2⟩
  have hpreEq : (fin true).slice 1 2 = concatTestPre :=
    (hexit.prefix_preserved 0 rfl).trans (hpre 0)
  have hdrop : AddressSpace.dropBank 3 (fin true) = AddressSpace.ofList 8 [33, 11] :=
    (hexit.dropBank_eq hbd).trans ht1
  have hhost : fin true = packBank (fun _ : Fin 1 => concatTestPre)
      (AddressSpace.ofList 8 [33, 11]) := by
    rw [hexit.host_eq_packBank hbd, ht1,
      show (fun j : Fin 1 => fin₁ (.inl j)) = fun _ => concatTestPre from
        funext fun | ⟨0, _⟩ => (hexit.prefix_eq 0).symm.trans hpreEq]
  have hpt : pk true ≤ 5 := (hpk2 true).trans (max_le (show 4 ≤ 5 by decide) (by
    have hb : pk₁ (.inr true) ≤ 2 := hpk1 (.inr true)
    change 1 + 2 + pk₁ (.inr true) ≤ 5
    omega))
  have hpf : pk false ≤ 1 :=
    (hpk2 false).trans (max_le (show 1 ≤ 1 by decide) (hpk1 (.inr false)))
  exact ⟨hexit.header, hpreEq, hdrop, hhost, (hexit.other_eq false (by decide)).trans hf1, hpt, hpf⟩

-- `packWithHeader` (`k = 1`) witness with `.readOnly` prefix and `.readWrite .fixed` tail over
-- `Basis.exact` and `r_p = 8 > r_c + 4`, plus `WrappedSim.compStrictRight` compatibility.
example :
    let σ := concatTwoSig (.readWrite .fixed)
    let code : Code (Sum.elim (fun _ : Fin 1 => .readOnly) σ) .exact 2 :=
      .seq (.op (.load 1 (.inl 0) 0)) (.op (.store (.inr true) rfl 0 1))
    let wrapped := packWithHeader true (fun _ => .readOnly) (fun _ => by decide)
      (fun _ => by decide) exactAdditiveSimExact concatTestRegs code
    ¬wrapped.ReadsWidth ∧
      ∃ W : WrappedSim 8 8 code.program wrapped.program (.init concatTestSt₁) (.init concatTestSt₂),
        W.cPre = 3 ∧ W.sim.c = 3 ∧ W.sim.q = 0 ∧ W.sim.cHalt = 1 ∧ W.sim.IsSingleRand ∧
        (∀ (W₁ : WrappedSim 8 8 code.program code.program
            (.init concatTestSt₁) (.init concatTestSt₁)),
          Fits 8 (1 + 2 + W₁.pkPre (.inr true)) →
          Nonempty (WrappedSim 8 8 code.program wrapped.program
            (.init concatTestSt₁) (.init concatTestSt₂))) ∧
        HaltsPeak 8 wrapped.program (.init concatTestSt₂)
          (fun fin pk =>
            HasPackHeader (fun _ : Fin 1 => 2) (fin true) ∧
            (fin true).slice 1 2 = concatTestPre ∧
            AddressSpace.dropBank 3 (fin true) = AddressSpace.ofList 8 [11] ∧
            fin false = concatTestOther ∧ pk true ≤ 4 ∧ pk false ≤ 1) 10 := by
  intro σ code wrapped
  obtain ⟨hbd, hhdr, hpre, htail, hother⟩ := concatTest_host_facts
  let W := packWithHeaderWrappedSim 8 (fun _ => 2) true (fun _ => .readOnly) (fun _ => by decide)
    (fun _ => by decide) exactAdditiveSimExact concatTestRegs code hhdr (by decide) hpre htail
    hother
  let bd : Fin 1 ⊕ Bool → ℕ := fun p => match p with | .inl _ => 2 | .inr _ => 1
  let x₀ : Data (Fin 1 ⊕ Bool) 2 := .init concatTestSt₁
  let x₁ := x₀.set 1 11
  let tFin : AddressSpace := ⟨8, 1, Function.update concatTestTail.mem 0 11⟩
  have htFin : tFin = AddressSpace.ofList 8 [11] := by
    refine AddressSpace.ext rfl rfl (funext fun i => ?_)
    rcases i with _ | i <;> simp [tFin, concatTestTail, AddressSpace.ofList]
  have h1 : (Op.load (σ := Sum.elim (fun _ : Fin 1 => .readOnly) σ) (B := .exact)
      1 (.inl 0) 0).eval 8 x₀ = some x₁ := rfl
  have h2 : (Op.store (σ := Sum.elim (fun _ : Fin 1 => .readOnly) σ) (B := .exact)
      (.inr true) rfl 0 1).eval 8 x₁ = some (x₁.setAddressSpace (.inr true) tFin) := rfl
  have hex : CodeExecPeak 8 code x₀
      (fun z pk => (z.addressSpaces (.inr true) = AddressSpace.ofList 8 [11] ∧
        z.addressSpaces (.inr false) = concatTestOther) ∧ ∀ p, pk p ≤ bd p) 2 :=
    seqOpPeak h1 (Sum.rec (by decide) (by decide)) (Sum.rec (by decide) (by decide))
      (.op h2 ⟨⟨by simpa [Data.setAddressSpace] using htFin, rfl⟩,
        Sum.rec (by decide) (by decide)⟩)
  have hh : HaltsPeak 8 code.program (.init concatTestSt₁)
      (fun fin pk => fin (.inr true) = AddressSpace.ofList 8 [11] ∧
        fin (.inr false) = concatTestOther ∧ ∀ p, pk p ≤ bd p) 3 :=
    hex.program_halts.mono (fun _ _ ⟨_, h1, ⟨ha, hb⟩, hc⟩ => h1 ▸ ⟨ha, hb, hc⟩) le_rfl
  refine ⟨packWithHeader_not_readsWidth true (fun _ => .readOnly) (fun _ => by decide)
      (fun _ => by decide) exactAdditiveSimExact concatTestRegs (by simp only [code,
        Code.readsWidth_seq, Code.readsWidth_op, Op.ReadsWidth, or_self, not_false_eq_true]),
    W, rfl, rfl, rfl, rfl,
    packWithHeader_isSingleRand 8 (fun _ => 2) true (fun _ => .readOnly) (fun _ => by decide)
      (fun _ => by decide) exactAdditiveSimExact concatTestRegs code hhdr (by decide) hpre htail
      hother,
    fun W₁ hok => ⟨W₁.compStrictRight W rfl hok⟩,
    (W.haltsPeak (T := 2) hh fun _ _ ⟨_, _, hp⟩ => by
      have hb : _ ≤ 1 := hp (.inr true)
      change 1 + 2 + _ < 2 ^ 8
      omega).mono ?_ le_rfl⟩
  rintro fin pk ⟨_, pk₁, ⟨ht1, hf1, hpk1⟩, hexit, hpk2⟩
  refine ⟨hexit.header, (hexit.prefix_preserved 0 rfl).trans (hpre 0),
    (hexit.dropBank_eq hbd).trans ht1, (hexit.other_eq false (by decide)).trans hf1,
    (hpk2 true).trans (max_le (show 4 ≤ 4 by decide) (by
      have hb : pk₁ (.inr true) ≤ 1 := hpk1 (.inr true)
      change 1 + 2 + pk₁ (.inr true) ≤ 4
      omega)),
    (hpk2 false).trans (max_le (show 1 ≤ 1 by decide) (hpk1 (.inr false)))⟩

-- `packWithHeader` boundary witness at `k = 0`, `w = 0`, `r_c = 0` (plus negative `k = 1, w = 0`).
example :
    let regs : PackRegs 0 0 2 := ⟨id, Function.injective_id⟩
    let code : Code (Sum.elim Fin.elim0 singleSig) .exact 0 := .skip
    let wrapped := packWithHeader () Fin.elim0 (fun j => j.elim0) (fun j => j.elim0)
      exactAdditiveSimExact regs code
    let st₁ : AddressSpaceStore (Fin 0 ⊕ Unit) := fun _ => AddressSpace.empty 0
    let st₂ : AddressSpaceStore Unit := fun _ => packBank Fin.elim0 (AddressSpace.empty 0)
    (packPrologue (σ := singleSig) () exactAdditiveSimExact regs).size = 0 ∧
      ¬Fits 0 (packOffset (fun _ : Fin 1 => 0) 1) ∧ ¬wrapped.ReadsWidth ∧
      ∃ W : WrappedSim 0 0 code.program wrapped.program (.init st₁) (.init st₂),
        W.cPre = 0 ∧ W.sim.c = 3 ∧ W.sim.q = 0 ∧ W.sim.cHalt = 1 ∧ W.sim.IsSingleRand ∧
        HaltsPeak 0 wrapped.program (.init st₂)
          (fun fin pk => AddressSpace.dropBank 0 (fin ()) = .empty 0 ∧ pk () ≤ 0) 1 := by
  intro regs code wrapped st₁ st₂
  have hbd : (st₂ ()).Bounded :=
    (AddressSpace.bounded_empty 0).packBank (fun j => j.elim0) (fun j => j.elim0)
  have hhdr := hasPackHeader_packBank Fin.elim0 (AddressSpace.empty 0)
  have htail := slice_packBank_tail Fin.elim0 (tail := AddressSpace.empty 0) (fun _ _ => rfl)
  let W := packWithHeaderWrappedSim 0 Fin.elim0 () Fin.elim0 (fun j => j.elim0) (fun j => j.elim0)
    exactAdditiveSimExact regs code (st₁ := st₁) (st₂ := st₂)
    ⟨hhdr.1, fun j => j.elim0⟩ (by decide) (fun j => j.elim0) htail (fun _ h => (h rfl).elim)
  have hh : HaltsPeak 0 code.program (.init st₁)
      (fun fin pk => fin (.inr ()) = AddressSpace.empty 0 ∧ pk (.inr ()) = 0) 1 :=
    (CodeExecPeak.skip (σ := Sum.elim Fin.elim0 singleSig) (B := .exact) (w := 0) (x := .init st₁)
      (post := fun z pk => z = .init st₁ ∧ pk (.inr ()) = 0) ⟨rfl, rfl⟩)
      |>.program_halts.mono (fun _ _ ⟨_, h1, h2, h3⟩ => h1 ▸ h2 ▸ ⟨rfl, h3⟩) le_rfl
  refine ⟨packPrologue_size () exactAdditiveSimExact regs, by decide,
    packWithHeader_not_readsWidth () Fin.elim0 (fun j => j.elim0) (fun j => j.elim0)
      exactAdditiveSimExact regs Code.readsWidth_skip,
    W, rfl, rfl, rfl, rfl,
    packWithHeader_isSingleRand 0 Fin.elim0 () Fin.elim0 (fun j => j.elim0) (fun j => j.elim0)
      exactAdditiveSimExact regs code (st₁ := st₁) (st₂ := st₂) ⟨hhdr.1, fun j => j.elim0⟩
      (by decide) (fun j => j.elim0) htail (fun _ h => (h rfl).elim),
    (W.haltsPeak (T := 0) hh fun _ _ ⟨_, hp⟩ =>
      Nat.lt_of_le_of_lt (Nat.add_le_add_left hp.le 0) (by decide)).mono ?_ le_rfl⟩
  rintro fin pk ⟨_, pk₁, ⟨ht, hp⟩, hexit, hpk⟩
  exact ⟨(hexit.dropBank_eq hbd).trans ht,
    (hpk ()).trans (max_le (show 0 ≤ 0 by decide) (Nat.add_le_add_left hp.le 0))⟩

-- `packWithHeader` (`k = 3`) witness: mixed `.readOnly`, empty (`L 1 = 0`), and `.readWrite .fixed`
-- prefix banks plus `.readWrite .full` tail in one pass at constant `c = 3` and `cPre = 9`.
example :
    let sf : AddressSpaceSig (Fin 3) := ![.readOnly, .readWrite .fixed, .readWrite .fixed]
    let pre : Fin 3 → AddressSpace := ![concatTestPre, AddressSpace.empty 8, .ofList 8 [44]]
    let L : Fin 3 → ℕ := fun i => (pre i).frontier
    let regs : PackRegs 3 2 10 := ⟨id, Function.injective_id⟩
    let code : Code (Sum.elim sf singleSig) .exact 2 :=
      .seq (.op (.load 1 (.inl 0) 0)) (.op (.store (.inl 2) rfl 0 1))
    let hfix : ∀ j : Fin 3, sf j ≤ .readWrite .fixed := by decide
    let hhost : ∀ j : Fin 3, sf j ≤ singleSig () := by decide
    let wrapped := packWithHeader () sf hfix hhost exactAdditiveSimExact regs code
    let st₁ : AddressSpaceStore (Fin 3 ⊕ Unit) := Sum.elim pre (fun _ => concatTestTail)
    let st₂ : AddressSpaceStore Unit := fun _ => packBank pre concatTestTail
    (packPrologue (σ := singleSig) () exactAdditiveSimExact regs).size = 9 ∧
      ¬wrapped.ReadsWidth ∧
      ∃ W : WrappedSim 8 8 code.program wrapped.program (.init st₁) (.init st₂),
        W.cPre = 9 ∧ W.sim.c = 3 ∧ W.sim.q = 0 ∧ W.sim.cHalt = 1 ∧ W.sim.IsSingleRand ∧
        HaltsPeak 8 wrapped.program (.init st₂)
          (fun fin pk =>
            HasPackHeader L (fin ()) ∧
            (fin ()).slice 3 2 = concatTestPre ∧
            (fin ()).slice 5 0 = AddressSpace.empty 8 ∧
            (fin ()).slice 5 1 = AddressSpace.ofList 8 [11] ∧
            AddressSpace.dropBank 6 (fin ()) = concatTestTail ∧
            fin () = packBank ![concatTestPre, AddressSpace.empty 8, .ofList 8 [11]]
              concatTestTail ∧ pk () ≤ 7) 16 := by
  intro sf pre L regs code hfix hhost wrapped st₁ st₂
  have hpreBd : ∀ i : Fin 3, (pre i).Bounded ∧ (pre i).width = 8
    | ⟨0, _⟩ | ⟨2, _⟩ => ⟨AddressSpace.bounded_ofList_iff.mpr (by decide), rfl⟩
    | ⟨1, _⟩ => ⟨AddressSpace.bounded_empty 8, rfl⟩
  have htailBd : concatTestTail.Bounded := AddressSpace.bounded_ofList_iff.mpr (by decide)
  have hbd : (st₂ ()).Bounded :=
    htailBd.packBank
      (fun i a _ => Eq.mp (congrArg (Fits · _) (hpreBd i).2) ((hpreBd i).1.mem_fits a))
      (by decide)
  have hhdr := hasPackHeader_packBank pre concatTestTail
  have hpre (j : Fin 3) := slice_packBank_prefix pre (tail := concatTestTail) j (hpreBd j).2
    (fun _ ha => (hpreBd j).1.zero_above ha)
  have htail := slice_packBank_tail pre htailBd.2
  let W := packWithHeaderWrappedSim 8 L () sf hfix hhost exactAdditiveSimExact regs
    code (st₁ := st₁) (st₂ := st₂) hhdr (by decide) hpre htail (fun _ h => (h rfl).elim)
  let x₀ : Data (Fin 3 ⊕ Unit) 2 := .init st₁
  let x₁ := x₀.set 1 11
  let p2Fin : AddressSpace := ⟨8, 1, Function.update (AddressSpace.ofList 8 [44]).mem 0 11⟩
  have hp2 : p2Fin = AddressSpace.ofList 8 [11] := AddressSpace.ext rfl rfl (funext fun
    | 0 => rfl
    | n + 1 => (Function.update_of_ne (Nat.succ_ne_zero n) 11 _).trans rfl)
  let bd : Fin 3 ⊕ Unit → ℕ := Sum.elim L (fun _ => 1)
  have hbd0 : ∀ p, (st₁ p).frontier ≤ bd p := by rintro (j | ⟨⟩) <;> exact le_rfl
  have hex : CodeExecPeak 8 code x₀
      (fun z pk => (z.addressSpaces (.inl 1) = AddressSpace.empty 8 ∧
        z.addressSpaces (.inl 2) = AddressSpace.ofList 8 [11] ∧
        z.addressSpaces (.inr ()) = concatTestTail) ∧ ∀ p, pk p ≤ bd p) 2 :=
    seqOpPeak (y := x₁) rfl hbd0 hbd0
      (.op (y := x₁.setAddressSpace (.inl 2) p2Fin) rfl
        ⟨⟨rfl, by simpa only [Data.setAddressSpace, Function.update_self] using hp2, rfl⟩,
          Sum.rec (by decide) (fun () => by decide)⟩)
  have hh : HaltsPeak 8 code.program (.init st₁)
      (fun fin pk => fin (.inl 1) = AddressSpace.empty 8 ∧
        fin (.inl 2) = AddressSpace.ofList 8 [11] ∧ fin (.inr ()) = concatTestTail ∧
        ∀ p, pk p ≤ bd p) 3 :=
    hex.program_halts.mono (fun _ _ ⟨_, h1, ⟨ha, hb, hc⟩, hp⟩ => h1 ▸ ⟨ha, hb, hc, hp⟩) le_rfl
  refine ⟨packPrologue_size () exactAdditiveSimExact regs,
    packWithHeader_not_readsWidth () sf hfix hhost exactAdditiveSimExact regs (by simp only [code,
      Code.readsWidth_seq, Code.readsWidth_op, Op.ReadsWidth, or_self, not_false_eq_true]),
    W, rfl, rfl, rfl, rfl,
    packWithHeader_isSingleRand 8 L () sf hfix hhost exactAdditiveSimExact regs code
      hhdr (by decide) hpre htail (fun _ h => (h rfl).elim),
    (W.haltsPeak (T := 2) hh fun _ _ ⟨_, _, _, hp⟩ =>
      Nat.lt_of_le_of_lt (Nat.add_le_add_left (hp (.inr ())) 6) (by decide)).mono ?_ le_rfl⟩
  rintro fin pk ⟨fin₁, pk₁, ⟨h1, h2, ht, hpk1⟩, hexit, hpk2⟩
  have h0 : (fin ()).slice 3 2 = concatTestPre := (hexit.prefix_preserved 0 rfl).trans (hpre 0)
  have hpreEq : (fun j : Fin 3 => fin₁ (.inl j)) =
      ![concatTestPre, AddressSpace.empty 8, .ofList 8 [11]] := funext fun
    | ⟨0, _⟩ => (hexit.prefix_eq 0).symm.trans h0 | ⟨1, _⟩ => h1 | ⟨2, _⟩ => h2
  exact ⟨hexit.header, h0, (hexit.prefix_eq 1).trans h1, (hexit.prefix_eq 2).trans h2,
    (hexit.dropBank_eq hbd).trans ht,
    (hexit.host_eq_packBank hbd).trans (by rw [hpreEq, ht]),
    (hpk2 ()).trans (max_le (show 7 ≤ 7 by decide) (Nat.add_le_add_left (hpk1 (.inr ())) 6))⟩

-- `packInitPrefix` witness in `ResizeMode.full` with `initFr = 2 > 0`, `r_p = 8 > r_c + 4`, and
-- a caller-populated callee register (`regMap 1 = 42`) over `Basis.exact`.
example :
    let σ := concatTwoSig (.readWrite .full)
    let buildPre : Code (fun _ : Unit => .readWrite .full) .exact 2 :=
      .seq (.op (.store () rfl 0 1)) <|
      .seq (.op (.grow 0 () rfl)) <|
      .seq (.op (.const 0 1)) (.op (.const 1 0))
    let initCode := packInitPrefix (σ := σ) true .full le_rfl exactAdditiveSimExact
      concatTestRegs buildPre 0
    let pre := AddressSpace.ofList 8 [42]
    let x : Data Bool 8 :=
      ⟨![0, 42, 9, 9, 0, 9, 101, 202],
        fun b => if b then ⟨8, 2, fun _ => 0⟩ else concatTestOther⟩
    ¬initCode.ReadsWidth ∧
      ∃ z k, k ≤ 18 ∧
        DetReach 8 initCode.program (fun b => if b then 4 else 1)
          ⟨0, x⟩ ⟨initCode.size, z⟩ k ∧
        z.addressSpaces true = packBank (fun _ : Fin 1 => pre) ⟨8, 2, fun _ => 0⟩ ∧
        z.addressSpaces false = concatTestOther ∧
        z.regs 0 = 0 ∧ z.regs 1 = 0 ∧ z.regs 2 = 1 ∧ z.regs 3 = 1 ∧ z.regs 4 = 2 ∧
        z.regs 6 = 101 ∧ z.regs 7 = 202 := by
  intro σ buildPre initCode pre x
  let b₁ : AddressSpace := ⟨8, 2, Function.update (fun _ => 0) 0 42⟩
  let b₂ : AddressSpace := ⟨8, 3, Function.update b₁.mem 2 0⟩
  let u₀ : Data Unit 2 := ⟨x.regs ∘ concatTestRegs.regMap, fun _ => ⟨8, 2, fun _ => 0⟩⟩
  let u₁ := u₀.setAddressSpace () b₁
  let u₂ := (u₁.setAddressSpace () b₂).set 0 2
  let u₃ := u₂.set 0 1
  have hb₂ : b₂ = AddressSpace.prependBank (fun j : Fin pre.frontier => pre.mem j.val)
      ⟨8, 2, fun _ => 0⟩ := by
    refine AddressSpace.ext rfl rfl (funext fun i => ?_)
    rcases i with _ | _ | _ | i <;>
      simp [b₂, b₁, pre, AddressSpace.prependBank, AddressSpace.prependMem, AddressSpace.ofList]
  have hbuild₀ : CodeExecPeak 8 buildPre u₀
      (fun y pk => (y.addressSpaces () =
          AddressSpace.prependBank (fun j : Fin pre.frontier => pre.mem j.val)
            ⟨8, 2, fun _ => 0⟩ ∧
        y.regs = Function.update (fun _ => 0) 0 pre.frontier) ∧ ∀ t, pk t ≤ 3) 4 :=
    seqOpPeak (y := u₁) rfl
      (fun () => by decide) (fun () => by decide)
      (seqOpPeak (y := u₂)
        (by simp [Op.eval, u₁, u₂, b₁, b₂, Data.setAddressSpace, AddressSpace.push?, Fits])
        (fun () => by decide) (fun () => by decide)
        (seqOpPeak (y := u₃) (by exact Data.put_eq_some.mpr ⟨by decide, rfl⟩)
          (fun () => by decide) (fun () => by decide)
          (.op (y := u₃.set 1 0) (by exact Data.put_eq_some.mpr ⟨by decide, rfl⟩)
            ⟨⟨hb₂, funext fun c => by fin_cases c <;> rfl⟩, fun () => by decide⟩)))
  obtain ⟨z, k, hk, hdr, hzh, hzo, hzld, hzc, hzk⟩ :=
    packInitPrefix_detReach (σ := σ) (p₂ := initCode.program) (pc₂ := 0) (pre := pre)
      (initFr := 2) (pkPre := 3) true .full le_rfl exactAdditiveSimExact concatTestRegs 0
      ⟨[], [.halt], rfl, rfl⟩ rfl rfl (by decide) (by decide)
      (hbuild₀.mono (fun _ _ ⟨⟨ha, hr⟩, hp⟩ => ⟨ha, hr, hp ()⟩) le_rfl)
  exact ⟨packInitPrefix_not_readsWidth true .full le_rfl exactAdditiveSimExact concatTestRegs 0
      (by simp only [buildPre, Code.readsWidth_seq, Code.readsWidth_op, Op.ReadsWidth, or_self,
        not_false_eq_true]),
    z, k, hk, by simpa only [Nat.zero_add] using hdr.mono_peak (by rintro (_ | _) <;> decide),
    hzh, hzo false (by decide), hzc 0, hzc 1, hzld.base 0, hzld.len 0, hzld.tail,
    hzk 6 (concatTest_not_mem_slot (by decide)), hzk 7 (concatTest_not_mem_slot (by decide))⟩

-- `packInitPrefix` witness in `ResizeMode.fixed` with `initFr = 1`, `r_p = 8 > r_c + 4`, and
-- a caller-populated callee register (`regMap 1 = 42`) over `Basis.exact`.
example :
    let σ := concatTwoSig (.readWrite .fixed)
    let buildPre : Code (fun _ : Unit => .readWrite .fixed) .exact 2 :=
      .seq (.op (.store () rfl 0 1)) <|
      .seq (.op (.const 0 1)) (.op (.const 1 0))
    let initCode := packInitPrefix (σ := σ) true .fixed le_rfl exactAdditiveSimExact
      concatTestRegs buildPre 0
    let pre := AddressSpace.ofList 8 [42]
    let x : Data Bool 8 :=
      ⟨![0, 42, 9, 9, 0, 9, 101, 202],
        fun b => if b then ⟨8, 3, fun _ => 0⟩ else concatTestOther⟩
    ¬initCode.ReadsWidth ∧
      ∃ z k, k ≤ 14 ∧
        DetReach 8 initCode.program (fun b => if b then 3 else 1)
          ⟨0, x⟩ ⟨initCode.size, z⟩ k ∧
        z.addressSpaces true = packBank (fun _ : Fin 1 => pre) ⟨8, 1, fun _ => 0⟩ ∧
        z.addressSpaces false = concatTestOther ∧
        z.regs 0 = 0 ∧ z.regs 1 = 0 ∧ z.regs 2 = 1 ∧ z.regs 3 = 1 ∧ z.regs 4 = 2 ∧
        z.regs 6 = 101 ∧ z.regs 7 = 202 := by
  intro σ buildPre initCode pre x
  let b₁ : AddressSpace := ⟨8, 2, Function.update (fun _ => 0) 0 42⟩
  let u₀ : Data Unit 2 := ⟨x.regs ∘ concatTestRegs.regMap, fun _ => ⟨8, 2, fun _ => 0⟩⟩
  let u₁ := u₀.setAddressSpace () b₁
  let u₂ := u₁.set 0 1
  have hb₁ : b₁ = AddressSpace.prependBank (fun j : Fin pre.frontier => pre.mem j.val)
      ⟨8, 1, fun _ => 0⟩ := by
    refine AddressSpace.ext rfl rfl (funext fun i => ?_)
    rcases i with _ | _ | i <;>
      simp [b₁, pre, AddressSpace.prependBank, AddressSpace.prependMem, AddressSpace.ofList]
  have hbuild₀ : CodeExecPeak 8 buildPre u₀
      (fun y pk => (y.addressSpaces () =
          AddressSpace.prependBank (fun j : Fin pre.frontier => pre.mem j.val)
            ⟨8, 1, fun _ => 0⟩ ∧
        y.regs = Function.update (fun _ => 0) 0 pre.frontier) ∧ ∀ t, pk t ≤ 2) 3 :=
    seqOpPeak (y := u₁) rfl
      (fun () => by decide) (fun () => by decide)
      (seqOpPeak (y := u₂) (by exact Data.put_eq_some.mpr ⟨by decide, rfl⟩)
        (fun () => by decide) (fun () => by decide)
        (.op (y := u₂.set 1 0) (by exact Data.put_eq_some.mpr ⟨by decide, rfl⟩)
          ⟨⟨hb₁, funext fun c => by fin_cases c <;> rfl⟩, fun () => by decide⟩))
  obtain ⟨z, k, hk, hdr, hzh, hzo, hzld, hzc, hzk⟩ :=
    packInitPrefix_detReach (σ := σ) (p₂ := initCode.program) (pc₂ := 0) (pre := pre)
      (initFr := 1) (pkPre := 2) true .fixed le_rfl exactAdditiveSimExact concatTestRegs 0
      ⟨[], [.halt], rfl, rfl⟩ rfl rfl (by decide) (by decide)
      (hbuild₀.mono (fun _ _ ⟨⟨ha, hr⟩, hp⟩ => ⟨ha, hr, hp ()⟩) le_rfl)
  exact ⟨packInitPrefix_not_readsWidth true .fixed le_rfl exactAdditiveSimExact concatTestRegs 0
      (by simp only [buildPre, Code.readsWidth_seq, Code.readsWidth_op, Op.ReadsWidth, or_self,
        not_false_eq_true]),
    z, k, hk, by simpa only [Nat.zero_add] using hdr.mono_peak (by rintro (_ | _) <;> decide),
    hzh, hzo false (by decide), hzc 0, hzc 1, hzld.base 0, hzld.len 0, hzld.tail,
    hzk 6 (concatTest_not_mem_slot (by decide)), hzk 7 (concatTest_not_mem_slot (by decide))⟩

end CslibFrontierTests.WordRAMAddressSpaceCall
