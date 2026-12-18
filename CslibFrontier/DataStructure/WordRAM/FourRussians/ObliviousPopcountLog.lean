/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Time
public import CslibFrontier.DataStructure.WordRAM.AddressSpace.Randomized.ObliviousSequence
public import Mathlib.Data.Nat.BitIndices
import CslibFrontier.Computability.WordRAM.AddressSpace.Lift
import CslibFrontier.Computability.WordRAM.AddressSpace.Resize
import CslibFrontier.Computability.WordRAM.FourRussians.AlgoCorollaries
import CslibFrontier.DataStructure.WordRAM.FourRussians.AddressSpace.ObliviousReduce
import CslibFrontier.DataStructure.WordRAM.FourRussians.ObliviousPopcountFilter
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Tactic.Fits
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UpdateSimp

/-!
# Certified three-address-space oblivious popcount log

Instantiates `FourRussians.AddressSpace.elimFriendly_fullWord_obliviousSequence` on an oblivious
randomized XOR-masked resizable popcount stack/log (`popcountLogSpec w`) supporting `.push x`,
`.pop`, and random-access `.queryAt i` over `popcountFamily`. A 3-register `.full` `DSCode` stores
the sampled `(w - 1)`-bit mask in `.state[0]` and the masked stack entries in
`.state[1 .. 1 + st.length)`, starting from `initFrontier = 0` and empty `.input`, and compiles to
plain `Basis.standard` with `O((max M 1) ^ δ)` extra space and initialization-time bounds whenever
`w ≤ logWidth Cw M` and `O(1)` step charge (absorbing the 3-step concatenation prologue into the
existential constant `K`, with `initPotential = 0`). All results are original library
infrastructure.

## Main definitions

* `Cslib.DataStructure.WordRAM.FourRussians.PopcountLogOp`: operations of the resizable
  XOR-masked popcount log (`.push x`, `.pop`, `.queryAt i`).
* `Cslib.DataStructure.WordRAM.FourRussians.PopcountLogOp.Result`: observation type of each
  `PopcountLogOp` (`PUnit` for `.push`/`.pop`, `ℕ` for `.queryAt`).
* `Cslib.DataStructure.WordRAM.FourRussians.popcountLogStep`,
  `Cslib.DataStructure.WordRAM.FourRussians.logStackLen`,
  `Cslib.DataStructure.WordRAM.FourRussians.popcountLogValid`,
  `Cslib.DataStructure.WordRAM.FourRussians.logFold`: concrete masked-stack state transition,
  stack-length tracker, operation-sequence admissibility predicate, and transcript fold.
* `Cslib.DataStructure.WordRAM.FourRussians.popcountLogSpec`: oblivious specification sampling a
  uniform `(w - 1)`-bit mask `m ~ Uniform(Fin (2 ^ (w - 1)))` and answering `.queryAt i` with
  the masked popcount `(st[i]!).bitIndices.length`.

## Main results

* `Cslib.DataStructure.WordRAM.FourRussians.randPopcountLog`: certified `.full` `Basis.standard`
  `AddressSpace.Randomized.ObliviousSequenceImpl` for `popcountLogSpec w` under `wMin ≤ w`, starting
  from `initFrontier = 0` and empty `.input`, with `O((max M 1) ^ δ)` space and initialization-time
  overhead whenever `w ≤ logWidth Cw M`, `O(1)` step charge (`initPotential = 0`), and explicit
  `.input`/`.output` encodings (`[0, x]` for `.push x`, `[1]` for `.pop`, `[2, i]` for `.queryAt i`,
  and `out.read? 0` for `.queryAt` output).
-/

public section

namespace Cslib.DataStructure.WordRAM.FourRussians

open Cslib.WordRAM (BinOp Fits fits_zero fits_self logWidth ResizeMode AddressSpaceStore)
open Cslib.WordRAM.FourRussians hiding capMixedCode
open Cslib.WordRAM.AddressSpace
open Cslib.DataStructure (ObliviousSequenceSpec)
open Cslib.Probability
open Cslib.DataStructure.SeedCoupled (LatentState StepOutcome SeqOutcome)
open Cslib.DataStructure.WordRAM.AddressSpace
open Cslib.DataStructure.WordRAM.AddressSpace.Randomized
  (CodeExecStore ExecSteps ObliviousPeakFits ObliviousSequenceImpl latentStatePort)
open scoped ENNReal

/-! ## Specification: operations, stack transition, and oblivious contract -/

/-- Operations of the oblivious randomized XOR-masked resizable popcount stack/log. -/
inductive PopcountLogOp : Type
  | push (x : ℕ)
  | pop
  | queryAt (i : ℕ)
  deriving DecidableEq

/-- Typed observation result for each `PopcountLogOp`. -/
@[expose] def PopcountLogOp.Result : PopcountLogOp → Type
  | .push _ => PUnit
  | .pop => PUnit
  | .queryAt _ => ℕ

/-- Concrete list-state transition for a fixed `(w - 1)`-bit mask `m`. -/
@[expose] def popcountLogStep (m : ℕ) (st : List ℕ) :
    (o : PopcountLogOp) → List ℕ × PopcountLogOp.Result o
  | .push x => (st ++ [x ^^^ m], PUnit.unit)
  | .pop => (st.dropLast, PUnit.unit)
  | .queryAt i => (st, (st[i]!).bitIndices.length)

/-- Stack length after executing prefix `ops` under `PopcountLogOp`. -/
@[expose] def logStackLen : List PopcountLogOp → ℕ :=
  List.foldl (fun len o => match o with
    | .push _ => len + 1
    | .pop => len - 1
    | .queryAt _ => len) 0

/-- Admissibility of `PopcountLogOp` sequences starting at stack length `len`. -/
@[expose] def popcountLogValid (w : ℕ) : ℕ → List PopcountLogOp → Prop
  | _, [] => True
  | len, .push x :: ops => x < 2 ^ w ∧ popcountLogValid w (len + 1) ops
  | len, .pop :: ops => 0 < len ∧ popcountLogValid w (len - 1) ops
  | len, .queryAt i :: ops => i < len ∧ popcountLogValid w len ops

/-- Functional transcript of `ops` on masked stack `st` under mask `m`. -/
@[expose] def logFold (m : ℕ) (st : List ℕ) :
    List PopcountLogOp → List (Sigma PopcountLogOp.Result)
  | [] => []
  | o :: ops =>
    let r := popcountLogStep m st o
    ⟨o, r.2⟩ :: logFold m r.1 ops

/-- Specification of the oblivious randomized XOR-masked resizable popcount stack/log using a
uniform `(w - 1)`-bit mask `m ~ Uniform(Fin (2 ^ (w - 1)))`. -/
@[expose] noncomputable def popcountLogSpec (w : ℕ) : ObliviousSequenceSpec.{0, 0} where
  Op := PopcountLogOp
  Result := PopcountLogOp.Result
  ValidOpSeq := popcountLogValid w 0
  Contract ops ν := ν = (PMF.uniformOfFintype (Fin (2 ^ (w - 1)))).map (logFold ·.val [] ops)

/-! ## Raw 3-register `popcountFamily` implementation -/

section Raw

private abbrev Port := ThreeAddressSpacePort
private abbrev Store := AddressSpaceStore Port
private abbrev FullSig := ThreeAddressSpaceSig (.readWrite .full)
private abbrev pState : Port := ThreeAddressSpacePort.state
private abbrev pIn : Port := ThreeAddressSpacePort.input
private abbrev pOut : Port := ThreeAddressSpacePort.output
private abbrev LogBasis (lc lf : Option ℕ) := popcountFamily.toBasis .standard lc lf

private def logInitPre : Code FullSig (LogBasis none none) 3 :=
  .seq (.op (.alu (.inl .width) 1 Fin.elim0)) <|
  .seq (.op (.const 0 1)) <|
  .seq (.op (.alu (.inl (.bin .sub)) 1 ![1, 0])) <|
  .seq (.op (.alu (.inl (.bin .shiftLeft)) 2 ![0, 1])) <|
  .op (.alu (.inl (.bin .sub)) 2 ![2, 0])

-- In `opCode`, register 0 stays 0 throughout; `.state[0]` holds the sampled mask `m` and
-- `.state[1 .. 1 + st.length)` holds `st`.
private def popcountLogRaw : DSCode .full (LogBasis none none) 3 where
  initCode :=
    .seq logInitPre <|
    .seq (.rand 1 2) <|
    .seq (.op (.grow 0 pState rfl)) (.op (.store pState rfl 0 1))
  opCode :=
    .seq (.op (.load 1 pIn 0)) <|
    .seq (.op (.const 2 1)) <|
    .branch (.eq 1 0)
      (.seq (.op (.load 1 pIn 2)) <|
        .seq (.op (.load 2 pState 0)) <|
        .seq (.op (.alu (.inl (.bin .xor)) 1 ![1, 2])) <|
        .seq (.op (.grow 2 pState rfl)) (.op (.store pState rfl 2 1)))
      (.branch (.eq 1 2)
        (.op (.shrink pState rfl))
        (.seq (.op (.load 1 pIn 2)) <|
          .seq (.op (.alu (.inl (.bin .add)) 1 ![2, 1])) <|
          .seq (.op (.load 1 pState 1)) <|
          .seq (.op (.alu (.inl .width) 2 Fin.elim0)) <|
          .seq (.op (.alu (.inr ⟨0, Nat.zero_lt_one⟩) 1 ![2, 1])) <|
          .op (.store pOut rfl 0 1)))

private abbrev logEncode (w : ℕ) : PopcountLogOp → WordRAM.AddressSpace
  | .push x => WordRAM.AddressSpace.ofList w [0, x]
  | .pop => WordRAM.AddressSpace.ofList w [1]
  | .queryAt i => WordRAM.AddressSpace.ofList w [2, i]

private abbrev logOutLen : PopcountLogOp → ℕ
  | .push _ | .pop => 0
  | .queryAt _ => 1

private abbrev logDecode :
    (o : PopcountLogOp) → WordRAM.AddressSpace → Option (PopcountLogOp.Result o)
  | .push _, _ | .pop, _ => some PUnit.unit
  | .queryAt _, out => out.read? 0

private abbrev logPeak (p : List PopcountLogOp) : PopcountLogOp → ℕ
  | .push _ => 1 + logStackLen p + 1
  | .pop | .queryAt _ => 1 + logStackLen p

private structure LogRep (w : ℕ) (m : Fin (2 ^ (w - 1))) (st : List ℕ)
    (b : WordRAM.AddressSpace) : Prop where
  bounded : b.Bounded
  width_eq : b.width = w
  frontier_eq : b.frontier = 1 + st.length
  mask_eq : b.mem 0 = m.val
  elem_eq : ∀ i, i < st.length → b.mem (1 + i) = st[i]!

private theorem logStackLen_snoc (p : List PopcountLogOp) (o : PopcountLogOp) :
    logStackLen (p ++ [o]) = match o with
      | .push _ => logStackLen p + 1
      | .pop => logStackLen p - 1
      | .queryAt _ => logStackLen p := by
  simp only [logStackLen, List.foldl_append, List.foldl_cons, List.foldl_nil]

private theorem log_bin {w res : ℕ} {x : Data Port 3} (f : BinOp) (d a b : Fin 3)
    (hres : f.eval (x.regs a) (x.regs b) = res) (hfit : Fits w res) :
    CodeExecPeak (σ := FullSig) (B := LogBasis (some 0) (some w)) w
      (.op (.alu (.inl (.bin f)) d ![a, b])) x
      (fun z pk => z = x.set d res ∧ ∀ p, pk p = (x.addressSpaces p).frontier) 1 := by
  refine .op ?_ ⟨rfl, fun _ => max_self _⟩
  change (some (f.eval (x.regs a) (x.regs b))).bind (x.put w d) = some (x.set d res)
  rw [hres, Option.bind_some]
  exact Data.put_eq_some.mpr ⟨hfit, rfl⟩

private theorem log_width {w : ℕ} {x : Data Port 3} (d : Fin 3) :
    CodeExecPeak (σ := FullSig) (B := LogBasis (some 0) (some w)) w
      (.op (.alu (.inl .width) d Fin.elim0)) x
      (fun z pk => z = x.set d w ∧ ∀ p, pk p = (x.addressSpaces p).frontier) 1 :=
  .op (Data.put_eq_some.mpr ⟨fits_self w, rfl⟩) ⟨rfl, fun _ => max_self _⟩

private theorem log_load_state {w val : ℕ} {x : Data Port 3} (d a : Fin 3)
    (hlt : x.regs a < (x.addressSpaces pState).frontier)
    (hm : (x.addressSpaces pState).mem (x.regs a) = val) (hv : Fits w val) :
    CodeExecPeak (σ := FullSig) (B := LogBasis (some 0) (some w)) w
      (.op (.load d pState a)) x
      (fun z pk => z = x.set d val ∧ ∀ p, pk p = (x.addressSpaces p).frontier) 1 := by
  simpa only [hm] using CodeExecPeak.load (σ := FullSig) (B := LogBasis (some 0) (some w))
    (x := x) (d := d) (a := a) (t := pState) hlt (hm.symm ▸ hv)

private theorem log_grow_store {w : ℕ} {x : Data Port 3} {d s : Fin 3} (hne : s ≠ d)
    (hv : Fits (x.addressSpaces pState).width (x.regs s))
    (hfit : Fits w ((x.addressSpaces pState).frontier + 1)) :
    let y := (x.setAddressSpace pState
      ⟨(x.addressSpaces pState).width, (x.addressSpaces pState).frontier + 1,
        Function.update (x.addressSpaces pState).mem (x.addressSpaces pState).frontier
          (x.regs s)⟩).set d (x.addressSpaces pState).frontier
    CodeExecPeak (σ := FullSig) (B := LogBasis (some 0) (some w)) w
      (.seq (.op (.grow d pState rfl)) (.op (.store pState rfl d s))) x
      (fun z pk => z = y ∧ ∀ p, pk p = (y.addressSpaces p).frontier) 2 := by
  intro y
  let x₁ := (x.setAddressSpace pState
    ⟨(x.addressSpaces pState).width, (x.addressSpaces pState).frontier + 1,
      Function.update (x.addressSpaces pState).mem (x.addressSpaces pState).frontier 0⟩).set d
    (x.addressSpaces pState).frontier
  refine CodeExecPeak.grow_seq (n := 1) (d := d) (t := pState) (ht := rfl) hfit ?_
  refine (CodeExecPeak.store (σ := FullSig) (B := LogBasis (some 0) (some w)) (w := w) (x := x₁)
    (t := pState) (ht := rfl) (a := d) (s := s)
    (by simp [x₁, Data.set, Data.setAddressSpace])
    (by simp [x₁, Data.set, Data.setAddressSpace, Function.update_of_ne hne, hv])).mono
    (fun _ _ ⟨hz, hpk⟩ => ⟨hz.trans ?_, fun i => ?_⟩) le_rfl
  · refine Data.ext rfl (funext fun i => ?_)
    by_cases hit : i = pState <;>
      simp [y, x₁, Data.write, Data.set, Data.setAddressSpace, hit, Function.update_of_ne hne,
        Function.update_idem]
  · rw [hpk i]
    by_cases hit : i = pState <;> simp [y, x₁, Data.set, Data.setAddressSpace, hit]

private theorem log_init_exec {w : ℕ} (hw : 2 ≤ w) :
    ∃ ν₀ : PMF (LatentState (Fin (2 ^ (w - 1))) Store),
      CodeExecStore w (FourRussians.AddressSpace.capDSCode 0 w popcountLogRaw).initCode
        (callStore (zeroAddressSpace w 0) (WordRAM.AddressSpace.empty w) w 0)
        (threeAddressSpacePeak 1 0 0) 8 (ν₀.map LatentState.data) ∧
      (ν₀.map latentStatePort).map LatentState.latent =
        PMF.uniformOfFintype (Fin (2 ^ (w - 1))) ∧
      ∀ t ∈ (ν₀.map latentStatePort).support, LogRep w t.latent [] t.data := by
  have hpow : Fits w (2 ^ (w - 1)) := Nat.pow_lt_pow_right one_lt_two (by omega)
  have hsub : Fits w (2 ^ (w - 1) - 1) := by fits
  let x₀ : Data Port 3 :=
    Data.init (callStore (zeroAddressSpace w 0) (WordRAM.AddressSpace.empty w) w 0)
  let x1 := x₀.set 1 w
  let x2 := x1.set 0 1
  let x3 := x2.set 1 (w - 1)
  let x4 := x3.set 2 (2 ^ (w - 1))
  let y₀ := x4.set 2 (2 ^ (w - 1) - 1)
  let pk := threeAddressSpacePeak 1 0 0
  have hfr0 (p : Port) : (x₀.addressSpaces p).frontier ≤ pk p := by
    rcases p with ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ <;> exact Nat.zero_le _
  have e_pre : CodeExecPeak (σ := FullSig) (B := LogBasis (some 0) (some w)) w
      (FourRussians.AddressSpace.capMixedCode 0 w logInitPre) x₀
      (fun z q => z = y₀ ∧ ∀ p, q p ≤ pk p) 5 :=
    CodeExecPeak.seq_eq_same (log_width (x := x₀) 1) (fun _ => le_rfl) <|
    CodeExecPeak.seq_eq_same (CodeExecPeak.const (x := x1) (d := 0) (by fits)) (fun _ => le_rfl) <|
    CodeExecPeak.seq_eq_same
      (log_bin (x := x2) (res := w - 1) .sub 1 1 0 rfl (by fits)) (fun _ => le_rfl) <|
    CodeExecPeak.seq_eq_same (log_bin (x := x3) .shiftLeft 2 0 1
      (by simp [x3, x2, BinOp.eval, Data.set, Nat.shiftLeft_eq]) hpow) (fun _ => le_rfl) <|
    (log_bin (x := x4) .sub 2 2 0 rfl hsub).mono
      (fun _ _ ⟨hz, hq⟩ => ⟨hz, fun p => (hq p).le.trans (hfr0 p)⟩) le_rfl
  let μ_u := PMF.uniformOfFintype (Fin (2 ^ (w - 1)))
  have d_rand : CodeExecDist (σ := FullSig) (B := LogBasis (some 0) (some w)) w
      (.rand 1 2) y₀ pk 1 (μ_u.map fun m => y₀.set 1 m.val) :=
    (CodeExecDist.rand (dst := 1) (src := 2) (x := y₀) hfr0 hsub).congr_dist
      (unifFin_pow_sub_one_map w fun k => y₀.set 1 k) le_rfl
  let post (v : ℕ) : Data Port 3 :=
    ((y₀.set 1 v).setAddressSpace pState ⟨w, 1, Function.update (fun _ => 0) 0 v⟩).set 0 0
  have d_tail (z) (hz : z ∈ (μ_u.map fun m => y₀.set 1 m.val).support) :
      CodeExecDist (σ := FullSig) (B := LogBasis (some 0) (some w)) w
        (.seq (.op (.grow 0 pState rfl)) (.op (.store pState rfl 0 1))) z pk
        ((2 : ℕ) : ℝ≥0∞) (PMF.pure (post (z.regs 1))) := by
    supp_cases hz with ⟨m, _, rfl⟩
    refine .of_codeExecPeak ((log_grow_store (x := y₀.set 1 m.val) (d := 0) (s := 1)
      (by decide) (m.isLt.trans hpow) (show Fits w 1 by fits)).mono
      (fun _ _ ⟨hz, hq⟩ => ⟨hz, fun p => (hq p).le.trans ?_⟩) le_rfl)
    rcases p with ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ <;>
      simp [pk, y₀, x4, x3, x2, x1, x₀, Data.set, Data.setAddressSpace, Data.init, callStore,
        threeAddressSpaceStore, packDSStore, zeroAddressSpace, WordRAM.AddressSpace.empty,
        threeAddressSpacePeak]
  let μ_d : PMF (Data Port 3) := μ_u.map fun m => post m.val
  have d_all : CodeExecDist w (FourRussians.AddressSpace.capDSCode 0 w popcountLogRaw).initCode
      x₀ pk 8 μ_d :=
    ((CodeExecDist.of_codeExecPeak e_pre).seq_pure
      (d_rand.seq_const d_tail fun _ _ => le_rfl)).congr_dist
      (PMF.bind_map _ _ _) (by norm_num)
  have hbd_all := d_all.post_bounded (Data.bounded_init w
    (bounded_callStore (bounded_zeroAddressSpace w 0) (WordRAM.AddressSpace.bounded_empty w)))
  refine ⟨μ_u.map fun m => ⟨m, (post m.val).addressSpaces⟩,
    CodeExecStore.of_codeExecDist d_all (by simp only [μ_d, PMF.map_comp, Function.comp_def]),
    ((PMF.map_comp _ _ _).trans (PMF.map_comp _ _ _)).trans (PMF.map_id μ_u), fun _ ht => ?_⟩
  supp_cases ht with ⟨_, ⟨m, hm_u, rfl⟩, rfl⟩
  exact ⟨(hbd_all _ ((PMF.mem_support_map_iff _ _ _).mpr ⟨m, hm_u, rfl⟩)).2 pState,
    by simp [latentStatePort, post, Data.set, Data.setAddressSpace],
    by simp [latentStatePort, post, Data.set, Data.setAddressSpace],
    by simp [latentStatePort, post, Data.set, Data.setAddressSpace],
    fun _ hi => absurd hi (Nat.not_lt_zero _)⟩

private theorem log_prologue {w tag outL n : ℕ} {b : WordRAM.AddressSpace} {tail : List ℕ}
    {c : Code FullSig (LogBasis (some 0) (some w)) 3} {post : Data Port 3 → (Port → ℕ) → Prop}
    (htag : Fits w tag) (h1 : Fits w 1)
    (hcont :
      let x₀ : Data Port 3 := Data.init
        (callStore b (WordRAM.AddressSpace.ofList w (tag :: tail)) w outL)
      CodeExecPeak w c ((x₀.set 1 tag).set 2 1) post n) :
    CodeExecPeak w (.seq (.op (.load 1 pIn 0)) (.seq (.op (.const 2 1)) c))
      (Data.init (callStore b (WordRAM.AddressSpace.ofList w (tag :: tail)) w outL))
      post (1 + (1 + n)) :=
  let x₀ : Data Port 3 :=
    Data.init (callStore b (WordRAM.AddressSpace.ofList w (tag :: tail)) w outL)
  CodeExecPeak.seq_eq_same
    (CodeExecPeak.load (x := x₀) (d := 1) (a := 0) (t := pIn) (Nat.succ_pos _) htag)
    (fun _ => le_rfl) <|
  CodeExecPeak.seq_eq_same (CodeExecPeak.const (x := x₀.set 1 tag) (d := 2) h1)
    (fun _ => le_rfl) hcont

private theorem log_push_exec {w x_val : ℕ} {m : Fin (2 ^ (w - 1))} {st : List ℕ}
    {b : WordRAM.AddressSpace} (hw : 2 ≤ w) (hr : LogRep w m st b) (hx : x_val < 2 ^ w)
    (hpk : Fits w (1 + st.length + 1)) :
    ∃ y : Data Port 3,
      CodeExecPeak w (FourRussians.AddressSpace.capMixedCode 0 w popcountLogRaw.opCode)
        (Data.init (callStore b (logEncode w (.push x_val)) w 0))
        (fun z pk => z = y ∧ ∀ p, pk p ≤ threeAddressSpacePeak (1 + st.length + 1) 2 0 p) 8 ∧
      LogRep w m (st ++ [x_val ^^^ m.val]) (y.addressSpaces pState) := by
  have hm : Fits w m.val := m.isLt.trans (Nat.pow_lt_pow_right one_lt_two (by omega))
  have hxm : Fits w (x_val ^^^ m.val) := (filter_xor_fit (by omega) hx m).1
  let x₀ : Data Port 3 := Data.init (callStore b (WordRAM.AddressSpace.ofList w [0, x_val]) w 0)
  let x2 := (x₀.set 1 0).set 2 1
  let x3 := x2.set 1 x_val
  let x4 := x3.set 2 m.val
  let x5 := x4.set 1 (x_val ^^^ m.val)
  have hfr := hr.frontier_eq
  let b' : WordRAM.AddressSpace :=
    ⟨b.width, b.frontier + 1, Function.update b.mem b.frontier (x_val ^^^ m.val)⟩
  let y := (x5.setAddressSpace pState b').set 2 b.frontier
  have e_m := log_load_state (x := x3) 2 0 (show 0 < b.frontier by omega) hr.mask_eq hm
  have e_gs := log_grow_store (x := x5) (d := 2) (s := 1) (by decide)
    (show Fits b.width (x_val ^^^ m.val) from hr.width_eq.symm ▸ hxm)
    (show Fits w (b.frontier + 1) from hfr.symm ▸ hpk)
  have hex : CodeExecPeak w (FourRussians.AddressSpace.capMixedCode 0 w popcountLogRaw.opCode) x₀
      (fun z pk => z = y ∧ ∀ p, pk p ≤ threeAddressSpacePeak (1 + st.length + 1) 2 0 p) 8 :=
    log_prologue (fits_zero w) (by fits) <|
    .branch_pos (show WordRAM.Cond.Holds (.eq 1 0) _ by
      simp [WordRAM.Cond.Holds, Data.set, Data.init]) <|
    CodeExecPeak.seq_eq_same
      (CodeExecPeak.load (x := x2) (d := 1) (a := 2) (t := pIn) Nat.one_lt_two hx)
      (fun _ => le_rfl) <|
    CodeExecPeak.seq_eq_same e_m (fun _ => le_rfl) <|
    CodeExecPeak.seq_eq_same (log_bin (x := x4) .xor 1 1 2 rfl hxm) (fun _ => le_rfl) <|
    e_gs.mono (fun _ _ ⟨hz, hp⟩ => ⟨hz, fun p => by
      rw [hp p]
      rcases p with ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ <;>
        simp [x5, x4, x3, x2, x₀, Data.set, Data.setAddressSpace, Data.init, callStore,
          threeAddressSpaceStore, packDSStore, WordRAM.AddressSpace.ofList, zeroAddressSpace,
          threeAddressSpacePeak, hfr]⟩) le_rfl
  obtain ⟨_, _, ⟨rfl, _⟩, hy_bd⟩ := (hex.post_bounded (Data.bounded_init w
    (bounded_callStore hr.bounded (by simp [Fits, hx])))).exists_post
  refine ⟨y, hex, hy_bd.2 pState, by simp [y, b', Data.set, Data.setAddressSpace, hr.width_eq],
    by simp [y, b', Data.set, Data.setAddressSpace, hfr, add_assoc],
    by
      simp only [y, b', Data.set, Data.setAddressSpace, Function.update_self, hfr]
      rw [Function.update_of_ne (by omega), hr.mask_eq],
    fun i hi => ?_⟩
  simp only [y, b', Data.set, Data.setAddressSpace, Function.update_self, hfr]
  rcases Nat.lt_succ_iff_lt_or_eq.mp (by simpa using hi) with hlt | rfl
  · update_simp
    rw [hr.elem_eq i hlt, List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD,
      List.getElem?_append_left hlt]
  · simp

private theorem log_pop_exec {w : ℕ} {m : Fin (2 ^ (w - 1))} {st : List ℕ}
    {b : WordRAM.AddressSpace} (hw : 2 ≤ w) (hr : LogRep w m st b) (hst : 0 < st.length) :
    ∃ y : Data Port 3,
      CodeExecPeak w (FourRussians.AddressSpace.capMixedCode 0 w popcountLogRaw.opCode)
        (Data.init (callStore b (logEncode w .pop) w 0))
        (fun z pk => z = y ∧ ∀ p, pk p ≤ threeAddressSpacePeak (1 + st.length) 1 0 p) 6 ∧
      LogRep w m st.dropLast (y.addressSpaces pState) := by
  have h1 : Fits w 1 := WordRAM.fits_one (by omega)
  let x₀ : Data Port 3 := Data.init (callStore b (WordRAM.AddressSpace.ofList w [1]) w 0)
  let x2 := (x₀.set 1 1).set 2 1
  have hfr := hr.frontier_eq
  let b' : WordRAM.AddressSpace :=
    ⟨b.width, b.frontier - 1, Function.update b.mem (b.frontier - 1) 0⟩
  let y := x2.setAddressSpace pState b'
  have hex : CodeExecPeak w (FourRussians.AddressSpace.capMixedCode 0 w popcountLogRaw.opCode) x₀
      (fun z pk => z = y ∧ ∀ p, pk p ≤ threeAddressSpacePeak (1 + st.length) 1 0 p) 6 :=
    log_prologue h1 h1 <|
    .branch_neg (by simp [WordRAM.Cond.Holds, Data.set, Data.init]) <|
    .branch_pos (show WordRAM.Cond.Holds (.eq 1 2) _ by simp [WordRAM.Cond.Holds, Data.set]) <|
    (CodeExecPeak.shrink (w := w) (x := x2) (t := pState) (hs := rfl)
      (show 1 ≤ b.frontier by omega)).mono (fun _ _ ⟨hz, hp⟩ => ⟨hz, fun p => by
        rw [hp p]
        rcases p with ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩
        · exact hr.frontier_eq.le
        · exact le_rfl
        · exact le_rfl⟩) le_rfl
  obtain ⟨_, _, ⟨rfl, _⟩, hy_bd⟩ := (hex.post_bounded (Data.bounded_init w
    (bounded_callStore hr.bounded (by simp [h1])))).exists_post
  refine ⟨y, hex, hy_bd.2 pState, by simp [y, b', Data.setAddressSpace, hr.width_eq],
    by
      simp only [y, b', Data.setAddressSpace, Function.update_self, hfr, List.length_dropLast]
      omega,
    by
      simp only [y, b', Data.setAddressSpace, Function.update_self, hr.frontier_eq]
      update_simp using hr.mask_eq,
    fun i hi => ?_⟩
  have hi' : i < st.length - 1 := by simpa using hi
  simp only [y, b', Data.setAddressSpace, Function.update_self, hr.frontier_eq]
  update_simp
  rw [hr.elem_eq i (by omega),
    List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD,
    List.getElem?_dropLast, ite_eq_left hi']

private theorem log_query_exec {w idx : ℕ} {m : Fin (2 ^ (w - 1))} {st : List ℕ}
    {b : WordRAM.AddressSpace} (hw : 2 ≤ w) (hr : LogRep w m st b) (hidx : idx < st.length)
    (hpk : Fits w (1 + st.length)) :
    ∃ y : Data Port 3,
      CodeExecPeak w (FourRussians.AddressSpace.capMixedCode 0 w popcountLogRaw.opCode)
        (Data.init (callStore b (logEncode w (.queryAt idx)) w 1))
        (fun z pk => z = y ∧ ∀ p, pk p ≤ threeAddressSpacePeak (1 + st.length) 2 1 p) 12 ∧
      (y.addressSpaces pOut).read? 0 = some (st[idx]!).bitIndices.length ∧
      LogRep w m st (y.addressSpaces pState) := by
  have h2 : Fits w 2 := Fits.mono (by decide : Fits 2 2) hw
  have hfr := hr.frontier_eq
  have hlt : 1 + idx < b.frontier := by omega
  have hv : Fits w st[idx]! := hr.elem_eq idx hidx ▸ hr.width_eq ▸ hr.bounded.1 (1 + idx) hlt
  have hpf : Fits w (st[idx]!).bitIndices.length :=
    (popcountBitOp_le w ⟨st[idx]!, hv⟩).trans_lt (fits_self w)
  let x₀ : Data Port 3 := Data.init (callStore b (WordRAM.AddressSpace.ofList w [2, idx]) w 1)
  let x2 := (x₀.set 1 2).set 2 1
  let x3 := x2.set 1 idx
  let x4 := x3.set 1 (1 + idx)
  let x5 := x4.set 1 st[idx]!
  let x6 := x5.set 2 w
  let x7 := x6.set 1 (st[idx]!).bitIndices.length
  let y := x7.write pOut 0 (st[idx]!).bitIndices.length
  have e_v := log_load_state (x := x4) 1 1 hlt (hr.elem_eq idx hidx) hv
  have hev := liftSingleOp_eval (σ := FullSig) (t := pState) (ht := rfl) (L := 0) (x := x6)
    (B := LogBasis (some 0) (some w)) (o := .alu (.inr ⟨0, Nat.zero_lt_one⟩) 1 ![2, 1])
    (fun h => nomatch h) (Nat.zero_le _) (fun h => nomatch h) (fun _ h => nomatch h) trivial
    (popcountFamily_op_eval (Lc := 0) (Lf := w) (d := x6.toWordRAMData pState)
      1 2 1 le_rfl rfl rfl hv hpf)
  rw [Data.embedWordRAM_set, Data.embedWordRAM_toWordRAMData] at hev
  refine ⟨y, log_prologue h2 (by fits) <|
    .branch_neg (show ¬WordRAM.Cond.Holds (.eq 1 0) _ by
      simp [WordRAM.Cond.Holds, Data.set, Data.init]) <|
    .branch_neg (show ¬WordRAM.Cond.Holds (.eq 1 2) _ by
      simp [WordRAM.Cond.Holds, Data.set]) <|
    CodeExecPeak.seq_eq_same
      (CodeExecPeak.load (x := x2) (d := 1) (a := 2) (t := pIn) Nat.one_lt_two
        (show Fits w idx by fits))
      (fun _ => le_rfl) <|
    CodeExecPeak.seq_eq_same
      (log_bin (x := x3) (res := 1 + idx) .add 1 2 1 rfl (by fits)) (fun _ => le_rfl) <|
    CodeExecPeak.seq_eq_same e_v (fun _ => le_rfl) <|
    CodeExecPeak.seq_eq_same (log_width (x := x5) 2) (fun _ => le_rfl) <|
    CodeExecPeak.seq_eq_same (.op hev ⟨rfl, fun _ => max_self _⟩) (fun _ => le_rfl) <|
    (CodeExecPeak.store (w := w) (x := x7) (t := pOut) (ht := rfl) (a := 0) (s := 1)
      Nat.zero_lt_one hpf).mono (fun _ _ ⟨hz, hp⟩ => ⟨hz, fun p => by
        rw [hp p]
        rcases p with ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩
        · exact hr.frontier_eq.le
        · exact le_rfl
        · exact le_rfl⟩) le_rfl,
    WordRAM.AddressSpace.read?_eq_some.mpr
      ⟨Nat.zero_lt_one.trans_eq (Data.write_frontier x7 pOut 0 _ pOut).symm, by simp [y]⟩,
    by rwa [Data.write_addressSpaces_ne _ (fun h : pState = pOut => nomatch h)]⟩

private theorem log_step_exec {w : ℕ} (hw : 2 ≤ w) (pref : List PopcountLogOp) (o : PopcountLogOp)
    {m : Fin (2 ^ (w - 1))} {st : List ℕ} {b : WordRAM.AddressSpace}
    (hlen : st.length = logStackLen pref) (hr : LogRep w m st b)
    (hval : match o with
      | .push x => x < 2 ^ w | .pop => 0 < logStackLen pref | .queryAt i => i < logStackLen pref)
    (hpk : Fits w (logPeak pref o)) :
    ∃ s' : Store,
      (logEncode w o).Bounded ∧
      CodeExecStore w (FourRussians.AddressSpace.capDSCode 0 w popcountLogRaw).opCode
        (callStore b (logEncode w o) w (logOutLen o))
        (threeAddressSpacePeak (logPeak pref o) (logEncode w o).frontier (logOutLen o))
        ((12 : ℕ) : ℝ≥0∞) (PMF.pure s') ∧
      LogRep w m (popcountLogStep m.val st o).1 (s' pState) ∧
      logDecode o (s' pOut) = some (popcountLogStep m.val st o).2 := by
  have h2 : Fits w 2 := Fits.mono (by decide : Fits 2 2) hw
  cases o with
  | push x =>
    obtain ⟨y, he, hr'⟩ := log_push_exec hw hr hval (by simpa [logPeak, hlen] using hpk)
    rw [hlen] at he
    exact ⟨y.addressSpaces, by simp [logEncode, Fits, hval],
      CodeExecStore.of_codeExecDist (.of_codeExecPeak (he.mono_bound (by decide)))
        (PMF.pure_map Data.addressSpaces y), hr', rfl⟩
  | pop =>
    obtain ⟨y, he, hr'⟩ := log_pop_exec hw hr (hlen ▸ hval)
    rw [hlen] at he
    exact ⟨y.addressSpaces, by simp [logEncode, show Fits w 1 by fits],
      CodeExecStore.of_codeExecDist (.of_codeExecPeak (he.mono_bound (by decide)))
        (PMF.pure_map Data.addressSpaces y), hr', rfl⟩
  | queryAt i =>
    have hpk' : Fits w (1 + st.length) := by simpa [logPeak, hlen] using hpk
    obtain ⟨y, he, hdec, hr'⟩ := log_query_exec hw hr (hlen ▸ hval) hpk'
    rw [hlen] at he
    exact ⟨y.addressSpaces, by simp [logEncode, h2, show Fits w i by fits],
      CodeExecStore.of_codeExecDist (.of_codeExecPeak he)
        (PMF.pure_map Data.addressSpaces y), hr', hdec⟩

private theorem log_steps_exec {w : ℕ} (hw : 2 ≤ w) :
    ∀ (rem pref : List PopcountLogOp)
      (m_st : Fin (2 ^ (w - 1)) → List ℕ)
      (tr : Fin (2 ^ (w - 1)) → List (Sigma PopcountLogOp.Result))
      (ν : PMF (SeqOutcome (Fin (2 ^ (w - 1))) (popcountLogSpec w).Result Store)),
      ν.map SeqOutcome.latent = PMF.uniformOfFintype (Fin (2 ^ (w - 1))) →
      (∀ t ∈ ν.support, (m_st t.latent).length = logStackLen pref ∧
        LogRep w t.latent (m_st t.latent) (t.data pState) ∧ t.transcript = tr t.latent) →
      popcountLogValid w (logStackLen pref) rem →
      ObliviousPeakFits w logPeak pref rem →
      ∃ ν_fin,
        ExecSteps (FourRussians.AddressSpace.capDSCode 0 w popcountLogRaw) (popcountLogSpec w)
          (Fin (2 ^ (w - 1))) w w w (fun p => 1 + logStackLen p) logPeak
          (logEncode w) logOutLen logDecode pref rem ν ν_fin
          (((rem.map fun _ => (12 : ℕ)).sum : ℕ) : ℝ≥0∞) ∧
        ν_fin.map SeqOutcome.transcript =
          (PMF.uniformOfFintype (Fin (2 ^ (w - 1)))).map fun m =>
            tr m ++ logFold m.val (m_st m) rem
  | [], pref, _, tr, ν, hlat, hinv, _, _ => by
    refine ⟨ν, ?_, ?_⟩
    · rw [List.map_nil, List.sum_nil, Nat.cast_zero]
      exact .nil pref ν
    · rw [← hlat, PMF.map_comp]
      exact Cslib.Probability.PMF.map_congr_on_support ν _ _ fun t ht =>
        (hinv t ht).2.2.trans (List.append_nil _).symm
  | o :: os, pref, m_st, tr, ν, hlat, hinv, hval, hpk => by
    classical
    have hst_t (t) (ht : t ∈ ν.support) :=
      log_step_exec hw pref o (hinv t ht).1 (hinv t ht).2.1
        (by cases o <;> exact hval.1) hpk.1
    let nextS (t : SeqOutcome (Fin (2 ^ (w - 1))) (popcountLogSpec w).Result Store) : Store :=
      if ht : t ∈ ν.support then (hst_t t ht).choose else t.data
    let μ_step (t : SeqOutcome (Fin (2 ^ (w - 1))) (popcountLogSpec w).Result Store) :
        PMF (StepOutcome (Fin (2 ^ (w - 1))) ((popcountLogSpec w).Result o) Store) :=
      PMF.pure ⟨t.latent, nextS t, (popcountLogStep t.latent.val (m_st t.latent) o).2⟩
    let ν₁ := ν.bind fun t => (μ_step t).map (t.appendStep o)
    have hlen' (t) (ht : t ∈ ν.support) :
        (popcountLogStep t.latent.val (m_st t.latent) o).1.length = logStackLen (pref ++ [o]) := by
      cases o <;> simp [popcountLogStep, (hinv t ht).1, logStackLen_snoc]
    have hlat₁ : ν₁.map SeqOutcome.latent = PMF.uniformOfFintype (Fin (2 ^ (w - 1))) := by
      rw [← hlat, PMF.map_bind]
      simp only [μ_step, PMF.pure_map, SeqOutcome.appendStep]
      rfl
    obtain ⟨ν_fin, hrest, hcon⟩ := log_steps_exec hw os (pref ++ [o])
      (fun m => (popcountLogStep m.val (m_st m) o).1)
      (fun m => tr m ++ [⟨o, (popcountLogStep m.val (m_st m) o).2⟩])
      ν₁ hlat₁ (fun _ hu => by
        supp_cases hu [ν₁, μ_step] with ⟨t, ht, rfl⟩
        obtain ⟨_, _, hr', _⟩ := (hst_t t ht).choose_spec
        exact ⟨hlen' t ht, by simpa only [SeqOutcome.appendStep, nextS, dite_eq_left ht] using hr',
          by
            simp only [SeqOutcome.appendStep, (hinv t ht).2.2]
            rfl⟩)
      (by cases o <;> simpa only [logStackLen_snoc] using hval.2) hpk.2
    have hcost : (∑' t, ν t * ((12 : ℕ) : ℝ≥0∞)) +
          (((os.map fun _ => (12 : ℕ)).sum : ℕ) : ℝ≥0∞) =
        ((((o :: os).map fun _ => (12 : ℕ)).sum : ℕ) : ℝ≥0∞) := by
      rw [ENNReal.tsum_mul_right, ν.tsum_coe, one_mul, List.map_cons, List.sum_cons, Nat.cast_add]
    refine ⟨ν_fin, hcost ▸ .cons (μ_step := μ_step) (T_step := fun _ => ((12 : ℕ) : ℝ≥0∞))
      (fun t ht => ?_) hrest, by
        simpa only [logFold, List.append_assoc, List.singleton_append] using hcon⟩
    obtain ⟨_, hr, _⟩ := hinv t ht
    obtain ⟨hin_bd, he, hr', hdec⟩ := (hst_t t ht).choose_spec
    refine ⟨hr.bounded, hr.width_eq, hin_bd,
      by simpa only [μ_step, PMF.pure_map, nextS, dite_eq_left ht] using he, fun _ hq => ?_⟩
    rw [(PMF.mem_support_pure_iff _ _).mp hq]
    dsimp only [nextS]
    rw [dite_eq_left ht]
    exact ⟨hr'.bounded, hr'.width_eq, (hr'.frontier_eq.trans (congrArg (1 + ·) (hlen' t ht))).le,
      hdec⟩

private noncomputable def randPopcountLogRaw {w : ℕ} (hw : 2 ≤ w) :
    ObliviousSequenceImpl.{0, 0, 0}
      (FourRussians.AddressSpace.capDSCode 0 w popcountLogRaw) (popcountLogSpec w) w w where
  Latent := Fin (2 ^ (w - 1))
  spaceBound p := 1 + logStackLen p
  peakSpaceBound := logPeak
  initFrontier := 0
  initPeak := 1
  initTime := 8
  charge _ := 12
  initInv ν := ν.map LatentState.latent = PMF.uniformOfFintype (Fin (2 ^ (w - 1))) ∧
    ∀ t ∈ ν.support, LogRep w t.latent [] t.data
  initInput := WordRAM.AddressSpace.empty w
  encodeOp := logEncode w
  outLen := logOutLen
  decodeOp := logDecode
  initInput_bounded := WordRAM.AddressSpace.bounded_empty w
  bounded hinv t ht := ⟨(hinv.2 t ht).bounded, (hinv.2 t ht).width_eq⟩
  frontier_le hinv t ht := (hinv.2 t ht).frontier_eq.le
  init_exec _ := log_init_exec hw
  steps_exec ops ν₀ hval hpk hinv := by
    have hlat : (ν₀.map (SeqOutcome.ofLatentState (Result := (popcountLogSpec w).Result))).map
        SeqOutcome.latent = PMF.uniformOfFintype (Fin (2 ^ (w - 1))) := by
      have h1 := hinv.1
      rw [PMF.map_comp] at h1 ⊢
      exact h1
    obtain ⟨ν_fin, hst, hcon⟩ := log_steps_exec hw ops [] (fun _ => []) (fun _ => [])
      (ν₀.map SeqOutcome.ofLatentState) hlat
      (SeedCoupled.forall_support_map_ofLatentState fun t ht =>
        ⟨rfl, hinv.2 (latentStatePort t) ((PMF.mem_support_map_iff _ _ _).mpr ⟨t, ht, rfl⟩), rfl⟩)
      hval hpk
    simp only [List.nil_append] at hcon
    exact ⟨ν_fin, _, hst, hcon, le_add_self⟩

end Raw

/-! ## Compiled `Basis.standard` oblivious popcount log -/

/-- Certified resizable three-address-space oblivious randomized XOR-masked popcount log over plain
`Basis.standard`, starting from an empty `.state` (`initFrontier = 0`) and empty `.input`, with
`O((max M 1) ^ δ)` extra space and initialization time whenever `w ≤ logWidth Cw M` (`Cw = 0` gives
`logWidth 0 M = 0`, disjoint from `wMin ≤ w`), `O(1)` step charge (`initPotential = 0`, absorbing
the 3-step concatenation prologue into `K`), and explicit `.input`/`.output` encodings (`[0, x]`
for `.push x`, `[1]` for `.pop`, `[2, i]` for `.queryAt i`, and `out.read? 0` for `.queryAt`
output). -/
theorem randPopcountLog (Cw : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (r wMin K C_bd : ℕ) (len extra build : ℕ → ℕ)
      (P' : DSCode .full .standard r),
      (∀ w, len w ≤ extra w) ∧
      (∀ {w M : ℕ}, w ≤ logWidth Cw M →
        ((extra w : ℕ) : ℝ) ≤ (C_bd : ℝ) * (max M 1 : ℝ) ^ δ ∧
        ((build w : ℕ) : ℝ) ≤ (C_bd : ℝ) * (max M 1 : ℝ) ^ δ) ∧
      ∀ {w : ℕ}, wMin ≤ w →
        ∃ C' : ObliviousSequenceImpl.{0, 0, 0} P' (popcountLogSpec w) w w,
          (∀ p, C'.spaceBound p = len w + logStackLen p) ∧
          (∀ p o, C'.peakSpaceBound p o = len w + match o with
            | .push _ => logStackLen p + 1 | .pop | .queryAt _ => logStackLen p) ∧
          C'.initFrontier = 0 ∧ C'.initPeak ≤ extra w ∧
          C'.initTime ≤ (build w : ℝ≥0∞) ∧ C'.initPotential = 0 ∧
          (∀ o, C'.charge o = K) ∧
          C'.outWidth = w ∧ C'.initInput = WordRAM.AddressSpace.empty w ∧ C'.initOutLen = 0 ∧
          C'.encodeOp = (fun o => match o with
            | .push x => WordRAM.AddressSpace.ofList w [0, x]
            | .pop => WordRAM.AddressSpace.ofList w [1]
            | .queryAt i => WordRAM.AddressSpace.ofList w [2, i]) ∧
          C'.outLen = (fun o => match o with | .push _ | .pop => 0 | .queryAt _ => 1) ∧
          C'.decodeOp = (fun o out => match o with
            | .push _ | .pop => some PUnit.unit | .queryAt _ => out.read? 0) := by
  obtain ⟨rAux, wMin₀, K₀, C₀, len₀, extra₀, build₀, P', _, hlen₀, hbd₀, helim⟩ :=
    FourRussians.AddressSpace.elimFriendly_fullWord_obliviousSequence popcountFamily
      (Fin.forall_fin_one.mpr popcountBitOp_fullWordFriendly) popcountLogRaw Cw hδ
  refine ⟨3 + rAux, max 2 wMin₀, K₀ * 12 + 3, C₀ + (K₀ * 8 + 1),
    fun w => len₀ w + 1, fun w => extra₀ w + 1, fun w => K₀ * 8 + build₀ w, P',
    fun w => Nat.add_le_add_right (hlen₀ w) 1, fun {w M} hw => ?_, fun {w} hwm => ?_⟩
  · obtain ⟨hex, hbt⟩ := hbd₀ hw
    have hX : (1 : ℝ) ≤ (max (M : ℝ) 1) ^ δ := Real.one_le_rpow (le_max_right _ _) hδ.le
    have hpad : ((K₀ * 8 + 1 : ℕ) : ℝ) ≤ ((K₀ * 8 + 1 : ℕ) : ℝ) * (max (M : ℝ) 1) ^ δ :=
      le_mul_of_one_le_right (Nat.cast_nonneg _) hX
    have h1 : (1 : ℝ) ≤ ((K₀ * 8 + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 1 (K₀ * 8)
    have h8 : ((K₀ * 8 : ℕ) : ℝ) ≤ ((K₀ * 8 + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ _
    constructor <;> push_cast [add_mul] at hpad h1 h8 ⊢ <;> linarith
  · obtain ⟨C', _, hsp, hpk, hif, hipk, hit, hip, hch, how, hii, hiol, henc, hol, hdec⟩ :=
      helim (randPopcountLogRaw ((le_max_left 2 wMin₀).trans hwm)) (fun _ => le_rfl)
        ((le_max_right 2 wMin₀).trans hwm)
    refine ⟨C', fun p => (hsp p).trans (Nat.add_assoc _ 1 _).symm,
      fun p o => by
        rw [hpk p o]
        cases o <;> dsimp [randPopcountLogRaw, logPeak] <;> omega,
      hif, by
        rw [hipk]
        have := hlen₀ w
        dsimp [FourRussians.AddressSpace.wrapInitPeak, randPopcountLogRaw]
        omega,
      hit.trans_eq (by simp [randPopcountLogRaw, Nat.cast_add, Nat.cast_mul]),
      hip.trans (Nat.mul_zero K₀), hch, how, hii, hiol,
      henc.trans (funext fun o => by cases o <;> rfl),
      hol.trans (funext fun o => by cases o <;> rfl),
      hdec.trans (funext fun o => funext fun _ => by cases o <;> rfl)⟩

/-! ## Non-vacuity examples -/

section NonVacuity

-- Complementary-sum witness on `popcountLogSpec 4` exercised through `randPopcountLogRaw`.
private example :
    ∃ (C : ObliviousSequenceImpl.{0, 0, 0}
        (FourRussians.AddressSpace.capDSCode 0 4 popcountLogRaw) (popcountLogSpec 4) 4 4)
      (ν₀ : PMF (LatentState C.Latent Store))
      (ν_final : PMF (SeqOutcome C.Latent PopcountLogOp.Result Store)) (T_ops : ℝ≥0∞),
      let ops : List PopcountLogOp :=
        [.push 5, .queryAt 0, .pop, .push (5 ^^^ (2 ^ (4 - 1) - 1)), .queryAt 0]
      C.initInv (ν₀.map latentStatePort) ∧
      ExecSteps (FourRussians.AddressSpace.capDSCode 0 4 popcountLogRaw) (popcountLogSpec 4)
        C.Latent 4 4 C.outWidth C.spaceBound C.peakSpaceBound C.encodeOp C.outLen C.decodeOp
        [] ops (ν₀.map SeqOutcome.ofLatentState) ν_final T_ops ∧
      T_ops ≤ 60 ∧ (popcountLogSpec 4).Contract ops (ν_final.map SeqOutcome.transcript) ∧
      ∀ tr ∈ (ν_final.map SeqOutcome.transcript).support,
        ∃ r₁ r₂ : ℕ, tr = [⟨.push 5, ()⟩, ⟨.queryAt 0, r₁⟩, ⟨.pop, ()⟩,
          ⟨.push (5 ^^^ (2 ^ (4 - 1) - 1)), ()⟩, ⟨.queryAt 0, r₂⟩] ∧ r₁ + r₂ = 3 := by
  let ops : List PopcountLogOp :=
    [.push 5, .queryAt 0, .pop, .push (5 ^^^ (2 ^ (4 - 1) - 1)), .queryAt 0]
  let C := randPopcountLogRaw (w := 4) (by decide)
  obtain ⟨ν₀, _, hinv₀⟩ := C.init_exec (by decide)
  obtain ⟨ν_fin, T_ops, hex, hcon, hT⟩ := C.steps_exec ops ν₀
    ⟨by decide, by decide, by decide, by decide, by decide, trivial⟩
    ⟨by decide, by decide, by decide, by decide, by decide, trivial⟩ hinv₀
  let proj : List (Sigma PopcountLogOp.Result) → List (Sigma (popcountFilterSpec 4).Result)
    | [_, ⟨.queryAt _, r₁⟩, _, _, ⟨.queryAt _, r₂⟩] =>
      [⟨.query 5, r₁⟩, ⟨.query (5 ^^^ (2 ^ (4 - 1) - 1)), r₂⟩]
    | _ => []
  have hfc : (popcountFilterSpec 4).Contract [.query 5, .query (5 ^^^ (2 ^ (4 - 1) - 1))]
      ((ν_fin.map SeqOutcome.transcript).map proj) := by
    rw [hcon, PMF.map_comp]
    dsimp only [popcountFilterSpec]
    refine congrArg (fun f => PMF.map f _) (funext fun m => ?_)
    dsimp only [Function.comp_apply, ops, logFold, popcountLogStep, proj]
    simp only [List.nil_append, List.dropLast_singleton, List.getElem!_eq_getElem?_getD,
      List.getElem?_cons_zero, Option.getD_some, List.map_cons, List.map_nil]
    rfl
  have hch : C.initPotential + (ops.map C.charge).sum ≤ 60 := by decide
  refine ⟨C, ν₀, ν_fin, T_ops, hinv₀, hex, hT.trans (by exact_mod_cast hch), hcon, fun tr htr => ?_⟩
  obtain ⟨r₁, r₂, hpr, hsum⟩ := popcountFilterSpec_complementary_sum (w := 4) (x := 5)
    (by decide) hfc ((PMF.mem_support_map_iff _ _ _).mpr ⟨tr, htr, rfl⟩)
  have htr' :
      tr ∈ ((PMF.uniformOfFintype (Fin (2 ^ (4 - 1)))).map (logFold ·.val [] ops)).support :=
    hcon ▸ htr
  supp_cases htr' with ⟨m, _, rfl⟩
  simp only [ops, logFold, popcountLogStep, List.nil_append, List.dropLast_singleton,
    List.getElem!_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some, proj] at hpr ⊢
  have hr1 : (5 ^^^ m.val).bitIndices.length = r₁ :=
    congrArg (fun l : List (Sigma (fun _ : PopcountFilterOp => ℕ)) =>
      match l with | [⟨_, a⟩, _] => a | _ => 0) hpr
  have hr2 : ((5 ^^^ (2 ^ (4 - 1) - 1)) ^^^ m.val).bitIndices.length = r₂ :=
    congrArg (fun l : List (Sigma (fun _ : PopcountFilterOp => ℕ)) =>
      match l with | [_, ⟨_, b⟩] => b | _ => 0) hpr
  exact ⟨r₁, r₂, by rw [hr1, hr2], hsum⟩

-- `randPopcountLog` at `Cw = 1, δ = 1 / 2`, witnessing `M = 2 ^ w` overhead bounds, live
-- `CodeExecStore` initialization with `initInv`, and `ExecSteps` on `[.push 5, .queryAt 0, .pop]`.
private example :
    ∃ (w M r K C_bd : ℕ) (len extra build : ℕ → ℕ) (P' : DSCode .full .standard r)
      (C' : ObliviousSequenceImpl.{0, 0, 0} P' (popcountLogSpec w) w w)
      (ν₀ : PMF (LatentState C'.Latent Store))
      (ν_f : PMF (SeqOutcome C'.Latent PopcountLogOp.Result Store)) (T_ops : ℝ≥0∞),
      M = 2 ^ w ∧ len w ≤ extra w ∧ C'.initPeak ≤ extra w ∧ C'.initTime ≤ (build w : ℝ≥0∞) ∧
      ((extra w : ℕ) : ℝ) ≤ (C_bd : ℝ) * (M : ℝ) ^ (1 / 2 : ℝ) ∧
      ((build w : ℕ) : ℝ) ≤ (C_bd : ℝ) * (M : ℝ) ^ (1 / 2 : ℝ) ∧
      C'.initPotential = 0 ∧ (∀ p, C'.spaceBound p = len w + logStackLen p) ∧
      (∀ o, C'.charge o = K) ∧
      CodeExecStore w P'.initCode C'.initStore C'.initPeakBound C'.initTime
        (ν₀.map LatentState.data) ∧
      C'.initInv (ν₀.map latentStatePort) ∧
      ExecSteps P' (popcountLogSpec w) C'.Latent w w C'.outWidth C'.spaceBound C'.peakSpaceBound
        C'.encodeOp C'.outLen C'.decodeOp [] [.push 5, .queryAt 0, .pop]
        (ν₀.map SeqOutcome.ofLatentState) ν_f T_ops ∧
      (popcountLogSpec w).Contract [.push 5, .queryAt 0, .pop]
        (ν_f.map SeqOutcome.transcript) := by
  obtain ⟨r, wMin, K, C_bd, len, extra, build, P', hlen, hbd_log, helim⟩ :=
    randPopcountLog 1 (δ := 1 / 2) (by norm_num)
  obtain ⟨w, hw, hfit⟩ := exists_fits_sqrt (max 4 wMin) 1 (fun h => (hbd_log h).1)
  have hw_log : w ≤ logWidth 1 (2 ^ w) := by
    simp [logWidth, Nat.log_pow (by decide : 1 < 2)]
  obtain ⟨hex_bd, hb_bd⟩ := hbd_log hw_log
  have h1w : (1 : ℝ) ≤ ((2 ^ w : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_two_pow
  obtain ⟨C', hsp, hpk, _, hipk, hit, hip, hch, _⟩ := helim ((le_max_right 4 wMin).trans hw)
  have hle := hlen w
  have h5 : 5 < 2 ^ w := Fits.mono (by decide : Fits 4 5) ((le_max_left 4 wMin).trans hw)
  obtain ⟨ν₀, he_init, hinv₀⟩ := C'.init_exec (by fits)
  have hfp (p : List PopcountLogOp) (o : PopcountLogOp)
      (h : (match o with | .push _ => logStackLen p + 1 | .pop | .queryAt _ => logStackLen p) ≤ 1) :
      Fits w (C'.peakSpaceBound p o) := by
    rw [hpk p o]
    cases o <;> dsimp only at h ⊢ <;> fits
  obtain ⟨ν_f, T_ops, hsteps, hcon, _⟩ := C'.steps_exec [.push 5, .queryAt 0, .pop] ν₀
    ⟨h5, Nat.zero_lt_one, Nat.zero_lt_one, trivial⟩
    ⟨hfp [] (.push 5) le_rfl, hfp [.push 5] (.queryAt 0) le_rfl,
      hfp [.push 5, .queryAt 0] .pop le_rfl, trivial⟩ hinv₀
  exact ⟨w, 2 ^ w, r, K, C_bd, len, extra, build, P', C', ν₀, ν_f, T_ops, rfl, hle, hipk, hit,
    max_eq_left h1w ▸ hex_bd, max_eq_left h1w ▸ hb_bd, hip, hsp, hch, he_init, hinv₀, hsteps, hcon⟩

end NonVacuity

end Cslib.DataStructure.WordRAM.FourRussians
