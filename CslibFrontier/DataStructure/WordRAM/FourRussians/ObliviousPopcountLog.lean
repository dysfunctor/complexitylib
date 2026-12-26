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
import CslibFrontier.Computability.Program.MapComp
import CslibFrontier.Computability.WordRAM.AddressSpace.RandomizedRename
import CslibFrontier.Computability.WordRAM.AddressSpace.Resize
import CslibFrontier.Computability.WordRAM.FourRussians.AlgoCorollaries
import CslibFrontier.Computability.WordRAM.FourRussians.Realize
import CslibFrontier.DataStructure.WordRAM.AddressSpace.Realize
import CslibFrontier.DataStructure.WordRAM.FourRussians.AddressSpace.ObliviousReduce
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Tactic.Fits
import CslibFrontier.Tactic.SuppCases

/-!
# Certified three-address-space oblivious popcount log

Instantiates `FourRussians.AddressSpace.elimFriendly_fullWord_obliviousSequence` on an oblivious
randomized XOR-masked resizable popcount stack/log (`popcountLogSpec w`) supporting `.push x`,
`.pop`, and random-access `.queryAt i` over `popcountFamily`. A constant-register `.full` `DSCode`
(whose CPU-width-blind operation dispatcher — `¬Code.ReadsWidth`, reading `.state`'s stored cell
width via `Store.width` — is realized from a `Store.Prog` via `Store.Realizes`, with the query
branch typed over a read-only `.state` signature) stores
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

open Cslib.WordRAM
  (AddressSpaceSig BinOp Fits GlueComputable fits_zero fits_self logWidth ResizeMode
    AddressSpaceStore)
open Cslib.WordRAM.Realization (RealizesBounded WordEncoding appendWords memoryCost)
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

/-! ## Raw `popcountFamily` implementation via `Store.Realizes` -/

section Raw

private abbrev Port := ThreeAddressSpacePort
private abbrev LogStore := AddressSpaceStore Port
private abbrev FullSig := ThreeAddressSpaceSig (.readWrite .full)
private abbrev QuerySig := ThreeAddressSpaceSig .readOnly
private abbrev pState : Port := ThreeAddressSpacePort.state
private abbrev pIn : Port := ThreeAddressSpacePort.input
private abbrev pOut : Port := ThreeAddressSpacePort.output
private abbrev LogBasis (lc lf : Option ℕ) := popcountFamily.toBasis .standard lc lf
private abbrev LogWidthBasis :=
  popcountFamily.toWidthBasis (fun _ => 0) id monotone_const monotone_id .standard
private abbrev eU : Unit ↪ (Fin 0 → ℕ) := WordEncoding.encode (α := Unit)
private abbrev eN : ℕ ↪ (Fin 1 → ℕ) := WordEncoding.encode (α := ℕ)
private abbrev LogOpEmit (n : ℕ) :=
  ∀ {r : ℕ}, (Fin 0 → Fin r) → (Fin (0 + n + 1) → Fin r) → Code FullSig LogWidthBasis r

private def logInitPre : Code FullSig (LogBasis none none) 3 :=
  .seq (.op (.alu (.inl .width) 1 Fin.elim0)) <|
  .seq (.op (.const 0 1)) <|
  .seq (.op (.alu (.inl (.bin .sub)) 1 ![1, 0])) <|
  .seq (.op (.alu (.inl (.bin .shiftLeft)) 2 ![0, 1])) <|
  .op (.alu (.inl (.bin .sub)) 2 ![2, 0])

private def logInitCode : Code FullSig (LogBasis none none) 3 :=
  .seq logInitPre <|
  .seq (.rand 1 2) <|
  .seq (.op (.grow 0 pState rfl)) (.op (.store pState rfl 0 1))

private def logEmitOp {n : ℕ} (emit : LogOpEmit n) : Code FullSig LogWidthBasis (n + 3) :=
  emit Fin.elim0 (Fin.castLE (by omega))

-- `.state[0]` holds the sampled mask `m` and `.state[1 .. 1 + st.length)` holds `st`.
private def popcountLogRaw {n : ℕ} (op : Code FullSig LogWidthBasis (n + 3)) :
    DSCode .full (LogBasis none none) (n + 3) where
  initCode := logInitCode.rename (Fin.castLE (Nat.le_add_left 3 n))
  opCode := op.mapSimulates
    (popcountFamily.uncapWidthSim (fun _ => 0) id monotone_const monotone_id)

private theorem querySig_le : QuerySig ≤ FullSig := by
  rintro (⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩)
  exacts [⟨(fun h => by cases h), (fun h => by cases h), (fun h => by cases h)⟩, le_rfl, le_rfl]

private def logPushProg : Store.Prog FullSig Unit := do
  let x ← Store.read pIn 1
  let m ← Store.read pState 0
  let pos ← Store.grow pState rfl
  Store.write pState rfl pos (x ^^^ m)

private def logQueryProg : Store.Prog QuerySig Unit := do
  let i ← Store.read pIn 1
  let v ← Store.read pState (1 + i)
  let _ ← Store.width pState
  Store.write pOut rfl 0 v.bitIndices.length

private def logOpProg : Store.Prog FullSig Unit := do
  let tag ← Store.read pIn 0
  if tag = 0 then logPushProg
  else if tag = 1 then Store.shrink pState rfl
  else Store.weaken querySig_le logQueryProg

private abbrev logOpSafe (w : ℕ) (s : LogStore) : Prop :=
  Fits w 1 ∧ (s pState).width ≤ w ∧ Fits w (s pState).frontier

private abbrev LogOpSpec (n C : ℕ) (emit : LogOpEmit n) : Prop :=
  Store.Realizes.Spec FullSig LogWidthBasis (fun _ : Unit => logOpProg) eU eU
    (fun w _ s => logOpSafe w s) (fun _ _ => 0) n C emit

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

private theorem unifFin_pow_sub_one_map {α : Type*} (w : ℕ) (f : ℕ → α) :
    ((ProbComp.unifFin (2 ^ (w - 1) - 1)).eval.map fun k => f k.val) =
      (PMF.uniformOfFintype (Fin (2 ^ (w - 1)))).map fun m => f m.val := by
  rw [ProbComp.eval_unifFin, ← PMF.uniformOfFintype_map_equiv
    (finCongr (Nat.sub_add_cancel Nat.one_le_two_pow)), PMF.map_comp]
  rfl

private theorem log_init_exec {n w : ℕ} (hw : 2 ≤ w) :
    ∃ ν₀ : PMF (LatentState (Fin (2 ^ (w - 1))) LogStore),
      CodeExecStore w
        (FourRussians.AddressSpace.capMixedCode 0 w
          (logInitCode.rename (Fin.castLE (Nat.le_add_left 3 n))))
        (callStore (zeroAddressSpace w 0) (WordRAM.AddressSpace.empty w) w 0)
        (threeAddressSpacePeak 1 0 0) 8 (ν₀.map LatentState.data) ∧
      (ν₀.map latentStatePort).map LatentState.latent =
        PMF.uniformOfFintype (Fin (2 ^ (w - 1))) ∧
      ∀ t ∈ (ν₀.map latentStatePort).support, LogRep w t.latent [] t.data := by
  have hpow : Fits w (2 ^ (w - 1)) := Nat.pow_lt_pow_right one_lt_two (by omega)
  have hsub : Fits w (2 ^ (w - 1) - 1) := by fits
  let x₀ : Data Port 3 := Data.init (callStore (zeroAddressSpace w 0) (.empty w) w 0)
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
  have d_all : CodeExecDist w (FourRussians.AddressSpace.capMixedCode 0 w logInitCode)
      x₀ pk 8 μ_d :=
    ((CodeExecDist.of_codeExecPeak e_pre).seq_pure
      (d_rand.seq_const d_tail fun _ _ => le_rfl)).congr_dist (PMF.bind_map _ _ _) (by norm_num)
  have hbd_all := d_all.post_bounded (Data.bounded_init w
    (bounded_callStore (bounded_zeroAddressSpace w 0) (WordRAM.AddressSpace.bounded_empty w)))
  refine ⟨μ_u.map fun m => ⟨m, (post m.val).addressSpaces⟩,
    CodeExecStore.of_codeExecDist
      (d_all.rename (f := Fin.castLE (Nat.le_add_left 3 n)) (x := Data.init _)
        (Fin.castLE_injective _))
      (by simp only [μ_d, PMF.map_comp, Function.comp_def, Data.extend_addressSpaces]),
    ((PMF.map_comp _ _ _).trans (PMF.map_comp _ _ _)).trans (PMF.map_id μ_u), fun _ ht => ?_⟩
  supp_cases ht with ⟨_, ⟨m, hm_u, rfl⟩, rfl⟩
  exact ⟨(hbd_all _ ((PMF.mem_support_map_iff _ _ _).mpr ⟨m, hm_u, rfl⟩)).2 pState,
    by simp [latentStatePort, post, Data.set, Data.setAddressSpace],
    by simp [latentStatePort, post, Data.set, Data.setAddressSpace],
    by simp [latentStatePort, post, Data.set, Data.setAddressSpace],
    fun _ hi => absurd hi (Nat.not_lt_zero _)⟩

private theorem realizes_const {σ : AddressSpaceSig Port} {δ : Type} {k : ℕ}
    (enc : δ ↪ (Fin k → ℕ)) (c : ℕ) :
    Store.Realizes σ LogWidthBasis (fun _ => pure c) enc eN
      (fun w _ _ => True ∧ Fits w c) (fun _ _ => 0) :=
  Store.Realizes.of_pure_bounded <|
    RealizesBounded.pure₀ enc eN (fun _ => c) (fun _ _ => c)
      (P := fun _ => True) (bound := fun _ => c) (fun w _ => Fits w c)
      (fun _ _ => rfl) (fun _ => GlueComputable.const c fun _ _ => le_rfl)
      (fun _ _ _ _ h => h)

private theorem realizes_stdBin {σ : AddressSpaceSig Port} {δ : Type} {k : ℕ}
    (enc : δ ↪ (Fin k → ℕ)) (op : BinOp) (i j : Fin k) :
    Store.Realizes σ LogWidthBasis (fun d => pure (op.eval (enc d i) (enc d j))) enc eN
      (fun w d _ => True ∧ Fits w (op.eval (enc d i) (enc d j))) (fun _ _ => 0) :=
  (Store.Realizes.of_pure_bounded (σ := σ) <|
    RealizesBounded.pure₀ (B := .standard) enc eN (fun d => op.eval (enc d i) (enc d j))
      (fun _ v => op.eval (v i) (v j)) (P := fun _ => True)
      (bound := fun v => max (max (v i) (v j)) (op.eval (v i) (v j)))
      (fun w v => Fits w (op.eval (v i) (v j))) (fun _ _ => rfl)
      (fun _ => GlueComputable.bin_standard
        (GlueComputable.proj i fun _ _ => (le_max_left _ _).trans (le_max_left _ _))
        (GlueComputable.proj j fun _ _ => (le_max_right _ _).trans (le_max_left _ _))
        op fun _ _ => le_max_right _ _)
      (fun _ _ hv _ h => max_lt (max_lt (hv i) (hv j)) h)).mapSimulates
    (.ofHom (popcountFamily.baseHomWidth (fun _ => 0) id monotone_const monotone_id .standard))

private theorem realizes_popcount :
    Store.Realizes QuerySig LogWidthBasis
      (fun p : ℕ × ℕ => pure p.2.bitIndices.length) (WordEncoding.encode (α := ℕ × ℕ)) eN
      (fun w p _ => BitOpPre popcountBitOp (some w) w p)
      (fun p _ => memoryCost (bitOpProg popcountBitOp p) ⟨fun _ => 0, 0⟩ + 0) :=
  Store.Realizes.of_bounded_zero
    (popcountFamily.realizesBounded_widthFriendly ⟨0, Nat.zero_lt_one⟩ (fun _ => 0) id
      monotone_const monotone_id)
    (fun _ p _ => validHistory_bitOpProg _ p _)
    (fun w p _ => congrArg Memory.State.frontier (clientState_bitOpProg _ w p _))
    (fun _ ⟨_, _⟩ ⟨_, hv, _⟩ => by
      rw [clientResult_bitOpProg, dite_eq_left hv]
      rfl)

private theorem realizes_logOp :
    Store.Realizes FullSig LogWidthBasis (fun _ : Unit => logOpProg) eU eU
      (fun w _ s => logOpSafe w s) (fun _ _ => 0) := by
  let e1 := appendWords eU eN
  let e3 := appendWords (appendWords e1 eN) eN
  let e5 := appendWords (appendWords e3 eN) eN
  let e7 := appendWords (appendWords e5 eN) eN
  have hpush := (Store.Realizes.read (σ := FullSig) (B := LogWidthBasis) e3 pIn 1).bind <|
    (Store.Realizes.read (appendWords e3 eN) pState 0).bind <|
    (realizes_stdBin e5 .xor 3 4).bind <|
    (Store.Realizes.grow (σ := FullSig) (appendWords e5 eN) pState rfl).bind <|
    Store.Realizes.write (σ := FullSig) e7 pState rfl 6 5
  have hquery := (Store.Realizes.read (σ := QuerySig) (B := LogWidthBasis) e3 pIn 1).bind <|
    (realizes_stdBin (appendWords e3 eN) .add 1 3).bind <|
    (Store.Realizes.read e5 pState 4).bind <|
    (Store.Realizes.width (appendWords e5 eN) pState).bind <|
    (realizes_popcount.reindex (fun d => (e7 d 6, e7 d 5)) e7 ![6, 5]
      (fun _ j => match j with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl)).bind <|
    Store.Realizes.write (σ := QuerySig) (appendWords e7 eN) pOut rfl 0 7
  have hraw := (realizes_const (σ := FullSig) eU 0).bind <|
    (realizes_const e1 1).bind <|
    (Store.Realizes.read (appendWords e1 eN) pIn 0).bind <|
    Store.Realizes.branch (.eq 2 0) hpush <|
    Store.Realizes.branch (.eq 2 1)
      (Store.Realizes.shrink (σ := FullSig) e3 pState rfl) (hquery.weaken querySig_le)
  refine ((hraw.mono_mul 12 ?_).congr (p' := fun _ => logOpProg) ?_).consequence_valid ?_
  · intro _ _
    simp only [memoryCost_bitOpProg]
    split_ifs <;> omega
  · intro _
    dsimp only [logOpProg]
    exact congrArg (PFunctor.FreeM.bind (Store.read (σ := FullSig) pIn 0)) (funext fun _ =>
      ite_congr rfl (fun _ => rfl) (fun _ => ite_congr rfl (fun _ => rfl) (fun _ => rfl)))
  · intro w _ s _ hbd hv ⟨h1, hsw, hfr⟩
    refine ⟨⟨trivial, fits_zero w⟩, ⟨trivial, h1⟩, trivial, ?_⟩
    have hv' : (Store.spec FullSig w).ValidHistory s ((Store.spec FullSig w).clientHistory s
        (if (s pIn).mem 0 = 0 then logPushProg
         else if (s pIn).mem 0 = 1 then Store.shrink pState rfl
         else Store.weaken querySig_le logQueryProg)) := hv.2
    split
    next h0 =>
      rw [ite_eq_left (show (s pIn).mem 0 = 0 from h0)] at hv'
      obtain ⟨⟨_, hx⟩, ⟨_, hm⟩, _⟩ := hv'
      exact ⟨trivial, trivial, ⟨trivial, Nat.xor_lt_two_pow hx hm⟩, trivial, trivial⟩
    next h0 =>
      split
      next _ => exact trivial
      next h1t =>
        rw [ite_eq_right (show (s pIn).mem 0 ≠ 0 from h0),
          ite_eq_right (show (s pIn).mem 0 ≠ 1 from h1t)] at hv'
        obtain ⟨_, ⟨hlt, _⟩, _⟩ := hv'
        have hvf := (hbd pState).mem_fits (1 + (s pIn).mem 1)
        exact ⟨trivial, ⟨trivial, hlt.trans hfr⟩, trivial, trivial,
          ⟨fun _ hk => hsw.trans_eq (Option.some.inj hk), hvf,
            (popcountBitOp_le _ ⟨_, hvf⟩).trans_lt (hsw.trans_lt (fits_self w))⟩, trivial⟩

private theorem codeExecPeak_capMixedCode {r w bound : ℕ}
    {c : Code FullSig LogWidthBasis r} {x : Data Port r} {post : Data Port r → (Port → ℕ) → Prop}
    (h : CodeExecPeak w c x post bound) :
    CodeExecPeak w (FourRussians.AddressSpace.capMixedCode 0 w
      (c.mapSimulates (popcountFamily.uncapWidthSim (fun _ => 0) id monotone_const monotone_id)))
      x post bound := by
  dsimp only [FourRussians.AddressSpace.capMixedCode, Code.mapSimulates]
  rw [Cslib.Program.Code.map_map, Function.id_comp]
  refine (h.map (σ₂ := FullSig) (B' := LogBasis (some 0) (some w)) _ id id id
    (fun _ => rfl) (fun _ _ => rfl) (fun o _ _ he => ?_) (fun _ _ => Iff.rfl)).mono
    (fun _ _ ⟨_, _, hp, rfl, rfl⟩ => hp) le_rfl
  cases o with
  | alu f _ _ => cases f <;> exact ⟨_, rfl, he⟩
  | _ => exact ⟨_, rfl, he⟩

private abbrev logCallStore (w : ℕ) (b : WordRAM.AddressSpace) (o : PopcountLogOp) : LogStore :=
  callStore b (logEncode w o) w (logOutLen o)

private abbrev logNextStore (w : ℕ) (b : WordRAM.AddressSpace) (o : PopcountLogOp) : LogStore :=
  (Store.spec FullSig w).clientState (logCallStore w b o) logOpProg

private theorem log_ofList_pair {w a c : ℕ} (ha : Fits w a) (hc : Fits w c) :
    (WordRAM.AddressSpace.ofList w [a, c]).Bounded :=
  WordRAM.AddressSpace.bounded_ofList_iff.mpr
    (List.forall_mem_cons.mpr ⟨ha, List.forall_mem_cons.mpr ⟨hc, fun _ h => nomatch h⟩⟩)

private theorem log_set_getD (s : LogStore) (t : Port) {o : Option WordRAM.AddressSpace}
    {c : WordRAM.AddressSpace} (ho : o = some c) :
    Function.update s t (o.getD (s t)) t = c := by
  rw [Function.update_self, ho, Option.getD_some]

private theorem log_update_frontier_le {s : LogStore} {pk : Port → ℕ} {t : Port}
    {o : Option WordRAM.AddressSpace} {c : WordRAM.AddressSpace}
    (hs : ∀ p, (s p).frontier ≤ pk p) (ho : o = some c) (hc : c.frontier ≤ pk t)
    (p : Port) : (Function.update s t (o.getD (s t)) p).frontier ≤ pk p := by
  rcases eq_or_ne p t with rfl | hp
  · rwa [log_set_getD _ _ ho]
  · exact (congrArg WordRAM.AddressSpace.frontier (Function.update_of_ne hp _ _)).le.trans (hs p)

private theorem LogRep.of_update {w : ℕ} {m : Fin (2 ^ (w - 1))} {st : List ℕ}
    {b b' : WordRAM.AddressSpace} (hr : LogRep w m st b) (k v fr : ℕ) (st' : List ℕ)
    (hbd : b'.Bounded) (heq : b' = ⟨b.width, fr, Function.update b.mem k v⟩)
    (hfr : fr = 1 + st'.length) (hk0 : 0 < k) (hk : k ≤ 1 + st.length)
    (hpre : ∀ i, 1 + i < k → st'[i]? = st[i]?)
    (htop : ∀ i, k ≤ 1 + i → i < st'.length → 1 + i = k ∧ st'[i]? = some v) :
    LogRep w m st' b' := by
  subst heq
  refine ⟨hbd, hr.width_eq, hfr, (Function.update_of_ne (by omega) _ _).trans hr.mask_eq,
    fun i hi => ?_⟩
  dsimp only
  by_cases hlt : 1 + i < k
  · rw [Function.update_of_ne (by omega), hr.elem_eq i (by omega),
      List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD, hpre i hlt]
  · obtain ⟨rfl, hq⟩ := htop i (by omega) hi
    rw [Function.update_self, List.getElem!_eq_getElem?_getD, hq, Option.getD_some]

private theorem log_run_op {n C w : ℕ} {emit : LogOpEmit n} {m : Fin (2 ^ (w - 1))}
    {st : List ℕ} {b : WordRAM.AddressSpace} {pref : List PopcountLogOp} {o : PopcountLogOp}
    (hspec : LogOpSpec n C emit) (hw : 2 ≤ w) (hr : LogRep w m st b)
    (hlen : st.length = logStackLen pref) (hpk : Fits w (logPeak pref o))
    (hin : (logEncode w o).Bounded)
    (hv : (Store.spec FullSig w).ValidHistory (logCallStore w b o)
      ((Store.spec FullSig w).clientHistory (logCallStore w b o) logOpProg))
    (hc : Store.cost logOpProg (logCallStore w b o) ≤ 5)
    (hp : (∀ p, (logCallStore w b o p).frontier ≤
        threeAddressSpacePeak (logPeak pref o) (logEncode w o).frontier (logOutLen o) p) →
      ∀ p, Store.peak logOpProg (logCallStore w b o) p ≤
        threeAddressSpacePeak (logPeak pref o) (logEncode w o).frontier (logOutLen o) p) :
    CodeExecStore w
      (FourRussians.AddressSpace.capDSCode 0 w (popcountLogRaw (logEmitOp emit))).opCode
      (logCallStore w b o)
      (threeAddressSpacePeak (logPeak pref o) (logEncode w o).frontier (logOutLen o))
      ((C * 6 : ℕ) : ℝ≥0∞) (PMF.pure (logNextStore w b o)) ∧
    (logNextStore w b o pState).Bounded := by
  have hfr : b.frontier ≤ logPeak pref o := by
    have := hr.frontier_eq
    cases o <;> dsimp only [logPeak] <;> omega
  have h0 (p : Port) : (logCallStore w b o p).frontier ≤
      threeAddressSpacePeak (logPeak pref o) (logEncode w o).frontier (logOutLen o) p := by
    rcases p with ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩
    exacts [hfr, le_rfl, le_rfl]
  have hx := Data.bounded_init (r := n + 3) w
    (bounded_callStore (outWidth := w) (outLen := logOutLen o) hr.bounded hin)
  obtain ⟨_, hrun⟩ := hspec (r := n + 3) Fin.elim0 (Fin.castLE (by omega))
    (Fin.castLE_injective _) (fun i => i.elim0)
  obtain ⟨y, hex, hm, _, _⟩ := hrun w () (Data.init _) hx (funext fun i => i.elim0)
    ⟨WordRAM.fits_one (by omega), hr.width_eq.le, hfr.trans_lt hpk⟩ hv
  obtain ⟨y₀, _, ⟨hy₀, _⟩, hy_bd⟩ := (hex.post_bounded hx).exists_post
  subst y₀
  have hex' := (codeExecPeak_capMixedCode hex).mono
    (fun _ _ ⟨hz, hq⟩ => And.intro hz fun p => (hq p).trans (hp h0 p))
    (Nat.mul_le_mul_left C (Nat.succ_le_succ hc))
  exact ⟨CodeExecStore.of_codeExecDist (.of_codeExecPeak hex')
    ((PMF.pure_map Data.addressSpaces y).trans (congrArg PMF.pure hm)),
    Eq.mp (congrArg (fun s : LogStore => (s pState).Bounded) hm) (hy_bd.2 pState)⟩

private theorem log_step_exec {n C w : ℕ} {emit : LogOpEmit n} (hspec : LogOpSpec n C emit)
    (hw : 2 ≤ w) (pref : List PopcountLogOp) (o : PopcountLogOp)
    {m : Fin (2 ^ (w - 1))} {st : List ℕ} {b : WordRAM.AddressSpace}
    (hlen : st.length = logStackLen pref) (hr : LogRep w m st b)
    (hval : match o with
      | .push x => x < 2 ^ w | .pop => 0 < logStackLen pref | .queryAt i => i < logStackLen pref)
    (hpk : Fits w (logPeak pref o)) :
    (logEncode w o).Bounded ∧
    CodeExecStore w
      (FourRussians.AddressSpace.capDSCode 0 w (popcountLogRaw (logEmitOp emit))).opCode
      (logCallStore w b o)
      (threeAddressSpacePeak (logPeak pref o) (logEncode w o).frontier (logOutLen o))
      ((C * 6 : ℕ) : ℝ≥0∞) (PMF.pure (logNextStore w b o)) ∧
    LogRep w m (popcountLogStep m.val st o).1 (logNextStore w b o pState) ∧
    logDecode o (logNextStore w b o pOut) = some (popcountLogStep m.val st o).2 := by
  have hfr := hr.frontier_eq
  cases o with
  | push x =>
    have hm : Fits w m.val := m.isLt.trans (Nat.pow_lt_pow_right one_lt_two (by omega))
    have hle : b.frontier + 1 ≤ 1 + logStackLen pref + 1 := by omega
    have hpg := (push?_eq_some (t := b)).mpr ⟨fits_zero b.width, rfl⟩
    let s₁ := Function.update (logCallStore w b (.push x)) pState ((b.push? 0).getD b)
    have hs₁ : s₁ pState = _ := log_set_getD (logCallStore w b (.push x)) pState hpg
    have hwr : b.frontier < (s₁ pState).frontier ∧ Fits (s₁ pState).width (x ^^^ b.mem 0) := by
      simp only [hs₁, hr.width_eq, hr.mask_eq]
      exact ⟨Nat.lt_succ_self _, Nat.xor_lt_two_pow hval hm⟩
    have hw₂ := (write?_eq_some (t := s₁ pState)).mpr ⟨hwr.1, hwr.2, rfl⟩
    have hal : (st ++ [x ^^^ m.val]).length = st.length + 1 := List.length_append
    obtain ⟨he, hbd'⟩ := log_run_op hspec hw hr hlen hpk (log_ofList_pair (fits_zero w) hval)
      ⟨⟨Nat.zero_lt_two, fits_zero w⟩, ⟨Nat.one_lt_two, hval⟩,
        ⟨show 0 < b.frontier by omega, hr.mask_eq.le.trans_lt hm⟩, hle.trans_lt hpk, hwr, trivial⟩
      le_rfl (fun h0 p =>
        let hp₁ := log_update_frontier_le (t := pState) h0 hpg hle
        max_le (h0 p) (max_le (h0 p) (max_le (h0 p) (max_le (h0 p) (max_le (hp₁ p)
          (log_update_frontier_le (t := pState) hp₁ hw₂ (hp₁ pState) p))))))
    exact ⟨log_ofList_pair (fits_zero w) hval, he,
      hr.of_update b.frontier (x ^^^ m.val) (b.frontier + 1) (st ++ [x ^^^ m.val]) hbd'
        ((log_set_getD s₁ pState hw₂).trans (by simp only [hs₁, Function.update_idem, hr.mask_eq]))
        (by omega) (by omega) hfr.le (fun _ _ => List.getElem?_append_left (by omega))
        (fun i _ _ => ⟨by omega, by
          rw [show i = st.length by omega, List.getElem?_concat_length]⟩), rfl⟩
  | pop =>
    have ⟨hpos, hdl⟩ : 0 < st.length ∧ _ := ⟨lt_of_lt_of_eq hval hlen.symm, st.length_dropLast⟩
    have h1 : Fits w 1 := WordRAM.fits_one (by omega)
    have hin := bounded_ofList_iff.mpr (List.forall_mem_singleton.mpr h1)
    have hpop := (pop?_eq_some (t := b)).mpr ⟨by omega, rfl⟩
    obtain ⟨he, hbd'⟩ := log_run_op hspec hw hr hlen hpk hin
      ⟨⟨Nat.zero_lt_one, h1⟩, show 1 ≤ b.frontier by omega, trivial⟩ (show 2 ≤ 5 by decide)
      (fun h0 p => max_le (h0 p) (max_le (h0 p)
        (log_update_frontier_le (t := pState) h0 hpop ((Nat.sub_le _ 1).trans (h0 pState)) p)))
    exact ⟨hin, he, hr.of_update (b.frontier - 1) 0 (b.frontier - 1) st.dropLast hbd'
      (log_set_getD (logCallStore w b .pop) pState hpop) (by omega) (by omega) (by omega)
      (fun _ _ => by rw [List.getElem?_dropLast, ite_eq_left (by omega)]) (fun _ _ _ => by omega),
      rfl⟩
  | queryAt i =>
    have hidx : i < st.length := lt_of_lt_of_eq hval hlen.symm
    have h2 : Fits w 2 := Fits.mono (show 2 < 2 ^ 2 by decide) hw
    have hi : Fits w i := (show i < 1 + logStackLen pref by omega).trans hpk
    have hv : Fits w (b.mem (1 + i)) := hr.width_eq ▸ hr.bounded.1 (1 + i) (by omega)
    have hpf := (popcountBitOp_le w ⟨b.mem (1 + i), hv⟩).trans_lt (fits_self w)
    have hwq := (write?_eq_some (t := ⟨w, 1, fun _ => 0⟩) (a := 0)
      (v := (b.mem (1 + i)).bitIndices.length)).mpr ⟨Nat.one_pos, hpf, rfl⟩
    obtain ⟨he, _⟩ := log_run_op hspec hw hr hlen hpk (log_ofList_pair h2 hi)
      ⟨⟨Nat.zero_lt_two, h2⟩, ⟨Nat.one_lt_two, hi⟩, ⟨show 1 + i < b.frontier by omega, hv⟩,
        hr.width_eq.le.trans_lt (fits_self w), ⟨Nat.zero_lt_one, hpf⟩, trivial⟩
      le_rfl (fun h0 p => max_le (h0 p) (max_le (h0 p) (max_le (h0 p) (max_le (h0 p) (max_le (h0 p)
        (log_update_frontier_le (t := pOut) h0 hwq (h0 pOut) p))))))
    have hst : logNextStore w b (.queryAt i) pState = b :=
      (congrFun (Store.clientState_weaken querySig_le w logQueryProg
        (logCallStore w b (.queryAt i))) pState).trans (Store.clientState_ro w logQueryProg _ rfl)
    refine ⟨log_ofList_pair h2 hi, he, hst.symm ▸ hr, read?_eq_some.mpr ?_⟩
    rw [show logNextStore w b (.queryAt i) pOut = _ from log_set_getD _ pOut hwq]
    exact ⟨Nat.one_pos, by simp only [Function.update_self, hr.elem_eq i hidx, popcountLogStep]⟩

private theorem log_steps_exec {n C w : ℕ} {emit : LogOpEmit n} (hspec : LogOpSpec n C emit)
    (hw : 2 ≤ w) :
    ∀ (rem pref : List PopcountLogOp)
      (m_st : Fin (2 ^ (w - 1)) → List ℕ)
      (tr : Fin (2 ^ (w - 1)) → List (Sigma PopcountLogOp.Result))
      (ν : PMF (SeqOutcome (Fin (2 ^ (w - 1))) (popcountLogSpec w).Result LogStore)),
      ν.map SeqOutcome.latent = PMF.uniformOfFintype (Fin (2 ^ (w - 1))) →
      (∀ t ∈ ν.support, (m_st t.latent).length = logStackLen pref ∧
        LogRep w t.latent (m_st t.latent) (t.data pState) ∧ t.transcript = tr t.latent) →
      popcountLogValid w (logStackLen pref) rem →
      ObliviousPeakFits w logPeak pref rem →
      ∃ ν_fin,
        ExecSteps (FourRussians.AddressSpace.capDSCode 0 w (popcountLogRaw (logEmitOp emit)))
          (popcountLogSpec w) (Fin (2 ^ (w - 1))) w w w (fun p => 1 + logStackLen p) logPeak
          (logEncode w) logOutLen logDecode pref rem ν ν_fin
          (((rem.map fun _ => C * 6).sum : ℕ) : ℝ≥0∞) ∧
        ν_fin.map SeqOutcome.transcript =
          (PMF.uniformOfFintype (Fin (2 ^ (w - 1)))).map fun m =>
            tr m ++ logFold m.val (m_st m) rem
  | [], pref, _, tr, ν, hlat, hinv, _, _ => by
    refine ⟨ν, ?_, ?_⟩
    · rw [List.map_nil, List.sum_nil, Nat.cast_zero]
      exact .nil pref ν
    rw [← hlat, PMF.map_comp]
    exact Cslib.Probability.PMF.map_congr_on_support ν _ _ fun t ht =>
      (hinv t ht).elim fun _ h => h.2.trans (List.append_nil _).symm
  | o :: os, pref, m_st, tr, ν, hlat, hinv, hval, hpk => by
    have hst_t (t) (ht : t ∈ ν.support) := (hinv t ht).elim fun hl h =>
      log_step_exec hspec hw pref o hl h.1 (by cases o <;> exact hval.1) hpk.1
    let μ_step (t : SeqOutcome (Fin (2 ^ (w - 1))) (popcountLogSpec w).Result LogStore) :
        PMF (StepOutcome (Fin (2 ^ (w - 1))) ((popcountLogSpec w).Result o) LogStore) :=
      PMF.pure ⟨t.latent, logNextStore w (t.data pState) o,
        (popcountLogStep t.latent.val (m_st t.latent) o).2⟩
    let ν₁ := ν.bind fun t => (μ_step t).map (t.appendStep o)
    have hlen' (t) (ht : t ∈ ν.support) :
        (popcountLogStep t.latent.val (m_st t.latent) o).1.length = logStackLen (pref ++ [o]) := by
      cases o <;> simp [popcountLogStep, (hinv t ht).1, logStackLen_snoc]
    have hlat₁ : ν₁.map SeqOutcome.latent = PMF.uniformOfFintype (Fin (2 ^ (w - 1))) := by
      rw [← hlat, PMF.map_bind]
      simp only [μ_step, PMF.pure_map, SeqOutcome.appendStep]
      rfl
    obtain ⟨ν_fin, hrest, hcon⟩ := log_steps_exec hspec hw os (pref ++ [o])
      (fun m => (popcountLogStep m.val (m_st m) o).1)
      (fun m => tr m ++ [⟨o, (popcountLogStep m.val (m_st m) o).2⟩]) ν₁ hlat₁ (fun _ hu => by
        supp_cases hu [ν₁, μ_step] with ⟨t, ht, rfl⟩
        obtain ⟨⟨_, _, htr⟩, _, _, hr', _⟩ := And.intro (hinv t ht) (hst_t t ht)
        exact ⟨hlen' t ht, hr', by
          simp only [SeqOutcome.appendStep, htr]
          rfl⟩)
      (by cases o <;> simpa only [logStackLen_snoc] using hval.2) hpk.2
    have hcost : (∑' t, ν t * ((C * 6 : ℕ) : ℝ≥0∞)) + (((os.map fun _ => C * 6).sum : ℕ) : ℝ≥0∞) =
        ((((o :: os).map fun _ => C * 6).sum : ℕ) : ℝ≥0∞) := by
      rw [ENNReal.tsum_mul_right, ν.tsum_coe, one_mul, List.map_cons, List.sum_cons, Nat.cast_add]
    refine ⟨ν_fin, hcost ▸ .cons (μ_step := μ_step) (T_step := fun _ => ((C * 6 : ℕ) : ℝ≥0∞))
      (fun t ht => ?_) hrest, by
        simpa only [logFold, List.append_assoc, List.singleton_append] using hcon⟩
    obtain ⟨⟨_, hr, _⟩, hin_bd, he, h', hd⟩ := And.intro (hinv t ht) (hst_t t ht)
    refine ⟨hr.bounded, hr.width_eq, hin_bd,
      by simpa only [μ_step, PMF.pure_map] using he, fun _ hq => ?_⟩
    rw [(PMF.mem_support_pure_iff _ _).mp hq]
    exact ⟨h'.bounded, h'.width_eq, (h'.frontier_eq.trans (congrArg (1 + ·) (hlen' t ht))).le, hd⟩

private noncomputable def randPopcountLogRaw {n C w : ℕ} {emit : LogOpEmit n}
    (hspec : LogOpSpec n C emit) (hw : 2 ≤ w) :
    ObliviousSequenceImpl.{0, 0, 0}
      (FourRussians.AddressSpace.capDSCode 0 w (popcountLogRaw (logEmitOp emit)))
      (popcountLogSpec w) w w where
  Latent := Fin (2 ^ (w - 1))
  spaceBound p := 1 + logStackLen p
  peakSpaceBound := logPeak
  initFrontier := 0
  initPeak := 1
  initTime := 8
  charge _ := C * 6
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
    obtain ⟨ν_fin, hst, hcon⟩ := log_steps_exec hspec hw ops [] (fun _ => []) (fun _ => [])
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
  obtain ⟨n, C, emit, hspec⟩ := realizes_logOp
  obtain ⟨rAux, wMin₀, K₀, C₀, len₀, extra₀, build₀, P', _, hlen₀, hbd₀, helim⟩ :=
    FourRussians.AddressSpace.elimFriendly_fullWord_obliviousSequence popcountFamily
      (Fin.forall_fin_one.mpr popcountBitOp_fullWordFriendly)
      (popcountLogRaw (logEmitOp emit)) Cw hδ
  refine ⟨n + 3 + rAux, max 2 wMin₀, K₀ * (C * 6) + 3, C₀ + (K₀ * 8 + 1),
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
      helim (randPopcountLogRaw hspec ((le_max_left 2 wMin₀).trans hwm)) (fun _ => le_rfl)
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
    ∃ (r K : ℕ) (P : DSCode .full (LogBasis none none) r)
      (C : ObliviousSequenceImpl.{0, 0, 0}
        (FourRussians.AddressSpace.capDSCode 0 4 P) (popcountLogSpec 4) 4 4)
      (ν₀ : PMF (LatentState C.Latent LogStore))
      (ν_final : PMF (SeqOutcome C.Latent PopcountLogOp.Result LogStore)) (T_ops : ℝ≥0∞),
      let ops : List PopcountLogOp :=
        [.push 5, .queryAt 0, .pop, .push (5 ^^^ (2 ^ (4 - 1) - 1)), .queryAt 0]
      ¬P.opCode.ReadsWidth ∧ C.initPotential = 0 ∧ (∀ o, C.charge o = K) ∧
      C.initInv (ν₀.map latentStatePort) ∧
      ExecSteps (FourRussians.AddressSpace.capDSCode 0 4 P) (popcountLogSpec 4)
        C.Latent 4 4 C.outWidth C.spaceBound C.peakSpaceBound C.encodeOp C.outLen C.decodeOp
        [] ops (ν₀.map SeqOutcome.ofLatentState) ν_final T_ops ∧
      T_ops ≤ ((5 * K : ℕ) : ℝ≥0∞) ∧
      (popcountLogSpec 4).Contract ops (ν_final.map SeqOutcome.transcript) ∧
      ∀ tr ∈ (ν_final.map SeqOutcome.transcript).support,
        ∃ r₁ r₂ : ℕ, tr = [⟨.push 5, ()⟩, ⟨.queryAt 0, r₁⟩, ⟨.pop, ()⟩,
          ⟨.push (5 ^^^ (2 ^ (4 - 1) - 1)), ()⟩, ⟨.queryAt 0, r₂⟩] ∧ r₁ + r₂ = 3 := by
  obtain ⟨n, K₀, emit, hspec⟩ := realizes_logOp
  have hnw := (hspec (r := n + 3) Fin.elim0 (Fin.castLE (by omega))
    (Fin.castLE_injective _) (fun i => i.elim0)).1
  let ops : List PopcountLogOp :=
    [.push 5, .queryAt 0, .pop, .push (5 ^^^ (2 ^ (4 - 1) - 1)), .queryAt 0]
  let C := randPopcountLogRaw hspec (w := 4) (by decide)
  obtain ⟨ν₀, _, hinv₀⟩ := C.init_exec (show 1 < 2 ^ 4 by decide)
  have hpk2 : Fits 4 2 := show 2 < 2 ^ 4 by decide
  obtain ⟨ν_fin, T_ops, hex, hcon, hT⟩ := C.steps_exec ops ν₀
    ⟨by decide, by decide, by decide, by decide, by decide, trivial⟩
    ⟨hpk2, hpk2, hpk2, hpk2, hpk2, trivial⟩ hinv₀
  have hch : C.initPotential + (ops.map C.charge).sum ≤ 5 * (K₀ * 6) := by
    change 0 + (ops.map fun _ => K₀ * 6).sum ≤ 5 * (K₀ * 6)
    rw [Nat.zero_add, List.map_const', List.sum_replicate_nat]
    exact le_rfl
  refine ⟨n + 3, K₀ * 6, popcountLogRaw (logEmitOp emit), C, ν₀, ν_fin, T_ops,
    fun h => hnw (Code.readsWidth_of_mapSimulates _ h), rfl, fun _ => rfl, hinv₀, hex,
    hT.trans (by exact_mod_cast hch), hcon, fun tr htr => ?_⟩
  have htr' :
      tr ∈ ((PMF.uniformOfFintype (Fin (2 ^ (4 - 1)))).map (logFold ·.val [] ops)).support :=
    hcon ▸ htr
  supp_cases htr' with ⟨m, _, rfl⟩
  simp only [ops, logFold, popcountLogStep, List.nil_append, List.dropLast_singleton,
    List.getElem!_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some]
  have hsum : ∀ k : Fin 8, (5 ^^^ k.val).bitIndices.length +
      ((5 ^^^ (2 ^ (4 - 1) - 1)) ^^^ k.val).bitIndices.length = 3 := by decide
  exact ⟨_, _, rfl, hsum m⟩

-- `randPopcountLog` at `Cw = 1, δ = 1 / 2`, witnessing `M = 2 ^ w` overhead bounds, live
-- `CodeExecStore` initialization with `initInv`, and `ExecSteps` on `[.push 5, .queryAt 0, .pop]`.
private example :
    ∃ (w M r K C_bd : ℕ) (len extra build : ℕ → ℕ) (P' : DSCode .full .standard r)
      (C' : ObliviousSequenceImpl.{0, 0, 0} P' (popcountLogSpec w) w w)
      (ν₀ : PMF (LatentState C'.Latent LogStore))
      (ν_f : PMF (SeqOutcome C'.Latent PopcountLogOp.Result LogStore)) (T_ops : ℝ≥0∞),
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
