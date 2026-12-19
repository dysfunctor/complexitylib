/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeLocalDecodePolyTime
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeLocalOwnersRoot
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy

/-!
# Compact local recipe decoding without width-indexed tables

`LocalDecodeIteration.lean` stores every realized leaf `StageData` / `CopyStageData` and width
table in `LocalHead`, making the head grow as `(W + 1) ^ D_T` with unary widths `W ≈ m ^ (1 / 20)`.
Once summed over all terminal vertices, that exceeds the short-clock budget `small`.

This module defines a **compact head** (`Recipe.CompactHead`) whose encoding size is independent
of unary `W`:

* `Recipe.CompactReg`: nine primitive binary arithmetic instructions (`word`, binary `const`,
  `sum`, `balanced`, `gridCopies`, `gridDir`, `linear`, `mul`, `sub`). Every register value is
  computed in binary (`encNat`) and capped by `bound = root ^ 10` (`root ≈ m ^ (1 / 40)`), so
  no width tables are stored and adversarial inputs cannot blow up bit lengths.
* `Recipe.CompactCatalog`: the fixed `O_T(1)` table of grid shapes and scalar indices that
  depends only on the compressor `T` (fixed before `n`, hence zero bits in each job).
* `Recipe.CompactOp`: postfix recipe operations whose leaves hold only structural routing indices
  and register indices (`CompactPiece`, `CompactStageSpec`, `CompactCopyStageSpec`).
* `Recipe.decodeCompactRecipe`: runs `runCompactRegs`, materializes each leaf into a singleton
  `Recipe.TOp` using unary fuel `root ^ 10`, and invokes the existing `Recipe.evalOps`.

## Main results

* `Recipe.computableInPolyTime_decodeCompactRecipe`: decoding a compact head is polynomial-time
  in the unary fuel `root`, the encoded compact head, and the halo bits.
* `Recipe.computableInPolyTime_compactLocalVerdict`: the full local job verdict (compact decode
  + owner plan + root-clock owner check + binary witness cap) is polynomial-time.
* `Recipe.length_eCompactHead_le`: the encoded compact head has size polynomial in the number of
  registers/ops, structural indices, and **binary** bit-length of `.const` widths (no unary `W`).
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.Recipe

open Turing Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime Universal

/-! ### Helper combinators -/

/-- Maximum element of a list of naturals, defaulting to `0`. -/
def listMax (xs : List ℕ) : ℕ :=
  xs.foldl max 0

theorem listMax_le_of_forall {xs : List ℕ} {b : ℕ} (h : ∀ x ∈ xs, x ≤ b) : listMax xs ≤ b :=
  (List.max_le_iff (List.cons_ne_nil 0 xs)).mpr (List.forall_mem_cons.mpr ⟨Nat.zero_le b, h⟩)

/-- Polynomial-time binary maximum of two naturals. -/
theorem binary_max : ComputableInPolyTime (fun p : ℕ × ℕ => max p.1 p.2)
    (encProd encNat encNat) encNat :=
  ComputableInPolyTime.binary_max' (fst encNat encNat) (snd encNat encNat)

/-- Polynomial-time binary minimum of two naturals. -/
theorem binary_min : ComputableInPolyTime (fun p : ℕ × ℕ => min p.1 p.2)
    (encProd encNat encNat) encNat :=
  ComputableInPolyTime.binary_min' (fst encNat encNat) (snd encNat encNat)

/-- Binary minimum of two computed binary naturals. -/
theorem binary_min' {γ : Type} {encIn : γ ↪ List Bool} {f g : γ → ℕ}
    (hf : ComputableInPolyTime f encIn encNat) (hg : ComputableInPolyTime g encIn encNat) :
    ComputableInPolyTime (fun x => min (f x) (g x)) encIn encNat :=
  binary_min.comp (hf.prod hg)

/-- Maximum of a list of binary naturals is polynomial-time. -/
theorem computableInPolyTime_listMax :
    ComputableInPolyTime listMax (encList encNat) encNat :=
  foldl' (encA := encNat) (encL := encList encNat) (encB := encNat)
    (list := id) (init := fun _ => 0) (step := max) id' (const 0) binary_max
    (B := fun l => (encList encNat l).length) .self (fun l i _ => by
      have mem : (l.take i).foldl max 0 ∈ 0 :: l.take i := List.max_mem (List.cons_ne_nil _ _)
      rcases List.mem_cons.mp mem with zero | inside
      · simp [zero]
      · exact length_le_encList_of_mem encNat (List.mem_of_mem_take inside))

/-- Deduplicating a framed list of elements with an injective encoding is polynomial-time. -/
theorem computableInPolyTime_dedup {α : Type} [BEq α] [LawfulBEq α] [DecidableEq α]
    (enc : α ↪ List Bool) :
    ComputableInPolyTime (List.dedup : List α → List α) (encList enc) (encList enc) :=
  ComputableInPolyTime.dedup id'

/-! ### Compact register programs -/

/-- One register instruction of a compact local decoder. All computed register values are binary
naturals, capped at `bound = root ^ 10`. -/
inductive CompactReg
  /-- LSB-first value of halo input bits at the given positions. -/
  | word (pos : List ℕ)
  /-- Binary constant (e.g., an initial arc width `W` or `0`). -/
  | const (val : ℕ)
  /-- Sum of earlier registers. -/
  | sum (regs : List ℕ)
  /-- Balanced block size `v / parts + if idx < v % parts then 1 else 0`. -/
  | balanced (reg parts idx : ℕ)
  /-- Grid copy count `listMax regs / denom + 1`. -/
  | gridCopies (regs : List ℕ) (denom : ℕ)
  /-- Grid direction `valReg / (copiesReg * power) + 1`. -/
  | gridDir (valReg copiesReg power : ℕ)
  /-- Linear combination `mulReg * coeff + addReg`. -/
  | linear (mulReg coeff addReg : ℕ)
  /-- Product of two registers. -/
  | mul (a b : ℕ)
  /-- Truncated subtraction of two registers. -/
  | sub (a b : ℕ)
  deriving DecidableEq, Repr

/-- Encoding of a compact register instruction. Only `.const` carries a binary natural (`encNat`);
every register index, halo position, and compressor constant is small (`encUnary`). -/
enc_inductive eCompactReg : CompactReg where
  | word : (encList encUnary)
  | const : encNat
  | sum : (encList encUnary)
  | balanced : encUnary, encUnary, encUnary
  | gridCopies : (encList encUnary), encUnary
  | gridDir : encUnary, encUnary, encUnary
  | linear : encUnary, encUnary, encUnary
  | mul : encUnary, encUnary
  | sub : encUnary, encUnary

attribute [nolint defsWithUnderscore] eCompactReg_toSum eCompactReg_elim

/-- Uncapped value of a compact register instruction. -/
def CompactReg.evalRaw (input : List Bool) (regs : List ℕ) : CompactReg → ℕ
  | .word pos => BitString.lsbValue (pos.map (input.getD · false))
  | .const val => val
  | .sum rs => (rs.map (regs.getD · 0)).sum
  | .balanced r parts idx =>
    let v := regs.getD r 0
    v / parts + if idx < v % parts then 1 else 0
  | .gridCopies rs denom => listMax (rs.map (regs.getD · 0)) / denom + 1
  | .gridDir valReg copiesReg power =>
    regs.getD valReg 0 / (regs.getD copiesReg 0 * power) + 1
  | .linear mulReg coeff addReg =>
    regs.getD mulReg 0 * coeff + regs.getD addReg 0
  | .mul a b => regs.getD a 0 * regs.getD b 0
  | .sub a b => regs.getD a 0 - regs.getD b 0

/-- Run a compact register program, capping every register value by `bound` so register widths stay
logarithmic in `bound` even on adversarial inputs. -/
def runCompactRegs (bound : ℕ) (input : List Bool) (prog : List CompactReg) : List ℕ :=
  prog.foldl (fun rs g => rs ++ [min bound (g.evalRaw input rs)]) []

@[simp] theorem runCompactRegs_nil (bound : ℕ) (input : List Bool) :
    runCompactRegs bound input [] = [] := rfl

theorem runCompactRegs_concat (bound : ℕ) (input : List Bool) (prog : List CompactReg)
    (g : CompactReg) :
    runCompactRegs bound input (prog ++ [g]) =
      runCompactRegs bound input prog ++
        [min bound (g.evalRaw input (runCompactRegs bound input prog))] := by
  simp [runCompactRegs, List.foldl_append]

@[simp] theorem length_runCompactRegs (bound : ℕ) (input : List Bool) (prog : List CompactReg) :
    (runCompactRegs bound input prog).length = prog.length := by
  induction prog using List.reverseRecOn with
  | nil => rfl
  | append_singleton prog g ih => simp [runCompactRegs_concat, ih]

theorem runCompactRegs_take (bound : ℕ) (input : List Bool) (prog : List CompactReg) (i : ℕ) :
    runCompactRegs bound input (prog.take i) = (runCompactRegs bound input prog).take i := by
  induction prog using List.reverseRecOn with
  | nil => simp
  | append_singleton prog g ih =>
    rw [runCompactRegs_concat]
    rcases Nat.lt_or_ge i (prog.length + 1) with hi | hi
    · rcases Nat.lt_or_ge i prog.length with hi' | hi'
      · rw [List.take_append_of_le_length hi'.le, ih,
          List.take_append_of_le_length (by simpa using hi'.le)]
      · have hi'' : i = prog.length := by omega
        subst hi''
        rw [List.take_append_of_le_length le_rfl, List.take_length,
          List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
    · rw [List.take_of_length_le (by simpa using hi), List.take_of_length_le (by simpa using hi),
        runCompactRegs_concat]

theorem getD_runCompactRegs_take (bound : ℕ) (input : List Bool) (prog : List CompactReg)
    {k i : ℕ} (h : k < i) :
    (runCompactRegs bound input (prog.take i)).getD k 0 =
      (runCompactRegs bound input prog).getD k 0 := by
  rw [runCompactRegs_take, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_take_of_lt h]

theorem getD_runCompactRegs (bound : ℕ) (input : List Bool) (prog : List CompactReg)
    {i : ℕ} (h : i < prog.length) :
    (runCompactRegs bound input prog).getD i 0 =
      min bound (prog[i].evalRaw input (runCompactRegs bound input (prog.take i))) := by
  have hsplit : prog.take (i + 1) = prog.take i ++ [prog[i]] :=
    List.take_succ_eq_append_getElem h
  have hlen : (runCompactRegs bound input (prog.take i)).length = i := by simp; omega
  rw [← getD_runCompactRegs_take bound input prog (Nat.lt_succ_self i), hsplit,
    runCompactRegs_concat]
  simp [List.getD_eq_getElem?_getD, hlen]

/-- Evaluating a single compact register instruction is polynomial-time. -/
theorem computableInPolyTime_compactReg_evalRaw :
    ComputableInPolyTime
      (fun p : (List Bool × List ℕ) × CompactReg => p.2.evalRaw p.1.1 p.1.2)
      (encProd (encProd encBits (encList encNat)) eCompactReg) encNat := by
  let encP := encProd encBits (encList encNat)
  let indices := encList encUnary
  have env := fst encP indices
  have ids := snd encP indices
  obtain ⟨toList, toBits⟩ := bits_encList_polyTime encBool
  have bits := mapWith (listGetD (encA := encBool) false) (toList.comp env.fst') ids
  have word := lsbValue_polyTime (toBits.comp bits)
  have values := mapWith (listGetD (encA := encNat) 0) env.snd' ids
  -- Balanced blocks, grid directions and linear forms share a first register operand.
  let pair := encProd encUnary encUnary
  let triple := encProd encUnary pair
  have bank := (fst encP triple).snd'
  have args := snd encP triple
  have value := listGetDWithInput bank args.fst' 0
  have second := unary_to_binary.comp args.snd'.fst'
  have third := unary_to_binary.comp args.snd'.snd'
  have extra := ite_decide (binary_lt' third (binary_mod' value second))
    (const (encOut := encNat) 1) (const 0)
  have balanced := binary_add' (binary_div' value second) extra
  have copies := listGetDWithInput bank args.snd'.fst' 0
  have direction := binary_add' (binary_div' value (binary_mul' copies third)) (const 1)
  have linear := binary_add' (binary_mul' value second) (listGetDWithInput bank args.snd'.snd' 0)
  let grid := encProd indices encUnary
  have widths := mapWith (listGetD (encA := encNat) 0)
    (fst encP grid).snd' (snd encP grid).fst'
  have denom := unary_to_binary.comp (snd encP grid).snd'
  have gridCopies := binary_add' (binary_div' (computableInPolyTime_listMax.comp widths) denom)
    (const 1)
  have left := listGetDWithInput (fst encP pair).snd' (snd encP pair).fst' 0
  have right := listGetDWithInput (fst encP pair).snd' (snd encP pair).snd' 0
  have h := eCompactReg_elim_polyTime (encP := encP) (encE := encNat)
    word (snd encP encNat) (binary_sum.comp values) balanced gridCopies direction linear
    (binary_mul' left right) (binary_sub' left right)
  exact h.of_enc_eq fun ⟨_, g⟩ => by cases g <;> rfl

/-- Running a compact register program with unary cap `bound` is polynomial-time. -/
theorem computableInPolyTime_runCompactRegs :
    ComputableInPolyTime
      (fun p : (ℕ × List Bool) × List CompactReg => runCompactRegs p.1.1 p.1.2 p.2)
      (encProd (encProd encUnary encBits) (encList eCompactReg)) (encList encNat) := by
  let encPar := encProd encUnary encBits
  have hstep : ComputableInPolyTime
      (fun q : ((ℕ × List Bool) × List ℕ) × CompactReg =>
        q.1.2 ++ [min q.1.1.1 (q.2.evalRaw q.1.1.2 q.1.2)])
      (encProd (encProd encPar (encList encNat)) eCompactReg) (encList encNat) := by
    have h1 := fst (encProd encPar (encList encNat)) eCompactReg
    have heval := computableInPolyTime_compactReg_evalRaw.comp
      ((h1.fst'.snd'.prod h1.snd').prod (snd _ _))
    exact (listAppend encNat).comp
      (h1.snd'.prod ((cons encNat).comp
        ((binary_min' (unary_to_binary.comp h1.fst'.fst') heval).prod (const []))))
  exact foldlWith_of_bounded_growth (encA := eCompactReg) (encL := encList eCompactReg)
    (encP := encPar) (encB := encList encNat)
    (par := Prod.fst) (list := Prod.snd) (init := fun _ => [])
    (step := fun p rs g => rs ++ [min p.1 (g.evalRaw p.2 rs)])
    (fst encPar (encList eCompactReg)) (snd encPar (encList eCompactReg)) (const []) hstep
    (growth := fun p => 2 * p.1.1 + 3)
    (((PolyBounded.const 2).mul ((fst encPar _).fst'.polyBounded_length.mono fun p => by
        simp [encUnary_apply])).add (.const 3))
    (fun p rs g _ => by
      have hsize : (min p.1.1 (g.evalRaw p.1.2 rs)).size ≤ p.1.1 :=
        (Nat.size_le_self _).trans (min_le_left ..)
      simp only [Cslib.Encoding.length_encList, List.map_append, List.sum_append,
        List.length_append, List.map_singleton, List.sum_singleton, List.length_singleton,
        encNat_apply]
      rw [Nat.size_eq_bits_len]
      omega)

/-! ### Fixed compressor catalog and compact stage specifications -/

/-- Fixed `O_T(1)` catalog entry for a shrinking map at `(party, dir_ab, dir_cd)`. -/
structure ShrinkCatalogEntry where
  headerBits : ℕ
  selectors : ℕ
  widths : List (List ℕ)
  checkWidths : List (List ℕ)
  chunk : ℕ
  table : List (List ℕ)
  deriving DecidableEq, Repr

/-- Default blank shrinking catalog entry. -/
def ShrinkCatalogEntry.blank : ShrinkCatalogEntry := ⟨0, 0, [], [], 0, []⟩

enc_structure eShrinkCatalogEntry : ShrinkCatalogEntry where
  headerBits : encUnary, selectors : encUnary, widths : (encList (encList encUnary)),
  checkWidths : (encList (encList encUnary)), chunk : encUnary,
  table : (encList (encList encUnary))

/-- Fixed `O_T(1)` catalog entry for a refresh port map at `(port, dir)`. -/
structure RefreshCatalogEntry where
  headerBits : ℕ
  selectors : ℕ
  widths : List (List ℕ)
  baseWidths : List ℕ
  checkWidths : List (List ℕ)
  table : List (List ℕ)
  deriving DecidableEq, Repr

/-- Default blank refresh catalog entry. -/
def RefreshCatalogEntry.blank : RefreshCatalogEntry := ⟨0, 0, [], [], [], []⟩

enc_structure eRefreshCatalogEntry : RefreshCatalogEntry where
  headerBits : encUnary, selectors : encUnary, widths : (encList (encList encUnary)),
  baseWidths : (encList encUnary), checkWidths : (encList (encList encUnary)),
  table : (encList (encList encUnary))

/-- The fixed `O_T(1)` catalog of a compressor `T`, baked into the verifier machine (not shipped
in local jobs). -/
structure CompactCatalog where
  shrink : List (List ℕ × ShrinkCatalogEntry)
  refresh : List (List ℕ × RefreshCatalogEntry)
  deriving DecidableEq, Repr

/-- A piece whose offsets and widths are read from registers. -/
inductive CompactPiece
  | hid (startReg widthReg : ℕ)
  | recv (startReg widthReg : ℕ)
  | zero (widthReg : ℕ)
  | slice (fields : List ℕ) (startReg widthReg : ℕ)
  deriving DecidableEq, Repr

enc_inductive eCompactPiece : CompactPiece where
  | hid : encUnary, encUnary
  | recv : encUnary, encUnary
  | zero : encUnary
  | slice : (encList encUnary), encUnary, encUnary

attribute [nolint defsWithUnderscore] eCompactPiece_toSum eCompactPiece_elim

/-- Compact specification of a shrinking map: only structural indices and register indices. -/
structure CompactMapSpec where
  partyIdx : ℕ
  copiesReg : ℕ
  dirRegs : List ℕ
  anchor : ℕ
  supply : List ℕ
  checkRegs : List ℕ
  demand : ℕ
  deriving DecidableEq, Repr

enc_structure eCompactMapSpec : CompactMapSpec where
  partyIdx : encUnary, copiesReg : encUnary, dirRegs : (encList encUnary), anchor : encUnary,
  supply : (encList encUnary), checkRegs : (encList encUnary), demand : encUnary

/-- Compact specification of a shrinking stage leaf. -/
structure CompactStageSpec where
  hiddenReg : ℕ
  fieldSpecs : List (List CompactPiece)
  maps : List CompactMapSpec
  oldOut : List (List CompactPiece)
  deriving DecidableEq, Repr

enc_structure eCompactStageSpec : CompactStageSpec where
  hiddenReg : encUnary, fieldSpecs : (encList (encList eCompactPiece)),
  maps : (encList eCompactMapSpec), oldOut : (encList (encList eCompactPiece))

/-- Compact specification of a refresh map: only structural indices and register indices. -/
structure CompactCopyMapSpec where
  portIdx : ℕ
  copiesReg : ℕ
  dirRegs : List ℕ
  anchor : ℕ
  supply : List ℕ
  payloadRegs : List ℕ
  tieFields : List ℕ
  tieWidthRegs : List ℕ
  deriving DecidableEq, Repr

enc_structure eCompactCopyMapSpec : CompactCopyMapSpec where
  portIdx : encUnary, copiesReg : encUnary, dirRegs : (encList encUnary), anchor : encUnary,
  supply : (encList encUnary), payloadRegs : (encList encUnary), tieFields : (encList encUnary),
  tieWidthRegs : (encList encUnary)

/-- Compact specification of a refresh stage leaf. -/
structure CompactCopyStageSpec where
  hiddenReg : ℕ
  fieldSpecs : List (List CompactPiece)
  maps : List CompactCopyMapSpec
  oldOut : List (List CompactPiece)
  deriving DecidableEq, Repr

enc_structure eCompactCopyStageSpec : CompactCopyStageSpec where
  hiddenReg : encUnary, fieldSpecs : (encList (encList eCompactPiece)),
  maps : (encList eCompactCopyMapSpec), oldOut : (encList (encList eCompactPiece))

/-- Compact postfix recipe operations without deduplicated tables of realized leaves. -/
inductive CompactOp
  | shrink (spec : CompactStageSpec)
  | refresh (spec : CompactCopyStageSpec)
  | identity (fields widthReg : ℕ)
  | rekey (route : List (Option ℕ))
  | append (lower : ℕ) (route : LocalRecipe.Route)
  deriving DecidableEq, Repr

enc_inductive eCompactOp : CompactOp where
  | shrink : eCompactStageSpec
  | refresh : eCompactCopyStageSpec
  | identity : encUnary, encUnary
  | rekey : (encList (encOption encUnary))
  | append : encUnary, eRoute

attribute [nolint defsWithUnderscore] eCompactOp_toSum eCompactOp_elim

/-- A compact decoder head for a single `(base, layoutBits)` pair: a compact binary register
program and a compact postfix recipe program. -/
abbrev CompactHead := List CompactReg × List CompactOp

/-- Encoding of a compact head. -/
abbrev eCompactHead : CompactHead ↪ List Bool :=
  encProd (encList eCompactReg) (encList eCompactOp)

/-! ### Materialization to `TOp` and decoding -/

/-- Read register `r` capped by `bound`. -/
def regVal (bound : ℕ) (regs : List ℕ) (r : ℕ) : ℕ :=
  min bound (regs.getD r 0)

/-- Materialize a compact piece into a `Recipe.Piece`. -/
def CompactPiece.materialize (bound : ℕ) (regs : List ℕ) : CompactPiece → Piece
  | .hid s w => .hid (regVal bound regs s) (regVal bound regs w)
  | .recv s w => .recv (regVal bound regs s) (regVal bound regs w)
  | .zero w => .zero (regVal bound regs w)
  | .slice fs s w => .slice fs (regVal bound regs s) (regVal bound regs w)

/-- Materialize a compact shrinking map spec using the fixed catalog. -/
def CompactMapSpec.materialize (cat : CompactCatalog) (bound : ℕ) (regs : List ℕ)
    (m : CompactMapSpec) : MapSpec :=
  let key := m.partyIdx :: m.dirRegs.map (regs.getD · 0)
  let entry := (cat.shrink.lookup key).getD .blank
  { copies := regVal bound regs m.copiesReg
    headerBits := entry.headerBits
    selectors := entry.selectors
    anchor := m.anchor
    supply := m.supply
    widths := entry.widths
    checks := (List.range entry.checkWidths.length).map fun i =>
      (entry.checkWidths.getD i [], regVal bound regs (m.checkRegs.getD i 0))
    demand := m.demand
    chunk := entry.chunk
    table := entry.table }

/-- Materialize a compact shrinking stage leaf into `StageData`. -/
def CompactStageSpec.materialize (cat : CompactCatalog) (bound : ℕ) (regs : List ℕ)
    (s : CompactStageSpec) : StageData where
  hidden := regVal bound regs s.hiddenReg
  fields := s.fieldSpecs.map (List.map (CompactPiece.materialize bound regs))
  maps := s.maps.map (CompactMapSpec.materialize cat bound regs)
  oldOut := s.oldOut.map (List.map (CompactPiece.materialize bound regs))

/-- The demand pieces for copy `i` of a compact refresh map. -/
def CompactCopyMapSpec.demandCopy (bound : ℕ) (regs : List ℕ) (baseWidths : List ℕ)
    (m : CompactCopyMapSpec) (i : ℕ) : List Piece :=
  ((List.range m.tieFields.length).map fun q =>
    let b := baseWidths.getD q 0
    let f := m.tieFields.getD q 0
    let tw := regVal bound regs (m.tieWidthRegs.getD q 0)
    [.slice [f] (i * b) b, .zero (b - (tw - i * b))]).flatten

/-- Materialize a compact refresh map spec using the fixed catalog. -/
def CompactCopyMapSpec.materialize (cat : CompactCatalog) (bound : ℕ) (regs : List ℕ)
    (m : CompactCopyMapSpec) : CopyMapSpec :=
  let key := m.portIdx :: m.dirRegs.map (regs.getD · 0)
  let entry := (cat.refresh.lookup key).getD .blank
  let copies := regVal bound regs m.copiesReg
  { copies := copies
    headerBits := entry.headerBits
    selectors := entry.selectors
    anchor := m.anchor
    supply := m.supply
    widths := entry.widths
    checks := ((List.range entry.checkWidths.length).map fun i =>
      (entry.checkWidths.getD i [], regVal bound regs (m.payloadRegs.getD i 0))).dedup
    demand := (List.range copies).map (m.demandCopy bound regs entry.baseWidths)
    table := entry.table }

/-- Materialize a compact refresh stage leaf into `CopyStageData`. -/
def CompactCopyStageSpec.materialize (cat : CompactCatalog) (bound : ℕ) (regs : List ℕ)
    (s : CompactCopyStageSpec) : CopyStageData where
  hidden := regVal bound regs s.hiddenReg
  fields := s.fieldSpecs.map (List.map (CompactPiece.materialize bound regs))
  maps := s.maps.map (CompactCopyMapSpec.materialize cat bound regs)
  oldOut := s.oldOut.map (List.map (CompactPiece.materialize bound regs))

/-- Materialize a compact postfix operation into a singleton `Recipe.TOp`. -/
def CompactOp.materialize (cat : CompactCatalog) (bound : ℕ) (regs : List ℕ) : CompactOp → TOp
  | .shrink s => .shrink [] [([], s.materialize cat bound regs)]
  | .refresh s => .refresh [] [([], s.materialize cat bound regs)]
  | .identity f r => .identity f [] [([], regVal bound regs r)]
  | .rekey route => .rekey route
  | .append lower route => .append lower route

/-- **Compact local decoder**: evaluate the compact register program with cap `root ^ 10`,
materialize every leaf into a singleton `TOp`, and execute `evalOps`. -/
def decodeCompactRecipe (cat : CompactCatalog) (root : ℕ) (head : CompactHead)
    (halo : List Bool) : LocalRecipe :=
  let bound := root ^ 10
  let regs := runCompactRegs bound halo head.1
  evalOps [] (head.2.map (CompactOp.materialize cat bound regs))

/-! ### Exact agreement with `LocalData.recipe` -/

/-! ### Polynomial-time certificates for materialization and decoding -/

section MaterializePolyTime

@[local fun_prop]
private theorem regVal_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {bound : γ → ℕ} {regs : γ → List ℕ} {r : γ → ℕ}
    (hb : ComputableInPolyTime bound encIn encUnary)
    (hregs : ComputableInPolyTime regs encIn (encList encNat))
    (hr : ComputableInPolyTime r encIn encUnary) :
    ComputableInPolyTime (fun x => regVal (bound x) (regs x) (r x)) encIn encUnary :=
  binary_min_unary' hb (listGetDWithInput hregs hr 0)

@[local fun_prop]
private theorem listGetD_unary_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {l : γ → List ℕ} {i : γ → ℕ}
    (hl : ComputableInPolyTime l encIn (encList encUnary))
    (hi : ComputableInPolyTime i encIn encUnary) :
    ComputableInPolyTime (fun x => (l x).getD (i x) 0) encIn encUnary :=
  listGetDWithInput hl hi 0

attribute [local fun_prop] ePiece_hid_polyTime ePiece_recv_polyTime ePiece_slice_polyTime
  ePiece_zero_polyTime eMapSpec_mk_polyTime eCopyMapSpec_mk_polyTime eTOp_shrink_polyTime
  eTOp_refresh_polyTime eTOp_identity_polyTime eTOp_rekey_polyTime eTOp_append_polyTime
  computableInPolyTime_dedup

/-- Encoding of the materialization environment `(bound, regs)` (unary cap and register table). -/
abbrev eCompactMatEnv : (ℕ × List ℕ) ↪ List Bool :=
  encProd encUnary (encList encNat)

theorem computableInPolyTime_compactPiece_materialize :
    ComputableInPolyTime
      (fun p : (ℕ × List ℕ) × CompactPiece => p.2.materialize p.1.1 p.1.2)
      (encProd eCompactMatEnv eCompactPiece) ePiece := by
  have h := eCompactPiece_elim_polyTime (encP := eCompactMatEnv) (encE := ePiece)
    (by fun_prop : ComputableInPolyTime (fun p : (ℕ × List ℕ) × ℕ × ℕ =>
      Piece.hid (regVal p.1.1 p.1.2 p.2.1) (regVal p.1.1 p.1.2 p.2.2)) _ _)
    (by fun_prop : ComputableInPolyTime (fun p : (ℕ × List ℕ) × ℕ × ℕ =>
      Piece.recv (regVal p.1.1 p.1.2 p.2.1) (regVal p.1.1 p.1.2 p.2.2)) _ _)
    (by fun_prop : ComputableInPolyTime (fun p : (ℕ × List ℕ) × ℕ =>
      Piece.zero (regVal p.1.1 p.1.2 p.2)) _ _)
    (by fun_prop : ComputableInPolyTime (fun p : (ℕ × List ℕ) × List ℕ × ℕ × ℕ =>
      Piece.slice p.2.1 (regVal p.1.1 p.1.2 p.2.2.1) (regVal p.1.1 p.1.2 p.2.2.2)) _ _)
  exact h.of_enc_eq fun ⟨_, pc⟩ => by cases pc <;> rfl

@[local fun_prop]
private theorem materializePieces_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {bound : γ → ℕ} {regs : γ → List ℕ} {ps : γ → List (List CompactPiece)}
    (hb : ComputableInPolyTime bound encIn encUnary)
    (hregs : ComputableInPolyTime regs encIn (encList encNat))
    (hps : ComputableInPolyTime ps encIn (encList (encList eCompactPiece))) :
    ComputableInPolyTime
      (fun x => (ps x).map (List.map (CompactPiece.materialize (bound x) (regs x))))
      encIn eFieldPieces := by
  let encP := encProd encUnary (encList encNat)
  have row := mapWith computableInPolyTime_compactPiece_materialize
    (fst encP (encList eCompactPiece)) (snd encP (encList eCompactPiece))
  exact mapWith row (hb.prod hregs) hps

private theorem catalogLookup_polyTime {γ α : Type} {encIn : γ ↪ List Bool}
    (encEntry : α ↪ List Bool) (table : List (List ℕ × α)) (blank : α)
    {regs dirs : γ → List ℕ} {idx : γ → ℕ}
    (hregs : ComputableInPolyTime regs encIn (encList encNat))
    (hidx : ComputableInPolyTime idx encIn encUnary)
    (hdirs : ComputableInPolyTime dirs encIn (encList encUnary)) :
    ComputableInPolyTime (fun x =>
      (table.lookup (idx x :: (dirs x).map ((regs x).getD · 0))).getD blank) encIn encEntry := by
  have values := mapWith (listGetD (encA := encNat) 0) hregs hdirs
  have key := (cons encNat).comp ((unary_to_binary.comp hidx).prod values)
  exact optionGetDWithInput
    ((listLookup (encList encNat) encEntry).comp (key.prod (const table))) (const blank)

@[local fun_prop]
private theorem materializeChecks_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {bound : γ → ℕ} {regs ids : γ → List ℕ} {widths : γ → List (List ℕ)}
    (hb : ComputableInPolyTime bound encIn encUnary)
    (hregs : ComputableInPolyTime regs encIn (encList encNat))
    (hcw : ComputableInPolyTime widths encIn (encList (encList encUnary)))
    (hids : ComputableInPolyTime ids encIn (encList encUnary)) :
    ComputableInPolyTime (fun x => (List.range (widths x).length).map fun i =>
      ((widths x).getD i [], regVal (bound x) (regs x) ((ids x).getD i 0)))
      encIn (encList (encProd (encList encUnary) encUnary)) := by
  refine mapWithInput (range.comp ((length (encList encUnary)).comp hcw)) ?_
  exact (listGetDWithInput (hcw.comp (fst encIn encUnary)) (snd encIn encUnary) []).prod
    (by fun_prop)

theorem computableInPolyTime_compactMapSpec_materialize (cat : CompactCatalog) :
    ComputableInPolyTime
      (fun p : (ℕ × List ℕ) × CompactMapSpec => p.2.materialize cat p.1.1 p.1.2)
      (encProd eCompactMatEnv eCompactMapSpec) eMapSpec := by
  have hm := snd eCompactMatEnv eCompactMapSpec
  have hentry := catalogLookup_polyTime eShrinkCatalogEntry cat.shrink .blank
    (fst eCompactMatEnv eCompactMapSpec).snd' (eCompactMapSpec_partyIdx_polyTime hm)
    (eCompactMapSpec_dirRegs_polyTime hm)
  exact eMapSpec_mk_polyTime (by fun_prop) (eShrinkCatalogEntry_headerBits_polyTime hentry)
    (eShrinkCatalogEntry_selectors_polyTime hentry) (by fun_prop) (by fun_prop)
    (eShrinkCatalogEntry_widths_polyTime hentry)
    (materializeChecks_polyTime (by fun_prop) (by fun_prop)
      (eShrinkCatalogEntry_checkWidths_polyTime hentry) (by fun_prop))
    (by fun_prop) (eShrinkCatalogEntry_chunk_polyTime hentry)
    (eShrinkCatalogEntry_table_polyTime hentry)

theorem computableInPolyTime_compactStageSpec_materialize (cat : CompactCatalog) :
    ComputableInPolyTime
      (fun p : (ℕ × List ℕ) × CompactStageSpec => p.2.materialize cat p.1.1 p.1.2)
      (encProd eCompactMatEnv eCompactStageSpec) eStageData := by
  have maps := mapWith (computableInPolyTime_compactMapSpec_materialize cat)
    (fst eCompactMatEnv eCompactStageSpec)
    (eCompactStageSpec_maps_polyTime (snd eCompactMatEnv eCompactStageSpec))
  exact ((by fun_prop : ComputableInPolyTime (fun p : (ℕ × List ℕ) × CompactStageSpec =>
    (regVal p.1.1 p.1.2 p.2.hiddenReg,
      (p.2.fieldSpecs.map (List.map (CompactPiece.materialize p.1.1 p.1.2)),
        (p.2.maps.map (CompactMapSpec.materialize cat p.1.1 p.1.2),
          p.2.oldOut.map (List.map (CompactPiece.materialize p.1.1 p.1.2))))))
    (encProd eCompactMatEnv eCompactStageSpec) _)).of_enc_eq fun _ => rfl

theorem computableInPolyTime_compactCopyMapSpec_materialize (cat : CompactCatalog) :
    ComputableInPolyTime
      (fun p : (ℕ × List ℕ) × CompactCopyMapSpec => p.2.materialize cat p.1.1 p.1.2)
      (encProd eCompactMatEnv eCompactCopyMapSpec) eCopyMapSpec := by
  let enc := encProd eCompactMatEnv eCompactCopyMapSpec
  have hm := snd eCompactMatEnv eCompactCopyMapSpec
  have hentry := catalogLookup_polyTime eRefreshCatalogEntry cat.refresh .blank
    (fst eCompactMatEnv eCompactCopyMapSpec).snd' (eCompactCopyMapSpec_portIdx_polyTime hm)
    (eCompactCopyMapSpec_dirRegs_polyTime hm)
  have hdemand : ComputableInPolyTime
      (fun p : (ℕ × List ℕ) × CompactCopyMapSpec =>
        let entry :=
          (cat.refresh.lookup (p.2.portIdx :: p.2.dirRegs.map (p.1.2.getD · 0))).getD .blank
        (List.range (regVal p.1.1 p.1.2 p.2.copiesReg)).map
          (p.2.demandCopy p.1.1 p.1.2 entry.baseWidths))
      enc eFieldPieces := by
    refine mapWithInput (by fun_prop) ?_
    unfold CompactCopyMapSpec.demandCopy
    refine flatMapWithInput (by fun_prop) ?_
    have hp := fst (encProd enc encUnary) encUnary
    have hq := snd (encProd enc encUnary) encUnary
    have hbVal := listGetDWithInput ((eRefreshCatalogEntry_baseWidths_polyTime hentry).comp hp.fst')
      hq 0
    have hfVal := listGetDWithInput ((eCompactCopyMapSpec_tieFields_polyTime hm).comp hp.fst') hq 0
    have htwVal : ComputableInPolyTime
        (fun q : (((ℕ × List ℕ) × CompactCopyMapSpec) × ℕ) × ℕ =>
          regVal q.1.1.1.1 q.1.1.1.2 (q.1.1.2.tieWidthRegs.getD q.2 0))
        (encProd (encProd enc encUnary) encUnary) encUnary := by fun_prop
    have hprod := unary_mul' hp.snd' hbVal
    exact (cons ePiece).comp
      ((ePiece_slice_polyTime ((cons encUnary).comp (hfVal.prod (const []))) hprod hbVal).prod
        ((cons ePiece).comp
          ((ePiece_zero_polyTime (unary_sub' hbVal (unary_sub' htwVal hprod))).prod (const []))))
  exact eCopyMapSpec_mk_polyTime (by fun_prop) (eRefreshCatalogEntry_headerBits_polyTime hentry)
    (eRefreshCatalogEntry_selectors_polyTime hentry) (by fun_prop) (by fun_prop)
    (eRefreshCatalogEntry_widths_polyTime hentry)
    ((computableInPolyTime_dedup _).comp (materializeChecks_polyTime (by fun_prop) (by fun_prop)
      (eRefreshCatalogEntry_checkWidths_polyTime hentry) (by fun_prop)))
    hdemand (eRefreshCatalogEntry_table_polyTime hentry)

theorem computableInPolyTime_compactCopyStageSpec_materialize (cat : CompactCatalog) :
    ComputableInPolyTime
      (fun p : (ℕ × List ℕ) × CompactCopyStageSpec => p.2.materialize cat p.1.1 p.1.2)
      (encProd eCompactMatEnv eCompactCopyStageSpec) eCopyStageData := by
  have maps := mapWith (computableInPolyTime_compactCopyMapSpec_materialize cat)
    (fst eCompactMatEnv eCompactCopyStageSpec)
    (eCompactCopyStageSpec_maps_polyTime (snd eCompactMatEnv eCompactCopyStageSpec))
  exact ((by fun_prop : ComputableInPolyTime (fun p : (ℕ × List ℕ) × CompactCopyStageSpec =>
    (regVal p.1.1 p.1.2 p.2.hiddenReg,
      (p.2.fieldSpecs.map (List.map (CompactPiece.materialize p.1.1 p.1.2)),
        (p.2.maps.map (CompactCopyMapSpec.materialize cat p.1.1 p.1.2),
          p.2.oldOut.map (List.map (CompactPiece.materialize p.1.1 p.1.2))))))
    (encProd eCompactMatEnv eCompactCopyStageSpec) _)).of_enc_eq fun _ => rfl

theorem computableInPolyTime_compactOp_materialize (cat : CompactCatalog) :
    ComputableInPolyTime
      (fun p : (ℕ × List ℕ) × CompactOp => p.2.materialize cat p.1.1 p.1.2)
      (encProd eCompactMatEnv eCompactOp) eTOp := by
  have entry {γ α : Type} {src : γ ↪ List Bool} {enc : α ↪ List Bool} {f : γ → α}
      (hf : ComputableInPolyTime f src enc) :
      ComputableInPolyTime (fun q => [([], f q)]) src (encList (encProd (encList encNat) enc)) :=
    (cons (encProd (encList encNat) enc)).comp (((const []).prod hf).prod (const []))
  have h := eCompactOp_elim_polyTime (encP := eCompactMatEnv) (encE := eTOp)
    (eTOp_shrink_polyTime (const [])
      (entry (computableInPolyTime_compactStageSpec_materialize cat)))
    (eTOp_refresh_polyTime (const [])
      (entry (computableInPolyTime_compactCopyStageSpec_materialize cat)))
    (eTOp_identity_polyTime (snd eCompactMatEnv (encProd encUnary encUnary)).fst' (const [])
      (entry (by fun_prop : ComputableInPolyTime (fun p : (ℕ × List ℕ) × ℕ × ℕ =>
        regVal p.1.1 p.1.2 p.2.2) _ _)))
    (eTOp_rekey_polyTime (snd eCompactMatEnv (encList (encOption encUnary))))
    (eTOp_append_polyTime (snd eCompactMatEnv (encProd encUnary eRoute)).fst'
      (snd eCompactMatEnv (encProd encUnary eRoute)).snd')
  exact h.of_enc_eq fun ⟨_, op⟩ => by cases op <;> rfl

/-- **Compact local decoding is polynomial-time** in the unary fuel `root`, the encoded compact
head, and the halo bits. -/
theorem computableInPolyTime_decodeCompactRecipe (cat : CompactCatalog) :
    ComputableInPolyTime
      (fun p : ℕ × CompactHead × List Bool => decodeCompactRecipe cat p.1 p.2.1 p.2.2)
      (encProd encUnary (encProd eCompactHead encBits)) eLocalRecipe := by
  have data := snd encUnary (encProd eCompactHead encBits)
  have bound := (unary_pow 10).comp (fst encUnary (encProd eCompactHead encBits))
  have regs := computableInPolyTime_runCompactRegs.comp ((bound.prod data.snd').prod data.fst'.fst')
  exact computableInPolyTime_evalOps.comp ((const []).prod
    (mapWith (computableInPolyTime_compactOp_materialize cat) (bound.prod regs) data.fst'.snd'))

/-- **Full compact local verdict is polynomial-time**: decodes `CompactHead` with unary fuel
`root`, builds the owner plan from `OwnerConsts`, seeds, shift, and literal windows, checks
`ownerVerdictRoot` with binary clock `clockBin`, and verifies `recipeVerdict` with binary witness
cap `capBin`. -/
theorem computableInPolyTime_compactLocalVerdict (cat : CompactCatalog) (bucket relay : Desc) :
    ComputableInPolyTime
      (fun p :
          ((ℕ × ℕ × ℕ) × (CompactHead × List Bool) × (List ℕ × List Bool) ×
            (OwnerConsts × List (ℕ × List Bool) × List Bool × List (List Bool))) ×
          List Bool =>
        let root := p.1.1.1
        let clockBin := p.1.1.2.1
        let capBin := p.1.1.2.2
        let R := decodeCompactRecipe cat root p.1.2.1.1 p.1.2.1.2
        let plan := ownerPlan p.1.2.2.2.1 R p.1.2.2.2.2.1 p.1.2.2.2.2.2.1
          p.1.2.2.2.2.2.2
        recipeVerdict R (ownerVerdictRoot bucket relay clockBin root plan)
          (cappedValue 10 root capBin) p.1.2.2.1.1 p.1.2.2.1.2 p.2)
      (encProd
        (encProd (encProd encUnary (encProd encNat encNat))
          (encProd (encProd eCompactHead encBits)
            (encProd (encProd (encList encNat) encBits)
              (encProd eOwnerConsts
                (encProd (encList (encProd encNat encBits))
                  (encProd encBits (encList encBits)))))))
        encBits) encBool := by
  let encJob :=
    encProd (encProd encUnary (encProd encNat encNat))
      (encProd (encProd eCompactHead encBits)
        (encProd (encProd (encList encNat) encBits)
          (encProd eOwnerConsts
            (encProd (encList (encProd encNat encBits))
              (encProd encBits (encList encBits))))))
  have hjob := fst encJob encBits
  have hword := snd encJob encBits
  have hown := hjob.snd'.snd'.snd'
  have hR := (computableInPolyTime_decodeCompactRecipe cat).comp
    (hjob.fst'.fst'.prod (hjob.snd'.fst'.fst'.prod hjob.snd'.fst'.snd'))
  have hplan := ownerPlan_polyTime hown.fst' hR hown.snd'.fst' hown.snd'.snd'.fst'
    hown.snd'.snd'.snd'
  exact recipeVerdict_polyTime hR (cappedValue_polyTime 10 hjob.fst'.fst' hjob.fst'.snd'.snd')
    hjob.snd'.snd'.fst'.fst' hjob.snd'.snd'.fst'.snd' hword
    (ownerVerdictRoot_polyTime bucket relay hjob.fst'.snd'.fst' hjob.fst'.fst' hplan
      ((bitsTakeWithInput hword (LocalRecipe.hidden_polyTime hR)).prod hjob.snd'.snd'.fst'.snd'))

end MaterializePolyTime

/-! ### `W`-free size bound on `eCompactHead` -/

section SizeBounds

/-- Every structural natural in a compact register instruction is at most `M`, every list has
length at most `L`, and every binary `.const v` has bit-length at most `B`. -/
def CompactReg.Bounded (M L B : ℕ) : CompactReg → Prop
  | .word pos => pos.length ≤ L ∧ ∀ i ∈ pos, i ≤ M
  | .const val => val.size ≤ B
  | .sum rs => rs.length ≤ L ∧ ∀ r ∈ rs, r ≤ M
  | .balanced r p i => r ≤ M ∧ p ≤ M ∧ i ≤ M
  | .gridCopies rs d => rs.length ≤ L ∧ (∀ r ∈ rs, r ≤ M) ∧ d ≤ M
  | .gridDir v c p => v ≤ M ∧ c ≤ M ∧ p ≤ M
  | .linear m c a => m ≤ M ∧ c ≤ M ∧ a ≤ M
  | .mul a b => a ≤ M ∧ b ≤ M
  | .sub a b => a ≤ M ∧ b ≤ M

/-- A bounded compact register instruction has encoding length linear in `L * M + B` (logarithmic
in `W`, with zero unary `W` dependence). -/
theorem length_eCompactReg_le {M L B : ℕ} {g : CompactReg} (hg : g.Bounded M L B) :
    (eCompactReg g).length ≤ 2 * (L * (2 * M + 1)) + 5 * M + B + 16 := by
  have hlist {l : List ℕ} (hl : l.length ≤ L) (hm : ∀ x ∈ l, x ≤ M) :
      (encList encUnary l).length ≤ L * (2 * M + 1) := by
    have h1 := length_encList_le_mul encUnary l (b := M) (by simpa [encUnary_apply] using hm)
    exact h1.trans (Nat.mul_le_mul_right _ hl)
  cases g <;>
    simp only [CompactReg.Bounded, eCompactReg_apply, eCompactReg_toSum, encSum,
      Function.Embedding.coeFn_mk, Sum.elim_inl, Sum.elim_inr, List.length_cons,
      length_encProd, encUnary_apply, List.length_replicate, encNat_apply,
      Nat.size_eq_bits_len] at hg ⊢
  case' word | sum => have := hlist hg.1 hg.2
  case' gridCopies => have := hlist hg.1 hg.2.1
  all_goals omega

/-- A compact head whose register program is bounded by `(M, L, B)` and whose ops each encode
within `O_bound` bits has total length linear in `head.1.length * (L * M + B) +
head.2.length * O_bound`, with zero polynomial dependence on unary `W`. -/
theorem length_eCompactHead_le {M L B O_bound : ℕ} (head : CompactHead)
    (hregs : ∀ g ∈ head.1, g.Bounded M L B)
    (hops : ∀ op ∈ head.2, (eCompactOp op).length ≤ O_bound) :
    (eCompactHead head).length ≤
      2 * (head.1.length * (2 * (2 * (L * (2 * M + 1)) + 5 * M + B + 16) + 1)) + 1 +
        head.2.length * (2 * O_bound + 1) := by
  have h1 := length_encList_le_mul eCompactReg head.1 fun g hg => length_eCompactReg_le (hregs g hg)
  have h2 := length_encList_le_mul eCompactOp head.2 hops
  simp only [eCompactHead, length_encProd]
  omega

end SizeBounds

end Cslib.Circuits.Frontier.ShrinkPacking.Recipe

end
