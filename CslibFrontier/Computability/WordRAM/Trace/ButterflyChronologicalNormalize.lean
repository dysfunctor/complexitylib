/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.ButterflyChronologicalSuccessor
import all CslibFrontier.Computability.WordRAM.Trace.ButterflyChronologicalSuccessor
import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.RegisterCopy
import CslibFrontier.Computability.WordRAM.RegisterFrame
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Tactic.FinCases

/-!
# Native normalization of the chronological successor inputs

Each running or terminal column uses the same low word bits as the Boolean
adjacency circuit. The native preparation reduces the nine computed words
modulo the comparison width and leaves the tenth input for the physical read.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 14][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Chronological.Normalize

open RowAdjacency Layers Clock Circuits Circuits.Boolean

private abbrev src (i : Fin 9) : Fin 40 := Fin.castAdd 30 (Fin.castAdd 1 i)
private abbrev modulus : Fin 40 := Fin.castAdd 30 (9 : Fin 10)
private abbrev dst (i : Fin 9) : Fin 40 := Fin.natAdd 10 (Fin.natAdd 8 (Fin.castAdd 13 i))

private def reduce (i : Fin 9) : Code .exact 40 := .op (.exactBin .mod (dst i) (src i) modulus)

/-- Normalize the nine supplied words before fetching the tenth from the terminal row. -/
def code : Code .exact 40 :=
  .seq (reduce 0) <| .seq (reduce 1) <| .seq (reduce 2) <| .seq (reduce 3) <|
    .seq (reduce 4) <| .seq (reduce 5) <| .seq (reduce 6) <| .seq (reduce 7) (reduce 8)

/-- The nine raw words and their comparison width occupy one input bank. -/
def input (k : ℕ) (raw : Fin 9 → ℕ) (mem : ℕ → ℕ) : Data 10 :=
  ⟨Fin.snoc raw (2 ^ k), mem⟩

/-- Initially the successor bank has all nine mutable words set to zero. -/
def initial (r k atWord : ℕ) (raw : Fin 9 → ℕ) (mem : ℕ → ℕ) : Data 40 :=
  BucketLaunch.pair (input k raw mem) (Successor.FromRow.initial r k atWord (fun _ => 0) mem)

/-- The exact low-bit inputs, with zero in the slot reserved for the claimed word. -/
def normalized (k : ℕ) (raw : Fin 9 → ℕ) : Fin 10 → ℕ :=
  Fin.snoc (fun i => raw i % 2 ^ k) 0

private theorem normalize_bank {m k : ℕ} (raw : Fin 9 → ℕ) (a : Data 40)
    (hSrc : ∀ i, a.regs (src i) = raw i) (hTop : a.regs modulus = 2 ^ k)
    (wide : Fits m (2 ^ k)) :
    ∃ b, ExecWithin m code a b 9 ∧ b.mem = a.mem ∧
      (∀ i, b.regs (dst i) = raw i % 2 ^ k) ∧
      (∀ j, (∀ i, dst i ≠ j) → b.regs j = a.regs j) := by
  have hp := Nat.two_pow_pos k
  have hFits (i : Fin 9) : Fits m (raw i % 2 ^ k) := (Nat.mod_lt _ hp).trans wide
  wram_exec [code, reduce, hSrc, hTop, hp, hFits]
  wram_simp
  refine ⟨?_, ?_⟩
  · intro i
    fin_cases i <;> wram_simp <;> rfl
  · intro j hj
    have all : ∀ i, j ≠ dst i := fun i h => hj i h.symm
    simp only [Data.set_regs, Function.update_of_ne (all 0), Function.update_of_ne (all 1),
      Function.update_of_ne (all 2), Function.update_of_ne (all 3), Function.update_of_ne (all 4),
      Function.update_of_ne (all 5), Function.update_of_ne (all 6), Function.update_of_ne (all 7),
      Function.update_of_ne (all 8)]

private theorem normalize_image (r k atWord : ℕ) (raw : Fin 9 → ℕ) (mem : ℕ → ℕ)
    (i : Fin 9) :
    (Successor.FromRow.initial r k atWord (normalized k raw) mem).regs
      (Fin.natAdd 8 (Fin.castAdd 13 i)) = raw i % 2 ^ k := by
  have he : (Fin.castAdd 13 i : Fin 22) = Fin.castAdd 12 (Fin.castAdd 1 i) := Fin.ext rfl
  rw [he]
  simp only [Successor.FromRow.initial, Successor.initial, BucketLaunch.pair, Fin.addCases_right,
    Fin.addCases_left, normalized]
  exact Fin.snoc_castSucc _ _ _

private theorem normalize_frame (r k atWord : ℕ) (raw : Fin 9 → ℕ) (mem : ℕ → ℕ)
    (j : Fin 30) (hj : ∀ i : Fin 9, Fin.natAdd 8 (Fin.castAdd 13 i) ≠ j) :
    (Successor.FromRow.initial r k atWord (normalized k raw) mem).regs j =
      (Successor.FromRow.initial r k atWord (fun _ => 0) mem).regs j := by
  let Holds (j : Fin 30) := (∀ i : Fin 9, Fin.natAdd 8 (Fin.castAdd 13 i) ≠ j) →
    (Successor.FromRow.initial r k atWord (normalized k raw) mem).regs j =
      (Successor.FromRow.initial r k atWord (fun _ => 0) mem).regs j
  suffices h : Holds j from h hj
  refine Fin.addCases (m := 8) (n := 22) (motive := Holds) (fun i _ => ?_) (fun i => ?_) j
  · simp only [Successor.FromRow.initial, BucketLaunch.pair, Fin.addCases_left]
  · refine Fin.addCases (m := 10) (n := 12)
      (motive := fun i => Holds (Fin.natAdd 8 i)) (fun i => ?_) (fun i _ => ?_) i
    · refine Fin.lastCases (motive := fun j => Holds (Fin.natAdd 8 (Fin.castAdd 12 j)))
        ?_ (fun i h => ?_) i
      · intro _
        simp only [Successor.FromRow.initial, Successor.initial, BucketLaunch.pair,
          Fin.addCases_right, Fin.addCases_left, normalized, Fin.snoc_last]
      · exact False.elim (h i (by apply Fin.ext; rfl))
    · simp only [Successor.FromRow.initial, Successor.initial, BucketLaunch.pair,
        Fin.addCases_right]

/-- The runtime normalization installs the comparator's exact register view.
All physical row and payload cells are preserved. -/
theorem exec {m k : ℕ} (r atWord : ℕ) (raw : Fin 9 → ℕ) (mem : ℕ → ℕ)
    (wide : Fits m (2 ^ k)) :
    ∃ y, ExecWithin m code (initial r k atWord raw mem) y 9 ∧ y.mem = mem ∧
      y.comap (Fin.natAdd 10) =
        Successor.FromRow.initial r k atWord (normalized k raw) mem := by
  let a := initial r k atWord raw mem
  have hSrc (i : Fin 9) : a.regs (src i) = raw i := by
    simp only [a, initial, input, BucketLaunch.pair, Fin.addCases_left]
    exact Fin.snoc_castSucc _ _ _
  have hTop : a.regs modulus = 2 ^ k := by
    simp only [a, initial, input, BucketLaunch.pair, Fin.addCases_left]
    exact Fin.snoc_last _ _
  obtain ⟨y, hy, hm, hNew, hOld⟩ := normalize_bank raw a hSrc hTop wide
  refine ⟨y, hy, hm, Data.ext ?_ hm⟩
  funext j
  by_cases h : ∃ i : Fin 9, Fin.natAdd 8 (Fin.castAdd 13 i) = j
  · obtain ⟨i, rfl⟩ := h
    change y.regs (dst i) = _
    rw [hNew, normalize_image]
  · have hinj : (Fin.natAdd 10 : Fin 30 → Fin 40).Injective := Fin.natAdd_injective _ _
    have hne (i : Fin 9) : dst i ≠ Fin.natAdd 10 j := by
      intro he
      exact h ⟨i, hinj he⟩
    rw [Data.comap_regs, hOld _ hne]
    simp only [a, initial, BucketLaunch.pair, Fin.addCases_right]
    exact (normalize_frame r k atWord raw mem j (fun i he => h ⟨i, he⟩)).symm

/-- The unnormalized buses of one successor column. The claimed column is left unread here. -/
def buses {r : ℕ} (z : Signals r) (c : Column r) : Fin 9 → ℕ :=
  fun i => RowAdjacency.input z.action z.current z.arithmetic z.fault c 0 (Fin.castAdd 1 i)

private theorem normalized_buses {r : ℕ} (k : ℕ) (z : Signals r) (c : Column r) :
    normalized k (buses z c) =
      fun i => RowAdjacency.input z.action z.current z.arithmetic z.fault c 0 i % 2 ^ k := by
  funext i
  refine Fin.lastCases (motive := fun j => normalized k (buses z c) j =
    RowAdjacency.input z.action z.current z.arithmetic z.fault c 0 j % 2 ^ k)
    ?_ (fun j => ?_) i
  · simp only [normalized, Fin.snoc_last]
    rfl
  · exact Fin.snoc_castSucc _ _ _

/-- Normalize the live words and check the actual terminal column with the resulting inputs. -/
def replay : Code .exact 40 :=
  .seq code (Successor.FromRow.code.rename (Fin.natAdd 10))

/-- The result of replaying one column. -/
abbrev verdict : Fin 40 := Fin.natAdd 10 Successor.FromRow.verdict

/-- The native normalization is part of the physical comparison. The predecessor
datapath supplies the nine live scalars, and the claimed word is read from the port. -/
theorem physical_exec {h low r k w base m : ℕ} (cmp : RowAdjacency.Family) (z : Signals r)
    (column : Column r) (v : Position h) (o : Offset low) (fixedAt pre ticks : ℕ)
    (mem : ℕ → ℕ) (out : Bool → Clock.Port h low r k w → Bool) :
    let L := physical v low r k w base fixedAt pre ticks
    let P := RelayScan.physical v.1 low L.stride base
    let atWord := L.current o.val + column.index * k
    let tick := terminalTick v out o
    Fits m (2 ^ k) → Fits m (r + 2) → Fits m 13 → Fits m (atWord + k) → k ≤ m →
    (∀ b s, mem (P.outBase b + SlotDirection.ordinal s) = (out b s).toNat) →
    ∃ y, ExecWithin m replay (initial r k atWord (buses z column) mem) y (11 * k + 36) ∧
      y.mem = mem ∧ y.regs verdict ≤ 1 ∧ (y.regs verdict = 1 ↔
        (cmp.circuitry r k).eval interpretation
          (encode k (RowAdjacency.input z.action z.current z.arithmetic z.fault column
            (rowPart tick column).val)) 0 = true) := by
  intro L P atWord tick hk hr wide address width ho
  obtain ⟨a, ha, ham, haView⟩ := exec r atWord (buses z column) mem hk
  obtain ⟨b, hb, hbm, hbb, hbv⟩ := Successor.FromRow.physical_exec (base := base) cmp z column v o
    fixedAt pre ticks mem out hk hr wide address width ho
  let f : Fin 30 → Fin 40 := Fin.natAdd 10
  have hinj : f.Injective := Fin.natAdd_injective _ _
  let y := b.extend f a
  have runB' : ExecWithin m Successor.FromRow.code (a.comap f) b (11 * k + 27) := by
    rw [haView, normalized_buses]
    exact hb
  have runB : ExecWithin m (Successor.FromRow.code.rename f) a y (11 * k + 27) :=
    runB'.rename hinj
  have hread : y.regs verdict = b.regs Successor.FromRow.verdict :=
    Data.extend_regs_of_eq hinj b a _ _ rfl
  exact ⟨y, (ha.seq runB).mono (by omega), hbm, hread ▸ hbb, hread ▸ hbv⟩

namespace Caller

private abbrev left {s : ℕ} : Fin s → Fin (s + 40) := Fin.castAdd 40
private abbrev right {s : ℕ} : Fin 40 → Fin (s + 40) := Fin.natAdd s
private abbrev wordEnd : Fin 40 := 10

private def locate {s : ℕ} (row endOffset : Fin s) : Code .exact (s + 40) :=
  .op (.exactBin .add (right wordEnd) (left row) (left endOffset))

private abbrev slot {s : ℕ} (i : Fin 9) : Fin (s + 40) := right (src i)

/-- Locate the cllocateed word and install the nine live predecessor and datapath values. -/
def load {s : ℕ} (source : Fin 9 → Fin s) (row endOffset : Fin s) : Code .exact (s + 40) :=
  .seq (locate row endOffset) (copyBank (left ∘ source) slot (right wordEnd))

private theorem scanEnd_frame (r k atWord : ℕ) (mem : ℕ → ℕ) :
    (initial r k 0 (fun _ => 0) mem).set wordEnd (atWord + k) =
      initial r k atWord (fun _ => 0) mem := by
  apply Data.ext
  · funext j
    refine Fin.addCases (m := 10) (n := 30) (fun i => ?_) (fun i => ?_) j
    · have hn : Fin.castAdd 30 i ≠ wordEnd :=
        Fin.castAdd_ne_natAdd i (0 : Fin 30)
      simp only [Data.set_regs, Function.update_of_ne hn, initial, BucketLaunch.pair,
        Fin.addCases_left]
    · refine Fin.addCases (m := 8) (n := 22) (fun j => ?_) (fun j => ?_) i
      · refine Fin.cases ?_ (fun j => ?_) j
        · rw [show Fin.natAdd 10 (Fin.castAdd 22 (0 : Fin 8)) = wordEnd from rfl]
          exact (Data.set_regs_self _ _ _).trans rfl
        · have hn : Fin.natAdd 10 (Fin.castAdd 22 j.succ) ≠ wordEnd := by decide +revert
          simp only [Data.set_regs, Function.update_of_ne hn, initial, Successor.FromRow.initial,
            BucketLaunch.pair, Fin.addCases_right, Fin.addCases_left]
          rfl
      · have hn : Fin.natAdd 10 (Fin.natAdd 8 j) ≠ wordEnd := by decide +revert
        simp only [Data.set_regs, Function.update_of_ne hn, initial, Successor.FromRow.initial,
          BucketLaunch.pair, Fin.addCases_right]
  · rfl

/-- A clean caller bank needs only the row geometry and the nine live words to become ready. -/
theorem load_exec {m s r k atWord : ℕ} (source : Fin 9 → Fin s) (row endOffset : Fin s)
    (x : Data s) (raw : Fin 9 → ℕ) (hInput : ∀ i, x.regs (source i) = raw i)
    (hEnd : x.regs row + x.regs endOffset = atWord + k) (address : Fits m (atWord + k)) :
    ∃ y, ExecWithin m (load source row endOffset)
        (BucketLaunch.pair x (initial r k 0 (fun _ => 0) x.mem)) y 11 ∧
      y.mem = x.mem ∧ y.comap (Fin.castAdd 40) = x ∧
      y.comap (Fin.natAdd s) = initial r k atWord raw x.mem := by
  let tmp := initial r k 0 (fun _ => 0) x.mem
  let a := BucketLaunch.pair x tmp
  let b := a.set (right wordEnd) (atWord + k)
  have hRow : a.regs (left row) = x.regs row := by
    simp only [a, BucketLaunch.pair, Fin.addCases_left]
  have hWidth : a.regs (left endOffset) = x.regs endOffset := by
    simp only [a, BucketLaunch.pair, Fin.addCases_left]
  have runA : ExecWithin m (locate row endOffset) a b 1 := by
    wram_exec [locate, hRow, hWidth, hEnd, address]
  have sep (i : Fin s) (j : Fin 40) : left i ≠ right j :=
    Fin.castAdd_ne_natAdd i j
  have hRight : (right : Fin 40 → Fin (s + 40)).Injective := Fin.natAdd_injective _ _
  have hSlots : (slot : Fin 9 → Fin (s + 40)).Injective := fun i j h =>
    Fin.ext (congrArg (fun i : Fin 40 => i.val) (hRight h))
  obtain ⟨y, hy, hm, hRaw, hFrame⟩ := copyBank_exec (B := .exact) (left ∘ source) slot
    (right wordEnd) hSlots (fun i j => sep (source i) (src j)) m b
  have hSource (i : Fin s) : b.regs (left i) = x.regs i := by
    simp only [b, Data.set_regs, Function.update_of_ne (sep i wordEnd), a, BucketLaunch.pair,
      Fin.addCases_left]
  have hbView : b.comap right = initial r k atWord (fun _ => 0) x.mem := by
    rw [show b.comap right = tmp.set wordEnd (atWord + k) from by
      rw [show b = a.set (right wordEnd) (atWord + k) from rfl,
        Data.comap_set hRight]
      congr 1
      apply Data.ext
      · funext i
        simp only [a, BucketLaunch.pair, Data.comap_regs, Fin.addCases_right]
      · rfl]
    exact scanEnd_frame r k atWord x.mem
  refine ⟨y, runA.seq hy, hm, Data.ext ?_ hm, Data.ext ?_ hm⟩
  · funext i
    rw [Data.comap_regs, hFrame _ (fun j => (sep i (src j)).symm), hSource]
  · funext i
    by_cases hi : ∃ j, src j = i
    · obtain ⟨j, rfl⟩ := hi
      change y.regs (slot j) = _
      rw [hRaw, Function.comp_apply, hSource, hInput]
      simp only [initial, input, BucketLaunch.pair, Fin.addCases_left]
      symm
      exact Fin.snoc_castSucc _ _ _
    · rw [Data.comap_regs, hFrame _ (fun j he => hi ⟨j, hRight he⟩)]
      change (b.comap right).regs i = _
      rw [hbView]
      refine Fin.addCases (m := 10) (n := 30) (fun j hj => ?_) (fun j _ => ?_) i hi
      · refine Fin.lastCases (motive := fun j => (¬ ∃ l, src l = Fin.castAdd 30 j) →
          (initial r k atWord (fun _ => 0) x.mem).regs (Fin.castAdd 30 j) =
          (initial r k atWord raw x.mem).regs (Fin.castAdd 30 j)) ?_ (fun l h => ?_) j hj
        · intro _
          simp only [initial, input, BucketLaunch.pair, Fin.addCases_left, Fin.snoc_last]
        · exact False.elim (h ⟨l, Fin.ext rfl⟩)
      · simp only [initial, BucketLaunch.pair, Fin.addCases_right]

/-- Load the live buses and run the native comparison against the physical claim. -/
def check {s : ℕ} (source : Fin 9 → Fin s) (row endOffset : Fin s) : Code .exact (s + 40) :=
  .seq (load source row endOffset) (Normalize.replay.rename (Fin.natAdd s))

/-- Result of the physical comparison in the enlarged register file. -/
abbrev verdict (s : ℕ) : Fin (s + 40) := Fin.natAdd s Normalize.verdict

/-- The register caller supplies actual runtime words. Comparison leaves the caller register
bank and physical memory intact. -/
theorem physical_exec {h low r k w base m s : ℕ} (cmp : RowAdjacency.Family) (z : Signals r)
    (column : Column r) (v : Position h) (o : Offset low) (fixedAt pre ticks : ℕ) (x : Data s)
    (source : Fin 9 → Fin s) (row endOffset : Fin s) (out : Bool → Clock.Port h low r k w → Bool) :
    let L := physical v low r k w base fixedAt pre ticks
    let P := RelayScan.physical v.1 low L.stride base
    let atWord := L.current o.val + column.index * k
    let tick := terminalTick v out o
    Fits m (2 ^ k) → Fits m (r + 2) → Fits m 13 → Fits m (atWord + k) → k ≤ m →
    (∀ b a, x.mem (P.outBase b + SlotDirection.ordinal a) = (out b a).toNat) →
    (∀ i, x.regs (source i) = buses z column i) →
    x.regs row + x.regs endOffset = atWord + k →
    ∃ y, ExecWithin m (check source row endOffset)
        (BucketLaunch.pair x (initial r k 0 (fun _ => 0) x.mem)) y (11 * k + 47) ∧
      y.mem = x.mem ∧ y.comap (Fin.castAdd 40) = x ∧ y.regs (verdict s) ≤ 1 ∧
      (y.regs (verdict s) = 1 ↔ (cmp.circuitry r k).eval interpretation
        (encode k (RowAdjacency.input z.action z.current z.arithmetic z.fault column
          (rowPart tick column).val)) 0 = true) := by
  intro L P atWord tick hk hr wide address width ho hSource hEnd
  obtain ⟨a, ha, ham, haLeft, haRight⟩ :=
    load_exec source row endOffset x (buses z column) hSource hEnd address
  obtain ⟨b, hb, hbm, hbb, hbv⟩ := Normalize.physical_exec (base := base) cmp z column v o
    fixedAt pre ticks x.mem out hk hr wide address width ho
  have inj : (right : Fin 40 → Fin (s + 40)).Injective := Fin.natAdd_injective _ _
  let y := b.extend right a
  have runB : ExecWithin m (Normalize.replay.rename right) a y (11 * k + 36) :=
    (haRight.symm ▸ hb).rename inj
  have hRead : y.regs (verdict s) = b.regs Normalize.verdict :=
    Data.extend_regs_of_eq inj b a _ _ rfl
  refine ⟨y, (ha.seq runB).mono (by omega), hbm, Data.ext ?_ hbm, hRead ▸ hbb, hRead ▸ hbv⟩
  funext j
  rw [Data.comap_regs, Data.extend_regs_of_forall_ne b a _ (fun i =>
    (Fin.castAdd_ne_natAdd j i).symm)]
  exact congrArg (fun d : Data s => d.regs j) haLeft

end Caller

end Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Chronological.Normalize
