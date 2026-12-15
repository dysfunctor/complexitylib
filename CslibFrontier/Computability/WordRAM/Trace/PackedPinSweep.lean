/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.PackedPinRecord
import all CslibFrontier.Computability.WordRAM.Trace.PackedPinRecord
import all CslibFrontier.Computability.WordRAM.Trace.CheckerPinBits
import all CslibFrontier.Computability.WordRAM.Trace.CheckerPins
import all CslibFrontier.Computability.WordRAM.Trace.PackedAddress
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.FinCases

/-!
# One fixed native sweep installs all literal pins in packed checker words

The loop reads the opcode of each vertex and prepares the register bank for the
same fixed placement program. Earlier records survive later writes because their
physical pin ranges are disjoint. The opcode source remains intact throughout.

* `Sweep.code_exec`: the native sweep writes every live tag and table bit in
  at most 124 ticks per vertex and two to finish.
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Jobs.CheckerPins

private inductive InputWord (s : ℕ) where
  | literal (v : ℕ)
  | readReg (i : Fin s)
  | readMem (i : Fin s)

private def InputWord.value {s r : ℕ} (g : Fin s → Fin r) (x : Data r) :
    InputWord s → ℕ
  | .literal v => v
  | .readReg i => x.regs (g i)
  | .readMem i => x.mem (x.regs (g i))

private def InputWord.op {s r : ℕ} (g : Fin s → Fin r) (d : Fin r) :
    InputWord s → Op .exact r
  | .literal v => .const d v
  | .readReg i => .copy d (g i)
  | .readMem i => .load d (g i)

private def InputWord.fits {s : ℕ} (w : ℕ) : InputWord s → Prop
  | .literal v => Fits w v
  | .readReg _ | .readMem _ => True

private theorem InputWord.exec {s r : ℕ} (u : InputWord s) (g : Fin s → Fin r)
    (d : Fin r) (w : ℕ) (x : Data r) (h : u.fits w) :
    Exec w (.op (u.op g d)) x (x.set d (u.value g x)) 1 := by
  cases u with
  | literal v => exact .const h
  | readReg i => exact .copy
  | readMem i => exact .load

private def writeBank {k s r : ℕ} (f : Fin k → Fin r) (g : Fin s → Fin r)
    (spec : Fin k → InputWord s) (noop : Fin r) : List (Fin k) → Code .exact r
  | [] => .op (.copy noop noop)
  | i :: is => .seq (.op ((spec i).op g (f i))) (writeBank f g spec noop is)

private theorem value_set {k s r : ℕ} (f : Fin k → Fin r) (g : Fin s → Fin r)
    (hd : ∀ i j, f i ≠ g j) (x : Data r) (i : Fin k) (v : ℕ) (u : InputWord s) :
    u.value g (x.set (f i) v) = u.value g x := by
  cases u with
  | literal => rfl
  | readReg j => simp [InputWord.value, Function.update_of_ne (hd i j).symm]
  | readMem j => simp [InputWord.value, Function.update_of_ne (hd i j).symm]

private theorem writeBank_exec {k s r : ℕ} (f : Fin k ↪ Fin r) (g : Fin s → Fin r)
    (spec : Fin k → InputWord s) (noop : Fin r) (ds : List (Fin k)) (x : Data r)
    (w : ℕ) (h : ∀ i, (spec i).fits w) (hd : ∀ i j, f i ≠ g j) :
    ∃ y, Exec w (writeBank f g spec noop ds) x y (ds.length + 1) ∧
      (∀ i ∈ ds, y.regs (f i) = (spec i).value g x) ∧
      (∀ j, (∀ i ∈ ds, f i ≠ j) → y.regs j = x.regs j) ∧
      y.mem = x.mem := by
  induction ds generalizing x with
  | nil => exact ⟨x, Exec.copy_self, by simp, fun _ _ => rfl, rfl⟩
  | cons i ds ih =>
    let a := x.set (f i) ((spec i).value g x)
    obtain ⟨y, hy, hvals, hframe, hm⟩ := ih a
    have hstep := (spec i).exec g (f i) w x (h i)
    refine ⟨y, ?_, ?_, ?_, hm⟩
    · simpa only [writeBank, List.length_cons, Nat.add_comm 1, Nat.add_assoc] using hstep.seq hy
    · intro j hj
      by_cases hs : j ∈ ds
      · exact (hvals j hs).trans (value_set f g hd x i _ (spec j))
      · have he : j = i := (List.mem_cons.mp hj).resolve_right hs
        subst j
        have ho : ∀ j ∈ ds, f j ≠ f i := fun j hj he => hs (f.injective he ▸ hj)
        rw [hframe (f i) ho]
        exact Function.update_self ..
    · intro j hj
      rw [hframe j (fun i hi => hj i (List.mem_cons_of_mem _ hi))]
      exact Function.update_of_ne (hj i (List.mem_cons_self ..)).symm _ _

namespace Sweep

private abbrev work : Fin 31 ↪ Fin 39 := Fin.castAddEmb 8
private abbrev ctrl : Fin 8 ↪ Fin 39 := Fin.natAddEmb 31

private abbrev input : Fin 8 := 0
private abbrev index : Fin 8 := 1
private abbrev limit : Fin 8 := 2
private abbrev width : Fin 8 := 3
private abbrev header : Fin 8 := 4
private abbrev base : Fin 8 := 5
private abbrev cap : Fin 8 := 6
private abbrev one : Fin 8 := 7

private def initSpec : Fin 31 → InputWord 8 :=
  ![.literal 0, .readReg cap, .readReg header, .literal 3, .literal 12, .literal 9,
    .readReg index, .literal 0, .literal 0, .literal 0,
    .readMem input, .literal 0, .literal 0, .literal 1, .literal 2, .literal 3, .literal 4,
    .literal 5, .literal 6, .literal 7, .literal 8,
    .literal 0, .literal 0, .literal 8, .literal 1, .literal 2, .literal 0, .literal 0,
    .readReg width, .readReg base, .literal 0]

private def prepare : Code .exact 39 := writeBank work ctrl initSpec (ctrl one) (List.finRange 31)

private theorem disjoint (i : Fin 31) (j : Fin 8) : work i ≠ ctrl j := by
  intro h
  have he := congrArg Fin.val h
  change i.val = 31 + j.val at he
  omega

private theorem spec_fits (w : ℕ) (h : Fits w 255) (i : Fin 31) :
    (initSpec i).fits w := by
  fin_cases i
  all_goals first
    | trivial
    | exact h.of_le (by decide)

private theorem spec_regs (x : Data 39) (k : Kind)
    (hcap : x.regs (ctrl cap) = x.regs (ctrl width) / 24)
    (hkind : x.mem (x.regs (ctrl input)) = k.tag) :
    (fun i => (initSpec i).value ctrl x) =
      (packedVertexInitial k (x.regs (ctrl base)) (x.regs (ctrl width)) (x.regs (ctrl header))
        (x.regs (ctrl index)) x.mem).regs := by
  funext i
  fin_cases i
  all_goals first
    | rfl
    | exact hcap
    | exact hkind

private theorem prepare_exec (w : ℕ) (hfit : Fits w 255) (x : Data 39) (k : Kind)
    (hcap : x.regs (ctrl cap) = x.regs (ctrl width) / 24)
    (hkind : x.mem (x.regs (ctrl input)) = k.tag) :
    ∃ y, Exec w prepare x y 32 ∧
      y.comap work =
        packedVertexInitial k (x.regs (ctrl base)) (x.regs (ctrl width)) (x.regs (ctrl header))
          (x.regs (ctrl index)) x.mem ∧
      ∀ j, y.regs (ctrl j) = x.regs (ctrl j) := by
  obtain ⟨y, hy, hregs, hkeep, hm⟩ := writeBank_exec work ctrl initSpec (ctrl one)
    (List.finRange 31) x w (spec_fits w hfit) disjoint
  have hv := spec_regs x k hcap hkind
  refine ⟨y, ?_, ?_, fun j => hkeep (ctrl j) fun i _ => disjoint i j⟩
  · simpa [prepare] using hy
  · ext i : 2
    · exact (hregs i (List.mem_finRange i)).trans (congrFun hv i)
    · exact congrFun hm i

private theorem slots_disjoint (n head base i j : ℕ) (hn : 24 ≤ n)
    (hh : 2 * (head + 1) ≤ n) (hij : i < j) :
    pinAddress base n head i 0 + 9 ≤ pinAddress base n head j 0 := by
  let cap := n / 24
  have hcap : 0 < cap := by
    dsimp [cap]
    omega
  have hi := Nat.mod_lt i hcap
  have hj := Nat.mod_lt j hcap
  have hq : i / cap ≤ j / cap := Nat.div_le_div_right hij.le
  change base + (i / cap) * n + (head + 12 * (i % cap) + 0) + 9 ≤
    base + (j / cap) * n + (head + 12 * (j % cap) + 0)
  obtain hlt | he := Nat.lt_or_eq_of_le hq
  · have hp := Nat.mul_le_mul_right n (Nat.succ_le_of_lt hlt)
    have hs : head + 12 * (i % cap) + 9 ≤ n := by
      dsimp [cap] at *
      omega
    rw [Nat.succ_mul] at hp
    omega
  · have hmodi := Nat.mod_add_div i cap
    have hmodj := Nat.mod_add_div j cap
    rw [he] at hmodi ⊢
    omega

/-- Physical layout of one complete native checker pin sweep. -/
structure Layout where
  /-- Location of the literal check opcodes, in vertex order. -/
  tagBase : ℕ
  /-- Base of the concatenated n-bit processor words. -/
  wordBase : ℕ
  /-- Processor word length. -/
  n : ℕ
  /-- Length of the delimited code held by every checker. -/
  head : ℕ
  /-- Total number of trivalent checker records. -/
  count : ℕ

/-- Initialize the fixed pin iterator on the literal opcode tape. -/
def initial (L : Layout) (m : ℕ → ℕ) : Data 39 :=
  ⟨Fin.append (fun _ : Fin 31 => 0)
    ![L.tagBase, 0, L.count, L.n, L.head, L.wordBase, L.n / 24, 1], m⟩

private def advance : Code .exact 39 :=
  .seq (.op (.exactBin .add (ctrl input) (ctrl input) (ctrl one)))
    (.op (.exactBin .add (ctrl index) (ctrl index) (ctrl one)))

private def body : Code .exact 39 :=
  .seq prepare (.seq (packedVertexCode.rename work) advance)

/-- The same fixed native loop places all literal vertex pins in their physical processor words. -/
def code : Code .exact 39 := .loop (.lt (ctrl index) (ctrl limit)) body

/-- Each tag and truth-table digit of a record is present at its physical memory address. -/
def Pinned (L : Layout) (m : ℕ → ℕ) (i : Fin L.count) (k : Kind) : Prop :=
  m (pinAddress L.wordBase L.n L.head i.val 0) = 1 ∧
    ∀ j : Fin 8, m (pinAddress L.wordBase L.n L.head i.val (1 + j.val)) =
      (vertexTable k.test j).toNat

private structure At (L : Layout) (kinds : Fin L.count → Kind) (m : ℕ → ℕ)
    (i : ℕ) (x : Data 39) : Prop where
  tagPtr : x.regs (ctrl input) = L.tagBase + i
  vertex : x.regs (ctrl index) = i
  stop : x.regs (ctrl limit) = L.count
  width : x.regs (ctrl width) = L.n
  head : x.regs (ctrl header) = L.head
  base : x.regs (ctrl base) = L.wordBase
  capacity : x.regs (ctrl cap) = L.n / 24
  one : x.regs (ctrl one) = 1
  pins : ∀ j : Fin L.count, j.val < i → Pinned L x.mem j (kinds j)
  outside : ∀ a, (∀ j : Fin L.count, j.val < i →
    a < pinAddress L.wordBase L.n L.head j.val 0 ∨
      pinAddress L.wordBase L.n L.head j.val 0 + 9 ≤ a) → x.mem a = m a

private theorem at_initial (L : Layout) (m : ℕ → ℕ) (kinds : Fin L.count → Kind) :
    At L kinds m 0 (initial L m) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun j h => (Nat.not_lt_zero j.val h).elim,
    fun _ _ => rfl⟩

private def advanceData (x : Data 39) (src i : ℕ) : Data 39 :=
  (x.set (ctrl input) (src + 1)).set (ctrl index) (i + 1)

private theorem advance_exec (w : ℕ) (x : Data 39) (src i : ℕ)
    (hs : x.regs (ctrl input) = src) (hi : x.regs (ctrl index) = i)
    (hone : x.regs (ctrl one) = 1) (hsrc : Fits w (src + 1)) (hindex : Fits w (i + 1)) :
    Exec w advance x (advanceData x src i) 2 := by
  refine WP.Exact.exec ?_
  wram_exec [advance, hs, hi, hone, hsrc, hindex]
  rfl

private theorem advance_fields (x : Data 39) (src i : ℕ) :
    (advanceData x src i).regs (ctrl input) = src + 1 ∧
    (advanceData x src i).regs (ctrl index) = i + 1 ∧
    (advanceData x src i).regs (ctrl limit) = x.regs (ctrl limit) ∧
    (advanceData x src i).regs (ctrl width) = x.regs (ctrl width) ∧
    (advanceData x src i).regs (ctrl header) = x.regs (ctrl header) ∧
    (advanceData x src i).regs (ctrl base) = x.regs (ctrl base) ∧
    (advanceData x src i).regs (ctrl cap) = x.regs (ctrl cap) ∧
    (advanceData x src i).regs (ctrl one) = x.regs (ctrl one) := by
  wram_simp [advanceData]

private theorem pin_base_le (L : Layout) (i : ℕ) :
    L.wordBase ≤ pinAddress L.wordBase L.n L.head i 0 := by
  simp only [pinAddress]
  omega

open scoped Nat in
private theorem next (w : ℕ) (L : Layout) (kinds : Fin L.count → Kind) (m : ℕ → ℕ)
    (hn : 24 ≤ L.n) (hhead : 2 * (L.head + 1) ≤ L.n)
    (hword : Fits w L.n) (hmask : Fits w 255) (hcount : Fits w L.count)
    (hspace : Fits w (L.wordBase + (L.count ⌈/⌉ (L.n / 24)) * L.n))
    (hsep : L.tagBase + L.count ≤ L.wordBase)
    (htags : ∀ j : Fin L.count, m (L.tagBase + j.val) = (kinds j).tag)
    (i : Fin L.count) (x : Data 39) (hx : At L kinds m i.val x) :
    ∃ y, ExecWithin w body x y 122 ∧ At L kinds m (i.val + 1) y := by
  have hbefore : L.tagBase + i.val < L.wordBase := by
    have := i.isLt
    omega
  have hs : x.mem (L.tagBase + i.val) = m (L.tagBase + i.val) :=
    hx.outside _ (fun j _ => Or.inl (hbefore.trans_le (pin_base_le L j.val)))
  have htag : x.mem (x.regs (ctrl input)) = (kinds i).tag := by
    rw [hx.tagPtr, hs, htags]
  obtain ⟨prepared, hp, hview, hregs⟩ := prepare_exec w hmask x (kinds i) (by
    rw [hx.capacity, hx.width]) htag
  rw [hx.base, hx.width, hx.head, hx.vertex] at hview
  obtain ⟨withPins, hExec, hLive, hTable, hFrame⟩ := packedVertexCode_exec w (kinds i)
    L.wordBase L.n L.head i.val x.mem hn hhead hword hmask
    (pinAddress_fits w L.wordBase L.n L.head L.count i hn hhead hspace)
  let middle := withPins.extend work prepared
  have hm : ExecWithin w (packedVertexCode.rename work) prepared middle 88 :=
    ExecWithin.rename work.injective (by rwa [hview])
  have hkeep (j : Fin 8) : middle.regs (ctrl j) = x.regs (ctrl j) := by
    change Function.extend work withPins.regs prepared.regs (ctrl j) = _
    rw [Function.extend_apply' _ _ _ (fun ⟨v, h⟩ => disjoint v j h)]
    exact hregs j
  have hAdv := advance_exec w middle (L.tagBase + i.val) i.val
    ((hkeep _).trans hx.tagPtr) ((hkeep _).trans hx.vertex) ((hkeep _).trans hx.one)
    (hspace.of_le (by
      have := i.isLt
      omega)) (hcount.of_le i.isLt)
  let y := advanceData middle (L.tagBase + i.val) i.val
  obtain ⟨hu, hi, hlim, hwidth, hhead', hbase, hcap, h1⟩ :=
    advance_fields middle (L.tagBase + i.val) i.val
  refine ⟨y, hp.within.seq (hm.seq hAdv.within),
    ⟨by omega, hi, hlim.trans ((hkeep _).trans hx.stop),
      hwidth.trans ((hkeep _).trans hx.width), hhead'.trans ((hkeep _).trans hx.head),
      hbase.trans ((hkeep _).trans hx.base), hcap.trans ((hkeep _).trans hx.capacity),
      h1.trans ((hkeep _).trans hx.one), ?_, ?_⟩⟩
  · intro j hj
    obtain hlt | he := Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj)
    · obtain ⟨hlive, htable⟩ := hx.pins j hlt
      have hd := slots_disjoint L.n L.head L.wordBase j.val i.val hn hhead hlt
      change Pinned L withPins.mem j (kinds j)
      constructor
      · exact (hFrame _ (Or.inl (by omega))).trans hlive
      · intro k
        have hval := htable k
        rw [pinAddress_add] at hval ⊢
        exact (hFrame _ (Or.inl (by
          have := k.isLt
          omega))).trans hval
    · have hji : j = i := Fin.ext he
      subst j
      exact ⟨hLive, hTable⟩
  · intro a ha
    change withPins.mem a = m a
    exact (hFrame a (ha i (by omega))).trans (hx.outside a (fun j hj => ha j (by omega)))

open scoped Nat in
/-- All packed trivalent checker records receive their exact live tag and table pins in at
most 124 native instructions per vertex and two to finish. Other memory is preserved. -/
theorem code_exec (w : ℕ) (L : Layout) (kinds : Fin L.count → Kind) (m : ℕ → ℕ)
    (hn : 24 ≤ L.n) (hhead : 2 * (L.head + 1) ≤ L.n)
    (hword : Fits w L.n) (hmask : Fits w 255) (hcount : Fits w L.count)
    (hspace : Fits w (L.wordBase + (L.count ⌈/⌉ (L.n / 24)) * L.n))
    (hsep : L.tagBase + L.count ≤ L.wordBase)
    (htags : ∀ j : Fin L.count, m (L.tagBase + j.val) = (kinds j).tag) :
    ∃ result, ExecWithin w code (initial L m) result (124 * L.count + 2) ∧
      (∀ i : Fin L.count, Pinned L result.mem i (kinds i)) ∧
      ∀ a, (∀ i : Fin L.count, a < pinAddress L.wordBase L.n L.head i.val 0 ∨
        pinAddress L.wordBase L.n L.head i.val 0 + 9 ≤ a) → result.mem a = m a := by
  let P := At L kinds m
  have hloop (x : Data 39) (h : P (x.regs (ctrl index)) x)
      (hi : x.regs (ctrl index) < L.count) :
      ∃ y, ExecWithin w body x y 122 ∧ P (x.regs (ctrl index) + 1) y ∧
        y.regs (ctrl index) = x.regs (ctrl index) + 1 := by
    obtain ⟨result, hr, hres⟩ := next w L kinds m hn hhead hword hmask hcount hspace hsep
      htags ⟨_, hi⟩ x h
    exact ⟨result, hr, hres, hres.vertex⟩
  obtain ⟨y, hy, hc, _⟩ := ExecWithin.loop_count (N := L.count) (limit := ctrl limit)
    (x := initial L m) P (fun y h => h.stop) hloop (Nat.zero_le _) (at_initial L m kinds)
  refine ⟨y, hy.mono ?_, fun i => hc.pins i i.isLt, fun a hh => hc.outside a (fun i _ => hh i)⟩
  change (L.count - 0) * (122 + 2) + 2 ≤ 124 * L.count + 2
  omega

end Sweep

end Cslib.WordRAM.RegisterTrace.Jobs.CheckerPins
