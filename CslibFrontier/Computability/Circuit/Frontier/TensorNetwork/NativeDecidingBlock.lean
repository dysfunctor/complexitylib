/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeDecidingLeaves

/-!
# Deciding a whole shrinking block

A shrinking block is a list of degree exponents. Each level of the block runs the level program of
`NativeDecidingGraph.Interior.Pass` or `NativeDecidingGraph.Terminal.Pass` in its own register
bank, and an interior level guards the rest of the block with `CheckedChoice.code`. This file
assembles one such program for every degree list and proves that it decides the whole guessed
tape: it returns the verdict of the history codec on the tape, keeps memory below the base, and on
acceptance leaves the terminal network and the records `NativeBlock.Retained` of the decoded
history. Every initial register depends only on the public degrees and the cursor.

## Main definitions

* `NativeBlock.Params`: the bank sizes and the admission and ranking constants of one level
  program.
* `NativeDecidingGraph.Block.size`, `NativeDecidingGraph.Block.flag`: the register banks of a
  block and its verdict register.
* `NativeDecidingGraph.Block.args`: the initial registers of a block.
* `NativeDecidingGraph.Block.ticks`: the step budget of a block.
* `NativeDecidingGraph.Block.Decides`: the contract of a block program.

## Main results

* `NativeDecidingGraph.Block.exists_program`: one program for every degree list satisfies
  `Decides`.
* `NativeDecidingGraph.Block.ticks_le`: the step budget grows linearly in the initial vertices
  and in the free lane volume.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable

open WordRAM Geometry SixPartyLayout ShrinkVertexStep ForbiddenRows

/-- The bank sizes and the step constants of the level programs that
`NativeDecidingGraph.Interior.exists_builder` and `NativeDecidingGraph.Terminal.exists_builder`
return. -/
structure NativeBlock.Params where
  /-- The size parameter of the deciding bank. -/
  k : ℕ
  /-- The first size parameter of the child banks. -/
  left : ℕ
  /-- The second size parameter of the child banks. -/
  right : ℕ
  /-- The admission constant of the deciding program. -/
  admission : ℕ
  /-- The ranking constant of the child numbering. -/
  ranking : ℕ

namespace NativeDecidingGraph.Block

open NativeBlock

/-- The register banks of a block with the given remaining degrees: one interior bank per
interior level, then the terminal bank. -/
@[expose] def size (i t : Params) : List ℕ → ℕ
  | [] => Terminal.Size t.k t.left t.right
  | _ :: js => Interior.Size i.k i.left i.right + size i t js

/-- The verdict register of a block: the verdict register of its first level. -/
def flag (i t : Params) : (js : List ℕ) → Fin (size i t js)
  | [] => (result t.k).castAdd _
  | _ :: js => ((result i.k).castAdd _ : Fin (Interior.Size i.k i.left i.right)).castAdd
      (size i t js)

/-- The first register of the slot bank, which starts at zero. -/
private abbrev zeroSlot (k : ℕ) : Fin (Registers k) :=
  Fin.natAdd (NativeOrdered.Registers k + 23 + 53)
    (Fin.castAdd 78 (Fin.castAdd 3 (Fin.castAdd 10 (0 : Fin 1))))

/-- The zero register of the first level of a block. -/
private def zero (i t : Params) : (js : List ℕ) → Fin (size i t js)
  | [] => (zeroSlot t.k).castAdd _
  | _ :: js => ((zeroSlot i.k).castAdd _ : Fin (Interior.Size i.k i.left i.right)).castAdd
      (size i t js)

/-- Run the first level and, only on acceptance, the rest of the block in the next bank. -/
private def code {i t : Params} (inside : ℕ → ℕ → Code .exact (Interior.Size i.k i.left i.right))
    (finish : ℕ → ℕ → Code .exact (Terminal.Size t.k t.left t.right)) (port : ℕ) :
    (js : List ℕ) → ℕ → Code .exact (size i t js)
  | [], j => finish j (2 ^ port)
  | next :: js, j => CheckedChoice.code (inside j next) ((result i.k).castAdd _)
      (code inside finish port js next) (zero i t js) (flag i t js)

/-- The initial registers of a block. Each level's bank is its level state over empty memory, at
the cursor that the preceding levels reach. -/
@[expose] def args {K : Type} (S : ShrinkGrid K) (i t : Params) (port suffix shapes : ℕ) :
    (js : List ℕ) → ℕ → ℕ → Cursor → Fin (size i t js) → ℕ
  | [], n, j, c => (Terminal.state t.k t.left t.right S c n j (port + suffix) (2 ^ port)
      shapes (fun _ => 0)).regs
  | next :: js, n, j, c =>
    let tail := laneBits port suffix js
    Fin.append (Interior.state i.k i.left i.right S c n j next tail shapes (fun _ => 0)).regs
      (args S i t port suffix shapes js (n * 2 ^ tagBits (2 ^ j)) next
        (advance S.fieldFactor c n j next tail))

private theorem args_zero {K : Type} (S : ShrinkGrid K) (i t : Params) (port suffix shapes : ℕ)
    (js : List ℕ) (n j : ℕ) (c : Cursor) :
    args S i t port suffix shapes js n j c (zero i t js) = 0 := by
  cases js <;>
    simp only [args, zero, Terminal.state, Interior.state, initial, zeroSlot, Data.banks,
      NativeDecidingSlots.start, Fin.append_left, Fin.addCases_left, Fin.addCases_right] <;>
    rfl

/-- The registers of a terminal level do not depend on the memory. -/
private theorem terminal_state {K : Type} (S : ShrinkGrid K) (p : Params) (c : Cursor)
    (n j r out shapes : ℕ) (mem : ℕ → ℕ) : Terminal.state p.k p.left p.right S c n j r out shapes
      mem = ⟨(Terminal.state p.k p.left p.right S c n j r out shapes (fun _ => 0)).regs, mem⟩ := by
  apply Data.ext
  · dsimp only [Terminal.state, Data.banks]
    exact congrArg₂ (Fin.addCases (motive := fun _ => ℕ)) rfl rfl
  · rfl

/-- The initial state of an interior level followed by a block is the interior level state with
the block's registers in the high bank. -/
private theorem args_cons {K : Type} (S : ShrinkGrid K) (i t : Params) (port suffix shapes : ℕ)
    (next : ℕ) (js : List ℕ) (n j : ℕ) (c : Cursor) (mem : ℕ → ℕ) :
    let tail := laneBits port suffix js
    (⟨args S i t port suffix shapes (next :: js) n j c, mem⟩ : Data (size i t (next :: js))) =
      (Interior.state i.k i.left i.right S c n j next tail shapes mem).banks
        (args S i t port suffix shapes js (n * 2 ^ tagBits (2 ^ j)) next
          (advance S.fieldFactor c n j next tail)) := by
  apply Data.ext
  · dsimp only [args, Interior.state, Data.banks, Fin.append]
    exact congrArg₂ (Fin.addCases (motive := fun _ => ℕ)) (congrArg₂ (Fin.addCases
      (motive := fun _ => ℕ)) rfl rfl) rfl
  · rfl

/-- The step budget of a block: the accepting budget of every level, plus two steps for the guard
of each interior level. -/
def ticks (i t : Params) (port suffix : ℕ) : List ℕ → ℕ → ℕ → ℕ
  | [], n, j => Terminal.cost t.admission t.ranking n j (port + suffix) (2 ^ port) true
  | next :: js, n, j =>
    Interior.cost i.admission i.ranking n j next (laneBits port suffix js) true +
      ticks i t port suffix js (n * 2 ^ tagBits (2 ^ j)) next + 2

private theorem terminal_cost_le (C H n j r out : ℕ) (b : Bool) :
    Terminal.cost C H n j r out b ≤ Terminal.cost C H n j r out true := by
  cases b <;> simp only [Terminal.cost, time, Bool.false_eq_true, ↓reduceIte] <;> omega

private theorem interior_cost_le (C H n j next tail : ℕ) (b : Bool) :
    Interior.cost C H n j next tail b ≤ Interior.cost C H n j next tail true := by
  cases b <;> simp only [Interior.cost, time, Bool.false_eq_true, ↓reduceIte] <;> omega

/-- Each level has a canonical source step for the next graph pass. -/
theorem source_exists {n j r out : ℕ} (A : Level n (2 ^ j) (shrinkBits j r)) :
    ∃ F : Level (n * 2 ^ tagBits (2 ^ j)) out r, Nonempty (ShrinkVertexStep A F) := by
  obtain ⟨_, _, layouts⟩ := A.canonical_shrink supplyOrder
  obtain ⟨F, route⟩ := layouts false out
  exact ⟨F, ⟨⟨A.shrinkGeometry, rfl, false, route⟩⟩⟩

/-- The contract of a block program at the degree list `js`. For every decision tree of a history
it returns the verdict of the history codec on the guessed tape and keeps memory below the base.
On acceptance memory also holds the widths and routes of the terminal network at the last
level's arena, and the records of the decoded history. -/
@[expose] def Decides (i t : Params)
    (program : (port j : ℕ) → (js : List ℕ) → Code .exact (size i t js)) (js : List ℕ) : Prop :=
  ∀ {K I : Type} [CommSemiring K] (S : ShrinkGrid K) (w port suffix shapes : ℕ) {n j : ℕ}
    {A : Level n (2 ^ j) (shrinkBits j (laneBits port suffix js))} {out₀ : ℕ}
    {B₀ : Level (n * 2 ^ tagBits (2 ^ j)) out₀ (laneBits port suffix js)}
    (c : Cursor) (source : ShrinkVertexStep A B₀) (N : A.Network K)
    {F : I → Level (beforeRefresh (j :: js) n) (2 ^ port) (port + suffix)}
    {M : (v : I) → (F v).Network K}
    {paths : (v : I) → ShrinkVertexHistory port suffix (j :: js) A (F v)}
    {codec : PayloadCodec (guessRows port suffix (j :: js) n) I}
    (_ : ShrinkDecisionTree S port suffix (j :: js) A N I F M paths codec)
    (mem : ℕ → ℕ),
    let x : Data (size i t js) := ⟨args S i t port suffix shapes js n j c, mem⟩
    let a := TerminalArena.finalArena port suffix js n j c.base
    let decoded := codec.read (NativeCheckedTape.words (guessRows port suffix (j :: js) n)
      c.guesses mem)
    Inputs S c source N shapes mem → 0 < S.power → Room S w port suffix js n j c →
    c.guesses + guessRows port suffix (j :: js) n * 8 ≤ c.base → x.Bounded w →
    ∃ z, ExecWithin w (program port j js) x z (ticks i t port suffix js n j) ∧
      z.regs (flag i t js) = decoded.isSome.toNat ∧ (∀ b < c.base, z.mem b = mem b) ∧
      ∀ v, decoded = some v →
        (∀ e, z.mem (a.widths + (arcNumber _ _ _ e).val) = (M v).width e) ∧
        (∀ e, z.mem (a.routes + (arcNumber _ _ _ e).val) = (arcNumber _ _ _ ((F v).route e)).val) ∧
        Retained S (paths v) N (M v) c z.mem

/-- A one-level block runs its terminal level. -/
private theorem execute_nil {i t : Params}
    {inside : ℕ → ℕ → Code .exact (Interior.Size i.k i.left i.right)}
    {finish : ℕ → ℕ → Code .exact (Terminal.Size t.k t.left t.right)}
    (terminal : Terminal.Pass t.k t.left t.right t.admission t.ranking finish) :
    Decides i t (fun port j js => code inside finish port js j) [] := by
  intro K I _ S w port suffix shapes n j A out₀ B₀ c source N F M paths codec tree mem x a
    decoded input power room _ fit
  have init : Terminal.state t.k t.left t.right S c n j (port + suffix) (2 ^ port)
      shapes mem = x := terminal_state ..
  have small := init.symm ▸ fit
  obtain ⟨z, run, bit, frame, image⟩ := Terminal.decide_leaf terminal S c source N tree mem
    input power room ⟨((Data.banks_fits_iff _ _).mp small.1).1, small.2⟩
  exact ⟨z, init ▸ run.mono (terminal_cost_le ..), bit, frame, image⟩

/-- An interior level guards the rest of the block, which runs at the decoded child. -/
private theorem execute_cons {i t : Params}
    {inside : ℕ → ℕ → Code .exact (Interior.Size i.k i.left i.right)}
    {finish : ℕ → ℕ → Code .exact (Terminal.Size t.k t.left t.right)}
    (interior : Interior.Pass i.k i.left i.right i.admission i.ranking inside) {next : ℕ}
    {js : List ℕ} (rest : Decides i t (fun port j js => code inside finish port js j) js) :
    Decides i t (fun port j js => code inside finish port js j) (next :: js) := by
  intro K I _ S w port suffix shapes n j A out₀ B₀ c source N F M paths codec tree
  cases tree with
  | @cons _ _ _ _ _ I B net place idx _ canonical demands terms J F M paths codecs br =>
    intro mem x a decoded input power room tapeEnd fit
    let tail := laneBits port suffix js
    let nodes := n * 2 ^ tagBits (2 ^ j)
    let d := advance S.fieldFactor c n j next tail
    have init : x = (Interior.state i.k i.left i.right S c n j next tail shapes mem).banks
        (args S i t port suffix shapes js nodes next d) := args_cons ..
    have allFit := init ▸ fit
    choose term same _ lay gridTerm rows using terms
    let ch (k : I) : NativeDecidingSlots.Child N place idx k := ⟨term k, gridTerm k, lay k, rows k⟩
    choose D step using fun k => source_exists (out := 2 ^ js.headD port) (B k)
    let chosen := fun k => (step k).some
    let P (v : Sigma J) (m : ℕ → ℕ) :=
      (∀ e, m (a.widths + (arcNumber _ _ _ e).val) = (M v.1 v.2).width e) ∧
      (∀ e, m (a.routes + (arcNumber _ _ _ e).val) =
        (arcNumber _ _ _ ((F v.1 v.2).route e)).val) ∧
      Retained S (paths v.1 v.2) (net v.1) (M v.1 v.2) d m
    obtain ⟨arith, envelope, room'⟩ := room
    let front := arena n j (shrinkBits next tail) (2 ^ next) c.base
    have lim : front.routes + front.count ≤ d.base := TerminalArena.tapes_before_advance ..
    have low : c.base ≤ front.widths := (base_before_rankBase ..).trans (rankBase_before_widths ..)
    have sep : front.routes = front.widths + front.count := rfl
    have tailEnd : d.guesses + guessRows port suffix (next :: js) nodes * 8 ≤ d.base := by
      change c.guesses + front.motifs * 8 + _ ≤ _
      change c.guesses + (front.motifs + guessRows port suffix (next :: js) nodes) * 8 ≤
        c.base at tapeEnd
      omega
    have fits := (Data.banks_fits_iff _ _).mp allFit.1
    obtain ⟨z, run, bit, frame, success⟩ := Interior.with_suffix interior
      (q := code inside finish port js next) (zero i t js) (flag i t js) _
      (args_zero ..) S c canonical N place chosen idx codecs mem P (fun k _ => ch k) demands
      {input with holds := input.holds.of_step canonical} power arith envelope
      ⟨fits.1, allFit.2⟩ tapeEnd (fun k _ m graph bounded =>
        rest S w port suffix shapes d (chosen k) (net k) (br k) m ((same k).symm ▸ graph)
          power room' tailEnd ⟨fits.2, bounded⟩)
    refine ⟨z, ?_, bit, frame, ?_⟩
    · rw [init]
      apply run.mono
      change _ ≤ Interior.cost i.admission i.ranking n j next tail true +
        ticks i t port suffix js nodes next + 2
      apply le_trans (Nat.add_le_add_right (interior_cost_le ..) _)
      dsimp only [tail, nodes, List.headD]
      split <;> omega
    · rintro ⟨k, v⟩ yes
      obtain ⟨-, rows, ws, rs, retained⟩ := success ⟨k, v⟩ yes
      exact ⟨ws, rs, (ch k).term, (ch k).selected,
        ShrinkVertexStep.selected_supply_le _ N _ (ch k).grid input.bounded, rows,
        same k ▸ retained⟩

/-- One program for every degree list decides every history of that degree list. -/
theorem exists_program : ∃ (i t : Params)
    (program : (port j : ℕ) → (js : List ℕ) → Code .exact (size i t js)),
    ∀ js, Decides i t program js := by
  obtain ⟨k, C, p, head⟩ := NativeDecidingGraph.exists_builder
  obtain ⟨l, h, H, inside, interior⟩ := Interior.exists_builder head
  obtain ⟨l', h', H', finish, terminal⟩ := Terminal.exists_builder head
  let i : Params := ⟨k, l, h, C, H⟩
  let t : Params := ⟨k, l', h', C, H'⟩
  refine ⟨i, t, fun port j js => code (i := i) (t := t) inside finish port js j, fun js => ?_⟩
  induction js with
  | nil => exact execute_nil (i := i) (t := t) terminal
  | cons next js rest => exact execute_cons (i := i) (t := t) interior rest

/-- A terminal level scales with the vertices and the lane volume. Its budget is affine in the
lane volume, with a constant term that does not depend on it. -/
private theorem terminal_scale (C H n j r s out u : ℕ) (hu : 0 < u) :
    Terminal.cost C H (u * n) j (r + s) out true ≤
      u * 2 ^ s * Terminal.cost C H n j r out true := by
  let m := u * 2 ^ s
  let fixed := Terminal.cost C H 0 j r out true
  have grow : fixed ≤ m * fixed := Nat.le_mul_of_pos_left _ (Nat.mul_pos hu (Nat.two_pow_pos s))
  have eqn : Terminal.cost C H (u * n) j (r + s) out true + m * fixed =
      m * Terminal.cost C H n j r out true + fixed := by
    simp only [m, fixed, Terminal.cost, time, NativeGraphAdmission.time, arcCount, bundleCount,
      shrinkBits, pow_add, ↓reduceIte]
    ring
  change _ ≤ m * _
  omega

/-- An interior level is a terminal level with the labeling of its child, which scales with the
vertices alone. -/
private theorem interior_scale (C H n j next tail s u : ℕ) (hu : 0 < u) :
    Interior.cost C H (u * n) j next (tail + s) true ≤
      u * 2 ^ s * Interior.cost C H n j next tail true := by
  have parts (n tail : ℕ) : Interior.cost C H n j next tail true =
      Terminal.cost C H n j (shrinkBits next tail) (2 ^ next) true +
        (15 * (n * 2 ^ tagBits (2 ^ j) * 2 ^ next) +
          NativeNextLabels.time (n * 2 ^ tagBits (2 ^ j)) next + 2) := by
    simp only [Interior.cost, Terminal.cost, ↓reduceIte]
    omega
  have labels (x : ℕ) : NativeNextLabels.time (u * x) next + u * 6 =
      u * NativeNextLabels.time x next + 6 := by
    simp only [NativeNextLabels.time]
    ring
  have level := terminal_scale C H n j (shrinkBits next tail) s (2 ^ next) u hu
  have shift : shrinkBits next (tail + s) = shrinkBits next tail + s := by
    simp only [shrinkBits, Nat.add_assoc]
  have grow : u ≤ u * 2 ^ s := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos s)
  have six : 6 ≤ u * 6 := Nat.le_mul_of_pos_left _ hu
  have := labels (n * 2 ^ tagBits (2 ^ j))
  rw [parts, parts, shift, Nat.mul_add, Nat.mul_add, Nat.mul_add]
  rw [Nat.mul_assoc u n]
  have e : 15 * (u * (n * 2 ^ tagBits (2 ^ j)) * 2 ^ next) =
      u * (15 * (n * 2 ^ tagBits (2 ^ j) * 2 ^ next)) := by ring
  rw [e]
  have := Nat.mul_le_mul_right (15 * (n * 2 ^ tagBits (2 ^ j) * 2 ^ next)) grow
  have := Nat.mul_le_mul_right (NativeNextLabels.time (n * 2 ^ tagBits (2 ^ j)) next) grow
  have := Nat.mul_le_mul_right 2 grow
  omega

/-- The budget of a block scales with the vertices and the free lane volume. -/
private theorem ticks_scale (i t : Params) (port suffix u : ℕ) (hu : 0 < u) :
    ∀ (js : List ℕ) (n j : ℕ),
      ticks i t port suffix js (u * n) j ≤ u * 2 ^ suffix * ticks i t port 0 js n j
  | [], n, j => by
    simpa only [ticks, Nat.add_zero] using
      terminal_scale t.admission t.ranking n j port suffix (2 ^ port) u hu
  | next :: js, n, j => by
    simp only [ticks, Nat.mul_add]
    rw [laneBits_eq port suffix js, Nat.mul_assoc u n]
    exact Nat.add_le_add (Nat.add_le_add (interior_scale _ _ _ _ _ _ _ _ hu)
      (ticks_scale i t port suffix u hu js _ next))
      (Nat.le_mul_of_pos_left 2 (Nat.mul_pos hu (Nat.two_pow_pos suffix)))

/-- The step budget of a block with `n` starting vertices and free lane suffix `suffix` is at
most `n * 2 ^ suffix` times the budget with one starting vertex and no suffix. -/
theorem ticks_le (i t : Params) (port suffix : ℕ) (js : List ℕ) (n j : ℕ) (hn : 0 < n) :
    ticks i t port suffix js n j ≤ n * 2 ^ suffix * ticks i t port 0 js 1 j := by
  simpa only [Nat.mul_one] using ticks_scale i t port suffix n hn js 1 j

end NativeDecidingGraph.Block

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable
