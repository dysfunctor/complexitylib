/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeDecidingGraph
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeInteriorTransition
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeChildTapes
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeCheckedTerminal
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeCheckedInterior
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeTerminalArena

/-!
# Deciding a whole shrinking level

A deciding program returns the verdict on the guessed payload of a shrinking level and, on
acceptance, the rows and layout of the decoded child. This file appends the checked child
builders to it, which number the decoded child only when the payload is accepted. A terminal
level ends with the numbered child tapes. An interior level also builds and labels the child
graph that the next level reads. Every initial register depends only on the public dimensions
and the cursor.

## Main definitions

* `Terminal.state`, `Interior.state`: the initial deciding bank and both layout banks.
* `Terminal.cost`, `Interior.cost`: the step budgets on both verdicts.
* `Terminal.Pass`, `Interior.Pass`: the contracts of a whole level.

## Main results

* `Terminal.exists_builder`, `Interior.exists_builder`: a deciding program satisfying
  `NativeDecidingGraph.Pass` extends to a program family satisfying the level contract.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeDecidingGraph

open WordRAM Geometry SixPartyLayout ShrinkVertexStep NativeBlock ForbiddenRows

/-- The paired-dart envelope bounds the ranking base, the child degree and the lane span. -/
private theorem envelope_fits {w n j r out base : ℕ}
    (envelope : Fits w (NativePairedDarts.wordEnvelope n j r out (arena n j r out base).rankBase)) :
    Fits w (arena n j r out base).rankBase ∧ Fits w out ∧ Fits w (2 ^ shrinkBits j r) := by
  simp only [NativePairedDarts.wordEnvelope, NativePairedDarts.endAddress_eq] at envelope
  generalize 2 ^ shrinkBits j r = span at envelope ⊢
  exact ⟨envelope.of_le (by omega), envelope.of_le (by omega), envelope.of_le (by omega)⟩

namespace Terminal

/-- The deciding bank followed by the two layout banks of the terminal child. -/
abbrev Size (k l h : ℕ) :=
  Registers k + (NativeTerminalChild.Registers l h + NativeTerminalChild.Registers l h)

/-- The deciding registers and both terminal layout banks over the incoming memory. -/
@[expose] def state {K : Type} (k l h : ℕ) (S : ShrinkGrid K) (c : Cursor)
    (n j r out shapes : ℕ) (mem : ℕ → ℕ) : Data (Size k l h) :=
  (initial k S c n j r out shapes mem).banks
    (Fin.addCases (NativeTerminalChild.arenaRegs l h n j r out c.base c.graph false)
      (NativeTerminalChild.arenaRegs l h n j r out c.base c.graph true))

/-- The step budget of a terminal level. It adds the numbering of the child on acceptance. -/
@[expose] def cost (C H n j r out : ℕ) (accepted : Bool) : ℕ :=
  let arcs := n * 2 ^ tagBits (2 ^ j) * out * 2 ^ r
  time C n j r out accepted + if accepted then H * (arcs + n * 2 ^ tagBits (2 ^ j) * 2 ^ r + 1) +
    2 * ((7 * out + 78) * arcs) + 20 * arcs + 19 else 2

/-- The contract of a terminal level. It returns the decoder's verdict. On acceptance the memory
also holds the rows and the numbered tapes of the decoded child. -/
@[expose] def Pass (k l h C H : ℕ) (program : ℕ → ℕ → Code .exact (Size k l h)) : Prop :=
  ∀ {K I : Type} [CommSemiring K] (S : ShrinkGrid K) (c : Cursor) {n j r out out₀ shapes w : ℕ}
    {A : Level n (2 ^ j) (shrinkBits j r)} {B₀ : Level (n * 2 ^ tagBits (2 ^ j)) out₀ r}
    (source : ShrinkVertexStep A B₀) (N : A.Network K)
    {B : I → Level (n * 2 ^ tagBits (2 ^ j)) out r} (place : (i : I) → ShrinkVertexStep A (B i))
    (idx : S.GuessIndex (bundleCount n j r * (3 * quarter (2 ^ j))) I) (mem : ℕ → ℕ),
    let a := arena n j r out c.base
    let decoded := (PayloadCodec.ofIndex idx).read
      fun t col => mem (c.guesses + t.val * 8 + col.val)
    ∀ children : ∀ i, decoded = some i → NativeDecidingSlots.Child N place idx i,
    (∀ t, idx.demand t = (relativeBundleOrder source.geometry).demandAt
      (source.inputNetwork N).width (source.motifAt t)) →
    Inputs S c source N shapes mem → 0 < S.power → Arithmetic S w n j r c.widthBound →
    Fits w (NativePairedDarts.wordEnvelope n j r out a.rankBase) →
    (initial k S c n j r out shapes mem).Bounded w →
    ∃ z, ExecWithin w (program j out) (state k l h S c n j r out shapes mem) z
        (cost C H n j r out decoded.isSome) ∧
      z.regs ((result k).castAdd _) = decoded.isSome.toNat ∧
      (∀ i (hi : decoded = some i),
        Rows (place i) a (children i hi).term.width N z.mem ∧ ChildTapes (place i) a.rankBase
          ((place i).outputNumbering.network (children i hi).term.network).width z.mem) ∧
      ∀ b < c.base, z.mem b = mem b

/-- Guarding the checked terminal child builder `NativeTerminalChild.exists_checked_builder` by a
deciding program gives a terminal level. -/
theorem exists_builder {k C : ℕ} {p : ℕ → ℕ → Code .exact (Registers k)}
    (head : NativeDecidingGraph.Pass k C p) :
    ∃ (l h H : ℕ) (program : ℕ → ℕ → Code .exact (Size k l h)), Pass k l h C H program := by
  obtain ⟨l, h, H, q, build⟩ := NativeTerminalChild.exists_checked_builder
  refine ⟨l, h, H, fun j out => BankSelection.checked (p j out) (result k) (layout k) q
    (NativeTerminalChild.zeroReg l h), ?_⟩
  intro K I _ S c n j r out out₀ shapes w A B₀ source N B place idx mem a decoded children
    demands input power arithmetic envelope small
  obtain ⟨rankRoom, degree, lanes⟩ := envelope_fits envelope
  obtain ⟨y, run, bit, ready, old⟩ := head S c source N place idx mem children demands input
    power arithmetic rankRoom degree lanes small.2
  obtain ⟨z, exec, kept, -, image, frame⟩ := build N (source := source) (base := c.base)
    (fun i : {i // decoded = some i} => place i.val) (fun i => (children i.val i.property).term)
    (result k) (layout k) decoded.attach run small input.allocated input.holds old
    (by rw [Option.isSome_attach]; exact bit)
    (fun i _ => ⟨(ready i.val i.property).1, (ready i.val i.property).2, envelope⟩)
  refine ⟨z, exec.mono ?_, (kept _).trans bit, fun i hi => ?_, frame⟩
  · rw [Option.isSome_attach]
    dsimp only [cost, decoded, a, arena]
    split <;> omega
  obtain ⟨rows, widths, routes, departures⟩ := image ⟨i, hi⟩ (Option.attach_eq_some _ _)
  exact ⟨rows, widths, routes, departures⟩

end Terminal

namespace Interior

/-- The deciding bank followed by the two layout banks of the interior child. -/
abbrev Size (k l h : ℕ) := Registers k +
  ((NativeTerminalChild.Registers l h + 14 + 50) + (NativeTerminalChild.Registers l h + 14 + 50))

/-- The deciding registers and both interior layout banks over the incoming memory. The child
graph arrays start right after the route tape. -/
@[expose] def state {K : Type} (k l h : ℕ) (S : ShrinkGrid K) (c : Cursor)
    (n j next tail shapes : ℕ) (mem : ℕ → ℕ) : Data (Size k l h) :=
  let a := arena n j (shrinkBits next tail) (2 ^ next) c.base
  let child := NativeChildGraph.rawGraph (a.routes + a.count) (n * 2 ^ tagBits (2 ^ j) * 2 ^ next)
  (initial k S c n j (shrinkBits next tail) (2 ^ next) shapes mem).banks
    (Fin.addCases (NativeChildGraph.arenaRegs l h n j next tail c.base c.graph false child)
      (NativeChildGraph.arenaRegs l h n j next tail c.base c.graph true child))

/-- The step budget of an interior level. It adds the numbering and labeling of the child on
acceptance. -/
@[expose] def cost (C H n j next tail : ℕ) (accepted : Bool) : ℕ :=
  let r := shrinkBits next tail
  let nodes := n * 2 ^ tagBits (2 ^ j)
  let arcs := nodes * 2 ^ next * 2 ^ r
  time C n j r (2 ^ next) accepted + if accepted then H * (arcs + nodes * 2 ^ r + 1) +
    2 * ((7 * 2 ^ next + 78) * arcs) + 20 * arcs + 15 * (nodes * 2 ^ next) + 18 +
    NativeNextLabels.time nodes next + 3 else 2

/-- The contract of an interior level. It returns the decoder's verdict. On acceptance the
memory also holds the rows and the numbered tapes of the decoded child, and the advanced cursor
`advance` describes the child as the input of the next level. -/
@[expose] def Pass (k l h C H : ℕ) (program : ℕ → ℕ → Code .exact (Size k l h)) : Prop :=
  ∀ {K I : Type} [CommSemiring K] (S : ShrinkGrid K) (c : Cursor)
    {n j next tail out₀ newOut shapes w : ℕ}
    {A : Level n (2 ^ j) (shrinkBits j (shrinkBits next tail))}
    {B₀ : Level (n * 2 ^ tagBits (2 ^ j)) out₀ (shrinkBits next tail)}
    (source : ShrinkVertexStep A B₀) (N : A.Network K)
    {B : I → Level (n * 2 ^ tagBits (2 ^ j)) (2 ^ next) (shrinkBits next tail)}
    {D : I → Level (n * 2 ^ tagBits (2 ^ j) * 2 ^ tagBits (2 ^ next)) newOut tail}
    (place : (i : I) → ShrinkVertexStep A (B i)) (later : (i : I) → ShrinkVertexStep (B i) (D i))
    (idx : S.GuessIndex (bundleCount n j (shrinkBits next tail) * (3 * quarter (2 ^ j))) I)
    (mem : ℕ → ℕ),
    let r := shrinkBits next tail
    let a := arena n j r (2 ^ next) c.base
    let d := advance S.fieldFactor c n j next tail
    let decoded := (PayloadCodec.ofIndex idx).read
      fun t col => mem (c.guesses + t.val * 8 + col.val)
    ∀ children : ∀ i, decoded = some i → NativeDecidingSlots.Child N place idx i,
    (∀ t, idx.demand t = (relativeBundleOrder source.geometry).demandAt
      (source.inputNetwork N).width (source.motifAt t)) →
    Inputs S c source N shapes mem → 0 < S.power → Arithmetic S w n j r c.widthBound →
    Fits w (NativePairedDarts.wordEnvelope n j r (2 ^ next) a.rankBase) →
    (initial k S c n j r (2 ^ next) shapes mem).Bounded w →
    ∃ z, ExecWithin w (program j next) (state k l h S c n j next tail shapes mem) z
        (cost C H n j next tail decoded.isSome) ∧
      z.regs ((result k).castAdd _) = decoded.isSome.toNat ∧
      (∀ i (hi : decoded = some i),
        let child := (place i).outputNumbering.network (children i hi).term.network
        Rows (place i) a (children i hi).term.width N z.mem ∧
          Inputs S d (later i) child shapes z.mem ∧
          ChildTapes (place i) a.rankBase child.width z.mem) ∧
      ∀ b < c.base, z.mem b = mem b

/-- The next cursor's base lies under the paired-dart envelope of the level. -/
private theorem base_le_envelope (factor : ℕ) (c : Cursor) (n j next tail : ℕ) :
    (advance factor c n j next tail).base ≤
      NativePairedDarts.wordEnvelope n j (shrinkBits next tail) (2 ^ next)
        (arena n j (shrinkBits next tail) (2 ^ next) c.base).rankBase := by
  have cap := tagBits_capacity (2 ^ next)
  have lenLt : length (2 ^ next) < 2 ^ shrinkBits j (shrinkBits next tail) := by
    have : tagBits (2 ^ next) ≤ shrinkBits j (shrinkBits next tail) := by
      simp only [shrinkBits]; omega
    calc length (2 ^ next) < 2 ^ tagBits (2 ^ next) := by simp only [length]; nlinarith [cap]
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) this
  have arcs : n * 2 ^ tagBits (2 ^ j) * 2 ^ shrinkBits next tail ≤
      arcCount n j (shrinkBits next tail) := by
    have e : arcCount n j (shrinkBits next tail) = n * 2 ^ tagBits (2 ^ j) *
        2 ^ shrinkBits next tail * (2 ^ j * 2 ^ (2 * 2 ^ j + 1) * 2 ^ j) := by
      simp only [arcCount, shrinkBits, pow_add]; ring
    rw [e]
    exact Nat.le_mul_of_pos_right _ (by positivity)
  have o := Nat.one_le_two_pow (n := next)
  have rr := Nat.one_le_two_pow (n := shrinkBits next tail)
  simp only [advance, entryCursor, NativeNextLabels.frontier, NativeNextLabels.scratchBase,
    NativeNextLabels.labelBase, NativeChildGraph.rawGraph, NativePairedDarts.wordEnvelope,
    NativePairedDarts.endAddress_eq, arena, NativeChildDartTable.dartBase,
    NativeChildRankProducer.rankBase]
  generalize arcCount n j (shrinkBits next tail) = A at *
  generalize 2 ^ shrinkBits j (shrinkBits next tail) = L at *
  generalize n * 2 ^ tagBits (2 ^ j) = nodes at *
  generalize 2 ^ next = out at *
  generalize 2 ^ shrinkBits next tail = R at *
  have p1 : nodes * out * R * 9 ≤ 9 * A * out := by nlinarith
  have p2 : nodes * out ≤ nodes * out * R := Nat.le_mul_of_pos_right _ rr
  have p3 : nodes ≤ nodes * out := Nat.le_mul_of_pos_right _ o
  omega

/-- The guess words of the next level end below the next cursor's base. -/
private theorem next_guesses_end (factor : ℕ) {c : Cursor} {n j next tail : ℕ}
    (guessesEnd : c.guesses + bundleCount n j (shrinkBits next tail) * (3 * quarter (2 ^ j)) * 8
      ≤ c.base) :
    let d := advance factor c n j next tail
    d.guesses + bundleCount (n * 2 ^ tagBits (2 ^ j)) next tail * (3 * quarter (2 ^ next)) * 8 ≤
      d.base := by
  intro d
  have q : 4 * quarter (2 ^ next) ≤ 2 ^ (2 * 2 ^ next + 1) * 2 ^ next := by
    simp only [quarter]; exact Nat.mul_div_le _ _
  have key : bundleCount (n * 2 ^ tagBits (2 ^ j)) next tail * (3 * quarter (2 ^ next)) * 8 ≤
      6 * (n * 2 ^ tagBits (2 ^ j) * 2 ^ next * 2 ^ shrinkBits next tail) := by
    have e : 2 ^ shrinkBits next tail =
        2 ^ (2 * 2 ^ next + 1) * 2 ^ next * 2 ^ tagBits (2 ^ next) * 2 ^ tail := by
      simp only [shrinkBits, pow_add]; ring
    rw [e]
    simp only [bundleCount]
    have := Nat.mul_le_mul_left (6 * (n * 2 ^ tagBits (2 ^ j) * 2 ^ next *
      2 ^ tagBits (2 ^ next) * 2 ^ tail)) q
    nlinarith [this]
  have hi := (rankBase_before_widths n j (shrinkBits next tail) (2 ^ next) c.base).trans
    (TerminalArena.tapes_before_advance n j next tail c.base |>.trans' (by
      dsimp only [arena]; omega))
  change c.guesses + _ * 8 + _ ≤ d.base
  have : c.base + 6 * (n * 2 ^ tagBits (2 ^ j) * 2 ^ next * 2 ^ shrinkBits next tail) ≤
      (arena n j (shrinkBits next tail) (2 ^ next) c.base).rankBase := by
    dsimp only [arena]; omega
  have : (arena n j (shrinkBits next tail) (2 ^ next) c.base).rankBase ≤ d.base := hi
  dsimp only [arena] at guessesEnd ⊢
  omega

/-- Guarding the checked labeled interior builder `NativeChildGraph.exists_checked_labeled_builder`
by a deciding program gives an interior level. -/
theorem exists_builder {k C : ℕ} {p : ℕ → ℕ → Code .exact (Registers k)}
    (head : NativeDecidingGraph.Pass k C p) :
    ∃ (l h H : ℕ) (program : ℕ → ℕ → Code .exact (Size k l h)), Pass k l h C H program := by
  obtain ⟨l, h, H, q, build⟩ := NativeChildGraph.exists_checked_labeled_builder
  refine ⟨l, h, H, fun j next => BankSelection.checked (p j (2 ^ next)) (result k) (layout k)
    (q next) (((NativeTerminalChild.zeroReg l h).castAdd 14).castAdd 50), ?_⟩
  intro K I _ S c n j next tail out₀ newOut shapes w A B₀ source N B D place later idx mem r a d
    decoded children demands input power arithmetic envelope small
  obtain ⟨rankRoom, degree, lanes⟩ := envelope_fits envelope
  obtain ⟨y, run, bit, ready, old⟩ := head S c source N place idx mem children demands input
    power arithmetic rankRoom degree lanes small.2
  obtain ⟨z, exec, kept, -, image, frame⟩ := build N (source := source) (base := c.base)
    (fun i : {i // decoded = some i} => place i.val) (fun i => later i.val)
    (fun i => (children i.val i.property).term)
    (NativeChildGraph.rawGraph (a.routes + a.count) (n * 2 ^ tagBits (2 ^ j) * 2 ^ next))
    (result k) (layout k) decoded.attach run small input.allocated input.holds old
    (by rw [Option.isSome_attach]; exact bit)
    (fun i _ => ⟨(ready i.val i.property).1, (ready i.val i.property).2, envelope, le_rfl,
      le_rfl, le_rfl, envelope.of_le (base_le_envelope S.fieldFactor c n j next tail)⟩)
  have low : c.base ≤ a.widths :=
    (base_before_rankBase ..).trans (rankBase_before_widths ..)
  have high : a.routes + a.count ≤ d.base := TerminalArena.tapes_before_advance ..
  have routes : a.routes = a.widths + a.count := rfl
  refine ⟨z, exec.mono ?_, (kept _).trans bit, fun i hi => ?_, frame⟩
  · rw [Option.isSome_attach]
    dsimp only [cost, decoded, a, arena]
    split <;> omega
  obtain ⟨rows, allocated, holds, -, tapes⟩ := image ⟨i, hi⟩ (Option.attach_eq_some _ _)
  have below : c.base ≤ d.base := by omega
  refine ⟨rows, ⟨allocated, holds, ?_, tapes.widths,
    (place i).selected_output_le N _ (children i hi).grid input.bounded,
    next_guesses_end S.fieldFactor input.guessesEnd,
    input.shapesEnd.trans below, input.shapesAt.of_frame input.shapesEnd frame⟩, tapes⟩
  change a.widths + a.count ≤ d.base
  omega

end Interior

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeDecidingGraph
