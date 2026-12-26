/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeDecidingLevels
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryShrinkDecisionTree
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeCheckedTape
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeTerminalArena

/-!
# Records of a decided shrinking history

A shrinking block decides a tape of guessed words level by level. `NativeDecidingLevels` gives
the program of one level. This file states what a whole accepted history leaves in memory and
runs the two ends of the recursion: the last level of a history, and an interior level followed
by an arbitrary program for the rest of the history. The rest is read at the child that the
interior level decodes, and it runs only when the interior level accepts.

## Main definitions

* `NativeBlock.Room`: the word bounds of every level of a block, along the cursors the
  levels reach.
* `NativeBlock.Retained`: at every level of an accepted history, the rows of the selected
  term, its cheaper layout and its width bound.

## Main results

* `NativeBlock.Retained.of_frame`: the records survive writes above the last level's rank base.
* `NativeDecidingGraph.Terminal.decide_leaf`: a terminal level decides a one-level history and
  leaves its records and the numbered terminal network.
* `NativeDecidingGraph.Interior.with_suffix`: an interior level guards a program for the rest
  of the history, which runs at the decoded child.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable

open WordRAM Geometry SixPartyLayout ShrinkVertexStep ForbiddenRows

namespace NativeBlock

/-- The word bounds of every level of a block: the deciding arithmetic and the paired-dart
envelope of each level, at the cursor that the preceding levels reach. -/
@[expose] def Room {K : Type} (S : ShrinkGrid K) (w port suffix : ℕ) :
    List ℕ → ℕ → ℕ → Cursor → Prop
  | [], n, j, c =>
    NativeDecidingGraph.Arithmetic S w n j (port + suffix) c.widthBound ∧
      Fits w (NativePairedDarts.wordEnvelope n j (port + suffix) (2 ^ port)
        (arena n j (port + suffix) (2 ^ port) c.base).rankBase)
  | next :: js, n, j, c =>
    let r := shrinkBits next (laneBits port suffix js)
    NativeDecidingGraph.Arithmetic S w n j r c.widthBound ∧
      Fits w (NativePairedDarts.wordEnvelope n j r (2 ^ next)
        (arena n j r (2 ^ next) c.base).rankBase) ∧
      Room S w port suffix js (n * 2 ^ tagBits (2 ^ j)) next
        (advance S.fieldFactor c n j next (laneBits port suffix js))

/-- The records that an accepted history leaves in memory. At each level the selected term
has the cheaper layout, its widths are at most the level's width bound, and its rows lie in
the level's arena. The next level continues at the numbered child of that term, and the
numbered child of the last level is the terminal network. -/
@[expose] def Retained {K : Type} [CommSemiring K] (S : ShrinkGrid K) {port suffix : ℕ} :
    {js : List ℕ} → {n : ℕ} → {A : Level n (2 ^ js.headD port) (laneBits port suffix js)} →
    {Z : Level (beforeRefresh js n) (2 ^ port) (port + suffix)} →
    ShrinkVertexHistory port suffix js A Z → A.Network K → Z.Network K →
    Cursor → (ℕ → ℕ) → Prop
  | [], _, _, _, .nil _, N, M, _, _ => M = N
  | j :: js, n, _, _, .cons step after, N, M, c, mem =>
    ∃ term : step.geometry.PackedTerm (step.inputNetwork N) step.layout (2 ^ js.headD port)
        (cyclicTag (BitString.zmodEquivFin (tagBits (2 ^ j)))),
      step.layout = cheaperLayout term.width ∧
      (∀ m e, term.width m e ≤ (c.widthBound + 1) * S.fieldFactor) ∧
      Rows step (arena n j (laneBits port suffix js) (2 ^ js.headD port) c.base) term.width N
        mem ∧
      Retained S after (step.outputNumbering.network term.network) M
        (advance S.fieldFactor c n j (js.headD port) (laneBits port suffix js.tail)) mem
termination_by structural history => history

/-- Every level of a history lies at or above its first base, so the rank base of the last
level is at least that base. -/
private theorem base_le_final_rankBase (port suffix : ℕ) (js : List ℕ) (n j base : ℕ) :
    base ≤ (TerminalArena.finalArena port suffix js n j base).rankBase := by
  rw [TerminalArena.finalArena_eq]
  exact (show base ≤ _ by unfold TerminalArena.Plan.base; omega).trans (base_before_rankBase ..)

/-- The records of a nonempty history survive any writes at or above the rank base of its last
level. -/
theorem Retained.of_frame {K : Type} [CommSemiring K] {S : ShrinkGrid K} {port suffix : ℕ}
    {old new : ℕ → ℕ} : ∀ {js : List ℕ} {n j : ℕ}
      {A : Level n (2 ^ j) (laneBits port suffix (j :: js))}
      {Z : Level (beforeRefresh (j :: js) n) (2 ^ port) (port + suffix)}
      {path : ShrinkVertexHistory port suffix (j :: js) A Z} {N : A.Network K} {M : Z.Network K}
      {c : Cursor}, Retained S path N M c old →
      (∀ k < (TerminalArena.finalArena port suffix js n j c.base).rankBase, new k = old k) →
      Retained S path N M c new
  | [], n, j, _, _, .cons step (.nil _), N, M, c, kept, frame => by
    obtain ⟨term, layout, bound, rows, same⟩ := kept
    exact ⟨term, layout, bound, rows.of_frame frame, same⟩
  | next :: js, n, j, _, _, .cons step after, N, M, c, kept, frame => by
    obtain ⟨term, layout, bound, rows, rest⟩ := kept
    let a := arena n j (laneBits port suffix (next :: js)) (2 ^ next) c.base
    have tapes : a.routes + a.count ≤
        TerminalArena.advanceBase n j next (laneBits port suffix js) c.base :=
      TerminalArena.tapes_before_advance ..
    have fin := base_le_final_rankBase port suffix js (n * 2 ^ tagBits (2 ^ j)) next
      (TerminalArena.advanceBase n j next (laneBits port suffix js) c.base)
    have rank : a.rankBase ≤ a.widths := rankBase_before_widths ..
    have routes : a.routes = a.widths + a.count := rfl
    exact ⟨term, layout, bound, rows.of_frame fun k (hk : k < a.rankBase) => frame k (by
      change k < (TerminalArena.finalArena port suffix js _ next _).rankBase; omega),
      rest.of_frame frame⟩

end NativeBlock

namespace NativeDecidingGraph

open NativeBlock

namespace Terminal

/-- The empty rest of a history decodes to its own network. -/
private theorem retained_nil {K : Type} [CommSemiring K] {S : ShrinkGrid K} {port suffix n : ℕ}
    {A : Level n (2 ^ port) (port + suffix)} {N : A.Network K} {I : Type}
    {F : I → Level n (2 ^ port) (port + suffix)} {M : (i : I) → (F i).Network K}
    {paths : (i : I) → ShrinkVertexHistory port suffix [] A (F i)} {codec : PayloadCodec 0 I}
    (tree : ShrinkDecisionTree S port suffix [] A N I F M paths codec) (c : Cursor)
    (mem : ℕ → ℕ) (i : I) : Retained S (paths i) N (M i) c mem := by
  cases tree with
  | nil => rfl

/-- A terminal level decides a one-level history. It returns the verdict on the whole tape.
On acceptance memory holds the numbered terminal network and the records of the history. -/
theorem decide_leaf {k l h C H : ℕ} {p : ℕ → ℕ → Code .exact (Size k l h)}
    (machine : Pass k l h C H p) {K I : Type} [CommSemiring K] (S : ShrinkGrid K) (c : Cursor)
    {port suffix n j out₀ shapes w : ℕ} {A : Level n (2 ^ j) (shrinkBits j (port + suffix))}
    {B₀ : Level (n * 2 ^ tagBits (2 ^ j)) out₀ (port + suffix)}
    (source : ShrinkVertexStep A B₀) (N : A.Network K)
    {F : I → Level (n * 2 ^ tagBits (2 ^ j)) (2 ^ port) (port + suffix)}
    {M : (i : I) → (F i).Network K} {paths : (i : I) → ShrinkVertexHistory port suffix [j] A (F i)}
    {codec : PayloadCodec (guessRows port suffix [j] n) I}
    (decision : ShrinkDecisionTree S port suffix [j] A N I F M paths codec) (mem : ℕ → ℕ) :
    let r := port + suffix
    let out := 2 ^ port
    let a := arena n j r out c.base
    let whole := codec.read (NativeCheckedTape.words (guessRows port suffix [j] n) c.guesses mem)
    Inputs S c source N shapes mem → 0 < S.power → Room S w port suffix [] n j c →
    (initial k S c n j r out shapes mem).Bounded w →
    ∃ z, ExecWithin w (p j out) (state k l h S c n j r out shapes mem) z
        (cost C H n j r out whole.isSome) ∧
      z.regs ((result k).castAdd _) = whole.isSome.toNat ∧
      (∀ b < c.base, z.mem b = mem b) ∧ ∀ i, whole = some i →
        (∀ e, z.mem (a.widths + (arcNumber _ _ _ e).val) = (M i).width e) ∧
        (∀ e, z.mem (a.routes + (arcNumber _ _ _ e).val) =
          (arcNumber _ _ _ ((F i).route e)).val) ∧
        Retained S (paths i) N (M i) c z.mem := by
  classical
  cases decision with
  | @cons _ _ _ _ _ I B net place idx _ canonical demands terms J F M paths codecs branches =>
    intro r out a whole input power room small
    obtain ⟨arithmetic, envelope⟩ := room
    choose term same _ lay gridTerm rows using terms
    let ch (i : I) : NativeDecidingSlots.Child N place idx i :=
      ⟨term i, gridTerm i, lay i, rows i⟩
    let head := (PayloadCodec.ofIndex idx).read (NativeCheckedTape.words a.motifs c.guesses mem)
    let t : PayloadTape (guessRows port suffix [] (n * 2 ^ tagBits (2 ^ j))) :=
      NativeCheckedTape.words (guessRows port suffix [j] n) c.guesses mem ∘ Fin.natAdd a.motifs
    have parse : whole = head.bind fun i => ((codecs i).read t).map (Sigma.mk i) := rfl
    have bits : whole.isSome = head.isSome := by
      rw [parse]
      cases head with
      | none => rfl
      | some i => simpa only [Option.bind_some, Option.isSome_map, Option.isSome_some] using
          ((branches i).empty_output t).1
    obtain ⟨z, run, bit, ready, frame⟩ := machine S c canonical N place idx mem (fun i _ => ch i)
      demands {input with holds := input.holds.of_step canonical} power arithmetic envelope small
    refine ⟨z, bits.symm ▸ run, bits.symm ▸ bit, frame, ?_⟩
    rintro ⟨i, v⟩ hit
    have first : head = some i := by
      rw [parse] at hit
      obtain ⟨k, hk, hm⟩ := Option.bind_eq_some_iff.mp hit
      obtain ⟨u, -, ⟨⟩⟩ := Option.map_eq_some_iff.mp hm
      exact hk
    obtain ⟨rows, tapes⟩ := ready i first
    obtain ⟨widths, routes⟩ := ((branches i).empty_output t).2 v
    have tail := retained_nil (branches i) (advance S.fieldFactor c n j port (port + suffix))
      z.mem v
    rw [same i] at widths tail
    exact ⟨fun e => (tapes.widths e).trans (widths e).symm,
      fun e => (tapes.routes e).trans (congrArg (fun a => (arcNumber _ _ _ a).val) (routes e).symm),
      (ch i).term, (ch i).selected,
      ShrinkVertexStep.selected_supply_le _ N _ (ch i).grid input.bounded, rows, tail⟩

end Terminal

namespace Interior

/-- An interior level guards a program `q` for the rest of the history. The rest runs only on
an accepted level, at the decoded child, which the next level reads through `advance`. Its
verdict becomes the verdict on the whole tape, and memory below the base is kept on every
branch. On acceptance memory also keeps the rows of the decoded child. The child and the
contract of the rest are needed only at the decoded index. -/
theorem with_suffix {k l h C H s u : ℕ} {p : ℕ → ℕ → Code .exact (Size k l h)}
    (inside : Pass k l h C H p) {q : Code .exact s} (zero answer : Fin s) (regs : Fin s → ℕ)
    (zeroAt : regs zero = 0) {K I : Type} [CommSemiring K] (S : ShrinkGrid K) (c : Cursor)
    {n j next tail out₀ newOut shapes w rest : ℕ}
    {A : Level n (2 ^ j) (shrinkBits j (shrinkBits next tail))}
    {B₀ : Level (n * 2 ^ tagBits (2 ^ j)) out₀ (shrinkBits next tail)}
    (source : ShrinkVertexStep A B₀) (N : A.Network K)
    {B : I → Level (n * 2 ^ tagBits (2 ^ j)) (2 ^ next) (shrinkBits next tail)}
    {D : I → Level (n * 2 ^ tagBits (2 ^ j) * 2 ^ tagBits (2 ^ next)) newOut tail}
    (place : (i : I) → ShrinkVertexStep A (B i)) (later : (i : I) → ShrinkVertexStep (B i) (D i))
    (idx : S.GuessIndex (bundleCount n j (shrinkBits next tail) * (3 * quarter (2 ^ j))) I)
    {J : I → Type} (codec : ∀ i, PayloadCodec rest (J i)) (mem : ℕ → ℕ)
    (accepted : Sigma J → (ℕ → ℕ) → Prop) :
    let r := shrinkBits next tail
    let a := arena n j r (2 ^ next) c.base
    let d := advance S.fieldFactor c n j next tail
    let head := (PayloadCodec.ofIndex idx).read (NativeCheckedTape.words a.motifs c.guesses mem)
    let whole := ((PayloadCodec.ofIndex idx).append codec).read
      (NativeCheckedTape.words (a.motifs + rest) c.guesses mem)
    let x := state k l h S c n j next tail shapes mem
    let flag : Fin (Size k l h) := (result k).castAdd _
    ∀ children : ∀ i, head = some i → NativeDecidingSlots.Child N place idx i,
    (∀ t, idx.demand t = (relativeBundleOrder source.geometry).demandAt
      (source.inputNetwork N).width (source.motifAt t)) →
    Inputs S c source N shapes mem → 0 < S.power → Arithmetic S w n j r c.widthBound →
    Fits w (NativePairedDarts.wordEnvelope n j r (2 ^ next) a.rankBase) → x.Bounded w →
    c.guesses + (a.motifs + rest) * 8 ≤ c.base →
    (∀ i (hi : head = some i) (m : ℕ → ℕ),
      Inputs S d (later i) ((place i).outputNumbering.network (children i hi).term.network)
        shapes m →
      (∀ v, Fits w (m v)) →
      let decoded := (codec i).read (NativeCheckedTape.words rest d.guesses m)
      ∃ z, ExecWithin w q ⟨regs, m⟩ z u ∧ z.regs answer = decoded.isSome.toNat ∧
        (∀ b < d.base, z.mem b = m b) ∧ ∀ v, decoded = some v → accepted ⟨i, v⟩ z.mem) →
    ∃ z, ExecWithin w (CheckedChoice.code (p j next) flag q zero answer) (x.banks regs) z
        (cost C H n j next tail head.isSome + if head.isSome then u + 2 else 2) ∧
      z.regs (flag.castAdd s) = whole.isSome.toNat ∧ (∀ b < c.base, z.mem b = mem b) ∧
      ∀ v, whole = some v → ∃ hi : head = some v.1,
        Rows (place v.1) a (children v.1 hi).term.width N z.mem ∧ accepted v z.mem := by
  intro r a d head whole x flag children demands input power arithmetic envelope small guessEnd
    suffix
  obtain ⟨y, run, bit, ready, old⟩ := inside S c source N place later idx mem
    children demands input power arithmetic envelope
    ⟨((Data.banks_fits_iff _ _).mp small.1).1, small.2⟩
  have bound := (run.bounded small).2
  have high : a.routes + a.count ≤ d.base := TerminalArena.tapes_before_advance ..
  have low : c.base ≤ a.rankBase := base_before_rankBase ..
  have mid : a.rankBase ≤ a.widths := rankBase_before_widths ..
  have routes : a.routes = a.widths + a.count := rfl
  refine NativeCheckedTape.exec (PayloadCodec.ofIndex idx) codec flag zero answer regs zeroAt run
    bit (fun _ _ v _ lt => old v (lt.trans_le guessEnd)) (fun m => ∀ b < c.base, m b = mem b) old
    (fun v m => ∃ hi : head = some v.1,
      Rows (place v.1) a (children v.1 hi).term.width N m ∧ accepted v m) fun i hit => ?_
  obtain ⟨rows, graph, -⟩ := ready i hit
  obtain ⟨z, suffixRun, suffixBit, frame, success⟩ := suffix i hit y.mem graph bound
  exact ⟨z, suffixRun, suffixBit, fun b hb => (frame b (by omega)).trans (old b hb),
    fun v decoded =>
      ⟨hit, rows.of_frame fun b (hb : b < a.rankBase) => frame b (by omega), success v decoded⟩⟩

end Interior

end NativeDecidingGraph

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable
