/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.PackedPinSweep
public import CslibFrontier.Computability.WordRAM.Trace.CanonicalConsumer
import all CslibFrontier.Computability.WordRAM.Trace.CheckerPins
import all CslibFrontier.Computability.WordRAM.Trace.PackedPinSweep
import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Computability.WordRAM.CountingLoop

/-!
# The native checker pin program generates its own graph opcode tape

Input, gate, designated output and fan-out junction vertices occupy consecutive
regions. The native control copies literal De Morgan operation words in the gate
region and selects the fixed kinds elsewhere. It then places all checker pins.

* `circuit_tag`: the generated opcode is the exact kind of the canonical graph vertex.
* `circuitCode_exec`: the fixed native program writes every physical checker pin
  in at most 136 ticks per original or junction vertex plus four.
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Jobs.CheckerPins.TagTape

/-- A native tag tape consists of input, gate, output and fan-out junction vertices in order. -/
structure Layout where
  /-- Source of the literal gate operation words. -/
  gateSource : ℕ
  /-- Destination of all vertex opcodes. -/
  target : ℕ
  /-- Number of input vertices. -/
  inputs : ℕ
  /-- Number of gate vertices. -/
  gates : ℕ
  /-- Number of designated output vertices. -/
  outputs : ℕ
  /-- Number of fan-out junctions. -/
  junctions : ℕ

/-- Index of the first output vertex. -/
def Layout.firstOutput (L : Layout) : ℕ := L.inputs + L.gates

/-- Index of the first junction vertex. -/
def Layout.firstJunction (L : Layout) : ℕ := L.firstOutput + L.outputs

/-- Number of literal vertex opcodes. -/
def Layout.count (L : Layout) : ℕ := L.firstJunction + L.junctions

/-- The selected opcode is copied only in the gate region. The other three regions have
the fixed input copy, output copy and junction truth tables. -/
def tag (L : Layout) (m : ℕ → ℕ) (i : ℕ) : ℕ :=
  if i < L.inputs then Kind.copyOutput.tag
  else if i < L.firstOutput then m (L.gateSource + (i - L.inputs))
  else if i < L.firstJunction then Kind.copyBoundary.tag
  else Kind.junction.tag

private abbrev idx : Fin 10 := 0
private abbrev cursor : Fin 10 := 1
private abbrev firstGate : Fin 10 := 2
private abbrev firstOutput : Fin 10 := 3
private abbrev firstJunction : Fin 10 := 4
private abbrev limit : Fin 10 := 5
private abbrev gateBase : Fin 10 := 6
private abbrev one : Fin 10 := 7
private abbrev opword : Fin 10 := 8
private abbrev scratch : Fin 10 := 9

private def gateTag : Code .exact 10 :=
  .seq (.op (.exactBin .sub scratch idx firstGate))
    (.seq (.op (.exactBin .add scratch gateBase scratch)) (.op (.load opword scratch)))

private def select : Code .exact 10 :=
  .branch (.lt idx firstGate) (.op (.const opword 5)) <|
    .branch (.lt idx firstOutput) gateTag <|
      .branch (.lt idx firstJunction) (.op (.const opword 7)) (.op (.const opword 6))

private def advance : Code .exact 10 :=
  .seq (.op (.store cursor opword)) <|
    .seq (.op (.exactBin .add cursor cursor one)) (.op (.exactBin .add idx idx one))

private def body : Code .exact 10 := .seq select advance

/-- Fixed native program generating the literal check opcodes of all graph vertices. -/
def code : Code .exact 10 := .loop (.lt idx limit) body

/-- Initialize all region boundaries and the separate gate opcode source. -/
def initial (L : Layout) (m : ℕ → ℕ) : Data 10 :=
  ⟨![0, L.target, L.inputs, L.firstOutput, L.firstJunction, L.count, L.gateSource, 1, 0, 0], m⟩

private def mode (x : Data 10) : ℕ :=
  if x.regs idx < x.regs firstGate then 5
  else if x.regs idx < x.regs firstOutput then
    x.mem (x.regs gateBase + (x.regs idx - x.regs firstGate))
  else if x.regs idx < x.regs firstJunction then 7 else 6

private def selected (x : Data 10) : Data 10 :=
  if x.regs idx < x.regs firstGate then x.set opword 5
  else if x.regs idx < x.regs firstOutput then
    let source := x.regs gateBase + (x.regs idx - x.regs firstGate)
    ((x.set scratch (x.regs idx - x.regs firstGate)).set scratch source).set opword (x.mem source)
  else if x.regs idx < x.regs firstJunction then x.set opword 7 else x.set opword 6

private def next (x : Data 10) : Data 10 :=
  ((x.write (x.regs cursor) (x.regs opword)).set cursor (x.regs cursor + 1)).set
    idx (x.regs idx + 1)

private def step (x : Data 10) : Data 10 := next (selected x)

private theorem select_exec (w : ℕ) (x : Data 10) (h7 : Fits w 7)
    (hgate : ∀ _ : x.regs idx < x.regs firstOutput,
      Fits w (x.regs gateBase + (x.regs idx - x.regs firstGate))) :
    ExecWithin w select x (selected x) 7 := by
  have h5 := h7.of_le (by decide : 5 ≤ 7)
  have h6 := h7.of_le (by decide : 6 ≤ 7)
  refine WP.execWithin ?_
  wram_exec [select, gateTag, h5, h6, h7]
  all_goals simp [selected, *]

private theorem advance_exec (w : ℕ) (x : Data 10) (h1 : x.regs one = 1)
    (hd : Fits w (x.regs cursor + 1)) (hi : Fits w (x.regs idx + 1)) :
    Exec w advance x (next x) 3 := by
  refine WP.Exact.exec ?_
  wram_exec [advance, h1, hd, hi]
  rfl

private theorem selected_fields (x : Data 10) :
    (selected x).regs idx = x.regs idx ∧
    (selected x).regs cursor = x.regs cursor ∧
    (selected x).regs firstGate = x.regs firstGate ∧
    (selected x).regs firstOutput = x.regs firstOutput ∧
    (selected x).regs firstJunction = x.regs firstJunction ∧
    (selected x).regs limit = x.regs limit ∧
    (selected x).regs gateBase = x.regs gateBase ∧
    (selected x).regs one = x.regs one ∧
    (selected x).regs opword = mode x ∧ (selected x).mem = x.mem := by
  unfold selected mode
  split
  · rename_i h
    wram_simp [h]
  · rename_i h
    split
    · rename_i ho
      wram_simp [h, ho]
    · rename_i ho
      split
      · rename_i hj
        wram_simp [h, ho, hj]
      · rename_i hj
        wram_simp [h, ho, hj]

private theorem body_exec (w : ℕ) (x : Data 10) (h7 : Fits w 7) (h1 : x.regs one = 1)
    (hd : Fits w (x.regs cursor + 1)) (hi : Fits w (x.regs idx + 1))
    (hgate : ∀ _ : x.regs idx < x.regs firstOutput,
      Fits w (x.regs gateBase + (x.regs idx - x.regs firstGate))) :
    ExecWithin w body x (step x) 10 := by
  obtain ⟨hi', hd', _, _, _, _, _, h1', _, _⟩ := selected_fields x
  exact (select_exec w x h7 hgate).seq
    (advance_exec w (selected x) (h1'.trans h1) (hd' ▸ hd) (hi' ▸ hi)).within

private theorem step_fields (x : Data 10) :
    (step x).regs idx = x.regs idx + 1 ∧
    (step x).regs cursor = x.regs cursor + 1 ∧
    (step x).regs firstGate = x.regs firstGate ∧
    (step x).regs firstOutput = x.regs firstOutput ∧
    (step x).regs firstJunction = x.regs firstJunction ∧
    (step x).regs limit = x.regs limit ∧
    (step x).regs gateBase = x.regs gateBase ∧
    (step x).regs one = x.regs one ∧
    (step x).mem = Function.update x.mem (x.regs cursor) (mode x) := by
  obtain ⟨hi, hd, hg, ho, hj, hl, hb, h1, hg', hm⟩ := selected_fields x
  wram_simp [step, next, hi, hd, hg, ho, hj, hl, hb, h1, hg', hm]

private structure At (L : Layout) (m : ℕ → ℕ) (i : ℕ) (x : Data 10) : Prop where
  index_eq : x.regs idx = i
  cursor_eq : x.regs cursor = L.target + i
  gate_eq : x.regs firstGate = L.inputs
  output_eq : x.regs firstOutput = L.firstOutput
  junction_eq : x.regs firstJunction = L.firstJunction
  limit_eq : x.regs limit = L.count
  base_eq : x.regs gateBase = L.gateSource
  one_eq : x.regs one = 1
  rows : ∀ j < i, x.mem (L.target + j) = tag L m j
  frame : ∀ a, ¬ (L.target ≤ a ∧ a < L.target + i) → x.mem a = m a

private theorem at_initial (L : Layout) (m : ℕ → ℕ) : At L m 0 (initial L m) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun j hj => (Nat.not_lt_zero j hj).elim,
    fun _ _ => rfl⟩

private theorem effect (L : Layout) (m : ℕ → ℕ) (i : ℕ) (x : Data 10) (hx : At L m i x)
    (hsource : L.gateSource + L.gates ≤ L.target) : mode x = tag L m i := by
  rw [mode, tag, hx.index_eq, hx.gate_eq, hx.output_eq, hx.junction_eq, hx.base_eq]
  by_cases hi : i < L.inputs
  · simp [hi, Kind.tag]
  · rw [ite_eq_right hi, ite_eq_right hi]
    by_cases ho : i < L.firstOutput
    · rw [ite_eq_left ho, ite_eq_left ho]
      apply hx.frame
      have ht : L.firstOutput = L.inputs + L.gates := rfl
      omega
    · simp [ho, Kind.tag]

private theorem at_next (w : ℕ) (L : Layout) (m : ℕ → ℕ) (i : ℕ) (x : Data 10)
    (hi : i < L.count) (hx : At L m i x) (h7 : Fits w 7)
    (hfit : Fits w (L.target + L.count)) (hsource : L.gateSource + L.gates ≤ L.target) :
    ExecWithin w body x (step x) 10 ∧ At L m (i + 1) (step x) := by
  have hd : Fits w (x.regs cursor + 1) := hfit.of_le (by
    rw [hx.cursor_eq]
    omega)
  have hi' : Fits w (x.regs idx + 1) := hfit.of_le (by
    rw [hx.index_eq]
    omega)
  have hg (h : x.regs idx < x.regs firstOutput) :
      Fits w (x.regs gateBase + (x.regs idx - x.regs firstGate)) := hfit.of_le (by
    rw [hx.base_eq, hx.index_eq, hx.gate_eq]
    rw [hx.index_eq, hx.output_eq] at h
    have he : L.firstOutput = L.inputs + L.gates := rfl
    omega)
  obtain ⟨hI, hD, hG, hO, hJ, hL, hB, h1, hm⟩ := step_fields x
  rw [hx.cursor_eq, effect L m i x hx hsource] at hm
  obtain ⟨newRows, newFrame⟩ := prefix_write_step hx.rows hx.frame hm
  exact ⟨body_exec w x h7 hx.one_eq hd hi' hg,
    ⟨hI.trans (by rw [hx.index_eq]), hD.trans (by rw [hx.cursor_eq, Nat.add_assoc]),
      hG.trans hx.gate_eq, hO.trans hx.output_eq, hJ.trans hx.junction_eq,
      hL.trans hx.limit_eq, hB.trans hx.base_eq, h1.trans hx.one_eq, newRows, newFrame⟩⟩

/-- A fixed native tag writer emits one exact opcode per vertex, with a linear clock and
no change outside the reserved tag tape. -/
theorem code_exec (w : ℕ) (L : Layout) (m : ℕ → ℕ) (h7 : Fits w 7)
    (hfit : Fits w (L.target + L.count)) (hsource : L.gateSource + L.gates ≤ L.target) :
    ∃ result, ExecWithin w code (initial L m) result (12 * L.count + 2) ∧
      (∀ j < L.count, result.mem (L.target + j) = tag L m j) ∧
      ∀ a, ¬ (L.target ≤ a ∧ a < L.target + L.count) → result.mem a = m a := by
  have hstep (x : Data 10) (hx : At L m (x.regs idx) x) (hi : x.regs idx < L.count) :
      ∃ y, ExecWithin w body x y 10 ∧ At L m (x.regs idx + 1) y ∧
        y.regs idx = x.regs idx + 1 := by
    obtain ⟨he, hs⟩ := at_next w L m _ x hi hx h7 hfit hsource
    exact ⟨step x, he, hs, hs.index_eq⟩
  obtain ⟨y, hy, hpost, _⟩ := ExecWithin.loop_count (x := initial L m) (index := idx)
    (limit := limit) (At L m) (fun _ hx => hx.limit_eq) hstep (Nat.zero_le _) (at_initial L m)
  refine ⟨y, hy.mono ?_, hpost.rows, hpost.frame⟩
  change (L.count - 0) * (10 + 2) + 2 ≤ 12 * L.count + 2
  omega

open Circuits Circuits.Boolean
open Cslib.WordRAM.RegisterTrace.Compiler.PairSweep

/-- Canonical graph order places all actual circuit vertices before their fan-out junctions. -/
def circuitLayout {n o : ℕ} (c : Circuit signature n o) (gateSource target : ℕ) : Layout :=
  ⟨gateSource, target, n, c.size, o, (orderedConsumers c).length⟩

/-- The literal check at each vertex of the canonical public circuit graph. -/
def circuitKind {n o : ℕ} (c : Circuit signature n o) (gateSource target : ℕ)
    (i : Fin (circuitLayout c gateSource target).count) : Kind :=
  if hi : i.val < n then .copyOutput
  else if hg : i.val < n + c.size then
    Kind.gate (c.program.lines ⟨i.val - n, by omega⟩).op
  else if i.val < n + c.size + o then .copyBoundary else .junction

/-- The native opcode tape reads actual gate operation words and selects the other
canonical graph kinds without inspecting any input or witness bit. -/
theorem circuit_tag {n o : ℕ} (c : Circuit signature n o) (gateSource target : ℕ)
    (m : ℕ → ℕ)
    (hg : ∀ g : Fin c.size, m (gateSource + g.val) = (Kind.gate (c.program.lines g).op).tag)
    (i : Fin (circuitLayout c gateSource target).count) :
    tag (circuitLayout c gateSource target) m i.val = (circuitKind c gateSource target i).tag := by
  unfold tag circuitKind
  change (if i.val < n then Kind.copyOutput.tag
    else if i.val < n + c.size then m (gateSource + (i.val - n))
    else if i.val < n + c.size + o then Kind.copyBoundary.tag else Kind.junction.tag) = _
  by_cases hi : i.val < n
  · simp only [hi, ite_true, dite_true]
  · simp only [hi, ite_false, dite_false]
    by_cases hgate : i.val < n + c.size
    · simp only [hgate, ite_true, dite_true]
      exact hg ⟨i.val - n, by omega⟩
    · simp only [hgate, ite_false, dite_false]
      split <;> simp_all

/-- The pins are packed according to the same canonical vertex count as the matching. -/
@[expose] def sweepLayout {n o : ℕ} (c : Circuit signature n o)
    (gateSource tagBase wordBase width head : ℕ) : Sweep.Layout :=
  ⟨tagBase, wordBase, width, head, (circuitLayout c gateSource tagBase).count⟩

private abbrev tagBank : Fin 10 ↪ Fin 49 := Fin.castAddEmb 39
private abbrev pinBank : Fin 39 ↪ Fin 49 := Fin.natAddEmb 10

/-- The fixed native pin phase generates its own canonical tag tape before writing the
actual packed checker pins. -/
def circuitCode : Code .exact 49 :=
  .seq (code.rename tagBank) (Sweep.code.rename pinBank)

/-- Set up separate registers for the generated tag tape and physical packed pin loop. -/
def circuitInitial {n o : ℕ} (c : Circuit signature n o)
    (gateSource tagBase wordBase width head : ℕ) (m : ℕ → ℕ) : Data 49 :=
  ⟨Fin.append (initial (circuitLayout c gateSource tagBase) m).regs
    (Sweep.initial (sweepLayout c gateSource tagBase wordBase width head) m).regs, m⟩

private theorem circuitInitial_tag {n o : ℕ} (c : Circuit signature n o)
    (gateSource tagBase wordBase width head : ℕ) (m : ℕ → ℕ) :
    (circuitInitial c gateSource tagBase wordBase width head m).comap tagBank =
      initial (circuitLayout c gateSource tagBase) m := by
  ext j : 2
  · simp [circuitInitial, tagBank, Fin.castAddEmb]
  · rfl

private theorem circuitInitial_pin {n o : ℕ} (c : Circuit signature n o)
    (gateSource tagBase wordBase width head : ℕ) (m : ℕ → ℕ) :
    (circuitInitial c gateSource tagBase wordBase width head m).comap pinBank =
      Sweep.initial (sweepLayout c gateSource tagBase wordBase width head) m := by
  ext j : 2
  · change Fin.append (initial (circuitLayout c gateSource tagBase) m).regs
      (Sweep.initial (sweepLayout c gateSource tagBase wordBase width head) m).regs
      (Fin.natAdd 10 j) = _
    rw [Fin.append_right]
  · rfl

private theorem banks_separated (i : Fin 10) (j : Fin 39) : tagBank i ≠ pinBank j := by
  intro he
  have hv := congrArg Fin.val he
  change i.val = 10 + j.val at hv
  omega

open scoped Nat in
/-- From the literal gate operation words, the same fixed native program writes every
canonical graph pin at its actual physical checker-word position, in linear time. -/
theorem circuitCode_exec (w : ℕ) {n o : ℕ} (c : Circuit signature n o)
    (gateSource tagBase wordBase width head : ℕ) (m : ℕ → ℕ) (hn : 24 ≤ width)
    (hhead : 2 * (head + 1) ≤ width) (hwidth : Fits w width) (hmask : Fits w 255)
    (hgate : ∀ g : Fin c.size, m (gateSource + g.val) = (Kind.gate (c.program.lines g).op).tag)
    (hsep : gateSource + c.size ≤ tagBase)
    (hpin : tagBase + (circuitLayout c gateSource tagBase).count ≤ wordBase)
    (hfit : Fits w (wordBase +
      ((circuitLayout c gateSource tagBase).count ⌈/⌉ (width / 24)) * width)) :
    let L := sweepLayout c gateSource tagBase wordBase width head
    ∃ result, ExecWithin w circuitCode
      (circuitInitial c gateSource tagBase wordBase width head m) result (136 * L.count + 4) ∧
      (∀ a, a < tagBase ∨ tagBase + L.count ≤ a →
        (∀ i : Fin L.count, a < pinAddress wordBase width head i.val 0 ∨
          pinAddress wordBase width head i.val 0 + 9 ≤ a) → result.mem a = m a) ∧
      ∀ i : Fin L.count, Sweep.Pinned L result.mem i (circuitKind c gateSource tagBase i) := by
  let T := circuitLayout c gateSource tagBase
  let L := sweepLayout c gateSource tagBase wordBase width head
  let x := circuitInitial c gateSource tagBase wordBase width head m
  have hb : Fits w (T.target + T.count) := hfit.of_le (by
    change tagBase + T.count ≤ _
    exact hpin.trans (Nat.le_add_right ..))
  have hc : Fits w L.count := hb.of_le (Nat.le_add_left ..)
  obtain ⟨tags, htags, hvalues, htagFrame⟩ := code_exec w T m (hmask.of_le (by decide)) hb hsep
  let y := tags.extend tagBank x
  have h₁ : ExecWithin w (code.rename tagBank) x y (12 * T.count + 2) :=
    ExecWithin.rename tagBank.injective (by
      rw [circuitInitial_tag]
      exact htags)
  have hy : y.comap pinBank = Sweep.initial L tags.mem := by
    ext j : 2
    · change Function.extend tagBank tags.regs x.regs (pinBank j) = _
      rw [Function.extend_apply' _ _ _ (fun ⟨i, he⟩ => banks_separated i j he)]
      exact congrArg (fun a : Data 39 => a.regs j)
        (circuitInitial_pin c gateSource tagBase wordBase width head m)
    · rfl
  obtain ⟨pins, hpins, hwords, hpinFrame⟩ := Sweep.code_exec w L (circuitKind c gateSource tagBase)
    tags.mem hn hhead hwidth hmask hc hfit hpin (fun i =>
      (hvalues i.val i.isLt).trans (circuit_tag c gateSource tagBase m hgate i))
  have h₂ : ExecWithin w (Sweep.code.rename pinBank) y (pins.extend pinBank y)
      (124 * L.count + 2) :=
    ExecWithin.rename pinBank.injective (by rwa [hy])
  refine ⟨pins.extend pinBank y, (h₁.seq h₂).mono ?_, ?_, hwords⟩
  · change (12 * T.count + 2) + (124 * T.count + 2) ≤ 136 * T.count + 4
    omega
  · intro a ha hslots
    change a < tagBase ∨ tagBase + L.count ≤ a at ha
    change pins.mem a = m a
    exact (hpinFrame a hslots).trans (htagFrame a (by
      rintro ⟨hlo, hhi⟩
      change tagBase ≤ a at hlo
      change a < tagBase + L.count at hhi
      rcases ha with h | h <;> omega))

end Cslib.WordRAM.RegisterTrace.Jobs.CheckerPins.TagTape
