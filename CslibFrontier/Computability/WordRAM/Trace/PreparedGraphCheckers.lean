/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.PreparedProcessorFrames
public import CslibFrontier.Computability.WordRAM.Trace.GraphPinTags
import all CslibFrontier.Computability.WordRAM.Trace.PreparedProcessorFrames
import all CslibFrontier.Computability.WordRAM.Trace.NativeLiteralHeader
import all CslibFrontier.Computability.WordRAM.Trace.ProcessorPinBaseline
import all CslibFrontier.Computability.WordRAM.Trace.GraphPinTags
import all CslibFrontier.Computability.WordRAM.Trace.PackedPinRecord

/-!
# Native checker baselines and live truth tables in one physical rectangle

The native frame builder first writes the signed description and false
padding. The canonical graph pin pass then writes every live record in place.
The exact record addresses delimit which cells change from the initialized
framing and which retain their header, padding or incidence baseline.
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Jobs.CheckerPins.Prepared

open Circuits Circuits.Boolean PinBaseline
open Turing.MultiTapeTM Turing.MultiTapeTM.Universal
open scoped Nat

/-- Consecutive work regions for the signed prefix, the graph opcodes and packed pin words. -/
structure Layout where
  /-- Scratch base for the native literal signed description. -/
  headerSource : ℕ
  /-- Original De Morgan gate operation words. -/
  gateSource : ℕ
  /-- Reserved canonical vertex opcode tape. -/
  tagBase : ℕ
  /-- Beginning of the checker word rectangle. -/
  wordBase : ℕ
  /-- Size of a checker word. -/
  width : ℕ

variable {n o : ℕ} (c : Circuit signature n o)

/-- Number of live checker records of the canonical graph. -/
def vertices (L : Layout) : ℕ := (TagTape.circuitLayout c L.gateSource L.tagBase).count

/-- Number of physical checker words reserved for all live records. -/
def words (L : Layout) : ℕ := vertices c L ⌈/⌉ (L.width / 24)

private abbrev framesBank : Fin 16 ↪ Fin 65 := Fin.castAddEmb 49
private abbrev pinBank : Fin 49 ↪ Fin 65 := Fin.natAddEmb 16

/-- The fixed checker program writes its header and padding and then all actual graph pins. -/
def code (program : Desc) : Code .exact 65 :=
  .seq ((prepareCheckerFrames program).rename framesBank) (TagTape.circuitCode.rename pinBank)

/-- Allocate disjoint caller register banks for the native preparation and graph pin loops. -/
def initial (program : Desc) (L : Layout) (m : ℕ → ℕ) : Data 65 :=
  let head := (delimit (eDesc program)).length
  ⟨Fin.append
    (prepareCheckerInitial program L.width (words c L) L.headerSource L.wordBase m).regs
    (TagTape.circuitInitial c L.gateSource L.tagBase L.wordBase L.width head m).regs, m⟩

private theorem initial_frame (program : Desc) (L : Layout) (m : ℕ → ℕ) :
    (initial c program L m).comap framesBank =
      prepareCheckerInitial program L.width (words c L) L.headerSource L.wordBase m := by
  ext i : 2
  · simp [initial, Fin.castAddEmb]
  · rfl

private theorem initial_pin (program : Desc) (L : Layout) (m : ℕ → ℕ) :
    (initial c program L m).comap pinBank =
      TagTape.circuitInitial c L.gateSource L.tagBase L.wordBase L.width
        (delimit (eDesc program)).length m := by
  ext i : 2
  · exact Fin.append_right _ _ _
  · rfl

private theorem disjoint (i : Fin 16) (j : Fin 49) : framesBank i ≠ pinBank j := by
  intro he
  have hv := congrArg Fin.val he
  change i.val = 16 + j.val at hv
  omega

/-- Header and padding and all live truth-table bits physically coexist after one fixed
program. Every slot outside the live and truth-table fields keeps its framing value. -/
theorem code_exec (w : ℕ) (program : Desc) (L : Layout) (m : ℕ → ℕ)
    (hn : 24 ≤ L.width) (hwidth : Fits w L.width) (hmask : Fits w 255)
    (hhead : 2 * ((delimit (eDesc program)).length + 1) ≤ L.width)
    (hp : L.headerSource + (delimit (eDesc program)).length ≤ L.gateSource)
    (hg : L.gateSource + c.size ≤ L.tagBase)
    (ht : L.tagBase + vertices c L ≤ L.wordBase)
    (hfit : Fits w (L.wordBase + words c L * L.width))
    (hgate : ∀ g : Fin c.size,
      m (L.gateSource + g.val) = (Kind.gate (c.program.lines g).op).tag) :
    let head := (delimit (eDesc program)).length
    let S := TagTape.sweepLayout c L.gateSource L.tagBase L.wordBase L.width head
    ∃ result, ExecWithin w (code program) (initial c program L m) result
      (3 * head + 1 + (13 * (words c L * L.width) + 2) + (136 * vertices c L + 4)) ∧
      (∀ i : Fin S.count,
        Sweep.Pinned S result.mem i (TagTape.circuitKind c L.gateSource L.tagBase i)) ∧
      (∀ (p : Fin (words c L)) (j : Fin L.width),
        let addr := L.wordBase + p.val * L.width + j.val
        (∀ i : Fin S.count, addr < pinAddress L.wordBase L.width head i.val 0 ∨
          pinAddress L.wordBase L.width head i.val 0 + 9 ≤ addr) →
        result.mem addr = ((vertexWord program L.width [])[j.val]?.getD false).toNat) ∧
      ∀ a, (a < L.headerSource ∨ L.headerSource + head ≤ a) →
        a < L.tagBase → result.mem a = m a := by
  let head := (delimit (eDesc program)).length
  let V := vertices c L
  let S := TagTape.sweepLayout c L.gateSource L.tagBase L.wordBase L.width head
  let x := initial c program L m
  have hpos : 0 < L.width := by omega
  have hhb : L.headerSource + head ≤ L.wordBase := by omega
  obtain ⟨frame, hframe, hwords, hkeep⟩ := prepareCheckerFrames_exec w program L.width
    (words c L) L.headerSource L.wordBase m hpos (hmask.of_le (by decide)) hhb hfit
  let middle := frame.extend framesBank x
  have h₁ : ExecWithin w ((prepareCheckerFrames program).rename framesBank) x middle
      (3 * head + 1 + (13 * (words c L * L.width) + 2)) :=
    ExecWithin.rename framesBank.injective (by rw [initial_frame]; exact hframe)
  have hm : middle.comap pinBank = TagTape.circuitInitial c
      L.gateSource L.tagBase L.wordBase L.width head frame.mem := by
    ext i : 2
    · change Function.extend framesBank frame.regs x.regs (pinBank i) = _
      rw [Function.extend_apply' _ _ _ (fun ⟨j, he⟩ => disjoint j i he)]
      exact congrArg (fun y : Data 49 => y.regs i) (initial_pin c program L m)
    · rfl
  have hactual (i : Fin c.size) :
      frame.mem (L.gateSource + i.val) = (Kind.gate (c.program.lines i).op).tag := by
    have hi := i.isLt
    exact (hkeep _ (.inr (hp.trans (Nat.le_add_right ..))) (.inl (by omega))).trans (hgate i)
  obtain ⟨out, hout, hframe', hpins⟩ := TagTape.circuitCode_exec w c L.gateSource L.tagBase
    L.wordBase L.width head frame.mem hn hhead hwidth hmask hactual hg ht hfit
  have h₂ : ExecWithin w (TagTape.circuitCode.rename pinBank) middle (out.extend pinBank middle)
      (136 * V + 4) :=
    ExecWithin.rename pinBank.injective (by rwa [hm])
  refine ⟨out.extend pinBank middle, h₁.seq h₂, hpins, ?_, ?_⟩
  · intro p j
    dsimp only
    intro hkeepSlots
    let a := L.wordBase + p.val * L.width + j.val
    have ha : L.tagBase + V ≤ a := ht.trans (by dsimp only [a]; omega)
    exact (hframe' a (.inr ha) hkeepSlots).trans (hwords p j)
  · intro a ha ht'
    have hb : a < L.wordBase := by omega
    have hs (v : Fin S.count) : a < pinAddress L.wordBase L.width head v.val 0 := by
      dsimp only [pinAddress]
      omega
    exact (hframe' a (.inl ht') (fun i => .inl (hs i))).trans
      (hkeep a ha (.inl hb))

end Cslib.WordRAM.RegisterTrace.Jobs.CheckerPins.Prepared
