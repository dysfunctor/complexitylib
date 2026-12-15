/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.NativeUnaryHeader
import all CslibFrontier.Computability.WordRAM.Trace.NativeUnaryHeader
import all CslibFrontier.Computability.WordRAM.Trace.ProcessorFrames
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-!
# Native generation of the fixed signed processor description

Literal store instructions write the signed header. The fixed private prefix
program then appends its three native size fields, generating the complete
prefix in place with an exact clock and memory frame.
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Jobs.PinBaseline

open Turing.MultiTapeTM Turing.MultiTapeTM.Universal

private abbrev cursor : Fin 3 := 0
private abbrev one : Fin 3 := 1
private abbrev scratch : Fin 3 := 2

private def writeCell (b : Bool) : Code .exact 3 :=
  .seq (.op (.const scratch b.toNat)) <|
    .seq (.op (.store cursor scratch)) (.op (.exactBin .add cursor cursor one))

/-- A fixed list of literal bits is written by fixed native instructions. -/
def literalCode : List Bool → Code .exact 3
  | [] => .op (.copy cursor cursor)
  | b :: rest => .seq (writeCell b) (literalCode rest)

/-- Set the address at which the fixed literal description begins. -/
def literalInitial (src : ℕ) (m : ℕ → ℕ) : Data 3 := ⟨![src, 1, 0], m⟩

private def written (x : Data 3) (src : ℕ) (b : Bool) : Data 3 :=
  (((x.set scratch b.toNat).write src b.toNat).set cursor (src + 1))

private theorem writeCell_exec (w : ℕ) (x : Data 3) (src : ℕ) (b : Bool)
    (ha : x.regs cursor = src) (ho : x.regs one = 1)
    (h2 : Fits w 2) (hf : Fits w (src + 1)) :
    Exec w (writeCell b) x (written x src b) 3 := by
  have hb : Fits w b.toNat := h2.of_le (by cases b <;> decide)
  refine WP.Exact.exec ?_
  wram_exec [writeCell, ha, ho, hb, hf]
  rfl

private theorem literalCode_exec' (w : ℕ) (bits : List Bool) (src : ℕ) (x : Data 3)
    (ha : x.regs cursor = src) (ho : x.regs one = 1)
    (h2 : Fits w 2) (hf : Fits w (src + bits.length)) :
    ∃ y, ExecWithin w (literalCode bits) x y (3 * bits.length + 1) ∧
      PrefixImage bits src y.mem ∧
      ∀ a, a < src ∨ src + bits.length ≤ a → y.mem a = x.mem a := by
  induction bits generalizing src x with
  | nil =>
    exact ⟨x, Exec.copy_self.within, (fun i => Fin.elim0 i), fun _ _ => rfl⟩
  | cons b tail ih =>
    let a := written x src b
    have ha' : a.regs cursor = src + 1 := Data.set_regs_self ..
    have ho' : a.regs one = 1 := by
      wram_simp [a, written, ho]
    have hf' : Fits w (src + 1 + tail.length) := by
      simpa only [List.length_cons, Nat.add_assoc, Nat.add_comm 1 tail.length] using hf
    have hwrite := writeCell_exec w x src b ha ho h2 (hf'.of_le (Nat.le_add_right ..))
    obtain ⟨y, hy, himage, hframe⟩ := ih (src + 1) a ha' ho' hf'
    refine ⟨y, (hwrite.within.seq hy).mono (by simp; omega), ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · have he : y.mem src = a.mem src := hframe src (.inl (by omega))
        exact he.trans (Function.update_self ..)
      · have h := himage j
        simpa only [Fin.val_succ, List.getElem_cons_succ, Nat.add_assoc,
          Nat.add_comm 1 j.val] using h
    · intro q hq
      have h := hframe q (by
        rcases hq with h | h
        · exact .inl (by omega)
        · right
          simp only [List.length_cons] at h
          omega)
      change y.mem q = _
      rw [h]
      change Function.update x.mem src b.toNat q = x.mem q
      rw [Function.update_of_ne (by
        rcases hq with h | h
        · omega
        · have h' : src + tail.length + 1 ≤ q := by simpa [Nat.add_assoc] using h
          omega)]

/-- The literal generator writes the exact signed description and leaves every other cell
available for the native parameter and rectangle writers. -/
theorem literalCode_exec (w : ℕ) (bits : List Bool) (src : ℕ) (m : ℕ → ℕ)
    (h2 : Fits w 2) (hf : Fits w (src + bits.length)) :
    ∃ y, ExecWithin w (literalCode bits) (literalInitial src m) y (3 * bits.length + 1) ∧
      PrefixImage bits src y.mem ∧
      ∀ a, a < src ∨ src + bits.length ≤ a → y.mem a = m a :=
  literalCode_exec' w bits src (literalInitial src m) rfl rfl h2 hf

private abbrev literalBank : Fin 3 ↪ Fin 27 := Fin.castAddEmb 24
private abbrev unaryBank : Fin 24 ↪ Fin 27 := Fin.natAddEmb 3

/-- Prepare the entire private processor prefix with one fixed program for the selected
signed private machine. The signed words are literal code and the numeric fields are native. -/
def privatePrefixCode (program : Desc) : Code .exact 27 :=
  .seq ((literalCode (delimit (eDesc program))).rename literalBank)
    (ProcessorUnary.suffixCode.rename unaryBank)

/-- The fixed description and the three variable fields use disjoint register banks. -/
def privatePrefixInitial (program : Desc) (n src : ℕ) (m : ℕ → ℕ) : Data 27 :=
  ⟨Fin.append (literalInitial src m).regs
    (ProcessorUnary.suffixInitial program n src m).regs, m⟩

private theorem literal_view (program : Desc) (n src : ℕ) (m : ℕ → ℕ) :
    (privatePrefixInitial program n src m).comap literalBank = literalInitial src m := by
  ext i : 2
  · simp [privatePrefixInitial, Fin.castAddEmb]
  · rfl

private theorem unary_view (program : Desc) (n src : ℕ) (m : ℕ → ℕ) :
    (privatePrefixInitial program n src m).comap unaryBank =
      ProcessorUnary.suffixInitial program n src m := by
  ext i : 2
  · exact Fin.append_right _ _ _
  · rfl

private theorem headers_disjoint (i : Fin 3) (j : Fin 24) : literalBank i ≠ unaryBank j := by
  intro he
  have hv := congrArg Fin.val he
  change i.val = 3 + j.val at hv
  omega

/-- The complete prefix is generated from the fixed signed program and the size parameters,
with no literal prefix memory image required. Only that prefix is written. -/
theorem privatePrefixCode_exec (w : ℕ) (program : Desc) (n src : ℕ) (m : ℕ → ℕ)
    (h2 : Fits w 2) (hfit : Fits w (src + (processorSlotPrefix program n).length)) :
    ∃ result, ExecWithin w (privatePrefixCode program) (privatePrefixInitial program n src m)
      result (3 * (delimit (eDesc program)).length + 1 +
        (20 * (headerWidth n + n.sqrt + n / 8) + 30)) ∧
      PrefixImage (processorSlotPrefix program n) src result.mem ∧
      ∀ a, a < src ∨ src + (processorSlotPrefix program n).length ≤ a → result.mem a = m a := by
  let hd := delimit (eDesc program)
  let x := privatePrefixInitial program n src m
  have hlen : hd.length ≤ (processorSlotPrefix program n).length := by
    rw [processorSlotPrefix_length]
    dsimp only [hd]
    omega
  obtain ⟨d, hrun, hdesc, hframe⟩ := literalCode_exec w hd src m h2
    (hfit.of_le (Nat.add_le_add_left hlen _))
  let y := d.extend literalBank x
  have h₁ : ExecWithin w ((literalCode hd).rename literalBank) x y (3 * hd.length + 1) :=
    ExecWithin.rename literalBank.injective (by rwa [literal_view])
  have hy : y.comap unaryBank = ProcessorUnary.suffixInitial program n src d.mem := by
    ext i : 2
    · change Function.extend literalBank d.regs x.regs (unaryBank i) = _
      rw [Function.extend_apply' _ _ _ (fun ⟨j, he⟩ => headers_disjoint j i he)]
      exact congrArg (fun a : Data 24 => a.regs i) (unary_view program n src m)
    · rfl
  obtain ⟨res, hres, hpref, hframe'⟩ :=
    ProcessorUnary.suffixCode_exec w program n src d.mem hdesc hfit
  have h₂ : ExecWithin w (ProcessorUnary.suffixCode.rename unaryBank) y
      (res.extend unaryBank y) (20 * (headerWidth n + n.sqrt + n / 8) + 30) :=
    ExecWithin.rename unaryBank.injective (by rwa [hy])
  refine ⟨res.extend unaryBank y, h₁.seq h₂, hpref, ?_⟩
  intro a ha
  change res.mem a = m a
  exact (hframe' a (ha.imp_left (fun hs => hs.trans_le (Nat.le_add_right ..)))).trans
    (hframe a (ha.imp_right (fun hs => (Nat.add_le_add_left hlen _).trans hs)))

end Cslib.WordRAM.RegisterTrace.Jobs.PinBaseline
