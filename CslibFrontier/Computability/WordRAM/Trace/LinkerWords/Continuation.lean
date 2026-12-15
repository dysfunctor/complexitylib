/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.LinkerWords
public import CslibFrontier.Computability.WordRAM.Randomized.SampleBits
import CslibFrontier.Computability.WordRAM.RegisterFrame
import CslibFrontier.Foundations.Data.List.Blocks
import CslibFrontier.Probability.PMF.Map

/-!
# Complete public paths over linker assignments

The linker stage and a subsequent computation reserve separate register banks. Their native
binary depths add. A full public path selects a link assignment and the suffix's subsequent
choices with the same multiplicity as the corresponding pair of finite witnesses.
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.LinkerWords

open Cslib.Probability BinaryChoice

/-- One linker stage followed by a fixed verifier or counting suffix. -/
def linked {r : ℕ} (tail : Code .exact r) : Code .exact (r + 10) :=
  .seq (code.rename (Fin.natAdd r)) (tail.rename (Fin.castAdd 10))

/-- The suffix's own register bank is supplied before guessing any link assignments. -/
@[expose] def linkedInput {r : ℕ} (src links base n : ℕ) (x : Data r) : Data (r + 10) :=
  ⟨fun i => Fin.addCases x.regs (initial src links base n x.mem).regs i, x.mem⟩

/-- Location of the suffix's result in the combined register bank. -/
abbrev linkedOut {r : ℕ} (out : Fin r) : Fin (r + 10) := Fin.castAdd 10 out

/-- The linker stage adds a constant number of instructions to the caller's code. -/
theorem linked_size {r : ℕ} (tail : Code .exact r) :
    (linked tail).size = 21 + tail.size := by
  simp only [linked, Code.seq, Program.Code.size, Code.size_rename, code_size]

/-- Native linker setup preserves word-boundedness of both register banks. -/
theorem linkedInput_bounded {r p n links w : ℕ} (src base : ℕ) (x : Data r)
    (hsep : src + 4 * links ≤ base) (hfit : Fits w (base + p * n))
    (hn : Fits w n) (h₁ : Fits w 1) (hx : x.Bounded w) :
    (linkedInput src links base n x).Bounded w := by
  refine ⟨fun i => ?_, hx.2⟩
  refine Fin.addCases (motive := fun j => Fits w ((linkedInput src links base n x).regs j)) ?_ ?_ i
  · intro j
    simpa only [linkedInput, Fin.addCases_left] using hx.1 j
  · intro j
    simpa only [linkedInput, Fin.addCases_right] using initial_fits src base x.mem hsep hfit hn h₁ j

/-- A suffix only needs the memory law of the linker, a way to recover its bits,
and agreement on the cells protected by the suffix. -/
theorem linked_exec_of_install {n links r : ℕ} {P₀ : Data 10 → Prop}
    (tail : Code .exact r) (out : Fin r) (w src base T R depth : ℕ) (x : Data r)
    (ν : BitString links → PMF Bool) (protect : ℕ → Prop)
    (frame : BitString links → ℕ → ℕ) (hinj : Function.Injective frame)
    (hprefix : ExecRandLaw w code (initial src links base n x.mem) P₀ (ticks links) links
      (·.mem) ((PMF.uniformOfFintype (BitString links)).map frame) ∧
      AtDepth links (codeComp w code (initial src links base n x.mem)))
    (hprotect : ∀ a j, protect j → frame a j = x.mem j)
    (htail : ∀ bits : BitString links,
      let a : Data r := ⟨x.regs, frame bits⟩
      ExecRandLaw w tail a
        (fun y => y.regs out ≤ 1 ∧ ∀ j, protect j → y.mem j = a.mem j)
        T R (fun y => decide (y.regs out = 1)) (ν bits) ∧
      AtDepth depth (codeComp w tail a)) :
    ExecRandLaw w (linked tail) (linkedInput src links base n x)
      (fun y => y.regs (linkedOut out) ≤ 1 ∧ ∀ j, protect j → y.mem j = x.mem j)
      (ticks links + T) (links + R) (fun y => decide (y.regs (linkedOut out) = 1))
      ((PMF.uniformOfFintype (BitString links)).bind ν) ∧
    AtDepth (links + depth) (codeComp w (linked tail) (linkedInput src links base n x)) := by
  let low : Fin r → Fin (r + 10) := Fin.castAdd 10
  let recover := Function.invFun frame
  obtain ⟨hp, hdepth⟩ := hprefix.1.rename_high_mem hprefix.2 hinj x.regs
  let Q (y : Data (r + 10)) := y.regs (linkedOut out) ≤ 1 ∧ ∀ j, protect j → y.mem j = x.mem j
  let obs (y : Data (r + 10)) := decide (y.regs (linkedOut out) = 1)
  have hrest (y : Data (r + 10))
      (hy : y.comap low = ⟨x.regs, frame (recover y.mem)⟩) :
      ExecRandLaw w (tail.rename low) y Q T R obs (ν (recover y.mem)) ∧
        AtDepth depth (codeComp w (tail.rename low) y) := by
    obtain ⟨ha, had⟩ := htail (recover y.mem)
    rw [← hy] at ha had
    have hh := ha.rename (x' := y) (Fin.castAdd_injective r 10)
    have hframed : ExecRandLaw w (tail.rename low) y Q T R obs (ν (recover y.mem)) := by
      refine hh.mono ?_ le_rfl le_rfl
      intro z hz
      obtain ⟨v, hv, rfl⟩ := hz
      refine ⟨?_, fun j hj => ?_⟩
      · exact (Data.extend_regs_of_eq (Fin.castAdd_injective r 10) v y out _ rfl).trans_le hv.1
      · exact (hv.2 j hj).trans (by rw [hy]; exact hprotect _ j hj)
    exact ⟨hframed, ha.atDepth_rename (Fin.castAdd_injective r 10) had⟩
  exact ⟨hp.seq (κ := ν) (fun y hy => (hrest y hy).1), hp.atDepth_seq hdepth hrest⟩

/-- Both stages complete on every raw assignment. The resulting law averages the suffix laws
uniformly over the actual linked words, with no additional choices in memory setup. -/
theorem linked_exec {p n links r : ℕ} (D : Diagram p n links)
    (tail : Code .exact r) (out : Fin r) (w src base T R depth : ℕ) (x : Data r)
    (ν : BitString links → PMF Bool) (protect : ℕ → Prop)
    (hsep : src + 4 * links ≤ base) (hfit : Fits w (base + p * n))
    (htape : EndpointTape D src x.mem)
    (hprotect : ∀ j, protect j → j ∉ Set.range (address base ∘ D.endpoint))
    (htail : ∀ bits : BitString links,
      let a : Data r := ⟨x.regs, install D base x.mem bits⟩
      ExecRandLaw w tail a
        (fun y => y.regs out ≤ 1 ∧ ∀ j, protect j → y.mem j = a.mem j)
        T R (fun y => decide (y.regs out = 1)) (ν bits) ∧
      AtDepth depth (codeComp w tail a)) :
    ExecRandLaw w (linked tail) (linkedInput src links base n x)
      (fun y => y.regs (linkedOut out) ≤ 1 ∧ ∀ j, protect j → y.mem j = x.mem j)
      (ticks links + T) (links + R) (fun y => decide (y.regs (linkedOut out) = 1))
      ((PMF.uniformOfFintype (BitString links)).bind ν) ∧
    AtDepth (links + depth) (codeComp w (linked tail) (linkedInput src links base n x)) :=
  linked_exec_of_install tail out w src base T R depth x ν protect
    (install D base x.mem) (install_injective D base x.mem)
    (exec D w src base x.mem hsep hfit htape)
    (fun bits j hj => install_unlinked D base x.mem bits (hprotect j hj)) htail

private theorem sum_map_eq_count {α β : Type*} [DecidableEq α]
    (xs : List β) (f : β → α) (a : α) :
    (xs.map (fun y => if f y = a then 1 else 0)).sum = (xs.map f).count a := by
  rw [List.count_eq_countP, List.countP_map, List.countP_eq_length_filter,
    List.length_filter_eq_sum]
  simp only [Function.comp_apply, beq_iff_eq]

/-- Read the memory of a completed path, using a fallback on incomplete paths. -/
@[expose] def finalMemory {r : ℕ} (mem : ℕ → ℕ) : RandCfg r → (ℕ → ℕ)
  | .halted _ y => y.mem
  | _ => mem

open Classical in
/-- A given linker assignment occurs on exactly one completed native public-slot path. -/
theorem completed_assignment_count {p n links : ℕ} (D : Diagram p n links)
    (w src base clock : ℕ) (mem : ℕ → ℕ) (bits : BitString links)
    (hsep : src + 4 * links ≤ base) (hfit : Fits w (base + p * n))
    (hn : Fits w n) (h₁ : Fits w 1) (hmem : ∀ j, Fits w (mem j))
    (htape : EndpointTape D src mem) (ht : ticks links + 1 ≤ clock) :
    (∑ slots : Fin clock → BinaryChoice.Slot w,
      (replay w (code.program 5) clock slots (.running ⟨0, initial src links base n mem⟩)).elim 0
        fun c => if finalMemory mem c = install D base mem bits then 1 else 0) = 1 := by
  obtain ⟨hlaw, hd⟩ := exec D w src base mem hsep hfit htape
  have hh := hlaw.program_count hd 5 ht (finalMemory mem) (by intro y _; rfl)
    (install D base mem bits)
  rw [PMF.map_apply_of_injective _ (install_injective D base mem), PMF.uniformOfFintype_apply,
    BitString.card, Nat.cast_pow, Nat.cast_ofNat, ENNReal.inv_mul_cancel (by simp) (by simp)] at hh
  have hb : RandCfg.Bounded w (.running ⟨0, initial src links base n mem⟩) :=
    ⟨initial_fits src base mem hsep hfit hn h₁, hmem⟩
  rw [sum_replay _ _ _ _ hb, sum_map_eq_count]
  exact_mod_cast hh

/-- When the linker installs each bit assignment into a distinct memory state and the
suffix samples a uniform witness, the completed paths with a given verdict count exactly
the assignment and witness pairs producing that verdict. -/
theorem count_of_install {α : Type} [Fintype α] [Nonempty α] {n links r : ℕ}
    {P₀ : Data 10 → Prop} (tail : Code .exact r) (out : Fin r) (w src base T R depth clock : ℕ)
    (x : Data r) (accept : BitString links → α → Bool) (hcard : Fintype.card α = 2 ^ depth)
    (frame : BitString links → ℕ → ℕ) (hinj : Function.Injective frame)
    (hprefix : ExecRandLaw w code (initial src links base n x.mem) P₀ (ticks links) links
      (·.mem) ((PMF.uniformOfFintype (BitString links)).map frame) ∧
      AtDepth links (codeComp w code (initial src links base n x.mem)))
    (hb : RandCfg.Bounded w (.running ⟨0, linkedInput src links base n x⟩))
    (hclock : ticks links + T + 1 ≤ clock)
    (htail : ∀ bits : BitString links,
      let a : Data r := ⟨x.regs, frame bits⟩
      ExecRandLaw w tail a (fun y => y.regs out ≤ 1) T R (fun y => decide (y.regs out = 1))
        ((PMF.uniformOfFintype α).map (accept bits)) ∧ AtDepth depth (codeComp w tail a))
    (wanted : Bool) :
    (∑ slots : Fin clock → BinaryChoice.Slot w,
      (replay w ((linked tail).program (linkedOut out)) clock slots
        (.running ⟨0, linkedInput src links base n x⟩)).elim 0
        fun c => if c.accepts = wanted then 1 else 0) =
      Nat.card {ab : BitString links × α // accept ab.1 ab.2 = wanted} := by
  obtain ⟨hlaw, hd⟩ := linked_exec_of_install tail out w src base T R depth x
    (fun bits => (PMF.uniformOfFintype α).map (accept bits)) (fun _ => False)
    frame hinj hprefix (fun _ _ h => h.elim) (fun bits =>
      ⟨(htail bits).1.mono (fun _ h => ⟨h, fun _ h => h.elim⟩) le_rfl le_rfl, (htail bits).2⟩)
  have hLaw : (PMF.uniformOfFintype (BitString links)).bind
        (fun bits => (PMF.uniformOfFintype α).map (accept bits)) =
      (PMF.uniformOfFintype (BitString links × α)).map (fun ab => accept ab.1 ab.2) := by
    rw [← PMF.uniformOfFintype_prod, PMF.map_bind]
    simp [PMF.map_comp, Function.comp_def]
  have hh := (hlaw.congr_law hLaw).program_count hd (linkedOut out) hclock RandCfg.accepts
    (by intro y _; rfl) wanted
  have hsize : Fintype.card (BitString links × α) = 2 ^ (links + depth) := by
    rw [Fintype.card_prod, BitString.card, hcard, pow_add]
  rw [PMF.uniformOfFintype_map_apply, hsize, Nat.cast_pow, Nat.cast_ofNat,
    ENNReal.div_mul_cancel (by simp) (by simp)] at hh
  rw [sum_replay _ _ _ _ hb, sum_map_eq_count]
  exact_mod_cast hh

/-- A uniform finite suffix choice of power-of-two size gives one completed public path per
pair of a linker assignment and a suffix choice, with either Boolean verdict. -/
theorem linked_completed_count {α : Type} [Fintype α] [Nonempty α] {p n links r : ℕ}
    (D : Diagram p n links) (tail : Code .exact r) (out : Fin r) (w src base T R depth clock : ℕ)
    (x : Data r) (accept : BitString links → α → Bool) (hcard : Fintype.card α = 2 ^ depth)
    (hsep : src + 4 * links ≤ base) (hfit : Fits w (base + p * n)) (hn : Fits w n)
    (h₁ : Fits w 1) (hx : x.Bounded w) (htape : EndpointTape D src x.mem)
    (hclock : ticks links + T + 1 ≤ clock)
    (htail : ∀ bits : BitString links,
      let a : Data r := ⟨x.regs, install D base x.mem bits⟩
      ExecRandLaw w tail a (fun y => y.regs out ≤ 1) T R (fun y => decide (y.regs out = 1))
        ((PMF.uniformOfFintype α).map (accept bits)) ∧ AtDepth depth (codeComp w tail a))
    (wanted : Bool) :
    (∑ slots : Fin clock → BinaryChoice.Slot w,
      (replay w ((linked tail).program (linkedOut out)) clock slots
        (.running ⟨0, linkedInput src links base n x⟩)).elim 0
        fun c => if c.accepts = wanted then 1 else 0) =
      Nat.card {ab : BitString links × α // accept ab.1 ab.2 = wanted} :=
  count_of_install tail out w src base T R depth clock x accept hcard
    (install D base x.mem) (install_injective D base x.mem)
    (exec D w src base x.mem hsep hfit htape)
    (linkedInput_bounded src base x hsep hfit hn h₁ hx) hclock htail wanted

end Cslib.WordRAM.RegisterTrace.Compiler.LinkerWords

end
