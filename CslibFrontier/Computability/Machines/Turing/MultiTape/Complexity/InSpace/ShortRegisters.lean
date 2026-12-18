/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.StoredLoop
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpaceLib
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Composition.Recompute
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Unary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Words
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Tactic.EncLen

/-!
# Calling a logarithmic-space function from short registers

On registers of logarithmic length, space that is linear in the registers and logarithmic in the
input is logarithmic. So a function in logarithmic space can be called, for short registers that
pass a test, at an argument that is computed from the registers and contains the input.

## Main results

* `Turing.MultiTapeTM.ComputableInSpaceWithOutput.restrict_short`: logarithmic space on short
  registers.
* `Turing.MultiTapeTM.ComputableInSpaceWithOutput.guard_short`: a guarded call.
-/

public section

namespace Turing.MultiTapeTM.ComputableInSpaceWithOutput

variable {α ρ σ β Q : Type} {encA : α ↪ List Bool} {encR : ρ ↪ List Bool}
  {encS : σ ↪ List Bool} {encB : β ↪ List Bool} {encQ : Q ↪ List Bool}

private theorem log2_le_pair (p : ρ × α) :
    Nat.log2 (encA p.2).length ≤ Nat.log2 (encProd encR encA p).length := by
  simpa only [Nat.log2_eq_log_two] using Nat.log_mono_right (by enc_len)

private theorem log2_le_pair' (p : ρ × α) :
    Nat.log2 (encR p.1).length ≤ Nat.log2 (encProd encR encA p).length := by
  simpa only [Nat.log2_eq_log_two] using Nat.log_mono_right (by enc_len)

/-- A function within space linear in the registers and logarithmic in the input is computable in
logarithmic space on the short registers. -/
theorem restrict_short {f : ρ × α → β} {m : α → ℕ}
    (hf : ComputableInSpaceWithOutput f (encProd encR encA) encB
      fun p => (encR p.1).length + Nat.log2 (encA p.2).length)
    (hm : m ≼ fun a => Nat.log2 (encA a).length) (q : ρ × α → Prop)
    (hq : ∀ p, q p → (encR p.1).length ≤ m p.2) :
    ComputableInLogSpace (f ∘ Subtype.val)
      ((Function.Embedding.subtype q).trans (encProd encR encA)) encB := by
  obtain ⟨t, c, ⟨k, S, hS, tm, htm⟩, -⟩ := hf
  obtain ⟨d, hd⟩ := hm
  have h : ComputableInTimeAndSpace (f ∘ Subtype.val)
      ((Function.Embedding.subtype q).trans (encProd encR encA)) encB (t ∘ Subtype.val)
      fun x => c * ((encR x.val.1).length + Nat.log2 (encA x.val.2).length + 1) :=
    ⟨k, S, hS, tm, fun x => htm x.val⟩
  refine ⟨t ∘ Subtype.val, c * (d + 1), h.mono (fun _ => le_rfl) fun x => ?_⟩
  have h₁ := hq x.val x.property
  have h₂ := hd x.val.2
  have h₃ := log2_le_pair (encA := encA) (encR := encR) x.val
  change _ ≤ c * (d + 1) * (Nat.log2 (encProd encR encA x.val).length + 1)
  rw [Nat.mul_assoc]
  refine Nat.mul_le_mul_left c ?_
  dsimp only at h₂
  nlinarith

/-- Whether the registers are short is decided in logarithmic space. -/
private theorem short_inLogSpace {m : α → ℕ}
    (hm : ComputableInSpaceWithOutput m encA encNat fun a => Nat.log2 (encA a).length) :
    ComputableInLogSpace (fun p : ρ × α => decide ((encR p.1).length ≤ m p.2))
      (encProd encR encA) encBool := by
  have hlen : ComputableInLogSpace (fun p : ρ × α => (encR p.1).length) (encProd encR encA)
      encNat :=
    computableInLogSpace_bitsLength.comp' ((ComputableInLogSpace.of_eq (encIn := encR)
      (encMid := encBits) (f := fun r : ρ => encR r) fun _ => rfl).comp' (.fst encR encA))
  obtain ⟨t, c, hmt, hmlen⟩ := hm
  have hm' : ComputableInLogSpace (fun p : ρ × α => m p.2) (encProd encR encA) encNat :=
    ComputableInLogSpace.comp' ⟨t, c, hmt⟩ (.snd encR encA)
  have hle :
    ComputableInSpaceWithOutput (fun q : ℕ × ℕ => decide (q.1 ≤ q.2)) (encProd encNat encNat)
      encBool fun q => (encProd encNat encNat q).length :=
    (budget_natLt (fst _ _) (budget_natSucc (snd _ _))).of_enc_eq fun q => by
      simp
  refine comp_logSpace_of_length_log (hlen.pair hm') ⟨2 + c + 2, fun p => ?_⟩ hle
  have h₁ : (encNat (encR p.1).length).length ≤ Nat.log2 (encR p.1).length + 1 :=
    length_encNat_le_log2 le_rfl
  have h₂ := hmlen p.2
  have h₃ := log2_le_pair' (encA := encA) (encR := encR) p
  have h₄ := log2_le_pair (encA := encA) (encR := encR) p
  rw [length_encProd]
  dsimp only at h₂ ⊢
  nlinarith

/-- **A guarded call**: a function `g` in logarithmic space is called at the argument `φ (r, a)`,
which is encoded as a value `f (r, a)` and the input `a`, if the registers `r` are short and pass a
test `v`. -/
theorem guard_short {f : ρ × α → σ} {φ : ρ × α → Q} {g : Q → Bool} {v : ρ × α → Bool} {m : α → ℕ}
    (hf : ComputableInSpaceWithOutput f (encProd encR encA) encS
      fun p => (encR p.1).length + Nat.log2 (encA p.2).length)
    (hv : ComputableInSpaceWithOutput v (encProd encR encA) encBool
      fun p => (encR p.1).length + Nat.log2 (encA p.2).length)
    (hφ : ∀ p, v p = true → encQ (φ p) = encProd encS encA (f p, p.2))
    (hg : ComputableInLogSpace g encQ encBool)
    (hm : ComputableInSpaceWithOutput m encA encNat fun a => Nat.log2 (encA a).length)
    (hmS : m ≼ fun a => Nat.log2 (encA a).length) :
    ComputableInSpaceWithOutput
      (fun p => if (if decide ((encR p.1).length ≤ m p.2) then v p else false) then g (φ p)
        else false) (encProd encR encA) encBool
      fun p => (encR p.1).length + Nat.log2 (encA p.2).length := by
  set c : ρ × α → Bool :=
    fun p => if decide ((encR p.1).length ≤ m p.2) then v p else false with hcd
  have hc : ComputableInLogSpace c (encProd encR encA) encBool :=
    ComputableInLogSpace.ite_subtype (short_inLogSpace hm)
      (hv.restrict_short hmS _ fun p hp => of_decide_eq_true hp)
      ((ComputableInLogSpace.const false).restrict _)
  have hsp (p : ρ × α) (hp : c p = true) : (encR p.1).length ≤ m p.2 ∧ v p = true := by
    by_cases h : (encR p.1).length ≤ m p.2
    · simpa [hcd, h] using hp
    · simp [hcd, h] at hp
  have hφ' : ComputableInLogSpace (φ ∘ Subtype.val)
      ((Function.Embedding.subtype (c · = true)).trans (encProd encR encA)) encQ :=
    ((hf.restrict_short hmS _ fun p hp => (hsp p hp).1).pair
      ((ComputableInLogSpace.snd encR encA).restrict (c · = true))).congr
        fun x => hφ x.val (hsp x.val x.property).2
  have hcall : ComputableInLogSpace (fun p => if c p then g (φ p) else false) (encProd encR encA)
      encBool :=
    ComputableInLogSpace.ite_subtype hc (hg.comp hφ')
      ((ComputableInLogSpace.const false).restrict _)
  exact hcall.inSpace_context (.of_le_linear 0 1 fun p => by simp)

end Turing.MultiTapeTM.ComputableInSpaceWithOutput
