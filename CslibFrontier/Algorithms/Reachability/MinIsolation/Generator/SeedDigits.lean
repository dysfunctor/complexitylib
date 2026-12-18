/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Reachability.MinIsolation.Generator.Streaming
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.QueryMachine
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Foundations.Data.Nat.BinarySize
import CslibFrontier.Tactic.Space

/-!
# Native read-only seed accumulation

Read a seed word in index order. A code-bit function of the retained context and the index
masks each bit before the shared base-six update. The first absent bit halts the scan. The
resource certificate assumes a native linear-space code-bit function on the encoded context
and binary index.
-/

public section

namespace Cslib.Reachability.Hoza.SeedDigits

open Turing Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpaceWithOutput

/-- The code context and the registers for a single read-only seed scan. -/
structure State (κ : Type) where
  /-- Retained parameters of the code-bit calculation. -/
  context : κ
  /-- The index of the next seed bit. -/
  cursor : ℕ
  /-- The base-six value of the masked prefix. -/
  accumulator : ℕ
  /-- Whether the input end was reached. -/
  done : Bool

/-- Framed context, binary index and binary accumulator, followed by the unframed end flag. -/
enc_structure encState (κ : Type) (encContext : κ ↪ List Bool) : State κ where
  context : encContext, cursor : encNat, accumulator : encNat, done : encBool

variable {κ : Type}

private theorem maskedPrefix_succ (code : ℕ → Bool) (seed : List Bool) (t : ℕ) :
    maskedPrefix code seed (t + 1) =
      appendWeightDigit (maskedPrefix code seed t) (code t && (seed[t]?).getD false) := by
  simp only [maskedPrefix, accumulateWeightDigits_succ,
    Fin.val_castSucc, Fin.val_last]

/-- Scan the seed from index zero and return the accumulated binary weight at the first
absent input bit. -/
@[expose] def machine (code : κ → ℕ → Bool) (context : κ) : QueryMachine (State κ) where
  init := ⟨context, 0, 0, false⟩
  query := State.cursor
  next p := match p.2 with
    | some bit =>
      ⟨p.1.context, p.1.cursor + 1,
        appendWeightDigit p.1.accumulator (code p.1.context p.1.cursor && bit), false⟩
    | none => {p.1 with done := true}
  emit _ := []
  halted := State.done
  finish s := encNat s.accumulator

/-- A prefix of present bits leaves the scan live and returns its exact base-six value. -/
theorem run_prefix (code : κ → ℕ → Bool) (context : κ) (seed : List Bool) (t : ℕ)
    (ht : t ≤ seed.length) :
    (machine code context).run seed t =
      ⟨context, t, maskedPrefix (code context) seed t, false⟩ := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hlt : t < seed.length := by omega
    rw [QueryMachine.run_succ, ih hlt.le, maskedPrefix_succ]
    simp [QueryMachine.step, QueryMachine.read, machine, List.getElem?_eq_getElem hlt]

/-- Reading the first missing bit halts and retains the value of the complete seed. -/
theorem run_at_end (code : κ → ℕ → Bool) (context : κ) (seed : List Bool) :
    (machine code context).run seed (seed.length + 1) =
      ⟨context, seed.length, maskedPrefix (code context) seed seed.length, true⟩ := by
  rw [QueryMachine.run_succ, run_prefix code context seed _ le_rfl]
  simp [QueryMachine.step, QueryMachine.read, machine]

private theorem length_maskedPrefix_le (code : ℕ → Bool) (seed : List Bool) (t : ℕ) :
    (encNat (maskedPrefix code seed t)).length ≤ 3 * t := by
  rw [length_encNat_eq_size]
  exact size_accumulateWeightDigits_le _

private theorem length_prefix_state (encContext : κ ↪ List Bool) (code : κ → ℕ → Bool)
    (context : κ) (seed : List Bool) (t : ℕ) (done : Bool) (ht : t ≤ seed.length) :
    (encState κ encContext ⟨context, t, maskedPrefix (code context) seed t, done⟩).length ≤
      2 * (encContext context).length + 8 * seed.length + 4 := by
  have hcur : (encNat t).length ≤ t := length_encNat_eq_size t ▸ Nat.size_le_self t
  have hacc := length_maskedPrefix_le (code context) seed t
  simp only [encState_apply, encStateFields, length_encProd, encBool_apply, List.length_singleton]
  omega

/-- The retained code context and both numeric registers fit the stated bound at every clock. -/
theorem length_run_le (encContext : κ ↪ List Bool) (code : κ → ℕ → Bool)
    (context : κ) (seed : List Bool) (t : ℕ) :
    (encState κ encContext ((machine code context).run seed t)).length ≤
      2 * (encContext context).length + 8 * seed.length + 4 := by
  by_cases ht : t ≤ seed.length
  · rw [run_prefix code context seed t ht]
    exact length_prefix_state encContext code context seed t false ht
  · have hstop : (machine code context).halted
        ((machine code context).run seed (seed.length + 1)) = true := by
      rw [run_at_end]
      rfl
    rw [(machine code context).run_eq_of_le seed hstop (by omega), run_at_end]
    exact length_prefix_state encContext code context seed seed.length true le_rfl

/-- The five scan components have native linear-space certificates given a binary-indexed
code-bit certificate on the retained context. -/
theorem parts_inSpace (encContext : κ ↪ List Bool) (code : κ → ℕ → Bool) (context : κ)
    (hc : ComputableInSpaceWithOutput (fun p : κ × ℕ => code p.1 p.2) (encProd encContext encNat)
      encBool (fun p => (encProd encContext encNat p).length)) :
    let M := machine code context
    let e := encState κ encContext
    let eR := QueryMachine.encStateRead e
    ComputableInSpaceWithOutput M.query e encNat (fun s => (e s).length) ∧
    ComputableInSpaceWithOutput M.next eR e (fun p => (eR p).length) ∧
    ComputableInSpaceWithOutput M.emit eR encBits (fun p => (eR p).length) ∧
    ComputableInSpaceWithOutput M.halted e encBool (fun s => (e s).length) ∧
    ComputableInSpaceWithOutput M.finish e encBits (fun s => (e s).length) := by
  intro M e eR
  have hnext : ComputableInSpaceWithOutput (fun p : State κ × Option Bool =>
      if p.2.isSome then
        (⟨p.1.context, p.1.cursor + 1,
          appendWeightDigit p.1.accumulator (code p.1.context p.1.cursor && p.2.getD false),
          false⟩ : State κ)
      else {p.1 with done := true}) eR e fun p => (eR p).length := by
    space [appendWeightDigit]
  refine ⟨by space [M, machine], hnext.of_enc_eq ?_, budget_const [], by space [M, machine],
    (by space : ComputableInSpaceWithOutput State.accumulator e encNat fun s =>
      (e s).length).of_enc_eq
      fun _ => rfl⟩
  rintro ⟨s, _ | _⟩ <;> rfl

/-- Replacing the finish handler preserves first halt at the first absent bit.
The emitted word is the new handler applied to the final registers. -/
theorem run_withFinish (code : κ → ℕ → Bool) (context : κ) (seed : List Bool)
    (finish : State κ → ℕ) :
    let M := { machine code context with finish := fun s => encNat (finish s) }
    (∀ t < seed.length + 1, M.halted (M.run seed t) = false) ∧
      M.halted (M.run seed (seed.length + 1)) = true ∧
      M.output seed (seed.length + 1) =
        encNat (finish ⟨context, seed.length, maskedPrefix (code context) seed seed.length,
          true⟩) := by
  intro M
  have hlive (t : ℕ) (ht : t < seed.length + 1) : M.halted (M.run seed t) = false := by
    change (machine code context).halted ((machine code context).run seed t) = false
    rw [run_prefix code context seed t (by omega)]
    rfl
  have hend : M.run seed (seed.length + 1) =
      ⟨context, seed.length, maskedPrefix (code context) seed seed.length, true⟩ :=
    run_at_end code context seed
  refine ⟨hlive, hend ▸ rfl, ?_⟩
  rw [M.output_eq_of_not_halted seed hlive, hend]
  simp [M, machine]

/-- For a fixed initial context, the native raw seed scan can return any certified binary
function of the final registers. The output length is charged to the workspace bound. -/
theorem scanWithFinish_inSpace (encContext : κ ↪ List Bool) (code : κ → ℕ → Bool)
    (context : κ) (finish : State κ → ℕ)
    (hc : ComputableInSpaceWithOutput (fun p : κ × ℕ => code p.1 p.2) (encProd encContext encNat)
      encBool (fun p => (encProd encContext encNat p).length))
    (hf : ComputableInSpaceWithOutput finish (encState κ encContext) encNat
      (fun s => (encState κ encContext s).length)) :
    ComputableInSpaceWithOutput (fun seed =>
      finish ⟨context, seed.length, maskedPrefix (code context) seed seed.length, true⟩)
      encBits encNat List.length := by
  let M := { machine code context with finish := fun s => encNat (finish s) }
  obtain ⟨hq, hn, he, hh, _⟩ := parts_inSpace encContext code context hc
  have hfinish : ComputableInSpaceWithOutput M.finish (encState κ encContext) encBits
      (fun s => (encState κ encContext s).length) :=
    hf.of_enc_eq fun _ => (encBits_apply _).symm
  have hlog (seed : List Bool) : Nat.log2 (encBits seed).length + 1 ≤ seed.length + 1 := by
    rw [encBits_apply]
    exact Nat.add_le_add_right
      ((Nat.log2_le_size seed.length).trans (Nat.size_le_self seed.length)) _
  let K := 2 * (encContext context).length + 8
  have hbudget (seed : List Bool) :
      2 * (encContext context).length + 8 * seed.length + 4 ≤ K * (seed.length + 1) := by
    dsimp only [K]
    nlinarith
  have hsize (seed : List Bool) (t : ℕ) :
      (encState κ encContext (M.run (encBits seed) t)).length ≤ K * (seed.length + 1) := by
    rw [encBits_apply]
    exact (length_run_le encContext code context seed t).trans (hbudget seed)
  have hrun := fun seed => run_withFinish code context seed finish
  obtain ⟨time, c, hnativ⟩ := QueryMachine.computableInSpace
    (enc := encBits) (encOut := encNat)
    (f := fun seed => finish ⟨context, seed.length, maskedPrefix (code context) seed seed.length,
      true⟩)
    M hq hn he hh hfinish (fun seed => seed.length + 1)
    (fun seed => (hrun seed).2.1)
    (fun seed => (hrun seed).2.2.symm)
    (fun seed => seed.length + 1) hlog ⟨K, fun seed t _ => hsize seed t⟩
  obtain ⟨D, hD⟩ := hf.length_le
  refine ⟨time, max c (D * (K + 1)), hnativ.mono (fun _ => le_rfl) ?_, fun seed => ?_⟩
  · exact fun seed => Nat.mul_le_mul_right (seed.length + 1) (le_max_left _ _)
  · let s : State κ := ⟨context, seed.length, maskedPrefix (code context) seed seed.length, true⟩
    have hlen : (encState κ encContext s).length ≤ K * (seed.length + 1) :=
      (length_prefix_state encContext code context seed seed.length true le_rfl).trans
        (hbudget seed)
    have hsucc : K * (seed.length + 1) + 1 ≤ (K + 1) * (seed.length + 1) := by
      rw [Nat.add_mul K 1, Nat.one_mul]
      omega
    calc
      _ ≤ D * ((encState κ encContext s).length + 1) := hD s
      _ ≤ D * ((K + 1) * (seed.length + 1)) :=
        Nat.mul_le_mul_left D ((Nat.add_le_add_right hlen 1).trans hsucc)
      _ ≤ max c (D * (K + 1)) * (seed.length + 1) := by
        rw [← Nat.mul_assoc]
        exact Nat.mul_le_mul_right _ (le_max_right _ _)

/-- For a fixed initial code context, accumulate a raw seed word in native linear space.
The uniform code-bit certificate is used at every read. -/
theorem maskedSeed_inSpace (encContext : κ ↪ List Bool) (code : κ → ℕ → Bool) (context : κ)
    (hc : ComputableInSpaceWithOutput (fun p : κ × ℕ => code p.1 p.2) (encProd encContext encNat)
      encBool (fun p => (encProd encContext encNat p).length)) :
    ComputableInSpaceWithOutput (fun seed => maskedPrefix (code context) seed seed.length)
      encBits encNat List.length :=
  scanWithFinish_inSpace encContext code context State.accumulator hc
    (encState_accumulator_budget κ encContext (budget_id (.refl _)))

end Cslib.Reachability.Hoza.SeedDigits
