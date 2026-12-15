/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.ButterflyMemory
public import CslibFrontier.Computability.WordRAM.Trace.BinaryJobs
public import CslibFrontier.Computability.WordRAM.Randomized.SampleBits
import all CslibFrontier.Computability.WordRAM.Trace.BinaryChoice
import all CslibFrontier.Computability.WordRAM.Trace.BinaryJobs
import all CslibFrontier.Computability.WordRAM.Trace.BitonicMemory

/-!
# Native binary paths counted through physical memory replay

One clock-sized sorter topology applies to every local register history. The
input records vary with the public load claims, and the bucket tests perform
the memory-consistency part of the check. Arbitrary terminal command weights
are retained in the sum, including multiplicities of equal binary outcomes.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 14][OpenAI2026HamiltonianPermanent]
-/

@[expose] public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Memory

open Jobs BinaryChoice Probe

variable {h low : ℕ} {B : Basis} {r : ℕ}

/-- Fill a fixed row capacity with initial reads followed by the generated log. -/
def reserved (d : ℕ) (log : List Probe) (m : ℕ → ℕ) (i : Fin (2 ^ d)) : Probe :=
  ((padded d log m)[i.val]?).getD (.read 0 (m 0))

private theorem ofFn_reserved (d : ℕ) (log : List Probe) (m : ℕ → ℕ) (hl : log.length ≤ 2 ^ d) :
    List.ofFn (reserved d log m) = padded d log m := by
  have len : (padded d log m).length = 2 ^ d := by simp [padded, Nat.sub_add_cancel hl]
  apply List.ext_getElem (by simp [len])
  intro i hi hj
  simp [reserved, List.getElem?_eq_getElem hj]

/-- Bounds for the actual generated events suffice even with an arbitrary larger
power-of-two reservation and a dirty initial memory. -/
theorem contraction_reserved (R : Type*) [CommSemiring R] (hh : 0 < h) (a w : ℕ)
    (log : List Probe) (m : ℕ → ℕ) (hl : log.length ≤ 2 ^ (h + low))
    (hs : ∀ q ∈ log, Fits a q.address ∧ Fits w q.value) (hm : ∀ i, Fits w (m i)) :
    (network R h low a w (reserved (h + low) log m) m).contraction =
      if (replayMemory log m).isSome then 1 else 0 := by
  let probes := reserved (h + low) log m
  have fit (i) : Fits a (probes i).address ∧ Fits w (probes i).value := by
    have mem : probes i ∈ List.ofFn probes := List.mem_ofFn.mpr ⟨i, rfl⟩
    rw [show List.ofFn probes = _ from ofFn_reserved _ _ _ hl, padded] at mem
    rcases List.mem_append.mp mem with hp | hp
    · have he := List.eq_of_mem_replicate hp
      rw [he]
      exact ⟨Nat.two_pow_pos _, hm _⟩
    · exact hs _ hp
  simpa only [probes, ofFn_reserved _ _ _ hl, replayMemory_padded] using
    contraction_replay R hh a w probes m (fun i => (fit i).1) (fun i => (fit i).2) (fun i => hm _)

/-- A locally generated history receives its terminal weight multiplied by its
physical butterfly contraction. Failed register checks have zero weight. -/
noncomputable def pathWeight {R : Type*} [CommSemiring R] (h low w t : ℕ)
    (p : List (Instruction B r)) (s : Registers r) (m : ℕ → ℕ) (f : JobPath r → R)
    (xs : Fin t → BinaryChoice.Slot w) : R :=
  (generate w p t xs (.next s)).elim 0 fun z =>
    (network R h low w w (reserved (h + low) z.log m) m).contraction * f z.toJobPath

/-- On each assignment of binary slots the physical replay tests give the native
verifier's weight. This includes faulty histories and zero-weight outputs. -/
theorem pathWeight_eq {R : Type*} [CommSemiring R] (hh : 0 < h) (w t : ℕ)
    (p : List (Instruction B r)) (s : Registers r) (m : ℕ → ℕ) (f : JobPath r → R)
    (xs : Fin t → BinaryChoice.Slot w) (ht : t ≤ 2 ^ (h + low)) (hb : (s.attach m).data.Bounded w) :
    pathWeight h low w t p s m f xs = (verifyJobs w p t xs s m).elim 0 f := by
  unfold pathWeight verifyJobs
  have bound := fun z hz => generate_log_bound w p t xs s hb.1 (z := z) hz
  rw [sortGenerated_eq_replay w t m _ hb.2 bound]
  cases hg : generate w p t xs (.next s) with
  | none => rfl
  | some z =>
    obtain ⟨hl, hs⟩ := bound z hg
    simp only [Option.elim_some, Option.bind_some,
      contraction_reserved R hh w w _ m (hl.trans ht) hs hb.2]
    split <;> simp

/-- The sum using the physical networks is the actual list sum over native binary
paths with their emitted commands and terminal weights. -/
theorem sum_native {R : Type*} [CommSemiring R] (hh : 0 < h) (w t : ℕ)
    (p : List (Instruction B r)) (s : Registers r) (m : ℕ → ℕ) (f : JobPath r → R)
    (ht : t ≤ 2 ^ (h + low)) (hb : (s.attach m).data.Bounded w) :
    ∑ xs : Fin t → BinaryChoice.Slot w, pathWeight h low w t p s m f xs =
      ((OracleComp.interpret (spec := unifSpec) answers
        (nativeJobs w p t (.running (s.attach m)))).map (fun o => o.elim 0 f)).sum := by
  simp_rw [pathWeight_eq hh w t p s m f _ ht hb]
  exact sum_verifyJobs w p t s m hb f

/-- Embedding of ordinary RAM instructions into the trace model with a command channel. -/
def ordinary (p : Program B r) : List (Instruction B r) := p.map Instruction.native

private theorem erase_ordinary (p : Program B r) : erase (ordinary p) = p := by
  apply List.ext_getElem?
  intro i
  rw [getElem?_erase, ordinary, List.getElem?_map]
  cases p[i]? <;> rfl

private theorem empty_commands (p : Program B r) (c : RandCfg r) :
    BinaryChoice.emitAt (ordinary p) (BinaryChoice.view c) = some [] := by
  cases c with
  | running s =>
    simp only [BinaryChoice.emitAt, BinaryChoice.view, emit, ordinary, List.getElem?_map]
    cases p[s.pc]? <;> rfl
  | halted => rfl
  | faulted => rfl

private theorem replay_ordinary (w : ℕ) (p : Program B r) (t : ℕ)
    (xs : Fin t → BinaryChoice.Slot w) (c : RandCfg r) :
    BinaryChoice.replayJobs w (ordinary p) t xs c =
      (replay w p t xs c).map (fun q => ⟨BinaryChoice.view q, []⟩) := by
  induction t generalizing c with
  | zero => rfl
  | succ t ih =>
    simp only [BinaryChoice.replayJobs, empty_commands, Option.bind_some, erase_ordinary, replay]
    cases checkSlot w p c (xs 0) with
    | none => rfl
    | some y =>
      simp only [Option.bind_some, ih]
      cases replay w p t (Fin.tail xs) y <;> rfl

/-- A terminal output of one accepts. Timeouts, faults, and all other outputs reject. -/
def accepts {r : ℕ} (z : JobPath r) : ℕ :=
  match z.result with
  | .halt v => (decide (v = 1)).toNat
  | _ => 0

/-- For each public slot assignment, the closed memory tensor with the locally generated
register trace counts exactly one or zero according to native acceptance. -/
theorem ordinary_path {h low : ℕ} (hh : 0 < h) (w t : ℕ) (p : Program B r)
    (x : Data r) (xs : Fin t → BinaryChoice.Slot w) (ht : t ≤ 2 ^ (h + low))
    (hx : x.Bounded w) :
    pathWeight h low w t (ordinary p) ⟨0, x.regs⟩ x.mem accepts xs =
      (replay w p t xs (.running ⟨0, x⟩)).elim 0 (fun c => c.accepts.toNat) := by
  let s : Registers r := ⟨0, x.regs⟩
  have hb : (s.attach x.mem).data.Bounded w := hx
  rw [pathWeight_eq hh w t (ordinary p) s x.mem accepts xs ht hb,
    BinaryChoice.verifyJobs_eq w (ordinary p) t xs s x.mem hb, replay_ordinary]
  change ((replay w p t xs (.running ⟨0, x⟩)).map _).elim 0 accepts = _
  cases replay w p t xs (.running ⟨0, x⟩) with
  | none => rfl
  | some y => cases y <;> rfl

end Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Memory
