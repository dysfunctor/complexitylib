/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.WriterTraceReplay
public import CslibFrontier.Computability.WordRAM.Trace.AugmentedPublicGraph
import all CslibFrontier.Computability.WordRAM.Trace.PublicCount
import all CslibFrontier.Computability.WordRAM.Trace.PublicGraph
import all CslibFrontier.Computability.WordRAM.Trace.RowClock
import all CslibFrontier.Computability.WordRAM.Trace.RowSignals
import all CslibFrontier.Computability.WordRAM.Trace.RowAdjacency
import all CslibFrontier.Computability.WordRAM.Trace.AugmentedPublicGraph

/-!
# Counting the writer's checked public memory trace

The physical event wires retain every native probe, and their final memory
has the same weighted count as native execution. Clock rows and read claims
are all summed with their canonical realizations.
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.PublicCount

open Circuits Circuits.Boolean Jobs Jobs.Writer BinaryChoice PublicControl RowAdjacency
open OutputBuses PublicBuses PublicWiring PublicClock EventOutput Probe

/-- The observed auxiliary clock keeps checked halts with their chronological final
memory. The probe wires are those of the physical circuit, including idle reads. -/
noncomputable def clockHaltMemory (emit : EventOutput.Family)
    (addr : AddressFamily) (sel : SelectFamily) (cmp : RowAdjacency.Family)
    (family : PublicControl.Family) (alu : ExactArithmetic.Family) {r : ℕ}
    (w : ℕ) (p : List (Instruction .exact r)) (t : ℕ) (s : Registers r)
    (xs : Fin t → Slot w) (y : BitString (t * rowWidth r (busWidth r w s.pc t)))
    (m : ℕ → ℕ) :
    Option (ℕ × (ℕ → ℕ)) := by
  classical
  let k := busWidth r w s.pc t
  let bits := (EventOutput.circuitry emit addr sel cmp family alu w k t
    (word_le_busWidth _ _ _ _) p).eval interpretation (graphInput s xs y)
  let events := BitString.block (bits ∘ Fin.natAdd (t * ((r + 2) * 1)))
  exact if PublicClock.Accepts addr sel cmp family alu w p t s xs y then
    match readRow (terminalRow (initialRow k s) (rowBits r k t y)) with
    | some (.halt v) =>
      (replayMemory (List.ofFn (EventOutput.readProbe w ∘ events)) m).map fun m' => (v, m')
    | _ => none
  else none

/-- The writer's physical checked register and memory wires reconstruct the complete
native halted state, including its final memory. -/
theorem clockHaltMemory_eq (emit : EventOutput.Family) (addr : AddressFamily)
    (sel : SelectFamily) (cmp : RowAdjacency.Family) (family : PublicControl.Family)
    (alu : ExactArithmetic.Family) {r : ℕ} (w : ℕ) (p : List (Instruction .exact r))
    (hp : ∀ pc : ℕ, let f := fields p[pc]?; Fits w f.first ∧ Fits w f.second ∧ Fits w f.third)
    (hcmd : ∀ s : Registers r, Jobs.emit p s = some []) (t : ℕ) (s : Registers r)
    (xs : Fin t → Slot w) (y : BitString (t * rowWidth r (busWidth r w s.pc t)))
    (m : ℕ → ℕ) (hs : ∀ i, Fits w (s.regs i)) (hblank : m (2 ^ w) = 0) :
    clockHaltMemory emit addr sel cmp family alu w p t s xs y m =
      @ite _ (PublicClock.Accepts addr sel cmp family alu w p t s xs y) (Classical.propDecidable _)
        ((replay w (erase p) t xs (.running (s.attach m))).bind haltedMemory) none := by
  let k := busWidth r w s.pc t
  let start := initialRow k s
  let ys := rowBits r k t y
  let events := BitString.block
    ((EventOutput.circuitry emit addr sel cmp family alu w k t (word_le_busWidth _ _ _ _) p).eval
      interpretation (graphInput s xs y) ∘ Fin.natAdd (t * ((r + 2) * 1)))
  classical
  unfold clockHaltMemory
  by_cases hc : PublicClock.Accepts addr sel cmp family alu w p t s xs y
  · simp only [ite_eq_left hc]
    have hstart : readRow start = some (.next s) := read_initialRow w t s hs
    have hcheck := all_circuitry_iff addr sel cmp family alu (pc := s.pc) p start ys xs
    dsimp only at hcheck
    rw [show (rowBits r k t).symm ys = y from (rowBits r k t).symm_apply_apply y] at hcheck
    have hrows := (bankAccepts_iff cmp (clockSignals family alu w p) t xs _ ys).mp (hcheck.mp hc)
    have hrow := hstart ▸ hrows
    have hfits := clock_fits family alu w p t s xs hs
    let path := generateRows family alu w p t xs (.next s) ys
    have hg : path = generate w p t xs (.next s) := by
      rw [show path = _ from generateRows_eq cmp family alu w p t xs (.next s) ys hfits hrow,
        generateWith_eq w p _ (fun st x h => compiledEvent_eq family alu w p st x h
          (hp st.pc).1 (hp st.pc).2.1 (hp st.pc).2.2) t xs s hs]
    have htrajectory : ∀ j,
        (trajectory (clockSignals family alu w p) t xs (readRow start) j).FitsBus k := by
      rw [hstart]
      exact hfits
    have hresult : path.map (fun z => z.result) = readRow (terminalRow start ys) := by
      simpa only [hstart, Option.bind_some] using
        generateRows_terminal cmp family alu w p t xs start ys htrajectory hrows
    change (match readRow (terminalRow start ys) with
      | some (.halt v) => (replayMemory (List.ofFn (EventOutput.readProbe w ∘ events)) m).map
          (fun m' => (v, m'))
      | _ => none) = _
    rw [← haltMemory_generate_eq_replay w p (fun s => ⟨[], hcmd s⟩) t xs s m,
      ← hg, ← hresult]
    cases hz : path with
    | none => simp [haltMemory]
    | some z =>
      have hformats (j : Fin t) : List.ofFn (events j) =
          format w ((previous start ys j) .status).val
            (clockSignals family alu w p (readRow (previous start ys j)) (xs j)).action := by
        have hh := eval_circuitry_event_state emit addr sel cmp family alu
          (word_le_busWidth r w s.pc t) p start ys xs j
        dsimp only at hh
        rw [show (rowBits r k t).symm ys = y from (rowBits r k t).symm_apply_apply y] at hh
        exact hh
      have hfit := (generateRows_log_bound cmp family alu w p hp t xs s ys hs hrow hz).2
      obtain ⟨hlog, _, hpad⟩ := decode_generated family alu p xs start ys _ z events
        hstart hformats hz hfit
      cases hh : z.result with
      | next | fault => simp [haltMemory, hh]
      | halt v =>
        simp only [Option.map_some, hh, haltMemory, Option.bind_some]
        change (replayMemory (List.ofFn fun j => EventOutput.readProbe w (events j)) m).map
          (fun m' => (v, m')) = _
        rw [← replay_accesses events _ hblank hpad, hlog]
  · simp only [ite_eq_right hc]

/-- Summing the physical clock's witness rows and slots transfers every halt-memory weight to
the native clock with exactly its binary multiplicity. -/
theorem sum_clockHaltMemory {M : Type*} [AddCommMonoid M]
    (emit : EventOutput.Family) (addr : AddressFamily)
    (sel : SelectFamily) (cmp : RowAdjacency.Family) (family : PublicControl.Family)
    (alu : ExactArithmetic.Family) {r : ℕ} (w : ℕ) (p : List (Instruction .exact r))
    (hp : ∀ pc : ℕ, let f := fields p[pc]?; Fits w f.first ∧ Fits w f.second ∧ Fits w f.third)
    (hcmd : ∀ s : Registers r, Jobs.emit p s = some []) (t : ℕ) (s : Registers r)
    (m : ℕ → ℕ) (hs : (s.attach m).data.Bounded w) (hblank : m (2 ^ w) = 0)
    (f : (ℕ × (ℕ → ℕ)) → M) :
    (∑ xs : Fin t → Slot w, ∑ y : BitString (t * rowWidth r (busWidth r w s.pc t)),
      (clockHaltMemory emit addr sel cmp family alu w p t s xs y m).elim 0 f) =
    ((paths w (erase p) t (.running (s.attach m))).map
      (fun c => (haltedMemory c).elim 0 f)).sum := by
  classical
  let k := busWidth r w s.pc t
  rw [← sum_replay (M := M) w (erase p) t (.running (s.attach m)) hs
    (fun c => (haltedMemory c).elim 0 f)]
  apply Finset.sum_congr rfl
  intro xs _
  let canonical := fun j => (trajectory (clockSignals family alu w p) t xs
    (some (.next s)) j).row k
  have hRows (y : BitString (t * rowWidth r k)) :
      PublicClock.Accepts addr sel cmp family alu w p t s xs y ↔
        y = (rowBits r k t).symm canonical := by
    let ys := rowBits r k t y
    have h := all_circuitry_iff addr sel cmp family alu (pc := s.pc) p (initialRow k s) ys xs
    dsimp only at h
    rw [read_initialRow w t s hs.1, (rowBits r k t).symm_apply_apply y, bankAccepts_iff,
      checksPath_iff cmp (clockSignals family alu w p) t xs (some (.next s)) ys
        (clock_fits family alu w p t s xs hs.1)] at h
    exact h.trans ((rowBits r k t).eq_symm_apply).symm
  simp_rw [clockHaltMemory_eq emit addr sel cmp family alu w p hp hcmd t s _ _ m hs.1 hblank,
    hRows]
  have he (y : BitString (t * rowWidth r k)) :
      (if y = (rowBits r k t).symm canonical then
          (replay w (erase p) t xs (.running (s.attach m))).bind haltedMemory
        else none).elim 0 f =
      if y = (rowBits r k t).symm canonical then
        (replay w (erase p) t xs (.running (s.attach m))).elim 0
          (fun c => (haltedMemory c).elim 0 f)
      else 0 := by
    split <;> cases replay w (erase p) t xs (.running (s.attach m)) <;> rfl
  simp [he]

end Cslib.WordRAM.RegisterTrace.Compiler.PublicCount
