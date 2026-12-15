/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.PackedCheckerGraph
import all CslibFrontier.Computability.WordRAM.Trace.PairSweepLabels
import all CslibFrontier.Computability.WordRAM.Trace.CompleteGraphLabels
import all CslibFrontier.Computability.WordRAM.Trace.PackedCheckerGraph

/-!
# The canonical packed checker contraction evaluates the Boolean circuit

The contraction sums over all vertex-port assignments with the emitted pair
equalities and the externally pinned values. For each fixed circuit input the
product of the native checker counts selects one complete assignment. Its
dedicated output ports give the exact evaluated circuit outputs.
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.PairSweep

open Circuits Circuits.Boolean Turing.MultiTapeTM Turing.MultiTapeTM.Universal Jobs.CheckerPins

variable {n o : ℕ} (c : Circuit signature n o)

/-- Assign a Boolean to each raw vertex port in the canonical graph. -/
abbrev PortAssignment := Fin (n + c.size + o + (orderedConsumers c).length) → BitString 3

/-- Read a valid raw port address, using false outside the allocated graph. -/
def PortAssignment.raw (a : PortAssignment c) (p : ℕ) : Bool :=
  if hv : p / 3 < n + c.size + o + (orderedConsumers c).length then
    a ⟨p / 3, hv⟩ ⟨p % 3, Nat.mod_lt _ (by decide)⟩
  else false

/-- Encoding and decoding the three ports of a vertex preserves all their values. -/
theorem PortAssignment.raw_port (a : PortAssignment c)
    (v : Fin (n + c.size + o + (orderedConsumers c).length)) (j : Fin 3) :
    a.raw c (3 * v.val + j.val) = a v j := by
  have hj := j.isLt
  have hd : (3 * v.val + j.val) / 3 = v.val := by omega
  have hm : (3 * v.val + j.val) % 3 = j.val := by omega
  simp only [PortAssignment.raw, hd, hm, v.isLt, dite_true]

private theorem labels_outside (base : ℕ) (x : BitString n) (p : ℕ)
    (hp : n + c.size + o + (orderedConsumers c).length ≤ p / 3) :
    labels c (L := consumerLayout c base) (consumerOrder c) x p = false := by
  unfold labels portValue
  have hc : (consumerLayout c base).count = (orderedConsumers c).length := rfl
  rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
    dite_eq_right (by omega)]

private def evaluatedPorts (base : ℕ) (x : BitString n) : PortAssignment c :=
  fun v j => labels c (L := consumerLayout c base) (consumerOrder c) x (3 * v.val + j.val)

private theorem evaluatedPorts_raw (base : ℕ) (x : BitString n) :
    (evaluatedPorts c base x).raw c =
      labels c (L := consumerLayout c base) (consumerOrder c) x := by
  funext p
  unfold PortAssignment.raw
  split
  · change labels c (L := consumerLayout c base) (consumerOrder c) x (3 * (p / 3) + p % 3) = _
    rw [Nat.div_add_mod]
  · exact (labels_outside c base x p (Nat.le_of_not_lt ‹_›)).symm

/-- Supply an arbitrary exterior weight from the dedicated copy port of each output vertex. -/
def exteriorValues (bits : ℕ → Bool) : BitString o :=
  fun j => bits (3 * (n + c.size + j.val) + 1)

open scoped Classical in
/-- Contract the actual fixed signed checker templates with the emitted raw matching and
the pinned exterior inputs. The continuation uses the literal exterior output slots. -/
noncomputable def packedGraphContraction (program : Desc) (width base gateSource tagBase : ℕ)
    (rest : ℕ → ℕ) (x : BitString n) (value : BitString o → ℤ) : ℤ :=
  let L := consumerLayout c base
  let records := checkerRecords c gateSource tagBase
  let words := checkerWords program width records
  ∑ a : PortAssignment c,
    if (PairRelations L (circuitConsumerMemory c L (consumerOrder c) rest) (a.raw c) ∧
        ExteriorPins c x (a.raw c)) then
      (words.map (fun word => Signed.universalCount (word.map (Sum.elim id (a.raw c))))).prod *
        value (exteriorValues c (a.raw c))
    else 0

/-- A fixed signed checker family, with matching and exterior pins as generated from the
circuit, has the accepting multiplicity of the Boolean graph for every exterior weight. -/
theorem exists_packedGraphContraction :
    ∃ program : Desc, Signed.valid program ∧ ∀ {n o : ℕ} (c : Circuit signature n o)
      (width base gateSource tagBase : ℕ) (rest : ℕ → ℕ) (x : BitString n)
      (value : BitString o → ℤ), 24 ≤ width →
      2 * ((delimit (eDesc program)).length + 1) ≤ width →
      packedGraphContraction c program width base gateSource tagBase rest x value =
        value (c.eval interpretation x) := by
  classical
  obtain ⟨program, hvalid, hcount⟩ := exists_checkerWords_count
  refine ⟨program, hvalid, fun {n o} c width base gateSource tagBase rest x value hn hh => ?_⟩
  let L := consumerLayout c base
  let order := consumerOrder c
  let a₀ := evaluatedPorts c base x
  have hW : L.wireCount = n + c.size + o := rfl
  have hcanon : CompleteChecks (L := L) c order rest x (a₀.raw c) := by
    rw [evaluatedPorts_raw]
    exact labels_complete c order rest x hW
  let f (a : PortAssignment c) : ℤ :=
    if (PairRelations L (circuitConsumerMemory c L order rest) (a.raw c) ∧
        ExteriorPins c x (a.raw c)) then
      ((checkerWords program width (checkerRecords c gateSource tagBase)).map
        (fun word => Signed.universalCount (word.map (Sum.elim id (a.raw c))))).prod *
          value (exteriorValues c (a.raw c))
    else 0
  have hf (a : PortAssignment c) :
      f a = if CompleteChecks (L := L) c order rest x (a.raw c) then
        value (c.eval interpretation x) else 0 := by
    have he := (hcount width (checkerRecords c gateSource tagBase) (a.raw c) hn hh).2
    have hc := checkerRecords_iff c base gateSource tagBase rest x (a.raw c)
    change CompleteChecks (L := L) c order rest x (a.raw c) ↔ _ at hc
    unfold f
    split
    next hp =>
      rw [he]
      split
      next hall =>
        have h : CompleteChecks (L := L) c order rest x (a.raw c) :=
          hc.mpr ⟨hp.1, hp.2, hall⟩
        have hv : exteriorValues c (a.raw c) = c.eval interpretation x := by
          funext j
          exact h.output_pos j
        rw [hv, ite_eq_left h, one_mul]
      next hall =>
        rw [ite_eq_right (fun h => hall (hc.mp h).2.2), zero_mul]
    next hp =>
      rw [ite_eq_right (fun h => hp ⟨(hc.mp h).1, (hc.mp h).2.1⟩)]
  change (∑ a : PortAssignment c, f a) = _
  rw [Finset.sum_eq_single a₀]
  · rw [hf, ite_eq_left hcanon]
  · intro a _ hne
    rw [hf]
    apply ite_eq_right
    intro ha
    apply hne
    funext v j
    exact (PortAssignment.raw_port c a v j).symm.trans
      ((ha.port_eq hcanon hW v j).trans (PortAssignment.raw_port c a₀ v j))
  · intro hm
    exact (hm (Finset.mem_univ _)).elim

end Cslib.WordRAM.RegisterTrace.Compiler.PairSweep
