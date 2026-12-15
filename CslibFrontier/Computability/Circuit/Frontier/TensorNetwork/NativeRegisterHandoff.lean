/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeOrderedAssembly
public import CslibFrontier.Computability.WordRAM.RegisterCopy
import Cslib.Foundations.Data.Fin.Tuple

/-!
# Pass computed register values to a following native program

The destination bank starts cleared. After the producer returns, one native copy per
destination supplies the second program with its actual inputs.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeOrdered

open WordRAM

variable {R S : ℕ}

/-- Copy the computed arguments into a fresh register bank before running the next pass. -/
def handoff (p : Code .exact R) (q : Code .exact S) (src : Fin S → Fin R) (idle : Fin R) :
    Code .exact (R + S) :=
  .seq (p.rename (Fin.castAdd S)) (.seq
    (copyBank (fun i => (src i).castAdd S) (Fin.natAdd R) (idle.castAdd S))
    (q.rename (Fin.natAdd R)))

/-- The receiving pass sees the copied arguments and preserves the producer's outputs. -/
theorem handoff_exec {p : Code .exact R} {q : Code .exact S} (src : Fin S → Fin R) (idle : Fin R)
    {w t u : ℕ} {x y : Data R} {z : Data S} (first : ExecWithin w p x y t)
    (next : ExecWithin w q ⟨fun i => y.regs (src i), y.mem⟩ z u) :
    ∃ out, ExecWithin w (handoff p q src idle) (banks x (fun _ => 0)) out (t + ((S + 1) + u)) ∧
      out.comap (Fin.natAdd R) = z ∧ (out.comap (Fin.castAdd S)).regs = y.regs := by
  let lo : Fin R ↪ Fin (R + S) := Fin.castAddEmb S
  let hi : Fin S ↪ Fin (R + S) := Fin.natAddEmb R
  let zero := fun _ : Fin S => 0
  let produced := banks y zero
  have disjoint (a : Fin R) (b : Fin S) : lo a ≠ hi b := Fin.castAdd_ne_natAdd a b
  obtain ⟨filled, copied, mem, regs, others⟩ :=
    copyBank_exec (B := .exact) (fun i => lo (src i)) hi (lo idle) hi.injective
      (fun i j => disjoint _ j) w produced
  have lowRead (i : Fin R) : produced.regs (lo i) = y.regs i :=
    Fin.append_left ..
  have view : filled.comap hi = ⟨fun i => y.regs (src i), y.mem⟩ :=
    Data.ext (funext fun i => (regs i).trans (lowRead _)) mem
  refine ⟨_, (banks_exec first zero).seq (copied.seq ((view.symm ▸ next).rename hi.injective)),
    Data.comap_extend hi.injective z filled, funext fun i => ?_⟩
  change (z.extend hi filled).regs (lo i) = y.regs i
  rw [Data.extend_regs_of_forall_ne z filled _ (fun j => (disjoint i j).symm),
    others _ (fun j => (disjoint i j).symm), lowRead]

/-- Run both programs in separate banks, passing one computed value to the prepared second
bank. In particular, the second writer may start at the first writer's output cursor. -/
def followedByCopy (p : Code .exact R) (q : Code .exact S) (src : Fin R) (dst : Fin S) :
    Code .exact (R + S) :=
  .seq (p.rename (Fin.castAdd S)) <|
    .seq (.op (.copy (Fin.natAdd R dst) (src.castAdd S))) (q.rename (Fin.natAdd R))

/-- The single native copy supplies the second program while preserving the rest of its
register inputs. Both programs act on the same memory. -/
theorem followedByCopy_exec {p : Code .exact R} {q : Code .exact S} (src : Fin R) (dst : Fin S)
    {w t u : ℕ} {x y : Data R} {regs : Fin S → ℕ} {z : Data S}
    (first : ExecWithin w p x y t)
    (next : ExecWithin w q ⟨Function.update regs dst (y.regs src), y.mem⟩ z u) :
    ∃ out, ExecWithin w (followedByCopy p q src dst) (banks x regs) out (t + (1 + u)) ∧
      out.comap (Fin.natAdd R) = z := by
  let low : Fin R ↪ Fin (R + S) := Fin.castAddEmb S
  let high : Fin S ↪ Fin (R + S) := Fin.natAddEmb R
  let sent := (banks y regs).set (high dst) (y.regs src)
  have copied : ExecWithin w (.op (.copy (high dst) (low src)) : Code .exact _)
      (banks y regs) sent 1 := by
    apply ExecWithin.op
    change some ((banks y regs).set (high dst) (Fin.append y.regs regs (src.castAdd S))) =
      some sent
    rw [Fin.append_left]
  have received : sent.comap high = ⟨Function.update regs dst (y.regs src), y.mem⟩ := by
    apply Data.ext
    · funext i
      change (sent.regs (high i)) = Function.update regs dst (y.regs src) i
      by_cases hi : i = dst
      · subst i
        rw [Data.set_regs_self, Function.update_self]
      · rw [Data.set_regs_of_ne (high.injective.ne hi), Function.update_of_ne hi]
        exact Fin.append_right ..
    · rfl
  exact ⟨z.extend high sent,
    (banks_exec first regs).seq (copied.seq ((received.symm ▸ next).rename high.injective)),
    Data.comap_extend high.injective z sent⟩

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeOrdered
