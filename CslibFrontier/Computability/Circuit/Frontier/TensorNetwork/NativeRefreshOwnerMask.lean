/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedOwnerMasks
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryRefreshGraphWords
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedOwnerMasks
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryNetworkRefreshNumbering
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryVertexPlacement
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPlacementTable
import CslibFrontier.Computability.WordRAM.ExactNotation
import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Computability.WordRAM.Trace.NativeClockOutputTape

/-!
# Backwards owner masks through the numbered refresh

Refresh moves the low port digits to the numbered base. The mask scan computes
that permutation by word arithmetic and reads the existing suffix mask.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.NativeRefreshOwnerMask

open WordRAM BitString PortRefresh
open WordRAM.RegisterTrace.Compiler.PublicClock.NativeAux
open ShrinkVertexStep.NativePreparedOwnerMasks

/-- An old row stores the port as its low digit. The restored row stores the suffix there. -/
def ownerOrdinal (ports suffix idx : ℕ) : ℕ :=
  (idx / ports / suffix * ports + idx % ports) * suffix + idx / ports % suffix

variable {n p r restored pad : ℕ} {D : Type} (A : Level n (2 ^ p) (p + r))
  (ports : RotationMap (Fin (2 ^ p)) D) (hn : 2 ≤ 2 ^ p)
  (nl : ∀ v i, ports.neighbor v i ≠ v) (slots : Slot D pad ≃ Fin restored)

local notation "Vertices" => RefreshNumbering.vertices A ports hn nl slots
local notation "OldCount" => n * 2 ^ (p + r)
local notation "NewCount" => (n * 2 ^ p) * 2 ^ r

/-- The arithmetic lookup reads the actual new owner of the old numbered position. -/
theorem ownerOrdinal_eq (u : Fin n × BitString (p + r)) :
    ownerOrdinal (2 ^ p) (2 ^ r) (positionNumber n (p + r) u).val =
      (positionNumber (n * 2 ^ p) r (Vertices u)).val := by
  obtain ⟨x, g⟩ := u
  obtain ⟨⟨a, suffix⟩, rfl⟩ := (portSplit p r).symm.surjective g
  have word : (equivFin (p + r) ((portSplit p r).symm (a, suffix))).val =
      a.val + 2 ^ p * (equivFin r suffix).val := by
    change (equivFin _ (Fin.append ((equivFin p).symm a) suffix)).val = _
    rw [← lsbValue_ofFn, List.ofFn_fin_append, lsbValue_append, List.length_ofFn,
      lsbValue_ofFn, lsbValue_ofFn, Equiv.apply_symm_apply]
  have source : (positionNumber n (p + r) (x, (portSplit p r).symm (a, suffix))).val =
      (x.val * 2 ^ r + (equivFin r suffix).val) * 2 ^ p + a.val := by
    change (equivFin _ ((portSplit p r).symm (a, suffix))).val + 2 ^ (p + r) * x.val = _
    rw [word, pow_add]
    ring
  have owner : Vertices (x, (portSplit p r).symm (a, suffix)) =
      (finProdFinEquiv (x, a), suffix) := by
    simp [RefreshNumbering.vertices, RefreshNumbering.input, RefreshNumbering.output,
      RefreshNumbering.bundleCoordinates]
  rw [source, owner]
  unfold ownerOrdinal
  rw [Nat.mul_comm (x.val * 2 ^ r + (equivFin r suffix).val) (2 ^ p),
    Nat.mul_add_div (Nat.two_pow_pos p), Nat.div_eq_of_lt a.isLt, Nat.add_zero,
    Nat.mul_add_mod, Nat.mod_eq_of_lt a.isLt, Nat.mul_comm x.val (2 ^ r),
    Nat.mul_add_div (Nat.two_pow_pos r), Nat.div_eq_of_lt (equivFin r suffix).isLt, Nat.add_zero,
    Nat.mul_add_mod, Nat.mod_eq_of_lt (equivFin r suffix).isLt]
  change (x.val * 2 ^ p + a.val) * 2 ^ r + (equivFin r suffix).val =
    (equivFin r suffix).val + 2 ^ r * (a.val + 2 ^ p * x.val)
  ring

private abbrev idx : Fin 9 := 0
private abbrev src : Fin 9 := 1
private abbrev portSize : Fin 9 := 2
private abbrev laneSize : Fin 9 := 3
private abbrev region : Fin 9 := 4
private abbrev owner : Fin 9 := 5
private abbrev portDigit : Fin 9 := 6
private abbrev suffixDigit : Fin 9 := 7
private abbrev flag : Fin 9 := 8

private def query : Code .exact 9 := ram_exact[
  region ← idx / portSize; owner ← region / laneSize; owner ← owner * portSize;
  portDigit ← idx % portSize; owner ← owner + portDigit; owner ← owner * laneSize;
  suffixDigit ← region % laneSize; owner ← owner + suffixDigit; owner ← src + owner;
  flag ← *owner]

private def parameters (source ports suffix : ℕ) : Fin 9 → ℕ :=
  ![0, source, ports, suffix, 0, 0, 0, 0, 0]

/-- Fixed counter loop for a refresh mask pullback. -/
def code : Code .exact 22 := OutputTape.loop query idx flag

/-- Public radices and mask addresses read by the refresh pullback. -/
def initial (source dest ports suffix count : ℕ) (mem : ℕ → ℕ) : Data 22 :=
  OutputTape.initial (parameters source ports suffix) idx dest count mem

private theorem query_exec {w i source ports suffix : ℕ} (mem : ℕ → ℕ)
    (portPos : 0 < ports) (suffixPos : 0 < suffix)
    (portFit : Fits w ports) (suffixFit : Fits w suffix) (indexFit : Fits w i)
    (addressFit : Fits w (source + ownerOrdinal ports suffix i)) :
    ∃ y, ExecWithin w query ⟨Function.update (parameters source ports suffix) idx i, mem⟩ y 10 ∧
      y.mem = mem ∧ y.regs flag = mem (source + ownerOrdinal ports suffix i) := by
  let b := i / ports
  let c := b / suffix
  let d := c * ports + i % ports
  have endFit : Fits w (d * suffix + b % suffix) :=
    addressFit.of_le (Nat.le_add_left ..)
  have spanFit : Fits w (d * suffix) := endFit.of_le (Nat.le_add_right ..)
  have dFit : Fits w d := spanFit.of_le (Nat.le_mul_of_pos_right _ suffixPos)
  have mulFit : Fits w (c * ports) := dFit.of_le (Nat.le_add_right ..)
  have bFit : Fits w b := indexFit.of_le (Nat.div_le_self ..)
  have cFit : Fits w c := bFit.of_le (Nat.div_le_self ..)
  have portMod : Fits w (i % ports) := portFit.of_le (Nat.mod_lt _ portPos).le
  have suffixMod : Fits w (b % suffix) := suffixFit.of_le (Nat.mod_lt _ suffixPos).le
  wram_exec [query, parameters, Matrix.cons_val, idx, src, portSize, laneSize,
    Function.update_self, Function.update_of_ne, bFit, cFit, mulFit, dFit, spanFit,
    endFit, portMod, suffixMod, addressFit, portPos.ne', suffixPos.ne', ownerOrdinal, b, c, d]
  all_goals first | exact ⟨rfl, rfl⟩ | exact addressFit

variable (active : Fin (n * 2 ^ p) × BitString r → Prop) [DecidablePred active]

/-- Read the already computed suffix mask and write the corresponding pre-refresh mask.
Every cell reads the exact physical vertex kept by the numbered port refresh. -/
theorem exec {w source dest : ℕ} (mem : ℕ → ℕ)
    (suffix : ChildMask (n * 2 ^ p) r active source mem)
    (before : source + NewCount ≤ dest) (room : Fits w (dest + OldCount))
    (portFit : Fits w (2 ^ p)) (laneFit : Fits w (2 ^ r)) :
    ∃ y, ExecWithin w code (initial source dest (2 ^ p) (2 ^ r) OldCount mem) y
        (25 * OldCount + 2) ∧
      ChildMask n (p + r) (fun u => active (Vertices u)) dest y.mem ∧
      ∀ a, a < dest ∨ dest + OldCount ≤ a → y.mem a = mem a := by
  change ∀ i : Fin NewCount, _ at suffix
  let old := positionNumber n (p + r)
  let restored := positionNumber (n * 2 ^ p) r
  refine OutputTape.loop_exec_framed (ticks := 10) query
    (parameters source (2 ^ p) (2 ^ r)) idx flag dest OldCount mem
    (fun i => (decide (active (Vertices (old.symm i)))).toNat) ?_ room
  intro m i hmem
  let u := old.symm i
  have rank := ownerOrdinal_eq A ports hn nl slots u
  change ownerOrdinal (2 ^ p) (2 ^ r) (old u).val = (restored (Vertices u)).val at rank
  rw [show old u = i from old.apply_symm_apply i] at rank
  have addr := (Nat.add_lt_add_left (restored (Vertices u)).isLt source).trans_le before
  have addrFit := room.of_le (show source + ownerOrdinal (2 ^ p) (2 ^ r) i.val ≤
      dest + OldCount by rw [rank]; omega)
  obtain ⟨y, run, keep, hval⟩ := query_exec m (Nat.two_pow_pos p) (Nat.two_pow_pos r)
    portFit laneFit (room.of_le (by omega)) addrFit
  refine ⟨y, run, keep, ?_⟩
  rw [hval, rank, hmem _ (.inl addr), suffix _, restored.symm_apply_apply]

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.NativeRefreshOwnerMask
