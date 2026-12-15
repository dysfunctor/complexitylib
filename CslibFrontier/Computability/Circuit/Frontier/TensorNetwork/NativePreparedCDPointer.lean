/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedCDRawLookup
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedPartyRows
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeRoleAddress
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedCDRawLookup
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePlacementOwner
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeOrderedAssembly
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedCDSource
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-!
# Actual raw CD argument pointer from its motif descriptor

Read the departure thickness from the old graph and use it to select the
old hidden half-wire. The unpadded argument already occupies that interval.
C and D use opposite orientations of the same original arc.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep.NativePreparedCDPointer

open WordRAM Geometry SixPartyLayout PlacementTable

private abbrev low : Fin 33 → Fin 53 := Fin.castAdd 20
private abbrev high : Fin 20 → Fin 53 := Fin.natAdd 33
private abbrev side : Fin 53 := low 19
private abbrev thick : Fin 53 := low 29
private abbrev one : Fin 53 := low 31
private abbrev zero : Fin 53 := low 0
private abbrev flag : Fin 53 := high (NativePreparedCDRawLookup.bank
  NativePreparedCDRawLookup.incoming)

/-- The raw unpadded pointer returned by the read-only query. -/
abbrev result : Fin 53 :=
  Fin.natAdd 33 (NativePreparedCDRawLookup.bank NativePreparedCDRawLookup.raw)

private def pick : Code .exact 53 := ram_exact[
  if zero < side then [flag ← thick] else [flag ← one - thick]]

/-- Read the physical thickness, select orientation, and look up the live old-half pointer. -/
def code : Code .exact 53 :=
  .seq (NativeRoleAddress.fetch.rename low)
    (.seq pick (NativePreparedCDRawLookup.fromAddressCode.rename high))

private def initialLow (T : PlacementTable.Tables) (j r desc : ℕ)
    (layout atC : Bool) (mem : ℕ → ℕ) : Data 33 :=
  NativeOrdered.banks (NativeOwner.queryInitial T j r layout 0 mem)
    ![desc, atC.toNat, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- The side and descriptor address are inputs. The oriented old slot is computed at runtime. -/
def initial (T : PlacementTable.Tables) (raw : NativePreparedCDRawLookup.Arrays)
    (j r desc : ℕ) (layout atC : Bool) (mem : ℕ → ℕ) : Data 53 :=
  NativeOrdered.banks (initialLow T j r desc layout atC mem)
    (NativePreparedCDRawLookup.fromAddressInitial raw (2 ^ j) (2 ^ shrinkBits j r)
      (desc + 2) false mem).regs

private theorem pick_exec {w : ℕ} (x : Data 53) (atC t : Bool)
    (h0 : x.regs zero = 0) (h1 : x.regs one = 1)
    (hc : x.regs side = atC.toNat) (ht : x.regs thick = t.toNat) (fit : Fits w 1) :
    ExecWithin w pick x (x.set flag (if atC then t else !t).toNat) 3 := by
  cases atC <;> cases t <;> wram_exec [pick, h0, h1, hc, ht, fit] <;> rfl

variable {K : Type} {n j r out : ℕ}
  {A : Level n (2 ^ j) (shrinkBits j r)} {B : Level (n * 2 ^ tagBits (2 ^ j)) out r}
  (step : ShrinkVertexStep A B) (N : A.Network K)

local notation "D" => 2 ^ j
local notation "H" => 2 ^ shrinkBits j r

/-- The actual oriented half-wire number before consulting the raw pointer bank. -/
def hiddenIndex (m : step.geometry.Motif) (atC : Bool) : ℕ :=
  let inSide := step.geometry.cdIncoming m atC
  let departed := step.motifArc m
  let endpoint := if inSide then A.route departed else departed
  halfWireOrdinal D H (arcNumber n _ _ endpoint).val inSide

/-- The read-only query uses the physical graph, descriptor and hidden pointer bank. -/
theorem exec {w limit : ℕ} (G : PlacementTable.Tables) (T : NativePreparedCDRawLookup.Arrays)
    (m : step.geometry.Motif) (atC : Bool) (desc : ℕ) (mem : ℕ → ℕ)
    (ordinalAt : mem (desc + 2) = (arcNumber n _ _ (step.motifArc m)).val)
    (routeAt : mem (T.routes + (arcNumber n _ _ (step.motifArc m)).val) =
      (arcNumber n _ _ (A.route (step.motifArc m))).val)
    (widthAt : mem (T.widths + (arcNumber n _ _ (step.motifArc m)).val) = N.width (step.motifArc m))
    (allocated : G.Allocated n D limit) (graph : G.Holds step mem)
    (fits : Fits w limit) (descFit : Fits w (desc + 2))
    (oldFit : Fits w (n * H)) (arcFit : Fits w (arcCount n j r))
    (routeFit : Fits w (T.routes + n * D * H)) (widthFit : Fits w (T.widths + n * D * H))
    (hiddenFit : Fits w (T.hidden + n * H * (D + D))) :
    ∃ y, ExecWithin w code (initial G T j r desc step.layout atC mem) y 41 ∧
      y.mem = mem ∧ y.regs result = mem (T.hidden + hiddenIndex step m atC) := by
  let a := step.motifArc m
  let x := initial G T j r desc step.layout atC mem
  let q := initialLow G j r desc step.layout atC mem
  let raw := NativePreparedCDRawLookup.fromAddressInitial T D H (desc + 2) false mem
  have qView : q.comap (Fin.castAdd 15) = NativeOwner.queryInitial G j r step.layout 0 mem :=
    Data.ext (funext fun _ => Fin.append_left ..) rfl
  have ready : NativeOwner.QueryReady G j r step.layout 0 (q.comap (Fin.castAdd 15)) := by
    rw [qView]
    intro i _
    rfl
  have aEq : (a.1, readShrinkLane j r a.2) = m.val :=
    (inputNumbering A step.geometry (readShrinkLane j r) step.inputRoute).edges.apply_symm_apply _
  obtain ⟨z, runZ, zMem, zOne, _, _, zThick⟩ :=
    NativeRoleAddress.fetch_exec G step q a.1 a.2 rfl ordinalAt ready allocated graph fits
      descFit oldFit arcFit
  have lowInject : Function.Injective low := Fin.castAdd_injective 33 20
  have highInject : Function.Injective high := Fin.natAdd_injective 20 33
  let u := z.extend low x
  have start : x.comap low = q := Data.ext (funext fun _ => Fin.append_left ..) rfl
  have zRun : ExecWithin w (NativeRoleAddress.fetch.rename low) x u 19 :=
    (start.symm ▸ runZ).rename lowInject
  have getLow : u.comap low = z := Data.comap_extend lowInject z x
  have memU : u.mem = mem := zMem
  have getHigh : u.comap high = ⟨raw.regs, u.mem⟩ := by
    refine Data.ext (funext fun i => ?_) rfl
    rw [Data.comap_regs, Data.extend_regs_of_forall_ne z x _ (fun k eq => ?_)]
    · exact Fin.append_right ..
    · have ht := congrArg Fin.val eq
      change k.val = 33 + i.val at ht
      omega
  have oneFit : Fits w 1 := descFit.of_le (by omega)
  have get (k : Fin 33) : u.regs (low k) = z.regs k := congrFun (congrArg Data.regs getLow) k
  have z0 : u.regs zero = 0 := (get 0).trans (runZ.regs_eq (by decide))
  have zS : u.regs side = atC.toNat := (get 19).trans (runZ.regs_eq (by decide))
  have zT : u.regs thick = (step.geometry.thick m.val).toNat := by
    rw [get 29, zThick, aEq]
  let incoming := step.geometry.cdIncoming m atC
  let b := u.set flag incoming.toNat
  have pickRun : ExecWithin w pick u b 3 :=
    pick_exec u atC (step.geometry.thick m.val) z0 ((get 31).trans zOne) zS zT oneFit
  have lookupView : b.comap high =
      NativePreparedCDRawLookup.fromAddressInitial T D H (desc + 2) incoming mem := by
    unfold b flag
    rw [Data.comap_set highInject, getHigh]
    apply Data.ext
    · funext i
      fin_cases i <;> rfl
    · exact memU
  obtain ⟨p, runP, _, pointer, _, memP⟩ :=
    NativePreparedCDRawLookup.exec_fromAddress N T a incoming (desc + 2) mem ordinalAt
      routeAt widthAt routeFit widthFit hiddenFit
  let y := p.extend high b
  have lookup : ExecWithin w (NativePreparedCDRawLookup.fromAddressCode.rename high) b y 19 :=
    (lookupView.symm ▸ runP).rename highInject
  have view : y.comap high = p := Data.comap_extend highInject p b
  exact ⟨y, zRun.seq (pickRun.seq lookup), memP,
    (congrFun (congrArg Data.regs view) _).trans pointer⟩

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep.NativePreparedCDPointer
