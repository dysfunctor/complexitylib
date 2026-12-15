/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeDiagonalSegmentCost
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeDiagonalWindowBounds
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeDiagonalWindowCost
import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeDiagonalGrowthBounds

/-! # Gather clock for a packed diagonal directory -/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob

open Cslib.WordRAM.Probe.NativeTraceCheck
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep

/-- Gathering reads the base and halo of a layout. It needs only their lengths. -/
structure GatherDirectoryBounds (inp : StaticRegionInput) (baseB haloB : ℕ) : Prop where
  base : ∀ l b, (eLocalJobBase (inp.baseObjs l b)).length ≤ baseB
  halos : ∀ l b, (inp.halos l b).length ≤ haloB

/-- The gather pays for the two copies of each directory payload and for the windows
read from the original coefficient computation. -/
def diagonalGatherBudget (outB r prefZeros deg qDir Rc baseMax haloMax windows : ℕ) : ℕ :=
  22 + 8 * outB + outB * 2 ^ r *
    (41 * prefZeros + 43 * r + 7 * (4 * baseMax + 2) + 16 * haloMax +
      (deg + deg) * (7 * qDir + 36) + 190) + 7 * (2 * Rc) + windows

/-- The tag in a packed header consists of the delimited static base, with two bits per bit. -/
theorem diagonal_base_tag_length (inp : StaticRegionInput) (lam : Fin inp.numLayouts)
    (b : Fin inp.outB) :
    ((packStaticRegion inp).baseEntries lam b).baseTagLen =
      4 * (eLocalJobBase (inp.baseObjs lam b)).length + 2 := by
  rw [packStaticRegion_baseTagLen, tagged_length, Cslib.Encoding.length_delimit]
  omega

/-- Uniform bound for the actual gather at any selected layout. The level used to serialize
its directory only has to have the correct dimensions. -/
theorem diagonal_gather_ticks_le (inp : StaticRegionInput) (lam : Fin inp.numLayouts)
    {deg : ℕ} (L : Level inp.outB deg inp.rVal)
    (dir : DirectoryTape.Rec inp.outB deg inp.rVal inp.qDir inp.Rc)
    (hPub : DirectoryTape.PubOK dir)
    (hpow : inp.twoPowR = 2 ^ inp.rVal)
    (wps : Fin inp.outB → BitString inp.rVal → List (Option FreeWindowParams))
    (baseMax haloMax windows : ℕ)
    (hBase : ∀ b, (eLocalJobBase (inp.baseObjs lam b)).length ≤ baseMax)
    (hHalo : ∀ b, (inp.halos lam b).length ≤ haloMax)
    (hRecv : inp.recvs lam = fun b => List.ofFn (levelArcEntry L b))
    (hWin : (∑ x : NumberedPosition inp.outB inp.rVal,
      ((wps x.1 x.2).map
        (diagonalWindowCost inp.wcfgTemplate.dSub1 inp.prefBits.length)).sum) ≤ windows) :
    let wFn (eIdx : ℕ) : ℕ :=
      if h : eIdx < inp.outB * deg * 2 ^ inp.rVal then
        DirectoryTape.width dir ((arcNumber inp.outB deg inp.rVal).symm ⟨eIdx, h⟩)
      else 0
    LocalDirectoryGather.totalTicks (packStaticRegion inp).gcfg (packStaticRegion inp).wcfg
      inp.prefBits.length hpow ((packStaticRegion inp).baseEntries lam)
      (inp.halos lam) (inp.recvs lam) wps wFn ≤
        diagonalGatherBudget inp.outB inp.rVal inp.prefZeros deg inp.qDir inp.Rc
          baseMax haloMax windows := by
  intro wFn
  have hTag : ∀ b, ((packStaticRegion inp).baseEntries lam b).baseTagLen ≤ 4 * baseMax + 2 := by
    intro b
    rw [diagonal_base_tag_length]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (hBase b)) _
  have hLen : ∀ b, (inp.recvs lam b).length ≤ deg + deg := by
    intro b
    rw [hRecv]
    exact List.length_ofFn.le
  refine (localDirectoryGather_totalTicks_le (packStaticRegion inp).gcfg
    (packStaticRegion inp).wcfg inp.prefBits.length hpow _ _ _ wps wFn _ _ _
    hTag hHalo hLen).trans ?_
  refine Nat.add_le_add (Nat.add_le_add le_rfl (Nat.mul_le_mul_left _ ?_)) hWin
  rw [hRecv]
  exact sum_levelArcEntry_width_le_two_mul_Rc L dir hPub

end Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob
