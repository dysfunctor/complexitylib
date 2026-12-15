/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeDiagonalHeaderFits
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeDiagonalPublicBounds
import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeDiagonalAgreement
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeLocalPublicAdmission

/-! # Static data of the concrete diagonal verifier -/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob

open Cslib.WordRAM
open Cslib.Circuits.Frontier.ShrinkPacking Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane
open Cslib.Circuits.Frontier.ShrinkPacking.Recipe
open Turing.MultiTapeTM.Universal
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.BlockTables

/-- The data stored at every layout obey uniform size and address bounds. -/
structure StaticDirectoryBounds (inp : StaticRegionInput) (wc baseB seedB haloB recvB : ℕ) :
    Prop extends GatherDirectoryBounds inp baseB haloB where
  seeds : ∀ l b, (inp.seeds l b).length ≤ seedB
  recvs : ∀ l b, (inp.recvs l b).length ≤ recvB
  seedFits : ∀ l b, ∀ p ∈ inp.seeds l b, Fits wc p.1 ∧ Fits wc p.2
  haloFits : ∀ l b, ∀ p ∈ inp.halos l b,
    let (offset, mask, stride) := p
    Fits wc offset ∧ Fits wc mask ∧ Fits wc stride
  recvFits : ∀ l b, ∀ p ∈ inp.recvs l b, Fits wc p.1 ∧ Fits wc p.2

variable {p₀ : ℕ} [Fact p₀.Prime]
  {K D F_e : Type} [Field K] [ScalarIndex K]
  [Fintype D] [DecidableEq D] [Field F_e] [Finite F_e] [CharP F_e p₀] [Algebra (ZMod p₀) F_e]
  {T : BlockTables K D} [IndexedTables T] {P : DiagonalMachines T}
  (X : DiagonalInstance (p₀ := p₀) P F_e)

theorem diagonal_prefix_length {n a H sz : ℕ} (R colL w clock : ℕ) (L : DiagonalLayout)
    (rAdm rCartier : ℕ) (hn : Fits (w + 1) n) (ht : Fits (w + 1) clock)
    (ha : Fits (w + 1) L.adviceLen) (hR : Fits (w + 1) R) (hs : Fits (w + 1) sz)
    (hreg : ∀ j, Fits (w + 1) (diagonalStartRegs rAdm rCartier (w + 1) a H colL L j)) :
    (freeWindowConstPrefix w n clock 0 (diagonalOrigStartRow rAdm rCartier (w + 1) a H colL L)
      L.adviceLen R sz (w + 1)).length ≤
      diagonalPrefixBudget (LocalGuardTail.totalRegs rAdm rCartier) (w + 1) := by
  have hb : ∀ {x}, Fits (w + 1) x → x.bits.length ≤ (w + 1) + 1 := by
    intro x hx
    rw [Nat.size_eq_bits_len]
    exact Nat.le.step (Nat.size_le.mpr hx)
  have hrow := diagonalOrigStartRow_bits hreg
  have hlen : (diagonalOrigStartRow rAdm rCartier (w + 1) a H colL L).length =
      LocalGuardTail.totalRegs rAdm rCartier + 2 := List.length_ofFn
  refine (freeWindowConstPrefix_length_le w n clock 0 _ _ _ _ (w + 1) ((w + 1) + 1) (hb hn)
    (hb ht) (hb (Nat.two_pow_pos _)) (hb ha) (hb hR) (hb hs)
    (fun x hx => Nat.le.step (hrow x hx))).trans ?_
  rw [hlen]
  unfold diagonalPrefixBudget
  omega

/-- All layouts can be serialized using the template network, before any target is chosen. -/
theorem diagonal_static_directory (hdrBound : ℕ)
    (hh : X.lanes ≤ X.wc + 1) (hlow : X.low ≤ X.wc + 1) (hk : X.kBus ≤ X.wc + 5)
    (hclk : X.clockC.size ≤ X.wc + 1) (hadv : X.mLit.size ≤ X.wc + 1)
    (hc : (Cslib.Encoding.delimit (eDesc X.checker)).length ≤ hdrBound)
    (hp : (Cslib.Encoding.delimit (eDesc X.innerProcessor)).length ≤ hdrBound)
    (hG : Fits X.wc X.layout.G)
    (hH : Fits X.wc (2 ^ X.lanes))
    (he : Fits X.wc X.layout.E) :
    let inp := X.input
    StaticDirectoryBounds inp X.wc
      (diagonalBaseLength T (X.k + 1) X.Wd (clockRoot X.m) X.m X.padded X.layout.qDir X.wc hdrBound)
      (BinaryLane.divisor T.degrees ^ (X.k + 1)) (unionLengthBound T (X.k + 1) X.Wd)
      (T.degree + T.degree) := by
  intro inp
  have hr : Fits X.wc (2 ^ X.r) := hH.of_le (Nat.pow_le_pow_right (by decide)
    (by unfold DiagonalInstance.lanes; rw [T.inputLanes_eq]; omega))
  let plan := X.plan
  let pick := pickPlanIndex T P.v X.hhigh X.template.width
  let lam := fun l => (plan.paths (pick l)).layouts
  have hs := fun l b => diagonal_seed_entries P.v X.expansion.fixed X.wc hH
    (BitString.lsbValue (layoutBits (lam l))) b
  have hha := diagonal_halo_entries P.v P.eD X.hhigh X.Wd X.wc hG hr
  have hre := fun l => diagonal_recv_entries (plan.final (pick l)) X.wc he hr
  exact ⟨⟨fun l b => (diagonal_base_bounds P.v P.eD X.expansion.fixed X.checker X.innerProcessor
      X.Wd (clockRoot X.m) X.m X.padded X.layout.qDir X.low X.clockC X.kBus X.wc X.mLit hdrBound
      X.startRow (paddedButterflyWidth_le X.Wd) hh hlow hk hclk hadv hc hp (lam l) b).1,
      fun _ b => (hha b).1⟩, fun l b => (hs l b).1, fun l b => (hre l b).1,
    fun l b => (hs l b).2, fun _ b => (hha b).2, fun l b => (hre l b).2⟩

/-- The static store uses at most the padding chosen before the verifier sees a target. -/
theorem diagonal_static_length {C e hdrBound c_loc d_loc budget : ℕ}
    (room : X.tally.Room X.wc budget) (s : X.AtScale C e hdrBound c_loc d_loc budget) :
    let inp := X.input
    let rV := P.registerCount
    StaticDirectoryBounds inp X.wc
      (diagonalBaseLength T (X.k + 1) X.Wd (clockRoot X.m) X.m X.padded X.layout.qDir X.wc hdrBound)
      (BinaryLane.divisor T.degrees ^ (X.k + 1)) (unionLengthBound T (X.k + 1) X.Wd)
      (T.degree + T.degree) →
    inp.argTbl.length ≤ X.wc → inp.gateTbl.length ≤ X.wc →
    inp.prefBits.length ≤ diagonalPrefixBudget rV X.wc →
    inp.pinsBit.length ≤ budget → inp.pinsGuess.length ≤ budget →
    (packStaticRegion inp).rawWords.length ≤ X.pad := by
  intro inp rV dir harg hgate hpref hbit hguess
  let stages := (X.k + 1) * T.degrees.length
  let card := ScalarIndex.size K
  have hinit : inp.initTab.length ≤ rV := by
    simp only [inp, diagonalStaticInput, List.length_ofFn]
    unfold rV DiagonalMachines.registerCount LocalGuardTail.totalRegs LocalGuardTail.qRegs
      AdmissionAndDirectory.regs AdmissionAndDirectory.lowSize
    omega
  have hst : inp.stages.length ≤ stages :=
    (length_iterationLayoutStages T X.r _ (X.k + 1) _ _ _).le
  have hsc : inp.scalars.length ≤ card + budget := by
    simp only [inp, diagonalStaticInput]
    exact room.scalar_length _ _ _
  have hfield : inp.fieldTbl.length ≤ 2 * card * card + card + budget := room.table_length
  refine (packStaticRegion_length_le inp hinit hst hsc hfield harg hgate hpref hbit hguess
    dir.base dir.seeds dir.halos dir.recvs s.layout.tables).trans (le_trans ?_ s.layout.header)
  dsimp only [rV, card]
  omega

end Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob
