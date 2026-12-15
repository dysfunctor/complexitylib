/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeDiagonalStaticBounds

/-! # All serialized words of the diagonal verifier fit -/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob

open Cslib.WordRAM
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane
open RecordWords

attribute [local instance] degreeIndexFintype

variable {p₀ : ℕ} [Fact p₀.Prime]
  {K D F_e : Type} [Field K] [ScalarIndex K]
  [Fintype D] [DecidableEq D] [Field F_e] [Finite F_e] [CharP F_e p₀] [Algebra (ZMod p₀) F_e]
  {T : BlockTables K D} [IndexedTables T] {P : DiagonalMachines T}
  (X : DiagonalInstance (p₀ := p₀) P F_e)

/-- The selected seed has valid encodings and its Cartier computation fits the budget. -/
structure DiagonalInstance.EntryBounds (budget : ℕ) : Prop where
  height : 2 * X.H < 2 ^ X.wc
  dimension : X.a ≤ 2 ^ X.wc
  column : X.colL < 2 ^ X.wc
  index : X.I_e ≤ budget
  exponent : X.M_e ≤ budget
  basis : X.a ≤ budget
  bits : X.bits ≤ budget
  guesses : X.input.pinsGuess.length ≤ budget
  space : X.entrySpace ≤ budget
  time : X.entryTime ≤ budget

/-- Combine the register, window, field and directory bounds for the actual packed store. -/
theorem diagonal_static_fits {budget : ℕ} (room : X.tally.Room X.wc budget)
    (entry : X.EntryBounds budget)
    (ho : 0 < X.layout.outB) (hd : X.m.log2 ≤ X.wc)
    (hq : Fits X.wc (2 ^ X.layout.qDir)) (hh : Fits X.wc (2 ^ X.lanes))
    (hsrc : Fits X.wc (shiftedSource X.layout.tier3Base (X.k + 1) + X.layout.G))
    (har : Fits X.wc X.layout.arenaBase)
    (hbud : Fits X.wc (budget + 1)) :
    let inp := X.input
    ∀ {baseB seedB haloB recvB : ℕ},
    StaticDirectoryBounds inp X.wc baseB seedB haloB recvB →
    Fits X.wc (inp.topPtr + (packStaticRegion inp).rawWords.length) →
    (∀ x ∈ inp.wcfgTemplate.toList, Fits X.wc x) →
    (∀ x ∈ inp.initTab, Fits X.wc x) →
    (∀ e ∈ inp.stages, Fits X.wc e.1 ∧ Fits X.wc e.2) →
    (∀ e ∈ inp.argTbl, Fits X.wc (e.1 + e.2)) →
    (∀ e ∈ inp.gateTbl, Fits X.wc (e.1 + e.2)) →
    Fits X.wc (X.layout.tier3Base + inp.pinsBit.length +
      entryReservation inp.pinsGuess.length inp.sdN inp.uN inp.seU) →
    ∀ x ∈ (packStaticRegion inp).rawWords, Fits X.wc x := by
  intro inp baseB seedB haloB recvB dir hlenfit hw hi hst harg hgate hend
  have hca := har.of_le (X.layout.cBBase_le_widthBase.trans
    (X.layout.widthBase_le_tier3Base.trans X.layout.tier3Base_le_arenaBase))
  have ht : Fits X.wc X.tally.q :=
    hlenfit.of_le ((Nat.le_add_right ..).trans (inp.field_end room.field_end))
  have hfit := room.fits X.input hca
  rw [X.install_input] at hfit
  obtain ⟨hscalar, htable⟩ := hfit hlenfit ht
  have hb := hend.of_le (Nat.le_add_right ..)
  have hbl : inp.pinsBit.length = X.bits := X.pinsBit_length
  rw [hbl] at hb
  have pins := diagonal_pin_fits (b := X.b_e) (k := Nat.clog 2 p₀) X.layout
    (counterIndex (X.n * 2) X.sz X.n) X.axes
    (torusEntryAxis (k := F_e) (p := p₀) X.axes X.u X.S X.H X.I_e X.M_e X.seed X.seed (fun _ => 0))
    (publicTorusEntryOfGuesses X.axes X.B_e X.u X.S X.H X.W_e X.I_e X.M_e X.V_e X.seed X.seed
      (fun _ => 0) (fun _ _ _ => false) X.circuit (fun _ => false))
    rfl entry.index entry.exponent entry.basis hbud har hb
  have hpins : ∀ p ∈ inp.pinsGuess,
      Fits X.wc (GuessFrame.Loop.pinTag p) ∧ Fits X.wc (GuessFrame.Loop.pinArg p) := by
    dsimp only [inp, DiagonalInstance.input, diagonalStaticInput]
    exact pins.2
  refine packStaticRegion_mem_fits inp hlenfit (hbud.of_le (by omega)) room.field_end ?_
    hw hi hst hscalar htable ?_ ?_ pins.1 hpins dir.seedFits dir.haloFits dir.recvFits
  · have hr : X.layout.r ≤ X.lanes := by
      change X.r ≤ T.inputLanes X.r (X.k + 1)
      rw [T.inputLanes_eq]
      omega
    exact diagonal_header_fits X.layout X.wc (X.k + 1) X.lanes X.m.log2
      inp.oneCode inp.q inp.pinsBit.length
      inp.pinsGuess.length inp.sdN inp.uN inp.seU ho hr hd room.one_lt room.q_le hq hh
      hsrc har hend
  · exact fun e he => ⟨(harg e he).of_le (Nat.le_add_right ..),
      (harg e he).of_le (Nat.le_add_left ..)⟩
  · exact fun e he => ⟨(hgate e he).of_le (Nat.le_add_right ..),
      (hgate e he).of_le (Nat.le_add_left ..)⟩

end Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob
