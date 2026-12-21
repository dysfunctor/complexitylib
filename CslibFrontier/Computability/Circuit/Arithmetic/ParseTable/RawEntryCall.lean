/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.EntryWordRAM
public import CslibFrontier.Computability.WordRAM.ExactMemoryWindow.BoolCall
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.RawEntry
public import CslibFrontier.Computability.WordRAM.ScratchInput
import CslibFrontier.Computability.WordRAM.Call

/-!
# Calling the exact raw torus evaluator

One fixed native block loads the caller's framed words into an independently
reserved window. It resets the evaluator registers, evaluates the query and
preserves the caller's memory outside the scratch interval. Both the copy and
the zero fill are charged in the instruction bound.
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable

open Cslib.WordRAM Turing.MultiTapeTM Cslib.Encoding ComputableInPolyTime

private theorem exists_rawTorusEntry_scratch_call :
    ∃ (r : ℕ) (code : Cslib.WordRAM.Code .exact (r + 2)) (out : Fin (r + 2)) (T L : ℕ → ℕ),
      PolynomiallyBounded T ∧ PolynomiallyBounded L ∧
      ∀ (a : RawTorusEntry) (U W b : ℕ) (x : Cslib.WordRAM.Data (r + 2)),
        let input := (encRawTorusEntry a).map Bool.toNat
        (encRawTorusEntry a).length ≤ U →
        Cslib.WordRAM.Fits W (b + L U) →
        x.regs Cslib.WordRAM.ExactMemoryWindow.base = b →
        (∀ j < L U, x.mem (b + j) = (Cslib.WordRAM.Data.init input : Cslib.WordRAM.Data r).mem j) →
        ∃ y, Cslib.WordRAM.ExecWithin W code x y (T U) ∧ y.regs out = a.accepts.toNat ∧
          ∀ j, j < b ∨ b + L U ≤ j → y.mem j = x.mem j := by
  obtain ⟨r, code, out, T, L, hT, hL, he⟩ :=
    computableInPolyTime_RawTorusEntry_accepts.exists_exactWordRAM_bool_window
  obtain ⟨c, d, hbound⟩ := exists_timeSpace_bound hT hL
  let limit := fun n : ℕ => c * (n + 1) ^ d
  have hlimit : PolynomiallyBounded limit := .of_forall_le c d fun _ => le_rfl
  refine ⟨r, code, out, limit, limit, hlimit, hlimit, ?_⟩
  intro a U W b x input hU hfit hbase hmem
  obtain ⟨ht, hl⟩ := hbound hU
  obtain ⟨y, hy, hout, hframe⟩ := he a W b x (hfit.of_le (Nat.add_le_add_left hl b)).le
    hbase (fun j hj => hmem j (hj.trans_le hl))
  exact ⟨y, hy.mono ht, hout, fun j hj =>
    hframe j (hj.imp_right ((Nat.add_le_add_left hl b).trans ·))⟩

/-- The evaluator's bank in the combined installer and evaluator. -/
abbrev torusEvaluatorBank (r : ℕ) : Fin (r + 2) → Fin (r + 2 + 8) :=
  Fin.castAdd 8

/-- The input installer's bank in the combined installer and evaluator. -/
abbrev torusInstallerBank (r : ℕ) : Fin 8 → Fin (r + 2 + 8) :=
  Fin.natAdd (r + 2)

/-- The copy, zero fill, reset and raw comparison form one actual exact-basis call.
The caller supplies the framed source, a separate fitting scratch window and its
size. No initial conditions on the scratch memory or the evaluator bank are needed. -/
theorem exists_rawTorusEntry_call_from_frame :
    ∃ (r : ℕ) (code : Code .exact (r + 2 + 8)) (out : Fin (r + 2 + 8)) (T L : ℕ → ℕ),
      PolynomiallyBounded T ∧ PolynomiallyBounded L ∧ (∀ U, U < L U) ∧
      ∀ (a : RawTorusEntry) (U W : ℕ) (x : Data (r + 2 + 8)),
        let input := (encRawTorusEntry a).map Bool.toNat
        let src := x.regs (torusInstallerBank r ScratchInput.source)
        let base := x.regs (torusInstallerBank r ScratchInput.dest)
        (encRawTorusEntry a).length ≤ U →
        x.regs (torusInstallerBank r ScratchInput.size) = L U →
        Fits W (src + input.length) → Fits W (base + L U) →
        (src + input.length < base ∨ base + L U ≤ src) →
        (∀ j ≤ input.length, x.mem (src + j) = (Data.init input : Data 8).mem j) →
        ∃ y, ExecWithin W code x y (9 * L U + 6 + T U) ∧ y.regs out = a.accepts.toNat ∧
          ∀ j, j < base ∨ base + L U ≤ j → y.mem j = x.mem j := by
  obtain ⟨r, calcCode, out, T, S, hT, hS, he⟩ := exists_rawTorusEntry_scratch_call
  let L (U : ℕ) := S U + U + 1
  let loader := torusInstallerBank r
  let eval := torusEvaluatorBank r
  let initBase : Code .exact (r + 2 + 8) :=
    .op (.copy (eval ExactMemoryWindow.base) (loader ScratchInput.dest))
  let p := (ScratchInput.program.rename loader).seq (initBase.seq (calcCode.rename eval))
  have hL : PolynomiallyBounded L := (hS.add PolynomiallyBounded.id).add (.const 1)
  refine ⟨r, p, eval out, T, L, hT, hL, ?_, ?_⟩
  · intro U
    dsimp [L]
    omega
  · intro a U W x input src base hU hsize hSrc hDst hsep hframe
    have hloader : Function.Injective loader := Fin.natAdd_injective 8 (r + 2)
    have heval : Function.Injective eval := Fin.castAdd_injective (r + 2) 8
    have hSmall : S U ≤ L U := by dsimp [L]; omega
    have hin : input.length < L U := by
      have hlen : input.length ≤ U := by simpa [input] using hU
      dsimp [L]
      omega
    have fits (v : ℕ) (hv : v ∈ input) : Fits W v := by
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp hv
      apply hDst.of_le
      cases b <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega
    have hsize' : (x.comap loader).regs ScratchInput.size = L U := hsize
    have hdest' : (x.comap loader).regs ScratchInput.dest = base := rfl
    have hsource' : (x.comap loader).regs ScratchInput.source = src := rfl
    have hloadMem : (x.comap loader).mem = x.mem := rfl
    obtain ⟨y, hy, hmem, -⟩ :=
      ExecWithin.rename_post (Q := fun y => y.mem = ScratchInput.installPrefix x.mem
        ((Data.init input : Data 8).mem) base (L U) ∧ y.regs ScratchInput.dest = base) hloader
        (by
          obtain ⟨a, ha, hm, hd, _⟩ := ScratchInput.exec (x.comap loader) input hSrc
              (by simpa only [hsize', hdest'] using hDst) fits (by simpa only [hsize'] using hin)
              (by simpa only [hsize', hdest', hsource'] using hsep) hframe
          refine ⟨a, ?_, ?_, ?_⟩
          · simpa only [hsize'] using ha
          · simpa only [hsize', hdest', hloadMem] using hm
          · simpa only [hdest'] using hd)
    obtain ⟨hm, hd⟩ := hmem
    change y.mem = ScratchInput.installPrefix x.mem ((Data.init input : Data 8).mem)
      base (L U) at hm
    change y.regs (loader ScratchInput.dest) = base at hd
    let z := y.set (eval ExactMemoryWindow.base) base
    have hz : ExecWithin W initBase y z 1 := by
      simpa only [initBase, z, hd] using (ExecWithin.copy (B := .exact) (w := W) (x := y)
        (d := eval ExactMemoryWindow.base) (s := loader ScratchInput.dest))
    have hzBase : ((z.comap eval).regs ExactMemoryWindow.base) = base := by simp [z, Data.comap]
    have hzMem (j : ℕ) (hj : j < S U) :
        (z.comap eval).mem (base + j) = (Data.init input : Data r).mem j := by
      change y.mem (base + j) = _
      rw [hm, ScratchInput.installPrefix_read (hj.trans_le hSmall)]
      rfl
    obtain ⟨v, hv, ⟨hout, hkeep⟩, -⟩ :=
      ExecWithin.rename_post (Q := fun v => v.regs out = a.accepts.toNat ∧
        ∀ j, j < base ∨ base + S U ≤ j → v.mem j = z.mem j) heval
        (he a U W base (z.comap eval) hU (hDst.of_le (Nat.add_le_add_left hSmall _))
          hzBase hzMem)
    have htime : 9 * L U + 5 + (1 + T U) ≤ 9 * L U + 6 + T U := by omega
    refine ⟨v, (hy.seq (hz.seq hv)).mono htime, hout, ?_⟩
    intro j hj
    have hkeep' : v.mem j = z.mem j :=
      hkeep j (hj.imp_right ((Nat.add_le_add_left hSmall base).trans ·))
    rw [hkeep']
    change y.mem j = x.mem j
    exact (congrFun hm j).trans (ScratchInput.installPrefix_outside hj)

end Cslib.Circuits.Arithmetic.ParseTable

end
