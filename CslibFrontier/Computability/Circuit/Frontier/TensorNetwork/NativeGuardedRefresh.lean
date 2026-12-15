/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeRefreshGraphAdmission
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeCheckedChoice
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeRefreshShape
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeRefreshGraphAdmission
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeOrderedAssembly

/-!
# Guarded refresh admission on a decoded terminal graph

A rejected shrinking prefix skips refresh admission. On success the refresh checker reads
the numbered widths and routes published by the prefix and decides the dependent pair decoder.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.RefreshNumbering.NativeGraphAdmission

open WordRAM PortRefresh RotationMap ShrinkVertexStep NativeIndexedPayload PlacementTable
open BundlePlan BundlePlan.NativeRegionAdmission

/-- The demand-table cursor starts at zero in the refresh bank. -/
abbrev zero : Fin 114 := Fin.castAdd 68 (Fin.natAdd 27 (0 : Fin 19))

/-- The refresh-checker row can be generated before loading the graph or the candidate. -/
theorem initial_regs (T : NativeRegionScan.Arrays) (n p r B s d C edges W raw copies old : ℕ)
    (rate : ℚ) (mem : ℕ → ℕ) :
    (initial T n p r B s d C edges W raw copies old rate mem).regs =
      (initial T n p r B s d C edges W raw copies old rate (fun _ => 0)).regs := by rfl

/-- Attach the refresh checker to any producer of the selected terminal graph. -/
@[expose] def guarded {k : ℕ} (first : Code .exact k) (flag : Fin k) (p B : ℕ)
    (bound : (RefreshTie (Fin (2 ^ p)) → Fin (B + 1)) → ℕ) : Code .exact (k + 114) :=
  NativeCheckedChoice.code first flag (code p B bound) zero result

/-- The refresh image uses the publicly numbered region and port-edge product. -/
@[expose] def rawWords {D : Type} [Fintype D] (n p r : ℕ) (e : D ≃ Fin (Fintype.card D))
    (raw : ℕ) (mem : ℕ → ℕ) (x : Fin n × BitString r) (j : Fin (2 ^ p) × D) : ℕ :=
  mem (raw + (regionIndex n r x).val * (2 ^ p * Fintype.card D) + (arcOrder e j).val)

/-- The result equals the paired decoder on every input, and the check preserves every
word through the terminal graph on both branches. -/
theorem after_prefix {n p r B s degree C k w t : ℕ} {K D I Tape : Type} [Field K] [Fintype D]
    {G : RotationMap (Fin (2 ^ p)) D} {rate : ℚ}
    {table : (z : RefreshTie (Fin (2 ^ p)) → Fin (B + 1)) →
      RefreshTable G (fun a => s * (z a).val) K}
    {L : I → Level n (2 ^ p) (p + r)} (N : (i : I) → (L i).Network K) {J : I → Type}
    (idx : ∀ i, (plan (L i) (N i)).RawIndex table degree rate C (J i))
    (e : D ≃ Fin (Fintype.card D)) (T : NativeRegionScan.Arrays) (old raw copies W : ℕ)
    (a : SelectionDecoder Tape I) (tape : Tape) {first : Code .exact k} (flag : Fin k)
    {x y : Data k} (run : ExecWithin w first x y t)
    (bit : y.regs flag = (a.read tape).isSome.toNat)
    (widthAt : ∀ i, a.read tape = some i → ∀ b, y.mem (T.width + (arcNumber _ _ _ b).val) =
      (N i).width b)
    (routeAt : ∀ i, a.read tape = some i → ∀ b, y.mem (T.route + (arcNumber _ _ _ b).val) =
      (arcNumber _ _ _ ((L i).route b)).val)
    (rawAt : ∀ region edge, rawWords n p r e raw y.mem region edge =
      rawWords n p r e raw x.mem region edge)
    (graph : NativeRegionScan.Layout T (n * 2 ^ p * 2 ^ (p + r)))
    (payload : raw + (n * 2 ^ r) * (2 ^ p * Fintype.card D) ≤ T.maxima)
    (maxEnd : T.maxima + n * 2 ^ r ≤ copies) (copyEnd : copies + n * 2 ^ r ≤ old)
    (bound : ∀ i b, (N i).width b ≤ W) (degreePos : 0 < degree) (den : s * B ≠ 0)
    (valueFit : Fits w (W + 1))
    (cap : NativeTableAdmission.Capacity w (2 ^ p) (Fintype.card D) degree B s C (W + 1)
      (old + (n * 2 ^ r) * (2 * (2 ^ p * 2 ^ p)))
      (raw + (n * 2 ^ r) * (2 ^ p * Fintype.card D)) W (Finset.univ.sup fun z => (table z).bound)
      rate) :
    let regs := (initial T n p r B s degree C (Fintype.card D) W raw copies old rate x.mem).regs
    let whole := (a.pair fun i => SelectionDecoder.refresh (idx i)).read
      (tape, rawWords n p r e raw x.mem)
    ∃ z, ExecWithin w (guarded first flag p B (fun dir => (table dir).bound))
        (NativeOrdered.banks x regs) z
        (t + (if (a.read tape).isSome then time n p r B (Fintype.card D) + 2 else 3)) ∧
      z.regs (flag.castAdd 114) = whole.isSome.toNat ∧
      ∀ addr, addr < T.maxima ∨ old + 2 * (n * 2 ^ p * 2 ^ (p + r)) ≤ addr →
        z.mem addr = y.mem addr := by
  intro regs whole
  let words := rawWords n p r e raw x.mem
  let tail (i : I) := ((SelectionDecoder.refresh (idx i)).read words).map (Sigma.mk i)
  let frame (_ : I) (z : Data 114) := ∀ addr,
    addr < T.maxima ∨ old + 2 * (n * 2 ^ p * 2 ^ (p + r)) ≤ addr → z.mem addr = y.mem addr
  have ref : regs zero = 0 := by
    simp only [regs, initial, zero, NativeOrdered.banks, Fin.append_left, Fin.append_right]
    rfl
  obtain ⟨z, both, verdict, skip, ran⟩ := NativeCheckedChoice.exec flag zero result regs run ref
    (a.read tape) tail bit frame (by
      intro i hi
      obtain ⟨v, checked, ans, kept⟩ := exec (idx i) e T old raw copies W y.mem words
        (widthAt i hi) (routeAt i hi) rawAt graph payload maxEnd copyEnd (bound i) degreePos
        den valueFit cap
      exact ⟨v, checked, by simpa only [tail, Option.isSome_map] using ans, kept⟩)
  refine ⟨z, both, verdict, ?_⟩
  cases head : a.read tape with
  | none => exact fun addr _ => congrFun (skip head) addr
  | some i => exact ran i head

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.RefreshNumbering.NativeGraphAdmission
