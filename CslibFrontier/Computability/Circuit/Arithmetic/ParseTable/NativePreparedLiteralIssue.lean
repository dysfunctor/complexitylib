/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.PhysicalLiteralIssue
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeBoundaryDescription
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.PhysicalLiteralIssue

/-! # Native literal issue from the accepted column's copied compressor words -/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.NativeBoundary

open WordRAM WordRAM.RegisterTrace WordRAM.RegisterTrace.Compiler
open Butterfly LiteralSlices Jobs WordEmitter CartierRow
open RecordWords.NativeLinked Real

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {h r v a H L : ℕ}

/-- Each native bucket issue reads the actual active copy, including the replacement
row and checked dense exponent. The original read-only issue code leaves all three
entry input spans intact. The sum of all literal runs has the charged short-clock bound. -/
theorem Prepared.issue_literals {n R t low ret : ℕ} {β : ℝ}
    (D : Stored r v) (param : ι ≃ Fin h) (i j : Index ι (Fin a) H)
    (m : ι → Fin (L + 1)) (P : WordRAM.DescriptionCopy.Append.Layout) (old mem : ℕ → ℕ)
    (ready : Prepared D param j i m P old mem)
    (pre post : List (Jobs.Instruction .exact 8))
    (hn : 16 ≤ n) (hR : 0 < R) (hβ : β ≤ 1) (hSize : P.activeWords ≤ R) :
    let w := ⌈20 * logb 2 ((n : ℝ) * R)⌉₊
    let U := ⌈(R : ℝ) * (n : ℝ) ^ (1 + β)⌉₊
    let height := laneBits (2 * U) low
    let S := 2 ^ low
    let M := P.activeWords
    let pad := 2 ^ (height + low) - (M + t)
    let p := pre ++ issueCode pre.length ret ++ post
    S ≤ U → M + t ≤ 2 * U → Fits w (P.output + M) →
    (∀ j, Fits w (mem j)) →
    ∃ (y : Layers.Lane height → Data 8) (ticks : Layers.Lane height → ℕ),
      (∀ l : Layers.Lane height,
        let x := literalInput mem P.output M w (l.val * S) S pad
        let first := cut pad M (l.val * S)
        let k := count pad M (l.val * S) S
        let words := fun a => (compressorWords D param i m)[a]?.getD 0
        Emission w p ⟨pre.length, x⟩ ⟨ret, y l⟩ (ticks l)
          ((payload words first w k).map Command.bit) ∧
        (y l).mem = mem ∧
        TorusEntryInput.Boxed (entrySources P) param i j (fun a => (m a).val) (y l).mem) ∧
      (∑ l, ticks l) ≤ (6 * w + 8) * R + 17 * (4 * U / S) := by
  intro w U height S M pad p hS hTime hEnd hMem
  obtain ⟨y, ticks, runs, budget⟩ :=
    border_literal_runs (src := P.output) (ret := ret) hn hR hβ hSize
      pre post mem hS hTime hEnd (fun j _ => hMem (P.output + j))
  refine ⟨y, ticks, ?_, budget⟩
  intro l x first k words
  obtain ⟨hrun, hm⟩ := runs l
  have hPay : payload mem (P.output + first) w k = payload words first w k := by
    unfold payload
    congr 1
    apply congrArg List.ofFn
    funext a
    apply congrArg (digits · w)
    change mem (P.output + first + a.val) = (compressorWords D param i m)[first + a.val]?.getD 0
    rw [Nat.add_assoc, ← ready.compressor]
    have hFirst : first + k ≤ M := end_le ..
    have ha := a.isLt
    unfold compressorView
    rw [ite_eq_left (show first + a.val < P.activeWords by omega)]
  exact ⟨hPay ▸ hrun, hm, hm.symm ▸ ready.entry⟩

end Cslib.Circuits.Arithmetic.ParseTable.NativeBoundary
