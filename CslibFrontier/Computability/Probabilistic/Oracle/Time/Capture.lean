/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.Oracle.Time
public import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.Oracle.Normalization
import Mathlib.Tactic.Linarith

/-!
# Keeping a separate input word in explicit oracle time

A machine copies a framed word, runs the interactive phase on its own prepared input, then runs
a deterministic continuation on the copied word and the phase result. The clock charges the size
of the large copied word during preparation and postprocessing. The interactive polynomial
depends only on the prepared input.
-/

public section

namespace Cslib.Probability

open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapePTM

/-- Run a strict polynomial-time interactive phase on `prepare a`, keep a framed word
`keep a` for its deterministic continuation, and charge each operation at its actual input.
`read` bounds the preparation and copying costs. `finish` bounds the time of the
postprocessor on every result which the interactive phase can produce. -/
theorem IsOraclePPTOn.exists_time_map_with_retained {α β γ σ δ Operation : Type}
    [DecidableEq Operation] {input : α ↪ List Bool} {frame : σ ↪ List Bool}
    {small : β ↪ List Bool} {result : γ ↪ List Bool} {output : δ ↪ List Bool}
    {prepare : α → β} {keep : α → σ} {post : σ × γ → δ}
    {prog : β → FunctionOracleComp Operation γ} {read finish : α → ℕ} {T S : σ × γ → ℕ}
    (hp : IsOraclePPTOn small result prog)
    (hprepare : ComputableInOWithOutput prepare input small read read)
    (hkeep : ComputableInOWithOutput (fun a => delimit (frame (keep a))) input encBits read read)
    (hpost : ComputableInOWithOutput post (encProd frame result) output T S)
    (hfinish : ∀ a (State : Type) (oracle : Operation × List Bool → StateT State PMF (List Bool))
      (s : State), ∀ z ∈ (ProbOracleComp.runWith oracle (prog (prepare a)) s).support,
        T (keep a, z.1) ≤ finish a) :
    ∃ c d, ComputesOracleInTimeOn input output
      (fun a => c * (read a + ((small (prepare a)).length + 1) ^ d + finish a + 1))
      (fun a => (fun b => post (keep a, b)) <$> prog (prepare a)) := by
  obtain ⟨c₀, d, ht⟩ := hp.oraclePhase.exists_tidy_clock
  obtain ⟨c, hops, k, Q, hq, M, hM⟩ := ht.map_with_retained hprepare hkeep hpost hfinish
  have hm : ComputesOracleInTimeOn input output
      (fun a => c * (read a + c₀ * ((small (prepare a)).length + 1) ^ d + finish a + 1))
      (fun a => (fun b => post (keep a, b)) <$> prog (prepare a)) :=
    ⟨hops, k, Q, hq, M, fun a State oracle s =>
      ⟨((hM a).runOracle oracle s).symm,
        ((hM a) []).halted oracle s (M.initialConfig (input a))
          (Cfg.init_eq_wordsCfg M.initial (input a)) (fun _ => rfl)⟩⟩
  refine ⟨c * (c₀ + 1), d, hm.mono fun a => ?_⟩
  rw [Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  nlinarith [Nat.zero_le (c₀ * (read a + finish a + 1)),
    Nat.zero_le (((small (prepare a)).length + 1) ^ d)]

end Cslib.Probability
