/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.BitString
public import CslibFrontier.Computability.Probabilistic.Sampling
public import CslibFrontier.Languages.Probabilistic.BitString.UniformBits
public import CslibFrontier.Languages.Probabilistic.Repeat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds

/-!
# Uniform fixed-width bit strings in strict polynomial time

A uniform `BitString k`, written as its bit list `encBitString k`, is sampled exactly by `k` fair
coins (`BitString.sampleList`). So the typed sampler `ProbComp.uniform (BitString (k a))` is
uniform strict PPT whenever the width `k a` is computable in polynomial time in unary.

## Main results

* `Turing.MultiTapeTM.ComputableInPolyTime.uniformBitString`: the typed uniform sampler of
  `BitString (k a)` is uniform strict PPT.
* `Turing.MultiTapeTM.ComputableInPolyTime.uniformBits`: the single-draw bit-list sampler
  `Cslib.BitString.uniformBits (n a)` is uniform strict PPT.
* `Turing.MultiTapeTM.length_encList_of_mem_replicate_uniformBits`: encoded list length bound for
  `OracleComp.replicate k (uniformBits c)`.
-/

public section

open Cslib Cslib.Probability

/-- **Uniform fixed-width bit strings are strict PPT**: for a width `k a` computable in polynomial
time in unary, sampling a uniform `BitString (k a)` and writing its bit list is uniform strict
PPT. -/
theorem Turing.MultiTapeTM.ComputableInPolyTime.uniformBitString {α : Type}
    {input : α ↪ List Bool} {k : α → ℕ} (hk : ComputableInPolyTime k input encUnary) :
    IsPPTOn input encBits fun a => encBitString (k a) <$> ProbComp.uniform (BitString (k a)) :=
  hk.sampleList.congr fun a => by
    rw [BitString.eval_sampleList, ProbComp.eval_map, ProbComp.eval_uniform]
    rfl

/-- **Single-draw uniform bit-list words are strict PPT**: for a width `n a` computable in
polynomial time in unary, `Cslib.BitString.uniformBits (n a)` is uniform strict PPT. -/
@[fun_prop]
theorem Turing.MultiTapeTM.ComputableInPolyTime.uniformBits {α : Type}
    {input : α ↪ List Bool} {n : α → ℕ} (hn : ComputableInPolyTime n input encUnary) :
    IsPPTOn input encBits fun a => BitString.uniformBits (n a) :=
  hn.sampleList.congr fun a => by
    rw [BitString.eval_sampleList, BitString.eval_uniformBits]

/-- A list of `k` samples from `uniformBits c` encodes in at most `k * (2 * c + 1)` bits. -/
theorem Turing.MultiTapeTM.length_encList_of_mem_replicate_uniformBits {k c : ℕ}
    {es : List (List Bool)}
    (hes : es ∈ (ProbComp.eval (OracleComp.replicate k (BitString.uniformBits c))).support) :
    (encList encBits es).length ≤ k * (2 * c + 1) := by
  rw [ProbComp.mem_support_replicate_iff] at hes
  exact length_encList_le_mul encBits hes.1.le fun e he =>
    (BitString.length_of_mem_support_uniformList (BitString.eval_uniformBits c ▸ hes.2 e he)).le
