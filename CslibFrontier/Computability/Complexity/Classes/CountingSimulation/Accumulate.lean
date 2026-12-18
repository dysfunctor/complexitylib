/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.GenericRAM.Native.IndexFold
public import CslibFrontier.Foundations.Data.Nat.ResidueSum
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolySpace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolySpace.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LinearSpaceArith
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation

/-!
# Streamed sums modulo a computed modulus

`Cslib.Complexity.CountingSimulation.modSum r modulus count c` adds the terms `r (c, 0)`, …,
`r (c, count c - 1)` to an accumulator one at a time, reducing modulo `modulus c` after each
addition. The terms are visited by the binary-index fold `Cslib.GenericRAM.IndexFold`, which keeps
only the index, the context `c` and the accumulator, so the workspace does not grow with the
number of terms.

This is the outer loop of the deterministic counting simulation of #1833: the context is the input
and the clock, the terms are the residues of the contractions of the networks of the movement
schedules, and the modulus is a power of two above the count being recovered
(`Nat.foldl_range_add_mod_eq_of_lt`).

The resource bound (`Cslib.Complexity.CountingSimulation.exists_computableInO_modSum`) is a native
multi-tape certificate: if the number of terms and the modulus are computable in polynomial time,
the terms lie below the modulus, and a certificate computes the term at every summed index within
time `R c` and space `Q c`, then the streamed sum is computable within time
`(count c + 1) * (poly + R c)` and space `poly + Q c`, for a polynomial in the encoded length of the
context. Neither `R` nor `Q` needs to be polynomial.

## Main definitions

* `Cslib.Complexity.CountingSimulation.modSumStep`: one round of the streamed sum.
* `Cslib.Complexity.CountingSimulation.modSum`: the streamed sum modulo the modulus.

## Main results

* `Cslib.Complexity.CountingSimulation.modSum_eq_sum_mod`: the streamed sum is the sum of the terms
  modulo the modulus.
* `Cslib.Complexity.CountingSimulation.exists_computableInO_modSum`: its time and space bounds.
* `Cslib.Complexity.CountingSimulation.computableInPolySpace_modSum`: polynomial-space closure
  for terms computable in polynomial space.
-/

public section

namespace Cslib.Complexity.CountingSimulation

open Turing.MultiTapeTM Cslib.GenericRAM

variable {C : Type}

/-- One round of the streamed sum at index `i`, with context `c` and accumulator `acc`:
below the number of terms, add the term and reduce modulo the modulus; otherwise leave the state
unchanged. -/
def modSumStep (r : C × ℕ → ℕ) (modulus count : C → ℕ) (p : ℕ × (C × ℕ)) : C × ℕ :=
  let ⟨i, c, acc⟩ := p
  if i < count c then (c, (acc + r (c, i)) % modulus c) else (c, acc)

/-- The terms `r (c, 0)`, …, `r (c, count c - 1)` summed one at a time from zero, reducing modulo
`modulus c` after each addition, by a streaming fold over a binary index. -/
def modSum (r : C × ℕ → ℕ) (modulus count : C → ℕ) (c : C) : ℕ :=
  let ⟨_, _, acc⟩ := IndexFold.run (modSumStep r modulus count) (count c) (c, 0)
  acc

variable {r : C × ℕ → ℕ} {modulus count : C → ℕ}

/-- The state of the streamed sum after `j ≤ count c` rounds: the index `j`, the unchanged context
and the residue of the first `j` terms. -/
theorem run_modSumStep {c : C} {j : ℕ} (hj : j ≤ count c) :
    IndexFold.run (modSumStep r modulus count) j (c, 0) =
      (j, (c, (List.range j).foldl (fun acc i => (acc + r (c, i)) % modulus c) 0)) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [IndexFold.run_succ, ih (by omega)]
    simp only [IndexFold.step, modSumStep, (show j < count c by omega), ↓reduceIte, List.range_succ,
      List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- **The streamed sum is the sum modulo the modulus.** -/
theorem modSum_eq_sum_mod (r : C × ℕ → ℕ) (modulus count : C → ℕ) (c : C) :
    modSum r modulus count c = (∑ i ∈ Finset.range (count c), r (c, i)) % modulus c := by
  rw [modSum, run_modSumStep le_rfl]
  simpa using Nat.foldl_range_add_mod (fun i => r (c, i)) (modulus c) 0 (count c)

private theorem foldl_add_mod_lt {f : ℕ → ℕ} {m : ℕ} (hm : 0 < m) (j : ℕ) :
    (List.range j).foldl (fun acc i => (acc + f i) % m) 0 < m := by
  cases j with
  | zero => exact hm
  | succ j => simpa [List.range_succ] using Nat.mod_lt _ hm

/-- Binary-counted modular accumulation preserves polynomial space, even when an individual
term takes superpolynomial time. The accumulator holds a single residue between calls. -/
theorem computableInPolySpace_modSum {encC : C ↪ List Bool}
    (hmodulus : ComputableInPolyTime modulus encC encNat)
    (hcount : ComputableInPolyTime count encC encNat)
    (hterm : ComputableInPolySpace r (encProd encC encNat) encNat)
    (hpos : ∀ c, 0 < modulus c) :
    ComputableInPolySpace (modSum r modulus count) encC encNat := by
  classical
  rcases isEmpty_or_nonempty C with he | h
  · exact (ComputableInPolySpace.of_polyTime (ComputableInPolyTime.const 0)).congr
      fun c => (he.false c).elim
  let := Classical.inhabited_of_nonempty h
  let step (c : C) (i acc : ℕ) := (acc + r (c, i)) % modulus c
  have hstep : ComputableInPolySpace (fun p : C × ℕ × ℕ => step p.1 p.2.1 p.2.2)
      (encProd encC (encProd encNat encNat)) encNat :=
    (ComputableInPolySpace.of_polyTime ComputableInPolyTime.binary_mod).comp
      (((ComputableInPolySpace.of_polyTime ComputableInPolyTime.binary_add).comp
        ((ComputableInPolySpace.of_polyTime (by polytime)).prod
          (hterm.comp (.of_polyTime (by polytime))))).prod (.of_polyTime (by polytime)))
  obtain ⟨hfold, hvalue⟩ := ComputableInPolySpace.natFold_spec hcount
    (.of_polyTime (ComputableInPolyTime.const 0)) hstep
    (fun c k acc => acc = (∑ i ∈ Finset.range k, r (c, i)) % modulus c)
    (fun _ => by simp) (fun c k acc _ h => by
      simp only [step, h, Finset.sum_range_succ, Nat.mod_add_mod])
    hmodulus.polyBounded_length (fun c k acc _ h =>
      length_encNat_mono (h ▸ Nat.mod_lt _ (hpos c)).le)
  exact hfold.congr fun c => (hvalue c).trans (modSum_eq_sum_mod ..).symm

/-- **Resource bound of the streamed sum.** Suppose the number of terms and the modulus are
computable in polynomial time, the modulus is positive, every summed term lies below it, and a
native certificate computes the terms within time `R c` and space `Q c` at the summed indices.
Then the streamed sum is computable within time `(count c + 1) * (a * (n + 1) ^ d + R c)` and space
`a * (n + 1) ^ d + Q c`, where `n` is the encoded length of the context and `a`, `d` are constants:
the workspace holds one binary index, the context and an accumulator below the modulus. -/
theorem exists_computableInO_modSum {encC : C ↪ List Bool}
    (hmodulus : ComputableInPolyTime modulus encC encNat)
    (hcount : ComputableInPolyTime count encC encNat)
    (cr : NativeCertificate r (encProd encC encNat) encNat)
    (hpos : ∀ c, 0 < modulus c) (hr : ∀ c i, i < count c → r (c, i) < modulus c)
    (R Q : C → ℕ) (hR : ∀ c i, i < count c → cr.time (c, i) ≤ R c)
    (hQ : ∀ c i, i < count c → cr.space (c, i) ≤ Q c) :
    ∃ a d : ℕ, ComputableInOWithOutput (modSum r modulus count) encC encNat
      (fun c => (count c + 1) * (a * ((encC c).length + 1) ^ d + R c))
      (fun c => a * ((encC c).length + 1) ^ d + Q c) := by
  -- The polynomial-time pieces of a round.
  have htest : ComputableInPolyTime (fun p : ℕ × (C × ℕ) => decide (p.1 < count p.2.1))
      (encProd encNat (encProd encC encNat)) encBool := by fun_prop
  have hno : ComputableInPolyTime (fun p : ℕ × (C × ℕ) => p.2)
      (encProd encNat (encProd encC encNat)) (encProd encC encNat) := by fun_prop
  have hswap : ComputableInPolyTime (fun p : ℕ × (C × ℕ) => (p.2.1, p.1))
      (encProd encNat (encProd encC encNat)) (encProd encC encNat) := by fun_prop
  have hpost : ComputableInPolyTime
      (fun q : (C × ℕ) × ℕ => (q.1.1, (q.1.2 + q.2) % modulus q.1.1))
      (encProd (encProd encC encNat) encNat) (encProd encC encNat) := by polytime
  have hinit : ComputableInPolyTime (fun c : C => (c, 0)) encC (encProd encC encNat) := by
    fun_prop
  -- The round: a test, then either evaluate `r` and update the accumulator, or keep the state.
  let yes : NativeCertificate
      (fun p : ℕ × (C × ℕ) => (p.2.1, (p.2.2 + r (p.2.1, p.1)) % modulus p.2.1))
      (encProd encNat (encProd encC encNat)) (encProd encC encNat) :=
    (NativeCertificate.ofPolyTime hpost).comp
      ((NativeCertificate.ofPolyTime hno).prod (cr.comp (NativeCertificate.ofPolyTime hswap)))
  let cstep : NativeCertificate (modSumStep r modulus count)
      (encProd encNat (encProd encC encNat)) (encProd encC encNat) :=
    (NativeCertificate.branch (NativeCertificate.ofPolyTime htest) yes
      (NativeCertificate.ofPolyTime hno)).congr fun p => by
        simp only [modSumStep, decide_eq_true_eq]
  -- Monotone polynomial bounds of the pieces.
  obtain ⟨pT, hpT, mT, bT⟩ := exists_mono_poly_cert htest
  obtain ⟨pN, hpN, mN, bN⟩ := exists_mono_poly_cert hno
  obtain ⟨pW, hpW, mW, bW⟩ := exists_mono_poly_cert hswap
  obtain ⟨pP, hpP, mP, bP⟩ := exists_mono_poly_cert hpost
  obtain ⟨pI, hpI, -, bI⟩ := exists_mono_poly_cert hinit
  obtain ⟨pK, hpK, -, bK⟩ := exists_mono_poly_cert hcount
  -- Sizes: the context, the modulus and the number of terms.
  set L : C → ℕ := fun c => (encC c).length with hL
  set lm : C → ℕ := fun c => (encNat (modulus c)).length with hlm
  set lk : C → ℕ := fun c => (encNat (count c)).length with hlk
  -- A state `(j, (c, acc))` with `j ≤ count c` and `acc < modulus c` has length at most `S c`; the
  -- input of `hpost` has length at most `S' c`; the accumulator pair at most `B c`.
  let S : C → ℕ := fun c => 2 * lk c + 2 * L c + lm c + 2
  let S' : C → ℕ := fun c => 4 * L c + 3 * lm c + 3
  let B : C → ℕ := fun c => 2 * L c + 1 + lm c
  let U : C → ℕ := fun c => pT (S c) + pN (S c) + pW (S c) + pP (S' c)
  have hstate (c : C) (j : ℕ) (hj : j ≤ count c) :
      (encProd encNat (encProd encC encNat)
        (IndexFold.run (modSumStep r modulus count) j (c, 0))).length ≤ S c := by
    rw [run_modSumStep hj]
    have hacc := length_encNat_mono (foldl_add_mod_lt (f := fun i => r (c, i)) (hpos c) j).le
    have hj' := length_encNat_mono hj
    enc_len [S, L, lm, lk] at hacc hj' ⊢
  -- One round costs at most `U c + R c` time and `U c + Q c` space.
  have hround (c : C) (j : ℕ) (hj : j ≤ count c) :
      cstep.time (IndexFold.run (modSumStep r modulus count) j (c, 0)) ≤ U c + R c ∧
        cstep.space (IndexFold.run (modSumStep r modulus count) j (c, 0)) ≤ U c + Q c := by
    have hs := hstate c j hj
    rw [run_modSumStep hj] at hs ⊢
    set acc := (List.range j).foldl (fun acc i => (acc + r (c, i)) % modulus c) 0
    simp only [cstep, yes, NativeCertificate.congr, NativeCertificate.branch_time,
      NativeCertificate.branch_space, NativeCertificate.prod_time, NativeCertificate.prod_space,
      NativeCertificate.comp_time, NativeCertificate.comp_space, Function.comp_apply]
    have hT := (bT (j, (c, acc))).imp (·.trans (mT hs)) (·.trans (mT hs))
    have hN := (bN (j, (c, acc))).imp (·.trans (mN hs)) (·.trans (mN hs))
    split_ifs with hlt
    · have hjc : j < count c := of_decide_eq_true hlt
      have hq : (encProd (encProd encC encNat) encNat ((c, acc), r (c, j))).length ≤ S' c := by
        have ha := length_encNat_mono (show acc < modulus c from foldl_add_mod_lt (hpos c) j).le
        have := length_encNat_mono (hr c j hjc).le
        enc_len [S', L, lm] at *
      have hW := (bW (j, (c, acc))).imp (·.trans (mW hs)) (·.trans (mW hs))
      have hP := (bP ((c, acc), r (c, j))).imp (·.trans (mP hq)) (·.trans (mP hq))
      have := hR c j hjc
      have := hQ c j hjc
      simp only [U]
      omega
    · simp only [U]
      omega
  have hacc_len (c : C) (j : ℕ) (hj : j ≤ count c) :
      (encProd encC encNat (IndexFold.run (modSumStep r modulus count) j (c, 0)).2).length ≤
        B c := by
    rw [run_modSumStep hj]
    have := length_encNat_mono (foldl_add_mod_lt (f := fun i => r (c, i)) (hpos c) j).le
    enc_len [B, L, lm] at this ⊢
  have hrun := IndexFold.computableInO (NativeCertificate.ofPolyTime hcount)
    (NativeCertificate.ofPolyTime hinit) cstep (fun c => U c + R c) (fun c => U c + Q c) B
    (fun c j hj => (hround c j hj).1) (fun c j hj => (hround c j hj).2) hacc_len
  have hout := (ComputableInOWithOutput.snd encC encNat).comp_linear
    ((ComputableInOWithOutput.snd encNat (encProd encC encNat)).comp_linear hrun)
  -- Collect the polynomial overhead.
  let V : C → ℕ := fun c => pK (L c) + (L c + pI (L c)) + 2 * (2 * lk c + 1 + B c) +
    2 * (lk c + 1) ^ 2 + (lk c + 1) + lk c + U c
  have hVp : PolyBounded L V := by growth_poly
  obtain ⟨a, d, hV⟩ := hVp.exists_le
  refine ⟨a, d, (hout.mono_le (fun c => ?_) fun c => ?_).of_enc_eq fun c => rfl⟩
  · have hK := (bK c).1
    have hI := (bI c).1
    have hVc := hV c
    have hmul := Nat.le_mul_of_pos_left (V c + R c) (Nat.succ_pos (count c))
    have hmono : (count c + 1) * (V c + R c) ≤ (count c + 1) * (a * (L c + 1) ^ d + R c) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add_right hVc _)
    simp only [V, L, lk] at hK hI hVc hmul hmono ⊢
    nlinarith
  · have hK := (bK c).2
    have hI := (bI c).2
    have hVc := hV c
    simp only [V, L, lk] at hK hI hVc ⊢
    omega

end Cslib.Complexity.CountingSimulation
