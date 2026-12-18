/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.PrivateWeight
public import CslibFrontier.Computability.WordRAM.Trace.BinaryJobs
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Counting
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Foundations.Data.BitString.Enumeration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Counting.ClockedVerifier
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimePrimitives

/-!
# One private processor for a polynomial-time verdict

A job of some type `α` is encoded by `enc` and asks for `len a` guessed bits. A Boolean verdict
`f` on a job and a guess, computable in polynomial time, gives one fixed signed processor: its
completion weight on the encoded job is the number of accepted guesses, as soon as the private
clock has room for a fixed polynomial in the length of the job and the number of guessed bits.
The counting step uses the output permutation of a binary machine at its native clock.
Padding to the private clock preserves that count.

## Main results

* `privateWeight_singleton_eq_card`: a binary machine counts accepted guesses on one job.
* `exists_processor_of_polyTime_onLength`: the verdict needs to be computed only on guesses of
  the right length.
* `exists_processor_of_polyTime`: the same, for a verdict computed on every pair.
* `privateWeight_polyJobs`: the weight of one job per vertex is the product of the counts.
-/

public section

open Turing.SignedReplay.PrivateBatch

namespace Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.NativeWeightedBucket

open Cslib.WordRAM.RegisterTrace.BinaryChoice
open Turing Turing.MultiTapeTM Turing.MultiTapeTM.Universal Turing.MultiTapeMachine

/-- A binary counting machine with one output per guess gives the completion weight of its
input word, also at the padded private clock. -/
theorem privateWeight_singleton_eq_card {k hidden : ℕ} {Q : Type} [Fintype Q]
    (M : MultiTapeCTM k Bool Q) (e : Q ↪ ℕ)
    (binary : ∀ q i w, (M.tr q i w Empty.elim).length ≤ 2)
    (n nativeTicks : ℕ) (input : List Bool)
    (test : List Bool → Bool) (valid : BitString hidden → Prop)
    (testExact : ∀ tape, test (List.ofFn tape) = true ↔ valid tape)
    (room : nativeTicks ≤ n ^ 20)
    (halts : M.HaltsWithin nativeTicks (M.initialConfig input).tapes)
    (outputs : ((M.runList nativeTicks (M.initialConfig input).tapes).map Cfg.output).Perm
      ((Cslib.BitString.enumList hidden).map fun tape => if test tape then [true] else [])) :
    privateWeight n (Signed.descCounting e M) [input] =
      (Nat.card {tape : BitString hidden // valid tape} : ℤ) := by
  classical
  let start := (M.initialConfig input).tapes
  have padded : M.runList (n ^ 20) start = M.runList nativeTicks start := by
    have h := M.runList_add_of_halted nativeTicks (n ^ 20 - nativeTicks) start
      (fun y hy => halts.halted_of_mem_runList hy)
    rwa [Nat.add_sub_of_le room] at h
  rw [privateWeight_singleton, Signed.count_accepting_descCounting e M binary]
  congr 1
  rw [MultiTapeCTM.acceptCount, ← M.countP_runList, padded]
  have acceptOutput :
      (M.runList nativeTicks start).countP (fun c => c.state.isNone && c.output == [true]) =
      ((M.runList nativeTicks start).map Cfg.output).countP (· == [true]) := by
    rw [List.countP_map]
    apply List.countP_congr
    intro c present
    have stopped : c.state = none := halts.halted_of_mem_runList present
    simp [stopped]
  rw [acceptOutput, outputs.countP_eq, List.countP_map]
  have outputsCount : (Cslib.BitString.enumList hidden).countP
      (fun tape => (if test tape then [true] else []) == [true]) =
      (Cslib.BitString.enumList hidden).countP test := by
    apply List.countP_congr
    intro tape _
    cases test tape <;> rfl
  change (Cslib.BitString.enumList hidden).countP
    (fun tape => (if test tape then [true] else []) == [true]) = _
  rw [outputsCount, Cslib.BitString.countP_enumList, Nat.card_eq_fintype_card,
    Fintype.card_subtype]
  congr 1
  ext tape
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact testExact tape

variable {α : Type}

/-- A bound with exponent at most `D` on a size below `m` is a bound at exponent `D`. -/
private theorem le_mul_pow_of_le {x c e D s m : ℕ} (hx : x ≤ c * (s + 1) ^ e) (hs : s + 1 ≤ m)
    (he : e ≤ D) : x ≤ c * m ^ D := by
  have pos : 1 ≤ m := le_trans (Nat.succ_le_succ (Nat.zero_le _)) hs
  exact hx.trans (Nat.mul_le_mul_left c
    ((Nat.pow_le_pow_left hs e).trans (Nat.pow_le_pow_right pos he)))

/-- **A polynomial-time verdict on guesses of the right length is one signed processor.** Let
the number of guessed bits of a job be computable in polynomial time, in unary, and let the
verdict be computable in polynomial time on the pairs of a job and a guess of that length. Then
one fixed signed description, with a constant and a degree, has on every job whose private
clock has room for the constant times the degree-th power of its size a completion weight equal
to the number of accepted guesses. -/
theorem exists_processor_of_polyTime_onLength (enc : α ↪ List Bool) (len : α → ℕ)
    (hlen : Turing.MultiTapeTM.ComputableInPolyTime len enc encUnary) (f : α × List Bool → Bool)
    (hf : Turing.MultiTapeTM.ComputableInPolyTime (f ∘ Subtype.val)
      ((Function.Embedding.subtype fun p : α × List Bool => p.2.length = len p.1).trans
        (encProd enc encBits)) encBool) :
    ∃ (c d : ℕ) (P : Desc), Signed.valid P ∧ ∀ (a : α) (n : ℕ),
      c * ((enc a).length + len a + 1) ^ d ≤ n ^ 20 →
        privateWeight n P [enc a] =
          (Nat.card {tape : BitString (len a) // f (a, List.ofFn tape)} : ℤ) := by
  classical
  obtain ⟨Tl, Sl, hTl, -, hlenO⟩ := hlen.exists_computableInO
  have hout : Turing.MultiTapeTM.ComputableInPolyTime
      (fun b : Bool => if b then [true] else ([] : List Bool)) encBool encBits :=
    Turing.MultiTapeTM.ComputableInPolyTime.of_finite _
  obtain ⟨TV, SV, hTV, -, hverify⟩ := (hout.comp hf).exists_computableInO
  obtain ⟨cl, dl, hl⟩ := hTl.exists_le
  obtain ⟨cv, dv, hv⟩ := hTV.exists_le
  let budget (a : α) := cv * (2 * (enc a).length + 1 + len a + 1) ^ dv
  have hbudget :
      ∀ x : {p : α × List Bool // p.2.length = len p.1}, TV x ≤ budget x.val.1 := by
    intro x
    have h := hv x
    simp only [Function.Embedding.trans_apply, Function.Embedding.coe_subtype, length_encProd,
      encBits_apply, x.property] at h
    exact h
  obtain ⟨K, tapes, Q, finite, machine, clock, binary, _, bound, behaved⟩ :=
    Turing.MultiTapeCTM.exists_verifier_machine_onLength_bigO enc len Tl Sl
      (by obtain ⟨c, hc, _⟩ := hlenO; exact ⟨c, hc⟩)
      (fun p => if f p then [true] else []) TV SV
      (by obtain ⟨c, hc, _⟩ := hverify; exact ⟨c, hc⟩) budget hbudget
  let : Fintype Q := Fintype.ofFinite Q
  let states : Q ↪ ℕ := (Fintype.equivFin Q).toEmbedding.trans Fin.valEmbedding
  refine ⟨K * (cl + 1 + cv * 2 ^ dv), dl + dv + 1, Signed.descCounting states machine,
    Signed.valid_descCounting states machine binary, fun a n room => ?_⟩
  obtain ⟨halted, output⟩ := behaved a
  refine privateWeight_singleton_eq_card machine states binary n (clock a) (enc a)
    (fun word => f (a, word)) (fun tape => f (a, List.ofFn tape) = true)
    (fun _ => Iff.rfl) ?_ halted output
  refine (bound a).trans (le_trans ?_ room)
  let m := (enc a).length + len a + 1
  have one : 1 ≤ m := Nat.succ_le_succ (Nat.zero_le _)
  have time : Tl a ≤ cl * m ^ (dl + dv + 1) :=
    le_mul_pow_of_le (hl a) (by omega) (by omega)
  have size : (enc a).length + len a + 1 ≤ 1 * m ^ (dl + dv + 1) := by
    rw [Nat.one_mul]
    exact Nat.le_self_pow (Nat.succ_ne_zero _) m
  have work : budget a ≤ cv * 2 ^ dv * m ^ (dl + dv + 1) := by
    have twice : 2 * (enc a).length + 1 + len a + 1 ≤ 2 * m := by omega
    calc budget a ≤ cv * (2 * m) ^ dv := Nat.mul_le_mul_left cv (Nat.pow_le_pow_left twice dv)
      _ = cv * 2 ^ dv * m ^ dv := by rw [Nat.mul_pow, Nat.mul_assoc]
      _ ≤ cv * 2 ^ dv * m ^ (dl + dv + 1) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right one (by omega))
  calc K * (Tl a + (enc a).length + len a + budget a + 1)
      ≤ K * (cl * m ^ (dl + dv + 1) + 1 * m ^ (dl + dv + 1) +
          cv * 2 ^ dv * m ^ (dl + dv + 1)) :=
        Nat.mul_le_mul_left K (by omega)
    _ = K * (cl + 1 + cv * 2 ^ dv) * m ^ (dl + dv + 1) := by ring

/-- **A polynomial-time verdict is one signed processor.** The form of
`exists_processor_of_polyTime_onLength` for a verdict computed on every pair of a job and a
word, which is the form that `fun_prop` proves. -/
theorem exists_processor_of_polyTime (enc : α ↪ List Bool) (len : α → ℕ)
    (hlen : Turing.MultiTapeTM.ComputableInPolyTime len enc encUnary) (f : α × List Bool → Bool)
    (hf : Turing.MultiTapeTM.ComputableInPolyTime f (encProd enc encBits) encBool) :
    ∃ (c d : ℕ) (P : Desc), Signed.valid P ∧ ∀ (a : α) (n : ℕ),
      c * ((enc a).length + len a + 1) ^ d ≤ n ^ 20 →
        privateWeight n P [enc a] =
          (Nat.card {tape : BitString (len a) // f (a, List.ofFn tape)} : ℤ) :=
  exists_processor_of_polyTime_onLength enc len hlen f
    (hf.comp (Turing.MultiTapeTM.ComputableInPolyTime.of_eq fun _ => rfl))

/-- The private weight of a processor that counts the accepted guesses of a verdict, on one job
per vertex with room for each, is the product over the vertices of the numbers of accepted
guesses. -/
theorem privateWeight_polyJobs {V : Type} [Fintype V] (enc : α ↪ List Bool) (len : α → ℕ)
    (f : α × List Bool → Bool) {c d : ℕ} {P : Desc}
    (counts : ∀ (a : α) (n : ℕ), c * ((enc a).length + len a + 1) ^ d ≤ n ^ 20 →
      privateWeight n P [enc a] =
        (Nat.card {tape : BitString (len a) // f (a, List.ofFn tape)} : ℤ))
    (n : ℕ) (job : V → α)
    (room : ∀ v, c * ((enc (job v)).length + len (job v) + 1) ^ d ≤ n ^ 20) :
    privateWeight n P (Finset.univ.toList.map fun v => enc (job v)) =
      ∏ v, (Nat.card {tape : BitString (len (job v)) // f (job v, List.ofFn tape)} : ℤ) := by
  rw [privateWeight_univ]
  exact Finset.prod_congr rfl fun v _ => counts (job v) n (room v)

end Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.NativeWeightedBucket
