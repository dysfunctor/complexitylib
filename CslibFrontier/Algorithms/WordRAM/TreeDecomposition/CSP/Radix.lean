/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.TreeDecomposition.BagAssignment
public import CslibFrontier.Algorithms.WordRAM.TreeDecomposition.Scan
public import CslibFrontier.Computability.WordRAM.Realization.Structure
import CslibFrontier.Computability.WordRAM.Realization.ArrayScan
import CslibFrontier.Computability.WordRAM.Realization.ForRangeFold
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Tactic.Fits
import CslibFrontier.Tactic.Realize

/-!
# Word-RAM radix decoding and Horner projection routines

This module certifies `radixProjProg`, the read-only Word-RAM helper that decodes digits of
`ofRadix q srcL srcM` (using the private single-variable lookup loop `lookupRadixProg`) and
evaluates `toRadix` along a destination variable list via Horner's method, optionally overriding a
single variable `updVar ↦ updVal`.

## Main definitions

* `Cslib.Algorithms.WordRAM.TreeDecomposition.RadixProjArgs`: argument structure for
  `radixProjProg`.
* `Cslib.Algorithms.WordRAM.TreeDecomposition.radixProjAssign`: target assignment function
  modeled by `radixProjProg`.
* `Cslib.Algorithms.WordRAM.TreeDecomposition.radixProjProg`: Horner base-`q` projection program.

## Main results

* `Cslib.Algorithms.WordRAM.TreeDecomposition.radixProjProg_state`,
  `Cslib.Algorithms.WordRAM.TreeDecomposition.radixProjProg_result_lt`,
  `Cslib.Algorithms.WordRAM.TreeDecomposition.radixProjProg_framed`,
  `Cslib.Algorithms.WordRAM.TreeDecomposition.radixProjProg_spec`,
  `Cslib.Algorithms.WordRAM.TreeDecomposition.radixProjProg_realizes`: read-only preservation,
  range bound, framed triple, functional specification, and exact-basis realization of
  `radixProjProg`.
-/

public section

namespace Cslib.Algorithms.WordRAM.TreeDecomposition

open Cslib.Algorithms.Lean.TreeDecomposition
open Cslib.DataStructure
open Cslib.WordRAM
open Cslib.WordRAM.Realization

/-! ### Low-level Word-RAM bag, radix, and constraint-table routines -/

private structure LookupRadixArgs where
  q : ℕ
  bagPtr : ℕ
  bagLen : ℕ
  m : ℕ
  target : ℕ

private word_enc_structure encLookupRadixArgs : LookupRadixArgs where
  q : wordWords, bagPtr : wordWords, bagLen : wordWords, m : wordWords, target : wordWords

private instance : WordEncoding LookupRadixArgs := ⟨5, encLookupRadixArgs⟩

private def lookupRadixStep (x : ((ℕ × ℕ) × (ℕ × (ℕ × ℕ))) × ℕ) :
    Memory.Prog (ℕ × (ℕ × ℕ)) :=
  let (((q, target), (curM, found, ans)), v) := x
  let hit := if found = 0 ∧ target = v then 1 else 0
  pure (curM / q, if hit = 1 then 1 else found, if hit = 1 then curM % q else ans)

private def lookupRadixProg (args : LookupRadixArgs) : Memory.Prog ℕ := do
  let (_, _, ans) ← arrayFoldProg lookupRadixStep (args.q, args.target) args.bagPtr args.bagLen
    (args.m, 0, 0)
  pure ans

private theorem lookupRadixProg_state (args : LookupRadixArgs) (s : Memory.State) :
    (Memory.spec 0).clientState s (lookupRadixProg args) = s := by
  unfold lookupRadixProg
  rw [StateTransitionSpec.clientState_bind, arrayFoldProg_state (fun _ _ => rfl)]
  rfl

private theorem lookupRadixProg_spec {w : ℕ} (args : LookupRadixArgs)
    {LB : List ℕ} {s : Memory.State}
    (hLB : HoldsIn args.bagPtr LB s) (hlen : LB.length = args.bagLen) :
    Memory.FramedTriple w s (lookupRadixProg args) args.bagLen ∅ fun r t =>
      r = ofRadix args.q LB args.m args.target ∧ t = s := by
  have hloop := arrayFoldProg_framed (w := w) (c := 0) (step := lookupRadixStep)
    (env := (args.q, args.target)) (base := args.bagPtr) (len := args.bagLen)
    (init := (args.m, 0, 0)) (s := s)
    (fun k (curM, found, ans) => ((found = 0 ∧ ans = 0) ∨ found = 1) ∧
      (if found = 1 then ans else ofRadix args.q (LB.drop k) curM args.target) =
        ofRadix args.q LB args.m args.target)
    (hlen ▸ hLB.1) ⟨.inl ⟨rfl, rfl⟩, by simp⟩
    fun k hk (curM, found, ans) ⟨hfd, hans⟩ => Memory.FramedTriple.pure ⟨by
      dsimp only [lookupRadixStep]
      rw [← hans, hLB.get k (by omega), List.drop_eq_getElem_cons (i := k) (by omega)]
      rcases hfd with ⟨h0, h0'⟩ | h1
      · by_cases htv : args.target = LB[k] <;> simp [h0, h0', htv, ofRadix]
      · simp [h1], rfl⟩
  unfold lookupRadixProg
  refine (hloop.call (c₂ := 0) subset_rfl fun ⟨curM, found, ans⟩ t ⟨⟨hfd, hans⟩, ht⟩ _ =>
    Memory.FramedTriple.pure (a := ans) (Q := fun r t => r = ofRadix args.q LB args.m args.target ∧
      t = s) ⟨?_, ht⟩).mono (by omega) fun _ _ => id
  rw [← hlen, List.drop_length] at hans
  rcases hfd with ⟨h0, h0'⟩ | h1 <;> simp_all [ofRadix]

private theorem lookupRadixProg_realizes :
    Realizes .exact lookupRadixProg WordEncoding.encode WordEncoding.encode
      (fun w args _ =>
        0 < args.q ∧ Fits w 1 ∧ Fits w args.q ∧ Fits w args.m ∧
        Fits w (args.bagPtr + args.bagLen))
      (fun _ _ => 0) := by
  have hstep : Realizes .exact lookupRadixStep WordEncoding.encode WordEncoding.encode
      (fun w (((q, _), (curM, found, ans)), _) _ =>
        0 < q ∧ Fits w 1 ∧ Fits w (curM / q) ∧ Fits w (curM % q)) (fun _ _ => 0) := by
    unfold lookupRadixStep
    realize
    all_goals
      obtain ⟨hq, h1, hdiv, hmod⟩ := h
      first | assumption | omega
  have hfold := realizes_arrayFoldProg hstep
    (pre := fun w (((((q, _), base), len), (m, _, _))) _ =>
      0 < q ∧ Fits w 1 ∧ Fits w q ∧ Fits w m ∧ Fits w (base + len))
    fun w (q, _) _ _ (m, _, _) _ _ ⟨hq, h1, hfq, hfm, hfb⟩ =>
      ⟨hfb, fun _ (curM, _, _) => curM ≤ m, le_rfl, fun _ _ (curM, _, _) hm_le =>
        let hm_div := (Nat.div_le_self _ _).trans hm_le
        ⟨⟨hq, h1, hfm.of_le hm_div, hfq.of_le (Nat.mod_lt _ hq).le⟩, rfl, hm_div⟩⟩
  unfold lookupRadixProg
  realize [hfold]
  all_goals first | exact h.1 | exact h.2.1 | exact h.2.2.1 | exact h.2.2.2.1 | exact h.2.2.2.2

/-! ### General Horner radix projection (`radixProjProg`) -/

/-- Register arguments for the Horner radix projection routine `radixProjProg`. -/
structure RadixProjArgs where
  /-- Domain size `q`. -/
  q : ℕ
  /-- Base memory address of the source variable bag. -/
  srcPtr : ℕ
  /-- Length of the source variable bag. -/
  srcLen : ℕ
  /-- Source radix index `m`. -/
  srcM : ℕ
  /-- Optional override variable index (active when `hasUpd = 1`). -/
  updVar : ℕ
  /-- Optional override value for `updVar`. -/
  updVal : ℕ
  /-- Override toggle (`1` applies `updVar ↦ updVal`, `0` leaves `ofRadix` unmodified). -/
  hasUpd : ℕ
  /-- Base memory address of the destination variable list. -/
  dstPtr : ℕ
  /-- Length of the destination variable list. -/
  dstLen : ℕ

/-- Faithful nine-word encoding of `RadixProjArgs`. -/
word_enc_structure encRadixProjArgs : RadixProjArgs where
  q : wordWords, srcPtr : wordWords, srcLen : wordWords, srcM : wordWords, updVar : wordWords,
  updVal : wordWords, hasUpd : wordWords, dstPtr : wordWords, dstLen : wordWords

instance : WordEncoding RadixProjArgs := ⟨9, encRadixProjArgs⟩

/-- Functional assignment looked up by `radixProjProg`. -/
@[expose] def radixProjAssign (args : RadixProjArgs) (srcL : List ℕ) : ℕ → ℕ :=
  if args.hasUpd = 1 then
    Function.update (ofRadix args.q srcL args.srcM) args.updVar args.updVal
  else
    ofRadix args.q srcL args.srcM

/-- `radixProjAssign` with override disabled (`hasUpd = 0`) is plain `ofRadix`. -/
@[simp]
theorem radixProjAssign_noUpd (q srcPtr srcLen srcM updVar updVal dstPtr dstLen : ℕ)
    (srcL : List ℕ) :
    radixProjAssign ⟨q, srcPtr, srcLen, srcM, updVar, updVal, 0, dstPtr, dstLen⟩ srcL =
      ofRadix q srcL srcM := rfl

/-- `radixProjAssign` with override enabled (`hasUpd = 1`) updates `updVar ↦ updVal`. -/
@[simp]
theorem radixProjAssign_upd (q srcPtr srcLen srcM updVar updVal dstPtr dstLen : ℕ)
    (srcL : List ℕ) :
    radixProjAssign ⟨q, srcPtr, srcLen, srcM, updVar, updVal, 1, dstPtr, dstLen⟩ srcL =
      Function.update (ofRadix q srcL srcM) updVar updVal := rfl

private def radixProjBody (p : (RadixProjArgs × ℕ) × ℕ) : Memory.Prog ℕ := do
  let ((a, k), acc) := p
  let idx := a.dstLen - 1 - k
  let v ← Memory.read (a.dstPtr + idx)
  let looked ← lookupRadixProg ⟨a.q, a.srcPtr, a.srcLen, a.srcM, v⟩
  let val := if a.hasUpd = 1 ∧ v = a.updVar then a.updVal else looked
  pure (val % a.q + a.q * acc)

/-- Horner projection evaluating `toRadix` along a materialized destination variable list. -/
def radixProjProg (args : RadixProjArgs) : Memory.Prog ℕ :=
  forRangeFoldProg radixProjBody args args.dstLen 0

private theorem radixProjBody_eval (a : RadixProjArgs) (k acc : ℕ) (t : Memory.State) :
    let idx := a.dstLen - 1 - k
    let v := t.mem (a.dstPtr + idx)
    let looked := (Memory.spec 0).clientResult t
      (lookupRadixProg ⟨a.q, a.srcPtr, a.srcLen, a.srcM, v⟩)
    let val := if a.hasUpd = 1 ∧ v = a.updVar then a.updVal else looked
    (Memory.spec 0).clientState t (radixProjBody ((a, k), acc)) = t ∧
    (Memory.spec 0).clientResult t (radixProjBody ((a, k), acc)) =
      val % a.q + a.q * acc := by
  unfold radixProjBody
  dsimp only
  rw [clientState_bind_read, clientResult_bind_read, StateTransitionSpec.clientState_bind,
    StateTransitionSpec.clientResult_bind, lookupRadixProg_state]
  exact ⟨rfl, rfl⟩

/-- One Horner step `v % q + q * acc` stays below the next power of `q`. -/
private theorem horner_step_lt {q acc k : ℕ} (hq : 0 < q) (hacc : acc < q ^ k) (v : ℕ) :
    v % q + q * acc < q ^ (k + 1) := by
  have hmod := Nat.mod_lt v hq
  have hmul := Nat.mul_le_mul_left q hacc
  rw [Nat.pow_succ, Nat.mul_comm (q ^ k) q]
  grind

/-- `radixProjProg` is read-only and leaves memory unchanged. -/
theorem radixProjProg_state (args : RadixProjArgs) (s : Memory.State) :
    (Memory.spec 0).clientState s (radixProjProg args) = s :=
  forRangeFoldProg_state (fun k acc m => (radixProjBody_eval args k acc m).1) args.dstLen 0 s

/-- The projected radix index lies strictly below `args.q ^ dstL.length`. -/
theorem radixProjProg_result_lt {args : RadixProjArgs} (hq : 0 < args.q)
    (s : Memory.State) :
    (Memory.spec 0).clientResult s (radixProjProg args) < args.q ^ args.dstLen :=
  forRangeFoldProg_inv (body := radixProjBody) (env := args) (n := args.dstLen) (init := 0) (s := s)
    (fun k acc _ => acc < args.q ^ k) (by simp)
    fun k _ acc t hacc => by
      rw [(radixProjBody_eval args k acc t).2]
      exact horner_step_lt hq hacc _

/-- Framed-triple specification for `radixProjProg`: read-only Horner projection in
`≤ args.dstLen * (args.srcLen + 1)` memory operations. -/
theorem radixProjProg_framed {w : ℕ} (args : RadixProjArgs)
    {srcL dstL : List ℕ} {s : Memory.State}
    (hsrc : HoldsIn args.srcPtr srcL s) (hsrc_len : srcL.length = args.srcLen)
    (hdst : HoldsIn args.dstPtr dstL s) (hdst_len : dstL.length = args.dstLen) :
    Memory.FramedTriple w s (radixProjProg args) (args.dstLen * (args.srcLen + 1)) ∅
      fun r t => r = toRadix args.q dstL (radixProjAssign args srcL) ∧ t = s := by
  have hdf := hdst.1
  exact (forRangeFoldProg_framed_triple (w := w) (s := s) (c := args.srcLen + 1) (S := ∅)
    (fun k acc t => t = s ∧
      acc = toRadix args.q (dstL.drop (args.dstLen - k)) (radixProjAssign args srcL))
    ⟨rfl, by simp [← hdst_len]⟩
    (fun k hk acc t ⟨ht, hacc⟩ _ => by
      subst t
      have := lookupRadixProg_spec (w := w)
        ⟨args.q, args.srcPtr, args.srcLen, args.srcM,
          s.mem (args.dstPtr + (args.dstLen - 1 - k))⟩ hsrc hsrc_len
      unfold radixProjBody
      framed_triple
      refine ⟨rfl, ?_⟩
      dsimp only
      rw [hacc, hdst.get _ (by omega), show args.dstLen - (k + 1) = args.dstLen - 1 - k by omega,
        List.drop_eq_getElem_cons (i := args.dstLen - 1 - k) (by omega),
        show args.dstLen - 1 - k + 1 = args.dstLen - k by omega, toRadix_cons]
      simp only [radixProjAssign]
      grind)
    fun acc t ⟨ht, hacc⟩ _ => ⟨by rwa [Nat.sub_self, List.drop_zero] at hacc, ht⟩).mono
    (Nat.mul_comm _ _).le fun _ _ => id

/-- Memory validity, functional correctness, and cost bound for `radixProjProg`. -/
theorem radixProjProg_spec {w : ℕ} (args : RadixProjArgs)
    {srcL dstL : List ℕ} {s : Memory.State}
    (hsrc : HoldsIn args.srcPtr srcL s) (hsrc_len : srcL.length = args.srcLen)
    (hdst : HoldsIn args.dstPtr dstL s) (hdst_len : dstL.length = args.dstLen) :
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (radixProjProg args)) ∧
    (Memory.spec 0).clientState s (radixProjProg args) = s ∧
    (Memory.spec 0).clientResult s (radixProjProg args) =
      toRadix args.q dstL (radixProjAssign args srcL) ∧
    memoryCost (radixProjProg args) s ≤ args.dstLen * (args.srcLen + 1) := by
  obtain ⟨hv, hc, -, hres, hst⟩ :=
    framedTriple_iff_realization.mp (radixProjProg_framed args hsrc hsrc_len hdst hdst_len)
  exact ⟨hv, hst, hres, hc⟩

/-- Exact-basis Word-RAM realization certificate for `radixProjProg`. -/
theorem radixProjProg_realizes :
    Realizes .exact radixProjProg WordEncoding.encode WordEncoding.encode
      (fun w args _ =>
        0 < args.q ∧ Fits w 1 ∧ Fits w args.q ∧ Fits w args.srcM ∧
        Fits w (args.srcPtr + args.srcLen) ∧
        Fits w (args.dstPtr + args.dstLen) ∧
        Fits w (args.q ^ args.dstLen))
      (fun _ _ => 0) := by
  have hbody : Realizes .exact radixProjBody WordEncoding.encode WordEncoding.encode
      (fun w ((a, k), acc) _ =>
        0 < a.q ∧ k < a.dstLen ∧ acc < a.q ^ k ∧ Fits w 1 ∧ Fits w a.q ∧ Fits w a.srcM ∧
        Fits w (a.srcPtr + a.srcLen) ∧ Fits w (a.dstPtr + a.dstLen) ∧ Fits w (a.q ^ a.dstLen))
      (fun _ _ => 0) := by
    unfold radixProjBody
    realize [lookupRadixProg_realizes]
    all_goals
      rcases d with ⟨⟨a, k⟩, acc⟩
      obtain ⟨hq, hk, hacc, h1, hq_f, hm_f, hsrc_f, hdst_f, hpow_f⟩ := h
      have hpow_le : a.q ^ (k + 1) ≤ a.q ^ a.dstLen := Nat.pow_le_pow_right hq hk
      have hnext (v : ℕ) : Fits w (v % a.q + a.q * acc) :=
        hpow_f.of_le (le_of_lt ((horner_step_lt hq hacc v).trans_le hpow_le))
      first
      | exact hnext _
      | exact hq
      | fits
      | omega
  have hloop := realizes_forRangeFoldProg hbody fun ⟨⟨_, _⟩, _⟩ _ => by
    rw [radixProjBody, memoryCost_bind']
    exact Nat.le_add_right 1 _
  unfold radixProjProg
  realize [hloop]
  obtain ⟨hq, h1, hq_f, hm_f, hsrc_f, hdst_f, hpow_f⟩ := h
  refine forRangeFoldSafe_of_inv (fun k acc _ => acc < d.q ^ k) (by simp) fun k hk acc t hacc =>
    ⟨⟨hq, hk, hacc, h1, hq_f, hm_f, hsrc_f, hdst_f, hpow_f⟩, by
      rw [(radixProjBody_eval d k acc t).2]
      exact horner_step_lt hq hacc _⟩

end Cslib.Algorithms.WordRAM.TreeDecomposition
