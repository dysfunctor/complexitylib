/-
Copyright (c) 2026 Karn Seth, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.CellProbe.Defs
public import CslibFrontier.Computability.Communication.Asymmetric.Protocol
public import Mathlib.Data.Nat.Log
import CslibFrontier.Foundations.Data.BitString.Basic

/-!
# Static cell-probe data structures and asymmetric communication compilation

This module defines deterministic static cell-probe data structures (`StaticCellProbe`) over
canonical `Cslib.CellProbe.Mem S w` and `Cslib.CellProbe.ProbeTree S w Z` and compiles any
`t`-probe Boolean query algorithm (including write-using query trees, simulated locally by Alice via
a write overlay at zero communication cost) into both:

* a `(2 * t + 1)`-round `[max (Nat.clog 2 S) 1, w]`-bit Alice-first `AsymProto`
  (`StaticCellProbe.toAsymProto`), and
* a canonical bit-level `Protocol` with sharp per-player bit budgets
  `aliceBits ≤ t * Nat.clog 2 S + 1` and `bobBits ≤ t * w` (`StaticCellProbe.toProtocol`),

via a unified recursion (`compileBoolRec`, `run_compileBoolRec`).

## Main definitions

* `Cslib.Communication.StaticCellProbe`: static cell-probe data structure with preprocessing map
  `table` and adaptive probe tree `query`.
* `Cslib.Communication.StaticCellProbe.eval`, `Cslib.Communication.StaticCellProbe.RunsInProbes`:
  evaluation semantics and worst-case probe depth bound.
* `Cslib.Communication.StaticCellProbe.toAsymProto`,
  `Cslib.Communication.StaticCellProbe.toProtocol`: compilation into alternating `AsymProto` and
  canonical bit-level `Protocol`.

## Main results

* `Cslib.Communication.StaticCellProbe.run_toAsymProto`,
  `Cslib.Communication.StaticCellProbe.run_toProtocol`: exact evaluation agreement.
* `Cslib.Communication.StaticCellProbe.aliceBits_toProtocol_le`,
  `Cslib.Communication.StaticCellProbe.bobBits_toProtocol_le`: sharp per-player bit budgets.

## References

* [P. B. Miltersen, N. Nisan, S. Safra, A. Wigderson, *On Data Structures and Asymmetric
  Communication Complexity*][MiltersenNisanSafraWigderson1998]
* [P. B. Miltersen, *Cell Probe Complexity — a Survey*][Miltersen1999]
-/

public section

namespace Cslib.Communication

open Finset Cslib.BitString Cslib.CellProbe

/-- A deterministic **static cell-probe data structure** over `S` cells of `w`-bit words
(`Cslib.CellProbe.Mem S w`), storing a preprocessed table `table d` for each database `d : D` and
answering each query `q : Q` by executing the adaptive cell-probe tree `query q`
[Miltersen, Nisan, Safra and Wigderson][MiltersenNisanSafraWigderson1998],
[Miltersen][Miltersen1999]. -/
structure StaticCellProbe (Q D Z : Type) (S w : ℕ) where
  /-- Preprocessing map encoding each database `d : D` into `S` cells of `w`-bit words. -/
  table : D → CellProbe.Mem S w
  /-- Adaptive cell-probe query algorithm for each query `q : Q`. -/
  query : Q → CellProbe.ProbeTree S w Z

namespace StaticCellProbe

variable {Q D Z : Type} {S w t : ℕ}

/-- Output returned by `ds` on query `q` and database `d`. -/
@[expose]
def eval (ds : StaticCellProbe Q D Z S w) (q : Q) (d : D) : Z :=
  (ds.query q).eval (ds.table d)

/-- `ds` answers every query in at most `t` cell probes (worst-case tree depth `≤ t`). -/
@[expose]
def RunsInProbes (ds : StaticCellProbe Q D Z S w) (t : ℕ) : Prop :=
  ∀ q : Q, (ds.query q).depth ≤ t

/-- Encode a cell index `i : Fin S` into `a` bits (`S ≤ 2 ^ a`) via `BitString.equivFin`. -/
private def encodeCell {S a : ℕ} (ha : S ≤ 2 ^ a) (i : Fin S) : BitString a :=
  (BitString.equivFin a).symm (Fin.castLE ha i)

/-- Bob's `w`-bit word reply to an `a`-bit cell-address message `cellBits` against memory `m`. -/
private def replyWord {S w a : ℕ} (m : CellProbe.Mem S w) (cellBits : BitString a) :
    BitString w :=
  let idx := (BitString.equivFin a cellBits).val
  (BitString.equivFin w).symm (if h : idx < S then (m ⟨idx, h⟩).toFin else ⟨0, Nat.two_pow_pos w⟩)

private theorem decode_replyWord_encodeCell {S w a : ℕ} (ha : S ≤ 2 ^ a)
    (m : CellProbe.Mem S w) (cell : Fin S) :
    BitVec.ofFin (BitString.equivFin w (replyWord m (encodeCell ha cell))) = m cell := by
  simp only [replyWord, encodeCell, Equiv.apply_symm_apply, Fin.val_castLE, cell.isLt, dite_true,
    Fin.eta, BitVec.ofFin_toFin]

/-- Apply Alice's local write overlay `ov : Fin S → Option (BitVec w)` on top of Bob's static
memory `m : CellProbe.Mem S w`. -/
private def applyOverlay (ov : Fin S → Option (BitVec w)) (m : CellProbe.Mem S w) :
    CellProbe.Mem S w :=
  fun i => (ov i).getD (m i)

/-- Step Alice's local write-free / cached prefix of a `ProbeTree`, stopping either at an output
`.pure z` or at the first read of an uncached cell `i : Fin S` (returning the cell index and
continuation). Because writes and reads of previously written cells consume probes locally without
communication, the remaining tree depth strictly decreases on every emitted read. -/
private def peelLocal (ov : Fin S → Option (BitVec w)) :
    CellProbe.ProbeTree S w Z →
      Z ⊕ (Fin S × (Fin S → Option (BitVec w)) × (BitVec w → CellProbe.ProbeTree S w Z))
  | .pure z => .inl z
  | .liftBind (.write i v) k => peelLocal (Function.update ov i (some v)) (k PUnit.unit)
  | .liftBind (.read i) k =>
      match ov i with
      | some v => peelLocal ov (k v)
      | none => .inr (i, ov, k)

private theorem peelLocal_eval :
    ∀ (tr : CellProbe.ProbeTree S w Z) (ov : Fin S → Option (BitVec w)) (m : CellProbe.Mem S w),
      match peelLocal ov tr with
      | .inl z => ProbeTree.eval tr (applyOverlay ov m) = z
      | .inr (i, ov', k) =>
          ProbeTree.eval tr (applyOverlay ov m) = ProbeTree.eval (k (m i)) (applyOverlay ov' m) ∧
          ∀ v, ProbeTree.depth (k v) < ProbeTree.depth tr
  | .pure z, ov, m => by simp [peelLocal, ProbeTree.eval]
  | .liftBind (.write i v) k, ov, m => by
      have hov : Function.update (applyOverlay ov m) i v =
          applyOverlay (Function.update ov i (some v)) m := funext fun j => by
        by_cases h : j = i <;> simp [applyOverlay, h]
      have ih := peelLocal_eval (k PUnit.unit) (Function.update ov i (some v)) m
      simp only [peelLocal, ProbeTree.depth]
      cases hp : peelLocal (Function.update ov i (some v)) (k PUnit.unit) with
      | inl z =>
          rw [hp] at ih
          change ProbeTree.eval (k PUnit.unit) (Function.update (applyOverlay ov m) i v) = z
          rwa [hov]
      | inr p =>
          rcases p with ⟨i', ov', k'⟩
          rw [hp] at ih
          refine ⟨?_, fun val => lt_trans (ih.2 val) (Nat.lt_succ_self _)⟩
          change ProbeTree.eval (k PUnit.unit) (Function.update (applyOverlay ov m) i v) = _
          rw [hov]
          exact ih.1
  | .liftBind (.read i) k, ov, m => by
      simp only [peelLocal, ProbeTree.depth]
      cases hovi : ov i with
      | some v =>
          dsimp only
          have hmi : applyOverlay ov m i = v := by simp [applyOverlay, hovi]
          have ih := peelLocal_eval (k v) ov m
          cases hp : peelLocal ov (k v) with
          | inl z =>
              rw [hp] at ih
              change ProbeTree.eval (k (applyOverlay ov m i)) (applyOverlay ov m) = z
              rwa [hmi]
          | inr p =>
              rcases p with ⟨i', ov', k'⟩
              rw [hp] at ih
              refine ⟨?_, fun val => lt_of_lt_of_le (ih.2 val) (Nat.le_succ_of_le
                (Finset.le_sup (f := fun u => ProbeTree.depth (k u)) (mem_univ v)))⟩
              change ProbeTree.eval (k (applyOverlay ov m i)) (applyOverlay ov m) = _
              rw [hmi]
              exact ih.1
      | none =>
          dsimp only
          have hmi : applyOverlay ov m i = m i := by simp [applyOverlay, hovi]
          refine ⟨?_, fun v => Nat.lt_succ_of_le
            (Finset.le_sup (f := fun u => ProbeTree.depth (k u)) (mem_univ v))⟩
          change ProbeTree.eval (k (applyOverlay ov m i)) (applyOverlay ov m) = _
          rw [hmi]

/-- Alice's `a`-bit cell-address message for one round of static cell-probe simulation. -/
private def aliceCellMsg {S w a : ℕ} (hS : 0 < S) (ha : S ≤ 2 ^ a)
    (st : CellProbe.ProbeTree S w Bool × (Fin S → Option (BitVec w))) : BitString a :=
  match peelLocal st.2 st.1 with
  | .inl _ => encodeCell ha ⟨0, hS⟩
  | .inr (cell, _, _) => encodeCell ha cell

/-- Update Alice's `(tree, overlay)` state after receiving Bob's `w`-bit word `wordBits`. -/
private def advanceState {S w : ℕ}
    (state : Q → CellProbe.ProbeTree S w Bool × (Fin S → Option (BitVec w)))
    (wordBits : BitString w) (q : Q) :
    CellProbe.ProbeTree S w Bool × (Fin S → Option (BitVec w)) :=
  match peelLocal (state q).2 (state q).1 with
  | .inl z => (.pure z, (state q).2)
  | .inr (_, ov', k) => (k (BitVec.ofFin (BitString.equivFin w wordBits)), ov')

/-- Shared single-step correctness for `advanceState` when Bob replies with `replyWord`. -/
private theorem advanceState_step {S w a : ℕ} (hS : 0 < S) (ha : S ≤ 2 ^ a)
    (m : CellProbe.Mem S w)
    (state : Q → CellProbe.ProbeTree S w Bool × (Fin S → Option (BitVec w)))
    (q : Q) {t : ℕ} (hdep : (state q).1.depth ≤ t + 1) :
    let nextSt := advanceState state (replyWord m (aliceCellMsg hS ha (state q)))
    (nextSt q).1.depth ≤ t ∧
      (nextSt q).1.eval (applyOverlay (nextSt q).2 m) =
        (state q).1.eval (applyOverlay (state q).2 m) := by
  dsimp only
  have hpeel := peelLocal_eval (state q).1 (state q).2 m
  cases hp : peelLocal (state q).2 (state q).1 with
  | inl z =>
      rw [hp] at hpeel
      simp only [advanceState, hp, ProbeTree.depth, ProbeTree.eval]
      exact ⟨Nat.zero_le t, hpeel.symm⟩
  | inr p =>
      rcases p with ⟨cell, ov', k⟩
      rw [hp] at hpeel
      have hword : BitVec.ofFin (BitString.equivFin w
          (replyWord m (aliceCellMsg hS ha (state q)))) = m cell := by
        simp only [aliceCellMsg, hp]
        exact decode_replyWord_encodeCell ha m cell
      simp only [advanceState, hp, hword]
      refine ⟨?_, hpeel.1.symm⟩
      have := hpeel.2 (m cell)
      omega

private theorem le_pow_max_clog (S : ℕ) : S ≤ 2 ^ max (Nat.clog 2 S) 1 :=
  (Nat.le_pow_clog (by omega : 1 < 2) S).trans
    (Nat.pow_le_pow_right (by omega) (le_max_left _ _))

/-- Generic `t`-probe Boolean compilation loop parameterized by the target protocol family `T t`,
shared by both `toAsymProto` and `toProtocol`. -/
private def compileBoolRec {T : ℕ → Type _} {a : ℕ} (hS : 0 < S) (ha : S ≤ 2 ^ a)
    (table : D → CellProbe.Mem S w)
    (base : (Q → Bool) → T 0)
    (step : {t : ℕ} → (Q → BitString a) → (BitString a → D → BitString w) →
      (BitString a → BitString w → T t) → T (t + 1)) :
    (t : ℕ) → (Q → CellProbe.ProbeTree S w Bool × (Fin S → Option (BitVec w))) → T t
  | 0, state =>
      base fun q =>
        match peelLocal (state q).2 (state q).1 with
        | .inl z => z
        | .inr _ => false
  | t + 1, state =>
      step (fun q => aliceCellMsg hS ha (state q))
        (fun cellBits d => replyWord (table d) cellBits)
        (fun _ wordBits => compileBoolRec hS ha table base step t (advanceState state wordBits))

private theorem run_compileBoolRec {T : ℕ → Type _} {a : ℕ} (hS : 0 < S) (ha : S ≤ 2 ^ a)
    (table : D → CellProbe.Mem S w)
    (base : (Q → Bool) → T 0)
    (step : {t : ℕ} → (Q → BitString a) → (BitString a → D → BitString w) →
      (BitString a → BitString w → T t) → T (t + 1))
    (evalT : {t : ℕ} → T t → Q → D → Bool)
    (hbase : ∀ f q d, evalT (base f) q d = f q)
    (hstep : ∀ {t} sendA sendB (cont : BitString a → BitString w → T t) q d,
      evalT (step sendA sendB cont) q d =
        evalT (cont (sendA q) (sendB (sendA q) d)) q d) :
    ∀ (t : ℕ) (state : Q → CellProbe.ProbeTree S w Bool × (Fin S → Option (BitVec w)))
      (q : Q) (d : D),
      (state q).1.depth ≤ t →
      evalT (compileBoolRec hS ha table base step t state) q d =
        (state q).1.eval (applyOverlay (state q).2 (table d))
  | 0, state, q, d, hdep => by
      have hpeel := peelLocal_eval (state q).1 (state q).2 (table d)
      rw [compileBoolRec, hbase]
      cases hp : peelLocal (state q).2 (state q).1 with
      | inl z =>
          rw [hp] at hpeel
          exact hpeel.symm
      | inr p =>
          rcases p with ⟨_, _, k⟩
          rw [hp] at hpeel
          have := hpeel.2 0
          omega
  | t + 1, state, q, d, hdep => by
      rw [compileBoolRec, hstep]
      obtain ⟨hdep', heval'⟩ := advanceState_step hS ha (table d) state q hdep
      exact (run_compileBoolRec hS ha table base step evalT hbase hstep t _ q d hdep').trans heval'

private theorem run_compileBoolRec_init {T : ℕ → Type _} {a : ℕ} (ds : StaticCellProbe Q D Bool S w)
    (hS : 0 < S) (ha : S ≤ 2 ^ a)
    (base : (Q → Bool) → T 0)
    (step : {t : ℕ} → (Q → BitString a) → (BitString a → D → BitString w) →
      (BitString a → BitString w → T t) → T (t + 1))
    (evalT : {t : ℕ} → T t → Q → D → Bool)
    (hbase : ∀ f q d, evalT (base f) q d = f q)
    (hstep : ∀ {t} sendA sendB (cont : BitString a → BitString w → T t) q d,
      evalT (step sendA sendB cont) q d =
        evalT (cont (sendA q) (sendB (sendA q) d)) q d)
    {t : ℕ} (hrun : ds.RunsInProbes t) (q : Q) (d : D) :
    evalT (compileBoolRec hS ha ds.table base step t fun q' => (ds.query q', fun _ => none)) q d =
      ds.eval q d := by
  have h := run_compileBoolRec hS ha ds.table base step evalT hbase hstep t
    (fun q' => (ds.query q', fun _ => none)) q d (hrun q)
  have hov : applyOverlay (fun _ : Fin S => (none : Option (BitVec w))) (ds.table d) =
      ds.table d := funext fun _ => rfl
  simpa only [eval, hov] using h

/-- **Static cell-probe to alternating asymmetric protocol compilation**: any `t`-probe
Boolean `StaticCellProbe Q D Bool S w` (`0 < S`) compiles into a `(2 * t + 1)`-round
`[max (Nat.clog 2 S) 1, w]`-bit Alice-first `AsymProto` with identical outputs. -/
def toAsymProto (ds : StaticCellProbe Q D Bool S w) (hS : 0 < S) (t : ℕ) :
    AsymProto Q D Bool (max (Nat.clog 2 S) 1) w (2 * t + 1) true :=
  compileBoolRec (T := fun k => AsymProto Q D Bool (max (Nat.clog 2 S) 1) w (2 * k + 1) true)
    hS (le_pow_max_clog S) ds.table
    (fun f => .alice (fun q _ => f q) fun bs => .output (bs ⟨0, by omega⟩))
    (fun sendA sendB cont => .alice sendA fun c => .bob (sendB c) fun wd => cont c wd)
    t fun q => (ds.query q, fun _ => none)

/-- `toAsymProto` computes the exact output of `ds` on every query and database. -/
theorem run_toAsymProto (ds : StaticCellProbe Q D Bool S w) (hS : 0 < S) {t : ℕ}
    (hrun : ds.RunsInProbes t) (q : Q) (d : D) :
    (ds.toAsymProto hS t).run q d = ds.eval q d :=
  run_compileBoolRec_init
    (T := fun k => AsymProto Q D Bool (max (Nat.clog 2 S) 1) w (2 * k + 1) true)
    ds hS (le_pow_max_clog S) _ _ (fun P => P.run)
    (fun _ _ _ => rfl) (fun _ _ _ _ _ => rfl) hrun q d

/-- Direct bit-level `Protocol` compilation loop for a `t`-probe Boolean `StaticCellProbe`. -/
private def compileBoolProtocol (hS : 0 < S) (table : D → CellProbe.Mem S w) :
    (t : ℕ) → (Q → CellProbe.ProbeTree S w Bool × (Fin S → Option (BitVec w))) →
      Protocol Q D Bool :=
  compileBoolRec (T := fun _ => Protocol Q D Bool)
    hS (Nat.le_pow_clog (by omega : 1 < 2) S) table
    (fun f => .alice f (.output false) (.output true))
    (fun sendA sendB cont =>
      Protocol.aliceSend (Nat.clog 2 S) sendA fun c =>
        Protocol.bobSend w (sendB c) fun wd => cont c wd)

private theorem aliceBits_compileBoolProtocol_le (hS : 0 < S) (table : D → CellProbe.Mem S w) :
    ∀ (t : ℕ) (state : Q → CellProbe.ProbeTree S w Bool × (Fin S → Option (BitVec w))),
      (compileBoolProtocol hS table t state).aliceBits ≤ t * Nat.clog 2 S + 1
  | 0, _ => by simp [compileBoolProtocol, compileBoolRec]
  | t + 1, state => by
      refine (Protocol.aliceBits_aliceSend_le fun _ =>
        Protocol.aliceBits_bobSend_le fun _ =>
          aliceBits_compileBoolProtocol_le hS table t _).trans ?_
      rw [Nat.succ_mul]
      omega

private theorem bobBits_compileBoolProtocol_le (hS : 0 < S) (table : D → CellProbe.Mem S w) :
    ∀ (t : ℕ) (state : Q → CellProbe.ProbeTree S w Bool × (Fin S → Option (BitVec w))),
      (compileBoolProtocol hS table t state).bobBits ≤ t * w
  | 0, _ => by simp [compileBoolProtocol, compileBoolRec]
  | t + 1, state => by
      refine (Protocol.bobBits_aliceSend_le fun _ =>
        Protocol.bobBits_bobSend_le fun _ => bobBits_compileBoolProtocol_le hS table t _).trans ?_
      rw [Nat.succ_mul]
      omega

/-- Compile a `t`-probe Boolean `StaticCellProbe` (`0 < S`) directly into a canonical bit-level
`Protocol Q D Bool` with `aliceBits ≤ t * Nat.clog 2 S + 1` and `bobBits ≤ t * w`. -/
def toProtocol (ds : StaticCellProbe Q D Bool S w) (hS : 0 < S) (t : ℕ) : Protocol Q D Bool :=
  compileBoolProtocol hS ds.table t fun q => (ds.query q, fun _ => none)

/-- `toProtocol` computes the exact output of `ds` on every query and database. -/
theorem run_toProtocol (ds : StaticCellProbe Q D Bool S w) (hS : 0 < S) {t : ℕ}
    (hrun : ds.RunsInProbes t) (q : Q) (d : D) :
    (ds.toProtocol hS t).run q d = ds.eval q d :=
  run_compileBoolRec_init (T := fun _ => Protocol Q D Bool)
    ds hS (Nat.le_pow_clog (by omega : 1 < 2) S) _ _ (fun P => P.run)
    (fun f q _ => by cases h : f q <;> simp [h])
    (fun _ _ _ _ _ => by simp)
    hrun q d

/-- Alice sends at most `t * Nat.clog 2 S + 1` bits in `ds.toProtocol hS t`. -/
theorem aliceBits_toProtocol_le (ds : StaticCellProbe Q D Bool S w) (hS : 0 < S) (t : ℕ) :
    (ds.toProtocol hS t).aliceBits ≤ t * Nat.clog 2 S + 1 :=
  aliceBits_compileBoolProtocol_le hS ds.table t _

/-- Bob sends at most `t * w` bits in `ds.toProtocol hS t`. -/
theorem bobBits_toProtocol_le (ds : StaticCellProbe Q D Bool S w) (hS : 0 < S) (t : ℕ) :
    (ds.toProtocol hS t).bobBits ≤ t * w :=
  bobBits_compileBoolProtocol_le hS ds.table t _

end StaticCellProbe

end Cslib.Communication
