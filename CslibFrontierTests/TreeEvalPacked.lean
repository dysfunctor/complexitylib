/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.TreeEval.Ary.IterativeEncoding
import CslibFrontier.Computability.TreeEval.Ary.Packed
import CslibFrontier.Computability.TreeEval.Ary.Packed.GateInterpolationSpace
import CslibFrontier.Computability.TreeEval.Ary.Packed.InterpolationSpace
import CslibFrontier.Computability.TreeEval.Ary.Packed.ParametersSpace
import CslibFrontier.Computability.TreeEval.Ary.Packed.QueryGateInit
import CslibFrontier.Computability.TreeEval.Ary.Packed.RawControllerOutput
import CslibFrontier.Computability.TreeEval.Ary.PackingParameters
import Mathlib.Data.ZMod.Basic

/-! # Packed TreeEval, interpolation, parameter, and raw-controller regressions -/

set_option linter.privateModule false

namespace CslibFrontierTests.TreeEvalPacked

section Interpolation

open Cslib.TreeEval.Ary.Packed Turing.MultiTapeTM

private instance : Fact (Nat.Prime 7) := ⟨by decide⟩

example : basisWeight 7 3 1 0 = 0 ∧ basisWeight 7 3 1 1 = 1 ∧
    basisWeight 7 3 1 2 = 0 ∧ basisWeight 7 3 1 4 = 6 ∧
    basisWeight 0 0 1 4 = 1 ∧ basisWeight 0 3 1 4 = 0 ∧ basisWeight 1 3 1 4 = 0 := by decide

/-- `cast_basisWeight` holds for `s > p`, both with and without residue collision. -/
example :
    (Lagrange.basis Finset.univ (fun j : Fin 9 => (j.val : ZMod 7)) ⟨8, by decide⟩).eval
        ((10 : ℕ) : ZMod 7) = 0 ∧
      (Lagrange.basis Finset.univ (fun j : Fin 8 => (j.val : ZMod 7)) ⟨2, by decide⟩).eval
        ((9 : ℕ) : ZMod 7) = 1 := by
  rw [← cast_basisWeight, ← cast_basisWeight]
  decide

private def table (k : ℕ) : ℕ := k % 3 * (k / 3 % 3)

example : gridDigit 3 5 0 = 2 ∧ gridDigit 3 5 1 = 1 ∧
    gridWeight 7 3 2 5 [4, 5] = 1 ∧ interpolateGrid 7 3 2 table [4, 5] = 6 ∧
    interpolateGrid 7 3 0 (fun _ => 5) [] = 5 ∧ interpolateGrid 0 3 2 table [4, 5] = 0 ∧
    gridWeight 7 3 2 0 [] = 1 := by decide

end Interpolation

namespace IterativeEncoding

open Cslib.TreeEval Cslib.TreeEval.Ary Cslib.TreeEval.Ary.Iter

private instance : NeZero (7 : ℕ) := ⟨by decide⟩

private def bank : Ary.State (ZMod 7) 2 2 := fun i j => (i.val + 2 * j.val + 1 : ℕ)
private def frame : Frame (ZMod 7) 2 := ⟨1, 1, false, 3, 2⟩
private def cfg : Cfg (ZMod 7) 2 2 := ⟨bank, [frame, frame], .call 5 1⟩

private theorem controlBounds_cfg : ControlBounds 2 3 cfg := by
  refine ⟨by decide, fun fr hfr => ?_⟩
  have h : fr = frame := by
    simpa only [cfg, List.mem_cons, List.not_mem_nil, or_false, or_self] using hfr
  subst fr
  decide

example : (encRegs (encField 7) bank).length ≤ 42 := by
  have h := length_encRegs_le (encField 7) bank (length_encField_le 7)
  norm_num at h ⊢
  exact h

example : (encCfg (encField 7) cfg).length ≤ 276 := by
  have h := length_encCfg_le (encField 7) cfg (length_encField_le 7) controlBounds_cfg
  norm_num [frameBits] at h ⊢
  exact h

example : (encIndex 1024 ⟨1023, by decide⟩).length = 10 := by
  rw [length_encIndex]
  decide

end IterativeEncoding

namespace Packed

open Cslib.TreeEval Cslib.TreeEval.Ary Cslib.TreeEval.Ary.Packed

private instance : Fact (Nat.Prime 17) := ⟨by decide⟩

private def alphabet : Fin 4 ↪ ZMod 17 where
  toFun i := i.val
  inj' := by
    intro a b h
    have h' := congrArg ZMod.val h
    simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt (a.isLt.trans (by decide : 4 < 17)),
      Nat.mod_eq_of_lt (b.isLt.trans (by decide : 4 < 17)), Fin.val_inj] using h'

private def encode : (Fin 3 → Bool) → Fin 2 → Fin 4 := packBits (r := 2) (m := 2) (by decide)
private def decode : (Fin 2 → Fin 4) → Fin 3 → Bool := unpackBits (r := 2) (m := 2) (by decide)
private def gate : Gate 2 3 := fun v i => v 0 i ^^ v 1 i
private def tree : Ary.Tree 2 3 1 :=
  .node gate ![.leaf ![true, false, true], .leaf ![true, true, false]]

example : encode ![true, false, true] = ![1, 1] ∧ decode ![1, 3] = ![true, false, true] ∧
    tree.eval = ![false, true, true] ∧ encode tree.eval = ![2, 1] := by decide

example (c : ZMod 17) (S : Ary.State (ZMod 17) 2 2) :
    procWith (fun v i => alphabet (encode v i)) (gateExtension alphabet encode decode)
      (Finset.univ : Finset (ZMod 17)ˣ).toList tree c 2 S =
        Function.update S 2 (S 2 + c • fun i => alphabet (encode tree.eval i)) := by
  apply procWith_gateExtension_eq alphabet encode decode
    (fun v => unpackBits_packBits (r := 2) (m := 2) (by decide) v)
    (by decide) (Finset.nodup_toList _) (fun u => Finset.mem_toList.mpr (Finset.mem_univ u))

example : gateExtension alphabet encode decode gate
    (fun j k => alphabet (encode (![![true, false, true], ![true, true, false]] j) k)) 0 = 2 := by
  rw [gateExtension_embed alphabet encode decode
    (fun v => unpackBits_packBits (r := 2) (m := 2) (by decide) v)]
  decide

/-- At degree `|F|-1`, cancellation fails: `P(X,Y)=XY` vanishes at `0` but sums to `2` over `F₃ˣ`.
-/
example : (∑ u : (ZMod 3)ˣ, (u : ZMod 3) * (u : ZMod 3)) = 2 ∧
    (∑ u : (ZMod 3)ˣ, (u : ZMod 3) * (u : ZMod 3)) ≠ -(0 : ZMod 3) := by decide

end Packed

namespace Parameters

open Turing MultiTapeTM ComputableInSpaceWithOutput Cslib.TreeEval.Ary.Packed

example : chunkWidth 2 5 = 4 ∧ chunkCount 2 5 = 2 ∧
    chunkCount 2 5 * chunkWidth 2 5 - 5 = 3 ∧ gateDegree 2 5 = 60 ∧
    (encList encNat [0, 1, 7, 15, 31, 61]).length = 44 ∧
    (encList encNat (List.replicate 6 0)).length = 6 ∧
    chunkWidth 1 1 = 1 ∧ chunkCount 1 1 = 1 ∧ gateDegree 1 1 = 1 ∧
    ¬5 ≤ chunkCount 0 5 * chunkWidth 0 5 := by decide

example : 62 ≤ fieldModulus 2 5 ∧ fieldModulus 2 5 ≤ 122 ∧
    alphabetEmbedding (d := 2) (b := 5) (by decide) (by decide) 7 ≠
      alphabetEmbedding (d := 2) (b := 5) (by decide) (by decide) 15 :=
  ⟨gateDegree_add_two_le 2 5, fieldModulus_le 2 5,
    (alphabetEmbedding (d := 2) (b := 5) (by decide) (by decide)).injective.ne (by decide)⟩

private instance : Fact (fieldModulus 2 5).Prime := ⟨fieldModulus_prime 2 5⟩

example (S : Fin 3 → Fin 2 → ZMod (fieldModulus 2 5)) :
    (encList encNat (List.ofFn fun i : Fin 6 =>
      (S ((finProdFinEquiv : Fin 3 × Fin 2 ≃ Fin 6).symm i).1
        ((finProdFinEquiv : Fin 3 × Fin 2 ≃ Fin 6).symm i).2).val)).length ≤ 243 := by
  apply length_encList_residues_le (d := 2) (b := 5) (by decide) (by decide)
    _ (by rw [List.length_ofFn]; decide)
  intro v hv
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hv
  exact ZMod.val_lt _

-- `PrimeSearch.encTrialState` preserves the exact encoded words of the former tuple encoding.
example (q : PrimeSearch.TrialState) :
    PrimeSearch.encTrialState q =
      encProd encNat (encProd encNat encBool) (q.candidate, q.divisor, q.ok) := rfl

example : PrimeSearch.isPrime 0 = false ∧ PrimeSearch.isPrime 1 = false ∧
    PrimeSearch.isPrime 2 = true ∧ PrimeSearch.isPrime 49 = false ∧
    PrimeSearch.isPrime 97 = true ∧ PrimeSearch.boundedFirstPrime 8 11 = 11 ∧
    PrimeSearch.boundedFirstPrime 100 1 = 101 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

example : fieldModulus 1 1 = 3 ∧ fieldModulus 2 3 = 17 ∧ fieldModulus 0 0 = 2 ∧
    parameters 0 0 = (0, 0, 1, 2) := by
  simp only [parameters, fieldModulus_eq_boundedFirstPrime]
  exact ⟨rfl, rfl, rfl, rfl⟩

end Parameters

namespace QueryGate

open Turing MultiTapeTM Cslib.TreeEval.Ary.Packed Cslib.TreeEval.Ary.Packed.QueryGate

private abbrev Entry := ℕ × Bool × ℕ
private abbrev encEntry : Entry ↪ List Bool := encProd encNat (encProd encBool encNat)

private def supplier : QueryMachine Entry where
  init := (0, false, 0)
  query := Prod.fst
  next p := (p.1.1, true, if p.2.getD false then 1 else 0)
  emit _ := [true]
  halted s := s.2.1
  finish _ := [true]

private def start (q : State Unit) : Entry := (q.counter, false, 0)
private def answer (t : Entry) := t.2.2
private def input : Input Unit := ⟨(), ⟨5, 2, 1⟩, [3]⟩
private def params := prepare input
private def loop := machine params supplier start answer

/-- `encGridParams`, `encParams`, `encState`, and `encInput` preserve the former tuple words. -/
example (p s n : ℕ) : encGridParams ⟨p, s, n⟩ = encNat3 (p, s, n) := rfl

example {γ : Type} (encG : γ ↪ List Bool) (ctx : γ) (p s n : ℕ) (pt : List ℕ) (lim : ℕ) :
    encParams encG ⟨ctx, ⟨p, s, n⟩, pt, lim⟩ =
      encProd encG (encProd encNat3 (encProd (encList encNat) encNat))
        (ctx, (p, s, n), pt, lim) := rfl

example {γ : Type} (encG : γ ↪ List Bool) (q : Params γ) (c a : ℕ) :
    encState encG ⟨q, c, a⟩ =
      encProd (encParams encG) (encProd encNat encNat) (q, c, a) := rfl

example {γ : Type} (encG : γ ↪ List Bool) (ctx : γ) (p s n : ℕ) (pt : List ℕ) :
    encInput encG ⟨ctx, ⟨p, s, n⟩, pt⟩ =
      encProd encG (encProd encNat3 (encList encNat)) (ctx, (p, s, n), pt) := rfl

example : params.limit = 2 ∧
    loop.run [true, false] 6 = .inl ⟨params, 2, 3⟩ ∧
    loop.run [false, true] 6 = .inl ⟨params, 2, 3⟩ ∧
    loop.run [true, true] 6 = .inl ⟨params, 2, 1⟩ ∧
    loop.run [] 6 = .inl ⟨params, 2, 0⟩ ∧
    loop.halted (loop.run [true, false] 6) = true ∧
    loop.output [true, false] 6 = [] :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, by decide⟩

example : ComputableInSpaceWithOutput loop.next
    (encProd (encMachineState encUnit encEntry) (encSilentOption encBool))
    (encMachineState encUnit encEntry)
    (fun t => (encProd (encMachineState encUnit encEntry) (encSilentOption encBool) t).length) := by
  open ComputableInSpaceWithOutput in
  exact machine_next_inSpace encUnit encEntry params supplier start answer
    (budget_prod (fst' (fst encEntry (encSilentOption encBool)))
      (budget_prod (budget_const true)
        (budget_finite (encC := encNat) (fun b : Option Bool => if b.getD false then 1 else 0)
          (snd encEntry (encSilentOption encBool)))))
    (fst' (snd encNat (encProd encBool encNat)))
    (budget_prod (encState_counter_budget encUnit (budget_id (.refl _)))
      (budget_prod (budget_const false) (budget_const 0)))
    (snd' (snd encNat (encProd encBool encNat)))

private theorem supplier_peak (w : List Bool) (k i : ℕ) (hk : k < 2) (hi : i ≤ 1) :
    (encEntry (supplier.runFrom w (k, false, 0) i)).length ≤ 7 := by
  have hk' : k = 0 ∨ k = 1 := by omega
  have hi' : i = 0 ∨ i = 1 := by omega
  rcases hk' with rfl | rfl <;> rcases hi' with rfl | rfl
  · norm_num [QueryMachine.runFrom_zero, encEntry]
  · cases h : w[0]?.getD false <;> simp [QueryMachine.runFrom_succ,
      QueryMachine.runFrom_zero, QueryMachine.step, QueryMachine.read, supplier,
      encEntry, encBool_apply, h]
  · norm_num [QueryMachine.runFrom_zero, encEntry]
  · cases h : w[1]?.getD false <;> simp [QueryMachine.runFrom_succ,
      QueryMachine.runFrom_zero, QueryMachine.step, QueryMachine.read, supplier,
      encEntry, encBool_apply, h]

example (w : List Bool) :
    ∃ T, loop.runFrom w (.inl (initial params)) T =
      .inl (sumState params (fun j => if w[j]?.getD false then 1 else 0) 2) ∧
      ∀ i ≤ T, (encMachineState encUnit encEntry
        (loop.runFrom w (.inl (initial params)) i)).length ≤
          16 * ((encParams encUnit params).length + 1) + 7 + 2 := by
  apply exists_runFrom_sumState_encoding_le encUnit encEntry params supplier start answer w
    _ 7 (by decide) _ 2 (by decide)
  intro j hj
  refine ⟨1, ?_, rfl, ?_, fun i hi => ?_⟩
  · intro i hi
    have : i = 0 := by omega
    subst i
    rfl
  · simp only [QueryMachine.runFrom_succ, QueryMachine.runFrom_zero,
      QueryMachine.step, QueryMachine.read, supplier, start, answer, sumState_counter]
    rfl
  · change (encEntry (supplier.runFrom w
      ((sumState params _ j).counter, false, 0) i)).length ≤ 7
    rw [sumState_counter]
    exact supplier_peak w j i hj hi

end QueryGate

namespace RawController

open Turing MultiTapeTM Cslib.TreeEval Cslib.TreeEval.Ary.Packed
open Cslib.TreeEval.Ary.Packed.RawController

/-- `Output.encParams` and `Output.encArgs` preserve the former tuple encoded words. -/
example (b m p r t : ℕ) :
    Output.encParams ⟨b, m, p, r, t⟩ =
      encProd encNat (encProd encNat (encProd encNat (encProd encNat encNat)))
        (b, m, p, r, t) := rfl

example (b m p r t : ℕ) (bank : List ℕ) :
    Output.encArgs ⟨⟨b, m, p, r, t⟩, bank⟩ =
      encProd (encProd encNat (encProd encNat (encProd encNat (encProd encNat encNat))))
        (encList encNat) ((b, m, p, r, t), bank) := rfl

example : Output.decode ⟨⟨3, 2, 5, 2, 0⟩, [8, 6]⟩ = [true, true, true] ∧
    Output.decode ⟨⟨3, 2, 5, 2, 1⟩, [5, 5, 8, 6]⟩ = [true, true, true] ∧
    Output.decode ⟨⟨3, 2, 5, 2, 0⟩, [5, 5]⟩ = [false, false, false] ∧
    Output.decode ⟨⟨0, 1000000000, 5, 0, 0⟩, []⟩ = [] ∧
    Output.decode ⟨⟨3, 2, 5, 1, 0⟩, [8]⟩ = [] ∧
    Output.decode ⟨⟨3, 2, 5, 2, 0⟩, [0, 0]⟩ = [] ∧
    Output.decode ⟨⟨3, 0, 5, 2, 0⟩, [8, 6]⟩ = [] := by decide

end RawController

end CslibFrontierTests.TreeEvalPacked
