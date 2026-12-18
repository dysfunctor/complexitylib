/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Bit
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpaceLib
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolySpace.Plain

/-!
# Plain bounded-space combinators and arithmetic

Client checks for the plain `Turing.MultiTapeTM.ComputableInSpaceWithOutput` and
`Turing.MultiTapeTM.ComputableInPolySpace` libraries without tidy bridges: binary division,
multiplication, bit extraction, bounded list folds, and exponentially long iterations in
polynomial space.
-/

namespace CslibFrontierTests.InSpacePlain

open Cslib Turing.MultiTapeTM

/-- Modular list scan: fold `acc ↦ (acc + x) % (m + 1)` across a list of binary naturals, staying
within linear space in `(m, xs)`. -/
def modSum (p : ℕ × List ℕ) : ℕ :=
  p.2.foldl (fun acc x => (acc + x) % (p.1 + 1)) 0

theorem modSum_inSpace :
    ComputableInSpaceWithOutput modSum (encProd encNat (encList encNat)) encNat
      fun p => (encProd encNat (encList encNat) p).length := by
  have hm := ComputableInSpaceWithOutput.fst encNat (encList encNat)
  have hxs := ComputableInSpaceWithOutput.snd encNat (encList encNat)
  have hstep : ComputableInSpaceWithOutput
      (fun q : (ℕ × ℕ) × ℕ => (q.1.2 + q.2) % (q.1.1 + 1))
      (encProd (encProd encNat encNat) encNat) encNat
      fun q => (encProd (encProd encNat encNat) encNat q).length + 1 := by
    have hin : (fun q => (encProd (encProd encNat encNat) encNat q).length) ≼
        fun q => (encProd (encProd encNat encNat) encNat q).length + 1 :=
      .of_le fun _ => by omega
    have hma := (ComputableInSpaceWithOutput.fst (encProd encNat encNat) encNat).weaken hin
    have hx := (ComputableInSpaceWithOutput.snd (encProd encNat encNat) encNat).weaken hin
    exact ComputableInSpaceWithOutput.budget_natMod
      (ComputableInSpaceWithOutput.budget_natAdd (ComputableInSpaceWithOutput.snd' hma) hx)
      (ComputableInSpaceWithOutput.budget_natAdd (ComputableInSpaceWithOutput.fst' hma)
        (ComputableInSpaceWithOutput.budget_const 1))
  have hlen (p : ℕ × List ℕ) (i : ℕ) :
      (encNat ((p.2.take i).foldl (fun acc x => (acc + x) % (p.1 + 1)) 0)).length ≤
        (encNat p.1).length := by
    cases hp : p.2.take i using List.reverseRecOn with
    | nil => exact length_encNat_mono (Nat.zero_le _)
    | append_singleton ys y =>
      simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
      exact length_encNat_mono (Nat.lt_succ_iff.mp (Nat.mod_lt _ (Nat.succ_pos _)))
  refine
    ((ComputableInSpaceWithOutput.foldlWith (encP := encNat) (encA := encNat)
    (encL := encList encNat)
    (par := Prod.fst) (list := Prod.snd) (init := fun _ => 0)
    (step := fun m acc x => (acc + x) % (m + 1)) hm hxs (ComputableInSpaceWithOutput.const 0) hstep
    (Q := fun p => 4 * (encProd encNat (encList encNat) p).length + 4)
    (B := fun p => (encNat p.1).length)
    (fun p i hi => by
      have h₁ := hlen p i
      have h₂ := length_le_encList_of_mem encNat (List.getElem_mem hi)
      simp only [length_encProd] at h₁ h₂ ⊢
      omega)
    (fun p i _ => hlen p i)).weaken ?_).of_enc_eq fun _ => rfl
  exact .of_le_linear 9 4 fun p => by simp only [length_encProd]; omega

example : modSum (6, [3, 5, 6, 2]) = 2 := rfl
example : modSum (0, [3, 5]) = 0 := rfl

/-- Extract the `j`-th bit of `a * b` in linear space in the encoded triple. -/
def mulBit (t : (ℕ × ℕ) × ℕ) : Bool :=
  (t.1.1 * t.1.2).testBit t.2

theorem mulBit_inSpace :
    ComputableInSpaceWithOutput mulBit (encProd (encProd encNat encNat) encNat) encBool
      fun t => (encProd (encProd encNat encNat) encNat t).length + 1 := by
  have hin : (fun t => (encProd (encProd encNat encNat) encNat t).length) ≼
      fun t => (encProd (encProd encNat encNat) encNat t).length + 1 :=
    .of_le fun _ => by omega
  have hab := (ComputableInSpaceWithOutput.fst (encProd encNat encNat) encNat).weaken hin
  have hj := (ComputableInSpaceWithOutput.snd (encProd encNat encNat) encNat).weaken hin
  have hprod := ComputableInSpaceWithOutput.budget_natMul
    (ComputableInSpaceWithOutput.fst' hab) (ComputableInSpaceWithOutput.snd' hab)
  obtain ⟨c, hc⟩ := hprod.length_le
  exact (ComputableInSpaceWithOutput.natTestBit.comp (hprod.prod hj)).weaken
    ⟨64 * c + 64, fun t => by
      have hlen := hc t
      simp only [length_encProd] at hlen ⊢
      nlinarith⟩

example : mulBit ((6, 7), 1) = true := rfl
example : mulBit ((6, 7), 2) = false := rfl

/-- Counting in binary via `iterate` runs for exponentially many steps in the binary input length
while staying in `ComputableInPolySpace`. -/
def countUp (n : ℕ) : ℕ :=
  (· + 1)^[n] 0

theorem countUp_polySpace : ComputableInPolySpace countUp encNat encNat := by
  have hstep : ComputableInPolySpace (· + 1) encNat encNat :=
    ComputableInPolySpace.of_inSpace
      (PolyBounded.of_forall_le 1 1 fun n => by simp only [pow_one]; omega)
      ComputableInSpaceWithOutput.natSucc
  refine (ComputableInPolySpace.iterate ComputableInPolyTime.id'
    (ComputableInPolySpace.of_polyTime (ComputableInPolyTime.const 0)) hstep
    (B := fun n => (encNat n).length)
    (PolyBounded.of_forall_le 1 1 fun n => by simp only [pow_one]; omega) ?_).congr
    fun _ => rfl
  intro n k hk
  rw [ComputableInOWithOutput.iterate_succ_eq, zero_add]
  exact length_encNat_mono hk

example (n : ℕ) : countUp n = n := by
  simp [countUp, ComputableInOWithOutput.iterate_succ_eq]

/-- Mapping may use a captured parameter; the resulting list remains charged to space. -/
def fill (p : Bool × List Bool) : List Bool := p.2.map fun _ => p.1

theorem fill_inSpace :
    ComputableInSpaceWithOutput fill (encProd encBool (encList encBool)) (encList encBool)
      fun p => 8 * ((encProd encBool (encList encBool) p).length + 1) := by
  have hlen (xs : List Bool) : (encList encBool xs).length = 3 * xs.length := by
    simp; omega
  apply (ComputableInSpaceWithOutput.mapWith (ComputableInSpaceWithOutput.fst encBool encBool)
    (ComputableInSpaceWithOutput.fst encBool (encList encBool))
    (ComputableInSpaceWithOutput.snd encBool (encList encBool))).mono_le
  intro p
  have hmax : listMax (fun a : Bool => (encProd encBool encBool (p.1, a)).length) p.2 ≤ 5 :=
    listMax_le fun a _ => by simp [encBool_apply]
  simp only [length_encProd, encBool_apply, List.length_singleton, hlen, List.length_map] at hmax ⊢
  omega

example : fill (true, [false, true, false]) = [true, true, true] := rfl
example : fill (false, [true, false]) = [false, false] := rfl
example : fill (true, []) = [] := rfl

end CslibFrontierTests.InSpacePlain
