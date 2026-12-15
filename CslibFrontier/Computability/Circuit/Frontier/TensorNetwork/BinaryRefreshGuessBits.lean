/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeRefreshDecoder
public import CslibFrontier.Foundations.Data.BitString.Basic

/-!
# Exact binary guess charge for a refresh

One region-major block of fixed-width binary fields represents all candidate words. Every
admitted index has a unique bit tape, even when the public bound makes the fields empty.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.SelectionDecoder

/-- The low-order bit comes first within each numbered word. -/
def bitFields {Q : Type} {count : ℕ} (order : Q ≃ Fin count) (b : ℕ) :
    (Q → Fin (2 ^ b)) ≃ BitString (count * b) :=
  ((Equiv.arrowCongr order (BitString.equivFin b).symm).trans (Equiv.curry _ _ _).symm).trans
    (Equiv.arrowCongr finProdFinEquiv (Equiv.refl Bool))

/-- Restrict a word decoder to an exact number of bits per field, preserving its full index type. -/
noncomputable def ofBitFields {Q I : Type} {count b : ℕ} (order : Q ≃ Fin count)
    (a : SelectionDecoder (Q → ℕ) I) (fits : ∀ i q, a.write i q < 2 ^ b) :
    SelectionDecoder (BitString (count * b)) I where
  write i := bitFields order b (fun q => ⟨a.write i q, fits i q⟩)
  read tape := a.read (fun q => ((bitFields order b).symm tape q).val)
  read_write i := by simp only [Equiv.symm_apply_apply, a.read_write]
  write_read t i yes := by
    apply (bitFields order b).symm.injective
    rw [Equiv.symm_apply_apply]
    exact funext fun q => Fin.ext (congrFun (a.write_read _ _ yes) q)

/-- Read a matrix decoder using one pair of coordinates for each physical word. -/
def onPairs {X Y I : Type} (a : SelectionDecoder (X → Y → ℕ) I) :
    SelectionDecoder (X × Y → ℕ) I where
  write i := Function.uncurry (a.write i)
  read raw := a.read (Function.curry raw)
  read_write i := a.read_write i
  write_read t i yes := congrArg Function.uncurry (a.write_read (Function.curry t) i yes)

/-- Number of private bits per raw width, using only public parameters. -/
def fieldBits (W maxBound : ℕ) : ℕ := Nat.clog 2 ((W + 1) * maxBound + 1)

/-- The public table contributes a constant additive number of bits per word. -/
theorem fieldBits_le (W maxBound : ℕ) :
    fieldBits W maxBound ≤ Nat.clog 2 (W + 1) + Nat.clog 2 (maxBound + 1) := by
  apply Nat.clog_le_of_le_pow
  rw [pow_add]
  calc
    (W + 1) * maxBound + 1 ≤ (W + 1) * (maxBound + 1) := by rw [Nat.mul_succ]; omega
    _ ≤ _ := Nat.mul_le_mul (Nat.le_pow_clog (by decide) _) (Nat.le_pow_clog (by decide) _)

end Cslib.Circuits.Frontier.ShrinkPacking.SelectionDecoder

namespace Cslib.Circuits.Frontier.PortRefresh.BundlePlan.NativeRefreshDecoder

open RotationMap ShrinkPacking Finset NativeRegionAdmission

variable {X D K I : Type} [Fintype D] [Field K] {n B s degree C R : ℕ} {rate : ℚ}
  {G : RotationMap (Fin n) D} {P : BundlePlan X n}
  {S : (z : RefreshTie (Fin n) → Fin (B + 1)) → RefreshTable G (fun a => s * (z a).val) K}

open SelectionDecoder

omit [Field K] in
/-- A bounded-width incoming graph gives a uniform binary range for every admitted raw word. -/
theorem raw_lt_pow (idx : P.RawIndex S degree rate C I) (W : ℕ)
    (bounded : ∀ x j, P.blockWidth x j ≤ W) (i : I) (x : X) (a : Fin n × D) :
    (idx.rows i x).val a < 2 ^ fieldBits W (univ.sup fun z => (S z).bound) := by
  have cu : copies P x B s ≤ W + 1 :=
    Nat.add_le_add_right ((Nat.div_le_self ..).trans (Finset.sup_le fun j _ => bounded x j)) 1
  have shape := le_sup (f := fun z => (S z).bound) (mem_univ (idx.direction x))
  exact (Nat.lt_succ_of_le (((idx.rows i x).property.1 a).trans (Nat.mul_le_mul cu shape))).trans_le
    (Nat.le_pow_clog (by decide) _)

/-- The total guess length is exactly the number of regions times the labeled arcs times the
public field length. Accepted bit tapes are in bijection with the original family. -/
noncomputable def bitDecoder (idx : P.RawIndex S degree rate C I) (regions : X ≃ Fin R)
    (e : D ≃ Fin (Fintype.card D)) (W : ℕ) (bounded : ∀ x j, P.blockWidth x j ≤ W) :
    SelectionDecoder
      (BitString ((R * (n * Fintype.card D)) * fieldBits W (univ.sup fun z => (S z).bound))) I :=
  SelectionDecoder.ofBitFields ((regions.prodCongr (arcOrder e)).trans finProdFinEquiv)
    ((SelectionDecoder.refresh idx).onPairs) (fun i q => raw_lt_pow idx W bounded i q.1 q.2)

/-- The native refresh validator reads precisely the numeric interpretation of these bits. -/
theorem bitDecoder_read (idx : P.RawIndex S degree rate C I) (regions : X ≃ Fin R)
    (e : D ≃ Fin (Fintype.card D)) (W : ℕ) (bounded : ∀ x j, P.blockWidth x j ≤ W) (tape) :
    (bitDecoder idx regions e W bounded).read tape = (SelectionDecoder.refresh idx).read
      (fun x j => ((SelectionDecoder.bitFields ((regions.prodCongr (arcOrder e)).trans
        finProdFinEquiv) (fieldBits W (univ.sup fun z => (S z).bound))).symm tape (x, j)).val) :=
  rfl

end Cslib.Circuits.Frontier.PortRefresh.BundlePlan.NativeRefreshDecoder
