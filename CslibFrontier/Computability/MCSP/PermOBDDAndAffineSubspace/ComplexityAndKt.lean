/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Computability.Kolmogorov.TimeBounded
public import CslibFrontier.Computability.MCSP.NP
public import CslibFrontier.Computability.MCSP.PermOBDDAndAffineSubspace.Basic
public import CslibFrontier.Computability.MCSP.PermOBDDAndAffineSubspace.OBDDWidthDP
public import CslibFrontier.Computability.MCSP.PermOBDDAndAffineSubspace.OBDDNodeDP
public import CslibFrontier.Computability.MCSP.PermOBDDAndAffineSubspace.AffineDecider
public import CslibFrontier.Computability.MCSP.PermOBDDAndAffineSubspace.LinearJuntaDecider
public import CslibFrontier.Computability.WordRAM.Compile
import CslibFrontier.Computability.MCSP.PermOBDDAndAffineSubspace.Bitmask
import CslibFrontier.Computability.MCSP.PermOBDDAndAffineSubspace.AffineCharacterization
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.TwoPow
import CslibFrontier.Computability.WordRAM.Turing
import CslibFrontier.Foundations.Data.BitString.Neg
import CslibFrontier.Foundations.Data.BitString.ZModSpace
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# Checked Word-RAM Deciders, `Complexity.P` Memberships, and Constructive `levinKt` Bounds

Assembles the top-level results for all four restricted MCSP problems in one defining module:

1. Assembled Word-RAM program bounds (`permOBDDWidthCode_decidesInTime`,
   `permOBDDReducedNodeCode_decidesInTime`, `affineSubspaceCosetCode_decidesInTime`,
   `affineSubspaceMCSP_uniformLinearTime`, `linearJuntaFWHTCode_decidesInTime`).
2. Cook–Reckhow simulation (`WordRAM.Turing`) transferring all four checked Word-RAM deciders into
   `Complexity.P MCSP.encInstance` (`permOBDDWidthMCSP_mem_P`, `permOBDDReducedNodeMCSP_mem_P`,
   `affineSubspaceMCSP_mem_P`, `linearJuntaDimMCSP_mem_P`).
3. Padded polynomial-time decoders over structured witnesses (`OBDDWitness`, `AffWitness`) yielding
   constructive `Cslib.Kolmogorov.levinKt` upper bounds for unknown-order OBDDs and affine
   subspaces (`exists_const_levinKt_le_of_mem_permOBDDWidthMCSP`,
   `exists_const_levinKt_le_of_mem_affineSubspaceMCSP`).

## Main results

* `Cslib.MCSP.permOBDDWidthCode_decidesInTime`, `Cslib.MCSP.permOBDDReducedNodeCode_decidesInTime`,
  `Cslib.MCSP.affineSubspaceCosetCode_decidesInTime`,
  `Cslib.MCSP.affineSubspaceMCSP_uniformLinearTime`,
  `Cslib.MCSP.linearJuntaFWHTCode_decidesInTime`.
* `Cslib.MCSP.permOBDDWidthMCSP_mem_P`, `Cslib.MCSP.permOBDDReducedNodeMCSP_mem_P`,
  `Cslib.MCSP.affineSubspaceMCSP_mem_P`, `Cslib.MCSP.linearJuntaDimMCSP_mem_P`.
* `Cslib.MCSP.exists_const_levinKt_le_of_mem_permOBDDWidthMCSP`,
  `Cslib.MCSP.exists_const_levinKt_le_of_mem_affineSubspaceMCSP`.

## Implementation notes

Keeping all eleven top-level theorems in one defining module matches the `CslibFrontierResults`
registry requirement while leaving `PermOBDDAndAffineSubspace` as a pure umbrella module. The
internal witnesses `OBDDWitness`, `AffEq`, and `AffWitness` are modeled as documented `structure`s
encoded via `private enc_structure` so `polytime` and `enc_len` operate directly on named fields
without nested tuple projections.
-/

public section

namespace Cslib.MCSP

open Cslib.Circuits.Boolean Cslib.BranchingPrograms Cslib.BitString Cslib.Kolmogorov
open Cslib.WordRAM Turing.MultiTapeTM Cslib.Complexity
open Cslib.MCSP.PermOBDDAndAffineSubspace

/-! ### Assembled Word-RAM decider bounds and `UniformLinearTime` membership

`Program.DecidesInTime` requires all input words, including the threshold, to fit the
chosen width. The arity bounds alone suffice for the underlying execution lemmas because
raw initial memory may contain arbitrary naturals. They do not ensure a valid word encoding.
-/

/-- **Checked `WordRAM` subquadratic `O((n + 1) * 3 ^ n)` decider for `PermOBDDWidthMCSP`**. -/
theorem permOBDDWidthCode_decidesInTime :
    (permOBDDWidthCode.program outReg).DecidesInTime (fun _ => encodeMCSPWords)
      PermOBDDWidthMCSP (fun x _ => 64 * (x.arity + 1) * 3 ^ x.arity + 256)
      (fun x w => 2 * x.arity + 4 ≤ w) :=
  fun x _ hw _ => (permOBDDWidthCode_exec x hw).program

/-- **Checked `WordRAM` subquadratic `O((n + 1) * 3 ^ n)` decider for `PermOBDDReducedNodeMCSP`**.
-/
theorem permOBDDReducedNodeCode_decidesInTime :
    (permOBDDReducedNodeCode.program outReg).DecidesInTime (fun _ => encodeMCSPWords)
      PermOBDDReducedNodeMCSP (fun x _ => 80 * (x.arity + 1) * 3 ^ x.arity + 256)
      (fun x w => 2 * x.arity + 4 ≤ w) :=
  fun x _ hw _ => (permOBDDReducedNodeCode_exec x hw).program

/-- **Checked `WordRAM` `O(2 ^ n)` coset-doubling decider for `AffineSubspaceMCSP`**. -/
theorem affineSubspaceCosetCode_decidesInTime :
    (affineSubspaceCosetCode.program outReg).DecidesInTime (fun _ => encodeMCSPWords)
      AffineSubspaceMCSP (fun x _ => 36 * 2 ^ x.arity + 64)
      (fun x w => x.arity + 4 ≤ w) :=
  fun x _ hw _ => (affineSubspaceCosetCode_exec x hw).program

/-- **`AffineSubspaceMCSP` lies in `UniformLinearTime` on the standard Word-RAM**. -/
theorem affineSubspaceMCSP_uniformLinearTime :
    UniformLinearTime .standard AffineSubspaceMCSP (fun _ => encodeMCSPWords)
      (fun x => 2 ^ x.arity) := by
  refine ⟨100, 4, by omega, 20, affineSubspaceCosetCode.program outReg, ?_,
    inputAdmissible_of_widthIndependent encodeMCSPWords (fun x => logWidth 4 (2 ^ x.arity))⟩
  intro x w hw hfit
  have hlog : Nat.log 2 (2 ^ x.arity) = x.arity := Nat.log_pow Nat.one_lt_two x.arity
  have hw4 : x.arity + 4 ≤ w := by
    simp only [logWidth, hlog] at hw
    omega
  exact (affineSubspaceCosetCode_decidesInTime x w hw4 hfit).mono (by
    dsimp only
    omega)

/-- **Checked `WordRAM` `O((n + 1) * 2 ^ n)` FWHT + `𝔽₂` pivot decider for
`LinearJuntaDimMCSP`**. -/
theorem linearJuntaFWHTCode_decidesInTime :
    (linearJuntaFWHTCode.program outReg).DecidesInTime (fun _ => encodeMCSPWords)
      LinearJuntaDimMCSP (fun x _ => 44 * (x.arity + 1) * 2 ^ x.arity + 128)
      (fun x w => x.arity + 6 ≤ w) :=
  fun x _ hw _ => (linearJuntaFWHTCode_exec x hw).program

/-! ### `Complexity.P` transfers via Cook–Reckhow simulation -/

private theorem length_encNat_threshold_le (x : MCSP.Instance) :
    (encNat x.threshold).length ≤ (MCSP.encInstance x).length := by
  enc_len [MCSP.encInstance_apply]

private theorem inputFits_encodeMCSPWords_width (x : MCSP.Instance) :
    InputFits (4 * (MCSP.encInstance x).length + 8) (encodeMCSPWords x) := by
  have h2n := MCSP.two_pow_le_length_encInstance x
  have hn_lt : x.arity < 2 ^ x.arity := Nat.lt_two_pow_self
  have hthr_len : (encNat x.threshold).length ≤ (MCSP.encInstance x).length :=
    length_encNat_threshold_le x
  set w := 4 * (MCSP.encInstance x).length + 8
  have hw_ge : 2 * x.arity + 6 ≤ w := by omega
  have hthr_lt : x.threshold < 2 ^ w := by
    have hsize : x.threshold < 2 ^ x.threshold.size := Nat.lt_size_self x.threshold
    have hlen : x.threshold.size = (encNat x.threshold).length := by
      rw [encNat_apply, Nat.size_eq_bits_len]
    exact hsize.trans_le (Nat.pow_le_pow_right Nat.two_pos (by omega))
  refine ⟨?_, ?_⟩
  · rw [encodeMCSPWords_length, fits_iff]
    have h1 : 2 ^ x.arity + 2 < 2 ^ (x.arity + 2) := by
      have : 2 ^ (x.arity + 2) = 4 * 2 ^ x.arity := by ring
      linarith [Nat.one_le_two_pow (n := x.arity)]
    exact h1.trans_le (Nat.pow_le_pow_right Nat.two_pos (by omega))
  · intro v hv
    simp only [encodeMCSPWords, List.mem_cons, List.mem_ofFn] at hv
    rcases hv with rfl | rfl | ⟨i, rfl⟩
    · rw [fits_iff]
      exact hn_lt.trans_le (Nat.pow_le_pow_right Nat.two_pos (by omega))
    · exact fits_iff.mpr hthr_lt
    · rw [fits_iff]
      have hle : (x.table i).toNat ≤ 1 := by cases x.table i <;> decide
      have hpow : 2 ≤ 2 ^ w := Nat.le_self_pow (by omega) 2
      omega

private theorem computableInPolyTime_encodeMCSPWords :
    ComputableInPolyTime encodeMCSPWords MCSP.encInstance (encList encNat) := by
  let raw : MCSP.Instance → List Bool × ℕ := fun x => (List.ofFn x.table, x.threshold)
  have hraw : ComputableInPolyTime raw MCSP.encInstance (encProd encBits encNat) :=
    .of_eq fun _ => rfl
  have htabBits : ComputableInPolyTime (fun x => (raw x).1) MCSP.encInstance encBits := by polytime
  have hthr : ComputableInPolyTime (fun x => (raw x).2) MCSP.encInstance encNat := by polytime
  have hlenB : ComputableInPolyTime (fun x => (raw x).1.length) MCSP.encInstance encNat := by
    polytime
  have hlogU : ComputableInPolyTime (fun x => Nat.log 2 (raw x).1.length)
      MCSP.encInstance encUnary := ComputableInPolyTime.binary_log_two.comp hlenB
  have hlog : ComputableInPolyTime (fun x => Nat.log 2 (raw x).1.length)
      MCSP.encInstance encNat := ComputableInPolyTime.unary_to_binary.comp hlogU
  have htabList : ComputableInPolyTime (fun x => (raw x).1.map Bool.toNat)
      MCSP.encInstance (encList encNat) :=
    (ComputableInPolyTime.map (.of_finite Bool.toNat)).comp
      ((bits_encList_polyTime encBool).1.comp htabBits)
  have hcons : ComputableInPolyTime
      (fun x => Nat.log 2 (raw x).1.length :: (raw x).2 :: (raw x).1.map Bool.toNat)
      MCSP.encInstance (encList encNat) := by polytime
  convert hcons using 1
  funext x
  simp [encodeMCSPWords, raw, Nat.log_pow Nat.one_lt_two, List.map_ofFn, Function.comp_def]

/-- Shared transfer from any checked polynomial-time `WordRAM` MCSP decider to
`Complexity.P MCSP.encInstance` via Cook–Reckhow simulation (`turingComputableInPolyTime_of_width`).
-/
private theorem mem_P_of_mcsp_wordRAM {r : ℕ} (p : WordRAM.Program .standard r)
    {A : Set MCSP.Instance}
    {T : MCSP.Instance → ℕ}
    (hT : PolyBounded (fun x => (MCSP.encInstance x).length) T)
    (hdec : p.DecidesInTime (fun _ => encodeMCSPWords) A (fun x _ => T x)
      (fun x w => 2 * x.arity + 6 ≤ w)) :
    A ∈ Complexity.P MCSP.encInstance := by
  classical
  let width : MCSP.Instance → ℕ := fun x => 4 * (MCSP.encInstance x).length + 8
  have hcomp := hdec.computesInTime
  have hwidth : ComputableInPolyTime width MCSP.encInstance encUnary := by
    polytime [width]
  have hnat : ComputableInPolyTime (fun x => if x ∈ A then 1 else 0)
      MCSP.encInstance encNat :=
    hcomp.turingComputableInPolyTime_of_width (encIn := MCSP.encInstance)
      WordRAM.checkedOp_polyTime hwidth
      (fun x => by
        have h1 := MCSP.two_pow_le_length_encInstance x
        have h2 : x.arity < 2 ^ x.arity := Nat.lt_two_pow_self
        dsimp only [width]
        omega)
      inputFits_encodeMCSPWords_width
      computableInPolyTime_encodeMCSPWords hT
  have hbool : ComputableInPolyTime (fun x => decide (0 < if x ∈ A then 1 else 0))
      MCSP.encInstance encBool := by
    polytime
  refine ⟨fun x => decide (0 < if x ∈ A then 1 else 0), hbool, fun x => ?_⟩
  by_cases hx : x ∈ A <;> simp [hx]

private theorem polyBounded_obdd_three_pow (c : ℕ) :
    PolyBounded (fun x : MCSP.Instance => (MCSP.encInstance x).length)
      (fun x => c * (x.arity + 1) * 3 ^ x.arity + 256) := by
  refine PolyBounded.of_forall_le (c + 256) 3 fun x => ?_
  set L := (MCSP.encInstance x).length
  have h2n := MCSP.two_pow_le_length_encInstance x
  have hn : x.arity + 1 ≤ L + 1 := by linarith [Nat.lt_two_pow_self (n := x.arity)]
  have h3n : 3 ^ x.arity ≤ (L + 1) ^ 2 := by
    have h34 : 3 ^ x.arity ≤ 4 ^ x.arity := Nat.pow_le_pow_left (by omega) x.arity
    have h42 : 4 ^ x.arity = (2 ^ x.arity) ^ 2 := by
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    have hsq : (2 ^ x.arity) ^ 2 ≤ (L + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    omega
  have h1 : (x.arity + 1) * 3 ^ x.arity ≤ (L + 1) ^ 3 :=
    (Nat.mul_le_mul hn h3n).trans_eq (by ring)
  have hpos : 1 ≤ (L + 1) ^ 3 := Nat.one_le_pow 3 (L + 1) (by omega)
  calc c * (x.arity + 1) * 3 ^ x.arity + 256
      = c * ((x.arity + 1) * 3 ^ x.arity) + 256 := by ring
    _ ≤ c * (L + 1) ^ 3 + 256 * (L + 1) ^ 3 :=
        Nat.add_le_add (Nat.mul_le_mul_left c h1) (by omega)
    _ = (c + 256) * (L + 1) ^ 3 := by ring

/-- **1-pass unknown-order layered OBDD-width MCSP lies in `P`**. -/
theorem permOBDDWidthMCSP_mem_P : PermOBDDWidthMCSP ∈ Complexity.P MCSP.encInstance := by
  classical
  exact mem_P_of_mcsp_wordRAM (permOBDDWidthCode.program outReg)
    (polyBounded_obdd_three_pow 64)
    (fun x w hw => permOBDDWidthCode_decidesInTime x w (by omega))

/-- **1-pass unknown-order reduced OBDD node-count MCSP lies in `P`**. -/
theorem permOBDDReducedNodeMCSP_mem_P :
    PermOBDDReducedNodeMCSP ∈ Complexity.P MCSP.encInstance := by
  classical
  exact mem_P_of_mcsp_wordRAM (permOBDDReducedNodeCode.program outReg)
    (polyBounded_obdd_three_pow 80)
    (fun x w hw => permOBDDReducedNodeCode_decidesInTime x w (by omega))

/-- **`AffineSubspaceMCSP` lies in `P`**. -/
theorem affineSubspaceMCSP_mem_P : AffineSubspaceMCSP ∈ Complexity.P MCSP.encInstance := by
  classical
  refine mem_P_of_mcsp_wordRAM (affineSubspaceCosetCode.program outReg)
    (T := fun x => 36 * 2 ^ x.arity + 64) ?_
    (fun x w hw => affineSubspaceCosetCode_decidesInTime x w (by omega))
  refine PolyBounded.of_forall_le 100 1 fun x => ?_
  have h2n := MCSP.two_pow_le_length_encInstance x
  linarith [pow_one ((MCSP.encInstance x).length + 1)]

/-- **`LinearJuntaDimMCSP` lies in `P`**. -/
theorem linearJuntaDimMCSP_mem_P : LinearJuntaDimMCSP ∈ Complexity.P MCSP.encInstance := by
  classical
  refine mem_P_of_mcsp_wordRAM (linearJuntaFWHTCode.program outReg)
    (T := fun x => 44 * (x.arity + 1) * 2 ^ x.arity + 128) ?_
    (fun x w hw => linearJuntaFWHTCode_decidesInTime x w (by omega))
  refine PolyBounded.of_forall_le 172 2 fun x => ?_
  set L := (MCSP.encInstance x).length
  have h2n := MCSP.two_pow_le_length_encInstance x
  have hn : x.arity + 1 ≤ L + 1 := by linarith [Nat.lt_two_pow_self (n := x.arity)]
  have h1 : (x.arity + 1) * 2 ^ x.arity ≤ (L + 1) ^ 2 := by
    calc (x.arity + 1) * 2 ^ x.arity
        ≤ (L + 1) * (L + 1) := Nat.mul_le_mul hn (by omega)
      _ = (L + 1) ^ 2 := by ring
  have hpos : 1 ≤ (L + 1) ^ 2 := Nat.one_le_pow 2 (L + 1) (by omega)
  have hmul : 44 * (x.arity + 1) * 2 ^ x.arity = 44 * ((x.arity + 1) * 2 ^ x.arity) := by ring
  omega

/-! ### Constructive `levinKt` upper bounds via padded polynomial-time decoders -/

private theorem levinKt_le_of_computableInO {α : Type} {enc : α ↪ List Bool}
    {G : α → List Bool} {T S : α → ℕ}
    (hG : ComputableInOWithOutput G enc encBits T S) :
    ∃ C c : ℕ, ∀ a : α,
      levinKt (G a) ≤ ((enc a).length + c + Nat.clog 2 (C * (T a + 1)) : ℕ) := by
  obtain ⟨C, ⟨k, State, hfin, tm, htm⟩, _⟩ := hG
  obtain ⟨c_sim, hsim⟩ :=
    DescriptionMethod.exists_etimeBoundedComplexity_universalTM_le_ofMultiTapeTM tm
  refine ⟨C, c_sim, fun a => ?_⟩
  obtain ⟨hrun, htime, _⟩ := htm a
  have htm_le :
      (DescriptionMethod.ofMultiTapeTM tm).etimeBoundedComplexity (C * (T a + 1)) (G a) ≤
        ((enc a).length : ℕ∞) :=
    DescriptionMethod.etimeBoundedComplexity_ofMultiTapeTM_le htime hrun
  calc levinKt (G a)
      ≤ timeBoundedAt (C * (T a + 1)) (G a) + Nat.clog 2 (C * (T a + 1)) :=
        levinKt_le_timeBoundedAt_add _ _
    _ ≤ ((DescriptionMethod.ofMultiTapeTM tm).etimeBoundedComplexity (C * (T a + 1)) (G a) +
        c_sim) + Nat.clog 2 (C * (T a + 1)) :=
        add_le_add_left (hsim (C * (T a + 1)) (G a)) _
    _ ≤ (((enc a).length : ℕ∞) + c_sim) + Nat.clog 2 (C * (T a + 1)) :=
        add_le_add_left (add_le_add_left htm_le _) _
    _ = ((enc a).length + c_sim + Nat.clog 2 (C * (T a + 1)) : ℕ) := by
        rw [Nat.cast_add, Nat.cast_add]

private theorem exists_const_levinKt_le_of_pad {α : Type} {enc : α ↪ List Bool}
    {f : α × ℕ → List Bool} {ν : α → ℕ}
    (hf : ComputableInPolyTime f (encProd enc encUnary) encBits)
    (hν : ComputableInPolyTime ν enc encUnary) :
    ∃ C : ℕ, ∀ a : α,
      levinKt (f (a, 2 ^ ν a)) ≤ (C * ((enc a).length + ν a + 1) : ℕ) := by
  obtain ⟨C0, D, hO⟩ := hf.exists_computableInO_pad hν
  obtain ⟨C1, c_sim, hKt⟩ := levinKt_le_of_computableInO hO
  refine ⟨C1 * C0 + C1 + D + c_sim + 2, fun a => ?_⟩
  set L := (enc a).length
  set n := ν a
  have hclog : Nat.clog 2 (C1 * (C0 * 2 ^ (D * n) * (L + 1) ^ D + 1)) ≤
      (C1 * C0 + C1) + D * n + D * (L + 1) := by
    rw [Nat.clog_le_iff_le_pow one_lt_two]
    have hL : (L + 1) ^ D ≤ 2 ^ (D * (L + 1)) :=
      (Nat.pow_le_pow_left Nat.lt_two_pow_self.le D).trans_eq (by rw [← pow_mul, mul_comm])
    have hA : C1 * C0 + C1 ≤ 2 ^ (C1 * C0 + C1) := Nat.lt_two_pow_self.le
    have hpos1 : 1 ≤ 2 ^ (D * n) * (L + 1) ^ D :=
      Nat.mul_pos (Nat.two_pow_pos (D * n)) (Nat.pow_pos (Nat.succ_pos L))
    calc C1 * (C0 * 2 ^ (D * n) * (L + 1) ^ D + 1)
        = C1 * C0 * (2 ^ (D * n) * (L + 1) ^ D) + C1 := by ring
      _ ≤ (C1 * C0 + C1) * (2 ^ (D * n) * (L + 1) ^ D) := by
          rw [Nat.add_mul]
          exact Nat.add_le_add_left (Nat.le_mul_of_pos_right C1 hpos1) _
      _ ≤ 2 ^ (C1 * C0 + C1) * (2 ^ (D * n) * 2 ^ (D * (L + 1))) :=
          Nat.mul_le_mul hA (Nat.mul_le_mul_left _ hL)
      _ = 2 ^ ((C1 * C0 + C1) + D * n + D * (L + 1)) := by
          rw [← pow_add, ← pow_add, ← add_assoc]
  refine (hKt a).trans ?_
  exact_mod_cast (by
    have h1 : D * n + D * (L + 1) = D * (L + n + 1) := by ring
    have h2 : (C1 * C0 + C1 + D + c_sim + 2) * (L + n + 1) =
        (C1 * C0 + C1 + c_sim + 1) * (L + n + 1) + D * (L + n + 1) + (L + n + 1) := by ring
    have h3 : C1 * C0 + C1 + c_sim ≤ (C1 * C0 + C1 + c_sim + 1) * (L + n + 1) :=
      Nat.le_trans (by omega) (Nat.le_mul_of_pos_right _ (by omega))
    omega : L + c_sim + Nat.clog 2 (C1 * (C0 * 2 ^ (D * n) * (L + 1) ^ D + 1)) ≤
      (C1 * C0 + C1 + D + c_sim + 2) * (L + n + 1))

/-! #### Structured OBDD witness and `levinKt` bound -/

/-- Explicit witness encoding a layered read-once branching program together with its variable
ordering. -/
private structure OBDDWitness where
  /-- Variable order as a list of coordinate indices. -/
  perm : List ℕ
  /-- Start state index. -/
  start : ℕ
  /-- Acceptance lookup table indexed by final state. -/
  accept : List Bool
  /-- Per-layer transition table `(next_false, next_true)` indexed by state. -/
  layers : List (List (ℕ × ℕ))

/-- Right-nested encoding of `OBDDWitness`: `(perm, (start, (accept, layers)))`. -/
private enc_structure encOBDD : OBDDWitness where
  perm : (encList encNat), start : encNat, accept : encBits,
  layers : (encList (encList (encProd encNat encNat)))

private def evalOBDD (ob : OBDDWitness) (idx : ℕ) : Bool :=
  let finalState :=
    (ob.perm.zip ob.layers).foldl (fun state p =>
      let bit := idx.bits.getD (min ob.perm.length p.1) false
      let pair := p.2.getD (min p.2.length state) (0, 0)
      if bit then pair.2 else pair.1) ob.start
  ob.accept.getD (min ob.accept.length finalState) false

private def decodeOBDD (p : OBDDWitness × ℕ) : List Bool :=
  (List.range p.2).map fun idx => evalOBDD p.1 idx

private theorem computableInPolyTime_evalOBDD :
    ComputableInPolyTime (fun p : OBDDWitness × ℕ => evalOBDD p.1 p.2)
      (encProd encOBDD encUnary) encBool := by
  let encPar := encProd encBits encUnary
  let encElem := encProd encNat (encList (encProd encNat encNat))
  let stepFn : (List Bool × ℕ) → ℕ → (ℕ × List (ℕ × ℕ)) → ℕ := fun par state elem =>
    let bit := par.1.getD (min par.2 elem.1) false
    let pair := elem.2.getD (min elem.2.length state) (0, 0)
    if bit then pair.2 else pair.1
  have hstep : ComputableInPolyTime
      (fun q : ((List Bool × ℕ) × ℕ) × (ℕ × List (ℕ × ℕ)) => stepFn q.1.1 q.1.2 q.2)
      (encProd (encProd encPar encNat) encElem) encNat := by
    polytime [stepFn, encPar, encElem]
  -- Bound intermediate state encoding length by `(encOBDD ob).length` for `foldlWith`.
  have hstate_le : ∀ (ob : OBDDWitness) (idx i : ℕ),
      (encNat (((ob.perm.zip ob.layers).take i).foldl
        (stepFn (idx.bits, ob.perm.length)) ob.start)).length ≤ (encOBDD ob).length := by
    intro ob idx i
    have hstep_mem : ∀ l : List (ℕ × List (ℕ × ℕ)),
        (∀ elem ∈ l, elem.2 ∈ ob.layers) → ∀ st, (encNat st).length ≤ (encOBDD ob).length →
        (encNat (l.foldl (stepFn (idx.bits, ob.perm.length)) st)).length ≤
          (encOBDD ob).length := by
      intro l hl st hst
      induction l generalizing st with
      | nil => exact hst
      | cons elem rest ih =>
        apply ih (fun e he => hl e (List.mem_cons_of_mem _ he))
        have he_mem : elem.2 ∈ ob.layers := hl elem (List.mem_cons_self ..)
        dsimp only [stepFn]
        by_cases hlt : min elem.2.length st < elem.2.length
        · rw [List.getD_eq_getElem _ _ hlt]
          set pr := elem.2[min elem.2.length st]'hlt
          have h12 : (encProd encNat encNat pr).length ≤ (encOBDD ob).length :=
            (((List.le_sum_of_mem (List.mem_map_of_mem (List.getElem_mem hlt))).trans
              (sum_length_le_length_encList _ elem.2)).trans
              ((List.le_sum_of_mem (List.mem_map_of_mem he_mem)).trans
                (sum_length_le_length_encList _ ob.layers))).trans (encOBDD_layers_length_le ob)
          split_ifs <;> exact le_trans (by enc_len) h12
        · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hlt)]
          split_ifs <;> simp [encNat_apply]
    exact hstep_mem _ (fun elem he => (List.of_mem_zip (List.mem_of_mem_take he)).2)
      ob.start (encOBDD_start_length_le ob)
  have hfinal : ComputableInPolyTime
      (fun p : OBDDWitness × ℕ =>
        (p.1.perm.zip p.1.layers).foldl (stepFn (p.2.bits, p.1.perm.length)) p.1.start)
      (encProd encOBDD encUnary) encNat :=
    ComputableInPolyTime.foldlWith (encA := encElem) (encL := encList encElem) (encP := encPar)
      (encB := encNat) (by polytime [encPar]) (by polytime [encElem])
      (by polytime) hstep
      (B := fun p : OBDDWitness × ℕ => (encOBDD p.1).length)
      ((ComputableInPolyTime.fst encOBDD encUnary).polyBounded_length)
      (fun p i _ => hstate_le p.1 p.2 i)
  polytime [evalOBDD]

private theorem computableInPolyTime_decodeOBDD :
    ComputableInPolyTime decodeOBDD (encProd encOBDD encUnary) encBits := by
  have := computableInPolyTime_evalOBDD
  have hlist : ComputableInPolyTime decodeOBDD (encProd encOBDD encUnary) (encList encBool) := by
    polytime [decodeOBDD]
  exact (bits_encList_polyTime encBool).2.comp hlist

private def obddWitnessOf {n w : ℕ} (π : Equiv.Perm (Fin n)) (P : ReadOnceProgram n (Fin w) Bool) :
    OBDDWitness where
  perm := List.ofFn fun i : Fin n => (π i).val
  start := P.start.val
  accept := List.ofFn fun q : Fin w => P.accept q
  layers := List.ofFn fun i : Fin n =>
    List.ofFn fun q : Fin w => ((P.step i q false).val, (P.step i q true).val)

private theorem decodeOBDD_obddWitnessOf (x : MCSP.Instance) {π : Equiv.Perm (Fin x.arity)}
    {P : ReadOnceProgram x.arity (Fin x.threshold) Bool}
    (hP : ∀ a : BitString x.arity, P.eval (a ∘ π) = x.function a) :
    decodeOBDD (obddWitnessOf π P, 2 ^ (obddWitnessOf π P).perm.length) = List.ofFn x.table := by
  let n := x.arity
  let w := x.threshold
  let perm : List ℕ := List.ofFn fun i : Fin n => (π i).val
  let accept : List Bool := List.ofFn fun q : Fin w => P.accept q
  let layers : List (List (ℕ × ℕ)) := List.ofFn fun i : Fin n =>
    List.ofFn fun q : Fin w => ((P.step i q false).val, (P.step i q true).val)
  have hplen : (obddWitnessOf π P).perm.length = n := by simp [obddWitnessOf, n]
  rw [hplen]
  apply List.ext_getElem (by simp [decodeOBDD, n])
  intro idx h1 _
  have hidx : idx < 2 ^ n := by simpa [decodeOBDD] using h1
  simp only [decodeOBDD, List.getElem_map, List.getElem_range, List.getElem_ofFn]
  let word : BitString n := decodeBit n idx ∘ π
  -- Simulate the first `k` layers of `P` via the witness fold.
  have hfold : ∀ (k : ℕ) (hk : k ≤ n),
      ((perm.zip layers).take k).foldl (fun state p =>
        let bit := idx.bits.getD (min perm.length p.1) false
        let pair := p.2.getD (min p.2.length state) (0, 0)
        if bit then pair.2 else pair.1) P.start.val =
      (Fin.foldl k (fun s (i : Fin k) =>
        P.step ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ s
          (word ⟨i.val, lt_of_lt_of_le i.isLt hk⟩)) P.start).val := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hlen_zip : (perm.zip layers).length = n := by simp [perm, layers]
      have hlt_zip : k < (perm.zip layers).length := by omega
      rw [List.take_succ_eq_append_getElem hlt_zip, List.foldl_append, List.foldl_cons,
        List.foldl_nil, ih (by omega), Fin.foldl_succ_last]
      set fk : Fin n := ⟨k, hk⟩
      set q := Fin.foldl k (fun s (i : Fin k) =>
        P.step ⟨i.val, lt_of_lt_of_le i.isLt (by omega)⟩ s
          (word ⟨i.val, lt_of_lt_of_le i.isLt (by omega)⟩)) P.start
      have hget : (perm.zip layers)[k]'hlt_zip =
          ((π fk).val, List.ofFn fun s : Fin w =>
            ((P.step fk s false).val, (P.step fk s true).val)) := by simp [perm, layers, fk]
      rw [hget]
      have hmin1 : min perm.length (π fk).val = (π fk).val :=
        Nat.min_eq_right
          ((List.length_ofFn (f := fun i : Fin n => (π i).val)).symm ▸ (π fk).isLt.le)
      have hbit : idx.bits.getD (min perm.length (π fk).val) false = word fk := by
        rw [hmin1, Turing.MultiTapeTM.BinarySub.bits_getD]
        rfl
      have hmin2 : min (List.ofFn fun s : Fin w =>
          ((P.step fk s false).val, (P.step fk s true).val)).length q.val = q.val :=
        Nat.min_eq_right ((List.length_ofFn ..).symm ▸ q.isLt.le)
      have hpair : (List.ofFn fun s : Fin w =>
          ((P.step fk s false).val, (P.step fk s true).val)).getD
          (min (List.ofFn fun s : Fin w =>
            ((P.step fk s false).val, (P.step fk s true).val)).length q.val) (0, 0) =
          ((P.step fk q false).val, (P.step fk q true).val) := by
        rw [hmin2, List.getD_eq_getElem _ _ ((List.length_ofFn ..).symm ▸ q.isLt)]
        simp
      rw [hbit, hpair]
      simp only [Fin.val_last, Fin.val_castSucc]
      change (if word fk then (P.step fk q true).val else (P.step fk q false).val) =
        (P.step fk q (word fk)).val
      cases word fk <;> rfl
  have hfinal := hfold n le_rfl
  rw [List.take_of_length_le (by simp [perm, layers])] at hfinal
  dsimp only [evalOBDD, obddWitnessOf]
  change accept.getD (min accept.length _) false = x.table ⟨idx, hidx⟩
  rw [hfinal]
  let qf : Fin w := P.finalState word
  have hacc_len : accept.length = w := List.length_ofFn
  have hmin_acc : min accept.length qf.val = qf.val :=
    Nat.min_eq_right (hacc_len.symm ▸ qf.isLt.le)
  change accept.getD (min accept.length qf.val) false = x.table ⟨idx, hidx⟩
  rw [hmin_acc, List.getD_eq_getElem _ _ (hacc_len.symm ▸ qf.isLt)]
  simp only [accept, List.getElem_ofFn]
  change P.eval (decodeBit n idx ∘ π) = x.table ⟨idx, hidx⟩
  rw [hP (decodeBit n idx), function_decodeBit x hidx]

private theorem length_encOBDD_obddWitnessOf_le {n w : ℕ} (π : Equiv.Perm (Fin n))
    (P : ReadOnceProgram n (Fin w) Bool) :
    (encOBDD (obddWitnessOf π P)).length + (obddWitnessOf π P).perm.length + 1 ≤
      128 * (w * Nat.clog 2 (w + 2) * (n + 1) + (n + 1) ^ 2) := by
  have hw_pos : 1 ≤ w := by
    have := P.start.isLt
    omega
  set Lc := Nat.clog 2 (w + 2)
  have hclog_pos : 1 ≤ Lc := by
    have h := (Nat.lt_clog_iff_pow_lt one_lt_two (x := w + 2) (y := 0)).mpr (by omega)
    omega
  let ob := obddWitnessOf π P
  have hencNat_q : ∀ q : Fin w, (encNat q.val).length ≤ Lc := fun q => by
    rw [encNat_apply, Nat.size_eq_bits_len, Nat.size_le]
    exact (lt_of_lt_of_le q.isLt (by omega)).trans_le (Nat.le_pow_clog one_lt_two (w + 2))
  have hencNat_i : ∀ i : Fin n, (encNat i.val).length ≤ n := fun i => by
    rw [encNat_apply, Nat.size_eq_bits_len, Nat.size_le]
    exact i.isLt.trans Nat.lt_two_pow_self
  -- Bound the four encoded fields `perm`, `start`, `accept`, and `layers`.
  have hperm_len : (encList encNat ob.perm).length ≤ n * (2 * n + 1) := by
    rw [length_encList]
    have hle : ∀ a ∈ ob.perm.map (fun m => 2 * (encNat m).length + 1), a ≤ 2 * n + 1 := by
      rintro a ha
      obtain ⟨m, hm, rfl⟩ := List.mem_map.mp ha
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hm
      have := hencNat_i (π i)
      omega
    exact (List.sum_le_length_nsmul _ _ hle).trans_eq (by simp [ob, obddWitnessOf])
  have hlayer_len : ∀ lay ∈ ob.layers,
      (encList (encProd encNat encNat) lay).length ≤ w * (6 * Lc + 3) := by
    rintro lay hlay
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hlay
    rw [length_encList]
    have hle : ∀ a ∈ (List.ofFn fun q : Fin w =>
        ((P.step i q false).val, (P.step i q true).val)).map
        (fun pr => 2 * (encProd encNat encNat pr).length + 1), a ≤ 6 * Lc + 3 := by
      rintro a ha
      obtain ⟨pr, hpr, rfl⟩ := List.mem_map.mp ha
      obtain ⟨q, rfl⟩ := List.mem_ofFn.mp hpr
      have h1 := hencNat_q (P.step i q false)
      have h2 := hencNat_q (P.step i q true)
      enc_len
    exact (List.sum_le_length_nsmul _ _ hle).trans_eq (by simp)
  have hlayers_len : (encList (encList (encProd encNat encNat)) ob.layers).length ≤
      n * (2 * (w * (6 * Lc + 3)) + 1) := by
    rw [length_encList]
    have hle : ∀ a ∈ ob.layers.map (fun lay =>
        2 * (encList (encProd encNat encNat) lay).length + 1),
        a ≤ 2 * (w * (6 * Lc + 3)) + 1 := by
      rintro a ha
      obtain ⟨lay, hlay, rfl⟩ := List.mem_map.mp ha
      have := hlayer_len lay hlay
      omega
    exact (List.sum_le_length_nsmul _ _ hle).trans_eq (by simp [ob, obddWitnessOf])
  have hstart_len : (encNat ob.start).length ≤ Lc := hencNat_q P.start
  have hlen_ob : (encOBDD ob).length =
      2 * (encList encNat ob.perm).length + 1 +
      (2 * (encNat ob.start).length + 1 +
      (2 * (encBits ob.accept).length + 1 +
      (encList (encList (encProd encNat encNat)) ob.layers).length)) := by
    simp only [encOBDD_apply, length_encProd]
  have hplen : ob.perm.length = n := by simp [ob, obddWitnessOf]
  have hacc_len : (encBits ob.accept).length = w := by simp [ob, obddWitnessOf]
  change (encOBDD ob).length + ob.perm.length + 1 ≤ _
  rw [hlen_ob, hplen, hacc_len]
  have h1 : n * (2 * n + 1) ≤ 2 * (n + 1) ^ 2 := by nlinarith
  have h2 : w ≤ w * Lc * (n + 1) := by
    have : 1 ≤ Lc * (n + 1) := Nat.mul_pos hclog_pos (Nat.succ_pos n)
    calc w = w * 1 := (Nat.mul_one w).symm
      _ ≤ w * (Lc * (n + 1)) := Nat.mul_le_mul_left w this
      _ = w * Lc * (n + 1) := (Nat.mul_assoc w Lc (n + 1)).symm
  have h3 : Lc ≤ w * Lc * (n + 1) := by
    calc Lc = 1 * Lc * 1 := by ring
      _ ≤ w * Lc * (n + 1) := Nat.mul_le_mul (Nat.mul_le_mul_right Lc hw_pos) (by omega)
  have h4 : n * (2 * (w * (6 * Lc + 3)) + 1) ≤ 18 * (w * Lc * (n + 1)) + (n + 1) ^ 2 := by
    have h3w : 3 * w ≤ 3 * (w * Lc) := Nat.mul_le_mul_left 3 (Nat.le_mul_of_pos_right w hclog_pos)
    nlinarith
  have h5 : 1 ≤ (n + 1) ^ 2 := Nat.one_le_pow 2 (n + 1) (by omega)
  have h6 : n ≤ (n + 1) ^ 2 := by nlinarith
  omega

/-- **Constructive `levinKt` upper bound for unknown-order OBDDs**. -/
theorem exists_const_levinKt_le_of_mem_permOBDDWidthMCSP :
    ∃ C : ℕ, ∀ x ∈ PermOBDDWidthMCSP,
      levinKt (List.ofFn x.table) ≤
        (C * (x.threshold * Nat.clog 2 (x.threshold + 2) * (x.arity + 1) +
          (x.arity + 1) ^ 2) : ℕ) := by
  have hν : ComputableInPolyTime (fun ob : OBDDWitness => ob.perm.length) encOBDD encUnary := by
    polytime
  obtain ⟨C0, hpad⟩ := exists_const_levinKt_le_of_pad computableInPolyTime_decodeOBDD hν
  refine ⟨C0 * 128 + 128, fun x ⟨π, P, hP⟩ => ?_⟩
  rw [← decodeOBDD_obddWitnessOf x hP]
  refine (hpad (obddWitnessOf π P)).trans ?_
  exact_mod_cast (by
    calc C0 * ((encOBDD (obddWitnessOf π P)).length + (obddWitnessOf π P).perm.length + 1)
        ≤ C0 * (128 * (x.threshold * Nat.clog 2 (x.threshold + 2) * (x.arity + 1) +
            (x.arity + 1) ^ 2)) :=
          Nat.mul_le_mul_left C0 (length_encOBDD_obddWitnessOf_le π P)
      _ ≤ (C0 * 128 + 128) * (x.threshold * Nat.clog 2 (x.threshold + 2) * (x.arity + 1) +
            (x.arity + 1) ^ 2) := by
          rw [← Nat.mul_assoc]
          exact Nat.mul_le_mul_right _ (Nat.le_add_right _ _))

/-! #### Structured affine-equation witness and `levinKt` bound -/

/-- A single `𝔽₂`-affine linear equation `coeffs ⬝ᵥ x = rhs`. -/
private structure AffEq where
  /-- Coefficient bit vector of the linear form. -/
  coeffs : List Bool
  /-- Target parity bit. -/
  rhs : Bool

/-- Encoding of `AffEq`: framed coefficient bits followed by the target bit. -/
private enc_structure encAffEq : AffEq where
  coeffs : encBits, rhs : encBool

/-- Witness representing an affine subspace of `BitString arity` by a list of defining equations. -/
private structure AffWitness where
  /-- Ambient dimension `n`. -/
  arity : ℕ
  /-- Defining affine equations. -/
  eqs : List AffEq

/-- Encoding of `AffWitness`: unary arity followed by the encoded list of equations. -/
private enc_structure encAff : AffWitness where
  arity : encUnary, eqs : (encList encAffEq)

private def evalAffEq (eq : AffEq) (idx : ℕ) : Bool :=
  (eq.coeffs.zipIdx.foldl (fun acc p => acc ^^ (p.1 && idx.bits.getD p.2 false)) false) == eq.rhs

private def decodeAff (p : AffWitness × ℕ) : List Bool :=
  (List.range p.2).map fun idx => p.1.eqs.all fun eq => evalAffEq eq idx

private theorem computableInPolyTime_evalAffEq :
    ComputableInPolyTime (fun p : ℕ × AffEq => evalAffEq p.2 p.1)
      (encProd encUnary encAffEq) encBool := by
  let encIn := encProd encUnary encAffEq
  let stepAff : List Bool → Bool → (Bool × ℕ) → Bool :=
    fun bits acc r => acc ^^ (r.1 && bits.getD r.2 false)
  have hzip : ComputableInPolyTime (fun p : ℕ × AffEq => p.2.coeffs.zipIdx) encIn
      (encList (encProd encBool encUnary)) := by
    have hbools : ComputableInPolyTime (fun p : ℕ × AffEq => p.2.coeffs) encIn
        (encList encBool) :=
      (bits_encList_polyTime encBool).1.comp (by polytime)
    polytime
  have hfold : ComputableInPolyTime
      (fun p : ℕ × AffEq => p.2.coeffs.zipIdx.foldl (stepAff p.1.bits) false)
      encIn encBool :=
    ComputableInPolyTime.foldlWith (encA := encProd encBool encUnary)
      (encL := encList (encProd encBool encUnary)) (encP := encBits) (encB := encBool)
      (step := stepAff) (by polytime) hzip (by polytime) (by polytime [stepAff])
      (B := fun _ => 1) (PolyBounded.of_forall_le 1 0 fun _ => by simp)
      (fun _ _ _ => by simp [encBool_apply])
  polytime [evalAffEq]

private theorem computableInPolyTime_decodeAff :
    ComputableInPolyTime decodeAff (encProd encAff encUnary) encBits := by
  have := computableInPolyTime_evalAffEq
  have hall : ComputableInPolyTime
      (fun p : (AffWitness × ℕ) × ℕ => p.1.1.eqs.all fun eq => evalAffEq eq p.2)
      (encProd (encProd encAff encUnary) encUnary) encBool := by
    polytime
  have hlist : ComputableInPolyTime decodeAff (encProd encAff encUnary) (encList encBool) := by
    polytime [decodeAff]
  exact (bits_encList_polyTime encBool).2.comp hlist

private theorem foldl_zipIdx_eq_dotProduct {n : ℕ} (h : BitString n) (idx : ℕ) :
    (List.ofFn h).zipIdx.foldl (fun acc p => acc ^^ (p.1 && idx.bits.getD p.2 false)) false =
      h ⬝ᵥ decodeBit n idx := by
  have haux : ∀ (m : ℕ) (hm : m ≤ n),
      (((List.ofFn h).zipIdx).take m).foldl
        (fun acc p => acc ^^ (p.1 && idx.bits.getD p.2 false)) false =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < m), h i * decodeBit n idx i := by
    intro m hm
    induction m with
    | zero => simp [Bool.zero_eq_false]
    | succ m ih =>
      have hlen : ((List.ofFn h).zipIdx).length = n := by simp
      have hlt : m < ((List.ofFn h).zipIdx).length := by omega
      rw [List.take_succ_eq_append_getElem hlt, List.foldl_append, List.foldl_cons,
        List.foldl_nil, ih (by omega)]
      set fm : Fin n := ⟨m, hm⟩
      have hget : ((List.ofFn h).zipIdx)[m]'hlt = (h fm, m) := by simp [fm]
      rw [hget, Turing.MultiTapeTM.BinarySub.bits_getD]
      have hfilt : (Finset.univ.filter fun i : Fin n => i.val < m + 1) =
          insert fm (Finset.univ.filter fun i : Fin n => i.val < m) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        refine ⟨fun hi => if him : i.val = m then Or.inl (Fin.ext him) else Or.inr (by omega),
          fun h => h.elim (fun he => he ▸ Nat.lt_succ_self m) (fun hi => by omega)⟩
      rw [hfilt, Finset.sum_insert (by simp [fm])]
      change _ + (h fm * decodeBit n idx fm) = h fm * decodeBit n idx fm + _
      rw [add_comm]
  have hall := haux n le_rfl
  rw [List.take_of_length_le (by simp), Finset.filter_eq_self.mpr fun i _ => i.isLt] at hall
  exact hall

/-- **Constructive `levinKt` upper bound for affine subspaces**. -/
theorem exists_const_levinKt_le_of_mem_affineSubspaceMCSP :
    ∃ C : ℕ, ∀ x ∈ AffineSubspaceMCSP,
      levinKt (List.ofFn x.table) ≤ (C * (x.threshold + 1) * (x.arity + 1) : ℕ) := by
  have hν : ComputableInPolyTime (fun w : AffWitness => w.arity) encAff encUnary := by
    polytime
  obtain ⟨C0, hpad⟩ := exists_const_levinKt_le_of_pad computableInPolyTime_decodeAff hν
  refine ⟨C0 * 32 + 32, fun x ⟨A, ⟨v₀, hv₀⟩, hcod, hiff⟩ => ?_⟩
  let n := x.arity
  -- Pick a `ZMod 2` basis of the orthogonal complement `W = A.direction⊥` of size `k ≤ threshold`.
  let W : Submodule Bool (BitString n) := BitString.orthogonal A.direction
  have hdimW : Module.finrank Bool W = n - Module.finrank Bool A.direction := by
    have h := BitString.finrank_orthogonal_add_finrank_bool A.direction
    change Module.finrank Bool W + Module.finrank Bool A.direction = Fintype.card (Fin n) at h
    rw [Fintype.card_fin] at h
    omega
  set k := Module.finrank Bool W
  have hk_le : k ≤ x.threshold := by omega
  let WZ := BitString.submoduleZModIso (Fin n) W
  have hdimWZ : Module.finrank (ZMod 2) WZ = k := BitString.finrank_submoduleZModIso W
  let B := Module.finBasis (ZMod 2) WZ
  let hVec : Fin k → BitString n := fun j =>
    (BitString.toZModSpace (Fin n)).symm (B (Fin.cast hdimWZ.symm j)).val
  have hspan_W : ∀ a : BitString n, a ∈ A.direction ↔ ∀ j : Fin k, hVec j ⬝ᵥ a = 0 := by
    intro a
    rw [← BitString.orthogonal_orthogonal_bool A.direction, BitString.mem_orthogonal]
    refine ⟨fun hall j => hall (hVec j) (BitString.mem_submoduleZModIso.mp (B _).property),
      fun hall y hy => ?_⟩
    have hyZ : BitString.toZModSpace (Fin n) y ∈ WZ :=
      BitString.toZModSpace_mem_submoduleZModIso.mpr hy
    have hval : BitString.toZModSpace (Fin n) y =
        ∑ r, B.repr ⟨BitString.toZModSpace (Fin n) y, hyZ⟩ r • (B r).val := by
      simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower] using
        congrArg Subtype.val (B.sum_repr ⟨BitString.toZModSpace (Fin n) y, hyZ⟩).symm
    apply BitString.bitEquiv.symm.injective
    rw [← BitString.toZModSpace_dotProduct, hval, sum_dotProduct, map_zero]
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [smul_dotProduct]
    have hBj : (B r).val = BitString.toZModSpace (Fin n) (hVec (Fin.cast hdimWZ r)) := by
      dsimp only [hVec]
      rw [(BitString.toZModSpace (Fin n)).apply_symm_apply]
      simp
    rw [hBj, BitString.toZModSpace_dotProduct, hall (Fin.cast hdimWZ r), map_zero, smul_zero]
  -- Package the `k` parity equations into `AffWitness` and check decoding and length.
  let eqs : List AffEq := List.ofFn fun j : Fin k => ⟨List.ofFn (hVec j), hVec j ⬝ᵥ v₀⟩
  let wit : AffWitness := ⟨n, eqs⟩
  have hdec_eq : decodeAff (wit, 2 ^ wit.arity) = List.ofFn x.table := by
    apply List.ext_getElem (by simp [decodeAff, wit, n])
    intro idx h1 _
    have hidx : idx < 2 ^ n := by simpa [decodeAff, wit] using h1
    simp only [decodeAff, wit, List.getElem_map, List.getElem_range, List.getElem_ofFn]
    have hiff_eq : (eqs.all fun eq => evalAffEq eq idx) = true ↔ x.table ⟨idx, hidx⟩ = true := by
      rw [← function_decodeBit x hidx, hiff (decodeBit n idx), List.all_eq_true]
      have hAmem : decodeBit n idx ∈ A ↔ decodeBit n idx + v₀ ∈ A.direction := by
        conv_lhs => rw [(AffineSubspace.mk'_eq (p := v₀) hv₀).symm]
        rw [AffineSubspace.mem_mk', vsub_eq_sub, BitString.sub_eq_add]
      rw [hAmem, hspan_W]
      simp only [eqs, List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff]
      refine forall_congr' fun j => ?_
      simp only [evalAffEq, beq_iff_eq, foldl_zipIdx_eq_dotProduct]
      rw [dotProduct_add]
      cases hVec j ⬝ᵥ decodeBit n idx <;> cases hVec j ⬝ᵥ v₀ <;> decide
    cases hL : eqs.all fun eq => evalAffEq eq idx <;> cases hR : x.table ⟨idx, hidx⟩ <;> simp_all
  have hwit_len : (encAff wit).length + wit.arity + 1 ≤ 32 * (x.threshold + 1) * (n + 1) := by
    have heqs_len : (encList encAffEq eqs).length ≤ k * (4 * n + 5) := by
      rw [length_encList]
      have hle : ∀ a ∈ eqs.map (fun eq => 2 * (encAffEq eq).length + 1), a ≤ 4 * n + 5 := by
        rintro a ha
        obtain ⟨eq, heq, rfl⟩ := List.mem_map.mp ha
        obtain ⟨j, rfl⟩ := List.mem_ofFn.mp heq
        enc_len [encAffEq_apply, List.length_ofFn, List.length_singleton]
      exact (List.sum_le_length_nsmul _ _ hle).trans_eq (by simp [eqs])
    have hlen_wit : (encAff wit).length =
        2 * n + 1 + (encList encAffEq eqs).length := by
      simp only [encAff_apply, wit, length_encProd, encUnary_apply, List.length_replicate]
    rw [hlen_wit]
    dsimp only [wit]
    have h1 : k * (4 * n + 5) ≤ x.threshold * (5 * (n + 1)) := Nat.mul_le_mul hk_le (by omega)
    nlinarith
  rw [← hdec_eq]
  refine (hpad wit).trans ?_
  exact_mod_cast (by
    calc C0 * ((encAff wit).length + wit.arity + 1)
        ≤ C0 * (32 * (x.threshold + 1) * (n + 1)) := Nat.mul_le_mul_left C0 hwit_len
      _ ≤ (C0 * 32 + 32) * (x.threshold + 1) * (n + 1) := by nlinarith)

end Cslib.MCSP
