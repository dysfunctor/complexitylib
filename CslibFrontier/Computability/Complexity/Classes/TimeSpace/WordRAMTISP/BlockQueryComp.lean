/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.TimeSpace.WordRAMTISP.FlatSnap
public import CslibFrontier.Computability.Complexity.Classes.TimeSpace.WordRAMTISP.BlockLang
public import CslibFrontier.Computability.Complexity.Classes.TimeSpace.WordRAMTISP.BlockSim
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.ListLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.StreamBatch
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.StreamFoldFinal
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Query-Level Quasilinear Combinators and `ramBlockStaticGuard` Complexity

Develops the query-level quasilinear multi-tape Turing-machine complexity framework (`QN`, `QS`,
`QT`, `QLin`, `QComp`) for `RAMBlockQuery r`, including a generic quasilinear equality checker
(`computableInO_fastEq`, `qcomp_fastEq`), size-screened predicates (`qcomp_size_screen`),
prefiltering (`qcomp_prefilter`), write-table checks (`qcomp_checkWritesWF`), streaming maps,
key/index gathers (`qcomp_gatherByKey`, `qcomp_gatherByIndex`), and `List.zipWith`, and uses them
to prove that `ramBlockStaticGuard A_pow B_pow K_w` runs in quasilinear time and space
(`ramBlockStaticGuard_inO`).

## Main definitions

* `Cslib.WordRAM.QN`, `Cslib.WordRAM.QS`, `Cslib.WordRAM.QT`: encoded query length `N`,
  logarithmic scale `N.size + 1`, and quasilinear budget `(N + 1) * (N.size + 1) ^ D`.
* `Cslib.WordRAM.QLin`, `Cslib.WordRAM.QComp`: linear and quasilinear computability predicates on
  `RAMBlockQuery r`.

## Main results

* `Cslib.WordRAM.qcomp_size_screen`, `Cslib.WordRAM.qcomp_streamMap_writes`,
  `Cslib.WordRAM.qcomp_gatherByKey`, `Cslib.WordRAM.qcomp_gatherByIndex`,
  `Cslib.WordRAM.qcomp_zipWith`, `Cslib.WordRAM.qcomp_fastEq`: compositional `QComp` combinators.
* `Cslib.WordRAM.ramBlockStaticGuard_inO`: `ramBlockStaticGuard` is computable in `QComp`.

## Implementation notes

* `computableInO_fastEq` tests equality of arbitrary encoded values by zipping their bitstreams
  elementwise and checking length agreement, avoiding quadratic comparisons on large snapshots.
* `listMax_encRAMWriteEntry_le` takes unbundled `Fits w e.addr` and `Fits w e.val` hypotheses to
  match the named fields of `RAMSparseSnapshot.WellFormed`.
-/

public section

namespace Cslib.WordRAM

open _root_.Turing _root_.Turing.MultiTapeTM
open _root_.Turing.MultiTapeTM.ComputableInOWithOutput (weaken_same)

private abbrev TMCompO {γ β : Type*} (f : γ → β) (encA : γ ↪ List Bool) (encB : β ↪ List Bool)
    (T S : γ → ℕ) : Prop := MultiTapeTM.ComputableInOWithOutput f encA encB T S

private abbrev TMPoly {γ β : Type*} (f : γ → β) (encA : γ ↪ List Bool) (encB : β ↪ List Bool) :
    Prop := MultiTapeTM.ComputableInPolyTime f encA encB

/-! ### 1. Generic quasilinear equality and bit-size arithmetic helpers -/

private theorem list_eq_iff_zipWith_beq (u v : List Bool) :
    u = v ↔ u.length = v.length ∧
      (List.zipWith (fun a b : ℕ => a == b) (u.map Bool.toNat) (v.map Bool.toNat)).all id =
        true := by
  induction u generalizing v with
  | nil => cases v <;> simp
  | cons a t ih =>
    cases v with
    | nil => simp
    | cons b s => cases a <;> cases b <;> simp [ih s]

private theorem log2_two_mul_add_one_le_size_succ (N : ℕ) : Nat.log2 (2 * N + 1) ≤ N.size + 1 := by
  have h1 : Nat.log2 (2 * N + 1) ≤ (2 * N + 1).size := by
    rw [Nat.log2_eq_log_two]
    exact (Nat.log_lt_of_lt_pow (by omega) (Nat.lt_size_self _)).le
  refine h1.trans (Nat.size_le.mpr ?_)
  rw [pow_succ]
  have := Nat.lt_size_self N
  omega

/-- Quasi-linear equality test for any encoded type via bit-stream zip
(`O((N + 1) * polylog N)`). -/
private theorem computableInO_fastEq {α : Type} [DecidableEq α] (encA : α ↪ List Bool) :
    ∃ d : ℕ, TMCompO (fun p : α × α => decide (p.1 = p.2)) (encProd encA encA) encBool
      (fun p => ((encProd encA encA p).length + 1) * ((encProd encA encA p).length.size + 1) ^ d)
      (fun p =>
        ((encProd encA encA p).length + 1) * ((encProd encA encA p).length.size + 1) ^ d) := by
  -- Phase 1: Compose length comparison with bitstream zip-and-all comparison.
  let encIn := encProd encA encA
  have h1b := ((MultiTapeTM.ComputableInOWithOutput.of_eq (encIn := encA) (encMid := encBits)
    fun _ => rfl).comp_linear (MultiTapeTM.ComputableInOWithOutput.fst encA encA)).of_enc_eq
      (g := fun p : α × α => encA p.1) fun _ => rfl
  have h2b := ((MultiTapeTM.ComputableInOWithOutput.of_eq (encIn := encA) (encMid := encBits)
    fun _ => rfl).comp_linear (MultiTapeTM.ComputableInOWithOutput.snd encA encA)).of_enc_eq
      (g := fun p : α × α => encA p.2) fun _ => rfl
  have hbeq_poly : MultiTapeTM.ComputableInPolyTime (fun p : ℕ × ℕ => p.1 == p.2)
      (encProd encNat encNat) encBool := by polytime
  obtain ⟨d_eq, _, heq_deg⟩ := hbeq_poly.exists_degree
  have hlenEq :=
    heq_deg.inO.comp ((MultiTapeTM.ComputableInOWithOutput.lengthNat.comp_linear h1b).prod
    (MultiTapeTM.ComputableInOWithOutput.lengthNat.comp_linear h2b))
  obtain ⟨d_z, hz0⟩ := computableInO_listZipWith (encA := encNat) (encB := encNat) (encC := encBool)
    (fun p : ℕ × ℕ => p.1 == p.2) hbeq_poly
  have hall := computableInO_listAllTrue.comp
    ((hz0.of_enc_eq (g := fun p : List ℕ × List ℕ => List.zipWith (fun a b : ℕ => a == b) p.1 p.2)
      fun _ => rfl).comp ((MultiTapeTM.ComputableInOWithOutput.bitsToNats.comp_linear h1b).prod
        (MultiTapeTM.ComputableInOWithOutput.bitsToNats.comp_linear h2b)))
  have hAnd := (ComputableInDegree.of_finite (encIn := encProd encBool encBool) (encMid := encBool)
    fun p : Bool × Bool => p.1 && p.2).inO_one
  let D := max d_eq d_z + 2
  refine ⟨D, weaken_same ((hAnd.comp (hlenEq.prod hall)).of_enc_eq fun p => congrArg encBool (by
    dsimp only [Function.comp_apply]
    rw [Bool.eq_iff_iff, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq, ← encA.injective.eq_iff]
    exact list_eq_iff_zipWith_beq (encA p.1) (encA p.2))) (64 * 8 ^ D + 64) fun p => ?_⟩
  -- Phase 2: Bound each component cost by `O((N + 1) * (N.size + 1) ^ D)`.
  dsimp only [Function.comp_apply, encIn]
  set N := (encProd encA encA p).length
  set S := N.size + 1
  set b1 := (encA p.1).map Bool.toNat
  set b2 := (encA p.2).map Bool.toNat
  have hS1 : 1 ≤ S := Nat.succ_pos _
  have hSD1 : 1 ≤ S ^ D := Nat.one_le_pow _ _ hS1
  have hp12 : (encA p.1).length ≤ N ∧ (encA p.2).length ≤ N := by
    have := length_encProd encA encA p
    omega
  have hpow_eq : ((encProd encNat encNat ((encA p.1).length, (encA p.2).length)).length + 1) ^
      d_eq ≤ 8 ^ D * S ^ D :=
    pow_scale_le_of_pos (by decide) hS1 (le_trans (le_max_left _ _) (Nat.le_add_right _ _)) (by
      rw [length_encProd, encNat_apply, Nat.size_eq_bits_len, encNat_apply, Nat.size_eq_bits_len]
      have := Nat.size_le_size hp12.1
      have := Nat.size_le_size hp12.2
      dsimp only [S]
      omega)
  have hbit : ∀ u : List Bool, listMax (fun v => (encNat v).length) (u.map Bool.toNat) ≤ 1 ∧
      (encList encNat (u.map Bool.toNat)).length ≤ 3 * u.length := fun u => by
    have hm : listMax (fun v => (encNat v).length) (u.map Bool.toNat) ≤ 1 :=
      listMax_le fun v hv => by
        obtain ⟨b, _, rfl⟩ := List.mem_map.mp hv
        cases b <;> decide
    have hl := length_encList_le_of_listMax encNat (u.map Bool.toNat) hm
    rw [List.length_map] at hl
    exact ⟨hm, by omega⟩
  have hlog : Nat.log2 (b1.length + b2.length + 1) ≤ S := by
    have hlen_sum : b1.length + b2.length + 1 ≤ 2 * N + 1 := by
      simp only [b1, b2, List.length_map]
      omega
    have h1 : Nat.log2 (b1.length + b2.length + 1) ≤ Nat.log2 (2 * N + 1) := by
      rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]
      exact Nat.log_mono_right hlen_sum
    exact h1.trans (log2_two_mul_add_one_le_size_succ N)
  have hpow_z : (Nat.log2 (b1.length + b2.length + 1) +
      listMax (fun v => (encNat v).length) b1 + listMax (fun v => (encNat v).length) b2 + 1) ^ d_z ≤
      8 ^ D * S ^ D :=
    pow_scale_le_of_pos (by decide) hS1 (le_trans (le_max_right _ _) (Nat.le_add_right _ _)) (by
      have := (hbit (encA p.1)).1
      have := (hbit (encA p.2)).1
      dsimp only [b1, b2] at hlog ⊢
      omega)
  have hlen_le : b1.length + b2.length + 1 ≤ 2 * (N + 1) := by
    simp only [b1, b2, List.length_map]
    omega
  have hz_term : (b1.length + b2.length + 1) * (Nat.log2 (b1.length + b2.length + 1) +
      listMax (fun v => (encNat v).length) b1 + listMax (fun v => (encNat v).length) b2 + 1) ^ d_z ≤
      2 * (8 ^ D * ((N + 1) * S ^ D)) :=
    (Nat.mul_le_mul hlen_le hpow_z).trans_eq (by ring)
  have hpair_n : (encProd (encList encNat) (encList encNat) (b1, b2)).length ≤ 10 * N + 2 := by
    rw [length_encProd]
    dsimp only [b1, b2]
    linarith [(hbit (encA p.1)).2, (hbit (encA p.2)).2]
  have hzip_len :
      (encList encBool (List.zipWith (fun a b => a == b) b1 b2)).length ≤ 5 * N :=
    (length_encList_le encBool _ (b := 2) fun b _ => encBool_length_le_two b).trans
      ((Nat.mul_le_mul_right 5 (by
        simp only [List.length_zipWith, b1, b2, List.length_map]
        omega)).trans_eq (Nat.mul_comm _ _))
  have hpair_b : (encProd encBool encBool ((encA p.1).length == (encA p.2).length,
      (List.zipWith (fun a b : ℕ => a == b) b1 b2).all id)).length ≤ 7 := by
    rw [length_encProd]
    linarith [encBool_length_le_two ((encA p.1).length == (encA p.2).length),
      encBool_length_le_two ((List.zipWith (fun a b : ℕ => a == b) b1 b2).all id)]
  have hN_NS : N ≤ (N + 1) * S ^ D := (Nat.le_succ N).trans (Nat.le_mul_of_pos_right _ hSD1)
  have h8_eq : 8 ^ D * S ^ D ≤ 8 ^ D * ((N + 1) * S ^ D) :=
    Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (Nat.succ_pos N))
  have hmul : (64 * 8 ^ D + 64) * ((N + 1) * S ^ D + 1) =
      64 * (8 ^ D * ((N + 1) * S ^ D)) + 64 * 8 ^ D + 64 * ((N + 1) * S ^ D) + 64 := by ring
  omega

/-- Bit-size bound from a polynomial power inequality `a ^ A ≤ (b + 1) ^ B` with `0 < A`. -/
theorem size_le_of_pow_le_pow {a b A B : ℕ} (hA : 0 < A) (h : a ^ A ≤ (b + 1) ^ B) :
    a.size ≤ B * (b + 1).size + 2 := by
  rcases Nat.eq_zero_or_pos a with rfl | hpos
  · simp
  · have hsz_pos : 0 < a.size := Nat.size_pos.mpr hpos
    have h1 : 2 ^ (a.size - 1) ≤ a := Nat.lt_size.mp (by omega)
    have h2 : 2 ^ ((a.size - 1) * A) ≤ a ^ A := by
      rw [pow_mul]
      exact Nat.pow_le_pow_left h1 A
    have h3 : (b + 1) ^ B < 2 ^ (B * (b + 1).size + 1) := by
      have hpow : (b + 1) ^ B ≤ 2 ^ (B * (b + 1).size) := by
        rw [Nat.mul_comm, pow_mul]
        exact Nat.pow_le_pow_left (Nat.lt_size_self (b + 1)).le B
      exact hpow.trans_lt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))
    have hexp : (a.size - 1) * A < B * (b + 1).size + 1 :=
      (Nat.pow_lt_pow_iff_right (by decide)).mp ((h2.trans h).trans_lt h3)
    have hle : a.size - 1 ≤ (a.size - 1) * A := Nat.le_mul_of_pos_right _ hA
    omega

/-- Bit-size bound `x.size ≤ (K + 2) * S` from `x ≤ K * S` with `1 ≤ S`. -/
theorem size_le_mul_of_le_mul {x K S : ℕ} (hS : 1 ≤ S) (h : x ≤ K * S) :
    x.size ≤ (K + 2) * S := by
  have h1 := (Nat.size_le_size h).trans (Nat.size_mul_le K S)
  have h2 := Nat.size_le_self K
  have h3 := Nat.size_le_self S
  have h4 : K ≤ K * S := Nat.le_mul_of_pos_right K hS
  nlinarith

/-- Uniform encoded-length bound on a list of write entries whose addresses and values fit in `w`
bits with `w ≤ W`. -/
theorem listMax_encRAMWriteEntry_le {w W : ℕ} {ws : List RAMWriteEntry}
    (hw : w ≤ W) (haddr : ∀ e ∈ ws, Fits w e.addr) (hval : ∀ e ∈ ws, Fits w e.val) :
    listMax (fun e => (encRAMWriteEntry e).length) ws ≤ 3 * W + 1 :=
  listMax_le fun e he => (length_encRAMWriteEntry_le w e (haddr e he) (hval e he)).trans (by omega)

/-! ### 2. Query-level quasilinear budget combinators (`QN`, `QS`, `QT`, `QLin`, `QComp`) -/

/-- Encoded bit length `N` of a `RAMBlockQuery r`. -/
abbrev QN {r : ℕ} (q : RAMBlockQuery r) : ℕ := (encRAMBlockQuery r q).length

/-- Logarithmic scale `N.size + 1` of a `RAMBlockQuery r`. -/
abbrev QS {r : ℕ} (q : RAMBlockQuery r) : ℕ := (QN q).size + 1

/-- Quasilinear budget `(N + 1) * (N.size + 1) ^ D` on `RAMBlockQuery r`. -/
abbrev QT {r : ℕ} (D : ℕ) (q : RAMBlockQuery r) : ℕ := (QN q + 1) * (QS q) ^ D

/-- Linear-time/space computability on `RAMBlockQuery r`. -/
abbrev QLin {r : ℕ} {β : Type} (f : RAMBlockQuery r → β) (encB : β ↪ List Bool) : Prop :=
  MultiTapeTM.ComputableInOWithOutput f (encRAMBlockQuery r) encB QN QN

/-- Quasilinear-time/space computability at polylog exponent `D` on `RAMBlockQuery r`. -/
abbrev QComp {r : ℕ} {β : Type} (f : RAMBlockQuery r → β) (encB : β ↪ List Bool)
    (D : ℕ) : Prop :=
  MultiTapeTM.ComputableInOWithOutput f (encRAMBlockQuery r) encB (QT D) (QT D)

section QCompCombinators

variable {r : ℕ}

/-- Monotonicity of `QT` in the polylog exponent. -/
theorem qt_mono {d D : ℕ} (hd : d ≤ D) (q : RAMBlockQuery r) : QT d q ≤ QT D q :=
  Nat.mul_le_mul_left (QN q + 1) (Nat.pow_le_pow_right (Nat.succ_pos _) hd)

/-- Lift a `QComp` certificate to a larger polylog exponent. -/
theorem qcomp_lift {d D : ℕ} {β : Type} {encB : β ↪ List Bool}
    {f : RAMBlockQuery r → β} (hd : d ≤ D) (hf : QComp f encB d) : QComp f encB D :=
  weaken_same (T' := QT D) hf 1 fun q => by
    have := qt_mono hd q
    omega

private theorem qcomp_comp_pow {D d D' C c_n K_l c_l : ℕ} {α β : Type}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {f : α → β} {g : RAMBlockQuery r → α} {T_f : α → ℕ} {e_f w_f : RAMBlockQuery r → ℕ}
    (hC : 1 ≤ C) (hDD' : D ≤ D') (hdD' : d ≤ D') (hD' : 1 ≤ D')
    (hf : MultiTapeTM.ComputableInOWithOutput f encA encB T_f T_f) (hg : QComp g encA D)
    (hTf : ∀ q, T_f (g q) ≤ e_f q + c_n * (QN q + 1) * (w_f q) ^ d)
    (he_f : ∀ q, e_f q ≤ K_l * ((QN q + 1) * QS q) + c_l)
    (hw_f : ∀ q, w_f q ≤ C * QS q) :
    QComp (fun q => f (g q)) encB D' :=
  comp_of_pow_budget (T := QT) (len := QN) (W := QS) (K_l := K_l) (c_l := c_l)
    hC (fun _ => Nat.succ_pos _) hdD' (qt_mono hDD') (fun _ => le_rfl) hf hg hTf
    (fun q => (he_f q).trans (Nat.add_le_add_right
      (Nat.mul_le_mul_left K_l (by simpa only [QT, pow_one] using qt_mono hD' q)) c_l))
    hw_f

/-- Embed `QLin` into `QComp` at any exponent `D`. -/
theorem qcomp_of_lin {D : ℕ} {β : Type} {encB : β ↪ List Bool}
    {f : RAMBlockQuery r → β} (hf : QLin f encB) : QComp f encB D :=
  weaken_same (T' := QT D) hf 1 fun q => by
    have h1 : QN q ≤ QT D q :=
      (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (Nat.one_le_pow D _ (Nat.succ_pos _)))
    dsimp only [QT] at h1 ⊢
    omega

/-- Constant functions are `QComp` at any exponent `D`. -/
theorem qcomp_const {β : Type} {encB : β ↪ List Bool} (c : β) (D : ℕ) :
    QComp (fun _ : RAMBlockQuery r => c) encB D :=
  weaken_same (T' := QT D) (MultiTapeTM.ComputableInOWithOutput.const c) 1 fun q => by
    have h1 : QN q ≤ QT D q :=
      (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (Nat.one_le_pow D _ (Nat.succ_pos _)))
    dsimp only [QT, QN] at h1 ⊢
    omega

/-- Pairing combinator for `QComp`. -/
theorem qcomp_prod {D : ℕ} {β γ : Type} {encB : β ↪ List Bool} {encC : γ ↪ List Bool}
    {f : RAMBlockQuery r → β} {g : RAMBlockQuery r → γ}
    (hf : QComp f encB D) (hg : QComp g encC D) :
    QComp (fun q => (f q, g q)) (encProd encB encC) D :=
  weaken_same (T' := QT D) (hf.prod hg) 2 fun _ => by omega

/-- Boolean conjunction combinator for `QComp`. -/
theorem qcomp_and {D : ℕ} {f g : RAMBlockQuery r → Bool}
    (hf : QComp f encBool D) (hg : QComp g encBool D) :
    QComp (fun q => f q && g q) encBool D :=
  weaken_same (T' := QT D) (hf.and' hg) 4 fun _ => by omega

private theorem qcomp_and_max {d1 d2 : ℕ} {f g : RAMBlockQuery r → Bool}
    (hf : QComp f encBool d1) (hg : QComp g encBool d2) :
    QComp (fun q => f q && g q) encBool (max d1 d2) :=
  qcomp_and (qcomp_lift (le_max_left _ _) hf) (qcomp_lift (le_max_right _ _) hg)

/-- Conditional combinator for `QComp`. -/
theorem qcomp_ite {D : ℕ} {β : Type} {encB : β ↪ List Bool}
    {c : RAMBlockQuery r → Bool} {f g : RAMBlockQuery r → β}
    (hc : QComp c encBool D) (hf : QComp f encB D) (hg : QComp g encB D) :
    QComp (fun q => if c q then f q else g q) encB D :=
  weaken_same (T' := QT D) (hc.ite hf hg) 4 fun q => by split_ifs <;> omega

private theorem qlin_toBits {β : Type} {encB : β ↪ List Bool}
    {f : RAMBlockQuery r → β} (hf : QLin f encB) : QLin (fun q => encB (f q)) encBits :=
  ((MultiTapeTM.ComputableInOWithOutput.of_eq (encIn := encB) (encMid := encBits)
    fun _ => rfl).comp_linear hf).of_enc_eq fun _ => rfl

private theorem qlin_natSize {f : RAMBlockQuery r → ℕ} (hf : QLin f encNat) :
    QLin (fun q => (f q).size) encNat :=
  (MultiTapeTM.ComputableInOWithOutput.lengthNat.comp_linear (qlin_toBits hf)).of_enc_eq fun q =>
    congrArg encNat (Nat.size_eq_bits_len (f q)).symm

private theorem qlin_N (r : ℕ) : QLin (fun q : RAMBlockQuery r => QN q) encNat :=
  (MultiTapeTM.ComputableInOWithOutput.lengthNat.comp_linear
    (MultiTapeTM.ComputableInOWithOutput.of_eq (encIn := encRAMBlockQuery r) (encMid := encBits)
      fun _ => rfl)).of_enc_eq fun _ => rfl

/-- Zero check `q.steps == 0` is `QLin`. -/
theorem qlin_stepsIsZero (r : ℕ) :
    QLin (fun q : RAMBlockQuery r => q.steps == 0) encBool :=
  (MultiTapeTM.ComputableInOWithOutput.natIsZero.comp_linear
    (encRAMBlockQuery_steps_inO r)).of_enc_eq
    fun q => congrArg encBool (by
      dsimp only [Function.comp_apply]
      rw [Bool.eq_iff_iff]
      simp)

/-- Starting write-table projection is `QLin`. -/
theorem qlin_startWrites (r : ℕ) :
    QLin (fun q : RAMBlockQuery r => q.startSnap.writes) (encList encRAMWriteEntry) :=
  ((encRAMSparseSnapshot_writes_inO r).comp_linear (encRAMBlockQuery_startSnap_inO r)).of_enc_eq
    fun _ => rfl

/-- Ending write-table projection is `QLin`. -/
theorem qlin_endWrites (r : ℕ) :
    QLin (fun q : RAMBlockQuery r => q.endSnap.writes) (encList encRAMWriteEntry) :=
  ((encRAMSparseSnapshot_writes_inO r).comp_linear (encRAMBlockQuery_endSnap_inO r)).of_enc_eq
    fun _ => rfl

/-- Starting PC projection is `QLin`. -/
theorem qlin_startPC (r : ℕ) : QLin (fun q : RAMBlockQuery r => q.startSnap.pc) encNat :=
  ((encRAMSparseSnapshot_pc_inO r).comp_linear (encRAMBlockQuery_startSnap_inO r)).of_enc_eq
    fun _ => rfl

/-- Ending PC projection is `QLin`. -/
theorem qlin_endPC (r : ℕ) : QLin (fun q : RAMBlockQuery r => q.endSnap.pc) encNat :=
  ((encRAMSparseSnapshot_pc_inO r).comp_linear (encRAMBlockQuery_endSnap_inO r)).of_enc_eq
    fun _ => rfl

/-- Starting register list projection is `QLin`. -/
theorem qlin_startRegs (r : ℕ) :
    QLin (fun q : RAMBlockQuery r => List.ofFn q.startSnap.regs) (encList encNat) :=
  ((MultiTapeTM.ComputableInOWithOutput.of_eq (encIn := encFinFn r encNat)
    (encMid := encList encNat)
    fun _ => rfl).comp_linear
      ((encRAMSparseSnapshot_regs_inO r).comp_linear (encRAMBlockQuery_startSnap_inO r))).of_enc_eq
    fun _ => rfl

/-- Ending register list projection is `QLin`. -/
theorem qlin_endRegs (r : ℕ) :
    QLin (fun q : RAMBlockQuery r => List.ofFn q.endSnap.regs) (encList encNat) :=
  ((MultiTapeTM.ComputableInOWithOutput.of_eq (encIn := encFinFn r encNat)
    (encMid := encList encNat)
    fun _ => rfl).comp_linear
      ((encRAMSparseSnapshot_regs_inO r).comp_linear (encRAMBlockQuery_endSnap_inO r))).of_enc_eq
    fun _ => rfl

/-- Encoded length of `q.startSnap.writes` is at most `QN q`. -/
theorem q_startWrites_enc_le (q : RAMBlockQuery r) :
    (encList encRAMWriteEntry q.startSnap.writes).length ≤ QN q :=
  (encRAMSparseSnapshot_writes_length_le r q.startSnap).trans
    (encRAMBlockQuery_startSnap_length_le r q)

/-- Encoded length of `q.endSnap.writes` is at most `QN q`. -/
theorem q_endWrites_enc_le (q : RAMBlockQuery r) :
    (encList encRAMWriteEntry q.endSnap.writes).length ≤ QN q :=
  (encRAMSparseSnapshot_writes_length_le r q.endSnap).trans
    (encRAMBlockQuery_endSnap_length_le r q)

/-- Length of `q.inputPrefix` is at most `QN q`. -/
theorem q_inputPrefix_len_le (q : RAMBlockQuery r) :
    q.inputPrefix.length ≤ QN q :=
  (length_le_length_encList encNat _).trans (encRAMBlockQuery_inputPrefix_length_le r q)

/-- Length of `q.endSnap.writes` is at most `QN q`. -/
theorem q_endWrites_len_le (q : RAMBlockQuery r) :
    q.endSnap.writes.length ≤ QN q :=
  (length_le_length_encList encRAMWriteEntry _).trans (q_endWrites_enc_le q)

/-- Length of `q.startSnap.writes` is at most `QN q`. -/
theorem q_startWrites_len_le (q : RAMBlockQuery r) :
    q.startSnap.writes.length ≤ QN q :=
  (length_le_length_encList encRAMWriteEntry _).trans (q_startWrites_enc_le q)

/-- Bit size `(QN q + 1).size` is bounded by `QS q`. -/
theorem size_qn_succ_le_qs (q : RAMBlockQuery r) : (QN q + 1).size ≤ QS q := by
  refine Nat.size_le.mpr ?_
  dsimp only [QS]
  rw [pow_succ]
  have := Nat.lt_size_self (QN q)
  omega

private theorem qcomp_finish_gather {D d K_w : ℕ} {α : Type} {encα : α ↪ List Bool}
    {g : RAMBlockQuery r → Bool} {res : RAMBlockQuery r → List α}
    {sz len : RAMBlockQuery r → ℕ}
    (hg : QComp g encBool D)
    (hgb : TMCompO res (encRAMBlockQuery r) (encList encα)
      (fun q => QN q + QT D q + QT D q + QT D q +
        ((if g q then q.w else 0) + sz q + 1) *
          ((len q + 1) * ((encNat (if g q then q.w else 0)).length + sz q +
            (K_w + 2) * QS q + 1) ^ d + 1))
      (fun q => QN q + QT D q + QT D q + QT D q +
        (len q + 1) * ((encNat (if g q then q.w else 0)).length + sz q +
          (K_w + 2) * QS q + 1) ^ d))
    (hg_w : ∀ q, g q = true → q.w ≤ K_w * QS q)
    (hsz : ∀ q, sz q ≤ QS q + 1)
    (hlen : ∀ q, len q + 1 ≤ 3 * (QN q + 1)) :
    ∃ D', D ≤ D' ∧ QComp (fun q => if g q then res q else []) (encList encα) D' := by
  let D' := max D d + 2
  let C := 8 * K_w + 32
  have hD_le_D' : D ≤ D' := (le_max_left D d).trans (Nat.le_add_right _ 2)
  have hd_le_pred : d ≤ D' - 1 := by
    dsimp only [D']
    omega
  have hD'_pos : 1 ≤ D' := by
    dsimp only [D']
    omega
  have hC1 : 1 ≤ C := by
    dsimp only [C]
    omega
  have hbd (q : RAMBlockQuery r) :
      (QN q + QT D q + QT D q + QT D q +
        ((if g q then q.w else 0) + sz q + 1) *
          ((len q + 1) * ((encNat (if g q then q.w else 0)).length + sz q +
            (K_w + 2) * QS q + 1) ^ d + 1) ≤ (32 * C ^ D' + 32) * (QT D' q + 1)) ∧
      (QN q + QT D q + QT D q + QT D q +
        (len q + 1) * ((encNat (if g q then q.w else 0)).length + sz q +
          (K_w + 2) * QS q + 1) ^ d ≤ (32 * C ^ D' + 32) * (QT D' q + 1)) := by
    have hS1 : 1 ≤ QS q := Nat.succ_pos _
    have hw_eff : (if g q then q.w else 0) ≤ K_w * QS q := by
      split_ifs with hgq
      · exact hg_w q hgq
      · exact Nat.zero_le _
    have hwl : (encNat (if g q then q.w else 0)).length ≤ (K_w + 2) * QS q := by
      rw [encNat_apply, Nat.size_eq_bits_len]
      exact size_le_mul_of_le_mul hS1 hw_eff
    have hN_le : QN q ≤ QT D' q :=
      (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ hS1))
    have hD_le : QT D q ≤ QT D' q := qt_mono hD_le_D' q
    set m := (encNat (if g q then q.w else 0)).length + sz q + (K_w + 2) * QS q + 1
    have hpow : m ^ d ≤ C ^ (D' - 1) * (QS q) ^ (D' - 1) :=
      pow_scale_le_of_pos hC1 hS1 hd_le_pred (by
        have := hsz q
        dsimp only [C, m]
        nlinarith)
    have hC_succ : C * C ^ (D' - 1) = C ^ D' := by
      rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hD'_pos]
    have hS_succ : QS q * (QS q) ^ (D' - 1) = (QS q) ^ D' := by
      rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hD'_pos]
    have hCD_le : C ^ (D' - 1) * (QS q) ^ (D' - 1) ≤ C ^ D' * (QS q) ^ D' :=
      Nat.mul_le_mul (Nat.pow_le_pow_right hC1 (by omega)) (Nat.pow_le_pow_right hS1 (by omega))
    have h1pos : 1 ≤ C ^ (D' - 1) * QT (D' - 1) q :=
      Nat.mul_pos (Nat.one_le_pow _ _ hC1) (Nat.mul_pos (Nat.succ_pos _) (Nat.one_le_pow _ _ hS1))
    have hsp : (len q + 1) * m ^ d ≤ 3 * (C ^ (D' - 1) * QT (D' - 1) q) := by
      refine (Nat.mul_le_mul (hlen q) hpow).trans_eq ?_
      dsimp only [QT]
      ring
    have hsp' : (len q + 1) * m ^ d ≤ 3 * (C ^ D' * QT D' q) := by
      refine (Nat.mul_le_mul (hlen q) (hpow.trans hCD_le)).trans_eq ?_
      dsimp only [QT]
      ring
    have hfac : (if g q then q.w else 0) + sz q + 1 ≤ C * QS q := by
      have := hsz q
      dsimp only [C]
      nlinarith
    have htm : ((if g q then q.w else 0) + sz q + 1) * ((len q + 1) * m ^ d + 1) ≤
        4 * (C ^ D' * QT D' q) :=
      calc _ ≤ (C * QS q) * (4 * (C ^ (D' - 1) * QT (D' - 1) q)) :=
            Nat.mul_le_mul hfac (by omega)
        _ = 4 * ((C * C ^ (D' - 1)) * ((QN q + 1) * (QS q * (QS q) ^ (D' - 1)))) := by
            dsimp only [QT]
            ring
        _ = 4 * (C ^ D' * QT D' q) := by
            dsimp only [QT]
            rw [hC_succ, hS_succ]
    have hmul : (32 * C ^ D' + 32) * (QT D' q + 1) =
        32 * (C ^ D' * QT D' q) + 32 * QT D' q + 32 * C ^ D' + 32 := by ring
    exact ⟨by omega, by omega⟩
  exact ⟨D', hD_le_D',
    qcomp_ite (qcomp_lift hD_le_D' hg)
      (hgb.mono (32 * C ^ D' + 32) (fun q => (hbd q).1) (fun q => (hbd q).2))
      (qcomp_const [] D')⟩

private theorem qcomp_poly_of_log {D K : ℕ} {β γ : Type} {encB : β ↪ List Bool}
    {encC : γ ↪ List Bool} {g : RAMBlockQuery r → β} {h : β → γ}
    (hg : QComp g encB D) (hbd : ∀ q, (encB (g q)).length ≤ K * QS q)
    (hh : MultiTapeTM.ComputableInPolyTime h encB encC) :
    ∃ D', D ≤ D' ∧ QComp (fun q => h (g q)) encC D' := by
  obtain ⟨d, _, hd⟩ := hh.exists_degree
  let D' := max (max D d) 1
  refine ⟨D', le_trans (le_max_left _ _) (le_max_left _ _),
    qcomp_comp_pow (e_f := fun _ => 0) (C := K + 1) (c_n := 1) (K_l := 0) (c_l := 0) (by omega)
      (le_trans (le_max_left _ _) (le_max_left _ _)) (le_trans (le_max_right D d) (le_max_left _ _))
      (le_max_right _ _) hd.inO hg
      (fun q => by
        have hle : ((encB (g q)).length + 1) ^ d ≤ (QN q + 1) * ((encB (g q)).length + 1) ^ d :=
          Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
        simpa only [zero_add, one_mul] using hle)
      (fun _ => Nat.zero_le _)
      (fun q => by
        have := hbd q
        nlinarith [Nat.succ_pos (QN q).size])⟩

/-- Screen a natural-number projection by its bit length before running a polynomial-time
predicate. -/
theorem qcomp_size_screen {K : ℕ} {f : RAMBlockQuery r → ℕ} {scr pred : ℕ × ℕ → Bool}
    (hf : QLin f encNat) (hflen : ∀ q, (encNat (f q)).length ≤ QN q)
    (hscr : MultiTapeTM.ComputableInPolyTime scr (encProd encNat encNat) encBool)
    (hpred : MultiTapeTM.ComputableInPolyTime pred (encProd encNat encNat) encBool)
    (himp : ∀ q, pred (f q, QN q) = true → scr ((f q).size, QN q) = true)
    (hbd : ∀ q, scr ((f q).size, QN q) = true → (f q).size ≤ K * QS q) :
    ∃ D, QComp (fun q => pred (f q, QN q)) encBool D := by
  obtain ⟨d1, _, hsc⟩ := qcomp_poly_of_log (D := 1) (K := 6)
    (qcomp_prod (qcomp_of_lin (qlin_natSize hf)) (qcomp_of_lin (qlin_N r)))
    (fun q => by
      rw [length_encProd]
      dsimp only
      rw [encNat_apply, Nat.size_eq_bits_len, encNat_apply, Nat.size_eq_bits_len]
      have h1 : (f q).size ≤ QN q := by
        rw [← Nat.size_eq_bits_len, ← encNat_apply]
        exact hflen q
      have := Nat.size_le_size h1
      dsimp only [QS]
      omega) hscr
  have hsafe : QComp (fun q => if scr ((f q).size, QN q) then f q else 0) encNat d1 :=
    qcomp_ite hsc (qcomp_of_lin hf) (qcomp_const 0 d1)
  obtain ⟨D, hle, hpr⟩ := qcomp_poly_of_log (K := 2 * K + 8)
    (qcomp_prod hsafe (qcomp_of_lin (qlin_N r)))
    (fun q => by
      rw [length_encProd]
      dsimp only
      have hN : (encNat (QN q)).length ≤ QS q := by
        rw [encNat_apply, Nat.size_eq_bits_len]
        dsimp only [QS]
        omega
      have hS1 : 1 ≤ QS q := Nat.succ_pos _
      split_ifs with hs
      · rw [encNat_apply, Nat.size_eq_bits_len]
        have := hbd q hs
        nlinarith
      · have h0 : (encNat 0).length = 0 := by simp [encNat_apply]
        rw [h0]
        nlinarith) hpred
  exact ⟨D, (qcomp_and (qcomp_lift hle hsc) hpr).of_enc_eq fun q => congrArg encBool (by
    by_cases hp : pred (f q, QN q) = true
    · simp [hp, himp q hp]
    · simp only [Bool.not_eq_true] at hp
      by_cases hs : scr ((f q).size, QN q) = true <;> simp [hp, hs])⟩

private theorem qcomp_prefilter {D K : ℕ} {b : RAMBlockQuery r → ℕ}
    {raw : RAMBlockQuery r → List Bool}
    (hb : QComp b encNat D) (hb_le : ∀ q, b q ≤ K * QS q)
    (hraw : QLin raw encBits) (hraw_le : ∀ q, (raw q).length ≤ QN q) :
    ∃ D', D ≤ D' ∧ QComp (fun q => prefilterFrames (b q) (QN q) (raw q)) encBool D' := by
  obtain ⟨d_pf, hpf⟩ := computableInO_prefilterFrames
  refine ⟨max (max D d_pf) 1, le_trans (le_max_left _ _) (le_max_left _ _),
    qcomp_comp_pow (C := K + 6) (c_n := 1) (K_l := 4 * K + 11) (c_l := 4) (by omega)
      (le_trans (le_max_left _ _) (le_max_left _ _))
      (le_trans (le_max_right D d_pf) (le_max_left _ _)) (le_max_right _ _) hpf
      (qcomp_prod (qcomp_prod hb (qcomp_of_lin (qlin_N r))) (qcomp_of_lin hraw))
      (fun q => Nat.add_le_add_left (Nat.mul_le_mul_right _ (by
        dsimp only
        have := hraw_le q
        omega)) _)
      (fun q => by
        rw [length_encProd, length_encProd]
        dsimp only
        rw [encNat_apply, encNat_apply, Nat.size_eq_bits_len, Nat.size_eq_bits_len, encBits_apply]
        have hb_sz := size_le_mul_of_le_mul (Nat.succ_pos _) (hb_le q)
        have := hraw_le q
        dsimp only [QS] at hb_sz ⊢
        nlinarith [Nat.succ_pos (QN q).size])
      (fun q => by
        dsimp only
        have hb_sz := size_le_mul_of_le_mul (Nat.succ_pos _) (hb_le q)
        dsimp only [QS] at hb_sz ⊢
        nlinarith [Nat.succ_pos (QN q).size])⟩

private theorem qcomp_checkWritesWF {D K_w : ℕ} {g : RAMBlockQuery r → Bool}
    {ws : RAMBlockQuery r → List RAMWriteEntry}
    (hg : QComp g encBool D) (hws : QLin ws (encList encRAMWriteEntry))
    (hws_le : ∀ q, (encList encRAMWriteEntry (ws q)).length ≤ QN q)
    (hg_w : ∀ q, g q = true → q.w ≤ K_w * QS q)
    (hg_max : ∀ q, g q = true →
      listMax (fun e => (encRAMWriteEntry e).length) (ws q) ≤ 3 * q.w + 1) :
    ∃ D', D ≤ D' ∧ QComp (fun q => if g q then checkWritesWF q.w (ws q) else false) encBool D' := by
  obtain ⟨d_wf, hwf⟩ := computableInO_checkWritesWF
  have hw_g := qcomp_ite hg (qcomp_of_lin (encRAMBlockQuery_w_inO r)) (qcomp_const 0 D)
  have hws_g := qcomp_ite hg (qcomp_of_lin hws) (qcomp_const [] D)
  let D' := max (max D d_wf) 1
  have hDD' : D ≤ D' := le_trans (le_max_left _ _) (le_max_left _ _)
  have hres : QComp (fun q => checkWritesWF (if g q then q.w else 0) (if g q then ws q else []))
      encBool D' :=
    qcomp_comp_pow (f := fun p : ℕ × List RAMWriteEntry => checkWritesWF p.1 p.2)
      (D' := D') (C := 4 * K_w + 16) (c_n := 1) (K_l := 3) (c_l := 1) (by omega) hDD'
      (le_trans (le_max_right D d_wf) (le_max_left _ _)) (le_max_right _ _) hwf
      (qcomp_prod hw_g hws_g)
      (fun q => Nat.add_le_add_left (Nat.mul_le_mul_right _ (by
        dsimp only
        split_ifs
        · have := (length_le_length_encList encRAMWriteEntry _).trans (hws_le q)
          omega
        · simp)) _)
      (fun q => by
        rw [length_encProd]
        dsimp only
        split_ifs
        · have := encRAMBlockQuery_w_length_le r q
          have := hws_le q
          dsimp only [QN] at *
          nlinarith [Nat.succ_pos (QN q).size]
        · simp [encNat_apply])
      (fun q => by
        dsimp only
        split_ifs with hgq
        · have hw_le := hg_w q hgq
          have hw_sz := size_le_mul_of_le_mul (Nat.succ_pos _) hw_le
          have hmax := hg_max q hgq
          nlinarith [Nat.succ_pos (QN q).size]
        · simp only [Nat.size_zero, listMax, List.map_nil, List.foldr_nil]
          nlinarith [Nat.succ_pos (QN q).size])
  exact ⟨D', hDD', (qcomp_ite (qcomp_lift hDD' hg) hres (qcomp_const false D')).of_enc_eq fun q =>
    congrArg encBool (by split_ifs <;> rfl)⟩

/-- Guarded quasilinear `List.map` over a write-entry list on `RAMBlockQuery r`. -/
theorem qcomp_streamMap_writes {D K_w : ℕ} {β : Type} {encB : β ↪ List Bool}
    {g : RAMBlockQuery r → Bool} {ws : RAMBlockQuery r → List RAMWriteEntry}
    (hg : QComp g encBool D) (hws : QLin ws (encList encRAMWriteEntry))
    (hws_le : ∀ q, (encList encRAMWriteEntry (ws q)).length ≤ QN q)
    {f : RAMWriteEntry → β} (hf : MultiTapeTM.ComputableInPolyTime f encRAMWriteEntry encB)
    (hg_bd : ∀ q, g q = true →
      listMax (fun e => (encRAMWriteEntry e).length) (ws q) ≤ 3 * (K_w * QS q) + 1) :
    ∃ D', D ≤ D' ∧ QComp (fun q => if g q then (ws q).map f else []) (encList encB) D' := by
  obtain ⟨d_m, hm⟩ := ComputableInOWithOutput.streamMap hf
  have hws_g := qcomp_ite hg (qcomp_of_lin hws) (qcomp_const [] D)
  let D' := max (max D d_m) 1
  have hDD' : D ≤ D' := le_trans (le_max_left _ _) (le_max_left _ _)
  refine ⟨D', hDD', (qcomp_comp_pow (C := 4 * K_w + 16) (c_n := 1) (K_l := 1) (c_l := 0) (by omega)
    hDD' (le_trans (le_max_right D d_m) (le_max_left _ _)) (le_max_right _ _) hm hws_g
    (fun q => Nat.add_le_add_left (Nat.mul_le_mul_right _ (by
      split_ifs
      · have := (length_le_length_encList encRAMWriteEntry _).trans (hws_le q)
        omega
      · simp)) _)
    (fun q => by
      split_ifs
      · have := hws_le q
        nlinarith [Nat.succ_pos (QN q).size]
      · simp)
    (fun q => by
      split_ifs with hgq
      · have := hg_bd q hgq
        nlinarith [Nat.succ_pos (QN q).size]
      · simp only [listMax, List.map_nil, List.foldr_nil]
        nlinarith [Nat.succ_pos (QN q).size])).of_enc_eq fun q => congrArg (encList encB) (by
          split_ifs <;> rfl)⟩

/-- Guarded quasilinear `gatherByKey` combinator on `RAMBlockQuery r`. -/
theorem qcomp_gatherByKey {D K_w : ℕ} {α : Type} {encα : α ↪ List Bool}
    (defaultVal : α) {g : RAMBlockQuery r → Bool}
    {dict : RAMBlockQuery r → List (ℕ × α)} {qs : RAMBlockQuery r → List ℕ}
    (hg : QComp g encBool D)
    (hdict : QComp (fun q => if g q then dict q else []) (encList (encProd encNat encα)) D)
    (hqs : QComp (fun q => if g q then qs q else []) (encList encNat) D)
    (hg_w : ∀ q, g q = true → q.w ≤ K_w * QS q)
    (hdict_len : ∀ q, g q = true → (dict q).length ≤ QN q)
    (hqs_len : ∀ q, g q = true → (qs q).length ≤ QN q)
    (hdict_bd : ∀ q, g q = true → ∀ p ∈ dict q,
      (encNat p.1).length ≤ (K_w + 2) * QS q ∧ (encα p.2).length ≤ (K_w + 2) * QS q)
    (hqs_bd : ∀ q, g q = true → ∀ a ∈ qs q, (encNat a).length ≤ (K_w + 2) * QS q) :
    ∃ D', D ≤ D' ∧
      QComp (fun q => if g q then gatherByKey q.w defaultVal (dict q) (qs q) else [])
        (encList encα) D' := by
  have hw_g := qcomp_ite hg (qcomp_of_lin (encRAMBlockQuery_w_inO r)) (qcomp_const 0 D)
  obtain ⟨_, hgbk⟩ := computableInO_gatherByKey (encα := encα) (encIn := encRAMBlockQuery r)
    defaultVal hw_g hdict hqs (M := fun q => (K_w + 2) * QS q)
    (fun q p hp => let ⟨hgq, hp'⟩ := List.mem_ite_nil_right.mp hp; hdict_bd q hgq p hp')
    (fun q a ha => let ⟨hgq, ha'⟩ := List.mem_ite_nil_right.mp ha; hqs_bd q hgq a ha')
  obtain ⟨D', hDD', hfin⟩ := qcomp_finish_gather hg hgbk hg_w
    (fun q => (Nat.size_le_size (by
      split_ifs with hgq
      · exact hqs_len q hgq
      · simp only [List.length_nil, Nat.zero_le])).trans (by
        dsimp only [QS]
        omega))
    (fun q => by
      split_ifs with hgq
      · have := hdict_len q hgq
        have := hqs_len q hgq
        omega
      · simp only [List.length_nil]
        omega)
  exact ⟨D', hDD', hfin.of_enc_eq fun q => congrArg (encList encα) (by split_ifs <;> rfl)⟩

/-- Guarded quasilinear `gatherByIndex` combinator on `RAMBlockQuery r`. -/
theorem qcomp_gatherByIndex {D K_w : ℕ} {α : Type} {encα : α ↪ List Bool}
    (defaultVal : α) {g : RAMBlockQuery r → Bool}
    {tab : RAMBlockQuery r → List α} {qs : RAMBlockQuery r → List ℕ}
    (hg : QComp g encBool D)
    (htab : QComp (fun q => if g q then tab q else []) (encList encα) D)
    (hqs : QComp (fun q => if g q then qs q else []) (encList encNat) D)
    (hg_w : ∀ q, g q = true → q.w ≤ K_w * QS q)
    (htab_len : ∀ q, g q = true → (tab q).length ≤ QN q + 1)
    (hqs_len : ∀ q, g q = true → (qs q).length ≤ QN q)
    (htab_bd : ∀ q, g q = true → ∀ v ∈ tab q, (encα v).length ≤ (K_w + 2) * QS q)
    (hqs_bd : ∀ q, g q = true → ∀ a ∈ qs q, (encNat a).length ≤ (K_w + 2) * QS q) :
    ∃ D', D ≤ D' ∧
      QComp (fun q => if g q then gatherByIndex q.w defaultVal (tab q) (qs q) else [])
        (encList encα) D' := by
  have hw_g := qcomp_ite hg (qcomp_of_lin (encRAMBlockQuery_w_inO r)) (qcomp_const 0 D)
  obtain ⟨_, hgbi⟩ := computableInO_gatherByIndex (encα := encα) (encIn := encRAMBlockQuery r)
    defaultVal hw_g htab hqs (M := fun q => (K_w + 2) * QS q)
    (fun q v hv => let ⟨hgq, hv'⟩ := List.mem_ite_nil_right.mp hv; htab_bd q hgq v hv')
    (fun q a ha => let ⟨hgq, ha'⟩ := List.mem_ite_nil_right.mp ha; hqs_bd q hgq a ha')
  have hsum : ∀ q, (if g q then tab q else []).length + (if g q then qs q else []).length ≤
      2 * QN q + 1 := fun q => by
    split_ifs with hgq
    · have := htab_len q hgq
      have := hqs_len q hgq
      omega
    · simp
  obtain ⟨D', hDD', hfin⟩ := qcomp_finish_gather hg hgbi hg_w
    (fun q => (Nat.size_le_size (hsum q)).trans (Nat.size_le.mpr (by
      dsimp only [QS]
      rw [pow_succ, pow_succ]
      have := Nat.lt_size_self (QN q)
      omega)))
    (fun q => by
      have := hsum q
      omega)
  exact ⟨D', hDD', hfin.of_enc_eq fun q => congrArg (encList encα) (by split_ifs <;> rfl)⟩

/-- Guarded quasilinear `List.zipWith` combinator on `RAMBlockQuery r`. -/
theorem qcomp_zipWith {D K : ℕ} {α β γ : Type}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {encC : γ ↪ List Bool}
    (f : α × β → γ) (hf : MultiTapeTM.ComputableInPolyTime f (encProd encA encB) encC)
    {g : RAMBlockQuery r → Bool} {xs : RAMBlockQuery r → List α} {ys : RAMBlockQuery r → List β}
    (hxs : QComp (fun q => if g q then xs q else []) (encList encA) D)
    (hys : QComp (fun q => if g q then ys q else []) (encList encB) D)
    (hxl : ∀ q, g q = true → (xs q).length ≤ QN q)
    (hyl : ∀ q, g q = true → (ys q).length ≤ QN q)
    (hxM : ∀ q, g q = true → listMax (fun a => (encA a).length) (xs q) ≤ K * QS q)
    (hyM : ∀ q, g q = true → listMax (fun b => (encB b).length) (ys q) ≤ K * QS q) :
    ∃ D', D ≤ D' ∧
      QComp (fun q => if g q then List.zipWith (fun a b => f (a, b)) (xs q) (ys q) else [])
        (encList encC) D' := by
  obtain ⟨d_z, hz0⟩ := computableInO_listZipWith f hf
  let D' := max (max D d_z) 1
  have hDD' : D ≤ D' := le_trans (le_max_left _ _) (le_max_left _ _)
  have hxl' (q : RAMBlockQuery r) : (if g q then xs q else []).length ≤ QN q := by
    split_ifs with hgq
    · exact hxl q hgq
    · simp
  have hyl' (q : RAMBlockQuery r) : (if g q then ys q else []).length ≤ QN q := by
    split_ifs with hgq
    · exact hyl q hgq
    · simp
  have hxM' (q : RAMBlockQuery r) :
      listMax (fun a => (encA a).length) (if g q then xs q else []) ≤ K * QS q := by
    split_ifs with hgq
    · exact hxM q hgq
    · simp [listMax]
  have hyM' (q : RAMBlockQuery r) :
      listMax (fun b => (encB b).length) (if g q then ys q else []) ≤ K * QS q := by
    split_ifs with hgq
    · exact hyM q hgq
    · simp [listMax]
  refine ⟨D', hDD', (qcomp_comp_pow (C := 8 * K + 16) (c_n := 2) (K_l := 24 * K + 48) (c_l := 1)
    (by omega) hDD' (le_trans (le_max_right D d_z) (le_max_left _ _)) (le_max_right _ _) hz0
    (qcomp_prod hxs hys)
    (fun q => Nat.add_le_add_left (Nat.mul_le_mul_right _ (by
      dsimp only
      have := hxl' q
      have := hyl' q
      omega)) _)
    (fun q => by
      have hex := (length_encList_le_of_listMax encA _ (hxM' q)).trans
        (Nat.mul_le_mul_right _ (hxl' q))
      have hey := (length_encList_le_of_listMax encB _ (hyM' q)).trans
        (Nat.mul_le_mul_right _ (hyl' q))
      rw [length_encProd]
      dsimp only
      nlinarith [Nat.succ_pos (QN q).size])
    (fun q => by
      dsimp only
      have hlog : Nat.log2 ((if g q then xs q else []).length +
          (if g q then ys q else []).length + 1) ≤ QS q := by
        have h1 : Nat.log2 ((if g q then xs q else []).length +
            (if g q then ys q else []).length + 1) ≤ Nat.log2 (2 * QN q + 1) := by
          rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]
          exact Nat.log_mono_right (by
            have := hxl' q
            have := hyl' q
            omega)
        exact h1.trans (log2_two_mul_add_one_le_size_succ (QN q))
      have := hxM' q
      have := hyM' q
      nlinarith [Nat.succ_pos (QN q).size])).of_enc_eq fun q => congrArg (encList encC) (by
        dsimp only [Function.comp_apply, Function.curry]
        split_ifs <;> rfl)⟩

/-- Quasilinear equality test combinator under a time-multiplier factor `F`. -/
theorem qcomp_fastEq {D K : ℕ} {α : Type} [DecidableEq α] {encA : α ↪ List Bool}
    {f g : RAMBlockQuery r → α} {F : RAMBlockQuery r → ℕ}
    (hF : ∀ q, 1 ≤ F q) (hK : 4 ≤ K)
    (hf :
      MultiTapeTM.ComputableInOWithOutput f (encRAMBlockQuery r) encA (fun q => QT D q * F q)
      (QT D))
    (hg : QComp g encA D)
    (hflen : ∀ q, (encA (f q)).length ≤ K * ((QN q + 1) * QS q))
    (hglen : ∀ q, (encA (g q)).length ≤ K * ((QN q + 1) * QS q)) :
    ∃ D', D ≤ D' ∧ MultiTapeTM.ComputableInOWithOutput (fun q => decide (f q = g q))
      (encRAMBlockQuery r) encBool (fun q => QT D' q * F q) (QT D') := by
  obtain ⟨d_eq, heq⟩ := computableInO_fastEq encA
  let D' := max D d_eq + 2
  let M := K + 16
  have hD_le_D' : D ≤ D' := (le_max_left D d_eq).trans (Nat.le_add_right _ 2)
  have hdeq_le : d_eq ≤ D' - 2 := by
    dsimp only [D']
    omega
  have hD'_sub_le : D' - 2 + 1 ≤ D' := by
    dsimp only [D']
    omega
  have hM1 : 1 ≤ M := by
    dsimp only [M]
    omega
  have hbd : ∀ q,
      (QT D q * F q + QT D q +
        ((encProd encA encA (f q, g q)).length + 1) *
          ((encProd encA encA (f q, g q)).length.size + 1) ^ d_eq ≤
        (16 * M ^ (D' + 2) + 16) * (QT D' q * F q + 1)) ∧
      (QT D q + QT D q +
        ((encProd encA encA (f q, g q)).length + 1) *
          ((encProd encA encA (f q, g q)).length.size + 1) ^ d_eq ≤
        (16 * M ^ (D' + 2) + 16) * (QT D' q + 1)) := by
    intro q
    dsimp only [QT]
    have hS1 : 1 ≤ QS q := Nat.succ_pos _
    have hF1 := hF q
    have hplen : (encProd encA encA (f q, g q)).length + 1 ≤ 4 * K * ((QN q + 1) * QS q) := by
      rw [length_encProd]
      dsimp only
      have := hK.trans (Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.succ_pos (QN q)) hS1))
      have := hflen q
      have := hglen q
      nlinarith
    have hpsz : (encProd encA encA (f q, g q)).length.size + 1 ≤ M * QS q := by
      have := (Nat.size_le_size (by omega : (encProd encA encA (f q, g q)).length ≤
        (4 * K) * ((QN q + 1) * QS q))).trans (Nat.size_mul_le (4 * K) ((QN q + 1) * QS q))
      have := Nat.size_mul_le (QN q + 1) (QS q)
      have := Nat.size_mul_le 4 K
      have : Nat.size 4 = 3 := by decide
      have := size_qn_succ_le_qs q
      have := Nat.size_le_self K
      have := Nat.size_le_self (QS q)
      dsimp only [M]
      nlinarith
    have hpow := pow_scale_le_of_pos hM1 hS1 hdeq_le hpsz
    have hS_add : QS q * (QS q) ^ (D' - 2) ≤ (QS q) ^ D' := by
      rw [mul_comm, ← pow_succ]
      exact Nat.pow_le_pow_right hS1 hD'_sub_le
    have hM_add : M ^ 2 * M ^ (D' - 2) ≤ M ^ (D' + 2) := by
      rw [← pow_add]
      exact Nat.pow_le_pow_right hM1 (by omega)
    have h4K_le : 4 * K ≤ M ^ 2 := by
      dsimp only [M]
      nlinarith
    have hmain : ((encProd encA encA (f q, g q)).length + 1) *
        ((encProd encA encA (f q, g q)).length.size + 1) ^ d_eq ≤
        M ^ (D' + 2) * QT D' q :=
      calc _ ≤ (4 * K * ((QN q + 1) * QS q)) * (M ^ (D' - 2) * (QS q) ^ (D' - 2)) :=
            Nat.mul_le_mul hplen hpow
        _ ≤ (M ^ 2 * ((QN q + 1) * QS q)) * (M ^ (D' - 2) * (QS q) ^ (D' - 2)) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h4K_le)
        _ = (M ^ 2 * M ^ (D' - 2)) * ((QN q + 1) * (QS q * (QS q) ^ (D' - 2))) := by ring
        _ ≤ M ^ (D' + 2) * QT D' q := Nat.mul_le_mul hM_add (Nat.mul_le_mul_left _ hS_add)
    have hD_le : QT D q ≤ QT D' q := qt_mono hD_le_D' q
    have hDF_le := Nat.mul_le_mul_right (F q) hD_le
    have hTF : QT D' q ≤ QT D' q * F q := Nat.le_mul_of_pos_right _ hF1
    have hMF := Nat.mul_le_mul_left (M ^ (D' + 2)) hTF
    have hmul (x : ℕ) : (16 * M ^ (D' + 2) + 16) * (x + 1) =
        16 * (M ^ (D' + 2) * x) + 16 * x + 16 * M ^ (D' + 2) + 16 := by ring
    dsimp only [QT] at hmain hD_le hDF_le hTF hMF
    rw [hmul, hmul]
    exact ⟨by omega, by omega⟩
  exact ⟨D', hD_le_D', (heq.comp (hf.prod hg)).mono (16 * M ^ (D' + 2) + 16)
    (fun q => (hbd q).1) (fun q => (hbd q).2)⟩

end QCompCombinators

/-! ### 3. Quasilinear complexity of `ramBlockStaticGuard` -/

section StaticGuardComplexity

private def ramBlockG1 {r : ℕ} (A_pow B_pow K_w : ℕ) (q : RAMBlockQuery r) : Bool :=
  let N := (encRAMBlockQuery r q).length
  decide (q.steps ^ A_pow ≤ (N + 1) ^ B_pow) &&
  decide (q.w ≤ K_w * (N.size + 1)) &&
  decide (q.inputTotalLen.size ≤ q.w) &&
  decide (q.inputPrefix.length ≤ q.inputTotalLen) &&
  prefilterFrames q.w N (encList encNat q.inputPrefix) &&
  prefilterFrames q.w N (encFinFn r encNat q.startSnap.regs) &&
  prefilterFrames q.w N (encFinFn r encNat q.endSnap.regs) &&
  prefilterFrames (3 * q.w + 1) N (encList encRAMWriteEntry q.startSnap.writes) &&
  prefilterFrames (3 * q.w + 1) N (encList encRAMWriteEntry q.endSnap.writes)

private def ramBlockG2 {r : ℕ} (A_pow B_pow K_w : ℕ) (q : RAMBlockQuery r) : Bool :=
  if ramBlockG1 A_pow B_pow K_w q then
    checkWritesWF q.w q.startSnap.writes && checkWritesWF q.w q.endSnap.writes
  else false

private structure RamBlockG2Bounds {r : ℕ} (K_w : ℕ) (q : RAMBlockQuery r) : Prop where
  w_le : q.w ≤ K_w * QS q
  start_sorted : RAMSparseSnapshot.writesStrictlySorted q.startSnap.writes = true
  start_addr_fit : ∀ e ∈ q.startSnap.writes, Fits q.w e.addr
  start_val_fit : ∀ e ∈ q.startSnap.writes, Fits q.w e.val
  end_sorted : RAMSparseSnapshot.writesStrictlySorted q.endSnap.writes = true
  end_addr_fit : ∀ e ∈ q.endSnap.writes, Fits q.w e.addr
  end_val_fit : ∀ e ∈ q.endSnap.writes, Fits q.w e.val

private theorem ramBlockG1_extract {r A_pow B_pow K_w : ℕ} {q : RAMBlockQuery r}
    (h : ramBlockG1 A_pow B_pow K_w q = true) :
    q.w ≤ K_w * QS q ∧
    prefilterFrames (3 * q.w + 1) (QN q) (encList encRAMWriteEntry q.startSnap.writes) = true ∧
    prefilterFrames (3 * q.w + 1) (QN q) (encList encRAMWriteEntry q.endSnap.writes) = true := by
  dsimp only [ramBlockG1] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨_, hw⟩, _⟩, _⟩, _⟩, _⟩, _⟩, hsw⟩, hew⟩ := h
  exact ⟨hw, hsw, hew⟩

private theorem ramBlockG2_bounds {r A_pow B_pow K_w : ℕ} {q : RAMBlockQuery r}
    (h : ramBlockG2 A_pow B_pow K_w q = true) : RamBlockG2Bounds K_w q := by
  dsimp only [ramBlockG2] at h
  split_ifs at h with h1
  simp only [Bool.and_eq_true] at h
  obtain ⟨hw, _, _⟩ := ramBlockG1_extract h1
  obtain ⟨hsw_sort, hsw_addr, hsw_val⟩ := (checkWritesWF_iff q.w _).mp h.1
  obtain ⟨hew_sort, hew_addr, hew_val⟩ := (checkWritesWF_iff q.w _).mp h.2
  exact ⟨hw, hsw_sort, hsw_addr, hsw_val, hew_sort, hew_addr, hew_val⟩

private theorem ramBlockG1_scalar_inO {r : ℕ} (A_pow B_pow K_w : ℕ) (hA : 0 < A_pow) :
    ∃ D : ℕ,
      QComp (fun q : RAMBlockQuery r => decide (q.w ≤ K_w * QS q)) encBool D ∧
      QComp (fun q : RAMBlockQuery r =>
        decide (q.steps ^ A_pow ≤ (QN q + 1) ^ B_pow) &&
        decide (q.w ≤ K_w * QS q) &&
        decide (q.inputTotalLen.size ≤ q.w) &&
        decide (q.inputPrefix.length ≤ q.inputTotalLen)) encBool D := by
  have hw := encRAMBlockQuery_w_inO r
  have hitl := encRAMBlockQuery_inputTotalLen_inO r
  have hpref_len : QLin (fun q : RAMBlockQuery r => q.inputPrefix.length) encNat :=
    (weaken_same (MultiTapeTM.ComputableInOWithOutput.unaryToNat.comp
      (MultiTapeTM.ComputableInOWithOutput.listLengthUnary encNat)) 2 fun l => by
      have := length_le_length_encList encNat l
      omega).comp_linear (encRAMBlockQuery_inputPrefix_inO r)
  -- Phase 1: Size-screen `q.steps` and `q.w`.
  obtain ⟨d_st, hgSteps⟩ := qcomp_size_screen (K := B_pow + 2)
    (scr := fun p => decide (p.1 ≤ B_pow * (p.2 + 1).size + 2))
    (pred := fun p => decide (p.1 ^ A_pow ≤ (p.2 + 1) ^ B_pow))
    (encRAMBlockQuery_steps_inO r) (encRAMBlockQuery_steps_length_le r)
    (MultiTapeTM.ComputableInPolyTime.binary_le' (by polytime) (by polytime))
    (MultiTapeTM.ComputableInPolyTime.binary_le' (by polytime) (by polytime))
    (fun q h => decide_eq_true (size_le_of_pow_le_pow hA (of_decide_eq_true h)))
    (fun q h => by
      have := of_decide_eq_true h
      have := size_qn_succ_le_qs q
      nlinarith [Nat.succ_pos (QN q).size])
  obtain ⟨d_w, hgWidth⟩ := qcomp_size_screen (K := K_w + 3)
    (scr := fun p => decide (p.1 ≤ K_w + p.2.size + 2))
    (pred := fun p => decide (p.1 ≤ K_w * (p.2.size + 1)))
    hw (encRAMBlockQuery_w_length_le r)
    (MultiTapeTM.ComputableInPolyTime.binary_le' (by polytime) (by polytime))
    (MultiTapeTM.ComputableInPolyTime.binary_le' (by polytime) (by polytime))
    (fun q h => by
      have := (Nat.size_le_size (of_decide_eq_true h)).trans (Nat.size_mul_le K_w (QS q))
      have := Nat.size_le_self K_w
      have := Nat.size_le_self (QS q)
      dsimp only [QS] at *
      exact decide_eq_true (by omega))
    (fun q h => by
      have := of_decide_eq_true h
      dsimp only [QS] at *
      nlinarith [Nat.succ_pos (QN q).size])
  -- Phase 2: Check `inputTotalLen.size ≤ q.w` and `inputPrefix.length ≤ inputTotalLen`.
  have hwSafe := qcomp_ite hgWidth (qcomp_of_lin hw) (qcomp_const 0 d_w)
  have hle_poly : TMPoly (fun p : ℕ × ℕ => decide (p.1 ≤ p.2)) (encProd encNat encNat) encBool :=
    MultiTapeTM.ComputableInPolyTime.binary_le' (by polytime) (by polytime)
  obtain ⟨d_fit, hdw_fit, hgFitsLen⟩ := qcomp_poly_of_log (K := 2 * K_w + 8)
    (qcomp_prod (qcomp_of_lin (qlin_natSize hitl)) hwSafe)
    (fun q => by
      rw [length_encProd, encNat_apply, Nat.size_eq_bits_len, encNat_apply, Nat.size_eq_bits_len]
      have h1 : q.inputTotalLen.size.size ≤ QS q := (Nat.size_le_size (by
        rw [← Nat.size_eq_bits_len, ← encNat_apply]
        exact encRAMBlockQuery_inputTotalLen_length_le r q)).trans (Nat.le_succ _)
      have h2 := size_le_mul_of_le_mul (Nat.succ_pos _ : 1 ≤ QS q) (by
        split_ifs with h
        · exact of_decide_eq_true h
        · exact Nat.zero_le _ : (if decide (q.w ≤ K_w * QS q) then q.w else 0) ≤ K_w * QS q)
      nlinarith [Nat.succ_pos (QN q).size]) hle_poly
  have hitlSafe := qcomp_ite (qcomp_and (qcomp_lift hdw_fit hgWidth) hgFitsLen)
    (qcomp_of_lin hitl) (qcomp_const 0 d_fit)
  obtain ⟨d_pl, _, hgPrefLen⟩ := qcomp_poly_of_log (K := K_w + 6)
    (qcomp_prod (qcomp_of_lin hpref_len) hitlSafe)
    (fun q => by
      rw [length_encProd]
      dsimp only
      have h1 : (encNat q.inputPrefix.length).length ≤ QS q := by
        rw [encNat_apply, Nat.size_eq_bits_len]
        exact (Nat.size_le_size ((length_le_length_encList encNat _).trans
          (encRAMBlockQuery_inputPrefix_length_le r q))).trans (Nat.le_succ _)
      have h2 : (encNat (if (decide (q.w ≤ K_w * QS q) &&
          decide (q.inputTotalLen.size ≤ if decide (q.w ≤ K_w * QS q) then q.w else 0)) then
            q.inputTotalLen else 0)).length ≤ K_w * QS q := by
        by_cases hgw : q.w ≤ K_w * QS q
        · simp only [decide_eq_true hgw, Bool.true_and, ↓reduceIte]
          split_ifs with hf
          · rw [encNat_apply, Nat.size_eq_bits_len]
            exact (of_decide_eq_true hf).trans hgw
          · simp [encNat_apply]
        · simp [decide_eq_false hgw, encNat_apply]
      nlinarith [Nat.succ_pos (QN q).size]) hle_poly
  have hcomb := qcomp_and_max (qcomp_and_max (qcomp_and_max hgSteps hgWidth) hgFitsLen) hgPrefLen
  refine ⟨_, qcomp_lift (by omega) hgWidth, hcomb.of_enc_eq fun q => congrArg encBool (by
    dsimp only [Function.comp_apply]
    cases hgw : decide (q.w ≤ K_w * QS q) <;> simp only [Bool.and_false, Bool.false_and,
      Bool.and_true, Bool.true_and, ↓reduceIte]
    cases hgf : decide (q.inputTotalLen.size ≤ q.w) <;> simp)⟩

private theorem ramBlockG1_inO {r : ℕ} (A_pow B_pow K_w : ℕ) (hA : 0 < A_pow) :
    ∃ D : ℕ, QComp (ramBlockG1 (r := r) A_pow B_pow K_w) encBool D := by
  obtain ⟨Ds, hgWidth, hscalar⟩ := ramBlockG1_scalar_inO (r := r) A_pow B_pow K_w hA
  have hwSafe := qcomp_ite hgWidth (qcomp_of_lin (encRAMBlockQuery_w_inO r)) (qcomp_const 0 Ds)
  have hwSafe_le : ∀ q : RAMBlockQuery r,
      (if decide (q.w ≤ K_w * QS q) then q.w else 0) ≤ K_w * QS q := fun q => by
    split_ifs with h
    · exact of_decide_eq_true h
    · exact Nat.zero_le _
  obtain ⟨d_3w, _, hw3Safe⟩ := qcomp_poly_of_log (K := K_w + 2) hwSafe
    (fun q => by
      rw [encNat_apply, Nat.size_eq_bits_len]
      exact size_le_mul_of_le_mul (Nat.succ_pos (QN q).size) (hwSafe_le q))
    (by polytime : MultiTapeTM.ComputableInPolyTime (fun x : ℕ => 3 * x + 1) encNat encNat)
  have hw3_le : ∀ q : RAMBlockQuery r,
      3 * (if decide (q.w ≤ K_w * QS q) then q.w else 0) + 1 ≤ (3 * K_w + 1) * QS q := fun q => by
    have := hwSafe_le q
    nlinarith [Nat.succ_pos (QN q).size]
  obtain ⟨_, _, hp1⟩ := qcomp_prefilter hwSafe hwSafe_le
    (qlin_toBits (encRAMBlockQuery_inputPrefix_inO r)) (encRAMBlockQuery_inputPrefix_length_le r)
  obtain ⟨_, _, hp2⟩ := qcomp_prefilter hwSafe hwSafe_le
    (qlin_toBits (((encRAMSparseSnapshot_regs_inO r).comp_linear
      (encRAMBlockQuery_startSnap_inO r)).of_enc_eq fun _ => rfl))
    fun q => (encRAMSparseSnapshot_regs_length_le r q.startSnap).trans
      (encRAMBlockQuery_startSnap_length_le r q)
  obtain ⟨_, _, hp3⟩ := qcomp_prefilter hwSafe hwSafe_le
    (qlin_toBits (((encRAMSparseSnapshot_regs_inO r).comp_linear
      (encRAMBlockQuery_endSnap_inO r)).of_enc_eq fun _ => rfl))
    fun q => (encRAMSparseSnapshot_regs_length_le r q.endSnap).trans
      (encRAMBlockQuery_endSnap_length_le r q)
  obtain ⟨_, _, hp4⟩ := qcomp_prefilter hw3Safe hw3_le
    (qlin_toBits (qlin_startWrites r)) q_startWrites_enc_le
  obtain ⟨_, _, hp5⟩ := qcomp_prefilter hw3Safe hw3_le
    (qlin_toBits (qlin_endWrites r)) q_endWrites_enc_le
  have hcomb := qcomp_and_max (qcomp_and_max (qcomp_and_max (qcomp_and_max
    (qcomp_and_max hscalar hp1) hp2) hp3) hp4) hp5
  exact ⟨_, hcomb.of_enc_eq fun q => congrArg encBool (by
    dsimp only [Function.comp_apply, ramBlockG1, QN, QS]
    by_cases hgw : decide (q.w ≤ K_w * ((encRAMBlockQuery r q).length.size + 1)) = true
    · simp only [hgw, ↓reduceIte, Bool.and_true]
    · simp only [Bool.not_eq_true] at hgw
      simp only [hgw, Bool.and_false, Bool.false_and])⟩

private theorem ramBlockG2_inO {r : ℕ} (A_pow B_pow K_w : ℕ) (hA : 0 < A_pow) :
    ∃ D : ℕ, QComp (ramBlockG2 (r := r) A_pow B_pow K_w) encBool D := by
  obtain ⟨D1, hg1⟩ := ramBlockG1_inO (r := r) A_pow B_pow K_w hA
  obtain ⟨Ds, hD1s, hwf1⟩ := qcomp_checkWritesWF hg1 (qlin_startWrites r) q_startWrites_enc_le
    (fun _ h => (ramBlockG1_extract h).1)
    fun q h =>
      listMax_le ((prefilterFrames_encList_iff encRAMWriteEntry _ (q_startWrites_len_le q)).mp
        (ramBlockG1_extract h).2.1)
  obtain ⟨De, hD1e, hwf2⟩ := qcomp_checkWritesWF hg1 (qlin_endWrites r) q_endWrites_enc_le
    (fun _ h => (ramBlockG1_extract h).1)
    fun q h =>
      listMax_le ((prefilterFrames_encList_iff encRAMWriteEntry _ (q_endWrites_len_le q)).mp
        (ramBlockG1_extract h).2.2)
  let D := max Ds De
  exact ⟨D, (qcomp_ite (qcomp_lift (le_trans hD1s (le_max_left _ _)) hg1)
    (qcomp_and (qcomp_lift (le_max_left _ _) hwf1) (qcomp_lift (le_max_right _ _) hwf2))
    (qcomp_const false D)).of_enc_eq fun q => congrArg encBool (by
      dsimp only [ramBlockG2]
      split_ifs <;> rfl)⟩

/-- `ramBlockStaticGuard` is computable in quasilinear time and space `QComp`. -/
theorem ramBlockStaticGuard_inO {r : ℕ} (A_pow B_pow K_w : ℕ) (hA : 0 < A_pow) :
    ∃ D : ℕ, QComp (ramBlockStaticGuard (r := r) A_pow B_pow K_w) encBool D := by
  obtain ⟨D2, hg2⟩ := ramBlockG2_inO (r := r) A_pow B_pow K_w hA
  obtain ⟨Dm1, hDm1, hendPairs⟩ := qcomp_streamMap_writes (K_w := K_w) hg2 (qlin_endWrites r)
    q_endWrites_enc_le ((encRAMWriteEntry_addr_polyTime MultiTapeTM.ComputableInPolyTime.id').prod
      (MultiTapeTM.ComputableInPolyTime.const true) |>.of_enc_eq fun _ => rfl)
    fun _ h =>
      let hb := ramBlockG2_bounds h
      listMax_encRAMWriteEntry_le hb.w_le hb.end_addr_fit hb.end_val_fit
  obtain ⟨Dm2, hDm2, hstartAddrs⟩ := qcomp_streamMap_writes (K_w := K_w) hg2 (qlin_startWrites r)
    q_startWrites_enc_le ((encRAMWriteEntry_addr_polyTime
      MultiTapeTM.ComputableInPolyTime.id').of_enc_eq fun _ => rfl)
    fun _ h =>
      let hb := ramBlockG2_bounds h
      listMax_encRAMWriteEntry_le hb.w_le hb.start_addr_fit hb.start_val_fit
  let Dm := max Dm1 Dm2
  obtain ⟨Dg, hDg, hgbk⟩ := qcomp_gatherByKey (K_w := K_w) false
    (qcomp_lift (D := Dm) (le_trans hDm1 (le_max_left _ _)) hg2)
    (qcomp_lift (D := Dm) (le_max_left _ _) hendPairs)
    (qcomp_lift (D := Dm) (le_max_right _ _) hstartAddrs)
    (fun _ h => (ramBlockG2_bounds h).w_le)
    (fun q _ => by
      rw [List.length_map]
      exact q_endWrites_len_le q)
    (fun q _ => by
      rw [List.length_map]
      exact q_startWrites_len_le q)
    (fun q h p hp => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp
      have hb := ramBlockG2_bounds h
      exact ⟨(length_encNat_le_of_lt_two_pow (hb.end_addr_fit e he)).trans
        (hb.w_le.trans (by nlinarith [Nat.succ_pos (QN q).size])),
        (encBool_length_le_two true).trans (by nlinarith [Nat.succ_pos (QN q).size])⟩)
    (fun q h a ha => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
      have hb := ramBlockG2_bounds h
      exact (length_encNat_le_of_lt_two_pow (hb.start_addr_fit e he)).trans
        (hb.w_le.trans (by nlinarith [Nat.succ_pos (QN q).size])))
  have hallSub : QComp (fun q => (if ramBlockG2 A_pow B_pow K_w q then
      gatherByKey q.w false (q.endSnap.writes.map fun e => (e.addr, true))
        (q.startSnap.writes.map RAMWriteEntry.addr) else []).all id) encBool Dg :=
    (computableInO_listAllTrue.comp_linear hgbk).of_enc_eq fun _ => rfl
  refine ⟨Dg, (qcomp_ite (qcomp_lift (D := Dg) (le_trans (le_trans hDm1 (le_max_left _ _)) hDg) hg2)
    hallSub (qcomp_const false Dg)).of_enc_eq fun q => congrArg encBool (by
      dsimp only [ramBlockStaticGuard, ramBlockG2, ramBlockG1]
      split_ifs <;> simp_all)⟩

end StaticGuardComplexity

end Cslib.WordRAM
