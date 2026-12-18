/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.Time.WordRAM
public import CslibFrontier.Computability.WordRAM.NondetTuring.Prefilter
public import CslibFrontier.Computability.WordRAM.NondetTuring.Defs
public import CslibFrontier.Computability.WordRAM.NondetTuring.SoundComplete
public import CslibFrontier.Computability.WordRAM.NondetTuring.Complexity
import CslibFrontier.Computability.Complexity.Classes.Time.Verifier
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.StreamFoldFinal

/-!
# Quasilinear Nondeterministic `MultiTapeTM` Simulation of Additive `WordRAM`

Unconditional quasilinear nondeterministic simulation of fixed deterministic `Cslib.WordRAM`
programs over `Basis.additive` on bare `Turing.MultiTapeTM` (`ComputableInOWithOutput` and
`Cslib.Complexity.NTIME`), via the chronological-trace and memory-sort method
([GurevichShelah1989]).

Re-exports the streaming prefilter (`NondetTuring.Prefilter`), verifier definitions
(`NondetTuring.Defs`), soundness/completeness (`NondetTuring.SoundComplete`), and quasilinear
verifier complexity bounds (`NondetTuring.Complexity`), and derives the complexity-class corollary
`RAMTIME .additive enc T ⊆ NTIME ∩ coNTIME` at quasilinear time
`(n + T n + 1) · (Nat.size (n + T n + 1) + 1) ^ d`.

## Main results

* `Cslib.WordRAM.mem_NTIME_inter_coNTIME_of_mem_RAMTIME_additive`: `RAMTIME .additive enc T ⊆
  NTIME ∩ coNTIME` at time `(n + T n + 1) * (Nat.size (n + T n + 1) + 1) ^ d`.

## References

* [S. A. Cook and R. A. Reckhow, *Time bounded random access machines*][CookReckhow1973]
* [Y. Gurevich and S. Shelah, *Nearly linear time*][GurevichShelah1989]
-/

namespace Cslib.WordRAM

open Turing Cslib.Complexity
open Turing.MultiTapeTM (encBits encNat encUnary encProd length_encProd length_encNat_eq_size
  listMax_le encBits_apply encNat_apply pow_scale_le_of_pos)

private abbrev TMCompO {α β : Type*} (f : α → β) (encA : α ↪ List Bool) (encB : β ↪ List Bool)
    (T S : α → ℕ) : Prop := MultiTapeTM.ComputableInOWithOutput f encA encB T S

private theorem ramtime_additive_param_bounds {r : ℕ} (p : Program .additive r)
    (c k ds dw dcl D : ℕ) (hD : max (max ds dw) (max dcl 2) ≤ D) (n Tn : ℕ) :
    let M := n + Tn + 1
    let L := Nat.size M + 1
    let sb := (c + 1) * (Tn + 1) + 1
    let wb := (k + 1) * (Nat.size n + 1) + 2
    sb ≤ 2 * (c + 1) * M ∧ wb ≤ (k + 3) * L ∧ additiveCertLen p.length r wb sb ≤
      17 * (c + 1) * (k + 3) * (2 * Nat.size p.length + 2 * r + 8) * (M * L) ∧
    ((encNat n).length + 1) ^ dw ≤ L ^ D ∧ ((encNat Tn).length + 1) ^ ds ≤ L ^ D ∧
    ((encProd encNat encNat (wb, sb)).length + 1) ^ dcl ≤
      (2 * (k + 3) + 2 * (c + 1) + 8) ^ D * L ^ D := by
  set M := n + Tn + 1
  set L := Nat.size M + 1
  set sb := (c + 1) * (Tn + 1) + 1
  set wb := (k + 1) * (Nat.size n + 1) + 2
  have hL1 : 1 ≤ L := by omega
  have hsz_n := Nat.size_le_size (by dsimp only [M]; omega : n ≤ M)
  have hsz_T := Nat.size_le_size (by dsimp only [M]; omega : Tn ≤ M)
  have hstep_le : sb ≤ 2 * (c + 1) * M := by
    dsimp only [sb, M]
    nlinarith
  have hwidth_le : wb ≤ (k + 3) * L := by
    dsimp only [wb, L]
    nlinarith
  have hcert_le : additiveCertLen p.length r wb sb ≤
      17 * (c + 1) * (k + 3) * (2 * Nat.size p.length + 2 * r + 8) * (M * L) := by
    have h1kL : 1 ≤ (k + 3) * L := by nlinarith
    have hs1 : additiveTraceSnapBound p.length r wb ≤
        (2 * Nat.size p.length + 2 * r + 8) * (wb + 1) := by
      dsimp only [additiveTraceSnapBound]
      nlinarith
    have hs2 : 2 * additiveTraceSnapBound p.length r wb + 1 ≤
        4 * (2 * Nat.size p.length + 2 * r + 8) * ((k + 3) * L) := by nlinarith
    set U := (c + 1) * (k + 3) * (2 * Nat.size p.length + 2 * r + 8) * (M * L)
    have h1U : 1 ≤ U := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.succ_pos c) (by omega))
      (by omega)) (Nat.mul_pos (by dsimp only [M]; omega) hL1)
    have hm := (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hstep_le) hs2).trans_eq
      (by dsimp only [U]; ring :
        2 * (2 * (c + 1) * M) * (4 * (2 * Nat.size p.length + 2 * r + 8) * ((k + 3) * L)) = 16 * U)
    dsimp only [additiveCertLen]
    have : 17 * (c + 1) * (k + 3) * (2 * Nat.size p.length + 2 * r + 8) * (M * L) = 17 * U := by
      dsimp only [U]
      ring
    omega
  have hpair_le : (encProd encNat encNat (wb, sb)).length + 1 ≤
      (2 * (k + 3) + 2 * (c + 1) + 8) * L := by
    rw [length_encProd, length_encNat_eq_size, length_encNat_eq_size]
    have := (Nat.size_le_self wb).trans hwidth_le
    have := ((Nat.size_le_size hstep_le).trans (Nat.size_mul_le (2 * (c + 1)) M)).trans
      (Nat.add_le_add_right (Nat.size_le_self _) _)
    dsimp only [L] at *
    nlinarith
  have hpowL : ∀ x d, x.size ≤ Nat.size M → d ≤ D → ((encNat x).length + 1) ^ d ≤ L ^ D :=
    fun _ _ hx hd => by
      rw [length_encNat_eq_size]
      exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right hL1 hd)
  exact ⟨hstep_le, hwidth_le, hcert_le, hpowL n dw hsz_n (by omega), hpowL Tn ds hsz_T (by omega),
    pow_scale_le_of_pos (d := dcl) (c := 2 * (k + 3) + 2 * (c + 1) + 8) (D := D)
      (by omega) hL1 (by omega) hpair_le⟩

private theorem mem_NTIME_target_bound {c k dv D target n Tn mBits sb wb cl C_cert : ℕ}
    (hD : dv + 2 ≤ D) (hmBits : mBits ≤ 1) (hstep_le : sb ≤ 2 * (c + 1) * (n + Tn + 1))
    (hwidth_le : wb ≤ (k + 3) * (Nat.size (n + Tn + 1) + 1))
    (hcert_le : cl ≤ C_cert * ((n + Tn + 1) * (Nat.size (n + Tn + 1) + 1))) :
    let M := n + Tn + 1
    let L := Nat.size M + 1
    let C_v := 2 * k + 2 * c + (encNat target).length + 14
    let K := C_cert * C_v ^ D + (2 * c + 4) * C_v ^ D + C_cert + 8
    n + M * L ^ D + (cl + M * L ^ D + (cl * (Nat.size (wb + sb + 1) + 1) ^ dv +
      (n + sb + 1) * (wb + mBits + (encNat target).length + Nat.size (n + sb + 1) + 1) ^ dv)) ≤
      K * (M * L ^ D) + K := by
  dsimp only
  set M := n + Tn + 1
  set L := Nat.size M + 1
  set C_v := 2 * k + 2 * c + (encNat target).length + 14
  set K := C_cert * C_v ^ D + (2 * c + 4) * C_v ^ D + C_cert + 8
  have hL1 : 1 ≤ L := by omega
  have hMn : n + 1 ≤ M := by
    dsimp only [M]
    omega
  have hL_le_2M : L ≤ 2 * M := by
    have := Nat.size_le_self M
    omega
  have hsz1 : Nat.size (wb + sb + 1) + 1 ≤ C_v * L := by
    have hle : wb + sb + 1 ≤ (2 * (k + 3) + 2 * (c + 1) + 1) * M := by
      have := (Nat.mul_le_mul_left (k + 3) hL_le_2M).trans_eq (by ring :
        (k + 3) * (2 * M) = 2 * (k + 3) * M)
      have : (2 * (k + 3) + 2 * (c + 1) + 1) * M = 2 * (k + 3) * M + 2 * (c + 1) * M + M := by ring
      omega
    have := (Nat.size_le_size hle).trans (Nat.size_mul_le _ M)
    have := Nat.size_le_self (2 * (k + 3) + 2 * (c + 1) + 1)
    have := Nat.le_mul_of_pos_right (2 * k + 2 * c + 10) hL1
    have : (2 * k + 2 * c + 14) * L = (2 * k + 2 * c + 10) * L + 4 * L := by ring
    have := Nat.mul_le_mul_right L (by dsimp only [C_v]; omega : 2 * k + 2 * c + 14 ≤ C_v)
    omega
  have hst2 : n + sb + 1 ≤ (2 * c + 4) * M := by
    have : (2 * c + 4) * M = 2 * (c + 1) * M + 2 * M := by ring
    omega
  have hsz2 : Nat.size (n + sb + 1) ≤ (2 * c + 5) * L := by
    have := (Nat.size_le_size hst2).trans (Nat.size_mul_le (2 * c + 4) M)
    have := Nat.size_le_self (2 * c + 4)
    have := Nat.le_mul_of_pos_right (2 * c + 4) hL1
    have : (2 * c + 5) * L = (2 * c + 4) * L + L := by ring
    omega
  have hpow1 := pow_scale_le_of_pos (d := dv) (c := C_v) (D := D - 1)
    (by dsimp only [C_v]; omega) hL1 (by omega) hsz1
  have hpow2 := pow_scale_le_of_pos (d := dv) (c := C_v) (D := D)
    (by dsimp only [C_v]; omega) hL1 (by omega) (by
      have := Nat.le_mul_of_pos_right ((encNat target).length + 2) hL1
      have := Nat.mul_le_mul_right L
        (by dsimp only [C_v]; omega : k + 2 * c + (encNat target).length + 10 ≤ C_v)
      have : (k + 2 * c + (encNat target).length + 10) * L =
          (k + 3) * L + (2 * c + 5) * L + ((encNat target).length + 2) * L := by ring
      omega : wb + mBits + (encNat target).length + Nat.size (n + sb + 1) + 1 ≤ C_v * L)
  have hterm1 : cl * (Nat.size (wb + sb + 1) + 1) ^ dv ≤ C_cert * C_v ^ D * (M * L ^ D) :=
    ((Nat.mul_le_mul hcert_le hpow1).trans_eq (by
      rw [show (C_cert * (M * L)) * (C_v ^ (D - 1) * L ^ (D - 1)) =
        C_cert * C_v ^ (D - 1) * (M * (L ^ (D - 1) * L)) by ring, ← pow_succ,
        show D - 1 + 1 = D by omega])).trans
      (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by dsimp only [C_v]; omega) (by omega))))
  have hterm2 : (n + sb + 1) *
      (wb + mBits + (encNat target).length + Nat.size (n + sb + 1) + 1) ^ dv ≤
      (2 * c + 4) * C_v ^ D * (M * L ^ D) := (Nat.mul_le_mul hst2 hpow2).trans_eq (by ring)
  have hcert_T := hcert_le.trans
    (Nat.mul_le_mul_left C_cert (Nat.mul_le_mul_left M (Nat.le_self_pow (by omega : D ≠ 0) L)))
  have hn_T : n ≤ M * L ^ D :=
    (by dsimp only [M]; omega : n ≤ M).trans (Nat.le_mul_of_pos_right M (Nat.one_le_pow _ _ hL1))
  have hKsp : K * (M * L ^ D) + K = C_cert * C_v ^ D * (M * L ^ D) +
      (2 * c + 4) * C_v ^ D * (M * L ^ D) + C_cert * (M * L ^ D) + 8 * (M * L ^ D) + K := by
    dsimp only [K]
    ring
  omega

/-- **Quasilinear nondeterministic simulation of `RAMTIME .additive`.** For any time-constructible
bound `T`, every problem `A ∈ RAMTIME .additive enc T` lies in `NTIME ∩ coNTIME` at time
`(n + T n + 1) · (Nat.size (n + T n + 1) + 1) ^ d` for a constant `d`, improving on the
deterministic `O((n + T n + 1)^4 · (log n + 1)^3)` overhead of `RAMTIME_additive_subset_DTIME`. -/
public theorem mem_NTIME_inter_coNTIME_of_mem_RAMTIME_additive {α : Type} {enc : α ↪ List Bool}
    {T : ℕ → ℕ} (hT : TimeConstructible T) {A : Set α} (hA : A ∈ RAMTIME .additive enc T) :
    ∃ d, A ∈ NTIME enc (fun n => (n + T n + 1) * (Nat.size (n + T n + 1) + 1) ^ d) ∧
      Aᶜ ∈ NTIME enc (fun n => (n + T n + 1) * (Nat.size (n + T n + 1) + 1) ^ d) := by
  obtain ⟨c, k, hk, r, p, hp, _⟩ := hA
  let stepB : α → ℕ := fun a => (c + 1) * (T (enc a).length + 1) + 1
  let widthB : α → ℕ := fun a => (k + 1) * (Nat.size (enc a).length + 1) + 2
  have hencBits : TMCompO (fun a : α => enc a) enc encBits
      (fun a => (enc a).length) (fun a => (enc a).length) :=
    MultiTapeTM.ComputableInOWithOutput.of_eq fun _ => rfl
  obtain ⟨ds, _, hsDeg⟩ := (open MultiTapeTM.ComputableInPolyTime in
    binary_add' (binary_mul' (const (c + 1)) (binary_add' id' (const 1))) (const 1)).exists_degree
  have hstepB : TMCompO stepB enc encNat
      (fun a => (enc a).length + T (enc a).length + ((encNat (T (enc a).length)).length + 1) ^ ds)
      (fun a => (enc a).length + T (enc a).length +
        ((encNat (T (enc a).length)).length + 1) ^ ds) :=
    hsDeg.inO.comp (hT.computableInO.comp hencBits)
  obtain ⟨dw, _, hwDeg⟩ := (open MultiTapeTM.ComputableInPolyTime in
    binary_add' (binary_mul' (const (k + 1))
      (binary_add' (unary_to_binary.comp binary_size) (const 1))) (const 2)).exists_degree
  have hwidthB : TMCompO widthB enc encNat
      (fun a => (enc a).length + ((encNat (enc a).length).length + 1) ^ dw)
      (fun a => (enc a).length + ((encNat (enc a).length).length + 1) ^ dw) :=
    (hwDeg.inO.comp (MultiTapeTM.ComputableInOWithOutput.lengthNat.comp hencBits)).weaken_same
      2 fun _ => by dsimp only [Function.comp_apply]; omega
  obtain ⟨dcl, _, hclDeg⟩ := (additiveCertLen_polyTime p.length r).exists_degree
  obtain ⟨dv, hV⟩ := computableInO_verifyAdditiveExec p
  let D := max (max dv (max ds dw)) (max dcl 2) + 2
  let C_cert := 17 * (c + 1) * (k + 3) * (2 * Nat.size p.length + 2 * r + 8)
  let C_pair := 2 * (k + 3) + 2 * (c + 1) + 8
  let bnd : ℕ → ℕ := fun n => (n + T n + 1) * (Nat.size (n + T n + 1) + 1) ^ D
  have hcertL_un : TMCompO (fun a => additiveCertLen p.length r (widthB a) (stepB a))
      enc encUnary (fun a => bnd (enc a).length) (fun a => bnd (enc a).length) := by
    refine (MultiTapeTM.ComputableInOWithOutput.natToUnary.comp
      (hclDeg.inO.comp (hwidthB.prod hstepB))).weaken_same (C_cert + C_pair ^ D + 8) fun a => ?_
    obtain ⟨_, _, hcert_le, hdw, hds, hdcl_le⟩ := ramtime_additive_param_bounds p c k ds dw dcl D
      (by dsimp only [D]; omega) (enc a).length (T (enc a).length)
    set M := (enc a).length + T (enc a).length + 1
    set L := Nat.size M + 1
    have hM_T := Nat.le_mul_of_pos_right M (Nat.one_le_pow D L (Nat.succ_pos _))
    have hL_T := Nat.le_mul_of_pos_left (L ^ D) (show 0 < M by dsimp only [M]; omega)
    have hcert_T := hcert_le.trans (Nat.mul_le_mul_left C_cert
      (Nat.mul_le_mul_left M (Nat.le_self_pow (by omega : D ≠ 0) L)))
    have hpair_T := hdcl_le.trans (Nat.mul_le_mul_left (C_pair ^ D) hL_T)
    have hsp : (C_cert + C_pair ^ D + 8) * (M * L ^ D + 1) =
        C_cert * (M * L ^ D) + C_pair ^ D * (M * L ^ D) + 8 * (M * L ^ D) +
          (C_cert + C_pair ^ D + 8) := by ring
    change _ ≤ (C_cert + C_pair ^ D + 8) * (M * L ^ D + 1)
    dsimp only [Function.comp_apply, widthB, stepB, additiveCertLen, C_pair]
      at hcert_T hpair_T hsp ⊢
    omega
  have hfits (a : α) : InputFits (widthB a) ((enc a).map Bool.toNat) :=
    inputFits_bitsToNats (by dsimp only [widthB]; nlinarith)
  have htarget : ∀ (target : ℕ) (S : Set α),
      (∀ a, a ∈ S ↔ ∃ m ≤ stepB a,
        Executes (widthB a) p (.init ((enc a).map Bool.toNat)) target m) →
      S ∈ NTIME enc bnd := by
    intro target S hS
    have ha := MultiTapeTM.ComputableInOWithOutput.fst enc encBits
    have hmkQ := ((encAdditiveExecQuery_mk_inO (hwidthB.comp ha)
        ((MultiTapeTM.ComputableInOWithOutput.bitsToNats.comp hencBits).comp ha)
        (MultiTapeTM.ComputableInOWithOutput.const target)
        (hstepB.comp ha)).prod (MultiTapeTM.ComputableInOWithOutput.snd enc encBits)).weaken_same
      (T' := fun ac : α × List Bool => ac.2.length + bnd (enc ac.1).length) 32 fun ac => by
      obtain ⟨_, _, _, hdw, hds, _⟩ := ramtime_additive_param_bounds p c k ds dw dcl D
        (by dsimp only [D]; omega) (enc ac.1).length (T (enc ac.1).length)
      set M := (enc ac.1).length + T (enc ac.1).length + 1
      set L := Nat.size M + 1
      have := Nat.le_mul_of_pos_right M (Nat.one_le_pow D L (Nat.succ_pos _))
      have := Nat.le_mul_of_pos_left (L ^ D) (show 0 < M by dsimp only [M]; omega)
      rw [length_encProd, encBits_apply]
      change _ ≤ 32 * (ac.2.length + M * L ^ D + 1)
      omega
    rw [show S = {a | ∃ w : List Bool, w.length = additiveCertLen p.length r (widthB a) (stepB a) ∧
        verifyAdditiveExec p ⟨widthB a, (enc a).map Bool.toNat, target, stepB a⟩ w = true} by
      ext a
      rw [hS a]
      exact ⟨fun ⟨m, hm, hex⟩ => verifyAdditiveExec_complete (hfits a) hm hex le_rfl,
        fun ⟨_, _, hVw⟩ => verifyAdditiveExec_sound hVw⟩]
    let C_v := 2 * k + 2 * c + (encNat target).length + 14
    refine setOf_exists_mem_NTIME hcertL_un (hV.comp hmkQ)
      (C := C_cert * C_v ^ D + (2 * c + 4) * C_v ^ D + C_cert + 8) fun a w hw => ?_
    dsimp only [Function.comp_apply, widthB, stepB, bnd]
    rw [hw, List.length_map]
    obtain ⟨hstep_le, hwidth_le, hcert_le, _, _, _⟩ :=
      ramtime_additive_param_bounds p c k ds dw dcl D (by dsimp only [D]; omega)
        (enc a).length (T (enc a).length)
    exact mem_NTIME_target_bound (by dsimp only [D]; omega) (listMax_le fun _ hx => by
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp hx
      cases b <;> simp [encNat_apply]) hstep_le hwidth_le hcert_le
  have hrun_ex : ∀ a : α, ∃ v m, Executes (widthB a) p (.init ((enc a).map Bool.toNat)) v m ∧
      m ≤ stepB a ∧ v ≤ 1 ∧ (v = 1 ↔ a ∈ A) := fun a => by
    have hlog := logWidth_le_mul_size_succ k (enc a).length
    obtain ⟨v, m, hex, hm, hvle, hiff⟩ := hp a (widthB a)
      (by dsimp only [widthB]; nlinarith) (hfits a)
    exact ⟨v, m, hex, hm.trans (by dsimp only [stepB]; nlinarith), hvle, hiff⟩
  refine ⟨D, htarget 1 A fun a => ?_, htarget 0 Aᶜ fun a => ?_⟩
  · obtain ⟨v, m, hex, hm, _, hiff⟩ := hrun_ex a
    exact ⟨fun ha => ⟨m, hm, (hiff.mpr ha) ▸ hex⟩, fun ⟨_, _, hex'⟩ => hiff.mp (hex.unique hex').1⟩
  · obtain ⟨v, m, hex, hm, hvle, hiff⟩ := hrun_ex a
    refine ⟨fun ha => ⟨m, hm, ?_⟩, fun ⟨_, _, hex'⟩ ha => ?_⟩
    · have := mt hiff.mp ha
      exact (show v = 0 by omega) ▸ hex
    · have := hiff.mpr ha
      have := (hex.unique hex').1
      omega

end Cslib.WordRAM
