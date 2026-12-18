/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.CookLevin.Quasilinear.Decode
import CslibFrontier.Foundations.Data.BitString.List.LowBits
import Mathlib.Tactic.IntervalCases

/-!
# Soundness of the quasilinear formula

For a machine `ntm` that sweeps its input, an assignment satisfying every constraint of the
quasilinear formula of `ntm` on `x` reads back as a valid sequence of step records
(`valid_of_sat`), so `ntm` accepts `x` (`accepts_of_sat`).

The finite parts of consecutive records form allowed pairs, the first record is initial and the last
has halted with output `[true]`. The symbol under the input head in record `t` is bit `t` of the
input, or a blank; since the machine sweeps its input, that is the symbol its head reads, and no
record halts before the head has passed the input. The work heads move by one cell at most, so their
offset positions stay away from `0` and `2 ^ (τ + 2)` and the binary additions do not wrap. Finally
the network of each work tape permutes the records, its sorted end has increasing keys, and each
symbol read is what the predecessor in the sorted order left, when it visits the same cell, and
blank otherwise; by `StepRecord.tapeAt_of_sorted` this is what the tape holds.

## Main results

* `Cslib.Complexity.CookLevin.Quasilinear.valid_of_sat`.
* `Cslib.Complexity.CookLevin.Quasilinear.accepts_of_sat`.
-/

public section

namespace Cslib.Complexity.CookLevin.Quasilinear

open Turing Cslib.BitonicSort

namespace Layout

variable (Λ : Layout) (D : MachineData) (X : ℕ → Option Bool)

/-! ### Constraint statements from a satisfying assignment -/

/-- The gates of a constraint of a satisfying assignment hold. -/
private theorem holds_of_sat {σ : ℕ → Bool} (h : Λ.Sat D X σ) {fam : Family} {inst : ℕ}
    (hinst : inst < Λ.count fam) :
    (∀ g ∈ Λ.famDefs D X fam inst, g.Holds σ) ∧ ∀ g ∈ Λ.famCons D X fam inst, g.Holds σ :=
  ⟨fun g hg => h fam inst hinst g (List.mem_append_left _ hg),
    fun g hg => h fam inst hinst g (List.mem_append_right _ hg)⟩

/-- A satisfying assignment makes `vTT` true and `vFF` false. -/
private theorem consts_of_sat {σ : ℕ → Bool} (h : Λ.Sat D X σ) : σ vTT = true ∧ σ vFF = false := by
  obtain ⟨hd, hc⟩ := Λ.holds_of_sat D X h (fam := .consts) (inst := 0) (by simp [count])
  have := (Λ.forall_famCons_iff D X σ .consts 0 hd (fun h => absurd rfl h)).1 hc
  simpa [Meaning] using this

/-- A satisfying assignment satisfies the statement of every constraint. -/
private theorem meaning_of_sat {σ : ℕ → Bool} (h : Λ.Sat D X σ) {fam : Family} {inst : ℕ}
    (hinst : inst < Λ.count fam) : Λ.Meaning D X σ fam inst := by
  obtain ⟨hd, hc⟩ := Λ.holds_of_sat D X h hinst
  exact (Λ.forall_famCons_iff D X σ fam inst hd fun _ => Λ.consts_of_sat D X h).1 hc

end Layout

/-! ### Payloads of the sorting networks -/

namespace Layout

variable (Λ : Layout)

/-- The payload at position `w` after `ℓ` layers of the network of tape `j`. -/
private def payload (σ : ℕ → Bool) (j ℓ w : ℕ) : ℕ → Bool :=
  fun b => if b < Λ.P then σ (Λ.arrAt j ℓ w b) else false

private theorem payload_zero_time {σ : ℕ → Bool} (htt : σ vTT = true) (hff : σ vFF = false)
    {j t b : ℕ} (hb : b < Λ.τ) : Λ.payload σ j 0 t b = t.testBit b := by
  grind [payload]

private theorem payload_zero_pos {σ : ℕ → Bool} {j t i : ℕ} (hi : i < Λ.W) :
    Λ.payload σ j 0 t (Λ.τ + i) = σ (Λ.vRec t (Λ.offPos j + i)) := by
  grind [payload]

private theorem payload_zero_read {σ : ℕ → Bool} {j t i : ℕ} (hi : i < 2) :
    Λ.payload σ j 0 t (Λ.τ + Λ.W + i) = σ (Λ.vRec t (Λ.offTape j + i)) := by
  grind [payload]

private theorem payload_zero_after {σ : ℕ → Bool} {j t i : ℕ} (hi : i < 2) :
    Λ.payload σ j 0 t (Λ.τ + Λ.W + 2 + i) = σ (Λ.vRec t (Λ.offTape j + 6 + i)) := by
  grind [payload]

private theorem key_payload_zero {σ : ℕ → Bool} (htt : σ vTT = true) (hff : σ vFF = false) {j t : ℕ}
    (ht : t < Λ.N) :
    bitsVal (Λ.payload σ j 0 t) (Λ.τ + Λ.W) = t + 2 ^ Λ.τ * Λ.posVal σ t j := by
  rw [bitsVal_add, bitsVal_congr fun b hb => Λ.payload_zero_time htt hff hb,
    bitsVal_testBit _ _ ht, bitsVal_congr fun i hi => Λ.payload_zero_pos hi, posVal]

private theorem payload_lt {σ : ℕ → Bool} {j ℓ w b : ℕ} (hb : b < Λ.P) :
    Λ.payload σ j ℓ w b = σ (Λ.arrAt j ℓ w b) := by
  simp [payload, hb]

end Layout

/-! ### The machine-specific part -/

section Soundness

open scoped Layout

variable {k : ℕ} {State : Type} [Fintype State] {ntm : MultiTapeNTM k Bool State} {κ : ℕ}
  {x : List Bool} {σ : ℕ → Bool}

local notation "Λ" => layoutOf k State κ
local notation "D" => machineData ntm

/-- **Consecutive finite parts form allowed pairs.** -/
private theorem pair_of_sat (h : (Λ).Sat D (x[·]?) σ) {t : ℕ} (ht : t + 1 < (Λ).N) :
    ∃ c c' : Ctrl k State, Ctrl.Allowed ntm c c' ∧
      (∀ i < ctrlWidth k State, σ ((Λ).vRec t i) = ctrlBit c i) ∧
      ∀ i < ctrlWidth k State, σ ((Λ).vRec (t + 1) i) = ctrlBit c' i := by
  have hm := (Λ).meaning_of_sat D _ h (fam := .step) (inst := t) (by grind)
  simp only [Layout.Meaning, Layout.stepPats, machineData, List.map_map, List.mem_map] at hm
  obtain ⟨_, ⟨⟨c, c'⟩, hcc, rfl⟩, hlits⟩ := hm
  refine ⟨c, c', mem_allowedPairs.1 hcc, fun i hi => ?_, fun i hi => ?_⟩
  · have := hlits _ (List.mem_map.2 ⟨i, List.mem_range.2 (by grind), rfl⟩)
    grind
  · have := hlits _ (List.mem_map.2 ⟨ctrlWidth k State + i, List.mem_range.2 (by grind), rfl⟩)
    grind

private theorem ctrlOf_eq {t : ℕ} {c : Ctrl k State}
    (h : ∀ i < ctrlWidth k State, σ ((Λ).vRec t i) = ctrlBit c i) : (Λ).ctrlOf σ t = c := by
  simp only [Layout.ctrlOf, decCtrl_congr h, decCtrl_ctrlBit]

private theorem allowed_of_sat (h : (Λ).Sat D (x[·]?) σ) {t : ℕ} (ht : t + 1 < (Λ).N) :
    Ctrl.Allowed ntm ((Λ).ctrlOf σ t) ((Λ).ctrlOf σ (t + 1)) := by
  obtain ⟨c, c', hcc, h1, h2⟩ := pair_of_sat h ht
  rwa [ctrlOf_eq h1, ctrlOf_eq h2]

/-- The bits of the finite part of every record are those of its decoding. -/
private theorem ctrlBits_of_sat (h : (Λ).Sat D (x[·]?) σ) {t : ℕ} (ht : t < (Λ).N) :
    ∀ i < ctrlWidth k State, σ ((Λ).vRec t i) = ctrlBit ((Λ).ctrlOf σ t : Ctrl k State) i := by
  rcases Nat.lt_or_ge (t + 1) (Λ).N with ht' | ht'
  · obtain ⟨c, c', -, h1, -⟩ := pair_of_sat h ht'
    rwa [ctrlOf_eq h1]
  · obtain ⟨c, c', -, -, h1⟩ := pair_of_sat h (t := t - 1) (by grind)
    rw [show t - 1 + 1 = t by grind] at h1
    rwa [ctrlOf_eq h1]

/-- The state field of record `t` holds the state whose literals are written there. -/
private theorem state_of_lits (h : (Λ).Sat D (x[·]?) σ) {t : ℕ} (ht : t < (Λ).N) {q : Option State}
    (hq : Layout.LitsHold σ ((Λ).fieldLits t 0 ((List.range (stWidth State)).map (stateBit q)))) :
    ((Λ).ctrlOf σ t : Ctrl k State).state = q := by
  have hb := ctrlBits_of_sat h ht
  simp only [Layout.litsHold_fieldLits, List.length_map, List.length_range, Nat.zero_add,
    List.getD_eq_getElem?_getD] at hq
  exact stateBit_injective fun i hi => by grind

/-- The output field of record `t` holds the output view whose literals are written there. -/
private theorem out_of_lits (h : (Λ).Sat D (x[·]?) σ) {t : ℕ} (ht : t < (Λ).N) {o : OutView}
    (hout : Layout.LitsHold σ ((Λ).fieldLits t ((Λ).S + 6) (Layout.two (outBit o)))) :
    ((Λ).ctrlOf σ t : Ctrl k State).out = o := by
  have hb := ctrlBits_of_sat h ht
  simp only [Layout.litsHold_fieldLits, Layout.length_two, layoutOf_S] at hout
  exact outBit_injective fun i hi => by grind

/-! ### The first and the last record -/

private theorem init_of_sat (h : (Λ).Sat D (x[·]?) σ) :
    ((Λ).ctrlOf σ 0 : Ctrl k State).state = some ntm.q₀ ∧
      (∀ j < k, (Λ).posVal σ 0 j = (Λ).N) ∧ ((Λ).ctrlOf σ 0 : Ctrl k State).out = .empty := by
  have hm := (Λ).meaning_of_sat D _ h (fam := .init) (inst := 0) (by grind)
  simp only [Layout.Meaning, Layout.initLits, List.forall_mem_append] at hm
  obtain ⟨⟨hq, hpos⟩, hout⟩ := hm
  refine ⟨state_of_lits h (Λ).N_pos hq, fun j hj => ?_, out_of_lits h (Λ).N_pos hout⟩
  have hj' := ((Λ).litsHold_fieldLits (t := 0) (off := (Λ).offPos j)
    (bs := BitString.lowBits (Λ).W (Λ).N)).1 fun l hl =>
      hpos l (List.mem_flatMap.2 ⟨j, List.mem_range.2 hj, hl⟩)
  rw [Layout.posVal, ← Layout.digits_iff (by grind)]
  intro i hi
  rw [hj' i (by simpa using hi), BitString.getD_lowBits hi]

private theorem final_of_sat (h : (Λ).Sat D (x[·]?) σ) :
    ((Λ).ctrlOf σ ((Λ).N - 1) : Ctrl k State).state = none ∧
      ((Λ).ctrlOf σ ((Λ).N - 1) : Ctrl k State).out = .one true := by
  have hm := (Λ).meaning_of_sat D _ h (fam := .final) (inst := 0) (by grind)
  simp only [Layout.Meaning, Layout.finalLits, List.forall_mem_append] at hm
  exact ⟨state_of_lits h (by grind) hm.1, out_of_lits h (by grind) hm.2⟩

/-! ### The input head -/

/-- The symbol under the input head in record `t` is bit `t` of the input, or a blank. -/
private theorem inSym_of_sat (h : (Λ).Sat D (x[·]?) σ) {t : ℕ} (ht : t < (Λ).N) :
    ((Λ).ctrlOf σ t : Ctrl k State).inSym = x[t]? := by
  have hm := (Λ).meaning_of_sat D _ h (fam := .inSym) (inst := t) ht
  simp only [Layout.Meaning, Layout.inSymLits, Layout.litsHold_fieldLits, Layout.length_two,
    layoutOf_S] at hm
  have hb := ctrlBits_of_sat h ht
  exact symBit_injective fun i hi => by grind

/-- For a machine that sweeps its input, a record that has halted comes after the input. -/
private theorem le_of_halted (hs : ntm.SweepsInput) (h : (Λ).Sat D (x[·]?) σ) :
    ∀ t < (Λ).N, ((Λ).ctrlOf σ t : Ctrl k State).state = none → x.length ≤ t
  | 0, _, hn => by rw [(init_of_sat h).1] at hn; cases hn
  | t + 1, ht, hn => by
    have hal := allowed_of_sat h ht
    rcases hq : ((Λ).ctrlOf σ t : Ctrl k State).state with _ | q
    · have := le_of_halted hs h t (by omega) hq
      omega
    · simp only [Ctrl.Allowed, hq] at hal
      have := (hs q _ _ _ hal.1).2 hn
      rw [inSym_of_sat h (by omega), List.getElem?_eq_none_iff] at this
      omega

/-! ### The work heads -/

/-- **A work head moves as its finite part says**, while its offset position stays inside
`[1, 2 ^ (τ + 2) - 2]`. -/
private theorem pos_succ_of_sat (h : (Λ).Sat D (x[·]?) σ) {t : ℕ} (ht : t + 1 < (Λ).N) (j : Fin k)
    (hlo : 1 ≤ (Λ).posVal σ t j) (hhi : (Λ).posVal σ t j + 2 ≤ 2 ^ (Λ).W) :
    ((Λ).posVal σ (t + 1) j : ℤ) =
      (Λ).posVal σ t j + ((((Λ).ctrlOf σ t : Ctrl k State).move j : SignType) : ℤ) := by
  have hm := (Λ).meaning_of_sat D _ h (fam := .workMove) (inst := t * k + j) (by
    simp only [Layout.count, layoutOf_k]
    exact Nat.mul_comm _ _ ▸ Nat.mul_add_lt_mul_of_lt_of_lt (by omega) j.isLt)
  simp only [Layout.Meaning, layoutOf_k, Nat.mul_add_div_of_lt t j.isLt,
    Nat.mul_add_mod_of_lt (a := t) j.isLt, Layout.length_posPairs] at hm
  have hb := ctrlBits_of_sat h (t := t) (by omega)
  set m := ((Λ).ctrlOf σ t : Ctrl k State).move j
  have hM : ∀ b < 2, σ ((Λ).vRec t ((Λ).offTape j + (4 + b))) = moveBit m b := fun b hb2 => by
    rw [layoutOf_offTape, ← Nat.add_assoc, hb _ (by grind), ctrlBit_move _ j hb2]
  have hgf : ∀ i < (Λ).W, σ ((Λ).vRec (t + 1) ((Λ).offPos j + i)) =
      addTarget (moveBit m 0) (moveBit m 1) (fun i => σ ((Λ).vRec t ((Λ).offPos j + i))) i := by
    intro i hi
    have hi' := hm i hi
    rw [(Λ).getD_posPairs hi, hM 0 (by omega), hM 1 (by omega)] at hi'
    exact hi'.trans (addTarget_congr fun j' hj' => by
      simp only [(Λ).getD_posPairs (by omega : j' < (Λ).W)])
  simp only [Layout.posVal] at hlo hhi ⊢
  rw [bitsVal_congr hgf]
  exact Layout.bitsVal_addTarget_moveBit m _ hlo (by omega)

/-- **The work heads stay in range**: the offset work-head position of record `t` is within `t` of
`N`. -/
private theorem bounds_of_sat (h : (Λ).Sat D (x[·]?) σ) :
    ∀ t < (Λ).N, ∀ j : Fin k, (Λ).N - t ≤ (Λ).posVal σ t j ∧ (Λ).posVal σ t j ≤ (Λ).N + t := by
  intro t ht j
  induction t with
  | zero =>
    have := (init_of_sat h).2.1 j j.isLt
    omega
  | succ t ih =>
    have := ih (by omega)
    have hstep := pos_succ_of_sat h ht j (by omega) (by grind)
    rcases hmv : ((Λ).ctrlOf σ t : Ctrl k State).move j with _ | _ | _ <;>
      simp [hmv] at hstep <;> omega

/-! ### The work tapes -/

private theorem payload_succ (h : (Λ).Sat D (x[·]?) σ) {j ℓ w : ℕ} (hj : j < k) (hℓ : ℓ < (Λ).L)
    (hw : w < (Λ).N) :
    (Λ).payload σ j (ℓ + 1) w =
      swapLayer ((Λ).expo ℓ) (fun w' => σ ((Λ).vFlag j ℓ w')) ((Λ).payload σ j ℓ) w := by
  funext b
  by_cases hb : b < (Λ).P
  · have hm := (Λ).meaning_of_sat D _ h (fam := .switch)
      (inst := ((j * (Λ).L + ℓ) * (Λ).N + w) * (Λ).P + b) (by
        simp only [Layout.count, layoutOf_k]
        exact Nat.mul_comm _ _ ▸ Nat.mul_add_lt_mul_of_lt_of_lt
          (Nat.mul_comm _ _ ▸ Nat.mul_add_lt_mul_of_lt_of_lt
            (Nat.mul_comm _ _ ▸ Nat.mul_add_lt_mul_of_lt_of_lt hj hℓ) hw) hb)
    simp only [Layout.Meaning, Nat.mul_add_div_of_lt _ hb, Nat.mul_add_mod_of_lt hb,
      Nat.mul_add_div_of_lt _ hw, Nat.mul_add_mod_of_lt hw,
      Nat.mul_add_div_of_lt _ hℓ, Nat.mul_add_mod_of_lt hℓ] at hm
    simp only [Layout.payload, swapLayer, swapSource, hb, ite_true, hm]
    by_cases hf : σ ((Λ).vFlag j ℓ (low ((Λ).expo ℓ) w)) = true <;> simp [hf]
  · simp [Layout.payload, swapLayer, hb]

private theorem payload_stage (h : (Λ).Sat D (x[·]?) σ) {j : ℕ} (hj : j < k) :
    ∀ ℓ ≤ (Λ).L, ∀ w < (Λ).N, (Λ).payload σ j ℓ w =
      stage (schedule (Λ).τ) (fun ℓ w' => σ ((Λ).vFlag j ℓ w')) ((Λ).payload σ j 0) ℓ w := by
  intro ℓ hℓ
  induction ℓ with
  | zero => intro w _; rfl
  | succ ℓ ih =>
    intro w hw
    rw [payload_succ h hj hℓ hw, stage]
    have hpw : partner ((Λ).expo ℓ) w < (Λ).N := partner_lt ((Λ).expo_lt hℓ) hw
    simp only [swapLayer]
    rw [ih (by omega) _ (by simp only [swapSource]; split_ifs <;> assumption)]
    rfl

/-- **Every symbol read is what the tape holds.** -/
private theorem reads_eq_of_sat (h : (Λ).Sat D (x[·]?) σ) {t : ℕ} (ht : t < (Λ).N) (j : Fin k) :
    ((Λ).recOf x.length σ t : StepRecord k State).reads j =
      StepRecord.tapeAt ((Λ).recOf (State := State) x.length σ) j t
        (((Λ).recOf x.length σ t : StepRecord k State).pos j) := by
  obtain ⟨htt, hff⟩ := (Λ).consts_of_sat D _ h
  have hN : (Λ).N = 2 ^ (Λ).τ := rfl
  obtain ⟨π, hπ⟩ := exists_perm_stage (fun p hp => (mem_schedule hp).1.trans_le (mem_schedule hp).2)
    (fun ℓ w' => σ ((Λ).vFlag j ℓ w')) ((Λ).payload σ j 0) (Λ).L le_rfl
  have hL : ∀ w : Fin (2 ^ (Λ).τ), (Λ).payload σ j (Λ).L w = (Λ).payload σ j 0 (π w) := fun w =>
    (payload_stage h j.isLt (Λ).L le_rfl w (w.isLt.trans_eq hN.symm)).trans (hπ w)
  set p : ℕ → ℕ := fun s => (Λ).posVal σ s j
  have hBv : ∀ {w b}, b < (Λ).P → σ ((Λ).arrAt j (Λ).L w b) = (Λ).payload σ j (Λ).L w b :=
    fun hb => ((Λ).payload_lt hb).symm
  have hsortedAt : ∀ u < (Λ).N, (Λ).Meaning D (x[·]?) σ .sorted (j * (Λ).N + u) := fun u hu =>
    (Λ).meaning_of_sat D _ h (by
      simp only [Layout.count, layoutOf_k]
      exact Nat.mul_comm _ _ ▸ Nat.mul_add_lt_mul_of_lt_of_lt j.isLt hu)
  -- the sorted keys strictly increase
  have hkey : ∀ u (hu : u < (Λ).N), 0 < u →
      (π ⟨u - 1, by omega⟩ : ℕ) + 2 ^ (Λ).τ * p (π ⟨u - 1, by omega⟩) <
        π ⟨u, by omega⟩ + 2 ^ (Λ).τ * p (π ⟨u, by omega⟩) := by
    intro u hu h0
    have hm := hsortedAt u hu
    simp only [Layout.Meaning, Nat.mul_add_div_of_lt _ hu, Nat.mul_add_mod_of_lt hu,
      show u ≠ 0 by omega, ite_false, Layout.length_keyPairs] at hm
    have hk := hm.1
    have hkl : bitsVal (fun i => σ (((Λ).keyPairs j u).getD i (0, 0)).1) ((Λ).τ + (Λ).W) =
        bitsVal ((Λ).payload σ j (Λ).L (u - 1)) ((Λ).τ + (Λ).W) :=
      bitsVal_congr fun i hi => by rw [(Λ).getD_keyPairs hi]; exact hBv (by grind)
    have hkr : bitsVal (fun i => σ (((Λ).keyPairs j u).getD i (0, 0)).2) ((Λ).τ + (Λ).W) =
        bitsVal ((Λ).payload σ j (Λ).L u) ((Λ).τ + (Λ).W) :=
      bitsVal_congr fun i hi => by rw [(Λ).getD_keyPairs hi]; exact hBv (by grind)
    rw [hkl, hkr, hL ⟨u - 1, by omega⟩, hL ⟨u, by omega⟩,
      (Λ).key_payload_zero htt hff ((π _).isLt.trans_eq hN.symm),
      (Λ).key_payload_zero htt hff ((π _).isLt.trans_eq hN.symm)] at hk
    exact hk
  rw [StepRecord.tapeAt_of_sorted ((Λ).recOf x.length σ) j le_rfl π p
    (fun s _ t _ => by simp only [Layout.recOf, p]; omega) hkey ⟨t, ht⟩]
  set u : ℕ := (π.symm ⟨t, by omega⟩ : ℕ) with hu
  have huN : u < 2 ^ (Λ).τ := (π.symm ⟨t, by omega⟩).isLt
  have hπu : π ⟨u, huN⟩ = ⟨t, by omega⟩ := by simp [hu]
  have hread : ∀ i < 2, (Λ).payload σ j (Λ).L u ((Λ).τ + (Λ).W + i) =
      symBit (((Λ).ctrlOf σ t : Ctrl k State).read j) i := fun i hi => by
    rw [hL ⟨u, huN⟩, hπu, (Λ).payload_zero_read hi, layoutOf_offTape,
      ctrlBits_of_sat h ht _ (by grind), ctrlBit_read _ j hi]
  have hmeaning := hsortedAt u (by omega)
  simp only [Layout.Meaning, Nat.mul_add_div_of_lt _ (show u < (Λ).N by omega),
    Nat.mul_add_mod_of_lt (show u < (Λ).N by omega)] at hmeaning
  have hposBit : ∀ (w : Fin (2 ^ (Λ).τ)) {i}, i < (Λ).W →
      σ ((Λ).arrAt j (Λ).L w ((Λ).τ + i)) = σ ((Λ).vRec (π w) ((Λ).offPos j + i)) := fun w i hi =>
    by rw [hBv (by grind), hL w, (Λ).payload_zero_pos hi]
  have hsame_iff : (∀ q ∈ (Λ).samePairs j u, σ q.1 = σ q.2) ↔
      p (π ⟨u - 1, by omega⟩ : ℕ) = p t := by
    simp only [Layout.samePairs, List.mem_map, List.mem_range, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂, p, Layout.posVal]
    refine ⟨fun hs => bitsVal_congr fun i hi => ?_, fun hp i hi => ?_⟩
    · have := hs i hi
      rwa [hposBit ⟨u - 1, by omega⟩ hi, hposBit ⟨u, huN⟩ hi, hπu] at this
    · rw [hposBit ⟨u - 1, by omega⟩ hi, hposBit ⟨u, huN⟩ hi, hπu]
      exact bitsVal_injective hp i hi
  split_ifs with hc
  · obtain ⟨h0, hpp⟩ := hc
    set t' := π ⟨u - 1, by omega⟩
    have hlt : (t' : ℕ) < t :=
      (StepRecord.lt_of_key_lt (t'.isLt.trans_eq hN.symm) ht
        (by simpa [hπu, hN] using hkey u (by omega) h0)).2 hpp
    rw [ite_eq_right (by omega)] at hmeaning
    obtain ⟨h0', h1'⟩ := hmeaning.2.1 (hsame_iff.2 hpp)
    have ha : ∀ i < 2, (Λ).payload σ j (Λ).L (u - 1) ((Λ).τ + (Λ).W + 2 + i) =
        symBit (((Λ).ctrlOf σ t' : Ctrl k State).after j) i := fun i hi => by
      rw [hL ⟨u - 1, by omega⟩, (Λ).payload_zero_after hi, layoutOf_offTape,
        ctrlBits_of_sat h (t'.isLt.trans_eq hN.symm) _ (by grind), ctrlBit_after _ j hi]
    have hafter : ((Λ).ctrlOf σ t : Ctrl k State).read j =
        ((Λ).ctrlOf σ t' : Ctrl k State).after j := symBit_injective fun i hi => by
      rw [← hread i hi, ← ha i hi, ← hBv (by grind), ← hBv (by grind)]
      interval_cases i <;> [simpa using h0'; exact h1']
    have hal := allowed_of_sat h (t := t') (by omega)
    simp only [Layout.recOf, StepRecord.cellAfter, hafter]
    cases hs : ((Λ).ctrlOf σ t' : Ctrl k State).state <;> simp_all [Ctrl.Allowed, Ctrl.action]
  · simp only [Layout.recOf]
    refine symBit_injective fun i hi => ?_
    rw [← hread i hi, ← hBv (by grind)]
    by_cases hu0 : u = 0
    · rw [ite_eq_left hu0] at hmeaning
      interval_cases i <;> simp [hu0, hmeaning, symBit]
    · rw [ite_eq_right hu0] at hmeaning
      have hne : ¬ ∀ q ∈ (Λ).samePairs j u, σ q.1 = σ q.2 := fun hs => hc ⟨by omega, hsame_iff.1 hs⟩
      interval_cases i <;> grind

/-! ### Soundness -/

/-- **A satisfying assignment reads back as a valid sequence of records**, for a machine that sweeps
its input. -/
theorem valid_of_sat (hs : ntm.SweepsInput) (h : (Λ).Sat D (x[·]?) σ) :
    StepRecord.Valid ntm x (Λ).N ((Λ).recOf x.length σ) := by
  obtain ⟨hq0, hpos0, hout0⟩ := init_of_sat h
  obtain ⟨hhalt, hacc⟩ := final_of_sat h
  have hbd := bounds_of_sat h
  refine ⟨hq0, by simp [Layout.recOf, StepRecord.sweepPos],
    fun j => by simp [Layout.recOf, hpos0 j j.isLt], hout0,
    fun t ht => ?_, fun t ht q hq => ?_, fun t ht j => reads_eq_of_sat h ht j, hhalt, hacc⟩
  · have hal := allowed_of_sat h ht
    have hposS : ∀ j : Fin k, ((Λ).posVal σ (t + 1) j : ℤ) =
        (Λ).posVal σ t j + ((((Λ).ctrlOf σ t : Ctrl k State).move j : SignType) : ℤ) :=
      fun j => pos_succ_of_sat h ht j (by have := hbd t (by omega) j; omega)
        (by have := hbd t (by omega) j; grind)
    simp only [StepRecord.Follows, Layout.recOf]
    rcases hq : ((Λ).ctrlOf σ t : Ctrl k State).state with _ | q <;>
      simp only [Ctrl.Allowed, hq] at hal
    · refine ⟨hal.1, StepRecord.sweepPos_succ_of_le (le_of_halted hs h t (by omega) hq),
        funext fun j => by simp [hposS j, (hal.2.2.2.2 j).2.1], hal.2.2.2.1⟩
    · refine ⟨rfl, ((congrArg (StepRecord.moveIn x.length (StepRecord.sweepPos x.length t))
          (hs q _ _ _ hal.1).1).trans (StepRecord.moveIn_sweepPos _ _)).symm,
        funext fun j => by simp only [hposS j, Ctrl.action]; ring, hal.2.1⟩
  · rcases Nat.lt_or_ge (t + 1) (Λ).N with ht' | ht'
    · have hal := allowed_of_sat h ht'
      simp only [Layout.recOf] at hq ⊢
      simp only [Ctrl.Allowed, hq] at hal
      rw [StepRecord.inSym_sweepPos, ← inSym_of_sat h ht]
      exact hal.1
    · have : t = (Λ).N - 1 := by omega
      simp [this, Layout.recOf, hhalt] at hq

/-- **Soundness of the quasilinear formula**: for a machine that sweeps its input, a satisfying
assignment gives an accepting run. -/
theorem accepts_of_sat (hs : ntm.SweepsInput) (h : (Λ).Sat D (x[·]?) σ) : ntm.Accepts x :=
  StepRecord.accepts_of_valid (valid_of_sat hs h) (by grind)

end Soundness

end Cslib.Complexity.CookLevin.Quasilinear
