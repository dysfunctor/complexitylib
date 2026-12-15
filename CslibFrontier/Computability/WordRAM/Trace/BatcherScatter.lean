/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.BatcherLiveWires
import all CslibFrontier.Computability.WordRAM.Trace.DescriptorRelocation
import CslibFrontier.Computability.WordRAM.RegisterFrame

/-!
# Scatter local comparator outputs into the scheduled live-wire rows
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.PairSweep.DescriptorRelocation.LiveWires

open Circuits Circuits.Boolean BatcherSchedule

private def scatterAdvance : Code .exact 17 :=
  .seq (.op (.exactBin .add rowSource rowSource three)) <|
  .seq (.op (.exactBin .add rowTarget rowTarget one))
    (.op (.exactBin .sub remain remain one))

private def scatterStep : Code .exact 17 :=
  .seq (.op (.load ref rowSource)) <|
  .seq translate <|
  .seq (.op (.store rowTarget ref)) scatterAdvance

private def scatterRange : Code .exact 17 := .loop (.lt zero remain) scatterStep

private def scatterRangeInitial (src dst count feed inputCount wireFrontier : ℕ)
    (mem : ℕ → ℕ) : Data 17 :=
  ⟨![src, dst, 0, 0, feed, inputCount, wireFrontier, count, 0, 1, 3, 0, 0, 0, 0, 0, 0], mem⟩

private def fromTemplate (x : Data 17) (i : ℕ) : ℕ :=
  wire (x.regs inputs) (x.regs frontier) (fun j => x.mem (x.regs inputSource + j))
    (x.mem (x.regs rowSource + 3 * i))

private theorem translate_same (x : Data 17) (i : Fin 17) (hr : i ≠ ref) (hp : i ≠ pointer) :
    (translateData x).regs i = x.regs i := by
  by_cases h : x.regs ref < x.regs inputs <;>
    simp [translateData, h, Data.set_regs, hr, hp]

private def scatterKept (x y : Data 17) : Prop :=
  ∀ i : Fin 17, i ∉ [rowSource, rowTarget, remain, ref, pointer] → y.regs i = x.regs i

private theorem scatterStep_exec (w : ℕ) (x : Data 17)
    (h1 : x.regs one = 1) (h3 : x.regs three = 3)
    (ht : 1 ≤ x.regs remain) (hc : Fits w (x.regs remain - 1))
    (hr : Fits w (x.regs rowSource + 3)) (hd : Fits w (x.regs rowTarget + 1))
    (haddr : Fits w (x.regs inputSource + x.regs inputs))
    (hw : Fits w (x.mem (x.regs rowSource)))
    (hf : x.regs inputs ≤ x.mem (x.regs rowSource) →
      Fits w (x.regs frontier + (x.mem (x.regs rowSource) - x.regs inputs))) :
    ∃ y, ExecWithin w scatterStep x y 9 ∧ scatterKept x y ∧
      y.regs rowSource = x.regs rowSource + 3 ∧ y.regs rowTarget = x.regs rowTarget + 1 ∧
      y.regs remain = x.regs remain - 1 ∧
      y.mem = Function.update x.mem (x.regs rowTarget) (fromTemplate x 0) := by
  let a := x.set ref (x.mem (x.regs rowSource))
  let b := translateData a
  let c := b.write (x.regs rowTarget) (fromTemplate x 0)
  let y := ((c.set rowSource (x.regs rowSource + 3)).set rowTarget
    (x.regs rowTarget + 1)).set remain (x.regs remain - 1)
  have aRead (j : Fin 17) (hj : j ≠ ref) : a.regs j = x.regs j :=
    Function.update_of_ne hj _ _
  have bRead (j : Fin 17) (hj : j ≠ ref) (hk : j ≠ pointer) : b.regs j = x.regs j :=
    (translate_same a j hj hk).trans (aRead j hj)
  have hsrc : c.regs rowSource = x.regs rowSource := bRead _ (by decide) (by decide)
  have hdst : c.regs rowTarget = x.regs rowTarget := bRead _ (by decide) (by decide)
  have hrem : c.regs remain = x.regs remain := bRead _ (by decide) (by decide)
  have hOne : c.regs one = 1 := (bRead _ (by decide) (by decide)).trans h1
  have hThree : c.regs three = 3 := (bRead _ (by decide) (by decide)).trans h3
  have hread : Exec w (.op (.load ref rowSource) : Code .exact 17) x a 1 := by
    refine WP.Exact.exec ?_
    wram_exec []
    rfl
  have hrw : a.regs ref = x.mem (x.regs rowSource) := rfl
  have hm₀ : b.mem = x.mem := (translate_fields a).2
  have him : a.regs inputSource = x.regs inputSource := aRead _ (by decide)
  have hin : a.regs inputs = x.regs inputs := aRead _ (by decide)
  have hfr : a.regs frontier = x.regs frontier := aRead _ (by decide)
  have hval : b.regs ref = fromTemplate x 0 := by
    have hh := (translate_fields a).1
    have hmem : a.mem = x.mem := rfl
    simpa only [him, hin, hfr, hrw, hmem, fromTemplate, Nat.mul_zero, Nat.add_zero] using hh
  have htrans : ExecWithin w translate a b 4 :=
    translate_exec w a (hrw ▸ hw) (by simpa only [him, hin] using haddr)
      (by simpa only [hin, hfr, hrw] using hf)
  have hstore : Exec w (.op (.store rowTarget ref) : Code .exact 17) b c 1 := by
    refine WP.Exact.exec ?_
    have he : b.regs rowTarget = x.regs rowTarget := hdst
    wram_exec [he, hval]
    rfl
  have hstep : Exec w scatterAdvance c y 3 := by
    have hPos : 1 ≤ c.regs remain := hrem.symm ▸ ht
    refine WP.Exact.exec ?_
    wram_exec [scatterAdvance, hsrc, hdst, hrem, hOne, hThree, hPos, hr, hd, hc]
    rfl
  have hy : ExecWithin w scatterStep x y 9 :=
    hread.within.seq (htrans.seq (hstore.within.seq hstep.within))
  refine ⟨y, hy, ?_, rfl, rfl, rfl, ?_⟩
  · intro j hj
    have hS : j ≠ rowSource := fun h => hj (by simp [h])
    have hT : j ≠ rowTarget := fun h => hj (by simp [h])
    have hR : j ≠ remain := fun h => hj (by simp [h])
    have hF : j ≠ ref := fun h => hj (by simp [h])
    have hP : j ≠ pointer := fun h => hj (by simp [h])
    have hkeep : c.regs j = x.regs j := bRead j hF hP
    simpa only [y, Data.set_regs, Function.update_of_ne hS, Function.update_of_ne hT,
      Function.update_of_ne hR] using hkeep
  · change Function.update b.mem (x.regs rowTarget) (fromTemplate x 0) = _
    rw [hm₀]

private theorem scatterRange_exec (w count gateCount : ℕ) (x : Data 17)
    (h0 : x.regs zero = 0) (h1 : x.regs one = 1) (h3 : x.regs three = 3)
    (hc : x.regs remain = count)
    (hloc : Fits w (x.regs inputs + gateCount))
    (hglob : Fits w (x.regs frontier + gateCount))
    (hfits : Fits w (x.regs inputSource + x.regs inputs))
    (hsrc : x.regs rowSource + 3 * count ≤ x.regs rowTarget)
    (hdst : x.regs rowTarget + count ≤ x.regs inputSource)
    (ht : ∀ i < count, x.mem (x.regs rowSource + 3 * i) < x.regs inputs + gateCount) :
    ∃ y, ExecWithin w scatterRange x y (11 * count + 2) ∧
      (∀ i < count, y.mem (x.regs rowTarget + i) = fromTemplate x i) ∧
      ∀ a, a < x.regs rowTarget ∨ x.regs rowTarget + count ≤ a → y.mem a = x.mem a := by
  induction count generalizing x with
  | zero =>
    have hguard : ¬ (Cond.lt zero remain).Holds x := by simp [Cond.Holds, h0, hc]
    exact ⟨x, (Exec.loop_exit hguard).within, fun i h => (Nat.not_lt_zero i h).elim,
      fun _ _ => rfl⟩
  | succ count ih =>
    have hv : x.mem (x.regs rowSource) < x.regs inputs + gateCount := by
      simpa only [Nat.mul_zero, Nat.add_zero] using ht 0 (Nat.zero_lt_succ _)
    have hp : 1 ≤ x.regs remain := by omega
    have hd : Fits w (x.regs remain - 1) := hfits.of_le (by omega)
    have ha : Fits w (x.regs rowSource + 3) := hfits.of_le (by omega)
    have hb : Fits w (x.regs rowTarget + 1) := hfits.of_le (by omega)
    have hw : Fits w (x.mem (x.regs rowSource)) := hloc.of_le (by omega)
    have hf (h : x.regs inputs ≤ x.mem (x.regs rowSource)) :
        Fits w (x.regs frontier + (x.mem (x.regs rowSource) - x.regs inputs)) :=
      hglob.of_le (by omega)
    obtain ⟨z, hz, hKeep, hs, hd', hcnt, hm⟩ :=
      scatterStep_exec w x h1 h3 hp hd ha hb hfits hw hf
    have hz0 : z.regs zero = 0 := (hKeep _ (by decide)).trans h0
    have hz1 : z.regs one = 1 := (hKeep _ (by decide)).trans h1
    have hz3 : z.regs three = 3 := (hKeep _ (by decide)).trans h3
    have hin : z.regs inputs = x.regs inputs := hKeep _ (by decide)
    have hfr : z.regs frontier = x.regs frontier := hKeep _ (by decide)
    have hfeed : z.regs inputSource = x.regs inputSource := hKeep _ (by decide)
    have hn : z.regs remain = count := by omega
    have nextSource (i : ℕ) : z.regs rowSource + 3 * i =
        x.regs rowSource + 3 * (i + 1) := by rw [hs]; omega
    have nextDst (i : ℕ) : z.regs rowTarget + i = x.regs rowTarget + (i + 1) := by
      rw [hd']
      omega
    have htape (i : ℕ) (hi : i < count) :
        z.mem (z.regs rowSource + 3 * i) = x.mem (x.regs rowSource + 3 * (i + 1)) := by
      rw [nextSource, hm, Function.update_of_ne (by omega)]
    have haux (i : ℕ) (hi : i < count) :
        z.mem (z.regs rowSource + 3 * i) < z.regs inputs + gateCount := by
      rw [htape i hi, hin]
      exact ht (i + 1) (by omega)
    obtain ⟨y, hy, hyRows, hyMem⟩ := ih z hz0 hz1 hz3 hn
      (by simpa only [hin] using hloc) (by simpa only [hfr] using hglob)
      (by simpa only [hin, hfeed] using hfits) (by rw [hs, hd']; omega)
      (by rw [hd', hfeed]; omega) haux
    have hguard : (Cond.lt zero remain).Holds x := by simp [Cond.Holds, h0, hc]
    refine ⟨y, ?_, ?_, ?_⟩
    · rw [show 11 * (count + 1) + 2 = 9 + (11 * count + 2) + 2 by omega]
      exact ExecWithin.loop_iter hguard hz hy
    · intro i hi
      cases i with
      | zero =>
        rw [Nat.add_zero, hyMem _ (.inl (by rw [hd']; omega)), hm, Function.update_self]
      | succ i =>
        have hi' : i < count := by omega
        rw [← nextDst, hyRows i hi']
        have hmem (k : ℕ) : z.mem (z.regs inputSource + k) = x.mem (x.regs inputSource + k) := by
          rw [hfeed, hm, Function.update_of_ne (by omega)]
        unfold fromTemplate
        rw [hin, hfr, htape i hi']
        congr 1
        exact funext hmem
    · intro a ha'
      rw [hyMem a (by rw [hd']; exact ha'.imp (by omega) (by omega)), hm,
        Function.update_of_ne (by rcases ha' with h | h <;> omega)]

private abbrev lowBank : Fin 17 ↪ Fin 34 := Fin.castAddEmb 17
private abbrev highBank : Fin 17 ↪ Fin 34 := Fin.natAddEmb 17

private def firstPayload (L : Layout) : ℕ := L.sourceRows + 3 * L.gates + 7

private def lowAddress (live r : ℕ) (p : Comparison) : ℕ :=
  live + (p.1.base + p.2) * r

private def highAddress (live r : ℕ) (p : Comparison) : ℕ :=
  live + (p.1.base + p.1.pairs + p.2) * r

/-- Read the normalized template output columns and replace the two selected live rows. -/
def scatterCode : Code .exact 34 :=
  .seq (scatterRange.rename lowBank) (scatterRange.rename highBank)

/-- Both scatter passes use the original pair's gathered feed and gate frontier. -/
def scatterInitial (p : Comparison) (r live : ℕ) (L : Layout) (mem : ℕ → ℕ) : Data 34 :=
  ⟨Fin.append (scatterRangeInitial (firstPayload L) (lowAddress live r p) r
      L.feed L.inputs L.frontier mem).regs
    (scatterRangeInitial (firstPayload L + 3 * r) (highAddress live r p) r
      L.feed L.inputs L.frontier mem).regs, mem⟩

private theorem payload_source {k r : ℕ} (key : Fin k → Fin r) (up : Bool)
    (L : Layout) {mem : ℕ → ℕ}
    (ht : DescriptionImage (comparator key up) L.sourceRows L.sourceOps mem)
    (hg : L.gates = (comparator key up).size) (i : Fin (r + r)) :
    mem (firstPayload L + 3 * i.val) =
      ((comparator key up).outputs (Fin.natAdd 2 i)).toNat := by
  have he : firstPayload L + 3 * i.val =
      (L.sourceRows + 3 * (comparator key up).size + 1) + 3 * (2 + i.val) := by
    unfold firstPayload
    rw [hg]
    omega
  have hl : 2 + i.val < 2 + (r + r) := by have := i.isLt; omega
  rw [he, BatcherLayer.outputSource key up ht _ hl]
  simp only [Circuit.code, List.getElem?_ofFn, hl, ↓reduceDIte, Option.getD_some]
  rfl

/-- One fixed program updates just the two physical live rows. The values use the same
relocation map as the emitted comparator gate rows, with all feed reads from the old snapshot. -/
theorem scatterCode_exec {k r : ℕ} (w d rank live : ℕ) (up : Bool) (p : Comparison)
    (key : Fin k → Fin r) (L : Layout) (mem : ℕ → ℕ)
    (hp : sortAt d 0 up rank = some p)
    (ht : DescriptionImage (comparator key p.1.up) L.sourceRows L.sourceOps mem)
    (hin : L.inputs = r + r) (hg : L.gates = (comparator key p.1.up).size)
    (hs : L.sourceRows + (graphDescription (comparator key p.1.up).code).1.length + 1 ≤ live)
    (hd : live + BitonicSort.arity d * r ≤ L.feed) (hf : Fits w (L.feed + L.inputs))
    (hloc : Fits w (L.inputs + L.gates)) (hglob : Fits w (L.frontier + L.gates)) :
    let c := comparator key p.1.up
    ∃ y, ExecWithin w scatterCode (scatterInitial p r live L mem) y (22 * r + 4) ∧
      (∀ i : Fin (r + r), y.mem (live + position p i) =
        wire L.inputs L.frontier (fun j => mem (L.feed + j))
          (c.outputs (Fin.natAdd 2 i)).toNat) ∧
      ∀ a, (∀ i : Fin (r + r), a ≠ live + position p i) → y.mem a = mem a := by
  intro c
  let src := firstPayload L
  let lo := lowAddress live r p
  let hi := highAddress live r p
  let x := scatterInitial p r live L mem
  have hg' : L.gates = c.size := hg
  have htemplate : src + 3 * r + 3 * r ≤ live := by
    change L.sourceRows + (graphDescription c.code).1.length + 1 ≤ live at hs
    rw [(graphDescription_lengths c).1] at hs
    dsimp only [src, firstPayload]
    omega
  obtain ⟨_, hdiff, hbound⟩ := sortAt_bounds d 0 up rank p hp
  have hside : lo + r ≤ hi := by
    have hh := Nat.mul_le_mul_right r
      (show p.1.base + p.2 + 1 ≤ p.1.base + p.1.pairs + p.2 by omega)
    rw [Nat.succ_mul] at hh
    dsimp only [lo, hi, lowAddress, highAddress]
    omega
  have hhi : hi + r ≤ L.feed := by
    have hh := Nat.mul_le_mul_right r
      (show p.1.base + p.1.pairs + p.2 + 1 ≤ BitonicSort.arity d by omega)
    rw [Nat.succ_mul] at hh
    dsimp only [hi, highAddress]
    omega
  have hBase : live ≤ lo := Nat.le_add_right ..
  have hx₀ : src + 3 * r ≤ lo := by omega
  have hx₁ : src + 3 * r + 3 * r ≤ hi := by
    have hh : live ≤ hi := Nat.le_add_right ..
    omega
  have hraw (i : Fin (r + r)) :
      mem (src + 3 * i.val) = (c.outputs (Fin.natAdd 2 i)).toNat :=
    payload_source key p.1.up L ht hg i
  have htyped (i : Fin (r + r)) : mem (src + 3 * i.val) < L.inputs + L.gates := by
    rw [hraw i, hin, hg']
    exact Wire.toNat_lt _
  let lower := scatterRangeInitial src lo r L.feed L.inputs L.frontier mem
  let upper := scatterRangeInitial (src + 3 * r) hi r L.feed L.inputs L.frontier mem
  have hL : x.comap lowBank = lower := by
    ext j : 2
    · exact Fin.append_left _ _ j
    · rfl
  have hH : x.comap highBank = upper := by
    ext j : 2
    · exact Fin.append_right _ _ j
    · rfl
  have hlt₀ (i : ℕ) (h : i < r) :
      mem (src + 3 * i) < L.inputs + L.gates := htyped (Fin.castAdd r ⟨i, h⟩)
  obtain ⟨u, hu, huVal, huMem⟩ := scatterRange_exec w r L.gates lower rfl rfl rfl rfl
    hloc hglob hf hx₀ (by change lo + r ≤ L.feed; omega) hlt₀
  change ∀ a, a < lo ∨ lo + r ≤ a → u.mem a = mem a at huMem
  let upper' := scatterRangeInitial (src + 3 * r) hi r L.feed L.inputs L.frontier u.mem
  have hFeed (j : ℕ) : u.mem (L.feed + j) = mem (L.feed + j) := huMem _ (.inr (by omega))
  have hSource (j : ℕ) (hj : j < r) :
      u.mem (src + 3 * r + 3 * j) = mem (src + 3 * (r + j)) := by
    rw [huMem _ (.inl (by omega))]
    congr 1
    omega
  have hlt₁ (i : ℕ) (h : i < r) :
      u.mem (src + 3 * r + 3 * i) < L.inputs + L.gates := by
    rw [hSource i h]
    exact htyped (Fin.natAdd r ⟨i, h⟩)
  obtain ⟨v, hv, hvVal, hvMem⟩ := scatterRange_exec w r L.gates upper' rfl rfl rfl rfl
    hloc hglob hf hx₁ hhi hlt₁
  change ∀ a, a < hi ∨ hi + r ≤ a → v.mem a = u.mem a at hvMem
  let z := u.extend lowBank x
  have hZ : z.comap highBank = upper' := by
    ext j : 2
    · have h : z.regs (highBank j) = x.regs (highBank j) :=
        Data.extend_castLE_regs_of_le (hrs := by decide) u x _ (Nat.le_add_right _ _)
      exact h.trans (congrArg (fun x : Data 17 => x.regs j) hH)
    · rfl
  have hu' : ExecWithin w (scatterRange.rename lowBank) x z (11 * r + 2) :=
    ExecWithin.rename lowBank.injective (by rw [hL]; exact hu)
  have hv' : ExecWithin w (scatterRange.rename highBank) z (v.extend highBank z) (11 * r + 2) :=
    ExecWithin.rename highBank.injective (by rw [hZ]; exact hv)
  refine ⟨v.extend highBank z, (hu'.seq hv').mono (by omega), ?_, ?_⟩
  · intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · have hh : live + position p (Fin.castAdd r j) = lo + j.val := by
        simp only [position, Fin.addCases_left, lo, lowAddress, Nat.add_assoc]
      rw [hh]
      change v.mem (lo + j.val) = _
      rw [hvMem _ (.inl (by have := j.isLt; omega))]
      calc
        _ = fromTemplate lower j.val := huVal _ j.isLt
        _ = _ := by
          change wire L.inputs L.frontier (fun a => mem (L.feed + a))
            (mem (src + 3 * j.val)) = _
          exact congrArg (wire L.inputs L.frontier (fun a => mem (L.feed + a)))
            (hraw (Fin.castAdd r j))
    · have hh : live + position p (Fin.natAdd r j) = hi + j.val := by
        simp only [position, Fin.addCases_right, hi, highAddress, Nat.add_assoc]
      rw [hh]
      change v.mem (hi + j.val) = _
      calc
        _ = fromTemplate upper' j.val := hvVal _ j.isLt
        _ = _ := by
          change wire L.inputs L.frontier (fun a => u.mem (L.feed + a))
            (u.mem (src + 3 * r + 3 * j.val)) = _
          rw [funext hFeed, hSource j.val j.isLt]
          exact congrArg (wire L.inputs L.frontier (fun a => mem (L.feed + a)))
            (hraw (Fin.natAdd r j))
  · intro a ha
    have untouched (base : ℕ) (hleft : ∀ j : Fin r, a ≠ base + j.val) :
        a < base ∨ base + r ≤ a := by
      by_contra! h
      let j : Fin r := ⟨a - base, by omega⟩
      exact hleft j (by dsimp only [j]; omega)
    have hl := untouched lo (fun j => by
      simpa only [position, Fin.addCases_left, lo, lowAddress, Nat.add_assoc] using
        ha (Fin.castAdd r j))
    have hh := untouched hi (fun j => by
      simpa only [position, Fin.addCases_right, hi, highAddress, Nat.add_assoc] using
        ha (Fin.natAdd r j))
    exact (hvMem a hh).trans (huMem a hl)

end Cslib.WordRAM.RegisterTrace.Compiler.PairSweep.DescriptorRelocation.LiveWires
