/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.ButterflyComparatorPlan
import CslibFrontier.Computability.WordRAM.RegisterCopy
import CslibFrontier.Computability.WordRAM.RegisterFrame
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Tactic.FinCases

/-!
# A native scan of the physical Batcher comparator rectangle

The program visits every layer and low row offset. Each iteration derives
the occupied-port addresses, resets its read-only comparator and emits
one accumulated verdict. Arbitrary memory outside the four physical ports
survives the whole pass.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 14][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.ComparatorLoop

open Layers Clock BitonicSort

private abbrev plan : Fin 48 → Fin 81 := Fin.castAdd 33
private abbrev checks : Fin 33 → Fin 81 := Fin.natAdd 48
private abbrev localVerdict : Fin 33 := Fin.natAdd 23 BucketCopies.verdict

/-- The native accumulated verdict. -/
abbrev verdict : Fin 81 := 18

private def argumentSources : Fin 33 → Fin 48 :=
  let p := ComparatorPlan.firstKey
  let q := ComparatorPlan.secondKey
  let k := ComparatorPlan.keyWidth
  let c := ComparatorPlan.chronWidth
  let s := ComparatorPlan.suffixWidth
  let z := ComparatorPlan.zero
  let u := ComparatorPlan.one
  ![p, q, k, u, z, z, z, z, ComparatorPlan.active, ComparatorPlan.ascending,
    ComparatorPlan.ownSuffix, ComparatorPlan.peerSuffix, z,
    z, s, s, ComparatorPlan.destSuffix, z, u, u, z, z, z,
    z, c, c, ComparatorPlan.destination, ComparatorPlan.own, u, u, z, z, z]

private def install : Code .exact 81 :=
  copyBank (plan ∘ argumentSources) checks (plan ComparatorPlan.one)

private def test : Code .exact 33 :=
  BucketLaunch.both BucketCompare.Check.code BucketCopies.code
    BucketCompare.Check.verdict BucketCopies.verdict

private def advance : Code .exact 81 :=
  .seq (.op (.exactBin .mul verdict verdict (checks localVerdict)))
    (.op (.exactBin .add (plan ComparatorPlan.cursor) (plan ComparatorPlan.cursor)
      (plan ComparatorPlan.one)))

private def body : Code .exact 81 :=
  .seq (ComparatorPlan.code.rename plan) <|
    .seq install (.seq (test.rename checks) advance)

/-- A single fixed read-only program for every comparator row in the bucket. -/
def code : Code .exact 81 :=
  .loop (.lt (plan ComparatorPlan.cursor) (plan ComparatorPlan.limit)) body

/-- The loop starts with an accepting empty prefix, from arbitrary underlying memory. -/
@[expose] def initial {h : ℕ} (v : Position h) (low r k w base : ℕ) (mem : ℕ → ℕ) : Data 81 :=
  BucketLaunch.pair (ComparatorPlan.initial v low r k w base 0 true mem)
    (⟨fun _ => 0, mem⟩ : Data 33)

/-- One predicate for the actual source and destination rows of the physical update. -/
def ChecksAt {h low r k w : ℕ} (v : Position h)
    (out inc : Bool → Clock.Port h low r k w → Bool)
    (t : Fin ((h + low) * (h + low))) (o : Offset low) : Prop :=
  let p := physicalSchedule h low r k w
  let exit := Butterfly.selected (Neighbors.mask p) v.1 out
  let enter := Butterfly.selected (Neighbors.mask p) ((finRotate _).symm v.1) inc
  (fun b => exit (.inl (t.succ, o, b))) =
    p.update t v.2 o (fun b => exit (.inl (t.castSucc, o, b)))
      (fun b => enter (.inl (t.castSucc, p.offset t o, b)))

open Classical in
private noncomputable def suffixInput {h low r k w : ℕ} (v : Position h) (base : ℕ)
    (t : Fin ((h + low) * (h + low))) (o : Offset low) (mem : ℕ → ℕ) : Data 23 :=
  let p := physicalSchedule h low r k w
  let C := tickWidth r k w
  let W := C + memoryWidth h low w
  let P := RelayScan.physical v.1 low W base
  let a := BucketCompare.wordBase p v.1 P.outBase t.castSucc o + C
  let b := BucketCompare.wordBase p ((finRotate _).symm v.1) P.incBase t.castSucc (p.offset t o) + C
  let c := BucketCompare.wordBase p v.1 P.outBase t.succ o + C
  let d := h + low
  let s := t.val / d
  let j := t.val % d
  let time := (Batcher.row v.2 o).val
  let high := time.testBit (s - j)
  let run := decide (j ≤ s ∧ s < d)
  let up := dirFn d true (s + 1) (BitonicSort.low (s - j) time)
  let cmp := BucketCompare.Update.initial (if high then a else b) (if high then b else a)
    (w + 1 + d) a b run up mem
  BucketCompare.Check.initial cmp c (memoryWidth h low w)

private noncomputable def stationaryInput {h low r k w : ℕ} (v : Position h) (base : ℕ)
    (t : Fin ((h + low) * (h + low))) (o : Offset low) (mem : ℕ → ℕ) : Data 10 :=
  let p := physicalSchedule h low r k w
  let C := tickWidth r k w
  let P := RelayScan.physical v.1 low (C + memoryWidth h low w) base
  BucketCopies.initial C C (BucketCompare.wordBase p v.1 P.outBase t.succ o)
    (BucketCompare.wordBase p v.1 P.outBase t.castSucc o) mem

private theorem argument_values {h low r k w base : ℕ} {v : Position h}
    {t : Fin ((h + low) * (h + low))} {o : Offset low} {x : Data 48}
    (R : ComparatorPlan.Ready v low r k w base x) (A : ComparatorPlan.Args v low r k w base t o x)
    (j : Fin 33) :
    x.regs (argumentSources j) =
      (BucketLaunch.pair (suffixInput (r := r) (k := k) (w := w) v base t o x.mem)
        (stationaryInput (r := r) (k := k) (w := w) v base t o x.mem)).regs j := by
  have hz : x.regs ComparatorPlan.zero = 0 := R _ (by decide) (by decide)
  have hu : x.regs ComparatorPlan.one = 1 := R _ (by decide) (by decide)
  have hk : x.regs ComparatorPlan.keyWidth = w + 1 + (h + low) := R _ (by decide) (by decide)
  have hs : x.regs ComparatorPlan.suffixWidth = memoryWidth h low w := R _ (by decide) (by decide)
  have hc : x.regs ComparatorPlan.chronWidth = tickWidth r k w := R _ (by decide) (by decide)
  have ha := A.own
  have hb := A.peer
  have hD := A.destination
  have haS := A.ownSuffix.trans (congrArg (· + tickWidth r k w) ha)
  have hbS := A.peerSuffix.trans (congrArg (· + tickWidth r k w) hb)
  have hDS := A.destSuffix.trans (congrArg (· + tickWidth r k w) hD)
  fin_cases j
  all_goals first
    | exact hz
    | exact hu
    | exact hk
    | exact hs
    | exact hc
    | exact ha
    | exact hD
    | exact haS
    | exact hbS
    | exact hDS
    | exact A.live
    | exact A.direction
    | exact A.firstKey.trans (by
        rw [haS, hbS]
        by_cases hh : (Batcher.row v.2 o).val.testBit
            (t.val / (h + low) - t.val % (h + low)) = true <;>
          simp only [hh, ↓reduceIte, BucketLaunch.pair, suffixInput, BucketCompare.Check.initial,
            BucketCompare.Update.initial, BucketCompare.initial] <;> rfl)
    | exact A.secondKey.trans (by
        rw [haS, hbS]
        by_cases hh : (Batcher.row v.2 o).val.testBit
            (t.val / (h + low) - t.val % (h + low)) = true <;>
          simp only [hh, ↓reduceIte, BucketLaunch.pair, suffixInput, BucketCompare.Check.initial,
            BucketCompare.Update.initial, BucketCompare.initial] <;> rfl)

private theorem planInj : plan.Injective := Fin.castAdd_injective _ _
private theorem checkInj : checks.Injective := Fin.natAdd_injective _ _

private theorem separate (i : Fin 48) (j : Fin 33) : plan i ≠ checks j := by
  intro e
  have e' := congrArg Fin.val e
  change i.val = 48 + j.val at e'
  have := i.isLt
  omega

private theorem install_exec {h low r k w base m : ℕ} {v : Position h}
    (t : Fin ((h + low) * (h + low))) (o : Offset low) (x : Data 81)
    (R : ComparatorPlan.Ready v low r k w base (x.comap plan))
    (A : ComparatorPlan.Args v low r k w base t o (x.comap plan)) :
    ∃ y, ExecWithin m install x y 34 ∧ y.mem = x.mem ∧ y.comap plan = x.comap plan ∧
      y.comap checks =
        BucketLaunch.pair (suffixInput (r := r) (k := k) (w := w) v base t o x.mem)
          (stationaryInput (r := r) (k := k) (w := w) v base t o x.mem) := by
  obtain ⟨y, run, frame, vals, keep⟩ := copyBank_exec (B := .exact) (plan ∘ argumentSources)
    checks (plan ComparatorPlan.one) checkInj (fun i j => separate (argumentSources i) j) m x
  refine ⟨y, run, frame, ?_, ?_⟩
  · apply Data.ext
    · funext i
      exact keep (plan i) (fun j => (separate i j).symm)
    · exact frame
  · apply Data.ext
    · funext j
      exact (vals j).trans (argument_values R A j)
    · exact frame

private theorem test_exec {h low r k w base m : ℕ} (v : Position h)
    (t : Fin ((h + low) * (h + low))) (o : Offset low) (mem : ℕ → ℕ)
    (B : ComparatorPlan.Bounds h low r k w base m)
    (out inc : Bool → Clock.Port h low r k w → Bool) :
    let W := tickWidth r k w + memoryWidth h low w
    let P := RelayScan.physical v.1 low W base
    (∀ b s, mem (P.outBase b + SlotDirection.ordinal s) = (out b s).toNat) →
    (∀ b s, mem (P.incBase b + SlotDirection.ordinal s) = (inc b s).toNat) →
    ∃ y, ExecWithin m test
        (BucketLaunch.pair (suffixInput (r := r) (k := k) (w := w) v base t o mem)
          (stationaryInput (r := r) (k := k) (w := w) v base t o mem)) y
        (14 * (w + 1 + (h + low)) + 11 * W + 14) ∧ y.mem = mem ∧
      y.regs localVerdict ≤ 1 ∧ (y.regs localVerdict = 1 ↔ ChecksAt v out inc t o) := by
  intro W P ho hi
  have hRoom : Fits m (base + 4 * P.slots) := B.memory.of_le (Nat.le_add_right ..)
  have hOne := B.time.of_le (Nat.two_pow_pos (h + low))
  obtain ⟨a, ha, ham, haBit, haVerdict⟩ :=
    BucketCompare.Check.physical_exec (base := base) v t o mem out inc hRoom ho hi
  obtain ⟨b, hb, hbm, hbBit, hbVerdict⟩ :=
    BucketCompare.stationary_exec (base := base) v t o mem out hRoom ho
  obtain ⟨y, run, hm, hbit, hv⟩ := BucketLaunch.both_exec
    BucketCompare.Check.verdict BucketCopies.verdict hOne ha hb rfl ham hbm haBit hbBit
  have ht : ExecWithin m test
      (BucketLaunch.pair (suffixInput (r := r) (k := k) (w := w) v base t o mem)
        (stationaryInput (r := r) (k := k) (w := w) v base t o mem)) y
      ((14 * (w + 1 + (h + low)) + 11 * memoryWidth h low w + 11) +
        (11 * tickWidth r k w + 2) + 1) := run
  have hW : W = tickWidth r k w + memoryWidth h low w := rfl
  refine ⟨y, ht.mono (by rw [hW]; omega), hm, hbit, ?_⟩
  refine hv.trans ((and_congr haVerdict hbVerdict).trans (and_comm.trans ?_))
  exact (BucketCompare.update_iff v.2 t o _ _ _).symm

private theorem advance_exec {m n r s : ℕ} (x : Data 81)
    (ht : x.regs (plan ComparatorPlan.cursor) = n)
    (ho : x.regs (plan ComparatorPlan.one) = 1)
    (hv : x.regs verdict = r) (hs : x.regs (checks localVerdict) = s)
    (hr : r ≤ 1) (hb : s ≤ 1) (hOne : Fits m 1) (hf : Fits m (n + 1)) :
    ∃ y, ExecWithin m advance x y 2 ∧ y.mem = x.mem ∧
      y.regs (plan ComparatorPlan.cursor) = n + 1 ∧
      y.regs verdict = r * s := by
  have hfit : Fits m (r * s) := hOne.of_le (Nat.mul_le_mul hr hb)
  wram_exec [advance, ht, ho, hv, hs, hfit, hf]
  wram_simp

/-- A layer-major index ranges over all comparator layers and all bucket offsets. -/
abbrev Count (h low : ℕ) := (h + low) * (h + low) * 2 ^ low

private def layerAt {h low : ℕ} (i : Fin (Count h low)) :
    Fin ((h + low) * (h + low)) :=
  ⟨i.val / 2 ^ low, (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos low)).mpr i.isLt⟩

private def offsetAt {h low : ℕ} (i : Fin (Count h low)) : Offset low :=
  ⟨i.val % 2 ^ low, Nat.mod_lt _ (Nat.two_pow_pos _)⟩

private theorem step {h low r k w base m : ℕ} (v : Position h)
    (B : ComparatorPlan.Bounds h low r k w base m) (mem : ℕ → ℕ)
    (out inc : Bool → Clock.Port h low r k w → Bool) (x : Data 81)
    (H : ComparatorPlan.Ready v low r k w base (x.comap plan)) (hm : x.mem = mem)
    (hv : x.regs verdict ≤ 1) (i : Fin (Count h low))
    (hx : x.regs (plan ComparatorPlan.cursor) = i.val)
    (ho : let W := tickWidth r k w + memoryWidth h low w
      let P := RelayScan.physical v.1 low W base
      ∀ b s, mem (P.outBase b + SlotDirection.ordinal s) = (out b s).toNat)
    (hi : let W := tickWidth r k w + memoryWidth h low w
      let P := RelayScan.physical v.1 low W base
      ∀ b s, mem (P.incBase b + SlotDirection.ordinal s) = (inc b s).toNat) :
    ∃ y, ExecWithin m body x y (14 * (w + 1 + (h + low)) +
        11 * (tickWidth r k w + memoryWidth h low w) + 124) ∧
      y.mem = mem ∧ ComparatorPlan.Ready v low r k w base (y.comap plan) ∧
      y.regs (plan ComparatorPlan.cursor) = i.val + 1 ∧ y.regs verdict ≤ 1 ∧
      (y.regs verdict = 1 ↔ x.regs verdict = 1 ∧ ChecksAt v out inc (layerAt i) (offsetAt i)) := by
  let t := layerAt i
  let o := offsetAt i
  obtain ⟨a, ha, ham, haIndex, haVerdict, haReady, haArgs⟩ :=
    ComparatorPlan.exec (x.comap plan) H B t o
      (show x.regs (plan ComparatorPlan.cursor) / 2 ^ low = t.val from congrArg (· / 2 ^ low) hx)
      (show x.regs (plan ComparatorPlan.cursor) % 2 ^ low = o.val from congrArg (· % 2 ^ low) hx)
  let A := a.extend plan x
  have aView : A.comap plan = a := Data.comap_extend planInj a x
  have ramA : ExecWithin m (ComparatorPlan.code.rename plan) x A 74 := ha.rename planInj
  have hmA : A.mem = mem := ham.trans hm
  obtain ⟨b, hb, hbm, bPlan, bCheck⟩ := install_exec (m := m) t o A
    (aView.symm ▸ haReady) (aView.symm ▸ haArgs)
  have ba : b.comap plan = a := bPlan.trans aView
  have bc := bCheck
  rw [hmA] at bc
  obtain ⟨c, hc, hcm, hcb, hcVerdict⟩ := test_exec v t o mem B out inc ho hi
  let C := c.extend checks b
  have ramC : ExecWithin m (test.rename checks) b C
      (14 * (w + 1 + (h + low)) + 11 * (tickWidth r k w + memoryWidth h low w) + 14) :=
    (bc.symm ▸ hc).rename checkInj
  have cPlan : C.comap plan = a := by
    apply Data.ext
    · funext j
      rw [Data.comap_regs, Data.extend_regs_of_forall_ne c b _ (fun q => (separate j q).symm)]
      exact congrArg (fun d : Data 48 => d.regs j) ba
    · exact hcm.trans (hmA.symm.trans (congrArg Data.mem aView))
  have old : C.regs verdict = x.regs verdict :=
    (congrArg (fun d : Data 48 => d.regs ComparatorPlan.verdict) cPlan).trans haVerdict
  have ct : C.regs (checks localVerdict) = c.regs localVerdict :=
    congrArg (fun d : Data 33 => d.regs localVerdict) (Data.comap_extend checkInj c b)
  have cn : C.regs (plan ComparatorPlan.cursor) = i.val :=
    (congrArg (fun d : Data 48 => d.regs ComparatorPlan.cursor) cPlan).trans
      (haIndex.trans hx)
  have cOne : C.regs (plan ComparatorPlan.one) = 1 :=
    (congrArg (fun d : Data 48 => d.regs ComparatorPlan.one) cPlan).trans
      (haReady _ (by decide) (by decide))
  obtain ⟨y, hy, hym, hIndex, hyv⟩ := advance_exec C cn cOne old ct hv hcb
    (B.time.of_le (Nat.two_pow_pos _)) (B.rows.of_le i.isLt)
  have hReady : ComparatorPlan.Ready v low r k w base (y.comap plan) := by
    intro j h₁ h₂
    have preserve : advance.Preserves (plan j) :=
      (by decide : ∀ j : Fin 48, 1 ≤ j.val → j.val ≤ 17 → advance.Preserves (plan j)) j h₁ h₂
    exact (hy.regs_eq preserve).trans
      ((congrArg (fun d : Data 48 => d.regs j) cPlan).trans (haReady j h₁ h₂))
  have run := ramA.seq (hb.seq (ramC.seq hy))
  refine ⟨y, run.mono (by omega), hym.trans hcm, hReady, hIndex, ?_, ?_⟩
  · rw [hyv]
    exact Nat.mul_le_mul hv hcb
  · rw [hyv, ← hcVerdict]
    have ha : x.regs verdict = 0 ∨ x.regs verdict = 1 := by omega
    have hb : c.regs localVerdict = 0 ∨ c.regs localVerdict = 1 := by omega
    rcases ha with ha | ha <;> rcases hb with hb | hb <;> simp [ha, hb]

private def Prefix {h low r k w : ℕ} (v : Position h)
    (out inc : Bool → Clock.Port h low r k w → Bool) (n : ℕ) : Prop :=
  ∀ i : Fin (Count h low), i.val < n → ChecksAt v out inc (layerAt i) (offsetAt i)

private theorem prefix_succ {h low r k w : ℕ} (v : Position h)
    (out inc : Bool → Clock.Port h low r k w → Bool) (i : Fin (Count h low)) :
    Prefix v out inc (i.val + 1) ↔
      Prefix v out inc i.val ∧ ChecksAt v out inc (layerAt i) (offsetAt i) := by
  constructor
  · exact fun h => ⟨fun j hj => h j (by omega), h i (by omega)⟩
  · intro ⟨h, tail⟩ j hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with lt | eq
    · exact h j lt
    · exact Fin.ext eq ▸ tail

/-- The fixed rectangular comparator loop checks every physical update with one verdict.
The bound includes all scalar address generation, register copies and comparator execution. -/
theorem exec {h low r k w m base : ℕ} (v : Position h)
    (B : ComparatorPlan.Bounds h low r k w base m) (mem : ℕ → ℕ)
    (out inc : Bool → Clock.Port h low r k w → Bool) :
    let W := tickWidth r k w + memoryWidth h low w
    let P := RelayScan.physical v.1 low W base
    (∀ b s, mem (P.outBase b + SlotDirection.ordinal s) = (out b s).toNat) →
    (∀ b s, mem (P.incBase b + SlotDirection.ordinal s) = (inc b s).toNat) →
    ∃ y, ExecWithin m code (initial v low r k w base mem) y
        (Count h low * (14 * (w + 1 + (h + low)) + 11 * W + 126) + 2) ∧
      y.mem = mem ∧ y.regs verdict ≤ 1 ∧
      (y.regs verdict = 1 ↔ ∀ t o, ChecksAt v out inc t o) := by
  intro W P ho hi
  let x := initial v low r k w base mem
  let I (i : ℕ) (z : Data 81) := ComparatorPlan.Ready v low r k w base (z.comap plan) ∧
    z.mem = mem ∧ z.regs verdict ≤ 1 ∧ (z.regs verdict = 1 ↔ Prefix v out inc i)
  obtain ⟨y, run, ⟨_, hm, hb, hv⟩, _⟩ := ExecWithin.loop_count
    (N := Count h low) (T := 14 * (w + 1 + (h + low)) + 11 * W + 124)
    (index := plan ComparatorPlan.cursor) (limit := plan ComparatorPlan.limit) (body := body)
    (x := x) I
    (fun _ h => h.1 _ (by decide) (by decide)) (by
      intro z hinv hz
      obtain ⟨hzr, hzm, hzb, hzv⟩ := hinv
      let i : Fin (Count h low) := ⟨z.regs (plan ComparatorPlan.cursor), hz⟩
      obtain ⟨a, ha, ham, har, hai, hab, hav⟩ := step v B mem out inc z hzr hzm hzb i rfl ho hi
      exact ⟨a, ha, ⟨har, ham, hab, hav.trans ((and_congr hzv Iff.rfl).trans
        (prefix_succ v out inc i).symm)⟩, hai⟩)
    (by change 0 ≤ _; omega) ⟨by
      intro j _ _
      simp only [x, initial, BucketLaunch.pair, Data.comap_regs, Data.comap_mem, Fin.addCases_left]
      rfl,
      rfl, by change 1 ≤ 1; omega, by
      change 1 = 1 ↔ Prefix v out inc 0
      simp [Prefix]⟩
  refine ⟨y, ?_, hm, hb, hv.trans ?_⟩
  · change ExecWithin m _ _ y ((Count h low - 0) *
      (14 * (w + 1 + (h + low)) + 11 * W + 124 + 2) + 2) at run
    simpa only [code, Nat.sub_zero, Nat.add_assoc] using run
  · constructor
    · intro all t o
      let pair := @finProdFinEquiv ((h + low) * (h + low)) (2 ^ low)
      have read (i : Fin (Count h low)) :
          ChecksAt v out inc (pair.symm i).1 (pair.symm i).2 := all i i.isLt
      simpa only [Equiv.symm_apply_apply] using read (pair (t, o))
    · exact fun all i _ => all (layerAt i) (offsetAt i)

/-- The scalar rectangle checks are precisely the ordinary-layer conjunct of the
physical bucket, evaluated on the selected sides of the actual port packet. -/
theorem checksAt_iff_layers {h low r k w : ℕ} (v : Position h)
    (out inc : Bool → Clock.Port h low r k w → Bool) :
    let p := physicalSchedule h low r k w
    let exit := Butterfly.selected (Neighbors.mask p) v.1 out
    let enter := Butterfly.selected (Neighbors.mask p) ((finRotate _).symm v.1) inc
    (∀ t o, ChecksAt v out inc t o) ↔
      Layers.Checks p (fun _ => FreeInput.input exit) v.2 (exit ∘ Sum.inl) (enter ∘ Sum.inl) := by
  intro p exit enter
  constructor
  · intro h
    exact ⟨fun _ _ => rfl, fun t o b => congrFun (h t o) b⟩
  · intro h t o
    funext b
    exact h.2 t o b

end Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.ComparatorLoop
