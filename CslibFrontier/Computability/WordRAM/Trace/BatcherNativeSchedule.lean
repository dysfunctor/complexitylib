/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.BatcherSchedule
import CslibFrontier.Computability.WordRAM.Trace.BatcherLayerEmitter
import all CslibFrontier.Computability.WordRAM.Trace.BatcherDescriptor
import all CslibFrontier.Computability.WordRAM.Trace.BatcherSchedule

/-!
# Stack-free native lookup in the Batcher comparison schedule
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.PairSweep.DescriptorRelocation.BatcherSchedule

open Circuits.Boolean
open BitonicSort (mergeTraceSize sortTraceSize)

private abbrev records : Fin 13 := 0
private abbrev mergeCount : Fin 13 := 1
private abbrev sortCount : Fin 13 := 2

/-- Register returning the first record of the selected layer. -/
abbrev layerBase : Fin 13 := 3

/-- Register returning the layer's direction as either zero or one. -/
abbrev direction : Fin 13 := 4

/-- Register returning the comparator's ordinal within the selected layer. -/
abbrev ordinal : Fin 13 := 5

private abbrev running : Fin 13 := 6
private abbrev zero : Fin 13 := 7
private abbrev one : Fin 13 := 8
private abbrev two : Fin 13 := 9

/-- Register returning the number of pairs in the selected layer. -/
abbrev layerPairs : Fin 13 := 10

private abbrev mergeChild : Fin 13 := 11
private abbrev sortChild : Fin 13 := 12

private def mergeSizes : Code .exact 13 :=
  .seq (.op (.exactBin .sub mergeChild mergeCount layerPairs))
    (.op (.exactBin .div mergeChild mergeChild two))

private def sortSizes : Code .exact 13 :=
  .seq (.op (.exactBin .div layerPairs records two)) <|
  .seq mergeSizes <|
  .seq (.op (.exactBin .sub sortChild sortCount mergeCount))
    (.op (.exactBin .div sortChild sortChild two))

private def takeSortChild : Code .exact 13 :=
  .seq (.op (.copy records layerPairs)) <|
  .seq (.op (.copy mergeCount mergeChild)) (.op (.copy sortCount sortChild))

private def routeSort : Code .exact 13 :=
  .branch (.lt ordinal sortChild)
    (.seq (.op (.copy direction one)) takeSortChild)
    (.seq (.op (.exactBin .sub ordinal ordinal sortChild))
      (.branch (.lt ordinal sortChild)
        (.seq (.op (.exactBin .add layerBase layerBase layerPairs))
          (.seq (.op (.copy direction zero)) takeSortChild))
        (.seq (.op (.exactBin .sub ordinal ordinal sortChild)) (.op (.copy running zero)))))

private def sortStep : Code .exact 13 := .seq sortSizes routeSort

private def sortWalk : Code .exact 13 := .loop (.lt zero running) sortStep

private def takeMergeChild : Code .exact 13 :=
  .seq (.op (.copy records layerPairs)) (.op (.copy mergeCount mergeChild))

private def routeMerge : Code .exact 13 :=
  .branch (.lt ordinal layerPairs) (.op (.copy running zero))
    (.seq (.op (.exactBin .sub ordinal ordinal layerPairs)) <|
      .seq mergeSizes <|
      .seq (.branch (.lt ordinal mergeChild) (.op (.copy direction direction))
        (.seq (.op (.exactBin .add layerBase layerBase layerPairs))
          (.op (.exactBin .sub ordinal ordinal mergeChild)))) takeMergeChild)

private def mergeStep : Code .exact 13 :=
  .seq (.op (.exactBin .div layerPairs records two)) routeMerge

private def mergeWalk : Code .exact 13 := .loop (.lt zero running) mergeStep

/-- Locate a comparator in recursive serialized order without an auxiliary stack or tape. -/
def lookupCode : Code .exact 13 :=
  .seq sortWalk (.seq (.op (.copy running one)) mergeWalk)

private def fields (d sc b : ℕ) (up : Bool) (i active : ℕ) : Fin 10 → ℕ :=
  Function.update
    (Function.update ![BitonicSort.arity d, mergeTraceSize d, sc, b, up.toNat, 0, 0, 0, 1, 2] 5 i)
    6 active

/-- Initialize lookup with the public sort and merge lengths and the requested rank. -/
def lookupInitial (d base : ℕ) (up : Bool) (i : ℕ) (mem : ℕ → ℕ) : Data 13 :=
  ⟨Fin.append (fields d (sortTraceSize d) base up i 1) (fun _ : Fin 3 => 0), mem⟩

private def At (d sc b : ℕ) (up : Bool) (i active : ℕ) (x : Data 13) : Prop :=
  x.regs ∘ Fin.castAddEmb 3 = fields d sc b up i active

private theorem reg {d sc b : ℕ} {up : Bool} {i active : ℕ} {x : Data 13}
    (h : At d sc b up i active x) (j : Fin 10) :
    x.regs (Fin.castAddEmb 3 j) = fields d sc b up i active j := congrFun h j

private theorem half_eq (d : ℕ) :
    BitonicSort.arity (d + 1) / 2 = BitonicSort.arity d := by
  rw [BitonicSort.arity]
  omega

private theorem mergeChild_eq (d : ℕ) :
    mergeTraceSize (d + 1) - BitonicSort.arity d = mergeTraceSize d + mergeTraceSize d := by
  rw [mergeTraceSize]
  omega

private theorem sortChild_eq (d : ℕ) :
    sortTraceSize (d + 1) - mergeTraceSize (d + 1) = sortTraceSize d + sortTraceSize d := by
  rw [sortTraceSize]
  omega

private theorem normalized_fin {x : Data 13} {d sc b i active : ℕ} {up : Bool}
    (h : At d sc b up i active x) :
    x.regs records = BitonicSort.arity d ∧
      x.regs mergeCount = mergeTraceSize d ∧ x.regs sortCount = sc ∧
      x.regs layerBase = b ∧ x.regs direction = up.toNat ∧ x.regs ordinal = i ∧
      x.regs running = active ∧ x.regs zero = 0 ∧ x.regs one = 1 ∧ x.regs two = 2 :=
  ⟨reg h 0, reg h 1, reg h 2, reg h 3, reg h 4, reg h 5, reg h 6, reg h 7, reg h 8, reg h 9⟩

private theorem update_running {x : Data 13} {d sc b i before after : ℕ} {up : Bool}
    (h : At d sc b up i before x) : At d sc b up i after (x.set running after) := by
  funext j
  by_cases h' : j = 6
  · subst j
    change (x.set running after).regs running = after
    simp only [Data.set_regs, Function.update_self]
  · have hn : (Fin.castAddEmb 3 : Fin 10 ↪ Fin 13) j ≠ running :=
      fun e => h' ((Fin.castAddEmb 3).injective e)
    change (x.set running after).regs (Fin.castAddEmb 3 j) = fields d sc b up i after j
    rw [Data.set_regs, Function.update_of_ne hn, reg h j]
    simp only [fields, Function.update_of_ne h']

private theorem update_ordinal {x : Data 13} {d sc b before after active : ℕ} {up : Bool}
    (h : At d sc b up before active x) : At d sc b up after active (x.set ordinal after) := by
  funext j
  by_cases h' : j = 5
  · subst j
    change (x.set ordinal after).regs ordinal = after
    simp only [Data.set_regs, Function.update_self]
  · have hn : (Fin.castAddEmb 3 : Fin 10 ↪ Fin 13) j ≠ ordinal :=
      fun e => h' ((Fin.castAddEmb 3).injective e)
    change (x.set ordinal after).regs (Fin.castAddEmb 3 j) = fields d sc b up after active j
    rw [Data.set_regs, Function.update_of_ne hn, reg h j]
    by_cases h₆ : j = 6
    · subst j
      rfl
    · simp only [fields, Function.update_of_ne h', Function.update_of_ne h₆]

private theorem set_scratch {x : Data 13} {d sc b i active v : ℕ} {up : Bool}
    (h : At d sc b up i active x) (z : Fin 13) (hz : 10 ≤ z.val) :
    At d sc b up i active (x.set z v) := by
  funext j
  have hn : (Fin.castAddEmb 3 : Fin 10 ↪ Fin 13) j ≠ z := by
    intro e
    have he := congrArg Fin.val e
    change j.val = z.val at he
    omega
  change (x.set z v).regs (Fin.castAddEmb 3 j) = _
  rw [Data.set_regs, Function.update_of_ne hn, reg h j]

private theorem merge_le_sort (d : ℕ) : mergeTraceSize d ≤ sortTraceSize d := by
  cases d <;> simp [sortTraceSize, mergeTraceSize]

private theorem merge_down (d : ℕ) : mergeTraceSize d ≤ mergeTraceSize (d + 1) := by
  simp only [mergeTraceSize]
  omega

private theorem sort_down (d : ℕ) : sortTraceSize d ≤ sortTraceSize (d + 1) := by
  simp only [sortTraceSize]
  omega

private def sized (d : ℕ) (x : Data 13) : Data 13 :=
  ((x.set layerPairs (BitonicSort.arity d)).set mergeChild (mergeTraceSize d)).set
    sortChild (sortTraceSize d)

private theorem sortSizes_exec (w d b i : ℕ) (up : Bool) (x : Data 13)
    (h : At (d + 1) (sortTraceSize (d + 1)) b up i 1 x)
    (hm : Fits w (mergeTraceSize (d + 1))) (hs : Fits w (sortTraceSize (d + 1)))
    (hn : Fits w (b + BitonicSort.arity (d + 1))) :
    Exec w sortSizes x (sized d x) 5 := by
  obtain ⟨hr, hm', hs', _, _, _, _, _, _, htwo⟩ := normalized_fin h
  have hhalf : Fits w (BitonicSort.arity (d + 1) / 2) := hn.of_le (by
    exact (Nat.div_le_self ..).trans (Nat.le_add_left ..))
  have hmb : BitonicSort.arity d ≤ mergeTraceSize (d + 1) := by simp [mergeTraceSize]
  have hms : Fits w (mergeTraceSize (d + 1) - BitonicSort.arity d) :=
    hm.of_le (Nat.sub_le ..)
  have hmdiv : Fits w ((mergeTraceSize (d + 1) - BitonicSort.arity d) / 2) :=
    hms.of_le (Nat.div_le_self ..)
  have hpos : 0 < (2 : ℕ) := by decide
  have hss : Fits w (sortTraceSize (d + 1) - mergeTraceSize (d + 1)) :=
    hs.of_le (Nat.sub_le ..)
  have hsdiv : Fits w ((sortTraceSize (d + 1) - mergeTraceSize (d + 1)) / 2) :=
    hss.of_le (Nat.div_le_self ..)
  have hle := merge_le_sort (d + 1)
  refine WP.Exact.exec ?_
  wram_exec [sortSizes, mergeSizes, hr, hm', hs', htwo, hpos, hhalf, half_eq d, hmb, hms,
    hmdiv, hle, hss, hsdiv]
  have hmc : (mergeTraceSize (d + 1) - 2 ^ d) / 2 = mergeTraceSize d := by
    rw [← BitonicSort.arity_eq_two_pow, mergeChild_eq]
    omega
  have hsc : (sortTraceSize d + sortTraceSize d) / 2 = sortTraceSize d := by omega
  simp [sized, Data.set, Function.update_idem, sortChild_eq, hmc, hsc]

private def descendSort (d b i : ℕ) (up : Bool) (x : Data 13) : Data 13 :=
  (((((x.set records (BitonicSort.arity d)).set mergeCount (mergeTraceSize d)).set
    sortCount (sortTraceSize d)).set layerBase b).set direction up.toNat).set ordinal i

private theorem descendSort_at {d b i j base : ℕ} {up prev : Bool} {x : Data 13}
    (h : At (d + 1) (sortTraceSize (d + 1)) base prev j 1 x) :
    At d (sortTraceSize d) b up i 1 (descendSort d b i up (sized d x)) := by
  funext a
  have ha := reg h a
  change (descendSort d b i up (sized d x)).regs (Fin.castAddEmb 3 a) =
    fields d (sortTraceSize d) b up i 1 a
  fin_cases a <;> first
    | solve
        | simp [descendSort, sized, Data.set_regs, Function.update, Fin.ext_iff,
            Fin.castAddEmb, fields, records, mergeCount, sortCount, layerBase, direction,
            ordinal, layerPairs, mergeChild, sortChild]
    | simpa [descendSort, sized, Data.set_regs, Function.update, Fin.ext_iff,
        Fin.castAddEmb, fields, records, mergeCount, sortCount, layerBase, direction,
        ordinal, layerPairs, mergeChild, sortChild] using ha

private theorem sorted_sizes_frame {d sc b i active e : ℕ} {up : Bool} {x : Data 13}
    (h : At d sc b up i active x) : At d sc b up i active (sized e x) :=
  set_scratch (set_scratch (set_scratch h layerPairs (by decide)) mergeChild (by decide))
    sortChild (by decide)

private theorem sortWalk_exec (w d b i : ℕ) (up : Bool) (x : Data 13)
    (h : At d (sortTraceSize d) b up i 1 x) (hi : i < sortTraceSize d)
    (hs : Fits w (sortTraceSize d)) (hn : Fits w (b + BitonicSort.arity d)) :
    ∃ y e base rank dir, ExecWithin w sortWalk x y (16 * d + 2) ∧
      At e (sortTraceSize e) base dir rank 0 y ∧
      e ≤ d ∧ rank < mergeTraceSize e ∧
      Fits w (mergeTraceSize e) ∧ Fits w (base + BitonicSort.arity e) ∧
      sortAt d b up i = mergeAt e base dir rank ∧ y.mem = x.mem := by
  induction d generalizing b i up x with
  | zero => exact (Nat.not_lt_zero _ hi).elim
  | succ d ih =>
    let n := BitonicSort.arity d
    let sc := sortTraceSize d
    let mc := mergeTraceSize d
    have hd : BitonicSort.arity (d + 1) = n + n := rfl
    have hs' : sortTraceSize (d + 1) = sc + sc + mergeTraceSize (d + 1) := rfl
    let u := sized d x
    have hu := sortSizes_exec w d b i up x h (hs.of_le (merge_le_sort _)) hs hn
    have huAt := sorted_sizes_frame (e := d) h
    obtain ⟨_, _, _, hb, _, hi', ha, hz, h₁, _⟩ := normalized_fin huAt
    have hC : u.regs sortChild = sc := rfl
    have hN : u.regs layerPairs = n := rfl
    have hM : u.regs mergeChild = mc := rfl
    have hg (y : Data 13) (hy : At (d + 1) (sortTraceSize (d + 1)) b up i 1 y) :
        (Cond.lt zero running).Holds y := by
      have h1' : y.regs running = 1 := reg hy 6
      have h0' : y.regs zero = 0 := reg hy 7
      simp [Cond.Holds, h1', h0']
    have hsChild : Fits w sc := hs.of_le (sort_down d)
    by_cases hL : i < sc
    · let z := descendSort d b i true u
      have he : Exec w routeSort u z 5 := by
        refine WP.Exact.exec ?_
        wram_exec [routeSort, takeSortChild, hi', hC, hN, hM, hL, h₁]
        rw [show u.regs one = 1 from h₁]
        ext a : 2
        · fin_cases a <;> simp [z, descendSort, Data.set_regs, Function.update, Fin.ext_iff,
            records, mergeCount, sortCount, layerBase, direction, ordinal, n, mc, sc,
            show u.regs layerBase = b from hb, show u.regs ordinal = i from hi']
        · rfl
      have hstep : Exec w sortStep x z 10 := hu.seq he
      have hn' : Fits w (b + BitonicSort.arity d) := hn.of_le (by omega)
      obtain ⟨y, e, base, rank, dir, hy, hAt, hed, hlt, hfit, haddr, hlook, hmem⟩ :=
        ih b i true z (descendSort_at h) hL hsChild hn'
      refine ⟨y, e, base, rank, dir, (ExecWithin.loop_iter (hg x h) hstep.within hy).mono
        (by omega), hAt, by omega, hlt, hfit, haddr, ?_, hmem⟩
      rw [sortAt, ite_eq_left hL]
      exact hlook
    · have hge : sc ≤ i := Nat.le_of_not_gt hL
      have hs₁ : Fits w (i - sc) := hs.of_le (by omega)
      by_cases hR : i - sc < sc
      · let z := descendSort d (b + n) (i - sc) false u
        have hn' : Fits w (b + n + BitonicSort.arity d) := hn.of_le (by
          change b + n + n ≤ b + BitonicSort.arity (d + 1)
          omega)
        have hf : Fits w (b + n) := hn'.of_le (Nat.le_add_right ..)
        have he : Exec w routeSort u z 9 := by
          refine WP.Exact.exec ?_
          wram_exec [routeSort, takeSortChild, hi', hb, hz, hC, hN, hM, hL, hge, hR, hs₁, hf]
          rw [show u.regs ordinal = i from hi', show u.regs layerBase = b from hb,
            show u.regs zero = 0 from hz]
          ext a : 2
          · fin_cases a <;> simp [z, descendSort, Data.set_regs, Function.update, Fin.ext_iff,
              records, mergeCount, sortCount, layerBase, direction, ordinal, n, mc, sc]
          · rfl
        have hstep : Exec w sortStep x z 14 := hu.seq he
        obtain ⟨y, e, base, rank, dir, hy, hAt, hed, hlt, hfit, haddr, hlook, hmem⟩ :=
          ih (b + n) (i - sc) false z (descendSort_at h) hR hsChild hn'
        refine ⟨y, e, base, rank, dir, (ExecWithin.loop_iter (hg x h) hstep.within hy).mono
          (by omega), hAt, by omega, hlt, hfit, haddr, ?_, hmem⟩
        rw [sortAt, ite_eq_right hL, ite_eq_left hR]
        exact hlook
      · have hge' : sc ≤ i - sc := Nat.le_of_not_gt hR
        have hs₂ : Fits w (i - sc - sc) := hs.of_le (by omega)
        let z := (u.set ordinal (i - sc - sc)).set running 0
        have he : Exec w routeSort u z 7 := by
          refine WP.Exact.exec ?_
          wram_exec [routeSort, hi', hz, hC, hL, hge, hR, hge', hs₁, hs₂]
          simp [z, Data.set, Function.update_idem, show u.regs ordinal = i from hi',
            show u.regs zero = 0 from hz]
        have hAt : At (d + 1) (sortTraceSize (d + 1)) b up (i - sc - sc) 0 z :=
          update_running (update_ordinal huAt)
        have hguard : ¬ (Cond.lt zero running).Holds z := by
          have h0 : z.regs zero = 0 := reg hAt 7
          simp [Cond.Holds, h0, z]
        have hstep : Exec w sortStep x z 12 := hu.seq he
        refine ⟨z, d + 1, b, i - sc - sc, up,
          (ExecWithin.loop_iter (hg x h) hstep.within (Exec.loop_exit hguard).within).mono
            (by omega), hAt, le_rfl, by omega, hs.of_le (merge_le_sort _), hn, ?_, rfl⟩
        rw [sortAt, ite_eq_right hL, ite_eq_right hR]

private def descendMerge (d b i : ℕ) (x : Data 13) : Data 13 :=
  (((x.set records (BitonicSort.arity d)).set mergeCount (mergeTraceSize d)).set
    layerBase b).set ordinal i

private theorem mergeWalk_exec (w d sc b i : ℕ) (up : Bool) (x : Data 13)
    (h : At d sc b up i 1 x) (hi : i < mergeTraceSize d)
    (hm : Fits w (mergeTraceSize d)) (hn : Fits w (b + BitonicSort.arity d)) :
    ∃ y c, ExecWithin w mergeWalk x y (14 * d + 2) ∧
      mergeAt d b up i = some c ∧
      y.regs layerBase = c.1.base ∧ y.regs layerPairs = c.1.pairs ∧
      y.regs direction = c.1.up.toNat ∧ y.regs ordinal = c.2 ∧ y.mem = x.mem := by
  induction d generalizing b i x with
  | zero => exact (Nat.not_lt_zero _ hi).elim
  | succ d ih =>
    let n := BitonicSort.arity d
    let mc := mergeTraceSize d
    have hd : BitonicSort.arity (d + 1) = n + n := rfl
    have hsz : mergeTraceSize (d + 1) = n + (mc + mc) := rfl
    obtain ⟨hr, hm', _, _, _, _, hrun, hzero, _, htwo⟩ := normalized_fin h
    have hguard : (Cond.lt zero running).Holds x := by simp [Cond.Holds, hzero, hrun]
    let u := x.set layerPairs n
    have hu : Exec w (.op (.exactBin .div layerPairs records two)) x u 1 := by
      have hf : Fits w (BitonicSort.arity (d + 1) / 2) := hn.of_le (by
        exact (Nat.div_le_self ..).trans (Nat.le_add_left ..))
      refine WP.Exact.exec ?_
      wram_exec [hr, htwo, hf, half_eq d, show 0 < (2 : ℕ) by decide]
      rfl
    have hU : At (d + 1) sc b up i 1 u := set_scratch h layerPairs (by decide)
    obtain ⟨_, hum, _, hub, hup, hui, _, hu0, _, hu2⟩ := normalized_fin hU
    have hN : u.regs layerPairs = n := rfl
    by_cases ht : i < n
    · let z := u.set running 0
      have hr : Exec w routeMerge u z 2 := by
        refine WP.Exact.exec ?_
        wram_exec [routeMerge, hui, hN, ht, hu0]
        rfl
      have hstop : ¬ (Cond.lt zero running).Holds z := by
        have h0 : z.regs zero = 0 := hu0
        simp [Cond.Holds, h0, z]
      have hstep : Exec w mergeStep x z 3 := hu.seq hr
      refine ⟨z, (⟨b, n, up⟩, i),
        (ExecWithin.loop_iter hguard hstep.within (Exec.loop_exit hstop).within).mono
          (by omega), ?_, hub, hN, hup, hui, rfl⟩
      rw [mergeAt, ite_eq_left ht]
    · have hge := Nat.le_of_not_gt ht
      have hmod : Fits w (i - n) := hm.of_le (by omega)
      have hpre : n ≤ mergeTraceSize (d + 1) := by omega
      have hsub : Fits w (mergeTraceSize (d + 1) - n) := hm.of_le (Nat.sub_le ..)
      have hdiv : Fits w ((mergeTraceSize (d + 1) - n) / 2) :=
        hsub.of_le (Nat.div_le_self ..)
      have hmc : (mergeTraceSize (d + 1) - n) / 2 = mc := by omega
      have hpos : 0 < (2 : ℕ) := by decide
      let v := (u.set ordinal (i - n)).set mergeChild mc
      have hprev : At (d + 1) sc b up (i - n) 1 v :=
        set_scratch (update_ordinal hU) mergeChild (by decide)
      have hbound (c : ℕ) (hc : c = b ∨ c = b + n) :
          Fits w (c + BitonicSort.arity d) := hn.of_le (by
        change c + n ≤ b + BitonicSort.arity (d + 1)
        rcases hc with hc | hc <;> omega)
      have hnext (base rank : ℕ) :
          At d sc base up rank 1 (descendMerge d base rank v) := by
        funext j
        have hj := reg hprev j
        change (descendMerge d base rank v).regs (Fin.castAddEmb 3 j) = fields d sc base up rank 1 j
        fin_cases j <;> first
          | solve
              | simp [descendMerge, Data.set_regs, Function.update, Fin.ext_iff,
                  Fin.castAddEmb, fields, records, mergeCount, layerBase, ordinal]
          | simpa [descendMerge, Data.set_regs, Function.update, Fin.ext_iff, Fin.castAddEmb,
              fields, records, mergeCount, layerBase, ordinal] using hj
      have hmf := hm.of_le (merge_down d)
      by_cases hL : i - n < mc
      · let z := descendMerge d b (i - n) v
        have hr : Exec w routeMerge u z 9 := by
          refine WP.Exact.exec ?_
          wram_exec [routeMerge, mergeSizes, takeMergeChild, hum, hui, hN, hu2, ht, hge,
            hmod, hpre, hsub, hpos, hdiv, hmc, hL]
          ext j : 2
          · fin_cases j <;> simp [z, v, descendMerge, Data.set_regs, Function.update, Fin.ext_iff,
              records, mergeCount, layerBase, ordinal, mergeChild, direction, n, mc, hub]
          · rfl
        have hstep : Exec w mergeStep x z 10 := hu.seq hr
        obtain ⟨y, c, hy, hlook, hbase, hpairs, hdir, hrank, hmem⟩ :=
          ih b (i - n) z (hnext b _) hL hmf (hbound b (.inl rfl))
        refine ⟨y, c, (ExecWithin.loop_iter hguard hstep.within hy).mono
          (by omega), ?_, hbase, hpairs, hdir, hrank, hmem⟩
        rw [mergeAt, ite_eq_right ht, ite_eq_left hL]
        exact hlook
      · let z := descendMerge d (b + n) (i - n - mc) v
        have hR : i - n - mc < mc := by omega
        have hge' := Nat.le_of_not_gt hL
        have hf : Fits w (b + n) := hbound (b + n) (.inr rfl) |>.of_le (Nat.le_add_right ..)
        have hs : Fits w (i - n - mc) := hmod.of_le (Nat.sub_le ..)
        have hr : Exec w routeMerge u z 11 := by
          refine WP.Exact.exec ?_
          wram_exec [routeMerge, mergeSizes, takeMergeChild, hum, hub, hui, hN, hu2, ht, hge,
            hmod, hpre, hsub, hpos, hdiv, hmc, hL, hge', hf, hs]
          ext j : 2
          · fin_cases j <;> simp [z, v, descendMerge, Data.set_regs, Function.update, Fin.ext_iff,
              records, mergeCount, layerBase, ordinal, mergeChild, n, mc]
          · rfl
        have hstep : Exec w mergeStep x z 12 := hu.seq hr
        obtain ⟨y, c, hy, hlook, hbase, hpairs, hdir, hrank, hmem⟩ :=
          ih (b + n) (i - n - mc) z (hnext (b + n) _) hR hmf (hbound (b + n) (.inr rfl))
        refine ⟨y, c, (ExecWithin.loop_iter hguard hstep.within hy).mono
          (by omega), ?_, hbase, hpairs, hdir, hrank, hmem⟩
        rw [mergeAt, ite_eq_right ht, ite_eq_right hL]
        exact hlook

private theorem lookup_exec_from (w d b i : ℕ) (up : Bool) (x : Data 13)
    (hAt : At d (sortTraceSize d) b up i 1 x)
    (hi : i < sortTraceSize d) (hs : Fits w (sortTraceSize d))
    (hb : Fits w (b + BitonicSort.arity d)) :
    ∃ y c, ExecWithin w lookupCode x y (30 * d + 5) ∧
      sortAt d b up i = some c ∧
      y.regs layerBase = c.1.base ∧ y.regs layerPairs = c.1.pairs ∧
      y.regs direction = c.1.up.toNat ∧ y.regs ordinal = c.2 ∧ y.mem = x.mem := by
  obtain ⟨z, e, base, rank, dir, hz, hzAt, he, hrank, hfit, haddr, hs', hm⟩ :=
    sortWalk_exec w d b i up x hAt hi hs hb
  let u := z.set running 1
  have hu : Exec w (.op (.copy running one) : Code .exact 13) z u 1 := by
    have h1 : z.regs one = 1 := reg hzAt 8
    have hc : Exec w (.op (.copy running one) : Code .exact 13) z
        (z.set running (z.regs one)) 1 := Exec.copy
    simpa only [h1] using hc
  obtain ⟨y, c, hy, hlook, hbase, hpairs, hdir, hindex, hmem⟩ :=
    mergeWalk_exec w e (sortTraceSize e) base rank dir u (update_running hzAt) hrank hfit haddr
  refine ⟨y, c, (hz.seq (hu.within.seq hy)).mono (by omega), hs'.trans hlook,
    hbase, hpairs, hdir, hindex, hmem.trans hm⟩

private theorem at_start (d b i : ℕ) (up : Bool) (scratch : Fin 3 → ℕ) (mem : ℕ → ℕ) :
    At d (sortTraceSize d) b up i 1
      ⟨Fin.append (fields d (sortTraceSize d) b up i 1) scratch, mem⟩ := by
  funext j
  change Fin.append (fields d (sortTraceSize d) b up i 1) scratch (Fin.castAdd 3 j) = _
  exact Fin.append_left _ _ j

/-- The native lookup returns the layer and local pair ordinal of any scheduled comparison.
The bound is linear in the sort depth and counts only word-level operations. -/
theorem lookupCode_exec (w d b i : ℕ) (up : Bool) (mem : ℕ → ℕ)
    (hi : i < sortTraceSize d) (hs : Fits w (sortTraceSize d))
    (hb : Fits w (b + BitonicSort.arity d)) :
    ∃ y c, ExecWithin w lookupCode (lookupInitial d b up i mem) y (30 * d + 5) ∧
      sortAt d b up i = some c ∧
      y.regs layerBase = c.1.base ∧ y.regs layerPairs = c.1.pairs ∧
      y.regs direction = c.1.up.toNat ∧ y.regs ordinal = c.2 ∧ y.mem = mem :=
  lookup_exec_from w d b i up _ (at_start d b i up _ mem) hi hs hb

private def grow : Code .exact 13 :=
  .seq (.op (.exactBin .add mergeCount mergeCount mergeCount)) <|
  .seq (.op (.exactBin .add mergeCount mergeCount records)) <|
  .seq (.op (.exactBin .add sortCount sortCount sortCount)) <|
  .seq (.op (.exactBin .add sortCount sortCount mergeCount)) <|
  .seq (.op (.exactBin .add records records records))
    (.op (.exactBin .sub layerPairs layerPairs one))

private def prepareSizes : Code .exact 13 := .loop (.lt zero layerPairs) grow

/-- Compute the recursive subtree counts from the public depth, then find the ranked comparison. -/
def rankCode : Code .exact 13 := .seq prepareSizes lookupCode

/-- Only the public depth, record base, direction and comparison ordinal initialize lookup. -/
def rankInitial (d base : ℕ) (up : Bool) (i : ℕ) (mem : ℕ → ℕ) : Data 13 :=
  ⟨Fin.append (fields 0 (sortTraceSize 0) base up i 1) ![d, 0, 0], mem⟩

private theorem grow_exec (w j b i left : ℕ) (up : Bool) (x : Data 13)
    (h : At j (sortTraceSize j) b up i 1 x) (hleft : x.regs layerPairs = left + 1)
    (hc : Fits w (sortTraceSize (j + 1))) (ha : Fits w (BitonicSort.arity (j + 1)))
    (hf : Fits w left) :
    ∃ y, Exec w grow x y 6 ∧ At (j + 1) (sortTraceSize (j + 1)) b up i 1 y ∧
      y.regs layerPairs = left ∧ y.mem = x.mem := by
  obtain ⟨hr, hm, hs, _, _, _, _, _, h1, _⟩ := normalized_fin h
  have hmerge : mergeTraceSize j + mergeTraceSize j + BitonicSort.arity j =
      mergeTraceSize (j + 1) := by rw [mergeTraceSize]; omega
  have hsort : sortTraceSize j + sortTraceSize j + mergeTraceSize (j + 1) =
      sortTraceSize (j + 1) := rfl
  have hrecords : BitonicSort.arity j + BitonicSort.arity j = BitonicSort.arity (j + 1) := rfl
  have hm₁ : Fits w (mergeTraceSize j + mergeTraceSize j) :=
    hc.of_le (by have := merge_le_sort (j + 1); omega)
  have hm₂ : Fits w (mergeTraceSize (j + 1)) := hc.of_le (merge_le_sort _)
  have hs₁ : Fits w (sortTraceSize j + sortTraceSize j) := hc.of_le (by omega)
  have hp : 1 ≤ left + 1 := by omega
  have hd : left + 1 - 1 = left := by omega
  let y := (((x.set mergeCount (mergeTraceSize (j + 1))).set sortCount
    (sortTraceSize (j + 1))).set records (BitonicSort.arity (j + 1))).set layerPairs left
  refine ⟨y, WP.Exact.exec ?_, ?_, rfl, rfl⟩
  · wram_exec [grow, hr, hm, hs, h1, hleft, hmerge, hsort, hrecords,
      hm₁, hm₂, hs₁, hc, ha, hp, hd, hf]
    simp [y, Data.set, Function.update_idem]
  · funext a
    have hreg := reg h a
    change y.regs (Fin.castAddEmb 3 a) = fields (j + 1) (sortTraceSize (j + 1)) b up i 1 a
    fin_cases a <;> first
      | solve
          | simp [y, Data.set_regs, Function.update, Fin.ext_iff, Fin.castAddEmb, fields,
              records, mergeCount, sortCount, layerPairs]
      | simpa [y, Data.set_regs, Function.update, Fin.ext_iff, Fin.castAddEmb, fields,
          records, mergeCount, sortCount, layerPairs] using hreg

private theorem arity_monotone : Monotone BitonicSort.arity := by
  apply monotone_nat_of_le_succ
  intro j
  rw [BitonicSort.arity]
  exact Nat.le_add_right _ _

private theorem prepareSizes_exec (w d b i : ℕ) (up : Bool) (mem : ℕ → ℕ)
    (hc : Fits w (sortTraceSize d)) (ha : Fits w (BitonicSort.arity d)) (hd : Fits w d) :
    ∃ y, Exec w prepareSizes (rankInitial d b up i mem) y (8 * d + 2) ∧
      At d (sortTraceSize d) b up i 1 y ∧ y.mem = mem := by
  have aux (left j : ℕ) (x : Data 13) (hj : j + left = d)
      (hx : At j (sortTraceSize j) b up i 1 x) (hl : x.regs layerPairs = left) :
      ∃ y, Exec w prepareSizes x y (8 * left + 2) ∧
        At d (sortTraceSize d) b up i 1 y ∧ y.mem = x.mem := by
    induction left generalizing j x with
    | zero =>
      have he : j = d := by omega
      have h0 : x.regs zero = 0 := reg hx 7
      exact ⟨x, Exec.loop_exit (by simp [Cond.Holds, h0, hl]), he ▸ hx, rfl⟩
    | succ left ih =>
      have hfit := hd.of_le (show left ≤ d by omega)
      have hac := ha.of_le (arity_monotone (show j + 1 ≤ d by omega))
      have hsc := hc.of_le ((monotone_nat_of_le_succ sort_down) (show j + 1 ≤ d by omega))
      obtain ⟨u, hu, huAt, huLeft, huMem⟩ := grow_exec w j b i left up x hx hl hsc hac hfit
      obtain ⟨y, hy, hyAt, hyMem⟩ := ih (j + 1) u (by omega) huAt huLeft
      have h0 : x.regs zero = 0 := reg hx 7
      have hguard : (Cond.lt zero layerPairs).Holds x := by simp [Cond.Holds, h0, hl]
      refine ⟨y, ?_, hyAt, hyMem.trans huMem⟩
      rw [show 8 * (left + 1) + 2 = 6 + (8 * left + 2) + 2 by omega]
      exact Exec.loop_iter hguard hu hy
  have hleft : (rankInitial d b up i mem).regs layerPairs = d := by
    change Fin.append (fields 0 (sortTraceSize 0) b up i 1) ![d, 0, 0]
      (Fin.natAdd 10 (0 : Fin 3)) = _
    exact Fin.append_right _ _ _
  exact aux d 0 _ (Nat.zero_add _) (at_start 0 b i up _ mem) hleft

/-- Uniformly locate any comparator from the depth and comparison ordinal, with no schedule
tape. The result gives the physical layer base, pair count, direction and local ordinal. -/
theorem rankCode_exec (w d b i : ℕ) (up : Bool) (mem : ℕ → ℕ)
    (hi : i < sortTraceSize d) (hs : Fits w (sortTraceSize d))
    (hb : Fits w (b + BitonicSort.arity d)) (hd : Fits w d) :
    ∃ y c, ExecWithin w rankCode (rankInitial d b up i mem) y (38 * d + 7) ∧
      (comparisons (sortSchedule d b up))[i]? = some c ∧
      y.regs layerBase = c.1.base ∧ y.regs layerPairs = c.1.pairs ∧
      y.regs direction = c.1.up.toNat ∧ y.regs ordinal = c.2 ∧ y.mem = mem := by
  obtain ⟨x, hx, hAt, hm⟩ := prepareSizes_exec w d b i up mem hs
    (hb.of_le (Nat.le_add_left ..)) hd
  obtain ⟨y, c, hy, hlook, hbase, hpairs, hdir, hindex, hmem⟩ :=
    lookup_exec_from w d b i up x hAt hi hs hb
  exact ⟨y, c, (hx.within.seq hy).mono (by omega), (sortAt_eq d b up i).symm.trans hlook, hbase,
    hpairs, hdir, hindex, hmem.trans hm⟩

private theorem scheduleOpcodes_pairs {k r : ℕ} (key : Fin k → Fin r)
    (ls : List Layer) :
    scheduleOpcodes key ls =
      (comparisons ls).flatMap (fun a => (graphDescription (comparator key a.1.up).code).2) := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    change _ = (((List.range l.pairs).map (l, ·)) ++ comparisons ls).flatMap _
    rw [List.flatMap_append, ← ih]
    simp [scheduleOpcodes, List.flatMap_def, List.map_map, Function.comp_def,
      List.map_const', graphDescription, ops]

/-- The gate ordinal within the native comparison selected by rank addresses the same opcode
in its local comparator template and in the actual sort checker's normalized tape. -/
theorem sortCheck_opcode_at_rank {k r : ℕ} (key : Fin k → Fin r) (d i g : ℕ)
    (hr : r ≠ 0) {c : Comparison} (hc : (comparisons (sortSchedule d 0 true))[i]? = some c)
    (hg : g < 6 * k + 6 * r + 2) :
    (graphDescription (sortCheck key d).code).2[i * (6 * k + 6 * r + 2) + g]? =
      (graphDescription (comparator key c.1.up).code).2[g]? := by
  let ls := sortSchedule d 0 true
  let cs := comparisons ls
  let stride := 6 * k + 6 * r + 2
  let codes (a : Comparison) := (graphDescription (comparator key a.1.up).code).2
  have hlen (p : Comparison) (_h : p ∈ cs) : (codes p).length = stride :=
    (graphDescription_lengths (comparator key p.1.up)).2.trans (BatcherLayer.comparator_size ..)
  have hi : i < cs.length := by
    by_contra! h
    have he : cs[i]? = none := List.getElem?_eq_none h
    have hbad : (none : Option Comparison) = some c := he.symm.trans hc
    cases hbad
  have hget : cs[i] = c := by
    have hx : cs[i]? = some cs[i] := List.getElem?_eq_getElem hi
    exact Option.some.inj (hx.symm.trans hc)
  have hindex : i * stride + g < (scheduleOpcodes key ls).length := by
    have hlenFlat (as : List Comparison) :
        (as.flatMap codes).length = as.length * stride := by
      induction as with
      | nil => simp
      | cons a as ih =>
        rw [List.flatMap_cons, List.length_append, ih, List.length_cons, Nat.succ_mul]
        have hword : (codes a).length = stride :=
          (graphDescription_lengths (comparator key a.1.up)).2.trans
            (BatcherLayer.comparator_size ..)
        omega
    rw [scheduleOpcodes_pairs]
    change i * stride + g < (cs.flatMap codes).length
    rw [hlenFlat]
    have he := Nat.mul_le_mul_right stride (show i + 1 ≤ cs.length from hi)
    rw [Nat.succ_mul] at he
    omega
  rw [sortCheck_opcodes key d hr, List.getElem?_append_left hindex, scheduleOpcodes_pairs]
  change (cs.flatMap codes)[i * stride + g]? = (codes c)[g]?
  rw [concat_index cs codes stride hlen i hi g hg, hget]

/-- Visiting all comparison ordinals costs a number of native lookup steps linear in the
record count and cubic in the word width. -/
theorem rankSweep_bound (d w : ℕ) (hd : d ≤ w) :
    sortTraceSize d * (38 * d + 7) ≤
      BitonicSort.arity d * (w * (w + 1) * (38 * w + 7)) := by
  have hs : sortTraceSize d ≤ d * (d + 1) * BitonicSort.arity d := by
    rw [BitonicSort.arity_eq_two_pow, ← BitonicSort.four_mul_sortTraceSize]
    omega
  calc
    sortTraceSize d * (38 * d + 7) ≤
        (d * (d + 1) * BitonicSort.arity d) * (38 * d + 7) :=
      Nat.mul_le_mul_right _ hs
    _ = BitonicSort.arity d * (d * (d + 1) * (38 * d + 7)) := by ac_rfl
    _ ≤ BitonicSort.arity d * (w * (w + 1) * (38 * w + 7)) := by gcongr

end Cslib.WordRAM.RegisterTrace.Compiler.PairSweep.DescriptorRelocation.BatcherSchedule
