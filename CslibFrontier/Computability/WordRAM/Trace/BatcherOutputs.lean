/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.BatcherLayerEmitter
import all CslibFrontier.Computability.WordRAM.Trace.BatcherLayerEmitter
import all CslibFrontier.Computability.WordRAM.Trace.BatcherDescriptor
import all CslibFrontier.Computability.WordRAM.Trace.GraphDescription
import all CslibFrontier.Computability.Circuit.Boolean.Sorting.LayerEncoding
import all CslibFrontier.Computability.Circuit.Encoding.Combinators

/-!
# Designated output indices for the normalized Batcher layer
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.PairSweep.DescriptorRelocation.BatcherLayer

open Circuits Circuits.Boolean bitonicLayerCircuit

/-- Locate an output in the disjoint local comparator templates. -/
def outputSlot (n r i : ℕ) : ℕ × ℕ :=
  if i < n * 2 then (i / 2, i % 2)
  else
    let j := (i - n * 2) / r
    let b := (i - n * 2) % r
    if j < n then (j, 2 + b) else (j - n, 2 + (r + b))

private theorem outputSlot_bounds {n r i : ℕ} (hi : i < n * 2 + (n + n) * r) :
    (outputSlot n r i).1 < n ∧ (outputSlot n r i).2 < 2 + (r + r) := by
  by_cases hc : i < n * 2
  · simp only [outputSlot, hc, ↓reduceIte]
    have := Nat.mod_lt i (by decide : 0 < 2)
    omega
  · have hr : 0 < r := by
      by_contra! h
      have e : r = 0 := by omega
      exact hc (by simpa only [e, Nat.mul_zero, Nat.add_zero] using hi)
    have hj : (i - n * 2) / r < n + n := (Nat.div_lt_iff_lt_mul hr).2 (by omega)
    have hb := Nat.mod_lt (i - n * 2) hr
    by_cases he : (i - n * 2) / r < n <;> simp [outputSlot, hc, he] <;> omega

private theorem outputSlot_index {n r i : ℕ} :
    (outputSlot n r i).1 * (2 + (r + r)) + (outputSlot n r i).2 =
      if i < n * 2 then i % 2 + (2 + (r + r)) * (i / 2)
      else
        let j := (i - n * 2) / r
        let b := (i - n * 2) % r
        if j < n then 2 + b + (2 + (r + r)) * j
        else 2 + (r + b) + (2 + (r + r)) * (j - n) := by
  by_cases h : i < n * 2
  · simp [outputSlot, h, Nat.mul_comm, Nat.add_comm]
  · by_cases hj : (i - n * 2) / r < n <;>
      simp [outputSlot, h, hj, Nat.mul_comm, Nat.add_comm]

private theorem outputData {k r : ℕ} (key : Fin k → Fin r) (n : ℕ) (up : Bool)
    (i : Fin (n * 2 + (n + n) * r)) :
    let c := comparator key up
    let q := outputSlot n r i.val
    let p : Fin n := ⟨q.1, (outputSlot_bounds i.isLt).1⟩
    let j := c.code.2[q.2]?.getD 0
    (bitonicSortTraceCircuit.layer key n up).code.2[i.val]? =
      some (wire (r + r) ((n + n) * r + q.1 * c.size)
        (fun a => if ha : a < r + r then (pairInput p ⟨a, ha⟩).val else 0) j) := by
  intro c q p j
  let input := Circuit.wiring signature (gather n r)
  let copied := (c.replicate n).comp input
  let h := bitonicSortTraceCircuit.scatterTrace_val n r i
  have hsize : c.code.1.length = c.size := Program.length_code c.program
  have hout : c.code.2.length = 2 + (r + r) := by simp [Circuit.code]
  have hp : q.1 < n := p.isLt
  have hj : q.2 < 2 + (r + r) := (outputSlot_bounds i.isLt).2
  have hcopy : copied.code.2[q.1 * (2 + (r + r)) + q.2]? =
      some (Circuit.compCodeWire ((n + n) * r) input.code
        (Circuit.replicateWire (r + r) c.size n p.val j)) := by
    simp only [copied, Circuit.code_comp, Circuit.compCode, Circuit.code_replicate,
      Circuit.replicateCode, hsize, List.getElem?_map]
    let row (t : ℕ) := c.code.2.map (Circuit.replicateWire (r + r) c.size n t)
    change Option.map _ (((List.range n).flatMap row)[q.1 * (2 + (r + r)) + q.2]?) = _
    rw [concat_index _ _ (2 + (r + r)) (fun t _ => by simp [row, hout]) _
      (by simpa using hp) _ hj, List.getElem_range]
    simp only [row, List.getElem?_map, List.getElem?_eq_getElem (hout ▸ hj), Option.map_some]
    simp only [p, j, List.getElem?_eq_getElem (hout ▸ hj), Option.getD_some]
  rw [gathered_wire] at hcopy
  unfold bitonicSortTraceCircuit.layer
  rw [Circuit.code_comp]
  change (List.map (Circuit.compCodeWire ((n + n) * r) copied.code) _)[i.val]? = _
  rw [List.getElem?_map]
  simp only [Circuit.code_wiring, List.getElem?_ofFn, i.isLt, ↓reduceDIte, Option.map_some]
  rw [h, ← outputSlot_index]
  unfold Circuit.compCodeWire
  have hlt : q.1 * (2 + (r + r)) + q.2 < copied.code.2.length := by
    have hblock := Nat.mul_le_mul_right (2 + (r + r)) (show q.1 + 1 ≤ n from hp)
    rw [Nat.succ_mul] at hblock
    have hlen : copied.code.2.length = n * (2 + (r + r)) := by simp [Circuit.code]
    omega
  rw [ite_eq_left hlt, List.getD_eq_getElem?_getD, hcopy]
  rfl

private abbrev index : Fin 13 := 0
private abbrev pairs : Fin 13 := 1
private abbrev width : Fin 13 := 2
private abbrev gates : Fin 13 := 3
private abbrev source : Fin 13 := 4
private abbrev controls : Fin 13 := 5
private abbrev inputs : Fin 13 := 6
private abbrev frontier : Fin 13 := 7
private abbrev two : Fin 13 := 8
private abbrev pairIndex : Fin 13 := 9
private abbrev localIndex : Fin 13 := 10
private abbrev temp : Fin 13 := 11
/-- Register in which a designated output query returns the global wire number. -/
abbrev outputResult : Fin 13 := 12

private abbrev result := outputResult

private def controlSlot : Code .exact 13 :=
  .seq (.op (.exactBin .div pairIndex index two)) (.op (.exactBin .mod localIndex index two))

private def highSlot : Code .exact 13 :=
  .seq (.op (.exactBin .sub pairIndex pairIndex pairs))
    (.op (.exactBin .add localIndex localIndex width))

private def recordSlot : Code .exact 13 :=
  .seq (.op (.exactBin .sub temp index controls)) <|
  .seq (.op (.exactBin .div pairIndex temp width)) <|
  .seq (.op (.exactBin .mod localIndex temp width)) <|
  .seq (.branch (.lt pairIndex pairs) (.op (.copy temp temp)) highSlot)
    (.op (.exactBin .add localIndex localIndex two))

private def select : Code .exact 13 := .branch (.lt index controls) controlSlot recordSlot

private def fetch : Code .exact 13 :=
  .seq (.op (.exactBin .add temp localIndex localIndex)) <|
  .seq (.op (.exactBin .add temp temp localIndex)) <|
  .seq (.op (.exactBin .add temp source temp)) (.op (.load result temp))

private def lowInput : Code .exact 13 :=
  .seq (.op (.exactBin .mul temp pairIndex width)) (.op (.exactBin .add result temp result))

private def highInput : Code .exact 13 :=
  .seq (.op (.exactBin .add temp pairs pairIndex)) <|
  .seq (.op (.exactBin .mul temp temp width)) <|
  .seq (.op (.exactBin .sub result result width)) (.op (.exactBin .add result temp result))

private def gateWire : Code .exact 13 :=
  .seq (.op (.exactBin .mul temp pairIndex gates)) <|
  .seq (.op (.exactBin .add temp frontier temp)) <|
  .seq (.op (.exactBin .sub result result inputs)) (.op (.exactBin .add result temp result))

private def relocate : Code .exact 13 :=
  .branch (.lt result inputs) (.branch (.lt result width) lowInput highInput) gateWire

/-- Query one exact designated output wire from the local comparator's padded output rows. -/
def outputCode : Code .exact 13 := .seq select (.seq fetch relocate)

/-- Query registers initialized from scalar layer dimensions and the local output tape base. -/
def outputInitial (n r s src i : ℕ) (mem : ℕ → ℕ) : Data 13 :=
  ⟨![i, n, r, s, src, n * 2, r + r, (n + n) * r, 2, 0, 0, 0, 0], mem⟩

private def outputSelected (n r s src i : ℕ) (mem : ℕ → ℕ) : Data 13 :=
  let q := outputSlot n r i
  let x := outputInitial n r s src i mem
  (x.set pairIndex q.1).set localIndex q.2

private theorem select_exec (w n r s src i : ℕ) (mem : ℕ → ℕ)
    (hi : i < n * 2 + (n + n) * r)
    (hf : Fits w (src + (2 + (r + r))))
    (hb : Fits w (n * 2 + (n + n) * r)) :
    ∃ x, ExecWithin w select (outputInitial n r s src i mem) x 10 ∧
      x.regs pairIndex = (outputSlot n r i).1 ∧
      x.regs localIndex = (outputSlot n r i).2 ∧
      (∀ j : Fin 13, j.val < 9 → x.regs j = (outputInitial n r s src i mem).regs j) ∧
      x.mem = mem := by
  let x := outputInitial n r s src i mem
  have hi0 : x.regs index = i := rfl
  have hn : x.regs pairs = n := rfl
  have hr : x.regs width = r := rfl
  have ht : x.regs controls = n * 2 := rfl
  have h2 : x.regs two = 2 := rfl
  have hd (a b : ℕ) (ha : a ≤ i) : Fits w (a / b) :=
    hb.of_le ((Nat.div_le_self ..).trans (by omega))
  have hm (a b : ℕ) (ha : a ≤ i) : Fits w (a % b) :=
    hb.of_le ((Nat.mod_le ..).trans (by omega))
  have frame (y : Data 13)
      (h : y = outputSelected n r s src i mem ∨
        ∃ v, y = (outputSelected n r s src i mem).set temp v) :
      y.regs pairIndex = (outputSlot n r i).1 ∧
      y.regs localIndex = (outputSlot n r i).2 ∧
      (∀ j : Fin 13, j.val < 9 → y.regs j = x.regs j) ∧ y.mem = mem := by
    have hn (j : Fin 13) (hj : j.val < 9) : j ≠ pairIndex := fun he => by
      rw [he] at hj
      exact (by decide : ¬ (9 : ℕ) < 9) hj
    have hl (j : Fin 13) (hj : j.val < 9) : j ≠ localIndex := fun he => by
      rw [he] at hj
      exact (by decide : ¬ (10 : ℕ) < 9) hj
    have hp (j : Fin 13) (hj : j.val < 9) : j ≠ temp := fun he => by
      rw [he] at hj
      exact (by decide : ¬ (11 : ℕ) < 9) hj
    rcases h with rfl | ⟨v, rfl⟩
    · exact ⟨rfl, rfl, fun j hj => by
        simp [x, outputSelected, Data.set_regs, hn j hj, hl j hj], rfl⟩
    · refine ⟨?_, ?_, fun j hj => ?_, rfl⟩
      · rfl
      · rfl
      · simp [x, outputSelected, Data.set_regs, hn j hj, hl j hj, hp j hj]
  by_cases h : i < n * 2
  · let y := outputSelected n r s src i mem
    have hdiv := hd i 2 le_rfl
    have hmod := hm i 2 le_rfl
    have hpos : 0 < (2 : ℕ) := by decide
    have he : Exec w select x y 3 := by
      refine WP.Exact.exec ?_
      wram_exec [select, controlSlot, hi0, ht, h2, h, hpos, hdiv, hmod]
      simp [x, y, outputSelected, outputSlot, h]
    exact ⟨y, he.within.mono (by decide), frame y (.inl rfl)⟩
  · let t := i - n * 2
    have hge : n * 2 ≤ i := by omega
    have hsub : Fits w (i - n * 2) := hb.of_le (by omega)
    have hpos : 0 < r := by
      by_contra! he
      have e : r = 0 := by omega
      exact h (by simpa only [e, Nat.mul_zero, Nat.add_zero] using hi)
    have hdiv : Fits w ((i - n * 2) / r) := hd t r (Nat.sub_le ..)
    have hmod : Fits w ((i - n * 2) % r) := hm t r (Nat.sub_le ..)
    have hmpos := Nat.mod_lt t hpos
    by_cases hl : (i - n * 2) / r < n
    · let y := (outputSelected n r s src i mem).set temp t
      have hword : Fits w ((i - n * 2) % r + 2) := hf.of_le (by
        change (i - n * 2) % r < r at hmpos
        omega)
      have he : Exec w select x y 8 := by
        refine WP.Exact.exec ?_
        wram_exec [select, recordSlot, hi0, hn, hr, ht, h2, h, hge, hsub, hpos,
          hdiv, hmod, hl, hword]
        ext a : 2
        · fin_cases a <;> simp [x, y, outputSelected, outputSlot, h, hl, t, Data.set,
            Function.update, Fin.ext_iff, pairIndex, localIndex, temp, Nat.add_comm]
        · rfl
      exact ⟨y, he.within.mono (by decide), frame y (.inr ⟨t, rfl⟩)⟩
    · let y := (outputSelected n r s src i mem).set temp t
      have hlg : n ≤ (i - n * 2) / r := by omega
      have hdsub : Fits w ((i - n * 2) / r - n) := hdiv.of_le (Nat.sub_le ..)
      have ha : Fits w ((i - n * 2) % r + r) := hf.of_le (by
        change (i - n * 2) % r < r at hmpos
        omega)
      have hb' : Fits w ((i - n * 2) % r + r + 2) := hf.of_le (by
        change (i - n * 2) % r < r at hmpos
        omega)
      have he : Exec w select x y 10 := by
        refine WP.Exact.exec ?_
        wram_exec [select, recordSlot, highSlot, hi0, hn, hr, ht, h2, h, hge, hsub,
          hpos, hdiv, hmod, hl, hlg, hdsub, ha, hb']
        ext a : 2
        · fin_cases a <;>
            simp [x, y, outputSelected, outputSlot, h, hl, t, Data.set, Function.update,
              Fin.ext_iff, pairIndex, localIndex, temp, Nat.add_comm, Nat.add_left_comm]
        · rfl
      exact ⟨y, he.within, frame y (.inr ⟨t, rfl⟩)⟩

private def wireIndex (n r s p j : ℕ) : ℕ :=
  if j < r + r then
    if j < r then p * r + j else (n + p) * r + (j - r)
  else (n + n) * r + p * s + (j - (r + r))

private theorem relocate_exec (w n r s p j : ℕ) (x : Data 13)
    (hp : p < n) (hj : j < r + r + s)
    (hf : Fits w ((n + n) * r + n * s))
    (h0 : x.regs pairs = n) (h1 : x.regs width = r) (h2 : x.regs gates = s)
    (h3 : x.regs inputs = r + r) (h4 : x.regs frontier = (n + n) * r)
    (h5 : x.regs pairIndex = p) (h6 : x.regs result = j) :
    ∃ y, ExecWithin w relocate x y 8 ∧ y.regs result = wireIndex n r s p j ∧
      (∀ a : Fin 13, a.val < 9 → y.regs a = x.regs a) ∧ y.mem = x.mem := by
  have hread (a : Fin 13) (ha : a.val < 9) (v z : ℕ) :
      ((x.set temp v).set result z).regs a = x.regs a := by
    have ht : a ≠ temp := fun h => by
      rw [h] at ha
      exact (by decide : ¬ (11 : ℕ) < 9) ha
    have hr : a ≠ result := fun h => by
      rw [h] at ha
      exact (by decide : ¬ (12 : ℕ) < 9) ha
    simp [Data.set_regs, ht, hr]
  have hs₀ : (p + 1) * r ≤ (n + n) * r := Nat.mul_le_mul_right _ (by omega)
  have hs₁ : (n + p + 1) * r ≤ (n + n) * r := Nat.mul_le_mul_right _ (by omega)
  have hs₂ : (p + 1) * s ≤ n * s := Nat.mul_le_mul_right _ hp
  rw [Nat.succ_mul] at hs₀ hs₁ hs₂
  by_cases hl : j < r + r
  · by_cases hr : j < r
    · let y := (x.set temp (p * r)).set result (p * r + j)
      have ha : Fits w (p * r) := hf.of_le (by omega)
      have hb : Fits w (p * r + j) := hf.of_le (by omega)
      have he : Exec w relocate x y 4 := by
        refine WP.Exact.exec ?_
        wram_exec [relocate, lowInput, h1, h3, h5, h6, hl, hr, ha, hb]
        rfl
      exact ⟨y, he.within.mono (by decide), by simp [y, wireIndex, hl, hr],
        fun a ha => hread a ha _ _, rfl⟩
    · let y := (x.set temp ((n + p) * r)).set result ((n + p) * r + (j - r))
      have hn : r ≤ j := by omega
      have ha : Fits w (n + p) := hf.of_le (by
        have hp' : 1 ≤ r := by omega
        have hm := Nat.le_mul_of_pos_right (n + p) hp'
        have hle := Nat.mul_le_mul_right r (show n + p ≤ n + n by omega)
        omega)
      have hb : Fits w ((n + p) * r) := hf.of_le (by omega)
      have hc : Fits w (j - r) := hf.of_le (by omega)
      have hd : Fits w ((n + p) * r + (j - r)) := hf.of_le (by omega)
      have he : Exec w relocate x y 7 := by
        refine WP.Exact.exec ?_
        wram_exec [relocate, highInput, h0, h1, h3, h5, h6, hl, hr, hn, ha, hb, hc, hd]
        simp [y, Data.set, Function.update_idem]
      exact ⟨y, he.within.mono (by decide), by simp [y, wireIndex, hl, hr],
        fun a ha => hread a ha _ _, rfl⟩
  · let y := (x.set temp ((n + n) * r + p * s)).set result ((n + n) * r + p * s + (j - (r + r)))
    have hn : r + r ≤ j := by omega
    have ha : Fits w (p * s) := hf.of_le (by omega)
    have hb : Fits w ((n + n) * r + p * s) := hf.of_le (by omega)
    have hc : Fits w (j - (r + r)) := hf.of_le (by omega)
    have hd : Fits w ((n + n) * r + p * s + (j - (r + r))) := hf.of_le (by omega)
    have he : Exec w relocate x y 6 := by
      refine WP.Exact.exec ?_
      wram_exec [relocate, gateWire, h2, h3, h4, h5, h6, hl, hn, ha, hb, hc, hd]
      simp [y, Data.set, Function.update_idem]
    exact ⟨y, he.within.mono (by decide), by simp [y, wireIndex, hl],
      fun a ha => hread a ha _ _, rfl⟩

private theorem sourceOutput_lt {k r : ℕ} (key : Fin k → Fin r) (up : Bool)
    (i : ℕ) (hi : i < 2 + (r + r)) :
    (comparator key up).code.2[i]?.getD 0 < r + r + (comparator key up).size := by
  simp only [Circuit.code, List.getElem?_ofFn, hi, ↓reduceDIte, Option.getD_some]
  exact Wire.toNat_lt _

/-- The three normalized columns of a designated output encode a unary reference. -/
theorem normalizedOutput {m o : ℕ} (c : Circuit signature m o) (i : Fin o) (j : Fin 3) :
    (graphDescription c.code).1[3 * (c.size + i.val) + j.val]?.getD 0 =
      (![1, (c.outputs i).toNat, 0] : Fin 3 → ℕ) j := by
  have h := description_row c (Fin.natAdd c.size i) j.val j.isLt
  fin_cases j <;>
    simpa [typedRow, paddedOutput, -Fin.natAdd_eq_addNat] using
      congrArg (fun o : Option ℕ => o.getD 0) h

/-- A constant-time native query returns the wire used in one designated output row of the
actual traced layer, and leaves memory untouched. -/
theorem outputCode_exec {k r : ℕ} (w n src : ℕ) (key : Fin k → Fin r) (up : Bool)
    (i : Fin (n * 2 + (n + n) * r)) (mem : ℕ → ℕ)
    (ht : ∀ j < 2 + (r + r), mem (src + 3 * j) = (comparator key up).code.2[j]?.getD 0)
    (hs : Fits w (src + 3 * (2 + (r + r)))) (hi : Fits w (n * 2 + (n + n) * r))
    (hw : Fits w ((n + n) * r + (bitonicSortTraceCircuit.layer key n up).size)) :
    let c := comparator key up
    let layer := bitonicSortTraceCircuit.layer key n up
    ∃ y, ExecWithin w outputCode (outputInitial n r c.size src i.val mem) y 22 ∧
      y.regs outputResult =
        (graphDescription layer.code).1[3 * (layer.size + i.val) + 1]?.getD 0 ∧
      (∀ j : Fin 13, j.val < 9 → y.regs j = (outputInitial n r c.size src i.val mem).regs j) ∧
      y.mem = mem := by
  intro c layer
  let q := outputSlot n r i.val
  let p : Fin n := ⟨q.1, (outputSlot_bounds i.isLt).1⟩
  let j := c.code.2[q.2]?.getD 0
  have hq : q.2 < 2 + (r + r) := (outputSlot_bounds i.isLt).2
  obtain ⟨x, hrun, hp, hlocal, hreg, hmem⟩ := select_exec w n r c.size src i.val mem
    i.isLt (hs.of_le (by omega)) hi
  have hsrc : x.regs source = src := hreg _ (by decide)
  have ha : Fits w (q.2 + q.2) := hs.of_le (by omega)
  have hb : Fits w (q.2 + q.2 + q.2) := hs.of_le (by omega)
  have hc : Fits w (src + (q.2 + q.2 + q.2)) := hs.of_le (by omega)
  change x.regs pairIndex = q.1 at hp
  change x.regs localIndex = q.2 at hlocal
  let z := (x.set temp (src + (q.2 + q.2 + q.2))).set result j
  have hfetch : Exec w fetch x z 4 := by
    have hh : x.mem (src + (q.2 + q.2 + q.2)) = j := by
      rw [show src + (q.2 + q.2 + q.2) = src + 3 * q.2 by omega]
      exact (congrFun hmem _).trans (ht _ hq)
    refine WP.Exact.exec ?_
    wram_exec [fetch, hsrc, hlocal, ha, hb, hc, hh]
    simp [z, Data.set, Function.update_idem]
  have hz (a : Fin 13) (h : a.val < 9) : z.regs a = x.regs a := by
    have ht : a ≠ temp := fun e => by rw [e] at h; exact (by decide : ¬ (11 : ℕ) < 9) h
    have hr : a ≠ result := fun e => by rw [e] at h; exact (by decide : ¬ (12 : ℕ) < 9) h
    simp [z, Data.set_regs, ht, hr]
  have hgate : Fits w ((n + n) * r + n * c.size) := by
    rw [← layer_size key n up]
    exact hw
  obtain ⟨y, hy, hr, hyreg, hymem⟩ := relocate_exec w n r c.size q.1 j z p.isLt
    (sourceOutput_lt key up q.2 hq) hgate
    ((hz _ (by decide)).trans (hreg _ (by decide)))
    ((hz _ (by decide)).trans (hreg _ (by decide)))
    ((hz _ (by decide)).trans (hreg _ (by decide)))
    ((hz _ (by decide)).trans (hreg _ (by decide)))
    ((hz _ (by decide)).trans (hreg _ (by decide)))
    (by simpa only [z, Data.set_regs, Function.update_of_ne (by decide : pairIndex ≠ result),
      Function.update_of_ne (by decide : pairIndex ≠ temp)] using hp) rfl
  refine ⟨y, hrun.seq (hfetch.within.seq hy), ?_,
    fun a h => (hyreg a h).trans ((hz a h).trans (hreg a h)), hymem.trans hmem⟩
  have hdata := outputData key n up i
  have hout : layer.code.2[i.val]? = some (layer.outputs i).toNat := by
    simp [layer, Circuit.code]
  have he : wireIndex n r c.size q.1 j = (layer.outputs i).toNat := by
    change layer.code.2[i.val]? = _ at hdata
    rw [hdata] at hout
    have hv : wire (r + r) ((n + n) * r + q.1 * c.size)
        (fun a => if ha : a < r + r then (pairInput p ⟨a, ha⟩).val else 0) j =
          (layer.outputs i).toNat := Option.some.inj hout
    rw [← hv]
    by_cases h : j < r + r
    · simp only [wireIndex, wire, h, ite_true, dite_true, BatcherFeed.pairInput_val]
      rfl
    · simp only [wireIndex, wire, h, ite_false]
  change y.regs result = _
  rw [hr, he]
  exact (normalizedOutput layer i 1).symm

/-- The normalized local comparator description supplies the source columns for all queries. -/
theorem outputSource {k r : ℕ} (key : Fin k → Fin r) (up : Bool) {rows ops : ℕ}
    {mem : ℕ → ℕ} (h : DescriptionImage (comparator key up) rows ops mem)
    (j : ℕ) (hj : j < 2 + (r + r)) :
    mem ((rows + 3 * (comparator key up).size + 1) + 3 * j) =
      (comparator key up).code.2[j]?.getD 0 := by
  let c := comparator key up
  have he : rows + 3 * c.size + 1 + 3 * j = rows + (3 * (c.size + j) + 1) := by omega
  rw [he, h.rows _ (by rw [(graphDescription_lengths c).1]; omega)]
  calc
    _ = (c.outputs ⟨j, hj⟩).toNat := normalizedOutput c ⟨j, hj⟩ 1
    _ = _ := by simp [c, Circuit.code, hj]

private abbrev queryBank : Fin 13 ↪ Fin 17 := Fin.castAddEmb 4
private abbrev writeBank : Fin 4 ↪ Fin 17 := Fin.natAddEmb 13
private abbrev outputPtr := writeBank 0
private abbrev limit := writeBank 1
private abbrev one := writeBank 2
private abbrev zero := writeBank 3

private theorem banks_ne (a : Fin 4) (b : Fin 13) : writeBank a ≠ queryBank b := by
  intro h
  have he := congrArg Fin.val h
  change 13 + a.val = b.val at he
  omega

private def resetQuery : Code .exact 17 :=
  .seq (.op (.copy (queryBank pairIndex) zero)) <|
  .seq (.op (.copy (queryBank localIndex) zero)) <|
  .seq (.op (.copy (queryBank temp) zero)) (.op (.copy (queryBank result) zero))

private def writeOutput : Code .exact 17 :=
  .seq (.op (.store outputPtr one)) <|
  .seq (.op (.exactBin .add outputPtr outputPtr one)) <|
  .seq (.op (.store outputPtr (queryBank result))) <|
  .seq (.op (.exactBin .add outputPtr outputPtr one)) <|
  .seq (.op (.store outputPtr zero)) <|
  .seq (.op (.exactBin .add outputPtr outputPtr one))
    (.op (.exactBin .add (queryBank index) (queryBank index) one))

private def outputBody : Code .exact 17 :=
  .seq resetQuery (.seq (outputCode.rename queryBank) writeOutput)

/-- Write the complete padded designated-output suffix with one query per row. -/
def outputRowsCode : Code .exact 17 := .loop (.lt (queryBank index) limit) outputBody

private def outputTail (target count i : ℕ) : Fin 4 → ℕ :=
  ![target + 3 * i, count, 1, 0]

/-- Initialize a suffix of the output writer, with addresses relative to the first
row of the full logical output list. -/
def outputRowsSuffixInitial (n r s src target count start : ℕ) (mem : ℕ → ℕ) : Data 17 :=
  ⟨Fin.append (outputInitial n r s src start mem).regs (outputTail target count start), mem⟩

/-- The native output writer starts at the first output, immediately after the gate rows. -/
def outputRowsInitial (n r s src target count : ℕ) (mem : ℕ → ℕ) : Data 17 :=
  outputRowsSuffixInitial n r s src target count 0 mem

private def OutputAt (n r s src target count i : ℕ) (x : Data 17) : Prop :=
  (∀ j : Fin 13, j.val < 9 →
    x.regs (queryBank j) = (outputInitial n r s src i x.mem).regs j) ∧
  x.regs ∘ writeBank = outputTail target count i

private theorem resetQuery_exec (w n r s src target count i : ℕ) (x : Data 17)
    (h : OutputAt n r s src target count i x) :
    Exec w resetQuery x ((outputInitial n r s src i x.mem).extend queryBank x) 4 := by
  have h0 : x.regs zero = 0 := congrFun h.2 3
  let y := outputInitial n r s src i x.mem
  let z := (((x.set (queryBank pairIndex) 0).set (queryBank localIndex) 0).set
    (queryBank temp) 0).set (queryBank result) 0
  refine WP.Exact.exec ?_
  wram_exec [resetQuery, h0]
  ext j : 2
  · refine Fin.addCases (m := 13) (n := 4) (fun a => ?_) (fun a => ?_) j
    · change z.regs (queryBank a) = (y.extend queryBank x).regs (queryBank a)
      rw [show (y.extend queryBank x).regs (queryBank a) = y.regs a from
        queryBank.injective.extend_apply ..]
      by_cases hb : a.val < 9
      · have hn (j : Fin 13) (hj : 9 ≤ j.val) : queryBank a ≠ queryBank j :=
          fun e => by rw [← queryBank.injective e] at hj; omega
        simpa only [z, Data.set_regs, Function.update_of_ne (hn pairIndex (by decide)),
          Function.update_of_ne (hn localIndex (by decide)),
          Function.update_of_ne (hn temp (by decide)),
          Function.update_of_ne (hn result (by decide))] using h.1 a hb
      · fin_cases a <;> first
        | exact (hb (by decide)).elim
        | rfl
    · have ha : 13 ≤ (writeBank a).val := Nat.le_add_right _ _
      change z.regs (writeBank a) =
        (y.extend (Fin.castLE (by decide : 13 ≤ 17)) x).regs (writeBank a)
      rw [Data.extend_castLE_regs_of_le (hrs := by decide) y x _ ha]
      simp only [z, Data.set_regs, Function.update_of_ne (banks_ne a result),
        Function.update_of_ne (banks_ne a temp), Function.update_of_ne (banks_ne a localIndex),
        Function.update_of_ne (banks_ne a pairIndex)]
  · rfl

private theorem outputWrite_exec (w n r s src target count i v : ℕ) (x : Data 17)
    (h : OutputAt n r s src target count i x) (hi : i < count)
    (hword : x.regs (queryBank result) = v) (hc : Fits w count)
    (ha : Fits w (target + 3 * count)) :
    let a := target + 3 * i
    let tape := Function.update (Function.update (Function.update x.mem a 1) (a + 1) v)
      (a + 2) 0
    ∃ y, Exec w writeOutput x y 7 ∧
      OutputAt n r s src target count (i + 1) y ∧ y.mem = tape := by
  intro a tape
  have h0 : x.regs zero = 0 := congrFun h.2 3
  have h1 : x.regs one = 1 := congrFun h.2 2
  have hp : x.regs outputPtr = a := congrFun h.2 0
  have he : x.regs (queryBank index) = i := h.1 index (by decide)
  have hf₁ : Fits w (a + 1) := ha.of_le (by dsimp [a]; omega)
  have hf₂ : Fits w (a + 1 + 1) := ha.of_le (by dsimp [a]; omega)
  have hf₃ : Fits w (a + 1 + 1 + 1) := ha.of_le (by dsimp [a]; omega)
  have hn : Fits w (i + 1) := hc.of_le hi
  let y := { (x.set outputPtr (a + 3)).set (queryBank index) (i + 1) with mem := tape }
  refine ⟨y, WP.Exact.exec ?_, ?_, rfl⟩
  · wram_exec [writeOutput, h0, h1, hp, he, hword, hf₁, hf₂, hf₃, hn]
    simp [y, tape, Data.set, Data.write, Function.update_idem, Nat.add_assoc]
  · constructor
    · intro j hj
      by_cases heq : j = index
      · subst j
        change Function.update ((x.set outputPtr (a + 3)).regs)
          (queryBank index) (i + 1) (queryBank index) = i + 1
        rw [Function.update_self]
      · have hn : queryBank j ≠ queryBank index := fun e => heq (queryBank.injective e)
        have hprev := h.1 j hj
        have hnew : (outputInitial n r s src (i + 1) y.mem).regs j =
            (outputInitial n r s src i x.mem).regs j := by
          fin_cases j <;> first
          | exact (heq rfl).elim
          | rfl
        rw [hnew, ← hprev]
        simp only [y, Data.set_regs, Function.update_of_ne hn,
          Function.update_of_ne (Ne.symm (banks_ne 0 j))]
    · funext j
      have hj := congrFun h.2 j
      change x.regs (writeBank j) = outputTail target count i j at hj
      change y.regs (writeBank j) = outputTail target count (i + 1) j
      simp only [y, Data.set_regs, Function.update_of_ne (banks_ne j index)]
      by_cases heq : j = 0
      · subst j
        rw [Function.update_self]
        change a + 3 = target + 3 * (i + 1)
        dsimp [a]
        omega
      · rw [Function.update_of_ne (fun e => heq (writeBank.injective e)), hj]
        fin_cases j <;> first
        | exact (heq rfl).elim
        | rfl

private theorem query_preserves_tail (y : Data 13) (x : Data 17) (j : Fin 4) :
    (y.extend queryBank x).regs (writeBank j) = x.regs (writeBank j) :=
  Data.extend_castLE_regs_of_le (hrs := by decide) y x _ (Nat.le_add_right _ _)

/-- Emit a suffix of the designated output rows with the original global wire indices.
Only the suffix's physical words change. -/
theorem outputRowsSuffix_exec {k r : ℕ} (w n src target start : ℕ) (key : Fin k → Fin r) (up : Bool)
    (mem : ℕ → ℕ)
    (ht : ∀ j < 2 + (r + r), mem (src + 3 * j) = (comparator key up).code.2[j]?.getD 0)
    (hstart : start ≤ n * 2 + (n + n) * r)
    (hsep : src + 3 * (2 + (r + r)) ≤ target)
    (ha : Fits w (target + 3 * (n * 2 + (n + n) * r)))
    (hw : Fits w ((n + n) * r + (bitonicSortTraceCircuit.layer key n up).size)) :
    let layer := bitonicSortTraceCircuit.layer key n up
    let count := n * 2 + (n + n) * r
    ∃ y, ExecWithin w outputRowsCode
        (outputRowsSuffixInitial n r (comparator key up).size src target count start mem)
        y (35 * (count - start) + 2) ∧
      (∀ (i : Fin count) (j : Fin 3), start ≤ i.val →
        y.mem (target + 3 * i.val + j.val) =
          (graphDescription layer.code).1[3 * (layer.size + i.val) + j.val]?.getD 0) ∧
      ∀ a, a < target + 3 * start ∨ target + 3 * count ≤ a → y.mem a = mem a := by
  intro layer count
  let s := (comparator key up).size
  have hs : Fits w (src + 3 * (2 + (r + r))) := ha.of_le (by omega)
  have hc : Fits w count := ha.of_le (Nat.le_add_left_of_le (by omega))
  have aux (d i : ℕ) (x : Data 17) (hd : i + d = count)
      (hx : OutputAt n r s src target count i x) (hm : ∀ a < target, x.mem a = mem a) :
      ∃ y, ExecWithin w outputRowsCode x y (35 * d + 2) ∧
        (∀ (j : Fin count) (col : Fin 3), i ≤ j.val →
          y.mem (target + 3 * j.val + col.val) =
            (graphDescription layer.code).1[3 * (layer.size + j.val) + col.val]?.getD 0) ∧
        ∀ a, a < target + 3 * i ∨ target + 3 * count ≤ a → y.mem a = x.mem a := by
    induction d generalizing i x with
    | zero =>
      have hreg : x.regs (queryBank index) = i := hx.1 index (by decide)
      have hlimit : x.regs limit = count := congrFun hx.2 1
      have hguard : ¬ (Cond.lt (queryBank index) limit).Holds x := by
        simp only [Cond.Holds, hreg, hlimit]
        omega
      exact ⟨x, (Exec.loop_exit hguard).within, fun j _ hj => by have := j.isLt; omega,
        fun _ _ => rfl⟩
    | succ d ih =>
      have hreg : x.regs (queryBank index) = i := hx.1 index (by decide)
      have hlimit : x.regs limit = count := congrFun hx.2 1
      have hlt : i < count := by omega
      let t : Fin count := ⟨i, hlt⟩
      let q := outputInitial n r s src i x.mem
      let u := q.extend queryBank x
      have hreset : Exec w resetQuery x u 4 := resetQuery_exec w n r s src target count i x hx
      have hsource (j : ℕ) (hj : j < 2 + (r + r)) :
          x.mem (src + 3 * j) = (comparator key up).code.2[j]?.getD 0 :=
        (hm _ (by omega)).trans (ht j hj)
      obtain ⟨b, hb, hword, hregs, hmem⟩ := outputCode_exec w n src key up t x.mem
        hsource hs hc hw
      let z := b.extend queryBank u
      have hquery : ExecWithin w (outputCode.rename queryBank) u z 22 :=
        ExecWithin.rename queryBank.injective (by
          have hcomap : u.comap queryBank = q := by
            ext j : 2
            · exact queryBank.injective.extend_apply ..
            · rfl
          rw [hcomap]
          exact hb)
      have hz : OutputAt n r s src target count i z := by
        constructor
        · intro j hj
          exact (queryBank.injective.extend_apply ..).trans (hregs j hj)
        · funext j
          exact (query_preserves_tail b u j).trans
            ((query_preserves_tail q x j).trans (congrFun hx.2 j))
      have hZ : z.mem = x.mem := hmem
      let a := target + 3 * i
      let v := (layer.outputs t).toNat
      have hv : z.regs (queryBank result) = v := by
        exact (queryBank.injective.extend_apply ..).trans
          (hword.trans (normalizedOutput layer t 1))
      obtain ⟨u', hu', huAt, huMem⟩ := outputWrite_exec w n r s src target count i v z hz
        hlt hv hc ha
      change u'.mem =
        Function.update (Function.update (Function.update z.mem a 1) (a + 1) v)
          (a + 2) 0 at huMem
      have huTape (p : ℕ) (hn : p ≠ a) (h₁ : p ≠ a + 1) (h₂ : p ≠ a + 2) :
          u'.mem p = x.mem p := by
        rw [huMem, Function.update_of_ne h₂, Function.update_of_ne h₁,
          Function.update_of_ne hn, hZ]
      have hbelow (p : ℕ) (hp : p < target) : u'.mem p = mem p :=
        (huTape p (by dsimp [a]; omega) (by dsimp [a]; omega) (by dsimp [a]; omega)).trans
          (hm p hp)
      obtain ⟨y, hy, hyrow, hyframe⟩ := ih (i + 1) u' (by omega) huAt hbelow
      have hguard : (Cond.lt (queryBank index) limit).Holds x := by
        simpa only [Cond.Holds, hreg, hlimit] using hlt
      have he : ExecWithin w outputBody x u' 33 := hreset.within.seq (hquery.seq hu'.within)
      refine ⟨y, ?_, ?_, ?_⟩
      · rw [show 35 * (d + 1) + 2 = 33 + (35 * d + 2) + 2 by omega]
        exact ExecWithin.loop_iter hguard he hy
      · intro j col hj
        by_cases heq : j.val = i
        · have he : j = t := Fin.ext heq
          subst j
          rw [hyframe _ (.inl (by have := col.isLt; dsimp [t]; omega)),
            normalizedOutput layer t col]
          have he : target + 3 * t.val + col.val = a + col.val := rfl
          rw [he]
          fin_cases col <;> simp [huMem, Function.update, v]
        · exact hyrow j col (by omega)
      · intro p hp
        have h' : p < target + 3 * (i + 1) ∨ target + 3 * count ≤ p :=
          hp.imp (by omega) id
        rw [hyframe p h', huTape p]
        all_goals rcases hp with h | h <;> dsimp [a] <;> omega
  have hinit : OutputAt n r s src target count start
      (outputRowsSuffixInitial n r s src target count start mem) := by
    exact ⟨fun j _ => Fin.append_left _ _ j, funext fun j => Fin.append_right _ _ j⟩
  exact aux (count - start) start _ (Nat.add_sub_of_le hstart) hinit (fun _ _ => rfl)

/-- Emit every designated-output row from the same local template as the native gate pass. -/
theorem outputRowsCode_exec {k r : ℕ} (w n src target : ℕ) (key : Fin k → Fin r) (up : Bool)
    (mem : ℕ → ℕ)
    (ht : ∀ j < 2 + (r + r), mem (src + 3 * j) = (comparator key up).code.2[j]?.getD 0)
    (hsep : src + 3 * (2 + (r + r)) ≤ target)
    (ha : Fits w (target + 3 * (n * 2 + (n + n) * r)))
    (hw : Fits w ((n + n) * r + (bitonicSortTraceCircuit.layer key n up).size)) :
    let layer := bitonicSortTraceCircuit.layer key n up
    let count := n * 2 + (n + n) * r
    ∃ y, ExecWithin w outputRowsCode
        (outputRowsInitial n r (comparator key up).size src target count mem) y (35 * count + 2) ∧
      (∀ (i : Fin count) (j : Fin 3), y.mem (target + 3 * i.val + j.val) =
        (graphDescription layer.code).1[3 * (layer.size + i.val) + j.val]?.getD 0) ∧
      ∀ a, a < target ∨ target + 3 * count ≤ a → y.mem a = mem a := by
  intro layer count
  obtain ⟨y, hy, hrow, hframe⟩ := outputRowsSuffix_exec w n src target 0 key up mem ht
    (Nat.zero_le _) hsep ha hw
  exact ⟨y, by simpa only [outputRowsInitial, Nat.sub_zero] using hy,
    fun i j => hrow i j (Nat.zero_le _),
    fun a h => hframe a (by simpa only [Nat.mul_zero, Nat.add_zero] using h)⟩

private abbrev gatesBank : Fin 43 ↪ Fin 60 := Fin.castAddEmb 17
private abbrev outputsBank : Fin 17 ↪ Fin 60 := Fin.natAddEmb 43

/-- Produce both normalized circuit tapes including the padded output rows. -/
def descriptionCode : Code .exact 60 :=
  .seq (code.rename gatesBank) (outputRowsCode.rename outputsBank)

/-- Set the complete layer's gate and output writers to use the same local template. -/
def descriptionInitial (L : Layout) (n r : ℕ) (mem : ℕ → ℕ) : Data 60 :=
  ⟨Fin.append (initial L n r mem).regs
    (outputRowsInitial n r L.gates (L.sourceRows + 3 * L.gates + 1)
      (L.targetRows + 3 * (n * L.gates)) (n * 2 + (n + n) * r) mem).regs, mem⟩

/-- One fixed native program produces the exact normalized description of a complete
traced Batcher layer from a single local comparator template. -/
theorem descriptionCode_exec {k r : ℕ} (w n : ℕ) (key : Fin k → Fin r) (up : Bool)
    (L : Layout) (mem : ℕ → ℕ)
    (ht : DescriptionImage (comparator key up) L.sourceRows L.sourceOps mem)
    (hin : L.inputs = r + r) (hg : L.gates = (comparator key up).size)
    (hf : L.frontier = (n + n) * r)
    (hrows : L.sourceRows + (graphDescription (comparator key up).code).1.length + 1 ≤ L.feed)
    (hops : L.sourceOps + L.gates ≤ L.feed)
    (hfeed : L.feed + (r + r) ≤ L.targetRows)
    (hsep : L.targetRows + 3 * (n * L.gates + (n * 2 + (n + n) * r)) ≤ L.targetOps)
    (ha : Fits w (L.targetOps + n * L.gates)) (hn : Fits w n)
    (hl : Fits w (r + r + (comparator key up).size))
    (hw : Fits w ((n + n) * r + (bitonicSortTraceCircuit.layer key n up).size)) :
    let layer := bitonicSortTraceCircuit.layer key n up
    ∃ y, ExecWithin w descriptionCode (descriptionInitial L n r mem) y
          (n * (33 * L.gates + 12 * r + 41) + 35 * (n * 2 + (n + n) * r) + 4) ∧
      DescriptionImage layer L.targetRows L.targetOps y.mem ∧
      ∀ a, (a < L.feed ∨ L.feed + (r + r) ≤ a) →
        (a < L.targetRows ∨
          L.targetRows + 3 * (n * L.gates + (n * 2 + (n + n) * r)) ≤ a) →
        (a < L.targetOps ∨ L.targetOps + n * L.gates ≤ a) → y.mem a = mem a := by
  intro layer
  let c := comparator key up
  change L.gates = c.size at hg
  let count := n * 2 + (n + n) * r
  let src := L.sourceRows + 3 * L.gates + 1
  let dst := L.targetRows + 3 * (n * L.gates)
  let x := descriptionInitial L n r mem
  have hlg : layer.size = n * L.gates := by rw [hg]; exact layer_size key n up
  obtain ⟨u, hu, hurow, huop, humem⟩ := code_exec w n key up L mem ht hin hg hf
    (by omega) hops hfeed (by omega) ha hn hl hw
  have hsource : src + 3 * (2 + (r + r)) ≤ L.feed := by
    rw [(graphDescription_lengths c).1] at hrows
    dsimp only [src]
    omega
  have ht' (j : ℕ) (hj : j < 2 + (r + r)) : u.mem (src + 3 * j) = c.code.2[j]?.getD 0 :=
    (humem _ (.inl (by omega)) (.inl (by omega)) (.inl (by omega))).trans
      (by simpa only [src, hg] using outputSource key up ht j hj)
  have hd : Fits w (dst + 3 * count) := ha.of_le (by
    change L.targetRows + 3 * (n * L.gates) + 3 * count ≤ L.targetOps + n * L.gates
    omega)
  obtain ⟨v, hv, hvrow, hvmem⟩ := outputRowsCode_exec w n src dst key up u.mem ht'
    (by change _ ≤ L.targetRows + 3 * (n * L.gates); omega) hd hw
  let z := u.extend gatesBank x
  let y := v.extend outputsBank z
  have hz : x.comap gatesBank = initial L n r mem := by
    ext j : 2
    · exact Fin.append_left _ _ j
    · simp [x, descriptionInitial, initial, Data.comap]
  have hx : z.comap outputsBank = outputRowsInitial n r c.size src dst count u.mem := by
    ext j : 2
    · change z.regs (outputsBank j) = _
      have hkeep : z.regs (outputsBank j) = x.regs (outputsBank j) :=
        Data.extend_castLE_regs_of_le (hrs := by decide) u x _ (Nat.le_add_right _ _)
      rw [hkeep, ← hg]
      exact Fin.append_right _ _ j
    · rfl
  have hA : ExecWithin w (code.rename gatesBank) x z
      (n * (33 * L.gates + 12 * r + 41) + 2) :=
    ExecWithin.rename gatesBank.injective (by rw [hz]; exact hu)
  have hB : ExecWithin w (outputRowsCode.rename outputsBank) z y (35 * count + 2) :=
    ExecWithin.rename outputsBank.injective (by rw [hx]; exact hv)
  refine ⟨y, (hA.seq hB).mono (by change _ ≤ _ + 35 * count + 4; omega), ⟨?_, ?_⟩, ?_⟩
  · intro j hj
    rw [(graphDescription_lengths layer).1] at hj
    let g := j / 3
    let col : Fin 3 := ⟨j % 3, Nat.mod_lt _ (by decide)⟩
    have heq : j = 3 * g + col.val := by dsimp only [g, col]; omega
    change v.mem _ = _
    by_cases hg' : g < layer.size
    · let row : Fin layer.size := ⟨g, hg'⟩
      have hd' : L.targetRows + 3 * g + col.val < dst := by
        have := col.isLt
        dsimp only [dst]
        omega
      rw [heq, ← Nat.add_assoc, hvmem _ (.inl hd')]
      exact hurow row col
    · have hcount : g - layer.size < count := by omega
      let out : Fin count := ⟨g - layer.size, hcount⟩
      have hidx : layer.size + out.val = g := by dsimp only [out]; omega
      rw [heq]
      have hadd : L.targetRows + (3 * g + col.val) = dst + 3 * out.val + col.val := by
        dsimp only [dst]
        omega
      rw [hadd, hvrow out col, hidx]
  · intro j hj
    change v.mem _ = _
    rw [hvmem _ (.inr (by dsimp only [dst]; omega))]
    exact huop ⟨j, hj⟩
  · intro a hfa hra hoa
    change v.mem a = mem a
    have hm₀ : a < dst ∨ dst + 3 * count ≤ a := by
      dsimp only [dst]
      exact hra.imp (by omega) (by omega)
    have hm₁ : a < L.targetRows ∨ L.targetRows + 3 * (n * L.gates) ≤ a :=
      hra.imp_right (by omega)
    exact (hvmem a hm₀).trans (humem a hfa hm₁ hoa)

end Cslib.WordRAM.RegisterTrace.Compiler.PairSweep.DescriptorRelocation.BatcherLayer
