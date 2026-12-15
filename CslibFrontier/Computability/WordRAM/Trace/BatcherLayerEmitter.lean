/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.BatcherDescriptor
import all CslibFrontier.Computability.WordRAM.Trace.BatcherDescriptor
import all CslibFrontier.Computability.WordRAM.Trace.BatcherFeed
import all CslibFrontier.Computability.WordRAM.Trace.DescriptorRelocation
import CslibFrontier.Computability.WordRAM.RegisterFrame
import all CslibFrontier.Computability.Circuit.Boolean.Sorting

/-!
# One native descriptor pass for a complete Batcher comparison layer
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.PairSweep.DescriptorRelocation.BatcherLayer

open Circuits Circuits.Boolean

private abbrev work : Fin 27 ↪ Fin 43 := Fin.castAddEmb 16
private abbrev rest : Fin 16 ↪ Fin 43 := Fin.natAddEmb 27
private abbrev remain := rest 0
private abbrev width := rest 1
private abbrev lowStart := rest 2
private abbrev highStart := rest 3
private abbrev sourceRows := rest 4
private abbrev sourceOps := rest 5
private abbrev feed := rest 6
private abbrev targetRows := rest 7
private abbrev targetOps := rest 8
private abbrev frontier := rest 9
private abbrev count := rest 10
private abbrev rowStride := rest 11
private abbrev doubleWidth := rest 12
private abbrev zero := rest 13
private abbrev one := rest 14
private abbrev three := rest 15

private def prepare : Code .exact 43 :=
  .seq (.op (.copy (work 0) feed)) <|
  .seq (.op (.copy (work 1) lowStart)) <|
  .seq (.op (.copy (work 2) width)) <|
  .seq (.op (.copy (work 3) zero)) <|
  .seq (.op (.copy (work 4) one)) <|
  .seq (.op (.exactBin .add (work 5) feed width)) <|
  .seq (.op (.copy (work 6) highStart)) <|
  .seq (.op (.copy (work 7) width)) <|
  .seq (.op (.copy (work 8) zero)) <|
  .seq (.op (.copy (work 9) one)) <|
  .seq (.op (.copy (work 10) sourceRows)) <|
  .seq (.op (.copy (work 11) targetRows)) <|
  .seq (.op (.copy (work 12) sourceOps)) <|
  .seq (.op (.copy (work 13) targetOps)) <|
  .seq (.op (.copy (work 14) feed)) <|
  .seq (.op (.copy (work 15) doubleWidth)) <|
  .seq (.op (.copy (work 16) frontier)) <|
  .seq (.op (.copy (work 17) count)) <|
  .seq (.op (.copy (work 18) zero)) <|
  .seq (.op (.copy (work 19) one)) <|
  .seq (.op (.copy (work 20) three)) <|
  .seq (.op (.copy (work 21) zero)) <|
  .seq (.op (.copy (work 22) zero)) <|
  .seq (.op (.copy (work 23) zero)) <|
  .seq (.op (.copy (work 24) zero)) <|
  .seq (.op (.copy (work 25) zero)) (.op (.copy (work 26) zero))

private def advance : Code .exact 43 :=
  .seq (.op (.exactBin .add lowStart lowStart width)) <|
  .seq (.op (.exactBin .add highStart highStart width)) <|
  .seq (.op (.exactBin .add targetRows targetRows rowStride)) <|
  .seq (.op (.exactBin .add targetOps targetOps count)) <|
  .seq (.op (.exactBin .add frontier frontier count)) (.op (.exactBin .sub remain remain one))

/-- Emit every comparator of a Batcher layer by reusing the local template and one feed tape. -/
def code : Code .exact 43 :=
  .loop (.lt zero remain) (.seq prepare (.seq (pairCode.rename work) advance))

private def place (base : Layout) (i : ℕ) : Layout :=
  { base with targetRows := base.targetRows + 3 * (i * base.gates)
              targetOps := base.targetOps + i * base.gates
              frontier := base.frontier + i * base.gates }

private def tail (base : Layout) (n r i : ℕ) : Fin 16 → ℕ :=
  let l := place base i
  ![n - i, r, i * r, (n + i) * r, l.sourceRows, l.sourceOps, l.feed,
    l.targetRows, l.targetOps, l.frontier, l.gates, 3 * l.gates, l.inputs, 0, 1, 3]

/-- Start the native layer at the first pair, with scalar parameters and reusable scratch. -/
def initial (base : Layout) (n r : ℕ) (mem : ℕ → ℕ) : Data 43 :=
  ⟨Fin.append (fun _ : Fin 27 => 0) (tail base n r 0), mem⟩

private def At (base : Layout) (n r i : ℕ) (x : Data 43) : Prop :=
  x.regs ∘ rest = tail base n r i

private theorem reg {base : Layout} {n r i : ℕ} {x : Data 43} (h : At base n r i x)
    (j : Fin 16) : x.regs (rest j) = tail base n r i j := congrFun h j

private theorem keep_tail {base : Layout} {n r i : ℕ} {x : Data 43} (y : Data 27)
    (h : At base n r i x) : At base n r i (y.extend work x) := by
  funext j
  have hj : 27 ≤ (rest j).val := Nat.le_add_right _ _
  exact (Data.extend_castLE_regs_of_le (hrs := by decide) y x (rest j) hj).trans (reg h j)

private theorem prepare_exec (w : ℕ) (base : Layout) (n r i : ℕ) (x : Data 43)
    (h : At base n r i x) (hi : i < n) (hf : Fits w (base.feed + r)) :
    let l := place base i
    let p : Fin n := ⟨i, hi⟩
    Exec w prepare x ((pairInitial p r l x.mem).extend work x) 27 := by
  intro l p
  have ha : x.regs width = r := reg h 1
  have hb : x.regs lowStart = i * r := reg h 2
  have hc : x.regs highStart = (n + i) * r := reg h 3
  have hd : x.regs sourceRows = l.sourceRows := reg h 4
  have he : x.regs sourceOps = l.sourceOps := reg h 5
  have hfeed : x.regs feed = base.feed := reg h 6
  have ht : x.regs targetRows = l.targetRows := reg h 7
  have ho : x.regs targetOps = l.targetOps := reg h 8
  have hfront : x.regs frontier = l.frontier := reg h 9
  have hs : x.regs count = l.gates := reg h 10
  have hw : x.regs doubleWidth = l.inputs := reg h 12
  have h0 : x.regs zero = 0 := reg h 13
  have h1 : x.regs one = 1 := reg h 14
  have h3 : x.regs three = 3 := reg h 15
  refine WP.Exact.exec ?_
  wram_exec [prepare, ha, hb, hc, hd, he, hfeed, ht, ho, hfront, hs, hw, h0, h1, h3, hf]
  ext j : 2
  · let y := pairInitial p r l x.mem
    refine Fin.addCases (m := 27) (n := 16) (fun k => ?_) (fun k => ?_) j
    · change _ = (y.extend work x).regs (work k)
      rw [show (y.extend work x).regs (work k) = y.regs k from work.injective.extend_apply ..]
      fin_cases k <;> rfl
    · have hk : 27 ≤ (rest k).val := Nat.le_add_right _ _
      change _ = (y.extend work x).regs (rest k)
      have hs : (y.extend work x).regs (rest k) = x.regs (rest k) :=
        Data.extend_castLE_regs_of_le (hrs := by decide) y x (rest k) hk
      rw [hs]
      fin_cases k <;> rfl
  · rfl

private theorem advance_exec (w : ℕ) (base : Layout) (n r i : ℕ) (x : Data 43)
    (h : At base n r i x) (hi : i < n) (hn : Fits w n)
    (hdata : Fits w ((n + n) * r)) (hwire : Fits w (base.frontier + n * base.gates))
    (haddr : Fits w (base.targetOps + n * base.gates))
    (hdisjoint : base.targetRows + 3 * (n * base.gates) ≤ base.targetOps) :
    ∃ y, Exec w advance x y 6 ∧ At base n r (i + 1) y ∧ y.mem = x.mem := by
  have ha : x.regs width = r := reg h 1
  have hb : x.regs lowStart = i * r := reg h 2
  have hc : x.regs highStart = (n + i) * r := reg h 3
  have ht : x.regs targetRows = base.targetRows + 3 * (i * base.gates) := reg h 7
  have hop : x.regs targetOps = base.targetOps + i * base.gates := reg h 8
  have hw : x.regs frontier = base.frontier + i * base.gates := reg h 9
  have hs : x.regs count = base.gates := reg h 10
  have hstride : x.regs rowStride = 3 * base.gates := reg h 11
  have hr : x.regs remain = n - i := reg h 0
  have h1 : x.regs one = 1 := reg h 14
  have hdlo : Fits w (i * r + r) := hdata.of_le (by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ (by omega))
  have hdhi : Fits w ((n + i) * r + r) := hdata.of_le (by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ (by omega))
  have hsize : i * base.gates + base.gates ≤ n * base.gates := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ hi
  have hf₀ : Fits w (base.targetRows + 3 * (i * base.gates) + 3 * base.gates) :=
    haddr.of_le (by omega)
  have hf₁ : Fits w (base.targetOps + i * base.gates + base.gates) := haddr.of_le (by omega)
  have hf₂ : Fits w (base.frontier + i * base.gates + base.gates) := hwire.of_le (by omega)
  have hf₃ : Fits w (n - i - 1) := hn.of_le (by omega)
  have hpos : 1 ≤ n - i := by omega
  let y := (((((x.set lowStart (i * r + r)).set highStart ((n + i) * r + r)).set
    targetRows (base.targetRows + 3 * (i * base.gates) + 3 * base.gates)).set
    targetOps (base.targetOps + i * base.gates + base.gates)).set
    frontier (base.frontier + i * base.gates + base.gates)).set remain (n - i - 1)
  refine ⟨y, WP.Exact.exec ?_, ?_, rfl⟩
  · wram_exec [advance, ha, hb, hc, ht, hop, hw, hs, hstride, hr, h1,
      hdlo, hdhi, hf₀, hf₁, hf₂, hf₃, hpos]
    rfl
  · funext j
    have hp := reg h j
    fin_cases j <;>
      simp [tail, place, y, Function.comp_apply, Fin.ext_iff, Function.update,
        Data.set, Nat.add_mul] at hp ⊢ <;> omega

/-- One fixed native code emits every gate and opcode of the actual Batcher layer. It reads
one local comparator template and reuses the same feed table for all pair ordinals. -/
theorem code_exec {k r : ℕ} (w n : ℕ) (key : Fin k → Fin r) (up : Bool)
    (base : Layout) (mem : ℕ → ℕ)
    (himage : DescriptionImage (comparator key up) base.sourceRows base.sourceOps mem)
    (hin : base.inputs = r + r) (hg : base.gates = (comparator key up).size)
    (hfront : base.frontier = (n + n) * r)
    (hbeforeRows : base.sourceRows + (graphDescription (comparator key up).code).1.length ≤
      base.feed)
    (hbeforeOps : base.sourceOps + base.gates ≤ base.feed)
    (hfeed : base.feed + (r + r) ≤ base.targetRows)
    (hdisjoint : base.targetRows + 3 * (n * base.gates) ≤ base.targetOps)
    (haddr : Fits w (base.targetOps + n * base.gates)) (hn : Fits w n)
    (hlocal : Fits w (r + r + (comparator key up).size))
    (hresult : Fits w ((n + n) * r + (bitonicSortTraceCircuit.layer key n up).size)) :
    let layer := bitonicSortTraceCircuit.layer key n up
    ∃ y, ExecWithin w code (initial base n r mem) y
        (n * (33 * base.gates + 12 * r + 41) + 2) ∧
      (∀ (i : Fin layer.size) (j : Fin 3),
        y.mem (base.targetRows + 3 * i.val + j.val) =
          (graphDescription layer.code).1[3 * i.val + j.val]?.getD 0) ∧
      (∀ i : Fin layer.size,
        y.mem (base.targetOps + i.val) = (graphDescription layer.code).2[i.val]?.getD 0) ∧
      ∀ a, (a < base.feed ∨ base.feed + (r + r) ≤ a) →
        (a < base.targetRows ∨ base.targetRows + 3 * (n * base.gates) ≤ a) →
        (a < base.targetOps ∨ base.targetOps + n * base.gates ≤ a) → y.mem a = mem a := by
  intro layer
  let c := comparator key up
  have hg' : base.gates = c.size := hg
  have hbeforeRows' : base.sourceRows + (graphDescription c.code).1.length ≤ base.feed :=
    hbeforeRows
  have hs : layer.size = n * base.gates := by rw [hg']; exact layer_size key n up
  have hsource : base.sourceRows + 3 * base.gates ≤ base.feed := by
    rw [(graphDescription_lengths c).1] at hbeforeRows'
    omega
  have hw : Fits w (base.frontier + n * base.gates) := by
    rw [hfront, ← hs]
    exact hresult
  have hdata : Fits w ((n + n) * r) := hresult.of_le (Nat.le_add_right ..)
  let cost := 33 * base.gates + 12 * r + 41
  let word (p : Fin n) (g : Fin c.size) : ℕ := p.val * base.gates + g.val
  have loop (k i : ℕ) (x : Data 43) (hi : i + k = n) (hx : At base n r i x)
      (hm : ∀ a < base.feed, x.mem a = mem a) :
      ∃ y, ExecWithin w code x y (k * cost + 2) ∧
        (∀ (p : Fin n) (g : Fin c.size) (j : Fin 3), i ≤ p.val →
          y.mem (base.targetRows + 3 * word p g + j.val) =
            (graphDescription layer.code).1[3 * word p g + j.val]?.getD 0) ∧
        (∀ (p : Fin n) (g : Fin c.size), i ≤ p.val →
          y.mem (base.targetOps + word p g) =
            (graphDescription layer.code).2[word p g]?.getD 0) ∧
        ∀ a, (a < base.feed ∨ base.feed + (r + r) ≤ a) →
          (a < base.targetRows + 3 * (i * base.gates) ∨
            base.targetRows + 3 * (n * base.gates) ≤ a) →
          (a < base.targetOps + i * base.gates ∨ base.targetOps + n * base.gates ≤ a) →
          y.mem a = x.mem a := by
    induction k generalizing i x with
    | zero =>
      have h0 : x.regs zero = 0 := reg hx 13
      have hn0 : x.regs remain = 0 := by
        have h : x.regs remain = n - i := reg hx 0
        omega
      refine ⟨x, ?_, ?_, ?_, fun _ _ _ _ => rfl⟩
      · have hc : ¬ (Cond.lt zero remain).Holds x := by simp [Cond.Holds, h0, hn0]
        simpa only [code, Nat.zero_mul, Nat.zero_add] using
          (Exec.loop_exit (w := w) (body := .seq prepare (.seq (pairCode.rename work) advance))
            hc).within
      · intro p _ _ hp
        have := p.isLt
        omega
      · intro p _ hp
        have := p.isLt
        omega
    | succ k ih =>
      have hlt : i < n := by omega
      have hnextMul : (i + 1) * base.gates = i * base.gates + base.gates :=
        Nat.succ_mul i base.gates
      let p : Fin n := ⟨i, hlt⟩
      let l := place base i
      let u := pairInitial p r l x.mem
      let a := u.extend work x
      have hsuc : i * base.gates + base.gates ≤ n * base.gates := by
        rw [← Nat.succ_mul]
        exact Nat.mul_le_mul_right _ hlt
      have hltMul (j : ℕ) (hj : i + 1 ≤ j) :
          i * base.gates + base.gates ≤ j * base.gates := by
        rw [← Nat.succ_mul]
        exact Nat.mul_le_mul_right _ hj
      have hf : Fits w (base.feed + r) := haddr.of_le (by omega)
      have hA : Exec w prepare x a 27 := prepare_exec w base n r i x hx hlt hf
      have htemplate : DescriptionImage c l.sourceRows l.sourceOps x.mem := by
        constructor
        · intro j hj
          change j < (graphDescription c.code).1.length at hj
          exact (hm _ (by change base.sourceRows + j < base.feed; omega)).trans
            (himage.rows _ hj)
        · intro j hj
          exact (hm _ (by change base.sourceOps + j < base.feed; omega)).trans
            (himage.opcodes _ hj)
      have hLsep : Separated l := by
        constructor
        · change base.sourceRows + 3 * base.gates ≤ base.targetRows + 3 * (i * base.gates)
          omega
        · change base.sourceOps + base.gates ≤ base.targetRows + 3 * (i * base.gates)
          omega
        · change base.feed + base.inputs ≤ base.targetRows + 3 * (i * base.gates)
          rw [hin]
          omega
        · change base.targetRows + 3 * (i * base.gates) + 3 * base.gates ≤
            base.targetOps + i * base.gates
          omega
      have hLaddr : Fits w (l.targetOps + l.gates) := haddr.of_le (by
        change base.targetOps + i * base.gates + base.gates ≤ _
        omega)
      obtain ⟨v, hv, hrows, hops, hframe⟩ := pairCode_exec w n key up p l x.mem htemplate
        hin hg (by change base.frontier + i * base.gates = _; rw [hfront, hg]) hbeforeRows
        hbeforeOps hLsep hLaddr hlocal hresult
      have hAc : a.comap work = u := Data.comap_extend work.injective u x
      have hB : ExecWithin w (pairCode.rename work) a (v.extend work a)
          (33 * c.size + 12 * r + 6) :=
        ExecWithin.rename work.injective (by rw [hAc]; exact hv)
      have hstay : At base n r i (v.extend work a) := keep_tail v (keep_tail u hx)
      obtain ⟨next, he, hnext, hmem⟩ := advance_exec w base n r i (v.extend work a) hstay
        hlt hn hdata hw haddr hdisjoint
      have hm' : next.mem = v.mem := hmem
      have hm'' (b : ℕ) (hb : b < base.feed) : next.mem b = mem b := by
        rw [hm']
        have hr' : b < l.targetRows := by
          change b < base.targetRows + 3 * (i * base.gates)
          omega
        have ho' : b < l.targetOps := by
          change b < base.targetOps + i * base.gates
          omega
        exact (hframe b (Or.inl hb) (Or.inl hr') (Or.inl ho')).trans (hm b hb)
      obtain ⟨y, hy, hyRows, hyOps, hyFrame⟩ := ih (i + 1) next (by omega) hnext hm''
      have h0 : x.regs zero = 0 := reg hx 13
      have hrem : x.regs remain = n - i := reg hx 0
      have hguard : (Cond.lt zero remain).Holds x := by
        simp only [Cond.Holds, h0, hrem]
        omega
      refine ⟨y, ?_, ?_, ?_, ?_⟩
      · have hcode := ExecWithin.loop_iter hguard
          (hA.within.seq (hB.seq he.within)) hy
        apply hcode.mono
        simp only [cost, hg', Nat.succ_mul]
        omega
      · intro q g j hq
        by_cases heq : q.val = i
        · obtain rfl : q = p := Fin.ext heq
          have hj := j.isLt
          have hgi : g.val < base.gates := by rw [hg']; exact g.isLt
          have hf' : base.feed + (r + r) ≤ base.targetRows + 3 * word p g + j.val :=
            hfeed.trans (by omega)
          have hrow' : base.targetRows + 3 * word p g + j.val <
              base.targetRows + 3 * ((i + 1) * base.gates) := by
            dsimp only [word, p]
            rw [hnextMul]
            omega
          have hop' : base.targetRows + 3 * word p g + j.val <
              base.targetOps + (i + 1) * base.gates := by
            have := hltMul n (by omega)
            rw [hnextMul]
            dsimp only [word, p]
            omega
          rw [hyFrame _ (Or.inr hf') (Or.inl hrow') (Or.inl hop'), hm']
          simpa only [word, place, l, hg', Nat.mul_add, Nat.add_assoc] using hrows g j
        · exact hyRows q g j (by omega)
      · intro q g hq
        by_cases heq : q.val = i
        · obtain rfl : q = p := Fin.ext heq
          have hgi : g.val < base.gates := by rw [hg']; exact g.isLt
          have hf' : base.feed + (r + r) ≤ base.targetOps + word p g := by omega
          have hr' : base.targetRows + 3 * (n * base.gates) ≤ base.targetOps + word p g := by
            exact hdisjoint.trans (Nat.le_add_right ..)
          have ho' : base.targetOps + word p g < base.targetOps + (i + 1) * base.gates := by
            dsimp only [word, p]
            rw [hnextMul]
            omega
          rw [hyFrame _ (Or.inr hf') (Or.inr hr') (Or.inl ho'), hm']
          simpa only [word, place, l, hg', Nat.add_assoc] using hops g
        · exact hyOps q g (by omega)
      · intro q hf hrow hop
        rw [hyFrame _ hf (hrow.imp_left (by rw [hnextMul]; omega))
          (hop.imp_left (by rw [hnextMul]; omega)), hm']
        apply hframe q hf
        · change q < base.targetRows + 3 * (i * base.gates) ∨
            base.targetRows + 3 * (i * base.gates) + 3 * base.gates ≤ q
          exact hrow.imp_right (by omega)
        · change q < base.targetOps + i * base.gates ∨
            base.targetOps + i * base.gates + base.gates ≤ q
          exact hop.imp_right (by omega)
  have hinit : At base n r 0 (initial base n r mem) := by
    funext j
    exact Fin.append_right (fun _ : Fin 27 => 0) (tail base n r 0) j
  obtain ⟨y, hy, hrows, hops, hm⟩ := loop n 0 (initial base n r mem) (by omega) hinit
    (fun _ _ => rfl)
  have whole (i : Fin layer.size) :
      ∃ (p : Fin n) (g : Fin c.size), word p g = i.val := by
    let placed := Fin.cast (by rw [hs, hg']) i
    obtain ⟨⟨p, g⟩, h⟩ := finProdFinEquiv.surjective placed
    refine ⟨p, g, ?_⟩
    simpa only [word, finProdFinEquiv_apply_val, placed, Fin.val_cast, hg',
      Nat.add_comm, Nat.mul_comm] using congrArg Fin.val h
  refine ⟨y, hy, ?_, ?_, ?_⟩
  · intro i j
    obtain ⟨p, g, hp⟩ := whole i
    rw [← hp]
    exact hrows p g j (Nat.zero_le _)
  · intro i
    obtain ⟨p, g, hp⟩ := whole i
    rw [← hp]
    exact hops p g (Nat.zero_le _)
  · intro a hf hr ho
    exact hm a hf (by simpa only [Nat.zero_mul, Nat.mul_zero, Nat.add_zero] using hr)
      (by simpa only [Nat.zero_mul, Nat.add_zero] using ho)

/-- The fixed local comparator uses a linear number of gates in its key and record widths. -/
theorem comparator_size {k r : ℕ} (key : Fin k → Fin r) (up : Bool) :
    (comparator key up).size = 6 * k + 6 * r + 2 := by
  let flag := (Formula.lexLt (Fin.natAdd r ∘ key) (Fin.castAdd r ∘ key)).toCircuit
  have h := bitonicSortTraceCircuit.cost_pair flag up (fun _ => 1)
  rw [compareSwapCircuit.cost_record] at h
  simp only [Program.cost_const, one_mul, flag, Formula.size_toCircuit, Formula.size_lexLt] at h
  exact h.trans (by ring)

/-- The native layer clock is linear in the number of pairs and in the field widths. -/
theorem clock_eq {k r : ℕ} (key : Fin k → Fin r) (up : Bool) (n : ℕ) :
    n * (33 * (comparator key up).size + 12 * r + 41) + 2 =
      n * (198 * k + 210 * r + 107) + 2 := by
  rw [comparator_size]
  ring

/-- Dropping the saved comparison controls in the actual memory sorter uses only wiring.
The emitted gate and opcode tapes therefore also describe its nonempty-width layer. -/
theorem untraced_gates {k r : ℕ} (key : Fin k → Fin r) (n : ℕ) (up : Bool) (hr : r ≠ 0) :
    (bitonicLayerCircuit key n up).code.1 = (bitonicSortTraceCircuit.layer key n up).code.1 := by
  simp [bitonicLayerCircuit, hr, Circuit.code_comp, Circuit.compCode, Circuit.code_wiring]

end Cslib.WordRAM.RegisterTrace.Compiler.PairSweep.DescriptorRelocation.BatcherLayer
