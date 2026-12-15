/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.AugmentedExteriorLinks
public import CslibFrontier.Computability.WordRAM.SymbolicExec
import all CslibFrontier.Computability.WordRAM.Trace.NativeExteriorLink
import all CslibFrontier.Computability.WordRAM.Trace.PackedExteriorLinks
import CslibFrontier.Computability.WordRAM.RegisterFrame

/-!
# Native tape for every fixed late-read link
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.PairSweep.ExteriorWrite

open Circuits Circuits.Boolean Jobs Jobs.Writer
open Turing.MultiTapeTM Turing.MultiTapeTM.Universal
open scoped Nat

private abbrev work : Fin 20 ↪ Fin 32 := Fin.castAddEmb 12
private abbrev rest : Fin 12 ↪ Fin 32 := Fin.natAddEmb 20
private abbrev idx := rest 0
private abbrev remaining := rest 1
private abbrev first := rest 2
private abbrev output := rest 3
private abbrev chunkWidth := rest 4
private abbrev checkerWidth := rest 5
private abbrev checkerHead := rest 6
private abbrev checkerCount := rest 7
private abbrev rawHead := rest 8
private abbrev inc := rest 9
private abbrev stride := rest 10
private abbrev zero := rest 11

private def prepare : Code .exact 32 :=
  .seq (.op (.copy (work 0) zero)) <|
  .seq (.op (.copy (work 1) checkerWidth)) <|
  .seq (.op (.copy (work 2) checkerHead)) <|
  .seq (.op (.const (work 3) 3)) <|
  .seq (.op (.const (work 4) 12)) <|
  .seq (.op (.const (work 5) 9)) <|
  .seq (.op (.exactBin .add (work 6) first idx)) <|
  .seq (.op (.const (work 7) 10)) <|
  .seq (.op (.copy (work 8) zero)) <|
  .seq (.op (.copy (work 9) zero)) <|
  .seq (.op (.copy (work 10) output)) <|
  .seq (.op (.copy (work 11) checkerCount)) <|
  .seq (.op (.exactBin .div (work 12) idx chunkWidth)) <|
  .seq (.op (.exactBin .mod (work 13) idx chunkWidth)) <|
  .seq (.op (.copy (work 14) rawHead)) <|
  .seq (.op (.copy (work 15) inc)) <|
  .seq (.op (.const (work 16) 2)) <|
  .seq (.op (.copy (work 17) zero)) <|
  .seq (.op (.copy (work 18) zero)) (.op (.copy (work 19) zero))

private def advance : Code .exact 32 :=
  .seq (.op (.exactBin .add idx idx inc)) <|
  .seq (.op (.exactBin .add output output stride)) (.op (.exactBin .sub remaining remaining inc))

/-- Emit all exterior stream links in order. The native loop uses one consecutive four-word
record per bit and has no input-dependent branches inside an iteration. -/
def batchCode : Code .exact 32 :=
  .loop (.lt zero remaining) (.seq prepare (.seq (code.rename work) advance))

/-- The public dimensions that determine the late read pair tape. -/
structure Layout where
  /-- Physical processor word width. -/
  n : ℕ
  /-- Address of the first graph output vertex used by a late read. -/
  first : ℕ
  /-- Beginning of the new pair tape. -/
  output : ℕ
  /-- Length of the framed checker program. -/
  checkerHead : ℕ
  /-- Number of live checker words before the private chunks. -/
  checkers : ℕ
  /-- Length of the private word prefix preceding interleaved payload bits. -/
  rawHead : ℕ
  /-- Total number of reserved stream bits. -/
  bits : ℕ

private def tail (L : Layout) (i : ℕ) : Fin 12 → ℕ :=
  ![i, L.bits - i, L.first, L.output + 4 * i, L.n / 8, L.n / 24,
    L.checkerHead, L.checkers, L.rawHead, 1, 4, 0]

/-- The initialized loop starts at the first copy pin and first private payload bit. -/
def batchInitial (L : Layout) (m : ℕ → ℕ) : Data 32 :=
  ⟨Fin.append (fun _ : Fin 20 => 0) (tail L 0), m⟩

private def Agrees (L : Layout) (i : ℕ) (x : Data 32) : Prop :=
  x.regs ∘ rest = tail L i

private theorem agree_reg {L : Layout} {i : ℕ} {x : Data 32}
    (h : Agrees L i x) (j : Fin 12) : x.regs (rest j) = tail L i j :=
  congrFun h j

private theorem prepare_exec (w : ℕ) (L : Layout) (i : ℕ) (x : Data 32)
    (h : Agrees L i x) (hv : Fits w (L.first + i)) (hi : Fits w i)
    (hn : 4096 ≤ L.n) (hw : Fits w L.n) :
    Exec w prepare x
      ((initial L.n L.checkerHead (L.first + i) (L.output + 4 * i) L.checkers
        (i / (L.n / 8)) (i % (L.n / 8)) L.rawHead x.mem).extend work x) 20 := by
  have hpos : 0 < L.n / 8 := by omega
  have hd := hi.of_le (Nat.div_le_self i (L.n / 8))
  have hm := hi.of_le (Nat.mod_le i (L.n / 8))
  have h2 : Fits w 2 := hw.of_le (by omega)
  have h3 : Fits w 3 := hw.of_le (by omega)
  have h9 : Fits w 9 := hw.of_le (by omega)
  have h10 : Fits w 10 := hw.of_le (by omega)
  have h12 : Fits w 12 := hw.of_le (by omega)
  have hx0 : x.regs idx = i := agree_reg h 0
  have hx2 : x.regs first = L.first := agree_reg h 2
  have hx3 : x.regs output = L.output + 4 * i := agree_reg h 3
  have hx4 : x.regs chunkWidth = L.n / 8 := agree_reg h 4
  have hx5 : x.regs checkerWidth = L.n / 24 := agree_reg h 5
  have hx6 : x.regs checkerHead = L.checkerHead := agree_reg h 6
  have hx7 : x.regs checkerCount = L.checkers := agree_reg h 7
  have hx8 : x.regs rawHead = L.rawHead := agree_reg h 8
  have hx9 : x.regs inc = 1 := agree_reg h 9
  have hx11 : x.regs zero = 0 := agree_reg h 11
  refine WP.Exact.exec ?_
  wram_exec [prepare, hx0, hx2, hx3, hx4, hx5, hx6, hx7, hx8, hx9, hx11,
    hv, hpos, hd, hm, h2, h3, h9, h10, h12, Nat.ne_of_gt hpos]
  ext j : 2
  · let loc := initial L.n L.checkerHead (L.first + i) (L.output + 4 * i) L.checkers
      (i / (L.n / 8)) (i % (L.n / 8)) L.rawHead x.mem
    refine Fin.addCases (m := 20) (n := 12) (fun k => ?_) (fun k => ?_) j
    · change _ = (loc.extend work x).regs (work k)
      rw [show (loc.extend work x).regs (work k) = loc.regs k from
        work.injective.extend_apply ..]
      fin_cases k <;> rfl
    · have hk : 20 ≤ (rest k).val := Nat.le_add_right _ _
      change _ = (loc.extend work x).regs (rest k)
      have hs : (loc.extend work x).regs (rest k) = x.regs (rest k) :=
        Data.extend_castLE_regs_of_le (hrs := by decide) loc x (rest k) hk
      rw [hs]
      fin_cases k <;> rfl
  · rfl

private theorem agree_extend (L : Layout) (i : ℕ) (x : Data 32) (y : Data 20)
    (h : Agrees L i x) : Agrees L i (y.extend work x) := by
  funext j
  have hj : 20 ≤ (rest j).val := Nat.le_add_right _ _
  exact (Data.extend_castLE_regs_of_le (hrs := by decide) y x (rest j) hj).trans
    (agree_reg h j)

private theorem advance_exec (w : ℕ) (L : Layout) (i : ℕ) (x : Data 32)
    (h : Agrees L i x) (hi : i < L.bits) (hf : Fits w (L.output + 4 * (i + 1)))
    (hb : Fits w L.bits) :
    ∃ y, Exec w advance x y 3 ∧ Agrees L (i + 1) y ∧ y.mem = x.mem := by
  let y := ((x.set idx (i + 1)).set output (L.output + 4 * i + 4)).set remaining (L.bits - i - 1)
  have hv := hb.of_le (show i + 1 ≤ L.bits by omega)
  have hr : Fits w (L.bits - i - 1) := hb.of_le (by omega)
  have hw : Fits w (L.output + 4 * i + 4) := by
    simpa only [Nat.mul_succ, Nat.add_assoc] using hf
  have hs : 1 ≤ L.bits - i := by omega
  have hx0 : x.regs idx = i := agree_reg h 0
  have hx1 : x.regs remaining = L.bits - i := agree_reg h 1
  have hx3 : x.regs output = L.output + 4 * i := agree_reg h 3
  have hx9 : x.regs inc = 1 := agree_reg h 9
  have hx10 : x.regs stride = 4 := agree_reg h 10
  refine ⟨y, WP.Exact.exec ?_, ?_, rfl⟩
  · wram_exec [advance, hx0, hx1, hx3, hx9, hx10, hv, hw, hs, hr]
    rfl
  · funext j
    have hreg := agree_reg h j
    fin_cases j <;> simp [y, tail, Data.set, Function.update] at hreg ⊢ <;> omega

/-- The consecutive source vertices and disjoint private rectangle determine the fixed loop's
initial register values. The caller supplies the first designated output index. -/
abbrev batchLayout {a o : ℕ} (c : Circuit signature a o) (checker processor : Desc)
    (width base count output firstPin : ℕ) : Layout :=
  let V := (consumerLayout c base).wireCount + (consumerLayout c base).count
  ⟨width, a + c.size + firstPin, output, (delimit (eDesc checker)).length,
    V ⌈/⌉ (width / 24), (processorSlotPrefix processor width).length, count * (width / 8)⟩

/-- The four fields of one concrete exterior pair record. -/
def linkWords (e : ExteriorLink) : Fin 4 → ℕ :=
  ![e.sourceProcessor, e.sourceSlot, e.privateProcessor, e.privateSlot]

/-- A fixed native loop writes all reserved links consecutively. The memory outside the pair tape
is preserved and the clock is linear in the number of reserved output bits. -/
theorem batchCode_exec (w : ℕ) {a o : ℕ} (c : Circuit signature a o) (checker processor : Desc)
    (width base count outputStart firstPin : ℕ) (hn : 4096 ≤ width)
    (hh : 2 * ((delimit (eDesc checker)).length + 1) ≤ width)
    (hprocessor : 16 * (eDesc processor).length + 64 ≤ width)
    (pins : Fin (count * (width / 8)) → Fin o)
    (hpin : ∀ i, (pins i).val = firstPin + i.val)
    (mem : ℕ → ℕ) (hw : Fits w width)
    (hv : Fits w ((consumerLayout c base).wireCount + (consumerLayout c base).count))
    (hworks : Fits w (((consumerLayout c base).wireCount + (consumerLayout c base).count)
      ⌈/⌉ (width / 24) + count))
    (hf : Fits w (outputStart + 4 * (count * (width / 8)))) :
    let L := batchLayout c checker processor width base count outputStart firstPin
    let link := finalStreamLink c checker processor width base count (by omega) hh pins
    ∃ y, ExecWithin w batchCode (batchInitial L mem) y (41 * L.bits + 2) ∧
      (∀ (i : Fin L.bits) (j : Fin 4), y.mem (outputStart + 4 * i.val + j.val) =
        linkWords (link i) j) ∧
      ∀ a, a < outputStart ∨ outputStart + 4 * L.bits ≤ a → y.mem a = mem a := by
  intro L link
  have hbits : Fits w L.bits := hf.of_le (by change _ ≤ outputStart + 4 * L.bits; omega)
  have hEnd : L.output = outputStart := rfl
  let body := Code.seq prepare (.seq (code.rename work) advance)
  have hl : batchCode = .loop (.lt zero remaining) body := rfl
  have loop (k i : ℕ) (x : Data 32) (hstart : i + k = L.bits) (hreg : Agrees L i x) :
      ∃ y, ExecWithin w batchCode x y (41 * k + 2) ∧
        (∀ (j : Fin L.bits) (f : Fin 4), i ≤ j.val →
          y.mem (outputStart + 4 * j.val + f.val) = linkWords (link j) f) ∧
        ∀ a, a < outputStart + 4 * i ∨ outputStart + 4 * L.bits ≤ a →
          y.mem a = x.mem a := by
    induction k generalizing i x with
    | zero =>
      have he : x.regs remaining = 0 := by
        have hr : x.regs remaining = L.bits - i := agree_reg hreg 1
        omega
      have hz : x.regs zero = 0 := agree_reg hreg 11
      refine ⟨x, ?_, ?_, fun _ _ => rfl⟩
      · rw [hl]
        exact (Exec.loop_exit (by simp [Cond.Holds, he, hz])).within
      · intro j f hj
        have := j.isLt
        omega
    | succ k ih =>
      have hi : i < L.bits := by omega
      let j : Fin L.bits := ⟨i, hi⟩
      have hvertex : L.first + i = a + c.size + (pins j).val := by
        rw [hpin j]
        change a + c.size + firstPin + i = a + c.size + (firstPin + i)
        omega
      have hv' : Fits w (L.first + i) := hv.of_le (by
        rw [hvertex]
        exact (outputVertex c (pins j) base).isLt.le)
      let raw := initial width (delimit (eDesc checker)).length (L.first + i)
        (outputStart + 4 * i) L.checkers (i / (width / 8)) (i % (width / 8)) L.rawHead x.mem
      let prepared := raw.extend work x
      have hprepare : Exec w prepare x prepared 20 :=
        prepare_exec w L i x hreg hv' (hbits.of_le hi.le) hn hw
      have haddr : Fits w (outputStart + 4 * i + 4) := hf.of_le (by
        have he : L.bits = count * (width / 8) := rfl
        omega)
      obtain ⟨written, he, h0, h1, h2, h3, hmem⟩ := finalStreamLink_native c w checker processor
        width base count (outputStart + 4 * i) hn hh hprocessor pins j x.mem hw hv hworks haddr
      have hraw : prepared.comap work = raw := Data.comap_extend work.injective raw x
      have hcompile : ExecWithin w (code.rename work) prepared (written.extend work prepared) 16 :=
        ExecWithin.rename work.injective (by
          rw [hraw]
          dsimp only [raw]
          rw [hvertex]
          exact he)
      have hstay := agree_extend L i x raw hreg
      have hstay' := agree_extend L i prepared written hstay
      obtain ⟨next, hadv, hnext, hframe⟩ :=
        advance_exec w L i (written.extend work prepared) hstay' hi (by
          rw [hEnd]
          rw [Nat.mul_succ, ← Nat.add_assoc]
          exact haddr) hbits
      have hm : next.mem = written.mem := hframe
      obtain ⟨done, hd, hwords, hp⟩ := ih (i + 1) next (by omega) hnext
      have hguard : (Cond.lt zero remaining).Holds x := by
        have hr : x.regs remaining = L.bits - i := agree_reg hreg 1
        have hz : x.regs zero = 0 := agree_reg hreg 11
        simp only [Cond.Holds, hr, hz]
        omega
      refine ⟨done, ?_, ?_, ?_⟩
      · have hk : ExecWithin w body x next 39 := hprepare.within.seq (hcompile.seq hadv.within)
        rw [hl] at hd ⊢
        have hex := ExecWithin.loop_iter hguard hk hd
        exact hex.mono (by omega)
      · intro q f hq
        by_cases hsame : q.val = i
        · have heq : q = j := Fin.ext hsame
          subst q
          have hf' := f.isLt
          rw [hp _ (Or.inl (by omega)), hm]
          fin_cases f <;> first | exact h0 | exact h1 | exact h2 | exact h3
        · exact hwords q f (by omega)
      · intro p hp'
        rw [hp p (hp'.imp_left (by omega : p < outputStart + 4 * i →
          p < outputStart + 4 * (i + 1))), hm, hmem p (hp'.imp_right (by omega :
            outputStart + 4 * L.bits ≤ p → outputStart + 4 * i + 4 ≤ p))]
  have hinit : Agrees L 0 (batchInitial L mem) := by
    funext j
    change (Fin.append (fun _ : Fin 20 => 0) (tail L 0)) (Fin.natAdd 20 j) = _
    exact Fin.append_right _ _ _
  obtain ⟨y, hy, hm, hr⟩ := loop L.bits 0 (batchInitial L mem) (by omega) hinit
  have he : (batchInitial L mem).mem = mem := rfl
  exact ⟨y, hy, (fun j f => hm j f (Nat.zero_le _)),
    by simpa only [he, Nat.mul_zero, Nat.add_zero] using hr⟩

/-- The fixed link loop's clock is linear in the original public time and word width,
with at most one additional chunk of link records. -/
theorem batchCode_clock_le (w n t : ℕ) :
    41 * StreamPipeline.bitCount w n t + 2 ≤ 82 * (w + 1) * t + 41 * (n / 8) + 2 := by
  have hbits : StreamPipeline.bitCount w n t ≤ 2 * (w + 1) * t + n / 8 := by
    unfold StreamPipeline.bitCount processorCount
    exact Nat.div_mul_le_self _ _
  calc
    _ ≤ 41 * (2 * (w + 1) * t + n / 8) + 2 :=
      Nat.add_le_add_right (Nat.mul_le_mul_left 41 hbits) 2
    _ = _ := by ring

end Cslib.WordRAM.RegisterTrace.Compiler.PairSweep.ExteriorWrite
