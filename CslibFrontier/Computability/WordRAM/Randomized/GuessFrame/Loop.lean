/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Randomized.GuessFrame
import CslibFrontier.Computability.WordRAM.ExactNotation
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-!
# Fixed-program guess-frame writer reading a table from memory

`GuessFrame.program` unrolls one straight-line instruction block per pin, so its instruction count
grows linearly with `pins.length`. This module provides a single constant-size program
`GuessFrame.Loop.code : Code .exact 11`, fixed before `n`, that reads a two-word descriptor
`(tag, arg)` per pin from memory:

* `tag = 0`: write literal `0`;
* `tag = 1`: write literal `1`;
* `tag = 2`: draw one fair bit (`rand value one`) and write it;
* `tag = 3`: load `*arg` and write it.

It produces the exact same memory law `GuessFrame.memoryLaw` and binary choice count
`GuessFrame.choiceCount` as `GuessFrame.program`.
-/

public section

namespace Cslib.WordRAM.GuessFrame

namespace Loop

open Cslib.Probability

/-- Frame length-word address. -/
abbrev base : Fin 11 := 0
/-- Descriptor table pointer (advances by `2` per pin). -/
abbrev ptr : Fin 11 := 1
/-- Remaining pins to process. -/
abbrev remaining : Fin 11 := 2
/-- Output cursor (starts at `base + 1`, advances by `1` per pin). -/
abbrev cursor : Fin 11 := 3
/-- Constant zero. -/
abbrev zero : Fin 11 := 4
/-- Constant one. -/
abbrev one : Fin 11 := 5
/-- Constant two. -/
abbrev two : Fin 11 := 6
/-- Constant three. -/
abbrev three : Fin 11 := 7
/-- Current pin tag (`0`, `1`, `2`, or `3`). -/
abbrev tag : Fin 11 := 8
/-- Current pin argument (`src` for `read`, `0` otherwise). -/
abbrev arg : Fin 11 := 9
/-- Current output word. -/
abbrev value : Fin 11 := 10

/-- First word of the memory descriptor for a `GuessFrame.Pin`. -/
@[expose] def pinTag : Pin → ℕ
  | .literal false => 0
  | .literal true => 1
  | .choose => 2
  | .read _ => 3

/-- Second word of the memory descriptor for a `GuessFrame.Pin`. -/
@[expose] def pinArg : Pin → ℕ
  | .literal _ => 0
  | .choose => 0
  | .read src => src

/-- Memory holds the two-word descriptor table for `pins` starting at `table`. -/
@[expose] def Table (mem : ℕ → ℕ) (table : ℕ) (pins : List Pin) : Prop :=
  ∀ i (hi : i < pins.length),
    mem (table + 2 * i) = pinTag pins[i] ∧ mem (table + 2 * i + 1) = pinArg pins[i]

private def readEntry : Code .exact 11 := ram_exact[
  tag ← *ptr; ptr ← ptr + one; arg ← *ptr; ptr ← ptr + one
]

private def pickValue : Code .exact 11 :=
  .branch (.lt tag two) (.op (.copy value tag))
    (.branch (.lt tag three) (.rand value one) (.op (.load value arg)))

private def writeStep : Code .exact 11 := ram_exact[
  *cursor ← value; cursor ← cursor + one; remaining ← remaining - one
]

/-- One iteration of the fixed guess-frame loop. -/
def body : Code .exact 11 := .seq readEntry (.seq pickValue writeStep)

/-- Single constant-size exact-basis guess-frame writer, fixed before `n`. -/
def code : Code .exact 11 :=
  .seq ram_exact[
    zero ← #0; one ← #1; two ← #2; three ← #3;
    *base ← remaining; cursor ← base + one
  ] (.loop (.lt zero remaining) body)

/-- The fixed loop has constant size independent of `pins.length`. -/
theorem code_size : code.size = 23 := by
  unfold code body readEntry pickValue writeStep
  rfl

/-- Loop invariant for `GuessFrame.Loop.code`. -/
@[expose] def Ready (x : Data 11) (cur p rem : ℕ) : Prop :=
  x.regs zero = 0 ∧ x.regs one = 1 ∧ x.regs two = 2 ∧ x.regs three = 3 ∧
    x.regs cursor = cur ∧ x.regs ptr = p ∧ x.regs remaining = rem

private theorem exec_readEntry {w : ℕ} (pin : Pin) (x : Data 11) {cur p rem : ℕ}
    (hr : Ready x cur p rem) (hptr : Fits w (p + 2))
    (ht : x.mem p = pinTag pin) (ha : x.mem (p + 1) = pinArg pin) :
    let y := (((x.set tag (pinTag pin)).set ptr (p + 1)).set arg (pinArg pin)).set ptr (p + 2)
    ExecWithin w readEntry x y 4 ∧
      y.regs zero = 0 ∧ y.regs one = 1 ∧ y.regs two = 2 ∧ y.regs three = 3 ∧
      y.regs cursor = cur ∧ y.regs ptr = p + 2 ∧ y.regs remaining = rem ∧
      y.regs tag = pinTag pin ∧ y.regs arg = pinArg pin ∧ y.mem = x.mem := by
  have hp1 : Fits w (p + 1) := hptr.of_le (by omega)
  rcases hr with ⟨h0, h1, h2, h3, hcur, hpr, hrem⟩
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
  · wram_exec [readEntry, h1, hpr, hp1, hptr, ht, ha]
  all_goals wram_simp [h0, h1, h2, h3, hcur, hpr, hrem]

private theorem exec_writeStep {w : ℕ} (x : Data 11) {cur p rem v : ℕ}
    (h0 : x.regs zero = 0) (h1 : x.regs one = 1) (h2 : x.regs two = 2) (h3 : x.regs three = 3)
    (hcur : x.regs cursor = cur) (hp : x.regs ptr = p) (hrem : x.regs remaining = rem + 1)
    (hv : x.regs value = v) (hcurFit : Fits w (cur + 1)) (hremFit : Fits w rem) :
    let y := (((x.write cur v).set cursor (cur + 1)).set remaining rem)
    ExecWithin w writeStep x y 3 ∧ Ready y (cur + 1) p rem ∧
      y.mem = Function.update x.mem cur v := by
  have hcur0 : Fits w cur := hcurFit.of_le (by omega)
  have hsub : rem + 1 - 1 = rem := Nat.add_sub_cancel rem 1
  dsimp only
  refine ⟨?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, rfl⟩
  · wram_exec [writeStep, h1, hcur, hrem, hv, hcurFit, hcur0, hremFit, hsub]
  all_goals wram_simp [h0, h1, h2, h3, hcur, hp, hrem]

open RegisterTrace.BinaryChoice (AtDepth)

private noncomputable def pinLaw (mem : ℕ → ℕ) : Pin → PMF ℕ
  | .literal b => PMF.pure b.toNat
  | .read src => PMF.pure (mem src)
  | .choose => (PMF.uniformOfFintype (Fin 2)).map Fin.val

private theorem pick_law {w : ℕ} (pin : Pin) (y : Data 11)
    (hy1 : y.regs one = 1) (hy2 : y.regs two = 2) (hy3 : y.regs three = 3)
    (hytag : y.regs tag = pinTag pin) (hyarg : y.regs arg = pinArg pin)
    (hfit3 : Fits w 3) (hread : ∀ src, pin = .read src → Fits w (y.mem src)) :
    ExecRandLaw w pickValue y (fun u => ∃ v, Fits w v ∧ u = y.set value v)
      5 (choiceCount [pin]) (fun u => u.regs value) (pinLaw y.mem pin) ∧
    AtDepth (choiceCount [pin]) (codeComp w pickValue y) := by
  have det (v : ℕ) (hv : Fits w v) (he : ExecWithin w pickValue y (y.set value v) 5) :
      ExecRandLaw w pickValue y (fun u => ∃ a, Fits w a ∧ u = y.set value a)
        5 0 (fun u => u.regs value) (PMF.pure v) ∧
      AtDepth 0 (codeComp w pickValue y) := by
    have h := ExecRandLaw.of_execWithin (P := fun u => ∃ a, Fits w a ∧ u = y.set value a)
      (f := fun u => u.regs value) he ⟨v, hv, rfl⟩
    exact ⟨h.congr_law (by wram_simp), h.atDepth_zero⟩
  cases pin with
  | literal b =>
    have hc : (Cond.lt tag two).Holds y := by
      change y.regs tag < y.regs two
      rw [hytag, hy2]; cases b <;> decide
    have ht : pinTag (.literal b) = b.toNat := by cases b <;> rfl
    refine det b.toNat (hfit3.of_le ((Bool.toNat_le b).trans (by decide))) ?_
    apply ExecWithin.mono (T := 2) _ (by decide)
    apply ExecWithin.branch_pos hc
    simpa only [hytag, ht] using
      (ExecWithin.copy (B := .exact) (w := w) (x := y) (d := value) (s := tag))
  | read src =>
    have hc1 : ¬ (Cond.lt tag two).Holds y := by
      change ¬ y.regs tag < y.regs two; rw [hytag, hy2]; simp [pinTag]
    have hc2 : ¬ (Cond.lt tag three).Holds y := by
      change ¬ y.regs tag < y.regs three; rw [hytag, hy3]; simp [pinTag]
    refine det (y.mem src) (hread src rfl) ?_
    apply ExecWithin.branch_neg hc1
    apply ExecWithin.branch_neg hc2
    simpa only [hyarg, pinArg] using
      (ExecWithin.load (B := .exact) (w := w) (x := y) (d := value) (a := arg))
  | choose =>
    have hc1 : ¬ (Cond.lt tag two).Holds y := by
      change ¬ y.regs tag < y.regs two; rw [hytag, hy2]; simp [pinTag]
    have hc2 : (Cond.lt tag three).Holds y := by
      change y.regs tag < y.regs three; rw [hytag, hy3]; simp [pinTag]
    have honeFit : Fits w (y.regs one) := by rw [hy1]; exact hfit3.of_le (by decide)
    have hrandE : ExecRand (B := .exact) w (.rand value one) y _ := ExecRand.rand honeFit
    have hpickE : ExecRand w pickValue y _ :=
      ExecRand.branch_neg hc1 (ExecRand.branch_pos hc2 hrandE)
    have hpickD : RegisterTrace.BinaryChoice.AtDepth 1 (codeComp w pickValue y) := by
      rw [hpickE.codeComp_eq]
      exact ((hrandE.atDepth_rand_one hy1).map _).map _
    have hpickLaw : ExecRandLaw w pickValue y
        (fun u => ∃ b : Fin 2, u = y.set value b.val) 4 1 (fun u => u.regs value)
        ((PMF.uniformOfFintype (Fin 2)).map Fin.val) := by
      have hrand0 := ExecRandLaw.rand (B := .exact) (dst := value) (src := one) (w := w) (x := y)
        (P := fun u => ∃ b : Fin 2, u = y.set value b.val)
        (f := fun u => u.regs value) honeFit
        (fun k => ⟨⟨k.val, by have := k.isLt; omega⟩, rfl⟩)
      refine (ExecRandLaw.branch_neg hc1 (ExecRandLaw.branch_pos hc2 hrand0)).congr_law ?_
      have hval : (fun k : Fin (y.regs one + 1) => (y.set value k.val).regs value) = Fin.val := by
        funext k; wram_simp
      rw [hval]
      have h1 : y.regs one = 1 := hy1
      revert h1; generalize y.regs one = m; rintro rfl; rfl
    refine ⟨hpickLaw.mono ?_ (by decide) le_rfl, hpickD⟩
    rintro _ ⟨b, rfl⟩
    exact ⟨b.val, hfit3.of_le (by have := b.isLt; omega), rfl⟩

private theorem body_law {w : ℕ} (pin : Pin) (pins : List Pin) (x : Data 11) {cur p : ℕ}
    (hr : Ready x cur p (pin :: pins).length)
    (hfit3 : Fits w 3) (hptr2 : Fits w (p + 2))
    (hcur1 : Fits w (cur + 1)) (hremFit : Fits w pins.length)
    (htable : Table x.mem p (pin :: pins))
    (hread : ∀ src, Pin.read src ∈ pin :: pins → Fits w src ∧ Fits w (x.mem src)) :
    ExecRandLaw w body x
      (fun z => Ready z (cur + 1) (p + 2) pins.length ∧
        ∃ v, Fits w v ∧ z.mem = Function.update x.mem cur v)
      12 (choiceCount [pin]) (·.mem)
      ((pinLaw x.mem pin).bind fun v => PMF.pure (Function.update x.mem cur v)) ∧
    AtDepth (choiceCount [pin]) (codeComp w body x) := by
  have ht0 : x.mem p = pinTag pin := by
    simpa only [Nat.mul_zero, Nat.add_zero, List.getElem_cons_zero] using
      (htable 0 (Nat.zero_lt_succ _)).1
  have ha0 : x.mem (p + 1) = pinArg pin := by
    simpa only [Nat.mul_zero, Nat.add_zero, List.getElem_cons_zero] using
      (htable 0 (Nat.zero_lt_succ _)).2
  obtain ⟨hre, hy0, hy1, hy2, hy3, hycur, hyp, hyrem, hytag, hyarg, hymem⟩ :=
    exec_readEntry pin x hr hptr2 ht0 ha0
  set y := (((x.set tag (pinTag pin)).set ptr (p + 1)).set arg (pinArg pin)).set ptr (p + 2)
  obtain ⟨hpick, hd⟩ := pick_law pin y hy1 hy2 hy3 hytag hyarg hfit3 (by
    rintro src rfl
    rw [hymem]
    exact (hread src (List.mem_cons_self ..)).2)
  rw [hymem] at hpick
  let post := fun z => Ready z (cur + 1) (p + 2) pins.length ∧
    ∃ v, Fits w v ∧ z.mem = Function.update x.mem cur v
  have hwrite (u : Data 11) (hu : ∃ v, Fits w v ∧ u = y.set value v) :
      ExecRandLaw w writeStep u post 3 0 (·.mem)
        (PMF.pure (Function.update x.mem cur (u.regs value))) ∧
      AtDepth 0 (codeComp w writeStep u) := by
    rcases hu with ⟨v, hv, rfl⟩
    obtain ⟨hws, hzR, hzM⟩ :=
      exec_writeStep (cur := cur) (p := p + 2) (rem := pins.length) (v := v)
        (y.set value v)
        (by wram_simp [hy0]) (by wram_simp [hy1]) (by wram_simp [hy2]) (by wram_simp [hy3])
        (by wram_simp [hycur]) (by wram_simp [hyp])
        (by wram_simp [hyrem, List.length_cons]) (by wram_simp) hcur1 hremFit
    rw [show (y.set value v).mem = x.mem from hymem] at hzM
    have hw := ExecRandLaw.of_execWithin (P := post) (f := (·.mem)) hws ⟨hzR, v, hv, hzM⟩
    exact ⟨hw.congr_law (by rw [hzM]; wram_simp), hw.atDepth_zero⟩
  have hpw := ExecRandLaw.seq (κ := fun v => PMF.pure (Function.update x.mem cur v))
    hpick (fun u hu => (hwrite u hu).1)
  have hpwD := hpick.atDepth_seq
    (ν := fun u => PMF.pure (Function.update x.mem cur (u.regs value))) hd hwrite
  refine ⟨ExecRandLaw.seq_det hre hpw, ?_⟩
  have hreLaw : ExecRandLaw w readEntry x (· = y) 4 0 (fun _ => ()) (PMF.pure ()) :=
    ExecRandLaw.of_execWithin hre rfl
  simpa only [body, Nat.zero_add, Nat.add_zero] using hreLaw.atDepth_seq
    (ν := fun _ => (pinLaw x.mem pin).bind fun v => PMF.pure (Function.update x.mem cur v))
    hreLaw.atDepth_zero (fun u hu => by subst hu; exact ⟨hpw, hpwD⟩)

private theorem loop_law {w : ℕ} (pins : List Pin) (x : Data 11) {cur p : ℕ}
    (hr : Ready x cur p pins.length)
    (hfit3 : Fits w 3) (hptr : Fits w (p + 2 * pins.length))
    (hcur : Fits w (cur + pins.length))
    (hsep : p + 2 * pins.length ≤ cur)
    (htable : Table x.mem p pins)
    (hread : ∀ src, Pin.read src ∈ pins → Fits w src ∧ Fits w (x.mem src)) :
    ExecRandLaw w (.loop (.lt zero remaining) body) x
      (fun y => Ready y (cur + pins.length) (p + 2 * pins.length) 0)
      (14 * pins.length + 2) (choiceCount pins) (·.mem)
      (memoryLaw pins x.mem cur) ∧
    AtDepth (choiceCount pins) (codeComp w (.loop (.lt zero remaining) body) x) := by
  induction pins generalizing x cur p with
  | nil =>
    have hstop : ¬ (Cond.lt zero remaining).Holds x := by
      change ¬ x.regs zero < x.regs remaining
      rw [hr.1, hr.2.2.2.2.2.2]
      exact Nat.lt_irrefl 0
    have h := ExecRandLaw.loop_exit (w := w) (body := body) (f := (·.mem))
      (P := fun u => Ready u cur p 0) hstop hr
    simpa [choiceCount, memoryLaw] using And.intro h h.atDepth_zero
  | cons pin pins ih =>
    have hgo : (Cond.lt zero remaining).Holds x := by
      change x.regs zero < x.regs remaining
      rw [hr.1, hr.2.2.2.2.2.2]
      simp
    have hremFit : Fits w pins.length := hcur.of_le (by simp only [List.length_cons]; omega)
    have hcur1 : Fits w (cur + 1) := hcur.of_le (by simp only [List.length_cons]; omega)
    have hptr2 : Fits w (p + 2) := hptr.of_le (by simp only [List.length_cons]; omega)
    obtain ⟨hbody, hd⟩ := body_law pin pins x hr hfit3 hptr2 hcur1 hremFit htable hread
    have htableNext (v : ℕ) : Table (Function.update x.mem cur v) (p + 2) pins := by
      intro i hi
      have horig := htable (i + 1) (by simp; omega)
      have hne1 : p + 2 * (i + 1) ≠ cur := by simp only [List.length_cons] at hsep; omega
      have hne2 : p + 2 * (i + 1) + 1 ≠ cur := by simp only [List.length_cons] at hsep; omega
      constructor
      · rw [show p + 2 + 2 * i = p + 2 * (i + 1) by omega, Function.update_of_ne hne1]
        exact horig.1
      · rw [show p + 2 + 2 * i + 1 = p + 2 * (i + 1) + 1 by omega, Function.update_of_ne hne2]
        exact horig.2
    have hreadNext (v : ℕ) (hv : Fits w v) :
        ∀ src, Pin.read src ∈ pins →
          Fits w src ∧ Fits w (Function.update x.mem cur v src) := by
      intro src hs
      have h := hread src (List.mem_cons_of_mem _ hs)
      refine ⟨h.1, ?_⟩
      by_cases hsc : src = cur
      · subst hsc; rw [Function.update_self]; exact hv
      · rw [Function.update_of_ne hsc]; exact h.2
    have hcurEq : cur + 1 + pins.length = cur + (pin :: pins).length := by
      rw [List.length_cons]; omega
    have hptrEq : p + 2 + 2 * pins.length = p + 2 * (pin :: pins).length := by
      rw [List.length_cons]; omega
    have hcurNext : Fits w (cur + 1 + pins.length) := hcurEq.symm ▸ hcur
    have hptrNext : Fits w (p + 2 + 2 * pins.length) := hptrEq.symm ▸ hptr
    have hsepNext : p + 2 + 2 * pins.length ≤ cur + 1 := hptrEq ▸ Nat.le_succ_of_le hsep
    have htail (z : Data 11) (hz : Ready z (cur + 1) (p + 2) pins.length ∧
        ∃ v, Fits w v ∧ z.mem = Function.update x.mem cur v) :=
      match hz with
      | ⟨hzR, v, hv, hzM⟩ =>
        ih z hzR hptrNext hcurNext hsepNext (hzM ▸ htableNext v) (hzM ▸ hreadNext v hv)
    have hc : choiceCount (pin :: pins) = choiceCount [pin] + choiceCount pins := by
      change choiceCount ([pin] ++ pins) = _
      simp only [choiceCount, List.filter_append, List.length_append]
    rw [hc]
    constructor
    · have hiter := ExecRandLaw.loop_iter (κ := fun m => memoryLaw pins m (cur + 1))
        hgo hbody (fun z hz => (htail z hz).1)
      refine (hiter.mono ?_ ?_ le_rfl).congr_law ?_
      · intro z hz
        simpa only [hcurEq, hptrEq] using hz
      · simp only [List.length_cons]; omega
      · cases pin <;> simp [pinLaw, memoryLaw, PMF.bind_bind, PMF.bind_map]
    · obtain ⟨m, hm, _, hs, _⟩ := hbody
      rw [hm.codeComp_eq] at hd
      have hrun (z : Data 11 × ℕ) (hz : z ∈ m.support) :
          ExecRand w (.loop (.lt zero remaining) body) z.1
            (codeComp w (.loop (.lt zero remaining) body) z.1) := by
        obtain ⟨_, h, _, _, _⟩ := (htail z.1 (hs z hz).1).1
        exact h.codeComp_eq ▸ h
      rw [(ExecRand.loop_iter hgo hm hrun).codeComp_eq]
      exact hd.bindMap (fun z hz => (htail z.1 (hs z hz).1).2) _

/-- The same loop run determines the output distribution and the exact number of binary
choices used to obtain it. -/
theorem law_and_depth {w : ℕ} (pins : List Pin) (x : Data 11)
    (hrem : x.regs remaining = pins.length)
    (hfit3 : Fits w 3) (hptr : Fits w (x.regs ptr + 2 * pins.length))
    (hbase : Fits w (x.regs base + 1 + pins.length))
    (hsep : x.regs ptr + 2 * pins.length ≤ x.regs base)
    (htable : Table x.mem (x.regs ptr) pins)
    (hread : ∀ src, Pin.read src ∈ pins →
      src ≠ x.regs base ∧ Fits w src ∧ Fits w (x.mem src)) :
    ExecRandLaw w code x
      (fun y => Ready y (x.regs base + 1 + pins.length) (x.regs ptr + 2 * pins.length) 0)
      (14 * pins.length + 8) (choiceCount pins) (·.mem)
      (memoryLaw pins (Function.update x.mem (x.regs base) pins.length) (x.regs base + 1)) ∧
    AtDepth (choiceCount pins) (codeComp w code x) := by
  have hfit0 : Fits w 0 := hfit3.of_le (by decide)
  have hfit1 : Fits w 1 := hfit3.of_le (by decide)
  have hfit2 : Fits w 2 := hfit3.of_le (by decide)
  have hb0 : Fits w (x.regs base) := hbase.of_le (by omega)
  have hb1 : Fits w (x.regs base + 1) := hbase.of_le (by omega)
  have hlenFit : Fits w pins.length := hbase.of_le (by omega)
  let x1 := (((((x.set zero 0).set one 1).set two 2).set three 3).write (x.regs base)
    pins.length).set cursor (x.regs base + 1)
  have hpre : ExecWithin w ram_exact[
      zero ← #0; one ← #1; two ← #2; three ← #3;
      *base ← remaining; cursor ← base + one] x x1 6 := by
    wram_exec [x1, hfit0, hfit1, hfit2, hfit3, hb0, hb1, hrem, hlenFit]
  have hx1R : Ready x1 (x.regs base + 1) (x.regs ptr) pins.length := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> wram_simp [x1, hrem]
  have hx1Table : Table x1.mem (x.regs ptr) pins := by
    intro i hi
    have horig := htable i hi
    have hne1 : x.regs ptr + 2 * i ≠ x.regs base := by omega
    have hne2 : x.regs ptr + 2 * i + 1 ≠ x.regs base := by omega
    exact ⟨by simp [x1, Function.update_of_ne hne1, horig.1],
      by simp [x1, Function.update_of_ne hne2, horig.2]⟩
  have hx1Read : ∀ src, Pin.read src ∈ pins → Fits w src ∧ Fits w (x1.mem src) := by
    intro src hs
    obtain ⟨hne, hf1, hf2⟩ := hread src hs
    exact ⟨hf1, by simpa [x1, Function.update_of_ne hne] using hf2⟩
  have hpreLaw : ExecRandLaw w ram_exact[
      zero ← #0; one ← #1; two ← #2; three ← #3;
      *base ← remaining; cursor ← base + one] x (· = x1) 6 0 (fun _ => ()) (PMF.pure ()) :=
    ExecRandLaw.of_execWithin hpre rfl
  have hloop := loop_law pins x1 hx1R hfit3 hptr hbase (by omega) hx1Table hx1Read
  refine ⟨(ExecRandLaw.seq_det hpre hloop.1).mono (fun _ h => h) (by omega) le_rfl, ?_⟩
  unfold code
  simpa only [Nat.zero_add] using hpreLaw.atDepth_seq
    (ν := fun _ => memoryLaw pins x1.mem (x.regs base + 1)) hpreLaw.atDepth_zero
    (fun u hu => by subst hu; exact hloop)

/-- **Fixed-program guess-frame law.** Starting with `x.regs base = dst`, `x.regs ptr = table`,
`x.regs remaining = pins.length`, and the descriptor table stored at `table` below `dst`, the
fixed 24-instruction program `GuessFrame.Loop.code` writes `pins.length` at `dst` and executes the
exact same `GuessFrame.memoryLaw` and `GuessFrame.choiceCount` as `GuessFrame.program`. -/
theorem law {w : ℕ} (pins : List Pin) (x : Data 11)
    (hrem : x.regs remaining = pins.length)
    (hfit3 : Fits w 3) (hptr : Fits w (x.regs ptr + 2 * pins.length))
    (hbase : Fits w (x.regs base + 1 + pins.length))
    (hsep : x.regs ptr + 2 * pins.length ≤ x.regs base)
    (htable : Table x.mem (x.regs ptr) pins)
    (hread : ∀ src, Pin.read src ∈ pins →
      src ≠ x.regs base ∧ Fits w src ∧ Fits w (x.mem src)) :
    ExecRandLaw w code x
      (fun y => Ready y (x.regs base + 1 + pins.length) (x.regs ptr + 2 * pins.length) 0)
      (14 * pins.length + 8) (choiceCount pins) (·.mem)
      (memoryLaw pins (Function.update x.mem (x.regs base) pins.length) (x.regs base + 1)) := by
  exact (law_and_depth pins x hrem hfit3 hptr hbase hsep htable hread).1

/-- **Fixed-program guess-frame exact binary depth.** On every execution path,
`GuessFrame.Loop.code` issues exactly `choiceCount pins` fair binary requests. -/
theorem atDepth {w : ℕ} (pins : List Pin) (x : Data 11)
    (hrem : x.regs remaining = pins.length)
    (hfit3 : Fits w 3) (hptr : Fits w (x.regs ptr + 2 * pins.length))
    (hbase : Fits w (x.regs base + 1 + pins.length))
    (hsep : x.regs ptr + 2 * pins.length ≤ x.regs base)
    (htable : Table x.mem (x.regs ptr) pins)
    (hread : ∀ src, Pin.read src ∈ pins →
      src ≠ x.regs base ∧ Fits w src ∧ Fits w (x.mem src)) :
    RegisterTrace.BinaryChoice.AtDepth (choiceCount pins) (codeComp w code x) := by
  exact (law_and_depth pins x hrem hfit3 hptr hbase hsep htable hread).2

end Loop

end Cslib.WordRAM.GuessFrame

end
