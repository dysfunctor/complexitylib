/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.ProcessorPrefixRuns
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.SymbolicExec
import all CslibFrontier.Computability.WordRAM.Trace.ProcessorPrefixRuns
import all CslibFrontier.Computability.WordRAM.Trace.ProcessorFrames

/-!
# Fixed native emission of private processor size parameters

One native code block computes and writes a framed unary parameter. Three
calls fill the exact variable suffix after the fixed signed description, with
linear clock and address bounds and an exact memory frame.
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Jobs.ProcessorUnary

open Turing.MultiTapeTM Turing.MultiTapeTM.Universal PinBaseline

private abbrev index : Fin 8 := 0
private abbrev addr : Fin 8 := 1
private abbrev stop : Fin 8 := 2
private abbrev parameter : Fin 8 := 3
private abbrev four : Fin 8 := 4
private abbrev one : Fin 8 := 5
private abbrev zero : Fin 8 := 6
private abbrev base : Fin 8 := 7

private def setup : Code .exact 8 :=
  .seq (.op (.exactBin .mul stop four parameter)) (.op (.exactBin .add stop stop one))

private def body : Code .exact 8 :=
  .seq (.op (.store addr one)) <|
    .seq (.op (.exactBin .add addr addr one)) (.op (.exactBin .add index index one))

private def run : Code .exact 8 := .loop (.lt index stop) body

/-- A fixed native loop emits one doubled unary parameter and its false terminator. -/
def code : Code .exact 8 := .seq setup (.seq run (.op (.store addr zero)))

/-- Start writing at the reserved prefix address. -/
def initial (dst value : ℕ) (m : ℕ → ℕ) : Data 8 :=
  ⟨![0, dst, 0, value, 4, 1, 0, dst], m⟩

private def postSetup (dst value : ℕ) (m : ℕ → ℕ) : Data 8 :=
  (initial dst value m).set stop (4 * value + 1)

private theorem setup_exec (w dst value : ℕ) (m : ℕ → ℕ) (h : Fits w (4 * value + 1)) :
    Exec w setup (initial dst value m) (postSetup dst value m) 2 := by
  have hm := h.of_le (Nat.le_add_right (4 * value) 1)
  have hv : (initial dst value m).regs parameter = value := rfl
  have h4 : (initial dst value m).regs four = 4 := rfl
  have h1 : (initial dst value m).regs one = 1 := rfl
  refine WP.Exact.exec ?_
  wram_exec [setup, hv, h4, h1, hm, h]
  exact Data.set_set ..

private def next (x : Data 8) (dst i : ℕ) : Data 8 :=
  (((x.write (dst + i) 1).set addr (dst + (i + 1))).set index (i + 1))

private theorem body_exec (w dst i : ℕ) (x : Data 8) (ha : x.regs addr = dst + i)
    (hi : x.regs index = i) (h1 : x.regs one = 1) (hf : Fits w (dst + (i + 1))) :
    Exec w body x (next x dst i) 3 := by
  have hidx := hf.of_le (Nat.le_add_left (i + 1) dst)
  have hf' : Fits w (dst + i + 1) := by simpa only [Nat.add_assoc] using hf
  refine WP.Exact.exec ?_
  wram_exec [body, ha, hi, h1, hidx, hf']
  simp only [next, Nat.add_assoc]

/-- The routine computes the run length from the parameter, writes the exact true and false
bits, and keeps every word outside that span. -/
theorem code_exec (w dst value : ℕ) (m : ℕ → ℕ) (hfit : Fits w (dst + 4 * value + 2)) :
    ∃ y, ExecWithin w code (initial dst value m) y (5 * (4 * value + 1) + 5) ∧
      (∀ j < 4 * value + 1, y.mem (dst + j) = 1) ∧ y.mem (dst + 4 * value + 1) = 0 ∧
      ∀ a, a < dst ∨ dst + 4 * value + 2 ≤ a → y.mem a = m a := by
  let length := 4 * value + 1
  let x := postSetup dst value m
  let P (i : ℕ) (y : Data 8) := y.regs stop = length ∧
    y.regs addr = dst + i ∧ y.regs one = 1 ∧ y.regs zero = 0 ∧
    (∀ j < i, y.mem (dst + j) = 1) ∧
    (∀ a, a < dst ∨ dst + i ≤ a → y.mem a = m a)
  have hsetup := setup_exec w dst value m (hfit.of_le (by omega))
  have hloop (y : Data 8) (hy : P (y.regs index) y) (hi : y.regs index < length) :
      ∃ z, ExecWithin w body y z 3 ∧ P (y.regs index + 1) z ∧
        z.regs index = y.regs index + 1 := by
    let i := y.regs index
    obtain ⟨hstop, haddr, h1, h0, hw, hframe⟩ := hy
    refine ⟨next y dst i, (body_exec w dst i y haddr rfl h1 (hfit.of_le (by
      dsimp only [length] at hi
      omega))).within, ?_, Data.set_regs_self ..⟩
    refine ⟨?_, Data.set_regs_of_ne (by decide) _ |>.trans (Data.set_regs_self ..),
      ?_, ?_, ?_, ?_⟩
    · wram_simp [next, hstop]
    · wram_simp [next, h1]
    · wram_simp [next, h0]
    · intro j hj
      change Function.update y.mem (dst + i) 1 (dst + j) = 1
      by_cases h : j = i
      · rw [h, Function.update_self]
      · rw [Function.update_of_ne (by omega)]
        exact hw j (by omega)
    · intro a ha
      change Function.update y.mem (dst + i) 1 a = m a
      rw [Function.update_of_ne (by rcases ha with h | h <;> omega)]
      exact hframe a (ha.imp_right fun h => by omega)
  have hx : P (x.regs index) x :=
    ⟨rfl, rfl, rfl, rfl, fun _ h => (Nat.not_lt_zero _ h).elim, fun _ _ => rfl⟩
  obtain ⟨z, hz, hout, _⟩ := ExecWithin.loop_count (index := index) (limit := stop)
    (N := length) P (fun _ h => h.1) hloop (Nat.zero_le _) hx
  obtain ⟨_, ha, _, h0, hdata, hframe⟩ := hout
  have hs : Exec w (.op (.store addr zero) : Code .exact 8) z
      (z.write (dst + length) 0) 1 := by
    refine WP.Exact.exec ?_
    wram_exec [ha, h0]
    rfl
  refine ⟨_, (hsetup.within.seq (hz.seq hs.within)).mono ?_, ?_, ?_, ?_⟩
  · change 2 + ((length - 0) * (3 + 2) + 2 + 1) ≤ _
    dsimp only [length]
    omega
  · intro j hj
    change Function.update z.mem (dst + length) 0 (dst + j) = _
    rw [Function.update_of_ne (by dsimp only [length]; omega)]
    exact hdata _ hj
  · change Function.update z.mem (dst + length) 0 (dst + 4 * value + 1) = _
    rw [show dst + 4 * value + 1 = dst + length by simp [length, Nat.add_assoc],
      Function.update_self]
  · intro a ha'
    change Function.update z.mem (dst + length) 0 a = _
    rw [Function.update_of_ne (by dsimp only [length]; rcases ha' with h | h <;> omega)]
    exact hframe _ (ha'.imp_right fun h => by dsimp only [length]; omega)

private theorem runLength (value : ℕ) : (processorUnaryRun value).length = 4 * value + 2 := by
  simp only [processorUnaryRun, List.length_append, List.length_replicate, List.length_singleton]

/-- The native run is a complete literal prefix image of its encoded parameter. -/
theorem code_image (w dst value : ℕ) (m : ℕ → ℕ)
    (hfit : Fits w (dst + (processorUnaryRun value).length)) :
    ∃ y, ExecWithin w code (initial dst value m) y (5 * (4 * value + 1) + 5) ∧
      PrefixImage (processorUnaryRun value) dst y.mem ∧
      ∀ a, a < dst ∨ dst + (processorUnaryRun value).length ≤ a → y.mem a = m a := by
  rw [runLength] at hfit
  obtain ⟨y, he, hone, hzero, hframe⟩ := code_exec w dst value m hfit
  refine ⟨y, he, ?_, by simpa only [runLength, ← Nat.add_assoc] using hframe⟩
  intro j
  have hj : j.val < 4 * value + 2 := by simpa only [runLength] using j.isLt
  by_cases h : j.val < 4 * value + 1
  · have hval : (processorUnaryRun value)[j.val]?.getD false = true := by
      unfold processorUnaryRun
      rw [List.getElem?_append_left (by simpa using h), List.getElem?_replicate, ite_eq_left h]
      rfl
    rw [List.getElem?_eq_getElem j.isLt] at hval
    exact (hone _ h).trans (congrArg Bool.toNat hval).symm
  · have heq : j.val = 4 * value + 1 := by omega
    have hval : (processorUnaryRun value)[j.val]?.getD false = false := by
      unfold processorUnaryRun
      rw [List.getElem?_append_right (by simp only [List.length_replicate]; omega),
        List.length_replicate, heq, Nat.sub_self]
      rfl
    rw [List.getElem?_eq_getElem j.isLt] at hval
    have h' : y.mem (dst + j.val) = 0 := by rw [heq, ← Nat.add_assoc, hzero]
    exact h'.trans (congrArg Bool.toNat hval).symm

private theorem appendImage {xs ys : List Bool} {src : ℕ} {m : ℕ → ℕ}
    (hx : PrefixImage xs src m) (hy : PrefixImage ys (src + xs.length) m) :
    PrefixImage (xs ++ ys) src m := by
  intro i
  have hi : i.val < xs.length + ys.length := by simpa only [List.length_append] using i.isLt
  by_cases hp : i.val < xs.length
  · rw [List.getElem_append_left hp]
    exact hx ⟨i.val, hp⟩
  · rw [List.getElem_append_right (Nat.le_of_not_gt hp)]
    have haddr : src + i.val = src + xs.length + (i.val - xs.length) := by omega
    exact haddr ▸ hy ⟨i.val - xs.length, by omega⟩

private abbrev firstBank : Fin 8 ↪ Fin 24 := Fin.castAddEmb 16
private abbrev middleBank : Fin 8 ↪ Fin 24 := (Fin.castAddEmb 8).trans (Fin.natAddEmb 8)
private abbrev lastBank : Fin 8 ↪ Fin 24 :=
  (Fin.natAddEmb 8 : Fin 8 ↪ Fin 16).trans (Fin.natAddEmb 8)

/-- Run the fixed parameter writer on the three consecutive unary fields. -/
def suffixCode : Code .exact 24 :=
  .seq (code.rename firstBank) (.seq (code.rename middleBank) (code.rename lastBank))

/-- The first variable field follows the fixed signed description. -/
def suffixInitial (program : Desc) (n src : ℕ) (m : ℕ → ℕ) : Data 24 :=
  let a := src + (delimit (eDesc program)).length
  let b := a + (processorUnaryRun (headerWidth n)).length
  let c := b + (processorUnaryRun n.sqrt).length
  ⟨Fin.append (initial a (headerWidth n) m).regs
    (Fin.append (initial b n.sqrt m).regs (initial c (n / 8) m).regs), m⟩

private theorem initial_views (program : Desc) (n src : ℕ) (m : ℕ → ℕ) :
    let a := src + (delimit (eDesc program)).length
    let b := a + (processorUnaryRun (headerWidth n)).length
    let c := b + (processorUnaryRun n.sqrt).length
    let x := suffixInitial program n src m
    x.comap firstBank = initial a (headerWidth n) m ∧
      x.comap middleBank = initial b n.sqrt m ∧ x.comap lastBank = initial c (n / 8) m := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · ext i : 2
    · simp [suffixInitial, Fin.castAddEmb]
    · rfl
  · ext i : 2
    · change (Fin.append _ (Fin.append _ _)) (Fin.natAdd 8 (Fin.castAdd 8 i)) = _
      rw [Fin.append_right, Fin.append_left]
    · rfl
  · ext i : 2
    · change (Fin.append _ (Fin.append _ _)) (Fin.natAdd 8 (Fin.natAdd 8 i)) = _
      rw [Fin.append_right, Fin.append_right]
    · rfl

private theorem first_mid (i j : Fin 8) : firstBank i ≠ middleBank j := by
  intro he
  have hv := congrArg Fin.val he
  change i.val = 8 + j.val at hv
  omega

private theorem first_last (i j : Fin 8) : firstBank i ≠ lastBank j := by
  intro he
  have hv := congrArg Fin.val he
  change i.val = 8 + (8 + j.val) at hv
  omega

private theorem mid_last (i j : Fin 8) : middleBank i ≠ lastBank j := by
  intro he
  have hv := congrArg Fin.val he
  change 8 + i.val = 8 + (8 + j.val) at hv
  omega

/-- From the fixed literal signed header, the native suffix program constructs the entire
private processor prefix and preserves all other memory. -/
theorem suffixCode_exec (w : ℕ) (program : Desc) (n src : ℕ) (m : ℕ → ℕ)
    (hfixed : PrefixImage (delimit (eDesc program)) src m)
    (hfit : Fits w (src + (processorSlotPrefix program n).length)) :
    ∃ result, ExecWithin w suffixCode (suffixInitial program n src m) result
      (20 * (headerWidth n + n.sqrt + n / 8) + 30) ∧
      PrefixImage (processorSlotPrefix program n) src result.mem ∧
      ∀ a, a < src + (delimit (eDesc program)).length ∨
        src + (processorSlotPrefix program n).length ≤ a → result.mem a = m a := by
  let h := delimit (eDesc program)
  let u := processorUnaryRun (headerWidth n)
  let v := processorUnaryRun n.sqrt
  let z := processorUnaryRun (n / 8)
  let a := src + h.length
  let b := a + u.length
  let c := b + v.length
  let x := suffixInitial program n src m
  have hend : src + (processorSlotPrefix program n).length = c + z.length := by
    rw [processorSlotPrefix_runs]
    simp only [a, b, c, h, u, v, z, List.length_append, Nat.add_assoc]
  have hf : Fits w (c + z.length) := by rwa [hend] at hfit
  have hf₁ : Fits w b := hf.of_le (by dsimp only [c]; omega)
  have hf₂ : Fits w c := hf.of_le (Nat.le_add_right ..)
  obtain ⟨p, hp, hup, hfp⟩ := code_image w a (headerWidth n) m hf₁
  obtain ⟨q, hq, hvq, hfq⟩ := code_image w b n.sqrt p.mem hf₂
  obtain ⟨r, hr, hzr, hfr⟩ := code_image w c (n / 8) q.mem hf
  change ∀ s, s < a ∨ b ≤ s → p.mem s = m s at hfp
  change ∀ s, s < b ∨ c ≤ s → q.mem s = p.mem s at hfq
  change ∀ s, s < c ∨ c + z.length ≤ s → r.mem s = q.mem s at hfr
  obtain ⟨ix, iy, iz⟩ := initial_views program n src m
  let x₁ := p.extend firstBank x
  let x₂ := q.extend middleBank x₁
  let x₃ := r.extend lastBank x₂
  have he₁ : ExecWithin w (code.rename firstBank) x x₁ (5 * (4 * headerWidth n + 1) + 5) :=
    ExecWithin.rename firstBank.injective (by rwa [ix])
  have hy : x₁.comap middleBank = initial b n.sqrt p.mem := by
    ext i : 2
    · change Function.extend firstBank p.regs x.regs (middleBank i) = _
      rw [Function.extend_apply' _ _ _ (fun ⟨j, h⟩ => first_mid j i h)]
      exact congrArg (fun y : Data 8 => y.regs i) iy
    · rfl
  have he₂ : ExecWithin w (code.rename middleBank) x₁ x₂ (5 * (4 * n.sqrt + 1) + 5) :=
    ExecWithin.rename middleBank.injective (by rwa [hy])
  have hz : x₂.comap lastBank = initial c (n / 8) q.mem := by
    ext i : 2
    · change Function.extend middleBank q.regs (Function.extend firstBank p.regs x.regs)
        (lastBank i) = _
      rw [Function.extend_apply' _ _ _ (fun ⟨j, h⟩ => mid_last j i h),
        Function.extend_apply' _ _ _ (fun ⟨j, h⟩ => first_last j i h)]
      exact congrArg (fun y : Data 8 => y.regs i) iz
    · rfl
  have he₃ : ExecWithin w (code.rename lastBank) x₂ x₃ (5 * (4 * (n / 8) + 1) + 5) :=
    ExecWithin.rename lastBank.injective (by rwa [hz])
  have hframe (s : ℕ) (hs : s < a ∨ c + z.length ≤ s) : x₃.mem s = m s := by
    change r.mem s = m s
    exact (hfr s (hs.imp_left (fun t => t.trans_le (by omega)))).trans
      ((hfq s (hs.imp (fun t => t.trans_le (by omega)) (by omega))).trans
        (hfp s (hs.imp_right (by omega))))
  refine ⟨x₃, (he₁.seq (he₂.seq he₃)).mono (by omega), ?_, ?_⟩
  · have hh : PrefixImage h src x₃.mem := fun i =>
      (hframe _ (.inl (Nat.add_lt_add_left i.isLt _))).trans (hfixed i)
    have hu : PrefixImage u a x₃.mem := fun i => by
      have hi : a + i.val < b := Nat.add_lt_add_left i.isLt a
      exact (hfr _ (.inl (hi.trans_le (by omega)))).trans
        ((hfq _ (.inl hi)).trans (hup i))
    have hv : PrefixImage v b x₃.mem := fun i =>
      (hfr _ (.inl (Nat.add_lt_add_left i.isLt b))).trans (hvq i)
    rw [processorSlotPrefix_runs]
    have hv' : PrefixImage v (src + (h ++ u).length) x₃.mem := by
      simpa only [b, a, List.length_append, Nat.add_assoc] using hv
    have hz' : PrefixImage z (src + ((h ++ u) ++ v).length) x₃.mem := by
      change PrefixImage z _ r.mem
      simpa only [c, b, a, List.length_append, Nat.add_assoc] using hzr
    simpa only [List.append_assoc] using appendImage (appendImage (appendImage hh hu) hv') hz'
  · intro s hs
    exact hframe s (by rwa [hend] at hs)

end Cslib.WordRAM.RegisterTrace.Jobs.ProcessorUnary
