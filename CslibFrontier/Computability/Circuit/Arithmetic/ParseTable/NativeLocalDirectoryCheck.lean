/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeDirectoryReceivedTape
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeLayoutScore
import CslibFrontier.Computability.WordRAM.ExactNotation
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call

/-!
# Fixed-before-`n` WordRAM primitives for directory validation and layout scanning (`D2a`)

This module builds three small, fixed-before-`n` exact-basis WordRAM blocks used in `D2`–`D4`:

* `CopyBits.code` (`Code .exact 6`): copies `len` contiguous words from `src` to `dst`, framing
  memory outside `[dst, dst + len)`.
* `DirectoryPrefix.code` (`Code .exact 16`): scans the flat directory bit array (`E` arcs of
  `qDir` LSB-first bits followed by `Rc` payload bits), writes `widthArr[e]` and prefix-sum
  `startArr[e]` for each `e < E`, and outputs `1` iff `DirectoryTape.PubOK dir`.
* `LayoutScan.code` (`Code .exact 17`): iterates `NativeLayout.code` over a table of
  `(wb_k, motifs_k)` pairs in memory (read-only), accumulating
  `BitString.lsbValue layouts` into one register.
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob

open Cslib.WordRAM
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep
open Cslib.Circuits.Frontier.SixPartyLayout
open Cslib.Circuits.Arithmetic.ParseTable

/-! ### Helper lemmas on `BitString.lsbValue` -/

/-- The directory reader and the layout scan both accumulate bits least significant first.
One step fits because the new partial value is smaller than the new power of two. -/
private theorem read_bit {w n : ℕ} (bits : BitString n) (k : ℕ) (hk : k < n)
    (bound : Fits w (2 ^ n)) :
    let acc := BitString.lsbValue ((List.ofFn bits).take k)
    let digit := (bits ⟨k, hk⟩).toNat * 2 ^ k
    BitString.lsbValue ((List.ofFn bits).take (k + 1)) = acc + digit ∧
    Fits w (acc + digit) ∧ Fits w (2 ^ k + 2 ^ k) := by
  have h : k < (List.ofFn bits).length := by simpa
  have eq : BitString.lsbValue ((List.ofFn bits).take (k + 1)) =
      BitString.lsbValue ((List.ofFn bits).take k) + (bits ⟨k, hk⟩).toNat * 2 ^ k := by
    rw [List.take_succ_eq_append_getElem h, BitString.lsbValue_append,
      List.length_take_of_le h.le, List.getElem_ofFn]
    simp only [BitString.lsbValue_singleton, Nat.add_left_cancel_iff]
    exact Nat.mul_comm _ _
  have pow := bound.of_le (Nat.pow_le_pow_right Nat.zero_lt_two hk)
  refine ⟨eq, ?_, by rwa [← Nat.mul_two, ← pow_succ]⟩
  rw [← eq]
  apply pow.of_le
  simpa only [List.length_take_of_le (Nat.succ_le_of_lt h)] using
    (BitString.lsbValue_lt ((List.ofFn bits).take (k + 1))).le

/-! ### Part 1: `CopyBits` -/

namespace CopyBits

abbrev src : Fin 6 := 0
abbrev dst : Fin 6 := 1
abbrev rem : Fin 6 := 2
abbrev one : Fin 6 := 3
abbrev zero : Fin 6 := 4
abbrev tmp : Fin 6 := 5

private def init : Code .exact 6 :=
  ram_exact[one ← #1; zero ← #0]

private def body : Code .exact 6 :=
  ram_exact[tmp ← *src; *dst ← tmp; src ← src + one; dst ← dst + one; rem ← rem - one]

/-- Copy `rem` contiguous words from `src` to `dst`. -/
def code : Code .exact 6 :=
  .seq init (.loop (.lt zero rem) body)

/-- Tick budget for copying `len` words. -/
def ticks (len : ℕ) : ℕ := 7 * len + 4

private theorem loop_exec {w : ℕ} (s d n : ℕ) (x : Data 6)
    (hs : x.regs src = s) (hd : x.regs dst = d) (hr : x.regs rem = n)
    (ho : x.regs one = 1) (hz : x.regs zero = 0)
    (hS : Fits w (s + n)) (hD : Fits w (d + n)) (disj : s + n ≤ d ∨ d + n ≤ s) :
    ∃ y, ExecWithin w (.loop (.lt zero rem) body) x y (7 * n + 2) ∧ y.regs dst = d + n ∧
      (∀ i < n, y.mem (d + i) = x.mem (s + i)) ∧
      ∀ j, j < d ∨ d + n ≤ j → y.mem j = x.mem j := by
  induction n generalizing s d x with
  | zero =>
    refine ⟨x, (ExecWithin.loop_exit ?_).mono (by decide), hd, fun i hi => by omega, fun _ _ => rfl⟩
    change ¬x.regs zero < x.regs rem
    omega
  | succ n ih =>
    have go : (Cond.lt zero rem).Holds x := by
      change x.regs zero < x.regs rem
      omega
    have step : ∃ z, ExecWithin w body x z 5 ∧ z.regs src = s + 1 ∧ z.regs dst = d + 1 ∧
        z.regs rem = n ∧ z.mem = Function.update x.mem d (x.mem s) := by
      wram_exec [body, hs, hd, hr, ho]
      wram_simp
    obtain ⟨z, run, zs, zd, zr, mem⟩ := step
    obtain ⟨y, rest, dst', copy, keep⟩ :=
      ih (s + 1) (d + 1) z zs zd zr (by regs_frame) (by regs_frame)
        (hS.of_le (by omega)) (hD.of_le (by omega)) (by omega)
    refine ⟨y, (ExecWithin.loop_iter go run rest).mono (by omega), by omega, ?_, ?_⟩
    · rintro (_ | i) hi
      · rw [keep _ (by omega), mem, Nat.add_zero, Nat.add_zero, Function.update_self]
      · have eq := copy i (by omega)
        rw [mem, Function.update_of_ne (by omega)] at eq
        simpa only [Nat.add_assoc, Nat.add_comm 1] using eq
    · intro j hj
      rw [keep _ (by omega), mem, Function.update_of_ne (by omega)]

theorem exec_dst {w : ℕ} (src0 dst0 len : ℕ) (x : Data 6)
    (hSrc : x.regs src = src0) (hDst : x.regs dst = dst0) (hRem : x.regs rem = len)
    (hFitSrc : Fits w (src0 + len)) (hFitDst : Fits w (dst0 + len))
    (hDisj : src0 + len ≤ dst0 ∨ dst0 + len ≤ src0)
    (h1 : Fits w 1) :
    ∃ y, ExecWithin w code x y (ticks len) ∧
      y.regs dst = dst0 + len ∧
      (∀ i < len, y.mem (dst0 + i) = x.mem (src0 + i)) ∧
      (∀ a, a < dst0 ∨ dst0 + len ≤ a → y.mem a = x.mem a) := by
  wram_exec [code, init]
  wram_call (loop_exec src0 dst0 len) [hSrc, hDst, hRem] with y ⟨next, copy, frame⟩
  exact ⟨by unfold ticks; omega, next, copy, frame⟩

theorem exec {w : ℕ} (src0 dst0 len : ℕ) (x : Data 6)
    (hSrc : x.regs src = src0) (hDst : x.regs dst = dst0) (hRem : x.regs rem = len)
    (hFitSrc : Fits w (src0 + len)) (hFitDst : Fits w (dst0 + len))
    (hDisj : src0 + len ≤ dst0 ∨ dst0 + len ≤ src0)
    (h1 : Fits w 1) :
    ∃ y, ExecWithin w code x y (ticks len) ∧
      (∀ i < len, y.mem (dst0 + i) = x.mem (src0 + i)) ∧
      (∀ a, a < dst0 ∨ dst0 + len ≤ a → y.mem a = x.mem a) := by
  obtain ⟨y, hRun, _, hCopy, hFrame⟩ := exec_dst src0 dst0 len x hSrc hDst hRem hFitSrc hFitDst
    hDisj h1
  exact ⟨y, hRun, hCopy, hFrame⟩

end CopyBits

/-! ### Part 2: `DirectoryPrefix` -/

namespace DirectoryPrefix

abbrev dirPtr : Fin 16 := 0
abbrev payPtr : Fin 16 := 1
abbrev wPtr : Fin 16 := 2
abbrev sPtr : Fin 16 := 3
abbrev eCnt : Fin 16 := 4
abbrev qReg : Fin 16 := 5
abbrev rcReg : Fin 16 := 6
abbrev one : Fin 16 := 7
abbrev zero : Fin 16 := 8
abbrev eIdx : Fin 16 := 9
abbrev total : Fin 16 := 10
abbrev ok : Fin 16 := 11
abbrev jIdx : Fin 16 := 12
abbrev val : Fin 16 := 13
abbrev pow2 : Fin 16 := 14
abbrev tmp : Fin 16 := 15

private def init : Code .exact 16 :=
  ram_exact[one ← #1; zero ← #0; eIdx ← #0; total ← #0; ok ← #1]

private def outerPre : Code .exact 16 :=
  ram_exact[val ← #0; pow2 ← #1; jIdx ← #0]

private def innerBody : Code .exact 16 :=
  ram_exact[tmp ← *dirPtr; tmp ← tmp * pow2; val ← val + tmp;
    pow2 ← pow2 + pow2; dirPtr ← dirPtr + one; jIdx ← jIdx + one]

private def outerPost : Code .exact 16 :=
  ram_exact[*wPtr ← val; *sPtr ← total; total ← total + val;
    wPtr ← wPtr + one; sPtr ← sPtr + one; eIdx ← eIdx + one]

private def outerBody : Code .exact 16 :=
  .seq outerPre (.seq (.loop (.lt jIdx qReg) innerBody) outerPost)

private def setFail : Code .exact 16 :=
  ram_exact[ok ← #0]

private def tailPrep : Code .exact 16 :=
  ram_exact[jIdx ← total; payPtr ← payPtr + total]

private def tailLoad : Code .exact 16 :=
  ram_exact[tmp ← *payPtr]

private def tailInc : Code .exact 16 :=
  ram_exact[payPtr ← payPtr + one; jIdx ← jIdx + one]

private def tailBody : Code .exact 16 :=
  .seq tailLoad (.seq (.branch (.lt zero tmp) setFail (.op (.copy ok ok))) tailInc)

private def tailCheck : Code .exact 16 :=
  .branch (.lt rcReg total) setFail (.seq tailPrep (.loop (.lt jIdx rcReg) tailBody))

/-- Scan directory widths, write `widthArr` and prefix sums `startArr`, and check `PubOK`. -/
def code : Code .exact 16 :=
  .seq init (.seq (.loop (.lt eIdx eCnt) outerBody) tailCheck)

/-- Explicit tick bound for `DirectoryPrefix.code`. -/
def ticks (E qDir Rc : ℕ) : ℕ :=
  E * (8 * qDir + 13) + 8 * Rc + 16

private theorem inner_exec {w qDir : ℕ} (f : BitString qDir) (dirBase : ℕ) (x : Data 16)
    (hDir : x.regs dirPtr = dirBase) (hQ : x.regs qReg = qDir)
    (hOne : x.regs one = 1) (hJ0 : x.regs jIdx = 0)
    (hVal0 : x.regs val = 0) (hPow0 : x.regs pow2 = 1)
    (hBits : ∀ j : Fin qDir, x.mem (dirBase + j.val) = (f j).toNat)
    (hFitDir : Fits w (dirBase + qDir)) (hFitPow : Fits w (2 ^ qDir)) :
    ∃ y, ExecWithin w (.loop (.lt jIdx qReg) innerBody) x y (8 * qDir + 2) ∧
      y.mem = x.mem ∧
      y.regs dirPtr = dirBase + qDir ∧
      y.regs val = BitString.lsbValue (List.ofFn f) := by
  suffices hLoop : ∀ k ≤ qDir, ∀ z : Data 16,
      z.mem = x.mem → z.regs dirPtr = dirBase + k → z.regs qReg = qDir →
      z.regs one = 1 → z.regs jIdx = k →
      z.regs val = BitString.lsbValue ((List.ofFn f).take k) →
      z.regs pow2 = 2 ^ k →
      ∃ y, ExecWithin w (.loop (.lt jIdx qReg) innerBody) z y (8 * (qDir - k) + 2) ∧
        y.mem = x.mem ∧ y.regs dirPtr = dirBase + qDir ∧
        y.regs val = BitString.lsbValue (List.ofFn f) by
    simpa only [Nat.sub_zero] using hLoop 0 (Nat.zero_le _) x rfl (by simpa using hDir) hQ hOne
      hJ0 (by simpa [BitString.lsbValue] using hVal0) (by simpa using hPow0)
  intro k hk
  induction hdiff : qDir - k generalizing k with
  | zero =>
    intro z hm hd hq _ hj hv _
    have hkeq : k = qDir := by omega
    rw [hkeq] at hd hj hv
    refine ⟨z, (ExecWithin.loop_exit ?_).mono (by omega), hm, hd, ?_⟩
    · change ¬z.regs jIdx < z.regs qReg
      rw [hj, hq]
      exact Nat.lt_irrefl _
    · rw [hv, show (List.ofFn f).take qDir = List.ofFn f by simp]
  | succ d ih =>
    intro z hm hd hq ho hj hv hp
    have hklt : k < qDir := by omega
    have hgo : (Cond.lt jIdx qReg).Holds z := by
      change z.regs jIdx < z.regs qReg
      rw [hj, hq]; omega
    have hbit : z.mem (dirBase + k) = (f ⟨k, hklt⟩).toNat := by
      rw [hm]; exact hBits ⟨k, hklt⟩
    obtain ⟨next, sumFit, powFit⟩ := read_bit f k hklt hFitPow
    have hStep : ∃ z1, ExecWithin w innerBody z z1 6 ∧ z1.mem = x.mem ∧
        z1.regs dirPtr = dirBase + (k + 1) ∧ z1.regs qReg = qDir ∧ z1.regs one = 1 ∧
        z1.regs jIdx = k + 1 ∧
        z1.regs val = BitString.lsbValue ((List.ofFn f).take (k + 1)) ∧
        z1.regs pow2 = 2 ^ (k + 1) := by
      wram_exec [innerBody, hd, ho, hj, hv, hp, hbit]
      wram_simp [hm, hq, ho, next, Nat.add_assoc, pow_succ, Nat.mul_two]
    obtain ⟨z1, hRun1, hm1, hd1, hq1, ho1, hj1, hv1, hp1⟩ := hStep
    obtain ⟨y, hRun2, hmy, hdy, hvy⟩ :=
      ih (k + 1) (by omega) (by omega) z1 hm1 hd1 hq1 ho1 hj1 hv1 hp1
    exact ⟨y, (ExecWithin.loop_iter hgo hRun1 hRun2).mono (by omega), hmy, hdy, hvy⟩

/-- Decode one width, store it and the current offset, then advance both output cursors. -/
private theorem entry_exec {w q : ℕ} (f : BitString q) (p u s k a : ℕ) (x : Data 16)
    (hp : x.regs dirPtr = p) (hu : x.regs wPtr = u) (hs : x.regs sPtr = s)
    (hi : x.regs eIdx = k) (ha : x.regs total = a)
    (hq : x.regs qReg = q) (ho : x.regs one = 1)
    (bits : ∀ j : Fin q, x.mem (p + j.val) = (f j).toNat)
    (hDir : Fits w (p + q)) (hPow : Fits w (2 ^ q)) (hU : Fits w (u + 1))
    (hS : Fits w (s + 1)) (hK : Fits w (k + 1))
    (hA : Fits w (a + BitString.lsbValue (List.ofFn f))) :
    let v := BitString.lsbValue (List.ofFn f)
    ∃ y, ExecWithin w outerBody x y (8 * q + 11) ∧
      y.regs dirPtr = p + q ∧ y.regs wPtr = u + 1 ∧ y.regs sPtr = s + 1 ∧
      y.regs eIdx = k + 1 ∧ y.regs total = a + v ∧
      y.mem = Function.update (Function.update x.mem u v) s a := by
  dsimp only
  wram_exec [outerBody, outerPre]
  wram_call (inner_exec f p) [hp, hq, ho, bits] with y ⟨mem, next, width⟩
  wram_exec * [outerPost, width]
  wram_simp * [next, mem]

/-- The unwritten suffix of each output array is filled in lockstep. Summing over
`Fin k` makes the running total exactly the offset of entry `k`. -/
private theorem scan_loop {w q E : ℕ} (words : Fin E → BitString q) (lens : Fin E → ℕ)
    (hlen : ∀ i, BitString.lsbValue (List.ofFn (words i)) = lens i)
    (p u s : ℕ) (hDir : Fits w (p + E * q)) (hPow : Fits w (2 ^ q))
    (hU : Fits w (u + E)) (hS : Fits w (s + E)) (hA : Fits w (∑ i, lens i))
    (dp : p + E * q ≤ u ∨ u + E ≤ p) (ds : p + E * q ≤ s ∨ s + E ≤ p)
    (du : u + E ≤ s ∨ s + E ≤ u)
    (k : ℕ) (hk : k ≤ E) (x : Data 16)
    (hp : x.regs dirPtr = p + k * q) (hu : x.regs wPtr = u + k) (hs : x.regs sPtr = s + k)
    (hi : x.regs eIdx = k) (he : x.regs eCnt = E) (hq : x.regs qReg = q)
    (ho : x.regs one = 1) (ha : x.regs total = ∑ i : Fin k, lens (Fin.castLE hk i))
    (bits : ∀ i : Fin E, ∀ j : Fin q, x.mem (p + (i.val * q + j.val)) = (words i j).toNat) :
    ∃ y, ExecWithin w (.loop (.lt eIdx eCnt) outerBody) x y ((E - k) * (8 * q + 13) + 2) ∧
      y.regs total = ∑ i, lens i ∧
      (∀ i : Fin E, k ≤ i.val → y.mem (u + i.val) = lens i ∧
        y.mem (s + i.val) = Packing.offset lens id i) ∧
      ∀ a, (a < u + k ∨ u + E ≤ a) → (a < s + k ∨ s + E ≤ a) → y.mem a = x.mem a := by
  induction rem : E - k generalizing k x with
  | zero =>
    have : k = E := by omega
    subst this
    refine ⟨x, (ExecWithin.loop_exit ?_).mono (by simp), ha, fun i h => by omega, fun _ _ _ => rfl⟩
    change ¬x.regs eIdx < x.regs eCnt
    omega
  | succ d ih =>
    have lt : k < E := by omega
    let i : Fin E := ⟨k, lt⟩
    have space := Nat.mul_le_mul_right q lt
    rw [Nat.succ_mul] at space
    have room : Fits w (x.regs total + BitString.lsbValue (List.ofFn (words i))) := by
      rw [ha, hlen]
      have h := Packing.offset_add_le_sum lens id i
      rw [Packing.offset_id_eq_sum] at h
      exact hA.of_le h
    obtain ⟨z, run, hd, hw, hstart, hidx, hsum, mem⟩ :=
      entry_exec (words i) _ _ _ k _ x hp hu hs hi rfl hq ho
        (fun j => by rw [Nat.add_assoc]; exact bits i j)
        (hDir.of_le (by omega)) hPow (hU.of_le (by omega)) (hS.of_le (by omega))
        (hU.of_le (by omega)) room
    rw [hlen] at hsum mem
    have read (j : Fin E) (b : Fin q) :
        z.mem (p + (j.val * q + b.val)) = (words j b).toNat := by
      have bound := Nat.mul_le_mul_right q j.isLt
      rw [Nat.succ_mul] at bound
      rw [mem, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      exact bits j b
    obtain ⟨y, rest, final, cells, keep⟩ :=
      ih (k + 1) lt z (by rw [hd, Nat.succ_mul, Nat.add_assoc]) (hw.trans (Nat.add_assoc ..))
        (hstart.trans (Nat.add_assoc ..)) hidx (by regs_frame) (by regs_frame) (by regs_frame)
        (by rw [hsum, ha, Fin.sum_univ_castSucc]; rfl) read (by omega)
    have go : (Cond.lt eIdx eCnt).Holds x := by
      change x.regs eIdx < x.regs eCnt
      omega
    refine ⟨y, (ExecWithin.loop_iter go run rest).mono ?_, final, ?_, ?_⟩
    · rw [Nat.succ_mul d]
      omega
    · intro j hj
      rcases hj.eq_or_lt with eq | later
      · rw [show j = i from Fin.ext eq.symm]
        dsimp only [i]
        rw [keep _ (by omega) (by omega), keep _ (by omega) (by omega), mem,
          Function.update_of_ne (by omega), Function.update_self, Function.update_self, ha,
          Packing.offset_id_eq_sum]
        exact ⟨rfl, rfl⟩
      · exact cells j later
    · intro a hu hs
      rw [keep _ (by omega) (by omega), mem, Function.update_of_ne (by omega),
        Function.update_of_ne (by omega)]

/-- The tail scan preserves the incoming flag if all remaining bits are zero.
A nonzero bit clears it permanently. -/
private theorem tail_loop {w n : ℕ} (bs : BitString n) (base k : ℕ) (x : Data 16)
    (hp : x.regs payPtr = base + k) (hj : x.regs jIdx = k) (hr : x.regs rcReg = n)
    (ho : x.regs one = 1) (hz : x.regs zero = 0)
    (bits : ∀ i : Fin n, x.mem (base + i.val) = (bs i).toNat)
    (fits : Fits w (base + n)) (hN : Fits w n) :
    ∃ y, ExecWithin w (.loop (.lt jIdx rcReg) tailBody) x y (8 * (n - k) + 2) ∧
      y.mem = x.mem ∧
      y.regs ok = if ∀ i : Fin n, k ≤ i.val → bs i = false then x.regs ok else 0 := by
  induction hdiff : n - k generalizing k x with
  | zero =>
    refine ⟨x, (ExecWithin.loop_exit ?_).mono (by decide), rfl, ?_⟩
    · change ¬x.regs jIdx < x.regs rcReg
      omega
    · rw [ite_eq_left (by intro i hi; omega)]
  | succ d ih =>
    have hkn : k < n := by omega
    have hbit : x.mem (base + k) = (bs ⟨k, hkn⟩).toNat := bits ⟨k, hkn⟩
    have step : ∃ z, ExecWithin w tailBody x z 6 ∧ z.mem = x.mem ∧
        z.regs payPtr = base + (k + 1) ∧ z.regs jIdx = k + 1 ∧
        z.regs ok = if bs ⟨k, hkn⟩ then 0 else x.regs ok := by
      cases hb : bs ⟨k, hkn⟩ <;>
        wram_exec [tailBody, tailLoad, tailInc, setFail, hp, hj, ho, hz, hbit, hb] <;>
        wram_simp [Nat.add_assoc]
      simp
    obtain ⟨z, run, mem, p, j, flag⟩ := step
    obtain ⟨y, rest, keep, result⟩ :=
      ih (k + 1) z p j (by regs_frame) (by regs_frame) (by regs_frame)
        (by rwa [mem]) (by omega)
    have go : (Cond.lt jIdx rcReg).Holds x := by
      change x.regs jIdx < x.regs rcReg
      omega
    refine ⟨y, (ExecWithin.loop_iter go run rest).mono (by omega), keep.trans mem, ?_⟩
    have splitAt : (∀ i : Fin n, k ≤ i.val → bs i = false) ↔
        bs ⟨k, hkn⟩ = false ∧ ∀ i : Fin n, k + 1 ≤ i.val → bs i = false := by
      refine ⟨fun h => ⟨h _ le_rfl, fun i hi => h i (by omega)⟩, fun h i hi => ?_⟩
      rcases hi.eq_or_lt with he | hl
      · rw [show i = ⟨k, hkn⟩ from Fin.ext he.symm]
        exact h.1
      · exact h.2 i hl
    simp only [result, flag, splitAt]
    cases bs ⟨k, hkn⟩ <;> simp

private theorem tail_exec {w outB deg r q n : ℕ} (dir : DirectoryTape.Rec outB deg r q n)
    (base : ℕ) (x : Data 16)
    (hp : x.regs payPtr = base) (hr : x.regs rcReg = n) (ho : x.regs one = 1)
    (hz : x.regs zero = 0) (hok : x.regs ok = 1) (ht : x.regs total = DirectoryTape.total dir)
    (bits : ∀ i : Fin n, x.mem (base + i.val) = (dir.2 i).toNat)
    (fits : Fits w (base + n)) (hN : Fits w n) :
    ∃ y, ExecWithin w tailCheck x y (8 * n + 9) ∧
      y.mem = x.mem ∧ y.regs ok = (decide (DirectoryTape.PubOK dir)).toNat := by
  wram_exec [tailCheck, setFail, tailPrep, hr, ht, hp]
  · have h : ¬DirectoryTape.PubOK dir := fun h => by have := h.1; omega
    wram_simp [decide_eq_false h, Bool.toNat_false]
  · have h : DirectoryTape.total dir ≤ n := by omega
    wram_call (tail_loop dir.2 base (DirectoryTape.total dir)) [hr, ho, hz, bits] with y ⟨m, res⟩
    refine ⟨by omega, m, ?_⟩
    rw [res]
    split
    · next hall =>
      rw [decide_eq_true (show DirectoryTape.PubOK dir from ⟨h, hall⟩)]
      exact hok
    · next hbad =>
      rw [decide_eq_false (show ¬DirectoryTape.PubOK dir from fun h => hbad h.2)]
      rfl

theorem exec {w outB deg r qDir Rc : ℕ} (dir : DirectoryTape.Rec outB deg r qDir Rc)
    (dirBase payBase widthBase startBase : ℕ) (x : Data 16)
    (hDirPtr : x.regs dirPtr = dirBase) (hPayPtr : x.regs payPtr = payBase)
    (hWPtr : x.regs wPtr = widthBase) (hSPtr : x.regs sPtr = startBase)
    (hECnt : x.regs eCnt = outB * deg * 2 ^ r) (hQ : x.regs qReg = qDir)
    (hRc : x.regs rcReg = Rc)
    (hDirBits : ∀ (a : Arc outB deg r) (j : Fin qDir),
      x.mem (dirBase + ((arcNumber outB deg r a).val * qDir + j.val)) = (dir.1 a j).toNat)
    (hPayBits : ∀ i : Fin Rc, x.mem (payBase + i.val) = (dir.2 i).toNat)
    (hFitPow : Fits w (2 ^ qDir))
    (hFitDir : Fits w (dirBase + outB * deg * 2 ^ r * qDir))
    (hFitPay : Fits w (payBase + Rc))
    (hFitW : Fits w (widthBase + outB * deg * 2 ^ r))
    (hFitS : Fits w (startBase + outB * deg * 2 ^ r))
    (hFitTot : Fits w (outB * deg * 2 ^ r * 2 ^ qDir))
    (hFitRc : Fits w Rc)
    (hDisjDirW : dirBase + outB * deg * 2 ^ r * qDir ≤ widthBase ∨
      widthBase + outB * deg * 2 ^ r ≤ dirBase)
    (hDisjDirS : dirBase + outB * deg * 2 ^ r * qDir ≤ startBase ∨
      startBase + outB * deg * 2 ^ r ≤ dirBase)
    (hDisjPayW : payBase + Rc ≤ widthBase ∨ widthBase + outB * deg * 2 ^ r ≤ payBase)
    (hDisjPayS : payBase + Rc ≤ startBase ∨ startBase + outB * deg * 2 ^ r ≤ payBase)
    (hDisjWS : widthBase + outB * deg * 2 ^ r ≤ startBase ∨
      startBase + outB * deg * 2 ^ r ≤ widthBase) :
    let E := outB * deg * 2 ^ r
    ∃ y, ExecWithin w code x y (ticks E qDir Rc) ∧
      y.regs ok = (decide (DirectoryTape.PubOK dir)).toNat ∧
      (∀ i : Fin E, y.mem (widthBase + i.val) =
        DirectoryTape.width dir ((arcNumber outB deg r).symm i)) ∧
      (∀ i : Fin E, y.mem (startBase + i.val) =
        DirectoryTape.start dir ((arcNumber outB deg r).symm i)) ∧
      (∀ a, (a < widthBase ∨ widthBase + E ≤ a) →
        (a < startBase ∨ startBase + E ≤ a) → y.mem a = x.mem a) := by
  intro E
  let words := fun i : Fin E => dir.1 ((arcNumber outB deg r).symm i)
  have totalFit : Fits w (∑ i, DirectoryTape.lengths dir i) := by
    apply hFitTot.of_le
    calc
      _ ≤ ∑ _i : Fin E, 2 ^ qDir := Finset.sum_le_sum fun i _ =>
          (DirectoryTape.width_lt dir ((arcNumber _ _ _).symm i)).le
      _ = E * 2 ^ qDir := by simp
  have read (i : Fin E) (j : Fin qDir) :
      x.mem (dirBase + (i.val * qDir + j.val)) = (words i j).toNat := by
    simpa only [Equiv.apply_symm_apply] using hDirBits ((arcNumber _ _ _).symm i) j
  wram_exec [code, init]
  wram_call (scan_loop words (DirectoryTape.lengths dir) (fun _ => rfl)
    dirBase widthBase startBase hFitDir hFitPow hFitW hFitS totalFit hDisjDirW hDisjDirS
    hDisjWS 0 (Nat.zero_le E)) [hDirPtr, hWPtr, hSPtr, hECnt, hQ, read]
    with z ⟨sum, cells, frame⟩
  simp only [Nat.add_zero] at frame
  rw [← DirectoryTape.total_eq_sum_lengths] at sum
  have pay (i : Fin Rc) : z.mem (payBase + i.val) = (dir.2 i).toNat := by
    rw [frame _ (by dsimp only [E]; omega) (by dsimp only [E]; omega)]
    exact hPayBits i
  wram_call (tail_exec dir payBase) [hPayPtr, hRc, sum, pay, hFitPay, hFitRc] with y ⟨mem, flag⟩
  simp only [Nat.sub_zero, ticks]
  refine ⟨by omega, flag, fun i => ?_, fun i => ?_, ?_⟩
  · rw [mem]
    exact (cells i (Nat.zero_le _)).1
  · rw [mem, DirectoryTape.start, Equiv.apply_symm_apply]
    exact (cells i (Nat.zero_le _)).2
  · rw [mem]
    exact frame

end DirectoryPrefix

/-! ### Part 3: `LayoutScan` -/

namespace LayoutScan

abbrev lowBank : Fin 10 → Fin 17 := Fin.castAdd 7
abbrev tabPtr : Fin 17 := 10
abbrev idx : Fin 17 := 11
abbrev count : Fin 17 := 12
abbrev one : Fin 17 := 13
abbrev lamAcc : Fin 17 := 14
abbrev lamPow : Fin 17 := 15
abbrev tmp : Fin 17 := 16

private def init : Code .exact 17 :=
  ram_exact[idx ← #0; one ← #1; lamAcc ← #0; lamPow ← #1]

private def stepLoad : Code .exact 17 :=
  .seq (.op (.load (lowBank 0) tabPtr))
    (.seq (.op (.exactBin .add tabPtr tabPtr one))
      (.seq (.op (.load (lowBank 1) tabPtr))
        (.op (.exactBin .add tabPtr tabPtr one))))

private def stepUpd : Code .exact 17 :=
  .seq (.op (.exactBin .mul tmp (lowBank NativeLayout.result) lamPow))
    (.seq (.op (.exactBin .add lamAcc lamAcc tmp))
      (.seq (.op (.exactBin .add lamPow lamPow lamPow))
        (.op (.exactBin .add idx idx one))))

private def stepBody : Code .exact 17 :=
  .seq stepLoad (.seq (NativeLayout.code.rename lowBank) stepUpd)

/-- Read-only scan of `count` `(wb_k, motifs_k)` pairs calling `NativeLayout.code`,
accumulating `BitString.lsbValue layouts` into `lamAcc`. -/
def code : Code .exact 17 :=
  .seq init (.loop (.lt idx count) stepBody)

/-- Tick budget for scanning `motifsList`. -/
def ticks (motifsList : List ℕ) : ℕ :=
  (motifsList.map fun n => 51 * n + 19).sum + 6

theorem exec {w : ℕ} (tabBase : ℕ) (stages : List (ℕ × ℕ))
    (widths : (k : Fin stages.length) → Fin stages[k.val].2 → Supply → ℕ)
    (W : ℕ) (x : Data 17)
    (hTab : x.regs tabPtr = tabBase) (hCnt : x.regs count = stages.length)
    (hTable : ∀ k : Fin stages.length,
      x.mem (tabBase + 2 * k.val) = stages[k.val].1 ∧
      x.mem (tabBase + 2 * k.val + 1) = stages[k.val].2)
    (hRows : ∀ (k : Fin stages.length) (i : Fin stages[k.val].2) (j : Fin 8),
      x.mem (stages[k.val].1 + 8 * i.val + j.val) = widths k i (NativeAdmission.supplyOrder j))
    (hBounded : ∀ k i e, widths k i e ≤ W)
    (hFitTab : Fits w (tabBase + 2 * stages.length))
    (hFitStages : ∀ k : Fin stages.length,
      Fits w (stages[k.val].1 + 8 * stages[k.val].2) ∧
      Fits w (stages[k.val].2 * (41 * W ^ 2)))
    (hFit20 : Fits w 20)
    (hFitPow : Fits w (2 ^ stages.length)) :
    let layouts : List Bool := List.ofFn fun k : Fin stages.length => cheaperLayout (widths k)
    ∃ y, ExecWithin w code x y (ticks (stages.map Prod.snd)) ∧
      y.mem = x.mem ∧ y.regs lamAcc = BitString.lsbValue layouts := by
  intro layouts
  suffices hLoop : ∀ k ≤ stages.length, ∀ z : Data 17,
      z.mem = x.mem → z.regs tabPtr = tabBase + 2 * k → z.regs idx = k →
      z.regs count = stages.length → z.regs one = 1 →
      z.regs lamAcc = BitString.lsbValue (layouts.take k) → z.regs lamPow = 2 ^ k →
      ∃ y, ExecWithin w (.loop (.lt idx count) stepBody) z y
          (((stages.drop k).map fun p => 51 * p.2 + 19).sum + 2) ∧
        y.mem = x.mem ∧ y.regs lamAcc = BitString.lsbValue layouts by
    wram_exec [code, init]
    wram_call (hLoop 0 (Nat.zero_le _)) [hTab, hCnt, BitString.lsbValue] with y ⟨m, val⟩
    refine ⟨?_, m, val⟩
    simp only [ticks, List.drop_zero, List.map_map, Function.comp_def]
    omega
  intro k hk
  induction hdiff : stages.length - k generalizing k with
  | zero =>
    intro z hm _ hi hc _ ha _
    have hkeq : k = stages.length := by omega
    rw [hkeq] at hi ha
    refine ⟨z, (ExecWithin.loop_exit ?_).mono (by simp), hm, ?_⟩
    · change ¬z.regs idx < z.regs count
      rw [hi, hc]
      exact Nat.lt_irrefl _
    · rw [ha, show layouts.take stages.length = layouts by simp [layouts]]
  | succ d ih =>
    intro z hm ht hi hc ho ha hp
    have hklt : k < stages.length := by omega
    have hgo : (Cond.lt idx count).Holds z := by
      change z.regs idx < z.regs count
      rw [hi, hc]; omega
    let kFin : Fin stages.length := ⟨k, hklt⟩
    obtain ⟨next, sumFit, powFit⟩ := read_bit (fun i => cheaperLayout (widths i)) k hklt hFitPow
    have step : ∃ y, ExecWithin w stepBody z y (51 * stages[k].2 + 17) ∧
        y.mem = x.mem ∧ y.regs tabPtr = tabBase + 2 * (k + 1) ∧ y.regs idx = k + 1 ∧
        y.regs count = stages.length ∧ y.regs one = 1 ∧
        y.regs lamAcc = BitString.lsbValue (layouts.take (k + 1)) ∧
        y.regs lamPow = 2 ^ (k + 1) := by
      obtain ⟨left, right⟩ : x.mem (tabBase + 2 * k) = stages[k].1 ∧
          x.mem (tabBase + 2 * k + 1) = stages[k].2 := hTable kFin
      wram_exec [stepBody, stepLoad, ht, ho, hm, left, right]
      wram_call (NativeLayout.exec (W := W) (base := stages[k].1) (widths kFin)) renamed
        (Fin.castAdd_injective 10 7)
        [hRows kFin, hBounded kFin, (hFitStages kFin).1, (hFitStages kFin).2, hm]
        with y ⟨⟨mem, result⟩, frame⟩
      wram_exec * [stepUpd, result]
      wram_simp * [next, layouts, kFin, pow_succ, Nat.mul_two]
      exact ⟨by omega, mem.trans hm, by omega⟩
    obtain ⟨zc, run, hmc, htc, hic, hcc, hoc, hac, hpc⟩ := step
    obtain ⟨y, hRunRest, hmy, hay⟩ :=
      ih (k + 1) (by omega) (by omega) zc hmc htc hic hcc hoc hac hpc
    have hdrop : stages.drop k = stages[k] :: stages.drop (k + 1) := List.drop_eq_getElem_cons hklt
    refine ⟨y, (ExecWithin.loop_iter hgo run hRunRest).mono ?_, hmy, hay⟩
    rw [hdrop]
    simp only [List.map_cons, List.sum_cons]
    omega

end LayoutScan

end Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob
