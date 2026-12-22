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
import CslibFrontier.Computability.WordRAM.SymbolicExec.Havoc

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
  let I (z : Data 6) : Prop :=
    let k := len - z.regs rem
    z.regs rem ≤ len ∧ z.regs src = src0 + k ∧ z.regs dst = dst0 + k ∧
      (∀ i < k, z.mem (dst0 + i) = x.mem (src0 + i)) ∧
      (∀ a, a < dst0 ∨ dst0 + k ≤ a → z.mem a = x.mem a)
  wram_loop_invariant I measure (fun z => z.regs rem) cost 5 [hSrc, hDst, hRem]
  · rintro v m ⟨hle, hs, hd, hcp, hfr⟩ hlt
    have hmem : m (src0 + (len - v rem)) = x.mem (src0 + (len - v rem)) := hfr _ (by omega)
    wram_exec [body, hs, hd, hmem]
    wram_simp
    refine ⟨⟨by omega, by omega, by omega, fun i hi => ?_, fun a ha => ?_⟩, by omega⟩
    · rcases (show i < len - v rem ∨ i = len - v rem by omega) with hi' | rfl
      · simpa [Data.write, Data.set, Data.havoc_mem,
          Function.update_of_ne (by omega : dst0 + i ≠ dst0 + (len - v rem))] using hcp i hi'
      · simp [Function.update_self]
    · simpa [Data.write, Data.set, Data.havoc_mem,
        Function.update_of_ne (by omega : a ≠ dst0 + (len - v rem))] using hfr a (by omega)
  · rintro v m ⟨hle, _, hd, hcp, hfr⟩ hstop
    have hz : v rem = 0 := by omega
    simp only [hz, Nat.sub_zero] at hd hcp hfr
    refine ⟨?_, hd, hcp, hfr⟩
    simp only [ticks]
    omega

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

private def tailBody : Code .exact 16 :=
  .seq ram_exact[tmp ← *payPtr]
    (.seq (.branch (.lt zero tmp) setFail (.op (.copy ok ok)))
      ram_exact[payPtr ← payPtr + one; jIdx ← jIdx + one])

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
  let I (k : ℕ) (z : Data 16) : Prop :=
    z.mem = x.mem ∧ z.regs dirPtr = dirBase + k ∧
      z.regs val = BitString.lsbValue ((List.ofFn f).take k) ∧ z.regs pow2 = 2 ^ k
  wram_loop_count I limit qDir cost 6
    [hDir, hQ, hOne, hJ0, hVal0, hPow0, List.take_zero, BitString.lsbValue, pow_zero]
  · rintro k hk v m hj ⟨hm, hd, hv, hp⟩
    have hbit : m (dirBase + k) = (f ⟨k, hk⟩).toNat := hm ▸ hBits ⟨k, hk⟩
    obtain ⟨next, sumFit, powFit⟩ := read_bit f k hk hFitPow
    wram_exec [innerBody, hj, hd, hv, hp, hOne, hbit]
    wram_simp
    exact ⟨hm, by omega, next.symm, by rw [← Nat.mul_two, ← pow_succ]⟩
  · rintro v m _ ⟨hm, hd, hv, _⟩
    exact ⟨by omega, hm, hd, by
      simpa only [List.take_of_length_le (List.length_ofFn.le)] using hv⟩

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

private theorem tail_loop {w n : ℕ} (bs : BitString n) (base k0 : ℕ) (x : Data 16)
    (hk0 : k0 ≤ n) (hp : x.regs payPtr = base + k0) (hj : x.regs jIdx = k0)
    (hr : x.regs rcReg = n) (ho : x.regs one = 1) (hz : x.regs zero = 0)
    (hok : x.regs ok = 1) (bits : ∀ i : Fin n, x.mem (base + i.val) = (bs i).toNat)
    (fits : Fits w (base + n)) (hN : Fits w n) :
    ∃ y, ExecWithin w (.loop (.lt jIdx rcReg) tailBody) x y (8 * (n - k0) + 2) ∧
      y.mem = x.mem ∧ y.regs ok = if ∀ i : Fin n, k0 ≤ i.val → bs i = false then 1 else 0 := by
  let I (k : ℕ) (z : Data 16) : Prop := k0 ≤ k ∧ z.mem = x.mem ∧ z.regs payPtr = base + k ∧
    z.regs ok = if ∀ i : Fin n, k0 ≤ i.val → i.val < k → bs i = false then 1 else 0
  wram_loop_count I limit n cost 6 [hp, hj, hr, ho, hz, hok]
  · exact ⟨le_rfl, (ite_eq_left fun _ h1 h2 => by omega).symm⟩
  · rintro k hk v m hj' ⟨hge, hm, hp', hflag⟩
    cases hb : bs ⟨k, hk⟩ <;>
      wram_exec [tailBody, setFail, hj', hp', ho, hz, hm ▸ bits ⟨k, hk⟩, hb] <;> wram_simp
    · exact ⟨by omega, hm, by omega, hflag.trans (if_congr ⟨fun h i h1 h2 =>
        (show i.val < k ∨ i.val = k by omega).elim (h i h1)
          (fun e => (Fin.ext e : i = ⟨k, hk⟩) ▸ hb), fun h i h1 h2 => h i h1 (by omega)⟩ rfl rfl)⟩
    · exact ⟨by omega, hm, by omega,
        (ite_eq_right fun h => by simpa [hb] using h ⟨k, hk⟩ hge (Nat.lt_succ_self k)).symm⟩
  · rintro v m _ ⟨_, hm, _, hflag⟩
    exact ⟨by omega, hm, hflag.trans (if_congr
      ⟨fun h i hi => h i hi i.isLt, fun h i hi _ => h i hi⟩ rfl rfl)⟩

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
  · have hle : DirectoryTape.total dir ≤ n := by omega
    wram_call (tail_loop dir.2 base (DirectoryTape.total dir)) [hr, ho, hz, hok, bits] with y ⟨m, r⟩
    refine ⟨by omega, m, r.trans ?_⟩
    split_ifs with hall
    · exact (decide_eq_true (show DirectoryTape.PubOK dir from ⟨hle, hall⟩)).symm ▸ rfl
    · exact (decide_eq_false (show ¬DirectoryTape.PubOK dir from fun h => hall h.2)).symm ▸ rfl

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
  have hE : E = outB * deg * 2 ^ r := rfl
  let words (i : Fin E) := dir.1 ((arcNumber outB deg r).symm i)
  let lens := DirectoryTape.lengths dir
  have totalFit : Fits w (∑ i, lens i) := hFitTot.of_le <|
    (Finset.sum_le_sum fun i _ => (DirectoryTape.width_lt dir _).le).trans (by simp)
  have read (i : Fin E) (j : Fin qDir) :
      x.mem (dirBase + (i.val * qDir + j.val)) = (words i j).toNat := by
    simpa only [Equiv.apply_symm_apply] using hDirBits ((arcNumber _ _ _).symm i) j
  wram_exec [code, init]
  let I (k : ℕ) (z : Data 16) : Prop :=
    z.regs dirPtr = dirBase + k * qDir ∧ z.regs wPtr = widthBase + k ∧
      z.regs sPtr = startBase + k ∧
      (∃ hk : k ≤ E, z.regs total = ∑ i : Fin k, lens (Fin.castLE hk i)) ∧
      (∀ i : Fin E, i.val < k → z.mem (widthBase + i.val) = lens i ∧
        z.mem (startBase + i.val) = Packing.offset lens id i) ∧
      ∀ a, (a < widthBase ∨ widthBase + k ≤ a) → (a < startBase ∨ startBase + k ≤ a) →
        z.mem a = x.mem a
  wram_loop_count I limit E cost (8 * qDir + 11) [hDirPtr, hWPtr, hSPtr, hECnt, hQ]
  · exact ⟨by simp, ⟨Nat.zero_le _, by simp⟩⟩
  · rintro k hk v m hi ⟨hp, hu, hs, ⟨_, ha⟩, hcells, hframe⟩
    let i : Fin E := ⟨k, hk⟩
    have space : k * qDir + qDir ≤ outB * deg * 2 ^ r * qDir := by
      simpa [Nat.succ_mul] using Nat.mul_le_mul_right qDir hk
    have room : Fits w (v total + BitString.lsbValue (List.ofFn (words i))) := by
      rw [ha, show BitString.lsbValue (List.ofFn (words i)) = lens i from rfl,
        ← Packing.offset_id_eq_sum lens ⟨k, hk⟩]
      exact totalFit.of_le (Packing.offset_add_le_sum lens id i)
    have read' (j : Fin qDir) : m (dirBase + k * qDir + j.val) = (words i j).toNat := by
      have := j.isLt
      exact (hframe _ (by omega) (by omega)).trans (Nat.add_assoc .. ▸ read i j)
    wram_call (entry_exec (words i) (dirBase + k * qDir) (widthBase + k) (startBase + k) k
      (v total) ..) framed [hp, hu, hs, hi, hQ, read', hFitPow, room]
      with v' m' ⟨hd, hw, hst, hidx, hsum, hmem⟩
    · have hlen : BitString.lsbValue (List.ofFn (words i)) = lens i := rfl
      rw [hlen] at hsum hmem
      have hupd (a) (h1 : a ≠ startBase + k) (h2 : a ≠ widthBase + k) : m' a = m a := by
        rw [hmem, Function.update_of_ne h1, Function.update_of_ne h2]
      refine ⟨le_rfl, hidx, by rw [hd, Nat.succ_mul, Nat.add_assoc], by omega, by omega,
        ⟨hk, hsum.trans (ha ▸ (Fin.sum_univ_castSucc (fun j : Fin (k + 1) =>
          lens (Fin.castLE hk j))).symm)⟩, fun j hj => ?_, fun a _ _ =>
        (hupd a (by omega) (by omega)).trans (hframe a (by omega) (by omega))⟩
      rcases (show j.val < k ∨ j.val = k by omega) with hlt | heq
      · exact ⟨(hupd _ (by omega) (by omega)).trans (hcells j hlt).1,
          (hupd _ (by omega) (by omega)).trans (hcells j hlt).2⟩
      · obtain rfl : j = i := Fin.ext heq
        exact ⟨by simp [hmem, i, Function.update_of_ne (by omega : widthBase + k ≠ startBase + k)],
          by rw [hmem, Function.update_self, ha, Packing.offset_id_eq_sum]⟩
    · exact fun _ => trivial
  · rintro v m _ ⟨_, _, _, ⟨_, hsum⟩, hcells, hframe⟩
    have hsum' : v total = DirectoryTape.total dir :=
      hsum.trans (DirectoryTape.total_eq_sum_lengths dir).symm
    have pay (i : Fin Rc) : m (payBase + i.val) = (dir.2 i).toNat :=
      (hframe _ (by omega) (by omega)).trans (hPayBits i)
    wram_call (tail_exec dir payBase) [hPayPtr, hRc, hsum', pay, hFitPay, hFitRc] with y ⟨mem, flag⟩
    rw [Data.havoc_mem] at mem
    simp only [ticks, Nat.add_assoc, Nat.reduceAdd]
    exact ⟨by omega, flag, fun i => mem ▸ (hcells i i.isLt).1,
      fun i => mem ▸ by simpa [DirectoryTape.start] using (hcells i i.isLt).2,
      fun a h1 h2 => mem ▸ hframe a h1 h2⟩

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
      (.seq (.op (.load (lowBank 1) tabPtr)) (.op (.exactBin .add tabPtr tabPtr one))))

private def stepUpd : Code .exact 17 :=
  .seq (.op (.exactBin .mul tmp (lowBank NativeLayout.result) lamPow))
    (.seq (.op (.exactBin .add lamAcc lamAcc tmp))
      (.seq (.op (.exactBin .add lamPow lamPow lamPow)) (.op (.exactBin .add idx idx one))))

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
      x.mem (stages[k.val].1 + 8 * i.val + j.val) = widths k i (supplyOrder j))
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
  let I (z : Data 17) : Prop :=
    let k := z.regs idx
    k ≤ stages.length ∧ z.mem = x.mem ∧ z.regs tabPtr = tabBase + 2 * k ∧
      z.regs lamAcc = BitString.lsbValue (layouts.take k) ∧ z.regs lamPow = 2 ^ k
  let Φ (z : Data 17) : ℕ :=
    ((stages.drop (z.regs idx)).map fun p => 51 * p.2 + 19).sum
  have hCntP : stepBody.Preserves count :=
    ⟨by decide, NativeLayout.code.preserves_rename_of_forall_ne _ _ (by decide), by decide⟩
  have hOneP : stepBody.Preserves one :=
    ⟨by decide, NativeLayout.code.preserves_rename_of_forall_ne _ _ (by decide), by decide⟩
  have hNIdx : ¬stepBody.Preserves idx := fun h => absurd h.2.2 (by decide)
  have hNTab : ¬stepBody.Preserves tabPtr := fun h => absurd h.1 (by decide)
  have hNAcc : ¬stepBody.Preserves lamAcc := fun h => absurd h.2.2 (by decide)
  have hNPow : ¬stepBody.Preserves lamPow := fun h => absurd h.2.2 (by decide)
  wram_exec [code, init]
  wram_loop_potential I potential Φ
    [hCntP, hOneP, hNIdx, hNTab, hNAcc, hNPow, hTab, hCnt,
      List.take_zero, BitString.lsbValue, pow_zero]
  · rintro v m ⟨_, hm, ht, ha, hp⟩ hlt
    have hklt : v idx < stages.length := by omega
    let kFin : Fin stages.length := ⟨v idx, hklt⟩
    obtain ⟨next, sumFit, powFit⟩ :=
      read_bit (fun i => cheaperLayout (widths i)) (v idx) hklt hFitPow
    obtain ⟨left, right⟩ : x.mem (tabBase + 2 * v idx) = stages[v idx].1 ∧
        x.mem (tabBase + 2 * v idx + 1) = stages[v idx].2 := hTable kFin
    change WP w (.seq stepLoad (.seq (NativeLayout.code.rename lowBank) stepUpd)) _ _
    wram_exec [stepLoad, hOneP, hNIdx, hNTab, hNAcc, hNPow, ht, hm, left, right]
    wram_call (NativeLayout.exec (W := W) (base := stages[v idx].1) (widths kFin)) renamed
      (Fin.castAdd_injective 10 7)
      [hRows kFin, hBounded kFin, (hFitStages kFin).1, (hFitStages kFin).2, hm]
      with y ⟨⟨mem, result⟩, frame⟩
    wram_exec * [stepUpd, result]
    have hyt := frame tabPtr (by decide)
    wram_simp [Φ, hNIdx, hyt] at *
    refine ⟨⟨by omega, mem.trans hm, by omega, next.symm, by rw [← Nat.mul_two, ← pow_succ]⟩, ?_⟩
    rw [List.drop_eq_getElem_cons hklt]
    simp only [List.map_cons, List.sum_cons, kFin]
    omega
  · rintro v m ⟨hle, hm, _, ha, _⟩ hstop
    have hend : v idx = stages.length := by omega
    refine ⟨?_, hm, ?_⟩
    · wram_simp [Φ, ticks, List.drop_zero, List.map_map, Function.comp_def]
      omega
    · rwa [hend, List.take_of_length_le
        (show layouts.length ≤ stages.length from List.length_ofFn.le)] at ha

end LayoutScan

end Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob
