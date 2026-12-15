/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeLocalDirectoryCheck
public import CslibFrontier.Computability.WordRAM.Trace.CircuitDagSliceLocality
import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.ExactNotation
import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import CslibFrontier.Foundations.Data.List.Counting
import Mathlib.Tactic.FinCases

/-!
# Fixed-before-`n` WordRAM encoding and binary-search primitives (`D3a`)

This module provides six small, fixed-before-`n` exact-basis WordRAM blocks used by the local
job gatherer (`D3`–`D4`):

1. `CopyDelimitedBits.code` (`Code .exact 8`): copies `len` bits from `src` to `dst` encoded via
   `Cslib.Encoding.delimit` (`b ↦ [1, b]`, terminated by `[0]`).
2. `WriteDelimitNat.code` (`Code .exact 8`): writes `Cslib.Encoding.delimit (encNat val)` at `dst`.
3. `WriteEncListNatMem.code` (`Code .exact 10`): writes `encList encNat` of a contiguous memory
   array `[arrBase, arrBase + len)` at `dst`.
4. `WriteDelimitListNatMem.code` (`Code .exact 11`): writes `delimit (encList encNat ...)` of a
   contiguous memory array directly without a staging buffer.
5. `WriteDelimitListNatProg.code` (`Code .exact 11`): writes `delimit (encList encNat
   (List.range' startVal len))` directly without a staging buffer.
6. `FindLeafLoop.code` (`Code .exact 11`): read-only `O(d)` loop computing `findLeafRec tbl g`,
   which equals both `findLeafForGate` and `findLeafForArg` on `buildSortTraceAux` trees.
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob

open Cslib.WordRAM Cslib.Encoding

/-! ### Helper lemmas on `Nat.bits`, `delimit`, and `encList` -/

theorem nat_bits_pos {n : ℕ} (hn : 0 < n) :
    n.bits = decide (n % 2 = 1) :: (n / 2).bits := by
  induction n using Nat.binaryRec' with
  | zero => omega
  | bit b n h =>
    rw [Nat.bits_append_bit _ _ h, Nat.mod_two_of_bodd, Nat.bodd_bit,
      ← Nat.div2_val, Nat.div2_bit]
    cases b <;> rfl

theorem nat_bits_length_pos {n : ℕ} (hn : 0 < n) :
    n.bits.length = (n / 2).bits.length + 1 := by
  rw [nat_bits_pos hn, List.length_cons]

theorem delimit_eq_flatMap_append (bs : List Bool) :
    delimit bs = bs.flatMap (fun b => [true, b]) ++ [false] := rfl

theorem delimit_encList_encNat (xs : List ℕ) :
    delimit (encList encNat xs) =
      xs.flatMap (fun v => v.bits.flatMap (fun b => [true, true, true, b]) ++ [true, false]) ++
        [false] := by
  change (xs.flatMap (delimit ∘ encNat)).flatMap (fun b => [true, b]) ++ [false] = _
  rw [List.flatMap_assoc]
  simp only [Function.comp_apply, encNat_apply, delimit, List.flatMap_append, List.flatMap_assoc]
  rfl

/-- Bit-level write predicate: memory `[dst, dst + bs.length)` holds `bs.map Bool.toNat`. -/
def MemBits (mem : ℕ → ℕ) (dst : ℕ) (bs : List Bool) : Prop :=
  ∀ i : Fin bs.length, mem (dst + i.val) = (bs[i.val]).toNat

theorem memBits_nil (mem : ℕ → ℕ) (dst : ℕ) : MemBits mem dst [] :=
  fun i => (Nat.not_lt_zero _ i.isLt).elim

theorem memBits_append {mem : ℕ → ℕ} {dst : ℕ} {a b : List Bool}
    (ha : MemBits mem dst a) (hb : MemBits mem (dst + a.length) b) :
    MemBits mem dst (a ++ b) := fun i => by
  by_cases hi : i.val < a.length
  · rw [List.getElem_append_left hi]
    exact ha ⟨i.val, hi⟩
  · have hge : a.length ≤ i.val := Nat.le_of_not_lt hi
    have hlt : i.val - a.length < b.length := by
      have := i.isLt; simp only [List.length_append] at this; omega
    rw [List.getElem_append_right hge]
    have haddr : dst + i.val = dst + a.length + (i.val - a.length) := by omega
    rw [haddr]
    exact hb ⟨i.val - a.length, hlt⟩

theorem memBits_congr {mem₁ mem₂ : ℕ → ℕ} {dst : ℕ} {bs : List Bool}
    (h : MemBits mem₁ dst bs) (hEq : ∀ a, dst ≤ a → a < dst + bs.length → mem₂ a = mem₁ a) :
    MemBits mem₂ dst bs := fun i =>
  (hEq (dst + i.val) (Nat.le_add_right _ _) (Nat.add_lt_add_left i.isLt _)).trans (h i)

theorem memBits_singleton {mem : ℕ → ℕ} {dst : ℕ} {b : Bool} (h : mem dst = b.toNat) :
    MemBits mem dst [b] := fun i => by
  have hi : i.val = 0 := by have := i.isLt; simp only [List.length_singleton] at this; omega
  simpa [hi] using h

theorem memBits_pair {mem : ℕ → ℕ} {dst : ℕ} {b₀ b₁ : Bool}
    (h₀ : mem dst = b₀.toNat) (h₁ : mem (dst + 1) = b₁.toNat) :
    MemBits mem dst [b₀, b₁] := fun i => by
  rcases i with ⟨_ | _ | k, hk⟩
  · simpa using h₀
  · simpa using h₁
  · simp at hk

/-- A writer consumes a word per iteration. Its source is either memory at the cursor,
or the cursor itself. Only the first case requires separation from the output. -/
private theorem write_list {α : Type} {r w : ℕ} (ptr dst rem zero : Fin r)
    (P : Data r → Prop)
    (body : Code .exact r) (indirect : Bool) (value : α → ℕ)
    (encode : α → List Bool) (cost : α → ℕ)
    (step : ∀ v n a d (z : Data r),
      z.regs ptr = a → z.regs dst = d → z.regs rem = n + 1 →
      z.regs zero = 0 → P z →
      (if indirect then z.mem a else a) = value v → Fits w (value v) →
      Fits w n → Fits w (a + 1) →
      Fits w (d + (encode v).length) →
      ∃ y, ExecWithin w body z y (cost v) ∧ y.regs ptr = a + 1 ∧
        y.regs dst = d + (encode v).length ∧ y.regs rem = n ∧
        y.regs zero = 0 ∧ P y ∧
        MemBits y.mem d (encode v) ∧ ∀ j, j < d ∨ d + (encode v).length ≤ j → y.mem j = z.mem j)
    (xs : List α) (src start : ℕ) (x : Data r)
    (ha : x.regs ptr = src) (hd : x.regs dst = start) (hr : x.regs rem = xs.length)
    (hz : x.regs zero = 0) (consts : P x)
    (hV : ∀ i : Fin xs.length,
      (if indirect then x.mem (src + i.val) else src + i.val) = value xs[i.val])
    (hv : ∀ v ∈ xs, Fits w (value v)) (hSrc : Fits w (src + xs.length))
    (hDst : Fits w (start + (xs.flatMap encode).length))
    (hDis : indirect = true →
      src + xs.length ≤ start ∨ start + (xs.flatMap encode).length ≤ src) :
    ∃ y, ExecWithin w (.loop (.lt zero rem) body) x y ((xs.map fun v => cost v + 2).sum + 2) ∧
      y.regs dst = start + (xs.flatMap encode).length ∧ y.regs zero = 0 ∧ P y ∧
      MemBits y.mem start (xs.flatMap encode) ∧
      ∀ j, j < start ∨ start + (xs.flatMap encode).length ≤ j → y.mem j = x.mem j := by
  induction xs generalizing src start x with
  | nil =>
    refine ⟨x, (ExecWithin.loop_exit ?_).mono (by simp), by simpa using hd, hz, consts,
      memBits_nil _ _, fun _ _ => rfl⟩
    change ¬x.regs zero < x.regs rem
    simp [hz, hr]
  | cons v xs ih =>
    have go : (Cond.lt zero rem).Holds x := by
      change x.regs zero < x.regs rem
      simp [hz, hr]
    simp only [List.flatMap_cons, List.length_append, List.length_cons] at hSrc hDst hDis ⊢
    obtain ⟨z, run, a, d, n, z0, cz, bits, frame⟩ :=
      step v xs.length src start x ha hd hr hz consts
        (by simpa using hV ⟨0, Nat.zero_lt_succ _⟩) (hv v (by simp)) (hSrc.of_le (by omega))
        (hSrc.of_le (by omega)) (hDst.of_le (by omega))
    have tail (i : Fin xs.length) :
        (if indirect then z.mem (src + 1 + i.val) else src + 1 + i.val) = value xs[i.val] := by
      have hi := i.isLt
      have h := hV ⟨i.val + 1, Nat.succ_lt_succ hi⟩
      split
      · next hmem =>
        specialize hDis hmem
        rw [frame _ (by omega), Nat.add_assoc]
        simpa [hmem, Nat.add_comm 1 i.val] using h
      · next hdirect =>
        rw [Nat.add_assoc]
        simpa [hdirect, Nat.add_comm 1 i.val] using h
    obtain ⟨y, rest, dy, y0, y1, words, keep⟩ :=
      ih _ _ z a d n z0 cz tail (fun u hu => hv u (List.mem_cons_of_mem _ hu))
        (hSrc.of_le (by omega)) (hDst.of_le (by omega)) (by intro h; specialize hDis h; omega)
    refine ⟨y, (ExecWithin.loop_iter go run rest).mono ?_, by omega, y0, y1, ?_, ?_⟩
    · simp only [List.map_cons, List.sum_cons]
      omega
    · exact memBits_append (memBits_congr bits fun j _ hj => keep j (Or.inl hj)) words
    · exact fun j hj => (keep j (by omega)).trans (frame j (by omega))

/-- Append a terminal zero to the bits already written and preserve memory outside the result. -/
private theorem finish_write {r w : ℕ} (dst zero one : Fin r) (start : ℕ) (mem : ℕ → ℕ)
    {bits bs : List Bool} (enc : bs = bits ++ [false]) (z : Data r)
    (hd : z.regs dst = start + bits.length) (hz : z.regs zero = 0) (ho : z.regs one = 1)
    (written : MemBits z.mem start bits)
    (frame : ∀ j, j < start ∨ start + bits.length ≤ j → z.mem j = mem j)
    (fits : Fits w (start + bs.length)) :
    ∃ y, ExecWithin w (ram_exact[*dst ← zero; dst ← dst + one]) z y 2 ∧
      y.regs dst = start + bs.length ∧ MemBits y.mem start bs ∧
      ∀ j, j < start ∨ start + bs.length ≤ j → y.mem j = mem j := by
  subst bs
  simp only [List.length_append, List.length_cons, List.length_nil] at fits ⊢
  wram_exec [hd, hz, ho]
  wram_simp [Nat.add_assoc]
  constructor
  · refine memBits_append (memBits_congr written ?_) (memBits_singleton (by simp))
    intro j _ hj
    rw [Function.update_of_ne (by omega)]
  · intro j hj
    have hj' := frame j (by omega)
    wram_simp [hj']

private theorem length_tag (bs : List Bool) :
    (bs.flatMap fun b => [true, b]).length = 2 * bs.length := by
  rw [List.length_flatMap_of_forall_length_eq (k := 2) (by intros; rfl), Nat.mul_comm]

/-! ### Part 1: `CopyDelimitedBits` -/

namespace CopyDelimitedBits

abbrev src : Fin 8 := 0
abbrev dst : Fin 8 := 1
abbrev rem : Fin 8 := 2
abbrev one : Fin 8 := 3
abbrev zero : Fin 8 := 4
abbrev tmp : Fin 8 := 5
abbrev dstEnd : Fin 8 := 6
abbrev scratch : Fin 8 := 7

private def init : Code .exact 8 :=
  ram_exact[one ← #1; zero ← #0]

private def body : Code .exact 8 :=
  ram_exact[tmp ← *src; *dst ← one; dst ← dst + one; *dst ← tmp; dst ← dst + one;
    src ← src + one; rem ← rem - one]

private def finish : Code .exact 8 :=
  ram_exact[*dst ← zero; dst ← dst + one]

/-- Copy `rem` bits from `src` to `dst` as `delimit bits`, advancing `dst` by `2 * rem + 1`. -/
def code : Code .exact 8 :=
  .seq init (.seq (.loop (.lt zero rem) body) finish)

/-- Tick budget for delimiting `len` bits. -/
def ticks (len : ℕ) : ℕ := 9 * len + 6

theorem exec {w : ℕ} (src0 dst0 : ℕ) (bs : List Bool) (x : Data 8)
    (hSrc : x.regs src = src0) (hDst : x.regs dst = dst0) (hRem : x.regs rem = bs.length)
    (hBits : MemBits x.mem src0 bs)
    (hFitSrc : Fits w (src0 + bs.length))
    (hFitDst : Fits w (dst0 + (2 * bs.length + 1)))
    (hDisj : src0 + bs.length ≤ dst0 ∨ dst0 + (2 * bs.length + 1) ≤ src0)
    (h1 : Fits w 1) :
    ∃ y, ExecWithin w code x y (ticks bs.length) ∧
      y.regs dst = dst0 + (delimit bs).length ∧
      MemBits y.mem dst0 (delimit bs) ∧
      (∀ a, a < dst0 ∨ dst0 + (delimit bs).length ≤ a → y.mem a = x.mem a) := by
  have step (b : Bool) (n a d : ℕ) (z : Data 8)
      (ha : z.regs src = a) (hd : z.regs dst = d) (hr : z.regs rem = n + 1)
      (hz : z.regs zero = 0) (ho : z.regs one = 1)
      (head : z.mem a = b.toNat) (hn : Fits w n) (hs : Fits w (a + 1)) (hD : Fits w (d + 2)) :
      ∃ y, ExecWithin w body z y 7 ∧ y.regs src = a + 1 ∧ y.regs dst = d + 2 ∧
        y.regs rem = n ∧ y.regs zero = 0 ∧ y.regs one = 1 ∧
        MemBits y.mem d [true, b] ∧ ∀ j, j < d ∨ d + 2 ≤ j → y.mem j = z.mem j := by
    wram_exec [body, ha, hd, hr, ho, head]
    wram_simp [hz, ho, Nat.add_assoc]
    constructor
    · apply memBits_pair <;> simp
    · intro j hj
      wram_simp
  have hInit : ∃ z, ExecWithin w init x z 2 ∧ z.mem = x.mem ∧ z.regs src = src0 ∧
      z.regs dst = dst0 ∧ z.regs rem = bs.length ∧ z.regs zero = 0 ∧ z.regs one = 1 := by
    wram_exec [init]
    exact ⟨rfl, hSrc, hDst, hRem, rfl, rfl⟩
  obtain ⟨z, runInit, mem, hs, hd, hr, hz, ho⟩ := hInit
  obtain ⟨z', run, next, hzero, hone, written, frame⟩ :=
    write_list src dst rem zero (fun z => z.regs one = 1) body true Bool.toNat
      (fun b => [true, b]) (fun _ => 7)
      (fun b n a d z ha hd hr hz ho head _ => step b n a d z ha hd hr hz ho head)
      bs src0 dst0 z hs hd hr hz ho (by rw [mem]; exact hBits)
      (fun b _ => h1.of_le (by cases b <;> decide)) hFitSrc
      (hFitDst.of_le (by rw [length_tag]; omega)) (by intro; rw [length_tag]; omega)
  obtain ⟨y, done, result⟩ := finish_write dst zero one dst0 z.mem
    (delimit_eq_flatMap_append bs) z' next hzero hone written frame
    (by rwa [length_delimit])
  rw [mem] at result
  rw [List.map_const', List.sum_replicate_nat] at run
  exact ⟨y, (runInit.seq (run.seq done)).mono (by unfold ticks; omega), result⟩

end CopyDelimitedBits

/-- Each iteration emits a fixed-width tag for the low bit and shifts the value right.
The invariant carries the caller's registers through the loop. -/
private theorem write_bits {r w : ℕ} (val dst zero : Fin r) (body : Code .exact r)
    (tag : Bool → List Bool) (width cost : ℕ) (hlen : ∀ b, (tag b).length = width)
    (P : Data r → Prop) (v cur : ℕ) (z : Data r)
    (hv : z.regs val = v) (hd : z.regs dst = cur) (hz : z.regs zero = 0) (hP : P z)
    (hFitV : Fits w v) (hFit : Fits w (cur + width * v.bits.length))
    (step : ∀ u pos (x : Data r), x.regs val = u → x.regs dst = pos → x.regs zero = 0 → P x →
      Fits w u → Fits w (pos + width) →
      ∃ y, ExecWithin w body x y cost ∧ y.regs val = u / 2 ∧ y.regs dst = pos + width ∧
        y.regs zero = 0 ∧ P y ∧ MemBits y.mem pos (tag (decide (u % 2 = 1))) ∧
        ∀ a, a < pos ∨ pos + width ≤ a → y.mem a = x.mem a) :
    ∃ y, ExecWithin w (.loop (.lt zero val) body) z y ((cost + 2) * v.bits.length + 2) ∧
      y.regs dst = cur + width * v.bits.length ∧ y.regs zero = 0 ∧ P y ∧
      MemBits y.mem cur (v.bits.flatMap tag) ∧
      ∀ a, a < cur ∨ cur + width * v.bits.length ≤ a → y.mem a = z.mem a := by
  induction v using Nat.strong_induction_on generalizing cur z with
  | ind u ih =>
    by_cases hu : u = 0
    · subst hu
      refine ⟨z, (ExecWithin.loop_exit ?_).mono (by simp), by simpa using hd,
        hz, hP, by simpa using memBits_nil z.mem cur, fun _ _ => rfl⟩
      change ¬z.regs zero < z.regs val
      simp [hz, hv]
    have hpos := Nat.pos_of_ne_zero hu
    have hgo : (Cond.lt zero val).Holds z := by
      change z.regs zero < z.regs val
      rwa [hz, hv]
    have hlen' := nat_bits_length_pos hpos
    rw [hlen', Nat.mul_succ] at hFit
    obtain ⟨x, run, vx, dx, zx, px, bits, frame⟩ :=
      step u cur z hv hd hz hP hFitV (hFit.of_le (by omega))
    obtain ⟨y, rest, dy, zy, py, tail, keep⟩ :=
      ih (u / 2) (Nat.div_lt_self hpos (by decide)) (cur + width) x vx dx zx px
        (hFitV.of_le (Nat.div_le_self ..)) (hFit.of_le (by omega))
    refine ⟨y, (ExecWithin.loop_iter hgo run rest).mono (by rw [hlen', Nat.mul_succ]; omega),
      by rw [hlen', Nat.mul_succ]; omega, zy, py, ?_, ?_⟩
    · rw [nat_bits_pos hpos, List.flatMap_cons]
      exact memBits_append
        (memBits_congr bits fun a _ hi => keep a (Or.inl (by rwa [hlen] at hi)))
        (by rw [hlen]; exact tail)
    · intro a ha
      rw [hlen', Nat.mul_succ] at ha
      exact (keep a (by omega)).trans (frame a (by omega))

private theorem mod_two_toNat (u : ℕ) : u % 2 = (decide (u % 2 = 1)).toNat := by
  rw [Nat.mod_two_of_bodd]
  cases u.bodd <;> rfl

/-! ### Part 2: `WriteDelimitNat` -/

namespace WriteDelimitNat

abbrev val : Fin 8 := 0
abbrev dst : Fin 8 := 1
abbrev zero : Fin 8 := 2
abbrev one : Fin 8 := 3
abbrev two : Fin 8 := 4
abbrev bit : Fin 8 := 5
abbrev tmp : Fin 8 := 6
abbrev unused : Fin 8 := 7

private def init : Code .exact 8 :=
  ram_exact[zero ← #0; one ← #1; two ← #2]

private def body : Code .exact 8 :=
  ram_exact[bit ← val % two; val ← val / two; *dst ← one; dst ← dst + one;
    *dst ← bit; dst ← dst + one]

private def finish : Code .exact 8 :=
  ram_exact[*dst ← zero; dst ← dst + one]

/-- Write `delimit (encNat val)` at `dst`, advancing `dst` by `2 * val.bits.length + 1`. -/
def code : Code .exact 8 :=
  .seq init (.seq (.loop (.lt zero val) body) finish)

/-- Tick budget for writing `delimit (encNat v)`. -/
def ticks (v : ℕ) : ℕ := 8 * v.bits.length + 7

private theorem inner_exec {w : ℕ} (v cur : ℕ) (z : Data 8)
    (hv : z.regs val = v) (hd : z.regs dst = cur)
    (hz : z.regs zero = 0) (ho : z.regs one = 1) (ht : z.regs two = 2)
    (hFitV : Fits w v) (hFit2 : Fits w 2) (hFit : Fits w (cur + 2 * v.bits.length)) :
    ∃ y, ExecWithin w (.loop (.lt zero val) body) z y (8 * v.bits.length + 2) ∧
      y.regs dst = cur + 2 * v.bits.length ∧ y.regs zero = 0 ∧
      (y.regs one = 1 ∧ y.regs two = 2) ∧
      MemBits y.mem cur (v.bits.flatMap fun b => [true, b]) ∧
      ∀ a, a < cur ∨ cur + 2 * v.bits.length ≤ a → y.mem a = z.mem a := by
  refine write_bits val dst zero body (fun b => [true, b]) 2 6 (fun _ => rfl)
    (fun x => x.regs one = 1 ∧ x.regs two = 2)
    v cur z hv hd hz ⟨ho, ht⟩ hFitV hFit ?_
  rintro u pos x hval hdst hzero ⟨ho, ht⟩ hvalFit hdstFit
  wram_exec [body, hval, hdst, ho, ht, hFit2.of_le (by omega : u % 2 ≤ 2)]
  wram_simp [hzero, ho, ht, Nat.add_assoc]
  constructor
  · intro i
    fin_cases i <;> simp [← mod_two_toNat]
  · intro a hout
    wram_simp

theorem exec {w : ℕ} (v dst0 : ℕ) (x : Data 8)
    (hVal : x.regs val = v) (hDst : x.regs dst = dst0)
    (hFitVal : Fits w v)
    (hFitDst : Fits w (dst0 + (2 * v.bits.length + 1))) (hFit2 : Fits w 2) :
    ∃ y, ExecWithin w code x y (ticks v) ∧
      y.regs dst = dst0 + (delimit (encNat v)).length ∧
      MemBits y.mem dst0 (delimit (encNat v)) ∧
      (∀ a, a < dst0 ∨ dst0 + (delimit (encNat v)).length ≤ a → y.mem a = x.mem a) := by
  have hInit : ∃ z0, ExecWithin w init x z0 3 ∧
      z0.mem = x.mem ∧ z0.regs val = v ∧ z0.regs dst = dst0 ∧
      z0.regs zero = 0 ∧ z0.regs one = 1 ∧ z0.regs two = 2 := by
    wram_exec [init]
    exact ⟨rfl, hVal, hDst, rfl, rfl, rfl⟩
  obtain ⟨z0, hRun0, hm0, hV0, hD0, hZ0, hO0, hT0⟩ := hInit
  obtain ⟨z1, hRunL, hD1, hZ1, ⟨hO1, _⟩, hTag1, hFr1⟩ :=
    inner_exec v dst0 z0 hV0 hD0 hZ0 hO0 hT0 hFitVal hFit2 (hFitDst.of_le (by omega))
  rw [encNat_apply]
  obtain ⟨y, done, result⟩ := finish_write dst zero one dst0 z0.mem
    (delimit_eq_flatMap_append v.bits) z1 (by rwa [length_tag]) hZ1 hO1 hTag1
    (by rwa [length_tag]) (by rwa [length_delimit])
  rw [hm0] at result
  exact ⟨y, (hRun0.seq (hRunL.seq done)).mono (by unfold ticks; omega), result⟩

end WriteDelimitNat

/-! ### Part 3: `WriteEncListNatMem` -/

namespace WriteEncListNatMem

abbrev arrPtr : Fin 10 := 0
abbrev dst : Fin 10 := 1
abbrev rem : Fin 10 := 2
abbrev zero : Fin 10 := 3
abbrev one : Fin 10 := 4
abbrev two : Fin 10 := 5
abbrev val : Fin 10 := 6
abbrev bit : Fin 10 := 7
abbrev tmp1 : Fin 10 := 8
abbrev tmp2 : Fin 10 := 9

private def init : Code .exact 10 :=
  ram_exact[zero ← #0; one ← #1; two ← #2]

private def innerBody : Code .exact 10 :=
  ram_exact[bit ← val % two; val ← val / two; *dst ← one; dst ← dst + one;
    *dst ← bit; dst ← dst + one]

private def outerBody : Code .exact 10 :=
  .seq (ram_exact[val ← *arrPtr; arrPtr ← arrPtr + one; rem ← rem - one])
    (.seq (.loop (.lt zero val) innerBody) (ram_exact[*dst ← zero; dst ← dst + one]))

/-- Write `encList encNat` of the `rem` words starting at `arrPtr` into `dst`. -/
def code : Code .exact 10 :=
  .seq init (.loop (.lt zero rem) outerBody)

/-- Tick budget for writing `encList encNat xs`. -/
def ticks (xs : List ℕ) : ℕ :=
  (xs.map fun v => 8 * v.bits.length + 9).sum + 5

private theorem inner_exec {w : ℕ} (v cur : ℕ) (z : Data 10)
    (hv : z.regs val = v) (hd : z.regs dst = cur)
    (hz : z.regs zero = 0) (ho : z.regs one = 1) (ht : z.regs two = 2)
    (hFitV : Fits w v) (hFit2 : Fits w 2) (hFit : Fits w (cur + 2 * v.bits.length)) :
    ∃ y, ExecWithin w (.loop (.lt zero val) innerBody) z y (8 * v.bits.length + 2) ∧
      y.regs dst = cur + 2 * v.bits.length ∧ y.regs zero = 0 ∧
      (y.regs one = 1 ∧ y.regs two = 2 ∧
        y.regs arrPtr = z.regs arrPtr ∧ y.regs rem = z.regs rem) ∧
      MemBits y.mem cur (v.bits.flatMap fun b => [true, b]) ∧
      ∀ a, a < cur ∨ cur + 2 * v.bits.length ≤ a → y.mem a = z.mem a := by
  refine write_bits val dst zero innerBody (fun b => [true, b]) 2 6 (fun _ => rfl)
    (fun x => x.regs one = 1 ∧ x.regs two = 2 ∧
        x.regs arrPtr = z.regs arrPtr ∧ x.regs rem = z.regs rem)
    v cur z hv hd hz ⟨ho, ht, rfl, rfl⟩ hFitV hFit ?_
  rintro u pos x hval hdst hzero ⟨ho, ht, ha, hr⟩ hvalFit hdstFit
  wram_exec [innerBody, hval, hdst, ho, ht, hFit2.of_le (by omega : u % 2 ≤ 2)]
  wram_simp [hzero, ho, ht, ha, hr, Nat.add_assoc]
  constructor
  · intro i
    fin_cases i <;> simp [← mod_two_toNat]
  · intro a hout
    wram_simp

private theorem outer_exec {w : ℕ} (hFit2 : Fits w 2)
    (v n src pos : ℕ) (x : Data 10)
    (ha : x.regs arrPtr = src) (hd : x.regs dst = pos) (hr : x.regs rem = n + 1)
    (hz : x.regs zero = 0) (ho : x.regs one = 1) (ht : x.regs two = 2)
    (hHead : x.mem src = v) (hV : Fits w v) (hN : Fits w n)
    (hSrc : Fits w (src + 1))
    (hDst : Fits w (pos + 2 * v.bits.length + 1)) :
    let bs := delimit (encNat v)
    ∃ y, ExecWithin w outerBody x y (8 * v.bits.length + 7) ∧
      y.regs arrPtr = src + 1 ∧ y.regs dst = pos + bs.length ∧ y.regs rem = n ∧
      y.regs zero = 0 ∧ (y.regs one = 1 ∧ y.regs two = 2) ∧
      MemBits y.mem pos bs ∧ ∀ a, a < pos ∨ pos + bs.length ≤ a → y.mem a = x.mem a := by
  have hLen := length_tag v.bits
  dsimp only
  rw [encNat_apply, delimit_eq_flatMap_append, List.length_append, hLen]
  wram_exec [outerBody, ha, hr, ho, hHead]
  wram_call (inner_exec v pos) [hd, hz, ho, ht] with y ⟨hD, hZ, ⟨hO, hT, hA, hR⟩, bits, frame⟩
  wram_exec [hD, hZ, hO]
  wram_simp [hA, hR, hZ, hO, hT, Nat.add_assoc, List.length_cons, List.length_nil]
  constructor
  · refine memBits_append (memBits_congr bits ?_) ?_
    · intro a _ h
      rw [hLen] at h
      repeat' rw [Function.update_of_ne (by omega)]
    · rw [hLen]
      exact memBits_singleton (by simp)
  · intro a h
    have hFrame := frame a (by omega)
    wram_simp [hFrame]

theorem exec {w : ℕ} (arrBase dst0 : ℕ) (xs : List ℕ) (x : Data 10)
    (hArr : x.regs arrPtr = arrBase) (hDst : x.regs dst = dst0) (hRem : x.regs rem = xs.length)
    (hVals : ∀ i : Fin xs.length, x.mem (arrBase + i.val) = xs[i.val])
    (hFitVals : ∀ v ∈ xs, Fits w v)
    (hFitArr : Fits w (arrBase + xs.length))
    (hFitDst : Fits w (dst0 + (encList encNat xs).length))
    (hDisj : arrBase + xs.length ≤ dst0 ∨ dst0 + (encList encNat xs).length ≤ arrBase)
    (hFit2 : Fits w 2) :
    ∃ y, ExecWithin w code x y (ticks xs) ∧
      y.regs dst = dst0 + (encList encNat xs).length ∧
      MemBits y.mem dst0 (encList encNat xs) ∧
      (∀ a, a < dst0 ∨ dst0 + (encList encNat xs).length ≤ a → y.mem a = x.mem a) := by
  have hInit : ∃ z0, ExecWithin w init x z0 3 ∧
      z0.mem = x.mem ∧ z0.regs arrPtr = arrBase ∧ z0.regs dst = dst0 ∧ z0.regs rem = xs.length ∧
      z0.regs zero = 0 ∧ z0.regs one = 1 ∧ z0.regs two = 2 := by
    wram_exec [init]
    exact ⟨rfl, hArr, hDst, hRem, rfl, rfl, rfl⟩
  obtain ⟨z0, hRun0, hm0, hA0, hD0, hR0, hZ0, hO0, hT0⟩ := hInit
  obtain ⟨y, run, dy, _, _, bits, keep⟩ :=
    write_list arrPtr dst rem zero (fun z => z.regs one = 1 ∧ z.regs two = 2)
      outerBody true id
      (delimit ∘ encNat)
      (fun v => 8 * v.bits.length + 7)
      (fun v n a p z ha hd hr hz consts head hv hn hSrc hDst =>
        outer_exec hFit2 v n a p z ha hd hr hz consts.1 consts.2 head hv hn hSrc
          (by simpa [length_delimit, encNat_apply, Nat.add_assoc] using hDst))
      xs arrBase dst0 z0 hA0 hD0 hR0 hZ0 ⟨hO0, hT0⟩
      (by rw [hm0]; exact hVals) hFitVals hFitArr hFitDst (fun _ => hDisj)
  change ExecWithin w _ _ _ ((xs.map fun v => 8 * v.bits.length + 9).sum + 2) at run
  exact ⟨y, (hRun0.seq run).mono (by unfold ticks; omega), dy, bits,
    fun a ha => (keep a ha).trans (congrFun hm0 a)⟩

end WriteEncListNatMem

/-! ### Part 4: `WriteDelimitListNatMem` -/

namespace WriteDelimitListNatMem

abbrev arrPtr : Fin 11 := 0
abbrev dst : Fin 11 := 1
abbrev rem : Fin 11 := 2
abbrev zero : Fin 11 := 3
abbrev one : Fin 11 := 4
abbrev two : Fin 11 := 5
abbrev val : Fin 11 := 6
abbrev bit : Fin 11 := 7
abbrev unused1 : Fin 11 := 8
abbrev unused2 : Fin 11 := 9
abbrev unused3 : Fin 11 := 10

private def init : Code .exact 11 :=
  ram_exact[zero ← #0; one ← #1; two ← #2]

private def innerBody : Code .exact 11 :=
  ram_exact[bit ← val % two; val ← val / two;
    *dst ← one; dst ← dst + one; *dst ← one; dst ← dst + one;
    *dst ← one; dst ← dst + one; *dst ← bit; dst ← dst + one]

/-- The memory and range writers differ only in the first instruction of each iteration. -/
private def loadHead (indirect : Bool) : Code .exact 11 :=
  if indirect then ram_exact[val ← *arrPtr] else ram_exact[val ← arrPtr]

private theorem loadHead_exec (indirect : Bool) {x : Data 11} {src v w : ℕ}
    (head : (if indirect then x.mem src else src) = v) (ha : x.regs arrPtr = src) :
    ExecWithin w (loadHead indirect) x (x.set val v) 1 := by
  subst src v
  cases indirect
  · exact ExecWithin.copy
  · exact ExecWithin.load

private def outerBody (indirect : Bool) : Code .exact 11 :=
  .seq (.seq (loadHead indirect) (ram_exact[arrPtr ← arrPtr + one; rem ← rem - one]))
    (.seq (.loop (.lt zero val) innerBody)
      (ram_exact[*dst ← one; dst ← dst + one; *dst ← zero; dst ← dst + one]))

private def finish : Code .exact 11 :=
  ram_exact[*dst ← zero; dst ← dst + one]

private def writer (indirect : Bool) : Code .exact 11 :=
  .seq init (.seq (.loop (.lt zero rem) (outerBody indirect)) finish)

/-- Write `delimit (encList encNat xs)` directly from memory `[arrPtr, arrPtr + rem)`. -/
def code : Code .exact 11 := writer true

/-- Tick budget for writing `delimit (encList encNat xs)`. -/
def ticks (xs : List ℕ) : ℕ :=
  (xs.map fun v => 12 * v.bits.length + 11).sum + 7

private theorem inner_exec {w : ℕ} (v cur : ℕ) (z : Data 11)
    (hv : z.regs val = v) (hd : z.regs dst = cur)
    (hz : z.regs zero = 0) (ho : z.regs one = 1) (ht : z.regs two = 2)
    (hFitV : Fits w v) (hFit2 : Fits w 2) (hFit : Fits w (cur + 4 * v.bits.length)) :
    ∃ y, ExecWithin w (.loop (.lt zero val) innerBody) z y (12 * v.bits.length + 2) ∧
      y.regs dst = cur + 4 * v.bits.length ∧ y.regs zero = 0 ∧
      (y.regs one = 1 ∧ y.regs two = 2 ∧
        y.regs arrPtr = z.regs arrPtr ∧ y.regs rem = z.regs rem) ∧
      MemBits y.mem cur (v.bits.flatMap fun b => [true, true, true, b]) ∧
      ∀ a, a < cur ∨ cur + 4 * v.bits.length ≤ a → y.mem a = z.mem a := by
  refine write_bits val dst zero innerBody (fun b => [true, true, true, b]) 4 10 (fun _ => rfl)
    (fun x => x.regs one = 1 ∧ x.regs two = 2 ∧
        x.regs arrPtr = z.regs arrPtr ∧ x.regs rem = z.regs rem)
    v cur z hv hd hz ⟨ho, ht, rfl, rfl⟩ hFitV hFit ?_
  rintro u pos x hval hdst hzero ⟨ho, ht, ha, hr⟩ hvalFit hdstFit
  wram_exec [innerBody, hval, hdst, ho, ht, hFit2.of_le (by omega : u % 2 ≤ 2)]
  wram_simp [hzero, ho, ht, ha, hr, Nat.add_assoc]
  constructor
  · intro i
    fin_cases i <;> simp [← mod_two_toNat]
  · intro a hout
    wram_simp

private theorem len_quad_flatMap (xs : List ℕ) :
    (xs.flatMap fun v => v.bits.flatMap (fun b => [true, true, true, b]) ++ [true, false]).length =
      2 * (encList encNat xs).length := by
  have h := congrArg List.length (delimit_encList_encNat xs)
  rw [length_delimit, List.length_append, List.length_singleton] at h
  omega

private theorem outer_exec (indirect : Bool) {w : ℕ} (hFit2 : Fits w 2)
    (v n src pos : ℕ) (x : Data 11)
    (ha : x.regs arrPtr = src) (hd : x.regs dst = pos) (hr : x.regs rem = n + 1)
    (hz : x.regs zero = 0) (ho : x.regs one = 1) (ht : x.regs two = 2)
    (hHead : (if indirect then x.mem src else src) = v) (hV : Fits w v) (hN : Fits w n)
    (hSrc : Fits w (src + 1))
    (hDst : Fits w (pos + 4 * v.bits.length + 2)) :
    let bs := (v.bits.flatMap fun b => [true, true, true, b]) ++ [true, false]
    ∃ y, ExecWithin w (outerBody indirect) x y (12 * v.bits.length + 9) ∧
      y.regs arrPtr = src + 1 ∧ y.regs dst = pos + bs.length ∧ y.regs rem = n ∧
      y.regs zero = 0 ∧ (y.regs one = 1 ∧ y.regs two = 2) ∧
      MemBits y.mem pos bs ∧ ∀ a, a < pos ∨ pos + bs.length ≤ a → y.mem a = x.mem a := by
  have hLen : (v.bits.flatMap fun b => [true, true, true, b]).length = 4 * v.bits.length := by
    rw [List.length_flatMap_of_forall_length_eq (k := 4) (by intros; rfl), Nat.mul_comm]
  dsimp only
  rw [List.length_append, hLen]
  wram_exec [outerBody]
  refine WP.of_execWithin (loadHead_exec indirect hHead ha) ?_
  wram_exec [ha, hr, ho]
  wram_call (inner_exec v pos) [hd, hz, ho, ht] with y ⟨hD, hZ, ⟨hO, hT, hA, hR⟩, bits, frame⟩
  wram_exec [hD, hZ, hO]
  wram_simp [hA, hR, hZ, hO, hT, Nat.add_assoc, List.length_cons, List.length_nil]
  constructor
  · refine memBits_append (memBits_congr bits ?_) ?_
    · intro a _ h
      rw [hLen] at h
      repeat' rw [Function.update_of_ne (by omega)]
    · rw [hLen]
      apply memBits_pair <;> simp [← Nat.add_assoc]
  · intro a h
    have hFrame := frame a (by omega)
    wram_simp [hFrame]

private theorem writer_exec (indirect : Bool) {w : ℕ} (arrBase dst0 : ℕ) (xs : List ℕ) (x : Data 11)
    (hArr : x.regs arrPtr = arrBase) (hDst : x.regs dst = dst0) (hRem : x.regs rem = xs.length)
    (hVals : ∀ i : Fin xs.length,
      (if indirect then x.mem (arrBase + i.val) else arrBase + i.val) = xs[i.val])
    (hFitVals : ∀ v ∈ xs, Fits w v)
    (hFitArr : Fits w (arrBase + xs.length))
    (hFitDst : Fits w (dst0 + (delimit (encList encNat xs)).length))
    (hDisj : indirect = true →
      arrBase + xs.length ≤ dst0 ∨ dst0 + (delimit (encList encNat xs)).length ≤ arrBase)
    (hFit2 : Fits w 2) :
    ∃ y, ExecWithin w (writer indirect) x y (ticks xs) ∧
      y.regs dst = dst0 + (delimit (encList encNat xs)).length ∧
      MemBits y.mem dst0 (delimit (encList encNat xs)) ∧
      (∀ a, a < dst0 ∨ dst0 + (delimit (encList encNat xs)).length ≤ a → y.mem a = x.mem a) := by
  have hInit : ∃ z0, ExecWithin w init x z0 3 ∧
      z0.mem = x.mem ∧ z0.regs arrPtr = arrBase ∧ z0.regs dst = dst0 ∧ z0.regs rem = xs.length ∧
      z0.regs zero = 0 ∧ z0.regs one = 1 ∧ z0.regs two = 2 := by
    wram_exec [init]
    exact ⟨rfl, hArr, hDst, hRem, rfl, rfl, rfl⟩
  obtain ⟨z0, hRun0, hm0, hA0, hD0, hR0, hZ0, hO0, hT0⟩ := hInit
  have hLenDel := length_delimit (encList encNat xs)
  obtain ⟨z1, hRunL, hD1, hZ1, ⟨hO1, _⟩, hBody1, hFr1⟩ :=
    write_list arrPtr dst rem zero (fun z => z.regs one = 1 ∧ z.regs two = 2)
      (outerBody indirect) indirect id
      (fun v => v.bits.flatMap (fun b => [true, true, true, b]) ++ [true, false])
      (fun v => 12 * v.bits.length + 9)
      (fun v n a p z ha hd hr hz consts head hv hn hSrc hDst =>
        outer_exec indirect hFit2 v n a p z ha hd hr hz consts.1 consts.2 head hv hn hSrc (by
          rw [List.length_append, List.length_flatMap_of_forall_length_eq (k := 4)
            (by intros; rfl), Nat.mul_comm, List.length_cons, List.length_cons,
            List.length_nil] at hDst
          exact hDst.of_le (by omega)))
      xs arrBase dst0 z0 hA0 hD0 hR0 hZ0 ⟨hO0, hT0⟩
      (by rw [hm0]; exact hVals) hFitVals hFitArr (hFitDst.of_le (by rw [len_quad_flatMap]; omega))
      (by intro h; rw [len_quad_flatMap]; specialize hDisj h; omega)
  change ExecWithin w _ _ _ ((xs.map fun v => 12 * v.bits.length + 11).sum + 2) at hRunL
  obtain ⟨y, done, result⟩ := finish_write dst zero one dst0 z0.mem
    (delimit_encList_encNat xs) z1 hD1 hZ1 hO1 hBody1 hFr1 hFitDst
  rw [hm0] at result
  exact ⟨y, (hRun0.seq (hRunL.seq done)).mono (by unfold ticks; omega), result⟩

theorem exec {w : ℕ} (arrBase dst0 : ℕ) (xs : List ℕ) (x : Data 11)
    (hArr : x.regs arrPtr = arrBase) (hDst : x.regs dst = dst0) (hRem : x.regs rem = xs.length)
    (hVals : ∀ i : Fin xs.length, x.mem (arrBase + i.val) = xs[i.val])
    (hFitVals : ∀ v ∈ xs, Fits w v)
    (hFitArr : Fits w (arrBase + xs.length))
    (hFitDst : Fits w (dst0 + (delimit (encList encNat xs)).length))
    (hDisj : arrBase + xs.length ≤ dst0 ∨ dst0 + (delimit (encList encNat xs)).length ≤ arrBase)
    (hFit2 : Fits w 2) :
    ∃ y, ExecWithin w code x y (ticks xs) ∧
      y.regs dst = dst0 + (delimit (encList encNat xs)).length ∧
      MemBits y.mem dst0 (delimit (encList encNat xs)) ∧
      (∀ a, a < dst0 ∨ dst0 + (delimit (encList encNat xs)).length ≤ a → y.mem a = x.mem a) :=
  writer_exec true arrBase dst0 xs x hArr hDst hRem hVals hFitVals hFitArr hFitDst
    (fun _ => hDisj) hFit2

end WriteDelimitListNatMem

/-! ### Part 5: `WriteDelimitListNatProg` (`List.range' startVal len`) -/

namespace WriteDelimitListNatProg

abbrev curVal := WriteDelimitListNatMem.arrPtr
abbrev dst := WriteDelimitListNatMem.dst
abbrev rem := WriteDelimitListNatMem.rem

/-- Write `delimit (encList encNat (List.range' startVal len))` at `dst`. -/
def code : Code .exact 11 := WriteDelimitListNatMem.writer false

/-- Tick budget for writing `delimit (encList encNat (List.range' startVal len))`. -/
def ticks (startVal len : ℕ) : ℕ :=
  WriteDelimitListNatMem.ticks (List.range' startVal len)

theorem exec {w : ℕ} (startVal len dst0 : ℕ) (x : Data 11)
    (hCur : x.regs curVal = startVal) (hDst : x.regs dst = dst0) (hRem : x.regs rem = len)
    (hFitVal : Fits w (startVal + len))
    (hFitDst : Fits w (dst0 + (delimit (encList encNat (List.range' startVal len))).length))
    (hFit2 : Fits w 2) :
    let xs := List.range' startVal len
    ∃ y, ExecWithin w code x y (ticks startVal len) ∧
      y.regs dst = dst0 + (delimit (encList encNat xs)).length ∧
      MemBits y.mem dst0 (delimit (encList encNat xs)) ∧
      (∀ a, a < dst0 ∨ dst0 + (delimit (encList encNat xs)).length ≤ a → y.mem a = x.mem a) := by
  refine WriteDelimitListNatMem.writer_exec false startVal dst0 (List.range' startVal len) x
    hCur hDst (by simpa using hRem) ?_ ?_ (by simpa using hFitVal) hFitDst (by simp) hFit2
  · intro i
    simp
  · intro v hv
    exact hFitVal.of_le (List.mem_range'_1.mp hv).2.le

end WriteDelimitListNatProg

/-! ### Part 6: `FindLeafLoop` (`O(d)` table-driven binary descent) -/

/-- Pure specification of table-driven binary descent matching both `findLeafForGate` and
`findLeafForArg` on `buildSortTraceAux` trees. -/
def findLeafRec : List (ℕ × ℕ) → ℕ → ℕ
  | [], g => if g = 0 then 0 else 1
  | (wL, wR) :: rest, g =>
    if g ≤ wL then findLeafRec rest g
    else if g ≤ wL + wR then 2 ^ rest.length + findLeafRec rest (g - wL)
    else 2 ^ (rest.length + 1)

theorem findLeafRec_le (tbl : List (ℕ × ℕ)) (g : ℕ) :
    findLeafRec tbl g ≤ 2 ^ tbl.length := by
  induction tbl generalizing g with
  | nil => unfold findLeafRec; split <;> simp
  | cons p rest ih =>
    rcases p with ⟨wL, wR⟩
    unfold findLeafRec
    split
    · exact (ih g).trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
    · split
      · have h := ih (g - wL)
        simp only [List.length_cons, pow_succ]
        omega
      · simp [List.length_cons]

namespace FindLeafLoop

abbrev tabPtr : Fin 11 := 0
abbrev rem : Fin 11 := 1
abbrev pow2 : Fin 11 := 2
abbrev gReg : Fin 11 := 3
abbrev acc : Fin 11 := 4
abbrev zero : Fin 11 := 5
abbrev one : Fin 11 := 6
abbrev two : Fin 11 := 7
abbrev wL : Fin 11 := 8
abbrev wR : Fin 11 := 9
abbrev sumR : Fin 11 := 10

private def init : Code .exact 11 :=
  ram_exact[acc ← #0; zero ← #0; one ← #1; two ← #2]

private def stepPre : Code .exact 11 :=
  ram_exact[pow2 ← pow2 / two; wL ← *tabPtr; tabPtr ← tabPtr + one;
    wR ← *tabPtr; tabPtr ← tabPtr + one; rem ← rem - one]

private def stepRight : Code .exact 11 :=
  .seq (ram_exact[sumR ← wL + wR])
    (.branch (.lt sumR gReg)
      (ram_exact[acc ← acc + pow2; acc ← acc + pow2; rem ← #0; gReg ← #0])
      (ram_exact[acc ← acc + pow2; gReg ← gReg - wL]))

private def stepBody : Code .exact 11 :=
  .seq stepPre (.branch (.lt wL gReg) stepRight (.op (.copy acc acc)))

private def finish : Code .exact 11 :=
  .branch (.lt zero gReg) (ram_exact[acc ← acc + one]) (.op (.copy acc acc))

/-- Read-only `O(d)` loop computing `findLeafRec tbl g` into `acc`. -/
def code : Code .exact 11 :=
  .seq init (.seq (.loop (.lt zero rem) stepBody) finish)

/-- Tick budget for `FindLeafLoop.code` on a table of length `len`. -/
def ticks (len : ℕ) : ℕ := 17 * len + 10

/-- The accumulator records the skipped leaves. The last comparison in `finish` accounts
for one more leaf exactly when the residual query is nonzero. -/
private theorem loop_exec {w : ℕ} (tbl : List (ℕ × ℕ)) (t g a : ℕ) (x : Data 11)
    (ht : x.regs tabPtr = t) (hr : x.regs rem = tbl.length) (hp : x.regs pow2 = 2 ^ tbl.length)
    (hg : x.regs gReg = g) (ha : x.regs acc = a)
    (hz : x.regs zero = 0) (ho : x.regs one = 1) (h2 : x.regs two = 2)
    (table : ∀ i : Fin tbl.length, x.mem (t + 2 * i.val) = tbl[i.val].1 ∧
      x.mem (t + 2 * i.val + 1) = tbl[i.val].2)
    (hT : Fits w (t + 2 * tbl.length)) (hA : Fits w (a + 2 ^ tbl.length))
    (hS : ∀ p ∈ tbl, Fits w (p.1 + p.2)) :
    ∃ y, ExecWithin w (.loop (.lt zero rem) stepBody) x y (17 * tbl.length + 2) ∧
      y.mem = x.mem ∧ y.regs zero = 0 ∧ y.regs one = 1 ∧
      y.regs acc + (if y.regs gReg = 0 then 0 else 1) = a + findLeafRec tbl g := by
  induction tbl generalizing t g a x with
  | nil =>
    refine ⟨x, (ExecWithin.loop_exit ?_).mono (by simp), rfl, hz, ho, by simp [ha, hg, findLeafRec]⟩
    change ¬x.regs zero < x.regs rem
    simp [hz, hr]
  | cons p rest ih =>
    obtain ⟨l, r⟩ := p
    obtain ⟨hL, hR⟩ : x.mem t = l ∧ x.mem (t + 1) = r := by
      simpa using table ⟨0, Nat.zero_lt_succ _⟩
    have tail (i : Fin rest.length) :
        x.mem (t + 2 + 2 * i.val) = rest[i.val].1 ∧
        x.mem (t + 2 + 2 * i.val + 1) = rest[i.val].2 := by
      rw [show t + 2 + 2 * i.val = t + 2 * (i.val + 1) by omega]
      exact table ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
    have hSum : Fits w (l + r) := hS (l, r) (by simp)
    have hRest (q) (hq : q ∈ rest) := hS q (List.mem_cons_of_mem _ hq)
    simp only [List.length_cons] at hr hp hT hA ⊢
    have hHalf : 2 ^ (rest.length + 1) / 2 = 2 ^ rest.length := by
      rw [pow_succ, Nat.mul_div_cancel _ (by decide)]
    rw [pow_succ] at hA
    have hTail := hT.of_le (by omega : t + 2 + 2 * rest.length ≤ t + 2 * (rest.length + 1))
    have go : (Cond.lt zero rem).Holds x := by
      change x.regs zero < x.regs rem
      simp [hz, hr]
    apply WP.exists_execWithin
    refine WP.loop_iter go ?_
    wram_exec [stepBody, stepPre, stepRight, ht, hr, hp, hg, ha, ho, h2, hL, hR, hHalf]
    · refine WP.loop_exit ?_ ?_
      · change ¬_ < _
        wram_simp [hz]
      · wram_simp [hz, ho, findLeafRec, show ¬g ≤ l by omega,
          show ¬g ≤ l + r by omega, pow_succ]
        omega
    · have hShift := hA.of_le (by omega :
        a + 2 ^ rest.length + 2 ^ rest.length ≤ a + 2 ^ rest.length * 2)
      wram_call (ih (t + 2) (g - l) (a + 2 ^ rest.length))
        [hz, ho, h2, tail, hTail, hShift, hRest] with y ⟨mem, zero', one', val⟩
      refine ⟨by omega, mem, zero', one', ?_⟩
      rw [val, findLeafRec, ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_assoc]
    · have hStay := hA.of_le (by omega : a + 2 ^ rest.length ≤ a + 2 ^ rest.length * 2)
      wram_call (ih (t + 2) g a)
        [hg, ha, hz, ho, h2, tail, hTail, hStay, hRest] with y ⟨mem, zero', one', val⟩
      refine ⟨by omega, mem, zero', one', ?_⟩
      rw [val, findLeafRec, ite_eq_left (by omega)]

theorem exec {w : ℕ} (tabBase g0 : ℕ) (tbl : List (ℕ × ℕ)) (x : Data 11)
    (hTab : x.regs tabPtr = tabBase) (hRem : x.regs rem = tbl.length)
    (hPow : x.regs pow2 = 2 ^ tbl.length) (hG : x.regs gReg = g0)
    (hTable : ∀ i : Fin tbl.length,
      x.mem (tabBase + 2 * i.val) = tbl[i.val].1 ∧
      x.mem (tabBase + 2 * i.val + 1) = tbl[i.val].2)
    (hFitTab : Fits w (tabBase + 2 * tbl.length))
    (hFitPow : Fits w (2 ^ tbl.length))
    (hFitSums : ∀ p ∈ tbl, Fits w (p.1 + p.2))
    (hFit2 : Fits w 2) :
    ∃ y, ExecWithin w code x y (ticks tbl.length) ∧
      y.mem = x.mem ∧ y.regs acc = findLeafRec tbl g0 := by
  have bound : Fits w (findLeafRec tbl g0) := hFitPow.of_le (findLeafRec_le tbl g0)
  wram_exec [code, init]
  wram_call (loop_exec tbl tabBase g0 0) [hTab, hRem, hPow, hG, hTable, hFitTab, hFitPow,
    hFitSums] with z ⟨mem, hz, ho, val⟩
  rw [Nat.zero_add] at val
  wram_exec [finish, ho, hz, ticks]
  · rw [ite_eq_right (by omega)] at val
    wram_simp [mem, val]
  · rw [ite_eq_left (by omega), Nat.add_zero] at val
    wram_simp [mem, val]
  · exact bound.of_le (by split at val <;> omega)

end FindLeafLoop

end Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob
