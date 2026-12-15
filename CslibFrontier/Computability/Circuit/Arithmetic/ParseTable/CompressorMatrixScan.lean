/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.CompressorMatrixStep

/-! # A fixed native scan of the compressor matrix table -/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.CompressorMatrix

open Cslib.WordRAM Cslib.WordRAM.RegisterTrace.Jobs Cslib.Probability
open Cslib.WordRAM.RegisterTrace.BinaryChoice

variable {r w pc entry : ℕ} {program : List (Instruction .exact r)}

variable {s b d width base counters J : ℕ}

/-- The first ten registers implement a single matrix transition. -/
@[expose] def stepRegs (R : Fin 19 ↪ Fin r) : Fin 10 ↪ Fin r :=
  (Fin.castLEEmb (by decide)).trans R

/-- Process one exponent in little-endian order. Registers 12 and 13 hold the
residual exponent and bit count. Register 15 holds the stride, 16 holds two. -/
@[expose] def scanRow (R : Fin 19 ↪ Fin r) (pc next : ℕ) : List (Instruction .exact r) :=
  [.native (.branch (.lt (R 4) (R 13)) (pc + 2)),
   .native (.jump next),
   .native (.op (.copy (R 0) (R 4))),
   .native (.op (.exactBin .mod (R 2) (R 12) (R 16))),
   .native (.branch (.lt (R 4) (R 2)) (pc + 11)),
   .native (.op (.exactBin .div (R 12) (R 12) (R 16))),
   .native (.op (.exactBin .sub (R 13) (R 13) (R 3))),
   .native (.op (.exactBin .add (R 6) (R 6) (R 15))),
   .native (.jump pc),
   .native (.op (.copy (R 5) (R 0))),
   .native (.jump (pc + 5))] ++ matrixStep (stepRegs R) (pc + 11) (pc + 9)

/-- The claim interval is in registers 10 and 11, the exponent width in
register 14 and the distinguished index in register 17. Register 18 holds the job count. -/
@[expose] def matrixScan (R : Fin 19 ↪ Fin r) (pc entry : ℕ) : List (Instruction .exact r) :=
  [.native (.branch (.lt (R 10) (R 11)) (pc + 3)),
   .native (.branch (.eq (R 5) (R 17)) entry),
   .native (.halt (R 4)),
   .native (.op (.copy (R 12) (R 4))),
   .native (.op (.copy (R 9) (R 18))),
   .native (.branch (.lt (R 4) (R 9)) (pc + 8)),
   .native (.op (.copy (R 13) (R 14))),
   .native (.jump (pc + 13)),
   .native (.op (.load (R 8) (R 10))),
   .native (.op (.exactBin .add (R 12) (R 12) (R 8))),
   .native (.op (.exactBin .add (R 10) (R 10) (R 3))),
   .native (.op (.exactBin .sub (R 9) (R 9) (R 3))),
   .native (.jump (pc + 5))] ++ scanRow R (pc + 13) pc

private def fixed : List (Fin 19) := [1, 3, 4, 7, 11, 14, 15, 16, 17, 18]

private structure Kept (R : Fin 19 ↪ Fin r) (x y : Data r) : Prop where
  mem : y.mem = x.mem
  outside : ∀ j, (∀ i, j ≠ R i) → y.regs j = x.regs j
  keep : ∀ i ∈ fixed, y.regs (R i) = x.regs (R i)

private theorem Kept.set {R : Fin 19 ↪ Fin r} {x y : Data r} (h : Kept R x y)
    (i : Fin 19) (a : ℕ) (hi : i ∉ fixed) : Kept R x (y.set (R i) a) where
  mem := h.mem
  outside j hj := by simp [hj i, h.outside j hj]
  keep k hk := by
    have hne : k ≠ i := fun e => hi (e ▸ hk)
    simp [R.injective.eq_iff, hne, h.keep k hk]

private theorem addr_fits {rows : Fin s → List (Matrix (Fin d) (Fin d) ℕ)}
    (hf : Fits w (base + (tableWords rows b width).length)) (i : Fin s) {k : ℕ} (hk : k ≤ b) :
    Fits w (matrixAddress base d width b i.val k) := by
  apply hf.of_le
  rw [length_tableWords_stride]
  unfold matrixAddress
  refine Nat.add_le_add_left (Nat.mul_le_mul_right _ ?_) _
  calc
    k + b * i.val ≤ b + b * i.val := Nat.add_le_add_right hk _
    _ = b * (i.val + 1) := by rw [Nat.mul_succ, Nat.add_comm]
    _ ≤ s * b := by rw [Nat.mul_comm s]; exact Nat.mul_le_mul_left _ i.isLt

/-- The registers and memory on entry to the scan. -/
structure ScanInput (w : ℕ) (R : Fin 19 ↪ Fin r) (x : Data r)
    (rows : Fin s → List (Matrix (Fin d) (Fin d) ℕ)) (t : Fin s → ℕ)
    (j : Fin d) (b width base counters J : ℕ) : Prop where
  rowsFit : TableFits rows b width
  dim : x.regs (R 1) = d
  one : x.regs (R 3) = 1
  zero : x.regs (R 4) = 0
  start : x.regs (R 5) = j.val
  table : x.regs (R 6) = base
  bits : x.regs (R 7) = width
  ptr : x.regs (R 10) = counters
  stop : x.regs (R 11) = counters + s * J
  jobs : x.regs (R 18) = J
  jobsPos : 0 < J
  count : x.regs (R 14) = b
  stride : x.regs (R 15) = width * (d * d)
  two : x.regs (R 16) = 2
  target : x.regs (R 17) = j.val
  oneFits : Fits w 1
  dimFits : Fits w d
  countFits : Fits w b
  tableFits : Fits w (base + (tableWords rows b width).length)
  counterFits : Fits w (counters + s * J)
  exponentFits : ∀ i, Fits w (t i)
  read : ∀ k, ∀ hk : k < (tableWords rows b width).length,
    x.mem (base + k) = (tableWords rows b width)[k]
  exponent : ∀ i : Fin s, (∑ l : Fin J, x.mem (counters + i.val * J + l.val)) = t i

variable {R : Fin 19 ↪ Fin r} {x : Data r} {j : Fin d}
  {rows : Fin s → List (Matrix (Fin d) (Fin d) ℕ)} {t : Fin s → ℕ}

-- Every loop maintains the current vertex, matrix address and claim cursor.
private structure Cursor (R : Fin 19 ↪ Fin r) (x y : Data r)
    (u : Fin d) (a c : ℕ) : Prop extends Kept R x y where
  vertex : y.regs (R 5) = u.val
  address : y.regs (R 6) = a
  counter : y.regs (R 10) = c

-- The bit loop additionally tracks the residual exponent and unprocessed width.
private structure BitState (R : Fin 19 ↪ Fin r) (x y : Data r)
    (u : Fin d) (a c n m : ℕ) : Prop extends Cursor R x y u a c where
  exponent : y.regs (R 12) = n
  remaining : y.regs (R 13) = m

private theorem advance_bit (H : ScanInput w R x rows t j b width base counters J)
    (i : Fin s) (k m n c : ℕ) (hk : k + (m + 1) = b) (hn : Fits w n)
    (u : Fin d) (y : Data r) (fuel : ℕ) (f : Option (JobPath r) → ℤ) (a : ℤ)
    (h : Cslib.Program.Contains program pc (scanRow R pc entry))
    (hy : BitState R x y u (matrixAddress base d width b i.val k) c n (m + 1))
    (next : ∀ z : Data r, BitState R x z u (matrixAddress base d width b i.val (k + 1)) c
      (n / 2) m → jobMass w program f fuel pc z = a) :
    jobMass w program f (fuel + 4) (pc + 5) y = a := by
  unfold scanRow at h
  have body := h.append_left
  have hd := hn.of_le (Nat.div_le_self n 2)
  have hb : Fits w m := H.countFits.of_le (by omega)
  have hf := addr_fits H.tableFits i (show k + 1 ≤ b by omega)
  have hadd : matrixAddress base d width b i.val (k + 1) =
      matrixAddress base d width b i.val k + width * (d * d) := by
    unfold matrixAddress
    rw [Nat.add_right_comm k 1, Nat.succ_mul, Nat.add_assoc]
  erw [jobMass.exactBin f _ _ (body.fetch 5) (by
      simp [hy.exponent, hy.keep 16 (by decide), H.two, BinOp.evalExact]) hd,
    jobMass.exactBin f _ _ (body.fetch 6) (by
      simp [R.injective.eq_iff, hy.remaining, hy.keep 3 (by decide), H.one, BinOp.evalExact]) hb,
    jobMass.exactBin f _ _ (body.fetch 7) (by
      simp [R.injective.eq_iff, hy.address, hy.keep 15 (by decide), H.stride,
        BinOp.evalExact, hadd]) hf,
    jobMass.jump f _ _ (body.fetch 8)]
  refine next _ ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · exact ((hy.set 12 _ (by decide)).set 13 _ (by decide)).set 6 _ (by decide)
  all_goals simp [R.injective.eq_iff, hy.vertex, hy.counter]

private theorem selected_bit {c n m : ℕ} (H : ScanInput w R x rows t j b width base counters J)
    (i : Fin s) (e : Fin b) (u : Fin d) (y : Data r) (fuel budget : ℕ)
    (f : Option (JobPath r) → ℤ) (a : Fin d → ℤ)
    (h : Cslib.Program.Contains program pc (scanRow R pc entry))
    (hy : BitState R x y u (matrixAddress base d width b i.val e.val) c n m)
    (h0 : y.regs (R 0) = 0)
    (ht : budget + 5 * d + 6 * width + 11 ≤ fuel)
    (hr : f (some ⟨.halt 0, []⟩) = 0)
    (next : ∀ (v : Fin d) (z : Data r) (l : ℕ), budget ≤ l →
      BitState R x z v (matrixAddress base d width b i.val e.val) c n m →
      jobMass w program f l (pc + 5) z = a v) :
    jobMass w program f fuel (pc + 11) y = ∑ v, ((rows i).getD e.val 0 u v : ℤ) * a v := by
  unfold scanRow at h
  have body := h.append_left
  refine matrixStep_weight (stepRegs R) rows H.rowsFit i e u y
    fuel (budget + 2) f a h.append_right h0 ((hy.keep 1 (by decide)).trans H.dim)
    ((hy.keep 3 (by decide)).trans H.one) ((hy.keep 4 (by decide)).trans H.zero)
    hy.vertex hy.address ((hy.keep 7 (by decide)).trans H.bits) H.oneFits H.dimFits
    H.tableFits (by rw [hy.mem]; exact H.read) (by omega) hr ?_
  intro v z l hl hm hv hs
  change z.regs (R 0) = v.val at hv
  change ∀ j, j ≠ R 0 → j ≠ R 2 → j ≠ R 8 → j ≠ R 9 → z.regs j = y.regs j at hs
  have keep : Kept R x z := by
    refine ⟨hm.trans hy.mem, fun k hk => (hs k (hk 0) (hk 2) (hk 8) (hk 9)).trans
      (hy.outside k hk), ?_⟩
    intro k hk
    have hne : ∀ i ∉ fixed, R k ≠ R i := fun i hi eq => hi (R.injective eq ▸ hk)
    exact (hs _ (hne 0 (by decide)) (hne 2 (by decide)) (hne 8 (by decide))
      (hne 9 (by decide))).trans (hy.keep k hk)
  obtain ⟨l, rfl, left⟩ := jobMass.split_fuel hl
  change jobMass w program f (l + 2) (pc + 9) z = _
  erw [jobMass.op f _ _ (body.fetch 9) (Op.eval_copy ..), jobMass.jump f _ _ (body.fetch 10)]
  refine next v _ l left ⟨⟨keep.set 5 _ (by decide), ?_, ?_, ?_⟩, ?_, ?_⟩
  · simp [hv]
  all_goals
    rw [Data.set_regs, Function.update_of_ne (by simp [R.injective.eq_iff])]
    apply Eq.trans (hs _ _ _ _ _)
    all_goals simp [R.injective.eq_iff, hy.address, hy.counter, hy.exponent, hy.remaining]

/-- Worst-case clock for one exponent bit, including the full matrix step. -/
def bitClock (d width : ℕ) := 5 * d + 6 * width + 20

private theorem scanRow_weight (H : ScanInput w R x rows t j b width base counters J)
    (i : Fin s) (k m n c : ℕ) (hk : k + m = b) (hn : Fits w n)
    (u : Fin d) (y : Data r) (fuel budget : ℕ) (f : Option (JobPath r) → ℤ) (a : ℤ)
    (tail : List (Matrix (Fin d) (Fin d) ℕ))
    (h : Cslib.Program.Contains program pc (scanRow R pc entry))
    (hy : BitState R x y u (matrixAddress base d width b i.val k) c n m)
    (ht : budget + m * bitClock d width + 2 ≤ fuel)
    (hr : f (some ⟨.halt 0, []⟩) = 0)
    (next : ∀ (v : Fin d) (z : Data r) (l : ℕ), budget ≤ l →
      Cursor R x z v (matrixAddress base d width b i.val b) c →
      jobMass w program f l entry z = (paths tail v j : ℤ) * a) :
    jobMass w program f fuel pc y =
      (paths (select ((rows i).drop k) n ++ tail) u j : ℤ) * a := by
  have code := h
  unfold scanRow at code
  have body := code.append_left
  induction m generalizing k n u y fuel
  all_goals have hz := (hy.keep 4 (by decide)).trans H.zero
  case zero =>
    rw [Nat.zero_mul, Nat.add_zero] at ht
    obtain ⟨l, rfl, left⟩ := jobMass.split_fuel ht
    change k = b at hk
    subst k
    rw [jobMass.branch_lt f _ _ body.head, hy.remaining, hz, ite_eq_right (by omega),
      jobMass.jump f _ _ (body.fetch 1),
      List.drop_eq_nil_of_le (H.rowsFit.length i).le]
    exact next u y l left hy.toCursor
  case succ m ih =>
    have time : budget + m * bitClock d width + 6 + 5 * d + 6 * width + 11 + 4 ≤ fuel := by
      rw [Nat.succ_mul] at ht
      unfold bitClock at ht ⊢
      omega
    obtain ⟨l, rfl, enough⟩ := jobMass.split_fuel time
    have hmod : Fits w (n % 2) := H.oneFits.of_le (by omega)
    erw [jobMass.branch_lt f _ _ body.head, hy.remaining, hz, ite_eq_left (by omega),
      jobMass.op f _ _ (body.fetch 2) (Op.eval_copy ..), hz,
      jobMass.exactBin f _ _ (body.fetch 3) (by
        simp [R.injective.eq_iff, hy.exponent, hy.keep 16 (by decide), H.two,
          BinOp.evalExact]) hmod,
      jobMass.branch_lt f _ _ (body.fetch 4)]
    let z := (y.set (R 0) 0).set (R 2) (n % 2)
    have hz' : BitState R x z u (matrixAddress base d width b i.val k) c n (m + 1) := by
      refine ⟨⟨(hy.set 0 0 (by decide)).set 2 (n % 2) (by decide), ?_, ?_, ?_⟩, ?_, ?_⟩
      all_goals simp [z, R.injective.eq_iff, hy.vertex, hy.address, hy.counter, hy.exponent,
        hy.remaining]
    have hk' : k < (rows i).length := by rw [H.rowsFit.length]; omega
    rw [List.drop_eq_getElem_cons hk', select]
    let rest := select ((rows i).drop (k + 1)) (n / 2) ++ tail
    have adv (v : Fin d) (q : Data r) (l' : ℕ)
        (hl : budget + m * bitClock d width + 6 ≤ l')
        (hq : BitState R x q v (matrixAddress base d width b i.val k) c n (m + 1)) :
        jobMass w program f l' (pc + 5) q = (paths rest v j : ℤ) * a := by
      obtain ⟨l', rfl, left⟩ :=
        jobMass.split_fuel (budget := budget + m * bitClock d width + 2) (cost := 4) hl
      refine advance_bit H i k m n c hk hn v q l' f _ h hq ?_
      exact fun q' hq' => ih _ _ (by omega) (hn.of_le (Nat.div_le_self n 2)) v q' l' hq' left
    have htest : z.regs (R 4) < z.regs (R 2) ↔ n % 2 = 1 := by
      simp [z, R.injective.eq_iff, hz]
      omega
    change jobMass w program f l (if z.regs (R 4) < z.regs (R 2) then pc + 11 else pc + 5) z = _
    simp only [htest]
    split
    · rw [List.cons_append, paths_cons, Nat.cast_sum, Finset.sum_mul]
      have hsel := selected_bit H i ⟨k, by omega⟩ u z l (budget + m * bitClock d width + 6)
        f (fun v => (paths rest v j : ℤ) * a) h hz' (by simp [z, R.injective.eq_iff])
        enough hr adv
      simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk', rest, mul_assoc] using hsel
    · exact adv u z l (by omega) hz'

private theorem sum_claims (H : ScanInput w R x rows t j b width base counters J)
    (u : Fin d) (a ca acc m : ℕ) (y : Data r) (fuel : ℕ) (f : Option (JobPath r) → ℤ)
    (h : Cslib.Program.Contains program pc (matrixScan R pc entry))
    (hy : Cursor R x y u a ca) (he : y.regs (R 12) = acc) (hm : y.regs (R 9) = m)
    (hf : Fits w (ca + m)) (hs : Fits w (acc + ∑ l : Fin m, x.mem (ca + l.val)))
    (v : ℤ) (next : ∀ z : Data r,
      BitState R x z u a (ca + m) (acc + ∑ l : Fin m, x.mem (ca + l.val)) b →
      jobMass w program f fuel (pc + 13) z = v) :
    jobMass w program f (fuel + 6 * m + 3) (pc + 5) y = v := by
  unfold matrixScan at h
  have body := h.append_left
  induction m generalizing ca acc y
  all_goals have hz := (hy.keep 4 (by decide)).trans H.zero
  case zero =>
    erw [jobMass.branch_lt f _ fuel.succ.succ (body.fetch 5), hz, hm, ite_eq_right (by omega),
      jobMass.op f _ _ (body.fetch 6) (Op.eval_copy ..), hy.keep 14 (by decide), H.count,
      jobMass.jump f _ _ (body.fetch 7)]
    refine next _ ⟨⟨hy.set 13 _ (by decide), ?_, ?_, ?_⟩, ?_, ?_⟩
    all_goals simp [R.injective.eq_iff, hy.vertex, hy.address, hy.counter, he]
  case succ m ih =>
    have hsum : acc + ∑ l : Fin (m + 1), x.mem (ca + l.val) =
        acc + x.mem ca + ∑ l : Fin m, x.mem (ca + 1 + l.val) := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, Nat.add_zero, Fin.val_succ, Nat.add_assoc, Nat.add_comm 1]
    rw [hsum] at hs next
    rw [show ca + (m + 1) = ca + 1 + m by omega] at hf next
    have hu' := (hy.keep 3 (by decide)).trans H.one
    have hacc : Fits w (acc + x.mem ca) := hs.of_le (Nat.le_add_right ..)
    have hca : Fits w (ca + 1) := hf.of_le (by omega)
    have hm' : Fits w m := hf.of_le (by omega)
    rw [Nat.mul_succ]
    erw [jobMass.branch_lt f _ _ (body.fetch 5), hz, hm, ite_eq_left (by omega),
      jobMass.op f _ _ (body.fetch 8) (Op.eval_load ..),
      hy.counter, hy.mem, jobMass.exactBin f _ _ (body.fetch 9) (by simp [R.injective.eq_iff, he,
      BinOp.evalExact]) hacc,
      jobMass.exactBin f _ _ (body.fetch 10) (by
        simp [R.injective.eq_iff, hy.counter, hu', BinOp.evalExact]) hca,
      jobMass.exactBin f _ _ (body.fetch 11) (by
        simp [R.injective.eq_iff, hm, hu', BinOp.evalExact]) hm',
      jobMass.jump f _ _ (body.fetch 12)]
    refine ih (ca + 1) (acc + x.mem ca) _ ⟨?_, ?_, ?_, ?_⟩ ?_ ?_ hf hs next
    · exact (((hy.set 8 _ (by decide)).set 12 _ (by decide)).set 10 _ (by decide)).set 9 _
        (by decide)
    all_goals simp [R.injective.eq_iff, hy.vertex, hy.address]

/-- The outer loop incurs six instructions per claim, eight per scalar and three at exit. -/
def scanClock (s J b d width : ℕ) := s * (6 * J + b * bitClock d width + 8) + 3

/-- Bound the scan by a row cost and a linear charge for the serialized matrix table. -/
theorem scanClock_le (rows : Fin s → List (Matrix (Fin d) (Fin d) ℕ)) (b J width : ℕ)
    (hd : 0 < d) (hw : 0 < width) :
    scanClock s J b d width ≤ s * (6 * J + 8) + 3 + 31 * (tableWords rows b width).length := by
  have hd' : d ≤ d * d := Nat.le_mul_of_pos_right _ hd
  have hdd := Nat.le_mul_of_pos_left (d * d) hw
  have hw' := Nat.le_mul_of_pos_right width (Nat.mul_pos hd hd)
  have h : bitClock d width ≤ 31 * (width * (d * d)) := by unfold bitClock; omega
  rw [length_tableWords_stride, Nat.mul_left_comm 31]
  calc
    _ = s * (6 * J + 8) + 3 + s * b * bitClock d width := by
      simp only [scanClock, Nat.mul_add, Nat.mul_assoc]
      ac_rfl
    _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_left _ h) _

private theorem scan_suffix (H : ScanInput w R x rows t j b width base counters J)
    (i m : ℕ) (hi : i + m = s) (u : Fin d) (y : Data r) (fuel budget : ℕ)
    (f : Option (JobPath r) → ℤ) (a : ℤ)
    (h : Cslib.Program.Contains program pc (matrixScan R pc entry))
    (hy : Cursor R x y u (matrixAddress base d width b i 0) (counters + i * J))
    (ht : budget + scanClock m J b d width ≤ fuel)
    (hr : f (some ⟨.halt 0, []⟩) = 0)
    (next : ∀ (z : Data r) (l : ℕ), budget ≤ l → Kept R x z →
      jobMass w program f l entry z = a) :
    jobMass w program f fuel pc y =
      (paths (((List.ofFn fun k => select (rows k) (t k)).drop i).flatten) u j : ℤ) * a := by
  unfold matrixScan at h
  have body := h.append_left
  induction m generalizing i u y fuel with
  | zero =>
    simp only [scanClock, Nat.zero_mul, Nat.zero_add] at ht
    obtain ⟨l, rfl, left⟩ := jobMass.split_fuel ht
    change i = s at hi
    rw [jobMass.branch_lt f _ _ body.head, hy.counter, hy.keep 11 (by decide), H.stop,
      hi, ite_eq_right (lt_irrefl _),
      jobMass.branch_eq f _ _ (body.fetch 1), hy.vertex, hy.keep 17 (by decide), H.target,
      List.drop_eq_nil_of_le (by simp)]
    by_cases he : u = j
    · simp [he, paths, next y (l + 1) (Nat.le_succ_of_le left) hy.toKept]
    · rw [ite_eq_right (fun eq => he (Fin.ext eq)), jobMass.halt f _ _ (body.fetch 2)
        ((hy.keep 4 (by decide)).trans H.zero) hr]
      simp [paths, he]
  | succ m ih =>
    have time :
        budget + scanClock m J b d width + b * bitClock d width + 2 + (6 * J + 3 + 3) ≤ fuel := by
      rw [scanClock, Nat.succ_mul] at ht
      unfold scanClock
      omega
    obtain ⟨l, eq, enough⟩ := jobMass.split_fuel time
    rw [← Nat.add_assoc, ← Nat.add_assoc] at eq
    subst fuel
    let k : Fin s := ⟨i, by omega⟩
    have hlt := Nat.mul_lt_mul_of_pos_right k.isLt H.jobsPos
    erw [jobMass.branch_lt f _ _ body.head, hy.counter, hy.keep 11 (by decide), H.stop,
      ite_eq_left (Nat.add_lt_add_left hlt _), jobMass.op f _ _ (body.fetch 3) (Op.eval_copy ..),
      hy.keep 4 (by decide), H.zero, jobMass.op f _ _ (body.fetch 4) (Op.eval_copy ..)]
    have hJ : (y.set (R 12) 0).regs (R 18) = J := by
      simp [R.injective.eq_iff, hy.keep 18 (by decide), H.jobs]
    rw [hJ, List.drop_eq_getElem_cons (by rw [List.length_ofFn]; omega), List.getElem_ofFn,
      List.flatten_cons]
    have he : 0 + ∑ l : Fin J, x.mem (counters + i * J + l.val) = t k :=
      (Nat.zero_add _).trans (H.exponent k)
    have hf : Fits w (counters + i * J + J) := by
      apply H.counterFits.of_le
      rw [Nat.add_assoc, ← Nat.succ_mul]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ k.isLt) _
    refine sum_claims H u (matrixAddress base d width b i 0) (counters + i * J) 0 J _ l f
      h
      ⟨(hy.set 12 _ (by decide)).set 9 _ (by decide), ?_, ?_, ?_⟩
      ?_ ?_ hf (he.symm ▸ H.exponentFits k) _ ?_
    · simp [R.injective.eq_iff, hy.vertex]
    · simp [R.injective.eq_iff, hy.address]
    · simp [R.injective.eq_iff, hy.counter]
    · simp [R.injective.eq_iff]
    · simp
    intro y' hy'
    rw [he] at hy'
    let tail := ((List.ofFn fun k => select (rows k) (t k)).drop (i + 1)).flatten
    refine scanRow_weight H k 0 b (t k) (counters + i * J + J) (by omega) (H.exponentFits k)
      u y' l (budget + scanClock m J b d width) f a tail h.append_right hy' enough hr ?_
    intro v z l' hl hz
    have eq : matrixAddress base d width b k.val b = matrixAddress base d width b (i + 1) 0 := by
      simp [matrixAddress, k, Nat.mul_succ, Nat.add_comm]
    rw [eq, Nat.add_assoc, ← Nat.succ_mul] at hz
    exact ih (i + 1) (by omega) v z l' hz hl

/-- A fixed program realizes the exact natural path count between the distinguished
endpoints. Only the table and the exponents vary with the input. Memory and all
registers outside the scan are preserved on every path reaching the continuation. -/
theorem matrixScan_weight (H : ScanInput w R x rows t j b width base counters J)
    (fuel budget : ℕ) (f : Option (JobPath r) → ℤ) (a : ℤ)
    (h : Cslib.Program.Contains program pc (matrixScan R pc entry))
    (ht : budget + scanClock s J b d width ≤ fuel)
    (hr : f (some ⟨.halt 0, []⟩) = 0)
    (next : ∀ (z : Data r) (l : ℕ), budget ≤ l → z.mem = x.mem →
      (∀ j, (∀ i, j ≠ R i) → z.regs j = x.regs j) →
      jobMass w program f l entry z = a) :
    jobMass w program f fuel pc x =
      (paths (List.ofFn fun k => select (rows k) (t k)).flatten j j : ℤ) * a := by
  exact scan_suffix H 0 s (Nat.zero_add _) j x fuel budget f a h
    ⟨⟨rfl, fun _ _ => rfl, fun _ _ => rfl⟩, H.start, by simp [matrixAddress, H.table],
      by simp [H.ptr]⟩ ht hr (fun z l hl hz => next z l hl hz.mem hz.outside)

end Cslib.Circuits.Arithmetic.ParseTable.CompressorMatrix
