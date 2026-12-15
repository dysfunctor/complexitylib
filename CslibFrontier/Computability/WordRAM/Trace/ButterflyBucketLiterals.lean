/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.ButterflyBucketEvents
import CslibFrontier.Computability.WordRAM.ExactNotation
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-!
# Read the compact literal prefix of a physical clock bucket

Only the observed value bits of the dense advice writes are issued to the
private job. The native reader computes the other event bits from the absolute
row and reads the initial register and slot bits from a shared fixed prefix.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 14][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.BucketLiterals

open Layers Probe

/-- Addresses and dimensions read by the native compact literal accessor. -/
structure Layout where
  /-- Base of the common initial register and slot bits. -/
  start : ℕ
  /-- Number of bits before the chronological event. -/
  fixedBits : ℕ
  /-- Total number of blank physical rows before the first advice write. -/
  pad : ℕ
  /-- First bit of the observed value within a complete chronological word. -/
  valueStart : ℕ
  /-- Width in bits of each observed value. -/
  word : ℕ
  /-- Absolute physical row of the first literal issued to this bucket. -/
  first : ℕ
  /-- Address of the first compact literal value bit. -/
  literals : ℕ

/-- Command bits start immediately after the observed value. -/
@[expose] def Layout.commandStart (L : Layout) : ℕ := L.valueStart + L.word

/-- A literal event is a blank read or the dense write at address `i - pad`.
Only the observed value bits of the write have to be read from its literal slice. -/
@[expose] def expected (L : Layout) (mem : ℕ → ℕ) (i b : ℕ) : ℕ :=
  if b < L.fixedBits then mem (L.start + b)
  else if i < L.pad then 0
  else if b = L.fixedBits then 1
  else if b < L.valueStart then ((i - L.pad).testBit (L.valueStart - (b + 1))).toNat
  else if b < L.commandStart then mem (L.literals + (i - L.first) * L.word + (b - L.valueStart))
  else 0

private abbrev bit : Fin 14 := 0
private abbrev time : Fin 14 := 1
private abbrev start : Fin 14 := 2
private abbrev fixedBits : Fin 14 := 3
private abbrev pad : Fin 14 := 4
private abbrev valueStart : Fin 14 := 5
private abbrev commandStart : Fin 14 := 6
private abbrev first : Fin 14 := 7
private abbrev word : Fin 14 := 8
private abbrev literals : Fin 14 := 9
private abbrev one : Fin 14 := 10
/-- Register carrying the literal bit. -/
abbrev result : Fin 14 := 11
private abbrev temp : Fin 14 := 12

/-- One fixed native branch tree reads a chronological bit at an inactive row. -/
def code : Code .exact 14 :=
  .branch (.lt bit fixedBits) (ram_exact[result ← start + bit; result ← *result]) <|
  .branch (.lt time pad) (.op (.const result 0)) <|
  .branch (.eq bit fixedBits) (.op (.const result 1)) <|
  .branch (.lt bit valueStart)
    (.seq (.op (.exactBin .sub temp valueStart one)) <|
     .seq (.op (.exactBin .sub temp temp bit)) <|
     .seq (.op (.exactBin .sub result time pad)) <|
     .seq (.op (.exactBin .shiftRight result result temp))
       (.op (.exactBin .and result result one))) <|
  .branch (.lt bit commandStart)
    (ram_exact[result ← time - first; result ← result * word; result ← literals + result;
      temp ← bit - valueStart; result ← result + temp; result ← *result])
    (.op (.const result 0))

/-- Register image for the accessor at a bucket-local bit query. -/
def initial (L : Layout) (i b : ℕ) (mem : ℕ → ℕ) : Data 14 :=
  ⟨![b, i, L.start, L.fixedBits, L.pad, L.valueStart, L.commandStart, L.first, L.word,
    L.literals, 1, 0, 0, 0], mem⟩

/-- The prefix, the compact literal tape and the arithmetic fit the current native words. -/
structure Ready (L : Layout) (i : ℕ) (w : ℕ) : Prop where
  /-- The fixed prefix is addressable. -/
  startEnd : Fits w (L.start + L.fixedBits)
  /-- The dynamic bit index is at most the end of the command bits. -/
  bitEnd : Fits w (L.commandStart + 3)
  /-- The absolute time is addressable as a number. -/
  time : Fits w i
  /-- A literal address subtracts the first issued row without underflow. -/
  literalFirst : L.pad ≤ i → L.first ≤ i
  /-- Every literal row has its observed value inside the compact tape. -/
  literalEnd : L.pad ≤ i → Fits w (L.literals + (i - L.first + 1) * L.word)

/-- The accessor's immutable and dynamic argument registers. -/
def Arguments (L : Layout) (i b : ℕ) (x : Data 14) : Prop :=
  ∀ j : Fin 14, j.val ≤ 10 → x.regs j = (initial L i b x.mem).regs j

private theorem initial_fixed (L : Layout) (i b i' b' : ℕ) (m m' : ℕ → ℕ)
    (j : Fin 14) (h : 2 ≤ j.val) :
    (initial L i b m).regs j = (initial L i' b' m').regs j := by
  revert h
  refine Fin.cases ?_ (fun k => Fin.cases ?_ (fun _ _ => rfl) k) j
  · intro h
    have : 2 ≤ 0 := h
    omega
  · intro h
    have : 2 ≤ 1 := h
    omega

/-- The accessor can reuse any scratch image left by previous calls. -/
theorem exec_from {w i b : ℕ} (L : Layout) (ready : Ready L i w) (x : Data 14)
    (args : Arguments L i b x) :
    ∃ y, ExecWithin w code x y 17 ∧ y.mem = x.mem ∧
      y.regs result = expected L x.mem i b := by
  unfold Arguments at args
  have prefixFit (h : b < L.fixedBits) := ready.startEnd.of_le (Nat.add_le_add_left h.le L.start)
  have bitFit (j : ℕ) (hj : j ≤ L.commandStart + 3) := ready.bitEnd.of_le hj
  have timeFit (j : ℕ) (hj : j ≤ i) := ready.time.of_le hj
  have valueLe : L.valueStart ≤ L.commandStart := Nat.le_add_right ..
  have command : L.commandStart = L.valueStart + L.word := rfl
  have literalFit (j : ℕ) (hi : L.pad ≤ i)
      (hj : j ≤ L.literals + ((i - L.first) * L.word + L.word)) : Fits w j :=
    (ready.literalEnd hi).of_le (by rwa [Nat.succ_mul])
  have shiftFit : Fits w ((i - L.pad) >>> (L.valueStart - 1 - b)) := by
    rw [Nat.shiftRight_eq_div_pow]
    exact ready.time.of_le ((Nat.div_le_self ..).trans (Nat.sub_le ..))
  have readBit : ((i - L.pad) >>> (L.valueStart - 1 - b)) &&& 1 =
      ((i - L.pad).testBit (L.valueStart - (b + 1))).toNat := by
    rw [show L.valueStart - 1 - b = L.valueStart - (b + 1) by omega,
      Nat.and_one_is_mod, Nat.toNat_testBit, Nat.shiftRight_eq_div_pow]
  have fitsBit : Fits w (((i - L.pad) >>> (L.valueStart - 1 - b)) &&& 1) := by
    rw [readBit]
    exact bitFit _ ((Bool.toNat_le _).trans (by omega))
  wram_exec [code, args, initial, Matrix.cons_val, bit, time, start, fixedBits, pad, valueStart,
    commandStart, first, word, literals, one, prefixFit, bitFit, timeFit, literalFit, shiftFit,
    fitsBit, ready.literalFirst]
  all_goals
    wram_simp
    clear args
    simp_all only [expected, ↓reduceIte]

/-- Native execution of one bit of the compact literal row. No memory is written. -/
theorem exec {w i b : ℕ} (L : Layout) (ready : Ready L i w) (mem : ℕ → ℕ) :
    ∃ y, ExecWithin w code (initial L i b mem) y 17 ∧ y.mem = mem ∧
      y.regs result = expected L mem i b :=
  exec_from L ready (initial L i b mem) (fun _ _ => rfl)

/-- A row's chronological bit directly from its fixed start and dense advice value. -/
theorem expected_emit {w fixed : ℕ} (start pad first tape i : ℕ) (mem : ℕ → ℕ)
    (fixedWord : BitString fixed) (addr : Fin (2 ^ (w + 1))) (val : Fin (2 ^ w))
    (ha : addr.val = i - pad) (hz : i < pad → val.val = 0)
    (hFixed : ∀ j : Fin fixed, mem (start + j.val) = (fixedWord j).toNat)
    (hTape : pad ≤ i → ∀ j : Fin w,
      mem (tape + (i - first) * w + j.val) = (BitString.highBits w val.val j).toNat)
    (j : Fin (fixed + EventOutput.outputWidth w)) :
    let L : Layout := ⟨start, fixed, pad, fixed + 1 + (w + 1), w, first, tape⟩
    expected L mem i j.val =
      (Fin.append fixedWord (Fin.append (probeBits (decide (pad ≤ i)) addr val)
        (fun _ => false)) j).toNat := by
  intro L
  have hCmd : L.commandStart = fixed + 1 + (w + 1) + w := rfl
  refine Fin.addCases (fun j => ?_) (fun z => Fin.addCases
    (fun q => Fin.cases ?_ (fun p => Fin.addCases (fun a => ?_) (fun b => ?_) p) q)
    (fun p => ?_) z) j
  all_goals simp only [expected, L, hCmd, Fin.append_left, Fin.append_right,
    Fin.val_castAdd, Fin.val_natAdd, probeBits, Fin.cons_zero, Fin.cons_succ, Fin.val_succ,
    Fin.val_zero]
  · rw [ite_eq_left j.isLt]
    exact hFixed j
  · have ht : EventOutput.probeWidth w = w + 1 + w + 1 := rfl
    rw [ht, ite_eq_right (by omega)]
    split
    · rfl
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      rfl
  · change (if fixed < fixed then _ else if i < pad then 0 else if fixed = fixed then 1 else _) =
      (decide (pad ≤ i)).toNat
    by_cases hh : i < pad <;> simp [hh, show (pad ≤ i) ↔ ¬ (i < pad) by omega]
  · have hj := a.isLt
    rw [ite_eq_right (by omega)]
    by_cases hh : i < pad
    · rw [ite_eq_left hh, BitString.highBits_apply_testBit addr.isLt, ha,
        Nat.sub_eq_zero_of_le hh.le]
      simp only [Nat.zero_testBit, Bool.toNat_false]
    · rw [ite_eq_right hh, ite_eq_right (by omega), ite_eq_left (by omega),
        BitString.highBits_apply_testBit addr.isLt, ha]
      have hbit : fixed + 1 + (w + 1) - (fixed + (a.val + 1) + 1) =
          w + 1 - (a.val + 1) := by omega
      rw [hbit]
      rfl
  · have hj := b.isLt
    rw [ite_eq_right (by omega)]
    by_cases hh : i < pad
    · rw [ite_eq_left hh, BitString.highBits_apply_testBit val.isLt, hz hh]
      simp only [Nat.zero_testBit, Bool.toNat_false]
    · rw [ite_eq_right hh, ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_left (by omega)]
      have hj : fixed + (w + 1 + b.val + 1) - (fixed + 1 + (w + 1)) = b.val := by omega
      rw [hj]
      exact hTape (Nat.le_of_not_gt hh) b

/-- The fixed register and zero-slot columns transmitted once per bucket. -/
def fixedWord {r k : ℕ} (w : ℕ) (start : RowAdjacency.Row r k) :
    BitString ((r + 2) * k + (w + 1)) :=
  Fin.append (RowAdjacency.packedRow start)
    (Fin.append ((BitString.equivFin w).symm 0) (fun _ => false))

/-- The actual dense prefix can be checked from only its clipped literal value bits. -/
theorem expected_issued {h low t r k w : ℕ}
    (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w)))
    (dense : ∀ j : Fin advice.length, (advice[j]).1.val = j.val) (l : Lane h)
    (start : RowAdjacency.Row r k) (fixedAt tape : ℕ) (mem : ℕ → ℕ)
    (fixed : ∀ b : Fin ((r + 2) * k + (w + 1)),
      mem (fixedAt + b.val) = (fixedWord w start b).toNat)
    (literal : ∀ i : Fin (Clock.bucketAdvice h low t advice l).length, ∀ b : Fin w,
      mem (tape + i.val * w + b.val) =
        (BitString.highBits w ((Clock.bucketAdvice h low t advice l)[i]).2.val b).toNat)
    (o : Offset low) (ho : (Batcher.row l o).val < (Clock.literals h low t advice).length)
    (b : Fin (Clock.tickWidth r k w)) :
    let pad := 2 ^ (h + low) - (advice.length + t)
    let base := l.val * 2 ^ low
    let first := LiteralSlices.cut pad advice.length base
    let plen := (r + 2) * k + (w + 1)
    let L : Layout := ⟨fixedAt, plen, pad, plen + 1 + (w + 1), w, pad + first, tape⟩
    let emit := Clock.issuedLiteral base pad first (Clock.bucketAdvice h low t advice l) o
    expected L mem (Batcher.row l o).val b.val = (Clock.pack start (false, 0) emit b).toNat := by
  intro pad base first plen L emit
  let i := (Batcher.row l o).val
  have hTime : i = base + o.val := by
    change o.val + 2 ^ low * l.val = l.val * 2 ^ low + o.val
    rw [Nat.mul_comm (2 ^ low), Nat.add_comm]
  have hPre : (Clock.literals h low t advice).length = pad + advice.length := by
    simp only [Clock.literals, List.length_append, List.length_replicate, List.length_map, pad]
  rw [hPre] at ho
  by_cases hp : i < pad
  · have he : emit = Fin.append (probeBits false 0 0) (fun _ => false) := by
      have h := hTime ▸ hp
      change (if base + o.val < pad then _ else _) = _
      rw [ite_eq_left h]
    rw [he]
    have h := expected_emit fixedAt pad (pad + first) tape i mem (fixedWord w start)
      0 0 (by change 0 = i - pad; omega) (fun _ => rfl) fixed
      (fun hh => (Nat.not_le_of_gt hp hh).elim) b
    simpa only [Clock.pack, fixedWord, show ¬ pad ≤ i from Nat.not_le_of_gt hp, decide_false]
      using h
  · have hlo : base ≤ i := hTime.symm ▸ Nat.le_add_right base o.val
    have hup : i < base + 2 ^ low := hTime.symm ▸ Nat.add_lt_add_left o.isLt base
    have hPad := Nat.le_of_not_gt hp
    let a := i - pad
    have ha : a < advice.length := by omega
    have hRow : pad + a = i := Nat.add_sub_of_le hPad
    let count := LiteralSlices.count pad advice.length base (2 ^ low)
    have memSlice : first ≤ a ∧ a < first + count :=
      LiteralSlices.mem_iff.mpr ⟨ha, hRow ▸ hlo, hRow ▸ hup⟩
    have hidx : a - first < (Clock.bucketAdvice h low t advice l).length := by
      rw [Clock.bucketAdvice_length]
      change a - first < count
      omega
    let j : Fin (Clock.bucketAdvice h low t advice l).length := ⟨a - first, hidx⟩
    let e := advice[a]
    have hj : j.val < count := by change a - first < count; omega
    have hGet : (Clock.bucketAdvice h low t advice l)[j.val]? = some e := by
      change ((advice.drop first).take count)[j.val]? = _
      rw [List.getElem?_take_of_lt hj, List.getElem?_drop]
      have he : first + j.val = a := Nat.add_sub_of_le memSlice.1
      rw [he, List.getElem?_eq_getElem ha]
    have hGet' : (Clock.bucketAdvice h low t advice l)[j] = e := by
      change (Clock.bucketAdvice h low t advice l)[j.val] = e
      rw [List.getElem?_eq_getElem j.isLt] at hGet
      exact Option.some.inj hGet
    have he : emit = Fin.append (probeBits true e.1 e.2) (fun _ => false) := by
      change (if base + o.val < pad then _ else _) = _
      rw [← hTime, ite_eq_right hp]
      change ((Clock.bucketAdvice h low t advice l)[j.val]?).elim _ _ = _
      rw [hGet]
      rfl
    have hv (c : Fin w) : mem (tape + (i - (pad + first)) * w + c.val) =
        (BitString.highBits w e.2.val c).toNat := by
      have hi : i - (pad + first) = j.val := by change i - (pad + first) = a - first; omega
      have h := literal j c
      rw [hGet'] at h
      rwa [hi]
    rw [he]
    have h := expected_emit fixedAt pad (pad + first) tape i mem (fixedWord w start)
      e.1 e.2 (dense ⟨a, ha⟩) (fun bad => (hp bad).elim) fixed (fun _ => hv) b
    simpa only [Clock.pack, fixedWord, hPad, decide_true] using h

/-- The physical clipping bounds suffice for an exact native query of the packed literal row. -/
theorem issued_exec {h low t r k w m : ℕ}
    (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w)))
    (dense : ∀ j : Fin advice.length, (advice[j]).1.val = j.val) (l : Lane h)
    (start : RowAdjacency.Row r k) (fixedAt tape : ℕ) (mem : ℕ → ℕ)
    (o : Offset low) (ho : (Batcher.row l o).val < (Clock.literals h low t advice).length)
    (b : Fin (Clock.tickWidth r k w)) :
    let pad := 2 ^ (h + low) - (advice.length + t)
    let base := l.val * 2 ^ low
    let first := LiteralSlices.cut pad advice.length base
    let plen := (r + 2) * k + (w + 1)
    let slice := Clock.bucketAdvice h low t advice l
    let L : Layout := ⟨fixedAt, plen, pad, plen + 1 + (w + 1), w, pad + first, tape⟩
    let emit := Clock.issuedLiteral base pad first slice o
    Fits m (fixedAt + plen) → Fits m (tape + slice.length * w) →
      Fits m (Clock.tickWidth r k w) → Fits m (2 ^ (h + low)) →
      (∀ j : Fin plen, mem (fixedAt + j.val) = (fixedWord w start j).toNat) →
      (∀ i : Fin slice.length, ∀ j : Fin w, mem (tape + i.val * w + j.val) =
        (BitString.highBits w (slice[i]).2.val j).toNat) →
      ∃ y, ExecWithin m code (initial L (Batcher.row l o).val b.val mem) y 17 ∧
        y.mem = mem ∧ y.regs result = (Clock.pack start (false, 0) emit b).toNat := by
  intro pad base first plen slice L emit fixedEnd tapeEnd widthFits timeFits fixed image
  let i := (Batcher.row l o).val
  have hTime : i = base + o.val := by
    change o.val + 2 ^ low * l.val = l.val * 2 ^ low + o.val
    rw [Nat.mul_comm (2 ^ low), Nat.add_comm]
  have hPre : (Clock.literals h low t advice).length = pad + advice.length := by
    simp only [Clock.literals, List.length_append, List.length_replicate, List.length_map, pad]
  rw [hPre] at ho
  have hFirst : ∀ _ : pad ≤ i, first ≤ i - pad := fun _ =>
    (Nat.min_le_right _ _).trans (Nat.sub_le_sub_right (hTime.symm ▸ Nat.le_add_right base o.val) _)
  have ready : Ready L i m := by
    have hWidth : L.commandStart + 3 = Clock.tickWidth r k w := by
      change plen + 1 + (w + 1) + w + 3 = plen + ((w + 1 + w) + 1 + 3)
      omega
    refine ⟨fixedEnd, by rw [hWidth]; exact widthFits,
      timeFits.of_le (Batcher.row l o).isLt.le, ?_, ?_⟩
    · intro h
      change pad ≤ i at h
      change pad + first ≤ i
      have := hFirst h
      omega
    · intro hPad
      change pad ≤ i at hPad
      have hl : base ≤ i := hTime.symm ▸ Nat.le_add_right base o.val
      have hr : i < base + 2 ^ low := hTime.symm ▸ Nat.add_lt_add_left o.isLt base
      have ha : pad + (i - pad) = i := Nat.add_sub_of_le hPad
      have hc : first ≤ i - pad ∧ i - pad < first +
          LiteralSlices.count pad advice.length base (2 ^ low) :=
        (LiteralSlices.mem_iff (pad := pad) (length := advice.length)
          (base := base) (size := 2 ^ low) (i := i - pad)).mpr
          ⟨by omega, by rw [ha]; exact hl, by rw [ha]; exact hr⟩
      have hlen : slice.length = LiteralSlices.count pad advice.length base (2 ^ low) :=
        Clock.bucketAdvice_length h low t advice l
      apply tapeEnd.of_le
      change tape + (i - (pad + first) + 1) * w ≤ tape + slice.length * w
      apply Nat.add_le_add_left
      apply Nat.mul_le_mul_right
      omega
  obtain ⟨y, he, hm, hv⟩ := exec (b := b.val) L ready mem
  have hLit := expected_issued (t := t) advice dense l start fixedAt tape mem fixed image o
    (by rw [hPre]; exact ho) b
  exact ⟨y, he, hm, hv.trans hLit⟩

namespace Scan

/-- A rectangle of inactive chronological bits at the front of the source port. -/
structure Geometry where
  /-- Number of inactive rows in this bucket. -/
  rows : ℕ
  /-- Width of the chronological field. -/
  chron : ℕ
  /-- Stride of the physical layer-zero word. -/
  stride : ℕ
  /-- Base address of the occupied outgoing port. -/
  source : ℕ
  /-- Absolute physical row of the first offset. -/
  time : ℕ

private abbrev accessBank : Fin 14 → Fin 25 := Fin.castAdd 11
private abbrev index : Fin 25 := 14
private abbrev limit : Fin 25 := 15
private abbrev chron : Fin 25 := 16
private abbrev stride : Fin 25 := 17
private abbrev source : Fin 25 := 18
private abbrev baseTime : Fin 25 := 19
private abbrev one : Fin 25 := 20
/-- Running Boolean accumulator for all inspected bits. -/
abbrev verdict : Fin 25 := 21
private abbrev row : Fin 25 := 22
private abbrev read : Fin 25 := 23

private def readCode : Code .exact 25 :=
  .seq (.op (.exactBin .mod (accessBank bit) index chron)) <|
  .seq (.op (.exactBin .div row index chron)) <|
  .seq (.op (.exactBin .add (accessBank time) baseTime row)) <|
  .seq (.op (.exactBin .mul read row stride)) <|
  .seq (.op (.exactBin .add read source read)) <|
  .seq (.op (.exactBin .add read read (accessBank bit))) (.op (.load read read))

private def compareCode : Code .exact 25 :=
  .seq (.branch (.eq read (accessBank result)) (.op (.copy verdict verdict))
      (.op (.const verdict 0)))
    (.op (.exactBin .add index index one))

private def body : Code .exact 25 :=
  .seq readCode (.seq (BucketLiterals.code.rename accessBank) compareCode)

/-- One program scans the actual inactive layer-zero rectangle. -/
def code : Code .exact 25 := .loop (.lt index limit) body

/-- Shared accessor registers and the independent rectangle cursor. -/
@[expose] def initial (G : Geometry) (L : Layout) (mem : ℕ → ℕ) : Data 25 :=
  ⟨fun j => Fin.addCases (m := 14) (n := 11) (BucketLiterals.initial L 0 0 mem).regs
    ![0, G.rows * G.chron, G.chron, G.stride, G.source, G.time, 1, 1, 0, 0, 0] j, mem⟩

/-- Address bounds and the packed literal contract for the visited rows. -/
structure Ready (G : Geometry) (L : Layout) (w : ℕ) : Prop where
  /-- Physical rectangle stride includes the chronological field. -/
  chron : G.chron ≤ G.stride
  /-- The source fits in memory. -/
  sourceEnd : Fits w (G.source + G.rows * G.stride)
  /-- Every observed bit is handled by the compact accessor. -/
  rows : ∀ i < G.rows, BucketLiterals.Ready L (G.time + i) w

private def fixed (j : Fin 25) : Prop :=
  (2 ≤ j.val ∧ j.val ≤ 10) ∨ (15 ≤ j.val ∧ j.val ≤ 20)

private instance (j : Fin 25) : Decidable (fixed j) := inferInstanceAs (Decidable (_ ∨ _))

private def Fixed (G : Geometry) (L : Layout) (x : Data 25) : Prop :=
  ∀ j, fixed j → x.regs j = (initial G L x.mem).regs j

private theorem fixed_reg {G : Geometry} {L : Layout} {x : Data 25} (H : Fixed G L x) (j : Fin 25)
    (hj : fixed j := by decide) : x.regs j = (initial G L x.mem).regs j := H j hj

private theorem read_exec {w : ℕ} (G : Geometry) (L : Layout) (ready : Ready G L w) (x : Data 25)
    (F : Fixed G L x) (hi : x.regs index < G.rows * G.chron) :
    let i := x.regs index / G.chron
    let j := x.regs index % G.chron
    ∃ y, ExecWithin w readCode x y 7 ∧ y.mem = x.mem ∧
      y.regs (accessBank bit) = j ∧ y.regs (accessBank time) = G.time + i ∧
      y.regs read = x.mem (G.source + i * G.stride + j) := by
  intro i j
  have hpos : 0 < G.chron := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hi
  have hil : i < G.rows := (Nat.div_lt_iff_lt_mul hpos).mpr hi
  have hjl : j < G.chron := Nat.mod_lt _ hpos
  have ht := (ready.rows i hil).time
  have hEnd := ready.sourceEnd
  have hmul : i * G.stride + G.stride ≤ G.rows * G.stride := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ hil
  have hfitAddr := hEnd.of_le ((Nat.add_le_add_left hmul _))
  have hi1 := hEnd.of_le (((Nat.div_le_self (x.regs index) G.chron).trans hi.le).trans
    ((Nat.mul_le_mul_left G.rows ready.chron).trans (Nat.le_add_left ..)))
  have hj1 := hEnd.of_le ((Nat.mod_le (x.regs index) G.chron).trans
    (hi.le.trans ((Nat.mul_le_mul_left G.rows ready.chron).trans (Nat.le_add_left ..))))
  have hMul := hEnd.of_le ((Nat.le_add_right (i * G.stride) G.stride).trans
    (hmul.trans (Nat.le_add_left ..)))
  have hStart := hfitAddr.of_le (Nat.le_add_right ..)
  have hAddr : Fits w (G.source + i * G.stride + j) := hfitAddr.of_le (by
    rw [← Nat.add_assoc]
    exact Nat.add_le_add_left (hjl.le.trans ready.chron) _)
  have a0 : x.regs chron = G.chron := fixed_reg F chron
  have a1 : x.regs stride = G.stride := fixed_reg F stride
  have a2 : x.regs source = G.source := fixed_reg F source
  have a3 : x.regs baseTime = G.time := fixed_reg F baseTime
  wram_exec [readCode, a0, a1, a2, a3, ht, hi1, hj1, hMul, hStart, hAddr, hpos, i, j]
  wram_simp [i, j]

private theorem read_preserves_args : ∀ (k : Fin 14), 2 ≤ k.val →
    readCode.Preserves (accessBank k) := by decide

private theorem body_preserves_fixed : ∀ j : Fin 25, fixed j → body.Preserves j := by decide

private theorem step {w : ℕ} (G : Geometry) (L : Layout) (ready : Ready G L w) (x : Data 25)
    (F : Fixed G L x) (hi : x.regs index < G.rows * G.chron) :
    let i := x.regs index / G.chron
    let j := x.regs index % G.chron
    ∃ y, ExecWithin w body x y 29 ∧ y.mem = x.mem ∧ y.regs index = x.regs index + 1 ∧
      y.regs verdict =
        if x.mem (G.source + i * G.stride + j) = expected L x.mem (G.time + i) j
        then x.regs verdict else 0 := by
  intro i j
  have hpos : 0 < G.chron := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hi
  have hrow : i < G.rows := (Nat.div_lt_iff_lt_mul hpos).mpr hi
  obtain ⟨y, hy, hm, hyb, hyt, hyr⟩ := read_exec G L ready x F hi
  let a := y.comap accessBank
  have aArgs : Arguments L (G.time + i) j a := by
    intro k hk
    by_cases hb : k = bit
    · subst k
      exact hyb
    by_cases ht : k = time
    · subst k
      exact hyt
    have hn0 : k.val ≠ 0 := fun e => hb (Fin.ext e)
    have hn1 : k.val ≠ 1 := fun e => ht (Fin.ext e)
    have hlo : 2 ≤ k.val := by omega
    have hfixed : fixed (accessBank k) := Or.inl ⟨hlo, hk⟩
    have he := (hy.regs_eq (read_preserves_args k hlo)).trans (fixed_reg F _ hfixed)
    have h0 : y.regs (accessBank k) = (BucketLiterals.initial L 0 0 x.mem).regs k := by
      simpa only [initial, Fin.addCases_left] using he
    exact h0.trans (initial_fixed L _ _ _ _ _ _ k hlo)
  obtain ⟨z, hz, hzm, hzv⟩ := exec_from L (ready.rows i hrow) a aArgs
  have hInj : accessBank.Injective := Fin.castAdd_injective _ _
  let after := z.extend accessBank y
  have hMain : ExecWithin w (BucketLiterals.code.rename accessBank) y after 17 := hz.rename hInj
  have hRef : after.regs (accessBank result) = expected L x.mem (G.time + i) j := by
    have hv := congrArg (fun t : Data 14 => t.regs result) (Data.comap_extend hInj z y)
    exact hv.trans (by simpa only [a, Data.comap_mem, hm] using hzv)
  have ham : after.mem = x.mem := hzm.trans hm
  have hr : after.regs read = x.mem (G.source + i * G.stride + j) :=
    (hMain.regs_eq (by decide)).trans hyr
  have hIdx : after.regs index = x.regs index :=
    (hMain.regs_eq (by decide)).trans (hy.regs_eq (by decide))
  have hOne : after.regs one = 1 :=
    (hMain.regs_eq (by decide)).trans ((hy.regs_eq (by decide)).trans (fixed_reg F one))
  have hv : after.regs verdict = x.regs verdict :=
    (hMain.regs_eq (by decide)).trans (hy.regs_eq (by decide))
  have hf := ready.sourceEnd.of_le
    (hi.trans_le ((Nat.mul_le_mul_left G.rows ready.chron).trans (Nat.le_add_left ..)))
  have hCompare : ∃ u, ExecWithin w compareCode after u 5 ∧ u.mem = x.mem ∧
      u.regs index = x.regs index + 1 ∧
      u.regs verdict = if x.mem (G.source + i * G.stride + j) = expected L x.mem (G.time + i) j
        then x.regs verdict else 0 := by
    wram_exec [compareCode, hr, hRef, hIdx, hOne, hv, hf, fits_zero w] <;>
      wram_simp [hc, ham]
  obtain ⟨u, hu, hum, hui, huv⟩ := hCompare
  exact ⟨u, hy.seq (hMain.seq hu), hum, hui, huv⟩

/-- All inactive chronological bits are compared in physical row order, from arbitrary scratch. -/
theorem exec {w : ℕ} (G : Geometry) (L : Layout) (ready : Ready G L w) (mem : ℕ → ℕ) :
    ∃ y, ExecWithin w code (initial G L mem) y (31 * (G.rows * G.chron) + 2) ∧ y.mem = mem ∧
      y.regs verdict ≤ 1 ∧ (y.regs verdict = 1 ↔ ∀ i < G.rows, ∀ b < G.chron,
        mem (G.source + i * G.stride + b) = expected L mem (G.time + i) b) := by
  exact BucketEvents.scan_exec (index := index) (limit := limit) (verdict := verdict)
    (rows := G.rows) (width := G.chron) (body := body) (ticks := 29) (Fixed G L)
    (fun m i b => m (G.source + i * G.stride + b) = expected L m (G.time + i) b)
    (initial G L mem) (fun _ _ => rfl) rfl rfl (fun _ h => fixed_reg h limit)
    (fun hz ha j side => (ha.regs_eq (body_preserves_fixed j side)).trans (hz j side))
    (step G L ready)

/-- The source port and the clipped prefix give the native inactive-row rectangle. -/
@[expose] def physical {h : ℕ} (v : Position h) (low r k w base pre : ℕ) : Geometry :=
  let source := BucketEvents.physical v.1 v.2 low r k w base
  ⟨min source.rows (pre - source.time), source.chron, source.width, source.source, source.time⟩

/-- The full native chronological launch test reads exact bits on the occupied
source port and compares only the inactive rows to the compact issued literals. -/
theorem physical_exec {h low t r k w m base : ℕ} (v : Position h) (hv : v.1.val = 0)
    (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w)))
    (dense : ∀ j : Fin advice.length, (advice[j]).1.val = j.val)
    (start : RowAdjacency.Row r k) (fixedAt tape : ℕ) (mem : ℕ → ℕ)
    (out : Bool → Clock.Port h low r k w → Bool) :
    let pre := (Clock.literals h low t advice).length
    let width := Clock.tickWidth r k w + Clock.memoryWidth h low w
    let P := RelayScan.physical v.1 low width base
    let G := physical v low r k w base pre
    let pad := 2 ^ (h + low) - (advice.length + t)
    let first := LiteralSlices.cut pad advice.length G.time
    let plen := (r + 2) * k + (w + 1)
    let L : Layout := ⟨fixedAt, plen, pad, plen + 1 + (w + 1), w, pad + first, tape⟩
    let slice := Clock.bucketAdvice h low t advice v.2
    let issued := Clock.issuedLiteral G.time pad first slice
    let selected := Butterfly.selected (Neighbors.mask (Clock.physicalSchedule h low r k w)) v.1 out
    let src := FreeInput.input selected
    Ready G L m →
      (∀ b s, mem (P.outBase b + SlotDirection.ordinal s) = (out b s).toNat) →
      (∀ j : Fin plen, mem (fixedAt + j.val) = (fixedWord w start j).toNat) →
      (∀ i : Fin slice.length, ∀ j : Fin w, mem (tape + i.val * w + j.val) =
        (BitString.highBits w (slice[i]).2.val j).toNat) →
      ∃ y, ExecWithin m code (initial G L mem) y (31 * (G.rows * G.chron) + 2) ∧
        y.mem = mem ∧ y.regs verdict ≤ 1 ∧
        (y.regs verdict = 1 ↔ ∀ o : Offset low, (Batcher.row v.2 o).val < pre →
          src o ∘ Fin.castAdd (Clock.memoryWidth h low w) =
            Clock.pack start (false, 0) (issued o)) := by
  intro pre width P G pad first plen L slice issued selected src ready ports fixed image
  have hTime (o : Offset low) : (Batcher.row v.2 o).val = G.time + o.val := by
    change o.val + 2 ^ low * v.2.val = v.2.val * 2 ^ low + o.val
    rw [Nat.mul_comm (2 ^ low), Nat.add_comm]
  have hRow (o : Offset low) : o.val < G.rows ↔ (Batcher.row v.2 o).val < pre := by
    have hb := o.isLt
    rw [hTime]
    change o.val < min (2 ^ low) (pre - G.time) ↔ G.time + o.val < pre
    omega
  have hRange : G.rows ≤ 2 ^ low := Nat.min_le_left ..
  have hCompare (o : Offset low) (ho : (Batcher.row v.2 o).val < pre) (b : Fin G.chron) :
      mem (G.source + o.val * G.stride + b.val) = expected L mem (G.time + o.val) b.val ↔
        src o (Fin.castAdd (Clock.memoryWidth h low w) b) =
          Clock.pack start (false, 0) (issued o) b := by
    rw [← hTime o]
    have hl := expected_issued (t := t) advice dense v.2 start fixedAt tape mem fixed image o ho b
    have ho := BucketEvents.source_read v hv mem out o (Fin.castAdd (Clock.memoryWidth h low w) b)
      ports
    change mem (G.source + o.val * G.stride + b.val) =
      (src o (Fin.castAdd (Clock.memoryWidth h low w) b)).toNat at ho
    change expected L mem (Batcher.row v.2 o).val b.val =
      (Clock.pack start (false, 0) (issued o) b).toNat at hl
    rw [ho, hl]
    exact ⟨fun he => by
      have inj : Function.Injective Bool.toNat := by
        intro a b h
        cases a <;> cases b <;> simp_all
      exact inj he, congrArg Bool.toNat⟩
  obtain ⟨y, he, hm, hb, hv⟩ := exec G L ready mem
  refine ⟨y, he, hm, hb, hv.trans ?_⟩
  constructor
  · intro h o ho
    funext b
    exact (hCompare o ho b).mp (h o.val ((hRow o).mpr ho) b.val b.isLt)
  · intro h i hi b hb
    let o : Offset low := ⟨i, hi.trans_le hRange⟩
    have ho := (hRow o).mp hi
    exact (hCompare o ho ⟨b, hb⟩).mpr (congrFun (h o ho) ⟨b, hb⟩)

end Scan

end Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.BucketLiterals
