/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedFiberGuess
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedAbsorbedProjection
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedFiberGuess
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedChoiceInputs
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedAbsorbedProjection
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.ExactNotation
import CslibFrontier.Computability.WordRAM.RegisterFrame
import CslibFrontier.Computability.WordRAM.PreservesMask
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-!
# Expand a compact ownership-restricted guess in native RAM

A fixed loop reads each original width and ownership flag. The destination
advances at the original width and the input advances only for actual chosen
fields. Empty inactive writes preserve the deterministic zero initialization.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep
namespace NativePreparedMaskedChoice

open SixPartyLayout NativeMotifInput WordRAM PlacementTable

/-- Existing width and public ownership mask tables. -/
structure Tables where
  widths : ℕ
  flags : ℕ

private abbrev bank (i : Fin 7) : Fin 17 := Fin.castAdd 10 i
private abbrev cursor : Fin 17 := 7
private abbrev stop : Fin 17 := 8
private abbrev widthBase : Fin 17 := 9
private abbrev flagBase : Fin 17 := 10
private abbrev one : Fin 17 := 11
private abbrev sourceCursor : Fin 17 := 12
private abbrev dest : Fin 17 := 13
private abbrev fullWidth : Fin 17 := 14
private abbrev addr : Fin 17 := 15
private abbrev flag : Fin 17 := 16
private abbrev src : Fin 17 := bank ArrayCopy.src
private abbrev dst : Fin 17 := bank ArrayCopy.dst
private abbrev len : Fin 17 := bank ArrayCopy.len

private def load : Code .exact 17 := ram_exact[
  addr ← widthBase + cursor; fullWidth ← *addr; addr ← flagBase + cursor; flag ← *addr;
  len ← fullWidth * flag; src ← sourceCursor; dst ← dest]

private def advance : Code .exact 17 := ram_exact[
  sourceCursor ← sourceCursor + len; dest ← dest + fullWidth; cursor ← cursor + one]

private def visit : Code .exact 17 := .seq load (.seq (ArrayCopy.exactProgram.rename bank) advance)

/-- Copy exactly the active fields into a zero-initialized output bank. -/
def stream : Code .exact 17 := .loop (.lt cursor stop) visit

/-- The native stream has separate compact input and full output cursors. -/
def streamInitial (T : Tables) (raw base count : ℕ) (mem : ℕ → ℕ) : Data 17 :=
  ⟨Fin.append (fun _ : Fin 7 => 0)
    ![0, count, T.widths, T.flags, 1, raw, base, 0, 0, 0], mem⟩

private def Fixed (T : Tables) (count : ℕ) (x : Data 17) : Prop :=
  x.regs stop = count ∧ x.regs widthBase = T.widths ∧ x.regs flagBase = T.flags ∧ x.regs one = 1

private theorem visit_exec {w count i raw target width used : ℕ} (T : Tables) (x : Data 17)
    (active : Bool) (fixed : Fixed T count x)
    (hCur : x.regs cursor = i) (hRaw : x.regs sourceCursor = raw) (hDst : x.regs dest = target)
    (hWidth : x.mem (T.widths + i) = width) (hFlag : x.mem (T.flags + i) = active.toNat)
    (hUsed : width * active.toNat = used)
    (wAddr : Fits w (T.widths + i)) (fAddr : Fits w (T.flags + i))
    (srcFit : Fits w (raw + used)) (dstFit : Fits w (target + width))
    (useBound : used ≤ width) (apart : raw + used ≤ target)
    (countFit : Fits w (i + 1)) (oneFit : Fits w 1) :
    ∃ y, ExecWithin w visit x y (7 * used + 14) ∧ Fixed T count y ∧
      y.regs cursor = i + 1 ∧ y.regs sourceCursor = raw + used ∧ y.regs dest = target + width ∧
      y.mem = ArrayCopy.copyPrefix x.mem raw target used := by
  obtain ⟨stopAt, wAt, fAt, oneAt⟩ := fixed
  have lenFit := srcFit.of_le (Nat.le_add_left .. : used ≤ raw + used)
  obtain ⟨a, loaded, aSrc, aDst, aLen, aWidth, aMem⟩ : ∃ a, ExecWithin w load x a 7 ∧
      a.regs src = raw ∧ a.regs dst = target ∧ a.regs len = used ∧
      a.regs fullWidth = width ∧ a.mem = x.mem := by
    wram_exec [load, wAt, fAt, hCur, hRaw, hDst, hWidth, hFlag, hUsed, wAddr, fAddr, lenFit]
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  have dstUsed := dstFit.of_le (Nat.add_le_add_left useBound target)
  obtain ⟨b, copy, bMem⟩ := NativePreparedAbsorbedCopy.copyBank_exec_exact bank
    (Fin.castAdd_injective 7 10) a aMem aSrc aDst aLen oneFit srcFit dstUsed apart
  have stable (k : Fin 17) (hk : 7 ≤ k.val ∧ k.val ≤ 13) : b.regs k = x.regs k :=
    (loaded.seq copy).regs_eq (Code.preserves_of_preservesAllPred
      (P := fun k => 7 ≤ k.val ∧ k.val ≤ 13) (by decide) k hk)
  have bCur := (stable cursor (by decide)).trans hCur
  have bOne := (stable one (by decide)).trans oneAt
  have bRaw := (stable sourceCursor (by decide)).trans hRaw
  have bDst := (stable dest (by decide)).trans hDst
  have bWidth : b.regs fullWidth = width := (copy.regs_eq (by decide)).trans aWidth
  have bLen : b.regs len = used := (copy.regs_eq (by decide)).trans aLen
  obtain ⟨y, bump, atCur, atRaw, atDst, yMem⟩ : ∃ y, ExecWithin w advance b y 3 ∧
      y.regs cursor = i + 1 ∧ y.regs sourceCursor = raw + used ∧ y.regs dest = target + width ∧
      y.mem = b.mem := by
    wram_exec [advance, bCur, bOne, bRaw, bDst, bWidth, bLen, srcFit, dstFit, countFit]
    exact ⟨rfl, rfl, rfl, rfl⟩
  have keep (k : Fin 17) (hk : 8 ≤ k.val ∧ k.val ≤ 11) : y.regs k = x.regs k :=
    (loaded.seq (copy.seq bump)).regs_eq (Code.preserves_of_preservesAllPred
      (P := fun k => 8 ≤ k.val ∧ k.val ≤ 11) (by decide) k hk)
  exact ⟨y, (loaded.seq (copy.seq bump)).mono (by omega),
    ⟨(keep _ (by decide)).trans stopAt, (keep _ (by decide)).trans wAt,
      (keep _ (by decide)).trans fAt, (keep _ (by decide)).trans oneAt⟩,
    atCur, atRaw, atDst, yMem.trans bMem⟩

private def running (width : ℕ → ℕ) (count : ℕ) : ℕ := ∑ i : Fin count, width i.val

private theorem running_succ (width : ℕ → ℕ) (i : ℕ) :
    running width (i + 1) = running width i + width i := by
  simp only [running, Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last]

private theorem running_at {X : Type} {n : ℕ} (L : FieldTape X n) (i : Fin n) :
    running (fun i => if hi : i < n then L.lengths ⟨i, hi⟩ else 0) i.val =
      (L.numberedSlice i).start := by
  change _ = Packing.offset L.lengths id i
  rw [Packing.offset_id_eq_sum]
  unfold running
  exact Finset.sum_congr rfl fun j _ => dite_eq_left (j.isLt.trans i.isLt)

/-- Charge each width inspection and only the compact bits actually copied. -/
def streamActiveTicks {X : Type} {n : ℕ} (L : FieldTape X n)
    (active : X → Prop) [DecidablePred active] : ℕ :=
  16 * n + 7 * (RestrictedGuess.tape L active).extent + 2

/-- The active clock fits the original uniform field-width reservation. -/
theorem streamActiveTicks_le {X : Type} {n U : ℕ} (L : FieldTape X n)
    (active : X → Prop) [DecidablePred active] (bound : ∀ i : Fin n, L.lengths i ≤ U) :
    streamActiveTicks L active ≤ n * (7 * U + 16) + 2 := by
  let C := RestrictedGuess.tape L active
  have extent : C.extent ≤ n * U := by
    unfold FieldTape.extent
    calc
      _ ≤ ∑ _ : Fin n, U := Finset.sum_le_sum fun i _ => by
        change (if active (L.order.symm i) then L.lengths i else 0) ≤ U
        split
        · exact bound i
        · exact Nat.zero_le _
      _ = _ := by simp
  unfold streamActiveTicks
  calc
    _ ≤ 16 * n + 7 * (n * U) + 2 :=
      Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left 7 extent) _) _
    _ = _ := by ring

/-- Read the real field mask and stream the compact guess into its full physical addresses. -/
theorem stream_exec_active {X : Type} {w n raw base : ℕ} (L : FieldTape X n)
    (active : X → Prop) [DecidablePred active] (T : Tables) (mem : ℕ → ℕ)
    (widthAt : ∀ i : Fin n, mem (T.widths + i.val) = L.lengths i)
    (flagAt : ∀ i : Fin n, mem (T.flags + i.val) = (decide (active (L.order.symm i))).toNat)
    (wdBefore : T.widths + n ≤ base) (flBefore : T.flags + n ≤ base)
    (rawBefore : raw + (RestrictedGuess.tape L active).extent ≤ base)
    (fit : Fits w (base + L.extent)) (countFit : Fits w n) (oneFit : Fits w 1) :
    ∃ y, ExecWithin w stream (streamInitial T raw base n mem) y (streamActiveTicks L active) ∧
      (∀ (i : Fin n) (b : Fin ((RestrictedGuess.tape L active).lengths i)),
        y.mem (base + (L.numberedSlice i).start + b.val) =
          mem (raw + ((RestrictedGuess.tape L active).numberedSlice i).start + b.val)) ∧
      ∀ a, (∀ i : Fin n, ¬(base + (L.numberedSlice i).start ≤ a ∧
        a < base + (L.numberedSlice i).start + (RestrictedGuess.tape L active).lengths i)) →
        y.mem a = mem a := by
  let C := RestrictedGuess.tape L active
  let width (i : ℕ) := if h : i < n then L.lengths ⟨i, h⟩ else 0
  let used (i : ℕ) := if h : i < n then C.lengths ⟨i, h⟩ else 0
  let dst (i : Fin n) := base + (L.numberedSlice i).start
  let src (i : Fin n) := raw + (C.numberedSlice i).start
  have le (i : Fin n) : C.lengths i ≤ L.lengths i := by
    change (if active (L.order.symm i) then L.lengths i else 0) ≤ L.lengths i
    split <;> omega
  let P (k : ℕ) (x : Data 17) :=
    k ≤ n ∧ Fixed T n x ∧ x.regs sourceCursor = raw + running used k ∧
    x.regs dest = base + running width k ∧
    (∀ i : Fin n, i.val < k → ∀ b : Fin (C.lengths i),
      x.mem (dst i + b.val) = mem (src i + b.val)) ∧
    ∀ a, (∀ i : Fin n, i.val < k → ¬(dst i ≤ a ∧ a < dst i + C.lengths i)) →
      x.mem a = mem a
  let x := streamInitial T raw base n mem
  have initCur : x.regs cursor = 0 := rfl
  have init : P (x.regs cursor) x := by
    rw [initCur]
    refine ⟨Nat.zero_le _, ⟨rfl, rfl, rfl, rfl⟩, ?_, ?_, fun _ h => (Nat.not_lt_zero _ h).elim,
      fun _ _ => rfl⟩
    · change raw = raw + running used 0
      simp [running]
    · change base = base + running width 0
      simp [running]
  let potential (x : Data 17) :=
    16 * (n - x.regs cursor) + 7 * (C.extent - running used (x.regs cursor))
  have step (x : Data 17) (ok : P (x.regs cursor) x) (go : (Cond.lt cursor stop).Holds x) :
      ∃ y t, ExecWithin w visit x y t ∧ P (y.regs cursor) y ∧
        t + 2 + potential y ≤ potential x := by
    obtain ⟨_, fixed, hSrc, hDst, earlier, frame⟩ := ok
    change x.regs cursor < x.regs stop at go
    rw [fixed.1] at go
    let i : Fin n := ⟨x.regs cursor, go⟩
    have cur : x.regs cursor = i.val := rfl
    have frameBefore (a : ℕ) (lt : a < base) : x.mem a = mem a :=
      frame a fun k _ h => (Nat.not_le_of_lt lt) ((Nat.le_add_right base _).trans h.1)
    have wAddr := (Nat.add_lt_add_left i.isLt T.widths).trans_le wdBefore
    have fAddr := (Nat.add_lt_add_left i.isLt T.flags).trans_le flBefore
    have srcEnd : src i + C.lengths i ≤ base :=
      ((Nat.add_assoc ..).trans_le (Nat.add_le_add_left (C.numberedSlice i).endpoint _)).trans
        rawBefore
    have dstEnd : dst i + L.lengths i ≤ base + L.extent :=
      (Nat.add_assoc ..).trans_le (Nat.add_le_add_left (L.numberedSlice i).endpoint _)
    have realUsed : L.lengths i * (decide (active (L.order.symm i))).toNat = C.lengths i := by
      change _ = if active (L.order.symm i) then L.lengths i else 0
      by_cases h : active (L.order.symm i) <;> simp [h]
    have srcAt : x.regs sourceCursor = src i := hSrc.trans (congrArg (raw + ·) (running_at C i))
    have dstAt : x.regs dest = dst i := hDst.trans (congrArg (base + ·) (running_at L i))
    obtain ⟨y, run, stable, next, atRaw, atDst, yMem⟩ := visit_exec T x _ fixed cur srcAt dstAt
      ((frameBefore _ wAddr).trans (widthAt i)) ((frameBefore _ fAddr).trans (flagAt i))
      realUsed (fit.of_le (wAddr.le.trans (Nat.le_add_right ..)))
      (fit.of_le (fAddr.le.trans (Nat.le_add_right ..)))
      (fit.of_le (srcEnd.trans (Nat.le_add_right ..))) (fit.of_le dstEnd)
      (le i) (srcEnd.trans (Nat.le_add_right ..)) (countFit.of_le go) oneFit
    have w : width i.val = L.lengths i := dite_eq_left i.isLt
    have u : used i.val = C.lengths i := dite_eq_left i.isLt
    refine ⟨y, 7 * C.lengths i + 14, run, ?_, ?_⟩
    · rw [next]
      refine ⟨go, stable, ?_, ?_, ?_, ?_⟩
      · rw [running_succ, running_at C i, u, ← Nat.add_assoc]
        exact atRaw
      · rw [running_succ, running_at L i, w, ← Nat.add_assoc]
        exact atDst
      · intro k hk bit
        by_cases same : k = i
        · subst k
          rw [yMem, ArrayCopy.copyPrefix_read bit.isLt]
          exact frameBefore _ ((Nat.add_lt_add_left bit.isLt _).trans_le srcEnd)
        · have earlierAt : k.val < x.regs cursor := by
            have ne : k.val ≠ i.val := fun e => same (Fin.ext e)
            rw [cur]
            omega
          rw [yMem, ArrayCopy.copyPrefix_outside]
          · exact earlier k earlierAt bit
          · intro h
            let j := dst k + bit.val - dst i
            have jt : j < C.lengths i := by dsimp [j]; omega
            let a : Fin (L.lengths k) := Fin.castLE (le k) bit
            let b : Fin (L.lengths i) := ⟨j, jt.trans_le (le i)⟩
            have ea : (L.numberedSlice k).start + a.val = (L.numberedSlice i).start + b.val := by
              apply Nat.add_left_cancel (n := base)
              have hsum : dst i + j = dst k + bit.val := Nat.add_sub_of_le h.1
              simpa only [dst, a, b, Fin.val_castLE, Nat.add_assoc] using hsum.symm
            exact same (congrArg Sigma.fst (L.location_injective (a₁ := ⟨k, a⟩) (a₂ := ⟨i, b⟩) ea))
      · intro a outside
        rw [yMem, ArrayCopy.copyPrefix_outside (outside i (Nat.lt_succ_self _))]
        exact frame a fun k hk => outside k (hk.trans (Nat.lt_succ_self _))
    · have usedEnd : running used i.val + C.lengths i ≤ C.extent := by
        rw [running_at]
        exact (C.numberedSlice i).endpoint
      dsimp only [potential]
      rw [next, cur, running_succ, u]
      omega
  obtain ⟨y, run, done, stopped⟩ := ExecWithin.loop_potential
    (cond := .lt cursor stop) (fun state => P (state.regs cursor) state) potential step init
  obtain ⟨leCount, fixed, _, _, read, frame⟩ := done
  change ¬y.regs cursor < y.regs stop at stopped
  rw [fixed.1] at stopped
  have atEnd : y.regs cursor = n := by omega
  rw [atEnd] at read frame
  refine ⟨y, ?_, fun i => read i i.isLt, fun a out => frame a (fun i _ => out i)⟩
  have startUse : running used 0 = 0 := by simp [running]
  simpa only [stream, potential, initCur, Nat.sub_zero, startUse, streamActiveTicks, C] using run

/-- Read the real field mask and stream the compact guess into its full physical addresses. -/
theorem stream_exec {X : Type} {w n raw base U : ℕ} (L : FieldTape X n)
    (active : X → Prop) [DecidablePred active] (T : Tables) (mem : ℕ → ℕ)
    (widthAt : ∀ i : Fin n, mem (T.widths + i.val) = L.lengths i)
    (flagAt : ∀ i : Fin n, mem (T.flags + i.val) = (decide (active (L.order.symm i))).toNat)
    (wdBefore : T.widths + n ≤ base) (flBefore : T.flags + n ≤ base)
    (rawBefore : raw + (RestrictedGuess.tape L active).extent ≤ base)
    (fit : Fits w (base + L.extent)) (countFit : Fits w n) (oneFit : Fits w 1)
    (bound : ∀ i : Fin n, L.lengths i ≤ U) :
    ∃ y, ExecWithin w stream (streamInitial T raw base n mem) y (n * (7 * U + 16) + 2) ∧
      (∀ (i : Fin n) (b : Fin ((RestrictedGuess.tape L active).lengths i)),
        y.mem (base + (L.numberedSlice i).start + b.val) =
          mem (raw + ((RestrictedGuess.tape L active).numberedSlice i).start + b.val)) ∧
      ∀ a, (∀ i : Fin n, ¬(base + (L.numberedSlice i).start ≤ a ∧
        a < base + (L.numberedSlice i).start + (RestrictedGuess.tape L active).lengths i)) →
        y.mem a = mem a := by
  obtain ⟨y, run, read, frame⟩ := stream_exec_active L active T mem widthAt flagAt wdBefore flBefore
    rawBefore fit countFit oneFit
  exact ⟨y, run.mono (streamActiveTicks_le L active bound), read, frame⟩

/-- Initialize the original layout and expand one compact masked choice into it. -/
def code : Code .exact 25 :=
  NativeOrdered.followedBy NativePreparedAbsorbedProjection.zeroCode stream

/-- The two stages use the original layout size and compact input base. -/
def initial (T : Tables) (raw base count extent : ℕ) (mem : ℕ → ℕ) : Data 25 :=
  NativeOrdered.banks (NativePreparedAbsorbedProjection.zeroInitial base extent mem)
    (streamInitial T raw base count mem).regs

/-- Overwrite the active fields while retaining the prescribed zeros in the other fields. -/
theorem exec_with_inactive_zeros {X : Type} {w n raw base : ℕ} (L : FieldTape X n)
    (active : X → Prop) [DecidablePred active] (T : Tables) (mem : ℕ → ℕ)
    (words : (q : X) → BitString (L.width q))
    (widthAt : ∀ i : Fin n, mem (T.widths + i.val) = L.lengths i)
    (flagAt : ∀ i : Fin n, mem (T.flags + i.val) = (decide (active (L.order.symm i))).toNat)
    (wdBefore : T.widths + n ≤ base) (flBefore : T.flags + n ≤ base)
    (rawBefore : raw + (RestrictedGuess.tape L active).extent ≤ base)
    (fit : Fits w (base + L.extent)) (countFit : Fits w n) (oneFit : Fits w 1)
    (blank : ∀ (q : X) (b : Fin (L.width q)), ¬active q →
      mem (base + (L.slice q).start + b.val) = 0)
    (rawImage : ChoiceTapeAt
      ((RestrictedGuess.tape L active).pack (RestrictedGuess.word L active words)) raw mem)
    (fixed : ∀ (q : X) (b : Fin (L.width q)), ¬active q → words q b = false) :
    ∃ y, ExecWithin w stream (streamInitial T raw base n mem) y (streamActiveTicks L active) ∧
      ChoiceTapeAt (L.pack words) base y.mem ∧
      ∀ a, a < base ∨ base + L.extent ≤ a → y.mem a = mem a := by
  let C := RestrictedGuess.tape L active
  let mask := RestrictedGuess.word L active words
  obtain ⟨y, run, read, frame⟩ := stream_exec_active L active T mem widthAt flagAt wdBefore
    flBefore rawBefore fit countFit oneFit
  have le (i : Fin n) : C.lengths i ≤ L.lengths i := by
    change (if active (L.order.symm i) then L.lengths i else 0) ≤ L.lengths i
    split <;> omega
  have readAt (q : X) (b : Fin (L.width q)) :
      y.mem (base + (L.slice q).start + b.val) = (words q b).toNat := by
    by_cases h : active q
    · let i := L.order q
      have length : C.lengths i = C.width q := by
        change C.width (C.order.symm (C.order q)) = C.width q
        rw [Equiv.symm_apply_apply]
      have maskWidth : C.width q = L.width q := ite_eq_left h
      let c := Fin.cast maskWidth.symm b
      let bi := Fin.cast length.symm c
      have val : bi.val = b.val := rfl
      have orig : (L.numberedSlice i).start = (L.slice q).start := (L.slice_start q).symm
      have compact : (C.numberedSlice i).start = (C.slice q).start := (C.slice_start q).symm
      have data := read i bi
      rw [orig, compact, val] at data
      have bit := ChoiceTapeAt.read C mask rawImage q c
      have maskRead : mask q c = words q b := by
        dsimp only [mask, RestrictedGuess.word]
        rw [dite_eq_left h]
        exact congrArg (words q) (Fin.ext rfl)
      change mem (raw + (C.slice q).start + b.val) = _ at bit
      exact data.trans (bit.trans (congrArg Bool.toNat maskRead))
    · let address := base + (L.slice q).start + b.val
      have no (i : Fin n) : ¬(base + (L.numberedSlice i).start ≤ address ∧
          address < base + (L.numberedSlice i).start + C.lengths i) := by
        intro hit
        let start := base + (L.numberedSlice i).start
        let delta := address - start
        have lt : delta < C.lengths i := by
          have right : address < start + C.lengths i := hit.2
          dsimp only [delta]
          omega
        let q' := L.order.symm i
        let j : Fin (L.width q') := ⟨delta, lt.trans_le (le i)⟩
        have addrEq : (L.slice q').start + j.val = (L.slice q).start + b.val := by
          have atSite : (L.slice q').start = (L.numberedSlice i).start := by
            unfold q'
            rw [L.slice_start, Equiv.apply_symm_apply]
            rfl
          rw [atSite]
          apply Nat.add_left_cancel (n := base)
          rw [← Nat.add_assoc, ← Nat.add_assoc]
          exact Nat.add_sub_of_le hit.1
        have eq : (⟨q', j⟩ : (q : X) × Fin (L.width q)) = ⟨q, b⟩ :=
          slice_location_injective L addrEq
        have eqOwner : q' = q := congrArg Sigma.fst eq
        have notActive : ¬active q' := fun p => h (eqOwner ▸ p)
        have zero : C.lengths i = 0 := ite_eq_right notActive
        exact (Nat.not_lt_zero _ (zero ▸ lt))
      rw [frame address no, blank q b h, fixed q b h]
      rfl
  have readAll := NativePreparedAbsorbedProjection.choiceTapeAt_of_fields L words y.mem readAt
  refine ⟨y, run, readAll, ?_⟩
  intro a h
  have no (i : Fin n) : ¬(base + (L.numberedSlice i).start ≤ a ∧
        a < base + (L.numberedSlice i).start + C.lengths i) := by
    intro hit
    have hi := (L.numberedSlice i).endpoint
    have hl := le i
    omega
  exact frame a no

/-- Run just the active-field stream when the output band has its certified initial zeros. -/
theorem exec_from_zero {X : Type} {w n raw base : ℕ} (L : FieldTape X n)
    (active : X → Prop) [DecidablePred active] (T : Tables) (mem : ℕ → ℕ)
    (words : (q : X) → BitString (L.width q))
    (widthAt : ∀ i : Fin n, mem (T.widths + i.val) = L.lengths i)
    (flagAt : ∀ i : Fin n, mem (T.flags + i.val) = (decide (active (L.order.symm i))).toNat)
    (wdBefore : T.widths + n ≤ base) (flBefore : T.flags + n ≤ base)
    (rawBefore : raw + (RestrictedGuess.tape L active).extent ≤ base)
    (fit : Fits w (base + L.extent)) (countFit : Fits w n) (oneFit : Fits w 1)
    (blank : ∀ a, base ≤ a → a < base + L.extent → mem a = 0)
    (rawImage : ChoiceTapeAt
      ((RestrictedGuess.tape L active).pack (RestrictedGuess.word L active words)) raw mem)
    (fixed : ∀ (q : X) (b : Fin (L.width q)), ¬active q → words q b = false) :
    ∃ y, ExecWithin w stream (streamInitial T raw base n mem) y (streamActiveTicks L active) ∧
      ChoiceTapeAt (L.pack words) base y.mem ∧
      ∀ a, a < base ∨ base + L.extent ≤ a → y.mem a = mem a := by
  refine exec_with_inactive_zeros L active T mem words widthAt flagAt wdBefore flBefore
    rawBefore fit countFit oneFit ?_ rawImage fixed
  intro q b _
  have stop := (L.slice q).endpoint
  have atBit := b.isLt
  exact blank _ (by omega) (by omega)

private theorem pack_zero {X : Type} {n : ℕ} (L : FieldTape X n) :
    L.pack (fun _ _ => false) = fun _ => false := by
  apply (sliceFields L.lengths).injective
  unfold FieldTape.pack
  rfl

/-- Restore a used band to zero by copying only its active fields from a compact zero band. -/
theorem exec_clear {X : Type} {w n raw base : ℕ} (L : FieldTape X n)
    (active : X → Prop) [DecidablePred active] (T : Tables) (mem : ℕ → ℕ)
    (widthAt : ∀ i : Fin n, mem (T.widths + i.val) = L.lengths i)
    (flagAt : ∀ i : Fin n, mem (T.flags + i.val) = (decide (active (L.order.symm i))).toNat)
    (wdBefore : T.widths + n ≤ base) (flBefore : T.flags + n ≤ base)
    (rawBefore : raw + (RestrictedGuess.tape L active).extent ≤ base)
    (fit : Fits w (base + L.extent)) (countFit : Fits w n) (oneFit : Fits w 1)
    (inactive : ∀ (q : X) (b : Fin (L.width q)), ¬active q →
      mem (base + (L.slice q).start + b.val) = 0)
    (zeroSource : ∀ i : Fin (RestrictedGuess.tape L active).extent, mem (raw + i.val) = 0) :
    ∃ y, ExecWithin w stream (streamInitial T raw base n mem) y (streamActiveTicks L active) ∧
      (∀ a, base ≤ a → a < base + L.extent → y.mem a = 0) ∧
      ∀ a, a < base ∨ base + L.extent ≤ a → y.mem a = mem a := by
  let C := RestrictedGuess.tape L active
  have masked : RestrictedGuess.word L active (fun _ _ => false) = fun _ _ => false := by
    funext q b
    unfold RestrictedGuess.word
    split <;> rfl
  have rawImage : ChoiceTapeAt (C.pack (RestrictedGuess.word L active (fun _ _ => false)))
      raw mem := by
    rw [masked, pack_zero]
    exact zeroSource
  obtain ⟨y, run, image, frame⟩ := exec_with_inactive_zeros L active T mem (fun _ _ => false)
    widthAt flagAt wdBefore flBefore rawBefore fit countFit oneFit inactive rawImage
    (fun _ _ _ => rfl)
  rw [pack_zero] at image
  refine ⟨y, run, ?_, frame⟩
  intro a lo hi
  have start : base + (a - base) = a := Nat.add_sub_of_le lo
  have within : a - base < L.extent := by omega
  exact start ▸ image ⟨a - base, within⟩

/-- Run the active stream in the original input registers. -/
def freshCode : Code .exact 25 :=
  stream.rename (Fin.natAdd 8)

/-- Use the same original input bank when the output already has its prescribed zeros. -/
theorem exec_fresh {X : Type} {w n raw base : ℕ} (L : FieldTape X n)
    (active : X → Prop) [DecidablePred active] (T : Tables) (mem : ℕ → ℕ)
    (words : (q : X) → BitString (L.width q))
    (widthAt : ∀ i : Fin n, mem (T.widths + i.val) = L.lengths i)
    (flagAt : ∀ i : Fin n, mem (T.flags + i.val) = (decide (active (L.order.symm i))).toNat)
    (wdBefore : T.widths + n ≤ base) (flBefore : T.flags + n ≤ base)
    (rawBefore : raw + (RestrictedGuess.tape L active).extent ≤ base)
    (fit : Fits w (base + L.extent)) (countFit : Fits w n) (oneFit : Fits w 1)
    (blank : ∀ a, base ≤ a → a < base + L.extent → mem a = 0)
    (rawImage : ChoiceTapeAt
      ((RestrictedGuess.tape L active).pack (RestrictedGuess.word L active words)) raw mem)
    (fixed : ∀ (q : X) (b : Fin (L.width q)), ¬active q → words q b = false) :
    ∃ y, ExecWithin w freshCode (initial T raw base n L.extent mem) y (streamActiveTicks L active) ∧
      ChoiceTapeAt (L.pack words) base y.mem ∧
      ∀ a, a < base ∨ base + L.extent ≤ a → y.mem a = mem a := by
  let x := initial T raw base n L.extent mem
  let mount : Fin 17 ↪ Fin 25 := Fin.natAddEmb 8
  have view : x.comap mount = streamInitial T raw base n mem := by
    refine Data.ext (funext fun i => ?_) rfl
    change Fin.append _ _ (Fin.natAdd 8 i) = _
    rw [Fin.append_right]
  obtain ⟨y, run, image, frame⟩ := exec_from_zero L active T mem words widthAt flagAt wdBefore
    flBefore rawBefore fit countFit oneFit blank rawImage fixed
  exact ⟨y.extend mount x, (view.symm ▸ run).rename mount.injective, image, frame⟩

/-- Expand the selected field packing with literal zero words in the excluded intervals. -/
theorem exec {X : Type} {w n raw base U : ℕ} (L : FieldTape X n)
    (active : X → Prop) [DecidablePred active] (T : Tables) (mem : ℕ → ℕ)
    (words : (q : X) → BitString (L.width q))
    (widthAt : ∀ i : Fin n, mem (T.widths + i.val) = L.lengths i)
    (flagAt : ∀ i : Fin n, mem (T.flags + i.val) = (decide (active (L.order.symm i))).toNat)
    (wdBefore : T.widths + n ≤ base) (flBefore : T.flags + n ≤ base)
    (rawBefore : raw + (RestrictedGuess.tape L active).extent ≤ base)
    (fit : Fits w (base + L.extent)) (countFit : Fits w n) (oneFit : Fits w 1)
    (bound : ∀ i : Fin n, L.lengths i ≤ U)
    (rawImage : ChoiceTapeAt
      ((RestrictedGuess.tape L active).pack (RestrictedGuess.word L active words)) raw mem)
    (fixed : ∀ (q : X) (b : Fin (L.width q)), ¬active q → words q b = false) :
    ∃ y, ExecWithin w code (initial T raw base n L.extent mem) y
        ((9 * L.extent + 2) + (n * (7 * U + 16) + 2)) ∧
      ChoiceTapeAt (L.pack words) base y.mem ∧
      ∀ a, a < base ∨ base + L.extent ≤ a → y.mem a = mem a := by
  let C := RestrictedGuess.tape L active
  let mask := RestrictedGuess.word L active words
  obtain ⟨z, zero, zeroed⟩ := NativePreparedAbsorbedProjection.zero_exec mem fit
  have clearFrame (a : ℕ) (h : a < base ∨ base + L.extent ≤ a) : z.mem a = mem a := by
    have owns : ¬(base ≤ a ∧ a < base + L.extent) := by omega
    rw [zeroed]
    exact WordRAM.fill_of_not_owns owns
  have widths' (i : Fin n) : z.mem (T.widths + i.val) = L.lengths i :=
    (clearFrame _ (.inl ((Nat.add_lt_add_left i.isLt _).trans_le wdBefore))).trans (widthAt i)
  have flags' (i : Fin n) : z.mem (T.flags + i.val) = (decide (active (L.order.symm i))).toNat :=
    (clearFrame _ (.inl ((Nat.add_lt_add_left i.isLt _).trans_le flBefore))).trans (flagAt i)
  have raw' : ChoiceTapeAt (C.pack mask) raw z.mem :=
    rawImage.congr_before rawBefore (fun a h => clearFrame a (.inl h))
  have blank (a : ℕ) (lo : base ≤ a) (hi : a < base + L.extent) : z.mem a = 0 := by
    rw [zeroed]
    exact WordRAM.fill_of_owns (base := base) (k := L.extent) ⟨lo, hi⟩
  obtain ⟨y, runCopy, read, frame⟩ := exec_from_zero L active T z.mem words widths' flags'
    wdBefore flBefore rawBefore fit countFit oneFit blank raw' fixed
  let rs := (streamInitial T raw base n mem).regs
  have second : ExecWithin w stream ⟨rs, z.mem⟩ y (n * (7 * U + 16) + 2) :=
    runCopy.mono (streamActiveTicks_le L active bound)
  obtain ⟨last, run, hm⟩ := NativeOrdered.followedBy_exec zero second
  exact ⟨last, run, hm.symm ▸ read,
    fun a h => (congrFun hm _).trans ((frame a h).trans (clearFrame a h))⟩

end NativePreparedMaskedChoice
end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep
