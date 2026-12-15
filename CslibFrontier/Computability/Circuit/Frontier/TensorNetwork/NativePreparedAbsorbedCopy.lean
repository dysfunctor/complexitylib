/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.TerminalFieldTape
public import CslibFrontier.Computability.WordRAM.CopyExact
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.ExactNotation
import CslibFrontier.Computability.WordRAM.RegisterFrame
import CslibFrontier.Computability.WordRAM.PreservesMask
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-!
# Copy compact absorbed choices into their actual supply intervals

The native cursor runs through just four columns per motif. It reads each
width and absolute destination in the original eight-column order and
advances through the tight private bit tape by exactly that width.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep
namespace NativePreparedAbsorbedCopy

open SixPartyLayout NativeMotifInput WordRAM

/-- The row number in the original eight-column supply arrays. -/
def ordinal (groupStart i : ℕ) : ℕ := (i / 4) * 8 + (groupStart + i % 4)

/-- Absolute bases of the admitted widths and canonical pointers. -/
structure Tables where
  widths : ℕ
  pointers : ℕ

private abbrev bank (i : Fin 7) : Fin 18 := Fin.castAdd 11 i
private abbrev cursor : Fin 18 := 7
private abbrev stop : Fin 18 := 8
private abbrev widths : Fin 18 := 9
private abbrev pointers : Fin 18 := 10
private abbrev group : Fin 18 := 11
private abbrev four : Fin 18 := 12
private abbrev eight : Fin 18 := 13
private abbrev one : Fin 18 := 14
private abbrev source : Fin 18 := 15
private abbrev addr : Fin 18 := 16
private abbrev col : Fin 18 := 17
private abbrev src : Fin 18 := bank ArrayCopy.src
private abbrev dst : Fin 18 := bank ArrayCopy.dst
private abbrev len : Fin 18 := bank ArrayCopy.len

private def query : Code .exact 18 := ram_exact[
  addr ← cursor / four; addr ← addr * eight; col ← cursor % four; col ← group + col;
  addr ← addr + col; col ← widths + addr; len ← *col; addr ← pointers + addr;
  dst ← *addr; src ← source]

private def advance : Code .exact 18 := ram_exact[source ← source + len; cursor ← cursor + one]

private def visit : Code .exact 18 := .seq query (.seq (ArrayCopy.exactProgram.rename bank) advance)

/-- One native streaming pass over the true absorbed columns. -/
def code : Code .exact 18 := .loop (.lt cursor stop) visit

/-- The width bank, absolute destination bank and compact private input start. -/
def initial (T : Tables) (motifs groupStart raw : ℕ) (mem : ℕ → ℕ) : Data 18 :=
  ⟨Fin.append (fun _ : Fin 7 => 0)
    ![0, motifs * 4, T.widths, T.pointers, groupStart, 4, 8, 1, raw, 0, 0], mem⟩

private def Fixed (T : Tables) (n groupStart : ℕ) (x : Data 18) : Prop :=
  x.regs stop = n ∧ x.regs widths = T.widths ∧ x.regs pointers = T.pointers ∧
  x.regs group = groupStart ∧ x.regs four = 4 ∧ x.regs eight = 8 ∧ x.regs one = 1

/-- Run the seven-register copy in a larger bank after loading its three arguments.
Both compact private copies and masked field copies use this same memory transformation. -/
theorem copyBank_exec_exact {r w raw target width : ℕ} (bank : Fin 7 → Fin r)
    (inj : Function.Injective bank) (x : Data r) {mem : ℕ → ℕ} (hMem : x.mem = mem)
    (hSrc : x.regs (bank ArrayCopy.src) = raw) (hDst : x.regs (bank ArrayCopy.dst) = target)
    (hLen : x.regs (bank ArrayCopy.len) = width) (one : Fits w 1)
    (srcFit : Fits w (raw + width)) (dstFit : Fits w (target + width))
    (before : raw + width ≤ target) :
    ∃ y, ExecWithin w (ArrayCopy.exactProgram.rename bank) x y (7 * width + 4) ∧
      y.mem = ArrayCopy.copyPrefix mem raw target width := by
  let z := x.comap bank
  have s : z.regs ArrayCopy.src = raw := hSrc
  have d : z.regs ArrayCopy.dst = target := hDst
  have l : z.regs ArrayCopy.len = width := hLen
  obtain ⟨y, run, copied, _⟩ := ArrayCopy.exec_exact_with_registers z one
    (by rwa [s, l]) (by rwa [d, l]) (Or.inl (by rwa [s, d, l]))
  refine ⟨y.extend bank x, ?_, ?_⟩
  · simpa only [l] using run.rename inj
  · change y.mem = _
    rw [copied, s, d, l, show z.mem = mem from hMem]

private theorem visit_exec {w n groupStart i raw dest width low : ℕ} (T : Tables) (x : Data 18)
    (fixed : Fixed T n groupStart x) (hCur : x.regs cursor = i) (hSrc : x.regs source = raw)
    (widthAt : x.mem (T.widths + ordinal groupStart i) = width)
    (ptrAt : x.mem (T.pointers + ordinal groupStart i) = dest)
    (widthFit : Fits w (T.widths + ordinal groupStart i))
    (ptrFit : Fits w (T.pointers + ordinal groupStart i))
    (srcFit : Fits w (raw + width)) (dstFit : Fits w (dest + width))
    (srcBefore : raw + width ≤ low) (dstAfter : low ≤ dest)
    (space : Fits w (i + 1)) (small : Fits w 8) :
    ∃ y, ExecWithin w visit x y (7 * width + 16) ∧ Fixed T n groupStart y ∧
      y.regs cursor = i + 1 ∧ y.regs source = raw + width ∧
      y.mem = ArrayCopy.copyPrefix x.mem raw dest width := by
  have h₀ : Fits w ((i / 4) * 8) := widthFit.of_le (by unfold ordinal; omega)
  have h₁ : Fits w (groupStart + i % 4) := widthFit.of_le (by unfold ordinal; omega)
  have hp : Fits w (ordinal groupStart i) := widthFit.of_le (Nat.le_add_left ..)
  obtain ⟨stopAt, widthsAt, pointersAt, groupAt, fourAt, eightAt, oneAt⟩ := fixed
  obtain ⟨q, setup, qSrc, qDst, qWidth, qMem⟩ : ∃ q, ExecWithin w query x q 10 ∧
      q.regs src = raw ∧ q.regs dst = dest ∧ q.regs len = width ∧ q.mem = x.mem := by
    apply WP.exists_execWithin
    unfold ordinal at hp widthFit ptrFit
    wram_exec [query, hCur, hSrc, widthsAt, pointersAt, groupAt, fourAt, eightAt,
      h₀, h₁, hp, widthFit, ptrFit]
    exact ⟨rfl, ptrAt, widthAt, rfl⟩
  obtain ⟨b, copyRun, bMem⟩ := copyBank_exec_exact bank (Fin.castAdd_injective 7 11) q
    qMem qSrc qDst qWidth (small.of_le (by decide)) srcFit dstFit (srcBefore.trans dstAfter)
  have bStable (k : Fin 18) (hk : 7 ≤ k.val ∧ k.val ≤ 15) : b.regs k = x.regs k :=
    (setup.seq copyRun).regs_eq (Code.preserves_of_preservesAllPred
      (P := fun k => 7 ≤ k.val ∧ k.val ≤ 15) (by decide) k hk)
  have bCur := (bStable cursor (by decide)).trans hCur
  have bOne := (bStable one (by decide)).trans oneAt
  have bSrc := (bStable source (by decide)).trans hSrc
  have bLen : b.regs len = width := (copyRun.regs_eq (by decide)).trans qWidth
  obtain ⟨y, bump, yCur, ySrc, yMem⟩ : ∃ y, ExecWithin w advance b y 2 ∧
      y.regs cursor = i + 1 ∧ y.regs source = raw + width ∧ y.mem = b.mem := by
    wram_exec [advance, bCur, bOne, bSrc, bLen, srcFit, space]
    exact ⟨rfl, rfl, rfl⟩
  have keep (k : Fin 18) (hk : 8 ≤ k.val ∧ k.val ≤ 14) : y.regs k = x.regs k :=
    (setup.seq (copyRun.seq bump)).regs_eq (Code.preserves_of_preservesAllPred
      (P := fun k => 8 ≤ k.val ∧ k.val ≤ 14) (by decide) k hk)
  refine ⟨y, (setup.seq (copyRun.seq bump)).mono (by omega), ?_, yCur, ySrc, yMem.trans bMem⟩
  exact ⟨(keep _ (by decide)).trans stopAt, (keep _ (by decide)).trans widthsAt,
    (keep _ (by decide)).trans pointersAt, (keep _ (by decide)).trans groupAt,
    (keep _ (by decide)).trans fourAt, (keep _ (by decide)).trans eightAt,
    (keep _ (by decide)).trans oneAt⟩

private def running (len : ℕ → ℕ) (n : ℕ) : ℕ := ∑ i : Fin n, len i.val

private theorem running_succ (len : ℕ → ℕ) (i : ℕ) :
    running len (i + 1) = running len i + len i := by
  simp only [running, Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last]

/-- Copy the compact input into the absolutely addressed private fields without any source
address bank or guessed padding. The program preserves all nonabsorbed destinations. -/
theorem exec {X : Type} {w motifs groupStart raw low high U : ℕ} (T : Tables)
    (L : FieldTape X (motifs * 4)) (mem : ℕ → ℕ) (target : Fin (motifs * 4) → ℕ)
    (groupFit : groupStart ≤ 4)
    (widthBefore : T.widths + motifs * 8 ≤ low) (pointerBefore : T.pointers + motifs * 8 ≤ low)
    (rawBefore : raw + L.extent ≤ low) (room : Fits w high) (lowHigh : low ≤ high)
    (countFit : Fits w (motifs * 4)) (small : Fits w 8)
    (atWidth : ∀ i : Fin (motifs * 4),
      mem (T.widths + ordinal groupStart i.val) = L.lengths i)
    (atTarget : ∀ i : Fin (motifs * 4),
      mem (T.pointers + ordinal groupStart i.val) = target i)
    (targetLow : ∀ i, low ≤ target i)
    (targetEnd : ∀ i, target i + L.lengths i ≤ high)
    (bound : ∀ i, L.lengths i ≤ U)
    (disjoint : Function.Injective fun b : (i : Fin (motifs * 4)) × Fin (L.lengths i) =>
      target b.fst + b.snd.val) :
    ∃ y, ExecWithin w code (initial T motifs groupStart raw mem) y
        ((motifs * 4) * (7 * U + 18) + 2) ∧
      (∀ (i : Fin (motifs * 4)) (b : Fin (L.lengths i)),
        y.mem (target i + b.val) = mem (raw + (L.numberedSlice i).start + b.val)) ∧
      ∀ a, (∀ i, ¬(target i ≤ a ∧ a < target i + L.lengths i)) → y.mem a = mem a := by
  let N := motifs * 4
  let W (i : ℕ) := if h : i < N then L.lengths ⟨i, h⟩ else 0
  have offset (i : Fin N) : running W i.val = (L.numberedSlice i).start := by
    change (∑ j : Fin i.val, W j.val) = Packing.offset L.lengths id i
    rw [Packing.offset_id_eq_sum]
    exact Finset.sum_congr rfl fun j _ => dite_eq_left (j.isLt.trans i.isLt)
  let P (k : ℕ) (x : Data 18) :=
    Fixed T N groupStart x ∧ x.regs source = raw + running W k ∧
    (∀ i : Fin N, i.val < k → ∀ b : Fin (L.lengths i),
      x.mem (target i + b.val) = mem (raw + (L.numberedSlice i).start + b.val)) ∧
    ∀ a, (∀ i : Fin N, i.val < k → ¬(target i ≤ a ∧ a < target i + L.lengths i)) →
      x.mem a = mem a
  let x := initial T motifs groupStart raw mem
  have initCur : x.regs cursor = 0 := rfl
  have start : P (x.regs cursor) x := by
    rw [initCur]
    refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_, ?_, fun _ _ => rfl⟩
    · change raw = raw + running W 0
      simp [running]
    · exact fun _ h => (Nat.not_lt_zero _ h).elim
  have step (z : Data 18) (ok : P (z.regs cursor) z) (go : z.regs cursor < N) :
      ∃ y, ExecWithin w visit z y (7 * U + 16) ∧
        P (z.regs cursor + 1) y ∧ y.regs cursor = z.regs cursor + 1 := by
    obtain ⟨fixed, src, old, frame⟩ := ok
    let i : Fin N := ⟨z.regs cursor, go⟩
    have cur : z.regs cursor = i.val := rfl
    have keep (a : ℕ) (lt : a < low) : z.mem a = mem a :=
      frame a fun k _ h => (Nat.not_le_of_lt lt) ((targetLow k).trans h.1)
    have iBound : i.val < motifs * 4 := i.isLt
    have colBound : i.val % 4 < 4 := Nat.mod_lt _ (by decide)
    have mBound : i.val / 4 < motifs := (Nat.div_lt_iff_lt_mul (by decide)).mpr iBound
    have rowBound : ordinal groupStart i.val < motifs * 8 := by unfold ordinal; omega
    have wLow : T.widths + ordinal groupStart i.val < low :=
      (Nat.add_lt_add_left rowBound _).trans_le widthBefore
    have pLow : T.pointers + ordinal groupStart i.val < low :=
      (Nat.add_lt_add_left rowBound _).trans_le pointerBefore
    have wFit := room.of_le (wLow.le.trans lowHigh)
    have pFit := room.of_le (pLow.le.trans lowHigh)
    let srcBase := raw + (L.numberedSlice i).start
    have sourceAt : z.regs source = srcBase := src.trans (congrArg (raw + ·) (offset i))
    have sourceEnd : srcBase + L.lengths i ≤ low :=
      ((Nat.add_assoc ..).trans_le
        (Nat.add_le_add_left (L.numberedSlice i).endpoint raw)).trans rawBefore
    obtain ⟨y, run, stable, next, ySrc, copied⟩ := visit_exec T z fixed cur sourceAt
      ((keep _ wLow).trans (atWidth i)) ((keep _ pLow).trans (atTarget i))
      wFit pFit (room.of_le (sourceEnd.trans lowHigh)) (room.of_le (targetEnd i))
      sourceEnd (targetLow i) (countFit.of_le go) small
    have wAt : W i.val = L.lengths i := dite_eq_left i.isLt
    refine ⟨y, run.mono (by have := bound i; omega), ⟨stable, ?_, ?_, ?_⟩, next⟩
    · rw [cur, running_succ, offset, wAt, ← Nat.add_assoc]
      exact ySrc
    · intro k hk b
      by_cases eq : k = i
      · subst k
        rw [copied, ArrayCopy.copyPrefix_read b.isLt]
        exact keep _ ((Nat.add_lt_add_left b.isLt _).trans_le sourceEnd)
      · have earlier : k.val < z.regs cursor := by
          have h : k.val ≠ i.val := fun e => eq (Fin.ext e)
          rw [cur] at hk ⊢
          omega
        rw [copied, ArrayCopy.copyPrefix_outside]
        · exact old k earlier b
        · intro within
          let j := target k + b.val - target i
          have lt : j < L.lengths i := by dsimp [j]; omega
          have addr : target k + b.val = target i + (⟨j, lt⟩ : Fin (L.lengths i)).val := by
            dsimp [j]
            omega
          exact eq (congrArg Sigma.fst (disjoint (a₁ := ⟨k, b⟩) (a₂ := ⟨i, ⟨j, lt⟩⟩) addr))
    · intro a h
      rw [copied, ArrayCopy.copyPrefix_outside (h i (Nat.lt_succ_self _))]
      exact frame a fun k hk => h k (hk.trans (Nat.lt_succ_self _))
  obtain ⟨y, run, ⟨_, _, read, frame⟩, _⟩ := ExecWithin.loop_count P
    (fun _ ok => ok.1.1) step (initCur ▸ Nat.zero_le N) start
  refine ⟨y, ?_, fun i => read i i.isLt, fun a h => frame a (fun i _ => h i)⟩
  simpa only [code, initCur, Nat.sub_zero] using run

end NativePreparedAbsorbedCopy
end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep
