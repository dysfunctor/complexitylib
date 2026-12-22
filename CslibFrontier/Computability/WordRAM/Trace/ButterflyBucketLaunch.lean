/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.ButterflyBucketLiterals
public import CslibFrontier.Computability.WordRAM.RegisterCopy
import CslibFrontier.Computability.WordRAM.RegisterFrame
import CslibFrontier.Computability.WordRAM.Sequence
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-!
# Native launch check of a physical clock bucket

One read-only program checks port padding, carry copies and the complete
layer-zero source word. It scans the event ties and only the literal prefix
and compares each inactive word with the clipped description bits.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 14][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.BucketLaunch

open Layers Probe

private abbrev left (s : ℕ) {r : ℕ} : Fin r → Fin (r + s) := Fin.castAdd s
private abbrev right (r : ℕ) {s : ℕ} : Fin s → Fin (r + s) := Fin.natAdd r

/-- Pair two register banks over the same immutable memory. -/
@[expose] def pair {r s : ℕ} (x : Data r) (y : Data s) : Data (r + s) :=
  ⟨fun i => Fin.addCases x.regs y.regs i, x.mem⟩

/-- The left bank of a pair. -/
theorem comap_pair_left {r s : ℕ} (x : Data r) (y : Data s) :
    (pair x y).comap (Fin.castAdd s) = x :=
  Data.ext (funext fun _ => by simp only [pair, Data.comap_regs, Fin.addCases_left]) rfl

/-- Run the left bank and then the right bank, which starts on the memory the left bank leaves.
The final registers are those of both banks. -/
theorem seq_exec {w r s T U : ℕ} {p : Code .exact r} {q : Code .exact s}
    {x₁ y₁ : Data r} {x₂ y₂ : Data s} (h₁ : ExecWithin w p x₁ y₁ T)
    (h₂ : ExecWithin w q x₂ y₂ U) (hm : x₂.mem = y₁.mem) :
    ExecWithin w (.seq (p.rename (Fin.castAdd s)) (q.rename (Fin.natAdd r))) (pair x₁ x₂)
      ⟨Fin.addCases y₁.regs y₂.regs, y₂.mem⟩ (T + U) := by
  let u := y₁.extend (left s) (pair x₁ x₂)
  have hu : u.comap (right r) = x₂ := Data.ext (funext fun i => by
    rw [Data.comap_regs, Data.extend_regs_of_forall_ne y₁ _ _ fun j => Fin.castAdd_ne_natAdd j i]
    simp only [pair, Fin.addCases_right]) hm.symm
  have hz : y₂.extend (right r) u = ⟨Fin.addCases y₁.regs y₂.regs, y₂.mem⟩ := by
    refine Data.ext (funext <| Fin.addCases (fun i => ?_) (fun i => ?_)) rfl
    · rw [Data.extend_regs_of_forall_ne y₂ u _ fun j => (Fin.castAdd_ne_natAdd i j).symm,
        Data.extend_regs_of_eq (Fin.castAdd_injective r s) y₁ _ i _ rfl]
      simp only [Fin.addCases_left]
    · rw [Data.extend_regs_of_eq (Fin.natAdd_injective s r) y₂ u i _ rfl]
      simp only [Fin.addCases_right]
  rw [← hz]
  exact (((comap_pair_left x₁ x₂).symm ▸ h₁).rename (Fin.castAdd_injective r s)).seq
    ((hu.symm ▸ h₂).rename (Fin.natAdd_injective s r))

/-- Copying caller registers into the right bank of a pair keeps the caller bank and memory. The
right bank becomes `z` when `z` holds the copies and agrees with the template `t` elsewhere. -/
theorem copy_exec {m s r k : ℕ} {src : Fin k → Fin s} {dst : Fin k → Fin r} (idle : Fin r)
    (hd : dst.Injective) {x : Data s} {t z : Data r} (hm : z.mem = x.mem)
    (hz : ∀ i, z.regs (dst i) = x.regs (src i))
    (ht : ∀ j, (∀ i, dst i ≠ j) → z.regs j = t.regs j) :
    ∃ y, ExecWithin m (copyBank (B := .exact) (Fin.castAdd r ∘ src) (Fin.natAdd s ∘ dst)
        (Fin.natAdd s idle)) (pair x t) y (k + 1) ∧
      y.mem = x.mem ∧ y.comap (Fin.castAdd r) = x ∧ y.comap (Fin.natAdd s) = z := by
  have inj : (right s : Fin r → Fin (s + r)).Injective := Fin.natAdd_injective r s
  obtain ⟨y, hy, hym, hRead, hFrame⟩ := copyBank_exec (B := .exact) _ _ (Fin.natAdd s idle)
    (inj.comp hd) (fun i j => Fin.castAdd_ne_natAdd (src i) (dst j)) m (pair x t)
  refine ⟨y, hy, hym, Data.ext (funext fun j => ?_) hym,
    Data.ext (funext fun j => ?_) (hym.trans hm.symm)⟩
  · rw [Data.comap_regs, hFrame _ fun i => (Fin.castAdd_ne_natAdd j (dst i)).symm]
    simp only [pair, Fin.addCases_left]
  · by_cases h : ∃ i, dst i = j
    · obtain ⟨i, rfl⟩ := h
      rw [Data.comap_regs, hz]
      exact (hRead i).trans (by simp only [pair, Fin.addCases_left])
    · rw [Data.comap_regs, hFrame _ fun i he => h ⟨i, inj he⟩, ht j fun i he => h ⟨i, he⟩]
      simp only [pair, Fin.addCases_right]

private def mulVerdict {r s : ℕ} (a : Fin r) (b : Fin s) : Code .exact (r + s) :=
  .op (.exactBin .mul (right r b) (left s a) (right r b))

/-- Run read-only verifier banks and conjoin their Boolean verdicts. -/
def both {r s : ℕ} (p : Code .exact r) (q : Code .exact s) (a : Fin r) (b : Fin s) :
    Code .exact (r + s) :=
  .seq (p.rename (left s)) (.seq (q.rename (right r)) (mulVerdict a b))

/-- Exact composition of two read-only verifiers, with one additional instruction. -/
theorem both_exec {w r s T U : ℕ} {p : Code .exact r} {q : Code .exact s}
    {x₁ y₁ : Data r} {x₂ y₂ : Data s} (a : Fin r) (b : Fin s) (hone : Fits w 1)
    (h₁ : ExecWithin w p x₁ y₁ T) (h₂ : ExecWithin w q x₂ y₂ U)
    (hm : x₂.mem = x₁.mem) (hm₁ : y₁.mem = x₁.mem) (hm₂ : y₂.mem = x₂.mem)
    (hbit₁ : y₁.regs a ≤ 1) (hbit₂ : y₂.regs b ≤ 1) :
    ∃ y, ExecWithin w (both p q a b) (pair x₁ x₂) y (T + U + 1) ∧
      y.mem = x₁.mem ∧ y.regs (Fin.natAdd r b) ≤ 1 ∧
      (y.regs (Fin.natAdd r b) = 1 ↔ y₁.regs a = 1 ∧ y₂.regs b = 1) := by
  let z : Data (r + s) := ⟨Fin.addCases y₁.regs y₂.regs, y₂.mem⟩
  have hz₁ : z.regs (left s a) = y₁.regs a := by simp only [z, Fin.addCases_left]
  have hz₂ : z.regs (right r b) = y₂.regs b := by simp only [z, Fin.addCases_right]
  have prodBit : y₁.regs a * y₂.regs b ≤ 1 := Nat.mul_le_mul hbit₁ hbit₂
  let y := z.set (right r b) (y₁.regs a * y₂.regs b)
  have rc : ExecWithin w (mulVerdict a b) z y 1 := by
    apply WP.execWithin
    have h := hone.of_le prodBit
    wram_exec [mulVerdict, hz₁, hz₂, h]
    rfl
  refine ⟨y, ExecWithin.seq_assoc.mp ((seq_exec h₁ h₂ (hm.trans hm₁.symm)).seq rc), hm₂.trans hm,
    ?_, ?_⟩
  · simpa only [y, Data.set_regs, Function.update_self] using prodBit
  · simp only [y, Data.set_regs, Function.update_self, mul_eq_one]

/-- A fixed program on 82 registers checks all native launch conditions proved here. -/
def code : Code .exact 82 :=
  both BucketCopies.launchCode
    (both BucketEvents.code BucketLiterals.Scan.code
      BucketEvents.verdict BucketLiterals.Scan.verdict)
    BucketCopies.launchVerdict (right 22 BucketLiterals.Scan.verdict)

/-- The native launch verdict. -/
def verdict : Fin 82 := right 35 (right 22 BucketLiterals.Scan.verdict)

/-- All subpasses share the same immutable packed job memory. -/
def initial (P : RelayScan.Layout) (length copies last : ℕ) (E : BucketEvents.Layout)
    (G : BucketLiterals.Scan.Geometry) (L : BucketLiterals.Layout) (mem : ℕ → ℕ) : Data 82 :=
  pair (BucketCopies.launchInput P length copies last mem)
    (pair (BucketEvents.initial E mem) (BucketLiterals.Scan.initial G L mem))

/-- The launch register initialization leaves the physical memory unchanged. -/
@[simp] theorem initial_mem (P : RelayScan.Layout) (length copies last : ℕ)
    (E : BucketEvents.Layout) (G : BucketLiterals.Scan.Geometry) (L : BucketLiterals.Layout)
    (mem : ℕ → ℕ) : (initial P length copies last E G L mem).mem = mem := by
  rw [initial]
  rfl

/-- The native launch prefix accepts exactly when the physical port padding, carry
copies and complete layer-zero source word are correct. The dense literal data and
all four port buffers survive for the scheduled, memory and terminal checks. -/
theorem exec {h low t r k w m base : ℕ} (v : Position h) (hv : v.1.val = 0)
    (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w))) (cover : advice.length + t ≤ 2 ^ (h + low))
    (dense : ∀ j : Fin advice.length, (advice[j]).1.val = j.val)
    (start : PublicWiring.Row r k) (fixedAt tape : ℕ) (mem : ℕ → ℕ)
    (out inc : Bool → Clock.Port h low r k w → Bool) :
    let pre := (Clock.literals h low t advice).length
    let cap := Clock.length_literals advice cover
    let width := Clock.tickWidth r k w + Clock.memoryWidth h low w
    let P := RelayScan.physical v.1 low width base
    let E := BucketEvents.physical v.1 v.2 low r k w base
    let G := BucketLiterals.Scan.physical v low r k w base pre
    let pad := 2 ^ (h + low) - (advice.length + t)
    let first := LiteralSlices.cut pad advice.length E.time
    let plen := (r + 2) * k + (w + 1)
    let L : BucketLiterals.Layout := ⟨fixedAt, plen, pad, plen + 1 + (w + 1), w, pad + first, tape⟩
    let slice := Clock.bucketAdvice h low t advice v.2
    let issued := Clock.issuedLiteral E.time pad first slice
    let mask := Neighbors.mask (Clock.physicalSchedule h low r k w)
    let selected := Butterfly.selected mask v.1 out
    let src := FreeInput.input selected
    let copies := P.outBase true + SlotDirection.cells h low * width
    let last := P.outBase false + (SlotDirection.cells h low - 1) * width
    Fits m (base + 4 * P.slots + 2 * (h + low)) →
      Fits m (2 ^ (h + low)) → BucketLiterals.Scan.Ready G L m →
      (∀ b s, mem (P.outBase b + SlotDirection.ordinal s) = (out b s).toNat) →
      (∀ b s, mem (P.incBase b + SlotDirection.ordinal s) = (inc b s).toNat) →
      (∀ j : Fin plen, mem (fixedAt + j.val) = (BucketLiterals.fixedWord w start j).toNat) →
      (∀ i : Fin slice.length, ∀ j : Fin w, mem (tape + i.val * w + j.val) =
        (BitString.highBits w (slice[i]).2.val j).toNat) →
      ∃ y, ExecWithin m code (initial P (h * width) copies last E G L mem) y
          (55 * P.slots + 11 * (h * width) + 23 * (E.rows * E.suffix) +
            31 * (G.rows * G.chron) + 13) ∧
        y.mem = mem ∧ y.regs verdict ≤ 1 ∧
        (y.regs verdict = 1 ↔ Butterfly.checks mask (fun _ _ => true) v out inc ∧
          (∀ (j : Fin h) (b : Fin width),
            selected (.inr (j, b)) =
              selected (.inl (Fin.last ((h + low) * (h + low)), Neighbors.last low, b))) ∧
          Clock.localRows pre cap start v.2 issued
            (Clock.recoverTicks pre cap.le v.2 src) = src) := by
  intro pre cap width P E G pad first plen L slice issued mask selected src copies last
    room timeFit literalReady ho hi fixed image
  let key := Memory.sortKey (h + low) (w + 1) w
  have hPos : 0 < h + low := by have := v.1.isLt; omega
  have hWidth : 0 < width := by
    change 0 < ((r + 2) * k + (w + 1) + (w + 1 + w + 1 + 3)) + Clock.memoryWidth h low w
    omega
  have hOne : Fits m 1 := room.of_le (by omega)
  have evtReady : BucketEvents.Ready E m := BucketEvents.physical_ready v timeFit
    (room.of_le (by change base + 2 * P.slots ≤ _; omega))
  obtain ⟨a, ha, hma, hba, hva⟩ := BucketCopies.launch_exec (base := base)
    (side := Clock.tickWidth r k w) key v hv mem hWidth out inc room ho hi
  obtain ⟨b, hb, hmb, hbb, hvb⟩ :=
    BucketEvents.physical_exec (base := base) v hv mem out evtReady ho
  obtain ⟨c, hc, hmc, hbc, hvc⟩ := BucketLiterals.Scan.physical_exec (base := base) (t := t)
    v hv advice dense start fixedAt tape mem out literalReady ho fixed image
  obtain ⟨d, hd, hmd, hbd, hvd⟩ := both_exec BucketEvents.verdict BucketLiterals.Scan.verdict
    hOne hb hc rfl hmb hmc hbb hbc
  obtain ⟨e, he, hme, hbe, hve⟩ := both_exec BucketCopies.launchVerdict
    (right 22 BucketLiterals.Scan.verdict) hOne ha hd rfl hma hmd hba hbd
  have run : ExecWithin m code (initial P (h * width) copies last E G L mem) e
      ((55 * P.slots + 11 * (h * width) + 7) +
        ((23 * (E.rows * E.suffix) + 2) + (31 * (G.rows * G.chron) + 2) + 1) + 1) := he
  refine ⟨e, run.mono (by omega), hme, hbe, ?_⟩
  have hBoth := hvd.trans (and_congr hvb hvc)
  have hLaunch := BucketEvents.launch_iff pre cap start v.2 issued src
  have hChron := BucketEvents.chronological_iff pre cap start v.2 issued src
  have hSource := hLaunch.trans (and_congr hChron Iff.rfl)
  exact hve.trans ((and_congr hva (hBoth.trans (and_comm.trans hSource.symm))).trans and_assoc)

end Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.BucketLaunch
