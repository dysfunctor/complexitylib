/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.ButterflyBucketLaunch
import CslibFrontier.Computability.WordRAM.ExactNotation
import CslibFrontier.Computability.WordRAM.RegisterFrame
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-!
# Native lexicographic comparison of physical Batcher keys

A fixed reverse scan compares two address/time keys on word-addressed bit
buffers. A more significant differing bit replaces the partial verdict, so
the comparison uses linear time and constant scratch regardless of key size.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 14][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.BucketCompare

open Layers

private abbrev lhs : Fin 8 := 0
private abbrev rhs : Fin 8 := 1
private abbrev remaining : Fin 8 := 2
private abbrev one : Fin 8 := 3
private abbrev zero : Fin 8 := 4
/-- One exactly when the left key is lexicographically smaller. -/
abbrev verdict : Fin 8 := 5
private abbrev lword : Fin 8 := 6
private abbrev rword : Fin 8 := 7

private def loadCode : Code .exact 8 :=
  ram_exact[remaining ← remaining - one; lword ← lhs + remaining; rword ← rhs + remaining;
    lword ← *lword; rword ← *rword]

private def compareCode : Code .exact 8 :=
  .branch (.eq lword rword) (.op (.copy verdict verdict))
    (.branch (.lt lword rword) (.op (.copy verdict one)) (.op (.copy verdict zero)))

private def body : Code .exact 8 := .seq loadCode compareCode

/-- The exact same code handles keys of all lengths, including zero. -/
def code : Code .exact 8 := .loop (.lt zero remaining) body

/-- The empty suffix has no strict lexicographic ordering. -/
@[expose] def initial (left right length : ℕ) (mem : ℕ → ℕ) : Data 8 :=
  ⟨![left, right, length, 1, 0, 0, 0, 0], mem⟩

private def LessFrom (mem : ℕ → ℕ) (left right first length : ℕ) : Prop :=
  ∃ j, first ≤ j ∧ j < length ∧
    (∀ i, first ≤ i → i < j → mem (left + i) = mem (right + i)) ∧
    mem (left + j) < mem (right + j)

private theorem less_step (mem : ℕ → ℕ) (left right i length : ℕ) (hi : i < length) :
    LessFrom mem left right i length ↔
      mem (left + i) < mem (right + i) ∨
        mem (left + i) = mem (right + i) ∧ LessFrom mem left right (i + 1) length := by
  constructor
  · rintro ⟨j, hij, hj, same, lt⟩
    rcases Nat.eq_or_lt_of_le hij with rfl | hij'
    · exact Or.inl lt
    · exact Or.inr ⟨same i le_rfl hij', j, hij', hj,
        fun k hk hkj => same k (by omega) hkj, lt⟩
  · rintro (lt | ⟨eq, j, hij, hj, same, lt⟩)
    · exact ⟨i, le_rfl, hi, fun j h₁ h₂ => (Nat.not_lt_of_ge h₁ h₂).elim, lt⟩
    · refine ⟨j, by omega, hj, fun k hik hkj => ?_, lt⟩
      rcases Nat.eq_or_lt_of_le hik with rfl | hik'
      · exact eq
      · exact same k hik' hkj

private theorem step {w left right i : ℕ} (x : Data 8)
    (a : x.regs lhs = left) (b : x.regs rhs = right)
    (n : x.regs remaining = i + 1) (hone : x.regs one = 1) (hzero : x.regs zero = 0)
    (hi : Fits w i) (ha : Fits w (left + i)) (hb : Fits w (right + i)) :
    ∃ y, ExecWithin w body x y 12 ∧ y.mem = x.mem ∧ y.regs remaining = i ∧
      y.regs verdict =
        if x.mem (left + i) = x.mem (right + i) then x.regs verdict
        else (decide (x.mem (left + i) < x.mem (right + i))).toNat := by
  apply WP.exists_execWithin
  have hsub : 1 ≤ i + 1 := Nat.le_add_left ..
  by_cases he : x.mem (left + i) = x.mem (right + i)
  · wram_exec [body, loadCode, compareCode, a, b, n, hone, hzero, hi, ha, hb, he, hsub]
    wram_simp [he]
  · by_cases ht : x.mem (left + i) < x.mem (right + i)
    all_goals
      wram_exec [body, loadCode, compareCode, a, b, n, hone, hzero, hi, ha, hb, he, ht, hsub]
      wram_simp [he, ht]
      decide

private theorem mem_exec {w left right length : ℕ} (mem : ℕ → ℕ)
    (ha : Fits w (left + length)) (hb : Fits w (right + length)) :
    ∃ y, ExecWithin w code (initial left right length mem) y (14 * length + 2) ∧
      y.mem = mem ∧ y.regs verdict ≤ 1 ∧
      (y.regs verdict = 1 ↔ LessFrom mem left right 0 length) := by
  let x := initial left right length mem
  let I (z : Data 8) := z.regs lhs = left ∧ z.regs rhs = right ∧ z.regs remaining ≤ length ∧
    z.regs one = 1 ∧ z.regs zero = 0 ∧ z.mem = mem ∧ z.regs verdict ≤ 1 ∧
      (z.regs verdict = 1 ↔ LessFrom mem left right (z.regs remaining) length)
  obtain ⟨y, run, ⟨_, _, _, _, hz, hm, hy, hv⟩, stop⟩ := ExecWithin.loop_invariant
    (cond := .lt zero remaining) (body := body) (T := 12) I (fun z => z.regs remaining)
    (by
      intro z h enter
      obtain ⟨za, zb, zn, zo, zz, zm, zv, zLess⟩ := h
      have hz : 0 < z.regs remaining := by simpa only [Cond.holds_lt, zz] using enter
      let i := z.regs remaining - 1
      have hs : z.regs remaining = i + 1 := by omega
      have hi : i < length := by omega
      obtain ⟨u, hu, um, ur, uv⟩ := step z za zb hs zo zz (ha.of_le (by omega))
        (ha.of_le (by omega)) (hb.of_le (by omega))
      have ua : u.regs lhs = left := (hu.regs_eq (by decide)).trans za
      have ub : u.regs rhs = right := (hu.regs_eq (by decide)).trans zb
      have uo : u.regs one = 1 := (hu.regs_eq (by decide)).trans zo
      have uz : u.regs zero = 0 := (hu.regs_eq (by decide)).trans zz
      rw [zm] at uv
      refine ⟨u, hu, ⟨ua, ub, ur ▸ hi.le, uo, uz, um.trans zm, ?_, ?_⟩, by omega⟩
      · rw [uv]
        split
        · exact zv
        · exact Bool.toNat_le _
      · rw [ur, less_step _ _ _ _ _ hi, ← hs, ← zLess, uv]
        by_cases he : mem (left + i) = mem (right + i)
        · rw [ite_eq_left he]
          simp only [he, lt_self_iff_false, false_or, true_and]
        · simp only [he, ↓reduceIte, false_and, or_false, Bool.toNat_eq_one, decide_eq_true_eq])
    (x := x)
    ⟨rfl, rfl, le_rfl, rfl, rfl, rfl, by change 0 ≤ 1; decide, by
      change 0 = 1 ↔ LessFrom mem left right length length
      simp only [LessFrom, Nat.zero_ne_one, false_iff]
      rintro ⟨i, h₁, h₂, _⟩
      omega⟩
  have he : y.regs remaining = 0 := by
    simp only [Cond.holds_lt, hz] at stop
    omega
  rw [he] at hv
  refine ⟨y, ?_, hm, hy, hv⟩
  change ExecWithin w _ _ y (length * 14 + 2) at run
  simpa only [code, Nat.mul_comm length] using run

/-- Read-only comparison of two physically addressed bit strings. The exact Lean
order is the address/time order used by the Batcher update. -/
theorem exec {w left right length : ℕ} (mem : ℕ → ℕ) (u v : BitString length)
    (ha : Fits w (left + length)) (hb : Fits w (right + length))
    (hu : ∀ i : Fin length, mem (left + i.val) = (u i).toNat)
    (hv : ∀ i : Fin length, mem (right + i.val) = (v i).toNat) :
    ∃ y, ExecWithin w code (initial left right length mem) y (14 * length + 2) ∧
      y.mem = mem ∧ y.regs verdict ≤ 1 ∧ (y.regs verdict = 1 ↔ toLex u < toLex v) := by
  obtain ⟨y, run, frame, bit, h⟩ := mem_exec mem ha hb
  refine ⟨y, run, frame, bit, h.trans ?_⟩
  have eq (a b : Bool) : a.toNat = b.toNat ↔ a = b := by cases a <;> cases b <;> decide
  have lt (a b : Bool) : a.toNat < b.toNat ↔ a < b := by cases a <;> cases b <;> decide
  change LessFrom mem left right 0 length ↔ Pi.Lex (· < ·) (· < ·) u v
  constructor
  · rintro ⟨i, _, hi, same, smaller⟩
    let j : Fin length := ⟨i, hi⟩
    refine ⟨j, fun k hk => (eq _ _).mp ?_, (lt _ _).mp ?_⟩
    · rw [← hu k, ← hv k]
      exact same k.val (Nat.zero_le _) hk
    · rw [← hu j, ← hv j]
      exact smaller
  · rintro ⟨j, same, smaller⟩
    refine ⟨j.val, Nat.zero_le _, j.isLt, fun i _ hi => ?_, ?_⟩
    · let k : Fin length := ⟨i, hi.trans j.isLt⟩
      rw [hu k, hv k]
      exact (eq _ _).mpr (same k hi)
    · rw [hu j, hv j]
      exact (lt _ _).mpr smaller

/-- First address of an ordinary word in its selected physical port. -/
@[expose] def wordBase {h low width : ℕ}
    (p : Schedule h low width ((h + low) * (h + low))) (cursor : Fin h)
    (base : Bool → ℕ) (layer : Fin ((h + low) * (h + low) + 1)) (o : Offset low) : ℕ :=
  base ((p.mask layer).val.testBit cursor.val) + (layer.val * 2 ^ low + o.val) * width

/-- Every bit of the selected ordinary row is at its contiguous physical address. -/
theorem wordBase_read {h low width : ℕ}
    (p : Schedule h low width ((h + low) * (h + low))) (c : Fin h)
    (base : Bool → ℕ) (layer : Fin ((h + low) * (h + low) + 1)) (o : Offset low)
    (mem : ℕ → ℕ) (port : Bool → Neighbors.Slot h low width
      ((h + low) * (h + low)) → Bool)
    (image : ∀ b s, mem (base b + SlotDirection.ordinal s) = (port b s).toNat)
    (b : Fin width) :
    mem (wordBase p c base layer o + b.val) =
      (Butterfly.selected (Neighbors.mask p) c port (.inl (layer, o, b))).toNat := by
  simpa only [wordBase, Butterfly.selected, Neighbors.mask, SlotDirection.ordinal, Nat.add_assoc]
    using image ((p.mask layer).val.testBit c.val) (.inl (layer, o, b))

private theorem wordBase_le {h low width : ℕ}
    (p : Schedule h low width ((h + low) * (h + low))) (c : Fin h)
    (base : Bool → ℕ) (layer : Fin ((h + low) * (h + low) + 1)) (o : Offset low)
    (endWrite : ℕ) (room : ∀ b, base b + (SlotDirection.cells h low + h) * width ≤ endWrite) :
    wordBase p c base layer o + width ≤ endWrite := by
  have ho := o.isLt
  have hl := layer.isLt
  have hRow : layer.val * 2 ^ low + o.val < SlotDirection.cells h low := calc
    _ < layer.val * 2 ^ low + 2 ^ low := Nat.add_lt_add_left ho _
    _ = (layer.val + 1) * 2 ^ low := (Nat.succ_mul ..).symm
    _ ≤ _ := Nat.mul_le_mul_right _ hl
  have hMul : (layer.val * 2 ^ low + o.val + 1) * width ≤
      (SlotDirection.cells h low + h) * width := Nat.mul_le_mul_right _ (by omega)
  unfold wordBase
  rw [Nat.add_assoc, ← Nat.succ_mul]
  exact (Nat.add_le_add_left hMul _).trans (room _)

/-- The true chronological suffix of the two physical comparator inputs. -/
structure InputKeys (h low w : ℕ) where
  /-- Outgoing word on the current layer. -/
  own : BitString (Clock.memoryWidth h low w)
  /-- Incoming partner word on that same layer. -/
  other : BitString (Clock.memoryWidth h low w)

/-- The current and partner row bits use the exact physical Batcher neighbor offset. -/
noncomputable def inputKeys {h low r k w : ℕ} (v : Position h)
    (layer : Fin ((h + low) * (h + low))) (o : Offset low)
    (out inc : Bool → Clock.Port h low r k w → Bool) : InputKeys h low w :=
  let p := Clock.physicalSchedule h low r k w
  let outBits := Butterfly.selected (Neighbors.mask p) v.1 out
  let inBits := Butterfly.selected (Neighbors.mask p) ((finRotate _).symm v.1) inc
  ⟨fun b => outBits (.inl (layer.castSucc, o, Fin.natAdd (Clock.tickWidth r k w) b)),
    fun b => inBits (.inl (layer.castSucc, p.offset layer o, Fin.natAdd (Clock.tickWidth r k w) b))⟩

/-- Compare the upper and lower address/time keys directly on the occupied physical
ports of the two Batcher inputs. This is exactly the inversion read by `compareAt`. -/
theorem physical_exec {h low r k w m base : ℕ} (v : Position h)
    (layer : Fin ((h + low) * (h + low))) (o : Offset low) (mem : ℕ → ℕ)
    (out inc : Bool → Clock.Port h low r k w → Bool) :
    let p := Clock.physicalSchedule h low r k w
    let width := Clock.tickWidth r k w + Clock.memoryWidth h low w
    let P := RelayScan.physical v.1 low width base
    let own := wordBase p v.1 P.outBase layer.castSucc o + Clock.tickWidth r k w
    let other := wordBase p ((finRotate _).symm v.1) P.incBase layer.castSucc (p.offset layer o) +
      Clock.tickWidth r k w
    let keyWidth := w + 1 + (h + low)
    let d := h + low
    let high := (Batcher.row v.2 o).val.testBit (layer.val / d - layer.val % d)
    let words := inputKeys v layer o out inc
    let upper := if high then words.own else words.other
    let lower := if high then words.other else words.own
    Fits m (base + 4 * P.slots) →
      (∀ b s, mem (P.outBase b + SlotDirection.ordinal s) = (out b s).toNat) →
      (∀ b s, mem (P.incBase b + SlotDirection.ordinal s) = (inc b s).toNat) →
      ∃ y, ExecWithin m code
          (initial (if high then own else other) (if high then other else own) keyWidth mem) y
          (14 * keyWidth + 2) ∧
        y.mem = mem ∧ y.regs verdict ≤ 1 ∧
        (y.regs verdict = 1 ↔ Memory.sortKey d (w + 1) w upper <
          Memory.sortKey d (w + 1) w lower) := by
  intro p width P own other keyWidth d high words upper lower room ho hi
  let n := P.slots
  let upperBase := if high then own else other
  let lowerBase := if high then other else own
  have hOwn : Fits m (own + keyWidth) := room.of_le (by
    change wordBase p v.1 P.outBase layer.castSucc o + Clock.tickWidth r k w + keyWidth ≤ _
    calc
      _ ≤ wordBase p v.1 P.outBase layer.castSucc o + width := by
        have h : keyWidth ≤ Clock.memoryWidth h low w := Nat.le_add_right ..
        dsimp only [width]
        omega
      _ ≤ _ := wordBase_le p v.1 P.outBase layer.castSucc o _ (fun b => by
        change base + b.toNat * n + n ≤ base + 4 * n
        cases b <;> simp only [Bool.toNat_false, Bool.toNat_true, Nat.zero_mul,
          Nat.one_mul, Nat.add_zero] <;> omega))
  have hOther : Fits m (other + keyWidth) := room.of_le (by
    change wordBase p ((finRotate _).symm v.1) P.incBase layer.castSucc (p.offset layer o) +
      Clock.tickWidth r k w + keyWidth ≤ _
    calc
      _ ≤ wordBase p ((finRotate _).symm v.1) P.incBase layer.castSucc (p.offset layer o) +
          width := by
        have h : keyWidth ≤ Clock.memoryWidth h low w := Nat.le_add_right ..
        dsimp only [width]
        omega
      _ ≤ _ := wordBase_le p ((finRotate _).symm v.1) P.incBase layer.castSucc (p.offset layer o) _
        (fun b => by
          change base + (2 + b.toNat) * n + n ≤ base + 4 * n
          cases b <;> simp only [Bool.toNat_false, Bool.toNat_true, Nat.add_zero] <;> omega))
  let ownKey := words.own ∘ Fin.castAdd (Memory.fields (w + 1) w)
  let otherKey := words.other ∘ Fin.castAdd (Memory.fields (w + 1) w)
  have ownRead (b : Fin keyWidth) : mem (own + b.val) = (ownKey b).toNat := by
    rw [show own + b.val =
      wordBase p v.1 P.outBase layer.castSucc o + (Clock.tickWidth r k w + b.val)
      by exact Nat.add_assoc ..]
    exact wordBase_read p v.1 P.outBase layer.castSucc o mem out ho
      (Fin.natAdd (Clock.tickWidth r k w) (Fin.castAdd (Memory.fields (w + 1) w) b))
  have otherRead (b : Fin keyWidth) : mem (other + b.val) = (otherKey b).toNat := by
    rw [show other + b.val =
      wordBase p ((finRotate _).symm v.1) P.incBase layer.castSucc (p.offset layer o) +
        (Clock.tickWidth r k w + b.val) by exact Nat.add_assoc ..]
    exact wordBase_read p ((finRotate _).symm v.1) P.incBase layer.castSucc (p.offset layer o) mem
      inc hi (Fin.natAdd (Clock.tickWidth r k w) (Fin.castAdd (Memory.fields (w + 1) w) b))
  have run : ∃ y, ExecWithin m code (initial upperBase lowerBase keyWidth mem) y
        (14 * keyWidth + 2) ∧ y.mem = mem ∧ y.regs verdict ≤ 1 ∧
      (y.regs verdict = 1 ↔ Memory.sortKey d (w + 1) w upper <
        Memory.sortKey d (w + 1) w lower) := by
    cases h : high
    · simpa only [upperBase, lowerBase, upper, lower, h, Bool.false_eq_true, ↓reduceIte,
        Memory.sortKey, ownKey, otherKey, d] using exec mem otherKey ownKey hOther hOwn
          otherRead ownRead
    · simpa only [upperBase, lowerBase, upper, lower, h, ↓reduceIte, Memory.sortKey,
        ownKey, otherKey, d] using exec mem ownKey otherKey hOwn hOther ownRead otherRead
  exact run

namespace Update

open BitonicSort

private abbrev bank : Fin 8 → Fin 13 := Fin.castAdd 5
private abbrev active : Fin 13 := 8
private abbrev ascent : Fin 13 := 9
private abbrev ownReg : Fin 13 := 10
private abbrev peer : Fin 13 := 11
/-- Physical source address of the complete sorted suffix. -/
abbrev source : Fin 13 := 12

private def chooseCode : Code .exact 13 :=
  .branch (.eq active (bank zero)) (.op (.copy source ownReg))
    (.branch (.eq ascent (bank verdict)) (.op (.copy source peer)) (.op (.copy source ownReg)))

/-- A fixed comparator chooses the suffix address after comparing the two physical keys. -/
def code : Code .exact 13 := .seq (BucketCompare.code.rename bank) chooseCode

/-- The preinitialized local row addresses and direction for one scheduled comparison. -/
@[expose] def initial (left right keyWidth own other : ℕ) (run up : Bool) (mem : ℕ → ℕ) : Data 13 :=
  ⟨fun j => Fin.addCases (m := 8) (n := 5)
    (BucketCompare.initial left right keyWidth mem).regs ![run.toNat, up.toNat, own, other, 0] j,
    mem⟩

private theorem verdict_eq {p : Prop} [Decidable p] {n : ℕ} (bit : n ≤ 1)
    (correct : n = 1 ↔ p) : n = (decide p).toNat := by
  by_cases h : p
  · simpa only [h, decide_true, Bool.toNat_true] using correct.mpr h
  · have hn := mt correct.mp h
    rw [decide_eq_false h]
    change n = 0
    omega

private theorem exec_from {m left right keyWidth own other : ℕ} (mem : ℕ → ℕ)
    (run up inv : Bool) (a : Data 8)
    (ha : ExecWithin m BucketCompare.code (BucketCompare.initial left right keyWidth mem) a
      (14 * keyWidth + 2))
    (ham : a.mem = mem) (haVerdict : a.regs verdict = inv.toNat) :
    ∃ y, ExecWithin m code (initial left right keyWidth own other run up mem) y
        (14 * keyWidth + 8) ∧ y.mem = mem ∧
      y.regs source = if run && (up == inv) then other else own := by
  let x := initial left right keyWidth own other run up mem
  have hData : x.comap bank = BucketCompare.initial left right keyWidth mem := by
    apply Data.ext
    · funext j
      simp only [x, initial, Data.comap_regs, Fin.addCases_left]
    · rfl
  have hInj : bank.Injective := Fin.castAdd_injective _ _
  let z := a.extend bank x
  have ra : ExecWithin m (BucketCompare.code.rename bank) x z (14 * keyWidth + 2) :=
    (hData.symm ▸ ha).rename hInj
  have rz (j : Fin 8) : z.regs (bank j) = a.regs j :=
    congrArg (fun d : Data 8 => d.regs j) (Data.comap_extend hInj a x)
  have hZero : z.regs (bank zero) = 0 := (rz zero).trans ((ha.regs_eq (by decide)).trans rfl)
  have hInv : z.regs (bank verdict) = inv.toNat := (rz verdict).trans haVerdict
  have f (j : Fin 13) (hj : 8 ≤ j.val) : z.regs j = x.regs j := by
    apply Data.extend_regs_of_forall_ne
    intro i hi
    have he := congrArg Fin.val hi
    change i.val = j.val at he
    have := i.isLt
    omega
  have hRun : z.regs active = run.toNat := f _ (by decide)
  have hUp : z.regs ascent = up.toNat := f _ (by decide)
  have hOwn : z.regs ownReg = own := f _ (by decide)
  have hPeer : z.regs peer = other := f _ (by decide)
  have hSelect : ∃ y, ExecWithin m chooseCode z y 6 ∧ y.mem = mem ∧
      y.regs source = if run && (up == inv) then other else own := by
    apply WP.exists_execWithin
    cases run <;> cases up <;> cases h : inv <;>
      wram_exec [chooseCode, hRun, hUp, hOwn, hPeer, hZero, hInv, h] <;>
      wram_simp [h]
    all_goals exact ⟨ham, rfl⟩
  obtain ⟨y, hy, hym, hv⟩ := hSelect
  exact ⟨y, (ra.seq hy).mono (by omega), hym, hv⟩

open Classical in
/-- Executing the comparator chooses its actual source, including equal keys and idle stages. -/
theorem exec {m left right keyWidth own other : ℕ} (mem : ℕ → ℕ) (run up : Bool)
    (upper lower : BitString keyWidth)
    (hleft : Fits m (left + keyWidth)) (hright : Fits m (right + keyWidth))
    (hu : ∀ j : Fin keyWidth, mem (left + j.val) = (upper j).toNat)
    (hl : ∀ j : Fin keyWidth, mem (right + j.val) = (lower j).toNat) :
    ∃ y, ExecWithin m code (initial left right keyWidth own other run up mem) y
        (14 * keyWidth + 8) ∧ y.mem = mem ∧
      y.regs source = if run && (up == decide (toLex upper < toLex lower)) then other else own := by
  obtain ⟨a, ha, ham, hbit, hval⟩ := BucketCompare.exec mem upper lower hleft hright hu hl
  exact exec_from mem run up _ a ha ham (verdict_eq hbit hval)

/-- The paper's comparison routine selects the same word as its single addressed
source computation. Idle layers keep the current suffix. -/
theorem choose_eq {α κ : Type*} [LinearOrder κ] (key : α → κ)
    (depth stage row : ℕ) (own other : α) :
    let s := stage / depth
    let sub := stage % depth
    let high := row.testBit (s - sub)
    let upper := if high then own else other
    let lower := if high then other else own
    let up := dirFn depth true (s + 1) (BitonicSort.low (s - sub) row)
    let run := decide (sub ≤ s ∧ s < depth)
    (if run && (up == decide (key upper < key lower)) then other else own) =
      if sub ≤ s ∧ s < depth then Batcher.compareAt key depth s sub row own other else own := by
  intro s sub high upper lower up run
  by_cases h : sub ≤ s ∧ s < depth
  · have hr : run = true := decide_eq_true h
    rw [ite_eq_left h, hr, Bool.true_and]
    change _ = if (if up then decide (key upper < key lower)
      else !decide (key upper < key lower)) then other else own
    cases up <;> cases decide (key upper < key lower) <;> rfl
  · have hr : run = false := decide_eq_false h
    rw [ite_eq_right h, hr]
    rfl

open Classical in
/-- The selected physical address reads exactly the suffix of a scheduled Batcher
update. It handles a strict comparison, equal keys and an idle layer uniformly. -/
theorem physical_exec {h low r k w m base : ℕ} (v : Position h)
    (layer : Fin ((h + low) * (h + low))) (o : Offset low) (mem : ℕ → ℕ)
    (out inc : Bool → Clock.Port h low r k w → Bool) :
    let p := Clock.physicalSchedule h low r k w
    let width := Clock.tickWidth r k w + Clock.memoryWidth h low w
    let P := RelayScan.physical v.1 low width base
    let c := Clock.tickWidth r k w
    let own := wordBase p v.1 P.outBase layer.castSucc o + c
    let other := wordBase p ((finRotate _).symm v.1) P.incBase layer.castSucc (p.offset layer o) + c
    let keyWidth := w + 1 + (h + low)
    let d := h + low
    let s := layer.val / d
    let sub := layer.val % d
    let time := (Batcher.row v.2 o).val
    let high := time.testBit (s - sub)
    let run := decide (sub ≤ s ∧ s < d)
    let up := dirFn d true (s + 1) (BitonicSort.low (s - sub) time)
    let outBits := Butterfly.selected (Neighbors.mask p) v.1 out
    let inBits := Butterfly.selected (Neighbors.mask p) ((finRotate _).symm v.1) inc
    let ownWord := fun b => outBits (.inl (layer.castSucc, o, b))
    let otherWord := fun b => inBits (.inl (layer.castSucc, p.offset layer o, b))
    Fits m (base + 4 * P.slots) →
      (∀ b s, mem (P.outBase b + SlotDirection.ordinal s) = (out b s).toNat) →
      (∀ b s, mem (P.incBase b + SlotDirection.ordinal s) = (inc b s).toNat) →
      ∃ y, ExecWithin m code
          (initial (if high then own else other) (if high then other else own)
            keyWidth own other run up mem) y (14 * keyWidth + 8) ∧
        y.mem = mem ∧ Fits m (y.regs source + Clock.memoryWidth h low w) ∧
        ∀ b : Fin (Clock.memoryWidth h low w),
          mem (y.regs source + b.val) =
            (p.update layer v.2 o ownWord otherWord (Fin.natAdd c b)).toNat := by
  intro p width P c own other keyWidth d s sub time high run up
    outBits inBits ownWord otherWord room ho hi
  obtain ⟨a, ha, ham, hbit, hval⟩ := BucketCompare.physical_exec (base := base)
    v layer o mem out inc room ho hi
  let words := inputKeys v layer o out inc
  let key := Memory.sortKey d (w + 1) w
  let inv := decide (key (if high then words.own else words.other) <
    key (if high then words.other else words.own))
  have hInv : a.regs BucketCompare.verdict = inv.toNat := verdict_eq hbit hval
  obtain ⟨y, he, hy, hsource⟩ := exec_from mem run up inv a ha ham hInv
  have validOut (b : Bool) : P.outBase b + (SlotDirection.cells h low + h) * width ≤
      base + 4 * P.slots := by
    change base + b.toNat * P.slots + P.slots ≤ base + 4 * P.slots
    cases b <;> simp only [Bool.toNat_false, Bool.toNat_true, Nat.zero_mul,
      Nat.one_mul, Nat.add_zero] <;> omega
  have validIn (b : Bool) : P.incBase b + (SlotDirection.cells h low + h) * width ≤
      base + 4 * P.slots := by
    change base + (2 + b.toNat) * P.slots + P.slots ≤ base + 4 * P.slots
    cases b <;> simp only [Bool.toNat_false, Bool.toNat_true, Nat.add_zero] <;> omega
  have hFit : Fits m (y.regs source + Clock.memoryWidth h low w) := by
    rw [hsource]
    split
    · apply room.of_le
      rw [show other + Clock.memoryWidth h low w =
        wordBase p ((finRotate _).symm v.1) P.incBase layer.castSucc (p.offset layer o) + width
        by exact Nat.add_assoc ..]
      exact wordBase_le _ _ _ _ _ _ validIn
    · apply room.of_le
      rw [show own + Clock.memoryWidth h low w =
        wordBase p v.1 P.outBase layer.castSucc o + width by exact Nat.add_assoc ..]
      exact wordBase_le _ _ _ _ _ _ validOut
  refine ⟨y, he, hy, hFit, fun b => ?_⟩
  have hoRead : mem (own + b.val) = (words.own b).toNat := by
    rw [show own + b.val = wordBase p v.1 P.outBase layer.castSucc o + (c + b.val)
      by exact Nat.add_assoc ..]
    exact wordBase_read p v.1 P.outBase layer.castSucc o mem out ho (Fin.natAdd c b)
  have hiRead : mem (other + b.val) = (words.other b).toNat := by
    rw [show other + b.val =
      wordBase p ((finRotate _).symm v.1) P.incBase layer.castSucc (p.offset layer o) + (c + b.val)
      by exact Nat.add_assoc ..]
    exact wordBase_read p ((finRotate _).symm v.1) P.incBase layer.castSucc (p.offset layer o) mem
      inc hi (Fin.natAdd c b)
  have hUpdate : p.update layer v.2 o ownWord otherWord (Fin.natAdd c b) =
      (if run && (up == inv) then words.other else words.own) b := by
    let sorted := if sub ≤ s ∧ s < d
      then Batcher.compareAt key d s sub time words.own words.other else words.own
    change Fin.append (ownWord ∘ Fin.castAdd (Clock.memoryWidth h low w)) sorted
      (Fin.natAdd c b) = _
    rw [Fin.append_right]
    have hu := choose_eq key d layer.val time words.own words.other
    have trueDecide (P : Prop) [Decidable P] : true = decide P ↔ P :=
      ⟨fun h => of_decide_eq_true h.symm, fun h => (decide_eq_true h).symm⟩
    have falseDecide (P : Prop) [Decidable P] : false = decide P ↔ ¬P :=
      ⟨fun h => of_decide_eq_false h.symm, fun h => (decide_eq_false h).symm⟩
    convert congrFun hu.symm b using 2
    simp only [run, inv, up, high, s, sub, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    cases hd : dirFn d true (layer.val / d + 1)
        (BitonicSort.low (layer.val / d - layer.val % d) time) <;>
      simp only [trueDecide, falseDecide]
    all_goals
      by_cases hk : time.testBit (layer.val / d - layer.val % d) = true <;>
        simp only [hk, Bool.false_eq_true, ↓reduceIte]
    all_goals exact Iff.rfl
  rw [hUpdate, hsource]
  split
  · exact hiRead
  · exact hoRead

end Update

namespace Check

private abbrev comparatorBank : Fin 13 → Fin 23 := Fin.castAdd 10
private abbrev checkBank : Fin 10 → Fin 23 := Fin.natAdd 13

/-- The running verdict after comparing the selected suffix with the emitted word. -/
def verdict : Fin 23 := checkBank BucketCopies.verdict

private def install : Code .exact 23 :=
  .op (.copy (checkBank BucketCopies.finalRow) (comparatorBank Update.source))

/-- One fixed program for a full suffix comparison at one physical stage and offset. -/
def code : Code .exact 23 :=
  .seq (Update.code.rename comparatorBank) (.seq install (BucketCopies.code.rename checkBank))

/-- The comparison address is installed from the actual data-dependent selection. -/
@[expose] def initial (cmp : Data 13) (dst length : ℕ) : Data 23 :=
  ⟨fun j => Fin.addCases (m := 13) (n := 10) cmp.regs
    (BucketCopies.initial length length dst 0 cmp.mem).regs j, cmp.mem⟩

private theorem exec_from {m T dst length : ℕ} {x y : Data 13}
    (h : ExecWithin m Update.code x y T) (hm : y.mem = x.mem)
    (hwidth : 0 < length) (hdst : Fits m (dst + length))
    (hsrc : Fits m (y.regs Update.source + length)) :
    ∃ z, ExecWithin m code (initial x dst length) z (T + 11 * length + 3) ∧
      z.mem = x.mem ∧ z.regs verdict ≤ 1 ∧
      (z.regs verdict = 1 ↔ ∀ i < length,
        x.mem (dst + i) = x.mem (y.regs Update.source + i)) := by
  let a := initial x dst length
  let b := y.extend comparatorBank a
  let c := b.set (checkBank BucketCopies.finalRow) (y.regs Update.source)
  have hCmp : comparatorBank.Injective := Fin.castAdd_injective _ _
  have hChk : checkBank.Injective := Fin.natAdd_injective _ _
  have hSep (i : Fin 13) (j : Fin 10) : comparatorBank i ≠ checkBank j := by
    intro e
    have e' := congrArg Fin.val e
    change i.val = 13 + j.val at e'
    have := i.isLt
    omega
  have ax : a.comap comparatorBank = x := by
    apply Data.ext
    · funext j
      simp only [a, initial, Data.comap_regs, Fin.addCases_left]
    · rfl
  have hb : ExecWithin m (Update.code.rename comparatorBank) a b T := (ax.symm ▸ h).rename hCmp
  have hbSrc : b.regs (comparatorBank Update.source) = y.regs Update.source :=
    congrArg (fun d : Data 13 => d.regs Update.source) (Data.comap_extend hCmp y a)
  have hc : ExecWithin m install b c 1 := by
    apply WP.execWithin
    wram_exec [install, hbSrc]
    rfl
  have hBefore : b.comap checkBank = BucketCopies.initial length length dst 0 x.mem := by
    apply Data.ext
    · funext j
      rw [Data.comap_regs, Data.extend_regs_of_forall_ne y a _ (fun i => hSep i j)]
      simp only [a, initial, Fin.addCases_right]
    · exact hm
  have hSet : c.comap checkBank =
      (b.comap checkBank).set BucketCopies.finalRow (y.regs Update.source) := by
    apply Data.ext
    · funext j
      simp only [c, Data.comap_regs, Data.set_regs, Function.update_apply, hChk.eq_iff]
    · rfl
  rw [hBefore, BucketCopies.initial_set_finalRow] at hSet
  obtain ⟨v, hv, hvm, hbit, hval⟩ := BucketCopies.exec x.mem hwidth hdst hsrc
  let z := v.extend checkBank c
  have hz : ExecWithin m (BucketCopies.code.rename checkBank) c z (11 * length + 2) :=
    (hSet.symm ▸ hv).rename hChk
  have hzValue : z.regs verdict = v.regs BucketCopies.verdict :=
    congrArg (fun d : Data 10 => d.regs BucketCopies.verdict) (Data.comap_extend hChk v c)
  refine ⟨z, (hb.seq (hc.seq hz)).mono (by omega), hvm, hzValue ▸ hbit, ?_⟩
  rw [hzValue, hval]
  exact forall_congr' fun i => imp_congr_right fun hi => by rw [Nat.mod_eq_of_lt hi]

open Classical in
/-- At one actual stage and row offset, the emitted physical suffix equals the
required Batcher update exactly when the fixed native comparison accepts. -/
theorem physical_exec {h low r k w m base : ℕ} (v : Position h)
    (layer : Fin ((h + low) * (h + low))) (o : Offset low) (mem : ℕ → ℕ)
    (out inc : Bool → Clock.Port h low r k w → Bool) :
    let p := Clock.physicalSchedule h low r k w
    let length := Clock.memoryWidth h low w
    let c := Clock.tickWidth r k w
    let width := c + length
    let P := RelayScan.physical v.1 low width base
    let own := wordBase p v.1 P.outBase layer.castSucc o + c
    let other := wordBase p ((finRotate _).symm v.1) P.incBase layer.castSucc (p.offset layer o) + c
    let dst := wordBase p v.1 P.outBase layer.succ o + c
    let keyWidth := w + 1 + (h + low)
    let d := h + low
    let s := layer.val / d
    let sub := layer.val % d
    let time := (Batcher.row v.2 o).val
    let high := time.testBit (s - sub)
    let run := decide (sub ≤ s ∧ s < d)
    let up := BitonicSort.dirFn d true (s + 1) (BitonicSort.low (s - sub) time)
    let cmp := Update.initial (if high then own else other) (if high then other else own)
      keyWidth own other run up mem
    let outBits := Butterfly.selected (Neighbors.mask p) v.1 out
    let inBits := Butterfly.selected (Neighbors.mask p) ((finRotate _).symm v.1) inc
    let ownWord := fun b => outBits (.inl (layer.castSucc, o, b))
    let otherWord := fun b => inBits (.inl (layer.castSucc, p.offset layer o, b))
    let emitted := fun b => outBits (.inl (layer.succ, o, b))
    Fits m (base + 4 * P.slots) →
      (∀ b s, mem (P.outBase b + SlotDirection.ordinal s) = (out b s).toNat) →
      (∀ b s, mem (P.incBase b + SlotDirection.ordinal s) = (inc b s).toNat) →
      ∃ y, ExecWithin m code (initial cmp dst length) y (14 * keyWidth + 11 * length + 11) ∧
        y.mem = mem ∧ y.regs verdict ≤ 1 ∧
        (y.regs verdict = 1 ↔ emitted ∘ Fin.natAdd c =
          p.update layer v.2 o ownWord otherWord ∘ Fin.natAdd c) := by
  intro p length c width P own other dst keyWidth d s sub time high run up cmp
    outBits inBits ownWord otherWord emitted room ho hi
  obtain ⟨a, ha, hma, haEnd, hsource⟩ := Update.physical_exec (base := base)
    v layer o mem out inc room ho hi
  have validOut (b : Bool) : P.outBase b + (SlotDirection.cells h low + h) * width ≤
      base + 4 * P.slots := by
    change base + b.toNat * P.slots + P.slots ≤ base + 4 * P.slots
    cases b <;> simp only [Bool.toNat_false, Bool.toNat_true, Nat.zero_mul,
      Nat.one_mul, Nat.add_zero] <;> omega
  have hd := room.of_le (wordBase_le p v.1 P.outBase layer.succ o _ validOut)
  have hdEnd : Fits m (dst + length) := by
    rw [show dst + length = wordBase p v.1 P.outBase layer.succ o + width
      by exact Nat.add_assoc ..]
    exact hd
  have hp : 0 < length := by
    change 0 < (w + 1 + (h + low)) + ((w + 1 + (w + w)) + 1)
    omega
  obtain ⟨y, he, hm, hb, hval⟩ := exec_from ha hma hp hdEnd haEnd
  have hrun : ExecWithin m code (initial cmp dst length) y
      ((14 * keyWidth + 8) + 11 * length + 3) := he
  refine ⟨y, hrun.mono (by omega), hm, hb, hval.trans ?_⟩
  have read (i : Fin length) :
      mem (dst + i.val) = (emitted (Fin.natAdd c i)).toNat := by
    rw [show dst + i.val = wordBase p v.1 P.outBase layer.succ o + (c + i.val)
        by exact Nat.add_assoc ..]
    exact wordBase_read p v.1 P.outBase layer.succ o mem out ho (Fin.natAdd c i)
  have inj : Function.Injective Bool.toNat := by
    intro a b h
    cases a <;> cases b <;> simp_all
  constructor
  · intro ok
    funext i
    apply inj
    have hh := ok i.val i.isLt
    change mem (dst + i.val) = mem (a.regs Update.source + i.val) at hh
    rw [read i, hsource i] at hh
    exact hh
  · intro ok i hi
    let j : Fin length := ⟨i, hi⟩
    exact (read j).trans ((congrArg Bool.toNat (congrFun ok j)).trans (hsource j).symm)

end Check

/-- A native range comparison checks the stationary chronological prefix at one
physical layer and offset. It reads the two outgoing port words directly. -/
theorem stationary_exec {h low r k w m base : ℕ} (v : Position h)
    (layer : Fin ((h + low) * (h + low))) (o : Offset low) (mem : ℕ → ℕ)
    (out : Bool → Clock.Port h low r k w → Bool) :
    let p := Clock.physicalSchedule h low r k w
    let c := Clock.tickWidth r k w
    let W := c + Clock.memoryWidth h low w
    let P := RelayScan.physical v.1 low W base
    let own := wordBase p v.1 P.outBase layer.castSucc o
    let dst := wordBase p v.1 P.outBase layer.succ o
    let outBits := Butterfly.selected (Neighbors.mask p) v.1 out
    let src := fun b => outBits (.inl (layer.castSucc, o, b))
    let emit := fun b => outBits (.inl (layer.succ, o, b))
    Fits m (base + 4 * P.slots) →
      (∀ b s, mem (P.outBase b + SlotDirection.ordinal s) = (out b s).toNat) →
      ∃ y, ExecWithin m BucketCopies.code (BucketCopies.initial c c dst own mem) y
          (11 * c + 2) ∧ y.mem = mem ∧ y.regs BucketCopies.verdict ≤ 1 ∧
        (y.regs BucketCopies.verdict = 1 ↔
          emit ∘ Fin.castAdd (Clock.memoryWidth h low w) =
            src ∘ Fin.castAdd (Clock.memoryWidth h low w)) := by
  intro p c W P own dst outBits src emit room ho
  have hFrame (b : Bool) : P.outBase b + (SlotDirection.cells h low + h) * W ≤
      base + 4 * P.slots := by
    change base + b.toNat * P.slots + P.slots ≤ base + 4 * P.slots
    cases b <;> simp only [Bool.toNat_false, Bool.toNat_true, Nat.zero_mul,
      Nat.one_mul, Nat.add_zero] <;> omega
  have fit (l : Fin ((h + low) * (h + low) + 1)) :
      Fits m (wordBase p v.1 P.outBase l o + c) := room.of_le
    ((Nat.add_le_add_left (Nat.le_add_right c (Clock.memoryWidth h low w)) _).trans
      (wordBase_le _ _ _ _ _ _ hFrame))
  have hp : 0 < c := by
    change 0 < (r + 2) * k + (w + 1) + (w + 1 + w + 1 + 3)
    omega
  obtain ⟨y, he, hm, hb, hval⟩ := BucketCopies.exec mem hp (fit layer.succ) (fit layer.castSucc)
  refine ⟨y, he, hm, hb, hval.trans ?_⟩
  have hBit (j : Fin c) :
      mem (dst + j.val) = mem (own + j.val % c) ↔
        emit (Fin.castAdd (Clock.memoryWidth h low w) j) =
          src (Fin.castAdd (Clock.memoryWidth h low w) j) := by
    rw [Nat.mod_eq_of_lt j.isLt,
      show mem (dst + j.val) = (emit (Fin.castAdd (Clock.memoryWidth h low w) j)).toNat from
        wordBase_read p v.1 P.outBase layer.succ o mem out ho
          (Fin.castAdd (Clock.memoryWidth h low w) j),
      show mem (own + j.val) = (src (Fin.castAdd (Clock.memoryWidth h low w) j)).toNat from
        wordBase_read p v.1 P.outBase layer.castSucc o mem out ho
          (Fin.castAdd (Clock.memoryWidth h low w) j)]
    let u := emit (Fin.castAdd (Clock.memoryWidth h low w) j)
    let v := src (Fin.castAdd (Clock.memoryWidth h low w) j)
    change u.toNat = v.toNat ↔ u = v
    cases u <;> cases v <;> decide
  exact ⟨fun h => funext fun j => (hBit j).mp (h j.val j.isLt),
    fun h i hi => (hBit ⟨i, hi⟩).mpr (congrFun h ⟨i, hi⟩)⟩

/-- The two scanned clauses together are exactly one full stationary Batcher update. -/
theorem update_iff {h low r k w : ℕ} (l : Lane h)
    (t : Fin ((h + low) * (h + low))) (o : Offset low)
    (own other emit : BitString (Clock.tickWidth r k w + Clock.memoryWidth h low w)) :
    let p := Clock.physicalSchedule h low r k w
    let c := Clock.tickWidth r k w
    let s := Clock.memoryWidth h low w
    emit = p.update t l o own other ↔
      (emit ∘ Fin.castAdd s = own ∘ Fin.castAdd s) ∧
        (emit ∘ Fin.natAdd c = p.update t l o own other ∘ Fin.natAdd c) := by
  intro p c s
  have hLeft : p.update t l o own other ∘ Fin.castAdd s = own ∘ Fin.castAdd s := by
    funext b
    exact Fin.append_left _ _ _
  constructor
  · intro h
    exact ⟨h ▸ hLeft, congrArg (· ∘ Fin.natAdd c) h⟩
  · intro ⟨front, back⟩
    funext b
    refine Fin.addCases (fun j => ?_) (fun j => congrFun back j) b
    exact congrFun (front.trans hLeft.symm) j

end Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.BucketCompare
