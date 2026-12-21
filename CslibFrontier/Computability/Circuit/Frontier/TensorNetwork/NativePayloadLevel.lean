/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeGridAdmission
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.ShrinkGuessTape
import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.ExactNotation
import CslibFrontier.Computability.WordRAM.PreservesMask
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-!
# Reading a complete shrinking level of guessed payloads

Four-word demand descriptors and eight-word guessed rows are scanned in the same physical order.
The program materializes all announced widths and accumulates the conjunction of the admission
bits. Its accepted inputs are exactly the level's weighted children.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.NativePayloadLevel

open WordRAM SixPartyLayout

private abbrev bank : Fin 37 → Fin 53 := Fin.castAdd 16
private abbrev index : Fin 53 := 37
private abbrev limit : Fin 53 := 38
private abbrev desc : Fin 53 := 39
private abbrev input : Fin 53 := 40
private abbrev output : Fin 53 := 41
private abbrev res : Fin 53 := 42
private abbrev power : Fin 53 := 43
private abbrev table : Fin 53 := 44
private abbrev pos : Fin 53 := 45
private abbrev neg : Fin 53 := 46
private abbrev den : Fin 53 := 47
private abbrev allowance : Fin 53 := 48
private abbrev one : Fin 53 := 49
private abbrev four : Fin 53 := 50
private abbrev eight : Fin 53 := 51
/-- The common acceptance bit of all rows. -/
abbrev result : Fin 53 := 52

private abbrev p : Fin 53 := 0
private abbrev b : Fin 53 := 1
private abbrev n : Fin 53 := 2
private abbrev offset : Fin 53 := 7
private abbrev src : Fin 53 := 13
private abbrev dst : Fin 53 := 14
private abbrev grid : Fin 53 := 22
private abbrev plus : Fin 53 := 27
private abbrev minus : Fin 53 := 28
private abbrev divReg : Fin 53 := 29
private abbrev slack : Fin 53 := 30
private abbrev bit : Fin 53 := 36

private def init : Code .exact 53 :=
  ram_exact[index ← #0; one ← #1; four ← #4; eight ← #8; result ← #1]
private def setup : Code .exact 53 :=
  ram_exact[offset ← index * four; p ← desc + offset; offset ← index * eight; src ← input + offset;
    dst ← output + offset; b ← res; n ← power; grid ← table; plus ← pos; minus ← neg;
    divReg ← den; slack ← allowance]
private def next : Code .exact 53 := ram_exact[result ← result * bit; index ← index + one]
private def visit : Code .exact 53 := .seq setup (.seq (NativeGridAdmission.code.rename bank) next)

/-- One fixed program tests all motif guesses and writes their widths contiguously. -/
def code : Code .exact 53 := .seq init (.loop (.lt index limit) visit)

/-- Word addresses of the three input arrays and the destination tape. -/
structure Tables where
  /-- Four previously computed demand descriptor words per motif. -/
  descriptors : ℕ
  /-- Raw eight-word guesses per motif. -/
  guesses : ℕ
  /-- Public rectangle bounds indexed by the two grid directions. -/
  shapes : ℕ
  /-- Destination for the eight announced widths per motif. -/
  widths : ℕ

/-- The eleven caller arguments of a complete level pass. -/
def arguments {K : Type} (S : ShrinkGrid K) (count : ℕ) (T : Tables) : Fin 11 → ℕ :=
  ![count, T.descriptors, T.guesses, T.widths, S.resolution, S.power, T.shapes,
    S.rate.num.toNat, (-S.rate.num).toNat, S.rate.den, S.allowance]

/-- Position of a caller argument in the shared register file. -/
@[expose] def arg (j : Fin 11) : Fin 53 := ⟨38 + j.val, by have := j.isLt; omega⟩

/-- Per-row arithmetic budget. It is independent of the guessed words and of acceptance. -/
def RowFits {K I : Type} {S : ShrinkGrid K} {count : ℕ} (idx : S.GuessIndex count I)
    (w : ℕ) (i : Fin count) : Prop :=
  let old := idx.demand i
  let u := gridCopies old S.resolution S.power
  let W := u * S.power + u * (S.shape (idx.direction i)).bound
  let D := demandScore old
  Fits w ((max (old .ab) (old .cd) + 1) * S.power) ∧ Fits w W ∧ Fits w D ∧
    Fits w (31 * S.rate.den * (82 * W ^ 2) + 80 * (-S.rate.num).toNat * D) ∧
    Fits w (80 * S.rate.num.toNat * D + 80 * S.rate.den * S.allowance)

/-- A single incoming width bound covers the arithmetic of every row, including rejections. -/
theorem rowFits_of_width_bound {K I : Type} {S : ShrinkGrid K} {count w R : ℕ}
    (idx : S.GuessIndex count I) (bounded : ∀ i e, idx.demand i e ≤ R) :
    let W := (R + 1) * S.fieldFactor
    let D := 4 * R ^ 2
    Fits w W → Fits w D →
      Fits w (31 * S.rate.den * (82 * W ^ 2) + 80 * (-S.rate.num).toNat * D) →
      Fits w (80 * S.rate.num.toNat * D + 80 * S.rate.den * S.allowance) →
      ∀ i, RowFits idx w i := by
  intro W D width score lhs rhs i
  have ha : max (idx.demand i .ab) (idx.demand i .cd) ≤ R := max_le (bounded i .ab) (bounded i .cd)
  have full : gridCopies (idx.demand i) S.resolution S.power * S.power +
      gridCopies (idx.demand i) S.resolution S.power * (S.shape (idx.direction i)).bound ≤ W := by
    rw [← Nat.mul_add]
    exact Nat.mul_le_mul (Nat.add_le_add_right ((Nat.div_le_self _ _).trans ha) 1)
      (Nat.add_le_add_left (Finset.le_sup (f := fun z => (S.shape z).bound) (Finset.mem_univ _)) _)
  have energy : demandScore (idx.demand i) ≤ D := by
    unfold demandScore
    calc
      _ ≤ 3 * R ^ 2 + R ^ 2 := by gcongr <;> apply bounded
      _ = D := by dsimp only [D]; omega
  exact ⟨width.of_le (Nat.mul_le_mul (Nat.add_le_add_right ha _) (Nat.le_add_right ..)),
    width.of_le full, score.of_le energy, lhs.of_le (by gcongr), rhs.of_le (by gcongr)⟩

/-- Each legal level tape represents exactly one child. -/
theorem exec {K I : Type} {S : ShrinkGrid K} {count w : ℕ} (idx : S.GuessIndex count I)
    (T : Tables) (x : Data 53) (args : ∀ j, x.regs (arg j) = arguments S count T j)
    (descs : ∀ i : Fin count, let p := T.descriptors + i.val * 4
      x.mem (p + 1) = idx.demand i .ab ∧ x.mem (p + 3) = idx.demand i .cd)
    (gridTable : NativeGridAdmission.Holds S.resolution (fun z => (S.shape z).bound) T.shapes x.mem)
    (resPos : 0 < S.resolution) (powPos : 0 < S.power) (span : Fits w (S.power * S.resolution))
    (descBefore : T.descriptors + count * 4 ≤ T.widths)
    (inBefore : T.guesses + count * 8 ≤ T.widths)
    (gridBefore : T.shapes + (S.resolution + 1) * (S.resolution + 1) ≤ T.widths)
    (room : Fits w (T.widths + count * 8)) (big : Fits w 80)
    (budget : ∀ i, RowFits idx w i) :
    let words (i : Fin count) (j : Fin 8) := x.mem (T.guesses + i.val * 8 + j.val)
    let copies (i : Fin count) := gridCopies (idx.demand i) S.resolution S.power
    ∃ y, ExecWithin w code x y (225 * count + 7) ∧
      (y.regs result = 1 ↔ ∃ child : I, ∀ i, (idx.rows child i).val = words i) ∧
      (y.regs result = 0 ∨ y.regs result = 1) ∧
      (∀ (i : Fin count) (j : Fin 8), let u := copies i
        y.mem (T.widths + i.val * 8 + j.val) = u * S.power +
          if words i j ≤ u * (S.shape (idx.direction i)).bound then words i j else 0) ∧
      ∀ z, z < T.widths ∨ T.widths + count * 8 ≤ z → y.mem z = x.mem z := by
  intro words copies
  let legal (i : Fin count) := LegalPayload S.rate.num.toNat (-S.rate.num).toNat S.rate.den
    S.allowance (copies i) S.power (S.shape (idx.direction i)).bound (idx.demand i) (words i)
  let width (i : Fin count) (j : Fin 8) := copies i * S.power +
    if words i j ≤ copies i * (S.shape (idx.direction i)).bound then words i j else 0
  let cfg (z : Data 53) := (∀ j, z.regs (arg j) = arguments S count T j) ∧
    z.regs one = 1 ∧ z.regs four = 4 ∧ z.regs eight = 8
  let inv (k : ℕ) (z : Data 53) := cfg z ∧ (z.regs result = 0 ∨ z.regs result = 1) ∧
    (z.regs result = 1 ↔ ∀ i : Fin count, i.val < k → legal i) ∧
    (∀ (i : Fin count) (j : Fin 8), i.val < k →
      z.mem (T.widths + i.val * 8 + j.val) = width i j) ∧
    ∀ a, a < T.widths ∨ T.widths + k * 8 ≤ a → z.mem a = x.mem a
  have unit := big.of_le (by decide : 1 ≤ 80)
  have arg_ne (j : Fin 11) (k : Fin 53) (hk : k.val < 38 ∨ 49 ≤ k.val) : arg j ≠ k := by
    intro h
    have eq := congrArg Fin.val h
    change 38 + j.val = k.val at eq
    have := j.isLt
    omega
  obtain ⟨a, beginRun, ready, zero⟩ :
      ∃ a, ExecWithin w init x a 5 ∧ inv 0 a ∧ a.regs index = 0 := by
    wram_exec [init, unit, big.of_le (by decide : 4 ≤ 80), big.of_le (by decide : 8 ≤ 80)]
    refine ⟨⟨⟨fun j => ?_, rfl, rfl, rfl⟩, .inr rfl, by simp,
      fun _ _ hi => (Nat.not_lt_zero _ hi).elim, fun _ _ => rfl⟩, rfl⟩
    simpa only [Data.set, Function.update_of_ne (arg_ne j index (by decide)),
      Function.update_of_ne (arg_ne j one (by decide)),
      Function.update_of_ne (arg_ne j four (by decide)),
      Function.update_of_ne (arg_ne j eight (by decide)),
      Function.update_of_ne (arg_ne j result (by decide))] using args j
  have advance (z : Data 53) (valid : inv (z.regs index) z) (hi : z.regs index < count) :
      ∃ y, ExecWithin w visit z y 223 ∧ inv (z.regs index + 1) y ∧
        y.regs index = z.regs index + 1 := by
    obtain ⟨⟨params, rone, rfour, reight⟩, oldBit, oldOK, prior, frame⟩ := valid
    let i : Fin count := ⟨z.regs index, hi⟩
    let start := T.guesses + i.val * 8
    let dst' := T.widths + i.val * 8
    let record := T.descriptors + i.val * 4
    have di : record + 4 ≤ T.widths := by dsimp [record]; have := i.isLt; omega
    have si : start + 8 ≤ T.widths := by dsimp [start]; have := i.isLt; omega
    have ti : dst' + 8 ≤ T.widths + count * 8 := by dsimp [dst']; have := i.isLt; omega
    have endFit := room.of_le (Nat.le_add_right T.widths (count * 8))
    have fit (a : ℕ) (ha : a ≤ T.widths + count * 8) : Fits w a := room.of_le ha
    obtain ⟨s, pre, sm, pc, pb, pn, ps, pd, pt, ppos, pneg, pden, pa⟩ :
        ∃ s, ExecWithin w setup z s 12 ∧ s.mem = z.mem ∧
          s.regs p = record ∧ s.regs b = S.resolution ∧ s.regs n = S.power ∧
          s.regs src = start ∧ s.regs dst = dst' ∧ s.regs grid = T.shapes ∧
          s.regs plus = S.rate.num.toNat ∧ s.regs minus = (-S.rate.num).toNat ∧
          s.regs divReg = S.rate.den ∧ s.regs slack = S.allowance := by
      have ⟨rDesc, rIn, rOut⟩ : z.regs desc = T.descriptors ∧ z.regs input = T.guesses ∧
          z.regs output = T.widths := ⟨params 1, params 2, params 3⟩
      wram_exec [setup, rfour, reight, rDesc, rIn, rOut, fit]
      exact ⟨rfl, rfl, params 4, params 5, rfl, rfl, params 6, params 7, params 8,
        params 9, params 10⟩
    have kept (k : ℕ) (hk : k < T.widths) : s.mem k = x.mem k :=
      (congrFun sm k).trans (frame k (.inl hk))
    have shape : NativeGridAdmission.Holds S.resolution
        (fun z => (S.shape z).bound) T.shapes s.mem := fun dir =>
      (kept _ (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by
        simpa only [Nat.mul_comm (S.resolution + 1)] using
          Nat.mul_add_lt_mul_of_lt_of_lt (dir .ab).isLt (dir .cd).isLt) _) gridBefore)).trans
        (gridTable dir)
    have raw (j : Fin 8) : s.mem (start + j.val) = words i j :=
      kept _ (by have := j.isLt; omega)
    obtain ⟨copyFit, wf, df, lf, rf⟩ := budget i
    obtain ⟨t, run, ⟨pass, thisBit, values, outside⟩, leave⟩ :=
      ExecWithin.rename_post (Fin.castAdd_injective 37 16)
        (NativeGridAdmission.exec (idx.demand i) (idx.direction i) (idx.direction_eq i)
          (fun z => (S.shape z).bound) (s.comap bank) pc pb pn
          ((kept (record + 1) (by omega)).trans (descs i).1)
          ((kept (record + 3) (by omega)).trans (descs i).2) ps pd pt ppos pneg pden pa shape
          resPos powPos S.rate.den_pos (endFit.of_le (by omega)) span copyFit
          (endFit.of_le gridBefore) (si.trans (Nat.le_add_right ..)) (room.of_le ti) big wf df lf
          rf)
    have stable (k : Fin 53) (hk : 37 ≤ k.val) : t.regs k = z.regs k :=
      (leave k fun l he => by
        have := congrArg Fin.val he; change l.val = k.val at this; omega).trans
        (pre.regs_eq (Code.preserves_of_preservesAllPred
          (P := fun r => 37 ≤ r.val) (by decide) k hk))
    change t.regs bit = 0 ∨ t.regs bit = 1 at thisBit
    have rowOK : t.regs bit = 1 ↔ legal i := by
      change t.regs bit = 1 ↔ LegalPayload _ _ _ _ _ _ _ _ (fun j => s.mem (start + j.val)) at pass
      simpa only [raw] using pass
    have totalBit : z.regs result * t.regs bit = 0 ∨ z.regs result * t.regs bit = 1 := by
      rcases oldBit with h | h <;> rcases thisBit with hb | hb <;> simp [h, hb]
    obtain ⟨y, tail, hy⟩ : ∃ y, ExecWithin w next t y 2 ∧ inv (z.regs index + 1) y ∧
        y.regs index = z.regs index + 1 := by
      wram_exec [next, stable result (by decide), stable index (by decide),
        (stable one (by decide)).trans rone,
        unit.of_le (by rcases totalBit with h | h <;> omega : z.regs result * t.regs bit ≤ 1),
        room.of_le (show z.regs index + 1 ≤ _ by omega)]
      refine ⟨⟨⟨fun j => ?_, (stable one (by decide)).trans rone,
        (stable four (by decide)).trans rfour, (stable eight (by decide)).trans reight⟩,
        totalBit, ?_, fun j c hj => ?_, fun k hk => ?_⟩, rfl⟩
      · simpa only [Data.set, Function.update_of_ne (arg_ne j index (by decide)),
          Function.update_of_ne (arg_ne j result (by decide))] using
          (stable (arg j) (by change 37 ≤ 38 + j.val; omega)).trans (params j)
      · have both : z.regs result * t.regs bit = 1 ↔ z.regs result = 1 ∧ t.regs bit = 1 := by
          rcases oldBit with h | h <;> simp [h]
        change z.regs result * t.regs bit = 1 ↔ ∀ j : Fin count, j.val < i.val + 1 → legal j
        rw [both, oldOK, rowOK]
        exact ⟨fun ⟨pr, now⟩ j hj => (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj)).elim (pr j)
          fun h => (Fin.ext h : j = i).symm ▸ now,
          fun all => ⟨fun j hj => all j (Nat.lt_succ_of_lt hj), all i (Nat.lt_succ_self _)⟩⟩
      · by_cases eq : j = i
        · subst j
          simpa only [Data.comap, Data.set_mem, raw] using values c
        · have ne : j.val ≠ i.val := Fin.val_ne_of_ne eq
          have hc := c.isLt
          have hj' : j.val < i.val + 1 := hj
          exact (outside _ (.inl (by dsimp only [dst']; omega))).trans
            ((congrFun sm _).trans (prior j c (by dsimp only [i] at hj' ne; omega)))
      · have hk' : k < T.widths ∨ T.widths + (i.val + 1) * 8 ≤ k := hk
        exact (outside k (by dsimp only [dst']; omega)).trans
          ((congrFun sm _).trans (frame k (by dsimp only [i] at hk'; omega)))
    exact ⟨y, pre.seq (run.seq tail), hy⟩
  obtain ⟨y, loop, ⟨_, bit, ok, saved, frame⟩, _⟩ := ExecWithin.loop_count
    (index := index) (limit := limit) (N := count) (x := a) inv (fun _ h => h.1.1 0)
    advance (by omega) (by rwa [zero])
  refine ⟨y, (beginRun.seq loop).mono (by rw [zero, Nat.sub_zero]; omega),
    ⟨fun yes => ⟨idx.rows.symm fun i => ⟨words i, ok.mp yes i i.isLt⟩,
      fun i => congrArg (fun t => (t i).val) (idx.rows.apply_symm_apply _)⟩,
    fun ⟨child, matchesRow⟩ => ok.mpr fun i _ =>
      show LegalPayload _ _ _ _ _ _ _ _ (words i) from matchesRow i ▸ (idx.rows child i).property⟩,
    bit, fun i j => saved i j i.isLt, frame⟩

end Cslib.Circuits.Frontier.ShrinkPacking.NativePayloadLevel
