/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.PhysicalButterflyRootWords
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.ExactNotation
import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Computability.WordRAM.PreservesMask

/-!
# Write the initial butterfly network into numbered memory

One scan writes both the width and route of every numbered arc, including the padding slots.
The scan computes the target from the cursor, the slot, and its lane.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ButterflyRoot

open WordRAM Geometry ShrinkVertexStep

private abbrev ix : Fin 17 := 0
private abbrev count : Fin 17 := 1
private abbrev span : Fin 17 := 2
private abbrev deg : Fin 17 := 3
private abbrev height : Fin 17 := 4
private abbrev widths : Fin 17 := 5
private abbrev routes : Fin 17 := 6
private abbrev width : Fin 17 := 7
private abbrev one : Fin 17 := 8
private abbrev two : Fin 17 := 9
private abbrev zero : Fin 17 := 10
private abbrev dart : Fin 17 := 11
private abbrev slot : Fin 17 := 12
private abbrev vertex : Fin 17 := 13
private abbrev lane : Fin 17 := 14
private abbrev tmp : Fin 17 := 15
private abbrev ptr : Fin 17 := 16

private def visit : Code .exact 17 :=
  ram_exact[dart ← ix / span; slot ← dart % deg; ptr ← widths + ix;
    if slot < two then [*ptr ← width] else [*ptr ← zero];
    vertex ← dart / deg; lane ← ix % span;
    if slot = one then [tmp ← one <<< vertex; lane ← lane ^^^ tmp] else [lane ← lane];
    vertex ← vertex + one; vertex ← vertex % height; tmp ← deg * vertex;
    tmp ← slot + tmp; tmp ← span * tmp; tmp ← lane + tmp;
    ptr ← routes + ix; *ptr ← tmp; ix ← ix + one]

/-- The same program writes all network sizes. -/
def code : Code .exact 17 := .loop (.lt ix count) visit

/-- All input registers depend only on public dimensions and addresses. -/
@[expose] def initial (h d port wb rb : ℕ) (mem : ℕ → ℕ) : Data 17 :=
  ⟨![0, h * d * 2 ^ h, 2 ^ h, d, h, wb, rb, port, 1, 2, 0, 0, 0, 0, 0, 0, 0], mem⟩

private theorem row_lt {a b n m : ℕ} (ha : a < n) (hb : b < m) :
    b + m * a < n * m := by
  rw [Nat.add_comm]
  simpa only [Nat.mul_comm m] using Nat.mul_add_lt_mul_of_lt_of_lt ha hb

/-- Write all dense arrays from public scalars in time linear in the padded arc count. -/
theorem exec {h d w : ℕ} (hh : 2 ≤ h) (hd : 0 < d) (port wb rb : ℕ) (mem : ℕ → ℕ)
    (separate : wb + h * d * 2 ^ h ≤ rb) (room : Fits w (rb + h * d * 2 ^ h)) :
    ∃ y, ExecWithin w code (initial h d port wb rb mem) y (26 * (h * d * 2 ^ h) + 2) ∧
      (∀ a : Arc h d h, y.mem (wb + (arcNumber _ _ _ a).val) = paddedButterflyWidth port a) ∧
      (∀ a, y.mem (rb + (arcNumber _ _ _ a).val) =
        (arcNumber _ _ _ ((paddedButterflyLevel hh d).route a)).val) ∧
      ∀ a, a < wb ∨ rb + h * d * 2 ^ h ≤ a → y.mem a = mem a := by
  let m := h * d * 2 ^ h
  let x := initial h d port wb rb mem
  let cfg (z : Data 17) := ∀ k : Fin 17, 0 < k.val ∧ k.val < 11 → z.regs k = x.regs k
  let row (m₀ : ℕ → ℕ) (i : Fin m) := m₀ (wb + i.val) = widthWord (2 ^ h) d port i.val ∧
    m₀ (rb + i.val) = routeWord h d i.val
  let outside (a : ℕ) := a < wb ∨ rb + m ≤ a
  let inv (k : ℕ) (z : Data 17) := cfg z ∧
    (∀ i : Fin m, i.val < k → row z.mem i) ∧ ∀ a, outside a → z.mem a = mem a
  change wb + m ≤ rb at separate
  have start : inv 0 x :=
    ⟨fun _ _ => rfl, fun _ lt => (Nat.not_lt_zero _ lt).elim, fun _ _ => rfl⟩
  have step (z : Data 17) (ok : inv (z.regs ix) z) (more : z.regs ix < m) :
      ∃ y, ExecWithin w visit z y 24 ∧ inv (z.regs ix + 1) y ∧
        y.regs ix = z.regs ix + 1 := by
    obtain ⟨config, saved, framed⟩ := ok
    have arg (k : Fin 17) (hk : 0 < k.val ∧ k.val < 11 := by decide) := config k hk
    let i : Fin m := ⟨z.regs ix, more⟩
    have ri : z.regs ix = i.val := rfl
    have rl : z.regs span = 2 ^ h := arg span
    have rd : z.regs deg = d := arg deg
    have rh : z.regs height = h := arg height
    have rw₀ : z.regs widths = wb := arg widths
    have rr : z.regs routes = rb := arg routes
    have rp : z.regs width = port := arg width
    have ro : z.regs one = 1 := arg one
    have rt : z.regs two = 2 := arg two
    have rz : z.regs zero = 0 := arg zero
    let a := i.val / 2 ^ h
    let c := a / d
    let s := a % d
    let g := i.val % 2 ^ h
    let next := (c + 1) % h
    let out := s + d * next
    have pos := Nat.two_pow_pos h
    have hp : 0 < h := by omega
    have da : a < h * d := (Nat.div_lt_iff_lt_mul pos).2 i.isLt
    have cc : c < h := (Nat.div_lt_iff_lt_mul hd).2 da
    have ss : s < d := Nat.mod_lt _ hd
    have gg : g < 2 ^ h := Nat.mod_lt _ pos
    have nn : next < h := Nat.mod_lt _ hp
    have dest : out < h * d := row_lt nn ss
    have mask : 2 ^ c < 2 ^ h := Nat.pow_lt_pow_right Nat.one_lt_two cc
    have xor := Nat.xor_lt_two_pow gg mask
    have baseLe : h * d ≤ m := Nat.le_mul_of_pos_right _ pos
    have spanLe : 2 ^ h ≤ m := Nat.le_mul_of_pos_left _ (Nat.mul_pos hp hd)
    have cap (j : ℕ) (le : j ≤ m) := room.of_le (le.trans (Nat.le_add_left ..))
    have fitA := cap a (da.le.trans baseLe)
    have heightLe := (Nat.le_mul_of_pos_right h hd).trans baseLe
    have fitS := cap s ((Nat.le_add_right ..).trans (dest.le.trans baseLe))
    have fitC := cap c (cc.le.trans heightLe)
    have fitG := cap g (gg.le.trans spanLe)
    have fitM := cap (2 ^ c) (mask.le.trans spanLe)
    have fitX := cap (g ^^^ 2 ^ c) (xor.le.trans spanLe)
    have fitInc := cap (c + 1) (Nat.le_trans cc heightLe)
    have fitN := cap next (nn.le.trans heightLe)
    have fitD := cap (d * next) ((Nat.le_add_left ..).trans (dest.le.trans baseLe))
    have fitO := cap out (dest.le.trans baseLe)
    have fitRaw (l : ℕ) (lt : l < 2 ^ h) := cap (l + 2 ^ h * out) (row_lt dest lt).le
    have fitP := cap (2 ^ h * out) ((Nat.le_add_left ..).trans (row_lt dest gg).le)
    have fitW : Fits w (wb + i.val) := room.of_le (by have := i.isLt; change _ ≤ rb + m; omega)
    have fitR : Fits w (rb + i.val) := room.of_le (Nat.add_le_add_left i.isLt.le _)
    have fitI := cap (i.val + 1) i.isLt
    let update := Function.update (Function.update z.mem (wb + i.val) (widthWord (2 ^ h) d port i))
      (rb + i.val) (routeWord h d i)
    have run : ∃ y, ExecWithin w visit z y 24 ∧ y.regs ix = i.val + 1 ∧ y.mem = update := by
      have shifted : 1 <<< c = 2 ^ c := by simp [Nat.shiftLeft_eq]
      have plain := fitRaw g gg
      have flipped := fitRaw _ xor
      apply WP.exists_execWithin
      dsimp only [a, c, s, g, next, out] at fitA fitS fitC fitG fitM fitX
      dsimp only [a, c, s, g, next, out] at fitInc fitN fitD fitO fitP shifted plain flipped
      by_cases physical : i.val / 2 ^ h % d < 2 <;> by_cases flip : i.val / 2 ^ h % d = 1
      all_goals try simp only [flip] at fitO fitP plain flipped
      all_goals
        wram_exec [visit, ri, rl, rd, rh, rw₀, rr, rp, ro, rt, rz,
          shifted, fitA, fitS, fitC, fitG, fitM, fitX, fitInc, fitN, fitD, fitO, fitP,
          plain, flipped, fitW, fitR, fitI, hd, hp, pos, physical, flip]
        exact ⟨rfl, by simp [Data.set, Data.write, update, widthWord, routeWord, flip, physical]⟩
    obtain ⟨y, exec, inc, data⟩ := run
    have sep (j : Fin m) : wb + j.val < rb := by have := j.isLt; omega
    have other (addr : ℕ) (hw : addr ≠ wb + i.val) (hr : addr ≠ rb + i.val) :
        y.mem addr = z.mem addr := by
      simp only [data, update, Function.update_of_ne hw, Function.update_of_ne hr]
    refine ⟨y, exec, ⟨fun k hk => (exec.regs_eq (Code.preserves_of_preservesAllPred
      (P := fun k => 0 < k.val ∧ k.val < 11) (by decide) k hk)).trans (config k hk),
      ?_, ?_⟩, inc⟩
    · intro j hj
      by_cases eq : j = i
      · subst j
        simp only [row, data, update, Function.update_self, Function.update_of_ne
          (show wb + i.val ≠ rb + i.val by have := sep i; omega), and_self]
      · have ne : j.val ≠ i.val := fun h => eq (Fin.ext h)
        have old := saved j (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hj) ne)
        change y.mem _ = _ ∧ y.mem _ = _
        rw [other _ (by omega) (by have := sep j; omega),
          other (rb + j.val) (by have := sep i; omega) (by omega)]
        exact old
    · intro a ha
      change a < wb ∨ rb + m ≤ a at ha
      exact (other _ (by have := sep i; have := i.isLt; omega) (by have := i.isLt; omega)).trans
        (framed _ ha)
  obtain ⟨y, exec, ⟨_, records, frame⟩, _⟩ := ExecWithin.loop_count
    (index := ix) (limit := count) (N := m) (x := x) inv
    (fun _ h => h.1 count (by decide)) step (Nat.zero_le _) start
  have got (i : Fin m) := records i i.isLt
  refine ⟨y, ?_, fun a => (got (arcNumber _ _ _ a)).1.trans (widthWord_eq port a),
    fun a => (got (arcNumber _ _ _ a)).2.trans (routeWord_eq hh a), frame⟩
  change ExecWithin w (.loop (.lt ix count) visit) x y (26 * m + 2)
  simpa only [show x.regs ix = 0 from rfl, Nat.sub_zero, Nat.mul_comm m] using exec

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ButterflyRoot
