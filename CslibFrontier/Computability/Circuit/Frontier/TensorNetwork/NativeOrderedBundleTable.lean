/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryOrderedBundleTable
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeArcKeyCache
import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-!
# Materializing all ordered shrinking bundles on the native machine

Scan every two-word record in the stable gather. For each original ordinal,
look up its cached key, rank it within its bundle, and store the ordinal at
that physical destination. The output has one word per actual arc.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeOrdered

open WordRAM ShrinkVertexStep

private abbrev bank : Fin 10 → Fin 21 := Fin.castAdd 11
private abbrev slice : Fin 21 := 0
private abbrev scores : Fin 21 := 1
private abbrev count : Fin 21 := 2
private abbrev wanted : Fin 21 := 3
private abbrev rank : Fin 21 := 5
private abbrev records : Fin 21 := 10
private abbrev keys : Fin 21 := 11
private abbrev stride : Fin 21 := 12
private abbrev size : Fin 21 := 13
private abbrev output : Fin 21 := 14
private abbrev cursor : Fin 21 := 15
private abbrev one : Fin 21 := 16
private abbrev two : Fin 21 := 17
private abbrev block : Fin 21 := 18
private abbrev raw : Fin 21 := 19
private abbrev ptr : Fin 21 := 20

private def setup : Code .exact 21 := ram_exact[cursor ← #0; one ← #1; two ← #2]
private def prepare : Code .exact 21 :=
  ram_exact[slice ← cursor / stride; block ← slice * stride; slice ← two * block;
    slice ← records + slice; scores ← keys; count ← stride; ptr ← two * cursor;
    ptr ← records + ptr; ptr ← ptr + one; raw ← *ptr; ptr ← keys + raw; wanted ← *ptr]
private def save : Code .exact 21 :=
  ram_exact[ptr ← block + rank; ptr ← output + ptr; *ptr ← raw; cursor ← cursor + one]
private def body : Code .exact 21 := .seq prepare (.seq (NativeRank.scan.rename bank) save)

/-- One fixed program for all graph sizes and shrinking parameters. -/
def code : Code .exact 21 := .seq setup (.loop (.lt cursor size) body)

private structure Layout (table cache len total base : ℕ) (x : Data 21) : Prop where
  tableAt : x.regs records = table
  cacheAt : x.regs keys = cache
  lenAt : x.regs stride = len
  totAt : x.regs size = total
  outAt : x.regs output = base
  oneAt : x.regs one = 1
  twoAt : x.regs two = 2

variable {n j r out : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
  {B : Level (n * 2 ^ tagBits (2 ^ j)) out r} (step : ShrinkVertexStep A B)

private theorem emit {w table cache base : ℕ}
    (v : Fin (bundleCount n j r)) (h : Fin (bundleStride j)) (x : Data 21) :
    let len := bundleStride j
    let total := bundleCount n j r * len
    let item := sourceAt step.arcGroup step.card_arcGroup v
    let target := (step.orderedAt v).symm (item h)
    let i := v.val * len + h.val
    x.regs cursor = i → Layout table cache len total base x →
    (∀ a : Fin len, x.mem (table + 2 * (v.val * len + a.val) + 1) = (item a).val.val) →
    (∀ u : Fin (arcCount n j r),
      x.mem (cache + u.val) = step.recordComparison (step.arcGroup u) u) →
    (∀ u < arcCount n j r, Fits w (x.mem (cache + u))) →
    table + 2 * total ≤ base → cache + arcCount n j r ≤ base → Fits w (base + total) →
    Fits w 2 → ∃ y, ExecWithin w body x y (13 * len + 22) ∧ y.regs cursor = i + 1 ∧
      Layout table cache len total base y ∧
      y.mem = Function.update x.mem (base + (v.val * len + target.val)) (item h).val.val := by
  intro len total item target i idx layout rows cached words before beforeKeys fit fitTwo
  obtain ⟨rt, rk, rl, rn, rb, ro, rtwo⟩ := layout
  let off := v.val * len
  have lenPos : 0 < len := Nat.zero_lt_of_lt h.isLt
  have tail : off + len ≤ total := by
    simpa only [off, total, Nat.succ_mul] using Nat.mul_le_mul_right len v.isLt
  have hi : i < total := (Nat.add_lt_add_left h.isLt off).trans_le tail
  have quotient : i / len = v.val := by
    rw [show i = h.val + len * v.val by dsimp [i]; ac_rfl, Nat.add_mul_div_left _ _ lenPos,
      Nat.div_eq_of_lt h.isLt, Nat.zero_add]
  have fv := fit.of_le (show v.val ≤ _ by
    have := Nat.le_mul_of_pos_right v.val lenPos; change v.val * len + len ≤ total at tail; omega)
  have cap (k : ℕ) (hk : k ≤ base + total) := fit.of_le hk
  have fu : (item h).val.val < arcCount n j r := (item h).val.isLt
  have keyFit := words _ fu
  have read : x.mem (table + 2 * i + 1) = (item h).val.val := rows h
  have keyAt : x.mem (cache + (item h).val.val) = step.recordComparison v (item h).val := by
    rw [cached, (item h).property]
  have prep : ∃ z, ExecWithin w prepare x z 12 ∧ z.mem = x.mem ∧
      z.regs slice = table + 2 * off ∧ z.regs scores = cache ∧ z.regs count = len ∧
      z.regs wanted = step.recordComparison v (item h).val ∧ z.regs raw = (item h).val.val ∧
      z.regs block = off ∧ z.regs cursor = i ∧ Layout table cache len total base z := by
    wram_exec [prepare, idx, rt, rk, rl, ro, rtwo, quotient, fv, cap, keyFit, read, keyAt, off]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, idx, ⟨rt, rk, rl, rn, rb, ro, rtwo⟩⟩
  obtain ⟨z, prepRun, zm, sl, sc, cnt, want, original, blockAt, iz, cfg⟩ := prep
  have q := step.rankAt_exec v (z.comap bank) (item h) sl sc cnt want
    (fun a => zm ▸ rows a) (fun u => zm ▸ cached u) (fun u lt => zm ▸ words u lt)
    (fit.of_le (by change table + 2 * off + 2 * len ≤ _; omega))
    (fit.of_le (by omega)) fitTwo
  obtain ⟨a, query, ⟨mem, rankAt⟩, keep⟩ := ExecWithin.rename_post (Fin.castAdd_injective 10 11) q
  have held (k : Fin 21) (hi : 10 ≤ k.val := by decide) : a.regs k = z.regs k :=
    keep k (fun b eq => by have e := congrArg Fin.val eq; change b.val = k.val at e; omega)
  have rrank : a.regs rank = target.val := rankAt
  have ra := (held raw).trans original
  have oa := (held output).trans cfg.outAt
  have ba := (held block).trans blockAt
  have ia := (held cursor).trans iz
  have oneA := (held one).trans cfg.oneAt
  have ht : target.val < len := target.isLt
  let dest := base + (off + target.val)
  let y := (((a.set ptr (off + target.val)).set ptr dest).write dest (item h).val.val).set cursor
    (i + 1)
  have saveRun : ExecWithin w save a y 4 := by
    wram_exec [save, rrank, ra, oa, ba, ia, oneA, cap]
  refine ⟨y, (prepRun.seq (query.seq saveRun)).mono (by omega), rfl, ?_, ?_⟩
  · exact ⟨(held records).trans cfg.tableAt, (held keys).trans cfg.cacheAt,
      (held stride).trans cfg.lenAt, (held size).trans cfg.totAt, oa, oneA,
      (held two).trans cfg.twoAt⟩
  · change Function.update a.mem _ _ = Function.update x.mem _ _
    rw [show a.mem = x.mem from mem.trans zm]

/-- The complete scatter puts each original ordinal at its physical rank. All cells
outside the new output region retain their initial contents. -/
theorem exec {w table cache base : ℕ} (x : Data 21) :
    let len := bundleStride j
    let total := bundleCount n j r * len
    x.regs 10 = table → x.regs 11 = cache → x.regs 12 = len → x.regs 13 = total →
    x.regs 14 = base →
    (∀ (v : Fin (bundleCount n j r)) (h : Fin len),
      x.mem (table + 2 * (v.val * len + h.val) + 1) =
        (sourceAt step.arcGroup step.card_arcGroup v h).val.val) →
    (∀ u : Fin (arcCount n j r),
      x.mem (cache + u.val) = step.recordComparison (step.arcGroup u) u) →
    table + 2 * total ≤ base → cache + arcCount n j r ≤ base → Fits w (base + total) →
    Fits w (2 * arcCount n j r) → Fits w 2 →
    ∃ y, ExecWithin w code x y ((13 * len + 24) * total + 5) ∧
      (∀ (v : Fin (bundleCount n j r)) (h : Fin len),
        y.mem (base + (v.val * len + h.val)) = ((step.orderedAt v) h).val.val) ∧
      ∀ z, z < base ∨ base + total ≤ z → y.mem z = x.mem z := by
  intro len total rt rk rl rn rb rows cached before beforeKeys room keyBound twoFits
  have oneFits := twoFits.of_le (by decide : 1 ≤ 2)
  have init : ∃ a, ExecWithin w setup x a 3 ∧ a.mem = x.mem ∧ a.regs cursor = 0 ∧
      Layout table cache len total base a := by
    wram_exec [setup, oneFits, twoFits]
    exact ⟨rfl, rfl, ⟨rt, rk, rl, rn, rb, rfl, rfl⟩⟩
  obtain ⟨a, initRun, am, start, cfg⟩ := init
  apply Exists.elim (scatterWords (ticks := 13 * len + 22) cursor size body step.orderedDestination
    (fun i => (step.gatheredArc i).val) (Layout table cache len total base) a start cfg
    (fun _ l => l.totAt) ?_)
  · rintro y ⟨run, _, written, frame⟩
    have clock : 3 + ((13 * len + 24) * total + 2) ≤ (13 * len + 24) * total + 5 := by omega
    refine ⟨y, (initRun.seq run).mono clock, ?_, fun z hz => (frame z hz).trans (congrFun am z)⟩
    intro v h
    let order := step.orderedAt v
    let item := sourceAt step.arcGroup step.card_arcGroup v
    let k := item.symm (order h)
    have eq := written (finProdFinEquiv (v, k))
    simp only [orderedDestination, gatheredArc_pair, Equiv.trans_apply, Equiv.symm_apply_apply,
      Equiv.prodCongrRight_apply] at eq
    change y.mem (base + (((order.symm (item k)).val) + len * v.val)) = (item k).val.val at eq
    rw [show item k = order h from item.apply_symm_apply _, order.symm_apply_apply] at eq
    simpa only [Nat.add_comm h.val, Nat.mul_comm len] using eq
  · intro z i idx layout frame
    obtain ⟨⟨v,h⟩, rfl⟩ := finProdFinEquiv.surjective i
    have ord : (finProdFinEquiv (v,h)).val = v.val * len + h.val := by
      change h.val + len * v.val = _; ac_rfl
    have iz := idx.trans ord
    have old (k : ℕ) (hk : k < base) : z.mem k = x.mem k := (frame k hk).trans (congrFun am k)
    have key (u : Fin (arcCount n j r)) : z.mem (cache + u.val) =
        step.recordComparison (step.arcGroup u) u := by
      rw [old _ ((Nat.add_lt_add_left u.isLt _).trans_le beforeKeys), cached]
    have read (k : Fin len) := rows v k
    have tail : v.val * len + len ≤ total := by
      simpa only [total, Nat.succ_mul] using Nat.mul_le_mul_right len v.isLt
    have inside (k : Fin len) : table + 2 * (v.val * len + k.val) + 1 < base := by
      have hk : k.val < len := k.isLt
      omega
    obtain ⟨y, run, done, lay, mem⟩ := emit step v h z iz layout (fun k => by
      rw [old _ (inside k), read]) key
      (fun u hu => by rw [key ⟨u, hu⟩]; exact (step.recordComparison_lt _ _).trans keyBound)
      before beforeKeys room twoFits
    refine ⟨y, run, done.trans (congrArg (· + 1) ord.symm), lay, ?_⟩
    simp only [orderedDestination, gatheredArc_pair, Equiv.trans_apply, Equiv.symm_apply_apply,
      Equiv.prodCongrRight_apply]
    convert mem using 1
    congr 2
    change _ + len * v.val = v.val * len + _
    ac_rfl

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeOrdered
