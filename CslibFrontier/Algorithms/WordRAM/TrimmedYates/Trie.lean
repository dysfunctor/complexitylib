/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.WordRAM.TrimmedYates.Basic
public import CslibFrontier.Algorithms.WordRAM.TrimmedYates.Regs
public import CslibFrontier.Algorithms.WordRAM.TrimmedYates.TrieRep
import CslibFrontier.Computability.WordRAM.Record
import CslibFrontier.Computability.WordRAM.SymbolicExec.Havoc

/-!
# Depth-`d` binary trie operations in flat word memory

Allocation (`trieInit`), `O(d + 1)` lookup (`trieGet`), and `O(d + 1)` lazy-allocating point update
(`trieSet`) for depth-`d` binary tries stored in flat Word-RAM memory without assuming pre-zeroed
scratch space.

## Main definitions

* `Cslib.Algorithms.WordRAM.TrimmedYates.trieInit`, `trieGet`, `trieSet`: fresh root allocation,
  bit-indexed lookup, and lazy-allocating point update on depth-`d` binary tries.

## Main results

* `Cslib.Algorithms.WordRAM.TrimmedYates.exec_trieInit`, `exec_trieGet`, `exec_trieSet`:
  `ExecWithin` specifications with explicit bump-pointer footprints and register/memory frames.
-/

public section

namespace Cslib.Algorithms.WordRAM.TrimmedYates

open Cslib.WordRAM

/-- Allocate a fresh 2-word zeroed trie root at `Reg.free`. -/
@[expose] def trieInit : Code .standard numRegs := ram[
  rTrieRoot ← Reg.free;
  *Reg.free ← rZero;
  Reg.free ← Reg.free + rOne;
  *Reg.free ← rZero;
  Reg.free ← Reg.free + rOne ]

theorem trieInit_preserves (i : Fin numRegs) :
    i ≠ rTrieRoot ∧ i ≠ Reg.free → trieInit.Preserves i := by
  decide +kernel +revert

theorem exec_trieInit {w d free : ℕ} (x : Data numRegs)
    (hz : x.regs rZero = 0) (ho : x.regs rOne = 1) (hf : x.regs Reg.free = free)
    (hpos : 0 < free) (hfit : Fits w (free + 2)) :
    ∃ y, ExecWithin w trieInit x y 5 ∧
      y.regs rTrieRoot = free ∧ y.regs Reg.free = free + 2 ∧
      TrieRep y.mem d free {free, free + 1} (fun _ => 0) ∧
      (∀ a, free ≤ a → a < free + 2 → y.mem a = 0) ∧
      (∀ a, a ≠ free ∧ a ≠ free + 1 → y.mem a = x.mem a) ∧
      ∀ i : Fin numRegs, i ≠ rTrieRoot ∧ i ≠ Reg.free → y.regs i = x.regs i := by
  wram_exec * [trieInit]
  refine ⟨by wram_simp, by wram_simp, TrieRep.fresh_node d hpos (by wram_simp) (by wram_simp),
    fun a h1 h2 => by rcases (by omega : a = free ∨ a = free + 1) with rfl | rfl <;> wram_simp,
    fun a ⟨ha0, ha1⟩ => by wram_simp [ha0, ha1],
    fun i ⟨hi1, hi2⟩ => by wram_simp [hi1, hi2]⟩

/-- The empty trie at address `0` represents only the zero function. -/
private theorem TrieRep.fn_eq_zero {mem : ℕ → ℕ} {k : ℕ} {S : Set ℕ} {fn : ℕ → ℕ}
    (h : TrieRep mem k 0 S fn) (m : ℕ) : fn m = 0 := by
  cases k <;> dsimp only [TrieRep] at h <;> rcases h with ⟨-, -, h⟩ | ⟨h, -⟩
  all_goals first | exact h m | omega

/-- `TrieRep` at an allocated node of depth `k + 1`, with its children named by a key bit `bit`:
the child at `node + bit` holds the keys with low bit `bit`, the one at `node + (1 - bit)` the
others. -/
private theorem trieRep_succ_iff {mem : ℕ → ℕ} {k node bit : ℕ} {S : Set ℕ} {fn : ℕ → ℕ}
    (hpos : 0 < node) (hbit : bit < 2) :
    TrieRep mem (k + 1) node S fn ↔ ∃ Sc So fnc fno,
      Disjoint ({node, node + 1} : Set ℕ) (Sc ∪ So) ∧ Disjoint Sc So ∧
      S = {node, node + 1} ∪ Sc ∪ So ∧
      TrieRep mem k (mem (node + bit)) Sc fnc ∧ TrieRep mem k (mem (node + (1 - bit))) So fno ∧
      ∀ m, fn m = if m % 2 = bit then fnc (m / 2) else fno (m / 2) := by
  simp only [TrieRep, Nat.pos_iff_ne_zero.1 hpos, hpos, false_and, false_or, true_and]
  obtain rfl | rfl : bit = 0 ∨ bit = 1 := by omega
  · rfl
  · constructor <;> rintro ⟨S₀, S₁, fn₀, fn₁, hd, hd', rfl, h₀, h₁, hfn⟩ <;>
      refine ⟨S₁, S₀, fn₁, fn₀, by rwa [Set.union_comm], hd'.symm, Set.union_right_comm _ _ _,
        by simpa using h₁, by simpa using h₀, fun m => ?_⟩ <;>
      rcases Nat.mod_two_eq_zero_or_one m with h | h <;> simp [h, hfn m]

/-- One bit-step of `trieGet`. -/
@[expose] def trieGetStep : Code .standard numRegs := ram[
  if rTrieCur = rZero then [
    rTrieBit ← rTrieBit + rOne
  ] else [
    rTrieTmp ← rTrieRem &&& rOne;
    rTrieRem ← rTrieRem >>> rOne;
    rTrieTmp ← rTrieCur + rTrieTmp;
    rTrieCur ← *rTrieTmp;
    rTrieBit ← rTrieBit + rOne
  ] ]

/-- Lookup `rTrieKey` in depth-`Reg.dim` trie `rTrieRoot`, placing result in `rTrieVal`. -/
@[expose] def trieGet : Code .standard numRegs :=
  .seq (ram[ rTrieCur ← rTrieRoot; rTrieRem ← rTrieKey; rTrieBit ← #0 ])
    (.seq (.loop (.lt rTrieBit Reg.dim) trieGetStep)
      (ram[ if rTrieCur = rZero then [ rTrieVal ← #0 ] else [ rTrieVal ← *rTrieCur ] ]))

theorem trieGet_preserves (i : Fin numRegs) :
    i.val < 18 ∨ 23 ≤ i.val → trieGet.Preserves i := by
  decide +kernel +revert

theorem exec_trieGet {w bound d root key : ℕ} {fn : ℕ → ℕ} (x : Data numRegs)
    (hz : x.regs rZero = 0) (ho : x.regs rOne = 1) (hd : x.regs Reg.dim = d)
    (hr : x.regs rTrieRoot = root) (hk : x.regs rTrieKey = key)
    (htrie : HoldsTrie x.mem bound d root fn)
    (hfit_bound : Fits w bound) (hfit_d : Fits w d) (hfit_key : Fits w key) :
    ∃ y, ExecWithin w trieGet x y (9 * d + 8) ∧
      y.regs rTrieVal = fn key ∧ y.mem = x.mem ∧
      ∀ i : Fin numRegs, i.val < 18 ∨ 23 ≤ i.val → y.regs i = x.regs i := by
  refine WP.exists_execWithin_preserves trieGet_preserves ?_
  wram_exec * [trieGet]
  wram_loop_count
    (fun b s => s.mem = x.mem ∧ Fits w (s.regs rTrieRem) ∧
      ∃ S ⊆ Set.Ico 1 bound, ∃ subFn,
        TrieRep x.mem (d - b) (s.regs rTrieCur) S subFn ∧ fn key = subFn (s.regs rTrieRem))
    limit d cost 7 [hd]
  · obtain ⟨S_init, hS_init, hrep_init⟩ := HoldsTrie.iff_exists_trieRep.mp htrie
    exact ⟨hfit_key, S_init, hS_init, fn, hrep_init, rfl⟩
  · intro b hlt v m hb ⟨hsm, hfrem, S, hS, subFn, hrep, hval⟩
    have hsub : d - b = d - (b + 1) + 1 := by omega
    rw [hsub] at hrep
    unfold trieGetStep
    by_cases hcur0 : v rTrieCur = 0
    · rw [hcur0] at hrep
      wram_exec * [hb, hcur0]
      wram_simp [hsm, hcur0]
      exact ⟨hfrem, ∅, Set.empty_subset _, fun _ => 0, TrieRep.zero_root x.mem _,
        hval.trans (hrep.fn_eq_zero _)⟩
    · obtain ⟨Sc, So, fnc, fno, -, -, rfl, htc, -, hfn⟩ :=
        (trieRep_succ_iff (Nat.pos_of_ne_zero hcur0) (Nat.mod_lt (v rTrieRem) two_pos)).1 hrep
      have hcur1 := (hS (by simp : v rTrieCur + 1 ∈ _)).2
      wram_exec * [hb, hcur0]
      wram_simp [hsm, Nat.and_one_is_mod, Nat.shiftRight_one]
      exact ⟨by fits, Sc, fun a ha => hS (by simp [ha]), fnc, htc, by simp [hval, hfn]⟩
  · intro v m _ ⟨hum, _, _, _, subFn, hrep_end, hval_end⟩
    simp only [TrieRep] at hrep_end
    rcases hrep_end with ⟨hc0, _, hf0⟩ | ⟨hpos, _, hmem_eq⟩
    · wram_exec * [hc0]
      exact fun hf => ⟨by wram_simp [hval_end, hf0], by wram_simp [hum], hf⟩
    · wram_exec * [Nat.pos_iff_ne_zero.mp hpos]
      exact fun hf => ⟨by wram_simp [hval_end, hmem_eq, hum], by wram_simp [hum], hf⟩

/-- One bit-step of `trieSet`, allocating a 2-word zeroed child at `Reg.free` if absent. -/
@[expose] def trieSetStep : Code .standard numRegs := ram[
  rTrieTmp ← rTrieRem &&& rOne;
  rTrieRem ← rTrieRem >>> rOne;
  rTrieTmp ← rTrieCur + rTrieTmp;
  rTrieCur ← *rTrieTmp;
  if rTrieCur = rZero then [
    rTrieCur ← Reg.free;
    *rTrieTmp ← Reg.free;
    *Reg.free ← rZero;
    Reg.free ← Reg.free + rOne;
    *Reg.free ← rZero;
    Reg.free ← Reg.free + rOne
  ] else [
    rTrieCur ← rTrieCur
  ];
  rTrieBit ← rTrieBit + rOne ]

/-- Set `rTrieKey` to `rTrieVal` in depth-`Reg.dim` trie `rTrieRoot` (`0 < rTrieRoot`). -/
@[expose] def trieSet : Code .standard numRegs :=
  .seq (ram[ rTrieCur ← rTrieRoot; rTrieRem ← rTrieKey; rTrieBit ← #0 ])
    (.seq (.loop (.lt rTrieBit Reg.dim) trieSetStep)
      (ram[ *rTrieCur ← rTrieVal ]))

theorem trieSet_preserves (i : Fin numRegs) :
    i ≠ Reg.free ∧ (i.val < 19 ∨ 23 ≤ i.val) → trieSet.Preserves i := by
  decide +kernel +revert

private theorem mod_two_pow_succ_eq_iff {a b k : ℕ} :
    a % 2 ^ (k + 1) = b % 2 ^ (k + 1) ↔ a % 2 = b % 2 ∧ (a / 2) % 2 ^ k = (b / 2) % 2 ^ k := by
  rw [pow_succ', Nat.ext_div_mod_iff 2 (a % _) (b % _)]
  have hdvd : 2 ∣ 2 * 2 ^ k := dvd_mul_right 2 (2 ^ k)
  simp only [Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ hdvd, and_comm]

private theorem fits_write_of_fits {w : ℕ} {m : ℕ → ℕ} {a b v : ℕ}
    (hv : Fits w v) (hm : a ≠ b → Fits w (m a)) : Fits w (Function.update m b v a) := by
  rcases eq_or_ne a b with rfl | h
  · simpa using hv
  · simpa [h] using hm h

private theorem exec_trieSetLoop :
    ∀ (k : ℕ) {w lo d b cur rem val free : ℕ} {S : Set ℕ} {fn : ℕ → ℕ} (s : Data numRegs),
      k = d - b → b ≤ d →
      s.regs rZero = 0 → s.regs rOne = 1 → s.regs Reg.dim = d →
      s.regs rTrieBit = b → s.regs rTrieCur = cur → s.regs rTrieRem = rem →
      s.regs rTrieVal = val → s.regs Reg.free = free →
      lo ≤ free → 0 < cur → S ⊆ Set.Ico lo free →
      TrieRep s.mem k cur S fn →
      Fits w (free + 2 * k) → Fits w d → Fits w rem → Fits w val →
      WP w (.loop (.lt rTrieBit Reg.dim) trieSetStep) s fun z t₁ =>
        WP (B := .standard) w (ram[ *rTrieCur ← rTrieVal ]) z fun y t₂ =>
          t₂ + t₁ ≤ 14 * k + 3 ∧
          ∃ S' free',
            y.regs Reg.free = free' ∧ free ≤ free' ∧ free' ≤ free + 2 * k ∧
            S' ⊆ S ∪ Set.Ico free free' ∧
            (∀ a, a ∉ S ∪ Set.Ico free free' → y.mem a = s.mem a) ∧
            TrieRep y.mem k cur S' (fun m => if m % 2 ^ k = rem % 2 ^ k then val else fn m) ∧
            ∀ a, (free ≤ a ∧ a < free' ∨ Fits w (s.mem a)) → Fits w (y.mem a) := by
  intro k
  induction k with
  | zero =>
    intro w lo d b cur rem val free S fn s hk hle hz ho hd hb hcur hrem hval hfree
      hfree_lo hcur_pos hS hrep hfit_free hfit_d hfit_rem hfit_val
    obtain rfl : b = d := by omega
    dsimp only [TrieRep] at hrep
    rcases hrep with ⟨hc0, _⟩ | ⟨_, rfl, _⟩
    · omega
    refine WP.loop_exit (by simp [Cond.holds_lt, hb, hd]) ?_
    wram_exec *
    refine ⟨{cur, cur + 1}, free, by wram_simp [hfree], le_rfl, by omega,
      Set.subset_union_left, fun a ha => ?_,
      Or.inr ⟨hcur_pos, rfl, fun m => by simp [Nat.mod_one, Data.write_mem_self]⟩, fun a ha => ?_⟩
    · have hne : a ≠ cur := fun h => ha (.inl (.inl h))
      wram_simp [hne]
    · exact fits_write_of_fits hfit_val fun _ => ha.resolve_left (by omega)
  | succ k ih =>
    intro w lo d b cur rem val free S fn s hk hle hz ho hd hb hcur hrem hval hfree
      hfree_lo hcur_pos hS hrep hfit_free hfit_d hfit_rem hfit_val
    obtain ⟨Sc, So, fnc, fno, hdisj, hdisj', rfl, htc, hto, hfn⟩ :=
      (trieRep_succ_iff hcur_pos (Nat.mod_lt rem two_pos)).1 hrep
    -- The node's cells `N = {cur, cur + 1}`, holding the child slot `cur + rem % 2` and the other
    -- slot, and both subtrees lie below `free`; the subtrees avoid `N`.
    have hlt : ∀ a ∈ ({cur, cur + 1} : Set ℕ) ∪ Sc ∪ So, a < free := fun a ha => (hS ha).2
    have hN : ∀ a ∈ ({cur, cur + 1} : Set ℕ), a ∉ Sc ∪ So :=
      fun _ ha => Set.disjoint_left.1 hdisj ha
    have hslot : cur + rem % 2 ∈ ({cur, cur + 1} : Set ℕ) := by
      rcases Nat.mod_two_eq_zero_or_one rem with h | h <;> simp [h]
    have hother : cur + (1 - rem % 2) ∈ ({cur, cur + 1} : Set ℕ) := by
      rcases Nat.mod_two_eq_zero_or_one rem with h | h <;> simp [h]
    have hcur1 : cur + 1 < free := hlt _ (by simp)
    have hrem_and : rem &&& 1 ≤ 1 :=
      Nat.and_one_is_mod .. ▸ Nat.lt_succ_iff.mp (Nat.mod_lt _ two_pos)
    have hrem_shr : rem >>> 1 ≤ rem := Nat.shiftRight_eq_div_pow .. ▸ Nat.div_le_self _ _
    refine WP.loop_iter (by simp [Cond.holds_lt, hb, hd]; omega) ?_
    -- One step descends to the child at the slot, allocating a fresh zeroed node if it is absent.
    have hstep : ∃ u, ExecWithin w trieSetStep s u 12 ∧
        u.regs rTrieBit = b + 1 ∧ u.regs rTrieRem = rem / 2 ∧
        free ≤ u.regs Reg.free ∧ u.regs Reg.free ≤ free + 2 ∧ 0 < u.regs rTrieCur ∧
        u.mem (cur + rem % 2) = u.regs rTrieCur ∧
        (∀ a, a ≠ cur + rem % 2 → a ∉ Set.Ico free (u.regs Reg.free) → u.mem a = s.mem a) ∧
        (∀ a, (free ≤ a ∧ a < u.regs Reg.free ∨ Fits w (s.mem a)) → Fits w (u.mem a)) ∧
        ∃ S_c ⊆ Sc ∪ Set.Ico free (u.regs Reg.free),
          TrieRep u.mem k (u.regs rTrieCur) S_c fnc := by
      wram_exec * [trieSetStep]
      · rw [Nat.and_one_is_mod] at hc
        obtain rfl : fnc = fun _ => 0 := funext (hc ▸ htc).fn_eq_zero
        wram_simp [Nat.and_one_is_mod, Nat.shiftRight_one]
        refine ⟨by omega, le_rfl, by omega, fun a h1 h2 => ?_, fun a ha => ?_,
          {free, free + 1}, fun a ha => ?_, TrieRep.fresh_node k (by omega) (by simp) (by simp)⟩
        · simp only [Set.mem_Ico, not_and_or, not_le, not_lt] at h2
          wram_simp
        · simp only [Data.set_mem, Data.write_mem]
          exact fits_write_of_fits (fits_zero w) fun h1 =>
            fits_write_of_fits (fits_zero w) fun h0 =>
              fits_write_of_fits (by fits) fun _ => ha.resolve_left (by omega)
        · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
          exact Or.inr ⟨by omega, by omega⟩
      · wram_simp [Nat.and_one_is_mod, Nat.shiftRight_one]
        exact ⟨by omega, by omega, Nat.pos_of_ne_zero (by rwa [Nat.and_one_is_mod] at hc),
          fun _ _ _ => trivial, fun _ ha => ha.resolve_left (by omega), Sc,
          Set.subset_union_left, htc⟩
    wram_call hstep framed with v m
      ⟨hub, hurem, hfree₁, hfree₁', hupos, huslot, huframe, hufit, S_c, hSc_sub, htu⟩
    have hSc_lo : S_c ⊆ Set.Ico lo (v Reg.free) := fun a ha => (hSc_sub ha).elim
      (fun h => ⟨(hS (by simp [h])).1, (hlt a (by simp [h])).trans_le hfree₁⟩)
      fun h => ⟨hfree_lo.trans h.1, h.2⟩
    wram_call (ih (lo := lo) (d := d) (b := b + 1) (cur := v rTrieCur) (rem := rem / 2)
      (val := val) (free := v Reg.free) (S := S_c) (fn := fnc)) [hfit_val] with z t₂ hz
    refine hz.mono fun y t₃
      ⟨ht, S_c', free₂, hyfree, hfree₂, hfree₂', hSc'_sub, hyframe, htc', hyfit⟩ => ?_
    wram_simp at hfree₂ hfree₂' hSc'_sub hyframe htc' hyfit
    -- The rebuilt child's cells are old child cells or fresh; below `free`, `y` agrees with `m`
    -- off the old child cells, and with `s` off the slot too.
    have hSc' : ∀ a ∈ S_c', a ∈ Sc ∨ a ∈ Set.Ico free free₂ := fun a ha => (hSc'_sub ha).elim
      (fun h => (hSc_sub h).imp id fun h => ⟨h.1, h.2.trans_le hfree₂⟩)
      fun h => Or.inr ⟨hfree₁.trans h.1, h.2⟩
    have hyu : ∀ a, a < free → a ∉ Sc → y.mem a = m a := fun a ha haS => hyframe a fun h =>
      h.elim (fun h => (hSc_sub h).elim haS fun h => absurd h.1 (by omega))
        fun h => absurd h.1 (by omega)
    have hys : ∀ a, a < free → a ∉ Sc → a ≠ cur + rem % 2 → y.mem a = s.mem a :=
      fun a ha haS hne => (hyu a ha haS).trans (huframe a hne fun h => absurd h.1 (by omega))
    refine ⟨by omega, {cur, cur + 1} ∪ S_c' ∪ So, free₂, hyfree, by omega, by omega, ?_,
      fun a ha => ?_, ?_, fun a ha => hyfit a <| if h : v Reg.free ≤ a ∧ a < free₂ then .inl h
        else .inr (hufit a (ha.imp (fun ⟨h1, h2⟩ => ⟨h1, by omega⟩) id))⟩
    · rintro a ((ha | ha) | ha)
      · exact Or.inl (Or.inl (Or.inl ha))
      · exact (hSc' a ha).imp (fun h => Or.inl (Or.inr h)) id
      · exact Or.inl (Or.inr ha)
    · have haS : a ∉ Sc := fun h => ha (Or.inl (Or.inl (Or.inr h)))
      have haF : ¬ (free ≤ a ∧ a < free₂) := fun h => ha (Or.inr h)
      refine (hyframe a ?_).trans (huframe a ?_ fun h => haF ⟨h.1, h.2.trans_le hfree₂⟩)
      · rintro (h | h)
        · rcases hSc_sub h with h | h
          exacts [haS h, haF ⟨h.1, h.2.trans_le hfree₂⟩]
        · exact haF ⟨hfree₁.trans h.1, h.2⟩
      · rintro rfl
        exact ha (Or.inl (Or.inl (Or.inl hslot)))
    · refine (trieRep_succ_iff hcur_pos (Nat.mod_lt rem two_pos)).2 ⟨S_c', So,
        fun m => if m % 2 ^ k = rem / 2 % 2 ^ k then val else fnc m, fno, ?_, ?_, rfl, ?_, ?_,
        fun m => ?_⟩
      · refine Set.disjoint_left.2 fun a haN ha => ha.elim
          (fun ha => (hSc' a ha).elim (fun h => hN a haN (Or.inl h)) fun h =>
            absurd h.1 (not_le_of_gt (hlt a (Or.inl (Or.inl haN)))))
          (fun ha => hN a haN (Or.inr ha))
      · refine Set.disjoint_left.2 fun a ha ha' => (hSc' a ha).elim
          (fun h => Set.disjoint_left.1 hdisj' h ha') fun h =>
            absurd h.1 (not_le_of_gt (hlt a (Or.inr ha')))
      · rwa [hyu _ (hlt _ (Or.inl (Or.inl hslot))) fun h => hN _ hslot (Or.inl h), huslot]
      · rw [hys _ (hlt _ (Or.inl (Or.inl hother))) (fun h => hN _ hother (Or.inl h)) (by omega)]
        exact hto.congr_mem fun a ha => hys a (hlt a (Or.inr ha)) (Set.disjoint_right.1 hdisj' ha)
          (by rintro rfl; exact hN _ hslot (Or.inr ha))
      · simp only [mod_two_pow_succ_eq_iff, hfn m]
        by_cases h : m % 2 = rem % 2 <;> simp [h]

/-- Set `rTrieKey` to `rTrieVal` in a depth-`Reg.dim` trie `rTrieRoot` in `14 d + 6` instructions,
allocating at most `2 d` words and assuming the updated bump limit, key, and stored leaf value `val`
fit a `w`-bit word. Certifies that every newly allocated cell in `[free, free')` and every
previously `w`-bit memory cell (including the written leaf) fits a `w`-bit word. -/
theorem exec_trieSet {w lo d root key val free : ℕ} {S : Set ℕ} {fn : ℕ → ℕ}
    (x : Data numRegs)
    (hz : x.regs rZero = 0) (ho : x.regs rOne = 1) (hd : x.regs Reg.dim = d)
    (hr : x.regs rTrieRoot = root) (hk : x.regs rTrieKey = key)
    (hv : x.regs rTrieVal = val) (hfree : x.regs Reg.free = free)
    (hroot : 0 < root) (hS : S ⊆ Set.Ico lo free)
    (hrep : TrieRep x.mem d root S fn) (hkey_lt : key < 2 ^ d)
    (hfit_free : Fits w (free + 2 * d)) (hfit_key : Fits w key)
    (hfit_val : Fits w val) :
    ∃ y, ExecWithin w trieSet x y (14 * d + 6) ∧ ∃ S' free',
      y.regs Reg.free = free' ∧ free ≤ free' ∧ free' ≤ free + 2 * d ∧
      S' ⊆ Set.Ico lo free' ∧
      (∀ a, a < lo ∨ free' ≤ a → y.mem a = x.mem a) ∧
      TrieRep y.mem d root S' (fun m => if m % 2 ^ d = key then val else fn m) ∧
      (∀ a, (free ≤ a ∧ a < free' ∨ Fits w (x.mem a)) → Fits w (y.mem a)) ∧
      ∀ i : Fin numRegs, i ≠ Reg.free ∧ (i.val < 19 ∨ 23 ≤ i.val) → y.regs i = x.regs i := by
  have hfit_d : Fits w d := hfit_free.of_le (by omega)
  have hroot_mem : root ∈ S := by
    cases d with
    | zero =>
      rcases hrep with ⟨hc0, _⟩ | ⟨_, rfl, _⟩
      · omega
      · simp
    | succ k =>
      obtain ⟨Sc, So, _, _, _, _, rfl, _, _, _⟩ :=
        (trieRep_succ_iff hroot (Nat.mod_lt 0 two_pos)).1 hrep
      simp
  have hfree_lo : lo ≤ free := (hS hroot_mem).1.trans (hS hroot_mem).2.le
  let x₀ := ((x.set rTrieCur root).set rTrieRem key).set rTrieBit 0
  have hinit : ExecWithin (B := .standard) w
      (ram[ rTrieCur ← rTrieRoot; rTrieRem ← rTrieKey; rTrieBit ← #0 ]) x x₀ 3 := by
    wram_exec *
  obtain ⟨z, t₁, hloop, y, t₂, hstore, ht, S', free', hyfree, hle1, hle2, hS', hyframe, hyrep,
      hyfit⟩ :=
    exec_trieSetLoop d (b := 0) (cur := root) (rem := key) (val := val) (free := free)
      (S := S) (fn := fn) x₀ (by omega) (Nat.zero_le d)
      (by simp [x₀, hz]) (by simp [x₀, ho]) (by simp [x₀, hd])
      (by simp [x₀]) (by simp [x₀]) (by simp [x₀])
      (by simpa [x₀] using hv) (by simpa [x₀] using hfree)
      hfree_lo hroot hS (by simpa [x₀] using hrep) hfit_free hfit_d hfit_key hfit_val
  have htot : ExecWithin w trieSet x y (14 * d + 6) :=
    (hinit.seq (hloop.seq hstore)).mono (by omega)
  refine ⟨y, htot, S', free', hyfree, hle1, hle2,
    fun a ha => (hS' ha).elim (fun h => ⟨(hS h).1, (hS h).2.trans_le hle1⟩)
      fun h => ⟨hfree_lo.trans h.1, h.2⟩,
    fun a ha => hyframe a ?_, Nat.mod_eq_of_lt hkey_lt ▸ hyrep, hyfit,
    fun i hi => htot.regs_eq (trieSet_preserves i hi)⟩
  rintro (h | ⟨h1, h2⟩)
  · obtain ⟨h1, h2⟩ := hS h
    omega
  · omega

private example :
    let x : Data numRegs :=
      (((((Data.init [] |>.set rOne 1).set Reg.dim 1).set rTrieRoot 1).set rTrieVal 7).set
          Reg.free 3)
        |>.write 3 8
    ∃ y free', ExecWithin 3 trieSet x y 20 ∧ 3 < free' ∧
      ¬ Fits 3 (x.mem 3) ∧ Fits 3 (y.mem 1) ∧ Fits 3 (y.mem 3) := by
  let x : Data numRegs :=
    (((((Data.init [] |>.set rOne 1).set Reg.dim 1).set rTrieRoot 1).set rTrieVal 7).set
        Reg.free 3)
      |>.write 3 8
  have hrep : TrieRep x.mem 1 1 {1, 2} (fun _ => 0) :=
    TrieRep.fresh_node 1 (by decide) (by simp [x]) (by simp [x])
  have hS : ({1, 2} : Set ℕ) ⊆ Set.Ico 1 3 := by
    rintro a (rfl | rfl) <;> decide
  obtain ⟨y, he, S', free', -, -, -, hS', -, hrep', hfit', -⟩ := exec_trieSet (w := 3) (lo := 1)
    (d := 1) (root := 1) (key := 0) (val := 7) (free := 3) (S := {1, 2}) (fn := fun _ => 0) x
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) hS hrep (by decide) (by decide) (by decide) (by decide)
  obtain ⟨Sc, So, fnc, _, hdisj, -, rfl, htc, -, hfn⟩ :=
    (trieRep_succ_iff (by decide) (by decide : 0 < 2)).1 hrep'
  have hfn0 : fnc 0 = 7 := by simpa using (hfn 0).symm
  have h3lt : 3 < free' := by
    rcases htc with ⟨-, -, hf0⟩ | ⟨-, rfl, -⟩
    · exact absurd (hf0 0) (by omega)
    · have hmem : y.mem 1 ∈ ({1, 2} : Set ℕ) ∪ {y.mem 1, y.mem 1 + 1} ∪ So := by simp
      have hlo := (hS' hmem).1
      have hhi := (hS' hmem).2
      have hne1 : y.mem 1 ≠ 1 := fun h =>
        Set.disjoint_left.1 hdisj (by simp : (1 : ℕ) ∈ _) (Or.inl (by simp [h]))
      have hne2 : y.mem 1 ≠ 2 := fun h =>
        Set.disjoint_left.1 hdisj (by simp : (2 : ℕ) ∈ _) (Or.inl (by simp [h]))
      omega
  exact ⟨y, free', he, h3lt, by decide, hfit' 1 (.inr (by decide)),
    hfit' 3 (.inl ⟨le_rfl, h3lt⟩)⟩

end Cslib.Algorithms.WordRAM.TrimmedYates
