/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeLocalCompactShrinkLeaf
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeLocalCompactRefreshLeaf
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LocalDecodeHalo
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LaneShiftOrbit
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryConeLocalityHaloSize
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryConeLocalityGuessBits

/-!
# Tree compiler and structural size bounds for compact local heads

This module provides:

1. `Recipe.LocalData.compileWith`: compiles a `LocalData` tree to
   `(List CompactOp, List CompactReg)` by compiling each leaf at its path `p`, preserving register
   prefixes and emitting lower children before the upper child (matching `LocalData.flatten`).
2. `Recipe.LocalData.evalOps_compileWith`: direct stack-evaluation theorem showing that whenever
   `d.skel = d'.skel` and every compiled leaf yields `ℓ.recipe`, evaluating the materialized
   `CompactOp` list produces `d'.recipe`.
3. Uniform combinatorial bounds independent of `n` and unary `W`:
   - `VertexIteration.length_quantities_le` and `BlockTables.unionLength_le`;
   - `ShrinkVertexStep.shrinkOrders_bounds` and `RefreshNumbering.refreshOrders_bounds`;
   - `VertexIteration.card_terminalRecords_le`, `LocalData.leafCount`, `LocalData.opsCount`, and
     `LocalData.RoutesBounded` for `SelectedShrinks.bundle`, `BlockSelection.bundle`, and
     `SelectedBlocks.bundle`.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking

open SixPartyLayout Geometry PortRefresh RotationMap
open Recipe

/-! ### Part 1: Direct tree compiler `LocalData.compileWith` -/

namespace Recipe

mutual

/-- Compile a `LocalData` tree to postfix `CompactOp`s and extended `CompactReg`s by invoking `f`
at every leaf path (lower children first, then upper child, matching `LocalData.flatten`). -/
def LocalData.compileWith (f : List ℕ → List CompactReg → CompactOp × List CompactReg) :
    LocalData → List CompactReg → List CompactOp × List CompactReg
  | .shrink _, prog => let r := f [] prog; ([r.1], r.2)
  | .refresh _, prog => let r := f [] prog; ([r.1], r.2)
  | .identity _ _, prog => let r := f [] prog; ([r.1], r.2)
  | .rekey data route, prog =>
    let r := data.compileWith (fun p => f (0 :: p)) prog
    (r.1 ++ [.rekey route], r.2)
  | .append upper lower route, prog =>
    let l := LocalData.compileWithList f lower 0 prog
    let u := upper.compileWith (fun p => f (0 :: p)) l.2
    (l.1 ++ u.1 ++ [.append lower.length route], u.2)

/-- Compile a list of lower children starting at child index `i` (path `(i + 1) :: p`). -/
def LocalData.compileWithList (f : List ℕ → List CompactReg → CompactOp × List CompactReg) :
    List LocalData → ℕ → List CompactReg → List CompactOp × List CompactReg
  | [], _, prog => ([], prog)
  | data :: rest, i, prog =>
    let r1 := data.compileWith (fun p => f ((i + 1) :: p)) prog
    let r2 := LocalData.compileWithList f rest (i + 1) r1.2
    (r1.1 ++ r2.1, r2.2)

end

mutual

/-- Number of leaves in a `LocalData` tree. -/
def LocalData.leafCount : LocalData → ℕ
  | .shrink _ => 1
  | .refresh _ => 1
  | .identity _ _ => 1
  | .rekey data _ => data.leafCount
  | .append upper lower _ => LocalData.leafCountList lower + upper.leafCount

def LocalData.leafCountList : List LocalData → ℕ
  | [] => 0
  | data :: rest => data.leafCount + LocalData.leafCountList rest

end

mutual

/-- Number of postfix operations emitted for a `LocalData` tree. -/
def LocalData.opsCount : LocalData → ℕ
  | .shrink _ => 1
  | .refresh _ => 1
  | .identity _ _ => 1
  | .rekey data _ => data.opsCount + 1
  | .append upper lower _ => LocalData.opsCountList lower + upper.opsCount + 1

def LocalData.opsCountList : List LocalData → ℕ
  | [] => 0
  | data :: rest => data.opsCount + LocalData.opsCountList rest

end

theorem LocalData.leafCountList_ofFn {m : ℕ} (g : Fin m → LocalData) :
    LocalData.leafCountList (List.ofFn g) = ∑ i : Fin m, (g i).leafCount := by
  induction m with
  | zero => simp [LocalData.leafCountList]
  | succ m ih =>
    rw [List.ofFn_succ, LocalData.leafCountList, Fin.sum_univ_succ, ih]

theorem LocalData.opsCountList_ofFn {m : ℕ} (g : Fin m → LocalData) :
    LocalData.opsCountList (List.ofFn g) = ∑ i : Fin m, (g i).opsCount := by
  induction m with
  | zero => simp [LocalData.opsCountList]
  | succ m ih =>
    rw [List.ofFn_succ, LocalData.opsCountList, Fin.sum_univ_succ, ih]

mutual

/-- Every non-leaf route and lower-child count in a `LocalData` tree is `(M, L)`-bounded. -/
def LocalData.RoutesBounded (M L : ℕ) : LocalData → Prop
  | .shrink _ => True
  | .refresh _ => True
  | .identity _ _ => True
  | .rekey data route =>
    data.RoutesBounded M L ∧ route.length ≤ L ∧ ∀ o ∈ route, ∀ x, o = some x → x ≤ M
  | .append upper lower route =>
    upper.RoutesBounded M L ∧ LocalData.RoutesBoundedList M L lower ∧
      lower.length ≤ M ∧ RouteBounded M L route

def LocalData.RoutesBoundedList (M L : ℕ) : List LocalData → Prop
  | [] => True
  | data :: rest => data.RoutesBounded M L ∧ LocalData.RoutesBoundedList M L rest

end

mutual

theorem LocalData.RoutesBounded.mono {M M' L L' : ℕ} (hM : M ≤ M') (hL : L ≤ L') :
    ∀ {d : LocalData}, d.RoutesBounded M L → d.RoutesBounded M' L'
  | .shrink _, _ => trivial
  | .refresh _, _ => trivial
  | .identity _ _, _ => trivial
  | .rekey _ _, ⟨hd, hlen, hmem⟩ =>
    ⟨hd.mono hM hL, hlen.trans hL, fun o ho x hx => (hmem o ho x hx).trans hM⟩
  | .append _ _ _, ⟨hu, hl, hlen, hr⟩ =>
    ⟨hu.mono hM hL, LocalData.RoutesBoundedList.mono hM hL hl, hlen.trans hM, hr.mono hM hL⟩

theorem LocalData.RoutesBoundedList.mono {M M' L L' : ℕ} (hM : M ≤ M') (hL : L ≤ L') :
    ∀ {l : List LocalData}, LocalData.RoutesBoundedList M L l → LocalData.RoutesBoundedList M' L' l
  | [], _ => trivial
  | _ :: _, ⟨h1, h2⟩ => ⟨h1.mono hM hL, LocalData.RoutesBoundedList.mono hM hL h2⟩

end

theorem LocalData.routesBoundedList_ofFn {M L m : ℕ} {g : Fin m → LocalData}
    (hg : ∀ i, (g i).RoutesBounded M L) : LocalData.RoutesBoundedList M L (List.ofFn g) := by
  induction m with
  | zero => trivial
  | succ m ih =>
    rw [List.ofFn_succ]
    exact ⟨hg 0, ih fun i => hg i.succ⟩

mutual

theorem LocalData.compileWith_prefix (f : List ℕ → List CompactReg → CompactOp × List CompactReg)
    (hf : ∀ p prog, prog <+: (f p prog).2) :
    ∀ (d : LocalData) (prog : List CompactReg), prog <+: (d.compileWith f prog).2
  | .shrink _, prog => hf [] prog
  | .refresh _, prog => hf [] prog
  | .identity _ _, prog => hf [] prog
  | .rekey data _, prog =>
    data.compileWith_prefix (fun p => f (0 :: p)) (fun p q => hf (0 :: p) q) prog
  | .append upper lower _, prog =>
    (LocalData.compileWithList_prefix f hf lower 0 prog).trans
      (upper.compileWith_prefix (fun p => f (0 :: p)) (fun p q => hf (0 :: p) q) _)

theorem LocalData.compileWithList_prefix
    (f : List ℕ → List CompactReg → CompactOp × List CompactReg)
    (hf : ∀ p prog, prog <+: (f p prog).2) :
    ∀ (l : List LocalData) (i : ℕ) (prog : List CompactReg),
      prog <+: (LocalData.compileWithList f l i prog).2
  | [], _, prog => List.prefix_refl prog
  | data :: rest, i, prog =>
    (data.compileWith_prefix (fun p => f ((i + 1) :: p)) (fun p q => hf ((i + 1) :: p) q)
        prog).trans
      (LocalData.compileWithList_prefix f hf rest (i + 1) _)

end

mutual

theorem LocalData.compileWith_lengths (f : List ℕ → List CompactReg → CompactOp × List CompactReg)
    (C : ℕ) (hf : ∀ p prog, (f p prog).2.length ≤ prog.length + C) :
    ∀ (d : LocalData) (prog : List CompactReg),
      (d.compileWith f prog).1.length = d.opsCount ∧
      (d.compileWith f prog).2.length ≤ prog.length + d.leafCount * C
  | .shrink _, prog => ⟨rfl, by simpa [LocalData.leafCount, LocalData.compileWith] using hf [] prog⟩
  | .refresh _, prog =>
    ⟨rfl, by simpa [LocalData.leafCount, LocalData.compileWith] using hf [] prog⟩
  | .identity _ _, prog =>
    ⟨rfl, by simpa [LocalData.leafCount, LocalData.compileWith] using hf [] prog⟩
  | .rekey data _, prog => by
    have ih := data.compileWith_lengths (fun p => f (0 :: p)) C (fun p q => hf (0 :: p) q) prog
    refine ⟨by simp [LocalData.compileWith, LocalData.opsCount, ih.1], ih.2⟩
  | .append upper lower _, prog => by
    have il := LocalData.compileWithList_lengths f C hf lower 0 prog
    have iu := upper.compileWith_lengths (fun p => f (0 :: p)) C (fun p q => hf (0 :: p) q)
      (LocalData.compileWithList f lower 0 prog).2
    refine ⟨by simp [LocalData.compileWith, LocalData.opsCount, il.1, iu.1, Nat.add_assoc], ?_⟩
    rw [LocalData.leafCount, Nat.add_mul, ← Nat.add_assoc]
    exact iu.2.trans (Nat.add_le_add_right il.2 _)

theorem LocalData.compileWithList_lengths
    (f : List ℕ → List CompactReg → CompactOp × List CompactReg)
    (C : ℕ) (hf : ∀ p prog, (f p prog).2.length ≤ prog.length + C) :
    ∀ (l : List LocalData) (i : ℕ) (prog : List CompactReg),
      (LocalData.compileWithList f l i prog).1.length = LocalData.opsCountList l ∧
      (LocalData.compileWithList f l i prog).2.length ≤
        prog.length + LocalData.leafCountList l * C
  | [], _, prog => ⟨rfl, by simp [LocalData.compileWithList, LocalData.leafCountList]⟩
  | data :: rest, i, prog => by
    have i1 := data.compileWith_lengths (fun p => f ((i + 1) :: p)) C
      (fun p q => hf ((i + 1) :: p) q) prog
    have i2 := LocalData.compileWithList_lengths f C hf rest (i + 1)
      (data.compileWith (fun p => f ((i + 1) :: p)) prog).2
    refine ⟨by simp [LocalData.compileWithList, LocalData.opsCountList, i1.1, i2.1], ?_⟩
    rw [LocalData.leafCountList, Nat.add_mul, ← Nat.add_assoc]
    exact i2.2.trans (Nat.add_le_add_right i1.2 _)

end

mutual

theorem LocalData.compileWith_bounded {M L B_bits C : ℕ}
    (f : List ℕ → List CompactReg → CompactOp × List CompactReg)
    (hf_len : ∀ p prog, (f p prog).2.length ≤ prog.length + C)
    (hf_bd : ∀ p prog, (∀ g ∈ prog, g.Bounded M L B_bits) → prog.length + C ≤ M →
      (∀ g ∈ (f p prog).2, g.Bounded M L B_bits) ∧ (f p prog).1.Bounded M L) :
    ∀ (d : LocalData) (prog : List CompactReg),
      d.RoutesBounded M L →
      (∀ g ∈ prog, g.Bounded M L B_bits) →
      prog.length + d.leafCount * C ≤ M →
      (∀ g ∈ (d.compileWith f prog).2, g.Bounded M L B_bits) ∧
      (∀ op ∈ (d.compileWith f prog).1, op.Bounded M L)
  | .shrink _, prog, _, hp, hlen => by
    have h := hf_bd [] prog hp (by simpa [LocalData.leafCount] using hlen)
    exact ⟨h.1, List.forall_mem_singleton.mpr h.2⟩
  | .refresh _, prog, _, hp, hlen => by
    have h := hf_bd [] prog hp (by simpa [LocalData.leafCount] using hlen)
    exact ⟨h.1, List.forall_mem_singleton.mpr h.2⟩
  | .identity _ _, prog, _, hp, hlen => by
    have h := hf_bd [] prog hp (by simpa [LocalData.leafCount] using hlen)
    exact ⟨h.1, List.forall_mem_singleton.mpr h.2⟩
  | .rekey data route, prog, ⟨hd, hrL, hrM⟩, hp, hlen => by
    have ih := data.compileWith_bounded (fun p => f (0 :: p)) (fun p q => hf_len (0 :: p) q)
      (fun p q => hf_bd (0 :: p) q) prog hd hp hlen
    exact ⟨ih.1, List.forall_mem_append.mpr ⟨ih.2, List.forall_mem_singleton.mpr ⟨hrL, hrM⟩⟩⟩
  | .append upper lower route, prog, ⟨hu, hl, hlowM, hrt⟩, hp, hlen => by
    rw [LocalData.leafCount, Nat.add_mul, ← Nat.add_assoc] at hlen
    have hl_len := (LocalData.compileWithList_lengths f C hf_len lower 0 prog).2
    have il := LocalData.compileWithList_bounded f hf_len hf_bd lower 0 prog hl hp
      (Nat.le_of_add_right_le hlen)
    have iu := upper.compileWith_bounded (fun p => f (0 :: p)) (fun p q => hf_len (0 :: p) q)
      (fun p q => hf_bd (0 :: p) q) _ hu il.1 ((Nat.add_le_add_right hl_len _).trans hlen)
    exact ⟨iu.1, List.forall_mem_append.mpr
      ⟨List.forall_mem_append.mpr ⟨il.2, iu.2⟩, List.forall_mem_singleton.mpr ⟨hlowM, hrt⟩⟩⟩

theorem LocalData.compileWithList_bounded {M L B_bits C : ℕ}
    (f : List ℕ → List CompactReg → CompactOp × List CompactReg)
    (hf_len : ∀ p prog, (f p prog).2.length ≤ prog.length + C)
    (hf_bd : ∀ p prog, (∀ g ∈ prog, g.Bounded M L B_bits) → prog.length + C ≤ M →
      (∀ g ∈ (f p prog).2, g.Bounded M L B_bits) ∧ (f p prog).1.Bounded M L) :
    ∀ (l : List LocalData) (i : ℕ) (prog : List CompactReg),
      LocalData.RoutesBoundedList M L l →
      (∀ g ∈ prog, g.Bounded M L B_bits) →
      prog.length + LocalData.leafCountList l * C ≤ M →
      (∀ g ∈ (LocalData.compileWithList f l i prog).2, g.Bounded M L B_bits) ∧
      (∀ op ∈ (LocalData.compileWithList f l i prog).1, op.Bounded M L)
  | [], _, prog, _, hp, _ => ⟨hp, fun _ h => by cases h⟩
  | data :: rest, i, prog, ⟨h1, h2⟩, hp, hlen => by
    rw [LocalData.leafCountList, Nat.add_mul, ← Nat.add_assoc] at hlen
    have hd_len := (data.compileWith_lengths (fun p => f ((i + 1) :: p)) C
      (fun p q => hf_len ((i + 1) :: p) q) prog).2
    have i1 := data.compileWith_bounded (fun p => f ((i + 1) :: p))
      (fun p q => hf_len ((i + 1) :: p) q) (fun p q => hf_bd ((i + 1) :: p) q)
      prog h1 hp (Nat.le_of_add_right_le hlen)
    have i2 := LocalData.compileWithList_bounded f hf_len hf_bd rest (i + 1) _ h2 i1.1
      ((Nat.add_le_add_right hd_len _).trans hlen)
    exact ⟨i2.1, List.forall_mem_append.mpr ⟨i1.2, i2.2⟩⟩

end

/-- Every materialized `CompactOp` uses empty lookup keys, so `TOp.Yields` does not depend on the
register table passed to `TOp.step`. -/
theorem yields_compactOp_any_regs {cat : CompactCatalog} {bound : ℕ} {regs' regs₁ regs₂ : List ℕ}
    {op : CompactOp} {R : LocalRecipe}
    (h : (op.materialize cat bound regs').Yields regs₁ R) :
    (op.materialize cat bound regs').Yields regs₂ R := by
  intro stack
  cases op <;> simpa [CompactOp.materialize, TOp.step, keyOfRegs] using h stack

mutual

/-- **Direct stack-evaluation theorem for `LocalData.compileWith`**: when `d.skel = d'.skel` and
every compiled leaf yields the corresponding leaf recipe of `d'`, running the materialized
`CompactOp`s on `TOp.step []` pushes `d'.recipe` onto any stack. -/
theorem LocalData.evalOps_compileWith (cat : CompactCatalog) (bound : ℕ) (halo : List Bool)
    (f : List ℕ → List CompactReg → CompactOp × List CompactReg)
    (hf_pref : ∀ p q, q <+: (f p q).2) :
    ∀ (d d' : LocalData) (prog prog' : List CompactReg) (stack : List LocalRecipe),
      d.skel = d'.skel →
      (d.compileWith f prog).2 <+: prog' →
      (∀ p ℓ q, d'.leafAt p = some ℓ → prog <+: q → (f p q).2 <+: prog' →
        ((f p q).1.materialize cat bound (runCompactRegs bound halo prog')).Yields
          (runCompactRegs bound halo prog') ℓ.recipe) →
      ((d.compileWith f prog).1.map
          (CompactOp.materialize cat bound (runCompactRegs bound halo prog'))).foldl
        (TOp.step []) stack = d'.recipe :: stack
  | .shrink _, d', prog, prog', stack, hskel, hpref, hleaf => by
    rcases d' with d' | d' | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ <;>
      simp only [LocalData.skel, reduceCtorEq] at hskel
    simpa [LocalData.compileWith] using
      yields_compactOp_any_regs
        (hleaf [] (.shrink d') prog rfl (List.prefix_refl prog) hpref) stack
  | .refresh _, d', prog, prog', stack, hskel, hpref, hleaf => by
    rcases d' with d' | d' | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ <;>
      simp only [LocalData.skel, reduceCtorEq] at hskel
    simpa [LocalData.compileWith] using
      yields_compactOp_any_regs (hleaf [] (.refresh d') prog rfl (List.prefix_refl prog) hpref)
        stack
  | .identity _ _, d', prog, prog', stack, hskel, hpref, hleaf => by
    rcases d' with d' | d' | ⟨f', w'⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ <;>
      simp only [LocalData.skel, reduceCtorEq] at hskel
    simpa [LocalData.compileWith] using
      yields_compactOp_any_regs
        (hleaf [] (.identity f' w') prog rfl (List.prefix_refl prog) hpref) stack
  | .rekey data route, d', prog, prog', stack, hskel, hpref, hleaf => by
    rcases d' with _ | _ | ⟨_, _⟩ | ⟨data', route'⟩ | ⟨_, _, _⟩ <;>
      simp only [LocalData.skel, LocalData.rekey.injEq, reduceCtorEq] at hskel
    rcases hskel with ⟨hsk, rfl⟩
    dsimp only [LocalData.compileWith]
    rw [List.map_append, List.foldl_append]
    rw [data.evalOps_compileWith cat bound halo (fun p => f (0 :: p))
      (fun p q => hf_pref (0 :: p) q) data' prog prog' stack hsk hpref
      (fun p ℓ q hℓ hq hp => hleaf (0 :: p) ℓ q hℓ hq hp)]
    simp [CompactOp.materialize, TOp.step, LocalData.recipe]
  | .append upper lower route, d', prog, prog', stack, hskel, hpref, hleaf => by
    rcases d' with _ | _ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨upper', lower', route'⟩ <;>
      simp only [LocalData.skel, LocalData.append.injEq, reduceCtorEq] at hskel
    rcases hskel with ⟨hskU, hskL, rfl⟩
    have hlen : lower.length = lower'.length := by
      have := congrArg List.length hskL
      simpa only [LocalData.length_skelList] using this
    dsimp only [LocalData.compileWith] at hpref ⊢
    set lres := LocalData.compileWithList f lower 0 prog
    have hl_pref : prog <+: lres.2 := LocalData.compileWithList_prefix f hf_pref lower 0 prog
    have hu_pref : lres.2 <+: (upper.compileWith (fun p => f (0 :: p)) lres.2).2 :=
      upper.compileWith_prefix (fun p => f (0 :: p)) (fun p q => hf_pref (0 :: p) q) lres.2
    rw [List.map_append, List.map_append, List.foldl_append, List.foldl_append]
    rw [LocalData.evalOps_compileWithList cat bound halo f hf_pref lower lower' 0 prog prog' stack
      hskL (hu_pref.trans hpref) (fun i p ℓ q hℓ hq hp => by
        simp only [Nat.zero_add] at hp ⊢
        exact hleaf ((i + 1) :: p) ℓ q hℓ hq hp)]
    rw [upper.evalOps_compileWith cat bound halo (fun p => f (0 :: p))
      (fun p q => hf_pref (0 :: p) q) upper' lres.2 prog' _ hskU hpref
      (fun p ℓ q hℓ hq hp => hleaf (0 :: p) ℓ q hℓ (hl_pref.trans hq) hp)]
    simp only [List.map_cons, List.map_nil, CompactOp.materialize, List.foldl_cons, List.foldl_nil,
      TOp.step, List.headD_cons, List.tail_cons, LocalData.recipe]
    have hlenR : (lower'.reverse.map LocalData.recipe).length = lower.length := by
      simp [hlen]
    rw [← hlenR, List.take_left, List.drop_left, List.map_reverse, List.reverse_reverse,
      LocalData.recipes_eq_map]

theorem LocalData.evalOps_compileWithList (cat : CompactCatalog) (bound : ℕ) (halo : List Bool)
    (f : List ℕ → List CompactReg → CompactOp × List CompactReg)
    (hf_pref : ∀ p q, q <+: (f p q).2) :
    ∀ (l l' : List LocalData) (i : ℕ) (prog prog' : List CompactReg) (stack : List LocalRecipe),
      LocalData.skelList l = LocalData.skelList l' →
      (LocalData.compileWithList f l i prog).2 <+: prog' →
      (∀ j p ℓ q, LocalData.leafAtList l' j p = some ℓ → prog <+: q →
        (f ((i + j + 1) :: p) q).2 <+: prog' →
        ((f ((i + j + 1) :: p) q).1.materialize cat bound (runCompactRegs bound halo prog')).Yields
          (runCompactRegs bound halo prog') ℓ.recipe) →
      ((LocalData.compileWithList f l i prog).1.map
          (CompactOp.materialize cat bound (runCompactRegs bound halo prog'))).foldl
        (TOp.step []) stack =
        l'.reverse.map LocalData.recipe ++ stack
  | [], l', _, prog, _, stack, hskel, _, _ => by
    cases l' with
    | nil => rfl
    | cons _ _ => simp [LocalData.skelList] at hskel
  | data :: rest, l', i, prog, prog', stack, hskel, hpref, hleaf => by
    cases l' with
    | nil => simp [LocalData.skelList] at hskel
    | cons data' rest' =>
      simp only [LocalData.skelList, List.cons.injEq] at hskel
      rcases hskel with ⟨hsk1, hsk2⟩
      dsimp only [LocalData.compileWithList] at hpref ⊢
      set r1 := data.compileWith (fun p => f ((i + 1) :: p)) prog
      have h1_pref : prog <+: r1.2 :=
        data.compileWith_prefix (fun p => f ((i + 1) :: p)) (fun p q => hf_pref ((i + 1) :: p) q)
          prog
      have h2_pref : r1.2 <+: (LocalData.compileWithList f rest (i + 1) r1.2).2 :=
        LocalData.compileWithList_prefix f hf_pref rest (i + 1) r1.2
      rw [List.map_append, List.foldl_append]
      rw [data.evalOps_compileWith cat bound halo (fun p => f ((i + 1) :: p))
        (fun p q => hf_pref ((i + 1) :: p) q) data' prog prog' stack hsk1
        (h2_pref.trans hpref) (fun p ℓ q hℓ hq hp => hleaf 0 p ℓ q hℓ hq (by simpa using hp))]
      rw [LocalData.evalOps_compileWithList cat bound halo f hf_pref rest rest' (i + 1) r1.2 prog'
        (data'.recipe :: stack) hsk2 hpref (fun j p ℓ q hℓ hq hp => by
          have hidx : i + 1 + j + 1 = i + (j + 1) + 1 := by omega
          rw [hidx]
          exact hleaf (j + 1) p ℓ q hℓ (h1_pref.trans hq) (hidx ▸ hp))]
      simp [List.reverse_cons]

end

/-- Decoding a compact head produced by `LocalData.compileWith` (even with additional registers
appended after the compiled register program) recovers `d'.recipe`. -/
theorem LocalData.decodeCompactRecipe_of_compileWith (cat : CompactCatalog) (root : ℕ)
    (halo : List Bool) (f : List ℕ → List CompactReg → CompactOp × List CompactReg)
    (hf_pref : ∀ p q, q <+: (f p q).2)
    {d d' : LocalData} {prog prog' : List CompactReg}
    (hskel : d.skel = d'.skel)
    (hpref : (d.compileWith f prog).2 <+: prog')
    (hleaf : ∀ p ℓ q, d'.leafAt p = some ℓ → prog <+: q → (f p q).2 <+: prog' →
      ((f p q).1.materialize cat (root ^ 10) (runCompactRegs (root ^ 10) halo prog')).Yields
        (runCompactRegs (root ^ 10) halo prog') ℓ.recipe) :
    decodeCompactRecipe cat root (prog', (d.compileWith f prog).1) halo = d'.recipe := by
  unfold decodeCompactRecipe evalOps
  dsimp only
  rw [d.evalOps_compileWith cat (root ^ 10) halo f hf_pref d' prog prog' [] hskel hpref hleaf]
  rfl

theorem Bundle.ofHEq_prop {V E W F K : Type} [Finite V] [CommSemiring K]
    {src dst : E → V} {src' dst' : F → W} {N : WidthNetwork src dst K}
    {M M' : WidthNetwork src' dst' K} {place : V → W} {A : W → Type} {k : ℕ}
    {scalar : Fin k → K} (hM : M = M')
    {eval : PreparedContraction N M place A} {eval' : PreparedContraction N M' place A}
    (he : HEq eval eval') {v : W} {bank' : eval'.ScalarBank v scalar}
    (recOf : ∀ w : F → ℕ, ((e : F) → BitString (w e)) → List Bool)
    {lowerRec : {u : V // place u = v} → ((e : E) → BitString (N.width e)) → List Bool}
    (b : ∀ bank : eval.ScalarBank v scalar, Bundle eval v bank (recOf M.width) lowerRec)
    (P : LocalData → Prop) (hP : ∀ bank, P (b bank).data) :
    P (Bundle.ofHEq hM he recOf b (bank' := bank')).data := by
  subst hM
  cases he
  exact hP bank'

end Recipe

/-! ### Part 2: Halo quantity list and union length bounds -/

namespace BinaryLane

open PlacementTable.NativeBlock

theorem divisor_pos : ∀ js : List ℕ, 0 < divisor js
  | [] => Nat.zero_lt_one
  | _ :: js => Nat.mul_pos (by positivity) (divisor_pos js)

theorem length_arcNums {n d r : ℕ} (W : Set (Arc n d r)) : (arcNums W).length = W.ncard := by
  classical
  unfold arcNums
  rw [List.length_map, Finset.length_toList, Set.ncard_eq_toFinset_card']
  congr 1
  ext a
  simp

namespace ShrinkVertexHistory

theorem length_widthList_le {port suffix : ℕ} :
    ∀ {js : List ℕ} {n : ℕ}
      {A : Level n (2 ^ js.headD port) (laneBits port suffix js)}
      {C : Level (beforeRefresh js n) (2 ^ port) (port + suffix)}
      (hist : ShrinkVertexHistory port suffix js A C)
      (W : Set (Arc (beforeRefresh js n) (2 ^ port) (port + suffix)))
      (X : Set (Fin (beforeRefresh js n) × BitString (port + suffix))),
      (hist.widthList W X).length ≤ (js.length + 1) * shrinkFactor js * (W.ncard + X.ncard)
  | [], _, _, _, .nil _, W, X => by
    simp only [widthList, List.length_map, List.length_nil, shrinkFactor, Nat.zero_add, one_mul]
    rw [length_arcNums]
    exact Nat.le_add_right _ _
  | j :: js, _, _, _, .cons step rest, W, X => by
    simp only [widthList, List.length_append, List.length_map, length_arcNums, List.length_cons]
    have h1 := (ShrinkVertexHistory.cons step rest).ncard_need W X
    have h2 := rest.length_widthList_le W X
    have hsf : shrinkFactor js ≤ shrinkFactor (j :: js) := by
      rw [shrinkFactor_cons]
      exact (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans (Nat.le_add_left _ _)
    have htail := h2.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left (js.length + 1) hsf))
    rw [Nat.succ_mul (js.length + 1), Nat.add_mul _ (shrinkFactor (j :: js)), Nat.add_comm]
    exact Nat.add_le_add htail h1

end ShrinkVertexHistory

namespace BlockTables

variable {K D : Type} [Field K] [Fintype K] [Fintype D] [DecidableEq D] {T : BlockTables K D}

/-- Explicit `n`-free and `W`-free upper bound on `(history.quantities v e ∅ {x}).length`. -/
def qtyListLenBound (T : BlockTables K D) (k : ℕ) : ℕ :=
  (8 + 2 ^ T.port * Fintype.card D) *
      (k * blockRowFactor T.port T.degrees * T.iterationFactor ^ k) +
    (k + 1) * (T.degrees.length + 1) * T.iterationFactor ^ k

/-- Explicit `n`-free upper bound on `unionLength v e L Wd x` (linear in `stageBits T Wd`). -/
def unionLengthBound (T : BlockTables K D) (k Wd : ℕ) : ℕ :=
  2 ^ (k * T.degrees.length) *
    (k * blockRowFactor T.port T.degrees * T.iterationFactor ^ k *
      (8 + 2 ^ T.port * Fintype.card D) * (stageBits T Wd + k * growthBits T))

omit [Fintype K] in
theorem VertexIteration.length_wordList_le (v : T.Valid) (e : D ≃ Fin (Fintype.card D)) {r : ℕ} :
    ∀ {k n : ℕ} {L : Level n T.degree (T.inputLanes r k)}
      {F : Level (T.outputBases k n) T.degree r}
      (history : VertexIteration T r k L F)
      (W : Set (Arc (T.outputBases k n) T.degree r))
      (X : Set (Fin (T.outputBases k n) × BitString r)),
      (history.wordList v e W X).length ≤
        (8 + 2 ^ T.port * Fintype.card D) * history.readCount W X
  | 0, _, _, _, .nil _, _, _ => Nat.zero_le _
  | k + 1, _, _, _, .cons block rest, W, X => by
    classical
    change (((Finset.univ.filter (· ∈ blockWords v e block (rest.need W X)
        {y | rest.place y ∈ X})).toList.map Sum.inl : List (Fin _ ⊕ _)) ++
        (rest.wordList v e W X).map Sum.inr).length ≤
      (8 + 2 ^ T.port * Fintype.card D) *
        (block.readCount (rest.need W X) {y | rest.place y ∈ X} + rest.readCount W X)
    rw [List.length_append, List.length_map, List.length_map, Finset.length_toList, Nat.mul_add]
    refine Nat.add_le_add ?_ (rest.length_wordList_le v e W X)
    have hcard : (Finset.univ.filter (· ∈ blockWords v e block (rest.need W X)
        {y | rest.place y ∈ X})).card =
        (blockWords v e block (rest.need W X) {y | rest.place y ∈ X}).ncard := by
      rw [Set.ncard_eq_toFinset_card']
      congr 1
      ext a
      simp
    rw [hcard]
    exact ncard_blockWords_le v e block _ _

omit [Fintype K] in
theorem VertexIteration.length_widthList_le (v : T.Valid) {r : ℕ} :
    ∀ {k n : ℕ} {L : Level n T.degree (T.inputLanes r k)}
      {F : Level (T.outputBases k n) T.degree r}
      (history : VertexIteration T r k L F)
      (W : Set (Arc (T.outputBases k n) T.degree r))
      (X : Set (Fin (T.outputBases k n) × BitString r)),
      (history.widthList W X).length ≤
        (k + 1) * (T.degrees.length + 1) * T.iterationFactor ^ k * (W.ncard + X.ncard)
  | 0, _, _, _, .nil _, W, X => by
    change ((arcNums W).map (HaloQuantity.width 0 0)).length ≤ _
    rw [List.length_map, length_arcNums, Nat.zero_add, pow_zero, one_mul, Nat.mul_one]
    exact (Nat.le_add_right W.ncard X.ncard).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  | k + 1, _, _, _, .cons block rest, W, X => by
    change ((block.shrinking.widthList (block.midArcs (rest.need W X) {y | rest.place y ∈ X})
        (block.midPositions {y | rest.place y ∈ X})).map
          (fun p : ℕ × ℕ => HaloQuantity.width 0 p.1 p.2) ++
        (rest.widthList W X).map HaloQuantity.lift).length ≤ _
    rw [List.length_append, List.length_map, List.length_map]
    let needed := rest.need W X
    let positions := {y | rest.place y ∈ X}
    have hsh := block.shrinking.length_widthList_le
      (block.midArcs needed positions) (block.midPositions positions)
    have hmid : (block.midArcs needed positions).ncard + (block.midPositions positions).ncard ≤
        (2 * (2 ^ T.port) ^ 2 + 1) * (needed.ncard + positions.ncard) := by
      rw [Nat.add_mul, Nat.one_mul]
      exact Nat.add_le_add (block.ncard_midArcs needed positions)
        ((block.ncard_midPositions positions).trans (Nat.le_add_left ..))
    have hW := rest.ncard_need W X
    have hX : {y | rest.place y ∈ X}.ncard ≤ T.iterationFactor ^ k * (W.ncard + X.ncard) :=
      (HaloCount.ncard_preimage_le rest.place X _ fun y => by
          rw [HaloCount.ncard_fiber_eq, rest.card_fiber]).trans
        (Nat.mul_le_mul (Nat.pow_le_pow_left T.divisor_le_iterationFactor _)
          (Nat.le_add_left _ _))
    have hsh' : (block.shrinking.widthList (block.midArcs needed positions)
        (block.midPositions positions)).length ≤
        (T.degrees.length + 1) * T.iterationFactor ^ (k + 1) * (W.ncard + X.ncard) := by
      calc _ ≤ (T.degrees.length + 1) * shrinkFactor T.degrees *
              ((2 * (2 ^ T.port) ^ 2 + 1) *
                (T.iterationFactor ^ k * (W.ncard + X.ncard) +
                  T.iterationFactor ^ k * (W.ncard + X.ncard))) :=
            hsh.trans (Nat.mul_le_mul_left _ (hmid.trans (Nat.mul_le_mul_left _
              (Nat.add_le_add hW hX))))
        _ = (T.degrees.length + 1) * (2 * blockFactor T.port T.degrees) *
              T.iterationFactor ^ k * (W.ncard + X.ncard) := by
            unfold blockFactor; ring
        _ ≤ (T.degrees.length + 1) * T.iterationFactor * T.iterationFactor ^ k *
              (W.ncard + X.ncard) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
              T.two_mul_blockFactor_le))
        _ = (T.degrees.length + 1) * T.iterationFactor ^ (k + 1) * (W.ncard + X.ncard) := by ring
    have hrest := rest.length_widthList_le v W X
    have hinc : T.iterationFactor ^ k ≤ T.iterationFactor ^ (k + 1) :=
      Nat.pow_le_pow_right ((Nat.le_succ 1).trans T.two_le_iterationFactor) (Nat.le_succ k)
    have htail := hrest.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hinc))
    rw [Nat.succ_mul (k + 1), Nat.add_mul _ (T.degrees.length + 1),
      Nat.add_mul _ ((T.degrees.length + 1) * _), Nat.add_comm]
    exact Nat.add_le_add htail hsh'

omit [Fintype K] in
theorem VertexIteration.length_quantities_le (v : T.Valid) (e : D ≃ Fin (Fintype.card D))
    {r k n : ℕ} {L : Level n T.degree (T.inputLanes r k)}
    {F : Level (T.outputBases k n) T.degree r}
    (history : VertexIteration T r k L F) (x : Fin (T.outputBases k n) × BitString r) :
    (history.quantities v e ∅ {x}).length ≤ qtyListLenBound T k := by
  unfold VertexIteration.quantities qtyListLenBound
  rw [List.length_mergeSort, List.length_append, List.length_map]
  have hw := history.length_wordList_le v e ∅ {x}
  have hr := history.readCount_le ∅ {x}
  have hwid := history.length_widthList_le v ∅ {x}
  rw [Set.ncard_empty, Set.ncard_singleton, Nat.zero_add, Nat.mul_one] at hr hwid
  exact Nat.add_le_add (hw.trans (Nat.mul_le_mul_left _ hr)) hwid

omit [Fintype K] in
theorem unionLength_le (v : T.Valid) (e : D ≃ Fin (Fintype.card D)) {r k n Wd : ℕ}
    (L : Level n T.degree (T.inputLanes r k)) (x : Fin (T.outputBases k n) × BitString r) :
    unionLength v e L Wd x ≤ unionLengthBound T k Wd := by
  unfold unionLength unionHalo unionLengthBound
  refine Finset.card_biUnion_le.trans ?_
  have hterm : ∀ f : Fin k → Fin T.degrees.length → Bool,
      (haloOfLayouts v e L Wd x (layoutList f)).card ≤
        k * blockRowFactor T.port T.degrees * T.iterationFactor ^ k *
          (8 + 2 ^ T.port * Fintype.card D) * (stageBits T Wd + k * growthBits T) := fun f => by
    unfold haloOfLayouts
    split
    · exact VertexIteration.card_haloGuessBits_le v e _ Wd x
    · exact Nat.zero_le _
  calc ∑ f : Fin k → Fin T.degrees.length → Bool,
          (haloOfLayouts v e L Wd x (layoutList f)).card
      ≤ ∑ _ : Fin k → Fin T.degrees.length → Bool,
          (k * blockRowFactor T.port T.degrees * T.iterationFactor ^ k *
            (8 + 2 ^ T.port * Fintype.card D) * (stageBits T Wd + k * growthBits T)) :=
        Finset.sum_le_sum fun f _ => hterm f
    _ = 2 ^ (k * T.degrees.length) * _ := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_pi]
        simp only [Fintype.card_pi, Fintype.card_bool, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin, ← pow_mul, Nat.mul_comm]

end BlockTables

/-! ### Part 3: Stage order and record family cardinality bounds -/

private theorem card_fin_of_equiv {α : Type*} {m : ℕ} (e : α ≃ Fin m) : m = Nat.card α := by
  rw [← Nat.card_fin m, ← Nat.card_congr e]

-- Private wires, local maps and tie ends all restrict pairs of indices by an incidence condition.
private theorem card_sigma_subtype_le {α β : Type} [Finite α] [Finite β] (P : α → β → Prop) :
    Nat.card ((a : α) × {b : β // P a b}) ≤ Nat.card α * Nat.card β := by
  rw [← Nat.card_congr (Equiv.subtypeProdEquivSigmaSubtype P), ← Nat.card_prod]
  exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective

namespace ShrinkVertexStep

variable {n j r out : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
  {B : Level (n * 2 ^ tagBits (2 ^ j)) out r} (step : ShrinkVertexStep A B)

theorem card_localSite_le (v : Fin (n * 2 ^ tagBits (2 ^ j)) × BitString r) :
    Nat.card (step.geometry.LocalSite step.layout (step.outputNumbering.nodes.symm v)) ≤
      3 * roleCount j := by
  let y := step.outputNumbering.nodes.symm v
  let P := fun s m => step.geometry.roleSite step.layout m s = y
  have e : step.geometry.LocalSite step.layout y ≃
      {p : SixPartyLayout.Site × step.geometry.Motif // P p.1 p.2} :=
    (Equiv.prodComm _ _).subtypeEquiv fun _ => Iff.rfl
  rw [Nat.card_congr (e.trans (Equiv.subtypeProdEquivSigmaSubtype P)), Nat.card_sigma]
  have hc : Fintype.card SixPartyLayout.Site = 3 := by decide
  simp only [P, step.geometry.card_roleSite, Finset.sum_const, Finset.card_univ, hc, smul_eq_mul]
  exact le_rfl

/-- Uniform structural bounds on any `ShrinkOrders` at a step `(j, out)`. -/
theorem shrinkOrders_bounds (v : Fin (n * 2 ^ tagBits (2 ^ j)) × BitString r)
    (O : step.ShrinkOrders v) :
    O.ownerCount = fiberCount j ∧
    O.privCount ≤ 8 * (3 * roleCount j) ∧
    O.mapCount ≤ 6 * (3 * roleCount j) ∧
    (∀ p, O.incCount p ≤ 8) ∧
    O.count ≤ shrinkRecordBound (2 ^ j) out := by
  have hsite := step.card_localSite_le v
  have hsup : Nat.card Supply = 8 := by rw [Nat.card_eq_fintype_card]; decide
  have hpar : Nat.card Party = 6 := by rw [Nat.card_eq_fintype_card]; decide
  refine ⟨(card_fin_of_equiv O.owners).trans (step.card_fiber v), ?_, ?_, ?_, ?_⟩
  · rw [card_fin_of_equiv O.privOrder]
    refine (card_sigma_subtype_le _).trans ?_
    rw [Nat.mul_comm, hsup]
    exact Nat.mul_le_mul_left _ hsite
  · rw [card_fin_of_equiv O.mapOrder]
    refine (card_sigma_subtype_le _).trans ?_
    rw [Nat.mul_comm, hpar]
    exact Nat.mul_le_mul_left _ hsite
  · intro p
    rw [card_fin_of_equiv (O.inc p).symm, ← hsup]
    exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  · rw [card_fin_of_equiv O.order]
    exact step.card_records_le v

end ShrinkVertexStep

namespace RefreshNumbering

/-- Uniform structural bounds on any `RefreshOrders` for `T`. -/
theorem refreshOrders_bounds {K D : Type} [Field K] [Fintype D] [DecidableEq D]
    (T : BlockTables K D) (v_valid : T.Valid)
    {n r : ℕ} (v : Fin (n * 2 ^ T.port) × BitString r)
    (O : RefreshOrders T.graph (T.degree - (1 + Fintype.card D)) v) :
    O.count = refreshRecordCount (2 ^ T.port) T.degree (Fintype.card D) ∧
    O.dirCount = Fintype.card D ∧
    O.incCount ≤ 2 ^ T.port * Fintype.card D ∧
    O.tieCount ≤ 4 * (2 ^ T.port) ^ 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact Fin.equiv_iff_eq.mp ⟨O.order.symm.trans
      (T.graph.refreshRecordOrder _ (v_valid.loopless _) T.slots (Fintype.equivFin D))⟩
  · rw [card_fin_of_equiv O.dirs, Nat.card_eq_fintype_card]
  · rw [card_fin_of_equiv O.inc.symm]
    refine (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective).trans ?_
    rw [Nat.card_prod, Nat.card_fin, Nat.card_eq_fintype_card]
  · rw [card_fin_of_equiv O.ties.symm]
    refine (card_sigma_subtype_le _).trans (le_of_eq ?_)
    simp only [RefreshTie, Nat.card_prod, Nat.card_fin]
    ring

end RefreshNumbering

/-! ### Record family cardinality along shrinking, block, and iterated histories -/

/-- Per-block record amplification factor depending only on `T`. -/
def BlockTables.blockRecordFactor {K D : Type} [Field K] [Fintype D] (T : BlockTables K D) : ℕ :=
  (refreshRecordCount (2 ^ T.port) T.degree (Fintype.card D) + 1) *
    prefixRecordFactor T.port T.degrees

theorem BlockTables.one_le_blockRecordFactor {K D : Type} [Field K] [Fintype D]
    (T : BlockTables K D) : 1 ≤ T.blockRecordFactor :=
  Nat.mul_pos (Nat.succ_pos _) (prefixRecordFactor_pos _ _)

theorem ShrinkVertexStep.card_terminalRecords {n j r out : ℕ}
    {A : Level n (2 ^ j) (shrinkBits j r)} {B : Level (n * 2 ^ tagBits (2 ^ j)) out r}
    (step : ShrinkVertexStep A B) (old : RecordFamily (NumberedPosition n (shrinkBits j r)))
    (v : NumberedPosition (n * 2 ^ tagBits (2 ^ j)) r) :
    (step.terminalRecords old).card v = step.recordCost old.card v := by
  classical
  let _ : ∀ u : {u // step.place u = v}, Finite (old.Address u.val) := fun u => old.finite u.val
  unfold RecordFamily.card ShrinkVertexStep.terminalRecords ShrinkVertexStep.recordCost
  dsimp only
  rw [Nat.card_sum, Nat.card_sigma]

theorem ShrinkVertexHistory.card_terminalRecords {port r : ℕ} :
    ∀ {js : List ℕ} {n : ℕ}
      {A : Level n (2 ^ js.headD port) (laneBits port r js)}
      {F : Level (beforeRefresh js n) (2 ^ port) (port + r)}
      (hist : ShrinkVertexHistory port r js A F)
      (old : RecordFamily (NumberedPosition n (laneBits port r js)))
      (v : NumberedPosition (beforeRefresh js n) (port + r)),
      (hist.terminalRecords old).card v = hist.recordCost old.card v
  | [], _, _, _, .nil _, _, _ => rfl
  | _ :: _, _, _, _, .cons step rest, old, v => by
    change (rest.terminalRecords (step.terminalRecords old)).card v =
      rest.recordCost (step.recordCost old.card) v
    rw [ShrinkVertexHistory.card_terminalRecords rest (step.terminalRecords old) v]
    congr 1
    funext w
    exact step.card_terminalRecords old w

theorem BlockVertexHistory.card_terminalRecords {D : Type} [Fintype D] {port d₀ pad r n : ℕ}
    {ports : RotationMap (Fin (2 ^ port)) D} {hn : 2 ≤ 2 ^ port}
    {nl : ∀ j i, ports.neighbor j i ≠ j} {slots : Slot D pad ≃ Fin d₀} {js : List ℕ}
    {A : Level n (2 ^ js.headD port) (laneBits port r js)}
    {F : Level (beforeRefresh js n * 2 ^ port) d₀ r}
    (hist : BlockVertexHistory ports hn nl slots js A F)
    (old : RecordFamily (NumberedPosition n (laneBits port r js)))
    (v : NumberedPosition (beforeRefresh js n * 2 ^ port) r) :
    (hist.terminalRecords old).card v = hist.recordCost old.card v := by
  classical
  let place := RefreshNumbering.vertices hist.middle ports hn nl slots
  let _ : Finite ((hist.shrinking.terminalRecords old).Address (place.symm v)) :=
    (hist.shrinking.terminalRecords old).finite _
  unfold RecordFamily.card BlockVertexHistory.terminalRecords BlockVertexHistory.recordCost
  dsimp only
  rw [Nat.card_sum]
  exact congrArg (Nat.card (ports.RefreshRecord pad (finProdFinEquiv.symm v.1).2) + ·)
    (hist.shrinking.card_terminalRecords old (place.symm v))

theorem BlockTables.VertexIteration.card_terminalRecords_le {K D : Type} [Field K] [Fintype D]
    [DecidableEq D] {T : BlockTables K D} {v : T.Valid} {r : ℕ} :
    ∀ {k n : ℕ} {L : Level n T.degree (T.inputLanes r k)}
      {F : Level (T.outputBases k n) T.degree r}
      (history : VertexIteration T r k L F)
      (old : RecordFamily (NumberedPosition n (T.inputLanes r k))) {a : ℕ},
      0 < a → (∀ u, old.card u ≤ a) →
      ∀ x, (history.terminalRecords old).card x ≤ T.blockRecordFactor ^ k * a
  | 0, _, _, _, .nil _, old, a, _, ha, x => by
    change old.card x ≤ T.blockRecordFactor ^ 0 * a
    rw [pow_zero, one_mul]
    exact ha x
  | k + 1, _, _, _, .cons block rest, old, a, ha, hold, x => by
    have hblk : ∀ u, (block.terminalRecords old).card u ≤ T.blockRecordFactor * a := fun u => by
      rw [BlockVertexHistory.card_terminalRecords block old u]
      exact BlockVertexHistory.recordCost_le block old.card ha hold u
    have hpos : 0 < T.blockRecordFactor * a := Nat.mul_pos T.one_le_blockRecordFactor ha
    have ih := BlockTables.VertexIteration.card_terminalRecords_le (v := v) rest
      (block.terminalRecords old) hpos hblk x
    change (rest.terminalRecords (block.terminalRecords old)).card x ≤ _
    calc _ ≤ T.blockRecordFactor ^ k * (T.blockRecordFactor * a) := ih
      _ = T.blockRecordFactor ^ (k + 1) * a := by ring

/-! ### Part 4: Bundle `leafCount`, `opsCount`, and `RoutesBounded` -/

namespace Recipe

theorem Bundle.rekey_routesBounded {V E W F K : Type} [Finite V] [CommSemiring K]
    {src dst : E → V} {src' dst' : F → W} {N : WidthNetwork src dst K}
    {M : WidthNetwork src' dst' K} {place : V → W} {A A' : W → Type} {k : ℕ}
    {scalar : Fin k → K} {eval : PreparedContraction N M place A}
    (key : ∀ v, A v → A' v) (decode : ∀ v, A' v → Option (A v)) {v : W}
    {bank : (eval.rekey key decode).ScalarBank v scalar}
    {recOf : ((e : F) → BitString (M.width e)) → List Bool}
    {lowerRec : {u : V // place u = v} → ((e : E) → BitString (N.width e)) → List Bool}
    {c M_bd L_bd : ℕ} (order' : A' v ≃ Fin c) (inner : Bundle eval v bank.unrekey recOf lowerRec)
    (hin : inner.data.RoutesBounded M_bd L_bd) (hcL : c ≤ L_bd)
    (hinnerM : inner.data.recipe.fields.length ≤ M_bd) :
    (Bundle.rekey key decode order' inner).data.RoutesBounded M_bd L_bd := by
  refine ⟨hin, by simp [hcL], fun o ho x hx => ?_⟩
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ho
  cases hd : decode v (order'.symm i) with
  | none => simp [hd] at hx
  | some a =>
    simp only [hd, Option.map_some, Option.some.injEq] at hx
    subst hx
    exact (inner.order a).isLt.le.trans hinnerM

section Append

variable {V E W F U H K : Type} [Finite V] [Finite W] [CommSemiring K]
    {src dst : E → V} {src' dst' : F → W} {src'' dst'' : H → U}
    {N : WidthNetwork src dst K} {M : WidthNetwork src' dst' K}
    {T : WidthNetwork src'' dst'' K} {first : V → W} {last : W → U}
    {A : W → Type} {B : U → Type} {k : ℕ} {scalar : Fin k → K}
    {a : PreparedContraction N M first A} {b : PreparedContraction M T last B}
    {earlierKey : ∀ v (mid : {z // last z = v}), A mid.val → B v}
    {decode : ∀ v, B v → Option ((mid : {z // last z = v}) × A mid.val)} {v : U}
    {recOf : ((e : H) → BitString (T.width e)) → List Bool}
    {lowerB : {z // last z = v} → ((e : F) → BitString (M.width e)) → List Bool}
    {lowerA : ∀ mid : {z // last z = v}, {u : V // first u = mid.val} →
      ((e : E) → BitString (N.width e)) → List Bool}
    (bank : (a.append b earlierKey decode).ScalarBank v scalar)
    (ub : Bundle b v bank.upper recOf lowerB)
    (lb : ∀ mid, Bundle a mid.val (bank.lower mid) (lowerB mid) (lowerA mid))

/-- Appending accounts for each lower tree once, the upper tree, and one append operation. -/
theorem Bundle.append_counts {n ul uo ll lo : ℕ} (hn : ub.data.recipe.oldOut.length = n)
    (hu : ub.data.leafCount ≤ ul) (ho : ub.data.opsCount ≤ uo)
    (hl : ∀ mid, (lb mid).data.leafCount ≤ ll ∧ (lb mid).data.opsCount ≤ lo) :
    (Bundle.append bank ub lb).data.leafCount ≤ n * ll + ul ∧
      (Bundle.append bank ub lb).data.opsCount ≤ n * lo + uo + 1 := by
  dsimp only [Bundle.append, Bundle.lowers, LocalData.leafCount, LocalData.opsCount]
  rw [LocalData.leafCountList_ofFn, LocalData.opsCountList_ofFn]
  refine ⟨Nat.add_le_add ?_ hu, Nat.add_le_add_right (Nat.add_le_add ?_ ho) 1⟩
  · simpa [hn] using Finset.sum_le_sum (s := Finset.univ)
      (fun i _ => (hl (ub.owners.symm i)).1)
  · simpa [hn] using Finset.sum_le_sum (s := Finset.univ)
      (fun i _ => (hl (ub.owners.symm i)).2)

/-- When the lower bundles have a common number of owners, the total is a product. -/
theorem Bundle.sum_lowerCounts {n m : ℕ} (hn : ub.data.recipe.oldOut.length = n)
    (hm : ∀ mid, (lb mid).data.recipe.oldOut.length = m) :
    (∑ i, Bundle.lowerCounts bank ub lb i) = n * m := by
  have hcnt (i : Fin ub.data.recipe.oldOut.length) : Bundle.lowerCounts bank ub lb i = m := by
    unfold Bundle.lowerCounts Bundle.lowers
    rw [lowerAt_recipes_ofFn, hm]
  simp [hcnt, hn]

theorem Bundle.append_routesBounded
    {M_bd L_bd : ℕ}
    (hu : ub.data.RoutesBounded M_bd L_bd)
    (hl : ∀ mid, (lb mid).data.RoutesBounded M_bd L_bd)
    (huF : ub.data.recipe.fields.length ≤ min M_bd L_bd)
    (huO : ub.data.recipe.oldOut.length ≤ M_bd)
    (hlF : ∀ mid, (lb mid).data.recipe.fields.length ≤ M_bd)
    (hlO : ∀ mid, (lb mid).data.recipe.oldOut.length ≤ M_bd)
    (htotO : (∑ i : Fin ub.data.recipe.oldOut.length,
        Bundle.lowerCounts bank ub lb i) ≤ L_bd) :
    (Bundle.append bank ub lb).data.RoutesBounded M_bd L_bd := by
  refine ⟨hu, LocalData.routesBoundedList_ofFn fun i => hl _,
    by simp [Bundle.lowers, huO], ?_⟩
  refine ⟨by simp [Bundle.appendRoute, huF.trans (min_le_right ..)], fun x hx => ?_,
    by simp [Bundle.appendRoute, htotO], fun p hp => ?_⟩
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    cases hd : decode v (ub.order.symm i) with
    | none =>
      simp only [Option.elim_none]
      exact i.isLt.le.trans (huF.trans (min_le_left ..))
    | some p =>
      simp only [Option.elim_some]
      exact ⟨(ub.owners p.1).isLt.le.trans huO, ((lb p.1).order p.2).isLt.le.trans (hlF p.1)⟩
  · obtain ⟨k', rfl⟩ := List.mem_ofFn.mp hp
    set q := finSigmaFinEquiv.symm k'
    refine ⟨q.1.isLt.le.trans huO, ?_⟩
    have hq2 : q.2.val ≤ Bundle.lowerCounts bank ub lb q.1 := q.2.isLt.le
    have hcnt : Bundle.lowerCounts bank ub lb q.1 =
        (lb (ub.owners.symm q.1)).data.recipe.oldOut.length := by
      unfold Bundle.lowerCounts Bundle.lowers
      rw [lowerAt_recipes_ofFn]
    exact hq2.trans (hcnt.le.trans (hlO _))

-- For uniform fibers, the same cardinality product bounds the route length, the upper
-- arity and every lower arity. The field counts come directly from the address families.
private theorem Bundle.append_bounds {M_bd L_bd n m ul uo ll lo : ℕ}
    (hn : Nat.card {z // last z = v} = n)
    (hm : ∀ mid : {z // last z = v}, Nat.card {u // first u = mid.val} = m)
    (hnpos : 0 < n) (hmpos : 0 < m) (htot : n * m ≤ min M_bd L_bd)
    (huF : Nat.card (B v) ≤ min M_bd L_bd)
    (hlF : ∀ mid : {z // last z = v}, Nat.card (A mid.val) ≤ M_bd)
    (hu : ub.data.leafCount ≤ ul ∧ ub.data.opsCount ≤ uo ∧ ub.data.RoutesBounded M_bd L_bd)
    (hl : ∀ mid, (lb mid).data.leafCount ≤ ll ∧ (lb mid).data.opsCount ≤ lo ∧
      (lb mid).data.RoutesBounded M_bd L_bd) :
    (Bundle.append bank ub lb).data.leafCount ≤ n * ll + ul ∧
    (Bundle.append bank ub lb).data.opsCount ≤ n * lo + uo + 1 ∧
    (Bundle.append bank ub lb).data.RoutesBounded M_bd L_bd := by
  have upper := (card_fin_of_equiv ub.owners).trans hn
  have lower (mid) := (card_fin_of_equiv (lb mid).owners).trans (hm mid)
  have counts := Bundle.append_counts bank ub lb upper hu.1 hu.2.1
    (ll := ll) (lo := lo) fun mid => ⟨(hl mid).1, (hl mid).2.1⟩
  have size := htot.trans (min_le_left ..)
  refine ⟨counts.1, counts.2, Bundle.append_routesBounded bank ub lb hu.2.2
    (fun mid => (hl mid).2.2) ((card_fin_of_equiv ub.order).le.trans huF)
    (upper.le.trans ((Nat.le_mul_of_pos_right _ hmpos).trans size))
    (fun mid => (card_fin_of_equiv (lb mid).order).le.trans (hlF mid))
    (fun mid => (lower mid).le.trans ((Nat.le_mul_of_pos_left _ hnpos).trans size)) ?_⟩
  rw [Bundle.sum_lowerCounts bank ub lb upper lower]
  exact htot.trans (min_le_right ..)

end Append

theorem Bundle.ofHEq_prop {V E W F K : Type} [Finite V] [CommSemiring K]
    {src dst : E → V} {src' dst' : F → W} {N : WidthNetwork src dst K}
    {M M' : WidthNetwork src' dst' K} {place : V → W} {A : W → Type} {k : ℕ}
    {scalar : Fin k → K} (hM : M = M')
    {eval : PreparedContraction N M place A} {eval' : PreparedContraction N M' place A}
    (he : HEq eval eval') {v : W} {bank' : eval'.ScalarBank v scalar}
    (recOf : ∀ w : F → ℕ, ((e : F) → BitString (w e)) → List Bool)
    {lowerRec : {u : V // place u = v} → ((e : E) → BitString (N.width e)) → List Bool}
    (b : ∀ bank : eval.ScalarBank v scalar, Bundle eval v bank (recOf M.width) lowerRec)
    (P : LocalData → Prop) (hP : ∀ bank, P (b bank).data) :
    P (Bundle.ofHEq hM he recOf b (bank' := bank')).data := by
  subst hM
  cases he
  exact hP bank'

end Recipe

/-- Upper bound on the number of leaves in a `SelectedShrinks.bundle`. -/
def shrinkLeafCountBound : List ℕ → ℕ
  | [] => 1
  | _ :: js => divisor js + shrinkLeafCountBound js

/-- Upper bound on the number of ops in a `SelectedShrinks.bundle`. -/
def shrinkOpsCountBound : List ℕ → ℕ
  | [] => 1
  | _ :: js => 2 * divisor js + shrinkOpsCountBound js + 1

theorem NativeOwnerSchedule.SelectedShrinks.bundle_bounds {K : Type} [Field K] {S : ShrinkGrid K}
    {port suffix k : ℕ} {scalar : Fin k → K} (orders : StageOrders) :
    ∀ {js : List ℕ} {n : ℕ}
      {A : Level n (2 ^ js.headD port) (laneBits port suffix js)}
      {C : Level (beforeRefresh js n) (2 ^ port) (port + suffix)}
      {hist : ShrinkVertexHistory port suffix js A C} {N : A.Network K} {M : C.Network K}
      {words : PayloadTape (guessRows port suffix js n)}
      (sel : NativeOwnerSchedule.SelectedShrinks S port suffix hist N M words)
      (old : RecordFamily (NumberedPosition n (laneBits port suffix js)))
      (ord : AddrOrder old)
      (v : NumberedPosition (beforeRefresh js n) (port + suffix))
      (bank : (sel.prepared old).ScalarBank v scalar)
      {a M_bd L_bd : ℕ},
      0 < a → (∀ u, old.card u ≤ a) →
      prefixRecordFactor port js * a ≤ min M_bd L_bd →
      divisor js ≤ min M_bd L_bd →
      (sel.bundle orders old ord v bank).data.leafCount ≤ shrinkLeafCountBound js ∧
      (sel.bundle orders old ord v bank).data.opsCount ≤ shrinkOpsCountBound js ∧
      (sel.bundle orders old ord v bank).data.RoutesBounded M_bd L_bd
  | [], _, _, _, _, _, _, _, .nil .., _, _, _, _, _, _, _, _, _, _, _ =>
    ⟨le_rfl, le_rfl, trivial⟩
  | j :: js, n, A, C, .cons step rest, N, M, words,
      .cons term horder hlay grid hst later, old, ord, v, bank, a, M_bd, L_bd,
      ha, hold, hrec, hdiv => by
    rw [prefixRecordFactor, Nat.mul_assoc] at hrec
    have hstep : stepRecordFactor (2 ^ j) (2 ^ js.headD port) * a ≤ min M_bd L_bd :=
      (Nat.le_mul_of_pos_left _ (prefixRecordFactor_pos _ _)).trans hrec
    have hpos : 0 < stepRecordFactor (2 ^ j) (2 ^ js.headD port) * a :=
      Nat.mul_pos (by unfold stepRecordFactor; positivity) ha
    have hnext_card (u) := (step.card_terminalRecords old u).le.trans
      (step.recordCost_le old.card ha hold u)
    have hfiber : 0 < fiberCount j := Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _)
    have hdiv_js : divisor js ≤ min M_bd L_bd := (Nat.le_mul_of_pos_left _ hfiber).trans hdiv
    let earlier := step.addrOrder (orders.shrink step) ord
    let ub := later.bundle orders (step.terminalRecords old) earlier v bank.upper
    have ih := NativeOwnerSchedule.SelectedShrinks.bundle_bounds (scalar := scalar) orders later
      (step.terminalRecords old) earlier v bank.upper hpos hnext_card hrec hdiv_js
    have hub_fld := (rest.card_terminalRecords (step.terminalRecords old) v).le.trans
      ((rest.recordCost_le _ hpos hnext_card v).trans hrec)
    let inner := fun mid : {z // rest.place z = v} =>
      step.leafBundle N term S grid mid.val (orders.shrink step mid.val) (bank.lower mid).unrekey
    let lb := fun mid : {z // rest.place z = v} =>
      Recipe.Bundle.rekey _ _ (earlier.order mid.val) (inner mid)
    have routes (mid) : (lb mid).data.RoutesBounded M_bd L_bd := by
      refine Recipe.Bundle.rekey_routesBounded _ _ _ _ trivial ?_ ?_
      · rw [card_fin_of_equiv (earlier.order mid.val)]
        exact (hnext_card mid.val).trans (hstep.trans (min_le_right ..))
      · rw [card_fin_of_equiv (inner mid).order]
        exact Nat.le_of_add_right_le ((step.recordCost_le old.card ha hold mid.val).trans
          (hstep.trans (min_le_left ..)))
    have total : divisor js * fiberCount j ≤ min M_bd L_bd := by
      rw [Nat.mul_comm]
      exact hdiv
    have bounds := Recipe.Bundle.append_bounds bank ub lb (rest.card_fiber v)
      (fun mid => step.card_fiber mid.val) (divisor_pos js) hfiber total hub_fld
      (fun mid => (hnext_card mid.val).trans (hstep.trans (min_le_left ..))) ih
      (ll := 1) (lo := 2) fun mid => ⟨le_rfl, le_rfl, routes mid⟩
    rw [Nat.mul_one, Nat.mul_comm (divisor js) 2] at bounds
    exact bounds

/-- Upper bound on leaves in one `BlockSelection.bundle`. -/
def blockLeafCountBound (js : List ℕ) : ℕ :=
  shrinkLeafCountBound js + 1

/-- Upper bound on ops in one `BlockSelection.bundle`. -/
def blockOpsCountBound (js : List ℕ) : ℕ :=
  shrinkOpsCountBound js + 3

theorem BlockTables.BlockSelection.bundle_bounds {K D : Type} [Field K] [Fintype D] [DecidableEq D]
    {B : BlockTables K D} {valid : B.Valid} {n suffix k : ℕ} {scalar : Fin k → K}
    {A : Level n B.degree (laneBits B.port suffix B.degrees)}
    {F : Level (B.nextBases n) B.degree suffix}
    {history : BlockVertexHistory B.graph valid.portOrder valid.loopless B.slots B.degrees A F}
    {input : A.Network K} {output : F.Network K}
    (orders : StageOrders)
    (choice : B.BlockSelection valid history input output)
    (shrinking : NativeOwnerSchedule.SelectedShrinks B.grid B.port suffix history.shrinking
      input choice.middle choice.tape)
    (old : RecordFamily (NumberedPosition n (laneBits B.port suffix B.degrees)))
    (ord : AddrOrder old) (v : NumberedPosition (B.nextBases n) suffix)
    (bank : (choice.prepared shrinking old).ScalarBank v scalar)
    {a M_bd L_bd : ℕ} (ha : 0 < a) (hold : ∀ u, old.card u ≤ a)
    (hrec : B.blockRecordFactor * a ≤ min M_bd L_bd)
    (hdiv : divisor B.degrees ≤ min M_bd L_bd) :
    (choice.bundle orders shrinking old ord v bank).data.leafCount ≤
        blockLeafCountBound B.degrees ∧
      (choice.bundle orders shrinking old ord v bank).data.opsCount ≤
        blockOpsCountBound B.degrees ∧
      (choice.bundle orders shrinking old ord v bank).data.RoutesBounded M_bd L_bd := by
  cases history with
  | mk middle shrink restored =>
    cases restored
    have hrec_sh : prefixRecordFactor B.port B.degrees * a ≤ min M_bd L_bd := by
      have h1 : prefixRecordFactor B.port B.degrees ≤ B.blockRecordFactor := by
        unfold BlockTables.blockRecordFactor
        exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
      exact (Nat.mul_le_mul_right a h1).trans hrec
    have hsh := fun (y : NumberedPosition (beforeRefresh B.degrees n) (B.port + suffix))
        (b : (shrinking.prepared old).ScalarBank y scalar) =>
      NativeOwnerSchedule.SelectedShrinks.bundle_bounds (scalar := scalar) orders shrinking old ord
        y b ha hold hrec_sh hdiv
    unfold BlockSelection.bundle
    dsimp only
    refine Recipe.Bundle.ofHEq_prop (eq_of_heq choice.output).symm
      (BlockSelection.prepared_heq choice shrinking old) _ _
      (fun d => d.leafCount ≤ blockLeafCountBound B.degrees ∧
        d.opsCount ≤ blockOpsCountBound B.degrees ∧ d.RoutesBounded M_bd L_bd) ?_
    intro bank
    let hist : BlockVertexHistory B.graph valid.portOrder valid.loopless B.slots B.degrees A
        (middle.refresh B.graph valid.portOrder valid.loopless B.slots) := ⟨middle, shrink, rfl⟩
    let vertices := RefreshNumbering.vertices middle B.graph valid.portOrder valid.loopless B.slots
    let order := (hist.addrOrder orders ord).order v
    let inner := RefreshNumbering.leafBundle middle choice.middle B.graph valid.portOrder
      valid.loopless B.slots v choice.term (orders.refresh B.graph _ v) bank.upper.unrekey
    let ub := Recipe.Bundle.rekey _ _ order inner
    have hub_own : Nat.card {z // vertices z = v} = 1 :=
      Nat.card_eq_one_iff_exists.mpr ⟨⟨vertices.symm v, vertices.apply_symm_apply _⟩,
        fun z => Subtype.ext ((vertices.symm_apply_eq).mpr z.property.symm).symm⟩
    have cost := (hist.recordCost_le old.card ha hold v).trans hrec
    have hub_fld := (hist.card_terminalRecords old v).le.trans cost
    have hub_rt : ub.data.RoutesBounded M_bd L_bd := by
      refine Recipe.Bundle.rekey_routesBounded _ _ _ _ trivial ?_ ?_
      · rw [card_fin_of_equiv order]
        exact hub_fld.trans (min_le_right ..)
      · rw [card_fin_of_equiv inner.order]
        exact Nat.le_of_add_right_le (cost.trans (min_le_left ..))
    let lb := fun mid : {z // vertices z = v} =>
      shrinking.bundle orders old ord mid.val (bank.lower mid)
    have hlf_fld (mid) : (shrink.terminalRecords old).card mid ≤ M_bd := by
      rw [shrink.card_terminalRecords]
      exact (shrink.recordCost_le old.card ha hold mid).trans (hrec_sh.trans (min_le_left ..))
    have bounds := Recipe.Bundle.append_bounds bank ub lb hub_own
      (fun mid => shrink.card_fiber mid.val) Nat.zero_lt_one (divisor_pos B.degrees)
      (by rwa [one_mul]) hub_fld (fun mid => hlf_fld mid.val)
      (ul := 1) (uo := 2) ⟨le_rfl, le_rfl, hub_rt⟩ (fun mid => hsh mid.val (bank.lower mid))
    rw [one_mul, one_mul] at bounds
    exact bounds

/-- Upper bound on leaves in a depth-`k` `SelectedBlocks.bundle`. -/
def iterLeafCountBound (js : List ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => divisor js ^ k * blockLeafCountBound js + iterLeafCountBound js k

/-- Upper bound on ops in a depth-`k` `SelectedBlocks.bundle`. -/
def iterOpsCountBound (js : List ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => divisor js ^ k * blockOpsCountBound js + iterOpsCountBound js k + 1

theorem NativeOwnerSchedule.SelectedBlocks.bundle_bounds {K D : Type} [Field K] [Fintype D]
    [DecidableEq D] {B : BlockTables K D} {valid : B.Valid} {r c : ℕ} {scalar : Fin c → K}
    (orders : StageOrders) :
    ∀ {k n : ℕ} {L : Level n B.degree (B.inputLanes r k)}
      {F : Level (B.outputBases k n) B.degree r}
      {history : BlockTables.VertexIteration B r k L F}
      {input : L.Network K} {output : F.Network K} {tape : B.IterationTape r k n}
      (sel : SelectedBlocks valid r history input output tape)
      (old : RecordFamily (NumberedPosition n (B.inputLanes r k)))
      (ord : AddrOrder old)
      (v : NumberedPosition (B.outputBases k n) r)
      (bank : (sel.prepared old).ScalarBank v scalar)
      {a M_bd L_bd : ℕ},
      0 < a → (∀ u, old.card u ≤ a) →
      B.blockRecordFactor ^ k * a ≤ min M_bd L_bd →
      divisor B.degrees ^ k ≤ min M_bd L_bd →
      (sel.bundle orders old ord v bank).data.leafCount ≤ iterLeafCountBound B.degrees k ∧
      (sel.bundle orders old ord v bank).data.opsCount ≤ iterOpsCountBound B.degrees k ∧
      (sel.bundle orders old ord v bank).data.RoutesBounded M_bd L_bd
  | 0, _, _, _, _, _, _, _, .nil .., _, _, _, _, _, _, _, _, _, _, _ =>
    ⟨le_rfl, le_rfl, trivial⟩
  | k + 1, n, L, F, .cons block rest, input, output, tape,
      .cons choice hwords shrinking later, old, ord, v, bank, a, M_bd, L_bd,
      ha, hold, hrec, hdiv => by
    rw [pow_succ, Nat.mul_assoc] at hrec
    rw [pow_succ] at hdiv
    have hblk_card (u) := (block.card_terminalRecords old u).le.trans
      (block.recordCost_le old.card ha hold u)
    have hpos : 0 < B.blockRecordFactor * a := Nat.mul_pos B.one_le_blockRecordFactor ha
    have hdiv_pos := divisor_pos B.degrees
    have hdiv_k := (Nat.le_mul_of_pos_right _ hdiv_pos).trans hdiv
    have hdiv_1 := (Nat.le_mul_of_pos_left _ (pow_pos hdiv_pos k)).trans hdiv
    have hrec_blk : B.blockRecordFactor * a ≤ min M_bd L_bd :=
      (Nat.le_mul_of_pos_left _ (pow_pos B.one_le_blockRecordFactor k)).trans hrec
    have ih := later.bundle_bounds orders (block.terminalRecords old)
      (block.addrOrder orders ord) v bank.upper hpos hblk_card hrec hdiv_k
    have hblk := fun (mid : {z // rest.place z = v}) =>
      choice.bundle_bounds orders shrinking old ord mid.val (bank.lower mid) ha hold hrec_blk hdiv_1
    set ub := later.bundle orders (block.terminalRecords old) (block.addrOrder orders ord) v
      bank.upper
    let lb := fun mid : {z // rest.place z = v} =>
      choice.bundle orders shrinking old ord mid.val (bank.lower mid)
    exact Recipe.Bundle.append_bounds bank ub lb (rest.card_fiber v)
      (fun mid => block.card_fiber mid.val) (pow_pos hdiv_pos k) hdiv_pos
      hdiv ((BlockTables.VertexIteration.card_terminalRecords_le (v := valid)
        rest (block.terminalRecords old) hpos hblk_card v).trans hrec)
      (fun mid => (hblk_card mid.val).trans (hrec_blk.trans (min_le_left ..))) ih hblk

end BinaryLane

end Cslib.Circuits.Frontier.ShrinkPacking

end
