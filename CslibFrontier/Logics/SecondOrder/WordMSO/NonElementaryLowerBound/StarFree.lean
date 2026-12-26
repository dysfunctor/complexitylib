/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.StarFree
public import CslibFrontier.Logics.SecondOrder.WordMSO.NonElementaryLowerBound.CounterWord
import Cslib.Computability.Automata.DA.ToNA
import Cslib.Computability.Languages.Language
import CslibFrontier.Logics.SecondOrder.WordMSO.NonElementaryLowerBound.Internal

/-!
# Quadratic-size star-free expressions with `twoTower (k + 1)` state lower bound

Explicit `O(k²)`-size star-free expression family `sfCounterExpr k` over `CounterSym` accepting
`counterLeft k u ++ counterRight k v` iff `u = v` [Stockmeyer–Meyer][StockmeyerMeyer1973],
[Reinhardt][Reinhardt2002], [Frick–Grohe][FrickGrohe2004], yielding `Nat.twoTower (k + 1)` NFA and
DFA state lower bounds.
-/

public section

namespace Cslib.Language

/-- Structural AST size of a star-free expression. -/
@[expose] def StarFreeExpression.size {α : Type*} : StarFreeExpression α → ℕ
  | .zero => 1
  | .char _ => 1
  | .plus e f => e.size + f.size + 1
  | .compl e => e.size + 1
  | .comp e f => e.size + f.size + 1

end Cslib.Language

namespace Cslib.Logic.WordMSO

open Cslib.Language NonElementaryInternal
open scoped Cslib.Logic.WordMSO.NonElementaryInternal
open StarFreeExpression (zero char plus compl comp)

/-- Union of all five letters of `CounterSym`. -/
@[expose] def sfSigma : StarFreeExpression CounterSym :=
  plus (char .bit0) (plus (char .bit1) (plus (char .bar) (plus (char .mark) (char .hash))))

/-- Star-free expression matching every finite word over `CounterSym`. -/
@[expose] def sfTop : StarFreeExpression CounterSym := compl zero

/-- Star-free expression matching only the empty word `[]`. -/
@[expose] def sfOne : StarFreeExpression CounterSym := compl (comp sfTop sfSigma)

/-- Intersection of two star-free expressions via De Morgan duality. -/
@[expose] def sfInter (e f : StarFreeExpression CounterSym) : StarFreeExpression CounterSym :=
  compl (plus (compl e) (compl f))

/-- Star-free expression matching `r` consecutive `.mark` symbols. -/
@[expose] def sfRepMark (r : ℕ) : StarFreeExpression CounterSym :=
  Nat.rec sfOne (fun _ e => comp (char .mark) e) r

/-- Star-free expression matching a level-`r` header `[.bar] ++ replicate r .mark ++ [bitSym b]`.
-/
@[expose] def sfHeader (r : ℕ) (b : Bool) : StarFreeExpression CounterSym :=
  comp (char .bar) (comp (sfRepMark r) (char (bitSym b)))

/-- Star-free expression matching words containing no `.hash` and no level-`≥ (h + 1)`
`.bar`-marker delimiter. -/
@[expose] def sfNoDelim (h : ℕ) : StarFreeExpression CounterSym :=
  compl (comp sfTop (comp (plus (char .hash) (comp (char .bar) (sfRepMark (h + 1)))) sfTop))

/-- Star-free expression asserting that two `encWord (h + 1)`-level chunks disagree on the bit of
some level-`h` subblock. -/
@[expose] def sfBitsDiff (h : ℕ) : StarFreeExpression CounterSym :=
  plus
    (sfInter (comp (char .bit0) sfTop) (comp sfTop (comp (sfHeader (h + 1) true) (sfNoDelim h))))
    (sfInter (comp (char .bit1) sfTop) (comp sfTop (comp (sfHeader (h + 1) false) (sfNoDelim h))))

/-- Star-free subexpression detecting a mismatch between two `encWord h` blocks separated by a
level-`≥ (h + 1)` delimiter. -/
@[expose] def sfMismatch : ℕ → StarFreeExpression CounterSym
  | 0 =>
    plus (comp (char .bit0) (comp sfTop (char .bit1))) (comp (char .bit1) (comp sfTop (char .bit0)))
  | h + 1 =>
    let A := comp (sfNoDelim (h + 1)) (comp (char .bar) (sfRepMark (h + 1)))
    let C := sfInter (plus sfOne (comp (comp (char .bar) (sfRepMark (h + 1))) sfTop))
      (sfNoDelim (h + 1))
    let sameTail := comp (plus (char .bit0) (char .bit1)) (compl (sfMismatch h))
    comp A (comp (sfInter (sfBitsDiff h) sameTail) C)

/-- Base case of `sfMismatch` at level `0`. -/
theorem sfMismatch_zero :
    sfMismatch 0 =
      plus (comp (char .bit0) (comp sfTop (char .bit1)))
        (comp (char .bit1) (comp sfTop (char .bit0))) := rfl

/-- Recursive step of `sfMismatch` at level `h + 1`. -/
theorem sfMismatch_succ (h : ℕ) :
    sfMismatch (h + 1) =
      let A := comp (sfNoDelim (h + 1)) (comp (char .bar) (sfRepMark (h + 1)))
      let C := sfInter (plus sfOne (comp (comp (char .bar) (sfRepMark (h + 1))) sfTop))
        (sfNoDelim (h + 1))
      let sameTail := comp (plus (char .bit0) (char .bit1)) (compl (sfMismatch h))
      comp A (comp (sfInter (sfBitsDiff h) sameTail) C) := rfl

/-- **Explicit `O(k²)` star-free expression** recognizing equal level-`k` counter words
`[#] ++ encWord k u ++ [#] ++ encWord k u ++ [#]` (and rejecting off-diagonals `u ≠ v`). -/
@[expose] def sfCounterExpr (k : ℕ) : StarFreeExpression CounterSym :=
  comp (char .hash) (comp (compl (sfMismatch k)) (char .hash))

/-! ### Membership characterization and quadratic AST size -/

private theorem sfRepMark_succ (r : ℕ) :
    sfRepMark (r + 1) = comp (char .mark) (sfRepMark r) := rfl

private theorem mem_mul_singleton_left {a : CounterSym} {L : _root_.Language CounterSym}
    {w : List CounterSym} :
    w ∈ ({[a]} : _root_.Language CounterSym) * L ↔ ∃ v ∈ L, a :: v = w := by
  simp [_root_.Language.mem_mul, _root_.Language.mem_singleton]

private theorem mem_mul_singleton_right {a : CounterSym} {L : _root_.Language CounterSym}
    {w : List CounterSym} :
    w ∈ L * ({[a]} : _root_.Language CounterSym) ↔ ∃ u ∈ L, u ++ [a] = w := by
  simp [_root_.Language.mem_mul, _root_.Language.mem_singleton]

@[local simp]
private theorem mem_sfTop (w : List CounterSym) : w ∈ sfTop.matches' :=
  _root_.Language.notMem_zero w

private theorem mem_mul_sfTop_left {L : _root_.Language CounterSym} {w : List CounterSym} :
    w ∈ sfTop.matches' * L ↔ ∃ u v, v ∈ L ∧ u ++ v = w := by
  simp [_root_.Language.mem_mul]

private theorem mem_mul_sfTop_right {L : _root_.Language CounterSym} {w : List CounterSym} :
    w ∈ L * sfTop.matches' ↔ ∃ u v, u ∈ L ∧ u ++ v = w := by
  simp [_root_.Language.mem_mul]

private theorem mem_sfOne (w : List CounterSym) : w ∈ sfOne.matches' ↔ w = [] := by
  change w ∉ sfTop.matches' * sfSigma.matches' ↔ w = []
  simp only [mem_mul_sfTop_left]
  refine ⟨fun h => w.eq_nil_or_concat.elim id fun ⟨u, c, hw⟩ =>
      absurd ⟨u, [c], by cases c <;> simp [sfSigma, _root_.Language.mem_add],
        hw ▸ List.concat_eq_append.symm⟩ h,
    fun hw ⟨_, _, hy, hxy⟩ => ?_⟩
  rw [hw, List.append_eq_nil_iff] at hxy
  simp [hxy.2, sfSigma, _root_.Language.mem_add] at hy

private theorem mem_sfInter {e f : StarFreeExpression CounterSym} {w : List CounterSym} :
    w ∈ (sfInter e f).matches' ↔ w ∈ e.matches' ∧ w ∈ f.matches' :=
  not_or.trans (and_congr not_not not_not)

private theorem mem_sfRepMark : ∀ (r : ℕ) (w : List CounterSym),
    w ∈ (sfRepMark r).matches' ↔ w = List.replicate r .mark
  | 0, w => mem_sfOne w
  | r + 1, w => by
    simp only [sfRepMark_succ, StarFreeExpression.matches'_comp, StarFreeExpression.matches'_char,
      mem_mul_singleton_left, mem_sfRepMark r, exists_eq_left, List.replicate_succ, eq_comm]

private theorem mem_sfHeader (r : ℕ) (b : Bool) (w : List CounterSym) :
    w ∈ (sfHeader r b).matches' ↔ w = header r b := by
  simp only [sfHeader, header, delim, StarFreeExpression.matches'_comp,
    StarFreeExpression.matches'_char, mem_mul_singleton_left, mem_mul_singleton_right,
    mem_sfRepMark, exists_eq_left, List.cons_append, List.nil_append, eq_comm]

private theorem mem_sfNoDelim (h : ℕ) (w : List CounterSym) :
    w ∈ (sfNoDelim h).matches' ↔ NoDelim h w := by
  change w ∉ sfTop.matches' *
    (((char .hash).matches' + (comp (char .bar) (sfRepMark (h + 1))).matches') *
      sfTop.matches') ↔ NoDelim h w
  simp only [NoDelim, delim, StarFreeExpression.matches'_comp, StarFreeExpression.matches'_char,
    mem_mul_sfTop_left, mem_mul_sfTop_right, _root_.Language.mem_add, _root_.Language.mem_singleton,
    mem_mul_singleton_left, mem_sfRepMark, exists_eq_left]
  refine ⟨fun hw => ⟨fun hmem => let ⟨l, r, hr⟩ := List.mem_iff_append.1 hmem
      hw ⟨l, [.hash] ++ r, ⟨[.hash], r, .inl rfl, rfl⟩, hr.symm⟩,
    fun ⟨l, r, heq⟩ =>
      hw ⟨l, _, ⟨_, r, .inr rfl, rfl⟩, by simpa [List.append_assoc] using heq⟩⟩, ?_⟩
  rintro ⟨hh, hbar⟩ ⟨l, _, ⟨_, r, rfl | rfl, rfl⟩, rfl⟩
  · exact hh (by simp)
  · exact hbar ⟨l, r, by simp only [List.append_assoc, List.singleton_append]⟩

private theorem mem_sfBitsDiff (h : ℕ) (w : List CounterSym) :
    w ∈ (sfBitsDiff h).matches' ↔
      ∃ (c₁ c₂ : Bool) (u p t : List CounterSym), c₁ ≠ c₂ ∧ bitSym c₁ :: u = w ∧
        w = p ++ header (h + 1) c₂ ++ t ∧ NoDelim h t := by
  simp only [sfBitsDiff, StarFreeExpression.matches'_plus, _root_.Language.mem_add, mem_sfInter,
    StarFreeExpression.matches'_comp, StarFreeExpression.matches'_char, mem_mul_singleton_left,
    mem_mul_sfTop_left, mem_sfTop, true_and]
  simp only [_root_.Language.mem_mul, mem_sfHeader, mem_sfNoDelim, exists_eq_left]
  refine ⟨fun h => h.elim
      (fun ⟨⟨u, hu⟩, ⟨p, _, ⟨t, ht, rfl⟩, heq⟩⟩ =>
        ⟨false, true, u, p, t, by decide, hu, by simp [← heq, List.append_assoc], ht⟩)
      (fun ⟨⟨u, hu⟩, ⟨p, _, ⟨t, ht, rfl⟩, heq⟩⟩ =>
        ⟨true, false, u, p, t, by decide, hu, by simp [← heq, List.append_assoc], ht⟩), ?_⟩
  rintro ⟨c₁, c₂, u, p, t, hne, rfl, heq, ht⟩
  cases c₁ <;> cases c₂ <;> first | exact absurd rfl hne |
    exact .inl ⟨⟨u, rfl⟩, ⟨p, _, ⟨t, ht, rfl⟩, by rw [← List.append_assoc, ← heq]⟩⟩ |
    exact .inr ⟨⟨u, rfl⟩, ⟨p, _, ⟨t, ht, rfl⟩, by rw [← List.append_assoc, ← heq]⟩⟩

private theorem sfRepMark_size : ∀ r : ℕ, (sfRepMark r).size = 13 + 2 * r
  | 0 => rfl
  | r + 1 => by
    simp only [sfRepMark_succ, StarFreeExpression.size, sfRepMark_size r]
    omega

/-- The star-free mismatch expression `sfMismatch k` has quadratic AST size `O(k²)`. -/
theorem sfMismatch_size_le : ∀ k : ℕ, (sfMismatch k).size ≤ 250 * (k + 1) ^ 2
  | 0 => by decide
  | h + 1 => by
    have ih := sfMismatch_size_le h
    have hsq : (h + 1 + 1) ^ 2 = (h + 1) ^ 2 + 2 * h + 3 := by ring
    rw [sfMismatch_succ]
    simp only [sfBitsDiff, sfHeader, sfNoDelim, sfInter, sfOne, sfSigma, sfTop,
      StarFreeExpression.size, sfRepMark_size]
    omega

/-- The star-free expression `sfCounterExpr k` has quadratic AST size `O(k²)`. -/
theorem sfCounterExpr_size_le (k : ℕ) : (sfCounterExpr k).size ≤ 255 * (k + 1) ^ 2 := by
  simp only [sfCounterExpr, StarFreeExpression.size]
  linarith [sfMismatch_size_le k, Nat.one_le_pow 2 (k + 1) (Nat.succ_pos k)]

/-! ### Boundary separation and exact chunk parsing -/

private def HasLeftSep (h : ℕ) (w : List CounterSym) : Prop :=
  ([.hash] <+: w) ∨ (∃ r, h + 1 ≤ r ∧ delim r <+: w)

private def HasRightSep (h : ℕ) (w : List CounterSym) : Prop :=
  ([.hash] <:+ w) ∨ (∃ r b, h + 1 ≤ r ∧ header r b <:+ w)

private theorem hasLeftSep_append_of_empty {h : ℕ} {a b : List CounterSym}
    (ha : a = [] → HasLeftSep h b) (hne : a ≠ [] → HasLeftSep h a) : HasLeftSep h (a ++ b) := by
  by_cases h0 : a = []
  · simpa [h0] using ha h0
  · exact (hne h0).imp (fun ⟨p, hp⟩ => ⟨p ++ b, by rw [← List.append_assoc, hp]⟩)
      (fun ⟨r, hr, p, hp⟩ => ⟨r, hr, p ++ b, by rw [← List.append_assoc, hp]⟩)

private theorem hasSep_childMid {h : ℕ} {u v : Fin (Nat.twoTower (h + 2))}
    {xs₂ ys₁ : List (Fin (Nat.twoTower (h + 1)))} {mid : List CounterSym} {c : Bool}
    (hl : HasLeftSep (h + 1) mid) :
    let m := encChunks h u xs₂ ++ mid ++ encChunks h v ys₁ ++ header (h + 1) c
    HasLeftSep h m ∧ HasRightSep h m := by
  refine ⟨?_, .inr ⟨h + 1, c, le_rfl, _, rfl⟩⟩
  have hmid_ne : mid ≠ [] := fun h0 => by
    rcases hl with ⟨_, hp⟩ | ⟨_, _, _, hp⟩ <;> simp [h0, delim] at hp
  simpa only [List.append_assoc] using hasLeftSep_append_of_empty
    (fun _ => hasLeftSep_append_of_empty (fun h0 => absurd h0 hmid_ne)
      (fun _ => hl.imp_right fun ⟨r, hr, hp⟩ => ⟨r, Nat.le_of_succ_le hr, hp⟩))
    (fun hne => .inr ⟨h + 1, le_rfl, (encChunks_eq_nil_or_delim h u xs₂).resolve_left hne⟩)

private theorem append_split_of_le_length {α : Type*} {a b c d : List α}
    (h : a ++ b = c ++ d) (hle : a.length ≤ c.length) :
    ∃ s, c = a ++ s ∧ b = s ++ d := by
  rcases List.append_eq_append_iff.1 h with ⟨s, hs1, hs2⟩ | ⟨s, hs1, hs2⟩
  · exact ⟨s, hs1, hs2⟩
  · obtain rfl : s = [] := List.eq_nil_of_length_eq_zero (by grind)
    exact ⟨[], by simpa using hs1.symm, by simpa using hs2.symm⟩

private theorem length_le_of_noDelim_append {k : ℕ} {a b c d : List CounterSym}
    (ha : NoDelim k a) (hb : b = [] ∨ ∃ b', delim (k + 1) ++ b' = b)
    (hd : d = [] ∨ ∃ d', delim (k + 1) ++ d' = d) (heq : a ++ b = c ++ d) :
    a.length ≤ c.length := by
  by_contra hlt
  obtain ⟨s, haeq, hdeq⟩ := append_split_of_le_length heq.symm (Nat.lt_of_not_le hlt).le
  have hsne : s ≠ [] := fun h0 => by grind
  rcases hd with rfl | ⟨d', hd'⟩
  · exact absurd hdeq.symm (List.append_ne_nil_of_left_ne_nil hsne _)
  · exact noDelim_split_delim_prefix (haeq ▸ ha) hsne hb (hdeq.symm.trans hd'.symm)

private theorem encChunks_split_exact (k : ℕ) (x : Fin (Nat.twoTower (k + 2)))
    (xs : List (Fin (Nat.twoTower (k + 1)))) {l t r : List CounterSym} {c : Bool}
    (ht : NoDelim k t) (hr : r = [] ∨ ∃ r', delim (k + 1) ++ r' = r)
    (h : l ++ header (k + 1) c ++ t ++ r = encChunks k x xs) :
    ∃ xs₁ i xs₂, xs = xs₁ ++ [i] ++ xs₂ ∧ c = x.val.testBit i.val ∧
      l = encChunks k x xs₁ ∧ t = encWord k i ∧ r = encChunks k x xs₂ := by
  obtain ⟨xs₁, i, xs₂, rfl, rfl, hrest⟩ := encChunks_split k x xs
    (by simpa only [header, List.append_assoc] using h)
  obtain ⟨hc, htr⟩ := List.cons.inj (by simpa only [List.cons_append, List.nil_append] using hrest)
  have hxs₂ := encChunks_eq_nil_or_delim k x xs₂
  exact ⟨xs₁, i, xs₂, rfl, bitSym_inj hc, rfl, List.append_inj htr <| le_antisymm
    (length_le_of_noDelim_append ht hr hxs₂ htr)
    (length_le_of_noDelim_append (noDelim_encWord le_rfl i) hxs₂ hr htr.symm)⟩

private theorem noDelim_append_not_delim {h r : ℕ} {tail C d rest : List CounterSym}
    (hr : h + 2 ≤ r) (ht : NoDelim h tail) (hC : NoDelim (h + 1) C)
    (hC_start : C = [] ∨ ∃ C', delim (h + 1) ++ C' = C)
    (heq : tail ++ C = d ++ delim r ++ rest) : False := by
  have htc : tail ++ C = d ++ .bar :: (List.replicate (h + 2) .mark ++
      List.replicate (r - (h + 2)) .mark ++ rest) := by
    rw [delim_split_add hr] at heq
    simpa only [delim, List.append_assoc, List.cons_append, List.nil_append] using heq
  rcases split_append_cons htc with ⟨t', htail, hCeq⟩ | ⟨d'', _, hCeq⟩
  · refine noDelim_split_delim_prefix (a := d) (s := .bar :: t')
      (r' := [.mark] ++ List.replicate (r - (h + 2)) .mark ++ rest)
      (by simpa [htail] using ht) (List.cons_ne_nil _ _) hC_start ?_
    rw [List.replicate_succ'] at hCeq
    simpa only [delim, List.cons_append, List.nil_append, List.append_assoc] using
      congrArg (CounterSym.bar :: ·) hCeq.symm
  · exact hC.2 ⟨d'', List.replicate (r - (h + 2)) .mark ++ rest,
      by simpa only [delim, List.append_assoc, List.cons_append, List.nil_append] using hCeq.symm⟩

private theorem not_split_prefix_cross_left {h : ℕ} {u v : Fin (Nat.twoTower (h + 2))}
    {A₀ mid rest : List CounterSym} {c : Bool}
    (hA : NoDelim (h + 1) A₀) (hmid : HasLeftSep (h + 1) mid)
    (heq : A₀ ++ header (h + 1) c ++ rest = encWord (h + 1) u ++ mid ++ encWord (h + 1) v) :
    (A₀ ++ header (h + 1) c).length ≤ (encWord (h + 1) u).length := by
  by_contra hgt
  rw [List.append_assoc (encWord (h + 1) u)] at heq
  rcases hmid with ⟨p, hp⟩ | ⟨r, hr, p, hp⟩
  · have hget := congrArg (·[(encWord (h + 1) u).length]?) heq
    rw [List.getElem?_append_left (Nat.lt_of_not_le hgt), List.getElem?_append_right le_rfl,
      Nat.sub_self, ← hp, List.append_assoc, List.singleton_append, List.getElem?_cons_zero] at hget
    simpa only [List.mem_append, hash_notMem_header, or_false, hA.1] using List.mem_of_getElem? hget
  · rcases lt_trichotomy A₀.length (encWord (h + 1) u).length with hlt | hlen_eq | hgtU
    · have hget := congrArg (·[(encWord (h + 1) u).length]?) heq
      rw [List.append_assoc, List.getElem?_append_right hlt.le,
        List.getElem?_append_left (by grind), List.getElem?_append_right le_rfl, Nat.sub_self,
        ← hp, delim, List.append_assoc, List.append_assoc, List.singleton_append,
        List.getElem?_cons_zero] at hget
      exact getElem?_header_ne_bar (by omega) hget
    · obtain ⟨_, htail⟩ := List.append_inj (by simpa only [List.append_assoc] using heq) hlen_eq
      exact header_append_ne_delim_append (by rwa [← hp, List.append_assoc] at htail) (by omega)
    · by_cases hA_gt : (encWord (h + 1) u).length + (h + 3) ≤ A₀.length
      · rw [← hp, delim_split_add (by omega : h + 2 ≤ r)] at heq
        obtain ⟨s, hs, _⟩ := append_split_of_le_length (a := encWord (h + 1) u ++ delim (h + 2))
          (c := A₀) (by simpa only [List.append_assoc] using heq.symm) (by grind)
        exact hA.2 ⟨encWord (h + 1) u, s, hs.symm⟩
      · have hget := congrArg (·[A₀.length]?) heq
        rw [List.append_assoc, List.getElem?_append_right le_rfl, Nat.sub_self,
          List.getElem?_append_left (by grind), List.getElem?_append_right hgtU.le, ← hp,
          List.append_assoc, List.getElem?_append_left (by grind),
          getElem?_delim_mark (by omega) (by omega)] at hget
        simp [header, delim] at hget

private theorem not_split_suffix_cross_right {h : ℕ} {u v : Fin (Nat.twoTower (h + 2))}
    {pref tail C mid : List CounterSym} {c : Bool}
    (ht : NoDelim h tail) (hC : NoDelim (h + 1) C)
    (hC_start : C = [] ∨ ∃ C', delim (h + 1) ++ C' = C)
    (hmid : HasRightSep (h + 1) mid)
    (heq : pref ++ header (h + 1) c ++ tail ++ C = encWord (h + 1) u ++ mid ++ encWord (h + 1) v) :
    (encWord (h + 1) u ++ mid).length ≤ pref.length := by
  by_contra hlt
  have hheq : pref ++ (header (h + 1) c ++ tail ++ C) =
      (encWord (h + 1) u ++ mid) ++ encWord (h + 1) v := by
    simpa only [List.append_assoc] using heq
  rcases hmid with ⟨p, hp⟩ | ⟨r, b, hr, p, hp⟩
  · rw [← hp, ← List.append_assoc (encWord (h + 1) u) p, List.append_assoc _ [CounterSym.hash],
      List.singleton_append] at hheq
    have hget := congrArg (·[(encWord (h + 1) u ++ p).length]?) hheq
    rw [List.getElem?_append_right (by grind), List.getElem?_append_right le_rfl, Nat.sub_self,
      List.getElem?_cons_zero] at hget
    simpa only [List.mem_append, hash_notMem_header, ht.1, hC.1, or_self] using
      List.mem_of_getElem? hget
  · have hsplit : (encWord (h + 1) u ++ p) ++ (header r b ++ encWord (h + 1) v) =
        pref ++ (header (h + 1) c ++ tail ++ C) := by
      rw [← hp] at hheq
      simpa only [List.append_assoc] using hheq.symm
    rcases le_or_gt pref.length (encWord (h + 1) u ++ p).length with hle | hgt
    · obtain ⟨d, _, hd_eq⟩ := append_split_of_le_length hsplit.symm hle
      rcases split_append_cons (by simpa only [header, delim, List.append_assoc, List.cons_append,
          List.nil_append] using hd_eq :
          header (h + 1) c ++ (tail ++ C) =
            d ++ .bar :: (List.replicate r .mark ++ [bitSym b] ++ encWord (h + 1) v))
        with ⟨_, hPt, _⟩ | ⟨_, _, htc⟩
      · obtain rfl := header_split_bar_eq_nil hPt
        exact header_append_ne_delim_append
          (by simpa only [header, List.nil_append, List.append_assoc] using hd_eq) (by omega)
      · exact noDelim_append_not_delim hr ht hC hC_start
          (by simpa only [delim, List.append_assoc, List.cons_append, List.nil_append] using htc)
    · have hget := congrArg (·[pref.length]?) hsplit
      rw [List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_append_right hgt.le,
        List.getElem?_append_left (by grind)] at hget
      simp only [header, delim, List.append_assoc, List.cons_append,
        List.getElem?_cons_zero] at hget
      exact getElem?_header_ne_bar (by omega) hget

/-! ### Exact mismatch characterization and state lower bounds -/

private theorem mem_sfMismatch_succ (h : ℕ) (w : List CounterSym) :
    w ∈ (sfMismatch (h + 1)).matches' ↔
      ∃ (A₀ B_inner pB tailB C : List CounterSym) (c₁ c₂ : Bool),
        NoDelim (h + 1) A₀ ∧ NoDelim (h + 1) C ∧ NoDelim h tailB ∧ c₁ ≠ c₂ ∧
        B_inner ∉ (sfMismatch h).matches' ∧
        (C = [] ∨ ∃ C', delim (h + 1) ++ C' = C) ∧
        w = A₀ ++ header (h + 1) c₁ ++ B_inner ++ C ∧
        [bitSym c₁] ++ B_inner = pB ++ header (h + 1) c₂ ++ tailB := by
  rw [sfMismatch_succ]
  simp only [StarFreeExpression.matches'_comp, StarFreeExpression.matches'_plus,
    StarFreeExpression.matches'_compl, StarFreeExpression.matches'_char, mem_sfInter,
    mem_sfNoDelim, mem_sfBitsDiff, mem_sfOne, _root_.Language.mem_mul, _root_.Language.mem_add,
    _root_.Language.mem_singleton, mem_sfTop, mem_sfRepMark, true_and, exists_eq_left,
    exists_eq_left']
  constructor
  · rintro ⟨_, ⟨A₀, hA₀, rfl⟩, _, ⟨_, ⟨⟨c₁, c₂, B_tail, pB, tailB, hcne, hB1, hB2, htailB⟩,
      ⟨_, hbit, B_inner, hBinner, hBeq⟩⟩, C, ⟨hCstart, hCno⟩, rfl⟩, rfl⟩
    obtain rfl : B_inner = B_tail := by
      rcases hbit with rfl | rfl <;> exact (List.cons.inj (hBeq.trans hB1.symm)).2
    exact ⟨A₀, B_inner, pB, tailB, C, c₁, c₂, hA₀, hCno, htailB, hcne, hBinner, hCstart,
      by simp [← hB1, header, delim, List.append_assoc], by simpa [hB1] using hB2⟩
  · rintro ⟨A₀, B_inner, pB, tailB, C, c₁, c₂, hA₀, hCno, htailB, hcne, hBinner, hCstart, rfl, hB2⟩
    exact ⟨A₀ ++ delim (h + 1), ⟨A₀, hA₀, rfl⟩, ([bitSym c₁] ++ B_inner) ++ C,
      ⟨[bitSym c₁] ++ B_inner, ⟨⟨c₁, c₂, B_inner, pB, tailB, hcne, rfl, hB2, htailB⟩,
        ⟨[bitSym c₁], by cases c₁ <;> simp [bitSym], B_inner, hBinner, rfl⟩⟩,
      C, ⟨hCstart, hCno⟩, rfl⟩, by simp only [header, List.append_assoc]⟩

private theorem mem_sfMismatch_zero (u v : Fin (Nat.twoTower 1)) (mid : List CounterSym) :
    (encWord 0 u ++ mid ++ encWord 0 v) ∈ (sfMismatch 0).matches' ↔ u ≠ v := by
  have hpair (c d : CounterSym) :
      (∃ v₁, (∃ m, m ++ [d] = v₁) ∧ c :: v₁ = encWord 0 u ++ mid ++ encWord 0 v) ↔
        c = bitSym (u.val.testBit 0) ∧ d = bitSym (v.val.testBit 0) :=
    ⟨fun ⟨_, ⟨m, rfl⟩, hm⟩ => by
      simp only [encWord, List.cons_append, List.nil_append, List.cons.injEq] at hm
      exact ⟨hm.1, List.singleton_inj.1 (List.append_inj_right' hm.2 rfl)⟩,
     fun ⟨hc, hd⟩ => ⟨mid ++ [d], ⟨mid, rfl⟩, by simp [encWord, hc, hd]⟩⟩
  simp only [sfMismatch_zero, StarFreeExpression.matches'_plus, StarFreeExpression.matches'_comp,
    StarFreeExpression.matches'_char, _root_.Language.mem_add, mem_mul_singleton_left,
    mem_mul_singleton_right, mem_sfTop, true_and, hpair, ne_eq, ← testBit_zero_eq_iff]
  cases u.val.testBit 0 <;> cases v.val.testBit 0 <;> decide

private theorem mem_sfMismatch_sep :
    ∀ (h : ℕ) (u v : Fin (Nat.twoTower (h + 1))) {mid : List CounterSym},
      HasLeftSep h mid → HasRightSep h mid →
      ((encWord h u ++ mid ++ encWord h v) ∈ (sfMismatch h).matches' ↔ u ≠ v)
  | 0, u, v, mid, _, _ => mem_sfMismatch_zero u v mid
  | h + 1, u, v, mid, hl, hr => by
    rw [mem_sfMismatch_succ]
    constructor
    · rintro ⟨A₀, B_inner, pB, tailB, C, c₁, c₂, hA₀, hCno, htailB, hcne, hBinner, hCstart,
        heq, hB2⟩
      obtain ⟨u_suf, hu_eq, hu_rem⟩ := append_split_of_le_length
        (by simpa only [List.append_assoc] using heq.symm)
        (not_split_prefix_cross_left (v := v) (rest := B_inner ++ C) hA₀ hl
          (by simpa only [List.append_assoc] using heq.symm))
      obtain ⟨_, i, xs₂, _, _, hu_suf_eq⟩ := encChunks_split h u (List.finRange _)
        (by simpa only [← encWord_succ, header, List.append_assoc] using hu_eq.symm)
      obtain ⟨hc₁, rfl⟩ := List.cons.inj
        (by simpa only [List.cons_append, List.nil_append] using hu_suf_eq)
      have hB2' : bitSym c₁ :: B_inner = pB ++ header (h + 1) c₂ ++ tailB := hB2
      have hheq2 : (A₀ ++ delim (h + 1) ++ pB) ++ (header (h + 1) c₂ ++ tailB ++ C) =
          (encWord (h + 1) u ++ mid) ++ encWord (h + 1) v := by
        simpa only [header, List.append_assoc, List.singleton_append, hB2'] using heq.symm
      obtain ⟨_, _, hv_eq⟩ := append_split_of_le_length hheq2.symm
        (not_split_suffix_cross_right (pref := A₀ ++ delim (h + 1) ++ pB) htailB hCno hCstart hr
          (by simpa only [List.append_assoc] using hheq2))
      obtain ⟨ys₁, j, ys₂, _, hc₂, rfl, rfl, rfl⟩ := encChunks_split_exact h v (List.finRange _)
        htailB hCstart (by simpa only [← encWord_succ, List.append_assoc] using hv_eq.symm)
      have hB_mid : B_inner = encWord h i ++
          (encChunks h u xs₂ ++ mid ++ encChunks h v ys₁ ++ header (h + 1) c₂) ++ encWord h j :=
        List.append_cancel_right (by simpa only [hv_eq, List.append_assoc] using hu_rem)
      obtain ⟨hl', hr'⟩ := hasSep_childMid (u := u) (v := v) (xs₂ := xs₂) (ys₁ := ys₁) (c := c₂) hl
      rw [hB_mid, mem_sfMismatch_sep h i j hl' hr', not_not] at hBinner
      rintro rfl
      exact hcne ((bitSym_inj hc₁).trans (hBinner ▸ hc₂).symm)
    · intro huv
      obtain ⟨i, hi⟩ := exists_testBit_ne_of_ne huv
      obtain ⟨xs₁, xs₂, hfr⟩ := List.append_of_mem (List.mem_finRange i)
      obtain ⟨hl', hr'⟩ := hasSep_childMid (u := u) (v := v) (xs₂ := xs₂) (ys₁ := xs₁)
        (c := v.val.testBit i.val) hl
      refine ⟨encChunks h u xs₁,
        encWord h i ++ (encChunks h u xs₂ ++ mid ++ encChunks h v xs₁ ++
          header (h + 1) (v.val.testBit i.val)) ++ encWord h i,
        [bitSym (u.val.testBit i.val)] ++ encWord h i ++ encChunks h u xs₂ ++ mid ++
          encChunks h v xs₁,
        encWord h i, encChunks h v xs₂, u.val.testBit i.val, v.val.testBit i.val,
        noDelim_encChunks le_rfl u xs₁, noDelim_encChunks le_rfl v xs₂, noDelim_encWord le_rfl i,
        hi, (mem_sfMismatch_sep h i i hl' hr').not.2 (not_not.2 rfl),
        encChunks_eq_nil_or_delim h v xs₂, ?_, by simp only [List.append_assoc]⟩
      rw [encWord_split_at_mem hfr u, encWord_split_at_mem hfr v]
      simp only [List.append_assoc]

/-- The explicit `O(k²)` star-free expression `sfCounterExpr k` accepts
`counterLeft k u ++ counterRight k v` if and only if `u = v`. -/
theorem mem_sfCounterExpr_iff (k : ℕ) (u v : Fin (Nat.twoTower (k + 1))) :
    (counterLeft k u ++ counterRight k v) ∈ (sfCounterExpr k).matches' ↔ u = v := by
  rw [show counterLeft k u ++ counterRight k v =
      .hash :: ((encWord k u ++ [.hash] ++ encWord k v) ++ [.hash]) by
    simp [counterLeft, counterRight, List.append_assoc]]
  simp only [sfCounterExpr, StarFreeExpression.matches'_comp, StarFreeExpression.matches'_char,
    StarFreeExpression.matches'_compl, mem_mul_singleton_left, mem_mul_singleton_right,
    exists_exists_and_eq_and, List.cons.injEq, true_and, List.append_cancel_right_eq,
    exists_eq_right]
  exact ((mem_sfMismatch_sep k u v (mid := [.hash]) (.inl ⟨[], rfl⟩) (.inl ⟨[], rfl⟩)).not).trans
    not_not

/-- **Star-free-to-NFA non-elementary lower bound:** every finite-state NFA recognizing
`(sfCounterExpr k).matches'` has at least `Nat.twoTower (k + 1)` states. -/
theorem sfCounterExpr_nfa_card_ge {k : ℕ} {Q : Type*} [Fintype Q]
    (na : Cslib.Automata.NA.FinAcc Q CounterSym)
    (hna : Cslib.Automata.Acceptor.language na = (sfCounterExpr k).matches') :
    Nat.twoTower (k + 1) ≤ Fintype.card Q :=
  card_ge_twoTower_of_counter_iff (mem_sfCounterExpr_iff k) na hna

/-- **Star-free-to-DFA non-elementary lower bound:** every finite-state DFA recognizing
`(sfCounterExpr k).matches'` has at least `Nat.twoTower (k + 1)` states. -/
theorem sfCounterExpr_dfa_card_ge {k : ℕ} {Q : Type*} [Fintype Q]
    (dfa : Cslib.Automata.DA.FinAcc Q CounterSym)
    (hdfa : Cslib.Automata.Acceptor.language dfa = (sfCounterExpr k).matches') :
    Nat.twoTower (k + 1) ≤ Fintype.card Q :=
  sfCounterExpr_nfa_card_ge dfa.toNAFinAcc
    ((Cslib.Automata.DA.FinAcc.toNAFinAcc_language_eq).trans hdfa)

end Cslib.Logic.WordMSO
