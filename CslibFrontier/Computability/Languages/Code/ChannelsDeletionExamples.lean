/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.Code.ChannelsZeta
import CslibFrontier.Computability.Languages.Code.ChannelsDeletionPChannel
import CslibFrontier.Foundations.Data.OmegaSequence.Flatten
import Mathlib.Tactic.Ring

/-!
# The remaining claims of Example 4.1 for the deletion channel `δ(1, l)`

Jürgensen and Konstantinidis [JurgensenKonstantinidis1997, Example 4.1, pp. 532–533] illustrate
`(γ, η)`-correcting codes with the deletion channels `δ(1, l)`, which delete at most one letter
in any `l` consecutive letters (module ChannelsDeletion). This file proves the claims of the
example that ChannelsDeletion leaves open.

## Main results

* `Channel.disjoint_outputs_deletion_example412`: Example 4.1(2): for `γ = δ(1, 4)` and
  `K = {0⁵101, 0⁷10011, 0⁸1101, 0¹⁰110011}`, different words of `K` have disjoint output sets.
  The proof enumerates the outputs of `δ(1, l)` on a finite word.
* `Channel.isOmegaCorrecting_deletion_example413`: Example 4.1(3): `K = {0001, 01011}` is
  `(δ(1, 5), ω)`-correcting. The source sketches a greedy left-to-right decoding that relies on
  `γ` being a P-channel; the proof here is original and direct: reading two factorizations of a
  common output codeword by codeword, the output of the next codeword and the first letter
  after it determine the codeword and the length of its output, so both factorizations stay
  synchronized.
* `Channel.isCorrecting_deletion_example414`: Example 4.1(4): `K = {0011, 010111}` is
  `(δ(1, 6), *)`-correcting. The source gives no proof; the proof here is original: it decodes
  from the right end, where the outputs of the last two codewords determine the last codeword and
  the length of its output.
* `Channel.not_isOmegaCorrecting_deletion_example414`: Example 4.1(4): `K` is not
  `(δ(1, 6), ω)`-correcting, with the source's witness `(0011)(10111)^ω = (00111)(01111)^ω`, an
  output on both `(0011)(010111)^ω` and `(010111)^ω`; `Channel.isOmegaCode_example414`: `K` is
  an ω-code.

* `ZetaChannel.isZetaCorrecting_deletion_example413`: Example 4.1(3): `K = {0001, 01011}` is
  even `(δ(1, 5), ζ)`-correcting, for the channel `δ(1, 5)` on bi-infinite words of module
  ChannelsZeta; `isZetaCode_example413`: `K` is a ζ-code. The source says only that "extending
  these considerations one can show" the claim; the proof here is original. Two decompositions of
  a common bi-infinite output into the outputs of codewords are compared. A common cut point
  propagates to the right (as in the ω case) and, by a second finite check, to the left, so the
  two codeword sequences agree up to a shift. Without a common cut point, neither sequence
  contains `0001`: a finite search shows that next to an output of `0001` and the codeword before
  it every decomposition has a cut point at the start of one of the two codewords or at the end of
  the second one. So both messages are `(01011)^ζ`. Taking no deletions, the same argument shows
  that `K` is a ζ-code.

## References

* [JurgensenKonstantinidis1997] H. Jürgensen and S. Konstantinidis, *Codes*, in Handbook of
  Formal Languages, Vol. 1, Ch. 8, §4.
-/

@[expose] public section

namespace Cslib.Language

open InformationTheory Cslib.ωSequence

variable {α : Type*}

/-! ### Outputs of `δ(1, l)` on finite words -/

/-- The words obtained from `w` by deleting letters at positions at least `l` apart, where the
first `c` letters may not be deleted. -/
private def delOuts (l : ℕ) : ℕ → List α → List (List α)
  | _, [] => [[]]
  | c + 1, a :: w => (delOuts l c w).map (a :: ·)
  | 0, a :: w => (delOuts l 0 w).map (a :: ·) ++ delOuts l (l - 1) w

private theorem eraseFrom_mem_delOuts {l : ℕ} {D : Set ℕ}
    (hD : ∀ i ∈ D, ∀ j ∈ D, i < j → i + l ≤ j) :
    ∀ (c k : ℕ) (w : List α), (∀ i ∈ D, k ≤ i → k + c ≤ i) → eraseFrom D k w ∈ delOuts l c w
  | _, _, [], _ => by simp [delOuts]
  | c + 1, k, a :: w, h => by
    rw [eraseFrom_cons_of_notMem a w fun hk => by have := h k hk le_rfl; omega]
    exact List.mem_map_of_mem (f := (a :: ·)) (eraseFrom_mem_delOuts hD c (k + 1) w
      fun i hi hki => by have := h i hi (by omega); omega)
  | 0, k, a :: w, h => by
    by_cases hk : k ∈ D
    · rw [eraseFrom_cons_of_mem a w hk]
      exact List.mem_append_right _ (eraseFrom_mem_delOuts hD (l - 1) (k + 1) w
        fun i hi hki => by have := hD k hk i hi (by omega); omega)
    · rw [eraseFrom_cons_of_notMem a w hk]
      exact List.mem_append_left _ (List.mem_map_of_mem (f := (a :: ·))
        (eraseFrom_mem_delOuts hD 0 (k + 1) w fun i _ _ => by omega))

private theorem exists_of_mem_delOuts {l : ℕ} :
    ∀ (c k : ℕ) (w w' : List α), w' ∈ delOuts l c w →
      ∃ D : Set ℕ, (∀ i ∈ D, ∀ j ∈ D, i < j → i + l ≤ j) ∧ (∀ i ∈ D, k + c ≤ i) ∧
        eraseFrom D k w = w'
  | _, _, [], w', h => ⟨∅, by simp, by simp, by simpa [delOuts, eq_comm] using h⟩
  | c + 1, k, a :: w, w', h => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
    obtain ⟨D, hD, hDk, rfl⟩ := exists_of_mem_delOuts c (k + 1) w x hx
    exact ⟨D, hD, fun i hi => by have := hDk i hi; omega,
      eraseFrom_cons_of_notMem a w fun hk => by have := hDk k hk; omega⟩
  | 0, k, a :: w, w', h => by
    rcases List.mem_append.mp h with h | h
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
      obtain ⟨D, hD, hDk, rfl⟩ := exists_of_mem_delOuts 0 (k + 1) w x hx
      exact ⟨D, hD, fun i hi => by have := hDk i hi; omega,
        eraseFrom_cons_of_notMem a w fun hk => by have := hDk k hk; omega⟩
    · obtain ⟨D, hD, hDk, rfl⟩ := exists_of_mem_delOuts (l - 1) (k + 1) w w' h
      refine ⟨insert k D, ?_, ?_, ?_⟩
      · rintro i (rfl | hi) j (rfl | hj) hij
        · omega
        · have := hDk j hj; omega
        · have := hDk i hi; omega
        · exact hD i hi j hj hij
      · rintro i (rfl | hi)
        · omega
        · have := hDk i hi; omega
      · rw [eraseFrom_cons_of_mem a w (Set.mem_insert k D)]
        exact eraseFrom_congr fun i hi _ =>
          ⟨fun h => (Set.mem_insert_iff.mp h).resolve_left (by omega), Set.mem_insert_of_mem k⟩

/-! ### Codewords with at most one deleted letter -/

/-- The codeword `cw a` with the letter at position `t` deleted, if any. -/
private abbrev delBlock (cw : Bool → List Bool) {n : ℕ} (a : Bool) (t : Option (Fin n)) :
    List Bool :=
  eraseIdxOpt (cw a) t

/-- The deleted position `t`, if any, lies in the codeword `cw a`. -/
private def delValid (cw : Bool → List Bool) {n : ℕ} (a : Bool) (t : Option (Fin n)) : Bool :=
  t.all fun i => i.val < (cw a).length

/-- A deletion at position `t` of `cw a` and one at position `u` of the next codeword are at
least `l` positions apart. -/
private def delGap (cw : Bool → List Bool) (l : ℕ) {n : ℕ} (a : Bool) :
    Option (Fin n) → Option (Fin n) → Bool
  | some i, some i' => l ≤ (cw a).length - i + i'
  | _, _ => true

private theorem delGap_of {l : ℕ} {D : Set ℕ} (hD : IsWindowed 1 l D) {cw : Bool → List Bool}
    {k : ℕ} {a : Bool} {t u : Option (Fin l)} (hv : delValid cw a t)
    (ht : ∀ i : Fin l, t = some i → k + i ∈ D)
    (hu : ∀ i : Fin l, u = some i → k + (cw a).length + i ∈ D) : delGap cw l a t u := by
  rcases t with _ | i
  · rfl
  rcases u with _ | i'
  · rfl
  have hi : i.val < (cw a).length := by simpa [delValid] using hv
  have := isWindowed_one_iff.mp hD _ (ht i rfl) _ (hu i' rfl) (by omega)
  simp only [delGap, decide_eq_true_eq]
  omega

/-- The outputs of the `j`-th and `(j + 1)`-th codewords of an ω-message. -/
private theorem two_blocks {l : ℕ} {cw : Bool → List Bool} (hcw : ∀ a, (cw a).length ≤ l)
    (hpos : ∀ a, 0 < (cw a).length) {ls : ωSequence (List Bool)} (h : ∀ k, ∃ a, ls k = cw a)
    {D : Set ℕ} (hD : IsWindowed 1 l D) {s : ωSequence Bool}
    (hs : IsDeletion D (.inf ls.flatten) (.inf s)) {j L : ℕ}
    (hL : eraseFrom D 0 (ls.take j).flatten = s.take L) :
    ∃ (a b : Bool) (t u : Option (Fin l)), ls j = cw a ∧ delValid cw a t ∧ delGap cw l a t u ∧
      eraseFrom D 0 (ls.take (j + 1)).flatten = s.take L ++ delBlock cw a t ∧
      ∃ m, s.take L ++ (delBlock cw a t ++ (delBlock cw b u).take 1) <+: s.take m := by
  have hne : ∀ k, 0 < (ls k).length := fun k => by
    obtain ⟨a, ha⟩ := h k
    exact ha ▸ hpos a
  obtain ⟨a, ha⟩ := h j
  obtain ⟨b, hb⟩ := h (j + 1)
  obtain ⟨t, hv, het, ht⟩ := exists_eraseFrom_eq_eraseIdxOpt hD (ls.take j).flatten.length (hcw a)
  obtain ⟨u, -, heu, hu⟩ :=
    exists_eraseFrom_eq_eraseIdxOpt hD ((ls.take j).flatten.length + (cw a).length) (hcw b)
  have h1 : eraseFrom D 0 (ls.take (j + 1)).flatten = s.take L ++ delBlock cw a t := by
    rw [take_succ', List.flatten_append, List.flatten_singleton, eraseFrom_append, zero_add, hL,
      ha, het]
  have hlen : (ls.take (j + 1)).flatten.length = (ls.take j).flatten.length + (cw a).length :=
    by rw [take_succ', List.flatten_append, List.length_append, List.flatten_singleton, ha]
  have h2 : eraseFrom D 0 (ls.take (j + 2)).flatten =
      s.take L ++ (delBlock cw a t ++ delBlock cw b u) := by
    rw [take_succ' (j + 1), List.flatten_append, List.flatten_singleton, eraseFrom_append, h1,
      zero_add, hlen, hb, heu, List.append_assoc]
  obtain ⟨m, hm⟩ := hs.exists_eraseFrom_take_eq (ls.cumLen (j + 2))
  rw [← flatten_take hne, h2] at hm
  refine ⟨a, b, t, u, ha, hv, delGap_of hD hv ht hu, h1, m, hm ▸ ?_⟩
  exact (List.prefix_append_right_inj _).mpr
    ((List.prefix_append_right_inj _).mpr (List.take_prefix 1 _))

/-- A word followed by `B` that is a prefix of a prefix of `s` is itself a prefix of `s`. -/
private theorem take_append_eq_take {s : ωSequence α} {L m : ℕ} {B : List α}
    (h : s.take L ++ B <+: s.take m) : s.take L ++ B = s.take (L + B.length) := by
  have hlen := h.length_le
  simp only [List.length_append, length_take] at hlen
  rw [List.prefix_iff_eq_take.mp h, take_take, List.length_append, length_take,
    Nat.min_eq_right hlen]

/-- Two ω-messages over the codewords `cw a` with a common output under `δ(1, l)` coincide,
provided that the output of a codeword and the first output letter after it determine the
codeword and the length of its output (`hstep`). -/
private theorem eq_of_isDeletion {l : ℕ} {cw : Bool → List Bool}
    (hcw : ∀ a, (cw a).length ≤ l) (hpos : ∀ a, 0 < (cw a).length)
    (hstep : ∀ (a₁ a₂ b₁ b₂ : Bool) (t₁ t₂ u₁ u₂ : Option (Fin l)),
      delValid cw a₁ t₁ → delValid cw a₂ t₂ → delGap cw l a₁ t₁ u₁ → delGap cw l a₂ t₂ u₂ →
      (delBlock cw a₁ t₁ ++ (delBlock cw b₁ u₁).take 1 <+:
          delBlock cw a₂ t₂ ++ (delBlock cw b₂ u₂).take 1 ∨
        delBlock cw a₂ t₂ ++ (delBlock cw b₂ u₂).take 1 <+:
          delBlock cw a₁ t₁ ++ (delBlock cw b₁ u₁).take 1) →
      a₁ = a₂ ∧ (delBlock cw a₁ t₁).length = (delBlock cw a₂ t₂).length)
    {ls₁ ls₂ : ωSequence (List Bool)} (h₁ : ∀ k, ∃ a, ls₁ k = cw a)
    (h₂ : ∀ k, ∃ a, ls₂ k = cw a) {D₁ D₂ : Set ℕ} (hD₁ : IsWindowed 1 l D₁)
    (hD₂ : IsWindowed 1 l D₂) {s : ωSequence Bool}
    (hs₁ : IsDeletion D₁ (.inf ls₁.flatten) (.inf s))
    (hs₂ : IsDeletion D₂ (.inf ls₂.flatten) (.inf s)) : ls₁ = ls₂ := by
  have key : ∀ j, ls₁.take j = ls₂.take j ∧ ∃ L,
      eraseFrom D₁ 0 (ls₁.take j).flatten = s.take L ∧
        eraseFrom D₂ 0 (ls₂.take j).flatten = s.take L := by
    intro j
    induction j with
    | zero => exact ⟨by simp [take_zero], 0, by simp [take_zero], by simp [take_zero]⟩
    | succ j ih =>
      obtain ⟨hT, L, hL₁, hL₂⟩ := ih
      obtain ⟨a₁, b₁, t₁, u₁, hc₁, hv₁, hg₁, he₁, m₁, hp₁⟩ := two_blocks hcw hpos h₁ hD₁ hs₁ hL₁
      obtain ⟨a₂, b₂, t₂, u₂, hc₂, hv₂, hg₂, he₂, m₂, hp₂⟩ := two_blocks hcw hpos h₂ hD₂ hs₂ hL₂
      have hq₁ := hp₁.trans (take_prefix_take_left _ _ s (le_max_left m₁ m₂))
      have hq₂ := hp₂.trans (take_prefix_take_left _ _ s (le_max_right m₁ m₂))
      have hcmp := (List.prefix_or_prefix_of_prefix hq₁ hq₂).imp
        (List.prefix_append_right_inj _).mp (List.prefix_append_right_inj _).mp
      obtain ⟨rfl, hlen⟩ := hstep a₁ a₂ b₁ b₂ t₁ t₂ u₁ u₂ hv₁ hv₂ hg₁ hg₂ hcmp
      have hb : ∀ {t : Option (Fin l)} {b : Bool} {u : Option (Fin l)} {m : ℕ},
          s.take L ++ (delBlock cw a₁ t ++ (delBlock cw b u).take 1) <+: s.take m →
            s.take L ++ delBlock cw a₁ t = s.take (L + (delBlock cw a₁ t).length) :=
        fun h => take_append_eq_take
          (((List.prefix_append_right_inj _).mpr (List.prefix_append _ _)).trans h)
      refine ⟨by rw [take_succ', take_succ', hT, hc₁, hc₂], L + (delBlock cw a₁ t₁).length, ?_, ?_⟩
      · rw [he₁, hb hp₁]
      · rw [he₂, hb hp₂, hlen]
  refine ωSequence.ext fun i => ?_
  have h := (key (i + 1)).1
  rw [take_succ', take_succ', (key i).1] at h
  exact List.singleton_inj.mp (List.append_cancel_left h)

namespace Channel

/-- Every output of `δ(m, l)` on a finite word is finite. -/
private theorem exists_eq_fin_of_mem_outputs_deletion {m l : ℕ} {w : List α} {y : WordSchema α}
    (h : y ∈ (deletion m l).outputs (.fin w)) : ∃ w', y = .fin w' := by
  obtain ⟨D, -, hD⟩ := mem_outputs_deletion.mp h
  cases y with
  | fin w' => exact ⟨w', rfl⟩
  | inf s => exact absurd hD id

private theorem mem_outputs_deletion_one_fin_iff {l : ℕ} {w w' : List α} :
    WordSchema.fin w' ∈ (deletion 1 l).outputs (.fin w) ↔ w' ∈ delOuts l 0 w := by
  rw [mem_outputs_deletion]
  constructor
  · rintro ⟨D, hD, h⟩
    change w' = eraseFrom D 0 w at h
    exact h ▸ eraseFrom_mem_delOuts (isWindowed_one_iff.mp hD) 0 0 w fun i _ h => h
  · intro h
    obtain ⟨D, hD, -, rfl⟩ := exists_of_mem_delOuts 0 0 w w' h
    exact ⟨D, isWindowed_one_iff.mpr hD, rfl⟩

/-! ### Example 4.1(2) -/

/-- **[JurgensenKonstantinidis1997, Example 4.1(2)]** For `γ = δ(1, 4)`, different words `u`,
`v` of `K = {0⁵101, 0⁷10011, 0⁸1101, 0¹⁰110011}` have disjoint output sets:
`⟨u⟩_γ ∩ ⟨v⟩_γ = ∅`. The proof enumerates the outputs. -/
theorem disjoint_outputs_deletion_example412 {u v : List Bool} (hu : u ∈ example412)
    (hv : v ∈ example412) (huv : u ≠ v) :
    Disjoint ((deletion 1 4).outputs (.fin u)) ((deletion 1 4).outputs (.fin v)) := by
  have key : ∀ u ∈ [List.replicate 5 false ++ [true, false, true],
      List.replicate 7 false ++ [true, false, false, true, true],
      List.replicate 8 false ++ [true, true, false, true],
      List.replicate 10 false ++ [true, true, false, false, true, true]], ∀ v ∈ [
      List.replicate 5 false ++ [true, false, true],
      List.replicate 7 false ++ [true, false, false, true, true],
      List.replicate 8 false ++ [true, true, false, true],
      List.replicate 10 false ++ [true, true, false, false, true, true]], u ≠ v →
        ∀ x ∈ delOuts 4 0 u, x ∉ delOuts 4 0 v := by
    decide +kernel
  refine Set.disjoint_left.mpr fun y hyu hyv => ?_
  obtain ⟨x, rfl⟩ := exists_eq_fin_of_mem_outputs_deletion hyu
  exact key u (by simpa [example412] using hu) v (by simpa [example412] using hv) huv x
    (mem_outputs_deletion_one_fin_iff.mp hyu) (mem_outputs_deletion_one_fin_iff.mp hyv)

/-! ### Example 4.1(3) -/

/-- The code `{0001, 01011}` of Example 4.1(3). -/
def example413 : Set (List Bool) :=
  {[false, false, false, true], [false, true, false, true, true]}

/-- The codewords of `example413`. -/
private def cw413 : Bool → List Bool
  | false => [false, false, false, true]
  | true => [false, true, false, true, true]

private theorem mem_example413 {c : List Bool} : c ∈ example413 ↔ ∃ a, c = cw413 a := by
  constructor
  · rintro (rfl | rfl)
    exacts [⟨false, rfl⟩, ⟨true, rfl⟩]
  · rintro ⟨(_ | _), rfl⟩ <;> simp [example413, cw413]

/-- One step of the decoding: the output of a codeword together with the first output letter of
the next codeword determines the codeword and the length of its output. -/
private theorem step413 : ∀ (a₁ a₂ b₁ b₂ : Bool) (t₁ t₂ u₁ u₂ : Option (Fin 5)),
    delValid cw413 a₁ t₁ → delValid cw413 a₂ t₂ → delGap cw413 5 a₁ t₁ u₁ →
    delGap cw413 5 a₂ t₂ u₂ →
    (delBlock cw413 a₁ t₁ ++ (delBlock cw413 b₁ u₁).take 1 <+:
        delBlock cw413 a₂ t₂ ++ (delBlock cw413 b₂ u₂).take 1 ∨
      delBlock cw413 a₂ t₂ ++ (delBlock cw413 b₂ u₂).take 1 <+:
        delBlock cw413 a₁ t₁ ++ (delBlock cw413 b₁ u₁).take 1) →
    a₁ = a₂ ∧ (delBlock cw413 a₁ t₁).length = (delBlock cw413 a₂ t₂).length := by
  decide +kernel

/-- **[JurgensenKonstantinidis1997, Example 4.1(3)]** The code `K = {0001, 01011}` is
`(δ(1, 5), ω)`-correcting. The source sketches a greedy decoding from the left that uses that
`δ(1, 5)` is a P-channel. The proof here is original and does not use `𝒫₁`/`𝒫₂`: reading two
factorizations of a common output codeword by codeword, the output of the next codeword and the
first output letter after it determine the codeword and the length of its output (a finite
check), so the two factorizations stay synchronized and their codewords agree. -/
theorem isOmegaCorrecting_deletion_example413 :
    (deletion 1 5 : Channel Bool).IsOmegaCorrecting example413 := by
  refine ⟨IsPrefixFree.isOmegaCode ?_ (by simp [example413]), ?_⟩
  · rintro x (rfl | rfl) y (rfl | rfl) h <;> first | rfl | exact absurd h (by decide)
  rintro _ ⟨ls₁, h₁, rfl⟩ _ ⟨ls₂, h₂, rfl⟩ hne
  refine Set.disjoint_left.mpr fun z hz₁ hz₂ => hne ?_
  obtain ⟨D₁, hD₁, hdel₁⟩ := mem_outputs_deletion.mp hz₁
  obtain ⟨D₂, hD₂, hdel₂⟩ := mem_outputs_deletion.mp hz₂
  cases z with
  | fin z =>
    exact absurd ((preservesFiniteness_deletion (by omega) _ _ hz₁).mp trivial)
      (by simp [WordSchema.IsFin])
  | inf s =>
    rw [eq_of_isDeletion (cw := cw413) (by decide) (by decide) step413
      (fun k => mem_example413.mp (h₁ k)) (fun k => mem_example413.mp (h₂ k)) hD₁ hD₂ hdel₁
      hdel₂]

end Channel

section

open Channel

/-! ### Example 4.1(3) for bi-infinite messages -/

/-! ### Bi-infinite outputs, codeword by codeword -/

/-- A decomposition of a bi-infinite word `z` into the outputs of the codewords `cw (φ i)`,
each with at most one deleted letter: the output of `cw (φ i)` starts at position `o i`. -/
private structure BlockParse (cw : Bool → List Bool) (l : ℕ) (φ : ℤ → Bool) (z : ℤ → Bool) where
  /-- The deleted position of the `i`-th codeword, if any. -/
  t : ℤ → Option (Fin l)
  /-- The position of the output of the `i`-th codeword. -/
  o : ℤ → ℤ
  valid : ∀ i, delValid cw (φ i) (t i)
  gap : ∀ i, delGap cw l (φ i) (t i) (t (i + 1))
  o_succ : ∀ i, o (i + 1) = o i + (delBlock cw (φ i) (t i)).length
  out : ∀ i (j : ℕ) (h : j < (delBlock cw (φ i) (t i)).length),
    z (o i + j) = (delBlock cw (φ i) (t i))[j]

/-- An output of `δ(1, l)` on a bi-infinite message over the codewords `cw a` of length at most
`l` decomposes into the outputs of the codewords. -/
private theorem nonempty_blockParse {l : ℕ} {cw : Bool → List Bool}
    (hcw : ∀ a, (cw a).length ≤ l) (hpos : ∀ a, cw a ≠ []) {φ : ℤ → Bool} {z : ℤ → Bool}
    {D : Set ℤ} (hD : ∀ c : ℤ, IsWindowed 1 l {j : ℕ | c + j ∈ D}) {g : ℤ → ℤ}
    (hg : StrictMono g) (hr : Set.range g = Dᶜ)
    (hz : ∀ k, z k = zetaFlatten (fun i => cw (φ i)) (g k)) :
    Nonempty (BlockParse cw l φ z) := by
  obtain ⟨s, -, hs, hsh⟩ := exists_zetaFlatten_blockStart (φ := fun i => cw (φ i)) fun i => hpos _
  have hu : ∀ p (n : ℕ) (h : n < (cw (φ p)).length),
      zetaFlatten (fun i => cw (φ i)) (s p + n) = (cw (φ p))[n] := fun p n hn => by
    rw [← hsh, zetaFlatten_natCast (fun i => hpos _) (by simpa using hn)]
    simp
  have hbr : ∀ x, ∃ o, g (o - 1) < x ∧ x ≤ g o := fun x => by
    obtain ⟨b, hb, hb'⟩ := ZetaChannel.exists_bracket (fun p => hg (lt_add_one p)) (x - 1)
    exact ⟨b + 1, by simpa using (show g b < x by omega), by omega⟩
  choose o ho using fun p => hbr (s p)
  have key := fun p => ZetaChannel.exists_eraseIdxOpt_of_deletion hD hg hr hz (hcw (φ p)) (hu p)
    (ho p) (by rw [← hs]; exact ho (p + 1))
  choose t hv htD hso hout using key
  refine ⟨⟨t, o, hv, fun p => ?_, hso, hout⟩⟩
  refine delGap_of (hD (s p)) (k := 0) (hv p) (fun i hi => by simpa using htD p i hi) fun i hi => ?_
  have := htD (p + 1) i hi
  rw [hs] at this
  change s p + ((0 + (cw (φ p)).length + i : ℕ) : ℤ) ∈ D
  push_cast
  convert this using 1
  ring

/-- Decoding one codeword from the right: the output of a codeword together with the last output
letter of the previous codeword determines the codeword and the length of its output. -/
private theorem step413_rev : ∀ (a₁ a₂ b₁ b₂ : Bool) (t₁ t₂ u₁ u₂ : Option (Fin 5)),
    delValid cw413 a₁ t₁ → delValid cw413 a₂ t₂ → delValid cw413 b₁ u₁ → delValid cw413 b₂ u₂ →
    delGap cw413 5 b₁ u₁ t₁ → delGap cw413 5 b₂ u₂ t₂ →
    ((delBlock cw413 a₁ t₁).reverse ++ (delBlock cw413 b₁ u₁).reverse.take 1 <+:
        (delBlock cw413 a₂ t₂).reverse ++ (delBlock cw413 b₂ u₂).reverse.take 1 ∨
      (delBlock cw413 a₂ t₂).reverse ++ (delBlock cw413 b₂ u₂).reverse.take 1 <+:
        (delBlock cw413 a₁ t₁).reverse ++ (delBlock cw413 b₁ u₁).reverse.take 1) →
    a₁ = a₂ ∧ (delBlock cw413 a₁ t₁).length = (delBlock cw413 a₂ t₂).length := by
  decide +kernel

private theorem length_delBlock413 : ∀ (a : Bool) (t : Option (Fin 5)),
    3 ≤ (delBlock cw413 a t).length ∧ (delBlock cw413 a t).length ≤ 5 := by
  decide

/-- Two lists that agree with the same sequence are comparable for the prefix order. -/
private theorem prefix_or_prefix_of_getElem {L₁ L₂ : List α} {f : ℕ → α}
    (h₁ : ∀ j (h : j < L₁.length), L₁[j] = f j) (h₂ : ∀ j (h : j < L₂.length), L₂[j] = f j) :
    L₁ <+: L₂ ∨ L₂ <+: L₁ := by
  wlog hle : L₁.length ≤ L₂.length generalizing L₁ L₂
  · exact (this h₂ h₁ (by omega)).symm
  refine .inl (List.prefix_iff_eq_take.mpr (List.ext_getElem (by simp; omega) fun j hj hj' => ?_))
  rw [List.getElem_take, h₁, h₂]

/-- The outputs of two consecutive codewords. -/
private theorem BlockParse.getElem_append {φ z : ℤ → Bool} (P : BlockParse cw413 5 φ z) (i : ℤ)
    (j : ℕ)
    (h : j < (delBlock cw413 (φ i) (P.t i) ++ delBlock cw413 (φ (i + 1)) (P.t (i + 1))).length) :
    (delBlock cw413 (φ i) (P.t i) ++ delBlock cw413 (φ (i + 1)) (P.t (i + 1)))[j] =
      z (P.o i + j) := by
  rw [List.getElem_append]
  split_ifs with hj
  · exact (P.out i j hj).symm
  · rw [← P.out (i + 1) _ (by simp at h; omega), P.o_succ]
    congr 1
    omega

private theorem BlockParse.o_lt {φ z : ℤ → Bool} (P : BlockParse cw413 5 φ z) (i : ℤ) :
    P.o i < P.o (i + 1) := by
  have := (length_delBlock413 (φ i) (P.t i)).1
  rw [P.o_succ]
  omega

variable {φ ψ z : ℤ → Bool}

/-- A common cut point of two decompositions stays a common cut point after the next codeword,
and the codewords agree. -/
private theorem BlockParse.fwd (P : BlockParse cw413 5 φ z) (Q : BlockParse cw413 5 ψ z) {a b : ℤ}
    (h : P.o a = Q.o b) : φ a = ψ b ∧ P.o (a + 1) = Q.o (b + 1) := by
  have hL : ∀ {χ : ℤ → Bool} (R : BlockParse cw413 5 χ z) (i : ℤ) (j : ℕ)
      (hj : j < (delBlock cw413 (χ i) (R.t i) ++
        (delBlock cw413 (χ (i + 1)) (R.t (i + 1))).take 1).length),
      (delBlock cw413 (χ i) (R.t i) ++ (delBlock cw413 (χ (i + 1)) (R.t (i + 1))).take 1)[j] =
        z (R.o i + j) := by
    intro χ R i j hj
    rw [← R.getElem_append i j (by simp at hj ⊢; omega), List.getElem_append, List.getElem_append]
    split_ifs <;> simp
  obtain ⟨hab, hlen⟩ := step413 _ _ _ _ _ _ _ _ (P.valid a) (Q.valid b) (P.gap a) (Q.gap b)
    (prefix_or_prefix_of_getElem (f := fun j => z (P.o a + j)) (hL P a) (h ▸ hL Q b))
  refine ⟨hab, ?_⟩
  rw [P.o_succ, Q.o_succ, h, hlen]

/-- A common cut point of two decompositions is also one before the previous codeword, and the
previous codewords agree. -/
private theorem BlockParse.bwd (P : BlockParse cw413 5 φ z) (Q : BlockParse cw413 5 ψ z) {a b : ℤ}
    (h : P.o (a + 1) = Q.o (b + 1)) : φ a = ψ b ∧ P.o a = Q.o b := by
  have hL : ∀ {χ : ℤ → Bool} (R : BlockParse cw413 5 χ z) (i : ℤ) (j : ℕ)
      (hj : j < ((delBlock cw413 (χ i) (R.t i)).reverse ++
        (delBlock cw413 (χ (i - 1)) (R.t (i - 1))).reverse.take 1).length),
      ((delBlock cw413 (χ i) (R.t i)).reverse ++
        (delBlock cw413 (χ (i - 1)) (R.t (i - 1))).reverse.take 1)[j] =
        z (R.o (i + 1) - 1 - j) := by
    intro χ R i j hj
    have h1 := R.o_succ i
    have h2 := R.o_succ (i - 1)
    rw [sub_add_cancel] at h2
    have hl := (length_delBlock413 (χ (i - 1)) (R.t (i - 1))).1
    rw [List.getElem_append]
    split_ifs with hj'
    · simp only [List.length_reverse] at hj'
      rw [List.getElem_reverse]
      refine (R.out i _ ?_).symm.trans ?_
      congr 1
      push_cast [Nat.sub_sub,
        Nat.cast_sub (show j + 1 ≤ (delBlock cw413 (χ i) (R.t i)).length by omega)]
      omega
    · simp only [List.length_reverse] at hj' hj ⊢
      have hj2 : j = (delBlock cw413 (χ i) (R.t i)).length := by simp at hj; omega
      subst hj2
      rw [List.getElem_take, List.getElem_reverse]
      refine (R.out (i - 1) _ ?_).symm.trans ?_
      congr 1
      simp only [Nat.sub_self, Nat.sub_zero]
      push_cast [Nat.cast_sub (show 1 ≤ (delBlock cw413 (χ (i - 1)) (R.t (i - 1))).length by omega)]
      omega
  have hg : ∀ {χ : ℤ → Bool} (R : BlockParse cw413 5 χ z) (i : ℤ),
      delGap cw413 5 (χ (i - 1)) (R.t (i - 1)) (R.t i) := fun R i => by
    simpa using R.gap (i - 1)
  obtain ⟨hab, hlen⟩ := step413_rev _ _ _ _ _ _ _ _ (P.valid a) (Q.valid b) (P.valid (a - 1))
    (Q.valid (b - 1)) (hg P a) (hg Q b)
    (prefix_or_prefix_of_getElem (f := fun j => z (P.o (a + 1) - 1 - j)) (hL P a) (h ▸ hL Q b))
  refine ⟨hab, ?_⟩
  have := P.o_succ a
  have := Q.o_succ b
  omega

/-- All codewords of `example413` with at most one deleted position. -/
private def allDel413 : List (Bool × Option (Fin 5)) :=
  [false, true].flatMap fun a => (none :: (List.finRange 5).map some).map fun t => (a, t)

private theorem mem_allDel413 : ∀ (a : Bool) (t : Option (Fin 5)), (a, t) ∈ allDel413 := by
  decide

/-- The word `B` placed at position `p` agrees with the partially known word `S`. -/
private def fits (S : List (Option Bool)) (p : ℕ) (B : List Bool) : Bool :=
  (List.range B.length).all fun j => (S.getD (p + j) none).all (· == B.getD j false)

/-- Every decomposition into outputs of codewords that has a cut point at `p`, after a codeword
`prev` (if known), and agrees with `S` has a cut point in `T` before passing the end of `S`. -/
private def chk (S : List (Option Bool)) (T : List ℕ) :
    ℕ → ℕ → Option (Bool × Option (Fin 5)) → Bool
  | 0, p, _ => T.contains p
  | n + 1, p, prev => T.contains p || (decide (p < S.length) && allDel413.all fun x =>
      !(delValid cw413 x.1 x.2 && prev.all (fun y => delGap cw413 5 y.1 y.2 x.2) &&
        fits S p (delBlock cw413 x.1 x.2)) ||
      chk S T n (p + (delBlock cw413 x.1 x.2).length) (some x))

/-- Near a codeword `0001` (with at most one deleted letter) and the codeword before it, every
decomposition has a cut point at the start of one of the two codewords or at the end of the
second one. -/
private theorem window413 : ∀ (a : Bool) (t tA : Option (Fin 5)), delValid cw413 a t →
    delValid cw413 false tA → delGap cw413 5 a t tA → ∀ p : Fin 5,
    chk (List.replicate 4 none ++ (delBlock cw413 a t ++ delBlock cw413 false tA).map some)
      [4, 4 + (delBlock cw413 a t).length,
        4 + (delBlock cw413 a t).length + (delBlock cw413 false tA).length] 6 p none = true := by
  decide +kernel

/-- Soundness of `chk`: a decomposition `Q` with a cut point at `base + p` has a cut point at
`base + q` for some `q ∈ T`. -/
private theorem chk_sound {S : List (Option Bool)} {T : List ℕ} (Q : BlockParse cw413 5 ψ z)
    (base : ℤ) (hS : ∀ j c, S.getD j none = some c → z (base + j) = c) :
    ∀ (n : ℕ) (b : ℤ) (p : ℕ) (prev : Option (Bool × Option (Fin 5))), Q.o b = base + p →
      (∀ y, prev = some y → y = (ψ (b - 1), Q.t (b - 1))) → chk S T n p prev = true →
      ∃ q ∈ T, ∃ b', Q.o b' = base + q := by
  intro n
  induction n with
  | zero =>
    intro b p prev hb _ h
    exact ⟨p, by simpa [chk] using h, b, hb⟩
  | succ n ih =>
    intro b p prev hb hprev h
    simp only [chk, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    rcases h with h | ⟨-, h⟩
    · exact ⟨p, by simpa using h, b, hb⟩
    have hx := h (ψ b, Q.t b) (mem_allDel413 _ _)
    have hgap : prev.all (fun y => delGap cw413 5 y.1 y.2 (Q.t b)) = true := by
      rcases prev with _ | y
      · rfl
      · obtain rfl := hprev y rfl
        have := Q.gap (b - 1)
        rw [sub_add_cancel] at this
        exact this
    have hfits : fits S p (delBlock cw413 (ψ b) (Q.t b)) = true := by
      refine List.all_eq_true.mpr fun j hj => ?_
      rw [List.mem_range] at hj
      rcases hc : S.getD (p + j) none with _ | c
      · rfl
      · have := hS _ _ hc
        rw [Nat.cast_add, ← add_assoc, ← hb, Q.out b j hj] at this
        simp only [Option.all_some, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj,
          Option.getD_some, ← this, beq_self_eq_true]
    simp only [Q.valid b, hgap, hfits, Bool.and_self, Bool.not_true, Bool.false_eq_true,
      false_or] at hx
    exact ih (b + 1) (p + (delBlock cw413 (ψ b) (Q.t b)).length) (some (ψ b, Q.t b))
      (by rw [Q.o_succ, hb]; push_cast; ring) (by simp) hx

/-- Near a codeword `0001` of one decomposition, two decompositions of the same word have a
common cut point. -/
private theorem BlockParse.exists_cut (P : BlockParse cw413 5 φ z) (Q : BlockParse cw413 5 ψ z)
    {a : ℤ} (ha : φ a = false) : ∃ a' b, P.o a' = Q.o b := by
  have hQ : ∀ i, Q.o i < Q.o (i + 1) := Q.o_lt
  obtain ⟨b, hb₁, hb₂⟩ := ZetaChannel.exists_bracket hQ (P.o (a - 1))
  have hl := (length_delBlock413 (ψ b) (Q.t b)).2
  have hb₃ := Q.o_succ b
  set base := P.o (a - 1) - 4
  have h1 := P.o_succ (a - 1)
  have h2 := P.o_succ a
  rw [sub_add_cancel] at h1
  have hgap := P.gap (a - 1)
  rw [sub_add_cancel] at hgap
  have hva := P.valid a
  rw [ha] at hva h2
  have hS : ∀ (j : ℕ) c, (List.replicate 4 none ++ (delBlock cw413 (φ (a - 1)) (P.t (a - 1)) ++
      delBlock cw413 false (P.t a)).map some).getD j none = some c → z (base + j) = c := by
    intro j c hc
    rw [List.getD_eq_getElem?_getD] at hc
    rcases lt_or_ge j 4 with hj | hj
    · rw [List.getElem?_append_left (by simpa using hj)] at hc
      simp only [List.getElem?_replicate, hj, ↓reduceIte, Option.getD_some, reduceCtorEq] at hc
    · rw [List.getElem?_append_right (by simpa using hj), List.getElem?_map] at hc
      simp only [List.length_replicate] at hc
      rcases hm : (delBlock cw413 (φ (a - 1)) (P.t (a - 1)) ++
          delBlock cw413 false (P.t a))[j - 4]? with _ | c'
      · simp [hm] at hc
      · simp only [hm, Option.map_some, Option.getD_some, Option.some_inj] at hc
        obtain ⟨hlt, hc'⟩ := List.getElem?_eq_some_iff.mp hm
        have := P.getElem_append (a - 1) (j - 4) (by rw [sub_add_cancel, ha]; exact hlt)
        simp only [sub_add_cancel, ha] at this
        rw [hc', hc] at this
        rw [this]
        congr 1
        omega
  obtain ⟨q, hq, b', hb'⟩ := chk_sound Q base hS 6 b (Q.o b - base).toNat none
    (by omega) (by simp)
    (window413 _ _ _ (P.valid (a - 1)) hva hgap ⟨(Q.o b - base).toNat, by omega⟩)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact ⟨a - 1, b', by rw [hb']; push_cast; omega⟩
  · exact ⟨a, b', by rw [hb', h1]; push_cast; omega⟩
  · exact ⟨a + 1, b', by rw [hb', h2, h1]; push_cast; omega⟩

/-- Two decompositions of the same bi-infinite word into outputs of codewords of `example413`
come from equivalent sequences of codewords. -/
private theorem BlockParse.exists_shift (P : BlockParse cw413 5 φ z)
    (Q : BlockParse cw413 5 ψ z) : ∃ n, ∀ i, φ i = ψ (n + i) := by
  by_cases h : ∃ a b, P.o a = Q.o b
  · obtain ⟨a, b, h⟩ := h
    have hk : ∀ k : ℤ, P.o (a + k) = Q.o (b + k) := by
      intro k
      induction k using Int.induction_on with
      | zero => simpa using h
      | succ k ih => rw [← add_assoc, ← add_assoc]; exact (P.fwd Q ih).2
      | pred k ih =>
        refine (P.bwd Q (a := a + (-k - 1)) (b := b + (-k - 1)) ?_).2
        rwa [show a + (-k - 1) + 1 = a + -k by ring, show b + (-k - 1) + 1 = b + -k by ring]
    refine ⟨b - a, fun i => ?_⟩
    have := (P.fwd Q (hk (i - a))).1
    rwa [show a + (i - a) = i by ring, show b + (i - a) = b - a + i by ring] at this
  · simp only [not_exists] at h
    have h₁ : ∀ a, φ a = true := fun a => by
      by_contra ha
      obtain ⟨a', b, hab⟩ := P.exists_cut Q (by simpa using ha)
      exact h a' b hab
    have h₂ : ∀ b, ψ b = true := fun b => by
      by_contra hb
      obtain ⟨b', a, hab⟩ := Q.exists_cut P (by simpa using hb)
      exact h a b' hab.symm
    exact ⟨0, fun i => by rw [h₁, h₂]⟩

private theorem exists_eq_cw413 {φ : ℤ → List Bool} (h : ∀ i, φ i ∈ example413) :
    ∃ χ : ℤ → Bool, φ = fun i => cw413 (χ i) := by
  choose χ hχ using fun i => mem_example413.mp (h i)
  exact ⟨χ, funext hχ⟩

/-- The noiseless transmission of `[φ]`, shifted by `j`, as a deletion of no letters. -/
private theorem nonempty_blockParse413_of_eq {χ : ℤ → Bool} {y : ℤ → Bool} {j : ℤ}
    (h : ∀ i, zetaFlatten (fun i => cw413 (χ i)) i = y (j + i)) :
    Nonempty (BlockParse cw413 5 χ y) :=
  nonempty_blockParse (by decide) (by decide) (D := ∅) (fun _ _ => by simp)
    (g := fun k => k - j) (fun a b hab => by simpa using hab)
    (by ext x; simpa using ⟨x + j, by omega⟩) fun k => by
      rw [h]
      congr 1
      omega

/-- **[JurgensenKonstantinidis1997, Example 4.1(3)]** `K = {0001, 01011}` is a ζ-code, which
Definition 4.1 requires of a `(γ, ζ)`-correcting code. The proof (original) compares two
factorizations of a bi-infinite word as decompositions without deletions. -/
theorem isZetaCode_example413 : IsZetaCode example413 := by
  refine ⟨by simp [example413], fun y φ₁ hφ₁ φ₂ hφ₂ => ?_⟩
  obtain ⟨χ₁, rfl⟩ := exists_eq_cw413 hφ₁.1
  obtain ⟨χ₂, rfl⟩ := exists_eq_cw413 hφ₂.1
  obtain ⟨P⟩ := nonempty_blockParse413_of_eq hφ₁.2.choose_spec
  obtain ⟨Q⟩ := nonempty_blockParse413_of_eq hφ₂.2.choose_spec
  obtain ⟨n, hn⟩ := P.exists_shift Q
  exact ⟨n, fun i => by simp only [hn]⟩

/-- **[JurgensenKonstantinidis1997, Example 4.1(3)]** `K = {0001, 01011}` is
`(δ(1, 5), ζ)`-correcting: ζ-messages over `K` that are not equal up to a shift have disjoint
sets of outputs under the deletion channel `δ(1, 5)` on bi-infinite words. The source states the
claim without proof; the proof here is original (see the module documentation). -/
theorem ZetaChannel.isZetaCorrecting_deletion_example413 :
    (ZetaChannel.deletion 1 5 : ZetaChannel Bool).IsZetaCorrecting example413 := by
  refine ⟨isZetaCode_example413, ?_⟩
  rintro u ⟨φ₁, hφ₁, j₁, hj₁⟩ w ⟨φ₂, hφ₂, j₂, hj₂⟩ hne
  obtain ⟨χ₁, rfl⟩ := exists_eq_cw413 hφ₁
  obtain ⟨χ₂, rfl⟩ := exists_eq_cw413 hφ₂
  rw [← ZetaChannel.outputs_eq_of_shift _ hj₁, ← ZetaChannel.outputs_eq_of_shift _ hj₂]
  refine Set.disjoint_left.mpr fun z hz₁ hz₂ => hne ?_
  obtain ⟨D₁, hD₁, g₁, hg₁, hr₁, hz₁⟩ := ZetaChannel.mem_outputs_deletion.mp hz₁
  obtain ⟨D₂, hD₂, g₂, hg₂, hr₂, hz₂⟩ := ZetaChannel.mem_outputs_deletion.mp hz₂
  obtain ⟨P⟩ := nonempty_blockParse (by decide) (by decide) hD₁ hg₁ hr₁ hz₁
  obtain ⟨Q⟩ := nonempty_blockParse (by decide) (by decide) hD₂ hg₂ hr₂ hz₂
  obtain ⟨n, hn⟩ := P.exists_shift Q
  obtain ⟨c, hc⟩ := exists_position_of_shift (φ := fun i => cw413 (χ₂ i))
    (fun i => by cases χ₂ i <;> simp [cw413]) n
  refine ⟨j₂ + c - j₁, fun i => ?_⟩
  have h₁ := hj₁ (i - j₁)
  rw [show j₁ + (i - j₁) = i by omega, show (fun i => cw413 (χ₁ i)) =
    fun i => cw413 (χ₂ (n + i)) from funext fun i => by rw [hn], hc, hj₂] at h₁
  rw [← h₁]
  congr 1
  omega

end

namespace Channel

/-! ### Example 4.1(4) -/

/-- The code `{0011, 010111}` of Example 4.1(4). -/
def example414 : Set (List Bool) :=
  {[false, false, true, true], [false, true, false, true, true, true]}

/-- The codewords of `example414`. -/
private def cw414 : Bool → List Bool
  | false => [false, false, true, true]
  | true => [false, true, false, true, true, true]

private theorem mem_example414 {c : List Bool} : c ∈ example414 ↔ ∃ a, c = cw414 a := by
  constructor
  · rintro (rfl | rfl)
    exacts [⟨false, rfl⟩, ⟨true, rfl⟩]
  · rintro ⟨(_ | _), rfl⟩ <;> simp [example414, cw414]

private theorem exists_map_cw414 :
    ∀ L : List (List Bool), (∀ w ∈ L, w ∈ example414) → ∃ cs : List Bool, L = cs.map cw414
  | [], _ => ⟨[], rfl⟩
  | w :: L, h => by
    obtain ⟨a, rfl⟩ := mem_example414.mp (h w (by simp))
    obtain ⟨cs, rfl⟩ := exists_map_cw414 L fun v hv => h v (by simp [hv])
    exact ⟨a :: cs, rfl⟩

/-- **[JurgensenKonstantinidis1997, Example 4.1(4)]** `K = {0011, 010111}` is an ω-code. -/
theorem isOmegaCode_example414 : IsOmegaCode example414 := by
  refine IsPrefixFree.isOmegaCode ?_ (by simp [example414])
  rintro x (rfl | rfl) y (rfl | rfl) h <;> first | rfl | exact absurd h (by decide)

/-- The output of the last codeword `cw414 a` of a message, preceded by the output of the
codeword before it, if any. -/
private def ctx414 (a : Bool) (t : Option (Fin 6)) : Option (Bool × Option (Fin 6)) → List Bool
  | none => delBlock cw414 a t
  | some (b, u) => delBlock cw414 b u ++ delBlock cw414 a t

/-- The deletion in the codeword before the last one is valid and far enough from `t`. -/
private def prevValid414 (t : Option (Fin 6)) : Option (Bool × Option (Fin 6)) → Bool
  | none => true
  | some (b, u) => delValid cw414 b u && delGap cw414 6 b u t

set_option synthInstance.maxSize 1024 in
/-- One step of the decoding from the right: the outputs of the last two codewords determine the
last codeword and the length of its output. When there is no codeword before the last one
(`p = none`), its output is the whole output. -/
private theorem step414 : ∀ (a₁ a₂ : Bool) (t₁ t₂ : Option (Fin 6))
    (p₁ p₂ : Option (Bool × Option (Fin 6))), delValid cw414 a₁ t₁ → delValid cw414 a₂ t₂ →
    prevValid414 t₁ p₁ → prevValid414 t₂ p₂ →
    (ctx414 a₁ t₁ p₁ <:+ ctx414 a₂ t₂ p₂ ∧ (p₁ = none → ctx414 a₁ t₁ p₁ = ctx414 a₂ t₂ p₂) ∨
      ctx414 a₂ t₂ p₂ <:+ ctx414 a₁ t₁ p₁ ∧ (p₂ = none → ctx414 a₁ t₁ p₁ = ctx414 a₂ t₂ p₂)) →
    a₁ = a₂ ∧ (delBlock cw414 a₁ t₁).length = (delBlock cw414 a₂ t₂).length := by
  decide +kernel

private theorem delBlock_ne_nil414 :
    ∀ (a : Bool) (t : Option (Fin 6)), delValid cw414 a t → delBlock cw414 a t ≠ [] := by
  decide

/-- The output of a message `cs ++ [a]` ends with the output of its last two codewords. -/
private theorem decomp414 {D : Set ℕ} (hD : IsWindowed 1 6 D) (cs : List Bool) (a : Bool) :
    ∃ (t : Option (Fin 6)) (p : Option (Bool × Option (Fin 6))) (X : List Bool),
      delValid cw414 a t ∧ prevValid414 t p ∧ (p = none → X = []) ∧
      eraseFrom D 0 ((cs ++ [a]).map cw414).flatten =
        eraseFrom D 0 (cs.map cw414).flatten ++ delBlock cw414 a t ∧
      eraseFrom D 0 (cs.map cw414).flatten ++ delBlock cw414 a t = X ++ ctx414 a t p := by
  have hcw : ∀ a, (cw414 a).length ≤ 6 := by decide
  obtain ⟨t, (hv : delValid cw414 a t), het, ht⟩ :=
    exists_eraseFrom_eq_eraseIdxOpt hD (cs.map cw414).flatten.length (hcw a)
  have h1 : eraseFrom D 0 ((cs ++ [a]).map cw414).flatten =
      eraseFrom D 0 (cs.map cw414).flatten ++ delBlock cw414 a t := by
    rw [List.map_append, List.flatten_append, eraseFrom_append, zero_add, List.map_singleton,
      List.flatten_singleton, het]
  rcases List.eq_nil_or_concat cs with rfl | ⟨cs', b, rfl⟩
  · exact ⟨t, none, [], hv, rfl, fun _ => rfl, h1, rfl⟩
  · obtain ⟨u, (hvu : delValid cw414 b u), heu, hu⟩ :=
      exists_eraseFrom_eq_eraseIdxOpt hD (cs'.map cw414).flatten.length (hcw b)
    have hlen : ((cs' ++ [b]).map cw414).flatten.length =
        (cs'.map cw414).flatten.length + (cw414 b).length := by simp
    refine ⟨t, some (b, u), eraseFrom D 0 (cs'.map cw414).flatten, hv, ?_, by simp, h1, ?_⟩
    · simp only [List.concat_eq_append] at ht
      simp only [prevValid414, hvu, Bool.true_and]
      exact delGap_of hD hvu hu fun i hi => hlen ▸ ht i hi
    · rw [List.concat_eq_append, List.map_append, List.flatten_append, eraseFrom_append,
        zero_add, List.map_singleton, List.flatten_singleton, heu, ctx414, List.append_assoc]

/-- Two finite messages over `example414` with a common output under `δ(1, 6)` coincide. -/
private theorem eq_of_eraseFrom_eq414 {D₁ D₂ : Set ℕ} (hD₁ : IsWindowed 1 6 D₁)
    (hD₂ : IsWindowed 1 6 D₂) (cs₁ : List Bool) : ∀ cs₂ : List Bool,
      eraseFrom D₁ 0 (cs₁.map cw414).flatten = eraseFrom D₂ 0 (cs₂.map cw414).flatten →
        cs₁ = cs₂ := by
  induction cs₁ using List.reverseRecOn with
  | nil =>
    intro cs₂ h
    rcases List.eq_nil_or_concat cs₂ with rfl | ⟨cs₂', a₂, rfl⟩
    · rfl
    · obtain ⟨t, -, -, hv, -, -, he, -⟩ := decomp414 hD₂ cs₂' a₂
      rw [List.concat_eq_append, he] at h
      exact absurd (List.append_eq_nil_iff.mp h.symm).2 (delBlock_ne_nil414 a₂ t hv)
  | append_singleton cs₁' a₁ ih =>
    intro cs₂ h
    obtain ⟨t₁, p₁, X₁, hv₁, hp₁, hX₁, he₁, hc₁⟩ := decomp414 hD₁ cs₁' a₁
    rcases List.eq_nil_or_concat cs₂ with rfl | ⟨cs₂', a₂, rfl⟩
    · rw [he₁] at h
      exact absurd (List.append_eq_nil_iff.mp h).2 (delBlock_ne_nil414 a₁ t₁ hv₁)
    obtain ⟨t₂, p₂, X₂, hv₂, hp₂, hX₂, he₂, hc₂⟩ := decomp414 hD₂ cs₂' a₂
    rw [List.concat_eq_append] at h ⊢
    set z := eraseFrom D₁ 0 ((cs₁' ++ [a₁]).map cw414).flatten
    have hz₁ : z = X₁ ++ ctx414 a₁ t₁ p₁ := he₁.trans hc₁
    have hz₂ : z = X₂ ++ ctx414 a₂ t₂ p₂ := h.trans (he₂.trans hc₂)
    have hs₁ : ctx414 a₁ t₁ p₁ <:+ z := hz₁ ▸ List.suffix_append _ _
    have hs₂ : ctx414 a₂ t₂ p₂ <:+ z := hz₂ ▸ List.suffix_append _ _
    have hcmp : ctx414 a₁ t₁ p₁ <:+ ctx414 a₂ t₂ p₂ ∧
          (p₁ = none → ctx414 a₁ t₁ p₁ = ctx414 a₂ t₂ p₂) ∨
        ctx414 a₂ t₂ p₂ <:+ ctx414 a₁ t₁ p₁ ∧
          (p₂ = none → ctx414 a₁ t₁ p₁ = ctx414 a₂ t₂ p₂) := by
      rcases le_total (ctx414 a₁ t₁ p₁).length (ctx414 a₂ t₂ p₂).length with hle | hle
      · refine .inl ⟨List.suffix_of_suffix_length_le hs₁ hs₂ hle, fun hp => ?_⟩
        rw [hX₁ hp, List.nil_append] at hz₁
        exact (List.suffix_of_suffix_length_le hs₁ hs₂ hle).eq_of_length
          (le_antisymm hle (hz₁ ▸ hs₂.length_le))
      · refine .inr ⟨List.suffix_of_suffix_length_le hs₂ hs₁ hle, fun hp => ?_⟩
        rw [hX₂ hp, List.nil_append] at hz₂
        exact ((List.suffix_of_suffix_length_le hs₂ hs₁ hle).eq_of_length
          (le_antisymm hle (hz₂ ▸ hs₁.length_le))).symm
    obtain ⟨rfl, hlen⟩ := step414 a₁ a₂ t₁ t₂ p₁ p₂ hv₁ hv₂ hp₁ hp₂ hcmp
    rw [he₁, he₂] at h
    rw [ih cs₂' (List.append_inj' h hlen).1]

/-- **[JurgensenKonstantinidis1997, Example 4.1(4)]** The code `K = {0011, 010111}` is
`(δ(1, 6), *)`-correcting. The source gives no proof. The proof here is original: reading two
factorizations of a common output codeword by codeword from the right end, the outputs of the
last two codewords determine the last codeword and the length of its output (a finite check). -/
theorem isCorrecting_deletion_example414 :
    (deletion 1 6 : Channel Bool).IsCorrecting example414 := by
  refine ⟨isOmegaCode_example414.isUniquelyDecodable, ?_⟩
  rintro _ ⟨L₁, h₁, rfl⟩ _ ⟨L₂, h₂, rfl⟩ hne
  obtain ⟨cs₁, rfl⟩ := exists_map_cw414 L₁ h₁
  obtain ⟨cs₂, rfl⟩ := exists_map_cw414 L₂ h₂
  refine Set.disjoint_left.mpr fun z hz₁ hz₂ => hne ?_
  obtain ⟨D₁, hD₁, hdel₁⟩ := mem_outputs_deletion.mp hz₁
  obtain ⟨D₂, hD₂, hdel₂⟩ := mem_outputs_deletion.mp hz₂
  cases z with
  | inf s => exact hdel₁.elim
  | fin z =>
    have e₁ : z = eraseFrom D₁ 0 (cs₁.map cw414).flatten := hdel₁
    have e₂ : z = eraseFrom D₂ 0 (cs₂.map cw414).flatten := hdel₂
    rw [eq_of_eraseFrom_eq414 hD₁ hD₂ cs₁ cs₂ (e₁.symm.trans e₂)]

/-- Deleting the same letters from each of `n` consecutive copies of `x`. -/
private theorem eraseFrom_flatten_replicate {D : Set ℕ} {x y : List α} {k : ℕ}
    (h : ∀ i, eraseFrom D (k + i * x.length) x = y) :
    ∀ n, eraseFrom D k (List.replicate n x).flatten = (List.replicate n y).flatten
  | 0 => rfl
  | n + 1 => by
    rw [List.replicate_succ', List.flatten_append, eraseFrom_append,
      eraseFrom_flatten_replicate h n, List.replicate_succ', List.flatten_append]
    simp [h n]

private theorem take_cons_const (x y : α) (n : ℕ) :
    (x ::ω const y).take (n + 1) = x :: List.replicate n y := by
  rw [take_succ, head_cons, tail_cons, take_const]

private theorem length_cons_const_pos {x y : List α} (hx : 0 < x.length) (hy : 0 < y.length) :
    ∀ k, 0 < ((x ::ω const y) k).length
  | 0 => hx
  | _ + 1 => hy

/-- A prefix of a prefix of `s` is a prefix of `s`. -/
private theorem exists_take_eq_of_prefix {s : ωSequence α} {w : List α} {m : ℕ}
    (h : w <+: s.take m) : ∃ k, w = s.take k :=
  ⟨_, (List.prefix_iff_eq_take.mp h).trans take_take⟩

/-- The common output `(0011)(10111)^ω` of Example 4.1(4), factored as written. -/
private def out414 : ωSequence (List Bool) :=
  [false, false, true, true] ::ω const [true, false, true, true, true]

private theorem flatten_take_out414 (n : ℕ) : (out414.take (n + 1)).flatten =
    [false, false, true, true] ++ (List.replicate n [true, false, true, true, true]).flatten := by
  rw [out414, take_cons_const, List.flatten_cons]

/-- Deleting the first letter of every copy of `010111` turns `(0011)(010111)^ω` into
`(0011)(10111)^ω`. -/
private theorem isDeletion_example414_left :
    IsDeletion {j | 4 ≤ j ∧ j % 6 = 4} (.inf (cw414 false ::ω const (cw414 true)).flatten)
      (.inf out414.flatten) := by
  have hpos := length_cons_const_pos (x := cw414 false) (y := cw414 true) (by decide) (by decide)
  have hpos' : ∀ k, 0 < (out414 k).length :=
    length_cons_const_pos (x := [false, false, true, true]) (y := [true, false, true, true, true])
      (by decide) (by decide)
  refine isDeletion_inf_inf_iff.mpr ⟨Set.infinite_of_forall_exists_gt fun a =>
    ⟨6 * a + 6, by simp, by omega⟩, fun n =>
      ⟨_, (Nat.le_succ n).trans ((cumLen_strictMono hpos).id_le (n + 1)),
      out414.cumLen (n + 1), ?_⟩⟩
  rw [← flatten_take hpos, ← flatten_take hpos', flatten_take_out414, take_cons_const,
    List.flatten_cons, eraseFrom_append]
  congr 1
  · simp [eraseFrom, cw414]
  · refine eraseFrom_flatten_replicate (fun i => ?_) n
    rw [eraseFrom_congr (D' := {0 + (cw414 false).length + i * (cw414 true).length + 0})
      fun j hj hj' => by simp [cw414] at hj hj' ⊢; omega, eraseFrom_singleton]
    rfl

/-- Deleting the second letter of the first `010111` and the third letter of every later copy
turns `(010111)^ω` into `(00111)(01111)^ω = (0011)(10111)^ω`. -/
private theorem isDeletion_example414_right :
    IsDeletion {j | j = 1 ∨ 8 ≤ j ∧ j % 6 = 2} (.inf (const (cw414 true)).flatten)
      (.inf out414.flatten) := by
  have hpos : ∀ k, 0 < (const (cw414 true) k).length := fun k => by rw [get_const]; decide
  have hpos' : ∀ k, 0 < (out414 k).length :=
    length_cons_const_pos (x := [false, false, true, true]) (y := [true, false, true, true, true])
      (by decide) (by decide)
  have hshift : ∀ n, [true] ++ (List.replicate n [false, true, true, true, true]).flatten =
      (List.replicate n [true, false, true, true, true]).flatten ++ [true] := fun n => by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.replicate_succ, List.replicate_succ, List.flatten_cons, List.flatten_cons,
        ← List.append_assoc, show [true] ++ [false, true, true, true, true] =
          [true, false, true, true, true] ++ [true] from rfl, List.append_assoc, ih,
        List.append_assoc]
  refine isDeletion_inf_inf_iff.mpr ⟨Set.infinite_of_forall_exists_gt fun a =>
    ⟨6 * a + 6, by simp, by omega⟩, fun n =>
      ⟨_, (Nat.le_succ n).trans ((cumLen_strictMono hpos).id_le (n + 1)),
      exists_take_eq_of_prefix (m := out414.cumLen (n + 2)) ?_⟩⟩
  rw [← flatten_take hpos, ← flatten_take hpos', flatten_take_out414, take_const,
    List.replicate_succ, List.flatten_cons, eraseFrom_append,
    eraseFrom_flatten_replicate (y := [false, true, true, true, true]) (fun i => ?_) n]
  · rw [show eraseFrom {j | j = 1 ∨ 8 ≤ j ∧ j % 6 = 2} 0 (cw414 true) =
        [false, false, true, true] ++ [true] by simp [eraseFrom, cw414], List.append_assoc,
      hshift, List.replicate_succ', List.flatten_append, ← List.append_assoc]
    exact (List.prefix_append_right_inj _).mpr (by simp)
  · rw [eraseFrom_congr (D' := {0 + (cw414 true).length + i * (cw414 true).length + 2})
      fun j hj hj' => by simp [cw414] at hj hj' ⊢; omega, eraseFrom_singleton]
    rfl

/-- **[JurgensenKonstantinidis1997, Example 4.1(4)]** The code `K = {0011, 010111}` is not
`(δ(1, 6), ω)`-correcting: `(0011)(10111)^ω = (00111)(01111)^ω` is an output on both
`(0011)(010111)^ω` and `(010111)^ω`. -/
theorem not_isOmegaCorrecting_deletion_example414 :
    ¬(deletion 1 6 : Channel Bool).IsOmegaCorrecting example414 := by
  intro h
  have hmem : ∀ k, (cw414 false ::ω const (cw414 true)) k ∈ example414
    | 0 => mem_example414.mpr ⟨false, rfl⟩
    | _ + 1 => mem_example414.mpr ⟨true, rfl⟩
  have hne : (WordSchema.inf (cw414 false ::ω const (cw414 true)).flatten) ≠
      .inf (const (cw414 true)).flatten := fun h => by
    injection h with h
    have e₁ : (cw414 false ::ω const (cw414 true)).flatten 1 = false :=
      flatten_get_add (n := 0) (k := 1) _ (by decide)
        (length_cons_const_pos (x := cw414 false) (y := cw414 true) (by decide) (by decide))
    have e₂ : (const (cw414 true)).flatten 1 = true :=
      flatten_get_add (n := 0) (k := 1) _ (by decide) fun k => by rw [get_const]; decide
    exact absurd (e₁.symm.trans (h ▸ e₂)) (by decide)
  refine Set.disjoint_left.mp (h.2 _ ⟨_, hmem, rfl⟩ _
    ⟨_, fun _ => mem_example414.mpr ⟨true, rfl⟩, rfl⟩ hne)
    (mem_outputs_deletion.mpr ⟨_, isWindowed_one_iff.mpr fun i hi j hj hij => by
      simp only [Set.mem_ofPred_eq] at hi hj; omega, isDeletion_example414_left⟩)
    (mem_outputs_deletion.mpr ⟨_, isWindowed_one_iff.mpr fun i hi j hj hij => by
      simp only [Set.mem_ofPred_eq] at hi hj; omega, isDeletion_example414_right⟩)

end Channel

end Cslib.Language
