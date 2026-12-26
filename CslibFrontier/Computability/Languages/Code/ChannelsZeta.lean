/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.Code.ChannelsDeletion
import Mathlib.Order.Int.LeastGreatest
import Mathlib.Tactic.Ring

/-!
# Channels on bi-infinite messages

Jürgensen and Konstantinidis [JurgensenKonstantinidis1997, §3] define a channel as a binary
relation on the instances of all word schemata (Definition 3.1, p. 522), and `(γ, η)`-correcting
codes for `η ∈ {*, ω, -ω, ≤ω, ≤-ω, ζ, ≤ζ}` (Definition 4.1, p. 531). The module Channels models
channels on instances of finite and right-infinite word schemata. This file adds the part of a
channel on instances of bi-infinite word schemata, which is all that Definition 4.1 uses for
`η = ζ`: by condition `𝒫₀` (p. 523) a P-channel turns bi-infinite inputs into bi-infinite
outputs.

An instance `[y, n]` of a bi-infinite word schema `y : ℤ → α` is the map `i ↦ y (i - n)` on `ℤ`
(p. 517), so the instances of bi-infinite word schemata are exactly the maps `ℤ → α`.

## Main definitions

* `ZetaChannel α`: a channel on instances of bi-infinite word schemata (Definition 3.1).
* `ZetaChannel.outputs`: the possible outputs `⟨y⟩_γ` on a bi-infinite word schema `y` (p. 522).
* `zetaMessages K`: the ζ-messages over `K`, the bi-infinite word schemata with a factorization
  over `K` (p. 525).
* `ZetaChannel.IsZetaCorrecting`: `(γ, ζ)`-correcting codes (Definition 4.1(b) for `η = ζ`).
* `ZetaChannel.deletion m l`: the deletion channel `δ(m, l)` (module ChannelsDeletion) on
  bi-infinite words: it deletes the letters at a set of positions of which any `l` consecutive
  ones contain at most `m`, and it may deliver the output at any time.

## Main results

* `ZetaChannel.outputs_eq_of_shift`: shifting the input does not change the outputs.
* `ZetaChannel.mem_outputs_deletion`: the outputs of `δ(m, l)` on `y` are the words obtained
  from `y` by deleting the letters at a windowed set of positions, read without a time shift.
* `ZetaChannel.exists_eraseIdxOpt_of_deletion`: under `δ(1, l)`, a factor of length at most `l`
  of a bi-infinite input loses at most one letter, and the rest is a contiguous factor of the
  output.

Example 4.1(3) for `η = ζ` is proved in module ChannelsDeletionExamples.

## References

* [JurgensenKonstantinidis1997] H. Jürgensen and S. Konstantinidis, *Codes*, in Handbook of
  Formal Languages, Vol. 1, Ch. 8, §§2–4.
-/

@[expose] public section

namespace Cslib.Language

variable {α : Type*}

/-- A channel over `α` [JurgensenKonstantinidis1997, Definition 3.1], restricted to instances of
bi-infinite word schemata: `γ y' y` means that upon input `y` the channel could output `y'`. The
instance `[y, n]` of a bi-infinite word schema `y` is the map `i ↦ y (i - n)`. -/
abbrev ZetaChannel (α : Type*) := (ℤ → α) → (ℤ → α) → Prop

/-- The ζ-messages over `K` [JurgensenKonstantinidis1997, p. 525]: the bi-infinite word schemata
with a factorization over `K`. The source takes one fixed word schema `S(w)` for every
bi-infinite word `w`; here every word schema of `w` is a ζ-message. -/
def zetaMessages [Inhabited α] (K : Set (List α)) : Set (ℤ → α) :=
  {y | (zetaFactorizations K y).Nonempty}

namespace ZetaChannel

variable (γ : ZetaChannel α)

/-- The possible outputs `⟨y⟩_γ` of `γ` on a bi-infinite word schema `y`
[JurgensenKonstantinidis1997, p. 522]: the word schemata `y'` such that `([y', n'] | [y, n]) ∈ γ`
for some times `n`, `n'`. -/
def outputs (y : ℤ → α) : Set (ℤ → α) :=
  {y' | ∃ n n' : ℤ, γ (fun i => y' (i - n')) (fun i => y (i - n))}

/-- The outputs of `γ` do not change when the input word schema is shifted: `y` and its shifts
have the same instances. -/
theorem outputs_eq_of_shift {u v : ℤ → α} {j : ℤ} (h : ∀ i, v i = u (j + i)) :
    γ.outputs v = γ.outputs u := by
  ext y'
  constructor
  · rintro ⟨n, n', hγ⟩
    refine ⟨n - j, n', ?_⟩
    convert hγ using 2 with i
    rw [h]
    congr 1
    omega
  · rintro ⟨n, n', hγ⟩
    refine ⟨n + j, n', ?_⟩
    convert hγ using 2 with i
    rw [h]
    congr 1
    omega

/-- [JurgensenKonstantinidis1997, Definition 4.1(b), `η = ζ`] `K` is `(γ, ζ)`-correcting: a
ζ-code such that ζ-messages that are not equivalent (not equal up to a shift of the positions)
have disjoint sets of outputs. The source requires `⟨u⟩_γ ∩ ⟨w⟩_γ = ∅` for different ζ-messages
`u`, `w` in `S(K^ζ)`, which contains one word schema per bi-infinite word; as the output sets
`⟨y⟩_γ` are closed under shifts and do not change when `y` is shifted, the two readings agree. -/
def IsZetaCorrecting [Inhabited α] (K : Set (List α)) : Prop :=
  IsZetaCode K ∧ ∀ u ∈ zetaMessages K, ∀ w ∈ zetaMessages K, (¬∃ j : ℤ, ∀ i, u i = w (j + i)) →
    Disjoint (γ.outputs u) (γ.outputs w)

/-- The deletion channel `δ(m, l)` (`Channel.deletion`) on bi-infinite words: the output lists
the letters of the input at the positions outside a set `D`, in order, where any `l` consecutive
positions contain at most `m` positions of `D`. As in `Channel.deletion`, this formalization of
the informal description of [JurgensenKonstantinidis1997, p. 534] is our own. The source only
uses `m < l`. For `m ≥ l` a set `D` may contain all positions from some point on (or up to some
point); then no `g` enumerates `Dᶜ` and such deletions have no output here, since their results
are not bi-infinite words. For `m < l`, `Dᶜ` is unbounded in both directions. -/
def deletion (m l : ℕ) : ZetaChannel α :=
  fun y' y => ∃ D : Set ℤ, (∀ c : ℤ, IsWindowed m l {j : ℕ | c + j ∈ D}) ∧
    ∃ g : ℤ → ℤ, StrictMono g ∧ Set.range g = Dᶜ ∧ ∀ k, y' k = y (g k)

/-- The outputs of `δ(m, l)` on `y` are obtained by deleting the letters at a windowed set of
positions; the times of input and output play no role. -/
theorem mem_outputs_deletion {m l : ℕ} {y y' : ℤ → α} :
    y' ∈ (deletion m l).outputs y ↔ ∃ D : Set ℤ, (∀ c : ℤ, IsWindowed m l {j : ℕ | c + j ∈ D}) ∧
      ∃ g : ℤ → ℤ, StrictMono g ∧ Set.range g = Dᶜ ∧ ∀ k, y' k = y (g k) := by
  constructor
  · rintro ⟨n, n', D, hD, g, hg, hr, hy⟩
    refine ⟨(· + n) ⁻¹' D, fun c => ?_, fun k => g (k + n') - n, fun a b hab => ?_, ?_, fun k => ?_⟩
    · simpa only [Set.mem_preimage, add_right_comm] using hD (c + n)
    · simpa using hg (show a + n' < b + n' by omega)
    · ext x
      simp only [Set.mem_range, Set.mem_compl_iff, Set.mem_preimage]
      rw [← Set.mem_compl_iff, ← hr]
      exact ⟨fun ⟨k, hk⟩ => ⟨k + n', by omega⟩, fun ⟨k, hk⟩ => ⟨k - n', by simp [hk]⟩⟩
    · simpa using hy (k + n')
  · rintro ⟨D, hD, g, hg, hr, hy⟩
    exact ⟨0, 0, D, hD, g, hg, hr, fun k => by simpa using hy k⟩

/-! ### Outputs of `δ(1, l)`, block by block -/

/-- A function on `ℤ` that increases at every step brackets every integer. -/
theorem exists_bracket {f : ℤ → ℤ} (hf : ∀ p, f p < f (p + 1)) (x : ℤ) :
    ∃ b, f b ≤ x ∧ x < f (b + 1) := by
  have key : ∀ n : ℕ, ∀ a, f a + n ≤ f (a + n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro a
      have := hf (a + n)
      have := ih a
      push_cast
      rw [show a + ((n : ℤ) + 1) = a + n + 1 by ring]
      omega
  obtain ⟨b, hb, hmax⟩ := Int.exists_greatest_of_bdd (P := fun b => f b ≤ x)
    ⟨max 0 (x - f 0), fun z hz => by
      by_contra h
      have := key z.toNat 0
      simp only [zero_add] at this
      rw [Int.toNat_of_nonneg (by omega)] at this
      omega⟩
    ⟨-((f 0 - x).toNat : ℤ), by
      have := key (f 0 - x).toNat (-((f 0 - x).toNat : ℤ))
      rw [neg_add_cancel] at this
      omega⟩
  exact ⟨b, hb, not_le.mp fun h => by have := hmax _ h; omega⟩

/-- Two brackets of the same integer by a strictly increasing function coincide. -/
private theorem bracket_unique {g : ℤ → ℤ} (hg : StrictMono g) {x a b : ℤ}
    (ha : g (a - 1) < x ∧ x ≤ g a) (hb : g (b - 1) < x ∧ x ≤ g b) : a = b := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have := hg.monotone (show a ≤ b - 1 by omega); omega
  · have := hg.monotone (show b ≤ a - 1 by omega); omega

/-- Reading a bi-infinite deletion from the input position `x` on, where `o` is the first output
position that comes from `x` or later, gives a deletion from a right-infinite word. -/
private theorem exists_suffix_of_bracket {D : Set ℤ} {g : ℤ → ℤ} (hg : StrictMono g)
    (hr : Set.range g = Dᶜ) {x o : ℤ} (ho : g (o - 1) < x ∧ x ≤ g o) :
    ∃ g' : ℕ → ℕ, StrictMono g' ∧ Set.range g' = {j : ℕ | x + j ∈ D}ᶜ ∧
      ∀ n, (g' n : ℤ) = g (o + n) - x := by
  have hge : ∀ n : ℕ, x ≤ g (o + n) := fun n => ho.2.trans (hg.monotone (by omega))
  refine ⟨fun n => (g (o + n) - x).toNat, fun a b hab => ?_, ?_,
    fun n => by have := hge n; dsimp only; omega⟩
  · dsimp only
    have := hg (show o + a < o + b by omega)
    have := hge a
    have := hge b
    omega
  · ext j
    simp only [Set.mem_range, Set.mem_compl_iff, Set.mem_ofPred_eq]
    rw [← Set.mem_compl_iff, ← hr]
    constructor
    · rintro ⟨n, rfl⟩
      exact ⟨o + n, by have := hge n; omega⟩
    · rintro ⟨k, hk⟩
      have hko : o ≤ k := by
        by_contra h
        have := hg.monotone (show k ≤ o - 1 by omega)
        have := ho.1
        omega
      exact ⟨(k - o).toNat, by rw [Int.toNat_of_nonneg (by omega), add_sub_cancel, hk]; omega⟩

/-- Under `δ(1, l)`, a word `w` of length at most `l` at the input positions from `x` on loses at
most one letter, and what remains is the output between the first output positions `o` and `o'`
that come from `x` or later and from `x + |w|` or later. -/
theorem exists_eraseIdxOpt_of_deletion {l : ℕ} {D : Set ℤ}
    (hD : ∀ c : ℤ, IsWindowed 1 l {j : ℕ | c + j ∈ D}) {g : ℤ → ℤ} (hg : StrictMono g)
    (hr : Set.range g = Dᶜ) {u z : ℤ → α} (hz : ∀ k, z k = u (g k)) {w : List α}
    (hw : w.length ≤ l) {x o o' : ℤ} (hu : ∀ (n : ℕ) (h : n < w.length), u (x + n) = w[n])
    (ho : g (o - 1) < x ∧ x ≤ g o) (ho' : g (o' - 1) < x + w.length ∧ x + w.length ≤ g o') :
    ∃ t : Option (Fin l), (t.all fun i => i.val < w.length) ∧
      (∀ i : Fin l, t = some i → x + (i : ℕ) ∈ D) ∧ o' = o + (eraseIdxOpt w t).length ∧
      ∀ (j : ℕ) (h : j < (eraseIdxOpt w t).length), z (o + j) = (eraseIdxOpt w t)[j] := by
  obtain ⟨g', hmono, hrange, hg'e⟩ := exists_suffix_of_bracket hg hr ho
  obtain ⟨k, hk, hkg⟩ := eraseFrom_take_eq_take_of_strictMono
    (s := ⟨fun n => u (x + n)⟩) (s' := ⟨fun n => z (o + n)⟩) hmono hrange (fun n => by
      change z (o + (n : ℤ)) = u (x + ((g' n : ℕ) : ℤ))
      rw [hz, hg'e]; ring_nf) w.length
  have htake : ωSequence.take w.length (⟨fun n => u (x + n)⟩ : ωSequence α) = w := by
    refine List.ext_getElem (by simp) fun n h₁ h₂ => ?_
    have := ωSequence.getElem?_take (s := (⟨fun n => u (x + n)⟩ : ωSequence α)) h₂
    rw [List.getElem?_eq_getElem h₁] at this
    rw [Option.some_inj.mp this]
    exact hu n h₂
  rw [htake] at hk
  obtain ⟨t, hv, het, htD⟩ := exists_eraseFrom_eq_eraseIdxOpt (hD x) 0 hw
  rw [het] at hk
  have hlen : (eraseIdxOpt w t).length = k := by simpa using congrArg List.length hk
  refine ⟨t, hv, fun i hi => by simpa using htD i hi, ?_, fun j hj => ?_⟩
  · rw [hlen]
    refine bracket_unique hg ho' ⟨?_, ?_⟩
    · rcases Nat.eq_zero_or_pos k with h0 | h0
      · subst h0
        have := ho.1
        simp only [Nat.cast_zero, add_zero]
        omega
      · have := (hkg (k - 1)).mpr (by omega)
        have := hg'e (k - 1)
        rw [show o + (k : ℤ) - 1 = o + ((k - 1 : ℕ) : ℤ) by omega]
        omega
    · have := (hkg k).not.mpr (lt_irrefl k)
      have := hg'e k
      omega
  · have := ωSequence.getElem?_take (s := (⟨fun n => z (o + n)⟩ : ωSequence α))
      (show j < k by rw [← hlen]; exact hj)
    rw [← hk, List.getElem?_eq_getElem hj] at this
    exact (Option.some_inj.mp this).symm

end ZetaChannel

end Cslib.Language
