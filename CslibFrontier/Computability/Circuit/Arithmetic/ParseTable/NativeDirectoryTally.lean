/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeClaimTally
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeDirectoryReceivedTape

/-!
# The selected sum as a tally of local counts on the directory tape

The tally of `NativeLocalTally` asks that a tape which is locally clean at every vertex be clean.
On the directory received tape, cleanliness has a public part, `PubOK`, which no vertex reads:
the bound on the total of the guessed widths and the zero tail. The variant here adds a public
indicator `pub` to the tally. A tape passing the public check and locally clean at every vertex
is clean, a nonzero count at a tape passing the public check forces the local cleanliness of its
vertex, and the tapes failing the public check are dropped by the indicator.

On the directory tape, the local cleanliness of a position is the agreement of the guessed
widths of its departures with the true widths, which a job reads from its received list.

## Main results

* `WidthNetwork.value_eq_pubCleanTally`: the value of one network as a tally over the received
  tapes passing a public check.
* `WidthNetwork.sum_value_eq_pubGlobalTally`: the selected sum, with a public check.
* `DirectoryTape.sum_value_eq_directoryTally`: the local tally on the directory received tape.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.WidthNetwork

open Cslib.Circuits.Arithmetic.ParseTable.CompressorClaims

/-- **The value of a network as a tally over the tapes passing a public check.** Let the edge
assignments be the images of the clean received tapes, let every clean tape pass the public
check `pub`, and let every tensor entry at a clean tape be the sum over the claims of a count
times the scalar monomial of the claim. Suppose a nonzero count at a tape passing the public
check forces the local cleanliness of the tape at its vertex, and a tape passing the public check
that is locally clean at every vertex is clean. Then the value is the sum over the tapes passing
the public check and one claim per vertex of the product of the counts times the scalar monomial
of the summed exponents. -/
theorem value_eq_pubCleanTally {R V E Rec : Type} [CommSemiring R] [Fintype V] [DecidableEq V]
    [Finite E] [Fintype Rec] {src dst : E → V} (M : WidthNetwork src dst R)
    {scalars digits : ℕ} (scalar : Fin scalars → R)
    (outside : Rec → (e : E) → BitString (M.width e)) (clean : Rec → Prop)
    (onto : Function.Bijective fun rec : {rec // clean rec} => outside rec.val)
    (pub : Rec → Prop) [DecidablePred pub] (pub_of_clean : ∀ rec, clean rec → pub rec)
    (count : V → Rec → Claim scalars digits → ℕ) (localClean : V → Rec → Prop)
    (clean_of_local : ∀ rec, pub rec → (∀ u, localClean u rec) → clean rec)
    (expand : ∀ u rec, clean rec → M.tensor u (outside rec) =
      ∑ claim, (count u rec claim : R) * ∏ i, scalar i ^ (claim i).val)
    (stray : ∀ u rec claim, pub rec → count u rec claim ≠ 0 → localClean u rec) :
    M.value = ∑ rec, if pub rec then ∑ claims : V → Claim scalars digits,
      (∏ u, (count u rec (claims u) : R)) * ∏ i, scalar i ^ ∑ u, (claims u i).val
    else 0 := by
  classical
  let : Fintype E := Fintype.ofFinite E
  rw [value_eq_evaluate, evaluate]
  let pack := Equiv.ofBijective _ onto
  rw [← Fintype.sum_equiv pack (fun rec => ∏ u, M.tensor u (outside rec.val))
    (fun bits => ∏ u, M.tensor u bits) (fun _ => rfl)]
  have key (rec : Rec) :
      (if pub rec then ∑ claims : V → Claim scalars digits,
        (∏ u, (count u rec (claims u) : R)) * ∏ i, scalar i ^ ∑ u, (claims u i).val else 0) =
      if clean rec then ∑ claims : V → Claim scalars digits,
        (∏ u, (count u rec (claims u) : R)) * ∏ i, scalar i ^ ∑ u, (claims u i).val else 0 := by
    by_cases tidy : clean rec
    · rw [ite_eq_left (pub_of_clean rec tidy), ite_eq_left tidy]
    · rw [ite_eq_right tidy]
      split_ifs with passed
      · obtain ⟨u, far⟩ : ∃ u, ¬ localClean u rec := by
          by_contra all
          push Not at all
          exact tidy (clean_of_local rec passed all)
        refine Finset.sum_eq_zero fun claims _ => ?_
        have none : count u rec (claims u) = 0 := by
          by_contra ne
          exact far (stray u rec (claims u) passed ne)
        rw [Finset.prod_eq_zero (Finset.mem_univ u) (by rw [none, Nat.cast_zero]), zero_mul]
      · rfl
  rw [Finset.sum_congr rfl fun rec _ => key rec, ← Finset.sum_filter,
    Finset.sum_subtype (Finset.univ.filter clean) (p := clean) (by simp)]
  refine Finset.sum_congr rfl fun rec _ => ?_
  rw [← prod_sum_claims_eq_tally scalar fun u claim => (count u rec.val claim : R)]
  exact Finset.prod_congr rfl fun u _ => expand u rec.val rec.property

/-- **The selected sum as a tally over the tapes passing a public check.** As
`sum_value_eq_globalTally`, with a public check `pub` of the received tape that every clean tape
passes: a tape passing the public check that is locally clean at every vertex is clean, and a
nonzero count at a tape passing the public check forces the local cleanliness of its vertex. The
sum over the received tapes is then restricted to the tapes passing the public check. -/
theorem sum_value_eq_pubGlobalTally {R Ix Tape V E Rec : Type} [CommSemiring R] [Fintype Tape]
    [Fintype V] [DecidableEq V] [Finite E] [Fintype Rec] {src dst : Ix → E → V}
    (Ms : (j : Ix) → WidthNetwork (src j) (dst j) R) (read : Tape → Option Ix)
    (admit : Tape → Prop) [DecidablePred admit] (admitted : ∀ t, admit t ↔ (read t).isSome)
    {scalars digits : ℕ} (scalar : Fin scalars → R)
    (outside : (j : Ix) → Rec → (e : E) → BitString ((Ms j).width e))
    (clean : Ix → Rec → Prop)
    (onto : ∀ j, Function.Bijective fun rec : {rec // clean j rec} => outside j rec.val)
    (pub : Rec → Prop) [DecidablePred pub] (pub_of_clean : ∀ j rec, clean j rec → pub rec)
    (localClean : Ix → V → Rec → Prop)
    (clean_of_local : ∀ j rec, pub rec → (∀ u, localClean j u rec) → clean j rec)
    (count : Tape → V → Rec → Claim scalars digits → ℕ)
    (expand : ∀ t j, read t = some j → ∀ u rec, clean j rec →
      (Ms j).tensor u (outside j rec) =
        ∑ claim, (count t u rec claim : R) * ∏ i, scalar i ^ (claim i).val)
    (stray : ∀ t j, read t = some j → ∀ u rec claim, pub rec → count t u rec claim ≠ 0 →
      localClean j u rec) :
    ∑ t, (read t).elim 0 (fun j => (Ms j).value) =
      ∑ t, if admit t then ∑ rec, if pub rec then ∑ claims : V → Claim scalars digits,
        (∏ u, (count t u rec (claims u) : R)) * ∏ i, scalar i ^ ∑ u, (claims u i).val
        else 0
      else 0 := by
  refine Finset.sum_congr rfl fun t _ => ?_
  cases decoded : read t with
  | none =>
    have out : ¬ admit t := by
      rw [admitted, decoded]
      exact Bool.false_ne_true
    rw [ite_eq_right out]
    rfl
  | some j =>
    have into : admit t := by
      rw [admitted, decoded]
      rfl
    rw [ite_eq_left into]
    exact value_eq_pubCleanTally (Ms j) scalar (outside j) (clean j) (onto j) pub
      (pub_of_clean j) (count t) (localClean j) (clean_of_local j) (expand t j decoded)
      (stray t j decoded)

end Cslib.Circuits.Frontier.ShrinkPacking.WidthNetwork

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane

namespace DirectoryTape

open Cslib.Circuits.Arithmetic.ParseTable.CompressorClaims
open Cslib.Circuits.Arithmetic.ParseTable.NativeHistoryLiteralWindow

variable {n d r : ℕ}

/-- **The local tally on the directory received tape.** Let every index `j` carry a network on
its level `Lv j`, with every width below `2 ^ q` and a packed tape that fits in `Rc` cells. Every
position `u` reads the selection tape `t` through its public part `lam t` and the cells `ιG u`,
and the directory tape `rec` through its received list on the public level `Ls (lam t)`; at a
selection tape decoding to `j`, this level is `Lv j`.

* `expand`: at a selection tape decoding to `j`, every tensor entry of `Ms j` at an assignment is
  the sum over the claims of the local count on the clean list of the assignment times the scalar
  monomial of the claim.
* `stray`: a nonzero local count at a tape passing the public check forces the guessed widths of
  the departures of its position to be the true widths.

Then the sum over the selection tapes of the values of the decoded networks is the sum over the
admitted selection tapes, the directory tapes passing the public check, and one claim per
position of the product of the local counts times the scalar monomial of the summed
exponents. -/
theorem sum_value_eq_directoryTally {R Ix Λ : Type} [CommSemiring R] {q Rc G : ℕ}
    (Lv : Ix → Level n d r) (Ms : (j : Ix) → (Lv j).Network R)
    (hq : ∀ j e, (Ms j).width e < 2 ^ q)
    (fits : ∀ j, (ShrinkVertexStep.NativeChildSiteTape.tape (Ms j)).extent ≤ Rc)
    (decode : BitString G → Option Ix)
    (admit : BitString G → Prop) [DecidablePred admit]
    (admitted : ∀ t, admit t ↔ (decode t).isSome)
    {scalars digits : ℕ} (scalar : Fin scalars → R)
    (lam : BitString G → Λ) (Ls : Λ → Level n d r)
    (hlevel : ∀ t j, decode t = some j → Lv j = Ls (lam t))
    {Gl : NumberedPosition n r → ℕ} (ιG : (u : NumberedPosition n r) → Fin (Gl u) → Fin G)
    (cnt : (u : NumberedPosition n r) → Λ → BitString (Gl u) → List Bool →
      Claim scalars digits → ℕ)
    (expand : ∀ t j, decode t = some j → ∀ u (words : (e : Arc n d r) → BitString ((Ms j).width e)),
      (Ms j).tensor u words =
        ∑ claim, (cnt u (lam t) (t ∘ ιG u) (cleanList q (Lv j) (Ms j).width u words) claim : R) *
          ∏ i, scalar i ^ (claim i).val)
    (stray : ∀ t j, decode t = some j → ∀ u (rec : Rec n d r q Rc) claim, PubOK rec →
      cnt u (lam t) (t ∘ ιG u) (recvList (Ls (lam t)) u rec) claim ≠ 0 →
        ∀ k : Fin d, width rec ((u.1, k), u.2) = (Ms j).width ((u.1, k), u.2)) :
    ∑ t, (decode t).elim 0 (fun j => (Ms j).value) =
      ∑ t, if admit t then ∑ rec : Rec n d r q Rc, if PubOK rec then
        ∑ claims : NumberedPosition n r → Claim scalars digits,
          (∏ u, (cnt u (lam t) (t ∘ ιG u) (recvList (Ls (lam t)) u rec) (claims u) : R)) *
            ∏ i, scalar i ^ ∑ u, (claims u i).val
        else 0
      else 0 :=
  WidthNetwork.sum_value_eq_pubGlobalTally (src := fun _ => site)
    (dst := fun j => site ∘ (Lv j).route) Ms decode admit admitted scalar
    (fun j rec => receivedAssignment (Ms j) (fits j) rec.2) (fun j rec => Clean (Ms j).width rec)
    (fun j => clean_bijective (Ms j) (hq j) (fits j)) PubOK (fun _ _ tidy => tidy.2)
    (fun j u rec => ∀ k : Fin d, width rec ((u.1, k), u.2) = (Ms j).width ((u.1, k), u.2))
    (fun _ _ pub tidy => clean_of_sources pub tidy)
    (fun t u rec claim => cnt u (lam t) (t ∘ ιG u) (recvList (Ls (lam t)) u rec) claim)
    (fun t j ht u rec tidy => by
      rw [← hlevel t j ht, recvList_of_clean (Ms j) (fits j) tidy]
      exact expand t j ht u _)
    stray

end DirectoryTape

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane
