/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryShrinkGuessTape

/-!
# Reading the physical guess tape of a shrinking history

A selected history occupies one contiguous interval of eight-word rows. Consuming
its first level identifies the child used by the graph program. The remaining words
still describe that child's history after a pass that preserves the suffix interval.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.MatchesGuessTape

open Geometry SixPartyLayout ShrinkVertexStep

/-- Decode the head directly from memory and advance the recursive read pointer by its exact
word count. The graph program may overwrite every location outside the remaining guess tape. -/
theorem read_cons {K : Type} [Field K] (S : ShrinkGrid K) {n j port suffix ptr : ℕ} {js : List ℕ}
    {A : Level n (2 ^ j) (shrinkBits j (laneBits port suffix js))}
    {B : Level (n * 2 ^ tagBits (2 ^ j)) (2 ^ js.headD port) (laneBits port suffix js)}
    {C : Level (beforeRefresh js (n * 2 ^ tagBits (2 ^ j))) (2 ^ port) (port + suffix)}
    (step : ShrinkVertexStep A B) (after : ShrinkVertexHistory port suffix js B C)
    (N : A.Network K) (M : C.Network K)
    (tape : PayloadTape (guessRows port suffix (j :: js) n)) (mem : ℕ → ℕ)
    (matched : MatchesGuessTape S (.cons step after) N M tape)
    (stored : ∀ i c, mem (ptr + i.val * 8 + c.val) = tape i c) :
    let m := bundleCount n j (laneBits port suffix js) * (3 * quarter (2 ^ j))
    let rest := guessRows port suffix js (n * 2 ^ tagBits (2 ^ j))
    let next := ptr + m * 8
    ∃ term : step.geometry.PackedTerm (step.inputNetwork N) step.layout (2 ^ js.headD port)
        (cyclicTag (tagNumbers (tagBits (2 ^ j)))),
      term.order = relativeBundleOrder step.geometry ∧ step.layout = cheaperLayout term.width ∧
      ∃ grid : S.SelectedGridTerm (step.inputNetwork N) term,
        (∀ (i : Fin m) e, ((grid.choice (step.motifAt i)).val e).val =
          mem (ptr + i.val * 8 + (NativeAdmission.supplyOrder.symm e).val)) ∧
        ∀ newMem : ℕ → ℕ, (∀ a, next ≤ a → a < next + rest * 8 → newMem a = mem a) →
          MatchesGuessTape S after (step.outputNumbering.network term.network) M
            (fun i c => newMem (next + i.val * 8 + c.val)) := by
  intro m rest next
  obtain ⟨term, order, cheaper, grid, head, tail⟩ := matched
  refine ⟨term, order, cheaper, grid, fun i e =>
    (head i e).trans (stored (Fin.castAdd rest i) (NativeAdmission.supplyOrder.symm e)).symm, ?_⟩
  intro newMem frame
  have eq : (fun (i : Fin rest) (c : Fin 8) => newMem (next + i.val * 8 + c.val)) =
      tape ∘ Fin.natAdd m := by
    funext i c
    have hi := i.isLt
    have hc := c.isLt
    rw [frame _ (by omega) (by omega)]
    change mem (next + i.val * 8 + c.val) = tape (Fin.natAdd m i) c
    have addr : next + i.val * 8 + c.val = ptr + (m + i.val) * 8 + c.val := by
      simp only [next, Nat.add_mul, Nat.add_assoc]
    rw [addr]
    exact stored (Fin.natAdd m i) c
  exact eq.symm ▸ tail

/-- At the final shrinking level the numbered network recovered from the stored words is
the very network carried into port refresh by the selected history. -/
theorem read_terminal {K : Type} [Field K] (S : ShrinkGrid K) {n j port suffix ptr : ℕ}
    {A : Level n (2 ^ j) (shrinkBits j (port + suffix))}
    {B : Level (n * 2 ^ tagBits (2 ^ j)) (2 ^ port) (port + suffix)}
    (step : ShrinkVertexStep A B) (N : A.Network K) (M : B.Network K)
    (tape : PayloadTape (guessRows port suffix [j] n)) (mem : ℕ → ℕ)
    (matched : MatchesGuessTape S (.cons step (.nil B)) N M tape)
    (stored : ∀ i c, mem (ptr + i.val * 8 + c.val) = tape i c) :
    let m := bundleCount n j (port + suffix) * (3 * quarter (2 ^ j))
    ∃ term : step.geometry.PackedTerm (step.inputNetwork N) step.layout (2 ^ port)
        (cyclicTag (tagNumbers (tagBits (2 ^ j)))),
      term.order = relativeBundleOrder step.geometry ∧ step.layout = cheaperLayout term.width ∧
      M = step.outputNumbering.network term.network ∧
      ∃ grid : S.SelectedGridTerm (step.inputNetwork N) term, ∀ (i : Fin m) e,
        ((grid.choice (step.motifAt i)).val e).val =
          mem (ptr + i.val * 8 + (NativeAdmission.supplyOrder.symm e).val) := by
  obtain ⟨term, order, layout, grid, words, tail⟩ :=
    read_cons S step (.nil B) N M tape mem matched stored
  exact ⟨term, order, layout, tail mem (fun _ _ _ => rfl), grid, words⟩

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.MatchesGuessTape
