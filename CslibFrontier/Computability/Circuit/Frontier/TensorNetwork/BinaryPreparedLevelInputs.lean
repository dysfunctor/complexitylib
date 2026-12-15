/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedLevelVisits
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedFromWidths
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedShrinking
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedPartyWidths
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedRequests
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.PreparedSourceImage
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedChildVisits
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedOldVisits
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedLevelVisits
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedPartyVisitFields
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.ShrinkLocalEvaluator

/-!
# Exact requests for the actual enumerated level

The emitted words are the live interval of each exact typed request for the
same selected shrink term and hidden assignment. Only demand records pad.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep

open Geometry SixPartyLayout WordRAM
open Cslib.RotationMap.NativeRefreshPadding.Tape

variable {K : Type} [Field K] {n j r out : ℕ}
  {A : Level n (2 ^ j) (shrinkBits j r)} {B : Level (n * 2 ^ tagBits (2 ^ j)) out r}
  (step : ShrinkVertexStep A B) (N : A.Network K)
  (term : step.geometry.PackedTerm (step.inputNetwork N) step.layout out
    (cyclicTag (tagNumbers (tagBits (2 ^ j)))))
  (S : ShrinkGrid K) (grid : S.SelectedGridTerm (step.inputNetwork N) term)
  (v : Fin ((n * 2 ^ tagBits (2 ^ j)) * 2 ^ r))

local notation "site" => Equiv.symm (positionNumber (n * 2 ^ tagBits (2 ^ j)) r) v
local notation "order" => step.allPreparedRecords v
local notation "eval" => step.preparedTerm N term S grid
local notation "child" => step.outputNumbering.network term.network

local notation "visitWords(" T "," mem ")" => NativePreparedLevelVisits.words step N (child) T v mem

/-- Request at one selected actual key, with its physical raw pointer obtained by enumeration. -/
noncomputable def levelVisitRequest (h : step.PreparedHidden N term site)
    (bits : (a : Arc (n * 2 ^ tagBits (2 ^ j)) out r) → BitString ((child).width a))
    (T : NativePreparedLevelVisits.Tables) (mem : ℕ → ℕ) :
      step.Records site → Request
  | .inr (.inr ⟨⟨p, m, .inr (.inl ())⟩, owner⟩) =>
    let map : step.geometry.LocalMap step.layout (step.outputNumbering.nodes.symm site) :=
      ⟨⟨(m, SixPartyLayout.site step.layout p), owner⟩, ⟨p, rfl⟩⟩
    step.demandRequest N term S grid site h bits map (order) (visitWords(T, mem)
      (.inr (.inr ⟨⟨p, m, .inr (.inl ())⟩, owner⟩)) 1)
  | k => (eval).copyRequest site h bits (order) k (visitWords(T, mem) k 1)

local notation "request(" h "," bits "," T "," mem ")" =>
  step.levelVisitRequest N term S grid v h bits T mem

/-- Every emitted request has the actual selected field width, location and bits. -/
theorem levelVisitRequest_writes (h : step.PreparedHidden N term site)
    (bits : (a : Arc (n * 2 ^ tagBits (2 ^ j)) out r) → BitString ((child).width a))
    (T : NativePreparedLevelVisits.Tables) (mem : ℕ → ℕ)
    (key : step.Records site) :
    (eval).WritesRecord site h bits (order) (request(h, bits, T, mem) key) key := by
  rcases key with s | old | p
  · exact (eval).copyRequest_writes site h bits (order) _ _
  · exact (eval).copyRequest_writes site h bits (order) _ _
  obtain ⟨⟨party, motif, label⟩, owner⟩ := p
  rcases label with scalar | localD | supplied | absorbed
  · exact (eval).copyRequest_writes site h bits (order) _ _
  · cases localD
    let map : step.geometry.LocalMap step.layout (step.outputNumbering.nodes.symm site) :=
      ⟨⟨(motif, SixPartyLayout.site step.layout party), owner⟩, ⟨party, rfl⟩⟩
    exact step.demandRequest_writes N term S grid site h bits map (order) _
  · exact (eval).copyRequest_writes site h bits (order) _ _
  · exact (eval).copyRequest_writes site h bits (order) _ _

/-- The request uses exactly the physically retrieved source pointer. -/
theorem levelVisitRequest_pointer (h : step.PreparedHidden N term site)
    (bits : (a : Arc (n * 2 ^ tagBits (2 ^ j)) out r) → BitString ((child).width a))
    (T : NativePreparedLevelVisits.Tables) (mem : ℕ → ℕ)
    (key : step.Records site) :
    (request(h, bits, T, mem) key).src = visitWords(T, mem) key 1 := by
  rcases key with s | old | ⟨⟨party, motif, label⟩, owner⟩
  · rfl
  · rfl
  rcases label with scalar | ⟨⟩ | supplied | absorbed <;> rfl

/-- Every local demand uses its unpadded argument at the enumerated address. -/
theorem levelVisitRequest_demand (h : step.PreparedHidden N term site)
    (bits : (a : Arc (n * 2 ^ tagBits (2 ^ j)) out r) → BitString ((child).width a))
    (T : NativePreparedLevelVisits.Tables) (mem : ℕ → ℕ)
    (m : step.geometry.LocalMap step.layout (step.outputNumbering.nodes.symm site)) :
    let q := request(h, bits, T, mem) (step.partyKey site m (.inr (.inl ())))
    q = step.demandRequest N term S grid site h bits m (order) q.src := by
  obtain ⟨⟨⟨motif, s⟩, owns⟩, ⟨p, eq⟩⟩ := m
  have e : SixPartyLayout.site step.layout p = s := eq
  subst s
  rfl

private theorem child_present (h : step.PreparedHidden N term site)
    (bits : (a : Arc (n * 2 ^ tagBits (2 ^ j)) out r) → BitString ((child).width a))
    (s : Fin out ⊕ Fin out) :
    (eval).prepare site h bits (.inl s) =
      some ⟨(child).width (B.halfArc site s), bits (B.halfArc site s)⟩ := by
  cases s <;> rfl

/-- The actual native visit word supplies the exact unpadded width of its typed request. -/
theorem levelVisitRequest_old (h : step.PreparedHidden N term site)
    (bits : (a : Arc (n * 2 ^ tagBits (2 ^ j)) out r) → BitString ((child).width a))
    (T : NativePreparedLevelVisits.Tables) (mem : ℕ → ℕ)
    (image : NativePreparedPartyVisits.WidthImage step N term T.party mem)
    (key : step.Records site) : (request(h, bits, T, mem) key).old = visitWords(T, mem) key 2 := by
  apply NativePreparedLevelVisits.cover step v
    (fun k => (request(h, bits, T, mem) k).old = visitWords(T, mem) k 2) _ _ _ key
  · intro s
    have actual := child_present step N term S grid v h bits s
    change (((eval).prepare site h bits (.inl s)).getD ⟨0, Fin.elim0⟩).fst = _
    rw [actual, Option.getD_some]
    change (child).width (B.halfArc site s) =
      (child).width (B.halfArc site (finSumFinEquiv.symm (finSumFinEquiv s)))
    rw [Equiv.symm_apply_apply]
  · intro i s
    have actual := step.prepare_oldHalf N term S grid site (step.sourceNumber v i) s h bits
    change (((eval).prepare site h bits (step.halfKey site (step.sourceNumber v i) s)).getD
      ⟨0, Fin.elim0⟩).fst = _
    rw [actual, Option.getD_some]
    change N.width (A.halfArc (step.sourceNumber v i).val s) =
      NativePreparedOldVisits.words step N v T.oldRaw mem
        (NativePreparedOldVisits.bankIndex
          ((step.sourceNumber v).symm (step.sourceNumber v i), s)) 2
    simp only [NativePreparedOldVisits.words, Equiv.symm_apply_apply, Matrix.cons_val]
  · intro i
    change (request(h, bits, T, mem) (.inr (.inr (step.orderedPartyRows v i)))).old =
      NativePreparedPartyVisits.words step T.party v mem
        ((step.orderedPartyRows v).symm (step.orderedPartyRows v i)) 2
    rw [Equiv.symm_apply_apply, NativePreparedPartyVisits.words_width step N term T.party v mem i
      image]
    let atParty := step.orderedPartyRows v i
    change (request(h, bits, T, mem) (.inr (.inr atParty))).old =
      (let ⟨p, motif, label⟩ := atParty.val
       NativePreparedPartyVisits.typedWidth step N term motif p label)
    obtain ⟨⟨p, motif, label⟩, own⟩ := atParty
    rcases label with ⟨⟩ | ⟨⟩ | e | e
    · rfl
    · rfl
    · exact congrFun (grid.width_eq motif).symm e.val
    · rfl

/-- The emitted three-word rows are exactly the actual request inputs in canonical order. -/
theorem levelVisitRequest_words (h : step.PreparedHidden N term site)
    (bits : (a : Arc (n * 2 ^ tagBits (2 ^ j)) out r) → BitString ((child).width a))
    (T : NativePreparedLevelVisits.Tables) (mem : ℕ → ℕ)
    (image : NativePreparedPartyVisits.WidthImage step N term T.party mem)
    (key : step.Records site) :
    visitWords(T, mem) key =
      ![(order key).val, (request(h, bits, T, mem) key).src,
        (request(h, bits, T, mem) key).old] := by
  funext i
  fin_cases i
  · exact NativePreparedLevelVisits.words_ordinal step N (child) T v mem key
  · exact (step.levelVisitRequest_pointer N term S grid v h bits T mem key).symm
  · exact (step.levelVisitRequest_old N term S grid v h bits T mem image key).symm

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep
