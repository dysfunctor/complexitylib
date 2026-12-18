/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.BlockComputation.QueryReplayAccess
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Pi
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.ListSlice
import CslibFrontier.Foundations.Data.List.Fold
import CslibFrontier.Tactic.Space

/-!
# Native assembly of provider windows

Each of the three blocks of a work-tape window is selected from its explicit provider buffer.
An absent provider produces a blank prefix by mapping the previous buffer's paid prefix to zero.
All slices are bounded by actual stored buffers; a binary width never creates a fresh list of
that length. The previous control, head residues and output summary are retained exactly.
-/

public section

namespace Turing.MultiTapePTM.BlockComputation.QueryReplay.Providers

open MultiTapeTM MultiTapeTM.ComputableInSpaceWithOutput

variable {k : ℕ} {Q : Type}

/-- For each tape and destination block, the supplying block of its provider, or a blank source. -/
abbrev PortMap (k : ℕ) := Fin k → Fin 3 → Option (Fin 3)

/-- Explicit local data for the fixed family of tape/block provider nodes. -/
abbrev ProviderValues (k : ℕ) (Q : Type) := Fin k → Fin 3 → RawResult k Q

/-- Runtime width, provider-port map, previous value and every supplied provider value. -/
structure Args (k : ℕ) (Q : Type) where
  /-- Runtime block width in cells. -/
  width : ℕ
  /-- Selected provider block for each work tape and destination block. -/
  ports : PortMap k
  /-- Previous interval's decoded raw replay result. -/
  previous : RawResult k Q
  /-- Decoded raw replay results for all provider nodes. -/
  providers : ProviderValues k Q

/-- Select an actual stored block, or blank an actual prefix of the previous window. -/
@[expose] def block (b : ℕ) (ports : PortMap k) (previous : RawResult k Q)
    (providers : ProviderValues k Q) (h : Fin k) (d : Fin 3) : List ℕ :=
  let (_, _, _, previousCells) := previous
  match ports h d with
  | none => ((previousCells h).take b).map (fun _ => 0)
  | some p =>
    let (_, _, _, providerCells) := providers h d
    ((providerCells h).drop (p.val * b)).take b

/-- Assemble the three destination blocks and retain the previous finite control record. -/
@[expose] def combine : Args k Q → RawResult k Q :=
  fun { width := b, ports, previous, providers } =>
    let (control, residues, track, _) := previous
    (control, residues, track, fun h =>
      block b ports previous providers h 0 ++ block b ports previous providers h 1 ++
        block b ports previous providers h 2)

/-- The fixed provider ports are encoded individually, independently of runtime windows. -/
@[expose] noncomputable def encPortMap : PortMap k ↪ List Bool :=
  encPi (encPi (encSilentOption (encFinite (Fin 3))))

noncomputable section

variable [Finite Q]

/-- Every provider value is stored explicitly in a fixed tape/block family. -/
@[expose] def encProviderValues : ProviderValues k Q ↪ List Bool :=
  encPi (encPi encRawResult)

/-- Binary width, provider-port map, previous raw result and provider values, in that order; the
first three fields are framed. -/
enc_structure encArgs : Args k Q where
  width : encNat, ports : (encPortMap (k := k)),
  previous : (encRawResult (k := k) (Q := Q)),
  providers : (encProviderValues (k := k) (Q := Q))

end

variable [Finite Q]

private theorem zeroMap_inSpace : ComputableInSpaceWithOutput (fun l : List ℕ => l.map (fun _ => 0))
    (encList encNat) (encList encNat) (fun l => (encList encNat l).length) := by
  have hmap (l : List ℕ) : (encList encNat (l.map (fun _ => 0))).length ≤
      (encList encNat l).length :=
    length_encList_map_le encNat encNat (by intro n _; simp)
  have hstate (l : List ℕ) (i : ℕ) (_hi : i ≤ l.length) :
      (encList encNat ((l.take i).foldl (fun acc _ => acc ++ [0]) [])).length ≤
        (encList encNat l).length := by
    rw [List.foldl_append_singleton_eq_append_map, List.nil_append]
    exact (hmap _).trans (length_encList_take_le encNat l i)
  have hspace (l : List ℕ) (i : ℕ) (hi : i < l.length) :
      (encProd (encList encNat) encNat
        ((l.take i).foldl (fun acc _ => acc ++ [0]) [], l[i])).length ≤
          4 * ((encList encNat l).length + 1) := by
    have ha := length_le_encList_of_mem encNat (List.getElem_mem hi)
    have hs := hstate l i hi.le
    simp only [length_encProd]
    omega
  have hf := ComputableInSpaceWithOutput.foldl (encL := encList encNat) (encA := encNat)
    (Si := fun l => (encList encNat l).length)
    (list := fun l : List ℕ => l) (init := fun _ => ([] : List ℕ)) (step := fun acc _ => acc ++ [0])
    (by space) (by space) (by space) hspace hstate
  refine hf.weaken (.of_le_linear 16 16 fun _ => by omega) |>.of_enc_eq ?_
  intro l
  rw [List.foldl_append_singleton_eq_append_map, List.nil_append]

private theorem block_inSpace (h : Fin k) (d : Fin 3) : ComputableInSpaceWithOutput
    (fun a : Args k Q => block a.width a.ports a.previous a.providers h d) encArgs (encList encNat)
    (fun a => (encArgs a).length) := by
  have := zeroMap_inSpace
  space [block]

/-- Uniform native assembly, charging every supplied buffer and retaining the control record
without a lookup over possible window values. -/
theorem combine_inSpace :
    ComputableInSpaceWithOutput (combine (k := k) (Q := Q)) encArgs encRawResult
    (fun a => (encArgs a).length) := by
  have hprev : ComputableInSpaceWithOutput (Args.previous (k := k) (Q := Q)) encArgs encRawResult
      (fun a => (encArgs a).length) := by space
  have hcells := pi_linear (Index := Fin k) fun h =>
    budget_listAppend (block_inSpace (Q := Q) h 0)
      (budget_listAppend (block_inSpace (Q := Q) h 1) (block_inSpace (Q := Q) h 2))
  exact (budget_prod hprev.fst' (budget_prod hprev.snd'.fst'
    (budget_prod hprev.snd'.snd'.fst' hcells))).of_enc_eq fun ⟨_, _, ⟨_, _, _, _⟩, _⟩ => by
    simp only [combine, encRawResult, List.append_assoc]

end Turing.MultiTapePTM.BlockComputation.QueryReplay.Providers
