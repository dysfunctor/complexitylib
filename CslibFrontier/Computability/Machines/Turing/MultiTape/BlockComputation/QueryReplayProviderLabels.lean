/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import
  CslibFrontier.Computability.Machines.Turing.MultiTape.BlockComputation.QueryReplayProviders
public import
  CslibFrontier.Computability.Machines.Turing.MultiTape.BlockComputation.Encoding.NativeChecked
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Pi
import CslibFrontier.Tactic.Space

/-!
# Checked labels for native provider-window assembly

The input contains actual previous and provider label words, the runtime block width and a
fixed finite port map. Every label must pass the exact canonical-code parser, including labels
whose port map entry is `none`. Only after all checks succeed are decoded windows passed to the
native provider assembler. Rejected labels cannot become successful default windows.

These words are gate-assignment data, not a stored copy of the simulated machine's original
input. Acquiring assignment labels and computing the port map remain caller operations.
-/

public section

namespace Turing.MultiTapePTM.BlockComputation.QueryReplay.Providers.Labels

open MultiTapeTM MultiTapeTM.ComputableInSpaceWithOutput

/-- Actual provider label words, indexed by fixed work tape and neighboring block. -/
abbrev ProviderWords (k : ℕ) := Fin k → Fin 3 → List Bool

/-- Binary block width, port choices, previous label and every provider label. -/
structure Args (k : ℕ) where
  /-- Runtime block width in cells. -/
  width : ℕ
  /-- Selected provider block for each work tape and destination block. -/
  ports : PortMap k
  /-- Encoded label word of the preceding control child. -/
  previousWord : List Bool
  /-- Encoded label words of all provider children. -/
  providerWords : ProviderWords k

noncomputable section

variable {k : ℕ}

/-- Each actual label word is charged in the fixed finite family encoding. -/
@[expose] def encProviderWords : ProviderWords k ↪ List Bool :=
  encPi (encPi encBits)

/-- Binary width, provider-port map, previous label word and provider label words, in that order;
the first three fields are framed. -/
enc_structure encArgs : Args k where
  width : encNat, ports : (encPortMap (k := k)),
  previousWord : encBits, providerWords : (encProviderWords (k := k))

end

variable {k s : ℕ} {Q : Type}

/-- Reject unless the previous label and every provider label are accepted, even when a port
is unused. Default values are extracted only under this complete acceptance guard. -/
@[expose] noncomputable def combine (e : Q ≃ Fin s) : Args k → Option (RawResult k Q) :=
  fun { width := b, ports, previousWord, providerWords } =>
    let empty : RawResult k Q := (none, fun _ => 0, .empty, fun _ => [])
    let previous := Encoding.NativeChecked.parse e (b, previousWord)
    let providers := fun h d => Encoding.NativeChecked.parse e (b, providerWords h d)
    if previous.isSome && decide (∀ h d, (providers h d).isSome = true) then
      some (Providers.combine ⟨b, ports, previous.getD empty,
        fun h d => (providers h d).getD empty⟩)
    else none

variable [Finite Q]

/-- Complete canonical validation and window assembly use native space linear in the actual
encoded arguments. Only the fixed tape and three-port families are enumerated. -/
theorem combine_inSpace (e : Q ≃ Fin s) :
    ComputableInSpaceWithOutput (combine (k := k) e) encArgs
      (encSilentOption (encRawResult (k := k) (Q := Q))) (fun a => (encArgs a).length) := by
  classical
  let empty : RawResult k Q := (none, fun _ => 0, .empty, fun _ => [])
  have := Encoding.NativeChecked.parse_inSpace (k := k) e
  have hprevious : ComputableInSpaceWithOutput (fun a : Args k =>
      Encoding.NativeChecked.parse e (a.width, a.previousWord)) encArgs
      (encSilentOption (encRawResult (k := k) (Q := Q))) fun a => (encArgs a).length := by space
  have hprovider (h : Fin k) (d : Fin 3) : ComputableInSpaceWithOutput (fun a : Args k =>
      Encoding.NativeChecked.parse e (a.width, a.providerWords h d)) encArgs
      (encSilentOption (encRawResult (k := k) (Q := Q))) fun a => (encArgs a).length := by space
  have hproviderRaw := pi_linear (Index := Fin k) fun h =>
    pi_linear (Index := Fin 3) fun d => budget_optionGetD empty (hprovider h d)
  have hflags := pi_linear (Index := Fin k) fun h =>
    pi_linear (Index := Fin 3) fun d => budget_optionIsSome (hprovider h d)
  have hall := budget_finite (encC := encBool)
    (fun flags : Fin k → Fin 3 → Bool => decide (∀ h d, flags h d = true)) hflags
  have hcombined := budget_comp_linear (Providers.combine_inSpace (k := k) (Q := Q))
    (Providers.encArgs_mk_budget (of_inO (encArgs_width_inO (k := k)))
      (of_inO (encArgs_ports_inO (k := k))) (budget_optionGetD empty hprevious) hproviderRaw)
  exact (budget_ite (budget_boolAnd (budget_optionIsSome hprevious) hall)
    (budget_optionSome hcombined) (budget_const none)).of_enc_eq fun _ => rfl

end Turing.MultiTapePTM.BlockComputation.QueryReplay.Providers.Labels
