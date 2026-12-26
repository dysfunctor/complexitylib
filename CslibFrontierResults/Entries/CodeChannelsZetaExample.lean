/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.Code.ChannelsDeletionExamples

/-!
# Collected results: Example 4.1(3) for bi-infinite messages
-/

register_result "deletion-channel-example-4-1-3-zeta" where
  title := "Example 4.1(3): {0001, 01011} is (δ(1, 5), ζ)-correcting"
  topic := "formal languages"
  sources := [
    { paper := JurgensenKonstantinidis1997,
      theorem := "Example 4.1(3), last claim: K = {0001, 01011} is even (γ, ζ)-correcting for \
        the channel γ deleting at most one in every five consecutive symbols",
      locator := "Section 4, pp. 532–533" }
  ]
  theorems := [
    Cslib.Language.ZetaChannel.isZetaCorrecting_deletion_example413
  ]
  corollaries := [
    Cslib.Language.isZetaCode_example413
  ]
  review := .recorded
  scope := "Channel model: ZetaChannel (module ChannelsZeta) is the part of a channel \
    (Definition 3.1) on instances of bi-infinite word schemata, an instance [y, n] being the map \
    i ↦ y(i − n) on ℤ; by 𝒫₀ this is the only part Definition 4.1 uses for η = ζ. \
    ZetaChannel.deletion m l is the deletion channel δ(m, l) of \
    deletion-channel-correcting-examples on bi-infinite words: the output lists the input \
    letters outside a set D ⊆ ℤ, in order, with at most m positions of D in any l consecutive \
    positions, delivered at any time; as for finite and right-infinite words this reading of the \
    informal description on p. 534 is our own (the formal semantics is in the chapter's \
    reference [59], not consulted). IsZetaCorrecting (Definition 4.1(b), η = ζ) quantifies over \
    all word schemata of ζ-messages and asks for disjoint outputs for messages that are not \
    equal up to a shift; as output sets are shift-invariant this matches the source's fixed \
    representatives S(K^ζ). The source says only that extending the ω-argument one can show the \
    claim; the proof is original: two decompositions of a common output into outputs of \
    codewords agree up to a shift once they share a cut point (finite checks decoding one \
    codeword to the right and to the left), and a finite search shows that every output of 0001 \
    forces a shared cut point nearby, so without one both messages are (01011)^ζ. The ζ-code \
    property of K, part of Definition 4.1, is proved by the same argument without deletions. \
    Not covered: (γ, ζ)-detecting codes (Definition 4.1(a), η = ζ) and the P-channel conditions \
    for the bi-infinite part of δ(m, l)."
