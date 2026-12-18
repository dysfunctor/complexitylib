/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.FallbackBaseProg
public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.LargeBTreeProg
public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.LargeTrieProg
public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.Params
import CslibFrontier.Tactic.Fits
import CslibFrontier.Tactic.StrideOmega
import CslibFrontier.Tactic.WramOmega
import Mathlib.Tactic.Linarith

/-!
# Large-Epoch Metadata Offset Table and `FastEpochLayout`

Defines the complete relative metadata offset chain (`offBktHash := 36` through `offEpochEnd`)
inside `[metaBase, metaBase + epochMetaWordsWhp c w N)` and the unified `FastEpochLayout`
descriptor (`[0, 36)` header slots: `[0, 2)` `FallbackLayout` header, `[2, 10)` fast-mode
scalar lanes, `[10, 18)` `BlockPoolLayout` header, `[18, 32)` `PageArenaLayout` header, and
`[32, 36)` `EpochTrieLayout` `BufRt` header words) for the resizable succinct high-probability
dictionary tracked by `#3167` and `#5356`
([BenderFarachColtonKuszmaulKuszmaul2024]).

All definitions and proofs in this module are **original** Word-RAM layout specifications and
bridge theorems connecting `FastEpochLayout.Valid` to `BlockPoolLayout.Valid`,
`BlockPoolSysLayout.Valid`, `FallbackLayout.Valid`, `BTreeEpochLayout.Valid`, and
`EpochTrieLayout.Valid`.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.offBktHash`: relative offset (`36`)
  of the bucket double-tabulation seed.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.offFpHash`: relative offset of the
  salted fingerprint double-tabulation seed.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.offBktMeta`: relative offset of the
  per-bucket scalar table.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.offSlabDir`: relative offset of the
  per-bucket slab directory.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.offTailDir`: relative offset of the
  per-bucket tail ring directory.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.offSlabOwner`: relative offset of
  the global block-owner table.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.offTailOwner`: relative offset of
  the global tail-owner table.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.offBTreeMeta`: relative offset of
  the SWAR B+-tree node-metadata array.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.offBTreeKeys`: relative offset of
  the SWAR B+-tree keys array.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.offBTreeVals`: relative offset of
  the SWAR B+-tree values array.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.offTrieChild`: relative offset of
  `BufTrie` child-pointer copy `role`.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.offTrieNode`: relative offset of
  `BufTrie` node-metadata copy `role`.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.offTrieItem`: relative offset of
  `BufTrie` item-log copy `role`.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.offPageDir`: relative offset of the
  paged-arena page directory.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.offPageTail`: relative offset of the
  paged-arena tail directory.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.offEpochEnd`: exclusive end offset
  of the per-epoch metadata region.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.epochBpMetaLayout`: canonical
  `BlockPoolLayout` at `hdrBase := metaBase + 10`.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.epochTrieLayout`: canonical
  `EpochTrieLayout` at header slots `32..35`.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.FastEpochLayout`: unified
  large-epoch layout descriptor with 64-word `pBase` parameter table.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.FastEpochLayout.ParamTable`:
  predicate asserting `mem` stores `fl.paramWord k` across `[pBase, pBase + 64)`.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.FastEpochLayout.OwnsFastAddr`:
  mutable word-address footprint of fast-path and fallback epoch operations.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.FastEpochLayout.Valid`: static
  parameter, frontier, word-fit, and disjointness invariant for `FastEpochLayout`.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.FastLayoutReady`: runtime readiness
  invariant combining `Valid`, `ParamTable`, and Stage-1 odd-multiplier bounds.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.FastProgPre`: `RealizesBounded`
  precondition indexed solely by `(w, pBase, s)`.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.offEpochEnd_eq_epochMetaWordsWhp`:
  exact equality between `offEpochEnd c w N` and `epochMetaWordsWhp c w N` in the large regime.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.FastEpochLayout.Valid.mp_valid`:
  derives `BlockPoolLayout.Valid` from `FastEpochLayout.Valid`.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.FastEpochLayout.Valid.sys_valid`:
  derives `BlockPoolSysLayout.Valid` from `mp_valid`, `io_valid`, and `disj_fast_io`.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.FastEpochLayout.Valid.fb_valid`:
  derives `FallbackLayout.Valid` from `FastEpochLayout.Valid`.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.FastEpochLayout.Valid.bt_valid`:
  derives `BTreeEpochLayout.Valid` via `valid_epochBTreeLayout`.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.FastEpochLayout.Valid.trie_valid`:
  derives `EpochTrieLayout.Valid`, yielding `BufRt.Valid` and dual-buffer disjointness.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.FastEpochLayout.Valid.hash_bounds`:
  verifies word-fit and frontier bounds for both `FeistelHashLayout` seeds.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.FastEpochLayout.Valid.sys_owns`:
  embeds `fl.sysL.OwnsAddr` inside `fl.OwnsFastAddr`.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.FastLayoutReady.of_frame`:
  preserves `FastLayoutReady` across any transition keeping `frontier` fixed whose writes stay
  inside `OwnsFastAddr`.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.FastLayoutReady.of_modifies`:
  lifts `Memory.Modifies S s s'` with `S ⊆ fl.OwnsFastAddr` to `FastLayoutReady` preservation.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.FastProgPre.pBase_bound`: projects
  the uniform `11 ≤ w` and `pBase + 64 ≤ s.frontier` parameter-table bounds.

## Implementation notes

Non-vacuity concrete instance helpers `FastEpochLayout.exists_valid_witness` and
`FastEpochLayout.exists_ready_wellFormed_witness` are kept public for downstream witness examples
across the realization stack. Supporting layout facts `FastEpochLayout.Valid.two_pow_ge_2048`,
`FastEpochLayout.Valid.fits_of_lt_2048`, `FastEpochLayout.Valid.trie_valid_w`,
`FastEpochLayout.Valid.mp_footprint_bounds`, `FastEpochLayout.trie_owns`, and
`trie_inFrontier` are factored here for downstream large-epoch operation modules.

## References

* [M. A. Bender, M. Farach-Colton, J. Kuszmaul, and W. Kuszmaul, *Modern Hashing Made Simple*,
  Sections 4–6][BenderFarachColtonKuszmaulKuszmaul2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.FeistelQuotient
open Cslib.DataStructure.Dictionary.SuccinctBucket
open Cslib.DataStructure.Dictionary.SuccinctWhp
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp
open Cslib.DataStructure.HashFamily.WordRAM

/-! ## Section 1: Epoch Metadata Offset Chain -/

/-- Relative word offset (`36`) of the Feistel quotient-to-bucket double-tabulation seed,
after `[0, 2)` (`FallbackLayout`), `[2, 10)` (`FastEpochMeta`), `[10, 18)` (`BlockPoolLayout`),
`[18, 32)` (`PageArenaLayout`), and `[32, 36)` (`EpochTrieLayout`). -/
@[expose, wram_arith] def offBktHash : ℕ := 36

/-- Relative word offset of the salted fingerprint `BitPackedDoubleTabulation` seed. -/
@[expose, wram_arith] def offFpHash (c w N : ℕ) : ℕ :=
  offBktHash + BitPackedDoubleTabulation.space w (cTabWhp c) (dTabWhp c) (bCharWhp N) (bWhp N)

/-- Relative word offset of the `16 * M`-entry per-bucket scalar table (`ptrB` bits each). -/
@[expose, wram_arith] def offBktMeta (c w N : ℕ) : ℕ :=
  offFpHash c w N +
    BitPackedDoubleTabulation.space w (cTabWhp c) (dTabWhp c) (bCharWhp N) (fpBitsWhp N)

/-- Relative word offset of the `M * maxSlabsPerBktWhp N`-entry per-bucket slab directory. -/
@[expose, wram_arith] def offSlabDir (c w N : ℕ) : ℕ :=
  offBktMeta c w N + packedWords (16 * numBucketsWhp N) (globalPtrBits N) w

/-- Relative word offset of the `8 * M * slabSize N`-entry per-bucket tail ring directory. -/
@[expose, wram_arith] def offTailDir (c w N : ℕ) : ℕ :=
  offSlabDir c w N + packedWords (numBucketsWhp N * maxSlabsPerBktWhp N) (globalPtrBits N) w

/-- Relative word offset of the `4 * (N / K + 4)`-entry global block-owner directory. -/
@[expose, wram_arith] def offSlabOwner (c w N : ℕ) : ℕ :=
  offTailDir c w N + packedWords (8 * numBucketsWhp N * slabSize N) (globalPtrBits N) w

/-- Relative word offset of the `16 * maxTailWhp N`-entry global tail-owner directory. -/
@[expose, wram_arith] def offTailOwner (c w N : ℕ) : ℕ :=
  offSlabOwner c w N + packedWords (4 * (N / slabSize N + 4)) (globalPtrBits N) w

/-- Relative word offset of the `totalBTreeNodesWhp N`-entry SWAR B+-tree `metaWord` array. -/
@[expose, wram_arith] def offBTreeMeta (c w N : ℕ) : ℕ :=
  offTailOwner c w N + packedWords (16 * maxTailWhp N) (globalPtrBits N) w

/-- Relative word offset of the `totalBTreeNodesWhp N`-entry SWAR B+-tree `keysWord` array. -/
@[expose, wram_arith] def offBTreeKeys (c w N : ℕ) : ℕ :=
  offBTreeMeta c w N + packedWords (totalBTreeNodesWhp N) (nodeMetaBitsWhp N) w

/-- Relative word offset of the `totalBTreeNodesWhp N`-entry SWAR B+-tree `valsWord` array. -/
@[expose, wram_arith] def offBTreeVals (c w N : ℕ) : ℕ :=
  offBTreeKeys c w N + packedWords (totalBTreeNodesWhp N) (keysWordBitsWhp N) w

/-- Words per `BufTrie` child pointer array (`maxTrieNodesWhp c N * 2 ^ bCharWhp N` entries). -/
@[expose, wram_arith] def trieChildWords (c w N : ℕ) : ℕ :=
  packedWords (maxTrieNodesWhp c N * 2 ^ bCharWhp N) (globalPtrBits N) w

/-- Words per `BufTrie` node-metadata array (`6 * maxTrieNodesWhp c N` entries). -/
@[expose, wram_arith] def trieNodeWords (c w N : ℕ) : ℕ :=
  packedWords (6 * maxTrieNodesWhp c N) (globalPtrBits N) w

/-- Words per `BufTrie` item-log array (`6 * qEpochWhp N + 6` entries). -/
@[expose, wram_arith] def trieItemWords (w N : ℕ) : ℕ :=
  packedWords (6 * qEpochWhp N + 6) (globalPtrBits N) w

/-- Relative word offset of `BufTrie` copy `role ∈ {0, 1}`'s child pointer array. -/
@[expose, wram_arith] def offTrieChild (c w N role : ℕ) : ℕ :=
  offBTreeVals c w N + packedWords (totalBTreeNodesWhp N) (valsWordBitsWhp N) w +
    role * trieChildWords c w N

/-- Relative word offset of `BufTrie` copy `role ∈ {0, 1}`'s node-metadata array. -/
@[expose, wram_arith] def offTrieNode (c w N role : ℕ) : ℕ :=
  offTrieChild c w N 2 + role * trieNodeWords c w N

/-- Relative word offset of `BufTrie` copy `role ∈ {0, 1}`'s item-log array. -/
@[expose, wram_arith] def offTrieItem (c w N role : ℕ) : ℕ :=
  offTrieNode c w N 2 + role * trieItemWords w N

/-- Relative word offset of the `PagePairState` page directory (`4 * (N / pgB + 4)` entries). -/
@[expose, wram_arith] def offPageDir (c w N : ℕ) : ℕ :=
  offTrieItem c w N 2

/-- Relative word offset of the `PagePairState` tail directory (`16 * pgB` entries). -/
@[expose, wram_arith] def offPageTail (c w N : ℕ) : ℕ :=
  offPageDir c w N + packedWords (4 * (N / pageSizeWhp N + 4)) (globalPtrBits N) w

/-- Total words spanned by the per-epoch metadata region
(`offPageTail + packedWords (16 * pgB) ptrB w`). -/
@[expose, wram_arith] def offEpochEnd (c w N : ℕ) : ℕ :=
  offPageTail c w N + packedWords (16 * pageSizeWhp N) (globalPtrBits N) w

/-- Exact equality between `offEpochEnd c w N` and `epochMetaWordsWhp c w N` when
`whpThreshold c ≤ N`. -/
theorem offEpochEnd_eq_epochMetaWordsWhp {c w N : ℕ} (hth : whpThreshold c ≤ N) :
    offEpochEnd c w N = epochMetaWordsWhp c w N := by
  have hnot : ¬(N < whpThreshold c) := Nat.not_lt.mpr hth
  simp only [epochMetaWordsWhp, hnot, ↓reduceIte, offEpochEnd, offPageTail, offPageDir,
    offTrieItem, offTrieNode, offTrieChild, trieChildWords, trieNodeWords, trieItemWords,
    offBTreeVals, offBTreeKeys, offBTreeMeta, offTailOwner, offSlabOwner, offTailDir, offSlabDir,
    offBktMeta, offFpHash, offBktHash]

/-! ## Section 2: Canonical Sub-Layouts and `FastEpochLayout` -/

/-- Canonical `BlockPoolLayout` inside `[metaBase, metaBase + epochMetaWordsWhp c w N)` with
8-word header block at `metaBase + 10` and `16`-entry bucket scalar stride. -/
@[expose] def epochBpMetaLayout (c w N metaBase : ℕ) : BlockPoolLayout where
  M := numBucketsWhp N
  K := slabSize N
  maxSlabs := maxSlabsPerBktWhp N
  maxBlks := N / slabSize N + 4
  bktStride := 16
  ptrBits := globalPtrBits N
  w := w
  hdrBase := metaBase + 10
  bktMetaBase := metaBase + offBktMeta c w N
  slabOfBase := metaBase + offSlabDir c w N
  tailRingBase := metaBase + offTailDir c w N
  blkBase := metaBase + offSlabOwner c w N
  tailOwnerBase := metaBase + offTailOwner c w N

/-- Canonical `EpochTrieLayout` inside `[metaBase, metaBase + epochMetaWordsWhp c w N)` using
unpacked header slots `32..35` (`hdrNA0..hdrIA1`) and interleaved child/node/item arrays. -/
@[expose] def epochTrieLayout (c w N metaBase : ℕ) : EpochTrieLayout where
  c := c
  w := w
  N := N
  base := metaBase
  hdrNA0 := 32
  hdrIA0 := 33
  hdrNA1 := 34
  hdrIA1 := 35
  offChild0 := offTrieChild c w N 0
  offChild1 := offTrieChild c w N 1
  offMeta0 := offTrieNode c w N 0
  offMeta1 := offTrieNode c w N 1
  offItems0 := offTrieItem c w N 0
  offItems1 := offTrieItem c w N 1

/-- Named memory layout descriptor for a large hashed epoch (`whpThreshold c ≤ N ≤ U < 2 ^ w`)
whose 64-word static parameter table lives at `[pBase, pBase + 64)`. -/
structure FastEpochLayout where
  /-- Failure probability exponent `c`. -/
  c : ℕ
  /-- Key universe `U` (`0 < N ≤ U < 2 ^ w`). -/
  U : ℕ
  /-- Value universe `V` (`0 < V ≤ 2 ^ w`). -/
  V : ℕ
  /-- Machine word bit-width `w`. -/
  w : ℕ
  /-- Epoch capacity `N` (`whpThreshold c ≤ N`). -/
  N : ℕ
  /-- Base word address of this epoch's `[0, epochMetaWordsWhp c w N)` metadata region. -/
  metaBase : ℕ
  /-- Base word address of this epoch's 64-word static parameter block `[pBase, pBase + 64)`. -/
  pBase : ℕ
  /-- Underlying `[0, nSide)` pair-slot descriptor (`direct`, `split`, or `paged`). -/
  io : SlotIoLayout
  deriving DecidableEq

namespace FastEpochLayout

/-- Underlying `BlockPoolLayout` at `metaBase`. -/
@[expose] def mp (fl : FastEpochLayout) : BlockPoolLayout :=
  epochBpMetaLayout fl.c fl.w fl.N fl.metaBase

/-- Underlying `BlockPoolSysLayout` pairing `fl.mp` with `fl.io`. -/
@[expose] def sysL (fl : FastEpochLayout) : BlockPoolSysLayout :=
  ⟨fl.mp, fl.io⟩

/-- Base word address `metaBase + offBktHash` of the Feistel bucket hash seed. -/
@[expose, wram_arith] def bktHashBase (fl : FastEpochLayout) : ℕ :=
  fl.metaBase + offBktHash

/-- Base word address `metaBase + offFpHash` of the salted fingerprint and `rKey` hash seed. -/
@[expose, wram_arith] def fpHashBase (fl : FastEpochLayout) : ℕ :=
  fl.metaBase + offFpHash fl.c fl.w fl.N

/-- Underlying `FallbackLayout` sharing `fl.sysL` and `fl.bktHashBase` when `fallbackMode = 1`. -/
@[expose] def fbL (fl : FastEpochLayout) : FallbackLayout :=
  ⟨fl.c, fl.U, fl.V, fl.metaBase, fl.bktHashBase, fl.sysL⟩

/-- Underlying 3-role SWAR B+-tree layout `epochBTreeLayout`. -/
@[expose] def btL (fl : FastEpochLayout) : BTreeEpochLayout :=
  epochBTreeLayout fl.N fl.w fl.metaBase (offBktMeta fl.c fl.w fl.N)
    (offBTreeMeta fl.c fl.w fl.N) (offBTreeKeys fl.c fl.w fl.N) (offBTreeVals fl.c fl.w fl.N)

/-- Underlying dual-role `EpochTrieLayout` at `metaBase`. -/
@[expose] def trieL (fl : FastEpochLayout) : EpochTrieLayout :=
  epochTrieLayout fl.c fl.w fl.N fl.metaBase

/-- Shared bottom-table offset `offBot` for `BitPackedDoubleTabulation` in epoch `fl`. -/
@[expose] def dtOffBot (fl : FastEpochLayout) : ℕ :=
  BitPackedDoubleTabulation.offBot fl.w (cTabWhp fl.c) (dTabWhp fl.c) (bCharWhp fl.N)

/-- Canonical `FeistelHashLayout` for the salted fingerprint and `rKey` seed at `fl.fpHashBase`. -/
@[expose] def fpHashLayout (fl : FastEpochLayout) : FeistelHashLayout where
  hashBase := fl.fpHashBase
  offBot := fl.dtOffBot
  w := fl.w
  w₀ := w0Whp fl.U
  rBits := rRedWhp fl.c fl.N
  cTab := cTabWhp fl.c
  dTab := dTabWhp fl.c
  bChar := bCharWhp fl.N
  bBits := fpBitsWhp fl.N

/-- Exact word value at index `k < 64` of the static `EpochParamTable` at `pBase`. -/
@[expose] def paramWord (fl : FastEpochLayout) : ℕ → ℕ
  | 0 => fl.N
  | 1 => fl.metaBase
  | 2 => fl.w
  | 3 => w0Whp fl.U
  | 4 => rRedWhp fl.c fl.N
  | 5 => cTabWhp fl.c
  | 6 => dTabWhp fl.c
  | 7 => bCharWhp fl.N
  | 8 => bWhp fl.N
  | 9 => fpBitsWhp fl.N
  | 10 => globalPtrBits fl.N
  | 11 => numBucketsWhp fl.N
  | 12 => slabSize fl.N
  | 13 => maxSlabsPerBktWhp fl.N
  | 14 => fl.N / slabSize fl.N + 4
  | 15 => maxTailWhp fl.N
  | 16 => nodeMetaBitsWhp fl.N
  | 17 => keysWordBitsWhp fl.N
  | 18 => valsWordBitsWhp fl.N
  | 19 => valLaneBitsWhp fl.N
  | 20 => tMinWhp fl.N
  | 21 => nSliceWhp fl.N
  | 22 => maxTrieNodesWhp fl.c fl.N
  | 23 => qEpochWhp fl.N
  | 24 => sMaxWhp fl.c fl.N
  | 25 => capMaxWhp fl.N
  | 26 => 6 * slabScale fl.N ^ 12
  | 27 => 8 * slabScale fl.N ^ 12
  | 28 => 4 * (cTabWhp fl.c + 2)
  | 29 => fl.dtOffBot
  | 30 => offFpHash fl.c fl.w fl.N
  | 31 => offBktMeta fl.c fl.w fl.N
  | 32 => offSlabDir fl.c fl.w fl.N
  | 33 => offTailDir fl.c fl.w fl.N
  | 34 => offSlabOwner fl.c fl.w fl.N
  | 35 => offTailOwner fl.c fl.w fl.N
  | 36 => offBTreeMeta fl.c fl.w fl.N
  | 37 => offBTreeKeys fl.c fl.w fl.N
  | 38 => offBTreeVals fl.c fl.w fl.N
  | 39 => offTrieChild fl.c fl.w fl.N 0
  | 40 => offTrieChild fl.c fl.w fl.N 1
  | 41 => offTrieNode fl.c fl.w fl.N 0
  | 42 => offTrieNode fl.c fl.w fl.N 1
  | 43 => offTrieItem fl.c fl.w fl.N 0
  | 44 => offTrieItem fl.c fl.w fl.N 1
  | 45 => epochMetaWordsWhp fl.c fl.w fl.N
  | 46 => fl.U - 1
  | 47 => fl.V - 1
  | 48 => fl.io.usePaged
  | 49 => fl.io.sideBit
  | 50 => fl.io.pgL.metaBase
  | 51 => fl.io.pgL.offDir
  | 52 => fl.io.pgL.offTail
  | 53 => fl.io.pgL.ptrB
  | 54 => fl.io.pgL.w
  | 55 => fl.io.pgL.pgB
  | 56 => fl.io.pgL.maxPages
  | 57 => fl.io.pgL.itemBase
  | 58 => fl.io.pgL.qBits
  | 59 => fl.io.pgL.vBits
  | 60 => fl.io.pgL.nCap
  | 61 => fl.bktHashBase
  | 62 => fl.fpHashBase
  | 63 => fl.io.pgL.hdrBase
  | _ => 0

/-- Memory `mem` stores `fl.paramWord k` across `[fl.pBase, fl.pBase + 64)`. -/
@[expose] def ParamTable (fl : FastEpochLayout) (mem : ℕ → ℕ) : Prop :=
  ∀ k < 64, mem (fl.pBase + k) = fl.paramWord k

/-- `ParamTable` is preserved across memories agreeing on `[fl.pBase, fl.pBase + 64)`. -/
theorem ParamTable.congr {fl : FastEpochLayout} {mem₁ mem₂ : ℕ → ℕ}
    (h : fl.ParamTable mem₁)
    (heq : ∀ addr, fl.pBase ≤ addr → addr < fl.pBase + 64 → mem₂ addr = mem₁ addr) :
    fl.ParamTable mem₂ := fun k hk =>
  (heq (fl.pBase + k) (Nat.le_add_right _ _) (by omega)).trans (h k hk)

/-- Word-address footprint mutable by `FastEpoch` or `FallbackPool` operations (`scalars 1..17`,
`BufRt` header words `32..35`, non-seed tables `[offBktMeta, offPageDir)`, plus
`fl.io.ownedSet`). Strictly excludes `[pBase, pBase + 64)`, `metaBase + 0`, and the active hash
seeds `[metaBase + offBktHash, metaBase + offBktMeta)`. -/
@[expose] def OwnsFastAddr (fl : FastEpochLayout) (addr : ℕ) : Prop :=
  (fl.metaBase + 1 ≤ addr ∧ addr < fl.metaBase + 18) ∨
  (fl.metaBase + 32 ≤ addr ∧ addr < fl.metaBase + 36) ∨
  (fl.metaBase + offBktMeta fl.c fl.w fl.N ≤ addr ∧
    addr < fl.metaBase + offPageDir fl.c fl.w fl.N) ∨
  addr ∈ fl.io.ownedSet

/-! ## Section 3: Static Validity, Sub-Layout Bridges, and Readiness Invariants -/

/-- Static parameter, frontier, word-fit, and disjointness invariant for `FastEpochLayout`. -/
structure Valid (fl : FastEpochLayout) (w_mach frontier : ℕ) : Prop where
  /-- Epoch capacity meets the WHP threshold. -/
  thresh_le : whpThreshold fl.c ≤ fl.N
  /-- Capacity fits within key universe `U`. -/
  N_le_U : fl.N ≤ fl.U
  /-- Key universe `U` fits in `w_mach` bits. -/
  fits_U : Fits w_mach fl.U
  /-- Value universe `V` is positive. -/
  V_pos : 0 < fl.V
  /-- Layout word width matches `w_mach`. -/
  w_eq : w_mach = fl.w
  /-- 64-word static parameter block precedes `metaBase`. -/
  pBase_lt_meta : fl.pBase + 64 ≤ fl.metaBase
  /-- Metadata block lies below `frontier`. -/
  meta_frontier : fl.metaBase + epochMetaWordsWhp fl.c fl.w fl.N ≤ frontier
  /-- Frontier fits in a `w_mach`-bit word. -/
  fits_frontier : Fits w_mach frontier
  /-- Underlying `SlotIoLayout` is valid at `w_mach`. -/
  io_valid : fl.io.Valid w_mach
  /-- Underlying `SlotIoLayout` lies below `frontier`. -/
  io_frontier : fl.io.inFrontier frontier
  /-- `SlotIoLayout` pair capacity equals `fl.N`. -/
  nCap_eq : fl.io.pgL.nCap = fl.N
  /-- Stored quotient bits accommodate `quotBitsWhp U N`. -/
  qBits_le : quotBitsWhp fl.U fl.N ≤ fl.io.pgL.qBits
  /-- Stored value bits equal `valBits V`. -/
  vBits_eq : fl.io.pgL.vBits = valBits fl.V
  /-- Paged `PageArenaLayout` header base lives at `metaBase + 18` (`0` when unpaged). -/
  hdrBase_eq : fl.io.pgL.hdrBase = if fl.io.usePaged = 0 then 0 else fl.metaBase + 18
  /-- `pBase` block is disjoint from `fl.io.ownedSet`. -/
  disj_pBase_io : ∀ addr, fl.pBase ≤ addr → addr < fl.pBase + 64 → addr ∉ fl.io.ownedSet
  /-- Non-page metadata intervals `[0, 18)` and `[32, offPageDir)` are disjoint from
  `fl.io.ownedSet`. -/
  disj_fast_io : ∀ addr,
    ((fl.metaBase ≤ addr ∧ addr < fl.metaBase + 18) ∨
      (fl.metaBase + 32 ≤ addr ∧ addr < fl.metaBase + offPageDir fl.c fl.w fl.N)) →
    addr ∉ fl.io.ownedSet

namespace Valid

/-- `SlotIoLayout` word width equals `fl.w` under `fl.Valid w fr`. -/
theorem w_eq_io {fl : FastEpochLayout} {w fr : ℕ} (hv : fl.Valid w fr) :
    fl.w = fl.io.pgL.w :=
  hv.w_eq.symm.trans hv.io_valid.hwEq

/-- Value universe `V` fits within `2 ^ w` under `fl.Valid w fr`. -/
theorem V_le_pow {fl : FastEpochLayout} {w fr : ℕ} (hv : fl.Valid w fr) :
    fl.V ≤ 2 ^ w :=
  (Nat.le_pow_clog Nat.one_lt_two fl.V).trans
    (Nat.pow_le_pow_right (by decide) (hv.vBits_eq.symm.le.trans hv.io_valid.hvBits))

/-- Machine word width satisfies `11 ≤ w` under `fl.Valid w fr`. -/
theorem w_ge_eleven {fl : FastEpochLayout} {w fr : ℕ} (hv : fl.Valid w fr) : 11 ≤ w := by
  have hbm := (le_bMinWhp fl.c).trans (bMinWhp_le_log hv.thresh_le)
  have hlog := (largeEpoch_param_bounds hv.thresh_le (hv.fits_U.of_le hv.N_le_U)).2.1
  omega

/-- Lower bound `2048 ≤ 2 ^ w` derived from `FastEpochLayout.Valid.w_ge_eleven`. -/
theorem two_pow_ge_2048 {fl : FastEpochLayout} {w fr : ℕ} (hv : fl.Valid w fr) :
    2048 ≤ 2 ^ w :=
  (by decide : 2048 = 2 ^ 11) ▸ Nat.pow_le_pow_right (by decide) hv.w_ge_eleven

/-- Word-fit `Fits w k` for any small constant `k < 2048` under `FastEpochLayout.Valid`. -/
theorem fits_of_lt_2048 {fl : FastEpochLayout} {w fr k : ℕ} (hv : fl.Valid w fr)
    (hk : k < 2048) : Fits w k :=
  hk.trans_le hv.two_pow_ge_2048

private theorem offBktMeta_ge_36 (c w N : ℕ) : 36 ≤ offBktMeta c w N := by
  wram_omega

private theorem offBktMeta_lt_offBTreeMeta (c w N : ℕ) :
    offBktMeta c w N ≤ offBTreeMeta c w N := by
  wram_omega

private theorem offBTreeMeta_le_offPageDir (c w N : ℕ) :
    offBTreeMeta c w N ≤ offPageDir c w N := by
  wram_omega

private theorem offBTreeVals_end_lt_offPageDir (c w N : ℕ) :
    offBTreeVals c w N + packedWords (totalBTreeNodesWhp N) (valsWordBitsWhp N) w ≤
      offPageDir c w N := by
  wram_omega

private theorem offPageDir_le_offEpochEnd (c w N : ℕ) : offPageDir c w N ≤ offEpochEnd c w N := by
  wram_omega

private theorem tailRing_packed_le {c w N : ℕ} (hth : whpThreshold c ≤ N) :
    packedWords (6 * numBucketsWhp N * slabSize N + 16 * numBucketsWhp N) (globalPtrBits N) w ≤
      packedWords (8 * numBucketsWhp N * slabSize N) (globalPtrBits N) w := by
  have hK64 := sixtyFour_le_slabSize hth
  have h16 : 16 * numBucketsWhp N ≤ 2 * slabSize N * numBucketsWhp N :=
    Nat.mul_le_mul_right _ (by omega)
  have hcap : 6 * numBucketsWhp N * slabSize N + 16 * numBucketsWhp N ≤
      8 * numBucketsWhp N * slabSize N := by
    nlinarith
  exact packedWords_mono hcap le_rfl

private theorem tailOwner_packed_le (w N : ℕ) :
    packedWords (16 * numBucketsWhp N * slabSize N) (globalPtrBits N) w ≤
      packedWords (16 * maxTailWhp N) (globalPtrBits N) w := by
  have hcap : 16 * numBucketsWhp N * slabSize N ≤ 16 * maxTailWhp N := by
    unfold maxTailWhp
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left 16 (Nat.le_add_right _ 4)
  exact packedWords_mono hcap le_rfl

/-- Any address in `fl.mp.footprint` lies in either `[metaBase + 10, metaBase + 18)` or
`[metaBase + offBktMeta, metaBase + offBTreeMeta)`. -/
theorem mp_footprint_bounds {fl : FastEpochLayout} {w fr addr : ℕ}
    (hv : fl.Valid w fr) (ha : addr ∈ fl.mp.footprint) :
    (fl.metaBase + 10 ≤ addr ∧ addr < fl.metaBase + 18) ∨
      (fl.metaBase + offBktMeta fl.c fl.w fl.N ≤ addr ∧
        addr < fl.metaBase + offBTreeMeta fl.c fl.w fl.N) := by
  have htr := tailRing_packed_le (w := fl.w) hv.thresh_le
  have hto := tailOwner_packed_le fl.w fl.N
  simp only [BlockPoolLayout.footprint, BlockPoolLayout.hdrReg, BlockPoolLayout.bktMetaReg,
    BlockPoolLayout.slabOfReg, BlockPoolLayout.tailRingReg, BlockPoolLayout.blkReg,
    BlockPoolLayout.tailOwnerReg, BlockPoolLayout.reg, BlockPoolLayout.endOf,
    BlockPoolLayout.tailRingCap, mp, epochBpMetaLayout, Set.mem_union, Set.mem_Ico] at ha
  rcases ha with ((((h | h) | h) | h) | h) | h
  · left
    exact h
  · right
    wram_omega
  · right
    wram_omega
  · right
    wram_omega
  · right
    wram_omega
  · right
    wram_omega

private theorem valid_pageDir_frontier {fl : FastEpochLayout} {w fr : ℕ} (hv : fl.Valid w fr) :
    Fits fl.w fl.N ∧ fl.metaBase + offPageDir fl.c fl.w fl.N ≤ fr := by
  have hN : Fits fl.w fl.N := hv.w_eq ▸ hv.fits_U.of_le hv.N_le_U
  have hend_eq := offEpochEnd_eq_epochMetaWordsWhp (c := fl.c) (w := fl.w) hv.thresh_le
  have hmf := hend_eq ▸ hv.meta_frontier
  have hpg := offPageDir_le_offEpochEnd fl.c fl.w fl.N
  exact ⟨hN, by omega⟩

/-- Derives `BlockPoolLayout.Valid w` for `fl.mp = epochBpMetaLayout ...`. -/
theorem mp_valid {fl : FastEpochLayout} {w fr : ℕ} (hv : fl.Valid w fr) :
    fl.mp.Valid w := by
  have hN : Fits w fl.N := hv.fits_U.of_le hv.N_le_U
  obtain ⟨hptr_w, _, _, _, _, _, _, _, _, _, h16M, hms, h8mk, h4blks, h16mt, _⟩ :=
    largeEpoch_param_bounds hv.thresh_le hN
  have hK64 := sixtyFour_le_slabSize hv.thresh_le
  have hM_pos : 1 ≤ numBucketsWhp fl.N := Nat.two_pow_pos _
  have hptr_lt : fl.N < 2 ^ globalPtrBits fl.N := by
    unfold globalPtrBits
    have hle := Nat.le_pow_clog Nat.one_lt_two (fl.N + 1)
    omega
  obtain ⟨_, hpd_fr⟩ := valid_pageDir_frontier hv
  have htr := tailRing_packed_le (w := fl.w) hv.thresh_le
  have hto := tailOwner_packed_le fl.w fl.N
  have hbt := offBTreeMeta_le_offPageDir fl.c fl.w fl.N
  have hbm := offBktMeta_lt_offBTreeMeta fl.c fl.w fl.N
  have h36 := offBktMeta_ge_36 fl.c fl.w fl.N
  have hff := hv.fits_frontier
  have hdisj := fl.mp.hdisj_of_le (by
      dsimp only [mp, epochBpMetaLayout]
      omega)
    (by
      dsimp only [BlockPoolLayout.endOf, mp, epochBpMetaLayout]
      wram_omega)
    (by
      dsimp only [BlockPoolLayout.endOf, BlockPoolLayout.tailRingCap, mp, epochBpMetaLayout]
      wram_omega)
    (by
      dsimp only [BlockPoolLayout.endOf, BlockPoolLayout.tailRingCap, mp, epochBpMetaLayout]
      wram_omega)
    (by
      dsimp only [BlockPoolLayout.endOf, mp, epochBpMetaLayout]
      wram_omega)
  dsimp only [mp, epochBpMetaLayout] at hdisj ⊢
  refine ⟨hv.w_eq, hptr_w, hM_pos, hK64, (by decide : 1 ≤ 4).trans (Nat.le_add_left _ _), ?_,
    (Nat.le_mul_of_pos_left _ hM_pos).trans_lt (hms.trans_lt hptr_lt),
    Nat.le_of_lt ((Nat.le_mul_of_pos_left (fl.N / slabSize fl.N + 4) (by decide)).trans_lt
      (h4blks.trans_lt hptr_lt)),
    Nat.le_of_lt (h8mk.trans_lt hptr_lt), hN.of_le h16M, hN.of_le hms, hN.of_le h4blks, hdisj,
    ⟨hff.of_le ?_, hff.of_le ?_, hff.of_le ?_,
      hff.of_le ?_, hff.of_le ?_, hff.of_le ?_⟩⟩
  · dsimp only
    decide
  · dsimp only
    omega
  all_goals
    dsimp only [BlockPoolLayout.endOf, BlockPoolLayout.tailRingCap]
    wram_omega

/-- Derives `BlockPoolSysLayout.Valid w` from `FastEpochLayout.Valid`. -/
theorem sys_valid {fl : FastEpochLayout} {w fr : ℕ} (hv : fl.Valid w fr) :
    fl.sysL.Valid w := by
  refine ⟨hv.mp_valid, hv.io_valid, Set.disjoint_left.mpr fun addr hmp hio => ?_⟩
  rcases mp_footprint_bounds hv hmp with ⟨h10, h18⟩ | ⟨hbm, hbt⟩
  · exact hv.disj_fast_io addr (Or.inl ⟨by omega, h18⟩) hio
  · have h36 := offBktMeta_ge_36 fl.c fl.w fl.N
    have hpd := offBTreeMeta_le_offPageDir fl.c fl.w fl.N
    exact hv.disj_fast_io addr (Or.inr ⟨by omega, by omega⟩) hio

/-- Derives `FallbackLayout.Valid w` for `fl.fbL`. -/
theorem fb_valid {fl : FastEpochLayout} {w fr : ℕ} (hv : fl.Valid w fr) :
    fl.fbL.Valid w := by
  have hK_pos : 0 < slabSize fl.N := hv.mp_valid.K_pos
  have hlt := Nat.lt_div_mul_add hK_pos (a := fl.N)
  have hm : fl.N / slabSize fl.N * slabSize fl.N + slabSize fl.N ≤
      (fl.N / slabSize fl.N + 4) * slabSize fl.N := by
    stride_omega
  refine
    { sys_valid := hv.sys_valid
      thresh_le := by simpa only [FallbackLayout.N, fbL, sysL, hv.nCap_eq] using hv.thresh_le
      N_le_U := by simpa only [FallbackLayout.N, fbL, sysL, hv.nCap_eq] using hv.N_le_U
      M_eq := by simp only [FallbackLayout.N, fbL, sysL, mp, epochBpMetaLayout, hv.nCap_eq]
      K_eq := by simp only [FallbackLayout.N, fbL, sysL, mp, epochBpMetaLayout, hv.nCap_eq]
      N_lt_maxBlks_K := by
        simpa only [FallbackLayout.N, hv.nCap_eq, fbL, sysL, mp, epochBpMetaLayout] using
          hlt.trans_le hm
      fits_U := hv.fits_U
      V_le_pow := hv.V_le_pow
      qBits_le := by simpa only [FallbackLayout.N, fbL, sysL, hv.nCap_eq] using hv.qBits_le
      vBits_eq := hv.vBits_eq
      disjoint_hdr_sys := by
        rw [Set.disjoint_left]
        intro addr hh hs
        dsimp only [FallbackLayout.hdrReg, fbL, sysL] at hh hs
        rw [Set.mem_Ico] at hh
        rcases hs with hmp | hio
        · have := offBktMeta_ge_36 fl.c fl.w fl.N
          rcases mp_footprint_bounds hv hmp with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
        · exact hv.disj_fast_io addr (Or.inl ⟨hh.1, by omega⟩) hio
      disjoint_hash_sys := by
        rw [Set.disjoint_left]
        intro addr hb hs
        dsimp only [FallbackLayout.bktHashReg, fbL, FallbackLayout.N, sysL, mp,
          epochBpMetaLayout] at hb hs
        rw [hv.nCap_eq, Set.mem_Ico, bktHashBase] at hb
        have hfp : offBktHash + BitPackedDoubleTabulation.space fl.w (cTabWhp fl.c)
            (dTabWhp fl.c) (bCharWhp fl.N) (bWhp fl.N) = offFpHash fl.c fl.w fl.N := rfl
        have hbm : offFpHash fl.c fl.w fl.N ≤ offBktMeta fl.c fl.w fl.N := by wram_omega
        rcases hs with hmp | hio
        · rcases mp_footprint_bounds hv hmp with ⟨_, _⟩ | ⟨_, _⟩
          · wram_omega
          · omega
        · have hbt := offBTreeMeta_le_offPageDir fl.c fl.w fl.N
          have hbm2 := offBktMeta_lt_offBTreeMeta fl.c fl.w fl.N
          exact hv.disj_fast_io addr (Or.inr ⟨by wram_omega, by wram_omega⟩) hio
      disjoint_hdr_hash := by
        rw [Set.disjoint_left]
        intro addr h1 h2
        dsimp only [FallbackLayout.hdrReg, FallbackLayout.bktHashReg, fbL] at h1 h2
        rw [Set.mem_Ico] at h1 h2
        wram_omega }

/-- Derives `BTreeEpochLayout.Valid fl.w` for `fl.btL` via `valid_epochBTreeLayout`. -/
theorem bt_valid {fl : FastEpochLayout} {w fr : ℕ} (hv : fl.Valid w fr) :
    fl.btL.Valid fl.w := by
  obtain ⟨hN, hpd_fr⟩ := valid_pageDir_frontier hv
  have hbt := offBTreeVals_end_lt_offPageDir fl.c fl.w fl.N
  have hfit_fr : Fits fl.w fr := hv.w_eq ▸ hv.fits_frontier
  have hfit_end : Fits fl.w (fl.metaBase + offBTreeVals fl.c fl.w fl.N +
      packedWords (totalBTreeNodesWhp fl.N) (valsWordBitsWhp fl.N) fl.w) := by
    fits
  exact valid_epochBTreeLayout (c := fl.c) (w := fl.w) (N := fl.N) hv.thresh_le hN
    (by wram_omega)
    (by wram_omega)
    (by wram_omega)
    hfit_end

/-- Derives `EpochTrieLayout.Valid` for `fl.trieL`, giving `BufRt.Valid` and disjointness. -/
theorem trie_valid {fl : FastEpochLayout} {w fr : ℕ} (hv : fl.Valid w fr) :
    fl.trieL.Valid := by
  obtain ⟨hN, hpd_fr⟩ := valid_pageDir_frontier hv
  have h36 := offBktMeta_ge_36 fl.c fl.w fl.N
  have hbm := offBktMeta_lt_offBTreeMeta fl.c fl.w fl.N
  have hc0 : 36 ≤ offTrieChild fl.c fl.w fl.N 0 := by wram_omega
  have hend :
      offTrieItem fl.c fl.w fl.N 1 + trieItemWords fl.w fl.N = offPageDir fl.c fl.w fl.N := by
    wram_omega
  dsimp only [trieL, epochTrieLayout]
  refine ⟨hv.thresh_le, hN, ?_, fun _ hh => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only
    decide
  · dsimp only at hh ⊢
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
    rcases hh with rfl | rfl | rfl | rfl <;> omega
  all_goals dsimp only [EpochTrieLayout.childWords, EpochTrieLayout.metaWords,
    EpochTrieLayout.itemsWords, EpochTrieLayout.endAddr]
  · wram_omega
  · wram_omega
  · wram_omega
  · wram_omega
  · wram_omega
  · exact (hv.w_eq ▸ hv.fits_frontier).of_le (by
      change fl.metaBase + offTrieItem fl.c fl.w fl.N 1 + trieItemWords fl.w fl.N ≤ _
      omega)

/-- Derives `(fl.trieL.toBufRt role).Valid w` from `FastEpochLayout.Valid`. -/
theorem trie_valid_w {fl : FastEpochLayout} {w fr : ℕ} (hv : fl.Valid w fr) (role : ℕ) :
    (fl.trieL.toBufRt role).Valid w :=
  hv.w_eq ▸ EpochTrieLayout.toBufRt_valid hv.trie_valid role

/-- Parameter and frontier bounds for both `FeistelHashLayout` seeds (`bktHash` and `fpHash`). -/
theorem hash_bounds {fl : FastEpochLayout} {w fr : ℕ} (hv : fl.Valid w fr) :
    0 < w0Whp fl.U ∧ w0Whp fl.U ≤ w ∧
    bCharWhp fl.N < w ∧ bWhp fl.N < w ∧ fpBitsWhp fl.N < w ∧
    dTabWhp fl.c < 2 ^ w ∧ cTabWhp fl.c + 1 < 2 ^ w ∧
    BitPackedDoubleTabulation.topEntries (cTabWhp fl.c) (dTabWhp fl.c) (bCharWhp fl.N) < 2 ^ w ∧
    BitPackedDoubleTabulation.botEntries (dTabWhp fl.c) (bCharWhp fl.N) < 2 ^ w ∧
    fl.bktHashBase + BitPackedDoubleTabulation.space fl.w (cTabWhp fl.c) (dTabWhp fl.c)
      (bCharWhp fl.N) (bWhp fl.N) ≤ fr ∧
    fl.fpHashBase + BitPackedDoubleTabulation.space fl.w (cTabWhp fl.c) (dTabWhp fl.c)
      (bCharWhp fl.N) (fpBitsWhp fl.N) ≤ fr := by
  have hw_pos := hv.io_valid.hw
  have hU_lt : fl.U < 2 ^ w := hv.fits_U
  have hN_lt : fl.N < 2 ^ w := hv.fits_U.of_le hv.N_le_U
  obtain ⟨_, _, hbc_w, hbw_w, hfp_w, _, _, _, htop_le, hbot_le, _⟩ :=
    largeEpoch_param_bounds hv.thresh_le hN_lt
  have hbc1 : 1 ≤ 2 ^ bCharWhp fl.N := Nat.one_le_two_pow
  have hc1_le : cTabWhp fl.c + 1 ≤
      BitPackedDoubleTabulation.topEntries (cTabWhp fl.c) (dTabWhp fl.c) (bCharWhp fl.N) := by
    unfold BitPackedDoubleTabulation.topEntries dTabWhp
    have hq := le_qTabWhp fl.c
    have hd_pos : 1 ≤ 2 * qTabWhp fl.c * (cTabWhp fl.c + 1) := by nlinarith
    calc cTabWhp fl.c + 1
        ≤ (cTabWhp fl.c + 1) * (2 * qTabWhp fl.c * (cTabWhp fl.c + 1)) :=
          Nat.le_mul_of_pos_right _ hd_pos
      _ ≤ _ := Nat.le_mul_of_pos_right _ hbc1
  have hd_le : dTabWhp fl.c ≤
      BitPackedDoubleTabulation.botEntries (dTabWhp fl.c) (bCharWhp fl.N) :=
    Nat.le_mul_of_pos_right _ hbc1
  obtain ⟨_, hpd_fr⟩ := valid_pageDir_frontier hv
  have hbt := offBTreeMeta_le_offPageDir fl.c fl.w fl.N
  have hbm_bt := offBktMeta_lt_offBTreeMeta fl.c fl.w fl.N
  have hfp_bm : offFpHash fl.c fl.w fl.N ≤ offBktMeta fl.c fl.w fl.N := Nat.le_add_right _ _
  have hfp_eq : offBktHash + BitPackedDoubleTabulation.space fl.w (cTabWhp fl.c) (dTabWhp fl.c)
      (bCharWhp fl.N) (bWhp fl.N) = offFpHash fl.c fl.w fl.N := rfl
  have hbm_eq : offFpHash fl.c fl.w fl.N + BitPackedDoubleTabulation.space fl.w (cTabWhp fl.c)
      (dTabWhp fl.c) (bCharWhp fl.N) (fpBitsWhp fl.N) = offBktMeta fl.c fl.w fl.N := rfl
  refine ⟨w0Whp_pos fl.U, w0Whp_le_w hw_pos hU_lt.le, hbc_w, hbw_w, hfp_w,
    lt_of_le_of_lt (hd_le.trans hbot_le) hN_lt,
    lt_of_le_of_lt (hc1_le.trans htop_le) hN_lt,
    lt_of_le_of_lt htop_le hN_lt,
    lt_of_le_of_lt hbot_le hN_lt, ?_, ?_⟩
  · wram_omega
  · wram_omega

/-- No address in `[fl.pBase, fl.pBase + 64)` belongs to `fl.OwnsFastAddr`. -/
theorem not_ownsFast_pBase {fl : FastEpochLayout} {w fr addr : ℕ}
    (hv : fl.Valid w fr) (hlo : fl.pBase ≤ addr) (hhi : addr < fl.pBase + 64) :
    ¬fl.OwnsFastAddr addr := by
  have hp := hv.pBase_lt_meta
  rintro (h1 | h2 | h3 | hio)
  · omega
  · omega
  · omega
  · exact hv.disj_pBase_io addr hlo hhi hio

/-- The immutable epoch capacity slot `fl.metaBase` does not belong to `fl.OwnsFastAddr`. -/
theorem not_ownsFast_hdr0 {fl : FastEpochLayout} {w fr : ℕ} (hv : fl.Valid w fr) :
    ¬fl.OwnsFastAddr fl.metaBase := by
  have h36 := offBktMeta_ge_36 fl.c fl.w fl.N
  rintro (h1 | h2 | h3 | hio)
  · omega
  · omega
  · omega
  · exact hv.disj_fast_io fl.metaBase (Or.inl ⟨le_rfl, by omega⟩) hio

/-- No address in the seed region `[metaBase + offBktHash, metaBase + offBktMeta)` belongs to
`fl.OwnsFastAddr`. -/
theorem not_ownsFast_seeds {fl : FastEpochLayout} {w fr addr : ℕ}
    (hv : fl.Valid w fr) (hlo : fl.metaBase + offBktHash ≤ addr)
    (hhi : addr < fl.metaBase + offBktMeta fl.c fl.w fl.N) :
    ¬fl.OwnsFastAddr addr := by
  rintro (h1 | h2 | h3 | hio)
  · wram_omega
  · wram_omega
  · omega
  · have hbt := offBTreeVals_end_lt_offPageDir fl.c fl.w fl.N
    have hbm := offBktMeta_lt_offBTreeMeta fl.c fl.w fl.N
    exact hv.disj_fast_io addr (Or.inr ⟨by wram_omega, by wram_omega⟩) hio

/-- Every address owned by `fl.sysL` lies within `fl.OwnsFastAddr`. -/
theorem sys_owns {fl : FastEpochLayout} {w fr addr : ℕ} (hv : fl.Valid w fr)
    (ha : addr ∈ fl.sysL.OwnsAddr) : fl.OwnsFastAddr addr := by
  rcases ha with hmp | hio
  · rcases mp_footprint_bounds hv hmp with ⟨h10, h18⟩ | ⟨hbm, hbt⟩
    · exact Or.inl ⟨by omega, h18⟩
    · have := offBTreeMeta_le_offPageDir fl.c fl.w fl.N
      exact Or.inr (Or.inr (Or.inl ⟨hbm, by omega⟩))
  · exact Or.inr (Or.inr (Or.inr hio))

end Valid

/-- Every address owned by `fl.trieL.toBufRt role` lies within `fl.OwnsFastAddr`. -/
theorem trie_owns (fl : FastEpochLayout) (role addr : ℕ)
    (ha : addr ∈ (fl.trieL.toBufRt role).ownedSet) : fl.OwnsFastAddr addr := by
  simp only [BufRt.ownedSet, BufRt.hdrSet, BufRt.childSet, BufRt.metaSet, BufRt.itemsSet,
    BufRt.seg, BufRt.childEntries, BufRt.metaEntries, BufRt.itemsEntries,
    EpochTrieLayout.toBufRt, FastEpochLayout.trieL, epochTrieLayout, Set.mem_union,
    Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_Ico] at ha
  split_ifs at ha
  all_goals
    rcases ha with ((ha | ha) | ha) | ha
    · rcases ha with rfl | rfl
      all_goals exact Or.inr (Or.inl ⟨by omega, by omega⟩)
    all_goals
      dsimp only [offTrieChild, offTrieNode, offTrieItem] at ha
      exact Or.inr (Or.inr (Or.inl ⟨by wram_omega, by wram_omega⟩))

end FastEpochLayout

/-- Frontier bound for `(fl.trieL.toBufRt role)` derived from `fl.Valid w fr`. -/
theorem trie_inFrontier {fl : FastEpochLayout} {w fr : ℕ}
    (hv : fl.Valid w fr) (role : ℕ) : (fl.trieL.toBufRt role).inFrontier fr := by
  have hend := offEpochEnd_eq_epochMetaWordsWhp (c := fl.c) (w := fl.w) hv.thresh_le
  have hmf := hv.meta_frontier
  rw [← hend] at hmf
  have hle := EpochTrieLayout.toBufRt_endAddr_le
    (L := fl.trieL) (Nat.le_of_add_right_le hv.trie_valid.hi0_le_i1) role
  refine hle.trans ?_
  dsimp only [EpochTrieLayout.endAddr, EpochTrieLayout.itemsWords, FastEpochLayout.trieL,
    epochTrieLayout]
  wram_omega

/-- Runtime readiness invariant for `RealizesBounded .exact` on `FastEpoch` programs: combines
`fl.Valid w s.frontier`, `fl.ParamTable s.mem`, and valid Stage-1 odd-multiplier bounds at both
seed base addresses. Preserved across any transition keeping `frontier` fixed that agrees outside
`OwnsFastAddr` (mutations confined inside `OwnsFastAddr`). -/
@[expose] def FastLayoutReady (w : ℕ) (fl : FastEpochLayout) (s : Memory.State) : Prop :=
  fl.Valid w s.frontier ∧
  fl.ParamTable s.mem ∧
  s.mem fl.bktHashBase < 2 ^ (w0Whp fl.U - 1) ∧
  s.mem fl.fpHashBase < 2 ^ (w0Whp fl.U - 1)

/-- Frame preservation for `FastLayoutReady` under `Memory.Modifies S s s'` when
`S ⊆ fl.OwnsFastAddr` and `s'.frontier = s.frontier`. -/
theorem FastLayoutReady.of_modifies {w : ℕ} {fl : FastEpochLayout} {S : Set ℕ}
    {s s' : Memory.State} (hr : FastLayoutReady w fl s) (hfr : s'.frontier = s.frontier)
    (hS : ∀ a ∈ S, fl.OwnsFastAddr a) (hm : Memory.Modifies S s s') :
    FastLayoutReady w fl s' := by
  obtain ⟨hv, hpt, hbkt, hfp⟩ := hr
  obtain ⟨_, _, _, _, _, _, _, _, _, hbkt_fr, hfp_fr⟩ := hv.hash_bounds
  have hsp_bkt := BitPackedDoubleTabulation.space_pos fl.w (cTabWhp fl.c) (dTabWhp fl.c)
    (bCharWhp fl.N) (bWhp fl.N)
  have hsp_fp := BitPackedDoubleTabulation.space_pos fl.w (cTabWhp fl.c) (dTabWhp fl.c)
    (bCharWhp fl.N) (fpBitsWhp fl.N)
  have hp_fr := hv.pBase_lt_meta.trans (le_trans (Nat.le_add_right _ _) hv.meta_frontier)
  have hout : ∀ a < s.frontier, ¬fl.OwnsFastAddr a → s'.mem a = s.mem a := fun a ha hnot =>
    hm.2 a ha fun haS => hnot (hS a haS)
  have hbkt_eq : s'.mem fl.bktHashBase = s.mem fl.bktHashBase :=
    hout _ (by wram_omega) (hv.not_ownsFast_seeds (by wram_omega) (by wram_omega))
  have hfp_eq : s'.mem fl.fpHashBase = s.mem fl.fpHashBase :=
    hout _ (by wram_omega) (hv.not_ownsFast_seeds (by wram_omega) (by wram_omega))
  refine ⟨hfr.symm ▸ hv, hpt.congr fun a h1 h2 =>
    hout a (by omega) (hv.not_ownsFast_pBase h1 h2), hbkt_eq ▸ hbkt, hfp_eq ▸ hfp⟩

/-- Frame preservation for `FastLayoutReady` under any state transition that keeps `frontier`
fixed and agrees outside `fl.OwnsFastAddr`. -/
theorem FastLayoutReady.of_frame {w : ℕ} {fl : FastEpochLayout} {s s' : Memory.State}
    (hr : FastLayoutReady w fl s) (hfr : s'.frontier = s.frontier)
    (hout : ∀ addr, ¬fl.OwnsFastAddr addr → s'.mem addr = s.mem addr) :
    FastLayoutReady w fl s' :=
  FastLayoutReady.of_modifies (S := {a | fl.OwnsFastAddr a}) hr hfr (fun _ ha => ha)
    ⟨hfr.symm.le, fun a _ ha => hout a ha⟩

/-- Uniform `RealizesBounded` precondition parameterized solely by `(w, pBase, s)`. -/
@[expose] def FastProgPre (w pBase : ℕ) (s : Memory.State) : Prop :=
  ∃ fl : FastEpochLayout, fl.pBase = pBase ∧ FastLayoutReady w fl s

/-- Uniform `pBase` bounds projected from `FastProgPre`. -/
theorem FastProgPre.pBase_bound {w pBase : ℕ} {s : Memory.State} (h : FastProgPre w pBase s) :
    11 ≤ w ∧ pBase + 64 ≤ s.frontier := by
  obtain ⟨fl, rfl, hv, _, _, _⟩ := h
  exact ⟨hv.w_ge_eleven, hv.pBase_lt_meta.trans (le_trans (Nat.le_add_right _ _) hv.meta_frontier)⟩

/-! ## Section 4: Concrete Layout & Sub-Layout Non-Vacuity Witness -/

private theorem lt_two_pow_sub_seven {n : ℕ} (hn : 12 ≤ n) : n < 2 ^ (n - 7) := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [Nat.succ_sub (by omega), Nat.pow_succ]
    omega

private theorem witness_paramWord_fits_lo {fl : FastEpochLayout} {w fr k : ℕ}
    (hw128 : 128 ≤ w) (hv : fl.Valid w fr) (hc : fl.c = 1) (hk : k < 29) :
    Fits w (fl.paramWord k) := by
  have hN_lt : Fits w fl.N := hv.fits_U.of_le hv.N_le_U
  obtain ⟨hptr, _, hbc_w, hbw_w, hfp_w, hnm_w, hkw_w, hvw_w, _, _, h16m, hms, h8mk, h4blks,
    h16mt, hbt_tot, _, h6tr, h6q, _, _⟩ := largeEpoch_param_bounds hv.thresh_le hN_lt
  obtain ⟨_, hw0_w, hbc_lt, _, _, hdt_lt, hc1_lt, _, _, _, _⟩ := hv.hash_bounds
  have h8L12 : 8 * slabScale fl.N ^ 12 ≤ qEpochWhp fl.N :=
    (Nat.mul_le_mul_right _ ((by decide : 8 ≤ 2 ^ 6).trans
      (Nat.pow_le_pow_left (two_le_slabScale fl.N) 6))).trans_eq
      (by rw [qEpochWhp, show 18 = 6 + 12 from rfl, pow_add])
  have hN : ∀ {x}, x ≤ fl.N → Fits w x := fun h => hN_lt.of_le h
  have hw_lt : ∀ {x}, x ≤ w → Fits w x := fun h => Nat.lt_of_le_of_lt h Nat.lt_two_pow_self
  have h8t := eight_le_tMinWhp hv.thresh_le
  have hq_le : qEpochWhp fl.N ≤ fl.N := by omega
  have hrred : rRedWhp fl.c fl.N < 2 ^ w := by
    have hmul : cTabWhp 1 * bCharWhp fl.N < 2 ^ 6 * 2 ^ (w - 7) :=
      (Nat.mul_lt_mul_of_pos_left (hbc_lt.trans (lt_two_pow_sub_seven (by omega)))
        (by decide)).trans_le (Nat.mul_le_mul_right _ (by decide : cTabWhp 1 ≤ 2 ^ 6))
    rw [← pow_add, show 6 + (w - 7) = w - 1 from by omega] at hmul
    unfold rRedWhp
    exact (hc ▸ hmul).trans (Nat.pow_lt_pow_right (by decide) (by omega))
  have h28 : 4 * (cTabWhp fl.c + 2) < 2 ^ w := hc ▸ ((by decide : 4 * (cTabWhp 1 + 2) < 2 ^ 9).trans
    (Nat.pow_lt_pow_right (by decide) (by decide : 9 < 128))).trans_le
    (Nat.pow_le_pow_right (by decide) hw128)
  match k with
  | 0 => exact hN_lt
  | 1 => exact hv.fits_frontier.of_le (hv.meta_frontier.trans' (Nat.le_add_right _ _))
  | 2 => exact hw_lt hv.w_eq.symm.le
  | 3 => exact hw_lt hw0_w
  | 4 => exact hrred
  | 5 => exact Nat.lt_of_succ_lt hc1_lt
  | 6 => exact hdt_lt
  | 7 => exact hw_lt hbc_w.le
  | 8 => exact hw_lt hbw_w.le
  | 9 => exact hw_lt hfp_w.le
  | 10 => exact hw_lt hptr
  | 11 => exact hN (Nat.le_trans (Nat.le_mul_of_pos_left (2 ^ bWhp fl.N) (by decide)) h16m)
  | 12 => exact hN (Nat.le_trans (Nat.le_mul_of_pos_left (slabSize fl.N)
      (Nat.mul_pos (by decide) (Nat.two_pow_pos _))) h8mk)
  | 13 => exact hN (Nat.le_trans (Nat.le_mul_of_pos_left (maxSlabsPerBktWhp fl.N)
      (Nat.two_pow_pos _)) hms)
  | 14 => exact hN (by omega : fl.N / slabSize fl.N + 4 ≤ fl.N)
  | 15 => exact hN (by omega : maxTailWhp fl.N ≤ fl.N)
  | 16 => exact hw_lt hnm_w.le
  | 17 => exact hw_lt hkw_w.le
  | 18 => exact hw_lt hvw_w.le
  | 19 => exact hw_lt ((Nat.le_mul_of_pos_left (valLaneBitsWhp fl.N) (by omega)).trans hvw_w.le)
  | 20 => exact hN ((tMinWhp_le_slabScale fl.N).trans
      ((Nat.le_self_pow (by decide : 18 ≠ 0) _).trans hq_le))
  | 21 => exact hN ((Nat.le_mul_of_pos_left (nSliceWhp fl.N)
      (Nat.mul_pos (by decide) (Nat.two_pow_pos _))).trans hbt_tot)
  | 22 => exact hN (by omega : maxTrieNodesWhp fl.c fl.N ≤ fl.N)
  | 23 => exact hN hq_le
  | 24 =>
    exact (sMaxWhp_le_pow_bChar hv.thresh_le).trans_lt (Nat.pow_lt_pow_right (by decide) hbc_lt)
  | 25 => exact hN ((Nat.mul_le_mul_right _ (by decide : 4 ≤ 8)).trans (h8L12.trans (by omega)))
  | 26 => exact hN (by omega : 6 * slabScale fl.N ^ 12 ≤ fl.N)
  | 27 => exact hN (by omega : 8 * slabScale fl.N ^ 12 ≤ fl.N)
  | 28 => exact h28
  | _ + 29 => exact absurd hk (by omega)

private theorem witness_paramWord_fits_hi {fl : FastEpochLayout} {w fr k : ℕ}
    (hv : fl.Valid w fr) (hup : fl.io.usePaged = 0) (hsb : fl.io.sideBit = 0)
    (hmb : fl.io.pgL.metaBase = 0) (hod : fl.io.pgL.offDir = 0) (hot : fl.io.pgL.offTail = 0)
    (hpb : fl.io.pgL.ptrB = 0) (hpgb : fl.io.pgL.pgB = 0) (hmp : fl.io.pgL.maxPages = 0)
    (hk29 : 29 ≤ k) (hk : k < 64) : Fits w (fl.paramWord k) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, hbkt_fr, hfp_fr⟩ := hv.hash_bounds
  have hw_lt : ∀ {x}, x ≤ w → Fits w x := fun h => Nat.lt_of_le_of_lt h Nat.lt_two_pow_self
  have h_fr : ∀ {x}, x ≤ fr → Fits w x := fun h => hv.fits_frontier.of_le h
  have h_off : ∀ {o}, o ≤ offEpochEnd fl.c fl.w fl.N → Fits w o := fun {o} h =>
    h_fr ((Nat.le_add_left o fl.metaBase).trans ((Nat.add_le_add_left
      (h.trans (offEpochEnd_eq_epochMetaWordsWhp hv.thresh_le).le) _).trans hv.meta_frontier))
  have hdt : fl.dtOffBot ≤ offFpHash fl.c fl.w fl.N :=
    (Nat.le_add_right _ _).trans (Nat.le_add_left _ _)
  obtain ⟨j, rfl⟩ : ∃ j : Fin 35, k = 29 + j.val :=
    ⟨⟨k - 29, by omega⟩, (Nat.add_sub_cancel' hk29).symm⟩
  fin_cases j
  all_goals
    dsimp only [FastEpochLayout.paramWord]
    simp only [hup, hsb, hmb, hod, hot, hpb, hpgb, hmp]
    first
    | exact Nat.two_pow_pos _ | exact (Nat.sub_le fl.U 1).trans_lt hv.fits_U
    | exact Nat.lt_of_lt_of_le (Nat.sub_lt hv.V_pos zero_lt_one) hv.V_le_pow
    | exact hw_lt hv.io_valid.hqBits | exact hw_lt hv.io_valid.hvBits
    | exact hv.nCap_eq ▸ hv.fits_U.of_le hv.N_le_U
    | exact Nat.lt_of_le_of_lt hv.io_valid.hwEq.symm.le Nat.lt_two_pow_self
    | exact h_fr (hbkt_fr.trans' (Nat.le_add_right _ _))
    | exact h_fr (hfp_fr.trans' (Nat.le_add_right _ _))
    | exact h_off (offEpochEnd_eq_epochMetaWordsWhp hv.thresh_le).symm.le
    | exact h_off (hdt.trans (by wram_omega)) | exact h_off (by wram_omega)
    | exact h_fr ((Nat.le_add_right _ _).trans
        (by simpa only [SlotIoLayout.inFrontier, hup, hsb, ↓reduceIte] using hv.io_frontier))
    | exact h_fr (by simp only [hv.hdrBase_eq, hup, ↓reduceIte, Nat.zero_le])

private theorem concrete_witness_core :
    ∃ (w : ℕ) (fl : FastEpochLayout) (frW : ℕ),
      fl.c = 1 ∧ fl.pBase = 0 ∧ fl.metaBase = 64 ∧ fl.io.usePaged = 0 ∧
      fl.io.sideBit = 0 ∧ fl.io.pgL.metaBase = 0 ∧ fl.io.pgL.offDir = 0 ∧
      fl.io.pgL.offTail = 0 ∧ fl.io.pgL.ptrB = 0 ∧ fl.io.pgL.pgB = 0 ∧
      fl.io.pgL.maxPages = 0 ∧ 128 ≤ w ∧ frW < w ∧ 64 ≤ fl.bktHashBase ∧
      64 ≤ fl.fpHashBase ∧ fl.Valid w frW := by
  let N := whpThreshold 1
  let qB := quotBitsWhp N N
  let vB := valBits 2
  let frBd := 64 + ((60000 * N * Dynamic.logLogFactor N) + 120) + (N * (qB + vB) + 2)
  let w := max 128 (frBd + 1)
  let io : SlotIoLayout :=
    { usePaged := 0, sideBit := 0
      pgL := { w, qBits := qB, vBits := vB, ptrB := 0, pgB := 0, maxPages := 0, nCap := N
               metaBase := 0, hdrBase := 0, offDir := 0, offTail := 0
               itemBase := 64 + epochMetaWordsWhp 1 w N } }
  let fl : FastEpochLayout := { c := 1, U := N, V := 2, w, N, metaBase := 64, pBase := 0, io }
  let frW := 64 + epochMetaWordsWhp 1 w N + packedWords N (qB + vB) w
  have hfr_w : frBd < w := lt_of_lt_of_le (Nat.lt_succ_self frBd) (le_max_right _ _)
  have hceil (A : ℕ) : (A + w - 1) / w ≤ A := Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by
    have := Nat.mul_succ w A
    have := Nat.le_mul_of_pos_left A (by omega : 0 < w)
    omega))
  have hfrW_lt : frW < w := by
    have := (epochMetaWordsWhp_le_bits 1 w N).trans (Nat.add_le_add_right (hceil _) 120)
    have : packedWords N (qB + vB) w ≤ N * (qB + vB) + 2 := Nat.add_le_add_right (hceil _) 2
    omega
  have hwN : N < 2 ^ w := by
    have : 1 ≤ Dynamic.logLogFactor N := Dynamic.one_le_logLogFactor N
    have : N ≤ 60000 * N * Dynamic.logLogFactor N := by nlinarith
    have hN_fr : N ≤ frBd := by
      dsimp only [frBd]
      omega
    exact (hN_fr.trans_lt hfr_w).trans Nat.lt_two_pow_self
  have hqB : qB ≤ globalPtrBits N :=
    (Nat.sub_le (Nat.clog 2 N) (bWhp N)).trans (Nat.clog_mono_right 2 (Nat.le_succ N))
  have hvB : vB ≤ 1 := (Nat.clog_le_iff_le_pow (by decide)).mpr (by decide)
  have hio_v : io.Valid w := ⟨by omega, rfl, hqB.trans (globalPtrBits_le_w le_rfl hwN),
    hvB.trans (by omega), fun _ h => absurd rfl h, fun h => absurd rfl h⟩
  have hdisj : ∀ a, (64 + epochMetaWordsWhp 1 w N ≤ a → False) → a ∉ io.ownedSet := fun a h m => by
    simp only [SlotIoLayout.ownedSet, PageArenaLayout.itemSet, io, ↓reduceIte, Set.mem_Ico] at m
    exact h m.1
  have hv : fl.Valid w frW :=
    { thresh_le := le_rfl, N_le_U := le_rfl, fits_U := hwN, V_pos := by decide
      w_eq := rfl, pBase_lt_meta := le_rfl, meta_frontier := Nat.le_add_right _ _
      fits_frontier := hfrW_lt.trans Nat.lt_two_pow_self, io_valid := hio_v
      io_frontier := le_rfl, nCap_eq := rfl, qBits_le := le_rfl, vBits_eq := rfl
      hdrBase_eq := rfl
      disj_pBase_io := fun _ _ h => hdisj _ (by
        dsimp only [fl] at h
        omega)
      disj_fast_io := fun _ h => hdisj _ (by
        dsimp only [fl] at h
        have h36 : 36 ≤ offPageDir 1 w N := by wram_omega
        have hpd := (FastEpochLayout.Valid.offPageDir_le_offEpochEnd 1 w N).trans
          (offEpochEnd_eq_epochMetaWordsWhp (c := 1) (w := w) (N := N) le_rfl).le
        rcases h with ⟨_, _⟩ | ⟨_, _⟩ <;> omega) }
  refine ⟨w, fl, frW, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, le_max_left _ _,
    hfrW_lt, ?_, ?_, hv⟩
  · dsimp only [fl]
    wram_omega
  · dsimp only [fl]
    wram_omega

/-- Construct a concrete `FastEpochLayout.Valid` witness with `pBase = 0`, `metaBase = 64`,
non-paged slot I/O (`usePaged = 0`), and `64 ≤ bktHashBase, fpHashBase`. -/
theorem FastEpochLayout.exists_valid_witness :
    ∃ (w : ℕ) (fl : FastEpochLayout) (frW : ℕ),
      fl.pBase = 0 ∧ fl.metaBase = 64 ∧ fl.io.usePaged = 0 ∧
      64 ≤ fl.bktHashBase ∧ 64 ≤ fl.fpHashBase ∧ fl.Valid w frW := by
  obtain ⟨w, fl, frW, _, hp, hmb, hup, _, _, _, _, _, _, _, _, _, hbkt, hfp, hv⟩ :=
    concrete_witness_core
  exact ⟨w, fl, frW, hp, hmb, hup, hbkt, hfp, hv⟩

/-- Construct a concrete well-formed, ready, zeroed-region `FastEpochLayout` witness with
`pBase = 0`, `metaBase = 64`, `io.usePaged = 0`, and `io.StateInvWithSlack s₀.mem 0 0`. -/
theorem FastEpochLayout.exists_ready_wellFormed_witness :
    ∃ (w : ℕ) (fl : FastEpochLayout) (s₀ : Memory.State),
      fl.pBase = 0 ∧ fl.metaBase = 64 ∧ fl.io.usePaged = 0 ∧
      Memory.WellFormed w s₀ ∧ FastLayoutReady w fl s₀ ∧
      (∀ a, 64 ≤ a → s₀.mem a = 0) ∧ fl.io.StateInvWithSlack s₀.mem 0 0 := by
  obtain ⟨w, fl, frW, hc, hp, hup, hup0, hsb, hmb, hod, hot, hpb, hpgb, hmp, hw128, hfr_lt,
    hbkt, hfp, hv⟩ := concrete_witness_core
  let s₀ : Memory.State := ⟨fun a => if a < 64 then fl.paramWord a else 0, frW⟩
  have hm0 {a} (ha : 64 ≤ a) : s₀.mem a = 0 := by simp only [s₀, Nat.not_lt.mpr ha, ↓reduceIte]
  have hr₀ : FastLayoutReady w fl s₀ :=
    ⟨hv, fun k hk => by simp only [s₀, hp, Nat.zero_add, hk, ↓reduceIte],
      hm0 hbkt ▸ Nat.two_pow_pos _, hm0 hfp ▸ Nat.two_pow_pos _⟩
  have hwf : Memory.WellFormed w s₀ := ⟨hv.fits_frontier, fun a => by
    dsimp only [s₀]
    split_ifs with ha
    · by_cases h29 : a < 29
      · exact witness_paramWord_fits_lo hw128 hv hc h29
      · exact witness_paramWord_fits_hi hv hup0 hsb hmb hod hot hpb hpgb hmp (by omega) ha
    · exact Nat.two_pow_pos _⟩
  exact ⟨w, fl, s₀, hp, hup, hup0, hwf, hr₀, fun _ h => hm0 h,
    by simp only [SlotIoLayout.StateInvWithSlack, hup0, ↓reduceIte, Nat.zero_le]⟩

private example :
    ∃ (w : ℕ) (fl : FastEpochLayout) (s : Memory.State),
      FastProgPre w fl.pBase s ∧
      fl.sysL.Valid w ∧ fl.fbL.Valid w ∧ fl.btL.Valid fl.w ∧ fl.trieL.Valid ∧
      (fl.trieL.toBufRt 0).Valid w ∧ (fl.trieL.toBufRt 1).Valid w ∧
      Disjoint (fl.trieL.toBufRt 0).ownedSet (fl.trieL.toBufRt 1).ownedSet := by
  obtain ⟨w, fl, frW, hp, _, _, hbkt, hfp, hv⟩ := FastEpochLayout.exists_valid_witness
  let s : Memory.State := ⟨fun a => if a < 64 then fl.paramWord a else 0, frW⟩
  have hs0 {a} (ha : 64 ≤ a) : s.mem a < 2 ^ (w0Whp fl.U - 1) := by
    dsimp only [s]
    split_ifs
    · omega
    · exact Nat.two_pow_pos _
  have hr : FastLayoutReady w fl s :=
    ⟨hv, fun k hk => by simp only [s, hp, Nat.zero_add, hk, ↓reduceIte], hs0 hbkt, hs0 hfp⟩
  exact ⟨w, fl, s, ⟨fl, rfl, hr⟩, hv.sys_valid, hv.fb_valid, hv.bt_valid, hv.trie_valid,
    hv.trie_valid_w 0, hv.trie_valid_w 1,
    EpochTrieLayout.toBufRt_disjoint hv.trie_valid (by decide) (by decide) (by decide)⟩

end Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp

end
