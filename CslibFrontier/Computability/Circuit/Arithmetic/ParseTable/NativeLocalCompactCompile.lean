/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeLocalCompactTree

/-!
# Full `CompactHead` compiler and orbit soundness

This module compiles any decoded `SelectedBlocks` local-data tree into a `Recipe.CompactHead`
whose encoding length is free of unary `W` (`O_{T,k,Wd}(W.size + 1)`) and whose final `T.degree`
registers hold the exact terminal departure widths `(M j).width ((x.1, d), x.2)`.

## Main definitions

* `BinaryLane.compileShrinksLeafAt`: recursive leaf compiler for `SelectedShrinks`.
* `BinaryLane.compileBlocksLeafAt`: recursive leaf compiler for `SelectedBlocks`.
* `BinaryLane.BlockTables.orbitCompactHead`: the compact local head for a layout `lam` and output
  base `b`, shared across the entire lane orbit and all summands with layout `lam`.
* `BinaryLane.compileCeiling`: uniform register-value ceiling linear in `W + 2 ^ (stageBits ...)`.
* `BinaryLane.BlockTables.compactHeadSizeBound`: `n`-free, `W`-free encoding-length factor for
  `orbitCompactHead`.

## Main results

* `BinaryLane.BlockTables.decodeCompactRecipe_orbitCompactHead`: `decodeCompactRecipe` on
  `orbitCompactHead` computes the exact local recipe of every decoded summand at every terminal
  position `x`.
* `BinaryLane.BlockTables.runCompactRegs_orbitCompactHead_departure`: the last `T.degree`
  registers of `runCompactRegs` on `orbitCompactHead.1` hold `(M j).width ((x.1, d), x.2)`.
* `BinaryLane.BlockTables.length_eCompactHead_orbitCompactHead_le`: the encoded compact head has
  length at most `compactHeadSizeBound T k Wd * (W.size + 1)`.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking

open SixPartyLayout Geometry PortRefresh RotationMap
open Recipe

/-! ### Part 1: General register and grid helpers -/

namespace Recipe

theorem regVal_runCompactRegs_eq_getD (bound : ℕ) (input : List Bool) (prog : List CompactReg)
    (r : ℕ) :
    regVal bound (runCompactRegs bound input prog) r =
      (runCompactRegs bound input prog).getD r 0 :=
  regVal_runCompactRegs bound input prog r

section Append

variable {V E W F U H K : Type} [Finite V] [Finite W] [CommSemiring K]
  {src dst : E → V} {src' dst' : F → W} {src'' dst'' : H → U}
  {N : WidthNetwork src dst K} {M : WidthNetwork src' dst' K}
  {T : WidthNetwork src'' dst'' K} {first : V → W} {last : W → U}
  {A : W → Type} {B : U → Type} {k : ℕ} {scalar : Fin k → K}
  {a : PreparedContraction N M first A} {b : PreparedContraction M T last B}
  {earlierKey : ∀ v (mid : {z // last z = v}), A mid.val → B v}
  {decode : ∀ v, B v → Option ((mid : {z // last z = v}) × A mid.val)} {v : U}
  {recOf : ((e : H) → BitString (T.width e)) → List Bool}
  {lowerB : {z // last z = v} → ((e : F) → BitString (M.width e)) → List Bool}
  {lowerA : ∀ mid : {z // last z = v}, {u : V // first u = mid.val} →
    ((e : E) → BitString (N.width e)) → List Bool}
  (bank : (a.append b earlierKey decode).ScalarBank v scalar)
  (ub : Bundle b v bank.upper recOf lowerB)
  (lb : ∀ mid, Bundle a mid.val (bank.lower mid) (lowerB mid) (lowerA mid))

theorem Bundle.leafAt_append_zero (p : List ℕ) :
    (Bundle.append bank ub lb).data.leafAt (0 :: p) = ub.data.leafAt p :=
  rfl

theorem Bundle.leafAt_append_succ (i : ℕ) (p : List ℕ) :
    (Bundle.append bank ub lb).data.leafAt ((i + 1) :: p) =
      if h : i < ub.data.recipe.oldOut.length then (lb (ub.owners.symm ⟨i, h⟩)).data.leafAt p
      else none :=
  LocalData.leafAtList_ofFn (fun idx : Fin ub.data.recipe.oldOut.length =>
    (lb (ub.owners.symm idx)).data) i p

theorem Bundle.leafAt_append_succ_of_lt
    {i : ℕ} (hi : i < ub.data.recipe.oldOut.length) (p : List ℕ) :
    (Bundle.append bank ub lb).data.leafAt ((i + 1) :: p) =
      (lb (ub.owners.symm ⟨i, hi⟩)).data.leafAt p :=
  (Bundle.leafAt_append_succ bank ub lb i p).trans (dite_eq_left hi)

theorem Bundle.leafAt_append_succ_of_ge
    {i : ℕ} (hi : ¬ i < ub.data.recipe.oldOut.length) (p : List ℕ) :
    (Bundle.append bank ub lb).data.leafAt ((i + 1) :: p) = none :=
  (Bundle.leafAt_append_succ bank ub lb i p).trans (dite_eq_right hi)

end Append

section Rekey

variable {V E W F K : Type} [Finite V] [CommSemiring K]
  {src dst : E → V} {src' dst' : F → W}
  {N : WidthNetwork src dst K} {M : WidthNetwork src' dst' K}
  {place : V → W} {A A' : W → Type} {k : ℕ} {scalar : Fin k → K}
  {eval : PreparedContraction N M place A}
  (key : ∀ v, A v → A' v) (decode : ∀ v, A' v → Option (A v)) {v : W}
  {bank : (eval.rekey key decode).ScalarBank v scalar}
  {recOf : ((e : F) → BitString (M.width e)) → List Bool}
  {lowerRec : {u : V // place u = v} → ((e : E) → BitString (N.width e)) → List Bool}
  {c : ℕ} (order' : A' v ≃ Fin c) (inner : Bundle eval v bank.unrekey recOf lowerRec)

theorem Bundle.leafAt_rekey_zero (p : List ℕ) :
    (Bundle.rekey key decode order' inner).data.leafAt (0 :: p) = inner.data.leafAt p :=
  rfl

theorem Bundle.leafAt_rekey_nil :
    (Bundle.rekey key decode order' inner).data.leafAt [] = none :=
  rfl

theorem Bundle.leafAt_rekey_succ (i : ℕ) (p : List ℕ) :
    (Bundle.rekey key decode order' inner).data.leafAt ((i + 1) :: p) = none :=
  rfl

end Rekey

end Recipe

namespace BinaryLane

open NativeOwnerSchedule PlacementTable.NativeBlock SixPartyLayout.NativeShrinkLookupBatch
  BlockTables

theorem RefreshNumbering.emitRefreshRecvRegs_restoredW_lt {D : Type} [Fintype D]
    {n p r d₀ pad : ℕ} (L_lvl : Level n (2 ^ p) (p + r))
    (ports : RotationMap (Fin (2 ^ p)) D) (hn : 2 ≤ 2 ^ p)
    (nl : ∀ v i, ports.neighbor v i ≠ v) (slots : Slot D pad ≃ Fin d₀)
    (res power : ℕ) (v : Fin (n * 2 ^ p) × BitString r)
    (midReg : Arc n (2 ^ p) (p + r) → ℕ) (refWordReg : Fin (2 ^ p) → D → ℕ)
    (prog : List CompactReg) (s : Fin (d₀ + d₀)) :
    (RefreshNumbering.emitRefreshRecvRegs L_lvl ports hn nl slots res power v midReg
      refWordReg prog).restoredW s <
    (RefreshNumbering.emitRefreshRecvRegs L_lvl ports hn nl slots res power v midReg
      refWordReg prog).prog.length := by
  simp only [RefreshNumbering.emitRefreshRecvRegs, emitFinRegs, List.length_append,
    List.length_ofFn]
  omega

theorem BlockSelection.FollowsFixedGrid.exists_dir_div {K D : Type} [Field K] [Fintype D]
    [DecidableEq D] {T : BlockTables K D} {v : T.Valid} {n r : ℕ}
    {L : Level n T.degree (laneBits T.port r T.degrees)}
    {F : Level (T.nextBases n) T.degree r}
    {place : BlockVertexHistory T.graph v.portOrder v.loopless T.slots T.degrees L F}
    {N : L.Network K} {M : F.Network K} {choice : T.BlockSelection v place N M}
    (fc : choice.FollowsFixedGrid T) :
    ∃ dir : _ → RefreshTie (Fin (2 ^ T.port)) → Fin (T.resolution + 1),
      (∀ y a, (dir y a).val =
        (RefreshNumbering.plan place.middle choice.middle).blockWidth y a /
          ((choice.term.template y).copies * T.power) + 1) ∧
      choice.term.FollowsGrid T.slot₀ T.table dir := by
  rcases fc with ⟨dir, hdir, fg⟩
  refine ⟨dir, fun y a => ?_, fg⟩
  rw [hdir y a, WireEnergyGrid.direction, choice.indexed.copies_eq y]

/-! ### Part 2: Uniform structural bounds and register ceilings -/

/-- Uniform per-leaf register count bound for a shrinking step of degree `(2 ^ j, out)`. -/
def shrinkStepRegBound (j out : ℕ) : ℕ :=
  ShrinkVertexStep.shrinkLeafRegCount (fiberCount j) (8 * (3 * roleCount j))
    (6 * (3 * roleCount j)) j out

theorem shrinkLeafRegCount_mono {oc oc' pc pc' mc mc' j out : ℕ}
    (ho : oc ≤ oc') (hp : pc ≤ pc') (hm : mc ≤ mc') :
    ShrinkVertexStep.shrinkLeafRegCount oc pc mc j out ≤
      ShrinkVertexStep.shrinkLeafRegCount oc' pc' mc' j out := by
  unfold ShrinkVertexStep.shrinkLeafRegCount ShrinkVertexStep.shrinkFiberRegCount
    ShrinkVertexStep.shrinkPrivRegCount ShrinkVertexStep.shrinkMapDirRegCount
    ShrinkVertexStep.shrinkMapPadRegCount
  gcongr

/-- Uniform per-leaf register count bound across a shrinking schedule `js`. -/
def shrinksMaxRegCount (port : ℕ) : List ℕ → ℕ
  | [] => 1
  | j :: js => max (shrinkStepRegBound j (2 ^ js.headD port)) (shrinksMaxRegCount port js)

/-- Uniform per-leaf register count bound across all leaf kinds of a `SelectedBlocks` tree. -/
def blocksMaxRegCount {K D : Type} [Fintype D] (T : BlockTables K D) : ℕ :=
  max (max (shrinksMaxRegCount T.port T.degrees)
    (RefreshNumbering.refreshLeafRegCount T.port T.degree + 1))
    (T.degree + T.degree + 1)

/-- Uniform structural list-length bound across a shrinking schedule `js`. -/
def shrinksMaxL (port : ℕ) : List ℕ → ℕ
  | [] => 2 ^ port + 2 ^ port
  | j :: js =>
    let out := 2 ^ js.headD port
    max (max (fiberCount j + (2 ^ j + 2 ^ j))
      (max (8 * (3 * roleCount j) + 1)
        (max (out + out)
          (max (3 * quarter (2 ^ j))
            (max (shrinkRecordBound (2 ^ j) out)
              (max (6 * (3 * roleCount j))
                (max (maxKeptCount j out) 8)))))))
      (shrinksMaxL port js)

/-- Uniform structural constant bound across a shrinking schedule `js`. -/
def shrinksMaxConst (port : ℕ) : List ℕ → ℕ
  | [] => 0
  | j :: js =>
    let out := 2 ^ js.headD port
    max (max (3 * quarter (2 ^ j))
      (max (maxKeptCount j out) (max (shrinkRecordBound (2 ^ j) out) 8)))
      (shrinksMaxConst port js)

/-- Uniform bound on `fiberCount j * (2 ^ j + 2 ^ j) + 8 * (3 * roleCount j) + out + out + 2`
across a shrinking schedule `js`. -/
def shrinksMaxValFactor (port : ℕ) : List ℕ → ℕ
  | [] => 2 ^ port + 2 ^ port + 2
  | j :: js =>
    let out := 2 ^ js.headD port
    max (fiberCount j * (2 ^ j + 2 ^ j) + 8 * (3 * roleCount j) + out + out + 2)
      (shrinksMaxValFactor port js)

/-- Uniform register-value ceiling needed by every shrink leaf at depth `k`. -/
def shrinkLeafCeiling {K D : Type} [Field K] [Fintype D] [DecidableEq D]
    (T : BlockTables K D) (k W Wd : ℕ) : ℕ :=
  let Wmax := T.fieldGrowth ^ k * (W + 1)
  let WordMax := 2 ^ (stageBits T Wd + k * growthBits T)
  shrinksMaxValFactor T.port T.degrees *
    ((maxStageDeg T.port T.degrees * Wmax + Wmax + 1) *
      ((T.grid.resolution + 1) * (T.grid.power + 1)) + WordMax)

/-- Uniform register-value ceiling needed by every refresh and terminal-identity leaf at depth
`k`. -/
def refreshLeafCeiling {K D : Type} [Field K] [Fintype D] [DecidableEq D]
    (T : BlockTables K D) (k W Wd : ℕ) : ℕ :=
  let Wmax := T.fieldGrowth ^ k * (W + 1)
  let WordMax := 2 ^ (stageBits T Wd + k * growthBits T)
  (2 * T.degree + 2 * 2 ^ T.port + 2) *
    ((2 ^ T.port + 1) * Wmax + (Wmax + 1) * (T.power + 1) + WordMax + T.resolution + 1)

/-- Uniform register-value ceiling for `orbitCompactHead` (quantities, all leaves, and departure
widths). -/
def compileCeiling {K D : Type} [Field K] [Fintype D] [DecidableEq D]
    (T : BlockTables K D) (k W Wd : ℕ) : ℕ :=
  max (qtyCeiling T k W Wd) (max (refreshLeafCeiling T k W Wd) (shrinkLeafCeiling T k W Wd))

/-! ### Part 3: Recursive shrinking-tree leaf compiler `compileShrinksLeafAt` -/

/-- Compile the leaf at path `p` of a `SelectedShrinks` local-data tree using precomputed stage
width registers `wMap` and guess-row registers `rMap`. -/
noncomputable def compileShrinksLeafAt {K D : Type} [Field K] [ScalarIndex K] [Fintype D]
    (T : BlockTables K D) [IndexedGrid T.grid] {port suffix : ℕ} :
    {js : List ℕ} → {n : ℕ} →
    {A : Level n (2 ^ js.headD port) (laneBits port suffix js)} →
    {C : Level (beforeRefresh js n) (2 ^ port) (port + suffix)} →
    {hist : ShrinkVertexHistory port suffix js A C} →
    {N : A.Network K} → {M : C.Network K} →
    {words : PayloadTape (guessRows port suffix js n)} →
    (sel : SelectedShrinks T.grid port suffix hist N M words) →
    (old : RecordFamily (NumberedPosition n (laneBits port suffix js))) →
    (ord : AddrOrder old) →
    (v : NumberedPosition (beforeRefresh js n) (port + suffix)) →
    (wMap : ℕ → ℕ → ℕ) →
    (rMap : Fin (guessRows port suffix js n) → Fin 8 → ℕ) →
    List ℕ → List CompactReg → CompactOp × List CompactReg
  | [], _, A, _, .nil _, _, _, _, .nil .., _, ord, v, wMap, _, _, prog =>
    compileIdentityLeaf (ord.count v)
      (fun i => wMap 0 (ShrinkVertexStep.arcNumber _ _ _ (A.halfArc v (finSumFinEquiv.symm i))))
      prog
  | _ :: _, _, _, _, .cons step _, _, _, _, .cons _ _ _ _ _ later, old, ord, v, wMap, rMap,
      p, prog =>
    match p with
    | [] => (.identity 0 0, prog)
    | 0 :: q =>
      compileShrinksLeafAt T later (step.terminalRecords old)
        (step.addrOrder ((laneOrders canonicalOrders).shrink step) ord) v
        (fun s a => wMap (s + 1) a)
        (fun row c => rMap (Fin.natAdd _ row) c) q prog
    | (i + 1) :: _ =>
      let ub := later.bundle (laneOrders canonicalOrders) (step.terminalRecords old)
        (step.addrOrder ((laneOrders canonicalOrders).shrink step) ord) v
        (later.indexBank _ v)
      if h : i < ub.data.recipe.oldOut.length then
        let u := (ub.owners.symm ⟨i, h⟩).val
        step.compileShrinkLeaf T.grid.resolution T.grid.power u
          ((laneOrders canonicalOrders).shrink step u)
          (fun a => wMap 0 (ShrinkVertexStep.arcNumber _ _ _ a))
          (fun mo sup => rMap (Fin.castAdd _ (step.motifAt.symm mo))
            (NativeAdmission.supplyOrder.symm sup))
          prog
      else
        (.identity 0 0, prog)
termination_by structural sel => sel

theorem compileShrinksLeafAt_nil {K D : Type} [Field K] [ScalarIndex K] [Fintype D]
    (T : BlockTables K D) [IndexedGrid T.grid] {port suffix n : ℕ}
    {A : Level n (2 ^ port) (port + suffix)} {N : A.Network K}
    {words : PayloadTape (guessRows port suffix [] n)}
    (old : RecordFamily (NumberedPosition n (port + suffix))) (ord : AddrOrder old)
    (v : NumberedPosition n (port + suffix)) (wMap : ℕ → ℕ → ℕ)
    (rMap : Fin (guessRows port suffix [] n) → Fin 8 → ℕ) (p : List ℕ) (prog : List CompactReg) :
    compileShrinksLeafAt T (SelectedShrinks.nil (S := T.grid) (port := port) (suffix := suffix)
        N words) old ord v wMap rMap p prog =
      compileIdentityLeaf (ord.count v)
        (fun i => wMap 0 (ShrinkVertexStep.arcNumber _ _ _ (A.halfArc v (finSumFinEquiv.symm i))))
        prog :=
  rfl

section ShrinkStep

variable {K D : Type} [Field K] [ScalarIndex K] [Fintype D]
  (T : BlockTables K D) [IndexedGrid T.grid] {port suffix n j : ℕ} {js : List ℕ}
  {A : Level n (2 ^ j) (shrinkBits j (laneBits port suffix js))}
  {B : Level (n * 2 ^ tagBits (2 ^ j)) (2 ^ js.headD port) (laneBits port suffix js)}
  {C : Level (beforeRefresh js (n * 2 ^ tagBits (2 ^ j))) (2 ^ port) (port + suffix)}
  {step : ShrinkVertexStep A B} {rest : ShrinkVertexHistory port suffix js B C}
  {N : A.Network K} {M : C.Network K}
  {words : PayloadTape (guessRows port suffix (j :: js) n)}
  {term : step.geometry.PackedTerm (step.inputNetwork N) step.layout (2 ^ js.headD port)
    (cyclicTag (tagNumbers (tagBits (2 ^ j))))}
  {order : term.order = ShrinkVertexStep.relativeBundleOrder step.geometry}
  {layout : step.layout = cheaperLayout term.width}
  {grid : T.grid.SelectedGridTerm (step.inputNetwork N) term}
  {stored : ∀ (i : Fin (ShrinkVertexStep.bundleCount n j (laneBits port suffix js) *
      (3 * quarter (2 ^ j)))) e,
    ((grid.choice (step.motifAt i)).val e).val =
      words (Fin.castAdd (guessRows port suffix js _) i) (NativeAdmission.supplyOrder.symm e)}
  (later : SelectedShrinks T.grid port suffix rest (step.outputNumbering.network term.network) M
    (words ∘ Fin.natAdd _))
  (old : RecordFamily (NumberedPosition n (laneBits port suffix (j :: js))))
  (ord : AddrOrder old) (v : NumberedPosition (beforeRefresh (j :: js) n) (port + suffix))
  (wMap : ℕ → ℕ → ℕ) (rMap : Fin (guessRows port suffix (j :: js) n) → Fin 8 → ℕ)

theorem compileShrinksLeafAt_cons_nil
    (prog : List CompactReg) :
    compileShrinksLeafAt T (SelectedShrinks.cons term order layout grid stored later) old ord v
      wMap rMap [] prog = (.identity 0 0, prog) :=
  rfl

theorem compileShrinksLeafAt_cons_zero
    (q : List ℕ) (prog : List CompactReg) :
    compileShrinksLeafAt T (SelectedShrinks.cons term order layout grid stored later) old ord v
      wMap rMap (0 :: q) prog =
      compileShrinksLeafAt T later (step.terminalRecords old)
        (step.addrOrder ((laneOrders canonicalOrders).shrink step) ord) v
        (fun s a => wMap (s + 1) a) (fun row c => rMap (Fin.natAdd _ row) c) q prog :=
  rfl

theorem compileShrinksLeafAt_cons_succ
    (i : ℕ) (q : List ℕ) (prog : List CompactReg) :
    compileShrinksLeafAt T (SelectedShrinks.cons term order layout grid stored later) old ord v
      wMap rMap ((i + 1) :: q) prog =
      if h : i < (later.bundle (laneOrders canonicalOrders) (step.terminalRecords old)
          (step.addrOrder ((laneOrders canonicalOrders).shrink step) ord) v
          (later.indexBank _ v)).data.recipe.oldOut.length then
        let u := ((later.bundle (laneOrders canonicalOrders) (step.terminalRecords old)
          (step.addrOrder ((laneOrders canonicalOrders).shrink step) ord) v
          (later.indexBank _ v)).owners.symm ⟨i, h⟩).val
        step.compileShrinkLeaf T.grid.resolution T.grid.power u
          ((laneOrders canonicalOrders).shrink step u)
          (fun a => wMap 0 (ShrinkVertexStep.arcNumber _ _ _ a))
          (fun mo sup => rMap (Fin.castAdd _ (step.motifAt.symm mo))
            (NativeAdmission.supplyOrder.symm sup))
          prog
      else
        (.identity 0 0, prog) :=
  rfl

theorem compileShrinksLeafAt_cons_succ_of_lt
    {i : ℕ}
    (hi : i < (later.bundle (laneOrders canonicalOrders) (step.terminalRecords old)
        (step.addrOrder ((laneOrders canonicalOrders).shrink step) ord) v
        (later.indexBank _ v)).data.recipe.oldOut.length)
    {u : NumberedPosition (n * 2 ^ tagBits (2 ^ j)) (laneBits port suffix js)}
    (hu : ((later.bundle (laneOrders canonicalOrders) (step.terminalRecords old)
        (step.addrOrder ((laneOrders canonicalOrders).shrink step) ord) v
        (later.indexBank _ v)).owners.symm ⟨i, hi⟩).val = u)
    (q : List ℕ) (prog : List CompactReg) :
    compileShrinksLeafAt T (SelectedShrinks.cons term order layout grid stored later) old ord v
      wMap rMap ((i + 1) :: q) prog =
      step.compileShrinkLeaf T.grid.resolution T.grid.power u
        ((laneOrders canonicalOrders).shrink step u)
        (fun a => wMap 0 (ShrinkVertexStep.arcNumber _ _ _ a))
        (fun mo sup => rMap (Fin.castAdd _ (step.motifAt.symm mo))
          (NativeAdmission.supplyOrder.symm sup))
        prog := by
  rw [compileShrinksLeafAt_cons_succ, dite_eq_left hi, hu]

end ShrinkStep

theorem compileShrinksLeafAt_prefix {K D : Type} [Field K] [ScalarIndex K] [Fintype D]
    (T : BlockTables K D) [IndexedGrid T.grid] {port suffix : ℕ}
    {js : List ℕ} {n : ℕ}
    {A : Level n (2 ^ js.headD port) (laneBits port suffix js)}
    {C : Level (beforeRefresh js n) (2 ^ port) (port + suffix)}
    {hist : ShrinkVertexHistory port suffix js A C}
    {N : A.Network K} {M : C.Network K}
    {words : PayloadTape (guessRows port suffix js n)}
    (sel : SelectedShrinks T.grid port suffix hist N M words)
    (old : RecordFamily (NumberedPosition n (laneBits port suffix js)))
    (ord : AddrOrder old)
    (v : NumberedPosition (beforeRefresh js n) (port + suffix))
    (wMap : ℕ → ℕ → ℕ) (rMap : Fin (guessRows port suffix js n) → Fin 8 → ℕ)
    (p : List ℕ) (prog : List CompactReg) :
    prog <+: (compileShrinksLeafAt T sel old ord v wMap rMap p prog).2 := by
  induction sel generalizing wMap p prog with
  | nil _ _ => exact compileIdentityLeaf_prefix ..
  | cons _ _ _ _ _ later ih =>
    cases p with
    | nil => rw [compileShrinksLeafAt_cons_nil]
    | cons k q =>
      cases k with
      | zero => rw [compileShrinksLeafAt_cons_zero]; exact ih ..
      | succ i =>
        rw [compileShrinksLeafAt_cons_succ]
        dsimp only
        split_ifs
        · exact ShrinkVertexStep.compileShrinkLeaf_prefix ..
        · exact List.prefix_refl prog

theorem compileShrinksLeafAt_length_le {K D : Type} [Field K] [ScalarIndex K] [Fintype D]
    (T : BlockTables K D) [IndexedGrid T.grid] {port suffix : ℕ}
    {js : List ℕ} {n : ℕ}
    {A : Level n (2 ^ js.headD port) (laneBits port suffix js)}
    {C : Level (beforeRefresh js n) (2 ^ port) (port + suffix)}
    {hist : ShrinkVertexHistory port suffix js A C}
    {N : A.Network K} {M : C.Network K}
    {words : PayloadTape (guessRows port suffix js n)}
    (sel : SelectedShrinks T.grid port suffix hist N M words)
    (old : RecordFamily (NumberedPosition n (laneBits port suffix js)))
    (ord : AddrOrder old)
    (v : NumberedPosition (beforeRefresh js n) (port + suffix))
    (wMap : ℕ → ℕ → ℕ) (rMap : Fin (guessRows port suffix js n) → Fin 8 → ℕ)
    (p : List ℕ) (prog : List CompactReg) :
    (compileShrinksLeafAt T sel old ord v wMap rMap p prog).2.length ≤
      prog.length + shrinksMaxRegCount port js := by
  induction sel generalizing wMap p prog with
  | nil _ _ => exact (compileIdentityLeaf_length ..).le
  | @cons n j js A B C step rest _ _ _ _ _ _ _ _ later ih =>
    cases p with
    | nil => rw [compileShrinksLeafAt_cons_nil]; exact Nat.le_add_right ..
    | cons k q =>
      cases k with
      | zero =>
        rw [compileShrinksLeafAt_cons_zero]
        exact (ih ..).trans (Nat.add_le_add_left (le_max_right ..) _)
      | succ i =>
        rw [compileShrinksLeafAt_cons_succ]
        dsimp only
        split_ifs with h
        · rw [ShrinkVertexStep.compileShrinkLeaf_length]
          set u := ((later.bundle (laneOrders canonicalOrders) (step.terminalRecords old)
            (step.addrOrder ((laneOrders canonicalOrders).shrink step) ord) v
            (later.indexBank _ v)).owners.symm ⟨i, h⟩).val
          have hb := step.shrinkOrders_bounds u ((laneOrders canonicalOrders).shrink step u)
          have hm := shrinkLeafRegCount_mono (j := j) (out := 2 ^ js.headD port)
            hb.1.le hb.2.1 hb.2.2.1
          exact (Nat.add_le_add_left hm _).trans (Nat.add_le_add_left (le_max_left ..) _)
        · exact Nat.le_add_right ..

private theorem count_eq_card {V : Type} {R : RecordFamily V} (ord : AddrOrder R) (v : V) :
    ord.count v = R.card v := by
  rw [← Nat.card_fin (ord.count v), ← Nat.card_congr (ord.order v)]
  rfl

theorem compileShrinksLeafAt_bounded {K D : Type} [Field K] [ScalarIndex K] [Fintype D]
    (T : BlockTables K D) [IndexedGrid T.grid] {port suffix : ℕ}
    {js : List ℕ} {n : ℕ}
    {A : Level n (2 ^ js.headD port) (laneBits port suffix js)}
    {C : Level (beforeRefresh js n) (2 ^ port) (port + suffix)}
    {hist : ShrinkVertexHistory port suffix js A C}
    {N : A.Network K} {M : C.Network K}
    {words : PayloadTape (guessRows port suffix js n)}
    (sel : SelectedShrinks T.grid port suffix hist N M words)
    (old : RecordFamily (NumberedPosition n (laneBits port suffix js)))
    (ord : AddrOrder old)
    (v : NumberedPosition (beforeRefresh js n) (port + suffix))
    (wMap : ℕ → ℕ → ℕ) (rMap : Fin (guessRows port suffix js n) → Fin 8 → ℕ)
    (p : List ℕ) (prog : List CompactReg) {a M_bd L_bd B_bits : ℕ}
    (ha : 0 < a) (hold : ∀ u, old.card u ≤ a)
    (hrec : prefixRecordFactor port js * a ≤ M_bd)
    (hp : ∀ g ∈ prog, g.Bounded M_bd L_bd B_bits)
    (hw : ∀ s arc, wMap s arc ≤ M_bd)
    (hr : ∀ row c, rMap row c ≤ M_bd)
    (hL : shrinksMaxL port js ≤ L_bd)
    (hMprog : prog.length + shrinksMaxRegCount port js ≤ M_bd)
    (hMconst : max (shrinksMaxConst port js) (max (T.grid.power * T.grid.resolution) T.grid.power) ≤
      M_bd) :
    (∀ g ∈ (compileShrinksLeafAt T sel old ord v wMap rMap p prog).2,
      g.Bounded M_bd L_bd B_bits) ∧
    (compileShrinksLeafAt T sel old ord v wMap rMap p prog).1.Bounded M_bd L_bd := by
  induction sel generalizing wMap a p prog with
  | nil _ _ =>
    have hcnt : ord.count v ≤ M_bd :=
      (count_eq_card ord v).trans_le ((hold v).trans (by simpa [prefixRecordFactor] using hrec))
    exact compileIdentityLeaf_bounded (ord.count v) _ prog hp (fun _ => hw _ _) hcnt hL
      ((Nat.le_add_right _ _).trans hMprog)
  | @cons n j js A B C step rest _ _ _ _ _ _ _ _ later ih =>
    cases p with
    | nil => rw [compileShrinksLeafAt_cons_nil]; exact ⟨hp, Nat.zero_le _, Nat.zero_le _⟩
    | cons k q =>
      cases k with
      | zero =>
        rw [compileShrinksLeafAt_cons_zero]
        have hstepF_pos : 0 < stepRecordFactor (2 ^ j) (2 ^ js.headD port) := by
          unfold stepRecordFactor; omega
        have hstep_card : ∀ u, (step.terminalRecords old).card u ≤
            stepRecordFactor (2 ^ j) (2 ^ js.headD port) * a := fun u => by
          rw [ShrinkVertexStep.card_terminalRecords step old u]
          exact step.recordCost_le old.card ha hold u
        have hpos : 0 < stepRecordFactor (2 ^ j) (2 ^ js.headD port) * a :=
          Nat.mul_pos hstepF_pos ha
        have hrec' : prefixRecordFactor port js *
            (stepRecordFactor (2 ^ j) (2 ^ js.headD port) * a) ≤ M_bd := by
          simpa [prefixRecordFactor, Nat.mul_assoc] using hrec
        exact ih (step.terminalRecords old)
          (step.addrOrder ((laneOrders canonicalOrders).shrink step) ord) v
          (fun s arc => wMap (s + 1) arc) (fun row c => rMap (Fin.natAdd _ row) c) q prog
          hpos hstep_card hrec' hp (fun s arc => hw (s + 1) arc) (fun row c => hr _ c)
          ((le_max_right ..).trans hL)
          ((Nat.add_le_add_left (le_max_right ..) _).trans hMprog)
          (max_le ((le_max_right ..).trans ((le_max_left ..).trans hMconst))
            ((le_max_right ..).trans hMconst))
      | succ i =>
        rw [compileShrinksLeafAt_cons_succ]
        dsimp only
        split_ifs with h
        · set u := ((later.bundle (laneOrders canonicalOrders) (step.terminalRecords old)
            (step.addrOrder ((laneOrders canonicalOrders).shrink step) ord) v
            (later.indexBank _ v)).owners.symm ⟨i, h⟩).val
          obtain ⟨owners, priv, maps, inc, count⟩ :=
            step.shrinkOrders_bounds u ((laneOrders canonicalOrders).shrink step u)
          have lengths := le_of_max_le_left hL
          obtain ⟨constants, grid⟩ := max_le_iff.mp hMconst
          have sizes := le_of_max_le_left constants
          simp only [max_le_iff] at lengths sizes
          obtain ⟨fibers, privateRows, outputs, quarters, records, mapRows, kept, eight⟩ := lengths
          obtain ⟨qSize, keptSize, recordSize, eightSize⟩ := sizes
          have hreg := shrinkLeafRegCount_mono (j := j) (out := 2 ^ js.headD port)
            owners.le priv maps
          exact step.compileShrinkLeaf_bounded T.grid.resolution T.grid.power _ _ _ _ prog hp
            (fun _ => hw _ _) (fun _ _ => hr _ _)
            (by rw [owners]; exact fibers) ((Nat.succ_le_succ priv).trans privateRows)
            outputs quarters (count.trans records) (maps.trans mapRows)
            (fun p' => (inc p').trans eight) kept eight
            ((Nat.add_le_add_left (hreg.trans (le_max_left ..)) _).trans hMprog)
            qSize keptSize (le_of_max_le_left grid) (le_of_max_le_right grid)
            (count.trans recordSize) (fun p' => (inc p').trans eightSize)
            ((by decide : 6 ≤ 8).trans eightSize)
        · exact ⟨hp, Nat.zero_le _, Nat.zero_le _⟩

private theorem leafAt_shrink_leafBundle_nil {K : Type} [Field K] [ScalarIndex K]
    {n j out r : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
    {B : Level (n * 2 ^ tagBits (2 ^ j)) out r}
    (step : ShrinkVertexStep A B) (N : A.Network K)
    {term : step.geometry.PackedTerm (step.inputNetwork N) step.layout out
      (cyclicTag (tagNumbers (tagBits (2 ^ j))))}
    (S : ShrinkGrid K) (grid : S.SelectedGridTerm (step.inputNetwork N) term)
    (u : NumberedPosition (n * 2 ^ tagBits (2 ^ j)) r) (O : step.ShrinkOrders u)
    (bank : (step.preparedTerm N term S grid).ScalarBank u (ScalarIndex.scalar (K := K))) :
    (step.leafBundle N term S grid u O bank).data.leafAt [] =
      some (LocalData.shrink (step.shrinkData N term S grid u O bank)) :=
  rfl

private theorem leafAt_shrink_leafBundle_cons {K : Type} [Field K] [ScalarIndex K]
    {n j out r : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
    {B : Level (n * 2 ^ tagBits (2 ^ j)) out r}
    (step : ShrinkVertexStep A B) (N : A.Network K)
    {term : step.geometry.PackedTerm (step.inputNetwork N) step.layout out
      (cyclicTag (tagNumbers (tagBits (2 ^ j))))}
    (S : ShrinkGrid K) (grid : S.SelectedGridTerm (step.inputNetwork N) term)
    (u : NumberedPosition (n * 2 ^ tagBits (2 ^ j)) r) (O : step.ShrinkOrders u)
    (bank : (step.preparedTerm N term S grid).ScalarBank u (ScalarIndex.scalar (K := K)))
    (k : ℕ) (q : List ℕ) :
    (step.leafBundle N term S grid u O bank).data.leafAt (k :: q) = none :=
  rfl

/-- Extend the register program while identifying the stored value with its decoded quantity. -/
private theorem readKey_of_prefix {p q : List CompactReg} {bound k v x W : ℕ}
    {halo : List Bool} (hq : p <+: q)
    (h : k < p.length ∧ (runCompactRegs bound halo p).getD k 0 = v ∧ v ≤ W) (hx : v = x) :
    k < q.length ∧ (runCompactRegs bound halo q).getD k 0 = x ∧ x ≤ W :=
  hx ▸ bounded_register_of_prefix hq h

private theorem compileShrinkLowerLeaf_sound {K D : Type} [Field K] [ScalarIndex K] [Fintype D]
    (T : BlockTables K D) {port suffix n j : ℕ} {js : List ℕ}
    {A : Level n (2 ^ j) (shrinkBits j (laneBits port suffix js))}
    {B : Level (n * 2 ^ tagBits (2 ^ j)) (2 ^ js.headD port) (laneBits port suffix js)}
    (step : ShrinkVertexStep A B) (N' : A.Network K)
    {words' : PayloadTape (guessRows port suffix (j :: js) n)}
    {term' : step.geometry.PackedTerm (step.inputNetwork N') step.layout (2 ^ js.headD port)
      (cyclicTag (tagNumbers (tagBits (2 ^ j))))}
    (order' : term'.order = ShrinkVertexStep.relativeBundleOrder step.geometry)
    (grid' : T.grid.SelectedGridTerm (step.inputNetwork N') term')
    (stored' : ∀ (i : Fin (ShrinkVertexStep.bundleCount n j (laneBits port suffix js) *
        (3 * quarter (2 ^ j)))) e,
      ((grid'.choice (step.motifAt i)).val e).val =
        words' (Fin.castAdd (guessRows port suffix js _) i) (NativeAdmission.supplyOrder.symm e))
    (u' : NumberedPosition (n * 2 ^ tagBits (2 ^ j)) (laneBits port suffix js))
    (bank : (step.preparedTerm N' term' T.grid grid').ScalarBank u'
      (ScalarIndex.scalar (K := K)))
    (wMap : ℕ → ℕ → ℕ) (rMap : Fin (guessRows port suffix (j :: js) n) → Fin 8 → ℕ)
    {bound Wmax WordMax : ℕ} {halo : List Bool} {prog q prog' : List CompactReg}
    {ℓ : LocalData}
    (hℓ : ℓ = LocalData.shrink (step.shrinkData N' term' T.grid grid' u'
      ((laneOrders canonicalOrders).shrink step u') bank))
    (hq : prog <+: q)
    (hpref_u : (step.compileShrinkLeaf T.grid.resolution T.grid.power u'
      ((laneOrders canonicalOrders).shrink step u')
      (fun a => wMap 0 (ShrinkVertexStep.arcNumber _ _ _ a))
      (fun mo sup => rMap (Fin.castAdd _ (step.motifAt.symm mo))
        (NativeAdmission.supplyOrder.symm sup)) q).2 <+: prog')
    (hw : ∀ a : Arc n (2 ^ j) (shrinkBits j (laneBits port suffix js)),
      step.HaloDart (ShrinkVertexStep.relativeBundleOrder step.geometry) u'
        ((inputNumbering A step.geometry
          (readShrinkLane j (laneBits port suffix js)) step.inputRoute).edges a) →
      wMap 0 (ShrinkVertexStep.arcNumber _ _ _ a) < prog.length ∧
      (runCompactRegs bound halo prog).getD (wMap 0 (ShrinkVertexStep.arcNumber _ _ _ a)) 0 =
        N'.width a ∧
      N'.width a ≤ Wmax)
    (hr : ∀ mo s,
      step.geometry.roleSite step.layout mo s = step.outputNumbering.nodes.symm u' →
      ∀ sup : SixPartyLayout.Supply,
      let row := Fin.castAdd (guessRows port suffix js _) (step.motifAt.symm mo)
      let c := NativeAdmission.supplyOrder.symm sup
      rMap row c < prog.length ∧
      (runCompactRegs bound halo prog).getD (rMap row c) 0 = words' row c ∧
      words' row c ≤ WordMax)
    (hbd : shrinksMaxValFactor port (j :: js) *
      ((maxStageDeg port (j :: js) * Wmax + Wmax + 1) *
        ((T.grid.resolution + 1) * (T.grid.power + 1)) + WordMax) ≤ bound) :
    ((step.compileShrinkLeaf T.grid.resolution T.grid.power u'
        ((laneOrders canonicalOrders).shrink step u')
        (fun a => wMap 0 (ShrinkVertexStep.arcNumber _ _ _ a))
        (fun mo sup => rMap (Fin.castAdd _ (step.motifAt.symm mo))
          (NativeAdmission.supplyOrder.symm sup)) q).1.materialize
        (compactCatalog T) bound (runCompactRegs bound halo prog')).Yields
      (runCompactRegs bound halo prog') ℓ.recipe := by
  subst hℓ
  have hbd_step :
      let O := (laneOrders canonicalOrders).shrink step u'
      (O.ownerCount * (2 ^ j + 2 ^ j) + O.privCount +
          2 ^ js.headD port + 2 ^ js.headD port + 2) *
        ((quarter (2 ^ j) * Wmax + Wmax + 1) *
          ((T.grid.resolution + 1) * (T.grid.power + 1)) + WordMax) ≤ bound := by
    have hb := step.shrinkOrders_bounds u' ((laneOrders canonicalOrders).shrink step u')
    have hfac : ((laneOrders canonicalOrders).shrink step u').ownerCount * (2 ^ j + 2 ^ j) +
        ((laneOrders canonicalOrders).shrink step u').privCount +
          2 ^ js.headD port + 2 ^ js.headD port + 2 ≤
        shrinksMaxValFactor port (j :: js) := by
      rw [hb.1]
      unfold shrinksMaxValFactor
      have hpriv := hb.2.1
      exact (by omega : fiberCount j * (2 ^ j + 2 ^ j) +
          ((laneOrders canonicalOrders).shrink step u').privCount +
          2 ^ js.headD port + 2 ^ js.headD port + 2 ≤
        fiberCount j * (2 ^ j + 2 ^ j) + 8 * (3 * roleCount j) +
          2 ^ js.headD port + 2 ^ js.headD port + 2).trans (le_max_left ..)
    have hqle : quarter (2 ^ j) ≤ maxStageDeg port (j :: js) :=
      quarter_head_le_maxStageDeg port j js
    have h1 := Nat.mul_le_mul hfac
      (Nat.add_le_add_right
        (Nat.mul_le_mul_right ((T.grid.resolution + 1) * (T.grid.power + 1))
          (by have := Nat.mul_le_mul_right Wmax hqle; omega :
            quarter (2 ^ j) * Wmax + Wmax + 1 ≤ maxStageDeg port (j :: js) * Wmax + Wmax + 1))
        WordMax)
    exact h1.trans hbd
  refine step.compileShrinkLeaf_sound (fun k => (ScalarIndex.number k).val)
    ScalarIndex.label_scalar T N' term' order' grid' u' bank
    (fun a => wMap 0 (ShrinkVertexStep.arcNumber _ _ _ a))
    (fun mo sup => rMap (Fin.castAdd _ (step.motifAt.symm mo))
      (NativeAdmission.supplyOrder.symm sup))
    hpref_u (fun a ha => ?_) (fun mo s hs sup => ?_) hbd_step
  · exact bounded_register_of_prefix hq (hw a ha)
  · have hst := stored' (step.motifAt.symm mo) sup
    rw [Equiv.apply_symm_apply] at hst
    exact readKey_of_prefix hq (hr mo s hs sup) hst.symm

private theorem compileShrinksLeafAt_cons_succ_sound {K D : Type} [Field K] [ScalarIndex K]
    [Fintype D]
    (T : BlockTables K D) [IndexedGrid T.grid] {port suffix n j : ℕ} {js : List ℕ}
    {A : Level n (2 ^ j) (shrinkBits j (laneBits port suffix js))}
    {B : Level (n * 2 ^ tagBits (2 ^ j)) (2 ^ js.headD port) (laneBits port suffix js)}
    {C : Level (beforeRefresh js (n * 2 ^ tagBits (2 ^ j))) (2 ^ port) (port + suffix)}
    {step : ShrinkVertexStep A B} {rest : ShrinkVertexHistory port suffix js B C}
    {N N' : A.Network K} {M M' : C.Network K}
    {words words' : PayloadTape (guessRows port suffix (j :: js) n)}
    {term : step.geometry.PackedTerm (step.inputNetwork N) step.layout (2 ^ js.headD port)
      (cyclicTag (tagNumbers (tagBits (2 ^ j))))}
    {order : term.order = ShrinkVertexStep.relativeBundleOrder step.geometry}
    {layout : step.layout = cheaperLayout term.width}
    {grid : T.grid.SelectedGridTerm (step.inputNetwork N) term}
    {stored : ∀ (i : Fin (ShrinkVertexStep.bundleCount n j (laneBits port suffix js) *
        (3 * quarter (2 ^ j)))) e,
      ((grid.choice (step.motifAt i)).val e).val =
        words (Fin.castAdd (guessRows port suffix js _) i) (NativeAdmission.supplyOrder.symm e)}
    (later : SelectedShrinks T.grid port suffix rest (step.outputNumbering.network term.network) M
      (words ∘ Fin.natAdd _))
    {term' : step.geometry.PackedTerm (step.inputNetwork N') step.layout (2 ^ js.headD port)
      (cyclicTag (tagNumbers (tagBits (2 ^ j))))}
    (order' : term'.order = ShrinkVertexStep.relativeBundleOrder step.geometry)
    {layout' : step.layout = cheaperLayout term'.width}
    (grid' : T.grid.SelectedGridTerm (step.inputNetwork N') term')
    (stored' : ∀ (i : Fin (ShrinkVertexStep.bundleCount n j (laneBits port suffix js) *
        (3 * quarter (2 ^ j)))) e,
      ((grid'.choice (step.motifAt i)).val e).val =
        words' (Fin.castAdd (guessRows port suffix js _) i) (NativeAdmission.supplyOrder.symm e))
    (later' : SelectedShrinks T.grid port suffix rest
      (step.outputNumbering.network term'.network) M' (words' ∘ Fin.natAdd _))
    (old : RecordFamily (NumberedPosition n (laneBits port suffix (j :: js))))
    (ord : AddrOrder old) (v : NumberedPosition (beforeRefresh (j :: js) n) (port + suffix))
    (wMap : ℕ → ℕ → ℕ) (rMap : Fin (guessRows port suffix (j :: js) n) → Fin 8 → ℕ)
    {bound Wmax WordMax : ℕ} {halo : List Bool} {prog q prog' : List CompactReg}
    (i : ℕ) (p' : List ℕ) {ℓ : LocalData}
    (hleaf : ((SelectedShrinks.cons term' order' layout' grid' stored' later').bundle
      (laneOrders canonicalOrders) old ord v ((SelectedShrinks.cons term' order' layout' grid'
        stored' later').indexBank old v)).data.leafAt ((i + 1) :: p') = some ℓ)
    (hq : prog <+: q)
    (hpref : (compileShrinksLeafAt T (SelectedShrinks.cons term order layout grid stored later)
      old ord v wMap rMap ((i + 1) :: p') q).2 <+: prog')
    (hw : ∀ s a,
      Sum.inl (s, a) ∈ (SelectedShrinks.cons term' order' layout' grid' stored' later').keysAt
        (laneOrders canonicalOrders) old ord v ((i + 1) :: p') →
      wMap s a < prog.length ∧
      (runCompactRegs bound halo prog).getD (wMap s a) 0 =
        (SelectedShrinks.cons term' order' layout' grid' stored' later').widthAt s a ∧
      (SelectedShrinks.cons term' order' layout' grid' stored' later').widthAt s a ≤ Wmax)
    (hr : ∀ row c,
      Sum.inr (row, c) ∈ (SelectedShrinks.cons term' order' layout' grid' stored' later').keysAt
        (laneOrders canonicalOrders) old ord v ((i + 1) :: p') →
      rMap row c < prog.length ∧
      (runCompactRegs bound halo prog).getD (rMap row c) 0 = words' row c ∧
      words' row c ≤ WordMax)
    (hbd : shrinksMaxValFactor port (j :: js) *
      ((maxStageDeg port (j :: js) * Wmax + Wmax + 1) *
        ((T.grid.resolution + 1) * (T.grid.power + 1)) + WordMax) ≤ bound) :
    ((compileShrinksLeafAt T (SelectedShrinks.cons term order layout grid stored later)
        old ord v wMap rMap ((i + 1) :: p') q).1.materialize
        (compactCatalog T) bound (runCompactRegs bound halo prog')).Yields
      (runCompactRegs bound halo prog') ℓ.recipe := by
  let earlier := step.addrOrder ((laneOrders canonicalOrders).shrink step) ord
  let bk' := (SelectedShrinks.cons term' order' layout' grid' stored' later').indexBank old v
  let ub := later.bundle (laneOrders canonicalOrders) (step.terminalRecords old) earlier v
    (later.indexBank _ v)
  let ub' := later'.bundle (laneOrders canonicalOrders) (step.terminalRecords old) earlier v
    bk'.upper
  have hmatch : Bundle.Match ub ub' :=
    (SelectedShrinks.bundle_pair (laneOrders canonicalOrders) later later'
      (step.terminalRecords old) earlier v (later.indexBank _ v) bk'.upper).1
  have hmatch_f : Bundle.Match ub'
      (later'.bundle (laneOrders canonicalOrders) (step.terminalRecords old) earlier v
        (later'.indexBank _ v)) :=
    (SelectedShrinks.bundle_pair (laneOrders canonicalOrders) later' later'
      (step.terminalRecords old) earlier v bk'.upper (later'.indexBank _ v)).1
  have hlen : ub.data.recipe.oldOut.length = ub'.data.recipe.oldOut.length :=
    Bundle.Match.oldOut_length (b := ub) ub'
  have hlen_f : ub'.data.recipe.oldOut.length =
      (later'.bundle (laneOrders canonicalOrders) (step.terminalRecords old) earlier v
        (later'.indexBank _ v)).data.recipe.oldOut.length :=
    Bundle.Match.oldOut_length (b := ub') _
  let lb' := fun mid : {u // rest.place u = v} =>
    Recipe.Bundle.rekey _ _ (earlier.order mid.val)
      (step.leafBundle N' term' T.grid grid' mid.val
        ((laneOrders canonicalOrders).shrink step mid.val)
        (bk'.lower mid).unrekey)
  by_cases hi' : i < ub'.data.recipe.oldOut.length
  · have hi : i < ub.data.recipe.oldOut.length := hi'.trans_eq hlen.symm
    have hi_f : i < (later'.bundle (laneOrders canonicalOrders) (step.terminalRecords old)
        earlier v (later'.indexBank _ v)).data.recipe.oldOut.length :=
      hi'.trans_eq hlen_f
    have hleaf' : (lb' (ub'.owners.symm ⟨i, hi'⟩)).data.leafAt p' = some ℓ :=
      (Recipe.Bundle.leafAt_append_succ_of_lt bk' ub' lb' hi' p').symm.trans hleaf
    have hmid_eq : ∀ (mid : {u // rest.place u = v}),
        mid = ub'.owners.symm ⟨i, hi'⟩ → (lb' mid).data.leafAt p' = some ℓ →
        ((compileShrinksLeafAt T (SelectedShrinks.cons term order layout grid stored later)
          old ord v wMap rMap ((i + 1) :: p') q).1.materialize
          (compactCatalog T) bound (runCompactRegs bound halo prog')).Yields
        (runCompactRegs bound halo prog') ℓ.recipe := fun mid hmid hleaf_m => by
      revert hpref hw hr
      cases p' with
      | nil =>
        intro _ _ _
        have hnone : none = some ℓ :=
          (Recipe.Bundle.leafAt_rekey_nil _ _ (earlier.order mid.val) _).symm.trans hleaf_m
        cases hnone
      | cons k q' =>
        cases k with
        | succ m =>
          intro _ _ _
          have hnone : none = some ℓ :=
            (Recipe.Bundle.leafAt_rekey_succ _ _ (earlier.order mid.val) _ m q').symm.trans hleaf_m
          cases hnone
        | zero =>
          have h1 : (step.leafBundle N' term' T.grid grid' mid.val
              ((laneOrders canonicalOrders).shrink step mid.val)
              (bk'.lower mid).unrekey).data.leafAt q' = some ℓ :=
            (Recipe.Bundle.leafAt_rekey_zero _ _ (earlier.order mid.val) _ q').symm.trans hleaf_m
          cases q' with
          | cons m q'' =>
            intro _ _ _
            have hnone : none = some ℓ :=
              (leafAt_shrink_leafBundle_cons step N' T.grid grid' mid.val _ _ m q'').symm.trans h1
            cases hnone
          | nil =>
            intro hpref hw hr
            have h2 := (leafAt_shrink_leafBundle_nil step N' T.grid grid' mid.val _ _).symm.trans h1
            have hℓ : ℓ = LocalData.shrink (step.shrinkData N' term' T.grid grid' mid.val
                ((laneOrders canonicalOrders).shrink step mid.val) (bk'.lower mid).unrekey) :=
              (Option.some.inj h2).symm
            have hown_eq : (ub.owners.symm ⟨i, hi⟩).val = mid.val := by
              rw [hmid]
              exact congrArg Subtype.val (hmatch.owners_symm i hi hi')
            have hown_f : mid.val =
                ((later'.bundle (laneOrders canonicalOrders) (step.terminalRecords old)
                  earlier v (later'.indexBank _ v)).owners.symm ⟨i, hi_f⟩).val := by
              rw [hmid]
              exact congrArg Subtype.val (hmatch_f.owners_symm i hi' hi_f)
            have hcomp_eq :=
              compileShrinksLeafAt_cons_succ_of_lt T (term := term) (order := order)
                (layout := layout) (grid := grid) (stored := stored) later
                old ord v wMap rMap hi hown_eq [0] q
            have hpref_u :=
              (congrArg (fun x : CompactOp × List CompactReg => x.2 <+: prog') hcomp_eq).mp hpref
            refine (congrArg (fun op => TOp.Yields (runCompactRegs bound halo prog')
              (op.materialize (compactCatalog T) bound (runCompactRegs bound halo prog'))
              ℓ.recipe) (congrArg Prod.fst hcomp_eq)).mpr ?_
            exact compileShrinkLowerLeaf_sound T step N' order' grid' stored' mid.val
              (bk'.lower mid).unrekey wMap rMap hℓ hq hpref_u
              (fun a ha => by
                have hmem : Sum.inl (0, (ShrinkVertexStep.arcNumber _ _ _ a : ℕ)) ∈
                    (SelectedShrinks.cons term' order' layout' grid' stored' later').keysAt
                      (laneOrders canonicalOrders) old ord v ((i + 1) :: 0 :: []) := by
                  rw [SelectedShrinks.keysAt_cons_succ, dite_eq_left hi_f, ← hown_f]
                  exact List.mem_append_left _ (List.mem_map_of_mem (arcNumber_mem_arcNums ha))
                have h1 := hw 0 _ hmem
                have hwid : (SelectedShrinks.cons term' order' layout' grid' stored'
                    later').widthAt 0 (ShrinkVertexStep.arcNumber _ _ _ a) = N'.width a :=
                  widthNum_arcNumber N' a
                rw [hwid] at h1
                exact h1)
              (fun mo s hs sup => by
                have hmem : Sum.inr
                    (Fin.castAdd (guessRows port suffix js _) (step.motifAt.symm mo),
                      NativeAdmission.supplyOrder.symm sup) ∈
                    (SelectedShrinks.cons term' order' layout' grid' stored' later').keysAt
                      (laneOrders canonicalOrders) old ord v ((i + 1) :: 0 :: []) := by
                  rw [SelectedShrinks.keysAt_cons_succ, dite_eq_left hi_f, ← hown_f]
                  refine List.mem_append_right _ (List.mem_flatMap.mpr
                    ⟨step.motifAt.symm mo, ?_, List.mem_map_of_mem (List.mem_finRange _)⟩)
                  refine Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, s, ?_⟩)
                  rw [Equiv.apply_symm_apply]
                  exact hs
                exact hr _ _ hmem)
              hbd
    exact hmid_eq _ rfl hleaf'
  · have hnone : none = some ℓ :=
      (Recipe.Bundle.leafAt_append_succ_of_ge bk' ub' lb' hi' p').symm.trans hleaf
    cases hnone

/-- **Exact soundness of `compileShrinksLeafAt`** across any two selections `sel` and `sel'` of
the same `ShrinkVertexHistory`: compiling leaves using `sel` yields the exact leaf recipe of
`sel'` at every leaf path `p`. -/
theorem compileShrinksLeafAt_sound {K D : Type} [Field K] [ScalarIndex K] [Fintype D]
    (T : BlockTables K D) [IndexedGrid T.grid] {port suffix : ℕ}
    {js : List ℕ} {n : ℕ}
    {A : Level n (2 ^ js.headD port) (laneBits port suffix js)}
    {C : Level (beforeRefresh js n) (2 ^ port) (port + suffix)}
    {hist : ShrinkVertexHistory port suffix js A C}
    {N N' : A.Network K} {M M' : C.Network K}
    {words words' : PayloadTape (guessRows port suffix js n)}
    (sel : SelectedShrinks T.grid port suffix hist N M words)
    (sel' : SelectedShrinks T.grid port suffix hist N' M' words')
    (old : RecordFamily (NumberedPosition n (laneBits port suffix js)))
    (ord : AddrOrder old)
    (v : NumberedPosition (beforeRefresh js n) (port + suffix))
    (wMap : ℕ → ℕ → ℕ) (rMap : Fin (guessRows port suffix js n) → Fin 8 → ℕ)
    {bound Wmax WordMax : ℕ} {halo : List Bool} {prog q prog' : List CompactReg}
    (p : List ℕ) {ℓ : LocalData}
    (hleaf : (sel'.bundle (laneOrders canonicalOrders) old ord v
      (sel'.indexBank _ v)).data.leafAt p = some ℓ)
    (hq : prog <+: q)
    (hpref : (compileShrinksLeafAt T sel old ord v wMap rMap p q).2 <+: prog')
    (hw : ∀ s a,
      Sum.inl (s, a) ∈ sel'.keysAt (laneOrders canonicalOrders) old ord v p →
      wMap s a < prog.length ∧
      (runCompactRegs bound halo prog).getD (wMap s a) 0 = sel'.widthAt s a ∧
      sel'.widthAt s a ≤ Wmax)
    (hr : ∀ row c,
      Sum.inr (row, c) ∈ sel'.keysAt (laneOrders canonicalOrders) old ord v p →
      rMap row c < prog.length ∧
      (runCompactRegs bound halo prog).getD (rMap row c) 0 = words' row c ∧
      words' row c ≤ WordMax)
    (hbd : shrinksMaxValFactor port js *
      ((maxStageDeg port js * Wmax + Wmax + 1) *
        ((T.grid.resolution + 1) * (T.grid.power + 1)) + WordMax) ≤ bound) :
    ((compileShrinksLeafAt T sel old ord v wMap rMap p q).1.materialize
        (compactCatalog T) bound (runCompactRegs bound halo prog')).Yields
      (runCompactRegs bound halo prog') ℓ.recipe := by
  induction sel generalizing wMap p with
  | @nil n A N words =>
    cases sel' with
    | nil N' words' =>
    cases p with
    | cons _ _ => cases hleaf
    | nil =>
      change some (LocalData.identity (ord.count v) (∑ i, levelRecWidth A v N'.width i)) = some ℓ
        at hleaf
      injection hleaf with hℓ
      subst hℓ
      have hread (i : Fin (2 ^ port + 2 ^ port)) :=
        hw 0 (ShrinkVertexStep.arcNumber _ _ _ (A.halfArc v (finSumFinEquiv.symm i)))
          (List.mem_map_of_mem (List.mem_finRange i))
      have hsum_bd : ∑ i, levelRecWidth A v N'.width i ≤ bound := by
        have hsum : ∑ i, levelRecWidth A v N'.width i ≤ (2 ^ port + 2 ^ port) * Wmax := by
          calc
            _ ≤ ∑ _ : Fin (2 ^ port + 2 ^ port), Wmax := Finset.sum_le_sum fun i _ =>
              (widthNum_arcNumber N' _).symm.le.trans (hread i).2.2
            _ = _ := by simp
        have h1 : (2 ^ port + 2 ^ port) * Wmax ≤
            shrinksMaxValFactor port [] *
              ((maxStageDeg port [] * Wmax + Wmax + 1) *
                ((T.grid.resolution + 1) * (T.grid.power + 1)) + WordMax) := by
          refine Nat.mul_le_mul (by unfold shrinksMaxValFactor; omega) ?_
          have h2 : Wmax ≤ (maxStageDeg port [] * Wmax + Wmax + 1) *
              ((T.grid.resolution + 1) * (T.grid.power + 1)) :=
            (by omega : Wmax ≤ maxStageDeg port [] * Wmax + Wmax + 1).trans
              (Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)))
          omega
        exact (hsum.trans h1).trans hbd
      exact compileIdentityLeaf_sound (compactCatalog T) A N' v (ord.count v) _ hpref
        (fun i => by
          have hk := readKey_of_prefix hq (hread i) (widthNum_arcNumber N' _)
          exact ⟨hk.1, hk.2.1⟩)
        hsum_bd
  | @cons n j js A B C step rest N M words term order layout grid stored later ih =>
    cases sel' with
    | cons term' order' layout' grid' stored' later' =>
    let earlier := step.addrOrder ((laneOrders canonicalOrders).shrink step) ord
    cases p with
    | nil => cases hleaf
    | cons k p' =>
      cases k with
      | zero =>
        have hbd' : shrinksMaxValFactor port js *
            ((maxStageDeg port js * Wmax + Wmax + 1) *
              ((T.grid.resolution + 1) * (T.grid.power + 1)) + WordMax) ≤ bound := by
          have hdeg : maxStageDeg port js * Wmax + Wmax + 1 ≤
              maxStageDeg port (j :: js) * Wmax + Wmax + 1 := by
            have := Nat.mul_le_mul_right Wmax (maxStageDeg_tail_le port j js)
            omega
          have hfac_r : shrinksMaxValFactor port js ≤ shrinksMaxValFactor port (j :: js) :=
            Nat.le_max_right _ _
          have h1 := Nat.mul_le_mul hfac_r
            (Nat.add_le_add_right
              (Nat.mul_le_mul_right ((T.grid.resolution + 1) * (T.grid.power + 1)) hdeg) WordMax)
          exact h1.trans hbd
        have hleaf_u : (later'.bundle (laneOrders canonicalOrders) (step.terminalRecords old)
            earlier v (later'.indexBank _ v)).data.leafAt p' = some ℓ := by
          let bk0 : ((SelectedShrinks.cons term' order' layout' grid' stored' later').prepared
              old).ScalarBank v (ScalarIndex.scalar (K := K)) :=
            (SelectedShrinks.cons term' order' layout' grid' stored' later').indexBank old v
          have hleaf0 : (later'.bundle (laneOrders canonicalOrders) (step.terminalRecords old)
              earlier v bk0.upper).data.leafAt p' = some ℓ :=
            (Recipe.Bundle.leafAt_append_zero bk0
              (later'.bundle (laneOrders canonicalOrders) (step.terminalRecords old)
                earlier v bk0.upper) _ p').symm.trans hleaf
          exact hleaf0
        exact ih later' (step.terminalRecords old) earlier v
          (fun s a => wMap (s + 1) a) (fun row c => rMap (Fin.natAdd _ row) c) p'
          hleaf_u hpref
          (fun s a ha => hw (s + 1) a (List.mem_map_of_mem ha))
          (fun row c hc => hr (Fin.natAdd _ row) c (List.mem_map_of_mem hc))
          hbd'
      | succ i =>
        exact compileShrinksLeafAt_cons_succ_sound T later order' grid' stored' later'
          old ord v wMap rMap i p' hleaf hq hpref hw hr hbd

/-! ### Part 4: Recursive iterated-block leaf compiler `compileBlocksLeafAt` -/

/-- Compile a single block's lower leaf (either its refresh leaf at `0 :: _` or its shrinking
leaf at `(_ + 1) :: q'`). -/
noncomputable def compileBlockLowerLeaf {K D : Type} [Field K] [ScalarIndex K] [Fintype D]
    [DecidableEq D] (T : BlockTables K D) [IndexedGrid T.grid]
    (v : T.Valid) (e : D ≃ Fin (Fintype.card D))
    {r k n : ℕ} {L_lvl : Level n T.degree (T.inputLanes r (k + 1))}
    {A : Level (T.nextBases n) T.degree (T.inputLanes r k)}
    {block : BlockVertexHistory T.graph v.portOrder v.loopless T.slots T.degrees L_lvl A}
    {input : L_lvl.Network K} {middle : block.middle.Network K}
    {tape : PayloadTape (guessRows T.port (T.inputLanes r k) T.degrees n)}
    (shrinking : SelectedShrinks T.grid T.port (T.inputLanes r k) block.shrinking input middle tape)
    (old : RecordFamily (NumberedPosition n (T.inputLanes r (k + 1))))
    (ord : AddrOrder old)
    (u : NumberedPosition (T.nextBases n) (T.inputLanes r k))
    (qMap : T.HaloQuantity r (k + 1) n → ℕ)
    (pq : List ℕ) (prog : List CompactReg) : CompactOp × List CompactReg :=
  match pq with
  | [] => (.identity 0 0, prog)
  | 0 :: _ =>
    let O := (laneOrders canonicalOrders).refresh T.graph (T.degree - (1 + Fintype.card D)) u
    let anc := (O.inc.symm ⟨((finProdFinEquiv.symm u.1).2, T.slot₀), Or.inl rfl⟩).val
    RefreshNumbering.compileRefreshLeafAt block.middle T.graph v.portOrder v.loopless T.slots
      T.resolution T.power anc u O
      (fun a => qMap (.width 0 T.degrees.length (ShrinkVertexStep.arcNumber _ _ _ a)))
      (fun portIdx dir =>
        let here := (RefreshNumbering.output block.middle T.graph v.portOrder v.loopless
          T.slots).nodes.symm u
        qMap (.word (Sum.inl (refreshWord e (T.inputLanes r k) n here.1 portIdx dir))))
      prog
  | (_ + 1) :: q' =>
    let y := (RefreshNumbering.vertices block.middle T.graph v.portOrder v.loopless T.slots).symm u
    compileShrinksLeafAt T shrinking old ord y
      (fun s a => qMap (shrinkQuantity v (.inl (s, a))))
      (fun row c => qMap (shrinkQuantity v (.inr (row, c))))
      q' prog

/-- Compile the leaf at path `p` of a `SelectedBlocks` local-data tree using precomputed halo
quantity registers `qMap`. -/
noncomputable def compileBlocksLeafAt {K D : Type} [Field K] [ScalarIndex K] [Fintype D]
    [DecidableEq D] (T : BlockTables K D) [IndexedGrid T.grid]
    (v : T.Valid) (e : D ≃ Fin (Fintype.card D)) {r : ℕ} :
    {t n : ℕ} → {A : Level n T.degree (T.inputLanes r t)} →
    {F : Level (T.outputBases t n) T.degree r} →
    {history : VertexIteration T r t A F} →
    {input : A.Network K} → {output : F.Network K} → {tape : T.IterationTape r t n} →
    (sel : SelectedBlocks v r history input output tape) →
    (old : RecordFamily (NumberedPosition n (T.inputLanes r t))) →
    (ord : AddrOrder old) →
    (x : NumberedPosition (T.outputBases t n) r) →
    (qMap : T.HaloQuantity r t n → ℕ) →
    List ℕ → List CompactReg → CompactOp × List CompactReg
  | 0, _, A, _, _, input, _, _, .nil .., _, ord, x, _, _, prog =>
    let rW := emitFinRegs
      (fun i : Fin (T.degree + T.degree) =>
        CompactReg.const (input.width (A.halfArc x (finSumFinEquiv.symm i)))) prog
    compileIdentityLeaf (ord.count x) rW.1 rW.2
  | 1, n, _, _, _, _, _, _, .cons (block := block) _ _ shrinking later, old, ord, x, qMap,
      p, prog =>
    match p with
    | [] => (.identity 0 0, prog)
    | 0 :: _ =>
      let rcv := RefreshNumbering.emitRefreshRecvRegs block.middle T.graph v.portOrder v.loopless
        T.slots T.resolution T.power x
        (fun a => qMap (.width 0 T.degrees.length (ShrinkVertexStep.arcNumber _ _ _ a)))
        (fun portIdx dir =>
          let here := (RefreshNumbering.output block.middle T.graph v.portOrder v.loopless
            T.slots).nodes.symm x
          qMap (.word (Sum.inl (refreshWord e (T.inputLanes r 0) n here.1 portIdx dir))))
        prog
      compileIdentityLeaf ((block.addrOrder (laneOrders canonicalOrders) ord).count x)
        rcv.restoredW rcv.prog
    | (i + 1) :: q =>
      ScalarIndex.withBank (eval := later.prepared (block.terminalRecords old)) (v := x) (fun b =>
        let ub := later.bundle (laneOrders canonicalOrders) (block.terminalRecords old)
          (block.addrOrder (laneOrders canonicalOrders) ord) x b
        if h : i < ub.data.recipe.oldOut.length then
          compileBlockLowerLeaf T v e shrinking old ord (ub.owners.symm ⟨i, h⟩).val qMap q prog
        else (.identity 0 0, prog)) (.identity 0 0, prog)
  | _ + 2, _, _, _, _, _, _, _, .cons (block := block) _ _ shrinking later, old, ord, x, qMap,
      p, prog =>
    match p with
    | [] => (.identity 0 0, prog)
    | 0 :: q =>
      compileBlocksLeafAt T v e later (block.terminalRecords old)
        (block.addrOrder (laneOrders canonicalOrders) ord) x (fun q' => qMap q'.lift) q prog
    | (i + 1) :: q =>
      ScalarIndex.withBank (eval := later.prepared (block.terminalRecords old)) (v := x) (fun b =>
        let ub := later.bundle (laneOrders canonicalOrders) (block.terminalRecords old)
          (block.addrOrder (laneOrders canonicalOrders) ord) x b
        if h : i < ub.data.recipe.oldOut.length then
          compileBlockLowerLeaf T v e shrinking old ord (ub.owners.symm ⟨i, h⟩).val qMap q prog
        else (.identity 0 0, prog)) (.identity 0 0, prog)
termination_by structural sel => sel

theorem compileBlocksLeafAt_nil {K D : Type} [Field K] [ScalarIndex K] [Fintype D]
    [DecidableEq D] (T : BlockTables K D) [IndexedGrid T.grid]
    (v : T.Valid) (e : D ≃ Fin (Fintype.card D)) {r n : ℕ}
    {A : Level n T.degree (T.inputLanes r 0)} (input : A.Network K)
    (tape : T.IterationTape r 0 n)
    (old : RecordFamily (NumberedPosition n (T.inputLanes r 0))) (ord : AddrOrder old)
    (x : NumberedPosition (T.outputBases 0 n) r) (qMap : T.HaloQuantity r 0 n → ℕ)
    (p : List ℕ) (prog : List CompactReg) :
    compileBlocksLeafAt T v e (SelectedBlocks.nil (valid := v) input tape) old ord x qMap p prog =
      let rW := emitFinRegs
        (fun i : Fin (T.degree + T.degree) =>
          CompactReg.const (input.width (A.halfArc x (finSumFinEquiv.symm i)))) prog
      compileIdentityLeaf (ord.count x) rW.1 rW.2 :=
  rfl

section BlockStep

variable {K D : Type} [Field K] [ScalarIndex K] [Fintype D]
  [DecidableEq D] (T : BlockTables K D) [IndexedGrid T.grid]
  (v : T.Valid) (e : D ≃ Fin (Fintype.card D)) {r k n : ℕ}
  {L_lvl : Level n T.degree (T.inputLanes r (k + 1))}
  {A : Level (T.nextBases n) T.degree (T.inputLanes r k)}
  {F : Level (T.outputBases k (T.nextBases n)) T.degree r}
  {block : BlockVertexHistory T.graph v.portOrder v.loopless T.slots T.degrees L_lvl A}
  {rest : VertexIteration T r k A F} {input : L_lvl.Network K} {mid : A.Network K}
  {output : F.Network K} {tape : T.IterationTape r (k + 1) n}
  (choice : T.BlockSelection v block input mid) (words : choice.words T = tape.1)
  (shrinking : SelectedShrinks T.grid T.port (T.inputLanes r k) block.shrinking input
    choice.middle choice.tape)
  (later : SelectedBlocks v r rest mid output tape.2)
  (old : RecordFamily (NumberedPosition n (T.inputLanes r (k + 1)))) (ord : AddrOrder old)
  (x : NumberedPosition (T.outputBases (k + 1) n) r)
  (qMap : T.HaloQuantity r (k + 1) n → ℕ)

theorem compileBlocksLeafAt_cons_nil (prog : List CompactReg) :
    compileBlocksLeafAt T v e (SelectedBlocks.cons (tape := tape) choice words shrinking later)
      old ord x qMap [] prog = (.identity 0 0, prog) := by
  cases k <;> rfl

theorem compileBlocksLeafAt_cons_succ (i : ℕ) (q : List ℕ) (prog : List CompactReg) :
    compileBlocksLeafAt T v e (SelectedBlocks.cons (tape := tape) choice words shrinking later)
      old ord x qMap ((i + 1) :: q) prog =
      ScalarIndex.withBank (eval := later.prepared (block.terminalRecords old)) (v := x) (fun b =>
        let ub := later.bundle (laneOrders canonicalOrders) (block.terminalRecords old)
          (block.addrOrder (laneOrders canonicalOrders) ord) x b
        if h : i < ub.data.recipe.oldOut.length then
          compileBlockLowerLeaf T v e shrinking old ord (ub.owners.symm ⟨i, h⟩).val qMap q prog
        else (.identity 0 0, prog)) (.identity 0 0, prog) := by
  cases k <;> rfl

end BlockStep

theorem compileBlocksLeafAt_cons_zero_zero {K D : Type} [Field K] [ScalarIndex K] [Fintype D]
    [DecidableEq D] (T : BlockTables K D) [IndexedGrid T.grid]
    (v : T.Valid) (e : D ≃ Fin (Fintype.card D)) {r n : ℕ}
    {L_lvl : Level n T.degree (T.inputLanes r 1)}
    {A : Level (T.nextBases n) T.degree (T.inputLanes r 0)}
    {F : Level (T.outputBases 0 (T.nextBases n)) T.degree r}
    {block : BlockVertexHistory T.graph v.portOrder v.loopless T.slots T.degrees L_lvl A}
    {rest : VertexIteration T r 0 A F} {input : L_lvl.Network K} {mid : A.Network K}
    {output : F.Network K} {tape : T.IterationTape r 1 n}
    (choice : T.BlockSelection v block input mid) (words : choice.words T = tape.1)
    (shrinking : SelectedShrinks T.grid T.port (T.inputLanes r 0) block.shrinking input
      choice.middle choice.tape)
    (later : SelectedBlocks v r rest mid output tape.2)
    (old : RecordFamily (NumberedPosition n (T.inputLanes r 1))) (ord : AddrOrder old)
    (x : NumberedPosition (T.outputBases 1 n) r)
    (qMap : T.HaloQuantity r 1 n → ℕ) (q : List ℕ) (prog : List CompactReg) :
    compileBlocksLeafAt T v e (SelectedBlocks.cons (tape := tape) choice words shrinking later)
      old ord x qMap (0 :: q) prog =
      let rcv := RefreshNumbering.emitRefreshRecvRegs block.middle T.graph v.portOrder v.loopless
        T.slots T.resolution T.power x
        (fun a => qMap (.width 0 T.degrees.length (ShrinkVertexStep.arcNumber _ _ _ a)))
        (fun portIdx dir =>
          let here := (RefreshNumbering.output block.middle T.graph v.portOrder v.loopless
            T.slots).nodes.symm x
          qMap (.word (Sum.inl (refreshWord e (T.inputLanes r 0) n here.1 portIdx dir))))
        prog
      compileIdentityLeaf ((block.addrOrder (laneOrders canonicalOrders) ord).count x)
        rcv.restoredW rcv.prog :=
  rfl

theorem compileBlocksLeafAt_cons_zero_succ {K D : Type} [Field K] [ScalarIndex K] [Fintype D]
    [DecidableEq D] (T : BlockTables K D) [IndexedGrid T.grid]
    (v : T.Valid) (e : D ≃ Fin (Fintype.card D))
    {r k n : ℕ} {L_lvl : Level n T.degree (T.inputLanes r (k + 2))}
    {A : Level (T.nextBases n) T.degree (T.inputLanes r (k + 1))}
    {F : Level (T.outputBases (k + 1) (T.nextBases n)) T.degree r}
    {block : BlockVertexHistory T.graph v.portOrder v.loopless T.slots T.degrees L_lvl A}
    {rest : VertexIteration T r (k + 1) A F} {input : L_lvl.Network K} {mid : A.Network K}
    {output : F.Network K} {tape : T.IterationTape r (k + 2) n}
    (choice : T.BlockSelection v block input mid) (words : choice.words T = tape.1)
    (shrinking : SelectedShrinks T.grid T.port (T.inputLanes r (k + 1)) block.shrinking input
      choice.middle choice.tape)
    (later : SelectedBlocks v r rest mid output tape.2)
    (old : RecordFamily (NumberedPosition n (T.inputLanes r (k + 2)))) (ord : AddrOrder old)
    (x : NumberedPosition (T.outputBases (k + 2) n) r)
    (qMap : T.HaloQuantity r (k + 2) n → ℕ) (q : List ℕ) (prog : List CompactReg) :
    compileBlocksLeafAt T v e (SelectedBlocks.cons (tape := tape) choice words shrinking later)
      old ord x qMap (0 :: q) prog =
      compileBlocksLeafAt T v e later (block.terminalRecords old)
        (block.addrOrder (laneOrders canonicalOrders) ord) x (fun q' => qMap q'.lift) q prog :=
  rfl

theorem compileBlockLowerLeaf_prefix {K D : Type} [Field K] [ScalarIndex K] [Fintype D]
    [DecidableEq D] (T : BlockTables K D) [IndexedGrid T.grid]
    (v : T.Valid) (e : D ≃ Fin (Fintype.card D))
    {r k n : ℕ} {L_lvl : Level n T.degree (T.inputLanes r (k + 1))}
    {A : Level (T.nextBases n) T.degree (T.inputLanes r k)}
    {block : BlockVertexHistory T.graph v.portOrder v.loopless T.slots T.degrees L_lvl A}
    {input : L_lvl.Network K} {middle : block.middle.Network K}
    {tape : PayloadTape (guessRows T.port (T.inputLanes r k) T.degrees n)}
    (shrinking : SelectedShrinks T.grid T.port (T.inputLanes r k) block.shrinking input middle tape)
    (old : RecordFamily (NumberedPosition n (T.inputLanes r (k + 1))))
    (ord : AddrOrder old) (u : NumberedPosition (T.nextBases n) (T.inputLanes r k))
    (qMap : T.HaloQuantity r (k + 1) n → ℕ) (pq : List ℕ) (prog : List CompactReg) :
    prog <+: (compileBlockLowerLeaf T v e shrinking old ord u qMap pq prog).2 := by
  cases pq with
  | nil => exact List.prefix_refl prog
  | cons k' q' =>
    cases k' with
    | zero => exact RefreshNumbering.compileRefreshLeafAt_prefix ..
    | succ _ => exact compileShrinksLeafAt_prefix T shrinking ..

theorem compileBlocksLeafAt_prefix {K D : Type} [Field K] [ScalarIndex K] [Fintype D]
    [DecidableEq D] (T : BlockTables K D) [IndexedGrid T.grid]
    (v : T.Valid) (e : D ≃ Fin (Fintype.card D)) {r : ℕ}
    {t n : ℕ} {A : Level n T.degree (T.inputLanes r t)}
    {F : Level (T.outputBases t n) T.degree r}
    {history : VertexIteration T r t A F}
    {input : A.Network K} {output : F.Network K} {tape : T.IterationTape r t n}
    (sel : SelectedBlocks v r history input output tape)
    (old : RecordFamily (NumberedPosition n (T.inputLanes r t)))
    (ord : AddrOrder old)
    (x : NumberedPosition (T.outputBases t n) r)
    (qMap : T.HaloQuantity r t n → ℕ) (p : List ℕ) (prog : List CompactReg) :
    prog <+: (compileBlocksLeafAt T v e sel old ord x qMap p prog).2 := by
  induction sel generalizing p prog with
  | nil _ _ => exact (emitFinRegs_prefix ..).trans (compileIdentityLeaf_prefix ..)
  | @cons k n L_lvl A F block rest _ _ _ _ _ _ shrinking later ih =>
    cases p with
    | nil => rw [compileBlocksLeafAt_cons_nil]
    | cons idx q =>
      cases idx with
      | zero =>
        cases k with
        | zero =>
          rw [compileBlocksLeafAt_cons_zero_zero]
          exact (RefreshNumbering.emitRefreshRecvRegs_prefix ..).trans
            (compileIdentityLeaf_prefix ..)
        | succ _ =>
          rw [compileBlocksLeafAt_cons_zero_succ]
          exact ih ..
      | succ i =>
        rw [compileBlocksLeafAt_cons_succ]
        unfold ScalarIndex.withBank
        split
        case isFalse => exact List.prefix_refl prog
        dsimp only
        split_ifs
        · exact compileBlockLowerLeaf_prefix T v e shrinking ..
        · exact List.prefix_refl prog

theorem compileBlockLowerLeaf_length_le {K D : Type} [Field K] [ScalarIndex K] [Fintype D]
    [DecidableEq D] (T : BlockTables K D) [IndexedGrid T.grid]
    (v : T.Valid) (e : D ≃ Fin (Fintype.card D))
    {r k n : ℕ} {L_lvl : Level n T.degree (T.inputLanes r (k + 1))}
    {A : Level (T.nextBases n) T.degree (T.inputLanes r k)}
    {block : BlockVertexHistory T.graph v.portOrder v.loopless T.slots T.degrees L_lvl A}
    {input : L_lvl.Network K} {middle : block.middle.Network K}
    {tape : PayloadTape (guessRows T.port (T.inputLanes r k) T.degrees n)}
    (shrinking : SelectedShrinks T.grid T.port (T.inputLanes r k) block.shrinking input middle tape)
    (old : RecordFamily (NumberedPosition n (T.inputLanes r (k + 1))))
    (ord : AddrOrder old) (u : NumberedPosition (T.nextBases n) (T.inputLanes r k))
    (qMap : T.HaloQuantity r (k + 1) n → ℕ) (pq : List ℕ) (prog : List CompactReg) :
    (compileBlockLowerLeaf T v e shrinking old ord u qMap pq prog).2.length ≤
      prog.length + blocksMaxRegCount T := by
  cases pq with
  | nil => exact Nat.le_add_right ..
  | cons k' q' =>
    cases k' with
    | zero =>
      have hlen : (compileBlockLowerLeaf T v e shrinking old ord u qMap (0 :: q') prog).2.length =
          prog.length + RefreshNumbering.refreshLeafRegCount T.port T.degree :=
        RefreshNumbering.compileRefreshLeafAt_length ..
      have h1 : RefreshNumbering.refreshLeafRegCount T.port T.degree ≤ blocksMaxRegCount T :=
        (Nat.le_succ _).trans ((le_max_right ..).trans (le_max_left ..))
      exact hlen.le.trans (Nat.add_le_add_left h1 _)
    | succ _ =>
      exact (compileShrinksLeafAt_length_le T shrinking ..).trans
        (Nat.add_le_add_left ((le_max_left ..).trans (le_max_left ..)) _)

theorem compileBlocksLeafAt_length_le {K D : Type} [Field K] [ScalarIndex K] [Fintype D]
    [DecidableEq D] (T : BlockTables K D) [IndexedGrid T.grid]
    (v : T.Valid) (e : D ≃ Fin (Fintype.card D)) {r : ℕ}
    {t n : ℕ} {A : Level n T.degree (T.inputLanes r t)}
    {F : Level (T.outputBases t n) T.degree r}
    {history : VertexIteration T r t A F}
    {input : A.Network K} {output : F.Network K} {tape : T.IterationTape r t n}
    (sel : SelectedBlocks v r history input output tape)
    (old : RecordFamily (NumberedPosition n (T.inputLanes r t)))
    (ord : AddrOrder old)
    (x : NumberedPosition (T.outputBases t n) r)
    (qMap : T.HaloQuantity r t n → ℕ) (p : List ℕ) (prog : List CompactReg) :
    (compileBlocksLeafAt T v e sel old ord x qMap p prog).2.length ≤
      prog.length + blocksMaxRegCount T := by
  induction sel generalizing p prog with
  | @nil n' A' input' tape' =>
    have h1 : (compileBlocksLeafAt T v e (SelectedBlocks.nil (valid := v) input' tape') old ord x
        qMap p prog).2.length = prog.length + (T.degree + T.degree) + 1 :=
      (compileIdentityLeaf_length ..).trans (congrArg (· + 1) (emitFinRegs_length ..))
    have h2 : T.degree + T.degree + 1 ≤ blocksMaxRegCount T := le_max_right ..
    omega
  | @cons k n L_lvl A F block rest _ _ _ _ choice words shrinking later ih =>
    cases p with
    | nil => rw [compileBlocksLeafAt_cons_nil]; exact Nat.le_add_right ..
    | cons idx q =>
      cases idx with
      | zero =>
        cases k with
        | zero =>
          have h1 : (compileBlocksLeafAt T v e (SelectedBlocks.cons choice words shrinking later)
              old ord x qMap (0 :: q) prog).2.length =
              prog.length + RefreshNumbering.refreshRecvRegCount T.port T.degree + 1 :=
            (compileIdentityLeaf_length ..).trans
              (congrArg (· + 1) (RefreshNumbering.emitRefreshRecvRegs_length ..))
          have h2 : RefreshNumbering.refreshRecvRegCount T.port T.degree + 1 ≤
              RefreshNumbering.refreshLeafRegCount T.port T.degree + 1 := by
            unfold RefreshNumbering.refreshLeafRegCount; omega
          have h3 : RefreshNumbering.refreshLeafRegCount T.port T.degree + 1 ≤
              blocksMaxRegCount T :=
            (le_max_right ..).trans (le_max_left ..)
          omega
        | succ _ =>
          rw [compileBlocksLeafAt_cons_zero_succ]
          exact ih ..
      | succ i =>
        rw [compileBlocksLeafAt_cons_succ]
        unfold ScalarIndex.withBank
        split
        case isFalse => exact Nat.le_add_right ..
        dsimp only
        split_ifs
        · exact compileBlockLowerLeaf_length_le T v e shrinking ..
        · exact Nat.le_add_right ..

/-- Uniform structural list-length bound for all leaves and routes of a depth-`k`
`SelectedBlocks` tree. -/
def blocksLeafMaxL {K D : Type} [Fintype D] (T : BlockTables K D) : ℕ :=
  max (shrinksMaxL T.port T.degrees)
    (max (2 ^ T.port + 2 ^ T.port)
      (max (T.degree + T.degree)
        (max (tieEnum T.port).length
          (max (refreshRecordCount (2 ^ T.port) T.degree (Fintype.card D))
            (max (2 ^ T.port * Fintype.card D) (max (4 * (2 ^ T.port) ^ 2) 2))))))

/-- Uniform structural constant bound for all leaves of a `SelectedBlocks` tree. -/
def blocksLeafMaxConst {K D : Type} [Fintype D] (T : BlockTables K D) : ℕ :=
  max (shrinksMaxConst T.port T.degrees)
    (max (T.grid.power * T.grid.resolution)
      (max T.grid.power
        (max (T.resolution * T.power)
          (max T.power
            (max (2 ^ T.port)
              (max (refreshRecordCount (2 ^ T.port) T.degree (Fintype.card D))
                (2 ^ T.port * Fintype.card D)))))))

private theorem compileRefreshLeafAt_bounded_of_T {K D : Type} [Field K] [Fintype D]
    [DecidableEq D] (T : BlockTables K D) (v_valid : T.Valid) {n r : ℕ}
    (L_lvl : Level n (2 ^ T.port) (T.port + r))
    (u : Fin (n * 2 ^ T.port) × BitString r)
    (midReg : Arc n (2 ^ T.port) (T.port + r) → ℕ) (refWordReg : Fin (2 ^ T.port) → D → ℕ)
    (prog : List CompactReg) {M_bd L_bd B_bits : ℕ}
    (hp : ∀ g ∈ prog, g.Bounded M_bd L_bd B_bits)
    (hmid : ∀ a, midReg a ≤ M_bd) (href : ∀ k d, refWordReg k d ≤ M_bd)
    (hL : blocksLeafMaxL T ≤ L_bd)
    (hMprog : prog.length + blocksMaxRegCount T ≤ M_bd)
    (hMconst : blocksLeafMaxConst T ≤ M_bd) :
    let O := (laneOrders canonicalOrders).refresh T.graph (T.degree - (1 + Fintype.card D)) u
    let anc := (O.inc.symm ⟨((finProdFinEquiv.symm u.1).2, T.slot₀), Or.inl rfl⟩).val
    (∀ g ∈ (RefreshNumbering.compileRefreshLeafAt L_lvl T.graph v_valid.portOrder
        v_valid.loopless T.slots T.resolution T.power anc u O midReg refWordReg prog).2,
      g.Bounded M_bd L_bd B_bits) ∧
    (RefreshNumbering.compileRefreshLeafAt L_lvl T.graph v_valid.portOrder
        v_valid.loopless T.slots T.resolution T.power anc u O midReg refWordReg prog).1.Bounded
      M_bd L_bd := by
  let O := (laneOrders canonicalOrders).refresh T.graph (T.degree - (1 + Fintype.card D)) u
  let anc := (O.inc.symm ⟨((finProdFinEquiv.symm u.1).2, T.slot₀), Or.inl rfl⟩).val
  obtain ⟨count, dirs, inc, tie⟩ := RefreshNumbering.refreshOrders_bounds T v_valid u O
  have hanc : anc ≤ 2 ^ T.port * Fintype.card D := (Fin.isLt _).le.trans inc
  simp only [blocksLeafMaxL, blocksLeafMaxConst, max_le_iff] at hL hMconst
  obtain ⟨_, halves, wires, enum, records, slots, ties, pair⟩ := hL
  obtain ⟨_, _, _, copies, exponent, ports, recordSize, slotSize⟩ := hMconst
  have hreg : RefreshNumbering.refreshLeafRegCount T.port T.degree ≤ blocksMaxRegCount T :=
    (Nat.le_succ _).trans ((le_max_right ..).trans (le_max_left ..))
  refine RefreshNumbering.compileRefreshLeafAt_bounded L_lvl T.graph v_valid.portOrder
    v_valid.loopless T.slots T.resolution T.power anc u O midReg refWordReg prog hp hmid href ?_ ?_
  · simp only [max_le_iff]
    exact ⟨halves, wires, enum, count.le.trans records, inc.trans slots, tie.trans ties,
      by rw [dirs]; exact slots, pair⟩
  · simp only [max_le_iff]
    exact ⟨(Nat.add_le_add_left hreg _).trans hMprog, copies, exponent, ports,
      count.le.trans recordSize, hanc.trans slotSize⟩

private theorem compileBlockLowerLeaf_bounded {K D : Type} [Field K] [ScalarIndex K] [Fintype D]
    [DecidableEq D] (T : BlockTables K D) [IndexedGrid T.grid]
    (v : T.Valid) (e : D ≃ Fin (Fintype.card D))
    {r k n : ℕ} {L_lvl : Level n T.degree (T.inputLanes r (k + 1))}
    {A : Level (T.nextBases n) T.degree (T.inputLanes r k)}
    {block : BlockVertexHistory T.graph v.portOrder v.loopless T.slots T.degrees L_lvl A}
    {input : L_lvl.Network K} {middle : block.middle.Network K}
    {tape : PayloadTape (guessRows T.port (T.inputLanes r k) T.degrees n)}
    (shrinking : SelectedShrinks T.grid T.port (T.inputLanes r k) block.shrinking input middle tape)
    (old : RecordFamily (NumberedPosition n (T.inputLanes r (k + 1))))
    (ord : AddrOrder old) (u : NumberedPosition (T.nextBases n) (T.inputLanes r k))
    (qMap : T.HaloQuantity r (k + 1) n → ℕ) (pq : List ℕ) (prog : List CompactReg)
    {a M_bd L_bd B_bits : ℕ}
    (ha : 0 < a) (hold : ∀ w, old.card w ≤ a)
    (hrec_blk : T.blockRecordFactor * a ≤ M_bd)
    (hp : ∀ g ∈ prog, g.Bounded M_bd L_bd B_bits)
    (hq : ∀ q, qMap q ≤ M_bd)
    (hL : blocksLeafMaxL T ≤ L_bd)
    (hMprog : prog.length + blocksMaxRegCount T ≤ M_bd)
    (hMconst : blocksLeafMaxConst T ≤ M_bd) :
    (∀ g ∈ (compileBlockLowerLeaf T v e shrinking old ord u qMap pq prog).2,
      g.Bounded M_bd L_bd B_bits) ∧
    (compileBlockLowerLeaf T v e shrinking old ord u qMap pq prog).1.Bounded M_bd L_bd := by
  have hpref_rec : prefixRecordFactor T.port T.degrees * a ≤ M_bd := by
    have h1 : prefixRecordFactor T.port T.degrees ≤ T.blockRecordFactor := by
      unfold BlockTables.blockRecordFactor
      exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    exact (Nat.mul_le_mul_right a h1).trans hrec_blk
  cases pq with
  | nil => exact ⟨hp, Nat.zero_le _, Nat.zero_le _⟩
  | cons k' q' =>
    cases k' with
    | zero =>
      exact compileRefreshLeafAt_bounded_of_T T v block.middle _ _ _ prog hp
        (fun _ => hq _) (fun _ _ => hq _) hL hMprog hMconst
    | succ _ =>
      have hreg : shrinksMaxRegCount T.port T.degrees ≤ blocksMaxRegCount T :=
        (le_max_left ..).trans (le_max_left ..)
      simp only [blocksLeafMaxConst, max_le_iff] at hMconst
      obtain ⟨shrinks, copies, exponent, _⟩ := hMconst
      exact compileShrinksLeafAt_bounded T shrinking old ord _ _ _ q' prog ha hold
        hpref_rec hp (fun _ _ => hq _) (fun _ _ => hq _) (le_of_max_le_left hL)
        ((Nat.add_le_add_left hreg _).trans hMprog) (max_le shrinks (max_le copies exponent))

theorem compileBlocksLeafAt_bounded {K D : Type} [Field K] [ScalarIndex K] [Fintype D]
    [DecidableEq D] (T : BlockTables K D) [IndexedGrid T.grid]
    (v : T.Valid) (e : D ≃ Fin (Fintype.card D)) {r : ℕ}
    {t n W : ℕ} {A : Level n T.degree (T.inputLanes r t)}
    {F : Level (T.outputBases t n) T.degree r}
    {history : VertexIteration T r t A F}
    {input : A.Network K} {output : F.Network K} {tape : T.IterationTape r t n}
    (sel : SelectedBlocks v r history input output tape)
    (old : RecordFamily (NumberedPosition n (T.inputLanes r t)))
    (ord : AddrOrder old)
    (x : NumberedPosition (T.outputBases t n) r)
    (qMap : T.HaloQuantity r t n → ℕ) (p : List ℕ) (prog : List CompactReg)
    {a M_bd L_bd B_bits : ℕ}
    (hW0 : t = 0 → ∀ arc, input.width arc ≤ W)
    (hB : W.size ≤ B_bits)
    (ha : 0 < a) (hold : ∀ u, old.card u ≤ a)
    (hrec : T.blockRecordFactor ^ t * a ≤ M_bd)
    (hp : ∀ g ∈ prog, g.Bounded M_bd L_bd B_bits)
    (hq : ∀ q, qMap q ≤ M_bd)
    (hL : blocksLeafMaxL T ≤ L_bd)
    (hMprog : prog.length + blocksMaxRegCount T ≤ M_bd)
    (hMconst : blocksLeafMaxConst T ≤ M_bd) :
    (∀ g ∈ (compileBlocksLeafAt T v e sel old ord x qMap p prog).2,
      g.Bounded M_bd L_bd B_bits) ∧
    (compileBlocksLeafAt T v e sel old ord x qMap p prog).1.Bounded M_bd L_bd := by
  induction sel generalizing a p prog with
  | @nil n' A' input' tape' =>
    have hcnt : ord.count x ≤ M_bd :=
      (count_eq_card ord x).trans_le ((hold x).trans (by simpa using hrec))
    have hW := hW0 rfl
    have hrW_bd : ∀ g ∈ (emitFinRegs (fun i : Fin (T.degree + T.degree) =>
        CompactReg.const (input'.width (A'.halfArc x (finSumFinEquiv.symm i)))) prog).2,
        g.Bounded M_bd L_bd B_bits :=
      emitFinRegs_bounded _ prog hp fun i => (Nat.size_le_size (hW _)).trans hB
    have hLd := le_of_max_le_left (le_of_max_le_right (le_of_max_le_right hL))
    have hreg : T.degree + T.degree ≤ blocksMaxRegCount T :=
      (Nat.le_succ _).trans (le_max_right ..)
    have hlen := (Nat.add_le_add_left hreg prog.length).trans hMprog
    refine compileIdentityLeaf_bounded (ord.count x) _ _ hrW_bd ?_ hcnt hLd ?_
    · exact fun i => (Nat.add_le_add_left i.isLt.le _).trans hlen
    · rw [emitFinRegs_length]
      exact hlen
  | @cons k n L_lvl A F block rest _ _ _ _ _ _ shrinking later ih =>
    have hblk_card : ∀ u, (block.terminalRecords old).card u ≤ T.blockRecordFactor * a :=
      fun u => by
        rw [BlockVertexHistory.card_terminalRecords block old u]
        exact block.recordCost_le old.card ha hold u
    have hpos : 0 < T.blockRecordFactor * a := Nat.mul_pos T.one_le_blockRecordFactor ha
    have hrec_later : T.blockRecordFactor ^ k * (T.blockRecordFactor * a) ≤ M_bd := by
      simpa [pow_succ, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hrec
    have hrec_blk : T.blockRecordFactor * a ≤ M_bd :=
      (Nat.le_mul_of_pos_left _ (pow_pos T.one_le_blockRecordFactor k)).trans hrec_later
    cases p with
    | nil => rw [compileBlocksLeafAt_cons_nil]; exact ⟨hp, Nat.zero_le _, Nat.zero_le _⟩
    | cons idx q =>
      cases idx with
      | zero =>
        cases k with
        | zero =>
          rw [compileBlocksLeafAt_cons_zero_zero]
          have hcnt : (block.addrOrder (laneOrders canonicalOrders) ord).count x ≤ M_bd :=
            (count_eq_card _ x).trans_le ((hblk_card x).trans hrec_blk)
          simp only [blocksLeafMaxL, blocksLeafMaxConst, max_le_iff] at hL hMconst
          obtain ⟨_, halves, hLd, hLte, _⟩ := hL
          obtain ⟨_, _, _, hMrp, hMp, _⟩ := hMconst
          have hL2p : 2 ^ T.port + 1 ≤ L_bd :=
            (Nat.add_le_add_left Nat.one_le_two_pow _).trans halves
          have hreg : RefreshNumbering.refreshRecvRegCount T.port T.degree ≤ blocksMaxRegCount T :=
            (Nat.le_add_left _ (RefreshNumbering.refreshHidRegCount T.port)).trans
              ((Nat.le_succ _).trans ((le_max_right ..).trans (le_max_left ..)))
          have hMrcv := (Nat.add_le_add_left hreg prog.length).trans hMprog
          have hrcv := RefreshNumbering.emitRefreshRecvRegs_bounded block.middle T.graph v.portOrder
            v.loopless T.slots T.resolution T.power x
            (fun a => qMap (.width 0 T.degrees.length (ShrinkVertexStep.arcNumber _ _ _ a)))
            (fun portIdx dir =>
              let here := (RefreshNumbering.output block.middle T.graph v.portOrder v.loopless
                T.slots).nodes.symm x
              qMap (.word (Sum.inl (refreshWord e (T.inputLanes r 0) n here.1 portIdx dir))))
            prog hp (fun _ => hq _) (fun _ _ => hq _)
            (max_le hL2p (max_le hLd hLte))
            (max_le hMrcv (max_le hMrp hMp))
          refine compileIdentityLeaf_bounded _ _ _ hrcv.1 hrcv.2.2.2.1 hcnt hLd ?_
          exact (RefreshNumbering.emitRefreshRecvRegs_length ..).le.trans hMrcv
        | succ k' =>
          rw [compileBlocksLeafAt_cons_zero_succ]
          exact ih (block.terminalRecords old)
            (block.addrOrder (laneOrders canonicalOrders) ord) x (fun q' => qMap q'.lift) q prog
            (fun h0 => absurd h0 (Nat.succ_ne_zero k')) hpos hblk_card hrec_later hp
            (fun q' => hq q'.lift) hMprog
      | succ i =>
        rw [compileBlocksLeafAt_cons_succ]
        unfold ScalarIndex.withBank
        split
        case isFalse => exact ⟨hp, Nat.zero_le _, Nat.zero_le _⟩
        dsimp only
        split_ifs
        · exact compileBlockLowerLeaf_bounded T v e shrinking old ord _ qMap q prog ha hold
            hrec_blk hp hq hL hMprog hMconst
        · exact ⟨hp, Nat.zero_le _, Nat.zero_le _⟩

/-- Helper for soundness of a single block's lower leaf (either its refresh leaf at `0 :: _` or
its shrinking leaf at `(_ + 1) :: q'`). -/
private theorem compileBlockLowerLeaf_sound {K D : Type} [Field K] [ScalarIndex K] [Fintype D]
    [DecidableEq D] (T : BlockTables K D) [IndexedGrid T.grid]
    (v : T.Valid) (e : D ≃ Fin (Fintype.card D))
    {r k n : ℕ} {L_lvl : Level n T.degree (T.inputLanes r (k + 1))}
    {A : Level (T.nextBases n) T.degree (T.inputLanes r k)}
    {F : Level (T.outputBases k (T.nextBases n)) T.degree r}
    {block : BlockVertexHistory T.graph v.portOrder v.loopless T.slots T.degrees L_lvl A}
    {rest : VertexIteration T r k A F}
    {input input' : L_lvl.Network K} {mid mid' : A.Network K}
    {output' : F.Network K} {tape' : T.IterationTape r (k + 1) n}
    (choice : T.BlockSelection v block input mid)
    (choice' : T.BlockSelection v block input' mid')
    (hwords' : choice'.words T = tape'.1)
    (fc' : choice'.FollowsFixedGrid T)
    (shrinking : SelectedShrinks T.grid T.port (T.inputLanes r k) block.shrinking input
      choice.middle choice.tape)
    (shrinking' : SelectedShrinks T.grid T.port (T.inputLanes r k) block.shrinking input'
      choice'.middle choice'.tape)
    (later' : SelectedBlocks v r rest mid' output' tape'.2)
    (old : RecordFamily (NumberedPosition n (T.inputLanes r (k + 1))))
    (ord : AddrOrder old)
    (u : NumberedPosition (T.nextBases n) (T.inputLanes r k))
    (qMap : T.HaloQuantity r (k + 1) n → ℕ)
    {bound Wmax WordMax : ℕ} {halo : List Bool} {prog q prog' : List CompactReg}
    (pq : List ℕ) {ℓ : LocalData}
    (bank : (choice'.prepared shrinking' old).ScalarBank u ScalarIndex.scalar)
    (hleaf : (choice'.bundle (laneOrders canonicalOrders) shrinking' old ord u
      bank).data.leafAt pq = some ℓ)
    (hq : prog <+: q)
    (hpref : (compileBlockLowerLeaf T v e shrinking old ord u qMap pq q).2 <+: prog')
    (hkey : ∀ qty ∈ blockKeys v e (laneOrders canonicalOrders) shrinking' old ord u pq,
      qMap qty < prog.length ∧
      (runCompactRegs bound halo prog).getD (qMap qty) 0 =
        (SelectedBlocks.cons (tape := tape') choice' hwords' shrinking' later').value e qty ∧
      (match qty with
        | .word _ => (SelectedBlocks.cons (tape := tape') choice' hwords' shrinking'
            later').value e qty ≤ WordMax
        | .width _ _ _ => (SelectedBlocks.cons (tape := tape') choice' hwords' shrinking'
            later').value e qty ≤ Wmax))
    (hbd_ref : (2 * T.degree + 2 * 2 ^ T.port + 2) *
        ((2 ^ T.port + 1) * Wmax + (Wmax + 1) * (T.power + 1) + WordMax + T.resolution + 1) ≤
      bound)
    (hbd_sh : shrinksMaxValFactor T.port T.degrees *
        ((maxStageDeg T.port T.degrees * Wmax + Wmax + 1) *
          ((T.grid.resolution + 1) * (T.grid.power + 1)) + WordMax) ≤ bound) :
    ((compileBlockLowerLeaf T v e shrinking old ord u qMap pq q).1.materialize
        (compactCatalog T) bound (runCompactRegs bound halo prog')).Yields
      (runCompactRegs bound halo prog') ℓ.recipe := by
  cases block with
  | mk middle shrink restored =>
  cases restored
  refine Recipe.Bundle.ofHEq_prop (eq_of_heq choice'.output).symm
    (BlockSelection.prepared_heq choice' shrinking' old) _ _
    (fun d => d.leafAt pq = some ℓ →
      ((compileBlockLowerLeaf T v e shrinking old ord u qMap pq q).1.materialize
        (compactCatalog T) bound (runCompactRegs bound halo prog')).Yields
        (runCompactRegs bound halo prog') ℓ.recipe)
    (fun bk hleaf => ?_) hleaf
  cases pq with
  | nil => cases hleaf
  | cons k1 pq' =>
    cases k1 with
    | zero =>
      cases pq' with
      | nil => cases hleaf
      | cons k2 pq'' =>
        cases k2 with
        | succ _ => cases hleaf
        | zero =>
          cases pq'' with
          | cons _ _ => cases hleaf
          | nil =>
            injection hleaf with hℓ
            subst hℓ
            obtain ⟨dir, hdir, fg⟩ := BlockSelection.FollowsFixedGrid.exists_dir_div fc'
            refine RefreshNumbering.compileRefreshLeafAt_sound (fun k => (ScalarIndex.number k).val)
              ScalarIndex.label_scalar T v middle choice'.middle
              choice'.term choice'.indexed hdir fg u bk.upper.unrekey
              _ _ hpref (fun a ha => ?_)
              (fun pIdx dir' => ?_) hbd_ref
            · refine readKey_of_prefix hq
                (hkey (.width 0 T.degrees.length (ShrinkVertexStep.arcNumber _ _ _ a)) ?_)
                ((SelectedBlocks.value_mid_width e _).trans (widthNum_arcNumber choice'.middle a))
              exact List.mem_append_left _ (List.mem_map_of_mem (arcNumber_mem_arcNums ha))
            · let here := (RefreshNumbering.output middle T.graph v.portOrder v.loopless
                T.slots).nodes.symm u
              refine readKey_of_prefix hq
                (hkey (.word (.inl (refreshWord e (T.inputLanes r k) n here.1 pIdx dir'))) ?_)
                (SelectedBlocks.value_refreshWord e _ _ _)
              exact List.mem_append_right _ (List.mem_map.mpr ⟨_, List.mem_map.mpr
                ⟨(pIdx, dir'), Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩, rfl⟩)
    | succ i1 =>
      dsimp only [Recipe.Bundle.append, Recipe.Bundle.lowers, LocalData.leafAt] at hleaf
      rw [LocalData.leafAtList_ofFn] at hleaf
      split_ifs at hleaf with hi1
      · set ub_r := Recipe.Bundle.rekey _ _
          ((BlockVertexHistory.addrOrder (laneOrders canonicalOrders) ⟨middle, shrink, rfl⟩
            ord).order u)
          (RefreshNumbering.leafBundle middle choice'.middle T.graph v.portOrder v.loopless T.slots
            u choice'.term
            ((laneOrders canonicalOrders).refresh T.graph (T.degree - (1 + Fintype.card D)) u)
            bk.upper.unrekey)
        set mid_pt := ub_r.owners.symm ⟨i1, hi1⟩
        have hmid_val : mid_pt.val = (RefreshNumbering.vertices middle T.graph v.portOrder
            v.loopless T.slots).symm u :=
          (Equiv.eq_symm_apply _).mpr mid_pt.property
        set y := (RefreshNumbering.vertices middle T.graph v.portOrder v.loopless T.slots).symm u
        have hleaf_sh : (shrinking'.bundle (laneOrders canonicalOrders) old ord y
            (shrinking'.indexBank _ y)).data.leafAt pq' = some ℓ := by
          have hmid : (shrinking'.bundle (laneOrders canonicalOrders) old ord mid_pt.val
              (shrinking'.indexBank old mid_pt.val)).data.leafAt pq' = some ℓ := by
            rw [ScalarIndex.bank_unique (shrinking'.indexBank old mid_pt.val) (bk.lower mid_pt)]
            exact hleaf
          exact hmid_val ▸ hmid
        exact compileShrinksLeafAt_sound T shrinking shrinking' old ord y
          (fun s a => qMap (shrinkQuantity v (.inl (s, a))))
          (fun row c => qMap (shrinkQuantity v (.inr (row, c))))
          pq' hleaf_sh hq hpref
          (fun s a ha => by
            have hk := hkey (shrinkQuantity v (.inl (s, a))) (List.mem_map_of_mem ha)
            rw [SelectedBlocks.value_shrinkQuantity e choice' hwords' shrinking' later'
              (.inl (s, a))] at hk
            exact hk)
          (fun row c hc => by
            have hk := hkey (shrinkQuantity v (.inr (row, c))) (List.mem_map_of_mem hc)
            rw [SelectedBlocks.value_shrinkQuantity e choice' hwords' shrinking' later'
              (.inr (row, c))] at hk
            exact hk)
          hbd_sh

/-- **Exact soundness of `compileBlocksLeafAt`** across any two fixed-grid selections `sel` and
`sel'` of the same `VertexIteration`: compiling leaves using `sel` yields the exact leaf recipe of
`sel'` at every leaf path `p`. -/
theorem compileBlocksLeafAt_sound {K D : Type} [Field K] [ScalarIndex K] [Fintype D]
    [DecidableEq D] (T : BlockTables K D) [IndexedTables T]
    (v : T.Valid) (e : D ≃ Fin (Fintype.card D)) {r : ℕ}
    {t n : ℕ} {A : Level n T.degree (T.inputLanes r t)}
    {F : Level (T.outputBases t n) T.degree r}
    {history : VertexIteration T r t A F}
    {input input' : A.Network K} {output output' : F.Network K}
    {tape tape' : T.IterationTape r t n}
    (sel : SelectedBlocks v r history input output tape)
    (sel' : SelectedBlocks v r history input' output' tape')
    (hg : sel.AllFollowGrid) (hg' : sel'.AllFollowGrid)
    (old : RecordFamily (NumberedPosition n (T.inputLanes r t)))
    (ord : AddrOrder old)
    (x : NumberedPosition (T.outputBases t n) r)
    (qMap : T.HaloQuantity r t n → ℕ)
    {bound Wmax WordMax : ℕ} {halo : List Bool} {prog q prog' : List CompactReg}
    (p : List ℕ) {ℓ : LocalData}
    (hleaf : (sel'.bundle (laneOrders canonicalOrders) old ord x
      (sel'.indexBank _ hg' x)).data.leafAt p = some ℓ)
    (hq : prog <+: q)
    (hpref : (compileBlocksLeafAt T v e sel old ord x qMap p q).2 <+: prog')
    (hin0 : t = 0 → ∀ a, input.width a = input'.width a)
    (hW_sel : ∀ b s a, sel'.widthAt b s a ≤ Wmax)
    (hkey : ∀ qty ∈ sel'.keysAt e (laneOrders canonicalOrders) old ord x p,
      qty ∈ history.quantities v e ∅ {x} →
      qMap qty < prog.length ∧
      (runCompactRegs bound halo prog).getD (qMap qty) 0 = sel'.value e qty ∧
      (match qty with
        | .word _ => sel'.value e qty ≤ WordMax
        | .width _ _ _ => sel'.value e qty ≤ Wmax))
    (hbd_ref : (2 * T.degree + 2 * 2 ^ T.port + 2) *
        ((2 ^ T.port + 1) * Wmax + (Wmax + 1) * (T.power + 1) + WordMax + T.resolution + 1) ≤
      bound)
    (hbd_sh : shrinksMaxValFactor T.port T.degrees *
        ((maxStageDeg T.port T.degrees * Wmax + Wmax + 1) *
          ((T.grid.resolution + 1) * (T.grid.power + 1)) + WordMax) ≤ bound) :
    ((compileBlocksLeafAt T v e sel old ord x qMap p q).1.materialize
        (compactCatalog T) bound (runCompactRegs bound halo prog')).Yields
      (runCompactRegs bound halo prog') ℓ.recipe := by
  -- Both terminal cases use an identity leaf on a record of one degree.
  have record_bound {n r : ℕ} {L : Level n T.degree r} (x : NumberedPosition n r)
      (N : L.Network K) (hw : ∀ a, N.width a ≤ Wmax) :
      ∑ i, levelRecWidth L x N.width i ≤ bound := by
    refine le_trans (b := (T.degree + T.degree) * Wmax) ?_ (le_trans ?_ hbd_ref)
    · calc
        _ ≤ ∑ _ : Fin (T.degree + T.degree), Wmax := Finset.sum_le_sum fun i _ => hw _
        _ = _ := by simp
    · refine Nat.mul_le_mul (by omega) ?_
      have : Wmax ≤ (2 ^ T.port + 1) * Wmax := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
      omega
  induction sel generalizing p with
  | @nil n A input tape =>
    cases sel' with
    | nil input' tape' =>
    cases p with
    | cons _ _ => cases hleaf
    | nil =>
      change some (LocalData.identity (ord.count x) (∑ i, levelRecWidth A x input'.width i)) =
        some ℓ at hleaf
      injection hleaf with hℓ
      subst hℓ
      have hW : ∀ a, input'.width a ≤ Wmax := fun a => by
        have h1 := SelectedBlocks.widthAt_terminal v
          (SelectedBlocks.nil (valid := v) input' tape') a
        exact h1 ▸ hW_sel 0 0 _
      have hsum_bd := record_bound x input' hW
      have hW_bd : ∀ i : Fin (T.degree + T.degree),
          input'.width (A.halfArc x (finSumFinEquiv.symm i)) ≤ bound := fun i =>
        (Finset.single_le_sum (f := levelRecWidth A x input'.width) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ i)).trans hsum_bd
      exact compileIdentityLeaf_sound (compactCatalog T) A input' x (ord.count x) _ hpref
        (fun i => ⟨emitFinRegs_lt _ q i,
          getD_runCompactRegs_emitFinRegs
            (fun i' : Fin (T.degree + T.degree) =>
              CompactReg.const (input.width (A.halfArc x (finSumFinEquiv.symm i'))))
            (fun i' => levelRecWidth A x input'.width i')
            (fun i' _ _ => hin0 rfl (A.halfArc x (finSumFinEquiv.symm i'))) hW_bd i⟩)
        hsum_bd
  | @cons k n L_lvl A F block rest input mid output tape choice words shrinking later ih =>
    cases sel' with
    | @cons _ _ _ _ _ _ _ _ mid' _ _ choice' words' shrinking' later' =>
    cases p with
    | nil => cases hleaf
    | cons idx pq =>
      cases idx with
      | zero =>
        cases k with
        | zero =>
          rw [compileBlocksLeafAt_cons_zero_zero] at hpref ⊢
          cases later with
          | nil _ _ =>
          cases later' with
          | nil _ _ =>
          cases pq with
          | cons _ _ => cases hleaf
          | nil =>
            change some (LocalData.identity ((block.addrOrder (laneOrders canonicalOrders)
              ord).count x) (∑ i, levelRecWidth A x mid'.width i)) = some ℓ at hleaf
            injection hleaf with hℓ
            subst hℓ
            have hmidW : ∀ a, mid'.width a ≤ Wmax := fun a => by
              have h1 := SelectedBlocks.widthAt_terminal v
                (SelectedBlocks.cons (tape := tape') choice' words' shrinking'
                  (.nil mid' tape'.2)) a
              exact h1 ▸ hW_sel 1 0 _
            cases block with
            | mk middle shrink restored =>
            cases restored
            obtain ⟨dir, hdir, _⟩ := BlockSelection.FollowsFixedGrid.exists_dir_div hg'.1
            have hmid_eq : mid' = RefreshNumbering.termNetwork middle choice'.middle v.portOrder
                v.loopless T.slots choice'.term := eq_of_heq choice'.output
            rw [hmid_eq] at hmidW ⊢
            have hread (qty) (hmem : qty ∈ refreshKeys v e ⟨middle, shrink, rfl⟩ x) :=
              hkey qty hmem (SelectedBlocks.blockListed_mem_quantities e
                (refreshKeys_blockListed (Set.mem_singleton x) hmem))
            have hrcvS := RefreshNumbering.emitRefreshRecvRegs_sound T v middle choice'.middle
              choice'.term choice'.indexed hdir x
              (fun a => qMap (.width 0 T.degrees.length (ShrinkVertexStep.arcNumber _ _ _ a)))
              (fun portIdx dir' =>
                let here := (RefreshNumbering.output middle T.graph v.portOrder v.loopless
                  T.slots).nodes.symm x
                qMap (.word (Sum.inl (refreshWord e (T.inputLanes r 0) n here.1 portIdx dir'))))
              (List.prefix_refl _)
              (fun a ha => by
                refine readKey_of_prefix hq
                  (hread (.width 0 T.degrees.length (ShrinkVertexStep.arcNumber _ _ _ a)) ?_)
                  ((SelectedBlocks.value_mid_width e _).trans (widthNum_arcNumber choice'.middle a))
                exact List.mem_append_left _ (List.mem_map_of_mem (arcNumber_mem_arcNums ha)))
              (fun pIdx dir' => by
                let here := (RefreshNumbering.output middle T.graph v.portOrder v.loopless
                  T.slots).nodes.symm x
                refine readKey_of_prefix hq
                  (hread (.word (.inl (refreshWord e (T.inputLanes r 0) n here.1 pIdx dir'))) ?_)
                  (SelectedBlocks.value_refreshWord e _ _ _)
                exact List.mem_append_right _ (List.mem_map.mpr ⟨_, List.mem_map.mpr
                  ⟨(pIdx, dir'), Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩, rfl⟩))
              hbd_ref
            have hsum_bd := record_bound x _ hmidW
            exact compileIdentityLeaf_sound (compactCatalog T) _
              (RefreshNumbering.termNetwork middle choice'.middle v.portOrder v.loopless T.slots
                choice'.term)
              x _ _ hpref
              (fun s => ⟨RefreshNumbering.emitRefreshRecvRegs_restoredW_lt ..,
                (regVal_runCompactRegs_eq_getD bound halo _ _).symm.trans (hrcvS.2.2.1 s)⟩)
              hsum_bd
        | succ k' =>
          rw [compileBlocksLeafAt_cons_zero_succ] at hpref ⊢
          have hleaf_u : (later'.bundle (laneOrders canonicalOrders) (block.terminalRecords old)
              (block.addrOrder (laneOrders canonicalOrders) ord) x
              (later'.indexBank _ hg'.2 x)).data.leafAt pq = some ℓ := hleaf
          exact ih later' hg.2 hg'.2
            (block.terminalRecords old) (block.addrOrder (laneOrders canonicalOrders) ord) x
            (fun q' => qMap q'.lift) pq hleaf_u hpref
            (fun h0 => absurd h0 (Nat.succ_ne_zero k'))
            (fun b s a => hW_sel (b + 1) s a)
            (fun qty hqty hq_mem => by
              have hmem : qty.lift ∈ (SelectedBlocks.cons (tape := tape') choice' words' shrinking'
                  later').keysAt e (laneOrders canonicalOrders) old ord x (0 :: pq) :=
                List.mem_map_of_mem hqty
              have hq_mem' : qty.lift ∈ (VertexIteration.cons block rest).quantities v e ∅ {x} :=
                SelectedBlocks.lift_mem_quantities e hq_mem
              have hk := hkey qty.lift hmem hq_mem'
              rw [SelectedBlocks.value_lift e choice' words' shrinking' later' qty] at hk
              cases qty with
              | word _ => exact hk
              | width _ _ _ => exact hk)
      | succ i =>
        set bk' := (SelectedBlocks.cons (tape := tape') choice' words' shrinking' later').indexBank
          old hg' x
        set ub := later.bundle (laneOrders canonicalOrders) (block.terminalRecords old)
          (block.addrOrder (laneOrders canonicalOrders) ord) x (later.indexBank _ hg.2 x)
        set ub' := later'.bundle (laneOrders canonicalOrders) (block.terminalRecords old)
          (block.addrOrder (laneOrders canonicalOrders) ord) x bk'.upper
        have hmatch : Bundle.Match ub ub' :=
          (SelectedBlocks.bundle_pair e (laneOrders canonicalOrders) later later' hg.2 hg'.2
            (block.terminalRecords old) (block.addrOrder (laneOrders canonicalOrders) ord) x
            (later.indexBank _ hg.2 x) bk'.upper).1
        have hlen : ub.data.recipe.oldOut.length = ub'.data.recipe.oldOut.length :=
          Bundle.Match.oldOut_length (b := ub) ub'
        have hleaf' : (if h : i < ub'.data.recipe.oldOut.length then
            (choice'.bundle (laneOrders canonicalOrders) shrinking' old ord
              (ub'.owners.symm ⟨i, h⟩).val (bk'.lower (ub'.owners.symm ⟨i, h⟩))).data.leafAt pq
            else none) = some ℓ :=
          (LocalData.leafAtList_ofFn (fun idx : Fin ub'.data.recipe.oldOut.length =>
            (choice'.bundle (laneOrders canonicalOrders) shrinking' old ord
              (ub'.owners.symm idx).val (bk'.lower (ub'.owners.symm idx))).data) i pq).symm.trans
            hleaf
        by_cases hi' : i < ub'.data.recipe.oldOut.length
        · have hi : i < ub.data.recipe.oldOut.length := hi'.trans_eq hlen.symm
          rw [dite_eq_left hi'] at hleaf'
          have hown_eq : (ub.owners.symm ⟨i, hi⟩).val = (ub'.owners.symm ⟨i, hi'⟩).val :=
            congrArg Subtype.val (hmatch.owners_symm i hi hi')
          set u' := (ub'.owners.symm ⟨i, hi'⟩).val
          have hu'_mem : u' ∈ ({y | rest.place y ∈ ({x} : Set _)} : Set _) :=
            (ub'.owners.symm ⟨i, hi'⟩).property
          rw [compileBlocksLeafAt_cons_succ, ScalarIndex.withBank_eq
            (later.indexBank (block.terminalRecords old) hg.2 x)] at hpref ⊢
          dsimp only at hpref ⊢
          rw [dite_eq_left hi] at hpref ⊢
          rw [hown_eq] at hpref ⊢
          exact compileBlockLowerLeaf_sound T v e (tape' := tape') choice choice' words' hg'.1
            shrinking shrinking' later' old ord u' qMap pq
            (bk'.lower (ub'.owners.symm ⟨i, hi'⟩)) hleaf' hq hpref
            (fun qty hqty => by
              have hmem : qty ∈ (SelectedBlocks.cons (tape := tape') choice' words' shrinking'
                  later').keysAt e (laneOrders canonicalOrders) old ord x ((i + 1) :: pq) :=
                (congrArg (qty ∈ ·) (SelectedBlocks.keysAt_cons_succ e (laneOrders canonicalOrders)
                  (choice := choice') (words := words') (shrinking := shrinking') (later := later')
                  old ord x i pq)).mpr (by
                  unfold SelectedBlocks.lowerKeys
                  erw [ScalarIndex.withBank_eq bk'.upper]
                  dsimp only
                  rw [dite_eq_left hi']
                  exact hqty)
              have hq_mem : qty ∈ (VertexIteration.cons block rest).quantities v e ∅ {x} :=
                SelectedBlocks.blockListed_mem_quantities e
                  (blockKeys_blockListed (laneOrders canonicalOrders) shrinking' old ord hu'_mem
                    pq hqty)
              have hk := hkey qty hmem hq_mem
              cases qty with
              | word _ => exact hk
              | width _ _ _ => exact hk)
            hbd_ref hbd_sh
        · rw [dite_eq_right hi'] at hleaf'
          cases hleaf'

/-! ### Part 5: `orbitCompactHead`, soundness, departure widths, and `W`-free size bound -/

namespace BlockTables

section OrbitCompact

variable {K D : Type} [Field K] [ScalarIndex K] [Fintype D] [DecidableEq D]
  {T : BlockTables K D} [IndexedTables T] (v : T.Valid) (e : D ≃ Fin (Fintype.card D))
  {r k n Wd : ℕ} {L : Level n T.degree (T.inputLanes r k)} {N : L.Network K} {I : Type}
  {F : I → Level (T.outputBases k n) T.degree r} {M : (i : I) → (F i).Network K}
  {paths : (i : I) → VertexIteration T r k L (F i)}
  {dec : SelectionDecoder (T.IterationTape r k n) I}
  (fixed : ∀ i, (paths i).MatchesGridWords T v N (M i) (dec.write i))

open Classical in
/-- **The compact local head for layout `lam` and base `b`**, shared across all summands with
layout `lam` and the entire lane orbit of `b`. Its register program computes:
1. all halo quantities of `paths j₀` at `(b, 0)`;
2. all leaf auxiliary registers via `LocalData.compileWith`;
3. the `T.degree` terminal departure widths as the **final `T.degree` registers**. -/
noncomputable def orbitCompactHead (Wd : ℕ) (lam : List (List Bool))
    (b : Fin (T.outputBases k n)) : CompactHead :=
  if h : ∃ j, (paths j).layouts = lam then
    let j₀ := h.choose
    let x₀ : Fin (T.outputBases k n) × BitString r := (b, 0)
    let sel₀ := decodedSelection v fixed j₀
    let resQ := (paths j₀).compileQuantities v e N Wd x₀
    let d₀ := sel₀.extract (laneOrders canonicalOrders) x₀ (decodedBank v fixed j₀ x₀)
    let resL := d₀.compileWith
      (compileBlocksLeafAt T v e sel₀ (RecordFamily.original _) (AddrOrder.original _) x₀ resQ.2)
      resQ.1
    let progFinal := (paths j₀).appendDepartureWidths v e N x₀ resQ.2 resL.2
    (progFinal, resL.1)
  else ([], [])

/-- **Exact recipe soundness of `orbitCompactHead`**: on any lane-invariant input network,
`decodeCompactRecipe` on `orbitCompactHead` and the orbit-shifted halo bits computes the exact
local recipe of every decoded summand at every terminal position `x`. -/
theorem decodeCompactRecipe_orbitCompactHead
    {W root : ℕ} (bound : ∀ i, TapeFits v e r k n Wd (dec.write i))
    (hd : T.IterationDecision v r k L N I F M paths dec)
    (hN : ∀ s a, N.width (shiftNum (T.iterationLaneEmbed r k s) a) = N.width a)
    (hW : ∀ a, N.width a ≤ W)
    (hroot : compileCeiling T k W Wd ≤ root ^ 10)
    {c : BitString (guessBitCharge T r k n Wd)} {j : I}
    (hj : (chargedDecoder v e dec bound).read c = some j)
    (x : Fin (T.outputBases k n) × BitString r)
    (bank : ((decodedSelection v fixed j).prepared (RecordFamily.original _)).ScalarBank x
      (ScalarIndex.scalar (K := K))) :
    decodeCompactRecipe (compactCatalog T) root
        (orbitCompactHead v e fixed Wd (paths j).layouts x.1)
        (List.ofFn (c ∘ orbitEmbedding v e L Wd x)) =
      ((decodedSelection v fixed j).extract (laneOrders canonicalOrders) x bank).recipe := by
  classical
  obtain ⟨j₁, hj₁, hlay₁, hrec₁⟩ :=
    exists_shift_summand canonicalOrders v e fixed bound x.2 hd (hN x.2) hj
  have hx : shiftNum x.2 (x.1, 0) = x := Prod.ext rfl (zero_add x.2)
  have hrec_eq :
      ((decodedSelection v fixed j).extract (laneOrders canonicalOrders) x bank).recipe =
        ((decodedSelection v fixed j₁).extract (laneOrders canonicalOrders) (x.1, 0)
          (decodedBank v fixed j₁ (x.1, 0))).recipe := by
    have key : ∀ (y : Fin (T.outputBases k n) × BitString r) (_ : shiftNum x.2 (x.1, 0) = y)
        (bk : ((decodedSelection v fixed j).prepared (RecordFamily.original _)).ScalarBank y
          (ScalarIndex.scalar (K := K))),
        ((decodedSelection v fixed j).extract (laneOrders canonicalOrders) y bk).recipe =
          ((decodedSelection v fixed j₁).extract (laneOrders canonicalOrders) (x.1, 0)
            (decodedBank v fixed j₁ (x.1, 0))).recipe := by
      intro y hy bk
      subst hy
      exact hrec₁ (x.1, 0) (decodedBank v fixed j₁ (x.1, 0)) bk
    exact key x hx bank
  rw [hrec_eq]
  have hex : ∃ j', (paths j').layouts = (paths j).layouts := ⟨j, rfl⟩
  simp only [orbitCompactHead, dite_eq_left hex]
  set j₀ := hex.choose
  have hlay01 : (paths j₀).layouts = (paths j₁).layouts := hex.choose_spec.trans hlay₁.symm
  have hwrite₁ : dec.write j₁ =
      ((iterationBits v e r k n Wd).symm (c ∘ bitShift v e x.2 k n Wd)).val :=
    dec.write_read _ _ hj₁
  have hqty_bd : qtyCeiling T k W Wd ≤ root ^ 10 := (le_max_left ..).trans hroot
  have href_bd : refreshLeafCeiling T k W Wd ≤ root ^ 10 :=
    (le_max_left ..).trans ((le_max_right ..).trans hroot)
  have hsh_bd : shrinkLeafCeiling T k W Wd ≤ root ^ 10 :=
    (le_max_right ..).trans ((le_max_right ..).trans hroot)
  have hmain : ∀ {F₁ : Level (T.outputBases k n) T.degree r}
      {h₁ : VertexIteration T r k L F₁} {M₁ : F₁.Network K}
      {tape₁ : T.IterationTape r k n}
      (sel₁ : SelectedBlocks v r h₁ N M₁ tape₁),
      (paths j₀).layouts = h₁.layouts →
      ∀ hg₁ : sel₁.AllFollowGrid,
      TapeFits v e r k n Wd tape₁ →
      tape₁ = ((iterationBits v e r k n Wd).symm (c ∘ bitShift v e x.2 k n Wd)).val →
      decodeCompactRecipe (compactCatalog T) root
          ((paths j₀).appendDepartureWidths v e N (x.1, 0)
            ((paths j₀).compileQuantities v e N Wd (x.1, 0)).2
            (((decodedSelection v fixed j₀).extract (laneOrders canonicalOrders) (x.1, 0)
                (decodedBank v fixed j₀ (x.1, 0))).compileWith
              (compileBlocksLeafAt T v e (decodedSelection v fixed j₀) (RecordFamily.original _)
                (AddrOrder.original _) (x.1, 0)
                ((paths j₀).compileQuantities v e N Wd (x.1, 0)).2)
              ((paths j₀).compileQuantities v e N Wd (x.1, 0)).1).2,
           (((decodedSelection v fixed j₀).extract (laneOrders canonicalOrders) (x.1, 0)
                (decodedBank v fixed j₀ (x.1, 0))).compileWith
              (compileBlocksLeafAt T v e (decodedSelection v fixed j₀) (RecordFamily.original _)
                (AddrOrder.original _) (x.1, 0)
                ((paths j₀).compileQuantities v e N Wd (x.1, 0)).2)
              ((paths j₀).compileQuantities v e N Wd (x.1, 0)).1).1)
          (List.ofFn ((c ∘ bitShift v e x.2 k n Wd) ∘ unionEmbedding v e L Wd (x.1, 0))) =
        (sel₁.extract (laneOrders canonicalOrders) (x.1, 0)
          (sel₁.indexBank _ hg₁ (x.1, 0))).recipe := by
    intro F₁ h₁ M₁ tape₁ sel₁ hlay hg₁ hfits₁ ht₁
    obtain ⟨rfl, same⟩ := VertexIteration.eq_of_layouts (paths j₀) h₁ hlay
    cases eq_of_heq same
    set sel₀ := decodedSelection v fixed j₀
    set x₀ : Fin (T.outputBases k n) × BitString r := (x.1, 0)
    set resQ := (paths j₀).compileQuantities v e N Wd x₀
    set d₀ := sel₀.extract (laneOrders canonicalOrders) x₀ (decodedBank v fixed j₀ x₀)
    set d₁ := sel₁.extract (laneOrders canonicalOrders) x₀ (sel₁.indexBank _ hg₁ x₀)
    have hpair := SelectedBlocks.bundle_pair e (laneOrders canonicalOrders) sel₀ sel₁
      (decodedSelection_allFollowGrid v fixed j₀) hg₁ (RecordFamily.original _)
      (AddrOrder.original _) x₀ (decodedBank v fixed j₀ x₀)
      (sel₁.indexBank _ hg₁ x₀)
    have hQ := (paths j₀).runCompactRegs_compileQuantities v e sel₁ hW hfits₁
      (c ∘ bitShift v e x.2 k n Wd) ht₁ x₀ hqty_bd
    refine LocalData.decodeCompactRecipe_of_compileWith (compactCatalog T) root
      (List.ofFn ((c ∘ bitShift v e x.2 k n Wd) ∘ unionEmbedding v e L Wd x₀))
      (compileBlocksLeafAt T v e sel₀ (RecordFamily.original _) (AddrOrder.original _) x₀ resQ.2)
      (compileBlocksLeafAt_prefix T v e sel₀ (RecordFamily.original _) (AddrOrder.original _) x₀
        resQ.2)
      hpair.1.skel
      ((paths j₀).appendDepartureWidths_prefix v e N x₀ resQ.2 _)
      (fun p ℓ q hleaf hq hpref => ?_)
    exact compileBlocksLeafAt_sound T v e sel₀ sel₁
      (decodedSelection_allFollowGrid v fixed j₀) hg₁ (RecordFamily.original _)
      (AddrOrder.original _) x₀ resQ.2 p hleaf hq hpref
      (fun _ _ => rfl)
      (sel₁.widthAt_le hW)
      (fun qty _ hmem => by
        have hq1 := hQ.2.2 qty hmem
        refine ⟨hq1.1, hq1.2, ?_⟩
        cases qty with
        | word w => exact (tapeWord_lt_of_tapeFits hfits₁ w).le
        | width b s a => exact sel₁.widthAt_le hW b s a)
      href_bd hsh_bd
  exact hmain (decodedSelection v fixed j₁) hlay01
    (decodedSelection_allFollowGrid v fixed j₁) (bound j₁) hwrite₁

/-- **Exact departure-width soundness of `orbitCompactHead`**: the final `T.degree` registers of
`runCompactRegs` on `(orbitCompactHead ...).1` hold `(M j).width ((x.1, d), x.2)` for every
`d : Fin T.degree`. -/
theorem runCompactRegs_orbitCompactHead_departure
    {W root : ℕ} (bound : ∀ i, TapeFits v e r k n Wd (dec.write i))
    (hd : T.IterationDecision v r k L N I F M paths dec)
    (hN : ∀ s a, N.width (shiftNum (T.iterationLaneEmbed r k s) a) = N.width a)
    (hW : ∀ a, N.width a ≤ W)
    (hroot : compileCeiling T k W Wd ≤ root ^ 10)
    {c : BitString (guessBitCharge T r k n Wd)} {j : I}
    (hj : (chargedDecoder v e dec bound).read c = some j)
    (x : Fin (T.outputBases k n) × BitString r) :
    let prog := (orbitCompactHead v e fixed Wd (paths j).layouts x.1).1
    let halo := List.ofFn (c ∘ orbitEmbedding v e L Wd x)
    T.degree ≤ prog.length ∧
    ∀ d : Fin T.degree,
      (runCompactRegs (root ^ 10) halo prog).getD (prog.length - T.degree + d.val) 0 =
        (M j).width ((x.1, d), x.2) := by
  classical
  obtain ⟨j₁, hj₁, hlay₁, -⟩ :=
    IterationDecision.read_tapeShift x.2 hd rfl hd (hN x.2) hj
  have hτ : dec.write j = ((iterationBits v e r k n Wd).symm c).val := dec.write_read _ _ hj
  have hτ₁ : dec.write j₁ = T.tapeShift x.2 k n ((iterationBits v e r k n Wd).symm c).val :=
    dec.write_read _ _ hj₁
  have htape : dec.write j = T.tapeShift x.2 k n (dec.write j₁) := by
    rw [hτ₁, tapeShift_involutive]
    exact hτ
  have hwrite₁ : dec.write j₁ =
      ((iterationBits v e r k n Wd).symm (c ∘ bitShift v e x.2 k n Wd)).val := by
    rw [iterationBits_symm_bitShift]
    exact hτ₁
  have hM_shift : ∀ d : Fin T.degree, (M j).width ((x.1, d), x.2) = (M j₁).width ((x.1, d), 0) := by
    intro d
    have hshift : ∀ {F₁ F₂ : Level (T.outputBases k n) T.degree r}
        {h₁ : VertexIteration T r k L F₁} {h₂ : VertexIteration T r k L F₂}
        {M₁ : F₁.Network K} {M₂ : F₂.Network K}
        {t₁ t₂ : T.IterationTape r k n}
        (s₁ : SelectedBlocks v r h₁ N M₁ t₁) (s₂ : SelectedBlocks v r h₂ N M₂ t₂),
        h₁.layouts = h₂.layouts → t₂ = T.tapeShift x.2 k n t₁ →
        s₁.AllFollowGrid → s₂.AllFollowGrid →
        M₂.width (shiftNum x.2 ((x.1, d), 0)) = M₁.width ((x.1, d), 0) := by
      intro F₁ F₂ h₁ h₂ M₁ M₂ t₁ t₂ s₁ s₂ hl ht hg₁ hg₂
      obtain ⟨rfl, same⟩ := VertexIteration.eq_of_layouts h₁ h₂ hl
      cases eq_of_heq same
      exact (s₁.shiftAgree_of_tapeShift x.2 s₂ ht hg₁ hg₂ (hN x.2)).2 ((x.1, d), 0)
    have h1 := hshift (decodedSelection v fixed j₁) (decodedSelection v fixed j) hlay₁ htape
      (decodedSelection_allFollowGrid v fixed j₁) (decodedSelection_allFollowGrid v fixed j)
    simpa [shiftNum] using h1
  have hex : ∃ j', (paths j').layouts = (paths j).layouts := ⟨j, rfl⟩
  simp only [orbitCompactHead, dite_eq_left hex]
  set j₀ := hex.choose
  have hlay01 : (paths j₀).layouts = (paths j₁).layouts := hex.choose_spec.trans hlay₁.symm
  have hqty_bd : qtyCeiling T k W Wd ≤ root ^ 10 := (le_max_left ..).trans hroot
  have hmain : ∀ {F₁ : Level (T.outputBases k n) T.degree r}
      {h₁ : VertexIteration T r k L F₁} {M₁ : F₁.Network K}
      {tape₁ : T.IterationTape r k n}
      (sel₁ : SelectedBlocks v r h₁ N M₁ tape₁),
      (paths j₀).layouts = h₁.layouts →
      TapeFits v e r k n Wd tape₁ →
      tape₁ = ((iterationBits v e r k n Wd).symm (c ∘ bitShift v e x.2 k n Wd)).val →
      let x₀ : Fin (T.outputBases k n) × BitString r := (x.1, 0)
      let resQ := (paths j₀).compileQuantities v e N Wd x₀
      let d₀ := (decodedSelection v fixed j₀).extract (laneOrders canonicalOrders) x₀
        (decodedBank v fixed j₀ x₀)
      let resL := d₀.compileWith
        (compileBlocksLeafAt T v e (decodedSelection v fixed j₀) (RecordFamily.original _)
          (AddrOrder.original _) x₀ resQ.2) resQ.1
      let progFinal := (paths j₀).appendDepartureWidths v e N x₀ resQ.2 resL.2
      let halo := List.ofFn ((c ∘ bitShift v e x.2 k n Wd) ∘ unionEmbedding v e L Wd x₀)
      T.degree ≤ progFinal.length ∧
      ∀ d : Fin T.degree,
        (runCompactRegs (root ^ 10) halo progFinal).getD (progFinal.length - T.degree + d.val) 0 =
          M₁.width ((x.1, d), 0) := by
    intro F₁ h₁ M₁ tape₁ sel₁ hlay hfits₁ ht₁
    obtain ⟨rfl, same⟩ := VertexIteration.eq_of_layouts (paths j₀) h₁ hlay
    cases eq_of_heq same
    set x₀ : Fin (T.outputBases k n) × BitString r := (x.1, 0)
    set resQ := (paths j₀).compileQuantities v e N Wd x₀
    set d₀ := (decodedSelection v fixed j₀).extract (laneOrders canonicalOrders) x₀
      (decodedBank v fixed j₀ x₀)
    set resL := d₀.compileWith
      (compileBlocksLeafAt T v e (decodedSelection v fixed j₀) (RecordFamily.original _)
        (AddrOrder.original _) x₀ resQ.2) resQ.1
    have hQ := (paths j₀).runCompactRegs_compileQuantities v e sel₁ hW hfits₁
      (c ∘ bitShift v e x.2 k n Wd) ht₁ x₀ hqty_bd
    have hQL_pref : resQ.1 <+: resL.2 :=
      d₀.compileWith_prefix _ (compileBlocksLeafAt_prefix T v e _ _ _ x₀ resQ.2) resQ.1
    exact (paths j₀).runCompactRegs_appendDepartureWidths v e sel₁ hW hfits₁ x₀ hqty_bd
      (fun q hq => by
        have h1 := hQ.2.2 q hq
        exact ⟨h1.1.trans_le hQL_pref.length_le,
          (getD_runCompactRegs_of_prefix hQL_pref h1.1).trans h1.2⟩)
  obtain ⟨hlen, hdep⟩ := hmain (decodedSelection v fixed j₁) hlay01 (bound j₁) hwrite₁
  exact ⟨hlen, fun d => (hdep d).trans (hM_shift d).symm⟩

/-- Uniform upper bound on the register-program length of `orbitCompactHead`. -/
def compactHeadRegLenBound {K D : Type} [Fintype D] (T : BlockTables K D) (k : ℕ) : ℕ :=
  1 + 5 * qtyListLenBound T k + iterLeafCountBound T.degrees k * blocksMaxRegCount T + 6 * T.degree

/-- Uniform upper bound `M` on every structural natural inside `orbitCompactHead`. -/
def compactHeadM {K D : Type} [Field K] [Fintype D] [DecidableEq D]
    (T : BlockTables K D) (k Wd : ℕ) : ℕ :=
  max (compactHeadRegLenBound T k + 7)
    (max (unionLengthBound T k Wd)
      (max (qtyConstBound T)
        (max (blocksLeafMaxConst T)
          (max (T.blockRecordFactor ^ k * (T.degree + T.degree)) (divisor T.degrees ^ k)))))

/-- Uniform upper bound `L` on every list length inside `orbitCompactHead`. -/
def compactHeadL {K D : Type} [Field K] [Fintype D] [DecidableEq D]
    (T : BlockTables K D) (k Wd : ℕ) : ℕ :=
  max (stageBits T Wd + k * growthBits T)
    (max (qtyListBound T)
      (max (blocksLeafMaxL T)
        (max (T.blockRecordFactor ^ k * (T.degree + T.degree))
          (max (divisor T.degrees ^ k) 1))))

/-- Uniform `n`-free, `W`-free encoding-length factor for `orbitCompactHead`:
`(eCompactHead (orbitCompactHead ...)).length ≤ compactHeadSizeBound T k Wd * (W.size + 1)`. -/
def compactHeadSizeBound {K D : Type} [Field K] [Fintype D] [DecidableEq D]
    (T : BlockTables K D) (k Wd : ℕ) : ℕ :=
  let R := compactHeadRegLenBound T k
  let O := iterOpsCountBound T.degrees k
  let M := compactHeadM T k Wd
  let L := compactHeadL T k Wd
  2 * (R * (2 * (2 * (L * (2 * M + 1)) + 5 * M + 17) + 1)) + 1 +
    O * (2 * compactOpEncBound M L + 1)

/-- **`W`-free, `n`-free encoding-length bound on `orbitCompactHead`**: the encoded compact head
grows only linearly in `W.size + 1` (logarithmic in `W` and `Wd`, completely independent of
`n`). -/
theorem length_eCompactHead_orbitCompactHead_le {W : ℕ}
    (hW : ∀ a, N.width a ≤ W) (lam : List (List Bool)) (b : Fin (T.outputBases k n)) :
    (eCompactHead (orbitCompactHead v e fixed Wd lam b)).length ≤
      compactHeadSizeBound T k Wd * (W.size + 1) := by
  classical
  unfold orbitCompactHead
  split_ifs
  · extract_lets j₀ x₀ sel₀ resQ d₀ resL progFinal
    let M_bd := compactHeadM T k Wd
    let L_bd := compactHeadL T k Wd
    have hdeg_pos : 0 < T.degree + T.degree := Nat.add_pos_left Nat.one_le_two_pow _
    have horig : ∀ u, (RecordFamily.original (NumberedPosition n (T.inputLanes r k))).card u ≤
        T.degree + T.degree := fun u => by
      change Nat.card Unit ≤ T.degree + T.degree
      rw [Nat.card_unique]
      exact hdeg_pos
    have sizes : compactHeadM T k Wd ≤ M_bd := le_rfl
    have lengths : compactHeadL T k Wd ≤ L_bd := le_rfl
    simp only [compactHeadM, compactHeadL, max_le_iff] at sizes lengths
    obtain ⟨regSize, unionSize, qtySize, leafSize, hrec_M, hdiv_M⟩ := sizes
    obtain ⟨bits, qtyLen, leafLen, hrec_L, hdiv_L, one⟩ := lengths
    have hbund := sel₀.bundle_bounds (laneOrders canonicalOrders) (RecordFamily.original _)
      (AddrOrder.original _) x₀ (decodedBank v fixed j₀ x₀) hdeg_pos horig
      (le_min hrec_M hrec_L) (le_min hdiv_M hdiv_L)
    have hQ_len : resQ.1.length ≤ 1 + 5 * qtyListLenBound T k :=
      ((paths j₀).length_compileQuantities_le v e N Wd x₀).trans
        (Nat.add_le_add_left (Nat.mul_le_mul_left 5 ((paths j₀).length_quantities_le v e x₀)) 1)
    have hL_lens := d₀.compileWith_lengths _ (blocksMaxRegCount T)
      (compileBlocksLeafAt_length_le T v e sel₀ (RecordFamily.original _) (AddrOrder.original _)
        x₀ resQ.2) resQ.1
    have hL_ops : resL.1.length ≤ iterOpsCountBound T.degrees k := hL_lens.1 ▸ hbund.2.1
    have hL_budget : resQ.1.length + d₀.leafCount * blocksMaxRegCount T ≤
        1 + 5 * qtyListLenBound T k + iterLeafCountBound T.degrees k * blocksMaxRegCount T :=
      Nat.add_le_add hQ_len (Nat.mul_le_mul_right _ hbund.1)
    have hF_len : progFinal.length ≤ compactHeadRegLenBound T k :=
      ((paths j₀).appendDepartureWidths_length_le v e N x₀ resQ.2 resL.2).trans
        (Nat.add_le_add_right (hL_lens.2.trans hL_budget) _)
    have hL_cap : resQ.1.length + d₀.leafCount * blocksMaxRegCount T ≤ compactHeadRegLenBound T k :=
      hL_budget.trans (Nat.le_add_right ..)
    have hQ_reg : resQ.1.length + 7 ≤ M_bd :=
      (Nat.add_le_add_right (Nat.le_of_add_right_le hL_cap) 7).trans regSize
    have hQ_bd := BinaryLane.VertexIteration.compileQuantities_bounded v e (paths j₀) N hW x₀
      (max_le hQ_reg (max_le ((unionLength_le v e L x₀).trans unionSize) qtySize))
      (max_le bits qtyLen) le_rfl
    have hqMap_M : ∀ q, resQ.2 q ≤ M_bd := fun q =>
      (hQ_bd.1 q).trans (Nat.le_of_add_right_le hQ_reg)
    have hL_bd := d₀.compileWith_bounded
      (compileBlocksLeafAt T v e sel₀ (RecordFamily.original _) (AddrOrder.original _) x₀ resQ.2)
      (compileBlocksLeafAt_length_le T v e sel₀ (RecordFamily.original _) (AddrOrder.original _)
        x₀ resQ.2)
      (fun p prog hp hplen =>
        compileBlocksLeafAt_bounded T v e sel₀ (RecordFamily.original _) (AddrOrder.original _) x₀
          resQ.2 p prog (fun _ => hW) le_rfl hdeg_pos horig hrec_M hp hqMap_M
          leafLen hplen leafSize)
      resQ.1 hbund.2.2 hQ_bd.2 (hL_cap.trans (Nat.le_of_add_right_le regSize))
    have hF_bd := BinaryLane.VertexIteration.appendDepartureWidths_bounded v e (paths j₀) N hW x₀
      resQ.2 resL.2 hL_bd.1 hqMap_M (max_le one qtyLen)
      (max_le ((Nat.add_le_add_right hF_len 7).trans regSize) qtySize) le_rfl
    have hhead := length_eCompactHead_le (M := M_bd) (L := L_bd) (B := W.size)
      (O_bound := compactOpEncBound M_bd L_bd) (progFinal, resL.1) hF_bd
      (fun op hop => length_eCompactOp_le (hL_bd.2 op hop))
    refine hhead.trans ?_
    set R := compactHeadRegLenBound T k
    set O := iterOpsCountBound T.degrees k
    set X := 2 * (L_bd * (2 * M_bd + 1)) + 5 * M_bd
    have hword : 2 * (X + W.size + 16) + 1 ≤ (2 * (X + 17) + 1) * (W.size + 1) := by
      rw [Nat.mul_succ _ W.size]
      have := Nat.mul_le_mul_right W.size (show 2 ≤ 2 * (X + 17) + 1 by omega)
      omega
    have hterm1 : 2 * (progFinal.length * (2 * (X + W.size + 16) + 1)) ≤
        2 * (R * (2 * (X + 17) + 1)) * (W.size + 1) := by
      rw [Nat.mul_assoc 2 _ (W.size + 1), Nat.mul_assoc R]
      exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul hF_len hword)
    have hterm2 : 1 + resL.1.length * (2 * compactOpEncBound M_bd L_bd + 1) ≤
        (1 + O * (2 * compactOpEncBound M_bd L_bd + 1)) * (W.size + 1) :=
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ hL_ops) 1).trans
        (Nat.le_mul_of_pos_right _ (Nat.succ_pos W.size))
    have total := Nat.add_le_add hterm1 hterm2
    rw [← Nat.add_mul] at total
    simpa only [compactHeadSizeBound, X, Nat.add_assoc] using total
  · have hnil := length_eCompactHead_le (M := 0) (L := 0) (B := 0) (O_bound := 0) ([], [])
      (fun _ h => by cases h) (fun _ h => by cases h)
    simp only [List.length_nil, Nat.zero_mul, Nat.mul_zero, Nat.zero_add, Nat.add_zero] at hnil
    have hpos : 1 ≤ compactHeadSizeBound T k Wd :=
      (Nat.le_add_left 1 _).trans (Nat.le_add_right ..)
    exact hnil.trans (Nat.mul_pos hpos (Nat.succ_pos W.size))

end OrbitCompact

end BlockTables

end BinaryLane

end Cslib.Circuits.Frontier.ShrinkPacking

end
