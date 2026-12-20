/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeLocalCoefficient
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.PhysicalBucketLocalClockResources
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeChronologicalHidden
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeChronologicalIteration
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedShrinking
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedRefresh
import CslibFrontier.Foundations.Data.List.SortedAssoc

/-!
# Hidden input and copy counts for the local compressor

A compact recipe determines a bound on the hidden inputs of each decoded job.
The claim in each coordinate is bounded by the number of copies in the prepared
contraction. Both estimates use only the depth, the width and the fixed compressor.
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob

open Filter Real
open Cslib.WordRAM Cslib.WordRAM.RegisterTrace Cslib.WordRAM.RegisterTrace.Compiler
open Cslib.WordRAM.RegisterTrace.Compiler.Butterfly
open Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Chronological.Fetch
open Cslib.WordRAM.Probe.NativeTraceCheck
open Cslib.Circuits.Frontier.Compressor
open Cslib.Circuits.Frontier.ShrinkPacking
open Cslib.Circuits.Frontier.ShrinkPacking.Recipe
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.BlockTables
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.NativeOwnerSchedule
open Cslib.Circuits.Frontier.SixPartyLayout.NativeShrinkLookupBatch
open Cslib.Circuits.Arithmetic.ParseTable.RecordWords.NativeLinked
open Turing.MultiTapeTM

/-! ### Hidden input of a compact recipe -/

private theorem evalOps_hidden_sum_le (regs : List ℕ) (ops : List TOp) (H : ℕ)
    (hOps : ∀ op ∈ ops, match op with
      | .shrink _ tbl => ∀ p ∈ tbl, p.2.recipe.hidden ≤ H
      | .refresh _ tbl => ∀ p ∈ tbl, p.2.recipe.hidden ≤ H
      | _ => True) :
    (evalOps regs ops).hidden ≤ ops.length * H := by
  have top (st : List LocalRecipe) :
      (st.headD .empty).hidden + (st.tail.map LocalRecipe.hidden).sum =
        (st.map LocalRecipe.hidden).sum := by
    cases st <;> simp [LocalRecipe.empty]
  have lookup {α : Type} (recipe : α → LocalRecipe) (key : List ℕ)
      {tbl : List (List ℕ × α)} (h : ∀ p ∈ tbl, (recipe p.2).hidden ≤ H) :
      (((tbl.lookup key).map recipe).getD .empty).hidden ≤ H := by
    cases hl : tbl.lookup key with
    | none => simp [LocalRecipe.empty]
    | some sd => exact h (key, sd) (List.mem_of_lookup_eq_some hl)
  have go : ∀ (st : List LocalRecipe) (os : List TOp),
      (∀ op ∈ os, match op with
        | .shrink _ tbl => ∀ p ∈ tbl, p.2.recipe.hidden ≤ H
        | .refresh _ tbl => ∀ p ∈ tbl, p.2.recipe.hidden ≤ H
        | _ => True) →
      ((os.foldl (TOp.step regs) st).headD .empty).hidden ≤
        (st.map LocalRecipe.hidden).sum + os.length * H := by
    intro st os
    induction os generalizing st with
    | nil =>
      intro _
      simp only [List.foldl_nil, List.length_nil, Nat.zero_mul, Nat.add_zero]
      exact (Nat.le_add_right _ _).trans_eq (top st)
    | cons op os ih =>
      intro hos
      obtain ⟨hop, htl⟩ := List.forall_mem_cons.mp hos
      rw [List.foldl_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
      refine (ih _ htl).trans ?_
      have htop := top st
      cases op <;>
        simp only [TOp.step, List.map_cons, List.sum_cons, LocalRecipe.identity, LocalRecipe.rekey]
      case' shrink key tbl => have := lookup StageData.recipe (keyOfRegs regs key) (tbl := tbl) hop
      case' refresh key tbl =>
        have := lookup CopyStageData.recipe (keyOfRegs regs key) (tbl := tbl) hop
      case' append lower route =>
        have hcomp := LocalRecipe.compose_hidden_le (st.headD .empty)
          (st.tail.take lower).reverse route
        rw [List.map_reverse, List.sum_reverse] at hcomp
        change _ ≤ _ + ((st.tail.take lower).map LocalRecipe.hidden).sum at hcomp
        have hsplit : ((st.tail.take lower).map LocalRecipe.hidden).sum +
            ((st.tail.drop lower).map LocalRecipe.hidden).sum =
            (st.tail.map LocalRecipe.hidden).sum := by
          rw [← List.sum_append, ← List.map_append, List.take_append_drop]
      all_goals omega
  simpa [evalOps] using go [] ops hOps

/-- Every recipe decoded by `decodeCompactRecipe` has hidden width at most `head.2.length *
root ^ 10`. -/
theorem hidden_decodeCompactRecipe_le (cat : CompactCatalog) (root : ℕ) (head : CompactHead)
    (halo : List Bool) :
    (decodeCompactRecipe cat root head halo).hidden ≤ head.2.length * root ^ 10 := by
  unfold decodeCompactRecipe
  dsimp only
  have h := evalOps_hidden_sum_le []
    (head.2.map (CompactOp.materialize cat (root ^ 10) (runCompactRegs (root ^ 10) halo head.1)))
    (root ^ 10) (fun op hop => by
      obtain ⟨cop, _, rfl⟩ := List.mem_map.mp hop
      cases cop with
      | shrink s | refresh s =>
        intro p hp
        obtain rfl := List.mem_singleton.mp hp
        exact min_le_left ..
      | identity | rekey | append => trivial)
  simpa [List.length_map] using h

/-- Uniform padded witness width sufficient for every extracted recipe of `orbitCompactHead`. -/
@[expose] def localPadded {K D : Type} [Field K] [Fintype D] [DecidableEq D]
    (T : BlockTables K D) (depth W0 : ℕ) : ℕ :=
  iterOpsCountBound T.degrees depth * (1024 * (compileCeiling T depth W0 W0 + 1))

private theorem ops_length_orbitCompactHead_le {K D : Type} [Field K] [ScalarIndex K] [Fintype D]
    [DecidableEq D] {T : BlockTables K D} [IndexedTables T]
    (v : T.Valid) (e : D ≃ Fin (Fintype.card D))
    {r depth n : ℕ} {L : Level n T.degree (T.inputLanes r depth)} {N : L.Network K}
    {I : Type} {F : I → Level (T.outputBases depth n) T.degree r} {M : (i : I) → (F i).Network K}
    {paths : (i : I) → VertexIteration T r depth L (F i)}
    {dec : SelectionDecoder (T.IterationTape r depth n) I}
    (fixed : ∀ i, (paths i).MatchesGridWords T v N (M i) (dec.write i))
    (Wd : ℕ) (lam : List (List Bool)) (b : Fin (T.outputBases depth n)) :
    (orbitCompactHead v e fixed Wd lam b).2.length ≤ iterOpsCountBound T.degrees depth := by
  classical
  unfold orbitCompactHead
  split_ifs with hex
  · set j₀ := hex.choose
    set x₀ : Fin (T.outputBases depth n) × BitString r := (b, 0)
    set sel₀ := decodedSelection v fixed j₀
    set resQ := (paths j₀).compileQuantities v e N Wd x₀
    set d₀ := sel₀.extract (laneOrders canonicalOrders) x₀ (decodedBank v fixed j₀ x₀)
    have hdeg_pos : 0 < T.degree + T.degree := by
      unfold BlockTables.degree
      have := Nat.one_le_two_pow (n := T.degrees.headD T.port)
      omega
    have horig : ∀ u, (RecordFamily.original (NumberedPosition n (T.inputLanes r depth))).card u ≤
        T.degree + T.degree := fun u => by
      change Nat.card Unit ≤ T.degree + T.degree
      rw [Nat.card_unique]
      exact hdeg_pos
    let M_bd := max (T.blockRecordFactor ^ depth * (T.degree + T.degree))
      (divisor T.degrees ^ depth)
    have hbund := sel₀.bundle_bounds (laneOrders canonicalOrders) (RecordFamily.original _)
      (AddrOrder.original _) x₀ (decodedBank v fixed j₀ x₀) hdeg_pos horig
      (le_min (le_max_left ..) (le_max_left ..)) (le_min (le_max_right ..) (le_max_right ..))
    have hL_lens := d₀.compileWith_lengths _ (blocksMaxRegCount T)
      (compileBlocksLeafAt_length_le T v e sel₀ (RecordFamily.original _) (AddrOrder.original _)
        x₀ resQ.2) resQ.1
    exact hL_lens.1 ▸ hbund.2.1
  · simp

/-- Every extracted local recipe has hidden width at most `localPadded T depth W0`. -/
theorem selected_recipe_hidden_le {K D : Type} [Field K] [ScalarIndex K] [Fintype D] [DecidableEq D]
    {T : BlockTables K D} [IndexedTables T]
    (v : T.Valid) (e : D ≃ Fin (Fintype.card D))
    {r depth n W0 : ℕ} {L : Level n T.degree (T.inputLanes r depth)} {N : L.Network K}
    {I : Type} {F : I → Level (T.outputBases depth n) T.degree r} {M : (i : I) → (F i).Network K}
    {paths : (i : I) → VertexIteration T r depth L (F i)}
    {dec : SelectionDecoder (T.IterationTape r depth n) I}
    (fixed : ∀ i, (paths i).MatchesGridWords T v N (M i) (dec.write i))
    (bound : ∀ i, TapeFits v e r depth n W0 (dec.write i))
    (hd : T.IterationDecision v r depth L N I F M paths dec)
    (hN : ∀ s a, N.width (shiftNum (T.iterationLaneEmbed r depth s) a) = N.width a)
    (hW : ∀ a, N.width a ≤ W0)
    (i : I) (x : NumberedPosition (T.outputBases depth n) r) :
    ((decodedSelection v fixed i).extract (laneOrders canonicalOrders) x
        (decodedBank v fixed i x)).recipe.hidden ≤ localPadded T depth W0 := by
  let c := compileCeiling T depth W0 W0
  let r₀ := ⌈(c : ℝ) ^ (1 / 10 : ℝ)⌉₊
  have hc_rpow : ((c : ℝ) ^ (1 / 10 : ℝ)) ^ (10 : ℕ) = (c : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg c)]; norm_num
  have hc_le : c ≤ r₀ ^ 10 := by
    have hpow := pow_le_pow_left₀ (by positivity) (Nat.le_ceil ((c : ℝ) ^ (1 / 10 : ℝ))) 10
    rw [hc_rpow] at hpow
    exact_mod_cast hpow
  have hr₀_le : r₀ ^ 10 ≤ 1024 * (c + 1) := by
    have hr1 : (r₀ : ℝ) ≤ 2 * max ((c : ℝ) ^ (1 / 10 : ℝ)) 1 := by
      have := (Nat.ceil_lt_add_one (a := (c : ℝ) ^ (1 / 10 : ℝ)) (by positivity)).le
      have := le_max_left ((c : ℝ) ^ (1 / 10 : ℝ)) 1
      have := le_max_right ((c : ℝ) ^ (1 / 10 : ℝ)) 1
      linarith
    have hmax10 : (max ((c : ℝ) ^ (1 / 10 : ℝ)) 1) ^ (10 : ℕ) ≤ (c : ℝ) + 1 := by
      rcases le_total ((c : ℝ) ^ (1 / 10 : ℝ)) 1 with hle | hle
      · rw [max_eq_right hle, one_pow]; linarith [Nat.cast_nonneg (α := ℝ) c]
      · rw [max_eq_left hle, hc_rpow]; linarith
    have hpow : (r₀ : ℝ) ^ (10 : ℕ) ≤ 1024 * ((c : ℝ) + 1) :=
      (pow_le_pow_left₀ (Nat.cast_nonneg r₀) hr1 10).trans <| by
        rw [mul_pow, show (2 : ℝ) ^ (10 : ℕ) = 1024 by norm_num]
        exact mul_le_mul_of_nonneg_left hmax10 (by positivity)
    exact_mod_cast hpow
  have hdec := decodeCompactRecipe_orbitCompactHead v e fixed bound hd hN hW hc_le
    ((chargedDecoder v e dec bound).read_write i) x (decodedBank v fixed i x)
  rw [← hdec]
  exact (hidden_decodeCompactRecipe_le ..).trans
    (Nat.mul_le_mul (ops_length_orbitCompactHead_le v e fixed W0 (paths i).layouts x.1) hr₀_le)

/-! ### Copy counts in a prepared contraction -/

/-- Upper bound on the total number of map copies at a terminal vertex of a `SelectedShrinks`. -/
@[expose] def shrinksMapCountBound : List ℕ → ℕ
  | [] => 0
  | j :: js => shrinksMapCountBound js + divisor js * (6 * (3 * roleCount j))

/-- Upper bound on the total number of map copies at a terminal vertex of a depth-`k`
`SelectedBlocks`. -/
@[expose] def blocksMapCountBound (js : List ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => blocksMapCountBound js k + divisor js ^ k * (1 + shrinksMapCountBound js)

/-- Uniform upper bound on every prepared claim coordinate at depth `depth` and initial width
`W0`. -/
@[expose] def localCopyBound {K D : Type} [Field K] [Fintype D] [DecidableEq D]
    (T : BlockTables K D) (depth W0 : ℕ) : ℕ :=
  blocksMapCountBound T.degrees depth * (T.fieldGrowth ^ depth * (W0 + 1) + 1)

section CopyCount

variable {V E W F K : Type} [Finite V] [CommSemiring K]
  {src dst : E → V} {src' dst' : F → W}
  {N : WidthNetwork src dst K} {M : WidthNetwork src' dst' K} {place : V → W} {A : W → Type}

private noncomputable def copyCount (eval : PreparedContraction N M place A) (v : W) : ℕ :=
  letI := eval.mapFinite v
  letI := Fintype.ofFinite (eval.Map v)
  ∑ m, (eval.mapParameters v m).copies

private theorem copyCount_rekey {B : W → Type} (eval : PreparedContraction N M place A)
    (embed : ∀ v, A v → B v) (recover : ∀ v, B v → Option (A v)) (v : W) :
    copyCount (eval.rekey embed recover) v = copyCount eval v := by
  classical
  unfold copyCount; simp only [PreparedContraction.rekey]; congr 1

private theorem copyCount_of_isEmpty (eval : PreparedContraction N M place A) (v : W)
    (h : IsEmpty (eval.Map v)) : copyCount eval v = 0 :=
  Finset.sum_eq_zero fun m _ => (h.false m).elim

private theorem copyCount_subst_network {M' : WidthNetwork src' dst' K} (h : M = M')
    (eval : PreparedContraction N M place A) (v : W) :
    copyCount (h ▸ eval : PreparedContraction N M' place A) v = copyCount eval v := by
  subst h; rfl

private theorem copyCount_eq_sum (eval : PreparedContraction N M place A) (v : W)
    (inst : Fintype (eval.Map v)) :
    copyCount eval v = @Finset.sum (eval.Map v) ℕ _ (@Finset.univ (eval.Map v) inst)
      (fun m => (eval.mapParameters v m).copies) :=
  Finset.sum_congr (congrArg (@Finset.univ (eval.Map v)) (Subsingleton.elim _ _)) fun _ _ => rfl

private theorem copyCount_of_unique (eval : PreparedContraction N M place A) (v : W)
    (h : Unique (eval.Map v)) :
    copyCount eval v = (eval.mapParameters v h.default).copies := by
  let := h; rw [copyCount_eq_sum eval v inferInstance]; simp

private theorem copyCount_append_le {U H : Type} [Finite W] {src'' dst'' : H → U}
    {T : WidthNetwork src'' dst'' K} {last : W → U} {B : U → Type}
    (a : PreparedContraction N M place A) (b : PreparedContraction M T last B)
    (earlierKey : ∀ v (mid : {z // last z = v}), A mid.val → B v)
    (decode : ∀ v, B v → Option ((mid : {z // last z = v}) × A mid.val)) (v : U)
    {ub lb fib : ℕ} (hb : copyCount b v ≤ ub)
    (ha : ∀ z : {z // last z = v}, copyCount a z.val ≤ lb)
    (hfib : Nat.card {z // last z = v} = fib) :
    copyCount (a.append b earlierKey decode) v ≤ ub + fib * lb := by
  classical
  let : Fintype (b.Map v) := @Fintype.ofFinite _ (b.mapFinite v)
  let : Fintype {z // last z = v} := Fintype.ofFinite _
  let : ∀ z : {z // last z = v}, Fintype (a.Map z.val) :=
    fun z => @Fintype.ofFinite _ (a.mapFinite z.val)
  have happ : copyCount (a.append b earlierKey decode) v =
      copyCount b v + ∑ z : {z // last z = v}, copyCount a z.val := by
    rw [copyCount_eq_sum (a.append b earlierKey decode) v
      (inferInstanceAs (Fintype (b.Map v ⊕ (z : {z // last z = v}) × a.Map z.val))),
      copyCount_eq_sum b v inferInstance]
    have hsum : (∑ z : {z // last z = v}, copyCount a z.val) =
        ∑ z : {z // last z = v}, ∑ m : a.Map z.val, (a.mapParameters z.val m).copies :=
      Finset.sum_congr rfl fun z _ => copyCount_eq_sum a z.val inferInstance
    rw [hsum]
    change (∑ m : b.Map v ⊕ (z : {z // last z = v}) × a.Map z.val, _) = _
    rw [Fintype.sum_sum_type, Fintype.sum_sigma]; rfl
  calc copyCount (a.append b earlierKey decode) v
      = copyCount b v + ∑ z : {z // last z = v}, copyCount a z.val := happ
    _ ≤ ub + ∑ _z : {z // last z = v}, lb :=
        Nat.add_le_add hb (Finset.sum_le_sum fun z _ => ha z)
    _ = ub + fib * lb := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card, hfib]

end CopyCount

private theorem shrinks_copySum_le {K : Type} [Field K] {S : ShrinkGrid K} {port suffix : ℕ} :
    ∀ {js : List ℕ} {n : ℕ} {A : Level n (2 ^ js.headD port) (laneBits port suffix js)}
      {C : Level (beforeRefresh js n) (2 ^ port) (port + suffix)}
      {hist : ShrinkVertexHistory port suffix js A C} {N : A.Network K} {M : C.Network K}
      {words : PayloadTape (guessRows port suffix js n)}
      (sel : SelectedShrinks S port suffix hist N M words)
      (old : RecordFamily (NumberedPosition n (laneBits port suffix js)))
      (v : NumberedPosition (beforeRefresh js n) (port + suffix)) {W : ℕ},
      (∀ s a, sel.widthAt s a ≤ W) →
      copyCount (sel.prepared old) v ≤ shrinksMapCountBound js * (W + 1)
  | [], _, _, _, .nil .., _, _, _, .nil N words, old, v, W, _ =>
    (copyCount_of_isEmpty _ _ (inferInstanceAs (IsEmpty Empty))).le.trans (Nat.zero_le _)
  | j :: js, _, _, _, .cons sStep rest, N, _, _, .cons term order layout grid stored later, old, v,
      W, hW => by
    classical
    have hW_N : ∀ a, N.width a ≤ W := fun a => by
      have := hW 0 (ShrinkVertexStep.arcNumber _ _ _ a)
      change widthNum N (ShrinkVertexStep.arcNumber _ _ _ a) ≤ W at this
      rwa [widthNum_arcNumber N a] at this
    have hstep_each : ∀ z : {z // rest.place z = v},
        copyCount ((sStep.preparedTerm N term S grid).rekey
          (fun _ => (Sum.inl : sStep.Records _ → (sStep.terminalRecords old).Address _))
          (fun _ => Sum.elim some (fun _ => none))) z.val ≤ 6 * (3 * roleCount j) * (W + 1) := by
      intro z
      rw [copyCount_rekey (sStep.preparedTerm N term S grid)]
      let instM : Fintype (sStep.geometry.LocalMap sStep.layout
          (sStep.outputNumbering.nodes.symm z.val)) :=
        @Fintype.ofFinite _ ((sStep.preparedTerm N term S grid).mapFinite z.val)
      have hcard : Fintype.card (sStep.geometry.LocalMap sStep.layout
          (sStep.outputNumbering.nodes.symm z.val)) ≤ 6 * (3 * roleCount j) := by
        let O := (laneOrders canonicalOrders).shrink sStep z.val
        rw [← Nat.card_eq_fintype_card, Nat.card_congr O.mapOrder, Nat.card_fin]
        exact (sStep.shrinkOrders_bounds z.val O).2.2.1
      rw [copyCount_eq_sum (sStep.preparedTerm N term S grid) z.val instM]
      calc ∑ m : sStep.geometry.LocalMap sStep.layout (sStep.outputNumbering.nodes.symm z.val),
              (sStep.preparedMapParameters N term z.val S grid m).copies
          ≤ ∑ _m : sStep.geometry.LocalMap sStep.layout (sStep.outputNumbering.nodes.symm z.val),
              (W + 1) := Finset.sum_le_sum fun m _ =>
            S.copies_le term.order (sStep.inputNetwork N).width (fun _ => hW_N _) m.motif
        _ = Fintype.card (sStep.geometry.LocalMap sStep.layout
              (sStep.outputNumbering.nodes.symm z.val)) * (W + 1) := by simp [Finset.sum_const]
        _ ≤ 6 * (3 * roleCount j) * (W + 1) := Nat.mul_le_mul_right _ hcard
    exact (copyCount_append_le _ _ _ _ v
      (shrinks_copySum_le later (sStep.terminalRecords old) v fun s a => hW (s + 1) a)
      hstep_each (rest.card_fiber v)).trans_eq (by rw [shrinksMapCountBound]; ring)

private theorem blocks_copySum_le {K D : Type} [Field K] [Fintype D] [DecidableEq D]
    {T : BlockTables K D} {v : T.Valid} {r : ℕ} :
    ∀ {k n : ℕ} {A : Level n T.degree (T.inputLanes r k)}
      {F : Level (T.outputBases k n) T.degree r}
      {history : VertexIteration T r k A F} {input : A.Network K} {output : F.Network K}
      {tape : T.IterationTape r k n}
      (sel : SelectedBlocks v r history input output tape)
      (old : RecordFamily (NumberedPosition n (T.inputLanes r k)))
      (x : NumberedPosition (T.outputBases k n) r) {W0 : ℕ},
      (∀ a, input.width a ≤ W0) →
      copyCount (sel.prepared old) x ≤
        blocksMapCountBound T.degrees k * (T.fieldGrowth ^ k * (W0 + 1) + 1)
  | 0, _, _, _, .nil _, _, _, _, .nil N tape, old, x, W0, _ =>
    (copyCount_of_isEmpty _ _ (inferInstanceAs (IsEmpty Empty))).le.trans (Nat.zero_le _)
  | k + 1, _, _, _, .cons block rest, input, _, _,
      .cons (mid := mid) choice words shrinking later, old, x, W0, hW => by
    classical
    set W1 := T.fieldGrowth * (W0 + 1)
    set Wmax := T.fieldGrowth ^ (k + 1) * (W0 + 1)
    have hW_sh : ∀ s a, shrinking.widthAt s a ≤ Wmax := fun s a =>
      (SelectedBlocks.cons choice words shrinking later).widthAt_le hW 0 s a
    have hW1_pos : 0 < W1 := Nat.mul_pos (by unfold BlockTables.fieldGrowth; positivity)
      (Nat.succ_pos W0)
    have ih := blocks_copySum_le later (block.terminalRecords old) x (W0 := W1 - 1)
      (fun a => by have := choice.growth W0 hW a; omega)
    rw [show T.fieldGrowth ^ k * (W1 - 1 + 1) = Wmax by
      rw [Nat.sub_add_cancel hW1_pos]; dsimp only [W1, Wmax]; ring] at ih
    have hblock_each : ∀ z : {z // rest.place z = x},
        copyCount (choice.prepared shrinking old) z.val ≤
          (1 + shrinksMapCountBound T.degrees) * (Wmax + 1) := by
      intro z
      cases block with
      | mk middle shrink restored =>
        cases restored
        rw [show copyCount (choice.prepared shrinking old) z.val =
            copyCount (BlockVertexHistory.preparedFromSelection ⟨middle, shrink, rfl⟩
              old choice.term shrinking) z.val from
          copyCount_subst_network (eq_of_heq choice.output).symm _ z.val]
        have href_copy :
            copyCount (BlockVertexHistory.refreshEvaluator ⟨middle, shrink, rfl⟩
              old choice.middle choice.term) z.val ≤ Wmax + 1 := by
          rw [show copyCount (BlockVertexHistory.refreshEvaluator ⟨middle, shrink, rfl⟩
              old choice.middle choice.term) z.val =
            copyCount (RefreshNumbering.preparedTerm (L := middle) (N := choice.middle)
              (ports := T.graph) (hn := v.portOrder) (nl := v.loopless) (slots := T.slots)
              choice.term) z.val from copyCount_rekey ..]
          set here := (RefreshNumbering.output middle T.graph v.portOrder v.loopless
            T.slots).nodes.symm z.val
          have hmax : Finset.univ.sup
              ((RefreshNumbering.plan middle choice.middle).blockWidth here.1) ≤ Wmax :=
            Finset.sup_le fun a _ => by
              rw [RefreshNumbering.blockWidth_eq_planTieArc]
              have hwa := hW_sh T.degrees.length (ShrinkVertexStep.arcNumber _ _ _
                (RefreshNumbering.planTieArc middle here.1 a))
              rwa [(SelectedShrinks.widthAt_length shrinking _).trans
                (widthNum_arcNumber choice.middle _)] at hwa
          have hdiv := Nat.div_le_self (Finset.univ.sup
              ((RefreshNumbering.plan middle choice.middle).blockWidth here.1))
            (T.power * T.resolution)
          exact (copyCount_of_unique _ _ (inferInstanceAs (Unique Unit))).trans_le
            ((choice.indexed.copies_eq here.1).symm.trans_le (by
              dsimp only [WireEnergyGrid.copies]; omega))
        exact (copyCount_append_le _ _ _ _ z.val href_copy
          (fun y => shrinks_copySum_le shrinking old y.val hW_sh)
          (VertexPlacement.card_equiv _ z.val)).trans_eq (by ring)
    exact (copyCount_append_le _ _ _ _ x ih hblock_each (rest.card_fiber x)).trans_eq
      (by rw [blocksMapCountBound]; ring)

/-- Every prepared claim coordinate of a decoded summand is bounded by `localCopyBound T depth
W0`. -/
theorem selected_claim_le {K D : Type} [Field K] [ScalarIndex K] [Fintype D] [DecidableEq D]
    {T : BlockTables K D} [IndexedTables T]
    (v : T.Valid) {r depth n W0 : ℕ}
    {L : Level n T.degree (T.inputLanes r depth)} {N : L.Network K}
    {I : Type} {F : I → Level (T.outputBases depth n) T.degree r} {M : (i : I) → (F i).Network K}
    {paths : (i : I) → VertexIteration T r depth L (F i)}
    {dec : SelectionDecoder (T.IterationTape r depth n) I}
    (fixed : ∀ i, (paths i).MatchesGridWords T v N (M i) (dec.write i))
    (hW : ∀ a, N.width a ≤ W0)
    (i : I) (x : NumberedPosition (T.outputBases depth n) r)
    (z : ((decodedSelection v fixed i).prepared (RecordFamily.original _)).Hidden x)
    (bits : (e : Arc (T.outputBases depth n) T.degree r) → BitString ((M i).width e))
    (c' : Fin (ScalarIndex.size K)) :
    ((decodedSelection v fixed i).prepared (RecordFamily.original _)).claim x
        (decodedBank v fixed i x) z bits c' ≤ localCopyBound T depth W0 :=
  (PreparedContraction.claim_le_copyCount _ x _ z bits c').trans
    (blocks_copySum_le (decodedSelection v fixed i) (RecordFamily.original _) x hW)

end Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob

end
