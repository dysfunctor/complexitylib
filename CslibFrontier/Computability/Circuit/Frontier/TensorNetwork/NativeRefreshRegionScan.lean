/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryRefreshRegionMaximum
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.ExactLog
import CslibFrontier.Computability.WordRAM.ExactNotation
import CslibFrontier.Computability.WordRAM.PreservesMask
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-!
# Scan the old numbered wires for refresh region maxima

A physical row of the old graph supplies a width and a numbered route.
The scan folds the width into both incident maxima with two fixed-cost visits.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.RefreshNumbering.NativeRegionScan

open WordRAM ShrinkVertexStep NativeIndexedPayload

/-- Physical bases of the two incoming numbered tapes and the fresh maximum tape. -/
structure Arrays where
  width : ℕ
  route : ℕ
  maxima : ℕ

/-- The immutable graph tapes lie below the maximum tape. -/
structure Layout (T : Arrays) (arcs : ℕ) : Prop where
  width : T.width + arcs ≤ T.maxima
  route : T.route + arcs ≤ T.maxima

private abbrev cursor : Fin 15 := 0
private abbrev stop : Fin 15 := 1
private abbrev widths : Fin 15 := 2
private abbrev routes : Fin 15 := 3
private abbrev output : Fin 15 := 4
private abbrev ports : Fin 15 := 5
private abbrev suffixes : Fin 15 := 6
private abbrev one : Fin 15 := 7
private abbrev ptr : Fin 15 := 8
private abbrev widthWord : Fin 15 := 9
private abbrev arrivalWord : Fin 15 := 10
private abbrev scaled : Fin 15 := 11
private abbrev suffixWord : Fin 15 := 12
private abbrev region : Fin 15 := 13
private abbrev previous : Fin 15 := 14

private def readRow : Code .exact 15 := ram_exact[
  ptr ← widths + cursor; widthWord ← *ptr; ptr ← routes + cursor; arrivalWord ← *ptr]

private def readCounter (word : Fin 15) : Code .exact 15 := ram_exact[
  scaled ← word / ports; suffixWord ← scaled % suffixes;
  region ← scaled / suffixes; region ← region / ports;
  region ← region * suffixes; region ← region + suffixWord;
  ptr ← output + region; previous ← *ptr]

private def bump (word : Fin 15) : Code .exact 15 :=
  .seq (readCounter word) (.seq (ExactLog.maxCode previous previous widthWord)
    (.op (.store ptr previous)))

private def visit : Code .exact 15 :=
  .seq readRow (.seq (bump cursor) (.seq (bump arrivalWord)
    (.op (.exactBin .add cursor cursor one))))

/-- The same bounded register bank scans both endpoint orientations. -/
def code : Code .exact 15 := .loop (.lt cursor stop) visit

/-- The scan starts at row zero on the old numbered tapes. -/
@[expose] def initial (T : Arrays) (n p r : ℕ) (mem : ℕ → ℕ) : Data 15 :=
  ⟨![0, n * 2 ^ p * 2 ^ (p + r), T.width, T.route, T.maxima, 2 ^ p, 2 ^ r, 1,
    0, 0, 0, 0, 0, 0, 0], mem⟩

/-- Update one region accumulator with the current width. -/
private def changeMax (mem : ℕ → ℕ) (address width : ℕ) : ℕ → ℕ :=
  Function.update mem address (max (mem address) width)

private theorem changeMax_at (mem : ℕ → ℕ) (a b width : ℕ) :
    changeMax mem a width b = max (mem b) (if a = b then width else 0) := by
  by_cases h : a = b
  · subst a
    simp [changeMax]
  · simp [changeMax, h, Ne.symm h]

private theorem bump_exec {w n p r : ℕ} {word : Fin 15} (x : Data 15)
    (base : ℕ) (hword : x.regs word < n * 2 ^ p * 2 ^ (p + r))
    (atBase : x.regs output = base) (atP : x.regs ports = 2 ^ p)
    (atR : x.regs suffixes = 2 ^ r) (room : Fits w (base + n * 2 ^ r))
    (wordRoom : Fits w (x.regs word)) :
    ∃ y, ExecWithin w (bump word) x y 12 ∧
      y.mem = changeMax x.mem (base + regionWord p r (x.regs word)) (x.regs widthWord) := by
  let a := x.regs word
  let d := 2 ^ p
  let h := 2 ^ r
  let pos := a / d
  let off := regionWord p r a
  let address := base + off
  have dPos : d ≠ 0 := Nat.ne_of_gt (Nat.two_pow_pos _)
  have hPos : h ≠ 0 := Nat.ne_of_gt (Nat.two_pow_pos _)
  have loc : off < n * 2 ^ r := regionWord_lt hword
  have addrFit : Fits w address := room.of_le (Nat.add_le_add_left loc.le _)
  have posFit : Fits w pos := wordRoom.of_le (Nat.div_le_self ..)
  have modFit : Fits w (pos % h) := posFit.of_le (Nat.mod_le ..)
  have divFit : Fits w (pos / h) := posFit.of_le (Nat.div_le_self ..)
  have baseFit : Fits w (pos / h / d) := divFit.of_le (Nat.div_le_self ..)
  have offFit : Fits w off := addrFit.of_le (Nat.le_add_left ..)
  have mulFit : Fits w (pos / h / d * h) := offFit.of_le (Nat.le_add_right ..)
  have pos_eq : x.regs word / 2 ^ p = pos := rfl
  wram_exec [bump, readCounter, atBase, atP, atR, pos_eq, dPos, hPos, posFit, modFit,
    divFit, baseFit, mulFit, d, h, off, address, regionWord, offFit, addrFit]
  · refine WP.of_execWithin (ExactLog.maxCode_exec _ _ _ _).within ?_
    wram_exec
    rfl
  · exact offFit
  · exact addrFit

private def contribution (T : Arrays) (p r : ℕ) (mem : ℕ → ℕ) (i k : ℕ) : ℕ :=
  if regionWord p r i = k ∨ regionWord p r (mem (T.route + i)) = k then mem (T.width + i) else 0

private def prefixMax (T : Arrays) (p r : ℕ) (mem : ℕ → ℕ) (i k : ℕ) : ℕ :=
  (Finset.range i).sup (fun j => contribution T p r mem j k)

private theorem prefixMax_succ (T : Arrays) (p r : ℕ) (mem : ℕ → ℕ) (i k : ℕ) :
    prefixMax T p r mem (i + 1) k = max (prefixMax T p r mem i k) (contribution T p r mem i k) := by
  rw [prefixMax, Finset.range_add_one, Finset.sup_insert]
  exact max_comm ..

variable {n p r : ℕ} {K : Type} {L : Level n (2 ^ p) (p + r)} {N : L.Network K}

private theorem prefixMax_exact (T : Arrays) (mem : ℕ → ℕ)
    (widths : ∀ e, mem (T.width + (arcNumber _ _ _ e).val) = N.width e)
    (routes : ∀ e, mem (T.route + (arcNumber _ _ _ e).val) = (arcNumber _ _ _ (L.route e)).val)
    (x : Fin n × BitString r) :
    prefixMax T p r mem (n * 2 ^ p * 2 ^ (p + r)) (regionIndex n r x).val =
      Finset.univ.sup ((plan L N).blockWidth x) := by
  classical
  let ord := arcNumber n (2 ^ p) (p + r)
  have number (e : Arc n (2 ^ p) (p + r)) :
      regionWord p r (ord e).val = (regionIndex n r (sourceRegion e)).val := by
    rw [regionWord_arc]
    obtain ⟨v, g⟩ := sourceRegion e
    exact (regionIndex_val v g).symm
  have touch (e : Arc n (2 ^ p) (p + r)) :
      contribution T p r mem (ord e).val (regionIndex n r x).val = incidentWidth L N x e := by
    have names (y : Fin n × BitString r) :
        (regionIndex n r y).val = (regionIndex n r x).val ↔ y = x :=
      ⟨fun h => (regionIndex n r).injective (Fin.ext h),
        fun h => congrArg (fun region => (regionIndex n r region).val) h⟩
    have hr : mem (T.route + (ord e).val) = (ord (L.route e)).val := routes e
    have hw : mem (T.width + (ord e).val) = N.width e := widths e
    simp only [contribution, incidentWidth, hr, hw, number, names]
  have image : Finset.univ.image (fun e => (ord e).val) =
      Finset.range (n * 2 ^ p * 2 ^ (p + r)) := by
    ext j
    rw [Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨e, _, rfl⟩
      exact (ord e).isLt
    · intro h
      exact ⟨ord.symm ⟨j, h⟩, Finset.mem_univ _, congrArg Fin.val (ord.apply_symm_apply _)⟩
  rw [← incidentWidth_sup L N, prefixMax, ← image, Finset.sup_image]
  exact Finset.sup_congr rfl (fun e _ => touch e)

/-- Read the actual numbered graph once, accumulating its exact refresh region maxima. -/
theorem exec {w : ℕ} (T : Arrays) (mem : ℕ → ℕ)
    (oldWidths : ∀ e, mem (T.width + (arcNumber _ _ _ e).val) = N.width e)
    (oldRoutes : ∀ e, mem (T.route + (arcNumber _ _ _ e).val) = (arcNumber _ _ _ (L.route e)).val)
    (layout : Layout T (n * 2 ^ p * 2 ^ (p + r))) (room : Fits w (T.maxima + n * 2 ^ r))
    (zero : ∀ k < n * 2 ^ r, mem (T.maxima + k) = 0) :
    ∃ y, ExecWithin w code (initial T n p r mem) y (31 * (n * 2 ^ p * 2 ^ (p + r)) + 2) ∧
      (∀ v g, y.mem (T.maxima + regionNumber v g) =
        Finset.univ.sup ((plan L N).blockWidth (v, g))) ∧
      ∀ a, a < T.maxima ∨ T.maxima + n * 2 ^ r ≤ a → y.mem a = mem a := by
  let arcs := n * 2 ^ p * 2 ^ (p + r)
  let blocks := n * 2 ^ r
  let x := initial T n p r mem
  let C (z : Data 15) := ∀ k : Fin 15, 1 ≤ k.val ∧ k.val ≤ 7 → z.regs k = x.regs k
  let I (j : ℕ) (z : Data 15) := C z ∧
    (∀ k < blocks, z.mem (T.maxima + k) = prefixMax T p r mem j k) ∧
    ∀ a, a < T.maxima ∨ T.maxima + blocks ≤ a → z.mem a = mem a
  have start : I (x.regs cursor) x := by
    refine ⟨fun _ _ => rfl, fun k hk => ?_, fun _ _ => rfl⟩
    simpa [x, initial, prefixMax] using zero k hk
  have visitRun (z : Data 15) (valid : I (z.regs cursor) z) (go : z.regs cursor < arcs) :
      ∃ y, ExecWithin w visit z y 29 ∧ I (z.regs cursor + 1) y ∧
        y.regs cursor = z.regs cursor + 1 := by
    obtain ⟨stable, entries, frame⟩ := valid
    have arg (k : Fin 15) (hk : 1 ≤ k.val ∧ k.val ≤ 7 := by decide) := stable k hk
    let i : Fin arcs := ⟨z.regs cursor, go⟩
    let ord := arcNumber n (2 ^ p) (p + r)
    let target := mem (T.route + i)
    let width := mem (T.width + i)
    have row : z.regs cursor = i.val := rfl
    have isLt := i.isLt
    have targetLt : target < arcs := by
      have read := oldRoutes (ord.symm i)
      rw [ord.apply_symm_apply] at read
      change mem (T.route + i.val) < arcs
      rw [read]
      exact (ord (L.route (ord.symm i))).isLt
    have belowW : T.width + i.val < T.maxima := by have := layout.width; omega
    have belowR : T.route + i.val < T.maxima := by have := layout.route; omega
    have fitW := room.of_le (by omega : T.width + i.val ≤ T.maxima + blocks)
    have fitR := room.of_le (by omega : T.route + i.val ≤ T.maxima + blocks)
    have fitI := room.of_le (by omega : i.val ≤ T.maxima + blocks)
    have arcs_le : arcs ≤ T.maxima := (Nat.le_add_left ..).trans layout.route
    have fitTarget := room.of_le (by omega : target ≤ T.maxima + blocks)
    have fitNext := room.of_le (by omega : i.val + 1 ≤ T.maxima + blocks)
    have atW : z.regs widths = T.width := arg widths
    have atR : z.regs routes = T.route := arg routes
    have readW : z.mem (T.width + i.val) = width := frame _ (.inl belowW)
    have readR : z.mem (T.route + i.val) = target := frame _ (.inl belowR)
    obtain ⟨a, raw, aMem, aWidth, aTarget⟩ : ∃ a, ExecWithin w readRow z a 4 ∧
        a.mem = z.mem ∧ a.regs widthWord = width ∧ a.regs arrivalWord = target := by
      wram_exec [readRow, row, atW, atR, readW, readR, fitW, fitR]
      exact ⟨rfl, rfl, rfl⟩
    have aStable (k : Fin 15) (hk : k.val ≤ 7 := by decide) : a.regs k = z.regs k :=
      raw.regs_eq (Code.preserves_of_preservesAllPred (P := fun k => k.val ≤ 7) (by decide) k hk)
    have aRow : a.regs cursor = i.val := (aStable cursor).trans row
    have aBase : a.regs output = T.maxima := (aStable output).trans (arg output)
    have aPorts : a.regs ports = 2 ^ p := (aStable ports).trans (arg ports)
    have aSuffixes : a.regs suffixes = 2 ^ r := (aStable suffixes).trans (arg suffixes)
    obtain ⟨b, outRun, bMem⟩ := bump_exec (word := cursor) a T.maxima
      (aRow.symm ▸ isLt) aBase aPorts aSuffixes room (aRow.symm ▸ fitI)
    have bStable (k : Fin 15) (hk : k.val ≤ 7 ∨ k = widthWord ∨ k = arrivalWord := by decide) :
        b.regs k = a.regs k :=
      outRun.regs_eq (Code.preserves_of_preservesAllPred
        (P := fun k => k.val ≤ 7 ∨ k = widthWord ∨ k = arrivalWord) (by decide) k hk)
    have bTarget := (bStable arrivalWord).trans aTarget
    obtain ⟨c, inRun, cMem⟩ := bump_exec (word := arrivalWord) b T.maxima
      (bTarget.symm ▸ targetLt) ((bStable output).trans aBase) ((bStable ports).trans aPorts)
      ((bStable suffixes).trans aSuffixes) room (bTarget.symm ▸ fitTarget)
    have cStable (k : Fin 15) (hk : k.val ≤ 7 := by decide) : c.regs k = b.regs k :=
      inRun.regs_eq (Code.preserves_of_preservesAllPred (P := fun k => k.val ≤ 7) (by decide) k hk)
    have cRow := (cStable cursor).trans ((bStable cursor).trans aRow)
    have cOne : c.regs one = 1 := (cStable one).trans
      ((bStable one).trans ((aStable one).trans (arg one)))
    obtain ⟨y, next, yRow, yMem⟩ :
        ∃ y, ExecWithin w (.op (.exactBin .add cursor cursor one)) c y 1 ∧
          y.regs cursor = i.val + 1 ∧ y.mem = c.mem := by
      wram_exec [cRow, cOne, fitNext]
      exact ⟨rfl, rfl⟩
    have run : ExecWithin w visit z y 29 := raw.seq (outRun.seq (inRun.seq next))
    let s := regionWord p r i.val
    let t := regionWord p r target
    have sLt : s < blocks := regionWord_lt isLt
    have tLt : t < blocks := regionWord_lt targetLt
    have saved : y.mem = changeMax (changeMax z.mem (T.maxima + s) width) (T.maxima + t) width := by
      rw [yMem, cMem, bMem, aMem, aRow, aWidth, bTarget, bStable widthWord, aWidth]
    refine ⟨y, run, ⟨?_, ?_, ?_⟩, yRow⟩
    · intro k hk
      exact (run.regs_eq (Code.preserves_of_preservesAllPred
        (P := fun k => 1 ≤ k.val ∧ k.val ≤ 7) (by decide) k hk)).trans (stable k hk)
    · intro k hk
      rw [prefixMax_succ, saved, changeMax_at, changeMax_at, entries k hk, row]
      change max (max (prefixMax T p r mem i k) (if T.maxima + s = T.maxima + k then width else 0))
        (if T.maxima + t = T.maxima + k then width else 0) =
          max (prefixMax T p r mem i k) (if s = k ∨ t = k then width else 0)
      by_cases hs : s = k <;> by_cases ht : t = k <;>
        simp [hs, ht]
    · intro a out
      rw [saved, changeMax, changeMax, Function.update_of_ne (by omega : a ≠ T.maxima + t),
        Function.update_of_ne (by omega : a ≠ T.maxima + s)]
      exact frame a out
  obtain ⟨y, run, ⟨_, entries, frame⟩, _⟩ :=
    ExecWithin.loop_count (N := arcs) (index := cursor) (limit := stop) (x := x) I
      (fun _ hz => hz.1 stop (by decide)) visitRun (Nat.zero_le _) start
  refine ⟨y, ?_, ?_, frame⟩
  · change ExecWithin w (.loop (.lt cursor stop) visit) x y _
    simpa only [show x.regs cursor = 0 from rfl, Nat.sub_zero, Nat.mul_comm arcs] using run
  · intro v g
    rw [← regionIndex_val, entries _ (regionIndex n r (v, g)).isLt]
    exact prefixMax_exact T mem oldWidths oldRoutes (v, g)

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.RefreshNumbering.NativeRegionScan
