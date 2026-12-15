/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryIterationPrivateCharge
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeScheduledFiberGather
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryIterationPrivateCharge
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryIterationOwnerSchedule
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinarySelectedFiberCharge
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeOwnerSchedule

/-!
# The shrinking gather visits of exactly the charged weighted history

A visit retains the actual selected term, grid, physical placement row base
and suffix. Its private bit extent is the exact length used by the gather,
and every returned visit identifies a suffix of the computed mask arena.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.NativeOwnerSchedule

open Geometry SixPartyLayout ShrinkVertexStep BlockTables WordRAM

variable {K : Type} [Field K]

/-- The canonical order and admitted payload entries determine both the term and its grid. -/
theorem grid_term_eq {S : ShrinkGrid K} {n j r out : ℕ}
    {A : Level n (2 ^ j) (shrinkBits j r)} {B : Level (n * 2 ^ tagBits (2 ^ j)) out r}
    {step : ShrinkVertexStep A B} {N : A.Network K}
    {a b : step.geometry.PackedTerm (step.inputNetwork N) step.layout out
      (cyclicTag (tagNumbers (tagBits (2 ^ j))))}
    (ga : S.SelectedGridTerm (step.inputNetwork N) a)
    (gb : S.SelectedGridTerm (step.inputNetwork N) b)
    (ord : a.order = b.order)
    (words : ∀ m e, ((ga.choice m).val e).val = ((gb.choice m).val e).val) :
    a = b ∧ HEq ga gb := by
  cases a with
  | mk oa wa _ fa =>
    cases b with
    | mk ob wb _ fb =>
      change oa = ob at ord
      subst ob
      cases ga with
      | mk da dha fta ca hwa hea =>
        cases gb with
        | mk db dhb ftb cb hwb heb =>
          have dirs : da = db := funext fun m => funext fun e =>
            Fin.ext ((dha m e).trans (dhb m e).symm)
          subst db
          have choices : ca = cb := funext fun m => Subtype.ext
            (funext fun e => Fin.ext (words m e))
          subst cb
          have widths : wa = wb := funext fun m => (hwa m).trans (hwb m).symm
          subst wb
          have entries : fa = fb := by
            funext m p x fields
            exact (hea m p x fields).trans (heb m p x fields).symm
          subst fb
          exact ⟨rfl, HEq.rfl⟩

/-- A fixed admission tape identifies every nested shrinking term and grid. -/
theorem SelectedShrinks.unique {S : ShrinkGrid K} {port suffix n : ℕ} {js : List ℕ}
    {A : Level n (2 ^ js.headD port) (laneBits port suffix js)}
    {C : Level (beforeRefresh js n) (2 ^ port) (port + suffix)}
    {hist : ShrinkVertexHistory port suffix js A C} {N : A.Network K} {M : C.Network K}
    {words : PayloadTape (guessRows port suffix js n)}
    (a b : SelectedShrinks S port suffix hist N M words) : a = b := by
  induction a with
  | nil => cases b; rfl
  | @cons n j js A B C step rest N M words term order layout grid stored later ih =>
    cases b with
    | cons term' order' layout' grid' stored' later' =>
      obtain ⟨eq, grids⟩ := grid_term_eq grid grid' (order.trans order'.symm) fun m e => by
        obtain ⟨i, rfl⟩ := step.motifAt.surjective m
        exact (stored i e).trans (stored' i e).symm
      subst term'
      cases eq_of_heq grids
      cases ih later'
      rfl

/-- The concrete data of a shrinking gather, including its actual recursive continuation. -/
structure ShrinkVisit (S : ShrinkGrid K) (final : ℕ) where
  nodes : ℕ
  degreeBits : ℕ
  lanes : ℕ
  degreeOut : ℕ
  parent : Level nodes (2 ^ degreeBits) (shrinkBits degreeBits lanes)
  child : Level (nodes * 2 ^ tagBits (2 ^ degreeBits)) degreeOut lanes
  step : ShrinkVertexStep parent child
  network : parent.Network K
  term : step.geometry.PackedTerm (step.inputNetwork network) step.layout degreeOut
    (cyclicTag (tagNumbers (tagBits (2 ^ degreeBits))))
  grid : S.SelectedGridTerm (step.inputNetwork network) term
  canonical : term.order = relativeBundleOrder step.geometry
  ownerRows : ℕ
  after : Path ((nodes * 2 ^ tagBits (2 ^ degreeBits)) * 2 ^ lanes) final

namespace ShrinkVisit

variable {S : ShrinkGrid K} {final : ℕ}

/-- The visit's own numbered shrinking step followed by its actual tail. -/
def path (visit : ShrinkVisit S final) : Path (visit.nodes *
    2 ^ shrinkBits visit.degreeBits visit.lanes) final :=
  .cons (.shrink visit.step visit.ownerRows) visit.after

/-- Public number of numbered child sites whose gathered rows can belong to this visit. -/
def sites (visit : ShrinkVisit S final) : ℕ :=
  (visit.nodes * 2 ^ tagBits (2 ^ visit.degreeBits)) * 2 ^ visit.lanes

/-- One guessed compact tape serves the whole contributing owner fiber at a visit. -/
noncomputable def privateBits (visit : ShrinkVisit S final) (v : Fin final) : ℕ :=
  (visit.step.fiberOldTape visit.network (visit.after.owns v)).extent +
    (visit.step.fiberAbsorbedTape visit.network visit.term (visit.after.owns v)).extent

end ShrinkVisit

/-- Enumerate the selected shrinking visits in forward physical order. -/
def SelectedShrinks.visits (S : ShrinkGrid K) {port suffix final : ℕ} :
    {js : List ℕ} → {n : ℕ} →
    {A : Level n (2 ^ js.headD port) (laneBits port suffix js)} →
    {C : Level (beforeRefresh js n) (2 ^ port) (port + suffix)} →
    {hist : ShrinkVertexHistory port suffix js A C} → {N : A.Network K} → {M : C.Network K} →
    {words : PayloadTape (guessRows port suffix js n)} →
    SelectedShrinks S port suffix hist N M words →
    (ℕ → ℕ) → ℕ → Path (beforeRefresh js n * 2 ^ (port + suffix)) final →
    List (ShrinkVisit S final)
  | [], _, _, _, _, _, _, _, .nil .., _, _, _ => []
  | j :: js, n, A, _, _, N, _, _, .cons (B := child) (step := step) (rest := tail)
      term order _ grid _ later, rows, offset, next =>
    ⟨n, j, laneBits port suffix js, 2 ^ js.headD port, A, child, step, N, term, grid,
      order, rows offset, prependShrinking tail rows (offset + 1) next⟩ ::
      visits S later rows (offset + 1) next
termination_by structural selection => selection

/-- Every enumerated gather belongs to the same numbered path that wrote the masks. -/
theorem SelectedShrinks.visits_suffix (S : ShrinkGrid K) {port suffix final : ℕ}
    {js : List ℕ} {n : ℕ}
    {A : Level n (2 ^ js.headD port) (laneBits port suffix js)}
    {C : Level (beforeRefresh js n) (2 ^ port) (port + suffix)}
    {hist : ShrinkVertexHistory port suffix js A C} {N : A.Network K} {M : C.Network K}
    {words : PayloadTape (guessRows port suffix js n)}
    (selection : SelectedShrinks S port suffix hist N M words)
    (rows : ℕ → ℕ) (offset : ℕ) (next : Path (beforeRefresh js n * 2 ^ (port + suffix)) final) :
    ∀ visit ∈ selection.visits S rows offset next, visit.path.Suffix
      (prependShrinking hist rows offset next) := by
  induction selection generalizing offset with
  | nil => exact fun _ member => False.elim (List.not_mem_nil member)
  | cons _ _ _ _ _ _ ih =>
    erw [SelectedShrinks.visits]
    intro visit member
    rcases List.mem_cons.mp member with rfl | inTail
    · exact .here
    · exact .earlier _ (ih (offset + 1) next visit inTail)

/-- The per-visit tape lengths sum to the exact shrinking charge. -/
theorem SelectedShrinks.visits_privateBits (S : ShrinkGrid K) {port suffix final : ℕ}
    {js : List ℕ} {n : ℕ}
    {A : Level n (2 ^ js.headD port) (laneBits port suffix js)}
    {C : Level (beforeRefresh js n) (2 ^ port) (port + suffix)}
    {hist : ShrinkVertexHistory port suffix js A C} {N : A.Network K} {M : C.Network K}
    {words : PayloadTape (guessRows port suffix js n)}
    (selection : SelectedShrinks S port suffix hist N M words)
    (rows : ℕ → ℕ) (offset : ℕ) (next : Path (beforeRefresh js n * 2 ^ (port + suffix)) final)
    (v : Fin final) :
    ((selection.visits S rows offset next).map (·.privateBits v)).sum =
      selection.privateBits S rows offset next v := by
  induction selection generalizing offset with
  | nil => rfl
  | cons _ _ _ _ _ _ ih =>
    erw [SelectedShrinks.visits, List.map_cons, List.sum_cons, ih (offset + 1) next]
    rfl

/-- Each selected step contributes one visit. Its full child ordinal range fits in the
mask storage of the corresponding old level. -/
theorem SelectedShrinks.visit_bounds (S : ShrinkGrid K) {port suffix final : ℕ}
    {js : List ℕ} {n : ℕ}
    {A : Level n (2 ^ js.headD port) (laneBits port suffix js)}
    {C : Level (beforeRefresh js n) (2 ^ port) (port + suffix)}
    {hist : ShrinkVertexHistory port suffix js A C} {N : A.Network K} {M : C.Network K}
    {words : PayloadTape (guessRows port suffix js n)}
    (selection : SelectedShrinks S port suffix hist N M words)
    (rows : ℕ → ℕ) (offset : ℕ) (next : Path (beforeRefresh js n * 2 ^ (port + suffix)) final) :
    let visits := selection.visits S rows offset next
    visits.length = js.length ∧
      (visits.map ShrinkVisit.sites).sum + next.space ≤
        (prependShrinking hist rows offset next).space := by
  induction selection generalizing offset with
  | nil =>
    refine ⟨rfl, ?_⟩
    simpa only [SelectedShrinks.visits, prependShrinking, List.map_nil, List.sum_nil, Nat.zero_add]
      using! Nat.le_refl next.space
  | @cons n j js _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih =>
    obtain ⟨count, bound⟩ := ih (offset + 1) next
    dsimp only
    erw [SelectedShrinks.visits, List.length_cons, List.map_cons, List.sum_cons]
    refine ⟨congrArg Nat.succ count, ?_⟩
    rw [Nat.add_assoc]
    exact (Nat.add_le_add (shrink_positions_le n j (laneBits port suffix js)) bound).trans_eq
      (Nat.add_comm ..)

variable {D : Type} [Fintype D] [DecidableEq D] {B : BlockTables K D}

/-- The exact private charge yields the chronological shrinking list and public row capacity.
The remaining guessed bits are the refresh half-wire widths. -/
theorem exact_private_visit_bounds (valid : B.Valid) {r n t : ℕ}
    {L : Level n B.degree (B.inputLanes r t)} {F : Level (B.outputBases t n) B.degree r}
    (hist : VertexIteration B r t L F) (N : L.Network K) (M : F.Network K)
    (tape : B.IterationTape r t n) (v : Fin (B.outputBases t n * 2 ^ r))
    (rows : ℕ → ℕ) (offset bits : ℕ)
    (checked : ExactPrivateBits valid r rows hist N M tape v offset bits) :
    ∃ visits : List (ShrinkVisit B.grid (B.outputBases t n * 2 ^ r)),
      (∀ visit ∈ visits, visit.path.Suffix (iteration hist rows offset)) ∧
      (∃ refreshBits, (visits.map (·.privateBits v)).sum + refreshBits = bits) ∧
      visits.length = t * B.degrees.length ∧
      (visits.map ShrinkVisit.sites).sum ≤ (iteration hist rows offset).space := by
  induction hist generalizing offset bits with
  | nil =>
    exact ⟨[], fun _ h => (List.not_mem_nil h).elim, ⟨0, checked.2.symm⟩,
      (Nat.zero_mul _).symm, Nat.zero_le _⟩
  | @cons t n L A F hn nl block rest ih =>
    change Fin (B.outputBases t (B.nextBases n) * 2 ^ r) at v
    obtain ⟨mid, choice, head, shrink, tailBits, tailExact, eq⟩ := checked
    let after := iteration rest rows (offset + B.degrees.length)
    let ref := Step.refresh block.middle B.graph valid.portOrder valid.loopless B.slots
    let next := Path.cons ref after
    let first := shrink.visits B.grid rows offset next
    obtain ⟨later, visitProof, ⟨refreshBits, charged⟩, laterLength, laterSites⟩ :=
      ih mid M tape.2 v (offset + B.degrees.length) tailBits tailExact
    obtain ⟨firstLength, firstSites⟩ :=
      shrink.visit_bounds B.grid rows offset next
    let rbits := refreshPrivateBits block.middle choice.middle B.graph valid.portOrder
      valid.loopless B.slots after v
    refine ⟨first ++ later, ?_, ⟨rbits + refreshBits, ?_⟩, ?_, ?_⟩
    · intro visit mem
      rcases List.mem_append.mp mem with early | late
      · exact shrink.visits_suffix B.grid rows offset next visit early
      · exact (visitProof visit late).trans (iteration_tail_suffix block rest rows offset)
    · erw [List.map_append, List.sum_append]
      have firstBits := shrink.visits_privateBits B.grid rows offset next v
      erw [show (first.map (·.privateBits v)).sum = _ from firstBits, eq, ← charged]
      dsimp only [rbits, next, after, ref]
      ac_rfl
    · erw [List.length_append, show first.length = _ from firstLength, laterLength, Nat.succ_mul]
      exact Nat.add_comm ..
    · erw [List.map_append, List.sum_append]
      have continuation : after.space ≤ next.space := Nat.le_add_right _ _
      exact (Nat.add_le_add_left (laterSites.trans continuation) _).trans firstSites

/-- Obtain the weighted history's chronological shrinking visits and exact guess length. -/
theorem exact_private_visits (valid : B.Valid) {r n t : ℕ}
    {L : Level n B.degree (B.inputLanes r t)} {F : Level (B.outputBases t n) B.degree r}
    (hist : VertexIteration B r t L F) (N : L.Network K) (M : F.Network K)
    (tape : B.IterationTape r t n) (v : Fin (B.outputBases t n * 2 ^ r))
    (rows : ℕ → ℕ) (offset bits : ℕ)
    (checked : ExactPrivateBits valid r rows hist N M tape v offset bits) :
    ∃ visits : List (ShrinkVisit B.grid (B.outputBases t n * 2 ^ r)),
      (∀ visit ∈ visits, visit.path.Suffix (iteration hist rows offset)) ∧
      ∃ refreshBits, (visits.map (·.privateBits v)).sum + refreshBits = bits := by
  obtain ⟨visits, suffix, charged, _, _⟩ :=
    exact_private_visit_bounds valid hist N M tape v rows offset bits checked
  exact ⟨visits, suffix, charged⟩

/-- Prepare every suffix mask in one native run and return the exact selected gather visits.
Each visit can use the typed gather with that same memory and retain the owner arena. -/
theorem prepare_private_shrink_visits (valid : B.Valid) {r t n w rowBase arena : ℕ}
    {L : Level n B.degree (B.inputLanes r t)}
    {F : Level (B.outputBases t n) B.degree r}
    (hist : VertexIteration B r t L F) (N : L.Network K) (M : F.Network K)
    (tape : B.IterationTape r t n) (matched : hist.MatchesWords B valid N M tape)
    (terminal : NumberedPosition (B.outputBases t n) r)
    (rows : ℕ → ℕ) (offset W : ℕ) (bounded : ∀ e, N.width e ≤ W)
    (mem : ℕ → ℕ) (one : Fits w 1) :
    let path := iteration hist rows offset
    let v := positionNumber _ _ terminal
    path.Rows rowBase arena mem → rowBase + 34 * path.length ≤ arena →
    path.Inputs w arena mem → Fits w (arena + 2 * (B.degrees.length + 1) *
      (n * 2 ^ B.inputLanes r t)) →
    ∃ visits : List (ShrinkVisit B.grid (B.outputBases t n * 2 ^ r)),
      ∃ shrinkAndRefreshBits refreshBits,
        ExactPrivateBits valid r rows hist N M tape v offset shrinkAndRefreshBits ∧
        (visits.map (·.privateBits v)).sum + refreshBits = shrinkAndRefreshBits ∧
        shrinkAndRefreshBits ≤ iterationBitBudget B t W ∧
        (∀ visit ∈ visits, visit.path.Suffix path) ∧
        ∃ y, ExecWithin w Path.code (path.initial v rowBase arena mem) y
            (64 * (B.degrees.length + 1) * (n * 2 ^ B.inputLanes r t) +
              77 * (t * (B.degrees.length + 1)) + 4) ∧
          path.Masks v arena y.mem ∧
          ∀ a < arena, y.mem a = mem a := by
  intro path v rowImage rowEnd graph room
  obtain ⟨bits, charge, cap, y, run, masks, _, kept⟩ := prepare_selected_iteration valid
    hist N M tape matched terminal rows offset W bounded mem one rowImage rowEnd graph room
  obtain ⟨visits, suffixes, refreshBits, count⟩ :=
    exact_private_visits valid hist N M tape v rows offset bits charge
  exact ⟨visits, bits, refreshBits, charge, count, cap, suffixes, y, run, masks, kept⟩

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.NativeOwnerSchedule
