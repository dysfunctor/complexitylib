/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinarySelectedFiberCharge
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinarySelectedFiberCharge
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryIteratedNetworks
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryIterationOwnerSchedule
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeOwnerScheduleStep
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeOwnerSchedule
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryNetworkRefresh

/-!
# Aggregate private bit charge of the actual weighted iteration

Each counted shrinking field comes from the exact admitted grid term.
Refresh counts both original oriented halves at each contributing port. The
terminal owner multiplicity occurs as a power of the actual block divisor.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.NativeOwnerSchedule

open BlockTables Finset PortRefresh WordRAM

variable {K D : Type} [Field K] [Fintype D] [DecidableEq D] {B : BlockTables K D}

section Refresh

variable {n p r d₀ pad final : ℕ}
  (L : Level n (2 ^ p) (p + r)) (N : L.Network K)
  (ports : RotationMap (Fin (2 ^ p)) D) (hn : 2 ≤ 2 ^ p)
  (nl : ∀ v i, ports.neighbor v i ≠ v) (slots : Slot D pad ≃ Fin d₀)
  (next : Path ((n * 2 ^ p) * 2 ^ r) final) (v : Fin final)

local notation "Plan" => RefreshNumbering.plan L N
local notation "Child" => NumberedPosition (n * 2 ^ p) r

/-- The exact guessed widths of both old half-wire sides at a contributing refresh port. -/
noncomputable def refreshPortBits (u : Child) : ℕ :=
  let (region, port) := (RefreshNumbering.output L ports hn nl slots).nodes.symm u
  ∑ k : Fin (2 ^ p),
    ((Plan).width (region, k) port + (Plan).width ((Plan).base.symm (region, k))
      (((Plan).arrival ((Plan).base.symm (region, k))).symm port))

/-- One copy of each old half-field in the selected refresh owner fiber. -/
noncomputable def refreshPrivateBits : ℕ :=
  ∑ u ∈ (univ.filter (next.owns v)), refreshPortBits L N ports hn nl slots u

omit [Field K] [Fintype D] [DecidableEq D] in
theorem refreshPrivateBits_le (W : ℕ) (bounded : ∀ a, N.width a ≤ W) :
    refreshPrivateBits L N ports hn nl slots next v ≤
      Nat.card {i // next.owner i = v} * (2 * 2 ^ p) * W := by
  classical
  have fields (u : Child) : refreshPortBits L N ports hn nl slots u ≤ (2 * 2 ^ p) * W := by
    unfold refreshPortBits
    generalize (RefreshNumbering.output L ports hn nl slots).nodes.symm u = site
    obtain ⟨region, port⟩ := site
    change (∑ k : Fin (2 ^ p), ((Plan).width (region, k) port +
      (Plan).width ((Plan).base.symm (region, k))
        (((Plan).arrival ((Plan).base.symm (region, k))).symm port))) ≤ _
    calc
      _ ≤ ∑ _ : Fin (2 ^ p), (W + W) := sum_le_sum fun _ _ =>
        Nat.add_le_add (bounded _) (bounded _)
      _ = _ := by simp only [sum_const, card_univ, Fintype.card_fin, Nat.nsmul_eq_mul]; ring
  have card : (Finset.univ.filter (next.owns v)).card = Nat.card {i // next.owner i = v} := by
    rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card, ← card_owns next]
    exact Nat.card_congr (Equiv.subtypeEquiv (Equiv.refl _) fun _ => by simp)
  calc
    _ ≤ ∑ _ ∈ (univ.filter (next.owns v)), (2 * 2 ^ p) * W := sum_le_sum fun u _ => fields u
    _ = _ := by simp only [sum_const, Nat.nsmul_eq_mul, card, Nat.mul_assoc]

end Refresh

omit [Fintype D] [DecidableEq D] in
private theorem refresh_fiber {n p r d₀ pad final : ℕ}
    (L : Level n (2 ^ p) (p + r)) (ports : RotationMap (Fin (2 ^ p)) D)
    (hn : 2 ≤ 2 ^ p) (nl : ∀ v i, ports.neighbor v i ≠ v) (slots : Slot D pad ≃ Fin d₀)
    (next : Path ((n * 2 ^ p) * 2 ^ r) final) (v : Fin final) :
    Nat.card {i // (Path.cons (.refresh L ports hn nl slots) next).owner i = v} =
      Nat.card {i // next.owner i = v} := by
  let e := (positionNumber n (p + r)).symm.trans
    ((RefreshNumbering.vertices L ports hn nl slots).trans (positionNumber (n * 2 ^ p) r))
  exact Nat.card_congr (Equiv.subtypeEquiv e fun _ => Iff.rfl)

omit [Field K] [DecidableEq D] in
private theorem iteration_fiber {r t n : ℕ} {L : Level n B.degree (B.inputLanes r t)}
    {F : Level (B.outputBases t n) B.degree r}
    (hist : VertexIteration B r t L F) (rows : ℕ → ℕ) (offset : ℕ)
    (v : Fin (B.outputBases t n * 2 ^ r)) :
    Nat.card {i // (iteration hist rows offset).owner i = v} = divisor B.degrees ^ t := by
  let encode := positionNumber (B.outputBases t n) r
  let e := positionNumber n (B.inputLanes r t)
  have pullback (u : NumberedPosition n (B.inputLanes r t)) :
      hist.place u = encode.symm v ↔ (iteration hist rows offset).owner (e u) = v := by
    rw [iteration_owner]
    exact encode.eq_symm_apply
  rw [← Nat.card_congr (Equiv.subtypeEquiv e pullback)]
  exact hist.card_fiber _

private theorem SelectedShrinks.widths_le {port suffix n : ℕ} {js : List ℕ}
    {A : Level n (2 ^ js.headD port) (laneBits port suffix js)}
    {C : Level (beforeRefresh js n) (2 ^ port) (port + suffix)}
    {S : ShrinkGrid K} {hist : ShrinkVertexHistory port suffix js A C}
    {N : A.Network K} {M : C.Network K} {words : PayloadTape (guessRows port suffix js n)}
    (sel : SelectedShrinks S port suffix hist N M words) (W : ℕ) (bounded : ∀ e, N.width e ≤ W) :
    ∀ e, M.width e + 1 ≤ (S.fieldFactor + 1) ^ js.length * (W + 1) := by
  induction sel generalizing W with
  | nil =>
    intro e
    rw [List.length_nil, pow_zero, Nat.one_mul]
    exact Nat.add_le_add_right (bounded e) 1
  | @cons n j js A B C step tail N M words term order layout grid stored later ih =>
    let Q := (W + 1) * S.fieldFactor
    have child : ∀ e, (step.outputNumbering.network term.network).width e ≤ Q :=
      (selected_widths S step N term grid bounded).2
    have next : Q + 1 ≤ (S.fieldFactor + 1) * (W + 1) := by
      dsimp only [Q]
      nlinarith
    intro e
    exact (ih Q child e).trans (by
      rw [List.length_cons, pow_succ, Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ next)

/-- Bound the total private hidden choices in all actual shrinking and refresh terms. -/
def iterationBitBudget (B : BlockTables K D) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | t + 1, W =>
    let owners := divisor B.degrees ^ t
    let bound := B.fieldGrowth * (W + 1)
    shrinkBitBudget B.grid owners B.degrees W + owners * (2 * 2 ^ B.port) * bound +
      iterationBitBudget B t bound

/-- A total of the widths read by the exact terms of the accepted private history. -/
def ExactPrivateBits (valid : B.Valid) (r : ℕ) (rows : ℕ → ℕ) :
    {t n : ℕ} → {L : Level n B.degree (B.inputLanes r t)} →
    {F : Level (B.outputBases t n) B.degree r} →
    (hist : VertexIteration B r t L F) → L.Network K → F.Network K →
    B.IterationTape r t n → Fin (B.outputBases t n * 2 ^ r) → ℕ → ℕ → Prop
  | 0, _, _, _, .nil _, N, M, _, _, _, bits => N = M ∧ bits = 0
  | t + 1, _, _, _, .cons block rest, N, M, tape, v, offset, bits =>
    ∃ mid, ∃ choice : B.BlockSelection valid block N mid, choice.words B = tape.1 ∧
      ∃ shrinking : SelectedShrinks B.grid B.port (B.inputLanes r t)
          block.shrinking N choice.middle choice.tape,
        ∃ tailBits, ExactPrivateBits valid r rows rest mid M tape.2 v
          (offset + B.degrees.length) tailBits ∧
        let after := iteration rest rows (offset + B.degrees.length)
        let refresh := Path.cons (Step.refresh block.middle B.graph valid.portOrder valid.loopless
          B.slots) after
        bits = shrinking.privateBits B.grid rows offset refresh v +
          refreshPrivateBits block.middle choice.middle B.graph valid.portOrder valid.loopless
            B.slots after v + tailBits
termination_by structural hist => hist

/-- The same accepted weighted words determine all local fields with this aggregate charge. -/
theorem privateBits_exists (valid : B.Valid) {r t n : ℕ} {L : Level n B.degree (B.inputLanes r t)}
    {F : Level (B.outputBases t n) B.degree r}
    (hist : VertexIteration B r t L F) (N : L.Network K) (M : F.Network K)
    (tape : B.IterationTape r t n) (matched : hist.MatchesWords B valid N M tape)
    (v : Fin (B.outputBases t n * 2 ^ r)) (rows : ℕ → ℕ) (offset W : ℕ)
    (bounded : ∀ e, N.width e ≤ W) :
    ∃ bits, ExactPrivateBits valid r rows hist N M tape v offset bits ∧
      bits ≤ iterationBitBudget B t W := by
  induction hist generalizing W offset with
  | nil =>
    exact ⟨0, ⟨matched, rfl⟩, le_rfl⟩
  | @cons t n L A F hn nl block rest ih =>
    obtain ⟨mid, choice, head, later⟩ := matched
    obtain ⟨selected⟩ := SelectedShrinks.of_match B.grid block.shrinking N
      choice.middle choice.tape choice.matched
    let after := iteration rest rows (offset + B.degrees.length)
    let refresh := Path.cons (Step.refresh block.middle B.graph valid.portOrder valid.loopless
      B.slots) after
    let bound := B.fieldGrowth * (W + 1)
    have frameGrowth (e) : choice.middle.width e ≤ bound := by
      have h := selected.widths_le W bounded e
      have scale := Nat.le_mul_of_pos_left
        ((B.grid.fieldFactor + 1) ^ B.degrees.length * (W + 1)) (Nat.succ_pos B.portFieldFactor)
      exact (Nat.le_succ _).trans (h.trans (by
        simpa only [bound, BlockTables.fieldGrowth, Nat.mul_assoc] using scale))
    have midGrowth (e) : mid.width e ≤ bound := (Nat.le_succ _).trans (choice.growth W bounded e)
    obtain ⟨tailBits, tailExact, tailCap⟩ := ih mid M tape.2 later v
      (offset + B.degrees.length) bound midGrowth
    have shr := selected.privateBits_le B.grid rows offset refresh v W bounded
    have ref := refreshPrivateBits_le block.middle choice.middle B.graph valid.portOrder
      valid.loopless B.slots after v bound frameGrowth
    have count : Nat.card {i // after.owner i = v} = divisor B.degrees ^ t :=
      iteration_fiber rest rows (offset + B.degrees.length) v
    have beforeCount : Nat.card {i // refresh.owner i = v} = divisor B.degrees ^ t :=
      (refresh_fiber block.middle B.graph valid.portOrder valid.loopless B.slots after v).trans
        count
    rw [beforeCount] at shr
    have refCap := ref.trans_eq (congrArg (fun c => c * (2 * 2 ^ B.port) * bound) count)
    exact ⟨_, ⟨mid, choice, head, selected, tailBits, tailExact, rfl⟩,
      Nat.add_le_add (Nat.add_le_add shr refCap) tailCap⟩

omit [Field K] [DecidableEq D] in
/-- Exact relation between the charged fiber divisor and both physical endpoint sizes. -/
theorem physical_positions (B : BlockTables K D) (r t n : ℕ) :
    n * 2 ^ B.inputLanes r t = (B.outputBases t n * 2 ^ r) * divisor B.degrees ^ t := by
  induction t generalizing n with
  | zero => simp only [BlockTables.inputLanes, BlockTables.outputBases, pow_zero, Nat.mul_one]
  | succ t ih =>
    change n * 2 ^ laneBits B.port (B.inputLanes r t) B.degrees =
      (B.outputBases t (B.nextBases n) * 2 ^ r) * divisor B.degrees ^ (t + 1)
    calc
      _ = (B.nextBases n * 2 ^ B.inputLanes r t) * divisor B.degrees := B.positions_eq n _
      _ = _ := by rw [ih (B.nextBases n), pow_succ, Nat.mul_assoc]

open ShrinkVertexStep.NativePreparedOwnerMasks in
/-- The accepted summand has one native owner preparation from the chosen terminal position
and a charge for all of its exact shrinking and refresh private fields. -/
theorem prepare_selected_iteration (valid : B.Valid) {r t n w rowBase arena : ℕ}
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
    ∃ bits, ExactPrivateBits valid r rows hist N M tape v offset bits ∧
      bits ≤ iterationBitBudget B t W ∧
      ∃ y, ExecWithin w Path.code (path.initial v rowBase arena mem) y
          (64 * (B.degrees.length + 1) * (n * 2 ^ B.inputLanes r t) +
            77 * (t * (B.degrees.length + 1)) + 4) ∧
        path.Masks v arena y.mem ∧
        ChildMask n (B.inputLanes r t) (fun u => hist.place u = terminal)
          (path.beginMask arena) y.mem ∧
        ∀ a < arena, y.mem a = mem a := by
  intro path v rowImage rowEnd graph room
  obtain ⟨bits, exactBits, charge⟩ := privateBits_exists valid hist N M tape matched v rows offset
    W bounded
  obtain ⟨y, run, masks, selected, saved⟩ := iteration_exec hist rows offset terminal mem valid
    one rowImage rowEnd graph room
  exact ⟨bits, exactBits, charge, y, run.mono (iteration_ticks_le hist valid rows offset),
    masks, selected, saved⟩

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.NativeOwnerSchedule
