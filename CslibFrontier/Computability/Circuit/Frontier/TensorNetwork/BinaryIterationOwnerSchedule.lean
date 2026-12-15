/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeOwnerSchedule
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryIteratedNetworks
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeOwnerSchedule
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeOwnerScheduleStep
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedOwnerMasks
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryIteratedNetworks
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryVertexHistory
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryWeightedBlock
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPlacementTable

/-!
# The native backwards schedule of the actual weighted iteration

Each shrinking constructor contributes the actual numbered placement rows.
Each block contributes its actual port refresh. The resulting path's terminal
owner is exactly the owner of the weighted contraction's addressed evaluation.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.NativeOwnerSchedule

open WordRAM BlockTables Geometry
open ShrinkVertexStep.NativePreparedOwnerMasks

/-- Prepend precisely the shrinking constructors, consuming one owner-row address per step. -/
def prependShrinking {port suffix n final : ℕ} {js : List ℕ}
    {A : Level n (2 ^ js.headD port) (laneBits port suffix js)}
    {C : Level (beforeRefresh js n) (2 ^ port) (port + suffix)}
    (hist : ShrinkVertexHistory port suffix js A C) (rows : ℕ → ℕ) (offset : ℕ)
    (later : Path (beforeRefresh js n * 2 ^ (port + suffix)) final) :
    Path (n * 2 ^ laneBits port suffix js) final :=
  match hist with
  | .nil _ => later
  | .cons step rest => .cons (.shrink step (rows offset))
    (prependShrinking rest rows (offset + 1) later)
termination_by structural hist

/-- Prepending shrinking visits leaves the continuation as a physical suffix. -/
theorem prependShrinking_suffix {port suffix n final : ℕ} {js : List ℕ}
    {A : Level n (2 ^ js.headD port) (laneBits port suffix js)}
    {C : Level (beforeRefresh js n) (2 ^ port) (port + suffix)}
    (hist : ShrinkVertexHistory port suffix js A C) (rows : ℕ → ℕ) (offset : ℕ)
    (later : Path (beforeRefresh js n * 2 ^ (port + suffix)) final) :
    later.Suffix (prependShrinking hist rows offset later) := by
  induction hist generalizing offset with
  | nil => exact .here
  | cons step rest ih => exact .earlier (.shrink step (rows offset)) (ih (offset + 1) later)

theorem prependShrinking_owner {port suffix n final : ℕ} {js : List ℕ}
    {A : Level n (2 ^ js.headD port) (laneBits port suffix js)}
    {C : Level (beforeRefresh js n) (2 ^ port) (port + suffix)}
    (hist : ShrinkVertexHistory port suffix js A C) (rows : ℕ → ℕ) (offset : ℕ)
    (later : Path (beforeRefresh js n * 2 ^ (port + suffix)) final)
    (u : NumberedPosition n (laneBits port suffix js)) :
    (prependShrinking hist rows offset later).owner (positionNumber _ _ u) =
      later.owner (positionNumber _ _ (hist.place u)) := by
  induction hist generalizing offset with
  | nil => rfl
  | @cons n j js A B C step rest ih =>
    change NumberedPosition n (shrinkBits j (laneBits port suffix js)) at u
    change Path (beforeRefresh js (n * 2 ^ tagBits (2 ^ j)) * 2 ^ (port + suffix)) final at later
    let numbered := positionNumber n (shrinkBits j (laneBits port suffix js))
    have key : step.ownerKey (numbered u) = positionNumber _ _ (step.place u) := by
      unfold ShrinkVertexStep.ownerKey
      exact congrArg (fun x => positionNumber _ _ (step.place x)) (numbered.symm_apply_apply u)
    change (prependShrinking rest rows (offset + 1) later).owner (step.ownerKey (numbered u)) =
      later.owner (positionNumber _ _ (rest.place (step.place u)))
    rw [key]
    exact ih (offset + 1) later (step.place u)

theorem prependShrinking_length {port suffix n final : ℕ} {js : List ℕ}
    {A : Level n (2 ^ js.headD port) (laneBits port suffix js)}
    {C : Level (beforeRefresh js n) (2 ^ port) (port + suffix)}
    (hist : ShrinkVertexHistory port suffix js A C) (rows : ℕ → ℕ) (offset : ℕ)
    (later : Path (beforeRefresh js n * 2 ^ (port + suffix)) final) :
    (prependShrinking hist rows offset later).length = later.length + js.length := by
  induction hist generalizing offset with
  | nil => exact (Nat.add_zero later.length).symm
  | @cons n j js A B C step rest ih =>
    change (prependShrinking rest rows (offset + 1) later).length + 1 =
      later.length + (js.length + 1)
    exact (congrArg (· + 1) (ih (offset + 1) later)).trans (Nat.add_assoc ..)

theorem prependShrinking_space {port suffix n final : ℕ} {js : List ℕ}
    {A : Level n (2 ^ js.headD port) (laneBits port suffix js)}
    {C : Level (beforeRefresh js n) (2 ^ port) (port + suffix)}
    (hist : ShrinkVertexHistory port suffix js A C) (rows : ℕ → ℕ) (offset : ℕ)
    (later : Path (beforeRefresh js n * 2 ^ (port + suffix)) final) :
    (prependShrinking hist rows offset later).space ≤ later.space + js.length *
      (n * 2 ^ laneBits port suffix js) := by
  induction hist generalizing offset with
  | nil => exact (Nat.zero_mul _).symm ▸ Nat.le_add_right ..
  | @cons n j js A B C step rest ih =>
    let after := (n * 2 ^ tagBits (2 ^ j)) * 2 ^ laneBits port suffix js
    let before := n * 2 ^ shrinkBits j (laneBits port suffix js)
    have gain : after ≤ before := by
      change _ ≤ n * 2 ^ shrinkBits j (laneBits port suffix js)
      rw [shrink_positions]
      exact Nat.le_mul_of_pos_right _ (by positivity)
    change (prependShrinking rest rows (offset + 1) later).space + before ≤
      later.space + (js.length + 1) * before
    rw [Nat.add_mul, Nat.one_mul, ← Nat.add_assoc]
    exact Nat.add_le_add_right ((ih (offset + 1) later).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ gain) _)) _

variable {K D : Type} [Field K] [Fintype D] {B : BlockTables K D}

/-- Prepend each shrink and the actual numbered refresh to the continuation. -/
def prependBlock {n r final : ℕ}
    {A : Level n B.degree (laneBits B.port r B.degrees)}
    {F : Level (B.nextBases n) B.degree r}
    {hn : 2 ≤ 2 ^ B.port} {nl : ∀ v i, B.graph.neighbor v i ≠ v}
    (block : BlockVertexHistory B.graph hn nl B.slots B.degrees A F)
    (rows : ℕ → ℕ) (offset : ℕ) (later : Path (B.nextBases n * 2 ^ r) final) :
    Path (n * 2 ^ laneBits B.port r B.degrees) final :=
  prependShrinking block.shrinking rows offset
    (.cons (.refresh block.middle B.graph hn nl B.slots) later)

omit [Field K] in
theorem prependBlock_owner {n r final : ℕ}
    {A : Level n B.degree (laneBits B.port r B.degrees)}
    {F : Level (B.nextBases n) B.degree r}
    {hn : 2 ≤ 2 ^ B.port} {nl : ∀ v i, B.graph.neighbor v i ≠ v}
    (block : BlockVertexHistory B.graph hn nl B.slots B.degrees A F)
    (rows : ℕ → ℕ) (offset : ℕ) (later : Path (B.nextBases n * 2 ^ r) final)
    (u : NumberedPosition n (laneBits B.port r B.degrees)) :
    (prependBlock block rows offset later).owner (positionNumber _ _ u) =
      later.owner (positionNumber _ _ (block.place u)) := by
  unfold prependBlock
  rw [prependShrinking_owner block.shrinking rows offset _ u]
  simp only [Path.owner, Step.owner, Function.comp_apply, BlockVertexHistory.place,
    Equiv.symm_apply_apply, BlockTables.nextBases]
  rfl

/-- Use one row-table base per shrinking phase, in the original chronological indexing. -/
def iteration {n r t : ℕ}
    {L : Level n B.degree (B.inputLanes r t)}
    {F : Level (B.outputBases t n) B.degree r}
    (hist : VertexIteration B r t L F) (rows : ℕ → ℕ) (offset : ℕ) :
    Path (n * 2 ^ B.inputLanes r t) (B.outputBases t n * 2 ^ r) :=
  match hist with
  | .nil _ => .nil _
  | .cons block rest => prependBlock block rows offset
    (iteration rest rows (offset + B.degrees.length))
termination_by structural hist

omit [Field K] in
/-- Flattening the weighted history preserves its exact terminal owner. -/
theorem iteration_owner {n r t : ℕ}
    {L : Level n B.degree (B.inputLanes r t)}
    {F : Level (B.outputBases t n) B.degree r}
    (hist : VertexIteration B r t L F) (rows : ℕ → ℕ) (offset : ℕ)
    (u : NumberedPosition n (B.inputLanes r t)) :
    (iteration hist rows offset).owner (positionNumber _ _ u) =
      positionNumber _ _ (hist.place u) := by
  induction hist generalizing offset with
  | nil => rfl
  | cons block rest ih =>
    rw [iteration]
    refine (prependBlock_owner block rows offset _ u).trans ?_
    exact ih _ _

omit [Field K] in
/-- The physical path after the first refresh is exactly the recorded iteration suffix. -/
theorem iteration_tail_suffix {n r t : ℕ}
    {L : Level n B.degree (B.inputLanes r (t + 1))}
    {A : Level (B.nextBases n) B.degree (B.inputLanes r t)}
    {F : Level (B.outputBases t (B.nextBases n)) B.degree r}
    {hn : 2 ≤ 2 ^ B.port} {nl : ∀ v i, B.graph.neighbor v i ≠ v}
    (block : BlockVertexHistory B.graph hn nl B.slots B.degrees L A)
    (rest : VertexIteration B r t A F) (rows : ℕ → ℕ) (offset : ℕ) :
    (iteration rest rows (offset + B.degrees.length)).Suffix
      (iteration (t := t + 1) (n := n) (.cons block rest) rows offset) := by
  let tail := iteration rest rows (offset + B.degrees.length)
  let refresh := Step.refresh block.middle B.graph hn nl B.slots
  change tail.Suffix (prependShrinking block.shrinking rows offset (.cons refresh tail))
  exact (Path.Suffix.earlier refresh (.here : tail.Suffix tail)).trans
    (prependShrinking_suffix block.shrinking rows offset (.cons refresh tail))

omit [Field K] in
/-- The number of reverse visits depends only on the public block dimensions. -/
theorem iteration_length {n r t : ℕ}
    {L : Level n B.degree (B.inputLanes r t)}
    {F : Level (B.outputBases t n) B.degree r}
    (hist : VertexIteration B r t L F) (rows : ℕ → ℕ) (offset : ℕ) :
    (iteration hist rows offset).length = t * (B.degrees.length + 1) := by
  induction hist generalizing offset with
  | nil => exact (Nat.zero_mul _).symm
  | @cons t n L A F hn nl block rest ih =>
    let later := iteration rest rows (offset + B.degrees.length)
    let refresh := Path.cons (Step.refresh block.middle B.graph hn nl B.slots) later
    have len :
        (iteration (.cons block rest) rows offset).length = refresh.length + B.degrees.length :=
      prependShrinking_length block.shrinking rows offset refresh
    rw [len]
    change later.length + 1 + B.degrees.length = (t + 1) * (B.degrees.length + 1)
    rw [show later.length = _ from ih (offset + B.degrees.length), Nat.succ_mul]
    omega

variable [DecidableEq D]

/-- The complete backwards arena fits within a fixed multiple of the original positions. -/
theorem iteration_space {n r t : ℕ}
    {L : Level n B.degree (B.inputLanes r t)}
    {F : Level (B.outputBases t n) B.degree r}
    (hist : VertexIteration B r t L F) (valid : B.Valid) (rows : ℕ → ℕ) (offset : ℕ) :
    (iteration hist rows offset).space ≤
      2 * (B.degrees.length + 1) * (n * 2 ^ B.inputLanes r t) := by
  induction hist generalizing offset with
  | @nil n L =>
    change n * 2 ^ r ≤ 2 * (B.degrees.length + 1) * (n * 2 ^ r)
    exact Nat.le_mul_of_pos_left _ (by positivity)
  | @cons t n L A F hn nl block rest ih =>
    let P := n * 2 ^ B.inputLanes r (t + 1)
    let Q := B.nextBases n * 2 ^ B.inputLanes r t
    have eq : P = Q * divisor B.degrees := B.positions_eq n _
    have half : 2 * Q ≤ P := by
      rw [eq, Nat.mul_comm 2 Q]
      exact Nat.mul_le_mul_left _ (by have := valid.positions; omega)
    have oldRefresh : beforeRefresh B.degrees n * 2 ^ (B.port + B.inputLanes r t) = Q := by
      simp only [Q, BlockTables.nextBases, pow_add, Nat.mul_assoc]
    have localBound := prependShrinking_space block.shrinking rows offset
      (Path.cons (Step.refresh block.middle B.graph hn nl B.slots) (iteration rest rows
        (offset + B.degrees.length)))
    change (iteration (.cons block rest) rows offset).space ≤ 2 * (B.degrees.length + 1) * P
    rw [iteration]
    unfold prependBlock
    apply localBound.trans
    change (iteration rest rows (offset + B.degrees.length)).space +
      (beforeRefresh B.degrees n * 2 ^ (B.port + B.inputLanes r t)) +
      B.degrees.length * P ≤ _
    rw [oldRefresh]
    have scale := Nat.mul_le_mul_left (B.degrees.length + 1) half
    have tail := ih (offset + B.degrees.length)
    change _ ≤ 2 * (B.degrees.length + 1) * Q at tail
    have tailBound : (iteration rest rows (offset + B.degrees.length)).space ≤
        (B.degrees.length + 1) * P := tail.trans (by
      calc
        _ = (B.degrees.length + 1) * (2 * Q) := by ac_rfl
        _ ≤ _ := scale)
    have headBound : Q + B.degrees.length * P ≤ (B.degrees.length + 1) * P := by
      rw [Nat.add_mul, Nat.one_mul]
      omega
    have both := Nat.add_le_add tailBound headBound
    have total :
        (B.degrees.length + 1) * P + (B.degrees.length + 1) * P =
        2 * (B.degrees.length + 1) * P := by ring
    simpa only [Nat.add_assoc] using both.trans_eq total

private theorem work_le {old final : ℕ} (path : Path old final) :
    12 * final + path.work ≤ 32 * path.space + 4 * path.length := by
  induction path with
  | nil =>
    simp only [Path.work, Path.space, Path.length, Nat.add_zero, Nat.mul_zero]
    omega
  | @cons n m t step tail ih =>
    have head : step.ticks ≤ 32 * n + 4 := by
      cases step with
      | shrink => exact le_rfl
      | @refresh n p r =>
        change 25 * (n * 2 ^ (p + r)) + 4 ≤ 32 * (n * 2 ^ (p + r)) + 4
        omega
    simp only [Path.work, Path.space, Path.length, Nat.mul_add]
    omega

/-- The native clock in terms of the original physical positions and public visit dimensions. -/
theorem iteration_ticks_le {n r t : ℕ}
    {L : Level n B.degree (B.inputLanes r t)}
    {F : Level (B.outputBases t n) B.degree r}
    (hist : VertexIteration B r t L F) (valid : B.Valid) (rows : ℕ → ℕ) (offset : ℕ) :
    (iteration hist rows offset).ticks ≤
      64 * (B.degrees.length + 1) * (n * 2 ^ B.inputLanes r t) +
      77 * (t * (B.degrees.length + 1)) + 4 := by
  let path := iteration hist rows offset
  have cost := work_le path
  have size := Nat.mul_le_mul_left 32 (iteration_space hist valid rows offset)
  change 32 * path.space ≤ 32 * (2 * (B.degrees.length + 1) *
    (n * 2 ^ B.inputLanes r t)) at size
  have size' : 32 * path.space ≤
      64 * (B.degrees.length + 1) * (n * 2 ^ B.inputLanes r t) :=
    size.trans_eq (by ring)
  have len : path.length = t * (B.degrees.length + 1) := iteration_length hist rows offset
  change path.ticks ≤ _
  unfold Path.ticks
  omega

omit [Field K] [DecidableEq D] in
/-- Read the exact terminal fiber of any physical iteration suffix. -/
theorem iteration_childMask {n r t base : ℕ}
    {L : Level n B.degree (B.inputLanes r t)}
    {F : Level (B.outputBases t n) B.degree r}
    (hist : VertexIteration B r t L F) (rows : ℕ → ℕ) (offset : ℕ)
    (v : NumberedPosition (B.outputBases t n) r) {mem : ℕ → ℕ}
    (masks : (iteration hist rows offset).Masks (positionNumber _ _ v) base mem) :
    ChildMask n (B.inputLanes r t) (fun u => hist.place u = v)
      ((iteration hist rows offset).beginMask base) mem := by
  have mask := masks.childMask
  intro i
  have eq := iteration_owner hist rows offset ((positionNumber n (B.inputLanes r t)).symm i)
  rw [Equiv.apply_symm_apply] at eq
  specialize mask i
  simpa only [Equiv.apply_symm_apply, eq, Equiv.apply_eq_iff_eq] using mask

omit [Field K] [DecidableEq D] in
/-- Read the next block's terminal fiber directly from the original mask arena. -/
theorem iteration_tail_mask {n r t base : ℕ}
    {L : Level n B.degree (B.inputLanes r (t + 1))}
    {A : Level (B.nextBases n) B.degree (B.inputLanes r t)}
    {F : Level (B.outputBases t (B.nextBases n)) B.degree r}
    {hn : 2 ≤ 2 ^ B.port} {nl : ∀ v i, B.graph.neighbor v i ≠ v}
    (block : BlockVertexHistory B.graph hn nl B.slots B.degrees L A)
    (rest : VertexIteration B r t A F) (rows : ℕ → ℕ) (offset : ℕ)
    (v : NumberedPosition (B.outputBases t (B.nextBases n)) r) {mem : ℕ → ℕ}
    (masks : (iteration (t := t + 1) (.cons block rest) rows offset).Masks
      (positionNumber _ _ v) base mem) :
    ChildMask (B.nextBases n) (B.inputLanes r t) (fun u => rest.place u = v)
      ((iteration rest rows (offset + B.degrees.length)).beginMask base) mem :=
  iteration_childMask rest rows _ v (masks.suffix (iteration_tail_suffix block rest rows offset))

/-- The graph-derived native mask arena for the selected weighted iteration. -/
theorem iteration_exec {n r t w rowBase base : ℕ}
    {L : Level n B.degree (B.inputLanes r t)}
    {F : Level (B.outputBases t n) B.degree r}
    (hist : VertexIteration B r t L F) (rows : ℕ → ℕ) (offset : ℕ)
    (v : NumberedPosition (B.outputBases t n) r) (mem : ℕ → ℕ)
    (valid : B.Valid) (one : Fits w 1) :
    let path := iteration hist rows offset
    let terminal := positionNumber _ _ v
    path.Rows rowBase base mem → rowBase + 34 * path.length ≤ base →
    path.Inputs w base mem → Fits w (base + 2 * (B.degrees.length + 1) *
      (n * 2 ^ B.inputLanes r t)) →
    ∃ y, ExecWithin w Path.code (path.initial terminal rowBase base mem) y path.ticks ∧
      path.Masks terminal base y.mem ∧
      ChildMask n (B.inputLanes r t) (fun u => hist.place u = v) (path.beginMask base) y.mem ∧
      ∀ a < base, y.mem a = mem a := by
  intro path terminal rowsAt rowEnd input room
  obtain ⟨y, run, masks, frame⟩ := path.exec terminal mem rowsAt rowEnd input
    (room.of_le (Nat.add_le_add_left (iteration_space hist valid rows offset) base)) one
  exact ⟨y, run, masks, iteration_childMask hist rows offset v masks, fun a ha => frame a (.inl ha)⟩

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.NativeOwnerSchedule
