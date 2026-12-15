/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeLocalOwnersRetained
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LocalRecipeShrinkWord
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeOldFactorDispatch
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeRetainedOldFactors
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.PhysicalBucketHistoryInput
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.PhysicalBucketDescriptor

/-!
# Owner templates on the old outputs of a recipe

The owner verdict of a local job (`Recipe.ownerVerdict`) can read the four old ports of each
owner from its old output `R.oldOut[i]` instead of from the packed field tape. When the received
bits of the old stage are `BinaryLane.levelRec` of the padded butterfly level, the padding slots
have width zero, so the old output of an owner is exactly its four ports, outgoing stay, outgoing
flip, incoming stay and incoming flip, each of width `D = inputPortSize h low 115 k w`, at the
offsets `0, D, 2D, 3D`. The resulting plan depends on the recipe only through `R.oldOut`, and
on the owner only through a literal lead. It needs no field order, port keys or field offsets.

* A cursor-zero owner sends the bucket lead `bucketLead … (portStarts D)` followed by its
  `4D` port bits. Its four port slices start at `0, D, 2D, 3D` of this port tape. The fixed
  history bucket machine of `exists_history_private_machine` evaluates it
  (`VerifiesHistoryBucket`).
* Any other owner sends the relay lead `relayLead … (2 * w + 16)` followed by its port bits,
  each framed as the binary word of `0` or `1`. The relay verifier checks it.

## Main definitions

* `Recipe.portTape`, `Recipe.portCut`: four ports side by side, and the slice of each port.
* `Recipe.paddedPorts`: the four ports of a padded butterfly assignment.
* `Recipe.portTemplate`, `Recipe.portPlan`: the template of a tagged lead on an old output, and
  the plan of a list of leads in owner order.
* `Recipe.portLead`: the lead each owner needs.
* `Recipe.VerifiesHistoryBucket`: a machine evaluating buckets on history tapes.

## Main results

* `Recipe.levelRec_paddedButterfly`: the received bits of a padded butterfly position are its
  port tape.
* `Recipe.oldOut_port_read`: port `p` of an owner is the slice `[p * D, (p + 1) * D)` of its
  old output.
* `Recipe.ownerVerdict_portPlan_iff`: the owner verdict of the port plan accepts exactly when
  every old factor of the terminal fiber is one.
* `Recipe.tensor_eq_portRecipeCounts`: `Recipe.tensor_eq_recipeCounts` with this owner verdict.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.Recipe

open Cslib.WordRAM Cslib.WordRAM.RegisterTrace Cslib.WordRAM.RegisterTrace.Compiler
open Butterfly Butterfly.Clock Butterfly.Layers Butterfly.NativeWeightedBucket
open Butterfly.Chronological.Fetch SixPartyLayout.NativeMotifInput
open Cslib.Circuits.Arithmetic.ParseTable.RecordWords.NativeLinked (program BorderBucketBounds)
open BinaryLane BinaryLane.NativeRetainedOldFactors BinaryLane.ShrinkVertexStep
open Turing Turing.MultiTapeTM Universal

section PortTape

variable {D : ℕ}

/-- Four port words of width `D` side by side: bit `j` is bit `j % D` of port `j / D`. -/
def portTape (fields : Fin 4 → BitString D) : BitString (4 * D) :=
  fun j => fields ⟨j.val / D, (Nat.div_lt_iff_lt_mul (by have := j.isLt; omega)).2 j.isLt⟩
    ⟨j.val % D, Nat.mod_lt _ (by have := j.isLt; omega)⟩

/-- Bit `i * D + j` of the port tape is bit `j` of port `i`. -/
theorem portTape_apply (fields : Fin 4 → BitString D) (i : Fin 4) (j : Fin D)
    (lt : i.val * D + j.val < 4 * D) : portTape fields ⟨i.val * D + j.val, lt⟩ = fields i j := by
  have pos : 0 < D := Nat.pos_of_ne_zero fun zero => by subst zero; exact j.elim0
  have same (a : Fin 4) (b : Fin D) (ha : a.val = i.val) (hb : b.val = j.val) :
      fields a b = fields i j := by
    obtain rfl := Fin.ext ha
    obtain rfl := Fin.ext hb
    rfl
  refine same _ _ ?_ ?_
  · change (i.val * D + j.val) / D = i.val
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ pos, Nat.div_eq_of_lt j.isLt, Nat.zero_add]
  · change (i.val * D + j.val) % D = j.val
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt]

/-- The listed port tape is the four listed ports in order. -/
theorem ofFn_portTape (fields : Fin 4 → BitString D) :
    List.ofFn (portTape fields) = (List.ofFn fun i => List.ofFn (fields i)).flatten := by
  rw [List.ofFn_mul]
  congr 1
  refine congrArg List.ofFn (funext fun i => congrArg List.ofFn (funext fun j => ?_))
  exact portTape_apply fields i j _

/-- The slice of port `i` in the port tape: it starts at `i * D`. -/
def portCut (D : ℕ) (i : Fin 4) : Slice (4 * D) D :=
  ⟨i.val * D, by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ i.isLt⟩

/-- The slice of port `i` reads port `i`. -/
theorem read_portCut (fields : Fin 4 → BitString D) (i : Fin 4) (j : Fin D) :
    (portCut D i).read (portTape fields) j = fields i j :=
  portTape_apply fields i j _

/-- The window of port `i` in the listed port tape is port `i`. -/
theorem drop_take_ofFn_portTape (fields : Fin 4 → BitString D) (i : Fin 4) :
    ((List.ofFn (portTape fields)).drop (i.val * D)).take D = List.ofFn (fields i) := by
  rw [show i.val * D = (portCut D i).start from rfl, take_drop_ofFn_slice]
  exact congrArg List.ofFn (funext (read_portCut fields i))

end PortTape

section Padded

/-- A list of `d ≥ 2` blocks that are empty from index two on flattens to its first two. -/
theorem flatten_ofFn_two {α : Type} {d : ℕ} (hd : 2 ≤ d) (f : Fin d → List α)
    (empty : ∀ i : Fin d, 2 ≤ i.val → f i = []) :
    (List.ofFn f).flatten = f ⟨0, by omega⟩ ++ f ⟨1, by omega⟩ := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le' hd
  rw [List.ofFn_succ, List.ofFn_succ, List.flatten_cons, List.flatten_cons]
  have rest : (List.ofFn fun i : Fin e => f i.succ.succ).flatten = [] := by
    rw [List.flatten_eq_nil_iff]
    intro l mem
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp mem
    exact empty _ (by simp only [Fin.val_succ]; omega)
  rw [rest, List.append_nil]
  rfl

variable {h d : ℕ} (hh : 2 ≤ h) (hd : 2 ≤ d) {D : ℕ}

/-- A padding slot has width zero. -/
theorem paddedButterflyWidth_eq_zero (a : BinaryLane.Arc h d h) (slot : 2 ≤ a.1.2.val) :
    paddedButterflyWidth D a = 0 := by
  obtain ⟨⟨cursor, i⟩, lane⟩ := a
  exact ite_eq_right (Nat.not_lt_of_ge slot)

/-- Inverse routing in the padded butterfly level keeps the slot. -/
theorem paddedButterfly_route_symm_slot (a : BinaryLane.Arc h d h) :
    ((paddedButterflyLevel hh d).route.symm a).1.2 = a.1.2 := by
  conv_rhs => rw [← (paddedButterflyLevel hh d).route.apply_symm_apply a]
  rfl

/-- The four port words of a padded assignment at an original position, in the verifier
order: outgoing stay, outgoing flip, incoming stay, incoming flip. -/
def paddedPorts (words : (a : BinaryLane.Arc h d h) → BitString (paddedButterflyWidth D a))
    (pos : Butterfly.Position h) : Fin 4 → BitString D :=
  fun i => readPaddedButterflyWord hd words (packetArc pos i)

/-- Bit `j` of port `i` is the bit of the clock assignment at the `i`-th physical arc. -/
theorem paddedPorts_apply {low r k w : ℕ}
    (words : (a : BinaryLane.Arc h d h) →
      BitString (paddedButterflyWidth (inputPortSize h low r k w) a))
    (pos : Butterfly.Position h) (i : Fin 4) (j : Fin (inputPortSize h low r k w)) :
    paddedPorts hd words pos i j =
      readPaddedButterflyBits hd words (packetArc pos i) (portIndex.symm j) := by
  unfold paddedPorts readPaddedButterflyBits
  rw [Equiv.apply_symm_apply]

private theorem ofFn_cast {a b : ℕ} (eq : a = b) (x : BitString a) :
    List.ofFn (eq ▸ x : BitString b) = List.ofFn x := by
  cases eq
  rfl

private theorem ofFn_words_congr {I : Type} {w : I → ℕ} (words : (a : I) → BitString (w a))
    {a b : I} (eq : a = b) : List.ofFn (words a) = List.ofFn (words b) := by
  subst eq
  rfl

/-- Port `i` is the word of the `i`-th selected half-wire of the numbered position. -/
theorem ofFn_paddedPorts (words : (a : BinaryLane.Arc h d h) →
      BitString (paddedButterflyWidth D a))
    (pos : Butterfly.Position h) (i : Fin 4) :
    List.ofFn (paddedPorts hd words pos i) =
      List.ofFn (words ((paddedButterflyLevel hh d).halfArc (numberedButterflyPosition h pos)
        (bucketHalfSlot (butterflyPortSlot hd) (butterflyPortSlot hd) i))) := by
  unfold paddedPorts readPaddedButterflyWord
  rw [ofFn_cast]
  refine ofFn_words_congr words ?_
  refine (paddedButterfly_bucket_arcs hh hd pos i).symm.trans ?_
  unfold paddedButterflyHalfArc Level.halfArc
  cases bucketHalfSlot (butterflyPortSlot hd) (butterflyPortSlot hd) i <;> rfl

/-- **The received bits of an old position are its four ports.** Padding slots have width
zero, so the departures and arrivals of a padded butterfly position list exactly the outgoing
stay, outgoing flip, incoming stay and incoming flip words, each of width `D`. -/
theorem levelRec_paddedButterfly
    (words : (a : BinaryLane.Arc h d h) → BitString (paddedButterflyWidth D a))
    (pos : Butterfly.Position h) :
    levelRec (paddedButterflyLevel hh d) (numberedButterflyPosition h pos) words =
      List.ofFn (portTape (paddedPorts hd words pos)) := by
  let L := paddedButterflyLevel hh d
  let u := numberedButterflyPosition h pos
  let g (s : Fin d ⊕ Fin d) : List Bool := List.ofFn (words (L.halfArc u s))
  have empty (s : Fin d ⊕ Fin d) (slot : 2 ≤ (s.elim id id).val) : g s = [] := by
    apply List.eq_nil_of_length_eq_zero
    rw [List.length_ofFn]
    apply paddedButterflyWidth_eq_zero
    cases s with
    | inl i => exact slot
    | inr i =>
      change 2 ≤ (L.route.symm ((u.1, i), u.2)).1.2.val
      rw [paddedButterfly_route_symm_slot hh]
      exact slot
  have split : levelRec L u words = (List.ofFn fun i => g (.inl i)).flatten ++
      (List.ofFn fun i => g (.inr i)).flatten := by
    have left (i : Fin d) : finSumFinEquiv.symm (Fin.castLE (Nat.le_add_right d d) i) =
        Sum.inl i := finSumFinEquiv_symm_apply_castAdd i
    have right (i : Fin d) : finSumFinEquiv.symm (Fin.natAdd d i) = Sum.inr i :=
      finSumFinEquiv_symm_apply_natAdd i
    unfold levelRec
    rw [List.ofFn_add, List.flatten_append]
    congr 1
    · exact congrArg List.flatten (congrArg List.ofFn (funext fun i =>
        ofFn_words_congr words (congrArg (L.halfArc u) (left i))))
    · exact congrArg List.flatten (congrArg List.ofFn (funext fun i =>
        ofFn_words_congr words (congrArg (L.halfArc u) (right i))))
  rw [split, flatten_ofFn_two hd _ (fun i => empty (.inl i)),
    flatten_ofFn_two hd _ (fun i => empty (.inr i)), ofFn_portTape]
  simp only [List.ofFn_succ, List.ofFn_zero, List.flatten_cons, List.flatten_nil,
    List.append_nil, List.append_assoc]
  rw [ofFn_paddedPorts hh hd, ofFn_paddedPorts hh hd, ofFn_paddedPorts hh hd,
    ofFn_paddedPorts hh hd]
  rfl

end Padded

section Templates

/-- The bucket template of an owner: the literal lead, then its old output bit by bit. -/
def portBucketTemplate (lead : List Bool) (reads : List Src) : OwnerTemplate :=
  ⟨false, lead, reads, [false], [true]⟩

/-- The relay template of an owner: the literal lead, then its old output, each bit expanded to
the framed binary word of `0` or `1`. -/
def portRelayTemplate (lead : List Bool) (reads : List Src) : OwnerTemplate :=
  ⟨true, lead, reads, delimit (encNat 0), delimit (encNat 1)⟩

/-- The template of a tagged lead on an old output: the relay template for a true tag and the
bucket template for a false tag. -/
def portTemplate (lead : Bool × List Bool) (reads : List Src) : OwnerTemplate :=
  if lead.1 then portRelayTemplate lead.2 reads else portBucketTemplate lead.2 reads

/-- The plan of a recipe for a list of tagged leads: owner `i` reads its old output
`R.oldOut[i]` after lead `i`. Missing leads are empty bucket leads. -/
def portPlan (leads : List (Bool × List Bool)) (R : LocalRecipe) : List OwnerTemplate :=
  List.ofFn fun i : Fin R.oldOut.length => portTemplate (leads.getD i (false, [])) R.oldOut[i]

/-- The starts `0, D, 2D, 3D` of the four ports in a port tape. -/
def portStarts (D : ℕ) (i : Fin 4) : ℕ :=
  i.val * D

/-- The tagged lead of the owner at an old position: at cursor zero the bucket lead of the
original bucket with port slices at `0, D, 2D, 3D`, elsewhere the relay lead with private width
`2 * w + 16`. -/
noncomputable def portLead (h low t k w : ℕ) (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w)))
    (start : RowAdjacency.Row 115 k) (u : NumberedPosition h h) : Bool × List Bool :=
  if u.1.val = 0 then
    (false, bucketLead h low t k w advice start ((numberedButterflyPosition h).symm u)
      (portStarts (inputPortSize h low 115 k w)))
  else (true, relayLead h low k w ((numberedButterflyPosition h).symm u) (2 * w + 16))

end Templates

section Machines

/-- A fixed binary machine evaluates every cursor-zero original bucket on a request whose four
port slices reference a supplied history tape (`exists_history_private_machine`), from the
threshold `threshold` on. -/
def VerifiesHistoryBucket {tapes : ℕ} {Q : Type} (threshold : ℕ)
    (tm : MultiTapeTM tapes Bool Q) : Prop :=
  ∀ {h low t r k w m hidden : ℕ} (n : ℕ) (v : Position h) (_ : v.1.val = 0)
    (cmp : RowAdjacency.Family) (control : PublicControl.Family) (alu : ExactArithmetic.Family)
    (p : List (Jobs.Instruction .exact r))
    (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w)))
    (cover : advice.length + t ≤ 2 ^ (h + low))
    (_ : ∀ j : Fin advice.length, (advice[j]).1.val = j.val)
    (start : RowAdjacency.Row r k)
    (offsetScratch : Data 267) (columnScratch : Data 544) (eventScratch : Data 238)
    (memoryScratch : Data 89) (bits : Butterfly.Arc h → Port h low r k w → Bool)
    (cut : Fin 4 → Slice hidden (inputPortSize h low r k w)) (history : BitString hidden)
    (_ : ∀ i j, (cut i).read history j = bits (packetArc v i) (portIndex.symm j)),
    let slice := Clock.bucketAdvice h low t advice v.2
    let fixedAt := inputFixed h low r k w
    let tape := inputClip h low r k w
    let L := instructionArea h low r k w slice.length p.length
    let dispatch := ProgramTape.backend L
    let head := (initialWith dispatch v low t r k inputBase fixedAt tape advice (fun _ => 0)
      offsetScratch columnScratch eventScratch memoryScratch).regs
    let frame := (historyRawFrame h low head start slice p cut, List.ofFn history)
    let T := 3878 + serializedTicks v low t r k w advice.length
    threshold ≤ n → 16 ≤ n → Fits m (fixedAt + 2 * (h + low)) →
    Fits m ((frameWords frame).length + 1) →
    (∀ i, Fits m (head i)) → Fits m (2 ^ (h + low)) → Fits m (r + 2) → k ≤ m → w + 1 ≤ m →
    Fits m (Chronological.Arithmetic.budget w) → Fits m (2 ^ k) → Fits m 13 →
    (∀ ins ∈ p, FitsFields m (fields (some ins))) →
    (frameWords frame).length + 1 ≤ n ^ 2 → T ≤ n ^ 2 → m + 1 ≤ n → hidden ≤ n ^ 2 →
    let last := tm.runFrom (tm.initCfg (requestEncoding (m, T, frame))) (n ^ 20)
    last.Halted ∧ last.output = encNat
      ((Clock.physicalNetwork (Clock.literals h low t advice)
        (Clock.length_literals advice cover) cmp control alu p start
          BucketTerminal.haltOne).tensor v bits)

/-- **One fixed machine verifies the buckets on history tapes**, with a finite state type
numbered into `ℕ`; its description is the bucket descriptor of the port plan. -/
theorem exists_verifiesHistoryBucket :
    ∃ (threshold tapes : ℕ) (Q : Type) (_ : Fintype Q) (_ : Q ↪ ℕ)
      (tm : MultiTapeTM tapes Bool Q), VerifiesHistoryBucket threshold tm := by
  obtain ⟨threshold, tapes, Q, finite, tm, machine⟩ := exists_history_private_machine
  let : Fintype Q := Fintype.ofFinite Q
  exact ⟨threshold, tapes, Q, inferInstance,
    (Fintype.equivFin Q).toEmbedding.trans Fin.valEmbedding, tm, machine⟩

local notation "P" => Memory.ordinary program

/-- Constant sources read their constants. -/
theorem readAll_map_const (env : Env) (bits : List Bool) :
    Src.readAll env (bits.map Src.const) = bits := by
  unfold Src.readAll
  rw [List.map_map]
  exact List.map_id' bits

/-- The bucket lead followed by a listed tape is the serialized history request whose four
port slices start at `starts`. -/
theorem bucketLead_append {h low t k w e : ℕ} (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w)))
    (start : RowAdjacency.Row 115 k) (pos : Position h) (starts : Fin 4 → ℕ)
    (cut : Fin 4 → Slice e (inputPortSize h low 115 k w)) (tape : BitString e)
    (hs : ∀ i, (cut i).start = starts i) :
    let slice := Clock.bucketAdvice h low t advice pos.2
    let fixedAt := inputFixed h low 115 k w
    let clip := inputClip h low 115 k w
    let dispatch := ProgramTape.backend (instructionArea h low 115 k w slice.length (P).length)
    let zero q : Data q := ⟨fun _ => 0, fun _ => 0⟩
    let head := (initialWith dispatch pos low t 115 k inputBase fixedAt clip advice
      (fun _ => 0) (zero 267) (zero 544) (zero 238) (zero 89)).regs
    let frame := (historyRawFrame h low head start slice P cut, List.ofFn tape)
    let ticks := 3878 + serializedTicks pos low t 115 k w advice.length
    requestEncoding (2 * w + 16, ticks, frame) =
      bucketLead h low t k w advice start pos starts ++ List.ofFn tape := by
  intro slice fixedAt clip dispatch zero head frame ticks
  have same := congrArg Prod.snd (bucketRequest_eq_template (t := t) advice start pos starts
    ((List.ofFn tape).map Src.const) ([], []) cut tape hs (readAll_map_const _ _).symm)
  refine same.trans ?_
  unfold bucketTemplate OwnerTemplate.request
  rw [expand_singletons, readAll_map_const]

/-- **The history bucket runs on the port tape.** At the public border profile, the history
machine halts on the bucket lead followed by the four ports of a cursor-zero original bucket,
and outputs its exact factor. -/
theorem VerifiesHistoryBucket.run_of_border_bounds {tapes : ℕ} {Q : Type} {threshold : ℕ}
    {tm : MultiTapeTM tapes Bool Q} (verified : VerifiesHistoryBucket threshold tm)
    {n size h low t k w recordCap fieldGain : ℕ}
    (profile : BorderBucketBounds n size h low t k w recordCap fieldGain)
    (hThreshold : threshold ≤ n)
    (cmp : RowAdjacency.Family) (control : PublicControl.Family) (alu : ExactArithmetic.Family)
    (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w))) (cover : advice.length + t ≤ 2 ^ (h + low))
    (dense : ∀ q : Fin advice.length, (advice[q]).1.val = q.val)
    (start : RowAdjacency.Row 115 k) (pos : Position h) (hv : pos.1.val = 0)
    (bits : Butterfly.Arc h → Port h low 115 k w → Bool)
    (fields : Fin 4 → BitString (inputPortSize h low 115 k w))
    (reads : ∀ i j, fields i j = bits (packetArc pos i) (portIndex.symm j)) :
    let lead := bucketLead h low t k w advice start pos (portStarts (inputPortSize h low 115 k w))
    let last := tm.runFrom (tm.initCfg (lead ++ List.ofFn (portTape fields))) (n ^ 20)
    last.Halted ∧ last.output = encNat
      ((Clock.physicalNetwork (Clock.literals h low t advice)
        (Clock.length_literals advice cover) cmp control alu P start
          BucketTerminal.haltOne).tensor pos bits) := by
  intro lead last
  let D := inputPortSize h low 115 k w
  let slice := Clock.bucketAdvice h low t advice pos.2
  let fixedAt := inputFixed h low 115 k w
  let clip := inputClip h low 115 k w
  let dispatch := ProgramTape.backend (instructionArea h low 115 k w slice.length (P).length)
  let zero q : Data q := ⟨fun _ => 0, fun _ => 0⟩
  let head := (initialWith dispatch pos low t 115 k inputBase fixedAt clip advice
    (fun _ => 0) (zero 267) (zero 544) (zero 238) (zero 89)).regs
  let cut := portCut D
  let frame := (historyRawFrame h low head start slice P cut, List.ofFn (portTape fields))
  let T := 3878 + serializedTicks pos low t 115 k w advice.length
  have input : lead ++ List.ofFn (portTape fields) = requestEncoding (2 * w + 16, T, frame) :=
    (bucketLead_append advice start pos (portStarts D) cut (portTape fields)
      (fun _ => rfl)).symm
  have hCut (i : Fin 4) (j : Fin D) :
      (cut i).read (portTape fields) j = bits (packetArc pos i) (portIndex.symm j) :=
    (read_portCut fields i j).trans (reads i j)
  let m := 2 * w + 16
  have hWide : Fits m (32 * 2 ^ w) := calc
    _ < 64 * 2 ^ w := Nat.mul_lt_mul_of_pos_right (by decide) (Nat.two_pow_pos _)
    _ = 2 ^ (w + 6) := by rw [Nat.pow_add]; ring
    _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) (by dsimp only [m]; omega)
  have hCap (a : ℕ) (ha : a ≤ w + 5) : Fits m (2 ^ a) := hWide.of_le
    ((Nat.pow_le_pow_right (by decide : 0 < 2) ha).trans_eq (by rw [Nat.pow_add]; ring))
  have geometry := profile.geometry.le
  have base := profile.inputBase_le
  have programLength := profile.programLength
  have hRoom : Fits m (fixedAt + 2 * (h + low)) := hWide.of_le (by
    change inputBase + 4 * inputPortSize h low 115 k w + 2 * (h + low) ≤ _
    omega)
  have hHead : ∀ i, Fits m (head i) :=
    serialized_registers_fit pos (P).length advice (fun _ => 0) cover profile.geometry
      profile.clockWidth profile.busWidth profile.inputBase_le profile.arity
      profile.programLength
  have hFrame : (frameWords frame).length + 1 ≤
      inputBase + 6 * inputPortSize h low 115 k w + 4 * (P).length := by
    let arcs := List.ofFn (packetArc pos)
    have covers (i : Fin 4) : packetArc pos i ∈ arcs := List.mem_ofFn.mpr ⟨i, rfl⟩
    rw [historyRawFrame_length head pos start slice P cut (portTape fields) bits hCut,
      ← programRawFrame_length head pos arcs covers start slice P bits]
    exact programRawFrame_length_le (t := t) head pos arcs covers start advice P bits
  have hEnd : Fits m ((frameWords frame).length + 1) := hWide.of_le (hFrame.trans (by omega))
  have hArity : Fits m (115 + 2) :=
    hWide.of_le (profile.arity.trans (Nat.le_mul_of_pos_left _ (by decide)))
  have hTime : T ≤ n ^ 2 :=
    (Nat.add_le_add_left (serializedTicks_le_portSize pos low t 115 k w advice.length) _).trans
      profile.ticks
  have hHidden : 4 * inputPortSize h low 115 k w ≤ n ^ 2 := by
    have cells := profile.cells
    omega
  have busWidth := profile.busWidth
  have clockWidth := profile.clockWidth
  unfold VerifiesHistoryBucket at verified
  have run := verified (m := m) n pos hv cmp control alu P advice cover dense start (zero 267)
    (zero 544) (zero 238) (zero 89) bits cut (portTape fields) hCut hThreshold profile.ambient
    hRoom hEnd hHead (hCap _ (by omega)) hArity (by omega) (by omega)
    (arithmetic_budget_fits_privateWidth w) (hCap _ busWidth)
    ((show Fits 4 13 by decide).mono (by omega)) profile.opcodes (hFrame.trans profile.cells)
    hTime profile.wordWidth hHidden
  change (tm.runFrom (tm.initCfg (lead ++ List.ofFn (portTape fields))) (n ^ 20)).Halted ∧
    (tm.runFrom (tm.initCfg (lead ++ List.ofFn (portTape fields))) (n ^ 20)).output = _
  rw [input]
  exact run

end Machines

section Requests

/-- A false tag gives the bucket template. -/
theorem portTemplate_false (lead : List Bool) (reads : List Src) :
    portTemplate (false, lead) reads = portBucketTemplate lead reads :=
  rfl

/-- A true tag gives the relay template. -/
theorem portTemplate_true (lead : List Bool) (reads : List Src) :
    portTemplate (true, lead) reads = portRelayTemplate lead reads :=
  rfl

/-- The bucket request is the lead followed by the read old output. -/
theorem request_portBucketTemplate (lead : List Bool) (reads : List Src) (env : Env) :
    (portBucketTemplate lead reads).request env = (false, lead ++ Src.readAll env reads) := by
  unfold portBucketTemplate OwnerTemplate.request
  rw [expand_singletons]

/-- The relay request is the lead followed by the read old output, each bit framed. -/
theorem request_portRelayTemplate (lead : List Bool) (reads : List Src) (env : Env) :
    (portRelayTemplate lead reads).request env = (true, lead ++
      (Src.readAll env reads).flatMap fun b =>
        if b then delimit (encNat 1) else delimit (encNat 0)) :=
  rfl

end Requests

section Owners

variable {h d low t k w : ℕ} {K : Type} [Field K]
  (hh : 2 ≤ h) (hd : 2 ≤ d)
  (cmp : RowAdjacency.Family) (control : PublicControl.Family) (alu : ExactArithmetic.Family)
  (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w)))
  (cover : advice.length + t ≤ 2 ^ (h + low))
  (start : RowAdjacency.Row 115 k)

local notation "P" => Memory.ordinary program
local notation "pre" => Clock.literals h low t advice
local notation "cap" => Clock.length_literals advice cover
local notation "haltOne" => (fun a => (BucketTerminal.haltOne a : K))
local notation "N" => paddedButterflyPhysicalNetwork hh hd pre cap cmp control alu P start haltOne

/-- **The bucket request on the port tape checks the bucket factor.** At a cursor-zero original
position, the history bucket accepts the bucket lead followed by the four ports exactly when the
padded old factor is one. -/
theorem portBucket_accepts {bucketTapes : ℕ} {BQ : Type} [Fintype BQ] (eBucket : BQ ↪ ℕ)
    (bucketMachine : MultiTapeTM bucketTapes Bool BQ) (relayDesc : Desc)
    {threshold n size recordCap fieldGain : ℕ}
    (bucket : VerifiesHistoryBucket threshold bucketMachine)
    (profile : BorderBucketBounds n size h low t k w recordCap fieldGain) (ready : threshold ≤ n)
    (dense : ∀ q : Fin advice.length, (advice[q]).1.val = q.val)
    (pos : Position h) (hv : pos.1.val = 0)
    (words : (a : BinaryLane.Arc h d h) →
      BitString (paddedButterflyWidth (inputPortSize h low 115 k w) a)) :
    requestAccepts (desc eBucket eBit bucketMachine) relayDesc (n ^ 20)
      (false, bucketLead h low t k w advice start pos (portStarts (inputPortSize h low 115 k w)) ++
        List.ofFn (portTape (paddedPorts hd words pos))) = true ↔
      (N).tensor (numberedButterflyPosition h pos) words = 1 := by
  obtain ⟨halt, out⟩ := bucket.run_of_border_bounds profile ready cmp control alu advice cover
    dense start pos hv (readPaddedButterflyBits hd words) (paddedPorts hd words pos)
    (paddedPorts_apply hd words pos)
  rw [requestAccepts_eq eBucket bucketMachine _ relayDesc _ _ rfl halt, decide_eq_true_eq, out,
    encNat.injective.eq_iff, paddedButterflyPhysicalNetwork_tensor,
    ← physicalBucketTensor_natCast advice cover cmp control alu P start BucketTerminal.haltOne
      pos hv]
  have bound := physicalBucketTensor_haltOne_le_one advice cover cmp control alu P start pos hv
    (readPaddedButterflyBits hd words)
  generalize ((physicalNetwork pre cap cmp control alu P start BucketTerminal.haltOne).tensor pos
    (readPaddedButterflyBits hd words)) = value at bound ⊢
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp bound with rfl | rfl <;> simp

/-- **The relay request on the port tape checks the relay factor.** At a nonzero original
cursor, the relay verifier accepts the relay lead followed by the four ports, each bit framed,
exactly when the padded old factor is one. -/
theorem portRelay_accepts {relayTapes : ℕ} {RQ : Type} [Fintype RQ] (eRelay : RQ ↪ ℕ)
    (relayMachine : MultiTapeTM relayTapes Bool RQ) (bucketDesc : Desc)
    {threshold n size recordCap fieldGain : ℕ}
    (relay : VerifiesOldRelay threshold relayMachine)
    (profile : BorderBucketBounds n size h low t k w recordCap fieldGain) (ready : threshold ≤ n)
    (pos : Position h) (hv : pos.1.val ≠ 0)
    (words : (a : BinaryLane.Arc h d h) →
      BitString (paddedButterflyWidth (inputPortSize h low 115 k w) a)) :
    requestAccepts bucketDesc (desc eRelay eBit relayMachine) (n ^ 20)
      (true, relayLead h low k w pos (2 * w + 16) ++
        (List.ofFn (portTape (paddedPorts hd words pos))).flatMap fun b =>
          if b then delimit (encNat 1) else delimit (encNat 0)) = true ↔
      (N).tensor (numberedButterflyPosition h pos) words = 1 := by
  let fields := paddedPorts hd words pos
  let bits := readPaddedButterflyBits hd words
  have reads : ∀ i j, fields i j = bits (packetArc pos i) (portIndex.symm j) :=
    paddedPorts_apply hd words pos
  have fit := relayBudget_of_border profile pos fields
  have ports : List.ofFn (portTape fields) =
      (List.finRange 4).flatMap fun i => List.ofFn (fields i) := by
    rw [ofFn_portTape, List.flatMap_def, List.ofFn_eq_map]
  have relayInput : relayWords pos fields =
      List.ofFn (RelayScan.initial (RelayScan.physical pos.1 low
        (tickWidth 115 k w + memoryWidth h low w) relayBase) (fun _ => 0)).regs ++
      ((List.finRange 4).flatMap fun i => List.ofFn (fields i)).map Bool.toNat := by
    simp only [relayWords, List.map_flatMap, List.map_ofFn]
    rfl
  have word : relayLead h low k w pos (2 * w + 16) ++
      ((List.ofFn (portTape fields)).flatMap fun b =>
        if b then delimit (encNat 1) else delimit (encNat 0)) =
      RelayScan.requestEncoding (2 * w + 16, 55 * inputPortSize h low 115 k w + 58,
        relayWords pos fields) := by
    rw [ports, relayInput]
    simp only [RelayScan.requestEncoding, encProd_apply, encList_append, encList_map_toNat,
      relayLead, List.append_assoc]
  unfold VerifiesOldRelay at relay
  obtain ⟨halted, verdict⟩ := relay (K := K) n pre cap cmp control alu P start pos hv bits fields
    reads ready fit.room fit.input fit.cells fit.ticks fit.width fit.encoded
  change requestAccepts bucketDesc (desc eRelay eBit relayMachine) (n ^ 20)
    (true, relayLead h low k w pos (2 * w + 16) ++
      ((List.ofFn (portTape fields)).flatMap fun b =>
        if b then delimit (encNat 1) else delimit (encNat 0))) = true ↔ _
  rw [word, requestAccepts_eq eRelay relayMachine bucketDesc _ _ _ rfl halted, decide_eq_true_eq,
    paddedButterflyPhysicalNetwork_tensor]
  exact verdict

variable {W E : Type} {src dst : E → W} {M : WidthNetwork src dst K}
  {place : NumberedPosition h h → W} {A : W → Type}
  {eval : PreparedContraction (paddedButterflyPhysicalNetwork hh hd
    (Clock.literals h low t advice) (Clock.length_literals advice cover) cmp control alu
    (Memory.ordinary program) start (fun a => (BucketTerminal.haltOne a : K))) M place A}
  {v : W} {R : LocalRecipe} {scalars : ℕ} {scalar : Fin scalars → K}
  {bank : eval.ScalarBank v scalar} {recOf : ((e : E) → BitString (M.width e)) → List Bool}
  {order : A v ≃ Fin R.fields.length} {owners : {u // place u = v} ≃ Fin R.oldOut.length}

/-- **The old output of an owner reads its four ports.** For a recipe representing the
prepared contraction with the received bits `levelRec` of the padded butterfly level, the old
output of an owner reads the port tape of its old assignment. -/
theorem readAll_oldOut
    (rep : Represents R eval v bank recOf
      (fun u bits => levelRec (paddedButterflyLevel hh d) u.val bits) order owners)
    (z : eval.Hidden v) (bits : (e : E) → BitString (M.width e)) (u : {u // place u = v}) :
    Src.readAll (List.ofFn (rep.word z), recOf bits) R.oldOut[owners u] =
      List.ofFn (portTape (paddedPorts hd (eval.oldAssignment v z bits u)
        ((numberedButterflyPosition h).symm u.val))) := by
  rw [← rep.old z bits u]
  have read := levelRec_paddedButterfly hh hd (D := inputPortSize h low 115 k w)
    (eval.oldAssignment v z bits u) ((numberedButterflyPosition h).symm u.val)
  rw [Equiv.apply_symm_apply] at read
  exact read

/-- **Port `p` of an owner is the slice `[p * D, (p + 1) * D)` of its old output.** The port is
the word of the `p`-th physical arc of the old assignment, in the verifier order. -/
theorem oldOut_port_read
    (rep : Represents R eval v bank recOf
      (fun u bits => levelRec (paddedButterflyLevel hh d) u.val bits) order owners)
    (z : eval.Hidden v) (bits : (e : E) → BitString (M.width e)) (u : {u // place u = v})
    (p : Fin 4) :
    ((Src.readAll (List.ofFn (rep.word z), recOf bits) R.oldOut[owners u]).drop
        (p.val * inputPortSize h low 115 k w)).take (inputPortSize h low 115 k w) =
      List.ofFn (readPaddedButterflyWord hd (eval.oldAssignment v z bits u)
        (packetArc ((numberedButterflyPosition h).symm u.val) p)) := by
  rw [readAll_oldOut hh hd cmp control alu advice cover start rep z bits u]
  exact drop_take_ofFn_portTape _ p

/-- Every old output of a representing recipe has exactly the four port widths. -/
theorem length_oldOut
    (rep : Represents R eval v bank recOf
      (fun u bits => levelRec (paddedButterflyLevel hh d) u.val bits) order owners)
    (i : Fin R.oldOut.length) : R.oldOut[i].length = 4 * inputPortSize h low 115 k w := by
  let z := rep.word.symm fun _ => false
  let bits : (e : E) → BitString (M.width e) := fun _ _ => false
  have read := congrArg List.length
    (readAll_oldOut hh hd cmp control alu advice cover start rep z bits (owners.symm i))
  rw [Src.length_readAll, List.length_ofFn] at read
  simpa only [Equiv.apply_symm_apply] using read

/-- **The owner verdict of the port plan checks the old factors.** For a recipe representing the
prepared contraction with received bits `levelRec`, with the public border profile at clock `n`
and the lead `portLead` of each owner in owner order, the owner verdict of `portPlan` on the
hidden word and the received bits accepts exactly when every original factor of the terminal
fiber is one. -/
theorem ownerVerdict_portPlan_iff {bucketTapes relayTapes : ℕ} {BQ RQ : Type}
    [Fintype BQ] [Fintype RQ] (eBucket : BQ ↪ ℕ) (eRelay : RQ ↪ ℕ)
    (bucketMachine : MultiTapeTM bucketTapes Bool BQ)
    (relayMachine : MultiTapeTM relayTapes Bool RQ)
    {bucketThreshold relayThreshold n size recordCap fieldGain : ℕ}
    (bucket : VerifiesHistoryBucket bucketThreshold bucketMachine)
    (relay : VerifiesOldRelay relayThreshold relayMachine)
    (profile : BorderBucketBounds n size h low t k w recordCap fieldGain)
    (bucketReady : bucketThreshold ≤ n) (relayReady : relayThreshold ≤ n)
    (dense : ∀ q : Fin advice.length, (advice[q]).1.val = q.val)
    (rep : Represents R eval v bank recOf
      (fun u bits => levelRec (paddedButterflyLevel hh d) u.val bits) order owners)
    (leads : List (Bool × List Bool))
    (hleads : ∀ u, leads.getD (owners u) (false, []) = portLead h low t k w advice start u.val)
    (z : eval.Hidden v) (bits : (e : E) → BitString (M.width e)) :
    ownerVerdict (desc eBucket eBit bucketMachine) (desc eRelay eBit relayMachine) n
        (portPlan leads R) (List.ofFn (rep.word z), recOf bits) = true ↔
      ∀ u : {u // place u = v}, (N).tensor u.val (eval.oldAssignment v z bits u) = 1 := by
  let bucketDesc := desc eBucket eBit bucketMachine
  let relayDesc := desc eRelay eBit relayMachine
  let env : Env := (List.ofFn (rep.word z), recOf bits)
  have point (u : {u // place u = v}) :
      requestAccepts bucketDesc relayDesc (n ^ 20)
          ((portTemplate (leads.getD (owners u) (false, [])) R.oldOut[owners u]).request env) =
        true ↔ (N).tensor u.val (eval.oldAssignment v z bits u) = 1 := by
    have tape := readAll_oldOut hh hd cmp control alu advice cover start rep z bits u
    let pos := (numberedButterflyPosition h).symm u.val
    have back : numberedButterflyPosition h pos = u.val := Equiv.apply_symm_apply _ _
    rw [hleads u]
    unfold portLead
    by_cases cursor : u.val.1.val = 0
    · rw [ite_eq_left cursor, portTemplate_false, request_portBucketTemplate, tape]
      have accepts := portBucket_accepts (K := K) hh hd cmp control alu advice cover start eBucket
        bucketMachine relayDesc bucket profile bucketReady dense pos cursor
        (eval.oldAssignment v z bits u)
      rw [back] at accepts
      exact accepts
    · rw [ite_eq_right cursor, portTemplate_true, request_portRelayTemplate, tape]
      have accepts := portRelay_accepts (K := K) hh hd cmp control alu advice cover start eRelay
        relayMachine bucketDesc relay profile relayReady pos cursor
        (eval.oldAssignment v z bits u)
      rw [back] at accepts
      exact accepts
  unfold ownerVerdict batchAccepts portPlan
  rw [List.map_ofFn]
  change (List.ofFn fun i : Fin R.oldOut.length =>
      (portTemplate (leads.getD i (false, [])) R.oldOut[i]).request env).all
    (requestAccepts bucketDesc relayDesc (n ^ 20)) = true ↔ _
  rw [List.all_eq_true]
  constructor
  · intro all u
    exact (point u).mp (all _ (List.mem_ofFn.mpr ⟨owners u, rfl⟩))
  · intro all request member
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp member
    have accepts := (point (owners.symm i)).mpr (all _)
    simpa only [Equiv.apply_symm_apply] using accepts

open Cslib.Circuits.Arithmetic.ParseTable CompressorClaims in
/-- **The terminal tensor counts the guesses accepted with port owner checks.** For a recipe
representing the prepared contraction with received bits `levelRec`, the terminal tensor is the
claim-weighted sum of the numbers of guesses accepted by `recipeVerdict` whose old factors are
the owner verdict of the port plan with the leads `portLead`. -/
theorem tensor_eq_portRecipeCounts {bucketTapes relayTapes : ℕ} {BQ RQ : Type}
    [Fintype BQ] [Fintype RQ] (eBucket : BQ ↪ ℕ) (eRelay : RQ ↪ ℕ)
    (bucketMachine : MultiTapeTM bucketTapes Bool BQ)
    (relayMachine : MultiTapeTM relayTapes Bool RQ)
    {bucketThreshold relayThreshold n size recordCap fieldGain digits padded : ℕ}
    (bucket : VerifiesHistoryBucket bucketThreshold bucketMachine)
    (relay : VerifiesOldRelay relayThreshold relayMachine)
    (profile : BorderBucketBounds n size h low t k w recordCap fieldGain)
    (bucketReady : bucketThreshold ≤ n) (relayReady : relayThreshold ≤ n)
    (dense : ∀ q : Fin advice.length, (advice[q]).1.val = q.val)
    (rep : Represents R eval v bank recOf
      (fun u bits => levelRec (paddedButterflyLevel hh d) u.val bits) order owners)
    (leads : List (Bool × List Bool))
    (hleads : ∀ u, leads.getD (owners u) (false, []) = portLead h low t k w advice start u.val)
    (bits : (e : E) → BitString (M.width e)) (fits : R.hidden ≤ padded)
    (width : ∀ z j, eval.claim v bank z bits j < 2 ^ digits) :
    M.tensor v bits = ∑ c : Claim scalars digits,
      (Nat.card {g : BitString padded //
          recipeVerdict R (ownerVerdict (desc eBucket eBit bucketMachine)
            (desc eRelay eBit relayMachine) n (portPlan leads R)) padded
            (CompressorClaimRow.words c) (recOf bits) (List.ofFn g) = true} : K) *
        ∏ j, scalar j ^ (c j).val :=
  tensor_eq_recipeCounts rep bits
    (fun z => ∀ u : {u // place u = v}, (N).tensor u.val (eval.oldAssignment v z bits u) = 1)
    _ (fun z => ownerVerdict_portPlan_iff hh hd cmp control alu advice cover start eBucket
      eRelay bucketMachine relayMachine bucket relay profile bucketReady relayReady dense rep
      leads hleads z bits)
    fits width
    (fun z => paddedButterfly_oldProduct_eq_indicator hh hd pre cap cmp control alu P start
      eval v z bits)

end Owners

end Cslib.Circuits.Frontier.ShrinkPacking.Recipe
