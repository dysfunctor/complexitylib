/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.VerifierDiagramContraction
import all CslibFrontier.Computability.WordRAM.Trace.PackedAugmentedPublicCount
import all CslibFrontier.Computability.WordRAM.Trace.PackedPublicCount
import all CslibFrontier.Computability.WordRAM.Trace.PackedGraphContraction
import all CslibFrontier.Computability.WordRAM.Trace.VerifierDiagramRows
import all CslibFrontier.Computability.WordRAM.Trace.PublicGraph
import all CslibFrontier.Computability.WordRAM.Trace.RowAdjacency

/-!
# The pins of the augmented verifier diagram are the writer's acceptance

`packedAugmentedOutputCount` gates its exterior weight on four tests: the main clock's check
bits and verdict together with a halt with value one in its last guessed row, the auxiliary
clock's check bits, a halt with value one in the auxiliary clock's last guessed row, and the
overall verdict. The verifier diagram of `augmentedExteriorSpec` moves the two halt tests to
input pins (`haltRowPins` on the status and value words of each clock's last row) and the bit
tests to output pins. When `0 < t`, both clocks have a last guessed row, and the two
formulations agree. At `t = 0` the main clock's terminal row is its public start row, so the
packed count vanishes while the halt pins are vacuous.

* `haltRowPins_iff`: the halt pins of the last row hold exactly when that row decodes to a halt
  with value one.
* `packedAugmentedOutputCount_eq_sum_pinned`: the summand of `packedAugmentedOutputCount` with
  its tests moved to the pins.
* `sum_augmented_inputPinned`: the inputs that agree with the input pins are indexed by both
  clocks' slots and guessed rows and the stream bits.
* `sum_packedAugmentedOutputCount_eq_pinned`: the left side of the public count identity of
  `exists_packedAugmented_with_processor` is the right side of
  `sum_verifierDiagram_signedContraction_stream`.
-/

public section

namespace Cslib.WordRAM.Probe.NativeTraceCheck

open Circuits Circuits.Boolean Turing.MultiTapeTM Turing.MultiTapeTM.Universal
open RegisterTrace RegisterTrace.Jobs RegisterTrace.Jobs.Writer
open RegisterTrace.Compiler RegisterTrace.Compiler.PairSweep RegisterTrace.Compiler.VerifierDiagram
open RegisterTrace.Compiler.PublicCount RegisterTrace.Compiler.RowAdjacency
open RegisterTrace.Compiler.PublicBuses RegisterTrace.Compiler.EventOutput
open RegisterTrace.Compiler.PublicClock RegisterTrace.Compiler.OutputBuses
open RegisterTrace.Compiler.PublicWiring

section Pins

/-- Agreement with concatenated pins is agreement with both parts. -/
private theorem pinned_append {m k : ℕ} (p : Fin m → Option Bool) (q : Fin k → Option Bool)
    (x : BitString m) (z : BitString k) :
    (∀ i, (Fin.append p q i).getD (Fin.append x z i) = Fin.append x z i) ↔
      (∀ i, (p i).getD (x i) = x i) ∧ ∀ i, (q i).getD (z i) = z i := by
  rw [Fin.forall_fin_add]
  simp only [Fin.append_left, Fin.append_right]

/-- Agreement with pins that fix every bit is equality. -/
private theorem pinned_some {m : ℕ} (c x : BitString m) :
    (∀ i, (some (c i)).getD (x i) = x i) ↔ x = c := by
  simp only [Option.getD_some]
  exact ⟨fun h => funext fun i => (h i).symm, fun h i => h ▸ rfl⟩

/-- A row decodes to a halt with value one exactly when its status and value words are one. -/
private theorem readRow_eq_halt_one {r k : ℕ} (y : Row r k) :
    readRow y = some (.halt 1) ↔ (y .status).val = 1 ∧ (y .value).val = 1 := by
  unfold readRow
  split <;> simp_all

/-- The terminal row of a nonempty sequence of guessed rows is its last row. -/
private theorem terminalRow_succ_last {r k t : ℕ} (start : Row r k) (ys : Fin (t + 1) → Row r k) :
    terminalRow start ys = ys (Fin.last t) := by
  unfold terminalRow
  rw [← Fin.succ_last, Fin.cons_succ]

/-- The halt pins of the last row hold exactly when the last guessed row decodes to a halt with
value one. -/
theorem haltRowPins_iff {r k t : ℕ} (hk : 0 < k) (ht : 0 < t) (start : Row r k)
    (y : BitString (t * ((r + 2) * k))) :
    (∀ i, (haltRowPins r k t i).getD (y i) = y i) ↔
      readRow (terminalRow start (rowBits r k t y)) = some (.halt 1) := by
  obtain ⟨t, rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
  rw [terminalRow_succ_last, readRow_eq_halt_one]
  let row := rowBits r k (t + 1) y (Fin.last t)
  have hrow (c : Fin (r + 2)) : BitString.block (BitString.block y (Fin.last t)) c =
      (BitString.equivFin k).symm (row (columnAt c)) := by
    rw [← block_packedRow, ← block_rowBits_symm, Equiv.symm_apply_apply]
  have hone : ((1 : Fin (2 ^ k)) : ℕ) = 1 := by
    have : 1 < 2 ^ k := Nat.one_lt_two_pow (by omega)
    simp [Nat.mod_eq_of_lt this]
  have h0 : columnAt (0 : Fin (r + 2)) = .status := rfl
  have h1 : columnAt (1 : Fin (r + 2)) = .value := rfl
  have hval (a : Fin (2 ^ k)) : a.val = 1 ↔ (BitString.equivFin k).symm a =
      (BitString.equivFin k).symm 1 := by
    rw [(BitString.equivFin k).symm.injective.eq_iff, Fin.ext_iff, hone]
  change (∀ i, _) ↔ (row .status).val = 1 ∧ (row .value).val = 1
  rw [hval, hval, ← h0, ← h1, ← hrow, ← hrow]
  constructor
  · intro h
    have hc (c : Fin (r + 2)) (hc : c.val < 2) :
        BitString.block (BitString.block y (Fin.last t)) c =
          (BitString.equivFin k).symm 1 := funext fun b => by
      have := h (finProdFinEquiv (Fin.last t, finProdFinEquiv (c, b)))
      simp only [haltRowPins, BitString.blocksEquiv_symm_apply, Equiv.symm_apply_apply,
        Fin.val_last, hc, and_true, ite_true, Option.getD_some] at this
      exact this.symm
    exact ⟨hc 0 (by simp), hc 1 (by simp)⟩
  · rintro ⟨hs, hv⟩ i
    obtain ⟨⟨j, m⟩, rfl⟩ := finProdFinEquiv.surjective i
    obtain ⟨⟨c, b⟩, rfl⟩ := finProdFinEquiv.surjective m
    simp only [haltRowPins, BitString.blocksEquiv_symm_apply, Equiv.symm_apply_apply]
    split_ifs with hjc
    · obtain rfl : j = Fin.last t := Fin.ext (by simp; omega)
      have hc : c = 0 ∨ c = 1 := by
        rcases c with ⟨_ | _ | c, hc'⟩
        · exact .inl rfl
        · exact .inr (Fin.ext (by simp))
        · exact absurd hjc.2 (by simp)
      rcases hc with rfl | rfl
      · exact (congrFun hs b).symm
      · exact (congrFun hv b).symm
    · rfl

/-- Check bits stored as one-bit words of blocks are all set exactly when every bit is set. -/
private theorem blockChecks_iff {t q : ℕ} (v : BitString (t * (q * 1))) :
    (∀ j i, BitString.block (BitString.block v j) i 0 = true) ↔ ∀ m, v m = true := by
  refine ⟨fun h m => ?_, fun h j i => h _⟩
  obtain ⟨⟨j, m⟩, rfl⟩ := finProdFinEquiv.surjective m
  obtain ⟨⟨i, b⟩, rfl⟩ := finProdFinEquiv.surjective m
  obtain rfl : b = 0 := Subsingleton.elim _ _
  exact h j i

/-- The main clock's exterior decodes to a halt with value one exactly when its check bits and
final verdict are set and its last guessed row halts with value one. -/
private theorem exteriorPath_halt_iff {r : ℕ} (w t : ℕ) (s : Registers r)
    (y : BitString (t * rowWidth r (busWidth r w s.pc t)))
    (e : BitString (t * ((r + 2) * 1) + t * outputWidth w + 1)) :
    (∃ z, exteriorPath w t s y e = some z ∧ z.result = .halt 1) ↔
      (∀ m, e (Fin.castSucc (Fin.castAdd (t * outputWidth w) m)) = true) ∧
        e (Fin.last _) = true ∧
        readRow (terminalRow (initialRow (busWidth r w s.pc t) s)
          (rowBits r (busWidth r w s.pc t) t y)) = some (.halt 1) := by
  unfold exteriorPath
  dsimp only
  rw [← blockChecks_iff]
  split_ifs with h1 h2
  · simp only [Option.map_eq_some_iff]
    constructor
    · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      exact ⟨h1, h2, hv⟩
    · rintro ⟨-, -, hv⟩
      exact ⟨_, ⟨_, hv, rfl⟩, rfl⟩
  · simp [h2]
  · constructor
    · rintro ⟨_, h, _⟩
      exact absurd h (by simp)
    · exact fun h => absurd h.1 h1

end Pins

section Acceptance

/-- The last entry of a concatenation with one entry. -/
private theorem append_last {α : Type*} {m : ℕ} (u : Fin m → α) (v : Fin 1 → α) :
    Fin.append u v (Fin.last m) = v 0 :=
  Fin.append_right u v 0

/-- The entries of a concatenation with one entry before the last. -/
private theorem append_castSucc {α : Type*} {m : ℕ} (u : Fin m → α) (v : Fin 1 → α)
    (i : Fin m) : Fin.append u v (Fin.castSucc i) = u i :=
  Fin.append_left u v i

variable {r : ℕ} (w n t : ℕ) (s : Registers r)

/-- The augmented output pins hold exactly when both clocks' check bits, the main verdict and
the overall verdict are set. -/
private theorem augmented_outputPinned_iff
    (out : BitString (((t * ((r + 2) * 1) + t * outputWidth (w + 1) + 1) +
      (writerTicks (w + 1) n t * ((40 + 2) * 1) +
        writerTicks (w + 1) n t * outputWidth (w + 1))) +
      StreamPipeline.bitCount (w + 1) n t + 1)) :
    let u := writerTicks (w + 1) n t
    let clocks := out ∘ Fin.castSucc ∘ Fin.castAdd (StreamPipeline.bitCount (w + 1) n t)
    let main := clocks ∘ Fin.castAdd (u * ((40 + 2) * 1) + u * outputWidth (w + 1))
    let aux := clocks ∘ Fin.natAdd (t * ((r + 2) * 1) + t * outputWidth (w + 1) + 1)
    (augmentedExteriorSpec w n t s).OutputPinned (augmentedReadOutputIndex r (w + 1) n t) out ↔
      ((∀ m, main (Fin.castSucc (Fin.castAdd (t * outputWidth (w + 1)) m)) = true) ∧
        main (Fin.last _) = true) ∧
      (∀ m, aux (Fin.castAdd (u * outputWidth (w + 1)) m) = true) ∧ out (Fin.last _) = true := by
  intro u clocks main aux
  have hne (j : Fin _) (i) : ¬ augmentedReadOutputIndex r (w + 1) n t i =
      Fin.castSucc (Fin.castAdd (StreamPipeline.bitCount (w + 1) n t) j) := by
    intro h
    have hj := j.isLt
    rw [Fin.ext_iff] at h
    simp only [augmentedReadOutputIndex, Fin.val_castSucc, Fin.val_castAdd, Fin.val_natAdd] at h
    omega
  have hlast (i) : augmentedReadOutputIndex r (w + 1) n t i ≠ Fin.last _ := by
    intro h
    have := congrArg Fin.val h
    simp [augmentedReadOutputIndex] at this
    omega
  change (∀ j, _) ↔ _
  rw [Fin.forall_iff_castSucc, Fin.forall_fin_add]
  have hstream (j) : ¬ ∀ i, ¬ augmentedReadOutputIndex r (w + 1) n t i =
      Fin.castSucc (Fin.natAdd _ j) := fun h => h j rfl
  simp only [hne, hlast, hstream, ne_eq, not_false_eq_true, implies_true, forall_const,
    false_imp_iff, and_true]
  dsimp only [augmentedExteriorSpec]
  simp only [append_last, append_castSucc, Fin.append_left, Option.getD_some]
  rw [Fin.forall_fin_add]
  simp only [Fin.append_left, Fin.append_right]
  rw [Fin.forall_iff_castSucc]
  simp only [append_last, append_castSucc]
  rw [Fin.forall_fin_add, Fin.forall_fin_add]
  simp only [Fin.append_left, Fin.append_right, Option.getD_some, Option.getD_none,
    implies_true, and_true, main, aux, clocks, Function.comp_apply]
  exact ⟨fun ⟨h1, ⟨h2, h3⟩, h4⟩ => ⟨⟨fun m => (h3 m).symm, h2.symm⟩, fun m => (h4 m).symm, h1.symm⟩,
    fun ⟨⟨h3, h2⟩, h4, h1⟩ => ⟨h1.symm, ⟨h2.symm, fun m => (h3 m).symm⟩, fun m => (h4 m).symm⟩⟩

/-- The augmented input pins hold on the inputs of both clocks exactly when the last guessed
row of each clock carries the halt pins: the public start rows always agree with theirs. -/
private theorem augmented_inputPinned_iff (xs : Fin t → BinaryChoice.Slot (w + 1))
    (y : BitString (t * rowWidth r (busWidth r (w + 1) s.pc t)))
    (slots : Fin (writerTicks (w + 1) n t) → BinaryChoice.Slot (w + 1))
    (ys : WriterRows (w + 1) n t) (bs : BitString (StreamPipeline.bitCount (w + 1) n t)) :
    (augmentedExteriorSpec w n t s).InputPinned (Fin.append (Fin.append (graphInput s xs y)
        (graphInput (writerInitial r (w + 1) n t) slots ys)) bs) ↔
      (∀ i, (haltRowPins r (busWidth r (w + 1) s.pc t) t i).getD (y i) = y i) ∧
        ∀ i, (haltRowPins 40 (busWidth 40 (w + 1) 0 (writerTicks (w + 1) n t))
          (writerTicks (w + 1) n t) i).getD (ys i) = ys i := by
  change (∀ i, _) ↔ _
  dsimp only [augmentedExteriorSpec, graphInput, clockInputPins]
  rw [pinned_append, pinned_append, pinned_append, pinned_append, pinned_append, pinned_append]
  simp only [Option.getD_none, Option.getD_some, implies_true, and_true, true_and]

/-- Moving two conjuncts of a test to an outer test. -/
private theorem ite_accept {α : Type*} [Zero α] (A B C D Y Z : Prop)
    [Decidable ((A ∧ B ∧ Y) ∧ C ∧ Z ∧ D)] [Decidable (Y ∧ Z)] [Decidable ((A ∧ B) ∧ C ∧ D)]
    (x : α) :
    (if (A ∧ B ∧ Y) ∧ C ∧ Z ∧ D then x else 0) =
      if Y ∧ Z then (if (A ∧ B) ∧ C ∧ D then x else 0) else 0 := by
  by_cases hY : Y <;> by_cases hZ : Z <;> simp [hY, hZ]

open scoped Classical in
/-- The exterior weight of `packedAugmentedOutputCount` vanishes unless both clocks' last rows
carry the halt pins. Then it is the stream weight, gated by the augmented output pins. -/
private theorem exteriorWeight_eq (ht : 0 < t)
    (y : BitString (t * rowWidth r (busWidth r (w + 1) s.pc t)))
    (ys : WriterRows (w + 1) n t) (f : BitString (StreamPipeline.bitCount (w + 1) n t) → ℤ)
    (out : BitString (((t * ((r + 2) * 1) + t * outputWidth (w + 1) + 1) +
      (writerTicks (w + 1) n t * ((40 + 2) * 1) +
        writerTicks (w + 1) n t * outputWidth (w + 1))) +
      StreamPipeline.bitCount (w + 1) n t + 1)) :
    exteriorWeight s y (writerInitial r (w + 1) n t) ys f out =
      if (∀ i, (haltRowPins r (busWidth r (w + 1) s.pc t) t i).getD (y i) = y i) ∧
          ∀ i, (haltRowPins 40 (busWidth 40 (w + 1) 0 (writerTicks (w + 1) n t))
            (writerTicks (w + 1) n t) i).getD (ys i) = ys i then
        if (augmentedExteriorSpec w n t s).OutputPinned (augmentedReadOutputIndex r (w + 1) n t)
            out then f (out ∘ augmentedReadOutputIndex r (w + 1) n t) else 0
      else 0 := by
  have hu : 0 < writerTicks (w + 1) n t := by unfold writerTicks; omega
  have hk (r' pc u : ℕ) : 0 < busWidth r' (w + 1) pc u := by unfold busWidth; omega
  have e1 := haltRowPins_iff (hk _ _ _) ht (initialRow _ s) y
  have e2 := haltRowPins_iff (hk _ _ _) hu (initialRow _ (writerInitial r (w + 1) n t)) ys
  have e3 := augmented_outputPinned_iff w n t s out
  have e4 := exteriorPath_halt_iff (w + 1) t s y
  dsimp only at e3
  unfold exteriorWeight
  dsimp only
  have e5 := blockChecks_iff ((((out ∘ Fin.castSucc ∘
    Fin.castAdd (StreamPipeline.bitCount (w + 1) n t)) ∘
      Fin.natAdd (t * ((r + 2) * 1) + t * outputWidth (w + 1) + 1)) ∘
        Fin.castAdd (writerTicks (w + 1) n t * outputWidth (w + 1))))
  simp only [e4, e5, ← e1, ← e2, e3]
  exact ite_accept _ _ _ _ _ _ _

end Acceptance

section Count

/-- The packed graph contraction with the zero exterior weight vanishes. -/
private theorem packedGraphContraction_zero {a o : ℕ} (c : Circuit signature a o)
    (program : Desc) (width base gateSource tagBase : ℕ) (rest : ℕ → ℕ) (x : BitString a) :
    packedGraphContraction c program width base gateSource tagBase rest x (fun _ => 0) = 0 := by
  unfold packedGraphContraction
  simp

/-- **The augmented count with the verifier pins.** For `0 < t`, the summand of
`packedAugmentedOutputCount` at the auxiliary witness `(slots, ys, bs)` is the packed graph
contraction at the augmented input if that input agrees with the input pins of
`augmentedExteriorSpec`, and zero otherwise. Its exterior weight is the stream weight, gated by
the output pins. That is, the halt test of both clocks' last rows moves to the input pins, and
the check bits and verdicts move to the output pins. -/
theorem packedAugmentedOutputCount_eq_sum_pinned (emit : EventOutput.Family)
    (addr : AddressFamily) (sel : SelectFamily) (cmp : RowAdjacency.Family)
    (family : PublicControl.Family) (alu : ExactArithmetic.Family) {r : ℕ} (w n t : ℕ)
    (p : List (Instruction .exact r)) (s : Registers r)
    (advice : List (Fin (2 ^ ((w + 1) + 1)) × Fin (2 ^ (w + 1))))
    (dst : Fin 23) (h : WriterFits r (w + 1) n t)
    (program : Desc) (width base gateSource tagBase : ℕ) (rest : ℕ → ℕ)
    (xs : Fin t → BinaryChoice.Slot (w + 1))
    (y : BitString (t * rowWidth r (busWidth r (w + 1) s.pc t)))
    (f : BitString (StreamPipeline.bitCount (w + 1) n t) → ℤ) (ht : 0 < t) :
    let G := augmentedGraphCircuit emit addr sel cmp family alu w n t p s advice dst h
    let spec := augmentedExteriorSpec w n t s
    let pins := augmentedReadOutputIndex r (w + 1) n t
    packedAugmentedOutputCount emit addr sel cmp family alu w n t p s advice dst h
        program width base gateSource tagBase rest xs y f =
      ∑ slots : Fin (writerTicks (w + 1) n t) → BinaryChoice.Slot (w + 1),
        ∑ ys : WriterRows (w + 1) n t, ∑ bs : BitString (StreamPipeline.bitCount (w + 1) n t),
          let x := Fin.append (Fin.append (graphInput s xs y)
            (graphInput (writerInitial r (w + 1) n t) slots ys)) bs
          if spec.InputPinned x then
            packedGraphContraction G program width base gateSource tagBase rest x fun out =>
              if spec.OutputPinned pins out then f (out ∘ pins) else 0
          else 0 := by
  intro G spec pins
  unfold packedAugmentedOutputCount
  dsimp only
  refine Finset.sum_congr rfl fun slots _ => Finset.sum_congr rfl fun ys _ =>
    Finset.sum_congr rfl fun bs _ => ?_
  have hiff := augmented_inputPinned_iff w n t s xs y slots ys bs
  split_ifs with hpin
  · congr 1
    funext out
    rw [exteriorWeight_eq w n t s ht, ite_eq_left (hiff.mp hpin)]
  · have hzero : exteriorWeight s y (writerInitial r (w + 1) n t) ys f = fun _ => 0 :=
      funext fun out => by rw [exteriorWeight_eq w n t s ht, ite_eq_right (mt hiff.mpr hpin)]
    rw [hzero]
    exact packedGraphContraction_zero _ _ _ _ _ _ _ _

/-- Every tuple of `m + k` entries is a concatenation. -/
private theorem exists_append {α : Type*} {m k : ℕ} (x : Fin (m + k) → α) :
    ∃ u v, Fin.append u v = x :=
  ⟨_, _, Fin.append_castAdd_natAdd⟩

/-- Concatenation is injective in both parts. -/
private theorem append_inj {α : Type*} {m k : ℕ} {u u' : Fin m → α} {v v' : Fin k → α}
    (h : Fin.append u v = Fin.append u' v') : u = u' ∧ v = v' :=
  Prod.mk.inj ((Fin.appendEquiv m k).injective (a₁ := (u, v)) (a₂ := (u', v')) h)

/-- The bits of the slots are a bijection. -/
private theorem slotBits_bijective (w t : ℕ) :
    Function.Bijective (slotBits (w := w) (t := t)) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun xs xs' hx => funext fun j => ?_, ?_⟩
  · have hj := congrArg (fun z => BitString.block z j) hx
    simp only [slotBits, BitString.block_blocksEquiv_symm] at hj
    obtain ⟨h2, h1⟩ := append_inj hj
    exact Prod.ext (congrFun h1 0) ((BitString.equivFin w).symm.injective h2)
  · simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
    rw [← pow_succ', ← pow_mul, mul_comm]

/-- **Reindexing the pinned inputs.** Summing over the augmented inputs that agree with the
input pins of `augmentedExteriorSpec` is summing over both clocks' slots, guessed rows and the
stream bits: the public start rows are pinned, and the slot bits are a bijection. -/
theorem sum_augmented_inputPinned {r : ℕ} (w n t : ℕ) (s : Registers r)
    (F : BitString ((clockWidth (rowWidth r (busWidth r (w + 1) s.pc t)) ((w + 1) + 1) t +
        clockWidth (rowWidth 40 (busWidth 40 (w + 1) 0 (writerTicks (w + 1) n t))) ((w + 1) + 1)
          (writerTicks (w + 1) n t)) + StreamPipeline.bitCount (w + 1) n t) → ℤ) :
    let spec := augmentedExteriorSpec w n t s
    ∑ x, (if spec.InputPinned x then F x else 0) =
      ∑ xs : Fin t → BinaryChoice.Slot (w + 1),
        ∑ y : BitString (t * rowWidth r (busWidth r (w + 1) s.pc t)),
          ∑ slots : Fin (writerTicks (w + 1) n t) → BinaryChoice.Slot (w + 1),
            ∑ ys : WriterRows (w + 1) n t, ∑ bs : BitString (StreamPipeline.bitCount (w + 1) n t),
              let x := Fin.append (Fin.append (graphInput s xs y)
                (graphInput (writerInitial r (w + 1) n t) slots ys)) bs
              if spec.InputPinned x then F x else 0 := by
  intro spec
  let start := writerInitial r (w + 1) n t
  let E (q : (Fin t → BinaryChoice.Slot (w + 1)) ×
      BitString (t * rowWidth r (busWidth r (w + 1) s.pc t)) ×
      (Fin (writerTicks (w + 1) n t) → BinaryChoice.Slot (w + 1)) ×
      WriterRows (w + 1) n t × BitString (StreamPipeline.bitCount (w + 1) n t)) :=
    Fin.append (Fin.append (graphInput s q.1 q.2.1) (graphInput start q.2.2.1 q.2.2.2.1))
      q.2.2.2.2
  have hE : Function.Injective E := by
    rintro ⟨xs, y, slots, ys, bs⟩ ⟨xs', y', slots', ys', bs'⟩ he
    obtain ⟨h12, rfl⟩ := append_inj he
    obtain ⟨h1, h2⟩ := append_inj h12
    obtain ⟨h1, hx⟩ := append_inj h1
    obtain ⟨-, rfl⟩ := append_inj h1
    obtain ⟨h2, hs⟩ := append_inj h2
    obtain ⟨-, rfl⟩ := append_inj h2
    obtain rfl : xs = xs' := (slotBits_bijective _ _).1 hx
    obtain rfl : slots = slots' := (slotBits_bijective _ _).1 hs
    rfl
  let g (x : BitString _) : ℤ := if spec.InputPinned x then F x else 0
  have hzero (x) (hx : x ∉ Set.range E) : g x = 0 := by
    refine ite_eq_right fun hpin => hx ?_
    obtain ⟨x12, bs, rfl⟩ := exists_append x
    obtain ⟨x1, x2, rfl⟩ := exists_append x12
    obtain ⟨x1, sx, rfl⟩ := exists_append x1
    obtain ⟨a1, y, rfl⟩ := exists_append x1
    obtain ⟨x2, sy, rfl⟩ := exists_append x2
    obtain ⟨a2, ys, rfl⟩ := exists_append x2
    change (∀ i, _) at hpin
    dsimp only [spec, augmentedExteriorSpec, clockInputPins] at hpin
    rw [pinned_append, pinned_append, pinned_append, pinned_append, pinned_append,
      pinned_append] at hpin
    obtain ⟨⟨⟨⟨h1, -⟩, -⟩, ⟨h2, -⟩, -⟩, -⟩ := hpin
    rw [pinned_some] at h1 h2
    subst h1 h2
    obtain ⟨xs, rfl⟩ := (slotBits_bijective _ _).2 sx
    obtain ⟨slots, rfl⟩ := (slotBits_bijective _ _).2 sy
    exact ⟨(xs, y, slots, ys, bs), rfl⟩
  calc
    _ = ∑ x, g x := rfl
    _ = ∑ q, g (E q) := (Fintype.sum_of_injective E hE _ g hzero fun _ => rfl).symm
    _ = _ := by simp only [Fintype.sum_prod_type]; rfl

/-- **The left side of `exists_packedAugmented_with_processor` with the verifier pins.** For
`0 < t`, summing `packedAugmentedOutputCount` over the main clock's slots and rows is summing
the packed graph contraction of the augmented circuit over the inputs that agree with the input
pins of `augmentedExteriorSpec`, with the stream weight gated by its output pins. This is the
right side of `sum_verifierDiagram_signedContraction_stream`. -/
theorem sum_packedAugmentedOutputCount_eq_pinned (emit : EventOutput.Family)
    (addr : AddressFamily) (sel : SelectFamily) (cmp : RowAdjacency.Family)
    (family : PublicControl.Family) (alu : ExactArithmetic.Family) {r : ℕ} (w n t : ℕ)
    (p : List (Instruction .exact r)) (s : Registers r)
    (advice : List (Fin (2 ^ ((w + 1) + 1)) × Fin (2 ^ (w + 1))))
    (dst : Fin 23) (h : WriterFits r (w + 1) n t)
    (program : Desc) (width base gateSource tagBase : ℕ) (rest : ℕ → ℕ)
    (f : BitString (StreamPipeline.bitCount (w + 1) n t) → ℤ) (ht : 0 < t) :
    let G := augmentedGraphCircuit emit addr sel cmp family alu w n t p s advice dst h
    let spec := augmentedExteriorSpec w n t s
    let pins := augmentedReadOutputIndex r (w + 1) n t
    (∑ xs : Fin t → BinaryChoice.Slot (w + 1),
      ∑ y : BitString (t * rowWidth r (busWidth r (w + 1) s.pc t)),
        packedAugmentedOutputCount emit addr sel cmp family alu w n t p s advice dst h
          program width base gateSource tagBase rest xs y f) =
      ∑ x, if spec.InputPinned x then
        packedGraphContraction G program width base gateSource tagBase rest x fun out =>
          if spec.OutputPinned pins out then f (out ∘ pins) else 0
      else 0 := by
  intro G spec pins
  rw [sum_augmented_inputPinned]
  exact Finset.sum_congr rfl fun xs _ => Finset.sum_congr rfl fun y _ =>
    packedAugmentedOutputCount_eq_sum_pinned emit addr sel cmp family alu w n t p s advice dst h
      program width base gateSource tagBase rest xs y f ht

end Count

end Cslib.WordRAM.Probe.NativeTraceCheck

end
