/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.PackedAugmentedPublicCount
public import CslibFrontier.Computability.WordRAM.Trace.PublicGraphSize
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.SignedWiring
import all CslibFrontier.Computability.WordRAM.Trace.PackedAugmentedPublicCount
import all CslibFrontier.Computability.WordRAM.Trace.PackedVertex
import all CslibFrontier.Computability.WordRAM.Trace.PackedCheckerGraph
import all CslibFrontier.Computability.WordRAM.Trace.PackedGraphContraction
import all CslibFrontier.Computability.WordRAM.Trace.CheckerPins
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.SignedWiring

/-!
# The short side as one signed contraction

The packed augmented count sums over the public witnesses, the writer witnesses, the stream
bits and all port assignments. Each surviving term is a product of signed checker and private
processor counts. A failed pair, pin or exterior test is replaced by a single word of signed
count zero, and every row of words is filled with words of signed count one. The summation
then becomes a signed contraction over index types fixed by the public sizes alone.

* `exists_unit_words`: long words of signed count zero and one exist.
* `exists_signedContraction_of_lists`: a sum of products of word lists is a contraction.
* `exists_sum_packedGraphContraction_signed`: the packed contraction of any circuit, summed
  over a finite family of inputs, is a signed contraction.
* `exists_packedAugmented_signedContraction`: the left side of
  `exists_packedAugmented_publicCount` is a signed contraction.
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.PublicCount

open Circuits Circuits.Boolean Jobs Jobs.Writer Jobs.CheckerPins BinaryChoice PublicControl
open RowAdjacency OutputBuses PublicBuses PublicWiring PublicClock EventOutput Probe PairSweep
open Turing Turing.MultiTapeTM Turing.MultiTapeTM.Universal
open Cslib.Circuits.Arithmetic.ParseTable (signedContraction)
open scoped Nat

/-- Read a bit list as a word of a fixed length, padding with `false`. -/
def listWord (n : ℕ) (l : List Bool) : Fin n → Bool := fun i => l.getD i false

/-- A list of the requested length is recovered from its fixed-length word. -/
theorem ofFn_listWord {n : ℕ} {l : List Bool} (h : l.length = n) :
    List.ofFn (listWord n l) = l := by
  subst h
  apply List.ext_getElem (by simp)
  intro i _ h2
  simp [listWord, List.getElem?_eq_getElem h2]

/-- For all large lengths there are words of signed count zero and of signed count one. -/
theorem exists_unit_words : ∃ N₀ : ℕ, ∀ n, N₀ ≤ n → ∃ zero one : List Bool,
    zero.length = n ∧ one.length = n ∧ Signed.universalCount zero = 0 ∧
      Signed.universalCount one = 1 := by
  obtain ⟨program, -, hc⟩ := exists_checkerWords_count
  refine ⟨max 24 (2 * ((delimit (eDesc program)).length + 1)), fun n hn => ?_⟩
  have h24 : 24 ≤ n := (le_max_left ..).trans hn
  have hh : 2 * ((delimit (eDesc program)).length + 1) ≤ n := (le_max_right ..).trans hn
  have single (k : Kind) : ∃ v : List Bool, v.length = n ∧
      Signed.universalCount v = if k.test (fun _ => false) then 1 else 0 := by
    let records : List (Kind × (Fin 3 → Unit)) := [(k, fun _ => ())]
    obtain ⟨hl, hp⟩ := hc n records (fun _ => false) h24 hh
    have hlen : (checkerWords program n records).length = 1 := by
      rw [checkerWords_length, Nat.ceilDiv_eq_add_pred_div]
      have h1 : 0 < n / 24 := by omega
      simp only [records, List.length_singleton]
      rw [Nat.add_sub_cancel_left, Nat.div_self h1]
    obtain ⟨v, hv⟩ := List.length_eq_one_iff.mp hlen
    refine ⟨v.map (Sum.elim id fun _ => false), ?_, ?_⟩
    · rw [List.length_map]
      exact hl v (by simp [hv])
    · simpa [hv, records] using hp
  obtain ⟨z, hz, hz0⟩ := single .checkTrue
  obtain ⟨o, ho, ho1⟩ := single .unused
  exact ⟨z, o, hz, ho, by simpa [Kind.test] using hz0, by simpa [Kind.test] using ho1⟩

private theorem prod_getD {R : ℕ} (P : List (List Bool)) (hP : P.length = R)
    (g : List Bool → ℤ) : ∏ q : Fin R, g (P.getD q []) = (P.map g).prod := by
  subst hP
  rw [← List.prod_ofFn]
  congr 1
  apply List.ext_getElem (by simp)
  intro i h1 _
  rw [List.length_ofFn] at h1
  simp

/-- A sum over a finite type of products of signed counts of word lists is one signed
contraction over any larger index type. Missing indices receive a single word of count zero
and every row is filled to the common processor count with words of count one. -/
theorem exists_signedContraction_of_lists {X A : Type*} [Fintype X] [Fintype A] (e : X ↪ A)
    {n R : ℕ} {zero one : List Bool} (hz : zero.length = n) (hz0 : Signed.universalCount zero = 0)
    (ho : one.length = n) (ho1 : Signed.universalCount one = 1) (hR : 0 < R)
    (L : X → List (List Bool)) (hlen : ∀ x, ∀ v ∈ L x, v.length = n)
    (hcount : ∀ x, (L x).length ≤ R) :
    ∃ word : A → Fin R → Fin n → Bool,
      ∑ x, ((L x).map Signed.universalCount).prod = signedContraction word := by
  classical
  let M : A → List (List Bool) := Function.extend e L (fun _ => [zero])
  have hM (a : A) : (∀ v ∈ M a, v.length = n) ∧ (M a).length ≤ R := by
    by_cases ha : ∃ x, e x = a
    · obtain ⟨x, rfl⟩ := ha
      simp only [M, e.injective.extend_apply]
      exact ⟨hlen x, hcount x⟩
    · simp only [M, Function.extend_apply' _ _ _ ha]
      refine ⟨fun v hv => ?_, by simp only [List.length_singleton]; omega⟩
      rw [List.mem_singleton.mp hv]
      exact hz
  let P (a : A) := M a ++ List.replicate (R - (M a).length) one
  refine ⟨fun a q => listWord n ((P a).getD q []), ?_⟩
  have hrow (a : A) : ∏ q : Fin R, Signed.universalCount
      (List.ofFn (listWord n ((P a).getD q []))) = ((M a).map Signed.universalCount).prod := by
    have hPl : (P a).length = R := by
      simp only [P, List.length_append, List.length_replicate]
      have := (hM a).2
      omega
    have hPw : ∀ v ∈ P a, v.length = n := by
      intro v hv
      rcases List.mem_append.mp hv with hv | hv
      · exact (hM a).1 v hv
      · rw [List.eq_of_mem_replicate hv]
        exact ho
    calc
      _ = ∏ q : Fin R, Signed.universalCount ((P a).getD q []) := by
        refine Finset.prod_congr rfl fun q _ => ?_
        have hq : q.val < (P a).length := by rw [hPl]; exact q.isLt
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hq, Option.getD_some,
          ofFn_listWord (hPw _ (List.getElem_mem hq))]
      _ = _ := by
        rw [prod_getD _ hPl]
        simp [P, ho1]
  unfold signedContraction
  simp only [hrow]
  symm
  calc
    _ = ∑ a ∈ Finset.univ.map e, ((M a).map Signed.universalCount).prod := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun a _ ha => ?_
      have ha' : ¬ ∃ x, e x = a := fun ⟨x, hx⟩ => ha (Finset.mem_map.mpr ⟨x, by simp, hx⟩)
      simp [M, Function.extend_apply' _ _ _ ha', hz0]
    _ = _ := by
      rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [M, e.injective.extend_apply]

/-- Vertices of the canonical port graph of a circuit: inputs, gates, outputs and one
junction per consumer. -/
def graphVertexCount {m o : ℕ} (c : Circuit signature m o) : ℕ :=
  m + c.size + o + (orderedConsumers c).length

/-- The vertex count is bounded by the input, gate and output counts alone. -/
theorem graphVertexCount_le {m o : ℕ} (c : Circuit signature m o) :
    graphVertexCount c ≤ m + 3 * c.size + 2 * o := by
  have hc := Fintype.card_congr (consumerOrder c)
  rw [Fintype.card_fin] at hc
  have h := hc ▸ card_circuitConsumer_le c
  unfold graphVertexCount
  omega

/-- The augmented graph has the same number of gates for any two advice lists of one
length. -/
theorem size_augmentedGraphCircuit_congr (emit : EventOutput.Family) (addr : AddressFamily)
    (sel : SelectFamily) (cmp : RowAdjacency.Family) (family : PublicControl.Family)
    (alu : ExactArithmetic.Family) {r : ℕ} (w n t : ℕ)
    (p : List (Instruction .exact r)) (s : Registers r)
    (advice advice' : List (Fin (2 ^ ((w + 1) + 1)) × Fin (2 ^ (w + 1))))
    (hl : advice.length = advice'.length) (dst : Fin 23) (h : WriterFits r (w + 1) n t) :
    (augmentedGraphCircuit emit addr sel cmp family alu w n t p s advice dst h).size =
      (augmentedGraphCircuit emit addr sel cmp family alu w n t p s advice' dst h).size := by
  simp only [size_augmentedGraphCircuit, size_graphCircuit, size_adviceTraceCheck]
  rw [hl]

open scoped Classical in
/-- The words of one port assignment: the checker words and the exterior words when the
pairs and pins hold, and otherwise a single word of count zero. -/
private noncomputable def graphWordLists {m o : ℕ} (c : Circuit signature m o)
    (program : Desc) (width base gateSource tagBase : ℕ) (rest : ℕ → ℕ) (x : BitString m)
    (zero : List Bool) (ws : BitString o → List (List Bool)) (a : PortAssignment c) :
    List (List Bool) :=
  if PairRelations (consumerLayout c base)
      (circuitConsumerMemory c (consumerLayout c base) (consumerOrder c) rest) (a.raw c) ∧
      ExteriorPins c x (a.raw c) then
    (checkerWords program width (checkerRecords c gateSource tagBase)).map
      (fun word => word.map (Sum.elim id (a.raw c))) ++ ws (exteriorValues c (a.raw c))
  else [zero]

private theorem packedGraphContraction_eq_lists {m o : ℕ} (c : Circuit signature m o)
    (program : Desc) (width base gateSource tagBase : ℕ) (rest : ℕ → ℕ) (x : BitString m)
    {zero : List Bool} (hz0 : Signed.universalCount zero = 0)
    (ws : BitString o → List (List Bool)) (value : BitString o → ℤ)
    (hv : ∀ out, value out = ((ws out).map Signed.universalCount).prod) :
    packedGraphContraction c program width base gateSource tagBase rest x value =
      ∑ a, ((graphWordLists c program width base gateSource tagBase rest x zero ws a).map
        Signed.universalCount).prod := by
  unfold packedGraphContraction graphWordLists
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs <;> simp [hv, List.map_map, Function.comp_def, hz0]

private def padPorts {k V : ℕ} (hk : k ≤ V) : (Fin k → BitString 3) ↪ (Fin V → BitString 3) where
  toFun f v := if hv : v.val < k then f ⟨v.val, hv⟩ else fun _ => false
  inj' f g H := by
    funext i
    have := congrFun H (Fin.castLE hk i)
    simpa [i.isLt] using this

private theorem length_checkerWord {α : Type} (program : Desc) (width : ℕ)
    (records : List (Kind × (Fin 3 → α)))
    (hh : 2 * ((delimit (eDesc program)).length + 1) ≤ width) {word : List (Bool ⊕ α)}
    (hw : word ∈ checkerWords program width records) : word.length = width := by
  obtain ⟨batch, hb, rfl⟩ := List.mem_map.mp hw
  have := vertexBatches_size width records hb
  exact checkerSlots_length program width batch (by omega)

private theorem ceilDiv_mono {a b k : ℕ} (h : a ≤ b) : a ⌈/⌉ k ≤ b ⌈/⌉ k := by
  rw [Nat.ceilDiv_eq_add_pred_div, Nat.ceilDiv_eq_add_pred_div]
  exact Nat.div_le_div_right (by omega)

/-- The packed contraction of any circuit, summed over a finite family of inputs whose
exterior weights are signed products of word lists, is one signed contraction. The index
type only needs room for the family and `V` padded vertices; the word count is the checker
count of `V` vertices plus the exterior word bound `M`. -/
theorem exists_sum_packedGraphContraction_signed {m o : ℕ} (c : Circuit signature m o)
    (program : Desc) (n base gateSource tagBase : ℕ) (rest : ℕ → ℕ) {Y A : Type*}
    [Fintype Y] [Fintype A] (inp : Y → BitString m) (value : Y → BitString o → ℤ)
    (ws : Y → BitString o → List (List Bool)) {zero one : List Bool} (hz : zero.length = n)
    (hz0 : Signed.universalCount zero = 0) (ho : one.length = n)
    (ho1 : Signed.universalCount one = 1) {M V R : ℕ}
    (hh : 2 * ((delimit (eDesc program)).length + 1) ≤ n)
    (hv : ∀ y out, value y out = ((ws y out).map Signed.universalCount).prod)
    (hwl : ∀ y out, ∀ v ∈ ws y out, v.length = n) (hwc : ∀ y out, (ws y out).length ≤ M)
    (hV : graphVertexCount c ≤ V) (hR : V ⌈/⌉ (n / 24) + M ≤ R) (hR0 : 0 < R)
    (hA : Fintype.card (Y × (Fin V → BitString 3)) ≤ Fintype.card A) :
    ∃ word : A → Fin R → Fin n → Bool,
      ∑ y, packedGraphContraction c program n base gateSource tagBase rest (inp y) (value y) =
        signedContraction word := by
  classical
  let L : Y × PortAssignment c → List (List Bool) := fun x =>
    graphWordLists c program n base gateSource tagBase rest (inp x.1) zero (ws x.1) x.2
  have hsum : ∑ y, packedGraphContraction c program n base gateSource tagBase rest (inp y)
      (value y) = ∑ x, ((L x).map Signed.universalCount).prod := by
    rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun y _ =>
      packedGraphContraction_eq_lists c program n base gateSource tagBase rest (inp y) hz0
        (ws y) (value y) (hv y)
  obtain ⟨eA⟩ := Function.Embedding.nonempty_of_card_le hA
  let e := (Function.Embedding.prodMap (Function.Embedding.refl Y) (padPorts hV)).trans eA
  have hlen : ∀ x, ∀ v ∈ L x, v.length = n := by
    intro x v hv
    simp only [L, graphWordLists] at hv
    split_ifs at hv
    · rcases List.mem_append.mp hv with hv | hv
      · obtain ⟨word, hw, rfl⟩ := List.mem_map.mp hv
        rw [List.length_map]
        exact length_checkerWord program n _ hh hw
      · exact hwl _ _ v hv
    · rw [List.mem_singleton.mp hv]
      exact hz
  have hcount : ∀ x, (L x).length ≤ R := by
    intro x
    simp only [L, graphWordLists]
    split_ifs
    · rw [List.length_append, List.length_map, checkerWords_length, checkerRecords_length]
      have h1 := ceilDiv_mono (k := n / 24) hV
      have h2 := hwc x.1 (exteriorValues c (x.2.raw c))
      unfold graphVertexCount at h1
      omega
    · simp only [List.length_singleton]
      omega
  obtain ⟨word, hword⟩ := exists_signedContraction_of_lists e hz hz0 ho ho1 hR0 L hlen hcount
  exact ⟨word, hsum.trans hword⟩

/-- The public and writer witnesses and the stream bits summed on the short side. -/
abbrev ShortSideWitness (r w n t pc : ℕ) : Type :=
  (Fin t → Slot (w + 1)) × BitString (t * rowWidth r (busWidth r (w + 1) pc t)) ×
    (Fin (writerTicks (w + 1) n t) → Slot (w + 1)) × WriterRows (w + 1) n t ×
      BitString (StreamPipeline.bitCount (w + 1) n t)

/-- Summation variables of the short-side contraction: the witnesses and `V` padded
vertices of three ports each. They depend only on the public sizes. -/
abbrev ShortSideIndex (r w n t pc V : ℕ) : Type :=
  ShortSideWitness r w n t pc × (Fin V → BitString 3)

private noncomputable def exteriorWords {r w n t : ℕ} (s : Registers r)
    (y : BitString (t * rowWidth r (busWidth r w s.pc t))) (start : Registers 40)
    (ys : WriterRows w n t) (processor : Desc) (zero : List Bool)
    (out : BitString (((t * ((r + 2) * 1) + t * outputWidth w + 1) +
      (writerTicks w n t * ((40 + 2) * 1) + writerTicks w n t * outputWidth w)) +
        StreamPipeline.bitCount w n t + 1)) : List (List Bool) :=
  if exteriorWeight s y start ys (fun _ => 1) out = 1 then
    (Jobs.blocks (n / 8) (processorCount w n t)
      (List.ofFn (out ∘ augmentedReadOutputIndex r w n t))).map (processorWord processor n)
  else [zero]

private theorem exteriorWeight_eq_words {r w n t : ℕ} (s : Registers r)
    (y : BitString (t * rowWidth r (busWidth r w s.pc t))) (start : Registers 40)
    (ys : WriterRows w n t) (processor : Desc) {zero : List Bool}
    (hz0 : Signed.universalCount zero = 0)
    (out : BitString (((t * ((r + 2) * 1) + t * outputWidth w + 1) +
      (writerTicks w n t * ((40 + 2) * 1) + writerTicks w n t * outputWidth w)) +
        StreamPipeline.bitCount w n t + 1)) :
    exteriorWeight s y start ys (streamProcessorWeight processor w n t) out =
      ((exteriorWords s y start ys processor zero out).map Signed.universalCount).prod := by
  unfold exteriorWords exteriorWeight
  dsimp only
  split_ifs <;> simp_all [streamProcessorWeight, List.map_map]

private theorem length_blocks (width : ℕ) :
    ∀ (count : ℕ) (bits : List Bool), (Jobs.blocks width count bits).length = count
  | 0, _ => rfl
  | k + 1, bits => by simp [Jobs.blocks, length_blocks width k]

/-- The left side of `exists_packedAugmented_publicCount` is one signed contraction. The
summation type `A` only needs room for `ShortSideIndex`, which is fixed by the public sizes
and a vertex bound `V`, and the processor count `R` is the checker count of `V` vertices
plus the reserved private processors. Neither depends on the advice contents: the gate count
of the augmented graph depends only on the advice length (`size_augmentedGraphCircuit_congr`)
and bounds the vertex count (`graphVertexCount_le`). -/
theorem exists_packedAugmented_signedContraction :
    ∃ N₀ : ℕ, ∀ (emit : EventOutput.Family) (addr : AddressFamily) (sel : SelectFamily)
      (cmp : RowAdjacency.Family) (family : PublicControl.Family) (alu : ExactArithmetic.Family)
      {r : ℕ} (w n t : ℕ) (p : List (Instruction .exact r)) (s : Registers r)
      (advice : List (Fin (2 ^ ((w + 1) + 1)) × Fin (2 ^ (w + 1))))
      (dst : Fin 23) (h : WriterFits r (w + 1) n t) (checker processor : Desc)
      (base gateSource tagBase : ℕ) (rest : ℕ → ℕ) (V R : ℕ) (A : Type) [Fintype A],
      N₀ ≤ n → 2 * ((delimit (eDesc checker)).length + 1) ≤ n →
      16 * (eDesc processor).length + 64 ≤ n →
      graphVertexCount
        (augmentedGraphCircuit emit addr sel cmp family alu w n t p s advice dst h) ≤ V →
      V ⌈/⌉ (n / 24) + processorCount (w + 1) n t ≤ R →
      Fintype.card (ShortSideIndex r w n t s.pc V) ≤ Fintype.card A →
      ∃ word : A → Fin R → Fin n → Bool,
        (∑ xs : Fin t → Slot (w + 1),
          ∑ y : BitString (t * rowWidth r (busWidth r (w + 1) s.pc t)),
            packedAugmentedOutputCount emit addr sel cmp family alu w n t p s advice dst h
              checker n base gateSource tagBase rest xs y
              (streamProcessorWeight processor (w + 1) n t)) =
          signedContraction word := by
  obtain ⟨N₀, hunit⟩ := exists_unit_words
  refine ⟨max 4096 N₀, ?_⟩
  intro emit addr sel cmp family alu r w n t p s advice dst h checker processor base gateSource
    tagBase rest V R A _ hn hc hp hV hR hA
  obtain ⟨zero, one, hz, ho, hz0, ho1⟩ := hunit n ((le_max_right ..).trans hn)
  have h4096 : 4096 ≤ n := (le_max_left ..).trans hn
  have hM : 0 < processorCount (w + 1) n t := by
    unfold processorCount
    exact Nat.div_pos (by omega) (by omega)
  let start := writerInitial r (w + 1) n t
  have hsum : (∑ xs : Fin t → Slot (w + 1),
      ∑ y : BitString (t * rowWidth r (busWidth r (w + 1) s.pc t)),
        packedAugmentedOutputCount emit addr sel cmp family alu w n t p s advice dst h
          checker n base gateSource tagBase rest xs y
          (streamProcessorWeight processor (w + 1) n t)) =
      ∑ y : ShortSideWitness r w n t s.pc,
        packedGraphContraction
          (augmentedGraphCircuit emit addr sel cmp family alu w n t p s advice dst h)
          checker n base gateSource tagBase rest
          (Fin.append (Fin.append (graphInput s y.1 y.2.1) (graphInput start y.2.2.1 y.2.2.2.1))
            y.2.2.2.2)
          (exteriorWeight s y.2.1 start y.2.2.2.1
            (streamProcessorWeight processor (w + 1) n t)) := by
    simp only [Fintype.sum_prod_type]
    rfl
  rw [hsum]
  refine exists_sum_packedGraphContraction_signed _ checker n base gateSource tagBase rest _ _
    (fun y => exteriorWords s y.2.1 start y.2.2.2.1 processor zero) hz hz0 ho ho1 hc
    (fun y out => exteriorWeight_eq_words s y.2.1 start y.2.2.2.1 processor hz0 out)
    ?_ ?_ hV hR (by omega) hA
  · intro y out v hv
    simp only [exteriorWords] at hv
    split_ifs at hv
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hv
      exact processorWord_length processor n h4096 hp b
        (length_of_mem_blocks (by simp) hb)
    · rw [List.mem_singleton.mp hv]
      exact hz
  · intro y out
    simp only [exteriorWords]
    split_ifs
    · rw [List.length_map, length_blocks]
    · simp only [List.length_singleton]
      omega

end Cslib.WordRAM.RegisterTrace.Compiler.PublicCount
