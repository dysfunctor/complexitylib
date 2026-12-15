/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.ConsumerIngress
public import CslibFrontier.Computability.WordRAM.Trace.CanonicalConsumer
import all CslibFrontier.Computability.WordRAM.Trace.ConsumerIngress
import all CslibFrontier.Computability.WordRAM.Trace.CanonicalConsumer
import all CslibFrontier.Computability.WordRAM.Trace.PairSweepCircuit
import all CslibFrontier.Computability.WordRAM.Trace.PackedPairPipeline
import all CslibFrontier.Computability.WordRAM.Trace.PairSweepInit
import all CslibFrontier.Computability.WordRAM.Trace.PairSweep
import all CslibFrontier.Computability.WordRAM.Trace.PackedPairOutput
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.FinCases

/-!
# Native physical graph pairs from the padded Boolean circuit description

The ingress expands exactly the real gate arguments and designated output wires,
in deterministic order. The combined native program builds the upstream graph and
stores its matching as packed processor and bit coordinates.

* `expanded_circuit`: the three-word padded description expands to the exact typed rows.
* `ingressPipeline_exec`: the single fixed native phase has a linear clock and writes
  every physical pair endpoint, with explicit word fit and separated source ranges.
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.PairSweep

open Circuits Circuits.Boolean ConsumerIngress
open Turing.MultiTapeTM Turing.MultiTapeTM.Universal

variable {n o : ℕ} (c : Circuit signature n o)

/-- Actual operands of each gate, followed by the single wire of each designated output. -/
def rowConsumers (i : Fin (c.size + o)) : List (CircuitConsumer c) :=
  Fin.addCases (gateConsumers c) (fun j => [.inr j]) i

private theorem rowConsumers_le (i : Fin (c.size + o)) : (rowConsumers c i).length ≤ 2 := by
  refine Fin.addCases (fun g => ?_) (fun j => ?_) i
  · simpa only [rowConsumers, Fin.addCases_left, gateConsumers, List.length_ofFn] using
      arity_le_two (c.program.lines g).op
  · simp [rowConsumers]

private theorem row_owner (i : Fin (c.size + o)) (k : ℕ)
    (hk : k < (rowConsumers c i).length) :
    circuitOwner c (rowConsumers c i)[k] = 3 * (n + i.val) + k := by
  let P (i : Fin (c.size + o)) := ∀ k (hk : k < (rowConsumers c i).length),
    circuitOwner c (rowConsumers c i)[k] = 3 * (n + i.val) + k
  suffices ∀ i, P i from this i k hk
  intro i
  refine Fin.addCases (fun g => ?_) (fun j => ?_) i
  · intro k hk
    simp only [rowConsumers, Fin.addCases_left, gateConsumers, List.getElem_ofFn,
      Fin.val_castAdd]
    rfl
  · intro k hk
    have hk₀ : k = 0 := by
      simp only [rowConsumers, Fin.addCases_right, List.length_singleton] at hk
      omega
    subst k
    simp only [rowConsumers, Fin.addCases_right, List.getElem_cons_zero, Fin.val_natAdd,
      Nat.add_zero]
    change 3 * (n + c.size + j.val) = _
    omega

/-- The two literal graph consumer columns, viewed as a consecutive word list. -/
def literalConsumer (x : CircuitConsumer c) : List ℕ :=
  [circuitWire c x, circuitOwner c x]

/-- The flat padded gate and output-word format of the exact Boolean circuit. -/
structure PaddedRows (src : ℕ) (m : ℕ → ℕ) : Prop where
  /-- Number of live operands in the actual source row. -/
  arity : ∀ i : Fin (c.size + o), m (src + 3 * i.val) = (rowConsumers c i).length
  /-- First wire, padded with zero when absent. -/
  first : ∀ i : Fin (c.size + o), m (src + 3 * i.val + 1) =
    ((rowConsumers c i).map (circuitWire c))[0]?.getD 0
  /-- Second wire, padded with zero when absent. -/
  second : ∀ i : Fin (c.size + o), m (src + 3 * i.val + 2) =
    ((rowConsumers c i).map (circuitWire c))[1]?.getD 0

private theorem row_literal (src : ℕ) (m : ℕ → ℕ) (h : PaddedRows c src m)
    (i : Fin (c.size + o)) :
    rowWords m (src + 3 * i.val) (3 * (n + i.val)) =
      (rowConsumers c i).flatMap (literalConsumer c) := by
  let a := src + 3 * i.val
  let v := 3 * (n + i.val)
  let cs := rowConsumers c i
  have hlen : cs.length ≤ 2 := rowConsumers_le c i
  have hA : m a = cs.length := h.arity i
  have hB : m (a + 1) = (cs.map (circuitWire c))[0]?.getD 0 := h.first i
  have hC : m (a + 2) = (cs.map (circuitWire c))[1]?.getD 0 := h.second i
  have ho (j : ℕ) (hj : j < cs.length) : circuitOwner c cs[j] = v + j := row_owner c i j hj
  change rowWords m a v = cs.flatMap (literalConsumer c)
  generalize hs : cs = seq at hlen hA hB hC ho ⊢
  rcases seq with _ | ⟨u, _ | ⟨v', _ | tail⟩⟩
  · simp [rowWords, hA, wordCount]
  · have h0 := ho 0 (by simp)
    simp only [List.getElem_cons_zero, Nat.add_zero] at h0
    change m a = 1 at hA
    change m (a + 1) = circuitWire c u at hB
    simp only [rowWords, hA]
    change (List.ofFn fun i : Fin 2 => recordWords m a v (Fin.castLE (by decide : 2 ≤ 4) i)) = _
    rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
    change [m (a + 1), v] = [circuitWire c u, circuitOwner c u]
    rw [hB, h0]
  · have h0 := ho 0 (by simp)
    have h1 := ho 1 (by simp)
    simp only [List.getElem_cons_zero, Nat.add_zero] at h0
    simp only [List.getElem_cons_succ, List.getElem_cons_zero] at h1
    change m a = 2 at hA
    change m (a + 1) = circuitWire c u at hB
    change m (a + 2) = circuitWire c v' at hC
    simp only [rowWords, hA]
    change (List.ofFn fun i : Fin 4 => recordWords m a v (Fin.castLE (le_rfl : 4 ≤ 4) i)) = _
    rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
    change [m (a + 1), v, m (a + 2), v + 1] =
      [circuitWire c u, circuitOwner c u, circuitWire c v', circuitOwner c v']
    rw [hB, hC, h0, h1]
  · simp at hlen

private theorem expanded_ofFn (m : ℕ → ℕ) (src first k : ℕ) :
    expandedWords m src first k = (List.ofFn fun i : Fin k =>
      rowWords m (src + 3 * i.val) (3 * (first + i.val))).flatten := by
  induction k with
  | zero => simp [expandedWords]
  | succ k ih =>
    rw [expandedWords, List.ofFn_succ', List.concat_eq_append, List.flatten_append, ih]
    simp

private theorem ordered_eq_rows :
    (List.ofFn (rowConsumers c)).flatten = orderedConsumers c := by
  have h : rowConsumers c = Fin.append (gateConsumers c)
      (fun j : Fin o => [.inr j]) := by
    funext i
    refine Fin.addCases (fun g => ?_) (fun j => ?_) i <;> simp [rowConsumers]
  rw [h, List.ofFn_fin_append, List.flatten_append, orderedConsumers]
  congr 1
  · rw [List.ofFn_eq_map]
    rfl
  · rw [List.ofFn_eq_map, ← List.flatMap_def, List.ofFn_eq_map, ← List.map_eq_flatMap]

/-- Native ingress flattens exactly the canonical typed wire/port list of the circuit. -/
theorem expanded_circuit (src : ℕ) (m : ℕ → ℕ) (h : PaddedRows c src m) :
    expandedWords m src n (c.size + o) = (orderedConsumers c).flatMap (literalConsumer c) := by
  rw [expanded_ofFn, ← ordered_eq_rows c]
  have hrows : (fun i : Fin (c.size + o) => rowWords m (src + 3 * i.val) (3 * (n + i.val))) =
      fun i => (rowConsumers c i).flatMap (literalConsumer c) := funext (row_literal c src m h)
  rw [hrows]
  change (List.ofFn (List.flatMap (literalConsumer c) ∘ rowConsumers c)).flatten = _
  rw [← List.map_ofFn]
  induction List.ofFn (rowConsumers c) with
  | nil => rfl
  | cons row rows ih => simp [List.flatMap_append, ih]

private theorem literal_length (cs : List (CircuitConsumer c)) :
    (cs.flatMap (literalConsumer c)).length = 2 * cs.length := by
  induction cs with
  | nil => rfl
  | cons a cs ih => simp [literalConsumer, ih, Nat.mul_succ]

private theorem literal_pair (cs : List (CircuitConsumer c)) (i : ℕ) (hi : i < cs.length) :
    (cs.flatMap (literalConsumer c))[2 * i]? = some (circuitWire c cs[i]) ∧
      (cs.flatMap (literalConsumer c))[2 * i + 1]? = some (circuitOwner c cs[i]) := by
  induction i generalizing cs with
  | zero =>
    cases cs with
    | nil => simp at hi
    | cons a cs => exact ⟨rfl, rfl⟩
  | succ i ih =>
    cases cs with
    | nil => simp at hi
    | cons a cs =>
      have h := ih cs (Nat.lt_of_succ_lt_succ hi)
      simpa only [Nat.mul_succ, literalConsumer, List.flatMap_cons, List.cons_append,
        List.nil_append, List.getElem?_cons_succ, List.getElem_cons_succ] using h

private theorem outside_image (L : Layout) (order : Fin L.count ≃ CircuitConsumer c)
    (rest : ℕ → ℕ) (a : ℕ) (h : ¬ (L.useBase ≤ a ∧ a < L.useBase + 2 * L.count)) :
    circuitConsumerMemory c L order rest a = rest a := by
  rw [circuitConsumerMemory, dite_eq_right h]

private theorem ingress_image (src dst : ℕ) (m : ℕ → ℕ) (hpad : PaddedRows c src m)
    (hsep : src + 3 * (c.size + o) ≤ dst) :
    let L := consumerLayout c dst
    let after := (afterRows (c.size + o) (ConsumerIngress.initial src dst n (c.size + o) m)).mem
    circuitConsumerMemory c L (consumerOrder c) after = after := by
  let L := consumerLayout c dst
  let after := (afterRows (c.size + o) (ConsumerIngress.initial src dst n (c.size + o) m)).mem
  let cs := orderedConsumers c
  have hE : emittedLength m src (c.size + o) = 2 * L.count := by
    rw [← expandedWords_length m src n, expanded_circuit c src m hpad, literal_length]
    rfl
  have hpair (p : ℕ) (hp : p < 2 * L.count) :
      circuitConsumerMemory c L (consumerOrder c) after (dst + p) = after (dst + p) := by
    let i : Fin L.count := ⟨p / 2, by omega⟩
    have hlen : i.val < cs.length := i.isLt
    have hget : (consumerOrder c) i = cs[i.val] := rfl
    obtain ⟨hc0, hc1⟩ := circuitConsumerMemory_pair c L (consumerOrder c) after i
    change circuitConsumerMemory c L (consumerOrder c) after (dst + 2 * i.val) = _ at hc0
    change circuitConsumerMemory c L (consumerOrder c) after (dst + 2 * i.val + 1) = _ at hc1
    have hc0' := hc0.trans (congrArg (circuitWire c) hget)
    have hc1' := hc1.trans (congrArg (circuitOwner c) hget)
    obtain ⟨hw0, hw1⟩ := literal_pair c cs i.val hlen
    have h := final_words src dst n (c.size + o) m hsep p (by rwa [hE])
    rw [expanded_circuit c src m hpad] at h
    change after (dst + p) = (cs.flatMap (literalConsumer c))[p]?.getD 0 at h
    have htmp : p = 2 * i.val ∨ p = 2 * i.val + 1 := by
      dsimp only [i]
      omega
    obtain he | he := htmp
    · rw [he, hc0']
      rw [he, hw0] at h
      exact h.symm
    · rw [he, ← Nat.add_assoc, hc1']
      rw [he, hw1, ← Nat.add_assoc] at h
      exact h.symm
  funext a
  by_cases h : L.useBase ≤ a ∧ a < L.useBase + 2 * L.count
  · change dst ≤ a ∧ a < dst + 2 * L.count at h
    have ht : dst + (a - dst) = a := Nat.add_sub_of_le h.1
    simpa only [ht] using hpair (a - dst) (by omega)
  · exact outside_image c L (consumerOrder c) after a h

private abbrev ingressBank : Fin 11 ↪ Fin 42 := Fin.castAddEmb 31
private abbrev pairsBank : Fin 31 ↪ Fin 42 := Fin.natAddEmb 11

/-- One fixed native program builds the consumer tape from padded circuit rows, then
writes every physical checker pair address. -/
def ingressPipeline : Code .exact 42 :=
  .seq (ConsumerIngress.code.rename ingressBank) (PackedPairOutput.pipeline.rename pairsBank)

/-- Initialize the separate ingress and pair-generation register banks. -/
def ingressInitial (c : Circuit signature n o) (src dst width head : ℕ)
    (m : ℕ → ℕ) : Data 42 :=
  ⟨Fin.append (ConsumerIngress.initial src dst n (c.size + o) m).regs
    (PackedPairOutput.pipelineInitial (consumerLayout c dst) width head
      (packedPairBase c dst) m).regs, m⟩

private theorem ingressInitial_ingress (src dst width head : ℕ) (m : ℕ → ℕ) :
    (ingressInitial c src dst width head m).comap ingressBank =
      ConsumerIngress.initial src dst n (c.size + o) m := by
  ext i : 2
  · simp [ingressInitial, ingressBank, Fin.castAddEmb]
  · rfl

private theorem ingressInitial_pairs (src dst width head : ℕ) (m : ℕ → ℕ) :
    (ingressInitial c src dst width head m).comap pairsBank =
      PackedPairOutput.pipelineInitial (consumerLayout c dst) width head (packedPairBase c dst) m
      := by
  ext i : 2
  · change Fin.append (ConsumerIngress.initial src dst n (c.size + o) m).regs
      (PackedPairOutput.pipelineInitial (consumerLayout c dst) width head
        (packedPairBase c dst) m).regs (Fin.natAdd 11 i) = _
    rw [Fin.append_right]
  · rfl

private theorem ingress_disjoint (i : Fin 11) (j : Fin 31) : ingressBank i ≠ pairsBank j := by
  intro he
  have hv := congrArg Fin.val he
  change i.val = 11 + j.val at hv
  omega

/-- From the literal padded circuit words, the complete fixed native graph pair phase writes
every packed processor and bit coordinate in a linear clock. -/
theorem ingressPipeline_exec_terminal (w src dst : ℕ) (m : ℕ → ℕ) (hpad : PaddedRows c src m)
    (hsep : src + 3 * (c.size + o) ≤ dst) (program : Desc) (width : ℕ)
    (hn : 24 ≤ width) (hword : Fits w width)
    (hhead : 2 * ((delimit (eDesc program)).length + 1) ≤ width)
    (hfit : Fits w (max (dst + (n + c.size + o) + 14 * (2 * c.size + o) + 2)
      (3 * (n + c.size + o + (2 * c.size + o)) + 2))) :
    let L := consumerLayout c dst
    let after := (afterRows (c.size + o) (ConsumerIngress.initial src dst n (c.size + o) m)).mem
    let words := circuitConsumerMemory c L (consumerOrder c) after
    let tab := circuitConsumerMemory_valid c L (consumerOrder c) after le_rfl
    let target := packedPairBase c dst
    ∃ result : Data 42,
      ExecWithin w ingressPipeline
        (ingressInitial c src dst width (delimit (eDesc program)).length m) result
        (23 * (c.size + o) + 2 + (6 * (n + c.size + o) + 89 * (2 * c.size + o) + 6)) ∧
      (∀ a < dst, result.mem a = m a) ∧
      TerminalTable L words result.mem ∧
      ∀ (i : Fin L.count) (j : Fin 4),
        let p := matchedPackedPorts L words tab program width hn hhead (i, j)
        result.mem (target + 8 * i.val + 2 * j.val) = p.1.val ∧
          result.mem (target + 8 * i.val + 2 * j.val + 1) = p.2.val := by
  let x := ingressInitial c src dst width (delimit (eDesc program)).length m
  let a := afterRows (c.size + o) (ConsumerIngress.initial src dst n (c.size + o) m)
  let y := a.extend ingressBank x
  let head := (delimit (eDesc program)).length
  have hl := hfit.of_le (le_max_left (dst + (n + c.size + o) + 14 * (2 * c.size + o) + 2) _)
  have hr := hfit.of_le (le_max_right _ (3 * (n + c.size + o + (2 * c.size + o)) + 2))
  have hi := ConsumerIngress.code_exec w src dst n (c.size + o) m
    (hl.of_le (by omega)) (hl.of_le (by omega)) (hr.of_le (by omega))
  have hi' : ExecWithin w (ConsumerIngress.code.rename ingressBank) x y (23 * (c.size + o) + 2) :=
    ExecWithin.rename ingressBank.injective (by
      rw [ingressInitial_ingress]
      exact hi)
  have hy : y.comap pairsBank = PackedPairOutput.pipelineInitial (consumerLayout c dst)
      width head (packedPairBase c dst) a.mem := by
    ext j : 2
    · change Function.extend ingressBank a.regs x.regs (pairsBank j) = _
      rw [Function.extend_apply' _ _ _ (fun ⟨i, he⟩ => ingress_disjoint i j he)]
      exact congrArg (fun d : Data 31 => d.regs j) (ingressInitial_pairs c src dst width head m)
    · rfl
  have ha : circuitConsumerMemory c (consumerLayout c dst) (consumerOrder c) a.mem = a.mem :=
    ingress_image c src dst m hpad hsep
  obtain ⟨result, hRun, hframe, htape, hwords⟩ :=
    canonical_pipeline_terminal c w dst a.mem program width hn hword hhead hfit
  have hRun' : ExecWithin w (PackedPairOutput.pipeline.rename pairsBank) y
      (result.extend pairsBank y) (6 * (n + c.size + o) + 89 * (2 * c.size + o) + 6) := by
    apply ExecWithin.rename pairsBank.injective
    rwa [hy, ← ha]
  refine ⟨result.extend pairsBank y, hi'.seq hRun', ?_, htape, hwords⟩
  intro p hp
  have ht : dst ≤ (consumerLayout c dst).tableBase := Nat.le_add_right ..
  change result.mem p = m p
  rw [hframe p (hp.trans_le ht), ha]
  exact ConsumerIngress.prefix_protected (c.size + o) _ p hp

/-- Retain the original interface for callers that only use the emitted pairs. -/
theorem ingressPipeline_exec (w src dst : ℕ) (m : ℕ → ℕ) (hpad : PaddedRows c src m)
    (hsep : src + 3 * (c.size + o) ≤ dst) (program : Desc) (width : ℕ)
    (hn : 24 ≤ width) (hword : Fits w width)
    (hhead : 2 * ((delimit (eDesc program)).length + 1) ≤ width)
    (hfit : Fits w (max (dst + (n + c.size + o) + 14 * (2 * c.size + o) + 2)
      (3 * (n + c.size + o + (2 * c.size + o)) + 2))) :
    let L := consumerLayout c dst
    let after := (afterRows (c.size + o) (ConsumerIngress.initial src dst n (c.size + o) m)).mem
    let words := circuitConsumerMemory c L (consumerOrder c) after
    let tab := circuitConsumerMemory_valid c L (consumerOrder c) after le_rfl
    let target := packedPairBase c dst
    ∃ result : Data 42,
      ExecWithin w ingressPipeline
        (ingressInitial c src dst width (delimit (eDesc program)).length m) result
        (23 * (c.size + o) + 2 + (6 * (n + c.size + o) + 89 * (2 * c.size + o) + 6)) ∧
      (∀ a < dst, result.mem a = m a) ∧
      ∀ (i : Fin L.count) (j : Fin 4),
        let p := matchedPackedPorts L words tab program width hn hhead (i, j)
        result.mem (target + 8 * i.val + 2 * j.val) = p.1.val ∧
          result.mem (target + 8 * i.val + 2 * j.val + 1) = p.2.val := by
  dsimp only
  obtain ⟨r, hr, hframe, _, hpairs⟩ :=
    ingressPipeline_exec_terminal c w src dst m hpad hsep program width hn hword hhead hfit
  exact ⟨r, hr, hframe, hpairs⟩


end Cslib.WordRAM.RegisterTrace.Compiler.PairSweep
