/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.CircuitDagPrevSearch
public import CslibFrontier.Computability.WordRAM.Trace.CircuitDagConsumerOrder
import all CslibFrontier.Computability.WordRAM.Trace.PairSweep
import all CslibFrontier.Computability.WordRAM.Trace.CanonicalConsumer
import all CslibFrontier.Computability.WordRAM.Trace.PairSweepCircuit

/-!
# Reading `PairSweep.upstream`, `pairWords`, and terminal ports from a `Dag`

For a circuit `C` realized by node `i` of a well-formed, wire-bounded `Dag`, `Dag.prevConsumerWith`
and `Dag.lastConsumerWith` locate the previous (or final) consumer reading wire `w` in the
canonical consumer order `consumerOrder C`. This module connects those queries directly to
`PairSweep.upstream` and `PairSweep.pairWords` on `circuitConsumerMemory C`.

## Main definitions

* `Dag.upstreamWith`, `Dag.upstream`: `PairSweep.upstream` read from a `Dag` without materializing
  the consumer table.
* `Dag.terminalPortWith`, `Dag.terminalPort`: final upstream port of wire `w` after all consumers.
* `Dag.pairWordsWith`, `Dag.pairWords`: the four words of `PairSweep.pairWords` at consumer `k`.

## Main results

* `upstream_circuitConsumerMemory_eq_listPrevIdx`: `PairSweep.upstream` on
  `circuitConsumerMemory C` equals the `listPrevIdx` decoding on `argWires C.code ++ C.code.2`.
* `Dag.upstreamWith_eq`, `Dag.terminalPortWith_eq`, `Dag.pairWordsWith_eq`: whenever the budgeted
  `Dag` query returns `some`, it matches `PairSweep.upstream` / `PairSweep.pairWords` identically.
-/

@[expose] public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.PairSweep

open Circuits Circuits.Boolean Circuits.Circuit

private theorem listPrevIdx_succ_of_lt {l : List ℕ} {P : ℕ → Bool} {k : ℕ} (hk : k < l.length) :
    listPrevIdx l P (k + 1) = if (l[k]?).any P then some k else listPrevIdx l P k := by
  simp only [listPrevIdx, Nat.min_eq_left (Nat.succ_le_of_lt hk), Nat.min_eq_left hk.le,
    List.range_succ, List.filter_append, List.filter_cons, List.filter_nil]
  split_ifs with h
  · simp
  · simp

/-- `PairSweep.upstream` on `circuitConsumerMemory` in the canonical order `consumerOrder C`
is determined by `listPrevIdx` on `argWires C.code ++ C.code.2`. -/
theorem upstream_circuitConsumerMemory_eq_listPrevIdx {n m : ℕ} (C : Circuit signature n m)
    {L : Layout} (hcount : L.count = (orderedConsumers C).length) (rest : ℕ → ℕ) (wire : ℕ) :
    ∀ k ≤ L.count,
      upstream L (circuitConsumerMemory C L ((finCongr hcount).trans (consumerOrder C)) rest)
          wire k =
        match listPrevIdx (argWires C.code ++ C.code.2) (· == wire) k with
        | some j => 3 * (L.wireCount + j) + 2
        | none => 3 * wire + 2 := by
  set order : Fin L.count ≃ CircuitConsumer C := (finCongr hcount).trans (consumerOrder C)
  have hlen : (argWires C.code ++ C.code.2).length = (orderedConsumers C).length := by
    have h2 := congrArg List.length (map_rawConsumer_orderedConsumers C)
    simp only [List.length_map, List.length_append, length_argSlots, List.length_range] at h2
    simpa only [List.length_append, length_argWires, dagArity,
        show C.code.2.length = m by simp [Circuit.code]]
      using h2.symm
  have hget : ∀ (j : ℕ) (hj : j < L.count),
      (argWires C.code ++ C.code.2)[j]? = some (circuitWire C (order ⟨j, hj⟩)) := by
    intro j hj
    have hj' : j < (orderedConsumers C).length := hcount ▸ hj
    have hord : order ⟨j, hj⟩ = consumerOrder C ⟨j, hj'⟩ := rfl
    rw [hord]
    have hslot : ((argSlots C.code.1).map Sum.inl ++ (List.range m).map Sum.inr)[j]? =
        some (rawConsumer C (consumerOrder C ⟨j, hj'⟩)) := by
      rw [← map_rawConsumer_orderedConsumers, List.getElem?_map, List.getElem?_eq_getElem hj']
      rfl
    have hbind : (((argSlots C.code.1).map Sum.inl ++ (List.range m).map Sum.inr)[j]?.bind fun
        | .inl (g, a) => (C.code.1[g]?).bind fun x => x.2[a]?
        | .inr o => C.code.2[o]?) = (argWires C.code ++ C.code.2)[j]? := by
      rw [List.getElem?_append, List.getElem?_append, List.length_map, length_argSlots,
        ← dagArity, length_argWires]
      split_ifs with hlt
      · change _ = (argWires (C.code.1, []))[j]?
        rw [argWires, getElem?_flatMap_args, List.getElem?_map]
        cases (argSlots C.code.1)[j]? <;> rfl
      · by_cases ho : j - dagArity C.code.1 < m
        · rw [List.getElem?_map, List.getElem?_range ho]
          rfl
        · have hge : C.code.2.length ≤ j - dagArity C.code.1 := by
            rw [show C.code.2.length = m by simp [Circuit.code]]; omega
          rw [List.getElem?_map, List.getElem?_eq_none (by simp; omega), Option.map_none,
            Option.bind_none, List.getElem?_eq_none hge]
    rw [← hbind, hslot, Option.bind_some]
    rcases consumerOrder C ⟨j, hj'⟩ with ⟨g, a⟩ | o
    · simp [rawConsumer, circuitWire, Circuit.code, Program.code_eq_ofFn_lines, Line.code]
    · simp [rawConsumer, circuitWire, Circuit.code]
  intro k hk
  induction k with
  | zero => simp [upstream, listPrevIdx_zero]
  | succ k ih =>
    have hklt : k < L.count := by omega
    have hpair := (circuitConsumerMemory_pair C L order rest ⟨k, hklt⟩).1
    have hkl : k < (argWires C.code ++ C.code.2).length := by omega
    rw [upstream, hpair, listPrevIdx_succ_of_lt hkl, hget k hklt, Option.any_some]
    by_cases heq : circuitWire C (order ⟨k, hklt⟩) = wire
    · simp [heq]
    · simp only [heq, ↓reduceIte, beq_eq_false_iff_ne.2 heq, Bool.false_eq_true]
      exact ih (by omega)

end Cslib.WordRAM.RegisterTrace.Compiler.PairSweep

namespace Cslib.Circuits.Boolean.Dag

open Cslib.WordRAM.RegisterTrace.Compiler.PairSweep

variable {F : Type} [DagCodeFamily F] [DagCodeFamilySums F] [DagCodeFamilyPrev F]

/-- Compute `PairSweep.upstream` for wire `w` strictly before consumer `k` using precomputed
`K` and `AG`. Returns `none` only if the budgeted search returns `PrevResult.unknown`. -/
def upstreamWith (D : Dag WireExpr SubstExpr F) (K : DagCache) (AG : List Bool)
    (budget rem i wireCount w k : ℕ) : Option ℕ × ℕ :=
  let res := D.prevConsumerWith K AG budget rem i w k
  match res.1 with
  | .hit j => (some (3 * (wireCount + j) + 2), res.2)
  | .miss => (some (3 * w + 2), res.2)
  | .unknown => (none, res.2)

/-- Compute `PairSweep.upstream` for wire `w` strictly before consumer `k`. -/
def upstream (D : Dag WireExpr SubstExpr F) (budget rem i wireCount w k : ℕ) : Option ℕ × ℕ :=
  D.upstreamWith D.cache D.allGates budget rem i wireCount w k

/-- Compute the terminal port of wire `w` after all consumers of node `i`. -/
def terminalPortWith (D : Dag WireExpr SubstExpr F) (K : DagCache) (AG : List Bool)
    (budget rem i wireCount w : ℕ) : Option ℕ × ℕ :=
  D.upstreamWith K AG budget rem i wireCount w (K.arity i + K.outputCount i)

/-- Compute the terminal port of wire `w` after all consumers of node `i`. -/
def terminalPort (D : Dag WireExpr SubstExpr F) (budget rem i wireCount w : ℕ) : Option ℕ × ℕ :=
  D.terminalPortWith D.cache D.allGates budget rem i wireCount w

/-- Compute the four words of `PairSweep.pairWords` at consumer `k`, given `n` inputs and
`wireCount` wires, using precomputed `K` and `AG`. -/
def pairWordsWith (D : Dag WireExpr SubstExpr F) (K : DagCache) (AG : List Bool)
    (budget rem n i wireCount k : ℕ) : Option (Fin 4 → ℕ) × ℕ :=
  let fuel := D.nodes.length
  let consumer := dagCat (K.arity i) (fun j => (D.argDesc K fuel i j).map Sum.inl)
    (fun o => if o < K.outputCount i then some (.inr o) else none) k
  match consumer with
  | none => (none, rem)
  | some c =>
    let wireOpt := match c with
      | .inl (g, a) => (D.gateDesc K fuel i g).bind fun x => x.2[a]?
      | .inr o => D.outDesc K fuel i o
    match wireOpt with
    | none => (none, rem)
    | some w =>
      let owner := dagConsumerOwner n (K.size i) c
      let up := D.upstreamWith K AG budget rem i wireCount w k
      match up.1 with
      | none => (none, up.2)
      | some u =>
        let vertex := wireCount + k
        (some ![u, 3 * vertex, 3 * vertex + 1, owner], up.2)

/-- Compute the four words of `PairSweep.pairWords` at consumer `k`. -/
def pairWords (D : Dag WireExpr SubstExpr F) (budget rem n i wireCount k : ℕ) :
    Option (Fin 4 → ℕ) × ℕ :=
  D.pairWordsWith D.cache D.allGates budget rem n i wireCount k

/-- Soundness of `Dag.upstreamWith`: any `some u` agrees with `PairSweep.upstream` on
`circuitConsumerMemory C`. -/
theorem upstreamWith_eq {D : Dag WireExpr SubstExpr F}
    (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    {K : DagCache} (hK : K.Valid D) {i n m : ℕ} {C : Circuit signature n m}
    (hC : D.Realizes i C) {L : Layout} (hcount : L.count = (orderedConsumers C).length)
    (rest : ℕ → ℕ) {budget rem w k u : ℕ} (hk : k ≤ L.count)
    (hu : (D.upstreamWith K D.allGates budget rem i L.wireCount w k).1 = some u) :
    u = Cslib.WordRAM.RegisterTrace.Compiler.PairSweep.upstream L (circuitConsumerMemory C L
      ((finCongr hcount).trans (consumerOrder C)) rest) w k := by
  have hsound := prevConsumerWith_sound hD hB hK budget rem i w k
  rw [hC.code] at hsound
  rw [upstream_circuitConsumerMemory_eq_listPrevIdx C hcount rest w k hk]
  unfold upstreamWith at hu
  dsimp only at hu
  cases hr : (D.prevConsumerWith K D.allGates budget rem i w k).1 with
  | unknown => rw [hr] at hu; cases hu
  | hit j =>
    rw [hr] at hu hsound
    simp only [PrevResult.Sound] at hsound
    rw [hsound]
    exact (Option.some.inj hu).symm
  | miss =>
    rw [hr] at hu hsound
    simp only [PrevResult.Sound] at hsound
    rw [hsound]
    exact (Option.some.inj hu).symm

/-- Soundness of `Dag.upstream`. -/
theorem upstream_eq {D : Dag WireExpr SubstExpr F}
    (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    {i n m : ℕ} {C : Circuit signature n m} (hC : D.Realizes i C)
    {L : Layout} (hcount : L.count = (orderedConsumers C).length)
    (rest : ℕ → ℕ) {budget rem w k u : ℕ} (hk : k ≤ L.count)
    (hu : (D.upstream budget rem i L.wireCount w k).1 = some u) :
    u = Cslib.WordRAM.RegisterTrace.Compiler.PairSweep.upstream L (circuitConsumerMemory C L
      ((finCongr hcount).trans (consumerOrder C)) rest) w k :=
  upstreamWith_eq hD hB D.cache_valid hC hcount rest hk hu

/-- Soundness of `Dag.terminalPortWith`: any `some u` agrees with `PairSweep.upstream` at
`L.count`. -/
theorem terminalPortWith_eq {D : Dag WireExpr SubstExpr F}
    (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    {K : DagCache} (hK : K.Valid D) {i n m : ℕ} {C : Circuit signature n m}
    (hC : D.Realizes i C) {L : Layout} (hcount : L.count = (orderedConsumers C).length)
    (rest : ℕ → ℕ) {budget rem w u : ℕ}
    (hu : (D.terminalPortWith K D.allGates budget rem i L.wireCount w).1 = some u) :
    u = Cslib.WordRAM.RegisterTrace.Compiler.PairSweep.upstream L (circuitConsumerMemory C L
      ((finCongr hcount).trans (consumerOrder C)) rest) w L.count := by
  have htot : K.arity i + K.outputCount i = L.count := by
    rw [hcount, ← consumerCount_eq_length hC, consumerCount_eq D, (hK i).2.2, (hK i).2.1,
      Circuit.length_argSlots, dagArity]
  rw [terminalPortWith, htot] at hu
  exact upstreamWith_eq hD hB hK hC hcount rest le_rfl hu

/-- Soundness of `Dag.terminalPort`. -/
theorem terminalPort_eq {D : Dag WireExpr SubstExpr F}
    (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    {i n m : ℕ} {C : Circuit signature n m} (hC : D.Realizes i C)
    {L : Layout} (hcount : L.count = (orderedConsumers C).length)
    (rest : ℕ → ℕ) {budget rem w u : ℕ}
    (hu : (D.terminalPort budget rem i L.wireCount w).1 = some u) :
    u = Cslib.WordRAM.RegisterTrace.Compiler.PairSweep.upstream L (circuitConsumerMemory C L
      ((finCongr hcount).trans (consumerOrder C)) rest) w L.count :=
  terminalPortWith_eq hD hB D.cache_valid hC hcount rest hu

/-- Decode the word vector directly from the canonical consumer and its wire.
Only the predecessor query depends on the remaining search budget. -/
theorem pairWordsWith_fst {D : Dag WireExpr SubstExpr F} (hD : D.ChildrenEarlier)
    {K : DagCache} (hK : K.Valid D) {i : ℕ} (hi : i < D.nodes.length)
    (AG : List Bool) (budget rem n wireCount k : ℕ) :
    (D.pairWordsWith K AG budget rem n i wireCount k).1 = (do
      let c ← D.consumerAt i k
      let w ← D.consumerWire i k
      let u ← (D.upstreamWith K AG budget rem i wireCount w k).1
      let vertex := wireCount + k
      pure ![u, 3 * vertex, 3 * vertex + 1, dagConsumerOwner n (K.size i) c]) := by
  have hconsEq : dagCat (K.arity i) (fun j => (D.argDesc K D.nodes.length i j).map Sum.inl)
      (fun o => if o < K.outputCount i then some (.inr o) else none) k =
      D.consumerAt i k := by
    rw [consumerAt, (hK i).2.2, (hK i).2.1, (D.cache_valid i).2.2, (D.cache_valid i).2.1]
    unfold dagCat
    split_ifs with hlt
    · dsimp only; rw [argAt_eq hD, argDesc_eq hD hK D.nodes.length i hi]
    · rfl
  unfold pairWordsWith
  dsimp only
  rw [hconsEq, consumerWire_eq_slots hD]
  cases D.consumerAt i k with
  | none => rfl
  | some c =>
    rcases c with ⟨g, a⟩ | o
    all_goals
      simp only [gateDesc_eq hD hK _ _ hi, outDesc_eq hD hK _ _ hi, Option.bind_eq_bind,
        Option.bind_some]
      split
      · rename_i h
        rw [h]
        rfl
      · rename_i w h
        rw [h, Option.bind_some]
        cases (D.upstreamWith K AG budget rem i wireCount w k).1 <;> rfl

/-- Soundness of `Dag.pairWordsWith`: any `some vec` agrees with `PairSweep.pairWords` at
consumer `k`. -/
theorem pairWordsWith_eq {D : Dag WireExpr SubstExpr F}
    (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    {K : DagCache} (hK : K.Valid D) {i n m : ℕ} {C : Circuit signature n m}
    (hC : D.Realizes i C) (hi : i < D.nodes.length)
    {L : Layout} (hcount : L.count = (orderedConsumers C).length)
    (rest : ℕ → ℕ) {budget rem k : ℕ} (hk : k < L.count) {vec : Fin 4 → ℕ}
    (hvec : (D.pairWordsWith K D.allGates budget rem n i L.wireCount k).1 = some vec) :
    vec = Cslib.WordRAM.RegisterTrace.Compiler.PairSweep.pairWords L (circuitConsumerMemory C L
      ((finCongr hcount).trans (consumerOrder C)) rest) k := by
  set order : Fin L.count ≃ CircuitConsumer C :=
    (finCongr hcount).trans (consumerOrder C)
  have hk' : k < (orderedConsumers C).length := hcount ▸ hk
  rw [pairWordsWith_fst hD hK hi, consumerAt_eq hD hC ⟨k, hk'⟩,
    consumerWire_eq hD hC ⟨k, hk'⟩] at hvec
  dsimp only [Option.bind_eq_bind, Option.bind_some] at hvec
  obtain ⟨u, hup, hvec⟩ := Option.bind_eq_some_iff.mp hvec
  rw [← Option.some.inj hvec]
  have huEq := upstreamWith_eq hD hB hK hC hcount rest (le_of_lt hk) hup
  have hpair := circuitConsumerMemory_pair C L order rest ⟨k, hk⟩
  have hord : order ⟨k, hk⟩ = consumerOrder C ⟨k, hk'⟩ := rfl
  have hown : dagConsumerOwner n (K.size i) (rawConsumer C (consumerOrder C ⟨k, hk'⟩)) =
      circuitOwner C (consumerOrder C ⟨k, hk'⟩) := by
    rw [circuitOwner_eq_dagConsumerOwner, (hK i).1, hC.code, Circuit.length_code_fst]
  unfold Cslib.WordRAM.RegisterTrace.Compiler.PairSweep.pairWords
  rw [hpair.1, hpair.2, hord, ← huEq, ← hown]

/-- Soundness of `Dag.pairWords`. -/
theorem pairWords_eq {D : Dag WireExpr SubstExpr F}
    (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    {i n m : ℕ} {C : Circuit signature n m} (hC : D.Realizes i C) (hi : i < D.nodes.length)
    {L : Layout} (hcount : L.count = (orderedConsumers C).length)
    (rest : ℕ → ℕ) {budget rem k : ℕ} (hk : k < L.count) {vec : Fin 4 → ℕ}
    (hvec : (D.pairWords budget rem n i L.wireCount k).1 = some vec) :
    vec = Cslib.WordRAM.RegisterTrace.Compiler.PairSweep.pairWords L (circuitConsumerMemory C L
      ((finCongr hcount).trans (consumerOrder C)) rest) k :=
  pairWordsWith_eq hD hB D.cache_valid hC hi hcount rest hk hvec

end Cslib.Circuits.Boolean.Dag
