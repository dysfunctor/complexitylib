/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.CircuitDagWireSort
public import CslibFrontier.Computability.Circuit.Boolean.CodeSubstitution
public import CslibFrontier.Computability.WordRAM.Trace.AugmentedPublicGraph
public import CslibFrontier.Computability.WordRAM.Trace.NativeWriterPinExact
import all CslibFrontier.Computability.WordRAM.Trace.PublicBuses
import all CslibFrontier.Computability.WordRAM.Trace.EventOutput
import all CslibFrontier.Computability.WordRAM.Trace.AugmentedWriterGraph
import all CslibFrontier.Computability.WordRAM.Trace.AugmentedReadTrace
import all CslibFrontier.Computability.WordRAM.Trace.AugmentedWriterTrace
import all CslibFrontier.Computability.WordRAM.Trace.AugmentedPublicGraph
import all CslibFrontier.Computability.WordRAM.Trace.NativeWriterPinExact

/-!
# Arithmetic descriptions of the clock and checker wirings

The clocks and memory checkers of `augmentedGraphCircuit` are glued by wirings and two-constant
substitutions that interleave per-tick blocks. Each is a wire or substitution expression of
constant size:

* `rowPins` (the chronological join of `PublicClock.join` and the register datapath) interleaves
  two block streams: `rowPinsExpr`;
* `PublicBuses.prefixPins` and `headerPins` keep wire numbers, `regPins` reads the low words of
  the register columns: `regPinsExpr`;
* `EventOutput.probePins` reads the probe bits of each event row: `probePinsExpr`;
* `EventOutput.writerInputs` feeds the writer's checker its command sources, probes and final
  read claims: `writerInputsExpr`, with the command sources `writerSourceExpr`;
* the substitutions `readTracePins` (final reads at the fixed output addresses) and
  `commandPins` (command writes at the fixed source addresses) add constant tags and the address
  bits `highBits`: `readTraceExpr`, `commandExpr`.

The remaining wirings of the clocks (`rowAux`, `shiftRows`, `prepare`, `clockOutputs`) are
`Fin.castAdd`, `Fin.natAdd` and the maps above (`Dag.realizes_castAdd`, `Dag.realizes_natAdd`).

## Main results

* `Dag.realizes_rowPins`, `Dag.realizes_prefixPins`, `Dag.realizes_headerPins`,
  `Dag.realizes_regPins`, `Dag.realizes_probePins`, `Dag.realizes_writerInputs`.
* `Dag.realizes_readSubstitution`, `Dag.realizes_commandSubstitution`,
  `Dag.realizes_commandSubstitution_writerSource`.
* `DagWires.nondeg_rowPinsExpr`, … : the structural preimage bounds apply.

Statements about the private maps `prefixPins`, `headerPins`, `regPins`, `probePins`,
`writerInputs` and `writerReadAddress` are private; use them through `import all`.
-/

@[expose] public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.DagWires

open Circuits Circuits.Boolean WireExpr EventOutput PublicBuses PublicCount Jobs

/-- `rowPins q n ticks`: block `p` is the `p`-th block of width `q`, then of width `n`. -/
def rowPinsExpr (q n ticks : ℕ) : WireExpr :=
  cond (q + n) q (digits (q + n) (affine q 0) idE) (digits (q + n) (affine n (ticks * q)) idE)

/-- `regPins r w k`: bit `i` of register `j` is bit `i` of column `j + 2` of a row. -/
def regPinsExpr (w k : ℕ) : WireExpr := digits w (affine k (2 * k)) idE

/-- `probePins checks t w`: the probe bits of event row `p` after the `checks` outputs. -/
def probePinsExpr (checks w : ℕ) : WireExpr :=
  digits (probeWidth w) (affine (outputWidth w) checks) idE

/-- The command sources `writerSourceIndex r w t`: three designated outputs per tick. -/
def writerSourceExpr (r w t : ℕ) : WireExpr :=
  digits 3 (affine (outputWidth w) (t * ((r + 2) * 1) + probeWidth w)) idE

/-- `writerInputs d o c u w n source`, given a description `src` of `source`. -/
def writerInputsExpr (d o c u w : ℕ) (src : WireExpr) : WireExpr :=
  cond 0 d src (cond 0 (u * probeWidth (w + 1))
    (digits (probeWidth (w + 1)) (affine (outputWidth (w + 1)) (o + c)) idE)
    (shiftE (o + (c + u * outputWidth (w + 1)))))

/-- `readTracePins addr` for final read addresses `addr i = base + i`: the writer's probe rows,
then one read row per final read with tag `false`, the address bits and the claimed bit. -/
def readTraceExpr (a w u base : ℕ) : SubstExpr :=
  let R := (a + (w + 1)) + 1
  .cond 0 (u * R) (.inp idE)
    (.cond R 1 (.const false)
      (.cond R a (.bit (digits R (affine 1 base) (affine 0 0)) (a - 1) (modE R))
        (.cond R w (.const false) (.inp (digits R (affine 1 (u * R)) (affine 0 0))))))

/-- `commandPins src` for command sources described by `src`: one write row per command with
tag `true`, the source address bits and the command bit, then the writer's probe rows and the
final read claims. -/
def commandExpr (a w d u : ℕ) (src : WireExpr) : SubstExpr :=
  let R := (a + (w + 1)) + 1
  .cond 0 ((d + u) * R)
    (.cond 0 (d * R)
      (.cond R 1 (.const true)
        (.cond R a (.bit (comp src (divE R)) (a - 1) (modE R))
          (.cond R w (.const false) (.inp (divE R)))))
      (.inp (shiftE d)))
    (.inp (shiftE (d + u * R)))

theorem eval_rowPinsExpr (q n ticks : ℕ) (j : Fin (ticks * (q + n))) :
    (rowPinsExpr q n ticks).eval j = (rowPins q n ticks j).val := by
  obtain ⟨⟨p, b⟩, rfl⟩ := finProdFinEquiv.surjective j
  simp only [rowPins, Equiv.symm_apply_apply, finProdFinEquiv_apply_val, rowPinsExpr]
  refine Fin.addCases (fun i => ?_) (fun i => ?_) b
  · simp only [Fin.addCases_left, Fin.val_castAdd, finProdFinEquiv_apply_val]
    rw [eval_cond_of_lt i.isLt, eval_digits_add_mul (by omega)]
    simp only [eval_affine]
    ring
  · simp only [Fin.addCases_right, Fin.val_natAdd, finProdFinEquiv_apply_val]
    rw [eval_cond_add (by omega), eval_digits_add_mul (by omega)]
    simp only [eval_affine]
    ring

private theorem eval_regPinsExpr {r w k : ℕ} (h : w ≤ k) (u : Fin (r * w)) :
    (regPinsExpr w k).eval u = (regPins r w k h u).val := by
  obtain ⟨⟨j, i⟩, rfl⟩ := finProdFinEquiv.surjective u
  simp only [regPins, Equiv.symm_apply_apply, finProdFinEquiv_apply_val, regPinsExpr,
    Fin.val_succ, Fin.val_castLE]
  rw [eval_digits_add_mul i.isLt]
  simp only [eval_affine]
  ring

private theorem eval_probePinsExpr (checks t w : ℕ) (i : Fin (t * probeWidth w)) :
    (probePinsExpr checks w).eval i = (probePins checks t w i).val := by
  rw [probePins_val, probePinsExpr, eval_digits]
  simp only [eval_affine]
  ring

theorem eval_writerSourceExpr (r w t : ℕ) (i : Fin (t * 3)) :
    (writerSourceExpr r w t).eval i = (writerSourceIndex r w t i).val := by
  obtain ⟨⟨q, s⟩, rfl⟩ := finProdFinEquiv.surjective i
  simp only [writerSourceIndex, Equiv.symm_apply_apply, physicalCommandIndex_val,
    finProdFinEquiv_apply_val, writerSourceExpr]
  rw [eval_digits_add_mul s.isLt]
  simp only [eval_affine]
  ring

private theorem eval_writerInputsExpr {d o c u w n : ℕ} (source : Fin d → Fin o) {src : WireExpr}
    (hsrc : ∀ i : Fin d, src.eval i = (source i).val) (j : Fin (d + (u * probeWidth (w + 1) + n))) :
    (writerInputsExpr d o c u w src).eval j = (writerInputs d o c u w n source j).val := by
  simp only [writerInputsExpr, writerInputs]
  refine Fin.addCases (fun i => ?_) (fun j => ?_) j
  · rw [Fin.addCases_left, Fin.val_castAdd, eval_cond_zero_of_lt i.isLt, hsrc]
    simp
  · rw [Fin.addCases_right, Fin.val_natAdd, eval_cond_zero_add]
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · rw [Fin.addCases_left, Fin.val_castAdd, eval_cond_zero_of_lt i.isLt]
      simp only [Fin.val_castAdd, Fin.val_natAdd, probePins_val, eval_digits, eval_affine]
      ring
    · rw [Fin.addCases_right, Fin.val_natAdd, eval_cond_zero_add]
      simp only [Fin.val_natAdd, eval_affine]
      ring

/-! #### Fanout and non-degeneracy of the wiring expressions -/

theorem fanout_rowPinsExpr (q n t : ℕ) :
    (rowPinsExpr q n t).fanout ≤ 2 * (q + n) + 2 := by
  simp only [rowPinsExpr, WireExpr.fanout]
  split_ifs <;> omega

theorem nondeg_rowPinsExpr {q n : ℕ} (ticks : ℕ) (hq : 0 < q) (hn : 0 < n) :
    (rowPinsExpr q n ticks).Nondeg := by
  simp [rowPinsExpr, Nondeg]
  omega

theorem fanout_regPinsExpr (w k : ℕ) : (regPinsExpr w k).fanout ≤ w + 1 := by
  simp only [regPinsExpr, WireExpr.fanout]
  split_ifs <;> omega

theorem nondeg_regPinsExpr {w k : ℕ} (hk : 0 < k) : (regPinsExpr w k).Nondeg := by
  simp [regPinsExpr, Nondeg]
  omega

theorem fanout_probePinsExpr (checks w : ℕ) :
    (probePinsExpr checks w).fanout = EventOutput.probeWidth w := by
  simp [probePinsExpr, WireExpr.fanout, EventOutput.probeWidth]

theorem nondeg_probePinsExpr (checks w : ℕ) : (probePinsExpr checks w).Nondeg := by
  simp [probePinsExpr, Nondeg]

theorem nondeg_writerSourceExpr (r w t : ℕ) : (writerSourceExpr r w t).Nondeg := by
  simp [writerSourceExpr, Nondeg]

theorem fanout_writerInputsExpr (d o c u w : ℕ) (r t : ℕ) :
    (writerInputsExpr d o c u w (writerSourceExpr r (w + 1) t)).fanout =
      4 + EventOutput.probeWidth (w + 1) := by
  simp [writerInputsExpr, writerSourceExpr, WireExpr.fanout,
    EventOutput.probeWidth]
  omega

theorem nondeg_writerInputsExpr (d o c u w : ℕ) {src : WireExpr} (hs : src.Nondeg) :
    (writerInputsExpr d o c u w src).Nondeg := by
  simp [writerInputsExpr, Nondeg, hs]

theorem nondeg_readTraceExpr (a w u base : ℕ) : (readTraceExpr a w u base).Nondeg := by
  simp [readTraceExpr, SubstExpr.Nondeg, Nondeg]

theorem nondeg_commandExpr (a w d u : ℕ) (src : WireExpr) : (commandExpr a w d u src).Nondeg := by
  simp [commandExpr, SubstExpr.Nondeg, Nondeg]

end Cslib.WordRAM.RegisterTrace.Compiler.DagWires

namespace Cslib.Circuits.Boolean.Dag

open WireExpr Cslib.WordRAM Cslib.WordRAM.RegisterTrace RegisterTrace.Compiler
open RegisterTrace.Compiler.DagWires RegisterTrace.Compiler.EventOutput
open RegisterTrace.Compiler.PublicBuses RegisterTrace.Compiler.PublicCount RegisterTrace.Jobs

/-- Substitution nodes use the same pair of shared constants as the typed circuit. -/
theorem realizes_subst {W S F : Type*} [DagWireMap W] [DagSubstMap S] [DagCodeFamily F]
    {D : Dag W S F} {i n m : ℕ} {ρ' : S} (ρ : Fin m → Fin n ⊕ Bool)
    (h : D.nodes[i]? = some (.subst n m ρ'))
    (hρ : ∀ j : Fin m, DagSubstMap.subst ρ' j = (ρ j).map Fin.val id) :
    D.Realizes i (substituteCircuit ρ) := by
  refine ⟨by rw [h]; rfl, ?_⟩
  rw [D.code_of_getElem? h (by simp [DagNode.children]), DagNode.eval]
  refine Prod.ext rfl (List.ext_getElem (by simp [Circuit.code]) fun j h₁ h₂ => ?_)
  simp only [List.getElem_map, List.getElem_range, Circuit.code, List.getElem_ofFn]
  rw [toNat_outputs_substituteCircuit, hρ ⟨j, by simpa using h₁⟩]
  rcases ρ ⟨j, _⟩ with x | b <;> rfl

variable {S F : Type} [DagSubstMap S] [DagCodeFamily F] {D : Dag WireExpr S F} {i : ℕ}

/-- The chronological interleaving `rowPins`, used by `PublicClock.join` and `afterFetch`. -/
theorem realizes_rowPins {q n ticks : ℕ}
    (h : D.nodes[i]? = some (.wire (ticks * q + ticks * n) (ticks * (q + n))
      (rowPinsExpr q n ticks))) :
    D.Realizes i (Circuit.wiring signature (rowPins q n ticks)) :=
  realizes_wiring _ h fun j => eval_rowPinsExpr q n ticks j

/-- The predecessor rows of `shiftRows` keep their wire numbers. -/
private theorem realizes_prefixPins {Dw t : ℕ}
    (h : D.nodes[i]? = some (.wire (Dw + t * Dw) (t * Dw) idE)) :
    D.Realizes i (Circuit.wiring signature (prefixPins Dw t)) :=
  realizes_wiring_shift (b := 0) _ (fun j => by simp [prefixPins]) h

/-- The header columns of `prepare` keep their wire numbers. -/
private theorem realizes_headerPins {r k : ℕ}
    (h : D.nodes[i]? = some (.wire ((r + 2) * k) (2 * k) idE)) :
    D.Realizes i (Circuit.wiring signature (headerPins r k)) :=
  realizes_wiring_shift (b := 0) _ (fun j => by simp [headerPins]) h

/-- The register words of `prepare`. -/
private theorem realizes_regPins {r w k : ℕ} (hw : w ≤ k)
    (h : D.nodes[i]? = some (.wire ((r + 2) * k) (r * w) (regPinsExpr w k))) :
    D.Realizes i (Circuit.wiring signature (regPins r w k hw)) :=
  realizes_wiring _ h fun u => eval_regPinsExpr hw u

/-- The probe bits read by `checkMemory`. -/
private theorem realizes_probePins {checks t w : ℕ}
    (h : D.nodes[i]? = some (.wire (checks + t * outputWidth w) (t * probeWidth w)
      (probePinsExpr checks w))) :
    D.Realizes i (Circuit.wiring signature (probePins checks t w)) :=
  realizes_wiring _ h fun j => eval_probePinsExpr checks t w j

/-- The inputs of the writer's checker in `attachWriter`, for `augmentedGraphCircuit`'s command
sources `writerSourceIndex`. -/
private theorem realizes_writerInputs {r t c u w n : ℕ}
    (h : D.nodes[i]? = some (.wire ((t * ((r + 2) * 1) + t * outputWidth w + 1 +
        (c + u * outputWidth (w + 1))) + n) (t * 3 + (u * probeWidth (w + 1) + n))
      (writerInputsExpr (t * 3) (t * ((r + 2) * 1) + t * outputWidth w + 1) c u w
        (writerSourceExpr r w t)))) :
    D.Realizes i (Circuit.wiring signature
      (writerInputs (t * 3) _ c u w n (writerSourceIndex r w t))) :=
  realizes_wiring _ h fun j => eval_writerInputsExpr _ (eval_writerSourceExpr r w t) j

private theorem val_lt_mul' {n r : ℕ} (e : Fin n) (f : Fin r) : f.val + r * e.val < n * r :=
  (finProdFinEquiv (e, f)).isLt

private theorem highBits_testBit {a z : ℕ} (hz : z < 2 ^ a) (s : Fin a) :
    BitString.highBits a z s = z.testBit (a - 1 - s) := by
  rw [BitString.highBits_apply_testBit hz, Fin.val_rev]
  congr 1
  omega

/-- The final reads' substitution `WriterPins.readSubstitution` for read addresses
`addr i = base + i`, such as `writerReadAddress`. -/
theorem realizes_readSubstitution {D : Dag WireExpr SubstExpr F} {a w u n base : ℕ}
    (addr : Fin n → Fin (2 ^ a))
    (haddr : ∀ i, (addr i).val = base + i)
    (h : D.nodes[i]? = some (.subst (u * ((a + (w + 1)) + 1) + n) ((u + n) * ((a + (w + 1)) + 1))
      (readTraceExpr a w u base))) :
    D.Realizes i (WriterPins.readSubstitution (w := w) (u := u) addr) := by
  refine realizes_subst _ h fun j => ?_
  obtain ⟨⟨p, k⟩, rfl⟩ := finProdFinEquiv.surjective j
  simp only [SubstExpr.subst_eq_eval, readTracePins, BitString.blocksEquiv_symm_apply,
    Equiv.symm_apply_apply, finProdFinEquiv_apply_val, readTraceExpr]
  refine Fin.addCases (fun p => ?_) (fun p => ?_) p
  · simp only [Fin.append_left, Fin.val_castAdd]
    rw [SubstExpr.eval_cond_zero_of_lt (val_lt_mul' p k)]
    simp
  rw [Fin.append_right, Fin.val_natAdd, show (k : ℕ) + (a + (w + 1) + 1) * (u + p) =
    u * (a + (w + 1) + 1) + (k + (a + (w + 1) + 1) * p) by ring, SubstExpr.eval_cond_zero_add]
  refine Fin.cases ?_ (fun k => ?_) k
  · rw [Fin.val_zero, SubstExpr.eval_cond_of_lt (by omega)]
    rfl
  rw [Fin.val_succ, show (k : ℕ) + 1 + (a + (w + 1) + 1) * p = 1 + k + (a + (w + 1) + 1) * p by
    ring, SubstExpr.eval_cond_add (by omega)]
  simp only [readRowPins, Fin.cons_succ]
  refine Fin.addCases (fun s => ?_) (fun s => ?_) k
  · rw [Fin.val_castAdd, SubstExpr.eval_cond_of_lt s.isLt, Fin.append_left,
      SubstExpr.eval_bit, eval_digits_add_mul (by omega), eval_digits_add_mul (by omega),
      highBits_testBit (addr p).isLt, haddr]
    simp only [eval_affine]
    rw [show 1 * (p : ℕ) + base + (0 * s + 0) = base + p by ring,
      show 0 * (p : ℕ) + 0 + (1 * s + 0) = s by ring]
    rfl
  rw [Fin.val_natAdd, SubstExpr.eval_cond_add (by omega), Fin.append_right]
  by_cases hs : s = Fin.last w
  · subst hs
    rw [Fin.val_last, show w + (a + (w + 1) + 1) * p = w + 0 + (a + (w + 1) + 1) * p by ring,
      SubstExpr.eval_cond_add (by omega), ite_eq_left rfl, SubstExpr.eval_inp,
      eval_digits_add_mul (by omega)]
    simp only [eval_affine, Sum.map_inl, Fin.val_natAdd]
    congr 1
    ring
  · have hw : (s : ℕ) < w := by
      have := Fin.val_lt_last hs
      simpa using this
    rw [SubstExpr.eval_cond_of_lt hw, ite_eq_right hs]
    rfl

/-- The command writes' substitution `WriterPins.commandSubstitution` for command sources
described by `srcE`, such as `writerSource` (described by `writerSourceExpr`). -/
theorem realizes_commandSubstitution {D : Dag WireExpr SubstExpr F} {a w d u n : ℕ}
    (src : Fin d → Fin (2 ^ a)) {srcE : WireExpr} (hsrc : ∀ i : Fin d, srcE.eval i = (src i).val)
    (h : D.nodes[i]? = some (.subst (d + (u * ((a + (w + 1)) + 1) + n))
      ((d + u) * ((a + (w + 1)) + 1) + n) (commandExpr a w d u srcE))) :
    D.Realizes i (WriterPins.commandSubstitution (w := w) (u := u) (n := n) src) := by
  refine realizes_subst _ h fun j => ?_
  simp only [SubstExpr.subst_eq_eval, commandPins, commandExpr]
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  swap
  · rw [Fin.addCases_right, Fin.val_natAdd, SubstExpr.eval_cond_zero_add]
    simp only [SubstExpr.eval_inp, eval_affine, Sum.map_inl, Fin.val_natAdd]
    congr 1
    ring
  rw [Fin.addCases_left, Fin.val_castAdd, SubstExpr.eval_cond_zero_of_lt j.isLt]
  obtain ⟨⟨p, k⟩, rfl⟩ := finProdFinEquiv.surjective j
  simp only [BitString.blocksEquiv_symm_apply, Equiv.symm_apply_apply, finProdFinEquiv_apply_val]
  refine Fin.addCases (fun p => ?_) (fun p => ?_) p
  swap
  · rw [Fin.append_right, Fin.val_natAdd, show (k : ℕ) + (a + (w + 1) + 1) * (d + p) =
      d * (a + (w + 1) + 1) + (k + (a + (w + 1) + 1) * p) by ring, SubstExpr.eval_cond_zero_add]
    simp only [SubstExpr.eval_inp, eval_affine, Sum.map_inl, Fin.val_natAdd, Fin.val_castAdd,
      finProdFinEquiv_apply_val]
    congr 1
    ring
  rw [Fin.append_left, Fin.val_castAdd, SubstExpr.eval_cond_zero_of_lt (val_lt_mul' p k)]
  refine Fin.cases ?_ (fun k => ?_) k
  · rw [Fin.val_zero, SubstExpr.eval_cond_of_lt (by omega)]
    rfl
  rw [Fin.val_succ, show (k : ℕ) + 1 + (a + (w + 1) + 1) * p = 1 + k + (a + (w + 1) + 1) * p by
    ring, SubstExpr.eval_cond_add (by omega), Fin.cons_succ]
  refine Fin.addCases (fun s => ?_) (fun s => ?_) k
  · rw [Fin.val_castAdd, SubstExpr.eval_cond_of_lt s.isLt, Fin.append_left,
      SubstExpr.eval_bit, eval_comp, eval_digits_add_mul (by omega), eval_digits_add_mul (by omega),
      highBits_testBit (src p).isLt]
    simp only [eval_affine]
    rw [show 1 * (p : ℕ) + 0 + (0 * s + 0) = p by ring,
      show 0 * (p : ℕ) + 0 + (1 * s + 0) = s by ring, hsrc]
    rfl
  rw [Fin.val_natAdd, SubstExpr.eval_cond_add (by omega), Fin.append_right]
  by_cases hs : s = Fin.last w
  · subst hs
    rw [Fin.val_last, show w + (a + (w + 1) + 1) * p = w + 0 + (a + (w + 1) + 1) * p by ring,
      SubstExpr.eval_cond_add (by omega), ite_eq_left rfl, SubstExpr.eval_inp,
      eval_digits_add_mul (by omega)]
    simp only [eval_affine, Sum.map_inl, Fin.val_castAdd]
    congr 1
    ring
  · have hw : (s : ℕ) < w := by
      have := Fin.val_lt_last hs
      simpa using this
    rw [SubstExpr.eval_cond_of_lt hw, ite_eq_right hs]
    rfl

/-- The command writes of `augmentedGraphCircuit`: sources `writerSource`. -/
theorem realizes_commandSubstitution_writerSource {D : Dag WireExpr SubstExpr F}
    {r W w t u n : ℕ} (hb : Fits W (writerBase r W t))
    (h : D.nodes[i]? = some (.subst (t * 3 + (u * ((W + 1 + (w + 1)) + 1) + n))
      ((t * 3 + u) * ((W + 1 + (w + 1)) + 1) + n)
      (commandExpr (W + 1) w (t * 3) u (writerSourceExpr r W t)))) :
    D.Realizes i (WriterPins.commandSubstitution (w := w) (u := u) (n := n)
      (writerSource r W t hb)) :=
  realizes_commandSubstitution _ (fun j => eval_writerSourceExpr r W t j) h

/-- The final reads of `augmentedGraphCircuit`: addresses `writerReadAddress`. -/
private theorem realizes_readSubstitution_writerReadAddress {D : Dag WireExpr SubstExpr F}
    {r W w n t u : ℕ} (hW : WriterFits r W n t)
    (h : D.nodes[i]? = some (.subst
      (u * ((W + 1 + (w + 1)) + 1) + Writer.StreamPipeline.bitCount W n t)
      ((u + Writer.StreamPipeline.bitCount W n t) * ((W + 1 + (w + 1)) + 1))
      (readTraceExpr (W + 1) w u (writerBase r W t)))) :
    D.Realizes i (WriterPins.readSubstitution (w := w) (u := u) (writerReadAddress r W n t hW)) :=
  realizes_readSubstitution _ (fun _ => rfl) h

end Cslib.Circuits.Boolean.Dag
