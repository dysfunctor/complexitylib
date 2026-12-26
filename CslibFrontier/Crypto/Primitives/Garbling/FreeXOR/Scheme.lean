/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.Garbling.FreeXOR
public import CslibFrontier.Crypto.Primitives.Garbling.GateGadget.Scheme
import CslibFrontier.Crypto.Primitives.Garbling.PointPermute.Simulator

/-!
# Free-XOR garbling as a garbling scheme

Definitions and correctness only. The efficiency certificates of the scheme
(`CslibFrontier.Crypto.Primitives.Garbling.FreeXOR.Efficient`), its word simulator
(`CslibFrontier.Crypto.Primitives.Garbling.FreeXOR.Simulator`) and its simulation privacy
(`prv.sim`) under `CircularCorrelationRobust`, by a certified reduction
(`CslibFrontier.Crypto.Primitives.Garbling.FreeXOR.Reduction`,
`CslibFrontier.Crypto.Primitives.Garbling.FreeXOR.PrvSim`), build on it.

The Free-XOR garbling of `CslibFrontier.Crypto.Primitives.Garbling.FreeXOR`, after Kolesnikov and
Schneider [KolesnikovSchneider2008] and Choi, Katz, Kumaresan and Zhou
[ChoiKatzKumaresanZhou2012], as a garbling scheme in the sense of Bellare, Hoang and Rogaway
[BellareHoangRogaway2012] (`Garbling.Scheme`) over valid conventional circuits (`ValidCircuit`):
`FreeXOR.scheme hash`, with the hash family `hash`, compiled via `GateGadget.WordGadget`
(`FreeXOR.gadget hash`). Every gate whose truth table is XOR is marked free and emits no garbled
rows; every other gate gets four point-and-permute rows masked by two single-key calls to
`H'(x, t) = CCR.atLevel hash k ((x, false), t)`.

At security parameter `k`, a label is a `(k + 1)`-bit key followed by its colour bit. Slot `a` of
row `i` of gate `g` has the tweak `8 g + 2 i + a` reduced modulo `2 ^ k` (`PointPermute.tweak`).
The coins are the `k + 1` bits of the offset key `R`, then the `n + q` base labels of the `n`
input wires and `q` gate wires; the offset is `CCR.offset R = (R, true)`. Correctness holds for
every hash family, even when tweaks collide (`FreeXOR.scheme_correct`).

`Gb` writes the garbled function `F` as the header `(k, n, m, q)`, in unary, followed for each gate
by its two argument wires `A g` and `B g` as `w`-bit numbers (`w` the bit length of `n + q`), a bit
that is set when the gate computes XOR, and four `(k + 2)`-bit rows when the gate does not compute
XOR. XOR gates have no rows [KolesnikovSchneider2008]. The encoding information `e` lists both
labels of each input wire, so `En` is `projectiveEncode`; the decoding information `d` lists the
colours of the zero labels of the `m` output wires, and `De` is `PointPermute.decodeWord`.

The scheme is correct (`FreeXOR.scheme_correct`) but not valid in the sense of
[BellareHoangRogaway2012] (§3.1, p. 7: the length condition requires `|F|`, `|e|`, and `|d|` to
depend only on `(k, f.n, f.m, |f|)`, and non-degeneracy requires `e` and `d` to depend only on
those and the coins). Here `|F|` depends on the number of non-XOR gates, so the length condition
fails, and `d` holds the colours of output zero labels propagated from the gate flags, so
non-degeneracy fails too. [ChoiKatzKumaresanZhou2012] (§2.2, p. 5, locator not verified) likewise
send no ciphertexts for XOR gates. Simulation privacy does not use validity.

The garbler and the evaluator are list programs. The garbler writes the typed garbling
`FreeXOR.garbleWith` of `ConventionalCircuit.toCircuit f` (`FreeXOR.gb_eq_encodeGarbled`), and the
evaluator follows every fixed point of the typed evaluation round
(`FreeXOR.evalWord_encodeFn`), so correctness follows from `FreeXOR.Garbled.run_garbleWith` and
`ConventionalCircuit.eval_toCircuit`.

## Main definitions

* `Cslib.Crypto.Garbling.FreeXOR.isXorGate`, `freeCircuit`: XOR-gate flags on conventional circuits.
* `Cslib.Crypto.Garbling.FreeXOR.simPropWords`, `simBaseLabels`: topology-and-flag label
  propagation via `GateGadget.topoFold` (`simPropWords` is used by the simulator; `simBaseLabels`
  is shared with the simulator and reduction).
* `Cslib.Crypto.Garbling.FreeXOR.gadget`: the Free-XOR `GateGadget.WordGadget`.
* `Cslib.Crypto.Garbling.FreeXOR.scheme`: Free-XOR garbling as a garbling scheme.
* `Cslib.Crypto.Garbling.FreeXOR.encodeFn`, `Cslib.Crypto.Garbling.FreeXOR.encodeGarbled`: the
  words of a typed garbled table and of a typed garbled circuit.

## Main results

* `Cslib.Crypto.Garbling.FreeXOR.simPropWords_eq_propagate`: `simPropWords` matches `propagate`.
* `Cslib.Crypto.Garbling.FreeXOR.gb_eq_encodeGarbled`: the garbler computes `garbleWith`.
* `Cslib.Crypto.Garbling.FreeXOR.evalWord_encodeFn`: the evaluator computes the typed evaluation.
* `Cslib.Crypto.Garbling.FreeXOR.scheme_correct`: the scheme is correct.

## References

* [V. Kolesnikov, T. Schneider, *Improved Garbled Circuit: Free XOR Gates and
  Applications*][KolesnikovSchneider2008]
* [S. G. Choi, J. Katz, R. Kumaresan, H.-S. Zhou, *On the Security of the "Free-XOR"
  Technique*][ChoiKatzKumaresanZhou2012]
* [M. Bellare, V. T. Hoang, P. Rogaway, *Foundations of Garbled Circuits*][BellareHoangRogaway2012]
-/

public section

namespace Cslib.Crypto.Garbling.FreeXOR

open Cslib.Circuits GateGadget

/-! ### XOR gates and label propagation -/

/-- Whether gate `g` of `f` computes XOR. -/
@[expose] def isXorGate (f : ConventionalCircuit) (g : Fin f.q) : Bool :=
  decide (f.G g = xor)

/-- Whether `t` is the four-bit XOR truth table `[false, true, true, false]` (`t.length == 4` with
entries `[G 0 0, G 0 1, G 1 0, G 1 1] = [false, true, true, false]`). -/
@[expose] def isXorTable (t : List Bool) : Bool :=
  t.length == 4 && !t.getD 0 false && t.getD 1 false && t.getD 2 false && !t.getD 3 false

/-- `isXorTable` on a gate's truth table agrees with `decide (G = xor)`. -/
theorem isXorTable_eq (G : Bool → Bool → Bool) :
    isXorTable [G false false, G false true, G true false, G true true] = decide (G = xor) := by
  by_cases h : G = xor
  · subst h
    decide
  · rw [decide_eq_false h]
    by_contra htrue
    apply h
    funext a b
    simp only [isXorTable, List.length_cons, List.length_nil, Nat.reduceAdd, beq_self_eq_true,
      Bool.true_and, List.getD_cons_zero, List.getD_cons_succ] at htrue
    cases a <;> cases b <;> simp_all

/-- Whether each gate of `toCircuit f` is free (computes XOR). -/
@[expose] noncomputable def freeCircuit (f : ValidCircuit) :
    Fin (ConventionalCircuit.toCircuit f).size → Bool :=
  fun g => isXorGate f.val (g.cast (ConventionalCircuit.size_toCircuit f))

/-- The wire label words of the first `n + s` wires read/propagated from `coins` over topology `t`
and XOR flags `free`: inputs and non-XOR gates read `(k + 2)`-bit blocks from `coins`, and XOR
gates XOR their arguments' labels. -/
@[expose] def simPropWords (k : ℕ) (t : Topo) (free coins : List Bool) : ℕ → List (List Bool) :=
  topoFold t (fun i => BitString.listRow (k + 2) i coins) fun g a b =>
    if free.getD g false then List.zipWith xor a b
    else BitString.listRow (k + 2) (t.n + g) coins

/-- A base label read from `coins` at wire `w`. -/
@[expose] def simBaseLabels {n s : ℕ} (k : ℕ) (coins : List Bool) (w : Wire n s) :
    BitString (k + 1) × Bool :=
  labelOfWord k (BitString.listRow (k + 2) w.toNat coins)

/-! ### Words and gate gadget -/

variable (hash : List Bool → List Bool → List Bool)

/-- The key-only hash at parameter `k` on words: hash the `(k + 1)`-bit key of `a` paired with
colour `false` and the tweak `t`, reading the first `k + 2` bits. -/
@[expose] def keyHashWord (k : ℕ) (a t : List Bool) : List Bool :=
  hashWord hash k (BitString.listRow (k + 1) 0 a ++ [false]) t

/-- A key-hash word has `k + 2` bits. -/
@[simp] theorem length_keyHashWord (k : ℕ) (a t : List Bool) :
    (keyHashWord hash k a t).length = k + 2 :=
  length_hashWord hash k _ t

/-- Row `inp.slot` of a non-XOR gate from its four-bit truth table, global offset and wire zero
labels. -/
@[expose] def rowWord (inp : GarbleGateIn) : List Bool :=
  let b₀ := inp.slot.testBit 1 ^^ colourWord inp.secParam inp.left
  let b₁ := inp.slot.testBit 0 ^^ colourWord inp.secParam inp.right
  let bit := inp.table.getD ((if b₀ then 2 else 0) + (if b₁ then 1 else 0)) false
  let out := List.zipWith xor inp.out (maskWord inp.secParam inp.offset bit)
  let m₀ := keyHashWord hash inp.secParam
    (List.zipWith xor inp.left (maskWord inp.secParam inp.offset b₀))
    (PointPermute.tweak inp.secParam inp.gate inp.slot 0)
  let m₁ := keyHashWord hash inp.secParam
    (List.zipWith xor inp.right (maskWord inp.secParam inp.offset b₁))
    (PointPermute.tweak inp.secParam inp.gate inp.slot 1)
  List.zipWith xor out (List.zipWith xor m₀ m₁)

/-- Evaluation of a non-XOR gate: select the row indexed by the argument label colours and unmask
it with the two key-only hashes. -/
@[expose] def evalNonXor (inp : EvalGateIn) : List Bool :=
  let i := (if colourWord inp.secParam inp.left then 2 else 0) +
    (if colourWord inp.secParam inp.right then 1 else 0)
  List.zipWith xor (inp.cts.getD i [])
    (List.zipWith xor
      (keyHashWord hash inp.secParam inp.left (PointPermute.tweak inp.secParam inp.gate i 0))
      (keyHashWord hash inp.secParam inp.right (PointPermute.tweak inp.secParam inp.gate i 1)))

/-- The Free-XOR word-level gate gadget: XOR gates (`isXorTable tt = true`) are free with tag bit
`true` and no ciphertexts; non-XOR gates carry tag bit `false`, take a fresh per-gate coin label as
their zero label, and emit four point-and-permute rows. -/
@[expose] def gadget : WordGadget where
  numCt := 4
  hasGateCoin := true
  freeTag := true
  isFreeTable := isXorTable
  zeroOut inp := inp.gateCoin
  garbleCt := rowWord hash
  evalOut := evalNonXor hash
  length_zeroOut_le _ _ _ hc := hc
  length_evalOut_le inp := by
    simp only [evalNonXor, List.length_zipWith, length_keyHashWord]
    omega

/-- `Ev(F, X)`: evaluate a Free-XOR garbled function `F` on garbled input `X`. -/
@[expose] def evalWord (F X : List Bool) : List Bool :=
  (gadget hash).evalWord F X

/-- **Free-XOR garbling** as a garbling scheme over valid conventional circuits, with the hash
family `hash`. -/
@[expose] def scheme : Scheme ValidCircuit :=
  (gadget hash).scheme Subtype.val

/-- Its length readers are `(n, m, q)` and its semantics is `ConventionalCircuit.evalCirc`. -/
theorem scheme_isCircuitScheme : (scheme hash).IsCircuitScheme :=
  ⟨fun _ => ⟨rfl, rfl, rfl⟩, fun _ _ => rfl⟩

/-! ### The typed garbling -/

open ConventionalCircuit

private theorem fullInterpretation_eq_of_op_eq {op : FullOp 2 Bool} {fn : (Fin 2 → Bool) → Bool}
    (hop : op = .fn fn) (v : Fin ((fullSignature 2 Bool).Arity op) → Bool)
    (har : (fullSignature 2 Bool).Arity op = 2) :
    fullInterpretation op v = fn (fun a => v (Fin.cast har.symm a)) := by
  subst hop
  rfl

/-- Evaluating gate `g` of `toCircuit f` under `fullInterpretation` applies `f.1.G` to its two
arguments. -/
theorem fullInterpretation_lines_toCircuit (f : ValidCircuit) (g : Fin (toCircuit f).size)
    (v : Fin ((fullSignature 2 Bool).Arity ((toCircuit f).program.lines g).op) → Bool) :
    fullInterpretation ((toCircuit f).program.lines g).op v =
      f.val.G (g.cast (size_toCircuit f))
        (v (Fin.cast (arity_topology_toCircuit f g).symm 0))
        (v (Fin.cast (arity_topology_toCircuit f g).symm 1)) :=
  fullInterpretation_eq_of_op_eq (congrArg Line.op (lines_toCircuit f g)) v
    (arity_topology_toCircuit f g)

/-- Free gates of `toCircuit f` compute the XOR of their arguments under `fullInterpretation`. -/
theorem hfree_toCircuit (f : ValidCircuit) :
    ∀ g, freeCircuit f g = true →
      ∀ v, fullInterpretation ((toCircuit f).program.lines g).op v = ∑ k, v k := by
  intro g hg v
  simp only [freeCircuit, isXorGate, decide_eq_true_eq] at hg
  erw [fullInterpretation_lines_toCircuit, hg,
    (Fin.sum_congr' _ (arity_topology_toCircuit f g).symm).symm]
  rw [Fin.sum_univ_two, Bool.add_eq_xor]
  rfl

/-- Row `i` of non-free gate `g` of `τ`, with colours read in binary, first argument most
significant. -/
@[expose] def garbledRowOf {n m s : ℕ} (τ : Circuit.Topology n m s) {free : Fin s → Bool}
    (g : Fin s) (hg : free g = false) (i : ℕ) : GarbledRow τ free :=
  ⟨⟨g, hg⟩, fun a => i.testBit (τ.arity g - 1 - a)⟩

/-- The tweaks of the slots of `(τ, free)` at parameter `k`: slot `a` of row `ρ` of gate `g` gets
`PointPermute.tweak k g (PointPermute.rowIndex ρ) a`. -/
@[expose] def slotTweak {n m s : ℕ} (τ : Circuit.Topology n m s) (free : Fin s → Bool) (k : ℕ) :
    GarbledSlot τ free → BitString k
  | ⟨⟨⟨g, _⟩, colours⟩, a⟩ =>
    BitString.ofList k (PointPermute.tweak k g (PointPermute.rowIndex colours) a)

/-- The typed base labels of all wires read from the coins. -/
@[expose] def baseLabels {n s : ℕ} (k : ℕ) (coins : List Bool) (w : Wire n s) :
    BitString (k + 1) × Bool :=
  labelOfWord k (inputWord k coins w.toNat)

/-- The block of gate `g` of a garbled table over `(τ, free)` at parameter `k`: its argument wires,
from `1`, as `w`-bit numbers, its free bit, and for a non-free gate its rows in `garbledRowOf`
order. -/
@[expose] def encodeGate {n m s : ℕ} (k w : ℕ) (τ : Circuit.Topology n m s)
    (free : Fin s → Bool) (table : GarbledRow τ free → BitString (k + 1) × Bool)
    (g : Fin s) : List Bool :=
  (List.ofFn fun a => BitString.lowBits w ((τ.wires g a).toNat + 1)).flatten ++
    [free g] ++
    if hg : free g = false then
      (List.ofFn fun i : Fin (2 ^ τ.arity g) =>
        labelBits (table (garbledRowOf τ g hg i))).flatten
    else []

/-- The garbled function of a table over `(τ, free)` at parameter `k`: the header `(k, n, m, s)`,
then the blocks of the gates. -/
@[expose] def encodeFn {n m s : ℕ} (k : ℕ) (τ : Circuit.Topology n m s)
    (free : Fin s → Bool) (table : GarbledRow τ free → BitString (k + 1) × Bool) : List Bool :=
  PointPermute.encFn ((k, n, m, s), (List.ofFn fun g =>
    encodeGate k (PointPermute.wireWidth n s) τ free table g).flatten)

/-- The words `(F, e, d)` of a typed garbling of `toCircuit f` at parameter `k`. -/
@[expose] noncomputable def encodeGarbled (k : ℕ) (f : ValidCircuit)
    (G : Garbled (toCircuit f).topology (freeCircuit f) (BitString (k + 1))) : Scheme.Garbled where
  fn := encodeFn k (toCircuit f).topology (freeCircuit f) G.table
  encInfo := (List.ofFn fun j : Fin (2 * f.val.n) =>
    labelBits (G.encoding ⟨j / 2, by omega⟩ (j.val.testBit 0))).flatten
  decInfo := List.ofFn G.decoding

/-- `CCR.atLevel hash k ((x, false), t)` as a word is `keyHashWord`. -/
private theorem labelBits_atLevel_keyOnly (k : ℕ) (x : BitString (k + 1)) (t : BitString k) :
    labelBits (CCR.atLevel hash k (x, false) t) =
      keyHashWord hash k (List.ofFn x) (List.ofFn t) := by
  rw [labelBits_atLevel, keyHashWord]
  congr 1
  rw [BitString.listRow_zero, BitString.ofList_ofFn, labelBits_apply]

/-- On a label word `a`, `keyHashWord` agrees with `CCR.atLevel` on the label's key. -/
theorem labelBits_atLevel_key {k : ℕ} (x : BitString (k + 1) × Bool) (t : BitString k) :
    labelBits (CCR.atLevel hash k (x.1, false) t) =
      keyHashWord hash k (labelBits x) (List.ofFn t) := by
  rw [labelBits_atLevel_keyOnly, keyHashWord, keyHashWord]
  congr 2
  rw [BitString.listRow_zero, BitString.listRow_zero, BitString.ofFn_ofList_eq_take,
    BitString.ofFn_ofList_eq_take, List.take_append_of_le_length (by simp),
    List.take_append_of_le_length (by simp [length_labelBits]), take_labelBits,
    List.take_of_length_le (by simp)]

private theorem ofFn_slotTweak_mk {k : ℕ} (f : ValidCircuit) (g : Fin (toCircuit f).size)
    (hg : freeCircuit f g = false) (colours : Fin ((toCircuit f).topology.arity g) → Bool)
    (a : Fin ((toCircuit f).topology.arity g)) :
    List.ofFn (slotTweak (toCircuit f).topology (freeCircuit f) k ⟨⟨⟨g, hg⟩, colours⟩, a⟩) =
      PointPermute.tweak k g (PointPermute.rowIndex colours) a :=
  BitString.ofFn_ofList (by simp [PointPermute.tweak])

/-- The tweak of `garbledRowOf` for `i < 4` is `PointPermute.tweak k g i a`. -/
theorem ofFn_slotTweak_garbledRowOf (f : ValidCircuit) (k : ℕ) (g : Fin (toCircuit f).size)
    (hg : freeCircuit f g = false) {i : ℕ} (hi : i < 4) (a : Fin ((toCircuit f).topology.arity g)) :
    List.ofFn (slotTweak (toCircuit f).topology (freeCircuit f) k
        ⟨garbledRowOf _ g hg i, a⟩) = PointPermute.tweak k g i a := by
  have harity := arity_topology_toCircuit f g
  dsimp only [slotTweak, garbledRowOf]
  rw [PointPermute.rowIndex_testBit_of_eq_two harity hi,
    BitString.ofFn_ofList (by simp [PointPermute.tweak])]

/-- A base label read from the coins, as a word, is `inputWord`. -/
private theorem labelBits_baseLabels {n s : ℕ} (k : ℕ) (coins : List Bool) (w : Wire n s) :
    labelBits (baseLabels k coins w) = inputWord k coins w.toNat :=
  labelBits_labelOfWord (length_inputWord _ _ _)

/-- On a valid circuit `f` and any flag list `free` agreeing with `isXorGate f.val` on
`Fin f.val.q`, the first `n + s` words of `simPropWords` are the typed propagated `simBaseLabels`.
-/
theorem simPropWords_eq_propagate (k : ℕ) (f : ValidCircuit) (free coins : List Bool)
    (hfree : ∀ g : Fin f.val.q, free.getD g false = isXorGate f.val g) (s : ℕ) :
    simPropWords k f.val.topo free coins s =
      (List.ofFn fun v : Fin (f.val.n + (toCircuit f).size) =>
        labelBits (propagate (toCircuit f).topology (freeCircuit f)
          (simBaseLabels k coins) (Wire.ofNat v v.isLt))).take (f.val.n + s) := by
  have hτ := (toCircuit f).isOrdered_topology
  simp only [simPropWords, ConventionalCircuit.topo]
  refine topoFold_eq_take_labels (size_toCircuit f)
    (fun g => by
      have := f.property.one_le_A g
      have := f.property.A_lt_B g
      have := f.property.B_lt_gate g
      simp only [ConventionalCircuit.topo] at *
      omega)
    (fun g => by
      have := f.property.one_le_A g
      have := f.property.A_lt_B g
      have := f.property.B_lt_gate g
      simp only [ConventionalCircuit.topo] at *
      omega)
    _ _ _
    (fun i => by
      rw [propagate_input hτ, simBaseLabels, Wire.toNat_input,
        labelBits_labelOfWord (BitString.length_listRow _ _ _)])
    (fun g hA hB => by
      have hfg : free.getD (g.cast (size_toCircuit f)).val false = freeCircuit f g := hfree _
      simp only [hfg]
      by_cases hfr : freeCircuit f g = true
      · rw [ite_eq_left hfr, propagate_gate_of_free hτ (simBaseLabels k coins) hfr,
          ← Fin.sum_congr' _ (arity_topology_toCircuit f g).symm, Fin.sum_univ_two, labelBits_add,
          wires_toCircuit_zero f g hA, wires_toCircuit_one f g hB]
      · have hfr' : freeCircuit f g = false := Bool.eq_false_iff.mpr hfr
        rw [ite_eq_right hfr, propagate_gate_of_not_free hτ (simBaseLabels k coins) hfr',
          simBaseLabels, Wire.toNat_gate, labelBits_labelOfWord (BitString.length_listRow _ _ _)]
        rfl)
    s

private theorem zeroWords_q (k : ℕ) (f : ValidCircuit) (coins : List Bool) :
    (gadget hash).zeroWords k f.val coins f.val.q =
      List.ofFn fun v : Fin (f.val.n + (toCircuit f).size) =>
        labelBits (propagate (toCircuit f).topology (freeCircuit f)
          (baseLabels k coins) (Wire.ofNat v v.isLt)) := by
  have heq : (gadget hash).zeroWords k f.val coins f.val.q =
      simPropWords k f.val.topo (List.ofFn (isXorGate f.val)) (coins.drop (k + 1)) f.val.q := by
    simp only [WordGadget.zeroWords, simPropWords, gadget, truthTable, isXorTable_eq, ↓reduceIte,
      inputWord, ConventionalCircuit.topo]
    congr 2
    funext g a b
    simp [List.getD_eq_getElem?_getD, isXorGate]
  rw [heq, simPropWords_eq_propagate k f _ _
      (fun g => by simp [List.getD_eq_getElem?_getD]) f.val.q,
    List.take_of_length_le (by simp [size_toCircuit])]
  rfl

/-- Library infrastructure (no cited result): looking up gate `g`'s wire in the `ofFn` label list
of `toCircuit f` returns `labelBits (W (.gate g))`. -/
theorem getD_ofFn_wire_gate {k : ℕ} (f : ValidCircuit)
    (W : Wire f.val.n (toCircuit f).size → BitString (k + 1) × Bool)
    (g : Fin (toCircuit f).size) :
    (List.ofFn fun v : Fin (f.val.n + (toCircuit f).size) =>
      labelBits (W (Wire.ofNat v v.isLt))).getD (f.val.n + g.val) [] =
      labelBits (W (.gate g)) := by
  rw [getD_ofFn_labels W (i := f.val.n + g.val) (by omega),
    show (Wire.ofNat (f.val.n + g.val) _ : Wire f.val.n (toCircuit f).size) = .gate g from
      Wire.toNat_injective (by simp)]

/-- Library infrastructure (no cited result): looking up gate `g`'s first argument wire `A g - 1`
in the `ofFn` label list of `toCircuit f`. -/
theorem getD_ofFn_wire_A {k : ℕ} (f : ValidCircuit)
    (W : Wire f.val.n (toCircuit f).size → BitString (k + 1) × Bool)
    (g : Fin (toCircuit f).size) :
    (List.ofFn fun v : Fin (f.val.n + (toCircuit f).size) =>
      labelBits (W (Wire.ofNat v v.isLt))).getD
      (f.val.A (g.cast (size_toCircuit f)) - 1) [] =
      labelBits (W ((toCircuit f).topology.wires g
        (Fin.cast (arity_topology_toCircuit f g).symm 0))) := by
  have hsize := size_toCircuit f
  have hAB := f.property.A_lt_B (g.cast (size_toCircuit f))
  have hBg := f.property.B_lt_gate (g.cast (size_toCircuit f))
  simp only [ConventionalCircuit.topo, Fin.val_cast] at hAB hBg
  rw [getD_ofFn_labels W (by omega), ← wires_toCircuit_zero f g (by omega)]

/-- Library infrastructure (no cited result): looking up gate `g`'s second argument wire `B g - 1`
in the `ofFn` label list of `toCircuit f`. -/
theorem getD_ofFn_wire_B {k : ℕ} (f : ValidCircuit)
    (W : Wire f.val.n (toCircuit f).size → BitString (k + 1) × Bool)
    (g : Fin (toCircuit f).size) :
    (List.ofFn fun v : Fin (f.val.n + (toCircuit f).size) =>
      labelBits (W (Wire.ofNat v v.isLt))).getD
      (f.val.B (g.cast (size_toCircuit f)) - 1) [] =
      labelBits (W ((toCircuit f).topology.wires g
        (Fin.cast (arity_topology_toCircuit f g).symm 1))) := by
  have hsize := size_toCircuit f
  have hBg := f.property.B_lt_gate (g.cast (size_toCircuit f))
  simp only [ConventionalCircuit.topo, Fin.val_cast] at hBg
  rw [getD_ofFn_labels W (by omega), ← wires_toCircuit_one f g (by omega)]

/-- Library infrastructure (no cited result): looking up output wire `o` in the `ofFn` label list
of `toCircuit f` returns `labelBits (W ((toCircuit f).outputs o))`. -/
theorem getD_ofFn_wire_output {k : ℕ} (f : ValidCircuit)
    (W : Wire f.val.n (toCircuit f).size → BitString (k + 1) × Bool) (o : Fin f.val.m) :
    (List.ofFn fun v : Fin (f.val.n + (toCircuit f).size) =>
      labelBits (W (Wire.ofNat v v.isLt))).getD (f.val.n + f.val.q - f.val.m + o) [] =
      labelBits (W ((toCircuit f).outputs o)) := by
  have hm := f.property.m_le_q
  have hsize := size_toCircuit f
  simp only [ConventionalCircuit.topo] at hm
  rw [getD_ofFn_labels W (by omega),
    show (Wire.ofNat (f.val.n + f.val.q - f.val.m + o) _ : Wire f.val.n (toCircuit f).size) =
      (toCircuit f).outputs o from
      Wire.toNat_injective (by rw [Wire.toNat_ofNat, toNat_outputs_toCircuit])]

/-- Gate `g` of a typed garbled table over `toCircuit f`, as a word. -/
theorem encodeGate_toCircuit (k : ℕ) (f : ValidCircuit)
    (table : GarbledRow (toCircuit f).topology (freeCircuit f) → BitString (k + 1) × Bool)
    (g : Fin (toCircuit f).size) :
    encodeGate k (PointPermute.wireWidth f.val.n (toCircuit f).size) (toCircuit f).topology
        (freeCircuit f) table g =
      BitString.lowBits (PointPermute.wireWidth f.val.n f.val.q)
          (f.val.A (g.cast (size_toCircuit f))) ++
        BitString.lowBits (PointPermute.wireWidth f.val.n f.val.q)
          (f.val.B (g.cast (size_toCircuit f))) ++
        [isXorGate f.val (g.cast (size_toCircuit f))] ++
        if hg : freeCircuit f g = false then
          (List.ofFn fun i : Fin 4 => labelBits (table (garbledRowOf _ g hg i))).flatten
        else [] := by
  have hw : PointPermute.wireWidth f.val.n (toCircuit f).size =
      PointPermute.wireWidth f.val.n f.val.q := by rw [size_toCircuit]
  rw [encodeGate, hw, PointPermute.flatten_lowBits_wires_toCircuit]
  congr 1
  split_ifs with hg
  · have harity : 2 ^ (toCircuit f).topology.arity g = 4 := by
      rw [arity_topology_toCircuit]
      rfl
    exact congrArg List.flatten (List.ofFn_congr harity _)
  · rfl

private theorem rowWord_garbleTable (k : ℕ) (f : ValidCircuit) (coins : List Bool)
    (g : Fin (toCircuit f).size) (hg : freeCircuit f g = false) {i : ℕ} (hi : i < 4) :
    let gc := g.cast (size_toCircuit f)
    let labels := (gadget hash).zeroWords k f.val coins f.val.q
    labelBits (garbleTable (toCircuit f) fullInterpretation
        (fun key t => CCR.atLevel hash k (key, false) t)
        (slotTweak (toCircuit f).topology (freeCircuit f) k)
        (offsetKey k coins)
        (propagate (toCircuit f).topology (freeCircuit f) (baseLabels k coins))
        (garbledRowOf _ g hg i)) =
      rowWord hash ⟨k, gc, offsetWord k coins, labels.getD (f.val.A gc - 1) [],
        labels.getD (f.val.B gc - 1) [], labels.getD (f.val.n + gc) [],
        truthTable (f.val.G gc), i⟩ := by
  dsimp only
  have harity := arity_topology_toCircuit f g
  set W := propagate (toCircuit f).topology (freeCircuit f) (baseLabels k coins)
  have hb (s : Fin 2) :
      i.testBit ((toCircuit f).topology.arity g - 1 - (Fin.cast harity.symm s : Fin _).val) +
        (W ((toCircuit f).topology.wires g (Fin.cast harity.symm s))).2 =
      (i.testBit (1 - s.val) ^^ colourWord k
        (labelBits (W ((toCircuit f).topology.wires g (Fin.cast harity.symm s))))) := by
    simp [colourWord_labelBits, Bool.add_eq_xor, harity]
  have ht (s : Fin 2) :
      List.ofFn (slotTweak (toCircuit f).topology (freeCircuit f) k
        ⟨⟨⟨g, hg⟩, fun a => i.testBit ((toCircuit f).topology.arity g - 1 - a.val)⟩,
          Fin.cast harity.symm s⟩) = PointPermute.tweak k g i s := by
    simpa [garbledRowOf] using ofFn_slotTweak_garbledRowOf f k g hg hi (Fin.cast harity.symm s)
  rw [zeroWords_q]
  simp only [rowWord, getD_truthTable, Fin.val_cast, getD_ofFn_wire_gate, getD_ofFn_wire_A,
    getD_ofFn_wire_B, garbleTable, GarbledRow.gate, labelBits_add, label, garbledRowOf]
  erw [fullInterpretation_lines_toCircuit f g, (Fin.sum_congr' _ harity.symm).symm]
  rw [Fin.sum_univ_two, labelBits_add,
    show (offsetKey k coins, true) = CCR.offset (offsetKey k coins) from rfl]
  erw [hb 0, hb 1]
  simp only [Fin.val_zero, Fin.val_one, Nat.sub_zero, Nat.sub_self,
    labelBits_atLevel_key, labelBits_add, labelBits_bitOffset, labelBits_offset, ht 0, ht 1]
  rfl

private theorem encodeGate_garbleTable (k : ℕ) (f : ValidCircuit) (coins : List Bool)
    (g : Fin (toCircuit f).size) :
    encodeGate k (PointPermute.wireWidth f.val.n (toCircuit f).size) (toCircuit f).topology
        (freeCircuit f)
        (garbleTable (toCircuit f) fullInterpretation
          (fun key t => CCR.atLevel hash k (key, false) t)
          (slotTweak (toCircuit f).topology (freeCircuit f) k)
          (offsetKey k coins)
          (propagate (toCircuit f).topology (freeCircuit f) (baseLabels k coins))) g =
      (gadget hash).gateWord k (PointPermute.wireWidth f.val.n f.val.q) f.val
        (offsetWord k coins) ((gadget hash).zeroWords k f.val coins f.val.q)
        (g.cast (size_toCircuit f)) := by
  rw [encodeGate_toCircuit, WordGadget.gateWord]
  have hfeq : isXorTable (truthTable (f.val.G (g.cast (size_toCircuit f)))) = freeCircuit f g :=
    isXorTable_eq _
  have hfeq' : isXorGate f.val (g.cast (size_toCircuit f)) = freeCircuit f g := rfl
  by_cases hg : freeCircuit f g = true
  · simp [gadget, hfeq, hfeq', hg]
  · have hg' : freeCircuit f g = false := Bool.eq_false_iff.mpr hg
    simp only [hfeq', hg', ↓reduceDIte, gadget, hfeq, Bool.false_eq_true, ↓reduceIte]
    refine congrArg (_ ++ ·) (congrArg List.flatten (congrArg List.ofFn (funext fun i => ?_)))
    exact rowWord_garbleTable hash k f coins g hg' i.isLt

/-- **The garbler computes the typed garbling.** At parameter `k`, `Gb` on any coins writes the
words of the typed Free-XOR garbling `garbleWith` of `ConventionalCircuit.toCircuit f`, with the
hash `fun key t => CCR.atLevel hash k (key, false) t`, the tweaks `slotTweak` and the offset key
and base labels read from the coins. -/
theorem gb_eq_encodeGarbled (k : ℕ) (f : ValidCircuit) (coins : List Bool) :
    (scheme hash).gb k f coins = encodeGarbled k f
      (garbleWith (toCircuit f) fullInterpretation
        (fun key t => CCR.atLevel hash k (key, false) t)
        (slotTweak (toCircuit f).topology (freeCircuit f) k)
        (offsetKey k coins) (baseLabels k coins)) := by
  have hτ := (toCircuit f).isOrdered_topology
  simp only [scheme, WordGadget.scheme, encodeGarbled, garbleWith, Scheme.Garbled.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · simp only [WordGadget.fnWord, encodeFn, encodeGate_garbleTable]
    congr 2
    · rw [size_toCircuit]
    · rw [List.ofFn_congr (size_toCircuit f)]
      rfl
  · simp only [encInfoWord, label, labelBits_add, propagate_input hτ]
    refine congrArg List.flatten (congrArg List.ofFn (funext fun j => ?_))
    rw [labelBits_baseLabels, Wire.toNat_input,
      show (offsetKey k coins, true) = CCR.offset (offsetKey k coins) from rfl,
      labelBits_bitOffset, labelBits_offset]
  · simp only [WordGadget.decInfoWord, zeroWords_q]
    refine congrArg List.ofFn (funext fun o => ?_)
    rw [getD_ofFn_wire_output, colourWord_labelBits]

/-! ### Evaluation and correctness -/

/-- **`Ev` follows a fixed point of an evaluation round.** If the labelling `A` of the wires of
`toCircuit f` is left unchanged by one round of the typed evaluation of `table` on the input labels
`X`, then `Ev` on the garbled function of `table` and the words of `X` returns the labels `A` of the
output wires. -/
theorem evalWord_encodeFn (k : ℕ) (f : ValidCircuit)
    (table : GarbledRow (toCircuit f).topology (freeCircuit f) → BitString (k + 1) × Bool)
    (X : Fin f.val.n → BitString (k + 1) × Bool)
    (A : Wire f.val.n (toCircuit f).size → BitString (k + 1) × Bool)
    (hA : ∀ w, evalStep (toCircuit f).topology (freeCircuit f)
      (fun key t => CCR.atLevel hash k (key, false) t)
      (slotTweak (toCircuit f).topology (freeCircuit f) k) table X A w = A w) :
    evalWord hash (encodeFn k (toCircuit f).topology (freeCircuit f) table)
        (List.ofFn fun i => labelBits (X i)).flatten =
      (List.ofFn fun o => labelBits (A ((toCircuit f).outputs o))).flatten := by
  let τ := (toCircuit f).topology
  refine (gadget hash).evalWord_encFn _
    (fun g => τ.wires g (Fin.cast (arity_topology_toCircuit f g).symm 0))
    (fun g => τ.wires g (Fin.cast (arity_topology_toCircuit f g).symm 1))
    X A
    (fun i => by simpa only [evalStep] using (hA (.input i)).symm)
    (fun o => by rw [toNat_outputs_toCircuit, size_toCircuit])
    (fun g => by simpa [Wire.toNat_gate] using (toCircuit f).isOrdered_topology g _)
    (fun g => by simpa [Wire.toNat_gate] using (toCircuit f).isOrdered_topology g _)
    fun g => ?_
  have harity : τ.arity g = 2 := arity_topology_toCircuit f g
  have hhdr (w : ℕ) :
      (List.ofFn fun a => BitString.lowBits w ((τ.wires g a).toNat + 1)).flatten =
        BitString.lowBits w ((τ.wires g (Fin.cast harity.symm 0)).toNat + 1) ++
          BitString.lowBits w ((τ.wires g (Fin.cast harity.symm 1)).toNat + 1) := by
    rw [List.ofFn_congr harity]
    simp [List.ofFn_succ]
  by_cases hfr : freeCircuit f g = true
  · left
    refine ⟨by simp [encodeGate, hhdr, gadget, hfr, τ], ?_⟩
    rw [← hA (.gate g)]
    simp only [evalStep, hfr, Bool.true_eq_false, ↓reduceDIte]
    rw [← Fin.sum_congr' _ harity.symm, Fin.sum_univ_two]
  · right
    have hfr' : freeCircuit f g = false := Bool.eq_false_iff.mpr hfr
    have hpow : 2 ^ τ.arity g = 4 := by simp [harity]
    refine ⟨fun i : Fin 4 => labelBits (table (garbledRowOf τ g hfr' i)),
      fun _ => length_labelBits _, ?_, ?_⟩
    · simp only [encodeGate, hhdr, gadget, hfr', ↓reduceDIte, Bool.not_true, τ]
      exact congrArg (_ ++ ·) (congrArg List.flatten (List.ofFn_congr hpow _))
    · have hc₀ : (Fin.cast harity.symm 0 : Fin (τ.arity g)) = ⟨0, by omega⟩ := Fin.ext rfl
      have hc₁ : (Fin.cast harity.symm 1 : Fin (τ.arity g)) = ⟨1, by omega⟩ := Fin.ext rfl
      set idx := PointPermute.rowIndex fun a => (A (τ.wires g a)).2
      have hidx_eq : (if (A (τ.wires g (Fin.cast harity.symm 0))).2 then 2 else 0) +
          (if (A (τ.wires g (Fin.cast harity.symm 1))).2 then 1 else 0) = idx := by
        dsimp only [idx]
        rw [PointPermute.rowIndex_of_eq_two harity, hc₀, hc₁]
      have hidx_lt : idx < 4 := PointPermute.rowIndex_lt_four harity _
      have hrow_eq : garbledRowOf τ g hfr' idx = ⟨⟨g, hfr'⟩, fun a => (A (τ.wires g a)).2⟩ := by
        simp only [garbledRowOf, idx, PointPermute.testBit_rowIndex_of_eq_two harity]
      have hsub (x y : BitString (k + 1) × Bool) : x - y = x + y :=
        Prod.ext (funext fun i => BooleanRing.sub_eq_add (x.1 i) (y.1 i))
          (BooleanRing.sub_eq_add x.2 y.2)
      rw [← hA (.gate g)]
      simp only [gadget, evalNonXor, colourWord_labelBits, hidx_eq, List.getD_eq_getElem?_getD,
        List.getElem?_ofFn, hidx_lt, ↓reduceDIte, Option.getD_some, hrow_eq, evalStep, hfr']
      rw [hsub, labelBits_add, ← Fin.sum_congr' _ harity.symm, Fin.sum_univ_two, labelBits_add,
        labelBits_atLevel_key, labelBits_atLevel_key, ofFn_slotTweak_mk, ofFn_slotTweak_mk,
        hc₀, hc₁]

/-- **Correctness**: decoding the evaluation of an encoded input gives the circuit's output, for
every hash family. -/
theorem scheme_correct : (scheme hash).Correct := by
  intro k _ f x hx g hg
  obtain ⟨coins, -, rfl⟩ := (scheme hash).mem_support_eval_garble_iff.mp hg
  replace hx : x.length = f.val.n := hx
  have hK : ∀ y : BitString (k + 1), y + y = 0 := BitString.add_self
  have hτ := (toCircuit f).isOrdered_topology
  let H := fun key t => CCR.atLevel hash k (key, false) t
  let tw := slotTweak (toCircuit f).topology (freeCircuit f) k
  let x' := BitString.ofList f.val.n x
  have hfix := evalStep_activeLabel (toCircuit f) fullInterpretation H tw x'
    (hfree_toCircuit f) hK (offsetKey k coins) (baseLabels k coins)
  have hev := (isLocal_evalStep hτ (freeCircuit f) _ _ _ _).iterate_eq_of_isFixed 0 (funext hfix)
  have hrun := Garbled.run_garbleWith (toCircuit f) fullInterpretation H tw x'
    (hfree_toCircuit f) hK (offsetKey k coins) (baseLabels k coins)
  rw [gb_eq_encodeGarbled]
  simp only [scheme, WordGadget.scheme, encodeGarbled, garbleWith]
  rw [PointPermute.projectiveEncode_labelBits (n := f.val.n)
      (fun i b => label (offsetKey k coins)
        (propagate (toCircuit f).topology (freeCircuit f) (baseLabels k coins) (.input i)) b) hx]
  change PointPermute.decodeWord _ (evalWord hash _ _) = _
  erw [evalWord_encodeFn hash k f _ _ _ hfix]
  rw [PointPermute.decodeWord_ofFn]
  have h := congrArg List.ofFn hrun
  rw [eval_toCircuit, BitString.ofFn_ofList hx] at h
  rw [← h]
  congr 2 with o
  have hev' := congrFun hev ((toCircuit f).outputs o)
  unfold Garbled.run evaluate
  simp only [garbleWith, Garbling.decode]
  exact congrArg (fun y : BitString (k + 1) × Bool => y.2 + _) hev'.symm

end Cslib.Crypto.Garbling.FreeXOR
