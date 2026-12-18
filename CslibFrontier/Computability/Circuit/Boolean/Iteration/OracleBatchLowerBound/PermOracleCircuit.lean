/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Iteration.OracleBatchLowerBound.Tradeoff
public import CslibFrontier.Computability.Circuit.Replication
public import Cslib.Computability.Circuit.Boolean.Basic
import CslibFrontier.Foundations.Data.BitString.List.PrefixFree
import CslibFrontier.Tactic.RealLog
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Black-box permutation-oracle circuits and zero-log-loss lower bound

This module defines topologically ordered De Morgan Boolean circuits augmented with black-box
`n`-to-`n` permutation oracle gates (`OracleStep`, `OracleProgram`, `PermOracleCircuit`), proves
the wire-count lower bound `k * n ≤ c.gateCount + c.oracleCount * n` via `bitFlipPerm`, and
derives the zero-log-loss lower bound `G ≥ (ε / 100) * min (2 ^ n) (√(k * s * 2 ^ n))` for
non-uniform circuits inverting `k` blocks of a permutation of `BitString n`.

## Main definitions

* `Cslib.Circuits.Boolean.Iteration.OracleStep`: a single De Morgan gate (`width = 1`) or
  black-box `n`-to-`n` permutation oracle call (`width = n`).
* `Cslib.Circuits.Boolean.Iteration.OracleProgram`: a topologically ordered sequence of
  `OracleStep`s with `gateCount`, `oracleCount`, and `eval`.
* `Cslib.Circuits.Boolean.Iteration.PermOracleCircuit`: a De Morgan + permutation-oracle circuit
  mapping `BitString (k * n)` to `BitString (k * n)`, with `gateCount`, `oracleCount`, weighted
  `cost`, and `eval`.

## Main results

* `Cslib.Circuits.Boolean.Iteration.OracleProgram.totalWires_eq`: exact wire-count accounting
  `w = w₀ + p.gateCount + p.oracleCount * n`.
* `Cslib.Circuits.Boolean.Iteration.permOracleCircuit_wires_ge_mul_of_bitFlip` and
  `Cslib.Circuits.Boolean.Iteration.permOracleCircuit_wires_ge_mul`: any batched inverter has at
  least `k * n` non-input wires (`k * n ≤ c.gateCount + c.oracleCount * n`).
* `Cslib.Circuits.Boolean.Iteration.permOracleCircuit_batch_inversion_lower_bound`: exact
  zero-log-loss weighted-cost lower bound
  `(ε / 100) * min (2 ^ n) (√(k * s * 2 ^ n)) ≤ G` for oracle gate cost `s ≥ n`.

## Implementation notes

To avoid any logarithmic loss when reducing circuits to `(S, Q)` oracle algorithms, each witness
circuit `c` of weighted cost `c.cost s ≤ G ≤ 2 ^ (2 * n)` has at most `2 ^ (3 * n)` wires, so
every wire pointer fits in `3 * n` bits (`encodeWires`) and the entire circuit encodes
prefix-freely into `S = 18 * G * n` bits (`encodeCircuitBits`), while making at most `Q = ⌊G / s⌋`
oracle calls (`PermOracleCircuit.toQueryTree`). The factor of `n` in `S = O(G * n)` cancels
against the factor of `n` on the left-hand side of `oracle_batch_inversion_tradeoff`.
-/

public section

namespace Cslib.Circuits.Boolean.Iteration

/-! ### Permutation-oracle circuit model -/

/-- One topologically ordered step in an `n`-bit permutation-oracle circuit with `w` previously
defined wires: either a De Morgan gate (`Boolean.Op`, adding 1 wire) or a black-box `n`-to-`n`
permutation oracle gate (adding `n` wires simultaneously). -/
inductive OracleStep (n w : ℕ) where
  /-- A De Morgan Boolean gate (`const`, `not`, `and`, `or`) of arity 0, 1, or 2. -/
  | gate (op : Boolean.Op) (args : Fin (Boolean.signature.Arity op) → Fin w)
  /-- A black-box `n`-to-`n` permutation oracle call. -/
  | oracle (args : Fin n → Fin w)

section OracleStepOps

variable {n w : ℕ}

/-- Number of new wires introduced by one step (`1` for a De Morgan gate, `n` for an oracle
call). -/
@[expose] def OracleStep.width : OracleStep n w → ℕ
  | .gate _ _ => 1
  | .oracle _ => n

/-- Evaluate one step against an oracle `π : BitString n → BitString n`, appending its output
wire(s) to the existing `w` wire values. -/
@[expose] def OracleStep.eval (π : BitString n → BitString n)
    (vals : Fin w → Bool) : (step : OracleStep n w) → Fin (w + step.width) → Bool
  | .gate op args =>
      Fin.append vals (fun _ : Fin 1 => Boolean.interpretation op (vals ∘ args))
  | .oracle args =>
      Fin.append vals (π (vals ∘ args))

end OracleStepOps

/-- A topologically ordered sequence of De Morgan gates and black-box `n`-bit oracle calls,
starting from `w₀` available wires and ending with `w` total wires. -/
inductive OracleProgram (n : ℕ) : ℕ → ℕ → Type where
  | nil {w : ℕ} : OracleProgram n w w
  | cons {w₀ w : ℕ} (step : OracleStep n w₀)
      (rest : OracleProgram n (w₀ + step.width) w) : OracleProgram n w₀ w

section OracleProgramOps

variable {n : ℕ}

/-- Number of De Morgan Boolean gates in an oracle program. -/
@[expose] def OracleProgram.gateCount : {w₀ w : ℕ} → OracleProgram n w₀ w → ℕ
  | _, _, .nil => 0
  | _, _, .cons (.gate _ _) rest => rest.gateCount + 1
  | _, _, .cons (.oracle _) rest => rest.gateCount

/-- Number of black-box `n`-bit permutation oracle calls in an oracle program. -/
@[expose] def OracleProgram.oracleCount : {w₀ w : ℕ} → OracleProgram n w₀ w → ℕ
  | _, _, .nil => 0
  | _, _, .cons (.gate _ _) rest => rest.oracleCount
  | _, _, .cons (.oracle _) rest => rest.oracleCount + 1

/-- Evaluate an oracle program from initial wire values `vals : Fin w₀ → Bool`. -/
@[expose] def OracleProgram.eval (π : BitString n → BitString n) :
    {w₀ w : ℕ} → OracleProgram n w₀ w → (Fin w₀ → Bool) → (Fin w → Bool)
  | _, _, .nil, vals => vals
  | _, _, .cons step rest, vals => rest.eval π (step.eval π vals)

/-- Exact total wire count of an oracle program: initial wires plus 1 per De Morgan gate plus `n`
per oracle call. -/
theorem OracleProgram.totalWires_eq {w₀ w : ℕ} (p : OracleProgram n w₀ w) :
    w = w₀ + p.gateCount + p.oracleCount * n := by
  induction p with
  | nil => simp [OracleProgram.gateCount, OracleProgram.oracleCount]
  | cons step rest ih =>
      cases step with
      | gate op args =>
          simp only [OracleStep.width, OracleProgram.gateCount, OracleProgram.oracleCount] at ih ⊢
          omega
      | oracle args =>
          simp only [OracleStep.width, OracleProgram.gateCount, OracleProgram.oracleCount] at ih ⊢
          rw [Nat.add_mul, Nat.one_mul]
          omega

/-- An oracle program never reduces the number of wires. -/
theorem OracleProgram.le_totalWires {w₀ w : ℕ} (p : OracleProgram n w₀ w) : w₀ ≤ w := by
  have := p.totalWires_eq
  omega

/-- Initial wires retain their values after evaluating an oracle program. -/
theorem OracleProgram.eval_castLE {w₀ w : ℕ} (p : OracleProgram n w₀ w)
    (π : BitString n → BitString n) (vals : Fin w₀ → Bool) (i : Fin w₀) :
    p.eval π vals (Fin.castLE p.le_totalWires i) = vals i := by
  induction p with
  | nil => rfl
  | cons step rest ih =>
      simp only [OracleProgram.eval]
      have hidx : Fin.castLE (OracleProgram.cons step rest).le_totalWires i =
          Fin.castLE rest.le_totalWires (Fin.castAdd step.width i) := Fin.ext rfl
      rw [hidx, ih]
      cases step with
      | gate op args => exact Fin.append_left vals _ i
      | oracle args => exact Fin.append_left vals _ i

end OracleProgramOps

/-- A non-uniform De Morgan circuit augmented with black-box `n`-to-`n` permutation oracle gates,
mapping `k` blocks of `n` input bits to `k` blocks of `n` output bits. -/
structure PermOracleCircuit (n k : ℕ) where
  /-- Total number of wires (`k * n` inputs plus all gate and oracle outputs). -/
  totalWires : ℕ
  /-- Topologically ordered sequence of De Morgan gates and `n`-bit oracle calls. -/
  program : OracleProgram n (k * n) totalWires
  /-- Wire index for each of the `k * n` output bits. -/
  outputs : Fin (k * n) → Fin totalWires

section PermOracleCircuitOps

variable {n k : ℕ}

/-- Number of De Morgan Boolean gates (`const`, `not`, `and`, `or`) in `c`. -/
@[expose] def PermOracleCircuit.gateCount (c : PermOracleCircuit n k) : ℕ :=
  c.program.gateCount

/-- Number of black-box `n`-bit permutation oracle calls in `c`. -/
@[expose] def PermOracleCircuit.oracleCount (c : PermOracleCircuit n k) : ℕ :=
  c.program.oracleCount

/-- Weighted cost of `c`: `1` per De Morgan gate plus `s` per `n`-bit oracle call. -/
@[expose] def PermOracleCircuit.cost (c : PermOracleCircuit n k) (s : ℕ) : ℕ :=
  c.gateCount + c.oracleCount * s

/-- Evaluate `c` with permutation oracle `π : BitString n → BitString n` on input
`x : BitString (k * n)`. -/
@[expose] def PermOracleCircuit.eval (c : PermOracleCircuit n k)
    (π : BitString n → BitString n) (x : BitString (k * n)) : BitString (k * n) :=
  fun i => c.program.eval π x (c.outputs i)

/-- Any `PermOracleCircuit n k` computing batched inversion on the single permutation
`π(x) = x ⊕ 1^n` must have at least `k * n` non-input wires:
`k * n ≤ c.gateCount + c.oracleCount * n`. Hence `k * n ≤ c.cost s` whenever `n ≤ s`. -/
theorem permOracleCircuit_wires_ge_mul_of_bitFlip (c : PermOracleCircuit n k)
    (hc : ∀ x : BitString (k * n),
      c.eval (bitFlipPerm n) x =
        blockMap (bitFlipPerm n : BitString n → BitString n)^[(2 ^ n).factorial - 1] k x) :
    k * n ≤ c.gateCount + c.oracleCount * n := by
  have heval_not : ∀ (x : BitString (k * n)) (i : Fin (k * n)),
      c.eval (bitFlipPerm n) x i = !x i := by
    intro x i
    rw [hc x, perm_bitString_iterate_factorial_sub_one]
    change (!(x (finProdFinEquiv ((finProdFinEquiv.symm i).1, (finProdFinEquiv.symm i).2)))) = !x i
    rw [Prod.mk.eta, Equiv.apply_symm_apply]
  -- No output wire can be an input wire, since `c` negates every coordinate on `0^{k * n}`.
  have hout_ge : ∀ i : Fin (k * n), k * n ≤ (c.outputs i).val := by
    intro i
    by_contra hlt
    have hlt' : (c.outputs i).val < k * n := Nat.lt_of_not_ge hlt
    let j : Fin (k * n) := ⟨(c.outputs i).val, hlt'⟩
    have hwire : c.outputs i = Fin.castLE c.program.le_totalWires j := Fin.ext rfl
    have h0 := heval_not (fun _ => false) i
    simp only [PermOracleCircuit.eval, hwire, OracleProgram.eval_castLE, Bool.not_false] at h0
    exact Bool.false_ne_true h0
  -- All `k * n` output wires must be distinct, witnessed by unit indicator inputs.
  have hout_inj : Function.Injective c.outputs := by
    intro i₁ i₂ heq
    let x : BitString (k * n) := fun j => decide (j = i₁)
    have h1 := heval_not x i₁
    have h2 := heval_not x i₂
    have hsame : c.eval (bitFlipPerm n) x i₁ = c.eval (bitFlipPerm n) x i₂ := by
      simp only [PermOracleCircuit.eval, heq]
    have hx_eq : x i₁ = x i₂ := Bool.not_inj (h1.symm.trans (hsame.trans h2))
    simp only [x, decide_true, true_eq_decide_iff] at hx_eq
    exact hx_eq.symm
  have htw : c.totalWires = k * n + c.gateCount + c.oracleCount * n := c.program.totalWires_eq
  let f : Fin (k * n) → Fin (c.gateCount + c.oracleCount * n) := fun i =>
    ⟨(c.outputs i).val - k * n, by
      have hlt := (c.outputs i).isLt
      have hge := hout_ge i
      omega⟩
  have hf_inj : Function.Injective f := by
    intro i₁ i₂ heq
    have hval : (c.outputs i₁).val - k * n = (c.outputs i₂).val - k * n := congrArg Fin.val heq
    have h1 := hout_ge i₁
    have h2 := hout_ge i₂
    exact hout_inj (Fin.ext (by omega))
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f hf_inj

/-- If a `PermOracleCircuit n k` computes batched permutation inversion for every permutation
`π : Equiv.Perm (BitString n)`, then `k * n ≤ c.gateCount + c.oracleCount * n` (and hence
`k * n ≤ c.cost s` whenever `n ≤ s`). -/
theorem permOracleCircuit_wires_ge_mul (c : PermOracleCircuit n k)
    (hc : ∀ π : Equiv.Perm (BitString n), ∀ x : BitString (k * n),
      c.eval π x = blockMap (π : BitString n → BitString n)^[(2 ^ n).factorial - 1] k x) :
    k * n ≤ c.gateCount + c.oracleCount * n :=
  permOracleCircuit_wires_ge_mul_of_bitFlip c (hc (bitFlipPerm n))

end PermOracleCircuitOps

/-! ### Prefix-free circuit encoding and query-tree compilation -/

section CircuitEncodingAndCompilation

/-- Bijective numbering of the 5 De Morgan operations into `Fin 5`. -/
private def opToFin : Boolean.Op → Fin 5
  | .const false => 0
  | .const true => 1
  | .not => 2
  | .and => 3
  | .or => 4

private theorem opToFin_injective : Function.Injective opToFin := by
  intro a b h
  cases a with
  | const va =>
      cases va <;> cases b with
      | const vb => cases vb <;> simp_all [opToFin]
      | not | and | or => simp [opToFin] at h
  | not | and | or =>
      cases b with
      | const vb => cases vb <;> simp [opToFin] at h
      | not | and | or => simp_all [opToFin]

section WireEncoding

variable {W w : ℕ} (hw : w ≤ W)

/-- Fixed-width encoding of a tuple of `d` wire indices in `Fin w` (embedded into `Fin W`). -/
private def encodeWires : {d : ℕ} → (Fin d → Fin w) → List Bool
  | 0, _ => []
  | d + 1, args =>
      Cslib.BitString.finIdxBits W (Fin.castLE hw (args 0)) ++
        encodeWires (fun j : Fin d => args j.succ)

private theorem length_encodeWires {d : ℕ} (args : Fin d → Fin w) :
    (encodeWires hw args).length = d * Nat.clog 2 W := by
  induction d with
  | zero => simp [encodeWires]
  | succ d ih =>
      simp only [encodeWires, List.length_append, Cslib.BitString.length_finIdxBits, ih]
      ring

private theorem encodeWires_inj_of_append {d : ℕ}
    {args₁ args₂ : Fin d → Fin w} {t₁ t₂ : List Bool}
    (h : encodeWires hw args₁ ++ t₁ = encodeWires hw args₂ ++ t₂) :
    args₁ = args₂ ∧ t₁ = t₂ := by
  induction d with
  | zero =>
      simp only [encodeWires, List.nil_append] at h
      exact ⟨funext fun i => Fin.elim0 i, h⟩
  | succ d ih =>
      simp only [encodeWires, List.append_assoc] at h
      have hlen : (Cslib.BitString.finIdxBits W (Fin.castLE hw (args₁ 0))).length =
          (Cslib.BitString.finIdxBits W (Fin.castLE hw (args₂ 0))).length := by
        simp only [Cslib.BitString.length_finIdxBits]
      obtain ⟨hhead, htail⟩ := List.append_inj h hlen
      have h0 : args₁ 0 = args₂ 0 :=
        Fin.castLE_injective hw (Cslib.BitString.finIdxBits_injective W hhead)
      obtain ⟨hrest, ht⟩ := ih htail
      refine ⟨funext fun i => Fin.cases h0 (fun j => congrFun hrest j) i, ht⟩

end WireEncoding

/-- Prefix-free encoding of an `OracleProgram n w₀ w` with all wire indices bounded by `W`. -/
private def encodeProgram {n W : ℕ} :
    {w₀ w : ℕ} → w ≤ W → OracleProgram n w₀ w → List Bool
  | _, _, _, .nil => [false]
  | _, _, hw, .cons (.gate op args) rest =>
      let hw₀ : _ ≤ W :=
        le_trans (Nat.le_add_right _ (OracleStep.width (.gate op args)))
          (le_trans rest.le_totalWires hw)
      true :: false :: Cslib.BitString.finIdxBits 5 (opToFin op) ++
        encodeWires hw₀ args ++ encodeProgram hw rest
  | _, _, hw, .cons (.oracle args) rest =>
      let hw₀ : _ ≤ W :=
        le_trans (Nat.le_add_right _ (OracleStep.width (.oracle args)))
          (le_trans rest.le_totalWires hw)
      true :: true :: encodeWires hw₀ args ++ encodeProgram hw rest

private theorem encodeProgram_eq_of_append {n W w₀ : ℕ} :
    ∀ {w₁ : ℕ} (hw₁ : w₁ ≤ W) (p₁ : OracleProgram n w₀ w₁)
      {w₂ : ℕ} (hw₂ : w₂ ≤ W) (p₂ : OracleProgram n w₀ w₂)
      {t₁ t₂ : List Bool},
      encodeProgram hw₁ p₁ ++ t₁ = encodeProgram hw₂ p₂ ++ t₂ →
      w₁ = w₂ ∧ HEq p₁ p₂ ∧ t₁ = t₂
  | _, _, .nil, _, _, .nil, _, _, heq => by
      simp only [encodeProgram, List.cons_append, List.nil_append, List.cons.injEq, true_and] at heq
      exact ⟨rfl, HEq.rfl, heq⟩
  | _, _, .nil, _, _, .cons (.gate _ _) _, _, _, heq => by simp [encodeProgram] at heq
  | _, _, .nil, _, _, .cons (.oracle _) _, _, _, heq => by simp [encodeProgram] at heq
  | _, _, .cons (.gate _ _) _, _, _, .nil, _, _, heq => by simp [encodeProgram] at heq
  | _, _, .cons (.oracle _) _, _, _, .nil, _, _, heq => by simp [encodeProgram] at heq
  | _, _, .cons (.gate _ _) _, _, _, .cons (.oracle _) _, _, _, heq => by
      simp [encodeProgram] at heq
  | _, _, .cons (.oracle _) _, _, _, .cons (.gate _ _) _, _, _, heq => by
      simp [encodeProgram] at heq
  | _, hw₁, .cons (.gate op₁ args₁) rest₁, _, hw₂, .cons (.gate op₂ args₂) rest₂, _, _, heq => by
      simp only [encodeProgram, List.append_assoc, List.cons_append, List.cons.injEq,
        true_and] at heq
      have hlen_op : (Cslib.BitString.finIdxBits 5 (opToFin op₁)).length =
          (Cslib.BitString.finIdxBits 5 (opToFin op₂)).length := by
        simp only [Cslib.BitString.length_finIdxBits]
      obtain ⟨hop_bits, hrest1⟩ := List.append_inj heq hlen_op
      have hop : op₁ = op₂ := opToFin_injective (Cslib.BitString.finIdxBits_injective 5 hop_bits)
      subst hop
      obtain ⟨hargs, hrest2⟩ := encodeWires_inj_of_append _ hrest1
      subst hargs
      obtain ⟨hw_eq, hrest_heq, ht⟩ := encodeProgram_eq_of_append hw₁ rest₁ hw₂ rest₂ hrest2
      subst hw_eq
      obtain rfl := eq_of_heq hrest_heq
      exact ⟨rfl, HEq.rfl, ht⟩
  | _, hw₁, .cons (.oracle args₁) rest₁, _, hw₂, .cons (.oracle args₂) rest₂, _, _, heq => by
      simp only [encodeProgram, List.append_assoc, List.cons_append, List.cons.injEq,
        true_and] at heq
      obtain ⟨hargs, hrest2⟩ := encodeWires_inj_of_append _ heq
      subst hargs
      obtain ⟨hw_eq, hrest_heq, ht⟩ := encodeProgram_eq_of_append hw₁ rest₁ hw₂ rest₂ hrest2
      subst hw_eq
      obtain rfl := eq_of_heq hrest_heq
      exact ⟨rfl, HEq.rfl, ht⟩

private theorem length_encodeProgram_le {n w₀ w : ℕ} (hw : w ≤ 2 ^ (3 * n))
    (p : OracleProgram n w₀ w) :
    (encodeProgram hw p).length ≤
      p.gateCount * (6 * n + 5) + p.oracleCount * (3 * n * n + 2) + 1 := by
  have hclogW : Nat.clog 2 (2 ^ (3 * n)) = 3 * n := Nat.clog_pow 2 (3 * n) (by norm_num)
  have hclog5 : Nat.clog 2 5 = 3 := by decide
  induction p with
  | nil => simp [encodeProgram, OracleProgram.gateCount, OracleProgram.oracleCount]
  | cons step rest ih =>
      cases step with
      | gate op args =>
          have harity : Boolean.signature.Arity op ≤ 2 := by
            cases op <;> simp
          have hlen_step :
              (encodeProgram hw (.cons (.gate op args) rest)).length =
                2 + 3 + Boolean.signature.Arity op * (3 * n) + (encodeProgram hw rest).length := by
            simp [encodeProgram, Cslib.BitString.length_finIdxBits, length_encodeWires, hclogW,
              hclog5]
            omega
          simp only [OracleProgram.gateCount, OracleProgram.oracleCount]
          have harity_mul : Boolean.signature.Arity op * (3 * n) ≤ 6 * n := by
            calc Boolean.signature.Arity op * (3 * n)
                ≤ 2 * (3 * n) := Nat.mul_le_mul_right (3 * n) harity
              _ = 6 * n := by ring
          have hih := ih hw
          rw [hlen_step, Nat.add_mul, Nat.one_mul]
          omega
      | oracle args =>
          have hlen_step :
              (encodeProgram hw (.cons (.oracle args) rest)).length =
                2 + n * (3 * n) + (encodeProgram hw rest).length := by
            simp [encodeProgram, length_encodeWires, hclogW]
            omega
          simp only [OracleProgram.gateCount, OracleProgram.oracleCount]
          have hih := ih hw
          have hmul : n * (3 * n) = 3 * n * n := by ring
          rw [hlen_step, hmul, Nat.add_mul, Nat.one_mul]
          omega

/-- Raw prefix-free bitstring encoding of a `PermOracleCircuit n k` (program + all `k * n` output
wire pointers). -/
private def encodeCircuitRaw {n k : ℕ} (c : PermOracleCircuit n k)
    (hw : c.totalWires ≤ 2 ^ (3 * n)) : List Bool :=
  encodeProgram hw c.program ++ encodeWires hw c.outputs

private theorem totalWires_le_two_pow_three_mul {n k s G : ℕ}
    (hn : 1 ≤ n) (hs : n ≤ s) (hknG : k * n ≤ G) (hG_le : G ≤ 2 ^ (2 * n))
    (c : PermOracleCircuit n k) (hc : c.cost s ≤ G) :
    c.totalWires ≤ 2 ^ (3 * n) := by
  have htw : c.totalWires = k * n + c.gateCount + c.oracleCount * n := c.program.totalWires_eq
  have hcost_n : c.gateCount + c.oracleCount * n ≤ G :=
    (Nat.add_le_add_left (Nat.mul_le_mul_left c.oracleCount hs) c.gateCount).trans hc
  have h2G : c.totalWires ≤ 2 * G := by omega
  calc c.totalWires ≤ 2 * G := h2G
    _ ≤ 2 * 2 ^ (2 * n) := Nat.mul_le_mul_left 2 hG_le
    _ = 2 ^ (2 * n + 1) := by rw [pow_succ']
    _ ≤ 2 ^ (3 * n) := Nat.pow_le_pow_right (by norm_num) (by omega)

private theorem length_encodeCircuitRaw_le {n k s G : ℕ}
    (hn : 1 ≤ n) (hk : 1 ≤ k) (hs : n ≤ s) (hknG : k * n ≤ G) (hG_le : G ≤ 2 ^ (2 * n))
    (c : PermOracleCircuit n k) (hc : c.cost s ≤ G) :
    (encodeCircuitRaw c (totalWires_le_two_pow_three_mul hn hs hknG hG_le c hc)).length ≤
      18 * G * n := by
  have hw := totalWires_le_two_pow_three_mul hn hs hknG hG_le c hc
  have hclogW : Nat.clog 2 (2 ^ (3 * n)) = 3 * n := Nat.clog_pow 2 (3 * n) (by norm_num)
  have hprog : (encodeProgram hw c.program).length ≤
      c.gateCount * (6 * n + 5) + c.oracleCount * (3 * n * n + 2) + 1 :=
    length_encodeProgram_le hw c.program
  have hout : (encodeWires hw c.outputs).length = (k * n) * (3 * n) := by
    rw [length_encodeWires, hclogW]
  have hG_ge1 : 1 ≤ G := le_trans (Nat.mul_le_mul hk hn) hknG
  have h1 : 6 * n + 5 ≤ 11 * n := by omega
  have h2 : 3 * n * n + 2 ≤ 11 * n * s := by
    have hns : n * n ≤ n * s := Nat.mul_le_mul_left n hs
    have hn2 : 1 ≤ n * n := Nat.mul_le_mul hn hn
    nlinarith
  have h3 : c.gateCount * (6 * n + 5) + c.oracleCount * (3 * n * n + 2) ≤ 11 * G * n := by
    calc c.gateCount * (6 * n + 5) + c.oracleCount * (3 * n * n + 2)
        ≤ c.gateCount * (11 * n) + c.oracleCount * (11 * n * s) :=
          Nat.add_le_add (Nat.mul_le_mul_left _ h1) (Nat.mul_le_mul_left _ h2)
      _ = (c.gateCount + c.oracleCount * s) * (11 * n) := by ring
      _ ≤ G * (11 * n) := Nat.mul_le_mul_right (11 * n) hc
      _ = 11 * G * n := by ring
  have h4 : (k * n) * (3 * n) ≤ 3 * G * n := by
    calc (k * n) * (3 * n) ≤ G * (3 * n) := Nat.mul_le_mul_right (3 * n) hknG
      _ = 3 * G * n := by ring
  have h5 : 1 ≤ G * n := Nat.mul_le_mul hG_ge1 hn
  simp only [encodeCircuitRaw, List.length_append, hout]
  linarith

/-- Padded fixed-width `BitString (18 * G * n)` encoding of a `PermOracleCircuit n k`. -/
private def encodeCircuitBits {n k G : ℕ} (c : PermOracleCircuit n k)
    (hw : c.totalWires ≤ 2 ^ (3 * n)) : BitString (18 * G * n) :=
  fun i =>
    if h : i.val < (encodeCircuitRaw c hw).length then (encodeCircuitRaw c hw)[i.val] else false

private theorem ofFn_encodeCircuitBits {n k G : ℕ} (c : PermOracleCircuit n k)
    (hw : c.totalWires ≤ 2 ^ (3 * n)) (hlen : (encodeCircuitRaw c hw).length ≤ 18 * G * n) :
    List.ofFn (encodeCircuitBits (G := G) c hw) =
      encodeCircuitRaw c hw ++
        List.replicate (18 * G * n - (encodeCircuitRaw c hw).length) false := by
  refine List.ext_getElem ?_ ?_
  · simp only [List.length_ofFn, List.length_append, List.length_replicate]
    omega
  · intro i h₁ h₂
    simp only [List.getElem_ofFn, encodeCircuitBits]
    by_cases hi : i < (encodeCircuitRaw c hw).length
    · simp only [hi, ↓reduceDIte, List.getElem_append_left hi]
    · have hi' : (encodeCircuitRaw c hw).length ≤ i := Nat.le_of_not_lt hi
      simp only [hi, ↓reduceDIte, List.getElem_append_right hi', List.getElem_replicate]

private theorem encodeCircuitBits_injective {n k G : ℕ}
    {c₁ c₂ : PermOracleCircuit n k}
    {hw₁ : c₁.totalWires ≤ 2 ^ (3 * n)} {hw₂ : c₂.totalWires ≤ 2 ^ (3 * n)}
    (hlen₁ : (encodeCircuitRaw c₁ hw₁).length ≤ 18 * G * n)
    (hlen₂ : (encodeCircuitRaw c₂ hw₂).length ≤ 18 * G * n)
    (heq : encodeCircuitBits (G := G) c₁ hw₁ = encodeCircuitBits (G := G) c₂ hw₂) :
    c₁ = c₂ := by
  have hlist : List.ofFn (encodeCircuitBits (G := G) c₁ hw₁) =
      List.ofFn (encodeCircuitBits (G := G) c₂ hw₂) := congrArg List.ofFn heq
  rw [ofFn_encodeCircuitBits c₁ hw₁ hlen₁, ofFn_encodeCircuitBits c₂ hw₂ hlen₂] at hlist
  simp only [encodeCircuitRaw, List.append_assoc] at hlist
  obtain ⟨htw, hprog_heq, htail⟩ :=
    encodeProgram_eq_of_append hw₁ c₁.program hw₂ c₂.program hlist
  cases c₁ with
  | mk w₁ p₁ out₁ =>
      cases c₂ with
      | mk w₂ p₂ out₂ =>
          dsimp only at htw hprog_heq htail
          subst htw
          obtain rfl := eq_of_heq hprog_heq
          obtain ⟨hout, _⟩ := encodeWires_inj_of_append hw₁ htail
          subst hout
          rfl

/-- Transport a permutation of `Fin (2 ^ n)` along `BitString.equivFin n` to `BitString n`. -/
private def permOfFinPerm (n : ℕ) (π : Equiv.Perm (Fin (2 ^ n))) : Equiv.Perm (BitString n) :=
  ((BitString.equivFin n).trans π).trans (BitString.equivFin n).symm

/-- Compile an `OracleProgram` into a deterministic `QueryTree` on `Fin (2 ^ n)` with exact
query depth `p.oracleCount`. -/
private def OracleProgram.toQueryTree {n : ℕ} {α : Type} :
    {w₀ w : ℕ} → (p : OracleProgram n w₀ w) → (Fin w₀ → Bool) → ((Fin w → Bool) → α) →
      QueryTree (Fin (2 ^ n)) (Fin (2 ^ n)) α p.oracleCount
  | _, _, .nil, vals, finish => .ret (finish vals)
  | _, _, .cons (.gate op args) rest, vals, finish =>
      rest.toQueryTree
        (Fin.append vals (fun _ : Fin 1 => Boolean.interpretation op (vals ∘ args)))
        finish
  | _, _, .cons (.oracle args) rest, vals, finish =>
      .query (BitString.equivFin n (vals ∘ args)) fun y =>
        rest.toQueryTree (Fin.append vals ((BitString.equivFin n).symm y)) finish

private theorem OracleProgram.eval_toQueryTree {n : ℕ} {α : Type} {w₀ w : ℕ}
    (p : OracleProgram n w₀ w) (vals : Fin w₀ → Bool) (finish : (Fin w → Bool) → α)
    (π : Fin (2 ^ n) → Fin (2 ^ n)) :
    (p.toQueryTree vals finish).eval π =
      finish (p.eval (fun u => (BitString.equivFin n).symm (π (BitString.equivFin n u))) vals) := by
  induction p with
  | nil => rfl
  | cons step rest ih =>
      cases step with
      | gate op args => exact ih _ finish
      | oracle args => exact ih _ finish

/-- Compile a `PermOracleCircuit n k` with `c.oracleCount ≤ Q` and a `k`-tuple
`B : Fin k ↪ Fin (2 ^ n)` into a depth-`Q` `QueryTree` returning `Fin k → Fin (2 ^ n)`. -/
private def PermOracleCircuit.toQueryTree {n k Q : ℕ} (c : PermOracleCircuit n k)
    (hcQ : c.program.oracleCount ≤ Q) (B : Fin k ↪ Fin (2 ^ n)) :
    QueryTree (Fin (2 ^ n)) (Fin (2 ^ n)) (Fin k → Fin (2 ^ n)) Q :=
  let init : BitString (k * n) :=
    BitString.blocksEquiv.symm fun j => (BitString.equivFin n).symm (B j)
  let finish : (Fin c.totalWires → Bool) → (Fin k → Fin (2 ^ n)) :=
    fun wires j => BitString.equivFin n (BitString.block (fun i => wires (c.outputs i)) j)
  (c.program.toQueryTree init finish).weaken hcQ

private theorem PermOracleCircuit.eval_toQueryTree {n k Q : ℕ} (c : PermOracleCircuit n k)
    (hcQ : c.program.oracleCount ≤ Q) (π : Equiv.Perm (Fin (2 ^ n)))
    (hc_correct : ∀ x : BitString (k * n),
      c.eval (permOfFinPerm n π) x =
        blockMap (permOfFinPerm n π : BitString n → BitString n)^[(2 ^ n).factorial - 1] k x)
    (B : Fin k ↪ Fin (2 ^ n)) (j : Fin k) :
    (c.toQueryTree hcQ B).eval π j = π.symm (B j) := by
  dsimp only [PermOracleCircuit.toQueryTree]
  rw [QueryTree.eval_weaken, OracleProgram.eval_toQueryTree]
  change BitString.equivFin n
      (BitString.block (c.eval (permOfFinPerm n π)
        (BitString.blocksEquiv.symm fun j' => (BitString.equivFin n).symm (B j'))) j) =
    π.symm (B j)
  rw [hc_correct, perm_bitString_iterate_factorial_sub_one (permOfFinPerm n π), block_blockMap,
    BitString.block_blocksEquiv_symm]
  simp [permOfFinPerm]

end CircuitEncodingAndCompilation

/-- **Theorem 4 (Part 3, exact zero-log-loss black-box oracle circuit lower bound)**:
For every `0 < ε < 1 / 4`, every `n` with `2^(ε * n) ≥ 32 * e / ε`, every `1 ≤ k ≤ 2^((1 - 2ε) n)`,
and every oracle gate cost `s ≥ n`, if for every permutation `π : Equiv.Perm (BitString n)` there
exists a non-uniform De Morgan + permutation-oracle circuit `c : PermOracleCircuit n k` of total
weighted cost `c.cost s ≤ G` computing `blockMap π^[(2^n)! - 1] k`, then
`G ≥ (ε / 100) * min (2^n) (√(k * s * 2^n))`. -/
theorem permOracleCircuit_batch_inversion_lower_bound {n k s G : ℕ} {ε : ℝ}
    (hε_pos : 0 < ε) (hε_lt : ε < 1 / 4)
    (hn_large : 32 * Real.exp 1 / ε ≤ (2 : ℝ) ^ (ε * (n : ℝ)))
    (hk_pos : 1 ≤ k) (hk_le : (k : ℝ) ≤ (2 : ℝ) ^ ((1 - 2 * ε) * (n : ℝ)))
    (hs : n ≤ s)
    (hcircuit : ∀ π : Equiv.Perm (BitString n), ∃ c : PermOracleCircuit n k,
      c.cost s ≤ G ∧
      ∀ x : BitString (k * n),
        c.eval π x = blockMap (π : BitString n → BitString n)^[(2 ^ n).factorial - 1] k x) :
    (ε / 100) * min ((2 : ℝ) ^ n) (Real.sqrt ((k : ℝ) * (s : ℝ) * (2 : ℝ) ^ n)) ≤ (G : ℝ) := by
  classical
  -- Phase 1: Establish `k * n ≤ G` via `bitFlipPerm` and discharge `G > 2 ^ (2 * n)`.
  have he_lt : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  have hn_ge : 33 ≤ n := (large_n_bounds_of_eps hε_pos hε_lt hn_large).le_n
  have hn_pos_nat : 1 ≤ n := by omega
  have hs_pos_nat : 1 ≤ s := le_trans hn_pos_nat hs
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos_nat
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs_pos_nat
  have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hknG : k * n ≤ G := by
    obtain ⟨c_flip, hc_cost, hc_eval⟩ := hcircuit (bitFlipPerm n)
    have hwires := permOracleCircuit_wires_ge_mul_of_bitFlip c_flip hc_eval
    have hle : c_flip.gateCount + c_flip.oracleCount * n ≤ c_flip.cost s :=
      Nat.add_le_add_left (Nat.mul_le_mul_left c_flip.oracleCount hs) c_flip.gateCount
    exact hwires.trans (hle.trans hc_cost)
  have hG_pos_nat : 1 ≤ G := le_trans (Nat.mul_le_mul hk_pos hn_pos_nat) hknG
  by_cases hG_huge : 2 ^ (2 * n) < G
  · have hG_ge : (2 : ℝ) ^ n ≤ (G : ℝ) := by
      have hnat : 2 ^ n ≤ G :=
        (Nat.pow_le_pow_right (by norm_num) (by omega : n ≤ 2 * n)).trans hG_huge.le
      exact_mod_cast hnat
    have h1 : (ε / 100) * (2 : ℝ) ^ n ≤ (2 : ℝ) ^ n := by
      nlinarith
    exact (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)).trans (h1.trans hG_ge)
  -- Phase 2: Set `S = 18 * G * n` and `Q = ⌊G / s⌋`, and discharge the high-query regime.
  · have hG_le : G ≤ 2 ^ (2 * n) := Nat.le_of_not_lt hG_huge
    set S : ℕ := 18 * G * n
    set Q : ℕ := G / s
    have hQs_le_G : (Q : ℝ) * (s : ℝ) ≤ (G : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self G s
    have hQ_le_div : (Q : ℝ) ≤ (G : ℝ) / (s : ℝ) := (le_div_iff₀ hs_pos).mpr hQs_le_G
    by_cases hQ_high : (ε / (32 * Real.exp 1)) * (2 : ℝ) ^ ((1 - ε) * (n : ℝ)) < (Q : ℝ)
    · have hG_gt :
          (ε / (32 * Real.exp 1)) * ((s : ℝ) * (2 : ℝ) ^ ((1 - ε) * (n : ℝ))) ≤ (G : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_right hQ_high.le hs_pos.le
        linarith
      have hsqrt_le : Real.sqrt ((k : ℝ) * (s : ℝ) * (2 : ℝ) ^ n) ≤
          (s : ℝ) * (2 : ℝ) ^ ((1 - ε) * (n : ℝ)) := by
        have hk0 : (0 : ℝ) < k := by exact_mod_cast hk_pos
        have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs_pos_nat
        real_log [hk_le]
      have hconst : ε / 100 ≤ ε / (32 * Real.exp 1) := by
        rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 100) (by positivity)]
        exact mul_le_mul_of_nonneg_left (by linarith) hε_pos.le
      have h1 : (ε / 100) * Real.sqrt ((k : ℝ) * (s : ℝ) * (2 : ℝ) ^ n) ≤ (G : ℝ) := by
        calc (ε / 100) * Real.sqrt ((k : ℝ) * (s : ℝ) * (2 : ℝ) ^ n)
            ≤ (ε / (32 * Real.exp 1)) * ((s : ℝ) * (2 : ℝ) ^ ((1 - ε) * (n : ℝ))) :=
              mul_le_mul hconst hsqrt_le (Real.sqrt_nonneg _) (by positivity)
          _ ≤ (G : ℝ) := hG_gt
      exact (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans h1
    -- Phase 3: Encode witness circuits into `S` advice bits, compile to depth-`Q` trees,
    -- and apply `oracle_batch_inversion_tradeoff`.
    · have hQ_le : (Q : ℝ) ≤ (ε / (32 * Real.exp 1)) * (2 : ℝ) ^ ((1 - ε) * (n : ℝ)) :=
        le_of_not_gt hQ_high
      let circ : Equiv.Perm (Fin (2 ^ n)) → PermOracleCircuit n k :=
        fun π => Classical.choose (hcircuit (permOfFinPerm n π))
      have hcirc_cost : ∀ π, (circ π).cost s ≤ G :=
        fun π => (Classical.choose_spec (hcircuit (permOfFinPerm n π))).1
      have hcirc_eval : ∀ π x, (circ π).eval (permOfFinPerm n π) x =
          blockMap (permOfFinPerm n π : BitString n → BitString n)^[(2 ^ n).factorial - 1] k x :=
        fun π => (Classical.choose_spec (hcircuit (permOfFinPerm n π))).2
      have hcirc_wires : ∀ π, (circ π).totalWires ≤ 2 ^ (3 * n) :=
        fun π => totalWires_le_two_pow_three_mul hn_pos_nat hs hknG hG_le (circ π) (hcirc_cost π)
      have hcirc_len : ∀ π, (encodeCircuitRaw (circ π) (hcirc_wires π)).length ≤ S :=
        fun π => length_encodeCircuitRaw_le hn_pos_nat hk_pos hs hknG hG_le (circ π) (hcirc_cost π)
      let advice : Equiv.Perm (Fin (2 ^ n)) → BitString S :=
        fun π => encodeCircuitBits (G := G) (circ π) (hcirc_wires π)
      let alg : BitString S → (Fin k ↪ Fin (2 ^ n)) →
          QueryTree (Fin (2 ^ n)) (Fin (2 ^ n)) (Fin k → Fin (2 ^ n)) Q :=
        fun a B =>
          if h : ∃ c : PermOracleCircuit n k, ∃ hc : c.cost s ≤ G,
              encodeCircuitBits (G := G) c
                (totalWires_le_two_pow_three_mul hn_pos_nat hs hknG hG_le c hc) = a then
            let c := Classical.choose h
            have hc : c.cost s ≤ G := (Classical.choose_spec h).1
            have hcQ : c.oracleCount ≤ Q :=
              (Nat.le_div_iff_mul_le hs_pos_nat).mpr
                ((Nat.le_add_left (c.oracleCount * s) c.gateCount).trans hc)
            c.toQueryTree hcQ B
          else
            .ret fun _ => ⟨0, Nat.two_pow_pos n⟩
      have halg : ∀ π B j, (alg (advice π) B).eval π j = π.symm (B j) := by
        intro π B j
        have hex : ∃ c : PermOracleCircuit n k, ∃ hc : c.cost s ≤ G,
            encodeCircuitBits (G := G) c
              (totalWires_le_two_pow_three_mul hn_pos_nat hs hknG hG_le c hc) = advice π :=
          ⟨circ π, hcirc_cost π, rfl⟩
        simp only [alg, hex, ↓reduceDIte]
        set c := Classical.choose hex
        have hc : c.cost s ≤ G := (Classical.choose_spec hex).1
        have hcode : encodeCircuitBits (G := G) c
            (totalWires_le_two_pow_three_mul hn_pos_nat hs hknG hG_le c hc) = advice π :=
          (Classical.choose_spec hex).2
        have hce : c = circ π := encodeCircuitBits_injective
          (length_encodeCircuitRaw_le hn_pos_nat hk_pos hs hknG hG_le c hc)
          (hcirc_len π) hcode
        exact c.eval_toQueryTree _ π (hce ▸ hcirc_eval π) B j
      have htrade := oracle_batch_inversion_tradeoff hε_pos hε_lt hn_large hk_pos hk_le hQ_le
        advice alg halg
      -- Phase 4: Cancel the factor of `n` and convert the tradeoff into a bound on `G`.
      have hS1_le : (S : ℝ) + 1 ≤ (75 / 4 : ℝ) * (G : ℝ) * (n : ℝ) := by
        have hS_real : (S : ℝ) = 18 * (G : ℝ) * (n : ℝ) := by exact_mod_cast rfl
        have hGn : (2 : ℝ) ≤ (G : ℝ) * (n : ℝ) := by
          have : 2 ≤ G * n := by
            have := Nat.mul_le_mul hG_pos_nat hn_ge
            omega
          exact_mod_cast this
        linarith
      rcases htrade with h1 | ⟨_, h2⟩
      · have hG_ge : (ε / 100) * (2 : ℝ) ^ n ≤ (G : ℝ) := by
          have hmul : (3 * ε / 16) * (2 : ℝ) ^ n * (n : ℝ) ≤
              (75 / 4 : ℝ) * (G : ℝ) * (n : ℝ) := by linarith
          have hdiv := le_of_mul_le_mul_right hmul hn_pos
          linarith
        exact (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)).trans hG_ge
      · have hprod : ((S : ℝ) + 1) * (Q : ℝ) ≤
            ((75 / 4 : ℝ) * (G : ℝ) * (n : ℝ)) * ((G : ℝ) / (s : ℝ)) :=
          mul_le_mul hS1_le hQ_le_div (Nat.cast_nonneg Q) (by positivity)
        have hcomb : (ε ^ 2 / 8) * (k : ℝ) * (2 : ℝ) ^ n * (n : ℝ) ≤
            ((75 / 4 : ℝ) * (G : ℝ) * ((G : ℝ) / (s : ℝ))) * (n : ℝ) := by linarith
        have hno_n := le_of_mul_le_mul_right hcomb hn_pos
        have hmul_s := mul_le_mul_of_nonneg_right hno_n hs_pos.le
        have hrhs : (75 / 4 : ℝ) * (G : ℝ) * ((G : ℝ) / (s : ℝ)) * (s : ℝ) =
            (75 / 4 : ℝ) * (G : ℝ) ^ 2 := by
          field_simp [hs_pos.ne']
        rw [hrhs] at hmul_s
        have hG_sq : ((ε / 100) * Real.sqrt ((k : ℝ) * (s : ℝ) * (2 : ℝ) ^ n)) ^ 2 ≤
            (G : ℝ) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity)]
          have hcoef : (1 / 10000 : ℝ) * (ε ^ 2 * (k : ℝ) * (s : ℝ) * (2 : ℝ) ^ n) ≤
              (1 / 150 : ℝ) * (ε ^ 2 * (k : ℝ) * (s : ℝ) * (2 : ℝ) ^ n) :=
            mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
          linarith
        have hG_ge : (ε / 100) * Real.sqrt ((k : ℝ) * (s : ℝ) * (2 : ℝ) ^ n) ≤ (G : ℝ) := by
          nlinarith [sq_nonneg ((G : ℝ) - (ε / 100) * Real.sqrt ((k : ℝ) * (s : ℝ) * (2 : ℝ) ^ n)),
            Nat.cast_nonneg (α := ℝ) G, Real.sqrt_nonneg ((k : ℝ) * (s : ℝ) * (2 : ℝ) ^ n)]
        exact (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans hG_ge

end Cslib.Circuits.Boolean.Iteration
