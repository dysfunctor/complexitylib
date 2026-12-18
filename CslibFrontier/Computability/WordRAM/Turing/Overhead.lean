/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Turing
public import CslibFrontier.Computability.GenericRAM.Simulation.Degree
import CslibFrontier.Computability.WordRAM.NativeDegree
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.Linear
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Foundations.Data.List.Fold
import CslibFrontier.Tactic.Degree
import CslibFrontier.Tactic.EncLen

/-!
# Explicit overhead of the word-RAM simulation by Turing machines

`Program.ComputesInTime.turingComputableInPolyTime_of_width` simulates a word-RAM program by a
multi-tape Turing machine in polynomial time of unnamed degree. Here the degree is explicit. If
every primitive of the basis has degree `d` (`Model.NativePrimitives.HasDegree`), a run of at most
`T` instructions on `n` input words at word size `w` costs
`O((T + 1) · ((n + T + 1)(w + 1)) ^ max 3 d)` machine steps, on top of computing the word size,
the input words and the step budget. Only the constant factor is hidden. For `Basis.additive`,
whose primitives are quadratic (`Basis.additive.quadraticPrimitives`), the exponent is `3`. The
cube comes from scanning the association-list memory of the simulator
(`SparseMemory.scanTime_le_cube`), not from the word-RAM model.

The simulation is the same as in `CslibFrontier.Computability.WordRAM.Turing`. The new ingredients
are
the degree-tracking certificates of `CslibFrontier.Computability.GenericRAM.Simulation.Degree`, a
cubic initialization certificate (`initMemory_degree`, a counted fold), and quadratic certificates
for the conventions of `CslibFrontier.Computability.WordRAM.Invariance` with logarithmic word size:
the bit list of the input as words (`bitsToNats_degree`) and the word size `k (size n + 1)`
(`logWidthBound_degree`).

## Main results

* `Cslib.WordRAM.initMemory_degree`: building the initial memory is cubic.
* `Cslib.WordRAM.Program.ComputesInTime.computableInO_of_width`: the simulation at a supplied
  width schedule, with time `O(|x| + Tw + Te + Ts + (T + 1) · ((n + T + 1)(w + 1)) ^ max 3 d)`.
* `Cslib.WordRAM.Program.ComputesInTime.computableInO_of_width_additive`: the case of
  `Basis.additive`, with exponent `3`.
* `Cslib.WordRAM.bitsToNats_degree`, `Cslib.WordRAM.logWidthBound_degree`: quadratic input
  conversion and word size for the bit-list convention.

## References

* [S. A. Cook and R. A. Reckhow, *Time bounded random access machines*][CookReckhow1973]
-/

public section

namespace Cslib.WordRAM

open Turing.MultiTapeTM Cslib.GenericRAM ComputableInDegree

/-! ## Encoded lengths -/

section Lengths

/-- A word list that fits `w`-bit words has encoded length at most `n (2 w + 1)`. -/
theorem length_encList_le_of_inputFits {w : ℕ} {l : List ℕ} (h : InputFits w l) :
    (encList encNat l).length ≤ l.length * (2 * w + 1) := by
  rw [length_encList]
  have hle : ∀ x ∈ l, 2 * (encNat x).length + 1 ≤ 2 * w + 1 := fun x hx => by
    have := length_encNat_le_of_lt_two_pow (h.2 x hx)
    omega
  calc (l.map fun x => 2 * (encNat x).length + 1).sum
      ≤ (l.map fun _ => 2 * w + 1).sum := List.sum_le_sum hle
    _ = l.length * (2 * w + 1) := by simp

/-- `stateBound` is linear in the number of stored cells and in the word size. -/
theorem stateBound_le (r L w E : ℕ) :
    stateBound r L w E ≤ (2 * (encNat L).length + 4 * r + 14) * ((E + 1) * (w + 1)) := by
  unfold stateBound
  have h1 : 1 ≤ (E + 1) * (w + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have h2 : w + 1 ≤ (E + 1) * (w + 1) := Nat.le_mul_of_pos_left _ (by omega)
  have h3 : E + 1 ≤ (E + 1) * (w + 1) := Nat.le_mul_of_pos_right _ (by omega)
  nlinarith

end Lengths

/-! ## Initialization with an explicit degree -/

section Init

/-- One step of the counted fold that builds the stored cells of `State.init`. -/
@[expose] def initStep (q : ℕ × List (ℕ × ℕ)) (x : ℕ) : ℕ × List (ℕ × ℕ) :=
  (q.1 + 1, q.2 ++ [(q.1 + 1, x)])

theorem foldl_initStep (l : List ℕ) (k : ℕ) (acc : List (ℕ × ℕ)) :
    l.foldl initStep (k, acc) =
      (k + l.length, acc ++ (l.zipIdx k).map fun e => (e.2 + 1, e.1)) := by
  induction l generalizing k acc with
  | nil => simp
  | cons x l ih =>
    rw [List.foldl_cons, initStep, ih, List.zipIdx_cons]
    enc_len [List.map_cons, List.append_assoc, List.singleton_append, Prod.mk.injEq, and_true]

/-- The stored cells of `State.init` as the result of the counted fold. -/
theorem initEntries_eq_foldl (input : List ℕ) :
    initEntries input = (0, (input.foldl initStep (0, [])).1) ::
      (input.foldl initStep (0, [])).2 := by
  simp [initEntries, foldl_initStep]

private theorem length_encList_zipIdx_le (l : List ℕ) (k : ℕ) :
    (encList (encProd encNat encNat) ((l.zipIdx k).map fun e => (e.2 + 1, e.1))).length ≤
      2 * (encList encNat l).length + l.length * (4 * (k + l.length) + 3) := by
  induction l generalizing k with
  | nil => simp
  | cons x l ih =>
    have h1 := length_encNat_le_self (k + 1)
    have h2 := ih (k + 1)
    simp only [List.zipIdx_cons, List.map_cons, length_encList, List.sum_cons,
      List.length_cons, length_encProd] at h2 ⊢
    nlinarith

/-- The counted fold is cubic, with quadratic output. -/
theorem initFold_degree :
    ComputableInDegree (fun l : List ℕ => l.foldl initStep (0, [])) (encList encNat)
      (encProd encNat (encList (encProd encNat encNat))) 3 2 := by
  have hstep : ComputableInDegree (fun p : (ℕ × List (ℕ × ℕ)) × ℕ => initStep p.1 p.2)
      (encProd (encProd encNat (encList (encProd encNat encNat))) encNat)
      (encProd encNat (encList (encProd encNat encNat))) 1 1 := by
    degree [initStep]
  have h := foldl' (encA := encNat) (encL := encList encNat)
    (encB := encProd encNat (encList (encProd encNat encNat)))
    (list := fun l => l) (init := fun _ => ((0 : ℕ), ([] : List (ℕ × ℕ)))) (step := initStep)
    (of_eq fun _ => rfl) (const _) hstep
    (B := fun l => 8 * ((encList encNat l).length + 1) ^ 2) ⟨8, fun _ => le_rfl⟩
    (fun l i hi => by
      rw [foldl_initStep]
      have hlen := length_le_length_encList encNat l
      have htake := length_encList_take_le encNat l i
      have hti : (l.take i).length ≤ l.length := List.length_take_le' i l
      have hz := length_encList_zipIdx_le (l.take i) 0
      have hn := length_encNat_le_self (0 + (l.take i).length)
      simp only [List.nil_append, length_encProd] at hz ⊢
      nlinarith)
  exact h.mono

/-- **Building the initial memory is cubic** in the encoded input words, with quadratic output. -/
theorem initMemory_degree :
    ComputableInDegree initMemory (encList encNat) (SparseMemory.encoding encNat encNat) 3 2 := by
  have hfold := initFold_degree
  have h : ComputableInDegree
      (fun l : List ℕ => (0, (l.foldl initStep (0, [])).1) :: (l.foldl initStep (0, [])).2)
      (encList encNat) (encList (encProd encNat encNat)) 3 2 := by
    degree
  refine h.of_enc_eq fun l => ?_
  simp only [SparseMemory.encoding_apply, entries_initMemory, initEntries_eq_foldl]

/-- The certificate of `initMemory`, cubic in the encoded input words. -/
def initMemoryCertificate :
    NativeCertificate initMemory (encList encNat) (SparseMemory.encoding encNat encNat) :=
  ⟨fun l => ((encList encNat l).length + 1) ^ 3, fun l => ((encList encNat l).length + 1) ^ 3,
    initMemory_degree.inO⟩

@[simp] theorem initMemoryCertificate_time (l : List ℕ) :
    initMemoryCertificate.time l = ((encList encNat l).length + 1) ^ 3 := by
  simp only [initMemoryCertificate]

@[simp] theorem initMemoryCertificate_space (l : List ℕ) :
    initMemoryCertificate.space l = ((encList encNat l).length + 1) ^ 3 := by
  simp only [initMemoryCertificate]

end Init

/-! ## The simulation with an explicit degree -/

section Main

variable {B : Basis} {r : ℕ} {α : Type} {encIn : α ↪ List Bool}

/-- **Word-RAM time gives Turing-machine time with an explicit polynomial overhead.**

Let every primitive of the basis have degree `d` (`Model.NativePrimitives.HasDegree`), and let `p`
compute `f` (`Program.ComputesInTime`). Suppose a machine computes the word size `width a` in unary
in time `O(Tw a)`, the input words `encode (width a) a` in time `O(Te a)` and a step budget
`steps a ≥ time a (width a)` in binary in time `O(Ts a)`; the word size must be admitted and the
input words must fit it. Then `f` is computable with binary output in time
`O(|encIn a| + Tw a + Te a + Ts a + (steps a + 1) · R ^ max 3 d)`, where
`R = (n + steps a + 1) · (width a + 1)` and `n` is the number of input words. The degree is
explicit; only the constant factor is hidden. -/
theorem Program.ComputesInTime.computableInO_of_width
    {N : B.genericModel.NativePrimitives B.encoding} {d : ℕ} (hN : N.HasDegree d)
    {p : Program B r} {encode : ℕ → α → List ℕ} {time : α → ℕ → ℕ}
    {allowed : α → ℕ → Prop} {f : α → ℕ}
    (h : p.ComputesInTime encode time allowed f) {width steps Tw Sw Te Se Ts Ss : α → ℕ}
    (hwidth : Turing.MultiTapeTM.ComputableInOWithOutput width encIn encUnary Tw Sw)
    (hallowed : ∀ a, allowed a (width a))
    (hfits : ∀ a, InputFits (width a) (encode (width a) a))
    (hencode : Turing.MultiTapeTM.ComputableInOWithOutput (fun a => encode (width a) a) encIn
      (encList encNat) Te Se)
    (hsteps : Turing.MultiTapeTM.ComputableInOWithOutput steps encIn encNat Ts Ss)
    (htime : ∀ a, time a (width a) ≤ steps a) :
    Turing.MultiTapeTM.ComputableInOWithOutput f encIn encNat
      (fun a => (encIn a).length + Tw a + Te a + Ts a + (steps a + 1) *
        (((encode (width a) a).length + steps a + 1) * (width a + 1)) ^ max 3 d)
      (fun a => (encIn a).length + Sw a + Se a + Ss a +
        (((encode (width a) a).length + steps a + 1) * (width a + 1)) ^ max 3 d) := by
  have hD : 3 ≤ max 3 d := le_max_left _ _
  have hN' := hN.mono (le_max_right 3 d)
  have hExec (a : α) : ∃ m ≤ steps a, GenericRAM.Executes (width a) p.toGeneric
      (initState B r (encode (width a) a)).denote (f a) m := by
    obtain ⟨m, hm, hle⟩ := h a (width a) (hallowed a) (hfits a)
    exact ⟨m, hle.trans (htime a), (denote_initState _).symm ▸ executes_toGeneric_iff.mpr hm⟩
  -- Every simulated outcome is a word-bounded state with at most `n + 1 + steps` cells.
  have hOutLen (a : α) (j : ℕ) (hj : j ≤ steps a) :
      (FiniteState.resultEncoding B.encoding (FiniteState.run (width a) p.toGeneric j
        (initState B r (encode (width a) a)))).length ≤
        stateBound r (labelBound p.toGeneric) (width a)
          ((encode (width a) a).length + 1 + steps a) :=
    length_resultEncoding_run_initState_le (hfits a) p.toGeneric hj
  let cInit := FiniteState.initConstCertificate (r := r) B.encoding (NativeCertificate.const 0)
    (NativeCertificate.const 0)
    (initMemoryCertificate.comp (⟨Te, Se, hencode⟩ :
      NativeCertificate (fun a => encode (width a) a) encIn (encList encNat)))
  have ht := FiniteState.transport_inO_of_hasDegree B.encoding N hN' hD p.toGeneric
    (⟨Ts, Ss, hsteps⟩ : NativeCertificate steps encIn encNat)
    (⟨Tw, Sw, hwidth⟩ : NativeCertificate width encIn encUnary)
    cInit hExec hOutLen
  -- The constants: the state-bound factor, and its `max 3 d`-th power.
  set KL := 2 * (encNat (labelBound p.toGeneric)).length + 4 * r + 14 with hKL
  set C := (2 * KL + 4) ^ max 3 d with hC
  let K := r + 2 * KL + C + 40
  have hEst (a : α) :
      let R := ((encode (width a) a).length + steps a + 1) * (width a + 1)
      let P := R ^ max 3 d
      let Sb := stateBound r (labelBound p.toGeneric) (width a)
        ((encode (width a) a).length + 1 + steps a)
      let Wc := (B.encoding.config (width a)).length
      let E := (FiniteState.runInputEncoding B.encoding
        (steps a, width a, initState B r (encode (width a) a))).length
      Ts a + Tw a + cInit.time a + E +
        (steps a + 1) * ((2 * Wc + Sb + 2) ^ max 3 d + ((encNat (steps a)).length + 1) ^ 2) ≤
        K * ((encIn a).length + Tw a + Te a + Ts a + (steps a + 1) * P + 1) ∧
      Ss a + Sw a + cInit.space a + E +
        (2 * Wc + Sb + 2) ^ max 3 d + (encNat (steps a)).length ≤
        K * ((encIn a).length + Sw a + Se a + Ss a + P + 1) := by
    intro R P Sb Wc E
    have hR_def : R = ((encode (width a) a).length + steps a + 1) * (width a + 1) := rfl
    have hWc : Wc = width a := by simp [Wc, Basis.encoding, encUnary_apply]
    have hR1 : 1 ≤ R := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have hwR : width a + 1 ≤ R := Nat.le_mul_of_pos_left _ (by omega)
    have hTR : steps a + 1 ≤ R :=
      (show steps a + 1 ≤ _ + steps a + 1 by omega).trans (Nat.le_mul_of_pos_right _ (by omega))
    have hRP : R ≤ P := Nat.le_self_pow (by omega) R
    have hBd : Sb ≤ KL * (2 * R) :=
      (stateBound_le _ _ _ _).trans (Nat.mul_le_mul_left _ (by nlinarith [hR_def]))
    have hXD : (2 * Wc + Sb + 2) ^ max 3 d ≤ C * P := by
      rw [hWc, hC, ← Nat.mul_pow]
      exact Nat.pow_le_pow_left (by nlinarith) _
    have hencT := length_encNat_le_self (steps a)
    have hsq : ((encNat (steps a)).length + 1) ^ 2 ≤ P :=
      (Nat.pow_le_pow_left (by omega) 2).trans (Nat.pow_le_pow_right hR1 (by omega))
    have h1 := length_encList_le_of_inputFits (hfits a)
    have hinit : ((encList encNat (encode (width a) a)).length + 1) ^ 3 ≤ 27 * P :=
      ((Nat.pow_le_pow_left (by nlinarith [hR_def] : _ ≤ 3 * R) 3).trans_eq (by ring)).trans
        (Nat.mul_le_mul_left 27 (Nat.pow_le_pow_right hR1 hD))
    have hencS : (FiniteState.encoding B.encoding (initState B r (encode (width a) a))).length ≤
        Sb := by
      have := hOutLen a 0 (Nat.zero_le _)
      enc_len [FiniteState.run_zero, FiniteState.resultEncoding] at this
    have hPQ : P ≤ (steps a + 1) * P := Nat.le_mul_of_pos_left _ (by omega)
    have hKLP : KL * (2 * R) ≤ 2 * KL * P := by
      rw [show 2 * KL * P = KL * (2 * P) by ring]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hRP)
    have hCQ : (steps a + 1) * (C * P + P) = C * ((steps a + 1) * P) + (steps a + 1) * P := by ring
    have hK1 := Nat.mul_le_mul_right (encIn a).length (show r + 3 ≤ K by omega)
    have hK2 := Nat.mul_le_mul_right ((steps a + 1) * P) (show 2 * KL + C + 34 ≤ K by omega)
    have hK3 := Nat.mul_le_mul_right P (show 2 * KL + C + 34 ≤ K by omega)
    have hKT (x : ℕ) : x ≤ K * x := Nat.le_mul_of_pos_left x (by omega)
    simp only [E, cInit, FiniteState.inputEncoding,
      FiniteState.initConstCertificate, FiniteState.initCertificate_time,
      FiniteState.initCertificate_space, FiniteState.constRegsCertificate,
      NativeCertificate.const_time, NativeCertificate.const_space, NativeCertificate.comp_time,
      NativeCertificate.comp_space, initMemoryCertificate_time, initMemoryCertificate_space,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      length_encProd, Basis.encoding, encUnary_apply, List.length_replicate, Function.comp_apply,
      mul_add, add_mul, mul_one] at hencS hK1 hK2 hK3 ⊢
    exact ⟨by linarith [Nat.mul_le_mul_left (steps a + 1) (Nat.add_le_add hXD hsq),
        Nat.mul_le_mul_left (2 * KL) hPQ, hKT (Tw a), hKT (Te a), hKT (Ts a)],
      by linarith [hKT (Sw a), hKT (Se a), hKT (Ss a)]⟩
  exact ht.mono K (fun a => (hEst a).1) (fun a => (hEst a).2)

/-- **The additive word RAM, with the exponent `3`.** A run of `Basis.additive` within
`steps a` instructions on `n` input words at word size `w` costs
`O(|encIn a| + Tw a + Te a + Ts a + (steps a + 1) · ((n + steps a + 1)(w + 1)) ^ 3)` Turing-machine
steps; see `Program.ComputesInTime.computableInO_of_width`. -/
theorem Program.ComputesInTime.computableInO_of_width_additive
    {p : Program .additive r} {encode : ℕ → α → List ℕ} {time : α → ℕ → ℕ}
    {allowed : α → ℕ → Prop} {f : α → ℕ}
    (h : p.ComputesInTime encode time allowed f) {width steps Tw Sw Te Se Ts Ss : α → ℕ}
    (hwidth : Turing.MultiTapeTM.ComputableInOWithOutput width encIn encUnary Tw Sw)
    (hallowed : ∀ a, allowed a (width a))
    (hfits : ∀ a, InputFits (width a) (encode (width a) a))
    (hencode : Turing.MultiTapeTM.ComputableInOWithOutput (fun a => encode (width a) a) encIn
      (encList encNat) Te Se)
    (hsteps : Turing.MultiTapeTM.ComputableInOWithOutput steps encIn encNat Ts Ss)
    (htime : ∀ a, time a (width a) ≤ steps a) :
    Turing.MultiTapeTM.ComputableInOWithOutput f encIn encNat
      (fun a => (encIn a).length + Tw a + Te a + Ts a + (steps a + 1) *
        (((encode (width a) a).length + steps a + 1) * (width a + 1)) ^ 3)
      (fun a => (encIn a).length + Sw a + Se a + Ss a +
        (((encode (width a) a).length + steps a + 1) * (width a + 1)) ^ 3) :=
  h.computableInO_of_width Basis.additive.quadraticPrimitives_hasDegree hwidth hallowed hfits
    hencode hsteps htime

end Main

/-! ## The bit-list convention with logarithmic word size -/

section Bits

/-- **The bits of a list as words, in quadratic time.** -/
theorem bitsToNats_degree :
    ComputableInDegree (fun l : List Bool => l.map Bool.toNat) encBits (encList encNat) 2 1 := by
  have htoNat : ComputableInDegree Bool.toNat encBool encNat 1 0 := of_finite Bool.toNat
  have hstep : ComputableInDegree (fun p : List ℕ × Bool => p.1 ++ [p.2.toNat])
      (encProd (encList encNat) encBool) (encList encNat) 1 1 := by
    degree
  have h := foldl' (encA := encBool) (encL := encBits) (encB := encList encNat)
    (list := fun l => l) (init := fun _ => ([] : List ℕ))
    (step := fun acc b => acc ++ [b.toNat]) (of_eq fun _ => rfl) (const _) hstep
    (B := fun l => 3 * (encBits l).length) (DegreeBounded.self.smul 3)
    (fun l i hi => by
      rw [List.foldl_append_singleton_eq_append_map, List.nil_append, length_encList]
      have hle : ∀ x ∈ (l.take i).map Bool.toNat, 2 * (encNat x).length + 1 ≤ 3 := by
        intro x hx
        obtain ⟨b, -, rfl⟩ := List.mem_map.mp hx
        have := length_encNat_le_self b.toNat
        cases b <;> simp_all
      calc (((l.take i).map Bool.toNat).map fun x => 2 * (encNat x).length + 1).sum
          ≤ (((l.take i).map Bool.toNat).map fun _ => 3).sum := List.sum_le_sum hle
        _ ≤ 3 * (encBits l).length := by
          simp only [List.map_const', List.sum_replicate, List.length_map, smul_eq_mul,
            encBits_apply]
          have := List.length_take_le' i l
          omega)
  convert h.mono (d' := 2) (e' := 1) using 1
  funext l
  rw [List.foldl_append_singleton_eq_append_map, List.nil_append]

/-- The length of a bit list in binary, in quadratic time. -/
theorem lengthBinary_degree :
    ComputableInDegree (fun l : List Bool => l.length) encBits encNat 2 1 := by
  have h := foldl' (encA := encBool) (encL := encBits) (encB := encNat)
    (list := fun l => l) (init := fun _ => (0 : ℕ)) (step := fun n _ => n + 1)
    (of_eq fun _ => rfl) (const _) (by degree)
    (B := fun l => (encBits l).length) DegreeBounded.self
    (fun l i hi => by
      rw [List.foldl_add_one, Nat.zero_add]
      have := length_encNat_le_self (l.take i).length
      have := List.length_take_le' i l
      simp only [encBits_apply]
      omega)
  convert h.mono (d' := 2) (e' := 1) using 1
  funext l
  rw [List.foldl_add_one, Nat.zero_add]

/-- **The word size `k (size n + 1)` of an input of length `n`, in unary, in quadratic time.** It
is at least the logarithmic threshold `logWidth k n`. -/
theorem logWidthBound_degree (k : ℕ) :
    ComputableInDegree (fun l : List Bool => k * (Nat.size l.length + 1)) encBits encUnary 2 1 := by
  have := lengthBinary_degree
  degree

/-- The logarithmic threshold is at most the word size `k (size n + 1)`. -/
theorem logWidth_le_mul_size_succ (k n : ℕ) : logWidth k n ≤ k * (Nat.size n + 1) := by
  refine Nat.mul_le_mul_left k (Nat.add_le_add_right ?_ 1)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact (Nat.log_lt_of_lt_pow (by omega) (Nat.lt_size_self n)).le

/-- A bit list mapped via `Bool.toNat` fits any word width `w ≥ Nat.size l.length`. -/
theorem inputFits_bitsToNats {w : ℕ} {l : List Bool} (hl : l.length.size ≤ w) :
    InputFits w (l.map Bool.toNat) := by
  refine ⟨?_, fun v hv => ?_⟩
  · rw [fits_iff, List.length_map]
    exact (Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right (by omega) hl)
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hv
    rw [fits_iff]
    have hw : 1 ≤ w := (Nat.size_pos.mpr (List.length_pos_of_mem hb)).trans_le hl
    calc b.toNat < 2 ^ 1 := by cases b <;> simp
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by omega) hw

/-- The bits of an input of length `n` fit words of `k (size n + 1)` bits when `k ≥ 1`. -/
theorem inputFits_map_toNat {k : ℕ} (hk : 1 ≤ k) (l : List Bool) :
    InputFits (k * (Nat.size l.length + 1)) (l.map Bool.toNat) :=
  have hw : Nat.size l.length + 1 ≤ k * (Nat.size l.length + 1) := Nat.le_mul_of_pos_left _ hk
  inputFits_bitsToNats (by omega)

end Bits

end Cslib.WordRAM
