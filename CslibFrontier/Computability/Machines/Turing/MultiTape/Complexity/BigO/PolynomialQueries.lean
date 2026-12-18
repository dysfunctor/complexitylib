/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Lists
public import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.EncLen

/-!
# Polynomially many queries with a common running-time factor

A polynomial-time procedure produces a list of queries. The answer procedure may take
superpolynomial time, but its time on each query is a common factor `T x` times a polynomial in
the encoded query, and its workspace is polynomial. Computing all answers costs only a
polynomial factor beyond `T x` and still uses polynomial space, including the full answer list.

The native list-mapping machine also gives a bound in terms of the actual query count, maximum
callback time, peak workspace and encoded answer length. The polynomial for preparing the queries
is independent of the callback.

## Main results

* `Turing.MultiTapeTM.length_encList_map_le_listMax`: framed length bound for a mapped list in
  terms of the list length and maximum encoded image length.
* `Turing.MultiTapeTM.ComputableInPolyTime.exists_symmetric_computableInO`: a single polynomial
  in the encoded input length bounds both time and workspace.
* `Turing.MultiTapeTM.ComputableInOWithOutput.exists_map_queries_bound`: separate callback time,
  workspace and answer sizes on polynomial-time prepared queries.
* `Turing.MultiTapeTM.ComputableInOWithOutput.exists_mapRange`: map a `ComputableInOWithOutput`
  callback with
  `PolyBounded` workspace and uniform per-index time bound over `List.range (m x)`.
* `Turing.MultiTapeTM.ComputableInOWithOutput.polynomial_queries`: polynomially many queries
  preserve a
  common running-time factor and polynomial workspace.
* `Turing.MultiTapeTM.ComputableInOWithOutput.polynomial_postprocessing`: polynomial postprocessing
  has
  the same preservation property when the producer uses polynomial space.
-/

public section

namespace Turing.MultiTapeTM

/-- The framed encoding of a mapped list is bounded in terms of the list length and the maximum
encoded image length over the list. -/
theorem length_encList_map_le_listMax {α : Type*} {β : Type} (enc : β ↪ List Bool)
    (f : α → β) (xs : List α) :
    (encList enc (xs.map f)).length ≤
      xs.length * (2 * listMax (fun x => (enc (f x)).length) xs + 1) := by
  have h := length_encList_le enc (xs.map f)
    (b := listMax (fun x => (enc (f x)).length) xs) fun y hy => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      exact le_listMax (f := fun x => (enc (f x)).length) hx
  simpa only [List.length_map] using h

/-- A polynomial-time function is computable within a single polynomial bound `P` in the encoded
input length for both time and workspace. -/
theorem ComputableInPolyTime.exists_symmetric_computableInO {α β : Type*}
    {f : α → β} {encIn : α ↪ List Bool} {encOut : β ↪ List Bool}
    (h : ComputableInPolyTime f encIn encOut) :
    ∃ P : ℕ → ℕ, Cslib.PolynomiallyBounded P ∧
      ComputableInOWithOutput f encIn encOut
        (fun a => P (encIn a).length) (fun a => P (encIn a).length) := by
  obtain ⟨T, S, hT, hS, hcomp⟩ := h.exists_computableInO
  obtain ⟨c, d, hcd⟩ := (hT.add hS).exists_le
  exact ⟨fun size => c * (size + 1) ^ d,
    Cslib.polynomiallyBounded_iff_le.mpr ⟨c, d, fun _ => le_rfl⟩,
    hcomp.mono_le (fun a => (Nat.le_add_right _ _).trans (hcd a))
      (fun a => (Nat.le_add_left _ _).trans (hcd a))⟩

namespace ComputableInOWithOutput

variable {α β γ : Type} {ei : α ↪ List Bool} {eq : β ↪ List Bool} {eo : γ ↪ List Bool}

/-- A computation within time `T x * U x` and space `V x`, for `U` and `V` polynomial in the
length `n` of the encoded input, runs within time `O(T x * (n + 1) ^ d)` and space
`O((n + 1) ^ d)` for some `d`. -/
private theorem exists_of_common_factor {f : α → γ} {Tm Sm T U V : α → ℕ}
    (h : ComputableInOWithOutput f ei eo Tm Sm) (htime : ∀ x, Tm x ≤ T x * U x)
    (hspace : ∀ x, Sm x ≤ V x) (hU : PolyBounded (fun x => (ei x).length) U)
    (hV : PolyBounded (fun x => (ei x).length) V) :
    ∃ d : ℕ, ComputableInOWithOutput f ei eo (fun x => T x * ((ei x).length + 1) ^ d)
      (fun x => ((ei x).length + 1) ^ d) := by
  obtain ⟨k, d, hk⟩ := (hU.add hV).exists_le
  refine ⟨d, h.mono k (fun x => ?_) (fun x => ?_)⟩
  · calc Tm x ≤ T x * U x := htime x
      _ ≤ T x * (k * ((ei x).length + 1) ^ d) :=
        Nat.mul_le_mul_left _ ((Nat.le_add_right _ _).trans (hk x))
      _ = k * (T x * ((ei x).length + 1) ^ d) := by ring
      _ ≤ k * (T x * ((ei x).length + 1) ^ d + 1) := Nat.mul_le_mul_left _ (Nat.le_succ _)
  · exact (hspace x).trans (((Nat.le_add_left _ _).trans (hk x)).trans
      (Nat.mul_le_mul_left _ (Nat.le_succ _)))

/-- Map a native callback over polynomial-time prepared queries. The preparation polynomial is
fixed before the callback, its time and space bounds, and its encoded answer size. Only queries
that the preparer actually produces incur these costs. -/
theorem exists_map_queries_bound {queries : α → List β}
    (hq : ComputableInPolyTime queries ei (encList eq)) :
    ∃ P : ℕ → ℕ, Cslib.PolynomiallyBounded P ∧
      ∀ (answer : β → γ) (T S : β → ℕ), ComputableInOWithOutput answer eq eo T S →
      ∀ R Q L : α → ℕ,
      (∀ x, ∀ q ∈ queries x, T q ≤ R x) →
      (∀ x, ∀ q ∈ queries x, S q ≤ Q x) →
      (∀ x, ∀ q ∈ queries x, (eo (answer q)).length ≤ L x) →
      ComputableInOWithOutput (fun x => (queries x).map answer) ei (encList eo)
        (fun x => P (ei x).length + ((queries x).length + 1) *
          (R x + (queries x).length * (L x + 1)))
        (fun x => P (ei x).length + Q x + (queries x).length * (L x + 1)) := by
  obtain ⟨Tprep, Sprep, hTprep, hSprep, hprep⟩ := hq.exists_computableInO
  let size := fun x => (ei x).length
  let bytes := fun x => (encList eq (queries x)).length
  let overhead := fun x => 2 * size x + Tprep x + Sprep x +
    (bytes x + 1) * (3 * size x + 2 * bytes x + 1)
  have hbytes : PolyBounded size bytes := hq.polyBounded_length
  obtain ⟨c, d, hover⟩ := (show PolyBounded size overhead by
    dsimp only [overhead]; growth_poly).exists_le
  refine ⟨fun n => c * (n + 1) ^ d, by fun_prop, ?_⟩
  intro answer T S ha R Q L ht hs hl
  have hid := ComputableInOWithOutput.of_eq (f := id) (encIn := ei) (encMid := ei) (fun _ => rfl)
  have hmap := (ha.comp (ComputableInOWithOutput.snd ei eq)).mapWith hid hprep
  have hmax {V : β → ℕ} {M : α → ℕ} (h : ∀ x, ∀ q ∈ queries x, V q ≤ M x) (x : α) :
      listMax (fun q => (encProd ei eq (x, q)).length + V q) (queries x) ≤
        2 * size x + bytes x + 1 + M x := by
    apply listMax_le
    intro q hq
    have := length_le_encList_of_mem eq hq
    have := h x q hq
    enc_len [size, bytes]
  have hout (x : α) : (encList eo ((queries x).map answer)).length ≤
      (queries x).length * (2 * L x + 1) := by
    simpa only [List.length_map] using length_encList_le eo ((queries x).map answer)
      (b := L x) (List.forall_mem_map.mpr (hl x))
  apply hmap.mono 2 <;> intro x
  · have hbody := Nat.add_le_add (hout x) (hmax ht x)
    have hcost := Nat.mul_le_mul_left ((queries x).length + 1) hbody
    have hprepCost := Nat.mul_le_mul_right (3 * size x + 2 * bytes x + 1)
      (Nat.add_le_add_right (length_le_length_encList eq (queries x)) 1)
    have := hover x
    dsimp only [overhead, size, bytes, Function.comp_apply, id_eq] at *
    nlinarith
  · have hroom := Nat.le_mul_of_pos_left (3 * size x + 2 * bytes x + 1)
      (Nat.zero_lt_succ (bytes x))
    have := hover x
    have := hmax hs x
    have := hout x
    dsimp only [overhead, size, bytes, Function.comp_apply, id_eq] at *
    nlinarith

/-- Mapping a `ComputableInOWithOutput` function with `PolyBounded` workspace and uniform per-index
time
bound `R x` over `List.range (m x)` runs in `(m x + 1) * (R x + P x)` time and `P x` workspace
for a `PolyBounded` overhead `P`. -/
theorem exists_mapRange {ι γ δ : Type} {encIn : ι ↪ List Bool}
    {encC : γ ↪ List Bool} {encB : δ ↪ List Bool} {m : ι → ℕ} {ctx : ι → γ} {f : γ × ℕ → δ}
    (hm : ComputableInPolyTime m encIn encUnary) (hctx : ComputableInPolyTime ctx encIn encC)
    {Tf Sf : γ × ℕ → ℕ} (hSf : PolyBounded (fun p => (encProd encC encUnary p).length) Sf)
    (hcf : ComputableInOWithOutput f (encProd encC encUnary) encB Tf Sf)
    (R : ι → ℕ) (hR : ∀ x, ∀ i < m x, Tf (ctx x, i) ≤ R x) :
    ∃ P : ι → ℕ, PolyBounded (fun x => (encIn x).length) P ∧
      ComputableInOWithOutput (fun x => (List.range (m x)).map fun i => f (ctx x, i))
        encIn (encList encB) (fun x => (m x + 1) * (R x + P x)) P := by
  let queries (x : ι) : List (γ × ℕ) := (List.range (m x)).map fun i => (ctx x, i)
  have hq : ComputableInPolyTime queries encIn (encList (encProd encC encUnary)) :=
    ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hm)
      ((hctx.comp (ComputableInPolyTime.fst encIn encUnary)).prod
        (ComputableInPolyTime.snd encIn encUnary))
  obtain ⟨P₀, hP₀, hbound⟩ := exists_map_queries_bound hq
  obtain ⟨cs, ds, hSf_le⟩ := hSf.exists_le
  obtain ⟨ce, hce⟩ := hcf.length_le
  let L_el (x : ι) : ℕ := 2 * (encC (ctx x)).length + 2 * m x + 1
  let Q (x : ι) : ℕ := cs * (L_el x + 1) ^ ds
  let L (x : ι) : ℕ := ce * (Q x + 1)
  have hSf_mem (x : ι) (q : γ × ℕ) (hqm : q ∈ queries x) : Sf q ≤ Q x := by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hqm
    have hi_lt := List.mem_range.mp hi
    have hlen : (encProd encC encUnary (ctx x, i)).length ≤ L_el x := by enc_len [L_el]
    exact (hSf_le (ctx x, i)).trans
      (Nat.mul_le_mul_left cs (Nat.pow_le_pow_left (Nat.add_le_add_right hlen 1) ds))
  have hcomp := hbound f Tf Sf hcf R Q L
    (fun x q hqm => by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hqm
      exact hR x i (List.mem_range.mp hi))
    hSf_mem
    (fun x q hqm =>
      (hce q).trans (Nat.mul_le_mul_left ce (Nat.add_le_add_right (hSf_mem x q hqm) 1)))
  have hP₀_pb : PolyBounded (fun x => (encIn x).length) (fun x => P₀ (encIn x).length) :=
    PolyBounded.of_polynomiallyBounded _ hP₀
  let P (x : ι) : ℕ := P₀ (encIn x).length + Q x + m x * (L x + 1)
  have hP_pb : PolyBounded (fun x => (encIn x).length) P := by growth_poly
  have hqlen (x : ι) : (queries x).length = m x := by
    simp only [queries, List.length_map, List.length_range]
  refine ⟨P, hP_pb, (hcomp.of_enc_eq fun x => congrArg (encList encB) (by
    simp only [queries, List.map_map]; rfl)).mono_le (fun x => ?_) (fun x => ?_)⟩
  · rw [hqlen]
    have hpre := Nat.le_mul_of_pos_left (P₀ (encIn x).length) (Nat.succ_pos (m x))
    dsimp only [P]
    nlinarith
  · rw [hqlen]

/-- Compute a polynomial-size list of answers while preserving the common running-time factor.
The constants `e`, `b`, and the resulting `d` are fixed before the input `x`. -/
theorem polynomial_queries {answer : α × β → γ} {queries : α → List β}
    {T : α → ℕ} {e b : ℕ}
    (ha : ComputableInOWithOutput answer (encProd ei eq) eo
      (fun p => T p.1 * ((encProd ei eq p).length + 1) ^ e)
      (fun p => ((encProd ei eq p).length + 1) ^ b))
    (hq : ComputableInPolyTime queries ei (encList eq)) (hT : ∀ x, 1 ≤ T x) :
    ∃ d : ℕ, ComputableInOWithOutput (fun x => (queries x).map fun q => answer (x, q))
      ei (encList eo) (fun x => T x * ((ei x).length + 1) ^ d)
      (fun x => ((ei x).length + 1) ^ d) := by
  obtain ⟨Tq, Sq, hTq, hSq, hcq⟩ := hq.exists_computableInO
  let L := fun x => (ei x).length
  let Q := fun x => (encList eq (queries x)).length
  let B := fun x => 2 * L x + Q x + 2
  let O := fun x => (encList eo ((queries x).map fun q => answer (x, q))).length
  have hquery (x : α) (q : β) (h : q ∈ queries x) :
      (encProd ei eq (x, q)).length + 1 ≤ B x := by
    have := length_le_encList_of_mem eq h
    enc_len [B, L, Q]
  obtain ⟨c, hc⟩ := ha.length_le
  have hO : PolyBounded L O := by
    refine (by growth_poly : PolyBounded L
        fun x => Q x * (2 * (c * (B x ^ b + 1)) + 1)).mono fun x => ?_
    have hlen := length_encList_le eo ((queries x).map fun q => answer (x, q))
      (b := c * (B x ^ b + 1)) fun a ha => by
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ha
        exact (hc (x, q)).trans (Nat.mul_le_mul_left c (Nat.add_le_add_right
          (Nat.pow_le_pow_left (hquery x q hq) b) 1))
    rw [List.length_map] at hlen
    exact hlen.trans (Nat.mul_le_mul_right _ (length_le_length_encList eq (queries x)))
  let U := fun x => L x + L x + Tq x +
    (Q x + 1) * (L x + Q x + O x + B x ^ e)
  let V := fun x => L x + L x + Sq x + L x + Q x + O x + B x ^ b
  have hmap := ha.mapWith
    (ComputableInOWithOutput.of_eq (encIn := ei) (encMid := ei) fun _ => rfl) hcq
  refine exists_of_common_factor hmap (U := U) (V := V) (fun x => ?_) (fun x => ?_)
    (by growth_poly) (by growth_poly)
  · have hmax : listMax (fun q => T x * ((encProd ei eq (x, q)).length + 1) ^ e)
        (queries x) ≤ T x * B x ^ e :=
      listMax_le fun q hq => Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left (hquery x q hq) e)
    have hlen : (queries x).length ≤ Q x := length_le_length_encList eq (queries x)
    have hfirst : L x + L x + Tq x ≤ T x * (L x + L x + Tq x) :=
      Nat.le_mul_of_pos_left _ (hT x)
    have hbody : L x + Q x + O x + T x * B x ^ e ≤
        T x * (L x + Q x + O x + B x ^ e) := by
      rw [Nat.mul_add]
      exact Nat.add_le_add_right (Nat.le_mul_of_pos_left _ (hT x)) _
    calc _ ≤ L x + L x + Tq x +
          (Q x + 1) * (L x + Q x + O x + T x * B x ^ e) := by
            gcongr
      _ ≤ T x * (L x + L x + Tq x) +
          (Q x + 1) * (T x * (L x + Q x + O x + B x ^ e)) :=
            Nat.add_le_add hfirst (Nat.mul_le_mul_left _ hbody)
      _ = T x * U x := by dsimp [U]; ring
  · have hmax : listMax (fun q => ((encProd ei eq (x, q)).length + 1) ^ b)
        (queries x) ≤ B x ^ b :=
      listMax_le fun q hq => Nat.pow_le_pow_left (hquery x q hq) b
    dsimp only [V, L, Q, O]
    omega

/-- Polynomial postprocessing of a polynomial-space result preserves the common time factor.
The producer itself need not run in polynomial time. -/
theorem polynomial_postprocessing {f : α → β} {g : β → γ} {T : α → ℕ} {e b : ℕ}
    (hf : ComputableInOWithOutput f ei eq (fun x => T x * ((ei x).length + 1) ^ e)
      (fun x => ((ei x).length + 1) ^ b))
    (hg : ComputableInPolyTime g eq eo) (hT : ∀ x, 1 ≤ T x) :
    ∃ d : ℕ, ComputableInOWithOutput (g ∘ f) ei eo (fun x => T x * ((ei x).length + 1) ^ d)
      (fun x => ((ei x).length + 1) ^ d) := by
  obtain ⟨Tg, Sg, hTg, hSg, hcg⟩ := hg.exists_computableInO
  let L := fun x => (ei x).length
  have hlen : PolyBounded L (fun x => (eq (f x)).length) := by
    obtain ⟨c, hc⟩ := hf.length_le
    exact (by growth_poly : PolyBounded L fun x => c * ((L x + 1) ^ b + 1)).mono hc
  refine exists_of_common_factor (hcg.comp hf)
    (U := fun x => (L x + 1) ^ e + Tg (f x)) (fun x => ?_) (fun _ => le_rfl)
    (by growth_poly) (by growth_poly)
  rw [Nat.mul_add]
  exact Nat.add_le_add_left (Nat.le_mul_of_pos_left _ (hT x)) _

end ComputableInOWithOutput

end Turing.MultiTapeTM
